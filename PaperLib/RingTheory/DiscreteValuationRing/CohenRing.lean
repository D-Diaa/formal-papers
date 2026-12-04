/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import PaperLib.RingTheory.WittVector.StrictRing
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.RegularLocalRing.Basic

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller
import PaperLib.RingTheory.Frobenius.Perfect.Permanence

/-!
# Unramified Cohen Rings and Henselian Rigidity

This module develops the canonical theory of unramified Cohen rings over fields of prime
characteristic under standard Lean axioms. An unramified Cohen ring `PaperLib.UnramifiedCohenRing k`
for a field `k` of prime characteristic `p = ringChar k` consists of a complete discrete valuation
ring `ring` with uniformizer `p` and residue field isomorphic to `k`.

We promote reusable regular-local-ring and adic-completion lemmas for discrete valuation rings,
instantiate `PaperLib.UnramifiedCohenRing` on the ring of `p`-typical Witt vectors
`WittVector (ringChar k) k` (for any perfect field `k` of prime characteristic) and on the `p`-adic
integers `ℤ_[p]` (for `ZMod p`), and prove the Henselian universal property into arbitrary
`𝔪_B`-adically complete local rings `B` together with Serre's canonical uniqueness isomorphism
`C₁.ring ≃+* C₂.ring`.

## Main declarations

- `PaperLib.IsRegularLocalRing.of_isDiscreteValuationRing`: every discrete valuation ring is a
  regular local ring.
- `PaperLib.IsDiscreteValuationRing.isDiscreteValuationRing_adicCompletion`: the `𝔪`-adic
  completion of a discrete valuation ring is a discrete valuation ring.
- `PaperLib.UnramifiedCohenRing`, `PaperLib.UnramifiedCohenRing.residueMap`: unramified Cohen ring
  with residue homomorphism to `k`.
- `PaperLib.UnramifiedCohenRing.wittVector`, `PaperLib.UnramifiedCohenRing.padicInt`: canonical
  unramified Cohen rings via `WittVector (ringChar k) k` and `ℤ_[p]`.
- `PaperLib.UnramifiedCohenRing.existsUnique_hom_of_isAdicComplete`,
  `PaperLib.UnramifiedCohenRing.equivWittVector`, `PaperLib.UnramifiedCohenRing.equiv`:
  Henselian universal property into `𝔪_B`-adically complete local rings and canonical uniqueness
  up to unique isomorphism.

## References

- H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1987, Ch. 10 (§29).
- J.-P. Serre, *Local Fields*, Springer, 1979, Ch. II (§§4–5).

## Tags

Cohen ring, unramified, discrete valuation ring, Witt vectors, Henselian
-/

public section

open IsLocalRing

universe u v w

namespace PaperLib

/-! ### Reusable Discrete Valuation Ring Lemmas -/

/-- Every discrete valuation ring is a regular local ring. -/
theorem IsRegularLocalRing.of_isDiscreteValuationRing {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : IsRegularLocalRing R := by
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace,
    IsDiscreteValuationRing.ringKrullDim_eq_one R, IsLocalRing.finrank_CotangentSpace_eq_one R]
  rfl

/-- The `𝔪_R`-adic completion of a discrete valuation ring `R` is again a discrete valuation
ring. -/
theorem IsDiscreteValuationRing.isDiscreteValuationRing_adicCompletion {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] :
    IsDiscreteValuationRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  have : IsRegularLocalRing R := IsRegularLocalRing.of_isDiscreteValuationRing
  have : IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) := inferInstance
  have : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    TauCeti.IsRegularLocalRing.isDomain
  refine TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr ?_
  rw [TauCeti.AdicCompletion.ringKrullDim_eq, IsDiscreteValuationRing.ringKrullDim_eq_one R]

/-! ### Unramified Cohen Rings -/

/-- An unramified Cohen ring for a field `k` of prime characteristic `p = ringChar k`: a complete
discrete valuation ring `ring` with uniformizer `p` and residue field isomorphic to `k`. -/
structure UnramifiedCohenRing (k : Type u) [Field k] where
  /-- Underlying complete discrete valuation ring `Λ`. -/
  ring : Type v
  /-- Commutative ring structure on `ring`. -/
  [commRing : CommRing ring]
  /-- Integral domain structure on `ring`. -/
  [isDomain : IsDomain ring]
  /-- Discrete valuation ring structure on `ring`. -/
  [isDVR : IsDiscreteValuationRing ring]
  /-- `ring` is complete with respect to its maximal ideal. -/
  [isComplete : IsAdicComplete (_root_.IsLocalRing.maximalIdeal ring) ring]
  /-- `ringChar k` is a uniformizer of `ring`. -/
  irreducible_ringChar : Irreducible (ringChar k : ring)
  /-- Residue field isomorphism `ResidueField ring ≃+* k`. -/
  residueRing : _root_.IsLocalRing.ResidueField ring ≃+* k

attribute [instance] UnramifiedCohenRing.commRing UnramifiedCohenRing.isDomain
  UnramifiedCohenRing.isDVR UnramifiedCohenRing.isComplete

namespace UnramifiedCohenRing

section BasicAPI

variable {k : Type u} [Field k]

/-- The canonical surjective residue homomorphism `C.ring →+* k`. -/
@[expose] noncomputable def residueMap (C : UnramifiedCohenRing.{u, v} k) : C.ring →+* k :=
  C.residueRing.toRingHom.comp (_root_.IsLocalRing.residue C.ring)

/-- Evaluation of `C.residueMap` factors through `IsLocalRing.residue C.ring` followed by
`C.residueRing`. -/
@[simp, grind =]
theorem residueMap_apply (C : UnramifiedCohenRing.{u, v} k) (x : C.ring) :
    C.residueMap x = C.residueRing (_root_.IsLocalRing.residue C.ring x) := rfl

/-- The canonical residue homomorphism `C.residueMap : C.ring →+* k` is surjective. -/
theorem residueMap_surjective (C : UnramifiedCohenRing.{u, v} k) :
    Function.Surjective C.residueMap :=
  C.residueRing.surjective.comp _root_.IsLocalRing.residue_surjective

/-- The kernel of `C.residueMap` is the maximal ideal of `C.ring`. -/
theorem ker_residueMap (C : UnramifiedCohenRing.{u, v} k) :
    RingHom.ker C.residueMap = _root_.IsLocalRing.maximalIdeal C.ring := by
  ext x; simp [residueMap, _root_.IsLocalRing.residue_eq_zero_iff]

/-- The maximal ideal of `C.ring` is generated by `ringChar k`. -/
theorem maximalIdeal_ring_eq_span_ringChar (C : UnramifiedCohenRing.{u, v} k) :
    _root_.IsLocalRing.maximalIdeal C.ring = Ideal.span {(ringChar k : C.ring)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer (ringChar k : C.ring)).mp
    C.irreducible_ringChar

/-- Any field `k` admitting an unramified Cohen ring has prime characteristic `ringChar k`. -/
theorem prime_ringChar (C : UnramifiedCohenRing.{u, v} k) : Nat.Prime (ringChar k) := by
  have hne : ringChar k ≠ 0 := by
    intro h0
    have hirr := C.irreducible_ringChar
    rw [h0, Nat.cast_zero] at hirr
    exact hirr.ne_zero rfl
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · exact hp
  · exact absurd h0 hne

/-- The underlying complete discrete valuation ring `C.ring` has characteristic zero. -/
theorem charZero_ring (C : UnramifiedCohenRing.{u, v} k) : CharZero C.ring := by
  classical
  have hchar : ringChar C.ring = 0 := by
    rcases CharP.char_is_prime_or_zero C.ring (ringChar C.ring) with hq | h0
    · exfalso
      have hq_cast : (ringChar C.ring : C.ring) = 0 :=
        @CharP.cast_eq_zero C.ring _ (ringChar C.ring) (ringChar.charP C.ring)
      have hqk : (ringChar C.ring : k) = 0 := by
        have h1 := congrArg C.residueMap hq_cast
        simpa only [map_natCast, map_zero] using h1
      have hdvd : ringChar k ∣ ringChar C.ring := ringChar.dvd hqk
      have heq : ringChar k = ringChar C.ring :=
        (Nat.dvd_prime hq).mp hdvd |>.resolve_left C.prime_ringChar.ne_one
      have hpc : (ringChar k : C.ring) = 0 := by rw [heq]; exact hq_cast
      exact C.irreducible_ringChar.ne_zero hpc
    · exact h0
  have hcp : CharP C.ring 0 := hchar ▸ ringChar.charP C.ring
  exact CharP.charP_to_charZero C.ring

/-- `C.ring` is `(ringChar k)`-adically complete. -/
theorem isAdicComplete_span_ringChar (C : UnramifiedCohenRing.{u, v} k) :
    IsAdicComplete (Ideal.span {(ringChar k : C.ring)}) C.ring := by
  rw [← C.maximalIdeal_ring_eq_span_ringChar]
  exact C.isComplete

end BasicAPI

/-! ### Canonical Witt Vector and `p`-Adic Integer Cohen Rings -/

section CanonicalConstructors

/-- Canonical unramified Cohen ring `WittVector (ringChar k) k` for any perfect field `k` of
prime characteristic `ringChar k`. -/
@[expose] noncomputable def wittVector (k : Type u) [Field k] [PerfectField k]
    (hp : Nat.Prime (ringChar k)) : UnramifiedCohenRing.{u, u} k :=
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have : CharP k (ringChar k) := ringChar.charP k
  have hmax : _root_.IsLocalRing.maximalIdeal (WittVector (ringChar k) k) =
      Ideal.span {(ringChar k : WittVector (ringChar k) k)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer
      (ringChar k : WittVector (ringChar k) k)).mp (WittVector.irreducible (ringChar k))
  have hcomplete : IsAdicComplete (_root_.IsLocalRing.maximalIdeal (WittVector (ringChar k) k))
      (WittVector (ringChar k) k) := by
    rw [hmax]
    exact IsStrictPRing.isAdicComplete (p := ringChar k) (A := WittVector (ringChar k) k)
  have hker : _root_.IsLocalRing.maximalIdeal (WittVector (ringChar k) k) =
      RingHom.ker (WittVector.constantCoeff (p := ringChar k) (R := k)) := by
    rw [hmax, WittVector.ker_constantCoeff]
  { ring := WittVector (ringChar k) k
    isComplete := hcomplete
    irreducible_ringChar := WittVector.irreducible (ringChar k)
    residueRing :=
      (Ideal.quotEquivOfEq hker).trans
        (RingHom.quotientKerEquivOfSurjective
          (WittVector.constantCoeff_surjective (ringChar k))) }

/-- The underlying ring of `UnramifiedCohenRing.wittVector k hp` is `WittVector (ringChar k) k`. -/
theorem wittVector_ring (k : Type u) [Field k] [PerfectField k] (hp : Nat.Prime (ringChar k)) :
    (wittVector k hp).ring = WittVector (ringChar k) k := rfl

/-- The residue map of `UnramifiedCohenRing.wittVector k hp` is `WittVector.constantCoeff`. -/
theorem wittVector_residueMap (k : Type u) [Field k] [PerfectField k]
    (hp : Nat.Prime (ringChar k)) [Fact (ringChar k).Prime] :
    (wittVector k hp).residueMap =
      (WittVector.constantCoeff (p := ringChar k) (R := k)) := by
  ext x
  rfl

/-- Canonical unramified Cohen ring `ℤ_[p]` for the prime field `ZMod p`. -/
@[expose] noncomputable def padicInt (p : ℕ) [Fact p.Prime] :
    UnramifiedCohenRing.{0, 0} (ZMod p) where
  ring := ℤ_[p]
  irreducible_ringChar := by
    rw [ZMod.ringChar_zmod_n p]
    exact PadicInt.irreducible_p
  residueRing := PadicInt.residueField

/-- The underlying ring of `UnramifiedCohenRing.padicInt p` is `ℤ_[p]`. -/
theorem padicInt_ring (p : ℕ) [Fact p.Prime] : (padicInt p).ring = ℤ_[p] := rfl

/-- The residue map of `UnramifiedCohenRing.padicInt p` is `PadicInt.toZMod`. -/
theorem padicInt_residueMap (p : ℕ) [Fact p.Prime] :
    (padicInt p).residueMap = PadicInt.toZMod := by
  ext x
  exact (RingHom.congr_fun PadicInt.toZMod_eq_residueField_comp_residue x).symm

end CanonicalConstructors

/-! ### Henselian Lifting and Canonical Uniqueness -/

section HenselUniversal

private lemma pow_char_pow_sub_mem {B : Type*} [CommRing B] (J : Ideal B) {p : ℕ}
    (hpJ : (p : B) ∈ J) {u v : B} (huv : u - v ∈ J) :
    ∀ n : ℕ, u ^ (p ^ n) - v ^ (p ^ n) ∈ J ^ (n + 1) := fun n ↦ by
  have hmod : u ^ (p ^ n) ≡ v ^ (p ^ n) [SMOD J ^ (n + 1)] := by
    induction n with
    | zero =>
      simpa only [pow_zero, pow_one, zero_add, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using huv
    | succ n ih =>
      simp_rw [pow_succ p n, pow_mul]
      exact ih.pow_add_one hpJ (Nat.succ_ne_zero n)
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hmod

private lemma add_succ_le_pow_two (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma existsUnique_wittVector_hom_of_isAdicComplete_aux
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {B : Type w} [CommRing B] [_root_.IsLocalRing B]
    [IsAdicComplete (_root_.IsLocalRing.maximalIdeal B) B]
    (π : B →+* k) (hπ : Function.Surjective π) :
    ∃! φ : WittVector p k →+* B, π.comp φ = WittVector.constantCoeff := by
  classical
  let J := _root_.IsLocalRing.maximalIdeal B
  have hkerπ : RingHom.ker π = J :=
    _root_.IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π hπ)
  have hpJ : (p : B) ∈ J := by
    rw [← hkerπ, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  let sec : k → B := fun x ↦ (hπ x).choose
  have hsec : ∀ x : k, π (sec x) = x := fun x ↦ (hπ x).choose_spec
  let s : ℕ → k → B := fun n x ↦ sec ((frobeniusEquiv k p).symm^[n] x)
  have hs : ∀ n x, π (s n x) = (frobeniusEquiv k p).symm^[n] x := fun n x ↦ hsec _
  have hfrob : ∀ (m : ℕ) (y : k), ((frobeniusEquiv k p).symm^[m] y) ^ (p ^ m) = y := by
    intro m y
    induction m generalizing y with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ' p m, pow_mul]
      have h1 : ∀ z : k, ((frobeniusEquiv k p).symm z) ^ p = z := fun z ↦ by
        simp
      rw [h1, ih]
  have hs_pow : ∀ n x, π ((s n x) ^ (p ^ n)) = x := fun n x ↦ by
    rw [map_pow, hs, hfrob]
  let modQuot (n : ℕ) : B →+* (B ⧸ J ^ (n + 1)) ⧸ Ideal.span {(p : B ⧸ J ^ (n + 1))} :=
    (Ideal.Quotient.mk (Ideal.span {(p : B ⧸ J ^ (n + 1))})).comp (Ideal.Quotient.mk (J ^ (n + 1)))
  let teichBar (n : ℕ) : k →+* (B ⧸ J ^ (n + 1)) ⧸ Ideal.span {(p : B ⧸ J ^ (n + 1))} :=
    { toFun := fun x ↦ modQuot n ((s n x) ^ (p ^ n))
      map_zero' := by
        have hmem : (s n 0) ^ (p ^ n) ∈ J ^ (n + 1) := by
          have h0 : s n 0 ∈ J := by
            rw [← hkerπ, RingHom.mem_ker, hs]
            have hz : ((frobeniusEquiv k p).symm^[n] 0) = 0 := iterate_map_zero _ n
            rw [hz]
          have hpow : (s n 0) ^ (p ^ n) ∈ J ^ (p ^ n) := Ideal.pow_mem_pow h0 (p ^ n)
          have hle : n + 1 ≤ p ^ n :=
            (add_succ_le_pow_two n).trans (Nat.pow_le_pow_left hp.out.two_le n)
          exact Ideal.pow_le_pow_right hle hpow
        have hq : Ideal.Quotient.mk (J ^ (n + 1)) ((s n 0) ^ (p ^ n)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        change modQuot n ((s n 0) ^ (p ^ n)) = 0
        dsimp only [modQuot, RingHom.comp_apply]
        rw [hq, map_zero]
      map_one' := by
        have h1 : s n 1 - 1 ∈ J := by
          rw [← hkerπ, RingHom.mem_ker, map_sub, map_one, hs]
          have ho : ((frobeniusEquiv k p).symm^[n] 1) = 1 := iterate_map_one _ n
          rw [ho, sub_self]
        have hmem : (s n 1) ^ (p ^ n) - 1 ∈ J ^ (n + 1) := by
          simpa only [one_pow] using pow_char_pow_sub_mem J hpJ h1 n
        have hq : Ideal.Quotient.mk (J ^ (n + 1)) ((s n 1) ^ (p ^ n)) = 1 := by
          apply sub_eq_zero.mp
          rw [← map_one (Ideal.Quotient.mk (J ^ (n + 1))), ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        change modQuot n ((s n 1) ^ (p ^ n)) = 1
        dsimp only [modQuot, RingHom.comp_apply]
        rw [hq, map_one]
      map_mul' := fun x y ↦ by
        have hxy : s n (x * y) - s n x * s n y ∈ J := by
          rw [← hkerπ, RingHom.mem_ker, map_sub, map_mul, hs, hs, hs, iterate_map_mul, sub_self]
        have hmem : (s n (x * y)) ^ (p ^ n) - (s n x * s n y) ^ (p ^ n) ∈ J ^ (n + 1) :=
          pow_char_pow_sub_mem J hpJ hxy n
        have hq : Ideal.Quotient.mk (J ^ (n + 1)) ((s n (x * y)) ^ (p ^ n)) =
            Ideal.Quotient.mk (J ^ (n + 1)) ((s n x) ^ (p ^ n)) *
              Ideal.Quotient.mk (J ^ (n + 1)) ((s n y) ^ (p ^ n)) := by
          rw [← map_mul, ← mul_pow]
          exact Ideal.Quotient.eq.mpr hmem
        change modQuot n ((s n (x * y)) ^ (p ^ n)) =
          modQuot n ((s n x) ^ (p ^ n)) * modQuot n ((s n y) ^ (p ^ n))
        dsimp only [modQuot, RingHom.comp_apply]
        rw [hq, map_mul]
      map_add' := fun x y ↦ by
        have hxy : s n (x + y) - (s n x + s n y) ∈ J := by
          rw [← hkerπ, RingHom.mem_ker, map_sub, map_add, hs, hs, hs, iterate_map_add, sub_self]
        have hmem : (s n (x + y)) ^ (p ^ n) - (s n x + s n y) ^ (p ^ n) ∈ J ^ (n + 1) :=
          pow_char_pow_sub_mem J hpJ hxy n
        have hq : Ideal.Quotient.mk (J ^ (n + 1)) ((s n (x + y)) ^ (p ^ n)) =
            (Ideal.Quotient.mk (J ^ (n + 1)) (s n x) +
              Ideal.Quotient.mk (J ^ (n + 1)) (s n y)) ^ (p ^ n) := by
          rw [← map_add, ← map_pow]
          exact Ideal.Quotient.eq.mpr hmem
        let Q := (B ⧸ J ^ (n + 1)) ⧸ Ideal.span {(p : B ⧸ J ^ (n + 1))}
        have hpQ : (p : Q) = 0 := by
          rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : B ⧸ J ^ (n + 1))}))]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        have haddQ : ∀ a b : Q, (a + b) ^ (p ^ n) = a ^ (p ^ n) + b ^ (p ^ n) := fun a b ↦ by
          rcases subsingleton_or_nontrivial Q with _ | _
          · exact Subsingleton.elim _ _
          · have hcpQ : CharP Q p := by
              rw [CharP.charP_iff_prime_eq_zero hp.out]
              exact hpQ
            exact add_pow_char_pow a b p n
        change modQuot n ((s n (x + y)) ^ (p ^ n)) =
          modQuot n ((s n x) ^ (p ^ n)) + modQuot n ((s n y) ^ (p ^ n))
        dsimp only [modQuot, RingHom.comp_apply]
        rw [hq, map_pow, map_add, haddQ, ← map_pow, ← map_pow, ← map_pow, ← map_pow] }
  have hnilp : ∀ n : ℕ, IsNilpotent (p : B ⧸ J ^ (n + 1)) := fun n ↦
    ⟨n + 1, by
      rw [← map_natCast (Ideal.Quotient.mk (J ^ (n + 1))), ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hpJ (n + 1))⟩
  let φn (n : ℕ) : WittVector p k →+* B ⧸ J ^ (n + 1) :=
    WittVector.liftOfIsNilpotent (hp := hnilp n) (teichBar n)
  have hteich_n : ∀ (n : ℕ) (r : k), φn n (WittVector.teichmuller p r) =
      Ideal.Quotient.mk (J ^ (n + 1)) ((s n r) ^ (p ^ n)) := fun n r ↦ by
    have : IsAdicComplete (Ideal.span {(p : B ⧸ J ^ (n + 1))}) (B ⧸ J ^ (n + 1)) :=
      IsAdicComplete.span_singleton_of_isNilpotent (ha := hnilp n)
    let τ : k →* B ⧸ J ^ (n + 1) :=
      { toFun := fun x ↦ Ideal.Quotient.mk (J ^ (n + 1)) ((s n x) ^ (p ^ n))
        map_one' := by
          have h1 : s n 1 - 1 ∈ J := by
            rw [← hkerπ, RingHom.mem_ker, map_sub, map_one, hs]
            have ho : ((frobeniusEquiv k p).symm^[n] 1) = 1 := iterate_map_one _ n
            rw [ho, sub_self]
          apply sub_eq_zero.mp
          rw [← map_one (Ideal.Quotient.mk (J ^ (n + 1))), ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
            simpa only [one_pow] using pow_char_pow_sub_mem J hpJ h1 n)
        map_mul' := fun x y ↦ by
          have hxy : s n (x * y) - s n x * s n y ∈ J := by
            rw [← hkerπ, RingHom.mem_ker, map_sub, map_mul, hs, hs, hs, iterate_map_mul, sub_self]
          rw [← map_mul, ← mul_pow]
          exact Ideal.Quotient.eq.mpr (pow_char_pow_sub_mem J hpJ hxy n) }
    have hτ_eq : τ = WittVector.teichmullerLift (teichBar n) :=
      WittVector.teichmullerLift_unique τ fun _ ↦ rfl
    have hval := congrArg (fun f : k →* B ⧸ J ^ (n + 1) ↦ f r) hτ_eq
    change φn n (WittVector.teichmuller p r) = τ r
    rw [hval]
    dsimp only [φn]
    rw [WittVector.liftOfIsNilpotent_def, WittVector.liftPerfect_teichmuller]
  have huniq_n : ∀ (n : ℕ) (ψ : WittVector p k →+* B ⧸ J ^ (n + 1)),
      (∀ r : k, ψ (WittVector.teichmuller p r) =
        Ideal.Quotient.mk (J ^ (n + 1)) ((s n r) ^ (p ^ n))) → ψ = φn n := by
    intro n ψ hψ
    have : IsAdicComplete (Ideal.span {(p : B ⧸ J ^ (n + 1))}) (B ⧸ J ^ (n + 1)) :=
      IsAdicComplete.span_singleton_of_isNilpotent (ha := hnilp n)
    refine WittVector.liftPerfect_unique fun x ↦ ?_
    have hx_ker : x - WittVector.teichmuller p (x.coeff 0) ∈ Ideal.span {(p : WittVector p k)} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,
        WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx_ker
    have hx_eq : x = WittVector.teichmuller p (x.coeff 0) + (p : WittVector p k) * y := by
      linear_combination hy
    have hp0 : Ideal.Quotient.mk (Ideal.span {(p : B ⧸ J ^ (n + 1))}) (p : B ⧸ J ^ (n + 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    conv_lhs =>
      rw [hx_eq, map_add, map_mul, map_natCast, map_add, map_mul, hp0, zero_mul,
        add_zero, hψ (x.coeff 0)]
    rfl
  have hcomp_n : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ hle) :
        J ^ (n + 1) ≤ J ^ (m + 1))).comp (φn n) = φn m := by
    intro m n hle
    apply huniq_n m
    intro r
    rw [RingHom.comp_apply, hteich_n n r, Ideal.Quotient.factor_mk]
    have hdiff : (s n r) ^ (p ^ n) - (s m r) ^ (p ^ m) ∈ J ^ (m + 1) := by
      have h1 : (s n r) ^ (p ^ (n - m)) - s m r ∈ J := by
        rw [← hkerπ, RingHom.mem_ker, map_sub, map_pow, hs, hs]
        have hiter : ((frobeniusEquiv k p).symm^[(n - m) + m] r) ^ (p ^ (n - m)) =
            (frobeniusEquiv k p).symm^[m] r := by
          rw [Function.iterate_add_apply, hfrob (n - m)]
        rw [Nat.sub_add_cancel hle] at hiter
        rw [hiter, sub_self]
      have hpow := pow_char_pow_sub_mem J hpJ h1 m
      have hnm : p ^ (n - m) * p ^ m = p ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rwa [← pow_mul, hnm] at hpow
    exact Ideal.Quotient.eq.mpr hdiff
  have hlim : ∀ x : WittVector p k,
      ∃ b : B, ∀ n : ℕ, Ideal.Quotient.mk (J ^ (n + 1)) b = φn n x := fun x ↦ by
    let seq : ℕ → B := fun n ↦ Quotient.out (φn n x)
    have hseq : ∀ n : ℕ, Ideal.Quotient.mk (J ^ (n + 1)) (seq n) = φn n x :=
      fun n ↦ Quotient.out_eq (φn n x)
    have hcauchy : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD J ^ m • (⊤ : Submodule B B)] := by
      intro m n hle
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have hm_eq : Ideal.Quotient.mk (J ^ (m + 1)) (seq n) =
          Ideal.Quotient.mk (J ^ (m + 1)) (seq m) := by
        rw [← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.succ_le_succ hle) :
          J ^ (n + 1) ≤ J ^ (m + 1)), hseq n, ← RingHom.comp_apply, hcomp_n hle, hseq m]
      exact Ideal.pow_le_pow_right (Nat.le_succ m) (Ideal.Quotient.eq.mp hm_eq.symm)
    obtain ⟨b, hb⟩ := IsPrecomplete.prec' seq hcauchy
    refine ⟨b, fun n ↦ ?_⟩
    have hb_succ := hb (n + 1)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hb_succ
    have h1 : Ideal.Quotient.mk (J ^ (n + 1)) b =
        Ideal.Quotient.mk (J ^ (n + 1)) (seq (n + 1)) :=
      (Ideal.Quotient.eq.mpr hb_succ).symm
    rw [h1, ← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) :
      J ^ (n + 1 + 1) ≤ J ^ (n + 1)), hseq (n + 1), ← RingHom.comp_apply,
      hcomp_n (Nat.le_succ n)]
  let φ : WittVector p k →+* B :=
    { toFun := fun x ↦ (hlim x).choose
      map_zero' := (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n ↦ by
        rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
        refine Ideal.pow_le_pow_right (Nat.le_succ n) ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem, (hlim 0).choose_spec n, map_zero]
      map_one' := (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n ↦ by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        refine Ideal.pow_le_pow_right (Nat.le_succ n) ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, (hlim 1).choose_spec n, map_one,
          map_one, sub_self]
      map_add' := fun x y ↦ (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n ↦ by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        refine Ideal.pow_le_pow_right (Nat.le_succ n) ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, (hlim (x + y)).choose_spec n,
          (hlim x).choose_spec n, (hlim y).choose_spec n, map_add, sub_self]
      map_mul' := fun x y ↦ (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n ↦ by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        refine Ideal.pow_le_pow_right (Nat.le_succ n) ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, (hlim (x * y)).choose_spec n,
          (hlim x).choose_spec n, (hlim y).choose_spec n, map_mul, sub_self] }
  have hφ_n : ∀ n x, Ideal.Quotient.mk (J ^ (n + 1)) (φ x) = φn n x :=
    fun n x ↦ (hlim x).choose_spec n
  have hφ_comp : π.comp φ = WittVector.constantCoeff := by
    ext x
    have hx_ker : x - WittVector.teichmuller p (x.coeff 0) ∈ Ideal.span {(p : WittVector p k)} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,
        WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx_ker
    have hx_eq : x = WittVector.teichmuller p (x.coeff 0) + (p : WittVector p k) * y := by
      linear_combination hy
    have hpk : (p : k) = 0 := CharP.cast_eq_zero k p
    conv_lhs =>
      rw [RingHom.comp_apply, hx_eq, map_add, map_mul, map_natCast, map_add, map_mul, map_natCast,
        hpk, zero_mul, add_zero]
    rw [WittVector.constantCoeff_apply]
    have h0 : Ideal.Quotient.mk (J ^ 1) (φ (WittVector.teichmuller p (x.coeff 0))) =
        Ideal.Quotient.mk (J ^ 1) (s 0 (x.coeff 0)) := by
      simp [hφ_n 0, hteich_n 0 (x.coeff 0)]
    have hmem : φ (WittVector.teichmuller p (x.coeff 0)) - s 0 (x.coeff 0) ∈ J := by
      rw [← pow_one J]
      exact Ideal.Quotient.eq.mp h0
    have hsub0 : π (φ (WittVector.teichmuller p (x.coeff 0)) - s 0 (x.coeff 0)) = 0 := by
      rw [← RingHom.mem_ker, hkerπ]; exact hmem
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0.trans (by simpa using hs_pow 0 (x.coeff 0))
  refine ⟨φ, hφ_comp, fun ψ hψ ↦ ?_⟩
  refine RingHom.ext fun x ↦ (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  rcases n with _ | n
  · simp
  · have hψ_n : (Ideal.Quotient.mk (J ^ (n + 1))).comp ψ = φn n := by
      apply huniq_n n
      intro r
      rw [RingHom.comp_apply]
      have hdiff : ψ (WittVector.teichmuller p ((frobeniusEquiv k p).symm^[n] r)) - s n r ∈ J := by
        rw [← hkerπ, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hψ,
          WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, hs, sub_self]
      have hpow := pow_char_pow_sub_mem J hpJ hdiff n
      have hteich_pow : (WittVector.teichmuller p ((frobeniusEquiv k p).symm^[n] r)) ^ (p ^ n) =
          WittVector.teichmuller p r := by
        rw [← map_pow, hfrob]
      rw [← map_pow, hteich_pow] at hpow
      exact Ideal.Quotient.eq.mpr hpow
    have h1 := RingHom.congr_fun hψ_n x
    rw [RingHom.comp_apply, ← hφ_n n x] at h1
    exact Ideal.Quotient.eq.mp h1

variable {k : Type u} [Field k] [PerfectField k]

/-- Canonical ring isomorphism `WittVector (ringChar k) k ≃+* C.ring` for any unramified Cohen
ring `C` of a perfect field `k`, compatible with the residue maps to `k`. -/
noncomputable def equivWittVector (C : UnramifiedCohenRing.{u, v} k)
    [Fact (ringChar k).Prime] : WittVector (ringChar k) k ≃+* C.ring :=
  have : CharP k (ringChar k) := ringChar.charP k
  have : IsAdicComplete (Ideal.span {(ringChar k : C.ring)}) C.ring :=
    C.isAdicComplete_span_ringChar
  have hreg : IsSMulRegular C.ring (ringChar k : C.ring) := fun _ _ h ↦
    mul_left_cancel₀ C.irreducible_ringChar.ne_zero (by simpa only [smul_eq_mul] using h)
  WittVector.ringEquivOfStrictQuotient hreg C.residueMap C.residueMap_surjective
    (C.ker_residueMap.trans C.maximalIdeal_ring_eq_span_ringChar)

/-- Compatibility of `C.equivWittVector` with the residue maps to `k`. -/
@[grind =]
theorem residueMap_equivWittVector (C : UnramifiedCohenRing.{u, v} k) [Fact (ringChar k).Prime]
    (x : WittVector (ringChar k) k) :
    C.residueMap (C.equivWittVector x) = x.coeff 0 := by
  have : CharP k (ringChar k) := ringChar.charP k
  have : IsAdicComplete (Ideal.span {(ringChar k : C.ring)}) C.ring :=
    C.isAdicComplete_span_ringChar
  exact WittVector.q_ringEquivOfStrictQuotient _ C.residueMap C.residueMap_surjective
    (C.ker_residueMap.trans C.maximalIdeal_ring_eq_span_ringChar) x

/-- Every unramified Cohen ring `C` of a perfect field `k` is a strict `(ringChar k)`-ring. -/
theorem isStrictPRing_ring (C : UnramifiedCohenRing.{u, v} k) [Fact (ringChar k).Prime] :
    IsStrictPRing (ringChar k) C.ring := by
  have : CharP k (ringChar k) := ringChar.charP k
  exact (RingEquiv.isStrictPRing_iff C.equivWittVector).mp inferInstance

/-- **Henselian universal property of unramified Cohen rings.** For any `𝔪_B`-adically complete
local ring `B` with surjective residue map `π : B →+* k` onto a perfect field `k`, there is a
unique ring homomorphism `φ : C.ring →+* B` satisfying `π.comp φ = C.residueMap`. -/
theorem existsUnique_hom_of_isAdicComplete (C : UnramifiedCohenRing.{u, v} k)
    {B : Type w} [CommRing B] [_root_.IsLocalRing B]
    [IsAdicComplete (_root_.IsLocalRing.maximalIdeal B) B]
    (π : B →+* k) (hπ : Function.Surjective π) :
    ∃! φ : C.ring →+* B, π.comp φ = C.residueMap := by
  have : Fact (ringChar k).Prime := ⟨C.prime_ringChar⟩
  have : CharP k (ringChar k) := ringChar.charP k
  obtain ⟨φ₀, hφ₀, huniq⟩ :=
    existsUnique_wittVector_hom_of_isAdicComplete_aux (ringChar k) π hπ
  let e := C.equivWittVector
  refine ⟨φ₀.comp e.symm.toRingHom, ?_, fun ψ hψ ↦ ?_⟩
  · ext x
    have hx := RingHom.congr_fun hφ₀ (e.symm x)
    have he := C.residueMap_equivWittVector (e.symm x)
    change (π.comp φ₀) (e.symm x) = C.residueMap x
    rw [hx, WittVector.constantCoeff_apply, ← he]
    simp [e]
  · have hψe : π.comp (ψ.comp e.toRingHom) = WittVector.constantCoeff := by
      ext x
      change (π.comp ψ) (e x) = WittVector.constantCoeff x
      rw [hψ, WittVector.constantCoeff_apply]
      exact C.residueMap_equivWittVector x
    have heq := huniq (ψ.comp e.toRingHom) hψe
    ext x
    simpa using RingHom.congr_fun heq (e.symm x)

/-- Canonical ring isomorphism `C₁.ring ≃+* C₂.ring` between any two unramified Cohen rings of a
perfect field `k`. -/
noncomputable def equiv (C₁ : UnramifiedCohenRing.{u, v} k)
    (C₂ : UnramifiedCohenRing.{u, w} k) : C₁.ring ≃+* C₂.ring :=
  have : Fact (ringChar k).Prime := ⟨C₁.prime_ringChar⟩
  C₁.equivWittVector.symm.trans C₂.equivWittVector

/-- The canonical isomorphism `UnramifiedCohenRing.equiv C₁ C₂` is compatible with the residue
maps to `k`. -/
@[grind =]
theorem residueMap_equiv (C₁ : UnramifiedCohenRing.{u, v} k)
    (C₂ : UnramifiedCohenRing.{u, w} k) (x : C₁.ring) :
    C₂.residueMap (equiv C₁ C₂ x) = C₁.residueMap x := by
  have : Fact (ringChar k).Prime := ⟨C₁.prime_ringChar⟩
  have h2 := C₂.residueMap_equivWittVector (C₁.equivWittVector.symm x)
  have h1 := C₁.residueMap_equivWittVector (C₁.equivWittVector.symm x)
  change C₂.residueMap (C₂.equivWittVector (C₁.equivWittVector.symm x)) = C₁.residueMap x
  rw [h2, ← h1, RingEquiv.apply_symm_apply]

end HenselUniversal

end UnramifiedCohenRing

example : Nontrivial (UnramifiedCohenRing.padicInt 2).ring ∧ ringChar (ZMod 2) = 2 :=
  ⟨inferInstance, ZMod.ringChar_zmod_n 2⟩

example : Nontrivial (UnramifiedCohenRing.wittVector (ZMod 2)
    (by rw [ZMod.ringChar_zmod_n]; exact Nat.prime_two)).ring :=
  inferInstance

end PaperLib
