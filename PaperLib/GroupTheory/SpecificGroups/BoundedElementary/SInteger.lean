/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Ideal.CoprimeCoset

/-!
# Quotient Finiteness, Arithmetic Units, and Concrete Rings for Bounded Elementary Generation

This module establishes the ring-theoretic, arithmetic, and topological-ring foundations consumed
by bounded elementary generation and the Morgan–Rapinchuk–Sury theorem:

1. **Infinite-order congruence units**: in any commutative ring `R` with `Ring.HasFiniteQuotients R`
   and a unit of infinite multiplicative order, every nonzero ideal `I ≠ ⊥` contains `(u : R) - 1`
   for some unit `u : Rˣ` of infinite order
   (`PaperLib.CommRing.exists_unit_sub_one_mem_and_not_isOfFinOrder`).
2. **Finite-quotient inheritance and `S`-units**:
   `NumberField.RingOfIntegers.instHasFiniteQuotients`
   (from `Mathlib.NumberTheory.NumberField.Basic`)
   passes to arbitrary rings of `S`-integers of a Dedekind domain with finite quotients
   (`PaperLib.Set.integer.hasFiniteQuotients`). For any finite set of places `S` of a number field
   `K` whose `S`-unit group is infinite, Dirichlet's unit theorem and `Set.unit_fg_of_units` produce
   a unit of infinite order (`PaperLib.Set.integer.exists_unit_not_isOfFinOrder_of_infinite`).
3. **Concrete identifications**:
   * `Localization.Away (p : ℤ)` for a rational prime `p` is isomorphic to the `{v}`-integers of
     `ℚ` at the place `v` of `𝓞 ℚ` above `p` (`PaperLib.Localization.Away.ringEquivSIntegerRat`),
     has finite quotients (`PaperLib.Localization.Away.hasFiniteQuotients_natPrime`), and has an
     infinite-order unit and infinite unit group
     (`PaperLib.Localization.Away.exists_unit_not_isOfFinOrder_natPrime`,
     `PaperLib.Localization.Away.infinite_units_natPrime`).
   * `ℤ_[p]` has finite quotients (`PaperLib.PadicInt.hasFiniteQuotients`) and admits the
     infinite-order unit `((p + 1 : ℤ) : ℤ_[p])` (`PaperLib.PadicInt.exists_unit_not_isOfFinOrder`).
4. **Compact Hausdorff domains and sharpness**: any compact Hausdorff topological commutative
   integral domain with finite quotients is a local ring
   (`PaperLib.IsLocalRing.of_compactSpace_isDomain_hasFiniteQuotients`) in which every nonzero ideal
   is clopen (`PaperLib.Ideal.isClopen_of_ne_bot_of_compactSpace_hasFiniteQuotients`), while neither
   the integral-domain hypothesis nor compactness can be omitted
   (`PaperLib.IsLocalRing.not_isLocalRing_zmod_six`, `PaperLib.IsLocalRing.not_isLocalRing_int`).

## Main definitions

* `PaperLib.Localization.Away.ringEquivSIntegerRat`: canonical ring isomorphism between
  `Localization.Away (p : ℤ)` and `({v} : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ`.

## Main results

* `PaperLib.CommRing.exists_unit_sub_one_mem_and_not_isOfFinOrder`
* `PaperLib.Set.integer.hasFiniteQuotients`
* `PaperLib.Set.integer.exists_unit_not_isOfFinOrder_of_infinite`
* `PaperLib.Localization.Away.ringEquivSIntegerRat_apply_algebraMap`
* `PaperLib.Localization.Away.ringEquivSIntegerRat_apply`
* `PaperLib.Localization.Away.coe_ringEquivSIntegerRat_algebraMap`
* `PaperLib.Localization.Away.coe_ringEquivSIntegerRat_invSelf`
* `PaperLib.Localization.Away.coe_ringEquivSIntegerRat_mk`
* `PaperLib.Localization.Away.ringEquivSIntegerRat_symm_intCast`
* `PaperLib.Localization.Away.hasFiniteQuotients_natPrime`
* `PaperLib.Localization.Away.exists_unit_not_isOfFinOrder_natPrime`
* `PaperLib.Localization.Away.infinite_units_natPrime`
* `PaperLib.PadicInt.hasFiniteQuotients`
* `PaperLib.PadicInt.exists_unit_not_isOfFinOrder`
* `PaperLib.Ideal.isOpen_of_ne_bot_of_compactSpace_hasFiniteQuotients`
* `PaperLib.Ideal.isClopen_of_ne_bot_of_compactSpace_hasFiniteQuotients`
* `PaperLib.IsLocalRing.of_compactSpace_isDomain_hasFiniteQuotients`
* `PaperLib.IsLocalRing.not_isLocalRing_zmod_six`
* `PaperLib.IsLocalRing.not_isLocalRing_int`

## References

* D. Carter and G. Keller, *Bounded elementary generation of SL_n(O)*,
  Amer. J. Math. **105** (1983), 673–687, doi:10.2307/2374319.
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*,
  Pure and Applied Mathematics, Academic Press, 1994, doi:10.1016/s0079-8169(08)x6121-5.

## Tags

S-integers, finite quotients, Dirichlet unit theorem, compact domain, local ring
-/

public section

open IsDedekindDomain NumberField

open scoped nonZeroDivisors

/-! ### 1. Infinite-Order Congruence Units under Finite Quotients -/

namespace PaperLib.CommRing

/-- In any commutative ring `R` with `Ring.HasFiniteQuotients R` whose unit group contains an
element of infinite multiplicative order, every nonzero ideal `I ≠ ⊥` contains `(u : R) - 1` for
some unit `u : Rˣ` of infinite multiplicative order. -/
theorem exists_unit_sub_one_mem_and_not_isOfFinOrder {R : Type*} [_root_.CommRing R]
    [Ring.HasFiniteQuotients R] (hv : ∃ v : Rˣ, ¬ IsOfFinOrder v)
    {I : _root_.Ideal R} (hI : I ≠ ⊥) :
    ∃ u : Rˣ, (u : R) - 1 ∈ I ∧ ¬ IsOfFinOrder u := by
  obtain ⟨v, hv⟩ := hv
  have hfinQ : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  have hfinU : Finite (R ⧸ I)ˣ := Finite.of_injective Units.val Units.val_injective
  let φ : Rˣ →* (R ⧸ I)ˣ := Units.map (_root_.Ideal.Quotient.mk I).toMonoidHom
  obtain ⟨k, hkpos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp (isMulTorsion_of_finite (φ v))
  refine ⟨v ^ k, ?_, ?_⟩
  · rw [← _root_.Ideal.Quotient.mk_eq_one_iff_sub_mem]
    have h1 : φ (v ^ k) = 1 := by simpa only [map_pow] using hk
    exact congrArg Units.val h1
  · intro hfin
    obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    apply hv
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k * m, mul_pos hkpos hmpos, ?_⟩
    simpa only [pow_mul] using hm

end PaperLib.CommRing

/-! ### 2. `Ring.HasFiniteQuotients` and Infinite-Order Units for `S`-Integers -/

namespace PaperLib.Set.integer

private lemma not_comap_le_asIdeal_of_mem {R : Type*} [_root_.CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {S : _root_.Set (HeightOneSpectrum R)} {I : _root_.Ideal (S.integer K)} (hI : I ≠ ⊥)
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    ¬ I.comap (algebraMap R (S.integer K)) ≤ v.asIdeal := by
  intro hle
  set f := algebraMap R (S.integer K)
  set J := I.comap f
  have hJ : J ≠ ⊥ := integer_comap_ne_bot K S hI
  obtain ⟨K₀, hK₀⟩ := _root_.Ideal.dvd_iff_le.mpr hle
  have hK₀_ne : K₀ ≠ ⊥ := fun h0 ↦ hJ (by rw [hK₀, h0, _root_.Ideal.mul_bot])
  have hmap : _root_.Ideal.map f K₀ = I := by
    calc _root_.Ideal.map f K₀
        = ⊤ * _root_.Ideal.map f K₀ := (_root_.Ideal.top_mul _).symm
      _ = _root_.Ideal.map f v.asIdeal * _root_.Ideal.map f K₀ := by
          rw [integer_map_asIdeal_eq_top K S hv]
      _ = _root_.Ideal.map f (v.asIdeal * K₀) := (_root_.Ideal.map_mul f v.asIdeal K₀).symm
      _ = _root_.Ideal.map f J := by rw [← hK₀]
      _ = I := integer_map_comap_eq K S I
  have hleK₀ : K₀ ≤ v.asIdeal * K₀ := by
    have hKJ : K₀ ≤ J := _root_.Ideal.le_comap_map.trans (_root_.Ideal.comap_mono hmap.le)
    rwa [← hK₀]
  have heq : v.asIdeal * K₀ = ⊤ * K₀ := by
    rw [_root_.Ideal.top_mul]
    exact le_antisymm _root_.Ideal.mul_le_right hleK₀
  exact v.isPrime.ne_top (mul_right_cancel₀ hK₀_ne heq)

/-- If a Dedekind domain `R` has finite quotients, then every ring of `S`-integers
`S.integer K` in its fraction field `K` also has finite quotients. -/
theorem hasFiniteQuotients {R : Type*} [_root_.CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {S : _root_.Set (HeightOneSpectrum R)} :
    Ring.HasFiniteQuotients (S.integer K) :=
  ⟨fun {I} hI ↦ by
    set f := algebraMap R (S.integer K)
    let J : _root_.Ideal R := I.comap f
    have hJ : J ≠ ⊥ := integer_comap_ne_bot K S hI
    have hfinJ : Finite (R ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
    have hsurj : Function.Surjective (_root_.Ideal.quotientMap I f le_rfl) := by
      intro y
      obtain ⟨x, rfl⟩ := _root_.Ideal.Quotient.mk_surjective y
      let D : _root_.Ideal R := Algebra.denIdeal K (x : K)
      have hD : D ≠ ⊥ := Algebra.denIdeal_ne_bot K (nonZeroDivisors R) (x : K)
      have hcop : IsCoprime D J := by
        rw [_root_.Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        obtain ⟨M, hM, hle⟩ := _root_.Ideal.exists_le_maximal _ hne
        have hDM : D ≤ M := le_sup_left.trans hle
        have hJM : J ≤ M := le_sup_right.trans hle
        have hM0 : M ≠ ⊥ := fun h0 ↦ hD (le_bot_iff.mp (h0 ▸ hDM))
        let v : HeightOneSpectrum R := ⟨M, hM.isPrime, hM0⟩
        have hvS : v ∈ S := by
          by_contra hvn
          exact denIdeal_not_le K ((_root_.Set.mem_integer_iff K S).mp x.2 v hvn) hDM
        exact not_comap_le_asIdeal_of_mem hI hvS hJM
      obtain ⟨b, hbD, hbJ⟩ := _root_.Ideal.isCoprime_iff_exists_mem_and_sub_one_mem.mp hcop
      obtain ⟨a, ha⟩ := (Algebra.mem_denIdeal_iff K).mp hbD
      have hfx : f b * x = f a := Subtype.ext <| by
        rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, ha]
      have hfb1 : _root_.Ideal.Quotient.mk I (f b) = 1 :=
        (_root_.Ideal.Quotient.mk_eq_one_iff_sub_mem (f b)).mpr (by
          change f b - (1 : S.integer K) ∈ I
          rw [← map_one f, ← map_sub]
          exact _root_.Ideal.mem_comap.mp hbJ)
      refine ⟨_root_.Ideal.Quotient.mk J a, ?_⟩
      rw [_root_.Ideal.quotientMap_mk, ← hfx, map_mul, hfb1, one_mul]
    exact Finite.of_surjective _ hsurj⟩

/-- If `S` is a finite set of height-one primes of the ring of integers `𝓞 K` of a number field
`K` and the unit group `(S.integer K)ˣ` is infinite, then `(S.integer K)ˣ` contains an element
of infinite order. -/
theorem exists_unit_not_isOfFinOrder_of_infinite {K : Type*} [Field K] [NumberField K]
    {S : _root_.Set (HeightOneSpectrum (𝓞 K))} [Finite S] (hinf : Infinite (S.integer K)ˣ) :
    ∃ v : (S.integer K)ˣ, ¬ IsOfFinOrder v := by
  by_contra! htor
  have hfg : Group.FG (S.integer K)ˣ :=
    Group.fg_of_surjective (f := (_root_.Set.unitEquivUnitsInteger S K).toMonoidHom)
      (_root_.Set.unitEquivUnitsInteger S K).surjective
  have hfin : Finite (S.integer K)ˣ := CommGroup.finite_of_fg_isMulTorsion _ htor
  exact hinf.false

end PaperLib.Set.integer

/-! ### 3. Concrete Identifications: `Localization.Away (p : ℤ)` and `ℤ_[p]` -/

namespace PaperLib.Localization.Away

private lemma hasFiniteQuotients_of_ringEquiv {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    [Ring.HasFiniteQuotients R] (e : R ≃+* S) : Ring.HasFiniteQuotients S where
  finiteQuotient {I} hI := by
    let J : _root_.Ideal R := I.comap e.toRingHom
    have hJ : J ≠ ⊥ := by
      intro hbot
      apply hI
      rw [← _root_.Ideal.map_comap_of_surjective e.toRingHom e.surjective I]
      change _root_.Ideal.map e.toRingHom J = ⊥
      rw [hbot, _root_.Ideal.map_bot]
    have hfin : Finite (R ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
    have heq : I = J.map e.toRingHom :=
      (_root_.Ideal.map_comap_of_surjective e.toRingHom e.surjective I).symm
    exact Finite.of_equiv _ (_root_.Ideal.quotientEquiv J I e heq).toEquiv

private lemma inv_natGenerator_mem_sInteger (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((Rat.HeightOneSpectrum.natGenerator v : ℚ)⁻¹) ∈
      ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ := by
  rw [_root_.Set.mem_integer_iff]
  intro w hw
  have hwv : w ≠ v := by simpa only [_root_.Set.mem_singleton_iff] using hw
  rw [map_inv₀, Rat.HeightOneSpectrum.valuation_natGenerator_of_ne hwv, inv_one]

private lemma exists_eq_pow_of_prime_dvd {p n : ℕ} (hn : n ≠ 0)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ = p) : ∃ k : ℕ, n = p ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨0, rfl⟩
    · have hp_fac : n.minFac.Prime := Nat.minFac_prime hn1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hpeq : n.minFac = p := h n.minFac hp_fac hdvd
      rw [hpeq] at hdvd hp_fac
      obtain ⟨m, rfl⟩ := hdvd
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp_fac.one_lt
      obtain ⟨k, hk⟩ := ih m hmlt hm0 fun ℓ hℓ hℓm ↦ h ℓ hℓ (hℓm.trans (dvd_mul_left m p))
      exact ⟨k + 1, by rw [hk, pow_succ']⟩

private noncomputable def toSIntegerRat {p : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) :
    _root_.Localization.Away (p : ℤ) →+*
      ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ :=
  let A : Type _ := ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ
  have hp_prime : p.Prime := hv ▸ Rat.HeightOneSpectrum.prime_natGenerator v
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hmem : (p : ℚ)⁻¹ ∈ ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ :=
    hv ▸ inv_natGenerator_mem_sInteger v
  have hunit : IsUnit (Int.castRingHom A (p : ℤ)) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(p : ℚ)⁻¹, hmem⟩, Subtype.ext ?_⟩
    change ((p : ℚ) * (p : ℚ)⁻¹ : ℚ) = 1
    exact mul_inv_cancel₀ hpQ
  _root_.Localization.awayLift (Int.castRingHom A) (p : ℤ) hunit

private lemma toSIntegerRat_algebraMap {p : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) (n : ℤ) :
    toSIntegerRat hv (algebraMap ℤ (_root_.Localization.Away (p : ℤ)) n) =
      (n : ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) := by
  dsimp only [toSIntegerRat, _root_.Localization.awayLift]
  rw [IsLocalization.Away.lift_eq]
  rfl

private lemma localization_mk_pow_eq (x : ℤ) (a : ℤ) (k : ℕ) :
    _root_.Localization.mk a (Submonoid.pow x k) =
      algebraMap ℤ (_root_.Localization.Away x) a * (IsLocalization.Away.invSelf x) ^ k := by
  rw [_root_.Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  rw [IsLocalization.Away.invSelf, ← IsLocalization.mk'_pow]
  simp only [one_pow]
  rfl

/-- Canonical ring isomorphism between `Localization.Away (p : ℤ)` and the `{v}`-integers of `ℚ`,
where `v` is the height-one prime of `𝓞 ℚ` with rational prime generator `p`. -/
noncomputable def ringEquivSIntegerRat {p : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) :
    _root_.Localization.Away (p : ℤ) ≃+*
      ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ := by
  let φ := toSIntegerRat hv
  have hinj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    obtain ⟨k, a, hza⟩ := IsLocalization.Away.surj (p : ℤ) z
    have hfa : (a : ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) = 0 := by
      have hz' := congrArg φ hza
      rw [map_mul, hz, zero_mul, toSIntegerRat_algebraMap] at hz'
      exact hz'.symm
    have ha0 : a = 0 := by
      have haQ : (a : ℚ) = 0 := congrArg Subtype.val hfa
      exact Int.cast_injective haQ
    rw [ha0, map_zero] at hza
    exact (IsLocalization.Away.algebraMap_pow_isUnit (p : ℤ) k).mul_left_eq_zero.mp hza
  have hsurj : Function.Surjective φ := by
    intro x
    let q : ℚ := (x : ℚ)
    have hprime_den : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q.den → ℓ = p := by
      intro ℓ hℓ hdvd
      by_contra hne
      let w : HeightOneSpectrum (𝓞 ℚ) :=
        (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩
      have hw_gen : Rat.HeightOneSpectrum.natGenerator w = ℓ :=
        congrArg Subtype.val
          (Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)) ⟨ℓ, hℓ⟩)
      have hw_ne : w ≠ v := fun hweq ↦ hne (by rw [← hw_gen, hweq, hv])
      have hval : w.valuation ℚ q ≤ 1 :=
        (_root_.Set.mem_integer_iff ℚ {v}).mp x.2 w
          (by simpa only [_root_.Set.mem_singleton_iff] using hw_ne)
      rw [Rat.valuation_le_one_iff_den, Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
        Rat.HeightOneSpectrum.absNorm_asIdeal, hw_gen] at hval
      exact hval hdvd
    obtain ⟨k, hk⟩ := exists_eq_pow_of_prime_dvd q.den_nz hprime_den
    refine ⟨_root_.Localization.mk q.num (Submonoid.pow (p : ℤ) k), Subtype.ext ?_⟩
    have hinv : ((toSIntegerRat hv (IsLocalization.Away.invSelf (p : ℤ)) :
        ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) : ℚ) = (p : ℚ)⁻¹ := by
      have hm := congrArg (fun t ↦ ((toSIntegerRat hv t :
        ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) : ℚ))
        (IsLocalization.Away.mul_invSelf (p : ℤ))
      rw [map_mul, map_one, Subalgebra.coe_mul, Subalgebra.coe_one,
        toSIntegerRat_algebraMap] at hm
      exact eq_inv_of_mul_eq_one_right hm
    change ((toSIntegerRat hv (_root_.Localization.mk q.num (Submonoid.pow (p : ℤ) k)) :
      ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) : ℚ) = q
    rw [localization_mk_pow_eq, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
      toSIntegerRat_algebraMap, hinv]
    change (q.num : ℚ) * ((p : ℚ)⁻¹) ^ k = q
    rw [inv_pow, ← div_eq_mul_inv, ← Nat.cast_pow, ← hk]
    exact q.num_div_den
  exact RingEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Coercion to `ℚ` of `PaperLib.Localization.Away.ringEquivSIntegerRat` on an integer image. -/
theorem coe_ringEquivSIntegerRat_algebraMap {p : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) (n : ℤ) :
    ((ringEquivSIntegerRat hv (algebraMap ℤ (_root_.Localization.Away (p : ℤ)) n) :
      ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) : ℚ) = n := by
  change ((toSIntegerRat hv (algebraMap ℤ _ n) :
    ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) : ℚ) = n
  rw [toSIntegerRat_algebraMap]
  rfl

/-- Application of `PaperLib.Localization.Away.ringEquivSIntegerRat` to an integer image
`algebraMap ℤ (Localization.Away (p : ℤ)) n`. -/
theorem ringEquivSIntegerRat_apply_algebraMap {p : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) (n : ℤ) :
    ringEquivSIntegerRat hv (algebraMap ℤ (_root_.Localization.Away (p : ℤ)) n) =
      (n : ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) :=
  Subtype.ext (coe_ringEquivSIntegerRat_algebraMap hv n)

/-- Coercion to `ℚ` of `PaperLib.Localization.Away.ringEquivSIntegerRat` on `invSelf (p : ℤ)`. -/
@[simp]
theorem coe_ringEquivSIntegerRat_invSelf {p : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) :
    ((ringEquivSIntegerRat hv (IsLocalization.Away.invSelf (p : ℤ)) :
      ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) : ℚ) = (p : ℚ)⁻¹ := by
  have hm := congrArg (fun t ↦ ((ringEquivSIntegerRat hv t :
    ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) : ℚ))
    (IsLocalization.Away.mul_invSelf (p : ℤ))
  rw [map_mul, map_one, Subalgebra.coe_mul, Subalgebra.coe_one,
    coe_ringEquivSIntegerRat_algebraMap] at hm
  exact eq_inv_of_mul_eq_one_right hm

/-- Coercion to `ℚ` of `PaperLib.Localization.Away.ringEquivSIntegerRat` on a fraction
`a / p ^ k`. -/
theorem coe_ringEquivSIntegerRat_mk {p : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) (a : ℤ) (k : ℕ) :
    ((ringEquivSIntegerRat hv (_root_.Localization.mk a (Submonoid.pow (p : ℤ) k)) :
      ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) : ℚ) = (a : ℚ) / (p : ℚ) ^ k := by
  rw [localization_mk_pow_eq, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
    coe_ringEquivSIntegerRat_algebraMap, coe_ringEquivSIntegerRat_invSelf, inv_pow,
    div_eq_mul_inv]

/-- Characterization of `PaperLib.Localization.Away.ringEquivSIntegerRat` on a localization
fraction `a / p ^ k`: multiplying its image by `p ^ k` in `({v}).integer ℚ` yields `(a : ℤ)`. -/
theorem ringEquivSIntegerRat_apply {p : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) (a : ℤ) (k : ℕ) :
    ringEquivSIntegerRat hv (_root_.Localization.mk a (Submonoid.pow (p : ℤ) k)) *
      (p : ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) ^ k =
      (a : ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) := by
  apply Subtype.ext
  have hp_prime : p.Prime := hv ▸ Rat.HeightOneSpectrum.prime_natGenerator v
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_ringEquivSIntegerRat_mk]
  change ((a : ℚ) / (p : ℚ) ^ k) * (p : ℚ) ^ k = (a : ℚ)
  exact div_mul_cancel₀ (a : ℚ) (pow_ne_zero k hpQ)

/-- Inverse of `PaperLib.Localization.Away.ringEquivSIntegerRat` on an integer cast. -/
theorem ringEquivSIntegerRat_symm_intCast {p : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : Rat.HeightOneSpectrum.natGenerator v = p) (n : ℤ) :
    (ringEquivSIntegerRat hv).symm (n : ({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) =
      algebraMap ℤ (_root_.Localization.Away (p : ℤ)) n := by
  apply (ringEquivSIntegerRat hv).injective
  rw [RingEquiv.apply_symm_apply]
  exact (ringEquivSIntegerRat_apply_algebraMap hv n).symm

/-- For every rational prime `p`, the ring `Localization.Away (p : ℤ)` has finite quotients. -/
theorem hasFiniteQuotients_natPrime {p : ℕ} [hp : Fact p.Prime] :
    Ring.HasFiniteQuotients (_root_.Localization.Away (p : ℤ)) := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩
  have hv : Rat.HeightOneSpectrum.natGenerator v = p :=
    congrArg Subtype.val
      (Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)) ⟨p, hp.out⟩)
  have _ : Ring.HasFiniteQuotients (({v} : _root_.Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) :=
    PaperLib.Set.integer.hasFiniteQuotients
  exact hasFiniteQuotients_of_ringEquiv (ringEquivSIntegerRat hv).symm

/-- For every rational prime `p`, the unit group `(Localization.Away (p : ℤ))ˣ` is infinite. -/
theorem infinite_units_natPrime {p : ℕ} [hp : Fact p.Prime] :
    Infinite (_root_.Localization.Away (p : ℤ))ˣ := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
  let u : (_root_.Localization.Away (p : ℤ))ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (p : ℤ)).unit
  refine Infinite.of_injective (fun n : ℕ ↦ u ^ n) fun m n hmn ↦ ?_
  have hinj : Function.Injective (algebraMap ℤ (_root_.Localization.Away (p : ℤ))) :=
    IsLocalization.injective (_root_.Localization.Away (p : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hpZ)
  have hpow : (p : ℤ) ^ m = (p : ℤ) ^ n := by
    apply hinj
    have hval := congrArg Units.val hmn
    simpa only [Units.val_pow_eq_pow_val, u, IsUnit.unit_spec, map_pow] using hval
  have hpowN : p ^ m = p ^ n := Int.natCast_inj.mp (by simpa only [Int.natCast_pow] using hpow)
  exact Nat.pow_right_injective hp.out.two_le hpowN

/-- For every rational prime `p`, `(Localization.Away (p : ℤ))ˣ` contains an element of infinite
multiplicative order. -/
theorem exists_unit_not_isOfFinOrder_natPrime {p : ℕ} [hp : Fact p.Prime] :
    ∃ v : (_root_.Localization.Away (p : ℤ))ˣ, ¬ IsOfFinOrder v := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
  let u : (_root_.Localization.Away (p : ℤ))ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (p : ℤ)).unit
  refine ⟨u, fun hfin ↦ ?_⟩
  obtain ⟨k, hkpos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hinj : Function.Injective (algebraMap ℤ (_root_.Localization.Away (p : ℤ))) :=
    IsLocalization.injective (_root_.Localization.Away (p : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hpZ)
  have hpow : (p : ℤ) ^ k = 1 := by
    apply hinj
    have hval := congrArg Units.val hk
    simpa only [Units.val_pow_eq_pow_val, u, IsUnit.unit_spec, Units.val_one, map_pow,
      map_one] using hval
  have hpowN : p ^ k = 1 :=
    Int.natCast_inj.mp (by simpa only [Int.natCast_pow, Nat.cast_one] using hpow)
  exact (one_lt_pow₀ hp.out.one_lt hkpos.ne').ne' hpowN

end PaperLib.Localization.Away

namespace PaperLib.PadicInt

/-- For every rational prime `p`, `ℤ_[p]` has finite quotients. -/
theorem hasFiniteQuotients {p : ℕ} [Fact p.Prime] : Ring.HasFiniteQuotients ℤ_[p] := by
  have _ : Finite (_root_.IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv _ (_root_.PadicInt.residueField (p := p)).symm.toEquiv
  exact TauCeti.IsDiscreteValuationRing.hasFiniteQuotients

/-- For every rational prime `p`, the element `((p + 1 : ℤ) : ℤ_[p])` is a unit of infinite order
in `ℤ_[p]ˣ`. -/
theorem exists_unit_not_isOfFinOrder {p : ℕ} [hp : Fact p.Prime] :
    ∃ v : ℤ_[p]ˣ, ¬ IsOfFinOrder v := by
  have hnorm : ‖((p + 1 : ℤ) : ℤ_[p])‖ = 1 := by
    norm_cast
    rw [_root_.PadicInt.norm_natCast_eq_one_iff]
    simpa only [add_comm] using (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left p)).symm
  have hu : IsUnit ((p + 1 : ℤ) : ℤ_[p]) := _root_.PadicInt.isUnit_iff.mpr hnorm
  refine ⟨hu.unit, fun hfin ↦ ?_⟩
  obtain ⟨k, hkpos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hcast : (((p + 1 : ℤ) ^ k : ℤ) : ℤ_[p]) = (1 : ℤ_[p]) := by
    have hval := congrArg Units.val hk
    simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one, Int.cast_pow] using hval
  have hpowZ : (p + 1 : ℤ) ^ k = 1 := (_root_.PadicInt.intCast_eq _ 1).mp hcast
  have hpowN : (p + 1) ^ k = 1 :=
    Int.natCast_inj.mp (by simpa only [Int.natCast_pow, Nat.cast_add, Nat.cast_one] using hpowZ)
  exact (one_lt_pow₀ (Nat.lt_add_of_pos_left hp.out.pos) hkpos.ne').ne' hpowN

end PaperLib.PadicInt

/-! ### 4. Compact Hausdorff Integral Domains with Finite Quotients -/

namespace PaperLib.Ideal

/-- In a compact Hausdorff topological commutative ring with finite quotients, every nonzero ideal
is open. -/
theorem isOpen_of_ne_bot_of_compactSpace_hasFiniteQuotients {R : Type*} [_root_.CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Ring.HasFiniteQuotients R] {I : _root_.Ideal R} (hI : I ≠ ⊥) :
    IsOpen (I : _root_.Set R) := by
  have _ : I.toAddSubgroup.FiniteIndex := _root_.Ideal.finiteIndex hI
  exact I.toAddSubgroup.isOpen_of_isClosed_of_finiteIndex (IsNoetherianRing.isClosed_ideal I)

/-- In a compact Hausdorff topological commutative ring with finite quotients, every nonzero ideal
is clopen (both closed and open). -/
theorem isClopen_of_ne_bot_of_compactSpace_hasFiniteQuotients {R : Type*} [_root_.CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Ring.HasFiniteQuotients R] {I : _root_.Ideal R} (hI : I ≠ ⊥) :
    IsClopen (I : _root_.Set R) :=
  ⟨IsNoetherianRing.isClosed_ideal I, isOpen_of_ne_bot_of_compactSpace_hasFiniteQuotients hI⟩

end PaperLib.Ideal

namespace PaperLib.IsLocalRing

/-- Every compact Hausdorff topological commutative integral domain with finite quotients is a
local ring. -/
theorem of_compactSpace_isDomain_hasFiniteQuotients {R : Type*} [_root_.CommRing R] [IsDomain R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Ring.HasFiniteQuotients R] : _root_.IsLocalRing R := by
  refine _root_.IsLocalRing.of_unique_max_ideal ?_
  obtain ⟨M, hM⟩ := _root_.Ideal.exists_maximal R
  refine ⟨M, hM, fun N hN ↦ ?_⟩
  by_contra hne
  have hcop : IsCoprime M N := _root_.Ideal.isCoprime_of_isMaximal (Ne.symm hne)
  let t : ℕ → _root_.Set R := fun n ↦
    ((M ^ n : _root_.Ideal R) : _root_.Set R) ∩ {x : R | 1 - x ∈ (N ^ n : _root_.Ideal R)}
  have ht_dec : ∀ n : ℕ, t (n + 1) ⊆ t n := fun n x hx ↦
    ⟨_root_.Ideal.pow_le_pow_right (Nat.le_succ n) hx.1,
      _root_.Ideal.pow_le_pow_right (Nat.le_succ n) hx.2⟩
  have ht_nonempty : ∀ n : ℕ, (t n).Nonempty := by
    intro n
    obtain ⟨a, ha, b, hb, hab⟩ := (hcop.pow (m := n) (n := n)).exists
    refine ⟨a, ha, ?_⟩
    have h1a : 1 - a = b := sub_eq_iff_eq_add.mpr (hab.symm.trans (add_comm a b))
    change 1 - a ∈ N ^ n
    rw [h1a]
    exact hb
  have ht_closed : ∀ n : ℕ, IsClosed (t n) := fun n ↦
    (IsNoetherianRing.isClosed_ideal (M ^ n)).inter
      ((IsNoetherianRing.isClosed_ideal (N ^ n)).preimage (continuous_const.sub continuous_id))
  have ht0_compact : IsCompact (t 0) := (ht_closed 0).isCompact
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t ht_dec ht_nonempty ht0_compact ht_closed
  have hxM : x ∈ ⨅ n : ℕ, M ^ n :=
    _root_.Ideal.mem_iInf.mpr fun n ↦ (_root_.Set.mem_iInter.mp hx n).1
  have hxN : 1 - x ∈ ⨅ n : ℕ, N ^ n :=
    _root_.Ideal.mem_iInf.mpr fun n ↦ (_root_.Set.mem_iInter.mp hx n).2
  rw [_root_.Ideal.iInf_pow_eq_bot_of_isDomain (I := M) hM.ne_top, _root_.Ideal.mem_bot] at hxM
  rw [_root_.Ideal.iInf_pow_eq_bot_of_isDomain (I := N) hN.ne_top, _root_.Ideal.mem_bot] at hxN
  rw [hxM, sub_zero] at hxN
  exact one_ne_zero hxN

/-- Sharpness of the integral-domain hypothesis in
`PaperLib.IsLocalRing.of_compactSpace_isDomain_hasFiniteQuotients`:
`ZMod 6` is compact Hausdorff with finite quotients, yet is not a local ring. -/
theorem not_isLocalRing_zmod_six : ¬ _root_.IsLocalRing (ZMod 6) := by
  intro h
  have hunit : IsUnit (2 : ZMod 6) ∨ IsUnit (3 : ZMod 6) :=
    _root_.IsLocalRing.isUnit_or_isUnit_of_isUnit_add (show IsUnit ((2 : ZMod 6) + (3 : ZMod 6)) by
      have h5 : (2 : ZMod 6) + 3 = -1 := by decide
      rw [h5]
      exact isUnit_one.neg)
  rcases hunit with h2 | h3
  · obtain ⟨u, hu⟩ := h2
    have h1 : (2 : ZMod 6) * ((u⁻¹ : (ZMod 6)ˣ) : ZMod 6) = 1 := by
      rw [← hu, Units.mul_inv]
    have h6 : (2 : ZMod 6) * 3 = 0 := by decide
    have hz : (3 : ZMod 6) = 0 := by
      calc
        (3 : ZMod 6) = 1 * 3 := (one_mul 3).symm
        _ = ((2 : ZMod 6) * ((u⁻¹ : (ZMod 6)ˣ) : ZMod 6)) * 3 := by rw [h1]
        _ = ((2 : ZMod 6) * 3) * ((u⁻¹ : (ZMod 6)ˣ) : ZMod 6) := by ring
        _ = 0 := by rw [h6, zero_mul]
    exact absurd hz (by decide)
  · obtain ⟨u, hu⟩ := h3
    have h1 : (3 : ZMod 6) * ((u⁻¹ : (ZMod 6)ˣ) : ZMod 6) = 1 := by
      rw [← hu, Units.mul_inv]
    have h6 : (3 : ZMod 6) * 2 = 0 := by decide
    have hz : (2 : ZMod 6) = 0 := by
      calc
        (2 : ZMod 6) = 1 * 2 := (one_mul 2).symm
        _ = ((3 : ZMod 6) * ((u⁻¹ : (ZMod 6)ˣ) : ZMod 6)) * 2 := by rw [h1]
        _ = ((3 : ZMod 6) * 2) * ((u⁻¹ : (ZMod 6)ˣ) : ZMod 6) := by ring
        _ = 0 := by rw [h6, zero_mul]
    exact absurd hz (by decide)

/-- Sharpness of compactness in `PaperLib.IsLocalRing.of_compactSpace_isDomain_hasFiniteQuotients`:
`ℤ` is an integral domain with finite quotients, yet is not a local ring. -/
theorem not_isLocalRing_int : ¬ _root_.IsLocalRing ℤ := by
  intro h
  have hunit : IsUnit (2 : ℤ) ∨ IsUnit (-1 + -2 : ℤ) :=
    _root_.IsLocalRing.isUnit_or_isUnit_of_isUnit_add (show IsUnit ((2 : ℤ) + (-1 + -2 : ℤ)) by
      have h1 : (2 : ℤ) + (-1 + -2 : ℤ) = -1 := by omega
      rw [h1]
      exact isUnit_one.neg)
  rcases hunit with h2 | h3
  · rw [Int.isUnit_iff] at h2
    omega
  · have hneg3 : (-1 + -2 : ℤ) = -3 := by omega
    rw [hneg3, Int.isUnit_iff] at h3
    omega

end PaperLib.IsLocalRing
