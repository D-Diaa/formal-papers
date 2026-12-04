/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DiscreteValuationRing.CohenRing
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Finite-Type Unramified Cohen Ring Presentations for Artin Approximation

This module packages the finite-type unramified Cohen ring presentation `(Λ₁, V, Λ)` for any
finite field `k` of prime characteristic `p = ringChar k` on top of
`PaperLib.UnramifiedCohenRing`:
- `base` (`Λ₁`): a finite-type `ℤ`-domain of characteristic `0` with `base ⧸ (p) ≃+* k`,
- `dvr` (`V = (base)_(p)`): an unramified discrete valuation ring with uniformizer `p` and
  residue field `k`,
- `ring` (`Λ = V̂`): its `(p)`-adic completion, forming a `PaperLib.UnramifiedCohenRing k`.

It also specializes `PaperLib.UnramifiedCohenRing.existsUnique_hom_of_isAdicComplete` to every
object of `TauCeti.Deformation.ArtinLocalAlg.{0, u} ℤ k` for any perfect field `k` of prime
characteristic.

## Main declarations

- `PaperLib.UnramifiedCohenRing.existsUnique_hom_artinLocalAlg`: unique lifting from any
  unramified Cohen ring `C` of a perfect field `k` to any object of `ArtinLocalAlg.{0, u} ℤ k`.
- `PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing`: finite-type `(Λ₁, V, Λ)` presentation
  extending `PaperLib.UnramifiedCohenRing.{u, u} k`.
- `PaperLib.AlgebraicGeometry.Stack.mkFiniteTypeCohenRing`: canonical construction of
  `FiniteTypeCohenRing k` for any finite field `k`.
- `PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing.charZeroDVR`,
  `PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing.irreducible_ringChar_dvr`: derived
  characteristic-zero and uniformizer properties on `C.dvr`.

## References

- M. Artin, *Algebraic approximation of structures over complete local rings*,
  *Publ. Math. IHÉS* **36** (1969), 23–58.
- M. Artin, *Versal deformations and algebraic stacks*,
  *Invent. Math.* **27** (1974), 165–189.
- H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1987.
- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge Univ. Press, 1997.

## Tags

Cohen ring, finite-type presentation, discrete valuation ring, Artin local algebra
-/

public section

open IsLocalRing Polynomial

universe u v

namespace PaperLib

namespace UnramifiedCohenRing

/-- Every Artinian local `ℤ`-algebra with perfect residue field `k` admits a unique ring
homomorphism from `C.ring` compatible with the augmentation to `k`. -/
theorem existsUnique_hom_artinLocalAlg {k : Type u} [Field k] [PerfectField k]
    (C : UnramifiedCohenRing.{u, v} k)
    (A : TauCeti.Deformation.ArtinLocalAlg.{0, u} ℤ k) :
    ∃! φ : C.ring →+* A.obj.left, A.augmentation.toRingHom.comp φ = C.residueMap := by
  obtain ⟨N, hN⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A.obj.left).mp inferInstance
  have hpow : _root_.IsLocalRing.maximalIdeal A.obj.left ^ N •
      (⊤ : Submodule A.obj.left A.obj.left) = ⊥ := by
    rw [smul_eq_mul, Ideal.mul_top, hN, Ideal.zero_eq_bot]
  have : IsAdicComplete (_root_.IsLocalRing.maximalIdeal A.obj.left) A.obj.left :=
    TauCeti.isAdicComplete_of_pow_smul_eq_bot hpow
  exact C.existsUnique_hom_of_isAdicComplete A.augmentation.toRingHom A.augmentation_surjective

end UnramifiedCohenRing

namespace AlgebraicGeometry.Stack

/-- A finite-type unramified Cohen ring presentation `(Λ₁, V, Λ)` for a finite field `k` of
characteristic `p = ringChar k`: a finite-type `ℤ`-domain `base` with `base ⧸ (p) ≃+* k`, its
localization `dvr` at `(p)` (an unramified DVR), and its `(p)`-adic completion `ring`
(`PaperLib.UnramifiedCohenRing k`). -/
structure FiniteTypeCohenRing (k : Type u) [Field k] [Finite k] extends
    PaperLib.UnramifiedCohenRing.{u, u} k where
  /-- Finite-type `ℤ`-domain `Λ₁` with `Λ₁ ⧸ (p) ≃+* k`. -/
  base : Type u
  /-- Commutative ring structure on `base`. -/
  [commRingBase : CommRing base]
  /-- Integrity of `base`. -/
  [isDomainBase : IsDomain base]
  /-- Characteristic zero of `base`. -/
  [charZeroBase : CharZero base]
  /-- `base` is a finite-type `ℤ`-algebra. -/
  [finiteTypeBase : Algebra.FiniteType ℤ base]
  /-- Maximality of `(p)` in `base`. -/
  [isMaximalBasePrime : (Ideal.span {(ringChar k : base)}).IsMaximal]
  /-- Residue isomorphism `base ⧸ (p) ≃+* k`. -/
  baseModPrimeEquiv : base ⧸ Ideal.span {(ringChar k : base)} ≃+* k
  /-- Localization `V = (base)_(p)`, an unramified discrete valuation ring. -/
  dvr : Type u
  /-- Commutative ring structure on `dvr`. -/
  [commRingDVR : CommRing dvr]
  /-- Integrity of `dvr`. -/
  [isDomainDVR : IsDomain dvr]
  /-- Discrete valuation ring structure on `dvr`. -/
  [isDiscreteValuationRingDVR : IsDiscreteValuationRing dvr]
  /-- Canonical `base`-algebra structure on `dvr`. -/
  [algebraBaseDVR : Algebra base dvr]
  /-- `dvr` is the localization of `base` at `(p)`. -/
  [isLocDVR : IsLocalization.AtPrime dvr (Ideal.span {(ringChar k : base)})]
  /-- Residue field isomorphism `ResidueField dvr ≃+* k`. -/
  residueDVR : _root_.IsLocalRing.ResidueField dvr ≃+* k
  /-- Compatibility of `residueDVR` with `baseModPrimeEquiv`. -/
  residueDVR_comp : ∀ b : base,
    residueDVR (_root_.IsLocalRing.residue dvr (algebraMap base dvr b)) =
      baseModPrimeEquiv (Ideal.Quotient.mk _ b)
  /-- Canonical `dvr`-algebra structure on `ring`. -/
  [algebraDVRRing : Algebra dvr ring]
  /-- The canonical map `dvr →+* ring` is a local homomorphism. -/
  [isLocalHomDVRRing : IsLocalHom (algebraMap dvr ring)]
  /-- Compatibility of `residueRing` with `residueDVR`. -/
  residueRing_comp : ∀ v : dvr,
    residueRing (_root_.IsLocalRing.residue ring (algebraMap dvr ring v)) =
      residueDVR (_root_.IsLocalRing.residue dvr v)

attribute [instance] FiniteTypeCohenRing.commRingBase FiniteTypeCohenRing.isDomainBase
  FiniteTypeCohenRing.charZeroBase FiniteTypeCohenRing.finiteTypeBase
  FiniteTypeCohenRing.isMaximalBasePrime FiniteTypeCohenRing.commRingDVR
  FiniteTypeCohenRing.isDomainDVR FiniteTypeCohenRing.isDiscreteValuationRingDVR
  FiniteTypeCohenRing.algebraBaseDVR FiniteTypeCohenRing.isLocDVR
  FiniteTypeCohenRing.algebraDVRRing FiniteTypeCohenRing.isLocalHomDVRRing

namespace FiniteTypeCohenRing

variable {k : Type u} [Field k] [Finite k] (C : FiniteTypeCohenRing k)

/-- The localization `C.dvr` has characteristic zero. -/
theorem charZeroDVR : CharZero C.dvr :=
  ⟨fun _ _ h ↦ Nat.cast_injective <|
    (IsLocalization.injective C.dvr
      (Ideal.span {(ringChar k : C.base)}).primeCompl_le_nonZeroDivisors)
      (by simpa only [map_natCast] using h)⟩

/-- The maximal ideal of `C.dvr` is generated by `ringChar k`. -/
theorem maximalIdeal_dvr_eq_span_ringChar :
    _root_.IsLocalRing.maximalIdeal C.dvr = Ideal.span {(ringChar k : C.dvr)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal
    (Ideal.span {(ringChar k : C.base)}) C.dvr,
    Ideal.map_span, Set.image_singleton, map_natCast]

/-- `ringChar k` is a uniformizer of `C.dvr`. -/
theorem irreducible_ringChar_dvr : Irreducible (ringChar k : C.dvr) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer (ringChar k : C.dvr)).mpr
    C.maximalIdeal_dvr_eq_span_ringChar

/-- Rewriting lemma for `C.residueDVR_comp`. -/
@[simp, grind =]
theorem residueDVR_comp_base (b : C.base) :
    C.residueDVR (_root_.IsLocalRing.residue C.dvr (algebraMap C.base C.dvr b)) =
      C.baseModPrimeEquiv (Ideal.Quotient.mk _ b) :=
  C.residueDVR_comp b

/-- Rewriting lemma for `C.residueRing_comp`. -/
@[simp, grind =]
theorem residueRing_comp_dvr (v : C.dvr) :
    C.residueRing (_root_.IsLocalRing.residue C.ring (algebraMap C.dvr C.ring v)) =
      C.residueDVR (_root_.IsLocalRing.residue C.dvr v) :=
  C.residueRing_comp v

end FiniteTypeCohenRing

section Construction

private lemma ringChar_prime_of_finite (k : Type u) [Field k] [Finite k] :
    Nat.Prime (ringChar k) := by
  have : CharP k (ringChar k) := ringChar.charP k
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · exact hp
  · exfalso
    have : CharP k 0 := h0 ▸ ringChar.charP k
    have : CharZero k := CharP.charP_to_charZero k
    have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    exact not_finite k

@[instance_reducible]
private noncomputable def instAlgebraZModRingChar (k : Type u) [Field k] :
    Algebra (ZMod (ringChar k)) k :=
  (ZMod.castHom (dvd_refl (ringChar k)) k).toAlgebra

attribute [local instance] instAlgebraZModRingChar

private noncomputable def liftZModPoly {p : ℕ} (g : (ZMod p)[X]) : ℤ[X] :=
  ∑ i ∈ g.support, Polynomial.C ((g.coeff i).val : ℤ) * Polynomial.X ^ i

private lemma map_liftZModPoly {p : ℕ} [NeZero p] (g : (ZMod p)[X]) :
    (liftZModPoly g).map (Int.castRingHom (ZMod p)) = g := by
  classical
  ext i
  rw [Polynomial.coeff_map, liftZModPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [map_sum]
  by_cases hi : i ∈ g.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hni; exact absurd hi hni
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.notMem_support_iff.mp hi).symm
    · intro j hj; simp [show i ≠ j from fun h' ↦ hi (h' ▸ hj)]

private lemma exists_monic_int_lift_minpoly (k : Type u) [Field k] [Finite k] :
    let p := ringChar k
    ∃ (hp : Nat.Prime p) (α : k) (h : ℤ[X]),
      have : Fact p.Prime := ⟨hp⟩
      have : CharP k p := ringChar.charP k
      h.Monic ∧
      Irreducible h ∧
      h.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α ∧
      (∀ x : k, x ∈ Algebra.adjoin (ZMod p) ({α} : Set k)) := by
  classical
  let p := ringChar k
  have hp : Nat.Prime p := ringChar_prime_of_finite k
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := ringChar.charP k
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := kˣ)
  let α : k := u
  have hgen : ∀ x : k, x ∈ Algebra.adjoin (ZMod p) ({α} : Set k) := fun x ↦ by
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    · obtain ⟨n, hn⟩ := hu (Units.mk0 x hx)
      have hα_mem : α ∈ Algebra.adjoin (ZMod p) ({α} : Set k) :=
        Algebra.subset_adjoin (Set.mem_singleton α)
      obtain ⟨r, hr_pos, hr⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
      cases n with
      | ofNat m =>
        have hxm : x = α ^ m := by
          have := congrArg Units.val hn
          simpa [α, zpow_natCast] using this.symm
        rw [hxm]; exact pow_mem hα_mem m
      | negSucc m =>
        have hm_pos : m + 1 ≤ (m + 1) * r := Nat.le_mul_of_pos_right (m + 1) hr_pos
        have hm_inv : u ^ (Int.negSucc m) = u ^ (((m + 1) * r - (m + 1) : ℕ) : ℤ) := by
          rw [zpow_negSucc, zpow_natCast]
          have h1 : u ^ ((m + 1) * r) = 1 := by rw [mul_comm, pow_mul, hr, one_pow]
          have hmul : u ^ ((m + 1) * r - (m + 1)) * u ^ (m + 1) = 1 := by
            rw [← pow_add, Nat.sub_add_cancel hm_pos, h1]
          exact inv_eq_of_mul_eq_one_left hmul
        have hxm : x = α ^ ((m + 1) * r - (m + 1)) := by
          have := congrArg Units.val (hm_inv.symm.trans hn)
          simpa [α, zpow_natCast] using this.symm
        rw [hxm]; exact pow_mem hα_mem _
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  let hbar : (ZMod p)[X] := minpoly (ZMod p) α
  have hbar_monic : hbar.Monic := minpoly.monic hint
  have hbar_irr : Irreducible hbar := minpoly.irreducible hint
  let d := hbar.natDegree
  let tail : ℤ[X] :=
    ∑ i ∈ Finset.range d, Polynomial.C ((hbar.coeff i).val : ℤ) * Polynomial.X ^ i
  let h : ℤ[X] := Polynomial.X ^ d + tail
  have h_deg_lt : tail.degree < (d : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le i _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  have h_monic : h.Monic := Polynomial.monic_X_pow_add h_deg_lt
  have h_map : h.map (Int.castRingHom (ZMod p)) = hbar := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ← Polynomial.lcoeff_apply (R := ℤ) i tail, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [map_add, map_sum]
    by_cases hi : i < d
    · rw [ite_eq_right (Nat.ne_of_lt hi), map_zero, zero_add, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
    · by_cases hid : i = d
      · subst hid
        rw [ite_eq_left rfl, map_one, Finset.sum_eq_zero, add_zero]
        · exact hbar_monic.coeff_natDegree.symm
        · intro j hj; simp [Nat.ne_of_gt (Finset.mem_range.mp hj)]
      · have hgt : d < i := lt_of_le_of_ne (Nat.not_lt.mp hi) (Ne.symm hid)
        rw [ite_eq_right hid, map_zero, zero_add, Finset.sum_eq_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
        · intro j hj; simp [Nat.ne_of_gt (lt_trans (Finset.mem_range.mp hj) hgt)]
  have : (nilradical ℤ).IsPrime := by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot
  have h_irr : Irreducible h :=
    Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
      (Int.castRingHom (ZMod p)) h h_monic (h_map.symm ▸ hbar_irr)
  exact ⟨hp, α, h, h_monic, h_irr, h_map, hgen⟩

private theorem charZero_of_injective {R A : Type*} [CommRing R] [CommRing A] [CharZero A]
    (f : A →+* R) (hf : Function.Injective f) : CharZero R :=
  ⟨fun _ _ h ↦ Nat.cast_injective (hf (by simpa only [map_natCast] using h))⟩

private noncomputable def cohenGen (k : Type u) [Field k] [Finite k] : k :=
  (exists_monic_int_lift_minpoly k).choose_spec.choose

private noncomputable def cohenPoly (k : Type u) [Field k] [Finite k] : ℤ[X] :=
  (exists_monic_int_lift_minpoly k).choose_spec.choose_spec.choose

private lemma cohenPoly_monic (k : Type u) [Field k] [Finite k] : (cohenPoly k).Monic :=
  (exists_monic_int_lift_minpoly k).choose_spec.choose_spec.choose_spec.1

private lemma cohenPoly_irreducible (k : Type u) [Field k] [Finite k] :
    Irreducible (cohenPoly k) :=
  (exists_monic_int_lift_minpoly k).choose_spec.choose_spec.choose_spec.2.1

private lemma cohenPoly_map (k : Type u) [Field k] [Finite k] :
    have : Fact (ringChar k).Prime := ⟨(exists_monic_int_lift_minpoly k).choose⟩
    have : CharP k (ringChar k) := ringChar.charP k
    (cohenPoly k).map (Int.castRingHom (ZMod (ringChar k))) =
      minpoly (ZMod (ringChar k)) (cohenGen k) :=
  (exists_monic_int_lift_minpoly k).choose_spec.choose_spec.choose_spec.2.2.1

private lemma cohenGen_adjoin (k : Type u) [Field k] [Finite k] :
    have : Fact (ringChar k).Prime := ⟨(exists_monic_int_lift_minpoly k).choose⟩
    have : CharP k (ringChar k) := ringChar.charP k
    ∀ x : k, x ∈ Algebra.adjoin (ZMod (ringChar k)) ({cohenGen k} : Set k) :=
  (exists_monic_int_lift_minpoly k).choose_spec.choose_spec.choose_spec.2.2.2

private noncomputable abbrev cohenBase0 (k : Type u) [Field k] [Finite k] : Type :=
  ℤ[X] ⧸ Ideal.span {cohenPoly k}

private noncomputable abbrev cohenBase (k : Type u) [Field k] [Finite k] : Type u :=
  ULift.{u} (cohenBase0 k)

private instance instIsDomainCohenBase0 (k : Type u) [Field k] [Finite k] :
    IsDomain (cohenBase0 k) := by
  have h_prime : Prime (cohenPoly k) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (cohenPoly_irreducible k)
  exact (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime h_prime.ne_zero).mpr h_prime)

private instance instIsDomainCohenBase (k : Type u) [Field k] [Finite k] :
    IsDomain (cohenBase k) :=
  Function.Injective.isDomain (ULift.ringEquiv (R := cohenBase0 k)).toRingHom
    (ULift.ringEquiv (R := cohenBase0 k)).injective

private instance instCharZeroCohenBase0 (k : Type u) [Field k] [Finite k] :
    CharZero (cohenBase0 k) := by
  classical
  let p := ringChar k
  have hp : Nat.Prime p := (exists_monic_int_lift_minpoly k).choose
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := ringChar.charP k
  have hdeg_pos : 0 < (cohenPoly k).natDegree := by
    have hd : 0 < (minpoly (ZMod p) (cohenGen k)).natDegree :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (cohenGen k))
    have hdeg_eq : (minpoly (ZMod p) (cohenGen k)).natDegree = (cohenPoly k).natDegree := by
      rw [← cohenPoly_map k]; exact (cohenPoly_monic k).natDegree_map (Int.castRingHom (ZMod p))
    omega
  refine ⟨fun m n hmn ↦ ?_⟩
  have hsub : Polynomial.C ((m : ℤ) - (n : ℤ)) ∈ Ideal.span {cohenPoly k} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, Polynomial.C_eq_natCast,
      Polynomial.C_eq_natCast, map_natCast, map_natCast, sub_eq_zero]
    exact hmn
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hsub
  have hq0 : q = 0 := by
    by_contra hqne
    have h1 : (cohenPoly k * q).natDegree = (cohenPoly k).natDegree + q.natDegree :=
      (cohenPoly_monic k).natDegree_mul' hqne
    have h2 : (Polynomial.C ((m : ℤ) - (n : ℤ))).natDegree = 0 := Polynomial.natDegree_C _
    rw [hq, h1] at h2; omega
  rw [hq0, mul_zero] at hq
  have hmnz : (m : ℤ) - (n : ℤ) = 0 := by simpa using congrArg (·.coeff 0) hq
  omega

private instance instCharZeroCohenBase (k : Type u) [Field k] [Finite k] :
    CharZero (cohenBase k) :=
  charZero_of_injective (ULift.ringEquiv (R := cohenBase0 k)).symm.toRingHom
    (ULift.ringEquiv (R := cohenBase0 k)).symm.injective

private instance instFiniteTypeCohenBase (k : Type u) [Field k] [Finite k] :
    Algebra.FiniteType ℤ (cohenBase k) := by
  have h0 : Algebra.FiniteType ℤ (cohenBase0 k) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ (Ideal.span {cohenPoly k}))
      Ideal.Quotient.mk_surjective
  exact Algebra.FiniteType.equiv h0
    (AlgEquiv.ofRingEquiv (f := (ULift.ringEquiv (R := cohenBase0 k)).symm) fun r ↦ by simp)

private lemma intCastRingHom_eq_comp_zmod (k : Type u) [Field k] [Finite k] :
    have : Fact (ringChar k).Prime := ⟨ringChar_prime_of_finite k⟩
    have : CharP k (ringChar k) := ringChar.charP k
    Int.castRingHom k =
      (algebraMap (ZMod (ringChar k)) k).comp (Int.castRingHom (ZMod (ringChar k))) := by
  ext1; simp

private noncomputable def cohenBaseToField (k : Type u) [Field k] [Finite k] :
    cohenBase k →+* k :=
  let hp : Nat.Prime (ringChar k) := (exists_monic_int_lift_minpoly k).choose
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have : CharP k (ringChar k) := ringChar.charP k
  (Ideal.Quotient.lift (Ideal.span {cohenPoly k})
    (Polynomial.eval₂RingHom (Int.castRingHom k) (cohenGen k)) fun f hf ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [map_mul]
      change Polynomial.eval₂ (Int.castRingHom k) (cohenGen k) (cohenPoly k) * _ = 0
      rw [intCastRingHom_eq_comp_zmod k, ← Polynomial.eval₂_map, cohenPoly_map k]
      change aeval (cohenGen k) (minpoly (ZMod (ringChar k)) (cohenGen k)) * _ = 0
      rw [minpoly.aeval (ZMod (ringChar k)) (cohenGen k), zero_mul]).comp
    (ULift.ringEquiv (R := cohenBase0 k)).toRingHom

private lemma cohenBaseToField_surjective (k : Type u) [Field k] [Finite k] :
    Function.Surjective (cohenBaseToField k) := by
  classical
  have : Fact (ringChar k).Prime := ⟨ringChar_prime_of_finite k⟩
  have : CharP k (ringChar k) := ringChar.charP k
  intro y
  have hy : y ∈ (Polynomial.aeval (R := ZMod (ringChar k)) (cohenGen k)).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact cohenGen_adjoin k y
  obtain ⟨g, hg⟩ := hy
  refine ⟨ULift.up (Ideal.Quotient.mk _ (liftZModPoly g)), ?_⟩
  change Polynomial.eval₂ (Int.castRingHom k) (cohenGen k) (liftZModPoly g) = y
  rw [intCastRingHom_eq_comp_zmod k, ← Polynomial.eval₂_map, map_liftZModPoly]
  exact hg

private lemma ker_cohenBaseToField (k : Type u) [Field k] [Finite k] :
    RingHom.ker (cohenBaseToField k) = Ideal.span {(ringChar k : cohenBase k)} := by
  classical
  let p := ringChar k
  have : Fact p.Prime := ⟨ringChar_prime_of_finite k⟩
  have : CharP k p := ringChar.charP k
  apply le_antisymm
  · rintro ⟨x⟩ hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h0 : Polynomial.aeval (cohenGen k) (f.map (Int.castRingHom (ZMod p))) = 0 := by
      change Polynomial.eval₂ (Int.castRingHom k) (cohenGen k) f = 0 at hx
      rwa [intCastRingHom_eq_comp_zmod k, ← Polynomial.eval₂_map] at hx
    obtain ⟨qbar, hqbar⟩ := minpoly.dvd (ZMod p) (cohenGen k) h0
    let qZ : ℤ[X] := liftZModPoly qbar
    have hdiff_map : (f - cohenPoly k * qZ).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, cohenPoly_map k, map_liftZModPoly, hqbar,
        sub_self]
    have hdiv : ∀ i, (p : ℤ) ∣ (f - cohenPoly k * qZ).coeff i := fun i ↦ by
      have hi := congrArg (fun P ↦ P.coeff i) hdiff_map
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hi
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
    let rZ : ℤ[X] := ∑ i ∈ (f - cohenPoly k * qZ).support,
      Polynomial.C ((f - cohenPoly k * qZ).coeff i / (p : ℤ)) * Polynomial.X ^ i
    have hf_eq : f - cohenPoly k * qZ = Polynomial.C (p : ℤ) * rZ := by
      ext i
      rw [Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply (R := ℤ) i rZ, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i ∈ (f - cohenPoly k * qZ).support
      · rw [Finset.sum_eq_single i]
        · rw [ite_eq_left rfl, Int.mul_ediv_cancel' (hdiv i)]
        · intro j _ hji; simp [hji.symm]
        · intro hni; exact absurd hi hni
      · rw [Finset.sum_eq_zero, mul_zero]
        · exact Polynomial.notMem_support_iff.mp hi
        · intro j hj; simp [show i ≠ j from fun h' ↦ hi (h' ▸ hj)]
    have hmk_eq : (ULift.up (Ideal.Quotient.mk (Ideal.span {cohenPoly k}) f) : cohenBase k) =
        (p : cohenBase k) *
          (ULift.up (Ideal.Quotient.mk (Ideal.span {cohenPoly k}) rZ) : cohenBase k) := by
      apply ULift.ext
      have hsub0 : Ideal.Quotient.mk (Ideal.span {cohenPoly k}) (cohenPoly k * qZ) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
      have h1 : Ideal.Quotient.mk (Ideal.span {cohenPoly k}) f =
          Ideal.Quotient.mk (Ideal.span {cohenPoly k}) (f - cohenPoly k * qZ) := by
        rw [map_sub, hsub0, sub_zero]
      change Ideal.Quotient.mk (Ideal.span {cohenPoly k}) f =
        (p : cohenBase0 k) * Ideal.Quotient.mk (Ideal.span {cohenPoly k}) rZ
      rw [h1, hf_eq, map_mul]; simp
    rw [hmk_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

private instance instIsMaximalCohenBasePrime (k : Type u) [Field k] [Finite k] :
    (Ideal.span {(ringChar k : cohenBase k)}).IsMaximal := by
  rw [← ker_cohenBaseToField k]
  exact RingHom.ker_isMaximal_of_surjective _ (cohenBaseToField_surjective k)

private noncomputable abbrev cohenDVR (k : Type u) [Field k] [Finite k] : Type u :=
  Localization.AtPrime (Ideal.span {(ringChar k : cohenBase k)})

private instance instIsDomainCohenDVR (k : Type u) [Field k] [Finite k] :
    IsDomain (cohenDVR k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (cohenDVR k)
    (M := (Ideal.span {(ringChar k : cohenBase k)}).primeCompl)
    (Ideal.span {(ringChar k : cohenBase k)}).primeCompl_le_nonZeroDivisors

private instance instIsNoetherianRingCohenBase (k : Type u) [Field k] [Finite k] :
    IsNoetherianRing (cohenBase k) :=
  Algebra.FiniteType.isNoetherianRing ℤ (cohenBase k)

private instance instIsNoetherianRingCohenDVR (k : Type u) [Field k] [Finite k] :
    IsNoetherianRing (cohenDVR k) :=
  IsLocalization.isNoetherianRing (Ideal.span {(ringChar k : cohenBase k)}).primeCompl
    (cohenDVR k) inferInstance

private instance instCharZeroCohenDVR (k : Type u) [Field k] [Finite k] :
    CharZero (cohenDVR k) :=
  charZero_of_injective (R := cohenDVR k) (algebraMap (cohenBase k) (cohenDVR k))
    (IsLocalization.injective (cohenDVR k)
      (Ideal.span {(ringChar k : cohenBase k)}).primeCompl_le_nonZeroDivisors)

private instance instIsDiscreteValuationRingCohenDVR (k : Type u) [Field k] [Finite k] :
    IsDiscreteValuationRing (cohenDVR k) := by
  have hmax : _root_.IsLocalRing.maximalIdeal (cohenDVR k) =
      Ideal.span {(ringChar k : cohenDVR k)} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal
      (Ideal.span {(ringChar k : cohenBase k)}) (cohenDVR k),
      Ideal.map_span, Set.image_singleton, map_natCast]
  have hnf : ¬ IsField (cohenDVR k) := by
    rw [_root_.IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (ringChar_prime_of_finite k).ne_zero
  exact ((IsDiscreteValuationRing.TFAE (cohenDVR k) hnf).out 5 1).mp
    ((Submodule.isPrincipal_iff _).mpr ⟨(ringChar k : cohenDVR k), hmax⟩)

private noncomputable def mkFiniteTypeCohenRingOfDVR
    {k : Type u} [Field k] [Finite k]
    (B : Type u) [CommRing B] [IsDomain B] [CharZero B] (hft : Algebra.FiniteType ℤ B)
    [(Ideal.span {(ringChar k : B)}).IsMaximal]
    (eBaseMod : B ⧸ Ideal.span {(ringChar k : B)} ≃+* k)
    (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra B V] [IsLocalization.AtPrime V (Ideal.span {(ringChar k : B)})] :
    FiniteTypeCohenRing k :=
  have : Algebra.FiniteType ℤ B := hft
  have : IsRegularLocalRing V := PaperLib.IsRegularLocalRing.of_isDiscreteValuationRing
  have : IsDomain (AdicCompletion (_root_.IsLocalRing.maximalIdeal V) V) :=
    TauCeti.IsRegularLocalRing.isDomain
  have : IsDiscreteValuationRing (AdicCompletion (_root_.IsLocalRing.maximalIdeal V) V) :=
    PaperLib.IsDiscreteValuationRing.isDiscreteValuationRing_adicCompletion
  have hmaxV : _root_.IsLocalRing.maximalIdeal V = Ideal.span {(ringChar k : V)} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(ringChar k : B)}) V,
      Ideal.map_span, Set.image_singleton, map_natCast]
  let eResV : _root_.IsLocalRing.ResidueField V ≃+* k :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal
      (Ideal.span {(ringChar k : B)}) V).toRingEquiv.symm.trans eBaseMod
  let eResBij : _root_.IsLocalRing.ResidueField V ≃+*
      _root_.IsLocalRing.ResidueField (AdicCompletion (_root_.IsLocalRing.maximalIdeal V) V) :=
    RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective V)
  let eResΛ : _root_.IsLocalRing.ResidueField
      (AdicCompletion (_root_.IsLocalRing.maximalIdeal V) V) ≃+* k :=
    eResBij.symm.trans eResV
  { base := B
    baseModPrimeEquiv := eBaseMod
    dvr := V
    residueDVR := eResV
    residueDVR_comp := fun b ↦ by
      change eBaseMod ((IsLocalization.AtPrime.equivQuotMaximalIdeal
        (Ideal.span {(ringChar k : B)}) V).symm
          (Ideal.Quotient.mk (_root_.IsLocalRing.maximalIdeal V) (algebraMap B V b))) = _
      rw [← IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk
        (Ideal.span {(ringChar k : B)}) V b, AlgEquiv.symm_apply_apply]
    ring := AdicCompletion (_root_.IsLocalRing.maximalIdeal V) V
    irreducible_ringChar :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer
        (ringChar k : AdicCompletion (_root_.IsLocalRing.maximalIdeal V) V)).mpr (by
        have hmap := AdicCompletion.maximalIdeal_eq_map (R := V)
        rw [hmap, hmaxV, Ideal.map_span, Set.image_singleton, map_natCast])
    residueRing := eResΛ
    residueRing_comp := fun v ↦ by
      change eResV (eResBij.symm
        (_root_.IsLocalRing.residue (AdicCompletion (_root_.IsLocalRing.maximalIdeal V) V)
          (algebraMap V (AdicCompletion (_root_.IsLocalRing.maximalIdeal V) V) v))) = _
      rw [← _root_.IsLocalRing.ResidueField.map_residue
        (algebraMap V (AdicCompletion (_root_.IsLocalRing.maximalIdeal V) V)) v]
      exact congrArg eResV (eResBij.symm_apply_apply (_root_.IsLocalRing.residue V v)) }

/-- Canonical construction of a finite-type unramified Cohen ring presentation `(Λ₁, V, Λ)` for
any finite field `k` of characteristic `p = ringChar k`. -/
noncomputable def mkFiniteTypeCohenRing (k : Type u) [Field k] [Finite k] :
    FiniteTypeCohenRing k :=
  mkFiniteTypeCohenRingOfDVR (cohenBase k) (instFiniteTypeCohenBase k)
    ((Ideal.quotEquivOfEq (ker_cohenBaseToField k).symm).trans
      (RingHom.quotientKerEquivOfSurjective (cohenBaseToField_surjective k)))
    (cohenDVR k)

end Construction

example : Nontrivial (mkFiniteTypeCohenRing (ZMod 2)).ring ∧ ringChar (ZMod 2) = 2 :=
  ⟨inferInstance, ZMod.ringChar_zmod_n 2⟩

end AlgebraicGeometry.Stack

end PaperLib
