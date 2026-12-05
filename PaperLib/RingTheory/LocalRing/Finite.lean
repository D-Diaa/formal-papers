module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.LittleWedderburn
public import TauCeti.RingTheory.LocalRing.Residue

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.NoncommRing

/-!
# Finite Associative Rings and Finite Local Rings

This module develops the general structure theory of finite associative unital rings and finite
local rings on Mathlib's `Ring`, `IsLocalRing`, `Ring.jacobson`, `Subring.center`, `AddSubgroup`,
and `TauCeti.IsLocalRing`:

1. **Cyclic center-quotient and Eldridge's commutativity theorem**: any associative ring `R` whose
   additive quotient `R ⧸ (Subring.center R).toAddSubgroup` is cyclic is commutative
   (`Ring.mul_comm_of_isAddCyclic_quotient_center`, yielding
   `Ring.commRingOfIsAddCyclicQuotientCenter`). For a finite noncommutative ring of prime-power
   order `p ^ n`, the center satisfies `p ^ 2 * Nat.card (Subring.center R) ≤ Nat.card R`
   (`Ring.prime_sq_mul_natCard_center_le_of_exists_mul_ne_mul`), whence every associative ring of
   order `p` or `p ^ 2` (`p ^ k` with `k ≤ 2`) is commutative (`Ring.mul_comm_of_card_eq_prime`,
   `Ring.mul_comm_of_card_eq_prime_sq`, `Ring.mul_comm_of_card_eq_prime_pow_le_two`).
2. **Finite local rings, prime-power order, and radical filtration**: for a finite associative local
   ring `R`, Wedderburn's little theorem equips `R ⧸ Ring.jacobson R` with a finite field
   structure (`IsLocalRing.quotientJacobsonField`) of prime-power order `p ^ f` (`0 < f`) and
   characteristic `p` (`IsLocalRing.exists_prime_pow_card_quotient_jacobson`), while
   `(ringChar (R ⧸ Ring.jacobson R) : R) ∈ Ring.jacobson R`
   (`IsLocalRing.natCast_mem_jacobson_of_finite`) and
   `Nat.card (R ⧸ Ring.jacobson R) * Nat.card (Ring.jacobson R) = Nat.card R`
   (`IsLocalRing.card_quotient_jacobson_mul_card_jacobson`). Filtering `R` by the nilpotent powers
   `(Ring.jacobson R) ^ k` yields `Nat.card R = p ^ n`, `Nat.card (Ring.jacobson R) = p ^ (n - f)`,
   and `f ∣ n` (`IsLocalRing.exists_card_eq_pow_and_dvd_of_finite`), together with additive subgroup
   divisibility and prime-index bounds (`IsLocalRing.natCard_addSubgroup_dvd_card`,
   `IsLocalRing.prime_mul_natCard_le_of_addSubgroup_lt`,
   `IsLocalRing.prime_mul_natCard_le_of_addSubgroup_lt_top`).
3. **Unit lifting and radical centrality**: the canonical projection modulo `Ring.jacobson R`
   induces a surjective unit homomorphism (`IsLocalRing.unitsMapQuotientJacobson_surjective`)
   with kernel cardinality equal to `Nat.card (Ring.jacobson R)`
   (`IsLocalRing.natCard_ker_unitsMapQuotientJacobson`). In a finite local ring, every unit of
   `R ⧸ Ring.jacobson R` lifts to a unit of `R` of the exact same multiplicative order
   (`IsLocalRing.exists_unit_mk_and_orderOf_eq_of_finite`). Lifting a cyclic generator of
   `(R ⧸ Ring.jacobson R)ˣ` shows that any finite local ring with
   `(Ring.jacobson R : Set R) ⊆ Subring.center R` is commutative
   (`IsLocalRing.mul_comm_of_jacobson_subset_center_of_finite`).
4. **Domain and separation witnesses**: `ZMod 4` is a commutative finite local ring of order
   `2 ^ 2` with residue degree `f = 1` (`IsLocalRing.zmod_four_finite_local_witness`), while the
   `16`-element Frobenius-twisted dual-number ring `IsLocalRing.F4SkewDual` over `GaloisField 2 2`
   is an authentic noncommutative finite local ring with `Nat.card (Ring.jacobson _) = 4` where
   `Ring.jacobson F4SkewDual` fails to lie in `Subring.center F4SkewDual`.

## Main declarations

* `Ring.mul_comm_of_isAddCyclic_quotient_center`, `Ring.commRingOfIsAddCyclicQuotientCenter`,
  `Ring.prime_sq_mul_natCard_center_le_of_exists_mul_ne_mul`, `Ring.mul_comm_of_card_eq_prime`,
  `Ring.mul_comm_of_card_eq_prime_sq`, `Ring.mul_comm_of_card_eq_prime_pow_le_two`.
* `IsLocalRing.quotientJacobsonField`, `IsLocalRing.quotientJacobsonField_def`,
  `IsLocalRing.exists_prime_pow_card_quotient_jacobson`,
  `IsLocalRing.natCast_mem_jacobson_of_finite`,
  `IsLocalRing.card_quotient_jacobson_mul_card_jacobson`,
  `IsLocalRing.exists_card_eq_pow_and_dvd_of_finite`, `IsLocalRing.natCard_addSubgroup_dvd_card`,
  `IsLocalRing.prime_mul_natCard_le_of_addSubgroup_lt`,
  `IsLocalRing.prime_mul_natCard_le_of_addSubgroup_lt_top`.
* `IsLocalRing.unitsMapQuotientJacobson_surjective`,
  `IsLocalRing.natCard_ker_unitsMapQuotientJacobson`,
  `IsLocalRing.exists_unit_mk_and_orderOf_eq_of_finite`,
  `IsLocalRing.mul_comm_of_jacobson_subset_center_of_finite`.
* `IsLocalRing.zmod_four_finite_local_witness`, `IsLocalRing.F4SkewDual`,
  `IsLocalRing.F4SkewDual.equivProd`, `IsLocalRing.F4SkewDual.natCard_eq`,
  `IsLocalRing.F4SkewDual.isUnit_iff`, `IsLocalRing.F4SkewDual.mem_jacobson_iff`,
  `IsLocalRing.F4SkewDual.natCard_jacobson_eq`, `IsLocalRing.F4SkewDual.exists_mul_ne_mul`,
  `IsLocalRing.F4SkewDual.not_jacobson_subset_center`.
-/

@[expose] public section

/-! ### Cyclic center-quotient and Eldridge commutativity -/

namespace Ring

section Eldridge

/-- Any associative unital ring whose additive quotient `R ⧸ (Subring.center R).toAddSubgroup`
is cyclic is commutative. -/
theorem mul_comm_of_isAddCyclic_quotient_center {R : Type*} [Ring R]
    (hcyc : IsAddCyclic (R ⧸ (Subring.center R).toAddSubgroup)) (x y : R) : x * y = y * x := by
  let _ := hcyc
  obtain ⟨q, hq⟩ := IsAddCyclic.exists_generator (α := R ⧸ (Subring.center R).toAddSubgroup)
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hrep : ∀ a : R, ∃ (m : ℤ) (z : R), z ∈ Subring.center R ∧ a = (m : R) * g + z := by
    intro a
    obtain ⟨m, hm⟩ := hq (QuotientAddGroup.mk a)
    have hdiff : -(m • g) + a ∈ (Subring.center R).toAddSubgroup := by
      rw [← QuotientAddGroup.eq, QuotientAddGroup.mk_zsmul]
      exact hm
    refine ⟨m, -(m • g) + a, hdiff, ?_⟩
    rw [← zsmul_eq_mul, add_neg_cancel_left]
  obtain ⟨m, z₁, hz₁, rfl⟩ := hrep x
  obtain ⟨n, z₂, hz₂, rfl⟩ := hrep y
  have hz₁c : ∀ r : R, z₁ * r = r * z₁ := fun r ↦ (Subring.mem_center_iff.mp hz₁ r).symm
  have hz₂c : ∀ r : R, z₂ * r = r * z₂ := fun r ↦ (Subring.mem_center_iff.mp hz₂ r).symm
  have hmg : ((m : R) * g) * ((n : R) * g) = ((n : R) * g) * ((m : R) * g) := by
    have hn_comm := Int.cast_commute n g
    have hm_comm := Int.cast_commute m g
    calc ((m : R) * g) * ((n : R) * g)
        = (m : R) * (g * ((n : R) * g)) := mul_assoc _ _ _
      _ = (m : R) * ((n : R) * (g * g)) := by
          rw [← mul_assoc g, ← hn_comm.eq, mul_assoc]
      _ = (n : R) * ((m : R) * (g * g)) := by
          rw [← mul_assoc (m : R), ← mul_assoc (n : R), ← Int.cast_mul, ← Int.cast_mul,
            mul_comm m n]
      _ = ((n : R) * g) * ((m : R) * g) := by
          rw [mul_assoc (n : R) g, ← mul_assoc g (m : R) g, ← hm_comm.eq, mul_assoc (m : R) g g]
  calc ((m : R) * g + z₁) * ((n : R) * g + z₂)
      = ((m : R) * g) * ((n : R) * g) + ((m : R) * g) * z₂ +
          (z₁ * ((n : R) * g) + z₁ * z₂) := by noncomm_ring
    _ = ((n : R) * g) * ((m : R) * g) + z₂ * ((m : R) * g) +
          (((n : R) * g) * z₁ + z₂ * z₁) := by
        rw [hmg, hz₂c ((m : R) * g), hz₁c ((n : R) * g), hz₁c z₂]
    _ = ((n : R) * g + z₂) * ((m : R) * g + z₁) := by noncomm_ring

/-- Commutative ring structure on an associative ring whose additive quotient by its center is
cyclic. -/
@[instance_reducible]
def commRingOfIsAddCyclicQuotientCenter {R : Type*} [Ring R]
    (hcyc : IsAddCyclic (R ⧸ (Subring.center R).toAddSubgroup)) : CommRing R where
  __ := ‹Ring R›
  mul_comm := mul_comm_of_isAddCyclic_quotient_center hcyc

/-- Definitional characterization of the underlying `Ring` of
`Ring.commRingOfIsAddCyclicQuotientCenter`. -/
theorem commRingOfIsAddCyclicQuotientCenter_toRing {R : Type*} [Ring R]
    (hcyc : IsAddCyclic (R ⧸ (Subring.center R).toAddSubgroup)) :
    (commRingOfIsAddCyclicQuotientCenter hcyc).toRing = ‹Ring R› :=
  rfl

/-- In any finite noncommutative ring of prime-power order `p ^ n`, the index of the center is at
least `p ^ 2`, i.e., `p ^ 2 * Nat.card (Subring.center R) ≤ Nat.card R`. -/
theorem prime_sq_mul_natCard_center_le_of_exists_mul_ne_mul {R : Type*} [Ring R] [Finite R]
    {p n : ℕ} (hp : p.Prime) (hcard : Nat.card R = p ^ n) (hnc : ∃ a b : R, a * b ≠ b * a) :
    p ^ 2 * Nat.card (Subring.center R) ≤ Nat.card R := by
  let Z := (Subring.center R).toAddSubgroup
  have hmul : Nat.card (R ⧸ Z) * Nat.card Z = Nat.card R := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Z]
  have hdvd_pow : Nat.card (R ⧸ Z) ∣ p ^ n := by
    rw [← hcard, ← hmul]
    exact dvd_mul_right _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pow
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hcyc : IsAddCyclic (R ⧸ Z) := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have h1 : Nat.card (R ⧸ Z) = 1 := by simpa using hk
        have : Subsingleton (R ⧸ Z) := (Nat.card_eq_one_iff_unique.mp h1).1
        exact isAddCyclic_of_subsingleton
      · have hprime : Nat.card (R ⧸ Z) = p := by simpa using hk
        have : Fact p.Prime := ⟨hp⟩
        exact isAddCyclic_of_prime_card hprime
    obtain ⟨a, b, hab⟩ := hnc
    exact hab (mul_comm_of_isAddCyclic_quotient_center hcyc a b)
  have hpow_dvd : p ^ 2 ∣ Nat.card (R ⧸ Z) := by
    rw [hk]
    exact pow_dvd_pow p hk2
  have hZ_eq : Nat.card Z = Nat.card (Subring.center R) := rfl
  have hdiv : p ^ 2 * Nat.card (Subring.center R) ∣ Nat.card R := by
    rw [← hmul, hZ_eq]
    exact mul_dvd_mul_right hpow_dvd _
  exact Nat.le_of_dvd Nat.card_pos hdiv

/-- Any associative ring of prime-power order `p ^ k` with `k ≤ 2` is commutative. -/
theorem mul_comm_of_card_eq_prime_pow_le_two {R : Type*} [Ring R] {p k : ℕ} (hp : p.Prime)
    (hk : k ≤ 2) (hcard : Nat.card R = p ^ k) (x y : R) : x * y = y * x := by
  have : Finite R := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero k hp.ne_zero)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h1 : Nat.card R = 1 := by simpa using hcard
    have : Subsingleton R := (Nat.card_eq_one_iff_unique.mp h1).1
    rw [Subsingleton.elim x y]
  · by_contra hne
    have hbound := prime_sq_mul_natCard_center_le_of_exists_mul_ne_mul hp hcard ⟨x, y, hne⟩
    have h1lt : 1 < Nat.card R := by
      rw [hcard]
      exact one_lt_pow₀ hp.one_lt hkpos.ne'
    have hnt : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp h1lt
    have hntZ : Nontrivial (Subring.center R) :=
      ⟨⟨0, 1, fun h ↦ zero_ne_one (α := R) (congrArg Subtype.val h)⟩⟩
    have hZge2 : 2 ≤ Nat.card (Subring.center R) := Finite.one_lt_card
    have hp2_le : p ^ 2 * 2 ≤ p ^ k := by
      calc p ^ 2 * 2 ≤ p ^ 2 * Nat.card (Subring.center R) := Nat.mul_le_mul_left _ hZge2
        _ ≤ Nat.card R := hbound
        _ = p ^ k := hcard
    have hpk_le : p ^ k ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos hk
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hcontra : p ^ 2 * 2 ≤ p ^ 2 := hp2_le.trans hpk_le
    linarith

/-- Any associative ring of prime order `p` is commutative. -/
theorem mul_comm_of_card_eq_prime {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card R = p) (x y : R) : x * y = y * x :=
  mul_comm_of_card_eq_prime_pow_le_two hp (by decide : 1 ≤ 2) (by simpa using hcard) x y

/-- Any associative ring of order `p ^ 2` (`p` prime) is commutative. -/
theorem mul_comm_of_card_eq_prime_sq {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card R = p ^ 2) (x y : R) : x * y = y * x :=
  mul_comm_of_card_eq_prime_pow_le_two hp (le_refl 2) hcard x y

end Eldridge

end Ring

/-! ### Finite local rings, radical filtration, and unit lifting -/

namespace IsLocalRing

section RadicalQuotientGeneral

variable (R : Type*) [Ring R]

/-- In any associative ring `R`, the residue characteristic `ringChar (R ⧸ Ring.jacobson R)` casts
into the Jacobson radical `Ring.jacobson R`. -/
theorem natCast_mem_jacobson_of_finite :
    (ringChar (R ⧸ Ring.jacobson R) : R) ∈ Ring.jacobson R := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

/-- In any associative ring `R`, the cardinalities of `R ⧸ Ring.jacobson R` and `Ring.jacobson R`
multiply to `Nat.card R`. -/
theorem card_quotient_jacobson_mul_card_jacobson :
    Nat.card (R ⧸ Ring.jacobson R) * Nat.card (Ring.jacobson R) = Nat.card R := by
  rw [mul_comm]
  exact (Submodule.card_eq_card_quotient_mul_card (Ring.jacobson R)).symm

/-- For any associative ring `R`, the unit group homomorphism induced by the quotient projection
`R →+* R ⧸ Ring.jacobson R` is surjective. -/
theorem unitsMapQuotientJacobson_surjective :
    Function.Surjective
      (Units.map (Ideal.Quotient.mk (Ring.jacobson R) : R →* R ⧸ Ring.jacobson R)) := by
  intro g
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g : R ⧸ Ring.jacobson R)
  have hu : IsUnit a := by
    have : IsLocalHom (Ideal.Quotient.mk (Ring.jacobson R)) := TauCeti.Ring.isLocalHom_mk_jacobson R
    exact isUnit_of_map_unit (Ideal.Quotient.mk (Ring.jacobson R)) a (ha ▸ g.isUnit)
  obtain ⟨u, rfl⟩ := hu
  exact ⟨u, Units.ext ha⟩

/-- For any associative ring `R`, the kernel of
`Units.map (Ideal.Quotient.mk (Ring.jacobson R) : R →* R ⧸ Ring.jacobson R)` has cardinality equal
to `Nat.card (Ring.jacobson R)`. -/
theorem natCard_ker_unitsMapQuotientJacobson :
    Nat.card (Units.map (Ideal.Quotient.mk (Ring.jacobson R) : R →* R ⧸ Ring.jacobson R)).ker =
      Nat.card (Ring.jacobson R) := by
  let φ : Rˣ →* (R ⧸ Ring.jacobson R)ˣ :=
    Units.map (Ideal.Quotient.mk (Ring.jacobson R) : R →* R ⧸ Ring.jacobson R)
  have hmem : ∀ u : Rˣ, u ∈ φ.ker ↔ (u : R) - 1 ∈ Ring.jacobson R := fun u ↦ by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change Ideal.Quotient.mk (Ring.jacobson R) (u : R) = 1 ↔ _
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ring.jacobson R)), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
  have hunit : ∀ j : R, j ∈ Ring.jacobson R → IsUnit (1 + j) := fun j hj ↦ by
    simpa only [one_mul] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj 1
  let e : φ.ker ≃ Ring.jacobson R :=
    { toFun := fun u ↦ ⟨(u.1 : R) - 1, (hmem u.1).mp u.2⟩
      invFun := fun j ↦
        ⟨(hunit j.1 j.2).unit, (hmem _).mpr (by simp)⟩
      left_inv := fun u ↦ Subtype.ext (Units.ext (by simp))
      right_inv := fun j ↦ Subtype.ext (by simp) }
  exact Nat.card_congr e

private lemma jacobson_pow_le_succ (k : ℕ) :
    Ring.jacobson R ^ (k + 1) ≤ Ring.jacobson R ^ k := by
  rw [Submodule.pow_succ]
  exact Ideal.mul_le_left

private lemma isTorsionBySet_jacobson_pow_quot (k : ℕ) :
    Module.IsTorsionBySet R
      ((Ring.jacobson R ^ k : Ideal R) ⧸
        ((Ring.jacobson R ^ (k + 1) : Ideal R).submoduleOf (Ring.jacobson R ^ k : Ideal R)))
      (Ring.jacobson R) := by
  rw [Module.isTorsionBySet_quotient_iff]
  intro x r hr
  rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul,
    smul_eq_mul, add_comm k 1, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
  exact Ideal.mul_mem_mul hr x.2

end RadicalQuotientGeneral

section SubgroupIndex

variable {R : Type*} [AddCommGroup R]

/-- Every additive subgroup `H` of `R` has cardinality dividing `Nat.card R`. -/
theorem natCard_addSubgroup_dvd_card (H : AddSubgroup R) : Nat.card H ∣ Nat.card R :=
  AddSubgroup.card_addSubgroup_dvd_card H

/-- If `Nat.card R = p ^ n` (`p` prime) and `H < K` are additive subgroups of `R`, then
`p * Nat.card H ≤ Nat.card K`. -/
theorem prime_mul_natCard_le_of_addSubgroup_lt {H K : AddSubgroup R} (hHK : H < K) {p : ℕ}
    (hp : p.Prime) (hR : ∃ n, Nat.card R = p ^ n) : p * Nat.card H ≤ Nat.card K := by
  obtain ⟨n, hn⟩ := hR
  have : Finite R := Nat.finite_of_card_ne_zero (hn ▸ pow_ne_zero n hp.ne_zero)
  let H' := H.addSubgroupOf K
  have hcardK : Nat.card K = Nat.card (K ⧸ H') * Nat.card H' :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H'
  have hH' : Nat.card H' = Nat.card H :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hHK.le).toEquiv
  have hdvd_quot : Nat.card (K ⧸ H') ∣ p ^ n := by
    have hd1 : Nat.card (K ⧸ H') ∣ Nat.card K := by
      rw [hcardK]
      exact dvd_mul_right _ _
    exact hd1.trans (hn ▸ natCard_addSubgroup_dvd_card K)
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd_quot
  obtain ⟨x, hxK, hxH⟩ := IsConcreteLE.exists_of_lt hHK
  have hne0 : (QuotientAddGroup.mk ⟨x, hxK⟩ : K ⧸ H') ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]
    exact hxH
  have hnt : Nontrivial (K ⧸ H') := ⟨⟨_, 0, hne0⟩⟩
  have h1lt : 1 < Nat.card (K ⧸ H') := Finite.one_lt_card
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    rw [hm', pow_zero] at hm
    omega
  have hp_le : p ≤ Nat.card (K ⧸ H') := by
    rw [hm]
    exact Nat.le_self_pow hm_pos.ne' p
  calc p * Nat.card H = p * Nat.card H' := by rw [hH']
    _ ≤ Nat.card (K ⧸ H') * Nat.card H' := Nat.mul_le_mul_right _ hp_le
    _ = Nat.card K := hcardK.symm

/-- If `Nat.card R = p ^ n` (`p` prime) and `H < ⊤` is a proper additive subgroup of `R`, then
`p * Nat.card H ≤ Nat.card R`. -/
theorem prime_mul_natCard_le_of_addSubgroup_lt_top {H : AddSubgroup R} (hH : H < ⊤) {p : ℕ}
    (hp : p.Prime) (hR : ∃ n, Nat.card R = p ^ n) : p * Nat.card H ≤ Nat.card R := by
  simpa using prime_mul_natCard_le_of_addSubgroup_lt hH hp hR

end SubgroupIndex

section FiniteLocal

variable (R : Type*) [Ring R] [IsLocalRing R] [Finite R]

/-- The residue field structure on `R ⧸ Ring.jacobson R` for a finite associative local ring `R`,
obtained by combining `DivisionRing.ofIsUnitOrEqZero` with Wedderburn's little theorem while
keeping the underlying `Ring` structure definitionally equal to `Ideal.Quotient.ring`. -/
@[instance_reducible]
noncomputable def quotientJacobsonField : Field (R ⧸ Ring.jacobson R) :=
  have _ : Nontrivial (R ⧸ Ring.jacobson R) := TauCeti.Ring.instNontrivialQuotientJacobson R
  have _ : Finite (R ⧸ Ring.jacobson R) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let hunit : ∀ a : R ⧸ Ring.jacobson R, IsUnit a ∨ a = 0 := fun a ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    by_cases hx : IsUnit x
    · exact Or.inl (hx.map _)
    · exact Or.inr (TauCeti.IsLocalRing.mk_jacobson_eq_zero_iff.mpr hx)
  let d : DivisionRing (R ⧸ Ring.jacobson R) := DivisionRing.ofIsUnitOrEqZero hunit
  let f : Field (R ⧸ Ring.jacobson R) := @littleWedderburn (R ⧸ Ring.jacobson R) d _
  let c : CommRing (R ⧸ Ring.jacobson R) :=
    { Ideal.Quotient.ring (Ring.jacobson R) with
      mul_comm := fun x y ↦ by let _ := f; exact mul_comm x y }
  @Field.ofIsUnitOrEqZero (R ⧸ Ring.jacobson R) _ c hunit

/-- Definitional characterization of `IsLocalRing.quotientJacobsonField`. -/
theorem quotientJacobsonField_def :
    (quotientJacobsonField R).toRing = Ideal.Quotient.ring (Ring.jacobson R) :=
  rfl

private theorem quotientJacobsonField_toAddMonoidWithOne :
    (quotientJacobsonField R).toAddMonoidWithOne =
      (Ideal.Quotient.ring (Ring.jacobson R)).toAddMonoidWithOne :=
  rfl

/-- The residue field `R ⧸ Ring.jacobson R` of a finite associative local ring has prime-power
cardinality `p ^ f` with `0 < f` and `ringChar (R ⧸ Ring.jacobson R) = p`. -/
theorem exists_prime_pow_card_quotient_jacobson :
    ∃ p f : ℕ, p.Prime ∧ 0 < f ∧ Nat.card (R ⧸ Ring.jacobson R) = p ^ f ∧
      ringChar (R ⧸ Ring.jacobson R) = p := by
  have instFin : Finite (R ⧸ Ring.jacobson R) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have instFint : Fintype (R ⧸ Ring.jacobson R) := Fintype.ofFinite _
  have hc : @CharP (R ⧸ Ring.jacobson R) (quotientJacobsonField R).toAddMonoidWithOne
      (ringChar (R ⧸ Ring.jacobson R)) := by
    rw [quotientJacobsonField_toAddMonoidWithOne]
    exact ringChar.charP (R ⧸ Ring.jacobson R)
  obtain ⟨f, hp, hcard⟩ := @FiniteField.card (R ⧸ Ring.jacobson R) (quotientJacobsonField R)
    instFint (ringChar (R ⧸ Ring.jacobson R)) hc
  refine ⟨ringChar (R ⧸ Ring.jacobson R), f, hp, f.pos, ?_, rfl⟩
  rwa [Nat.card_eq_fintype_card]

private lemma natCard_jacobson_pow_eq (k : ℕ) :
    ∃ d : ℕ, Nat.card (Ring.jacobson R ^ k : Ideal R) =
      Nat.card (Ring.jacobson R ^ (k + 1) : Ideal R) *
        Nat.card (R ⧸ Ring.jacobson R) ^ d := by
  let I : ℕ → Ideal R := fun j ↦ Ring.jacobson R ^ j
  let N : Submodule R (I k) := (I (k + 1)).submoduleOf (I k)
  let instM : @Module (R ⧸ Ring.jacobson R) (I k ⧸ N) (quotientJacobsonField R).toSemiring
      (Submodule.Quotient.addCommGroup N).toAddCommMonoid := by
    rw [show (quotientJacobsonField R).toSemiring =
      (Ideal.Quotient.ring (Ring.jacobson R)).toSemiring from rfl]
    exact (isTorsionBySet_jacobson_pow_quot R k).module
  have instFin : Finite (I k ⧸ N) := by
    have : Finite (I k) := Subtype.finite
    exact Quotient.finite _
  have instModFin : @Module.Finite (R ⧸ Ring.jacobson R) (I k ⧸ N)
      (quotientJacobsonField R).toSemiring _ instM :=
    @Module.Finite.of_finite (R ⧸ Ring.jacobson R) (I k ⧸ N)
      (quotientJacobsonField R).toSemiring _ instM instFin
  refine ⟨@Module.finrank (R ⧸ Ring.jacobson R) (I k ⧸ N)
    (quotientJacobsonField R).toSemiring _ instM, ?_⟩
  have hq : Nat.card (I k ⧸ N) =
      Nat.card (R ⧸ Ring.jacobson R) ^
        @Module.finrank (R ⧸ Ring.jacobson R) (I k ⧸ N)
          (quotientJacobsonField R).toSemiring _ instM :=
    @Module.natCard_eq_pow_finrank (R ⧸ Ring.jacobson R) (I k ⧸ N)
      (quotientJacobsonField R).toDivisionRing _ instM instModFin
  have hN : Nat.card N = Nat.card (I (k + 1)) :=
    Nat.card_congr ((I (k + 1)).submoduleOfEquivOfLe (jacobson_pow_le_succ R k)).toEquiv
  rw [Submodule.card_eq_card_quotient_mul_card N, hN, hq]

/-- **Structure Theorem for Finite Local Rings**: a finite associative local ring `R` has
prime-power order `Nat.card R = p ^ n` (`0 < n`) divisible by
`p ^ f = Nat.card (R ⧸ Ring.jacobson R)` with `0 < f`, `f ∣ n`,
`Nat.card (Ring.jacobson R) = p ^ (n - f)`, and `ringChar (R ⧸ Ring.jacobson R) = p`. -/
theorem exists_card_eq_pow_and_dvd_of_finite :
    ∃ p f n : ℕ, p.Prime ∧ 0 < f ∧ 0 < n ∧ f ∣ n ∧
      Nat.card (R ⧸ Ring.jacobson R) = p ^ f ∧
      Nat.card R = p ^ n ∧
      Nat.card (Ring.jacobson R) = p ^ (n - f) ∧
      ringChar (R ⧸ Ring.jacobson R) = p := by
  obtain ⟨p, f, hp, hf, hres, hchar⟩ := exists_prime_pow_card_quotient_jacobson R
  have _ : IsArtinianRing R := isArtinian_of_finite
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson R
  have htel : ∀ k : ℕ, ∃ d : ℕ,
      Nat.card R = Nat.card (Ring.jacobson R ^ k : Ideal R) * (p ^ f) ^ d := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      have h0 : (Ring.jacobson R ^ 0 : Ideal R) = ⊤ := by
        rw [Submodule.pow_zero, Ideal.one_eq_top]
      have htop : Nat.card (⊤ : Ideal R) = Nat.card R :=
        Nat.card_congr (Submodule.topEquiv (R := R) (M := R)).toEquiv
      rw [h0, htop, pow_zero, mul_one]
    | succ k ih =>
      obtain ⟨d₁, hd₁⟩ := ih
      obtain ⟨d₂, hd₂⟩ := natCard_jacobson_pow_eq R k
      refine ⟨d₁ + d₂, ?_⟩
      rw [hd₁, hd₂, hres, pow_add]
      ring
  obtain ⟨d, hd_eq⟩ := htel m
  have hd : Nat.card R = p ^ (f * d) := by
    have hbot : Nat.card (Ring.jacobson R ^ m : Ideal R) = 1 := by
      rw [hm]
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun a b ↦ Subtype.ext (by simp [Ideal.mem_bot.mp a.2, Ideal.mem_bot.mp b.2])⟩, ⟨0⟩⟩
    rw [hbot, one_mul, ← pow_mul] at hd_eq
    exact hd_eq
  set n := f * d
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn' : n = 0 := by omega
    rw [hn', pow_zero] at hd
    have h1lt : 1 < Nat.card R := Finite.one_lt_card
    omega
  have hfn : f ∣ n := dvd_mul_right f d
  have hJ : Nat.card (Ring.jacobson R) = p ^ (n - f) := by
    have hmul := card_quotient_jacobson_mul_card_jacobson R
    rw [hres, hd] at hmul
    have hle : f ≤ n := Nat.le_of_dvd hn_pos hfn
    have hpow : p ^ n = p ^ f * p ^ (n - f) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow] at hmul
    exact Nat.mul_left_cancel (pow_pos hp.pos f) hmul
  exact ⟨p, f, n, hp, hf, hn_pos, hfn, hres, hd, hJ, hchar⟩

variable {R}

/-- **Order-Preserving Unit Lifting**: in a finite associative local ring `R`, every unit `g` of the
residue field `R ⧸ Ring.jacobson R` lifts to a unit `u : Rˣ` having the exact same multiplicative
order `orderOf u = orderOf g`. -/
theorem exists_unit_mk_and_orderOf_eq_of_finite (g : (R ⧸ Ring.jacobson R)ˣ) :
    ∃ u : Rˣ,
      Units.map (Ideal.Quotient.mk (Ring.jacobson R) : R →* R ⧸ Ring.jacobson R) u = g ∧
        orderOf u = orderOf g := by
  let φ : Rˣ →* (R ⧸ Ring.jacobson R)ˣ :=
    Units.map (Ideal.Quotient.mk (Ring.jacobson R) : R →* R ⧸ Ring.jacobson R)
  set d := orderOf g
  rcases eq_or_ne d 1 with hd1 | hd1
  · have hg1 : g = 1 := orderOf_eq_one_iff.mp hd1
    exact ⟨1, by simp [hg1], by simp [hd1]⟩
  obtain ⟨v, hv⟩ := unitsMapQuotientJacobson_surjective R g
  obtain ⟨p, f, n, hp, hf, _, _, hres, _, hJ, _⟩ := exists_card_eq_pow_and_dvd_of_finite R
  have hd_pos : 0 < d := by
    have _ : Finite (R ⧸ Ring.jacobson R) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have _ : Finite (R ⧸ Ring.jacobson R)ˣ :=
      Finite.of_injective Units.val Units.val_injective
    exact (isOfFinOrder_of_finite g).orderOf_pos
  have hd_gt1 : 1 < d := Nat.lt_of_le_of_ne hd_pos hd1.symm
  have hp_ndvd_d : ¬ p ∣ d := by
    intro hpd
    have hcard_units : Nat.card (R ⧸ Ring.jacobson R)ˣ = p ^ f - 1 := by
      have instFin : Finite (R ⧸ Ring.jacobson R) :=
        Finite.of_surjective _ Ideal.Quotient.mk_surjective
      let _ : Field (R ⧸ Ring.jacobson R) := quotientJacobsonField R
      simpa only [← hres] using Nat.card_units (R ⧸ Ring.jacobson R)
    have hd_dvd_units : d ∣ p ^ f - 1 := by
      rw [← hcard_units]
      exact orderOf_dvd_natCard g
    have hp_dvd_sub : p ∣ p ^ f - 1 := hpd.trans hd_dvd_units
    have hp_dvd_pow : p ∣ p ^ f := dvd_pow_self p hf.ne'
    have h1le : 1 ≤ p ^ f := Nat.one_le_pow f p hp.pos
    have hp_dvd_one : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp_dvd_pow hp_dvd_sub
      rwa [Nat.sub_sub_self h1le] at hsub
    exact hp.not_dvd_one hp_dvd_one
  let q := orderOf (v ^ d)
  have hvd_ker : v ^ d ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_pow, hv]
    exact pow_orderOf_eq_one g
  have hq_dvd_ker : q ∣ p ^ (n - f) := by
    rw [← hJ, ← natCard_ker_unitsMapQuotientJacobson R]
    have hq_eq : q = orderOf (⟨v ^ d, hvd_ker⟩ : φ.ker) :=
      Subgroup.orderOf_coe ⟨v ^ d, hvd_ker⟩
    rw [hq_eq]
    exact orderOf_dvd_natCard _
  have hcop : q.Coprime d := by
    have hp_cop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hp_ndvd_d
    exact (hp_cop.pow_left (n - f)).coprime_dvd_left hq_dvd_ker
  obtain ⟨k, _, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hd_gt1
  have hφ : φ (v ^ (q * k)) = g := by
    rw [map_pow, hv, ← pow_mod_orderOf g (q * k)]
    change g ^ (q * k % d) = g
    rw [hk, pow_one]
  refine ⟨v ^ (q * k), hφ, ?_⟩
  refine Nat.dvd_antisymm ?_ ?_
  · refine orderOf_dvd_of_pow_eq_one ?_
    rw [← pow_mul, mul_comm (q * k) d, pow_mul, pow_mul, pow_orderOf_eq_one, one_pow]
  · simpa only [hφ] using orderOf_map_dvd φ (v ^ (q * k))

private lemma exists_generator_quotient_jacobson :
    ∃ g : (R ⧸ Ring.jacobson R)ˣ, ∀ q : (R ⧸ Ring.jacobson R)ˣ, q ∈ Subgroup.zpowers g := by
  have _ : Finite (R ⧸ Ring.jacobson R) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let _ : Field (R ⧸ Ring.jacobson R) := quotientJacobsonField R
  have _ : Finite (R ⧸ Ring.jacobson R)ˣ :=
    Finite.of_injective Units.val Units.val_injective
  exact IsCyclic.exists_generator

private lemma isUnit_mk_jacobson_of_ne_zero (x : R)
    (hx : Ideal.Quotient.mk (Ring.jacobson R) x ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ring.jacobson R) x) := by
  let _ : Field (R ⧸ Ring.jacobson R) := quotientJacobsonField R
  exact isUnit_iff_ne_zero.mpr hx

/-- If the Jacobson radical of a finite associative local ring `R` is contained in its center,
then `R` is commutative. -/
theorem mul_comm_of_jacobson_subset_center_of_finite
    (hJ : (Ring.jacobson R : Set R) ⊆ Subring.center R) (a b : R) : a * b = b * a := by
  have _ : Finite (R ⧸ Ring.jacobson R) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have _ : Finite (R ⧸ Ring.jacobson R)ˣ :=
    Finite.of_injective Units.val Units.val_injective
  obtain ⟨g, hg⟩ := exists_generator_quotient_jacobson (R := R)
  obtain ⟨u, hu⟩ := unitsMapQuotientJacobson_surjective R g
  have hmk_u : Ideal.Quotient.mk (Ring.jacobson R) (u : R) = (g : R ⧸ Ring.jacobson R) :=
    congrArg Units.val hu
  have hrep : ∀ x : R,
      x ∈ Subring.center R ∨ ∃ (k : ℕ) (j : R), j ∈ Ring.jacobson R ∧ x = (u : R) ^ k + j := by
    intro x
    by_cases hx : x ∈ Ring.jacobson R
    · exact Or.inl (hJ hx)
    · have hq0 : Ideal.Quotient.mk (Ring.jacobson R) x ≠ 0 := by
        rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨q, hq⟩ := isUnit_mk_jacobson_of_ne_zero x hq0
      have hqz : q ∈ Subgroup.zpowers g := hg q
      rw [← mem_powers_iff_mem_zpowers] at hqz
      obtain ⟨k, hk⟩ := hqz
      change g ^ k = q at hk
      have hdiff : x - (u : R) ^ k ∈ Ring.jacobson R := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hmk_u, ← Units.val_pow_eq_pow_val,
          hk, hq, sub_self]
      exact Or.inr ⟨k, x - (u : R) ^ k, hdiff, (add_sub_cancel ((u : R) ^ k) x).symm⟩
  rcases hrep a with haZ | ⟨k₁, j₁, hj₁, rfl⟩
  · exact (Subring.mem_center_iff.mp haZ b).symm
  · rcases hrep b with hbZ | ⟨k₂, j₂, hj₂, rfl⟩
    · exact Subring.mem_center_iff.mp hbZ _
    · have hj₁c : ∀ r : R, j₁ * r = r * j₁ := fun r ↦ (Subring.mem_center_iff.mp (hJ hj₁) r).symm
      have hj₂c : ∀ r : R, j₂ * r = r * j₂ := fun r ↦ (Subring.mem_center_iff.mp (hJ hj₂) r).symm
      have hpow : (u : R) ^ k₁ * (u : R) ^ k₂ = (u : R) ^ k₂ * (u : R) ^ k₁ := by
        rw [← pow_add, ← pow_add, add_comm]
      calc ((u : R) ^ k₁ + j₁) * ((u : R) ^ k₂ + j₂)
          = (u : R) ^ k₁ * (u : R) ^ k₂ + (u : R) ^ k₁ * j₂ +
              (j₁ * (u : R) ^ k₂ + j₁ * j₂) := by noncomm_ring
        _ = (u : R) ^ k₂ * (u : R) ^ k₁ + j₂ * (u : R) ^ k₁ +
              ((u : R) ^ k₂ * j₁ + j₂ * j₁) := by
            rw [hpow, hj₂c ((u : R) ^ k₁), hj₁c ((u : R) ^ k₂), hj₁c j₂]
        _ = ((u : R) ^ k₂ + j₂) * ((u : R) ^ k₁ + j₁) := by noncomm_ring

end FiniteLocal

/-! ### Concrete domain and separation witnesses -/

section Witnesses

/-- `ZMod 4` is a commutative finite local ring of order `2 ^ 2` with residue field of order
`2 ^ 1` and Jacobson radical of order `2`. -/
theorem zmod_four_finite_local_witness :
    IsLocalRing (ZMod 4) ∧
      Nat.card (ZMod 4) = 2 ^ 2 ∧
      Nat.card (ZMod 4 ⧸ Ring.jacobson (ZMod 4)) = 2 ^ 1 ∧
      Nat.card (Ring.jacobson (ZMod 4)) = 2 ∧
      (∀ x y : ZMod 4, x * y = y * x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hloc : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  let _ := hloc
  have hcard : Nat.card (ZMod 4) = 2 ^ 2 := by simp
  let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
  have hker : RingHom.ker π = Ring.jacobson (ZMod 4) := by
    ext x
    rw [RingHom.mem_ker, TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit]
    have hu : IsUnit (x.val : ZMod 4) ↔ x.val.Coprime 4 := ZMod.isUnit_iff_coprime x.val 4
    rw [ZMod.natCast_zmod_val] at hu
    have hπ : π x = 0 ↔ 2 ∣ x.val := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    rw [hπ, hu]
    have hx4 : x.val < 4 := ZMod.val_lt x
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3) with
      h | h | h | h <;> rw [h] <;> decide
  have hsurj : Function.Surjective π := ZMod.ringHom_surjective π
  have heq : (ZMod 4 ⧸ Ring.jacobson (ZMod 4)) ≃+* ZMod 2 :=
    (Ideal.quotEquivOfEq hker).symm.trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hres : Nat.card (ZMod 4 ⧸ Ring.jacobson (ZMod 4)) = 2 ^ 1 := by
    rw [Nat.card_congr heq.toEquiv, Nat.card_zmod]
    norm_num
  have hjac : Nat.card (Ring.jacobson (ZMod 4)) = 2 := by
    have hmul := card_quotient_jacobson_mul_card_jacobson (ZMod 4)
    rw [hres, hcard] at hmul
    omega
  exact ⟨hloc, hcard, hres, hjac, fun x y ↦ mul_comm x y⟩

/-- The `16`-element noncommutative Frobenius-twisted dual-number ring over `𝔽₄ = GaloisField 2 2`,
with coordinatewise addition and multiplication
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, a₁ * b₂ + b₁ * a₂ ^ 2)`. -/
@[ext]
structure F4SkewDual where
  /-- The residual component in `GaloisField 2 2`. -/
  fst : GaloisField 2 2
  /-- The nilpotent skew-dual component in `GaloisField 2 2`. -/
  snd : GaloisField 2 2

namespace F4SkewDual

private lemma add_sq_f4 (a b : GaloisField 2 2) : (a + b) ^ 2 = a ^ 2 + b ^ 2 :=
  add_pow_char a b 2

noncomputable instance : Zero F4SkewDual := ⟨⟨0, 0⟩⟩

noncomputable instance : One F4SkewDual := ⟨⟨1, 0⟩⟩

noncomputable instance : Add F4SkewDual := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

noncomputable instance : Neg F4SkewDual := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

noncomputable instance : Sub F4SkewDual := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

noncomputable instance : Mul F4SkewDual :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst ^ 2⟩⟩

/-- First projection of `0 : F4SkewDual`. -/
@[simp, grind =]
theorem zero_fst : (0 : F4SkewDual).fst = 0 := rfl

/-- Second projection of `0 : F4SkewDual`. -/
@[simp, grind =]
theorem zero_snd : (0 : F4SkewDual).snd = 0 := rfl

/-- First projection of `1 : F4SkewDual`. -/
@[simp, grind =]
theorem one_fst : (1 : F4SkewDual).fst = 1 := rfl

/-- Second projection of `1 : F4SkewDual`. -/
@[simp, grind =]
theorem one_snd : (1 : F4SkewDual).snd = 0 := rfl

/-- First projection of `x + y : F4SkewDual`. -/
@[simp, grind =]
theorem add_fst (x y : F4SkewDual) : (x + y).fst = x.fst + y.fst := rfl

/-- Second projection of `x + y : F4SkewDual`. -/
@[simp, grind =]
theorem add_snd (x y : F4SkewDual) : (x + y).snd = x.snd + y.snd := rfl

/-- First projection of `-x : F4SkewDual`. -/
@[simp, grind =]
theorem neg_fst (x : F4SkewDual) : (-x).fst = -x.fst := rfl

/-- Second projection of `-x : F4SkewDual`. -/
@[simp, grind =]
theorem neg_snd (x : F4SkewDual) : (-x).snd = -x.snd := rfl

/-- First projection of `x - y : F4SkewDual`. -/
@[simp, grind =]
theorem sub_fst (x y : F4SkewDual) : (x - y).fst = x.fst - y.fst := rfl

/-- Second projection of `x - y : F4SkewDual`. -/
@[simp, grind =]
theorem sub_snd (x y : F4SkewDual) : (x - y).snd = x.snd - y.snd := rfl

/-- First projection of `x * y : F4SkewDual`. -/
@[simp, grind =]
theorem mul_fst (x y : F4SkewDual) : (x * y).fst = x.fst * y.fst := rfl

/-- Second projection of `x * y : F4SkewDual`. -/
@[simp, grind =]
theorem mul_snd (x y : F4SkewDual) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst ^ 2 := rfl

noncomputable instance : Ring F4SkewDual where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  mul_assoc x y z := by
    ext
    · simp [mul_assoc]
    · simp only [mul_snd, mul_fst]
      rw [mul_pow]
      ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib x y z := by
    ext
    · simp [mul_add]
    · simp only [mul_snd, add_fst, add_snd]
      rw [add_sq_f4]
      ring
  right_distrib x y z := by
    ext
    · simp [add_mul]
    · simp only [mul_snd, add_fst, add_snd]
      ring

/-- Canonical underlying bijection `F4SkewDual ≃ GaloisField 2 2 × GaloisField 2 2`. -/
noncomputable def equivProd : F4SkewDual ≃ GaloisField 2 2 × GaloisField 2 2 where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional characterization of `F4SkewDual.equivProd`. -/
theorem equivProd_def :
    equivProd =
      { toFun := fun x ↦ (x.fst, x.snd)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Evaluation of `F4SkewDual.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply (x : F4SkewDual) : equivProd x = (x.fst, x.snd) := rfl

/-- Evaluation of `F4SkewDual.equivProd.symm`. -/
@[simp, grind =]
theorem equivProd_symm_apply (p : GaloisField 2 2 × GaloisField 2 2) :
    equivProd.symm p = ⟨p.1, p.2⟩ := rfl

noncomputable instance : Finite F4SkewDual :=
  Finite.of_equiv _ equivProd.symm

/-- `F4SkewDual` has cardinality `16`. -/
theorem natCard_eq : Nat.card F4SkewDual = 16 := by
  have hf4 : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by decide)
  rw [Nat.card_congr equivProd, Nat.card_prod, hf4]

/-- An element `x : F4SkewDual` is a two-sided unit if and only if `x.fst ≠ 0`. -/
@[simp, grind =]
theorem isUnit_iff {x : F4SkewDual} : IsUnit x ↔ x.fst ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have hmul := congrArg fst u.mul_inv
    simp only [mul_fst, one_fst, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  · intro hx
    let a := x.fst
    let b := x.snd
    let y : F4SkewDual := ⟨a⁻¹, -(a⁻¹ * b * (a⁻¹) ^ 2)⟩
    have hxy : x * y = 1 := by
      ext
      · simp [y, a, mul_inv_cancel₀ hx]
      · simp [y, a, b]
        field_simp [hx]
        ring
    have hyx : y * x = 1 := by
      ext
      · simp [y, a, inv_mul_cancel₀ hx]
      · simp [y, a, b]
        field_simp [hx]
        ring
    exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩

noncomputable instance : IsLocalRing F4SkewDual where
  exists_pair_ne := ⟨1, 0, fun h ↦ one_ne_zero (congrArg fst h)⟩
  isUnit_or_isUnit_of_add_one {x y} hxy := by
    rw [isUnit_iff, isUnit_iff]
    by_contra h
    push Not at h
    have h1 := congrArg fst hxy
    simp [h.1, h.2] at h1

/-- An element `x : F4SkewDual` lies in `Ring.jacobson F4SkewDual` if and only if `x.fst = 0`. -/
@[simp, grind =]
theorem mem_jacobson_iff {x : F4SkewDual} : x ∈ Ring.jacobson F4SkewDual ↔ x.fst = 0 := by
  rw [TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit, isUnit_iff, not_not]

/-- The Jacobson radical of `F4SkewDual` has cardinality `4`. -/
theorem natCard_jacobson_eq : Nat.card (Ring.jacobson F4SkewDual) = 4 := by
  let e : Ring.jacobson F4SkewDual ≃ GaloisField 2 2 :=
    { toFun := fun x ↦ x.1.snd
      invFun := fun b ↦ ⟨⟨0, b⟩, mem_jacobson_iff.mpr rfl⟩
      left_inv := fun x ↦ Subtype.ext (F4SkewDual.ext (mem_jacobson_iff.mp x.2).symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e]
  simpa using GaloisField.card 2 2 (by decide)

private lemma exists_sq_ne_self_f4 : ∃ a : GaloisField 2 2, a ^ 2 ≠ a := by
  have hf4 : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by decide)
  have _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have _ := Classical.decEq (GaloisField 2 2)
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rwa [← Nat.card_eq_fintype_card]
  have hsub : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
  have hpos : 0 < (Finset.univ \ ({0, 1} : Finset (GaloisField 2 2))).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard4]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff] at ha
  have ha0 : a ≠ 0 := fun h ↦ ha.2 (by simp [h])
  have ha1 : a ≠ 1 := fun h ↦ ha.2 (by simp [h])
  refine ⟨a, fun hsq ↦ ?_⟩
  have hfac : a * (a - 1) = 0 := by
    rw [mul_sub, mul_one, ← sq, hsq, sub_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact ha0 h0
  · exact ha1 (sub_eq_zero.mp h1)

/-- `F4SkewDual` is genuinely noncommutative. -/
theorem exists_mul_ne_mul : ∃ x y : F4SkewDual, x * y ≠ y * x := by
  obtain ⟨a, ha⟩ := exists_sq_ne_self_f4
  refine ⟨⟨a, 0⟩, ⟨0, 1⟩, fun h ↦ ?_⟩
  have hsnd := congrArg snd h
  simp at hsnd
  exact ha hsnd.symm

/-- The Jacobson radical of `F4SkewDual` is not contained in its center. -/
theorem not_jacobson_subset_center :
    ¬ (Ring.jacobson F4SkewDual : Set F4SkewDual) ⊆ Subring.center F4SkewDual := by
  intro hsub
  obtain ⟨a, ha⟩ := exists_sq_ne_self_f4
  have hyJ : (⟨0, 1⟩ : F4SkewDual) ∈ Ring.jacobson F4SkewDual := mem_jacobson_iff.mpr rfl
  have hyZ : (⟨0, 1⟩ : F4SkewDual) ∈ Subring.center F4SkewDual := hsub hyJ
  have hcomm := congrArg snd (Subring.mem_center_iff.mp hyZ ⟨a, 0⟩)
  simp at hcomm
  exact ha hcomm.symm

end F4SkewDual

end Witnesses

end IsLocalRing
