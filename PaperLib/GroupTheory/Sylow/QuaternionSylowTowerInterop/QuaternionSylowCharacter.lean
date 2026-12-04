/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.PCriterion
public import PaperLib.GroupTheory.Nilpotent.Supersolvable
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Character
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable
import PaperLib.GroupTheory.Nilpotent.SylowTower
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Quaternion Sylow Towers and Induced Rotation Character Irreducibility

This module bridges generalized quaternion group infrastructure
(`TauCeti.quaternionElements`, `TauCeti.quaternionCosetParity`, `TauCeti.quaternionRotations`,
`TauCeti.quaternionRotationsMulEquiv`, `TauCeti.quaternionRotationChar`, and
`TauCeti.quaternionGroupTwoRotationChar`) with finite supersolvable Sylow-tower theory
(`Group.IsSupersolvable`, `Group.IsPClosed`, `Subgroup.pCore`, `Subgroup.piCore`) and induced
character theory (`TauCeti.ClassFunction`, `Subgroup.indClassFunction`, `TauCeti.indFDRep`,
`TauCeti.ClassFunction.characterPairing`, `TauCeti.irreducibleCharacters`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.GroupTheory.Sylow.quaternionRotationClassFunction`: rotation linear character viewed
  as a complex class function on `TauCeti.quaternionRotations n`.
* `PaperLib.GroupTheory.Sylow.quaternionInducedRotationChar`: $2$-dimensional complex class
  function on `QuaternionGroup n` induced from `quaternionRotationClassFunction`.
* `PaperLib.GroupTheory.Sylow.quaternionRotationFDRep`: $1$-dimensional complex `FDRep` on
  `TauCeti.quaternionRotations n` attached to a $(2n)$-th root of unity.
* `PaperLib.GroupTheory.Sylow.quaternionInducedRotationFDRep`: induced $2$-dimensional complex
  `FDRep` of `QuaternionGroup n`.
* `PaperLib.GroupTheory.Sylow.quaternionTwoInducedFDRep`: specialization to $Q_8$
  (`QuaternionGroup 2`) induced from `TauCeti.quaternionGroupTwoRotationChar`.

## Main results

* `PaperLib.GroupTheory.Sylow.quaternionGroup_isSupersolvable`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_twoPower_isSupersolvable`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_twoPower_isPGroup_two`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_twoPower_isNilpotent`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_normal_of_le_rotations`: supersolvability of every
  `QuaternionGroup n`, $2$-group nilpotency at $n = 2^k$, and normality inside the rotation
  subgroup.
* `PaperLib.GroupTheory.Sylow.quaternionGroup_sylow_le_rotations_of_odd_prime`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_oddSylow_normal`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_oddSylow_isPClosed`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_oddSylow_eq_pCore`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_oddSylow_normalHall`: odd-prime Sylow containment
  in `TauCeti.quaternionRotations n`, normality, $p$-closure, and normal Hall $\{p\}$-subgroup
  structure.
* `PaperLib.GroupTheory.Sylow.quaternionGroup_maxPrime_isPClosed`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_maxPrime_pCore_isHall`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_maxPrime_sylow_normal`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_oddPiCore_normal_cyclic_hall`,
  `PaperLib.GroupTheory.Sylow.quaternionGroup_three_sylowTower_separation`: largest-prime Sylow
  towers, cyclic normal Hall $2'$-core `Subgroup.piCore ({2}ᶜ) (QuaternionGroup n)`, and the
  $Q_{12}$ ($3$-closed, not $2$-closed) separation theorem.
* `PaperLib.GroupTheory.Sylow.quaternionInducedRotationChar_a`,
  `PaperLib.GroupTheory.Sylow.quaternionInducedRotationChar_xa`,
  `PaperLib.GroupTheory.Sylow.quaternionRotationChar_classFunction_orthog`,
  `PaperLib.GroupTheory.Sylow.quaternionInducedRotationChar_sum_quaternionElements`,
  `PaperLib.GroupTheory.Sylow.quaternionInducedRotationChar_self_pairing_eq_one`,
  `PaperLib.GroupTheory.Sylow.quaternionInducedRotationFDRep_isIrreducible`,
  `PaperLib.GroupTheory.Sylow.quaternionInducedRotationFDRep_faithful_of_isPrimitiveRoot`:
  character values, exact Schur inner-product formula
  `⟨Ind(χ₁), Ind(χ₂)⟩ = δ_{ζ₁, ζ₂} + δ_{ζ₁, ζ₂⁻¹}`, irreducibility for `ζ ^ 2 ≠ 1`, and
  faithfulness for primitive $(2n)$-th roots of unity.
* `PaperLib.GroupTheory.Sylow.quaternionTwoRotationChar_irreducible_normOne`: $Q_8$ specialization
  with dimension $2$, character values `2, 0, -2, 0` on rotations and `0` on `xa i`, faithfulness,
  norm-one pairing, irreducibility, and membership in
  `TauCeti.irreducibleCharacters ℂ (QuaternionGroup 2)`.

## References

* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), AMS Chelsea Publishing Series 301,
  Ch. 5 (Section 5.4) and Ch. 6, ISBN 978-0-8218-4342-0.
* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Academic Press,
  doi:10.1016/s0079-8169(08)x6037-4.
* D. J. S. Robinson, *A Course in the Theory of Groups* (1982), Graduate Texts in Mathematics,
  vol. 80, Springer-Verlag, New York, doi:10.1007/978-1-4684-0128-8.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. I (Section 6) and Ch. XVIII, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Graduate Texts in Mathematics,
  vol. 42, Springer-Verlag, New York, Part I (Sections 2.2 and 5.2) and Part II (Section 7),
  doi:10.1007/978-1-4684-9458-7, ISBN 978-0-387-90190-9.

## Tags

quaternion group, supersolvable group, Sylow tower, Hall subgroup, induced character
-/

public section

namespace PaperLib.GroupTheory.Sylow

/-! ### 1. Supersolvability, $2$-Group Nilpotency, and Odd-Prime Sylow Containment -/

section SylowStructure

private lemma card_quaternionRotations_eq (n : ℕ) :
    Nat.card (TauCeti.quaternionRotations n) = 2 * n := by
  rw [Nat.card_congr (TauCeti.quaternionRotationsMulEquiv n).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma card_quaternionGroup_eq (n : ℕ) [NeZero n] :
    Nat.card (QuaternionGroup n) = 4 * n := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

/-- Every generalized quaternion group `QuaternionGroup n` is supersolvable. -/
theorem quaternionGroup_isSupersolvable (n : ℕ) :
    Group.IsSupersolvable (QuaternionGroup n) :=
  inferInstance

/-- For every `k : ℕ`, `QuaternionGroup (2 ^ k)` is supersolvable. -/
theorem quaternionGroup_twoPower_isSupersolvable (k : ℕ) :
    Group.IsSupersolvable (QuaternionGroup (2 ^ k)) :=
  quaternionGroup_isSupersolvable (2 ^ k)

/-- For every `k : ℕ`, `QuaternionGroup (2 ^ k)` is a finite `2`-group. -/
theorem quaternionGroup_twoPower_isPGroup_two (k : ℕ) :
    IsPGroup 2 (QuaternionGroup (2 ^ k)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (QuaternionGroup (2 ^ k)) = 2 ^ (k + 2) := by
    rw [card_quaternionGroup_eq]
    ring
  exact IsPGroup.iff_card.mpr ⟨k + 2, hcard⟩

/-- For every `k : ℕ`, `QuaternionGroup (2 ^ k)` is nilpotent. -/
theorem quaternionGroup_twoPower_isNilpotent (k : ℕ) :
    Group.IsNilpotent (QuaternionGroup (2 ^ k)) :=
  (quaternionGroup_twoPower_isPGroup_two k).isNilpotent

/-- Every subgroup contained in `TauCeti.quaternionRotations n` is normal in
`QuaternionGroup n`, since rotations commute with each other and non-rotations invert them. -/
theorem quaternionGroup_normal_of_le_rotations {n : ℕ}
    {K : Subgroup (QuaternionGroup n)} (hK : K ≤ TauCeti.quaternionRotations n) :
    K.Normal := by
  refine ⟨fun k hk g ↦ ?_⟩
  by_cases hg : g ∈ TauCeti.quaternionRotations n
  · have hcomm : g * k = k * g := congrArg Subtype.val
      (mul_comm' (⟨g, hg⟩ : TauCeti.quaternionRotations n) ⟨k, hK hk⟩)
    rw [hcomm, mul_inv_cancel_right]
    exact hk
  · rw [TauCeti.conj_eq_inv_of_notMem_quaternionRotations hg (hK hk)]
    exact K.inv_mem hk

private lemma multiplicative_zmod_two_sq_eq_one (x : Multiplicative (ZMod 2)) :
    x ^ 2 = 1 := by
  fin_cases x <;> decide

private lemma quaternionCosetParity_eq_one_of_odd_order {n : ℕ} {g : QuaternionGroup n}
    (hodd : Odd (orderOf g)) :
    TauCeti.quaternionCosetParity n g = 1 := by
  have h1 : TauCeti.quaternionCosetParity n g ^ orderOf g = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have h2 : TauCeti.quaternionCosetParity n g ^ 2 = 1 :=
    multiplicative_zmod_two_sq_eq_one _
  have hd1 : orderOf (TauCeti.quaternionCosetParity n g) ∣ orderOf g :=
    orderOf_dvd_of_pow_eq_one h1
  have hd2 : orderOf (TauCeti.quaternionCosetParity n g) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one h2
  have hcop : Nat.Coprime (orderOf g) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).symm
  have hord : orderOf (TauCeti.quaternionCosetParity n g) = 1 :=
    Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)
  exact orderOf_eq_one_iff.mp hord

private lemma mem_quaternionRotations_of_cosetParity_eq_one {n : ℕ} {g : QuaternionGroup n}
    (h : TauCeti.quaternionCosetParity n g = 1) :
    g ∈ TauCeti.quaternionRotations n := by
  cases g with
  | a i => exact TauCeti.a_mem_quaternionRotations i
  | xa i =>
    rw [TauCeti.quaternionCosetParity_xa] at h
    exact absurd h (by decide)

private lemma mem_quaternionRotations_of_not_two_dvd_orderOf {n : ℕ}
    {g : QuaternionGroup n} (hndvd2 : ¬ 2 ∣ orderOf g) :
    g ∈ TauCeti.quaternionRotations n :=
  mem_quaternionRotations_of_cosetParity_eq_one
    (quaternionCosetParity_eq_one_of_odd_order
      (Nat.not_even_iff_odd.mp fun hev ↦ hndvd2 (even_iff_two_dvd.mp hev)))

private lemma mem_quaternionRotations_of_isPGroup_odd {n p : ℕ}
    {H : Subgroup (QuaternionGroup n)} (hp : p.Prime) (hp2 : p ≠ 2)
    (hH : IsPGroup p H) :
    H ≤ TauCeti.quaternionRotations n := by
  intro g hg
  obtain ⟨k, hk⟩ := hH ⟨g, hg⟩
  have hpow : g ^ p ^ k = 1 := congrArg Subtype.val hk
  have hdvd : orderOf g ∣ p ^ k := orderOf_dvd_of_pow_eq_one hpow
  have hndvd2 : ¬ 2 ∣ orderOf g := fun h2 ↦ by
    have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (h2.trans hdvd)
    exact hp2 ((Nat.dvd_prime hp).mp h2p |>.resolve_left Nat.prime_two.ne_one |>.symm)
  exact mem_quaternionRotations_of_not_two_dvd_orderOf hndvd2

/-- For any odd prime `p ≠ 2`, every Sylow `p`-subgroup of `QuaternionGroup n`
is contained in `TauCeti.quaternionRotations n`. -/
theorem quaternionGroup_sylow_le_rotations_of_odd_prime {n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (P : Sylow p (QuaternionGroup n)) :
    (P : Subgroup (QuaternionGroup n)) ≤ TauCeti.quaternionRotations n :=
  mem_quaternionRotations_of_isPGroup_odd hp hp2 P.isPGroup

/-- For any odd prime `p ≠ 2`, every Sylow `p`-subgroup of `QuaternionGroup n`
is normal. -/
theorem quaternionGroup_oddSylow_normal {n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (P : Sylow p (QuaternionGroup n)) :
    (P : Subgroup (QuaternionGroup n)).Normal :=
  quaternionGroup_normal_of_le_rotations
    (quaternionGroup_sylow_le_rotations_of_odd_prime hp hp2 P)

/-- For any odd prime `p ≠ 2` and `[NeZero n]`, `QuaternionGroup n` is `p`-closed. -/
theorem quaternionGroup_oddSylow_isPClosed {n p : ℕ} [NeZero n]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    Group.IsPClosed p (QuaternionGroup n) :=
  (Group.isPClosed_iff_forall_sylow_normal hp).mpr (quaternionGroup_oddSylow_normal hp hp2)

/-- For any odd prime `p ≠ 2`, every Sylow `p`-subgroup of `QuaternionGroup n`
equals `Subgroup.pCore p (QuaternionGroup n)`. -/
theorem quaternionGroup_oddSylow_eq_pCore {n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (P : Sylow p (QuaternionGroup n)) :
    (P : Subgroup (QuaternionGroup n)) = Subgroup.pCore p (QuaternionGroup n) := by
  have : (P : Subgroup (QuaternionGroup n)).Normal :=
    quaternionGroup_oddSylow_normal hp hp2 P
  exact le_antisymm
    (Subgroup.le_pCore_of_normal_of_isPGroup P.isPGroup)
    (Subgroup.pCore_eq_normalCore_sylow P ▸ (P : Subgroup (QuaternionGroup n)).normalCore_le)

/-- For `[NeZero n]` and any odd prime `p ≠ 2`, `Subgroup.pCore p (QuaternionGroup n)` is a
normal Hall `{p}`-subgroup contained in `TauCeti.quaternionRotations n`. -/
theorem quaternionGroup_oddSylow_normalHall {n p : ℕ} [NeZero n]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (Subgroup.pCore p (QuaternionGroup n)).Normal ∧
      (Subgroup.pCore p (QuaternionGroup n)).IsHallPiSubgroup {p} ∧
      Subgroup.pCore p (QuaternionGroup n) ≤ TauCeti.quaternionRotations n := by
  have hhall : (Subgroup.pCore p (QuaternionGroup n)).IsHallPiSubgroup {p} :=
    (Group.isPClosed_iff_isHallPiSubgroup_pCore hp).mp
      (quaternionGroup_oddSylow_isPClosed hp hp2)
  obtain ⟨P⟩ : Nonempty (Sylow p (QuaternionGroup n)) := inferInstance
  have hle : Subgroup.pCore p (QuaternionGroup n) ≤ TauCeti.quaternionRotations n := by
    rw [← quaternionGroup_oddSylow_eq_pCore hp hp2 P]
    exact quaternionGroup_sylow_le_rotations_of_odd_prime hp hp2 P
  exact ⟨inferInstance, hhall, hle⟩

/-! ### 2. Largest-Prime Sylow Towers, Odd Hall $2'$-Core, and $Q_{12}$ Separation -/

/-- Largest-prime `p`-closure of `QuaternionGroup n` (`[NeZero n]`) via supersolvable Sylow-tower
theory (`Group.IsSupersolvable.isPClosed_of_forall_prime_dvd_le`). -/
theorem quaternionGroup_maxPrime_isPClosed {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card (QuaternionGroup n) → q ≤ p) :
    Group.IsPClosed p (QuaternionGroup n) :=
  Group.IsSupersolvable.isPClosed_of_forall_prime_dvd_le hp hmax

/-- In `QuaternionGroup n` (`[NeZero n]`), the `p`-core at a largest prime divisor `p` is a Hall
`{p}`-subgroup (`Group.IsSupersolvable.isHallPiSubgroup_pCore_of_max_prime`). -/
theorem quaternionGroup_maxPrime_pCore_isHall {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card (QuaternionGroup n) → q ≤ p) :
    (Subgroup.pCore p (QuaternionGroup n)).IsHallPiSubgroup {p} :=
  Group.IsSupersolvable.isHallPiSubgroup_pCore_of_max_prime hp hmax

/-- In `QuaternionGroup n` (`[NeZero n]`), every Sylow `p`-subgroup at a largest prime divisor
`p` is normal (`Group.IsSupersolvable.normal_sylow_of_max_prime`). -/
theorem quaternionGroup_maxPrime_sylow_normal {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card (QuaternionGroup n) → q ≤ p)
    (P : Sylow p (QuaternionGroup n)) :
    (P : Subgroup (QuaternionGroup n)).Normal :=
  Group.IsSupersolvable.normal_sylow_of_max_prime hp hmax P

/-- The odd `2'`-core `Subgroup.piCore ({2}ᶜ) (QuaternionGroup n)` lies inside
`TauCeti.quaternionRotations n`. -/
theorem quaternionGroup_oddPiCore_le_rotations (n : ℕ) [NeZero n] :
    Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n) ≤ TauCeti.quaternionRotations n := by
  intro g hg
  have hpi : IsPiGroup ({2}ᶜ : Set ℕ) (Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n)) :=
    Subgroup.isPiGroup_piCore _ _
  have hndvd2 : ¬ 2 ∣ orderOf g := fun h2 ↦ by
    have h2' : 2 ∣ orderOf (⟨g, hg⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n)) := by
      simpa [Subgroup.orderOf_coe] using h2
    exact hpi.mem_of_prime_dvd_orderOf Nat.prime_two h2' rfl
  exact mem_quaternionRotations_of_not_two_dvd_orderOf hndvd2

/-- The odd `2'`-core `Subgroup.piCore ({2}ᶜ) (QuaternionGroup n)` is cyclic. -/
theorem quaternionGroup_oddPiCore_isCyclic (n : ℕ) [NeZero n] :
    IsCyclic (Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n)) :=
  Subgroup.isCyclic_of_le (quaternionGroup_oddPiCore_le_rotations n)

/-- The odd `2'`-core `Subgroup.piCore ({2}ᶜ) (QuaternionGroup n)` is a Hall `{2}ᶜ`-subgroup
of `QuaternionGroup n`. -/
theorem quaternionGroup_oddPiCore_isHall (n : ℕ) [NeZero n] :
    (Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n)).IsHallPiSubgroup ({2}ᶜ : Set ℕ) := by
  let R := TauCeti.quaternionRotations n
  let H₀ : Subgroup R := Subgroup.piCore ({2}ᶜ : Set ℕ) R
  let H : Subgroup (QuaternionGroup n) := H₀.map R.subtype
  have hHR : H ≤ R := Subgroup.map_subtype_le H₀
  have : H.Normal := quaternionGroup_normal_of_le_rotations hHR
  have hH_pi : IsPiGroup ({2}ᶜ : Set ℕ) H :=
    (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) R).map R.subtype
  have hHK : H ≤ Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n) :=
    Subgroup.le_piCore_of_isPiGroup hH_pi
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  refine ⟨Subgroup.isPiGroup_piCore _ _, fun p hp hp2 hdvd ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p R) := inferInstance
  have : (P : Subgroup R).Normal :=
    ⟨fun a ha g ↦ by rw [mul_comm' g a, mul_inv_cancel_right]; exact ha⟩
  have hP_pi : IsPiGroup ({2}ᶜ : Set ℕ) (P : Subgroup R) :=
    (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup).mono (Set.singleton_subset_iff.mpr hp2)
  have hPH : (P : Subgroup R) ≤ H₀ := Subgroup.le_piCore_of_isPiGroup hP_pi
  have hndvdH₀ : ¬ p ∣ H₀.index := fun hd ↦
    P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hPH))
  have hdvdH : p ∣ H.index := hdvd.trans (Subgroup.index_dvd_of_le hHK)
  rw [Subgroup.index_map_subtype H₀, TauCeti.index_quaternionRotations n] at hdvdH
  exact hp.not_dvd_mul hndvdH₀
    (fun h2 ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)) hdvdH

/-- Bundled structure theorem for the odd Hall `2'`-core of `QuaternionGroup n` (`[NeZero n]`):
`Subgroup.piCore ({2}ᶜ) (QuaternionGroup n)` is normal, cyclic, a Hall `{2}ᶜ`-subgroup, and
contained in `TauCeti.quaternionRotations n`. -/
theorem quaternionGroup_oddPiCore_normal_cyclic_hall (n : ℕ) [NeZero n] :
    (Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n)).Normal ∧
      IsCyclic (Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n)) ∧
      (Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n)).IsHallPiSubgroup ({2}ᶜ : Set ℕ) ∧
      Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup n) ≤ TauCeti.quaternionRotations n :=
  ⟨inferInstance, quaternionGroup_oddPiCore_isCyclic n,
    quaternionGroup_oddPiCore_isHall n, quaternionGroup_oddPiCore_le_rotations n⟩

/-- **Sylow-tower separation witness on $Q_{12}$ (`QuaternionGroup 3`)**: `QuaternionGroup 3` is
nontrivial, supersolvable, and `3`-closed with every Sylow `3`-subgroup normal and inside
`TauCeti.quaternionRotations 3`, yet not `2`-closed (`¬ Group.IsPClosed 2 (QuaternionGroup 3)`). -/
theorem quaternionGroup_three_sylowTower_separation :
    Nontrivial (QuaternionGroup 3) ∧
      Group.IsSupersolvable (QuaternionGroup 3) ∧
      Group.IsPClosed 3 (QuaternionGroup 3) ∧
      (∀ P : Sylow 3 (QuaternionGroup 3),
        (P : Subgroup (QuaternionGroup 3)).Normal ∧
          (P : Subgroup (QuaternionGroup 3)) ≤ TauCeti.quaternionRotations 3) ∧
      ¬ Group.IsPClosed 2 (QuaternionGroup 3) := by
  refine ⟨inferInstance, quaternionGroup_isSupersolvable 3,
    quaternionGroup_oddSylow_isPClosed Nat.prime_three (by decide),
    fun P ↦ ⟨quaternionGroup_oddSylow_normal Nat.prime_three (by decide) P,
      quaternionGroup_sylow_le_rotations_of_odd_prime Nat.prime_three (by decide) P⟩,
    fun h2 ↦ ?_⟩
  -- Step 1: Exhibit a Sylow 2-subgroup `P2` supported on `⟨xa 0⟩` of order 4 and index 3.
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : Subgroup (QuaternionGroup 3) := Subgroup.zpowers (QuaternionGroup.xa 0)
  have hord : orderOf (QuaternionGroup.xa 0 : QuaternionGroup 3) = 4 :=
    QuaternionGroup.orderOf_xa 0
  have hcardH : Nat.card H = 2 ^ 2 := by
    rw [Nat.card_zpowers, hord]; rfl
  have hP2 : IsPGroup 2 H := IsPGroup.iff_card.mpr ⟨2, hcardH⟩
  have hcardG : Nat.card (QuaternionGroup 3) = 12 := by
    rw [card_quaternionGroup_eq]
  have hidx : H.index = 3 := by
    have hm := H.card_mul_index
    rw [hcardH, hcardG] at hm
    omega
  have hndvd : ¬ 2 ∣ H.index := by rw [hidx]; decide
  -- Step 2: Deduce that normality of `P2` forces `xa 4 ∈ ⟨xa 0⟩`, contradicting order 4.
  let P2 : Sylow 2 (QuaternionGroup 3) := hP2.toSylow hndvd
  have hnorm : (P2 : Subgroup (QuaternionGroup 3)).Normal :=
    (Group.isPClosed_iff_forall_sylow_normal Nat.prime_two).mp h2 P2
  have hconj : QuaternionGroup.a 1 * QuaternionGroup.xa 0 * (QuaternionGroup.a 1)⁻¹ ∈ H :=
    hnorm.conj_mem _ (Subgroup.mem_zpowers _) (QuaternionGroup.a 1)
  have hxa4 : (QuaternionGroup.xa 4 : QuaternionGroup 3) ∈ H := by
    have hcalc : (QuaternionGroup.a 1 : QuaternionGroup 3) * QuaternionGroup.xa 0 *
        (QuaternionGroup.a 1)⁻¹ = QuaternionGroup.xa 4 := by decide
    exact hcalc ▸ hconj
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxa4
  have hk_mod : (QuaternionGroup.xa 0 : QuaternionGroup 3) ^ (k.natMod 4) =
      QuaternionGroup.xa 4 := by
    have hnn : 0 ≤ k % (4 : ℕ) := Int.emod_nonneg k (by decide)
    have hpow : (QuaternionGroup.xa 0 : QuaternionGroup 3) ^ k =
        (QuaternionGroup.xa 0 : QuaternionGroup 3) ^ (k.natMod 4) := by
      rw [← zpow_mod_orderOf (QuaternionGroup.xa 0 : QuaternionGroup 3) k, hord]
      conv_lhs => rw [← Int.toNat_of_nonneg hnn]
      rw [zpow_natCast]
      rfl
    exact hpow.symm.trans hk
  have hlt : k.natMod 4 < 4 := Int.natMod_lt (by decide)
  have hcheck : ∀ m : Fin 4, (QuaternionGroup.xa 0 : QuaternionGroup 3) ^ (m : ℕ) ≠
      QuaternionGroup.xa 4 := by decide
  exact hcheck ⟨k.natMod 4, hlt⟩ hk_mod

end SylowStructure

/-! ### 3. Rotation Class Functions and Induced 2-Dimensional Representations -/

section InducedCharacter

private lemma unitRoot_ne_zero {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ (2 * n) = 1) : ζ ≠ 0 := by
  intro hz
  have hpow : ζ ^ (2 * n) = 0 := by
    rw [hz, zero_pow (Nat.mul_ne_zero (by decide) (NeZero.ne n))]
  rw [hpow] at hζ
  exact zero_ne_one hζ

private noncomputable def quaternionRotationUnitHom {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) : TauCeti.quaternionRotations n →* ℂˣ :=
  TauCeti.quaternionRotationChar
    (show (Units.mk0 ζ (unitRoot_ne_zero hζ)) ^ (2 * n) = 1 from
      Units.ext (by simpa [Units.val_pow_eq_pow_val] using hζ))

private lemma coe_quaternionRotationUnitHom {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (x : TauCeti.quaternionRotations n) :
    (quaternionRotationUnitHom hζ x : ℂ) = TauCeti.quaternionRotationChar hζ x := by
  simp only [quaternionRotationUnitHom, TauCeti.quaternionRotationChar_apply,
    Units.val_pow_eq_pow_val, Units.val_mk0]

/-- The linear character `TauCeti.quaternionRotationChar hζ` viewed as a class function on the
abelian rotation subgroup `TauCeti.quaternionRotations n`. -/
noncomputable def quaternionRotationClassFunction {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) : TauCeti.ClassFunction ℂ (TauCeti.quaternionRotations n) :=
  ⟨TauCeti.quaternionRotationChar hζ,
    TauCeti.ClassFunction.mem_of_isMulCommutative _⟩

/-- Definitional equation for `quaternionRotationClassFunction`. -/
theorem quaternionRotationClassFunction_def {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    quaternionRotationClassFunction hζ =
      ⟨TauCeti.quaternionRotationChar hζ,
        TauCeti.ClassFunction.mem_of_isMulCommutative _⟩ :=
  (rfl)

/-- Evaluation of `quaternionRotationClassFunction` on `TauCeti.quaternionRotations n`. -/
theorem quaternionRotationClassFunction_apply {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (x : TauCeti.quaternionRotations n) :
    (quaternionRotationClassFunction hζ).1 x = TauCeti.quaternionRotationChar hζ x :=
  (rfl)

/-- Evaluation of `quaternionRotationClassFunction` on `a i`. -/
theorem quaternionRotationClassFunction_a {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (i : ZMod (2 * n)) :
    (quaternionRotationClassFunction hζ).1
      ⟨QuaternionGroup.a i, TauCeti.a_mem_quaternionRotations i⟩ = ζ ^ i.val := by
  rw [quaternionRotationClassFunction_apply, TauCeti.quaternionRotationChar_a]

/-- Coordinate form of `quaternionRotationClassFunction` via
`TauCeti.quaternionRotationsMulEquiv`. -/
theorem quaternionRotationClassFunction_eq_comp_mulEquiv {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (x : TauCeti.quaternionRotations n) :
    (quaternionRotationClassFunction hζ).1 x =
      ζ ^ (Multiplicative.toAdd (TauCeti.quaternionRotationsMulEquiv n x)).val := by
  rw [quaternionRotationClassFunction_apply, TauCeti.quaternionRotationChar_apply]

/-- The $2$-dimensional class function on `QuaternionGroup n` induced from
`TauCeti.quaternionRotationChar hζ` along `TauCeti.quaternionRotations n`. -/
noncomputable def quaternionInducedRotationChar {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) : TauCeti.ClassFunction ℂ (QuaternionGroup n) :=
  Subgroup.indClassFunction (TauCeti.quaternionRotations n)
    (quaternionRotationClassFunction hζ)

/-- Definitional equation for `quaternionInducedRotationChar`. -/
theorem quaternionInducedRotationChar_def {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    quaternionInducedRotationChar hζ =
      Subgroup.indClassFunction (TauCeti.quaternionRotations n)
        (quaternionRotationClassFunction hζ) :=
  (rfl)

private lemma two_mul_nat_cast_ne_zero (n : ℕ) [NeZero n] : (2 * n : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne n))

private lemma card_quaternionRotations_cast (n : ℕ) :
    (Nat.card (TauCeti.quaternionRotations n) : ℂ) = (2 * n : ℂ) := by
  rw [card_quaternionRotations_eq]
  push_cast
  rfl

private lemma isUnit_card_quaternionRotations (n : ℕ) [NeZero n] :
    IsUnit (Nat.card (TauCeti.quaternionRotations n) : ℂ) := by
  rw [card_quaternionRotations_cast]
  exact (two_mul_nat_cast_ne_zero n).isUnit

private lemma card_quaternionGroup_ne_zero_cast (n : ℕ) [NeZero n] :
    (Nat.card (QuaternionGroup n) : ℂ) ≠ 0 := by
  rw [card_quaternionGroup_eq, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne n))

private def quaternionSumEquiv (n : ℕ) :
    ZMod (2 * n) ⊕ ZMod (2 * n) ≃ QuaternionGroup n where
  toFun := Sum.elim QuaternionGroup.a QuaternionGroup.xa
  invFun
    | QuaternionGroup.a i => Sum.inl i
    | QuaternionGroup.xa i => Sum.inr i
  left_inv x := by cases x <;> rfl
  right_inv g := by cases g <;> rfl

private lemma quaternionRotationClassFunction_inv {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (x : TauCeti.quaternionRotations n) :
    (quaternionRotationClassFunction hζ).1 x⁻¹ =
      ((quaternionRotationClassFunction hζ).1 x)⁻¹ := by
  simp only [quaternionRotationClassFunction_apply]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, inv_mul_cancel, map_one]

private lemma indTerm_quaternionRotation_a_inl {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (i j : ZMod (2 * n))
    [Decidable (((quaternionSumEquiv n (Sum.inl j))⁻¹ * QuaternionGroup.a i *
      quaternionSumEquiv n (Sum.inl j)) ∈ TauCeti.quaternionRotations n)] :
    (if h : ((quaternionSumEquiv n (Sum.inl j))⁻¹ * QuaternionGroup.a i *
        quaternionSumEquiv n (Sum.inl j)) ∈ TauCeti.quaternionRotations n
     then (quaternionRotationClassFunction hζ).1 ⟨_, h⟩ else 0) = ζ ^ i.val := by
  have hcomm : (QuaternionGroup.a j : QuaternionGroup n)⁻¹ * QuaternionGroup.a i *
      QuaternionGroup.a j = QuaternionGroup.a i := by
    have hmul : QuaternionGroup.a i * QuaternionGroup.a j =
        QuaternionGroup.a j * QuaternionGroup.a i := by
      rw [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a, add_comm]
    rw [mul_assoc, hmul, ← mul_assoc, inv_mul_cancel, one_mul]
  have hmem : ((quaternionSumEquiv n (Sum.inl j))⁻¹ * QuaternionGroup.a i *
      quaternionSumEquiv n (Sum.inl j)) ∈ TauCeti.quaternionRotations n := by
    change (QuaternionGroup.a j : QuaternionGroup n)⁻¹ * QuaternionGroup.a i *
      QuaternionGroup.a j ∈ TauCeti.quaternionRotations n
    rw [hcomm]
    exact TauCeti.a_mem_quaternionRotations i
  rw [dite_eq_left hmem]
  have hsub : (⟨(quaternionSumEquiv n (Sum.inl j))⁻¹ * QuaternionGroup.a i *
      quaternionSumEquiv n (Sum.inl j), hmem⟩ : TauCeti.quaternionRotations n) =
      ⟨QuaternionGroup.a i, TauCeti.a_mem_quaternionRotations i⟩ :=
    Subtype.ext hcomm
  rw [hsub, quaternionRotationClassFunction_a]

private lemma indTerm_quaternionRotation_a_inr {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (i j : ZMod (2 * n))
    [Decidable (((quaternionSumEquiv n (Sum.inr j))⁻¹ * QuaternionGroup.a i *
      quaternionSumEquiv n (Sum.inr j)) ∈ TauCeti.quaternionRotations n)] :
    (if h : ((quaternionSumEquiv n (Sum.inr j))⁻¹ * QuaternionGroup.a i *
        quaternionSumEquiv n (Sum.inr j)) ∈ TauCeti.quaternionRotations n
     then (quaternionRotationClassFunction hζ).1 ⟨_, h⟩ else 0) = (ζ ^ i.val)⁻¹ := by
  let R := TauCeti.quaternionRotations n
  have hinv_not : (QuaternionGroup.xa j : QuaternionGroup n)⁻¹ ∉ R := fun hm ↦
    TauCeti.xa_notMem_quaternionRotations j (R.inv_mem_iff.mp hm)
  have hconj : (QuaternionGroup.xa j : QuaternionGroup n)⁻¹ * QuaternionGroup.a i *
      QuaternionGroup.xa j = (QuaternionGroup.a i)⁻¹ := by
    simpa using TauCeti.conj_eq_inv_of_notMem_quaternionRotations hinv_not
      (TauCeti.a_mem_quaternionRotations i)
  have hmem : ((quaternionSumEquiv n (Sum.inr j))⁻¹ * QuaternionGroup.a i *
      quaternionSumEquiv n (Sum.inr j)) ∈ R := by
    change (QuaternionGroup.xa j : QuaternionGroup n)⁻¹ * QuaternionGroup.a i *
      QuaternionGroup.xa j ∈ R
    rw [hconj]
    exact R.inv_mem (TauCeti.a_mem_quaternionRotations i)
  rw [dite_eq_left hmem]
  have hsub : (⟨(quaternionSumEquiv n (Sum.inr j))⁻¹ * QuaternionGroup.a i *
      quaternionSumEquiv n (Sum.inr j), hmem⟩ : R) =
      (⟨QuaternionGroup.a i, TauCeti.a_mem_quaternionRotations i⟩)⁻¹ :=
    Subtype.ext hconj
  rw [hsub, quaternionRotationClassFunction_inv, quaternionRotationClassFunction_a]

/-- Exact evaluation of `quaternionInducedRotationChar` on rotations `a i`:
`ζ ^ i.val + (ζ ^ i.val)⁻¹`. -/
@[simp]
theorem quaternionInducedRotationChar_a {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (i : ZMod (2 * n)) :
    (quaternionInducedRotationChar hζ).1 (QuaternionGroup.a i) =
      ζ ^ i.val + (ζ ^ i.val)⁻¹ := by
  classical
  let R := TauCeti.quaternionRotations n
  -- Step 1: Expand the induction average over `QuaternionGroup n` via `a` and `xa` cosets.
  rw [quaternionInducedRotationChar_def, Subgroup.indClassFunction_apply,
    Subgroup.indClassFun_eq_natCard_inv_mul_sum R (isUnit_card_quaternionRotations n)
      (quaternionRotationClassFunction hζ).2]
  rw [Fintype.sum_equiv (quaternionSumEquiv n).symm _
    (fun s ↦ if h : ((quaternionSumEquiv n s)⁻¹ * QuaternionGroup.a i * quaternionSumEquiv n s) ∈
      R then (quaternionRotationClassFunction hζ).1 ⟨_, h⟩ else 0)
    (fun x ↦ by simp)]
  rw [Fintype.sum_sum_type]
  -- Step 2: Sum the constant conjugate values `ζ ^ i.val` on `a j` and `(ζ ^ i.val)⁻¹` on `xa j`.
  have h1 : (∑ j : ZMod (2 * n),
      if h : ((quaternionSumEquiv n (Sum.inl j))⁻¹ * QuaternionGroup.a i *
        quaternionSumEquiv n (Sum.inl j)) ∈ R
      then (quaternionRotationClassFunction hζ).1 ⟨_, h⟩ else 0) =
      (2 * n : ℂ) * ζ ^ i.val := by
    rw [Finset.sum_congr rfl fun j _ ↦ indTerm_quaternionRotation_a_inl hζ i j,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (∑ j : ZMod (2 * n),
      if h : ((quaternionSumEquiv n (Sum.inr j))⁻¹ * QuaternionGroup.a i *
        quaternionSumEquiv n (Sum.inr j)) ∈ R
      then (quaternionRotationClassFunction hζ).1 ⟨_, h⟩ else 0) =
      (2 * n : ℂ) * (ζ ^ i.val)⁻¹ := by
    rw [Finset.sum_congr rfl fun j _ ↦ indTerm_quaternionRotation_a_inr hζ i j,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [h1, h2, card_quaternionRotations_cast, ← mul_add, ← mul_assoc,
    inv_mul_cancel₀ (two_mul_nat_cast_ne_zero n), one_mul]

/-- `quaternionInducedRotationChar` vanishes on all non-rotations `xa i`. -/
@[simp]
theorem quaternionInducedRotationChar_xa {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (i : ZMod (2 * n)) :
    (quaternionInducedRotationChar hζ).1 (QuaternionGroup.xa i) = 0 := by
  classical
  let R := TauCeti.quaternionRotations n
  rw [quaternionInducedRotationChar_def, Subgroup.indClassFunction_apply,
    Subgroup.indClassFun_eq_natCard_inv_mul_sum R (isUnit_card_quaternionRotations n)
      (quaternionRotationClassFunction hζ).2]
  have hzero (x : QuaternionGroup n) :
      (if h : x⁻¹ * QuaternionGroup.xa i * x ∈ R
       then (quaternionRotationClassFunction hζ).1 ⟨_, h⟩ else 0) = 0 := by
    refine dite_eq_right fun hmem ↦ False.elim (TauCeti.xa_notMem_quaternionRotations i ?_)
    have hnorm := (TauCeti.quaternionRotations_normal n).conj_mem _ hmem x
    simp [mul_assoc] at hnorm
  rw [Finset.sum_congr rfl fun x _ ↦ hzero x, Finset.sum_const_zero, mul_zero]

/-- `quaternionInducedRotationChar` evaluates to `2` at the identity `1`. -/
@[simp]
theorem quaternionInducedRotationChar_one {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    (quaternionInducedRotationChar hζ).1 1 = 2 := by
  rw [QuaternionGroup.one_def, quaternionInducedRotationChar_a, ZMod.val_zero, pow_zero, inv_one]
  norm_num

/-- `quaternionInducedRotationChar` is invariant under group inversion. -/
@[simp]
theorem quaternionInducedRotationChar_inv {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (g : QuaternionGroup n) :
    (quaternionInducedRotationChar hζ).1 g⁻¹ = (quaternionInducedRotationChar hζ).1 g := by
  cases g with
  | a i =>
    have hconj : IsConj (QuaternionGroup.a i : QuaternionGroup n) (QuaternionGroup.a i)⁻¹ :=
      isConj_iff.mpr ⟨QuaternionGroup.xa 0,
        TauCeti.conj_eq_inv_of_notMem_quaternionRotations
          (TauCeti.xa_notMem_quaternionRotations 0) (TauCeti.a_mem_quaternionRotations i)⟩
    exact (TauCeti.ClassFunction.eq_of_isConj (quaternionInducedRotationChar hζ) hconj).symm
  | xa i =>
    have hnot : (QuaternionGroup.xa i : QuaternionGroup n)⁻¹ ∉ TauCeti.quaternionRotations n :=
      fun hm ↦ TauCeti.xa_notMem_quaternionRotations i
        ((TauCeti.quaternionRotations n).inv_mem_iff.mp hm)
    cases hinv : (QuaternionGroup.xa i : QuaternionGroup n)⁻¹ with
    | a j => exact absurd (hinv ▸ TauCeti.a_mem_quaternionRotations j) hnot
    | xa j => rw [quaternionInducedRotationChar_xa, quaternionInducedRotationChar_xa]

/-- The $1$-dimensional complex `FDRep` of `TauCeti.quaternionRotations n` attached to a
$(2n)$-th root of unity `ζ`. -/
noncomputable def quaternionRotationFDRep {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) : FDRep ℂ (TauCeti.quaternionRotations n) :=
  FDRep.ofLinearCharacter (quaternionRotationUnitHom hζ)

/-- The `1`-dimensional rotation representation has dimension `1`. -/
@[simp]
theorem finrank_quaternionRotationFDRep {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    Module.finrank ℂ (quaternionRotationFDRep hζ) = 1 :=
  FDRep.finrank_ofLinearCharacter _

/-- The class function of `quaternionRotationFDRep hζ` equals `quaternionRotationClassFunction hζ`.
-/
@[simp]
theorem ofFDRep_quaternionRotationFDRep {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    TauCeti.ClassFunction.ofFDRep (quaternionRotationFDRep hζ) =
      quaternionRotationClassFunction hζ := by
  apply Subtype.ext
  funext x
  rw [TauCeti.ClassFunction.ofFDRep_apply, quaternionRotationFDRep, FDRep.char_ofLinearCharacter,
    quaternionRotationClassFunction_apply, coe_quaternionRotationUnitHom]

/-- The $2$-dimensional complex `FDRep` of `QuaternionGroup n` induced from
`quaternionRotationFDRep hζ`. -/
noncomputable def quaternionInducedRotationFDRep {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) : FDRep ℂ (QuaternionGroup n) :=
  TauCeti.indFDRep (quaternionRotationFDRep hζ)

/-- Definitional equation for `quaternionInducedRotationFDRep`. -/
theorem quaternionInducedRotationFDRep_def {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    quaternionInducedRotationFDRep hζ = TauCeti.indFDRep (quaternionRotationFDRep hζ) :=
  (rfl)

/-- The induced representation `quaternionInducedRotationFDRep hζ` has dimension `2`. -/
@[simp]
theorem finrank_quaternionInducedRotationFDRep {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    Module.finrank ℂ (quaternionInducedRotationFDRep hζ) = 2 := by
  rw [quaternionInducedRotationFDRep_def, TauCeti.finrank_indFDRep,
    TauCeti.index_quaternionRotations, finrank_quaternionRotationFDRep, mul_one]

/-- The class function of `quaternionInducedRotationFDRep hζ` equals
`quaternionInducedRotationChar hζ`. -/
@[simp]
theorem ofFDRep_quaternionInducedRotationFDRep {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    TauCeti.ClassFunction.ofFDRep (quaternionInducedRotationFDRep hζ) =
      quaternionInducedRotationChar hζ := by
  rw [quaternionInducedRotationFDRep_def, ← Subgroup.indClassFunction_ofFDRep,
    ofFDRep_quaternionRotationFDRep, quaternionInducedRotationChar_def]

/-- Character value of `quaternionInducedRotationFDRep hζ` on `a i`. -/
@[simp]
theorem character_quaternionInducedRotationFDRep_a {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (i : ZMod (2 * n)) :
    (quaternionInducedRotationFDRep hζ).character (QuaternionGroup.a i) =
      ζ ^ i.val + (ζ ^ i.val)⁻¹ := by
  rw [← TauCeti.ClassFunction.ofFDRep_apply, ofFDRep_quaternionInducedRotationFDRep,
    quaternionInducedRotationChar_a]

/-- Character value of `quaternionInducedRotationFDRep hζ` on `xa i`. -/
@[simp]
theorem character_quaternionInducedRotationFDRep_xa {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (i : ZMod (2 * n)) :
    (quaternionInducedRotationFDRep hζ).character (QuaternionGroup.xa i) = 0 := by
  rw [← TauCeti.ClassFunction.ofFDRep_apply, ofFDRep_quaternionInducedRotationFDRep,
    quaternionInducedRotationChar_xa]

/-- Character value of `quaternionInducedRotationFDRep hζ` at `1`. -/
theorem character_quaternionInducedRotationFDRep_one {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    (quaternionInducedRotationFDRep hζ).character 1 = 2 := by
  rw [← TauCeti.ClassFunction.ofFDRep_apply, ofFDRep_quaternionInducedRotationFDRep,
    quaternionInducedRotationChar_one]

/-- Character invariance under inversion for `quaternionInducedRotationFDRep hζ`. -/
@[simp]
theorem character_quaternionInducedRotationFDRep_inv {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (g : QuaternionGroup n) :
    (quaternionInducedRotationFDRep hζ).character g⁻¹ =
      (quaternionInducedRotationFDRep hζ).character g := by
  rw [← TauCeti.ClassFunction.ofFDRep_apply, ofFDRep_quaternionInducedRotationFDRep,
    quaternionInducedRotationChar_inv, ← ofFDRep_quaternionInducedRotationFDRep,
    TauCeti.ClassFunction.ofFDRep_apply]

end InducedCharacter

/-! ### 4. Exact Schur Orthogonality and Irreducibility Criterion -/

section OrthogonalityAndIrreducibility

private lemma inv_pow_eq_one_of_pow_eq_one {n : ℕ} {ζ : ℂ} (hζ : ζ ^ (2 * n) = 1) :
    ζ⁻¹ ^ (2 * n) = 1 := by
  rw [inv_pow, hζ, inv_one]

private lemma comap_quaternionInducedRotationChar {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    TauCeti.ClassFunction.comap (TauCeti.quaternionRotations n).subtype
        (quaternionInducedRotationChar hζ) =
      quaternionRotationClassFunction hζ +
        quaternionRotationClassFunction (inv_pow_eq_one_of_pow_eq_one hζ) := by
  apply Subtype.ext
  funext x
  obtain ⟨i, hi⟩ := TauCeti.mem_quaternionRotations_iff.mp x.2
  have hx : x = ⟨QuaternionGroup.a i, TauCeti.a_mem_quaternionRotations i⟩ := Subtype.ext hi
  rw [hx]
  simp only [TauCeti.ClassFunction.comap_apply, Subgroup.coe_subtype, Submodule.coe_add,
    Pi.add_apply, quaternionInducedRotationChar_a, quaternionRotationClassFunction_a, inv_pow]

private lemma quaternionRotationUnitHom_eq_iff {n : ℕ} [NeZero n] {ζ₁ ζ₂ : ℂ}
    (hζ₁ : ζ₁ ^ (2 * n) = 1) (hζ₂ : ζ₂ ^ (2 * n) = 1) :
    quaternionRotationUnitHom hζ₁ = quaternionRotationUnitHom hζ₂ ↔ ζ₁ = ζ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval := congrArg (fun f : TauCeti.quaternionRotations n →* ℂˣ ↦
      (f ⟨QuaternionGroup.a 1, TauCeti.a_mem_quaternionRotations 1⟩ : ℂ)) h
    rw [coe_quaternionRotationUnitHom, coe_quaternionRotationUnitHom,
      TauCeti.quaternionRotationChar_a, TauCeti.quaternionRotationChar_a] at hval
    have hn1 : 1 < 2 * n := by have := NeZero.pos n; omega
    have hval1 : (1 : ZMod (2 * n)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn1]
    simpa [hval1] using hval
  · subst h
    rfl

private lemma pairing_quaternionRotationClassFunction {n : ℕ} [NeZero n]
    [Fintype (TauCeti.quaternionRotations n)] {ζ₁ ζ₂ : ℂ}
    (hζ₁ : ζ₁ ^ (2 * n) = 1) (hζ₂ : ζ₂ ^ (2 * n) = 1) :
    TauCeti.ClassFunction.characterPairing
        (quaternionRotationClassFunction hζ₁)
        (quaternionRotationClassFunction hζ₂) =
      if ζ₁ = ζ₂ then (1 : ℂ) else 0 := by
  let R := TauCeti.quaternionRotations n
  have : Invertible (Nat.card R : ℂ) := invertibleOfNonzero (by
    rw [card_quaternionRotations_cast]; exact two_mul_nat_cast_ne_zero n)
  have : CategoryTheory.Simple (quaternionRotationFDRep hζ₁) := by
    rw [quaternionRotationFDRep]; exact FDRep.simple_ofLinearCharacter _
  have : CategoryTheory.Simple (quaternionRotationFDRep hζ₂) := by
    rw [quaternionRotationFDRep]; exact FDRep.simple_ofLinearCharacter _
  rw [← ofFDRep_quaternionRotationFDRep hζ₁, ← ofFDRep_quaternionRotationFDRep hζ₂,
    TauCeti.ClassFunction.characterPairing_ofFDRep_orthonormal]
  simp only [quaternionRotationFDRep, FDRep.nonempty_iso_ofLinearCharacter_iff,
    quaternionRotationUnitHom_eq_iff]

/-- **Exact Schur inner-product formula for induced quaternion characters**: for `[NeZero n]`
and `(2 * n)`-th roots of unity `ζ₁, ζ₂ : ℂ`,
`characterPairing (Ind χ₁) (Ind χ₂) = (if ζ₁ = ζ₂ then 1 else 0) + (if ζ₁ = ζ₂⁻¹ then 1 else 0)`.
-/
theorem quaternionRotationChar_classFunction_orthog {n : ℕ} [NeZero n]
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ^ (2 * n) = 1) (hζ₂ : ζ₂ ^ (2 * n) = 1) :
    TauCeti.ClassFunction.characterPairing
        (quaternionInducedRotationChar hζ₁)
        (quaternionInducedRotationChar hζ₂) =
      (if ζ₁ = ζ₂ then (1 : ℂ) else 0) + (if ζ₁ = ζ₂⁻¹ then (1 : ℂ) else 0) := by
  classical
  rw [quaternionInducedRotationChar_def hζ₁,
    TauCeti.characterPairing_ind (card_quaternionGroup_ne_zero_cast n).isUnit,
    comap_quaternionInducedRotationChar hζ₂, map_add,
    pairing_quaternionRotationClassFunction hζ₁ hζ₂,
    pairing_quaternionRotationClassFunction hζ₁ (inv_pow_eq_one_of_pow_eq_one hζ₂)]

private lemma sum_range_root_eq {m : ℕ} {η : ℂ} (hη : η ^ m = 1) :
    ∑ i ∈ Finset.range m, η ^ i = if η = 1 then (m : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have hmul : (∑ i ∈ Finset.range m, η ^ i) * (η - 1) = 0 := by
      rw [geom_sum_mul, hη, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h)

private lemma sum_flatMap_pair (l : List ℕ) (g : ℕ → ℂ) :
    (l.flatMap fun i ↦ [g i, 0]).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

private lemma sum_map_range_eq (m : ℕ) (g : ℕ → ℂ) :
    ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- **Bridged sum over `TauCeti.quaternionElements`**: summing `quaternionInducedRotationChar hζ`
along `TauCeti.quaternionElements n` equals `4 * n` if `ζ = 1` and `0` otherwise. -/
theorem quaternionInducedRotationChar_sum_quaternionElements {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) :
    ((TauCeti.quaternionElements n).map (quaternionInducedRotationChar hζ).1).sum =
      if ζ = 1 then (4 * n : ℂ) else 0 := by
  have hflat : (TauCeti.quaternionElements n).map (quaternionInducedRotationChar hζ).1 =
      (List.range (2 * n)).flatMap fun i : ℕ ↦
        [ζ ^ (i : ZMod (2 * n)).val + (ζ ^ (i : ZMod (2 * n)).val)⁻¹, 0] := by
    change ((List.range (2 * n)).flatMap fun i : ℕ ↦
      [QuaternionGroup.a (i : ZMod (2 * n)),
        QuaternionGroup.xa (i : ZMod (2 * n))]).map
        (quaternionInducedRotationChar hζ).1 = _
    rw [List.map_flatMap]
    congr 1; funext i
    simp [quaternionInducedRotationChar_a, quaternionInducedRotationChar_xa]
  have hmap : ((List.range (2 * n)).map fun i : ℕ ↦
        ζ ^ (i : ZMod (2 * n)).val + (ζ ^ (i : ZMod (2 * n)).val)⁻¹) =
      ((List.range (2 * n)).map fun i : ℕ ↦ ζ ^ i + ζ⁻¹ ^ i) := by
    refine List.map_congr_left fun i hi ↦ ?_
    have hlt : i < 2 * n := List.mem_range.mp hi
    have hval : (i : ZMod (2 * n)).val = i := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, inv_pow]
  rw [hflat, sum_flatMap_pair, hmap, sum_map_range_eq, Finset.sum_add_distrib,
    sum_range_root_eq hζ, sum_range_root_eq (inv_pow_eq_one_of_pow_eq_one hζ)]
  have hiff : ζ⁻¹ = 1 ↔ ζ = 1 := inv_eq_one
  split_ifs with h1 h2 h2 <;> simp_all
  ring

/-- When `ζ ^ 2 ≠ 1`, the induced character `quaternionInducedRotationChar hζ` has Schur
self-pairing equal to `1`. -/
theorem quaternionInducedRotationChar_self_pairing_eq_one {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (hζ2 : ζ ^ 2 ≠ 1) :
    TauCeti.ClassFunction.characterPairing
        (quaternionInducedRotationChar hζ)
        (quaternionInducedRotationChar hζ) = 1 := by
  have hne : ζ ≠ ζ⁻¹ := fun heq ↦ hζ2 <| by
    calc ζ ^ 2 = ζ * ζ := sq ζ
      _ = ζ * ζ⁻¹ := by rw [← heq]
      _ = 1 := mul_inv_cancel₀ (unitRoot_ne_zero hζ)
  rw [quaternionRotationChar_classFunction_orthog hζ hζ]
  split_ifs <;> simp_all

/-- When `ζ ^ 2 ≠ 1`, the induced `2`-dimensional representation
`quaternionInducedRotationFDRep hζ` is irreducible. -/
theorem quaternionInducedRotationFDRep_isIrreducible {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (hζ2 : ζ ^ 2 ≠ 1) :
    Representation.IsIrreducible (quaternionInducedRotationFDRep hζ).ρ := by
  have : Invertible (Nat.card (QuaternionGroup n) : ℂ) :=
    invertibleOfNonzero (card_quaternionGroup_ne_zero_cast n)
  have hpair : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofCharacter (quaternionInducedRotationFDRep hζ).ρ)
      (TauCeti.ClassFunction.ofCharacter (quaternionInducedRotationFDRep hζ).ρ) = 1 := by
    rw [← TauCeti.ClassFunction.ofFDRep_eq_ofCharacter, ofFDRep_quaternionInducedRotationFDRep]
    exact quaternionInducedRotationChar_self_pairing_eq_one hζ hζ2
  rw [TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank] at hpair
  have hfin : Module.finrank ℂ
      (Representation.IntertwiningMap (quaternionInducedRotationFDRep hζ).ρ
        (quaternionInducedRotationFDRep hζ).ρ) = 1 :=
    Nat.cast_injective (R := ℂ) (by simpa using hpair)
  exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one hfin

/-- When `ζ ^ 2 ≠ 1`, `quaternionInducedRotationFDRep hζ` is a simple object of
`FDRep ℂ (QuaternionGroup n)`. -/
theorem quaternionInducedRotationFDRep_simple {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (hζ2 : ζ ^ 2 ≠ 1) :
    CategoryTheory.Simple (quaternionInducedRotationFDRep hζ) :=
  have : Representation.IsIrreducible (quaternionInducedRotationFDRep hζ).ρ :=
    quaternionInducedRotationFDRep_isIrreducible hζ hζ2
  FDRep.simple_of_isIrreducible (quaternionInducedRotationFDRep hζ)

/-- When `ζ ^ 2 ≠ 1`, the function underlying `quaternionInducedRotationChar hζ` belongs to
`TauCeti.irreducibleCharacters ℂ (QuaternionGroup n)`. -/
theorem quaternionInducedRotationChar_mem_irreducibleCharacters {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : ζ ^ (2 * n) = 1) (hζ2 : ζ ^ 2 ≠ 1) :
    (quaternionInducedRotationChar hζ : QuaternionGroup n → ℂ) ∈
      TauCeti.irreducibleCharacters ℂ (QuaternionGroup n) := by
  have : CategoryTheory.Simple (quaternionInducedRotationFDRep hζ) :=
    quaternionInducedRotationFDRep_simple hζ hζ2
  have hmem := FDRep.character_mem_irreducibleCharacters (quaternionInducedRotationFDRep hζ)
  have hfun : (quaternionInducedRotationChar hζ : QuaternionGroup n → ℂ) =
      (quaternionInducedRotationFDRep hζ).character := by
    funext g
    rw [← ofFDRep_quaternionInducedRotationFDRep hζ, TauCeti.ClassFunction.ofFDRep_apply]
  exact hfun ▸ hmem

/-- When `ζ ^ 2 ≠ 1`, the character of `quaternionInducedRotationFDRep hζ` belongs to
`TauCeti.irreducibleCharacters ℂ (QuaternionGroup n)`. -/
theorem character_quaternionInducedRotationFDRep_mem_irreducibleCharacters {n : ℕ} [NeZero n]
    {ζ : ℂ} (hζ : ζ ^ (2 * n) = 1) (hζ2 : ζ ^ 2 ≠ 1) :
    (quaternionInducedRotationFDRep hζ).character ∈
      TauCeti.irreducibleCharacters ℂ (QuaternionGroup n) := by
  have : CategoryTheory.Simple (quaternionInducedRotationFDRep hζ) :=
    quaternionInducedRotationFDRep_simple hζ hζ2
  exact FDRep.character_mem_irreducibleCharacters (quaternionInducedRotationFDRep hζ)

private lemma pow_two_ne_one_of_isPrimitiveRoot {n : ℕ} (hn : 2 ≤ n) {ζ : ℂ}
    (hprim : IsPrimitiveRoot ζ (2 * n)) : ζ ^ 2 ≠ 1 := by
  intro hsq
  rw [hprim.pow_eq_one_iff_dvd 2] at hsq
  have hle : 2 * n ≤ 2 := Nat.le_of_dvd (by decide) hsq
  omega

/-- For `2 ≤ n` and any primitive `(2 * n)`-th root of unity `ζ`, the induced `2`-dimensional
representation `quaternionInducedRotationFDRep hprim.pow_eq_one` is irreducible. -/
theorem quaternionInducedRotationFDRep_isIrreducible_of_isPrimitiveRoot {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {ζ : ℂ} (hprim : IsPrimitiveRoot ζ (2 * n)) :
    Representation.IsIrreducible (quaternionInducedRotationFDRep hprim.pow_eq_one).ρ :=
  quaternionInducedRotationFDRep_isIrreducible hprim.pow_eq_one
    (pow_two_ne_one_of_isPrimitiveRoot hn hprim)

/-- For `2 ≤ n` and any primitive `(2 * n)`-th root of unity `ζ`,
`quaternionInducedRotationFDRep hprim.pow_eq_one` is a simple object of
`FDRep ℂ (QuaternionGroup n)`. -/
theorem quaternionInducedRotationFDRep_simple_of_isPrimitiveRoot {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {ζ : ℂ} (hprim : IsPrimitiveRoot ζ (2 * n)) :
    CategoryTheory.Simple (quaternionInducedRotationFDRep hprim.pow_eq_one) :=
  quaternionInducedRotationFDRep_simple hprim.pow_eq_one
    (pow_two_ne_one_of_isPrimitiveRoot hn hprim)

/-- For `2 ≤ n` and any primitive `(2 * n)`-th root of unity `ζ`, the character of
`quaternionInducedRotationFDRep hprim.pow_eq_one` lies in
`TauCeti.irreducibleCharacters ℂ (QuaternionGroup n)`. -/
theorem character_quaternionInducedRotationFDRep_mem_irreducibleCharacters_of_isPrimitiveRoot
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {ζ : ℂ} (hprim : IsPrimitiveRoot ζ (2 * n)) :
    (quaternionInducedRotationFDRep hprim.pow_eq_one).character ∈
      TauCeti.irreducibleCharacters ℂ (QuaternionGroup n) :=
  character_quaternionInducedRotationFDRep_mem_irreducibleCharacters hprim.pow_eq_one
    (pow_two_ne_one_of_isPrimitiveRoot hn hprim)

/-- For any primitive `(2 * n)`-th root of unity `ζ` (`[NeZero n]`), the induced `2`-dimensional
representation `quaternionInducedRotationFDRep hprim.pow_eq_one` is faithful. -/
theorem quaternionInducedRotationFDRep_faithful_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : ℂ}
    (hprim : IsPrimitiveRoot ζ (2 * n)) :
    Function.Injective (quaternionInducedRotationFDRep hprim.pow_eq_one).ρ := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  have hchar : (quaternionInducedRotationFDRep hprim.pow_eq_one).character g = 2 := by
    rw [FDRep.character, hg, ← map_one (quaternionInducedRotationFDRep hprim.pow_eq_one).ρ]
    exact character_quaternionInducedRotationFDRep_one hprim.pow_eq_one
  rcases g with i | i
  · rw [character_quaternionInducedRotationFDRep_a] at hchar
    have hnz : ζ ^ i.val ≠ 0 := pow_ne_zero i.val (unitRoot_ne_zero hprim.pow_eq_one)
    have hmul := congrArg (· * ζ ^ i.val) hchar
    rw [add_mul, inv_mul_cancel₀ hnz] at hmul
    have hsq : (ζ ^ i.val - 1) ^ 2 = 0 := by
      calc (ζ ^ i.val - 1) ^ 2 = (ζ ^ i.val * ζ ^ i.val + 1) - 2 * ζ ^ i.val := by ring
        _ = 2 * ζ ^ i.val - 2 * ζ ^ i.val := by rw [hmul]
        _ = 0 := sub_self _
    have hpow : ζ ^ i.val = 1 :=
      sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hsq)
    have hdvd : 2 * n ∣ i.val := (hprim.pow_eq_one_iff_dvd i.val).mp hpow
    have hi0 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd i.val_lt
    have hi : i = 0 := by rw [← ZMod.natCast_zmod_val i, hi0, Nat.cast_zero]
    rw [hi, ← QuaternionGroup.one_def]
    exact Subgroup.one_mem _
  · rw [character_quaternionInducedRotationFDRep_xa] at hchar
    norm_num at hchar

end OrthogonalityAndIrreducibility

/-! ### 5. Faithful Irreducible $2$-Dimensional Representation of $Q_8$ and Non-Vacuity -/

section QuaternionTwo

/-- Complex unit `Complex.I` satisfies `I ^ (2 * 2) = 1`. -/
theorem complex_I_pow_four_eq_one : (Complex.I : ℂ) ^ (2 * 2) = 1 := by
  norm_num [pow_succ, Complex.I_sq]

/-- The $2$-dimensional complex `FDRep` of `QuaternionGroup 2` ($Q_8$) induced from the faithful
linear rotation character `TauCeti.quaternionGroupTwoRotationChar`. -/
noncomputable def quaternionTwoInducedFDRep : FDRep ℂ (QuaternionGroup 2) :=
  TauCeti.indFDRep (FDRep.ofLinearCharacter TauCeti.quaternionGroupTwoRotationChar)

/-- `quaternionTwoInducedFDRep` agrees identically with `quaternionInducedRotationFDRep` at
`ζ = Complex.I`. -/
theorem quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep :
    quaternionTwoInducedFDRep = quaternionInducedRotationFDRep complex_I_pow_four_eq_one := by
  rw [quaternionTwoInducedFDRep, quaternionInducedRotationFDRep_def, quaternionRotationFDRep]
  congr 2
  apply MonoidHom.ext
  intro x
  apply Units.ext
  obtain ⟨i, hi⟩ := TauCeti.mem_quaternionRotations_iff.mp x.2
  have hx : x = ⟨QuaternionGroup.a i, TauCeti.a_mem_quaternionRotations i⟩ := Subtype.ext hi
  rw [hx, coe_quaternionRotationUnitHom, TauCeti.quaternionRotationChar_a,
    TauCeti.coe_quaternionGroupTwoRotationChar_a]

/-- `quaternionTwoInducedFDRep` has complex dimension `2`. -/
@[simp]
theorem finrank_quaternionTwoInducedFDRep :
    Module.finrank ℂ quaternionTwoInducedFDRep = 2 := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep]
  exact finrank_quaternionInducedRotationFDRep complex_I_pow_four_eq_one

/-- The class function of `quaternionTwoInducedFDRep` equals
`quaternionInducedRotationChar complex_I_pow_four_eq_one`. -/
theorem ofFDRep_quaternionTwoInducedFDRep :
    TauCeti.ClassFunction.ofFDRep quaternionTwoInducedFDRep =
      quaternionInducedRotationChar complex_I_pow_four_eq_one := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep]
  exact ofFDRep_quaternionInducedRotationFDRep complex_I_pow_four_eq_one

/-- `quaternionTwoInducedFDRep` has character value `2` at `a 0 = 1`. -/
theorem character_quaternionTwoInducedFDRep_a_zero :
    quaternionTwoInducedFDRep.character (QuaternionGroup.a 0) = 2 := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep,
    character_quaternionInducedRotationFDRep_a]
  norm_num [ZMod.val_zero]

/-- `quaternionTwoInducedFDRep` has character value `0` at `a 1`. -/
theorem character_quaternionTwoInducedFDRep_a_one :
    quaternionTwoInducedFDRep.character (QuaternionGroup.a 1) = 0 := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep,
    character_quaternionInducedRotationFDRep_a, show (1 : ZMod (2 * 2)).val = 1 by decide,
    pow_one, Complex.inv_I]
  ring

/-- `quaternionTwoInducedFDRep` has character value `-2` at `a 2`. -/
theorem character_quaternionTwoInducedFDRep_a_two :
    quaternionTwoInducedFDRep.character (QuaternionGroup.a 2) = -2 := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep,
    character_quaternionInducedRotationFDRep_a, show (2 : ZMod (2 * 2)).val = 2 by decide,
    Complex.I_sq]
  norm_num

/-- `quaternionTwoInducedFDRep` has character value `0` at `a 3`. -/
theorem character_quaternionTwoInducedFDRep_a_three :
    quaternionTwoInducedFDRep.character (QuaternionGroup.a 3) = 0 := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep,
    character_quaternionInducedRotationFDRep_a, show (3 : ZMod (2 * 2)).val = 3 by decide]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Complex.I_sq, neg_one_mul]
  rw [hI3, inv_neg, Complex.inv_I, neg_neg]
  ring

/-- `quaternionTwoInducedFDRep` vanishes on all non-rotations `xa i`. -/
@[simp]
theorem character_quaternionTwoInducedFDRep_xa (i : ZMod (2 * 2)) :
    quaternionTwoInducedFDRep.character (QuaternionGroup.xa i) = 0 := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep,
    character_quaternionInducedRotationFDRep_xa]

/-- `quaternionTwoInducedFDRep` is a faithful representation of `QuaternionGroup 2`. -/
theorem quaternionTwoInducedFDRep_faithful :
    Function.Injective quaternionTwoInducedFDRep.ρ := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep]
  exact quaternionInducedRotationFDRep_faithful_of_isPrimitiveRoot Complex.isPrimitiveRoot_I

/-- `quaternionTwoInducedFDRep` has Schur character self-pairing `1`. -/
theorem quaternionTwoInducedFDRep_self_pairing :
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep quaternionTwoInducedFDRep)
        (TauCeti.ClassFunction.ofFDRep quaternionTwoInducedFDRep) = 1 := by
  rw [ofFDRep_quaternionTwoInducedFDRep]
  exact quaternionInducedRotationChar_self_pairing_eq_one complex_I_pow_four_eq_one
    (by rw [Complex.I_sq]; norm_num)

/-- `quaternionTwoInducedFDRep` is irreducible as a representation. -/
theorem quaternionTwoInducedFDRep_isIrreducible :
    Representation.IsIrreducible quaternionTwoInducedFDRep.ρ := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep]
  exact quaternionInducedRotationFDRep_isIrreducible_of_isPrimitiveRoot
    (le_refl 2) Complex.isPrimitiveRoot_I

/-- `quaternionTwoInducedFDRep` is a simple object of `FDRep ℂ (QuaternionGroup 2)`. -/
theorem quaternionTwoInducedFDRep_simple :
    CategoryTheory.Simple quaternionTwoInducedFDRep := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep]
  exact quaternionInducedRotationFDRep_simple_of_isPrimitiveRoot
    (le_refl 2) Complex.isPrimitiveRoot_I

/-- The character of `quaternionTwoInducedFDRep` belongs to
`TauCeti.irreducibleCharacters ℂ (QuaternionGroup 2)`. -/
theorem quaternionTwoInducedFDRep_mem_irreducibleCharacters :
    quaternionTwoInducedFDRep.character ∈
      TauCeti.irreducibleCharacters ℂ (QuaternionGroup 2) := by
  rw [quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep]
  exact character_quaternionInducedRotationFDRep_mem_irreducibleCharacters_of_isPrimitiveRoot
    (le_refl 2) Complex.isPrimitiveRoot_I

/-- **Bundled $Q_8$ induced rotation-character bridge**: `quaternionTwoInducedFDRep` agrees with
`quaternionInducedRotationFDRep complex_I_pow_four_eq_one`, has dimension `2`, exact character
values `2, 0, -2, 0` on `a 0, a 1, a 2, a 3` and `0` on `xa i`, is faithful, has Schur
self-pairing `1`, is irreducible and simple, and belongs to
`TauCeti.irreducibleCharacters ℂ (QuaternionGroup 2)`. -/
theorem quaternionTwoRotationChar_irreducible_normOne :
    quaternionTwoInducedFDRep = quaternionInducedRotationFDRep complex_I_pow_four_eq_one ∧
      Module.finrank ℂ quaternionTwoInducedFDRep = 2 ∧
      quaternionTwoInducedFDRep.character (QuaternionGroup.a 0) = 2 ∧
      quaternionTwoInducedFDRep.character (QuaternionGroup.a 1) = 0 ∧
      quaternionTwoInducedFDRep.character (QuaternionGroup.a 2) = -2 ∧
      quaternionTwoInducedFDRep.character (QuaternionGroup.a 3) = 0 ∧
      (∀ i : ZMod (2 * 2), quaternionTwoInducedFDRep.character (QuaternionGroup.xa i) = 0) ∧
      Function.Injective quaternionTwoInducedFDRep.ρ ∧
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep quaternionTwoInducedFDRep)
        (TauCeti.ClassFunction.ofFDRep quaternionTwoInducedFDRep) = 1 ∧
      Representation.IsIrreducible quaternionTwoInducedFDRep.ρ ∧
      CategoryTheory.Simple quaternionTwoInducedFDRep ∧
      quaternionTwoInducedFDRep.character ∈
        TauCeti.irreducibleCharacters ℂ (QuaternionGroup 2) :=
  ⟨quaternionTwoInducedFDRep_eq_quaternionInducedRotationFDRep,
    finrank_quaternionTwoInducedFDRep,
    character_quaternionTwoInducedFDRep_a_zero,
    character_quaternionTwoInducedFDRep_a_one,
    character_quaternionTwoInducedFDRep_a_two,
    character_quaternionTwoInducedFDRep_a_three,
    character_quaternionTwoInducedFDRep_xa,
    quaternionTwoInducedFDRep_faithful,
    quaternionTwoInducedFDRep_self_pairing,
    quaternionTwoInducedFDRep_isIrreducible,
    quaternionTwoInducedFDRep_simple,
    quaternionTwoInducedFDRep_mem_irreducibleCharacters⟩

private theorem quaternionSylowAndRotationChar_nonvacuity_witness :
    Nontrivial (QuaternionGroup 3) ∧
      Group.IsSupersolvable (QuaternionGroup 3) ∧
      (Subgroup.pCore 3 (QuaternionGroup 3)).IsHallPiSubgroup {3} ∧
      IsCyclic (Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup 3)) ∧
      (∃ (ζ : ℂ) (hprim : IsPrimitiveRoot ζ (2 * 3)),
        Representation.IsIrreducible
          (quaternionInducedRotationFDRep hprim.pow_eq_one).ρ) ∧
      Nontrivial (QuaternionGroup 2) ∧
      Representation.IsIrreducible quaternionTwoInducedFDRep.ρ := by
  have hprim6 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 6)) (2 * 3) := by
    simpa using Complex.isPrimitiveRoot_exp 6 (by decide)
  refine ⟨inferInstance, quaternionGroup_isSupersolvable 3,
    (quaternionGroup_oddSylow_normalHall (n := 3) Nat.prime_three (by decide)).2.1,
    quaternionGroup_oddPiCore_isCyclic 3,
    ⟨Complex.exp (2 * Real.pi * Complex.I / 6), hprim6,
      quaternionInducedRotationFDRep_isIrreducible_of_isPrimitiveRoot (by decide) hprim6⟩,
    inferInstance, quaternionTwoInducedFDRep_isIrreducible⟩

example :
    Nontrivial (QuaternionGroup 3) ∧
      Group.IsSupersolvable (QuaternionGroup 3) ∧
      (Subgroup.pCore 3 (QuaternionGroup 3)).IsHallPiSubgroup {3} ∧
      IsCyclic (Subgroup.piCore ({2}ᶜ : Set ℕ) (QuaternionGroup 3)) ∧
      (∃ (ζ : ℂ) (hprim : IsPrimitiveRoot ζ (2 * 3)),
        Representation.IsIrreducible
          (quaternionInducedRotationFDRep hprim.pow_eq_one).ρ) ∧
      Nontrivial (QuaternionGroup 2) ∧
      Representation.IsIrreducible quaternionTwoInducedFDRep.ρ :=
  quaternionSylowAndRotationChar_nonvacuity_witness

end QuaternionTwo

end PaperLib.GroupTheory.Sylow
