/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.PGroup.LowExponentDerived
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.Data.Nat.Factorization.PrimePow
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Generalized Quaternion Exponents, Low-Exponent Derived Length, and Order-8 Dichotomy

This module bridges the explicit presentation and exponent formulas for generalized quaternion
(dicyclic) groups `QuaternionGroup n` ($Q_{4n}$) with Philip Hall's low-exponent $p$-group
derived-length bounds (`PaperLib.GroupTheory.PGroup.LowExponentDerived`), derived length and
metabelianity (`PaperLib.GroupTheory.Solvable.DerivedLength`), and the exact classification of
non-abelian groups of order $8$ via dihedral recognition (`TauCeti.nonempty_dihedralGroup_mulEquiv`)
and `TauCeti.exponent_quaternionGroup_two`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Exact exponents of `QuaternionGroup n` and `QuaternionGroup (2 ^ k)`**:
   Bridging `QuaternionGroup.exponent` (`Monoid.exponent (QuaternionGroup n) = 2 * lcm n 2`),
   `DihedralGroup.exponent`, and `QuaternionGroup.nat_card_two_pow`, we establish
   `PaperLib.GroupTheory.Exponent.quaternionGroup_exponent_of_even` (`2 * n`),
   `PaperLib.GroupTheory.Exponent.quaternionGroup_exponent_of_odd` (`4 * n`),
   `PaperLib.GroupTheory.Exponent.quaternionTwoPow_exponent_exact` (`exp(Q_{2^{k+2}}) = 2^{k+1}`
   for `1 ≤ k`, half the group order), the unified formula
   `PaperLib.GroupTheory.Exponent.quaternionTwoPow_exponent_all` (`2 ^ (max k 1 + 1)`), the
   dihedral bridge
   `PaperLib.GroupTheory.Exponent.dihedralTwoPow_exponent_eq_quaternionTwoPow_exponent`,
   and concrete evaluations on `Q_4`, `Q_{16}`, `Q_{32}`, and `Q_0`.
2. **Derived length and sharpness of Philip Hall's low-exponent bounds**:
   Since `[Q_{4n}, Q_{4n}] = ⟨a^2⟩` (`Subgroup.zpowers (a 2)`) is cyclic, every
   `QuaternionGroup n` (including `n = 0`) is metabelian (`Group.IsMetabelian`), with exact
   derived length `1` at `n = 1` and `2` for all `n ≠ 1`. Evaluating at `Q_4`, `Q_8`, `Q_{16}`,
   `Q_{32}` (orders `2^2, 2^3, 2^4, 2^5`) exhibits exact sharpness of
   `IsPGroup.derivedLength_le_one_of_natCard_dvd_sq` and
   `IsPGroup.derivedLength_le_two_of_natCard_eq_pow_le_five`.
3. **Exact order-8 non-abelian classification and non-central involution dichotomy**:
   Every non-abelian group `G` of order `8` contains an element `r` of order `4` (since exponent
   `2` or an order-`8` element forces commutativity). If `G` admits a non-central involution
   `x ∉ Z(G)`, then `R = ⟨r⟩` has index `2` and `r^2 ∈ Z(G)`, forcing `x ∉ R` and
   `x * r * x⁻¹ = r⁻¹`; applying `TauCeti.nonempty_dihedralGroup_mulEquiv` to `s = x` and
   `t = x * r` yields `DihedralGroup 4 ≃* G`. Combined with
   `IsPGroup.exists_noncentral_orderOf_eq_two_or_quaternion_of_natCard_eq_eight` and
   `QuaternionGroup.not_nonempty_mulEquiv_dihedralGroup`, every non-abelian group of order `8`
   is exclusively `DihedralGroup 4` (`D_8`, iff it has a non-central involution) or
   `QuaternionGroup 2` (`Q_8`, iff every involution is central), always with exponent `4` (via
   `TauCeti.exponent_dihedralGroup_four` and `TauCeti.exponent_quaternionGroup_two`), derived
   length `2`, and center cardinality `2`, contrasting with odd prime-cube non-abelian groups
   (`IsPGroup.exists_noncentral_orderOf_eq_prime_of_natCard_eq_cube`).

## Main results

- **Exponents**: `PaperLib.GroupTheory.Exponent.quaternionGroup_exponent_of_even`,
  `PaperLib.GroupTheory.Exponent.quaternionGroup_exponent_of_odd`,
  `PaperLib.GroupTheory.Exponent.quaternionGroup_exponent_eq_natCard_of_odd`,
  `PaperLib.GroupTheory.Exponent.quaternionGroup_two_mul_exponent_eq_natCard_of_even`,
  `PaperLib.GroupTheory.Exponent.quaternionTwoPow_exponent_exact`,
  `PaperLib.GroupTheory.Exponent.quaternionTwoPow_exponent_all`,
  `PaperLib.GroupTheory.Exponent.quaternionTwoPow_two_mul_exponent_eq_natCard`,
  `PaperLib.GroupTheory.Exponent.quaternionTwoPow_exponent_half_card`,
  `PaperLib.GroupTheory.Exponent.dihedralTwoPow_exponent_eq_quaternionTwoPow_exponent`,
  `PaperLib.GroupTheory.Exponent.dihedralFour_exponent_ne_quaternionFour_exponent`,
  `PaperLib.GroupTheory.Exponent.quaternionZero_exponent_eq_zero`,
  `PaperLib.GroupTheory.Exponent.quaternionFour_exponent_eq_four`,
  `PaperLib.GroupTheory.Exponent.quaternionSixteen_exponent_eq_eight`,
  `PaperLib.GroupTheory.Exponent.quaternionThirtyTwo_exponent_eq_sixteen`.
- **Derived length and Hall sharpness**:
  `PaperLib.GroupTheory.Exponent.quaternionGroup_isMetabelian`,
  `PaperLib.GroupTheory.Exponent.quaternionGroup_derivedLength_le_two`,
  `PaperLib.GroupTheory.Exponent.quaternionGroup_one_derivedLength_eq_one`,
  `PaperLib.GroupTheory.Exponent.quaternionGroup_derivedLength_eq_two_of_ne_one`,
  `PaperLib.GroupTheory.Exponent.quaternionGroup_derivedLength_exact`,
  `PaperLib.GroupTheory.Exponent.dihedralGroup_derivedLength_exact`,
  `PaperLib.GroupTheory.Exponent.quaternionZero_derivedLength_eq_two`,
  `PaperLib.GroupTheory.Exponent.quaternionEight_derivedLength_eq_two`,
  `PaperLib.GroupTheory.Exponent.quaternionSixteen_derivedLength_eq_two`,
  `PaperLib.GroupTheory.Exponent.quaternionThirtyTwo_derivedLength_eq_two`,
  `PaperLib.GroupTheory.Exponent.quaternionTwoPow_derivedLength_exact`,
  `PaperLib.GroupTheory.Exponent.quaternionTwoPow_hall_derivedLength_sharpness`,
  `PaperLib.GroupTheory.Exponent.quaternionTwoPow_sixtyFour_beyond_hall_exponent`.
- **Order-8 classification and prime-cube contrast**:
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_has_orderFour_element`,
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_dihedral_of_noncentral_involution`,
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_dihedralOrQuaternion`,
  `PaperLib.GroupTheory.Exponent.not_nonempty_dihedralFour_and_quaternionTwo`,
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_exclusive_dichotomy`,
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_noncentral_involution_iff_dihedral`,
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_all_involutions_central_iff_quaternion`,
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_exponent_eq_four`,
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_isMetabelian`,
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_derivedLength_eq_two`,
  `PaperLib.GroupTheory.Exponent.orderEight_nonabelian_center_card_eq_two`,
  `PaperLib.GroupTheory.Exponent.exists_nonabelian_order_prime_cube`,
  `PaperLib.GroupTheory.Exponent.orderPrimeCube_odd_vs_two_noncentral_contrast`.

## References

* P. Hall, *A contribution to the theory of groups of prime-power order*, Proc. London Math. Soc.
  (2) **36** (1934), 29--95.
* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), AMS Chelsea Publishing Series, vol. 301,
  American Mathematical Society, Ch. 5, Sections 1--4, ISBN 978-0-8218-4342-0.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. I,
  Sections 2--6, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

generalized quaternion group, dihedral group, group exponent, derived length, Philip Hall bound,
order-8 group classification
-/

public section

namespace PaperLib.GroupTheory.Exponent

/-! ### 1. Exact Exponents of Generalized Quaternion Groups -/

section Exponents

private lemma lcm_nat_two_of_odd {n : ℕ} (hn : Odd n) : lcm n 2 = 2 * n := by
  have hcop : Nat.Coprime n 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hn.not_two_dvd_nat).symm
  change Nat.lcm n 2 = 2 * n
  rw [hcop.lcm_eq_mul, mul_comm]

/-- When `n` is even (including `n = 0`), the generalized quaternion group `QuaternionGroup n`
has exponent `2 * n`. -/
theorem quaternionGroup_exponent_of_even {n : ℕ} (hn : Even n) :
    Monoid.exponent (QuaternionGroup n) = 2 * n := by
  rw [QuaternionGroup.exponent]
  change 2 * Nat.lcm n 2 = 2 * n
  rw [Nat.lcm_eq_left hn.two_dvd]

/-- When `n` is odd, the generalized quaternion group `QuaternionGroup n` has exponent `4 * n`. -/
theorem quaternionGroup_exponent_of_odd {n : ℕ} (hn : Odd n) :
    Monoid.exponent (QuaternionGroup n) = 4 * n := by
  rw [QuaternionGroup.exponent, lcm_nat_two_of_odd hn]
  ring

/-- For odd `n`, the exponent of `QuaternionGroup n` equals its group order `4 * n`. -/
theorem quaternionGroup_exponent_eq_natCard_of_odd {n : ℕ} (hn : Odd n) :
    Monoid.exponent (QuaternionGroup n) = Nat.card (QuaternionGroup n) := by
  rw [quaternionGroup_exponent_of_odd hn, QuaternionGroup.nat_card]

/-- For even `n` (including `n = 0`), twice the exponent of `QuaternionGroup n` equals its
cardinality `4 * n`. -/
theorem quaternionGroup_two_mul_exponent_eq_natCard_of_even {n : ℕ} (hn : Even n) :
    2 * Monoid.exponent (QuaternionGroup n) = Nat.card (QuaternionGroup n) := by
  rw [quaternionGroup_exponent_of_even hn, QuaternionGroup.nat_card]
  ring

/-- For `1 ≤ k`, the generalized quaternion $2$-group `QuaternionGroup (2 ^ k)` of order
$2^{k+2}$ has exact exponent $2^{k+1}$. -/
theorem quaternionTwoPow_exponent_exact {k : ℕ} (hk : 1 ≤ k) :
    Monoid.exponent (QuaternionGroup (2 ^ k)) = 2 ^ (k + 1) := by
  have heven : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  rw [quaternionGroup_exponent_of_even heven, mul_comm, pow_succ]

/-- For every `k : ℕ` (including `k = 0`), the exponent of `QuaternionGroup (2 ^ k)` equals
`2 ^ (max k 1 + 1)`. -/
theorem quaternionTwoPow_exponent_all (k : ℕ) :
    Monoid.exponent (QuaternionGroup (2 ^ k)) = 2 ^ (max k 1 + 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hodd : Odd (2 ^ 0) := by decide
    rw [quaternionGroup_exponent_of_odd hodd]
    decide
  · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
    rw [quaternionTwoPow_exponent_exact hk1, max_eq_left hk1]

/-- For `1 ≤ k`, twice the exponent of `QuaternionGroup (2 ^ k)` equals its cardinality
`2 ^ (k + 2)`. -/
theorem quaternionTwoPow_two_mul_exponent_eq_natCard {k : ℕ} (hk : 1 ≤ k) :
    2 * Monoid.exponent (QuaternionGroup (2 ^ k)) = Nat.card (QuaternionGroup (2 ^ k)) := by
  rw [quaternionTwoPow_exponent_exact hk, QuaternionGroup.nat_card_two_pow, mul_comm, ← pow_succ]

/-- For `1 ≤ k`, the exponent of `QuaternionGroup (2 ^ k)` equals half its group order. -/
theorem quaternionTwoPow_exponent_half_card {k : ℕ} (hk : 1 ≤ k) :
    Monoid.exponent (QuaternionGroup (2 ^ k)) = Nat.card (QuaternionGroup (2 ^ k)) / 2 := by
  rw [← quaternionTwoPow_two_mul_exponent_eq_natCard hk, mul_comm,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- For `1 ≤ k`, the dihedral and generalized quaternion $2$-groups of the same order $2^{k+2}$
have equal exponent $2^{k+1}$. -/
theorem dihedralTwoPow_exponent_eq_quaternionTwoPow_exponent {k : ℕ} (hk : 1 ≤ k) :
    Monoid.exponent (DihedralGroup (2 ^ (k + 1))) = Monoid.exponent (QuaternionGroup (2 ^ k)) := by
  have heven : Even (2 ^ (k + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  rw [DihedralGroup.exponent]
  change Nat.lcm (2 ^ (k + 1)) 2 = Monoid.exponent (QuaternionGroup (2 ^ k))
  rw [Nat.lcm_eq_left heven.two_dvd, quaternionTwoPow_exponent_exact hk]

/-- At the abelian order-$4$ boundary (`k = 0`), `DihedralGroup 2` (`V_4`, exponent `2`) and
`QuaternionGroup 1` (`C_4`, exponent `4`) are separated by their exponents. -/
theorem dihedralFour_exponent_ne_quaternionFour_exponent :
    Monoid.exponent (DihedralGroup 2) = 2 ∧ Monoid.exponent (QuaternionGroup 1) = 4 := by
  refine ⟨?_, ?_⟩
  · rw [DihedralGroup.exponent]
    decide
  · exact quaternionGroup_exponent_of_odd (n := 1) odd_one

/-- The infinite dicyclic group `QuaternionGroup 0` has exponent `0`. -/
theorem quaternionZero_exponent_eq_zero : Monoid.exponent (QuaternionGroup 0) = 0 := by
  rw [quaternionGroup_exponent_of_even (by decide : Even 0), mul_zero]

/-- The cyclic quaternion-family boundary group `QuaternionGroup 1` of order `4` has exponent
`4`. -/
theorem quaternionFour_exponent_eq_four : Monoid.exponent (QuaternionGroup 1) = 4 :=
  dihedralFour_exponent_ne_quaternionFour_exponent.2

/-- The generalized quaternion group `Q_{16}` (`QuaternionGroup 4`) has exponent `8`. -/
theorem quaternionSixteen_exponent_eq_eight : Monoid.exponent (QuaternionGroup 4) = 8 := by
  simpa using quaternionTwoPow_exponent_exact (k := 2) (by decide)

/-- The generalized quaternion group `Q_{32}` (`QuaternionGroup 8`) has exponent `16`. -/
theorem quaternionThirtyTwo_exponent_eq_sixteen : Monoid.exponent (QuaternionGroup 8) = 16 := by
  simpa using quaternionTwoPow_exponent_exact (k := 3) (by decide)

end Exponents

/-! ### 2. Derived Length and Sharpness of Philip Hall's Low-Exponent Bounds -/

section DerivedLengthAndSharpness

private lemma derivedLength_eq_two_of_isMetabelian {G : Type*} [Group G]
    [Group.IsMetabelian G] (hnonab : ¬ IsMulCommutative G) :
    Group.derivedLength G = 2 := by
  have hle : Group.derivedLength G ≤ 2 :=
    Group.derivedLength_le_two_iff_isMetabelian.mpr inferInstance
  have hgt : 1 < Group.derivedLength G := by
    by_contra h1
    push Not at h1
    exact hnonab (Group.derivedLength_le_one_iff_isMulCommutative.mp h1)
  omega

/-- Every generalized quaternion group `QuaternionGroup n` (for all `n : ℕ`, including `n = 0`)
is metabelian, since its commutator subgroup equals the cyclic group `Subgroup.zpowers (a 2)`. -/
theorem quaternionGroup_isMetabelian (n : ℕ) : Group.IsMetabelian (QuaternionGroup n) := by
  rw [Group.isMetabelian_iff_isMulCommutative_commutator,
    QuaternionGroup.commutator_eq_zpowers_a_two n]
  infer_instance

/-- Every generalized quaternion group `QuaternionGroup n` has derived length at most `2`. -/
theorem quaternionGroup_derivedLength_le_two (n : ℕ) :
    Group.derivedLength (QuaternionGroup n) ≤ 2 := by
  have : Group.IsMetabelian (QuaternionGroup n) := quaternionGroup_isMetabelian n
  exact Group.derivedLength_le_two_iff_isMetabelian.mpr inferInstance

/-- The abelian boundary group `QuaternionGroup 1` (`C_4`, order `4 = 2^2`) has derived length
`1`, matching `IsPGroup.derivedLength_le_one_of_natCard_dvd_sq`. -/
theorem quaternionGroup_one_derivedLength_eq_one :
    Group.derivedLength (QuaternionGroup 1) = 1 := by
  have hcard : Nat.card (QuaternionGroup 1) ∣ 2 ^ 2 := by
    rw [QuaternionGroup.nat_card]
    decide
  have hle : Group.derivedLength (QuaternionGroup 1) ≤ 1 :=
    IsPGroup.derivedLength_le_one_of_natCard_dvd_sq Nat.prime_two hcard
  have : Group.IsMetabelian (QuaternionGroup 1) := quaternionGroup_isMetabelian 1
  have hne0 : Group.derivedLength (QuaternionGroup 1) ≠ 0 := fun h0 ↦
    not_subsingleton (QuaternionGroup 1) (Group.derivedLength_eq_zero_iff.mp h0)
  omega

/-- Every non-abelian generalized quaternion group `QuaternionGroup n` (`n ≠ 1`, including
`n = 0`) has derived length exactly `2`. -/
theorem quaternionGroup_derivedLength_eq_two_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    Group.derivedLength (QuaternionGroup n) = 2 := by
  have : Group.IsMetabelian (QuaternionGroup n) := quaternionGroup_isMetabelian n
  have hnonab : ¬ IsMulCommutative (QuaternionGroup n) := by
    rw [QuaternionGroup.commutative_iff]
    exact hn
  exact derivedLength_eq_two_of_isMetabelian hnonab

/-- Exact derived length formula for all generalized quaternion groups `QuaternionGroup n`:
`1` when `n = 1` and `2` otherwise. -/
theorem quaternionGroup_derivedLength_exact (n : ℕ) :
    Group.derivedLength (QuaternionGroup n) = if n = 1 then 1 else 2 := by
  by_cases hn : n = 1
  · subst hn
    simp [quaternionGroup_one_derivedLength_eq_one]
  · simp [hn, quaternionGroup_derivedLength_eq_two_of_ne_one hn]

/-- Exact derived length formula for all dihedral groups `DihedralGroup n`: `1` when `n = 1` or
`n = 2`, and `2` otherwise. -/
theorem dihedralGroup_derivedLength_exact (n : ℕ) :
    Group.derivedLength (DihedralGroup n) = if n = 1 ∨ n = 2 then 1 else 2 := by
  have : Group.IsMetabelian (DihedralGroup n) := DihedralGroup.isMetabelian n
  by_cases hn : n = 1 ∨ n = 2
  · have : IsMulCommutative (DihedralGroup n) := DihedralGroup.commutative_iff.mpr hn
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    exact Group.derivedLength_eq_one_iff.mpr ⟨inferInstance, inferInstance⟩
  · have hnonab : ¬ IsMulCommutative (DihedralGroup n) := fun h ↦
      hn (DihedralGroup.commutative_iff.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact derivedLength_eq_two_of_isMetabelian hnonab

/-- The infinite dicyclic group `QuaternionGroup 0` has derived length `2`. -/
theorem quaternionZero_derivedLength_eq_two : Group.derivedLength (QuaternionGroup 0) = 2 :=
  quaternionGroup_derivedLength_eq_two_of_ne_one (by decide)

/-- The quaternion group `Q_8` (`QuaternionGroup 2`) has derived length `2`. -/
theorem quaternionEight_derivedLength_eq_two : Group.derivedLength (QuaternionGroup 2) = 2 :=
  QuaternionGroup.derivedLength_two

/-- The generalized quaternion group `Q_{16}` (`QuaternionGroup 4`, order `2^4`) has derived
length `2`. -/
theorem quaternionSixteen_derivedLength_eq_two : Group.derivedLength (QuaternionGroup 4) = 2 :=
  quaternionGroup_derivedLength_eq_two_of_ne_one (by decide)

/-- The generalized quaternion group `Q_{32}` (`QuaternionGroup 8`, order `2^5`) has derived
length `2`. -/
theorem quaternionThirtyTwo_derivedLength_eq_two : Group.derivedLength (QuaternionGroup 8) = 2 :=
  quaternionGroup_derivedLength_eq_two_of_ne_one (by decide)

/-- Exact derived length formula along the 2-power tower `QuaternionGroup (2 ^ k)`. -/
theorem quaternionTwoPow_derivedLength_exact (k : ℕ) :
    Group.derivedLength (QuaternionGroup (2 ^ k)) = if k = 0 then 1 else 2 := by
  by_cases hk : k = 0
  · subst hk
    simpa using quaternionGroup_one_derivedLength_eq_one
  · have hne : (2 : ℕ) ^ k ≠ 1 := by
      intro hpow
      have hlt : 1 < 2 ^ k := one_lt_pow₀ (by decide) hk
      omega
    simp [hk, quaternionGroup_derivedLength_eq_two_of_ne_one hne]

private lemma quaternionTwoPow_derivedLength_le_two_hall {k : ℕ} (hk : k ≤ 3) :
    Group.derivedLength (QuaternionGroup (2 ^ k)) ≤ 2 := by
  have hcard : Nat.card (QuaternionGroup (2 ^ k)) = 2 ^ (k + 2) :=
    QuaternionGroup.nat_card_two_pow k
  exact IsPGroup.derivedLength_le_two_of_natCard_eq_pow_le_five Nat.prime_two hcard (by omega)

/-- **Sharpness of Philip Hall's low-exponent $p$-group derived length bounds**:
`IsPGroup.derivedLength_le_one_of_natCard_dvd_sq` is attained with equality (`= 1`) at `Q_4`
(order `2^2`), and `IsPGroup.derivedLength_le_two_of_natCard_eq_pow_le_five` is attained with
equality (`= 2`) across the quaternion $2$-groups `Q_8`, `Q_{16}`, and `Q_{32}` of orders
`2^3`, `2^4`, and `2^5`. -/
theorem quaternionTwoPow_hall_derivedLength_sharpness :
    (Nat.card (QuaternionGroup 1) = 2 ^ 2 ∧
      Group.derivedLength (QuaternionGroup 1) = 1) ∧
    (Nat.card (QuaternionGroup 2) = 2 ^ 3 ∧
      Group.derivedLength (QuaternionGroup 2) = 2) ∧
    (Nat.card (QuaternionGroup 4) = 2 ^ 4 ∧
      Group.derivedLength (QuaternionGroup 4) = 2) ∧
    (Nat.card (QuaternionGroup 8) = 2 ^ 5 ∧
      Group.derivedLength (QuaternionGroup 8) = 2) := by
  have hcard4 : Nat.card (QuaternionGroup 1) = 2 ^ 2 := by
    simpa using QuaternionGroup.nat_card_two_pow 0
  have hcard8 : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    simpa using QuaternionGroup.nat_card_two_pow 1
  have hcard16 : Nat.card (QuaternionGroup 4) = 2 ^ 4 := by
    simpa using QuaternionGroup.nat_card_two_pow 2
  have hcard32 : Nat.card (QuaternionGroup 8) = 2 ^ 5 := by
    simpa using QuaternionGroup.nat_card_two_pow 3
  have hle8 : Group.derivedLength (QuaternionGroup 2) ≤ 2 := by
    simpa using quaternionTwoPow_derivedLength_le_two_hall (k := 1) (by decide)
  have hle16 : Group.derivedLength (QuaternionGroup 4) ≤ 2 := by
    simpa using quaternionTwoPow_derivedLength_le_two_hall (k := 2) (by decide)
  have hle32 : Group.derivedLength (QuaternionGroup 8) ≤ 2 := by
    simpa using quaternionTwoPow_derivedLength_le_two_hall (k := 3) (by decide)
  exact ⟨⟨hcard4, quaternionGroup_one_derivedLength_eq_one⟩,
    ⟨hcard8, le_antisymm hle8 quaternionEight_derivedLength_eq_two.ge⟩,
    ⟨hcard16, le_antisymm hle16 quaternionSixteen_derivedLength_eq_two.ge⟩,
    ⟨hcard32, le_antisymm hle32 quaternionThirtyTwo_derivedLength_eq_two.ge⟩⟩

/-- Beyond Hall's exponent threshold `a = 5`, `Q_{64} = QuaternionGroup 16` of order `2^6` still
remains metabelian of derived length `2` and exponent `32`. -/
theorem quaternionTwoPow_sixtyFour_beyond_hall_exponent :
    Nat.card (QuaternionGroup 16) = 2 ^ 6 ∧
      Group.derivedLength (QuaternionGroup 16) = 2 ∧
      Monoid.exponent (QuaternionGroup 16) = 32 := by
  refine ⟨by simpa using QuaternionGroup.nat_card_two_pow 4,
    quaternionGroup_derivedLength_eq_two_of_ne_one (by decide),
    by simpa using quaternionTwoPow_exponent_exact (k := 4) (by decide)⟩

end DerivedLengthAndSharpness

/-! ### 3. Order-8 Non-Abelian Classification and Non-Central Involution Dichotomy -/

section OrderEightClassification

/-- Every non-abelian group of order `8` contains an element of order `4` (since exponent `2`
forces commutativity and an order-`8` element forces cyclicity). -/
theorem orderEight_nonabelian_has_orderFour_element {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    ∃ r : G, orderOf r = 4 := by
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
  by_contra hno4
  push Not at hno4
  have hdvd2 : ∀ g : G, orderOf g ∣ 2 := by
    intro g
    have hg_dvd : orderOf g ∣ 2 ^ 3 := by
      rw [show 2 ^ 3 = 8 by decide, ← hcard]
      exact orderOf_dvd_natCard g
    obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd
    interval_cases m
    · rw [hm_eq, pow_zero]
      exact one_dvd 2
    · rw [hm_eq, pow_one]
    · exact absurd (by simpa using hm_eq) (hno4 g)
    · have hcyc : IsCyclic G :=
        isCyclic_of_orderOf_eq_card g (by rw [hm_eq, hcard]; decide)
      exact absurd hcyc.isMulCommutative hnonab
  exact hnonab ⟨⟨fun a b ↦ (Commute.of_orderOf_dvd_two hdvd2 a b).eq⟩⟩

private lemma orderEight_sq_mem_center_of_orderOf_eq_four {G : Type*} [Group G]
    (hcard : Nat.card G = 8) {r : G} (hr : orderOf r = 4) :
    r ^ 2 ∈ Subgroup.center G := by
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let R : Subgroup G := Subgroup.zpowers r
  have hR_card : Nat.card R = 4 := by rw [Nat.card_zpowers, hr]
  have hR_index : R.index = 2 := by
    have hmul := R.card_mul_index
    rw [hR_card, hcard] at hmul
    omega
  have hR_norm : R.Normal := Subgroup.normal_of_index_eq_two hR_index
  have hr4 : r ^ (4 : ℤ) = 1 := by exact_mod_cast (hr ▸ pow_orderOf_eq_one r)
  have hr2_ne : r ^ 2 ≠ 1 := fun h2 ↦ by
    have hdvd : 4 ∣ 2 := hr ▸ orderOf_dvd_of_pow_eq_one h2
    omega
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hR_norm.conj_mem r (Subgroup.mem_zpowers r) g)
  have hsq : g * r ^ 2 * g⁻¹ = (r ^ k) ^ (2 : ℤ) := by
    calc
      g * r ^ 2 * g⁻¹ = (g * r * g⁻¹) ^ 2 := by simp only [sq]; group
      _ = (r ^ k) ^ 2 := by rw [hk]
      _ = (r ^ k) ^ (2 : ℤ) := (zpow_ofNat (r ^ k) 2).symm
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have htriv : (r ^ k) ^ (2 : ℤ) = 1 := by
      rw [hm, ← two_mul, ← zpow_mul,
        show 2 * m * 2 = 4 * m by ring, zpow_mul, hr4, one_zpow]
    rw [htriv] at hsq
    have hr2_one : r ^ 2 = 1 := by
      calc
        r ^ 2 = g⁻¹ * (g * r ^ 2 * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [hsq]
        _ = 1 := by group
    exact absurd hr2_one hr2_ne
  · have hkeep : (r ^ k) ^ (2 : ℤ) = r ^ 2 := by
      rw [hm, ← zpow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by ring, zpow_add,
        zpow_mul, hr4, one_zpow, one_mul, zpow_ofNat]
    rw [hkeep] at hsq
    exact mul_inv_eq_iff_eq_mul.mp hsq

private lemma orderEight_notMem_zpowers_of_noncentral_involution {G : Type*} [Group G]
    {r x : G} (hr : orderOf r = 4) (hr2Z : r ^ 2 ∈ Subgroup.center G)
    (hx_notZ : x ∉ Subgroup.center G) (hx_ord : orderOf x = 2) :
    x ∉ Subgroup.zpowers r := by
  intro hxR
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hxR
  have hx2 : x ^ (2 : ℤ) = 1 := by exact_mod_cast (hx_ord ▸ pow_orderOf_eq_one x)
  have hr2m : r ^ (m * 2) = 1 := by rw [zpow_mul, hm, hx2]
  have hr4_int : ((orderOf r : ℕ) : ℤ) = 4 := by exact_mod_cast hr
  have hdvd4 : (4 : ℤ) ∣ m * 2 := hr4_int ▸ orderOf_dvd_iff_zpow_eq_one.mpr hr2m
  have hdvd2 : (2 : ℤ) ∣ m := by omega
  obtain ⟨q, hq⟩ := hdvd2
  have hx_eq : x = (r ^ 2) ^ q := by
    rw [← hm, hq, zpow_mul, zpow_ofNat]
  exact hx_notZ (hx_eq ▸ Subgroup.zpow_mem (Subgroup.center G) hr2Z q)

private lemma subgroup_eq_top_of_zpowers_le_of_notMem {G : Type*} [Group G]
    (hcard : Nat.card G = 8) {r x : G} (hr : orderOf r = 4)
    (hx_notR : x ∉ Subgroup.zpowers r) {K : Subgroup G}
    (hRK : Subgroup.zpowers r ≤ K) (hxK : x ∈ K) : K = ⊤ := by
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hR_card : Nat.card (Subgroup.zpowers r) = 4 := by rw [Nat.card_zpowers, hr]
  have hR_ne_K : Subgroup.zpowers r ≠ K := fun heq ↦ hx_notR (heq ▸ hxK)
  have hK_gt : 4 < Nat.card K := by
    have hle : Nat.card (Subgroup.zpowers r) ≤ Nat.card K := Subgroup.card_le_of_le hRK
    have hne : Nat.card (Subgroup.zpowers r) ≠ Nat.card K := fun hcard_eq ↦
      hR_ne_K (Subgroup.eq_of_le_of_card_ge hRK hcard_eq.ge)
    omega
  have hK_dvd : Nat.card K ∣ 8 := hcard ▸ Subgroup.card_subgroup_dvd_card K
  have hK_card : Nat.card K = 8 := by
    have hK_le : Nat.card K ≤ 8 := Nat.le_of_dvd (by decide) hK_dvd
    have hdiv : 8 % Nat.card K = 0 := Nat.mod_eq_zero_of_dvd hK_dvd
    interval_cases hkc : Nat.card K <;> omega
  exact Subgroup.eq_top_of_card_eq K (hK_card.trans hcard.symm)

private lemma orderEight_conj_orderFour_eq_inv {G : Type*} [Group G]
    (hcard : Nat.card G = 8) {r x : G} (hr : orderOf r = 4)
    (hx_notZ : x ∉ Subgroup.center G) (hx_ord : orderOf x = 2) :
    x * r * x⁻¹ = r⁻¹ := by
  -- Step 1: Establish normality of `R = ⟨r⟩` (index `2`), `r ^ 2 ∈ Z(G)`, and `x ∉ R`.
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let R : Subgroup G := Subgroup.zpowers r
  have hR_card : Nat.card R = 4 := by rw [Nat.card_zpowers, hr]
  have hR_index : R.index = 2 := by
    have hmul := R.card_mul_index
    rw [hR_card, hcard] at hmul
    omega
  have hR_norm : R.Normal := Subgroup.normal_of_index_eq_two hR_index
  have hr2Z : r ^ 2 ∈ Subgroup.center G :=
    orderEight_sq_mem_center_of_orderOf_eq_four hcard hr
  have hx_notR : x ∉ R :=
    orderEight_notMem_zpowers_of_noncentral_involution hr hr2Z hx_notZ hx_ord
  have hr4_nat : r ^ 4 = 1 := by rw [← hr]; exact pow_orderOf_eq_one r
  have hr4 : r ^ (4 : ℤ) = 1 := by exact_mod_cast hr4_nat
  have hr2_ne : r ^ 2 ≠ 1 := fun h2 ↦ by
    have hdvd : 4 ∣ 2 := hr ▸ orderOf_dvd_of_pow_eq_one h2
    omega
  -- Step 2: Reduce `x * r * x⁻¹ = r ^ k` modulo `4` to `k % 4 ∈ {0, 1, 2, 3}`.
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hR_norm.conj_mem r (Subgroup.mem_zpowers r) x)
  have hmod : r ^ k = r ^ (k % 4) := by
    conv_lhs =>
      rw [← Int.mul_ediv_add_emod k 4, zpow_add, zpow_mul, hr4, one_zpow, one_mul]
  rw [hmod] at hk
  have hnn : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
  have hlt : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
  -- Step 3: Rule out `k % 4 ∈ {0, 1, 2}`, leaving `x * r * x⁻¹ = r ^ 3 = r⁻¹`.
  interval_cases hm : k % 4
  · rw [zpow_zero] at hk
    have hr1 : r = 1 := by
      calc
        r = x⁻¹ * (x * r * x⁻¹) * x := by group
        _ = x⁻¹ * 1 * x := by rw [← hk]
        _ = 1 := by group
    rw [hr1, orderOf_one] at hr
    omega
  · rw [zpow_one] at hk
    exfalso
    have hcomm : x * r = r * x := mul_inv_eq_iff_eq_mul.mp hk.symm
    let K : Subgroup G := Subgroup.closure ({r, x} : Set G)
    have hRK : R ≤ K := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hxK : x ∈ K := Subgroup.subset_closure (by simp)
    have hK_top : K = ⊤ :=
      subgroup_eq_top_of_zpowers_le_of_notMem hcard hr hx_notR hRK hxK
    have hK_cent : K ≤ Subgroup.centralizer {x} := by
      rw [Subgroup.closure_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm
      · exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
    have hxZ : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subgroup.mem_centralizer_singleton_iff.mp (hK_cent (hK_top ▸ Subgroup.mem_top g))
    exact hx_notZ hxZ
  · rw [zpow_two, ← sq] at hk
    have hsq : (x * r * x⁻¹) ^ 2 = x * r ^ 2 * x⁻¹ := by simp only [sq]; group
    have hconj1 : x * r ^ 2 * x⁻¹ = 1 := by
      rw [← hsq, ← hk, ← pow_mul, show 2 * 2 = 4 by decide, hr4_nat]
    have hr2_one : r ^ 2 = 1 := by
      calc
        r ^ 2 = x⁻¹ * (x * r ^ 2 * x⁻¹) * x := by group
        _ = x⁻¹ * 1 * x := by rw [hconj1]
        _ = 1 := by group
    exact absurd hr2_one hr2_ne
  · rw [← hk]
    refine eq_inv_of_mul_eq_one_left ?_
    calc
      r ^ (3 : ℤ) * r = r ^ (3 : ℤ) * r ^ (1 : ℤ) := by rw [zpow_one]
      _ = r ^ (3 + 1 : ℤ) := (zpow_add r 3 1).symm
      _ = 1 := by simpa using hr4

/-- Every non-abelian group of order `8` admitting a non-central involution is isomorphic to the
dihedral group `DihedralGroup 4` (`D_8`). -/
theorem orderEight_nonabelian_dihedral_of_noncentral_involution {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G)
    (hx : ∃ x : G, x ∉ Subgroup.center G ∧ orderOf x = 2) :
    Nonempty (DihedralGroup 4 ≃* G) := by
  -- Step 1: Obtain an order-`4` element `r` and verify `x ∉ ⟨r⟩` and `x * r * x⁻¹ = r⁻¹`.
  obtain ⟨x, hx_notZ, hx_ord⟩ := hx
  obtain ⟨r, hr_ord⟩ := orderEight_nonabelian_has_orderFour_element hcard hnonab
  have hr2Z : r ^ 2 ∈ Subgroup.center G :=
    orderEight_sq_mem_center_of_orderOf_eq_four hcard hr_ord
  have hx_notR : x ∉ Subgroup.zpowers r :=
    orderEight_notMem_zpowers_of_noncentral_involution hr_ord hr2Z hx_notZ hx_ord
  have hconj : x * r * x⁻¹ = r⁻¹ :=
    orderEight_conj_orderFour_eq_inv hcard hr_ord hx_notZ hx_ord
  -- Step 2: Construct non-identity involutions `s = x` and `t = x * r` with `orderOf (s * t) = 4`.
  let s : G := x
  let t : G := x * r
  have hs : s * s = 1 := by
    change x * x = 1
    rw [← sq, ← hx_ord, pow_orderOf_eq_one]
  have ht : t * t = 1 := by
    calc
      (x * r) * (x * r) = (x * r * x⁻¹) * (x * x) * r := by group
      _ = r⁻¹ * 1 * r := by rw [hconj, hs]
      _ = 1 := by group
  have hs1 : s ≠ 1 := fun h1 ↦ by
    have hx1 : x = 1 := h1
    rw [hx1, orderOf_one] at hx_ord
    omega
  have ht1 : t ≠ 1 := fun h1 ↦ hx_notR <| by
    have hx_eq : x = r⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [hx_eq]
    exact inv_mem (Subgroup.mem_zpowers r)
  have hst : s * t = r := by
    calc
      x * (x * r) = (x * x) * r := by rw [mul_assoc]
      _ = r := by rw [hs, one_mul]
  have hn : orderOf (s * t) = 4 := by rw [hst, hr_ord]
  -- Step 3: Show `⟨s, t⟩ = ⊤` and apply `TauCeti.nonempty_dihedralGroup_mulEquiv`.
  let K : Subgroup G := Subgroup.closure ({s, t} : Set G)
  have hsK : s ∈ K := Subgroup.subset_closure (by simp)
  have htK : t ∈ K := Subgroup.subset_closure (by simp)
  have hRK : Subgroup.zpowers r ≤ K := Subgroup.zpowers_le.mpr (hst ▸ Subgroup.mul_mem K hsK htK)
  have hgen : K = ⊤ := subgroup_eq_top_of_zpowers_le_of_notMem hcard hr_ord hx_notR hRK hsK
  exact TauCeti.nonempty_dihedralGroup_mulEquiv hs ht hs1 ht1 hn hgen

/-- **Classification of non-abelian groups of order 8**: every non-abelian group of order `8` is
isomorphic to either `DihedralGroup 4` (`D_8`) or `QuaternionGroup 2` (`Q_8`). -/
theorem orderEight_nonabelian_dihedralOrQuaternion {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    Nonempty (DihedralGroup 4 ≃* G) ∨ Nonempty (QuaternionGroup 2 ≃* G) := by
  rcases IsPGroup.exists_noncentral_orderOf_eq_two_or_quaternion_of_natCard_eq_eight hcard hnonab
    with hex | hq
  · exact Or.inl (orderEight_nonabelian_dihedral_of_noncentral_involution hcard hnonab hex)
  · exact Or.inr hq

/-- No group can be simultaneously isomorphic to `DihedralGroup 4` and `QuaternionGroup 2`. -/
theorem not_nonempty_dihedralFour_and_quaternionTwo (G : Type*) [Group G] :
    ¬ (Nonempty (DihedralGroup 4 ≃* G) ∧ Nonempty (QuaternionGroup 2 ≃* G)) := by
  rintro ⟨⟨eD⟩, ⟨eQ⟩⟩
  exact QuaternionGroup.not_nonempty_mulEquiv_dihedralGroup (n := 2) (by decide) ⟨eQ.trans eD.symm⟩

/-- **Exclusive dichotomy for non-abelian groups of order 8**: every non-abelian group `G` of
order `8` satisfies exclusively `DihedralGroup 4 ≃* G` or `QuaternionGroup 2 ≃* G`. -/
theorem orderEight_nonabelian_exclusive_dichotomy {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    (Nonempty (DihedralGroup 4 ≃* G) ∧ ¬ Nonempty (QuaternionGroup 2 ≃* G)) ∨
      (Nonempty (QuaternionGroup 2 ≃* G) ∧ ¬ Nonempty (DihedralGroup 4 ≃* G)) := by
  have hnot := not_nonempty_dihedralFour_and_quaternionTwo G
  rcases orderEight_nonabelian_dihedralOrQuaternion hcard hnonab with hD | hQ
  · exact Or.inl ⟨hD, fun hQ ↦ hnot ⟨hD, hQ⟩⟩
  · exact Or.inr ⟨hQ, fun hD ↦ hnot ⟨hD, hQ⟩⟩

/-- A non-abelian group `G` of order `8` possesses a non-central involution if and only if
`DihedralGroup 4 ≃* G`. -/
theorem orderEight_nonabelian_noncentral_involution_iff_dihedral {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    (∃ x : G, x ∉ Subgroup.center G ∧ orderOf x = 2) ↔ Nonempty (DihedralGroup 4 ≃* G) := by
  refine ⟨orderEight_nonabelian_dihedral_of_noncentral_involution hcard hnonab, fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨y, hy_notZ, hy_ord⟩ := DihedralGroup.exists_noncentral_orderOf_eq_two_four
  refine ⟨e y, ?_, ?_⟩
  · change e y ∉ Set.center G
    rwa [MulEquivClass.apply_mem_center_iff]
  · rw [MulEquiv.orderOf_eq, hy_ord]

/-- A non-abelian group `G` of order `8` has all its involutions central if and only if
`QuaternionGroup 2 ≃* G`. -/
theorem orderEight_nonabelian_all_involutions_central_iff_quaternion {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    (∀ x : G, orderOf x = 2 → x ∈ Subgroup.center G) ↔ Nonempty (QuaternionGroup 2 ≃* G) := by
  refine ⟨fun hall ↦ ?_, fun ⟨e⟩ x hx ↦ ?_⟩
  · rcases orderEight_nonabelian_exclusive_dichotomy hcard hnonab with ⟨hD, _⟩ | ⟨hQ, _⟩
    · obtain ⟨x, hx_notZ, hx_ord⟩ :=
        (orderEight_nonabelian_noncentral_involution_iff_dihedral hcard hnonab).mpr hD
      exact absurd (hall x hx_ord) hx_notZ
    · exact hQ
  · have hsymm : orderOf (e.symm x) = 2 := by rw [MulEquiv.orderOf_eq, hx]
    have hmem : e.symm x ∈ Subgroup.center (QuaternionGroup 2) :=
      QuaternionGroup.forall_orderOf_eq_two_mem_center_two (e.symm x) hsymm
    have hmap : e (e.symm x) ∈ Subgroup.center G :=
      (MulEquivClass.apply_mem_center_iff (f := e)).mpr hmem
    simpa using hmap

/-- Every non-abelian group of order `8` has exponent `4`. -/
theorem orderEight_nonabelian_exponent_eq_four {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    Monoid.exponent G = 4 := by
  rcases orderEight_nonabelian_dihedralOrQuaternion hcard hnonab with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [← Monoid.exponent_eq_of_mulEquiv e, TauCeti.exponent_dihedralGroup_four]
  · rw [← Monoid.exponent_eq_of_mulEquiv e, TauCeti.exponent_quaternionGroup_two]

/-- Every non-abelian group of order `8` is metabelian. -/
theorem orderEight_nonabelian_isMetabelian {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    Group.IsMetabelian G := by
  rcases orderEight_nonabelian_dihedralOrQuaternion hcard hnonab with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact (MulEquiv.isMetabelian_congr e).mp (DihedralGroup.isMetabelian 4)
  · exact (MulEquiv.isMetabelian_congr e).mp (quaternionGroup_isMetabelian 2)

/-- Every non-abelian group of order `8` has derived length `2`. -/
theorem orderEight_nonabelian_derivedLength_eq_two {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    Group.derivedLength G = 2 := by
  rcases orderEight_nonabelian_dihedralOrQuaternion hcard hnonab with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [← MulEquiv.derivedLength_eq e, DihedralGroup.derivedLength_four]
  · rw [← MulEquiv.derivedLength_eq e, quaternionEight_derivedLength_eq_two]

/-- Every non-abelian group of order `8` has center of cardinality `2`. -/
theorem orderEight_nonabelian_center_card_eq_two {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    Nat.card (Subgroup.center G) = 2 := by
  rcases orderEight_nonabelian_dihedralOrQuaternion hcard hnonab with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [← Subgroup.map_center_eq e,
      ← Nat.card_congr ((Subgroup.center (DihedralGroup 4)).equivMapOfInjective
        (MonoidHom.ofClass e) e.injective).toEquiv]
    have hZ : Subgroup.center (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r 2) :=
      DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide)
    have hord : orderOf (DihedralGroup.r (2 : ZMod 4)) = 2 := by
      rw [DihedralGroup.orderOf_r]
      decide
    rw [hZ, Nat.card_zpowers, hord]
  · rw [← Subgroup.map_center_eq e,
      ← Nat.card_congr ((Subgroup.center (QuaternionGroup 2)).equivMapOfInjective
        (MonoidHom.ofClass e) e.injective).toEquiv,
      QuaternionGroup.natCard_center (by decide)]

private theorem dihedralFour_orderEight_witness :
    Nat.card (DihedralGroup 4) = 8 ∧
      ¬ IsMulCommutative (DihedralGroup 4) ∧
      (∃ x : DihedralGroup 4, x ∉ Subgroup.center (DihedralGroup 4) ∧ orderOf x = 2) ∧
      Monoid.exponent (DihedralGroup 4) = 4 ∧
      Group.derivedLength (DihedralGroup 4) = 2 := by
  have hcard : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  exact ⟨hcard, IsPGroup.not_isMulCommutative_dihedralGroup_four,
    DihedralGroup.exists_noncentral_orderOf_eq_two_four,
    TauCeti.exponent_dihedralGroup_four,
    DihedralGroup.derivedLength_four⟩

-- Non-vacuity check for the dihedral branch at order 8 (`DihedralGroup 4`).
example :
    Nat.card (DihedralGroup 4) = 8 ∧
      ¬ IsMulCommutative (DihedralGroup 4) ∧
      (∃ x : DihedralGroup 4, x ∉ Subgroup.center (DihedralGroup 4) ∧ orderOf x = 2) ∧
      Monoid.exponent (DihedralGroup 4) = 4 ∧
      Group.derivedLength (DihedralGroup 4) = 2 :=
  dihedralFour_orderEight_witness

private theorem quaternionTwo_orderEight_witness :
    Nat.card (QuaternionGroup 2) = 8 ∧
      ¬ IsMulCommutative (QuaternionGroup 2) ∧
      (∀ x : QuaternionGroup 2, orderOf x = 2 → x ∈ Subgroup.center (QuaternionGroup 2)) ∧
      Monoid.exponent (QuaternionGroup 2) = 4 ∧
      Group.derivedLength (QuaternionGroup 2) = 2 := by
  have hcard : Nat.card (QuaternionGroup 2) = 8 := by rw [QuaternionGroup.nat_card]
  have hnonab : ¬ IsMulCommutative (QuaternionGroup 2) := by
    rw [QuaternionGroup.commutative_iff]
    decide
  exact ⟨hcard, hnonab,
    QuaternionGroup.forall_orderOf_eq_two_mem_center_two,
    TauCeti.exponent_quaternionGroup_two,
    quaternionEight_derivedLength_eq_two⟩

-- Non-vacuity check for the quaternion branch at order 8 (`QuaternionGroup 2`).
example :
    Nat.card (QuaternionGroup 2) = 8 ∧
      ¬ IsMulCommutative (QuaternionGroup 2) ∧
      (∀ x : QuaternionGroup 2, orderOf x = 2 → x ∈ Subgroup.center (QuaternionGroup 2)) ∧
      Monoid.exponent (QuaternionGroup 2) = 4 ∧
      Group.derivedLength (QuaternionGroup 2) = 2 :=
  quaternionTwo_orderEight_witness

/-- Realization of non-abelian odd prime-cube groups: for every odd prime `p`,
`ModularMaximalCyclicGroup p 0` is a non-abelian group of order `p ^ 3` possessing a non-central
element of order `p`. -/
theorem exists_nonabelian_order_prime_cube {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ (G : Type) (_ : Group G),
      Nat.card G = p ^ 3 ∧
        ¬ IsMulCommutative G ∧
        ∃ x : G, x ∉ Subgroup.center G ∧ orderOf x = p := by
  have hcard : Nat.card (ModularMaximalCyclicGroup p 0) = p ^ 3 :=
    ModularMaximalCyclicGroup.nat_card p 0
  have hnonab : ¬ IsMulCommutative (ModularMaximalCyclicGroup p 0) :=
    ModularMaximalCyclicGroup.not_isMulCommutative hp 0
  exact ⟨ModularMaximalCyclicGroup p 0, inferInstance, hcard, hnonab,
    IsPGroup.exists_noncentral_orderOf_eq_prime_of_natCard_eq_cube hp hodd hcard hnonab⟩

/-- **Odd prime cube vs. `p = 2` non-central prime-order element contrast**:
for every odd prime `p`, every non-abelian group of order `p ^ 3` has a non-central element of
order `p` (witnessed e.g. by `ModularMaximalCyclicGroup p 0`); whereas at `p = 2` (order `8`),
a non-abelian group has a non-central element of order `2` if and only if it is `DihedralGroup 4`,
and has all elements of order `2` central if and only if it is `QuaternionGroup 2`. -/
theorem orderPrimeCube_odd_vs_two_noncentral_contrast.{u} :
    (∀ {p : ℕ}, p.Prime → p ≠ 2 →
      ∀ {G : Type u} [Group G], Nat.card G = p ^ 3 → ¬ IsMulCommutative G →
        ∃ x : G, x ∉ Subgroup.center G ∧ orderOf x = p) ∧
    (∀ {G : Type u} [Group G], Nat.card G = 2 ^ 3 → ¬ IsMulCommutative G →
      ((∃ x : G, x ∉ Subgroup.center G ∧ orderOf x = 2) ↔
          Nonempty (DihedralGroup 4 ≃* G)) ∧
        ((∀ x : G, orderOf x = 2 → x ∈ Subgroup.center G) ↔
          Nonempty (QuaternionGroup 2 ≃* G))) ∧
    (Nat.card (DihedralGroup 4) = 2 ^ 3 ∧ ¬ IsMulCommutative (DihedralGroup 4) ∧
      (∃ x : DihedralGroup 4, x ∉ Subgroup.center (DihedralGroup 4) ∧ orderOf x = 2)) ∧
    (Nat.card (QuaternionGroup 2) = 2 ^ 3 ∧ ¬ IsMulCommutative (QuaternionGroup 2) ∧
      (∀ x : QuaternionGroup 2, orderOf x = 2 → x ∈ Subgroup.center (QuaternionGroup 2))) := by
  refine ⟨fun {_} hp hodd {_} _ hcard hnonab ↦
      IsPGroup.exists_noncentral_orderOf_eq_prime_of_natCard_eq_cube hp hodd hcard hnonab,
    fun {_} _ hcard hnonab ↦ ?_, ?_, ?_⟩
  · have h8 : Nat.card _ = 8 := hcard.trans (by decide)
    exact ⟨orderEight_nonabelian_noncentral_involution_iff_dihedral h8 hnonab,
      orderEight_nonabelian_all_involutions_central_iff_quaternion h8 hnonab⟩
  · obtain ⟨hc, hna, hx, -⟩ := dihedralFour_orderEight_witness
    exact ⟨hc.trans (by decide), hna, hx⟩
  · obtain ⟨hc, hna, hx, -⟩ := quaternionTwo_orderEight_witness
    exact ⟨hc.trans (by decide), hna, hx⟩

end OrderEightClassification

end PaperLib.GroupTheory.Exponent
