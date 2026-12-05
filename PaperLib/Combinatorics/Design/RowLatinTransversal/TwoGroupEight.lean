/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.RowLatinTransversal.Basic

import PaperLib.Combinatorics.Design.RowLatinTransversal.TwoGroupSplit
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import TauCeti.GroupTheory.ExponentPrime

/-!
# Order-`8` Non-Transitive Action Transversals for Finite `2`-Groups

This module establishes the base case `|Q| = 8`, `|X| = 8` for Drisko's `2`-group action transversal
induction: given any finite group `Q` of order `8` acting on a finite type `X` of cardinality `8`
with a `Q`-invariant half-split `X₀ : Finset X` (`|X₀| = 4`, `|Finset.univ \ X₀| = 4`), `Q` admits
an action transversal on `X`.

## Proof overview

Let `|Q| = 8` and `X = X₀ ⊔ X₁` (`X₁ = Finset.univ \ X₀`) with `|X₀| = |X₁| = 4`:
1. **`IsCyclic Q` or `QuaternionGroup 2`**: `Q` possesses a unique involution `z`, which lies in
   every nontrivial stabilizer and in an index-`2` subgroup `N ≤ Q` (`|N| = 4`). Since every
   `Q`-orbit on `X₀` and `X₁` has size `≤ 4`, `z` fixes `X` pointwise, so `N` admits action
   transversals on `X₀` and `X₁` by `hasActionTransversal_card_four_of_involution_fix`.
2. **Abelian non-cyclic `Q` (`C_2 × C_4` or `C_2^3`)**: every `4`-element `Q`-set `Y` has pointwise
   action kernel `K` of even order, hence is fixed pointwise by an involution `z_Y ∈ Q`.
   - In `C_2 × C_4`, `N = {(u, v) | 2 * v = 0}` has index `2` and contains every involution.
   - In exponent-`2` groups (`∀ g : Q, g ^ 2 = 1`), any two involutions `z₀, z₁` generate a subgroup
     of cardinality `≤ 4 < 8`, hence lie inside a common index-`2` subgroup `N` via
     `TauCeti.exists_le_index_eq_two_notMem_of_exponent_dvd_two`.
3. **`DihedralGroup 4`**: `M₀ = {r 0, r 2, sr 0, sr 2}` and `M₁ = {r 0, r 2, sr 1, sr 3}` have
   index `2`, are non-cyclic, and contain the central involution `r 2`. If either `M₀` or `M₁`
   admits action transversals on both halves, index-`2` pasting closes; otherwise one half has a
   `4`-orbit generator fixed by `sr 0` and the other half has a `4`-orbit generator fixed by `sr 1`,
   and an explicit `8`-element transversal closes directly.

## Main declarations

- `PaperLib.MulAction.hasActionTransversal_card_eight_of_half_split`: action transversal for any
  group `Q` of order `8` on a finite `Q`-set `X` of cardinality `8` admitting a `Q`-invariant
  `4 + 4` split.
-/

public section

open MulAction (IsPretransitive exists_smul_eq)

namespace PaperLib.MulAction

section OrderEightSplit

private lemma exists_stabilizer_involution {Q Y : Type*} [Group Q] [Fintype Q]
    [MulAction Q Y] [Fintype Y] (hQ : Fintype.card Q = 8) (hY : Fintype.card Y ≤ 4) (y : Y) :
    ∃ z : Q, z ≠ 1 ∧ z ^ 2 = 1 ∧ z • y = y := by
  classical
  have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q y
  have horb_le : Fintype.card (MulAction.orbit Q y) ≤ 4 :=
    le_trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hY
  rw [hQ] at hm
  have heven : 2 ∣ Fintype.card (MulAction.stabilizer Q y) := by
    have hdvd : Fintype.card (MulAction.orbit Q y) ∣ 2 ^ 3 :=
      ⟨Fintype.card (MulAction.stabilizer Q y), hm.symm⟩
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rw [hb] at hm horb_le
    have hb_le : b ≤ 2 := by
      by_contra hgt
      have hge : 2 ^ 3 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · exact ⟨4, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨1, by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 2 heven
  refine ⟨u.1, fun h1 ↦ ?_, ?_, u.2⟩
  · have hu1 : u = 1 := Subtype.ext h1
    rw [hu1, orderOf_one] at hu_ord
    omega
  · exact congr_arg Subtype.val (hu_ord ▸ pow_orderOf_eq_one u)

private lemma exists_pointwise_involution_of_isMulCommutative {Q Y : Type*} [Group Q]
    [IsMulCommutative Q] [Fintype Q] [MulAction Q Y] [Fintype Y]
    (hQ : Fintype.card Q = 8) (hY : Fintype.card Y = 4) :
    ∃ z : Q, z ≠ 1 ∧ z ^ 2 = 1 ∧ ∀ y : Y, z • y = y := by
  classical
  let K : Subgroup Q := (MulAction.toPermHom Q Y).ker
  have heven : 2 ∣ Fintype.card K := by
    by_cases htr : IsPretransitive Q Y
    · have hne : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨y₀⟩ := hne
      have hK_eq : K = MulAction.stabilizer Q y₀ := by
        ext q
        simp only [K, MonoidHom.mem_ker, Equiv.ext_iff, MulAction.toPermHom_apply,
          MulAction.toPerm_apply, Equiv.Perm.one_apply, MulAction.mem_stabilizer_iff]
        refine ⟨fun h ↦ h y₀, fun h y ↦ ?_⟩
        obtain ⟨g, rfl⟩ := exists_smul_eq Q y₀ y
        rw [← mul_smul, mul_comm', mul_smul, h]
      rw [← Nat.card_eq_fintype_card, hK_eq, Nat.card_eq_fintype_card]
      have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q y₀
      have horb : Fintype.card (MulAction.orbit Q y₀) = 4 := by
        have hsurj : Function.Surjective (fun u : MulAction.orbit Q y₀ ↦ u.1) := fun y ↦
          ⟨⟨y, exists_smul_eq Q y₀ y⟩, rfl⟩
        exact le_antisymm (hY ▸ Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
          (hY ▸ Fintype.card_le_of_surjective _ hsurj)
      rw [horb, hQ] at hm
      exact ⟨1, by omega⟩
    · have hP : IsPGroup 2 Q :=
        IsPGroup.of_card (p := 2) (n := 3) (by rw [Nat.card_eq_fintype_card, hQ]; rfl)
      obtain ⟨Y₀, hY₀_card, hY₁_card, hY₀_inv⟩ :=
        exists_invariant_half_finset (k := 1) hP (by rw [hY]; rfl) htr
      have hne0 : Y₀.Nonempty := Finset.card_pos.mp (by omega)
      have hne1 : (Finset.univ \ Y₀ : Finset Y).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y₀, hy₀⟩ := hne0
      obtain ⟨y₁, hy₁⟩ := hne1
      have hstab_sub : ∀ (S : Finset Y), S.card = 2 → (∀ (q : Q), ∀ x ∈ S, q • x ∈ S) →
          ∀ a ∈ S, MulAction.stabilizer Q a ≤ (⨅ b : S, MulAction.stabilizer Q b.1) ∧
            4 ∣ Fintype.card (MulAction.stabilizer Q a) := by
        intro S hSc hSinv a ha
        have horb_sub : ∀ x ∈ MulAction.orbit Q a, x ∈ S := by
          rintro x ⟨q, rfl⟩
          exact hSinv q a ha
        have horb_le : Fintype.card (MulAction.orbit Q a) ≤ 2 := by
          rw [← hSc, ← Fintype.card_coe]
          exact Fintype.card_le_of_injective (fun u : MulAction.orbit Q a ↦
            (⟨u.1, horb_sub u.1 u.2⟩ : S))
            (fun u v h ↦ Subtype.ext (congr_arg (Subtype.val : S → Y) h))
        have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q a
        rw [hQ] at hm
        have hdvd : Fintype.card (MulAction.orbit Q a) ∣ 2 ^ 3 :=
          ⟨Fintype.card (MulAction.stabilizer Q a), hm.symm⟩
        obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
        rw [hb] at hm horb_le
        have hb_le : b ≤ 1 := by
          by_contra hgt
          have hge : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h4dvd : 4 ∣ Fintype.card (MulAction.stabilizer Q a) := by
          rcases Nat.eq_zero_or_pos b with rfl | hbpos
          · exact ⟨2, by omega⟩
          · have hb1 : b = 1 := by omega
            subst hb1
            exact ⟨1, by omega⟩
        refine ⟨le_iInf fun ⟨x, hx⟩ ↦ ?_, h4dvd⟩
        intro q hqa
        change q • x = x
        by_cases hxa : x = a
        · subst hxa; exact hqa
        · by_contra hqx_ne
          have hqx_in : q • x ∈ S := hSinv q x hx
          have hpair : ({a, x} : Finset Y) = S := by
            refine Finset.eq_of_subset_of_card_le ?_ (by rw [hSc, Finset.card_pair (Ne.symm hxa)])
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hwx
            · exact ha
            · exact (Finset.mem_singleton.mp hwx) ▸ hx
          rw [← hpair] at hqx_in
          rcases Finset.mem_insert.mp hqx_in with hqxa | hqxx
          · have hqa' : q • a = q • x := hqa.trans hqxa.symm
            exact hxa (MulAction.injective q hqa').symm
          · exact hqx_ne (Finset.mem_singleton.mp hqxx)
      obtain ⟨hsub0, h4_0⟩ := hstab_sub Y₀ (by simpa using hY₀_card) hY₀_inv y₀ hy₀
      obtain ⟨hsub1, h4_1⟩ := hstab_sub (Finset.univ \ Y₀) (by simpa using hY₁_card)
        (sdiff_univ_invariant hY₀_inv) y₁ hy₁
      let S₀ := MulAction.stabilizer Q y₀
      let S₁ := MulAction.stabilizer Q y₁
      have hle_K : S₀ ⊓ S₁ ≤ K := by
        intro q ⟨hq0, hq1⟩
        rw [MonoidHom.mem_ker]
        ext y
        simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply]
        by_cases hy : y ∈ Y₀
        · exact (le_iInf_iff.mp hsub0 ⟨y, hy⟩) hq0
        · have hy' : y ∈ (Finset.univ \ Y₀ : Finset Y) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
          exact (le_iInf_iff.mp hsub1 ⟨y, hy'⟩) hq1
      have : S₁.Normal := ⟨fun x hx g ↦ by
        change (g * x * g⁻¹) • y₁ = y₁
        have hcomm : g * x * g⁻¹ = x := by rw [mul_comm' g x, mul_assoc, mul_inv_cancel, mul_one]
        rw [hcomm]; exact hx⟩
      have hQ1_le : Fintype.card (Q ⧸ S₁) ≤ 2 := by
        have hm1 := Subgroup.card_eq_card_quotient_mul_card_subgroup S₁
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ] at hm1
        have hge : 4 ≤ Fintype.card S₁ := Nat.le_of_dvd Fintype.card_pos h4_1
        nlinarith
      let φ : S₀ →* Q ⧸ S₁ := (QuotientGroup.mk' S₁).comp S₀.subtype
      have hker_le : ∀ u : φ.ker, u.1.1 ∈ S₀ ⊓ S₁ := fun u ↦
        ⟨u.1.2, (QuotientGroup.eq_one_iff u.1.1).mp u.2⟩
      have hm_φ := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm_φ
      have hquot_le : Fintype.card (S₀ ⧸ φ.ker) ≤ 2 := by
        have hle_range : Fintype.card (S₀ ⧸ φ.ker) ≤ Fintype.card (Q ⧸ S₁) := by
          rw [Fintype.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
          exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        exact le_trans hle_range hQ1_le
      have hS0_ge : 4 ≤ Fintype.card S₀ := Nat.le_of_dvd Fintype.card_pos h4_0
      have hker_ge : 2 ≤ Fintype.card φ.ker := by nlinarith
      have hinf_ge : 2 ≤ Fintype.card ↥(S₀ ⊓ S₁) :=
        le_trans hker_ge (Fintype.card_le_of_injective
          (fun u : φ.ker ↦ (⟨u.1.1, hker_le u⟩ : ↥(S₀ ⊓ S₁)))
          (fun u v h ↦ Subtype.ext (Subtype.ext (congr_arg (Subtype.val : ↥(S₀ ⊓ S₁) → Q) h))))
      have hK_ge : 2 ≤ Fintype.card K :=
        le_trans hinf_ge (Fintype.card_le_of_injective
          (fun u : ↥(S₀ ⊓ S₁) ↦ (⟨u.1, hle_K u.2⟩ : K))
          (fun u v h ↦ Subtype.ext (congr_arg (Subtype.val : K → Q) h)))
      have hdvd8 : Fintype.card K ∣ 2 ^ 3 := by
        have hm := K.card_mul_index
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ] at hm
        exact ⟨K.index, hm.symm⟩
      obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd8
      have hc_pos : 1 ≤ c := by
        by_contra hc0
        have hc0' : c = 0 := by omega
        rw [hc, hc0', pow_zero] at hK_ge
        omega
      rw [hc, ← Nat.sub_add_cancel hc_pos, pow_succ']
      exact dvd_mul_right 2 _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 2 heven
  refine ⟨u.1, fun h1 ↦ ?_, ?_, fun y ↦ ?_⟩
  · have hu1 : u = 1 := Subtype.ext h1
    rw [hu1, orderOf_one] at hu_ord
    omega
  · exact congr_arg Subtype.val (hu_ord ▸ pow_orderOf_eq_one u)
  · have hm : u.1 ∈ K := u.2
    rw [MonoidHom.mem_ker, Equiv.ext_iff] at hm
    exact hm y

@[instance_reducible]
private def restrictGroupFinset {Q X : Type*} [Group Q] [MulAction Q X]
    (S : Finset X) (hinv : ∀ (q : Q), ∀ x ∈ S, q • x ∈ S) : MulAction Q S where
  smul q u := ⟨q • u.1, hinv q u.1 u.2⟩
  one_smul u := Subtype.ext (one_smul Q u.1)
  mul_smul q₁ q₂ u := Subtype.ext (mul_smul q₁ q₂ u.1)

private lemma hasActionTransversal_eight_split_of_involutions {Q X : Type*} [Group Q] [Fintype Q]
    [MulAction Q X] [Fintype X] [DecidableEq X] (hQ : Fintype.card Q = 8)
    (N : Subgroup Q) (hN_idx : N.index = 2)
    (X₀ : Finset X) (hX₀ : X₀.card = 4) (hX₁ : (Finset.univ \ X₀ : Finset X).card = 4)
    (hinv : ∀ (q : Q), ∀ x ∈ X₀, q • x ∈ X₀)
    {z₀ z₁ : Q} (hz₀N : z₀ ∈ N) (hz₀1 : z₀ ≠ 1) (hz₀2 : z₀ ^ 2 = 1)
    (hz₀_fix : ∀ y : X₀, z₀ • y.1 = y.1)
    (hz₁N : z₁ ∈ N) (hz₁1 : z₁ ≠ 1) (hz₁2 : z₁ ^ 2 = 1)
    (hz₁_fix : ∀ y : (Finset.univ \ X₀ : Finset X), z₁ • y.1 = y.1) :
    MulAction.HasActionTransversal Q X := by
  classical
  have hN_card : Fintype.card N = 4 := by
    have hm := N.card_mul_index
    rw [hN_idx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ] at hm
    omega
  have h0 : @MulAction.HasActionTransversal N X₀ _ (restrictSubgroupFinset N X₀ hinv) :=
    @hasActionTransversal_card_four_of_involution_fix N X₀ _ _ (restrictSubgroupFinset N X₀ hinv) _
      hN_card (by rw [Fintype.card_coe, hX₀]) ⟨z₀, hz₀N⟩
      (fun h ↦ hz₀1 (congr_arg Subtype.val h)) (Subtype.ext hz₀2)
      (fun y ↦ Subtype.ext (hz₀_fix y))
  have h1 : @MulAction.HasActionTransversal N (Finset.univ \ X₀ : Finset X) _
      (restrictSubgroupFinset N (Finset.univ \ X₀) (sdiff_univ_invariant hinv)) :=
    @hasActionTransversal_card_four_of_involution_fix N (Finset.univ \ X₀ : Finset X) _ _
      (restrictSubgroupFinset N (Finset.univ \ X₀) (sdiff_univ_invariant hinv)) _
      hN_card (by rw [Fintype.card_coe, hX₁]) ⟨z₁, hz₁N⟩
      (fun h ↦ hz₁1 (congr_arg Subtype.val h)) (Subtype.ext hz₁2)
      (fun y ↦ Subtype.ext (hz₁_fix y))
  exact hasActionTransversal_of_index_two_split N hN_idx X₀ hinv h0 h1

/-- Case 1: Unique-involution groups of order `8` (`IsCyclic Q` or `QuaternionGroup 2`), or more
generally any group `Q` of order `8` possessing an index-`2` subgroup `N` and an involution `z ∈ N`
that equals every involution of `Q`. -/
private lemma hasActionTransversal_eight_of_unique_involution {Q X : Type*} [Group Q] [Fintype Q]
    [MulAction Q X] [Fintype X] [DecidableEq X] (hQ : Fintype.card Q = 8)
    (N : Subgroup Q) (hN_idx : N.index = 2) {z : Q} (hzN : z ∈ N) (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ w : Q, w ≠ 1 → w ^ 2 = 1 → w = z)
    (X₀ : Finset X) (hX₀ : X₀.card = 4) (hX₁ : (Finset.univ \ X₀ : Finset X).card = 4)
    (hinv : ∀ (q : Q), ∀ x ∈ X₀, q • x ∈ X₀) :
    MulAction.HasActionTransversal Q X := by
  classical
  have hfix : ∀ (S : Finset X) (hS : S.card = 4) (hSinv : ∀ (q : Q), ∀ x ∈ S, q • x ∈ S)
      (y : S), z • y.1 = y.1 := fun S hS hSinv y ↦ by
    obtain ⟨w, hw1, hw2, hwy⟩ :=
      @exists_stabilizer_involution Q S _ _ (restrictGroupFinset S hSinv) _ hQ
        (by rw [Fintype.card_coe, hS]) y
    rw [← huniq w hw1 hw2]
    exact congr_arg Subtype.val hwy
  exact hasActionTransversal_eight_split_of_involutions hQ N hN_idx X₀ hX₀ hX₁ hinv
    hzN hz1 hz2 (hfix X₀ hX₀ hinv)
    hzN hz1 hz2 (hfix (Finset.univ \ X₀) hX₁ (sdiff_univ_invariant hinv))

/-- Case 2a: `Q = Multiplicative (ZMod 2) × Multiplicative (ZMod 4)` of order `8`. -/
private lemma hasActionTransversal_eight_prod_two_four {X : Type*}
    [MulAction (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) X] [Fintype X] [DecidableEq X]
    (X₀ : Finset X) (hX₀ : X₀.card = 4) (hX₁ : (Finset.univ \ X₀ : Finset X).card = 4)
    (hinv : ∀ (q : Multiplicative (ZMod 2) × Multiplicative (ZMod 4)), ∀ x ∈ X₀, q • x ∈ X₀) :
    MulAction.HasActionTransversal (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) X := by
  let Q := Multiplicative (ZMod 2) × Multiplicative (ZMod 4)
  have hQ : Fintype.card Q = 8 := by decide
  have hdvd : 2 ∣ 4 := ⟨2, rfl⟩
  let π : Q →* Multiplicative (ZMod 2) :=
    ((ZMod.castHom hdvd (ZMod 2)).toAddMonoidHom.toMultiplicative).comp
      (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4)))
  have hπ_surj : Function.Surjective π := fun z ↦
    ⟨(1, Multiplicative.ofAdd ((Multiplicative.toAdd z).val : ZMod 4)),
      Multiplicative.toAdd.injective (by
        change ZMod.castHom hdvd (ZMod 2) ((Multiplicative.toAdd z).val : ZMod 4) =
          Multiplicative.toAdd z
        rw [map_natCast, ZMod.natCast_zmod_val])⟩
  let N : Subgroup Q := π.ker
  have hsq_mem_N : ∀ z : Q, z ^ 2 = 1 → z ∈ N := by
    rintro ⟨a, b⟩ hsq
    have hb : b * b = 1 := congr_arg Prod.snd (sq (a, b) ▸ hsq)
    rw [MonoidHom.mem_ker]
    revert hb
    decide +revert
  classical
  have hN_idx : N.index = 2 := by
    have hq := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
    rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  obtain ⟨z₀, hz₀1, hz₀2, hz₀_fix⟩ :=
    @exists_pointwise_involution_of_isMulCommutative Q X₀ _ inferInstance _
      (restrictGroupFinset X₀ hinv) _ hQ (by rw [Fintype.card_coe, hX₀])
  obtain ⟨z₁, hz₁1, hz₁2, hz₁_fix⟩ :=
    @exists_pointwise_involution_of_isMulCommutative Q (Finset.univ \ X₀ : Finset X) _
      inferInstance _ (restrictGroupFinset (Finset.univ \ X₀) (sdiff_univ_invariant hinv)) _
      hQ (by rw [Fintype.card_coe, hX₁])
  exact hasActionTransversal_eight_split_of_involutions hQ N hN_idx X₀ hX₀ hX₁ hinv
    (hsq_mem_N z₀ hz₀2) hz₀1 hz₀2 (fun y ↦ congr_arg Subtype.val (hz₀_fix y))
    (hsq_mem_N z₁ hz₁2) hz₁1 hz₁2 (fun y ↦ congr_arg Subtype.val (hz₁_fix y))

/-- Case 2b: Exponent-`2` group `Q` of order `8` (`∀ g : Q, g ^ 2 = 1`). -/
private lemma hasActionTransversal_eight_of_exponent_two {Q X : Type*} [Group Q] [Fintype Q]
    [MulAction Q X] [Fintype X] [DecidableEq X] (hQ : Fintype.card Q = 8)
    (hpow : ∀ g : Q, g ^ 2 = 1)
    (X₀ : Finset X) (hX₀ : X₀.card = 4) (hX₁ : (Finset.univ \ X₀ : Finset X).card = 4)
    (hinv : ∀ (q : Q), ∀ x ∈ X₀, q • x ∈ X₀) :
    MulAction.HasActionTransversal Q X := by
  classical
  have : IsMulCommutative Q :=
    IsMulCommutative.of_comm <| Commute.of_orderOf_dvd_two fun g ↦
      orderOf_dvd_of_pow_eq_one (hpow g)
  have hexp : Monoid.exponent Q ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hpow
  obtain ⟨z₀, hz₀1, hz₀2, hz₀_fix⟩ :=
    @exists_pointwise_involution_of_isMulCommutative Q X₀ _ inferInstance _
      (restrictGroupFinset X₀ hinv) _ hQ (by rw [Fintype.card_coe, hX₀])
  obtain ⟨z₁, hz₁1, hz₁2, hz₁_fix⟩ :=
    @exists_pointwise_involution_of_isMulCommutative Q (Finset.univ \ X₀ : Finset X) _
      inferInstance _ (restrictGroupFinset (Finset.univ \ X₀) (sdiff_univ_invariant hinv)) _
      hQ (by rw [Fintype.card_coe, hX₁])
  let L : Subgroup Q := Subgroup.closure ({z₀, z₁} : Set Q)
  have hL_lt : Fintype.card L < 8 := by
    obtain ⟨B, hB_sub, _, hL_card⟩ :=
      TauCeti.exists_finset_subset_closure_eq_natCard_eq_pow Nat.prime_two hexp ({z₀, z₁} : Set Q)
    have hB_le : B.card ≤ 2 := by
      have hsub : B ⊆ ({z₀, z₁} : Finset Q) := fun x hx ↦ by
        have hx' := hB_sub hx
        simpa using hx'
      exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le z₀ {z₁})
    rw [← Nat.card_eq_fintype_card, hL_card]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hB_le) (by decide)
  have hL_ne_top : L ≠ ⊤ := by
    intro htop
    rw [htop, ← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card, hQ] at hL_lt
    omega
  obtain ⟨σ, hσL⟩ : ∃ σ : Q, σ ∉ L := by
    by_contra hall
    push Not at hall
    exact hL_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨N, hLN, hN_idx, -⟩ :=
    TauCeti.exists_le_index_eq_two_notMem_of_exponent_dvd_two hexp hσL
  exact hasActionTransversal_eight_split_of_involutions hQ N hN_idx X₀ hX₀ hX₁ hinv
    (hLN (Subgroup.subset_closure (by simp))) hz₀1 hz₀2 (fun y ↦ congr_arg Subtype.val (hz₀_fix y))
    (hLN (Subgroup.subset_closure (by simp))) hz₁1 hz₁2 (fun y ↦ congr_arg Subtype.val (hz₁_fix y))

/-- Explicit `8`-element transversal on `Fin 4 ⊕ Fin 4` when `DihedralGroup 4` acts on the left
summand as `t ↦ r t • y₀` (`sr 0 • y₀ = y₀`, so `sr i • inl t = inl (-t - i)`) and on the right
summand as `t ↦ r t • y₁` (`sr 1 • y₁ = y₁`, so `sr i • inr t = inr (-t + 1 - i)`). -/
private def d4CrossAct : DihedralGroup 4 → Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4
  | .r i, Sum.inl t => Sum.inl ⟨(t.val + i.val) % 4, Nat.mod_lt _ (by decide)⟩
  | .sr i, Sum.inl t => Sum.inl ⟨(8 - t.val - i.val) % 4, Nat.mod_lt _ (by decide)⟩
  | .r i, Sum.inr t => Sum.inr ⟨(t.val + i.val) % 4, Nat.mod_lt _ (by decide)⟩
  | .sr i, Sum.inr t => Sum.inr ⟨(9 - t.val - i.val) % 4, Nat.mod_lt _ (by decide)⟩

private def d4CrossTransversalFun : Fin 4 ⊕ Fin 4 → DihedralGroup 4
  | Sum.inl 0 => .r 0
  | Sum.inl 1 => .r 1
  | Sum.inl 2 => .sr 3
  | Sum.inl 3 => .sr 0
  | Sum.inr 0 => .sr 2
  | Sum.inr 1 => .r 3
  | Sum.inr 2 => .sr 1
  | Sum.inr 3 => .r 2

private lemma d4CrossTransversal_spec :
    Function.Injective d4CrossTransversalFun ∧
      Function.Bijective (fun u : Fin 4 ⊕ Fin 4 ↦ d4CrossAct (d4CrossTransversalFun u) u) := by
  decide

private lemma d4_cross_smul_inl {X : Type*} [MulAction (DihedralGroup 4) X] {y₀ : X}
    (hsr0 : DihedralGroup.sr (0 : ZMod 4) • y₀ = y₀) (g : DihedralGroup 4) (t : Fin 4) :
    g • (DihedralGroup.r (t.val : ZMod 4) • y₀) =
      DihedralGroup.r ((match d4CrossAct g (Sum.inl t) with
        | Sum.inl s => s.val | Sum.inr s => s.val : ℕ) : ZMod 4) • y₀ := by
  have hrel : ∃ b : Bool,
      g * DihedralGroup.r (t.val : ZMod 4) * (if b then DihedralGroup.sr 0 else 1) =
        DihedralGroup.r ((match d4CrossAct g (Sum.inl t) with
          | Sum.inl s => s.val | Sum.inr s => s.val : ℕ) : ZMod 4) := by
    revert g t; decide
  obtain ⟨b, hb⟩ := hrel
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hb
    rw [← mul_smul, hb]
  · simp only [↓reduceIte] at hb
    rw [← hb, mul_assoc, mul_smul, mul_smul, hsr0]

private lemma d4_cross_smul_inr {X : Type*} [MulAction (DihedralGroup 4) X] {y₁ : X}
    (hsr1 : DihedralGroup.sr (1 : ZMod 4) • y₁ = y₁) (g : DihedralGroup 4) (t : Fin 4) :
    g • (DihedralGroup.r (t.val : ZMod 4) • y₁) =
      DihedralGroup.r ((match d4CrossAct g (Sum.inr t) with
        | Sum.inl s => s.val | Sum.inr s => s.val : ℕ) : ZMod 4) • y₁ := by
  have hrel : ∃ b : Bool,
      g * DihedralGroup.r (t.val : ZMod 4) * (if b then DihedralGroup.sr 1 else 1) =
        DihedralGroup.r ((match d4CrossAct g (Sum.inr t) with
          | Sum.inl s => s.val | Sum.inr s => s.val : ℕ) : ZMod 4) := by
    revert g t; decide
  obtain ⟨b, hb⟩ := hrel
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hb
    rw [← mul_smul, hb]
  · simp only [↓reduceIte] at hb
    rw [← hb, mul_assoc, mul_smul, mul_smul, hsr1]

private lemma d4_subgroup_card_ge_four_mem_r_two (S : Subgroup (DihedralGroup 4)) [Fintype S]
    (hSc : 4 ≤ Fintype.card S) : DihedralGroup.r 2 ∈ S := by
  by_contra hr2S
  have hle2 : Fintype.card S ≤ 2 := by
    have hno_rot : ∀ g : DihedralGroup 4, g ∈ S →
        g = .r 0 ∨ g = .sr 0 ∨ g = .sr 1 ∨ g = .sr 2 ∨ g = .sr 3 := by
      intro g hg
      have hg2 : g ^ 2 ∈ S := S.pow_mem hg 2
      have hne_self : g ≠ .r 2 := fun heq ↦ hr2S (heq ▸ hg)
      have hne_sq : g ^ 2 ≠ .r 2 := fun heq ↦ hr2S (heq ▸ hg2)
      revert hne_self hne_sq; generalize g = x; decide +revert
    have hle_pair : ∀ g₁ g₂ : S, g₁ ≠ 1 → g₂ ≠ 1 → g₁ = g₂ := by
      intro g₁ g₂ h1 h2
      apply Subtype.ext
      have hm12 : g₁.1 * g₂.1 ∈ S := S.mul_mem g₁.2 g₂.2
      have hm12_sq : (g₁.1 * g₂.1) ^ 2 ∈ S := S.pow_mem hm12 2
      have hne_r2 : g₁.1 * g₂.1 ≠ .r 2 := fun heq ↦ hr2S (heq ▸ hm12)
      have hne_sq : (g₁.1 * g₂.1) ^ 2 ≠ .r 2 := fun heq ↦ hr2S (heq ▸ hm12_sq)
      have hg1_ne1 : g₁.1 ≠ 1 := fun heq ↦ h1 (Subtype.ext heq)
      have hg2_ne1 : g₂.1 ≠ 1 := fun heq ↦ h2 (Subtype.ext heq)
      have hc1 := hno_rot g₁.1 g₁.2
      have hc2 := hno_rot g₂.1 g₂.2
      revert hc1 hc2 hg1_ne1 hg2_ne1 hne_r2 hne_sq
      generalize g₁.1 = u, g₂.1 = v
      decide +revert
    by_cases hex : ∃ g : S, g ≠ 1
    · obtain ⟨g₀, hg₀⟩ := hex
      have hsub_pair : (Finset.univ : Finset S) ⊆ {1, g₀} := fun g _ ↦ by
        by_cases hg1 : g = 1
        · subst hg1; exact Finset.mem_insert_self 1 {g₀}
        · rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (hle_pair g g₀ hg1 hg₀)
      exact le_trans (Finset.card_le_card hsub_pair) (Finset.card_insert_le 1 {g₀})
    · push Not at hex
      have hsub_one : (Finset.univ : Finset S) ⊆ {1} := fun g _ ↦
        Finset.mem_singleton.mpr (hex g)
      exact le_trans (Finset.card_le_card hsub_one) (by rw [Finset.card_singleton]; omega)
  omega

/-- If an order-`4` non-cyclic subgroup `M ≤ DihedralGroup 4` containing `r 2` fails to admit an
action transversal on a `4`-element `DihedralGroup 4`-set `Y`, then `Y` has a point `y₀` fixed by a
reflection `s ∈ M \ {r 0, r 2}` such that `t ↦ r t • y₀` is a bijection `Fin 4 → Y`. -/
private lemma d4_half_fail_orbit_equiv {Y : Type*} [MulAction (DihedralGroup 4) Y] [Fintype Y]
    (hY : Fintype.card Y = 4) (M : Subgroup (DihedralGroup 4)) [Fintype M]
    (hM_card : Fintype.card M = 4) (hM_nc : ¬ IsCyclic M) (hr2_M : DihedralGroup.r 2 ∈ M)
    (hfail : ¬ MulAction.HasActionTransversal M Y) :
    ∃ y_init : Y, ∃ s : DihedralGroup 4,
      s ∈ M ∧ s ^ 2 = 1 ∧ s ≠ 1 ∧ s ≠ DihedralGroup.r 2 ∧ s • y_init = y_init ∧
      Function.Bijective (fun t : Fin 4 ↦ DihedralGroup.r (t.val : ZMod 4) • y_init) := by
  classical
  have hr2_ne1 : (⟨DihedralGroup.r 2, hr2_M⟩ : M) ≠ 1 := fun h ↦ by
    have h1 : (DihedralGroup.r 2 : DihedralGroup 4) = 1 := congr_arg Subtype.val h
    exact absurd h1 (by decide)
  have hr2_sq : (⟨DihedralGroup.r 2, hr2_M⟩ : M) ^ 2 = 1 :=
    Subtype.ext (show (DihedralGroup.r 2 : DihedralGroup 4) ^ 2 = 1 by decide)
  have hnot_r2_fix : ¬ ∀ y : Y, DihedralGroup.r 2 • y = y := fun hfix ↦
    hfail (hasActionTransversal_card_four_of_involution_fix hM_card hY hr2_ne1 hr2_sq
      (fun y ↦ (Subgroup.smul_def _ y).trans (hfix y)))
  push Not at hnot_r2_fix
  obtain ⟨y_init, hy_move⟩ := hnot_r2_fix
  have hm_init := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (DihedralGroup 4) y_init
  have hD4_card : Fintype.card (DihedralGroup 4) = 8 := by decide
  rw [hD4_card] at hm_init
  have horb_le : Fintype.card (MulAction.orbit (DihedralGroup 4) y_init) ≤ 4 :=
    le_trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hY.le
  have horb_eq4 : Fintype.card (MulAction.orbit (DihedralGroup 4) y_init) = 4 := by
    have hdvd : Fintype.card (MulAction.orbit (DihedralGroup 4) y_init) ∣ 2 ^ 3 :=
      ⟨Fintype.card (MulAction.stabilizer (DihedralGroup 4) y_init), hm_init.symm⟩
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rw [hb] at horb_le
    have hb_le : b ≤ 2 := by
      by_contra hgt
      have hge : 2 ^ 3 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · exfalso
      have hst8 : Fintype.card (MulAction.stabilizer (DihedralGroup 4) y_init) = 8 := by
        rw [hb] at hm_init; omega
      exact hy_move (d4_subgroup_card_ge_four_mem_r_two
        (MulAction.stabilizer (DihedralGroup 4) y_init) (by omega))
    · exfalso
      have hst4 : Fintype.card (MulAction.stabilizer (DihedralGroup 4) y_init) = 4 := by
        rw [hb] at hm_init; omega
      exact hy_move (d4_subgroup_card_ge_four_mem_r_two
        (MulAction.stabilizer (DihedralGroup 4) y_init) (by omega))
    · exact hb
  have hnot_tr_M : ¬ IsPretransitive M Y := fun htrM ↦
    hfail (hasActionTransversal_card_four_of_trans_or_involution_fix hM_card hY
      (Or.inl ⟨hM_nc, htrM⟩))
  have hm_M := MulAction.card_orbit_mul_card_stabilizer_eq_card_group M y_init
  rw [hM_card] at hm_M
  have horbM_ne4 : Fintype.card (MulAction.orbit M y_init) ≠ 4 := by
    intro heq4
    apply hnot_tr_M
    have huniv :
        (Finset.univ.filter (fun y ↦ y ∈ MulAction.orbit M y_init)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hc : (Finset.univ.filter (fun y ↦ y ∈ MulAction.orbit M y_init)).card =
          Fintype.card (MulAction.orbit M y_init) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
            invFun := fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      exact hc.trans (heq4.trans hY.symm)
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ MulAction.orbit M y_init :=
      (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ x)).2
    have hy : y ∈ MulAction.orbit M y_init :=
      (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ y)).2
    obtain ⟨mx, rfl⟩ := hx
    obtain ⟨my, rfl⟩ := hy
    exact ⟨my * mx⁻¹, by simp [mul_smul]⟩
  have hstabM_even : 2 ∣ Fintype.card (MulAction.stabilizer M y_init) := by
    have hdvd : Fintype.card (MulAction.orbit M y_init) ∣ 2 ^ 2 :=
      ⟨Fintype.card (MulAction.stabilizer M y_init), hm_M.symm⟩
    obtain ⟨b, hb_le, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hb_lt2 : b < 2 := by
      by_contra hge
      have hb2 : b = 2 := by omega
      subst hb2
      exact horbM_ne4 hb
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · rw [hb] at hm_M; exact ⟨2, by omega⟩
    · rw [hb] at hm_M; exact ⟨1, by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 2 hstabM_even
  let s : DihedralGroup 4 := u.1.1
  have hs_M : s ∈ M := u.1.2
  have hs_ne1 : s ≠ 1 := fun h1 ↦ by
    have hu1 : u = 1 := Subtype.ext (Subtype.ext h1)
    rw [hu1, orderOf_one] at hu_ord; omega
  have hs_sq : s ^ 2 = 1 :=
    congr_arg (fun w : MulAction.stabilizer M y_init ↦ w.1.1)
      (hu_ord ▸ pow_orderOf_eq_one u)
  have hs_fix : s • y_init = y_init := u.2
  have hs_ne_r2 : s ≠ .r 2 := fun heq ↦ hy_move (heq ▸ hs_fix)
  refine ⟨y_init, s, hs_M, hs_sq, hs_ne1, hs_ne_r2, hs_fix, ?_⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, hY]⟩
  intro t₁ t₂ ht
  have hstab_card2 : Fintype.card (MulAction.stabilizer (DihedralGroup 4) y_init) = 2 := by
    rw [horb_eq4] at hm_init; omega
  let d : ZMod 4 := (t₁.val : ZMod 4) - (t₂.val : ZMod 4)
  have hrd_fix : DihedralGroup.r d • y_init = y_init := by
    have h1 : DihedralGroup.r (-(t₂.val : ZMod 4)) •
        (DihedralGroup.r (t₁.val : ZMod 4) • y_init) =
        DihedralGroup.r (-(t₂.val : ZMod 4)) •
          (DihedralGroup.r (t₂.val : ZMod 4) • y_init) := congr_arg _ ht
    rw [← mul_smul, ← mul_smul, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r,
      neg_add_cancel, DihedralGroup.r_zero, one_smul] at h1
    simpa [d, sub_eq_add_neg, add_comm] using h1
  have hs_sr : ∀ j : ZMod 4, s ≠ DihedralGroup.r j := by
    intro j
    revert hs_sq hs_ne1 hs_ne_r2
    generalize s = g
    decide +revert
  have hrd_eq1 : DihedralGroup.r d = 1 := by
    by_contra hrd_ne1
    let st1 : MulAction.stabilizer (DihedralGroup 4) y_init := ⟨1, one_smul _ _⟩
    let st2 : MulAction.stabilizer (DihedralGroup 4) y_init := ⟨s, hs_fix⟩
    let st3 : MulAction.stabilizer (DihedralGroup 4) y_init := ⟨DihedralGroup.r d, hrd_fix⟩
    have h12 : st1 ≠ st2 := fun h ↦ hs_ne1 (congr_arg Subtype.val h).symm
    have h13 : st1 ≠ st3 := fun h ↦ hrd_ne1 (congr_arg Subtype.val h).symm
    have h23 : st2 ≠ st3 := fun h ↦ hs_sr d (congr_arg Subtype.val h)
    have hcard3 : 3 ≤ Fintype.card (MulAction.stabilizer (DihedralGroup 4) y_init) := by
      have h3 : ({st1, st2, st3} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h13]
      exact le_trans h3.symm.le (Finset.card_le_univ _)
    omega
  have hd0 : d = 0 := DihedralGroup.r.inj (hrd_eq1.trans DihedralGroup.one_def)
  have hmod : (t₁.val : ZMod 4) = (t₂.val : ZMod 4) := sub_eq_zero.mp hd0
  have hv1 := ZMod.val_natCast_of_lt t₁.isLt
  have hv2 := ZMod.val_natCast_of_lt t₂.isLt
  exact Fin.ext (hv1.symm.trans ((congr_arg ZMod.val hmod).trans hv2))

/-- Given two disjoint `4`-element `DihedralGroup 4`-invariant subsets `S₀, S₁` covering `X` with
orbit bijections `Fin 4 → S₀` (`sr 0 • y₀ = y₀`) and `Fin 4 → S₁` (`sr 1 • y₁ = y₁`), `X` admits an
explicit `DihedralGroup 4`-action transversal via `d4CrossTransversalFun`. -/
private lemma hasActionTransversal_d4_of_cross_orbits {X : Type*}
    [MulAction (DihedralGroup 4) X] [Fintype X] [DecidableEq X]
    (S₀ : Finset X) (hS₀_inv : ∀ (q : DihedralGroup 4), ∀ x ∈ S₀, q • x ∈ S₀)
    {y₀ y₁ : X} (hy₀ : y₀ ∈ S₀) (hy₁ : y₁ ∈ (Finset.univ \ S₀ : Finset X))
    (hsr0 : DihedralGroup.sr (0 : ZMod 4) • y₀ = y₀)
    (hsr1 : DihedralGroup.sr (1 : ZMod 4) • y₁ = y₁)
    (hbij0 : Function.Bijective
      (fun t : Fin 4 ↦ (⟨DihedralGroup.r (t.val : ZMod 4) • y₀, hS₀_inv _ y₀ hy₀⟩ : S₀)))
    (hbij1 : Function.Bijective (fun t : Fin 4 ↦
      (⟨DihedralGroup.r (t.val : ZMod 4) • y₁,
        sdiff_univ_invariant hS₀_inv _ y₁ hy₁⟩ : (Finset.univ \ S₀ : Finset X)))) :
    MulAction.HasActionTransversal (DihedralGroup 4) X := by
  let e0 : Fin 4 ≃ S₀ := Equiv.ofBijective _ hbij0
  let e1 : Fin 4 ≃ (Finset.univ \ S₀ : Finset X) := Equiv.ofBijective _ hbij1
  let Φ : Fin 4 ⊕ Fin 4 → X := fun
    | Sum.inl t => (e0 t).1
    | Sum.inr t => (e1 t).1
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro (t₁ | t₁) (t₂ | t₂) heq
      · exact congr_arg Sum.inl (e0.injective (Subtype.ext heq))
      · exfalso
        have hmem0 : Φ (Sum.inl t₁) ∈ S₀ := (e0 t₁).2
        have hmem1 : Φ (Sum.inr t₂) ∈ (Finset.univ \ S₀ : Finset X) := (e1 t₂).2
        rw [heq] at hmem0
        exact (Finset.mem_sdiff.mp hmem1).2 hmem0
      · exfalso
        have hmem0 : Φ (Sum.inl t₂) ∈ S₀ := (e0 t₂).2
        have hmem1 : Φ (Sum.inr t₁) ∈ (Finset.univ \ S₀ : Finset X) := (e1 t₁).2
        rw [← heq] at hmem0
        exact (Finset.mem_sdiff.mp hmem1).2 hmem0
      · exact congr_arg Sum.inr (e1.injective (Subtype.ext heq))
    · by_cases hx : x ∈ S₀
      · obtain ⟨t, ht⟩ := e0.surjective ⟨x, hx⟩
        exact ⟨Sum.inl t, congr_arg Subtype.val ht⟩
      · obtain ⟨t, ht⟩ := e1.surjective ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
        exact ⟨Sum.inr t, congr_arg Subtype.val ht⟩
  let eX : Fin 4 ⊕ Fin 4 ≃ X := Equiv.ofBijective Φ hΦ_bij
  have hcompat : ∀ (g : DihedralGroup 4) (u : Fin 4 ⊕ Fin 4),
      g • eX u = eX (d4CrossAct g u) := by
    intro g u
    rcases u with t | t
    · have h1 := d4_cross_smul_inl hsr0 g t
      cases hact : d4CrossAct g (Sum.inl t) with
      | inl s =>
        rw [hact] at h1
        exact h1
      | inr s =>
        exfalso
        revert hact; cases g <;> simp [d4CrossAct]
    · have h1 := d4_cross_smul_inr hsr1 g t
      cases hact : d4CrossAct g (Sum.inr t) with
      | inl s =>
        exfalso
        revert hact; cases g <;> simp [d4CrossAct]
      | inr s =>
        rw [hact] at h1
        exact h1
  obtain ⟨hfinj, hfdiag⟩ := d4CrossTransversal_spec
  let f : X ↪ DihedralGroup 4 :=
    eX.symm.toEmbedding.trans ⟨d4CrossTransversalFun, hfinj⟩
  refine ⟨f, ?_⟩
  have hcomp : (fun x : X ↦ f x • x) =
      eX ∘ (fun u : Fin 4 ⊕ Fin 4 ↦ d4CrossAct (d4CrossTransversalFun u) u) ∘ eX.symm := by
    funext x
    change d4CrossTransversalFun (eX.symm x) • x =
      eX (d4CrossAct (d4CrossTransversalFun (eX.symm x)) (eX.symm x))
    rw [← hcompat, eX.apply_symm_apply]
  rw [hcomp]
  exact eX.bijective.comp (hfdiag.comp eX.symm.bijective)

private def d4ParityHom0 : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | .r i => Multiplicative.ofAdd (i.val : ZMod 2)
    | .sr i => Multiplicative.ofAdd (i.val : ZMod 2)
  map_one' := by decide
  map_mul' a b := by revert a b; decide

private def d4ParityHom1 : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | .r i => Multiplicative.ofAdd (i.val : ZMod 2)
    | .sr i => Multiplicative.ofAdd ((i.val + 1 : ℕ) : ZMod 2)
  map_one' := by decide
  map_mul' a b := by revert a b; decide

private lemma d4ParityHom0_surj : Function.Surjective d4ParityHom0 := by decide

private lemma d4ParityHom1_surj : Function.Surjective d4ParityHom1 := by decide

private lemma mem_ker_d4ParityHom0 (g : DihedralGroup 4) :
    g ∈ d4ParityHom0.ker ↔ g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2 := by
  rw [MonoidHom.mem_ker]; revert g; decide

private lemma mem_ker_d4ParityHom1 (g : DihedralGroup 4) :
    g ∈ d4ParityHom1.ker ↔ g = .r 0 ∨ g = .r 2 ∨ g = .sr 1 ∨ g = .sr 3 := by
  rw [MonoidHom.mem_ker]; revert g; decide

/-- Case 3: `Q = DihedralGroup 4` of order `8`. -/
private lemma hasActionTransversal_eight_dihedral_four {X : Type*}
    [MulAction (DihedralGroup 4) X] [Fintype X] [DecidableEq X]
    (X₀ : Finset X) (hX₀ : X₀.card = 4) (hX₁ : (Finset.univ \ X₀ : Finset X).card = 4)
    (hinv : ∀ (q : DihedralGroup 4), ∀ x ∈ X₀, q • x ∈ X₀) :
    MulAction.HasActionTransversal (DihedralGroup 4) X := by
  classical
  let M₀ : Subgroup (DihedralGroup 4) := d4ParityHom0.ker
  let M₁ : Subgroup (DihedralGroup 4) := d4ParityHom1.ker
  have hM₀_idx : M₀.index = 2 := by
    have hq := QuotientGroup.quotientKerEquivOfSurjective d4ParityHom0 d4ParityHom0_surj
    rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hM₁_idx : M₁.index = 2 := by
    have hq := QuotientGroup.quotientKerEquivOfSurjective d4ParityHom1 d4ParityHom1_surj
    rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hD4_card : Fintype.card (DihedralGroup 4) = 8 := by decide
  have hM₀_card : Fintype.card M₀ = 4 := by
    have hm := M₀.card_mul_index
    rw [hM₀_idx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hD4_card] at hm; omega
  have hM₁_card : Fintype.card M₁ = 4 := by
    have hm := M₁.card_mul_index
    rw [hM₁_idx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hD4_card] at hm; omega
  have hr2_M₀ : DihedralGroup.r 2 ∈ M₀ := (mem_ker_d4ParityHom0 _).mpr (Or.inr (Or.inl rfl))
  have hr2_M₁ : DihedralGroup.r 2 ∈ M₁ := (mem_ker_d4ParityHom1 _).mpr (Or.inr (Or.inl rfl))
  have hsq_eq1_of_or0 : ∀ u : DihedralGroup 4,
      (u = .r 0 ∨ u = .r 2 ∨ u = .sr 0 ∨ u = .sr 2) → u ^ 2 = 1 := by decide
  have hsq_eq1_of_or1 : ∀ u : DihedralGroup 4,
      (u = .r 0 ∨ u = .r 2 ∨ u = .sr 1 ∨ u = .sr 3) → u ^ 2 = 1 := by decide
  have hM₀_nc : ¬ IsCyclic M₀ := by
    intro hcyc
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hord : orderOf g = 4 := by
      rw [← Nat.card_zpowers, hg, Subgroup.card_top, Nat.card_eq_fintype_card, hM₀_card]
    have hg2 : g ^ 2 = 1 := Subtype.ext (hsq_eq1_of_or0 g.1 ((mem_ker_d4ParityHom0 g.1).mp g.2))
    have hdvd := orderOf_dvd_of_pow_eq_one hg2
    rw [hord] at hdvd; omega
  have hM₁_nc : ¬ IsCyclic M₁ := by
    intro hcyc
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hord : orderOf g = 4 := by
      rw [← Nat.card_zpowers, hg, Subgroup.card_top, Nat.card_eq_fintype_card, hM₁_card]
    have hg2 : g ^ 2 = 1 := Subtype.ext (hsq_eq1_of_or1 g.1 ((mem_ker_d4ParityHom1 g.1).mp g.2))
    have hdvd := orderOf_dvd_of_pow_eq_one hg2
    rw [hord] at hdvd; omega
  have hinv₁ := sdiff_univ_invariant hinv
  by_cases hM₀_ok :
      @MulAction.HasActionTransversal M₀ X₀ _ (restrictSubgroupFinset M₀ X₀ hinv) ∧
      @MulAction.HasActionTransversal M₀ (Finset.univ \ X₀ : Finset X) _
        (restrictSubgroupFinset M₀ (Finset.univ \ X₀) hinv₁)
  · exact hasActionTransversal_of_index_two_split M₀ hM₀_idx X₀ hinv hM₀_ok.1 hM₀_ok.2
  · by_cases hM₁_ok :
        @MulAction.HasActionTransversal M₁ X₀ _ (restrictSubgroupFinset M₁ X₀ hinv) ∧
        @MulAction.HasActionTransversal M₁ (Finset.univ \ X₀ : Finset X) _
          (restrictSubgroupFinset M₁ (Finset.univ \ X₀) hinv₁)
    · exact hasActionTransversal_of_index_two_split M₁ hM₁_idx X₀ hinv hM₁_ok.1 hM₁_ok.2
    · have hextract_M₀ : ∀ (S : Finset X) (hSc : S.card = 4)
          (hSinv : ∀ (q : DihedralGroup 4), ∀ x ∈ S, q • x ∈ S),
          ¬ @MulAction.HasActionTransversal M₀ S _ (restrictSubgroupFinset M₀ S hSinv) →
          ∃ y₀ : S, DihedralGroup.sr (0 : ZMod 4) • y₀.1 = y₀.1 ∧
            Function.Bijective (fun t : Fin 4 ↦
              (⟨DihedralGroup.r (t.val : ZMod 4) • y₀.1, hSinv _ y₀.1 y₀.2⟩ : S)) := by
        intro S hSc hSinv hfail
        let actDS : MulAction (DihedralGroup 4) S :=
          { smul := fun q u ↦ ⟨q • u.1, hSinv q u.1 u.2⟩
            one_smul := fun u ↦ Subtype.ext (one_smul _ u.1)
            mul_smul := fun q₁ q₂ u ↦ Subtype.ext (mul_smul q₁ q₂ u.1) }
        obtain ⟨u₀, s, hs_M₀, hs_sq, hs_ne1, hs_ne_r2, hs_fix, hbij⟩ :=
          @d4_half_fail_orbit_equiv S actDS _ (by rw [Fintype.card_coe, hSc]) M₀ _ hM₀_card hM₀_nc
            hr2_M₀ hfail
        have hs_cases : s = .sr 0 ∨ s = .sr 2 := by
          have hm := (mem_ker_d4ParityHom0 s).mp hs_M₀
          revert hm hs_sq hs_ne1 hs_ne_r2; generalize s = g; decide +revert
        rcases hs_cases with rfl | rfl
        · exact ⟨u₀, congr_arg Subtype.val hs_fix, hbij⟩
        · let u₀' : S := ⟨DihedralGroup.r 1 • u₀.1, hSinv _ u₀.1 u₀.2⟩
          have hs_fix_val : DihedralGroup.sr 2 • u₀.1 = u₀.1 := congr_arg Subtype.val hs_fix
          have hfix' : DihedralGroup.sr (0 : ZMod 4) • u₀'.1 = u₀'.1 := by
            change DihedralGroup.sr 0 • (DihedralGroup.r 1 • u₀.1) = DihedralGroup.r 1 • u₀.1
            rw [← mul_smul,
              show (DihedralGroup.sr 0 : DihedralGroup 4) * .r 1 = .r 1 * .sr 2 by decide,
              mul_smul, hs_fix_val]
          refine ⟨u₀', hfix', ?_⟩
          have hcomp : (fun t : Fin 4 ↦ (⟨DihedralGroup.r (t.val : ZMod 4) • u₀'.1,
              hSinv _ u₀'.1 u₀'.2⟩ : S)) =
              (fun t : Fin 4 ↦
                (⟨DihedralGroup.r (t.val : ZMod 4) • u₀.1, hSinv _ u₀.1 u₀.2⟩ : S)) ∘
                (fun t : Fin 4 ↦ ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by
            funext t
            apply Subtype.ext
            change DihedralGroup.r (t.val : ZMod 4) • (DihedralGroup.r 1 • u₀.1) =
              DihedralGroup.r (((t.val + 1) % 4 : ℕ) : ZMod 4) • u₀.1
            rw [← mul_smul, DihedralGroup.r_mul_r]
            have hcast : (t.val : ZMod 4) + 1 = (((t.val + 1) % 4 : ℕ) : ZMod 4) := by
              revert t; decide
            rw [hcast]
          rw [hcomp]
          have hshift_bij : Function.Bijective
              (fun t : Fin 4 ↦ (⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)) := by decide
          exact hbij.comp hshift_bij
      have hextract_M₁ : ∀ (S : Finset X) (hSc : S.card = 4)
          (hSinv : ∀ (q : DihedralGroup 4), ∀ x ∈ S, q • x ∈ S),
          ¬ @MulAction.HasActionTransversal M₁ S _ (restrictSubgroupFinset M₁ S hSinv) →
          ∃ y₁ : S, DihedralGroup.sr (1 : ZMod 4) • y₁.1 = y₁.1 ∧
            Function.Bijective (fun t : Fin 4 ↦
              (⟨DihedralGroup.r (t.val : ZMod 4) • y₁.1, hSinv _ y₁.1 y₁.2⟩ : S)) := by
        intro S hSc hSinv hfail
        let actDS : MulAction (DihedralGroup 4) S :=
          { smul := fun q u ↦ ⟨q • u.1, hSinv q u.1 u.2⟩
            one_smul := fun u ↦ Subtype.ext (one_smul _ u.1)
            mul_smul := fun q₁ q₂ u ↦ Subtype.ext (mul_smul q₁ q₂ u.1) }
        obtain ⟨u₁, s, hs_M₁, hs_sq, hs_ne1, hs_ne_r2, hs_fix, hbij⟩ :=
          @d4_half_fail_orbit_equiv S actDS _ (by rw [Fintype.card_coe, hSc]) M₁ _ hM₁_card hM₁_nc
            hr2_M₁ hfail
        have hs_cases : s = .sr 1 ∨ s = .sr 3 := by
          have hm := (mem_ker_d4ParityHom1 s).mp hs_M₁
          revert hm hs_sq hs_ne1 hs_ne_r2; generalize s = g; decide +revert
        rcases hs_cases with rfl | rfl
        · exact ⟨u₁, congr_arg Subtype.val hs_fix, hbij⟩
        · let u₁' : S := ⟨DihedralGroup.r 1 • u₁.1, hSinv _ u₁.1 u₁.2⟩
          have hs_fix_val : DihedralGroup.sr 3 • u₁.1 = u₁.1 := congr_arg Subtype.val hs_fix
          have hfix' : DihedralGroup.sr (1 : ZMod 4) • u₁'.1 = u₁'.1 := by
            change DihedralGroup.sr 1 • (DihedralGroup.r 1 • u₁.1) = DihedralGroup.r 1 • u₁.1
            rw [← mul_smul,
              show (DihedralGroup.sr 1 : DihedralGroup 4) * .r 1 = .r 1 * .sr 3 by decide,
              mul_smul, hs_fix_val]
          refine ⟨u₁', hfix', ?_⟩
          have hcomp : (fun t : Fin 4 ↦ (⟨DihedralGroup.r (t.val : ZMod 4) • u₁'.1,
              hSinv _ u₁'.1 u₁'.2⟩ : S)) =
              (fun t : Fin 4 ↦
                (⟨DihedralGroup.r (t.val : ZMod 4) • u₁.1, hSinv _ u₁.1 u₁.2⟩ : S)) ∘
                (fun t : Fin 4 ↦ ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by
            funext t
            apply Subtype.ext
            change DihedralGroup.r (t.val : ZMod 4) • (DihedralGroup.r 1 • u₁.1) =
              DihedralGroup.r (((t.val + 1) % 4 : ℕ) : ZMod 4) • u₁.1
            rw [← mul_smul, DihedralGroup.r_mul_r]
            have hcast : (t.val : ZMod 4) + 1 = (((t.val + 1) % 4 : ℕ) : ZMod 4) := by
              revert t; decide
            rw [hcast]
          rw [hcomp]
          have hshift_bij : Function.Bijective
              (fun t : Fin 4 ↦ (⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)) := by decide
          exact hbij.comp hshift_bij
      have hnot_both_fail : ∀ (S : Finset X) (hSc : S.card = 4)
          (hSinv : ∀ (q : DihedralGroup 4), ∀ x ∈ S, q • x ∈ S),
          ¬ (@MulAction.HasActionTransversal M₀ S _ (restrictSubgroupFinset M₀ S hSinv)) →
          @MulAction.HasActionTransversal M₁ S _ (restrictSubgroupFinset M₁ S hSinv) := by
        intro S hSc hSinv hfail0
        obtain ⟨y₀, hsr0, hbij0⟩ := hextract_M₀ S hSc hSinv hfail0
        let instM1S : MulAction M₁ S := restrictSubgroupFinset M₁ S hSinv
        refine @hasActionTransversal_card_four_of_trans_or_involution_fix M₁ S _ _ instM1S _
          hM₁_card (by rw [Fintype.card_coe, hSc]) (Or.inl ⟨hM₁_nc, ⟨fun a b ↦ ?_⟩⟩)
        have horb_all : ∀ u : S, ∃ m : M₁, @SMul.smul M₁ S instM1S.toSMul m y₀ = u := by
          intro u
          obtain ⟨t, rfl⟩ := hbij0.surjective u
          fin_cases t
          · refine ⟨1, Subtype.ext ?_⟩
            change (1 : DihedralGroup 4) • y₀.1 = DihedralGroup.r 0 • y₀.1
            rw [DihedralGroup.r_zero]
          · have hm : DihedralGroup.sr 3 ∈ M₁ :=
              (mem_ker_d4ParityHom1 _).mpr (Or.inr (Or.inr (Or.inr rfl)))
            refine ⟨⟨.sr 3, hm⟩, Subtype.ext ?_⟩
            change DihedralGroup.sr 3 • y₀.1 = DihedralGroup.r 1 • y₀.1
            calc DihedralGroup.sr 3 • y₀.1
                = DihedralGroup.sr 3 • (DihedralGroup.sr 0 • y₀.1) := by rw [hsr0]
              _ = (DihedralGroup.sr 3 * DihedralGroup.sr 0) • y₀.1 := (mul_smul _ _ _).symm
              _ = DihedralGroup.r 1 • y₀.1 := by
                  rw [show (DihedralGroup.sr 3 : DihedralGroup 4) * .sr 0 = .r 1 by decide]
          · exact ⟨⟨.r 2, hr2_M₁⟩, Subtype.ext rfl⟩
          · have hm : DihedralGroup.sr 1 ∈ M₁ :=
              (mem_ker_d4ParityHom1 _).mpr (Or.inr (Or.inr (Or.inl rfl)))
            refine ⟨⟨.sr 1, hm⟩, Subtype.ext ?_⟩
            change DihedralGroup.sr 1 • y₀.1 = DihedralGroup.r 3 • y₀.1
            calc DihedralGroup.sr 1 • y₀.1
                = DihedralGroup.sr 1 • (DihedralGroup.sr 0 • y₀.1) := by rw [hsr0]
              _ = (DihedralGroup.sr 1 * DihedralGroup.sr 0) • y₀.1 := (mul_smul _ _ _).symm
              _ = DihedralGroup.r 3 • y₀.1 := by
                  rw [show (DihedralGroup.sr 1 : DihedralGroup 4) * .sr 0 = .r 3 by decide]
        obtain ⟨ma, hma⟩ := horb_all a
        obtain ⟨mb, hmb⟩ := horb_all b
        refine ⟨mb * ma⁻¹, Subtype.ext ?_⟩
        have hma' : ma.1 • y₀.1 = a.1 := congr_arg Subtype.val hma
        have hmb' : mb.1 • y₀.1 = b.1 := congr_arg Subtype.val hmb
        change (mb.1 * ma.1⁻¹) • a.1 = b.1
        rw [← hma', ← hmb', ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
      by_cases h00 : @MulAction.HasActionTransversal M₀ X₀ _ (restrictSubgroupFinset M₀ X₀ hinv)
      · have hfail01 : ¬ @MulAction.HasActionTransversal M₀ (Finset.univ \ X₀ : Finset X) _
            (restrictSubgroupFinset M₀ (Finset.univ \ X₀) hinv₁) :=
          fun h01 ↦ hM₀_ok ⟨h00, h01⟩
        have h11 : @MulAction.HasActionTransversal M₁ (Finset.univ \ X₀ : Finset X) _
            (restrictSubgroupFinset M₁ (Finset.univ \ X₀) hinv₁) :=
          hnot_both_fail (Finset.univ \ X₀) hX₁ hinv₁ hfail01
        have hfail10 : ¬ @MulAction.HasActionTransversal M₁ X₀ _
            (restrictSubgroupFinset M₁ X₀ hinv) :=
          fun h10 ↦ hM₁_ok ⟨h10, h11⟩
        obtain ⟨y₀, hsr0, hbij0⟩ := hextract_M₀ (Finset.univ \ X₀) hX₁ hinv₁ hfail01
        obtain ⟨y₁, hsr1, hbij1⟩ := hextract_M₁ X₀ hX₀ hinv hfail10
        have hy₁_mem : y₁.1 ∈ (Finset.univ \ (Finset.univ \ X₀) : Finset X) := by
          simp [y₁.2]
        let eqv : X₀ ≃ (Finset.univ \ (Finset.univ \ X₀) : Finset X) :=
          { toFun := fun u ↦ ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun h ↦ (Finset.mem_sdiff.mp h).2 u.2⟩⟩
            invFun := fun v ↦ ⟨v.1, by
              by_contra hnot
              exact (Finset.mem_sdiff.mp v.2).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hbij1' : Function.Bijective (fun t : Fin 4 ↦
            (⟨DihedralGroup.r (t.val : ZMod 4) • y₁.1,
              sdiff_univ_invariant hinv₁ _ y₁.1 hy₁_mem⟩ :
              (Finset.univ \ (Finset.univ \ X₀) : Finset X))) :=
          eqv.bijective.comp hbij1
        exact hasActionTransversal_d4_of_cross_orbits (Finset.univ \ X₀) hinv₁ y₀.2
          hy₁_mem hsr0 hsr1 hbij0 hbij1'
      · have h10 : @MulAction.HasActionTransversal M₁ X₀ _ (restrictSubgroupFinset M₁ X₀ hinv) :=
          hnot_both_fail X₀ hX₀ hinv h00
        have hfail11 : ¬ @MulAction.HasActionTransversal M₁ (Finset.univ \ X₀ : Finset X) _
            (restrictSubgroupFinset M₁ (Finset.univ \ X₀) hinv₁) :=
          fun h11 ↦ hM₁_ok ⟨h10, h11⟩
        obtain ⟨y₀, hsr0, hbij0⟩ := hextract_M₀ X₀ hX₀ hinv h00
        obtain ⟨y₁, hsr1, hbij1⟩ := hextract_M₁ (Finset.univ \ X₀) hX₁ hinv₁ hfail11
        exact hasActionTransversal_d4_of_cross_orbits X₀ hinv y₀.2 y₁.2 hsr0 hsr1 hbij0 hbij1

private lemma transport_eight_half_split {Q H X : Type*} [Group Q] [Group H]
    [MulAction Q X] (e : Q ≃* H)
    (X₀ : Finset X)
    (hinv : ∀ (q : Q), ∀ x ∈ X₀, q • x ∈ X₀)
    (hH : ∀ [MulAction H X], (∀ (h : H), ∀ x ∈ X₀, h • x ∈ X₀) →
      MulAction.HasActionTransversal H X) :
    MulAction.HasActionTransversal Q X := by
  let instH : MulAction H X := MulAction.compHom X e.symm.toMonoidHom
  have hinvH : ∀ (h : H), ∀ x ∈ X₀, @SMul.smul H X instH.toSMul h x ∈ X₀ :=
    fun h x hx ↦ hinv (e.symm h) x hx
  have htrH : @MulAction.HasActionTransversal H X _ instH := @hH instH hinvH
  exact @MulAction.HasActionTransversal.congr H Q X X _ _ instH _ e.symm (Equiv.refl X)
    (fun _ _ ↦ rfl) htrH

/-- **Order-`8` half-split action transversal theorem**: for any finite group `Q` of order `8`
acting on a finite type `X` of cardinality `8` with a `Q`-invariant subset `X₀ : Finset X` of
cardinality `4` (and complement `Finset.univ \ X₀` of cardinality `4`), `Q` admits an action
transversal on `X`. -/
theorem hasActionTransversal_card_eight_of_half_split {Q X : Type*} [Group Q] [Fintype Q]
    [MulAction Q X] [Fintype X] [DecidableEq X] (hQ : Fintype.card Q = 8)
    (X₀ : Finset X) (hX₀ : X₀.card = 4) (hX₁ : (Finset.univ \ X₀ : Finset X).card = 4)
    (hinv : ∀ (q : Q), ∀ x ∈ X₀, q • x ∈ X₀) :
    MulAction.HasActionTransversal Q X := by
  classical
  by_cases hcyc : IsCyclic Q
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd4 : 2 ^ 2 ∣ Nat.card Q := by rw [Nat.card_eq_fintype_card, hQ]; decide
    obtain ⟨N, hN_card⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd4
    have hN_idx : N.index = 2 := by
      have hm := N.card_mul_index
      rw [hN_card, Nat.card_eq_fintype_card, hQ] at hm; omega
    have hevenN : 2 ∣ Fintype.card N := by
      rw [← Nat.card_eq_fintype_card, hN_card]; exact ⟨2, rfl⟩
    obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 2 hevenN
    let z : Q := u.1
    have hz1 : z ≠ 1 := fun h1 ↦ by
      have hu1 : u = 1 := Subtype.ext h1
      rw [hu1, orderOf_one] at hu_ord; omega
    have hz2 : z ^ 2 = 1 := congr_arg Subtype.val (hu_ord ▸ pow_orderOf_eq_one u)
    have huniq : ∀ w : Q, w ≠ 1 → w ^ 2 = 1 → w = z := by
      intro w hw1 hw2
      have how : orderOf w = 2 := orderOf_eq_prime hw2 hw1
      have hoz : orderOf z = 2 := orderOf_eq_prime hz2 hz1
      have hle : Subgroup.zpowers w ≤ Subgroup.zpowers z := by
        rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers, how, hoz]
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers w))
      rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exfalso; apply hw1
        have hzz : z ^ (2 : ℤ) = 1 := by simpa using hz2
        calc z ^ (t + t) = (z ^ (2 : ℤ)) ^ t := by rw [← two_mul, zpow_mul]
          _ = 1 := by rw [hzz, one_zpow]
      · have hzz : z ^ (2 : ℤ) = 1 := by simpa using hz2
        calc z ^ (2 * t + 1) = (z ^ (2 : ℤ)) ^ t * z := by rw [zpow_add, zpow_mul, zpow_one]
          _ = z := by rw [hzz, one_zpow, one_mul]
    exact hasActionTransversal_eight_of_unique_involution hQ N hN_idx u.2 hz1 hz2 huniq
      X₀ hX₀ hX₁ hinv
  · by_cases hex : ∃ A : Subgroup Q, IsCyclic A ∧ A.index = 2
    · obtain ⟨A, hA_cyc, hA_idx⟩ := hex
      have hcard_nat : Nat.card Q = 2 ^ 3 := by rw [Nat.card_eq_fintype_card, hQ]; rfl
      rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard_nat hcyc hA_idx with
        h1 | ⟨hn4, _⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨hn4, _⟩
      · obtain ⟨e⟩ := h1
        exact transport_eight_half_split e X₀ hinv fun hinvH ↦
          hasActionTransversal_eight_prod_two_four X₀ hX₀ hX₁ hinvH
      · omega
      · exact transport_eight_half_split e X₀ hinv fun hinvH ↦
          hasActionTransversal_eight_dihedral_four X₀ hX₀ hX₁ hinvH
      · exact transport_eight_half_split e X₀ hinv fun hinvH ↦ by
          have hQ8 : Fintype.card (QuaternionGroup 2) = 8 := by decide
          let N := TauCeti.quaternionRotations 2
          have hN_idx : N.index = 2 := TauCeti.index_quaternionRotations 2
          let z : QuaternionGroup 2 := .a 2
          have hzN : z ∈ N := TauCeti.mem_quaternionRotations_iff.mpr ⟨2, rfl⟩
          have hz1 : z ≠ 1 := by decide
          have hz2 : z ^ 2 = 1 := by decide
          have huniq : ∀ w : QuaternionGroup 2, w ≠ 1 → w ^ 2 = 1 → w = z :=
            fun w hw1 hw2 ↦ (QuaternionGroup.orderOf_eq_two_iff (by decide : 2 ≠ 0)).mp
              (orderOf_eq_prime hw2 hw1)
          exact hasActionTransversal_eight_of_unique_involution hQ8 N hN_idx hzN hz1 hz2 huniq
            X₀ hX₀ hX₁ hinvH
      · omega
    · push Not at hex
      have hpow : ∀ g : Q, g ^ 2 = 1 := by
        intro g
        have hdvd8 : orderOf g ∣ 2 ^ 3 := by
          have hdvd := orderOf_dvd_card (x := g)
          rwa [hQ] at hdvd
        obtain ⟨b, hb_le, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd8
        rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
        · rw [pow_zero] at hb
          rw [orderOf_eq_one_iff.mp hb, one_pow]
        · rw [pow_one] at hb
          exact hb ▸ pow_orderOf_eq_one g
        · exfalso
          let A : Subgroup Q := Subgroup.zpowers g
          have hA_idx : A.index = 2 := by
            have hm := A.card_mul_index
            rw [Nat.card_zpowers, hb, Nat.card_eq_fintype_card, hQ] at hm; omega
          exact hex A inferInstance hA_idx
        · exfalso
          apply hcyc
          have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _
            (by rw [Nat.card_zpowers, hb, Nat.card_eq_fintype_card, hQ]; rfl)
          exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩
      exact hasActionTransversal_eight_of_exponent_two hQ hpow X₀ hX₀ hX₁ hinv

end OrderEightSplit

end PaperLib.MulAction


