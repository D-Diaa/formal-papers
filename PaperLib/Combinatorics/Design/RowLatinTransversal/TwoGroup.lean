/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.RowLatinTransversal.Basic
public import PaperLib.GroupTheory.Finite.CompleteMapping.TwoGroup

import PaperLib.Combinatorics.Design.RowLatinTransversal.BlockLift
import PaperLib.Combinatorics.Design.RowLatinTransversal.IndexTwo
import PaperLib.Combinatorics.Design.RowLatinTransversal.TwoGroupEight
import PaperLib.Combinatorics.Design.RowLatinTransversal.TwoGroupSplit
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Action Transversals for Finite `2`-Group Actions

This module proves Drisko's prime-power group-action transversal theorem for arbitrary finite
`2`-groups (`|Q| = 2 ^ a`, `|ι| ≤ 2 ^ a - 1`) under standard Lean axioms, complementing the
odd-prime-power
induction in `PaperLib.Combinatorics.Design.RowLatinTransversal.PrimePower`.

## Proof overview

1. **Inductive `2 ^ k × 2 ^ k` theorem (`k ≥ 3`)**: for every group `Q` of order `2 ^ k` (`k ≥ 3`)
   acting on a finite type `X` of cardinality `2 ^ k` with `¬ IsCyclic Q ∨ ¬ IsPretransitive Q X`,
   `PaperLib.MulAction.HasActionTransversal Q X` holds:
   - *Transitive branch*: forces `¬ IsCyclic Q`, which reduces to the Hall–Paige complete-mapping
     theorem for finite non-cyclic `2`-groups
     (`PaperLib.IsPGroup.hasCompleteMapping_of_not_isCyclic`) via
     `PaperLib.MulAction.hasActionTransversal_of_trans_not_isCyclic`.
   - *Non-transitive branch at `k = 3` (`|Q| = 8`)*: `exists_invariant_half_finset` halves `X` into
     two `Q`-invariant `4`-element subsets, solved across all five groups of order `8` in
     `PaperLib.MulAction.hasActionTransversal_card_eight_of_half_split`.
   - *Non-transitive branch at `k = m + 1 ≥ 4` (`m ≥ 3`)*: `exists_invariant_half_finset` halves `X`
     into `X₀` and `Finset.univ \ X₀` of cardinality `2 ^ m`:
     - If `¬ IsCyclic Q`, `PaperLib.IsPGroup.exists_not_isCyclic_index_eq_two` supplies a non-cyclic
       subgroup `N ≤ Q` of index `2`, and the induction hypothesis applies to `(N, X₀)` and
       `(N, X₁)` via `Or.inl hN_nc`.
     - If `IsCyclic Q`, the unique order-`2` subgroup `Z ≤ Q` lies inside an index-`2` subgroup
       `N ≤ Q` (`|N| = 2 ^ m ≥ 8`) and inside every `Q`-stabilizer (since all `Q`-orbits on `X` have
       cardinality `≤ 2 ^ m`), so `Z` fixes `X` pointwise. Hence every `N`-orbit on `X₀` and `X₁`
       has cardinality `≤ 2 ^ (m - 1) < 2 ^ m`, so `N` acts non-transitively on both halves, and the
       induction hypothesis applies via `Or.inr`.
2. **Base cases `a ≤ 2` and non-identity reduction**:
   - `a = 0`: `|ι| = 0` (`IsEmpty ι`).
   - `a = 1`: `|Q| = 2` and `|ι| = 1`, where `Q` fixes the unique element of `ι`.
   - `a = 2`: `|Q| = 4` and `|ι| = 3`. Adjoining a fixed point `Option ι` (`|Option ι| = 4`),
     `PaperLib.MulAction.pGroup_fixedPoints_card_ge_pred` yields a `Q`-fixed point `some i₀` in
     addition to `none`, so `Q` has at least two global fixed points on `Option ι`; either `Q` acts
     trivially on `Option ι`, or `Option ι` has one `2`-orbit whose index-`2` stabilizer `⟨z⟩` fixes
     `Option ι` pointwise, closing by `hasActionTransversal_card_four_of_involution_fix` and
     `hasNonidTransversal_iff_option`.
   - `a ≥ 3`: adjoining `none` on `Option ι` (`|Option ι| = 2 ^ a ≥ 8`) produces a non-transitive
     action (`none` is fixed), closing by `hasActionTransversal_of_prime_pow_two_of_not_trans` and
     `hasNonidTransversal_iff_option`.

## Main declarations

- `PaperLib.MulAction.hasActionTransversal_of_prime_pow_two_of_not_trans`: every action of a finite
  group `Q` of order `2 ^ a` (`a ≥ 3`) on a finite type `X` of cardinality `2 ^ a` with
  `¬ IsCyclic Q ∨ ¬ IsPretransitive Q X` admits an action transversal `X ↪ Q`.
- `PaperLib.MulAction.hasNonidTransversal_of_prime_pow_two`,
  `PaperLib.MulAction.exists_equiv_nonid_bijective_smul_of_prime_pow_two`: Drisko's non-identity
  action transversal theorem and exact-size bijection for arbitrary finite `2`-groups
  (`|Q| = 2 ^ a`, `|ι| ≤ 2 ^ a - 1`).
- `PaperLib.MulAction.hasNonidTransversal_kleinFour_fin_three`: concrete `[Nontrivial]` witness for
  the non-cyclic `2`-group `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` acting on `Fin 3`.
-/

public section

open MulAction (IsPretransitive exists_smul_eq)

namespace PaperLib.MulAction

section TwoGroupInduction

private lemma cyclic_two_pow_exists_index_two_fixing_all {Q X : Type*} [Group Q] [Fintype Q]
    [IsCyclic Q] [MulAction Q X] [Fintype X] {m : ℕ} (hm : 3 ≤ m)
    (hQ : Fintype.card Q = 2 ^ (m + 1)) (hX : Fintype.card X = 2 ^ (m + 1))
    (hnt : ¬ IsPretransitive Q X) :
    ∃ N : Subgroup Q, N.index = 2 ∧ Nat.card N = 2 ^ m ∧
      ∃ z : N, z ≠ 1 ∧ ∀ x : X, (z : Q) • x = x := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvdN : 2 ^ m ∣ Nat.card Q := by
    rw [Nat.card_eq_fintype_card, hQ]
    exact Nat.pow_dvd_pow 2 (Nat.le_succ m)
  obtain ⟨N, hN_nat⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvdN
  have hN_card : Fintype.card N = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
  have hN_idx : N.index = 2 := by
    have hmul := N.card_mul_index
    rw [hN_nat, Nat.card_eq_fintype_card, hQ, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ m) hmul
  have hevenN : 2 ∣ Fintype.card N := by
    rw [hN_card, ← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    exact dvd_mul_right 2 _
  obtain ⟨zN, hzN_ord⟩ := exists_prime_orderOf_dvd_card 2 hevenN
  have hzN_ne1 : zN ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hzN_ord; omega
  have hz_ord : orderOf (zN : Q) = 2 :=
    (Subgroup.orderOf_coe zN).trans hzN_ord
  refine ⟨N, hN_idx, hN_nat, zN, hzN_ne1, fun x ↦ ?_⟩
  have hmul_orb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q x
  rw [hQ] at hmul_orb
  have horb_ne : Fintype.card (MulAction.orbit Q x) ≠ 2 ^ (m + 1) := by
    intro heq
    apply hnt
    have huniv : (Finset.univ.filter (fun y ↦ y ∈ MulAction.orbit Q x)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hc : (Finset.univ.filter (fun y ↦ y ∈ MulAction.orbit Q x)).card =
          Fintype.card (MulAction.orbit Q x) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
            invFun := fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      exact hc.trans (heq.trans hX.symm)
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨qu, rfl⟩ := (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ u)).2
    obtain ⟨qv, rfl⟩ := (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ v)).2
    exact ⟨qv * qu⁻¹, by simp [mul_smul]⟩
  have hdvd_orb : Fintype.card (MulAction.orbit Q x) ∣ 2 ^ (m + 1) :=
    ⟨Fintype.card (MulAction.stabilizer Q x), hmul_orb.symm⟩
  obtain ⟨b, hb_le, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_orb
  have hb_lt : b ≤ m := by
    have hne : b ≠ m + 1 := fun h ↦ horb_ne (hb.trans (h ▸ rfl))
    omega
  have h2_stab : 2 ∣ Nat.card (MulAction.stabilizer Q x) := by
    rw [Nat.card_eq_fintype_card]
    have hpow : 2 ^ (m + 1) = 2 ^ b * (2 * 2 ^ (m - b)) := by
      calc 2 ^ (m + 1) = 2 ^ (b + (m - b) + 1) := by congr 1; omega
        _ = 2 ^ (b + (m - b)) * 2 := pow_succ 2 _
        _ = 2 ^ b * 2 ^ (m - b) * 2 := by rw [pow_add]
        _ = 2 ^ b * (2 * 2 ^ (m - b)) := by ring
    rw [hb] at hmul_orb
    have hst : Fintype.card (MulAction.stabilizer Q x) = 2 * 2 ^ (m - b) :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ b) (hmul_orb.trans hpow)
    exact ⟨2 ^ (m - b), hst⟩
  have hle : Subgroup.zpowers (zN : Q) ≤ MulAction.stabilizer Q x := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, hz_ord]
    exact h2_stab
  exact hle (Subgroup.mem_zpowers (zN : Q))

private lemma not_isPretransitive_of_nontrivial_pointwise_fix {N Y : Type*} [Group N] [Fintype N]
    [MulAction N Y] [Fintype Y] (hcard : Fintype.card Y = Fintype.card N)
    {z : N} (hz1 : z ≠ 1) (hfix : ∀ y : Y, z • y = y) :
    ¬ IsPretransitive N Y := by
  classical
  intro htr
  have hN_pos : 0 < Fintype.card N := Fintype.card_pos
  obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp (hcard ▸ hN_pos)
  let smulMap : N → Y := fun n ↦ n • y₀
  have hsurj : Function.Surjective smulMap := fun y ↦ exists_smul_eq N y₀ y
  have hbij : Function.Bijective smulMap :=
    (Fintype.bijective_iff_surjective_and_card smulMap).mpr ⟨hsurj, hcard.symm⟩
  have heq : smulMap z = smulMap 1 := by
    change z • y₀ = (1 : N) • y₀
    rw [hfix y₀, one_smul]
  exact hz1 (hbij.injective heq)

private lemma hasActionTransversal_of_prime_pow_two_aux :
    ∀ d : ℕ, ∀ (Q X : Type*) [Group Q] [Fintype Q] [MulAction Q X] [Fintype X],
      Fintype.card Q = 2 ^ (d + 3) → Fintype.card X = 2 ^ (d + 3) →
      (¬ IsCyclic Q ∨ ¬ IsPretransitive Q X) →
      MulAction.HasActionTransversal Q X := by
  intro d
  induction d with
  | zero =>
    intro Q X _ _ _ _ hQ hX hcond
    classical
    have hP : IsPGroup 2 Q :=
      IsPGroup.of_card (p := 2) (n := 3) (by rw [Nat.card_eq_fintype_card, hQ])
    by_cases htr : IsPretransitive Q X
    · exact hasActionTransversal_of_trans_not_isCyclic hP (hcond.resolve_right (not_not.mpr htr))
        (hX.trans hQ.symm) htr
    · obtain ⟨X₀, hX₀, hX₁, hinv⟩ :=
        exists_invariant_half_finset (k := 2) hP (by simpa using hX) htr
      exact hasActionTransversal_card_eight_of_half_split (by simpa using hQ) X₀
        (by simpa using hX₀) (by simpa using hX₁) hinv
  | succ d ih =>
    intro Q X _ _ _ _ hQ hX hcond
    classical
    let m : ℕ := d + 3
    have hm : 3 ≤ m := Nat.le_add_left 3 d
    have hQ' : Fintype.card Q = 2 ^ (m + 1) := hQ
    have hX' : Fintype.card X = 2 ^ (m + 1) := hX
    have hP : IsPGroup 2 Q :=
      IsPGroup.of_card (p := 2) (n := m + 1) (by rw [Nat.card_eq_fintype_card, hQ'])
    by_cases htr : IsPretransitive Q X
    · exact hasActionTransversal_of_trans_not_isCyclic hP (hcond.resolve_right (not_not.mpr htr))
        (hX'.trans hQ'.symm) htr
    · obtain ⟨X₀, hX₀, hX₁, hinv⟩ := exists_invariant_half_finset hP hX' htr
      have hinv₁ := sdiff_univ_invariant hinv
      by_cases hcyc : IsCyclic Q
      · obtain ⟨N, hN_idx, hN_nat, zN, hzN1, hzN_fix⟩ :=
          cyclic_two_pow_exists_index_two_fixing_all hm hQ' hX' htr
        have hN_card : Fintype.card N = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
        let act0 : MulAction N X₀ := restrictSubgroupFinset N X₀ hinv
        let act1 : MulAction N (Finset.univ \ X₀ : Finset X) :=
          restrictSubgroupFinset N (Finset.univ \ X₀) hinv₁
        have hnt0 : ¬ @IsPretransitive N X₀ act0.toSMul :=
          @not_isPretransitive_of_nontrivial_pointwise_fix N X₀ _ _ act0 _
            (by rw [Fintype.card_coe, hX₀, hN_card]) zN hzN1
            (fun y ↦ Subtype.ext (hzN_fix y.1))
        have hnt1 : ¬ @IsPretransitive N (Finset.univ \ X₀ : Finset X) act1.toSMul :=
          @not_isPretransitive_of_nontrivial_pointwise_fix N (Finset.univ \ X₀ : Finset X) _ _
            act1 _ (by rw [Fintype.card_coe, hX₁, hN_card]) zN hzN1
            (fun y ↦ Subtype.ext (hzN_fix y.1))
        have h0 : @MulAction.HasActionTransversal N X₀ _ act0 :=
          @ih N X₀ _ _ act0 _ hN_card (by rw [Fintype.card_coe, hX₀]) (Or.inr hnt0)
        have h1 : @MulAction.HasActionTransversal N (Finset.univ \ X₀ : Finset X) _ act1 :=
          @ih N (Finset.univ \ X₀ : Finset X) _ _ act1 _ hN_card
            (by rw [Fintype.card_coe, hX₁]) (Or.inr hnt1)
        exact hasActionTransversal_of_index_two_split N hN_idx X₀ hinv h0 h1
      · have hcard_nat : Nat.card Q = 2 ^ (m + 1) := by rw [Nat.card_eq_fintype_card, hQ']
        obtain ⟨N, hN_nc, hN_idx⟩ :=
          IsPGroup.exists_not_isCyclic_index_eq_two (by omega : 4 ≤ m + 1) hcard_nat hcyc
        have hN_card : Fintype.card N = 2 ^ m := by
          have hmul := N.card_mul_index
          rw [hN_idx, Nat.card_eq_fintype_card, hcard_nat, pow_succ] at hmul
          exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul
        let act0 : MulAction N X₀ := restrictSubgroupFinset N X₀ hinv
        let act1 : MulAction N (Finset.univ \ X₀ : Finset X) :=
          restrictSubgroupFinset N (Finset.univ \ X₀) hinv₁
        have h0 : @MulAction.HasActionTransversal N X₀ _ act0 :=
          @ih N X₀ _ _ act0 _ hN_card (by rw [Fintype.card_coe, hX₀]) (Or.inl hN_nc)
        have h1 : @MulAction.HasActionTransversal N (Finset.univ \ X₀ : Finset X) _ act1 :=
          @ih N (Finset.univ \ X₀ : Finset X) _ _ act1 _ hN_card
            (by rw [Fintype.card_coe, hX₁]) (Or.inl hN_nc)
        exact hasActionTransversal_of_index_two_split N hN_idx X₀ hinv h0 h1

/-- **Action transversal theorem for finite `2`-groups (`a ≥ 3`)**: every action of a finite group
`Q` of order `2 ^ a` (`a ≥ 3`) on a finite type `X` of cardinality `2 ^ a` that is either
non-transitive or has non-cyclic `Q` admits an action transversal `X ↪ Q`. -/
theorem hasActionTransversal_of_prime_pow_two_of_not_trans {Q X : Type*} [Group Q] [Fintype Q]
    [MulAction Q X] [Fintype X] {a : ℕ} (ha : 3 ≤ a)
    (hQ : Fintype.card Q = 2 ^ a) (hX : Fintype.card X = 2 ^ a)
    (hcond : ¬ IsCyclic Q ∨ ¬ IsPretransitive Q X) :
    MulAction.HasActionTransversal Q X := by
  have ha_eq : a - 3 + 3 = a := Nat.sub_add_cancel ha
  exact hasActionTransversal_of_prime_pow_two_aux (a - 3) Q X (ha_eq.symm ▸ hQ)
    (ha_eq.symm ▸ hX) hcond

/-- Base case `a = 2` (`|Q| = 4`, `|ι| = 3`) for non-identity `2`-group action transversals. -/
private lemma hasNonidTransversal_card_four_three {Q ι : Type*} [Group Q] [Fintype Q]
    [MulAction Q ι] [Fintype ι] (hQ : Fintype.card Q = 4) (hι : Fintype.card ι = 3) :
    MulAction.HasNonidTransversal Q ι := by
  classical
  by_cases htriv : ∀ (q : Q) (i : ι), q • i = i
  · exact MulAction.hasNonidTransversal_of_trivial htriv (by omega)
  · push Not at htriv
    obtain ⟨q₀, i_move, hi_move⟩ := htriv
    have hfix_ge := MulAction.pGroup_fixedPoints_card_ge_pred (a := 1) Nat.prime_two
      (hQ.trans rfl) (hι.trans rfl)
    have hfix_ne : (Finset.univ.filter fun i : ι ↦ ∀ q : Q, q • i = i).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i_fix, hi_fix_mem⟩ := hfix_ne
    have hi_fix : ∀ q : Q, q • i_fix = i_fix := (Finset.mem_filter.mp hi_fix_mem).2
    have hne_if : i_move ≠ i_fix := fun heq ↦ hi_move (heq ▸ hi_fix q₀)
    have horb_avoid : ∀ u : MulAction.orbit Q i_move, u.1 ≠ i_fix := by
      rintro ⟨u, q, hqu⟩ heq
      change q • i_move = u at hqu
      change u = i_fix at heq
      apply hne_if
      calc i_move = q⁻¹ • (q • i_move) := (inv_smul_smul q i_move).symm
        _ = q⁻¹ • u := by rw [hqu]
        _ = q⁻¹ • i_fix := by rw [heq]
        _ = i_fix := hi_fix q⁻¹
    have horb_le2 : Fintype.card (MulAction.orbit Q i_move) ≤ 2 := by
      have hcard_compl : Fintype.card {i : ι // i ≠ i_fix} = 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hι]
      rw [← hcard_compl]
      exact Fintype.card_le_of_injective
        (fun u : MulAction.orbit Q i_move ↦ (⟨u.1, horb_avoid u⟩ : {i : ι // i ≠ i_fix}))
        (fun u v h ↦ Subtype.ext (congr_arg (fun w : {i : ι // i ≠ i_fix} ↦ w.1) h))
    have horb_ge2 : 2 ≤ Fintype.card (MulAction.orbit Q i_move) := by
      let u1 : MulAction.orbit Q i_move := ⟨i_move, ⟨1, one_smul _ _⟩⟩
      let u2 : MulAction.orbit Q i_move := ⟨q₀ • i_move, ⟨q₀, rfl⟩⟩
      have h12 : u1 ≠ u2 := fun h ↦ hi_move (congr_arg Subtype.val h).symm
      have hpair : ({u1, u2} : Finset _).card = 2 := Finset.card_pair h12
      rw [← hpair]
      exact Finset.card_le_univ _
    have horb_eq2 : Fintype.card (MulAction.orbit Q i_move) = 2 := le_antisymm horb_le2 horb_ge2
    have hm := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q i_move
    rw [horb_eq2, hQ] at hm
    have hstab_eq2 : Fintype.card (MulAction.stabilizer Q i_move) = 2 := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨u, hu_ord⟩ :=
      exists_prime_orderOf_dvd_card 2 (by rw [hstab_eq2] : 2 ∣ Fintype.card _)
    let z : Q := u.1
    have hz1 : z ≠ 1 := fun h1 ↦ by
      have hu1 : u = 1 := Subtype.ext h1
      rw [hu1, orderOf_one] at hu_ord; omega
    have hz2 : z ^ 2 = 1 := congr_arg Subtype.val (hu_ord ▸ pow_orderOf_eq_one u)
    have hz_fix_imove : z • i_move = i_move := u.2
    let S := MulAction.stabilizer Q i_move
    have hS_idx : S.index = 2 := by
      have hmul := S.card_mul_index
      rw [Nat.card_eq_fintype_card, hstab_eq2, Nat.card_eq_fintype_card, hQ] at hmul; omega
    have hS_norm : S.Normal := Subgroup.normal_of_index_eq_two hS_idx
    have hz_fix_orb : ∀ x ∈ MulAction.orbit Q i_move, z • x = x := by
      rintro _ ⟨g, rfl⟩
      have hconj : g⁻¹ * z * g ∈ S := by
        simpa [inv_inv] using hS_norm.conj_mem z u.2 g⁻¹
      have hfix' : (g⁻¹ * z * g) • i_move = i_move := hconj
      calc z • (g • i_move) = g • ((g⁻¹ * z * g) • i_move) := by simp [mul_smul]
        _ = g • i_move := by rw [hfix']
    have huniv_compl : (Finset.univ.filter fun i : ι ↦ i ∈ MulAction.orbit Q i_move) =
        Finset.univ.erase i_fix := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · exact Finset.mem_erase.mpr
          ⟨horb_avoid ⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i_fix), Finset.card_univ, hι]
        have hcard_f : (Finset.univ.filter fun i : ι ↦ i ∈ MulAction.orbit Q i_move).card =
            Fintype.card (MulAction.orbit Q i_move) := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
              invFun := fun w ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [hcard_f, horb_eq2]
    have hz_fix_opt : ∀ y : Option ι, z • y = y := by
      rintro (_ | i)
      · rfl
      · change some (z • i) = some i
        congr 1
        by_cases hif : i = i_fix
        · subst hif; exact hi_fix z
        · have hmem_er : i ∈ Finset.univ.erase i_fix :=
            Finset.mem_erase.mpr ⟨hif, Finset.mem_univ i⟩
          rw [← huniv_compl] at hmem_er
          exact hz_fix_orb i (Finset.mem_filter.mp hmem_er).2
    rw [MulAction.hasNonidTransversal_iff_option (by rw [hι, hQ])]
    exact hasActionTransversal_card_four_of_involution_fix hQ
      (by rw [Fintype.card_option, hι]) hz1 hz2 hz_fix_opt

private lemma hasNonidTransversal_of_prime_pow_two_eq :
    ∀ a : ℕ, ∀ (Q : Type*) (α : Type*) [Group Q] [Fintype Q] [MulAction Q α] [Fintype α],
      Fintype.card Q = 2 ^ a → Fintype.card α = 2 ^ a - 1 →
      MulAction.HasNonidTransversal Q α := by
  intro a Q α _ _ _ _ hQ hα
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | ha3
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hα)
    exact MulAction.hasNonidTransversal_of_isEmpty
  · have htriv : ∀ (q : Q) (x : α), q • x = x := by
      have h1 : Fintype.card α = 1 := by simpa using hα
      have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp h1.le
      exact fun _ _ ↦ Subsingleton.elim _ _
    exact MulAction.hasNonidTransversal_of_trivial htriv (by rw [hα, hQ])
  · exact hasNonidTransversal_card_four_three (by simpa using hQ) (by simpa using hα)
  · rw [MulAction.hasNonidTransversal_iff_option (by rw [hα, hQ])]
    have hge8 : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3
    have hopt_card : Fintype.card (Option α) = 2 ^ a := by
      rw [Fintype.card_option, hα]
      omega
    have hnot_tr : ¬ IsPretransitive Q (Option α) := by
      intro htr
      have hα_pos : 0 < Fintype.card α := by omega
      obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hα_pos
      obtain ⟨q, hq⟩ := exists_smul_eq Q (none : Option α) (some x₀)
      exact nomatch hq
    exact hasActionTransversal_of_prime_pow_two_of_not_trans ha3 hQ hopt_card (Or.inr hnot_tr)

/-- **Drisko's `2`-group action transversal theorem**: if a finite group `Q` of order `2 ^ a` acts
on a finite type `ι` of cardinality `Fintype.card ι ≤ 2 ^ a - 1`, then the action admits a
non-identity action transversal `ι ↪ {q : Q // q ≠ 1}`. -/
theorem hasNonidTransversal_of_prime_pow_two {Q ι : Type*} [Group Q] [Fintype Q]
    [MulAction Q ι] [Fintype ι] {a : ℕ}
    (hQ : Fintype.card Q = 2 ^ a) (hι : Fintype.card ι ≤ 2 ^ a - 1) :
    MulAction.HasNonidTransversal Q ι :=
  MulAction.hasNonidTransversal_of_le_of_eq
    (fun α _ _ hα ↦ hasNonidTransversal_of_prime_pow_two_eq a Q α hQ hα) hι

/-- **Drisko's `2`-group action transversal bijection (exact size)**: when `Fintype.card Q = 2 ^ a`
and `Fintype.card ι = 2 ^ a - 1`, there exists a bijection `f : ι ≃ {q : Q // q ≠ 1}` such that
`i ↦ (f i : Q) • i` is bijective on `ι`. -/
theorem exists_equiv_nonid_bijective_smul_of_prime_pow_two {Q ι : Type*} [Group Q] [Fintype Q]
    [MulAction Q ι] [Fintype ι] {a : ℕ}
    (hQ : Fintype.card Q = 2 ^ a) (hι : Fintype.card ι = 2 ^ a - 1) :
    ∃ f : ι ≃ {q : Q // q ≠ 1}, Function.Bijective (fun i ↦ (f i : Q) • i) :=
  (MulAction.hasNonidTransversal_iff_exists_equiv (by rw [hι, hQ])).mp
    (MulAction.hasNonidTransversal_of_prime_pow_two hQ hι.le)

/-- Concrete `[Nontrivial]` witness for non-cyclic `2`-groups: the Klein four-group
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` acting non-trivially on `Fin 3` (swapping `0`
and `1` via the first factor) admits a non-identity action transversal. -/
theorem hasNonidTransversal_kleinFour_fin_three :
    Nontrivial (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      @MulAction.HasNonidTransversal (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (Fin 3) _
        { smul := fun q i ↦
            if Multiplicative.toAdd q.1 = 0 then i
            else if i = 0 then 1 else if i = 1 then 0 else 2
          one_smul := by decide
          mul_smul := by decide } := by
  refine ⟨(_root_.IsPGroup.witness_prod_two_two).1,
    (_root_.IsPGroup.witness_prod_two_two).2.2.1, ?_⟩
  let act : MulAction (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (Fin 3) :=
    { smul := fun q i ↦
        if Multiplicative.toAdd q.1 = 0 then i
        else if i = 0 then 1 else if i = 1 then 0 else 2
      one_smul := by decide
      mul_smul := by decide }
  exact @hasNonidTransversal_of_prime_pow_two _ (Fin 3) _ _ act _ 2 (by decide) (by decide)

end TwoGroupInduction

end PaperLib.MulAction
