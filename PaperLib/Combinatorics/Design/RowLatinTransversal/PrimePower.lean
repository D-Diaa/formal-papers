/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.RowLatinTransversal.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.Combinatorics.Design.RowLatinTransversal.BlockLift
import PaperLib.Combinatorics.Design.RowLatinTransversal.TwoGroup

/-!
# Drisko's Prime-Power Group-Action Transversal Theorems

This module proves Drisko's (under standard Lean axioms) prime-power group-action transversal
theorems across *all* primes `p` (`|Q| = p ^ a`, `|ι| ≤ p ^ a - 1`) — combining the odd-prime-power
central block-lifting induction, the direct cyclic `p`-group induction, and the finite `2`-group
theorem from `PaperLib.Combinatorics.Design.RowLatinTransversal.TwoGroup` — together with the
unconditional quotient coset-representative corollary for actions factoring through a normal
subgroup of prime-power index.

## Main declarations

- `PaperLib.MulAction.hasNonidTransversal_of_prime_pow_odd`,
  `PaperLib.MulAction.exists_equiv_nonid_bijective_smul_of_prime_pow_odd`: odd prime-power action
  transversal and exact-size bijection (`|Q| = p ^ a`, `Odd p`).
- `PaperLib.MulAction.hasNonidTransversal_of_isCyclic_prime_pow`,
  `PaperLib.MulAction.exists_equiv_nonid_bijective_smul_of_isCyclic_prime_pow`: cyclic `p`-group
  action transversal and exact-size bijection across all primes `p`.
- `PaperLib.MulAction.hasNonidTransversal_of_prime_pow`,
  `PaperLib.MulAction.exists_equiv_nonid_bijective_smul_of_prime_pow`: Drisko's unconditional
  prime-power action transversal theorem and exact-size bijection for *every* prime `p` and *every*
  finite group `Q` of order `p ^ a`.
- `PaperLib.Subgroup.exists_distinct_cosets_bijective_smul_of_prime_pow`: unconditional quotient
  coset-representative transversal corollary when a normal subgroup `E ◁ G` of prime-power index
  `E.index = p ^ a` acts trivially on `ι`.
-/

public section

namespace PaperLib

section PrimePowerProof

open scoped Pointwise

private lemma card_sdiff_fixed_eq_mul_pred {p a n m : ℕ} (hp : p.Prime)
    (hsum : m + (p - 1) = n) (hn : n = p ^ (a + 1) - 1) :
    m = p * (p ^ a - 1) := by
  have hpow : p ^ (a + 1) = p * p ^ a := pow_succ' p a
  have hpos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  have hp1 : 1 ≤ p := hp.pos
  have hsplit : p * p ^ a - 1 = p * (p ^ a - 1) + (p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have hle1 : p ≤ p * p ^ a := Nat.le_mul_of_pos_right p hpos
    omega
  rw [hn, hpow, hsplit] at hsum
  omega

private lemma hasNonidTransversal_of_prime_pow_odd_eq.{u} {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∀ a : ℕ, ∀ (Q : Type u) (α : Type) [Group Q] [Fintype Q] [MulAction Q α] [Fintype α],
      Fintype.card Q = p ^ a → Fintype.card α = p ^ a - 1 →
      MulAction.HasNonidTransversal Q α := by
  intro a
  induction a with
  | zero =>
    intro Q α _ _ _ _ _ hα
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hα)
    exact MulAction.hasNonidTransversal_of_isEmpty
  | succ a ih =>
    classical
    intro Q α _ _ _ _ hQ hα
    obtain ⟨z, hz_center, hz_ord⟩ := MulAction.exists_central_order_eq_prime hp hQ
    let Z := Subgroup.zpowers z
    have : Z.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz_center)
    have hZcard : Fintype.card Z = p := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hz_ord]
    have hQbar_card : Fintype.card (Q ⧸ Z) = p ^ a := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        hQ, hZcard, pow_succ] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.pos hmul.symm
    have hfix_ge := MulAction.pGroup_fixedPoints_card_ge_pred hp hQ hα
    obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq hfix_ge
    have hB₀_fix : ∀ x ∈ B₀, ∀ q : Q, q • x = x :=
      fun x hx ↦ (Finset.mem_filter.mp (hB₀_sub hx)).2
    let α' := {x : α // x ∉ B₀}
    have hα'_card : Fintype.card α' = p * (p ^ a - 1) := by
      have h1 : Fintype.card α' + (p - 1) = Fintype.card α := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, ← hB₀_card]
        exact Nat.sub_add_cancel (Finset.card_le_univ B₀)
      exact card_sdiff_fixed_eq_mul_pred hp h1 hα
    have hQ_α' : ∀ (q : Q) (x : α), x ∉ B₀ → q • x ∉ B₀ := fun q x hx hmem ↦ by
      have hfix := hB₀_fix (q • x) hmem q⁻¹
      rw [inv_smul_smul] at hfix
      exact hx (hfix ▸ hmem)
    let Fset : Finset α' := Finset.univ.filter fun x ↦ z • x.1 = x.1
    let Uset : Finset α' := Finset.univ.filter fun x ↦ z • x.1 ≠ x.1
    have hFU_disj : Disjoint Fset Uset := Finset.disjoint_left.mpr fun x hxF hxU ↦
      (Finset.mem_filter.mp hxU).2 (Finset.mem_filter.mp hxF).2
    have hFU_union : Fset ∪ Uset = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fset,
        Uset]
      exact eq_or_ne (z • x.1) x.1
    have hz_comm : ∀ q : Q, Commute z q := fun q ↦ (Subgroup.mem_center_iff.mp hz_center q).symm
    have hz_mod : ∀ k : ℕ, z ^ (k % p) = z ^ k := fun k ↦ by rw [← hz_ord, pow_mod_orderOf]
    let orbOf : α' → Finset α := fun x ↦ Finset.univ.image (fun t : Fin p ↦ (z ^ t.val) • x.1)
    have horb_inv : ∀ (q : Q) (x : α'),
        q • orbOf x = Finset.univ.image (fun t : Fin p ↦ (z ^ t.val) • (q • x.1)) := by
      intro q x
      ext y
      simp only [Finset.mem_smul_finset, Finset.mem_image, Finset.mem_univ, true_and, orbOf]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, by rw [← mul_smul, ← mul_smul, ((hz_comm q).pow_left t.val).eq]⟩
      · rintro ⟨t, rfl⟩
        refine ⟨(z ^ t.val) • x.1, ⟨t, rfl⟩, ?_⟩
        rw [← mul_smul, ← mul_smul, ((hz_comm q).pow_left t.val).eq]
    have horb_card : ∀ x ∈ Uset, (orbOf x).card = p := by
      intro x hx
      have hne : z • x.1 ≠ x.1 := (Finset.mem_filter.mp hx).2
      have hinj_aux : ∀ t₁ t₂ : Fin p, t₁.val ≤ t₂.val →
          (z ^ t₁.val) • x.1 = (z ^ t₂.val) • x.1 → t₁ = t₂ := by
        intro t₁ t₂ hle h12
        have hdiff : (z ^ (t₂.val - t₁.val)) • x.1 = x.1 := by
          have hpow : t₂.val = t₁.val + (t₂.val - t₁.val) := (Nat.add_sub_of_le hle).symm
          rw [hpow, pow_add, mul_smul] at h12
          exact MulAction.injective (z ^ t₁.val) h12.symm
        by_contra htne
        have hpos : 0 < t₂.val - t₁.val :=
          Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Fin.val_ne_of_ne htne))
        have hlt : t₂.val - t₁.val < p := lt_of_le_of_lt (Nat.sub_le _ _) t₂.isLt
        let d := t₂.val - t₁.val
        have hcop : Nat.Coprime d p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
        have huv : (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p = 1 := by
          have h1 := Nat.gcd_eq_gcd_ab d p
          rw [hcop.gcd_eq_one, Nat.cast_one] at h1
          exact h1.symm
        apply hne
        have hpowz : (z ^ (1 : ℤ)) • x.1 = x.1 := by
          rw [← huv, zpow_add, zpow_mul, zpow_mul, mul_smul]
          have hz_a : (z ^ (d : ℤ)) • x.1 = x.1 := by simpa [d] using hdiff
          have hz_p : z ^ (p : ℤ) = 1 := by rw [zpow_natCast, ← hz_ord, pow_orderOf_eq_one]
          have hz_a' : ∀ u : ℤ, ((z ^ (d : ℤ)) ^ u) • x.1 = x.1 := by
            intro u
            induction u using Int.induction_on with
            | zero => simp
            | succ k ihk => rw [zpow_add, zpow_one, mul_smul, hz_a, ihk]
            | pred k ihk =>
              have hi : (z ^ (d : ℤ))⁻¹ • x.1 = x.1 := by
                calc (z ^ (d : ℤ))⁻¹ • x.1
                    = (z ^ (d : ℤ))⁻¹ • ((z ^ (d : ℤ)) • x.1) := by rw [hz_a]
                  _ = x.1 := inv_smul_smul _ x.1
              rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hi, ihk]
          rw [hz_p, one_zpow, one_smul]
          exact hz_a' _
        simpa using hpowz
      have hinj : Function.Injective (fun t : Fin p ↦ (z ^ t.val) • x.1) := fun t₁ t₂ h12 ↦ by
        rcases le_total t₁.val t₂.val with h | h
        · exact hinj_aux t₁ t₂ h h12
        · exact (hinj_aux t₂ t₁ h h12.symm).symm
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have horb_disj_or_eq : ∀ x₁ x₂ : α', x₁ ∈ Uset → x₂ ∈ Uset →
        (orbOf x₁ = orbOf x₂ ∨ Disjoint (orbOf x₁) (orbOf x₂)) := by
      intro x₁ x₂ _ _
      by_cases hdisj : Disjoint (orbOf x₁) (orbOf x₂)
      · exact Or.inr hdisj
      · left
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨y, hy₁, hy₂⟩ := hdisj
        obtain ⟨t₁, -, ht₁⟩ := Finset.mem_image.mp hy₁
        obtain ⟨t₂, -, ht₂⟩ := Finset.mem_image.mp hy₂
        have hstep : ∀ a b : α', (∃ t : Fin p, (z ^ t.val) • a.1 = b.1) →
            orbOf a ⊆ orbOf b := by
          rintro a b ⟨t, htab⟩ w hw
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hw
          have hba : (z ^ (p - t.val)) • b.1 = a.1 := by
            rw [← htab, ← mul_smul, ← pow_add, Nat.sub_add_cancel t.isLt.le, ← hz_ord,
              pow_orderOf_eq_one, one_smul]
          rw [← hba, ← mul_smul, ← pow_add, ← hz_mod]
          exact Finset.mem_image.mpr ⟨⟨(s.val + (p - t.val)) % p, Nat.mod_lt _ hp.pos⟩,
            Finset.mem_univ _, rfl⟩
        have hsub2 : orbOf x₂ ⊆ orbOf x₁ := by
          have h1 : (z ^ t₁.val) • x₁.1 = (z ^ t₂.val) • x₂.1 := ht₁.trans ht₂.symm
          have h2 : x₁.1 = (z ^ (p - t₁.val + t₂.val)) • x₂.1 := by
            calc x₁.1 = (z ^ (p - t₁.val)) • ((z ^ t₁.val) • x₁.1) := by
                  rw [← mul_smul, ← pow_add, Nat.sub_add_cancel t₁.isLt.le, ← hz_ord,
                    pow_orderOf_eq_one, one_smul]
              _ = (z ^ (p - t₁.val)) • ((z ^ t₂.val) • x₂.1) := by rw [h1]
              _ = (z ^ (p - t₁.val + t₂.val)) • x₂.1 := by rw [← mul_smul, ← pow_add]
          rw [← hz_mod] at h2
          exact hstep x₂ x₁ ⟨⟨(p - t₁.val + t₂.val) % p, Nat.mod_lt _ hp.pos⟩, h2.symm⟩
        have hsub1 : orbOf x₁ ⊆ orbOf x₂ := by
          have h1 : (z ^ t₂.val) • x₂.1 = (z ^ t₁.val) • x₁.1 := ht₂.trans ht₁.symm
          have h2 : x₂.1 = (z ^ (p - t₂.val + t₁.val)) • x₁.1 := by
            calc x₂.1 = (z ^ (p - t₂.val)) • ((z ^ t₂.val) • x₂.1) := by
                  rw [← mul_smul, ← pow_add, Nat.sub_add_cancel t₂.isLt.le, ← hz_ord,
                    pow_orderOf_eq_one, one_smul]
              _ = (z ^ (p - t₂.val)) • ((z ^ t₁.val) • x₁.1) := by rw [h1]
              _ = (z ^ (p - t₂.val + t₁.val)) • x₁.1 := by rw [← mul_smul, ← pow_add]
          rw [← hz_mod] at h2
          exact hstep x₁ x₂ ⟨⟨(p - t₂.val + t₁.val) % p, Nat.mod_lt _ hp.pos⟩, h2.symm⟩
        exact Finset.Subset.antisymm hsub1 hsub2
    let BU : Finset (Finset α) := Uset.image orbOf
    have hBU_card : ∀ b ∈ BU, b.card = p := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact horb_card x hx
    have hBU_disj : (BU : Set (Finset α)).PairwiseDisjoint id := by
      intro b₁ hb₁ b₂ hb₂ hne
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hb₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hb₂
      exact (horb_disj_or_eq x₁ x₂ hx₁ hx₂).resolve_left hne
    have hBU_supp : BU.biUnion id = Uset.map (Function.Embedding.subtype _) := by
      ext y
      rw [Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨b, hb, hy⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
        have hz_in : ∀ k : ℕ, (z ^ k) • x.1 ∉ B₀ := fun k ↦ by
          induction k with
          | zero => simpa using x.2
          | succ k ih => rw [pow_succ', mul_smul]; exact hQ_α' z _ ih
        refine ⟨⟨(z ^ t.val) • x.1, hz_in t.val⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix ↦ ?_⟩, rfl⟩
        apply (Finset.mem_filter.mp hx).2
        have hcomm : z • ((z ^ t.val) • x.1) = (z ^ t.val) • (z • x.1) := by
          rw [← mul_smul, ← mul_smul, ← pow_succ', ← pow_succ]
        rw [hcomm] at hfix
        exact MulAction.injective (z ^ t.val) hfix
      · rintro ⟨x, hx, rfl⟩
        exact ⟨orbOf x, Finset.mem_image_of_mem _ hx,
          Finset.mem_image.mpr ⟨⟨0, hp.pos⟩, Finset.mem_univ _, by simp⟩⟩
    have hU_dvd : p ∣ Uset.card := by
      have hcard_eq : Uset.card = (Uset.map (Function.Embedding.subtype _)).card :=
        (Finset.card_map _).symm
      rw [hcard_eq, ← hBU_supp, Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne ↦ hBU_disj hb₁ hb₂ hne)]
      exact Finset.dvd_sum fun b hb ↦ (hBU_card b hb).symm ▸ dvd_refl p
    have hF_dvd : p ∣ Fset.card := by
      have hsum : Fset.card + Uset.card = Fintype.card α' := by
        rw [← Finset.card_union_of_disjoint hFU_disj, hFU_union, Finset.card_univ]
      exact (Nat.dvd_add_left hU_dvd).mp (hsum ▸ hα'_card ▸ dvd_mul_right p _)
    let instF : MulAction Q Fset :=
      { smul := fun q x ↦ ⟨⟨q • x.1.1, hQ_α' q x.1.1 x.1.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change z • (q • x.1.1) = q • x.1.1
            rw [← mul_smul, (hz_comm q).eq, mul_smul, (Finset.mem_filter.mp x.2).2]⟩⟩
        one_smul := fun x ↦ Subtype.ext (Subtype.ext (one_smul Q x.1.1))
        mul_smul := fun q₁ q₂ x ↦ Subtype.ext (Subtype.ext (mul_smul q₁ q₂ x.1.1)) }
    have hF_card : @Fintype.card Fset inferInstance = Fset.card := Fintype.card_coe Fset
    obtain ⟨BF_sub, hBF_card, hBF_disj, hBF_union, hBF_inv⟩ :=
      @MulAction.exists_invariant_p_blocks_of_dvd Q Fset _ inferInstance instF inferInstance
        inferInstance p (a + 1) hp hQ (hF_card.symm ▸ hF_dvd)
    let embF : Fset ↪ α := ⟨fun x ↦ x.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
    let BF : Finset (Finset α) := BF_sub.image (fun s ↦ s.map embF)
    have hBF_card' : ∀ b ∈ BF, b.card = p := by
      intro b hb
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.card_map, hBF_card s hs]
    have hBF_disj' : (BF : Set (Finset α)).PairwiseDisjoint id := by
      intro b₁ hb₁ b₂ hb₂ hne
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hb₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hb₂
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨y₂, hy₂, hy_eq⟩ := Finset.mem_map.mp hx₂
      have hy : y₁ = y₂ := embF.injective hy_eq.symm
      subst hy
      have hs_eq : s₁ = s₂ := by
        by_contra hsne
        exact Finset.disjoint_left.mp (hBF_disj hs₁ hs₂ hsne) hy₁ hy₂
      rw [hs_eq]
    have hBF_supp : BF.biUnion id = Fset.map (Function.Embedding.subtype _) := by
      ext y
      rw [Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨b, hb, hy⟩
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx_mem : (⟨x, hx⟩ : Fset) ∈ BF_sub.biUnion id := by
          rw [hBF_union]; exact Finset.mem_univ _
        obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx_mem
        exact ⟨s.map embF, Finset.mem_image_of_mem _ hs,
          Finset.mem_map.mpr ⟨⟨x, hx⟩, hxs, rfl⟩⟩
    let J : Finset (Finset α) := BU ∪ BF
    have hJ_card : ∀ b ∈ J, b.card = p := by
      intro b hb
      rcases Finset.mem_union.mp hb with hbU | hbF
      · exact hBU_card b hbU
      · exact hBF_card' b hbF
    have hJ_disj : (J : Set (Finset α)).PairwiseDisjoint id := by
      intro b₁ hb₁ b₂ hb₂ hne
      rcases Finset.mem_union.mp hb₁ with hb₁U | hb₁F <;>
        rcases Finset.mem_union.mp hb₂ with hb₂U | hb₂F
      · exact hBU_disj hb₁U hb₂U hne
      · refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
        have hyU : y ∈ Uset.map (Function.Embedding.subtype _) :=
          hBU_supp ▸ Finset.mem_biUnion.mpr ⟨b₁, hb₁U, hy₁⟩
        have hyF : y ∈ Fset.map (Function.Embedding.subtype _) :=
          hBF_supp ▸ Finset.mem_biUnion.mpr ⟨b₂, hb₂F, hy₂⟩
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hyU
        obtain ⟨x₂, hx₂, hx_eq⟩ := Finset.mem_map.mp hyF
        exact Finset.disjoint_left.mp hFU_disj hx₂ (Subtype.ext hx_eq.symm ▸ hx₁)
      · refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
        have hyF : y ∈ Fset.map (Function.Embedding.subtype _) :=
          hBF_supp ▸ Finset.mem_biUnion.mpr ⟨b₁, hb₁F, hy₁⟩
        have hyU : y ∈ Uset.map (Function.Embedding.subtype _) :=
          hBU_supp ▸ Finset.mem_biUnion.mpr ⟨b₂, hb₂U, hy₂⟩
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hyF
        obtain ⟨x₂, hx₂, hx_eq⟩ := Finset.mem_map.mp hyU
        exact Finset.disjoint_left.mp hFU_disj hx₁ (Subtype.ext hx_eq ▸ hx₂)
      · exact hBF_disj' hb₁F hb₂F hne
    have hJ_supp : J.biUnion id = Finset.univ \ B₀ := by
      ext y
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_union, J, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, hbU | hbF, hyb⟩
        · have hyU : y ∈ Uset.map (Function.Embedding.subtype _) :=
            hBU_supp ▸ Finset.mem_biUnion.mpr ⟨b, hbU, hyb⟩
          obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hyU
          exact x.2
        · have hyF : y ∈ Fset.map (Function.Embedding.subtype _) :=
            hBF_supp ▸ Finset.mem_biUnion.mpr ⟨b, hbF, hyb⟩
          obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hyF
          exact x.2
      · intro hyB₀
        have hy_union : (⟨y, hyB₀⟩ : α') ∈ Fset ∪ Uset := hFU_union ▸ Finset.mem_univ _
        rcases Finset.mem_union.mp hy_union with hyF | hyU
        · have hy_supp : y ∈ BF.biUnion id :=
            hBF_supp ▸ Finset.mem_map.mpr ⟨⟨y, hyB₀⟩, hyF, rfl⟩
          obtain ⟨b, hbF, hyb⟩ := Finset.mem_biUnion.mp hy_supp
          exact ⟨b, Or.inr hbF, hyb⟩
        · have hy_supp : y ∈ BU.biUnion id :=
            hBU_supp ▸ Finset.mem_map.mpr ⟨⟨y, hyB₀⟩, hyU, rfl⟩
          obtain ⟨b, hbU, hyb⟩ := Finset.mem_biUnion.mp hy_supp
          exact ⟨b, Or.inl hbU, hyb⟩
    have hJ_inv : ∀ (q : Q) (b : Finset α), b ∈ J → q • b ∈ J := by
      intro q b hb
      rcases Finset.mem_union.mp hb with hbU | hbF
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hbU
        rw [horb_inv q x]
        refine Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨q • x.1, hQ_α' q x.1 x.2⟩, ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix ↦ ?_⟩
        apply (Finset.mem_filter.mp hx).2
        change z • (q • x.1) = q • x.1 at hfix
        rw [← mul_smul, (hz_comm q).eq, mul_smul] at hfix
        exact MulAction.injective q hfix
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hbF
        have hsmul_eq : q • s.map embF = (@SMul.smul Q (Finset Fset) _ q s).map embF := by
          ext y
          simp only [Finset.mem_smul_finset, Finset.mem_map]
          constructor
          · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
            exact ⟨@SMul.smul Q Fset instF.toSMul q x,
              Finset.mem_smul_finset.mpr ⟨x, hxs, rfl⟩, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_smul_finset.mp hx
            exact ⟨embF x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
        rw [hsmul_eq]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hBF_inv q s hs, rfl⟩)
    have hJ_zfix : ∀ b ∈ J, z • b = b := by
      intro b hb
      rcases Finset.mem_union.mp hb with hbU | hbF
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hbU
        ext y
        simp only [Finset.mem_smul_finset, Finset.mem_image, Finset.mem_univ, true_and, orbOf]
        constructor
        · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
          refine ⟨⟨(t.val + 1) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
          change (z ^ ((t.val + 1) % p)) • x.1 = z • (z ^ t.val) • x.1
          rw [hz_mod, pow_succ', mul_smul]
        · rintro ⟨t, rfl⟩
          refine ⟨(z ^ ((p - 1 + t.val) % p)) • x.1,
            ⟨⟨(p - 1 + t.val) % p, Nat.mod_lt _ hp.pos⟩, rfl⟩, ?_⟩
          rw [hz_mod, ← mul_smul, ← pow_succ']
          have h1 : p - 1 + t.val + 1 = p + t.val := by
            have := hp.pos
            omega
          have hz_pow : z ^ p = 1 := by rw [← hz_ord, pow_orderOf_eq_one]
          rw [h1, pow_add, hz_pow, one_mul]
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hbF
        ext y
        simp only [Finset.mem_smul_finset, Finset.mem_map]
        constructor
        · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
          exact ⟨x, hxs, (Finset.mem_filter.mp x.2).2.symm⟩
        · rintro ⟨x, hxs, rfl⟩
          exact ⟨embF x, ⟨x, hxs, rfl⟩, (Finset.mem_filter.mp x.2).2⟩
    have hJ_card_eq : Fintype.card J = p ^ a - 1 := by
      have hsum_card : (Finset.univ \ B₀ : Finset α).card = J.card * p := by
        rw [← hJ_supp, Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne ↦ hJ_disj hb₁ hb₂ hne)]
        calc ∑ b ∈ J, (id b).card = ∑ _ ∈ J, p := Finset.sum_congr rfl fun b hb ↦ hJ_card b hb
          _ = J.card * p := by simp
      have hdiff_card : (Finset.univ \ B₀ : Finset α).card = p * (p ^ a - 1) := by
        have hsdiff : (Finset.univ \ B₀ : Finset α).card = Fintype.card α' := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe,
            Finset.card_sdiff_of_subset (Finset.subset_univ B₀), Finset.card_univ]
        rw [hsdiff, hα'_card]
      rw [hdiff_card, mul_comm p _] at hsum_card
      rw [Fintype.card_coe]
      exact Nat.eq_of_mul_eq_mul_right hp.pos hsum_card.symm
    refine MulAction.hasNonidTransversal_of_block_lift hz_ord B₀ hB₀_card hB₀_fix J hJ_disj
      hJ_supp hJ_inv hJ_zfix ?_ ?_
    · intro instQbarJ _
      exact ih (Q ⧸ Z) J hQbar_card hJ_card_eq
    · intro b hb r
      rcases Finset.mem_union.mp hb with hbU | hbF
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hbU
        exact MulAction.exists_lift_free_orbit_odd hp hodd hz_ord (orbOf x) x.1 rfl
          (horb_card x hx) r
      · refine MulAction.exists_lift_fixed_block hz_ord b (hJ_card b hb) (fun y hy ↦ ?_) r
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hbF
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.mem_filter.mp x.2).2

private lemma hasNonidTransversal_of_isCyclic_prime_pow_eq.{u} {p : ℕ} (hp : p.Prime) :
    ∀ a : ℕ, ∀ (Q : Type u) (α : Type) [Group Q] [Fintype Q] [IsCyclic Q] [MulAction Q α]
      [Fintype α],
      Fintype.card Q = p ^ a → Fintype.card α = p ^ a - 1 →
      MulAction.HasNonidTransversal Q α := by
  intro a
  induction a with
  | zero =>
    intro Q α _ _ _ _ _ _ hα
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hα)
    exact MulAction.hasNonidTransversal_of_isEmpty
  | succ a ih =>
    classical
    intro Q α _ _ _ _ _ hQ hα
    obtain ⟨z, hz_center, hz_ord⟩ := MulAction.exists_central_order_eq_prime hp hQ
    let Z := Subgroup.zpowers z
    have : Z.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz_center)
    have hZcard : Fintype.card Z = p := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hz_ord]
    have hQbar_card : Fintype.card (Q ⧸ Z) = p ^ a := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        hQ, hZcard, pow_succ] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.pos hmul.symm
    have hfix_ge := MulAction.pGroup_fixedPoints_card_ge_pred hp hQ hα
    obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq hfix_ge
    have hB₀_fix : ∀ x ∈ B₀, ∀ q : Q, q • x = x :=
      fun x hx ↦ (Finset.mem_filter.mp (hB₀_sub hx)).2
    have hz_fix_all : ∀ x : α, z • x = x := by
      intro x
      have horb_lt : Fintype.card (MulAction.orbit Q x) < p ^ (a + 1) := by
        have hle : Fintype.card (MulAction.orbit Q x) ≤ Fintype.card α :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        rw [hα] at hle
        exact lt_of_le_of_lt hle (Nat.sub_lt (pow_pos hp.pos _) Nat.one_pos)
      have hmul_orb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q x
      rw [hQ] at hmul_orb
      have hstab_ne1 : Fintype.card (MulAction.stabilizer Q x) ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hmul_orb
        omega
      have hdvd_Q : Fintype.card (MulAction.stabilizer Q x) ∣ p ^ (a + 1) :=
        ⟨Fintype.card (MulAction.orbit Q x), by rw [← hmul_orb, mul_comm]⟩
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd_Q
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hstab_ne1 (by rw [hk, h0, pow_zero])
      have hp_dvd : p ∣ Nat.card (MulAction.stabilizer Q x) := by
        rw [Nat.card_eq_fintype_card, hk, ← Nat.sub_add_cancel hk_pos, pow_succ]
        exact dvd_mul_left p _
      have hZ_le : Z ≤ MulAction.stabilizer Q x := by
        rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, hz_ord]
        exact hp_dvd
      exact hZ_le (Subgroup.mem_zpowers z)
    let α' := {x : α // x ∉ B₀}
    have hα'_card : Fintype.card α' = p * (p ^ a - 1) := by
      have h1 : Fintype.card α' + (p - 1) = Fintype.card α := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, ← hB₀_card]
        exact Nat.sub_add_cancel (Finset.card_le_univ B₀)
      exact card_sdiff_fixed_eq_mul_pred hp h1 hα
    have hQ_α' : ∀ (q : Q) (x : α), x ∉ B₀ → q • x ∉ B₀ := fun q x hx hmem ↦ by
      have hfix := hB₀_fix (q • x) hmem q⁻¹
      rw [inv_smul_smul] at hfix
      exact hx (hfix ▸ hmem)
    let instα' : MulAction Q α' :=
      { smul := fun q x ↦ ⟨q • x.1, hQ_α' q x.1 x.2⟩
        one_smul := fun x ↦ Subtype.ext (one_smul Q x.1)
        mul_smul := fun q₁ q₂ x ↦ Subtype.ext (mul_smul q₁ q₂ x.1) }
    obtain ⟨J_sub, hJ_card, hJ_disj, hJ_union, hJ_inv⟩ :=
      @MulAction.exists_invariant_p_blocks_of_dvd Q α' _ inferInstance instα' inferInstance
        inferInstance p (a + 1) hp hQ (hα'_card ▸ dvd_mul_right p _)
    let emb : α' ↪ α := Function.Embedding.subtype _
    let J : Finset (Finset α) := J_sub.image (fun s ↦ s.map emb)
    have hJ_card' : ∀ b ∈ J, b.card = p := by
      intro b hb
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.card_map, hJ_card s hs]
    have hJ_disj' : (J : Set (Finset α)).PairwiseDisjoint id := by
      intro b₁ hb₁ b₂ hb₂ hne
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hb₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hb₂
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨y₂, hy₂, hy_eq⟩ := Finset.mem_map.mp hx₂
      have hy : y₁ = y₂ := emb.injective hy_eq.symm
      subst hy
      have hs_eq : s₁ = s₂ := by
        by_contra hsne
        exact Finset.disjoint_left.mp (hJ_disj hs₁ hs₂ hsne) hy₁ hy₂
      rw [hs_eq]
    have hJ_supp : J.biUnion id = Finset.univ \ B₀ := by
      ext y
      rw [Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro ⟨b, hb, hy⟩
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨Finset.mem_univ _, x.2⟩
      · rintro ⟨-, hy⟩
        have hy_sub : (⟨y, hy⟩ : α') ∈ J_sub.biUnion id := by
          rw [hJ_union]; exact Finset.mem_univ _
        obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hy_sub
        exact ⟨s.map emb, Finset.mem_image_of_mem _ hs,
          Finset.mem_map.mpr ⟨⟨y, hy⟩, hxs, rfl⟩⟩
    have hJ_inv' : ∀ (q : Q) (b : Finset α), b ∈ J → q • b ∈ J := by
      intro q b hb
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
      have hsmul_eq : q • s.map emb = (@SMul.smul Q (Finset α') _ q s).map emb := by
        ext y
        simp only [Finset.mem_smul_finset, Finset.mem_map]
        constructor
        · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
          exact ⟨@SMul.smul Q α' instα'.toSMul q x,
            Finset.mem_smul_finset.mpr ⟨x, hxs, rfl⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_smul_finset.mp hx
          exact ⟨emb x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
      rw [hsmul_eq]
      exact Finset.mem_image.mpr ⟨_, hJ_inv q s hs, rfl⟩
    have hJ_zfix : ∀ b ∈ J, z • b = b := by
      intro b _
      ext y
      rw [Finset.mem_smul_finset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [hz_fix_all x]
      · intro hy
        exact ⟨y, hy, hz_fix_all y⟩
    have hJ_card_eq : Fintype.card J = p ^ a - 1 := by
      have hsum_card : (Finset.univ \ B₀ : Finset α).card = J.card * p := by
        rw [← hJ_supp, Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne ↦ hJ_disj' hb₁ hb₂ hne)]
        calc ∑ b ∈ J, (id b).card = ∑ _ ∈ J, p := Finset.sum_congr rfl fun b hb ↦ hJ_card' b hb
          _ = J.card * p := by simp
      have hdiff_card : (Finset.univ \ B₀ : Finset α).card = p * (p ^ a - 1) := by
        have hsdiff : (Finset.univ \ B₀ : Finset α).card = Fintype.card α' := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe,
            Finset.card_sdiff_of_subset (Finset.subset_univ B₀), Finset.card_univ]
        rw [hsdiff, hα'_card]
      rw [hdiff_card, mul_comm p _] at hsum_card
      rw [Fintype.card_coe]
      exact Nat.eq_of_mul_eq_mul_right hp.pos hsum_card.symm
    have : IsCyclic (Q ⧸ Z) :=
      isCyclic_of_surjective (QuotientGroup.mk' Z) QuotientGroup.mk_surjective
    refine MulAction.hasNonidTransversal_of_block_lift hz_ord B₀ hB₀_card hB₀_fix J hJ_disj'
      hJ_supp hJ_inv' hJ_zfix ?_ ?_
    · intro instQbarJ _
      exact ih (Q ⧸ Z) J hQbar_card hJ_card_eq
    · intro b hb r
      exact MulAction.exists_lift_fixed_block hz_ord b (hJ_card' b hb)
        (fun y _ ↦ hz_fix_all y) r

/-- **Drisko's `p`-group action transversal theorem (odd prime powers)**: if a finite group `Q` of
odd prime-power order `p ^ a` acts on a finite type `ι` of cardinality `Fintype.card ι ≤ p ^ a - 1`,
then the action admits a non-identity action transversal `ι ↪ {q : Q // q ≠ 1}`. -/
theorem MulAction.hasNonidTransversal_of_prime_pow_odd {Q ι : Type*} [Group Q] [Fintype Q]
    [MulAction Q ι] [Fintype ι] {p a : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hQ : Fintype.card Q = p ^ a) (hι : Fintype.card ι ≤ p ^ a - 1) :
    MulAction.HasNonidTransversal Q ι :=
  MulAction.hasNonidTransversal_of_le_of_eq
    (fun α _ _ hα ↦ hasNonidTransversal_of_prime_pow_odd_eq hp hodd a Q α hQ hα) hι

/-- **Drisko's `p`-group action transversal bijection (odd prime powers, exact size)**: when
`Fintype.card Q = p ^ a` with `p` an odd prime and `Fintype.card ι = p ^ a - 1`, there exists a
bijection `f : ι ≃ {q : Q // q ≠ 1}` such that `i ↦ (f i : Q) • i` is bijective on `ι`. -/
theorem MulAction.exists_equiv_nonid_bijective_smul_of_prime_pow_odd {Q ι : Type*} [Group Q]
    [Fintype Q] [MulAction Q ι] [Fintype ι] {p a : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hQ : Fintype.card Q = p ^ a) (hι : Fintype.card ι = p ^ a - 1) :
    ∃ f : ι ≃ {q : Q // q ≠ 1}, Function.Bijective (fun i ↦ (f i : Q) • i) :=
  (MulAction.hasNonidTransversal_iff_exists_equiv (by rw [hι, hQ])).mp
    (MulAction.hasNonidTransversal_of_prime_pow_odd hp hodd hQ hι.le)

/-- **Drisko's `p`-group action transversal theorem (cyclic `p`-groups, all primes)**: if a finite
cyclic group `Q` of prime-power order `p ^ a` (including `p = 2`) acts on a finite type `ι` of
cardinality `Fintype.card ι ≤ p ^ a - 1`, then the action admits a non-identity action transversal
`ι ↪ {q : Q // q ≠ 1}`. -/
theorem MulAction.hasNonidTransversal_of_isCyclic_prime_pow {Q ι : Type*} [Group Q] [Fintype Q]
    [IsCyclic Q] [MulAction Q ι] [Fintype ι] {p a : ℕ} (hp : p.Prime)
    (hQ : Fintype.card Q = p ^ a) (hι : Fintype.card ι ≤ p ^ a - 1) :
    MulAction.HasNonidTransversal Q ι :=
  MulAction.hasNonidTransversal_of_le_of_eq
    (fun α _ _ hα ↦ hasNonidTransversal_of_isCyclic_prime_pow_eq hp a Q α hQ hα) hι

/-- **Drisko's `p`-group action transversal bijection (cyclic `p`-groups, exact size)**: when `Q` is
cyclic of order `p ^ a` (including `p = 2`) and `Fintype.card ι = p ^ a - 1`, there exists a
bijection `f : ι ≃ {q : Q // q ≠ 1}` such that `i ↦ (f i : Q) • i` is bijective on `ι`. -/
theorem MulAction.exists_equiv_nonid_bijective_smul_of_isCyclic_prime_pow {Q ι : Type*} [Group Q]
    [Fintype Q] [IsCyclic Q] [MulAction Q ι] [Fintype ι] {p a : ℕ} (hp : p.Prime)
    (hQ : Fintype.card Q = p ^ a) (hι : Fintype.card ι = p ^ a - 1) :
    ∃ f : ι ≃ {q : Q // q ≠ 1}, Function.Bijective (fun i ↦ (f i : Q) • i) :=
  (MulAction.hasNonidTransversal_iff_exists_equiv (by rw [hι, hQ])).mp
    (MulAction.hasNonidTransversal_of_isCyclic_prime_pow hp hQ hι.le)

/-- **Drisko's prime-power group-action transversal theorem (all primes)**: if a finite group `Q`
of prime-power order `p ^ a` (for *any* prime `p`, odd or `p = 2`) acts on a finite type `ι` of
cardinality `Fintype.card ι ≤ p ^ a - 1`, then the action admits a non-identity action transversal
`ι ↪ {q : Q // q ≠ 1}`. -/
theorem MulAction.hasNonidTransversal_of_prime_pow {Q ι : Type*} [Group Q] [Fintype Q]
    [MulAction Q ι] [Fintype ι] {p a : ℕ} (hp : p.Prime)
    (hQ : Fintype.card Q = p ^ a) (hι : Fintype.card ι ≤ p ^ a - 1) :
    MulAction.HasNonidTransversal Q ι := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact MulAction.hasNonidTransversal_of_prime_pow_two hQ hι
  · exact MulAction.hasNonidTransversal_of_prime_pow_odd hp hodd hQ hι

/-- **Drisko's prime-power group-action transversal bijection (all primes, exact size)**: when
`Fintype.card Q = p ^ a` for a prime `p` and `Fintype.card ι = p ^ a - 1`, there exists a bijection
`f : ι ≃ {q : Q // q ≠ 1}` such that `i ↦ (f i : Q) • i` is bijective on `ι`. -/
theorem MulAction.exists_equiv_nonid_bijective_smul_of_prime_pow {Q ι : Type*} [Group Q]
    [Fintype Q] [MulAction Q ι] [Fintype ι] {p a : ℕ} (hp : p.Prime)
    (hQ : Fintype.card Q = p ^ a) (hι : Fintype.card ι = p ^ a - 1) :
    ∃ f : ι ≃ {q : Q // q ≠ 1}, Function.Bijective (fun i ↦ (f i : Q) • i) :=
  (MulAction.hasNonidTransversal_iff_exists_equiv (by rw [hι, hQ])).mp
    (MulAction.hasNonidTransversal_of_prime_pow hp hQ hι.le)

/-- **Quotient coset-representative transversal corollary**: let `E ◁ G` be a normal subgroup of a
finite group `G` with prime-power index `E.index = p ^ a`, acting on a finite type `ι` of
cardinality `Fintype.card ι ≤ p ^ a - 1` such that `E` acts trivially on `ι`. Then there exists a
family `g : ι → G` with `g i ∉ E` for all `i`, pairwise distinct cosets `i ↦ (g i : G ⧸ E)` in
`(G ⧸ E) \ {1}`, and bijective action map `i ↦ g i • i` on `ι`. -/
theorem Subgroup.exists_distinct_cosets_bijective_smul_of_prime_pow {G ι : Type*} [Group G]
    [Finite G] (E : Subgroup G) [E.Normal] [MulAction G ι] [Fintype ι] {p a : ℕ}
    (hp : p.Prime) (hidx : E.index = p ^ a) (hE : ∀ e ∈ E, ∀ i : ι, e • i = i)
    (hι : Fintype.card ι ≤ p ^ a - 1) :
    ∃ g : ι → G, (∀ i, g i ∉ E) ∧ Function.Injective (fun i ↦ (g i : G ⧸ E)) ∧
      Function.Bijective (fun i ↦ g i • i) := by
  classical
  have := Fintype.ofFinite G
  have hQ : Fintype.card (G ⧸ E) = p ^ a := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  have hwell : ∀ g₁ g₂ : G, (g₁ : G ⧸ E) = (g₂ : G ⧸ E) → ∀ i : ι, g₁ • i = g₂ • i := by
    intro g₁ g₂ hq i
    have hmem : g₁⁻¹ * g₂ ∈ E := QuotientGroup.eq.mp hq
    calc g₁ • i = g₁ • ((g₁⁻¹ * g₂) • i) := by rw [hE _ hmem i]
      _ = g₂ • i := by rw [← mul_smul, mul_inv_cancel_left]
  let instQ : MulAction (G ⧸ E) ι :=
    { smul := fun q i ↦ Quotient.liftOn' q (fun g ↦ g • i)
        (fun g₁ g₂ hrel ↦
          hwell g₁ g₂ (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hrel)) i)
      one_smul := fun i ↦ one_smul G i
      mul_smul := fun q₁ q₂ i ↦ by
        induction q₁ using QuotientGroup.induction_on with
        | H g₁ =>
          induction q₂ using QuotientGroup.induction_on with
          | H g₂ => exact mul_smul g₁ g₂ i }
  have htrans : @MulAction.HasNonidTransversal (G ⧸ E) ι _ instQ :=
    @MulAction.hasNonidTransversal_of_prime_pow (G ⧸ E) ι _ _ instQ _ p a hp hQ hι
  obtain ⟨f, hfbij⟩ := htrans
  have hsurj : ∀ i : ι, ∃ g : G, (g : G ⧸ E) = (f i : G ⧸ E) :=
    fun i ↦ QuotientGroup.mk_surjective (f i : G ⧸ E)
  choose g hg using hsurj
  refine ⟨g, fun i hmem ↦ ?_, fun i₁ i₂ h12 ↦ ?_, ?_⟩
  · have h1 : (g i : G ⧸ E) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    exact (f i).2 (hg i ▸ h1)
  · change (g i₁ : G ⧸ E) = (g i₂ : G ⧸ E) at h12
    rw [hg i₁, hg i₂] at h12
    exact f.injective (Subtype.ext h12)
  · have heq : (fun i : ι ↦ g i • i) = (fun i : ι ↦ (f i : G ⧸ E) • i) := funext fun i ↦ by
      change g i • i = Quotient.liftOn' (f i : G ⧸ E) (fun x ↦ x • i) _
      rw [← hg i]
      rfl
    rw [heq]
    exact hfbij

end PrimePowerProof

end PaperLib
