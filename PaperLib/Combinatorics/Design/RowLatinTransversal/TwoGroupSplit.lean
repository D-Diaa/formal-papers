/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.RowLatinTransversal.Basic
public import PaperLib.GroupTheory.Finite.CompleteMapping.TwoGroup

import PaperLib.Combinatorics.Design.RowLatinTransversal.BlockLift

/-!
# Splitting and Order-`4` Base Lemmas for Finite `2`-Group Action Transversals

This module provides the foundational equivalence, index-`2` pasting, `2`-power orbit-halving, and
order-`4` involution-fixed transversal lemmas used across Drisko's `2`-group transversal proof.

## Main declarations

- `PaperLib.MulAction.hasActionTransversal_self_iff_hasCompleteMapping`: on a finite group `Q`,
  left-multiplication action transversals on `Q` itself coincide with
  `PaperLib.Group.HasCompleteMapping Q`.
- `PaperLib.MulAction.hasActionTransversal_of_trans_not_isCyclic`: any transitive action of a finite
  non-cyclic `2`-group `Q` on a set `X` of equal cardinality admits an action transversal.
- `PaperLib.MulAction.hasActionTransversal_of_index_two_split`: index-`2` pasting of action
  transversals across a `Q`-invariant subset `X₀ : Finset X` and its complement `Finset.univ \ X₀`.
- `PaperLib.MulAction.exists_invariant_half_finset`: any non-transitive action of a finite
  `2`-group `Q` on `X` of cardinality `2 ^ (k + 1)` admits a `Q`-invariant subset `X₀ : Finset X`
  of cardinality `2 ^ k`.
- `PaperLib.MulAction.hasActionTransversal_card_four_of_involution_fix`,
  `PaperLib.MulAction.hasActionTransversal_card_four_of_trans_or_involution_fix`: order-`4` action
  transversal criteria.
-/

public section

open MulAction (IsPretransitive exists_smul_eq)

namespace PaperLib.MulAction

section SplittingAndOrderFour

open scoped Pointwise

/-- A finite group `Q` acting on itself by left multiplication admits an action transversal if and
only if `Q` admits a complete mapping (`PaperLib.Group.HasCompleteMapping Q`). -/
theorem hasActionTransversal_self_iff_hasCompleteMapping (Q : Type*) [Group Q] [Finite Q] :
    MulAction.HasActionTransversal Q Q ↔ PaperLib.Group.HasCompleteMapping Q := by
  rw [PaperLib.Group.hasCompleteMapping_iff]
  constructor
  · rintro ⟨f, hf⟩
    have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp f.injective
    let θ : Q → Q := fun x ↦ (f x⁻¹)⁻¹
    refine ⟨θ, PaperLib.Group.isCompleteMapping_iff.mpr
      ⟨inv_bijective.comp (hfbij.comp inv_bijective), ?_⟩⟩
    have heq : (fun x : Q ↦ x * θ x) = Inv.inv ∘ (fun y : Q ↦ f y • y) ∘ Inv.inv := by
      funext x
      simp [θ, smul_eq_mul, mul_inv_rev]
    rw [heq]
    exact inv_bijective.comp (hf.comp inv_bijective)
  · rintro ⟨θ, hθ⟩
    rw [PaperLib.Group.isCompleteMapping_iff] at hθ
    rcases hθ with ⟨hθ_bij, hprod_bij⟩
    let f : Q ↪ Q := ⟨fun x ↦ (θ x⁻¹)⁻¹,
      fun x y hxy ↦ inv_injective (hθ_bij.injective (inv_injective hxy))⟩
    refine ⟨f, ?_⟩
    have heq : (fun x : Q ↦ f x • x) = Inv.inv ∘ (fun y : Q ↦ y * θ y) ∘ Inv.inv := by
      funext x
      change (θ x⁻¹)⁻¹ * x = (x⁻¹ * θ x⁻¹)⁻¹
      simp [mul_inv_rev]
    rw [heq]
    exact inv_bijective.comp (hprod_bij.comp inv_bijective)

/-- Any transitive action of a finite non-cyclic `2`-group `Q` on a finite type `X` of equal
cardinality admits an action transversal. -/
theorem hasActionTransversal_of_trans_not_isCyclic {Q X : Type*} [Group Q] [Fintype Q]
    [MulAction Q X] [Fintype X] (hP : IsPGroup 2 Q) (hnc : ¬ IsCyclic Q)
    (hcard : Fintype.card X = Fintype.card Q) (htrans : IsPretransitive Q X) :
    MulAction.HasActionTransversal Q X := by
  classical
  have hQ_pos : 0 < Fintype.card Q := Fintype.card_pos
  have hX_ne : Nonempty X := Fintype.card_pos_iff.mp (hcard ▸ hQ_pos)
  obtain ⟨x₀⟩ := hX_ne
  let smulMap : Q → X := fun q ↦ q • x₀
  have hsurj : Function.Surjective smulMap := fun x ↦ exists_smul_eq Q x₀ x
  have hbij : Function.Bijective smulMap :=
    (Fintype.bijective_iff_surjective_and_card smulMap).mpr ⟨hsurj, hcard.symm⟩
  let e : Q ≃ X := Equiv.ofBijective smulMap hbij
  have hcm : PaperLib.Group.HasCompleteMapping Q :=
    PaperLib.IsPGroup.hasCompleteMapping_of_not_isCyclic hP hnc
  have hself : MulAction.HasActionTransversal Q Q :=
    (hasActionTransversal_self_iff_hasCompleteMapping Q).mpr hcm
  exact MulAction.HasActionTransversal.congr (MulEquiv.refl Q) e
    (fun q u ↦ mul_smul q u x₀) hself

/-- Canonical restricted `N`-action on a `Q`-invariant `Finset X`. -/
@[expose, instance_reducible]
def restrictSubgroupFinset {Q X : Type*} [Group Q] [MulAction Q X]
    (N : Subgroup Q) (S : Finset X) (hinv : ∀ (q : Q), ∀ x ∈ S, q • x ∈ S) :
    MulAction N S where
  smul n x := ⟨(n : Q) • x.1, hinv n.1 x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul Q x.1)
  mul_smul n₁ n₂ x := Subtype.ext (mul_smul n₁.1 n₂.1 x.1)

/-- Complement of a `Q`-invariant `Finset X` is `Q`-invariant. -/
theorem sdiff_univ_invariant {Q X : Type*} [Group Q] [MulAction Q X] [Fintype X] [DecidableEq X]
    {X₀ : Finset X} (hinv : ∀ (q : Q), ∀ x ∈ X₀, q • x ∈ X₀) :
    ∀ (q : Q), ∀ x ∈ (Finset.univ \ X₀ : Finset X), q • x ∈ (Finset.univ \ X₀ : Finset X) := by
  intro q x hx
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, fun hm ↦ (Finset.mem_sdiff.mp hx).2 ?_⟩
  have hinv' := hinv q⁻¹ (q • x) hm
  rwa [inv_smul_smul] at hinv'

/-- Index-`2` pasting lemma: if `N ≤ Q` has index `2` and `X₀ : Finset X` is a `Q`-invariant subset
such that `N` admits action transversals on both `X₀` and `Finset.univ \ X₀`, then `Q` admits an
action transversal on `X`. -/
theorem hasActionTransversal_of_index_two_split {Q X : Type*} [Group Q]
    [MulAction Q X] [Fintype X] [DecidableEq X]
    (N : Subgroup Q) (hidx : N.index = 2)
    (X₀ : Finset X) (hinv : ∀ (q : Q), ∀ x ∈ X₀, q • x ∈ X₀)
    (h0 : @MulAction.HasActionTransversal N X₀ _ (restrictSubgroupFinset N X₀ hinv))
    (h1 : @MulAction.HasActionTransversal N (Finset.univ \ X₀ : Finset X) _
      (restrictSubgroupFinset N (Finset.univ \ X₀) (sdiff_univ_invariant hinv))) :
    MulAction.HasActionTransversal Q X := by
  classical
  have hnot_top : N ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hidx
    omega
  obtain ⟨r, hrN⟩ : ∃ r : Q, r ∉ N := by
    by_contra hall
    push Not at hall
    exact hnot_top (eq_top_iff.mpr fun x _ ↦ hall x)
  let X₁ : Finset X := Finset.univ \ X₀
  have hinv₁ := sdiff_univ_invariant hinv
  obtain ⟨f₀, hf₀⟩ := h0
  obtain ⟨f₁, hf₁⟩ := h1
  let g : X → Q := fun x ↦
    if hx : x ∈ X₀ then (f₀ ⟨x, hx⟩ : Q)
    else r * (f₁ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ : Q)
  have hginj : Function.Injective g := by
    intro x y hxy
    by_cases hx : x ∈ X₀ <;> by_cases hy : y ∈ X₀
    · simp only [g, hx, hy, ↓reduceDIte] at hxy
      exact congr_arg Subtype.val (f₀.injective (Subtype.ext hxy))
    · simp only [g, hx, hy, ↓reduceDIte] at hxy
      exfalso
      apply hrN
      have hm1 : (f₀ ⟨x, hx⟩ : Q) ∈ N := (f₀ ⟨x, hx⟩).2
      have hm2 : ((f₁ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩ : Q))⁻¹ ∈ N :=
        N.inv_mem (f₁ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2
      have hr_eq : r = (f₀ ⟨x, hx⟩ : Q) *
          ((f₁ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩ : Q))⁻¹ := by
        rw [hxy, mul_inv_cancel_right]
      exact hr_eq ▸ N.mul_mem hm1 hm2
    · simp only [g, hx, hy, ↓reduceDIte] at hxy
      exfalso
      apply hrN
      have hm1 : (f₀ ⟨y, hy⟩ : Q) ∈ N := (f₀ ⟨y, hy⟩).2
      have hm2 : ((f₁ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ : Q))⁻¹ ∈ N :=
        N.inv_mem (f₁ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2
      have hr_eq : r = (f₀ ⟨y, hy⟩ : Q) *
          ((f₁ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ : Q))⁻¹ := by
        rw [← hxy, mul_inv_cancel_right]
      exact hr_eq ▸ N.mul_mem hm1 hm2
    · simp only [g, hx, hy, ↓reduceDIte] at hxy
      have hsub := mul_left_cancel hxy
      exact congr_arg Subtype.val (f₁.injective (Subtype.ext hsub))
  refine ⟨⟨g, hginj⟩, (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩⟩
  intro x y hxy
  change g x • x = g y • y at hxy
  by_cases hx : x ∈ X₀ <;> by_cases hy : y ∈ X₀
  · simp only [g, hx, hy, ↓reduceDIte] at hxy
    have hsub : (⟨(f₀ ⟨x, hx⟩ : Q) • x, hinv _ x hx⟩ : X₀) =
        ⟨(f₀ ⟨y, hy⟩ : Q) • y, hinv _ y hy⟩ := Subtype.ext hxy
    exact congr_arg Subtype.val (hf₀.injective hsub)
  · simp only [g, hx, hy, ↓reduceDIte] at hxy
    have in0 : (f₀ ⟨x, hx⟩ : Q) • x ∈ X₀ := hinv _ x hx
    have in1 : (r * (f₁ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩ : Q)) • y ∈ X₁ :=
      hinv₁ _ y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩)
    rw [← hxy] at in1
    exact False.elim ((Finset.mem_sdiff.mp in1).2 in0)
  · simp only [g, hx, hy, ↓reduceDIte] at hxy
    have in0 : (f₀ ⟨y, hy⟩ : Q) • y ∈ X₀ := hinv _ y hy
    have in1 : (r * (f₁ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ : Q)) • x ∈ X₁ :=
      hinv₁ _ x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    rw [hxy] at in1
    exact False.elim ((Finset.mem_sdiff.mp in1).2 in0)
  · simp only [g, hx, hy, ↓reduceDIte] at hxy
    rw [mul_smul, mul_smul] at hxy
    have hxy' := MulAction.injective r hxy
    let x' : X₁ := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
    let y' : X₁ := ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩
    have hsub : (⟨(f₁ x' : Q) • x, hinv₁ _ x x'.2⟩ : X₁) =
        ⟨(f₁ y' : Q) • y, hinv₁ _ y y'.2⟩ := Subtype.ext hxy'
    exact congr_arg Subtype.val (hf₁.injective hsub)

/-- Subset-sum lemma for powers of `2`: any finite family `w : ι → ℕ` whose values are powers of
`2` at most `2 ^ k` with `2 ^ k ≤ ∑ i ∈ s, w i` contains a subset `t ⊆ s` summing to `2 ^ k`. -/
private lemma exists_subset_sum_eq_two_pow {ι : Type*} (w : ι → ℕ) :
    ∀ (k : ℕ) (s : Finset ι),
      (∀ i ∈ s, ∃ b ≤ k, w i = 2 ^ b) → 2 ^ k ≤ ∑ i ∈ s, w i →
      ∃ t ⊆ s, ∑ i ∈ t, w i = 2 ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hw hsum
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hsum
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨b, hb, hwi₀⟩ := hw i₀ hi₀
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hb
    refine ⟨{i₀}, Finset.singleton_subset_iff.mpr hi₀, ?_⟩
    rw [Finset.sum_singleton, hwi₀, hb0]
  | succ k ih =>
    intro s hw hsum
    by_cases hex : ∃ i ∈ s, w i = 2 ^ (k + 1)
    · obtain ⟨i₀, hi₀, hwi₀⟩ := hex
      exact ⟨{i₀}, Finset.singleton_subset_iff.mpr hi₀, by rw [Finset.sum_singleton, hwi₀]⟩
    · push Not at hex
      have hw' : ∀ i ∈ s, ∃ b ≤ k, w i = 2 ^ b := by
        intro i hi
        obtain ⟨b, hb, hwi⟩ := hw i hi
        refine ⟨b, ?_, hwi⟩
        have hne_k1 : b ≠ k + 1 := fun heq ↦ hex i hi (hwi.trans (heq ▸ rfl))
        omega
      have hle_k : 2 ^ k ≤ ∑ i ∈ s, w i :=
        le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) hsum
      obtain ⟨t₁, ht₁_sub, ht₁_sum⟩ := ih s hw' hle_k
      have hsplit := Finset.sum_sdiff ht₁_sub (f := w)
      have hsdiff_ge : 2 ^ k ≤ ∑ i ∈ s \ t₁, w i := by
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
        omega
      obtain ⟨t₂, ht₂_sub, ht₂_sum⟩ :=
        ih (s \ t₁) (fun i hi ↦ hw' i (Finset.sdiff_subset hi)) hsdiff_ge
      have hdisj : Disjoint t₁ t₂ :=
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ (Finset.mem_sdiff.mp (ht₂_sub hx₂)).2 hx₁
      refine ⟨t₁ ∪ t₂, Finset.union_subset ht₁_sub (ht₂_sub.trans Finset.sdiff_subset), ?_⟩
      rw [Finset.sum_union hdisj, ht₁_sum, ht₂_sum, pow_succ, mul_two]

/-- Orbit-halving lemma: any non-transitive action of a finite `2`-group `Q` on a finite type `X`
of cardinality `2 ^ (k + 1)` admits a `Q`-invariant subset `X₀ : Finset X` of exact cardinality
`2 ^ k` (whose complement `Finset.univ \ X₀` also has cardinality `2 ^ k`). -/
theorem exists_invariant_half_finset {Q X : Type*} [Group Q] [Finite Q]
    [MulAction Q X] [Fintype X] [DecidableEq X] {k : ℕ}
    (hP : IsPGroup 2 Q) (hX : Fintype.card X = 2 ^ (k + 1))
    (hnt : ¬ IsPretransitive Q X) :
    ∃ X₀ : Finset X, X₀.card = 2 ^ k ∧ (Finset.univ \ X₀ : Finset X).card = 2 ^ k ∧
      ∀ (q : Q), ∀ x ∈ X₀, q • x ∈ X₀ := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨c, hc⟩ := hP.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hc
  let Ω := Quotient (MulAction.orbitRel Q X)
  let cell : Ω → Finset X := fun o ↦
    Finset.univ.filter (fun x ↦ (Quotient.mk'' x : Ω) = o)
  have hdisj : ∀ s : Finset Ω, (s : Set Ω).PairwiseDisjoint cell := by
    intro s o₁ _ o₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rw [← (Finset.mem_filter.mp hx₁).2, ← (Finset.mem_filter.mp hx₂).2]
  have hcell_mem : ∀ (x y : X), y ∈ cell (Quotient.mk'' x : Ω) ↔ y ∈ MulAction.orbit Q x := by
    intro x y
    simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_orbit_iff]
    exact ⟨fun h ↦ Quotient.exact' h, fun h ↦ Quotient.sound' h⟩
  have hcell_pow : ∀ o ∈ (Finset.univ : Finset Ω), ∃ b ≤ k, (cell o).card = 2 ^ b := by
    intro o _
    induction o using Quotient.inductionOn' with
    | h x₀ =>
      have hcard_eq : (cell (Quotient.mk'' x₀ : Ω)).card = Fintype.card (MulAction.orbit Q x₀) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun u ↦ ⟨u.1, (hcell_mem x₀ u.1).mp u.2⟩
            invFun := fun v ↦ ⟨v.1, (hcell_mem x₀ v.1).mpr v.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hdvd : Fintype.card (MulAction.orbit Q x₀) ∣ 2 ^ c := by
        have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q x₀
        rw [hc] at hmul
        exact ⟨Fintype.card (MulAction.stabilizer Q x₀), hmul.symm⟩
      obtain ⟨b, _, hb_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have horb_le : (cell (Quotient.mk'' x₀ : Ω)).card ≤ 2 ^ (k + 1) := by
        rw [← hX, ← Finset.card_univ]
        exact Finset.card_le_univ _
      have horb_ne : (cell (Quotient.mk'' x₀ : Ω)).card ≠ 2 ^ (k + 1) := by
        intro heq
        apply hnt
        refine ⟨fun x y ↦ ?_⟩
        have horb_card : (cell (Quotient.mk'' x₀ : Ω)).card = Fintype.card X := heq.trans hX.symm
        have huniv : cell (Quotient.mk'' x₀ : Ω) = Finset.univ :=
          Finset.eq_univ_of_card _ horb_card
        have hx : x ∈ MulAction.orbit Q x₀ := (hcell_mem x₀ x).mp (huniv ▸ Finset.mem_univ x)
        have hy : y ∈ MulAction.orbit Q x₀ := (hcell_mem x₀ y).mp (huniv ▸ Finset.mem_univ y)
        obtain ⟨qx, rfl⟩ := hx
        obtain ⟨qy, rfl⟩ := hy
        exact ⟨qy * qx⁻¹, by simp [mul_smul]⟩
      have horb_lt : 2 ^ b < 2 ^ (k + 1) := by
        have hce : (cell (Quotient.mk'' x₀ : Ω)).card = 2 ^ b := hcard_eq.trans hb_eq
        omega
      have hb_lt : b < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp horb_lt
      exact ⟨b, by omega, hcard_eq.trans hb_eq⟩
  have htotal : ∑ o : Ω, (cell o).card = 2 ^ (k + 1) := by
    have hbi : (Finset.univ : Finset Ω).biUnion cell = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cell, Finset.mem_filter, iff_true]
      exact ⟨(Quotient.mk'' x : Ω), rfl⟩
    rw [← Finset.card_biUnion (hdisj Finset.univ), hbi, Finset.card_univ, hX]
  have hge : 2 ^ k ≤ ∑ o : Ω, (cell o).card := by
    rw [htotal]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  obtain ⟨t, _, ht_sum⟩ := exists_subset_sum_eq_two_pow (fun o ↦ (cell o).card) k Finset.univ
    hcell_pow hge
  let X₀ : Finset X := t.biUnion cell
  have hX₀_card : X₀.card = 2 ^ k := by
    rw [Finset.card_biUnion (hdisj t), ht_sum]
  have hcompl_card : (Finset.univ \ X₀ : Finset X).card = 2 ^ k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X₀), Finset.card_univ, hX, hX₀_card,
      pow_succ, mul_two, Nat.add_sub_cancel]
  refine ⟨X₀, hX₀_card, hcompl_card, fun q x hx ↦ ?_⟩
  obtain ⟨o, ho, hxo⟩ := Finset.mem_biUnion.mp hx
  refine Finset.mem_biUnion.mpr ⟨o, ho, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hmem : q • x ∈ MulAction.orbit Q x := ⟨q, rfl⟩
  have h1 : (Quotient.mk'' (q • x) : Ω) = (Quotient.mk'' x : Ω) := Quotient.sound' hmem
  exact h1.trans (Finset.mem_filter.mp hxo).2

/-- Order-`4` action transversal with a pointwise-fixing involution: if `|N| = 4`, `|Y| = 4`, and
there exists `z ∈ N` with `z ≠ 1` and `z ^ 2 = 1` that fixes every element of `Y`, then `N` admits
an action transversal on `Y`. -/
theorem hasActionTransversal_card_four_of_involution_fix {N Y : Type*} [Group N] [Fintype N]
    [MulAction N Y] [Fintype Y] (hN : Fintype.card N = 4) (hY : Fintype.card Y = 4)
    {z : N} (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) (hfix : ∀ y : Y, z • y = y) :
    MulAction.HasActionTransversal N Y := by
  classical
  let Z : Subgroup N := Subgroup.zpowers z
  have hord : orderOf z = 2 := orderOf_eq_prime hz2 hz1
  have hZ_card : Fintype.card Z = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]
  have hidx : Z.index = 2 := by
    have hm := Z.card_mul_index
    rw [Nat.card_eq_fintype_card, hZ_card, Nat.card_eq_fintype_card, hN] at hm
    omega
  have hZ_norm : Z.Normal := Subgroup.normal_of_index_eq_two hidx
  have hZ_act : ∀ u ∈ Z, ∀ y : Y, u • y = y := by
    intro u hu y
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    clear hu
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add, zpow_one, mul_smul, hfix y, ih]
    | pred k ih =>
      have hinv : z⁻¹ • y = y := by
        calc z⁻¹ • y = z⁻¹ • (z • y) := by rw [hfix y]
          _ = y := inv_smul_smul z y
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_smul, hinv, ih]
  have hwell : ∀ n₁ n₂ : N, (n₁ : N ⧸ Z) = (n₂ : N ⧸ Z) → ∀ y : Y, n₁ • y = n₂ • y := by
    intro n₁ n₂ hq y
    have hm : n₁⁻¹ * n₂ ∈ Z := QuotientGroup.eq.mp hq
    calc n₁ • y = n₁ • ((n₁⁻¹ * n₂) • y) := by rw [hZ_act _ hm y]
      _ = n₂ • y := by rw [← mul_smul, mul_inv_cancel_left]
  let instQZ : MulAction (N ⧸ Z) Y :=
    { smul := fun q y ↦ Quotient.liftOn' q (fun n ↦ n • y)
        (fun n₁ n₂ hr ↦ hwell n₁ n₂ (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hr)) y)
      one_smul := fun y ↦ one_smul N y
      mul_smul := fun q₁ q₂ y ↦ by
        induction q₁ using QuotientGroup.induction_on with
        | H n₁ =>
          induction q₂ using QuotientGroup.induction_on with
          | H n₂ => exact mul_smul n₁ n₂ y }
  have hQZ_card : Fintype.card (N ⧸ Z) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  have hQZ_p : IsPGroup 2 (N ⧸ Z) :=
    IsPGroup.of_card (p := 2) (n := 1) (by rw [Nat.card_eq_fintype_card, hQZ_card]; rfl)
  have hnot_pre : ¬ @IsPretransitive (N ⧸ Z) Y instQZ.toSMul := by
    intro htr
    have hneY : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y₀⟩ := hneY
    have hsurj : Function.Surjective (fun q : N ⧸ Z ↦ @SMul.smul (N ⧸ Z) Y instQZ.toSMul q y₀) :=
      fun y ↦ @exists_smul_eq (N ⧸ Z) Y instQZ.toSMul htr y₀ y
    have hle := Fintype.card_le_of_surjective _ hsurj
    omega
  obtain ⟨Y₀, hY₀_card, hY₁_card, hY₀_inv⟩ :=
    @exists_invariant_half_finset (N ⧸ Z) Y _ inferInstance instQZ inferInstance _ 1
      hQZ_p (by rw [hY]; rfl) hnot_pre
  have hN_inv : ∀ (n : N), ∀ y ∈ Y₀, n • y ∈ Y₀ :=
    fun n y hy ↦ hY₀_inv (n : N ⧸ Z) y hy
  have hZ_triv₀ : ∀ (u : Z) (y : Y₀), u.1 • y.1 = y.1 := fun u y ↦ hZ_act u.1 u.2 y.1
  have hZ_triv₁ : ∀ (u : Z) (y : (Finset.univ \ Y₀ : Finset Y)), u.1 • y.1 = y.1 :=
    fun u y ↦ hZ_act u.1 u.2 y.1
  have h0 : @MulAction.HasActionTransversal Z Y₀ _ (restrictSubgroupFinset Z Y₀ hN_inv) := by
    let e0 : Y₀ ≃ Z := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hY₀_card, hZ_card, pow_one])
    refine ⟨e0.toEmbedding, ⟨fun a b hab ↦ ?_, fun b ↦ ⟨b, Subtype.ext (hZ_triv₀ (e0 b) b)⟩⟩⟩
    have ha : (e0 a : N) • a.1 = a.1 := hZ_triv₀ (e0 a) a
    have hb : (e0 b : N) • b.1 = b.1 := hZ_triv₀ (e0 b) b
    exact Subtype.ext (ha.symm.trans ((congr_arg Subtype.val hab).trans hb))
  have h1 : @MulAction.HasActionTransversal Z (Finset.univ \ Y₀ : Finset Y) _
      (restrictSubgroupFinset Z (Finset.univ \ Y₀) (sdiff_univ_invariant hN_inv)) := by
    let e1 : (Finset.univ \ Y₀ : Finset Y) ≃ Z :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, hY₁_card, hZ_card, pow_one])
    refine ⟨e1.toEmbedding, ⟨fun a b hab ↦ ?_, fun b ↦ ⟨b, Subtype.ext (hZ_triv₁ (e1 b) b)⟩⟩⟩
    have ha : (e1 a : N) • a.1 = a.1 := hZ_triv₁ (e1 a) a
    have hb : (e1 b : N) • b.1 = b.1 := hZ_triv₁ (e1 b) b
    exact Subtype.ext (ha.symm.trans ((congr_arg Subtype.val hab).trans hb))
  exact hasActionTransversal_of_index_two_split Z hidx Y₀ hN_inv h0 h1

/-- Combined order-`4` criterion: if `|N| = 4`, `|Y| = 4`, and either (`¬ IsCyclic N` and `N` acts
transitively on `Y`) or some involution `z ∈ N` fixes `Y` pointwise, then `N` admits an action
transversal on `Y`. -/
theorem hasActionTransversal_card_four_of_trans_or_involution_fix {N Y : Type*} [Group N]
    [Fintype N] [MulAction N Y] [Fintype Y] (hN : Fintype.card N = 4) (hY : Fintype.card Y = 4)
    (hor : (¬ IsCyclic N ∧ IsPretransitive N Y) ∨
      ∃ z : N, z ≠ 1 ∧ z ^ 2 = 1 ∧ ∀ y : Y, z • y = y) :
    MulAction.HasActionTransversal N Y := by
  rcases hor with ⟨hnc, htr⟩ | ⟨z, hz1, hz2, hfix⟩
  · have hP : IsPGroup 2 N :=
      IsPGroup.of_card (p := 2) (n := 2) (by rw [Nat.card_eq_fintype_card, hN]; rfl)
    exact hasActionTransversal_of_trans_not_isCyclic hP hnc (hY.trans hN.symm) htr
  · exact hasActionTransversal_card_four_of_involution_fix hN hY hz1 hz2 hfix

end SplittingAndOrderFour

end PaperLib.MulAction
