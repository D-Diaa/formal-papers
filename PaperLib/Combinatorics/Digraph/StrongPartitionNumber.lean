/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.StrongPartition

/-!
# Existence of the Strong Partition Number

This module establishes the existence and positivity of the strong partition number
`Digraph.stPartitionNumber r` for every `r ≥ 2` (Figueroa–Montellano-Ballesteros–Olsen 2023),
building on `PaperLib.Combinatorics.Digraph.StrongPartition` under standard Lean axioms.

Parameterizing maximal-tournament partitions of an `r`-balanced `c`-partite tournament via tuples
of permutations in `(j : {j : ι // j ≠ i₀}) → Equiv.Perm (Fin r)` and applying a fourth-moment
integer deviation bound against the folklore semidegree bound
`Digraph.IsTournament.minSemidegree_le_of_not_isStronglyConnected` yields
`Digraph.exists_forall_ge_hasStrongTournamentPartition`,
`Digraph.stPartitionNumber_pos_of_two_le`, and
`Digraph.forall_hasStrongTournamentPartition_of_two_le`.

## Main results

- `Digraph.exists_forall_ge_hasStrongTournamentPartition`: threshold existence
  (`c' = 6144 * r + 16`) for strong tournament partitions when `2 ≤ r`.
- `Digraph.stPartitionNumber_pos_of_two_le`: positivity `0 < stPartitionNumber r` for `2 ≤ r`.
- `Digraph.forall_hasStrongTournamentPartition_of_two_le`: strong tournament partition existence
  whenever `stPartitionNumber r ≤ Fintype.card ι`.

## References

* E. Figueroa, J. J. Montellano-Ballesteros, and M. Olsen (2023), Strong partition numbers of
  balanced multipartite tournaments (see `PaperLib.Combinatorics.Digraph.StrongPartition`).

## Tags

directed graph, multipartite tournament, strong partition number, fourth moment method
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Existence of `ST(r)` for All `r ≥ 2` -/

section Existence

private abbrev PermTuple {ι : Type*} (i₀ : ι) (r : ℕ) :=
  (j : {j : ι // j ≠ i₀}) → Equiv.Perm (Fin r)

private def evalPerm {ι : Type*} [DecidableEq ι] (i₀ : ι) {r : ℕ}
    (g : PermTuple i₀ r) (i : ι) : Equiv.Perm (Fin r) :=
  if h : i = i₀ then 1 else g ⟨i, h⟩

@[simp] private lemma evalPerm_self {ι : Type*} [DecidableEq ι] (i₀ : ι) {r : ℕ}
    (g : PermTuple i₀ r) : evalPerm i₀ g i₀ = 1 := by
  dsimp [evalPerm]; exact dite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma evalPerm_of_ne {ι : Type*} [DecidableEq ι] {i₀ i : ι} (hi : i ≠ i₀) {r : ℕ}
    (g : PermTuple i₀ r) : evalPerm i₀ g i = g ⟨i, hi⟩ := by
  dsimp [evalPerm]; split_ifs with h; exacts [absurd h hi, rfl]

private def transversalVert {V ι : Type*} [DecidableEq ι] {part : V → ι} {r : ℕ}
    (e : ∀ i : ι, Fin r ≃ {v : V // part v = i}) (i₀ : ι)
    (g : PermTuple i₀ r) (a : Fin r) (i : ι) : V :=
  (e i (evalPerm i₀ g i a)).1

private lemma part_transversalVert {V ι : Type*} [DecidableEq ι] {part : V → ι} {r : ℕ}
    (e : ∀ i : ι, Fin r ≃ {v : V // part v = i}) (i₀ : ι)
    (g : PermTuple i₀ r) (a : Fin r) (i : ι) :
    part (transversalVert e i₀ g a i) = i :=
  (e i (evalPerm i₀ g i a)).2

private def transversalPart {V ι : Type*} [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {part : V → ι} {r : ℕ} (e : ∀ i : ι, Fin r ≃ {v : V // part v = i}) (i₀ : ι)
    (g : PermTuple i₀ r) (a : Fin r) : Finset V :=
  Finset.univ.image (transversalVert e i₀ g a)

private lemma mem_transversalPart_iff {V ι : Type*} [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {part : V → ι} {r : ℕ} (e : ∀ i : ι, Fin r ≃ {v : V // part v = i}) (i₀ : ι)
    (g : PermTuple i₀ r) (a : Fin r) (x : V) :
    x ∈ transversalPart e i₀ g a ↔ transversalVert e i₀ g a (part x) = x := by
  simp only [transversalPart, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun h ↦ ⟨part x, h⟩⟩
  rintro ⟨i, rfl⟩
  rw [part_transversalVert e i₀ g a i]

private noncomputable def maxPartFinpartition {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {part : V → ι} {r : ℕ}
    (e : ∀ i : ι, Fin r ≃ {v : V // part v = i}) (i₀ : ι)
    (g : PermTuple i₀ r) : Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofExistsUnique (Finset.univ.image (transversalPart e i₀ g))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun x _ ↦ by
      let a : Fin r := (evalPerm i₀ g (part x)).symm ((e (part x)).symm ⟨x, rfl⟩)
      have ha : transversalVert e i₀ g a (part x) = x := by simp [transversalVert, a]
      refine ⟨transversalPart e i₀ g a,
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a),
          (mem_transversalPart_iff e i₀ g a x).mpr ha⟩, ?_⟩
      rintro B ⟨hB, hxB⟩
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hB
      have ha' := (mem_transversalPart_iff e i₀ g a' x).mp hxB
      rw [(evalPerm i₀ g (part x)).injective
        ((e (part x)).injective (Subtype.ext (ha'.trans ha.symm)))])
    (fun h0 ↦ by
      obtain ⟨a, _, ha0⟩ := Finset.mem_image.mp h0
      have hmem : transversalVert e i₀ g a i₀ ∈ transversalPart e i₀ g a :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
      rw [ha0] at hmem; exact Finset.notMem_empty _ hmem)

private lemma isMaxTournamentPartition_maxPartFinpartition {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {D : Digraph V} {part : V → ι} {r : ℕ}
    (hD : D.IsBalancedMultipartite part r) (e : ∀ i : ι, Fin r ≃ {v : V // part v = i})
    (i₀ : ι) (g : PermTuple i₀ r) :
    D.IsMaxTournamentPartition part (maxPartFinpartition e i₀ g) := by
  rw [isMaxTournamentPartition_iff_card_filter_part_eq_one hD]
  intro S hS i
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
  refine Finset.card_eq_one.mpr ⟨transversalVert e i₀ g a i, ?_⟩
  ext x; simp only [Finset.mem_filter, Finset.mem_singleton, mem_transversalPart_iff]
  exact ⟨fun ⟨hx1, hx2⟩ ↦ by subst hx2; exact hx1.symm,
    fun hx ↦ by subst hx; exact ⟨by rw [part_transversalVert e i₀ g a i],
      part_transversalVert e i₀ g a i⟩⟩

private def sliceOutDeg {V ι : Type*} [Fintype ι] [DecidableEq ι] (D : Digraph V)
    [DecidableRel D.Adj] {part : V → ι} {r : ℕ}
    (e : ∀ i : ι, Fin r ≃ {v : V // part v = i}) (i₀ : ι)
    (g : PermTuple i₀ r) (a : Fin r) (i : ι) : ℕ :=
  (Finset.univ.filter fun j : ι ↦
    D.Adj (transversalVert e i₀ g a i) (transversalVert e i₀ g a j)).card

private lemma induce_outDegree_transversalVert {V ι : Type*} [Fintype ι]
    [DecidableEq V] [DecidableEq ι] (D : Digraph V) [DecidableRel D.Adj] {part : V → ι} {r : ℕ}
    (e : ∀ i : ι, Fin r ≃ {v : V // part v = i}) (i₀ : ι)
    (g : PermTuple i₀ r) (a : Fin r) (i : ι) :
    (D.induce (transversalPart e i₀ g a : Set V)).outDegree
      ⟨transversalVert e i₀ g a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ =
        sliceOutDeg D e i₀ g a i := by
  classical
  rw [outDegree_eq_card_filter, sliceOutDeg]
  refine Finset.card_bij (fun (w : (transversalPart e i₀ g a : Set V)) _ ↦ part w.1)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at hw ⊢
      rwa [(mem_transversalPart_iff e i₀ g a w.1).mp w.2])
    (fun w₁ _ w₂ _ h ↦ Subtype.ext (((mem_transversalPart_iff e i₀ g a w₁.1).mp w₁.2).symm.trans
      ((congrArg (transversalVert e i₀ g a) h).trans
        ((mem_transversalPart_iff e i₀ g a w₂.1).mp w₂.2))))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨transversalVert e i₀ g a j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
        by simp [induce_adj, hj], part_transversalVert e i₀ g a j⟩)

private lemma card_perm_apply_eq {r : ℕ} (a u : Fin r) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦ π a = u).card * r =
      Fintype.card (Equiv.Perm (Fin r)) := by
  have hconst : ∀ v : Fin r, (Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦ π a = v).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦ π a = u).card := fun v ↦
    Finset.card_bij (fun π _ ↦ Equiv.swap u v * π)
      (fun π hπ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
          Function.comp_apply] at hπ ⊢; rw [hπ, Equiv.swap_apply_right])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun π hπ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        refine ⟨Equiv.swap u v * π, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
          Function.comp_apply]; rw [hπ, Equiv.swap_apply_left])
  have hsum : ∑ v : Fin r, (Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦ π a = v).card =
      Fintype.card (Equiv.Perm (Fin r)) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext π; simp
    · exact fun _ _ _ _ hv ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hv (h1.symm.trans h2)
  rw [← hsum, Finset.sum_congr rfl fun v _ ↦ hconst v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma sum_perm_centered_eq_zero {r : ℕ} (a : Fin r) (P : Fin r → Prop) [DecidablePred P] :
    ∑ π : Equiv.Perm (Fin r),
      ((r : ℤ) * (if P (π a) then 1 else 0) - ((Finset.univ.filter P).card : ℤ)) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin r))) = Finset.univ.biUnion fun u : Fin r ↦
      Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦ π a = u := by ext π; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r))
      (fun u : Fin r ↦ Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦ π a = u) :=
    fun _ _ _ _ hu ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hu (h1.symm.trans h2)
  have h1 : ∑ π : Equiv.Perm (Fin r), (if P (π a) then (1 : ℤ) else 0) =
      ∑ u : Fin r, ((Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦ π a = u).card : ℤ) *
        (if P u then 1 else 0) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [h1, Finset.mul_sum]
  have hterm : ∀ u : Fin r,
      (r : ℤ) * (((Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦ π a = u).card : ℤ) *
        (if P u then 1 else 0)) =
      (Fintype.card (Equiv.Perm (Fin r)) : ℤ) * (if P u then 1 else 0) := fun u ↦ by
    have hc : (r : ℤ) * ((Finset.univ.filter fun π : Equiv.Perm (Fin r) ↦ π a = u).card : ℤ) =
        (Fintype.card (Equiv.Perm (Fin r)) : ℤ) := by
      exact_mod_cast (mul_comm r _).trans (card_perm_apply_eq a u)
    rw [← mul_assoc, hc]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.mul_sum, Finset.sum_boole, sub_self]

private lemma sum_slice_coord_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ i : ι) (r : ℕ)
    (a b : Fin r) (j₁ : {j : ι // j ≠ i₀}) (hj₁i : j₁.1 ≠ i)
    (f : Equiv.Perm (Fin r) → ℤ) (hf : ∑ π : Equiv.Perm (Fin r), f π = 0)
    (H : PermTuple i₀ r → ℤ)
    (hH : ∀ g₁ g₂ : PermTuple i₀ r, (∀ k ≠ j₁, g₁ k = g₂ k) → H g₁ = H g₂) :
    ∑ g ∈ Finset.univ.filter (fun g : PermTuple i₀ r ↦ evalPerm i₀ g i a = b),
      f (g j₁) * H g = 0 := by
  let Rest := (k : {k : {j : ι // j ≠ i₀} // k ≠ j₁}) → Equiv.Perm (Fin r)
  let eqv : PermTuple i₀ r ≃ Equiv.Perm (Fin r) × Rest :=
    { toFun := fun g ↦ (g j₁, fun k ↦ g k.1)
      invFun := fun p k ↦ if hk : k = j₁ then p.1 else p.2 ⟨k, hk⟩
      left_inv := fun _ ↦ funext fun k ↦ by dsimp; split_ifs with hk; exacts [hk ▸ rfl, rfl]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (by dsimp; split_ifs with h; exacts [rfl, (h rfl).elim])
        (funext fun ⟨_, hk⟩ ↦ by dsimp; split_ifs with h; exacts [absurd h hk, rfl]) }
  let lift (g' : Rest) : PermTuple i₀ r := eqv.symm (1, g')
  have hagree : ∀ (π : Equiv.Perm (Fin r)) (g' : Rest) (k : {j : ι // j ≠ i₀}),
      k ≠ j₁ → eqv.symm (π, g') k = lift g' k := fun π g' k hk ↦ by
    dsimp [lift, eqv]; split_ifs with h; exacts [absurd h hk, rfl]
  have hcond : ∀ (π : Equiv.Perm (Fin r)) (g' : Rest),
      evalPerm i₀ (eqv.symm (π, g')) i a = evalPerm i₀ (lift g') i a := fun π g' ↦ by
    by_cases hi : i = i₀
    · subst hi; simp
    · have hne : (⟨i, hi⟩ : {j : ι // j ≠ i₀}) ≠ j₁ := fun h ↦ hj₁i (congrArg Subtype.val h).symm
      rw [evalPerm_of_ne hi, evalPerm_of_ne hi, hagree π g' ⟨i, hi⟩ hne]
  rw [Finset.sum_filter, ← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
  have hinner : ∀ π : Equiv.Perm (Fin r),
      ∑ g' : Rest, (if evalPerm i₀ (eqv.symm (π, g')) i a = b
        then f (eqv.symm (π, g') j₁) * H (eqv.symm (π, g')) else 0) =
      f π * ∑ g' : Rest, (if evalPerm i₀ (lift g') i a = b then H (lift g') else 0) := fun π ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g' _ ↦ ?_
    have hj1 : eqv.symm (π, g') j₁ = π := by
      dsimp [eqv]; split_ifs with h; exacts [rfl, (h rfl).elim]
    rw [hcond, hj1, hH (eqv.symm (π, g')) (lift g') (hagree π g')]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun π _ ↦ hinner π, ← Finset.sum_mul, hf, zero_mul]

private lemma card_paired_quadruples_le {ι : Type*} [DecidableEq ι] (J : Finset ι) :
    ((J ×ˢ (J ×ˢ (J ×ˢ J))).filter fun q : ι × ι × ι × ι ↦
      (q.1 = q.2.1 ∨ q.1 = q.2.2.1 ∨ q.1 = q.2.2.2) ∧
      (q.2.1 = q.1 ∨ q.2.1 = q.2.2.1 ∨ q.2.1 = q.2.2.2) ∧
      (q.2.2.1 = q.1 ∨ q.2.2.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2) ∧
      (q.2.2.2 = q.1 ∨ q.2.2.2 = q.2.1 ∨ q.2.2.2 = q.2.2.1)).card ≤ 3 * J.card ^ 2 := by
  let JJ := J ×ˢ J
  let S1 := JJ.image fun p : ι × ι ↦ (p.1, p.1, p.2, p.2)
  let S2 := JJ.image fun p : ι × ι ↦ (p.1, p.2, p.1, p.2)
  let S3 := JJ.image fun p : ι × ι ↦ (p.1, p.2, p.2, p.1)
  have hsub : (J ×ˢ (J ×ˢ (J ×ˢ J))).filter (fun q : ι × ι × ι × ι ↦
      (q.1 = q.2.1 ∨ q.1 = q.2.2.1 ∨ q.1 = q.2.2.2) ∧
      (q.2.1 = q.1 ∨ q.2.1 = q.2.2.1 ∨ q.2.1 = q.2.2.2) ∧
      (q.2.2.1 = q.1 ∨ q.2.2.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2) ∧
      (q.2.2.2 = q.1 ∨ q.2.2.2 = q.2.1 ∨ q.2.2.2 = q.2.2.1)) ⊆ S1 ∪ (S2 ∪ S3) := by
    rintro ⟨x1, x2, x3, x4⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hx1, hx2, hx3, hx4⟩, h1, h2, h3, h4⟩ := hq
    have hdiag : ∀ x ∈ J, (x, x, x, x) ∈ S1 ∪ (S2 ∪ S3) := fun x hx ↦
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, x), Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩)
    simp only [Finset.mem_union, Finset.mem_image, S1, S2, S3, JJ, Finset.mem_product] at hdiag ⊢
    rcases h1 with h12 | h13 | h14
    · rcases h3 with h31 | h32 | h34
      · have hx4' : x4 = x1 := by rcases h4 with h | h | h <;> simp_all
        subst h12 h31 hx4'; exact hdiag x4 hx4
      · have hx4' : x4 = x1 := by rcases h4 with h | h | h <;> simp_all
        subst h12 h32 hx4'; exact hdiag x4 hx4
      · exact .inl ⟨(x1, x3), ⟨hx1, hx3⟩, by simp [h12, h34]⟩
    · rcases h2 with h21 | h23 | h24
      · have hx4' : x4 = x1 := by rcases h4 with h | h | h <;> simp_all
        subst h13 h21 hx4'; exact hdiag x4 hx4
      · have hx4' : x4 = x1 := by rcases h4 with h | h | h <;> simp_all
        subst h13 h23 hx4'; exact hdiag x4 hx4
      · exact .inr (.inl ⟨(x1, x2), ⟨hx1, hx2⟩, by simp [h13, h24]⟩)
    · rcases h2 with h21 | h23 | h24
      · have hx3' : x3 = x1 := by rcases h3 with h | h | h <;> simp_all
        subst h14 h21 hx3'; exact hdiag x3 hx3
      · exact .inr (.inr ⟨(x1, x2), ⟨hx1, hx2⟩, by simp [h14, h23]⟩)
      · have hx3' : x3 = x1 := by rcases h3 with h | h | h <;> simp_all
        subst h14 h24 hx3'; exact hdiag x3 hx3
  calc
    _ ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hsub
    _ ≤ S1.card + (S2.card + S3.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ JJ.card + (JJ.card + JJ.card) :=
      Nat.add_le_add Finset.card_image_le (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    _ = 3 * J.card ^ 2 := by simp [JJ, Finset.card_product]; ring

private lemma sum_adj_fiber_eq_outDegree {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {D : Digraph V} [DecidableRel D.Adj] {part : V → ι} {r : ℕ}
    (hD : D.IsBalancedMultipartite part r) (e : ∀ i : ι, Fin r ≃ {v : V // part v = i})
    {x : V} :
    ∑ j ∈ Finset.univ.erase (part x),
      (Finset.univ.filter fun u : Fin r ↦ D.Adj x (e j u).1).card = D.outDegree x := by
  classical
  rw [outDegree_eq_card_filter]
  let imgJ (j : ι) : Finset V :=
    (Finset.univ.filter fun u : Fin r ↦ D.Adj x (e j u).1).image fun u ↦ (e j u).1
  have hbi : (Finset.univ.filter fun v : V ↦ D.Adj x v) =
      (Finset.univ.erase (part x)).biUnion imgJ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_image, imgJ]
    refine ⟨fun hxv ↦ ⟨part v, ⟨fun hpi ↦
      hD.isMultipartiteTournament.not_adj_of_part_eq hpi.symm hxv, trivial⟩,
      (e (part v)).symm ⟨v, rfl⟩, by simpa using hxv, by simp⟩,
      fun ⟨_, _, _, hxu, h⟩ ↦ h ▸ hxu⟩
  have hdisjJ : Set.PairwiseDisjoint (↑(Finset.univ.erase (part x)) : Set ι) imgJ := by
    intro j₁ _ j₂ _ hj12
    change Disjoint (imgJ j₁) (imgJ j₂)
    rw [Finset.disjoint_left]
    rintro v hv1 hv2
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨u₂, _, hu2⟩ := Finset.mem_image.mp hv2
    exact hj12 ((e j₁ u₁).2.symm.trans ((congrArg part hu2).symm.trans (e j₂ u₂).2))
  have hcardJ : ∀ j : ι,
      (imgJ j).card = (Finset.univ.filter fun u : Fin r ↦ D.Adj x (e j u).1).card := fun j ↦
    Finset.card_image_of_injective _ fun u₁ u₂ hu ↦ (e j).injective (Subtype.ext hu)
  calc
    ∑ j ∈ Finset.univ.erase (part x),
        (Finset.univ.filter fun u : Fin r ↦ D.Adj x (e j u).1).card
      = ∑ j ∈ Finset.univ.erase (part x), (imgJ j).card :=
          Finset.sum_congr rfl fun j _ ↦ (hcardJ j).symm
    _ = ((Finset.univ.erase (part x)).biUnion imgJ).card := (Finset.card_biUnion hdisjJ).symm
    _ = (Finset.univ.filter fun v : V ↦ D.Adj x v).card := by rw [← hbi]

private lemma fourth_moment_slice_bound {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {D : Digraph V} [DecidableRel D.Adj] {part : V → ι} {r c : ℕ}
    (hι : Fintype.card ι = c) (hc : 16 ≤ c) (hD : D.IsBalancedMultipartite part r)
    (hbal : D.IsBalanced) (e : ∀ i : ι, Fin r ≃ {v : V // part v = i}) (i₀ i : ι)
    (a b : Fin r) :
    (c - 4) ^ 4 *
      ((Finset.univ.filter fun g : PermTuple i₀ r ↦ evalPerm i₀ g i a = b).filter
        fun g ↦ 4 * sliceOutDeg D e i₀ g a i ≤ c - 2).card ≤
      768 * c ^ 2 * (Finset.univ.filter fun g : PermTuple i₀ r ↦ evalPerm i₀ g i a = b).card := by
  classical
  -- Step 1: Set up the fiber `Ωs`, centered variables `Z j g = f j (g j)`, and degree balance.
  let Ωs := Finset.univ.filter fun g : PermTuple i₀ r ↦ evalPerm i₀ g i a = b
  let Ωbad := Ωs.filter fun g ↦ 4 * sliceOutDeg D e i₀ g a i ≤ c - 2
  let x : V := (e i b).1
  have hxpart : part x = i := (e i b).2
  let J : Finset ι := Finset.univ.filter fun j : ι ↦ j ≠ i₀ ∧ j ≠ i
  have hJcard : J.card ≤ c := hι ▸ Finset.card_filter_le _ _
  let dj (j : ι) : ℤ := ((Finset.univ.filter fun u : Fin r ↦ D.Adj x (e j u).1).card : ℤ)
  have hdj_bounds : ∀ j : ι, 0 ≤ dj j ∧ dj j ≤ r := fun j ↦
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin r))⟩
  let f (j : ι) (π : Equiv.Perm (Fin r)) : ℤ :=
    (r : ℤ) * (if D.Adj x (e j (π a)).1 then 1 else 0) - dj j
  have hf_bound : ∀ j : ι, ∀ π : Equiv.Perm (Fin r), |f j π| ≤ r := fun j π ↦ by
    have hdj := hdj_bounds j; dsimp [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hf_sum : ∀ j : ι, ∑ π : Equiv.Perm (Fin r), f j π = 0 :=
    fun j ↦ sum_perm_centered_eq_zero a (fun u : Fin r ↦ D.Adj x (e j u).1)
  let Z (j : ι) (g : PermTuple i₀ r) : ℤ :=
    (r : ℤ) * (if D.Adj x (transversalVert e i₀ g a j) then 1 else 0) - dj j
  have hZ_eq : ∀ j (hj : j ∈ J) (g : PermTuple i₀ r),
      Z j g = f j (g ⟨j, (Finset.mem_filter.mp hj).2.1⟩) := fun j hj g ↦ by
    simp [Z, f, transversalVert, evalPerm_of_ne (Finset.mem_filter.mp hj).2.1]
  have hdeg_sum : ∑ j ∈ Finset.univ.erase i, dj j = (D.outDegree x : ℤ) := by
    dsimp only [dj]
    exact_mod_cast hxpart ▸ sum_adj_fiber_eq_outDegree hD e (x := x)
  have h2deg : 2 * ∑ j ∈ Finset.univ.erase i, dj j = (r : ℤ) * ((c : ℤ) - 1) := by
    rw [hdeg_sum]; have hb := (hD.isBalanced_iff_outDegree_eq.mp hbal) x; rw [hι] at hb
    have hsub : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [← hsub]; exact_mod_cast hb
  have hsum_erase : ∀ φ : ι → ℤ,
      ∑ j ∈ Finset.univ.erase i, φ j = (if i ≠ i₀ then φ i₀ else 0) + ∑ j ∈ J, φ j := by
    intro φ; by_cases hi : i = i₀
    · subst hi
      have hJeq : J = Finset.univ.erase i := by ext j; simp [J]
      simp [hJeq]
    · have hJeq : J = (Finset.univ.erase i).erase i₀ := by ext j; simp [J, and_comm]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, hJeq,
        Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩)]
  -- Step 2: Convert the low-outdegree event on `Ωbad` into a fourth-power deviation lower bound.
  have hdev : ∀ g ∈ Ωbad, ((r : ℤ) * ((c : ℤ) - 4)) ^ 4 ≤ 256 * (∑ j ∈ J, Z j g) ^ 4 := by
    intro g hg; obtain ⟨hgΩ, hgbad⟩ := Finset.mem_filter.mp hg
    have hgi : transversalVert e i₀ g a i = x := by
      simp [transversalVert, (Finset.mem_filter.mp hgΩ).2, x]
    let ind (j : ι) : ℤ := if D.Adj x (transversalVert e i₀ g a j) then 1 else 0
    have hind_i : ind i = 0 := by
      dsimp [ind]; rw [hgi]
      exact ite_eq_right_iff.mpr fun h ↦ (hD.isMultipartiteTournament.isLoopless x h).elim
    have hout_split : (sliceOutDeg D e i₀ g a i : ℤ) =
        (if i ≠ i₀ then ind i₀ else 0) + ∑ j ∈ J, ind j := by
      have huniv : (sliceOutDeg D e i₀ g a i : ℤ) = ∑ j : ι, ind j := by
        rw [sliceOutDeg, ← Finset.sum_boole (R := ℤ)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [ind, hgi]
      rw [huniv, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hind_i, zero_add, hsum_erase]
    have hdj_split := hsum_erase dj
    have hsumZ : ∑ j ∈ J, Z j g = (r : ℤ) * (∑ j ∈ J, ind j) - ∑ j ∈ J, dj j := by
      simp only [Z, ind, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htail0 : (0 : ℤ) ≤ if i ≠ i₀ then ind i₀ else 0 := by dsimp [ind]; split_ifs <;> norm_num
    have htaild : (if i ≠ i₀ then dj i₀ else 0) ≤ (r : ℤ) := by
      split_ifs; exacts [(hdj_bounds i₀).2, Nat.cast_nonneg r]
    have h4out : 4 * (sliceOutDeg D e i₀ g a i : ℤ) ≤ (c : ℤ) - 2 := by
      have hsub : ((c - 2 : ℕ) : ℤ) = (c : ℤ) - 2 := Nat.cast_sub (by omega)
      rw [← hsub]; exact_mod_cast hgbad
    have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
    have hlin : (r : ℤ) * ((c : ℤ) - 4) ≤ - (4 * ∑ j ∈ J, Z j g) := by
      have hmul := mul_le_mul_of_nonneg_left h4out hr0; nlinarith
    calc
      ((r : ℤ) * ((c : ℤ) - 4)) ^ 4 ≤ (- (4 * ∑ j ∈ J, Z j g)) ^ 4 :=
        pow_le_pow_left₀ (mul_nonneg hr0 (by omega)) hlin 4
      _ = 256 * (∑ j ∈ J, Z j g) ^ 4 := by ring
  have hmarkov : ((r : ℤ) * ((c : ℤ) - 4)) ^ 4 * (Ωbad.card : ℤ) ≤
      256 * ∑ g ∈ Ωs, (∑ j ∈ J, Z j g) ^ 4 := by
    calc
      ((r : ℤ) * ((c : ℤ) - 4)) ^ 4 * (Ωbad.card : ℤ) =
          ∑ _g ∈ Ωbad, ((r : ℤ) * ((c : ℤ) - 4)) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ g ∈ Ωbad, 256 * (∑ j ∈ J, Z j g) ^ 4 := Finset.sum_le_sum fun g hg ↦ hdev g hg
      _ ≤ ∑ g ∈ Ωs, 256 * (∑ j ∈ J, Z j g) ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun g _ _ ↦ mul_nonneg (by norm_num) (Even.pow_nonneg (by decide) _)
      _ = 256 * ∑ g ∈ Ωs, (∑ j ∈ J, Z j g) ^ 4 := by rw [Finset.mul_sum]
  -- Step 3: Expand the fourth moment over `J⁴` and cancel quadruples with a singleton index.
  let Q := J ×ˢ (J ×ˢ (J ×ˢ J))
  let Paired := Q.filter fun q : ι × ι × ι × ι ↦
    (q.1 = q.2.1 ∨ q.1 = q.2.2.1 ∨ q.1 = q.2.2.2) ∧
    (q.2.1 = q.1 ∨ q.2.1 = q.2.2.1 ∨ q.2.1 = q.2.2.2) ∧
    (q.2.2.1 = q.1 ∨ q.2.2.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2) ∧
    (q.2.2.2 = q.1 ∨ q.2.2.2 = q.2.1 ∨ q.2.2.2 = q.2.2.1)
  have hexpand : ∑ g ∈ Ωs, (∑ j ∈ J, Z j g) ^ 4 =
      ∑ q ∈ Q, ∑ g ∈ Ωs, Z q.1 g * (Z q.2.1 g * (Z q.2.2.1 g * Z q.2.2.2 g)) := by
    have hpow : ∀ g : PermTuple i₀ r,
        (∑ j ∈ J, Z j g) ^ 4 = ∑ q ∈ Q, Z q.1 g * (Z q.2.1 g * (Z q.2.2.1 g * Z q.2.2.2 g)) := by
      intro g; rw [pow_succ, pow_succ, pow_succ, pow_one]
      simp only [Q, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl fun g _ ↦ hpow g, Finset.sum_comm]
  have hvanish : ∀ q ∈ Q, q ∉ Paired →
      ∑ g ∈ Ωs, Z q.1 g * (Z q.2.1 g * (Z q.2.2.1 g * Z q.2.2.2 g)) = 0 := by
    rintro ⟨j1, j2, j3, j4⟩ hq hnp
    simp only [Q, Finset.mem_product] at hq
    obtain ⟨hj1, hj2, hj3, hj4⟩ := hq
    simp only [Paired, Finset.mem_filter, Q, Finset.mem_product, hj1, hj2, hj3, hj4,
      true_and, not_and_or, not_or] at hnp
    have hhelper : ∀ {u v1 v2 v3 : ι}, u ∈ J → v1 ∈ J → v2 ∈ J → v3 ∈ J →
        u ≠ v1 → u ≠ v2 → u ≠ v3 → ∑ g ∈ Ωs, Z u g * (Z v1 g * (Z v2 g * Z v3 g)) = 0 := by
      intro u v1 v2 v3 hu hv1 hv2 hv3 huv1 huv2 huv3
      obtain ⟨_, hu0, hui⟩ := Finset.mem_filter.mp hu
      have hrewrite : ∑ g ∈ Ωs, Z u g * (Z v1 g * (Z v2 g * Z v3 g)) =
          ∑ g ∈ Ωs, f u (g ⟨u, hu0⟩) * (Z v1 g * (Z v2 g * Z v3 g)) :=
        Finset.sum_congr rfl fun g _ ↦ by rw [hZ_eq u hu g]
      rw [hrewrite]
      refine sum_slice_coord_zero i₀ i r a b ⟨u, hu0⟩ hui (f u) (hf_sum u)
        (fun g ↦ Z v1 g * (Z v2 g * Z v3 g)) (fun g₁ g₂ hag ↦ ?_)
      have hz : ∀ {w : ι}, w ∈ J → u ≠ w → Z w g₁ = Z w g₂ := fun {w} hw huw ↦ by
        rw [hZ_eq w hw g₁, hZ_eq w hw g₂, hag _ fun h ↦ huw (congrArg Subtype.val h).symm]
      rw [hz hv1 huv1, hz hv2 huv2, hz hv3 huv3]
    rcases hnp with ⟨h12, h13, h14⟩ | ⟨h21, h23, h24⟩ | ⟨h31, h32, h34⟩ | ⟨h41, h42, h43⟩
    · exact hhelper hj1 hj2 hj3 hj4 h12 h13 h14
    · convert hhelper hj2 hj1 hj3 hj4 h21 h23 h24 using 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · convert hhelper hj3 hj1 hj2 hj4 h31 h32 h34 using 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · convert hhelper hj4 hj1 hj2 hj3 h41 h42 h43 using 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  -- Step 4: Bound each paired quadruple by `|Ωs| * r⁴` and sum over `Paired`.
  have hq_bound : ∀ q ∈ Paired,
      ∑ g ∈ Ωs, Z q.1 g * (Z q.2.1 g * (Z q.2.2.1 g * Z q.2.2.2 g)) ≤
        (Ωs.card : ℤ) * (r : ℤ) ^ 4 := by
    rintro ⟨j1, j2, j3, j4⟩ hq
    simp only [Paired, Q, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hj1, hj2, hj3, hj4⟩, _⟩ := hq
    have hterm : ∀ g ∈ Ωs, Z j1 g * (Z j2 g * (Z j3 g * Z j4 g)) ≤ (r : ℤ) ^ 4 := fun g _ ↦ by
      have hb : ∀ (w : ι), w ∈ J → |Z w g| ≤ (r : ℤ) := fun w hw ↦ by
        rw [hZ_eq w hw g]; exact hf_bound w _
      have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
      calc
        Z j1 g * (Z j2 g * (Z j3 g * Z j4 g)) ≤
            |Z j1 g * (Z j2 g * (Z j3 g * Z j4 g))| := le_abs_self _
        _ = |Z j1 g| * (|Z j2 g| * (|Z j3 g| * |Z j4 g|)) := by simp only [abs_mul]
        _ ≤ (r : ℤ) * ((r : ℤ) * ((r : ℤ) * (r : ℤ))) :=
            mul_le_mul (hb j1 hj1) (mul_le_mul (hb j2 hj2)
              (mul_le_mul (hb j3 hj3) (hb j4 hj4) (abs_nonneg _) hr0)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hr0)
              (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) hr0
        _ = (r : ℤ) ^ 4 := by ring
    calc
      ∑ g ∈ Ωs, Z j1 g * (Z j2 g * (Z j3 g * Z j4 g)) ≤ ∑ _g ∈ Ωs, (r : ℤ) ^ 4 :=
        Finset.sum_le_sum hterm
      _ = (Ωs.card : ℤ) * (r : ℤ) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmoment_le : ∑ g ∈ Ωs, (∑ j ∈ J, Z j g) ^ 4 ≤
      3 * (c : ℤ) ^ 2 * ((Ωs.card : ℤ) * (r : ℤ) ^ 4) := by
    rw [hexpand, ← Finset.sum_filter_add_sum_filter_not Q (fun q ↦ q ∈ Paired)]
    have h0 : ∑ q ∈ Q.filter (fun q ↦ q ∉ Paired),
        ∑ g ∈ Ωs, Z q.1 g * (Z q.2.1 g * (Z q.2.2.1 g * Z q.2.2.2 g)) = 0 :=
      Finset.sum_eq_zero fun q hq ↦
        hvanish q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    have hpeq : Q.filter (fun q ↦ q ∈ Paired) = Paired := by ext q; simp [Paired]
    rw [hpeq, h0, add_zero]
    calc
      ∑ q ∈ Paired, ∑ g ∈ Ωs, Z q.1 g * (Z q.2.1 g * (Z q.2.2.1 g * Z q.2.2.2 g)) ≤
          ∑ _q ∈ Paired, (Ωs.card : ℤ) * (r : ℤ) ^ 4 := Finset.sum_le_sum hq_bound
      _ = (Paired.card : ℤ) * ((Ωs.card : ℤ) * (r : ℤ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (c : ℤ) ^ 2 * ((Ωs.card : ℤ) * (r : ℤ) ^ 4) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg r) 4))
        have hpcard : (Paired.card : ℤ) ≤ 3 * (J.card : ℤ) ^ 2 := by
          exact_mod_cast card_paired_quadruples_le J
        have hjc : (J.card : ℤ) ^ 2 ≤ (c : ℤ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hJcard) 2
        linarith
  -- Step 5: Combine the Markov and fourth-moment bounds and cancel `r⁴ > 0`.
  have hfinal_int : ((r : ℤ) * ((c : ℤ) - 4)) ^ 4 * (Ωbad.card : ℤ) ≤
      (r : ℤ) ^ 4 * (768 * (c : ℤ) ^ 2 * (Ωs.card : ℤ)) := by
    calc
      ((r : ℤ) * ((c : ℤ) - 4)) ^ 4 * (Ωbad.card : ℤ) ≤
          256 * ∑ g ∈ Ωs, (∑ j ∈ J, Z j g) ^ 4 := hmarkov
      _ ≤ 256 * (3 * (c : ℤ) ^ 2 * ((Ωs.card : ℤ) * (r : ℤ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hmoment_le (by norm_num)
      _ = (r : ℤ) ^ 4 * (768 * (c : ℤ) ^ 2 * (Ωs.card : ℤ)) := by ring
  have hr4pos : (0 : ℤ) < (r : ℤ) ^ 4 := pow_pos (Nat.cast_pos.mpr hD.pos_order.1) 4
  have hrewrite_lhs : ((r : ℤ) * ((c : ℤ) - 4)) ^ 4 * (Ωbad.card : ℤ) =
      (r : ℤ) ^ 4 * (((c : ℤ) - 4) ^ 4 * (Ωbad.card : ℤ)) := by ring
  rw [hrewrite_lhs] at hfinal_int
  have hcancel := le_of_mul_le_mul_left hfinal_int hr4pos
  have hsub : ((c - 4 : ℕ) : ℤ) = (c : ℤ) - 4 := Nat.cast_sub (by omega)
  rw [← hsub] at hcancel
  exact_mod_cast hcancel

private lemma fourth_moment_vertex_bound {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {D : Digraph V} [DecidableRel D.Adj] {part : V → ι} {r c : ℕ}
    (hι : Fintype.card ι = c) (hc : 16 ≤ c) (hD : D.IsBalancedMultipartite part r)
    (hbal : D.IsBalanced) (e : ∀ i : ι, Fin r ≃ {v : V // part v = i}) (i₀ i : ι) (a : Fin r) :
    (c - 4) ^ 4 *
      (Finset.univ.filter fun g : PermTuple i₀ r ↦ 4 * sliceOutDeg D e i₀ g a i ≤ c - 2).card ≤
      768 * c ^ 2 * Fintype.card (PermTuple i₀ r) := by
  have huniv_part : (Finset.univ : Finset (PermTuple i₀ r)) = Finset.univ.biUnion fun b : Fin r ↦
      Finset.univ.filter fun g : PermTuple i₀ r ↦ evalPerm i₀ g i a = b := by ext g; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r))
      (fun b : Fin r ↦ Finset.univ.filter fun g : PermTuple i₀ r ↦ evalPerm i₀ g i a = b) :=
    fun _ _ _ _ hb ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hb (h1.symm.trans h2)
  have hbad_part : (Finset.univ.filter fun g : PermTuple i₀ r ↦
      4 * sliceOutDeg D e i₀ g a i ≤ c - 2) =
      Finset.univ.biUnion fun b : Fin r ↦
        (Finset.univ.filter fun g : PermTuple i₀ r ↦ evalPerm i₀ g i a = b).filter
          fun g ↦ 4 * sliceOutDeg D e i₀ g a i ≤ c - 2 := by ext g; simp
  rw [hbad_part, Finset.card_biUnion (fun b₁ _ b₂ _ hb ↦
      (hdisj (Finset.mem_univ b₁) (Finset.mem_univ b₂) hb).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Finset.mul_sum]
  calc
    ∑ b : Fin r, (c - 4) ^ 4 *
        ((Finset.univ.filter fun g : PermTuple i₀ r ↦ evalPerm i₀ g i a = b).filter
          fun g ↦ 4 * sliceOutDeg D e i₀ g a i ≤ c - 2).card ≤
        ∑ b : Fin r, 768 * c ^ 2 *
          (Finset.univ.filter fun g : PermTuple i₀ r ↦ evalPerm i₀ g i a = b).card :=
      Finset.sum_le_sum fun b _ ↦ fourth_moment_slice_bound hι hc hD hbal e i₀ i a b
    _ = 768 * c ^ 2 * Fintype.card (PermTuple i₀ r) := by
      rw [← Finset.mul_sum, ← Finset.card_biUnion hdisj, ← huniv_part, Finset.card_univ]

/-- **Existence of `ST(r)` for all `r ≥ 2`**: for every `r ≥ 2`, there is a threshold `c' ≥ 3`
such that every degree-balanced `r`-balanced `c`-partite tournament with `c ≥ c'` admits a strong
tournament partition. -/
theorem exists_forall_ge_hasStrongTournamentPartition {r : ℕ} (hr : 2 ≤ r) :
    ∃ c' : ℕ, 3 ≤ c' ∧ ∀ ⦃c : ℕ⦄, c' ≤ c →
      ∀ (V ι : Type) [Fintype V] [Fintype ι] (D : Digraph V) (part : V → ι),
        Fintype.card ι = c → D.IsBalancedMultipartite part r → D.IsBalanced →
        D.HasStrongTournamentPartition part := by
  refine ⟨6144 * r + 16, by omega, ?_⟩
  intro c hc V ι _ _ D part hι hD hbal
  classical
  have hc16 : 16 ≤ c := by omega
  obtain ⟨i₀⟩ := hD.isMultipartiteTournament.nontrivial.to_nonempty
  -- Step 1: Parameterize maximal-tournament partitions and define the low-semidegree bad sets.
  let e : ∀ i : ι, Fin r ≃ {v : V // part v = i} := fun i ↦
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hD.card_filter_eq i])
  let BadSet (D' : Digraph V) [DecidableRel D'.Adj] : Finset (PermTuple i₀ r) :=
    Finset.univ.biUnion fun a : Fin r ↦ Finset.univ.biUnion fun i : ι ↦
      Finset.univ.filter fun g ↦ 4 * sliceOutDeg D' e i₀ g a i ≤ c - 2
  let BadAll : Finset (PermTuple i₀ r) := BadSet D ∪ BadSet D.reverse
  -- Step 2: Union-bound `BadSet D` and `BadSet D.reverse` via `fourth_moment_vertex_bound`.
  have hbad_sum : ∀ {D' : Digraph V} [DecidableRel D'.Adj],
      D'.IsBalancedMultipartite part r → D'.IsBalanced →
      (c - 4) ^ 4 * (BadSet D').card ≤ 768 * r * c ^ 3 * Fintype.card (PermTuple i₀ r) := by
    intro D' _ hD' hbal'
    calc
      (c - 4) ^ 4 * (BadSet D').card ≤
          (c - 4) ^ 4 * ∑ a : Fin r, ∑ i : ι,
            (Finset.univ.filter fun g : PermTuple i₀ r ↦
              4 * sliceOutDeg D' e i₀ g a i ≤ c - 2).card :=
        Nat.mul_le_mul_left _ (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
      _ = ∑ a : Fin r, ∑ i : ι, (c - 4) ^ 4 *
            (Finset.univ.filter fun g : PermTuple i₀ r ↦
              4 * sliceOutDeg D' e i₀ g a i ≤ c - 2).card := by simp only [Finset.mul_sum]
      _ ≤ ∑ _a : Fin r, ∑ _i : ι, 768 * c ^ 2 * Fintype.card (PermTuple i₀ r) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦
          fourth_moment_vertex_bound hι hc16 hD' hbal' e i₀ i a
      _ = 768 * r * c ^ 3 * Fintype.card (PermTuple i₀ r) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hι, smul_eq_mul]; ring
  have hbad_all : (c - 4) ^ 4 * BadAll.card ≤
      1536 * r * c ^ 3 * Fintype.card (PermTuple i₀ r) := by
    have h1 := hbad_sum hD hbal
    have h2 := hbad_sum
      (isBalancedMultipartite_reverse_iff.mpr hD) (isBalanced_reverse_iff.mpr hbal)
    have h3 : (c - 4) ^ 4 * BadAll.card ≤
        (c - 4) ^ 4 * ((BadSet D).card + (BadSet D.reverse).card) :=
      Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
    linarith
  -- Step 3: Deduce `BadAll.card < |PermTuple i₀ r|` for `c ≥ 6144 * r + 16` and pick `g ∉ BadAll`.
  have hstrict_coeff : 1536 * r * c ^ 3 < (c - 4) ^ 4 := by
    have h1 : 4 * (1536 * r * c ^ 3) ≤ c ^ 4 := by
      have hrc : 6144 * r ≤ c := by omega
      calc
        4 * (1536 * r * c ^ 3) = (6144 * r) * c ^ 3 := by ring
        _ ≤ c * c ^ 3 := Nat.mul_le_mul_right _ hrc
        _ = c ^ 4 := by ring
    have h81 : 81 * c ^ 4 ≤ 256 * (c - 4) ^ 4 := by
      have hpow : (3 * c) ^ 4 ≤ (4 * (c - 4)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      calc
        81 * c ^ 4 = (3 * c) ^ 4 := by ring
        _ ≤ (4 * (c - 4)) ^ 4 := hpow
        _ = 256 * (c - 4) ^ 4 := by ring
    have hcpos : 0 < c ^ 4 := pow_pos (by omega) 4; omega
  have hcard_lt : BadAll.card < Fintype.card (PermTuple i₀ r) :=
    Nat.lt_of_mul_lt_mul_left
      (lt_of_le_of_lt hbad_all (Nat.mul_lt_mul_of_pos_right hstrict_coeff Fintype.card_pos))
  have hgood_nonempty : (Finset.univ \ BadAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ] at hle; omega
  obtain ⟨g, hg⟩ := hgood_nonempty
  have hg_not_bad : g ∉ BadAll := (Finset.mem_sdiff.mp hg).2
  -- Step 4: Show every transversal part of `maxPartFinpartition e i₀ g` is strongly connected.
  rw [hasStrongTournamentPartition_iff]
  refine ⟨maxPartFinpartition e i₀ g, isMaxTournamentPartition_maxPartFinpartition hD e i₀ g, ?_⟩
  intro S hS; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
  have hT : (D.induce (transversalPart e i₀ g a : Set V)).IsTournament :=
    (isMaxTournamentPartition_maxPartFinpartition hD e i₀ g (transversalPart e i₀ g a) hS).1
  by_contra hns
  have hmin := hT.minSemidegree_le_of_not_isStronglyConnected hns
  have hcard_part : Fintype.card (transversalPart e i₀ g a : Set V) = c :=
    (Fintype.card_coe _).trans
      ((isMaxTournamentPartition_maxPartFinpartition hD e i₀ g
        (transversalPart e i₀ g a) hS).2.trans hι)
  rw [hcard_part] at hmin
  have : Nonempty (transversalPart e i₀ g a : Set V) :=
    ⟨⟨transversalVert e i₀ g a i₀, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩⟩
  have hnot_le : ¬ ((c - 2) / 4 + 1 ≤
      (D.induce (transversalPart e i₀ g a : Set V)).minSemidegree) := by omega
  rw [le_minSemidegree_iff] at hnot_le; push Not at hnot_le
  obtain ⟨⟨v, hv⟩, hdeg_v⟩ := hnot_le
  let i : ι := part v
  have hv_eq : (⟨v, hv⟩ : (transversalPart e i₀ g a : Set V)) =
      ⟨transversalVert e i₀ g a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ :=
    Subtype.ext ((mem_transversalPart_iff e i₀ g a v).mp hv).symm
  rw [hv_eq] at hdeg_v
  by_cases hout :
      (D.induce (transversalPart e i₀ g a : Set V)).outDegree
        ⟨transversalVert e i₀ g a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ ≤
      (c - 2) / 4
  · apply hg_not_bad
    simp only [BadAll, BadSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter]
    exact .inl ⟨a, i, by rw [← induce_outDegree_transversalVert]; omega⟩
  · have hin :
        (D.induce (transversalPart e i₀ g a : Set V)).inDegree
          ⟨transversalVert e i₀ g a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ ≤
        (c - 2) / 4 := by have := hdeg_v (by omega); omega
    apply hg_not_bad
    simp only [BadAll, BadSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter]
    exact .inr ⟨a, i, by
      rw [← induce_outDegree_transversalVert, ← reverse_induce, outDegree_reverse]; omega⟩

/-- Positivity of `stPartitionNumber r` for every `r ≥ 2`. -/
theorem stPartitionNumber_pos_of_two_le {r : ℕ} (hr : 2 ≤ r) : 0 < stPartitionNumber r :=
  lt_of_lt_of_le (by decide)
    (three_le_stPartitionNumber_of_nonempty (exists_forall_ge_hasStrongTournamentPartition hr))

/-- Every degree-balanced `r`-balanced multipartite tournament (`r ≥ 2`) with at least
`stPartitionNumber r` parts admits a strong tournament partition. -/
theorem forall_hasStrongTournamentPartition_of_two_le {V ι : Type*} [Fintype V] [Fintype ι]
    {D : Digraph V} {part : V → ι} {r : ℕ} (hr : 2 ≤ r)
    (hc : stPartitionNumber r ≤ Fintype.card ι)
    (hD : D.IsBalancedMultipartite part r) (hbal : D.IsBalanced) :
    D.HasStrongTournamentPartition part :=
  forall_hasStrongTournamentPartition_of_stPartitionNumber_le
    (stPartitionNumber_pos_of_two_le hr) hc hD hbal

end Existence

end Digraph
