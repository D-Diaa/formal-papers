module

public import PaperLib.InformationTheory.Coding.GroupTesting.NestedProcedure
public import PaperLib.InformationTheory.Coding.GroupTesting.AlphabeticTree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isolation-Tree Compilation and Alphabetic Decomposition of Contaminated Phases

Compilation of binary isolation trees (`BinaryTreeShape U`) with unit-indexed continuations
(`U → PaperLib.InformationTheory.NestedTree U`) into contaminated-mode Sobel–Groll nested
strategies (`PaperLib.InformationTheory.NestedTree.ofIsolationTree`), unordered and ordered
validity/extraction characterizations, pathwise test-count and probability-weighted mass
identities, and the canonical bijection
(`PaperLib.InformationTheory.orderedContaminatedEquivFin`,
`PaperLib.InformationTheory.orderedContaminatedEquiv`,
`PaperLib.InformationTheory.orderedContaminatedDecompositionEquiv`) decomposing ordered contaminated
phases into alphabetic binary trees and suffix binomial continuations with weighted path length
conditional expectation formulas.

## Main declarations

- `PaperLib.InformationTheory.NestedTree.ofIsolationTree`,
  `PaperLib.InformationTheory.NestedTree.ofIsolationTree_congr`,
  `PaperLib.InformationTheory.NestedTree.map_ofIsolationTree`,
  `PaperLib.InformationTheory.NestedTree.map_ofIsolationTree_equiv`,
  `PaperLib.InformationTheory.NestedTree.ofIsolationTree_inj`.
- `PaperLib.InformationTheory.NestedTree.isContaminatedNestedOn_ofIsolationTree`,
  `PaperLib.InformationTheory.NestedTree.isContaminatedNestedOn_ofIsolationTree_iff`,
  `PaperLib.InformationTheory.NestedTree.IsContaminatedNestedOn.exists_ofIsolationTree`,
  `PaperLib.InformationTheory.NestedTree.isOrderedContaminatedOn_ofIsolationTree`,
  `PaperLib.InformationTheory.NestedTree.isOrderedContaminatedOn_ofIsolationTree_iff`,
  `PaperLib.InformationTheory.NestedTree.IsOrderedContaminatedOn.exists_ofIsolationTree`.
- `PaperLib.InformationTheory.NestedTree.numTests_ofIsolationTree`,
  `PaperLib.InformationTheory.NestedTree.contaminatedMassTests_ofIsolationTree`,
  `PaperLib.InformationTheory.NestedTree.IsContaminatedNestedOn.`
  `contaminatedMassTests_ofIsolationTree`.
- `PaperLib.InformationTheory.prefixFin`, `PaperLib.InformationTheory.suffixFin`,
  `PaperLib.InformationTheory.prefixUnits`, `PaperLib.InformationTheory.suffixUnits`,
  `PaperLib.InformationTheory.NestedTree.IsOrderedContaminatedWRT`.
- `PaperLib.InformationTheory.orderedContaminatedEquivFin`,
  `PaperLib.InformationTheory.orderedContaminatedEquiv`,
  `PaperLib.InformationTheory.orderedContaminatedDecompositionEquiv`.
- `PaperLib.InformationTheory.contaminatedWeightsFin`,
  `PaperLib.InformationTheory.contaminatedWeights`,
  `PaperLib.InformationTheory.sum_contaminatedWeights_eq_one`,
  `PaperLib.InformationTheory.contaminatedWeights_mem_Icc`,
  `PaperLib.InformationTheory.numTests_orderedContaminatedEquiv`,
  `PaperLib.InformationTheory.contaminatedMassTests_orderedContaminatedEquiv`,
  `PaperLib.InformationTheory.contaminatedExpectedTests_orderedContaminatedEquiv`.
-/

public section
open scoped BigOperators
namespace PaperLib.InformationTheory
open PaperLib
/-! ### 1. Isolation-Tree Compilation, Validity, Extraction, and Pathwise/Mass Formulas -/
namespace NestedTree
section IsolationBasic
variable {U U' : Type*}

/-- Compile a binary isolation tree `T : BinaryTreeShape U` and unit-indexed continuations
`cont : U → NestedTree U` into a pool-query `NestedTree U`: `.leaf u` executes `cont u`, while
`.branch l r` tests `l.leafLabels.toFinset` and branches to `ofIsolationTree cont l` on `true` and
`ofIsolationTree cont r` on `false`. -/
def ofIsolationTree [DecidableEq U] (cont : U → NestedTree U) : BinaryTreeShape U → NestedTree U
  | .leaf u => cont u
  | .branch l r =>
    .test l.leafLabels.toFinset (ofIsolationTree cont l) (ofIsolationTree cont r)

/-- Definitional unfolding of `PaperLib.InformationTheory.NestedTree.ofIsolationTree`. -/
theorem ofIsolationTree_def [DecidableEq U] (cont : U → NestedTree U) (T : BinaryTreeShape U) :
    ofIsolationTree cont T = match T with
      | .leaf u => cont u
      | .branch l r =>
        .test l.leafLabels.toFinset (ofIsolationTree cont l) (ofIsolationTree cont r) := by
  cases T <;> rfl

@[simp, grind =] theorem ofIsolationTree_leaf [DecidableEq U] (cont : U → NestedTree U) (u : U) :
    ofIsolationTree cont (.leaf u) = cont u := by rfl

@[simp, grind =] theorem ofIsolationTree_branch [DecidableEq U] (cont : U → NestedTree U)
    (l r : BinaryTreeShape U) :
    ofIsolationTree cont (.branch l r) =
      .test l.leafLabels.toFinset (ofIsolationTree cont l) (ofIsolationTree cont r) := by rfl

/-- `ofIsolationTree cont T` depends on `cont` only at leaf labels occurring in `T`. -/
theorem ofIsolationTree_congr [DecidableEq U] {cont₁ cont₂ : U → NestedTree U}
    {T : BinaryTreeShape U} (h : ∀ u ∈ T.leafLabels, cont₁ u = cont₂ u) :
    ofIsolationTree cont₁ T = ofIsolationTree cont₂ T := by induction T with
  | leaf u => exact h u (by simp)
  | branch l r ihl ihr =>
    exact congrArg₂ (test _)
      (ihl fun u hu ↦ h u (by simp [hu])) (ihr fun u hu ↦ h u (by simp [hu]))

private lemma toFinset_map_embedding [DecidableEq U] [DecidableEq U'] (e : U ↪ U') (L : List U) :
    (L.map e).toFinset = L.toFinset.map e := by ext; simp

/-- Functoriality of `ofIsolationTree` along an injective unit embedding `e : U ↪ U'`. -/
theorem map_ofIsolationTree [DecidableEq U] [DecidableEq U'] (e : U ↪ U')
    {cont : U → NestedTree U} {cont' : U' → NestedTree U'} {T : BinaryTreeShape U}
    (hcont : ∀ u ∈ T.leafLabels, (cont u).map e = cont' (e u)) :
    (ofIsolationTree cont T).map e = ofIsolationTree cont' (BinaryTreeShape.map e T) := by
  induction T with
  | leaf u =>
    rw [ofIsolationTree_leaf, BinaryTreeShape.map_leaf, ofIsolationTree_leaf]
    exact hcont u (by simp)
  | branch l r ihl ihr =>
    simp only [ofIsolationTree_branch, map_test, BinaryTreeShape.map_branch,
      BinaryTreeShape.leafLabels_map, toFinset_map_embedding]
    exact congrArg₂ (test _)
      (ihl fun u hu ↦ hcont u (by simp [hu])) (ihr fun u hu ↦ hcont u (by simp [hu]))

/-- Pushing `ofIsolationTree cont T` along `e : U ≃ U'` maps both `T` and `cont`. -/
theorem map_ofIsolationTree_equiv [DecidableEq U] [DecidableEq U'] (e : U ≃ U')
    (cont : U → NestedTree U) (T : BinaryTreeShape U) :
    (ofIsolationTree cont T).map e.toEmbedding =
      ofIsolationTree (fun u' ↦ (cont (e.symm u')).map e.toEmbedding)
        (BinaryTreeShape.map e T) := map_ofIsolationTree e.toEmbedding fun _ _ ↦ by simp

private lemma sdiff_toFinset_append [DecidableEq U] {L₁ L₂ : List U}
    (hd : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b) :
    (L₁ ++ L₂).toFinset \ L₁.toFinset = L₂.toFinset := by
  ext x; simp only [List.toFinset_append, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
  exact ⟨fun ⟨hx, hnl⟩ ↦ hx.resolve_left hnl,
    fun hxr ↦ ⟨Or.inr hxr, fun hxl ↦ hd x hxl x hxr rfl⟩⟩

/-- Injectivity of `ofIsolationTree` on duplicate-free isolation trees with the same leaf set. -/
theorem ofIsolationTree_inj [DecidableEq U] {cont₁ cont₂ : U → NestedTree U}
    {T₁ T₂ : BinaryTreeShape U} (hnd₁ : T₁.leafLabels.Nodup) (hnd₂ : T₂.leafLabels.Nodup)
    (hset : T₁.leafLabels.toFinset = T₂.leafLabels.toFinset)
    (heq : ofIsolationTree cont₁ T₁ = ofIsolationTree cont₂ T₂) :
    T₁ = T₂ ∧ ∀ u ∈ T₁.leafLabels, cont₁ u = cont₂ u := by induction T₁ generalizing T₂ with
  | leaf u₁ =>
    have hcard₂ : T₂.leafLabels.length = 1 := by
      rw [← List.toFinset_card_of_nodup hnd₂, ← hset]; simp
    obtain ⟨u₂, rfl⟩ := (BinaryTreeShape.numBranches_eq_zero_iff T₂).mp (by
      have hlen := T₂.length_leafLabels_eq_numBranches_add_one; omega)
    obtain rfl : u₁ = u₂ := by simpa using hset
    exact ⟨rfl, fun u hu ↦ by simpa [List.mem_singleton.mp hu] using heq⟩
  | branch l₁ r₁ ihl ihr =>
    have hlen₁ : 2 ≤ (BinaryTreeShape.branch l₁ r₁).leafLabels.length := by
      rw [BinaryTreeShape.leafLabels_branch, List.length_append,
        l₁.length_leafLabels_eq_numBranches_add_one,
        r₁.length_leafLabels_eq_numBranches_add_one]; omega
    have hlen₂ : 2 ≤ T₂.leafLabels.length := by
      rw [← List.toFinset_card_of_nodup hnd₂, ← hset, List.toFinset_card_of_nodup hnd₁]; exact hlen₁
    cases T₂ with
    | leaf _ => simp at hlen₂
    | branch l₂ r₂ =>
      obtain ⟨hlset, hleq, hreq⟩ := test.inj heq
      obtain ⟨hl₁, hr₁, hd₁⟩ := List.nodup_append.mp hnd₁
      obtain ⟨hl₂, hr₂, hd₂⟩ := List.nodup_append.mp hnd₂
      have hrset : r₁.leafLabels.toFinset = r₂.leafLabels.toFinset := by
        rw [← sdiff_toFinset_append hd₁, ← sdiff_toFinset_append hd₂]
        exact congrArg₂ (· \ ·) hset hlset
      obtain ⟨rfl, hcl⟩ := ihl hl₁ hl₂ hlset hleq
      obtain ⟨rfl, hcr⟩ := ihr hr₁ hr₂ hrset hreq
      exact ⟨rfl, fun u hu ↦ (List.mem_append.mp hu).elim (hcl u) (hcr u)⟩

end IsolationBasic

section IsolationValidity
variable {U : Type*}

private lemma sdiff_sdiff_union [DecidableEq U] (B A C : Finset U) :
    (B \ A) \ C = B \ (A ∪ C) := by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

private lemma leaf_eq_of_length_eq_one {α : Type*} {T : BinaryTreeShape α}
    (h : T.leafLabels.length = 1) : ∃ u : α, T = .leaf u :=
  (BinaryTreeShape.numBranches_eq_zero_iff T).mp (by
    have hlen := T.length_leafLabels_eq_numBranches_add_one; omega)

private lemma forall_fin_singleton_take_iff [DecidableEq U] (u₀ : U) (P : U → Finset U → Prop) :
    (∀ idx : Fin [u₀].length, P ([u₀][idx]) (([u₀].take (idx.1 + 1)).toFinset)) ↔ P u₀ {u₀} := by
  refine ⟨fun h ↦ by simpa using h ⟨0, by simp⟩, fun h idx ↦ ?_⟩
  obtain rfl : idx = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp idx.2)
  simpa using h

private lemma take_append_add_toFinset [DecidableEq U] (L₁ L₂ : List U) (m : ℕ) :
    ((L₁ ++ L₂).take (L₁.length + m)).toFinset = L₁.toFinset ∪ (L₂.take m).toFinset := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right L₁.length m),
    Nat.add_sub_cancel_left, List.toFinset_append]

private lemma forall_fin_append_take_iff [DecidableEq U] (L₁ L₂ : List U)
    (P : U → Finset U → Prop) :
    (∀ idx : Fin (L₁ ++ L₂).length,
      P ((L₁ ++ L₂)[idx]) (((L₁ ++ L₂).take (idx.1 + 1)).toFinset)) ↔
    (∀ idx : Fin L₁.length, P (L₁[idx]) ((L₁.take (idx.1 + 1)).toFinset)) ∧
      (∀ j : Fin L₂.length, P (L₂[j]) (L₁.toFinset ∪ (L₂.take (j.1 + 1)).toFinset)) := by
  refine ⟨fun hall ↦ ⟨fun idx ↦ ?_, fun j ↦ ?_⟩, fun ⟨hl, hr⟩ idx ↦ ?_⟩
  · let idx' : Fin (L₁ ++ L₂).length := ⟨idx.1, by simp; omega⟩
    have hget : (L₁ ++ L₂)[idx'] = L₁[idx] := List.getElem_append_left idx.2
    have htake : (L₁ ++ L₂).take (idx'.1 + 1) = L₁.take (idx.1 + 1) :=
      List.take_append_of_le_length (by dsimp [idx']; omega)
    have hspec := hall idx'; rwa [hget, htake] at hspec
  · let idx' : Fin (L₁ ++ L₂).length := ⟨L₁.length + j.1, by simp⟩
    have hget : (L₁ ++ L₂)[idx'] = L₂[j] := by
      change (L₁ ++ L₂)[L₁.length + j.1] = L₂[j.1]; simp [List.getElem_append_right]
    have htake : ((L₁ ++ L₂).take (idx'.1 + 1)).toFinset =
        L₁.toFinset ∪ (L₂.take (j.1 + 1)).toFinset := take_append_add_toFinset L₁ L₂ (j.1 + 1)
    have hspec := hall idx'; rwa [hget, htake] at hspec
  · by_cases hlt : idx.1 < L₁.length
    · have hget : (L₁ ++ L₂)[idx] = L₁[idx.1]'hlt := List.getElem_append_left hlt
      have htake : (L₁ ++ L₂).take (idx.1 + 1) = L₁.take (idx.1 + 1) :=
        List.take_append_of_le_length (by omega)
      rw [hget, htake]; exact hl ⟨idx.1, hlt⟩
    · have hbound : idx.1 < L₁.length + L₂.length := by simpa using idx.2
      let j : Fin L₂.length := ⟨idx.1 - L₁.length, by omega⟩
      have hget : (L₁ ++ L₂)[idx] = L₂[j] := List.getElem_append_right (by omega)
      have htake : ((L₁ ++ L₂).take (idx.1 + 1)).toFinset =
          L₁.toFinset ∪ (L₂.take (j.1 + 1)).toFinset := by
        rw [show idx.1 + 1 = L₁.length + (j.1 + 1) by dsimp [j]; omega]
        exact take_append_add_toFinset L₁ L₂ (j.1 + 1)
      rw [hget, htake]; exact hr j

/-- Exact equivalence between contaminated-mode validity of `ofIsolationTree cont T` on `(B, I)`
and binomial-mode validity of each leaf continuation `cont (T.leafLabels[idx])`. -/
theorem isContaminatedNestedOn_ofIsolationTree_iff [DecidableEq U] {B I : Finset U}
    {cont : U → NestedTree U} {T : BinaryTreeShape U} (hnd : T.leafLabels.Nodup)
    (hlen : 2 ≤ T.leafLabels.length) (hI : T.leafLabels.toFinset = I) (hIB : I ⊆ B) :
    (ofIsolationTree cont T).IsContaminatedNestedOn B I ↔
      ∀ idx : Fin T.leafLabels.length, (cont (T.leafLabels[idx])).IsBinomialNestedOn
          (B \ (T.leafLabels.take (idx.1 + 1)).toFinset) := by induction T generalizing B I with
  | leaf _ => simp at hlen
  | branch l r ihl ihr =>
    obtain ⟨hl_nd, hr_nd, hdisj⟩ := List.nodup_append.mp hnd
    let I₁ := l.leafLabels.toFinset; let I₂ := r.leafLabels.toFinset
    have hI_union : I = I₁ ∪ I₂ := by
      rw [← hI, BinaryTreeShape.leafLabels_branch, List.toFinset_append]
    have hI_sdiff : I \ I₁ = I₂ := by rw [← hI]; exact sdiff_toFinset_append hdisj
    have hcard₁ : I₁.card = l.leafLabels.length := List.toFinset_card_of_nodup hl_nd
    have hcard₂ : I₂.card = r.leafLabels.length := List.toFinset_card_of_nodup hr_nd
    have hlen_l : 1 ≤ l.leafLabels.length := by
      have h := l.length_leafLabels_eq_numBranches_add_one; omega
    have hlen_r : 1 ≤ r.leafLabels.length := by
      have h := r.length_leafLabels_eq_numBranches_add_one; omega
    have hI₁_ne : I₁.Nonempty := Finset.card_pos.mp (by omega)
    have hI₂_ne : I₂.Nonempty := Finset.card_pos.mp (by omega)
    have hI₁_ssub : I₁ ⊂ I := ⟨hI_union ▸ Finset.subset_union_left, fun h ↦
      Finset.not_nonempty_empty (by rwa [← Finset.sdiff_eq_empty_iff_subset.mpr h, hI_sdiff])⟩
    have hI_card : 2 ≤ I.card := by rw [← hI, List.toFinset_card_of_nodup hnd]; exact hlen
    rw [ofIsolationTree_branch, isContaminatedNestedOn_iff, isContaminatedNestedAux_test]
    simp only [hIB, hI_card, show l.leafLabels.toFinset = I₁ from rfl, hI₁_ne, hI₁_ssub, hI_sdiff,
      true_and]
    refine (and_congr ?_ ?_).trans (forall_fin_append_take_iff l.leafLabels r.leafLabels
      fun u S ↦ (cont u).IsBinomialNestedOn (B \ S)).symm
    · split_ifs with hc1
      · obtain ⟨u₀, rfl⟩ := leaf_eq_of_length_eq_one (hcard₁.symm.trans hc1)
        simp [I₁]
      · have hlI₁ : I₁ ⊆ B := hI₁_ssub.subset.trans hIB
        rw [show (ofIsolationTree cont l).IsContaminatedNestedAux B I₁ ↔
            (ofIsolationTree cont l).IsContaminatedNestedOn B I₁ by
          simp [isContaminatedNestedOn_iff, hlI₁, show 2 ≤ I₁.card by omega]]
        exact ihl hl_nd (by omega) rfl hlI₁
    · split_ifs with hc2
      · obtain ⟨uStar, rfl⟩ := leaf_eq_of_length_eq_one (hcard₂.symm.trans hc2)
        have hiu : I = I₁ ∪ {uStar} := by simpa [I₂] using hI_union
        rw [hiu]; exact (forall_fin_singleton_take_iff uStar
          fun u S ↦ (cont u).IsBinomialNestedOn (B \ (I₁ ∪ S))).symm
      · have hrB : I₂ ⊆ B \ I₁ := hI_sdiff ▸ Finset.sdiff_subset_sdiff hIB Finset.Subset.rfl
        rw [show (ofIsolationTree cont r).IsContaminatedNestedAux (B \ I₁) I₂ ↔
            (ofIsolationTree cont r).IsContaminatedNestedOn (B \ I₁) I₂ by
          simp [isContaminatedNestedOn_iff, hrB, show 2 ≤ I₂.card by omega],
          ihr hr_nd (by omega) rfl hrB]
        exact forall_congr' fun j ↦ by rw [sdiff_sdiff_union]

/-- Compiling a duplicate-free isolation tree `T` with ≥ 2 leaves on `I ⊆ B` and valid suffix
binomial continuations yields a valid contaminated-mode strategy `IsContaminatedNestedOn B I`. -/
theorem isContaminatedNestedOn_ofIsolationTree [DecidableEq U] {B I : Finset U}
    {cont : U → NestedTree U} {T : BinaryTreeShape U} (hnd : T.leafLabels.Nodup)
    (hlen : 2 ≤ T.leafLabels.length) (hI : T.leafLabels.toFinset = I) (hIB : I ⊆ B)
    (hcont : ∀ idx : Fin T.leafLabels.length, (cont (T.leafLabels[idx])).IsBinomialNestedOn
        (B \ (T.leafLabels.take (idx.1 + 1)).toFinset)) :
    (ofIsolationTree cont T).IsContaminatedNestedOn B I :=
  (isContaminatedNestedOn_ofIsolationTree_iff hnd hlen hI hIB).mpr hcont

private lemma exists_ofIsolationTree_aux [DecidableEq U] (t : NestedTree U) :
    ∀ B I : Finset U, t.IsContaminatedNestedOn B I →
      ∃ (T : BinaryTreeShape U) (cont : U → NestedTree U),
        T.leafLabels.Nodup ∧ T.leafLabels.toFinset = I ∧ t = ofIsolationTree cont T := by
  induction t with
  | stop => intro B I ht; exact False.elim (not_isContaminatedNestedOn_stop B I ht)
  | test I₁ pos neg ih₁ ih₂ =>
    intro B I ht; obtain ⟨hIB, _, haux⟩ := isContaminatedNestedOn_iff.mp ht
    obtain ⟨hne, hssub, hpos, hneg⟩ := (isContaminatedNestedAux_test B I I₁ pos neg).mp haux
    obtain ⟨T_L, cont_L, hndL, hsetL, hpos_eq⟩ :
        ∃ (T_L : BinaryTreeShape U) (cont_L : U → NestedTree U),
          T_L.leafLabels.Nodup ∧ T_L.leafLabels.toFinset = I₁ ∧
            pos = ofIsolationTree cont_L T_L := by
      split_ifs at hpos with hc1
      · obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp hc1
        exact ⟨.leaf u₀, fun _ ↦ pos, by simp, by simp, rfl⟩
      · exact ih₁ B I₁ (isContaminatedNestedOn_iff.mpr
          ⟨hssub.subset.trans hIB, by have := Finset.one_le_card.mpr hne; omega, hpos⟩)
    obtain ⟨T_R, cont_R, hndR, hsetR, hneg_eq⟩ :
        ∃ (T_R : BinaryTreeShape U) (cont_R : U → NestedTree U),
          T_R.leafLabels.Nodup ∧ T_R.leafLabels.toFinset = I \ I₁ ∧
            neg = ofIsolationTree cont_R T_R := by
      split_ifs at hneg with hc2
      · obtain ⟨uStar, huStar⟩ := Finset.card_eq_one.mp hc2
        exact ⟨.leaf uStar, fun _ ↦ neg, by simp, by simp [huStar], rfl⟩
      · have hne2 : (I \ I₁).Nonempty := Finset.sdiff_nonempty.mpr hssub.not_subset
        exact ih₂ (B \ I₁) (I \ I₁) (isContaminatedNestedOn_iff.mpr
          ⟨Finset.sdiff_subset_sdiff hIB Finset.Subset.rfl,
            by have := Finset.one_le_card.mpr hne2; omega, hneg⟩)
    refine ⟨.branch T_L T_R, fun u ↦ if u ∈ I₁ then cont_L u else cont_R u, ?_, ?_, ?_⟩
    · rw [BinaryTreeShape.leafLabels_branch, List.nodup_append]
      refine ⟨hndL, hndR, fun a ha b hb hab ↦ ?_⟩
      subst hab
      exact (Finset.mem_sdiff.mp (hsetR ▸ List.mem_toFinset.mpr hb)).2
        (hsetL ▸ List.mem_toFinset.mpr ha)
    · rw [BinaryTreeShape.leafLabels_branch, List.toFinset_append, hsetL, hsetR,
        Finset.union_sdiff_of_subset hssub.subset]
    · rw [ofIsolationTree_branch, hsetL, hpos_eq, hneg_eq]
      exact congrArg₂ (test I₁)
        (ofIsolationTree_congr fun u hu ↦ by simp [hsetL ▸ List.mem_toFinset.mpr hu])
        (ofIsolationTree_congr fun u hu ↦ by
          simp [(Finset.mem_sdiff.mp (hsetR ▸ List.mem_toFinset.mpr hu)).2])

/-- Every valid contaminated-mode strategy `t` on `(B, I)` decomposes as `ofIsolationTree cont T`
for a duplicate-free binary isolation tree `T` with leaf set `I` and valid suffix binomial
continuations. -/
theorem IsContaminatedNestedOn.exists_ofIsolationTree [DecidableEq U] {B I : Finset U}
    {t : NestedTree U} (ht : t.IsContaminatedNestedOn B I) :
    ∃ (T : BinaryTreeShape U) (cont : U → NestedTree U), T.leafLabels.Nodup ∧
      T.leafLabels.length = I.card ∧ T.leafLabels.toFinset = I ∧
      (∀ idx : Fin T.leafLabels.length, (cont (T.leafLabels[idx])).IsBinomialNestedOn
          (B \ (T.leafLabels.take (idx.1 + 1)).toFinset)) ∧
      t = ofIsolationTree cont T := by
  obtain ⟨T, cont, hnd, hset, rfl⟩ := exists_ofIsolationTree_aux t B I ht
  have hlen : T.leafLabels.length = I.card := by rw [← hset, List.toFinset_card_of_nodup hnd]
  have hht := isContaminatedNestedOn_iff.mp ht
  exact ⟨T, cont, hnd, hlen, hset,
    (isContaminatedNestedOn_ofIsolationTree_iff hnd (hlen ▸ hht.2.1) hset hht.1).mp ht, rfl⟩

end IsolationValidity

section OrderedIsolationValidity
variable {U : Type*} [LinearOrder U]

private lemma isChain_lt_iff_pairwise_lt (L : List U) :
    L.IsChain (· < ·) ↔ L.Pairwise (· < ·) := by
  rw [List.isChain_iff_getElem, List.pairwise_iff_getElem]
  refine ⟨fun hc i j _ hj hij ↦ ?_, fun hp i hi ↦ hp i (i + 1) (by omega) hi (Nat.lt_succ_self i)⟩
  induction j, hij using Nat.le_induction with
  | base => exact hc i (by omega)
  | succ m _ ihm => exact (ihm (by omega)).trans (hc m (by omega))

private lemma nodup_of_isAlphabetic {T : BinaryTreeShape U} (hT : BinaryTreeShape.IsAlphabetic T) :
    T.leafLabels.Nodup :=
  ((isChain_lt_iff_pairwise_lt T.leafLabels).mp (BinaryTreeShape.isAlphabetic_iff.mp hT)).imp
    ne_of_lt

/-- Exact equivalence between ordered contaminated-mode validity of `ofIsolationTree cont T` on
`(B, I)` (for an alphabetic tree `T` with leaf set `I`) and ordered binomial-mode validity of each
leaf continuation `cont (T.leafLabels[idx])`. -/
theorem isOrderedContaminatedOn_ofIsolationTree_iff {B I : Finset U}
    {cont : U → NestedTree U} {T : BinaryTreeShape U} (hT : BinaryTreeShape.IsAlphabetic T)
    (hlen : 2 ≤ T.leafLabels.length) (hI : T.leafLabels.toFinset = I) (hIB : I ⊆ B) :
    (ofIsolationTree cont T).IsOrderedContaminatedOn B I ↔
      ∀ idx : Fin T.leafLabels.length,
        (cont (T.leafLabels[idx])).IsOrderedBinomialOn
          (B \ (T.leafLabels.take (idx.1 + 1)).toFinset) := by
  induction T generalizing B I with
  | leaf _ => simp at hlen
  | branch l r ihl ihr =>
    have hnd := nodup_of_isAlphabetic hT
    obtain ⟨hpwL, hpwR, hltLR⟩ := List.pairwise_append.mp
      ((isChain_lt_iff_pairwise_lt _).mp (BinaryTreeShape.isAlphabetic_iff.mp hT))
    have hl_alpha : BinaryTreeShape.IsAlphabetic l :=
      BinaryTreeShape.isAlphabetic_iff.mpr ((isChain_lt_iff_pairwise_lt _).mpr hpwL)
    have hr_alpha : BinaryTreeShape.IsAlphabetic r :=
      BinaryTreeShape.isAlphabetic_iff.mpr ((isChain_lt_iff_pairwise_lt _).mpr hpwR)
    let I₁ := l.leafLabels.toFinset; let I₂ := r.leafLabels.toFinset
    have hI_union : I = I₁ ∪ I₂ := by
      rw [← hI, BinaryTreeShape.leafLabels_branch, List.toFinset_append]
    have hI_sdiff : I \ I₁ = I₂ := by
      rw [← hI]; exact sdiff_toFinset_append fun a ha b hb ↦ ne_of_lt (hltLR a ha b hb)
    have hcard₁ : I₁.card = l.leafLabels.length :=
      List.toFinset_card_of_nodup (nodup_of_isAlphabetic hl_alpha)
    have hcard₂ : I₂.card = r.leafLabels.length :=
      List.toFinset_card_of_nodup (nodup_of_isAlphabetic hr_alpha)
    have hlen_l : 1 ≤ l.leafLabels.length := by
      have h := l.length_leafLabels_eq_numBranches_add_one; omega
    have hlen_r : 1 ≤ r.leafLabels.length := by
      have h := r.length_leafLabels_eq_numBranches_add_one; omega
    have hI₁_ne : I₁.Nonempty := Finset.card_pos.mp (by omega)
    have hI₂_ne : I₂.Nonempty := Finset.card_pos.mp (by omega)
    have hI₁_ssub : I₁ ⊂ I := ⟨hI_union ▸ Finset.subset_union_left, fun h ↦
      Finset.not_nonempty_empty (by rwa [← Finset.sdiff_eq_empty_iff_subset.mpr h, hI_sdiff])⟩
    have hI₁_pref : IsLeftmostPrefix I I₁ := isLeftmostPrefix_iff.mpr
      ⟨hI₁_ssub.subset, fun a ha b hb hab ↦ (Finset.mem_union.mp (hI_union ▸ ha)).elim id
        fun ha₂ ↦ absurd (hltLR b (List.mem_toFinset.mp hb) a (List.mem_toFinset.mp ha₂))
          (not_lt_of_ge hab)⟩
    have hI_card : 2 ≤ I.card := by rw [← hI, List.toFinset_card_of_nodup hnd]; exact hlen
    rw [ofIsolationTree_branch, isOrderedContaminatedOn_iff, isOrderedContaminatedAux_test]
    simp only [hIB, hI_card, show l.leafLabels.toFinset = I₁ from rfl, hI₁_ne, hI₁_ssub, hI₁_pref,
      hI_sdiff, true_and]
    refine (and_congr ?_ ?_).trans (forall_fin_append_take_iff l.leafLabels r.leafLabels
      fun u S ↦ (cont u).IsOrderedBinomialOn (B \ S)).symm
    · split_ifs with hc1
      · obtain ⟨u₀, rfl⟩ := leaf_eq_of_length_eq_one (hcard₁.symm.trans hc1)
        simp [I₁]
      · have hlI₁ : I₁ ⊆ B := hI₁_ssub.subset.trans hIB
        rw [show (ofIsolationTree cont l).IsOrderedContaminatedAux B I₁ ↔
            (ofIsolationTree cont l).IsOrderedContaminatedOn B I₁ by
          simp [isOrderedContaminatedOn_iff, hlI₁, show 2 ≤ I₁.card by omega]]
        exact ihl hl_alpha (by omega) rfl hlI₁
    · split_ifs with hc2
      · obtain ⟨uStar, rfl⟩ := leaf_eq_of_length_eq_one (hcard₂.symm.trans hc2)
        have hiu : I = I₁ ∪ {uStar} := by simpa [I₂] using hI_union
        rw [hiu]; exact (forall_fin_singleton_take_iff uStar
          fun u S ↦ (cont u).IsOrderedBinomialOn (B \ (I₁ ∪ S))).symm
      · have hrB : I₂ ⊆ B \ I₁ := hI_sdiff ▸ Finset.sdiff_subset_sdiff hIB Finset.Subset.rfl
        rw [show (ofIsolationTree cont r).IsOrderedContaminatedAux (B \ I₁) I₂ ↔
            (ofIsolationTree cont r).IsOrderedContaminatedOn (B \ I₁) I₂ by
          simp [isOrderedContaminatedOn_iff, hrB, show 2 ≤ I₂.card by omega],
          ihr hr_alpha (by omega) rfl hrB]
        exact forall_congr' fun j ↦ by rw [sdiff_sdiff_union]

/-- Compiling an alphabetic binary tree `T` with ≥ 2 leaves on `I ⊆ B` and ordered binomial
continuations yields an ordered contaminated-mode strategy `IsOrderedContaminatedOn B I`. -/
theorem isOrderedContaminatedOn_ofIsolationTree {B I : Finset U}
    {cont : U → NestedTree U} {T : BinaryTreeShape U} (hT : BinaryTreeShape.IsAlphabetic T)
    (hlen : 2 ≤ T.leafLabels.length) (hI : T.leafLabels.toFinset = I) (hIB : I ⊆ B)
    (hcont : ∀ idx : Fin T.leafLabels.length,
      (cont (T.leafLabels[idx])).IsOrderedBinomialOn
        (B \ (T.leafLabels.take (idx.1 + 1)).toFinset)) :
    (ofIsolationTree cont T).IsOrderedContaminatedOn B I :=
  (isOrderedContaminatedOn_ofIsolationTree_iff hT hlen hI hIB).mpr hcont

private lemma exists_ordered_ofIsolationTree_aux (t : NestedTree U) :
    ∀ B I : Finset U, t.IsOrderedContaminatedOn B I →
      ∃ (T : BinaryTreeShape U) (cont : U → NestedTree U),
        BinaryTreeShape.IsAlphabetic T ∧ T.leafLabels.toFinset = I ∧
          t = ofIsolationTree cont T := by
  induction t with
  | stop =>
    intro B I ht; exact False.elim (not_isContaminatedNestedOn_stop B I ht.isContaminatedNestedOn)
  | test I₁ pos neg ih₁ ih₂ =>
    intro B I ht; obtain ⟨hIB, _, haux⟩ := isOrderedContaminatedOn_iff.mp ht
    obtain ⟨hne, hssub, hpref, hpos, hneg⟩ :=
      (isOrderedContaminatedAux_test B I I₁ pos neg).mp haux
    obtain ⟨T_L, cont_L, halL, hsetL, hpos_eq⟩ :
        ∃ (T_L : BinaryTreeShape U) (cont_L : U → NestedTree U),
          BinaryTreeShape.IsAlphabetic T_L ∧ T_L.leafLabels.toFinset = I₁ ∧
            pos = ofIsolationTree cont_L T_L := by
      split_ifs at hpos with hc1
      · obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp hc1
        exact ⟨.leaf u₀, fun _ ↦ pos, BinaryTreeShape.isAlphabetic_iff.mpr (by simp), by simp, rfl⟩
      · exact ih₁ B I₁ (isOrderedContaminatedOn_iff.mpr
          ⟨hssub.subset.trans hIB, by have := Finset.one_le_card.mpr hne; omega, hpos⟩)
    obtain ⟨T_R, cont_R, halR, hsetR, hneg_eq⟩ :
        ∃ (T_R : BinaryTreeShape U) (cont_R : U → NestedTree U),
          BinaryTreeShape.IsAlphabetic T_R ∧ T_R.leafLabels.toFinset = I \ I₁ ∧
            neg = ofIsolationTree cont_R T_R := by
      split_ifs at hneg with hc2
      · obtain ⟨uStar, huStar⟩ := Finset.card_eq_one.mp hc2
        exact ⟨.leaf uStar, fun _ ↦ neg,
          BinaryTreeShape.isAlphabetic_iff.mpr (by simp), by simp [huStar], rfl⟩
      · have hne2 : (I \ I₁).Nonempty := Finset.sdiff_nonempty.mpr hssub.not_subset
        exact ih₂ (B \ I₁) (I \ I₁) (isOrderedContaminatedOn_iff.mpr
          ⟨Finset.sdiff_subset_sdiff hIB Finset.Subset.rfl,
            by have := Finset.one_le_card.mpr hne2; omega, hneg⟩)
    refine ⟨.branch T_L T_R, fun u ↦ if u ∈ I₁ then cont_L u else cont_R u, ?_, ?_, ?_⟩
    · rw [BinaryTreeShape.isAlphabetic_iff, isChain_lt_iff_pairwise_lt,
        BinaryTreeShape.leafLabels_branch, List.pairwise_append]
      refine ⟨(isChain_lt_iff_pairwise_lt _).mp (BinaryTreeShape.isAlphabetic_iff.mp halL),
        (isChain_lt_iff_pairwise_lt _).mp (BinaryTreeShape.isAlphabetic_iff.mp halR),
        fun a ha b hb ↦ ?_⟩
      obtain ⟨hbI, hbn₁⟩ := Finset.mem_sdiff.mp (hsetR ▸ List.mem_toFinset.mpr hb)
      exact lt_of_not_ge fun hba ↦
        hbn₁ ((isLeftmostPrefix_iff.mp hpref).2 b hbI a (hsetL ▸ List.mem_toFinset.mpr ha) hba)
    · rw [BinaryTreeShape.leafLabels_branch, List.toFinset_append, hsetL, hsetR,
        Finset.union_sdiff_of_subset hssub.subset]
    · rw [ofIsolationTree_branch, hsetL, hpos_eq, hneg_eq]
      exact congrArg₂ (test I₁)
        (ofIsolationTree_congr fun u hu ↦ by simp [hsetL ▸ List.mem_toFinset.mpr hu])
        (ofIsolationTree_congr fun u hu ↦ by
          simp [(Finset.mem_sdiff.mp (hsetR ▸ List.mem_toFinset.mpr hu)).2])

/-- Every ordered contaminated-mode strategy `t` on `(B, I)` decomposes as `ofIsolationTree cont T`
for an alphabetic binary tree `T` with leaf set `I` and ordered suffix binomial continuations. -/
theorem IsOrderedContaminatedOn.exists_ofIsolationTree {B I : Finset U} {t : NestedTree U}
    (ht : t.IsOrderedContaminatedOn B I) :
    ∃ (T : BinaryTreeShape U) (cont : U → NestedTree U),
      BinaryTreeShape.IsAlphabetic T ∧
      T.leafLabels.length = I.card ∧
      T.leafLabels.toFinset = I ∧
      (∀ idx : Fin T.leafLabels.length,
        (cont (T.leafLabels[idx])).IsOrderedBinomialOn
          (B \ (T.leafLabels.take (idx.1 + 1)).toFinset)) ∧
      t = ofIsolationTree cont T := by
  obtain ⟨T, cont, hal, hset, rfl⟩ := exists_ordered_ofIsolationTree_aux t B I ht
  have hlen : T.leafLabels.length = I.card := by
    rw [← hset, List.toFinset_card_of_nodup (nodup_of_isAlphabetic hal)]
  have hht := isOrderedContaminatedOn_iff.mp ht
  exact ⟨T, cont, hal, hlen, hset,
    (isOrderedContaminatedOn_ofIsolationTree_iff hal (hlen ▸ hht.2.1) hset hht.1).mp ht, rfl⟩

end OrderedIsolationValidity

section IsolationCosts
variable {U : Type*}

/-- **Pathwise test-count decomposition for compiled isolation trees**: if `T` has duplicate-free
leaf labels and `idx` is the leftmost index in `T.leafLabels` with `x (T.leafLabels[idx]) = true`,
then `ofIsolationTree cont T` performs `PaperLib.BinaryTreeShape.pathDepth T (T.leafLabels[idx])`
isolation queries followed by `(cont (T.leafLabels[idx])).numTests x` continuation queries. -/
theorem numTests_ofIsolationTree [DecidableEq U] (cont : U → NestedTree U)
    {T : BinaryTreeShape U} (hnd : T.leafLabels.Nodup) {x : U → Bool}
    {idx : Fin T.leafLabels.length} (htrue : x (T.leafLabels[idx]) = true)
    (hfirst : ∀ r : Fin T.leafLabels.length, r < idx → x (T.leafLabels[r]) = false) :
    (ofIsolationTree cont T).numTests x =
      BinaryTreeShape.pathDepth T (T.leafLabels[idx]) + (cont (T.leafLabels[idx])).numTests x := by
  induction T with
  | leaf u =>
    obtain rfl : idx = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp idx.2)
    simp
  | branch l r ihl ihr =>
    obtain ⟨hl_nd, hr_nd, hdisj⟩ := List.nodup_append.mp hnd
    by_cases hlt : idx.1 < l.leafLabels.length
    · let idxL : Fin l.leafLabels.length := ⟨idx.1, hlt⟩
      have hget : (BinaryTreeShape.branch l r).leafLabels[idx] = l.leafLabels[idxL] :=
        List.getElem_append_left hlt
      have hmemL : l.leafLabels[idxL] ∈ l.leafLabels := List.getElem_mem hlt
      have hpL : poolTest l.leafLabels.toFinset x = true :=
        poolTest_eq_true_iff.mpr ⟨l.leafLabels[idxL], List.mem_toFinset.mpr hmemL, hget ▸ htrue⟩
      simp only [ofIsolationTree_branch, numTests_test, hpL, ↓reduceIte, hget,
        BinaryTreeShape.pathDepth_branch_left hmemL]
      rw [ihl hl_nd (hget ▸ htrue) fun a ha ↦ by
        let a' : Fin (BinaryTreeShape.branch l r).leafLabels.length := ⟨a.1, by
          simp only [BinaryTreeShape.leafLabels_branch, List.length_append]; omega⟩
        have ha_get : (BinaryTreeShape.branch l r).leafLabels[a'] = l.leafLabels[a] :=
          List.getElem_append_left a.2
        exact ha_get ▸ hfirst a' (Fin.lt_def.mpr (Fin.lt_def.mp ha))]
      omega
    · have hbound : idx.1 < l.leafLabels.length + r.leafLabels.length := by simpa using idx.2
      let idxR : Fin r.leafLabels.length := ⟨idx.1 - l.leafLabels.length, by omega⟩
      have hget : (BinaryTreeShape.branch l r).leafLabels[idx] = r.leafLabels[idxR] :=
        List.getElem_append_right (by omega)
      have hmemR : r.leafLabels[idxR] ∈ r.leafLabels := List.getElem_mem idxR.2
      have hnotL : r.leafLabels[idxR] ∉ l.leafLabels := fun hL ↦ hdisj _ hL _ hmemR rfl
      have hpL : poolTest l.leafLabels.toFinset x = false := poolTest_eq_false_iff.mpr fun u hu ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
        let i' : Fin (BinaryTreeShape.branch l r).leafLabels.length := ⟨i, by
          simp only [BinaryTreeShape.leafLabels_branch, List.length_append]; omega⟩
        have hi_get : (BinaryTreeShape.branch l r).leafLabels[i'] = l.leafLabels[i] :=
          List.getElem_append_left hi
        exact hi_get ▸ hfirst i' (Fin.lt_def.mpr (by dsimp [i']; omega))
      simp only [ofIsolationTree_branch, numTests_test, hpL, Bool.false_eq_true, ↓reduceIte, hget,
        BinaryTreeShape.pathDepth_branch_right hnotL hmemR]
      rw [ihr hr_nd (hget ▸ htrue) fun a ha ↦ by
        let a' : Fin (BinaryTreeShape.branch l r).leafLabels.length :=
          ⟨l.leafLabels.length + a.1, by
            simp only [BinaryTreeShape.leafLabels_branch, List.length_append]; omega⟩
        have ha_get : (BinaryTreeShape.branch l r).leafLabels[a'] = r.leafLabels[a] := by
          change (l.leafLabels ++ r.leafLabels)[l.leafLabels.length + a.1] = r.leafLabels[a.1]
          simp [List.getElem_append_right]
        exact ha_get ▸ hfirst a' (Fin.lt_def.mpr (by
          have hlt_a := Fin.lt_def.mp ha; dsimp [a', idxR] at *; omega))]
      omega

/-- **Unconditional contaminated mass formula for `ofIsolationTree`**: partitioning the positive
outcome event `poolTest I x = true` by the leftmost defective leaf index `idx` expresses
`(ofIsolationTree cont T).contaminatedMassTests p I` as the weighted sum of
`PaperLib.BinaryTreeShape.pathDepth T (T.leafLabels[idx]) +`
`(cont (T.leafLabels[idx])).expectedTests p`. -/
theorem contaminatedMassTests_ofIsolationTree [Fintype U] [DecidableEq U] (p : U → ℝ)
    {B I : Finset U} {cont : U → NestedTree U} {T : BinaryTreeShape U}
    (hnd : T.leafLabels.Nodup) (hI : T.leafLabels.toFinset = I)
    (hcont : ∀ idx : Fin T.leafLabels.length,
      (cont (T.leafLabels[idx])).IsBinomialNestedOn
        (B \ (T.leafLabels.take (idx.1 + 1)).toFinset)) :
    (ofIsolationTree cont T).contaminatedMassTests p I =
      ∑ idx : Fin T.leafLabels.length,
        (p (T.leafLabels[idx]) *
          ∏ r ∈ Finset.univ.filter (· < idx), (1 - p (T.leafLabels[r]))) *
        ((BinaryTreeShape.pathDepth T (T.leafLabels[idx]) : ℝ) +
          (cont (T.leafLabels[idx])).expectedTests p) := by
  let L := T.leafLabels
  let isFirst : Fin L.length → (U → Bool) → Prop := fun idx x ↦
    x (L[idx]) = true ∧ ∀ r : Fin L.length, r < idx → x (L[r]) = false
  have hpart : ∀ x : U → Bool,
      (if poolTest I x then bernoulliStateProb p x * ((ofIsolationTree cont T).numTests x : ℝ)
        else 0) =
      ∑ idx : Fin L.length,
        if isFirst idx x then
          bernoulliStateProb p x *
            ((BinaryTreeShape.pathDepth T (L[idx]) : ℝ) + ((cont (L[idx])).numTests x : ℝ))
        else 0 := fun x ↦ by
    cases hp : poolTest I x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun idx _ ↦ ?_
      split_ifs with hf
      · exact False.elim <| Bool.false_ne_true <|
          (poolTest_eq_false_iff.mp hp (L[idx])
            (hI ▸ List.mem_toFinset.mpr (List.getElem_mem idx.2))).symm.trans hf.1
      · rfl
    · simp only [↓reduceIte]
      obtain ⟨u, huI, hxu⟩ := poolTest_eq_true_iff.mp hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hI ▸ huI))
      let Sx : Finset (Fin L.length) := Finset.univ.filter fun idx ↦ x (L[idx]) = true
      have hSx : Sx.Nonempty := ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
      let idx₀ := Sx.min' hSx
      have h₀_true : x (L[idx₀]) = true := (Finset.mem_filter.mp (Finset.min'_mem Sx hSx)).2
      have h₀_first : ∀ r : Fin L.length, r < idx₀ → x (L[r]) = false := fun r hr ↦ by
        cases hxr : x (L[r])
        · rfl
        · exact False.elim (not_le_of_gt hr
            (Finset.min'_le Sx r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr⟩)))
      symm; rw [Finset.sum_eq_single idx₀]
      · have h₀ : isFirst idx₀ x := ⟨h₀_true, h₀_first⟩
        simp only [h₀, ↓reduceIte, numTests_ofIsolationTree cont hnd h₀_true h₀_first, Nat.cast_add]
        rfl
      · intro idx _ hne; split_ifs with hcur
        · rcases lt_trichotomy idx idx₀ with hlt | heq | hgt
          · exact False.elim (Bool.false_ne_true ((h₀_first idx hlt).symm.trans hcur.1))
          · exact False.elim (hne heq)
          · exact False.elim (Bool.false_ne_true ((hcur.2 idx₀ hgt).symm.trans h₀_true))
        · rfl
      · exact fun h ↦ absurd (Finset.mem_univ idx₀) h
  rw [contaminatedMassTests_def]; simp_rw [hpart]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  let P_lt : Finset U := (L.take idx.1).toFinset
  let P_le : Finset U := (L.take (idx.1 + 1)).toFinset
  have hmem_take : ∀ (m : ℕ), m ≤ L.length → ∀ (u : U),
      u ∈ (L.take m).toFinset ↔ ∃ r : Fin L.length, r.1 < m ∧ L[r] = u := fun m hm u ↦ by
    rw [List.mem_toFinset, List.mem_take_iff_getElem]; simp only [Nat.min_eq_left hm]
    exact ⟨fun ⟨i, hi, hg⟩ ↦ ⟨⟨i, Nat.lt_of_lt_of_le hi hm⟩, hi, hg⟩,
      fun ⟨r, hr, hg⟩ ↦ ⟨r.1, hr, hg⟩⟩
  have hfirst_iff : ∀ x : U → Bool,
      isFirst idx x ↔ x (L[idx]) = true ∧ poolTest P_lt x = false := fun x ↦ by
    simp only [isFirst, poolTest_eq_false_iff, P_lt, hmem_take idx.1 (by omega)]
    exact and_congr_right' ⟨fun h u ⟨r, hr, hru⟩ ↦ hru ▸ h r (Fin.lt_def.mpr hr),
      fun h r hr ↦ h (L[r]) ⟨r, Fin.lt_def.mp hr, rfl⟩⟩
  let f : (U → Bool) → ℝ := fun x ↦ if isFirst idx x then 1 else 0
  let g : (U → Bool) → ℝ := fun x ↦
    (BinaryTreeShape.pathDepth T (L[idx]) : ℝ) + ((cont (L[idx])).numTests x : ℝ)
  have hf_dep : ∀ x y : U → Bool, (∀ u ∈ P_le, x u = y u) → f x = f y := fun x y hxy ↦ by
    have hmem_idx : L[idx] ∈ P_le :=
      (hmem_take (idx.1 + 1) (by omega) _).mpr ⟨idx, Nat.lt_succ_self _, rfl⟩
    have hsub : P_lt ⊆ P_le := fun u hu ↦ by
      obtain ⟨r, hr, rfl⟩ := (hmem_take idx.1 (by omega) u).mp hu
      exact (hmem_take (idx.1 + 1) (by omega) _).mpr ⟨r, by omega, rfl⟩
    exact if_congr (by rw [hfirst_iff, hfirst_iff, hxy _ hmem_idx,
      poolTest_congr fun u hu ↦ hxy u (hsub hu)]) rfl rfl
  have hg_dep : ∀ x y : U → Bool, (∀ u ∉ P_le, x u = y u) → g x = g y := fun x y hxy ↦
    congrArg ((BinaryTreeShape.pathDepth T (L[idx]) : ℝ) + ·) <| congrArg Nat.cast <|
      (hcont idx).dependsOn.numTests_congr fun u hu ↦ hxy u (Finset.mem_sdiff.mp hu).2
  rw [show (∑ x : U → Bool,
        if isFirst idx x then
          bernoulliStateProb p x *
            ((BinaryTreeShape.pathDepth T (L[idx]) : ℝ) + ((cont (L[idx])).numTests x : ℝ))
        else 0) = ∑ x : U → Bool, bernoulliStateProb p x * (f x * g x) from
      Finset.sum_congr rfl fun x _ ↦ by dsimp only [f, g]; split_ifs <;> ring,
    sum_bernoulliStateProb_mul_of_dependsOn p P_le hf_dep hg_dep]
  have hg_sum : (∑ x : U → Bool, bernoulliStateProb p x * g x) =
      (BinaryTreeShape.pathDepth T (L[idx]) : ℝ) + (cont (L[idx])).expectedTests p := by
    dsimp only [g]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_bernoulliStateProb, one_mul,
      expectedTests_def]
  have hf_sum : (∑ x : U → Bool, bernoulliStateProb p x * f x) =
      p (L[idx]) * ∏ r ∈ Finset.univ.filter (· < idx), (1 - p (L[r])) := by
    let f₁ : (U → Bool) → ℝ := fun x ↦ if x (L[idx]) = true then 1 else 0
    let f₂ : (U → Bool) → ℝ := fun x ↦ if poolTest P_lt x = false then 1 else 0
    have hf_prod : ∀ x : U → Bool, f x = f₁ x * f₂ x := fun x ↦ by
      dsimp only [f, f₁, f₂]; rw [if_congr (hfirst_iff x) rfl rfl]; split_ifs <;> simp_all
    have hnot_lt : L[idx] ∉ P_lt := fun hmem ↦ by
      obtain ⟨r, hr, heq⟩ := (hmem_take idx.1 (by omega) _).mp hmem
      have hr_eq : r.1 = idx.1 := (hnd.getElem_inj_iff (i := r.1) (j := idx.1)).mp heq
      omega
    simp_rw [hf_prod]
    rw [sum_bernoulliStateProb_mul_of_dependsOn p {L[idx]}
      (fun x y hxy ↦ by simp only [f₁, hxy _ (Finset.mem_singleton_self _)])
      (fun x y hxy ↦ by simp only [f₂, poolTest_congr fun u hu ↦
        hxy u (Finset.notMem_singleton.mpr fun heq ↦ hnot_lt (heq ▸ hu))])]
    have h1 : (∑ x : U → Bool, bernoulliStateProb p x * f₁ x) = p (L[idx]) := by
      rw [← sum_bernoulliStateProb_filter_coord_eq_true p (L[idx]), Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [f₁]; split_ifs <;> simp
    have h2 : (∑ x : U → Bool, bernoulliStateProb p x * f₂ x) = pureProb p P_lt := by
      rw [← sum_bernoulliStateProb_filter_poolTest_eq_false p P_lt, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [f₂]; split_ifs <;> simp
    have hP_img : P_lt = (Finset.univ.filter (· < idx)).image (fun r : Fin L.length ↦ L[r]) := by
      ext u; rw [hmem_take idx.1 (by omega), Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    have hinj : Function.Injective (fun r : Fin L.length ↦ L[r]) := fun r₁ r₂ h ↦
      Fin.ext ((hnd.getElem_inj_iff (i := r₁.1) (j := r₂.1)).mp h)
    rw [h1, h2, pureProb_def, hP_img, Finset.prod_image fun _ _ _ _ h ↦ hinj h]
  rw [hf_sum, hg_sum]

/-- Contaminated mass formula for a valid `IsContaminatedNestedOn B I` strategy compiled via
`ofIsolationTree`. -/
theorem IsContaminatedNestedOn.contaminatedMassTests_ofIsolationTree [Fintype U] [DecidableEq U]
    (p : U → ℝ) {B I : Finset U} {cont : U → NestedTree U} {T : BinaryTreeShape U}
    (ht : (ofIsolationTree cont T).IsContaminatedNestedOn B I)
    (hnd : T.leafLabels.Nodup) (hI : T.leafLabels.toFinset = I) :
    (ofIsolationTree cont T).contaminatedMassTests p I =
      ∑ idx : Fin T.leafLabels.length,
        (p (T.leafLabels[idx]) *
          ∏ r ∈ Finset.univ.filter (· < idx), (1 - p (T.leafLabels[r]))) *
        ((BinaryTreeShape.pathDepth T (T.leafLabels[idx]) : ℝ) +
          (cont (T.leafLabels[idx])).expectedTests p) := by
  have hht := isContaminatedNestedOn_iff.mp ht
  have hlen : 2 ≤ T.leafLabels.length := by
    rw [← List.toFinset_card_of_nodup hnd, hI]; exact hht.2.1
  exact NestedTree.contaminatedMassTests_ofIsolationTree p hnd hI
    ((isContaminatedNestedOn_ofIsolationTree_iff hnd hlen hI hht.1).mp ht)

end IsolationCosts
end NestedTree

/-! ### 2. Prefix and Suffix Pools on `Fin n` and Ordered Unit Populations -/

section PrefixesAndSuffixes

/-- Prefix subset `{i : Fin n | i.1 < k}` of `Fin n`. -/
def prefixFin (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k

/-- Definitional unfolding of `PaperLib.InformationTheory.prefixFin`. -/
theorem prefixFin_def (n k : ℕ) :
    prefixFin n k = Finset.univ.filter fun i : Fin n ↦ i.1 < k := by rfl

@[simp, grind =] theorem mem_prefixFin {n k : ℕ} {i : Fin n} :
    i ∈ prefixFin n k ↔ i.1 < k := by simp [prefixFin]

@[simp] theorem prefixFin_zero (n : ℕ) : prefixFin n 0 = ∅ := by ext; simp

@[simp] theorem prefixFin_self (n : ℕ) : prefixFin n n = Finset.univ := by ext i; simp [i.2]

/-- Suffix subset `{i : Fin n | j ≤ i.1}` of `Fin n`. -/
def suffixFin (n j : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ j ≤ i.1

/-- Definitional unfolding of `PaperLib.InformationTheory.suffixFin`. -/
theorem suffixFin_def (n j : ℕ) :
    suffixFin n j = Finset.univ.filter fun i : Fin n ↦ j ≤ i.1 := by rfl

@[simp, grind =] theorem mem_suffixFin {n j : ℕ} {i : Fin n} :
    i ∈ suffixFin n j ↔ j ≤ i.1 := by simp [suffixFin]

@[simp] theorem suffixFin_zero (n : ℕ) : suffixFin n 0 = Finset.univ := by ext; simp

@[simp] theorem suffixFin_self (n : ℕ) : suffixFin n n = ∅ := by
  ext i; simp [Nat.not_le_of_gt i.2]

@[simp] theorem univ_sdiff_prefixFin (n k : ℕ) :
    (Finset.univ : Finset (Fin n)) \ prefixFin n k = suffixFin n k := by ext; simp

/-- Embedding `Fin k` into `Fin n` via `Fin.castLE hkn` maps `Finset.univ` onto `prefixFin n k`. -/
theorem map_castLE_univ {n k : ℕ} (hkn : k ≤ n) :
    (Finset.univ : Finset (Fin k)).map ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩ =
      prefixFin n k := by
  ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
    mem_prefixFin]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩

@[simp] theorem card_prefixFin {n k : ℕ} (hkn : k ≤ n) : (prefixFin n k).card = k := by
  rw [← map_castLE_univ hkn, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Prefix `{u_0, ..., u_{k-1}}` of `U` along a unit ordering `u : Fin n ≃ U`. -/
def prefixUnits {U : Type*} {n : ℕ} (u : Fin n ≃ U) (k : ℕ) : Finset U :=
  (prefixFin n k).map u.toEmbedding

/-- Definitional unfolding of `PaperLib.InformationTheory.prefixUnits`. -/
theorem prefixUnits_def {U : Type*} {n : ℕ} (u : Fin n ≃ U) (k : ℕ) :
    prefixUnits u k = (prefixFin n k).map u.toEmbedding := by rfl

@[simp, grind =] theorem mem_prefixUnits {U : Type*} {n k : ℕ} {u : Fin n ≃ U} {v : U} :
    v ∈ prefixUnits u k ↔ (u.symm v).1 < k := by
  simp only [prefixUnits, Finset.mem_map, mem_prefixFin, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, hiv⟩ ↦ by simpa [← hiv] using hi,
    fun hv ↦ ⟨u.symm v, hv, u.apply_symm_apply v⟩⟩

/-- Suffix `{u_j, ..., u_{n-1}}` of `U` along a unit ordering `u : Fin n ≃ U`. -/
def suffixUnits {U : Type*} {n : ℕ} (u : Fin n ≃ U) (j : ℕ) : Finset U :=
  (suffixFin n j).map u.toEmbedding

/-- Definitional unfolding of `PaperLib.InformationTheory.suffixUnits`. -/
theorem suffixUnits_def {U : Type*} {n : ℕ} (u : Fin n ≃ U) (j : ℕ) :
    suffixUnits u j = (suffixFin n j).map u.toEmbedding := by rfl

@[simp, grind =] theorem mem_suffixUnits {U : Type*} {n j : ℕ} {u : Fin n ≃ U} {v : U} :
    v ∈ suffixUnits u j ↔ j ≤ (u.symm v).1 := by
  simp only [suffixUnits, Finset.mem_map, mem_suffixFin, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, hiv⟩ ↦ by simpa [← hiv] using hi,
    fun hv ↦ ⟨u.symm v, hv, u.apply_symm_apply v⟩⟩

@[simp] theorem prefixUnits_refl (n k : ℕ) :
    prefixUnits (Equiv.refl (Fin n)) k = prefixFin n k := by ext; simp

@[simp] theorem suffixUnits_refl (n j : ℕ) :
    suffixUnits (Equiv.refl (Fin n)) j = suffixFin n j := by ext; simp

@[simp] theorem map_symm_prefixUnits {U : Type*} {n : ℕ} (u : Fin n ≃ U) (k : ℕ) :
    (prefixUnits u k).map u.symm.toEmbedding = prefixFin n k := by ext; simp

@[simp] theorem map_symm_suffixUnits {U : Type*} {n : ℕ} (u : Fin n ≃ U) (j : ℕ) :
    (suffixUnits u j).map u.symm.toEmbedding = suffixFin n j := by ext; simp

@[simp] theorem univ_sdiff_prefixUnits {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ}
    (u : Fin n ≃ U) (k : ℕ) :
    (Finset.univ : Finset U) \ prefixUnits u k = suffixUnits u k := by ext; simp

namespace NestedTree

/-- Ordered contaminated-mode validity on `(B, I)` relative to an explicit ordering `u : Fin n ≃ U`,
defined via pullback along `u.symm` to `Fin n`. -/
def IsOrderedContaminatedWRT {U : Type*} {n : ℕ} (u : Fin n ≃ U) (B I : Finset U)
    (t : NestedTree U) : Prop :=
  (t.map u.symm.toEmbedding).IsOrderedContaminatedOn
    (B.map u.symm.toEmbedding) (I.map u.symm.toEmbedding)

/-- Definitional unfolding of `PaperLib.InformationTheory.NestedTree.IsOrderedContaminatedWRT`. -/
theorem isOrderedContaminatedWRT_def {U : Type*} {n : ℕ} (u : Fin n ≃ U) (B I : Finset U)
    (t : NestedTree U) :
    t.IsOrderedContaminatedWRT u B I =
      (t.map u.symm.toEmbedding).IsOrderedContaminatedOn
        (B.map u.symm.toEmbedding) (I.map u.symm.toEmbedding) := by rfl

@[simp, grind =] theorem isOrderedContaminatedWRT_iff {U : Type*} {n : ℕ} {u : Fin n ≃ U}
    {B I : Finset U} {t : NestedTree U} :
    t.IsOrderedContaminatedWRT u B I ↔
      (t.map u.symm.toEmbedding).IsOrderedContaminatedOn
        (B.map u.symm.toEmbedding) (I.map u.symm.toEmbedding) := by exact Iff.rfl

/-- Decidability of `PaperLib.InformationTheory.NestedTree.IsOrderedContaminatedWRT`. -/
noncomputable instance instDecidableIsOrderedContaminatedWRT {U : Type*} {n : ℕ} (u : Fin n ≃ U)
    (B I : Finset U) (t : NestedTree U) : Decidable (t.IsOrderedContaminatedWRT u B I) :=
  decidable_of_iff _ isOrderedContaminatedWRT_iff.symm

/-- Every strategy satisfying `IsOrderedContaminatedWRT u B I` is a valid contaminated-mode nested
strategy on `(B, I)`. -/
theorem IsOrderedContaminatedWRT.isContaminatedNestedOn {U : Type*} [DecidableEq U] {n : ℕ}
    {u : Fin n ≃ U} {B I : Finset U} {t : NestedTree U}
    (ht : t.IsOrderedContaminatedWRT u B I) : t.IsContaminatedNestedOn B I := by
  exact (isContaminatedNestedOn_map_iff u.symm.toEmbedding).mp
    (IsOrderedContaminatedOn.isContaminatedNestedOn (isOrderedContaminatedWRT_iff.mp ht))

end NestedTree
end PrefixesAndSuffixes

/-! ### 3. Bijective Alphabetic-Tree Decomposition of Ordered Contaminated Phases -/

section OrderedEquiv

private lemma list_eq_of_pairwise_lt_of_mem {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hp₁ : l₁.Pairwise (· < ·)) (hp₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x : α, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact False.elim (List.not_mem_nil ((hmem b).mpr List.mem_cons_self))
  | cons a s₁ ih =>
    cases l₂ with
    | nil => exact False.elim (List.not_mem_nil ((hmem a).mp List.mem_cons_self))
    | cons b s₂ =>
      obtain ⟨ha₁, hs₁⟩ := List.pairwise_cons.mp hp₁
      obtain ⟨hb₂, hs₂⟩ := List.pairwise_cons.mp hp₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with h | ha_s₂
        · exact h
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with h | hb_s₁
          · exact h.symm
          · exact False.elim ((ha₁ b hb_s₁).asymm (hb₂ a ha_s₂))
      subst hab
      refine congrArg (a :: ·) (ih hs₁ hs₂ fun x ↦
        ⟨fun hx₁ ↦ (List.mem_cons.mp ((hmem x).mp
          (List.mem_cons_of_mem a hx₁))).resolve_left (ne_of_gt (ha₁ x hx₁)),
         fun hx₂ ↦ (List.mem_cons.mp ((hmem x).mpr
          (List.mem_cons_of_mem a hx₂))).resolve_left (ne_of_gt (hb₂ x hx₂))⟩)

private lemma toFinset_ofFn_castLE {n k : ℕ} (hkn : k ≤ n) :
    (List.ofFn (Fin.castLE hkn)).toFinset = prefixFin n k := by
  ext i; simp only [List.mem_toFinset, List.mem_ofFn, mem_prefixFin]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩

private lemma toFinset_take_ofFn_castLE {n k m : ℕ} (hkn : k ≤ n) (hmk : m ≤ k) :
    ((List.ofFn (Fin.castLE hkn)).take m).toFinset = prefixFin n m := by
  ext i; rw [List.mem_toFinset, List.mem_take_iff_getElem, mem_prefixFin]
  simp only [List.length_ofFn, Nat.min_eq_left hmk, List.getElem_ofFn]
  exact ⟨fun ⟨r, hr, hri⟩ ↦ by simp [← hri, hr], fun hi ↦ ⟨i.1, hi, rfl⟩⟩

private lemma forall_ofFn_take_iff {α : Type*} [DecidableEq α] {k : ℕ} {f : Fin k → α}
    {P : α → Finset α → Prop} {L : List α} (hL : L = List.ofFn f) :
    (∀ idx : Fin L.length, P (L[idx]) ((L.take (idx.1 + 1)).toFinset)) ↔
      ∀ j : Fin k, P (f j) (((List.ofFn f).take (j.1 + 1)).toFinset) := by
  subst hL
  refine ⟨fun h j ↦ by simpa using h ⟨j.1, by simp [j.2]⟩, fun h idx ↦ ?_⟩
  let j : Fin k := ⟨idx.1, by simpa using idx.2⟩
  simpa [j] using h j

/-- Compiling an alphabetic isolation tree on `Fin k` with suffix ordered binomial continuations
produces an ordered contaminated strategy on `(Finset.univ, prefixFin n k)`. -/
theorem isOrderedContaminatedOn_ofIsolationTree_fin {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree (Fin n) // π.IsOrderedBinomialOn (suffixFin n (j.1 + 1))}) :
    (NestedTree.ofIsolationTree
      (fun i : Fin n ↦ if h : i.1 < k then (cs ⟨i.1, h⟩).1 else .stop)
      (BinaryTreeShape.map (Fin.castLE hkn) T.1)).IsOrderedContaminatedOn
        Finset.univ (prefixFin n k) := by
  have hll :
      (BinaryTreeShape.map (Fin.castLE hkn) T.1).leafLabels = List.ofFn (Fin.castLE hkn) := by
    rw [BinaryTreeShape.leafLabels_map, BinaryTreeShape.isAlphabeticFin_iff.mp T.2, List.map_ofFn,
      Function.comp_id]
  have hal : BinaryTreeShape.IsAlphabetic (BinaryTreeShape.map (Fin.castLE hkn) T.1) := by
    rw [BinaryTreeShape.isAlphabetic_iff, hll, List.isChain_iff_getElem]
    intro i hi; simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, Fin.lt_def, Fin.val_castLE]; omega
  refine NestedTree.isOrderedContaminatedOn_ofIsolationTree hal
    (by rw [hll, List.length_ofFn]; exact hk2)
    (by rw [hll, toFinset_ofFn_castLE]) (Finset.subset_univ _) ?_
  refine (forall_ofFn_take_iff (P := fun i S ↦
      (if h : i.1 < k then (cs ⟨i.1, h⟩).1 else .stop).IsOrderedBinomialOn (Finset.univ \ S))
    hll).mpr fun j ↦ ?_
  rw [toFinset_take_ofFn_castLE hkn j.2, univ_sdiff_prefixFin]
  simpa [j.2] using (cs j).2

/-- **Canonical bijection on `Fin n` between alphabetic isolation trees with suffix binomial
continuations and ordered contaminated strategies**: for `2 ≤ k ≤ n`, mapping `T` along
`Fin.castLE hkn` into `PaperLib.InformationTheory.NestedTree.ofIsolationTree` identifies alphabetic
trees on `Fin k` and ordered suffix continuations bijectively with ordered contaminated strategies
on `prefixFin n k`. -/
noncomputable def orderedContaminatedEquivFin {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ({T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T} ×
      ((j : Fin k) →
        {π : NestedTree (Fin n) // π.IsOrderedBinomialOn (suffixFin n (j.1 + 1))})) ≃
    {t : NestedTree (Fin n) // t.IsOrderedContaminatedOn Finset.univ (prefixFin n k)} :=
  Equiv.ofBijective
    (fun q ↦ ⟨NestedTree.ofIsolationTree
        (fun i : Fin n ↦ if h : i.1 < k then (q.2 ⟨i.1, h⟩).1 else .stop)
        (BinaryTreeShape.map (Fin.castLE hkn) q.1.1),
      isOrderedContaminatedOn_ofIsolationTree_fin hk2 hkn q.1 q.2⟩)
    (by
      refine ⟨?_, ?_⟩
      · rintro ⟨T₁, cs₁⟩ ⟨T₂, cs₂⟩ heq
        have hval := congrArg Subtype.val heq; dsimp only at hval
        have hll₁ : (BinaryTreeShape.map (Fin.castLE hkn) T₁.1).leafLabels =
            List.ofFn (Fin.castLE hkn) := by
          rw [BinaryTreeShape.leafLabels_map, BinaryTreeShape.isAlphabeticFin_iff.mp T₁.2,
            List.map_ofFn, Function.comp_id]
        have hll₂ : (BinaryTreeShape.map (Fin.castLE hkn) T₂.1).leafLabels =
            List.ofFn (Fin.castLE hkn) := by
          rw [BinaryTreeShape.leafLabels_map, BinaryTreeShape.isAlphabeticFin_iff.mp T₂.2,
            List.map_ofFn, Function.comp_id]
        obtain ⟨hTeq, hcont_eq⟩ := NestedTree.ofIsolationTree_inj
          (hll₁ ▸ List.nodup_ofFn.mpr (Fin.castLE_injective hkn))
          (hll₂ ▸ List.nodup_ofFn.mpr (Fin.castLE_injective hkn)) (by rw [hll₁, hll₂]) hval
        refine Prod.ext
          (Subtype.ext (BinaryTreeShape.map_injective (Fin.castLE_injective hkn) hTeq))
          (funext fun j ↦ Subtype.ext ?_)
        have hmem :
            Fin.castLE hkn j ∈ (BinaryTreeShape.map (Fin.castLE hkn) T₁.1).leafLabels := by
          rw [hll₁, List.mem_ofFn]; exact ⟨j, rfl⟩
        simpa [j.2] using hcont_eq (Fin.castLE hkn j) hmem
      · rintro ⟨t, ht⟩
        obtain ⟨T', cont, hal, _, hset, hcont, rfl⟩ := ht.exists_ofIsolationTree
        have hpw₁ : T'.leafLabels.Pairwise (· < ·) := by
          have hc := BinaryTreeShape.isAlphabetic_iff.mp hal
          rw [List.isChain_iff_getElem] at hc; rw [List.pairwise_iff_getElem]
          intro i j _ hj hij
          induction j, hij using Nat.le_induction with
          | base => exact hc i (by omega)
          | succ m _ ihm => exact (ihm (by omega)).trans (hc m (by omega))
        have hpw₂ : (List.ofFn (Fin.castLE hkn)).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [Fin.lt_def, hij]
        have hll : T'.leafLabels = List.ofFn (Fin.castLE hkn) :=
          list_eq_of_pairwise_lt_of_mem hpw₁ hpw₂ fun i ↦ by
            rw [← List.mem_toFinset, ← List.mem_toFinset, hset, toFinset_ofFn_castLE]
        let T := (BinaryTreeShape.alphabeticMapEquiv (Fin.castLE_injective hkn)).symm ⟨T', hll⟩
        have hcont_fin := (forall_ofFn_take_iff
          (P := fun i S ↦ (cont i).IsOrderedBinomialOn (Finset.univ \ S)) hll).mp hcont
        let cs : (j : Fin k) →
            {π : NestedTree (Fin n) // π.IsOrderedBinomialOn (suffixFin n (j.1 + 1))} :=
          fun j ↦ ⟨cont (Fin.castLE hkn j), by
            have hj := hcont_fin j
            rwa [toFinset_take_ofFn_castLE hkn j.2, univ_sdiff_prefixFin] at hj⟩
        refine ⟨(T, cs), Subtype.ext ?_⟩
        dsimp only
        rw [BinaryTreeShape.map_alphabeticMapEquiv_symm_apply (Fin.castLE_injective hkn) ⟨T', hll⟩]
        refine NestedTree.ofIsolationTree_congr fun i hi ↦ ?_
        rw [hll, List.mem_ofFn] at hi; obtain ⟨j, rfl⟩ := hi; simp [cs, j.2])

@[simp, grind =] theorem orderedContaminatedEquivFin_apply {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (q : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T} ×
      ((j : Fin k) →
        {π : NestedTree (Fin n) // π.IsOrderedBinomialOn (suffixFin n (j.1 + 1))})) :
    (orderedContaminatedEquivFin hk2 hkn q).1 =
      NestedTree.ofIsolationTree
        (fun i : Fin n ↦ if h : i.1 < k then (q.2 ⟨i.1, h⟩).1 else .stop)
        (BinaryTreeShape.map (Fin.castLE hkn) q.1.1) := by rfl

@[simp] theorem orderedContaminatedEquivFin_symm_apply {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree (Fin n) // π.IsOrderedBinomialOn (suffixFin n (j.1 + 1))})
    (ht : (NestedTree.ofIsolationTree
        (fun i : Fin n ↦ if h : i.1 < k then (cs ⟨i.1, h⟩).1 else .stop)
        (BinaryTreeShape.map (Fin.castLE hkn) T.1)).IsOrderedContaminatedOn
          Finset.univ (prefixFin n k)) :
    (orderedContaminatedEquivFin hk2 hkn).symm
      ⟨NestedTree.ofIsolationTree
        (fun i : Fin n ↦ if h : i.1 < k then (cs ⟨i.1, h⟩).1 else .stop)
        (BinaryTreeShape.map (Fin.castLE hkn) T.1), ht⟩ = (T, cs) := by
  exact (congrArg (orderedContaminatedEquivFin hk2 hkn).symm
    (Subtype.ext (orderedContaminatedEquivFin_apply hk2 hkn (T, cs)).symm)).trans
    ((orderedContaminatedEquivFin hk2 hkn).symm_apply_apply (T, cs))

theorem ofIsolationTree_orderedContaminatedEquivFin_symm {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (t : {t : NestedTree (Fin n) // t.IsOrderedContaminatedOn Finset.univ (prefixFin n k)}) :
    NestedTree.ofIsolationTree
      (fun i : Fin n ↦
        if h : i.1 < k then (((orderedContaminatedEquivFin hk2 hkn).symm t).2 ⟨i.1, h⟩).1
        else .stop)
      (BinaryTreeShape.map (Fin.castLE hkn)
        ((orderedContaminatedEquivFin hk2 hkn).symm t).1.1) = t.1 := by
  exact (orderedContaminatedEquivFin_apply hk2 hkn _).symm.trans
    (congrArg Subtype.val ((orderedContaminatedEquivFin hk2 hkn).apply_symm_apply t))

private lemma map_symm_ofIsolationTree_unit {U : Type*} [DecidableEq U] {n k : ℕ}
    (u : Fin n ≃ U) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))}) :
    (NestedTree.ofIsolationTree
      (fun v : U ↦ if h : (u.symm v).1 < k then (cs ⟨(u.symm v).1, h⟩).1 else .stop)
      (BinaryTreeShape.map (u ∘ Fin.castLE hkn) T.1)).map u.symm.toEmbedding =
    NestedTree.ofIsolationTree
      (fun i : Fin n ↦
        if h : i.1 < k then ((cs ⟨i.1, h⟩).1).map u.symm.toEmbedding else .stop)
      (BinaryTreeShape.map (Fin.castLE hkn) T.1) := by
  have hT_eq : BinaryTreeShape.map u.symm (BinaryTreeShape.map (u ∘ Fin.castLE hkn) T.1) =
      BinaryTreeShape.map (Fin.castLE hkn) T.1 := by
    rw [BinaryTreeShape.map_map]; congr 1; ext j; simp
  rw [← hT_eq]
  refine NestedTree.map_ofIsolationTree u.symm.toEmbedding fun v hv ↦ ?_
  rw [BinaryTreeShape.leafLabels_map, List.mem_map] at hv
  obtain ⟨j, _, rfl⟩ := hv; simp [j.2]

/-- Compiling an alphabetic isolation tree on `Fin k` along `u : Fin n ≃ U` with suffix ordered
binomial continuations produces an `IsOrderedContaminatedWRT` strategy on `prefixUnits u k`. -/
theorem isOrderedContaminatedWRT_ofIsolationTree {U : Type*} [Fintype U] [DecidableEq U]
    {n k : ℕ} (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))}) :
    (NestedTree.ofIsolationTree
      (fun v : U ↦ if h : (u.symm v).1 < k then (cs ⟨(u.symm v).1, h⟩).1 else .stop)
      (BinaryTreeShape.map (u ∘ Fin.castLE hkn) T.1)).IsOrderedContaminatedWRT
        u Finset.univ (prefixUnits u k) := by
  have huniv : (Finset.univ : Finset U).map u.symm.toEmbedding = Finset.univ := by ext; simp
  rw [NestedTree.isOrderedContaminatedWRT_iff, huniv, map_symm_prefixUnits,
    map_symm_ofIsolationTree_unit]
  exact isOrderedContaminatedOn_ofIsolationTree_fin hk2 hkn T fun j ↦
    ⟨(cs j).1.map u.symm.toEmbedding, by
      have h := (cs j).2; rwa [NestedTree.isOrderedBinomialWRT_iff, map_symm_suffixUnits] at h⟩

/-- **Canonical bijection along any unit ordering `u : Fin n ≃ U`** between alphabetic isolation
trees on `Fin k` paired with suffix ordered binomial continuations on `suffixUnits u (j + 1)` and
ordered contaminated-mode strategies on `(Finset.univ, prefixUnits u k)`. -/
noncomputable def orderedContaminatedEquiv {U : Type*} [Fintype U] [DecidableEq U] {n k : ℕ}
    (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ({T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T} ×
      ((j : Fin k) →
        {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))})) ≃
    {t : NestedTree U // t.IsOrderedContaminatedWRT u Finset.univ (prefixUnits u k)} :=
  Equiv.ofBijective
    (fun q ↦ ⟨NestedTree.ofIsolationTree
        (fun v : U ↦ if h : (u.symm v).1 < k then (q.2 ⟨(u.symm v).1, h⟩).1 else .stop)
        (BinaryTreeShape.map (u ∘ Fin.castLE hkn) q.1.1),
      isOrderedContaminatedWRT_ofIsolationTree u hk2 hkn q.1 q.2⟩)
    (by
      refine ⟨?_, ?_⟩
      · rintro ⟨T₁, cs₁⟩ ⟨T₂, cs₂⟩ heq
        have hmap := congrArg (NestedTree.map u.symm.toEmbedding ∘ Subtype.val) heq
        dsimp only [Function.comp_apply] at hmap
        rw [map_symm_ofIsolationTree_unit, map_symm_ofIsolationTree_unit] at hmap
        have hinj := (orderedContaminatedEquivFin hk2 hkn).injective
          (a₁ := (T₁, fun j ↦ ⟨(cs₁ j).1.map u.symm.toEmbedding, by
            have h := (cs₁ j).2
            rwa [NestedTree.isOrderedBinomialWRT_iff, map_symm_suffixUnits] at h⟩))
          (a₂ := (T₂, fun j ↦ ⟨(cs₂ j).1.map u.symm.toEmbedding, by
            have h := (cs₂ j).2
            rwa [NestedTree.isOrderedBinomialWRT_iff, map_symm_suffixUnits] at h⟩))
          (Subtype.ext hmap)
        have hfst : T₁ = T₂ := congrArg Prod.fst hinj
        have hsnd := congrArg Prod.snd hinj
        refine Prod.ext hfst (funext fun j ↦ Subtype.ext <|
          NestedTree.map_injective u.symm.toEmbedding <| congrArg (fun x ↦ (x j).1) hsnd)
      · rintro ⟨t, ht⟩
        have huniv : (Finset.univ : Finset U).map u.symm.toEmbedding = Finset.univ := by ext; simp
        let tFin : {s : NestedTree (Fin n) //
            s.IsOrderedContaminatedOn Finset.univ (prefixFin n k)} :=
          ⟨t.map u.symm.toEmbedding, by
            rwa [NestedTree.isOrderedContaminatedWRT_iff, huniv, map_symm_prefixUnits] at ht⟩
        let q := (orderedContaminatedEquivFin hk2 hkn).symm tFin
        let cs : (j : Fin k) →
            {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))} :=
          fun j ↦ ⟨(q.2 j).1.map u.toEmbedding, by
            rw [NestedTree.isOrderedBinomialWRT_iff, map_symm_suffixUnits,
              NestedTree.map_equiv_symm]
            exact (q.2 j).2⟩
        refine ⟨(q.1, cs), Subtype.ext <| NestedTree.map_injective u.symm.toEmbedding ?_⟩
        dsimp only; rw [map_symm_ofIsolationTree_unit]
        exact (NestedTree.ofIsolationTree_congr fun i _ ↦ by
          dsimp only [cs]
          split_ifs with hik
          · exact NestedTree.map_equiv_symm u (q.2 ⟨i.1, hik⟩).1
          · rfl).trans
          (ofIsolationTree_orderedContaminatedEquivFin_symm hk2 hkn tFin))

@[simp, grind =] theorem orderedContaminatedEquiv_apply {U : Type*} [Fintype U] [DecidableEq U]
    {n k : ℕ} (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (q : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T} ×
      ((j : Fin k) →
        {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))})) :
    (orderedContaminatedEquiv u hk2 hkn q).1 =
      NestedTree.ofIsolationTree
        (fun v : U ↦ if h : (u.symm v).1 < k then (q.2 ⟨(u.symm v).1, h⟩).1 else .stop)
        (BinaryTreeShape.map (u ∘ Fin.castLE hkn) q.1.1) := by rfl

@[simp] theorem orderedContaminatedEquiv_symm_apply {U : Type*} [Fintype U] [DecidableEq U]
    {n k : ℕ} (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))})
    (ht : (NestedTree.ofIsolationTree
        (fun v : U ↦ if h : (u.symm v).1 < k then (cs ⟨(u.symm v).1, h⟩).1 else .stop)
        (BinaryTreeShape.map (u ∘ Fin.castLE hkn) T.1)).IsOrderedContaminatedWRT u
          Finset.univ (prefixUnits u k)) :
    (orderedContaminatedEquiv u hk2 hkn).symm
      ⟨NestedTree.ofIsolationTree
        (fun v : U ↦ if h : (u.symm v).1 < k then (cs ⟨(u.symm v).1, h⟩).1 else .stop)
        (BinaryTreeShape.map (u ∘ Fin.castLE hkn) T.1), ht⟩ = (T, cs) := by
  exact (congrArg (orderedContaminatedEquiv u hk2 hkn).symm
    (Subtype.ext (orderedContaminatedEquiv_apply u hk2 hkn (T, cs)).symm)).trans
    ((orderedContaminatedEquiv u hk2 hkn).symm_apply_apply (T, cs))

theorem ofIsolationTree_orderedContaminatedEquiv_symm {U : Type*} [Fintype U]
    [DecidableEq U] {n k : ℕ} (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (t : {t : NestedTree U // t.IsOrderedContaminatedWRT u Finset.univ (prefixUnits u k)}) :
    NestedTree.ofIsolationTree
      (fun v : U ↦
        if h : (u.symm v).1 < k then
          (((orderedContaminatedEquiv u hk2 hkn).symm t).2 ⟨(u.symm v).1, h⟩).1
        else .stop)
      (BinaryTreeShape.map (u ∘ Fin.castLE hkn)
        ((orderedContaminatedEquiv u hk2 hkn).symm t).1.1) = t.1 := by
  exact (orderedContaminatedEquiv_apply u hk2 hkn _).symm.trans
    (congrArg Subtype.val ((orderedContaminatedEquiv u hk2 hkn).apply_symm_apply t))

/-- Decomposition equivalence `Ψ_k` sending an ordered contaminated strategy on
`(Finset.univ, prefixUnits u k)` directly to a `U`-labelled alphabetic isolation tree with leaf
tuple `(u_0, ..., u_{k-1})` paired with suffix ordered binomial continuations. -/
noncomputable def orderedContaminatedDecompositionEquiv {U : Type*} [Fintype U] [DecidableEq U]
    {n k : ℕ} (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    {t : NestedTree U // t.IsOrderedContaminatedWRT u Finset.univ (prefixUnits u k)} ≃
      ({T : BinaryTreeShape U // T.leafLabels = List.ofFn (u ∘ Fin.castLE hkn)} ×
        ((j : Fin k) →
          {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))})) :=
  (orderedContaminatedEquiv u hk2 hkn).symm.trans
    (Equiv.prodCongr
      (BinaryTreeShape.alphabeticMapEquiv (u.injective.comp (Fin.castLE_injective hkn)))
      (Equiv.refl _))

@[simp] theorem orderedContaminatedDecompositionEquiv_symm_apply {U : Type*} [Fintype U]
    [DecidableEq U] {n k : ℕ} (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape U // T.leafLabels = List.ofFn (u ∘ Fin.castLE hkn)})
    (cs : (j : Fin k) →
      {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))}) :
    ((orderedContaminatedDecompositionEquiv u hk2 hkn).symm (T, cs)).1 =
      NestedTree.ofIsolationTree
        (fun v : U ↦ if h : (u.symm v).1 < k then (cs ⟨(u.symm v).1, h⟩).1 else .stop)
        T.1 := by
  simp only [orderedContaminatedDecompositionEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl,
    id_eq, orderedContaminatedEquiv_apply, BinaryTreeShape.map_alphabeticMapEquiv_symm_apply]

end OrderedEquiv

/-! ### 4. Pathwise Test Counts, Contaminated Mass, and Weighted Path Length Expectations -/

section ExpectationsAndWeights

private lemma exists_fin_of_eq_ofFn {α : Type*} {k : ℕ} {f : Fin k → α} {L : List α}
    (hL : L = List.ofFn f) (j : Fin k) :
    ∃ idx : Fin L.length, L[idx] = f j ∧
      ∀ r : Fin L.length, r < idx → ∃ r' : Fin k, r' < j ∧ L[r] = f r' := by
  subst hL
  refine ⟨⟨j.1, by simp [j.2]⟩, by simp, fun r hr ↦ ?_⟩
  exact ⟨⟨r.1, by simpa using r.2⟩, Fin.lt_def.mpr (Fin.lt_def.mp hr), by simp⟩

private lemma sum_fin_of_eq_ofFn {α : Type*} {k : ℕ} {f : Fin k → α} {L : List α}
    (hL : L = List.ofFn f) (g : α → ℝ) (h : α → ℝ) :
    (∑ idx : Fin L.length,
        (g (L[idx]) * ∏ r ∈ Finset.univ.filter (· < idx), (1 - g (L[r]))) * h (L[idx])) =
      ∑ j : Fin k,
        (g (f j) * ∏ r ∈ Finset.univ.filter (· < j), (1 - g (f r))) * h (f j) := by
  subst hL
  refine Finset.sum_bij (fun idx _ ↦ ⟨idx.1, by simpa using idx.2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa only [Fin.mk.injEq] using heq))
    (fun j _ ↦ ⟨⟨j.1, by simp [j.2]⟩, Finset.mem_univ _, rfl⟩) fun idx _ ↦ ?_
  have hprod :
      (∏ r ∈ Finset.univ.filter (· < idx), (1 - g ((List.ofFn f)[r]))) =
      ∏ r' ∈ Finset.univ.filter (· < (⟨idx.1, by simpa using idx.2⟩ : Fin k)), (1 - g (f r')) :=
    Finset.prod_bij (fun r _ ↦ ⟨r.1, by simpa using r.2⟩)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr ⊢; exact hr)
      (fun _ _ _ _ heq ↦ Fin.ext (by simpa only [Fin.mk.injEq] using heq))
      (fun r' hr' ↦ ⟨⟨r'.1, by simp [r'.2]⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr' ⊢; exact hr',
        rfl⟩)
      (fun r _ ↦ by simp)
  rw [hprod]; simp

private lemma orderedContaminatedEquiv_refl {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree (Fin n) // π.IsOrderedBinomialOn (suffixFin n (j.1 + 1))}) :
    (orderedContaminatedEquiv (Equiv.refl (Fin n)) hk2 hkn
      (T, fun i ↦ ⟨(cs i).1, by simpa [NestedTree.isOrderedBinomialWRT_iff] using (cs i).2⟩)).1 =
    (orderedContaminatedEquivFin hk2 hkn (T, cs)).1 := by
  simp only [orderedContaminatedEquiv_apply, orderedContaminatedEquivFin_apply, Equiv.refl_symm,
    Equiv.coe_refl, Function.id_comp]
  exact NestedTree.ofIsolationTree_congr fun i _ ↦ by by_cases h : i.1 < k <;> simp [h]

private lemma dite_castLE_eq {α : Type*} {n k : ℕ} (hkn : k ≤ n) (g : Fin k → α) (d : α)
    (j : Fin k) {i : Fin n} (hi : i = Fin.castLE hkn j) :
    (if h : i.1 < k then g ⟨i.1, h⟩ else d) = g j := by
  subst hi; simp [j.2]

/-- Pathwise test-count decomposition for `orderedContaminatedEquiv` at an explicit leftmost
defective index `j : Fin k`. -/
theorem numTests_orderedContaminatedEquiv {U : Type*} [Fintype U] [DecidableEq U] {n k : ℕ}
    (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))})
    {x : U → Bool} {j : Fin k}
    (htrue : x (u (Fin.castLE hkn j)) = true)
    (hfirst : ∀ r : Fin k, r < j → x (u (Fin.castLE hkn r)) = false) :
    (orderedContaminatedEquiv u hk2 hkn (T, cs)).1.numTests x =
      BinaryTreeShape.pathDepth T.1 j + (cs j).1.numTests x := by
  let f : Fin k → U := u ∘ Fin.castLE hkn
  have hf : Function.Injective f := u.injective.comp (Fin.castLE_injective hkn)
  have hll : (BinaryTreeShape.map f T.1).leafLabels = List.ofFn f := by
    rw [BinaryTreeShape.leafLabels_map, BinaryTreeShape.isAlphabeticFin_iff.mp T.2, List.map_ofFn,
      Function.comp_id]
  have hnd : (BinaryTreeShape.map f T.1).leafLabels.Nodup := hll ▸ List.nodup_ofFn.mpr hf
  obtain ⟨idx, hget, hlt_map⟩ := exists_fin_of_eq_ofFn hll j
  rw [orderedContaminatedEquiv_apply]
  change (NestedTree.ofIsolationTree _ (BinaryTreeShape.map f T.1)).numTests x = _
  rw [NestedTree.numTests_ofIsolationTree _ hnd (idx := idx) (hget ▸ htrue) fun r hr ↦ by
    obtain ⟨r', hr', hr_eq⟩ := hlt_map r hr
    exact hr_eq ▸ hfirst r' hr']
  rw [hget, BinaryTreeShape.pathDepth_map hf T.1 j]
  exact congrArg (BinaryTreeShape.pathDepth T.1 j + ·) (congrArg (NestedTree.numTests · x)
    (dite_castLE_eq hkn (fun i ↦ (cs i).1) .stop j (u.symm_apply_apply (Fin.castLE hkn j))))

/-- Pathwise test-count decomposition on `Fin n` for `orderedContaminatedEquivFin`. -/
theorem numTests_orderedContaminatedEquivFin {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree (Fin n) // π.IsOrderedBinomialOn (suffixFin n (j.1 + 1))})
    {x : Fin n → Bool} {j : Fin k}
    (htrue : x (Fin.castLE hkn j) = true)
    (hfirst : ∀ r : Fin k, r < j → x (Fin.castLE hkn r) = false) :
    (orderedContaminatedEquivFin hk2 hkn (T, cs)).1.numTests x =
      BinaryTreeShape.pathDepth T.1 j + (cs j).1.numTests x := by
  rw [← orderedContaminatedEquiv_refl hk2 hkn T cs]
  exact numTests_orderedContaminatedEquiv (Equiv.refl (Fin n)) hk2 hkn T _ htrue hfirst

/-- Pathwise test-count decomposition phrased via the minimum defective index
`j(x) = min' {j : Fin k | x (u_j) = true}` whenever `poolTest (prefixUnits u k) x = true`. -/
theorem numTests_orderedContaminatedEquiv_min {U : Type*} [Fintype U] [DecidableEq U] {n k : ℕ}
    (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))})
    {x : U → Bool} (hx : poolTest (prefixUnits u k) x = true) :
    let S := Finset.univ.filter fun j : Fin k ↦ x (u (Fin.castLE hkn j)) = true
    have hS : S.Nonempty := by
      obtain ⟨v, hv, hxv⟩ := poolTest_eq_true_iff.mp hx
      exact ⟨⟨(u.symm v).1, mem_prefixUnits.mp hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castLE] using hxv⟩⟩
    let jx := S.min' hS
    (orderedContaminatedEquiv u hk2 hkn (T, cs)).1.numTests x =
      BinaryTreeShape.pathDepth T.1 jx + (cs jx).1.numTests x := by
  intro S hS jx
  refine numTests_orderedContaminatedEquiv u hk2 hkn T cs
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2 fun r hr ↦ ?_
  cases hxr : x (u (Fin.castLE hkn r))
  · rfl
  · exact False.elim (not_le_of_gt hr
      (Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr⟩)))

/-- **Contaminated mass decomposition for `orderedContaminatedEquiv`**: `M_cont` equals
`∑ j : Fin k, (p (u_j) * ∏ r < j, (1 - p (u_r))) *`
`(PaperLib.BinaryTreeShape.pathDepth T.1 j + (cs j).expectedTests p)`. -/
theorem contaminatedMassTests_orderedContaminatedEquiv {U : Type*} [Fintype U] [DecidableEq U]
    {n k : ℕ} (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n) (p : U → ℝ)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))}) :
    (orderedContaminatedEquiv u hk2 hkn (T, cs)).1.contaminatedMassTests p (prefixUnits u k) =
      ∑ j : Fin k,
        (p (u (Fin.castLE hkn j)) *
          ∏ r ∈ Finset.univ.filter (· < j), (1 - p (u (Fin.castLE hkn r)))) *
        ((BinaryTreeShape.pathDepth T.1 j : ℝ) + (cs j).1.expectedTests p) := by
  let f : Fin k → U := u ∘ Fin.castLE hkn
  let cont : U → NestedTree U := fun v ↦
    if h : (u.symm v).1 < k then (cs ⟨(u.symm v).1, h⟩).1 else .stop
  have hf : Function.Injective f := u.injective.comp (Fin.castLE_injective hkn)
  have hll : (BinaryTreeShape.map f T.1).leafLabels = List.ofFn f := by
    rw [BinaryTreeShape.leafLabels_map, BinaryTreeShape.isAlphabeticFin_iff.mp T.2, List.map_ofFn,
      Function.comp_id]
  have hnd : (BinaryTreeShape.map f T.1).leafLabels.Nodup := hll ▸ List.nodup_ofFn.mpr hf
  have hset : (BinaryTreeShape.map f T.1).leafLabels.toFinset = prefixUnits u k := by
    ext v; rw [hll, List.mem_toFinset, List.mem_ofFn, mem_prefixUnits]
    exact ⟨fun ⟨j, hj⟩ ↦ by simp [f, ← hj],
      fun hv ↦ ⟨⟨(u.symm v).1, hv⟩, by simp [f, Fin.castLE]⟩⟩
  have ht :
      (NestedTree.ofIsolationTree cont (BinaryTreeShape.map f T.1)).IsContaminatedNestedOn
        Finset.univ (prefixUnits u k) :=
    (orderedContaminatedEquiv u hk2 hkn (T, cs)).2.isContaminatedNestedOn
  rw [orderedContaminatedEquiv_apply]
  change (NestedTree.ofIsolationTree cont
    (BinaryTreeShape.map f T.1)).contaminatedMassTests p (prefixUnits u k) = _
  rw [ht.contaminatedMassTests_ofIsolationTree p hnd hset,
    sum_fin_of_eq_ofFn hll p fun v ↦
      (BinaryTreeShape.pathDepth (BinaryTreeShape.map f T.1) v : ℝ) + (cont v).expectedTests p]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [BinaryTreeShape.pathDepth_map hf T.1 j]
  exact congrArg (fun y ↦ _ * ((BinaryTreeShape.pathDepth T.1 j : ℝ) + y))
    (congrArg (NestedTree.expectedTests p)
      (dite_castLE_eq hkn (fun i ↦ (cs i).1) .stop j (u.symm_apply_apply (Fin.castLE hkn j))))

/-- Contaminated mass decomposition on `Fin n` for `orderedContaminatedEquivFin`. -/
theorem contaminatedMassTests_orderedContaminatedEquivFin {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (p : Fin n → ℝ)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree (Fin n) // π.IsOrderedBinomialOn (suffixFin n (j.1 + 1))}) :
    (orderedContaminatedEquivFin hk2 hkn (T, cs)).1.contaminatedMassTests p (prefixFin n k) =
      ∑ j : Fin k,
        (p (Fin.castLE hkn j) *
          ∏ r ∈ Finset.univ.filter (· < j), (1 - p (Fin.castLE hkn r))) *
        ((BinaryTreeShape.pathDepth T.1 j : ℝ) + (cs j).1.expectedTests p) := by
  rw [← orderedContaminatedEquiv_refl hk2 hkn T cs, ← prefixUnits_refl n k]
  exact contaminatedMassTests_orderedContaminatedEquiv (Equiv.refl (Fin n)) hk2 hkn p T _

/-- Conditional leftmost-defective weight vector on `Fin k` induced by `p : Fin n → ℝ`:
`w j = (p j * ∏ r < j, (1 - p r)) / (1 - ∏ r : Fin k, (1 - p r))`. -/
noncomputable def contaminatedWeightsFin {n : ℕ} (p : Fin n → ℝ) {k : ℕ} (hkn : k ≤ n) :
    Fin k → ℝ := fun j ↦
  (p (Fin.castLE hkn j) * ∏ r ∈ Finset.univ.filter (· < j), (1 - p (Fin.castLE hkn r))) /
    (1 - ∏ r : Fin k, (1 - p (Fin.castLE hkn r)))

/-- Definitional unfolding of `PaperLib.InformationTheory.contaminatedWeightsFin`. -/
theorem contaminatedWeightsFin_def {n : ℕ} (p : Fin n → ℝ) {k : ℕ} (hkn : k ≤ n) :
    contaminatedWeightsFin p hkn = fun j ↦
      (p (Fin.castLE hkn j) * ∏ r ∈ Finset.univ.filter (· < j), (1 - p (Fin.castLE hkn r))) /
        (1 - ∏ r : Fin k, (1 - p (Fin.castLE hkn r))) := by rfl

@[simp, grind =] theorem contaminatedWeightsFin_apply {n : ℕ} (p : Fin n → ℝ) {k : ℕ}
    (hkn : k ≤ n) (j : Fin k) :
    contaminatedWeightsFin p hkn j =
      (p (Fin.castLE hkn j) * ∏ r ∈ Finset.univ.filter (· < j), (1 - p (Fin.castLE hkn r))) /
        (1 - ∏ r : Fin k, (1 - p (Fin.castLE hkn r))) := by rfl

/-- Conditional leftmost-defective weight vector on `Fin k` along an ordering `u : Fin n ≃ U`. -/
noncomputable def contaminatedWeights {U : Type*} {n : ℕ} (u : Fin n ≃ U) (p : U → ℝ)
    {k : ℕ} (hkn : k ≤ n) : Fin k → ℝ := contaminatedWeightsFin (p ∘ u) hkn

/-- Definitional unfolding of `PaperLib.InformationTheory.contaminatedWeights`. -/
theorem contaminatedWeights_def {U : Type*} {n : ℕ} (u : Fin n ≃ U) (p : U → ℝ) {k : ℕ}
    (hkn : k ≤ n) : contaminatedWeights u p hkn = contaminatedWeightsFin (p ∘ u) hkn := by rfl

@[simp, grind =] theorem contaminatedWeights_apply {U : Type*} {n : ℕ} (u : Fin n ≃ U) (p : U → ℝ)
    {k : ℕ} (hkn : k ≤ n) (j : Fin k) :
    contaminatedWeights u p hkn j =
      (p (u (Fin.castLE hkn j)) *
          ∏ r ∈ Finset.univ.filter (· < j), (1 - p (u (Fin.castLE hkn r)))) /
        (1 - ∏ r : Fin k, (1 - p (u (Fin.castLE hkn r)))) := by rfl

private lemma sum_leftmost_defective_weights (k : ℕ) (g : Fin k → ℝ) :
    (∑ j : Fin k, g j * ∏ r ∈ Finset.univ.filter (· < j), (1 - g r)) =
      1 - ∏ r : Fin k, (1 - g r) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hcast : ∀ i : Fin m,
        (∏ r ∈ Finset.univ.filter (· < Fin.castSucc i), (1 - g r)) =
          ∏ r ∈ Finset.univ.filter (· < i), (1 - g (Fin.castSucc r)) := fun i ↦
      Finset.prod_bij (fun r hr ↦ ⟨r.1, (Fin.lt_def.mp (Finset.mem_filter.mp hr).2).trans i.2⟩)
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr ⊢; exact hr)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa only [Fin.mk.injEq] using h))
        (fun s hs ↦ ⟨Fin.castSucc s, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hs ⊢; exact hs,
          rfl⟩)
        (fun _ _ ↦ rfl)
    have hlast : (∏ r ∈ Finset.univ.filter (· < Fin.last m), (1 - g r)) =
        ∏ i : Fin m, (1 - g (Fin.castSucc i)) :=
      Finset.prod_bij (fun r hr ↦ ⟨r.1, Fin.lt_def.mp (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa only [Fin.mk.injEq] using h))
        (fun i _ ↦ ⟨Fin.castSucc i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last i⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hcast, hlast]; rw [ih (fun i ↦ g (Fin.castSucc i))]; ring

/-- Whenever `1 - ∏ r : Fin k, (1 - p (u_r)) ≠ 0`, the conditional weights
`contaminatedWeights u p hkn` sum to `1`. -/
theorem sum_contaminatedWeights_eq_one {U : Type*} {n k : ℕ} (u : Fin n ≃ U) (p : U → ℝ)
    (hkn : k ≤ n) (hα : 1 - ∏ r : Fin k, (1 - p (u (Fin.castLE hkn r))) ≠ 0) :
    ∑ j : Fin k, contaminatedWeights u p hkn j = 1 := by
  simp_rw [contaminatedWeights_apply, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_leftmost_defective_weights k fun j ↦ p (u (Fin.castLE hkn j)), mul_inv_cancel₀ hα]

/-- Under prior defect probabilities in `[0, 1]` and positive contamination probability
`0 < 1 - ∏ r : Fin k, (1 - p (u_r))`, each `contaminatedWeights u p hkn j` lies in `[0, 1]`. -/
theorem contaminatedWeights_mem_Icc {U : Type*} {n k : ℕ} (u : Fin n ≃ U) {p : U → ℝ}
    (hkn : k ≤ n) (hp : ∀ r : Fin k, p (u (Fin.castLE hkn r)) ∈ Set.Icc 0 1)
    (hα : 0 < 1 - ∏ r : Fin k, (1 - p (u (Fin.castLE hkn r)))) (j : Fin k) :
    contaminatedWeights u p hkn j ∈ Set.Icc 0 1 := by
  have hnn : ∀ i : Fin k, 0 ≤ contaminatedWeights u p hkn i := fun i ↦ by
    rw [contaminatedWeights_apply]
    refine div_nonneg (mul_nonneg (hp i).1 (Finset.prod_nonneg fun r _ ↦ ?_)) hα.le
    linarith [(hp r).2]
  refine ⟨hnn j, ?_⟩
  rw [← sum_contaminatedWeights_eq_one u p hkn hα.ne']
  exact Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)

private lemma pureProb_prefixUnits {U : Type*} {n k : ℕ} (u : Fin n ≃ U) (hkn : k ≤ n)
    (p : U → ℝ) :
    pureProb p (prefixUnits u k) = ∏ r : Fin k, (1 - p (u (Fin.castLE hkn r))) := by
  rw [prefixUnits_def, pureProb_map, ← map_castLE_univ hkn, pureProb_map, pureProb_def]; rfl

/-- **Conditional expectation weighted-path-length identity for `orderedContaminatedEquiv`**:
the conditional expected test count on `prefixUnits u k` decomposes into
`PaperLib.BinaryTreeShape.weightedPathLength w T.1 + ∑ j : Fin k, w j * (cs j).1.expectedTests p`.
-/
theorem contaminatedExpectedTests_orderedContaminatedEquiv {U : Type*} [Fintype U] [DecidableEq U]
    {n k : ℕ} (u : Fin n ≃ U) (hk2 : 2 ≤ k) (hkn : k ≤ n) (p : U → ℝ)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree U // π.IsOrderedBinomialWRT u (suffixUnits u (j.1 + 1))}) :
    (orderedContaminatedEquiv u hk2 hkn (T, cs)).1.contaminatedExpectedTests p (prefixUnits u k) =
      BinaryTreeShape.weightedPathLength (contaminatedWeights u p hkn) T.1 +
        ∑ j : Fin k, contaminatedWeights u p hkn j * (cs j).1.expectedTests p := by
  rw [NestedTree.contaminatedExpectedTests_def, pureProb_prefixUnits u hkn p,
    contaminatedMassTests_orderedContaminatedEquiv, BinaryTreeShape.weightedPathLength_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [contaminatedWeights_apply]; ring

/-- Conditional expectation weighted-path-length identity on `Fin n` for
`orderedContaminatedEquivFin`. -/
theorem contaminatedExpectedTests_orderedContaminatedEquivFin {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (p : Fin n → ℝ)
    (T : {T : BinaryTreeShape (Fin k) // BinaryTreeShape.IsAlphabeticFin k T})
    (cs : (j : Fin k) →
      {π : NestedTree (Fin n) // π.IsOrderedBinomialOn (suffixFin n (j.1 + 1))}) :
    (orderedContaminatedEquivFin hk2 hkn (T, cs)).1.contaminatedExpectedTests p (prefixFin n k) =
      BinaryTreeShape.weightedPathLength (contaminatedWeightsFin p hkn) T.1 +
        ∑ j : Fin k, contaminatedWeightsFin p hkn j * (cs j).1.expectedTests p := by
  rw [← orderedContaminatedEquiv_refl hk2 hkn T cs, ← prefixUnits_refl n k]
  exact contaminatedExpectedTests_orderedContaminatedEquiv (Equiv.refl (Fin n)) hk2 hkn p T _

/-- Direct conditional expectation decomposition of any ordered contaminated-mode strategy `t` on
`(Finset.univ, prefixUnits u k)` via `(orderedContaminatedEquiv u hk2 hkn).symm`. -/
theorem NestedTree.IsOrderedContaminatedWRT.contaminatedExpectedTests_eq {U : Type*} [Fintype U]
    [DecidableEq U] {n k : ℕ} {u : Fin n ≃ U} (hk2 : 2 ≤ k) (hkn : k ≤ n) (p : U → ℝ)
    {t : NestedTree U} (ht : t.IsOrderedContaminatedWRT u Finset.univ (prefixUnits u k)) :
    let decomp := (orderedContaminatedEquiv u hk2 hkn).symm ⟨t, ht⟩
    t.contaminatedExpectedTests p (prefixUnits u k) =
      BinaryTreeShape.weightedPathLength (contaminatedWeights u p hkn) decomp.1.1 +
        ∑ j : Fin k, contaminatedWeights u p hkn j * (decomp.2 j).1.expectedTests p := by
  intro decomp
  have happ : (orderedContaminatedEquiv u hk2 hkn decomp).1 = t :=
    congrArg Subtype.val ((orderedContaminatedEquiv u hk2 hkn).apply_symm_apply ⟨t, ht⟩)
  rw [← happ]
  exact contaminatedExpectedTests_orderedContaminatedEquiv u hk2 hkn p decomp.1 decomp.2

end ExpectationsAndWeights

end PaperLib.InformationTheory
end
