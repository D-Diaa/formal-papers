/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.ForestRefinement

import PaperLib.Combinatorics.Digraph.ConvexForestAlgebra
import PaperLib.Combinatorics.Digraph.LabeledAtomTree

/-!
# Related Entering Forests, Atom Outgoing Agreement, and Induced Atom-Tree Structure

This module establishes the related-forest (ancestor/descendant) theorems for minimum-weight
spanning entering forests, outgoing-restriction agreement on subset-algebra atoms under discrete
equality and strict convexity, and unconditional induced entering-tree results on atoms:

1. **Related entering forests (`PaperLib.Digraph.IsDescendant`)**:
   - `PaperLib.Digraph.IsDescendant R F`: `R` is a descendant of `F` (equivalently `F` is an
     ancestor of `R`) when `R` merges a component `F.inSubtreeVerts y` (`y ∈ F.inForestRoots`)
     into the component of another root `x ∈ F.inForestRoots` while inducing an entering tree on
     `F.inSubtreeVerts y` and preserving all remaining components and outgoing arcs outside
     `F.inSubtreeVerts y`.
   - `PaperLib.WeightedDigraph.exists_descendant_mem_minKInForests`: whenever
     `W.graph.kInForests k` is nonempty, every `F ∈ W.minKInForests (k + 1)` admits a descendant
     `R ∈ W.minKInForests k`.
   - `PaperLib.WeightedDigraph.exists_ancestor_mem_minKInForests`: whenever
     `W.graph.kInForests (k + 1)` is nonempty, every `R ∈ W.minKInForests k` admits an ancestor
     `F ∈ W.minKInForests (k + 1)`.
2. **Outgoing-restriction atom realization**:
   - `PaperLib.WeightedDigraph.outRestrict_mem_of_pred_of_isEqConvexAt` and
     `PaperLib.WeightedDigraph.outRestrict_mem_of_succ_of_isEqConvexAt`: under `W.IsEqConvexAt k`,
     every forest in `W.minKInForests (k - 1)` or `W.minKInForests (k + 1)` agrees on outgoing
     arcs from any atom `E ∈ Digraph.forestAtoms (W.minKInForests k)` with some
     `G ∈ W.minKInForests k`.
   - `PaperLib.WeightedDigraph.outRestrict_mem_of_pred_unlabeledAtom`: under
     `W.IsStrictConvexAt k`, every `F ∈ W.minKInForests (k - 1)` agrees on outgoing arcs from any
     unlabeled atom with some `P ∈ W.minKInForests k`.
3. **Unconditional atom-induced entering-tree theorems**:
   - `PaperLib.WeightedDigraph.induce_isInTree_of_card_eq_one` (boundary level `k = 1`),
   - `PaperLib.WeightedDigraph.induce_isInTree_of_inForestRootCount_eq_card` (boundary level
     `k = Nat.card V`),
   - `PaperLib.WeightedDigraph.induce_isInTree_of_pred_labeledAtom` (labeled atoms at level `k` for
     minimal `(k - 1)`-component forests under `W.IsStrictConvexAt k`).

## Main declarations

- `PaperLib.Digraph.IsDescendant`, `PaperLib.Digraph.isDescendant_def`,
  `PaperLib.Digraph.IsDescendant.inForestRoots_subset`,
  `PaperLib.Digraph.IsDescendant.induce_eq_of_mem_roots`
- `PaperLib.WeightedDigraph.exists_descendant_mem_minKInForests`,
  `PaperLib.WeightedDigraph.exists_ancestor_mem_minKInForests`
- `PaperLib.WeightedDigraph.outRestrict_mem_of_pred_of_isEqConvexAt`,
  `PaperLib.WeightedDigraph.outRestrict_mem_of_succ_of_isEqConvexAt`,
  `PaperLib.WeightedDigraph.outRestrict_mem_of_pred_unlabeledAtom`
- `PaperLib.WeightedDigraph.induce_isInTree_of_card_eq_one`,
  `PaperLib.WeightedDigraph.induce_isInTree_of_inForestRootCount_eq_card`,
  `PaperLib.WeightedDigraph.induce_isInTree_of_pred_labeledAtom`

## References

* V. A. Buslov, *Structure of minimum-weight directed forests: related forests and convexity
  inequalities*, J. Math. Sci. **247** (2020), no. 3, 383–393, DOI `10.1007/s10958-020-04808-y`.
* V. A. Buslov, *The structure of directed forests of minimal weight: algebra of subsets*,
  J. Math. Sci. **255** (2021), no. 1, 1–16, DOI `10.1007/s10958-021-05345-y`.
* J. Edmonds, *Optimum branchings*, J. Res. Nat. Bur. Standards Sect. B **71B** (1967), no. 4,
  233–240, DOI `10.6028/jres.071b.032`.
-/

open Finset Function Relation

namespace PaperLib

namespace Digraph

section RelatedForests
variable {V : Type*}

/-- An entering forest `R` is a descendant of an entering forest `F` (equivalently `F` is an
ancestor of `R`) if there exist distinct roots `x, y ∈ F.inForestRoots` such that
`R.inForestRoots = F.inForestRoots \ {y}`, `R` agrees with `F` outside `F.inSubtreeVerts y`, all
other components `q ≠ x` coincide, `R.inSubtreeVerts x = F.inSubtreeVerts x ∪ F.inSubtreeVerts y`,
and `R.induce (F.inSubtreeVerts y)` is an entering tree. -/
public def IsDescendant (R F : _root_.Digraph V) : Prop :=
  R.IsInForest ∧ F.IsInForest ∧
    ∃ x ∈ F.inForestRoots, ∃ y ∈ F.inForestRoots, x ≠ y ∧
      R.inForestRoots = F.inForestRoots \ {y} ∧
      (∀ u, u ∉ F.inSubtreeVerts y → R.Adj u = F.Adj u) ∧
      (∀ q ∈ R.inForestRoots, q ≠ x → R.inSubtreeVerts q = F.inSubtreeVerts q) ∧
      R.inSubtreeVerts x = F.inSubtreeVerts x ∪ F.inSubtreeVerts y ∧
      (R.induce (F.inSubtreeVerts y)).IsInTree

/-- Definitional unfolding of `PaperLib.Digraph.IsDescendant`. -/
public lemma isDescendant_def (R F : _root_.Digraph V) :
    IsDescendant R F =
      (R.IsInForest ∧ F.IsInForest ∧
        ∃ x ∈ F.inForestRoots, ∃ y ∈ F.inForestRoots, x ≠ y ∧
          R.inForestRoots = F.inForestRoots \ {y} ∧
          (∀ u, u ∉ F.inSubtreeVerts y → R.Adj u = F.Adj u) ∧
          (∀ q ∈ R.inForestRoots, q ≠ x → R.inSubtreeVerts q = F.inSubtreeVerts q) ∧
          R.inSubtreeVerts x = F.inSubtreeVerts x ∪ F.inSubtreeVerts y ∧
          (R.induce (F.inSubtreeVerts y)).IsInTree) := by
  unfold IsDescendant; rfl

/-- Any descendant `R` of `F` preserves every non-root vertex of `F` as a non-root vertex of
`R` (`R.inForestRoots ⊆ F.inForestRoots`). -/
public theorem IsDescendant.inForestRoots_subset {R F : _root_.Digraph V}
    (h : IsDescendant R F) :
    R.inForestRoots ⊆ F.inForestRoots := by
  obtain ⟨_, _, _, _, _, _, _, hroots, _⟩ := h
  rw [hroots]
  exact Set.sdiff_subset

private lemma disjoint_inSubtreeVerts_of_mem_roots {F : _root_.Digraph V} (hF : F.IsInForest)
    {x y : V} (hx : x ∈ F.inForestRoots) (hy : y ∈ F.inForestRoots) (hxy : x ≠ y) :
    Disjoint (F.inSubtreeVerts x) (F.inSubtreeVerts y) := by
  rw [Set.disjoint_left]
  intro u hux huy
  have hx_sink : F.IsSink x := _root_.Digraph.mem_inForestRoots_iff.mp hx
  have hy_sink : F.IsSink y := _root_.Digraph.mem_inForestRoots_iff.mp hy
  rcases hF.comparable_of_reflTransGen_left
      (_root_.Digraph.mem_inSubtreeVerts_iff.mp hux)
      (_root_.Digraph.mem_inSubtreeVerts_iff.mp huy) with h1 | h1
  · cases h1 using Relation.ReflTransGen.head_induction_on with
    | refl => exact hxy rfl
    | @head _ z hxz _ => exact hx_sink z hxz
  · cases h1 using Relation.ReflTransGen.head_induction_on with
    | refl => exact hxy rfl
    | @head _ z hyz _ => exact hy_sink z hyz

/-- If `R` is a descendant of `F`, then for every surviving root `q ∈ R.inForestRoots`, `R` and `F`
induce the same subdigraph on `F.inSubtreeVerts q`. -/
public theorem IsDescendant.induce_eq_of_mem_roots {R F : _root_.Digraph V}
    (h : IsDescendant R F) :
    ∀ q ∈ R.inForestRoots, R.induce (F.inSubtreeVerts q) = F.induce (F.inSubtreeVerts q) := by
  obtain ⟨_, hF, _, _, y, hy, _, hroots, hout, _, _⟩ := h
  intro q hq
  have hqF : q ∈ F.inForestRoots := (hroots ▸ hq).1
  have hqy : q ≠ y := fun heq ↦ (hroots ▸ hq).2 (Set.mem_singleton_iff.mpr heq)
  refine _root_.Digraph.induce_eq_of_forall_mem fun u hu ↦ hout u ?_
  exact Set.disjoint_left.mp (disjoint_inSubtreeVerts_of_mem_roots hF hqF hy hqy) hu

end RelatedForests

end Digraph

namespace WeightedDigraph
variable {V : Type*}

section RelatedMinForests

private lemma exists_comp_arcReplace_lt_of_not_isInTree [Finite V] {W : _root_.WeightedDigraph V}
    {k : ℕ} {R F : _root_.Digraph V} (hR : R ∈ W.minKInForests k)
    (hF : F ∈ W.minKInForests (k + 1)) {y : V} (hy : y ∈ F.inForestRoots)
    (hdisj : Disjoint (F.inSubtreeVerts y) R.inForestRoots)
    (hout : ∀ u, u ∉ F.inSubtreeVerts y → R.Adj u = F.Adj u)
    (hnot : ¬ (R.induce (F.inSubtreeVerts y)).IsInTree) :
    ∃ P ∈ W.minKInForests k, ∃ Q ∈ W.minKInForests (k + 1),
      F.hammingDist P < F.hammingDist R ∧ R.hammingDist Q < R.hammingDist F := by
  classical
  let D := F.inSubtreeVerts y
  have hF_in := W.isInForest_of_mem_minKInForests hF
  have hR_in := W.isInForest_of_mem_minKInForests hR
  have hyD : y ∈ D := _root_.Digraph.self_mem_inSubtreeVerts F y
  have hRD_in : (R.induce D).IsInForest := hR_in.induce D
  let s₁ : D := (R.induce D).inForestRoot ⟨y, hyD⟩
  have hs₁ : (R.induce D).IsSink s₁ := hRD_in.inForestRoot_isSink _
  have hs₁_root : s₁ ∈ (R.induce D).inForestRoots := _root_.Digraph.mem_inForestRoots_iff.mpr hs₁
  have hex_s₂ : ∃ s₂ : D, (R.induce D).IsSink s₂ ∧ s₂ ≠ s₁ := by
    by_contra huniq
    push Not at huniq
    exact hnot ((hR_in.induce_isInTree_iff_existsUnique_sink ⟨y, hyD⟩).mpr ⟨s₁, hs₁, huniq⟩)
  obtain ⟨s₂, hs₂, hs₂₁⟩ := hex_s₂
  have hs₂_root : s₂ ∈ (R.induce D).inForestRoots := _root_.Digraph.mem_inForestRoots_iff.mpr hs₂
  let comp : D → Set V := fun s ↦ Subtype.val '' (R.induce D).inSubtreeVerts s
  have hcomp_disj : Disjoint (comp s₁) (comp s₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    exact Set.disjoint_left.mp (hRD_in.pairwiseDisjoint_inSubtreeVerts hs₁_root hs₂_root hs₂₁.symm)
      hz₁ (Subtype.ext heq ▸ hz₂)
  obtain ⟨sC, hsC_sink, hyC⟩ : ∃ sC : D, (R.induce D).IsSink sC ∧ y ∉ comp sC := by
    by_cases hy₁ : y ∈ comp s₁
    · exact ⟨s₂, hs₂, fun hy₂ ↦ Set.disjoint_left.mp hcomp_disj hy₁ hy₂⟩
    · exact ⟨s₁, hs₁, hy₁⟩
  have hsC_root : sC ∈ (R.induce D).inForestRoots :=
    _root_.Digraph.mem_inForestRoots_iff.mpr hsC_sink
  let C := comp sC
  have hCD : C ⊆ D := fun _ ⟨z, _, hz⟩ ↦ hz ▸ z.2
  have hsCC : sC.1 ∈ C := ⟨sC, _root_.Digraph.self_mem_inSubtreeVerts (R.induce D) sC, rfl⟩
  have hinR : R.reverse.extBoundary C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha_ext ↦ by
    rw [_root_.Digraph.mem_extBoundary_iff, _root_.Digraph.outImage_reverse,
      _root_.Digraph.mem_inImage_iff] at ha_ext
    obtain ⟨⟨_, ⟨zb, hzb, rfl⟩, habR⟩, haC⟩ := ha_ext
    by_cases haD : a ∈ D
    · exact haC ⟨⟨a, haD⟩, _root_.Digraph.mem_inSubtreeVerts_of_adj (R.induce_adj.mpr habR) hzb,
        rfl⟩
    · have habF : F.Adj a zb.1 := (hout a haD) ▸ habR
      exact haD (_root_.Digraph.mem_inSubtreeVerts_of_adj habF zb.2)
  have hP_in : (R.arcReplace F C).IsInForest :=
    hR_in.arcReplace_of_inBoundary_eq_empty hF_in hinR
  have hQ_in : (F.arcReplace R C).IsInForest := by
    refine hF_in.arcReplace_of_unreachable hR_in fun x hx u hu hxu ↦ ?_
    rw [_root_.Digraph.mem_extBoundary_iff, _root_.Digraph.mem_outImage_iff] at hx
    obtain ⟨⟨_, ⟨zc, hzc, rfl⟩, hcxR⟩, hxC⟩ := hx
    have hxD : x ∉ D := fun hxD ↦ hxC ⟨⟨x, hxD⟩,
      hRD_in.mem_inSubtreeVerts_of_root_of_adj hsC_root (R.induce_adj.mpr hcxR) hzc, rfl⟩
    rw [_root_.Digraph.mem_extBoundary_iff, _root_.Digraph.outImage_reverse,
      _root_.Digraph.mem_inImage_iff] at hu
    obtain ⟨⟨d, hdC, hudF⟩, _⟩ := hu
    have huD : u ∈ D := _root_.Digraph.mem_inSubtreeVerts_of_adj hudF (hCD hdC)
    have hback : ∀ a b, ReflTransGen F.Adj a b → b ∈ D → a ∈ D := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun hb ↦ hb
      | @head c d hcd _ ih => exact fun hb ↦ _root_.Digraph.mem_inSubtreeVerts_of_adj hcd (ih hb)
    exact hxD (hback x u hxu huD)
  have hRC0 : (R.inForestRoots ∩ C).ncard = 0 :=
    (Set.ncard_eq_zero (Set.toFinite _)).mpr <| Set.eq_empty_of_forall_notMem fun q ⟨hqR, hqC⟩ ↦
      Set.disjoint_left.mp hdisj (hCD hqC) hqR
  have hFC0 : (F.inForestRoots ∩ C).ncard = 0 :=
    (Set.ncard_eq_zero (Set.toFinite _)).mpr <| Set.eq_empty_of_forall_notMem fun q ⟨hqF, hqC⟩ ↦ by
      have hqy : q = y :=
        (hF_in.inForestRoot_of_isSink (_root_.Digraph.mem_inForestRoots_iff.mp hqF)).symm.trans
          ((hF_in.mem_inSubtreeVerts_iff_inForestRoot_eq hy q).mp (hCD hqC))
      exact hyC (hqy ▸ hqC)
  obtain ⟨hP_min, hQ_min⟩ :=
    W.arcReplace_mem_minKInForests_of_eq hR hF hP_in hQ_in (hRC0.trans hFC0.symm)
  obtain ⟨w, hsw⟩ : ∃ w : V, R.Adj sC.1 w := by
    by_contra hall
    push Not at hall
    exact Set.disjoint_left.mp hdisj sC.2 (_root_.Digraph.mem_inForestRoots_iff.mpr hall)
  have hwD : w ∉ D := fun hw ↦ hsC_sink ⟨w, hw⟩ (R.induce_adj.mpr hsw)
  have hsC_neq : F.Adj sC.1 ≠ R.Adj sC.1 := by
    intro heq
    have hswF : F.Adj sC.1 w := heq ▸ hsw
    exact hwD (hF_in.mem_inSubtreeVerts_of_root_of_adj hy hswF sC.2)
  have hltP : F.hammingDist (R.arcReplace F C) < F.hammingDist R := by
    refine _root_.Digraph.hammingDist_lt_of_eq_on (fun u hu ↦ ?_)
      (_root_.Digraph.adj_arcReplace_eq_of_mem hsCC).symm hsC_neq
    by_cases huC : u ∈ C
    · rw [_root_.Digraph.adj_arcReplace_eq_of_mem huC] at hu
      exact (hu rfl).elim
    · rwa [_root_.Digraph.adj_arcReplace_eq_of_not_mem huC] at hu
  have hltQ : R.hammingDist (F.arcReplace R C) < R.hammingDist F := by
    refine _root_.Digraph.hammingDist_lt_of_eq_on (fun u hu ↦ ?_)
      (_root_.Digraph.adj_arcReplace_eq_of_mem hsCC).symm hsC_neq.symm
    by_cases huC : u ∈ C
    · rw [_root_.Digraph.adj_arcReplace_eq_of_mem huC] at hu
      exact (hu rfl).elim
    · rwa [_root_.Digraph.adj_arcReplace_eq_of_not_mem huC] at hu
  exact ⟨R.arcReplace F C, hP_min, F.arcReplace R C, hQ_min, hltP, hltQ⟩

private lemma descendant_components_of_data [Finite V] {R F : _root_.Digraph V}
    (hR_in : R.IsInForest) (hF_in : F.IsInForest)
    (hRcnt : R.inForestRootCount + 1 = F.inForestRootCount)
    {y : V} (hy : y ∈ F.inForestRoots) (hout : ∀ u, u ∉ F.inSubtreeVerts y → R.Adj u = F.Adj u)
    (htree : (R.induce (F.inSubtreeVerts y)).IsInTree) :
    PaperLib.Digraph.IsDescendant R F := by
  let D := F.inSubtreeVerts y
  have hyD : y ∈ D := _root_.Digraph.self_mem_inSubtreeVerts F y
  have hroots_sub : F.inForestRoots \ {y} ⊆ R.inForestRoots := by
    rintro r ⟨hrF, hry⟩
    rw [_root_.Digraph.mem_inForestRoots_iff, _root_.Digraph.isSink_iff]
    intro w hw
    have hrD : r ∉ D := fun hr ↦ hry
      ((hF_in.inForestRoot_of_isSink (_root_.Digraph.mem_inForestRoots_iff.mp hrF)).symm.trans
        ((hF_in.mem_inSubtreeVerts_iff_inForestRoot_eq hy r).mp hr))
    exact (_root_.Digraph.mem_inForestRoots_iff.mp hrF) w (hout r hrD ▸ hw)
  have hroots_eq : R.inForestRoots = F.inForestRoots \ {y} := by
    have hcard_diff : (F.inForestRoots \ {y}).ncard = F.inForestRoots.ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hy) (Set.toFinite _), Set.ncard_singleton]
    have hcard_eq : (F.inForestRoots \ {y}).ncard = R.inForestRoots.ncard := by
      rw [_root_.Digraph.inForestRootCount_def, _root_.Digraph.inForestRootCount_def] at hRcnt
      omega
    exact (Set.eq_of_subset_of_ncard_le hroots_sub hcard_eq.ge (Set.toFinite _)).symm
  let x := R.inForestRoot y
  have hxR : x ∈ R.inForestRoots :=
    _root_.Digraph.mem_inForestRoots_iff.mpr (hR_in.inForestRoot_isSink y)
  have hx_mem : x ∈ F.inForestRoots ∧ x ≠ y := by
    have hmem := hroots_eq ▸ hxR
    exact ⟨hmem.1, hmem.2⟩
  have hD_root_x : ∀ z ∈ D, R.inForestRoot z = x := by
    obtain ⟨sD, hsD, hsD_uniq⟩ := (hR_in.induce_isInTree_iff_existsUnique_sink ⟨y, hyD⟩).mp htree
    have hRD := hR_in.induce D
    have hD_sD : ∀ z ∈ D, ReflTransGen R.Adj z sD.1 := fun z hz ↦ by
      have hroot_eq : (R.induce D).inForestRoot ⟨z, hz⟩ = sD :=
        hsD_uniq _ (hRD.inForestRoot_isSink ⟨z, hz⟩)
      have hreach := hroot_eq ▸ hRD.reflTransGen_inForestRoot ⟨z, hz⟩
      have hlift : ∀ a : D, ReflTransGen (R.induce D).Adj a sD → ReflTransGen R.Adj a.1 sD.1 :=
        fun a ha ↦ by
          induction ha using Relation.ReflTransGen.head_induction_on with
          | refl => exact .refl
          | @head a₁ b₁ hab _ ih => exact .head (R.induce_adj.mp hab) ih
      exact hlift ⟨z, hz⟩ hreach
    have hroot_reach : ∀ a b : V, ReflTransGen R.Adj a b → R.inForestRoot a = R.inForestRoot b :=
      fun a b hab ↦ by
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | @head a₁ b₁ h₁ _ ih => exact (hR_in.inForestRoot_of_adj h₁).trans ih
    have hsD_root : R.inForestRoot sD.1 = x := (hroot_reach y sD.1 (hD_sD y hyD)).symm
    intro z hz
    exact (hroot_reach z sD.1 (hD_sD z hz)).trans hsD_root
  have hF_in_R :
      ∀ q ∈ R.inForestRoots, F.inSubtreeVerts q ⊆ R.inSubtreeVerts q := fun q hq z hz ↦ by
    have hqF : q ∈ F.inForestRoots := (hroots_eq ▸ hq).1
    have hqy : q ≠ y := (hroots_eq ▸ hq).2
    have hdisj_qD := hF_in.pairwiseDisjoint_inSubtreeVerts hqF hy hqy
    have hzq : ReflTransGen F.Adj z q := _root_.Digraph.mem_inSubtreeVerts_iff.mp hz
    have hlift : ∀ a : V, ReflTransGen F.Adj a q → ReflTransGen R.Adj a q := fun a ha ↦ by
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head a₁ b₁ hab hbq ih =>
        have haF : a₁ ∈ F.inSubtreeVerts q :=
          _root_.Digraph.mem_inSubtreeVerts_of_adj hab
            (_root_.Digraph.mem_inSubtreeVerts_iff.mpr hbq)
        have haD : a₁ ∉ D := Set.disjoint_left.mp hdisj_qD haF
        exact .head (hout a₁ haD ▸ hab) ih
    exact _root_.Digraph.mem_inSubtreeVerts_iff.mpr (hlift z hzq)
  have hother : ∀ q ∈ R.inForestRoots, q ≠ x → R.inSubtreeVerts q = F.inSubtreeVerts q := by
    intro q hq hqx
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (hF_in_R q hq)
    have hzq : ReflTransGen R.Adj z q := _root_.Digraph.mem_inSubtreeVerts_iff.mp hz
    have hlift : ∀ a : V, ReflTransGen R.Adj a q → ReflTransGen F.Adj a q := fun a ha ↦ by
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head a₁ b₁ hab hbq ih =>
        have haq : R.inForestRoot a₁ = q :=
          (hR_in.mem_inSubtreeVerts_iff_inForestRoot_eq hq a₁).mp
            (_root_.Digraph.mem_inSubtreeVerts_of_adj hab
              (_root_.Digraph.mem_inSubtreeVerts_iff.mpr hbq))
        have haD : a₁ ∉ D := fun ha ↦ hqx (haq.symm.trans (hD_root_x a₁ ha))
        exact .head ((hout a₁ haD).symm ▸ hab) ih
    exact _root_.Digraph.mem_inSubtreeVerts_iff.mpr (hlift z hzq)
  have hx_eq : R.inSubtreeVerts x = F.inSubtreeVerts x ∪ D := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.union_subset (hF_in_R x hxR) fun z hzD ↦ ?_)
    · by_cases hzD : z ∈ D
      · exact Or.inr hzD
      · refine Or.inl ?_
        have hzx : ReflTransGen R.Adj z x := _root_.Digraph.mem_inSubtreeVerts_iff.mp hz
        have hlift : ∀ a : V, ReflTransGen R.Adj a x → a ∉ D → ReflTransGen F.Adj a x :=
          fun a ha ↦ by
            induction ha using Relation.ReflTransGen.head_induction_on with
            | refl => intro _; exact .refl
            | @head a₁ b₁ hab _ ih =>
              intro haD
              by_cases hbD : b₁ ∈ D
              · exact absurd
                  (_root_.Digraph.mem_inSubtreeVerts_of_adj ((hout a₁ haD).symm ▸ hab) hbD)
                  haD
              · exact .head ((hout a₁ haD).symm ▸ hab) (ih hbD)
        exact _root_.Digraph.mem_inSubtreeVerts_iff.mpr (hlift z hzx hzD)
    · exact (hR_in.mem_inSubtreeVerts_iff_inForestRoot_eq hxR z).mpr (hD_root_x z hzD)
  exact ⟨hR_in, hF_in, x, hx_mem.1, y, hy, hx_mem.2, hroots_eq, hout, hother, hx_eq, htree⟩

/-- **Related minimal forests — descendant existence**: if `(W.graph.kInForests k).Nonempty`,
every minimum-weight `(k + 1)`-component entering forest `F ∈ W.minKInForests (k + 1)` admits a
descendant `R ∈ W.minKInForests k`. -/
public theorem exists_descendant_mem_minKInForests [Finite V] {W : _root_.WeightedDigraph V}
    {k : ℕ} (hk : (W.graph.kInForests k).Nonempty) {F : _root_.Digraph V}
    (hF : F ∈ W.minKInForests (k + 1)) :
    ∃ R ∈ W.minKInForests k, PaperLib.Digraph.IsDescendant R F := by
  have hk_min : (W.minKInForests k).Nonempty := W.exists_mem_minKInForests_of_nonempty hk
  obtain ⟨R, hR, hmin⟩ :=
    W.exists_nearest_mem_minKInForests hk_min (fun R' ↦ F.hammingDist R')
  have hF_in := W.isInForest_of_mem_minKInForests hF
  have hR_in := W.isInForest_of_mem_minKInForests hR
  have hFcnt := W.inForestRootCount_of_mem_minKInForests hF
  have hRcnt := W.inForestRootCount_of_mem_minKInForests hR
  have hex_disj : ∃ y ∈ F.inForestRoots, Disjoint (F.inSubtreeVerts y) R.inForestRoots := by
    by_contra hall
    push Not at hall
    have hcard_le : F.inForestRootCount ≤ R.inForestRootCount := by
      have hsub : F.inForestRoots ⊆ (fun r ↦ F.inForestRoot r) '' R.inForestRoots := by
        intro s hs
        obtain ⟨r, hrs, hrR⟩ := Set.not_disjoint_iff.mp (hall s hs)
        exact ⟨r, hrR, (hF_in.mem_inSubtreeVerts_iff_inForestRoot_eq hs r).mp hrs⟩
      rw [_root_.Digraph.inForestRootCount_def, _root_.Digraph.inForestRootCount_def]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    omega
  obtain ⟨y, hy, hdisj⟩ := hex_disj
  let D := F.inSubtreeVerts y
  obtain ⟨hFR, hRF⟩ := hF_in.arcReplace_of_component hR_in hy
  obtain ⟨hF_D, hR_D⟩ := _root_.WeightedDigraph.roots_inter_component_of_disjoint hF_in hy hdisj
  change (F.inForestRoots ∩ D).ncard = 1 at hF_D
  change (R.inForestRoots ∩ D).ncard = 0 at hR_D
  have hFR_cnt : (F.inForestRoots ∩ D).ncard = (R.inForestRoots ∩ D).ncard + 1 := by
    rw [hF_D, hR_D]
  have hFR_min : F.arcReplace R D ∈ W.minKInForests k :=
    (W.arcReplace_mem_minKInForests_of_add rfl hF hR hFR hRF hFR_cnt).1
  have hout : ∀ u, u ∉ D → R.Adj u = F.Adj u := by
    intro u huD
    by_contra hneq
    have hlt_dist : F.hammingDist (F.arcReplace R D) < F.hammingDist R := by
      refine _root_.Digraph.hammingDist_lt_of_eq_on (fun v hv ↦ ?_)
        (_root_.Digraph.adj_arcReplace_eq_of_not_mem huD).symm (Ne.symm hneq)
      by_cases hvD : v ∈ D
      · rwa [_root_.Digraph.adj_arcReplace_eq_of_mem hvD] at hv
      · rw [_root_.Digraph.adj_arcReplace_eq_of_not_mem hvD] at hv
        exact (hv rfl).elim
    have hle_dist := hmin (F.arcReplace R D) hFR_min
    omega
  have htree : (R.induce D).IsInTree := by
    by_contra hnot
    obtain ⟨P, hP, _, _, hlt, _⟩ :=
      exists_comp_arcReplace_lt_of_not_isInTree hR hF hy hdisj hout hnot
    have hle := hmin P hP
    omega
  exact ⟨R, hR, descendant_components_of_data hR_in hF_in (by omega) hy hout htree⟩

/-- **Related minimal forests — ancestor existence**: if `(W.graph.kInForests (k + 1)).Nonempty`,
every minimum-weight `k`-component entering forest `R ∈ W.minKInForests k` admits an ancestor
`F ∈ W.minKInForests (k + 1)` (i.e., `PaperLib.Digraph.IsDescendant R F`). -/
public theorem exists_ancestor_mem_minKInForests [Finite V] {W : _root_.WeightedDigraph V} {k : ℕ}
    (hk1 : (W.graph.kInForests (k + 1)).Nonempty) {R : _root_.Digraph V}
    (hR : R ∈ W.minKInForests k) :
    ∃ F ∈ W.minKInForests (k + 1), PaperLib.Digraph.IsDescendant R F := by
  have hk1_min : (W.minKInForests (k + 1)).Nonempty :=
    W.exists_mem_minKInForests_of_nonempty hk1
  obtain ⟨F, hF, hmin⟩ :=
    W.exists_nearest_mem_minKInForests hk1_min (fun F' ↦ R.hammingDist F')
  have hR_in := W.isInForest_of_mem_minKInForests hR
  have hF_in := W.isInForest_of_mem_minKInForests hF
  have hRcnt := W.inForestRootCount_of_mem_minKInForests hR
  have hFcnt := W.inForestRootCount_of_mem_minKInForests hF
  have hex_disj : ∃ y ∈ F.inForestRoots, Disjoint (F.inSubtreeVerts y) R.inForestRoots := by
    by_contra hall
    push Not at hall
    have hcard_le : F.inForestRootCount ≤ R.inForestRootCount := by
      have hsub : F.inForestRoots ⊆ (fun r ↦ F.inForestRoot r) '' R.inForestRoots := by
        intro s hs
        obtain ⟨r, hrs, hrR⟩ := Set.not_disjoint_iff.mp (hall s hs)
        exact ⟨r, hrR, (hF_in.mem_inSubtreeVerts_iff_inForestRoot_eq hs r).mp hrs⟩
      rw [_root_.Digraph.inForestRootCount_def, _root_.Digraph.inForestRootCount_def]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    omega
  obtain ⟨y, hy, hdisj⟩ := hex_disj
  let D := F.inSubtreeVerts y
  obtain ⟨hFR, hRF⟩ := hF_in.arcReplace_of_component hR_in hy
  obtain ⟨hF_D, hR_D⟩ := _root_.WeightedDigraph.roots_inter_component_of_disjoint hF_in hy hdisj
  change (F.inForestRoots ∩ D).ncard = 1 at hF_D
  change (R.inForestRoots ∩ D).ncard = 0 at hR_D
  have hRF_cnt : (F.inForestRoots ∩ D).ncard = (R.inForestRoots ∩ D).ncard + 1 := by
    rw [hF_D, hR_D]
  have hRF_min : R.arcReplace F D ∈ W.minKInForests (k + 1) :=
    (W.arcReplace_mem_minKInForests_of_add rfl hF hR hFR hRF hRF_cnt).2
  have hout : ∀ u, u ∉ D → R.Adj u = F.Adj u := by
    intro u huD
    by_contra hneq
    have hlt_dist : R.hammingDist (R.arcReplace F D) < R.hammingDist F := by
      refine _root_.Digraph.hammingDist_lt_of_eq_on (fun v hv ↦ ?_)
        (_root_.Digraph.adj_arcReplace_eq_of_not_mem huD).symm hneq
      by_cases hvD : v ∈ D
      · rwa [_root_.Digraph.adj_arcReplace_eq_of_mem hvD] at hv
      · rw [_root_.Digraph.adj_arcReplace_eq_of_not_mem hvD] at hv
        exact (hv rfl).elim
    have hle_dist := hmin (R.arcReplace F D) hRF_min
    omega
  have htree : (R.induce D).IsInTree := by
    by_contra hnot
    obtain ⟨_, _, Q, hQ, _, hlt⟩ :=
      exists_comp_arcReplace_lt_of_not_isInTree hR hF hy hdisj hout hnot
    have hle := hmin Q hQ
    omega
  exact ⟨F, hF, descendant_components_of_data hR_in hF_in (by omega) hy hout htree⟩

end RelatedMinForests

section OutRestrictRealization

private lemma two_le_of_isEqConvexAt' [Finite V] [Nonempty V] {W : _root_.WeightedDigraph V}
    {k : ℕ} (hk : (W.minKInForests k).Nonempty) (heq : W.IsEqConvexAt k) : 2 ≤ k := by
  obtain ⟨⟨F, hF⟩, _⟩ := W.nonempty_pred_and_succ_of_isEqConvexAt hk heq
  by_contra hlt
  have hk0 : k - 1 = 0 := by omega
  rw [hk0, W.minKInForests_zero_eq_empty] at hF
  exact hF

private lemma arcReplace_free_component_of_isEqConvexAt [Finite V] {W : _root_.WeightedDigraph V}
    {k : ℕ} (heq : W.IsEqConvexAt k) (hk : (W.minKInForests k).Nonempty) {F H : _root_.Digraph V}
    (hF : F ∈ W.minKInForests (k - 1)) (hH : H ∈ W.minKInForests (k + 1))
    {s : V} (hs : s ∈ H.inForestRoots) (hdisj : Disjoint (H.inSubtreeVerts s) F.inForestRoots) :
    H.arcReplace F (H.inSubtreeVerts s) ∈ W.minKInForests k ∧
      F.arcReplace H (H.inSubtreeVerts s) ∈ W.minKInForests k := by
  have _ : Nonempty V := ⟨s⟩
  have hk2 : 2 ≤ k := two_le_of_isEqConvexAt' hk heq
  have hH_in : H.IsInForest := W.isInForest_of_mem_minKInForests hH
  have hF_in : F.IsInForest := W.isInForest_of_mem_minKInForests hF
  have hF_le : F ≤ W.graph :=
    (_root_.Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hF).1).1
  have hH_le : H ≤ W.graph :=
    (_root_.Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hH).1).1
  let D := H.inSubtreeVerts s
  obtain ⟨hP_in, hQ_in⟩ := hH_in.arcReplace_of_component hF_in hs
  obtain ⟨hHcnt_D, hFcnt_D⟩ :=
    _root_.WeightedDigraph.roots_inter_component_of_disjoint hH_in hs hdisj
  change (H.inForestRoots ∩ D).ncard = 1 at hHcnt_D
  change (F.inForestRoots ∩ D).ncard = 0 at hFcnt_D
  have hHcnt : H.inForestRootCount = k + 1 := W.inForestRootCount_of_mem_minKInForests hH
  have hFcnt : F.inForestRootCount = k - 1 := W.inForestRootCount_of_mem_minKInForests hF
  have hPk : H.arcReplace F D ∈ W.graph.kInForests k :=
    _root_.Digraph.mem_kInForests_iff.mpr ⟨_root_.Digraph.arcReplace_le hH_le hF_le D, hP_in,
      by have h := _root_.Digraph.inForestRootCount_arcReplace_add_inter H F D; omega⟩
  have hQk : F.arcReplace H D ∈ W.graph.kInForests k :=
    _root_.Digraph.mem_kInForests_iff.mpr ⟨_root_.Digraph.arcReplace_le hF_le hH_le D, hQ_in,
      by have h := _root_.Digraph.inForestRootCount_arcReplace_add_inter F H D; omega⟩
  obtain ⟨G₀, hG₀⟩ := hk
  have hG₀' := W.mem_minKInForests_iff.mp hG₀
  have hG₀P : W.totalWeight G₀ ≤ W.totalWeight (H.arcReplace F D) := by
    have hle := W.minForestWeight_le_of_mem hPk
    rwa [← hG₀'.2, EReal.coe_le_coe_iff] at hle
  have hG₀Q : W.totalWeight G₀ ≤ W.totalWeight (F.arcReplace H D) := by
    have hle := W.minForestWeight_le_of_mem hQk
    rwa [← hG₀'.2, EReal.coe_le_coe_iff] at hle
  have hsum := W.totalWeight_arcReplace_add H F D
  have hconv := W.weight_add_eq_two_mul_of_isEqConvexAt heq hF hG₀ hH
  exact ⟨W.mem_minKInForests_of_le hPk hG₀ (by linarith),
    W.mem_minKInForests_of_le hQk hG₀ (by linarith)⟩

private lemma exists_free_root_disjoint_atom' [Finite V] {W : _root_.WeightedDigraph V} {k : ℕ}
    (heq : W.IsEqConvexAt k) (hk : (W.minKInForests k).Nonempty)
    {E : Set V} (hE : E ∈ _root_.Digraph.forestAtoms (W.minKInForests k))
    {F H : _root_.Digraph V} (hF : F ∈ W.minKInForests (k - 1))
    (hH : H ∈ W.minKInForests (k + 1)) :
    ∃ s ∈ H.inForestRoots,
      Disjoint (H.inSubtreeVerts s) F.inForestRoots ∧ Disjoint E (H.inSubtreeVerts s) := by
  obtain ⟨e₀, _⟩ := _root_.Digraph.forestAtoms_nonempty hE
  have _ : Nonempty V := ⟨e₀⟩
  have hk2 : 2 ≤ k := two_le_of_isEqConvexAt' hk heq
  have hH_in := W.isInForest_of_mem_minKInForests hH
  obtain ⟨s₁, hs₁, s₂, hs₂, hne, hdisj₁, hdisj₂⟩ :=
    _root_.WeightedDigraph.exists_two_disjoint_roots_of_add_two hH_in (by omega)
      (W.inForestRootCount_of_mem_minKInForests hF)
      (W.inForestRootCount_of_mem_minKInForests hH)
  have hE_succ : E ∈ _root_.Digraph.forestAtoms (W.minKInForests (k + 1)) :=
    W.forestAtoms_eq_succ_of_isEqConvexAt hk heq ▸ hE
  obtain ⟨r, hrH, hEr⟩ := _root_.Digraph.forestAtom_subset_inSubtreeVerts hH hH_in hE_succ
  by_cases hrs₁ : r = s₁
  · exact ⟨s₂, hs₂, hdisj₂,
      Disjoint.mono_left hEr (hH_in.pairwiseDisjoint_inSubtreeVerts hrH hs₂ (hrs₁ ▸ hne))⟩
  · exact ⟨s₁, hs₁, hdisj₁,
      Disjoint.mono_left hEr (hH_in.pairwiseDisjoint_inSubtreeVerts hrH hs₁ hrs₁)⟩

/-- **Outgoing-restriction realization from `(k - 1)`-forests under equality convexity**:
every `F ∈ W.minKInForests (k - 1)` agrees on outgoing arcs from any atom
`E ∈ Digraph.forestAtoms (W.minKInForests k)` with some `G ∈ W.minKInForests k`. -/
public theorem outRestrict_mem_of_pred_of_isEqConvexAt [Finite V] {W : _root_.WeightedDigraph V}
    {k : ℕ} (heq : W.IsEqConvexAt k) (hk : (W.minKInForests k).Nonempty)
    {E : Set V} (hE : E ∈ _root_.Digraph.forestAtoms (W.minKInForests k))
    {F : _root_.Digraph V} (hF : F ∈ W.minKInForests (k - 1)) :
    ∃ G ∈ W.minKInForests k, ∀ u ∈ E, G.Adj u = F.Adj u := by
  obtain ⟨_, ⟨H, hH⟩⟩ := W.nonempty_pred_and_succ_of_isEqConvexAt hk heq
  obtain ⟨s, hs, hdisj, hdisjE⟩ := exists_free_root_disjoint_atom' heq hk hE hF hH
  exact ⟨_, (arcReplace_free_component_of_isEqConvexAt heq hk hF hH hs hdisj).2,
    fun u huE ↦ _root_.Digraph.adj_arcReplace_eq_of_not_mem (Set.disjoint_left.mp hdisjE huE)⟩

/-- **Outgoing-restriction realization from `(k + 1)`-forests under equality convexity**:
every `H ∈ W.minKInForests (k + 1)` agrees on outgoing arcs from any atom
`E ∈ Digraph.forestAtoms (W.minKInForests k)` with some `G ∈ W.minKInForests k`. -/
public theorem outRestrict_mem_of_succ_of_isEqConvexAt [Finite V] {W : _root_.WeightedDigraph V}
    {k : ℕ} (heq : W.IsEqConvexAt k) (hk : (W.minKInForests k).Nonempty)
    {E : Set V} (hE : E ∈ _root_.Digraph.forestAtoms (W.minKInForests k))
    {H : _root_.Digraph V} (hH : H ∈ W.minKInForests (k + 1)) :
    ∃ G ∈ W.minKInForests k, ∀ u ∈ E, G.Adj u = H.Adj u := by
  obtain ⟨⟨F, hF⟩, _⟩ := W.nonempty_pred_and_succ_of_isEqConvexAt hk heq
  obtain ⟨s, hs, hdisj, hdisjE⟩ := exists_free_root_disjoint_atom' heq hk hE hF hH
  exact ⟨_, (arcReplace_free_component_of_isEqConvexAt heq hk hF hH hs hdisj).1,
    fun u huE ↦ _root_.Digraph.adj_arcReplace_eq_of_not_mem (Set.disjoint_left.mp hdisjE huE)⟩

/-- **Outgoing-restriction realization on unlabeled atoms under strict convexity**:
for every `F ∈ W.minKInForests (k - 1)` and every unlabeled atom
`U ∈ Digraph.unlabeledForestAtoms (W.minKInForests k)`, there exists `P ∈ W.minKInForests k`
agreeing with `F` on outgoing arcs from `U`. -/
public theorem outRestrict_mem_of_pred_unlabeledAtom [Finite V] {W : _root_.WeightedDigraph V}
    {k : ℕ} (hstrict : W.IsStrictConvexAt k) {F : _root_.Digraph V}
    (hF : F ∈ W.minKInForests (k - 1))
    {U : Set V} (hU : U ∈ _root_.Digraph.unlabeledForestAtoms (W.minKInForests k)) :
    ∃ P ∈ W.minKInForests k, ∀ u ∈ U, P.Adj u = F.Adj u := by
  have hU_mem := _root_.Digraph.mem_unlabeledForestAtoms_iff.mp hU
  obtain ⟨v₀, _⟩ := _root_.Digraph.forestAtoms_nonempty hU_mem.1
  have _ : Nonempty V := ⟨v₀⟩
  obtain ⟨P, hP, M, hM, hout, -⟩ :=
    W.exists_succ_mem_minKInForests_and_induce_isInTree hstrict hF
  have hM_mem := _root_.Digraph.mem_labeledForestAtoms_iff.mp hM
  have hdisj := (_root_.Digraph.forestAtoms_disjoint_or_eq hU_mem.1 hM_mem.1).resolve_right
    fun h ↦ hU_mem.2 (h ▸ hM_mem.2)
  exact ⟨P, hP, fun u hu ↦ hout u (Set.disjoint_left.mp hdisj hu)⟩

end OutRestrictRealization

section AtomInducedTrees

/-- Unconditional boundary case `k = 1`: for `F ∈ W.minKInForests 1` and
`Y ∈ Digraph.forestAtoms (W.minKInForests 1)`, `(F.induce Y).IsInTree` holds unconditionally. -/
public theorem induce_isInTree_of_card_eq_one [Finite V] {W : _root_.WeightedDigraph V}
    {F : _root_.Digraph V} (hF : F ∈ W.minKInForests 1) {Y : Set V}
    (hY : Y ∈ _root_.Digraph.forestAtoms (W.minKInForests 1)) :
    (F.induce Y).IsInTree := by
  obtain ⟨v₀, _⟩ := _root_.Digraph.forestAtoms_nonempty hY
  have _ : Nonempty V := ⟨v₀⟩
  rw [W.forestAtoms_one hY]
  exact (W.isInForest_of_mem_minKInForests hF).induce_univ_isInTree
    (W.inForestRootCount_of_mem_minKInForests hF)

/-- Unconditional boundary case `k = Nat.card V`: every atom at level `Nat.card V` is a
singleton, so `(F.induce Y).IsInTree` holds unconditionally for any entering forest `F`. -/
public theorem induce_isInTree_of_inForestRootCount_eq_card [Finite V]
    {W : _root_.WeightedDigraph V} (hN : (W.graph.kInForests (Nat.card V)).Nonempty)
    {F : _root_.Digraph V} (hF : F.IsInForest)
    {Y : Set V} (hY : Y ∈ _root_.Digraph.forestAtoms (W.minKInForests (Nat.card V))) :
    (F.induce Y).IsInTree := by
  obtain ⟨v₀, _⟩ := _root_.Digraph.forestAtoms_nonempty hY
  have heq : Y = {v₀} := by
    have hatom := W.forestAtom_singleton_of_card hN v₀
    exact (_root_.Digraph.forestAtoms_disjoint_or_eq hY hatom).resolve_left fun hdisj ↦
      Set.disjoint_left.mp hdisj ‹v₀ ∈ Y› (Set.mem_singleton v₀)
  rw [heq]
  exact hF.induce_singleton_isInTree v₀

/-- Unconditional labeled-atom case for `F ∈ W.minKInForests (k - 1)` under strict convexity:
`(F.induce M).IsInTree` holds unconditionally for every labeled atom
`M ∈ Digraph.labeledForestAtoms (W.minKInForests k)`. -/
public theorem induce_isInTree_of_pred_labeledAtom [Finite V] {W : _root_.WeightedDigraph V}
    {k : ℕ} (hstrict : W.IsStrictConvexAt k) {F : _root_.Digraph V}
    (hF : F ∈ W.minKInForests (k - 1))
    {M : Set V} (hM : M ∈ _root_.Digraph.labeledForestAtoms (W.minKInForests k)) :
    (F.induce M).IsInTree := by
  obtain ⟨v₀, _⟩ :=
    _root_.Digraph.forestAtoms_nonempty (_root_.Digraph.mem_labeledForestAtoms_iff.mp hM).1
  have _ : Nonempty V := ⟨v₀⟩
  obtain ⟨P, hP, Z, hZ, hout, hF_tree⟩ :=
    W.exists_succ_mem_minKInForests_and_induce_isInTree hstrict hF
  by_cases hMZ : M = Z
  · rwa [hMZ]
  · have hdisj := (_root_.Digraph.forestAtoms_disjoint_or_eq
      (_root_.Digraph.mem_labeledForestAtoms_iff.mp hM).1
      (_root_.Digraph.mem_labeledForestAtoms_iff.mp hZ).1).resolve_right hMZ
    have hind : F.induce M = P.induce M :=
      _root_.Digraph.induce_eq_of_forall_mem fun u hu ↦
        (hout u (Set.disjoint_left.mp hdisj hu)).symm
    rw [hind]
    exact W.induce_isInTree_of_mem_labeledForestAtoms hstrict hP hM

end AtomInducedTrees

end WeightedDigraph

end PaperLib
