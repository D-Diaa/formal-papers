module

public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Combinatorics.SimpleGraph.TreeCycleIntersection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Universal Vertices, Subtree Reparenting, and Star Spanning-Tree Optimality

This module develops universal vertices, centered star spanning trees, the Dubinsky–Massri–Taubin
degree-binomial formula for star spanning trees, the general subtree-reparenting inequality via an
explicit eight-case chord and tree-edge comparison, and the Chen–Chao star optimality theorem:

* **Universal vertices and star spanning trees**: builds on Mathlib's `SimpleGraph.IsUniversal`
  and `SimpleGraph.starGraph`, characterizes `SimpleGraph.IsStar` via `SimpleGraph.starGraph`,
  proves `PaperLib.SimpleGraph.IsTree.eq_starGraph_of_isUniversal`, and establishes the
  Dubinsky–Massri–Taubin star cycle-intersection formula
  `treeCycleIntersections G (starGraph r) = ∑ w ∈ Finset.univ.erase r, (G.degree w - 1).choose 2`.
* **Subtree reparenting and Chen–Chao star optimality**: defines
  `PaperLib.SimpleGraph.reparentTree`, establishes its degree formulas, spanning-subgraph
  preservation, and tree preservation, proves the subtree-reparenting inequality
  `treeCycleIntersections G (reparentTree T r u) ≤ treeCycleIntersections G T`, and deduces by
  strong induction on the non-root non-neighbor count that every star spanning tree minimizes
  `PaperLib.SimpleGraph.treeCycleIntersections` among all spanning trees of `G` and yields the
  closed formula for `PaperLib.SimpleGraph.mstciNumber`.

## Main definitions

* `PaperLib.SimpleGraph.reparentTree`

## Main results

* `PaperLib.SimpleGraph.starGraph_isStar`, `PaperLib.SimpleGraph.IsStar.exists_eq_starGraph`,
  `PaperLib.SimpleGraph.isStar_iff_exists_eq_starGraph`,
  `PaperLib.SimpleGraph.IsTree.eq_starGraph_of_isUniversal`
* `PaperLib.SimpleGraph.treeCycleIntersections_starGraph`,
  `PaperLib.SimpleGraph.treeCycleIntersections_starGraph_eq_finsum_ncard`,
  `PaperLib.SimpleGraph.treeCycleIntersections_starGraph_eq_sum_ncard`,
  `PaperLib.SimpleGraph.treeCycleIntersections_of_isStar`
* `PaperLib.SimpleGraph.reparentTree_def`, `PaperLib.SimpleGraph.reparentTree_adj`,
  `PaperLib.SimpleGraph.reparentTree_le`, `PaperLib.SimpleGraph.degree_reparentTree_center`,
  `PaperLib.SimpleGraph.degree_reparentTree_target`,
  `PaperLib.SimpleGraph.degree_reparentTree_of_ne`, `PaperLib.SimpleGraph.reparentTree_isTree`,
  `PaperLib.SimpleGraph.treeCycleIntersections_reparentTree_le`
* `PaperLib.SimpleGraph.treeCycleIntersections_starGraph_le`,
  `PaperLib.SimpleGraph.treeCycleIntersections_le_of_isStar`,
  `PaperLib.SimpleGraph.isMSTCISolution_of_isStar`,
  `PaperLib.SimpleGraph.IsUniversal.isMSTCISolution_starGraph`,
  `PaperLib.SimpleGraph.IsUniversal.mstciNumber_eq_sum_choose`

## References

* M.-J. Chen and K.-M. Chao, *Proof of a Conjecture About Minimum Spanning Tree Cycle
  Intersection*, Discrete Applied Mathematics (2022), DOI `10.1016/j.dam.2022.06.030`.
* M. Dubinsky, C. Massri, and G. Taubin, *Minimum Spanning Tree Cycle Intersection problem*,
  Discrete Applied Mathematics (2021), DOI `10.1016/j.dam.2021.01.031`.
* N. Deo, G. Prabhu, and M. S. Krishnamoorthy, *Algorithms for Generating Fundamental Cycles in a
  Graph*, ACM Transactions on Mathematical Software (1982), DOI `10.1145/355984.355988`.
* R. Diestel, *Graph Theory*, Springer (2017), DOI `10.1007/978-3-662-53622-3`.
* J.-P. Serre, *Trees*, Springer (1980), DOI `10.1007/978-3-642-61856-7`.

## Tags

graph theory, spanning tree, star graph, universal vertex, subtree reparenting,
cycle intersection, MSTCI
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Universal Vertices, Centered Star Trees, and the Star Intersection Formula -/

section UniversalAndStar

variable {V : Type*}

/-- Every centered star graph `starGraph r` satisfies `SimpleGraph.IsStar`. -/
theorem starGraph_isStar (r : V) : (starGraph r).IsStar :=
  ⟨isTree_starGraph r, r, fun _ hv ↦ starGraph_center_adj hv.symm⟩

/-- Every star graph on `V` is equal to `starGraph r` for some center `r : V`. -/
theorem IsStar.exists_eq_starGraph {Ts : SimpleGraph V} (hTs : Ts.IsStar) :
    ∃ r : V, Ts = starGraph r := by
  obtain ⟨r, hr⟩ := isStar_iff_exists_center_adj_iff.mp hTs
  exact ⟨r, SimpleGraph.ext (by ext u v; exact (hr u v).trans starGraph_adj.symm)⟩

/-- Characterization of `SimpleGraph.IsStar` as equality with `starGraph r` for some `r : V`. -/
theorem isStar_iff_exists_eq_starGraph {Ts : SimpleGraph V} :
    Ts.IsStar ↔ ∃ r : V, Ts = starGraph r :=
  ⟨IsStar.exists_eq_starGraph, fun ⟨r, hr⟩ ↦ hr ▸ starGraph_isStar r⟩

/-- If `Ts` is a tree and `Ts.IsUniversal r`, then `Ts = starGraph r`. -/
theorem IsTree.eq_starGraph_of_isUniversal {Ts : SimpleGraph V} (hT : Ts.IsTree) {r : V}
    (hr : Ts.IsUniversal r) : Ts = starGraph r :=
  eq_starGraph_of_isUniversal_of_cliqueFree_three hr hT.isAcyclic.cliqueFree_three

private lemma uniquePath_starGraph_edges {r x y : V} (hx : x ≠ r) (hy : y ≠ r) (hxy : x ≠ y) :
    ((isTree_starGraph r).uniquePath x y).edges = [s(x, r), s(r, y)] := by
  let p : (starGraph r).Walk x y :=
    Walk.cons (starGraph_center_adj' hx.symm) (Walk.cons (starGraph_center_adj hy.symm) Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hx, hy.symm, hxy]
  rw [← (isTree_starGraph r).uniquePath_eq_of_isPath hp]
  rfl

private lemma cyclesIntersect_starGraph_iff_of_coTree {G : SimpleGraph V} {r : V}
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ (G.coTree (starGraph r)).edgeSet)
    (he₂ : e₂ ∈ (G.coTree (starGraph r)).edgeSet) :
    CyclesIntersect (starGraph r) e₁ e₂ ↔ e₁ ≠ e₂ ∧ ∃ u : V, u ≠ r ∧ u ∈ e₁ ∧ u ∈ e₂ := by
  induction e₁ using Sym2.inductionOn with | _ x₁ y₁ =>
  induction e₂ using Sym2.inductionOn with | _ x₂ y₂ =>
  obtain ⟨hG₁, hnS₁⟩ := (coTree_adj G (starGraph r) x₁ y₁).mp
    ((G.coTree (starGraph r)).mem_edgeSet.mp he₁)
  obtain ⟨hG₂, hnS₂⟩ := (coTree_adj G (starGraph r) x₂ y₂).mp
    ((G.coTree (starGraph r)).mem_edgeSet.mp he₂)
  have hx₁ : x₁ ≠ r := fun h ↦ hnS₁ (starGraph_adj.mpr ⟨hG₁.ne, Or.inl h⟩)
  have hy₁ : y₁ ≠ r := fun h ↦ hnS₁ (starGraph_adj.mpr ⟨hG₁.ne, Or.inr h⟩)
  have hx₂ : x₂ ≠ r := fun h ↦ hnS₂ (starGraph_adj.mpr ⟨hG₂.ne, Or.inl h⟩)
  have hy₂ : y₂ ≠ r := fun h ↦ hnS₂ (starGraph_adj.mpr ⟨hG₂.ne, Or.inr h⟩)
  rw [IsTree.cyclesIntersect_mk_iff (isTree_starGraph r),
    uniquePath_starGraph_edges hx₁ hy₁ hG₁.ne,
    uniquePath_starGraph_edges hx₂ hy₂ hG₂.ne]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨et, het₁, het₂⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het₁ het₂
    rcases het₁ with rfl | rfl <;> rcases het₂ with h2 | h2
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨x₁, hx₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      · exact absurd rfl hx₁
    · rw [Sym2.eq_swap (a := r)] at h2
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨x₁, hx₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
      · exact absurd rfl hx₁
    · rw [Sym2.eq_swap (a := r)] at h2
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨y₁, hy₁, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · exact absurd rfl hy₁
    · rcases Sym2.eq_iff.mp h2 with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact ⟨y₁, hy₁, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
      · exact absurd rfl hy₂
  · rintro ⟨u, -, hu₁, hu₂⟩
    refine ⟨s(u, r), ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hu₁ with rfl | rfl
      · simp
      · simp [Sym2.eq_swap]
    · rcases Sym2.mem_iff.mp hu₂ with rfl | rfl
      · simp
      · simp [Sym2.eq_swap]

/-- **Dubinsky–Massri–Taubin Star Intersection Formula**: for any finite simple graph `G` and any
universal vertex `r` of `G` (`starGraph r ≤ G`), the cycle-intersection count of the centered star
spanning tree `starGraph r` equals `∑ w ∈ Finset.univ.erase r, (G.degree w - 1).choose 2`. -/
theorem treeCycleIntersections_starGraph [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : V} (hr : G.IsUniversal r) :
    treeCycleIntersections G (starGraph r) =
      ∑ w ∈ Finset.univ.erase r, (G.degree w - 1).choose 2 := by
  let S := starGraph r
  have : Fintype (G.coTree S).edgeSet := Fintype.ofFinite _
  let C : V → Finset (Sym2 V) := fun w ↦
    ((G.neighborFinset w).erase r).image (fun z ↦ s(w, z))
  have hCw_card : ∀ w ∈ Finset.univ.erase r,
      (C w).offDiag.card = 2 * (G.degree w - 1).choose 2 := by
    intro w hw
    have hwr : w ≠ r := (Finset.mem_erase.mp hw).1
    have hrw : r ∈ G.neighborFinset w := (G.mem_neighborFinset w r).mpr (hr hwr.symm).symm
    have hinj : Set.InjOn (fun z : V ↦ s(w, z)) ((G.neighborFinset w).erase r) := by
      intro z₁ _ z₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hcardC : (C w).card = G.degree w - 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hrw,
        card_neighborFinset_eq_degree]
    rw [Finset.offDiag_card, hcardC, Nat.choose_two_right]
    set k := G.degree w - 1
    rcases Nat.even_mul_pred_self k with ⟨m, hm⟩
    have hsub : k * k - k = k * (k - 1) := by cases k <;> simp [Nat.mul_succ]
    rw [hsub, hm]
    omega
  have hCw_mem : ∀ w ∈ Finset.univ.erase r, ∀ e,
      e ∈ C w ↔ e ∈ (G.coTree S).edgeFinset ∧ w ∈ e := by
    intro w hw e
    have hwr : w ≠ r := (Finset.mem_erase.mp hw).1
    constructor
    · intro he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hzr, hzw⟩ := Finset.mem_erase.mp hz
      rw [mem_neighborFinset] at hzw
      refine ⟨mem_edgeFinset.mpr ((G.coTree S).mem_edgeSet.mpr
        ((coTree_adj G S w z).mpr ⟨hzw, ?_⟩)), Sym2.mem_mk_left w z⟩
      rw [starGraph_adj]
      rintro ⟨-, rfl | rfl⟩
      exacts [hwr rfl, hzr rfl]
    · rintro ⟨heCo, hwe⟩
      induction e using Sym2.inductionOn with | _ a b =>
      obtain ⟨hGab, hnSab⟩ := (coTree_adj G S a b).mp ((G.coTree S).mem_edgeSet.mp
        (mem_edgeFinset.mp heCo))
      have har : a ≠ r := fun h ↦ hnSab (starGraph_adj.mpr ⟨hGab.ne, Or.inl h⟩)
      have hbr : b ≠ r := fun h ↦ hnSab (starGraph_adj.mpr ⟨hGab.ne, Or.inr h⟩)
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact Finset.mem_image.mpr
          ⟨b, Finset.mem_erase.mpr ⟨hbr, (G.mem_neighborFinset w b).mpr hGab⟩, rfl⟩
      · exact Finset.mem_image.mpr
          ⟨a, Finset.mem_erase.mpr ⟨har, (G.mem_neighborFinset w a).mpr hGab.symm⟩, Sym2.eq_swap⟩
  have hdisj : (Finset.univ.erase r : Set V).PairwiseDisjoint (fun w ↦ (C w).offDiag) := by
    intro w₁ hw₁ w₂ hw₂ hne
    refine Finset.disjoint_left.mpr fun ⟨e₁, e₂⟩ hp₁ hp₂ ↦ hne ?_
    obtain ⟨he₁w₁, he₂w₁, hne_e⟩ := Finset.mem_offDiag.mp hp₁
    obtain ⟨he₁w₂, he₂w₂, -⟩ := Finset.mem_offDiag.mp hp₂
    have h₁₁ := ((hCw_mem w₁ hw₁ e₁).mp he₁w₁).2
    have h₂₁ := ((hCw_mem w₁ hw₁ e₂).mp he₂w₁).2
    have h₁₂ := ((hCw_mem w₂ hw₂ e₁).mp he₁w₂).2
    have h₂₂ := ((hCw_mem w₂ hw₂ e₂).mp he₂w₂).2
    by_contra hw_ne
    have he₁_eq : e₁ = s(w₁, w₂) := by
      induction e₁ using Sym2.inductionOn with | _ a b =>
      rcases Sym2.mem_iff.mp h₁₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp h₁₂ with rfl | rfl
      exacts [absurd rfl hw_ne, rfl, Sym2.eq_swap, absurd rfl hw_ne]
    have he₂_eq : e₂ = s(w₁, w₂) := by
      induction e₂ using Sym2.inductionOn with | _ a b =>
      rcases Sym2.mem_iff.mp h₂₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp h₂₂ with rfl | rfl
      exacts [absurd rfl hw_ne, rfl, Sym2.eq_swap, absurd rfl hw_ne]
    exact hne_e (he₁_eq.trans he₂_eq.symm)
  have hbiU : (Finset.univ.erase r).biUnion (fun w ↦ (C w).offDiag) =
      @Finset.filter (Sym2 V × Sym2 V) (fun p ↦ CyclesIntersect S p.1 p.2) (Classical.decPred _)
        (G.coTree S).edgeFinset.offDiag := by
    ext ⟨e₁, e₂⟩
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_offDiag, @Finset.mem_filter _ _ (Classical.decPred _)]
    constructor
    · rintro ⟨w, hwr, he₁C, he₂C, hne_e⟩
      have hw : w ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hwr, Finset.mem_univ w⟩
      obtain ⟨he₁Co, hw₁⟩ := (hCw_mem w hw e₁).mp he₁C
      obtain ⟨he₂Co, hw₂⟩ := (hCw_mem w hw e₂).mp he₂C
      exact ⟨⟨he₁Co, he₂Co, hne_e⟩, (cyclesIntersect_starGraph_iff_of_coTree
        (mem_edgeFinset.mp he₁Co) (mem_edgeFinset.mp he₂Co)).mpr ⟨hne_e, w, hwr, hw₁, hw₂⟩⟩
    · rintro ⟨⟨he₁Co, he₂Co, hne_e⟩, hcyc⟩
      obtain ⟨-, w, hwr, hw₁, hw₂⟩ := (cyclesIntersect_starGraph_iff_of_coTree
        (mem_edgeFinset.mp he₁Co) (mem_edgeFinset.mp he₂Co)).mp hcyc
      have hw : w ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hwr, Finset.mem_univ w⟩
      exact ⟨w, hwr, (hCw_mem w hw e₁).mpr ⟨he₁Co, hw₁⟩,
        (hCw_mem w hw e₂).mpr ⟨he₂Co, hw₂⟩, hne_e⟩
  have h2 := two_mul_treeCycleIntersections_eq_card_offDiag (G := G) (T := S)
  rw [← hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl hCw_card, ← Finset.mul_sum] at h2
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2

/-- Decidable-free version of the star intersection formula via `(G.neighborSet w).ncard`. -/
theorem treeCycleIntersections_starGraph_eq_finsum_ncard [Finite V] {G : SimpleGraph V}
    {r : V} (hr : G.IsUniversal r) :
    treeCycleIntersections G (starGraph r) =
      ∑ᶠ w ∈ ({r}ᶜ : Set V), ((G.neighborSet w).ncard - 1).choose 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [treeCycleIntersections_starGraph hr, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have hset : (Set.toFinite ({r}ᶜ : Set V)).toFinset = Finset.univ.erase r := by ext w; simp
  rw [hset]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hncard : (G.neighborSet w).ncard = G.degree w :=
    (congrArg Set.ncard (G.coe_neighborFinset w).symm).trans
      ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree w))
  rw [hncard]

/-- `DecidableRel`-free version of the star intersection formula over `Finset.univ.erase r`. -/
theorem treeCycleIntersections_starGraph_eq_sum_ncard [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} (hr : G.IsUniversal r) :
    treeCycleIntersections G (starGraph r) =
      ∑ w ∈ Finset.univ.erase r, ((G.neighborSet w).ncard - 1).choose 2 := by
  classical
  rw [treeCycleIntersections_starGraph hr]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hncard : (G.neighborSet w).ncard = G.degree w :=
    (congrArg Set.ncard (G.coe_neighborFinset w).symm).trans
      ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree w))
  rw [hncard]

/-- Star intersection formula for any star spanning tree `Ts ≤ G` centered at `r`. -/
theorem treeCycleIntersections_of_isStar [Fintype V] [DecidableEq V] {G Ts : SimpleGraph V}
    [DecidableRel G.Adj] (hTsG : Ts ≤ G) (hTs : Ts.IsStar) {r : V}
    (hr : Ts.IsUniversal r) :
    treeCycleIntersections G Ts =
      ∑ w ∈ Finset.univ.erase r, (G.degree w - 1).choose 2 := by
  have heq : Ts = starGraph r := IsTree.eq_starGraph_of_isUniversal hTs.isTree hr
  have hrG : G.IsUniversal r := fun _ hv ↦ hTsG (hr hv)
  rw [heq, treeCycleIntersections_starGraph hrG]

end UniversalAndStar

/-! ### 2. Subtree Reparenting and Chen–Chao Star Optimality -/

section SubtreeReparenting

variable {V : Type*}

/-- The *reparented graph* `reparentTree T r u` obtained from `T` by detaching all `T`-neighbors of
`u` other than `r` and reattaching them directly to `r`. -/
def reparentTree (T : SimpleGraph V) (r u : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((a = r ∧ T.Adj u b ∧ b ≠ r) ∨
     (b = r ∧ T.Adj u a ∧ a ≠ r) ∨
     (a ≠ u ∧ b ≠ u ∧ T.Adj a b) ∨
     ((a = u ∧ b = r) ∨ (a = r ∧ b = u)))
  symm := ⟨fun a b ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h1 | h2 | ⟨ha, hb, hab⟩ | (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl ⟨hb, ha, hab.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, ha⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha⟩)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.reparentTree`. -/
theorem reparentTree_def (T : SimpleGraph V) (r u : V) :
    reparentTree T r u =
      { Adj := fun a b ↦ a ≠ b ∧
          ((a = r ∧ T.Adj u b ∧ b ≠ r) ∨
           (b = r ∧ T.Adj u a ∧ a ≠ r) ∨
           (a ≠ u ∧ b ≠ u ∧ T.Adj a b) ∨
           ((a = u ∧ b = r) ∨ (a = r ∧ b = u)))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
          rcases h with h1 | h2 | ⟨ha, hb, hab⟩ | (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr (Or.inl ⟨hb, ha, hab.symm⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, ha⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha⟩)))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.reparentTree`. -/
@[grind =]
theorem reparentTree_adj (T : SimpleGraph V) (r u a b : V) :
    (reparentTree T r u).Adj a b ↔ a ≠ b ∧
      ((a = r ∧ T.Adj u b ∧ b ≠ r) ∨
       (b = r ∧ T.Adj u a ∧ a ≠ r) ∨
       (a ≠ u ∧ b ≠ u ∧ T.Adj a b) ∨
       ((a = u ∧ b = r) ∨ (a = r ∧ b = u))) := by rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.reparentTree`. -/
instance instDecidableRelReparentTreeAdj {T : SimpleGraph V} {r u : V} [DecidableEq V]
    [DecidableRel T.Adj] : DecidableRel (reparentTree T r u).Adj :=
  fun a b ↦ decidable_of_iff _ (reparentTree_adj T r u a b).symm

private lemma not_adj_root_of_adj_target {T : SimpleGraph V} (hT : T.IsTree) {r u y : V}
    (hru : T.Adj r u) (huy : T.Adj u y) (hyr : y ≠ r) : ¬T.Adj r y := by
  let p : T.Walk r y := Walk.cons hru (Walk.cons huy Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hru.ne, hyr.symm, huy.ne]
  exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp (i := 0) (j := 2) (by omega) (by simp [p])

private lemma mem_edgeSide_of_adj_target [Fintype V] {T : SimpleGraph V} {r u y : V}
    (huy : T.Adj u y) (hyr : y ≠ r) : y ∈ T.edgeSide u r ∧ y ≠ u := by
  have hne : s(u, y) ≠ s(u, r) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hyr rfl, huy.ne rfl]
  exact ⟨(huy.mem_edgeSide_iff hne).mp (T.self_mem_edgeSide u r), huy.ne.symm⟩

/-- If `T ≤ G` is a spanning tree, `T.Adj r u`, and `r` is adjacent in `G` to every vertex in
`T.edgeSide u r` other than `u`, then `reparentTree T r u ≤ G`. -/
theorem reparentTree_le [Fintype V] {G T : SimpleGraph V} {r u : V} (hTG : T ≤ G)
    (hru : T.Adj r u) (hadj : ∀ w ∈ T.edgeSide u r, w ≠ u → G.Adj r w) :
    reparentTree T r u ≤ G := by
  intro a b hab
  obtain ⟨-, h⟩ := (reparentTree_adj T r u a b).mp hab
  rcases h with ⟨rfl, hub, hbr⟩ | ⟨rfl, hua, har⟩ | ⟨-, -, hTab⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · obtain ⟨hbS, hbu⟩ := mem_edgeSide_of_adj_target hub hbr
    exact hadj b hbS hbu
  · obtain ⟨haS, hau⟩ := mem_edgeSide_of_adj_target hua har
    exact (hadj a haS hau).symm
  · exact hTG hTab
  · exact hTG hru.symm
  · exact hTG hru

private lemma neighborFinset_reparentTree_center [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {r u : V} [DecidableRel T.Adj] [DecidableRel (reparentTree T r u).Adj] (hru : T.Adj r u) :
    (reparentTree T r u).neighborFinset r =
      T.neighborFinset r ∪ (T.neighborFinset u).erase r := by
  ext x
  simp only [mem_neighborFinset, reparentTree_adj, Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro ⟨hrx, ⟨-, hux, hxr⟩ | ⟨rfl, -⟩ | ⟨-, -, hTrx⟩ | (⟨rfl, -⟩ | ⟨-, rfl⟩)⟩
    · exact Or.inr ⟨hxr, hux⟩
    · exact absurd rfl hrx
    · exact Or.inl hTrx
    · exact absurd rfl hru.ne
    · exact Or.inl hru
  · rintro (hTrx | ⟨hxr, hux⟩)
    · by_cases hxu : x = u
      · subst hxu; exact ⟨hru.ne, Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))⟩
      · exact ⟨hTrx.ne, Or.inr (Or.inr (Or.inl ⟨hru.ne, hxu, hTrx⟩))⟩
    · exact ⟨hxr.symm, Or.inl ⟨trivial, hux, hxr⟩⟩

private lemma disjoint_neighborFinset_center_erase {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {r u : V} (hru : T.Adj r u) :
    Disjoint (T.neighborFinset r) ((T.neighborFinset u).erase r) := by
  refine Finset.disjoint_left.mpr fun x hrx hux ↦ ?_
  obtain ⟨hxr, hTux⟩ := Finset.mem_erase.mp hux
  exact not_adj_root_of_adj_target hT hru ((T.mem_neighborFinset u x).mp hTux) hxr
    ((T.mem_neighborFinset r x).mp hrx)

/-- Center degree formula for `PaperLib.SimpleGraph.reparentTree`: reparenting `u` onto an adjacent
root `r` in a tree `T` increases `r`'s degree by `T.degree u - 1`. -/
theorem degree_reparentTree_center [Fintype V] {T : SimpleGraph V} {r u : V}
    [DecidableRel T.Adj] [DecidableRel (reparentTree T r u).Adj] (hT : T.IsTree)
    (hru : T.Adj r u) :
    (reparentTree T r u).degree r = T.degree r + (T.degree u - 1) := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_reparentTree_center hru,
    Finset.card_union_of_disjoint (disjoint_neighborFinset_center_erase hT hru),
    Finset.card_erase_of_mem ((T.mem_neighborFinset u r).mpr hru.symm),
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

/-- Target degree formula for `PaperLib.SimpleGraph.reparentTree`: after reparenting `u` onto an
adjacent root `r`, vertex `u` becomes a leaf of degree `1` (adjacent only to `r`). -/
theorem degree_reparentTree_target [Fintype V] {T : SimpleGraph V} {r u : V}
    [DecidableRel (reparentTree T r u).Adj] (hru : T.Adj r u) :
    (reparentTree T r u).degree u = 1 := by
  classical
  have huniq : ∀ x, (reparentTree T r u).Adj u x ↔ x = r := by
    intro x
    rw [reparentTree_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨huu, -⟩ | (⟨-, rfl⟩ | ⟨rfl, -⟩)⟩
      exacts [absurd rfl hru.ne, rfl, absurd rfl huu, rfl, absurd rfl hru.ne]
    · rintro rfl
      exact ⟨hru.ne.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  exact degree_eq_one_iff_existsUnique_adj.mpr ⟨r, (huniq r).mpr rfl, fun x hx ↦ (huniq x).mp hx⟩

/-- Every vertex `x` other than `r` and `u` retains the same degree in `reparentTree T r u` as in
`T`. -/
theorem degree_reparentTree_of_ne [Fintype V] {T : SimpleGraph V} {r u x : V}
    [DecidableRel T.Adj] [DecidableRel (reparentTree T r u).Adj] (hT : T.IsTree)
    (hru : T.Adj r u) (hxr : x ≠ r) (hxu : x ≠ u) :
    (reparentTree T r u).degree x = T.degree x := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hux : T.Adj u x
  · have hnrx : ¬T.Adj r x := not_adj_root_of_adj_target hT hru hux hxr
    have hnb : (reparentTree T r u).neighborFinset x = insert r ((T.neighborFinset x).erase u) := by
      ext z
      simp only [mem_neighborFinset, reparentTree_adj, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨-, ⟨h1, -⟩ | ⟨rfl, -⟩ | ⟨-, hzu, hTxz⟩ | (⟨h1, -⟩ | ⟨h1, -⟩)⟩
        exacts [absurd h1 hxr, Or.inl rfl, Or.inr ⟨hzu, hTxz⟩, absurd h1 hxu, absurd h1 hxr]
      · rintro (rfl | ⟨hzu, hTxz⟩)
        · exact ⟨hxr, Or.inr (Or.inl ⟨rfl, hux, hxr⟩)⟩
        · exact ⟨hTxz.ne, Or.inr (Or.inr (Or.inl ⟨hxu, hzu, hTxz⟩))⟩
    have hr_not : r ∉ (T.neighborFinset x).erase u := fun hr_mem ↦
      hnrx ((T.mem_neighborFinset x r).mp (Finset.mem_of_mem_erase hr_mem)).symm
    have hu_mem : u ∈ T.neighborFinset x := (T.mem_neighborFinset x u).mpr hux.symm
    have hcard := congrArg Finset.card hnb
    rw [Finset.card_insert_of_notMem hr_not, Finset.card_erase_of_mem hu_mem] at hcard
    have hpos : 1 ≤ (T.neighborFinset x).card := Finset.card_pos.mpr ⟨u, hu_mem⟩
    omega
  · refine Finset.card_bij (fun z _ ↦ z) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun z hz ↦ ⟨z, ?_, rfl⟩)
    · have hadj := ((reparentTree T r u).mem_neighborFinset x z).mp hz
      rw [reparentTree_adj] at hadj
      rcases hadj with ⟨-, ⟨h1, -⟩ | ⟨rfl, hux', -⟩ | ⟨-, -, hTxz⟩ | (⟨h1, -⟩ | ⟨h1, -⟩)⟩
      exacts [absurd h1 hxr, absurd hux' hux, (T.mem_neighborFinset x z).mpr hTxz,
        absurd h1 hxu, absurd h1 hxr]
    · have hTxz := (T.mem_neighborFinset x z).mp hz
      have hzu : z ≠ u := fun h ↦ hux (h ▸ hTxz).symm
      exact ((reparentTree T r u).mem_neighborFinset x z).mpr
        ⟨hTxz.ne, Or.inr (Or.inr (Or.inl ⟨hxu, hzu, hTxz⟩))⟩

/-- Reparenting `u` onto an adjacent root `r` in a finite tree `T` produces a tree. -/
theorem reparentTree_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hru : T.Adj r u) : (reparentTree T r u).IsTree := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let T' := reparentTree T r u
  have hconn : T'.Connected := by
    have hreach : ∀ v : V, T'.Reachable r v := by
      intro v
      have hn : ∃ k, T.dist r v = k := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ := hn
      induction k generalizing v with
      | zero =>
        have hrv : r = v := hT.connected.dist_eq_zero_iff.mp hk
        exact hrv ▸ Reachable.rfl
      | succ k ih =>
        have hvr : v ≠ r := fun h ↦ by simp [h] at hk
        let p := hT.treeParent r v
        have hchild : hT.IsChild r p v := hT.isChild_treeParent hvr
        have hdist_p : T.dist r p = k := by
          have := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
          omega
        by_cases hp_eq : p = u
        · exact (reparentTree_adj T r u r v |>.mpr
            ⟨hvr.symm, Or.inl ⟨rfl, hp_eq ▸ hchild.adj, hvr⟩⟩).reachable
        · by_cases hv_eq : v = u
          · exact hv_eq ▸ (reparentTree_adj T r u r u |>.mpr
              ⟨hru.ne, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩).reachable
          · exact (ih p hdist_p).trans
              (reparentTree_adj T r u p v |>.mpr
                ⟨hchild.adj.ne, Or.inr (Or.inr (Or.inl ⟨hp_eq, hv_eq, hchild.adj⟩))⟩).reachable
    exact @_root_.SimpleGraph.Connected.mk _ T' (fun a b ↦ (hreach a).symm.trans (hreach b)) ⟨r⟩
  have hsum_deg : ∑ v : V, T'.degree v = ∑ v : V, T.degree v := by
    have hru_ne : u ≠ r := hru.ne.symm
    have hsplit : ∀ f : V → ℕ,
        ∑ v : V, f v = f r + f u + ∑ v ∈ (Finset.univ.erase r).erase u, f v := by
      intro f
      have hr_mem : r ∈ (Finset.univ : Finset V) := Finset.mem_univ r
      have hu_mem : u ∈ (Finset.univ : Finset V).erase r :=
        Finset.mem_erase.mpr ⟨hru_ne, Finset.mem_univ u⟩
      rw [← Finset.add_sum_erase _ _ hr_mem, ← Finset.add_sum_erase _ _ hu_mem, add_assoc]
    rw [hsplit (fun v ↦ T'.degree v), hsplit (fun v ↦ T.degree v),
      degree_reparentTree_center hT hru, degree_reparentTree_target hru]
    have hrest : ∑ v ∈ (Finset.univ.erase r).erase u, T'.degree v =
        ∑ v ∈ (Finset.univ.erase r).erase u, T.degree v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨hvu, hvr⟩ := Finset.mem_erase.mp hv
      exact degree_reparentTree_of_ne hT hru (Finset.mem_erase.mp hvr).1 hvu
    have hdu_pos : 1 ≤ T.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨r, (T.mem_neighborFinset u r).mpr hru.symm⟩
    omega
  have hcard_edges : Nat.card T'.edgeSet = Nat.card T.edgeSet := by
    have h1 := T'.sum_degrees_eq_twice_card_edges
    have h2 := T.sum_degrees_eq_twice_card_edges
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← T'.coe_edgeFinset, Set.ncard_coe_finset,
      ← T.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  rw [isTree_iff_connected_and_card]
  exact ⟨hconn, hcard_edges.symm ▸ (isTree_iff_connected_and_card.mp hT).2⟩

private noncomputable def reparentEdgeMap (T : SimpleGraph V) (r u : V) (e : Sym2 V) :
    Sym2 V := by
  classical
  exact if hr : r ∈ e then
    if T.Adj u (Sym2.Mem.other hr) ∧ Sym2.Mem.other hr ≠ r then
      s(u, Sym2.Mem.other hr)
    else e
  else e

private lemma reparentEdgeMap_mk_root_child {T : SimpleGraph V} {r u y : V}
    (huy : T.Adj u y) (hyr : y ≠ r) :
    reparentEdgeMap T r u s(r, y) = s(u, y) := by
  classical
  rw [reparentEdgeMap]
  split_ifs with hr hcond
  · rcases Sym2.eq_iff.mp (Sym2.other_spec hr) with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]
    · exact absurd h.symm hyr
  · exfalso
    rcases Sym2.eq_iff.mp (Sym2.other_spec hr) with ⟨-, h⟩ | ⟨h, -⟩
    · exact hcond ⟨h.symm ▸ huy, h.symm ▸ hyr⟩
    · exact hyr h.symm
  · exact absurd (Sym2.mem_mk_left r y) hr

private lemma reparentEdgeMap_eq_self_of_not_child {T : SimpleGraph V} {r u a b : V}
    (hab : ¬(a = r ∧ T.Adj u b ∧ b ≠ r) ∧ ¬(b = r ∧ T.Adj u a ∧ a ≠ r)) :
    reparentEdgeMap T r u s(a, b) = s(a, b) := by
  classical
  rw [reparentEdgeMap]
  split_ifs with hr hcond
  · exfalso
    rcases Sym2.eq_iff.mp (Sym2.other_spec hr) with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact hab.1 ⟨ha.symm, hb ▸ hcond.1, hb ▸ hcond.2⟩
    · exact hab.2 ⟨hb.symm, ha ▸ hcond.1, ha ▸ hcond.2⟩
  · rfl
  · rfl

private lemma lift_walk_reparent {T : SimpleGraph V} {r u : V} :
    ∀ {c d : V} (w : T.Walk c d),
      (∀ {x y : V}, s(x, y) ∈ w.edges → (reparentTree T r u).Adj x y ∧
        reparentEdgeMap T r u s(x, y) = s(x, y)) →
      ∃ q : (reparentTree T r u).Walk c d, q.support = w.support ∧
        q.edges.map (reparentEdgeMap T r u) = w.edges
  | _, _, Walk.nil, _ => ⟨Walk.nil, rfl, rfl⟩
  | _, _, @Walk.cons _ _ x y _ _ rest, hw => by
    have hhd := hw (x := x) (y := y) (by simp)
    obtain ⟨q', hsupp, hmap⟩ :=
      lift_walk_reparent rest (fun hmem ↦ hw (List.mem_cons_of_mem _ hmem))
    exact ⟨Walk.cons hhd.1 q', by simp [hsupp], by simp [hhd.2, hmap]⟩

private lemma support_subset_edgeSide [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {s t a b : V} (ha : a ∈ T.edgeSide s t) (hb : b ∈ T.edgeSide s t)
    {z : V} (hz : z ∈ (hT.uniquePath a b).support) : z ∈ T.edgeSide s t := by
  classical
  have hp := hT.uniquePath_isPath a b
  have hno : s(s, t) ∉ (hT.uniquePath a b).edges := by
    rw [hp.mem_edges_iff_notMem_edgeSide hT.isAcyclic ha]
    exact not_not.mpr hb
  by_contra hnz
  have he_in : s(s, t) ∈ ((hT.uniquePath a b).takeUntil z hz).edges :=
    ((hp.takeUntil hz).mem_edges_iff_notMem_edgeSide hT.isAcyclic ha).mpr hnz
  have hspec := Walk.take_spec (hT.uniquePath a b) hz
  exact hno (by rw [← hspec, Walk.edges_append]; exact List.mem_append_left _ he_in)

private lemma lift_uniquePath_V0 [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u a b : V} (hru : T.Adj r u) (ha : a ∈ T.edgeSide r u) (hb : b ∈ T.edgeSide r u) :
    ∃ q : (reparentTree T r u).Walk a b,
      q.support = (hT.uniquePath a b).support ∧
      q.edges.map (reparentEdgeMap T r u) = (hT.uniquePath a b).edges := by
  have hu_not : u ∉ T.edgeSide r u :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).notMem_edgeSide
  refine lift_walk_reparent (hT.uniquePath a b) fun {x y} hxy ↦ ?_
  have hTxy := T.mem_edgeSet.mp ((hT.uniquePath a b).edges_subset_edgeSet hxy)
  have hxS := support_subset_edgeSide hT ha hb
    ((hT.uniquePath a b).fst_mem_support_of_mem_edges hxy)
  have hyS := support_subset_edgeSide hT ha hb
    ((hT.uniquePath a b).snd_mem_support_of_mem_edges hxy)
  refine ⟨(reparentTree_adj T r u x y).mpr ⟨hTxy.ne, Or.inr (Or.inr (Or.inl
      ⟨fun h ↦ hu_not (h ▸ hxS), fun h ↦ hu_not (h ▸ hyS), hTxy⟩))⟩,
    reparentEdgeMap_eq_self_of_not_child ⟨?_, ?_⟩⟩
  · rintro ⟨rfl, huy, hyr⟩; exact not_adj_root_of_adj_target hT hru huy hyr hTxy
  · rintro ⟨rfl, hux, hxr⟩; exact not_adj_root_of_adj_target hT hru hux hxr hTxy.symm

private lemma lift_uniquePath_sector [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u y a b : V} (hru : T.Adj r u) (huy : T.Adj u y) (hyr : y ≠ r)
    (ha : a ∈ T.edgeSide y u) (hb : b ∈ T.edgeSide y u) :
    ∃ q : (reparentTree T r u).Walk a b,
      q.support = (hT.uniquePath a b).support ∧
      q.edges.map (reparentEdgeMap T r u) = (hT.uniquePath a b).edges := by
  have hu_not := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huy.symm).notMem_edgeSide
  have hr_not := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huy.symm).notMem_edgeSide_of_adj
    hru.symm hyr.symm
  refine lift_walk_reparent (hT.uniquePath a b) fun {x z} hxz ↦ ?_
  have hTxz := T.mem_edgeSet.mp ((hT.uniquePath a b).edges_subset_edgeSet hxz)
  have hxS := support_subset_edgeSide hT ha hb
    ((hT.uniquePath a b).fst_mem_support_of_mem_edges hxz)
  have hzS := support_subset_edgeSide hT ha hb
    ((hT.uniquePath a b).snd_mem_support_of_mem_edges hxz)
  exact ⟨(reparentTree_adj T r u x z).mpr ⟨hTxz.ne, Or.inr (Or.inr (Or.inl
      ⟨fun h ↦ hu_not (h ▸ hxS), fun h ↦ hu_not (h ▸ hzS), hTxz⟩))⟩,
    reparentEdgeMap_eq_self_of_not_child
      ⟨fun h ↦ hr_not (h.1 ▸ hxS), fun h ↦ hr_not (h.1 ▸ hzS)⟩⟩

private lemma walk_reparent_preserve_V0 [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u a b : V} (hru : T.Adj r u) (ha : a ∈ T.edgeSide r u) (hb : b ∈ T.edgeSide r u) :
    ((reparentTree_isTree hT hru).uniquePath a b).edges.map (reparentEdgeMap T r u) =
      (hT.uniquePath a b).edges := by
  obtain ⟨q, hsupp, hmap⟩ := lift_uniquePath_V0 hT hru ha hb
  have hq : q.IsPath := by
    rw [Walk.isPath_def, hsupp]; exact (hT.uniquePath_isPath a b).support_nodup
  rw [← (reparentTree_isTree hT hru).uniquePath_eq_of_isPath hq, hmap]

private lemma walk_reparent_preserve_sector [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u y a b : V} (hru : T.Adj r u) (huy : T.Adj u y) (hyr : y ≠ r)
    (ha : a ∈ T.edgeSide y u) (hb : b ∈ T.edgeSide y u) :
    ((reparentTree_isTree hT hru).uniquePath a b).edges.map (reparentEdgeMap T r u) =
      (hT.uniquePath a b).edges := by
  obtain ⟨q, hsupp, hmap⟩ := lift_uniquePath_sector hT hru huy hyr ha hb
  have hq : q.IsPath := by
    rw [Walk.isPath_def, hsupp]; exact (hT.uniquePath_isPath a b).support_nodup
  rw [← (reparentTree_isTree hT hru).uniquePath_eq_of_isPath hq, hmap]

private lemma exists_child_edgeSide_of_mem_edgeSide_ne [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u x : V} (hru : T.Adj r u) (hx : x ∈ T.edgeSide u r) (hxu : x ≠ u) :
    ∃ y, T.Adj u y ∧ y ≠ r ∧ x ∈ T.edgeSide y u := by
  obtain ⟨y, huy, hxy⟩ := (hT.connected u x).exists_adj_mem_edgeSide hxu
  have hyr : y ≠ r := by
    rintro rfl
    have hdisj := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).disjoint_edgeSide
    exact Finset.disjoint_left.mp hdisj hxy hx
  exact ⟨y, huy, hyr, hxy⟩

private lemma disjoint_edgeSide_children [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u y₁ y₂ : V} (hy₁ : T.Adj u y₁) (hy₂ : T.Adj u y₂) (hne : y₁ ≠ y₂) :
    Disjoint (T.edgeSide y₁ u) (T.edgeSide y₂ u) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hp₁ : s(u, y₁) ∈ (hT.uniquePath u x).edges := by
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hy₁.symm
    have hcomp : x ∉ T.edgeSide u y₁ := Finset.disjoint_left.mp hbr.disjoint_edgeSide hx₁
    exact ((hT.uniquePath_isPath u x).mem_edges_iff_notMem_edgeSide hT.isAcyclic
      (T.self_mem_edgeSide u y₁)).mpr hcomp
  have hp₂ : s(u, y₂) ∈ (hT.uniquePath u x).edges := by
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hy₂.symm
    have hcomp : x ∉ T.edgeSide u y₂ := Finset.disjoint_left.mp hbr.disjoint_edgeSide hx₂
    exact ((hT.uniquePath_isPath u x).mem_edges_iff_notMem_edgeSide hT.isAcyclic
      (T.self_mem_edgeSide u y₂)).mpr hcomp
  have hnodup : (hT.uniquePath u x).support.Nodup := (hT.uniquePath_isPath u x).support_nodup
  cases hp_eq : hT.uniquePath u x with
  | nil => rw [hp_eq] at hp₁; simp at hp₁
  | @cons _ z _ h₁ rest =>
    rw [hp_eq] at hp₁ hp₂ hnodup
    have hu_not_rest : u ∉ rest.support := (List.nodup_cons.mp hnodup).1
    have hnot_mem : ∀ y, s(u, y) ∈ rest.edges → False :=
      fun y hmem ↦ hu_not_rest (rest.fst_mem_support_of_mem_edges hmem)
    rw [Walk.edges_cons, List.mem_cons] at hp₁ hp₂
    have hz₁ : z = y₁ := by
      rcases hp₁ with h | h
      · rcases Sym2.eq_iff.mp h with ⟨-, h'⟩ | ⟨h', -⟩
        exacts [h'.symm, absurd h' h₁.ne]
      · exact False.elim (hnot_mem y₁ h)
    have hz₂ : z = y₂ := by
      rcases hp₂ with h | h
      · rcases Sym2.eq_iff.mp h with ⟨-, h'⟩ | ⟨h', -⟩
        exacts [h'.symm, absurd h' h₁.ne]
      · exact False.elim (hnot_mem y₂ h)
    exact hne (hz₁.symm.trans hz₂)

private lemma disjoint_edgeSide_root_child [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u y : V} (hru : T.Adj r u) (huy : T.Adj u y) (hyr : y ≠ r) :
    Disjoint (T.edgeSide r u) (T.edgeSide y u) := by
  classical
  have hsub : T.edgeSide y u ⊆ T.edgeSide u r := by
    intro x hx
    refine ((hT.connected u x).mem_edgeSide_or_mem_edgeSide (v := r)).resolve_right fun hxr ↦ ?_
    have hp_ru : s(r, u) ∈ (hT.uniquePath x y).edges := by
      rw [← hT.uniquePath_reverse y x, Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
      exact ((hT.uniquePath_isPath y x).mem_edges_iff_notMem_edgeSide hT.isAcyclic
        (mem_edgeSide_of_adj_target huy hyr).1).mpr
        (Finset.disjoint_left.mp
          (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).disjoint_edgeSide hxr)
    have hno_yu : s(y, u) ∉ (hT.uniquePath x y).edges := by
      rw [← hT.uniquePath_reverse y x, Walk.edges_reverse, List.mem_reverse]
      exact ((hT.uniquePath_isPath y x).mem_edges_iff_notMem_edgeSide hT.isAcyclic
        (T.self_mem_edgeSide y u)).not.mpr (not_not.mpr hx)
    have hu_in : u ∈ (hT.uniquePath x y).support :=
      (hT.uniquePath x y).snd_mem_support_of_mem_edges hp_ru
    have hp_split := Walk.take_spec (hT.uniquePath x y) hu_in
    have hdrop : ((hT.uniquePath x y).dropUntil u hu_in).IsPath :=
      (hT.uniquePath_isPath x y).dropUntil hu_in
    have hdrop_eq : (hT.uniquePath x y).dropUntil u hu_in = huy.toWalk :=
      hT.uniquePath_eq_of_isPath hdrop |>.trans
        (hT.uniquePath_eq_of_isPath huy.isPath_toWalk).symm
    have hyu_mem : s(y, u) ∈ (hT.uniquePath x y).edges := by
      rw [← hp_split, Walk.edges_append, hdrop_eq]
      simp [Sym2.eq_swap]
    exact hno_yu hyu_mem
  exact Disjoint.mono_right hsub
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).disjoint_edgeSide

private noncomputable def reparentChordMap [Fintype V] (G T : SimpleGraph V) (r u : V)
    (e : Sym2 V) : Sym2 V := by
  classical
  exact if hu : u ∈ e then
    if Sym2.Mem.other hu ∈ T.edgeSide u r ∧ Sym2.Mem.other hu ≠ u then
      s(r, Sym2.Mem.other hu)
    else e
  else if hr : r ∈ e then
    if Sym2.Mem.other hr ∈ T.edgeSide u r ∧ Sym2.Mem.other hr ≠ u ∧
        ¬T.Adj u (Sym2.Mem.other hr) ∧ G.Adj u (Sym2.Mem.other hr) then
      s(u, Sym2.Mem.other hr)
    else e
  else e

private lemma sym2_other_mk_left {x y : V} (h : x ∈ s(x, y)) : Sym2.Mem.other h = y := by
  rcases Sym2.eq_iff.mp (Sym2.other_spec h) with ⟨-, hy⟩ | ⟨hx, hy⟩
  exacts [hy, hy.trans hx]

private lemma reparentChordMap_mk_target_desc [Fintype V] (G T : SimpleGraph V) {r u x : V}
    (hx : x ∈ T.edgeSide u r) (hxu : x ≠ u) :
    reparentChordMap G T r u s(u, x) = s(r, x) := by
  classical
  rw [reparentChordMap, dite_eq_left_of_eq_true (eq_true (Sym2.mem_mk_left u x)),
    sym2_other_mk_left, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hxu⟩ h]

private lemma reparentChordMap_mk_root_deep_adj [Fintype V] {G T : SimpleGraph V}
    {r u x : V} (hru : T.Adj r u) (hx : x ∈ T.edgeSide u r) (hxu : x ≠ u)
    (hnTux : ¬T.Adj u x) (hGux : G.Adj u x) :
    reparentChordMap G T r u s(r, x) = s(u, x) := by
  classical
  have hnu : u ∉ s(r, x) := by
    rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> [exact hru.ne rfl; exact hxu rfl]
  rw [reparentChordMap, dite_eq_right_of_eq_false (eq_false hnu),
    dite_eq_left_of_eq_true (eq_true (Sym2.mem_mk_left r x)), sym2_other_mk_left,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hxu, hnTux, hGux⟩ h]

private lemma reparentChordMap_mk_root_deep_not_adj [Fintype V] {G T : SimpleGraph V}
    {r u x : V} (hru : T.Adj r u) (hxu : x ≠ u) (hnGux : ¬G.Adj u x) :
    reparentChordMap G T r u s(r, x) = s(r, x) := by
  classical
  have hnu : u ∉ s(r, x) := by
    rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> [exact hru.ne rfl; exact hxu rfl]
  rw [reparentChordMap, dite_eq_right_of_eq_false (eq_false hnu),
    dite_eq_left_of_eq_true (eq_true (Sym2.mem_mk_left r x)), sym2_other_mk_left,
    ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 hnGux]

private lemma reparentChordMap_eq_self_of_other [Fintype V] {G T : SimpleGraph V}
    {r u a b : V}
    (hu_a : a = u → b ∉ T.edgeSide u r ∨ b = u)
    (hu_b : b = u → a ∉ T.edgeSide u r ∨ a = u)
    (hr_a : a = r → b ∉ T.edgeSide u r ∨ b = u ∨ T.Adj u b ∨ ¬G.Adj u b)
    (hr_b : b = r → a ∉ T.edgeSide u r ∨ a = u ∨ T.Adj u a ∨ ¬G.Adj u a) :
    reparentChordMap G T r u s(a, b) = s(a, b) := by
  classical
  rw [reparentChordMap]
  by_cases hu' : u ∈ s(a, b)
  · rw [dite_eq_left_of_eq_true (eq_true hu'), ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    rcases Sym2.eq_iff.mp (Sym2.other_spec hu') with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rcases hu_a ha.symm with h | h <;> [exact absurd (hb ▸ h1) h; exact absurd (hb.trans h) h2]
    · rcases hu_b hb.symm with h | h <;> [exact absurd (ha ▸ h1) h; exact absurd (ha.trans h) h2]
  · rw [dite_eq_right_of_eq_false (eq_false hu')]
    by_cases hr' : r ∈ s(a, b)
    · rw [dite_eq_left_of_eq_true (eq_true hr'), ite_eq_right_iff]
      rintro ⟨h1, h2, h3, h4⟩
      rcases Sym2.eq_iff.mp (Sym2.other_spec hr') with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [hb] at h1 h2 h3 h4
        rcases hr_a ha.symm with h | h | h | h
        exacts [absurd h1 h, absurd h h2, absurd h h3, absurd h4 h]
      · rw [ha] at h1 h2 h3 h4
        rcases hr_b hb.symm with h | h | h | h
        exacts [absurd h1 h, absurd h h2, absurd h h3, absurd h4 h]
    · exact dite_eq_right_of_eq_false (eq_false hr')

private lemma walk_T_root_to_sector [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u y x : V} (hru : T.Adj r u) (huy : T.Adj u y) (hyr : y ≠ r) (hx : x ∈ T.edgeSide y u) :
    (hT.uniquePath r x).edges = s(r, u) :: s(u, y) :: (hT.uniquePath y x).edges := by
  have hr_not := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huy.symm).notMem_edgeSide_of_adj
    hru.symm hyr.symm
  have hu_not := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huy.symm).notMem_edgeSide
  have hu_nsupp : u ∉ (hT.uniquePath y x).support :=
    fun h ↦ hu_not (support_subset_edgeSide hT (T.self_mem_edgeSide y u) hx h)
  have hr_nsupp : r ∉ (Walk.cons huy (hT.uniquePath y x)).support := by
    rw [Walk.support_cons, List.mem_cons]; rintro (rfl | hr_in)
    exacts [hru.ne rfl, hr_not (support_subset_edgeSide hT (T.self_mem_edgeSide y u) hx hr_in)]
  rw [← hT.uniquePath_eq_of_isPath (((hT.uniquePath_isPath y x).cons hu_nsupp).cons hr_nsupp
    (h := hru))]; rfl

private lemma walk_T_target_to_sector [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u y x : V} (huy : T.Adj u y) (hx : x ∈ T.edgeSide y u) :
    (hT.uniquePath u x).edges = s(u, y) :: (hT.uniquePath y x).edges := by
  have hu_not := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huy.symm).notMem_edgeSide
  have hu_nsupp : u ∉ (hT.uniquePath y x).support :=
    fun h ↦ hu_not (support_subset_edgeSide hT (T.self_mem_edgeSide y u) hx h)
  rw [← hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath y x).cons hu_nsupp (h := huy))]; rfl

private lemma walk_reparent_root_to_sector [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u y x : V} (hru : T.Adj r u) (huy : T.Adj u y) (hyr : y ≠ r) (hx : x ∈ T.edgeSide y u) :
    ((reparentTree_isTree hT hru).uniquePath r x).edges.map (reparentEdgeMap T r u) =
      s(u, y) :: (hT.uniquePath y x).edges := by
  have hry' : (reparentTree T r u).Adj r y :=
    (reparentTree_adj T r u r y).mpr ⟨hyr.symm, Or.inl ⟨rfl, huy, hyr⟩⟩
  have hr_not := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huy.symm).notMem_edgeSide_of_adj
    hru.symm hyr.symm
  obtain ⟨q, hsupp_q, hmap_q⟩ := lift_uniquePath_sector hT hru huy hyr (T.self_mem_edgeSide y u) hx
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hsupp_q]; exact (hT.uniquePath_isPath y x).support_nodup
  have hr_nsupp : r ∉ q.support := by
    rw [hsupp_q]; exact fun h ↦ hr_not (support_subset_edgeSide hT (T.self_mem_edgeSide y u) hx h)
  rw [← (reparentTree_isTree hT hru).uniquePath_eq_of_isPath (hq_path.cons hr_nsupp (h := hry')),
    Walk.edges_cons, List.map_cons, reparentEdgeMap_mk_root_child huy hyr, hmap_q]

private lemma walk_reparent_target_to_sector [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u y x : V} (hru : T.Adj r u) (huy : T.Adj u y) (hyr : y ≠ r) (hx : x ∈ T.edgeSide y u) :
    ((reparentTree_isTree hT hru).uniquePath u x).edges.map (reparentEdgeMap T r u) =
      s(u, r) :: s(u, y) :: (hT.uniquePath y x).edges := by
  have hur' : (reparentTree T r u).Adj u r :=
    (reparentTree_adj T r u u r).mpr ⟨hru.ne.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hry' : (reparentTree T r u).Adj r y :=
    (reparentTree_adj T r u r y).mpr ⟨hyr.symm, Or.inl ⟨rfl, huy, hyr⟩⟩
  have hr_not := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huy.symm).notMem_edgeSide_of_adj
    hru.symm hyr.symm
  have hu_not := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huy.symm).notMem_edgeSide
  obtain ⟨q, hsupp_q, hmap_q⟩ := lift_uniquePath_sector hT hru huy hyr (T.self_mem_edgeSide y u) hx
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hsupp_q]; exact (hT.uniquePath_isPath y x).support_nodup
  have hr_nsupp : r ∉ q.support := by
    rw [hsupp_q]; exact fun h ↦ hr_not (support_subset_edgeSide hT (T.self_mem_edgeSide y u) hx h)
  have hu_nsupp : u ∉ (Walk.cons hry' q).support := by
    rw [Walk.support_cons, List.mem_cons, hsupp_q]; rintro (rfl | hu_in)
    exacts [hru.ne rfl, hu_not (support_subset_edgeSide hT (T.self_mem_edgeSide y u) hx hu_in)]
  have hur_map : reparentEdgeMap T r u s(u, r) = s(u, r) :=
    reparentEdgeMap_eq_self_of_not_child ⟨fun h ↦ hru.ne h.1.symm, fun h ↦ h.2.1.ne rfl⟩
  rw [← (reparentTree_isTree hT hru).uniquePath_eq_of_isPath
    ((hq_path.cons hr_nsupp).cons hu_nsupp (h := hur')), Walk.edges_cons, Walk.edges_cons,
    List.map_cons, List.map_cons, hur_map, reparentEdgeMap_mk_root_child huy hyr, hmap_q]

private lemma walk_V0_to_root_concat_target [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u v₀ : V} (hru : T.Adj r u) (hv₀ : v₀ ∈ T.edgeSide r u) :
    (hT.uniquePath v₀ u).edges = (hT.uniquePath v₀ r).edges ++ [s(r, u)] ∧
      ((reparentTree_isTree hT hru).uniquePath v₀ u).edges.map (reparentEdgeMap T r u) =
        (hT.uniquePath v₀ r).edges ++ [s(r, u)] := by
  have hu_not := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).notMem_edgeSide
  have hu_nsupp : u ∉ (hT.uniquePath v₀ r).support :=
    fun h ↦ hu_not (support_subset_edgeSide hT hv₀ (T.self_mem_edgeSide r u) h)
  have hT_eq : (hT.uniquePath v₀ u).edges = (hT.uniquePath v₀ r).edges ++ [s(r, u)] := by
    rw [← hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath v₀ r).concat hu_nsupp hru),
      Walk.edges_concat, List.concat_eq_append]
  obtain ⟨q, hsupp_q, hmap_q⟩ := lift_uniquePath_V0 hT hru hv₀ (T.self_mem_edgeSide r u)
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hsupp_q]; exact (hT.uniquePath_isPath v₀ r).support_nodup
  have hru' : (reparentTree T r u).Adj r u :=
    (reparentTree_adj T r u r u).mpr ⟨hru.ne, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  have hu_nsupp_q : u ∉ q.support := by rw [hsupp_q]; exact hu_nsupp
  have hru_map : reparentEdgeMap T r u s(r, u) = s(r, u) :=
    reparentEdgeMap_eq_self_of_not_child ⟨fun h ↦ h.2.1.ne rfl, fun h ↦ hru.ne h.1.symm⟩
  refine ⟨hT_eq, ?_⟩
  rw [← (reparentTree_isTree hT hru).uniquePath_eq_of_isPath (hq_path.concat hu_nsupp_q hru'),
    Walk.edges_concat, List.concat_eq_append, List.map_append, List.map_singleton, hmap_q, hru_map]

private lemma walk_V0_to_sector [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u y v₀ x : V} (hru : T.Adj r u) (huy : T.Adj u y) (hyr : y ≠ r)
    (hv₀ : v₀ ∈ T.edgeSide r u) (hx : x ∈ T.edgeSide y u) :
    (hT.uniquePath v₀ x).edges =
        (hT.uniquePath v₀ r).edges ++ (s(r, u) :: s(u, y) :: (hT.uniquePath y x).edges) ∧
      ((reparentTree_isTree hT hru).uniquePath v₀ x).edges.map (reparentEdgeMap T r u) =
        (hT.uniquePath v₀ r).edges ++ (s(u, y) :: (hT.uniquePath y x).edges) := by
  have hu_not₀ := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).notMem_edgeSide
  have hu_not_y := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huy.symm).notMem_edgeSide
  have hdisj₀y := disjoint_edgeSide_root_child hT hru huy hyr
  let wT : T.Walk v₀ x :=
    (hT.uniquePath v₀ r).append (Walk.cons hru (Walk.cons huy (hT.uniquePath y x)))
  have hwT_path : wT.IsPath := by
    rw [Walk.isPath_def]
    have hsup : wT.support = (hT.uniquePath v₀ r).support ++ u :: (hT.uniquePath y x).support := by
      rw [Walk.support_append]; rfl
    rw [hsup, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath v₀ r).support_nodup, List.nodup_cons.mpr
      ⟨fun h ↦ hu_not_y (support_subset_edgeSide hT (T.self_mem_edgeSide y u) hx h),
        (hT.uniquePath_isPath y x).support_nodup⟩, fun a ha b hb hab ↦ ?_⟩
    rcases List.mem_cons.mp hb with hb_eq | hb'
    · exact hu_not₀
        ((hab.trans hb_eq) ▸ support_subset_edgeSide hT hv₀ (T.self_mem_edgeSide r u) ha)
    · exact Finset.disjoint_left.mp hdisj₀y
        (support_subset_edgeSide hT hv₀ (T.self_mem_edgeSide r u) ha)
        (hab ▸ support_subset_edgeSide hT (T.self_mem_edgeSide y u) hx hb')
  obtain ⟨q₀, hsupp_q₀, hmap_q₀⟩ := lift_uniquePath_V0 hT hru hv₀ (T.self_mem_edgeSide r u)
  obtain ⟨qy, hsupp_qy, hmap_qy⟩ :=
    lift_uniquePath_sector hT hru huy hyr (T.self_mem_edgeSide y u) hx
  have hry' : (reparentTree T r u).Adj r y :=
    (reparentTree_adj T r u r y).mpr ⟨hyr.symm, Or.inl ⟨rfl, huy, hyr⟩⟩
  let wT' : (reparentTree T r u).Walk v₀ x := q₀.append (Walk.cons hry' qy)
  have hwT'_path : wT'.IsPath := by
    rw [Walk.isPath_def]
    have hsup : wT'.support = q₀.support ++ qy.support := by rw [Walk.support_append]; rfl
    rw [hsup, hsupp_q₀, hsupp_qy, List.nodup_append]
    exact ⟨(hT.uniquePath_isPath v₀ r).support_nodup, (hT.uniquePath_isPath y x).support_nodup,
      fun a ha b hb hab ↦ Finset.disjoint_left.mp hdisj₀y
        (support_subset_edgeSide hT hv₀ (T.self_mem_edgeSide r u) ha)
        (hab ▸ support_subset_edgeSide hT (T.self_mem_edgeSide y u) hx hb)⟩
  refine ⟨by rw [← hT.uniquePath_eq_of_isPath hwT_path, Walk.edges_append]; rfl, ?_⟩
  rw [← (reparentTree_isTree hT hru).uniquePath_eq_of_isPath hwT'_path, Walk.edges_append,
    Walk.edges_cons, List.map_append, List.map_cons, hmap_q₀, reparentEdgeMap_mk_root_child huy hyr,
    hmap_qy]

private lemma walk_between_two_sectors [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u y₁ y₂ a b : V} (hru : T.Adj r u)
    (hy₁ : T.Adj u y₁) (hy₁r : y₁ ≠ r) (hy₂ : T.Adj u y₂) (hy₂r : y₂ ≠ r) (hne : y₁ ≠ y₂)
    (ha : a ∈ T.edgeSide y₁ u) (hb : b ∈ T.edgeSide y₂ u) :
    ((reparentTree_isTree hT hru).uniquePath a b).edges.map (reparentEdgeMap T r u) =
      (hT.uniquePath a b).edges := by
  have hdisj₁₂ := disjoint_edgeSide_children hT hy₁ hy₂ hne
  have hu_not₁ := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hy₁.symm).notMem_edgeSide
  have hu_not₂ := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hy₂.symm).notMem_edgeSide
  have hr_not₁ :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hy₁.symm).notMem_edgeSide_of_adj
      hru.symm hy₁r.symm
  have hr_not₂ :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hy₂.symm).notMem_edgeSide_of_adj
      hru.symm hy₂r.symm
  let wT : T.Walk a b :=
    (hT.uniquePath a y₁).append (Walk.cons hy₁.symm (Walk.cons hy₂ (hT.uniquePath y₂ b)))
  have hwT_path : wT.IsPath := by
    rw [Walk.isPath_def]
    have hsup : wT.support =
        (hT.uniquePath a y₁).support ++ u :: (hT.uniquePath y₂ b).support := by
      rw [Walk.support_append]; rfl
    rw [hsup, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath a y₁).support_nodup, List.nodup_cons.mpr
      ⟨fun h ↦ hu_not₂ (support_subset_edgeSide hT (T.self_mem_edgeSide y₂ u) hb h),
        (hT.uniquePath_isPath y₂ b).support_nodup⟩, fun z₁ hz₁ z₂ hz₂ hz ↦ ?_⟩
    rcases List.mem_cons.mp hz₂ with hz₂_eq | hz₂'
    · exact hu_not₁
        ((hz.trans hz₂_eq) ▸ support_subset_edgeSide hT ha (T.self_mem_edgeSide y₁ u) hz₁)
    · exact Finset.disjoint_left.mp hdisj₁₂
        (support_subset_edgeSide hT ha (T.self_mem_edgeSide y₁ u) hz₁)
        (hz ▸ support_subset_edgeSide hT (T.self_mem_edgeSide y₂ u) hb hz₂')
  obtain ⟨q₁, hsupp_q₁, hmap_q₁⟩ :=
    lift_uniquePath_sector hT hru hy₁ hy₁r ha (T.self_mem_edgeSide y₁ u)
  obtain ⟨q₂, hsupp_q₂, hmap_q₂⟩ :=
    lift_uniquePath_sector hT hru hy₂ hy₂r (T.self_mem_edgeSide y₂ u) hb
  have hy₁r' : (reparentTree T r u).Adj y₁ r :=
    (reparentTree_adj T r u y₁ r).mpr ⟨hy₁r, Or.inr (Or.inl ⟨rfl, hy₁, hy₁r⟩)⟩
  have hry₂' : (reparentTree T r u).Adj r y₂ :=
    (reparentTree_adj T r u r y₂).mpr ⟨hy₂r.symm, Or.inl ⟨rfl, hy₂, hy₂r⟩⟩
  let wT' : (reparentTree T r u).Walk a b := q₁.append (Walk.cons hy₁r' (Walk.cons hry₂' q₂))
  have hwT'_path : wT'.IsPath := by
    rw [Walk.isPath_def]
    have hsup : wT'.support = q₁.support ++ r :: q₂.support := by rw [Walk.support_append]; rfl
    rw [hsup, hsupp_q₁, hsupp_q₂, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath a y₁).support_nodup, List.nodup_cons.mpr
      ⟨fun h ↦ hr_not₂ (support_subset_edgeSide hT (T.self_mem_edgeSide y₂ u) hb h),
        (hT.uniquePath_isPath y₂ b).support_nodup⟩, fun z₁ hz₁ z₂ hz₂ hz ↦ ?_⟩
    subst hz
    rcases List.mem_cons.mp hz₂ with rfl | hz₂'
    · exact hr_not₁ (support_subset_edgeSide hT ha (T.self_mem_edgeSide y₁ u) hz₁)
    · exact Finset.disjoint_left.mp hdisj₁₂
        (support_subset_edgeSide hT ha (T.self_mem_edgeSide y₁ u) hz₁)
        (support_subset_edgeSide hT (T.self_mem_edgeSide y₂ u) hb hz₂')
  have hy₁r_map : reparentEdgeMap T r u s(y₁, r) = s(y₁, u) := by
    rw [Sym2.eq_swap (a := y₁), reparentEdgeMap_mk_root_child hy₁ hy₁r, Sym2.eq_swap]
  have hT_eq : (hT.uniquePath a b).edges =
      (hT.uniquePath a y₁).edges ++ (s(y₁, u) :: s(u, y₂) :: (hT.uniquePath y₂ b).edges) := by
    rw [← hT.uniquePath_eq_of_isPath hwT_path, Walk.edges_append]; rfl
  rw [hT_eq, ← (reparentTree_isTree hT hru).uniquePath_eq_of_isPath hwT'_path, Walk.edges_append,
    Walk.edges_cons, Walk.edges_cons, List.map_append, List.map_cons, List.map_cons, hmap_q₁,
    hy₁r_map, reparentEdgeMap_mk_root_child hy₂ hy₂r, hmap_q₂]

private noncomputable def reparentChordInv [Fintype V] (G T : SimpleGraph V) (r u : V)
    (f : Sym2 V) : Sym2 V := by
  classical
  exact if hr : r ∈ f then
    if Sym2.Mem.other hr ∈ T.edgeSide u r ∧ Sym2.Mem.other hr ≠ u ∧
        (T.Adj u (Sym2.Mem.other hr) ∨ G.Adj u (Sym2.Mem.other hr)) then
      s(u, Sym2.Mem.other hr)
    else f
  else if hu : u ∈ f then
    if Sym2.Mem.other hu ∈ T.edgeSide u r ∧ Sym2.Mem.other hu ≠ u then
      s(r, Sym2.Mem.other hu)
    else f
  else f

private lemma reparentChordMap_mapsTo_and_inv [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) {r u : V} (hru : T.Adj r u)
    (hadj : ∀ w ∈ T.edgeSide u r, w ≠ u → G.Adj r w)
    {e : Sym2 V} (he : e ∈ (G.coTree (reparentTree T r u)).edgeSet) :
    reparentChordMap G T r u e ∈ (G.coTree T).edgeSet ∧
      reparentChordInv G T r u (reparentChordMap G T r u e) = e := by
  classical
  have hr_not_Su : r ∉ T.edgeSide u r :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru.symm).notMem_edgeSide
  have inv_rx : ∀ {x}, x ∈ T.edgeSide u r → x ≠ u → (T.Adj u x ∨ G.Adj u x) →
      reparentChordInv G T r u s(r, x) = s(u, x) := fun hx hxu hUG ↦ by
    rw [reparentChordInv, dite_eq_left_of_eq_true (eq_true (Sym2.mem_mk_left r _)),
      sym2_other_mk_left, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hxu, hUG⟩ h]
  have inv_ux : ∀ {x}, x ∈ T.edgeSide u r → x ≠ u →
      reparentChordInv G T r u s(u, x) = s(r, x) := fun {x} hx hxu ↦ by
    have hnr : r ∉ s(u, x) := by
      rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> [exact hru.ne rfl; exact hr_not_Su hx]
    rw [reparentChordInv, dite_eq_right_of_eq_false (eq_false hnr),
      dite_eq_left_of_eq_true (eq_true (Sym2.mem_mk_left u x)), sym2_other_mk_left,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hxu⟩ h]
  -- Helper for `e = s(u, b)`
  have case_u : ∀ b, s(u, b) ∈ (G.coTree (reparentTree T r u)).edgeSet →
      reparentChordMap G T r u s(u, b) ∈ (G.coTree T).edgeSet ∧
        reparentChordInv G T r u (reparentChordMap G T r u s(u, b)) = s(u, b) := by
    intro b hb_co
    obtain ⟨hGub, hnT'ub⟩ := (coTree_adj G (reparentTree T r u) u b).mp
      ((G.coTree (reparentTree T r u)).mem_edgeSet.mp hb_co)
    have hbu : b ≠ u := hGub.ne.symm
    have hbr : b ≠ r := fun h ↦ hnT'ub ((reparentTree_adj T r u u b).mpr
      (h ▸ ⟨hGub.ne, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
    by_cases hbS : b ∈ T.edgeSide u r
    · rw [reparentChordMap_mk_target_desc G T hbS hbu, inv_rx hbS hbu (Or.inr hGub)]
      have hGrb : G.Adj r b := hadj b hbS hbu
      have hnTrb : ¬T.Adj r b := fun hTrb ↦ Finset.disjoint_left.mp
        (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).disjoint_edgeSide
        ((hTrb.mem_edgeSide_iff (fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨-, hbu'⟩ | ⟨hru', -⟩
          exacts [hbu hbu', hru.ne hru'])).mp (T.self_mem_edgeSide r u)) hbS
      exact ⟨(G.coTree T).mem_edgeSet.mpr ((coTree_adj G T r b).mpr ⟨hGrb, hnTrb⟩), rfl⟩
    · have hself : reparentChordMap G T r u s(u, b) = s(u, b) :=
        reparentChordMap_eq_self_of_other (fun _ ↦ Or.inl hbS) (fun h ↦ absurd h hbu)
          (fun h ↦ absurd h.symm hru.ne) (fun h ↦ absurd h hbr)
      have hnTub : ¬T.Adj u b := fun hTub ↦ hbS ((hTub.mem_edgeSide_iff (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨-, hbr'⟩ | ⟨hur', -⟩
        exacts [hbr hbr', hru.ne hur'.symm])).mp (T.self_mem_edgeSide u r))
      have hnr : r ∉ s(u, b) := by
        rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> [exact hru.ne rfl; exact hbr rfl]
      rw [hself]
      refine ⟨(G.coTree T).mem_edgeSet.mpr ((coTree_adj G T u b).mpr ⟨hGub, hnTub⟩), ?_⟩
      rw [reparentChordInv, dite_eq_right_of_eq_false (eq_false hnr),
        dite_eq_left_of_eq_true (eq_true (Sym2.mem_mk_left u b)), sym2_other_mk_left,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hbS]
  -- Helper for `e = s(r, b)` with `b ≠ u`
  have case_r : ∀ b, b ≠ u → s(r, b) ∈ (G.coTree (reparentTree T r u)).edgeSet →
      reparentChordMap G T r u s(r, b) ∈ (G.coTree T).edgeSet ∧
        reparentChordInv G T r u (reparentChordMap G T r u s(r, b)) = s(r, b) := by
    intro b hbu hb_co
    obtain ⟨hGrb, hnT'rb⟩ := (coTree_adj G (reparentTree T r u) r b).mp
      ((G.coTree (reparentTree T r u)).mem_edgeSet.mp hb_co)
    by_cases hbS : b ∈ T.edgeSide u r
    · have hnTub : ¬T.Adj u b := fun hTub ↦ hnT'rb ((reparentTree_adj T r u r b).mpr
        ⟨hGrb.ne, Or.inl ⟨rfl, hTub, hGrb.ne.symm⟩⟩)
      by_cases hGub : G.Adj u b
      · rw [reparentChordMap_mk_root_deep_adj hru hbS hbu hnTub hGub, inv_ux hbS hbu]
        exact ⟨(G.coTree T).mem_edgeSet.mpr ((coTree_adj G T u b).mpr ⟨hGub, hnTub⟩), rfl⟩
      · rw [reparentChordMap_mk_root_deep_not_adj hru hbu hGub]
        have hnTrb : ¬T.Adj r b := fun hTrb ↦ hnT'rb ((reparentTree_adj T r u r b).mpr
          ⟨hGrb.ne, Or.inr (Or.inr (Or.inl ⟨hru.ne, hbu, hTrb⟩))⟩)
        refine ⟨(G.coTree T).mem_edgeSet.mpr ((coTree_adj G T r b).mpr ⟨hGrb, hnTrb⟩), ?_⟩
        rw [reparentChordInv, dite_eq_left_of_eq_true (eq_true (Sym2.mem_mk_left r b)),
          sym2_other_mk_left, ite_eq_right_iff.mpr fun h ↦ h.2.2.elim
            (fun h1 ↦ absurd h1 hnTub) (fun h2 ↦ absurd h2 hGub)]
    · have hself : reparentChordMap G T r u s(r, b) = s(r, b) :=
        reparentChordMap_eq_self_of_other (fun h ↦ absurd h hru.ne) (fun h ↦ absurd h hbu)
          (fun _ ↦ Or.inl hbS) (fun h ↦ absurd h.symm hGrb.ne)
      have hnTrb : ¬T.Adj r b := fun hTrb ↦ hnT'rb ((reparentTree_adj T r u r b).mpr
        ⟨hGrb.ne, Or.inr (Or.inr (Or.inl ⟨hru.ne, hbu, hTrb⟩))⟩)
      rw [hself]
      refine ⟨(G.coTree T).mem_edgeSet.mpr ((coTree_adj G T r b).mpr ⟨hGrb, hnTrb⟩), ?_⟩
      rw [reparentChordInv, dite_eq_left_of_eq_true (eq_true (Sym2.mem_mk_left r b)),
        sym2_other_mk_left, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hbS]
  induction e using Sym2.inductionOn with | _ a b =>
  by_cases hau : a = u
  · rw [hau] at he ⊢; exact case_u b he
  · by_cases hbu : b = u
    · rw [Sym2.eq_swap (a := a)] at he ⊢; rw [hbu] at he ⊢; exact case_u a he
    · by_cases har : a = r
      · rw [har] at he ⊢; exact case_r b hbu he
      · by_cases hbr : b = r
        · rw [Sym2.eq_swap (a := a)] at he ⊢; rw [hbr] at he ⊢; exact case_r a hau he
        · obtain ⟨hGab, hnT'ab⟩ := (coTree_adj G (reparentTree T r u) a b).mp
            ((G.coTree (reparentTree T r u)).mem_edgeSet.mp he)
          have hself : reparentChordMap G T r u s(a, b) = s(a, b) :=
            reparentChordMap_eq_self_of_other (fun h ↦ absurd h hau) (fun h ↦ absurd h hbu)
              (fun h ↦ absurd h har) (fun h ↦ absurd h hbr)
          have hnTab : ¬T.Adj a b := fun hTab ↦ hnT'ab ((reparentTree_adj T r u a b).mpr
            ⟨hGab.ne, Or.inr (Or.inr (Or.inl ⟨hau, hbu, hTab⟩))⟩)
          have hnr : r ∉ s(a, b) := by
            rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> [exact har rfl; exact hbr rfl]
          have hnu : u ∉ s(a, b) := by
            rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> [exact hau rfl; exact hbu rfl]
          rw [hself]
          refine ⟨(G.coTree T).mem_edgeSet.mpr ((coTree_adj G T a b).mpr ⟨hGab, hnTab⟩), ?_⟩
          rw [reparentChordInv, dite_eq_right_of_eq_false (eq_false hnr),
            dite_eq_right_of_eq_false (eq_false hnu)]

private lemma reparentEdgeMap_subset_uniquePath [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) {r u : V} (hru : T.Adj r u)
    {e : Sym2 V} (he : e ∈ (G.coTree (reparentTree T r u)).edgeSet) {et : Sym2 V}
    (het : et ∈ ((reparentTree_isTree hT hru).uniquePath e.out.1 e.out.2).edges) :
    reparentEdgeMap T r u et ∈ (hT.uniquePath (reparentChordMap G T r u e).out.1
      (reparentChordMap G T r u e).out.2).edges := by
  have hT' := reparentTree_isTree hT hru
  suffices hgen : ∀ a b : V, e = s(a, b) →
      ∀ f ∈ ((hT'.uniquePath a b).edges).map (reparentEdgeMap T r u),
        ∃ c d : V, reparentChordMap G T r u s(a, b) = s(c, d) ∧ f ∈ (hT.uniquePath c d).edges by
    have he_mk := (Sym2.mk_fst_out_snd_out e).symm
    obtain ⟨c, d, hcd, hf_mem⟩ := hgen e.out.1 e.out.2 he_mk (reparentEdgeMap T r u et)
      (List.mem_map_of_mem het)
    exact (IsTree.mem_uniquePath_out_edges_iff hT (he_mk ▸ hcd)).mpr hf_mem
  intro a b hab
  subst hab
  obtain ⟨hGab, hnT'ab⟩ := (coTree_adj G (reparentTree T r u) a b).mp
    ((G.coTree (reparentTree T r u)).mem_edgeSet.mp he)
  have hr_not_Su : r ∉ T.edgeSide u r :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru.symm).notMem_edgeSide
  have part_vert : ∀ z : V, z ∈ T.edgeSide r u ∨ z = u ∨ (z ∈ T.edgeSide u r ∧ z ≠ u) := fun z ↦ by
    rcases (hT.connected r z).mem_edgeSide_or_mem_edgeSide (v := u) with hz | hz
    · exact Or.inl hz
    · by_cases hzu : z = u
      · exact Or.inr (Or.inl hzu)
      · exact Or.inr (Or.inr ⟨hz, hzu⟩)
  have case_u_desc : ∀ x, x ∈ T.edgeSide u r → x ≠ u →
      ∀ f ∈ ((hT'.uniquePath u x).edges).map (reparentEdgeMap T r u),
        ∃ c d, reparentChordMap G T r u s(u, x) = s(c, d) ∧ f ∈ (hT.uniquePath c d).edges := by
    intro x hx hxu f hf
    obtain ⟨y, huy, hyr, hxy⟩ := exists_child_edgeSide_of_mem_edgeSide_ne hT hru hx hxu
    rw [walk_reparent_target_to_sector hT hru huy hyr hxy] at hf
    refine ⟨r, x, reparentChordMap_mk_target_desc G T hx hxu, ?_⟩
    rw [walk_T_root_to_sector hT hru huy hyr hxy]
    rcases List.mem_cons.mp hf with rfl | hf'
    · rw [Sym2.eq_swap]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hf'
  have case_V0_u : ∀ v₀, v₀ ∈ T.edgeSide r u → s(v₀, u) ∉ (reparentTree T r u).edgeSet →
      ∀ f ∈ ((hT'.uniquePath v₀ u).edges).map (reparentEdgeMap T r u),
        ∃ c d, reparentChordMap G T r u s(v₀, u) = s(c, d) ∧ f ∈ (hT.uniquePath c d).edges := by
    intro v₀ hv₀ hnv₀ f hf
    have hv₀r : v₀ ≠ r := fun h ↦ hnv₀ (h ▸ (reparentTree T r u).mem_edgeSet.mpr
      ((reparentTree_adj T r u r u).mpr ⟨hru.ne, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))
    have hv₀_not_Su : v₀ ∉ T.edgeSide u r := Finset.disjoint_left.mp
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).disjoint_edgeSide hv₀
    have hself : reparentChordMap G T r u s(v₀, u) = s(v₀, u) :=
      reparentChordMap_eq_self_of_other
        (fun h ↦ absurd (h ▸ hv₀)
          (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).notMem_edgeSide)
        (fun _ ↦ Or.inl hv₀_not_Su) (fun h ↦ absurd h hv₀r) (fun h ↦ absurd h.symm hru.ne)
    obtain ⟨h1, h2⟩ := walk_V0_to_root_concat_target hT hru hv₀
    rw [h2] at hf
    exact ⟨v₀, u, hself, h1 ▸ hf⟩
  have case_V0_desc : ∀ v₀ x, v₀ ∈ T.edgeSide r u → x ∈ T.edgeSide u r → x ≠ u →
      ¬(reparentTree T r u).Adj v₀ x →
      ∀ f ∈ ((hT'.uniquePath v₀ x).edges).map (reparentEdgeMap T r u),
        ∃ c d, reparentChordMap G T r u s(v₀, x) = s(c, d) ∧ f ∈ (hT.uniquePath c d).edges := by
    intro v₀ x hv₀ hx hxu hnT' f hf
    obtain ⟨y, huy, hyr, hxy⟩ := exists_child_edgeSide_of_mem_edgeSide_ne hT hru hx hxu
    by_cases hv₀r : v₀ = r
    · subst hv₀r
      have hnTux : ¬T.Adj u x := fun hTux ↦ hnT' ((reparentTree_adj T v₀ u v₀ x).mpr
        ⟨fun h ↦ hr_not_Su (h ▸ hx), Or.inl ⟨rfl, hTux, fun h ↦ hr_not_Su (h ▸ hx)⟩⟩)
      rw [walk_reparent_root_to_sector hT hru huy hyr hxy] at hf
      by_cases hGux : G.Adj u x
      · exact ⟨u, x, reparentChordMap_mk_root_deep_adj hru hx hxu hnTux hGux,
          (walk_T_target_to_sector hT huy hxy) ▸ hf⟩
      · exact ⟨v₀, x, reparentChordMap_mk_root_deep_not_adj hru hxu hGux,
          (walk_T_root_to_sector hT hru huy hyr hxy) ▸ List.mem_cons_of_mem _ hf⟩
    · have hxr : x ≠ r := fun h ↦ hr_not_Su (h ▸ hx)
      have hv₀u : v₀ ≠ u := fun h ↦
        (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).notMem_edgeSide (h ▸ hv₀)
      have hself : reparentChordMap G T r u s(v₀, x) = s(v₀, x) :=
        reparentChordMap_eq_self_of_other (fun h ↦ absurd h hv₀u) (fun h ↦ absurd h hxu)
          (fun h ↦ absurd h hv₀r) (fun h ↦ absurd h hxr)
      obtain ⟨h1, h2⟩ := walk_V0_to_sector hT hru huy hyr hv₀ hxy
      rw [h2] at hf
      refine ⟨v₀, x, hself, ?_⟩
      rw [h1, List.mem_append]
      rcases List.mem_append.mp hf with hf₀ | hfy
      · exact Or.inl hf₀
      · exact Or.inr (List.mem_cons_of_mem _ hfy)
  have map_rev : ∀ x z : V,
      ((hT'.uniquePath x z).edges).map (reparentEdgeMap T r u) =
        (((hT'.uniquePath z x).edges).map (reparentEdgeMap T r u)).reverse := by
    intro x z
    rw [← List.map_reverse, ← Walk.edges_reverse, hT'.uniquePath_reverse]
  rcases part_vert a with ha0 | hau_eq | ⟨haS, hau⟩ <;>
    rcases part_vert b with hb0 | hbu_eq | ⟨hbS, hbu⟩
  · intro f hf
    rw [walk_reparent_preserve_V0 hT hru ha0 hb0] at hf
    have hau : a ≠ u := fun h ↦
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).notMem_edgeSide (h ▸ ha0)
    have hbu : b ≠ u := fun h ↦
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).notMem_edgeSide (h ▸ hb0)
    have ha_nSu : a ∉ T.edgeSide u r := Finset.disjoint_left.mp
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).disjoint_edgeSide ha0
    have hb_nSu : b ∉ T.edgeSide u r := Finset.disjoint_left.mp
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hru).disjoint_edgeSide hb0
    exact ⟨a, b, reparentChordMap_eq_self_of_other (fun h ↦ absurd h hau) (fun h ↦ absurd h hbu)
      (fun _ ↦ Or.inl hb_nSu) (fun _ ↦ Or.inl ha_nSu), hf⟩
  · rw [hbu_eq] at hnT'ab ⊢
    exact case_V0_u a ha0 (fun h ↦ hnT'ab ((reparentTree T r u).mem_edgeSet.mp h))
  · exact case_V0_desc a b ha0 hbS hbu hnT'ab
  · rw [hau_eq] at hnT'ab ⊢
    intro f hf
    rw [map_rev, List.mem_reverse] at hf
    obtain ⟨c, d, hcd, hf'⟩ := case_V0_u b hb0
      (fun h ↦ hnT'ab ((reparentTree T r u).mem_edgeSet.mp (Sym2.eq_swap ▸ h)).symm) f hf
    exact ⟨c, d, (congrArg (reparentChordMap G T r u) Sym2.eq_swap).trans hcd, hf'⟩
  · exact absurd (hau_eq.trans hbu_eq.symm) hGab.ne
  · rw [hau_eq]; exact case_u_desc b hbS hbu
  · intro f hf
    rw [map_rev, List.mem_reverse] at hf
    obtain ⟨c, d, hcd, hf'⟩ := case_V0_desc b a hb0 haS hau (fun h ↦ hnT'ab h.symm) f hf
    exact ⟨c, d, (congrArg (reparentChordMap G T r u) Sym2.eq_swap).trans hcd, hf'⟩
  · rw [hbu_eq]
    intro f hf
    rw [map_rev, List.mem_reverse] at hf
    obtain ⟨c, d, hcd, hf'⟩ := case_u_desc a haS hau f hf
    exact ⟨c, d, (congrArg (reparentChordMap G T r u) Sym2.eq_swap).trans hcd, hf'⟩
  · intro f hf
    obtain ⟨y₁, hy₁, hy₁r, hay₁⟩ := exists_child_edgeSide_of_mem_edgeSide_ne hT hru haS hau
    obtain ⟨y₂, hy₂, hy₂r, hby₂⟩ := exists_child_edgeSide_of_mem_edgeSide_ne hT hru hbS hbu
    have har : a ≠ r := fun h ↦ hr_not_Su (h ▸ haS)
    have hbr : b ≠ r := fun h ↦ hr_not_Su (h ▸ hbS)
    have hself : reparentChordMap G T r u s(a, b) = s(a, b) :=
      reparentChordMap_eq_self_of_other (fun h ↦ absurd h hau) (fun h ↦ absurd h hbu)
        (fun h ↦ absurd h har) (fun h ↦ absurd h hbr)
    by_cases hy_eq : y₁ = y₂
    · subst hy_eq
      rw [walk_reparent_preserve_sector hT hru hy₁ hy₁r hay₁ hby₂] at hf
      exact ⟨a, b, hself, hf⟩
    · rw [walk_between_two_sectors hT hru hy₁ hy₁r hy₂ hy₂r hy_eq hay₁ hby₂] at hf
      exact ⟨a, b, hself, hf⟩

/-- **Subtree-Reparenting Inequality**: if `T ≤ G` is a spanning tree of a finite simple graph `G`,
`T.Adj r u`, and `r` is adjacent in `G` to every vertex in `T.edgeSide u r` other than `u`, then
reparenting `u`'s non-`r` neighbors onto `r` does not increase the cycle-intersection count:
`treeCycleIntersections G (reparentTree T r u) ≤ treeCycleIntersections G T`. -/
theorem treeCycleIntersections_reparentTree_le [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) {r u : V} (hru : T.Adj r u)
    (hadj : ∀ w ∈ T.edgeSide u r, w ≠ u → G.Adj r w) :
    treeCycleIntersections G (reparentTree T r u) ≤ treeCycleIntersections G T := by
  have hT' := reparentTree_isTree hT hru
  have hInj : Set.InjOn (reparentChordMap G T r u) (G.coTree (reparentTree T r u)).edgeSet := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 := (reparentChordMap_mapsTo_and_inv hT hru hadj he₁).2
    have h2 := (reparentChordMap_mapsTo_and_inv hT hru hadj he₂).2
    exact h1.symm.trans ((congrArg (reparentChordInv G T r u) heq).trans h2)
  have hMaps : Set.MapsTo (reparentChordMap G T r u)
      (G.coTree (reparentTree T r u)).edgeSet (G.coTree T).edgeSet :=
    fun _ he ↦ (reparentChordMap_mapsTo_and_inv hT hru hadj he).1
  refine treeCycleIntersections_le_of_injOn hInj hMaps fun e₁ he₁ e₂ he₂ hcyc ↦ ?_
  obtain ⟨hne, et, het₁, het₂⟩ := (IsTree.cyclesIntersect_iff hT').mp hcyc
  exact (IsTree.cyclesIntersect_iff hT).mpr ⟨fun heq ↦ hne (hInj he₁ he₂ heq),
    reparentEdgeMap T r u et,
    reparentEdgeMap_subset_uniquePath hT hru he₁ het₁,
    reparentEdgeMap_subset_uniquePath hT hru he₂ het₂⟩

/-- **Chen–Chao Star Optimality (Centered Form)**: if `r` is a universal vertex of a finite simple
graph `G`, then for every spanning tree `T ≤ G`,
`treeCycleIntersections G (starGraph r) ≤ treeCycleIntersections G T`. -/
theorem treeCycleIntersections_starGraph_le [Finite V] {G T : SimpleGraph V} {r : V}
    (hr : G.IsUniversal r) (hTG : T ≤ G) (hT : T.IsTree) :
    treeCycleIntersections G (starGraph r) ≤ treeCycleIntersections G T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices hind : ∀ k : ℕ, ∀ T : SimpleGraph V, T ≤ G → T.IsTree →
      Fintype.card V - 1 - (T.neighborSet r).ncard ≤ k →
        treeCycleIntersections G (starGraph r) ≤ treeCycleIntersections G T from
    hind (Fintype.card V - 1 - (T.neighborSet r).ncard) T hTG hT le_rfl
  intro k
  induction k with
  | zero =>
    intro T _ hT hk
    have hncard : (T.neighborSet r).ncard = T.degree r :=
      (congrArg Set.ncard (T.coe_neighborFinset r).symm).trans
        ((Set.ncard_coe_finset _).trans (T.card_neighborFinset_eq_degree r))
    have hdeg_le : T.degree r ≤ Fintype.card V - 1 :=
      Nat.le_sub_one_of_lt (T.degree_lt_card_verts r)
    have hdeg_eq : T.degree r = Fintype.card V - 1 := by omega
    rw [IsTree.eq_starGraph_of_isUniversal hT ((T.degree_eq_card_sub_one r).mp hdeg_eq)]
  | succ k ih =>
    intro T hTG hT hk
    by_cases hrT : T.IsUniversal r
    · rw [IsTree.eq_starGraph_of_isUniversal hT hrT]
    · simp only [_root_.SimpleGraph.IsUniversal] at hrT
      push Not at hrT
      obtain ⟨w, hwr_ne, hnrw⟩ := hrT
      have hwr : w ≠ r := hwr_ne.symm
      have hp : (hT.uniquePath r w).IsPath := hT.uniquePath_isPath r w
      cases hp_eq : hT.uniquePath r w with
      | nil => exact absurd rfl hwr
      | @cons _ u _ hru rest =>
        cases hrest_eq : rest with
        | nil => exact absurd hru hnrw
        | @cons _ z _ huz rest' =>
          have hzr : z ≠ r := by
            have hn := hp.support_nodup
            rw [hp_eq, hrest_eq, Walk.support_cons, Walk.support_cons] at hn
            exact fun h ↦ (List.nodup_cons.mp hn).1
              (List.mem_cons_of_mem _ (h ▸ rest'.start_mem_support))
          have hadj_r : ∀ x ∈ T.edgeSide u r, x ≠ u → G.Adj r x := fun x hx _ ↦
            hr fun hrx ↦ (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic
              hru.symm).notMem_edgeSide (hrx ▸ hx)
          have hT'_le : reparentTree T r u ≤ G := reparentTree_le hTG hru hadj_r
          have hT'_tree : (reparentTree T r u).IsTree := reparentTree_isTree hT hru
          have hdu_ge : 2 ≤ T.degree u := by
            rw [← card_neighborFinset_eq_degree]
            have hpair : ({r, z} : Finset V) ⊆ T.neighborFinset u := by
              intro x hx
              rcases Finset.mem_insert.mp hx with hx_eq | hx'
              · exact hx_eq ▸ (T.mem_neighborFinset u r).mpr hru.symm
              · exact (T.mem_neighborFinset u x).mpr ((Finset.mem_singleton.mp hx') ▸ huz)
            have hcard := Finset.card_le_card hpair
            rw [Finset.card_pair hzr.symm] at hcard
            exact hcard
          have hn1 : (T.neighborSet r).ncard = T.degree r :=
            (congrArg Set.ncard (T.coe_neighborFinset r).symm).trans
              ((Set.ncard_coe_finset _).trans (T.card_neighborFinset_eq_degree r))
          have hn2 : ((reparentTree T r u).neighborSet r).ncard =
              (reparentTree T r u).degree r :=
            (congrArg Set.ncard ((reparentTree T r u).coe_neighborFinset r).symm).trans
              ((Set.ncard_coe_finset _).trans
                ((reparentTree T r u).card_neighborFinset_eq_degree r))
          have hdeg_T' := degree_reparentTree_center hT hru
          have hk' : Fintype.card V - 1 - ((reparentTree T r u).neighborSet r).ncard ≤ k := by
            omega
          exact (ih (reparentTree T r u) hT'_le hT'_tree hk').trans
            (treeCycleIntersections_reparentTree_le hT hru hadj_r)

/-- **Chen–Chao Star Optimality Theorem**: for any star spanning tree `Ts ≤ G` and any spanning tree
`T ≤ G` on a finite vertex set, `treeCycleIntersections G Ts ≤ treeCycleIntersections G T`. -/
theorem treeCycleIntersections_le_of_isStar [Finite V] {G Ts T : SimpleGraph V}
    (hTsG : Ts ≤ G) (hTs : Ts.IsStar) (hTG : T ≤ G) (hT : T.IsTree) :
    treeCycleIntersections G Ts ≤ treeCycleIntersections G T := by
  obtain ⟨r, rfl⟩ := IsStar.exists_eq_starGraph hTs
  exact treeCycleIntersections_starGraph_le (starGraph_le_iff.mp hTsG) hTG hT

/-- Every star spanning tree `Ts ≤ G` of a finite simple graph `G` is an MSTCI solution of `G`. -/
theorem isMSTCISolution_of_isStar [Finite V] {G Ts : SimpleGraph V}
    (hTsG : Ts ≤ G) (hTs : Ts.IsStar) : IsMSTCISolution G Ts :=
  ⟨hTsG, hTs.isTree, fun _ hT'G hT' ↦ treeCycleIntersections_le_of_isStar hTsG hTs hT'G hT'⟩

/-- Every centered star spanning tree `starGraph r ≤ G` (for `hr : G.IsUniversal r`) on a finite
vertex set is an MSTCI solution of `G`. -/
theorem IsUniversal.isMSTCISolution_starGraph [Finite V] {G : SimpleGraph V} {r : V}
    (hr : G.IsUniversal r) : IsMSTCISolution G (starGraph r) :=
  isMSTCISolution_of_isStar (starGraph_le_iff.mpr hr) (starGraph_isStar r)

/-- **Dubinsky–Massri–Taubin Closed MSTCI Formula**: if `r` is a universal vertex of a finite simple
graph `G`, then `mstciNumber G = ∑ w ∈ Finset.univ.erase r, (G.degree w - 1).choose 2`. -/
theorem IsUniversal.mstciNumber_eq_sum_choose [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : V} (hr : G.IsUniversal r) :
    mstciNumber G = ∑ w ∈ Finset.univ.erase r, (G.degree w - 1).choose 2 := by
  rw [← (IsUniversal.isMSTCISolution_starGraph hr).treeCycleIntersections_eq_mstciNumber,
    treeCycleIntersections_starGraph hr]

end SubtreeReparenting

end PaperLib.SimpleGraph

end
