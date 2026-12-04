module

public import PaperLib.Combinatorics.SimpleGraph.LcaClosure
public import PaperLib.Combinatorics.SimpleGraph.TriviallyPerfect.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Universal Clique Decompositions and Order Bounds for Trivially Perfect Graphs

This module develops universal clique decompositions (`PaperLib.SimpleGraph.TreeUCD`,
`PaperLib.SimpleGraph.ForestUCD`) of trivially perfect graphs following Drange, Fomin, Pilipczuk,
and Villanger (2015) under standard Lean axioms:

1. **Universal cliques and rooted-tree / rooted-forest UCDs**: `universalClique`, `TreeUCD`,
   `ForestUCD`, and decomposition isomorphisms `TreeUCD.Iso`, `ForestUCD.Iso`.
2. **Structural properties and critical-clique correspondence**: ancestor comparability iff
   adjacency (`TreeUCD.adj_iff`, `ForestUCD.adj_iff`), minimum binary branching at non-leaves
   (`TreeUCD.exists_two_children_of_nonempty`, `ForestUCD.exists_two_children_of_nonempty`),
   bijection between bags and critical cliques (`TreeUCD.isCriticalClique_bag`,
   `ForestUCD.isCriticalClique_bag`, `ForestUCD.bagEquivCriticalCliques`), and canonical
   uniqueness up to unique isomorphism (`TreeUCD.nonempty_unique_iso`,
   `ForestUCD.nonempty_unique_iso`).
3. **Existence Equivalence and Order Bound**: `nonempty_treeUCD_iff`,
   `nonempty_forestUCD_iff_isTriviallyPerfect`, leaf-count identity for `G.indepNum`
   (`ForestUCD.card_leaves_eq_indepNum`), critical-clique count bound
   `ForestUCD.card_node_le_two_mul_indepNum`, and the vertex order bound
   `IsTriviallyPerfect.card_le_two_mul_indepNum_mul`.

## Main definitions

* `PaperLib.SimpleGraph.universalClique`, `PaperLib.SimpleGraph.TreeUCD`,
  `PaperLib.SimpleGraph.TreeUCD.Iso`, `PaperLib.SimpleGraph.ForestUCD`,
  `PaperLib.SimpleGraph.ForestUCD.Iso`

## Main results

* `PaperLib.SimpleGraph.TreeUCD.adj_iff`,
  `PaperLib.SimpleGraph.TreeUCD.exists_two_children_of_nonempty`,
  `PaperLib.SimpleGraph.TreeUCD.isCriticalClique_bag`,
  `PaperLib.SimpleGraph.TreeUCD.nonempty_unique_iso`
* `PaperLib.SimpleGraph.ForestUCD.adj_iff`,
  `PaperLib.SimpleGraph.ForestUCD.isCriticalClique_bag`,
  `PaperLib.SimpleGraph.ForestUCD.nonempty_unique_iso`
* `PaperLib.SimpleGraph.nonempty_treeUCD_iff`,
  `PaperLib.SimpleGraph.nonempty_forestUCD_iff_isTriviallyPerfect`
* `PaperLib.SimpleGraph.ForestUCD.card_leaves_eq_indepNum`,
  `PaperLib.SimpleGraph.IsTriviallyPerfect.card_le_two_mul_indepNum_mul`

## References

* P. G. Drange, F. V. Fomin, M. Pilipczuk, and Y. Villanger, *Exploring the subexponential
  complexity of completion problems*, ACM Trans. Computation Theory **7** (2015), Art. 14, 1–38,
  `doi:10.1145/2799640`.
* M. Dumas and A. Perez, *An O(k^7) vertex-kernel for Trivially Perfect Editing*, Parameterized
  and Exact Computation (IPEC 2018), LIPIcs **115**, 16:1–16:14,
  `doi:10.4230/LIPIcs.IPEC.2018.16`.
-/

public section

open Function SimpleGraph

universe u

namespace PaperLib.SimpleGraph

/-! ### 1. Universal clique and treeposet comparability helper -/

section UniversalClique
variable {V : Type*} (G : SimpleGraph V)

/-- The *universal clique* of `G`: the set of all universal vertices of `G`. -/
def universalClique : Set V := {v : V | G.IsUniversal v}

/-- Membership in `universalClique G` is `G.IsUniversal`. -/
theorem mem_universalClique_iff {v : V} : v ∈ universalClique G ↔ G.IsUniversal v := Iff.rfl

/-- The universal clique of `G` is a clique. -/
theorem isClique_universalClique : G.IsClique (universalClique G) :=
  fun _ hu _ _ hne ↦ hu hne

/-- The universal clique of `G` is a module. -/
theorem isModule_universalClique : G.IsModule (universalClique G) := fun x hx a b ha hb ↦ by
  have hxa : x ≠ a := fun h ↦ hx (h ▸ ha)
  have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
  simp [(ha hxa.symm).symm, (hb hxb.symm).symm]

/-- Any universal vertex has closed neighborhood `Set.univ`. -/
theorem closedNeighborhood_eq_univ_iff {v : V} :
    insert v (G.neighborSet v) = Set.univ ↔ G.IsUniversal v := by
  simp only [Set.eq_univ_iff_forall, Set.mem_insert_iff, mem_neighborSet, IsUniversal]
  exact ⟨fun h w hne ↦ (h w).resolve_left hne.symm,
    fun h w ↦ (eq_or_ne w v).imp_right fun hne ↦ h hne.symm⟩

/-- When nonempty, `universalClique G` is a critical clique of `G`. -/
theorem isCriticalClique_universalClique_of_nonempty (h : (universalClique G).Nonempty) :
    IsCriticalClique G (universalClique G) := by
  obtain ⟨u, hu⟩ := h
  rw [isCriticalClique_iff_exists_eq_twinClass]
  refine ⟨u, ?_⟩
  ext v
  rw [mem_universalClique_iff, Set.mem_ofPred_eq, areClosedTwins_iff,
    (closedNeighborhood_eq_univ_iff G).mpr hu, eq_comm, closedNeighborhood_eq_univ_iff G]

end UniversalClique

private lemma isTriviallyPerfect_of_treeLinear_comparability {V Q : Type*} {G : SimpleGraph V}
    (f : V → Q) (leQ : Q → Q → Prop)
    (htrans : ∀ ⦃x y z⦄, leQ x y → leQ y z → leQ x z)
    (hlin : ∀ ⦃x y z⦄, leQ x z → leQ y z → leQ x y ∨ leQ y x)
    (hadj : ∀ {u v : V}, u ≠ v → (G.Adj u v ↔ leQ (f u) (f v) ∨ leQ (f v) (f u))) :
    IsTriviallyPerfect G := by
  rw [isTriviallyPerfect_iff_forall_four]
  have hstep : ∀ {p q r : V}, p ≠ r → leQ (f p) (f q) → G.Adj q r → G.Adj p r :=
    fun {p q r} hpr hpq hqr ↦ (hadj hpr).mpr <|
      ((hadj hqr.ne).mp hqr).elim (fun hqr' ↦ .inl (htrans hpq hqr'))
        (fun hrq ↦ hlin hpq hrq)
  refine ⟨fun a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩ ↦ ?_,
    fun a b c d ⟨hac, hbd, hab, hbc, _, hda, hnac, hnbd⟩ ↦ ?_⟩
  · have hac : a ≠ c := fun h ↦ hnad (h ▸ hcd)
    have hbd : b ≠ d := fun h ↦ hnad (h ▸ hab)
    rcases (hadj hbc.ne).mp hbc with hbc_le | hcb_le
    · exact hnbd (hstep hbd hbc_le hcd)
    · exact hnac (hstep hac.symm hcb_le hab.symm).symm
  · rcases (hadj hab.ne).mp hab with hab_le | hba_le
    · exact hnac (hstep hac hab_le hbc)
    · exact hnbd (hstep hbd hba_le hda.symm)

/-! ### 2. Tree Universal Clique Decompositions (connected nonempty graphs) -/

section TreeUCD

/-- A *tree universal clique decomposition* (`TreeUCD`) of a simple graph `G : SimpleGraph V`
consists of a rooted tree `(tree, root)` on `Node` and a partition `bag : Node → Set V` of `V` into
nonempty bags such that adjacent vertices lie in ancestor-comparable bags and every bag `bag t` is
the set of universal vertices of the induced subgraph on `⋃ s ∈ isTree.sector root t, bag s`. -/
structure TreeUCD {V : Type u} (G : SimpleGraph V) : Type (u + 1) where
  /-- Decomposition tree node type. -/
  Node : Type u
  /-- Decomposition tree graph. -/
  tree : SimpleGraph Node
  /-- Proof that `tree` is a tree. -/
  isTree : tree.IsTree
  /-- Root node of `tree`. -/
  root : Node
  /-- Vertex bag associated with each tree node. -/
  bag : Node → Set V
  /-- Every bag is nonempty. -/
  bag_nonempty : ∀ t : Node, (bag t).Nonempty
  /-- Distinct nodes have disjoint bags. -/
  bag_disjoint : Pairwise (Disjoint on bag)
  /-- The bags cover `V`. -/
  iUnion_bag : (⋃ t : Node, bag t) = Set.univ
  /-- Adjacent vertices of `G` belong to ancestor-comparable bags. -/
  comparable_of_adj : ∀ {s t : Node} {u v : V}, u ∈ bag s → v ∈ bag t → G.Adj u v →
    isTree.IsAncestor root s t ∨ isTree.IsAncestor root t s
  /-- Each `bag t` equals the universal clique of the subgraph induced on the subtree at `t`. -/
  bag_eq_universal : ∀ t : Node,
    bag t = {u ∈ ⋃ s ∈ isTree.sector root t, bag s |
      ∀ v ∈ ⋃ s ∈ isTree.sector root t, bag s, v ≠ u → G.Adj u v}

namespace TreeUCD
variable {V : Type u} {G : SimpleGraph V} (D : TreeUCD G)

/-- The union of bags in the rooted subtree (`sector`) below `t`. -/
def subtreeVerts (t : D.Node) : Set V := ⋃ s ∈ D.isTree.sector D.root t, D.bag s

/-- Membership characterization for `D.subtreeVerts t`. -/
theorem mem_subtreeVerts_iff {t : D.Node} {v : V} :
    v ∈ D.subtreeVerts t ↔ ∃ s : D.Node, D.isTree.IsAncestor D.root t s ∧ v ∈ D.bag s := by
  simp [subtreeVerts]

/-- At `D.root`, `D.subtreeVerts D.root = Set.univ`. -/
@[simp] theorem subtreeVerts_root : D.subtreeVerts D.root = Set.univ := by
  simp [subtreeVerts, D.iUnion_bag]

/-- Every bag `D.bag t` is contained in `D.subtreeVerts t`. -/
theorem bag_subset_subtreeVerts (t : D.Node) : D.bag t ⊆ D.subtreeVerts t :=
  fun _ hu ↦ D.mem_subtreeVerts_iff.mpr ⟨t, D.isTree.isAncestor_refl D.root t, hu⟩

/-- Universal-vertex characterization of `u ∈ D.bag t` inside `D.subtreeVerts t`. -/
theorem mem_bag_iff_universal {t : D.Node} {u : V} :
    u ∈ D.bag t ↔ u ∈ D.subtreeVerts t ∧ ∀ v ∈ D.subtreeVerts t, v ≠ u → G.Adj u v := by
  conv_lhs => rw [D.bag_eq_universal t]
  rfl

/-- At `D.root`, `D.bag D.root = universalClique G`. -/
theorem bag_root_eq_universalClique : D.bag D.root = universalClique G := by
  ext u
  rw [D.mem_bag_iff_universal, D.subtreeVerts_root, mem_universalClique_iff, IsUniversal]
  simp [eq_comm]

/-- Every vertex `v : V` belongs to a unique bag `D.bag t`. -/
theorem existsUnique_bag_mem (v : V) : ∃! t : D.Node, v ∈ D.bag t := by
  have hv : v ∈ ⋃ t : D.Node, D.bag t := D.iUnion_bag.symm ▸ Set.mem_univ v
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hv
  exact ⟨t, ht, fun s hs ↦ by
    by_contra hne; exact Set.disjoint_left.mp (D.bag_disjoint hne) hs ht⟩

/-- The unique tree node whose bag contains `v`. -/
noncomputable def nodeOf (v : V) : D.Node := Classical.choose (D.existsUnique_bag_mem v)

/-- Every vertex `v` belongs to `D.bag (D.nodeOf v)`. -/
@[simp] theorem mem_bag_nodeOf (v : V) : v ∈ D.bag (D.nodeOf v) :=
  (Classical.choose_spec (D.existsUnique_bag_mem v)).1

/-- Characterization of `D.nodeOf v = t`. -/
theorem nodeOf_eq_iff {v : V} {t : D.Node} : D.nodeOf v = t ↔ v ∈ D.bag t :=
  ⟨fun h ↦ h ▸ D.mem_bag_nodeOf v,
    fun h ↦ ((Classical.choose_spec (D.existsUnique_bag_mem v)).2 t h).symm⟩

/-- Finiteness of `V` transfers to `D.Node`. -/
instance instFiniteNode [Finite V] : Finite D.Node := by
  let rep (t : D.Node) : V := Classical.choose (D.bag_nonempty t)
  have hrep : ∀ t, rep t ∈ D.bag t := fun t ↦ Classical.choose_spec (D.bag_nonempty t)
  refine Finite.of_injective rep fun s t (h : rep s = rep t) ↦ ?_
  have ht : rep s ∈ D.bag t := by rw [h]; exact hrep t
  exact (D.nodeOf_eq_iff.mpr (hrep s)).symm.trans (D.nodeOf_eq_iff.mpr ht)

/-- Distinct vertices `u ∈ D.bag s` and `v ∈ D.bag t` are adjacent iff `s` and `t` are
ancestor-comparable in `(D.tree, D.root)`. -/
theorem adj_iff {s t : D.Node} {u v : V} (hu : u ∈ D.bag s) (hv : v ∈ D.bag t) (hne : u ≠ v) :
    G.Adj u v ↔ D.isTree.IsAncestor D.root s t ∨ D.isTree.IsAncestor D.root t s := by
  refine ⟨D.comparable_of_adj hu hv, fun h ↦ ?_⟩
  rcases h with hst | hts
  · exact (D.mem_bag_iff_universal.mp hu).2 v (D.mem_subtreeVerts_iff.mpr ⟨t, hst, hv⟩) hne.symm
  · exact ((D.mem_bag_iff_universal.mp hv).2 u (D.mem_subtreeVerts_iff.mpr ⟨s, hts, hu⟩) hne).symm

/-- Every bag of `D` is a clique of `G`. -/
theorem isClique_bag (t : D.Node) : G.IsClique (D.bag t) :=
  fun _ hu _ hv hne ↦ (D.adj_iff hu hv hne).mpr (.inl (D.isTree.isAncestor_refl D.root t))

/-- Every bag of `D` is a module of `G`. -/
theorem isModule_bag (t : D.Node) : G.IsModule (D.bag t) := fun x hx a b ha hb ↦ by
  have hxa : x ≠ a := fun h ↦ hx (h ▸ ha)
  have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
  rw [D.adj_iff (D.mem_bag_nodeOf x) ha hxa, D.adj_iff (D.mem_bag_nodeOf x) hb hxb]

/-- Every subtree vertex set `D.subtreeVerts t` is a module of `G`. -/
theorem isModule_subtreeVerts (t : D.Node) : G.IsModule (D.subtreeVerts t) :=
    fun x hx a b ha hb ↦ by
  have hxa : x ≠ a := fun h ↦ hx (h ▸ ha)
  have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
  obtain ⟨sa, hsa, ha_mem⟩ := D.mem_subtreeVerts_iff.mp ha
  obtain ⟨sb, hsb, hb_mem⟩ := D.mem_subtreeVerts_iff.mp hb
  have hnt : ¬ D.isTree.IsAncestor D.root t (D.nodeOf x) :=
    fun h ↦ hx (D.mem_subtreeVerts_iff.mpr ⟨D.nodeOf x, h, D.mem_bag_nodeOf x⟩)
  rw [D.adj_iff (D.mem_bag_nodeOf x) ha_mem hxa, D.adj_iff (D.mem_bag_nodeOf x) hb_mem hxb]
  have h1 : D.isTree.IsAncestor D.root (D.nodeOf x) sa ∨
      D.isTree.IsAncestor D.root sa (D.nodeOf x) ↔
      D.isTree.IsAncestor D.root (D.nodeOf x) t :=
    ⟨fun h ↦ h.elim (fun hxs ↦ (isAncestor_linear_of_isAncestor D.isTree hxs hsa).resolve_right hnt)
        (fun hsx ↦ (hnt (D.isTree.isAncestor_trans hsa hsx)).elim),
      fun hxt ↦ .inl (D.isTree.isAncestor_trans hxt hsa)⟩
  have h2 : D.isTree.IsAncestor D.root (D.nodeOf x) sb ∨
      D.isTree.IsAncestor D.root sb (D.nodeOf x) ↔
      D.isTree.IsAncestor D.root (D.nodeOf x) t :=
    ⟨fun h ↦ h.elim (fun hxs ↦ (isAncestor_linear_of_isAncestor D.isTree hxs hsb).resolve_right hnt)
        (fun hsx ↦ (hnt (D.isTree.isAncestor_trans hsb hsx)).elim),
      fun hxt ↦ .inl (D.isTree.isAncestor_trans hxt hsb)⟩
  exact h1.trans h2.symm

/-- Every graph admitting a `TreeUCD` is nonempty and connected. -/
theorem connected (D : TreeUCD G) : G.Connected := by
  obtain ⟨u₀, hu₀⟩ := D.bag_nonempty D.root
  have huniv : G.IsUniversal u₀ := by
    rw [← mem_universalClique_iff, ← D.bag_root_eq_universalClique]; exact hu₀
  exact
    { preconnected := fun x y ↦ by
        have hxu : G.Reachable u₀ x :=
          (eq_or_ne x u₀).elim (fun h ↦ h ▸ .rfl) (fun h ↦ (huniv h.symm).reachable)
        have hyu : G.Reachable u₀ y :=
          (eq_or_ne y u₀).elim (fun h ↦ h ▸ .rfl) (fun h ↦ (huniv h.symm).reachable)
        exact hxu.symm.trans hyu
      nonempty := ⟨u₀⟩ }

/-- Every graph admitting a `TreeUCD` is trivially perfect. -/
theorem isTriviallyPerfect (D : TreeUCD G) : IsTriviallyPerfect G :=
  isTriviallyPerfect_of_treeLinear_comparability D.nodeOf (D.isTree.IsAncestor D.root)
    (fun _ _ _ ↦ D.isTree.isAncestor_trans)
    (fun _ _ _ ↦ isAncestor_linear_of_isAncestor D.isTree)
    (fun hne ↦ D.adj_iff (D.mem_bag_nodeOf _) (D.mem_bag_nodeOf _) hne)

/-- Every non-leaf node `t` in a `TreeUCD` has at least two distinct children. -/
theorem exists_two_children_of_nonempty {t : D.Node}
    (hne : (D.isTree.children D.root t).Nonempty) :
    ∃ c₁ ∈ D.isTree.children D.root t, ∃ c₂ ∈ D.isTree.children D.root t, c₁ ≠ c₂ := by
  obtain ⟨c, hc⟩ := hne
  by_contra! hall
  obtain ⟨v, hv⟩ := D.bag_nonempty c
  have hv_sub : v ∈ D.subtreeVerts t :=
    D.mem_subtreeVerts_iff.mpr ⟨c, hc.isAncestor, hv⟩
  have hv_bag : v ∈ D.bag t := D.mem_bag_iff_universal.mpr ⟨hv_sub, fun w hw hne_wv ↦ by
    obtain ⟨s, hts, hw_s⟩ := D.mem_subtreeVerts_iff.mp hw
    by_cases hst : s = t
    · subst hst; exact (D.adj_iff hv hw_s hne_wv.symm).mpr (.inr hc.isAncestor)
    · obtain ⟨c', ⟨hc't, hsc'⟩, -⟩ :=
        D.isTree.mem_sector_ne_iff_existsUnique_child.mp ⟨hts, hst⟩
      have hc'_eq : c' = c := (hall c hc c' hc't).symm
      subst hc'_eq
      exact (D.adj_iff hv hw_s hne_wv.symm).mpr (.inl hsc')⟩
  exact Set.disjoint_left.mp (D.bag_disjoint hc.ne.symm) hv hv_bag

/-- Cardinality form of minimum binary branching at non-leaves on finite graphs. -/
theorem two_le_ncard_children [Finite V] {t : D.Node}
    (hne : (D.isTree.children D.root t).Nonempty) :
    2 ≤ (D.isTree.children D.root t).ncard := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hne₁₂⟩ := D.exists_two_children_of_nonempty hne
  have hsub : ({c₁, c₂} : Set D.Node) ⊆ D.isTree.children D.root t := by
    intro x hx; rcases hx with rfl | rfl <;> assumption
  exact (Set.ncard_pair hne₁₂).symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- Ancestor relation in `(D.tree, D.root)` is characterized by reverse closed-neighborhood
inclusion in `G`. -/
theorem isAncestor_iff_closedNeighborhood_subset {s t : D.Node} {u v : V}
    (hu : u ∈ D.bag s) (hv : v ∈ D.bag t) :
    D.isTree.IsAncestor D.root s t ↔
      insert v (G.neighborSet v) ⊆ insert u (G.neighborSet u) := by
  refine ⟨fun hst w hw ↦ ?_, fun hsub ↦ ?_⟩
  · by_cases hwu : w = u; · subst hwu; exact Set.mem_insert _ _
    have hcomp_t : D.isTree.IsAncestor D.root (D.nodeOf w) t ∨
        D.isTree.IsAncestor D.root t (D.nodeOf w) := by
      rcases hw with rfl | hvw
      · rw [D.nodeOf_eq_iff.mpr hv]; exact .inl (D.isTree.isAncestor_refl D.root t)
      · exact (D.adj_iff (D.mem_bag_nodeOf w) hv (fun h ↦ hvw.ne h.symm)).mp hvw.symm
    refine Set.mem_insert_iff.mpr (.inr ((D.adj_iff hu (D.mem_bag_nodeOf w) (Ne.symm hwu)).mpr ?_))
    rcases hcomp_t with hwt | htw
    · exact isAncestor_linear_of_isAncestor D.isTree hst hwt
    · exact .inl (D.isTree.isAncestor_trans hst htw)
  · have hcomp : D.isTree.IsAncestor D.root s t ∨ D.isTree.IsAncestor D.root t s := by
      by_cases hvu : v = u
      · subst hvu; rw [← D.nodeOf_eq_iff.mpr hu, ← D.nodeOf_eq_iff.mpr hv]
        exact .inl (D.isTree.isAncestor_refl D.root _)
      · have huv : G.Adj u v := (hsub (Set.mem_insert v _)).resolve_left hvu
        exact (D.adj_iff hu hv (Ne.symm hvu)).mp huv
    rcases hcomp with hst | hts; · exact hst
    by_cases hst_eq : s = t; · subst hst_eq; exact hts
    obtain ⟨c₁, ⟨hc₁, hsc₁⟩, -⟩ :=
      D.isTree.mem_sector_ne_iff_existsUnique_child.mp ⟨hts, hst_eq⟩
    obtain ⟨c₂, hc₂, c₃, hc₃_mem, hne₂₃⟩ := D.exists_two_children_of_nonempty ⟨c₁, hc₁⟩
    obtain ⟨c', hc'_child, hc'_ne⟩ : ∃ c', D.isTree.IsChild D.root t c' ∧ c' ≠ c₁ := by
      by_cases h : c₂ = c₁
      · exact ⟨c₃, hc₃_mem, fun h3 ↦ hne₂₃ (h.trans h3.symm)⟩
      · exact ⟨c₂, hc₂, h⟩
    obtain ⟨w, hw⟩ := D.bag_nonempty c'
    have hvw_ne : v ≠ w := fun h ↦ by
      rw [h] at hv; exact Set.disjoint_left.mp (D.bag_disjoint hc'_child.ne) hv hw
    have hvw : G.Adj v w := (D.adj_iff hv hw hvw_ne).mpr (.inl hc'_child.isAncestor)
    have hwu_mem := hsub (Set.mem_insert_of_mem v hvw)
    have hwu_ne : w ≠ u := fun h ↦
      Set.disjoint_left.mp (D.isTree.disjoint_sector_of_isChild_ne hc'_child hc₁ hc'_ne)
        (D.isTree.self_mem_sector D.root c')
        (by rw [← D.nodeOf_eq_iff.mpr hw, h, D.nodeOf_eq_iff.mpr hu]; exact hsc₁)
    rcases (D.adj_iff hu hw (Ne.symm hwu_ne)).mp (hwu_mem.resolve_left hwu_ne) with hsc' | hc's
    · exact (Set.disjoint_left.mp (D.isTree.disjoint_sector_of_isChild_ne hc₁ hc'_child hc'_ne.symm)
        (D.isTree.isAncestor_trans hsc₁ hsc') (D.isTree.self_mem_sector D.root c')).elim
    · exact (Set.disjoint_left.mp (D.isTree.disjoint_sector_of_isChild_ne hc₁ hc'_child hc'_ne.symm)
        hsc₁ hc's).elim

/-- Every bag of `D` is a critical clique of `G`. -/
theorem isCriticalClique_bag (t : D.Node) : IsCriticalClique G (D.bag t) := by
  obtain ⟨u, hu⟩ := D.bag_nonempty t
  rw [isCriticalClique_iff_exists_eq_twinClass]
  refine ⟨u, Set.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)⟩
  · rw [Set.mem_ofPred_eq, areClosedTwins_iff]
    exact Set.Subset.antisymm
      ((D.isAncestor_iff_closedNeighborhood_subset hv hu).mp (D.isTree.isAncestor_refl D.root t))
      ((D.isAncestor_iff_closedNeighborhood_subset hu hv).mp (D.isTree.isAncestor_refl D.root t))
  · have hv_eq : insert u (G.neighborSet u) = insert v (G.neighborSet v) :=
      areClosedTwins_iff.mp hv
    have h1 :=
      (D.isAncestor_iff_closedNeighborhood_subset hu (D.mem_bag_nodeOf v)).mpr hv_eq.symm.subset
    have h2 :=
      (D.isAncestor_iff_closedNeighborhood_subset (D.mem_bag_nodeOf v) hu).mpr hv_eq.subset
    have heq : t = D.nodeOf v := D.isTree.isAncestor_antisymm h1 h2
    rw [heq]
    exact D.mem_bag_nodeOf v

/-- Canonical bijection between `D.Node` and the critical cliques of `G`. -/
noncomputable def bagEquivCriticalCliques : D.Node ≃ {K : Set V // IsCriticalClique G K} where
  toFun t := ⟨D.bag t, D.isCriticalClique_bag t⟩
  invFun K := D.nodeOf (Classical.choose K.2.nonempty)
  left_inv t := by
    have hu := Classical.choose_spec (D.isCriticalClique_bag t).nonempty
    exact D.nodeOf_eq_iff.mpr hu
  right_inv K := by
    ext v
    have hu := Classical.choose_spec K.2.nonempty
    have heq := (D.isCriticalClique_bag (D.nodeOf (Classical.choose K.2.nonempty))).eq_of_mem K.2
      (D.mem_bag_nodeOf _) hu
    simp [heq]

/-- Isomorphism between two `TreeUCD`s of `G`: a rooted-tree isomorphism preserving all bags. -/
@[ext]
structure Iso (D₁ D₂ : TreeUCD G) where
  /-- Underlying tree graph isomorphism. -/
  equiv : D₁.tree ≃g D₂.tree
  /-- Preservation of the root node. -/
  map_root : equiv D₁.root = D₂.root
  /-- Preservation of every bag. -/
  map_bag : ∀ t : D₁.Node, D₂.bag (equiv t) = D₁.bag t

private lemma isChild_iff_cover {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (o s t : W) :
    hT.IsChild o s t ↔ hT.IsAncestor o s t ∧ s ≠ t ∧
      ∀ w : W, hT.IsAncestor o s w → hT.IsAncestor o w t → w = s ∨ w = t := by
  refine ⟨fun h ↦ ⟨h.isAncestor, h.ne, fun w hsw hwt ↦ ?_⟩, fun ⟨hst, hne, hcov⟩ ↦ ?_⟩
  · have h1 := hT.vertexLength_le_of_isAncestor hsw
    have h2 := hT.vertexLength_le_of_isAncestor hwt
    have h3 := h.vertexLength_eq
    by_cases hlen : T.vertexLength o w = T.vertexLength o s
    · exact .inl (eq_of_isAncestor_of_vertexLength_eq hT hwt h.isAncestor hlen)
    · exact .inr (eq_of_isAncestor_of_vertexLength_eq hT hwt (hT.isAncestor_refl o t) (by omega))
  · have ht_ne : t ≠ o := fun h ↦ hne (h ▸ (hT.isAncestor_root_iff.mp (h ▸ hst)))
    have hp := hT.isChild_treeParent ht_ne
    have hlt := hT.vertexLength_lt_of_isAncestor_ne hst hne
    have hplen := hp.vertexLength_eq
    have hsp : hT.IsAncestor o s (hT.treeParent o t) :=
      isAncestor_of_isAncestor_of_vertexLength_le hT hst hp.isAncestor (by omega)
    rcases hcov (hT.treeParent o t) hsp hp.isAncestor with hps | hpt
    · exact hps ▸ hp
    · exact (hp.ne hpt).elim

/-- Any two `TreeUCD`s of `G` admit a unique bag-preserving rooted-tree isomorphism. -/
theorem nonempty_unique_iso (D₁ D₂ : TreeUCD G) :
    ∃! _ : Iso D₁ D₂, True := by
  let e : D₁.Node ≃ D₂.Node := D₁.bagEquivCriticalCliques.trans D₂.bagEquivCriticalCliques.symm
  have he_bag : ∀ t : D₁.Node, D₂.bag (e t) = D₁.bag t := fun t ↦ by
    have h := D₂.bagEquivCriticalCliques.apply_symm_apply (D₁.bagEquivCriticalCliques t)
    exact congrArg Subtype.val h
  have he_anc : ∀ s t : D₁.Node,
      D₂.isTree.IsAncestor D₂.root (e s) (e t) ↔ D₁.isTree.IsAncestor D₁.root s t := fun s t ↦ by
    obtain ⟨u, hu⟩ := D₁.bag_nonempty s; obtain ⟨v, hv⟩ := D₁.bag_nonempty t
    rw [D₂.isAncestor_iff_closedNeighborhood_subset (by rwa [he_bag]) (by rwa [he_bag]),
      D₁.isAncestor_iff_closedNeighborhood_subset hu hv]
  have he_root : e D₁.root = D₂.root := by
    apply D₂.bagEquivCriticalCliques.injective
    exact Subtype.ext (by
      dsimp [bagEquivCriticalCliques]
      rw [he_bag, D₁.bag_root_eq_universalClique, D₂.bag_root_eq_universalClique])
  have he_child : ∀ s t : D₁.Node,
      D₂.isTree.IsChild D₂.root (e s) (e t) ↔ D₁.isTree.IsChild D₁.root s t := fun s t ↦ by
    rw [isChild_iff_cover D₂.isTree, isChild_iff_cover D₁.isTree, he_anc, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h w hsw hwt ↦ ?_, fun h w' hsw' hwt' ↦ ?_⟩
    · simpa [e.injective.eq_iff] using h (e w) ((he_anc s w).mpr hsw) ((he_anc w t).mpr hwt)
    · obtain ⟨w, rfl⟩ := e.surjective w'
      simpa [e.injective.eq_iff] using h w ((he_anc s w).mp hsw') ((he_anc w t).mp hwt')
  let φ : Iso D₁ D₂ :=
    { equiv :=
        { toEquiv := e
          map_rel_iff' := fun {s t} ↦ by
            rw [D₂.isTree.adj_iff_isChild_or_isChild (o := D₂.root),
              D₁.isTree.adj_iff_isChild_or_isChild (o := D₁.root), he_child, he_child] }
      map_root := he_root
      map_bag := he_bag }
  refine ⟨φ, trivial, fun ψ _ ↦ Iso.ext (RelIso.ext fun t ↦ ?_)⟩
  apply D₂.bagEquivCriticalCliques.injective
  exact Subtype.ext ((ψ.map_bag t).trans (he_bag t).symm)

end TreeUCD
end TreeUCD

private lemma mem_supp_of_reachable {W : Type*} {H : SimpleGraph W}
    {c : H.ConnectedComponent} {x y : W} (hx : x ∈ c.supp) (hr : H.Reachable x y) :
    y ∈ c.supp :=
  (ConnectedComponent.mem_supp_iff c y).mpr
    ((ConnectedComponent.sound hr.symm).trans ((ConnectedComponent.mem_supp_iff c x).mp hx))

/-! ### 3. Forest Universal Clique Decompositions and Canonical Construction -/

section ForestUCD

/-- A *forest universal clique decomposition* (`ForestUCD`) of `G : SimpleGraph V` consists of an
acyclic graph `forest` on `Node`, one chosen root `roots c ∈ c.supp` in each connected component
`c` of `forest`, and a partition `bag : Node → Set V` into nonempty bags such that adjacent
vertices of `G` lie in ancestor-comparable bags of the same tree component and each `bag t` is the
universal clique of the induced subgraph on its component subtree. -/
structure ForestUCD {V : Type u} (G : SimpleGraph V) : Type (u + 1) where
  /-- Decomposition forest node type. -/
  Node : Type u
  /-- Decomposition forest graph. -/
  forest : SimpleGraph Node
  /-- Proof that `forest` is acyclic. -/
  isAcyclic : forest.IsAcyclic
  /-- Root selector assigning a root node to every connected component of `forest`. -/
  roots : forest.ConnectedComponent → Node
  /-- Every selected root belongs to its connected component. -/
  roots_mem : ∀ c : forest.ConnectedComponent, roots c ∈ c.supp
  /-- Vertex bag associated with each forest node. -/
  bag : Node → Set V
  /-- Every bag is nonempty. -/
  bag_nonempty : ∀ t : Node, (bag t).Nonempty
  /-- Distinct nodes have disjoint bags. -/
  bag_disjoint : Pairwise (Disjoint on bag)
  /-- The bags cover `V`. -/
  iUnion_bag : (⋃ t : Node, bag t) = Set.univ
  /-- Adjacent vertices of `G` belong to comparable bags in a common tree component of `forest`. -/
  comparable_of_adj : ∀ {s t : Node} {u v : V}, u ∈ bag s → v ∈ bag t → G.Adj u v →
    ∃ c : forest.ConnectedComponent, ∃ hs : s ∈ c.supp, ∃ ht : t ∈ c.supp,
      (isAcyclic.isTree_connectedComponent c).IsAncestor ⟨roots c, roots_mem c⟩ ⟨s, hs⟩ ⟨t, ht⟩ ∨
      (isAcyclic.isTree_connectedComponent c).IsAncestor ⟨roots c, roots_mem c⟩ ⟨t, ht⟩ ⟨s, hs⟩
  /-- Each `bag t` equals the universal clique of its component subtree vertex set. -/
  bag_eq_universal : ∀ (c : forest.ConnectedComponent) (t : c),
    bag t.1 = {u ∈ ⋃ s ∈ (isAcyclic.isTree_connectedComponent c).sector ⟨roots c, roots_mem c⟩ t,
        bag s.1 |
      ∀ v ∈ ⋃ s ∈ (isAcyclic.isTree_connectedComponent c).sector ⟨roots c, roots_mem c⟩ t,
        bag s.1, v ≠ u → G.Adj u v}

namespace ForestUCD
variable {V : Type u} {G : SimpleGraph V} (D : ForestUCD G)

/-- Componentwise ancestor relation on `D.Node`. -/
def IsForestAncestor (s t : D.Node) : Prop :=
  ∃ c : D.forest.ConnectedComponent, ∃ hs : s ∈ c.supp, ∃ ht : t ∈ c.supp,
    (D.isAcyclic.isTree_connectedComponent c).IsAncestor ⟨D.roots c, D.roots_mem c⟩ ⟨s, hs⟩ ⟨t, ht⟩

/-- Componentwise child relation on `D.Node`. -/
def IsForestChild (s t : D.Node) : Prop :=
  ∃ c : D.forest.ConnectedComponent, ∃ hs : s ∈ c.supp, ∃ ht : t ∈ c.supp,
    (D.isAcyclic.isTree_connectedComponent c).IsChild ⟨D.roots c, D.roots_mem c⟩ ⟨s, hs⟩ ⟨t, ht⟩

/-- Reflexivity of `D.IsForestAncestor`. -/
theorem isForestAncestor_refl (t : D.Node) : D.IsForestAncestor t t :=
  ⟨D.forest.connectedComponentMk t, ConnectedComponent.connectedComponentMk_mem,
    ConnectedComponent.connectedComponentMk_mem,
    (D.isAcyclic.isTree_connectedComponent _).isAncestor_refl _ _⟩

/-- Antisymmetry of `D.IsForestAncestor`. -/
theorem isForestAncestor_antisymm {s t : D.Node}
    (hst : D.IsForestAncestor s t) (hts : D.IsForestAncestor t s) : s = t := by
  obtain ⟨c₁, hs₁, ht₁, h₁⟩ := hst; obtain ⟨c₂, ht₂, hs₂, h₂⟩ := hts
  have hc : c₁ = c₂ := ConnectedComponent.eq_of_common_vertex ht₁ ht₂
  subst hc
  exact congrArg Subtype.val ((D.isAcyclic.isTree_connectedComponent c₁).isAncestor_antisymm h₁ h₂)

/-- Transitivity of `D.IsForestAncestor`. -/
theorem isForestAncestor_trans {r s t : D.Node}
    (hrs : D.IsForestAncestor r s) (hst : D.IsForestAncestor s t) : D.IsForestAncestor r t := by
  obtain ⟨c₁, hr₁, hs₁, h₁⟩ := hrs; obtain ⟨c₂, hs₂, ht₂, h₂⟩ := hst
  have hc : c₁ = c₂ := ConnectedComponent.eq_of_common_vertex hs₁ hs₂
  subst hc
  exact ⟨c₁, hr₁, ht₂, (D.isAcyclic.isTree_connectedComponent c₁).isAncestor_trans h₁ h₂⟩

/-- Tree-linearity of `D.IsForestAncestor`: two ancestors of a common node are comparable. -/
theorem isForestAncestor_linear {x y z : D.Node}
    (hxz : D.IsForestAncestor x z) (hyz : D.IsForestAncestor y z) :
    D.IsForestAncestor x y ∨ D.IsForestAncestor y x := by
  obtain ⟨c₁, hx₁, hz₁, h₁⟩ := hxz; obtain ⟨c₂, hy₂, hz₂, h₂⟩ := hyz
  have hc : c₁ = c₂ := ConnectedComponent.eq_of_common_vertex hz₁ hz₂
  subst hc
  exact (isAncestor_linear_of_isAncestor (D.isAcyclic.isTree_connectedComponent c₁) h₁ h₂).imp
    (fun h ↦ ⟨c₁, hx₁, hy₂, h⟩) (fun h ↦ ⟨c₁, hy₂, hx₁, h⟩)

private lemma ofTreeUCD_isAncestor_iff (T : TreeUCD G) (c : T.tree.ConnectedComponent)
    (hall : ∀ x : T.Node, x ∈ c.supp) (a b : c) :
    (T.isTree.isAcyclic.isTree_connectedComponent c).IsAncestor ⟨T.root, hall T.root⟩ a b ↔
      T.isTree.IsAncestor T.root a.1 b.1 := by
  let hiso : c.toSimpleGraph ≃g T.tree :=
    { toEquiv := Equiv.subtypeUnivEquiv hall, map_rel_iff' := Iff.rfl }
  let q := (T.isTree.isAcyclic.isTree_connectedComponent c).uniquePath ⟨T.root, hall T.root⟩ b
  let q' : T.tree.Walk T.root b.1 := q.map hiso.toHom
  have hq_path : q'.IsPath := by
    rw [Walk.isPath_def]; change (q.map hiso.toHom).support.Nodup; rw [Walk.support_map]
    exact ((T.isTree.isAcyclic.isTree_connectedComponent c).uniquePath_isPath
      _ b).support_nodup.map hiso.injective
  have hp : q' = T.isTree.uniquePath T.root b.1 := T.isTree.uniquePath_eq_of_isPath hq_path
  rw [IsTree.isAncestor_def, IsTree.isAncestor_def, ← hp]
  change a ∈ q.support ↔ a.1 ∈ (q.map hiso.toHom).support
  rw [Walk.support_map, List.mem_map]
  exact ⟨fun h ↦ ⟨a, h, rfl⟩, fun ⟨x, hx, hxa⟩ ↦ (Subtype.ext hxa) ▸ hx⟩

/-- Every `TreeUCD` induces a single-component `ForestUCD`. -/
noncomputable def ofTreeUCD (T : TreeUCD G) : ForestUCD G where
  Node := T.Node
  forest := T.tree
  isAcyclic := T.isTree.isAcyclic
  roots _ := T.root
  roots_mem c := by
    obtain ⟨v, hv⟩ := c.nonempty_supp
    exact mem_supp_of_reachable hv (T.isTree.connected v T.root)
  bag := T.bag
  bag_nonempty := T.bag_nonempty
  bag_disjoint := T.bag_disjoint
  iUnion_bag := T.iUnion_bag
  comparable_of_adj {s t u v} hu hv hadj := by
    let c := T.tree.connectedComponentMk T.root
    have hall : ∀ x : T.Node, x ∈ c.supp := fun x ↦
      (ConnectedComponent.mem_supp_iff c x).mpr
        (ConnectedComponent.sound (T.isTree.connected x T.root))
    exact ⟨c, hall s, hall t, (T.comparable_of_adj hu hv hadj).imp
      (fun h ↦ (ofTreeUCD_isAncestor_iff T c hall _ _).mpr h)
      (fun h ↦ (ofTreeUCD_isAncestor_iff T c hall _ _).mpr h)⟩
  bag_eq_universal c t := by
    have hall : ∀ x : T.Node, x ∈ c.supp := fun x ↦
      mem_supp_of_reachable t.2 (T.isTree.connected t.1 x)
    have hsec : (⋃ s ∈ (T.isTree.isAcyclic.isTree_connectedComponent c).sector
        ⟨T.root, hall T.root⟩ t, T.bag s.1) = ⋃ s ∈ T.isTree.sector T.root t.1, T.bag s := by
      ext v; simp only [Set.mem_iUnion, IsTree.mem_sector_iff]
      exact ⟨fun ⟨s, hs, hv⟩ ↦ ⟨s.1, (ofTreeUCD_isAncestor_iff T c hall t s).mp hs, hv⟩,
        fun ⟨s, hs, hv⟩ ↦
          ⟨⟨s, hall s⟩, (ofTreeUCD_isAncestor_iff T c hall t ⟨s, hall s⟩).mpr hs, hv⟩⟩
    rw [hsec, ← T.bag_eq_universal t.1]

/-- Subtree vertex set below `t : D.Node` inside its forest component. -/
def subtreeVerts (t : D.Node) : Set V :=
  ⋃ s ∈ {s : D.Node | D.IsForestAncestor t s}, D.bag s

/-- Membership characterization for `D.subtreeVerts t`. -/
theorem mem_subtreeVerts_iff {t : D.Node} {v : V} :
    v ∈ D.subtreeVerts t ↔ ∃ s : D.Node, D.IsForestAncestor t s ∧ v ∈ D.bag s := by
  simp [subtreeVerts]

/-- Every vertex `v : V` belongs to a unique bag `D.bag t`. -/
theorem existsUnique_bag_mem (v : V) : ∃! t : D.Node, v ∈ D.bag t := by
  have hv : v ∈ ⋃ t : D.Node, D.bag t := D.iUnion_bag.symm ▸ Set.mem_univ v
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hv
  exact ⟨t, ht, fun s hs ↦ by
    by_contra hne; exact Set.disjoint_left.mp (D.bag_disjoint hne) hs ht⟩

/-- The unique forest node whose bag contains `v`. -/
noncomputable def nodeOf (v : V) : D.Node := Classical.choose (D.existsUnique_bag_mem v)

/-- Every vertex `v` belongs to `D.bag (D.nodeOf v)`. -/
@[simp] theorem mem_bag_nodeOf (v : V) : v ∈ D.bag (D.nodeOf v) :=
  (Classical.choose_spec (D.existsUnique_bag_mem v)).1

/-- Characterization of `D.nodeOf v = t`. -/
theorem nodeOf_eq_iff {v : V} {t : D.Node} : D.nodeOf v = t ↔ v ∈ D.bag t :=
  ⟨fun h ↦ h ▸ D.mem_bag_nodeOf v,
    fun h ↦ ((Classical.choose_spec (D.existsUnique_bag_mem v)).2 t h).symm⟩

/-- Finiteness of `V` transfers to `D.Node`. -/
instance instFiniteNode [Finite V] : Finite D.Node := by
  let rep (t : D.Node) : V := Classical.choose (D.bag_nonempty t)
  have hrep : ∀ t, rep t ∈ D.bag t := fun t ↦ Classical.choose_spec (D.bag_nonempty t)
  refine Finite.of_injective rep fun s t (h : rep s = rep t) ↦ ?_
  have ht : rep s ∈ D.bag t := by rw [h]; exact hrep t
  exact (D.nodeOf_eq_iff.mpr (hrep s)).symm.trans (D.nodeOf_eq_iff.mpr ht)

private lemma subtreeVerts_eq_component_sector (c : D.forest.ConnectedComponent) (t : c) :
    D.subtreeVerts t.1 =
      ⋃ s ∈ (D.isAcyclic.isTree_connectedComponent c).sector ⟨D.roots c, D.roots_mem c⟩ t,
        D.bag s.1 := by
  ext v; simp only [subtreeVerts, Set.mem_iUnion, Set.mem_ofPred_eq, IsTree.mem_sector_iff]
  refine ⟨fun ⟨s, ⟨c', ht', hs', hanc⟩, hv⟩ ↦ ?_, fun ⟨s, hanc, hv⟩ ↦ ⟨s.1, ⟨c, t.2, s.2, hanc⟩,
    hv⟩⟩
  have hc : c' = c := ConnectedComponent.eq_of_common_vertex ht' t.2
  subst hc; exact ⟨⟨s, hs'⟩, hanc, hv⟩

/-- Universal-vertex characterization of `u ∈ D.bag t` inside `D.subtreeVerts t`. -/
theorem mem_bag_iff_universal {t : D.Node} {u : V} :
    u ∈ D.bag t ↔ u ∈ D.subtreeVerts t ∧ ∀ v ∈ D.subtreeVerts t, v ≠ u → G.Adj u v := by
  let c := D.forest.connectedComponentMk t
  have ht : t ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
  rw [D.subtreeVerts_eq_component_sector c ⟨t, ht⟩]
  conv_lhs => rw [D.bag_eq_universal c ⟨t, ht⟩]
  rfl

/-- Distinct vertices `u ∈ D.bag s` and `v ∈ D.bag t` are adjacent iff `s` and `t` are comparable
under `D.IsForestAncestor`. -/
theorem adj_iff {s t : D.Node} {u v : V} (hu : u ∈ D.bag s) (hv : v ∈ D.bag t) (hne : u ≠ v) :
    G.Adj u v ↔ D.IsForestAncestor s t ∨ D.IsForestAncestor t s := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, hs, ht, hcomp⟩ := D.comparable_of_adj hu hv hadj
    exact hcomp.imp (fun h ↦ ⟨c, hs, ht, h⟩) (fun h ↦ ⟨c, ht, hs, h⟩)
  · rcases h with hst | hts
    · exact (D.mem_bag_iff_universal.mp hu).2 v (D.mem_subtreeVerts_iff.mpr ⟨t, hst, hv⟩) hne.symm
    · exact ((D.mem_bag_iff_universal.mp hv).2 u (D.mem_subtreeVerts_iff.mpr ⟨s, hts, hu⟩) hne).symm

/-- Restricting a `ForestUCD` to any connected component `c` of `D.forest` gives a `TreeUCD` of
the induced subgraph on `⋃ t : c, D.bag t.1`. -/
noncomputable def restrictComponent (c : D.forest.ConnectedComponent) :
    TreeUCD (G.induce (⋃ t : c, D.bag t.1)) where
  Node := c
  tree := c.toSimpleGraph
  isTree := D.isAcyclic.isTree_connectedComponent c
  root := ⟨D.roots c, D.roots_mem c⟩
  bag t := Subtype.val ⁻¹' D.bag t.1
  bag_nonempty t := by
    obtain ⟨v, hv⟩ := D.bag_nonempty t.1
    exact ⟨⟨v, Set.mem_iUnion.mpr ⟨t, hv⟩⟩, hv⟩
  bag_disjoint s t hne := Set.disjoint_left.mpr fun x hxs hxt ↦
    Set.disjoint_left.mp (D.bag_disjoint (Subtype.coe_ne_coe.mpr hne)) hxs hxt
  iUnion_bag := by
    ext ⟨v, hv⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp hv
  comparable_of_adj {s t u v} hu hv hadj := by
    obtain ⟨c', hs', ht', hcomp⟩ := D.comparable_of_adj hu hv hadj
    have hc : c' = c := ConnectedComponent.eq_of_common_vertex hs' s.2
    subst hc; exact hcomp
  bag_eq_universal t := by
    ext ⟨u, hu_c⟩
    have hsec : ∀ w : ↥(⋃ s : c, D.bag s.1),
        (w ∈ ⋃ s ∈ (D.isAcyclic.isTree_connectedComponent c).sector ⟨D.roots c, D.roots_mem c⟩ t,
          (Subtype.val ⁻¹' D.bag s.1 : Set ↥(⋃ q : c, D.bag q.1))) ↔
        w.1 ∈ ⋃ s ∈ (D.isAcyclic.isTree_connectedComponent c).sector ⟨D.roots c, D.roots_mem c⟩ t,
          D.bag s.1 := fun w ↦ by simp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsec, induce_adj]
    conv_lhs => rw [D.bag_eq_universal c t]
    simp only [Set.mem_ofPred_eq]; refine and_congr_right fun _ ↦ ⟨fun h v hv hne ↦ ?_,
      fun h v hv hne ↦ ?_⟩
    · exact h v.1 hv (Subtype.coe_ne_coe.mpr hne)
    · obtain ⟨s, _, hvs⟩ := Set.mem_iUnion₂.mp hv
      exact h ⟨v, Set.mem_iUnion.mpr ⟨s, hvs⟩⟩ hv (Subtype.coe_ne_coe.mp hne)

/-- Every graph admitting a `ForestUCD` is trivially perfect. -/
theorem isTriviallyPerfect (D : ForestUCD G) : IsTriviallyPerfect G :=
  isTriviallyPerfect_of_treeLinear_comparability D.nodeOf D.IsForestAncestor
    (fun _ _ _ ↦ D.isForestAncestor_trans)
    (fun _ _ _ ↦ D.isForestAncestor_linear)
    (fun hne ↦ D.adj_iff (D.mem_bag_nodeOf _) (D.mem_bag_nodeOf _) hne)

/-- Every non-leaf node `t` in a `ForestUCD` has at least two distinct children. -/
theorem exists_two_children_of_nonempty {t : D.Node}
    (hne : ∃ s : D.Node, D.IsForestChild t s) :
    ∃ c₁ c₂ : D.Node, D.IsForestChild t c₁ ∧ D.IsForestChild t c₂ ∧ c₁ ≠ c₂ := by
  obtain ⟨s, c, ht, hs, hchild⟩ := hne
  obtain ⟨c₁, hc₁, c₂, hc₂, hne₁₂⟩ :=
    (D.restrictComponent c).exists_two_children_of_nonempty ⟨⟨s, hs⟩, hchild⟩
  exact ⟨c₁.1, c₂.1, ⟨c, ht, c₁.2, hc₁⟩, ⟨c, ht, c₂.2, hc₂⟩, Subtype.coe_ne_coe.mpr hne₁₂⟩

/-- Ancestor relation `D.IsForestAncestor s t` is characterized by reverse closed-neighborhood
inclusion in `G`. -/
theorem isForestAncestor_iff_closedNeighborhood_subset {s t : D.Node} {u v : V}
    (hu : u ∈ D.bag s) (hv : v ∈ D.bag t) :
    D.IsForestAncestor s t ↔ insert v (G.neighborSet v) ⊆ insert u (G.neighborSet u) := by
  refine ⟨fun ⟨c, hs, ht, hanc⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · let Tc := D.restrictComponent c
    have hu_c : (⟨u, Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hu⟩⟩ : ↥(⋃ q : c, D.bag q.1)) ∈
        Tc.bag ⟨s, hs⟩ := hu
    have hv_c : (⟨v, Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hv⟩⟩ : ↥(⋃ q : c, D.bag q.1)) ∈
        Tc.bag ⟨t, ht⟩ := hv
    have hsub_c := (Tc.isAncestor_iff_closedNeighborhood_subset hu_c hv_c).mp hanc
    intro w hw
    by_cases hwu : w = u; · subst hwu; exact Set.mem_insert _ _
    have hwc : w ∈ ⋃ q : c, D.bag q.1 := by
      rcases hw with rfl | hvw
      · exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hv⟩
      · obtain ⟨c', hw', ht', _⟩ := D.comparable_of_adj (D.mem_bag_nodeOf w) hv hvw.symm
        have hc : c' = c := ConnectedComponent.eq_of_common_vertex ht' ht
        subst hc; exact Set.mem_iUnion.mpr ⟨⟨D.nodeOf w, hw'⟩, D.mem_bag_nodeOf w⟩
    have hmem' : (⟨w, hwc⟩ : ↥(⋃ q : c, D.bag q.1)) ∈
        insert ⟨v, Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hv⟩⟩
          ((G.induce (⋃ q : c, D.bag q.1)).neighborSet
            ⟨v, Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hv⟩⟩) := by
      rcases hw with rfl | hvw
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ hvw
    rcases hsub_c hmem' with heq | hadj
    · have hw_eq : w = u := congrArg Subtype.val heq
      subst hw_eq; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem u hadj
  · have hsame : ∃ c : D.forest.ConnectedComponent, s ∈ c.supp ∧ t ∈ c.supp := by
      by_cases hvu : v = u
      · subst hvu; rw [← D.nodeOf_eq_iff.mpr hu, ← D.nodeOf_eq_iff.mpr hv]
        exact ⟨D.forest.connectedComponentMk _, ConnectedComponent.connectedComponentMk_mem,
          ConnectedComponent.connectedComponentMk_mem⟩
      · obtain ⟨c, hs, ht, _⟩ :=
          D.comparable_of_adj hu hv ((hsub (Set.mem_insert v _)).resolve_left hvu)
        exact ⟨c, hs, ht⟩
    obtain ⟨c, hs, ht⟩ := hsame
    let Tc := D.restrictComponent c
    have hu_c : (⟨u, Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hu⟩⟩ : ↥(⋃ q : c, D.bag q.1)) ∈
        Tc.bag ⟨s, hs⟩ := hu
    have hv_c : (⟨v, Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hv⟩⟩ : ↥(⋃ q : c, D.bag q.1)) ∈
        Tc.bag ⟨t, ht⟩ := hv
    refine ⟨c, hs, ht,
      (Tc.isAncestor_iff_closedNeighborhood_subset hu_c hv_c).mpr fun ⟨w, hwc⟩ hw ↦ ?_⟩
    have hwG : w ∈ insert v (G.neighborSet v) := by
      rcases hw with heq | hadj
      · have hw_eq : w = v := congrArg Subtype.val heq
        subst hw_eq; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem v hadj
    rcases hsub hwG with rfl | hadj
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ hadj

/-- Every bag of `D` is a critical clique of `G`. -/
theorem isCriticalClique_bag (t : D.Node) : IsCriticalClique G (D.bag t) := by
  obtain ⟨u, hu⟩ := D.bag_nonempty t
  rw [isCriticalClique_iff_exists_eq_twinClass]
  refine ⟨u, Set.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)⟩
  · rw [Set.mem_ofPred_eq, areClosedTwins_iff]
    exact Set.Subset.antisymm
      ((D.isForestAncestor_iff_closedNeighborhood_subset hv hu).mp (D.isForestAncestor_refl t))
      ((D.isForestAncestor_iff_closedNeighborhood_subset hu hv).mp (D.isForestAncestor_refl t))
  · have hv_eq : insert u (G.neighborSet u) = insert v (G.neighborSet v) :=
      areClosedTwins_iff.mp hv
    have h1 := (D.isForestAncestor_iff_closedNeighborhood_subset hu (D.mem_bag_nodeOf v)).mpr
      hv_eq.symm.subset
    have h2 := (D.isForestAncestor_iff_closedNeighborhood_subset (D.mem_bag_nodeOf v) hu).mpr
      hv_eq.subset
    have heq : t = D.nodeOf v := D.isForestAncestor_antisymm h1 h2
    rw [heq]
    exact D.mem_bag_nodeOf v

/-- Canonical bijection between `D.Node` and the critical cliques of `G`. -/
noncomputable def bagEquivCriticalCliques : D.Node ≃ {K : Set V // IsCriticalClique G K} where
  toFun t := ⟨D.bag t, D.isCriticalClique_bag t⟩
  invFun K := D.nodeOf (Classical.choose K.2.nonempty)
  left_inv t := D.nodeOf_eq_iff.mpr (Classical.choose_spec (D.isCriticalClique_bag t).nonempty)
  right_inv K := by
    ext v
    have hu := Classical.choose_spec K.2.nonempty
    have heq := (D.isCriticalClique_bag (D.nodeOf (Classical.choose K.2.nonempty))).eq_of_mem K.2
      (D.mem_bag_nodeOf _) hu
    simp [heq]

/-- Isomorphism between two `ForestUCD`s of `G`: a forest graph isomorphism preserving root sets
and all bags. -/
@[ext]
structure Iso (D₁ D₂ : ForestUCD G) where
  /-- Underlying forest graph isomorphism. -/
  equiv : D₁.forest ≃g D₂.forest
  /-- Preservation of component roots (`Set.range roots`). -/
  map_roots : Set.range (equiv ∘ D₁.roots) = Set.range D₂.roots
  /-- Preservation of every bag. -/
  map_bag : ∀ t : D₁.Node, D₂.bag (equiv t) = D₁.bag t

private lemma isForestChild_iff_cover (s t : D.Node) :
    D.IsForestChild s t ↔ D.IsForestAncestor s t ∧ s ≠ t ∧
      ∀ w : D.Node, D.IsForestAncestor s w → D.IsForestAncestor w t → w = s ∨ w = t := by
  refine ⟨fun ⟨c, hs, ht, hchild⟩ ↦ ?_, fun ⟨⟨c, hs, ht, hanc⟩, hne, hcov⟩ ↦ ?_⟩
  · obtain ⟨_, hne, hcov⟩ :=
      (TreeUCD.isChild_iff_cover (D.isAcyclic.isTree_connectedComponent c)
        ⟨D.roots c, D.roots_mem c⟩ ⟨s, hs⟩ ⟨t, ht⟩).mp hchild
    refine ⟨⟨c, hs, ht, hchild.isAncestor⟩, Subtype.coe_ne_coe.mpr hne,
      fun w ⟨c₁, hs₁, hw₁, hsw⟩ ⟨c₂, hw₂, ht₂, hwt⟩ ↦ ?_⟩
    have hc₁ : c₁ = c := ConnectedComponent.eq_of_common_vertex hs₁ hs
    have hc₂ : c₂ = c := ConnectedComponent.eq_of_common_vertex ht₂ ht
    subst hc₁ hc₂
    exact (hcov ⟨w, hw₁⟩ hsw hwt).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · refine ⟨c, hs, ht, (TreeUCD.isChild_iff_cover (D.isAcyclic.isTree_connectedComponent c)
      ⟨D.roots c, D.roots_mem c⟩ ⟨s, hs⟩ ⟨t, ht⟩).mpr ⟨hanc, Subtype.coe_ne_coe.mp hne,
      fun w hsw hwt ↦ ?_⟩⟩
    exact (hcov w.1 ⟨c, hs, w.2, hsw⟩ ⟨c, w.2, ht, hwt⟩).imp Subtype.ext Subtype.ext

private lemma forest_adj_iff_isForestChild (s t : D.Node) :
    D.forest.Adj s t ↔ D.IsForestChild s t ∨ D.IsForestChild t s := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · let c := D.forest.connectedComponentMk s
    have hs : s ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
    have ht : t ∈ c.supp := c.mem_supp_of_adj_mem_supp hs hadj
    exact (((D.isAcyclic.isTree_connectedComponent c).adj_iff_isChild_or_isChild
      (o := ⟨D.roots c, D.roots_mem c⟩) (u := ⟨s, hs⟩) (v := ⟨t, ht⟩)).mp hadj).imp
      (fun h ↦ ⟨c, hs, ht, h⟩) (fun h ↦ ⟨c, ht, hs, h⟩)
  · rcases h with ⟨c, hs, ht, hc⟩ | ⟨c, ht, hs, hc⟩
    exacts [hc.adj, hc.adj.symm]

private lemma mem_range_roots_iff_minimal (t : D.Node) :
    t ∈ Set.range D.roots ↔ ∀ s : D.Node, D.IsForestAncestor s t → s = t := by
  refine ⟨fun ⟨c, htc⟩ s ⟨c', hs', ht', hanc⟩ ↦ ?_, fun hmin ↦ ?_⟩
  · subst htc
    have hc : c' = c := ConnectedComponent.eq_of_common_vertex ht' (D.roots_mem c)
    subst hc
    exact congrArg Subtype.val
      (((D.isAcyclic.isTree_connectedComponent c').isAncestor_root_iff).mp hanc)
  · let c := D.forest.connectedComponentMk t
    have ht : t ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
    refine ⟨c, hmin (D.roots c) ⟨c, D.roots_mem c, ht,
      (D.isAcyclic.isTree_connectedComponent c).isAncestor_root _ _⟩⟩

/-- Any two `ForestUCD`s of `G` admit a unique bag-preserving rooted-forest isomorphism. -/
theorem nonempty_unique_iso (D₁ D₂ : ForestUCD G) :
    ∃! _ : Iso D₁ D₂, True := by
  let e : D₁.Node ≃ D₂.Node := D₁.bagEquivCriticalCliques.trans D₂.bagEquivCriticalCliques.symm
  have he_bag : ∀ t : D₁.Node, D₂.bag (e t) = D₁.bag t := fun t ↦
    congrArg Subtype.val
      (D₂.bagEquivCriticalCliques.apply_symm_apply (D₁.bagEquivCriticalCliques t))
  have he_anc : ∀ s t : D₁.Node,
      D₂.IsForestAncestor (e s) (e t) ↔ D₁.IsForestAncestor s t := fun s t ↦ by
    obtain ⟨u, hu⟩ := D₁.bag_nonempty s; obtain ⟨v, hv⟩ := D₁.bag_nonempty t
    rw [D₂.isForestAncestor_iff_closedNeighborhood_subset (by rwa [he_bag]) (by rwa [he_bag]),
      D₁.isForestAncestor_iff_closedNeighborhood_subset hu hv]
  have he_child : ∀ s t : D₁.Node,
      D₂.IsForestChild (e s) (e t) ↔ D₁.IsForestChild s t := fun s t ↦ by
    rw [D₂.isForestChild_iff_cover, D₁.isForestChild_iff_cover, he_anc, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h w hsw hwt ↦ ?_, fun h w' hsw' hwt' ↦ ?_⟩
    · simpa [e.injective.eq_iff] using h (e w) ((he_anc s w).mpr hsw) ((he_anc w t).mpr hwt)
    · obtain ⟨w, rfl⟩ := e.surjective w'
      simpa [e.injective.eq_iff] using h w ((he_anc s w).mp hsw') ((he_anc w t).mp hwt')
  have he_roots : Set.range (e ∘ D₁.roots) = Set.range D₂.roots := by
    ext t₂; obtain ⟨t₁, rfl⟩ := e.surjective t₂
    have hlhs : e t₁ ∈ Set.range (e ∘ D₁.roots) ↔ t₁ ∈ Set.range D₁.roots :=
      ⟨fun ⟨c, hc⟩ ↦ ⟨c, e.injective hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, congrArg e hc⟩⟩
    rw [hlhs, D₁.mem_range_roots_iff_minimal, D₂.mem_range_roots_iff_minimal]
    exact ⟨fun h s₂ hs₂ ↦ by
        obtain ⟨s₁, rfl⟩ := e.surjective s₂; exact congrArg e (h s₁ ((he_anc s₁ t₁).mp hs₂)),
      fun h s₁ hs₁ ↦ e.injective (h (e s₁) ((he_anc s₁ t₁).mpr hs₁))⟩
  let φ : Iso D₁ D₂ :=
    { equiv :=
        { toEquiv := e
          map_rel_iff' := fun {s t} ↦ by
            rw [D₂.forest_adj_iff_isForestChild, D₁.forest_adj_iff_isForestChild,
              he_child, he_child] }
      map_roots := he_roots
      map_bag := he_bag }
  refine ⟨φ, trivial, fun ψ _ ↦ Iso.ext (RelIso.ext fun t ↦ ?_)⟩
  apply D₂.bagEquivCriticalCliques.injective
  exact Subtype.ext ((ψ.map_bag t).trans (he_bag t).symm)

end ForestUCD
end ForestUCD

/-! ### 4. Canonical Quotient Construction and Order Bounds -/

section ExistenceAndBounds
variable {V : Type u} {G : SimpleGraph V}

private def quotientClosedNhd (G : SimpleGraph V) (c : Quotient (areClosedTwinsSetoid G)) :
    Set V :=
  Quotient.liftOn c (fun u ↦ insert u (G.neighborSet u)) fun _ _ h ↦ areClosedTwins_iff.mp h

private lemma mem_quotientClosedNhd {u w : V} :
    w ∈ quotientClosedNhd G (Quotient.mk (areClosedTwinsSetoid G) u) ↔ w = u ∨ G.Adj u w :=
  Iff.rfl

private lemma quotientClosedNhd_injective :
    Injective (quotientClosedNhd G) := fun c₁ c₂ ↦
  Quotient.inductionOn₂ c₁ c₂ fun _ _ h ↦ Quotient.sound (areClosedTwins_iff.mpr h)

private lemma quotientClosedNhd_comparable_of_adj (hG : IsTriviallyPerfect G) {u v : V}
    (hadj : G.Adj u v) :
    quotientClosedNhd G (Quotient.mk _ v) ⊆ quotientClosedNhd G (Quotient.mk _ u) ∨
      quotientClosedNhd G (Quotient.mk _ u) ⊆ quotientClosedNhd G (Quotient.mk _ v) := by
  by_contra! hnot
  obtain ⟨y₂, hy₂v, hy₂u⟩ := Set.not_subset.mp hnot.1
  obtain ⟨y₁, hy₁u, hy₁v⟩ := Set.not_subset.mp hnot.2
  have hy₂_adj_v : G.Adj v y₂ :=
    (Set.mem_insert_iff.mp hy₂v).resolve_left fun h ↦ hy₂u (Set.mem_insert_of_mem u (h ▸ hadj))
  have hy₁_adj_u : G.Adj u y₁ :=
    (Set.mem_insert_iff.mp hy₁u).resolve_left fun h ↦
      hy₁v (Set.mem_insert_of_mem v (h ▸ hadj.symm))
  have hn_uy₂ : ¬ G.Adj u y₂ := fun h ↦ hy₂u (Set.mem_insert_of_mem u h)
  have hn_vy₁ : ¬ G.Adj v y₁ := fun h ↦ hy₁v (Set.mem_insert_of_mem v h)
  have ⟨hp4, hc4⟩ := isTriviallyPerfect_iff_forall_four.mp hG
  by_cases hy₁y₂ : G.Adj y₁ y₂
  · exact hc4 y₂ v u y₁ ⟨fun h ↦ hy₂u (by rw [h]; exact Set.mem_insert u _),
      fun h ↦ hy₁v (by rw [← h]; exact Set.mem_insert v _),
      hy₂_adj_v.symm, hadj.symm, hy₁_adj_u, hy₁y₂, fun h ↦ hn_uy₂ h.symm, hn_vy₁⟩
  · exact hp4 y₂ v u y₁ ⟨hy₂_adj_v.symm, hadj.symm, hy₁_adj_u, fun h ↦ hn_uy₂ h.symm,
      fun h ↦ hy₁y₂ h.symm, hn_vy₁⟩

private lemma quotientClosedNhd_linear (hG : IsTriviallyPerfect G)
    {a₁ a₂ c : Quotient (areClosedTwinsSetoid G)}
    (h₁ : quotientClosedNhd G c ⊆ quotientClosedNhd G a₁)
    (h₂ : quotientClosedNhd G c ⊆ quotientClosedNhd G a₂) :
    quotientClosedNhd G a₂ ⊆ quotientClosedNhd G a₁ ∨
      quotientClosedNhd G a₁ ⊆ quotientClosedNhd G a₂ := by
  revert h₁ h₂
  refine Quotient.inductionOn₃ a₁ a₂ c fun u₁ u₂ w h₁ h₂ ↦ ?_
  by_cases hu : u₁ = u₂; · subst hu; exact .inl Set.Subset.rfl
  have hw_c : w ∈ quotientClosedNhd G (Quotient.mk _ w) := .inl rfl
  have hu₁_in_c : u₁ ∈ quotientClosedNhd G (Quotient.mk _ w) :=
    (h₁ hw_c).elim (fun h ↦ .inl h.symm) (fun h ↦ .inr h.symm)
  have hadj : G.Adj u₁ u₂ := ((h₂ hu₁_in_c).resolve_left hu).symm
  exact quotientClosedNhd_comparable_of_adj hG hadj

/-- Canonical `ForestUCD` of any finite trivially perfect graph `G`, built directly on the
critical-clique quotient `Quotient (areClosedTwinsSetoid G)` ordered by reverse closed-neighborhood
inclusion. -/
noncomputable def IsTriviallyPerfect.forestUCD [Finite V] (hG : IsTriviallyPerfect G) :
    ForestUCD G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Q := Quotient (areClosedTwinsSetoid G)
  let leQ (a b : Q) : Prop := quotientClosedNhd G b ⊆ quotientClosedNhd G a
  let depth (c : Q) : ℕ := (Finset.univ.filter fun a : Q ↦ leQ a c).card
  have hdepth_lt : ∀ {a b : Q}, leQ a b → a ≠ b → depth a < depth b := fun {a b} hab hne ↦
    Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Set.Subset.trans hab (Finset.mem_filter.mp hx).2⟩) |>.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.Subset.rfl⟩, fun hb ↦
        hne (quotientClosedNhd_injective (Set.Subset.antisymm (Finset.mem_filter.mp hb).2 hab))⟩)
  have hdepth_pos : ∀ c : Q, 1 ≤ depth c := fun c ↦
    Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.Subset.rfl⟩⟩
  have hex_anc_depth : ∀ (c : Q) {k : ℕ}, 1 ≤ k → k ≤ depth c →
      ∃! a : Q, leQ a c ∧ depth a = k := fun c {k} hk1 hkle ↦ by
    let S := Finset.univ.filter fun a : Q ↦ leQ a c
    have huniq_d : ∀ a₁ ∈ S, ∀ a₂ ∈ S, depth a₁ = depth a₂ → a₁ = a₂ := fun a₁ h₁ a₂ h₂ hd ↦ by
      by_contra hne
      rcases quotientClosedNhd_linear hG (Finset.mem_filter.mp h₁).2
          (Finset.mem_filter.mp h₂).2 with h12 | h21
      · exact absurd (hdepth_lt h12 hne) (by omega)
      · exact absurd (hdepth_lt h21 (Ne.symm hne)) (by omega)
    have himg : (S.image depth) = Finset.Icc 1 (depth c) := by
      refine Finset.eq_of_subset_of_card_le (fun d hd ↦ ?_) ?_
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
        refine Finset.mem_Icc.mpr ⟨hdepth_pos a, ?_⟩
        by_cases hac : a = c; · subst hac; exact le_rfl
        · exact (hdepth_lt (Finset.mem_filter.mp ha).2 hac).le
      · rw [Nat.card_Icc, Finset.card_image_of_injOn
          (fun a₁ h₁ a₂ h₂ hd ↦ huniq_d a₁ h₁ a₂ h₂ hd)]
        change depth c + 1 - 1 ≤ depth c; omega
    have hk_mem : k ∈ S.image depth := himg ▸ Finset.mem_Icc.mpr ⟨hk1, hkle⟩
    obtain ⟨a, haS, hda⟩ := Finset.mem_image.mp hk_mem
    exact ⟨a, ⟨(Finset.mem_filter.mp haS).2, hda⟩,
      fun a' ⟨ha'c, hda'⟩ ↦ huniq_d a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'c⟩) a haS
        (hda'.trans hda.symm)⟩
  let minAnc (c : Q) : Q := Classical.choose (hex_anc_depth c le_rfl (hdepth_pos c))
  have hminAnc_spec : ∀ c : Q, leQ (minAnc c) c ∧ depth (minAnc c) = 1 :=
    fun c ↦ (Classical.choose_spec (hex_anc_depth c le_rfl (hdepth_pos c))).1
  have hminAnc_eq_of_le : ∀ {a b : Q}, leQ a b → minAnc a = minAnc b := fun {a b} hab ↦
    (Classical.choose_spec (hex_anc_depth b le_rfl (hdepth_pos b))).2 (minAnc a)
      ⟨Set.Subset.trans hab (hminAnc_spec a).1, (hminAnc_spec a).2⟩
  let parent (c : Q) : Q :=
    if h : 2 ≤ depth c then
      Classical.choose (hex_anc_depth c (by omega) (Nat.sub_le (depth c) 1))
    else c
  have hparent_spec : ∀ {c : Q}, 2 ≤ depth c →
      leQ (parent c) c ∧ depth (parent c) + 1 = depth c := fun {c} h2 ↦ by
    simp only [parent, h2, ↓reduceDIte]
    have hs := (Classical.choose_spec (hex_anc_depth c (by omega) (Nat.sub_le (depth c) 1))).1
    exact ⟨hs.1, by omega⟩
  let F : SimpleGraph Q :=
    { Adj := fun a b ↦ (2 ≤ depth a ∧ parent a = b) ∨ (2 ≤ depth b ∧ parent b = a)
      symm.symm := fun _ _ h ↦ h.symm
      loopless.irrefl := fun a h ↦ by
        rcases h with ⟨h2, hp⟩ | ⟨h2, hp⟩ <;>
          { have hd := (hparent_spec h2).2; rw [hp] at hd; omega } }
  have hF_acyc : F.IsAcyclic :=
    isAcyclic_of_forall_adj_le_eq depth fun v u w hvu hvw huv hwv ↦ by
      have hp : ∀ {x : Q}, F.Adj v x → depth x ≤ depth v → 2 ≤ depth v ∧ x = parent v :=
        fun {x} hadj hle ↦ hadj.elim (fun ⟨h2, hp⟩ ↦ ⟨h2, hp.symm⟩) fun ⟨h2, hp⟩ ↦ by
          have hd := (hparent_spec h2).2; rw [hp] at hd; omega
      exact (hp hvu huv).2.trans (hp hvw hwv).2.symm
  have hreach_minAnc : ∀ c : Q, F.Reachable (minAnc c) c := fun c ↦ by
    suffices ∀ n : ℕ, ∀ x : Q, depth x = n → F.Reachable (minAnc x) x from this (depth c) c rfl
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hdx
      by_cases h2 : 2 ≤ depth x
      · obtain ⟨hle_p, hdp⟩ := hparent_spec h2
        rw [← hminAnc_eq_of_le hle_p]
        exact (ih (depth (parent x)) (by omega) (parent x) rfl).trans
          (Adj.reachable (.inr ⟨h2, rfl⟩))
      · have hd1 : depth x = 1 := by have := hdepth_pos x; omega
        have hmx : minAnc x = x :=
          ((Classical.choose_spec (hex_anc_depth x le_rfl (hdepth_pos x))).2 x
            ⟨Set.Subset.rfl, hd1⟩).symm
        rw [hmx]
  have hminAnc_const : ∀ {a b : Q}, F.Reachable a b → minAnc a = minAnc b := fun {a b} hr ↦ by
    obtain ⟨p⟩ := hr; induction p with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      refine ( ?_ : minAnc x = minAnc y).trans ih
      rcases hxy with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
      exacts [(hminAnc_eq_of_le (hparent_spec h2).1).symm, hminAnc_eq_of_le (hparent_spec h2).1]
  let roots (C : F.ConnectedComponent) : Q := minAnc (Classical.choose C.nonempty_supp)
  have hroots_mem : ∀ C : F.ConnectedComponent, roots C ∈ C.supp := fun C ↦
    mem_supp_of_reachable (Classical.choose_spec C.nonempty_supp)
      (hreach_minAnc _).symm
  have hroots_eq : ∀ (C : F.ConnectedComponent) (x : C), roots C = minAnc x.1 := fun C x ↦
    hminAnc_const (ConnectedComponent.reachable_of_mem_supp C
      (Classical.choose_spec C.nonempty_supp) x.2)
  have hanc_iff_leQ : ∀ (C : F.ConnectedComponent) (a b : C),
      (hF_acyc.isTree_connectedComponent C).IsAncestor ⟨roots C, hroots_mem C⟩ a b ↔
        leQ a.1 b.1 := fun C a b ↦ by
    let hTC := hF_acyc.isTree_connectedComponent C
    let rC : C := ⟨roots C, hroots_mem C⟩
    have hwalk_depth : ∀ {u v : C} (p : C.toSimpleGraph.Walk u v),
        depth v.1 ≤ depth u.1 + p.length := by
      intro u v p; induction p with
      | nil => simp
      | @cons x z v hxz q ih =>
        rw [Walk.length_cons]
        change (2 ≤ depth x.1 ∧ parent x.1 = z.1) ∨ (2 ≤ depth z.1 ∧ parent z.1 = x.1) at hxz
        rcases hxz with ⟨h2, hp⟩ | ⟨h2, hp⟩
        · have hd := (hparent_spec h2).2; rw [hp] at hd; omega
        · have hd := (hparent_spec h2).2; rw [hp] at hd; omega
    have hdist_eq : ∀ y : C, C.toSimpleGraph.dist rC y = depth y.1 - 1 := by
      suffices ∀ n : ℕ, ∀ y : C, depth y.1 = n → C.toSimpleGraph.dist rC y = n - 1 from
        fun y ↦ this (depth y.1) y rfl
      intro n; induction n using Nat.strongRecOn with
      | ind n ih =>
        intro y hdy
        have hge : depth y.1 - 1 ≤ C.toSimpleGraph.dist rC y := by
          have hw := hwalk_depth (hTC.uniquePath rC y)
          rw [hTC.uniquePath_length_eq_dist] at hw
          have hd1 : depth rC.1 = 1 := (hminAnc_spec _).2
          omega
        by_cases hy2 : 2 ≤ depth y.1
        · have hyp : parent y.1 ∈ C.supp := C.mem_supp_of_adj_mem_supp y.2 (.inl ⟨hy2, rfl⟩)
          have hdp := (hparent_spec hy2).2
          have hih := ih (depth (parent y.1)) (by omega) ⟨parent y.1, hyp⟩ rfl
          have hadj_c : C.toSimpleGraph.Adj ⟨parent y.1, hyp⟩ y := .inr ⟨hy2, rfl⟩
          have hle : C.toSimpleGraph.dist rC y ≤ C.toSimpleGraph.dist rC ⟨parent y.1, hyp⟩ + 1 := by
            have hlen := C.toSimpleGraph.dist_le ((hTC.uniquePath rC ⟨parent y.1, hyp⟩).concat
              hadj_c)
            rwa [Walk.length_concat, hTC.uniquePath_length_eq_dist] at hlen
          omega
        · have hd1 : depth y.1 = 1 := by have := hdepth_pos y.1; omega
          have hyr : y = rC := Subtype.ext <| by
            change y.1 = roots C
            rw [hroots_eq C y]
            exact (Classical.choose_spec (hex_anc_depth y.1 le_rfl (hdepth_pos y.1))).2 y.1
              ⟨Set.Subset.rfl, hd1⟩
          rw [hyr, SimpleGraph.dist_self, ← hdy, hd1]
    have hchild_parent : ∀ x : C, 2 ≤ depth x.1 →
        ∃ hx_p : parent x.1 ∈ C.supp, hTC.treeParent rC x = ⟨parent x.1, hx_p⟩ := fun x h2 ↦ by
      have hx_p : parent x.1 ∈ C.supp := C.mem_supp_of_adj_mem_supp x.2 (.inl ⟨h2, rfl⟩)
      have hx_ne : x ≠ rC := fun h ↦ by
        have hd1 : depth rC.1 = 1 := (hminAnc_spec _).2
        rw [congrArg Subtype.val h] at h2; omega
      refine ⟨hx_p, (hTC.treeParent_eq_iff hx_ne).mpr
        ((hTC.isChild_iff_adj_and_dist_eq).mpr ⟨.inr ⟨h2, rfl⟩, ?_⟩)⟩
      rw [hdist_eq x, hdist_eq ⟨parent x.1, hx_p⟩]
      change depth x.1 - 1 = depth (parent x.1) - 1 + 1
      have h3 := (hparent_spec h2).2
      have hpos := hdepth_pos (parent x.1)
      omega
    suffices ∀ n : ℕ, ∀ y : C, depth y.1 = n → (hTC.IsAncestor rC a y ↔ leQ a.1 y.1) from
      this (depth b.1) b rfl
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro y hdy
      by_cases hy2 : 2 ≤ depth y.1
      · obtain ⟨hyp, htp⟩ := hchild_parent y hy2
        obtain ⟨hle_p, hdp⟩ := hparent_spec hy2
        have hy_ne : y ≠ rC := fun h ↦ by
          have hd1 : depth rC.1 = 1 := (hminAnc_spec _).2
          rw [congrArg Subtype.val h] at hy2; omega
        rw [hTC.isAncestor_iff_eq_or_isAncestor_treeParent hy_ne, htp,
          ih (depth (parent y.1)) (by omega) ⟨parent y.1, hyp⟩ rfl]
        refine ⟨fun h ↦ h.elim (fun h' ↦ by rw [congrArg Subtype.val h'])
            (fun h' ↦ Set.Subset.trans hle_p h'), fun hay ↦ ?_⟩
        by_cases hay_eq : a.1 = y.1
        · exact .inl (Subtype.ext hay_eq)
        · have hlt := hdepth_lt hay hay_eq
          rcases quotientClosedNhd_linear hG hay hle_p with hap | hpa
          · exact .inr (show leQ a.1 (parent y.1) from hap)
          · by_cases heq : parent y.1 = a.1
            · exact .inr (show leQ a.1 (parent y.1) by rw [heq])
            · have hlt2 := hdepth_lt hpa heq; omega
      · have hd1 : depth y.1 = 1 := by have := hdepth_pos y.1; omega
        have hyr : y = rC := Subtype.ext <| by
          change y.1 = roots C
          rw [hroots_eq C y]
          exact (Classical.choose_spec (hex_anc_depth y.1 le_rfl (hdepth_pos y.1))).2 y.1
            ⟨Set.Subset.rfl, hd1⟩
        subst hyr
        rw [hTC.isAncestor_root_iff]
        refine ⟨fun h ↦ by rw [congrArg Subtype.val h], fun har ↦ Subtype.ext ?_⟩
        by_contra hne
        have := hdepth_lt har hne; have hd1' : depth rC.1 = 1 := (hminAnc_spec _).2
        have := hdepth_pos a.1; omega
  exact
    { Node := Q
      forest := F
      isAcyclic := hF_acyc
      roots := roots
      roots_mem := hroots_mem
      bag := fun c ↦ {v : V | Quotient.mk (areClosedTwinsSetoid G) v = c}
      bag_nonempty := (isModularPartition_criticalCliques G).nonempty
      bag_disjoint := (isModularPartition_criticalCliques G).pairwise_disjoint
      iUnion_bag := (isModularPartition_criticalCliques G).iUnion_eq_univ
      comparable_of_adj := fun {s t u v} hu hv hadj ↦ by
        subst hu hv
        have hcomp := quotientClosedNhd_comparable_of_adj hG hadj
        let c := F.connectedComponentMk (Quotient.mk _ u)
        have hsu : Quotient.mk _ u ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
        have htv : Quotient.mk _ v ∈ c.supp := by
          have hmeq : minAnc (Quotient.mk _ u) = minAnc (Quotient.mk _ v) :=
            hcomp.elim hminAnc_eq_of_le (fun h ↦ (hminAnc_eq_of_le h).symm)
          exact (ConnectedComponent.mem_supp_iff c _).mpr <| ConnectedComponent.sound <|
            ((hreach_minAnc _).symm.trans (hmeq.symm ▸ hreach_minAnc _))
        exact ⟨c, hsu, htv, hcomp.imp
          (fun h ↦ (hanc_iff_leQ c ⟨_, hsu⟩ ⟨_, htv⟩).mpr h)
          (fun h ↦ (hanc_iff_leQ c ⟨_, htv⟩ ⟨_, hsu⟩).mpr h)⟩
      bag_eq_universal := fun C t ↦ by
        ext u
        have hW_eq : (⋃ s ∈ (hF_acyc.isTree_connectedComponent C).sector
            ⟨roots C, hroots_mem C⟩ t, {v : V | Quotient.mk (areClosedTwinsSetoid G) v = s.1}) =
            {z : V | leQ t.1 (Quotient.mk (areClosedTwinsSetoid G) z)} := by
          ext z; simp only [Set.mem_iUnion, IsTree.mem_sector_iff, Set.mem_ofPred_eq]
          refine ⟨fun ⟨s, hanc, hzs⟩ ↦ hzs ▸ (hanc_iff_leQ C t s).mp hanc, fun hle ↦ ?_⟩
          have hzc : Quotient.mk (areClosedTwinsSetoid G) z ∈ C.supp :=
            mem_supp_of_reachable t.2
              ((hreach_minAnc t.1).symm.trans ((hminAnc_eq_of_le hle) ▸ hreach_minAnc _))
          exact ⟨⟨_, hzc⟩, (hanc_iff_leQ C t ⟨_, hzc⟩).mpr hle, rfl⟩
        change (Quotient.mk (areClosedTwinsSetoid G) u = t.1) ↔
          u ∈ ⋃ s ∈ (hF_acyc.isTree_connectedComponent C).sector ⟨roots C, hroots_mem C⟩ t,
            {v : V | Quotient.mk (areClosedTwinsSetoid G) v = s.1} ∧
          ∀ v ∈ ⋃ s ∈ (hF_acyc.isTree_connectedComponent C).sector ⟨roots C, hroots_mem C⟩ t,
            {v : V | Quotient.mk (areClosedTwinsSetoid G) v = s.1}, v ≠ u → G.Adj u v
        rw [hW_eq]
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun hut ↦ ⟨hut ▸ Set.Subset.rfl, fun v htv hne ↦ ?_⟩, fun ⟨htu, hall⟩ ↦ ?_⟩
        · rw [← hut] at htv
          exact (htv (.inl rfl)).resolve_left hne
        · apply quotientClosedNhd_injective
          refine Set.Subset.antisymm htu ?_
          obtain ⟨u₀, hu₀⟩ := (isModularPartition_criticalCliques G).nonempty t.1
          intro z hz
          have hz' : z = u₀ ∨ G.Adj u₀ z := by rw [← hu₀] at hz; exact hz
          by_cases hzu : z = u; · exact .inl hzu
          have hcomp : leQ t.1 (Quotient.mk _ z) ∨ leQ (Quotient.mk _ z) t.1 := by
            rcases hz' with rfl | hadj
            · rw [hu₀]; exact .inl Set.Subset.rfl
            · rw [← hu₀]; exact quotientClosedNhd_comparable_of_adj hG hadj
          rcases hcomp with htz | hzt
          · exact .inr (hall z htz hzu)
          · have hu_in_z : u ∈ quotientClosedNhd G (Quotient.mk _ z) :=
              (Set.Subset.trans htu hzt) (.inl rfl)
            exact .inr (hu_in_z.resolve_left (Ne.symm hzu)).symm }

/-- Canonical `TreeUCD` of any nonempty finite connected trivially perfect graph `G`. -/
noncomputable def IsTriviallyPerfect.treeUCD [Finite V] [Nonempty V]
    (hG : IsTriviallyPerfect G) (hconn : G.Connected) : TreeUCD G := by
  let D := hG.forestUCD
  let v₀ := Classical.choose (hG.exists_isUniversal_of_connected hconn)
  have hv₀ : G.IsUniversal v₀ :=
    Classical.choose_spec (hG.exists_isUniversal_of_connected hconn)
  let r₀ := D.nodeOf v₀
  have hr₀_anc : ∀ t : D.Node, D.IsForestAncestor r₀ t := fun t ↦ by
    obtain ⟨w, hw⟩ := D.bag_nonempty t
    refine (D.isForestAncestor_iff_closedNeighborhood_subset (D.mem_bag_nodeOf v₀) hw).mpr ?_
    rw [(closedNeighborhood_eq_univ_iff G).mpr hv₀]
    exact Set.subset_univ _
  let c₀ := D.forest.connectedComponentMk r₀
  have hall_c₀ : ∀ t : D.Node, t ∈ c₀.supp := fun t ↦ by
    obtain ⟨c, hr, ht, _⟩ := hr₀_anc t
    have hc : c = c₀ := ConnectedComponent.eq_of_common_vertex hr
      ConnectedComponent.connectedComponentMk_mem
    exact hc ▸ ht
  have hcov : (⋃ t : c₀, D.bag t.1) = Set.univ := by
    rw [← D.iUnion_bag]; ext v; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨t, hv⟩ ↦ ⟨t.1, hv⟩, fun ⟨t, hv⟩ ↦ ⟨⟨t, hall_c₀ t⟩, hv⟩⟩
  let Tc := D.restrictComponent c₀
  exact
    { Node := Tc.Node
      tree := Tc.tree
      isTree := Tc.isTree
      root := Tc.root
      bag := fun t ↦ Subtype.val '' Tc.bag t
      bag_nonempty := fun t ↦ (Tc.bag_nonempty t).image _
      bag_disjoint := fun s t hne ↦ Set.disjoint_left.mpr <| by
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
        exact Set.disjoint_left.mp (Tc.bag_disjoint hne) hx ((Subtype.ext heq) ▸ hy)
      iUnion_bag := by
        ext v; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
        have hv : v ∈ ⋃ t : c₀, D.bag t.1 := hcov.symm ▸ Set.mem_univ v
        obtain ⟨t, hvt⟩ := Set.mem_iUnion.mp hv
        exact ⟨t, ⟨v, hv⟩, hvt, rfl⟩
      comparable_of_adj := by
        rintro s t u v ⟨u', hu', rfl⟩ ⟨v', hv', rfl⟩ hadj
        exact Tc.comparable_of_adj hu' hv' hadj
      bag_eq_universal := fun t ↦ by
        ext u
        have hu_mem : u ∈ ⋃ q : c₀, D.bag q.1 := hcov.symm ▸ Set.mem_univ u
        have hsec : ∀ w : V, (hw : w ∈ ⋃ q : c₀, D.bag q.1) →
            (w ∈ ⋃ s ∈ Tc.isTree.sector Tc.root t, Subtype.val '' Tc.bag s ↔
              (⟨w, hw⟩ : ↥(⋃ q : c₀, D.bag q.1)) ∈
                ⋃ s ∈ Tc.isTree.sector Tc.root t, Tc.bag s) := fun w hw ↦ by
          simp only [Set.mem_iUnion, Set.mem_image]
          exact ⟨fun ⟨s, hs, ⟨x, hxs, hxw⟩⟩ ↦ ⟨s, hs, (Subtype.ext hxw : x = ⟨w, hw⟩) ▸ hxs⟩,
            fun ⟨s, hs, hws⟩ ↦ ⟨s, hs, ⟨⟨w, hw⟩, hws, rfl⟩⟩⟩
        have hlhs : u ∈ Subtype.val '' Tc.bag t ↔
          (⟨u, hu_mem⟩ : ↥(⋃ q : c₀, D.bag q.1)) ∈ Tc.bag t :=
          ⟨fun ⟨x, hx, hxu⟩ ↦ (Subtype.ext hxu : x = ⟨u, hu_mem⟩) ▸ hx,
            fun hx ↦ ⟨⟨u, hu_mem⟩, hx, rfl⟩⟩
        rw [hlhs, Tc.bag_eq_universal t]
        simp only [Set.mem_ofPred_eq, ← hsec u hu_mem]
        refine and_congr_right fun _ ↦ ⟨fun h v hv hne ↦ ?_, fun h ⟨v, hv_c⟩ hv hne ↦ ?_⟩
        · have hv_mem : v ∈ ⋃ q : c₀, D.bag q.1 := hcov.symm ▸ Set.mem_univ v
          exact h ⟨v, hv_mem⟩ ((hsec v hv_mem).mp hv) (Subtype.coe_ne_coe.mp hne)
        · exact h v ((hsec v hv_c).mpr hv) (Subtype.coe_ne_coe.mpr hne) }

/-- A finite graph admits a `TreeUCD` iff it is nonempty, connected, and trivially perfect. -/
theorem nonempty_treeUCD_iff [Finite V] :
    Nonempty (TreeUCD G) ↔ Nonempty V ∧ G.Connected ∧ IsTriviallyPerfect G :=
  ⟨fun ⟨D⟩ ↦ ⟨D.connected.nonempty, D.connected, D.isTriviallyPerfect⟩,
    fun ⟨hne, hconn, hG⟩ ↦ ⟨@IsTriviallyPerfect.treeUCD _ _ _ hne hG hconn⟩⟩

/-- A finite graph admits a `ForestUCD` iff it is trivially perfect. -/
theorem nonempty_forestUCD_iff_isTriviallyPerfect [Finite V] :
    Nonempty (ForestUCD G) ↔ IsTriviallyPerfect G :=
  ⟨fun ⟨D⟩ ↦ D.isTriviallyPerfect, fun hG ↦ ⟨hG.forestUCD⟩⟩

namespace ForestUCD

/-- A node `t : D.Node` is a *leaf* of `D` if it has no proper descendants under
`D.IsForestAncestor` (equivalently, no children in its tree component). -/
def IsLeaf (D : ForestUCD G) (t : D.Node) : Prop :=
  ∀ s : D.Node, D.IsForestAncestor t s → s = t

/-- Leaf characterization via absence of `D.IsForestChild` children. -/
theorem isLeaf_iff_forall_not_isForestChild (D : ForestUCD G) {t : D.Node} :
    D.IsLeaf t ↔ ∀ s : D.Node, ¬ D.IsForestChild t s := by
  refine ⟨fun h s ⟨c, ht, hs, hc⟩ ↦ hc.ne (Subtype.ext (h s ⟨c, ht, hs, hc.isAncestor⟩).symm),
    fun h s ⟨c, ht, hs, hanc⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨c', ⟨hc', _⟩, -⟩ :=
    (D.isAcyclic.isTree_connectedComponent c).mem_sector_ne_iff_existsUnique_child.mp
    ⟨hanc, Subtype.coe_ne_coe.mp hne⟩
  exact h c'.1 ⟨c, ht, c'.2, hc'⟩

/-- In a finite `ForestUCD`, the number of leaf bags equals `G.indepNum`. -/
theorem card_leaves_eq_indepNum [Finite V] (D : ForestUCD G) :
    Nat.card {t : D.Node // D.IsLeaf t} = G.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype D.Node := Fintype.ofFinite D.Node
  let L : Finset D.Node := Finset.univ.filter D.IsLeaf
  have hL_card : Nat.card {t : D.Node // D.IsLeaf t} = L.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hL_card]
  apply le_antisymm
  · let rep (t : D.Node) : V := Classical.choose (D.bag_nonempty t)
    have hrep : ∀ t, rep t ∈ D.bag t := fun t ↦ Classical.choose_spec (D.bag_nonempty t)
    have hinj : Injective rep := fun s t h ↦ by
      have ht : rep s ∈ D.bag t := by rw [h]; exact hrep t
      exact (D.nodeOf_eq_iff.mpr (hrep s)).symm.trans (D.nodeOf_eq_iff.mpr ht)
    have hind : G.IsIndepSet ↑(L.image rep) := by
      intro x hx y hy hne hadj
      obtain ⟨s, hsL, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨t, htL, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rcases (D.adj_iff (hrep s) (hrep t) hne).mp hadj with hst | hts
      · exact hne (congrArg rep ((Finset.mem_filter.mp hsL).2 t hst).symm)
      · exact hne (congrArg rep ((Finset.mem_filter.mp htL).2 s hts))
    simpa [Finset.card_image_of_injective L hinj] using hind.card_le_indepNum
  · obtain ⟨I, hI_ind, hI_card⟩ := G.exists_isNIndepSet_indepNum
    have hex_leaf : ∀ t : D.Node, ∃ ℓ ∈ L, D.IsForestAncestor t ℓ := fun t ↦ by
      let desc : Finset D.Node := Finset.univ.filter (D.IsForestAncestor t)
      have hne_d : desc.Nonempty :=
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.isForestAncestor_refl t⟩⟩
      obtain ⟨ℓ, hℓ_d, hmax⟩ := Finset.exists_max_image desc
        (fun x ↦ (Finset.univ.filter fun a : D.Node ↦ D.IsForestAncestor a x).card) hne_d
      refine ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hℓs ↦ ?_⟩,
        (Finset.mem_filter.mp hℓ_d).2⟩
      by_contra hsne
      have hs_d : s ∈ desc := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, D.isForestAncestor_trans (Finset.mem_filter.mp hℓ_d).2 hℓs⟩
      have hlt : (Finset.univ.filter fun a : D.Node ↦ D.IsForestAncestor a ℓ).card <
          (Finset.univ.filter fun a : D.Node ↦ D.IsForestAncestor a s).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset
          (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            D.isForestAncestor_trans (Finset.mem_filter.mp ha).2 hℓs⟩) |>.mpr
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.isForestAncestor_refl s⟩,
            fun hs_in ↦ hsne (D.isForestAncestor_antisymm (Finset.mem_filter.mp hs_in).2 hℓs)⟩)
      exact absurd (hmax s hs_d) (by omega)
    choose leafOf hleaf_mem hleaf_anc using hex_leaf
    have hinj : Set.InjOn (fun v : V ↦ leafOf (D.nodeOf v)) ↑I := fun u hu v hv heq ↦ by
      by_contra hne
      dsimp only at heq
      have hv_anc : D.IsForestAncestor (D.nodeOf v) (leafOf (D.nodeOf u)) := by
        rw [heq]; exact hleaf_anc (D.nodeOf v)
      have hcomp := D.isForestAncestor_linear (hleaf_anc (D.nodeOf u)) hv_anc
      exact hI_ind hu hv hne
        ((D.adj_iff (D.mem_bag_nodeOf u) (D.mem_bag_nodeOf v) hne).mpr hcomp)
    rw [← hI_card, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card fun ℓ hℓ ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hℓ; exact hleaf_mem (D.nodeOf v)

/-- Every leaf bag of a `ForestUCD` is a simplicial critical clique of `G`: every vertex outside
`D.bag t` adjacent to `D.bag t` lies in the clique `⋃ s ∈ {s | D.IsForestAncestor s t ∧ s ≠ t},
D.bag s`. -/
theorem isClique_neighborSet_of_isLeaf (D : ForestUCD G) {t : D.Node} (ht : D.IsLeaf t)
    {u : V} (hu : u ∈ D.bag t) : G.IsClique (G.neighborSet u) := by
  intro x hx y hy hxy
  have hxu : x ≠ u := hx.ne.symm
  have hyu : y ≠ u := hy.ne.symm
  have hxt : D.IsForestAncestor (D.nodeOf x) t :=
    ((D.adj_iff (D.mem_bag_nodeOf x) hu hxu).mp hx.symm).elim id
      fun htx ↦ ht (D.nodeOf x) htx ▸ D.isForestAncestor_refl t
  have hyt : D.IsForestAncestor (D.nodeOf y) t :=
    ((D.adj_iff (D.mem_bag_nodeOf y) hu hyu).mp hy.symm).elim id
      fun hty ↦ ht (D.nodeOf y) hty ▸ D.isForestAncestor_refl t
  exact (D.adj_iff (D.mem_bag_nodeOf x) (D.mem_bag_nodeOf y) hxy).mpr
    (D.isForestAncestor_linear hxt hyt)

/-- In a finite `ForestUCD`, the total number of bags (critical cliques of `G`) is at most
`2 * G.indepNum`. -/
theorem card_node_le_two_mul_indepNum [Finite V] (D : ForestUCD G) :
    Nat.card D.Node ≤ 2 * G.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype D.Node := Fintype.ofFinite D.Node
  let L : Finset D.Node := Finset.univ.filter D.IsLeaf
  let N : Finset D.Node := Finset.univ.filter (¬ D.IsLeaf ·)
  have hLN : L.card + N.card = Fintype.card D.Node := by
    have hdisj_LN : Disjoint L N := Finset.disjoint_left.mpr fun x hxL hxN ↦
      (Finset.mem_filter.mp hxN).2 (Finset.mem_filter.mp hxL).2
    have hunion : L ∪ N = Finset.univ := by
      ext x; simp [L, N, em]
    rw [← Finset.card_union_of_disjoint hdisj_LN, hunion, Finset.card_univ]
  let childrenFin (t : D.Node) : Finset D.Node := Finset.univ.filter (D.IsForestChild t)
  have h2N : 2 * N.card ≤ ∑ t ∈ N, (childrenFin t).card := by
    calc 2 * N.card = ∑ _ ∈ N, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ N, (childrenFin t).card := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hnot : ¬ D.IsLeaf t := (Finset.mem_filter.mp ht).2
        rw [D.isLeaf_iff_forall_not_isForestChild] at hnot
        push Not at hnot
        obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := D.exists_two_children_of_nonempty hnot
        have hsub : ({c₁, c₂} : Finset D.Node) ⊆ childrenFin t := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by assumption⟩
        exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
  have hdisj : (N : Set D.Node).PairwiseDisjoint childrenFin := fun t₁ _ t₂ _ hne ↦
    Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
      obtain ⟨c₁, ht₁, hs_c₁, hc₁⟩ := (Finset.mem_filter.mp hs₁).2
      obtain ⟨c₂, ht₂, hs_c₂, hc₂⟩ := (Finset.mem_filter.mp hs₂).2
      have hc : c₁ = c₂ := ConnectedComponent.eq_of_common_vertex hs_c₁ hs_c₂
      subst hc
      exact hne (congrArg Subtype.val (hc₁.unique_parent hc₂))
  have hsum_le : ∑ t ∈ N, (childrenFin t).card ≤ Fintype.card D.Node := by
    rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_univ _
  have hL_eq : L.card = G.indepNum := by
    rw [← D.card_leaves_eq_indepNum, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card]
  omega

end ForestUCD

/-- **Vertex Order Bound for Trivially Perfect Graphs** (Drange–Fomin–Pilipczuk–Villanger 2015;
Dumas–Perez 2018): if `G` is a finite trivially perfect graph in which every critical clique has
cardinality at most `c`, then `Nat.card V ≤ 2 * G.indepNum * c`. -/
theorem IsTriviallyPerfect.natCard_le_two_mul_indepNum_mul [Finite V] (hG : IsTriviallyPerfect G)
    (c : ℕ) (hc : ∀ K : Set V, IsCriticalClique G K → K.ncard ≤ c) :
    Nat.card V ≤ 2 * G.indepNum * c := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let D := hG.forestUCD
  let _ : Fintype D.Node := Fintype.ofFinite D.Node
  have hpart : Fintype.card V = ∑ t : D.Node, (Finset.univ.filter (· ∈ D.bag t)).card := by
    rw [← Finset.card_univ]
    refine (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := D.nodeOf) (fun _ _ ↦ Finset.mem_univ _)).trans ?_
    refine Finset.sum_congr rfl fun t _ ↦ congrArg Finset.card ?_
    ext v; simp [D.nodeOf_eq_iff]
  have hbag_le : ∀ t : D.Node, (Finset.univ.filter (· ∈ D.bag t)).card ≤ c := fun t ↦ by
    have hncard : (D.bag t).ncard = (Finset.univ.filter (· ∈ D.bag t)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    exact hncard ▸ hc (D.bag t) (D.isCriticalClique_bag t)
  have hnode_le : Fintype.card D.Node ≤ 2 * G.indepNum := by
    simpa [Nat.card_eq_fintype_card] using D.card_node_le_two_mul_indepNum
  rw [Nat.card_eq_fintype_card, hpart]
  calc ∑ t : D.Node, (Finset.univ.filter (· ∈ D.bag t)).card
      ≤ ∑ _ : D.Node, c := Finset.sum_le_sum fun t _ ↦ hbag_le t
    _ = Fintype.card D.Node * c := by simp
    _ ≤ 2 * G.indepNum * c := Nat.mul_le_mul_right c hnode_le

/-- `Fintype.card` version of `IsTriviallyPerfect.natCard_le_two_mul_indepNum_mul`. -/
theorem IsTriviallyPerfect.card_le_two_mul_indepNum_mul [Fintype V] (hG : IsTriviallyPerfect G)
    (c : ℕ) (hc : ∀ K : Set V, IsCriticalClique G K → K.ncard ≤ c) :
    Fintype.card V ≤ 2 * G.indepNum * c := by
  simpa [Nat.card_eq_fintype_card] using hG.natCard_le_two_mul_indepNum_mul c hc

end ExistenceAndBounds

/-! ### 5. Private tightness witness on `P₃ ≅ K₁ ⋈ (K₁ ⊕ K₁)` -/

section Witness

private abbrev p3Graph : SimpleGraph (Fin 3) := pathGraph 3

private theorem isTriviallyPerfect_p3Graph : IsTriviallyPerfect p3Graph :=
  isTriviallyPerfect_of_ncard_le_three (by simp [Nat.card_eq_fintype_card])

private theorem p3Graph_indepNum_eq_two : p3Graph.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨I, hI_ind, hI_card⟩ := p3Graph.exists_isNIndepSet_indepNum
    rw [← hI_card]
    by_contra! hgt
    have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by
      have hle := Finset.card_le_univ I
      have hcard3 : Fintype.card (Fin 3) = 3 := by decide
      omega)
    exact hI_ind (by simp [hI_univ] : (0 : Fin 3) ∈ ↑I) (by simp [hI_univ] : (1 : Fin 3) ∈ ↑I)
      (by decide) (by decide : p3Graph.Adj 0 1)
  · have hind : p3Graph.IsIndepSet ↑({0, 2} : Finset (Fin 3)) := by
      intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [(hne rfl).elim, by decide, by decide, (hne rfl).elim]
    simpa using hind.card_le_indepNum

private theorem p3Graph_order_bound_witness :
    Fintype.card (Fin 3) ≤ 2 * p3Graph.indepNum * 1 ∧ p3Graph.indepNum = 2 := by
  refine ⟨isTriviallyPerfect_p3Graph.card_le_two_mul_indepNum_mul 1 fun K hK ↦ ?_,
    p3Graph_indepNum_eq_two⟩
  obtain ⟨u, rfl⟩ := isCriticalClique_iff_exists_eq_twinClass.mp hK
  have hsing : {v : Fin 3 | AreClosedTwins p3Graph u v} = {u} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, areClosedTwins_iff_forall]
    fin_cases u <;> fin_cases v <;> decide
  simp [hsing]

end Witness

end PaperLib.SimpleGraph
