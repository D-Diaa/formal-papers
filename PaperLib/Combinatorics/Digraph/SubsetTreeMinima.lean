module

public import PaperLib.Combinatorics.Digraph.WeightedInForest

/-!
# Outgoing Restrictions, Subset-Tree Minima, and Rooted vs. Exiting Tree Families

This module develops outgoing restrictions of subdigraphs together with the families of
vertex-subset entering trees (`WeightedDigraph.rootedTreesAt`, `WeightedDigraph.rootedTrees`,
`WeightedDigraph.outTrees`) and their minimum weights and minimizing tree sets in a weighted
directed graph `WeightedDigraph V`:

1. **Outgoing restrictions (`Digraph.Subgraph.outRestrict`)**:
   - `Digraph.Subgraph.outRestrict H S`: subgraph containing all arcs of `H` outgoing from `S`
     together with `S ∩ H.verts` and the entry heads of those arcs.
   - Coincidence with `H.induce S` if and only if no arc of `H` leaves `S`, equality
     characterization for spanning subdigraphs, and compatibility with `Digraph.arcReplace`.
2. **Strict entering trees on subdigraphs (`Digraph.Subgraph.IsStrictInTree`)**:
   - `Digraph.Subgraph.IsStrictInTree T`: existence of a root vertex `r ∈ T.verts` at which `T.coe`
     is a strict rooted in-tree, equivalent to
     `T.verts.Nonempty ∧ T.coe.IsInForest ∧ T.coe.IsInTree`.
   - Spanning coercion (`T.spanningCoe.IsInForest`), root-set characterization, and component span.
3. **Subset tree families and minimum weights**:
   - `WeightedDigraph.rootedTreesAt W D q` (`\mathcal{T}^{\bullet q}_D`) and
     `WeightedDigraph.rootedTrees W D` (`\mathcal{T}^\bullet_D`), together with minimum weights
     `WeightedDigraph.minRootedTreeWeightAt` (`\lambda^{\bullet q}_D`) and
     `WeightedDigraph.minRootedTreeWeight` (`\lambda^\bullet_D`) and minimizing sets
     `WeightedDigraph.minRootedTreesAt`, `WeightedDigraph.minRootedTrees`.
   - `WeightedDigraph.outTrees W D` (`\mathcal{T}^\circ_D`): entering trees with root outside `D`
     whose restriction to `D` belongs to `WeightedDigraph.rootedTrees W D`, with minimum weight
     `WeightedDigraph.minOutTreeWeight` (`\lambda^\circ_D`) and minimizing set
     `WeightedDigraph.minOutTrees`.
   - Weight-decomposition formula `WeightedDigraph.minOutTreeWeight_eq_iInf` and component tree
     optimality `WeightedDigraph.minRootedTreeWeight_eq_of_mem_minKInForests`.

## Main declarations

- `Digraph.Subgraph.outRestrict`, `Digraph.Subgraph.IsStrictInTree`
- `WeightedDigraph.rootedTreesAt`, `WeightedDigraph.rootedTrees`, `WeightedDigraph.outTrees`
- `WeightedDigraph.minRootedTreeWeightAt`, `WeightedDigraph.minRootedTreeWeight`,
  `WeightedDigraph.minOutTreeWeight`
- `WeightedDigraph.minRootedTreesAt`, `WeightedDigraph.minRootedTrees`,
  `WeightedDigraph.minOutTrees`
- `WeightedDigraph.minRootedTreeWeight_eq_of_mem_minKInForests`,
  `WeightedDigraph.minOutTreeWeight_eq_iInf`
-/

public section

open Finset Function Relation

private lemma subgraphFinite {V : Type*} [Finite V] {D : Digraph V} : Finite D.Subgraph :=
  Finite.of_injective (fun H : D.Subgraph ↦ (H.verts, H.Adj)) fun _ _ h ↦
    Digraph.Subgraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

namespace Digraph

section OutRestrict
variable {V : Type*} {D : Digraph V}

/-- Outgoing restriction `H|_{↑ S}` of a subdigraph `H : D.Subgraph` onto `S : Set V`, keeping all
arcs of `H` whose tails belong to `S` and restricting vertices to `(H.verts ∩ S) ∪ outImage S`. -/
def Subgraph.outRestrict (H : D.Subgraph) (S : Set V) : D.Subgraph where
  verts := (H.verts ∩ S) ∪ H.spanningCoe.outImage S
  Adj u v := u ∈ S ∧ H.Adj u v
  adj_sub h := H.adj_sub h.2
  head_vert h := Or.inl ⟨H.head_vert h.2, h.1⟩
  tail_vert h := Or.inr ⟨_, h.1, h.2⟩

lemma Subgraph.outRestrict_def (H : D.Subgraph) (S : Set V) :
    H.outRestrict S =
      ⟨(H.verts ∩ S) ∪ H.spanningCoe.outImage S, fun u v ↦ u ∈ S ∧ H.Adj u v,
        fun h ↦ H.adj_sub h.2, fun h ↦ Or.inl ⟨H.head_vert h.2, h.1⟩,
        fun h ↦ Or.inr ⟨_, h.1, h.2⟩⟩ := by
  unfold Subgraph.outRestrict; rfl

@[simp] theorem Subgraph.outRestrict_verts (H : D.Subgraph) (S : Set V) :
    (H.outRestrict S).verts = (H.verts ∩ S) ∪ H.spanningCoe.outImage S := by
  unfold Subgraph.outRestrict; rfl

@[simp, grind =] theorem Subgraph.outRestrict_adj (H : D.Subgraph) (S : Set V) (u v : V) :
    (H.outRestrict S).Adj u v ↔ u ∈ S ∧ H.Adj u v := by
  unfold Subgraph.outRestrict; rfl

/-- An outgoing restriction `H.outRestrict S` lies below `H` in `D.Subgraph`. -/
theorem Subgraph.outRestrict_le (H : D.Subgraph) (S : Set V) : H.outRestrict S ≤ H := by
  refine ⟨Set.union_subset Set.inter_subset_left ?_,
    fun _ _ h ↦ (outRestrict_adj H S _ _).mp h |>.2⟩
  rintro v ⟨u, _, huv⟩
  exact H.tail_vert huv

/-- Outgoing restriction of `toSubgraph hF` (`F ≤ D`) has vertex set `S ∪ F.outImage S`. -/
theorem toSubgraph_outRestrict_verts {F : Digraph V} (hF : F ≤ D) (S : Set V) :
    ((toSubgraph hF).outRestrict S).verts = S ∪ F.outImage S := by
  simp [Subgraph.outRestrict_verts]

/-- Outgoing restriction of `toSubgraph hF` (`F ≤ D`) has adjacency `u ∈ S ∧ F.Adj u v`. -/
theorem toSubgraph_outRestrict_adj {F : Digraph V} (hF : F ≤ D) (S : Set V) (u v : V) :
    ((toSubgraph hF).outRestrict S).Adj u v ↔ u ∈ S ∧ F.Adj u v := by
  simp

/-- `H.outRestrict S` coincides with `H.induce S` if and only if no arc of `H` leaves `S`. -/
theorem Subgraph.outRestrict_eq_induce_iff (H : D.Subgraph) (S : Set V) :
    H.outRestrict S = H.induce S ↔ H.spanningCoe.extBoundary S = ∅ := by
  constructor
  · intro heq
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_extBoundary_iff] at hy
    have hy_in : y ∈ (H.outRestrict S).verts := by
      rw [outRestrict_verts]
      exact Or.inr hy.1
    rw [heq, induce_verts] at hy_in
    exact hy.2 hy_in.2
  · intro hemp
    have hsub : H.spanningCoe.outImage S ⊆ S := by
      intro y hy
      by_contra hyS
      have hbad : y ∈ H.spanningCoe.extBoundary S := mem_extBoundary_iff.mpr ⟨hy, hyS⟩
      rw [hemp] at hbad
      exact hbad
    ext x y
    · simp only [outRestrict_verts, induce_verts, Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro (h | ⟨u, huS, huv⟩)
        · exact h
        · exact ⟨H.tail_vert huv, hsub ⟨u, huS, huv⟩⟩
      · exact Or.inl
    · simp only [outRestrict_adj, induce_adj]
      exact ⟨fun ⟨hx, hxy⟩ ↦ ⟨hx, hsub ⟨x, hx, hxy⟩, hxy⟩, fun ⟨hx, _, hxy⟩ ↦ ⟨hx, hxy⟩⟩

/-- For spanning `F ≤ D`, `(toSubgraph hF).outRestrict S = (toSubgraph hF).induce S` iff
`F.extBoundary S = ∅`. -/
theorem toSubgraph_outRestrict_eq_induce_iff {F : Digraph V} (hF : F ≤ D) (S : Set V) :
    (toSubgraph hF).outRestrict S = (toSubgraph hF).induce S ↔ F.extBoundary S = ∅ :=
  (toSubgraph hF).outRestrict_eq_induce_iff S

/-- Equality of outgoing restrictions of two spanning subdigraphs `F₁, F₂ ≤ D` onto `S` is
equivalent to vertexwise agreement of outgoing adjacency on `S`. -/
theorem toSubgraph_outRestrict_eq_iff {F₁ F₂ : Digraph V} (h₁ : F₁ ≤ D) (h₂ : F₂ ≤ D)
    (S : Set V) :
    (toSubgraph h₁).outRestrict S = (toSubgraph h₂).outRestrict S ↔
      ∀ u ∈ S, F₁.Adj u = F₂.Adj u := by
  constructor
  · intro heq u huS
    ext v
    have h : ((toSubgraph h₁).outRestrict S).Adj u v ↔ ((toSubgraph h₂).outRestrict S).Adj u v :=
      iff_of_eq (congrFun (congrFun (congrArg Subgraph.Adj heq) u) v)
    simp only [toSubgraph_outRestrict_adj] at h
    exact ⟨fun huv ↦ (h.mp ⟨huS, huv⟩).2, fun huv ↦ (h.mpr ⟨huS, huv⟩).2⟩
  · intro hadj
    ext x y
    · simp only [toSubgraph_outRestrict_verts, Set.mem_union, mem_outImage_iff]
      constructor
      · rintro (hx | ⟨u, huS, huv⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨u, huS, (hadj u huS) ▸ huv⟩
      · rintro (hx | ⟨u, huS, huv⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨u, huS, (hadj u huS).symm ▸ huv⟩
    · simp only [toSubgraph_outRestrict_adj]
      exact ⟨fun ⟨hx, hxy⟩ ↦ ⟨hx, (hadj x hx) ▸ hxy⟩,
        fun ⟨hx, hxy⟩ ↦ ⟨hx, (hadj x hx).symm ▸ hxy⟩⟩

/-- Equal outgoing restrictions onto `S` imply equal induced subgraphs on `S`. -/
theorem Subgraph.induce_eq_of_outRestrict_eq {H₁ H₂ : D.Subgraph} {S : Set V}
    (heq : H₁.outRestrict S = H₂.outRestrict S) : H₁.induce S = H₂.induce S := by
  ext x y
  · simp only [induce_verts, Set.mem_inter_iff]
    have hx := Set.ext_iff.mp (congrArg Subgraph.verts heq) x
    simp only [outRestrict_verts, Set.mem_union, Set.mem_inter_iff] at hx
    by_cases hxS : x ∈ S
    · constructor <;> rintro ⟨hxH, -⟩
      · rcases hx.mp (Or.inl ⟨hxH, hxS⟩) with hx2 | ⟨u, _, hux⟩
        · exact hx2
        · exact ⟨H₂.tail_vert hux, hxS⟩
      · rcases hx.mpr (Or.inl ⟨hxH, hxS⟩) with hx1 | ⟨u, _, hux⟩
        · exact hx1
        · exact ⟨H₁.tail_vert hux, hxS⟩
    · simp [hxS]
  · simp only [induce_adj]
    have ha : (H₁.outRestrict S).Adj x y ↔ (H₂.outRestrict S).Adj x y :=
      iff_of_eq (congrFun (congrFun (congrArg Subgraph.Adj heq) x) y)
    simp only [outRestrict_adj] at ha
    exact ⟨fun ⟨hx, hy, hxy⟩ ↦ ⟨hx, hy, (ha.mp ⟨hx, hxy⟩).2⟩,
      fun ⟨hx, hy, hxy⟩ ↦ ⟨hx, hy, (ha.mpr ⟨hx, hxy⟩).2⟩⟩

/-- Arc replacement on `S` produces the outgoing restriction of the donor graph onto `S`. -/
theorem toSubgraph_outRestrict_arcReplace {F G : Digraph V} (hF : F ≤ D) (hG : G ≤ D)
    (S : Set V) :
    (toSubgraph (arcReplace_le hF hG S)).outRestrict S = (toSubgraph hG).outRestrict S :=
  (toSubgraph_outRestrict_eq_iff (arcReplace_le hF hG S) hG S).mpr fun _ hu ↦
    adj_arcReplace_eq_of_mem hu

/-- Arc replacement on `S` preserves the outgoing restriction onto any subset `T ⊆ Sᶜ`. -/
theorem toSubgraph_outRestrict_arcReplace_compl {F G : Digraph V} (hF : F ≤ D) (hG : G ≤ D)
    {S T : Set V} (hTS : Disjoint T S) :
    (toSubgraph (arcReplace_le hF hG S)).outRestrict T = (toSubgraph hF).outRestrict T :=
  (toSubgraph_outRestrict_eq_iff (arcReplace_le hF hG S) hF T).mpr fun _ hu ↦
    adj_arcReplace_eq_of_not_mem (Set.disjoint_left.mp hTS hu)

/-- Outgoing restriction of `T : D.Subgraph` restricted to `S` preserves `T.induce S`. -/
theorem Subgraph.induce_outRestrict (H : D.Subgraph) (S : Set V) :
    (H.outRestrict S).induce S = H.induce S := by
  ext x y
  · simp only [induce_verts, outRestrict_verts]
    constructor
    · rintro ⟨(⟨hxH, _⟩ | ⟨u, _, hux⟩), hxS⟩
      · exact ⟨hxH, hxS⟩
      · exact ⟨H.tail_vert hux, hxS⟩
    · rintro ⟨hxH, hxS⟩
      exact ⟨Or.inl ⟨hxH, hxS⟩, hxS⟩
  · simp only [induce_adj, outRestrict_adj]
    tauto

end OutRestrict

section StrictInTree
variable {V : Type*} {D : Digraph V}

/-- A subdigraph `T : D.Subgraph` is a strict entering tree if its vertex set admits a root `r` at
which `T.coe` is a strict rooted in-tree. -/
def Subgraph.IsStrictInTree (T : D.Subgraph) : Prop :=
  ∃ r : T.verts, T.coe.IsStrictRootedInTree r

lemma Subgraph.isStrictInTree_def (T : D.Subgraph) :
    T.IsStrictInTree = ∃ r : T.verts, T.coe.IsStrictRootedInTree r := by
  unfold Subgraph.IsStrictInTree; rfl

theorem Subgraph.isStrictInTree_iff {T : D.Subgraph} :
    T.IsStrictInTree ↔ ∃ r : T.verts, T.coe.IsStrictRootedInTree r := by
  rw [Subgraph.isStrictInTree_def]

theorem Subgraph.IsStrictInTree.nonempty {T : D.Subgraph} (hT : T.IsStrictInTree) :
    T.verts.Nonempty :=
  let ⟨r, _⟩ := Subgraph.isStrictInTree_iff.mp hT; ⟨r.1, r.2⟩

theorem Subgraph.IsStrictInTree.isInTree {T : D.Subgraph} (hT : T.IsStrictInTree) :
    T.coe.IsInTree :=
  let ⟨_, hr⟩ := Subgraph.isStrictInTree_iff.mp hT; hr.isInTree

private lemma arrowWalk_coe_of_spanningCoe {T : D.Subgraph} {u v : V}
    (huv : TransGen T.spanningCoe.Adj u v) :
    ∃ (hu : u ∈ T.verts) (hv : v ∈ T.verts), TransGen T.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction huv with
  | single hab =>
    exact ⟨T.head_vert hab, T.tail_vert hab, TransGen.single hab⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hu, hb, h1⟩ := ih
    exact ⟨hu, T.tail_vert hbc, TransGen.tail h1 hbc⟩

/-- `T.spanningCoe` is an entering forest if and only if `T.coe` is an entering forest. -/
theorem Subgraph.isInForest_spanningCoe_iff (T : D.Subgraph) :
    T.spanningCoe.IsInForest ↔ T.coe.IsInForest := by
  rw [Digraph.isInForest_iff, Digraph.isInForest_iff]
  constructor
  · intro hT
    refine ⟨fun ⟨u, hu⟩ hcyc ↦ hT.1 u ?_, fun ⟨u, hu⟩ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h₁ h₂ ↦ ?_⟩
    · clear hT
      have lift : ∀ {x y : T.verts}, TransGen T.coe.Adj x y →
          TransGen T.spanningCoe.Adj x.1 y.1 := fun {x y} hxy ↦ by
        induction hxy with
        | single hab => exact TransGen.single hab
        | tail _ hb ih => exact TransGen.tail ih hb
      exact lift hcyc
    · exact Subtype.ext (hT.2 u v₁ v₂ h₁ h₂)
  · intro hT
    refine ⟨fun u hcyc ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
    · obtain ⟨hu, _, hc⟩ := arrowWalk_coe_of_spanningCoe hcyc
      exact hT.1 ⟨u, hu⟩ hc
    · exact congrArg Subtype.val
        (hT.2 ⟨u, T.head_vert h₁⟩ ⟨v₁, T.tail_vert h₁⟩ ⟨v₂, T.tail_vert h₂⟩ h₁ h₂)

theorem Subgraph.IsStrictInTree.isInForest_coe {T : D.Subgraph} (hT : T.IsStrictInTree) :
    T.coe.IsInForest := by
  obtain ⟨r, hr⟩ := Subgraph.isStrictInTree_iff.mp hT
  exact Digraph.isInForest_iff.mpr ⟨hr.isAcyclic, fun _ _ _ h₁ h₂ ↦ hr.eq_of_adj_left h₁ h₂⟩

theorem Subgraph.IsStrictInTree.isInForest_spanningCoe {T : D.Subgraph} (hT : T.IsStrictInTree) :
    T.spanningCoe.IsInForest :=
  T.isInForest_spanningCoe_iff.mpr hT.isInForest_coe

/-- On finite types, `T.IsStrictInTree` is equivalent to `T.verts.Nonempty`, `T.coe.IsInForest`,
and `T.coe.IsInTree`. -/
theorem Subgraph.isStrictInTree_iff_isInForest_and_isInTree [Finite V] {T : D.Subgraph} :
    T.IsStrictInTree ↔ T.verts.Nonempty ∧ T.coe.IsInForest ∧ T.coe.IsInTree := by
  constructor
  · intro hT
    exact ⟨hT.nonempty, hT.isInForest_coe, hT.isInTree⟩
  · rintro ⟨hne, hF, htree⟩
    have hind : (T.spanningCoe.induce T.verts).IsInTree := by
      have heq : T.spanningCoe.induce T.verts = T.coe := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp [Digraph.induce_adj, Subgraph.coe_adj, Subgraph.spanningCoe_adj]
      rwa [heq]
    have hspanF : T.spanningCoe.IsInForest := T.isInForest_spanningCoe_iff.mpr hF
    obtain ⟨r, hr⟩ := ((hspanF.induce_isInTree_tfae hne).out 1 2).mp hind
    have heq : T.coe = T.spanningCoe.induce T.verts := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp [Digraph.induce_adj, Subgraph.coe_adj, Subgraph.spanningCoe_adj]
    rw [Subgraph.isStrictInTree_iff]
    exact ⟨r, by rwa [← heq] at hr⟩

private lemma coe_isStrictRootedInTree_of_induce {F : Digraph V} (hF : F ≤ D) (hF_in : F.IsInForest)
    {S : Set V} {q : V} (hq : q ∈ S) (hsink : (F.induce S).IsSink ⟨q, hq⟩)
    (hreach : ∀ u (hu : u ∈ S), ReflTransGen (F.induce S).Adj ⟨u, hu⟩ ⟨q, hq⟩) :
    let T := (toSubgraph hF).induce S
    T.coe.IsStrictRootedInTree ⟨q, by simp [T, Subgraph.induce_verts, hq]⟩ := by
  intro T
  have hT_verts : T.verts = S := by simp [T, Subgraph.induce_verts]
  have hT_forest : T.coe.IsInForest :=
    T.isInForest_spanningCoe_iff.mp (hF_in.anti fun _ _ h ↦ h.2.2)
  refine ⟨hT_forest.isLoopless, fun ⟨w, hw⟩ hqw ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hwS : w ∈ S := by
      have h := hw
      simp only [T, Subgraph.induce_verts] at h
      exact h.2
    have hqw' : F.Adj q w := hqw.2.2
    exact hsink ⟨w, hwS⟩ (F.induce_adj.mpr hqw')
  · have hlift : ∀ a : S, ReflTransGen (F.induce S).Adj a ⟨q, hq⟩ →
        ReflTransGen T.coe.Adj ⟨a.1, by simp [T, Subgraph.induce_verts, a.2]⟩
          ⟨q, by simp [T, Subgraph.induce_verts, hq]⟩ := fun a ha ↦ by
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head x y hxy _ ih =>
        have hxy' : F.Adj x.1 y.1 := F.induce_adj.mp hxy
        exact .head (⟨x.2, y.2, hxy'⟩ :
          T.coe.Adj ⟨x.1, by simp [T, Subgraph.induce_verts, x.2]⟩
            ⟨y.1, by simp [T, Subgraph.induce_verts, y.2]⟩) ih
    have huS : u ∈ S := by
      have h := hu
      simp only [T, Subgraph.induce_verts] at h
      exact h.2
    have hreach_T := hlift ⟨u, huS⟩ (hreach u huS)
    obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hreach_T
    exact ⟨p, trivial, fun p' _ ↦ hT_forest.eq_of_arrowWalk p' p⟩

/-- An induced subdigraph `(toSubgraph hF).induce S` of a finite entering forest `F ≤ D` satisfies
`IsStrictInTree` iff `S.Nonempty` and `(F.induce S).IsInTree`. -/
theorem toSubgraph_induce_isStrictInTree_iff [Finite V] {F : Digraph V} (hF : F ≤ D)
    (hF_in : F.IsInForest) (S : Set V) :
    ((toSubgraph hF).induce S).IsStrictInTree ↔ S.Nonempty ∧ (F.induce S).IsInTree := by
  constructor
  · intro hT
    obtain ⟨r, hr⟩ := Subgraph.isStrictInTree_iff.mp hT
    have hrS : r.1 ∈ S := by
      have h := r.2
      simp only [Subgraph.induce_verts] at h
      exact h.2
    have hS : S.Nonempty := ⟨r.1, hrS⟩
    refine ⟨hS, (hF_in.induce_isInTree_iff_existsUnique_sink hS).mpr ⟨⟨r.1, hrS⟩, ?_, ?_⟩⟩
    · intro ⟨w, hw⟩ hrw
      have hwT : w ∈ ((toSubgraph hF).induce S).verts := by simp [Subgraph.induce_verts, hw]
      have hrw' : F.Adj r.1 w := F.induce_adj.mp hrw
      exact hr.isSink ⟨w, hwT⟩ ⟨hrS, hw, hrw'⟩
    · intro ⟨u, hu⟩ husink
      have huT : u ∈ ((toSubgraph hF).induce S).verts := by simp [Subgraph.induce_verts, hu]
      obtain ⟨p, -, _⟩ := hr.2.2 ⟨u, huT⟩
      have hreach := nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head _ w huw _ =>
        have hwS : w.1 ∈ S := by
          have h := w.2
          simp only [Subgraph.induce_verts] at h
          exact h.2
        have huw' : F.Adj u w.1 := huw.2.2
        exact (husink ⟨w.1, hwS⟩ (F.induce_adj.mpr huw')).elim
  · rintro ⟨hS, htree⟩
    obtain ⟨q, hqsink, hquniq⟩ := (hF_in.induce_isInTree_iff_existsUnique_sink hS).mp htree
    have hreach : ∀ u (hu : u ∈ S), ReflTransGen (F.induce S).Adj ⟨u, hu⟩ q := fun u hu ↦ by
      have hFi := hF_in.induce S
      have hroot : (F.induce S).inForestRoot ⟨u, hu⟩ = q :=
        hquniq _ (hFi.inForestRoot_isSink ⟨u, hu⟩)
      exact hroot ▸ hFi.reflTransGen_inForestRoot ⟨u, hu⟩
    rw [Subgraph.isStrictInTree_iff]
    exact ⟨⟨q.1, by simp [Subgraph.induce_verts, q.2]⟩,
      coe_isStrictRootedInTree_of_induce hF hF_in q.2 hqsink hreach⟩

/-- For a strict entering tree `T` with root `r : T.verts`, `T.spanningCoe.inForestRoots` equals
`T.vertsᶜ ∪ {r.1}` and `T.spanningCoe.inSubtreeVerts r.1 = T.verts`. -/
theorem Subgraph.inForestRoots_spanningCoe_of_isStrictRootedInTree {T : D.Subgraph}
    {r : T.verts} (hr : T.coe.IsStrictRootedInTree r) :
    T.spanningCoe.inForestRoots = T.vertsᶜ ∪ {r.1} ∧
      T.spanningCoe.inSubtreeVerts r.1 = T.verts := by
  have hr_uniq : ∀ s : T.verts, T.coe.IsSink s → s = r := fun s hs ↦ by
    obtain ⟨p, -, _⟩ := hr.2.2 s
    have hreach := nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head _ w hsw _ => exact (hs w hsw).elim
  constructor
  · ext u
    simp only [mem_inForestRoots_iff, isSink_iff, spanningCoe_adj, Set.mem_union,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      by_cases huT : u ∈ T.verts
      · exact Or.inr (congrArg Subtype.val
          (hr_uniq ⟨u, huT⟩ fun w hw ↦ hu w.1 hw))
      · exact Or.inl huT
    · rintro (huT | rfl) w hw
      · exact huT (T.head_vert hw)
      · exact hr.isSink ⟨w, T.tail_vert hw⟩ hw
  · ext u
    simp only [mem_inSubtreeVerts_iff]
    constructor
    · intro hu
      cases hu using Relation.ReflTransGen.head_induction_on with
      | refl => exact r.2
      | @head _ _ hab _ => exact T.head_vert hab
    · intro hu
      obtain ⟨p, -, _⟩ := hr.2.2 ⟨u, hu⟩
      have hreach : ReflTransGen T.coe.Adj ⟨u, hu⟩ r :=
        nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
      have lift : ∀ x : T.verts, ReflTransGen T.coe.Adj x r →
          ReflTransGen T.spanningCoe.Adj x.1 r.1 := fun x hx ↦ by
        induction hx using Relation.ReflTransGen.head_induction_on with
        | refl => exact .refl
        | @head a b hab _ ih => exact .head hab ih
      exact lift ⟨u, hu⟩ hreach

end StrictInTree

end Digraph

namespace WeightedDigraph
variable {V : Type*}

section SubsetTrees

/-- Family `T^{\bullet q}_D` of entering trees on `D : Set V` inside `W.graph` rooted at `q`. -/
def rootedTreesAt (W : WeightedDigraph V) (D : Set V) (q : V) : Set W.graph.Subgraph :=
  {T | T.verts = D ∧ ∃ hq : q ∈ T.verts, T.coe.IsStrictRootedInTree ⟨q, hq⟩}

lemma rootedTreesAt_def (W : WeightedDigraph V) (D : Set V) (q : V) :
    W.rootedTreesAt D q =
      {T | T.verts = D ∧ ∃ hq : q ∈ T.verts, T.coe.IsStrictRootedInTree ⟨q, hq⟩} := by
  unfold rootedTreesAt; rfl

@[simp] theorem mem_rootedTreesAt_iff {W : WeightedDigraph V} {D : Set V} {q : V}
    {T : W.graph.Subgraph} :
    T ∈ W.rootedTreesAt D q ↔
      T.verts = D ∧ ∃ hq : q ∈ T.verts, T.coe.IsStrictRootedInTree ⟨q, hq⟩ := by
  rw [rootedTreesAt_def]; rfl

/-- Family `T^\bullet_D` of entering trees in `W.graph` with vertex set `D`. -/
def rootedTrees (W : WeightedDigraph V) (D : Set V) : Set W.graph.Subgraph :=
  {T | T.verts = D ∧ T.IsStrictInTree}

lemma rootedTrees_def (W : WeightedDigraph V) (D : Set V) :
    W.rootedTrees D = {T | T.verts = D ∧ T.IsStrictInTree} := by
  unfold rootedTrees; rfl

@[simp] theorem mem_rootedTrees_iff {W : WeightedDigraph V} {D : Set V}
    {T : W.graph.Subgraph} :
    T ∈ W.rootedTrees D ↔ T.verts = D ∧ T.IsStrictInTree := by
  rw [rootedTrees_def]; rfl

/-- `W.rootedTrees D = ⋃ q ∈ D, W.rootedTreesAt D q`. -/
theorem rootedTrees_eq_biUnion (W : WeightedDigraph V) (D : Set V) :
    W.rootedTrees D = ⋃ q ∈ D, W.rootedTreesAt D q := by
  ext T
  simp only [mem_rootedTrees_iff, Set.mem_iUnion, mem_rootedTreesAt_iff,
    Digraph.Subgraph.isStrictInTree_iff]
  constructor
  · rintro ⟨hverts, ⟨r, hr⟩⟩
    exact ⟨r.1, hverts ▸ r.2, hverts, r.2, hr⟩
  · rintro ⟨q, _, hverts, hq, hr⟩
    exact ⟨hverts, ⟨q, hq⟩, hr⟩

theorem rootedTreesAt_subset_rootedTrees (W : WeightedDigraph V) (D : Set V) (q : V) :
    W.rootedTreesAt D q ⊆ W.rootedTrees D := by
  rw [rootedTrees_eq_biUnion]
  intro T hT
  obtain ⟨hverts, hq, _⟩ := mem_rootedTreesAt_iff.mp hT
  exact Set.mem_biUnion (hverts ▸ hq) hT

/-- Family `T^\circ_D` of entering trees in `W.graph` with vertex set `insert r D` (`r ∉ D`),
rooted at `r`, whose restriction `T.induce D` belongs to `W.rootedTrees D`. -/
def outTrees (W : WeightedDigraph V) (D : Set V) : Set W.graph.Subgraph :=
  {T | ∃ r ∉ D, T.verts = insert r D ∧
    (∃ hr : r ∈ T.verts, T.coe.IsStrictRootedInTree ⟨r, hr⟩) ∧
    T.induce D ∈ W.rootedTrees D}

lemma outTrees_def (W : WeightedDigraph V) (D : Set V) :
    W.outTrees D =
      {T | ∃ r ∉ D, T.verts = insert r D ∧
        (∃ hr : r ∈ T.verts, T.coe.IsStrictRootedInTree ⟨r, hr⟩) ∧
        T.induce D ∈ W.rootedTrees D} := by
  unfold outTrees; rfl

@[simp] theorem mem_outTrees_iff {W : WeightedDigraph V} {D : Set V} {T : W.graph.Subgraph} :
    T ∈ W.outTrees D ↔ ∃ r ∉ D, T.verts = insert r D ∧
      (∃ hr : r ∈ T.verts, T.coe.IsStrictRootedInTree ⟨r, hr⟩) ∧
      T.induce D ∈ W.rootedTrees D := by
  rw [outTrees_def]; rfl

/-- Every `T ∈ W.rootedTrees D` satisfies `T.outRestrict D = T`. -/
theorem outRestrict_eq_self_of_mem_rootedTrees {W : WeightedDigraph V} {D : Set V}
    {T : W.graph.Subgraph} (hT : T ∈ W.rootedTrees D) : T.outRestrict D = T := by
  obtain ⟨hverts, _⟩ := mem_rootedTrees_iff.mp hT
  ext u v
  · simp only [Digraph.Subgraph.outRestrict_verts, hverts, Set.inter_self, Set.mem_union,
      Digraph.mem_outImage_iff]
    exact ⟨fun h ↦ h.elim id fun ⟨_, _, huv⟩ ↦ hverts ▸ T.tail_vert huv, Or.inl⟩
  · simp only [Digraph.Subgraph.outRestrict_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hverts ▸ T.head_vert h, h⟩⟩

/-- Every `T ∈ W.outTrees D` has `D.Nonempty`, `T.IsStrictInTree`, `T.outRestrict D = T`, and
unique exit arc `(q, r)` from the root `q` of `T.induce D` to the root `r` of `T`. -/
theorem outTrees_properties {W : WeightedDigraph V} {D : Set V} {T : W.graph.Subgraph}
    (hT : T ∈ W.outTrees D) :
    ∃ r ∉ D, T.verts = insert r D ∧ T.IsStrictInTree ∧
      (T.induce D ∈ W.rootedTrees D ∧ ∃ q ∈ D,
        (∃ hq' : q ∈ (T.induce D).verts, (T.induce D).coe.IsStrictRootedInTree ⟨q, hq'⟩) ∧
        T.Adj q r ∧ ∀ u v, T.Adj u v → u ∈ D ∧ (v ∈ D ∨ (u = q ∧ v = r))) ∧
      T.outRestrict D = T := by
  obtain ⟨r, hrD, hverts, ⟨hrT, hroot⟩, hind⟩ := mem_outTrees_iff.mp hT
  obtain ⟨hind_verts, ⟨q, hq_tree⟩⟩ := mem_rootedTrees_iff.mp hind
  have hqD : q.1 ∈ D := by
    have h := q.2
    simp only [Digraph.Subgraph.induce_verts] at h
    exact h.2
  have hq_ne_r : q.1 ≠ r := fun h ↦ hrD (h ▸ hqD)
  have hq_T : q.1 ∈ T.verts := by simp [hverts, hqD]
  have hq_not_sink : ¬ T.coe.IsSink ⟨q.1, hq_T⟩ := by
    intro hsink
    rw [Digraph.isSink_iff] at hsink
    obtain ⟨p, -, _⟩ := hroot.2.2 ⟨q.1, hq_T⟩
    have hreach := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact hq_ne_r rfl
    | @head _ y hqy _ => exact hsink y hqy
  rw [Digraph.isSink_iff] at hq_not_sink
  push Not at hq_not_sink
  obtain ⟨⟨y, hyT⟩, hqy⟩ := hq_not_sink
  have hy_eq : y = r := by
    have hyIns : y ∈ insert r D := by simpa [hverts] using hyT
    rcases hyIns with rfl | hyD
    · rfl
    · have hy_ind : y ∈ (T.induce D).verts := by rw [hind_verts]; exact hyD
      exact False.elim (hq_tree.isSink ⟨y, hy_ind⟩
        ((Digraph.Subgraph.induce_adj T D q.1 y).mpr ⟨hqD, hyD, hqy⟩))
  rcases hy_eq with rfl
  have hT_out : ∀ u v, T.Adj u v → u ∈ D ∧ (v ∈ D ∨ (u = q.1 ∧ v = y)) := by
    intro u v huv
    have huT : u ∈ insert y D := by simpa [hverts] using T.head_vert huv
    have hu_ne : u ≠ y := fun h ↦ hroot.isSink ⟨v, T.tail_vert huv⟩ (h ▸ huv)
    have huD : u ∈ D := huT.resolve_left hu_ne
    have hvT : v ∈ insert y D := by simpa [hverts] using T.tail_vert huv
    rcases hvT with hvy | hvD
    · refine ⟨huD, Or.inr ⟨?_, hvy⟩⟩
      have hu_ind : u ∈ (T.induce D).verts := by rw [hind_verts]; exact huD
      have hu_sink : (T.induce D).coe.IsSink ⟨u, hu_ind⟩ := fun ⟨w, hw⟩ huw ↦ by
        have hwD : w ∈ D := by rw [← hind_verts]; exact hw
        have huw' : T.Adj u w := ((Digraph.Subgraph.induce_adj T D u w).mp huw).2.2
        have hw_T : w ∈ T.verts := by simp [hverts, hwD]
        have hu_T : u ∈ T.verts := by simp [hverts, huD]
        have huy : T.Adj u y := hvy ▸ huv
        have hwy : w = y := congrArg Subtype.val
          (hroot.eq_of_adj_left (u := ⟨u, hu_T⟩) (v₁ := ⟨w, hw_T⟩) (v₂ := ⟨y, hrT⟩) huw' huy)
        exact hrD (hwy ▸ hwD)
      rw [Digraph.isSink_iff] at hu_sink
      obtain ⟨p, -, _⟩ := hq_tree.2.2 ⟨u, hu_ind⟩
      have hreach := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head _ z huz _ => exact (hu_sink z huz).elim
    · exact ⟨huD, Or.inl hvD⟩
  have hrest : T.outRestrict D = T := by
    ext u v
    · simp only [Digraph.Subgraph.outRestrict_verts, Set.mem_union, Set.mem_inter_iff,
        Digraph.mem_outImage_iff]
      constructor
      · rintro (⟨huT, _⟩ | ⟨x, _, hxv⟩)
        · exact huT
        · exact T.tail_vert hxv
      · intro huT
        have huIns : u ∈ insert y D := by simpa [hverts] using huT
        rcases huIns with rfl | huD
        · exact Or.inr ⟨q.1, hqD, hqy⟩
        · exact Or.inl ⟨huT, huD⟩
    · simp only [Digraph.Subgraph.outRestrict_adj]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hT_out u v h).1, h⟩⟩
  exact ⟨y, hrD, hverts, ⟨⟨y, hrT⟩, hroot⟩,
    ⟨hind, q.1, hqD, ⟨q.2, hq_tree⟩, hqy, hT_out⟩, hrest⟩

/-- Every `T ∈ W.outTrees D` satisfies `T.outRestrict D = T`. -/
theorem outRestrict_eq_self_of_mem_outTrees {W : WeightedDigraph V} {D : Set V}
    {T : W.graph.Subgraph} (hT : T ∈ W.outTrees D) : T.outRestrict D = T := by
  obtain ⟨_, _, _, _, _, hrest⟩ := outTrees_properties hT
  exact hrest

/-- If `F ≤ W.graph` is an entering forest whose induced subdigraph on `D` is a tree and whose
roots are disjoint from `D`, then `(Digraph.toSubgraph hF).outRestrict D ∈ W.outTrees D`. -/
theorem outRestrict_mem_outTrees_of_induce_isInTree [Finite V] {W : WeightedDigraph V}
    {F : Digraph V} (hF : F ≤ W.graph) (hF_in : F.IsInForest) {D : Set V} (hD : D.Nonempty)
    (htree : (F.induce D).IsInTree) (hdisj : Disjoint F.inForestRoots D) :
    (Digraph.toSubgraph hF).outRestrict D ∈ W.outTrees D := by
  obtain ⟨q, hq_sink, hq_uniq⟩ := (hF_in.induce_isInTree_iff_existsUnique_sink hD).mp htree
  have hq_not_root : q.1 ∉ F.inForestRoots := Set.disjoint_right.mp hdisj q.2
  rw [Digraph.mem_inForestRoots_iff, Digraph.isSink_iff] at hq_not_root
  push Not at hq_not_root
  obtain ⟨r, hqr⟩ := hq_not_root
  have hrD : r ∉ D := fun hr ↦ hq_sink ⟨r, hr⟩ (F.induce_adj.mpr hqr)
  let T := (Digraph.toSubgraph hF).outRestrict D
  have hreach_q : ∀ (u : V) (hu : u ∈ D), ReflTransGen (F.induce D).Adj ⟨u, hu⟩ q := fun u hu ↦ by
    have hFi := hF_in.induce D
    have hroot : (F.induce D).inForestRoot ⟨u, hu⟩ = q :=
      hq_uniq _ (hFi.inForestRoot_isSink _)
    exact hroot ▸ hFi.reflTransGen_inForestRoot ⟨u, hu⟩
  have hstep_D : ∀ u ∈ D, u ≠ q.1 → ∃ v ∈ D, F.Adj u v := fun u hu hne ↦ by
    have hr := hreach_q u hu
    cases hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hne rfl).elim
    | @head a b hab _ => exact ⟨b.1, b.2, F.induce_adj.mp hab⟩
  have hT_verts : T.verts = insert r D := by
    ext x
    simp only [T, Digraph.toSubgraph_outRestrict_verts, Set.mem_union, Digraph.mem_outImage_iff,
      Set.mem_insert_iff]
    constructor
    · rintro (hxD | ⟨u, huD, hux⟩)
      · exact Or.inr hxD
      · by_cases huq : u = q.1
        · exact Or.inl (hF_in.eq_of_adj_left (huq ▸ hux) hqr)
        · obtain ⟨v, hvD, huv⟩ := hstep_D u huD huq
          exact Or.inr ((hF_in.eq_of_adj_left hux huv).symm ▸ hvD)
    · rintro (rfl | hxD)
      · exact Or.inr ⟨q.1, q.2, hqr⟩
      · exact Or.inl hxD
  have hrT : r ∈ T.verts := hT_verts ▸ Set.mem_insert r D
  have hT_tree : T.coe.IsStrictRootedInTree ⟨r, hrT⟩ := by
    refine ⟨fun ⟨u, hu⟩ h ↦ hF_in.isLoopless u h.2, fun ⟨w, hw⟩ h ↦ hrD h.1, fun ⟨u, hu⟩ ↦ ?_⟩
    have hreach_T : ReflTransGen T.coe.Adj ⟨u, hu⟩ ⟨r, hrT⟩ := by
      rcases (hT_verts ▸ hu : u ∈ insert r D) with rfl | huD
      · exact .refl
      · have hlift : ∀ a : D, ReflTransGen (F.induce D).Adj a q →
            ReflTransGen T.coe.Adj ⟨a.1, hT_verts ▸ Or.inr a.2⟩
              ⟨q.1, hT_verts ▸ Or.inr q.2⟩ := fun a ha ↦ by
          induction ha using Relation.ReflTransGen.head_induction_on with
          | refl => exact .refl
          | @head x y hxy _ ih =>
            have hxy' : F.Adj x.1 y.1 := F.induce_adj.mp hxy
            exact .head (⟨x.2, hxy'⟩ :
              T.coe.Adj ⟨x.1, hT_verts ▸ Or.inr x.2⟩ ⟨y.1, hT_verts ▸ Or.inr y.2⟩) ih
        have h1 : ReflTransGen T.coe.Adj ⟨u, hu⟩ ⟨q.1, hT_verts ▸ Or.inr q.2⟩ :=
          hlift ⟨u, huD⟩ (hreach_q u huD)
        exact h1.tail (⟨q.2, hqr⟩ : T.coe.Adj ⟨q.1, hT_verts ▸ Or.inr q.2⟩ ⟨r, hrT⟩)
    obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hreach_T
    have hT_forest : T.coe.IsInForest :=
      T.isInForest_spanningCoe_iff.mp (hF_in.anti fun _ _ h ↦ h.2)
    exact ⟨p, trivial, fun q' _ ↦ hT_forest.eq_of_arrowWalk q' p⟩
  have hind : T.induce D ∈ W.rootedTrees D := by
    rw [mem_rootedTrees_iff]
    refine ⟨?_, ?_⟩
    · simp [Digraph.Subgraph.induce_verts, hT_verts]
    · rw [show T.induce D = (Digraph.toSubgraph hF).induce D from
        (Digraph.toSubgraph hF).induce_outRestrict D]
      exact (Digraph.toSubgraph_induce_isStrictInTree_iff hF hF_in D).mpr ⟨hD, htree⟩
  exact mem_outTrees_iff.mpr ⟨r, hrD, hT_verts, ⟨hrT, hT_tree⟩, hind⟩

/-- Minimum total arc weight over a set `S : Set W.graph.Subgraph` in `EReal`, equal to `⊤`
when `S` is empty. -/
noncomputable def minSubgraphWeight [Finite V] (W : WeightedDigraph V)
    (S : Set W.graph.Subgraph) : EReal :=
  have _ : Finite W.graph.Subgraph := subgraphFinite
  let f : Finset ℝ := (Set.toFinite S).toFinset.image (fun T ↦ W.totalWeight T.spanningCoe)
  if h : f.Nonempty then ((f.min' h : ℝ) : EReal) else ⊤

private lemma minSubgraphWeight_eq_top_of_empty [Finite V] {W : WeightedDigraph V}
    {S : Set W.graph.Subgraph} (hemp : S = ∅) :
    minSubgraphWeight W S = ⊤ := by
  have _ : Finite W.graph.Subgraph := subgraphFinite
  subst hemp
  simp [minSubgraphWeight]

private lemma minSubgraphWeight_le_of_mem [Finite V] {W : WeightedDigraph V}
    {S : Set W.graph.Subgraph} {T : W.graph.Subgraph} (hT : T ∈ S) :
    minSubgraphWeight W S ≤ (W.totalWeight T.spanningCoe : EReal) := by
  have _ : Finite W.graph.Subgraph := subgraphFinite
  let f : Finset ℝ := (Set.toFinite S).toFinset.image (fun T ↦ W.totalWeight T.spanningCoe)
  have hf : f.Nonempty := ⟨_, Finset.mem_image_of_mem _ ((Set.toFinite S).mem_toFinset.mpr hT)⟩
  change (if h : f.Nonempty then ((f.min' h : ℝ) : EReal) else ⊤) ≤ _
  rw [dite_eq_left hf, EReal.coe_le_coe_iff]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((Set.toFinite S).mem_toFinset.mpr hT))

private lemma exists_mem_minSubgraphs_of_nonempty [Finite V] {W : WeightedDigraph V}
    {S : Set W.graph.Subgraph} (hne : S.Nonempty) :
    ∃ T ∈ S, (W.totalWeight T.spanningCoe : EReal) = minSubgraphWeight W S := by
  have _ : Finite W.graph.Subgraph := subgraphFinite
  let f : Finset ℝ := (Set.toFinite S).toFinset.image (fun T ↦ W.totalWeight T.spanningCoe)
  have hf : f.Nonempty :=
    let ⟨T, hT⟩ := hne
    ⟨_, Finset.mem_image_of_mem _ ((Set.toFinite S).mem_toFinset.mpr hT)⟩
  obtain ⟨T, hTS, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem f hf)
  refine ⟨T, (Set.toFinite S).mem_toFinset.mp hTS, ?_⟩
  change _ = if h : f.Nonempty then ((f.min' h : ℝ) : EReal) else ⊤
  rw [dite_eq_left hf, EReal.coe_eq_coe_iff]
  exact hmin

/-- Minimum weight `\lambda^{\bullet q}_D` over `W.rootedTreesAt D q`, equal to `⊤` when empty. -/
noncomputable def minRootedTreeWeightAt [Finite V] (W : WeightedDigraph V) (D : Set V)
    (q : V) : EReal :=
  minSubgraphWeight W (W.rootedTreesAt D q)

lemma minRootedTreeWeightAt_def [Finite V] (W : WeightedDigraph V) (D : Set V) (q : V) :
    W.minRootedTreeWeightAt D q = minSubgraphWeight W (W.rootedTreesAt D q) := by
  unfold minRootedTreeWeightAt; rfl

/-- Minimum weight `\lambda^\bullet_D` over `W.rootedTrees D`, equal to `⊤` when empty. -/
noncomputable def minRootedTreeWeight [Finite V] (W : WeightedDigraph V) (D : Set V) : EReal :=
  minSubgraphWeight W (W.rootedTrees D)

lemma minRootedTreeWeight_def [Finite V] (W : WeightedDigraph V) (D : Set V) :
    W.minRootedTreeWeight D = minSubgraphWeight W (W.rootedTrees D) := by
  unfold minRootedTreeWeight; rfl

/-- Minimum weight `\lambda^\circ_D` over `W.outTrees D`, equal to `⊤` when empty. -/
noncomputable def minOutTreeWeight [Finite V] (W : WeightedDigraph V) (D : Set V) : EReal :=
  minSubgraphWeight W (W.outTrees D)

lemma minOutTreeWeight_def [Finite V] (W : WeightedDigraph V) (D : Set V) :
    W.minOutTreeWeight D = minSubgraphWeight W (W.outTrees D) := by
  unfold minOutTreeWeight; rfl

/-- Minimal trees `\tilde{T}^{\bullet q}_D` achieving `\lambda^{\bullet q}_D`. -/
def minRootedTreesAt [Finite V] (W : WeightedDigraph V) (D : Set V) (q : V) :
    Set W.graph.Subgraph :=
  {T ∈ W.rootedTreesAt D q | (W.totalWeight T.spanningCoe : EReal) = W.minRootedTreeWeightAt D q}

lemma minRootedTreesAt_def [Finite V] (W : WeightedDigraph V) (D : Set V) (q : V) :
    W.minRootedTreesAt D q =
      {T ∈ W.rootedTreesAt D q |
        (W.totalWeight T.spanningCoe : EReal) = W.minRootedTreeWeightAt D q} := by
  unfold minRootedTreesAt; rfl

@[simp] theorem mem_minRootedTreesAt_iff [Finite V] {W : WeightedDigraph V} {D : Set V} {q : V}
    {T : W.graph.Subgraph} :
    T ∈ W.minRootedTreesAt D q ↔
      T ∈ W.rootedTreesAt D q ∧
        (W.totalWeight T.spanningCoe : EReal) = W.minRootedTreeWeightAt D q := by
  rw [minRootedTreesAt_def]; rfl

/-- Minimal trees `\tilde{T}^\bullet_D` achieving `\lambda^\bullet_D`. -/
def minRootedTrees [Finite V] (W : WeightedDigraph V) (D : Set V) : Set W.graph.Subgraph :=
  {T ∈ W.rootedTrees D | (W.totalWeight T.spanningCoe : EReal) = W.minRootedTreeWeight D}

lemma minRootedTrees_def [Finite V] (W : WeightedDigraph V) (D : Set V) :
    W.minRootedTrees D =
      {T ∈ W.rootedTrees D |
        (W.totalWeight T.spanningCoe : EReal) = W.minRootedTreeWeight D} := by
  unfold minRootedTrees; rfl

@[simp] theorem mem_minRootedTrees_iff [Finite V] {W : WeightedDigraph V} {D : Set V}
    {T : W.graph.Subgraph} :
    T ∈ W.minRootedTrees D ↔
      T ∈ W.rootedTrees D ∧ (W.totalWeight T.spanningCoe : EReal) = W.minRootedTreeWeight D := by
  rw [minRootedTrees_def]; rfl

/-- Minimal exiting trees `\tilde{T}^\circ_D` achieving `\lambda^\circ_D`. -/
def minOutTrees [Finite V] (W : WeightedDigraph V) (D : Set V) : Set W.graph.Subgraph :=
  {T ∈ W.outTrees D | (W.totalWeight T.spanningCoe : EReal) = W.minOutTreeWeight D}

lemma minOutTrees_def [Finite V] (W : WeightedDigraph V) (D : Set V) :
    W.minOutTrees D =
      {T ∈ W.outTrees D | (W.totalWeight T.spanningCoe : EReal) = W.minOutTreeWeight D} := by
  unfold minOutTrees; rfl

@[simp] theorem mem_minOutTrees_iff [Finite V] {W : WeightedDigraph V} {D : Set V}
    {T : W.graph.Subgraph} :
    T ∈ W.minOutTrees D ↔
      T ∈ W.outTrees D ∧ (W.totalWeight T.spanningCoe : EReal) = W.minOutTreeWeight D := by
  rw [minOutTrees_def]; rfl

theorem minRootedTreeWeightAt_le_of_mem [Finite V] {W : WeightedDigraph V} {D : Set V} {q : V}
    {T : W.graph.Subgraph} (hT : T ∈ W.rootedTreesAt D q) :
    W.minRootedTreeWeightAt D q ≤ (W.totalWeight T.spanningCoe : EReal) :=
  W.minRootedTreeWeightAt_def D q ▸ minSubgraphWeight_le_of_mem hT

theorem minRootedTreeWeight_le_of_mem [Finite V] {W : WeightedDigraph V} {D : Set V}
    {T : W.graph.Subgraph} (hT : T ∈ W.rootedTrees D) :
    W.minRootedTreeWeight D ≤ (W.totalWeight T.spanningCoe : EReal) :=
  W.minRootedTreeWeight_def D ▸ minSubgraphWeight_le_of_mem hT

theorem minOutTreeWeight_le_of_mem [Finite V] {W : WeightedDigraph V} {D : Set V}
    {T : W.graph.Subgraph} (hT : T ∈ W.outTrees D) :
    W.minOutTreeWeight D ≤ (W.totalWeight T.spanningCoe : EReal) :=
  W.minOutTreeWeight_def D ▸ minSubgraphWeight_le_of_mem hT

theorem exists_mem_minRootedTrees_of_nonempty [Finite V] {W : WeightedDigraph V} {D : Set V}
    (hne : (W.rootedTrees D).Nonempty) : (W.minRootedTrees D).Nonempty := by
  obtain ⟨T, hT, heq⟩ := exists_mem_minSubgraphs_of_nonempty hne
  exact ⟨T, mem_minRootedTrees_iff.mpr ⟨hT, heq.trans (W.minRootedTreeWeight_def D).symm⟩⟩

theorem exists_mem_minOutTrees_of_nonempty [Finite V] {W : WeightedDigraph V} {D : Set V}
    (hne : (W.outTrees D).Nonempty) : (W.minOutTrees D).Nonempty := by
  obtain ⟨T, hT, heq⟩ := exists_mem_minSubgraphs_of_nonempty hne
  exact ⟨T, mem_minOutTrees_iff.mpr ⟨hT, heq.trans (W.minOutTreeWeight_def D).symm⟩⟩

theorem minRootedTreeWeight_ne_bot [Finite V] (W : WeightedDigraph V) (D : Set V) :
    W.minRootedTreeWeight D ≠ ⊥ := by
  by_cases h : (W.rootedTrees D).Nonempty
  · obtain ⟨T, _, heq⟩ := exists_mem_minSubgraphs_of_nonempty h
    rw [minRootedTreeWeight_def, ← heq]
    exact EReal.coe_ne_bot _
  · rw [minRootedTreeWeight_def,
      minSubgraphWeight_eq_top_of_empty (Set.not_nonempty_iff_eq_empty.mp h)]
    exact top_ne_bot

theorem minRootedTreeWeightAt_ne_bot [Finite V] (W : WeightedDigraph V) (D : Set V) (q : V) :
    W.minRootedTreeWeightAt D q ≠ ⊥ := by
  by_cases h : (W.rootedTreesAt D q).Nonempty
  · obtain ⟨T, _, heq⟩ := exists_mem_minSubgraphs_of_nonempty h
    rw [minRootedTreeWeightAt_def, ← heq]
    exact EReal.coe_ne_bot _
  · rw [minRootedTreeWeightAt_def,
      minSubgraphWeight_eq_top_of_empty (Set.not_nonempty_iff_eq_empty.mp h)]
    exact top_ne_bot

theorem minOutTreeWeight_ne_bot [Finite V] (W : WeightedDigraph V) (D : Set V) :
    W.minOutTreeWeight D ≠ ⊥ := by
  by_cases h : (W.outTrees D).Nonempty
  · obtain ⟨T, _, heq⟩ := exists_mem_minSubgraphs_of_nonempty h
    rw [minOutTreeWeight_def, ← heq]
    exact EReal.coe_ne_bot _
  · rw [minOutTreeWeight_def,
      minSubgraphWeight_eq_top_of_empty (Set.not_nonempty_iff_eq_empty.mp h)]
    exact top_ne_bot

/-- Identity `\lambda^\bullet_D = \inf_{q \in D} \lambda^{\bullet q}_D`. -/
theorem minRootedTreeWeight_eq_iInf [Finite V] (W : WeightedDigraph V) (D : Set V) :
    W.minRootedTreeWeight D = ⨅ q ∈ D, W.minRootedTreeWeightAt D q := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun q _ ↦ ?_
    by_cases hq : (W.rootedTreesAt D q).Nonempty
    · obtain ⟨T, hT, hTeq⟩ := exists_mem_minSubgraphs_of_nonempty hq
      rw [minRootedTreeWeightAt_def, ← hTeq]
      exact W.minRootedTreeWeight_le_of_mem (W.rootedTreesAt_subset_rootedTrees D q hT)
    · rw [minRootedTreeWeightAt_def,
        minSubgraphWeight_eq_top_of_empty (Set.not_nonempty_iff_eq_empty.mp hq)]
      exact le_top
  · by_cases hD : (W.rootedTrees D).Nonempty
    · obtain ⟨T, hT, hTeq⟩ := exists_mem_minSubgraphs_of_nonempty hD
      have hTu := W.rootedTrees_eq_biUnion D ▸ hT
      obtain ⟨q, hq, hTq⟩ := Set.mem_iUnion₂.mp hTu
      rw [minRootedTreeWeight_def, ← hTeq]
      exact (iInf₂_le q hq).trans (W.minRootedTreeWeightAt_le_of_mem hTq)
    · rw [minRootedTreeWeight_def,
        minSubgraphWeight_eq_top_of_empty (Set.not_nonempty_iff_eq_empty.mp hD)]
      exact le_top

/-- For `H : W.graph.Subgraph` with `H.verts = D`,
`W.totalWeight H.spanningCoe = W.setWeight H.spanningCoe D`. -/
theorem totalWeight_spanningCoe_eq_setWeight [Finite V] (W : WeightedDigraph V)
    {H : W.graph.Subgraph} {D : Set V} (hD : H.verts = D) :
    W.totalWeight H.spanningCoe = W.setWeight H.spanningCoe D := by
  rw [W.totalWeight_eq_setWeight_add_compl H.spanningCoe D]
  have hzero : W.setWeight H.spanningCoe Dᶜ = 0 := by
    have _ : Fintype V := Fintype.ofFinite V
    classical
    simp only [setWeight_def]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ Dᶜ
    · have hadj : ∀ v, ¬ H.Adj u v := fun v huv ↦ hu (hD ▸ H.head_vert huv)
      simp [hu, hadj]
    · simp [hu]
  linarith

/-- For `F ≤ W.graph`,
`W.totalWeight ((Digraph.toSubgraph hF).outRestrict D).spanningCoe = W.setWeight F D`. -/
theorem totalWeight_outRestrict_eq_setWeight [Finite V] (W : WeightedDigraph V)
    {F : Digraph V} (hF : F ≤ W.graph) (D : Set V) :
    W.totalWeight ((Digraph.toSubgraph hF).outRestrict D).spanningCoe = W.setWeight F D := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  rw [totalWeight_def]
  simp only [setWeight_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ D <;> simp [hu]

/-- **Component tree optimality (Buslov [V8, Proposition 2])**: if `F ∈ W.minKInForests k`,
`q ∈ F.inForestRoots`, and `D = F.inSubtreeVerts q`, then
`W.minRootedTreeWeight D = W.minRootedTreeWeightAt D q = W.setWeight F D`. -/
theorem minRootedTreeWeight_eq_of_mem_minKInForests [Finite V] {W : WeightedDigraph V} {k : ℕ}
    {F : Digraph V} (hF : F ∈ W.minKInForests k) {q : V} (hq : q ∈ F.inForestRoots) :
    let D := F.inSubtreeVerts q
    W.minRootedTreeWeight D = (W.setWeight F D : EReal) ∧
      W.minRootedTreeWeightAt D q = (W.setWeight F D : EReal) := by
  intro D
  have hF' := W.mem_minKInForests_iff.mp hF
  have hF_le : F ≤ W.graph := (Digraph.mem_kInForests_iff.mp hF'.1).1
  have hF_in : F.IsInForest := W.isInForest_of_mem_minKInForests hF
  have hout : F.extBoundary D = ∅ := hF_in.extBoundary_inSubtreeVerts_eq_empty hq
  let T₀ := (Digraph.toSubgraph hF_le).induce D
  have hT₀_verts : T₀.verts = D := by simp [T₀, Digraph.Subgraph.induce_verts]
  have hqD : q ∈ D := Digraph.self_mem_inSubtreeVerts F q
  have hT₀_tree :
      T₀.coe.IsStrictRootedInTree ⟨q, by simp [T₀, Digraph.Subgraph.induce_verts, hqD]⟩ := by
    have hqsink : (F.induce D).IsSink ⟨q, hqD⟩ := by
      rw [Digraph.isSink_iff]
      intro ⟨w, hw⟩ hqw
      exact (Digraph.mem_inForestRoots_iff.mp hq) w (F.induce_adj.mp hqw)
    have hreach : ∀ u (hu : u ∈ D), ReflTransGen (F.induce D).Adj ⟨u, hu⟩ ⟨q, hqD⟩ :=
      fun u hu ↦ by
        have hq' := hF_in.isStrictRootedInTree_induce_inSubtreeVerts q
        obtain ⟨p, -, _⟩ := hq'.2.2 ⟨u, hu⟩
        exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
    exact Digraph.coe_isStrictRootedInTree_of_induce hF_le hF_in hqD hqsink hreach
  have hT₀_mem_q : T₀ ∈ W.rootedTreesAt D q :=
    mem_rootedTreesAt_iff.mpr ⟨hT₀_verts, by simp [hT₀_verts, hqD], hT₀_tree⟩
  have hT₀_mem : T₀ ∈ W.rootedTrees D := W.rootedTreesAt_subset_rootedTrees D q hT₀_mem_q
  have hT₀_wt : W.totalWeight T₀.spanningCoe = W.setWeight F D := by
    rw [W.totalWeight_spanningCoe_eq_setWeight hT₀_verts]
    refine W.setWeight_eq_of_forall_adj_eq fun u hu ↦ ?_
    ext v
    simp only [Digraph.Subgraph.spanningCoe_adj, T₀, Digraph.Subgraph.induce_adj,
      Digraph.toSubgraph_adj]
    exact ⟨fun ⟨_, _, huv⟩ ↦ huv,
      fun huv ↦ ⟨hu, hF_in.mem_inSubtreeVerts_of_root_of_adj hq huv hu, huv⟩⟩
  have hle : (W.setWeight F D : EReal) ≤ W.minRootedTreeWeight D := by
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hT⟩ := W.exists_mem_minRootedTrees_of_nonempty ⟨T₀, hT₀_mem⟩
    have hTeq : (W.totalWeight T.spanningCoe : EReal) = W.minRootedTreeWeight D :=
      (mem_minRootedTrees_iff.mp hT).2
    obtain ⟨r, hr_tree⟩ :=
      Digraph.Subgraph.isStrictInTree_iff.mp
        (mem_rootedTrees_iff.mp (mem_minRootedTrees_iff.mp hT).1).2
    have hT_verts' : T.verts = D := (mem_rootedTrees_iff.mp (mem_minRootedTrees_iff.mp hT).1).1
    have hT_ext : T.spanningCoe.extBoundary D = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      rw [Digraph.mem_extBoundary_iff] at hy
      obtain ⟨⟨x, _, hxy⟩, hyD⟩ := hy
      exact hyD (hT_verts' ▸ T.tail_vert hxy)
    have hG_in : (F.arcReplace T.spanningCoe D).IsInForest :=
      hF_in.arcReplace_of_outBoundary_eq_empty
        ((mem_rootedTrees_iff.mp (mem_minRootedTrees_iff.mp hT).1).2.isInForest_spanningCoe) hT_ext
    have hT_roots := (T.inForestRoots_spanningCoe_of_isStrictRootedInTree hr_tree).1
    have hT_inter : (T.spanningCoe.inForestRoots ∩ D).ncard = 1 := by
      have heq : T.spanningCoe.inForestRoots ∩ D = {r.1} := by
        ext x
        constructor
        · rintro ⟨hx, hxD⟩
          rw [hT_roots] at hx
          have hxT : x ∈ T.verts := by rw [hT_verts']; exact hxD
          exact hx.elim (fun h ↦ (h hxT).elim) id
        · rintro rfl
          refine ⟨?_, hT_verts' ▸ r.2⟩
          rw [hT_roots]
          exact Or.inr rfl
      rw [heq, Set.ncard_singleton]
    have hF_inter : (F.inForestRoots ∩ D).ncard = 1 := by
      have heq : F.inForestRoots ∩ D = {q} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hxF, hxD⟩ ↦ ?_, fun h ↦ ⟨h ▸ hq, h ▸ hqD⟩⟩
        exact (hF_in.inForestRoot_of_isSink (Digraph.mem_inForestRoots_iff.mp hxF)).symm.trans
          ((hF_in.mem_inSubtreeVerts_iff_inForestRoot_eq hq x).mp hxD)
      rw [heq, Set.ncard_singleton]
    have hG_cnt : (F.arcReplace T.spanningCoe D).inForestRootCount = k := by
      have h := Digraph.inForestRootCount_arcReplace_add_inter F T.spanningCoe D
      have hFcnt : F.inForestRootCount = k := W.inForestRootCount_of_mem_minKInForests hF
      omega
    have hT_le : T.spanningCoe ≤ W.graph := T.spanningCoe_le
    have hG_mem : F.arcReplace T.spanningCoe D ∈ W.graph.kInForests k :=
      Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hF_le hT_le D, hG_in, hG_cnt⟩
    have hwt_le : W.totalWeight F ≤ W.totalWeight (F.arcReplace T.spanningCoe D) :=
      EReal.coe_le_coe_iff.mp (hF'.2.symm ▸ W.minForestWeight_le_of_mem hG_mem)
    rw [W.totalWeight_eq_setWeight_add_compl (F.arcReplace T.spanningCoe D) D,
      W.totalWeight_eq_setWeight_add_compl F D, W.setWeight_arcReplace_of_subset F _ (fun _ h ↦ h),
      W.setWeight_arcReplace_compl F _ D,
      ← W.totalWeight_spanningCoe_eq_setWeight hT_verts'] at hwt_le
    rw [← hTeq, EReal.coe_lt_coe_iff] at hlt
    linarith
  have h1 : W.minRootedTreeWeight D = (W.setWeight F D : EReal) :=
    le_antisymm (hT₀_wt ▸ W.minRootedTreeWeight_le_of_mem hT₀_mem) hle
  have h2 : W.minRootedTreeWeightAt D q = (W.setWeight F D : EReal) :=
    le_antisymm (hT₀_wt ▸ W.minRootedTreeWeightAt_le_of_mem hT₀_mem_q)
      (h1 ▸ W.minRootedTreeWeight_eq_iInf D ▸ iInf₂_le q hqD)
  exact ⟨h1, h2⟩

/-- Companion to `minRootedTreeWeight_eq_of_mem_minKInForests`: the induced component subtree
belongs to both `W.minRootedTreesAt D q` and `W.minRootedTrees D`. -/
theorem induce_mem_minRootedTrees_of_mem_minKInForests [Finite V] {W : WeightedDigraph V} {k : ℕ}
    {F : Digraph V} (hF : F ∈ W.minKInForests k) {q : V} (hq : q ∈ F.inForestRoots) :
    let hF_le : F ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hF).1).1
    let D := F.inSubtreeVerts q
    (Digraph.toSubgraph hF_le).induce D ∈ W.minRootedTrees D ∧
      (Digraph.toSubgraph hF_le).induce D ∈ W.minRootedTreesAt D q := by
  intro hF_le D
  have hF_in := W.isInForest_of_mem_minKInForests hF
  let T₀ := (Digraph.toSubgraph hF_le).induce D
  have hT₀_verts : T₀.verts = D := by simp [T₀, Digraph.Subgraph.induce_verts]
  have hqD : q ∈ D := Digraph.self_mem_inSubtreeVerts F q
  have hT₀_tree :
      T₀.coe.IsStrictRootedInTree ⟨q, by simp [T₀, Digraph.Subgraph.induce_verts, hqD]⟩ := by
    have hqsink : (F.induce D).IsSink ⟨q, hqD⟩ := by
      rw [Digraph.isSink_iff]
      intro ⟨w, hw⟩ hqw
      exact (Digraph.mem_inForestRoots_iff.mp hq) w (F.induce_adj.mp hqw)
    have hreach : ∀ u (hu : u ∈ D), ReflTransGen (F.induce D).Adj ⟨u, hu⟩ ⟨q, hqD⟩ :=
      fun u hu ↦ by
        have hq' := hF_in.isStrictRootedInTree_induce_inSubtreeVerts q
        obtain ⟨p, -, _⟩ := hq'.2.2 ⟨u, hu⟩
        exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
    exact Digraph.coe_isStrictRootedInTree_of_induce hF_le hF_in hqD hqsink hreach
  have hT₀_mem_q : T₀ ∈ W.rootedTreesAt D q :=
    mem_rootedTreesAt_iff.mpr ⟨hT₀_verts, by simp [hT₀_verts, hqD], hT₀_tree⟩
  have hT₀_mem : T₀ ∈ W.rootedTrees D := W.rootedTreesAt_subset_rootedTrees D q hT₀_mem_q
  have hT₀_wt : W.totalWeight T₀.spanningCoe = W.setWeight F D := by
    rw [W.totalWeight_spanningCoe_eq_setWeight hT₀_verts]
    refine W.setWeight_eq_of_forall_adj_eq fun u hu ↦ ?_
    ext v
    simp only [Digraph.Subgraph.spanningCoe_adj, T₀, Digraph.Subgraph.induce_adj,
      Digraph.toSubgraph_adj]
    exact ⟨fun ⟨_, _, huv⟩ ↦ huv,
      fun huv ↦ ⟨hu, hF_in.mem_inSubtreeVerts_of_root_of_adj hq huv hu, huv⟩⟩
  obtain ⟨h1, h2⟩ := W.minRootedTreeWeight_eq_of_mem_minKInForests hF hq
  exact ⟨mem_minRootedTrees_iff.mpr ⟨hT₀_mem, by rw [hT₀_wt, h1]⟩,
    mem_minRootedTreesAt_iff.mpr ⟨hT₀_mem_q, by rw [hT₀_wt, h2]⟩⟩

private def attachExitArc {W : WeightedDigraph V} (T₀ : W.graph.Subgraph) {q r : V}
    (hq : q ∈ T₀.verts) (_hr : r ∉ T₀.verts) (hqr : W.graph.Adj q r) : W.graph.Subgraph where
  verts := insert r T₀.verts
  Adj u v := T₀.Adj u v ∨ (u = q ∧ v = r)
  adj_sub h := h.elim T₀.adj_sub fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ hqr
  head_vert h := Or.inr (h.elim T₀.head_vert fun ⟨hu, _⟩ ↦ hu ▸ hq)
  tail_vert h := h.elim (fun h' ↦ Or.inr (T₀.tail_vert h')) fun ⟨_, hv⟩ ↦ Or.inl hv

private lemma transGen_attachExitArc {W : WeightedDigraph V} {T₀ : W.graph.Subgraph}
    {q r : V} (hq : q ∈ T₀.verts) (hr : r ∉ T₀.verts) (hqr : W.graph.Adj q r) :
    ∀ ⦃x y : (attachExitArc T₀ hq hr hqr).verts⦄, y.1 ≠ r →
      TransGen (attachExitArc T₀ hq hr hqr).coe.Adj x y →
      ∃ (hx : x.1 ∈ T₀.verts) (hy : y.1 ∈ T₀.verts),
        TransGen T₀.coe.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  intro x y hy_ne hxy
  induction hxy with
  | @single z hxz =>
    rcases hxz with h0 | ⟨_, hzr⟩
    · exact ⟨T₀.head_vert h0, T₀.tail_vert h0, TransGen.single h0⟩
    · exact (hy_ne hzr).elim
  | @tail b c _ hbc ih =>
    rcases hbc with h0 | ⟨_, hcr⟩
    · have hbD : b.1 ∈ T₀.verts := T₀.head_vert h0
      have hb_ne : b.1 ≠ r := fun h ↦ hr (h ▸ hbD)
      obtain ⟨hxD, _, h1⟩ := ih hb_ne
      exact ⟨hxD, T₀.tail_vert h0, TransGen.tail h1 h0⟩
    · exact (hy_ne hcr).elim

private lemma attachExitArc_mem_outTrees {W : WeightedDigraph V} {D : Set V}
    {T₀ : W.graph.Subgraph} {q r : V} (hT₀ : T₀ ∈ W.rootedTreesAt D q) (hrD : r ∉ D)
    (hqr : W.graph.Adj q r) :
    let h := mem_rootedTreesAt_iff.mp hT₀
    attachExitArc T₀ h.2.1 (h.1 ▸ hrD) hqr ∈ W.outTrees D := by
  obtain ⟨hverts, hqT₀, hq_tree⟩ := mem_rootedTreesAt_iff.mp hT₀
  have hqD : q ∈ D := hverts ▸ hqT₀
  let hr' : r ∉ T₀.verts := hverts ▸ hrD
  let T := attachExitArc T₀ hqT₀ hr' hqr
  have hT_verts : T.verts = insert r D := by simp [T, attachExitArc, hverts]
  have hrT : r ∈ T.verts := hT_verts ▸ Set.mem_insert r D
  have hT_loop : T.coe.IsLoopless := by
    rintro ⟨u, hu⟩ (h0 | ⟨huq, hur⟩)
    · exact hq_tree.isLoopless ⟨u, T₀.head_vert h0⟩ h0
    · exact hrD (hur ▸ huq ▸ hqD)
  have hr_sink : T.coe.IsSink ⟨r, hrT⟩ := by
    rw [Digraph.isSink_iff]
    rintro ⟨v, hv⟩ (h0 | ⟨hrq, _⟩)
    · exact hrD (hverts ▸ T₀.head_vert h0)
    · exact hrD (by rw [show r = q from hrq]; exact hqD)
  have hT_forest : T.coe.IsInForest := by
    rw [Digraph.isInForest_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩ hcyc
      by_cases hur : u = r
      · subst hur
        obtain ⟨w, hrw, _⟩ := TransGen.head'_iff.mp hcyc
        exact hr_sink w hrw
      · obtain ⟨huT₀, _, h0⟩ := transGen_attachExitArc hqT₀ hr' hqr hur hcyc
        exact hq_tree.isAcyclic ⟨u, huT₀⟩ h0
    · rintro ⟨u, hu⟩ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h₁ h₂
      rcases h₁ with h0₁ | ⟨huq₁, hvr₁⟩ <;> rcases h₂ with h0₂ | ⟨huq₂, hvr₂⟩
      · exact Subtype.ext (congrArg (fun p : T₀.verts ↦ p.1)
          (hq_tree.eq_of_adj_left (u := ⟨u, T₀.head_vert h0₁⟩)
            (v₁ := ⟨v₁, T₀.tail_vert h0₁⟩) (v₂ := ⟨v₂, T₀.tail_vert h0₂⟩) h0₁ h0₂))
      · have hq0 : T₀.Adj q v₁ := (show u = q from huq₂) ▸ h0₁
        exact (hq_tree.isSink ⟨v₁, T₀.tail_vert h0₁⟩ hq0).elim
      · have hq0 : T₀.Adj q v₂ := (show u = q from huq₁) ▸ h0₂
        exact (hq_tree.isSink ⟨v₂, T₀.tail_vert h0₂⟩ hq0).elim
      · exact Subtype.ext (hvr₁.trans hvr₂.symm)
  have hT_root : T.coe.IsStrictRootedInTree ⟨r, hrT⟩ := by
    refine ⟨hT_loop, hr_sink, fun ⟨u, hu⟩ ↦ ?_⟩
    have hreach : ReflTransGen T.coe.Adj ⟨u, hu⟩ ⟨r, hrT⟩ := by
      rcases (hT_verts ▸ hu : u ∈ insert r D) with rfl | huD
      · exact .refl
      · have hlift : ∀ a : T₀.verts, ReflTransGen T₀.coe.Adj a ⟨q, hqT₀⟩ →
            ReflTransGen T.coe.Adj ⟨a.1, hT_verts ▸ Set.mem_insert_of_mem r (hverts ▸ a.2)⟩
              ⟨q, hT_verts ▸ Set.mem_insert_of_mem r hqD⟩ := fun a ha ↦ by
          induction ha using Relation.ReflTransGen.head_induction_on with
          | refl => exact .refl
          | @head x y hxy _ ih =>
            exact .head (Or.inl hxy :
              T.coe.Adj ⟨x.1, hT_verts ▸ Set.mem_insert_of_mem r (hverts ▸ x.2)⟩
                ⟨y.1, hT_verts ▸ Set.mem_insert_of_mem r (hverts ▸ y.2)⟩) ih
        obtain ⟨p, -, _⟩ := hq_tree.2.2 ⟨u, hverts ▸ huD⟩
        have hq1 : ReflTransGen T₀.coe.Adj ⟨u, hverts ▸ huD⟩ ⟨q, hqT₀⟩ :=
          Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
        have h1 : ReflTransGen T.coe.Adj ⟨u, hu⟩ ⟨q, hT_verts ▸ Set.mem_insert_of_mem r hqD⟩ :=
          hlift ⟨u, hverts ▸ huD⟩ hq1
        exact h1.tail (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hreach
    exact ⟨p, trivial, fun q' _ ↦ hT_forest.eq_of_arrowWalk q' p⟩
  have hind : T.induce D ∈ W.rootedTrees D := by
    have hTeq : T.induce D = T₀ := by
      ext x y
      · simp only [Digraph.Subgraph.induce_verts, hT_verts]
        rw [Set.insert_inter_of_notMem hrD, Set.inter_self, hverts]
      · simp only [Digraph.Subgraph.induce_adj, T, attachExitArc]
        exact ⟨fun ⟨_, hy, h⟩ ↦ h.elim id fun ⟨_, h1⟩ ↦ (hrD (h1 ▸ hy)).elim,
          fun h ↦ ⟨hverts ▸ T₀.head_vert h, hverts ▸ T₀.tail_vert h, Or.inl h⟩⟩
    rw [hTeq]
    exact W.rootedTreesAt_subset_rootedTrees D q hT₀
  exact mem_outTrees_iff.mpr ⟨r, hrD, hT_verts, ⟨hrT, hT_root⟩, hind⟩

private lemma totalWeight_attachExitArc [Finite V] {W : WeightedDigraph V} {D : Set V}
    {T₀ : W.graph.Subgraph} {q r : V} (hT₀ : T₀ ∈ W.rootedTreesAt D q) (hrD : r ∉ D)
    (hqr : W.graph.Adj q r) :
    let h := mem_rootedTreesAt_iff.mp hT₀
    W.totalWeight (attachExitArc T₀ h.2.1 (h.1 ▸ hrD) hqr).spanningCoe =
      W.totalWeight T₀.spanningCoe + W.weight q r := by
  obtain ⟨hverts, hqT₀, hq_tree⟩ := mem_rootedTreesAt_iff.mp hT₀
  classical
  let T := attachExitArc T₀ hqT₀ (hverts ▸ hrD) hqr
  change W.totalWeight T.spanningCoe = W.totalWeight T₀.spanningCoe + W.weight q r
  rw [W.totalWeight_eq_setWeight_add_compl T.spanningCoe {q},
    W.totalWeight_eq_setWeight_add_compl T₀.spanningCoe {q}]
  have hcompl :
      W.setWeight T.spanningCoe ({q} : Set V)ᶜ = W.setWeight T₀.spanningCoe ({q} : Set V)ᶜ :=
    W.setWeight_eq_of_forall_adj_eq fun u hu ↦ by
      ext v
      simp only [Digraph.Subgraph.spanningCoe_adj, T, attachExitArc]
      exact ⟨fun h ↦ h.elim id fun h1 ↦ (hu (Set.mem_singleton_iff.mpr h1.1)).elim, Or.inl⟩
  have h0 : ∀ v : V, ¬ T₀.Adj q v := fun v hv ↦ hq_tree.isSink ⟨v, T₀.tail_vert hv⟩ hv
  have hq_T₀ : W.setWeight T₀.spanningCoe {q} = 0 := by
    rw [setWeight_def]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases huq : u = q
    · subst huq; simp [Digraph.Subgraph.spanningCoe_adj, h0]
    · simp [Set.mem_singleton_iff, huq]
  have hq_T : W.setWeight T.spanningCoe {q} = W.weight q r := by
    rw [setWeight_def]
    rw [Finset.sum_eq_single q]
    · have hT_q : ∀ v : V, T.Adj q v ↔ v = r := fun v ↦ by
        simp only [T, attachExitArc]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ (h0 v h1).elim) (·.2), fun hv ↦ Or.inr ⟨trivial, hv⟩⟩
      simp [Digraph.Subgraph.spanningCoe_adj, Set.mem_singleton_iff, hT_q]
    · intro u _ huq
      simp [Set.mem_singleton_iff, huq]
    · intro hq_not
      simp at hq_not
  rw [hcompl, hq_T, hq_T₀]
  ring

private lemma iInf_compl_adj_ne_bot [Finite V] (W : WeightedDigraph V) (D : Set V) (q : V) :
    (⨅ r ∈ Dᶜ, ⨅ (_ : W.graph.Adj q r), (W.weight q r : EReal)) ≠ ⊥ := by
  intro hbot
  have _ : Fintype V := Fintype.ofFinite V
  classical
  let s : Finset V := Finset.univ.filter fun r ↦ r ∉ D ∧ W.graph.Adj q r
  by_cases hs : s.Nonempty
  · have hle : ((s.image (W.weight q)).min' (hs.image _) : EReal) ≤
        ⨅ r ∈ Dᶜ, ⨅ (_ : W.graph.Adj q r), (W.weight q r : EReal) := by
      refine le_iInf₂ fun r hrD ↦ le_iInf fun hqr ↦ ?_
      rw [EReal.coe_le_coe_iff]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, hrD, hqr⟩))
    rw [hbot] at hle
    exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot _)
  · have htop : (⨅ r ∈ Dᶜ, ⨅ (_ : W.graph.Adj q r), (W.weight q r : EReal)) = ⊤ :=
      iInf₂_eq_top.mpr fun r hrD ↦ iInf_eq_top.mpr fun hqr ↦
        (hs ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrD, hqr⟩⟩).elim
    rw [htop] at hbot
    exact top_ne_bot hbot

/-- **Exiting-tree weight infimum (Buslov [V11, Proposition 1])**: for any subset `D`,
`W.minOutTreeWeight D = ⨅ q ∈ D, W.minRootedTreeWeightAt D q +`
`⨅ r ∈ Dᶜ, ⨅ (_ : W.graph.Adj q r), W.weight q r` in `EReal`. -/
theorem minOutTreeWeight_eq_iInf [Finite V] (W : WeightedDigraph V) (D : Set V) :
    W.minOutTreeWeight D =
      ⨅ q ∈ D, W.minRootedTreeWeightAt D q +
        ⨅ r ∈ Dᶜ, ⨅ (_ : W.graph.Adj q r), (W.weight q r : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun q hqD ↦ ?_
    by_cases hq_ne : (W.rootedTreesAt D q).Nonempty
    · obtain ⟨T₀, hT₀, hT₀_wt⟩ := exists_mem_minSubgraphs_of_nonempty hq_ne
      rw [← minRootedTreeWeightAt_def] at hT₀_wt
      have _ : Fintype V := Fintype.ofFinite V
      classical
      let s : Finset V := Finset.univ.filter fun r ↦ r ∉ D ∧ W.graph.Adj q r
      by_cases hs : s.Nonempty
      · obtain ⟨r₀, hr₀, hr₀_min⟩ := Finset.exists_min_image s (W.weight q) hs
        have hr₀D : r₀ ∉ D := (Finset.mem_filter.mp hr₀).2.1
        have hqr₀ : W.graph.Adj q r₀ := (Finset.mem_filter.mp hr₀).2.2
        have hmem := attachExitArc_mem_outTrees hT₀ hr₀D hqr₀
        have hle := W.minOutTreeWeight_le_of_mem hmem
        rw [totalWeight_attachExitArc hT₀ hr₀D hqr₀, EReal.coe_add, hT₀_wt] at hle
        have hinf : (W.weight q r₀ : EReal) ≤
            ⨅ r ∈ Dᶜ, ⨅ (_ : W.graph.Adj q r), (W.weight q r : EReal) :=
          le_iInf₂ fun r hrD ↦ le_iInf fun hqr ↦ EReal.coe_le_coe_iff.mpr
            (hr₀_min r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrD, hqr⟩))
        exact hle.trans (add_le_add_right hinf _)
      · have htop : (⨅ r ∈ Dᶜ, ⨅ (_ : W.graph.Adj q r), (W.weight q r : EReal)) = ⊤ :=
          iInf₂_eq_top.mpr fun r hrD ↦ iInf_eq_top.mpr fun hqr ↦
            (hs ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrD, hqr⟩⟩).elim
        rw [htop, EReal.add_top_of_ne_bot (W.minRootedTreeWeightAt_ne_bot D q)]
        exact le_top
    · have hemp : W.rootedTreesAt D q = ∅ := Set.not_nonempty_iff_eq_empty.mp hq_ne
      rw [minRootedTreeWeightAt_def, minSubgraphWeight_eq_top_of_empty hemp,
        EReal.top_add_of_ne_bot (iInf_compl_adj_ne_bot W D q)]
      exact le_top
  · by_cases hne : (W.outTrees D).Nonempty
    · obtain ⟨T, hT⟩ := W.exists_mem_minOutTrees_of_nonempty hne
      obtain ⟨r, hrD, hverts, _, ⟨hind, q, hqD, ⟨hq', hq_tree⟩, hqy, hT_out⟩, _⟩ :=
        outTrees_properties (mem_minOutTrees_iff.mp hT).1
      have hind_verts : (T.induce D).verts = D := by
        simp [Digraph.Subgraph.induce_verts, hverts]
      have hind_at : T.induce D ∈ W.rootedTreesAt D q :=
        mem_rootedTreesAt_iff.mpr ⟨hind_verts, hq', hq_tree⟩
      have hr_not_ind : r ∉ (T.induce D).verts := by rw [hind_verts]; exact hrD
      have hT_eq_attach :
          T = attachExitArc (T.induce D) hq' hr_not_ind (T.adj_sub hqy) := by
        ext u v
        · simp [attachExitArc, hverts]
        · simp only [attachExitArc, Digraph.Subgraph.induce_adj]
          constructor
          · intro huv
            rcases (hT_out u v huv) with ⟨huD, hvD | ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨huD, hvD, huv⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨_, _, huv⟩ | ⟨rfl, rfl⟩)
            · exact huv
            · exact hqy
      have hwt_eq : W.totalWeight T.spanningCoe =
          W.totalWeight (T.induce D).spanningCoe + W.weight q r := by
        conv_lhs => rw [hT_eq_attach]
        exact totalWeight_attachExitArc hind_at hrD (T.adj_sub hqy)
      have hT_wt_real : W.minOutTreeWeight D = (W.totalWeight T.spanningCoe : EReal) :=
        (mem_minOutTrees_iff.mp hT).2.symm
      rw [hT_wt_real, hwt_eq, EReal.coe_add]
      refine iInf₂_le_of_le q hqD ?_
      exact add_le_add (W.minRootedTreeWeightAt_le_of_mem hind_at)
        (iInf₂_le_of_le r hrD (iInf_le _ (T.adj_sub hqy)))
    · have hemp : W.outTrees D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [minOutTreeWeight_def, minSubgraphWeight_eq_top_of_empty hemp]
      exact le_top

/-- A subgraph `T` of `W.graph` belongs to `W.outTrees D` if and only if it is obtained by
attaching an arc `(q, r)` (`r ∉ D`, `W.graph.Adj q r`) to some `T₀ ∈ W.rootedTreesAt D q`. -/
theorem mem_outTrees_iff_exists_attach {W : WeightedDigraph V} {D : Set V}
    {T : W.graph.Subgraph} :
    T ∈ W.outTrees D ↔
      ∃ q ∈ D, ∃ r ∉ D, W.graph.Adj q r ∧ T.induce D ∈ W.rootedTreesAt D q ∧
        T.verts = insert r D ∧
        ∀ u v, T.Adj u v ↔ (T.induce D).Adj u v ∨ (u = q ∧ v = r) := by
  constructor
  · intro hT
    obtain ⟨r, hrD, hverts, _, ⟨_, q, hqD, ⟨hq', hq_tree⟩, hqy, hT_out⟩, _⟩ :=
      outTrees_properties hT
    have hind_verts : (T.induce D).verts = D := by
      simp [Digraph.Subgraph.induce_verts, hverts]
    have hind_at : T.induce D ∈ W.rootedTreesAt D q :=
      mem_rootedTreesAt_iff.mpr ⟨hind_verts, hq', hq_tree⟩
    refine ⟨q, hqD, r, hrD, T.adj_sub hqy, hind_at, hverts, fun u v ↦ ?_⟩
    simp only [Digraph.Subgraph.induce_adj]
    constructor
    · intro huv
      rcases (hT_out u v huv) with ⟨huD, hvD | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨huD, hvD, huv⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨_, _, huv⟩ | ⟨rfl, rfl⟩)
      · exact huv
      · exact hqy
  · rintro ⟨q, hqD, r, hrD, hqr, hT₀, hverts, hadj⟩
    obtain ⟨hT₀_verts, hq_ind, _⟩ := mem_rootedTreesAt_iff.mp hT₀
    have hr_not_ind : r ∉ (T.induce D).verts := by rw [hT₀_verts]; exact hrD
    have heq : T = attachExitArc (T.induce D) hq_ind hr_not_ind hqr := by
      ext u v
      · simp [attachExitArc, hverts]
      · dsimp only [attachExitArc]
        exact hadj u v
    rw [heq]
    exact attachExitArc_mem_outTrees hT₀ hrD hqr

end SubsetTrees

end WeightedDigraph

