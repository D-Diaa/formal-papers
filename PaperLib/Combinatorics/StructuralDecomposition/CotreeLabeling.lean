module

public import PaperLib.Combinatorics.PhylogeneticTree.RootedTriple
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

import Mathlib.Basic.Finite.Sum

/-!
# Explicit Cotrees, Internal-Node Binary Labelings, and the Cograph Characterization

This module develops explicit cotree representations `SimpleGraph.Cotree V W` of simple graphs on
a vertex type `V`, consisting of a rooted unweighted phylogenetic `V`-tree
`PhylogeneticTree.PhylogeneticTreeGraph V W` paired with a binary node labeling `W → Bool`
(where `true` represents `1` / complete join and `false` represents `0` / disjoint union), and
proves the full equivalence between inductive cotrees (`SimpleGraph.IsCotree`), explicit cotree
explanations (`SimpleGraph.Cotree.Explains`), internal-vertex labelings (`Cotree.ofInnerLabel`),
complement closure, `P₄`-freeness (`SimpleGraph.IsCograph`), and hereditary closure on induced
subgraphs.

## Main declarations

- **Cotree representation and internal labelings**:
  `SimpleGraph.Cotree`, `SimpleGraph.Cotree.Explains`, `SimpleGraph.Cotree.explains_def`,
  `SimpleGraph.Cotree.explains_iff`, `SimpleGraph.Cotree.ofInnerLabel`,
  `SimpleGraph.Cotree.ofInnerLabel_label_lca`, `SimpleGraph.Cotree.ofInnerLabel_explains_iff`,
  `SimpleGraph.Cotree.ofPlantedPhyloTree`.
- **Algebraic cotree constructors**:
  `SimpleGraph.Cotree.ofSubsingleton`, `SimpleGraph.Cotree.compl`,
  `SimpleGraph.Cotree.relabel`, `SimpleGraph.Cotree.combine`,
  `SimpleGraph.Cotree.sum`, `SimpleGraph.Cotree.join`.
- **Equivalence with cographs**:
  `SimpleGraph.Cotree.Explains.isCograph`, `SimpleGraph.IsCotree.exists_cotree`,
  `SimpleGraph.isCotree_iff_exists_cotree`, `SimpleGraph.isCograph_iff_exists_cotree`,
  `SimpleGraph.isCograph_iff_exists_ofInnerLabel`,
  `SimpleGraph.isCograph_iff_forall_induce_isCograph`,
  `SimpleGraph.tfae_isCograph_cotree`.
-/

public section

namespace SimpleGraph

universe u v w v₁ v₂

/-! ### 1. Explicit Cotrees and Explanation Predicate -/

section CotreeDef

/-- An explicit cotree on vertex set `V` over tree vertices `W`: a rooted unweighted phylogenetic
`V`-tree `tree` equipped with a binary node labeling `label : W → Bool` (`true` for complete join,
`false` for disjoint union). -/
structure Cotree (V : Type u) (W : Type v) where
  /-- Underlying rooted phylogenetic tree with leaves indexed by `V`. -/
  tree : PhylogeneticTree.PhylogeneticTreeGraph V W
  /-- Binary node labeling (`true` = `1`, `false` = `0`). -/
  label : W → Bool

namespace Cotree

@[ext]
theorem ext {V : Type u} {W : Type v} {c₁ c₂ : Cotree V W}
    (htree : c₁.tree = c₂.tree) (hlabel : c₁.label = c₂.label) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at htree hlabel; subst htree; subst hlabel; rfl

/-- A cotree `c : Cotree V W` *explains* a simple graph `G : SimpleGraph V` if distinct vertices
`x ≠ y` are adjacent in `G` precisely when `c.label (c.tree.lca x y) = true`. -/
def Explains {V : Type u} {W : Type v} (c : Cotree V W) (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ c.label (c.tree.lca x y) = true)

theorem explains_def {V : Type u} {W : Type v} (c : Cotree V W) (G : SimpleGraph V) :
    c.Explains G = (∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ c.label (c.tree.lca x y) = true)) := by
  simp [Explains]

@[simp]
theorem explains_iff {V : Type u} {W : Type v} {c : Cotree V W} {G : SimpleGraph V} :
    c.Explains G ↔ ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ c.label (c.tree.lca x y) = true) := by
  simp [Explains]

/-- Constructs a `Cotree V W` from a rooted phylogenetic tree `T` and an internal-vertex labeling
`t : {w : W // w ∉ Set.range T.leaf} → Bool` (`V⁰(T) → Bool`). -/
noncomputable def ofInnerLabel {V : Type u} {W : Type v}
    (T : PhylogeneticTree.PhylogeneticTreeGraph V W)
    (t : {w : W // w ∉ Set.range T.leaf} → Bool) : Cotree V W where
  tree := T
  label w := by classical exact if h : w ∈ Set.range T.leaf then false else t ⟨w, h⟩

@[simp]
theorem ofInnerLabel_tree {V : Type u} {W : Type v}
    (T : PhylogeneticTree.PhylogeneticTreeGraph V W)
    (t : {w : W // w ∉ Set.range T.leaf} → Bool) :
    (ofInnerLabel T t).tree = T := by
  simp [ofInnerLabel]

theorem ofInnerLabel_label_lca {V : Type u} {W : Type v}
    (T : PhylogeneticTree.PhylogeneticTreeGraph V W)
    (t : {w : W // w ∉ Set.range T.leaf} → Bool) {x y : V} (hxy : x ≠ y) :
    (ofInnerLabel T t).label (T.lca x y) =
      t ⟨T.lca x y, T.lca_notMem_range_leaf_of_ne hxy⟩ := by
  classical
  unfold ofInnerLabel
  exact dite_eq_right (T.lca_notMem_range_leaf_of_ne hxy)

theorem ofInnerLabel_explains_iff {V : Type u} {W : Type v}
    (T : PhylogeneticTree.PhylogeneticTreeGraph V W)
    (t : {w : W // w ∉ Set.range T.leaf} → Bool) (G : SimpleGraph V) :
    (ofInnerLabel T t).Explains G ↔
      ∀ ⦃x y : V⦄ (hxy : x ≠ y),
        (G.Adj x y ↔ t ⟨T.lca x y, T.lca_notMem_range_leaf_of_ne hxy⟩ = true) := by
  simp only [explains_iff, ofInnerLabel_tree]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · simpa [ofInnerLabel_label_lca T t hxy] using h hxy
  · simpa [ofInnerLabel_label_lca T t hxy] using h hxy

/-- Constructs a `Cotree V {w : W // w ≠ T.plantedRoot}` from a planted phylogenetic tree
`T : PlantedPhyloTree V W` and a vertex labeling `l : W → Bool`. -/
def ofPlantedPhyloTree {V : Type u} {W : Type v}
    (T : PhylogeneticTree.PlantedPhyloTree V W) (l : W → Bool) :
    Cotree V {w : W // w ≠ T.plantedRoot} where
  tree := T.toPhylogeneticTreeGraph
  label w := l w.1

@[simp]
theorem ofPlantedPhyloTree_tree {V : Type u} {W : Type v}
    (T : PhylogeneticTree.PlantedPhyloTree V W) (l : W → Bool) :
    (ofPlantedPhyloTree T l).tree = T.toPhylogeneticTreeGraph := by
  simp [ofPlantedPhyloTree]

@[simp]
theorem ofPlantedPhyloTree_label {V : Type u} {W : Type v}
    (T : PhylogeneticTree.PlantedPhyloTree V W) (l : W → Bool) (w : {w : W // w ≠ T.plantedRoot}) :
    (ofPlantedPhyloTree T l).label w = l w.1 := by
  simp [ofPlantedPhyloTree]

theorem ofPlantedPhyloTree_explains_iff {V : Type u} {W : Type v}
    (T : PhylogeneticTree.PlantedPhyloTree V W) (l : W → Bool) (G : SimpleGraph V) :
    (ofPlantedPhyloTree T l).Explains G ↔
      ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ l (T.lca x y) = true) := by
  simp only [explains_iff, ofPlantedPhyloTree_tree, ofPlantedPhyloTree_label,
    PhylogeneticTree.PlantedPhyloTree.toPhylogeneticTreeGraph_lca]

end Cotree

end CotreeDef

/-! ### 2. Base, Complement, Relabeling, Sum, and Join Cotrees -/

section Constructors

namespace Cotree

/-- Canonical `1`-vertex cotree explaining any simple graph on a `[Subsingleton V]` type. -/
def ofSubsingleton (V : Type u) [Subsingleton V] : Cotree V (ULift.{v} Unit) where
  tree :=
    { graph := ⊥
      isTree := ⟨⟨fun a b ↦ (Subsingleton.elim a b) ▸ SimpleGraph.Reachable.refl a⟩,
        fun {u} c hc ↦ match c with
          | .nil => absurd hc.three_le_length (by simp)
          | .cons h _ => absurd h (by simp)⟩
      finite_verts := inferInstance
      root := ⟨()⟩
      leaf := ⟨fun _ ↦ ⟨()⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      leaf_ncard_le_one := fun _ ↦ by simp
      no_nonroot_ncard_two := fun w hw ↦ absurd (Subsingleton.elim w ⟨()⟩) hw
      leaves_cover_ncard_le_one := fun w hw _ ↦ absurd (Subsingleton.elim w ⟨()⟩) hw
      root_ncard_ne_one := by simp }
  label _ := false

@[simp]
theorem ofSubsingleton_graph (V : Type u) [Subsingleton V] :
    (ofSubsingleton.{u, v} V).tree.graph = ⊥ := by
  simp [ofSubsingleton]

@[simp]
theorem ofSubsingleton_root (V : Type u) [Subsingleton V] :
    (ofSubsingleton.{u, v} V).tree.root = ⟨()⟩ := by
  simp [ofSubsingleton]

@[simp]
theorem ofSubsingleton_leaf (V : Type u) [Subsingleton V] (x : V) :
    (ofSubsingleton.{u, v} V).tree.leaf x = ⟨()⟩ := by
  unfold ofSubsingleton; rfl

@[simp]
theorem ofSubsingleton_label (V : Type u) [Subsingleton V] (w : ULift.{v} Unit) :
    (ofSubsingleton.{u, v} V).label w = false := by
  simp [ofSubsingleton]

theorem ofSubsingleton_explains {V : Type u} [Subsingleton V] (G : SimpleGraph V) :
    (ofSubsingleton.{u, v} V).Explains G :=
  fun x y hxy ↦ absurd (Subsingleton.elim x y) hxy

/-- Complementing node labels `b ↦ !b` complements the explained graph. -/
def compl {V : Type u} {W : Type v} (c : Cotree V W) : Cotree V W where
  tree := c.tree
  label w := !c.label w

@[simp]
theorem compl_tree {V : Type u} {W : Type v} (c : Cotree V W) : c.compl.tree = c.tree := by
  simp [compl]

@[simp]
theorem compl_label {V : Type u} {W : Type v} (c : Cotree V W) (w : W) :
    c.compl.label w = !c.label w := by
  simp [compl]

theorem compl_explains_iff {V : Type u} {W : Type v} (c : Cotree V W) (G : SimpleGraph V) :
    c.compl.Explains Gᶜ ↔ c.Explains G := by
  simp only [explains_iff, compl_tree, compl_label, compl_adj]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have h' := h hxy
    constructor
    · intro hadj
      by_contra hf
      have hfalse : c.label (c.tree.lca x y) = false := Bool.eq_false_iff.mpr hf
      have hne : (!c.label (c.tree.lca x y)) = true := by simp [hfalse]
      exact (h'.mpr hne).2 hadj
    · intro htrue
      by_contra hnad
      have heq := h'.mp ⟨hxy, hnad⟩
      simp [htrue] at heq
  · have h' := h hxy
    constructor
    · rintro ⟨_, hnad⟩
      have hf : c.label (c.tree.lca x y) ≠ true := fun ht ↦ hnad (h'.mpr ht)
      simp [Bool.eq_false_iff.mpr hf]
    · intro htrue
      refine ⟨hxy, fun hadj ↦ ?_⟩
      have ht : c.label (c.tree.lca x y) = true := h'.mp hadj
      simp [ht] at htrue

/-- Transports a cotree along a graph isomorphism `e : G ≃g H` by relabeling the taxa of
`c.tree`. -/
def relabel {V : Type u} {V' : Type w} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph V'}
    (e : G ≃g H) (c : Cotree V W) : Cotree V' W where
  tree := c.tree.relabelTaxa e.symm.toEquiv
  label := c.label

@[simp]
theorem relabel_tree {V : Type u} {V' : Type w} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph V'} (e : G ≃g H) (c : Cotree V W) :
    (c.relabel e).tree = c.tree.relabelTaxa e.symm.toEquiv := by
  simp [relabel]

@[simp]
theorem relabel_label {V : Type u} {V' : Type w} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph V'} (e : G ≃g H) (c : Cotree V W) :
    (c.relabel e).label = c.label := by
  simp [relabel]

theorem relabel_explains_iff {V : Type u} {V' : Type w} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph V'} (e : G ≃g H) (c : Cotree V W) :
    (c.relabel e).Explains H ↔ c.Explains G := by
  simp only [explains_iff, relabel_tree, relabel_label,
    PhylogeneticTree.PhylogeneticTreeGraph.relabelTaxa_lca,
    RelIso.coe_fn_toEquiv]
  constructor
  · intro h x y hxy
    simpa [e.map_adj_iff] using h (e.injective.ne hxy)
  · intro h x y hxy
    have he := h (e.symm.injective.ne hxy)
    simpa [← e.symm.map_adj_iff] using he

private def combineGraph {V₁ : Type*} {V₂ : Type*} {W₁ : Type*} {W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    SimpleGraph (Option (W₁ ⊕ W₂)) where
  Adj a b := match a, b with
    | none, some (.inl w) => w = T₁.root
    | some (.inl w), none => w = T₁.root
    | none, some (.inr w) => w = T₂.root
    | some (.inr w), none => w = T₂.root
    | some (.inl w₁), some (.inl w₂) => T₁.graph.Adj w₁ w₂
    | some (.inr w₁), some (.inr w₂) => T₂.graph.Adj w₁ w₂
    | _, _ => False
  symm := ⟨by
    intro a b h
    rcases a with _ | (w₁ | w₁) <;> rcases b with _ | (w₂ | w₂) <;> simp only at h ⊢
    · exact h
    · exact h
    · exact h
    · exact h.symm
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with _ | (w | w) <;> simp only at h
    · exact T₁.graph.loopless.irrefl w h
    · exact T₂.graph.loopless.irrefl w h⟩

private def combineLeftHom {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    T₁.graph →g combineGraph T₁ T₂ where
  toFun w := some (.inl w)
  map_rel' h := h

private def combineRightHom {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    T₂.graph →g combineGraph T₁ T₂ where
  toFun w := some (.inr w)
  map_rel' h := h

private lemma combine_isTree {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    (combineGraph T₁ T₂).IsTree := by
  have := T₁.finite_verts
  have := T₂.finite_verts
  have reach_none : ∀ a : Option (W₁ ⊕ W₂), (combineGraph T₁ T₂).Reachable a none := by
    rintro (_ | (w | w))
    · exact SimpleGraph.Reachable.refl none
    · obtain ⟨p⟩ := T₁.isTree.connected.preconnected w T₁.root
      have hreach : (combineGraph T₁ T₂).Reachable (some (.inl w)) (some (.inl T₁.root)) :=
        ⟨p.map (combineLeftHom T₁ T₂)⟩
      exact SimpleGraph.Reachable.trans hreach
        (SimpleGraph.Adj.reachable (by simp [combineGraph]))
    · obtain ⟨p⟩ := T₂.isTree.connected.preconnected w T₂.root
      have hreach : (combineGraph T₁ T₂).Reachable (some (.inr w)) (some (.inr T₂.root)) :=
        ⟨p.map (combineRightHom T₁ T₂)⟩
      exact SimpleGraph.Reachable.trans hreach
        (SimpleGraph.Adj.reachable (by simp [combineGraph]))
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨{ preconnected := fun a b ↦ (reach_none a).trans (reach_none b).symm
            nonempty := ⟨none⟩ }, ?_⟩
  let G := combineGraph T₁ T₂
  let embL : W₁ → Option (W₁ ⊕ W₂) := fun w ↦ some (.inl w)
  let embR : W₂ → Option (W₁ ⊕ W₂) := fun w ↦ some (.inr w)
  let f : Unit ⊕ Unit ⊕ T₁.graph.edgeSet ⊕ T₂.graph.edgeSet → G.edgeSet := fun x ↦ match x with
    | .inl () => ⟨s(none, some (.inl T₁.root)), by simp [G, combineGraph]⟩
    | .inr (.inl ()) => ⟨s(none, some (.inr T₂.root)), by simp [G, combineGraph]⟩
    | .inr (.inr (.inl e)) => ⟨e.1.map embL, by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ u v
        exact hs⟩
    | .inr (.inr (.inr e)) => ⟨e.1.map embR, by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ u v
        exact hs⟩
  have hf_inj : Function.Injective f := by
    have hinjL : Function.Injective embL := fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)
    have hinjR : Function.Injective embR := fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)
    rintro (_ | _ | e₁ | e₁) (_ | _ | e₂ | e₂) heq
    · rfl
    · simp [f] at heq
    · rcases e₂ with ⟨s, _⟩; induction s using Sym2.ind with | _ u v
      simp [f, embL] at heq
    · rcases e₂ with ⟨s, _⟩; induction s using Sym2.ind with | _ u v
      simp [f, embR] at heq
    · simp [f] at heq
    · rfl
    · rcases e₂ with ⟨s, _⟩; induction s using Sym2.ind with | _ u v
      simp [f, embL] at heq
    · rcases e₂ with ⟨s, _⟩; induction s using Sym2.ind with | _ u v
      simp [f, embR] at heq
    · rcases e₁ with ⟨s, _⟩; induction s using Sym2.ind with | _ u v
      simp [f, embL] at heq
    · rcases e₁ with ⟨s, _⟩; induction s using Sym2.ind with | _ u v
      simp [f, embL] at heq
    · rcases e₁ with ⟨s₁, _⟩; rcases e₂ with ⟨s₂, _⟩
      have hmap : s₁.map embL = s₂.map embL := Subtype.mk.inj heq
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (Subtype.ext ((Sym2.map.injective hinjL) hmap))
    · rcases e₁ with ⟨s₁, _⟩; rcases e₂ with ⟨s₂, _⟩
      induction s₁ using Sym2.ind with | _ u₁ v₁
      induction s₂ using Sym2.ind with | _ u₂ v₂
      simp [f, embL, embR] at heq
    · rcases e₁ with ⟨s, _⟩; induction s using Sym2.ind with | _ u v
      simp [f, embR] at heq
    · rcases e₁ with ⟨s, _⟩; induction s using Sym2.ind with | _ u v
      simp [f, embR] at heq
    · rcases e₁ with ⟨s₁, _⟩; rcases e₂ with ⟨s₂, _⟩
      induction s₁ using Sym2.ind with | _ u₁ v₁
      induction s₂ using Sym2.ind with | _ u₂ v₂
      simp [f, embL, embR] at heq
    · rcases e₁ with ⟨s₁, _⟩; rcases e₂ with ⟨s₂, _⟩
      have hmap : s₁.map embR = s₂.map embR := Subtype.mk.inj heq
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr)
        (Subtype.ext ((Sym2.map.injective hinjR) hmap))
  have hf_surj : Function.Surjective f := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b
    rcases a with _ | (u | u) <;> rcases b with _ | (v | v)
    · exact absurd hs (by simp [G, combineGraph])
    · obtain rfl : v = T₁.root := hs
      exact ⟨.inl (), rfl⟩
    · obtain rfl : v = T₂.root := hs
      exact ⟨.inr (.inl ()), rfl⟩
    · obtain rfl : u = T₁.root := hs
      exact ⟨.inl (), Subtype.ext Sym2.eq_swap⟩
    · exact ⟨.inr (.inr (.inl ⟨s(u, v), hs⟩)), rfl⟩
    · exact absurd hs (by simp [G, combineGraph])
    · obtain rfl : u = T₂.root := hs
      exact ⟨.inr (.inl ()), Subtype.ext Sym2.eq_swap⟩
    · exact absurd hs (by simp [G, combineGraph])
    · exact ⟨.inr (.inr (.inr ⟨s(u, v), hs⟩)), rfl⟩
  have heq_card := Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  let _ := Fintype.ofFinite W₁
  let _ := Fintype.ofFinite W₂
  let _ := Fintype.ofFinite T₁.graph.edgeSet
  let _ := Fintype.ofFinite T₂.graph.edgeSet
  let _ := Fintype.ofFinite G.edgeSet
  have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp T₁.isTree).2
  have h2 := (SimpleGraph.isTree_iff_connected_and_card.mp T₂.isTree).2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 h2
  rw [← heq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_option] at h1 h2 ⊢
  omega

private lemma combine_neighborSet_none {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    (combineGraph T₁ T₂).neighborSet none = {some (.inl T₁.root), some (.inr T₂.root)} := by
  ext x
  rcases x with _ | (w | w)
  · simp [SimpleGraph.mem_neighborSet, combineGraph]
  · simp [SimpleGraph.mem_neighborSet, combineGraph]
  · simp [SimpleGraph.mem_neighborSet, combineGraph]

private lemma combine_neighborSet_inl_of_ne {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) {w : W₁} (hw : w ≠ T₁.root) :
    (combineGraph T₁ T₂).neighborSet (some (.inl w)) =
      (fun u ↦ some (.inl u)) '' T₁.graph.neighborSet w := by
  ext x
  rcases x with _ | (u | u)
  · simpa [SimpleGraph.mem_neighborSet, combineGraph] using hw
  · constructor
    · intro h; exact ⟨u, h, rfl⟩
    · rintro ⟨z, hz, heq⟩
      obtain rfl := Sum.inl.inj (Option.some.inj heq)
      exact hz
  · simp [SimpleGraph.mem_neighborSet, combineGraph]

private lemma combine_neighborSet_inl_root {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    (combineGraph T₁ T₂).neighborSet (some (.inl T₁.root)) =
      insert none ((fun u ↦ some (.inl u)) '' T₁.graph.neighborSet T₁.root) := by
  ext x
  rcases x with _ | (u | u)
  · simp [SimpleGraph.mem_neighborSet, combineGraph]
  · constructor
    · intro h; exact Or.inr ⟨u, h, rfl⟩
    · rintro (h | ⟨z, hz, heq⟩)
      · cases h
      · obtain rfl := Sum.inl.inj (Option.some.inj heq)
        exact hz
  · simp [SimpleGraph.mem_neighborSet, combineGraph]

private lemma combine_neighborSet_inr_of_ne {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) {w : W₂} (hw : w ≠ T₂.root) :
    (combineGraph T₁ T₂).neighborSet (some (.inr w)) =
      (fun u ↦ some (.inr u)) '' T₂.graph.neighborSet w := by
  ext x
  rcases x with _ | (u | u)
  · simpa [SimpleGraph.mem_neighborSet, combineGraph] using hw
  · simp [SimpleGraph.mem_neighborSet, combineGraph]
  · constructor
    · intro h; exact ⟨u, h, rfl⟩
    · rintro ⟨z, hz, heq⟩
      obtain rfl := Sum.inr.inj (Option.some.inj heq)
      exact hz

private lemma combine_neighborSet_inr_root {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    (combineGraph T₁ T₂).neighborSet (some (.inr T₂.root)) =
      insert none ((fun u ↦ some (.inr u)) '' T₂.graph.neighborSet T₂.root) := by
  ext x
  rcases x with _ | (u | u)
  · simp [SimpleGraph.mem_neighborSet, combineGraph]
  · simp [SimpleGraph.mem_neighborSet, combineGraph]
  · constructor
    · intro h; exact Or.inr ⟨u, h, rfl⟩
    · rintro (h | ⟨z, hz, heq⟩)
      · cases h
      · obtain rfl := Sum.inr.inj (Option.some.inj heq)
        exact hz

private lemma ncard_neighborSet_combine_inl_root {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    ((combineGraph T₁ T₂).neighborSet (some (.inl T₁.root))).ncard =
      (T₁.graph.neighborSet T₁.root).ncard + 1 := by
  have := T₁.finite_verts
  have hinj : Function.Injective (fun u : W₁ ↦ (some (.inl u) : Option (W₁ ⊕ W₂))) :=
    fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)
  rw [combine_neighborSet_inl_root, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_image_of_injective _ hinj]

private lemma ncard_neighborSet_combine_inr_root {V₁ V₂ W₁ W₂ : Type*}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    ((combineGraph T₁ T₂).neighborSet (some (.inr T₂.root))).ncard =
      (T₂.graph.neighborSet T₂.root).ncard + 1 := by
  have := T₂.finite_verts
  have hinj : Function.Injective (fun u : W₂ ↦ (some (.inr u) : Option (W₁ ⊕ W₂))) :=
    fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)
  rw [combine_neighborSet_inr_root, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_image_of_injective _ hinj]

private lemma ge_two_of_nontrivial {α : Type*} [Finite α] [Nontrivial α] : 2 ≤ Nat.card α := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private def combineTree {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂]
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    PhylogeneticTree.PhylogeneticTreeGraph (V₁ ⊕ V₂) (Option (W₁ ⊕ W₂)) where
  graph := combineGraph T₁ T₂
  isTree := combine_isTree T₁ T₂
  finite_verts := let := T₁.finite_verts; let := T₂.finite_verts; inferInstance
  root := none
  leaf :=
    ⟨fun x ↦ match x with
      | .inl i => some (.inl (T₁.leaf i))
      | .inr j => some (.inr (T₂.leaf j)),
     fun a b h ↦ by
      rcases a with i | j <;> rcases b with i' | j'
      · exact congrArg Sum.inl (T₁.leaf.injective (Sum.inl.inj (Option.some.inj h)))
      · cases h
      · cases h
      · exact congrArg Sum.inr (T₂.leaf.injective (Sum.inr.inj (Option.some.inj h)))⟩
  leaf_ncard_le_one := by
    have := T₁.finite_verts; have := T₂.finite_verts
    have := T₁.finite_taxa; have := T₂.finite_taxa
    rintro (i | j)
    · change ((combineGraph T₁ T₂).neighborSet (some (.inl (T₁.leaf i)))).ncard ≤ 1
      by_cases hsub : Subsingleton V₁
      · have := T₁.subsingleton_of_subsingleton_taxa
        rw [Subsingleton.elim (T₁.leaf i) T₁.root, ncard_neighborSet_combine_inl_root]
        have hempty : T₁.graph.neighborSet T₁.root = ∅ := by
          ext u; simp [Subsingleton.elim u T₁.root]
        rw [hempty, Set.ncard_empty]
      · have : Nontrivial V₁ := not_subsingleton_iff_nontrivial.mp hsub
        have hne := T₁.leaf_ne_root ge_two_of_nontrivial i
        have hinj : Function.Injective (fun u : W₁ ↦ (some (.inl u) : Option (W₁ ⊕ W₂))) :=
          fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)
        rw [combine_neighborSet_inl_of_ne T₁ T₂ hne, Set.ncard_image_of_injective _ hinj]
        exact T₁.leaf_ncard_le_one i
    · change ((combineGraph T₁ T₂).neighborSet (some (.inr (T₂.leaf j)))).ncard ≤ 1
      by_cases hsub : Subsingleton V₂
      · have := T₂.subsingleton_of_subsingleton_taxa
        rw [Subsingleton.elim (T₂.leaf j) T₂.root, ncard_neighborSet_combine_inr_root]
        have hempty : T₂.graph.neighborSet T₂.root = ∅ := by
          ext u; simp [Subsingleton.elim u T₂.root]
        rw [hempty, Set.ncard_empty]
      · have : Nontrivial V₂ := not_subsingleton_iff_nontrivial.mp hsub
        have hne := T₂.leaf_ne_root ge_two_of_nontrivial j
        have hinj : Function.Injective (fun u : W₂ ↦ (some (.inr u) : Option (W₁ ⊕ W₂))) :=
          fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)
        rw [combine_neighborSet_inr_of_ne T₁ T₂ hne, Set.ncard_image_of_injective _ hinj]
        exact T₂.leaf_ncard_le_one j
  no_nonroot_ncard_two := by
    have := T₁.finite_verts; have := T₂.finite_verts
    have := T₁.finite_taxa; have := T₂.finite_taxa
    rintro (_ | (w | w)) hw
    · exact (hw rfl).elim
    · by_cases hroot : w = T₁.root
      · subst hroot
        rw [ncard_neighborSet_combine_inl_root]
        by_cases hsub : Subsingleton V₁
        · have := T₁.subsingleton_of_subsingleton_taxa
          have hempty : T₁.graph.neighborSet T₁.root = ∅ := by
            ext u; simp [Subsingleton.elim u T₁.root]
          rw [hempty, Set.ncard_empty]
          decide
        · have : Nontrivial V₁ := not_subsingleton_iff_nontrivial.mp hsub
          have h2 := T₁.root_ncard_ge_two ge_two_of_nontrivial
          omega
      · have hinj : Function.Injective (fun u : W₁ ↦ (some (.inl u) : Option (W₁ ⊕ W₂))) :=
          fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)
        rw [combine_neighborSet_inl_of_ne T₁ T₂ hroot, Set.ncard_image_of_injective _ hinj]
        exact T₁.no_nonroot_ncard_two w hroot
    · by_cases hroot : w = T₂.root
      · subst hroot
        rw [ncard_neighborSet_combine_inr_root]
        by_cases hsub : Subsingleton V₂
        · have := T₂.subsingleton_of_subsingleton_taxa
          have hempty : T₂.graph.neighborSet T₂.root = ∅ := by
            ext u; simp [Subsingleton.elim u T₂.root]
          rw [hempty, Set.ncard_empty]
          decide
        · have : Nontrivial V₂ := not_subsingleton_iff_nontrivial.mp hsub
          have h2 := T₂.root_ncard_ge_two ge_two_of_nontrivial
          omega
      · have hinj : Function.Injective (fun u : W₂ ↦ (some (.inr u) : Option (W₁ ⊕ W₂))) :=
          fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)
        rw [combine_neighborSet_inr_of_ne T₁ T₂ hroot, Set.ncard_image_of_injective _ hinj]
        exact T₂.no_nonroot_ncard_two w hroot
  leaves_cover_ncard_le_one := by
    have := T₁.finite_verts; have := T₂.finite_verts
    have := T₁.finite_taxa; have := T₂.finite_taxa
    rintro (_ | (w | w)) hw hle
    · exact (hw rfl).elim
    · by_cases hroot : w = T₁.root
      · subst hroot
        rw [ncard_neighborSet_combine_inl_root] at hle
        by_cases hsub : Subsingleton V₁
        · have := T₁.subsingleton_of_subsingleton_taxa
          obtain ⟨i₀⟩ := ‹Nonempty V₁›
          exact ⟨.inl i₀, congrArg (some ∘ Sum.inl) (Subsingleton.elim _ _)⟩
        · have : Nontrivial V₁ := not_subsingleton_iff_nontrivial.mp hsub
          have h2 := T₁.root_ncard_ge_two ge_two_of_nontrivial
          omega
      · have hinj : Function.Injective (fun u : W₁ ↦ (some (.inl u) : Option (W₁ ⊕ W₂))) :=
          fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)
        rw [combine_neighborSet_inl_of_ne T₁ T₂ hroot, Set.ncard_image_of_injective _ hinj] at hle
        obtain ⟨i, hi⟩ := T₁.leaves_cover_ncard_le_one w hroot hle
        exact ⟨.inl i, congrArg (some ∘ Sum.inl) hi⟩
    · by_cases hroot : w = T₂.root
      · subst hroot
        rw [ncard_neighborSet_combine_inr_root] at hle
        by_cases hsub : Subsingleton V₂
        · have := T₂.subsingleton_of_subsingleton_taxa
          obtain ⟨j₀⟩ := ‹Nonempty V₂›
          exact ⟨.inr j₀, congrArg (some ∘ Sum.inr) (Subsingleton.elim _ _)⟩
        · have : Nontrivial V₂ := not_subsingleton_iff_nontrivial.mp hsub
          have h2 := T₂.root_ncard_ge_two ge_two_of_nontrivial
          omega
      · have hinj : Function.Injective (fun u : W₂ ↦ (some (.inr u) : Option (W₁ ⊕ W₂))) :=
          fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)
        rw [combine_neighborSet_inr_of_ne T₁ T₂ hroot, Set.ncard_image_of_injective _ hinj] at hle
        obtain ⟨j, hj⟩ := T₂.leaves_cover_ncard_le_one w hroot hle
        exact ⟨.inr j, congrArg (some ∘ Sum.inr) hj⟩
  root_ncard_ne_one := by
    rw [combine_neighborSet_none]
    have hne : (some (.inl T₁.root) : Option (W₁ ⊕ W₂)) ≠ some (.inr T₂.root) := by simp
    rw [Set.ncard_pair hne]
    omega

/-- Combines two nonempty cotrees `c₁` and `c₂` under a new root labeled `b : Bool`. -/
def combine {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂]
    (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    Cotree (V₁ ⊕ V₂) (Option (W₁ ⊕ W₂)) where
  tree := combineTree c₁.tree c₂.tree
  label w := match w with
    | none => b
    | some (.inl w₁) => c₁.label w₁
    | some (.inr w₂) => c₂.label w₂

@[simp]
theorem combine_root {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    (combine b c₁ c₂).tree.root = none := by
  simp [combine, combineTree]

@[simp]
theorem combine_leaf_inl {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (i : V₁) :
    (combine b c₁ c₂).tree.leaf (.inl i) = some (.inl (c₁.tree.leaf i)) := by
  simp only [combine, combineTree]; rfl

@[simp]
theorem combine_leaf_inr {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (j : V₂) :
    (combine b c₁ c₂).tree.leaf (.inr j) = some (.inr (c₂.tree.leaf j)) := by
  simp only [combine, combineTree]; rfl

@[simp]
theorem combine_label_none {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    (combine b c₁ c₂).label none = b := by
  simp [combine]

@[simp]
theorem combine_label_inl {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (w : W₁) :
    (combine b c₁ c₂).label (some (.inl w)) = c₁.label w := by
  simp [combine]

@[simp]
theorem combine_label_inr {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (w : W₂) :
    (combine b c₁ c₂).label (some (.inr w)) = c₂.label w := by
  simp [combine]

private lemma combineGraph_isAncestor_inl {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂)
    (u : Option (W₁ ⊕ W₂)) (v : W₁) :
    (combine_isTree T₁ T₂).IsAncestor none u (some (.inl v)) ↔
      u = none ∨ ∃ w : W₁, u = some (.inl w) ∧ T₁.isTree.IsAncestor T₁.root w v := by
  let p₁ := T₁.isTree.uniquePath T₁.root v
  have hL : ∀ w : W₁, combineLeftHom T₁ T₂ w = some (.inl w) := fun _ ↦ rfl
  have hadj : (combineGraph T₁ T₂).Adj none ((combineLeftHom T₁ T₂) T₁.root) := by
    rw [hL]; simp [combineGraph]
  let q : (combineGraph T₁ T₂).Walk none ((combineLeftHom T₁ T₂) v) :=
    .cons hadj (p₁.map (combineLeftHom T₁ T₂))
  have hq_path : q.IsPath := by
    refine SimpleGraph.Walk.IsPath.cons ?_ ?_
    · exact (T₁.isTree.uniquePath_isPath T₁.root v).map fun _ _ h ↦
        Sum.inl.inj (Option.some.inj h)
    · rw [SimpleGraph.Walk.support_map, List.mem_map]
      rintro ⟨w, _, hw⟩
      rw [hL] at hw
      cases hw
  have hu_eq : (combine_isTree T₁ T₂).uniquePath none (some (.inl v)) = q :=
    ((combine_isTree T₁ T₂).uniquePath_eq_of_isPath hq_path).symm
  rw [(combine_isTree T₁ T₂).isAncestor_def, hu_eq]
  change u ∈ q.support ↔ _
  dsimp only [q]
  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_map, List.mem_cons, List.mem_map]
  simp only [hL, T₁.isTree.isAncestor_def]
  constructor
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨w, rfl, hw⟩
  · rintro (rfl | ⟨w, rfl, hw⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨w, hw, rfl⟩

private lemma combineGraph_isAncestor_inr {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂)
    (u : Option (W₁ ⊕ W₂)) (v : W₂) :
    (combine_isTree T₁ T₂).IsAncestor none u (some (.inr v)) ↔
      u = none ∨ ∃ w : W₂, u = some (.inr w) ∧ T₂.isTree.IsAncestor T₂.root w v := by
  let p₂ := T₂.isTree.uniquePath T₂.root v
  have hR : ∀ w : W₂, combineRightHom T₁ T₂ w = some (.inr w) := fun _ ↦ rfl
  have hadj : (combineGraph T₁ T₂).Adj none ((combineRightHom T₁ T₂) T₂.root) := by
    rw [hR]; simp [combineGraph]
  let q : (combineGraph T₁ T₂).Walk none ((combineRightHom T₁ T₂) v) :=
    .cons hadj (p₂.map (combineRightHom T₁ T₂))
  have hq_path : q.IsPath := by
    refine SimpleGraph.Walk.IsPath.cons ?_ ?_
    · exact (T₂.isTree.uniquePath_isPath T₂.root v).map fun _ _ h ↦
        Sum.inr.inj (Option.some.inj h)
    · rw [SimpleGraph.Walk.support_map, List.mem_map]
      rintro ⟨w, _, hw⟩
      rw [hR] at hw
      cases hw
  have hu_eq : (combine_isTree T₁ T₂).uniquePath none (some (.inr v)) = q :=
    ((combine_isTree T₁ T₂).uniquePath_eq_of_isPath hq_path).symm
  rw [(combine_isTree T₁ T₂).isAncestor_def, hu_eq]
  change u ∈ q.support ↔ _
  dsimp only [q]
  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_map, List.mem_cons, List.mem_map]
  simp only [hR, T₂.isTree.isAncestor_def]
  constructor
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨w, rfl, hw⟩
  · rintro (rfl | ⟨w, rfl, hw⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨w, hw, rfl⟩

private lemma combine_isAncestor_inl {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂]
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂)
    (u : Option (W₁ ⊕ W₂)) (v : W₁) :
    (combineTree T₁ T₂).isTree.IsAncestor (combineTree T₁ T₂).root u (some (.inl v)) ↔
      u = none ∨ ∃ w : W₁, u = some (.inl w) ∧ T₁.isTree.IsAncestor T₁.root w v :=
  combineGraph_isAncestor_inl T₁ T₂ u v

private lemma combine_isAncestor_inr {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂]
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂)
    (u : Option (W₁ ⊕ W₂)) (v : W₂) :
    (combineTree T₁ T₂).isTree.IsAncestor (combineTree T₁ T₂).root u (some (.inr v)) ↔
      u = none ∨ ∃ w : W₂, u = some (.inr w) ∧ T₂.isTree.IsAncestor T₂.root w v :=
  combineGraph_isAncestor_inr T₁ T₂ u v

private lemma combineTree_root {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂]
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) :
    (combineTree T₁ T₂).root = none := by
  simp [combineTree]

private lemma combineTree_leaf_inl {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂]
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) (i : V₁) :
    (combineTree T₁ T₂).leaf (.inl i) = some (.inl (T₁.leaf i)) := by
  simp only [combineTree]; rfl

private lemma combineTree_leaf_inr {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂]
    (T₁ : PhylogeneticTree.PhylogeneticTreeGraph V₁ W₁)
    (T₂ : PhylogeneticTree.PhylogeneticTreeGraph V₂ W₂) (j : V₂) :
    (combineTree T₁ T₂).leaf (.inr j) = some (.inr (T₂.leaf j)) := by
  simp only [combineTree]; rfl

@[simp]
theorem combine_lca_inl_inl {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂)
    (i₁ i₂ : V₁) :
    (combine b c₁ c₂).tree.lca (.inl i₁) (.inl i₂) = some (.inl (c₁.tree.lca i₁ i₂)) := by
  let T := combineTree c₁.tree c₂.tree
  change T.lca (.inl i₁) (.inl i₂) = some (.inl (c₁.tree.lca i₁ i₂))
  have hanc : T.isTree.IsAncestor T.root (some (.inl (c₁.tree.lca i₁ i₂)))
      (T.lca (.inl i₁) (.inl i₂)) := by
    rw [T.isAncestor_lca_iff_isAncestor]
    refine ⟨?_, ?_⟩ <;> rw [combineTree_leaf_inl, combine_isAncestor_inl]
    · exact Or.inr ⟨_, rfl, c₁.tree.lca_isAncestor_left i₁ i₂⟩
    · exact Or.inr ⟨_, rfl, c₁.tree.lca_isAncestor_right i₁ i₂⟩
  have hleft := T.lca_isAncestor_left (.inl i₁) (.inl i₂)
  have hright := T.lca_isAncestor_right (.inl i₁) (.inl i₂)
  rw [combineTree_leaf_inl] at hleft hright
  rcases (combine_isAncestor_inl c₁.tree c₂.tree _ _).mp hleft with h0 | ⟨w, hw, hw1⟩
  · rw [h0, ← combineTree_root c₁.tree c₂.tree, T.isTree.isAncestor_root_iff] at hanc
    cases hanc
  · have hw2 : c₁.tree.isTree.IsAncestor c₁.tree.root w (c₁.tree.leaf i₂) := by
      rw [hw] at hright
      rcases (combine_isAncestor_inl c₁.tree c₂.tree _ _).mp hright with h0 | ⟨w', hw', hw'2⟩
      · cases h0
      · obtain rfl := Sum.inl.inj (Option.some.inj hw')
        exact hw'2
    have hanc' : c₁.tree.isTree.IsAncestor c₁.tree.root (c₁.tree.lca i₁ i₂) w := by
      rw [hw] at hanc
      rcases (combine_isAncestor_inl c₁.tree c₂.tree _ _).mp hanc with h0 | ⟨w', hw', hw'a⟩
      · cases h0
      · obtain rfl := Sum.inl.inj (Option.some.inj hw')
        exact hw'a
    have hw_lca : c₁.tree.isTree.IsAncestor c₁.tree.root w (c₁.tree.lca i₁ i₂) :=
      (c₁.tree.isAncestor_lca_iff_isAncestor).mpr ⟨hw1, hw2⟩
    rw [hw]
    exact congrArg (some ∘ Sum.inl) (c₁.tree.isTree.isAncestor_antisymm hw_lca hanc')

@[simp]
theorem combine_lca_inr_inr {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂)
    (j₁ j₂ : V₂) :
    (combine b c₁ c₂).tree.lca (.inr j₁) (.inr j₂) = some (.inr (c₂.tree.lca j₁ j₂)) := by
  let T := combineTree c₁.tree c₂.tree
  change T.lca (.inr j₁) (.inr j₂) = some (.inr (c₂.tree.lca j₁ j₂))
  have hanc : T.isTree.IsAncestor T.root (some (.inr (c₂.tree.lca j₁ j₂)))
      (T.lca (.inr j₁) (.inr j₂)) := by
    rw [T.isAncestor_lca_iff_isAncestor]
    refine ⟨?_, ?_⟩ <;> rw [combineTree_leaf_inr, combine_isAncestor_inr]
    · exact Or.inr ⟨_, rfl, c₂.tree.lca_isAncestor_left j₁ j₂⟩
    · exact Or.inr ⟨_, rfl, c₂.tree.lca_isAncestor_right j₁ j₂⟩
  have hleft := T.lca_isAncestor_left (.inr j₁) (.inr j₂)
  have hright := T.lca_isAncestor_right (.inr j₁) (.inr j₂)
  rw [combineTree_leaf_inr] at hleft hright
  rcases (combine_isAncestor_inr c₁.tree c₂.tree _ _).mp hleft with h0 | ⟨w, hw, hw1⟩
  · rw [h0, ← combineTree_root c₁.tree c₂.tree, T.isTree.isAncestor_root_iff] at hanc
    cases hanc
  · have hw2 : c₂.tree.isTree.IsAncestor c₂.tree.root w (c₂.tree.leaf j₂) := by
      rw [hw] at hright
      rcases (combine_isAncestor_inr c₁.tree c₂.tree _ _).mp hright with h0 | ⟨w', hw', hw'2⟩
      · cases h0
      · obtain rfl := Sum.inr.inj (Option.some.inj hw')
        exact hw'2
    have hanc' : c₂.tree.isTree.IsAncestor c₂.tree.root (c₂.tree.lca j₁ j₂) w := by
      rw [hw] at hanc
      rcases (combine_isAncestor_inr c₁.tree c₂.tree _ _).mp hanc with h0 | ⟨w', hw', hw'a⟩
      · cases h0
      · obtain rfl := Sum.inr.inj (Option.some.inj hw')
        exact hw'a
    have hw_lca : c₂.tree.isTree.IsAncestor c₂.tree.root w (c₂.tree.lca j₁ j₂) :=
      (c₂.tree.isAncestor_lca_iff_isAncestor).mpr ⟨hw1, hw2⟩
    rw [hw]
    exact congrArg (some ∘ Sum.inr) (c₂.tree.isTree.isAncestor_antisymm hw_lca hanc')

@[simp]
theorem combine_lca_inl_inr {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂)
    (i : V₁) (j : V₂) :
    (combine b c₁ c₂).tree.lca (.inl i) (.inr j) = none := by
  let T := combineTree c₁.tree c₂.tree
  change T.lca (.inl i) (.inr j) = none
  have hleft := T.lca_isAncestor_left (.inl i) (.inr j)
  have hright := T.lca_isAncestor_right (.inl i) (.inr j)
  rw [combineTree_leaf_inl] at hleft
  rw [combineTree_leaf_inr] at hright
  rcases (combine_isAncestor_inl c₁.tree c₂.tree _ _).mp hleft with h0 | ⟨w, hw, _⟩
  · exact h0
  · rw [hw] at hright
    rcases (combine_isAncestor_inr c₁.tree c₂.tree _ _).mp hright with h0 | ⟨w', hw', _⟩
    · cases h0
    · cases hw'

@[simp]
theorem combine_lca_inr_inl {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (b : Bool) (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂)
    (j : V₂) (i : V₁) :
    (combine b c₁ c₂).tree.lca (.inr j) (.inl i) = none := by
  rw [(combine b c₁ c₂).tree.lca_comm, combine_lca_inl_inr]

/-- Disjoint union of two nonempty cotrees under a `false` (`0`) root. -/
def sum {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    Cotree (V₁ ⊕ V₂) (Option (W₁ ⊕ W₂)) :=
  combine false c₁ c₂

theorem sum_def {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    c₁.sum c₂ = combine false c₁ c₂ := by
  simp [sum]

@[simp]
theorem sum_tree {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    (c₁.sum c₂).tree = (combine false c₁ c₂).tree := by
  simp [sum]

@[simp]
theorem sum_label_none {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    (c₁.sum c₂).label none = false := by
  simp [sum]

@[simp]
theorem sum_label_inl {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (w : W₁) :
    (c₁.sum c₂).label (some (.inl w)) = c₁.label w := by
  simp [sum]

@[simp]
theorem sum_label_inr {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (w : W₂) :
    (c₁.sum c₂).label (some (.inr w)) = c₂.label w := by
  simp [sum]

theorem sum_explains {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (h₁ : c₁.Explains G₁) (h₂ : c₂.Explains G₂) :
    (c₁.sum c₂).Explains (G₁ ⊕g G₂) := by
  rintro (x | x) (y | y) hxy
  · simp [sum, h₁ (fun h ↦ hxy (congrArg Sum.inl h))]
  · simp [sum]
  · simp [sum]
  · simp [sum, h₂ (fun h ↦ hxy (congrArg Sum.inr h))]

/-- Complete join of two nonempty cotrees under a `true` (`1`) root. -/
def join {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    Cotree (V₁ ⊕ V₂) (Option (W₁ ⊕ W₂)) :=
  combine true c₁ c₂

theorem join_def {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    c₁.join c₂ = combine true c₁ c₂ := by
  simp [join]

@[simp]
theorem join_tree {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    (c₁.join c₂).tree = (combine true c₁ c₂).tree := by
  simp [join]

@[simp]
theorem join_label_none {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) :
    (c₁.join c₂).label none = true := by
  simp [join]

@[simp]
theorem join_label_inl {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (w : W₁) :
    (c₁.join c₂).label (some (.inl w)) = c₁.label w := by
  simp [join]

@[simp]
theorem join_label_inr {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (w : W₂) :
    (c₁.join c₂).label (some (.inr w)) = c₂.label w := by
  simp [join]

theorem join_explains {V₁ : Type u} {V₂ : Type w} {W₁ : Type v₁} {W₂ : Type v₂}
    [Nonempty V₁] [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (c₁ : Cotree V₁ W₁) (c₂ : Cotree V₂ W₂) (h₁ : c₁.Explains G₁) (h₂ : c₂.Explains G₂) :
    (c₁.join c₂).Explains (G₁.join G₂) := by
  rintro (x | x) (y | y) hxy
  · simp [join, join_adj_inl, h₁ (fun h ↦ hxy (congrArg Sum.inl h))]
  · simp [join, join_adj_inl_inr]
  · simp [join, join_adj_inr_inl]
  · simp [join, join_adj_inr, h₂ (fun h ↦ hxy (congrArg Sum.inr h))]

end Cotree

end Constructors

/-! ### 3. Equivalence with Cographs, Complement Closure, and Hereditary Subgraphs -/

section Equivalence

private lemma displaysTriple_of_cotree_wedge {V : Type u} {W : Type v} {G : SimpleGraph V}
    {c : Cotree V W} (hc : c.Explains G) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : ¬ G.Adj x z) (hne_xz : x ≠ z) :
    c.tree.DisplaysTriple (PhylogeneticTree.RootedTriple.mk' x z y hne_xz hxy.ne hyz.symm.ne) := by
  have hxy_t : c.label (c.tree.lca x y) = true := (hc hxy.ne).mp hxy
  have hyz_t : c.label (c.tree.lca y z) = true := (hc hyz.ne).mp hyz
  have hxz_f : c.label (c.tree.lca x z) = false :=
    Bool.eq_false_iff.mpr ((hc hne_xz).not.mp hxz)
  rcases c.tree.displaysTriple_or_displaysFan hne_xz hxy.ne hyz.symm.ne with h | h | h | h
  · exact h
  · exfalso
    rw [PhylogeneticTree.PhylogeneticTreeGraph.displaysTriple_mk'] at h
    have heq := h.2.2
    rw [c.tree.lca_comm y z] at heq
    have : c.label (c.tree.lca x z) = c.label (c.tree.lca z y) := congrArg c.label heq
    rw [c.tree.lca_comm z y, hxz_f, hyz_t] at this
    cases this
  · exfalso
    rw [PhylogeneticTree.PhylogeneticTreeGraph.displaysTriple_mk'] at h
    have heq := h.2.2
    rw [c.tree.lca_comm z x, c.tree.lca_comm y x] at heq
    have : c.label (c.tree.lca x z) = c.label (c.tree.lca x y) := congrArg c.label heq
    rw [hxz_f, hxy_t] at this
    cases this
  · exfalso
    rw [PhylogeneticTree.PhylogeneticTreeGraph.displaysFan_mk'] at h
    have : c.label (c.tree.lca x z) = c.label (c.tree.lca x y) := congrArg c.label h.1
    rw [hxz_f, hxy_t] at this
    cases this

/-- Every simple graph explained by an explicit `Cotree` is a cograph (`P₄`-free). -/
theorem Cotree.Explains.isCograph {V : Type u} {W : Type v} {G : SimpleGraph V} {c : Cotree V W}
    (hc : c.Explains G) : G.IsCograph := by
  rw [isCograph_iff_forall_four]
  rintro a b c₀ d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hne_ac : a ≠ c₀ := by rintro rfl; exact hnad hcd
  have hne_ad : a ≠ d := by rintro rfl; exact hnac hcd.symm
  have hne_bd : b ≠ d := by rintro rfl; exact hnad hab
  have ht1 := displaysTriple_of_cotree_wedge hc hab hbc hnac hne_ac
  have ht2 := displaysTriple_of_cotree_wedge hc hbc hcd hnbd hne_bd
  rw [PhylogeneticTree.PhylogeneticTreeGraph.displaysTriple_mk'] at ht1 ht2
  rcases ht1 with ⟨hac_ab, hac_ne, hac_cb⟩
  rcases ht2 with ⟨hbd_bc, hbd_ne, hbd_dc⟩
  let T := c.tree
  let u : W := T.lca b c₀
  have hab_u : T.lca a b = u := by rw [hac_cb, T.lca_comm c₀ b]
  have hu_anc_ac : T.isTree.IsAncestor T.root u (T.lca a c₀) := by rw [← hab_u]; exact hac_ab
  have hu_ne_ac : u ≠ T.lca a c₀ := by rw [← hab_u]; exact hac_ne
  obtain ⟨w₁, ⟨hw₁_child, hw₁_anc⟩, -⟩ :=
    (T.isTree.mem_sector_ne_iff_existsUnique_child (o := T.root) (u := u)
      (v := T.lca a c₀)).mp ⟨hu_anc_ac, hu_ne_ac.symm⟩
  obtain ⟨w₂, ⟨hw₂_child, hw₂_anc⟩, -⟩ :=
    (T.isTree.mem_sector_ne_iff_existsUnique_child (o := T.root) (u := u)
      (v := T.lca b d)).mp ⟨hbd_bc, hbd_ne.symm⟩
  have hw₁_leaf_a : T.isTree.IsAncestor T.root w₁ (T.leaf a) :=
    T.isTree.isAncestor_trans hw₁_anc (T.lca_isAncestor_left a c₀)
  have hw₁_leaf_c : T.isTree.IsAncestor T.root w₁ (T.leaf c₀) :=
    T.isTree.isAncestor_trans hw₁_anc (T.lca_isAncestor_right a c₀)
  have hw₂_leaf_b : T.isTree.IsAncestor T.root w₂ (T.leaf b) :=
    T.isTree.isAncestor_trans hw₂_anc (T.lca_isAncestor_left b d)
  have hw₂_leaf_d : T.isTree.IsAncestor T.root w₂ (T.leaf d) :=
    T.isTree.isAncestor_trans hw₂_anc (T.lca_isAncestor_right b d)
  have hw_ne : w₁ ≠ w₂ := by
    rintro rfl
    have hw_anc_u : T.isTree.IsAncestor T.root w₁ u :=
      (T.isAncestor_lca_iff_isAncestor).mpr ⟨hw₂_leaf_b, hw₁_leaf_c⟩
    exact T.isTree.notMem_sector_of_isChild hw₁_child hw_anc_u
  have hu_anc_ad : T.isTree.IsAncestor T.root u (T.lca a d) :=
    (T.isAncestor_lca_iff_isAncestor).mpr
      ⟨T.isTree.isAncestor_trans hw₁_child.isAncestor hw₁_leaf_a,
       T.isTree.isAncestor_trans hw₂_child.isAncestor hw₂_leaf_d⟩
  have had_eq_u : T.lca a d = u := by
    by_contra had_ne_u
    obtain ⟨w, ⟨hw_child, hw_anc⟩, -⟩ :=
      (T.isTree.mem_sector_ne_iff_existsUnique_child (o := T.root) (u := u)
        (v := T.lca a d)).mp ⟨hu_anc_ad, had_ne_u⟩
    have ha_w : T.leaf a ∈ T.isTree.sector T.root w :=
      T.isTree.isAncestor_trans hw_anc (T.lca_isAncestor_left a d)
    have hd_w : T.leaf d ∈ T.isTree.sector T.root w :=
      T.isTree.isAncestor_trans hw_anc (T.lca_isAncestor_right a d)
    have hww₁ : w = w₁ := by
      by_contra hne
      exact Set.disjoint_left.mp
        (T.isTree.disjoint_sector_of_isChild_ne hw_child hw₁_child hne) ha_w hw₁_leaf_a
    have hww₂ : w = w₂ := by
      by_contra hne
      exact Set.disjoint_left.mp
        (T.isTree.disjoint_sector_of_isChild_ne hw_child hw₂_child hne) hd_w hw₂_leaf_d
    exact hw_ne (hww₁.symm.trans hww₂)
  have hbc_t : c.label u = true := (hc hbc.ne).mp hbc
  have had_f : c.label (T.lca a d) = false := Bool.eq_false_iff.mpr ((hc hne_ad).not.mp hnad)
  rw [had_eq_u, hbc_t] at had_f
  cases had_f

private def emptySumIso {V₁ V₂ : Type u} [IsEmpty V₁] (G : SimpleGraph V₁) (H : SimpleGraph V₂) :
    (G ⊕g H) ≃g H where
  toEquiv := Equiv.emptySum V₁ V₂
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · exact isEmptyElim x
    · exact isEmptyElim x
    · exact isEmptyElim y
    · simp

private def sumEmptyIso {V₁ V₂ : Type u} [IsEmpty V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂) :
    (G ⊕g H) ≃g G where
  toEquiv := Equiv.sumEmpty V₁ V₂
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · simp
    · exact isEmptyElim y
    · exact isEmptyElim x
    · exact isEmptyElim x

private def emptyJoinIso {V₁ V₂ : Type u} [IsEmpty V₁] (G : SimpleGraph V₁) (H : SimpleGraph V₂) :
    (G.join H) ≃g H where
  toEquiv := Equiv.emptySum V₁ V₂
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · exact isEmptyElim x
    · exact isEmptyElim x
    · exact isEmptyElim y
    · simp

private def joinEmptyIso {V₁ V₂ : Type u} [IsEmpty V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂) :
    (G.join H) ≃g G where
  toEquiv := Equiv.sumEmpty V₁ V₂
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · simp
    · exact isEmptyElim y
    · exact isEmptyElim x
    · exact isEmptyElim x

/-- Every inductively cotree-generated graph `G : SimpleGraph V` (`V : Type u`) admits an explicit
`Cotree V W` with `W : Type u` that explains `G`. -/
theorem IsCotree.exists_cotree {V : Type u} {G : SimpleGraph V} (hG : G.IsCotree) :
    ∃ (W : Type u) (c : Cotree V W), c.Explains G := by
  induction hG with
  | @of_subsingleton V' _ G' =>
    exact ⟨ULift.{u} Unit, Cotree.ofSubsingleton.{u, u} V', Cotree.ofSubsingleton_explains G'⟩
  | @sum V₁ V₂ G₁ G₂ _ _ ih₁ ih₂ =>
    obtain ⟨W₁, c₁, hc₁⟩ := ih₁
    obtain ⟨W₂, c₂, hc₂⟩ := ih₂
    by_cases h₁ : Nonempty V₁
    · by_cases h₂ : Nonempty V₂
      · exact ⟨Option (W₁ ⊕ W₂), c₁.sum c₂, c₁.sum_explains c₂ hc₁ hc₂⟩
      · have : IsEmpty V₂ := not_nonempty_iff.mp h₂
        exact ⟨W₁, c₁.relabel (sumEmptyIso G₁ G₂).symm,
          (c₁.relabel_explains_iff (sumEmptyIso G₁ G₂).symm).mpr hc₁⟩
    · have : IsEmpty V₁ := not_nonempty_iff.mp h₁
      exact ⟨W₂, c₂.relabel (emptySumIso G₁ G₂).symm,
        (c₂.relabel_explains_iff (emptySumIso G₁ G₂).symm).mpr hc₂⟩
  | @join V₁ V₂ G₁ G₂ _ _ ih₁ ih₂ =>
    obtain ⟨W₁, c₁, hc₁⟩ := ih₁
    obtain ⟨W₂, c₂, hc₂⟩ := ih₂
    by_cases h₁ : Nonempty V₁
    · by_cases h₂ : Nonempty V₂
      · exact ⟨Option (W₁ ⊕ W₂), c₁.join c₂, c₁.join_explains c₂ hc₁ hc₂⟩
      · have : IsEmpty V₂ := not_nonempty_iff.mp h₂
        exact ⟨W₁, c₁.relabel (joinEmptyIso G₁ G₂).symm,
          (c₁.relabel_explains_iff (joinEmptyIso G₁ G₂).symm).mpr hc₁⟩
    · have : IsEmpty V₁ := not_nonempty_iff.mp h₁
      exact ⟨W₂, c₂.relabel (emptyJoinIso G₁ G₂).symm,
        (c₂.relabel_explains_iff (emptyJoinIso G₁ G₂).symm).mpr hc₂⟩
  | @of_iso V₁ V₂ G₁ G₂ e _ ih =>
    obtain ⟨W, c, hc⟩ := ih
    exact ⟨W, c.relabel e, (c.relabel_explains_iff e).mpr hc⟩

/-- On a finite vertex type `V : Type u`, a simple graph is inductively cotree-generated if and only
if it is explained by an explicit `Cotree V W` (`W : Type u`). -/
theorem isCotree_iff_exists_cotree {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.IsCotree ↔ ∃ (W : Type u) (c : Cotree V W), c.Explains G :=
  ⟨IsCotree.exists_cotree, fun ⟨_, _, hc⟩ ↦ hc.isCograph.isCotree⟩

/-- On a finite vertex type `V : Type u`, `G` is a cograph if and only if it is explained by an
explicit `Cotree V W`. -/
theorem isCograph_iff_exists_cotree {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.IsCograph ↔ ∃ (W : Type u) (c : Cotree V W), c.Explains G :=
  isCograph_iff_isCotree.trans isCotree_iff_exists_cotree

/-- On a finite vertex type `V : Type u`, `G` is a cograph if and only if it is explained by a
rooted phylogenetic tree `T` equipped with an internal-vertex labeling
`t : {w : W // w ∉ Set.range T.leaf} → Bool`. -/
theorem isCograph_iff_exists_ofInnerLabel {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.IsCograph ↔
      ∃ (W : Type u) (T : PhylogeneticTree.PhylogeneticTreeGraph V W)
        (t : {w : W // w ∉ Set.range T.leaf} → Bool),
        (Cotree.ofInnerLabel T t).Explains G := by
  refine ⟨fun hG ↦ ?_, fun ⟨_, _, _, hc⟩ ↦ hc.isCograph⟩
  obtain ⟨W, c, hc⟩ := isCograph_iff_exists_cotree.mp hG
  refine ⟨W, c.tree, fun w ↦ c.label w.1, ?_⟩
  rw [Cotree.ofInnerLabel_explains_iff]
  intro x y hxy
  exact hc hxy

private def cotreeInduceUnivIso {V : Type*} (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := Iff.rfl

/-- Hereditary characterization of cographs: a simple graph `G` is a cograph if and only if every
induced subgraph `G.induce S` (`S : Set V`) is a cograph. -/
theorem isCograph_iff_forall_induce_isCograph {V : Type*} (G : SimpleGraph V) :
    G.IsCograph ↔ ∀ S : Set V, (G.induce S).IsCograph :=
  ⟨fun h S ↦ h.induce S, fun h ↦ (cotreeInduceUnivIso G).isCograph_iff.mp (h Set.univ)⟩

/-- Comprehensive `List.TFAE` equivalence characterizing cographs on any finite vertex type
`V : Type u` via inductive cotree generation, explicit `Cotree` explanation, internal-vertex
labeling `V⁰(T) → Bool`, graph complementation, `P₄`-freeness (`IsCograph`), and hereditary
induced subgraphs. -/
theorem tfae_isCograph_cotree {V : Type u} [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsCotree,
      ∃ (W : Type u) (c : Cotree V W), c.Explains G,
      ∃ (W : Type u) (T : PhylogeneticTree.PhylogeneticTreeGraph V W)
        (t : {w : W // w ∉ Set.range T.leaf} → Bool),
        (Cotree.ofInnerLabel T t).Explains G,
      Gᶜ.IsCotree,
      G.IsCograph,
      Gᶜ.IsCograph,
      ∀ S : Set V, (G.induce S).IsCograph,
      ∀ S : Set V, (G.induce S).IsCotree] := by
  tfae_have 1 ↔ 2 := isCotree_iff_exists_cotree
  tfae_have 1 ↔ 4 := isCotree_compl.symm
  tfae_have 1 ↔ 5 := isCograph_iff_isCotree.symm
  tfae_have 5 ↔ 3 := isCograph_iff_exists_ofInnerLabel
  tfae_have 5 ↔ 6 := isCograph_compl.symm
  tfae_have 5 ↔ 7 := isCograph_iff_forall_induce_isCograph G
  tfae_have 7 ↔ 8 := by
    refine forall_congr' fun S ↦ ?_
    exact isCograph_iff_isCotree
  tfae_finish

end Equivalence

end SimpleGraph
