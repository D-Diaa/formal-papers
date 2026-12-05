module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import PaperLib.Combinatorics.SimpleGraph.ChromaticCut
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Clique-Separator Cleavage Property and Cleavage Trees of Simple Graphs

This module develops graph-theoretic $t$-cleavage decompositions ($t \ge 1$) of simple graphs
across arbitrary universes under standard Lean axioms:

1. **The $t$-cleavage property (`SimpleGraph.HasCleavageProperty`)**: `1 ≤ t`,
   `G.IsVertexConnected t`, and every `t`-separator of `G` induces a clique.
2. **Cleavage blocks (`SimpleGraph.IsCleavageBlock`)**: maximal subsets that are `(t + 1)`-cliques
   or induce `(t + 1)`-vertex-connected subgraphs; no `≤ t`-set separates them.
3. **Cleavage parts and graphs (`SimpleGraph.cleavagePart`, `SimpleGraph.cleavageGraphAt`)**:
   splitting `G` at a `t`-separator `X`. Each cleavage graph inherits `HasCleavageProperty t`, each
   block is a block of a unique part, and each other `t`-separator separates a unique part.
4. **The $t$-cleavage tree (`SimpleGraph.CleavageTreeVertex`, `SimpleGraph.cleavageTree`)**: the
   bipartite incidence graph between blocks and `t`-separators (`X ⊆ D`). For finite `t`-cleavage
   graphs, `G.cleavageTree t` is a tree, and gluing along `≥ t` shared vertices (a clique if size
   `t`) preserves `HasCleavageProperty` (`SimpleGraph.HasCleavageProperty.sup`).
5. **Finite witnesses (`Fin 4`, `Fin 6`)**: `K₄` (`3`-cleavage tree on `1` vertex), `cycleGraph 4`
   (counterexample for `t = 2`), and two `K₄`s glued along `K₂` on `Fin 6` (`3`-vertex tree).
-/

public section

namespace SimpleGraph

private lemma subtype_val_image_preimage {V : Type*} {S T : Set V} (h : S ⊆ T) :
    (Subtype.val '' (Subtype.val ⁻¹' S : Set T)) = S :=
  Set.image_preimage_eq_iff.mpr (Subtype.range_coe.symm ▸ h)

private lemma enat_le_of_lt_add_one {x : ℕ∞} {t : ℕ} (h : x < (t : ℕ∞) + 1) : x ≤ t := by
  cases x with
  | top => exact False.elim (not_top_lt h)
  | coe m => exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h : m < t + 1)

private def isoInduceSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : G.induce S ≃g H.induce (e '' S) where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

private def isoInduceSdiff {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    (G.induce A).induce (Subtype.val ⁻¹' B)ᶜ ≃g G.induce (A \ B) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩; invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

section HasCleavageProperty
variable {V W : Type*} {G H : SimpleGraph V} {H' : SimpleGraph W} {t : ℕ}

/-- A simple graph `G` satisfies the `t`-cleavage property if `1 ≤ t`, `G` is `t`-vertex-connected,
and every `t`-separator of `G` induces a clique. -/
def HasCleavageProperty (G : SimpleGraph V) (t : ℕ) : Prop :=
  1 ≤ t ∧ G.IsVertexConnected t ∧ ∀ X : Set V, G.IsSeparator X → X.encard = t → G.IsClique X

/-- Definitional expansion of `SimpleGraph.HasCleavageProperty`. -/
theorem hasCleavageProperty_def (G : SimpleGraph V) (t : ℕ) :
    G.HasCleavageProperty t = (1 ≤ t ∧ G.IsVertexConnected t ∧
      ∀ X : Set V, G.IsSeparator X → X.encard = t → G.IsClique X) := by rfl

/-- Characterization of `SimpleGraph.HasCleavageProperty`. -/
theorem hasCleavageProperty_iff (G : SimpleGraph V) (t : ℕ) :
    G.HasCleavageProperty t ↔ 1 ≤ t ∧ G.IsVertexConnected t ∧
      ∀ X : Set V, G.IsSeparator X → X.encard = t → G.IsClique X := by rfl

theorem HasCleavageProperty.one_le (h : G.HasCleavageProperty t) : 1 ≤ t := h.1

theorem HasCleavageProperty.isVertexConnected (h : G.HasCleavageProperty t) :
    G.IsVertexConnected t := h.2.1

theorem HasCleavageProperty.isClique_of_isSeparator (h : G.HasCleavageProperty t)
    {X : Set V} (hX : G.IsSeparator X) (hcard : X.encard = t) : G.IsClique X := h.2.2 X hX hcard

theorem HasCleavageProperty.connected (h : G.HasCleavageProperty t) : G.Connected :=
  h.isVertexConnected.connected (Nat.cast_ne_zero.mpr (by have := h.one_le; omega))

theorem HasCleavageProperty.not_isSeparator_of_encard_lt (h : G.HasCleavageProperty t)
    {X : Set V} (hcard : X.encard < t) : ¬ G.IsSeparator X := by
  rw [isSeparator_iff, not_not]; exact (isVertexConnected_iff.mp h.isVertexConnected).2 hcard

theorem HasCleavageProperty.isClique_of_isSeparator_of_encard_le (h : G.HasCleavageProperty t)
    {X : Set V} (hX : G.IsSeparator X) (hcard : X.encard ≤ t) : G.IsClique X :=
  hcard.lt_or_eq.elim (fun hlt ↦ False.elim (h.not_isSeparator_of_encard_lt hlt hX))
    (h.isClique_of_isSeparator hX)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasCleavageProperty`. -/
theorem Iso.hasCleavageProperty_iff (e : G ≃g H') :
    H'.HasCleavageProperty t ↔ G.HasCleavageProperty t := by
  rw [SimpleGraph.hasCleavageProperty_iff, SimpleGraph.hasCleavageProperty_iff,
    e.isVertexConnected_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h X hX hc a ha b hb hab ↦ e.map_adj_iff.mp (h (e '' X) (e.isSeparator_iff.mpr hX)
        (by rwa [e.injective.encard_image]) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne hab)),
      fun h Y hY hc a ha b hb hab ↦ ?_⟩
  have himg : e '' (e.symm '' Y) = Y := by ext y; simp [e.apply_symm_apply]
  have hcl := h (e.symm '' Y) (by rw [← e.isSeparator_iff, himg]; exact hY)
    (by rwa [e.symm.injective.encard_image])
  simpa [e.apply_symm_apply] using
    e.map_adj_iff.mpr (hcl ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.symm.injective.ne hab))

/-- Adding edges preserves `SimpleGraph.HasCleavageProperty`. -/
theorem HasCleavageProperty.mono (hle : G ≤ H) (h : G.HasCleavageProperty t) :
    H.HasCleavageProperty t :=
  ⟨h.one_le, h.isVertexConnected.mono hle, fun _ hX hc ↦
    (h.isClique_of_isSeparator (isSeparator_mono_graph hle hX) hc).mono hle⟩

/-- The complete graph has the `t`-cleavage property iff `1 ≤ t` and it has at least `t + 1`
vertices. -/
theorem hasCleavageProperty_top_iff :
    (⊤ : SimpleGraph V).HasCleavageProperty t ↔ 1 ≤ t ∧ (t : ℕ∞) + 1 ≤ ENat.card V := by
  rw [hasCleavageProperty_iff, isVertexConnected_top_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun _ _ _ _ _ _ _ hab ↦ hab⟩⟩

end HasCleavageProperty

section IsCleavageBlock
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ} {S : Set V}

/-- A subset `S ⊆ V` is a `t`-cleavage block of `G` if it is inclusion-maximal among subsets that
either are `(t + 1)`-cliques or induce `(t + 1)`-vertex-connected subgraphs. -/
def IsCleavageBlock (G : SimpleGraph V) (t : ℕ) (S : Set V) : Prop :=
  Maximal (fun T : Set V ↦
    (T.encard = (t : ℕ∞) + 1 ∧ G.IsClique T) ∨ (G.induce T).IsVertexConnected ((t : ℕ∞) + 1)) S

/-- Definitional expansion of `SimpleGraph.IsCleavageBlock`. -/
theorem isCleavageBlock_def (G : SimpleGraph V) (t : ℕ) (S : Set V) :
    G.IsCleavageBlock t S = Maximal (fun T : Set V ↦
      (T.encard = (t : ℕ∞) + 1 ∧ G.IsClique T) ∨
        (G.induce T).IsVertexConnected ((t : ℕ∞) + 1)) S := by rfl

/-- Characterization of `SimpleGraph.IsCleavageBlock`. -/
theorem isCleavageBlock_iff (G : SimpleGraph V) (t : ℕ) (S : Set V) :
    G.IsCleavageBlock t S ↔ Maximal (fun T : Set V ↦
      (T.encard = (t : ℕ∞) + 1 ∧ G.IsClique T) ∨
        (G.induce T).IsVertexConnected ((t : ℕ∞) + 1)) S := by rfl

theorem IsCleavageBlock.clique_or_isVertexConnected (h : G.IsCleavageBlock t S) :
    (S.encard = (t : ℕ∞) + 1 ∧ G.IsClique S) ∨
      (G.induce S).IsVertexConnected ((t : ℕ∞) + 1) := h.prop

theorem IsCleavageBlock.add_one_le_encard (h : G.IsCleavageBlock t S) :
    (t : ℕ∞) + 1 ≤ S.encard := by
  rcases h.clique_or_isVertexConnected with ⟨heq, _⟩ | hconn
  · exact heq.ge
  · have hcard := hconn.add_one_le_card; rw [ENat.card_coe_set_eq] at hcard
    exact le_trans le_self_add hcard

theorem IsCleavageBlock.isVertexConnected (h : G.IsCleavageBlock t S) :
    (G.induce S).IsVertexConnected t := by
  rcases h.clique_or_isVertexConnected with ⟨heq, hcl⟩ | hconn
  · rw [induce_eq_top.mpr hcl, isVertexConnected_top_iff, ENat.card_coe_set_eq, heq]
  · exact hconn.anti le_self_add

/-- On finite vertex sets, every `t`-cleavage block induces either a `(t + 1)`-clique or a
`(t + 1)`-vertex-connected subgraph. -/
theorem IsCleavageBlock.finite_induce_clique_or_connected [Finite V] (h : G.IsCleavageBlock t S) :
    (S.ncard = t + 1 ∧ G.IsClique S) ∨ (G.induce S).IsVertexConnected ((t : ℕ∞) + 1) := by
  rcases h.clique_or_isVertexConnected with ⟨heq, hcl⟩ | hconn
  · refine Or.inl ⟨?_, hcl⟩; rw [← (Set.toFinite S).cast_ncard_eq] at heq; exact_mod_cast heq
  · exact Or.inr hconn

private lemma preconnected_sdiff_of_clique_or_isVertexConnected {T X : Set V}
    (hT : (T.encard = (t : ℕ∞) + 1 ∧ G.IsClique T) ∨
      (G.induce T).IsVertexConnected ((t : ℕ∞) + 1))
    (hX : X.encard ≤ t) : (G.induce (T \ X)).Preconnected := by
  rcases hT with ⟨_, hcl⟩ | hconn
  · intro u v; by_cases huv : u = v
    · exact huv ▸ .refl _
    · exact Adj.reachable (hcl u.2.1 v.2.1 (fun h ↦ huv (Subtype.ext h)))
  · have hle : (Subtype.val ⁻¹' X : Set T).encard ≤ X.encard :=
      Set.encard_le_encard_of_injOn (Set.mapsTo_preimage (Subtype.val : T → V) X)
        Subtype.val_injective.injOn
    exact (isoInduceSdiff G T X).preconnected_iff.mp ((isVertexConnected_iff.mp hconn).2
      ((hle.trans hX).trans_lt (by exact_mod_cast Nat.lt_succ_self t)))

/-- Deleting at most `t` vertices never disconnects a `t`-cleavage block. -/
theorem IsCleavageBlock.preconnected_sdiff_of_encard_le (h : G.IsCleavageBlock t S)
    {X : Set V} (hX : X.encard ≤ t) : (G.induce (S \ X)).Preconnected :=
  preconnected_sdiff_of_clique_or_isVertexConnected h.clique_or_isVertexConnected hX

/-- No vertex subset of size at most `t` separates a `t`-cleavage block. -/
theorem IsCleavageBlock.not_isSeparator_of_encard_le (h : G.IsCleavageBlock t S)
    {X : Set V} (hX : X.encard ≤ t) : ¬ (G.induce S).IsSeparator (Subtype.val ⁻¹' X) := by
  rw [isSeparator_iff, not_not]
  exact (isoInduceSdiff G S X).preconnected_iff.mpr (h.preconnected_sdiff_of_encard_le hX)

/-- Graph isomorphisms preserve and reflect `t`-cleavage blocks via image. -/
theorem Iso.isCleavageBlock_image_iff (e : G ≃g H) :
    H.IsCleavageBlock t (e '' S) ↔ G.IsCleavageBlock t S := by
  have hP : ∀ T : Set V,
      ((e '' T).encard = (t : ℕ∞) + 1 ∧ H.IsClique (e '' T)) ∨
        (H.induce (e '' T)).IsVertexConnected ((t : ℕ∞) + 1) ↔
      (T.encard = (t : ℕ∞) + 1 ∧ G.IsClique T) ∨
        (G.induce T).IsVertexConnected ((t : ℕ∞) + 1) := fun T ↦
    or_congr (and_congr (by rw [e.injective.encard_image])
      ⟨fun hcl a ha b hb hab ↦
          e.map_adj_iff.mp (hcl ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne hab)),
        fun hcl a ha b hb hab ↦ by
          obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
          exact e.map_adj_iff.mpr (hcl ha' hb' fun h ↦ hab (congrArg e h))⟩)
      (isoInduceSet e T).isVertexConnected_iff
  refine ⟨fun ⟨hp, hm⟩ ↦ ⟨(hP S).mp hp, fun T hTP hST ↦ ?_⟩,
    fun ⟨hp, hm⟩ ↦ ⟨(hP S).mpr hp, fun T hTP hST ↦ ?_⟩⟩
  · exact (Set.image_subset_image_iff e.injective).mp (hm ((hP T).mpr hTP) (Set.image_mono hST))
  · have himg : e '' (e.symm '' T) = T := by ext y; simp [e.apply_symm_apply]
    have hpre : e.symm '' T ⊆ S := hm ((hP (e.symm '' T)).mp (himg.symm ▸ hTP))
      fun x hx ↦ ⟨e x, hST ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    intro y hy; simpa [e.apply_symm_apply] using Set.mem_image_of_mem e (hpre ⟨y, hy, rfl⟩)

end IsCleavageBlock

section CleavagePart
variable {V : Type*} {G : SimpleGraph V} {X : Set V} {C C₁ C₂ : (G.induce Xᶜ).ConnectedComponent}

/-- The cleavage part of `G` at separator `X` corresponding to connected component `C` of
`G - X`: the union of `X` and the support of `C`. -/
def cleavagePart (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) : Set V :=
  X ∪ Subtype.val '' {v : ↥Xᶜ | (G.induce Xᶜ).connectedComponentMk v = C}

/-- Definitional expansion of `SimpleGraph.cleavagePart`. -/
theorem cleavagePart_def (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) :
    G.cleavagePart X C =
      X ∪ Subtype.val '' {v : ↥Xᶜ | (G.induce Xᶜ).connectedComponentMk v = C} := by rfl

/-- Membership characterization for `SimpleGraph.cleavagePart`. -/
@[simp, grind =]
theorem mem_cleavagePart_iff {v : V} :
    v ∈ G.cleavagePart X C ↔
      v ∈ X ∨ ∃ hv : v ∉ X, (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = C := by
  simp only [cleavagePart_def, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  exact or_congr_right
    ⟨fun ⟨⟨_, hv'⟩, hmk, h⟩ ↦ h ▸ ⟨hv', hmk⟩, fun ⟨hv, hmk⟩ ↦ ⟨⟨v, hv⟩, hmk, rfl⟩⟩

theorem subset_cleavagePart (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) : X ⊆ G.cleavagePart X C :=
  fun _ hx ↦ mem_cleavagePart_iff.mpr (Or.inl hx)

theorem inter_cleavagePart_eq_of_ne (hne : C₁ ≠ C₂) :
    G.cleavagePart X C₁ ∩ G.cleavagePart X C₂ = X := by
  ext v; simp only [Set.mem_inter_iff, mem_cleavagePart_iff]
  refine ⟨?_, fun hv ↦ ⟨Or.inl hv, Or.inl hv⟩⟩
  rintro ⟨hv | ⟨_, h1⟩, hv | ⟨_, h2⟩⟩
  · exact hv
  · exact hv
  · exact hv
  · exact False.elim (hne (h1.symm.trans h2))

private lemma exists_mem_cleavagePart_sdiff (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) : (G.cleavagePart X C \ X).Nonempty := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  exact ⟨v.1, mem_cleavagePart_iff.mpr (Or.inr ⟨v.2, hv⟩), v.2⟩

/-- Every cleavage part at a separator of a finite graph has strictly fewer vertices than `G`. -/
theorem natCard_cleavagePart_lt [Finite V] (hX : G.IsSeparator X)
    (C : (G.induce Xᶜ).ConnectedComponent) : Nat.card (G.cleavagePart X C) < Nat.card V := by
  obtain ⟨u, v, huv⟩ := isSeparator_iff_exists_not_reachable.mp hX
  have hne : (G.induce Xᶜ).connectedComponentMk u ≠ C ∨
      (G.induce Xᶜ).connectedComponentMk v ≠ C := by
    by_contra! h; exact huv (ConnectedComponent.exact (h.1.trans h.2.symm))
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ G.cleavagePart X C := hne.elim
    (fun h ↦ ⟨u.1, fun hm ↦ (mem_cleavagePart_iff.mp hm).elim u.2 fun ⟨_, hk⟩ ↦
      h (by simpa using hk)⟩)
    (fun h ↦ ⟨v.1, fun hm ↦ (mem_cleavagePart_iff.mp hm).elim v.2 fun ⟨_, hk⟩ ↦
      h (by simpa using hk)⟩)
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ (α := V)]
  exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun heq ↦ hw (heq ▸ trivial))
    (Set.toFinite (Set.univ : Set V))

/-- The cleavage graph of `G` at separator `X` on component `C`, i.e., the subgraph induced on
`G.cleavagePart X C`. -/
def cleavageGraphAt (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) : SimpleGraph (G.cleavagePart X C) :=
  G.induce (G.cleavagePart X C)

/-- Definitional expansion of `SimpleGraph.cleavageGraphAt`. -/
theorem cleavageGraphAt_def (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) :
    G.cleavageGraphAt X C = G.induce (G.cleavagePart X C) := by rfl

/-- Adjacency characterization for `SimpleGraph.cleavageGraphAt`. -/
@[simp, grind =]
theorem cleavageGraphAt_adj {u v : G.cleavagePart X C} :
    (G.cleavageGraphAt X C).Adj u v ↔ G.Adj u.1 v.1 := by rfl

private def isoCleavageGraphAtSdiff (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) (S : Set (G.cleavagePart X C)) :
    (G.cleavageGraphAt X C).induce Sᶜ ≃g G.induce (G.cleavagePart X C \ Subtype.val '' S) where
  toFun x := ⟨x.1.1, x.1.2, fun ⟨y, hy, hyx⟩ ↦ x.2 (Subtype.ext hyx ▸ hy)⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 ⟨⟨y.1, y.2.1⟩, h, rfl⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := by simp

private def isoCleavageGraphAtInduce (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) (T : Set (G.cleavagePart X C)) :
    (G.cleavageGraphAt X C).induce T ≃g G.induce (Subtype.val '' T) where
  toFun x := ⟨x.1.1, x.1, x.2, rfl⟩
  invFun y := ⟨⟨y.1, Exists.elim y.2 fun x hx ↦ hx.2 ▸ x.2⟩,
    by obtain ⟨x, hx, hxy⟩ := y.2; exact (Subtype.ext hxy : x = ⟨y.1, _⟩) ▸ hx⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := by simp

end CleavagePart

section CleavageTreeDef
variable {V : Type*}

/-- Vertex type of the `t`-cleavage tree of `G`: the disjoint union of `t`-cleavage blocks and
`t`-separators of `G`. -/
abbrev CleavageTreeVertex (G : SimpleGraph V) (t : ℕ) : Type _ :=
  {D : Set V // G.IsCleavageBlock t D} ⊕ {X : Set V // G.IsSeparator X ∧ X.encard = t}

/-- The `t`-cleavage tree of `G`: the bipartite graph between `t`-cleavage blocks `D` and
`t`-separators `X` with `D` adjacent to `X` iff `X ⊆ D`. -/
def cleavageTree (G : SimpleGraph V) (t : ℕ) : SimpleGraph (G.CleavageTreeVertex t) where
  Adj u v := match u, v with
    | Sum.inl D, Sum.inr X => X.1 ⊆ D.1
    | Sum.inr X, Sum.inl D => X.1 ⊆ D.1
    | _, _ => False
  symm := ⟨by rintro (D | X) (D' | X') h <;> exact h⟩
  loopless := ⟨by rintro (D | X) h <;> exact h⟩

/-- Definitional expansion of adjacency for `SimpleGraph.cleavageTree`. -/
theorem cleavageTree_def (G : SimpleGraph V) (t : ℕ) :
    (G.cleavageTree t).Adj = fun u v ↦ match u, v with
      | Sum.inl D, Sum.inr X => X.1 ⊆ D.1
      | Sum.inr X, Sum.inl D => X.1 ⊆ D.1
      | _, _ => False := by rfl

@[simp, grind =]
theorem cleavageTree_adj_inl_inr {G : SimpleGraph V} {t : ℕ}
    {D : {D : Set V // G.IsCleavageBlock t D}} {X : {X : Set V // G.IsSeparator X ∧ X.encard = t}} :
    (G.cleavageTree t).Adj (Sum.inl D) (Sum.inr X) ↔ X.1 ⊆ D.1 := by rfl

@[simp, grind =]
theorem cleavageTree_adj_inr_inl {G : SimpleGraph V} {t : ℕ}
    {X : {X : Set V // G.IsSeparator X ∧ X.encard = t}} {D : {D : Set V // G.IsCleavageBlock t D}} :
    (G.cleavageTree t).Adj (Sum.inr X) (Sum.inl D) ↔ X.1 ⊆ D.1 := by rfl

@[simp]
theorem cleavageTree_adj_inl_inl {G : SimpleGraph V} {t : ℕ}
    {D₁ D₂ : {D : Set V // G.IsCleavageBlock t D}} :
    ¬ (G.cleavageTree t).Adj (Sum.inl D₁) (Sum.inl D₂) := by exact id

@[simp]
theorem cleavageTree_adj_inr_inr {G : SimpleGraph V} {t : ℕ}
    {X₁ X₂ : {X : Set V // G.IsSeparator X ∧ X.encard = t}} :
    ¬ (G.cleavageTree t).Adj (Sum.inr X₁) (Sum.inr X₂) := by exact id

end CleavageTreeDef

section CleavageDecomposition
variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

private lemma sdiff_nonempty_of_lt_encard {A B : Set V} {t : ℕ}
    (hA : (t : ℕ∞) + 1 ≤ A.encard) (hB : B.encard = t) : (A \ B).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  exact absurd ((hA.trans (Set.encard_le_encard h)).trans hB.le)
    (by exact_mod_cast Nat.not_succ_le_self t)

private lemma sdiff_nonempty_of_ne_same_encard {A B : Set V} {t : ℕ}
    (hA : A.encard = t) (hB : B.encard = t) (hne : A ≠ B) : (A \ B).Nonempty := by
  have hAfin : A.Finite := Set.encard_lt_top_iff.mp (by rw [hA]; exact ENat.natCast_lt_top t)
  by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  exact hne (hAfin.eq_of_subset_of_encard_le h (by rw [hA, hB]))

private lemma subset_cleavagePart_of_isClique {Y S : Set V} (hS : G.IsClique S)
    {x : V} (hxS : x ∈ S) (hxY : x ∉ Y) :
    S ⊆ G.cleavagePart Y ((G.induce Yᶜ).connectedComponentMk ⟨x, hxY⟩) := fun z hzS ↦ by
  by_cases hzY : z ∈ Y
  · exact subset_cleavagePart G Y _ hzY
  · by_cases heq : x = z
    · obtain rfl := heq; exact mem_cleavagePart_iff.mpr (Or.inr ⟨hzY, rfl⟩)
    · have hadj : (G.induce Yᶜ).Adj ⟨x, hxY⟩ ⟨z, hzY⟩ := hS hxS hzS heq
      exact mem_cleavagePart_iff.mpr (Or.inr ⟨hzY, ConnectedComponent.sound hadj.symm.reachable⟩)

private lemma mem_of_adj_not_mem_cleavagePart {Y : Set V}
    (C : (G.induce Yᶜ).ConnectedComponent) {a x : V} (hadj : G.Adj a x)
    (hx : x ∈ G.cleavagePart Y C) (ha : a ∉ G.cleavagePart Y C) : x ∈ Y := by
  by_contra hxnY
  have hanY : a ∉ Y := fun haY ↦ ha (subset_cleavagePart G Y C haY)
  have hadjY : (G.induce Yᶜ).Adj ⟨a, hanY⟩ ⟨x, hxnY⟩ := hadj
  rcases mem_cleavagePart_iff.mp hx with hxY' | ⟨_, hmk⟩
  · exact hxnY hxY'
  · exact ha (mem_cleavagePart_iff.mpr
      (Or.inr ⟨hanY, (ConnectedComponent.sound hadjY.reachable).trans hmk⟩))

private lemma exists_hit_cleavagePart_walk {Y Z : Set V}
    (C : (G.induce Yᶜ).ConnectedComponent) {w b : ↥Zᶜ} (p : (G.induce Zᶜ).Walk w b)
    (hw : w.1 ∉ G.cleavagePart Y C) (hb : b.1 ∈ G.cleavagePart Y C) :
    ∃ (y : ↥Zᶜ) (q : (G.induce Zᶜ).Walk y b),
      y.1 ∈ G.cleavagePart Y C ∧ y.1 ∈ Y ∧ q.length < p.length := by
  induction p with
  | nil => exact False.elim (hw hb)
  | @cons a x b hax r ih =>
    by_cases hx : x.1 ∈ G.cleavagePart Y C
    · exact ⟨x, r, hx, mem_of_adj_not_mem_cleavagePart C hax hx hw, Nat.lt_succ_self _⟩
    · obtain ⟨y, q, hyP, hyY, hlen⟩ := ih hx hb; exact ⟨y, q, hyP, hyY, Nat.lt_succ_of_lt hlen⟩

private lemma preconnected_sdiff_cleavagePart_of_preconnected {Y Z : Set V}
    (hY : G.IsClique Y) (C : (G.induce Yᶜ).ConnectedComponent)
    (hZ : (G.induce Zᶜ).Preconnected) :
    (G.induce (G.cleavagePart Y C \ Z)).Preconnected := by
  let P := G.cleavagePart Y C
  have main : ∀ (n : ℕ) (a b : ↥Zᶜ) (p : (G.induce Zᶜ).Walk a b), p.length ≤ n →
      (ha : a.1 ∈ P) → (hb : b.1 ∈ P) →
      (G.induce (P \ Z)).Reachable ⟨a.1, ha, a.2⟩ ⟨b.1, hb, b.2⟩ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b p hlen ha hb; cases p with
      | nil => exact .refl _
      | @cons a x b hax r =>
        by_cases hx : x.1 ∈ P
        · exact (show (G.induce (P \ Z)).Adj ⟨a.1, ha, a.2⟩ ⟨x.1, hx, x.2⟩ from
            hax).reachable.trans (ih r.length (by simp at hlen; omega) x b r le_rfl hx hb)
        · have haY := mem_of_adj_not_mem_cleavagePart C hax.symm ha hx
          obtain ⟨y, q, hyP, hyY, hqlen⟩ := exists_hit_cleavagePart_walk C r hx hb
          have hay : (G.induce (P \ Z)).Reachable ⟨a.1, ha, a.2⟩ ⟨y.1, hyP, y.2⟩ := by
            by_cases heq : a.1 = y.1
            · rw [show (⟨a.1, ha, a.2⟩ : ↥(P \ Z)) = ⟨y.1, hyP, y.2⟩ from Subtype.ext heq]
            · exact Adj.reachable (hY haY hyY heq)
          exact hay.trans (ih q.length (by simp at hlen; omega) y b q le_rfl hyP hb)
  intro u v; obtain ⟨p⟩ := hZ ⟨u.1, u.2.2⟩ ⟨v.1, v.2.2⟩
  exact main p.length ⟨u.1, u.2.2⟩ ⟨v.1, v.2.2⟩ p le_rfl u.2.1 v.2.1

private lemma isSeparator_image_of_cleavageGraphAt {X : Set V}
    (hXcl : G.IsClique X) (C : (G.induce Xᶜ).ConnectedComponent)
    {Y' : Set (G.cleavagePart X C)} (hY' : (G.cleavageGraphAt X C).IsSeparator Y') :
    G.IsSeparator (Subtype.val '' Y') := by
  rw [isSeparator_iff] at hY' ⊢
  exact fun hpre ↦ hY' ((isoCleavageGraphAtSdiff G X C Y').preconnected_iff.mpr
    (preconnected_sdiff_cleavagePart_of_preconnected hXcl C hpre))

/-- Every cleavage graph at a `t`-separator inherits the `t`-cleavage property. -/
theorem HasCleavageProperty.cleavageGraphAt_hasCleavageProperty
    (hG : G.HasCleavageProperty t) {X : Set V} (hX : G.IsSeparator X) (hcard : X.encard = t)
    (C : (G.induce Xᶜ).ConnectedComponent) : (G.cleavageGraphAt X C).HasCleavageProperty t := by
  have hXcl : G.IsClique X := hG.isClique_of_isSeparator hX hcard
  refine ⟨hG.one_le, isVertexConnected_iff.mpr ⟨?_, fun S hS ↦ ?_⟩, fun Y hY hYcard ↦ ?_⟩
  · obtain ⟨w, hwP, hwX⟩ := exists_mem_cleavagePart_sdiff G X C; rw [ENat.card_coe_set_eq]
    calc (t : ℕ∞) + 1 = X.encard + 1 := by rw [hcard]
      _ = (insert w X).encard := (Set.encard_insert_of_notMem hwX).symm
      _ ≤ (G.cleavagePart X C).encard :=
        Set.encard_le_encard (Set.insert_subset hwP (subset_cleavagePart G X C))
  · have hS' : (Subtype.val '' S).encard < t := by rwa [Subtype.val_injective.encard_image]
    exact (isoCleavageGraphAtSdiff G X C S).preconnected_iff.mpr
      (preconnected_sdiff_cleavagePart_of_preconnected hXcl C
        ((isVertexConnected_iff.mp hG.isVertexConnected).2 hS'))
  · have hY'card : (Subtype.val '' Y).encard = t := by rwa [Subtype.val_injective.encard_image]
    exact isClique_induce_iff.mpr
      (hG.isClique_of_isSeparator (isSeparator_image_of_cleavageGraphAt hXcl C hY) hY'card)

private lemma isCleavageBlockProp_image_iff {X : Set V}
    (C : (G.induce Xᶜ).ConnectedComponent) (T' : Set (G.cleavagePart X C)) :
    ((T'.encard = (t : ℕ∞) + 1 ∧ (G.cleavageGraphAt X C).IsClique T') ∨
      ((G.cleavageGraphAt X C).induce T').IsVertexConnected ((t : ℕ∞) + 1)) ↔
    (((Subtype.val '' T').encard = (t : ℕ∞) + 1 ∧ G.IsClique (Subtype.val '' T')) ∨
      (G.induce (Subtype.val '' T')).IsVertexConnected ((t : ℕ∞) + 1)) :=
  or_congr (and_congr (by rw [Subtype.val_injective.encard_image])
    ⟨fun h a ha b hb hab ↦ by
        obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
        exact h ha' hb' (fun h ↦ hab (congrArg Subtype.val h)),
      fun h a ha b hb hab ↦ by
        rw [cleavageGraphAt_adj]; exact h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (fun h ↦ hab (Subtype.ext h))⟩)
    (isoCleavageGraphAtInduce G X C T').isVertexConnected_iff.symm

private lemma isCleavageBlock_preimage_cleavageGraphAt {X D : Set V}
    (hD : G.IsCleavageBlock t D) (C : (G.induce Xᶜ).ConnectedComponent)
    (hsub : D ⊆ G.cleavagePart X C) :
    (G.cleavageGraphAt X C).IsCleavageBlock t (Subtype.val ⁻¹' D) := by
  have heq := subtype_val_image_preimage hsub
  exact ⟨(isCleavageBlockProp_image_iff C _).mpr (heq.symm ▸ hD.prop), fun T' hT' hDT' _ hx ↦
    hD.2 ((isCleavageBlockProp_image_iff C T').mp hT') (heq ▸ Set.image_mono hDT') ⟨_, hx, rfl⟩⟩

private lemma isCleavageBlock_image_of_cleavageGraphAt {X : Set V} (hcard : X.encard = t)
    (C : (G.induce Xᶜ).ConnectedComponent) {D' : Set (G.cleavagePart X C)}
    (hD' : (G.cleavageGraphAt X C).IsCleavageBlock t D') :
    G.IsCleavageBlock t (Subtype.val '' D') := by
  let P := G.cleavagePart X C; let D : Set V := Subtype.val '' D'
  refine ⟨(isCleavageBlockProp_image_iff C D').mp hD'.prop, fun T hT hDT ↦ ?_⟩
  have hT_sub_P : T ⊆ P := by
    have hle : (t : ℕ∞) + 1 ≤ D.encard := by
      simpa [D, Subtype.val_injective.encard_image] using hD'.add_one_le_encard
    obtain ⟨d, hdD, hdX⟩ := sdiff_nonempty_of_lt_encard hle hcard
    have hmkd : (G.induce Xᶜ).connectedComponentMk ⟨d, hdX⟩ = C :=
      let ⟨d', _, hd'⟩ := hdD; (mem_cleavagePart_iff.mp (hd' ▸ d'.2)).elim (False.elim ∘ hdX) (·.2)
    intro z hzT; by_cases hzX : z ∈ X
    · exact subset_cleavagePart G X C hzX
    · obtain ⟨p⟩ := preconnected_sdiff_of_clique_or_isVertexConnected hT hcard.le
        ⟨d, hDT hdD, hdX⟩ ⟨z, hzT, hzX⟩
      let φ : G.induce (T \ X) →g G.induce Xᶜ := ⟨fun w ↦ ⟨w.1, w.2.2⟩, id⟩
      exact mem_cleavagePart_iff.mpr
        (Or.inr ⟨hzX, (ConnectedComponent.sound ⟨(p.map φ).reverse⟩).trans hmkd⟩)
  have himgT := subtype_val_image_preimage hT_sub_P
  have hT'D' : Subtype.val ⁻¹' T ⊆ D' :=
    hD'.2 ((isCleavageBlockProp_image_iff C _).mpr (himgT.symm ▸ hT)) fun _ hx ↦ hDT ⟨_, hx, rfl⟩
  intro z hzT; obtain ⟨z', hz', rfl⟩ := himgT ▸ hzT; exact ⟨z', hT'D' hz', rfl⟩

/-- Every `t`-cleavage block of `G` belongs to a unique cleavage part at any `t`-separator `X`,
and induces a `t`-cleavage block of that cleavage graph. -/
theorem HasCleavageProperty.existsUnique_cleavagePart_of_isCleavageBlock
    (_hG : G.HasCleavageProperty t) {X D : Set V} (_hX : G.IsSeparator X)
    (hcard : X.encard = t) (hD : G.IsCleavageBlock t D) :
    ∃! C : (G.induce Xᶜ).ConnectedComponent,
      D ⊆ G.cleavagePart X C ∧
        (G.cleavageGraphAt X C).IsCleavageBlock t (Subtype.val ⁻¹' D) := by
  obtain ⟨d, hdD, hdX⟩ := sdiff_nonempty_of_lt_encard hD.add_one_le_encard hcard
  let C := (G.induce Xᶜ).connectedComponentMk ⟨d, hdX⟩
  have hsub : D ⊆ G.cleavagePart X C := fun z hzD ↦ by
    by_cases hzX : z ∈ X
    · exact subset_cleavagePart G X C hzX
    · obtain ⟨p⟩ := hD.preconnected_sdiff_of_encard_le hcard.le ⟨d, hdD, hdX⟩ ⟨z, hzD, hzX⟩
      let φ : G.induce (D \ X) →g G.induce Xᶜ := ⟨fun w ↦ ⟨w.1, w.2.2⟩, id⟩
      exact mem_cleavagePart_iff.mpr (Or.inr ⟨hzX, ConnectedComponent.sound ⟨(p.map φ).reverse⟩⟩)
  refine ⟨C, ⟨hsub, isCleavageBlock_preimage_cleavageGraphAt hD C hsub⟩, fun C' ⟨hC', _⟩ ↦ ?_⟩
  by_contra hne
  have hmem : d ∈ G.cleavagePart X C ∩ G.cleavagePart X C' :=
    ⟨mem_cleavagePart_iff.mpr (Or.inr ⟨hdX, rfl⟩), hC' hdD⟩
  rw [inter_cleavagePart_eq_of_ne (Ne.symm hne)] at hmem; exact hdX hmem

private lemma exists_hit_cleavagePart_sdiff {X X' : Set V}
    (C : (G.induce Xᶜ).ConnectedComponent) (hsub : X' ⊆ G.cleavagePart X C)
    {w b : ↥(X ∩ X')ᶜ} (p : (G.induce (X ∩ X')ᶜ).Walk w b)
    (hw : w.1 ∉ G.cleavagePart X C) (hb : b.1 ∈ G.cleavagePart X C) :
    ∃ y : ↥(G.cleavagePart X C \ X'), (G.induce X'ᶜ).Reachable
      ⟨w.1, fun hwX' ↦ hw (hsub hwX')⟩ ⟨y.1, y.2.2⟩ := by
  induction p with
  | nil => exact False.elim (hw hb)
  | @cons a z b haz r ih =>
    have haX' : a.1 ∉ X' := fun haX' ↦ hw (hsub haX')
    by_cases hzP : z.1 ∈ G.cleavagePart X C
    · have hzX := mem_of_adj_not_mem_cleavagePart C haz hzP hw
      have hzX' : z.1 ∉ X' := fun hzX' ↦ z.2 ⟨hzX, hzX'⟩
      exact ⟨⟨z.1, hzP, hzX'⟩, (show (G.induce X'ᶜ).Adj ⟨a.1, haX'⟩ ⟨z.1, hzX'⟩ from haz).reachable⟩
    · obtain ⟨y, hy⟩ := ih hzP hb
      have hzX' : z.1 ∉ X' := fun hzX' ↦ hzP (hsub hzX')
      exact ⟨y, (show (G.induce X'ᶜ).Adj ⟨a.1, haX'⟩ ⟨z.1, hzX'⟩ from haz).reachable.trans hy⟩

/-- Every `t`-separator `X' ≠ X` lies in a unique cleavage part at `X` and separates its cleavage
graph. -/
theorem HasCleavageProperty.existsUnique_cleavagePart_of_isSeparator
    (hG : G.HasCleavageProperty t) {X X' : Set V} (_hX : G.IsSeparator X)
    (hXcard : X.encard = t) (hX' : G.IsSeparator X') (hX'card : X'.encard = t) (hne : X' ≠ X) :
    ∃! C : (G.induce Xᶜ).ConnectedComponent,
      X' ⊆ G.cleavagePart X C ∧ (G.cleavageGraphAt X C).IsSeparator (Subtype.val ⁻¹' X') := by
  obtain ⟨x', hx'X', hx'X⟩ := sdiff_nonempty_of_ne_same_encard hX'card hXcard hne
  let C := (G.induce Xᶜ).connectedComponentMk ⟨x', hx'X⟩
  have hsub := subset_cleavagePart_of_isClique (hG.isClique_of_isSeparator hX' hX'card) hx'X' hx'X
  refine ⟨C, ⟨hsub, ?_⟩, fun C' ⟨hsub', _⟩ ↦ ?_⟩
  · rw [isSeparator_iff, (isoCleavageGraphAtSdiff G X C (Subtype.val ⁻¹' X')).preconnected_iff,
      subtype_val_image_preimage hsub]
    intro hpreP
    obtain ⟨x₀, hx₀X, hx₀X'⟩ := sdiff_nonempty_of_ne_same_encard hXcard hX'card hne.symm
    have hx₀P : x₀ ∈ G.cleavagePart X C \ X' := ⟨subset_cleavagePart G X C hx₀X, hx₀X'⟩
    have hXfin : X.Finite := Set.encard_lt_top_iff.mp (hXcard ▸ ENat.natCast_lt_top t)
    have hI_lt : (X ∩ X').encard < t := by
      rw [← hXcard]; exact (hXfin.subset Set.inter_subset_left).encard_lt_encard
        ⟨Set.inter_subset_left, fun (h : X ⊆ X ∩ X') ↦ hx₀X' (h hx₀X).2⟩
    have hpreS := (isVertexConnected_iff.mp hG.isVertexConnected).2 hI_lt
    let φ₁ : G.induce (G.cleavagePart X C \ X') →g G.induce X'ᶜ := ⟨fun u ↦ ⟨u.1, u.2.2⟩, id⟩
    have hreach0 : ∀ w : ↥X'ᶜ, (G.induce X'ᶜ).Reachable w ⟨x₀, hx₀X'⟩ := fun w ↦ by
      by_cases hwP : w.1 ∈ G.cleavagePart X C
      · obtain ⟨p⟩ := hpreP ⟨w.1, hwP, w.2⟩ ⟨x₀, hx₀P⟩; exact ⟨p.map φ₁⟩
      · obtain ⟨p⟩ := hpreS ⟨w.1, fun hwI ↦ hwP (subset_cleavagePart G X C hwI.1)⟩
          ⟨x₀, fun hx₀I ↦ hx₀X' hx₀I.2⟩
        obtain ⟨y, hy⟩ :=
          exists_hit_cleavagePart_sdiff C hsub p hwP (subset_cleavagePart G X C hx₀X)
        obtain ⟨q⟩ := hpreP y ⟨x₀, hx₀P⟩; exact hy.trans ⟨q.map φ₁⟩
    rw [isSeparator_iff] at hX'; exact hX' fun u v ↦ (hreach0 u).trans (hreach0 v).symm
  · by_contra hneC
    have hmem : x' ∈ G.cleavagePart X C ∩ G.cleavagePart X C' := ⟨hsub hx'X', hsub' hx'X'⟩
    rw [inter_cleavagePart_eq_of_ne (Ne.symm hneC)] at hmem; exact hx'X hmem

private lemma not_isSeparator_cleavagePart_sdiff (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) :
    ¬ (G.cleavageGraphAt X C).IsSeparator (Subtype.val ⁻¹' X) := by
  rw [isSeparator_iff, not_not,
    (isoCleavageGraphAtSdiff G X C (Subtype.val ⁻¹' X)).preconnected_iff,
    subtype_val_image_preimage (subset_cleavagePart G X C)]
  intro u v
  have hmk : ∀ w : ↥(G.cleavagePart X C \ X),
      (G.induce Xᶜ).connectedComponentMk ⟨w.1, w.2.2⟩ = C := fun w ↦
    (mem_cleavagePart_iff.mp w.2.1).elim (False.elim ∘ w.2.2) fun ⟨_, h⟩ ↦ h
  obtain ⟨p⟩ := ConnectedComponent.exact ((hmk u).trans (hmk v).symm)
  have lift : ∀ {a b : ↥Xᶜ} (q : (G.induce Xᶜ).Walk a b)
      (hC : (G.induce Xᶜ).connectedComponentMk a = C),
      (G.induce (G.cleavagePart X C \ X)).Reachable
        ⟨a.1, mem_cleavagePart_iff.mpr (Or.inr ⟨a.2, hC⟩), a.2⟩
        ⟨b.1, mem_cleavagePart_iff.mpr (Or.inr ⟨b.2,
          (ConnectedComponent.sound ⟨q⟩).symm.trans hC⟩), b.2⟩ := by
    intro a b q hC; induction q with
    | nil => exact .refl _
    | @cons a x b hax r ih =>
      have hxC := (ConnectedComponent.sound hax.symm.reachable).trans hC
      exact (show (G.induce (G.cleavagePart X C \ X)).Adj
        ⟨a.1, mem_cleavagePart_iff.mpr (Or.inr ⟨a.2, hC⟩), a.2⟩
        ⟨x.1, mem_cleavagePart_iff.mpr (Or.inr ⟨x.2, hxC⟩), x.2⟩ from hax).reachable.trans (ih hxC)
  exact lift p (hmk u)

private lemma isCleavageBlock_univ_of_no_separator [Finite V] (hG : G.HasCleavageProperty t)
    (hnone : ¬ ∃ X : Set V, G.IsSeparator X ∧ X.encard = t) :
    ∀ D : Set V, G.IsCleavageBlock t D ↔ D = Set.univ := by
  have huniv : ((Set.univ : Set V).encard = (t : ℕ∞) + 1 ∧ G.IsClique (Set.univ : Set V)) ∨
      (G.induce (Set.univ : Set V)).IsVertexConnected ((t : ℕ∞) + 1) := by
    rcases Nat.eq_or_lt_of_le hG.isVertexConnected.add_one_le_natCard with heq | hlt
    · refine Or.inl ⟨by rw [Set.encard_univ, ENat.card_eq_coe_natCard, ← heq, Nat.cast_add,
          Nat.cast_one], fun u _ v _ huv ↦ ?_⟩
      by_contra hnot; let Y : Set V := ({u, v} : Set V)ᶜ
      have hY_sep : G.IsSeparator Y := by
        rw [isSeparator_iff_exists_not_reachable]; refine ⟨⟨u, by simp [Y]⟩, ⟨v, by simp [Y]⟩, ?_⟩
        rintro ⟨p⟩; cases p with
        | nil => exact huv rfl
        | @cons _ w _ hadj _ =>
          rcases (by simpa [Y] using w.2 : w.1 = u ∨ w.1 = v) with hw | hw
          · exact hadj.ne (Subtype.ext hw.symm)
          · exact hnot (hw ▸ hadj)
      have hY_lt : Y.encard < t := by
        rw [← (Set.toFinite Y).cast_ncard_eq]
        have hsum := Set.ncard_add_ncard_compl Y (Set.toFinite _)
        rw [show Yᶜ = {u, v} from compl_compl {u, v}, Set.ncard_pair huv] at hsum
        exact_mod_cast (by omega : Y.ncard < t)
      exact hG.not_isSeparator_of_encard_lt hY_lt hY_sep
    · refine Or.inr (isVertexConnected_iff.mpr ⟨?_, fun S hS ↦ ?_⟩)
      · rw [ENat.card_coe_set_eq, Set.encard_univ, ENat.card_eq_coe_natCard]
        exact_mod_cast (by omega : t + 2 ≤ Nat.card V)
      · have hS' : (Subtype.val '' S).encard ≤ t :=
          enat_le_of_lt_add_one (by rwa [Subtype.val_injective.encard_image])
        have hnotsep : ¬ G.IsSeparator (Subtype.val '' S) := hS'.lt_or_eq.elim
          hG.not_isSeparator_of_encard_lt fun heq' hsep ↦ hnone ⟨Subtype.val '' S, hsep, heq'⟩
        rw [isSeparator_iff, not_not] at hnotsep
        let hiso : (G.induce (Set.univ : Set V)).induce Sᶜ ≃g G.induce (Subtype.val '' S)ᶜ :=
          { toFun := fun x ↦ ⟨x.1.1, fun ⟨y, hy, hyx⟩ ↦ x.2 (Subtype.ext hyx ▸ hy)⟩
            invFun := fun y ↦ ⟨⟨y.1, Set.mem_univ y.1⟩, fun h ↦ y.2 ⟨⟨y.1, trivial⟩, h, rfl⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
        exact hiso.preconnected_iff.mpr hnotsep
  exact fun D ↦ ⟨fun hD ↦ Set.Subset.antisymm (Set.subset_univ D) (hD.2 huniv (Set.subset_univ D)),
    fun heq ↦ heq ▸ ⟨huniv, fun y _ _ ↦ Set.subset_univ y⟩⟩

private lemma existsUnique_isCleavageBlock_of_isClique_not_isSeparator :
    ∀ (n : ℕ) {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ},
      Nat.card V = n → G.HasCleavageProperty t →
      ∀ {X₀ : Set V}, X₀.encard = t → G.IsClique X₀ → ¬ G.IsSeparator X₀ →
      ∃! D : Set V, G.IsCleavageBlock t D ∧ X₀ ⊆ D := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G t hn hG X₀ hX₀card hX₀cl hX₀notSep
    by_cases hsep : ∃ Y : Set V, G.IsSeparator Y ∧ Y.encard = t
    · obtain ⟨Y, hYsep, hYcard⟩ := hsep
      have hne : X₀ ≠ Y := fun heq ↦ hX₀notSep (heq ▸ hYsep)
      obtain ⟨x₀, hx₀X₀, hx₀Y⟩ := sdiff_nonempty_of_ne_same_encard hX₀card hYcard hne
      let C₀ := (G.induce Yᶜ).connectedComponentMk ⟨x₀, hx₀Y⟩
      have hX₀sub := subset_cleavagePart_of_isClique hX₀cl hx₀X₀ hx₀Y
      let P₀ := G.cleavagePart Y C₀
      have himgX₀ := subtype_val_image_preimage hX₀sub
      have hG₀ := hG.cleavageGraphAt_hasCleavageProperty hYsep hYcard C₀
      obtain ⟨D', ⟨hD'blk, hX₀'D'⟩, hD'uniq⟩ :=
        ih (Nat.card P₀) (hn ▸ natCard_cleavagePart_lt hYsep C₀) rfl hG₀
          (by rwa [← Subtype.val_injective.encard_image, himgX₀])
          (isClique_induce_iff.mpr (by rw [himgX₀]; exact hX₀cl))
          fun hsep' ↦ hX₀notSep (by
            rw [← himgX₀]; exact isSeparator_image_of_cleavageGraphAt
              (hG.isClique_of_isSeparator hYsep hYcard) C₀ hsep')
      refine ⟨Subtype.val '' D', ⟨isCleavageBlock_image_of_cleavageGraphAt hYcard C₀ hD'blk,
          himgX₀ ▸ Set.image_mono hX₀'D'⟩, fun E ⟨hEblk, hX₀E⟩ ↦ ?_⟩
      obtain ⟨C, ⟨hEC, _⟩, _⟩ := hG.existsUnique_cleavagePart_of_isCleavageBlock hYsep hYcard hEblk
      have hCC₀ : C = C₀ := by
        by_contra hneC
        have hmem : x₀ ∈ G.cleavagePart Y C ∩ G.cleavagePart Y C₀ :=
          ⟨hEC (hX₀E hx₀X₀), hX₀sub hx₀X₀⟩
        rw [inter_cleavagePart_eq_of_ne hneC] at hmem; exact hx₀Y hmem
      have hEP₀ : E ⊆ P₀ := by dsimp only [P₀]; rw [← hCC₀]; exact hEC
      rw [← subtype_val_image_preimage hEP₀, hD'uniq (Subtype.val ⁻¹' E)
        ⟨isCleavageBlock_preimage_cleavageGraphAt hEblk C₀ hEP₀, Set.preimage_mono hX₀E⟩]
    · have huniv := isCleavageBlock_univ_of_no_separator hG hsep
      exact ⟨Set.univ, ⟨(huniv Set.univ).mpr rfl, Set.subset_univ X₀⟩,
        fun D ⟨hD, _⟩ ↦ (huniv D).mp hD⟩

private def cleavageTreeEmb {V : Type*} {G : SimpleGraph V} {t : ℕ} {X : Set V}
    (hXcl : G.IsClique X) (hXcard : X.encard = t) (C : (G.induce Xᶜ).ConnectedComponent) :
    (G.cleavageGraphAt X C).cleavageTree t ↪g G.cleavageTree t where
  toFun v := match v with
    | Sum.inl D' => Sum.inl ⟨Subtype.val '' D'.1,
        isCleavageBlock_image_of_cleavageGraphAt hXcard C D'.2⟩
    | Sum.inr Y' => Sum.inr ⟨Subtype.val '' Y'.1,
        isSeparator_image_of_cleavageGraphAt hXcl C Y'.2.1,
        by rw [Subtype.val_injective.encard_image]; exact Y'.2.2⟩
  inj' := by
    rintro (D₁ | Y₁) (D₂ | Y₂) h
    · have heq := congrArg Subtype.val (Sum.inl.inj h)
      rw [Set.image_eq_image Subtype.val_injective] at heq; exact congrArg Sum.inl (Subtype.ext heq)
    · exact False.elim (Sum.inl_ne_inr h)
    · exact False.elim (Sum.inr_ne_inl h)
    · have heq := congrArg Subtype.val (Sum.inr.inj h)
      rw [Set.image_eq_image Subtype.val_injective] at heq; exact congrArg Sum.inr (Subtype.ext heq)
  map_rel_iff' := by
    rintro (D₁ | Y₁) (D₂ | Y₂)
    · exact Iff.rfl
    · exact Set.image_subset_image_iff Subtype.val_injective
    · exact Set.image_subset_image_iff Subtype.val_injective
    · exact Iff.rfl

private lemma isTree_cleavageTree_aux :
    ∀ (n : ℕ) {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ},
      Nat.card V = n → G.HasCleavageProperty t → (G.cleavageTree t).IsTree := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G t hn hG; classical
    by_cases hsep : ∃ X : Set V, G.IsSeparator X ∧ X.encard = t
    · obtain ⟨X, hXsep, hXcard⟩ := hsep
      let x₀ : G.CleavageTreeVertex t := Sum.inr ⟨X, hXsep, hXcard⟩
      have hXcl : G.IsClique X := hG.isClique_of_isSeparator hXsep hXcard
      let inPart : (G.induce Xᶜ).ConnectedComponent → G.CleavageTreeVertex t → Prop :=
        fun C v ↦ match v with
        | Sum.inl D => D.1 ⊆ G.cleavagePart X C
        | Sum.inr Y => Y.1 ≠ X ∧ Y.1 ⊆ G.cleavagePart X C
      have inPart_uniq : ∀ {C₁ C₂} {v : G.CleavageTreeVertex t},
          inPart C₁ v → inPart C₂ v → C₁ = C₂ := by
        rintro C₁ C₂ (D | Y) h1 h2
        · obtain ⟨d, hdD, hdX⟩ := sdiff_nonempty_of_lt_encard D.2.add_one_le_encard hXcard
          by_contra hneC
          have hmem : d ∈ G.cleavagePart X C₁ ∩ G.cleavagePart X C₂ := ⟨h1 hdD, h2 hdD⟩
          rw [inter_cleavagePart_eq_of_ne hneC] at hmem; exact hdX hmem
        · obtain ⟨y, hyY, hyX⟩ := sdiff_nonempty_of_ne_same_encard Y.2.2 hXcard h1.1
          by_contra hneC
          have hmem : y ∈ G.cleavagePart X C₁ ∩ G.cleavagePart X C₂ := ⟨h1.2 hyY, h2.2 hyY⟩
          rw [inter_cleavagePart_eq_of_ne hneC] at hmem; exact hyX hmem
      have hexPart : ∀ v : G.CleavageTreeVertex t, v ≠ x₀ → ∃! C, inPart C v := by
        rintro (D | Y) hne
        · obtain ⟨C, ⟨hsub, _⟩, huniq⟩ :=
            hG.existsUnique_cleavagePart_of_isCleavageBlock hXsep hXcard D.2
          exact ⟨C, hsub, fun C' hC' ↦
            huniq C' ⟨hC', isCleavageBlock_preimage_cleavageGraphAt D.2 C' hC'⟩⟩
        · have hYX : Y.1 ≠ X := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
          obtain ⟨C, ⟨hsub, _⟩, _⟩ :=
            hG.existsUnique_cleavagePart_of_isSeparator hXsep hXcard Y.2.1 Y.2.2 hYX
          exact ⟨C, ⟨hYX, hsub⟩, fun C' hC' ↦ inPart_uniq (v := Sum.inr Y) hC' ⟨hYX, hsub⟩⟩
      let emb := fun C ↦ cleavageTreeEmb hXcl hXcard C
      have hT : ∀ C, ((G.cleavageGraphAt X C).cleavageTree t).IsTree := fun C ↦
        ih (Nat.card (G.cleavagePart X C)) (hn ▸ natCard_cleavagePart_lt hXsep C) rfl
          (hG.cleavageGraphAt_hasCleavageProperty hXsep hXcard C)
      have hex_root : ∀ C, ∃! D' : {D : Set (G.cleavagePart X C) //
            (G.cleavageGraphAt X C).IsCleavageBlock t D}, Subtype.val ⁻¹' X ⊆ D'.1 := fun C ↦ by
        have himg := subtype_val_image_preimage (subset_cleavagePart G X C)
        obtain ⟨D', ⟨hD', hsub⟩, huniq⟩ :=
          existsUnique_isCleavageBlock_of_isClique_not_isSeparator (Nat.card (G.cleavagePart X C))
            rfl (hG.cleavageGraphAt_hasCleavageProperty hXsep hXcard C)
            (by rw [← Subtype.val_injective.encard_image, himg, hXcard])
            (fun u hu v hv huv ↦ cleavageGraphAt_adj.mpr (hXcl hu hv (fun h ↦ huv (Subtype.ext h))))
            (not_isSeparator_cleavagePart_sdiff G X C)
        exact ⟨⟨D', hD'⟩, hsub, fun E hE ↦ Subtype.ext (huniq E.1 ⟨E.2, hE⟩)⟩
      have hin_emb : ∀ {C} {v : G.CleavageTreeVertex t}, inPart C v → ∃ u, emb C u = v := by
        rintro C (D | Y) hv
        · exact ⟨Sum.inl ⟨Subtype.val ⁻¹' D.1, isCleavageBlock_preimage_cleavageGraphAt D.2 C hv⟩,
            congrArg Sum.inl (Subtype.ext (subtype_val_image_preimage hv))⟩
        · obtain ⟨hYX, hsub⟩ := hv
          obtain ⟨C₀, ⟨hsub₀, hsep₀⟩, _⟩ :=
            hG.existsUnique_cleavagePart_of_isSeparator hXsep hXcard Y.2.1 Y.2.2 hYX
          obtain rfl : C = C₀ := inPart_uniq (v := Sum.inr Y) ⟨hYX, hsub⟩ ⟨hYX, hsub₀⟩
          exact ⟨Sum.inr ⟨Subtype.val ⁻¹' Y.1, hsep₀, by
              rw [← Subtype.val_injective.encard_image, subtype_val_image_preimage hsub, Y.2.2]⟩,
            congrArg Sum.inr (Subtype.ext (subtype_val_image_preimage hsub))⟩
      have adj_inPart : ∀ {C} {a b : G.CleavageTreeVertex t},
          (G.cleavageTree t).Adj a b → a ≠ x₀ → b ≠ x₀ → inPart C a → inPart C b := by
        rintro C (D₁ | Y₁) (D₂ | Y₂) hadj _ hbx₀ ha
        · exact False.elim hadj
        · exact ⟨fun h ↦ hbx₀ (congrArg Sum.inr (Subtype.ext h)), Set.Subset.trans hadj ha⟩
        · obtain ⟨C', hDC', _⟩ := hexPart (Sum.inl D₂) Sum.inl_ne_inr
          exact (inPart_uniq (v := Sum.inr Y₁) ha ⟨ha.1, Set.Subset.trans hadj hDC'⟩) ▸ hDC'
        · exact False.elim hadj
      have walk_inPart : ∀ {C} {u v : G.CleavageTreeVertex t} (q : (G.cleavageTree t).Walk u v),
          x₀ ∉ q.support → inPart C u → ∀ w ∈ q.support, inPart C w := by
        intro C u v q; induction q with
        | nil => intro _ hu w hw; rw [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hu
        | @cons a b c hab r ih =>
          intro hx₀ ha w hw; rw [Walk.support_cons, List.mem_cons] at hx₀ hw
          have hr0 : x₀ ∉ r.support := fun h ↦ hx₀ (Or.inr h)
          rcases hw with rfl | hw'
          · exact ha
          · exact ih hr0 (adj_inPart hab (fun h ↦ hx₀ (Or.inl h.symm))
              (fun h ↦ hr0 (h ▸ r.start_mem_support)) ha) w hw'
      have liftWalk : ∀ {C} {a b : G.CleavageTreeVertex t} (q : (G.cleavageTree t).Walk a b),
          (∀ w ∈ q.support, ∃ w', emb C w' = w) →
          ∀ {a' b'}, (ha : emb C a' = a) → (hb : emb C b' = b) →
          ∃ q' : ((G.cleavageGraphAt X C).cleavageTree t).Walk a' b',
            q'.map (emb C).toHom = q.copy ha.symm hb.symm := by
        intro C a b q; induction q with
        | nil =>
          intro _ a' b' ha hb; obtain rfl : a' = b' := (emb C).injective (ha.trans hb.symm)
          obtain rfl := ha; exact ⟨Walk.nil, rfl⟩
        | @cons a z b haz r ih =>
          intro hsupp a' b' ha hb
          obtain ⟨z', hz'⟩ := hsupp z (by simp [r.start_mem_support])
          have haz' : ((G.cleavageGraphAt X C).cleavageTree t).Adj a' z' := by
            rw [← (emb C).map_adj_iff, ha, hz']; exact haz
          obtain ⟨r', hr'⟩ := ih (fun w hw ↦ hsupp w (by simp [hw])) hz' hb
          obtain rfl := ha; obtain rfl := hz'; obtain rfl := hb
          exact ⟨Walk.cons haz' r', by
            rw [Walk.map_cons, hr', Walk.copy_rfl_rfl, Walk.copy_rfl_rfl]⟩
      have : Nonempty (G.CleavageTreeVertex t) := ⟨x₀⟩
      refine ⟨⟨fun u v ↦ ?_⟩, isAcyclic_iff_forall_not_isCycle.mpr fun u c hc ↦ ?_⟩
      · have hreach0 : ∀ w : G.CleavageTreeVertex t, (G.cleavageTree t).Reachable w x₀ := fun w ↦ by
          by_cases hwx : w = x₀
          · exact hwx ▸ .refl _
          · obtain ⟨C, hwC, _⟩ := hexPart w hwx; obtain ⟨w', rfl⟩ := hin_emb hwC
            obtain ⟨D', hD'sub, _⟩ := hex_root C; obtain ⟨p⟩ := (hT C).connected w' (Sum.inl D')
            have hadj : (G.cleavageTree t).Adj (emb C (Sum.inl D')) x₀ := by
              change X ⊆ Subtype.val '' D'.1
              exact fun x hx ↦ ⟨⟨x, subset_cleavagePart G X C hx⟩, hD'sub hx, rfl⟩
            exact ⟨(p.map (emb C).toHom).concat hadj⟩
        exact (hreach0 u).trans (hreach0 v).symm
      · by_cases hx₀ : x₀ ∈ c.support
        · have hc' : (c.rotate x₀ hx₀).IsCycle := (Walk.isCycle_rotate hx₀).mpr hc
          obtain ⟨a, h₁, q, hq, hnedge⟩ :
              ∃ (a : _) (h₁ : (G.cleavageTree t).Adj x₀ a) (q : (G.cleavageTree t).Walk a x₀),
                q.IsPath ∧ s(x₀, a) ∉ q.edges := by
            generalize c.rotate x₀ hx₀ = d at hc'; cases d with
            | nil => exact False.elim (hc'.ne_nil rfl)
            | cons h₁ q => exact ⟨_, h₁, q, (Walk.cons_isCycle_iff q h₁).mp hc'⟩
          obtain ⟨b, h₂, r, hqrev⟩ :
              ∃ (b : _) (h₂ : (G.cleavageTree t).Adj x₀ b) (r : (G.cleavageTree t).Walk b a),
                q.reverse = Walk.cons h₂ r := by
            generalize hqr : q.reverse = qr; cases qr with
            | nil => exact False.elim (h₁.ne rfl)
            | cons h₂ r => exact ⟨_, h₂, r, rfl⟩
          obtain ⟨hr_path, hx₀_r⟩ := (Walk.cons_isPath_iff h₂ r).mp (hqrev ▸ hq.reverse)
          have hab : a ≠ b := by
            rintro rfl
            have hq_eq : q = Walk.cons h₂.symm Walk.nil := by
              rw [← Walk.reverse_reverse q, hqrev, (Walk.isPath_iff_nil.mp hr_path).eq_nil]; rfl
            exact hnedge (hq_eq ▸ by simp [Sym2.eq_swap])
          obtain ⟨C, hbC, _⟩ := hexPart b h₂.ne.symm
          have haC : inPart C a := walk_inPart r hx₀_r hbC a r.end_mem_support
          have hD_of_adj : ∀ {w}, (G.cleavageTree t).Adj x₀ w → inPart C w →
              ∃ D : {D : Set V // G.IsCleavageBlock t D},
                w = Sum.inl D ∧ X ⊆ D.1 ∧ D.1 ⊆ G.cleavagePart X C := by
            rintro (D | Y) hadj hwC; exacts [⟨D, rfl, hadj, hwC⟩, False.elim hadj]
          obtain ⟨D₁, rfl, hXD₁, hD₁P⟩ := hD_of_adj h₁ haC
          obtain ⟨D₂, rfl, hXD₂, hD₂P⟩ := hD_of_adj h₂ hbC
          obtain ⟨D', _, huniq⟩ := hex_root C
          have hpre_eq :
              (Subtype.val ⁻¹' D₁.1 : Set (G.cleavagePart X C)) = Subtype.val ⁻¹' D₂.1 :=
            congrArg Subtype.val
              ((huniq ⟨_, isCleavageBlock_preimage_cleavageGraphAt D₁.2 C hD₁P⟩
                  (Set.preimage_mono hXD₁)).trans
                (huniq ⟨_, isCleavageBlock_preimage_cleavageGraphAt D₂.2 C hD₂P⟩
                  (Set.preimage_mono hXD₂)).symm)
          exact hab (congrArg Sum.inl (Subtype.ext
            (by rw [← subtype_val_image_preimage hD₁P, hpre_eq, subtype_val_image_preimage hD₂P])))
        · have hu0 : u ≠ x₀ := fun h ↦ hx₀ (h ▸ c.start_mem_support)
          obtain ⟨C, huC, _⟩ := hexPart u hu0; obtain ⟨u', hu'⟩ := hin_emb huC
          obtain ⟨c', hc'⟩ := liftWalk c (fun w hw ↦ hin_emb (walk_inPart c hx₀ huC w hw)) hu' hu'
          exact (hT C).isAcyclic c' (hc' ▸ (Walk.isCycle_copy c hu'.symm).mpr hc).of_map
    · have huniv := isCleavageBlock_univ_of_no_separator hG hsep
      have hsub : Subsingleton (G.CleavageTreeVertex t) := ⟨by
        rintro (⟨D₁, hD₁⟩ | ⟨X₁, hX₁⟩) (⟨D₂, hD₂⟩ | ⟨X₂, hX₂⟩)
        · exact congrArg Sum.inl (Subtype.ext ((huniv D₁).mp hD₁ |>.trans ((huniv D₂).mp hD₂).symm))
        · exact False.elim (hsep ⟨X₂, hX₂⟩)
        · exact False.elim (hsep ⟨X₁, hX₁⟩)
        · exact False.elim (hsep ⟨X₁, hX₁⟩)⟩
      have hne : Nonempty (G.CleavageTreeVertex t) := ⟨Sum.inl ⟨Set.univ, (huniv Set.univ).mpr rfl⟩⟩
      exact IsTree.of_subsingleton

/-- For every finite simple graph `G` with the `t`-cleavage property, `G.cleavageTree t` is a
tree. -/
theorem HasCleavageProperty.isTree_cleavageTree [Finite V] (hG : G.HasCleavageProperty t) :
    (G.cleavageTree t).IsTree := isTree_cleavageTree_aux (Nat.card V) rfl hG

private lemma preconnected_sdiff_union {V : Type*} {G : SimpleGraph V} {S₁ S₂ Z : Set V}
    (hunion : S₁ ∪ S₂ = Set.univ) (h1 : (G.induce (S₁ \ Z)).Preconnected)
    (h2 : (G.induce (S₂ \ Z)).Preconnected) {w : V} (hwI : w ∈ S₁ ∩ S₂) (hwZ : w ∉ Z) :
    (G.induce Zᶜ).Preconnected := by
  let φ₁ : G.induce (S₁ \ Z) →g G.induce Zᶜ := ⟨fun x ↦ ⟨x.1, x.2.2⟩, id⟩
  let φ₂ : G.induce (S₂ \ Z) →g G.induce Zᶜ := ⟨fun x ↦ ⟨x.1, x.2.2⟩, id⟩
  have hreach_w : ∀ u : ↥Zᶜ, (G.induce Zᶜ).Reachable u ⟨w, hwZ⟩ := fun u ↦ by
    rcases (Set.mem_union _ _ _).mp (hunion.symm ▸ Set.mem_univ u.1) with hu₁ | hu₂
    · obtain ⟨p⟩ := h1 ⟨u.1, hu₁, u.2⟩ ⟨w, hwI.1, hwZ⟩; exact ⟨p.map φ₁⟩
    · obtain ⟨p⟩ := h2 ⟨u.1, hu₂, u.2⟩ ⟨w, hwI.2, hwZ⟩; exact ⟨p.map φ₂⟩
  exact fun u v ↦ (hreach_w u).trans (hreach_w v).symm

/-- Gluing two `t`-cleavage graphs along a shared set of size at least `t` (that induces a clique
when of size `t`) yields a `t`-cleavage graph on the union. -/
theorem HasCleavageProperty.sup {H₁ H₂ : SimpleGraph V} {S₁ S₂ : Set V} {t : ℕ}
    (h₁ : (H₁.induce S₁).HasCleavageProperty t) (h₂ : (H₂.induce S₂).HasCleavageProperty t)
    (hunion : S₁ ∪ S₂ = Set.univ) (hinter_card : (t : ℕ∞) ≤ (S₁ ∩ S₂).encard)
    (hinter_clique : (S₁ ∩ S₂).encard = t → (H₁ ⊔ H₂).IsClique (S₁ ∩ S₂)) :
    (H₁ ⊔ H₂).HasCleavageProperty t := by
  let G := H₁ ⊔ H₂
  have hG₁ : (G.induce S₁).HasCleavageProperty t := h₁.mono fun _ _ hadj ↦ Or.inl hadj
  have hG₂ : (G.induce S₂).HasCleavageProperty t := h₂.mono fun _ _ hadj ↦ Or.inr hadj
  have hS_pre : ∀ {Z : Set V}, Z.encard < t → (G.induce Zᶜ).Preconnected := fun {Z} hZ ↦ by
    have hle : ∀ S : Set V, (Subtype.val ⁻¹' Z : Set S).encard < t := fun S ↦
      (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage Subtype.val Z)
        Subtype.val_injective.injOn).trans_lt hZ
    obtain ⟨w, hwI, hwZ⟩ : ((S₁ ∩ S₂) \ Z).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      exact (hinter_card.trans (Set.encard_le_encard h)).not_gt hZ
    exact preconnected_sdiff_union hunion
      ((isoInduceSdiff G S₁ Z).preconnected_iff.mp
        ((isVertexConnected_iff.mp hG₁.isVertexConnected).2 (hle S₁)))
      ((isoInduceSdiff G S₂ Z).preconnected_iff.mp
        ((isVertexConnected_iff.mp hG₂.isVertexConnected).2 (hle S₂)))
      hwI hwZ
  have hcardV : (t : ℕ∞) + 1 ≤ ENat.card V := by
    have hcard₁ := hG₁.isVertexConnected.add_one_le_card; rw [ENat.card_coe_set_eq] at hcard₁
    rw [← Set.encard_univ]; exact hcard₁.trans (Set.encard_le_encard (Set.subset_univ S₁))
  refine ⟨h₁.one_le, isVertexConnected_iff.mpr ⟨hcardV, fun _ hZ ↦ hS_pre hZ⟩,
    fun X hXsep hXcard ↦ ?_⟩
  have hXfin : X.Finite := Set.encard_lt_top_iff.mp (hXcard ▸ ENat.natCast_lt_top t)
  by_cases hIX : S₁ ∩ S₂ ⊆ X
  · have hIXeq : S₁ ∩ S₂ = X :=
      (hXfin.subset hIX).eq_of_subset_of_encard_le hIX (hXcard ▸ hinter_card)
    exact hIXeq ▸ hinter_clique (hIXeq ▸ hXcard)
  · obtain ⟨w, hwI, hwX⟩ := Set.not_subset.mp hIX
    have side_lemma : ∀ {S : Set V}, (G.induce S).HasCleavageProperty t →
        ¬ (G.induce (S \ X)).Preconnected → G.IsClique X := by
      intro S hGS hnpre
      have hcard_ge : (t : ℕ∞) ≤ (Subtype.val ⁻¹' X : Set S).encard := by
        by_contra! hlt; exact hnpre ((isoInduceSdiff G S X).preconnected_iff.mp
          ((isVertexConnected_iff.mp hGS.isVertexConnected).2 hlt))
      have himg_sub : Subtype.val '' (Subtype.val ⁻¹' X : Set S) ⊆ X :=
        Set.image_preimage_subset _ _
      have himg_eq : Subtype.val '' (Subtype.val ⁻¹' X : Set S) = X := by
        rw [← Subtype.val_injective.encard_image] at hcard_ge
        exact (hXfin.subset himg_sub).eq_of_subset_of_encard_le himg_sub (hXcard ▸ hcard_ge)
      have hXS : X ⊆ S := fun x hx ↦ let ⟨y, _, hy⟩ := himg_eq ▸ hx; hy ▸ y.2
      have hsepS : (G.induce S).IsSeparator (Subtype.val ⁻¹' X) := by
        rw [isSeparator_iff, (isoInduceSdiff G S X).preconnected_iff]; exact hnpre
      have hclS := hGS.isClique_of_isSeparator hsepS
        (by rwa [← Subtype.val_injective.encard_image, himg_eq])
      exact fun a ha b hb hab ↦ hclS (show (⟨a, hXS ha⟩ : S) ∈ Subtype.val ⁻¹' X from ha)
        (show (⟨b, hXS hb⟩ : S) ∈ Subtype.val ⁻¹' X from hb) (fun h ↦ hab (congrArg Subtype.val h))
    by_cases h1 : (G.induce (S₁ \ X)).Preconnected
    · by_cases h2 : (G.induce (S₂ \ X)).Preconnected
      · rw [isSeparator_iff] at hXsep
        exact False.elim (hXsep (preconnected_sdiff_union hunion h1 h2 hwI hwX))
      · exact side_lemma hG₂ h2
    · exact side_lemma hG₁ h1

end CleavageDecomposition

section Witnesses

/-- Positive `Fin 4` witness: `K₄` has the `3`-cleavage property. -/
theorem hasCleavageProperty_top_fin4 : (⊤ : SimpleGraph (Fin 4)).HasCleavageProperty 3 := by
  rw [hasCleavageProperty_top_iff, ENat.card_eq_coe_natCard, Nat.card_fin]; decide

/-- Positive `Fin 4` witness: the `3`-cleavage tree of `K₄` is a tree. -/
theorem isTree_cleavageTree_top_fin4 : ((⊤ : SimpleGraph (Fin 4)).cleavageTree 3).IsTree :=
  hasCleavageProperty_top_fin4.isTree_cleavageTree

/-- Negative `Fin 4` witness: `cycleGraph 4` lacks the `2`-cleavage property because `{0, 2}` is
a non-clique `2`-separator. -/
theorem not_hasCleavageProperty_cycleGraph_four : ¬ (cycleGraph 4).HasCleavageProperty 2 := by
  intro h
  have hsep : (cycleGraph 4).IsSeparator ({(0 : Fin 4), 2} : Set (Fin 4)) := by
    rw [isSeparator_iff_exists_not_reachable]; refine ⟨⟨1, by decide⟩, ⟨3, by decide⟩, ?_⟩
    rintro ⟨p⟩; cases p with
    | @cons _ w _ hadj _ =>
      have hadj' : (cycleGraph 4).Adj 1 w.1 := hadj
      rcases (by fin_cases w <;> simp_all : w.1 = 1 ∨ w.1 = 3) with hw | hw
      · exact hadj'.ne hw.symm
      · rw [hw] at hadj'; revert hadj'; decide
  have hadj : (cycleGraph 4).Adj 0 2 :=
    h.isClique_of_isSeparator hsep (Set.encard_pair (by decide)) (by simp) (by simp) (by decide)
  revert hadj; decide

/-- Two `K₄`s glued along `K₂` on `Fin 6`: vertices `{0, 1, 2, 3}` and `{0, 1, 4, 5}` each form
a `K₄`, intersecting along `{0, 1}`. -/
def twoK4GluedK2 : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ ((a.1 ≤ 3 ∧ b.1 ≤ 3) ∨ ((a.1 ≤ 1 ∨ 4 ≤ a.1) ∧ (b.1 ≤ 1 ∨ 4 ≤ b.1)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hb, ha⟩)
    (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional expansion of adjacency for `SimpleGraph.twoK4GluedK2`. -/
theorem twoK4GluedK2_def :
    twoK4GluedK2.Adj = fun a b ↦
      a ≠ b ∧ ((a.1 ≤ 3 ∧ b.1 ≤ 3) ∨ ((a.1 ≤ 1 ∨ 4 ≤ a.1) ∧ (b.1 ≤ 1 ∨ 4 ≤ b.1))) := by rfl

/-- Adjacency characterization for `SimpleGraph.twoK4GluedK2`. -/
@[simp, grind =]
theorem twoK4GluedK2_adj {a b : Fin 6} :
    twoK4GluedK2.Adj a b ↔
      a ≠ b ∧ ((a.1 ≤ 3 ∧ b.1 ≤ 3) ∨ ((a.1 ≤ 1 ∨ 4 ≤ a.1) ∧ (b.1 ≤ 1 ∨ 4 ≤ b.1))) := by rfl

private lemma card_fin6_k4_pair (S : Set (Fin 6)) (F : Finset (Fin 6)) (hF : F.card = 4)
    (hSF : S = ↑F) : ENat.card S = 4 := by
  rw [hSF, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hF]; rfl

/-- `SimpleGraph.twoK4GluedK2` satisfies the `2`-cleavage property. -/
theorem hasCleavageProperty_twoK4GluedK2 : twoK4GluedK2.HasCleavageProperty 2 := by
  let S₁ : Set (Fin 6) := {a : Fin 6 | a.1 ≤ 3}
  let S₂ : Set (Fin 6) := {a : Fin 6 | a.1 ≤ 1 ∨ 4 ≤ a.1}
  let H₁ : SimpleGraph (Fin 6) :=
    { Adj := fun a b ↦ a ≠ b ∧ a ∈ S₁ ∧ b ∈ S₁
      symm := ⟨fun _ _ ⟨hne, ha, hb⟩ ↦ ⟨hne.symm, hb, ha⟩⟩, loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  let H₂ : SimpleGraph (Fin 6) :=
    { Adj := fun a b ↦ a ≠ b ∧ a ∈ S₂ ∧ b ∈ S₂
      symm := ⟨fun _ _ ⟨hne, ha, hb⟩ ↦ ⟨hne.symm, hb, ha⟩⟩, loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hEq : twoK4GluedK2 = H₁ ⊔ H₂ := by
    ext a b; simp only [twoK4GluedK2_adj, sup_adj, H₁, H₂, S₁, S₂, Set.mem_ofPred_eq]; tauto
  have hP₁ : (H₁.induce S₁).HasCleavageProperty 2 := by
    rw [show H₁.induce S₁ = ⊤ from by ext a b; simp [H₁, a.2, b.2, Subtype.ext_iff],
      hasCleavageProperty_top_iff, card_fin6_k4_pair S₁ {0, 1, 2, 3} rfl
        (by ext a; fin_cases a <;> simp [S₁])]; decide
  have hP₂ : (H₂.induce S₂).HasCleavageProperty 2 := by
    rw [show H₂.induce S₂ = ⊤ from by ext a b; simp [H₂, a.2, b.2, Subtype.ext_iff],
      hasCleavageProperty_top_iff, card_fin6_k4_pair S₂ {0, 1, 4, 5} rfl
        (by ext a; fin_cases a <;> simp [S₂])]; decide
  have hinter_eq : S₁ ∩ S₂ = ({(0 : Fin 6), 1} : Set (Fin 6)) := by
    ext a; fin_cases a <;> simp [S₁, S₂]
  have hinter_cl : (S₁ ∩ S₂).encard = 2 → (H₁ ⊔ H₂).IsClique (S₁ ∩ S₂) := fun _ a ha b hb hab ↦ by
    rw [← hEq, twoK4GluedK2_adj]; rw [hinter_eq] at ha hb
    refine ⟨hab, Or.inl ⟨?_, ?_⟩⟩ <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  rw [hEq]; exact HasCleavageProperty.sup hP₁ hP₂ (by ext a; fin_cases a <;> simp [S₁, S₂])
    (by rw [hinter_eq, Set.encard_pair (by decide)]; rfl) hinter_cl

/-- `SimpleGraph.twoK4GluedK2` has a `2`-cleavage tree. -/
theorem isTree_cleavageTree_twoK4GluedK2 : (twoK4GluedK2.cleavageTree 2).IsTree :=
  hasCleavageProperty_twoK4GluedK2.isTree_cleavageTree

/-- The `2`-cleavage tree of `SimpleGraph.twoK4GluedK2` has exactly `3` vertices (`2` blocks and
`1` separator). -/
theorem card_cleavageTreeVertex_twoK4GluedK2 :
    Nat.card (twoK4GluedK2.CleavageTreeVertex 2) = 3 := by
  let X₀ : Set (Fin 6) := {0, 1}
  let S₁ : Set (Fin 6) := {a : Fin 6 | a.1 ≤ 3}
  let S₂ : Set (Fin 6) := {a : Fin 6 | a.1 ≤ 1 ∨ 4 ≤ a.1}
  have hwalk_le3 : ∀ {a b : ↥X₀ᶜ} (p : (twoK4GluedK2.induce X₀ᶜ).Walk a b),
      a.1.1 ≤ 3 → b.1.1 ≤ 3 := fun p ha ↦ by
    induction p with
    | nil => exact ha
    | @cons u _ _ huv _ ih =>
      apply ih; simp only [induce_adj, twoK4GluedK2_adj] at huv
      rcases huv.2 with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact hv
      · have h0 : u.1.1 ≠ 0 := fun h ↦ u.2 (Or.inl (Fin.ext h))
        have h1 : u.1.1 ≠ 1 := fun h ↦ u.2 (Or.inr (Fin.ext h)); omega
  let C₁ := (twoK4GluedK2.induce X₀ᶜ).connectedComponentMk ⟨2, by decide⟩
  let C₂ := (twoK4GluedK2.induce X₀ᶜ).connectedComponentMk ⟨4, by decide⟩
  have hC_ne : C₁ ≠ C₂ := fun h ↦ by
    obtain ⟨p⟩ := ConnectedComponent.exact h; exact absurd (hwalk_le3 p (by decide)) (by decide)
  have hX₀_sep : twoK4GluedK2.IsSeparator X₀ := isSeparator_iff_exists_not_reachable.mpr
    ⟨⟨2, by decide⟩, ⟨4, by decide⟩, fun h ↦ hC_ne (ConnectedComponent.sound h)⟩
  have hX₀_card : X₀.encard = 2 := Set.encard_pair (by decide)
  have hcc : ∀ x : Fin 6, (hx : x ∉ X₀) →
      (twoK4GluedK2.induce X₀ᶜ).connectedComponentMk ⟨x, hx⟩ =
        if x.1 ≤ 3 then C₁ else C₂ := fun x hx ↦ by
    fin_cases x
    · exact False.elim (hx (by decide))
    · exact False.elim (hx (by decide))
    · rfl
    · exact ConnectedComponent.sound (show (twoK4GluedK2.induce X₀ᶜ).Adj ⟨3, by decide⟩
        ⟨2, by decide⟩ from twoK4GluedK2_adj.mpr (by decide)).reachable
    · rfl
    · exact ConnectedComponent.sound (show (twoK4GluedK2.induce X₀ᶜ).Adj ⟨5, by decide⟩
        ⟨4, by decide⟩ from twoK4GluedK2_adj.mpr (by decide)).reachable
  have hC_cases : ∀ C : (twoK4GluedK2.induce X₀ᶜ).ConnectedComponent, C = C₁ ∨ C = C₂ := fun C ↦ by
    obtain ⟨⟨v, hv⟩, hmk⟩ := C.nonempty_supp; rw [← hmk, hcc v hv]; split_ifs <;> simp
  have hP₁ : twoK4GluedK2.cleavagePart X₀ C₁ = S₁ := by
    ext x; rw [mem_cleavagePart_iff]; by_cases hx : x ∈ X₀
    · simp only [hx, true_or, true_iff]; rcases hx with rfl | rfl <;> decide
    · refine ⟨fun h ↦ ?_, fun hxS₁ ↦ Or.inr ⟨hx, ?_⟩⟩
      · rcases h with hx' | ⟨_, hmk⟩
        · exact False.elim (hx hx')
        · rw [hcc x hx] at hmk; split_ifs at hmk with h
          · exact h
          · exact False.elim (hC_ne hmk.symm)
      · rw [hcc x hx]; simp [show x.1 ≤ 3 from hxS₁]
  have hP₂ : twoK4GluedK2.cleavagePart X₀ C₂ = S₂ := by
    ext x; rw [mem_cleavagePart_iff]; by_cases hx : x ∈ X₀
    · simp only [hx, true_or, true_iff]; rcases hx with rfl | rfl <;> decide
    · have hx0 : x.1 ≠ 0 := fun h ↦ hx (Or.inl (Fin.ext h))
      have hx1 : x.1 ≠ 1 := fun h ↦ hx (Or.inr (Fin.ext h))
      refine ⟨fun h ↦ ?_, fun hxS₂ ↦ Or.inr ⟨hx, ?_⟩⟩
      · rcases h with hx' | ⟨_, hmk⟩
        · exact False.elim (hx hx')
        · rw [hcc x hx] at hmk; split_ifs at hmk with h
          · exact False.elim (hC_ne hmk)
          · exact Or.inr (by omega)
      · have hnot : ¬ x.1 ≤ 3 := by
          rcases (show x.1 ≤ 1 ∨ 4 ≤ x.1 from hxS₂) with h1 | h4 <;> omega
        rw [hcc x hx]; simp [hnot]
  have hpart : ∀ {C S}, twoK4GluedK2.cleavagePart X₀ C = S →
      ENat.card S = 4 → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → twoK4GluedK2.Adj a b) →
      (twoK4GluedK2.cleavageGraphAt X₀ C).IsVertexConnected 3 ∧
        (∀ D', (twoK4GluedK2.cleavageGraphAt X₀ C).IsCleavageBlock 2 D' ↔ D' = Set.univ) ∧
        twoK4GluedK2.IsCleavageBlock 2 S := by
    intro C S hPS hcard hcl
    let iso : twoK4GluedK2.cleavageGraphAt X₀ C ≃g (⊤ : SimpleGraph S) :=
      { toFun := fun a ↦ ⟨a.1, hPS ▸ a.2⟩, invFun := fun a ↦ ⟨a.1, hPS.symm ▸ a.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦
          ⟨fun hab ↦ cleavageGraphAt_adj.mpr (hcl a.1 (hPS ▸ a.2) b.1 (hPS ▸ b.2)
              (fun h ↦ hab (Subtype.ext h))),
            fun hab h ↦ hab.ne (Subtype.ext (congrArg (Subtype.val : S → Fin 6) h))⟩ }
    have hVC : (twoK4GluedK2.cleavageGraphAt X₀ C).IsVertexConnected 3 := by
      rw [← iso.isVertexConnected_iff, isVertexConnected_top_iff, hcard]; decide
    have hnone : ¬ ∃ Y : Set (twoK4GluedK2.cleavagePart X₀ C),
        (twoK4GluedK2.cleavageGraphAt X₀ C).IsSeparator Y ∧ Y.encard = 2 := by
      rintro ⟨Y, hYsep, hYcard⟩; rw [isSeparator_iff] at hYsep
      exact hYsep ((isVertexConnected_iff.mp hVC).2 (hYcard ▸ (by decide : (2 : ℕ∞) < 3)))
    have huniv := isCleavageBlock_univ_of_no_separator
      (hasCleavageProperty_twoK4GluedK2.cleavageGraphAt_hasCleavageProperty hX₀_sep hX₀_card C)
      hnone
    have hblk := isCleavageBlock_image_of_cleavageGraphAt hX₀_card C ((huniv Set.univ).mpr rfl)
    rw [Set.image_univ, Subtype.range_coe, hPS] at hblk; exact ⟨hVC, huniv, hblk⟩
  obtain ⟨hVC₁, huniv₁, hblk₁⟩ := hpart hP₁
    (card_fin6_k4_pair S₁ {0, 1, 2, 3} rfl (by ext a; fin_cases a <;> simp [S₁]))
    (fun a ha b hb hab ↦ twoK4GluedK2_adj.mpr ⟨hab, Or.inl ⟨ha, hb⟩⟩)
  obtain ⟨hVC₂, huniv₂, hblk₂⟩ := hpart hP₂
    (card_fin6_k4_pair S₂ {0, 1, 4, 5} rfl (by ext a; fin_cases a <;> simp [S₂]))
    (fun a ha b hb hab ↦ twoK4GluedK2_adj.mpr ⟨hab, Or.inr ⟨ha, hb⟩⟩)
  have hsep_uniq : ∀ X, twoK4GluedK2.IsSeparator X ∧ X.encard = 2 → X = X₀ := by
    intro X ⟨hXsep, hXcard⟩; by_contra hne
    obtain ⟨C, ⟨hsub, hsepC⟩, _⟩ :=
      hasCleavageProperty_twoK4GluedK2.existsUnique_cleavagePart_of_isSeparator
        hX₀_sep hX₀_card hXsep hXcard hne
    have hcardC : (Subtype.val ⁻¹' X : Set (twoK4GluedK2.cleavagePart X₀ C)).encard < 3 := by
      rw [← Subtype.val_injective.encard_image, subtype_val_image_preimage hsub, hXcard]; decide
    rw [isSeparator_iff] at hsepC
    rcases hC_cases C with rfl | rfl <;>
      exact hsepC ((isVertexConnected_iff.mp (by assumption)).2 hcardC)
  have hblk_cases : ∀ D, twoK4GluedK2.IsCleavageBlock 2 D → D = S₁ ∨ D = S₂ := by
    intro D hD
    obtain ⟨C, ⟨hDC, hpre⟩, _⟩ :=
      hasCleavageProperty_twoK4GluedK2.existsUnique_cleavagePart_of_isCleavageBlock
        hX₀_sep hX₀_card hD
    rcases hC_cases C with rfl | rfl
    · exact Or.inl (by rw [← subtype_val_image_preimage hDC, (huniv₁ _).mp hpre,
        Set.image_univ, Subtype.range_coe, hP₁])
    · exact Or.inr (by rw [← subtype_val_image_preimage hDC, (huniv₂ _).mp hpre,
        Set.image_univ, Subtype.range_coe, hP₂])
  have hS_ne : S₁ ≠ S₂ := fun h ↦ by
    have h2 : (2 : Fin 6) ∈ S₂ := h ▸ (by decide : (2 : Fin 6) ∈ S₁); revert h2; decide
  classical
  let eSep : {X : Set (Fin 6) // twoK4GluedK2.IsSeparator X ∧ X.encard = (2 : ℕ)} ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨X₀, hX₀_sep, hX₀_card⟩
      left_inv := fun X ↦ Subtype.ext (hsep_uniq X.1 X.2).symm, right_inv := fun _ ↦ rfl }
  let eBlk : {D : Set (Fin 6) // twoK4GluedK2.IsCleavageBlock 2 D} ≃ Bool :=
    { toFun := fun D ↦ decide (D.1 = S₁)
      invFun := fun b ↦ if b then ⟨S₁, hblk₁⟩ else ⟨S₂, hblk₂⟩
      left_inv := fun D ↦ by
        rcases hblk_cases D.1 D.2 with h | h
        · simp only [h, decide_true, ↓reduceIte]; exact Subtype.ext h.symm
        · have hn : D.1 ≠ S₁ := h ▸ hS_ne.symm
          simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact Subtype.ext h.symm
      right_inv := fun b ↦ by cases b <;> simp [hS_ne.symm] }
  rw [CleavageTreeVertex, Nat.card_sum, Nat.card_congr eBlk, Nat.card_congr eSep,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_unit]

end Witnesses

end SimpleGraph
