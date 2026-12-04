/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Extension.ForestPoset
public import PaperLib.Order.WellQuasiOrder.Kruskal
public import Mathlib.Order.LatticeIntervals
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Order.Atoms.Finite

/-!
# Kruskal Embeddings for Finite Rooted Tree Posets and Pointed Tree-Like Preorders

This module transfers Kruskal's Tree Theorem from ordered syntax trees (`Order.RoseTree`) to
abstract finite rooted tree posets (`PartialOrder P`, `OrderBot P`, `Finite P`,
`Order.IsForestPoset P`) and finite pointed tree-like preorders (`Preorder W`, `Finite W`,
`Order.IsForestPoset W` with a least root `w₀`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Immediate-cover upper cones, cardinality decrease, and antisymmetrization**: hereditary forest
   structure on principal upper cones `Set.Ici u` (`Order.IsForestPoset.Ici`), uniqueness and
   pairwise disjointness of upper cones over immediate covers `a ⋖ u`
   (`Order.IsForestPoset.eq_of_covBy_of_le`, `Order.IsForestPoset.disjoint_Ici_of_covBy`,
   `Order.IsForestPoset.pairwiseDisjoint_Ici_covBy`), unique immediate-cover ancestors and
   non-bottom cone partition in finite forest posets
   (`Order.IsForestPoset.existsUnique_covBy_le_of_lt`, `Order.IsForestPoset.botCover`,
   `Order.IsForestPoset.setOf_ne_bot_eq_biUnion_Ici`), strict cardinality decrease on proper upper
   cones (`Order.natCard_Ici_lt_of_bot_lt`, `Order.card_Ici_lt_of_bot_lt`), and equivalence of
   `Order.IsForestPoset` with the `Antisymmetrization` quotient on preorders
   (`Order.isForestPoset_antisymmetrization_iff`, `Order.antisymmetrizationOrderBot`).
2. **Cardinality-fueled rose-tree encoding and cone-glued order embeddings**: canonical
   immediate-cover enumeration (`Order.botCoversEquiv`), fueled and canonical rose-tree encodings
   (`Order.treePosetToRoseTreeAux`, `Order.treePosetToRoseTree`) with fuel stabilization and
   recursive unfolding (`Order.treePosetToRoseTreeAux_eq_of_natCard_le`,
   `Order.treePosetToRoseTree_eq_node`), and root-preserving cone-glued maps and order embeddings
   (`Order.coneGlueMap`, `Order.coneGlueOrderEmbedding`).
3. **Order-embedding reconstruction and Kruskal's theorem for finite rooted tree posets**:
   order-embedding reconstruction from `Order.RootTreeEmbed` and `Order.TreeEmbed`
   (`Order.exists_root_orderEmbedding_of_rootTreeEmbed`,
   `Order.exists_orderEmbedding_of_treeEmbed`) and Kruskal's WQO theorem for sequences of labeled
   finite rooted tree posets (`Order.exists_orderEmbedding_bot_of_isForestPoset`,
   `Order.exists_orderEmbedding_bot_le_of_isForestPoset`,
   `Order.exists_orderEmbedding_bot_eq_of_isForestPoset`).
4. **Pointed tree-like preorder Kruskal theorem and `[Nontrivial]` witnesses**: root-preserving
   order-embedding extraction for infinite sequences of labeled finite pointed forest preorders
   (`Order.exists_root_orderEmbedding_of_isForestPoset`,
   `Order.exists_root_orderEmbedding_le_of_isForestPoset`,
   `Order.exists_root_orderEmbedding_eq_of_isForestPoset`) via antisymmetrization and injective word
   domination on punctured equivalence-class fibers, together with `[Nontrivial]` witnesses.

## Main definitions

- `Order.IsForestPoset.botCover`: canonical immediate cover of `⊥` below a non-bottom element in a
  finite rooted tree poset.
- `Order.antisymmetrizationOrderBot`: `OrderBot` structure on `Antisymmetrization W (· ≤ ·)`
  induced by a least root `w₀ : W`.
- `Order.botCoversEquiv`: canonical finite enumeration of immediate covers of `⊥`.
- `Order.treePosetToRoseTreeAux`, `Order.treePosetToRoseTree`: cardinality-fueled and canonical
  rose-tree encodings of labeled finite rooted posets.
- `Order.coneGlueMap`, `Order.coneGlueOrderEmbedding`: root-preserving cone-glued map and order
  embedding assembled from an injection on immediate covers of `⊥` and upper-cone order embeddings.

## Main results

- `Order.IsForestPoset.Ici`, `Order.IsForestPoset.pairwiseDisjoint_Ici_covBy`,
  `Order.IsForestPoset.existsUnique_covBy_le_of_lt`,
  `Order.IsForestPoset.setOf_ne_bot_eq_biUnion_Ici`, `Order.natCard_Ici_lt_of_bot_lt`,
  `Order.isForestPoset_antisymmetrization_iff`, `Order.toAntisymmetrization_le_of_forall_le`:
  upper-cone decomposition, strict cardinality decrease, and antisymmetrization of forest
  preorders.
- `Order.treePosetToRoseTreeAux_eq_of_natCard_le`, `Order.treePosetToRoseTree_eq_node`,
  `Order.coneGlueMap_le_iff`: fuel stabilization, recursive unfolding, and cone-gluing order
  embedding characterization.
- `Order.exists_root_orderEmbedding_of_rootTreeEmbed`, `Order.exists_orderEmbedding_of_treeEmbed`:
  order-embedding reconstruction from rose-tree embeddings.
- `Order.exists_orderEmbedding_bot_of_isForestPoset`,
  `Order.exists_orderEmbedding_bot_le_of_isForestPoset`,
  `Order.exists_orderEmbedding_bot_eq_of_isForestPoset`: Kruskal's WQO theorem for finite rooted
  tree posets.
- `Order.exists_root_orderEmbedding_of_isForestPoset`,
  `Order.exists_root_orderEmbedding_le_of_isForestPoset`,
  `Order.exists_root_orderEmbedding_eq_of_isForestPoset`: Kruskal's WQO theorem for finite pointed
  tree-like preorders.

## References

- Joseph B. Kruskal, *Well-Quasi-Ordering, The Tree Theorem, and Vazsonyi's Conjecture*,
  Transactions of the American Mathematical Society 95 (1960), 210–225,
  `doi:10.1090/s0002-9947-1960-0111704-1`.
- Richard Laver, *Well-quasi-orderings and sets of finite sequences*, Mathematical Proceedings of
  the Cambridge Philosophical Society 79 (1976), 1–10,
  `doi:10.1017/s030500410005204x`.
-/

public section

namespace Order

section CoversAndAntisymmetrization

/-- In any forest preorder `P`, every principal upper cone `Set.Ici u` (`{x : P // u ≤ x}`, which
carries `OrderBot` with least element `⟨u, le_rfl⟩`) inherits `Order.IsForestPoset`. -/
theorem IsForestPoset.Ici {P : Type*} [Preorder P] (hP : IsForestPoset P) (u : P) :
    IsForestPoset (Set.Ici u) :=
  hP.subtype _

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- In a forest poset `P`, if `a ⋖ u` and `a ⋖ v` are immediate covers of `a` sharing a common
upper bound `z` (`u ≤ z` and `v ≤ z`), then `u = v`. -/
theorem IsForestPoset.eq_of_covBy_of_le (hP : IsForestPoset P) {a u v z : P}
    (hu : a ⋖ u) (hv : a ⋖ v) (huz : u ≤ z) (hvz : v ≤ z) : u = v := by
  rw [isForestPoset_iff] at hP
  rcases hP huz hvz with huv | hvu
  · exact huv.eq_of_not_lt fun hlt ↦ hv.2 hu.lt hlt
  · exact (hvu.eq_of_not_lt fun hlt ↦ hu.2 hv.lt hlt).symm

/-- In a forest poset `P`, if `a ⋖ u` and `a ⋖ v` have intersecting principal upper cones
(`(Set.Ici u ∩ Set.Ici v).Nonempty`), then `u = v`. -/
theorem IsForestPoset.eq_of_covBy_of_nonempty_Ici_inter (hP : IsForestPoset P) {a u v : P}
    (hu : a ⋖ u) (hv : a ⋖ v) (hne : (Set.Ici u ∩ Set.Ici v).Nonempty) : u = v := by
  rcases hne with ⟨z, huz, hvz⟩
  exact hP.eq_of_covBy_of_le hu hv huz hvz

/-- Distinct immediate covers `a ⋖ u` and `a ⋖ v` (`u ≠ v`) in a forest poset `P` have disjoint
principal upper cones `Set.Ici u` and `Set.Ici v`. -/
theorem IsForestPoset.disjoint_Ici_of_covBy (hP : IsForestPoset P) {a u v : P}
    (hu : a ⋖ u) (hv : a ⋖ v) (huv : u ≠ v) : Disjoint (Set.Ici u) (Set.Ici v) :=
  Set.disjoint_left.mpr fun _ huz hvz ↦ huv (hP.eq_of_covBy_of_le hu hv huz hvz)

/-- In a forest poset `P`, the principal upper cones `Set.Ici u` indexed by immediate covers
`u ∈ {u : P | a ⋖ u}` are pairwise disjoint. -/
theorem IsForestPoset.pairwiseDisjoint_Ici_covBy (hP : IsForestPoset P) (a : P) :
    {u : P | a ⋖ u}.PairwiseDisjoint Set.Ici :=
  fun _ hu _ hv huv ↦ hP.disjoint_Ici_of_covBy hu hv huv

end PartialOrder

section FiniteForestPoset

variable {P : Type*} [PartialOrder P] [Finite P]

/-- In a finite forest poset `P`, for every `a < x` there exists a unique immediate cover `u` of
`a` satisfying `a ⋖ u` and `u ≤ x`. -/
theorem IsForestPoset.existsUnique_covBy_le_of_lt (hP : IsForestPoset P) {a x : P} (hax : a < x) :
    ∃! u : P, a ⋖ u ∧ u ≤ x := by
  obtain ⟨u, hu_cov, hux⟩ := exists_covBy_le_of_lt hax
  exact ⟨u, ⟨hu_cov, hux⟩, fun v ⟨hv_cov, hvx⟩ ↦ hP.eq_of_covBy_of_le hv_cov hu_cov hvx hux⟩

end FiniteForestPoset

section FiniteRootedTreePoset

variable {P : Type*} [PartialOrder P] [OrderBot P] [Finite P]

/-- In a finite rooted tree poset `P`, every non-bottom element `x ≠ ⊥` lies above a unique
immediate cover `⊥ ⋖ u`. -/
theorem IsForestPoset.existsUnique_bot_covBy_le (hP : IsForestPoset P) {x : P} (hx : x ≠ ⊥) :
    ∃! u : P, ⊥ ⋖ u ∧ u ≤ x :=
  hP.existsUnique_covBy_le_of_lt (bot_lt_iff_ne_bot.mpr hx)

/-- Canonical immediate cover of `⊥` lying below a non-bottom element `x ≠ ⊥` in a finite rooted
tree poset `P`. -/
@[expose]
noncomputable def IsForestPoset.botCover (hP : IsForestPoset P) {x : P} (hx : x ≠ ⊥) :
    {u : P // ⊥ ⋖ u} :=
  ⟨(hP.existsUnique_bot_covBy_le hx).choose, (hP.existsUnique_bot_covBy_le hx).choose_spec.1.1⟩

/-- Definitional unfolding of `Order.IsForestPoset.botCover`. -/
theorem IsForestPoset.botCover_def (hP : IsForestPoset P) {x : P} (hx : x ≠ ⊥) :
    hP.botCover hx =
      ⟨(hP.existsUnique_bot_covBy_le hx).choose,
        (hP.existsUnique_bot_covBy_le hx).choose_spec.1.1⟩ :=
  rfl

/-- `IsForestPoset.botCover` is an immediate cover of `⊥`. -/
theorem IsForestPoset.botCover_covBy (hP : IsForestPoset P) {x : P} (hx : x ≠ ⊥) :
    ⊥ ⋖ (hP.botCover hx : P) :=
  (hP.botCover hx).2

/-- `IsForestPoset.botCover hx` lies below `x`. -/
theorem IsForestPoset.botCover_le (hP : IsForestPoset P) {x : P} (hx : x ≠ ⊥) :
    (hP.botCover hx : P) ≤ x :=
  (hP.existsUnique_bot_covBy_le hx).choose_spec.1.2

/-- Any immediate cover `u : {u : P // ⊥ ⋖ u}` satisfying `u.1 ≤ x` equals `hP.botCover hx`. -/
theorem IsForestPoset.botCover_eq_of_covBy_le (hP : IsForestPoset P) {x : P} (hx : x ≠ ⊥)
    {u : {u : P // ⊥ ⋖ u}} (hux : (u : P) ≤ x) : hP.botCover hx = u :=
  Subtype.ext ((hP.existsUnique_bot_covBy_le hx).choose_spec.2 u.1 ⟨u.2, hux⟩).symm

/-- Evaluating `Order.IsForestPoset.botCover` at an immediate cover `u` of `⊥` returns `u`. -/
@[simp, grind =]
theorem IsForestPoset.botCover_coe (hP : IsForestPoset P) (u : {u : P // ⊥ ⋖ u})
    (hu : (u : P) ≠ ⊥) : hP.botCover hu = u :=
  hP.botCover_eq_of_covBy_le hu le_rfl

/-- Comparable non-bottom elements `x ≤ y` in a finite rooted tree poset share the same immediate
cover of `⊥`. -/
theorem IsForestPoset.botCover_eq_of_le (hP : IsForestPoset P) {x y : P} (hx : x ≠ ⊥) (hy : y ≠ ⊥)
    (hxy : x ≤ y) : hP.botCover hx = hP.botCover hy :=
  (hP.botCover_eq_of_covBy_le hy ((hP.botCover_le hx).trans hxy)).symm

/-- In a finite rooted tree poset `P`, `{x : P | x ≠ ⊥}` equals the union of the pairwise disjoint
principal upper cones `Set.Ici u` over immediate covers `⊥ ⋖ u`. -/
theorem IsForestPoset.setOf_ne_bot_eq_biUnion_Ici (hP : IsForestPoset P) :
    {x : P | x ≠ ⊥} = ⋃ (u : P) (_ : ⊥ ⋖ u), Set.Ici u := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ici]
  exact ⟨fun hx ↦ ⟨(hP.botCover hx).1, (hP.botCover hx).2, hP.botCover_le hx⟩,
    fun ⟨_, hu, hux⟩ ↦ (hu.lt.trans_le hux).ne'⟩

end FiniteRootedTreePoset

/-- In any finite preordered type `P` with a least element `⊥`, every element `u` strictly above
`⊥` has strictly smaller `Nat.card` on its principal upper cone `Set.Ici u` than `P`. -/
theorem natCard_Ici_lt_of_bot_lt {P : Type*} [Preorder P] [OrderBot P] [Finite P] {u : P}
    (hu : ⊥ < u) : Nat.card (Set.Ici u) < Nat.card P :=
  Finite.card_subtype_lt (x := (⊥ : P)) (not_le_of_gt hu)

/-- `Fintype.card` form of strict cardinality decrease on `Set.Ici u` for `⊥ < u`. -/
theorem card_Ici_lt_of_bot_lt {P : Type*} [Preorder P] [OrderBot P] [Fintype P] {u : P}
    [Fintype (Set.Ici u)] (hu : ⊥ < u) : Fintype.card (Set.Ici u) < Fintype.card P :=
  Fintype.card_subtype_lt (x := (⊥ : P)) (not_le_of_gt hu)

section Antisymmetrization

variable {W : Type*} [Preorder W]

/-- The antisymmetrization partial order `Antisymmetrization W (· ≤ ·)` of a preorder `W` is a
forest poset if and only if `W` is a forest preorder. -/
@[simp]
theorem isForestPoset_antisymmetrization_iff :
    IsForestPoset (Antisymmetrization W (· ≤ ·)) ↔ IsForestPoset W :=
  ⟨fun h _ _ _ hxy hx'y ↦ by
      simpa only [toAntisymmetrization_le_toAntisymmetrization_iff] using
        isForestPoset_iff.mp h (toAntisymmetrization_le_toAntisymmetrization_iff.mpr hxy)
          (toAntisymmetrization_le_toAntisymmetrization_iff.mpr hx'y),
    (OrderEmbedding.ofAntisymmetrization W).isForestPoset⟩

/-- If `W` is a forest preorder, its antisymmetrization `Antisymmetrization W (· ≤ ·)` is a forest
poset. -/
theorem IsForestPoset.antisymmetrization (hW : IsForestPoset W) :
    IsForestPoset (Antisymmetrization W (· ≤ ·)) :=
  isForestPoset_antisymmetrization_iff.mpr hW

/-- If `w₀ : W` lies below every element of a preorder `W`, then its image
`toAntisymmetrization (· ≤ ·) w₀` lies below every element of `Antisymmetrization W (· ≤ ·)`. -/
theorem toAntisymmetrization_le_of_forall_le {w₀ : W} (hw₀ : ∀ x : W, w₀ ≤ x)
    (q : Antisymmetrization W (· ≤ ·)) : toAntisymmetrization (· ≤ ·) w₀ ≤ q :=
  Antisymmetrization.ind (· ≤ ·)
    (fun x ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mpr (hw₀ x)) q

/-- `OrderBot` structure on `Antisymmetrization W (· ≤ ·)` induced by a root `w₀ : W` satisfying
`∀ x : W, w₀ ≤ x`, with least element `toAntisymmetrization (· ≤ ·) w₀`. -/
@[expose, instance_reducible]
def antisymmetrizationOrderBot {w₀ : W} (hw₀ : ∀ x : W, w₀ ≤ x) :
    OrderBot (Antisymmetrization W (· ≤ ·)) where
  bot := toAntisymmetrization (· ≤ ·) w₀
  bot_le := toAntisymmetrization_le_of_forall_le hw₀

/-- Definitional unfolding of `Order.antisymmetrizationOrderBot`. -/
theorem antisymmetrizationOrderBot_def {w₀ : W} (hw₀ : ∀ x : W, w₀ ≤ x) :
    antisymmetrizationOrderBot hw₀ =
      { bot := toAntisymmetrization (· ≤ ·) w₀
        bot_le := toAntisymmetrization_le_of_forall_le hw₀ } :=
  rfl

/-- The bottom element of `Order.antisymmetrizationOrderBot hw₀` is
`toAntisymmetrization (· ≤ ·) w₀`. -/
theorem antisymmetrizationOrderBot_bot {w₀ : W} (hw₀ : ∀ x : W, w₀ ≤ x) :
    @Bot.bot _ (antisymmetrizationOrderBot hw₀).toBot = toAntisymmetrization (· ≤ ·) w₀ :=
  rfl

end Antisymmetrization

end CoversAndAntisymmetrization

section EncodingAndConeGluing

universe u v w

/-- Canonical equivalence `Fin (Nat.card {u : P // ⊥ ⋖ u}) ≃ {u : P // ⊥ ⋖ u}` enumerating the
immediate covers of `⊥` in a finite rooted poset `P`. -/
@[expose]
noncomputable def botCoversEquiv (P : Type u) [PartialOrder P] [OrderBot P] [Finite P] :
    Fin (Nat.card {u : P // ⊥ ⋖ u}) ≃ {u : P // ⊥ ⋖ u} :=
  (Finite.equivFin {u : P // ⊥ ⋖ u}).symm

/-- Definitional unfolding of `Order.botCoversEquiv`. -/
theorem botCoversEquiv_def (P : Type u) [PartialOrder P] [OrderBot P] [Finite P] :
    botCoversEquiv P = (Finite.equivFin {u : P // ⊥ ⋖ u}).symm :=
  rfl

/-- Cardinality-fueled rose-tree encoding `τ_k(P, L)` of a finite rooted poset `P` with node
labeling `L : P → A`. -/
@[expose]
noncomputable def treePosetToRoseTreeAux {A : Type w} :
    ℕ → ∀ {P : Type u} [PartialOrder P] [OrderBot P] [Finite P], (P → A) → RoseTree A
  | 0, _, _, _, _, L => .node (L ⊥) []
  | k + 1, P, _, _, _, L =>
    .node (L ⊥) (List.ofFn fun i ↦
      treePosetToRoseTreeAux k (fun x : Set.Ici (botCoversEquiv P i).1 ↦ L x.1))

/-- Definitional unfolding of `Order.treePosetToRoseTreeAux`. -/
theorem treePosetToRoseTreeAux_def {P : Type u} {A : Type w} [PartialOrder P] [OrderBot P]
    [Finite P] (k : ℕ) (L : P → A) :
    treePosetToRoseTreeAux k L =
      match k with
      | 0 => .node (L ⊥) []
      | k' + 1 =>
        .node (L ⊥) (List.ofFn fun i ↦
          treePosetToRoseTreeAux k' (fun x : Set.Ici (botCoversEquiv P i).1 ↦ L x.1)) := by
  cases k <;> rfl

/-- Zero-fuel evaluation of `Order.treePosetToRoseTreeAux`. -/
@[simp, grind =]
theorem treePosetToRoseTreeAux_zero {P : Type u} {A : Type w} [PartialOrder P] [OrderBot P]
    [Finite P] (L : P → A) : treePosetToRoseTreeAux 0 L = .node (L ⊥) [] :=
  rfl

/-- Successor-fuel evaluation of `Order.treePosetToRoseTreeAux`. -/
@[simp, grind =]
theorem treePosetToRoseTreeAux_succ {P : Type u} {A : Type w} [PartialOrder P] [OrderBot P]
    [Finite P] (k : ℕ) (L : P → A) :
    treePosetToRoseTreeAux (k + 1) L =
      .node (L ⊥) (List.ofFn fun i ↦
        treePosetToRoseTreeAux k (fun x : Set.Ici (botCoversEquiv P i).1 ↦ L x.1)) :=
  rfl

/-- Root label of `Order.treePosetToRoseTreeAux k L` equals `L ⊥`. -/
@[simp, grind =]
theorem label_treePosetToRoseTreeAux {P : Type u} {A : Type w} [PartialOrder P] [OrderBot P]
    [Finite P] (k : ℕ) (L : P → A) : (treePosetToRoseTreeAux k L).label = L ⊥ := by
  cases k <;> rfl

/-- Canonical rose-tree encoding `τ(P, L) := τ_{|P|}(P, L)` of a finite rooted poset `P` with node
labeling `L : P → A`. -/
@[expose]
noncomputable def treePosetToRoseTree {P : Type u} {A : Type w} [PartialOrder P] [OrderBot P]
    [Finite P] (L : P → A) : RoseTree A :=
  treePosetToRoseTreeAux (Nat.card P) L

/-- Definitional unfolding of `Order.treePosetToRoseTree`. -/
theorem treePosetToRoseTree_def {P : Type u} {A : Type w} [PartialOrder P] [OrderBot P] [Finite P]
    (L : P → A) : treePosetToRoseTree L = treePosetToRoseTreeAux (Nat.card P) L :=
  rfl

/-- Root label of `Order.treePosetToRoseTree L` equals `L ⊥`. -/
@[simp, grind =]
theorem label_treePosetToRoseTree {P : Type u} {A : Type w} [PartialOrder P] [OrderBot P]
    [Finite P] (L : P → A) : (treePosetToRoseTree L).label = L ⊥ :=
  label_treePosetToRoseTreeAux (Nat.card P) L

/-- Fuel stabilization for `Order.treePosetToRoseTreeAux`: once `Nat.card P ≤ k₁` and
`Nat.card P ≤ k₂`, the fueled encodings at `k₁` and `k₂` coincide. -/
theorem treePosetToRoseTreeAux_eq_of_natCard_le {P : Type u} {A : Type w} [PartialOrder P]
    [OrderBot P] [Finite P] {k₁ k₂ : ℕ} (hk₁ : Nat.card P ≤ k₁) (hk₂ : Nat.card P ≤ k₂)
    (L : P → A) : treePosetToRoseTreeAux k₁ L = treePosetToRoseTreeAux k₂ L := by
  induction k₁ generalizing P k₂ with
  | zero =>
    have hpos : 0 < Nat.card P := Finite.card_pos
    omega
  | succ k₁ ih =>
    have hpos : 0 < Nat.card P := Finite.card_pos
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [treePosetToRoseTreeAux_succ]
      refine congrArg (RoseTree.node (L ⊥)) (congrArg List.ofFn (funext fun i ↦ ?_))
      have hlt : Nat.card (Set.Ici (botCoversEquiv P i).1) < Nat.card P :=
        natCard_Ici_lt_of_bot_lt (botCoversEquiv P i).2.lt
      exact ih (by omega) (by omega) _

/-- Whenever `Nat.card P ≤ k`, `Order.treePosetToRoseTreeAux k L` equals the canonical encoding
`Order.treePosetToRoseTree L`. -/
theorem treePosetToRoseTreeAux_eq_treePosetToRoseTree {P : Type u} {A : Type w} [PartialOrder P]
    [OrderBot P] [Finite P] {k : ℕ} (hk : Nat.card P ≤ k) (L : P → A) :
    treePosetToRoseTreeAux k L = treePosetToRoseTree L :=
  treePosetToRoseTreeAux_eq_of_natCard_le hk le_rfl L

/-- Unfolding identity for `Order.treePosetToRoseTree` into root label `L ⊥` and immediate-cover
upper-cone subtrees. -/
theorem treePosetToRoseTree_eq_node {P : Type u} {A : Type w} [PartialOrder P] [OrderBot P]
    [Finite P] (L : P → A) :
    treePosetToRoseTree L =
      .node (L ⊥) (List.ofFn fun i ↦
        treePosetToRoseTree (fun x : Set.Ici (botCoversEquiv P i).1 ↦ L x.1)) := by
  rw [← treePosetToRoseTreeAux_eq_treePosetToRoseTree (Nat.le_succ (Nat.card P)) L,
    treePosetToRoseTreeAux_succ]
  refine congrArg (RoseTree.node (L ⊥)) (congrArg List.ofFn (funext fun i ↦ ?_))
  have hlt : Nat.card (Set.Ici (botCoversEquiv P i).1) < Nat.card P :=
    natCard_Ici_lt_of_bot_lt (botCoversEquiv P i).2.lt
  exact treePosetToRoseTreeAux_eq_treePosetToRoseTree hlt.le _

/-- Immediate child subtrees of `Order.treePosetToRoseTree L` are the canonical encodings of the
immediate-cover principal upper cones. -/
@[simp, grind =]
theorem children_treePosetToRoseTree {P : Type u} {A : Type w} [PartialOrder P] [OrderBot P]
    [Finite P] (L : P → A) :
    (treePosetToRoseTree L).children =
      List.ofFn fun i ↦ treePosetToRoseTree (fun x : Set.Ici (botCoversEquiv P i).1 ↦ L x.1) := by
  rw [treePosetToRoseTree_eq_node, RoseTree.children_node]

section ConeGluing

variable {P₁ : Type u} {P₂ : Type v} [PartialOrder P₁] [OrderBot P₁] [Finite P₁]
  [PartialOrder P₂] [OrderBot P₂]

/-- Root-preserving cone-glued map `P₁ → P₂` sending `⊥ ↦ ⊥` and dispatching each `x ≠ ⊥` along
the family `e` of upper-cone order embeddings indexed by an injection `ι` on immediate covers of
`⊥`. -/
@[expose]
noncomputable def coneGlueMap (hP₁ : IsForestPoset P₁)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) (x : P₁) : P₂ :=
  @dite P₂ (x = ⊥) (Classical.propDecidable _) (fun _ ↦ ⊥)
    (fun hx ↦ (e (hP₁.botCover hx) ⟨x, hP₁.botCover_le hx⟩).1)

/-- Definitional unfolding of `Order.coneGlueMap`. -/
theorem coneGlueMap_def (hP₁ : IsForestPoset P₁)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) (x : P₁) :
    coneGlueMap hP₁ ι e x =
      @dite P₂ (x = ⊥) (Classical.propDecidable _) (fun _ ↦ ⊥)
        (fun hx ↦ (e (hP₁.botCover hx) ⟨x, hP₁.botCover_le hx⟩).1) :=
  rfl

/-- `Order.coneGlueMap` sends `⊥` to `⊥`. -/
@[simp, grind =]
theorem coneGlueMap_bot (hP₁ : IsForestPoset P₁)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) :
    coneGlueMap hP₁ ι e ⊥ = ⊥ :=
  dite_eq_left rfl

/-- Evaluation of `Order.coneGlueMap` at a non-bottom element `x ≠ ⊥`. -/
theorem coneGlueMap_of_ne_bot (hP₁ : IsForestPoset P₁)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) {x : P₁} (hx : x ≠ ⊥) :
    coneGlueMap hP₁ ι e x = (e (hP₁.botCover hx) ⟨x, hP₁.botCover_le hx⟩).1 :=
  dite_eq_right hx

/-- Evaluation of `Order.coneGlueMap` on any element `x` above an immediate cover `⊥ ⋖ u`. -/
theorem coneGlueMap_of_covBy_le (hP₁ : IsForestPoset P₁)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1)
    (u : {u : P₁ // ⊥ ⋖ u}) {x : P₁} (hux : u.1 ≤ x) :
    coneGlueMap hP₁ ι e x = (e u ⟨x, hux⟩).1 := by
  have hx : x ≠ ⊥ := (u.2.lt.trans_le hux).ne'
  rw [coneGlueMap_of_ne_bot hP₁ ι e hx]
  have hcongr {v w : {u : P₁ // ⊥ ⋖ u}} (hvw : v = w) (hv : v.1 ≤ x) (hw : w.1 ≤ x) :
      (e v ⟨x, hv⟩).1 = (e w ⟨x, hw⟩).1 := by
    subst hvw
    rfl
  exact hcongr (hP₁.botCover_eq_of_covBy_le hx hux) (hP₁.botCover_le hx) hux

/-- Restriction of `Order.coneGlueMap` to the upper cone `Set.Ici u.1` coincides with `e u`. -/
@[simp, grind =]
theorem coneGlueMap_coe_Ici (hP₁ : IsForestPoset P₁)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1)
    (u : {u : P₁ // ⊥ ⋖ u}) (y : Set.Ici u.1) : coneGlueMap hP₁ ι e y.1 = (e u y).1 :=
  coneGlueMap_of_covBy_le hP₁ ι e u y.2

/-- Order-embedding equivalence for `Order.coneGlueMap` when the target `P₂` is a forest poset. -/
theorem coneGlueMap_le_iff (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) {x y : P₁} :
    coneGlueMap hP₁ ι e x ≤ coneGlueMap hP₁ ι e y ↔ x ≤ y := by
  by_cases hx : x = ⊥
  · subst hx
    simp only [coneGlueMap_bot, bot_le]
  · by_cases hy : y = ⊥
    · subst hy
      simp only [coneGlueMap_bot, le_bot_iff]
      refine ⟨fun hbot ↦ False.elim ?_, fun h ↦ (hx h).elim⟩
      have hcov : ⊥ ⋖ (ι (hP₁.botCover hx)).1 := (ι (hP₁.botCover hx)).2
      have hle : (ι (hP₁.botCover hx)).1 ≤ coneGlueMap hP₁ ι e x := by
        rw [coneGlueMap_of_ne_bot hP₁ ι e hx]
        exact (e (hP₁.botCover hx) ⟨x, hP₁.botCover_le hx⟩).2
      exact (hcov.lt.trans_le (hle.trans hbot.le)).ne rfl
    · obtain ⟨u, hux⟩ : ∃ u : {u : P₁ // ⊥ ⋖ u}, u.1 ≤ x :=
        ⟨hP₁.botCover hx, hP₁.botCover_le hx⟩
      obtain ⟨v, hvy⟩ : ∃ v : {u : P₁ // ⊥ ⋖ u}, v.1 ≤ y :=
        ⟨hP₁.botCover hy, hP₁.botCover_le hy⟩
      rw [coneGlueMap_of_covBy_le hP₁ ι e u hux, coneGlueMap_of_covBy_le hP₁ ι e v hvy]
      constructor
      · intro hle
        have hiu : (ι u).1 ≤ (e v ⟨y, hvy⟩).1 := (e u ⟨x, hux⟩).2.trans hle
        have hiv : (ι v).1 ≤ (e v ⟨y, hvy⟩).1 := (e v ⟨y, hvy⟩).2
        have huv : u = v :=
          ι.injective (Subtype.ext (hP₂.eq_of_covBy_of_le (ι u).2 (ι v).2 hiu hiv))
        subst huv
        exact (e u).map_rel_iff.mp hle
      · intro hxy
        have huv : u = v := Subtype.ext (hP₁.eq_of_covBy_of_le u.2 v.2 (hux.trans hxy) hvy)
        subst huv
        exact (e u).map_rel_iff.mpr hxy

/-- Root-preserving cone-glued order embedding `P₁ ↪o P₂` between rooted tree posets assembled
from an injection `ι` on immediate covers of `⊥` and a family `e` of upper-cone order
embeddings. -/
@[expose]
noncomputable def coneGlueOrderEmbedding (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) : P₁ ↪o P₂ :=
  OrderEmbedding.ofMapLEIff (coneGlueMap hP₁ ι e) fun _ _ ↦ coneGlueMap_le_iff hP₁ hP₂ ι e

/-- Definitional unfolding of `Order.coneGlueOrderEmbedding`. -/
theorem coneGlueOrderEmbedding_def (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) :
    coneGlueOrderEmbedding hP₁ hP₂ ι e =
      OrderEmbedding.ofMapLEIff (coneGlueMap hP₁ ι e) fun _ _ ↦ coneGlueMap_le_iff hP₁ hP₂ ι e :=
  rfl

/-- Underlying function of `Order.coneGlueOrderEmbedding` is `Order.coneGlueMap`. -/
theorem coneGlueOrderEmbedding_apply (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) (x : P₁) :
    coneGlueOrderEmbedding hP₁ hP₂ ι e x = coneGlueMap hP₁ ι e x :=
  rfl

/-- `Order.coneGlueOrderEmbedding` sends `⊥` to `⊥`. -/
@[simp, grind =]
theorem coneGlueOrderEmbedding_bot (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) :
    coneGlueOrderEmbedding hP₁ hP₂ ι e ⊥ = ⊥ :=
  coneGlueMap_bot hP₁ ι e

/-- Evaluation of `Order.coneGlueOrderEmbedding` at a non-bottom element `x ≠ ⊥`. -/
theorem coneGlueOrderEmbedding_of_ne_bot (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1) {x : P₁} (hx : x ≠ ⊥) :
    coneGlueOrderEmbedding hP₁ hP₂ ι e x = (e (hP₁.botCover hx) ⟨x, hP₁.botCover_le hx⟩).1 :=
  coneGlueMap_of_ne_bot hP₁ ι e hx

/-- Evaluation of `Order.coneGlueOrderEmbedding` on any element `x` above an immediate cover
`⊥ ⋖ u`. -/
theorem coneGlueOrderEmbedding_of_covBy_le (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1)
    (u : {u : P₁ // ⊥ ⋖ u}) {x : P₁} (hux : u.1 ≤ x) :
    coneGlueOrderEmbedding hP₁ hP₂ ι e x = (e u ⟨x, hux⟩).1 :=
  coneGlueMap_of_covBy_le hP₁ ι e u hux

/-- Restriction of `Order.coneGlueOrderEmbedding` to `Set.Ici u.1` coincides with `e u`. -/
@[simp, grind =]
theorem coneGlueOrderEmbedding_coe_Ici (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂)
    (ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v})
    (e : ∀ u : {u : P₁ // ⊥ ⋖ u}, Set.Ici u.1 ↪o Set.Ici (ι u).1)
    (u : {u : P₁ // ⊥ ⋖ u}) (y : Set.Ici u.1) :
    coneGlueOrderEmbedding hP₁ hP₂ ι e y.1 = (e u y).1 :=
  coneGlueMap_coe_Ici hP₁ ι e u y

end ConeGluing

end EncodingAndConeGluing

section ReconstructionAndKruskal

universe u v w

private theorem reconstruct_aux {A : Type w} {r : A → A → Prop} :
    ∀ (s : ℕ) {P₁ : Type u} [PartialOrder P₁] [OrderBot P₁] [Finite P₁]
      {P₂ : Type v} [PartialOrder P₂] [OrderBot P₂] [Finite P₂],
      IsForestPoset P₁ → IsForestPoset P₂ →
      ∀ (L₁ : P₁ → A) (L₂ : P₂ → A), Nat.card P₁ + Nat.card P₂ = s →
        (RootTreeEmbed r (treePosetToRoseTree L₁) (treePosetToRoseTree L₂) →
          ∃ e : P₁ ↪o P₂, e ⊥ = ⊥ ∧ ∀ x : P₁, r (L₁ x) (L₂ (e x))) ∧
        (TreeEmbed r (treePosetToRoseTree L₁) (treePosetToRoseTree L₂) →
          ∃ e : P₁ ↪o P₂, ∀ x : P₁, r (L₁ x) (L₂ (e x))) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro P₁ _ _ _ P₂ _ _ _ hP₁ hP₂ L₁ L₂ hs
    have hroot_case : RootTreeEmbed r (treePosetToRoseTree L₁) (treePosetToRoseTree L₂) →
        ∃ e : P₁ ↪o P₂, e ⊥ = ⊥ ∧ ∀ x : P₁, r (L₁ x) (L₂ (e x)) := by
      intro hroot
      rw [rootTreeEmbed_iff, label_treePosetToRoseTree, label_treePosetToRoseTree,
        children_treePosetToRoseTree, children_treePosetToRoseTree] at hroot
      rcases hroot with ⟨hlbl, hcs⟩
      obtain ⟨f, hf⟩ := injectiveWordDom_ofFn_iff.mp hcs.injectiveWordDom
      let ι : {u : P₁ // ⊥ ⋖ u} ↪ {v : P₂ // ⊥ ⋖ v} :=
        (botCoversEquiv P₁).symm.toEmbedding.trans (f.trans (botCoversEquiv P₂).toEmbedding)
      have hchild (u : {u : P₁ // ⊥ ⋖ u}) :
          ∃ eu : Set.Ici u.1 ↪o Set.Ici (ι u).1,
            ∀ x : Set.Ici u.1, r (L₁ x.1) (L₂ (eu x).1) := by
        have hlt₁ : Nat.card (Set.Ici u.1) < Nat.card P₁ := natCard_Ici_lt_of_bot_lt u.2.lt
        have hlt₂ : Nat.card (Set.Ici (ι u).1) < Nat.card P₂ :=
          natCard_Ici_lt_of_bot_lt (ι u).2.lt
        have hte : TreeEmbed r
            (treePosetToRoseTree (fun x : Set.Ici u.1 ↦ L₁ x.1))
            (treePosetToRoseTree (fun y : Set.Ici (ι u).1 ↦ L₂ y.1)) := by
          have hi := hf ((botCoversEquiv P₁).symm u)
          rwa [(botCoversEquiv P₁).apply_symm_apply u] at hi
        exact (ih _ (by omega) (hP₁.Ici u.1) (hP₂.Ici (ι u).1) _ _ rfl).2 hte
      choose e he using hchild
      refine ⟨coneGlueOrderEmbedding hP₁ hP₂ ι e, coneGlueOrderEmbedding_bot hP₁ hP₂ ι e,
        fun x ↦ ?_⟩
      by_cases hx : x = ⊥
      · subst hx
        rw [coneGlueOrderEmbedding_bot]
        exact hlbl
      · rw [coneGlueOrderEmbedding_of_ne_bot hP₁ hP₂ ι e hx]
        exact he (hP₁.botCover hx) ⟨x, hP₁.botCover_le hx⟩
    refine ⟨hroot_case, fun htree ↦ ?_⟩
    rw [treeEmbed_iff] at htree
    rcases htree with hroot | ⟨c, hc, htc⟩
    · obtain ⟨e, -, hrel⟩ := hroot_case hroot
      exact ⟨e, hrel⟩
    · rw [children_treePosetToRoseTree, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩
      let v := botCoversEquiv P₂ j
      have hlt₂ : Nat.card (Set.Ici v.1) < Nat.card P₂ := natCard_Ici_lt_of_bot_lt v.2.lt
      obtain ⟨e', he'⟩ :=
        (ih _ (by omega) hP₁ (hP₂.Ici v.1) L₁ (fun y : Set.Ici v.1 ↦ L₂ y.1) rfl).2 htc
      exact ⟨e'.trans (OrderEmbedding.subtype _), fun x ↦ he' x⟩

/-- **Root-Preserving Order-Embedding Reconstruction**: if the canonical rose-tree encoding of a
finite rooted tree poset `(P₁, L₁)` root-embeds under `r` into that of `(P₂, L₂)`, then there
exists a root-preserving order embedding `e : P₁ ↪o P₂` (`e ⊥ = ⊥`) dominating node labels under
`r`. -/
theorem exists_root_orderEmbedding_of_rootTreeEmbed {P₁ : Type u} {P₂ : Type v} {A : Type w}
    {r : A → A → Prop} [PartialOrder P₁] [OrderBot P₁] [Finite P₁] [PartialOrder P₂]
    [OrderBot P₂] [Finite P₂] (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂) {L₁ : P₁ → A}
    {L₂ : P₂ → A} (h : RootTreeEmbed r (treePosetToRoseTree L₁) (treePosetToRoseTree L₂)) :
    ∃ e : P₁ ↪o P₂, e ⊥ = ⊥ ∧ ∀ x : P₁, r (L₁ x) (L₂ (e x)) :=
  (reconstruct_aux (Nat.card P₁ + Nat.card P₂) hP₁ hP₂ L₁ L₂ rfl).1 h

/-- **Order-Embedding Reconstruction**: if the canonical rose-tree encoding of a finite rooted tree
poset `(P₁, L₁)` embeds homeomorphically under `r` into that of `(P₂, L₂)`, then there exists an
order embedding `e : P₁ ↪o P₂` dominating node labels under `r`. -/
theorem exists_orderEmbedding_of_treeEmbed {P₁ : Type u} {P₂ : Type v} {A : Type w}
    {r : A → A → Prop} [PartialOrder P₁] [OrderBot P₁] [Finite P₁] [PartialOrder P₂]
    [OrderBot P₂] [Finite P₂] (hP₁ : IsForestPoset P₁) (hP₂ : IsForestPoset P₂) {L₁ : P₁ → A}
    {L₂ : P₂ → A} (h : TreeEmbed r (treePosetToRoseTree L₁) (treePosetToRoseTree L₂)) :
    ∃ e : P₁ ↪o P₂, ∀ x : P₁, r (L₁ x) (L₂ (e x)) :=
  (reconstruct_aux (Nat.card P₁ + Nat.card P₂) hP₁ hP₂ L₁ L₂ rfl).2 h

/-- **Rooted Tree Poset Kruskal WQO Theorem**: for any well-quasi-ordered binary relation `r` on
`A` and any infinite sequence of finite rooted tree posets `(P n, ≤, ⊥)` with node labelings
`L n : P n → A`, there exist indices `m < n` and a root-preserving order embedding
`e : P m ↪o P n` (`e ⊥ = ⊥`) such that `r (L m x) (L n (e x))` holds for every `x : P m`. -/
theorem exists_orderEmbedding_bot_of_isForestPoset {A : Type w} {r : A → A → Prop}
    (hr : WellQuasiOrdered r) (P : ℕ → Type u) [∀ n, PartialOrder (P n)] [∀ n, OrderBot (P n)]
    [∀ n, Finite (P n)] (hP : ∀ n, IsForestPoset (P n)) (L : ∀ n, P n → A) :
    ∃ m n : ℕ, m < n ∧ ∃ e : P m ↪o P n, e ⊥ = ⊥ ∧ ∀ x : P m, r (L m x) (L n (e x)) := by
  obtain ⟨m, n, hmn, hroot⟩ := hr.rootTreeEmbed fun k ↦ treePosetToRoseTree (L k)
  obtain ⟨e, he_bot, he_rel⟩ := exists_root_orderEmbedding_of_rootTreeEmbed (hP m) (hP n) hroot
  exact ⟨m, n, hmn, e, he_bot, he_rel⟩

/-- `WellQuasiOrderedLE` specialization of the **Rooted Tree Poset Kruskal WQO Theorem**: there
exist `m < n` and a root-preserving order embedding `e : P m ↪o P n` (`e ⊥ = ⊥`) such that
`L m x ≤ L n (e x)` for all `x : P m`. -/
theorem exists_orderEmbedding_bot_le_of_isForestPoset {A : Type w} [LE A] [WellQuasiOrderedLE A]
    (P : ℕ → Type u) [∀ n, PartialOrder (P n)] [∀ n, OrderBot (P n)] [∀ n, Finite (P n)]
    (hP : ∀ n, IsForestPoset (P n)) (L : ∀ n, P n → A) :
    ∃ m n : ℕ, m < n ∧ ∃ e : P m ↪o P n, e ⊥ = ⊥ ∧ ∀ x : P m, L m x ≤ L n (e x) :=
  exists_orderEmbedding_bot_of_isForestPoset wellQuasiOrdered_le P hP L

/-- Finite-alphabet specialization of the **Rooted Tree Poset Kruskal WQO Theorem**: when `A` is
finite, there exist `m < n` and a root-preserving order embedding `e : P m ↪o P n` (`e ⊥ = ⊥`)
preserving labels (`L m x = L n (e x)` for all `x : P m`). -/
theorem exists_orderEmbedding_bot_eq_of_isForestPoset {A : Type w} [Finite A]
    (P : ℕ → Type u) [∀ n, PartialOrder (P n)] [∀ n, OrderBot (P n)] [∀ n, Finite (P n)]
    (hP : ∀ n, IsForestPoset (P n)) (L : ∀ n, P n → A) :
    ∃ m n : ℕ, m < n ∧ ∃ e : P m ↪o P n, e ⊥ = ⊥ ∧ ∀ x : P m, L m x = L n (e x) :=
  exists_orderEmbedding_bot_of_isForestPoset (Finite.wellQuasiOrdered (· = ·)) P hP L

end ReconstructionAndKruskal

section PointedTreeLikePreorder

universe u w

/-- **Pointed Tree-Like Preorder Kruskal Theorem**: for any well-quasi-ordered binary relation `r`
on `A` and any infinite sequence of finite pointed forest preorders `(W n, ≤, w₀ n)` (`w₀ n ≤ x`
for all `x : W n`) with node labelings `L n : W n → A`, there exist indices `m < n` and a
root-preserving order embedding `e : W m ↪o W n` (`e (w₀ m) = w₀ n`) such that
`r (L m x) (L n (e x))` holds for all `x : W m`. -/
theorem exists_root_orderEmbedding_of_isForestPoset {A : Type w} {r : A → A → Prop}
    (hr : WellQuasiOrdered r) (W : ℕ → Type u) [∀ n, Preorder (W n)] [∀ n, Finite (W n)]
    (hW : ∀ n, IsForestPoset (W n)) (w₀ : ∀ n, W n) (hw₀ : ∀ n (x : W n), w₀ n ≤ x)
    (L : ∀ n, W n → A) :
    ∃ m n : ℕ, m < n ∧ ∃ e : W m ↪o W n, e (w₀ m) = w₀ n ∧ ∀ x : W m, r (L m x) (L n (e x)) := by
  classical
  -- Step 1: Pass to antisymmetrization quotient trees and encode punctured fibers as label words.
  let Q (n : ℕ) := Antisymmetrization (W n) (· ≤ ·)
  let _ (n : ℕ) : OrderBot (Q n) := antisymmetrizationOrderBot (hw₀ n)
  let _ (n : ℕ) : Finite (Q n) :=
    Finite.of_injective _ (OrderEmbedding.ofAntisymmetrization (W n)).injective
  have hQ (n : ℕ) : IsForestPoset (Q n) := (hW n).antisymmetrization
  let Fiber (n : ℕ) (q : Q n) := {x : W n // toAntisymmetrization (· ≤ ·) x = q ∧ x ≠ w₀ n}
  let enum (n : ℕ) (q : Q n) : Fin (Nat.card (Fiber n q)) ≃ Fiber n q :=
    (Finite.equivFin (Fiber n q)).symm
  let fiberWord (n : ℕ) (q : Q n) : List A := List.ofFn fun i ↦ L n (enum n q i).1
  let Λ := (A × List A) ⊕ List A
  let RΛ : Λ → Λ → Prop :=
    Sum.LiftRel (fun p₁ p₂ ↦ r p₁.1 p₂.1 ∧ InjectiveWordDom r p₁.2 p₂.2) (InjectiveWordDom r)
  have hRΛ : WellQuasiOrdered RΛ :=
    (hr.prod_rel hr.injectiveWordDom).sumLiftRel hr.injectiveWordDom
  let Ltilde (n : ℕ) (q : Q n) : Λ :=
    if q = ⊥ then Sum.inl (L n (w₀ n), fiberWord n q) else Sum.inr (fiberWord n q)
  -- Step 2: Apply the rooted tree poset Kruskal theorem to the quotient trees.
  obtain ⟨m, n, hmn, eQ, heQ_bot, hdom⟩ :=
    exists_orderEmbedding_bot_of_isForestPoset hRΛ Q hQ Ltilde
  have hbot_dom := hdom ⊥
  simp only [Ltilde, heQ_bot, ↓reduceIte] at hbot_dom
  have hr_root : r (L m (w₀ m)) (L n (w₀ n)) := by
    cases hbot_dom with
    | inl h => exact h.1
  -- Step 3: Extract label-dominating injections on every punctured equivalence-class fiber.
  have hfiber (q : Q m) : InjectiveWordDom r (fiberWord m q) (fiberWord n (eQ q)) := by
    by_cases hq : q = ⊥
    · subst hq
      cases hbot_dom with
      | inl h => exact heQ_bot.symm ▸ h.2
    · have heQ_ne : eQ q ≠ ⊥ := fun h ↦ hq (eQ.injective (h.trans heQ_bot.symm))
      have hq_dom := hdom q
      simp only [Ltilde, hq, heQ_ne, ↓reduceIte] at hq_dom
      cases hq_dom with
      | inr h => exact h
  have hfiber_emb (q : Q m) :
      ∃ fq : Fiber m q ↪ Fiber n (eQ q), ∀ z : Fiber m q, r (L m z.1) (L n (fq z).1) := by
    obtain ⟨ι, hι⟩ := injectiveWordDom_ofFn_iff.mp (hfiber q)
    refine ⟨(enum m q).symm.toEmbedding.trans (ι.trans (enum n (eQ q)).toEmbedding), fun z ↦ ?_⟩
    simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
      hι ((enum m q).symm z)
  choose fq hfq using hfiber_emb
  -- Step 4: Lift `eQ` along the root and fiber injections to a root-preserving order embedding.
  let g (x : W m) : W n :=
    if hx : x = w₀ m then w₀ n else (fq (toAntisymmetrization (· ≤ ·) x) ⟨x, rfl, hx⟩).1
  have hg_root : g (w₀ m) = w₀ n := dite_eq_left rfl
  have hg_of_ne {x : W m} {q : Q m} (hxq : toAntisymmetrization (· ≤ ·) x = q) (hx : x ≠ w₀ m) :
      g x = (fq q ⟨x, hxq, hx⟩).1 := by
    subst hxq
    exact dite_eq_right hx
  have hg_quot (x : W m) :
      toAntisymmetrization (· ≤ ·) (g x) = eQ (toAntisymmetrization (· ≤ ·) x) := by
    by_cases hx : x = w₀ m
    · subst hx
      rw [hg_root]
      exact heQ_bot.symm
    · rw [hg_of_ne rfl hx]
      exact (fq _ ⟨x, rfl, hx⟩).2.1
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hq_eq : toAntisymmetrization (· ≤ ·) x = toAntisymmetrization (· ≤ ·) y :=
      eQ.injective (by rw [← hg_quot, ← hg_quot, hxy])
    by_cases hx : x = w₀ m
    · by_cases hy : y = w₀ m
      · exact hx.trans hy.symm
      · rw [hx, hg_root, hg_of_ne rfl hy] at hxy
        exact ((fq _ ⟨y, rfl, hy⟩).2.2 hxy.symm).elim
    · by_cases hy : y = w₀ m
      · rw [hy, hg_root, hg_of_ne rfl hx] at hxy
        exact ((fq _ ⟨x, rfl, hx⟩).2.2 hxy).elim
      · have hgx := hg_of_ne rfl hx
        have hgy := hg_of_ne hq_eq.symm hy
        rw [hgx, hgy] at hxy
        have hsub : (⟨x, rfl, hx⟩ : Fiber m (toAntisymmetrization (· ≤ ·) x)) =
            ⟨y, hq_eq.symm, hy⟩ :=
          (fq _).injective (Subtype.ext hxy)
        exact congrArg Subtype.val hsub
  have hg_le (x y : W m) : g x ≤ g y ↔ x ≤ y := by
    rw [← toAntisymmetrization_le_toAntisymmetrization_iff, hg_quot, hg_quot, eQ.map_rel_iff,
      toAntisymmetrization_le_toAntisymmetrization_iff]
  let e : W m ↪o W n := ⟨⟨g, hg_inj⟩, hg_le _ _⟩
  refine ⟨m, n, hmn, e, hg_root, fun x ↦ ?_⟩
  change r (L m x) (L n (g x))
  by_cases hx : x = w₀ m
  · subst hx
    rw [hg_root]
    exact hr_root
  · rw [hg_of_ne rfl hx]
    exact hfq _ ⟨x, rfl, hx⟩

/-- `WellQuasiOrderedLE` specialization of the **Pointed Tree-Like Preorder Kruskal Theorem**:
there exist `m < n` and a root-preserving order embedding `e : W m ↪o W n` (`e (w₀ m) = w₀ n`)
such that `L m x ≤ L n (e x)` for all `x : W m`. -/
theorem exists_root_orderEmbedding_le_of_isForestPoset {A : Type w} [LE A] [WellQuasiOrderedLE A]
    (W : ℕ → Type u) [∀ n, Preorder (W n)] [∀ n, Finite (W n)] (hW : ∀ n, IsForestPoset (W n))
    (w₀ : ∀ n, W n) (hw₀ : ∀ n (x : W n), w₀ n ≤ x) (L : ∀ n, W n → A) :
    ∃ m n : ℕ, m < n ∧ ∃ e : W m ↪o W n, e (w₀ m) = w₀ n ∧ ∀ x : W m, L m x ≤ L n (e x) :=
  exists_root_orderEmbedding_of_isForestPoset wellQuasiOrdered_le W hW w₀ hw₀ L

/-- Finite-alphabet specialization of the **Pointed Tree-Like Preorder Kruskal Theorem**: when `A`
is finite, there exist `m < n` and a root-preserving order embedding `e : W m ↪o W n`
(`e (w₀ m) = w₀ n`) preserving node labels (`L m x = L n (e x)` for all `x : W m`). -/
theorem exists_root_orderEmbedding_eq_of_isForestPoset {A : Type w} [Finite A]
    (W : ℕ → Type u) [∀ n, Preorder (W n)] [∀ n, Finite (W n)] (hW : ∀ n, IsForestPoset (W n))
    (w₀ : ∀ n, W n) (hw₀ : ∀ n (x : W n), w₀ n ≤ x) (L : ∀ n, W n → A) :
    ∃ m n : ℕ, m < n ∧ ∃ e : W m ↪o W n, e (w₀ m) = w₀ n ∧ ∀ x : W m, L m x = L n (e x) :=
  exists_root_orderEmbedding_of_isForestPoset (Finite.wellQuasiOrdered (· = ·)) W hW w₀ hw₀ L

end PointedTreeLikePreorder

section Witnesses

/-- Non-vacuity witness: there exists a nontrivial finite branching rooted tree poset (`OrderBot`,
`IsForestPoset`, and `¬ IsDualForestPoset`). -/
theorem exists_nontrivial_rooted_isForestPoset :
    ∃ (P : Type) (_ : PartialOrder P) (_ : OrderBot P) (_ : Finite P) (_ : Nontrivial P),
      IsForestPoset P ∧ ¬ IsDualForestPoset P :=
  ⟨Bool ⊕ₗ (Bool ⊕ Bool), inferInstance, inferInstance,
    Finite.of_equiv (Bool ⊕ (Bool ⊕ Bool)) toLex,
    ⟨⟨toLex (Sum.inl false), toLex (Sum.inl true), fun h ↦
      Bool.false_ne_true (Sum.inl.inj (toLex.injective h))⟩⟩,
    isForestPoset_bool_lexSum_sum, not_isDualForestPoset_bool_lexSum_sum⟩

/-- Non-tautology witness: there exists a nontrivial finite rooted poset (`Bool × Bool`) that is
not a forest poset. -/
theorem exists_nontrivial_rooted_not_isForestPoset :
    ∃ (P : Type) (_ : PartialOrder P) (_ : OrderBot P) (_ : Finite P) (_ : Nontrivial P),
      ¬ IsForestPoset P :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isForestPoset_bool_prod_bool⟩

/-- Non-vacuity and separation witness for pointed tree-like preorders: there exists a nontrivial
finite pointed forest preorder `(W, ≤, w₀)` that is not antisymmetric (so it is a genuine preorder
rather than a partial order). -/
theorem exists_nontrivial_pointed_isForestPreorder_not_antisymm :
    ∃ (W : Type) (_ : Preorder W) (_ : Finite W) (_ : Nontrivial W) (w₀ : W),
      (∀ x : W, w₀ ≤ x) ∧ IsForestPoset W ∧ ¬ Std.Antisymm (· ≤ · : W → W → Prop) := by
  let φ : Fin 3 → Bool := fun i ↦ decide (0 < i.1)
  let inst : Preorder (Fin 3) := Preorder.lift φ
  refine ⟨Fin 3, inst, inferInstance, inferInstance, 0, fun x ↦ ?_, ?_, ?_⟩
  · exact Bool.false_le (φ x)
  · rw [@isForestPoset_iff (Fin 3) inst.toLE]
    intro x x' _ _ _
    exact le_total (φ x) (φ x')
  · intro hanti
    have h12 : @LE.le (Fin 3) inst.toLE 1 2 := le_refl true
    have h21 : @LE.le (Fin 3) inst.toLE 2 1 := le_refl true
    have heq : (1 : Fin 3) = 2 := @Std.Antisymm.antisymm (Fin 3) inst.le hanti 1 2 h12 h21
    exact absurd heq (by decide)

end Witnesses

end Order
