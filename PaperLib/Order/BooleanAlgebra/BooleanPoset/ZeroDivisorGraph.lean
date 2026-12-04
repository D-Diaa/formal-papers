/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.BooleanAlgebra.BooleanPoset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Atoms

/-!
# Zero-Divisor Graphs, Section Semi-Complementedness, and Atomic Weights on Boolean Posets

This module develops the zero-divisor graph of a bounded poset, graph complements and end
vertices in simple graphs, section semi-complementedness and atomisticity of Boolean posets,
atomic weight characterizations, and complete-bipartite realizations of zero-divisor graphs of
direct products:

1. **Poset zero-divisors and the poset zero-divisor graph** (`PaperLib.Order`,
   `PaperLib.OrderIso`): for a poset `P` with least element `⊥`, `PaperLib.Order.zeroDivisors P`
   collects all elements `a` for which `lowerBounds {a, b} = {⊥}` for some `b ≠ ⊥`,
   `PaperLib.Order.ZeroDivisorVertex P` is the subtype of nonzero zero-divisors, and
   `PaperLib.Order.posetZeroDivisorGraph P` is the simple graph on
   `PaperLib.Order.ZeroDivisorVertex P` with adjacency `u ≠ v ∧ lowerBounds {u.1, v.1} = {⊥}`
   (equivalently `lowerBounds {u.1, v.1} = {⊥}`). In any atomic poset with `Nontrivial P`,
   `PaperLib.Order.zeroDivisors P = {⊥}` if and only if `P` has a unique atom
   (`PaperLib.Order.zeroDivisors_eq_singleton_bot_iff_unique_atom`). Order isomorphisms induce
   graph isomorphisms (`PaperLib.OrderIso.posetZeroDivisorGraphIso`).
2. **Graph complements and end vertices** (`PaperLib.SimpleGraph`):
   `PaperLib.SimpleGraph.IsGraphComplement G u v` expresses that `u` and `v` are adjacent in `G`
   with no common neighbor, and `PaperLib.SimpleGraph.IsEndVertex G v` expresses that `v` has a
   unique neighbor. Both notions are invariant under graph isomorphism
   (`PaperLib.SimpleGraph.Iso.isGraphComplement_iff`, `PaperLib.SimpleGraph.Iso.isEndVertex_iff`).
3. **Boolean poset zero-divisor graph theory** (`PaperLib.BooleanPoset`):
   in any Boolean poset `P`, `lowerBounds {a, b} = {⊥} ↔ a ≤ bᶜ`, nonzero zero-divisors are
   precisely elements `a ≠ ⊥, ⊤`, every vertex `u` has a unique graph complement `uᶜ`
   (`PaperLib.BooleanPoset.exists_unique_graphComplement`,
   `PaperLib.BooleanPoset.isGraphComplement_posetZeroDivisorGraph_iff`), and `u` is an atom if and
   only if `uᶜ` is an end vertex with unique neighbor `u`
   (`PaperLib.BooleanPoset.isAtom_iff_compl_isEndVertex_adj`).
4. **Section semi-complementedness, atomisticity, and atomic weights**:
   any bounded poset with unique complements is weakly section semi-complemented
   (`PaperLib.Order.isWeaklySectionSemiComplemented_of_unique_compl`), every Boolean poset is
   section semi-complemented (`PaperLib.BooleanPoset.isSectionSemiComplemented`), every atomic (in
   particular, every finite) Boolean poset is atomistic (`PaperLib.BooleanPoset.isAtomistic`,
   `PaperLib.BooleanPoset.isAtomistic_of_finite`), and in any finite Boolean poset
   `PaperLib.Order.weight P x` satisfies
   `y = xᶜ ↔ weight P y = weight P ⊤ - weight P x ∧ lowerBounds {x, y} = {⊥}`
   (`PaperLib.BooleanPoset.weight_compl`), strict monotonicity
   (`PaperLib.BooleanPoset.weight_lt_of_lt`), and the four-element/two-atom threshold
   (`PaperLib.BooleanPoset.two_le_card_atoms_iff_four_le_card`).
5. **Product posets and concrete examples**:
   for nontrivial posets `P₁, P₂` with `zeroDivisors = {⊥}`,
   `PaperLib.Order.posetZeroDivisorGraph (P₁ × P₂)` is isomorphic to
   `completeBipartiteGraph {x : P₁ // x ≠ ⊥} {y : P₂ // y ≠ ⊥}`
   (`PaperLib.Order.posetZeroDivisorGraphProdIso`,
   `PaperLib.Order.posetZeroDivisorGraph_prod_iso_completeBipartite`), illustrated alongside
   `PaperLib.Order.Fin4CardNeTwo` and `Bool × Bool`.

## Main declarations

- `PaperLib.Order.zeroDivisors`, `PaperLib.Order.ZeroDivisorVertex`,
  `PaperLib.Order.posetZeroDivisorGraph`,
  `PaperLib.Order.zeroDivisors_eq_singleton_bot_iff_unique_atom`,
  `PaperLib.OrderIso.posetZeroDivisorGraphIso`: poset zero-divisors, zero-divisor graph,
  unique-atom characterization, and functoriality.
- `PaperLib.SimpleGraph.IsGraphComplement`, `PaperLib.SimpleGraph.IsEndVertex`,
  `PaperLib.SimpleGraph.Iso.isGraphComplement_iff`, `PaperLib.SimpleGraph.Iso.isEndVertex_iff`:
  graph complements and end vertices.
- `PaperLib.BooleanPoset.lowerBounds_pair_eq_bot_iff_le_compl`,
  `PaperLib.BooleanPoset.exists_unique_graphComplement`,
  `PaperLib.BooleanPoset.isGraphComplement_posetZeroDivisorGraph_iff`,
  `PaperLib.BooleanPoset.isAtom_iff_compl_isEndVertex_adj`: zero-divisor graph characterization of
  complements and atoms in Boolean posets.
- `PaperLib.Order.IsWeaklySectionSemiComplemented`, `PaperLib.Order.IsSectionSemiComplemented`,
  `PaperLib.Order.isWeaklySectionSemiComplemented_of_unique_compl`,
  `PaperLib.BooleanPoset.isSectionSemiComplemented`, `PaperLib.BooleanPoset.isAtomistic`,
  `PaperLib.BooleanPoset.isAtomistic_of_finite`: section semi-complementedness and atomisticity.
- `PaperLib.Order.atoms`, `PaperLib.Order.atomsBelow`, `PaperLib.Order.weight`,
  `PaperLib.BooleanPoset.weight_compl`, `PaperLib.BooleanPoset.weight_lt_of_lt`,
  `PaperLib.BooleanPoset.two_le_card_atoms_iff_four_le_card`: atomic weights and complement
  characterization in finite Boolean posets.
- `PaperLib.Order.posetZeroDivisorGraphProdIso`,
  `PaperLib.Order.posetZeroDivisorGraph_prod_iso_completeBipartite`: complete-bipartite
  decomposition for products of zero-divisor-trivial posets.

## References

- Radomír Halaš and Marek Jukl, *On Beck's coloring of posets*, Discrete Mathematics, 2009,
  `doi:10.1016/j.disc.2009.02.024`.
- Vinayak V. Joshi and Anagha Khiste, *The zero divisor graphs of Boolean posets*, Mathematica
  Slovaca, 2014, `doi:10.2478/s12175-014-0221-y`.
- David F. Anderson, Ron R. Levy, and Jay Shapiro, *Zero-divisor graphs, von Neumann regular rings,
  and Boolean algebras*, Journal of Pure and Applied Algebra, 2003,
  `doi:10.1016/s0022-4049(02)00250-5`.
- Bernd S. W. Schröder, *Ordered Sets*, Birkhäuser, Boston, 2003,
  `doi:10.1007/978-1-4612-0053-6`.
-/

public section

namespace PaperLib

open _root_.Order (maximalElements mem_maximalElements_iff)
open PaperLib.Order

namespace Order

/-! ### Poset zero-divisors and the poset zero-divisor graph -/

section ZeroDivisors

/-- The set of zero-divisors of a poset `P` with bottom element `⊥`: elements `a : P` admitting
some `b ≠ ⊥` with `lowerBounds {a, b} = {⊥}`. -/
def zeroDivisors (P : Type*) [PartialOrder P] [OrderBot P] : Set P :=
  {a : P | ∃ b : P, b ≠ ⊥ ∧ lowerBounds {a, b} = {⊥}}

/-- Definitional unfolding of `Order.zeroDivisors`. -/
theorem zeroDivisors_def (P : Type*) [PartialOrder P] [OrderBot P] :
    zeroDivisors P = {a : P | ∃ b : P, b ≠ ⊥ ∧ lowerBounds {a, b} = {⊥}} := by
  rfl

/-- Membership characterization for `Order.zeroDivisors`. -/
@[grind =]
theorem mem_zeroDivisors_iff {P : Type*} [PartialOrder P] [OrderBot P] {a : P} :
    a ∈ zeroDivisors P ↔ ∃ b : P, b ≠ ⊥ ∧ lowerBounds {a, b} = {⊥} := by
  rfl

/-- In any nontrivial poset with `⊥`, `⊥` belongs to `Order.zeroDivisors P`. -/
theorem bot_mem_zeroDivisors (P : Type*) [PartialOrder P] [OrderBot P] [Nontrivial P] :
    (⊥ : P) ∈ zeroDivisors P := by
  obtain ⟨b, hb⟩ := exists_ne (⊥ : P)
  exact ⟨b, hb, lowerBounds_pair_bot_left b⟩

/-- In any poset with `⊥` and `⊤`, `⊤` does not belong to `Order.zeroDivisors P`. -/
theorem top_notMem_zeroDivisors (P : Type*) [PartialOrder P] [OrderBot P] [OrderTop P] :
    (⊤ : P) ∉ zeroDivisors P := by
  rintro ⟨b, hb, hlb⟩
  have hmem : b ∈ lowerBounds {(⊤ : P), b} := by
    rintro x (rfl | rfl)
    · exact le_top
    · exact le_rfl
  rw [hlb, Set.mem_singleton_iff] at hmem
  exact hb hmem

/-- If `a` is an atom not below `x`, then `lowerBounds {x, a} = {⊥}`. -/
theorem lowerBounds_pair_eq_bot_of_isAtom_of_not_le {P : Type*} [PartialOrder P] [OrderBot P]
    {a x : P} (ha : IsAtom a) (hna : ¬ a ≤ x) :
    lowerBounds {x, a} = {⊥} := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) ?_
  · have hwa : w ≤ a := hw (Set.mem_insert_of_mem x rfl)
    have hwx : w ≤ x := hw (Set.mem_insert x {a})
    rcases ha.le_iff.mp hwa with rfl | rfl
    · exact Set.mem_singleton ⊥
    · exact absurd hwx hna
  · intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact bot_mem_lowerBounds {x, a}

/-- Two distinct atoms `a ≠ b` have `lowerBounds {a, b} = {⊥}`. -/
theorem lowerBounds_pair_eq_bot_of_isAtom_of_ne {P : Type*} [PartialOrder P] [OrderBot P]
    {a b : P} (ha : IsAtom a) (hb : IsAtom b) (hab : a ≠ b) :
    lowerBounds {a, b} = {⊥} := by
  have hnab : ¬ b ≤ a := fun hba ↦ hab (ha.le_iff_eq hb.ne_bot |>.mp hba).symm
  exact lowerBounds_pair_eq_bot_of_isAtom_of_not_le hb hnab

/-- In a nontrivial atomic poset `P`, `Order.zeroDivisors P = {⊥}` if and only if `P` has a
unique atom. -/
theorem zeroDivisors_eq_singleton_bot_iff_unique_atom (P : Type*)
    [PartialOrder P] [OrderBot P] [Nontrivial P] [IsAtomic P] :
    zeroDivisors P = {⊥} ↔ ∃! q : P, IsAtom q := by
  refine ⟨fun hZ ↦ ?_, fun ⟨q, hq, huniq⟩ ↦ ?_⟩
  · obtain ⟨q, hq⟩ := IsAtomic.exists_atom (α := P)
    refine ⟨q, hq, fun p hp ↦ ?_⟩
    by_contra hpq
    have hpZ : p ∈ zeroDivisors P :=
      ⟨q, hq.ne_bot, lowerBounds_pair_eq_bot_of_isAtom_of_ne hp hq hpq⟩
    rw [hZ, Set.mem_singleton_iff] at hpZ
    exact hp.ne_bot hpZ
  · refine Set.Subset.antisymm (fun a ha ↦ ?_)
      (Set.singleton_subset_iff.mpr (bot_mem_zeroDivisors P))
    rw [Set.mem_singleton_iff]
    by_contra ha0
    obtain ⟨b, hb0, hlb⟩ := mem_zeroDivisors_iff.mp ha
    obtain ⟨p₁, hp₁, hp₁a⟩ := (eq_bot_or_exists_atom_le a).resolve_left ha0
    obtain ⟨p₂, hp₂, hp₂b⟩ := (eq_bot_or_exists_atom_le b).resolve_left hb0
    rw [huniq p₁ hp₁] at hp₁a
    rw [huniq p₂ hp₂] at hp₂b
    have hq_mem : q ∈ lowerBounds {a, b} := by
      rintro x (rfl | rfl) <;> assumption
    rw [hlb, Set.mem_singleton_iff] at hq_mem
    exact hq.ne_bot hq_mem

/-- In any linear order with `⊥`, `Order.zeroDivisors P = {⊥}` (when `Nontrivial P`). -/
theorem zeroDivisors_eq_singleton_bot_of_linearOrder (P : Type*)
    [LinearOrder P] [OrderBot P] [Nontrivial P] :
    zeroDivisors P = {⊥} := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_)
    (Set.singleton_subset_iff.mpr (bot_mem_zeroDivisors P))
  obtain ⟨b, hb, hlb⟩ := mem_zeroDivisors_iff.mp ha
  rcases le_total a b with hab | hba
  · have hamem : a ∈ lowerBounds {a, b} := by
      rintro x (rfl | rfl) <;> [exact le_rfl; exact hab]
    rwa [hlb] at hamem
  · have hbmem : b ∈ lowerBounds {a, b} := by
      rintro x (rfl | rfl) <;> [exact hba; exact le_rfl]
    rw [hlb, Set.mem_singleton_iff] at hbmem
    exact absurd hbmem hb

/-- The vertex type of the poset zero-divisor graph: nonzero zero-divisors of `P`. -/
abbrev ZeroDivisorVertex (P : Type*) [PartialOrder P] [OrderBot P] : Type _ :=
  ↑(zeroDivisors P \ {⊥})

/-- Membership characterization for `Order.zeroDivisors P \ {⊥}`. -/
theorem mem_zeroDivisorVertex_iff {P : Type*} [PartialOrder P] [OrderBot P] {a : P} :
    a ∈ zeroDivisors P \ {⊥} ↔ a ≠ ⊥ ∧ ∃ b : P, b ≠ ⊥ ∧ lowerBounds {a, b} = {⊥} := by
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_zeroDivisors_iff, and_comm]

/-- Every `Order.ZeroDivisorVertex` is nonzero. -/
@[simp]
theorem ZeroDivisorVertex.ne_bot {P : Type*} [PartialOrder P] [OrderBot P]
    (u : ZeroDivisorVertex P) : u.1 ≠ ⊥ :=
  u.2.2

/-- Every `Order.ZeroDivisorVertex` lies in `Order.zeroDivisors P`. -/
theorem ZeroDivisorVertex.mem_zeroDivisors {P : Type*} [PartialOrder P] [OrderBot P]
    (u : ZeroDivisorVertex P) : u.1 ∈ zeroDivisors P :=
  u.2.1

/-- The zero-divisor graph of a poset `P` with `⊥`: vertices are nonzero zero-divisors of `P`,
and distinct vertices `u ≠ v` are adjacent when `lowerBounds {u.1, v.1} = {⊥}`. -/
def posetZeroDivisorGraph (P : Type*) [PartialOrder P] [OrderBot P] :
    SimpleGraph (ZeroDivisorVertex P) where
  Adj u v := u ≠ v ∧ lowerBounds {u.1, v.1} = {⊥}
  symm.symm _ _ h := ⟨h.1.symm, Set.pair_comm _ _ ▸ h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Order.posetZeroDivisorGraph`. -/
theorem posetZeroDivisorGraph_def (P : Type*) [PartialOrder P] [OrderBot P] :
    posetZeroDivisorGraph P =
      { Adj := fun u v ↦ u ≠ v ∧ lowerBounds {u.1, v.1} = {⊥}
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.pair_comm _ _ ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization for `Order.posetZeroDivisorGraph`. -/
@[simp, grind =]
theorem posetZeroDivisorGraph_adj {P : Type*} [PartialOrder P] [OrderBot P]
    {u v : ZeroDivisorVertex P} :
    (posetZeroDivisorGraph P).Adj u v ↔ u ≠ v ∧ lowerBounds {u.1, v.1} = {⊥} := by
  rfl

/-- In `Order.posetZeroDivisorGraph P`, vertices are adjacent if and only if
`lowerBounds {u.1, v.1} = {⊥}` (irreflexivity follows automatically from `u.1 ≠ ⊥`). -/
theorem posetZeroDivisorGraph_adj_iff_lowerBounds {P : Type*} [PartialOrder P] [OrderBot P]
    {u v : ZeroDivisorVertex P} :
    (posetZeroDivisorGraph P).Adj u v ↔ lowerBounds {u.1, v.1} = {⊥} := by
  rw [posetZeroDivisorGraph_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  have hu : u.1 ∈ lowerBounds {u.1, u.1} := by
    rintro x (rfl | rfl) <;> exact le_rfl
  rw [h, Set.mem_singleton_iff] at hu
  exact u.ne_bot hu

end ZeroDivisors

end Order

/-! ### Functoriality under order isomorphisms -/

namespace OrderIso

private lemma lowerBounds_pair_map_eq_bot_iff {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (e : P ≃o Q) (a b : P) :
    lowerBounds {e a, e b} = {⊥} ↔ lowerBounds {a, b} = {⊥} := by
  have himg : lowerBounds {e a, e b} = e '' lowerBounds {a, b} := by
    rw [← Set.image_pair (⇑e) a b, ← e.lowerBounds_image]
  rw [himg, ← e.map_bot, ← Set.image_singleton, e.injective.image_injective.eq_iff]

private lemma map_mem_zeroDivisorVertex {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (e : P ≃o Q) {a : P}
    (ha : a ∈ Order.zeroDivisors P \ {⊥}) :
    e a ∈ Order.zeroDivisors Q \ {⊥} := by
  rw [Order.mem_zeroDivisorVertex_iff] at ha ⊢
  obtain ⟨ha0, b, hb0, hlb⟩ := ha
  refine ⟨fun h ↦ ha0 (e.injective (h.trans e.map_bot.symm)), e b,
    fun h ↦ hb0 (e.injective (h.trans e.map_bot.symm)),
    (lowerBounds_pair_map_eq_bot_iff e a b).mpr hlb⟩

/-- An order isomorphism `e : P ≃o Q` induces a graph isomorphism between the poset
zero-divisor graphs of `P` and `Q`. -/
def posetZeroDivisorGraphIso {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (e : P ≃o Q) :
    Order.posetZeroDivisorGraph P ≃g Order.posetZeroDivisorGraph Q where
  toFun u := ⟨e u.1, map_mem_zeroDivisorVertex e u.2⟩
  invFun v := ⟨e.symm v.1, map_mem_zeroDivisorVertex e.symm v.2⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, Order.posetZeroDivisorGraph_adj_iff_lowerBounds]
    exact lowerBounds_pair_map_eq_bot_iff e u.1 v.1

/-- Evaluation of `OrderIso.posetZeroDivisorGraphIso` on a vertex `u`. -/
@[simp, grind =]
theorem posetZeroDivisorGraphIso_apply {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (e : P ≃o Q) (u : Order.ZeroDivisorVertex P) :
    (posetZeroDivisorGraphIso e u).1 = e u.1 := by
  rfl

/-- Evaluation of `(OrderIso.posetZeroDivisorGraphIso e).symm` on a vertex `v`. -/
@[simp, grind =]
theorem posetZeroDivisorGraphIso_symm_apply {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (e : P ≃o Q) (v : Order.ZeroDivisorVertex Q) :
    ((posetZeroDivisorGraphIso e).symm v).1 = e.symm v.1 := by
  rfl

end OrderIso

/-! ### Graph complements and end vertices -/

namespace SimpleGraph

section GraphComplementAndEnd

variable {V : Type*} (G : SimpleGraph V)

/-- Two vertices `u, v` are *graph complements* in `G` if they are adjacent and share no common
neighbor. -/
def IsGraphComplement (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w)

/-- Definitional unfolding of `SimpleGraph.IsGraphComplement`. -/
theorem isGraphComplement_def (u v : V) :
    IsGraphComplement G u v = (G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w)) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsGraphComplement`. -/
@[grind =]
theorem isGraphComplement_iff {u v : V} :
    IsGraphComplement G u v ↔ G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w) := by
  rfl

/-- Symmetry of `SimpleGraph.IsGraphComplement`. -/
theorem IsGraphComplement.symm {G : SimpleGraph V} {u v : V} (h : IsGraphComplement G u v) :
    IsGraphComplement G v u :=
  ⟨h.1.symm, fun w ⟨hvw, huw⟩ ↦ h.2 w ⟨huw, hvw⟩⟩

/-- Adjacency extracted from `SimpleGraph.IsGraphComplement`. -/
theorem IsGraphComplement.adj {G : SimpleGraph V} {u v : V} (h : IsGraphComplement G u v) :
    G.Adj u v :=
  h.1

/-- Distinctness extracted from `SimpleGraph.IsGraphComplement`. -/
theorem IsGraphComplement.ne {G : SimpleGraph V} {u v : V} (h : IsGraphComplement G u v) :
    u ≠ v :=
  h.1.ne

/-- Commutativity of `SimpleGraph.IsGraphComplement`. -/
theorem isGraphComplement_comm {u v : V} :
    IsGraphComplement G u v ↔ IsGraphComplement G v u :=
  ⟨IsGraphComplement.symm, IsGraphComplement.symm⟩

/-- A vertex `v` is an *end vertex* of `G` if it has a unique neighbor (`∃! u, G.Adj v u`). -/
def IsEndVertex (v : V) : Prop :=
  ∃! u : V, G.Adj v u

/-- Definitional unfolding of `SimpleGraph.IsEndVertex`. -/
theorem isEndVertex_def (v : V) :
    IsEndVertex G v = (∃! u : V, G.Adj v u) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsEndVertex`. -/
@[grind =]
theorem isEndVertex_iff {v : V} :
    IsEndVertex G v ↔ ∃! u : V, G.Adj v u := by
  rfl

end GraphComplementAndEnd

namespace Iso

/-- Graph complements are preserved and reflected by graph isomorphisms. -/
theorem isGraphComplement_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {u v : V} :
    IsGraphComplement H (φ u) (φ v) ↔ IsGraphComplement G u v := by
  simp only [SimpleGraph.isGraphComplement_iff]
  refine ⟨fun ⟨hadj, hno⟩ ↦ ⟨φ.map_adj_iff.mp hadj, fun w ⟨huw, hvw⟩ ↦ ?_⟩,
    fun ⟨hadj, hno⟩ ↦ ⟨φ.map_adj_iff.mpr hadj, fun w ⟨huw, hvw⟩ ↦ ?_⟩⟩
  · exact hno (φ w) ⟨φ.map_adj_iff.mpr huw, φ.map_adj_iff.mpr hvw⟩
  · have huw' : G.Adj u (φ.symm w) := by
      rw [← φ.map_adj_iff, RelIso.apply_symm_apply]
      exact huw
    have hvw' : G.Adj v (φ.symm w) := by
      rw [← φ.map_adj_iff, RelIso.apply_symm_apply]
      exact hvw
    exact hno (φ.symm w) ⟨huw', hvw'⟩

/-- End vertices are preserved and reflected by graph isomorphisms. -/
theorem isEndVertex_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {v : V} :
    IsEndVertex H (φ v) ↔ IsEndVertex G v := by
  simp only [SimpleGraph.isEndVertex_iff]
  refine ⟨fun ⟨u, hu, huniq⟩ ↦ ⟨φ.symm u, ?_, fun w hw ↦ ?_⟩,
    fun ⟨u, hu, huniq⟩ ↦ ⟨φ u, φ.map_adj_iff.mpr hu, fun w hw ↦ ?_⟩⟩
  · dsimp only
    rw [← φ.map_adj_iff, RelIso.apply_symm_apply]
    exact hu
  · exact φ.eq_symm_apply.mpr (huniq (φ w) (φ.map_adj_iff.mpr hw))
  · have hw' : G.Adj v (φ.symm w) := by
      rw [← φ.map_adj_iff, RelIso.apply_symm_apply]
      exact hw
    exact φ.symm_apply_eq.mp (huniq (φ.symm w) hw')

end Iso

end SimpleGraph

/-! ### Boolean poset zero-divisor graph properties -/

namespace BooleanPoset

section BooleanGraphProperties

variable {P : Type*} [BooleanPoset P]

/-- In any Boolean poset `P`, `lowerBounds {a, b} = {⊥}` if and only if `a ≤ bᶜ`. -/
theorem lowerBounds_pair_eq_bot_iff_le_compl {a b : P} :
    lowerBounds {a, b} = {⊥} ↔ a ≤ bᶜ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hglb : IsGLB {b, a} ⊥ :=
      Order.isGLB_pair_bot_iff_lowerBounds_eq_singleton.mpr (Set.pair_comm a b ▸ h)
    exact Order.le_of_isGLB_bot_of_isLUB_top hglb (Orthoposet.isLUB_compl b)
  · refine Set.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · have hwmem : w ∈ lowerBounds {b, bᶜ} := by
        rintro x (rfl | rfl)
        · exact hw (Set.mem_insert_of_mem a rfl)
        · exact (hw (Set.mem_insert a {b})).trans h
      rwa [lowerBounds_compl b] at hwmem
    · rw [Set.mem_singleton_iff.mp hw]
      exact bot_mem_lowerBounds {a, b}

/-- In a Boolean poset, every element `a ≠ ⊤` belongs to `Order.zeroDivisors P`. -/
theorem mem_zeroDivisors_of_ne_top {a : P} (ha : a ≠ ⊤) :
    a ∈ Order.zeroDivisors P :=
  ⟨aᶜ, mt compl_eq_bot.mp ha, lowerBounds_compl a⟩

/-- In a Boolean poset, `a ∈ Order.zeroDivisors P` if and only if `a ≠ ⊤`. -/
theorem mem_zeroDivisors_iff {a : P} :
    a ∈ Order.zeroDivisors P ↔ a ≠ ⊤ :=
  ⟨fun ha htop ↦ by subst htop; exact Order.top_notMem_zeroDivisors P ha,
    mem_zeroDivisors_of_ne_top⟩

/-- In a Boolean poset, `a ∈ Order.zeroDivisors P \ {⊥}` if and only if `a ≠ ⊥ ∧ a ≠ ⊤`. -/
theorem mem_zeroDivisorVertex_sdiff_iff {a : P} :
    a ∈ Order.zeroDivisors P \ {⊥} ↔ a ≠ ⊥ ∧ a ≠ ⊤ := by
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_zeroDivisors_iff, and_comm]

/-- If `u` is a zero-divisor vertex in a Boolean poset, then `u.1ᶜ` is also a zero-divisor
vertex. -/
theorem compl_mem_zeroDivisorVertex (u : Order.ZeroDivisorVertex P) :
    u.1ᶜ ∈ Order.zeroDivisors P \ {⊥} := by
  rw [mem_zeroDivisorVertex_sdiff_iff]
  have hu := mem_zeroDivisorVertex_sdiff_iff.mp u.2
  exact ⟨mt compl_eq_bot.mp hu.2, mt compl_eq_top.mp hu.1⟩

/-- In the zero-divisor graph of a Boolean poset, `v` is a graph complement of `u` if and only
if `v.1 = u.1ᶜ`. -/
theorem isGraphComplement_posetZeroDivisorGraph_iff {u v : Order.ZeroDivisorVertex P} :
    SimpleGraph.IsGraphComplement (Order.posetZeroDivisorGraph P) u v ↔ v.1 = u.1ᶜ := by
  rw [SimpleGraph.isGraphComplement_iff, Order.posetZeroDivisorGraph_adj_iff_lowerBounds]
  refine ⟨fun ⟨hlb, hno⟩ ↦ ?_, fun hv ↦ ⟨?_, fun w ⟨huw, hvw⟩ ↦ ?_⟩⟩
  · have hglb : IsGLB {u.1, v.1} ⊥ :=
      Order.isGLB_pair_bot_iff_lowerBounds_eq_singleton.mpr hlb
    have hlub : IsLUB {u.1, v.1} ⊤ := by
      refine ⟨fun x _ ↦ le_top, fun x hx ↦ ?_⟩
      refine le_of_eq (by_contra fun hxtop : x ≠ ⊤ ↦ ?_).symm
      have hxu : u.1 ≤ x := hx (Set.mem_insert u.1 {v.1})
      have hxv : v.1 ≤ x := hx (Set.mem_insert_of_mem u.1 rfl)
      have hxbot : x ≠ ⊥ := fun hx0 ↦ u.ne_bot (le_bot_iff.mp (hx0 ▸ hxu))
      have hxc_mem : xᶜ ∈ Order.zeroDivisors P \ {⊥} :=
        mem_zeroDivisorVertex_sdiff_iff.mpr ⟨mt compl_eq_bot.mp hxtop, mt compl_eq_top.mp hxbot⟩
      let w : Order.ZeroDivisorVertex P := ⟨xᶜ, hxc_mem⟩
      have huw : (Order.posetZeroDivisorGraph P).Adj u w := by
        rw [Order.posetZeroDivisorGraph_adj_iff_lowerBounds, Set.pair_comm,
          lowerBounds_pair_eq_bot_iff_le_compl]
        exact Orthoposet.compl_anti hxu
      have hvw : (Order.posetZeroDivisorGraph P).Adj v w := by
        rw [Order.posetZeroDivisorGraph_adj_iff_lowerBounds, Set.pair_comm,
          lowerBounds_pair_eq_bot_iff_le_compl]
        exact Orthoposet.compl_anti hxv
      exact hno w ⟨huw, hvw⟩
    exact eq_compl_of_isGLB_of_isLUB hglb hlub
  · rw [hv]
    exact lowerBounds_compl u.1
  · rw [Order.posetZeroDivisorGraph_adj_iff_lowerBounds, Set.pair_comm,
      lowerBounds_pair_eq_bot_iff_le_compl] at huw hvw
    rw [hv, Orthoposet.compl_compl] at hvw
    have hwmem : w.1 ∈ lowerBounds {u.1, u.1ᶜ} := by
      rintro x (rfl | rfl) <;> assumption
    rw [lowerBounds_compl u.1, Set.mem_singleton_iff] at hwmem
    exact w.ne_bot hwmem

/-- Every vertex in the zero-divisor graph of a Boolean poset admits a unique graph
complement. -/
theorem exists_unique_graphComplement (u : Order.ZeroDivisorVertex P) :
    ∃! v : Order.ZeroDivisorVertex P,
      SimpleGraph.IsGraphComplement (Order.posetZeroDivisorGraph P) u v := by
  refine ⟨⟨u.1ᶜ, compl_mem_zeroDivisorVertex u⟩, ?_, fun v hv ↦ ?_⟩
  · exact isGraphComplement_posetZeroDivisorGraph_iff.mpr rfl
  · exact Subtype.ext (isGraphComplement_posetZeroDivisorGraph_iff.mp hv)

/-- For any zero-divisor vertex `u` of a Boolean poset `P`, `u.1` is an atom if and only if
`uᶜ` is an end vertex of `Order.posetZeroDivisorGraph P` whose unique neighbor is `u`. Since `uᶜ`
is always adjacent to `u`, the uniqueness condition alone already implies
`SimpleGraph.IsEndVertex`; both conjuncts are stated explicitly for convenience. -/
theorem isAtom_iff_compl_isEndVertex_adj (u : Order.ZeroDivisorVertex P) :
    IsAtom u.1 ↔
      SimpleGraph.IsEndVertex (Order.posetZeroDivisorGraph P)
        ⟨u.1ᶜ, compl_mem_zeroDivisorVertex u⟩ ∧
        ∀ w : Order.ZeroDivisorVertex P,
          (Order.posetZeroDivisorGraph P).Adj ⟨u.1ᶜ, compl_mem_zeroDivisorVertex u⟩ w → w = u := by
  let uc : Order.ZeroDivisorVertex P := ⟨u.1ᶜ, compl_mem_zeroDivisorVertex u⟩
  have hadj_uc_u : (Order.posetZeroDivisorGraph P).Adj uc u := by
    rw [Order.posetZeroDivisorGraph_adj_iff_lowerBounds]
    exact lowerBounds_compl_left u.1
  refine ⟨fun ha ↦ ?_, fun ⟨_, huniq⟩ ↦ ⟨u.ne_bot, fun b hbu ↦ ?_⟩⟩
  · have huniq : ∀ w : Order.ZeroDivisorVertex P,
        (Order.posetZeroDivisorGraph P).Adj uc w → w = u := by
      intro w hw
      rw [Order.posetZeroDivisorGraph_adj_iff_lowerBounds, Set.pair_comm,
        lowerBounds_pair_eq_bot_iff_le_compl, Orthoposet.compl_compl] at hw
      exact Subtype.ext ((ha.le_iff_eq w.ne_bot).mp hw)
    exact ⟨⟨u, hadj_uc_u, huniq⟩, huniq⟩
  · by_contra hb0
    have hb_top : b ≠ ⊤ := fun hb1 ↦
      (mem_zeroDivisorVertex_sdiff_iff.mp u.2).2 (le_antisymm le_top (hb1 ▸ hbu.le))
    let wb : Order.ZeroDivisorVertex P :=
      ⟨b, mem_zeroDivisorVertex_sdiff_iff.mpr ⟨hb0, hb_top⟩⟩
    have hadj_uc_wb : (Order.posetZeroDivisorGraph P).Adj uc wb := by
      rw [Order.posetZeroDivisorGraph_adj_iff_lowerBounds, Set.pair_comm,
        lowerBounds_pair_eq_bot_iff_le_compl, Orthoposet.compl_compl]
      exact hbu.le
    exact hbu.ne (congrArg Subtype.val (huniq wb hadj_uc_wb))

/-- Element-level formulation of `BooleanPoset.isAtom_iff_compl_isEndVertex_adj` for
`b ≠ ⊥, ⊤`. -/
theorem isAtom_iff_compl_isEndVertex_adj_of_ne {b : P} (hb0 : b ≠ ⊥) (hb1 : b ≠ ⊤) :
    IsAtom b ↔
      SimpleGraph.IsEndVertex (Order.posetZeroDivisorGraph P)
        ⟨bᶜ, compl_mem_zeroDivisorVertex
          ⟨b, mem_zeroDivisorVertex_sdiff_iff.mpr ⟨hb0, hb1⟩⟩⟩ ∧
        ∀ w : Order.ZeroDivisorVertex P,
          (Order.posetZeroDivisorGraph P).Adj
            ⟨bᶜ, compl_mem_zeroDivisorVertex
              ⟨b, mem_zeroDivisorVertex_sdiff_iff.mpr ⟨hb0, hb1⟩⟩⟩ w →
            w = ⟨b, mem_zeroDivisorVertex_sdiff_iff.mpr ⟨hb0, hb1⟩⟩ :=
  isAtom_iff_compl_isEndVertex_adj ⟨b, mem_zeroDivisorVertex_sdiff_iff.mpr ⟨hb0, hb1⟩⟩

/-- In the zero-divisor graph of a Boolean poset, a vertex `v` is an end vertex if and only if
`v.1ᶜ` is an atom. -/
theorem isEndVertex_iff_isAtom_compl (v : Order.ZeroDivisorVertex P) :
    SimpleGraph.IsEndVertex (Order.posetZeroDivisorGraph P) v ↔ IsAtom v.1ᶜ := by
  let vc : Order.ZeroDivisorVertex P := ⟨v.1ᶜ, compl_mem_zeroDivisorVertex v⟩
  have hvc_compl : (⟨vc.1ᶜ, compl_mem_zeroDivisorVertex vc⟩ : Order.ZeroDivisorVertex P) = v :=
    Subtype.ext (Orthoposet.compl_compl v.1)
  have hadj_v_vc : (Order.posetZeroDivisorGraph P).Adj v vc := by
    rw [Order.posetZeroDivisorGraph_adj_iff_lowerBounds]
    exact lowerBounds_compl v.1
  refine ⟨fun ⟨u, _, huniq⟩ ↦ ?_, fun ha ↦ ?_⟩
  · have huc : u = vc := (huniq vc hadj_v_vc).symm
    have huniq_vc : ∀ w : Order.ZeroDivisorVertex P,
        (Order.posetZeroDivisorGraph P).Adj v w → w = vc := fun w hw ↦
      (huniq w hw).trans huc
    rw [isAtom_iff_compl_isEndVertex_adj vc, hvc_compl]
    exact ⟨⟨vc, hadj_v_vc, huniq_vc⟩, huniq_vc⟩
  · have h := (isAtom_iff_compl_isEndVertex_adj vc).mp ha
    rw [hvc_compl] at h
    exact h.1

end BooleanGraphProperties

end BooleanPoset

/-! ### Section semi-complementedness, atoms, atomic weight, and atomisticity -/

namespace Order

section SectionSemiComplemented

/-- A poset `P` with `⊥` is *weakly section semi-complemented* if whenever `a < b`, there exists
`c : P` with `⊥ < c ≤ b` and `lowerBounds {a, c} = {⊥}`. -/
def IsWeaklySectionSemiComplemented (P : Type*) [PartialOrder P] [OrderBot P] : Prop :=
  ∀ ⦃a b : P⦄, a < b → ∃ c : P, ⊥ < c ∧ c ≤ b ∧ lowerBounds {a, c} = {⊥}

/-- Definitional unfolding of `Order.IsWeaklySectionSemiComplemented`. -/
theorem isWeaklySectionSemiComplemented_def (P : Type*) [PartialOrder P] [OrderBot P] :
    IsWeaklySectionSemiComplemented P =
      (∀ ⦃a b : P⦄, a < b → ∃ c : P, ⊥ < c ∧ c ≤ b ∧ lowerBounds {a, c} = {⊥}) := by
  rfl

/-- Logical characterization of `Order.IsWeaklySectionSemiComplemented`. -/
@[grind =]
theorem isWeaklySectionSemiComplemented_iff (P : Type*) [PartialOrder P] [OrderBot P] :
    IsWeaklySectionSemiComplemented P ↔
      ∀ a b : P, a < b → ∃ c : P, ⊥ < c ∧ c ≤ b ∧ lowerBounds {a, c} = {⊥} := by
  rfl

/-- A poset `P` with `⊥` is *section semi-complemented* if whenever `¬ b ≤ a`, there exists
`c : P` with `⊥ < c ≤ b` and `lowerBounds {a, c} = {⊥}`. -/
def IsSectionSemiComplemented (P : Type*) [PartialOrder P] [OrderBot P] : Prop :=
  ∀ ⦃a b : P⦄, ¬ b ≤ a → ∃ c : P, ⊥ < c ∧ c ≤ b ∧ lowerBounds {a, c} = {⊥}

/-- Definitional unfolding of `Order.IsSectionSemiComplemented`. -/
theorem isSectionSemiComplemented_def (P : Type*) [PartialOrder P] [OrderBot P] :
    IsSectionSemiComplemented P =
      (∀ ⦃a b : P⦄, ¬ b ≤ a → ∃ c : P, ⊥ < c ∧ c ≤ b ∧ lowerBounds {a, c} = {⊥}) := by
  rfl

/-- Logical characterization of `Order.IsSectionSemiComplemented`. -/
@[grind =]
theorem isSectionSemiComplemented_iff (P : Type*) [PartialOrder P] [OrderBot P] :
    IsSectionSemiComplemented P ↔
      ∀ a b : P, ¬ b ≤ a → ∃ c : P, ⊥ < c ∧ c ≤ b ∧ lowerBounds {a, c} = {⊥} := by
  rfl

/-- Every section semi-complemented poset is weakly section semi-complemented. -/
theorem IsSectionSemiComplemented.toWeakly {P : Type*} [PartialOrder P] [OrderBot P]
    (h : IsSectionSemiComplemented P) :
    IsWeaklySectionSemiComplemented P :=
  fun _ _ hab ↦ h (not_le_of_gt hab)

/-- Every bounded poset in which every element has a unique complement is weakly section
semi-complemented. -/
theorem isWeaklySectionSemiComplemented_of_unique_compl {P : Type*}
    [PartialOrder P] [BoundedOrder P]
    (hcompl : ∀ x : P, ∃! y : P, IsGLB {x, y} ⊥ ∧ IsLUB {x, y} ⊤) :
    IsWeaklySectionSemiComplemented P := by
  intro a b hab
  obtain ⟨a', ⟨ha'_glb, ha'_lub⟩, _⟩ := hcompl a
  obtain ⟨a'', _, ha''_uniq⟩ := hcompl a'
  have ha_eq : a = a'' := ha''_uniq a ⟨Set.pair_comm a a' ▸ ha'_glb, Set.pair_comm a a' ▸ ha'_lub⟩
  have hne : lowerBounds {a', b} ≠ {⊥} := by
    intro hlb
    have hglb_b : IsGLB {a', b} ⊥ := isGLB_pair_bot_iff_lowerBounds_eq_singleton.mpr hlb
    have hlub_b : IsLUB {a', b} ⊤ := by
      refine ⟨fun x _ ↦ le_top, fun u hu ↦ ha'_lub.2 ?_⟩
      rintro x (hx | hx) <;> rw [hx]
      · exact hab.le.trans (hu (Set.mem_insert_of_mem a' rfl))
      · exact hu (Set.mem_insert a' {b})
    have hba : b = a := (ha''_uniq b ⟨hglb_b, hlub_b⟩).trans ha_eq.symm
    exact hab.ne hba.symm
  have hsub : {⊥} ⊆ lowerBounds {a', b} :=
    Set.singleton_subset_iff.mpr (bot_mem_lowerBounds {a', b})
  obtain ⟨c, hc_mem, hc0⟩ : ∃ c ∈ lowerBounds {a', b}, c ≠ ⊥ := by
    by_contra hnot
    push Not at hnot
    exact hne (Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hnot x hx)) hsub)
  refine ⟨c, bot_lt_iff_ne_bot.mpr hc0, hc_mem (Set.mem_insert_of_mem a' rfl), ?_⟩
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · have hwa' : w ≤ a' := (hw (Set.mem_insert_of_mem a rfl)).trans (hc_mem (Set.mem_insert a' {b}))
    have hw_aa' : w ∈ lowerBounds {a, a'} := by
      rintro x (hx | hx) <;> rw [hx]
      · exact hw (Set.mem_insert a {c})
      · exact hwa'
    exact Set.mem_singleton_iff.mpr (le_bot_iff.mp (ha'_glb.2 hw_aa'))
  · rw [Set.mem_singleton_iff.mp hw]
    exact bot_mem_lowerBounds {a, c}

end SectionSemiComplemented

section AtomsAndWeight

/-- The set of all atoms of a poset `P` with `⊥`. -/
def atoms (P : Type*) [PartialOrder P] [OrderBot P] : Set P :=
  {a : P | IsAtom a}

/-- Definitional unfolding of `Order.atoms`. -/
theorem atoms_def (P : Type*) [PartialOrder P] [OrderBot P] :
    atoms P = {a : P | IsAtom a} := by
  rfl

/-- Membership characterization for `Order.atoms`. -/
@[simp, grind =]
theorem mem_atoms_iff {P : Type*} [PartialOrder P] [OrderBot P] {a : P} :
    a ∈ atoms P ↔ IsAtom a := by
  rfl

/-- The set of all atoms lying below an element `x : P`. -/
def atomsBelow (P : Type*) [PartialOrder P] [OrderBot P] (x : P) : Set P :=
  {a : P | IsAtom a ∧ a ≤ x}

/-- Definitional unfolding of `Order.atomsBelow`. -/
theorem atomsBelow_def (P : Type*) [PartialOrder P] [OrderBot P] (x : P) :
    atomsBelow P x = {a : P | IsAtom a ∧ a ≤ x} := by
  rfl

/-- Membership characterization for `Order.atomsBelow`. -/
@[simp, grind =]
theorem mem_atomsBelow_iff {P : Type*} [PartialOrder P] [OrderBot P] {x a : P} :
    a ∈ atomsBelow P x ↔ IsAtom a ∧ a ≤ x := by
  rfl

/-- Every atom below `x` belongs to `Order.atoms P`. -/
theorem atomsBelow_subset_atoms {P : Type*} [PartialOrder P] [OrderBot P] (x : P) :
    atomsBelow P x ⊆ atoms P :=
  fun _ h ↦ h.1

/-- `Order.atomsBelow P ⊤` equals `Order.atoms P`. -/
@[simp, grind =]
theorem atomsBelow_top (P : Type*) [PartialOrder P] [BoundedOrder P] :
    atomsBelow P ⊤ = atoms P := by
  ext a
  simp [le_top]

/-- `Order.atomsBelow P ⊥` is empty. -/
@[simp, grind =]
theorem atomsBelow_bot (P : Type*) [PartialOrder P] [OrderBot P] :
    atomsBelow P ⊥ = ∅ := by
  ext a
  simp only [mem_atomsBelow_iff, le_bot_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro ha hbot
  exact ha.ne_bot hbot

/-- Monotonicity of `Order.atomsBelow`. -/
theorem atomsBelow_mono {P : Type*} [PartialOrder P] [OrderBot P] {a b : P} (h : a ≤ b) :
    atomsBelow P a ⊆ atomsBelow P b :=
  fun _ hc ↦ ⟨hc.1, hc.2.trans h⟩

/-- For an atom `a : P`, `Order.atomsBelow P a = {a}`. -/
@[simp, grind =]
theorem atomsBelow_isAtom {P : Type*} [PartialOrder P] [OrderBot P] {a : P} (ha : IsAtom a) :
    atomsBelow P a = {a} := by
  ext q
  simp only [mem_atomsBelow_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hq, hqa⟩ ↦ (ha.le_iff_eq hq.ne_bot).mp hqa, fun h ↦ by rw [h]; exact ⟨ha, le_rfl⟩⟩

/-- The *atomic weight* of an element `x : P`: the cardinality `(Order.atomsBelow P x).ncard`. -/
noncomputable def weight (P : Type*) [PartialOrder P] [OrderBot P] (x : P) : ℕ :=
  (atomsBelow P x).ncard

/-- Definitional unfolding of `Order.weight`. -/
theorem weight_def (P : Type*) [PartialOrder P] [OrderBot P] (x : P) :
    weight P x = (atomsBelow P x).ncard := by
  rfl

/-- `Order.weight P ⊥ = 0`. -/
@[simp, grind =]
theorem weight_bot (P : Type*) [PartialOrder P] [OrderBot P] :
    weight P ⊥ = 0 := by
  rw [weight_def, atomsBelow_bot, Set.ncard_empty]

/-- `Order.weight P ⊤ = (Order.atoms P).ncard`. -/
theorem weight_top (P : Type*) [PartialOrder P] [BoundedOrder P] :
    weight P ⊤ = (atoms P).ncard := by
  rw [weight_def, atomsBelow_top]

/-- Every atom has weight `1`. -/
theorem weight_isAtom {P : Type*} [PartialOrder P] [OrderBot P] {a : P} (ha : IsAtom a) :
    weight P a = 1 := by
  rw [weight_def, atomsBelow_isAtom ha, Set.ncard_singleton]

/-- Monotonicity of `Order.weight` when `(Order.atomsBelow P b).Finite`. -/
theorem weight_mono_of_finite {P : Type*} [PartialOrder P] [OrderBot P] {a b : P}
    (h : a ≤ b) (hb : (atomsBelow P b).Finite) :
    weight P a ≤ weight P b := by
  rw [weight_def, weight_def]
  exact Set.ncard_le_ncard (atomsBelow_mono h) hb

/-- Monotonicity of `Order.weight` in a finite poset. -/
theorem weight_mono {P : Type*} [PartialOrder P] [OrderBot P] [Finite P] {a b : P} (h : a ≤ b) :
    weight P a ≤ weight P b :=
  weight_mono_of_finite h (Set.toFinite _)

/-- If a finite bounded poset has two distinct atoms `p ≠ q`, then `2 ≤ Order.weight P ⊤`. -/
theorem two_le_weight_top_of_exists_ne_isAtom {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] {p q : P} (hp : IsAtom p) (hq : IsAtom q) (hpq : p ≠ q) :
    2 ≤ weight P ⊤ := by
  rw [weight_top, ← Set.ncard_pair hpq]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro x (rfl | rfl) <;> assumption

end AtomsAndWeight

end Order

namespace BooleanPoset

section SectionSemiAndAtomistic

variable {P : Type*} [BooleanPoset P]

/-- Every Boolean poset is section semi-complemented. -/
theorem isSectionSemiComplemented : Order.IsSectionSemiComplemented P := by
  intro a b hba
  have hne : lowerBounds {aᶜ, b} ≠ {⊥} := by
    intro hlb
    rw [Set.pair_comm, lowerBounds_pair_eq_bot_iff_le_compl, Orthoposet.compl_compl] at hlb
    exact hba hlb
  have hsub : {⊥} ⊆ lowerBounds {aᶜ, b} :=
    Set.singleton_subset_iff.mpr (bot_mem_lowerBounds {aᶜ, b})
  obtain ⟨c, hc_mem, hc0⟩ : ∃ c ∈ lowerBounds {aᶜ, b}, c ≠ ⊥ := by
    by_contra hnot
    push Not at hnot
    exact hne (Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hnot x hx)) hsub)
  refine ⟨c, bot_lt_iff_ne_bot.mpr hc0, hc_mem (Set.mem_insert_of_mem aᶜ rfl), ?_⟩
  rw [Set.pair_comm, lowerBounds_pair_eq_bot_iff_le_compl]
  exact hc_mem (Set.mem_insert aᶜ {b})

/-- Every Boolean poset is weakly section semi-complemented. -/
theorem isWeaklySectionSemiComplemented : Order.IsWeaklySectionSemiComplemented P :=
  isSectionSemiComplemented.toWeakly

/-- Every atomic Boolean poset is atomistic. -/
theorem isAtomistic [IsAtomic P] : IsAtomistic P := by
  refine ⟨fun b ↦ ⟨Order.atomsBelow P b, ⟨fun _ ha ↦ ha.2, fun u hu ↦ ?_⟩, fun _ ha ↦ ha.1⟩⟩
  by_contra hbu
  obtain ⟨c, hc0, hcb, hlb⟩ := isSectionSemiComplemented hbu
  obtain ⟨a, ha, hac⟩ := (eq_bot_or_exists_atom_le c).resolve_left hc0.ne'
  have hau : a ≤ u := hu ⟨ha, hac.trans hcb⟩
  have ha_mem : a ∈ lowerBounds {u, c} := by
    rintro x (rfl | rfl) <;> assumption
  rw [hlb, Set.mem_singleton_iff] at ha_mem
  exact ha.ne_bot ha_mem

/-- Every Boolean poset with descending chain condition (`WellFoundedLT`) is atomistic. -/
theorem isAtomistic_of_wellFoundedLT [WellFoundedLT P] : IsAtomistic P :=
  isAtomistic

/-- Every finite Boolean poset is atomistic. -/
theorem isAtomistic_of_finite [Finite P] : IsAtomistic P :=
  isAtomistic

end SectionSemiAndAtomistic

section WeightCalculus

variable {P : Type*} [BooleanPoset P]

/-- In any Boolean poset, the atoms below `xᶜ` are precisely the atoms not below `x`. -/
theorem atomsBelow_compl (x : P) :
    Order.atomsBelow P xᶜ = Order.atoms P \ Order.atomsBelow P x := by
  ext p
  simp only [Order.mem_atomsBelow_iff, Order.mem_atoms_iff, Set.mem_sdiff, not_and]
  refine ⟨fun ⟨hp, hpxc⟩ ↦ ⟨hp, fun _ hpx ↦ ?_⟩, fun ⟨hp, hnot⟩ ↦ ⟨hp, ?_⟩⟩
  · have hpmem : p ∈ lowerBounds {x, xᶜ} := by
      rintro y (rfl | rfl) <;> assumption
    rw [lowerBounds_compl x, Set.mem_singleton_iff] at hpmem
    exact hp.ne_bot hpmem
  · rw [← lowerBounds_pair_eq_bot_iff_le_compl, Set.pair_comm]
    exact Order.lowerBounds_pair_eq_bot_of_isAtom_of_not_le hp (hnot hp)

/-- In a finite Boolean poset, `Order.weight P x + Order.weight P xᶜ = Order.weight P ⊤`. -/
theorem weight_add_weight_compl [Finite P] (x : P) :
    Order.weight P x + Order.weight P xᶜ = Order.weight P ⊤ := by
  rw [Order.weight_def, Order.weight_def, Order.weight_top, atomsBelow_compl, add_comm]
  exact Set.ncard_sdiff_add_ncard_of_subset (Order.atomsBelow_subset_atoms x) (Set.toFinite _)

/-- In a finite Boolean poset `P`, `y = xᶜ` if and only if
`Order.weight P y = Order.weight P ⊤ - Order.weight P x` and `lowerBounds {x, y} = {⊥}`. -/
theorem weight_compl [Finite P] {x y : P} :
    y = xᶜ ↔
      Order.weight P y = Order.weight P ⊤ - Order.weight P x ∧ lowerBounds {x, y} = {⊥} := by
  refine ⟨fun hy ↦ ?_, fun ⟨hwt, hlb⟩ ↦ ?_⟩
  · subst hy
    refine ⟨?_, lowerBounds_compl x⟩
    have hsum := weight_add_weight_compl x
    omega
  · have hyxc : y ≤ xᶜ :=
      lowerBounds_pair_eq_bot_iff_le_compl.mp (Set.pair_comm x y ▸ hlb)
    have hsub : Order.atomsBelow P y ⊆ Order.atomsBelow P xᶜ :=
      Order.atomsBelow_mono hyxc
    have hcard_eq : Order.weight P xᶜ = Order.weight P y := by
      have hsum := weight_add_weight_compl x
      have hle : Order.weight P x ≤ Order.weight P ⊤ :=
        Order.weight_mono le_top
      omega
    have hatoms_eq : Order.atomsBelow P y = Order.atomsBelow P xᶜ :=
      Set.eq_of_subset_of_ncard_le hsub hcard_eq.le (Set.toFinite _)
    have hglb : IsGLB {x, y} ⊥ :=
      Order.isGLB_pair_bot_iff_lowerBounds_eq_singleton.mpr hlb
    have hlub : IsLUB {x, y} ⊤ := by
      refine ⟨fun z _ ↦ le_top, fun u hu ↦ ?_⟩
      have hu_atoms : u ∈ upperBounds {a : P | IsAtom a} := by
        intro p hp
        classical
        by_cases hpx : p ≤ x
        · exact hpx.trans (hu (Set.mem_insert x {y}))
        · have hp_xc : p ∈ Order.atomsBelow P xᶜ := by
            rw [atomsBelow_compl]
            exact ⟨hp, fun hmem ↦ hpx hmem.2⟩
          rw [← hatoms_eq] at hp_xc
          exact hp_xc.2.trans (hu (Set.mem_insert_of_mem x rfl))
      have _ := isAtomistic_of_finite (P := P)
      exact isLUB_atoms_top.2 hu_atoms
    exact eq_compl_of_isGLB_of_isLUB hglb hlub

/-- In a finite Boolean poset, atomic weight is strictly monotone. -/
theorem weight_lt_of_lt [Finite P] {a b : P} (h : a < b) :
    Order.weight P a < Order.weight P b := by
  obtain ⟨c, hc0, hcb, hlb⟩ := isSectionSemiComplemented (not_le_of_gt h)
  obtain ⟨p, hp, hpc⟩ := (eq_bot_or_exists_atom_le c).resolve_left hc0.ne'
  have hpb : p ∈ Order.atomsBelow P b := ⟨hp, hpc.trans hcb⟩
  have hpa : p ∉ Order.atomsBelow P a := by
    intro hmem
    have hpmem : p ∈ lowerBounds {a, c} := by
      rintro x (rfl | rfl) <;> [exact hmem.2; exact hpc]
    rw [hlb, Set.mem_singleton_iff] at hpmem
    exact hp.ne_bot hpmem
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  exact ⟨Order.atomsBelow_mono h.le, fun hsub ↦ hpa (hsub hpb)⟩

/-- `Order.weight P` is strictly monotone on any finite Boolean poset. -/
theorem weight_strictMono [Finite P] : StrictMono (Order.weight P) :=
  fun _ _ h ↦ weight_lt_of_lt h

private lemma natCard_ge_four_of_inj {P : Type*} [Finite P] (f : Fin 4 → P)
    (hfinj : Function.Injective f) :
    4 ≤ Nat.card P := by
  rw [← Set.ncard_univ, ← Nat.card_fin 4, ← Set.ncard_range_of_injective hfinj]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- A finite Boolean poset has at least `2` atoms if and only if it has at least `4` elements. -/
theorem two_le_card_atoms_iff_four_le_card [Finite P] :
    2 ≤ (Order.atoms P).ncard ↔ 4 ≤ Nat.card P := by
  refine ⟨fun h2 ↦ ?_, fun h4 ↦ ?_⟩
  · have h1 : (1 : ℕ∞) < (Order.atoms P).encard := by
      rw [← Set.coe_ncard_eq_encard]
      exact_mod_cast (by omega : 1 < (Order.atoms P).ncard)
    obtain ⟨p, q, hp, hq, hpq⟩ := Set.one_lt_encard_iff.mp h1
    rw [Order.mem_atoms_iff] at hp hq
    have hbot_top : (⊥ : P) ≠ ⊤ := fun h ↦ hp.ne_bot (le_bot_iff.mp (h ▸ (le_top : p ≤ ⊤)))
    have hp_top : p ≠ ⊤ := fun h ↦
      hpq ((hp.le_iff_eq hq.ne_bot).mp (le_top.trans_eq h.symm)).symm
    have hq_top : q ≠ ⊤ := fun h ↦
      hpq ((hq.le_iff_eq hp.ne_bot).mp (le_top.trans_eq h.symm))
    let f : Fin 4 → P := fun i ↦ match i with
      | ⟨0, _⟩ => ⊥
      | ⟨1, _⟩ => p
      | ⟨2, _⟩ => q
      | ⟨3, _⟩ => ⊤
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first
        | decide
        | exact absurd hij hbot_top
        | exact absurd hij.symm hbot_top
        | exact absurd hij hp.ne_bot.symm
        | exact absurd hij.symm hp.ne_bot.symm
        | exact absurd hij hq.ne_bot.symm
        | exact absurd hij.symm hq.ne_bot.symm
        | exact absurd hij hpq
        | exact absurd hij.symm hpq
        | exact absurd hij hp_top
        | exact absurd hij.symm hp_top
        | exact absurd hij hq_top
        | exact absurd hij.symm hq_top
    exact natCard_ge_four_of_inj f hfinj
  · have h1 : 1 < Nat.card P := by omega
    have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp h1
    by_contra hlt
    obtain ⟨q, hq⟩ := IsAtomic.exists_atom (α := P)
    have hall_eq : ∀ r : P, IsAtom r → r = q := by
      intro r hr
      by_contra hrq
      have h2 : 2 ≤ (Order.atoms P).ncard := by
        rw [← Set.ncard_pair hrq]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro x (rfl | rfl) <;> assumption
      exact hlt h2
    have hatoms_eq : {a : P | IsAtom a} = {q} := by
      ext r
      exact ⟨hall_eq r, fun h ↦ h ▸ hq⟩
    have _ := isAtomistic_of_finite (P := P)
    have hq_lub := isLUB_atoms_top (α := P)
    rw [hatoms_eq] at hq_lub
    have hq_top : q = ⊤ := isLUB_singleton.unique hq_lub
    have huniv : (Set.univ : Set P) ⊆ {⊥, ⊤} := by
      intro x _
      rcases eq_bot_or_exists_atom_le x with rfl | ⟨r, hr, hrx⟩
      · exact Set.mem_insert ⊥ {⊤}
      · rw [hall_eq r hr, hq_top, top_le_iff] at hrx
        rw [hrx]
        exact Set.mem_insert_of_mem ⊥ rfl
    have hle2 : Nat.card P ≤ 2 := by
      rw [← Set.ncard_univ]
      calc (Set.univ : Set P).ncard
        _ ≤ ({⊥, ⊤} : Set P).ncard := Set.ncard_le_ncard huniv (Set.toFinite _)
        _ ≤ ({⊤} : Set P).ncard + 1 := Set.ncard_insert_le ⊥ {⊤}
        _ = 2 := by rw [Set.ncard_singleton]
    omega

/-- Fintype cardinality variant of `BooleanPoset.two_le_card_atoms_iff_four_le_card`. -/
theorem two_le_card_atoms_iff_four_le_fintypeCard [Fintype P] :
    2 ≤ (Order.atoms P).ncard ↔ 4 ≤ Fintype.card P := by
  simpa only [Nat.card_eq_fintype_card] using two_le_card_atoms_iff_four_le_card (P := P)

/-- A finite Boolean poset has `2 ≤ Order.weight P ⊤` if and only if `4 ≤ Nat.card P`. -/
theorem two_le_weight_top_iff_four_le_card [Finite P] :
    2 ≤ Order.weight P ⊤ ↔ 4 ≤ Nat.card P := by
  rw [Order.weight_top]
  exact two_le_card_atoms_iff_four_le_card

/-- A finite Boolean poset has a nonempty zero-divisor graph vertex set if and only if
`2 ≤ Order.weight P ⊤`. -/
theorem nonempty_zeroDivisorVertex_iff_two_le_weight_top [Finite P] :
    Nonempty (Order.ZeroDivisorVertex P) ↔ 2 ≤ Order.weight P ⊤ := by
  rw [two_le_weight_top_iff_four_le_card]
  refine ⟨fun ⟨u⟩ ↦ ?_, fun h4 ↦ ?_⟩
  · have hu := mem_zeroDivisorVertex_sdiff_iff.mp u.2
    have hbot_top : (⊥ : P) ≠ ⊤ := fun h ↦
      hu.1 (le_bot_iff.mp ((le_top : u.1 ≤ ⊤).trans_eq h.symm))
    have huc0 : u.1ᶜ ≠ ⊥ := mt compl_eq_bot.mp hu.2
    have huc1 : u.1ᶜ ≠ ⊤ := mt compl_eq_top.mp hu.1
    have hu_uc : u.1 ≠ u.1ᶜ := fun h ↦ hu.1 (le_compl_self_iff.mp h.le)
    let f : Fin 4 → P := fun i ↦ match i with
      | ⟨0, _⟩ => ⊥
      | ⟨1, _⟩ => u.1
      | ⟨2, _⟩ => u.1ᶜ
      | ⟨3, _⟩ => ⊤
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first
        | decide
        | exact absurd hij hbot_top
        | exact absurd hij.symm hbot_top
        | exact absurd hij hu.1.symm
        | exact absurd hij.symm hu.1.symm
        | exact absurd hij huc0.symm
        | exact absurd hij.symm huc0.symm
        | exact absurd hij hu_uc
        | exact absurd hij.symm hu_uc
        | exact absurd hij hu.2
        | exact absurd hij.symm hu.2
        | exact absurd hij huc1
        | exact absurd hij.symm huc1
    exact natCard_ge_four_of_inj f hfinj
  · have h2 : 2 ≤ (Order.atoms P).ncard := two_le_card_atoms_iff_four_le_card.mpr h4
    have h1 : (1 : ℕ∞) < (Order.atoms P).encard := by
      rw [← Set.coe_ncard_eq_encard]
      exact_mod_cast (by omega : 1 < (Order.atoms P).ncard)
    obtain ⟨p, q, hp, hq, hpq⟩ := Set.one_lt_encard_iff.mp h1
    rw [Order.mem_atoms_iff] at hp hq
    have hp_top : p ≠ ⊤ := fun h ↦
      hpq ((hp.le_iff_eq hq.ne_bot).mp ((le_top : q ≤ ⊤).trans_eq h.symm)).symm
    exact ⟨⟨p, mem_zeroDivisorVertex_sdiff_iff.mpr ⟨hp.ne_bot, hp_top⟩⟩⟩

end WeightCalculus

end BooleanPoset

/-! ### Product posets with trivial zero-divisors and concrete examples -/

namespace Order

section ProductZeroDivisorGraph

private lemma prod_pair_lowerBounds_eq_bot_iff {P₁ P₂ : Type*} [PartialOrder P₁] [OrderBot P₁]
    [PartialOrder P₂] [OrderBot P₂] (a b : P₁ × P₂) :
    lowerBounds {a, b} = {⊥} ↔
      lowerBounds {a.1, b.1} = {⊥} ∧ lowerBounds {a.2, b.2} = {⊥} := by
  rw [lowerBounds_prod_pair]
  have hbot : ({(⊥ : P₁ × P₂)} : Set (P₁ × P₂)) = {⊥} ×ˢ {⊥} := by
    ext ⟨x, y⟩
    simp [Prod.ext_iff]
  rw [hbot]
  refine ⟨fun h ↦ ⟨Set.Subset.antisymm (fun x hx ↦ ?_) ?_,
      Set.Subset.antisymm (fun y hy ↦ ?_) ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · have hmem : (x, (⊥ : P₂)) ∈ lowerBounds {a.1, b.1} ×ˢ lowerBounds {a.2, b.2} :=
      ⟨hx, bot_mem_lowerBounds _⟩
    rw [h, Set.mem_prod, Set.mem_singleton_iff] at hmem
    exact Set.mem_singleton_iff.mpr hmem.1
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact bot_mem_lowerBounds _
  · have hmem : ((⊥ : P₁), y) ∈ lowerBounds {a.1, b.1} ×ˢ lowerBounds {a.2, b.2} :=
      ⟨bot_mem_lowerBounds _, hy⟩
    rw [h, Set.mem_prod, Set.mem_singleton_iff] at hmem
    exact Set.mem_singleton_iff.mpr hmem.2
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact bot_mem_lowerBounds _

private lemma mem_zeroDivisorVertex_prod_iff {P₁ P₂ : Type*} [PartialOrder P₁] [OrderBot P₁]
    [Nontrivial P₁] [PartialOrder P₂] [OrderBot P₂] [Nontrivial P₂]
    (hZ₁ : zeroDivisors P₁ = {⊥}) (hZ₂ : zeroDivisors P₂ = {⊥}) {a : P₁ × P₂} :
    a ∈ zeroDivisors (P₁ × P₂) \ {⊥} ↔
      (a.1 ≠ ⊥ ∧ a.2 = ⊥) ∨ (a.1 = ⊥ ∧ a.2 ≠ ⊥) := by
  rw [mem_zeroDivisorVertex_iff]
  refine ⟨fun ⟨ha0, b, hb0, hlb⟩ ↦ ?_, ?_⟩
  · rw [prod_pair_lowerBounds_eq_bot_iff] at hlb
    have hbc : b.1 ≠ ⊥ ∨ b.2 ≠ ⊥ := by
      by_contra h
      push Not at h
      exact hb0 (Prod.ext h.1 h.2)
    have hac : a.1 ≠ ⊥ ∨ a.2 ≠ ⊥ := by
      by_contra h
      push Not at h
      exact ha0 (Prod.ext h.1 h.2)
    rcases hbc with hb1 | hb2
    · have ha1 : a.1 ∈ zeroDivisors P₁ := ⟨b.1, hb1, hlb.1⟩
      rw [hZ₁, Set.mem_singleton_iff] at ha1
      exact Or.inr ⟨ha1, hac.resolve_left (not_not.mpr ha1)⟩
    · have ha2 : a.2 ∈ zeroDivisors P₂ := ⟨b.2, hb2, hlb.2⟩
      rw [hZ₂, Set.mem_singleton_iff] at ha2
      exact Or.inl ⟨hac.resolve_right (not_not.mpr ha2), ha2⟩
  · rintro (⟨ha1, ha2⟩ | ⟨ha1, ha2⟩)
    · obtain ⟨y, hy⟩ := exists_ne (⊥ : P₂)
      refine ⟨fun h ↦ ha1 (congrArg Prod.fst h), (⊥, y),
        fun h ↦ hy (congrArg Prod.snd h), (prod_pair_lowerBounds_eq_bot_iff a (⊥, y)).mpr ?_⟩
      rw [ha2]
      exact ⟨lowerBounds_pair_bot_right a.1, lowerBounds_pair_bot_left y⟩
    · obtain ⟨x, hx⟩ := exists_ne (⊥ : P₁)
      refine ⟨fun h ↦ ha2 (congrArg Prod.snd h), (x, ⊥),
        fun h ↦ hx (congrArg Prod.fst h), (prod_pair_lowerBounds_eq_bot_iff a (x, ⊥)).mpr ?_⟩
      rw [ha1]
      exact ⟨lowerBounds_pair_bot_left x, lowerBounds_pair_bot_right a.2⟩

/-- For nontrivial bounded-below posets `P₁` and `P₂` satisfying `zeroDivisors P₁ = {⊥}` and
`zeroDivisors P₂ = {⊥}`, the zero-divisor graph of the product `P₁ × P₂` is isomorphic to the
complete bipartite graph on `{x : P₁ // x ≠ ⊥}` and `{y : P₂ // y ≠ ⊥}`. -/
noncomputable def posetZeroDivisorGraphProdIso {P₁ P₂ : Type*}
    [PartialOrder P₁] [OrderBot P₁] [Nontrivial P₁]
    [PartialOrder P₂] [OrderBot P₂] [Nontrivial P₂]
    (hZ₁ : zeroDivisors P₁ = {⊥}) (hZ₂ : zeroDivisors P₂ = {⊥}) :
    posetZeroDivisorGraph (P₁ × P₂) ≃g
      completeBipartiteGraph {x : P₁ // x ≠ ⊥} {y : P₂ // y ≠ ⊥} := by
  classical
  let toFun : ZeroDivisorVertex (P₁ × P₂) → {x : P₁ // x ≠ ⊥} ⊕ {y : P₂ // y ≠ ⊥} :=
    fun u ↦ if h : u.1.1 = ⊥ then
      Sum.inr ⟨u.1.2, fun h2 ↦ u.ne_bot (Prod.ext h h2)⟩
    else
      Sum.inl ⟨u.1.1, h⟩
  let invFun : {x : P₁ // x ≠ ⊥} ⊕ {y : P₂ // y ≠ ⊥} → ZeroDivisorVertex (P₁ × P₂)
    | Sum.inl x => ⟨(x.1, ⊥), (mem_zeroDivisorVertex_prod_iff hZ₁ hZ₂).mpr (Or.inl ⟨x.2, rfl⟩)⟩
    | Sum.inr y => ⟨(⊥, y.1), (mem_zeroDivisorVertex_prod_iff hZ₁ hZ₂).mpr (Or.inr ⟨rfl, y.2⟩)⟩
  have hleft : ∀ u : ZeroDivisorVertex (P₁ × P₂), invFun (toFun u) = u := by
    intro u
    dsimp [toFun]
    split_ifs with h
    · exact Subtype.ext (Prod.ext h.symm rfl)
    · have hu := (mem_zeroDivisorVertex_prod_iff hZ₁ hZ₂).mp u.2
      have h2 : u.1.2 = ⊥ := (hu.resolve_right fun h' ↦ h h'.1).2
      exact Subtype.ext (Prod.ext rfl h2.symm)
  have hright : ∀ a : {x : P₁ // x ≠ ⊥} ⊕ {y : P₂ // y ≠ ⊥}, toFun (invFun a) = a := by
    rintro (x | y)
    · dsimp [invFun, toFun]
      split_ifs with hx
      · exact absurd hx x.2
      · rfl
    · dsimp [invFun, toFun]
      split_ifs with hy
      · rfl
      · exact absurd rfl hy
  have hinv_adj : ∀ a b : {x : P₁ // x ≠ ⊥} ⊕ {y : P₂ // y ≠ ⊥},
      (posetZeroDivisorGraph (P₁ × P₂)).Adj (invFun a) (invFun b) ↔
        (completeBipartiteGraph {x : P₁ // x ≠ ⊥} {y : P₂ // y ≠ ⊥}).Adj a b := by
    rintro (x₁ | y₁) (x₂ | y₂)
    · rw [posetZeroDivisorGraph_adj_iff_lowerBounds]
      simp only [invFun, prod_pair_lowerBounds_eq_bot_iff, lowerBounds_pair_bot_left, and_true,
        completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl]
      refine ⟨fun hlb ↦ ?_, fun h ↦ by simp at h⟩
      have hmem : x₁.1 ∈ zeroDivisors P₁ := ⟨x₂.1, x₂.2, hlb⟩
      rw [hZ₁, Set.mem_singleton_iff] at hmem
      exact absurd hmem x₁.2
    · rw [posetZeroDivisorGraph_adj_iff_lowerBounds, prod_pair_lowerBounds_eq_bot_iff]
      dsimp [invFun]
      rw [lowerBounds_pair_bot_right, lowerBounds_pair_bot_left]
      simp
    · rw [posetZeroDivisorGraph_adj_iff_lowerBounds, prod_pair_lowerBounds_eq_bot_iff]
      dsimp [invFun]
      rw [lowerBounds_pair_bot_left, lowerBounds_pair_bot_right]
      simp
    · rw [posetZeroDivisorGraph_adj_iff_lowerBounds]
      simp only [invFun, prod_pair_lowerBounds_eq_bot_iff, lowerBounds_pair_bot_left, true_and,
        completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr]
      refine ⟨fun hlb ↦ ?_, fun h ↦ by simp at h⟩
      have hmem : y₁.1 ∈ zeroDivisors P₂ := ⟨y₂.1, y₂.2, hlb⟩
      rw [hZ₂, Set.mem_singleton_iff] at hmem
      exact absurd hmem y₁.2
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun {u v} ↦ ?_⟩
  calc (completeBipartiteGraph {x : P₁ // x ≠ ⊥} {y : P₂ // y ≠ ⊥}).Adj (toFun u) (toFun v)
    _ ↔ (posetZeroDivisorGraph (P₁ × P₂)).Adj (invFun (toFun u)) (invFun (toFun v)) :=
        (hinv_adj (toFun u) (toFun v)).symm
    _ ↔ (posetZeroDivisorGraph (P₁ × P₂)).Adj u v := by rw [hleft u, hleft v]

/-- Evaluation of `(Order.posetZeroDivisorGraphProdIso hZ₁ hZ₂).symm` on `Sum.inl x`. -/
@[simp, grind =]
theorem posetZeroDivisorGraphProdIso_symm_apply_inl {P₁ P₂ : Type*}
    [PartialOrder P₁] [OrderBot P₁] [Nontrivial P₁]
    [PartialOrder P₂] [OrderBot P₂] [Nontrivial P₂]
    (hZ₁ : zeroDivisors P₁ = {⊥}) (hZ₂ : zeroDivisors P₂ = {⊥})
    (x : {x : P₁ // x ≠ ⊥}) :
    ((posetZeroDivisorGraphProdIso hZ₁ hZ₂).symm (Sum.inl x)).1 = (x.1, ⊥) := by
  rfl

/-- Evaluation of `(Order.posetZeroDivisorGraphProdIso hZ₁ hZ₂).symm` on `Sum.inr y`. -/
@[simp, grind =]
theorem posetZeroDivisorGraphProdIso_symm_apply_inr {P₁ P₂ : Type*}
    [PartialOrder P₁] [OrderBot P₁] [Nontrivial P₁]
    [PartialOrder P₂] [OrderBot P₂] [Nontrivial P₂]
    (hZ₁ : zeroDivisors P₁ = {⊥}) (hZ₂ : zeroDivisors P₂ = {⊥})
    (y : {y : P₂ // y ≠ ⊥}) :
    ((posetZeroDivisorGraphProdIso hZ₁ hZ₂).symm (Sum.inr y)).1 = (⊥, y.1) := by
  rfl

/-- Evaluation of `Order.posetZeroDivisorGraphProdIso` when the first coordinate is nonzero. -/
theorem posetZeroDivisorGraphProdIso_apply_of_fst_ne {P₁ P₂ : Type*}
    [PartialOrder P₁] [OrderBot P₁] [Nontrivial P₁]
    [PartialOrder P₂] [OrderBot P₂] [Nontrivial P₂]
    (hZ₁ : zeroDivisors P₁ = {⊥}) (hZ₂ : zeroDivisors P₂ = {⊥})
    {u : ZeroDivisorVertex (P₁ × P₂)} (hx : u.1.1 ≠ ⊥) :
    posetZeroDivisorGraphProdIso hZ₁ hZ₂ u = Sum.inl ⟨u.1.1, hx⟩ := by
  have hy : u.1.2 = ⊥ :=
    ((mem_zeroDivisorVertex_prod_iff hZ₁ hZ₂).mp u.2 |>.resolve_right fun h' ↦ hx h'.1).2
  have hu_eq : u = (posetZeroDivisorGraphProdIso hZ₁ hZ₂).symm (Sum.inl ⟨u.1.1, hx⟩) := by
    apply Subtype.ext
    rw [posetZeroDivisorGraphProdIso_symm_apply_inl]
    exact Prod.ext rfl hy
  conv_lhs => rw [hu_eq]
  exact (posetZeroDivisorGraphProdIso hZ₁ hZ₂).apply_symm_apply _

/-- Evaluation of `Order.posetZeroDivisorGraphProdIso` when the first coordinate is `⊥`. -/
theorem posetZeroDivisorGraphProdIso_apply_of_fst_eq {P₁ P₂ : Type*}
    [PartialOrder P₁] [OrderBot P₁] [Nontrivial P₁]
    [PartialOrder P₂] [OrderBot P₂] [Nontrivial P₂]
    (hZ₁ : zeroDivisors P₁ = {⊥}) (hZ₂ : zeroDivisors P₂ = {⊥})
    {u : ZeroDivisorVertex (P₁ × P₂)} (hx : u.1.1 = ⊥) :
    posetZeroDivisorGraphProdIso hZ₁ hZ₂ u =
      Sum.inr ⟨u.1.2, fun hy ↦ u.ne_bot (Prod.ext hx hy)⟩ := by
  have hu_eq : u = (posetZeroDivisorGraphProdIso hZ₁ hZ₂).symm
      (Sum.inr ⟨u.1.2, fun hy ↦ u.ne_bot (Prod.ext hx hy)⟩) := by
    apply Subtype.ext
    rw [posetZeroDivisorGraphProdIso_symm_apply_inr]
    exact Prod.ext hx rfl
  conv_lhs => rw [hu_eq]
  exact (posetZeroDivisorGraphProdIso hZ₁ hZ₂).apply_symm_apply _

/-- Existence of the complete-bipartite graph isomorphism for `Order.posetZeroDivisorGraph` on a
product of nontrivial zero-divisor-trivial posets. -/
theorem posetZeroDivisorGraph_prod_iso_completeBipartite {P₁ P₂ : Type*}
    [PartialOrder P₁] [OrderBot P₁] [Nontrivial P₁]
    [PartialOrder P₂] [OrderBot P₂] [Nontrivial P₂]
    (hZ₁ : zeroDivisors P₁ = {⊥}) (hZ₂ : zeroDivisors P₂ = {⊥}) :
    Nonempty (posetZeroDivisorGraph (P₁ × P₂) ≃g
      completeBipartiteGraph {x : P₁ // x ≠ ⊥} {y : P₂ // y ≠ ⊥}) :=
  ⟨posetZeroDivisorGraphProdIso hZ₁ hZ₂⟩

end ProductZeroDivisorGraph

/-! ### Non-vacuity and separation witnesses -/

namespace Fin4CardNeTwo

/-- Singleton element `{i}` in `Order.Fin4CardNeTwo`. -/
def singletonEl (i : Fin 4) : Fin4CardNeTwo :=
  ⟨{i}, by simp⟩

/-- Underlying finset of `Order.Fin4CardNeTwo.singletonEl i`. -/
@[simp, grind =]
theorem singletonEl_val (i : Fin 4) : (singletonEl i).val = {i} := by
  rfl

/-- Every singleton `{i}` in `Order.Fin4CardNeTwo` is an atom. -/
theorem isAtom_singletonEl (i : Fin 4) : IsAtom (singletonEl i) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · intro h
    have hmem : i ∈ (⊥ : Fin4CardNeTwo).val := h ▸ Finset.mem_singleton_self i
    exact Finset.notMem_empty i hmem
  · ext j
    simp only [bot_val, Finset.notMem_empty, iff_false]
    intro hj
    have hjeq : j = i := Finset.mem_singleton.mp (hb.le hj)
    have hbeq : b = singletonEl i := by
      ext k
      refine ⟨fun hk ↦ hb.le hk, fun hk ↦ ?_⟩
      rw [Finset.mem_singleton.mp hk, ← hjeq]
      exact hj
    exact hb.ne hbeq

/-- The atoms of `Order.Fin4CardNeTwo` are precisely the four singletons `{i}` for `i : Fin 4`. -/
theorem atoms_eq :
    atoms Fin4CardNeTwo = Set.range singletonEl := by
  ext a
  simp only [mem_atoms_iff, Set.mem_range]
  refine ⟨fun ha ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isAtom_singletonEl i⟩
  have hne : a.val.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact ha.ne_bot (Fin4CardNeTwo.ext h0)
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, ?_⟩
  have hle : singletonEl i ≤ a := by
    intro j hj
    rwa [Finset.mem_singleton.mp hj]
  exact (ha.le_iff_eq (isAtom_singletonEl i).ne_bot).mp hle

/-- `Order.Fin4CardNeTwo` has top atomic weight `4`. -/
theorem weight_top : weight Fin4CardNeTwo ⊤ = 4 := by
  rw [Order.weight_top, atoms_eq, Set.ncard_range_of_injective]
  · simp
  · intro i j hij
    have hmem : i ∈ (singletonEl j).val :=
      (congrArg Fin4CardNeTwo.val hij) ▸ Finset.mem_singleton_self i
    exact Finset.mem_singleton.mp hmem

/-- `Order.Fin4CardNeTwo` is an atomistic non-lattice Boolean poset. -/
theorem isAtomistic : IsAtomistic Fin4CardNeTwo :=
  BooleanPoset.isAtomistic_of_finite

/-- `Order.Fin4CardNeTwo` is section semi-complemented. -/
theorem isSectionSemiComplemented : IsSectionSemiComplemented Fin4CardNeTwo :=
  BooleanPoset.isSectionSemiComplemented

/-- Every vertex in `Order.posetZeroDivisorGraph Fin4CardNeTwo` has a unique graph
complement. -/
theorem exists_unique_graphComplement (u : ZeroDivisorVertex Fin4CardNeTwo) :
    ∃! v : ZeroDivisorVertex Fin4CardNeTwo,
      SimpleGraph.IsGraphComplement (posetZeroDivisorGraph Fin4CardNeTwo) u v :=
  BooleanPoset.exists_unique_graphComplement u

/-- In `Order.posetZeroDivisorGraph Fin4CardNeTwo`, the coatom `{0}ᶜ = {1, 2, 3}` is an end
vertex whose unique neighbor is the atom `{0}`. -/
theorem compl_singleton0_isEndVertex :
    let u0 : ZeroDivisorVertex Fin4CardNeTwo :=
      ⟨singletonEl 0, BooleanPoset.mem_zeroDivisorVertex_sdiff_iff.mpr
        ⟨(isAtom_singletonEl 0).ne_bot, fun h ↦ by
          have hmem : (1 : Fin 4) ∈ (singletonEl 0).val := by
            rw [h, top_val]
            exact Finset.mem_univ 1
          rw [singletonEl_val, Finset.mem_singleton] at hmem
          exact absurd hmem (by decide)⟩⟩
    let u0c : ZeroDivisorVertex Fin4CardNeTwo :=
      ⟨u0.1ᶜ, BooleanPoset.compl_mem_zeroDivisorVertex u0⟩
    SimpleGraph.IsEndVertex (posetZeroDivisorGraph Fin4CardNeTwo) u0c ∧
      ∀ w : ZeroDivisorVertex Fin4CardNeTwo,
        (posetZeroDivisorGraph Fin4CardNeTwo).Adj u0c w → w = u0 :=
  (BooleanPoset.isAtom_iff_compl_isEndVertex_adj _).mp (isAtom_singletonEl 0)

end Fin4CardNeTwo

section BoolProdWitness

private lemma isAtom_bool_pair_true_false : IsAtom (true, false) := by
  refine ⟨by decide, fun ⟨a, b⟩ hab ↦ ?_⟩
  rcases Prod.lt_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · cases a <;> cases b <;> revert ha hb <;> decide
  · cases a <;> cases b <;> revert ha hb <;> decide

private lemma isAtom_bool_pair_false_true : IsAtom (false, true) := by
  refine ⟨by decide, fun ⟨a, b⟩ hab ↦ ?_⟩
  rcases Prod.lt_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · cases a <;> cases b <;> revert ha hb <;> decide
  · cases a <;> cases b <;> revert ha hb <;> decide

/-- The atoms of `Bool × Bool` are precisely `(true, false)` and `(false, true)`. -/
theorem boolProd_atoms_eq :
    atoms (Bool × Bool) = {(true, false), (false, true)} := by
  ext ⟨a, b⟩
  simp only [mem_atoms_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases a <;> cases b
    · exact absurd rfl h.ne_bot
    · exact Or.inr rfl
    · exact Or.inl rfl
    · have hlt : (true, false) < (true, true) := Prod.lt_iff.mpr (Or.inr ⟨le_rfl, by decide⟩)
      exact absurd (h.2 _ hlt) (by decide)
  · rcases h with h | h <;> rw [h]
    · exact isAtom_bool_pair_true_false
    · exact isAtom_bool_pair_false_true

/-- The Boolean poset `Bool × Bool` has top atomic weight `2`. -/
theorem boolProd_weight_top : weight (Bool × Bool) ⊤ = 2 := by
  rw [weight_top, boolProd_atoms_eq]
  exact Set.ncard_pair (by decide)

private def boolNeBotEquivUnit : {x : Bool // x ≠ ⊥} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨true, by decide⟩
  left_inv x := Subtype.ext (by
    rcases x with ⟨b, hb⟩
    cases b
    · exact absurd rfl hb
    · rfl)
  right_inv _ := rfl

/-- Explicit isomorphism between `Order.posetZeroDivisorGraph (Bool × Bool)` and
`completeBipartiteGraph Unit Unit`. -/
noncomputable def boolProdZeroDivisorGraphIso :
    posetZeroDivisorGraph (Bool × Bool) ≃g completeBipartiteGraph Unit Unit :=
  (posetZeroDivisorGraphProdIso
    (zeroDivisors_eq_singleton_bot_of_linearOrder Bool)
    (zeroDivisors_eq_singleton_bot_of_linearOrder Bool)).trans
    (_root_.SimpleGraph.completeBipartiteGraphCongr boolNeBotEquivUnit boolNeBotEquivUnit)

/-- Evaluation of `Order.boolProdZeroDivisorGraphIso` on a vertex `u`. -/
theorem boolProdZeroDivisorGraphIso_apply (u : ZeroDivisorVertex (Bool × Bool)) :
    boolProdZeroDivisorGraphIso u = if u.1.1 = ⊥ then Sum.inr () else Sum.inl () := by
  dsimp only [boolProdZeroDivisorGraphIso]
  rw [RelIso.trans_apply]
  split_ifs with h
  · rw [posetZeroDivisorGraphProdIso_apply_of_fst_eq _ _ h]
    rfl
  · rw [posetZeroDivisorGraphProdIso_apply_of_fst_ne _ _ h]
    rfl

/-- `Order.posetZeroDivisorGraph (Bool × Bool)` is isomorphic to
`completeBipartiteGraph Unit Unit`. -/
theorem boolProd_posetZeroDivisorGraph_iso_completeBipartite :
    Nonempty (posetZeroDivisorGraph (Bool × Bool) ≃g completeBipartiteGraph Unit Unit) :=
  ⟨boolProdZeroDivisorGraphIso⟩

end BoolProdWitness

end Order

end PaperLib
