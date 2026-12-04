/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.TwistedPartitionMonoid
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Combinatorics.Enumerative.Bell

import PaperLib.Combinatorics.Enumerative.Twelvefold
import PaperLib.GroupTheory.Semigroup.PartitionIdempotent

/-!
# Partition Algebras, Block Decomposition, Partial Permutations, and Embeddings

This module develops the block finset API and partial-permutation (rook) predicate on
`Semigroup.PartitionDiagram X`, together with the foundational algebraic structure of the
**partition algebra** `PaperLib.PartitionAlgebra R ξ X` over an arbitrary commutative semiring `R`
with loop parameter `ξ : R`, proved under standard Lean axioms.

1. **Block Finset API, Bell-number enumeration, and partial permutations**
   (`PaperLib.PartitionDiagram`):
   - `IsPropagatingBlock`, `topNodes`, `botNodes`, `blocks`, `propagatingBlocks`, and
     `rank_eq_card_propagatingBlocks : a.rank = (propagatingBlocks a).card`.
   - Equivalence `finpartitionEquiv` with `Finpartition (Finset.univ : Finset (X ⊕ X))` and exact
     cardinality `card_eq_bell : Fintype.card (PartitionDiagram X) = (2 * Fintype.card X).bell`.
   - Partial-permutation (rook diagram) predicate `IsPartialPerm`, block characterization
     `isPartialPerm_iff_blocks`, and closure under identity, star, and multiplication.
   - Floating-component vanishings (`floatingCount_right_ofFun`, `floatingCount_star_ofFun_left`,
     `floatingCount_left_ofFun_perm`, `floatingCount_right_star_ofFun_perm`).

2. **The partition algebra `PaperLib.PartitionAlgebra R ξ X`**:
   - Free `R`-module structure on `PartitionDiagram X` (`coeff`, `ofCoeff`, `of`, `basis`),
     `StarRing` structure via diagram reflection, associative `Semiring` / `Ring` / `Algebra R`
     multiplication `of d₁ * of d₂ = ξ ^ floatingCount d₁ d₂ • of (d₁ * d₂)` for `[Finite X]`, and
     `finrank_eq_bell : Module.finrank R (PartitionAlgebra R ξ X) = (2 * Fintype.card X).bell`.
   - Universal property (`lift`, `algHom_ext`, `eq_lift`), faithful embeddings of the symmetric
     group algebra (`ofPerm`, `ofPermOp`) and opposite transformation monoid algebra (`ofEndOp`),
     functorial coefficient-ring change (`mapRingHom`, `mapRingEquiv`, `congrParam`), and
     nontrivial witnesses on `Fin 2` and `Fin 3`.

## Main definitions

* `PaperLib.PartitionDiagram.IsPropagatingBlock`, `PaperLib.PartitionDiagram.topNodes`,
  `PaperLib.PartitionDiagram.botNodes`, `PaperLib.PartitionDiagram.blocks`,
  `PaperLib.PartitionDiagram.propagatingBlocks`, `PaperLib.PartitionDiagram.finpartitionEquiv`,
  `PaperLib.PartitionDiagram.IsPartialPerm`
* `PaperLib.PartitionAlgebra`, `PaperLib.PartitionAlgebra.of`,
  `PaperLib.PartitionAlgebra.basis`, `PaperLib.PartitionAlgebra.mulCoeff`,
  `PaperLib.PartitionAlgebra.instSemiring`, `PaperLib.PartitionAlgebra.instAlgebra`,
  `PaperLib.PartitionAlgebra.instStarRing`, `PaperLib.PartitionAlgebra.lift`,
  `PaperLib.PartitionAlgebra.ofPerm`, `PaperLib.PartitionAlgebra.ofPermOp`,
  `PaperLib.PartitionAlgebra.ofEndOp`, `PaperLib.PartitionAlgebra.mapRingHom`,
  `PaperLib.PartitionAlgebra.congrParam`, `PaperLib.PartitionAlgebra.mapRingEquiv`

## Main results

* `PaperLib.PartitionDiagram.rank_eq_card_propagatingBlocks`,
  `PaperLib.PartitionDiagram.card_eq_bell`, `PaperLib.PartitionDiagram.isPartialPerm_iff`,
  `PaperLib.PartitionDiagram.isPartialPerm_iff_blocks`,
  `PaperLib.PartitionDiagram.isPartialPerm_one`,
  `PaperLib.PartitionDiagram.isPartialPerm_star_iff`,
  `PaperLib.PartitionDiagram.isPartialPerm_mul`
* `PaperLib.PartitionAlgebra.of_mul_of`, `PaperLib.PartitionAlgebra.finrank_eq_bell`,
  `PaperLib.PartitionAlgebra.algHom_ext`, `PaperLib.PartitionAlgebra.eq_lift`,
  `PaperLib.PartitionAlgebra.ofPerm_injective`,
  `PaperLib.PartitionAlgebra.ofPermOp_injective`,
  `PaperLib.PartitionAlgebra.ofEndOp_injective`,
  `PaperLib.PartitionAlgebra.mapRingHom_comp`,
  `PaperLib.PartitionAlgebra.mapRingHom_injective`,
  `PaperLib.PartitionAlgebra.mapRingHom_surjective`

## References

* P. Martin, *Temperley-Lieb algebras for non-planar statistical mechanics — the partition
  algebra construction*, J. Knot Theory Ramifications 3 (1994), 51–82,
  `doi:10.1142/s0218216594000071`.
* P. Martin, *The structure of the partition algebras*, J. Algebra 183 (1996), 319–358,
  `doi:10.1006/jabr.1996.0223`.
* T. Halverson and A. Ram, *Partition algebras*, European J. Combin. 26 (2005), 869–921,
  `doi:10.1016/j.ejc.2004.06.005`.
-/

public section

open Semigroup
open Semigroup.PartitionDiagram

namespace PaperLib

/-! ### 1. Block Finset API, Bell Enumeration, and Partial Permutations -/

namespace PartitionDiagram

section BlockBasics

variable {X : Type*}

/-- A subset `b : Finset (X ⊕ X)` is a *propagating block* if it contains at least one upper
vertex `Sum.inl x` and at least one lower vertex `Sum.inr y`. -/
def IsPropagatingBlock (b : Finset (X ⊕ X)) : Prop :=
  (∃ x : X, Sum.inl x ∈ b) ∧ (∃ y : X, Sum.inr y ∈ b)

/-- Definitional unfolding of `PartitionDiagram.IsPropagatingBlock`. -/
lemma isPropagatingBlock_def (b : Finset (X ⊕ X)) :
    IsPropagatingBlock b = ((∃ x : X, Sum.inl x ∈ b) ∧ (∃ y : X, Sum.inr y ∈ b)) := by rfl

/-- Characterization of `PartitionDiagram.IsPropagatingBlock`. -/
@[grind =] theorem isPropagatingBlock_iff {b : Finset (X ⊕ X)} :
    IsPropagatingBlock b ↔ (∃ x : X, Sum.inl x ∈ b) ∧ (∃ y : X, Sum.inr y ∈ b) := by rfl

/-- The upper-row (`Sum.inl`) nodes belonging to a subset `b : Finset (X ⊕ X)`. -/
noncomputable def topNodes (b : Finset (X ⊕ X)) : Finset X :=
  b.preimage Sum.inl Sum.inl_injective.injOn

/-- Membership in `topNodes b`: `x ∈ topNodes b ↔ Sum.inl x ∈ b`. -/
@[simp, grind =] theorem mem_topNodes_iff {b : Finset (X ⊕ X)} {x : X} :
    x ∈ topNodes b ↔ Sum.inl x ∈ b := Finset.mem_preimage

/-- The lower-row (`Sum.inr`) nodes belonging to a subset `b : Finset (X ⊕ X)`. -/
noncomputable def botNodes (b : Finset (X ⊕ X)) : Finset X :=
  b.preimage Sum.inr Sum.inr_injective.injOn

/-- Membership in `botNodes b`: `y ∈ botNodes b ↔ Sum.inr y ∈ b`. -/
@[simp, grind =] theorem mem_botNodes_iff {b : Finset (X ⊕ X)} {y : X} :
    y ∈ botNodes b ↔ Sum.inr y ∈ b := Finset.mem_preimage

/-- A subset `b : Finset (X ⊕ X)` is propagating iff both `topNodes b` and `botNodes b` are
nonempty. -/
theorem isPropagatingBlock_iff_nonempty {b : Finset (X ⊕ X)} :
    IsPropagatingBlock b ↔ (topNodes b).Nonempty ∧ (botNodes b).Nonempty := by
  simp [isPropagatingBlock_iff, Finset.Nonempty]

end BlockBasics

section FiniteBlocks

variable {X : Type*} [Fintype X]

/-- The finite set of blocks (equivalence classes) of a partition diagram `a : PartitionDiagram X`
as nonempty `Finset (X ⊕ X)` subsets. -/
noncomputable def blocks (a : PartitionDiagram X) : Finset (Finset (X ⊕ X)) := by
  classical
  exact Finset.univ.image fun u ↦ Finset.univ.filter fun v ↦ a.Rel u v

/-- Membership characterization for `PartitionDiagram.blocks`: `b ∈ blocks a` iff `b` is the
equivalence class `{v | a.Rel u v}` of some vertex `u : X ⊕ X`. -/
theorem mem_blocks_iff {a : PartitionDiagram X} {b : Finset (X ⊕ X)} :
    b ∈ blocks a ↔ ∃ u : X ⊕ X, ∀ v : X ⊕ X, v ∈ b ↔ a.Rel u v := by
  classical
  dsimp only [blocks]
  rw [Finset.mem_image]
  refine ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, fun v ↦ ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_univ u, ?_⟩⟩
  · rw [← hu, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ v, h⟩⟩
  · ext v
    rw [Finset.mem_filter]
    exact ⟨fun h ↦ (hu v).mpr h.2, fun h ↦ ⟨Finset.mem_univ v, (hu v).mp h⟩⟩

/-- Every vertex `u : X ⊕ X` belongs to a block `b ∈ blocks a`. -/
theorem exists_block_mem (a : PartitionDiagram X) (u : X ⊕ X) :
    ∃ b ∈ blocks a, u ∈ b := by
  classical
  refine ⟨Finset.univ.filter fun v ↦ a.Rel u v, mem_blocks_iff.mpr ⟨u, fun v ↦ ?_⟩, ?_⟩
  · simp [Finset.mem_filter]
  · simp [Finset.mem_filter, a.rel_refl u]

/-- Every block `b ∈ blocks a` is nonempty. -/
theorem nonempty_of_mem_blocks {a : PartitionDiagram X} {b : Finset (X ⊕ X)} (hb : b ∈ blocks a) :
    b.Nonempty := by
  obtain ⟨u, hu⟩ := mem_blocks_iff.mp hb
  exact ⟨u, (hu u).mpr (a.rel_refl u)⟩

/-- Given `u ∈ b` for a block `b ∈ blocks a`, membership `v ∈ b` is equivalent to `a.Rel u v`. -/
theorem rel_iff_of_mem_blocks {a : PartitionDiagram X} {b : Finset (X ⊕ X)} (hb : b ∈ blocks a)
    {u v : X ⊕ X} (hu : u ∈ b) : v ∈ b ↔ a.Rel u v := by
  obtain ⟨w, hw⟩ := mem_blocks_iff.mp hb
  exact (hw v).trans
    ⟨fun h ↦ a.rel_trans (a.rel_symm ((hw u).mp hu)) h, fun h ↦ a.rel_trans ((hw u).mp hu) h⟩

/-- Two blocks of `a` sharing a vertex must be equal. -/
theorem eq_of_mem_blocks_of_mem {a : PartitionDiagram X} {b₁ b₂ : Finset (X ⊕ X)}
    (h₁ : b₁ ∈ blocks a) (h₂ : b₂ ∈ blocks a) {u : X ⊕ X} (hu₁ : u ∈ b₁) (hu₂ : u ∈ b₂) :
    b₁ = b₂ :=
  Finset.ext fun _ ↦ (rel_iff_of_mem_blocks h₁ hu₁).trans (rel_iff_of_mem_blocks h₂ hu₂).symm

/-- Distinct blocks of `a` are disjoint. -/
theorem disjoint_of_mem_blocks {a : PartitionDiagram X} {b₁ b₂ : Finset (X ⊕ X)}
    (h₁ : b₁ ∈ blocks a) (h₂ : b₂ ∈ blocks a) (hne : b₁ ≠ b₂) : Disjoint b₁ b₂ :=
  Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦ hne (eq_of_mem_blocks_of_mem h₁ h₂ hu₁ hu₂)

/-- The blocks of `a` cover `Set.univ : Set (X ⊕ X)`. -/
theorem biUnion_blocks_eq_univ (a : PartitionDiagram X) :
    (⋃ b ∈ blocks a, (b : Set (X ⊕ X))) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun u ↦ ?_
  obtain ⟨b, hb, hub⟩ := exists_block_mem a u
  exact Set.mem_biUnion hb hub

/-- The disjoint union of all blocks of `a` equals `Finset.univ : Finset (X ⊕ X)`. -/
theorem disjiUnion_blocks_eq_univ (a : PartitionDiagram X) :
    (blocks a).disjiUnion id (fun _ h₁ _ h₂ hne ↦ disjoint_of_mem_blocks h₁ h₂ hne) =
      Finset.univ := by
  ext u
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨b, hb, hub⟩ := exists_block_mem a u
  exact Finset.mem_disjiUnion.mpr ⟨b, hb, hub⟩

/-- With `[DecidableEq X]`, `(blocks a).biUnion id = Finset.univ`. -/
theorem finset_biUnion_blocks_eq_univ [DecidableEq X] (a : PartitionDiagram X) :
    (blocks a).biUnion id = Finset.univ := by
  ext u
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact exists_block_mem a u

/-- The finite set of propagating blocks of `a : PartitionDiagram X`. -/
noncomputable def propagatingBlocks (a : PartitionDiagram X) : Finset (Finset (X ⊕ X)) := by
  classical
  exact (blocks a).filter IsPropagatingBlock

/-- Membership in `propagatingBlocks a` means `b ∈ blocks a` and `IsPropagatingBlock b`. -/
@[simp, grind =] theorem mem_propagatingBlocks_iff {a : PartitionDiagram X}
    {b : Finset (X ⊕ X)} : b ∈ propagatingBlocks a ↔ b ∈ blocks a ∧ IsPropagatingBlock b := by
  classical
  dsimp only [propagatingBlocks]
  exact Finset.mem_filter

/-- The rank (number of transversal equivalence classes) of `a` equals
`(propagatingBlocks a).card`. -/
theorem rank_eq_card_propagatingBlocks (a : PartitionDiagram X) :
    a.rank = (propagatingBlocks a).card := by
  classical
  let T := { q : Quotient a.toSetoid //
    (∃ x : X, Quotient.mk a.toSetoid (Sum.inl x) = q) ∧
    (∃ y : X, Quotient.mk a.toSetoid (Sum.inr y) = q) }
  let toBlock : T → propagatingBlocks a := fun q ↦
    let b : Finset (X ⊕ X) := Finset.univ.filter fun v ↦ a.Rel (Quotient.out q.1) v
    have hb : b ∈ blocks a := mem_blocks_iff.mpr ⟨Quotient.out q.1, fun v ↦ by
      simp [b, Finset.mem_filter]⟩
    have hp : IsPropagatingBlock b := by
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := q.2
      refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Quotient.exact (Quotient.out_eq q.1 |>.trans hx.symm)⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Quotient.exact (Quotient.out_eq q.1 |>.trans hy.symm)⟩
    ⟨b, mem_propagatingBlocks_iff.mpr ⟨hb, hp⟩⟩
  let toQuot : propagatingBlocks a → T := fun b ↦
    let hb := (mem_propagatingBlocks_iff.mp b.2).1
    let hp := (mem_propagatingBlocks_iff.mp b.2).2
    let u := Classical.choose (nonempty_of_mem_blocks hb)
    have hu : u ∈ b.1 := Classical.choose_spec (nonempty_of_mem_blocks hb)
    ⟨Quotient.mk a.toSetoid u,
      let ⟨x, hx⟩ := hp.1
      ⟨x, Quotient.sound (a.rel_symm ((rel_iff_of_mem_blocks hb hu).mp hx))⟩,
      let ⟨y, hy⟩ := hp.2
      ⟨y, Quotient.sound (a.rel_symm ((rel_iff_of_mem_blocks hb hu).mp hy))⟩⟩
  have heq : T ≃ propagatingBlocks a :=
    { toFun := toBlock
      invFun := toQuot
      left_inv := fun ⟨q, hq⟩ ↦ by
        apply Subtype.ext
        dsimp only [toQuot, toBlock]
        set b : Finset (X ⊕ X) := Finset.univ.filter fun v ↦ a.Rel (Quotient.out q) v
        have hb : b ∈ blocks a := mem_blocks_iff.mpr ⟨Quotient.out q, fun v ↦ by
          simp [b, Finset.mem_filter]⟩
        have hu : Classical.choose (nonempty_of_mem_blocks hb) ∈ b :=
          Classical.choose_spec (nonempty_of_mem_blocks hb)
        rw [Finset.mem_filter] at hu
        exact (Quotient.sound (a.rel_symm hu.2)).trans (Quotient.out_eq q)
      right_inv := fun ⟨b, hb⟩ ↦ by
        apply Subtype.ext
        dsimp only [toQuot, toBlock]
        have hb' := (mem_propagatingBlocks_iff.mp hb).1
        set u := Classical.choose (nonempty_of_mem_blocks hb')
        have hu : u ∈ b := Classical.choose_spec (nonempty_of_mem_blocks hb')
        ext v
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v)]
        have hout : a.Rel u (Quotient.out (Quotient.mk a.toSetoid u)) :=
          Quotient.exact (Quotient.out_eq (Quotient.mk a.toSetoid u)).symm
        exact ⟨fun hv ↦ (rel_iff_of_mem_blocks hb' hu).mpr (a.rel_trans hout hv),
          fun hv ↦ a.rel_trans (a.rel_symm hout) ((rel_iff_of_mem_blocks hb' hu).mp hv)⟩ }
  rw [rank_def, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Explicit equivalence between `PartitionDiagram X` and finite set partitions
`Finpartition (Finset.univ : Finset (X ⊕ X))`. -/
noncomputable def finpartitionEquiv [DecidableEq X] :
    PartitionDiagram X ≃ Finpartition (Finset.univ : Finset (X ⊕ X)) where
  toFun a :=
    let _ := Classical.decRel a.toSetoid.r
    Finpartition.ofSetoid a.toSetoid
  invFun P := ⟨Setoid.ker P.part⟩
  left_inv a := by
    classical
    refine ext_rel_iff.mpr fun u v ↦ ?_
    change (Finpartition.ofSetoid a.toSetoid).part u = (Finpartition.ofSetoid a.toSetoid).part v ↔
      a.Rel u v
    constructor
    · intro h
      have hv : v ∈ (Finpartition.ofSetoid a.toSetoid).part u := by
        rw [h]; exact (Finpartition.mem_part_self _).mpr (Finset.mem_univ v)
      exact (Finpartition.mem_part_ofSetoid_iff_rel).mp hv
    · intro h
      have hv : v ∈ (Finpartition.ofSetoid a.toSetoid).part u :=
        Finpartition.mem_part_ofSetoid_iff_rel.mpr h
      exact (Finpartition.part_eq_of_mem (Finpartition.ofSetoid a.toSetoid)
        ((Finpartition.part_mem _).mpr (Finset.mem_univ u)) hv).symm
  right_inv P := by
    classical
    ext b
    change b ∈ (Finpartition.ofSetSetoid (Setoid.ker P.part) Finset.univ).parts ↔ b ∈ P.parts
    simp only [Finpartition.ofSetSetoid_parts, Finset.mem_image, Setoid.ker_def]
    constructor
    · rintro ⟨u, _, rfl⟩
      have hpart : Finset.univ.filter (fun v ↦ P.part u = P.part v) = P.part u := by
        ext v
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v)]
        refine ⟨fun h ↦ h ▸ (Finpartition.mem_part_self P).mpr (Finset.mem_univ v), fun hv ↦ ?_⟩
        exact (Finpartition.part_eq_of_mem P
          ((Finpartition.part_mem P).mpr (Finset.mem_univ u)) hv).symm
      rw [hpart]
      exact (Finpartition.part_mem P).mpr (Finset.mem_univ u)
    · intro hb
      obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hb
      refine ⟨u, Finset.mem_univ u, ?_⟩
      ext v
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v)]
      have hpu : P.part u = b := Finpartition.part_eq_of_mem P hb hu
      refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
      · rw [← hpu, h]; exact (Finpartition.mem_part_self P).mpr (Finset.mem_univ v)
      · rw [hpu]; exact (Finpartition.part_eq_of_mem P hb hv).symm

/-- The number of partition diagrams on a finite type `X` equals the Bell number
`(2 * Fintype.card X).bell`. -/
theorem card_eq_bell : Fintype.card (PartitionDiagram X) = (2 * Fintype.card X).bell := by
  classical
  rw [Fintype.card_congr (finpartitionEquiv (X := X)), Finpartition.card_finpartition,
    Finset.card_univ, Fintype.card_sum, two_mul]

/-- The number of partition diagrams on `Fin n` equals `(2 * n).bell`. -/
theorem card_fin_eq_bell (n : ℕ) :
    Fintype.card (PartitionDiagram (Fin n)) = (2 * n).bell := by
  rw [card_eq_bell, Fintype.card_fin]

end FiniteBlocks

section PartialPerm

variable {X : Type*}

/-- A partition diagram `a` is a *partial permutation* (rook diagram) if every block has at most
one upper vertex and at most one lower vertex, i.e. `a.ker = ⊥` and `a.coker = ⊥`. -/
def IsPartialPerm (a : PartitionDiagram X) : Prop :=
  a.ker = ⊥ ∧ a.coker = ⊥

/-- Definitional unfolding of `PartitionDiagram.IsPartialPerm`. -/
lemma isPartialPerm_def (a : PartitionDiagram X) :
    IsPartialPerm a = (a.ker = ⊥ ∧ a.coker = ⊥) := by rfl

/-- Characterization of `PartitionDiagram.IsPartialPerm` via trivial kernel and cokernel. -/
@[simp, grind =] theorem isPartialPerm_iff {a : PartitionDiagram X} :
    IsPartialPerm a ↔ a.ker = ⊥ ∧ a.coker = ⊥ := by rfl

/-- Elementwise relational characterization of `PartitionDiagram.IsPartialPerm`. -/
theorem isPartialPerm_iff_rel {a : PartitionDiagram X} :
    IsPartialPerm a ↔
      (∀ ⦃x₁ x₂ : X⦄, a.Rel (Sum.inl x₁) (Sum.inl x₂) → x₁ = x₂) ∧
      (∀ ⦃y₁ y₂ : X⦄, a.Rel (Sum.inr y₁) (Sum.inr y₂) → y₁ = y₂) := by
  rw [isPartialPerm_iff, Setoid.ext_iff, Setoid.ext_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro h x₁ x₂ hx; exact (h x₁ x₂).mp hx
    · intro h x₁ x₂; exact ⟨@h x₁ x₂, fun h' ↦ h' ▸ a.rel_refl _⟩
  · constructor
    · intro h y₁ y₂ hy; exact (h y₁ y₂).mp hy
    · intro h y₁ y₂; exact ⟨@h y₁ y₂, fun h' ↦ h' ▸ a.rel_refl _⟩

/-- In a partial permutation, each upper vertex relates to at most one lower vertex. -/
theorem IsPartialPerm.eq_of_rel_inl_inr {a : PartitionDiagram X} (ha : IsPartialPerm a)
    {x y₁ y₂ : X} (h₁ : a.Rel (Sum.inl x) (Sum.inr y₁))
    (h₂ : a.Rel (Sum.inl x) (Sum.inr y₂)) : y₁ = y₂ :=
  (isPartialPerm_iff_rel.mp ha).2 (a.rel_trans (a.rel_symm h₁) h₂)

/-- In a partial permutation, each lower vertex relates to at most one upper vertex. -/
theorem IsPartialPerm.eq_of_rel_inl_inr' {a : PartitionDiagram X} (ha : IsPartialPerm a)
    {x₁ x₂ y : X} (h₁ : a.Rel (Sum.inl x₁) (Sum.inr y))
    (h₂ : a.Rel (Sum.inl x₂) (Sum.inr y)) : x₁ = x₂ :=
  (isPartialPerm_iff_rel.mp ha).1 (a.rel_trans h₁ (a.rel_symm h₂))

/-- Block-cardinality characterization of partial permutations: `IsPartialPerm a` iff every block
has at most one upper node and at most one lower node. -/
theorem isPartialPerm_iff_blocks [Fintype X] {a : PartitionDiagram X} :
    IsPartialPerm a ↔
      ∀ b ∈ blocks a, (topNodes b).card ≤ 1 ∧ (botNodes b).card ≤ 1 := by
  rw [isPartialPerm_iff_rel]
  constructor
  · rintro ⟨hker, hcok⟩ b hb
    refine ⟨Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_,
      Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    · exact hker ((rel_iff_of_mem_blocks hb (mem_topNodes_iff.mp hx₁)).mp
        (mem_topNodes_iff.mp hx₂))
    · exact hcok ((rel_iff_of_mem_blocks hb (mem_botNodes_iff.mp hy₁)).mp
        (mem_botNodes_iff.mp hy₂))
  · intro hcard
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y₁ y₂ hy ↦ ?_⟩
    · obtain ⟨b, hb, hx₁⟩ := exists_block_mem a (Sum.inl x₁)
      have hx₂ : Sum.inl x₂ ∈ b := (rel_iff_of_mem_blocks hb hx₁).mpr hx
      exact Finset.card_le_one.mp (hcard b hb).1 x₁ (mem_topNodes_iff.mpr hx₁)
        x₂ (mem_topNodes_iff.mpr hx₂)
    · obtain ⟨b, hb, hy₁⟩ := exists_block_mem a (Sum.inr y₁)
      have hy₂ : Sum.inr y₂ ∈ b := (rel_iff_of_mem_blocks hb hy₁).mpr hy
      exact Finset.card_le_one.mp (hcard b hb).2 y₁ (mem_botNodes_iff.mpr hy₁)
        y₂ (mem_botNodes_iff.mpr hy₂)

/-- The identity partition diagram is a partial permutation. -/
theorem isPartialPerm_one : IsPartialPerm (1 : PartitionDiagram X) :=
  ⟨ker_one X, coker_one X⟩

/-- Reversal `star` preserves and reflects the partial-permutation property. -/
theorem isPartialPerm_star_iff {a : PartitionDiagram X} :
    IsPartialPerm (star a) ↔ IsPartialPerm a := by
  simp only [isPartialPerm_iff, ker_star, coker_star, and_comm]

/-- Partial permutations are closed under diagram composition. -/
theorem isPartialPerm_mul {a b : PartitionDiagram X}
    (ha : IsPartialPerm a) (hb : IsPartialPerm b) : IsPartialPerm (a * b) := by
  obtain ⟨hka, hca⟩ := isPartialPerm_iff.mp ha
  obtain ⟨hkb, hcb⟩ := isPartialPerm_iff.mp hb
  have hsup : a.coker ⊔ b.ker = ⊥ := by rw [hca, hkb, bot_sup_eq]
  refine isPartialPerm_iff_rel.mpr ⟨fun x₁ x₂ h ↦ ?_, fun z₁ z₂ h ↦ ?_⟩
  · rw [mul_rel_inl_inl_iff] at h
    rcases h with h | ⟨y₁, y₂, h₁, h₂, hy⟩
    · exact (isPartialPerm_iff_rel.mp ha).1 h
    · have hy_eq : y₁ = y₂ := by rwa [hsup] at hy
      subst hy_eq
      exact ha.eq_of_rel_inl_inr' h₁ h₂
  · rw [mul_rel_inr_inr_iff] at h
    rcases h with h | ⟨y₁, y₂, h₁, h₂, hy⟩
    · exact (isPartialPerm_iff_rel.mp hb).2 h
    · have hy_eq : y₁ = y₂ := by rwa [hsup] at hy
      subst hy_eq
      exact hb.eq_of_rel_inl_inr h₁ h₂

/-- A transformation diagram `ofFun f` is a partial permutation iff `f` is injective. -/
theorem ofFun_isPartialPerm_iff {f : X → X} :
    IsPartialPerm (ofFun f) ↔ Function.Injective f := by
  rw [isPartialPerm_iff, ker_ofFun, coker_ofFun, and_iff_left rfl, Setoid.ext_iff]
  refine ⟨fun h x₁ x₂ hfx ↦ (h x₁ x₂).mp hfx, fun h x₁ x₂ ↦ ⟨fun hfx ↦ h hfx, fun hx ↦ hx ▸ rfl⟩⟩

/-- Every permutation diagram `ofFun p` is a partial permutation. -/
theorem isPartialPerm_ofFun_perm (p : Equiv.Perm X) :
    IsPartialPerm (ofFun (p : X → X)) :=
  ofFun_isPartialPerm_iff.mpr p.injective

/-- Every reflected permutation diagram `star (ofFun p)` is a partial permutation. -/
theorem isPartialPerm_star_ofFun_perm (p : Equiv.Perm X) :
    IsPartialPerm (star (ofFun (p : X → X))) :=
  isPartialPerm_star_iff.mpr (isPartialPerm_ofFun_perm p)

end PartialPerm

section FloatingVanishing

variable {X : Type*}

/-- A transformation diagram `ofFun f` has full domain, so `floatingCount d (ofFun f) = 0`. -/
@[simp] theorem floatingCount_right_ofFun (d : PartitionDiagram X) (f : X → X) :
    floatingCount d (ofFun f) = 0 := by
  rw [floatingCount_def, ← Nat.card_congr (middleFloatEquiv d (ofFun f)), Nat.card_eq_zero]
  refine Or.inl ⟨fun q ↦ ?_⟩
  induction q using Quotient.inductionOn with | _ x =>
  exact (x.2 x.1 ((d.coker ⊔ (ofFun f).ker).refl' x.1)).2 (dom_ofFun f ▸ trivial)

/-- A reflected transformation diagram `star (ofFun f)` on the left creates no floating
components. -/
@[simp] theorem floatingCount_star_ofFun_left (f : X → X) (d : PartitionDiagram X) :
    floatingCount (star (ofFun f)) d = 0 := by
  rw [← floatingCount_star, star_star, floatingCount_right_ofFun]

/-- A permutation diagram `ofFun p` on the left creates no floating components. -/
@[simp] theorem floatingCount_left_ofFun_perm (p : Equiv.Perm X) (d : PartitionDiagram X) :
    floatingCount (ofFun (p : X → X)) d = 0 := by
  rw [floatingCount_def, ← Nat.card_congr (middleFloatEquiv (ofFun (p : X → X)) d),
    Nat.card_eq_zero]
  refine Or.inl ⟨fun q ↦ ?_⟩
  induction q using Quotient.inductionOn with | _ x =>
  have hcod : (ofFun (p : X → X)).codom = Set.univ := by
    rw [codom_ofFun, p.range_eq_univ]
  exact (x.2 x.1 (((ofFun (p : X → X)).coker ⊔ d.ker).refl' x.1)).1 (hcod ▸ trivial)

/-- A reflected permutation diagram `star (ofFun p)` on the right creates no floating
components. -/
@[simp] theorem floatingCount_right_star_ofFun_perm (d : PartitionDiagram X) (p : Equiv.Perm X) :
    floatingCount d (star (ofFun (p : X → X))) = 0 := by
  rw [← floatingCount_star, star_star, floatingCount_left_ofFun_perm]

/-- Reflecting a permutation diagram `ofFun p` corresponds to inverting the permutation. -/
theorem star_ofFun_perm (p : Equiv.Perm X) :
    star (ofFun (p : X → X)) = ofFun ((p⁻¹ : Equiv.Perm X) : X → X) := by
  refine ext_rel_iff.mpr ?_
  rintro (x₁ | y₁) (x₂ | y₂) <;> simp only [star_rel_iff, Sum.swap_inl, Sum.swap_inr,
    ofFun_rel_iff, Sum.elim_inl, Sum.elim_inr, id_eq]
  · exact ⟨fun h ↦ congrArg (p⁻¹ : Equiv.Perm X) h, fun h ↦ (p⁻¹ : Equiv.Perm X).injective h⟩
  · exact ⟨fun h ↦ by rw [Equiv.Perm.inv_def]; exact p.symm_apply_eq.mpr h,
      fun h ↦ by rw [Equiv.Perm.inv_def] at h; exact p.symm_apply_eq.mp h⟩
  · exact ⟨fun h ↦ by rw [Equiv.Perm.inv_def]; exact p.eq_symm_apply.mpr h,
      fun h ↦ by rw [Equiv.Perm.inv_def] at h; exact p.eq_symm_apply.mp h⟩
  · exact ⟨fun h ↦ p.injective h, fun h ↦ congrArg p h⟩

end FloatingVanishing

end PartitionDiagram

/-! ### 2. The Partition Algebra `PartitionAlgebra R ξ X` -/

/-- **The partition algebra** $\mathcal{P}_X(\xi)$ on a vertex type `X` with loop parameter
`ξ : R` over a commutative semiring `R`: the free `R`-module on `PartitionDiagram X`, equipped
(when `[Finite X]`) with the floating-component weighted diagram multiplication
`of d₁ * of d₂ = ξ ^ floatingCount d₁ d₂ • of (d₁ * d₂)` and involution `star (of d) = of (star d)`.
-/
structure PartitionAlgebra (R : Type*) [CommSemiring R] (ξ : R) (X : Type*) where
  /-- Construct an element of the partition algebra from its coefficient function on diagrams. -/
  ofCoeff ::
  /-- The coefficient function in the diagram basis. -/
  coeff : PartitionDiagram X →₀ R

namespace PartitionAlgebra

section ModuleStructure

variable {R : Type*} [CommSemiring R] {ξ : R} {X : Type*}

/-- Two elements of `PartitionAlgebra R ξ X` are equal iff their diagram coefficients coincide. -/
@[ext] theorem ext {x y : PartitionAlgebra R ξ X} (h : x.coeff = y.coeff) : x = y := by
  cases x
  cases h
  rfl

@[simp] theorem coeff_ofCoeff (f : PartitionDiagram X →₀ R) :
    (ofCoeff f : PartitionAlgebra R ξ X).coeff = f := rfl

@[simp] theorem ofCoeff_coeff (x : PartitionAlgebra R ξ X) : ofCoeff x.coeff = x := rfl

variable (R ξ X) in
/-- The equivalence between `PartitionAlgebra R ξ X` and `PartitionDiagram X →₀ R`. -/
@[expose] def coeffEquiv : PartitionAlgebra R ξ X ≃ (PartitionDiagram X →₀ R) where
  toFun := coeff
  invFun := ofCoeff
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive commutative monoid structure on `PartitionAlgebra R ξ X`, transported along
`coeffEquiv R ξ X`. -/
noncomputable instance : AddCommMonoid (PartitionAlgebra R ξ X) :=
  (coeffEquiv R ξ X).addCommMonoid

@[simp] theorem coeff_zero : (0 : PartitionAlgebra R ξ X).coeff = 0 := by rfl

@[simp] theorem coeff_add (x y : PartitionAlgebra R ξ X) :
    (x + y).coeff = x.coeff + y.coeff := by rfl

@[simp] theorem ofCoeff_zero : (ofCoeff 0 : PartitionAlgebra R ξ X) = 0 :=
  ext coeff_zero.symm

@[simp] theorem ofCoeff_add (f g : PartitionDiagram X →₀ R) :
    (ofCoeff (f + g) : PartitionAlgebra R ξ X) = ofCoeff f + ofCoeff g :=
  ext (coeff_add (ofCoeff f) (ofCoeff g)).symm

variable (R ξ X) in
/-- Additive equivalence between `PartitionAlgebra R ξ X` and `PartitionDiagram X →₀ R`. -/
@[expose] noncomputable def coeffAddEquiv : PartitionAlgebra R ξ X ≃+ (PartitionDiagram X →₀ R) :=
  (coeffEquiv R ξ X).addEquiv

/-- `R`-module structure on `PartitionAlgebra R ξ X`, transported along `coeffAddEquiv R ξ X`. -/
noncomputable instance : Module R (PartitionAlgebra R ξ X) :=
  (coeffAddEquiv R ξ X).module R

@[simp] theorem coeff_smul (r : R) (x : PartitionAlgebra R ξ X) :
    (r • x).coeff = r • x.coeff := by rfl

variable (R ξ X) in
/-- Linear equivalence between `PartitionAlgebra R ξ X` and `PartitionDiagram X →₀ R`. -/
noncomputable def coeffLinearEquiv :
    PartitionAlgebra R ξ X ≃ₗ[R] (PartitionDiagram X →₀ R) :=
  (coeffAddEquiv R ξ X).linearEquiv R

@[simp] theorem coeffLinearEquiv_apply (x : PartitionAlgebra R ξ X) :
    coeffLinearEquiv R ξ X x = x.coeff := by rfl

@[simp] theorem coeffLinearEquiv_symm_apply (f : PartitionDiagram X →₀ R) :
    (coeffLinearEquiv R ξ X).symm f = ofCoeff f := by rfl

/-- The diagram basis element `of d : PartitionAlgebra R ξ X` corresponding to `d`. -/
noncomputable def of (d : PartitionDiagram X) : PartitionAlgebra R ξ X :=
  ofCoeff (Finsupp.single d 1)

@[simp] theorem coeff_of (d : PartitionDiagram X) :
    (of d : PartitionAlgebra R ξ X).coeff = Finsupp.single d 1 := by rfl

@[simp] theorem ofCoeff_single (d : PartitionDiagram X) (r : R) :
    (ofCoeff (Finsupp.single d r) : PartitionAlgebra R ξ X) = r • of d :=
  ext <| by simp [Finsupp.smul_single]

variable (R ξ X) in
/-- **The diagram basis** of `PartitionAlgebra R ξ X`. -/
noncomputable def basis : Module.Basis (PartitionDiagram X) R (PartitionAlgebra R ξ X) :=
  .ofRepr (coeffLinearEquiv R ξ X)

@[simp] theorem basis_apply (d : PartitionDiagram X) : basis R ξ X d = of d := by rfl

@[simp] theorem basis_repr (x : PartitionAlgebra R ξ X) :
    (basis R ξ X).repr x = x.coeff := by rfl

/-- `PartitionAlgebra R ξ X` is a free `R`-module via its diagram basis `basis R ξ X`. -/
instance : Module.Free R (PartitionAlgebra R ξ X) := .of_basis (basis R ξ X)

/-- When `X` is finite, `PartitionAlgebra R ξ X` is a finitely generated `R`-module. -/
instance [Finite X] : Module.Finite R (PartitionAlgebra R ξ X) := .of_basis (basis R ξ X)

variable (R ξ X) in
/-- **Rank of the partition algebra**: when `X` is finite, `PartitionAlgebra R ξ X` is free of
rank equal to the Bell number `(2 * Fintype.card X).bell`. -/
theorem finrank_eq_bell [Fintype X] [StrongRankCondition R] :
    Module.finrank R (PartitionAlgebra R ξ X) = (2 * Fintype.card X).bell := by
  rw [Module.finrank_eq_card_basis (basis R ξ X), PartitionDiagram.card_eq_bell]

variable (R ξ) in
/-- Rank of `PartitionAlgebra R ξ (Fin n)` equals `(2 * n).bell`. -/
theorem finrank_fin [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (PartitionAlgebra R ξ (Fin n)) = (2 * n).bell := by
  rw [finrank_eq_bell, Fintype.card_fin]

/-- Diagram-reversal `star` operation on `PartitionAlgebra R ξ X`, acting on coefficients via
`mapDomain star`. -/
noncomputable instance instStar : Star (PartitionAlgebra R ξ X) where
  star x := ofCoeff (x.coeff.mapDomain star)

@[simp] theorem coeff_star (x : PartitionAlgebra R ξ X) :
    (star x).coeff = x.coeff.mapDomain star := rfl

/-- Diagram-reversal `star` on `PartitionAlgebra R ξ X` is an involution. -/
noncomputable instance instInvolutiveStar : InvolutiveStar (PartitionAlgebra R ξ X) where
  star_involutive x := ext <| by
    simp only [coeff_star, ← Finsupp.mapDomain_comp]
    have hcomp : (star ∘ star : PartitionDiagram X → PartitionDiagram X) = id :=
      funext star_star
    rw [hcomp, Finsupp.mapDomain_id]

/-- Additive star-monoid structure on `PartitionAlgebra R ξ X`. -/
noncomputable instance instStarAddMonoid : StarAddMonoid (PartitionAlgebra R ξ X) where
  star_add x y := ext <| by simp only [coeff_star, coeff_add, Finsupp.mapDomain_add]

@[simp] theorem star_of (d : PartitionDiagram X) :
    (star (of d : PartitionAlgebra R ξ X)) = of (star d) :=
  ext <| by simp only [coeff_star, coeff_of, Finsupp.mapDomain_single]

@[simp] theorem star_smul_algebra (r : R) (x : PartitionAlgebra R ξ X) :
    star (r • x) = r • star x :=
  ext <| by simp only [coeff_star, coeff_smul, Finsupp.mapDomain_smul]

end ModuleStructure

section MulDefs

variable {R : Type*} [CommSemiring R] {ξ : R} {X : Type*}

variable (ξ) in
/-- Bilinear coefficient-level multiplication on `PartitionDiagram X →₀ R` sending
`(single d₁ a, single d₂ b)` to `single (d₁ * d₂) (ξ ^ floatingCount d₁ d₂ * (a * b))`. -/
noncomputable def mulCoeff :
    (PartitionDiagram X →₀ R) →ₗ[R] (PartitionDiagram X →₀ R) →ₗ[R]
      (PartitionDiagram X →₀ R) :=
  Finsupp.lsum R fun d₁ ↦ LinearMap.smulRight LinearMap.id
    (Finsupp.lsum R fun d₂ ↦
      ξ ^ floatingCount d₁ d₂ • Finsupp.lsingle (d₁ * d₂))

/-- Action of `mulCoeff ξ` on single-diagram basis terms `Finsupp.single d₁ a` and
`Finsupp.single d₂ b`. -/
theorem mulCoeff_single_single (d₁ d₂ : PartitionDiagram X) (a b : R) :
    mulCoeff ξ (Finsupp.single d₁ a) (Finsupp.single d₂ b) =
      Finsupp.single (d₁ * d₂) (ξ ^ floatingCount d₁ d₂ * (a * b)) := by
  simp only [mulCoeff, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
  congr 1
  ring

/-- Multiplication on `PartitionAlgebra R ξ X`, defined on coefficients by `mulCoeff ξ`. -/
noncomputable instance : Mul (PartitionAlgebra R ξ X) where
  mul x y := ofCoeff (mulCoeff ξ x.coeff y.coeff)

/-- Coefficient formula for multiplication in `PartitionAlgebra R ξ X`. -/
theorem coeff_mul (x y : PartitionAlgebra R ξ X) :
    (x * y).coeff = mulCoeff ξ x.coeff y.coeff := rfl

/-- Multiplicative unit `1` on `PartitionAlgebra R ξ X`, given by the identity diagram `1`. -/
noncomputable instance : One (PartitionAlgebra R ξ X) where
  one := ofCoeff (Finsupp.single (1 : PartitionDiagram X) 1)

@[simp] theorem coeff_one :
    (1 : PartitionAlgebra R ξ X).coeff = Finsupp.single (1 : PartitionDiagram X) 1 := rfl

/-- `Finsupp.single 1 1` is a left identity for `mulCoeff ξ`. -/
theorem mulCoeff_one_left (f : PartitionDiagram X →₀ R) :
    mulCoeff ξ (Finsupp.single (1 : PartitionDiagram X) 1) f = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single d b => simp [mulCoeff_single_single]

/-- `Finsupp.single 1 1` is a right identity for `mulCoeff ξ`. -/
theorem mulCoeff_one_right (f : PartitionDiagram X →₀ R) :
    mulCoeff ξ f (Finsupp.single (1 : PartitionDiagram X) 1) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single d b => simp [mulCoeff_single_single]

/-- The multiplicative unit of `PartitionAlgebra R ξ X` is `of 1`. -/
theorem one_def : (1 : PartitionAlgebra R ξ X) = of 1 := ext coeff_one

end MulDefs

section AlgebraStructure

variable {R : Type*} [CommSemiring R] {ξ : R} {X : Type*} [Finite X]

/-- When `X` is finite, coefficient multiplication `mulCoeff ξ` is associative. -/
theorem mulCoeff_assoc (f g h : PartitionDiagram X →₀ R) :
    mulCoeff ξ (mulCoeff ξ f g) h = mulCoeff ξ f (mulCoeff ξ g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single d₁ a =>
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single d₂ b =>
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single d₃ c =>
  rw [mulCoeff_single_single, mulCoeff_single_single, mulCoeff_single_single,
    mulCoeff_single_single, _root_.mul_assoc d₁ d₂ d₃]
  congr 1
  have hcoc := floatingCount_two_cocycle d₁ d₂ d₃
  calc ξ ^ floatingCount (d₁ * d₂) d₃ *
        (ξ ^ floatingCount d₁ d₂ * (a * b) * c)
      = ξ ^ (floatingCount d₁ d₂ + floatingCount (d₁ * d₂) d₃) * (a * b * c) := by
        rw [pow_add]; ring
    _ = ξ ^ floatingCount d₁ (d₂ * d₃) *
        (a * (ξ ^ floatingCount d₂ d₃ * (b * c))) := by
        rw [hcoc, pow_add]; ring

/-- Semiring structure on `PartitionAlgebra R ξ X` over a commutative semiring `R` for finite
`X`. -/
noncomputable instance instSemiring : Semiring (PartitionAlgebra R ξ X) where
  left_distrib _ _ _ := ext <| by simp only [coeff_mul, coeff_add, map_add]
  right_distrib _ _ _ := ext <| by
    simp only [coeff_mul, coeff_add, map_add, LinearMap.add_apply]
  zero_mul _ := ext <| by simp only [coeff_mul, coeff_zero, map_zero, LinearMap.zero_apply]
  mul_zero _ := ext <| by simp only [coeff_mul, coeff_zero, map_zero]
  mul_assoc _ _ _ := ext <| by simp only [coeff_mul, mulCoeff_assoc]
  one_mul _ := ext <| by simp only [coeff_mul, coeff_one, mulCoeff_one_left]
  mul_one _ := ext <| by simp only [coeff_mul, coeff_one, mulCoeff_one_right]

/-- `R`-algebra structure on `PartitionAlgebra R ξ X` over a commutative semiring `R` for finite
`X`. -/
noncomputable instance instAlgebra : Algebra R (PartitionAlgebra R ξ X) :=
  Algebra.ofModule
    (fun _ _ _ ↦ ext <| by simp only [coeff_mul, coeff_smul, map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ ext <| by simp only [coeff_mul, coeff_smul, map_smul])

/-- Star-ring structure on `PartitionAlgebra R ξ X` over a commutative semiring `R` for finite
`X`. -/
noncomputable instance instStarRing : StarRing (PartitionAlgebra R ξ X) where
  star_add := star_add
  star_mul x y := by
    obtain ⟨fx, rfl⟩ := (coeffLinearEquiv R ξ X).symm.surjective x
    obtain ⟨fy, rfl⟩ := (coeffLinearEquiv R ξ X).symm.surjective y
    induction fx using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ =>
      simp only [coeffLinearEquiv_symm_apply] at ih₁ ih₂ ⊢
      rw [ofCoeff_add, add_mul, star_add, star_add, mul_add, ih₁, ih₂]
    | single d₁ a =>
      induction fy using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        simp only [coeffLinearEquiv_symm_apply] at ih₁ ih₂ ⊢
        rw [ofCoeff_add, mul_add, star_add, star_add, add_mul, ih₁, ih₂]
      | single d₂ b =>
        simp only [coeffLinearEquiv_symm_apply, ofCoeff_single, star_smul_algebra, star_of,
          smul_mul_assoc, mul_smul_comm]
        ext
        simp only [coeff_smul, coeff_star, coeff_mul, mulCoeff_single_single,
          coeff_of, Finsupp.smul_single, Finsupp.mapDomain_single, star_mul,
          floatingCount_star, smul_eq_mul]
        congr 2
        ring

/-- **Diagram multiplication rule**: `of d₁ * of d₂ = ξ ^ floatingCount d₁ d₂ • of (d₁ * d₂)`. -/
@[simp] theorem of_mul_of (d₁ d₂ : PartitionDiagram X) :
    (of d₁ * of d₂ : PartitionAlgebra R ξ X) =
      ξ ^ floatingCount d₁ d₂ • of (d₁ * d₂) := by
  ext : 1
  simp [coeff_mul, mulCoeff_single_single, Finsupp.smul_single]

/-- When two diagrams create no floating components, their product in `PartitionAlgebra`
equals their monoid product without a factor of `ξ`. -/
theorem of_mul_of_of_floatingCount_eq_zero {d₁ d₂ : PartitionDiagram X}
    (h : floatingCount d₁ d₂ = 0) :
    (of d₁ * of d₂ : PartitionAlgebra R ξ X) = of (d₁ * d₂) := by
  rw [of_mul_of, h, pow_zero, one_smul]

@[simp] theorem coeff_algebraMap (r : R) :
    (algebraMap R (PartitionAlgebra R ξ X) r).coeff =
      Finsupp.single (1 : PartitionDiagram X) r := by
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one, Finsupp.smul_single_one]

variable (R ξ X) in
/-- Scalar embedding `algebraMap R (PartitionAlgebra R ξ X)` is always injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (PartitionAlgebra R ξ X)) :=
  fun _ _ h ↦ by simpa using congrArg (fun z ↦ z.coeff 1) h

/-- When `R` is nontrivial and `X` is finite, `PartitionAlgebra R ξ X` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (PartitionAlgebra R ξ X) :=
  (algebraMap_injective R ξ X).nontrivial

/-- Two ring homomorphisms out of `PartitionAlgebra R ξ X` agreeing on scalars and on diagram
basis elements `of d` are equal. -/
theorem ringHom_ext {A : Type*} [Semiring A] {f g : PartitionAlgebra R ξ X →+* A}
    (hscalar : ∀ r : R, f (algebraMap R (PartitionAlgebra R ξ X) r) =
      g (algebraMap R (PartitionAlgebra R ξ X) r))
    (hof : ∀ d : PartitionDiagram X, f (of d) = g (of d)) : f = g := by
  ext x
  obtain ⟨c, rfl⟩ := (coeffLinearEquiv R ξ X).symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [coeffLinearEquiv_symm_apply] at ih₁ ih₂ ⊢
    rw [ofCoeff_add, map_add, map_add, ih₁, ih₂]
  | single d r => simp [Algebra.smul_def, hscalar r, hof d]

/-- **Universal property uniqueness**: an `R`-algebra homomorphism out of
`PartitionAlgebra R ξ X` is uniquely determined by its values on `of d`. -/
@[ext] theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : PartitionAlgebra R ξ X →ₐ[R] A}
    (hof : ∀ d : PartitionDiagram X, f (of d) = g (of d)) : f = g :=
  AlgHom.toLinearMap_injective <| (basis R ξ X).ext fun d ↦ by simpa using hof d

section Lift

variable {A : Type*} [Semiring A] [Algebra R A]

/-- **Universal property of `PartitionAlgebra R ξ X`**: any assignment `F : PartitionDiagram X → A`
sending `1 ↦ 1` and obeying the floating-component rule extends uniquely to an `R`-algebra
homomorphism `PartitionAlgebra R ξ X →ₐ[R] A`. -/
noncomputable def lift (F : PartitionDiagram X → A) (h_one : F 1 = 1)
    (h_mul : ∀ d₁ d₂, F d₁ * F d₂ = ξ ^ floatingCount d₁ d₂ • F (d₁ * d₂)) :
    PartitionAlgebra R ξ X →ₐ[R] A :=
  have hF (d : PartitionDiagram X) : (basis R ξ X).constr R F (of d) = F d :=
    (basis R ξ X).constr_basis R F d
  AlgHom.ofLinearMap ((basis R ξ X).constr R F) (by rw [one_def, hF, h_one]) fun x y ↦
    LinearMap.congr_fun₂ (f := (LinearMap.mul R _).compr₂ ((basis R ξ X).constr R F))
      (g := (LinearMap.mul R A).compl₁₂ ((basis R ξ X).constr R F) ((basis R ξ X).constr R F))
      ((basis R ξ X).ext fun d₁ ↦ (basis R ξ X).ext fun d₂ ↦ by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          basis_apply, of_mul_of, map_smul, hF, h_mul]) x y

@[simp] theorem lift_of (F : PartitionDiagram X → A) (h_one : F 1 = 1)
    (h_mul : ∀ d₁ d₂, F d₁ * F d₂ = ξ ^ floatingCount d₁ d₂ • F (d₁ * d₂))
    (d : PartitionDiagram X) : lift F h_one h_mul (of d : PartitionAlgebra R ξ X) = F d :=
  (basis R ξ X).constr_basis R F d

/-- Every `R`-algebra homomorphism out of `PartitionAlgebra R ξ X` equals `lift` of its restriction
to the diagram basis. -/
theorem eq_lift (F : PartitionDiagram X → A) (h_one : F 1 = 1)
    (h_mul : ∀ d₁ d₂, F d₁ * F d₂ = ξ ^ floatingCount d₁ d₂ • F (d₁ * d₂))
    {f : PartitionAlgebra R ξ X →ₐ[R] A} (h : ∀ d : PartitionDiagram X, f (of d) = F d) :
    f = lift F h_one h_mul :=
  algHom_ext fun d ↦ by simp [h]

end Lift

section SubalgebraEmbeddings

variable (R ξ X)

/-- **Symmetric group algebra embedding**: canonical `R`-algebra homomorphism
`MonoidAlgebra R (Equiv.Perm X) →ₐ[R] PartitionAlgebra R ξ X` sending `p ↦ of (star (ofFun p))`
(so `(p * q) ↦ of (star (ofFun p)) * of (star (ofFun q))`). -/
noncomputable def ofPerm : MonoidAlgebra R (Equiv.Perm X) →ₐ[R] PartitionAlgebra R ξ X :=
  MonoidAlgebra.lift R _ _
    { toFun p := of (star (ofFun (p : X → X)))
      map_one' := by
        change of (star (ofFun id)) = (1 : PartitionAlgebra R ξ X)
        rw [ofFun_id, star_one, one_def]
      map_mul' p q := by
        have hmul : ofFun ((p * q : Equiv.Perm X) : X → X) =
            ofFun (q : X → X) * ofFun (p : X → X) :=
          ofFun_mul (q : X → X) (p : X → X)
        rw [hmul, star_mul]
        exact (of_mul_of_of_floatingCount_eq_zero
          (PartitionDiagram.floatingCount_right_star_ofFun_perm _ _)).symm }

@[simp] theorem ofPerm_single (p : Equiv.Perm X) (r : R) :
    ofPerm R ξ X (MonoidAlgebra.single p r) =
      r • of (star (ofFun (p : X → X))) :=
  MonoidAlgebra.lift_single ..

/-- Diagram coefficients of `ofPerm R ξ X x` for `x` in the symmetric group algebra. -/
theorem coeff_ofPerm (x : MonoidAlgebra R (Equiv.Perm X)) :
    (ofPerm R ξ X x).coeff =
      Finsupp.mapDomain
        (fun p : Equiv.Perm X ↦ star (ofFun (p : X → X))) x.coeff := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, coeff_add, MonoidAlgebra.coeff_add, hx, hy, Finsupp.mapDomain_add]
  | single p r =>
    simp [Finsupp.smul_single]

/-- Injectivity of the symmetric group algebra embedding `ofPerm`. -/
theorem ofPerm_injective : Function.Injective (ofPerm R ξ X) := fun x y h ↦ by
  have hcoeff := congrArg coeff h
  rw [coeff_ofPerm, coeff_ofPerm] at hcoeff
  exact MonoidAlgebra.ext (Finsupp.mapDomain_injective
    (star_injective.comp (ofFun_injective.comp DFunLike.coe_injective)) hcoeff)

/-- **Opposite symmetric group algebra embedding**: `R`-algebra homomorphism
`MonoidAlgebra R (Equiv.Perm X)ᵐᵒᵖ →ₐ[R] PartitionAlgebra R ξ X` sending
`op p ↦ of (ofFun p)`. -/
noncomputable def ofPermOp :
    MonoidAlgebra R (Equiv.Perm X)ᵐᵒᵖ →ₐ[R] PartitionAlgebra R ξ X :=
  MonoidAlgebra.lift R _ _
    { toFun a := of (ofFun (a.unop : X → X))
      map_one' := by
        change of (ofFun id) = (1 : PartitionAlgebra R ξ X)
        rw [ofFun_id, one_def]
      map_mul' a b := by
        have hmul : ofFun ((a * b).unop : X → X) =
            ofFun (a.unop : X → X) * ofFun (b.unop : X → X) :=
          ofFun_mul (a.unop : X → X) (b.unop : X → X)
        rw [hmul]
        exact (of_mul_of_of_floatingCount_eq_zero
          (PartitionDiagram.floatingCount_right_ofFun _ _)).symm }

@[simp] theorem ofPermOp_single (a : (Equiv.Perm X)ᵐᵒᵖ) (r : R) :
    ofPermOp R ξ X (MonoidAlgebra.single a r) =
      r • of (ofFun (a.unop : X → X)) :=
  MonoidAlgebra.lift_single ..

/-- Diagram coefficients of `ofPermOp R ξ X x` for `x` in the opposite symmetric group
algebra. -/
theorem coeff_ofPermOp (x : MonoidAlgebra R (Equiv.Perm X)ᵐᵒᵖ) :
    (ofPermOp R ξ X x).coeff =
      Finsupp.mapDomain
        (fun a : (Equiv.Perm X)ᵐᵒᵖ ↦ ofFun (a.unop : X → X)) x.coeff := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, coeff_add, MonoidAlgebra.coeff_add, hx, hy, Finsupp.mapDomain_add]
  | single a r =>
    simp [Finsupp.smul_single]

/-- Injectivity of the opposite symmetric group algebra embedding `ofPermOp`. -/
theorem ofPermOp_injective : Function.Injective (ofPermOp R ξ X) := fun x y h ↦ by
  have hcoeff := congrArg coeff h
  rw [coeff_ofPermOp, coeff_ofPermOp] at hcoeff
  exact MonoidAlgebra.ext (Finsupp.mapDomain_injective
    (ofFun_injective.comp
      (DFunLike.coe_injective.comp MulOpposite.unop_injective)) hcoeff)

/-- **Opposite full transformation monoid algebra embedding**: `R`-algebra homomorphism
`MonoidAlgebra R (Function.End X)ᵐᵒᵖ →ₐ[R] PartitionAlgebra R ξ X` sending
`op f ↦ of (ofFun f)`. -/
noncomputable def ofEndOp :
    MonoidAlgebra R (Function.End X)ᵐᵒᵖ →ₐ[R] PartitionAlgebra R ξ X :=
  MonoidAlgebra.lift R _ _
    { toFun a := of (ofFunHom a)
      map_one' := by rw [map_one, one_def]
      map_mul' a b := by
        rw [map_mul]
        exact (of_mul_of_of_floatingCount_eq_zero
          (PartitionDiagram.floatingCount_right_ofFun _ _)).symm }

@[simp] theorem ofEndOp_single (a : (Function.End X)ᵐᵒᵖ) (r : R) :
    ofEndOp R ξ X (MonoidAlgebra.single a r) = r • of (ofFunHom a) :=
  MonoidAlgebra.lift_single ..

/-- Diagram coefficients of `ofEndOp R ξ X x` for `x` in the opposite transformation monoid
algebra. -/
theorem coeff_ofEndOp (x : MonoidAlgebra R (Function.End X)ᵐᵒᵖ) :
    (ofEndOp R ξ X x).coeff =
      Finsupp.mapDomain (ofFunHom (X := X)) x.coeff := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, coeff_add, MonoidAlgebra.coeff_add, hx, hy, Finsupp.mapDomain_add]
  | single a r =>
    simp [Finsupp.smul_single]

/-- Injectivity of the opposite full transformation monoid algebra embedding `ofEndOp`. -/
theorem ofEndOp_injective : Function.Injective (ofEndOp R ξ X) := fun x y h ↦ by
  have hcoeff := congrArg coeff h
  rw [coeff_ofEndOp, coeff_ofEndOp] at hcoeff
  exact MonoidAlgebra.ext (Finsupp.mapDomain_injective ofFunHom_injective hcoeff)

end SubalgebraEmbeddings

end AlgebraStructure

section RingStructure

variable {R : Type*} [CommRing R] {ξ : R} {X : Type*}

/-- Additive commutative group structure on `PartitionAlgebra R ξ X` over a commutative ring `R`,
transported along `coeffEquiv R ξ X`. -/
noncomputable instance : AddCommGroup (PartitionAlgebra R ξ X) :=
  (coeffEquiv R ξ X).addCommGroup

@[simp] theorem coeff_neg (x : PartitionAlgebra R ξ X) : (-x).coeff = -x.coeff := by rfl

@[simp] theorem coeff_sub (x y : PartitionAlgebra R ξ X) :
    (x - y).coeff = x.coeff - y.coeff := by rfl

/-- Ring structure on `PartitionAlgebra R ξ X` over a commutative ring `R` for finite `X`. -/
noncomputable instance instRing [Finite X] : Ring (PartitionAlgebra R ξ X) where
  __ := instSemiring
  __ := (inferInstance : AddCommGroup (PartitionAlgebra R ξ X))

end RingStructure

section RingChange

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {X : Type*} [Finite X]

/-- Functorial ring change `PartitionAlgebra R ξ X →+* PartitionAlgebra S (f ξ) X` along
a semiring homomorphism `f : R →+* S`. -/
noncomputable def mapRingHom (f : R →+* S) {ξ : R} :
    PartitionAlgebra R ξ X →+* PartitionAlgebra S (f ξ) X :=
  let _ : Algebra R (PartitionAlgebra S (f ξ) X) :=
    Algebra.compHom (PartitionAlgebra S (f ξ) X) f
  (lift (R := R) (ξ := ξ) (A := PartitionAlgebra S (f ξ) X) (fun d ↦ of d) one_def.symm
    (fun d₁ d₂ ↦ by
      rw [of_mul_of, Algebra.smul_def, Algebra.smul_def, Algebra.compHom_algebraMap_apply,
        map_pow f, map_pow (algebraMap S _)])).toRingHom

@[simp] theorem mapRingHom_of (f : R →+* S) {ξ : R} (d : PartitionDiagram X) :
    mapRingHom f (of d : PartitionAlgebra R ξ X) = of d := by
  let _ : Algebra R (PartitionAlgebra S (f ξ) X) :=
    Algebra.compHom (PartitionAlgebra S (f ξ) X) f
  exact lift_of (R := R) (ξ := ξ) (A := PartitionAlgebra S (f ξ) X) _ _ _ d

@[simp] theorem mapRingHom_algebraMap (f : R →+* S) {ξ : R} (r : R) :
    mapRingHom f (algebraMap R (PartitionAlgebra R ξ X) r) =
      algebraMap S (PartitionAlgebra S (f ξ) X) (f r) := by
  let _ : Algebra R (PartitionAlgebra S (f ξ) X) :=
    Algebra.compHom (PartitionAlgebra S (f ξ) X) f
  exact (lift (R := R) (ξ := ξ) (A := PartitionAlgebra S (f ξ) X) (fun d ↦ of d) _ _).commutes r

@[simp] theorem mapRingHom_smul (f : R →+* S) {ξ : R} (r : R)
    (x : PartitionAlgebra R ξ X) : mapRingHom f (r • x) = f r • mapRingHom f x := by
  rw [Algebra.smul_def, map_mul, mapRingHom_algebraMap, Algebra.smul_def]

/-- Coefficient-level formula for `mapRingHom f`. -/
theorem mapRingHom_def (f : R →+* S) {ξ : R} (x : PartitionAlgebra R ξ X) :
    mapRingHom f x = ofCoeff (Finsupp.mapRange f (map_zero f) x.coeff) := by
  obtain ⟨c, rfl⟩ := (coeffLinearEquiv R ξ X).symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero =>
    change mapRingHom f (ofCoeff 0 : PartitionAlgebra R ξ X) =
      ofCoeff (Finsupp.mapRange f (map_zero f) (ofCoeff 0 : PartitionAlgebra R ξ X).coeff)
    simp only [ofCoeff_zero, map_zero, Finsupp.mapRange_zero]
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [coeffLinearEquiv_symm_apply] at ih₁ ih₂ ⊢
    rw [ofCoeff_add, map_add, ih₁, ih₂, ← ofCoeff_add, Finsupp.mapRange_add (map_add f)]
  | single d r => simp [Finsupp.mapRange_single]

@[simp] theorem coeff_mapRingHom (f : R →+* S) {ξ : R} (x : PartitionAlgebra R ξ X)
    (d : PartitionDiagram X) : (mapRingHom f x).coeff d = f (x.coeff d) := by
  rw [mapRingHom_def, coeff_ofCoeff, Finsupp.mapRange_apply]

@[simp] theorem mapRingHom_id {ξ : R} :
    mapRingHom (RingHom.id R) (ξ := ξ) (X := X) = RingHom.id (PartitionAlgebra R ξ X) :=
  ringHom_ext (fun r ↦ (mapRingHom_algebraMap (RingHom.id R) r).trans rfl)
    (fun d ↦ mapRingHom_of (RingHom.id R) d)

/-- Functoriality of `mapRingHom` under composition of commutative-semiring homomorphisms. -/
theorem mapRingHom_comp (g : S →+* T) (f : R →+* S) {ξ : R} :
    mapRingHom (g.comp f) (ξ := ξ) (X := X) = (mapRingHom g).comp (mapRingHom f) :=
  RingHom.ext fun x ↦ ext <| Finsupp.ext fun d ↦ by simp

/-- `mapRingHom f` is injective whenever `f` is injective. -/
theorem mapRingHom_injective {f : R →+* S} (hf : Function.Injective f) {ξ : R} :
    Function.Injective (mapRingHom f (ξ := ξ) (X := X)) := fun _ _ hxy ↦
  ext <| Finsupp.ext fun d ↦ hf <| by simpa using congrArg (fun z ↦ z.coeff d) hxy

/-- `mapRingHom f` is surjective whenever `f` is surjective. -/
theorem mapRingHom_surjective {f : R →+* S} (hf : Function.Surjective f) {ξ : R} :
    Function.Surjective (mapRingHom f (ξ := ξ) (X := X)) := fun y ↦ by
  obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective f (map_zero f) hf y.coeff
  exact ⟨ofCoeff c, ext <| by rw [mapRingHom_def, coeff_ofCoeff, coeff_ofCoeff, hc]⟩

variable (X) in
/-- Transport along a parameter equality `h : ξ = ξ'` as an `R`-algebra equivalence. -/
noncomputable def congrParam {ξ ξ' : R} (h : ξ = ξ') :
    PartitionAlgebra R ξ X ≃ₐ[R] PartitionAlgebra R ξ' X :=
  AlgEquiv.ofAlgHom
    (lift (fun d ↦ of d) one_def.symm (fun d₁ d₂ ↦ by rw [h, of_mul_of]))
    (lift (fun d ↦ of d) one_def.symm (fun d₁ d₂ ↦ by rw [← h, of_mul_of]))
    (algHom_ext fun d ↦ by simp) (algHom_ext fun d ↦ by simp)

@[simp] theorem congrParam_of {ξ ξ' : R} (h : ξ = ξ') (d : PartitionDiagram X) :
    congrParam X h (of d) = of d :=
  lift_of (fun d ↦ of d) one_def.symm (fun d₁ d₂ ↦ by rw [h, of_mul_of]) d

@[simp] theorem congrParam_symm {ξ ξ' : R} (h : ξ = ξ') :
    (congrParam X h).symm = congrParam X h.symm := by rfl

/-- Functorial ring isomorphism `PartitionAlgebra R ξ X ≃+* PartitionAlgebra S (e ξ) X`
induced by a ring isomorphism `e : R ≃+* S`. -/
noncomputable def mapRingEquiv (e : R ≃+* S) {ξ : R} :
    PartitionAlgebra R ξ X ≃+* PartitionAlgebra S (e ξ) X :=
  let fwd : PartitionAlgebra R ξ X →+* PartitionAlgebra S (e ξ) X := mapRingHom (e : R →+* S)
  let bwd : PartitionAlgebra S (e ξ) X →+* PartitionAlgebra R ξ X :=
    (congrParam X (e.symm_apply_apply ξ)).toAlgHom.toRingHom.comp (mapRingHom (e.symm : S →+* R))
  have hfwd_alg (r : R) :
      fwd (algebraMap R (PartitionAlgebra R ξ X) r) =
        algebraMap S (PartitionAlgebra S (e ξ) X) (e r) :=
    mapRingHom_algebraMap (e : R →+* S) r
  have hfwd_of (d : PartitionDiagram X) : fwd (of d) = of d :=
    mapRingHom_of (e : R →+* S) d
  have hbwd_alg (s : S) :
      bwd (algebraMap S (PartitionAlgebra S (e ξ) X) s) =
        algebraMap R (PartitionAlgebra R ξ X) (e.symm s) :=
    (congrArg (congrParam X (e.symm_apply_apply ξ))
      (mapRingHom_algebraMap (e.symm : S →+* R) s)).trans
      ((congrParam X (e.symm_apply_apply ξ)).commutes (e.symm s))
  have hbwd_of (d : PartitionDiagram X) : bwd (of d) = of d :=
    (congrArg (congrParam X (e.symm_apply_apply ξ)) (mapRingHom_of (e.symm : S →+* R) d)).trans
      (congrParam_of (e.symm_apply_apply ξ) d)
  RingEquiv.ofRingHom fwd bwd
    (ringHom_ext (fun s ↦ by rw [RingHom.comp_apply, hbwd_alg, hfwd_alg, e.apply_symm_apply]; rfl)
      (fun d ↦ by rw [RingHom.comp_apply, hbwd_of, hfwd_of]; rfl))
    (ringHom_ext (fun r ↦ by rw [RingHom.comp_apply, hfwd_alg, hbwd_alg, e.symm_apply_apply]; rfl)
      (fun d ↦ by rw [RingHom.comp_apply, hfwd_of, hbwd_of]; rfl))

@[simp] theorem mapRingEquiv_apply (e : R ≃+* S) {ξ : R} (x : PartitionAlgebra R ξ X) :
    mapRingEquiv e x = mapRingHom (e : R →+* S) x := by rfl

@[simp] theorem mapRingEquiv_symm_of (e : R ≃+* S) {ξ : R} (d : PartitionDiagram X) :
    (mapRingEquiv e).symm (of d : PartitionAlgebra S (e ξ) X) = of d :=
  (mapRingEquiv e).injective (by
    rw [(mapRingEquiv e).apply_symm_apply, mapRingEquiv_apply, mapRingHom_of]; rfl)

end RingChange

/-! ### 3. Nontrivial Finite Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Non-commutativity witness: for every nontrivial commutative semiring `R` and parameter `ξ : R`,
`PartitionAlgebra R ξ (Fin 3)` is non-commutative. -/
theorem exists_mul_ne_comm_fin3 {R : Type*} [CommSemiring R] [Nontrivial R] (ξ : R) :
    ∃ x y : PartitionAlgebra R ξ (Fin 3), x * y ≠ y * x := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨ofPerm R ξ (Fin 3) (MonoidAlgebra.single σ 1),
    ofPerm R ξ (Fin 3) (MonoidAlgebra.single τ 1), fun h ↦ ?_⟩
  rw [← map_mul, ← map_mul] at h
  have hinj := ofPerm_injective R ξ (Fin 3) h
  have hne : σ * τ ≠ τ * σ := by decide
  have hcoeff := congrArg (fun z : MonoidAlgebra R (Equiv.Perm (Fin 3)) ↦ z.coeff (σ * τ)) hinj
  simp [MonoidAlgebra.single_mul_single, hne.symm] at hcoeff

/-- Floating-component witness on `Fin 2`: the rank-zero universal partition `e₀ = rankZero ⊤ ⊤`
satisfies `of e₀ * of e₀ = ξ • of e₀` (showing genuine `ξ`-scaling, and nilpotency at `ξ = 0`).
-/
theorem exists_floating_square_fin2 {R : Type*} [CommSemiring R] (ξ : R) :
    ∃ d : PartitionDiagram (Fin 2),
      IsIdempotentElem d ∧ (of d : PartitionAlgebra R ξ (Fin 2)) * of d = ξ • of d := by
  let e₀ : PartitionDiagram (Fin 2) := rankZero ⊤ ⊤
  have hflt : floatingCount e₀ e₀ = 1 := by
    rw [floatingCount_def, ← Nat.card_congr (middleFloatEquiv e₀ e₀)]
    have huniv : middleFloatSet e₀ e₀ = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun x y _ ↦ ⟨?_, ?_⟩
      · rintro ⟨z, hz⟩; exact absurd hz (by simp [e₀])
      · rintro ⟨z, hz⟩; exact absurd hz (by simp [e₀])
    have htop : (e₀.coker ⊔ e₀.ker).comap
        (Subtype.val : middleFloatSet e₀ e₀ → Fin 2) = ⊤ := by
      refine Setoid.ext fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      exact (le_sup_left : e₀.coker ≤ e₀.coker ⊔ e₀.ker)
        ((Setoid.ext_iff.mp (rankZero_coker (X := Fin 2) ⊤ ⊤) _ _).mpr trivial)
    rw [htop]
    let Q := Quotient (⊤ : Setoid (middleFloatSet e₀ e₀))
    let _ : Subsingleton Q := ⟨fun a b ↦ by
      induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
      exact Quotient.sound trivial⟩
    let _ : Unique Q := ⟨⟨Quotient.mk _ ⟨0, huniv.symm ▸ trivial⟩⟩,
      fun q ↦ Subsingleton.elim _ _⟩
    exact Nat.card_unique
  refine ⟨e₀, isIdempotentElem_rankZero ⊤ ⊤, ?_⟩
  rw [of_mul_of, hflt, pow_one, (isIdempotentElem_rankZero ⊤ ⊤).eq]

/-- Star-involution non-triviality and partial-permutation separation witnesses on `Fin 2`. -/
theorem exists_star_and_partialPerm_witnesses_fin2 {R : Type*} [CommSemiring R] [Nontrivial R]
    (ξ : R) :
    (∃ x : PartitionAlgebra R ξ (Fin 2), star x ≠ x) ∧
      PartitionDiagram.IsPartialPerm (1 : PartitionDiagram (Fin 2)) ∧
      (∃ d : PartitionDiagram (Fin 2), ¬ PartitionDiagram.IsPartialPerm d) := by
  let f : Fin 2 → Fin 2 := fun _ ↦ 0
  let d : PartitionDiagram (Fin 2) := ofFun f
  have hstar_ne : star d ≠ d := fun h ↦ by
    have hrel := congrArg (fun a : PartitionDiagram (Fin 2) ↦ a.Rel (Sum.inl 0) (Sum.inl 1)) h
    have hL : ¬ (star d).Rel (Sum.inl 0) (Sum.inl 1) := by
      simp [d, f, star_rel_iff]
    have hR : d.Rel (Sum.inl 0) (Sum.inl 1) := by simp [d, f]
    rw [hrel] at hL
    exact hL hR
  refine ⟨⟨of d, fun h ↦ ?_⟩, PartitionDiagram.isPartialPerm_one, ⟨d, fun hp ↦ ?_⟩⟩
  · rw [star_of] at h
    have hc := congrArg (fun z : PartitionAlgebra R ξ (Fin 2) ↦ z.coeff d) h
    simp [hstar_ne.symm] at hc
  · have hinj := PartitionDiagram.ofFun_isPartialPerm_iff.mp hp
    have h01 : (0 : Fin 2) = 1 := hinj (rfl : f 0 = f 1)
    exact absurd h01 (by decide)

end Witnesses

end PartitionAlgebra

end PaperLib
