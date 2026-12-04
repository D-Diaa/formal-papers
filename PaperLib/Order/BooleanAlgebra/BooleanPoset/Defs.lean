/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.OrthomodularPoset.Saturated
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.SymmDiff

/-!
# Boolean Posets and Symmetric Difference Operators

This module develops complementation operations on bounded posets
(`PaperLib.Order.IsComplementation`), the four equivalent Larmerová–Rachůnek cone identities
characterizing distributive posets (`PaperLib.Order.isDistributivePoset_tfae`), the theory of
*Boolean posets* (`PaperLib.BooleanPoset`)—distributive bounded partially ordered sets equipped
with complementation—and Chajda–Länger's set-valued symmetric difference operator
(`PaperLib.Order.symmDiffOp`).

In a distributive bounded poset, complements are unique (`PaperLib.Order.eq_of_isGLB_of_isLUB`),
which forces any complementation to be involutive (`PaperLib.Order.IsComplementation.involutive`)
and order-reversing (`PaperLib.Order.IsComplementation.antitone`), yielding an `Orthoposet`
structure (`PaperLib.BooleanPoset.ofComplementation`, `PaperLib.BooleanPoset.toOrthoposet`),
De Morgan duality for cones and extrema, and a conditional orthomodular law
(`PaperLib.BooleanPoset.isLUB_of_le_of_isGLB`) that produces an `OrthomodularPoset` whenever
orthogonal pairs admit suprema (`PaperLib.BooleanPoset.toOrthomodularPoset`). In full generality,
however, a `PaperLib.BooleanPoset` need not be an `OrthomodularPoset`, as demonstrated by the
10-element Boolean poset `PaperLib.Order.Fin4CardNeTwo` of subsets of `Fin 4` of cardinality
other than `2`. Finally, for any `PaperLib.BooleanPoset` (without finiteness or chain conditions),
`PaperLib.Order.symmDiffOp` satisfies the cancellation characterization
`PaperLib.Order.symmDiffOp a b = {⊥} ↔ a = b`.

## Main declarations

- `PaperLib.Order.IsComplementation`, `PaperLib.Order.isComplementation_def`,
  `PaperLib.Order.isComplementation_iff`,
  `PaperLib.Order.isGLB_bot_iff_lowerBounds_eq_singleton`,
  `PaperLib.Order.isLUB_top_iff_upperBounds_eq_singleton`,
  `PaperLib.Order.isGLB_pair_bot_iff_lowerBounds_eq_singleton`,
  `PaperLib.Order.isLUB_pair_top_iff_upperBounds_eq_singleton`,
  `PaperLib.Order.isComplementation_iff_cone_eq`: complementation predicates on bounded posets and
  singleton cone-equality bridges.
- `PaperLib.Order.IsDistributivePoset.upperBounds_lowerBounds_union_singleton`,
  `PaperLib.Order.isDistributivePoset_iff_upperBounds_lowerBounds`,
  `PaperLib.Order.IsDistributivePoset.upperBounds_lowerBounds_pair_union_singleton`,
  `PaperLib.Order.isDistributivePoset_iff_upperBounds_lowerBounds_pair`,
  `PaperLib.Order.IsDistributivePoset.lowerBounds_upperBounds_lowerBounds_pair`,
  `PaperLib.Order.isDistributivePoset_iff_lowerBounds_upperBounds_lowerBounds_pair`,
  `PaperLib.Order.isDistributivePoset_tfae`: equivalence of the four Larmerová–Rachůnek cone laws
  for distributive posets.
- `PaperLib.Order.le_of_isGLB_bot_of_isLUB_top`, `PaperLib.Order.eq_of_isGLB_of_isLUB`,
  `PaperLib.Order.IsComplementation.unique`, `PaperLib.Order.IsComplementation.involutive`,
  `PaperLib.Order.IsComplementation.antitone`: uniqueness, automatic involution, and automatic
  order-reversal of complements in distributive bounded posets.
- `PaperLib.BooleanPoset`, `PaperLib.BooleanPoset.ofComplementation`,
  `PaperLib.BooleanPoset.ofConeEq`, `PaperLib.BooleanPoset.eq_compl_of_isGLB_of_isLUB`,
  `PaperLib.BooleanPoset.compl_involutive`, `PaperLib.BooleanPoset.compl_antitone`,
  `PaperLib.BooleanPoset.lowerBounds_compl`, `PaperLib.BooleanPoset.upperBounds_compl`,
  `PaperLib.BooleanPoset.complOrderIso`, De Morgan cone and bound laws: typeclass of Boolean
  posets and its involutive, order-reversing, and De Morgan calculus.
- `PaperLib.BooleanPoset.toOrthoposet`, `PaperLib.BooleanPoset.isLUB_of_le_of_isGLB`,
  `PaperLib.BooleanPoset.isGLB_of_le_of_isLUB`, `PaperLib.BooleanPoset.toOrthomodularPoset`,
  `PaperLib.OrthomodularPoset.toBooleanPoset`, `PaperLib.BooleanAlgebra.toBooleanPoset`,
  `PaperLib.BooleanPoset.toBooleanAlgebra`, `PaperLib.BooleanPoset.instOrderDual`,
  `PaperLib.BooleanPoset.orderDual_iff`: canonical bridges to `Orthoposet`, `OrthomodularPoset`,
  and `BooleanAlgebra`, together with order-dual permanence.
- `PaperLib.Order.symmDiffOp`, `PaperLib.Order.symmDiffOp_def`,
  `PaperLib.Order.mem_symmDiffOp_iff`, `PaperLib.Order.symmDiffOp_comm`,
  `PaperLib.BooleanPoset.symmDiffOp_self`, `PaperLib.BooleanPoset.symmDiffOp_eq_singleton_bot_iff`:
  Chajda–Länger symmetric difference on posets, commutativity, idempotence to `{⊥}`, and
  cancellation in arbitrary Boolean posets.
- `PaperLib.BooleanPoset.exists_nontrivial`, `PaperLib.Order.Fin4CardNeTwo`,
  `PaperLib.Order.Fin4CardNeTwo.instBooleanPoset`,
  `PaperLib.Order.Fin4CardNeTwo.symmDiffOp_singleton0_singleton1`,
  `PaperLib.Order.not_exists_lattice_fin4CardNeTwo`,
  `PaperLib.Order.not_exists_orthomodularPoset_fin4CardNeTwo`: nontriviality and 10-element
  non-lattice, non-orthomodular Boolean poset witness.

## References

- Jana Larmerová and Jiří Rachůnek, *Translations of distributive and modular ordered sets*,
  Acta Universitatis Palackianae Olomucensis. Facultas Rerum Naturalium. Mathematica, 1988.
- Milan Matoušek and Pavel Pták, *Orthocomplemented Posets with a Symmetric Difference*,
  Order, 2009, `doi:10.1007/s11083-008-9102-8`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, 2002, `doi:10.1017/cbo9780511809088`, ISBN 0-521-78451-4.
-/

public section

namespace PaperLib

open _root_.Order (maximalElements mem_maximalElements_iff)
open PaperLib.Order

namespace Order

/-! ### Complementation predicate and cone-equality bridges -/

section Complementation

/-- A unary operation `c : P → P` on a bounded partially ordered set `P` is a
*complementation* if `⊥` is the greatest lower bound and `⊤` is the least upper bound of
`{x, c x}` for every `x : P`. -/
def IsComplementation {P : Type*} [PartialOrder P] [BoundedOrder P] (c : P → P) : Prop :=
  ∀ x : P, IsGLB {x, c x} ⊥ ∧ IsLUB {x, c x} ⊤

/-- Definitional unfolding of `PaperLib.Order.IsComplementation`. -/
theorem isComplementation_def {P : Type*} [PartialOrder P] [BoundedOrder P] (c : P → P) :
    IsComplementation c = (∀ x : P, IsGLB {x, c x} ⊥ ∧ IsLUB {x, c x} ⊤) := by
  rfl

/-- Logical characterization of `PaperLib.Order.IsComplementation`. -/
theorem isComplementation_iff {P : Type*} [PartialOrder P] [BoundedOrder P] (c : P → P) :
    IsComplementation c ↔ ∀ x : P, IsGLB {x, c x} ⊥ ∧ IsLUB {x, c x} ⊤ := by
  rfl

/-- In a partial order with bottom element `⊥`, `⊥` is the greatest lower bound of `s` if and
only if `lowerBounds s = {⊥}`. -/
theorem isGLB_bot_iff_lowerBounds_eq_singleton {P : Type*} [PartialOrder P] [OrderBot P]
    {s : Set P} :
    IsGLB s ⊥ ↔ lowerBounds s = {⊥} := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun w hw ↦ le_bot_iff.mp (h.2 hw)) ?_, fun h ↦ ?_⟩
  · intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact bot_mem_lowerBounds s
  · refine ⟨?_, fun w hw ↦ le_of_eq (Set.mem_singleton_iff.mp (h ▸ hw))⟩
    rw [h]
    exact Set.mem_singleton ⊥

/-- In a partial order with top element `⊤`, `⊤` is the least upper bound of `s` if and only
if `upperBounds s = {⊤}`. -/
theorem isLUB_top_iff_upperBounds_eq_singleton {P : Type*} [PartialOrder P] [OrderTop P]
    {s : Set P} :
    IsLUB s ⊤ ↔ upperBounds s = {⊤} := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun w hw ↦ top_le_iff.mp (h.2 hw)) ?_, fun h ↦ ?_⟩
  · intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact top_mem_upperBounds s
  · refine ⟨?_, fun w hw ↦ le_of_eq (Set.mem_singleton_iff.mp (h ▸ hw)).symm⟩
    rw [h]
    exact Set.mem_singleton ⊤

/-- In a partial order with bottom element `⊥`, `IsGLB {x, y} ⊥` holds if and only if
`lowerBounds {x, y} = {⊥}`. -/
theorem isGLB_pair_bot_iff_lowerBounds_eq_singleton {P : Type*} [PartialOrder P] [OrderBot P]
    {x y : P} :
    IsGLB {x, y} ⊥ ↔ lowerBounds {x, y} = {⊥} :=
  isGLB_bot_iff_lowerBounds_eq_singleton

/-- In a partial order with top element `⊤`, `IsLUB {x, y} ⊤` holds if and only if
`upperBounds {x, y} = {⊤}`. -/
theorem isLUB_pair_top_iff_upperBounds_eq_singleton {P : Type*} [PartialOrder P] [OrderTop P]
    {x y : P} :
    IsLUB {x, y} ⊤ ↔ upperBounds {x, y} = {⊤} :=
  isLUB_top_iff_upperBounds_eq_singleton

/-- A unary operation `c : P → P` is a complementation on `P` if and only if
`lowerBounds {x, c x} = {⊥}` and `upperBounds {x, c x} = {⊤}` for every `x : P`. -/
theorem isComplementation_iff_cone_eq {P : Type*} [PartialOrder P] [BoundedOrder P]
    (c : P → P) :
    IsComplementation c ↔
      ∀ x : P, lowerBounds {x, c x} = {⊥} ∧ upperBounds {x, c x} = {⊤} := by
  simp only [isComplementation_iff, isGLB_pair_bot_iff_lowerBounds_eq_singleton,
    isLUB_pair_top_iff_upperBounds_eq_singleton]

end Complementation

/-! ### Four equivalent Larmerová–Rachůnek distributive poset conditions -/

section DistributiveEquivalences

variable {P : Type*} [PartialOrder P]

/-- Second Larmerová–Rachůnek distributive cone identity:
`U(L(U(x, y) ∪ {z})) = U(L(x, z) ∪ L(y, z))`. -/
theorem IsDistributivePoset.upperBounds_lowerBounds_union_singleton [IsDistributivePoset P]
    (x y z : P) :
    upperBounds (lowerBounds (upperBounds {x, y} ∪ {z})) =
      upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}) := by
  have h := congrArg upperBounds
    (IsDistributivePoset.lowerBounds_upperBounds_union_singleton x y z)
  rwa [upperBounds_lowerBounds_upperBounds] at h

/-- Characterization of `Order.IsDistributivePoset` via
`U(L(U(x, y) ∪ {z})) = U(L(x, z) ∪ L(y, z))`. -/
theorem isDistributivePoset_iff_upperBounds_lowerBounds :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        upperBounds (lowerBounds (upperBounds {x, y} ∪ {z})) =
          upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}) := by
  refine ⟨fun _ ↦ IsDistributivePoset.upperBounds_lowerBounds_union_singleton,
    fun h ↦ ⟨fun x y z ↦ ?_⟩⟩
  have h' := congrArg lowerBounds (h x y z)
  rwa [lowerBounds_upperBounds_lowerBounds] at h'

/-- Third Larmerová–Rachůnek distributive cone identity:
`U(L(x, y) ∪ {z}) = U(L(U(x, z) ∪ U(y, z)))`. -/
theorem IsDistributivePoset.upperBounds_lowerBounds_pair_union_singleton [IsDistributivePoset P]
    (x y z : P) :
    upperBounds (lowerBounds {x, y} ∪ {z}) =
      upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})) := by
  have h := IsDistributivePoset.upperBounds_singleton_union_lowerBounds z x y
  rwa [Set.union_comm {z}, Set.pair_comm z x, Set.pair_comm z y] at h

/-- Characterization of `Order.IsDistributivePoset` via
`U(L(x, y) ∪ {z}) = U(L(U(x, z) ∪ U(y, z)))`. -/
theorem isDistributivePoset_iff_upperBounds_lowerBounds_pair :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        upperBounds (lowerBounds {x, y} ∪ {z}) =
          upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})) := by
  refine ⟨fun _ ↦ IsDistributivePoset.upperBounds_lowerBounds_pair_union_singleton,
    fun h ↦ isDistributivePoset_iff_upperBounds.mpr fun x y z ↦ ?_⟩
  have h' := h y z x
  rwa [Set.union_comm _ {x}, Set.pair_comm y x, Set.pair_comm z x] at h'

/-- Fourth Larmerová–Rachůnek distributive cone identity:
`L(U(L(x, y) ∪ {z})) = L(U(x, z) ∪ U(y, z))`. -/
theorem IsDistributivePoset.lowerBounds_upperBounds_lowerBounds_pair [IsDistributivePoset P]
    (x y z : P) :
    lowerBounds (upperBounds (lowerBounds {x, y} ∪ {z})) =
      lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z}) := by
  have h := congrArg lowerBounds
    (IsDistributivePoset.upperBounds_lowerBounds_pair_union_singleton x y z)
  rwa [lowerBounds_upperBounds_lowerBounds] at h

/-- Characterization of `Order.IsDistributivePoset` via
`L(U(L(x, y) ∪ {z})) = L(U(x, z) ∪ U(y, z))`. -/
theorem isDistributivePoset_iff_lowerBounds_upperBounds_lowerBounds_pair :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        lowerBounds (upperBounds (lowerBounds {x, y} ∪ {z})) =
          lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z}) := by
  refine ⟨fun _ ↦ IsDistributivePoset.lowerBounds_upperBounds_lowerBounds_pair,
    fun h ↦ isDistributivePoset_iff_upperBounds_lowerBounds_pair.mpr fun x y z ↦ ?_⟩
  have h' := congrArg upperBounds (h x y z)
  rwa [upperBounds_lowerBounds_upperBounds] at h'

variable (P) in
/-- Equivalence on any partially ordered set `P` between the four Larmerová–Rachůnek cone
identities characterizing `Order.IsDistributivePoset`. -/
theorem isDistributivePoset_tfae :
    List.TFAE
      [∀ x y z : P,
        lowerBounds (upperBounds {x, y} ∪ {z}) =
          lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})),
       ∀ x y z : P,
        upperBounds (lowerBounds (upperBounds {x, y} ∪ {z})) =
          upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}),
       ∀ x y z : P,
        upperBounds (lowerBounds {x, y} ∪ {z}) =
          upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})),
       ∀ x y z : P,
        lowerBounds (upperBounds (lowerBounds {x, y} ∪ {z})) =
          lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})] := by
  tfae_have 1 ↔ 2 :=
    isDistributivePoset_iff.symm.trans isDistributivePoset_iff_upperBounds_lowerBounds
  tfae_have 1 ↔ 3 :=
    isDistributivePoset_iff.symm.trans isDistributivePoset_iff_upperBounds_lowerBounds_pair
  tfae_have 1 ↔ 4 :=
    isDistributivePoset_iff.symm.trans
      isDistributivePoset_iff_lowerBounds_upperBounds_lowerBounds_pair
  tfae_finish

end DistributiveEquivalences

/-! ### Uniqueness of complements in distributive bounded posets -/

section UniquenessOfComplements

/-- In a distributive bounded poset, `IsGLB {x, y} ⊥` and `IsLUB {x, z} ⊤` imply `y ≤ z`. -/
theorem le_of_isGLB_bot_of_isLUB_top {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsDistributivePoset P] {x y z : P}
    (hxy : IsGLB {x, y} ⊥) (hxz : IsLUB {x, z} ⊤) :
    y ≤ z := by
  have hy_mem : y ∈ lowerBounds (upperBounds {z, x} ∪ {y}) := by
    rintro u (hu | hu)
    · rw [Set.pair_comm] at hu
      exact le_top.trans (hxz.2 hu)
    · rw [Set.mem_singleton_iff.mp hu]
  rw [IsDistributivePoset.lowerBounds_upperBounds_union_singleton z x y] at hy_mem
  refine hy_mem ?_
  rintro t (ht | ht)
  · exact ht (Set.mem_insert z {y})
  · exact (hxy.2 ht).trans bot_le

/-- Uniqueness of complements in a distributive bounded poset: if `y` and `z` both satisfy
`IsGLB {x, ·} ⊥` and `IsLUB {x, ·} ⊤`, then `y = z`. -/
theorem eq_of_isGLB_of_isLUB {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsDistributivePoset P] {x y z : P}
    (hxy_glb : IsGLB {x, y} ⊥) (hxy_lub : IsLUB {x, y} ⊤)
    (hxz_glb : IsGLB {x, z} ⊥) (hxz_lub : IsLUB {x, z} ⊤) :
    y = z :=
  le_antisymm
    (le_of_isGLB_bot_of_isLUB_top hxy_glb hxz_lub)
    (le_of_isGLB_bot_of_isLUB_top hxz_glb hxy_lub)

/-- A distributive bounded poset admits at most one complementation operation. -/
theorem IsComplementation.unique {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsDistributivePoset P] {c₁ c₂ : P → P}
    (hc₁ : IsComplementation c₁) (hc₂ : IsComplementation c₂) :
    c₁ = c₂ :=
  funext fun x ↦ eq_of_isGLB_of_isLUB (hc₁ x).1 (hc₁ x).2 (hc₂ x).1 (hc₂ x).2

/-- Any complementation on a distributive bounded poset is automatically involutive. -/
theorem IsComplementation.involutive {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsDistributivePoset P] {c : P → P} (hc : IsComplementation c) :
    Function.Involutive c := fun x ↦
  eq_of_isGLB_of_isLUB (hc (c x)).1 (hc (c x)).2
    (Set.pair_comm x (c x) ▸ (hc x).1) (Set.pair_comm x (c x) ▸ (hc x).2)

/-- Any complementation on a distributive bounded poset is automatically order-reversing. -/
theorem IsComplementation.antitone {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsDistributivePoset P] {c : P → P} (hc : IsComplementation c) :
    Antitone c := fun x y h ↦ by
  have hglb : IsGLB {x, c y} ⊥ := by
    refine ⟨bot_mem_lowerBounds _, fun w hw ↦ (hc y).1.2 ?_⟩
    intro u hu
    rcases hu with hu | hu <;> rw [hu]
    · exact (hw (Set.mem_insert x {c y})).trans h
    · exact hw (Set.mem_insert_of_mem x rfl)
  exact le_of_isGLB_bot_of_isLUB_top hglb (hc x).2

end UniquenessOfComplements

end Order

/-! ### Boolean posets and their basic calculus -/

/-- A *Boolean poset* is a distributive bounded partially ordered set equipped with a
complementation operation `ᶜ` (equivalently, a distributive `Orthoposet`, since cone distributivity
forces any complementation on a bounded poset to be involutive and order-reversing; see
`PaperLib.BooleanPoset.ofComplementation` and `PaperLib.BooleanPoset.ofConeEq`). -/
class BooleanPoset (B : Type*) extends Orthoposet B, Order.IsDistributivePoset B

namespace BooleanPoset

/-- Construct a `BooleanPoset` from a distributive bounded poset with complementation laws
`IsGLB {x, xᶜ} ⊥` and `IsLUB {x, xᶜ} ⊤`; involution and antitonicity follow automatically from
cone distributivity. -/
@[expose, instance_reducible]
def ofComplementation {B : Type*} [PartialOrder B] [BoundedOrder B] [Compl B]
    [Order.IsDistributivePoset B]
    (hglb : ∀ x : B, IsGLB {x, xᶜ} ⊥)
    (hlub : ∀ x : B, IsLUB {x, xᶜ} ⊤) :
    BooleanPoset B where
  isGLB_compl := hglb
  isLUB_compl := hlub
  compl_compl :=
    Order.IsComplementation.involutive
      ((Order.isComplementation_iff _).mpr fun x ↦ ⟨hglb x, hlub x⟩)
  compl_anti {_ _} h :=
    Order.IsComplementation.antitone
      ((Order.isComplementation_iff _).mpr fun x ↦ ⟨hglb x, hlub x⟩) h

/-- Construct a `BooleanPoset` from cone-equality laws `lowerBounds {x, xᶜ} = {⊥}` and
`upperBounds {x, xᶜ} = {⊤}`. -/
@[expose, instance_reducible]
def ofConeEq {B : Type*} [PartialOrder B] [BoundedOrder B] [Compl B]
    [Order.IsDistributivePoset B]
    (hlow : ∀ x : B, lowerBounds {x, xᶜ} = {⊥})
    (hup : ∀ x : B, upperBounds {x, xᶜ} = {⊤}) :
    BooleanPoset B :=
  ofComplementation
    (fun x ↦ Order.isGLB_pair_bot_iff_lowerBounds_eq_singleton.mpr (hlow x))
    (fun x ↦ Order.isLUB_pair_top_iff_upperBounds_eq_singleton.mpr (hup x))

section Calculus

variable {B : Type*} [BooleanPoset B]

/-- Complementation in a Boolean poset satisfies `PaperLib.Order.IsComplementation`. -/
theorem isComplementation : Order.IsComplementation (Compl.compl : B → B) :=
  (Order.isComplementation_iff _).mpr fun x ↦ ⟨Orthoposet.isGLB_compl x, Orthoposet.isLUB_compl x⟩

/-- Any element `y` satisfying `IsGLB {x, y} ⊥` and `IsLUB {x, y} ⊤` in a Boolean poset equals
`xᶜ`. -/
theorem eq_compl_of_isGLB_of_isLUB {x y : B}
    (hglb : IsGLB {x, y} ⊥) (hlub : IsLUB {x, y} ⊤) :
    y = xᶜ :=
  Order.eq_of_isGLB_of_isLUB hglb hlub (Orthoposet.isGLB_compl x) (Orthoposet.isLUB_compl x)

/-- Left-ordered greatest lower bound property `IsGLB {xᶜ, x} ⊥` in a Boolean poset. -/
theorem isGLB_compl_left (x : B) : IsGLB {xᶜ, x} ⊥ :=
  Set.pair_comm x xᶜ ▸ Orthoposet.isGLB_compl x

/-- Left-ordered least upper bound property `IsLUB {xᶜ, x} ⊤` in a Boolean poset. -/
theorem isLUB_compl_left (x : B) : IsLUB {xᶜ, x} ⊤ :=
  Set.pair_comm x xᶜ ▸ Orthoposet.isLUB_compl x

/-- In a Boolean poset, `lowerBounds {x, xᶜ} = {⊥}`. -/
theorem lowerBounds_compl (x : B) : lowerBounds {x, xᶜ} = {⊥} :=
  Order.isGLB_pair_bot_iff_lowerBounds_eq_singleton.mp (Orthoposet.isGLB_compl x)

/-- In a Boolean poset, `upperBounds {x, xᶜ} = {⊤}`. -/
theorem upperBounds_compl (x : B) : upperBounds {x, xᶜ} = {⊤} :=
  Order.isLUB_pair_top_iff_upperBounds_eq_singleton.mp (Orthoposet.isLUB_compl x)

/-- Left-ordered lower cone identity `lowerBounds {xᶜ, x} = {⊥}` in a Boolean poset. -/
theorem lowerBounds_compl_left (x : B) : lowerBounds {xᶜ, x} = {⊥} :=
  Set.pair_comm x xᶜ ▸ lowerBounds_compl x

/-- Left-ordered upper cone identity `upperBounds {xᶜ, x} = {⊤}` in a Boolean poset. -/
theorem upperBounds_compl_left (x : B) : upperBounds {xᶜ, x} = {⊤} :=
  Set.pair_comm x xᶜ ▸ upperBounds_compl x

/-- Complementation on a Boolean poset is involutive as a function. -/
theorem compl_involutive : Function.Involutive (Compl.compl : B → B) :=
  Orthoposet.compl_compl

/-- Complementation on a Boolean poset is injective. -/
theorem compl_injective : Function.Injective (Compl.compl : B → B) :=
  compl_involutive.injective

/-- Complementation on a Boolean poset is surjective. -/
theorem compl_surjective : Function.Surjective (Compl.compl : B → B) :=
  compl_involutive.surjective

/-- Complementation on a Boolean poset is bijective. -/
theorem compl_bijective : Function.Bijective (Compl.compl : B → B) :=
  compl_involutive.bijective

/-- Complementation in a Boolean poset is injective: `xᶜ = yᶜ ↔ x = y`. -/
theorem compl_inj {x y : B} : xᶜ = yᶜ ↔ x = y :=
  compl_injective.eq_iff

/-- Involution symmetry for equality against a complement: `xᶜ = y ↔ x = yᶜ`. -/
theorem compl_eq_iff_eq_compl {x y : B} : xᶜ = y ↔ x = yᶜ :=
  ⟨fun h ↦ by rw [← h, Orthoposet.compl_compl], fun h ↦ by rw [h, Orthoposet.compl_compl]⟩

/-- Order-reversing characterization of complementation in a Boolean poset: `xᶜ ≤ yᶜ ↔ y ≤ x`. -/
theorem compl_le_compl_iff {x y : B} : xᶜ ≤ yᶜ ↔ y ≤ x :=
  ⟨fun h ↦ by simpa only [Orthoposet.compl_compl] using Orthoposet.compl_anti h,
    Orthoposet.compl_anti⟩

/-- Galois symmetry of `≤` against complementation on the right. -/
theorem le_compl_iff_le_compl {x y : B} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [← compl_le_compl_iff, Orthoposet.compl_compl]

/-- Galois symmetry of `≤` against complementation on the left. -/
theorem compl_le_iff_compl_le {x y : B} : xᶜ ≤ y ↔ yᶜ ≤ x := by
  rw [← compl_le_compl_iff, Orthoposet.compl_compl]

/-- The complement of `⊥` in a Boolean poset is `⊤`. -/
theorem compl_bot : (⊥ : B)ᶜ = ⊤ :=
  eq_top_iff.mpr
    (by simpa only [Orthoposet.compl_compl] using Orthoposet.compl_anti (bot_le : (⊥ : B) ≤ ⊤ᶜ))

/-- The complement of `⊤` in a Boolean poset is `⊥`. -/
theorem compl_top : (⊤ : B)ᶜ = ⊥ := by
  rw [← compl_bot, Orthoposet.compl_compl]

/-- Characterization of `xᶜ = ⊤` as `x = ⊥` in a Boolean poset. -/
theorem compl_eq_top {x : B} : xᶜ = ⊤ ↔ x = ⊥ := by
  rw [← compl_bot, compl_inj]

/-- Characterization of `xᶜ = ⊥` as `x = ⊤` in a Boolean poset. -/
theorem compl_eq_bot {x : B} : xᶜ = ⊥ ↔ x = ⊤ := by
  rw [← compl_top, compl_inj]

/-- An element of a Boolean poset lies below its own complement if and only if it is `⊥`. -/
@[simp, grind =]
theorem le_compl_self_iff {x : B} : x ≤ xᶜ ↔ x = ⊥ := by
  refine ⟨fun h ↦ le_bot_iff.mp ((Orthoposet.isGLB_compl x).2 ?_), fun h ↦ h ▸ bot_le⟩
  rintro y (rfl | rfl)
  · exact le_rfl
  · exact h

/-- A complement `xᶜ` lies below `x` in a Boolean poset if and only if `x = ⊤`. -/
@[simp, grind =]
theorem compl_le_self_iff {x : B} : xᶜ ≤ x ↔ x = ⊤ := by
  rw [← compl_eq_bot, ← le_compl_self_iff, Orthoposet.compl_compl]

/-- Complementation on a Boolean poset is antitone. -/
theorem compl_antitone : Antitone (Compl.compl : B → B) :=
  fun _ _ h ↦ Orthoposet.compl_anti h

/-- Complementation as an order isomorphism `B ≃o Bᵒᵈ` between a Boolean poset and its dual. -/
@[expose]
def complOrderIso : B ≃o Bᵒᵈ where
  toFun x := OrderDual.toDual xᶜ
  invFun x := (OrderDual.ofDual x)ᶜ
  left_inv := Orthoposet.compl_compl
  right_inv x := OrderDual.toDual.injective (Orthoposet.compl_compl (OrderDual.ofDual x))
  map_rel_iff' := compl_le_compl_iff

/-- Evaluation of `BooleanPoset.complOrderIso` on an element `x`. -/
@[simp, grind =]
theorem complOrderIso_apply (x : B) : complOrderIso x = OrderDual.toDual xᶜ :=
  rfl

/-- Evaluation of `BooleanPoset.complOrderIso.symm` on a dual element `x`. -/
@[simp, grind =]
theorem complOrderIso_symm_apply (x : Bᵒᵈ) :
    complOrderIso.symm x = (OrderDual.ofDual x)ᶜ :=
  rfl

/-! ### De Morgan duality for cones, extrema, `IsGLB`, and `IsLUB` -/

/-- `aᶜ` is a lower bound of `Compl.compl '' s` if and only if `a` is an upper bound of `s`. -/
theorem mem_lowerBounds_image_compl_iff {s : Set B} {a : B} :
    aᶜ ∈ lowerBounds (Compl.compl '' s) ↔ a ∈ upperBounds s := by
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, compl_le_compl_iff]

/-- `aᶜ` is an upper bound of `Compl.compl '' s` if and only if `a` is a lower bound of `s`. -/
theorem mem_upperBounds_image_compl_iff {s : Set B} {a : B} :
    aᶜ ∈ upperBounds (Compl.compl '' s) ↔ a ∈ lowerBounds s := by
  simp only [mem_upperBounds, mem_lowerBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, compl_le_compl_iff]

/-- De Morgan law for lower cones: `L(sᶜ) = (U(s))ᶜ`. -/
theorem lowerBounds_image_compl (s : Set B) :
    lowerBounds (Compl.compl '' s) = Compl.compl '' upperBounds s := by
  ext u
  obtain ⟨v, rfl⟩ := compl_surjective u
  rw [compl_injective.mem_set_image, mem_lowerBounds_image_compl_iff]

/-- De Morgan law for upper cones: `U(sᶜ) = (L(s))ᶜ`. -/
theorem upperBounds_image_compl (s : Set B) :
    upperBounds (Compl.compl '' s) = Compl.compl '' lowerBounds s := by
  ext u
  obtain ⟨v, rfl⟩ := compl_surjective u
  rw [compl_injective.mem_set_image, mem_upperBounds_image_compl_iff]

/-- Binary De Morgan law for lower cones: `L(xᶜ, yᶜ) = (U(x, y))ᶜ`. -/
theorem lowerBounds_pair_compl (x y : B) :
    lowerBounds {xᶜ, yᶜ} = Compl.compl '' upperBounds {x, y} := by
  rw [← Set.image_pair Compl.compl x y, lowerBounds_image_compl]

/-- Binary De Morgan law for upper cones: `U(xᶜ, yᶜ) = (L(x, y))ᶜ`. -/
theorem upperBounds_pair_compl (x y : B) :
    upperBounds {xᶜ, yᶜ} = Compl.compl '' lowerBounds {x, y} := by
  rw [← Set.image_pair Compl.compl x y, upperBounds_image_compl]

/-- De Morgan duality for greatest lower bounds of complement images:
`IsGLB (Compl.compl '' s) aᶜ ↔ IsLUB s a`. -/
theorem isGLB_image_compl_iff {s : Set B} {a : B} :
    IsGLB (Compl.compl '' s) aᶜ ↔ IsLUB s a := by
  refine ⟨fun ⟨hlo, hmax⟩ ↦ ⟨mem_lowerBounds_image_compl_iff.mp hlo, fun b hb ↦ ?_⟩,
    fun ⟨hup, hmin⟩ ↦ ⟨mem_lowerBounds_image_compl_iff.mpr hup, fun b hb ↦ ?_⟩⟩
  · exact compl_le_compl_iff.mp (hmax (mem_lowerBounds_image_compl_iff.mpr hb))
  · obtain ⟨c, rfl⟩ := compl_surjective b
    exact compl_le_compl_iff.mpr (hmin (mem_lowerBounds_image_compl_iff.mp hb))

/-- De Morgan duality for least upper bounds of complement images:
`IsLUB (Compl.compl '' s) aᶜ ↔ IsGLB s a`. -/
theorem isLUB_image_compl_iff {s : Set B} {a : B} :
    IsLUB (Compl.compl '' s) aᶜ ↔ IsGLB s a := by
  refine ⟨fun ⟨hup, hmin⟩ ↦ ⟨mem_upperBounds_image_compl_iff.mp hup, fun b hb ↦ ?_⟩,
    fun ⟨hlo, hmax⟩ ↦ ⟨mem_upperBounds_image_compl_iff.mpr hlo, fun b hb ↦ ?_⟩⟩
  · exact compl_le_compl_iff.mp (hmin (mem_upperBounds_image_compl_iff.mpr hb))
  · obtain ⟨c, rfl⟩ := compl_surjective b
    exact compl_le_compl_iff.mpr (hmax (mem_upperBounds_image_compl_iff.mp hb))

/-- De Morgan duality for greatest lower bounds: `IsGLB (Compl.compl '' s) a ↔ IsLUB s aᶜ`. -/
theorem isGLB_image_compl_iff_isLUB {s : Set B} {a : B} :
    IsGLB (Compl.compl '' s) a ↔ IsLUB s aᶜ := by
  obtain ⟨v, rfl⟩ := compl_surjective a
  rw [Orthoposet.compl_compl]
  exact isGLB_image_compl_iff

/-- De Morgan duality for least upper bounds: `IsLUB (Compl.compl '' s) a ↔ IsGLB s aᶜ`. -/
theorem isLUB_image_compl_iff_isGLB {s : Set B} {a : B} :
    IsLUB (Compl.compl '' s) a ↔ IsGLB s aᶜ := by
  obtain ⟨v, rfl⟩ := compl_surjective a
  rw [Orthoposet.compl_compl]
  exact isLUB_image_compl_iff

/-- Binary De Morgan duality relating `IsGLB {xᶜ, yᶜ} zᶜ` and `IsLUB {x, y} z`. -/
theorem isGLB_pair_compl_iff {x y z : B} : IsGLB {xᶜ, yᶜ} zᶜ ↔ IsLUB {x, y} z := by
  simpa only [Set.image_pair] using (isGLB_image_compl_iff (s := {x, y}) (a := z))

/-- Binary De Morgan duality relating `IsLUB {xᶜ, yᶜ} zᶜ` and `IsGLB {x, y} z`. -/
theorem isLUB_pair_compl_iff {x y z : B} : IsLUB {xᶜ, yᶜ} zᶜ ↔ IsGLB {x, y} z := by
  simpa only [Set.image_pair] using (isLUB_image_compl_iff (s := {x, y}) (a := z))

/-- Binary De Morgan duality relating `IsGLB {xᶜ, yᶜ} z` and `IsLUB {x, y} zᶜ`. -/
theorem isGLB_pair_compl_iff_isLUB {x y z : B} : IsGLB {xᶜ, yᶜ} z ↔ IsLUB {x, y} zᶜ := by
  simpa only [Set.image_pair] using (isGLB_image_compl_iff_isLUB (s := {x, y}) (a := z))

/-- Binary De Morgan duality relating `IsLUB {xᶜ, yᶜ} z` and `IsGLB {x, y} zᶜ`. -/
theorem isLUB_pair_compl_iff_isGLB {x y z : B} : IsLUB {xᶜ, yᶜ} z ↔ IsGLB {x, y} zᶜ := by
  simpa only [Set.image_pair] using (isLUB_image_compl_iff_isGLB (s := {x, y}) (a := z))

/-- De Morgan duality for minimal upper bounds: `Min U(sᶜ) = (Max L(s))ᶜ`. -/
theorem minimalElements_upperBounds_image_compl (s : Set B) :
    Order.minimalElements (upperBounds (Compl.compl '' s)) =
      Compl.compl '' Order.maximalElements (lowerBounds s) := by
  ext u
  obtain ⟨v, rfl⟩ := compl_surjective u
  rw [compl_injective.mem_set_image]
  simp only [Order.mem_minimalElements_iff, Order.mem_maximalElements_iff,
    mem_upperBounds_image_compl_iff]
  refine ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, fun w hw hvw ↦ compl_injective (hmin wᶜ
    (mem_upperBounds_image_compl_iff.mpr hw) (compl_le_compl_iff.mpr hvw))⟩,
    fun ⟨hv, hmax⟩ ↦ ⟨hv, fun w hw hwv ↦ ?_⟩⟩
  obtain ⟨z, rfl⟩ := compl_surjective w
  rw [compl_inj]
  exact hmax z (mem_upperBounds_image_compl_iff.mp hw) (compl_le_compl_iff.mp hwv)

/-- De Morgan duality for maximal lower bounds: `Max L(sᶜ) = (Min U(s))ᶜ`. -/
theorem maximalElements_lowerBounds_image_compl (s : Set B) :
    Order.maximalElements (lowerBounds (Compl.compl '' s)) =
      Compl.compl '' Order.minimalElements (upperBounds s) := by
  ext u
  obtain ⟨v, rfl⟩ := compl_surjective u
  rw [compl_injective.mem_set_image]
  simp only [Order.mem_maximalElements_iff, Order.mem_minimalElements_iff,
    mem_lowerBounds_image_compl_iff]
  refine ⟨fun ⟨hv, hmax⟩ ↦ ⟨hv, fun w hw hwv ↦ compl_injective (hmax wᶜ
    (mem_lowerBounds_image_compl_iff.mpr hw) (compl_le_compl_iff.mpr hwv))⟩,
    fun ⟨hv, hmin⟩ ↦ ⟨hv, fun w hw hvw ↦ ?_⟩⟩
  obtain ⟨z, rfl⟩ := compl_surjective w
  rw [compl_inj]
  exact hmin z (mem_lowerBounds_image_compl_iff.mp hw) (compl_le_compl_iff.mp hvw)

/-! ### Canonical bridges to orthoposets, orthomodular posets, and Boolean algebras -/

/-- In any Boolean poset, whenever `x ≤ y` and `IsGLB {y, xᶜ} z` exists, `IsLUB {x, z} y`
holds. -/
theorem isLUB_of_le_of_isGLB {x y z : B} (hxy : x ≤ y) (hz : IsGLB {y, xᶜ} z) :
    IsLUB {x, z} y := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro u (rfl | rfl)
    · exact hxy
    · exact hz.1 (Set.mem_insert y {xᶜ})
  · have hw_up : w ∈ upperBounds (lowerBounds {y, xᶜ} ∪ {x}) := by
      rintro t (ht | ht)
      · exact (hz.2 ht).trans (hw (Set.mem_insert_of_mem x rfl))
      · rw [Set.mem_singleton_iff.mp ht]
        exact hw (Set.mem_insert x {z})
    rw [Order.IsDistributivePoset.upperBounds_lowerBounds_pair_union_singleton y xᶜ x] at hw_up
    refine hw_up ?_
    rintro v (hv | hv)
    · exact hv (Set.mem_insert y {x})
    · exact le_top.trans ((isLUB_compl_left x).2 hv)

/-- In any Boolean poset, whenever `x ≤ y` and `IsLUB {x, yᶜ} z` exists, `IsGLB {y, z} x`
holds. -/
theorem isGLB_of_le_of_isLUB {x y z : B} (hxy : x ≤ y) (hz : IsLUB {x, yᶜ} z) :
    IsGLB {y, z} x := by
  have hz' : IsGLB {xᶜ, yᶜᶜ} zᶜ := by
    have h := hz
    nth_rw 1 [← Orthoposet.compl_compl x] at h
    have h1 := isLUB_pair_compl_iff_isGLB.mp h
    nth_rw 1 [← Orthoposet.compl_compl y] at h1
    exact h1
  have hlub : IsLUB {yᶜ, zᶜ} xᶜ := isLUB_of_le_of_isGLB (Orthoposet.compl_anti hxy) hz'
  have hglb : IsGLB {y, z} xᶜᶜ := isLUB_pair_compl_iff_isGLB.mp hlub
  simpa only [Orthoposet.compl_compl] using hglb

/-- Any Boolean poset in which orthogonal pairs (`x ≤ yᶜ`) admit least upper bounds forms an
`OrthomodularPoset`. -/
@[expose, instance_reducible]
def toOrthomodularPoset
    (horth : ∀ ⦃x y : B⦄, x ≤ yᶜ → ∃ z : B, IsLUB {x, y} z) :
    OrthomodularPoset B where
  toOrthoposet := toOrthoposet
  exists_sup_of_le_compl h := horth h
  orthomodular {x y} hxy := by
    have hxyc : x ≤ yᶜᶜ := by simpa only [Orthoposet.compl_compl] using hxy
    obtain ⟨w, hw⟩ := horth hxyc
    have hglb : IsGLB {y, xᶜ} wᶜ := by
      have h := hw
      nth_rw 1 [← Orthoposet.compl_compl x] at h
      have h1 := isLUB_pair_compl_iff_isGLB.mp h
      rwa [Set.pair_comm] at h1
    exact ⟨wᶜ, hglb, isLUB_of_le_of_isGLB hxy hglb⟩

/-- Every lattice-ordered Boolean poset forms a `BooleanAlgebra`. -/
@[expose, instance_reducible]
def toBooleanAlgebra {B : Type*} [Lattice B] [BoundedOrder B] [Compl B]
    [Order.IsDistributivePoset B]
    (hglb : ∀ x : B, IsGLB {x, xᶜ} ⊥) (hlub : ∀ x : B, IsLUB {x, xᶜ} ⊤) :
    BooleanAlgebra B :=
  { DistribLattice.ofInfSupLe fun a b c ↦ by
      have h := Order.isDistributivePoset_iff_inf_sup_le.mp
        (inferInstance : Order.IsDistributivePoset B)
      simpa only [inf_comm a] using h b c a,
    (inferInstance : BoundedOrder B),
    (inferInstance : Compl B) with
    sdiff := fun x y ↦ x ⊓ yᶜ
    himp := fun x y ↦ xᶜ ⊔ y
    sdiff_eq := fun _ _ ↦ rfl
    himp_eq := fun x y ↦ sup_comm xᶜ y
    inf_compl_le_bot := fun x ↦ (isGLB_pair.unique (hglb x)).le
    top_le_sup_compl := fun x ↦ (isLUB_pair.unique (hlub x)).ge }

/-- The order dual `Bᵒᵈ` of a Boolean poset `B` is again a Boolean poset. -/
instance instOrderDual : BooleanPoset Bᵒᵈ where
  compl x := OrderDual.toDual (OrderDual.ofDual x)ᶜ
  compl_compl x := OrderDual.toDual.injective (Orthoposet.compl_compl (OrderDual.ofDual x))
  compl_anti {_ _} h := Orthoposet.compl_anti h
  isGLB_compl x :=
    ⟨fun y hy ↦ by
        rcases hy with hy | hy <;> rw [hy]
        · exact (Orthoposet.isLUB_compl (OrderDual.ofDual x)).1 (Set.mem_insert _ _)
        · exact (Orthoposet.isLUB_compl (OrderDual.ofDual x)).1 (Set.mem_insert_of_mem _ rfl),
      fun w hw ↦ (Orthoposet.isLUB_compl (OrderDual.ofDual x)).2 fun y hy ↦ by
        rcases hy with hy | hy <;> rw [hy]
        · exact hw (Set.mem_insert x {OrderDual.toDual (OrderDual.ofDual x)ᶜ})
        · exact hw (Set.mem_insert_of_mem x rfl)⟩
  isLUB_compl x :=
    ⟨fun y hy ↦ by
        rcases hy with hy | hy <;> rw [hy]
        · exact (Orthoposet.isGLB_compl (OrderDual.ofDual x)).1 (Set.mem_insert _ _)
        · exact (Orthoposet.isGLB_compl (OrderDual.ofDual x)).1 (Set.mem_insert_of_mem _ rfl),
      fun w hw ↦ (Orthoposet.isGLB_compl (OrderDual.ofDual x)).2 fun y hy ↦ by
        rcases hy with hy | hy <;> rw [hy]
        · exact hw (Set.mem_insert x {OrderDual.toDual (OrderDual.ofDual x)ᶜ})
        · exact hw (Set.mem_insert_of_mem x rfl)⟩

end Calculus

/-- `Bᵒᵈ` admits a `BooleanPoset` structure compatible with its dual order, dual bounds, and
dual complementation if and only if `B` admits a compatible `BooleanPoset` structure. -/
theorem orderDual_iff {B : Type*} [PartialOrder B] [BoundedOrder B] [Compl B] :
    (∃ inst : BooleanPoset Bᵒᵈ,
      (∀ x y : Bᵒᵈ, @LE.le Bᵒᵈ inst.toPartialOrder.toLE x y ↔ x ≤ y) ∧
      @Bot.bot Bᵒᵈ inst.toBoundedOrder.toBot = ⊥ ∧
      @Top.top Bᵒᵈ inst.toBoundedOrder.toTop = ⊤ ∧
      ∀ x : Bᵒᵈ, @Compl.compl Bᵒᵈ inst.toCompl x = OrderDual.toDual (OrderDual.ofDual x)ᶜ) ↔
      (∃ inst : BooleanPoset B,
        (∀ x y : B, @LE.le B inst.toPartialOrder.toLE x y ↔ x ≤ y) ∧
        @Bot.bot B inst.toBoundedOrder.toBot = ⊥ ∧
        @Top.top B inst.toBoundedOrder.toTop = ⊤ ∧
        ∀ x : B, @Compl.compl B inst.toCompl x = xᶜ) := by
  refine ⟨fun ⟨inst, hle, hbot, htop, hc⟩ ↦ ?_,
    fun ⟨inst, hle, hbot, htop, hc⟩ ↦ ⟨@instOrderDual B inst, ?_⟩⟩
  · have hlb : ∀ s : Set Bᵒᵈ,
        @lowerBounds Bᵒᵈ inst.toPartialOrder.toPreorder.toLE s = lowerBounds s := fun s ↦ by
      ext u
      exact forall₂_congr fun _ _ ↦ hle _ _
    have hub : ∀ s : Set Bᵒᵈ,
        @upperBounds Bᵒᵈ inst.toPartialOrder.toPreorder.toLE s = upperBounds s := fun s ↦ by
      ext u
      exact forall₂_congr fun _ _ ↦ hle _ _
    have hdistDual : @Order.IsDistributivePoset Bᵒᵈ (OrderDual.instPartialOrder B) := by
      rw [Order.isDistributivePoset_iff]
      intro x y z
      have h := @Order.IsDistributivePoset.lowerBounds_upperBounds_union_singleton Bᵒᵈ
        inst.toPartialOrder inst.toIsDistributivePoset x y z
      simpa only [hlb, hub] using h
    have : Order.IsDistributivePoset B :=
      (@Order.isDistributivePoset_orderDual_iff B _).mp hdistDual
    refine ⟨ofComplementation (fun x ↦ ?_) (fun x ↦ ?_), fun _ _ ↦ Iff.rfl, rfl, rfl, fun _ ↦ rfl⟩
    · have hlub := @Orthoposet.isLUB_compl Bᵒᵈ inst.toOrthoposet (OrderDual.toDual x)
      refine ⟨fun y hy ↦ ?_, fun w hw ↦ ?_⟩
      · have hy' : OrderDual.toDual y ∈
            ({OrderDual.toDual x, @Compl.compl Bᵒᵈ inst.toCompl (OrderDual.toDual x)} :
              Set Bᵒᵈ) := by
          rcases hy with hy | hy <;> rw [hy]
          · exact Set.mem_insert _ _
          · rw [hc]
            exact Set.mem_insert_of_mem _ rfl
        have h1 := (hle _ _).mp (hlub.1 hy')
        rwa [htop] at h1
      · have hw' : OrderDual.toDual w ∈
            @upperBounds Bᵒᵈ inst.toPartialOrder.toPreorder.toLE
              {OrderDual.toDual x, @Compl.compl Bᵒᵈ inst.toCompl (OrderDual.toDual x)} := by
          intro y hy
          rcases hy with hy | hy <;> rw [hy]
          · exact (hle _ _).mpr (hw (Set.mem_insert x {xᶜ}))
          · rw [hc]
            exact (hle _ _).mpr (hw (Set.mem_insert_of_mem x rfl))
        have h1 := (hle _ _).mp (hlub.2 hw')
        rwa [htop] at h1
    · have hglb := @Orthoposet.isGLB_compl Bᵒᵈ inst.toOrthoposet (OrderDual.toDual x)
      refine ⟨fun y hy ↦ ?_, fun w hw ↦ ?_⟩
      · have hy' : OrderDual.toDual y ∈
            ({OrderDual.toDual x, @Compl.compl Bᵒᵈ inst.toCompl (OrderDual.toDual x)} :
              Set Bᵒᵈ) := by
          rcases hy with hy | hy <;> rw [hy]
          · exact Set.mem_insert _ _
          · rw [hc]
            exact Set.mem_insert_of_mem _ rfl
        have h1 := (hle _ _).mp (hglb.1 hy')
        rwa [hbot] at h1
      · have hw' : OrderDual.toDual w ∈
            @lowerBounds Bᵒᵈ inst.toPartialOrder.toPreorder.toLE
              {OrderDual.toDual x, @Compl.compl Bᵒᵈ inst.toCompl (OrderDual.toDual x)} := by
          intro y hy
          rcases hy with hy | hy <;> rw [hy]
          · exact (hle _ _).mpr (hw (Set.mem_insert x {xᶜ}))
          · rw [hc]
            exact (hle _ _).mpr (hw (Set.mem_insert_of_mem x rfl))
        have h1 := (hle _ _).mp (hglb.2 hw')
        rwa [hbot] at h1
  · refine ⟨fun x y ↦ hle (OrderDual.ofDual y) (OrderDual.ofDual x), htop, hbot, fun x ↦ ?_⟩
    exact congrArg OrderDual.toDual (hc (OrderDual.ofDual x))

end BooleanPoset

/-- Every distributive `OrthomodularPoset` forms a `BooleanPoset`. -/
@[expose, instance_reducible]
def OrthomodularPoset.toBooleanPoset {P : Type*} [OrthomodularPoset P]
    [Order.IsDistributivePoset P] : BooleanPoset P where

/-- Every `BooleanAlgebra` is a `BooleanPoset`. -/
instance (priority := 100) BooleanAlgebra.toBooleanPoset {B : Type*} [BooleanAlgebra B] :
    BooleanPoset B where
  compl_compl := _root_.compl_compl
  compl_anti {_ _} h := _root_.compl_le_compl h
  isGLB_compl x := (_root_.inf_compl_eq_bot (a := x)) ▸ isGLB_pair
  isLUB_compl x := (_root_.sup_compl_eq_top (x := x)) ▸ isLUB_pair

/-! ### Poset symmetric difference operator and cancellation characterization -/

namespace Order

/-- Chajda–Länger symmetric difference operator `x ∆ y = \mathrm{Min}\,U(L(xᶜ, y) ∪ L(x, yᶜ))`
on a partially ordered set with complementation. -/
def symmDiffOp {P : Type*} [PartialOrder P] [Compl P] (x y : P) : Set P :=
  minimalElements (upperBounds (lowerBounds {xᶜ, y} ∪ lowerBounds {x, yᶜ}))

/-- Definitional unfolding of `PaperLib.Order.symmDiffOp`. -/
theorem symmDiffOp_def {P : Type*} [PartialOrder P] [Compl P] (x y : P) :
    symmDiffOp x y =
      minimalElements (upperBounds (lowerBounds {xᶜ, y} ∪ lowerBounds {x, yᶜ})) := by
  rfl

/-- Membership characterization for `PaperLib.Order.symmDiffOp`. -/
@[simp, grind =]
theorem mem_symmDiffOp_iff {P : Type*} [PartialOrder P] [Compl P] {x y w : P} :
    w ∈ symmDiffOp x y ↔
      w ∈ minimalElements (upperBounds (lowerBounds {xᶜ, y} ∪ lowerBounds {x, yᶜ})) := by
  rfl

/-- Symmetry of `Order.symmDiffOp`: `symmDiffOp x y = symmDiffOp y x`. -/
theorem symmDiffOp_comm {P : Type*} [PartialOrder P] [Compl P] (x y : P) :
    symmDiffOp x y = symmDiffOp y x := by
  simp only [symmDiffOp_def, Set.pair_comm xᶜ y, Set.pair_comm x yᶜ, Set.union_comm]

end Order

namespace BooleanPoset

variable {B : Type*} [BooleanPoset B]

/-- In any Boolean poset, `Order.symmDiffOp a a = {⊥}`. -/
@[simp, grind =]
theorem symmDiffOp_self (a : B) : Order.symmDiffOp a a = {⊥} := by
  rw [Order.symmDiffOp_def, Set.pair_comm a aᶜ, Set.union_self, lowerBounds_compl_left]
  exact Order.minimalElements_upperBounds_eq_singleton_of_isLUB (isLUB_singleton (a := (⊥ : B)))

/-- In any Boolean poset, `Order.symmDiffOp a ⊥ = {a}`. -/
@[simp, grind =]
theorem symmDiffOp_bot_right (a : B) : Order.symmDiffOp a ⊥ = {a} := by
  rw [Order.symmDiffOp_def, compl_bot]
  have hlow₁ : lowerBounds ({aᶜ, (⊥ : B)} : Set B) = {⊥} := by
    ext x
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_bot_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ by rw [hx]; exact ⟨bot_le, rfl⟩⟩
  have hlow₂ : lowerBounds ({a, (⊤ : B)} : Set B) = Set.Iic a := by
    ext x
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_top, and_true, Set.mem_Iic]
  have hunion : ({⊥} : Set B) ∪ Set.Iic a = Set.Iic a :=
    Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (bot_le : (⊥ : B) ≤ a))
  rw [hlow₁, hlow₂, hunion, upperBounds_Iic, ← upperBounds_singleton]
  exact Order.minimalElements_upperBounds_eq_singleton_of_isLUB (isLUB_singleton (a := a))

/-- In any Boolean poset, `Order.symmDiffOp ⊥ a = {a}`. -/
@[simp, grind =]
theorem symmDiffOp_bot_left (a : B) : Order.symmDiffOp ⊥ a = {a} := by
  rw [Order.symmDiffOp_comm, symmDiffOp_bot_right]

/-- In any Boolean poset, `Order.symmDiffOp a ⊤ = {aᶜ}`. -/
@[simp, grind =]
theorem symmDiffOp_top_right (a : B) : Order.symmDiffOp a ⊤ = {aᶜ} := by
  rw [Order.symmDiffOp_def, compl_top]
  have hlow₁ : lowerBounds ({aᶜ, (⊤ : B)} : Set B) = Set.Iic aᶜ := by
    ext x
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_top, and_true, Set.mem_Iic]
  have hlow₂ : lowerBounds ({a, (⊥ : B)} : Set B) = {⊥} := by
    ext x
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_bot_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ by rw [hx]; exact ⟨bot_le, rfl⟩⟩
  have hunion : Set.Iic aᶜ ∪ ({⊥} : Set B) = Set.Iic aᶜ :=
    Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (bot_le : (⊥ : B) ≤ aᶜ))
  rw [hlow₁, hlow₂, hunion, upperBounds_Iic, ← upperBounds_singleton]
  exact Order.minimalElements_upperBounds_eq_singleton_of_isLUB (isLUB_singleton (a := aᶜ))

/-- In any Boolean poset, `Order.symmDiffOp ⊤ a = {aᶜ}`. -/
@[simp, grind =]
theorem symmDiffOp_top_left (a : B) : Order.symmDiffOp ⊤ a = {aᶜ} := by
  rw [Order.symmDiffOp_comm, symmDiffOp_top_right]

/-- In any Boolean poset, `Order.symmDiffOp aᶜ bᶜ = Order.symmDiffOp a b`. -/
theorem symmDiffOp_compl_compl (a b : B) : Order.symmDiffOp aᶜ bᶜ = Order.symmDiffOp a b := by
  simp only [Order.symmDiffOp_def, Orthoposet.compl_compl, Set.union_comm]

/-- Fundamental cancellation characterization of symmetric difference in an arbitrary Boolean poset:
`Order.symmDiffOp a b = {⊥} ↔ a = b`. -/
theorem symmDiffOp_eq_singleton_bot_iff (a b : B) :
    Order.symmDiffOp a b = {⊥} ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ symmDiffOp_self a⟩
  have hmem : (⊥ : B) ∈ Order.symmDiffOp a b := h ▸ Set.mem_singleton ⊥
  have hup : (⊥ : B) ∈ upperBounds (lowerBounds {aᶜ, b} ∪ lowerBounds {a, bᶜ}) :=
    Order.minimalElements_subset _ hmem
  have hab_glb : IsGLB {a, bᶜ} ⊥ :=
    ⟨bot_mem_lowerBounds _, fun x hx ↦ hup (Or.inr hx)⟩
  have hba_glb : IsGLB {b, aᶜ} ⊥ :=
    ⟨bot_mem_lowerBounds _, fun x hx ↦ hup (Or.inl (Set.pair_comm b aᶜ ▸ hx))⟩
  have hab : a ≤ b :=
    compl_le_compl_iff.mp (Order.le_of_isGLB_bot_of_isLUB_top hab_glb (Orthoposet.isLUB_compl a))
  have hba : b ≤ a :=
    compl_le_compl_iff.mp (Order.le_of_isGLB_bot_of_isLUB_top hba_glb (Orthoposet.isLUB_compl b))
  exact le_antisymm hab hba

end BooleanPoset

/-- In any `BooleanAlgebra`, `Order.symmDiffOp a b` coincides with the singleton
`{symmDiff a b}`. -/
theorem BooleanAlgebra.symmDiffOp_eq_singleton {B : Type*} [BooleanAlgebra B] (a b : B) :
    Order.symmDiffOp a b = {symmDiff a b} := by
  rw [Order.symmDiffOp_def, isGLB_pair.lowerBounds_eq, isGLB_pair.lowerBounds_eq]
  have hup : upperBounds (Set.Iic (aᶜ ⊓ b) ∪ Set.Iic (a ⊓ bᶜ)) =
      Set.Ici ((aᶜ ⊓ b) ⊔ (a ⊓ bᶜ)) := by
    rw [upperBounds_union, upperBounds_Iic, upperBounds_Iic]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_Ici, sup_le_iff]
  rw [hup, ← upperBounds_singleton]
  have hsd : (aᶜ ⊓ b) ⊔ (a ⊓ bᶜ) = symmDiff a b := by
    rw [symmDiff_def, sup_comm, sdiff_eq, sdiff_eq, inf_comm aᶜ b]
  rw [hsd]
  exact Order.minimalElements_upperBounds_eq_singleton_of_isLUB
    (isLUB_singleton (a := symmDiff a b))

/-! ### Non-vacuity and separation witnesses -/

namespace Order

/-- The 10-element poset of subsets of `Fin 4` of cardinality other than `2`, ordered by
inclusion. This is a genuine non-lattice `BooleanPoset` that fails to be an `OrthomodularPoset`
because orthogonal singletons `{0}` and `{1}` lack a least upper bound. -/
@[ext]
structure Fin4CardNeTwo : Type where
  /-- Underlying subset of `Fin 4`. -/
  val : Finset (Fin 4)
  /-- Cardinality excludes `2`. -/
  card_ne : val.card ≠ 2
  deriving DecidableEq

namespace Fin4CardNeTwo

/-- Finite type instance on `Order.Fin4CardNeTwo`. -/
instance instFintype : Fintype Fin4CardNeTwo :=
  Fintype.ofEquiv { s : Finset (Fin 4) // s.card ≠ 2 }
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instPartialOrder : PartialOrder Fin4CardNeTwo where
  le x y := x.val ⊆ y.val
  le_refl x := Finset.Subset.refl x.val
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm x y h₁ h₂ := Fin4CardNeTwo.ext (Finset.Subset.antisymm h₁ h₂)

/-- Ordering characterization on `Order.Fin4CardNeTwo`. -/
@[simp, grind =]
theorem le_iff {x y : Fin4CardNeTwo} : x ≤ y ↔ x.val ⊆ y.val :=
  Iff.rfl

instance instBoundedOrder : BoundedOrder Fin4CardNeTwo where
  bot := ⟨∅, by decide⟩
  bot_le x := Finset.empty_subset x.val
  top := ⟨Finset.univ, by decide⟩
  le_top x := Finset.subset_univ x.val

/-- Underlying subset of `⊥ : Order.Fin4CardNeTwo`. -/
@[simp, grind =]
theorem bot_val : (⊥ : Fin4CardNeTwo).val = ∅ :=
  rfl

/-- Underlying subset of `⊤ : Order.Fin4CardNeTwo`. -/
@[simp, grind =]
theorem top_val : (⊤ : Fin4CardNeTwo).val = Finset.univ :=
  rfl

instance instCompl : Compl Fin4CardNeTwo where
  compl x := ⟨x.valᶜ, by
    have hcard : x.valᶜ.card = 4 - x.val.card := by
      simpa only [Fintype.card_fin] using Finset.card_compl x.val
    have hne := x.card_ne
    omega⟩

/-- Underlying subset of `xᶜ` in `Order.Fin4CardNeTwo`. -/
@[simp, grind =]
theorem compl_val (x : Fin4CardNeTwo) : xᶜ.val = x.valᶜ :=
  rfl

private lemma card_univ_sdiff_singleton (i : Fin 4) : (Finset.univ \ {i}).card ≠ 2 := by
  revert i
  decide

private lemma card_singleton_ne_two (i : Fin 4) : ({i} : Finset (Fin 4)).card ≠ 2 := by
  revert i
  decide

private lemma forall_superset_subset_iff (A : Finset (Fin 4)) (w : Fin4CardNeTwo) :
    (∀ u : Fin4CardNeTwo, A ⊆ u.val → w.val ⊆ u.val) ↔ w.val ⊆ A := by
  refine ⟨fun h i hi ↦ ?_, fun hw u hu ↦ hw.trans hu⟩
  by_contra hiA
  let u₀ : Fin4CardNeTwo := ⟨Finset.univ \ {i}, card_univ_sdiff_singleton i⟩
  have hAu₀ : A ⊆ u₀.val := fun j hj ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.notMem_singleton.mpr (fun hij ↦ hiA (hij ▸ hj))⟩
  exact (Finset.mem_sdiff.mp (h u₀ hAu₀ hi)).2 (Finset.mem_singleton_self i)

private lemma forall_subset_subset_iff (A : Finset (Fin 4)) (u : Fin4CardNeTwo) :
    (∀ t : Fin4CardNeTwo, t.val ⊆ A → t.val ⊆ u.val) ↔ A ⊆ u.val := by
  refine ⟨fun h i hi ↦ ?_, fun hu t ht ↦ ht.trans hu⟩
  let t₀ : Fin4CardNeTwo := ⟨{i}, card_singleton_ne_two i⟩
  exact h t₀ (Finset.singleton_subset_iff.mpr hi) (Finset.mem_singleton_self i)

instance instIsDistributivePoset : IsDistributivePoset Fin4CardNeTwo where
  lowerBounds_upperBounds_union_singleton x y z := by
    ext w
    simp only [mem_lowerBounds, mem_upperBounds, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, le_iff]
    have hlhs :
        (∀ u : Fin4CardNeTwo, (x.val ⊆ u.val ∧ y.val ⊆ u.val) ∨ u = z → w.val ⊆ u.val) ↔
          w.val ⊆ (x.val ∪ y.val) ∩ z.val := by
      have h₁ : (∀ u : Fin4CardNeTwo, x.val ⊆ u.val ∧ y.val ⊆ u.val → w.val ⊆ u.val) ↔
          w.val ⊆ x.val ∪ y.val := by
        simpa only [Finset.union_subset_iff] using forall_superset_subset_iff (x.val ∪ y.val) w
      refine ⟨fun h ↦ Finset.subset_inter (h₁.mp fun u hu ↦ h u (Or.inl hu)) (h z (Or.inr rfl)),
        fun hw u hu ↦ ?_⟩
      rcases hu with hu | rfl
      · exact h₁.mpr (hw.trans Finset.inter_subset_left) u hu
      · exact hw.trans Finset.inter_subset_right
    have hrhs :
        (∀ u : Fin4CardNeTwo,
          (∀ t : Fin4CardNeTwo,
            (t.val ⊆ x.val ∧ t.val ⊆ z.val) ∨ (t.val ⊆ y.val ∧ t.val ⊆ z.val) → t.val ⊆ u.val) →
          w.val ⊆ u.val) ↔
        w.val ⊆ (x.val ∩ z.val) ∪ (y.val ∩ z.val) := by
      have hinner : ∀ u : Fin4CardNeTwo,
          (∀ t : Fin4CardNeTwo,
            (t.val ⊆ x.val ∧ t.val ⊆ z.val) ∨ (t.val ⊆ y.val ∧ t.val ⊆ z.val) → t.val ⊆ u.val) ↔
          (x.val ∩ z.val) ∪ (y.val ∩ z.val) ⊆ u.val := by
        intro u
        have hx := forall_subset_subset_iff (x.val ∩ z.val) u
        have hy := forall_subset_subset_iff (y.val ∩ z.val) u
        simp only [Finset.subset_inter_iff] at hx hy
        rw [Finset.union_subset_iff, ← hx, ← hy]
        exact ⟨fun h ↦ ⟨fun t ht ↦ h t (Or.inl ht), fun t ht ↦ h t (Or.inr ht)⟩,
          fun ⟨h₁, h₂⟩ t ht ↦ ht.elim (h₁ t) (h₂ t)⟩
      simp_rw [hinner]
      exact forall_superset_subset_iff ((x.val ∩ z.val) ∪ (y.val ∩ z.val)) w
    rw [hlhs, hrhs, Finset.union_inter_distrib_right]

/-- `PaperLib.Order.Fin4CardNeTwo` is a `BooleanPoset`. -/
instance instBooleanPoset : BooleanPoset Fin4CardNeTwo where
  compl_compl x := Fin4CardNeTwo.ext (_root_.compl_compl x.val)
  compl_anti {_ _} h := Finset.compl_subset_compl.mpr h
  isGLB_compl x := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro y (rfl | rfl) <;> simp
    · rw [le_iff, bot_val, Finset.subset_empty]
      exact Finset.eq_empty_of_forall_notMem fun i hi ↦
        (Finset.mem_compl.mp (hw (Set.mem_insert_of_mem x rfl) hi))
          (hw (Set.mem_insert x {xᶜ}) hi)
  isLUB_compl x := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro y (rfl | rfl) <;> simp
    · rw [le_iff, top_val, Finset.univ_subset_iff]
      exact Finset.eq_univ_of_forall fun i ↦ by
        by_cases hi : i ∈ x.val
        · exact hw (Set.mem_insert x {xᶜ}) hi
        · exact hw (Set.mem_insert_of_mem x rfl) (Finset.mem_compl.mpr hi)

/-- In `Order.Fin4CardNeTwo`, the orthogonal singletons `{0}` and `{1}` admit no least upper
bound. -/
theorem not_exists_isLUB_singleton0_singleton1 :
    ¬ ∃ z : Fin4CardNeTwo,
      IsLUB ({⟨{0}, by decide⟩, ⟨{1}, by decide⟩} : Set Fin4CardNeTwo) z := by
  rintro ⟨z, hz⟩
  have h0 : (0 : Fin 4) ∈ z.val :=
    Finset.singleton_subset_iff.mp (hz.1 (Set.mem_insert _ _))
  have h1 : (1 : Fin 4) ∈ z.val :=
    Finset.singleton_subset_iff.mp (hz.1 (Set.mem_insert_of_mem _ rfl))
  have hz2 : z.val ⊆ {0, 1, 2} :=
    @hz.2 ⟨{0, 1, 2}, by decide⟩ fun u hu ↦ by
      rcases hu with rfl | rfl <;> simp [le_iff]
  have hz3 : z.val ⊆ {0, 1, 3} :=
    @hz.2 ⟨{0, 1, 3}, by decide⟩ fun u hu ↦ by
      rcases hu with rfl | rfl <;> simp [le_iff]
  have hzeq : z.val = {0, 1} := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, fun hi ↦ hi.elim (fun h ↦ h ▸ h0) (fun h ↦ h ▸ h1)⟩
    have hi2 := Finset.mem_insert.mp (hz2 hi)
    have hi3 := Finset.mem_insert.mp (hz3 hi)
    rcases hi2 with rfl | hi2
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hi2 with rfl | hi2
      · exact Or.inr rfl
      · rw [Finset.mem_singleton.mp hi2] at hi3
        rcases hi3 with h | hi3
        · exact absurd h (by decide)
        · rcases Finset.mem_insert.mp hi3 with h | hi3
          · exact absurd h (by decide)
          · exact absurd (Finset.mem_singleton.mp hi3) (by decide)
  exact z.card_ne (by rw [hzeq]; decide)

end Fin4CardNeTwo

/-- `Order.Fin4CardNeTwo` is a `BooleanPoset` that admits no compatible `Lattice` structure. -/
theorem not_exists_lattice_fin4CardNeTwo :
    ¬ ∃ l : Lattice Fin4CardNeTwo, l.toPartialOrder = Fin4CardNeTwo.instPartialOrder := by
  rintro ⟨l, hl⟩
  apply Fin4CardNeTwo.not_exists_isLUB_singleton0_singleton1
  refine ⟨@Max.max Fin4CardNeTwo l.toMax ⟨{0}, by decide⟩ ⟨{1}, by decide⟩, ?_⟩
  have hlub : @IsLUB Fin4CardNeTwo l.toPartialOrder.toPreorder.toLE
      ({⟨{0}, by decide⟩, ⟨{1}, by decide⟩} : Set Fin4CardNeTwo)
      (@Max.max Fin4CardNeTwo l.toMax ⟨{0}, by decide⟩ ⟨{1}, by decide⟩) :=
    @isLUB_pair Fin4CardNeTwo l.toSemilatticeSup ⟨{0}, by decide⟩ ⟨{1}, by decide⟩
  rwa [hl] at hlub

/-- `Order.Fin4CardNeTwo` is a `BooleanPoset` that admits no compatible `OrthomodularPoset`
structure, separating `BooleanPoset` from `OrthomodularPoset`. -/
theorem not_exists_orthomodularPoset_fin4CardNeTwo :
    ¬ ∃ inst : OrthomodularPoset Fin4CardNeTwo,
      inst.toPartialOrder = Fin4CardNeTwo.instPartialOrder := by
  rintro ⟨inst, hinst⟩
  apply Fin4CardNeTwo.not_exists_isLUB_singleton0_singleton1
  have hle_iff : ∀ x y : Fin4CardNeTwo,
      @LE.le Fin4CardNeTwo inst.toPartialOrder.toLE x y ↔ x ≤ y := fun _ _ ↦
    hinst ▸ Iff.rfl
  let c1 : Fin4CardNeTwo := @Compl.compl Fin4CardNeTwo inst.toCompl ⟨{1}, by decide⟩
  have hcomp : c1 = ⟨{0, 2, 3}, by decide⟩ := by
    have hglb_inst := @Orthoposet.isGLB_compl Fin4CardNeTwo inst.toOrthoposet ⟨{1}, by decide⟩
    have hlub_inst := @Orthoposet.isLUB_compl Fin4CardNeTwo inst.toOrthoposet ⟨{1}, by decide⟩
    have hglb : IsGLB ({⟨{1}, by decide⟩, c1} : Set Fin4CardNeTwo) ⊥ := by
      refine ⟨?_, fun w hw ↦ ?_⟩
      · intro u hu
        rcases hu with hu | hu <;> rw [hu] <;> exact bot_le
      · have hw' : w ∈ @lowerBounds Fin4CardNeTwo inst.toPartialOrder.toPreorder.toLE
            {⟨{1}, by decide⟩, c1} := by
          intro u hu
          rcases hu with hu | hu <;> rw [hu]
          · exact (hle_iff w ⟨{1}, by decide⟩).mpr (hw (Set.mem_insert _ _))
          · exact (hle_iff w c1).mpr (hw (Set.mem_insert_of_mem _ rfl))
        have hbot := @bot_le Fin4CardNeTwo inst.toPartialOrder.toPreorder.toLE
          inst.toBoundedOrder.toOrderBot (⊥ : Fin4CardNeTwo)
        exact ((hle_iff w _).mp (hglb_inst.2 hw')).trans ((hle_iff _ ⊥).mp hbot)
    have hlub : IsLUB ({⟨{1}, by decide⟩, c1} : Set Fin4CardNeTwo) ⊤ := by
      refine ⟨?_, fun w hw ↦ ?_⟩
      · intro u hu
        rcases hu with hu | hu <;> rw [hu] <;> exact le_top
      · have hw' : w ∈ @upperBounds Fin4CardNeTwo inst.toPartialOrder.toPreorder.toLE
            {⟨{1}, by decide⟩, c1} := by
          intro u hu
          rcases hu with hu | hu <;> rw [hu]
          · exact (hle_iff ⟨{1}, by decide⟩ w).mpr (hw (Set.mem_insert _ _))
          · exact (hle_iff c1 w).mpr (hw (Set.mem_insert_of_mem _ rfl))
        have htop := @le_top Fin4CardNeTwo inst.toPartialOrder.toPreorder.toLE
          inst.toBoundedOrder.toOrderTop (⊤ : Fin4CardNeTwo)
        exact ((hle_iff ⊤ _).mp htop).trans ((hle_iff _ w).mp (hlub_inst.2 hw'))
    exact BooleanPoset.eq_compl_of_isGLB_of_isLUB hglb hlub
  have hle : @LE.le Fin4CardNeTwo inst.toPartialOrder.toLE ⟨{0}, by decide⟩ c1 := by
    rw [hle_iff, hcomp, Fin4CardNeTwo.le_iff]
    decide
  obtain ⟨z, hz⟩ := @OrthomodularPoset.exists_sup_of_le_compl Fin4CardNeTwo inst
    ⟨{0}, by decide⟩ ⟨{1}, by decide⟩ hle
  refine ⟨z, ⟨?_, fun w hw ↦ ?_⟩⟩
  · intro u hu
    rcases hu with hu | hu <;> rw [hu]
    · exact (hle_iff ⟨{0}, by decide⟩ z).mp (hz.1 (Set.mem_insert _ _))
    · exact (hle_iff ⟨{1}, by decide⟩ z).mp (hz.1 (Set.mem_insert_of_mem _ rfl))
  · exact (hle_iff z w).mp (hz.2 fun u hu ↦ by
      rcases hu with hu | hu <;> rw [hu]
      · exact (hle_iff ⟨{0}, by decide⟩ w).mpr (hw (Set.mem_insert _ _))
      · exact (hle_iff ⟨{1}, by decide⟩ w).mpr (hw (Set.mem_insert_of_mem _ rfl)))

/-- `Order.Fin4CardNeTwo` is nontrivial (`⊥ ≠ ⊤`). -/
theorem Fin4CardNeTwo.nontrivial : (⊥ : Fin4CardNeTwo) ≠ ⊤ := by
  decide

/-- In `Order.Fin4CardNeTwo`, the symmetric difference of the orthogonal singletons `{0}` and
`{1}` is the two-element antichain `{{0, 1, 2}, {0, 1, 3}}`, demonstrating that
`Order.symmDiffOp` need not be singleton-valued in a general Boolean poset. -/
theorem Fin4CardNeTwo.symmDiffOp_singleton0_singleton1 :
    symmDiffOp (⟨{0}, by decide⟩ : Fin4CardNeTwo) ⟨{1}, by decide⟩ =
      {⟨{0, 1, 2}, by decide⟩, ⟨{0, 1, 3}, by decide⟩} := by
  let e0 : Fin4CardNeTwo := ⟨{0}, by decide⟩
  let e1 : Fin4CardNeTwo := ⟨{1}, by decide⟩
  let u2 : Fin4CardNeTwo := ⟨{0, 1, 2}, by decide⟩
  let u3 : Fin4CardNeTwo := ⟨{0, 1, 3}, by decide⟩
  change symmDiffOp e0 e1 = {u2, u3}
  have hup : ∀ w : Fin4CardNeTwo,
      w ∈ upperBounds (lowerBounds {e0ᶜ, e1} ∪ lowerBounds {e0, e1ᶜ}) ↔
        (0 : Fin 4) ∈ w.val ∧ (1 : Fin 4) ∈ w.val := by
    intro w
    refine ⟨fun hw ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ t ht ↦ ?_⟩
    · have he0 : e0 ∈ lowerBounds {e0, e1ᶜ} := by
        intro u hu
        rcases hu with hu | hu <;> rw [hu]; simp [e0, e1]
      exact Finset.singleton_subset_iff.mp (hw (Or.inr he0))
    · have he1 : e1 ∈ lowerBounds {e0ᶜ, e1} := by
        intro u hu
        rcases hu with hu | hu <;> rw [hu]; simp [e0, e1]
      exact Finset.singleton_subset_iff.mp (hw (Or.inl he1))
    · rcases ht with ht | ht
      · have hte1 : t ≤ e1 := ht (Set.mem_insert_of_mem e0ᶜ rfl)
        intro i hi
        rw [Finset.mem_singleton.mp (hte1 hi)]
        exact h1
      · have hte0 : t ≤ e0 := ht (Set.mem_insert e0 {e1ᶜ})
        intro i hi
        rw [Finset.mem_singleton.mp (hte0 hi)]
        exact h0
  have h23 : ∀ w : Fin4CardNeTwo,
      (0 : Fin 4) ∈ w.val → (1 : Fin 4) ∈ w.val → (2 : Fin 4) ∈ w.val ∨ (3 : Fin 4) ∈ w.val := by
    intro w h0 h1
    by_contra hnot
    push Not at hnot
    have hweq : w.val = {0, 1} := by
      ext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
      rcases hi with rfl | rfl | rfl | rfl <;> simp [h0, h1, hnot.1, hnot.2]
    exact w.card_ne (by rw [hweq]; decide)
  ext w
  simp only [mem_symmDiffOp_iff, mem_minimalElements_iff, hup, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, hmin⟩ ↦ ?_, ?_⟩
  · rcases h23 w h0 h1 with h2 | h3
    · refine Or.inl (hmin u2 ⟨by decide, by decide⟩ fun i hi ↦ ?_).symm
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h0
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h1
        · rw [Finset.mem_singleton.mp hi]
          exact h2
    · refine Or.inr (hmin u3 ⟨by decide, by decide⟩ fun i hi ↦ ?_).symm
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h0
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h1
        · rw [Finset.mem_singleton.mp hi]
          exact h3
  · rintro (rfl | rfl)
    · refine ⟨⟨by decide, by decide⟩, fun v ⟨h0, h1⟩ hvu ↦ ?_⟩
      rcases h23 v h0 h1 with h2 | h3
      · exact le_antisymm hvu fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact h0
          · rcases Finset.mem_insert.mp hi with rfl | hi
            · exact h1
            · rw [Finset.mem_singleton.mp hi]
              exact h2
      · exact absurd (hvu h3) (by decide)
    · refine ⟨⟨by decide, by decide⟩, fun v ⟨h0, h1⟩ hvu ↦ ?_⟩
      rcases h23 v h0 h1 with h2 | h3
      · exact absurd (hvu h2) (by decide)
      · exact le_antisymm hvu fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact h0
          · rcases Finset.mem_insert.mp hi with rfl | hi
            · exact h1
            · rw [Finset.mem_singleton.mp hi]
              exact h3

end Order

/-- Existence of a nontrivial `PaperLib.BooleanPoset` (`⊥ ≠ ⊤`). -/
theorem BooleanPoset.exists_nontrivial :
    ∃ (B : Type) (_ : BooleanPoset B), (⊥ : B) ≠ ⊤ :=
  ⟨Bool, inferInstance, Bool.false_ne_true⟩

end PaperLib
