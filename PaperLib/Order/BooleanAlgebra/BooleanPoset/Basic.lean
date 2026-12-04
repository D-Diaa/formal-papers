/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.BooleanAlgebra.BooleanPoset.Defs
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Extremal-Cone Calculus, Saturated Reduction, Products, and Subset-Family Boolean Posets

This module develops reusable order-theoretic and Boolean-poset infrastructure building on
`PaperLib.Order.BooleanAlgebra.BooleanPoset.Defs`:

1. **Extremal-cone singleton, pair, and lattice identities**: evaluations of
   `Order.minimalElements (upperBounds ·)` and `Order.maximalElements (lowerBounds ·)` on
   singletons `{a}`, pairs containing `⊥` or `⊤` (`{⊥, a}`, `{a, ⊥}`, `{⊤, a}`, `{a, ⊤}`), and
   arbitrary pairs `{x, y}` in a lattice (`{x ⊔ y}` and `{x ⊓ y}`).
2. **Saturated reduction and lattice/orthogonality specializations of `PaperLib.Order.symmDiffOp`**:
   in any saturated Boolean poset (and in particular any finite Boolean poset),
   `PaperLib.Order.symmDiffOp x y` reduces to the minimal upper bounds of
   `Order.maximalElements (lowerBounds {xᶜ, y}) ∪ Order.maximalElements (lowerBounds {x, yᶜ})`;
   on any lattice-ordered Boolean poset (`BooleanAlgebra`), it collapses to the singleton
   `{(xᶜ ⊓ y) ⊔ (x ⊓ yᶜ)}`; and on arbitrary Boolean posets, it satisfies
   `PaperLib.Order.symmDiffOp x y = {⊤} ↔ x = yᶜ`, antichainness, orthogonal-pair reduction, and
   nonemptiness under descending chain conditions.
3. **Direct products**: preservation of `Order.IsDistributivePoset` under bounded Cartesian
   products, the product `PaperLib.BooleanPoset (B₁ × B₂)` instance
   (`PaperLib.Prod.instBooleanPoset`), and componentwise factorization
   `PaperLib.BooleanPoset.symmDiffOp_prod`.
4. **Concrete subset-family Boolean poset constructors**: general set-representable constructor
   `PaperLib.BooleanPoset.ofSubsetFamily`, singleton-containing family constructor
   `PaperLib.BooleanPoset.ofSingletonSubsetFamily` with explicit `lowerBounds (upperBounds A)` union
   characterization, and field-of-sets constructor `PaperLib.BooleanPoset.ofFieldOfSets`.

## Main declarations

- `PaperLib.Order.minimalElements_upperBounds_singleton_eq`,
  `PaperLib.Order.maximalElements_lowerBounds_singleton_eq`,
  `PaperLib.Order.minimalElements_upperBounds_pair_bot_left`,
  `PaperLib.Order.minimalElements_upperBounds_pair_bot_right`,
  `PaperLib.Order.maximalElements_lowerBounds_pair_top_left`,
  `PaperLib.Order.maximalElements_lowerBounds_pair_top_right`,
  `PaperLib.Order.maximalElements_lowerBounds_pair_bot_left`,
  `PaperLib.Order.minimalElements_upperBounds_pair_top_left`,
  `PaperLib.Order.maximalElements_lowerBounds_eq_singleton_inf`,
  `PaperLib.Order.minimalElements_upperBounds_eq_singleton_sup`: extremal-cone singleton,
  bounded-pair, and lattice pair identities.
- `PaperLib.BooleanPoset.symmDiffOp_eq_minimalElements_maximalElements`,
  `PaperLib.BooleanPoset.symmDiffOp_eq_singleton_sup_inf`,
  `PaperLib.BooleanPoset.symmDiffOp_compl_left`, `PaperLib.BooleanPoset.symmDiffOp_compl_right`,
  `PaperLib.BooleanPoset.symmDiffOp_eq_singleton_top_iff`,
  `PaperLib.BooleanPoset.symmDiffOp_eq_minimalElements_upperBounds_of_le_compl`,
  `PaperLib.BooleanPoset.isAntichain_symmDiffOp`,
  `PaperLib.BooleanPoset.symmDiffOp_nonempty_of_wellFoundedLT`: saturated reduction, lattice
  specialization, and structural properties of `PaperLib.Order.symmDiffOp`.
- `PaperLib.Order.instIsDistributivePosetProd`, `PaperLib.Prod.instBooleanPoset`,
  `PaperLib.BooleanPoset.symmDiffOp_prod`, `PaperLib.BooleanAlgebra.symmDiffOp_prod`: binary
  product Boolean posets and product symmetric difference.
- `PaperLib.BooleanPoset.ofSubsetFamily`,
  `PaperLib.BooleanPoset.lowerBounds_upperBounds_subsetFamily`,
  `PaperLib.BooleanPoset.upperBounds_lowerBounds_subsetFamily`,
  `PaperLib.BooleanPoset.ofSingletonSubsetFamily`, `PaperLib.BooleanPoset.ofFieldOfSets`:
  constructors for Boolean posets of subsets.

## References

- Adam Grabowski and Robert Milewski, *Boolean Posets, Posets under Inclusion and Products of
  Relational Structures 1*, 1997.
- Milan Matoušek and Pavel Pták, *Orthocomplemented Posets with a Symmetric Difference*,
  Order, 2009, `doi:10.1007/s11083-008-9102-8`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN 978-3-0348-0018-1.
-/

public section

namespace PaperLib

open _root_.Order (maximalElements mem_maximalElements_iff)
open PaperLib.Order

namespace Order

/-! ### Extremal-cone singleton, bounded-pair, and lattice identities -/

section ExtremalConeIdentities

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- The minimal upper bounds of a singleton `{a}` in a partial order form `{a}`. -/
theorem minimalElements_upperBounds_singleton_eq (a : P) :
    minimalElements (upperBounds {a}) = {a} :=
  minimalElements_upperBounds_singleton a

/-- The maximal lower bounds of a singleton `{a}` in a partial order form `{a}`. -/
theorem maximalElements_lowerBounds_singleton_eq (a : P) :
    maximalElements (lowerBounds {a}) = {a} :=
  maximalElements_lowerBounds_singleton a

/-- Whenever `a ≤ b` in a partial order, `b` is the least upper bound of `{a, b}`. -/
theorem isLUB_pair_of_le {a b : P} (h : a ≤ b) : IsLUB {a, b} b := by
  refine ⟨?_, fun w hw ↦ hw (Set.mem_insert_of_mem a rfl)⟩
  rintro x (rfl | rfl)
  · exact h
  · exact le_rfl

/-- Whenever `a ≤ b` in a partial order, `a` is the greatest lower bound of `{a, b}`. -/
theorem isGLB_pair_of_le {a b : P} (h : a ≤ b) : IsGLB {a, b} a := by
  refine ⟨?_, fun w hw ↦ hw (Set.mem_insert a {b})⟩
  rintro x (rfl | rfl)
  · exact le_rfl
  · exact h

/-- Whenever `a ≤ b` in a partial order, `minimalElements (upperBounds {a, b}) = {b}`. -/
theorem minimalElements_upperBounds_pair_of_le {a b : P} (h : a ≤ b) :
    minimalElements (upperBounds {a, b}) = {b} :=
  minimalElements_upperBounds_eq_singleton_of_isLUB (isLUB_pair_of_le h)

/-- Whenever `b ≤ a` in a partial order, `minimalElements (upperBounds {a, b}) = {a}`. -/
theorem minimalElements_upperBounds_pair_of_ge {a b : P} (h : b ≤ a) :
    minimalElements (upperBounds {a, b}) = {a} :=
  Set.pair_comm b a ▸ minimalElements_upperBounds_pair_of_le h

/-- Whenever `a ≤ b` in a partial order, `maximalElements (lowerBounds {a, b}) = {a}`. -/
theorem maximalElements_lowerBounds_pair_of_le {a b : P} (h : a ≤ b) :
    maximalElements (lowerBounds {a, b}) = {a} :=
  maximalElements_lowerBounds_eq_singleton_of_isGLB (isGLB_pair_of_le h)

/-- Whenever `b ≤ a` in a partial order, `maximalElements (lowerBounds {a, b}) = {b}`. -/
theorem maximalElements_lowerBounds_pair_of_ge {a b : P} (h : b ≤ a) :
    maximalElements (lowerBounds {a, b}) = {b} :=
  Set.pair_comm b a ▸ maximalElements_lowerBounds_pair_of_le h

end PartialOrder

section OrderBot

variable {P : Type*} [PartialOrder P] [OrderBot P]

private lemma isLUB_pair_bot_left (a : P) : IsLUB {⊥, a} a :=
  isLUB_pair_of_le bot_le

private lemma isLUB_pair_bot_right (a : P) : IsLUB {a, ⊥} a :=
  Set.pair_comm (⊥ : P) a ▸ isLUB_pair_bot_left a

private lemma isGLB_pair_bot_left (a : P) : IsGLB {⊥, a} ⊥ :=
  isGLB_pair_of_le bot_le

private lemma isGLB_pair_bot_right (a : P) : IsGLB {a, ⊥} ⊥ :=
  Set.pair_comm (⊥ : P) a ▸ isGLB_pair_bot_left a

/-- In a partial order with bottom element `⊥`, `upperBounds {⊥, a} = Set.Ici a`. -/
@[scoped simp, scoped grind =]
theorem upperBounds_pair_bot_left (a : P) : upperBounds {⊥, a} = Set.Ici a :=
  (isLUB_pair_bot_left a).upperBounds_eq

/-- In a partial order with bottom element `⊥`, `upperBounds {a, ⊥} = Set.Ici a`. -/
@[scoped simp, scoped grind =]
theorem upperBounds_pair_bot_right (a : P) : upperBounds {a, ⊥} = Set.Ici a :=
  (isLUB_pair_bot_right a).upperBounds_eq

/-- In a partial order with bottom element `⊥`, `lowerBounds {⊥, a} = {⊥}`. -/
@[scoped simp, scoped grind =]
theorem lowerBounds_pair_bot_left (a : P) : lowerBounds {⊥, a} = {⊥} :=
  isGLB_pair_bot_iff_lowerBounds_eq_singleton.mp (isGLB_pair_bot_left a)

/-- In a partial order with bottom element `⊥`, `lowerBounds {a, ⊥} = {⊥}`. -/
@[scoped simp, scoped grind =]
theorem lowerBounds_pair_bot_right (a : P) : lowerBounds {a, ⊥} = {⊥} :=
  Set.pair_comm (⊥ : P) a ▸ lowerBounds_pair_bot_left a

/-- In a bounded poset, `minimalElements (upperBounds {⊥, a}) = {a}`. -/
@[scoped simp, scoped grind =]
theorem minimalElements_upperBounds_pair_bot_left (a : P) :
    minimalElements (upperBounds {⊥, a}) = {a} :=
  minimalElements_upperBounds_eq_singleton_of_isLUB (isLUB_pair_bot_left a)

/-- In a bounded poset, `minimalElements (upperBounds {a, ⊥}) = {a}`. -/
@[scoped simp, scoped grind =]
theorem minimalElements_upperBounds_pair_bot_right (a : P) :
    minimalElements (upperBounds {a, ⊥}) = {a} :=
  Set.pair_comm (⊥ : P) a ▸ minimalElements_upperBounds_pair_bot_left a

/-- In a bounded poset, `maximalElements (lowerBounds {⊥, a}) = {⊥}`. -/
@[scoped simp, scoped grind =]
theorem maximalElements_lowerBounds_pair_bot_left (a : P) :
    maximalElements (lowerBounds {⊥, a}) = {⊥} :=
  maximalElements_lowerBounds_eq_singleton_of_isGLB (isGLB_pair_bot_left a)

/-- In a bounded poset, `maximalElements (lowerBounds {a, ⊥}) = {⊥}`. -/
@[scoped simp, scoped grind =]
theorem maximalElements_lowerBounds_pair_bot_right (a : P) :
    maximalElements (lowerBounds {a, ⊥}) = {⊥} :=
  Set.pair_comm (⊥ : P) a ▸ maximalElements_lowerBounds_pair_bot_left a

end OrderBot

section OrderTop

variable {P : Type*} [PartialOrder P] [OrderTop P]

private lemma isGLB_pair_top_left (a : P) : IsGLB {⊤, a} a :=
  Set.pair_comm a ⊤ ▸ isGLB_pair_of_le (le_top : a ≤ ⊤)

private lemma isGLB_pair_top_right (a : P) : IsGLB {a, ⊤} a :=
  Set.pair_comm (⊤ : P) a ▸ isGLB_pair_top_left a

private lemma isLUB_pair_top_left (a : P) : IsLUB {⊤, a} ⊤ :=
  Set.pair_comm a ⊤ ▸ isLUB_pair_of_le (le_top : a ≤ ⊤)

private lemma isLUB_pair_top_right (a : P) : IsLUB {a, ⊤} ⊤ :=
  Set.pair_comm (⊤ : P) a ▸ isLUB_pair_top_left a

/-- In a partial order with top element `⊤`, `lowerBounds {⊤, a} = Set.Iic a`. -/
@[scoped simp, scoped grind =]
theorem lowerBounds_pair_top_left (a : P) : lowerBounds {⊤, a} = Set.Iic a :=
  (isGLB_pair_top_left a).lowerBounds_eq

/-- In a partial order with top element `⊤`, `lowerBounds {a, ⊤} = Set.Iic a`. -/
@[scoped simp, scoped grind =]
theorem lowerBounds_pair_top_right (a : P) : lowerBounds {a, ⊤} = Set.Iic a :=
  (isGLB_pair_top_right a).lowerBounds_eq

/-- In a partial order with top element `⊤`, `upperBounds {⊤, a} = {⊤}`. -/
@[scoped simp, scoped grind =]
theorem upperBounds_pair_top_left (a : P) : upperBounds {⊤, a} = {⊤} :=
  isLUB_pair_top_iff_upperBounds_eq_singleton.mp (isLUB_pair_top_left a)

/-- In a partial order with top element `⊤`, `upperBounds {a, ⊤} = {⊤}`. -/
@[scoped simp, scoped grind =]
theorem upperBounds_pair_top_right (a : P) : upperBounds {a, ⊤} = {⊤} :=
  Set.pair_comm (⊤ : P) a ▸ upperBounds_pair_top_left a

/-- In a bounded poset, `maximalElements (lowerBounds {⊤, a}) = {a}`. -/
@[scoped simp, scoped grind =]
theorem maximalElements_lowerBounds_pair_top_left (a : P) :
    maximalElements (lowerBounds {⊤, a}) = {a} :=
  maximalElements_lowerBounds_eq_singleton_of_isGLB (isGLB_pair_top_left a)

/-- In a bounded poset, `maximalElements (lowerBounds {a, ⊤}) = {a}`. -/
@[scoped simp, scoped grind =]
theorem maximalElements_lowerBounds_pair_top_right (a : P) :
    maximalElements (lowerBounds {a, ⊤}) = {a} :=
  Set.pair_comm (⊤ : P) a ▸ maximalElements_lowerBounds_pair_top_left a

/-- In a bounded poset, `minimalElements (upperBounds {⊤, a}) = {⊤}`. -/
@[scoped simp, scoped grind =]
theorem minimalElements_upperBounds_pair_top_left (a : P) :
    minimalElements (upperBounds {⊤, a}) = {⊤} :=
  minimalElements_upperBounds_eq_singleton_of_isLUB (isLUB_pair_top_left a)

/-- In a bounded poset, `minimalElements (upperBounds {a, ⊤}) = {⊤}`. -/
@[scoped simp, scoped grind =]
theorem minimalElements_upperBounds_pair_top_right (a : P) :
    minimalElements (upperBounds {a, ⊤}) = {⊤} :=
  Set.pair_comm (⊤ : P) a ▸ minimalElements_upperBounds_pair_top_left a

end OrderTop

section Lattice

variable {L : Type*} [Lattice L]

/-- In any lattice, `maximalElements (lowerBounds {x, y}) = {x ⊓ y}`. -/
@[scoped simp, scoped grind =]
theorem maximalElements_lowerBounds_eq_singleton_inf (x y : L) :
    maximalElements (lowerBounds {x, y}) = {x ⊓ y} :=
  maximalElements_lowerBounds_eq_singleton_of_isGLB isGLB_pair

/-- In any lattice, `minimalElements (upperBounds {x, y}) = {x ⊔ y}`. -/
@[scoped simp, scoped grind =]
theorem minimalElements_upperBounds_eq_singleton_sup (x y : L) :
    minimalElements (upperBounds {x, y}) = {x ⊔ y} :=
  minimalElements_upperBounds_eq_singleton_of_isLUB isLUB_pair

end Lattice

/-! ### Saturated cone-union reductions -/

section SaturatedUnions

variable {P : Type*} [PartialOrder P] [IsSaturatedPoset P]

/-- In a saturated poset, replacing binary lower cones in a union by their maximal elements
preserves the upper cone. -/
theorem upperBounds_maximalElements_lowerBounds_union (a b c d : P) :
    upperBounds (maximalElements (lowerBounds {a, b}) ∪ maximalElements (lowerBounds {c, d})) =
      upperBounds (lowerBounds {a, b} ∪ lowerBounds {c, d}) := by
  rw [upperBounds_union,
    IsSaturatedPoset.upperBounds_maximalElements_lowerBounds a b,
    IsSaturatedPoset.upperBounds_maximalElements_lowerBounds c d,
    ← upperBounds_union]

/-- In a saturated poset, replacing binary upper cones in a union by their minimal elements
preserves the lower cone. -/
theorem lowerBounds_minimalElements_upperBounds_union (a b c d : P) :
    lowerBounds (minimalElements (upperBounds {a, b}) ∪ minimalElements (upperBounds {c, d})) =
      lowerBounds (upperBounds {a, b} ∪ upperBounds {c, d}) := by
  rw [lowerBounds_union,
    IsSaturatedPoset.lowerBounds_minimalElements_upperBounds a b,
    IsSaturatedPoset.lowerBounds_minimalElements_upperBounds c d,
    ← lowerBounds_union]

end SaturatedUnions

end ExtremalConeIdentities

end Order

/-! ### Saturated reduction and lattice/orthogonality specializations of `symmDiffOp` -/

namespace BooleanPoset

section SymmDiffCalculus

variable {B : Type*} [BooleanPoset B]

/-- In any saturated Boolean poset (in particular any finite Boolean poset), `Order.symmDiffOp x y`
reduces to the minimal upper bounds of
`Order.maximalElements (lowerBounds {xᶜ, y}) ∪ Order.maximalElements (lowerBounds {x, yᶜ})`. -/
theorem symmDiffOp_eq_minimalElements_maximalElements [Order.IsSaturatedPoset B] (x y : B) :
    Order.symmDiffOp x y =
      Order.minimalElements (upperBounds
        (Order.maximalElements (lowerBounds {xᶜ, y}) ∪
          Order.maximalElements (lowerBounds {x, yᶜ}))) := by
  rw [Order.symmDiffOp_def, Order.upperBounds_maximalElements_lowerBounds_union]

/-- Specialization of `BooleanPoset.symmDiffOp_eq_minimalElements_maximalElements` to finite
Boolean posets. -/
theorem symmDiffOp_eq_minimalElements_maximalElements_of_finite [Finite B] (x y : B) :
    Order.symmDiffOp x y =
      Order.minimalElements (upperBounds
        (Order.maximalElements (lowerBounds {xᶜ, y}) ∪
          Order.maximalElements (lowerBounds {x, yᶜ}))) :=
  symmDiffOp_eq_minimalElements_maximalElements x y

/-- In any lattice-ordered Boolean poset (`BooleanAlgebra`), `Order.symmDiffOp x y` evaluates to
the singleton `{(xᶜ ⊓ y) ⊔ (x ⊓ yᶜ)}`. -/
theorem symmDiffOp_eq_singleton_sup_inf {L : Type*} [BooleanAlgebra L] (x y : L) :
    Order.symmDiffOp x y = {(xᶜ ⊓ y) ⊔ (x ⊓ yᶜ)} := by
  rw [symmDiffOp_eq_minimalElements_maximalElements,
    Order.maximalElements_lowerBounds_eq_singleton_inf,
    Order.maximalElements_lowerBounds_eq_singleton_inf,
    Set.singleton_union,
    Order.minimalElements_upperBounds_eq_singleton_sup]

/-- In any lattice-ordered Boolean poset given by `[Lattice L] [BoundedOrder L] [Compl L]
[Order.IsDistributivePoset L]` with complementation bounds `hglb` and `hlub`,
`Order.symmDiffOp x y = {(xᶜ ⊓ y) ⊔ (x ⊓ yᶜ)}`. -/
theorem symmDiffOp_eq_singleton_sup_inf_of_lattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Compl L] [Order.IsDistributivePoset L]
    (hglb : ∀ a : L, IsGLB {a, aᶜ} ⊥) (hlub : ∀ a : L, IsLUB {a, aᶜ} ⊤) (x y : L) :
    Order.symmDiffOp x y = {(xᶜ ⊓ y) ⊔ (x ⊓ yᶜ)} := by
  let inst := BooleanPoset.toBooleanAlgebra hglb hlub
  exact @symmDiffOp_eq_singleton_sup_inf L inst x y

/-- Complementing the first argument of `Order.symmDiffOp` in a Boolean poset moves the
complement to the second argument: `Order.symmDiffOp xᶜ y = Order.symmDiffOp x yᶜ`. -/
theorem symmDiffOp_compl_left (x y : B) :
    Order.symmDiffOp xᶜ y = Order.symmDiffOp x yᶜ := by
  rw [← symmDiffOp_compl_compl xᶜ y, Orthoposet.compl_compl]

/-- Complementing the second argument of `Order.symmDiffOp` in a Boolean poset moves the
complement to the first argument: `Order.symmDiffOp x yᶜ = Order.symmDiffOp xᶜ y`. -/
theorem symmDiffOp_compl_right (x y : B) :
    Order.symmDiffOp x yᶜ = Order.symmDiffOp xᶜ y :=
  (symmDiffOp_compl_left x y).symm

/-- In any Boolean poset, `Order.symmDiffOp x y = {⊤}` if and only if `x = yᶜ`. -/
theorem symmDiffOp_eq_singleton_top_iff (x y : B) :
    Order.symmDiffOp x y = {⊤} ↔ x = yᶜ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (⊤ : B) ∈ Order.symmDiffOp x y := h ▸ Set.mem_singleton ⊤
    rw [Order.mem_symmDiffOp_iff, Order.mem_minimalElements_iff] at hmem
    have huniq : ∀ u ∈ upperBounds (lowerBounds {xᶜ, y} ∪ lowerBounds {x, yᶜ}), u = ⊤ :=
      fun u hu ↦ hmem.2 u hu le_top
    have hlub : IsLUB {x, y} ⊤ := by
      refine ⟨fun z hz ↦ hz.elim (fun h1 ↦ h1 ▸ le_top) (fun h1 ↦ h1 ▸ le_top), fun w hw ↦ ?_⟩
      refine le_of_eq (huniq w ?_).symm
      rintro t (ht | ht)
      · exact (ht (Set.mem_insert_of_mem xᶜ rfl)).trans (hw (Set.mem_insert_of_mem x rfl))
      · exact (ht (Set.mem_insert x {yᶜ})).trans (hw (Set.mem_insert x {y}))
    have hglb : IsGLB {x, y} ⊥ := by
      refine ⟨fun z hz ↦ hz.elim (fun h1 ↦ h1 ▸ bot_le) (fun h1 ↦ h1 ▸ bot_le), fun w hw ↦ ?_⟩
      have hwc : wᶜ = ⊤ := by
        refine huniq wᶜ ?_
        rintro t (ht | ht)
        · exact (ht (Set.mem_insert xᶜ {y})).trans
            (Orthoposet.compl_anti (hw (Set.mem_insert x {y})))
        · exact (ht (Set.mem_insert_of_mem x rfl)).trans
            (Orthoposet.compl_anti (hw (Set.mem_insert_of_mem x rfl)))
      exact le_of_eq (compl_eq_top.mp hwc)
    exact compl_eq_iff_eq_compl.mp (eq_compl_of_isGLB_of_isLUB hglb hlub).symm
  · subst h
    rw [Order.symmDiffOp_def, Orthoposet.compl_compl]
    have hunion : lowerBounds ({y, y} : Set B) ∪ lowerBounds ({yᶜ, yᶜ} : Set B) =
        Set.Iic y ∪ Set.Iic yᶜ := by
      simp only [Set.pair_eq_singleton, lowerBounds_singleton]
    rw [hunion, upperBounds_union, upperBounds_Iic, upperBounds_Iic]
    have hinter : Set.Ici y ∩ Set.Ici yᶜ = ({⊤} : Set B) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_singleton_iff]
      refine ⟨fun ⟨hy, hyc⟩ ↦ ?_, fun hu ↦ hu ▸ ⟨le_top, le_top⟩⟩
      exact (upperBounds_compl y).subset fun z hz ↦ hz.elim (fun h ↦ h ▸ hy) (fun h ↦ h ▸ hyc)
    rw [hinter]
    exact Order.minimalElements_singleton ⊤

/-- When `x` and `y` are orthogonal (`x ≤ yᶜ`) in a Boolean poset, `Order.symmDiffOp x y`
simplifies to `Order.minimalElements (upperBounds {x, y})`. -/
theorem symmDiffOp_eq_minimalElements_upperBounds_of_le_compl {x y : B} (h : x ≤ yᶜ) :
    Order.symmDiffOp x y = Order.minimalElements (upperBounds {x, y}) := by
  have hyxc : y ≤ xᶜ := le_compl_iff_le_compl.mp h
  have hlow₁ : lowerBounds ({xᶜ, y} : Set B) = Set.Iic y := by
    ext t
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Set.mem_Iic]
    exact ⟨fun ⟨_, hty⟩ ↦ hty, fun hty ↦ ⟨hty.trans hyxc, hty⟩⟩
  have hlow₂ : lowerBounds ({x, yᶜ} : Set B) = Set.Iic x := by
    ext t
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Set.mem_Iic]
    exact ⟨fun ⟨htx, _⟩ ↦ htx, fun htx ↦ ⟨htx, htx.trans h⟩⟩
  rw [Order.symmDiffOp_def, hlow₁, hlow₂, upperBounds_union, upperBounds_Iic, upperBounds_Iic]
  have hinter : Set.Ici y ∩ Set.Ici x = upperBounds {x, y} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ici, mem_upperBounds, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact and_comm
  rw [hinter]

/-- When `yᶜ ≤ x` in a Boolean poset, `Order.symmDiffOp x y` equals the complement image
`Compl.compl '' Order.maximalElements (lowerBounds {x, y})`. -/
theorem symmDiffOp_eq_compl_image_maximalElements_of_compl_le {x y : B} (h : yᶜ ≤ x) :
    Order.symmDiffOp x y = Compl.compl '' Order.maximalElements (lowerBounds {x, y}) := by
  have hle : xᶜ ≤ yᶜᶜ := Orthoposet.compl_anti h
  rw [← symmDiffOp_compl_compl x y, symmDiffOp_eq_minimalElements_upperBounds_of_le_compl hle,
    ← Set.image_pair Compl.compl x y, minimalElements_upperBounds_image_compl]

/-- For any elements `x, y` of a Boolean poset, `Order.symmDiffOp x y` is an antichain. -/
theorem isAntichain_symmDiffOp (x y : B) :
    IsAntichain (· ≤ ·) (Order.symmDiffOp x y) := by
  rw [Order.symmDiffOp_def]
  exact Order.isAntichain_minimalElements _

/-- In any Boolean poset satisfying the descending chain condition (`WellFoundedLT B`),
`Order.symmDiffOp x y` is nonempty for all `x, y : B`. -/
theorem symmDiffOp_nonempty_of_wellFoundedLT [WellFoundedLT B] (x y : B) :
    (Order.symmDiffOp x y).Nonempty := by
  rw [Order.symmDiffOp_def]
  exact ⟨_, (Order.exists_mem_minimalElements_le_of_wellFoundedLT
    (top_mem_upperBounds (lowerBounds {xᶜ, y} ∪ lowerBounds {x, yᶜ}))).choose_spec.1⟩

/-- In any finite Boolean poset, `Order.symmDiffOp x y` is nonempty for all `x, y : B`. -/
theorem symmDiffOp_nonempty_of_finite [Finite B] (x y : B) :
    (Order.symmDiffOp x y).Nonempty :=
  symmDiffOp_nonempty_of_wellFoundedLT x y

end SymmDiffCalculus

end BooleanPoset

/-! ### Direct products of distributive posets and Boolean posets -/

namespace Order

section ProdCones

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Lower cones of pairs in `P × Q` factor componentwise as Cartesian products. -/
theorem lowerBounds_prod_pair (a b : P × Q) :
    lowerBounds {a, b} = lowerBounds {a.1, b.1} ×ˢ lowerBounds {a.2, b.2} := by
  ext w
  simp only [Set.mem_prod, mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Prod.le_def]
  tauto

/-- Upper cones of pairs in `P × Q` factor componentwise as Cartesian products. -/
theorem upperBounds_prod_pair (a b : P × Q) :
    upperBounds {a, b} = upperBounds {a.1, b.1} ×ˢ upperBounds {a.2, b.2} := by
  ext w
  simp only [Set.mem_prod, mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Prod.le_def]
  tauto

/-- Lower cones of nonempty Cartesian products `s ×ˢ t` factor componentwise. -/
theorem lowerBounds_prod_of_nonempty {s : Set P} {t : Set Q} (hs : s.Nonempty) (ht : t.Nonempty) :
    lowerBounds (s ×ˢ t) = lowerBounds s ×ˢ lowerBounds t := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  ext w
  simp only [Set.mem_prod, mem_lowerBounds, Prod.le_def, and_imp, Prod.forall]
  exact ⟨fun h ↦ ⟨fun p hp ↦ (h p b hp hb).1, fun q hq ↦ (h a q ha hq).2⟩,
    fun ⟨h₁, h₂⟩ p q hp hq ↦ ⟨h₁ p hp, h₂ q hq⟩⟩

/-- Upper cones of nonempty Cartesian products `s ×ˢ t` factor componentwise. -/
theorem upperBounds_prod_of_nonempty {s : Set P} {t : Set Q} (hs : s.Nonempty) (ht : t.Nonempty) :
    upperBounds (s ×ˢ t) = upperBounds s ×ˢ upperBounds t := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  ext w
  simp only [Set.mem_prod, mem_upperBounds, Prod.le_def, and_imp, Prod.forall]
  exact ⟨fun h ↦ ⟨fun p hp ↦ (h p b hp hb).1, fun q hq ↦ (h a q ha hq).2⟩,
    fun ⟨h₁, h₂⟩ p q hp hq ↦ ⟨h₁ p hp, h₂ q hq⟩⟩

/-- Minimal elements of a Cartesian product `s ×ˢ t` factor componentwise. -/
theorem minimalElements_prod (s : Set P) (t : Set Q) :
    minimalElements (s ×ˢ t) = minimalElements s ×ˢ minimalElements t := by
  ext m
  simp only [Set.mem_prod, mem_minimalElements_iff, Prod.le_def]
  refine ⟨fun ⟨⟨hm₁, hm₂⟩, hmin⟩ ↦ ⟨⟨hm₁, fun q₁ hq₁ hqm₁ ↦ ?_⟩, ⟨hm₂, fun q₂ hq₂ hqm₂ ↦ ?_⟩⟩,
    fun ⟨⟨hm₁, hmin₁⟩, ⟨hm₂, hmin₂⟩⟩ ↦
      ⟨⟨hm₁, hm₂⟩, fun q ⟨hq₁, hq₂⟩ ⟨hqm₁, hqm₂⟩ ↦
        Prod.ext (hmin₁ q.1 hq₁ hqm₁) (hmin₂ q.2 hq₂ hqm₂)⟩⟩
  · exact congrArg Prod.fst (hmin (q₁, m.2) ⟨hq₁, hm₂⟩ ⟨hqm₁, le_rfl⟩)
  · exact congrArg Prod.snd (hmin (m.1, q₂) ⟨hm₁, hq₂⟩ ⟨le_rfl, hqm₂⟩)

/-- Maximal elements of a Cartesian product `s ×ˢ t` factor componentwise. -/
theorem maximalElements_prod (s : Set P) (t : Set Q) :
    maximalElements (s ×ˢ t) = maximalElements s ×ˢ maximalElements t := by
  ext m
  simp only [Set.mem_prod, mem_maximalElements_iff, Prod.le_def]
  refine ⟨fun ⟨⟨hm₁, hm₂⟩, hmax⟩ ↦ ⟨⟨hm₁, fun q₁ hq₁ hmq₁ ↦ ?_⟩, ⟨hm₂, fun q₂ hq₂ hmq₂ ↦ ?_⟩⟩,
    fun ⟨⟨hm₁, hmax₁⟩, ⟨hm₂, hmax₂⟩⟩ ↦
      ⟨⟨hm₁, hm₂⟩, fun q ⟨hq₁, hq₂⟩ ⟨hmq₁, hmq₂⟩ ↦
        Prod.ext (hmax₁ q.1 hq₁ hmq₁) (hmax₂ q.2 hq₂ hmq₂)⟩⟩
  · exact congrArg Prod.fst (hmax (q₁, m.2) ⟨hq₁, hm₂⟩ ⟨hmq₁, le_rfl⟩)
  · exact congrArg Prod.snd (hmax (m.1, q₂) ⟨hm₁, hq₂⟩ ⟨le_rfl, hmq₂⟩)

/-- The Cartesian product `P × Q` of two bounded distributive posets is distributive. -/
instance instIsDistributivePosetProd [BoundedOrder P] [BoundedOrder Q]
    [IsDistributivePoset P] [IsDistributivePoset Q] :
    IsDistributivePoset (P × Q) where
  lowerBounds_upperBounds_union_singleton x y z := by
    have hlhs : lowerBounds (upperBounds {x, y} ∪ {z}) =
        lowerBounds (upperBounds {x.1, y.1} ∪ {z.1}) ×ˢ
          lowerBounds (upperBounds {x.2, y.2} ∪ {z.2}) := by
      rw [lowerBounds_union, upperBounds_prod_pair,
        lowerBounds_prod_of_nonempty ⟨⊤, top_mem_upperBounds _⟩ ⟨⊤, top_mem_upperBounds _⟩,
        lowerBounds_singleton (a := z), ← Set.Iic_prod_Iic, Set.prod_inter_prod,
        ← lowerBounds_singleton (a := z.1), ← lowerBounds_singleton (a := z.2),
        ← lowerBounds_union, ← lowerBounds_union]
    have hmid : upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}) =
        upperBounds (lowerBounds {x.1, z.1} ∪ lowerBounds {y.1, z.1}) ×ˢ
          upperBounds (lowerBounds {x.2, z.2} ∪ lowerBounds {y.2, z.2}) := by
      rw [upperBounds_union, lowerBounds_prod_pair, lowerBounds_prod_pair,
        upperBounds_prod_of_nonempty ⟨⊥, bot_mem_lowerBounds _⟩ ⟨⊥, bot_mem_lowerBounds _⟩,
        upperBounds_prod_of_nonempty ⟨⊥, bot_mem_lowerBounds _⟩ ⟨⊥, bot_mem_lowerBounds _⟩,
        Set.prod_inter_prod, ← upperBounds_union, ← upperBounds_union]
    have hrhs : lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) =
        lowerBounds (upperBounds (lowerBounds {x.1, z.1} ∪ lowerBounds {y.1, z.1})) ×ˢ
          lowerBounds (upperBounds (lowerBounds {x.2, z.2} ∪ lowerBounds {y.2, z.2})) := by
      rw [hmid,
        lowerBounds_prod_of_nonempty ⟨⊤, top_mem_upperBounds _⟩ ⟨⊤, top_mem_upperBounds _⟩]
    rw [hlhs, hrhs,
      IsDistributivePoset.lowerBounds_upperBounds_union_singleton x.1 y.1 z.1,
      IsDistributivePoset.lowerBounds_upperBounds_union_singleton x.2 y.2 z.2]

/-- Componentwise factorization of `Order.symmDiffOp` on a product poset `P₁ × P₂` equipped with
coordinatewise complementation. -/
theorem symmDiffOp_prod_of_compl {P₁ P₂ : Type*}
    [PartialOrder P₁] [OrderBot P₁] [Compl P₁]
    [PartialOrder P₂] [OrderBot P₂] [Compl P₂]
    [Compl (P₁ × P₂)] (hcompl : ∀ x : P₁ × P₂, xᶜ = (x.1ᶜ, x.2ᶜ)) (x y : P₁ × P₂) :
    symmDiffOp x y = symmDiffOp x.1 y.1 ×ˢ symmDiffOp x.2 y.2 := by
  have hup : upperBounds (lowerBounds {xᶜ, y} ∪ lowerBounds {x, yᶜ}) =
      upperBounds (lowerBounds {x.1ᶜ, y.1} ∪ lowerBounds {x.1, y.1ᶜ}) ×ˢ
        upperBounds (lowerBounds {x.2ᶜ, y.2} ∪ lowerBounds {x.2, y.2ᶜ}) := by
    rw [hcompl x, hcompl y, upperBounds_union, lowerBounds_prod_pair, lowerBounds_prod_pair,
      upperBounds_prod_of_nonempty ⟨⊥, bot_mem_lowerBounds _⟩ ⟨⊥, bot_mem_lowerBounds _⟩,
      upperBounds_prod_of_nonempty ⟨⊥, bot_mem_lowerBounds _⟩ ⟨⊥, bot_mem_lowerBounds _⟩,
      Set.prod_inter_prod, ← upperBounds_union, ← upperBounds_union]
  rw [symmDiffOp_def, hup, minimalElements_prod, ← symmDiffOp_def, ← symmDiffOp_def]

end ProdCones

end Order

/-- The Cartesian product `B₁ × B₂` of two Boolean posets forms a `BooleanPoset` under
coordinatewise order, bounds, and complementation. -/
instance (priority := 90) Prod.instBooleanPoset {B₁ B₂ : Type*}
    [BooleanPoset B₁] [BooleanPoset B₂] :
    BooleanPoset (B₁ × B₂) where
  __ := (inferInstance : PartialOrder (B₁ × B₂))
  __ := (inferInstance : BoundedOrder (B₁ × B₂))
  __ := Order.instIsDistributivePosetProd
  compl p := (p.1ᶜ, p.2ᶜ)
  compl_compl p := Prod.ext (Orthoposet.compl_compl p.1) (Orthoposet.compl_compl p.2)
  compl_anti {_ _} h := ⟨Orthoposet.compl_anti h.1, Orthoposet.compl_anti h.2⟩
  isGLB_compl := by
    intro p
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro y (hy | hy) <;> rw [hy]
      · exact ⟨(Orthoposet.isGLB_compl p.1).1 (Set.mem_insert p.1 _),
          (Orthoposet.isGLB_compl p.2).1 (Set.mem_insert p.2 _)⟩
      · exact ⟨(Orthoposet.isGLB_compl p.1).1 (Set.mem_insert_of_mem p.1 rfl),
          (Orthoposet.isGLB_compl p.2).1 (Set.mem_insert_of_mem p.2 rfl)⟩
    · have hw₁ := hw (Set.mem_insert p _)
      have hw₂ := hw (Set.mem_insert_of_mem p rfl)
      refine ⟨(Orthoposet.isGLB_compl p.1).2 ?_, (Orthoposet.isGLB_compl p.2).2 ?_⟩
      · rintro u (rfl | rfl)
        · exact hw₁.1
        · exact hw₂.1
      · rintro u (rfl | rfl)
        · exact hw₁.2
        · exact hw₂.2
  isLUB_compl := by
    intro p
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro y (hy | hy) <;> rw [hy]
      · exact ⟨(Orthoposet.isLUB_compl p.1).1 (Set.mem_insert p.1 _),
          (Orthoposet.isLUB_compl p.2).1 (Set.mem_insert p.2 _)⟩
      · exact ⟨(Orthoposet.isLUB_compl p.1).1 (Set.mem_insert_of_mem p.1 rfl),
          (Orthoposet.isLUB_compl p.2).1 (Set.mem_insert_of_mem p.2 rfl)⟩
    · have hw₁ := hw (Set.mem_insert p _)
      have hw₂ := hw (Set.mem_insert_of_mem p rfl)
      refine ⟨(Orthoposet.isLUB_compl p.1).2 ?_, (Orthoposet.isLUB_compl p.2).2 ?_⟩
      · rintro u (rfl | rfl)
        · exact hw₁.1
        · exact hw₂.1
      · rintro u (rfl | rfl)
        · exact hw₁.2
        · exact hw₂.2

namespace BooleanPoset

/-- In a product of two Boolean posets, `Order.symmDiffOp` factors componentwise as a Cartesian
product. -/
theorem symmDiffOp_prod {B₁ B₂ : Type*} [BooleanPoset B₁] [BooleanPoset B₂]
    (x y : B₁ × B₂) :
    Order.symmDiffOp x y = Order.symmDiffOp x.1 y.1 ×ˢ Order.symmDiffOp x.2 y.2 :=
  Order.symmDiffOp_prod_of_compl (fun _ ↦ rfl) x y

end BooleanPoset

/-- In a product of two Boolean algebras, `Order.symmDiffOp` factors componentwise as a Cartesian
product. -/
theorem BooleanAlgebra.symmDiffOp_prod {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (x y : B₁ × B₂) :
    Order.symmDiffOp x y = Order.symmDiffOp x.1 y.1 ×ˢ Order.symmDiffOp x.2 y.2 :=
  Order.symmDiffOp_prod_of_compl
    (fun z ↦ (himp_bot z).symm.trans (Prod.ext (himp_bot z.1) (himp_bot z.2)))
    x y

/-! ### Concrete subset-family Boolean poset constructors -/

namespace BooleanPoset

section SubsetFamilies

variable {α : Type*}

private lemma subsetFamily_le_iff {carrier : Set (Set α)} (x y : carrier) :
    x ≤ y ↔ x.1 ⊆ y.1 :=
  Iff.rfl

/-- Construct a `BooleanPoset` on a subset family `carrier : Set (Set α)` ordered by set inclusion,
provided `Set.univ ∈ carrier`, `carrier` is closed under set complementation `ᶜ`, and `carrier`
satisfies the cone-distributive identity on triples. -/
@[expose, instance_reducible]
def ofSubsetFamily (carrier : Set (Set α))
    (huniv : Set.univ ∈ carrier)
    (hcompl : ∀ ⦃s : Set α⦄, s ∈ carrier → sᶜ ∈ carrier)
    (hdist : ∀ ⦃x y z : Set α⦄, x ∈ carrier → y ∈ carrier → z ∈ carrier →
      {w ∈ carrier | (∀ u ∈ carrier, x ∪ y ⊆ u → w ⊆ u) ∧ w ⊆ z} =
        {w ∈ carrier | ∀ u ∈ carrier,
          (∀ t ∈ carrier, (t ⊆ x ∧ t ⊆ z) ∨ (t ⊆ y ∧ t ⊆ z) → t ⊆ u) → w ⊆ u}) :
    BooleanPoset carrier where
  toPartialOrder := inferInstance
  bot := ⟨∅, by simpa only [Set.compl_univ] using hcompl huniv⟩
  bot_le x := Set.empty_subset x.1
  top := ⟨Set.univ, huniv⟩
  le_top x := Set.subset_univ x.1
  compl x := ⟨x.1ᶜ, hcompl x.2⟩
  compl_compl x := Subtype.ext (_root_.compl_compl x.1)
  compl_anti {_ _} h := Set.compl_subset_compl.mpr h
  lowerBounds_upperBounds_union_singleton x y z := by
    ext w
    have hw := Set.ext_iff.mp (hdist x.2 y.2 z.2) w.1
    simp only [Set.mem_sep_iff, w.2, true_and] at hw
    have hlhs : w ∈ lowerBounds (upperBounds {x, y} ∪ {z}) ↔
        (∀ u ∈ carrier, x.1 ∪ y.1 ⊆ u → w.1 ⊆ u) ∧ w.1 ⊆ z.1 := by
      refine ⟨fun h ↦ ⟨fun u hu hxy ↦ ?_, h (Set.mem_union_right _ rfl)⟩,
        fun ⟨h1, h2⟩ u hu ↦ ?_⟩
      · exact @h ⟨u, hu⟩ (Set.mem_union_left _ fun v hv ↦
          hv.elim (fun hvx ↦ hvx ▸ Set.subset_union_left.trans hxy)
            (fun hvy ↦ hvy ▸ Set.subset_union_right.trans hxy))
      · rcases hu with hu | hu
        · exact h1 u.1 u.2 (Set.union_subset (hu (Set.mem_insert x {y}))
            (hu (Set.mem_insert_of_mem x rfl)))
        · rw [Set.mem_singleton_iff.mp hu]
          exact h2
    have hrhs : w ∈ lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) ↔
        ∀ u ∈ carrier,
          (∀ t ∈ carrier, (t ⊆ x.1 ∧ t ⊆ z.1) ∨ (t ⊆ y.1 ∧ t ⊆ z.1) → t ⊆ u) → w.1 ⊆ u := by
      refine ⟨fun h u hu htu ↦ ?_, fun h u hu ↦ h u.1 u.2 fun t ht htz ↦ ?_⟩
      · refine @h ⟨u, hu⟩ ?_
        rintro t (ht | ht)
        · exact htu t.1 t.2 (Or.inl ⟨ht (Set.mem_insert x {z}), ht (Set.mem_insert_of_mem x rfl)⟩)
        · exact htu t.1 t.2 (Or.inr ⟨ht (Set.mem_insert y {z}), ht (Set.mem_insert_of_mem y rfl)⟩)
      · rcases htz with ⟨htx, htz⟩ | ⟨hty, htz⟩
        · refine @hu ⟨t, ht⟩ (Or.inl ?_)
          rintro v (rfl | rfl) <;> assumption
        · refine @hu ⟨t, ht⟩ (Or.inr ?_)
          rintro v (rfl | rfl) <;> assumption
    rw [hlhs, hrhs, hw]
  isGLB_compl := by
    intro p
    refine ⟨?_, fun w hw a ha ↦ ?_⟩
    · rintro y (hy | hy) <;> rw [hy]
      · exact Set.empty_subset p.1
      · exact Set.empty_subset p.1ᶜ
    · exact (hw (Set.mem_insert_of_mem p rfl) ha) (hw (Set.mem_insert p _) ha)
  isLUB_compl := by
    intro p
    refine ⟨?_, fun w hw a _ ↦ ?_⟩
    · rintro y (hy | hy) <;> rw [hy]
      · exact Set.subset_univ p.1
      · exact Set.subset_univ p.1ᶜ
    · by_cases ha : a ∈ p.1
      · exact hw (Set.mem_insert p _) ha
      · exact hw (Set.mem_insert_of_mem p rfl) ha

/-- In a subset family closed under complementation and containing all singletons `{a}`,
`lowerBounds (upperBounds A)` consists of all members of `carrier` contained in
`⋃ s ∈ A, Subtype.val s`. -/
theorem lowerBounds_upperBounds_subsetFamily (carrier : Set (Set α))
    (hcompl : ∀ ⦃s : Set α⦄, s ∈ carrier → sᶜ ∈ carrier)
    (hsingle : ∀ a : α, {a} ∈ carrier)
    (A : Set carrier) :
    lowerBounds (upperBounds A) = {w : carrier | w.1 ⊆ ⋃ s ∈ A, Subtype.val s} := by
  ext w
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_ofPred_eq, Subtype.forall,
    subsetFamily_le_iff]
  refine ⟨fun h a ha ↦ ?_,
    fun hw u _ hu ↦ hw.trans (Set.iUnion₂_subset fun s hs ↦ hu s.1 s.2 hs)⟩
  by_contra ha_union
  have hsub : ∀ s : Set α, ∀ hs : s ∈ carrier, (⟨s, hs⟩ : carrier) ∈ A → s ⊆ ({a} : Set α)ᶜ := by
    intro s hs hsA b hb hab
    exact ha_union (Set.mem_iUnion₂.mpr ⟨⟨s, hs⟩, hsA, hab ▸ hb⟩)
  have hwa : w.1 ⊆ ({a} : Set α)ᶜ := h ({a} : Set α)ᶜ (hcompl (hsingle a)) hsub
  exact hwa ha rfl

/-- In a subset family containing all singletons `{a}`, `upperBounds (lowerBounds A)` consists of
all members of `carrier` containing `⋂ s ∈ A, Subtype.val s`. -/
theorem upperBounds_lowerBounds_subsetFamily (carrier : Set (Set α))
    (hsingle : ∀ a : α, {a} ∈ carrier)
    (A : Set carrier) :
    upperBounds (lowerBounds A) = {u : carrier | (⋂ s ∈ A, Subtype.val s) ⊆ u.1} := by
  ext u
  simp only [mem_upperBounds, mem_lowerBounds, Set.mem_ofPred_eq, Subtype.forall,
    subsetFamily_le_iff]
  refine ⟨fun h a ha ↦ ?_,
    fun hu t _ ht ↦ (Set.subset_iInter₂ fun (s : carrier) hs ↦ ht s.1 s.2 hs).trans hu⟩
  have hsub : ∀ s : Set α, ∀ hs : s ∈ carrier, (⟨s, hs⟩ : carrier) ∈ A → ({a} : Set α) ⊆ s := by
    intro s hs hsA b hb
    rw [Set.mem_singleton_iff.mp hb]
    exact Set.mem_iInter₂.mp ha ⟨s, hs⟩ hsA
  exact h {a} (hsingle a) hsub rfl

/-- Any subset family `carrier : Set (Set α)` containing `Set.univ`, closed under complementation,
and containing all singletons `{a}` forms a `BooleanPoset`. -/
@[expose, instance_reducible]
def ofSingletonSubsetFamily (carrier : Set (Set α))
    (huniv : Set.univ ∈ carrier)
    (hcompl : ∀ ⦃s : Set α⦄, s ∈ carrier → sᶜ ∈ carrier)
    (hsingle : ∀ a : α, {a} ∈ carrier) :
    BooleanPoset carrier :=
  ofSubsetFamily carrier huniv hcompl fun x y z hx hy hz ↦ by
    have hsup : ∀ S : Set α, ∀ w ∈ carrier, (∀ u ∈ carrier, S ⊆ u → w ⊆ u) ↔ w ⊆ S := by
      intro S w _
      refine ⟨fun h a ha ↦ ?_, fun hw u _ hu ↦ hw.trans hu⟩
      by_contra haS
      exact h {a}ᶜ (hcompl (hsingle a)) (fun b hb hab ↦ haS (hab ▸ hb)) ha rfl
    have hinf : ∀ S : Set α, ∀ u ∈ carrier, (∀ t ∈ carrier, t ⊆ S → t ⊆ u) ↔ S ⊆ u := by
      intro S u _
      refine ⟨fun h a ha ↦ h {a} (hsingle a) (Set.singleton_subset_iff.mpr ha) rfl,
        fun hu t _ ht ↦ ht.trans hu⟩
    ext w
    simp only [Set.mem_sep_iff]
    refine and_congr_right fun hw ↦ ?_
    rw [hsup (x ∪ y) w hw, ← Set.subset_inter_iff]
    have hinner : ∀ u ∈ carrier,
        (∀ t ∈ carrier, (t ⊆ x ∧ t ⊆ z) ∨ (t ⊆ y ∧ t ⊆ z) → t ⊆ u) ↔
          (x ∩ z) ∪ (y ∩ z) ⊆ u := by
      intro u hu
      have h1 := hinf (x ∩ z) u hu
      have h2 := hinf (y ∩ z) u hu
      simp only [Set.subset_inter_iff] at h1 h2
      rw [Set.union_subset_iff, ← h1, ← h2]
      exact ⟨fun h ↦ ⟨fun t ht htz ↦ h t ht (Or.inl htz), fun t ht htz ↦ h t ht (Or.inr htz)⟩,
        fun ⟨h₁, h₂⟩ t ht htz ↦ htz.elim (h₁ t ht) (h₂ t ht)⟩
    have hrhs : (∀ u ∈ carrier,
        (∀ t ∈ carrier, (t ⊆ x ∧ t ⊆ z) ∨ (t ⊆ y ∧ t ⊆ z) → t ⊆ u) → w ⊆ u) ↔
        w ⊆ (x ∩ z) ∪ (y ∩ z) := by
      calc (∀ u ∈ carrier,
            (∀ t ∈ carrier, (t ⊆ x ∧ t ⊆ z) ∨ (t ⊆ y ∧ t ⊆ z) → t ⊆ u) → w ⊆ u)
        _ ↔ ∀ u ∈ carrier, (x ∩ z) ∪ (y ∩ z) ⊆ u → w ⊆ u :=
            forall₂_congr fun u hu ↦ imp_congr_left (hinner u hu)
        _ ↔ w ⊆ (x ∩ z) ∪ (y ∩ z) := hsup ((x ∩ z) ∪ (y ∩ z)) w hw
    rw [hrhs, Set.union_inter_distrib_right]

/-- Any field of sets (`carrier : Set (Set α)` containing `Set.univ` and closed under `ᶜ` and `∩`)
forms a `BooleanPoset`. -/
@[expose, instance_reducible]
def ofFieldOfSets (carrier : Set (Set α))
    (huniv : Set.univ ∈ carrier)
    (hcompl : ∀ ⦃s : Set α⦄, s ∈ carrier → sᶜ ∈ carrier)
    (hinter : ∀ ⦃s t : Set α⦄, s ∈ carrier → t ∈ carrier → s ∩ t ∈ carrier) :
    BooleanPoset carrier :=
  have hunion : ∀ ⦃s t : Set α⦄, s ∈ carrier → t ∈ carrier → s ∪ t ∈ carrier := by
    intro s t hs ht
    simpa only [Set.compl_inter, compl_compl] using hcompl (hinter (hcompl hs) (hcompl ht))
  ofSubsetFamily carrier huniv hcompl fun x y z hx hy hz ↦ by
    ext w
    simp only [Set.mem_sep_iff]
    refine and_congr_right fun _ ↦ ?_
    have hlhs : ((∀ u ∈ carrier, x ∪ y ⊆ u → w ⊆ u) ∧ w ⊆ z) ↔ w ⊆ (x ∪ y) ∩ z := by
      refine ⟨fun ⟨h, hwz⟩ ↦ Set.subset_inter (h (x ∪ y) (hunion hx hy) Set.Subset.rfl) hwz,
        fun hw ↦ ⟨fun u _ hu ↦ hw.trans (Set.inter_subset_left.trans hu),
          hw.trans Set.inter_subset_right⟩⟩
    have hinner : ∀ u ∈ carrier,
        (∀ t ∈ carrier, (t ⊆ x ∧ t ⊆ z) ∨ (t ⊆ y ∧ t ⊆ z) → t ⊆ u) ↔
          (x ∩ z) ∪ (y ∩ z) ⊆ u := by
      intro u _
      refine ⟨fun h ↦ Set.union_subset
        (h (x ∩ z) (hinter hx hz) (Or.inl ⟨Set.inter_subset_left, Set.inter_subset_right⟩))
        (h (y ∩ z) (hinter hy hz) (Or.inr ⟨Set.inter_subset_left, Set.inter_subset_right⟩)),
        fun hu t _ ht ↦ ?_⟩
      rcases ht with ⟨htx, htz⟩ | ⟨hty, htz⟩
      · exact (Set.subset_inter htx htz).trans (Set.subset_union_left.trans hu)
      · exact (Set.subset_inter hty htz).trans (Set.subset_union_right.trans hu)
    have hrhs : (∀ u ∈ carrier,
        (∀ t ∈ carrier, (t ⊆ x ∧ t ⊆ z) ∨ (t ⊆ y ∧ t ⊆ z) → t ⊆ u) → w ⊆ u) ↔
        w ⊆ (x ∩ z) ∪ (y ∩ z) := by
      calc (∀ u ∈ carrier,
            (∀ t ∈ carrier, (t ⊆ x ∧ t ⊆ z) ∨ (t ⊆ y ∧ t ⊆ z) → t ⊆ u) → w ⊆ u)
        _ ↔ ∀ u ∈ carrier, (x ∩ z) ∪ (y ∩ z) ⊆ u → w ⊆ u :=
            forall₂_congr fun u hu ↦ imp_congr_left (hinner u hu)
        _ ↔ w ⊆ (x ∩ z) ∪ (y ∩ z) :=
            ⟨fun h ↦ h ((x ∩ z) ∪ (y ∩ z)) (hunion (hinter hx hz) (hinter hy hz)) Set.Subset.rfl,
              fun hw u _ hu ↦ hw.trans hu⟩
    rw [hlhs, hrhs, Set.union_inter_distrib_right]

end SubsetFamilies

end BooleanPoset

end PaperLib
