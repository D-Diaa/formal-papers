module

public import PaperLib.Combinatorics.Enumerative.BirationalRowmotion.Basic

import Mathlib.Order.Interval.Finset.Nat

/-!
# Semiring Questions and Subposet Periodicity Conjectures in Birational Rowmotion

This module formalizes the open semiring questions and triangle/trapezoid periodicity
conjectures for noncommutative birational rowmotion formulated by Grinberg and Roby (2023),
*Birational rowmotion on a rectangle over a noncommutative ring* (generalizing commutative
results of Grinberg and Roby (2015) and building on order-ideal trapezoid results of Dao,
Wellman, Yost-Wolff, and Zhang (2022)), proved under standard Lean axioms:

1. Subposet carriers on `Fin p × Fin p` (zero-based coordinates `(i₀, k₀)` corresponding to
   1-based `(i, k) = (i₀ + 1, k₀ + 1)`): the triangles
   `PaperLib.Combinatorics.BirationalRowmotion.DeltaTriangle` ($\Delta(p)$),
   `PaperLib.Combinatorics.BirationalRowmotion.NablaTriangle` ($\nabla(p)$),
   `PaperLib.Combinatorics.BirationalRowmotion.RightHalfTriangle` ($\mathrm{Tria}(p)$), and the
   trapezoids `PaperLib.Combinatorics.BirationalRowmotion.TrapezoidPoset`, together with their
   `PartialOrder`, `Fintype`, `DecidableEq` instances, transpositions, and 1-based `OrderIso`
   equivalences into `Set.Icc (1 : ℕ) p`.
2. Open questions and conjectures
   (`PaperLib.Combinatorics.BirationalRowmotion.SemiringRectReciprocityQuestionFor`,
   `PaperLib.Combinatorics.BirationalRowmotion.SemiringRectReciprocityQuestion`,
   `PaperLib.Combinatorics.BirationalRowmotion.SemiringRectPeriodicityQuestionFor`,
   `PaperLib.Combinatorics.BirationalRowmotion.SemiringRectPeriodicityQuestion`,
   `PaperLib.Combinatorics.BirationalRowmotion.SemiringRectPeriodicityAndReciprocityQuestion`,
   `PaperLib.Combinatorics.BirationalRowmotion.DeltaTrianglePeriodicityConjectureAt`,
   `PaperLib.Combinatorics.BirationalRowmotion.DeltaTrianglePeriodicityConjecture`,
   `PaperLib.Combinatorics.BirationalRowmotion.NablaTrianglePeriodicityConjectureAt`,
   `PaperLib.Combinatorics.BirationalRowmotion.NablaTrianglePeriodicityConjecture`,
   `PaperLib.Combinatorics.BirationalRowmotion.RightHalfTrianglePeriodicityConjectureAt`,
   `PaperLib.Combinatorics.BirationalRowmotion.RightHalfTrianglePeriodicityConjecture`,
   `PaperLib.Combinatorics.BirationalRowmotion.TrapezoidPeriodicityConjectureAt`,
   `PaperLib.Combinatorics.BirationalRowmotion.TrapezoidPeriodicityConjecture`), together with the
   unconditional reduction `semiringRectReciprocityQuestionFor_implies_periodicity` over any
   associative unital semiring.
3. Unconditional period-`2` formula
   `PaperLib.Combinatorics.BirationalRowmotion.piterate_rowmotion_two_of_unique` for any poset
   with a unique element over any semiring, yielding the minimal base cases
   `PaperLib.Combinatorics.BirationalRowmotion.semiringRectPeriodicityAt_one_one`,
   `PaperLib.Combinatorics.BirationalRowmotion.deltaTrianglePeriodicityAt_two`,
   `PaperLib.Combinatorics.BirationalRowmotion.nablaTrianglePeriodicityAt_two`,
   `PaperLib.Combinatorics.BirationalRowmotion.rightHalfTrianglePeriodicityAt_one`, and
   `PaperLib.Combinatorics.BirationalRowmotion.trapezoidPeriodicityAt_two_two` under standard
   Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.BirationalRowmotion.DeltaTriangle`,
  `PaperLib.Combinatorics.BirationalRowmotion.NablaTriangle`,
  `PaperLib.Combinatorics.BirationalRowmotion.RightHalfTriangle`,
  `PaperLib.Combinatorics.BirationalRowmotion.TrapezoidPoset`: triangle and trapezoid subposets
  of `Fin p × Fin p`, with `PartialOrder`, `Fintype`, `DecidableEq`, `.val` / `@[ext]` API,
  `PaperLib.Combinatorics.BirationalRowmotion.deltaTranspose`,
  `PaperLib.Combinatorics.BirationalRowmotion.nablaTranspose`,
  `PaperLib.Combinatorics.BirationalRowmotion.rightHalfTriangleOrderIsoLowerHalf`, and `1`-based
  `OrderIso` bridges.
- `PaperLib.Combinatorics.BirationalRowmotion.SemiringRectReciprocityQuestionFor`,
  `PaperLib.Combinatorics.BirationalRowmotion.SemiringRectReciprocityQuestion`,
  `PaperLib.Combinatorics.BirationalRowmotion.SemiringRectPeriodicityQuestionFor`,
  `PaperLib.Combinatorics.BirationalRowmotion.SemiringRectPeriodicityQuestion`,
  `PaperLib.Combinatorics.BirationalRowmotion.SemiringRectPeriodicityAndReciprocityQuestion`:
  open semiring rectangle reciprocity and twisted-periodicity questions.
- `PaperLib.Combinatorics.BirationalRowmotion.DeltaTrianglePeriodicityConjectureAt`,
  `PaperLib.Combinatorics.BirationalRowmotion.DeltaTrianglePeriodicityConjecture`,
  `PaperLib.Combinatorics.BirationalRowmotion.NablaTrianglePeriodicityConjectureAt`,
  `PaperLib.Combinatorics.BirationalRowmotion.NablaTrianglePeriodicityConjecture`,
  `PaperLib.Combinatorics.BirationalRowmotion.RightHalfTrianglePeriodicityConjectureAt`,
  `PaperLib.Combinatorics.BirationalRowmotion.RightHalfTrianglePeriodicityConjecture`,
  `PaperLib.Combinatorics.BirationalRowmotion.TrapezoidPeriodicityConjectureAt`,
  `PaperLib.Combinatorics.BirationalRowmotion.TrapezoidPeriodicityConjecture`: open ring
  periodicity conjectures on triangles and trapezoids.

## Main results

- `PaperLib.Combinatorics.BirationalRowmotion.isEmpty_deltaTriangle_one`,
  `PaperLib.Combinatorics.BirationalRowmotion.isEmpty_nablaTriangle_one`,
  `PaperLib.Combinatorics.BirationalRowmotion.nonempty_deltaTriangle`,
  `PaperLib.Combinatorics.BirationalRowmotion.nonempty_nablaTriangle`,
  `PaperLib.Combinatorics.BirationalRowmotion.nonempty_rightHalfTriangle`,
  `PaperLib.Combinatorics.BirationalRowmotion.nonempty_trapezoidPoset`: emptiness and
  nonemptiness characterizations for the triangle and trapezoid subposets.
- In `PaperLib.Combinatorics.BirationalRowmotion`:
  `semiringRectReciprocityQuestionFor_implies_periodicity`,
  `semiringRectReciprocityQuestion_implies_periodicity`,
  `semiringRectPeriodicityAndReciprocityQuestion_iff_reciprocity`:
  unconditional reciprocity-to-periodicity reductions over arbitrary associative unital semirings.
- `PaperLib.Combinatorics.BirationalRowmotion.piterate_rowmotion_two_of_unique`,
  `PaperLib.Combinatorics.BirationalRowmotion.piterate_rowmotion_two_const_one_of_unique`,
  `PaperLib.Combinatorics.BirationalRowmotion.semiringRectReciprocityAt_one_one`,
  `PaperLib.Combinatorics.BirationalRowmotion.semiringRectPeriodicityAt_one_one`,
  `PaperLib.Combinatorics.BirationalRowmotion.deltaTrianglePeriodicityAt_two`,
  `PaperLib.Combinatorics.BirationalRowmotion.nablaTrianglePeriodicityAt_two`,
  `PaperLib.Combinatorics.BirationalRowmotion.rightHalfTrianglePeriodicityAt_one`,
  `PaperLib.Combinatorics.BirationalRowmotion.trapezoidPeriodicityAt_two_two`: unconditional
  unique-element periodicity formula and minimal base cases.

## References

- D. Grinberg and T. Roby, *Birational rowmotion on a rectangle over a noncommutative ring*,
  *Combinatorial Theory* **3** (2023), no. 3, DOI `10.5070/c63362790`.
- D. Grinberg and T. Roby, *Iterative properties of birational rowmotion II: rectangles and
  triangles*, *Electron. J. Combin.* **22** (2015), no. 3, #P3.40, DOI `10.37236/4335`.
- Q. V. Dao, J. Wellman, C. Yost-Wolff, and S. W. Zhang, *Rowmotion orbits of trapezoid posets*,
  *Electron. J. Combin.* **29** (2022), no. 2, #P2.29, DOI `10.37236/9769`.
-/

public section

namespace PaperLib.Combinatorics.BirationalRowmotion

/-! ### Section 1: Triangle and trapezoid subposets -/

section Subposets

/-- The $\Delta$-triangle subposet $\Delta(p) = \{(i, k) \in [p] \times [p] \mid i + k > p + 1\}$,
encoded in zero-based coordinates `val : Fin p × Fin p` by `p ≤ val.1.1 + val.2.1`. -/
@[ext]
structure DeltaTriangle (p : ℕ) where
  /-- The underlying zero-based coordinate pair `(i₀, k₀) ∈ Fin p × Fin p`. -/
  val : Fin p × Fin p
  /-- The defining diagonal bound `p ≤ i₀ + k₀`. -/
  mem : p ≤ val.1.1 + val.2.1

namespace DeltaTriangle

/-- Injectivity of the inclusion `DeltaTriangle p → Fin p × Fin p`. -/
theorem val_injective (p : ℕ) :
    Function.Injective (DeltaTriangle.val : DeltaTriangle p → Fin p × Fin p) :=
  fun _ _ h ↦ DeltaTriangle.ext h

instance instPartialOrder (p : ℕ) : PartialOrder (DeltaTriangle p) :=
  PartialOrder.lift DeltaTriangle.val (val_injective p)

instance instDecidableEq (p : ℕ) : DecidableEq (DeltaTriangle p) := fun a b ↦
  decidable_of_iff (a.val = b.val) DeltaTriangle.ext_iff.symm

instance instFintype (p : ℕ) : Fintype (DeltaTriangle p) :=
  Fintype.ofEquiv {x : Fin p × Fin p // p ≤ x.1.1 + x.2.1}
    ⟨fun x ↦ ⟨x.val, x.2⟩, fun x ↦ ⟨x.val, x.mem⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Order characterization in `DeltaTriangle p` via underlying coordinate pairs. -/
theorem le_iff {p : ℕ} {a b : DeltaTriangle p} : a ≤ b ↔ a.val ≤ b.val :=
  Iff.rfl

/-- Strict order characterization in `DeltaTriangle p` via underlying coordinate pairs. -/
theorem lt_iff {p : ℕ} {a b : DeltaTriangle p} : a < b ↔ a.val < b.val :=
  Iff.rfl

/-- Coordinatewise inequality characterization in `DeltaTriangle p`. -/
theorem mem_cond {p : ℕ} (x : DeltaTriangle p) : p ≤ x.val.1.1 + x.val.2.1 :=
  x.mem

end DeltaTriangle

/-- The $\nabla$-triangle subposet $\nabla(p) = \{(i, k) \in [p] \times [p] \mid i + k < p + 1\}$,
encoded in zero-based coordinates `val : Fin p × Fin p` by `val.1.1 + val.2.1 + 1 < p`. -/
@[ext]
structure NablaTriangle (p : ℕ) where
  /-- The underlying zero-based coordinate pair `(i₀, k₀) ∈ Fin p × Fin p`. -/
  val : Fin p × Fin p
  /-- The defining diagonal bound `i₀ + k₀ + 1 < p`. -/
  mem : val.1.1 + val.2.1 + 1 < p

namespace NablaTriangle

/-- Injectivity of the inclusion `NablaTriangle p → Fin p × Fin p`. -/
theorem val_injective (p : ℕ) :
    Function.Injective (NablaTriangle.val : NablaTriangle p → Fin p × Fin p) :=
  fun _ _ h ↦ NablaTriangle.ext h

instance instPartialOrder (p : ℕ) : PartialOrder (NablaTriangle p) :=
  PartialOrder.lift NablaTriangle.val (val_injective p)

instance instDecidableEq (p : ℕ) : DecidableEq (NablaTriangle p) := fun a b ↦
  decidable_of_iff (a.val = b.val) NablaTriangle.ext_iff.symm

instance instFintype (p : ℕ) : Fintype (NablaTriangle p) :=
  Fintype.ofEquiv {x : Fin p × Fin p // x.1.1 + x.2.1 + 1 < p}
    ⟨fun x ↦ ⟨x.val, x.2⟩, fun x ↦ ⟨x.val, x.mem⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Order characterization in `NablaTriangle p` via underlying coordinate pairs. -/
theorem le_iff {p : ℕ} {a b : NablaTriangle p} : a ≤ b ↔ a.val ≤ b.val :=
  Iff.rfl

/-- Strict order characterization in `NablaTriangle p` via underlying coordinate pairs. -/
theorem lt_iff {p : ℕ} {a b : NablaTriangle p} : a < b ↔ a.val < b.val :=
  Iff.rfl

/-- Defining sum bound in `NablaTriangle p`. -/
theorem mem_cond {p : ℕ} (x : NablaTriangle p) : x.val.1.1 + x.val.2.1 + 1 < p :=
  x.mem

end NablaTriangle

/-- The "right half" triangle subposet
$\mathrm{Tria}(p) = \{(i, k) \in [p] \times [p] \mid i \le k\}$,
encoded in zero-based coordinates `val : Fin p × Fin p` by `val.1.1 ≤ val.2.1`. -/
@[ext]
structure RightHalfTriangle (p : ℕ) where
  /-- The underlying zero-based coordinate pair `(i₀, k₀) ∈ Fin p × Fin p`. -/
  val : Fin p × Fin p
  /-- The defining upper-triangular inequality `i₀ ≤ k₀`. -/
  mem : val.1.1 ≤ val.2.1

namespace RightHalfTriangle

/-- Injectivity of the inclusion `RightHalfTriangle p → Fin p × Fin p`. -/
theorem val_injective (p : ℕ) :
    Function.Injective (RightHalfTriangle.val : RightHalfTriangle p → Fin p × Fin p) :=
  fun _ _ h ↦ RightHalfTriangle.ext h

instance instPartialOrder (p : ℕ) : PartialOrder (RightHalfTriangle p) :=
  PartialOrder.lift RightHalfTriangle.val (val_injective p)

instance instDecidableEq (p : ℕ) : DecidableEq (RightHalfTriangle p) := fun a b ↦
  decidable_of_iff (a.val = b.val) RightHalfTriangle.ext_iff.symm

instance instFintype (p : ℕ) : Fintype (RightHalfTriangle p) :=
  Fintype.ofEquiv {x : Fin p × Fin p // x.1.1 ≤ x.2.1}
    ⟨fun x ↦ ⟨x.val, x.2⟩, fun x ↦ ⟨x.val, x.mem⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Order characterization in `RightHalfTriangle p` via underlying coordinate pairs. -/
theorem le_iff {p : ℕ} {a b : RightHalfTriangle p} : a ≤ b ↔ a.val ≤ b.val :=
  Iff.rfl

/-- Strict order characterization in `RightHalfTriangle p` via underlying coordinate pairs. -/
theorem lt_iff {p : ℕ} {a b : RightHalfTriangle p} : a < b ↔ a.val < b.val :=
  Iff.rfl

/-- Defining coordinate inequality in `RightHalfTriangle p`. -/
theorem mem_cond {p : ℕ} (x : RightHalfTriangle p) : x.val.1.1 ≤ x.val.2.1 :=
  x.mem

end RightHalfTriangle

/-- The trapezoid subposet
$\{(i, k) \in [p] \times [p] \mid i + k > p + 1 \land i \le k \land k \ge s\}$,
encoded in zero-based coordinates `val : Fin p × Fin p` by
`p ≤ val.1.1 + val.2.1 ∧ val.1.1 ≤ val.2.1 ∧ s ≤ val.2.1 + 1`. -/
@[ext]
structure TrapezoidPoset (p s : ℕ) where
  /-- The underlying zero-based coordinate pair `(i₀, k₀) ∈ Fin p × Fin p`. -/
  val : Fin p × Fin p
  /-- The defining trapezoid inequalities `p ≤ i₀ + k₀`, `i₀ ≤ k₀`, and `s ≤ k₀ + 1`. -/
  mem : p ≤ val.1.1 + val.2.1 ∧ val.1.1 ≤ val.2.1 ∧ s ≤ val.2.1 + 1

namespace TrapezoidPoset

/-- Injectivity of the inclusion `TrapezoidPoset p s → Fin p × Fin p`. -/
theorem val_injective (p s : ℕ) :
    Function.Injective (TrapezoidPoset.val : TrapezoidPoset p s → Fin p × Fin p) :=
  fun _ _ h ↦ TrapezoidPoset.ext h

instance instPartialOrder (p s : ℕ) : PartialOrder (TrapezoidPoset p s) :=
  PartialOrder.lift TrapezoidPoset.val (val_injective p s)

instance instDecidableEq (p s : ℕ) : DecidableEq (TrapezoidPoset p s) := fun a b ↦
  decidable_of_iff (a.val = b.val) TrapezoidPoset.ext_iff.symm

instance instFintype (p s : ℕ) : Fintype (TrapezoidPoset p s) :=
  Fintype.ofEquiv {x : Fin p × Fin p // p ≤ x.1.1 + x.2.1 ∧ x.1.1 ≤ x.2.1 ∧ s ≤ x.2.1 + 1}
    ⟨fun x ↦ ⟨x.val, x.2⟩, fun x ↦ ⟨x.val, x.mem⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Order characterization in `TrapezoidPoset p s` via underlying coordinate pairs. -/
theorem le_iff {p s : ℕ} {a b : TrapezoidPoset p s} : a ≤ b ↔ a.val ≤ b.val :=
  Iff.rfl

/-- Strict order characterization in `TrapezoidPoset p s` via underlying coordinate pairs. -/
theorem lt_iff {p s : ℕ} {a b : TrapezoidPoset p s} : a < b ↔ a.val < b.val :=
  Iff.rfl

/-- Defining coordinate inequalities in `TrapezoidPoset p s`. -/
theorem mem_cond {p s : ℕ} (x : TrapezoidPoset p s) :
    p ≤ x.val.1.1 + x.val.2.1 ∧ x.val.1.1 ≤ x.val.2.1 ∧ s ≤ x.val.2.1 + 1 :=
  x.mem

end TrapezoidPoset

/-- `DeltaTriangle 1` is empty, matching $\Delta(1) = \varnothing$. -/
theorem isEmpty_deltaTriangle_one : IsEmpty (DeltaTriangle 1) :=
  ⟨fun x ↦ by have := x.mem; omega⟩

/-- `NablaTriangle 1` is empty, matching $\nabla(1) = \varnothing$. -/
theorem isEmpty_nablaTriangle_one : IsEmpty (NablaTriangle 1) :=
  ⟨fun x ↦ by have := x.mem; omega⟩

/-- `DeltaTriangle p` is nonempty whenever `2 ≤ p`. -/
theorem nonempty_deltaTriangle {p : ℕ} (hp : 2 ≤ p) : Nonempty (DeltaTriangle p) :=
  ⟨⟨(⟨p - 1, by omega⟩, ⟨p - 1, by omega⟩), by dsimp; omega⟩⟩

/-- `NablaTriangle p` is nonempty whenever `2 ≤ p`. -/
theorem nonempty_nablaTriangle {p : ℕ} (hp : 2 ≤ p) : Nonempty (NablaTriangle p) :=
  ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by dsimp; omega⟩⟩

/-- `RightHalfTriangle p` is nonempty whenever `1 ≤ p`. -/
theorem nonempty_rightHalfTriangle {p : ℕ} (hp : 1 ≤ p) : Nonempty (RightHalfTriangle p) :=
  ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by dsimp; omega⟩⟩

/-- `TrapezoidPoset p s` is nonempty whenever `1 < p` and `s ≤ p`. -/
theorem nonempty_trapezoidPoset {p s : ℕ} (hp : 1 < p) (hs : s ≤ p) :
    Nonempty (TrapezoidPoset p s) :=
  ⟨⟨(⟨p - 1, by omega⟩, ⟨p - 1, by omega⟩), by dsimp; omega⟩⟩

/-- `DeltaTriangle 2` has a single element, namely `(1, 1)` (corresponding to `(2, 2)`). -/
instance instUniqueDeltaTriangleTwo : Unique (DeltaTriangle 2) where
  default := ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), by dsimp; omega⟩
  uniq x := by
    have h1 := x.val.1.2
    have h2 := x.val.2.2
    have hx := x.mem
    apply DeltaTriangle.ext
    ext <;> dsimp <;> omega

/-- `NablaTriangle 2` has a single element, namely `(0, 0)` (corresponding to `(1, 1)`). -/
instance instUniqueNablaTriangleTwo : Unique (NablaTriangle 2) where
  default := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by dsimp; omega⟩
  uniq x := by
    have h1 := x.val.1.2
    have h2 := x.val.2.2
    have hx := x.mem
    apply NablaTriangle.ext
    ext <;> dsimp <;> omega

/-- `RightHalfTriangle 1` has a single element, namely `(0, 0)` (corresponding to `(1, 1)`). -/
instance instUniqueRightHalfTriangleOne : Unique (RightHalfTriangle 1) where
  default := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by dsimp; omega⟩
  uniq x := by
    apply RightHalfTriangle.ext
    ext <;> dsimp <;> omega

/-- `TrapezoidPoset 2 2` has a single element, namely `(1, 1)` (corresponding to `(2, 2)`). -/
instance instUniqueTrapezoidPosetTwoTwo : Unique (TrapezoidPoset 2 2) where
  default := ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), by dsimp; omega⟩
  uniq x := by
    have _h1 := x.val.1.2
    have h2 := x.val.2.2
    have hx := x.mem
    apply TrapezoidPoset.ext
    ext <;> dsimp <;> omega

/-- Coordinate transposition `(i, k) ↦ (k, i)` on `DeltaTriangle p` as an order automorphism. -/
def deltaTranspose (p : ℕ) : DeltaTriangle p ≃o DeltaTriangle p where
  toFun x := ⟨x.val.swap, by change p ≤ x.val.2.1 + x.val.1.1; have := x.mem; omega⟩
  invFun x := ⟨x.val.swap, by change p ≤ x.val.2.1 + x.val.1.1; have := x.mem; omega⟩
  left_inv x := DeltaTriangle.ext (Prod.swap_swap x.val)
  right_inv x := DeltaTriangle.ext (Prod.swap_swap x.val)
  map_rel_iff' {a b} := by
    change a.val.swap ≤ b.val.swap ↔ a.val ≤ b.val
    simp only [Prod.le_def, Prod.fst_swap, Prod.snd_swap]
    exact and_comm

@[simp, grind =]
lemma deltaTranspose_apply_val (p : ℕ) (x : DeltaTriangle p) :
    (deltaTranspose p x).val = x.val.swap := by
  rfl

@[simp, grind =]
lemma deltaTranspose_symm (p : ℕ) : (deltaTranspose p).symm = deltaTranspose p := by
  rfl

/-- Coordinate transposition `(i, k) ↦ (k, i)` on `NablaTriangle p` as an order automorphism. -/
def nablaTranspose (p : ℕ) : NablaTriangle p ≃o NablaTriangle p where
  toFun x := ⟨x.val.swap, by change x.val.2.1 + x.val.1.1 + 1 < p; have := x.mem; omega⟩
  invFun x := ⟨x.val.swap, by change x.val.2.1 + x.val.1.1 + 1 < p; have := x.mem; omega⟩
  left_inv x := NablaTriangle.ext (Prod.swap_swap x.val)
  right_inv x := NablaTriangle.ext (Prod.swap_swap x.val)
  map_rel_iff' {a b} := by
    change a.val.swap ≤ b.val.swap ↔ a.val ≤ b.val
    simp only [Prod.le_def, Prod.fst_swap, Prod.snd_swap]
    exact and_comm

@[simp, grind =]
lemma nablaTranspose_apply_val (p : ℕ) (x : NablaTriangle p) :
    (nablaTranspose p x).val = x.val.swap := by
  rfl

@[simp, grind =]
lemma nablaTranspose_symm (p : ℕ) : (nablaTranspose p).symm = nablaTranspose p := by
  rfl

/-- Order isomorphism between `RightHalfTriangle p` (`i ≤ k`) and the lower-half triangle
`{x : Fin p × Fin p // x.2.1 ≤ x.1.1}` (`i ≥ k`) given by coordinate swap. -/
def rightHalfTriangleOrderIsoLowerHalf (p : ℕ) :
    RightHalfTriangle p ≃o {x : Fin p × Fin p // x.2.1 ≤ x.1.1} where
  toFun x := ⟨x.val.swap, x.mem⟩
  invFun x := ⟨x.val.swap, x.2⟩
  left_inv x := RightHalfTriangle.ext (Prod.swap_swap x.val)
  right_inv x := Subtype.ext (Prod.swap_swap x.val)
  map_rel_iff' {a b} := by
    change a.val.swap ≤ b.val.swap ↔ a.val ≤ b.val
    simp only [Prod.le_def, Prod.fst_swap, Prod.snd_swap]
    exact and_comm

@[simp, grind =]
lemma rightHalfTriangleOrderIsoLowerHalf_apply_val (p : ℕ) (x : RightHalfTriangle p) :
    (rightHalfTriangleOrderIsoLowerHalf p x).val = x.val.swap := by
  rfl

@[simp, grind =]
lemma rightHalfTriangleOrderIsoLowerHalf_symm_apply_val (p : ℕ)
    (x : {x : Fin p × Fin p // x.2.1 ≤ x.1.1}) :
    ((rightHalfTriangleOrderIsoLowerHalf p).symm x).val = x.val.swap := by
  rfl

/-- Order isomorphism identifying zero-based `DeltaTriangle p` with the 1-based subposet
`{x : Set.Icc (1 : ℕ) p × Set.Icc (1 : ℕ) p // p + 1 < x.1.1 + x.2.1}`. -/
def deltaTriangleOrderIsoOneBased (p : ℕ) :
    DeltaTriangle p ≃o
      {x : Set.Icc (1 : ℕ) p × Set.Icc (1 : ℕ) p // p + 1 < x.1.1 + x.2.1} where
  toFun x :=
    ⟨(⟨x.val.1.1 + 1, ⟨Nat.succ_pos _, x.val.1.2⟩⟩,
      ⟨x.val.2.1 + 1, ⟨Nat.succ_pos _, x.val.2.2⟩⟩),
      by change p + 1 < (x.val.1.1 + 1) + (x.val.2.1 + 1); have := x.mem; omega⟩
  invFun y :=
    ⟨(⟨y.val.1.1 - 1, by have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2; omega⟩,
      ⟨y.val.2.1 - 1, by have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2; omega⟩),
      by
        change p ≤ (y.val.1.1 - 1) + (y.val.2.1 - 1)
        have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2
        have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2
        have _hp := y.2
        omega⟩
  left_inv x := by
    apply DeltaTriangle.ext
    ext <;> dsimp
  right_inv y := by
    have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2
    have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2
    ext <;> dsimp <;> omega
  map_rel_iff' {a b} := by
    change (a.val.1.1 + 1 ≤ b.val.1.1 + 1 ∧ a.val.2.1 + 1 ≤ b.val.2.1 + 1) ↔ a.val ≤ b.val
    rw [Prod.le_def, Fin.le_def, Fin.le_def]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

@[simp, grind =]
lemma deltaTriangleOrderIsoOneBased_apply_val (p : ℕ) (x : DeltaTriangle p) :
    ((deltaTriangleOrderIsoOneBased p x).val.1.1, (deltaTriangleOrderIsoOneBased p x).val.2.1) =
      (x.val.1.1 + 1, x.val.2.1 + 1) := by
  rfl

/-- Order isomorphism identifying zero-based `NablaTriangle p` with the 1-based subposet
`{x : Set.Icc (1 : ℕ) p × Set.Icc (1 : ℕ) p // x.1.1 + x.2.1 < p + 1}`. -/
def nablaTriangleOrderIsoOneBased (p : ℕ) :
    NablaTriangle p ≃o
      {x : Set.Icc (1 : ℕ) p × Set.Icc (1 : ℕ) p // x.1.1 + x.2.1 < p + 1} where
  toFun x :=
    ⟨(⟨x.val.1.1 + 1, ⟨Nat.succ_pos _, x.val.1.2⟩⟩,
      ⟨x.val.2.1 + 1, ⟨Nat.succ_pos _, x.val.2.2⟩⟩),
      by change (x.val.1.1 + 1) + (x.val.2.1 + 1) < p + 1; have := x.mem; omega⟩
  invFun y :=
    ⟨(⟨y.val.1.1 - 1, by have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2; omega⟩,
      ⟨y.val.2.1 - 1, by have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2; omega⟩),
      by
        change (y.val.1.1 - 1) + (y.val.2.1 - 1) + 1 < p
        have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2
        have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2
        have _hp := y.2
        omega⟩
  left_inv x := by
    apply NablaTriangle.ext
    ext <;> dsimp
  right_inv y := by
    have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2
    have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2
    ext <;> dsimp <;> omega
  map_rel_iff' {a b} := by
    change (a.val.1.1 + 1 ≤ b.val.1.1 + 1 ∧ a.val.2.1 + 1 ≤ b.val.2.1 + 1) ↔ a.val ≤ b.val
    rw [Prod.le_def, Fin.le_def, Fin.le_def]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

@[simp, grind =]
lemma nablaTriangleOrderIsoOneBased_apply_val (p : ℕ) (x : NablaTriangle p) :
    ((nablaTriangleOrderIsoOneBased p x).val.1.1, (nablaTriangleOrderIsoOneBased p x).val.2.1) =
      (x.val.1.1 + 1, x.val.2.1 + 1) := by
  rfl

/-- Order isomorphism identifying zero-based `RightHalfTriangle p` with the 1-based subposet
`{x : Set.Icc (1 : ℕ) p × Set.Icc (1 : ℕ) p // x.1.1 ≤ x.2.1}`. -/
def rightHalfTriangleOrderIsoOneBased (p : ℕ) :
    RightHalfTriangle p ≃o
      {x : Set.Icc (1 : ℕ) p × Set.Icc (1 : ℕ) p // x.1.1 ≤ x.2.1} where
  toFun x :=
    ⟨(⟨x.val.1.1 + 1, ⟨Nat.succ_pos _, x.val.1.2⟩⟩,
      ⟨x.val.2.1 + 1, ⟨Nat.succ_pos _, x.val.2.2⟩⟩),
      by change x.val.1.1 + 1 ≤ x.val.2.1 + 1; have := x.mem; omega⟩
  invFun y :=
    ⟨(⟨y.val.1.1 - 1, by have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2; omega⟩,
      ⟨y.val.2.1 - 1, by have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2; omega⟩),
      by
        change y.val.1.1 - 1 ≤ y.val.2.1 - 1
        have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2
        have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2
        have _hp := y.2
        omega⟩
  left_inv x := by
    apply RightHalfTriangle.ext
    ext <;> dsimp
  right_inv y := by
    have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2
    have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2
    ext <;> dsimp <;> omega
  map_rel_iff' {a b} := by
    change (a.val.1.1 + 1 ≤ b.val.1.1 + 1 ∧ a.val.2.1 + 1 ≤ b.val.2.1 + 1) ↔ a.val ≤ b.val
    rw [Prod.le_def, Fin.le_def, Fin.le_def]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

@[simp, grind =]
lemma rightHalfTriangleOrderIsoOneBased_apply_val (p : ℕ) (x : RightHalfTriangle p) :
    ((rightHalfTriangleOrderIsoOneBased p x).val.1.1,
      (rightHalfTriangleOrderIsoOneBased p x).val.2.1) = (x.val.1.1 + 1, x.val.2.1 + 1) := by
  rfl

/-- Order isomorphism identifying zero-based `TrapezoidPoset p s` with the 1-based subposet
`{x : Set.Icc (1 : ℕ) p × Set.Icc (1 : ℕ) p //`
`p + 1 < x.1.1 + x.2.1 ∧ x.1.1 ≤ x.2.1 ∧ s ≤ x.2.1}`. -/
def trapezoidPosetOrderIsoOneBased (p s : ℕ) :
    TrapezoidPoset p s ≃o
      {x : Set.Icc (1 : ℕ) p × Set.Icc (1 : ℕ) p //
        p + 1 < x.1.1 + x.2.1 ∧ x.1.1 ≤ x.2.1 ∧ s ≤ x.2.1} where
  toFun x :=
    ⟨(⟨x.val.1.1 + 1, ⟨Nat.succ_pos _, x.val.1.2⟩⟩,
      ⟨x.val.2.1 + 1, ⟨Nat.succ_pos _, x.val.2.2⟩⟩),
      by
        change p + 1 < (x.val.1.1 + 1) + (x.val.2.1 + 1) ∧
          x.val.1.1 + 1 ≤ x.val.2.1 + 1 ∧ s ≤ x.val.2.1 + 1
        have := x.mem
        omega⟩
  invFun y :=
    ⟨(⟨y.val.1.1 - 1, by have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2; omega⟩,
      ⟨y.val.2.1 - 1, by have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2; omega⟩),
      by
        change p ≤ (y.val.1.1 - 1) + (y.val.2.1 - 1) ∧
          y.val.1.1 - 1 ≤ y.val.2.1 - 1 ∧ s ≤ (y.val.2.1 - 1) + 1
        have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2
        have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2
        have _hp := y.2
        omega⟩
  left_inv x := by
    apply TrapezoidPoset.ext
    ext <;> dsimp
  right_inv y := by
    have h1 : 1 ≤ y.val.1.1 ∧ y.val.1.1 ≤ p := y.val.1.2
    have h2 : 1 ≤ y.val.2.1 ∧ y.val.2.1 ≤ p := y.val.2.2
    ext <;> dsimp <;> omega
  map_rel_iff' {a b} := by
    change (a.val.1.1 + 1 ≤ b.val.1.1 + 1 ∧ a.val.2.1 + 1 ≤ b.val.2.1 + 1) ↔ a.val ≤ b.val
    rw [Prod.le_def, Fin.le_def, Fin.le_def]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

@[simp, grind =]
lemma trapezoidPosetOrderIsoOneBased_apply_val (p s : ℕ) (x : TrapezoidPoset p s) :
    ((trapezoidPosetOrderIsoOneBased p s x).val.1.1,
      (trapezoidPosetOrderIsoOneBased p s x).val.2.1) = (x.val.1.1 + 1, x.val.2.1 + 1) := by
  rfl

end Subposets

/-! ### Section 2: Open semiring questions and triangle/trapezoid periodicity conjectures -/

section Conjectures

universe u

/-- Open rectangle reciprocity question for `[p] × [q]` over an associative unital semiring `K`:
for `0 < p`, `0 < q`, `R^l f = some g`, and `x = (i₀, k₀) : Fin p × Fin q` with
`i₀ + k₀ + 1 ≤ l`, the label `g x` equals `f ⊥ * (g' (i₀.rev, k₀.rev))⁻¹ * f ⊤` where
`g' = R^(l - (i₀ + k₀ + 1)) f`. -/
@[expose] def SemiringRectReciprocityQuestionFor (p q : ℕ) (K : Type u) [Semiring K] : Prop :=
  0 < p → 0 < q →
    ∀ (f g : WithBotTop (Fin p × Fin q) → K) (l : ℕ),
      piterate rowmotion l f = some g →
      ∀ (x : Fin p × Fin q), x.1.1 + x.2.1 + 1 ≤ l →
        ∀ (g' : WithBotTop (Fin p × Fin q) → K),
          piterate rowmotion (l - (x.1.1 + x.2.1 + 1)) f = some g' →
          ∃ h_u : IsUnit (g' ((x.1.rev, x.2.rev) : WithBotTop (Fin p × Fin q))),
            g (x : WithBotTop (Fin p × Fin q)) = f ⊥ * invOfIsUnit h_u * f ⊤

/-- Definitional unfolding of `SemiringRectReciprocityQuestionFor`. -/
lemma semiringRectReciprocityQuestionFor_def (p q : ℕ) (K : Type u) [Semiring K] :
    SemiringRectReciprocityQuestionFor p q K =
      (0 < p → 0 < q →
        ∀ (f g : WithBotTop (Fin p × Fin q) → K) (l : ℕ),
          piterate rowmotion l f = some g →
          ∀ (x : Fin p × Fin q), x.1.1 + x.2.1 + 1 ≤ l →
            ∀ (g' : WithBotTop (Fin p × Fin q) → K),
              piterate rowmotion (l - (x.1.1 + x.2.1 + 1)) f = some g' →
              ∃ h_u : IsUnit (g' ((x.1.rev, x.2.rev) : WithBotTop (Fin p × Fin q))),
                g (x : WithBotTop (Fin p × Fin q)) = f ⊥ * invOfIsUnit h_u * f ⊤) := by
  rfl

/-- Logical equivalence unfolding `SemiringRectReciprocityQuestionFor`. -/
lemma semiringRectReciprocityQuestionFor_iff (p q : ℕ) (K : Type u) [Semiring K] :
    SemiringRectReciprocityQuestionFor p q K ↔
      (0 < p → 0 < q →
        ∀ (f g : WithBotTop (Fin p × Fin q) → K) (l : ℕ),
          piterate rowmotion l f = some g →
          ∀ (x : Fin p × Fin q), x.1.1 + x.2.1 + 1 ≤ l →
            ∀ (g' : WithBotTop (Fin p × Fin q) → K),
              piterate rowmotion (l - (x.1.1 + x.2.1 + 1)) f = some g' →
              ∃ h_u : IsUnit (g' ((x.1.rev, x.2.rev) : WithBotTop (Fin p × Fin q))),
                g (x : WithBotTop (Fin p × Fin q)) = f ⊥ * invOfIsUnit h_u * f ⊤) :=
  Iff.rfl

/-- Open question whether birational rowmotion reciprocity holds on every rectangle `[p] × [q]`
over every associative unital semiring `K : Type u` (Grinberg–Roby 2023). -/
@[expose] def SemiringRectReciprocityQuestion : Prop :=
  ∀ (K : Type u) [Semiring K] (p q : ℕ), 0 < p → 0 < q →
    SemiringRectReciprocityQuestionFor p q K

/-- Definitional unfolding of `SemiringRectReciprocityQuestion`. -/
lemma semiringRectReciprocityQuestion_def :
    SemiringRectReciprocityQuestion.{u} =
      (∀ (K : Type u) [Semiring K] (p q : ℕ), 0 < p → 0 < q →
        SemiringRectReciprocityQuestionFor p q K) := by
  rfl

/-- Logical equivalence unfolding `SemiringRectReciprocityQuestion`. -/
lemma semiringRectReciprocityQuestion_iff :
    SemiringRectReciprocityQuestion.{u} ↔
      ∀ (K : Type u) [Semiring K] (p q : ℕ), 0 < p → 0 < q →
        SemiringRectReciprocityQuestionFor p q K :=
  Iff.rfl

/-- Open rectangle twisted-periodicity question for `[p] × [q]` over an associative unital
semiring `K`: for `0 < p`, `0 < q`, if `R^(p + q) f = some g`, then `f ⊥` and `f ⊤` are units
and `g x = f ⊥ * (f ⊤)⁻¹ * f x * (f ⊥)⁻¹ * f ⊤` for all `x`. -/
@[expose] def SemiringRectPeriodicityQuestionFor (p q : ℕ) (K : Type u) [Semiring K] : Prop :=
  0 < p → 0 < q →
    ∀ (f g : WithBotTop (Fin p × Fin q) → K),
      piterate rowmotion (p + q) f = some g →
      ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
        ∀ x : WithBotTop (Fin p × Fin q),
          g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤

/-- Definitional unfolding of `SemiringRectPeriodicityQuestionFor`. -/
lemma semiringRectPeriodicityQuestionFor_def (p q : ℕ) (K : Type u) [Semiring K] :
    SemiringRectPeriodicityQuestionFor p q K =
      (0 < p → 0 < q →
        ∀ (f g : WithBotTop (Fin p × Fin q) → K),
          piterate rowmotion (p + q) f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (Fin p × Fin q),
              g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤) := by
  rfl

/-- Logical equivalence unfolding `SemiringRectPeriodicityQuestionFor`. -/
lemma semiringRectPeriodicityQuestionFor_iff (p q : ℕ) (K : Type u) [Semiring K] :
    SemiringRectPeriodicityQuestionFor p q K ↔
      (0 < p → 0 < q →
        ∀ (f g : WithBotTop (Fin p × Fin q) → K),
          piterate rowmotion (p + q) f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (Fin p × Fin q),
              g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤) :=
  Iff.rfl

/-- Open question whether twisted periodicity holds on every rectangle `[p] × [q]` over every
associative unital semiring `K : Type u` (Grinberg–Roby 2023). -/
@[expose] def SemiringRectPeriodicityQuestion : Prop :=
  ∀ (K : Type u) [Semiring K] (p q : ℕ), 0 < p → 0 < q →
    SemiringRectPeriodicityQuestionFor p q K

/-- Definitional unfolding of `SemiringRectPeriodicityQuestion`. -/
lemma semiringRectPeriodicityQuestion_def :
    SemiringRectPeriodicityQuestion.{u} =
      (∀ (K : Type u) [Semiring K] (p q : ℕ), 0 < p → 0 < q →
        SemiringRectPeriodicityQuestionFor p q K) := by
  rfl

/-- Logical equivalence unfolding `SemiringRectPeriodicityQuestion`. -/
lemma semiringRectPeriodicityQuestion_iff :
    SemiringRectPeriodicityQuestion.{u} ↔
      ∀ (K : Type u) [Semiring K] (p q : ℕ), 0 < p → 0 < q →
        SemiringRectPeriodicityQuestionFor p q K :=
  Iff.rfl

/-- Combined open question asking whether both twisted periodicity and reciprocity hold for
birational rowmotion on `[p] × [q]` over every associative unital semiring `K : Type u`
(Grinberg–Roby 2023). -/
@[expose] def SemiringRectPeriodicityAndReciprocityQuestion : Prop :=
  SemiringRectPeriodicityQuestion.{u} ∧ SemiringRectReciprocityQuestion.{u}

/-- Definitional unfolding of `SemiringRectPeriodicityAndReciprocityQuestion`. -/
lemma semiringRectPeriodicityAndReciprocityQuestion_def :
    SemiringRectPeriodicityAndReciprocityQuestion.{u} =
      (SemiringRectPeriodicityQuestion.{u} ∧ SemiringRectReciprocityQuestion.{u}) := by
  rfl

@[simp, grind =]
lemma semiringRectPeriodicityAndReciprocityQuestion_iff :
    SemiringRectPeriodicityAndReciprocityQuestion.{u} ↔
      (SemiringRectPeriodicityQuestion.{u} ∧ SemiringRectReciprocityQuestion.{u}) :=
  Iff.rfl

/-- Over any associative unital semiring `K`, rectangle reciprocity implies rectangle twisted
periodicity for fixed dimensions `(p, q)` without using additive negation. -/
theorem semiringRectReciprocityQuestionFor_implies_periodicity {p q : ℕ} {K : Type u} [Semiring K]
    (h : SemiringRectReciprocityQuestionFor p q K) :
    SemiringRectPeriodicityQuestionFor p q K := by
  intro hp hq f g hg
  let _ : Nonempty (Fin p × Fin q) := ⟨(⟨0, hp⟩, ⟨0, hq⟩)⟩
  have h2_le : 2 ≤ p + q := by omega
  have h2_ne : piterate rowmotion 2 f ≠ none :=
    piterate_ne_none_of_le h2_le (by simp [hg])
  obtain ⟨ha, hb⟩ := isUnit_bot_top_of_piterate_rowmotion_two h2_ne
  refine ⟨ha, hb, fun x ↦ ?_⟩
  induction x using WithBotTop.rec with
  | bot =>
    rw [piterate_rowmotion_apply_bot (p + q) hg]
    calc f ⊥ = f ⊥ * 1 := (mul_one (f ⊥)).symm
      _ = f ⊥ * (invOfIsUnit hb * f ⊤) := by rw [invOfIsUnit_mul]
      _ = f ⊥ * invOfIsUnit hb * (f ⊥ * invOfIsUnit ha) * f ⊤ := by
        rw [mul_invOfIsUnit, mul_one]; simp only [mul_assoc]
      _ = f ⊥ * invOfIsUnit hb * f ⊥ * invOfIsUnit ha * f ⊤ := by simp only [mul_assoc]
  | top =>
    rw [piterate_rowmotion_apply_top (p + q) hg]
    calc f ⊤ = 1 * f ⊤ := (one_mul (f ⊤)).symm
      _ = f ⊥ * invOfIsUnit ha * f ⊤ := by rw [mul_invOfIsUnit]
      _ = f ⊥ * (invOfIsUnit hb * f ⊤) * invOfIsUnit ha * f ⊤ := by
        rw [invOfIsUnit_mul, mul_one]
      _ = f ⊥ * invOfIsUnit hb * f ⊤ * invOfIsUnit ha * f ⊤ := by simp only [mul_assoc]
  | coe v =>
    have h1_ne : rowmotion f ≠ none := by
      simpa using piterate_ne_none_of_le (by omega : 1 ≤ p + q) (by simp [hg])
    have hv : IsUnit (f (v : WithBotTop (Fin p × Fin q))) :=
      isUnit_apply_of_rowmotion_ne_none h1_ne v
    let v' : Fin p × Fin q := (v.1.rev, v.2.rev)
    let l' : ℕ := v'.1.1 + v'.2.1 + 1
    have hl'_le : l' ≤ p + q := by
      dsimp [l', v']
      have _h1 : v.1.rev.1 < p := v.1.rev.2
      have _h2 : v.2.rev.1 < q := v.2.rev.2
      omega
    have hl'_ne : piterate rowmotion l' f ≠ none :=
      piterate_ne_none_of_le hl'_le (by simp [hg])
    obtain ⟨g', hg'⟩ := Option.ne_none_iff_exists'.mp hl'_ne
    have hsub1 : l' - (v'.1.1 + v'.2.1 + 1) = 0 := Nat.sub_self l'
    have h0 : piterate rowmotion (l' - (v'.1.1 + v'.2.1 + 1)) f = some f := by
      rw [hsub1, piterate_zero_eq]
    obtain ⟨hu0, hgv'⟩ := h hp hq f g' l' hg' v' (le_refl l') f h0
    have hv'_rev : ((v'.1.rev, v'.2.rev) : WithBotTop (Fin p × Fin q)) =
        (v : WithBotTop (Fin p × Fin q)) := by
      congr 1; ext <;> simp [v']
    have hinv_v : invOfIsUnit hu0 = invOfIsUnit hv := by
      rw [invOfIsUnit_eq_iff, hv'_rev, mul_invOfIsUnit]
    have hgv'_eq : g' (v' : WithBotTop (Fin p × Fin q)) =
        f ⊥ * invOfIsUnit hv * f ⊤ := by
      rw [hgv', hinv_v]
    have hv_le : v.1.1 + v.2.1 + 1 ≤ p + q := by
      have h1 : v.1.1 < p := v.1.2
      have h2 : v.2.1 < q := v.2.2
      omega
    have hsub2 : p + q - (v.1.1 + v.2.1 + 1) = l' := by
      have _h1 : v.1.1 < p := v.1.2
      have _h2 : v.2.1 < q := v.2.2
      dsimp [l', v']
      omega
    have hg'_shift : piterate rowmotion (p + q - (v.1.1 + v.2.1 + 1)) f = some g' := by
      rw [hsub2]; exact hg'
    obtain ⟨hu', hgv⟩ := h hp hq f g (p + q) hg v hv_le g' hg'_shift
    have hinv_g' : invOfIsUnit hu' = invOfIsUnit hb * f (v : WithBotTop (Fin p × Fin q)) *
        invOfIsUnit ha := by
      rw [invOfIsUnit_eq_iff]
      change g' (v' : WithBotTop (Fin p × Fin q)) *
          (invOfIsUnit hb * f (v : WithBotTop (Fin p × Fin q)) * invOfIsUnit ha) = 1
      rw [hgv'_eq]
      calc f ⊥ * invOfIsUnit hv * f ⊤ *
            (invOfIsUnit hb * f (v : WithBotTop (Fin p × Fin q)) * invOfIsUnit ha)
          = f ⊥ * (invOfIsUnit hv * (f ⊤ * invOfIsUnit hb) *
              f (v : WithBotTop (Fin p × Fin q))) * invOfIsUnit ha := by
            simp only [mul_assoc]
        _ = f ⊥ * (invOfIsUnit hv * f (v : WithBotTop (Fin p × Fin q))) * invOfIsUnit ha := by
            rw [mul_invOfIsUnit, mul_one]
        _ = f ⊥ * invOfIsUnit ha := by rw [invOfIsUnit_mul, mul_one]
        _ = 1 := mul_invOfIsUnit ha
    rw [hgv, hinv_g']
    simp only [mul_assoc]

/-- Over any associative unital semiring `K : Type u`, global rectangle reciprocity implies
global rectangle twisted periodicity. -/
theorem semiringRectReciprocityQuestion_implies_periodicity :
    SemiringRectReciprocityQuestion.{u} → SemiringRectPeriodicityQuestion.{u} :=
  fun h K _ p q hp hq ↦ semiringRectReciprocityQuestionFor_implies_periodicity (h K p q hp hq)

/-- Over any associative unital semiring `K : Type u`, the combined periodicity-and-reciprocity
question is equivalent to rectangle reciprocity alone. -/
theorem semiringRectPeriodicityAndReciprocityQuestion_iff_reciprocity :
    SemiringRectPeriodicityAndReciprocityQuestion.{u} ↔ SemiringRectReciprocityQuestion.{u} :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨semiringRectReciprocityQuestion_implies_periodicity h, h⟩⟩

/-- Periodicity conjecture for `DeltaTriangle p` ($\Delta(p)$) at fixed `p` and ring `K`: for
`2 ≤ p`, `R^p f = some g` implies `f ⊥` and `f ⊤` are units and
`g x = f ⊥ * (f ⊤)⁻¹ * f x' * (f ⊥)⁻¹ * f ⊤` where `x'` swaps coordinates inside $\Delta(p)$
(Grinberg–Roby 2023, generalizing Grinberg–Roby 2015 Theorem 65). -/
@[expose] def DeltaTrianglePeriodicityConjectureAt (p : ℕ) (K : Type u) [Ring K] : Prop :=
  2 ≤ p →
    ∀ (f g : WithBotTop (DeltaTriangle p) → K),
      piterate rowmotion p f = some g →
      ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
        ∀ x : WithBotTop (DeltaTriangle p),
          g x = f ⊥ * invOfIsUnit hb * f (withBotTopOrderIso (deltaTranspose p) x) *
            invOfIsUnit ha * f ⊤

/-- Definitional unfolding of `DeltaTrianglePeriodicityConjectureAt`. -/
lemma deltaTrianglePeriodicityConjectureAt_def (p : ℕ) (K : Type u) [Ring K] :
    DeltaTrianglePeriodicityConjectureAt p K =
      (2 ≤ p →
        ∀ (f g : WithBotTop (DeltaTriangle p) → K),
          piterate rowmotion p f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (DeltaTriangle p),
              g x = f ⊥ * invOfIsUnit hb * f (withBotTopOrderIso (deltaTranspose p) x) *
                invOfIsUnit ha * f ⊤) := by
  rfl

/-- Logical equivalence unfolding `DeltaTrianglePeriodicityConjectureAt`. -/
lemma deltaTrianglePeriodicityConjectureAt_iff (p : ℕ) (K : Type u) [Ring K] :
    DeltaTrianglePeriodicityConjectureAt p K ↔
      (2 ≤ p →
        ∀ (f g : WithBotTop (DeltaTriangle p) → K),
          piterate rowmotion p f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (DeltaTriangle p),
              g x = f ⊥ * invOfIsUnit hb * f (withBotTopOrderIso (deltaTranspose p) x) *
                invOfIsUnit ha * f ⊤) :=
  Iff.rfl

/-- Periodicity conjecture for `DeltaTriangle p` ($\Delta(p)$) over all associative unital
rings `K : Type u` and all `p ≥ 2` (Grinberg–Roby 2023). -/
@[expose] def DeltaTrianglePeriodicityConjecture : Prop :=
  ∀ (K : Type u) [Ring K] (p : ℕ), 2 ≤ p → DeltaTrianglePeriodicityConjectureAt p K

/-- Definitional unfolding of `DeltaTrianglePeriodicityConjecture`. -/
lemma deltaTrianglePeriodicityConjecture_def :
    DeltaTrianglePeriodicityConjecture.{u} =
      (∀ (K : Type u) [Ring K] (p : ℕ), 2 ≤ p → DeltaTrianglePeriodicityConjectureAt p K) := by
  rfl

/-- Logical equivalence unfolding `DeltaTrianglePeriodicityConjecture`. -/
lemma deltaTrianglePeriodicityConjecture_iff :
    DeltaTrianglePeriodicityConjecture.{u} ↔
      ∀ (K : Type u) [Ring K] (p : ℕ), 2 ≤ p → DeltaTrianglePeriodicityConjectureAt p K :=
  Iff.rfl

/-- Periodicity conjecture for `NablaTriangle p` ($\nabla(p)$) at fixed `p` and ring `K`: for
`2 ≤ p`, `R^p f = some g` implies `f ⊥` and `f ⊤` are units and
`g x = f ⊥ * (f ⊤)⁻¹ * f x' * (f ⊥)⁻¹ * f ⊤` where `x'` swaps coordinates inside $\nabla(p)$
(Grinberg–Roby 2023, generalizing Grinberg–Roby 2015 Theorem 65). -/
@[expose] def NablaTrianglePeriodicityConjectureAt (p : ℕ) (K : Type u) [Ring K] : Prop :=
  2 ≤ p →
    ∀ (f g : WithBotTop (NablaTriangle p) → K),
      piterate rowmotion p f = some g →
      ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
        ∀ x : WithBotTop (NablaTriangle p),
          g x = f ⊥ * invOfIsUnit hb * f (withBotTopOrderIso (nablaTranspose p) x) *
            invOfIsUnit ha * f ⊤

/-- Definitional unfolding of `NablaTrianglePeriodicityConjectureAt`. -/
lemma nablaTrianglePeriodicityConjectureAt_def (p : ℕ) (K : Type u) [Ring K] :
    NablaTrianglePeriodicityConjectureAt p K =
      (2 ≤ p →
        ∀ (f g : WithBotTop (NablaTriangle p) → K),
          piterate rowmotion p f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (NablaTriangle p),
              g x = f ⊥ * invOfIsUnit hb * f (withBotTopOrderIso (nablaTranspose p) x) *
                invOfIsUnit ha * f ⊤) := by
  rfl

/-- Logical equivalence unfolding `NablaTrianglePeriodicityConjectureAt`. -/
lemma nablaTrianglePeriodicityConjectureAt_iff (p : ℕ) (K : Type u) [Ring K] :
    NablaTrianglePeriodicityConjectureAt p K ↔
      (2 ≤ p →
        ∀ (f g : WithBotTop (NablaTriangle p) → K),
          piterate rowmotion p f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (NablaTriangle p),
              g x = f ⊥ * invOfIsUnit hb * f (withBotTopOrderIso (nablaTranspose p) x) *
                invOfIsUnit ha * f ⊤) :=
  Iff.rfl

/-- Periodicity conjecture for `NablaTriangle p` ($\nabla(p)$) over all associative unital
rings `K : Type u` and all `p ≥ 2` (Grinberg–Roby 2023). -/
@[expose] def NablaTrianglePeriodicityConjecture : Prop :=
  ∀ (K : Type u) [Ring K] (p : ℕ), 2 ≤ p → NablaTrianglePeriodicityConjectureAt p K

/-- Definitional unfolding of `NablaTrianglePeriodicityConjecture`. -/
lemma nablaTrianglePeriodicityConjecture_def :
    NablaTrianglePeriodicityConjecture.{u} =
      (∀ (K : Type u) [Ring K] (p : ℕ), 2 ≤ p → NablaTrianglePeriodicityConjectureAt p K) := by
  rfl

/-- Logical equivalence unfolding `NablaTrianglePeriodicityConjecture`. -/
lemma nablaTrianglePeriodicityConjecture_iff :
    NablaTrianglePeriodicityConjecture.{u} ↔
      ∀ (K : Type u) [Ring K] (p : ℕ), 2 ≤ p → NablaTrianglePeriodicityConjectureAt p K :=
  Iff.rfl

/-- Periodicity conjecture for the right-half triangle `RightHalfTriangle p` ($\mathrm{Tria}(p)$)
at fixed `p` and ring `K`: for `1 ≤ p`, `R^(2 * p) f = some g` implies `f ⊥` and `f ⊤` are units
and `g x = f ⊥ * (f ⊤)⁻¹ * f x * (f ⊥)⁻¹ * f ⊤` for all `x` (Grinberg–Roby 2023, generalizing
Grinberg–Roby 2015 Theorem 58). -/
@[expose] def RightHalfTrianglePeriodicityConjectureAt (p : ℕ) (K : Type u) [Ring K] : Prop :=
  1 ≤ p →
    ∀ (f g : WithBotTop (RightHalfTriangle p) → K),
      piterate rowmotion (2 * p) f = some g →
      ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
        ∀ x : WithBotTop (RightHalfTriangle p),
          g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤

/-- Definitional unfolding of `RightHalfTrianglePeriodicityConjectureAt`. -/
lemma rightHalfTrianglePeriodicityConjectureAt_def (p : ℕ) (K : Type u) [Ring K] :
    RightHalfTrianglePeriodicityConjectureAt p K =
      (1 ≤ p →
        ∀ (f g : WithBotTop (RightHalfTriangle p) → K),
          piterate rowmotion (2 * p) f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (RightHalfTriangle p),
              g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤) := by
  rfl

/-- Logical equivalence unfolding `RightHalfTrianglePeriodicityConjectureAt`. -/
lemma rightHalfTrianglePeriodicityConjectureAt_iff (p : ℕ) (K : Type u) [Ring K] :
    RightHalfTrianglePeriodicityConjectureAt p K ↔
      (1 ≤ p →
        ∀ (f g : WithBotTop (RightHalfTriangle p) → K),
          piterate rowmotion (2 * p) f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (RightHalfTriangle p),
              g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤) :=
  Iff.rfl

/-- Periodicity conjecture for `RightHalfTriangle p` ($\mathrm{Tria}(p)$) over all associative
unital rings `K : Type u` and all `p ≥ 1` (Grinberg–Roby 2023). -/
@[expose] def RightHalfTrianglePeriodicityConjecture : Prop :=
  ∀ (K : Type u) [Ring K] (p : ℕ), 1 ≤ p → RightHalfTrianglePeriodicityConjectureAt p K

/-- Definitional unfolding of `RightHalfTrianglePeriodicityConjecture`. -/
lemma rightHalfTrianglePeriodicityConjecture_def :
    RightHalfTrianglePeriodicityConjecture.{u} =
      (∀ (K : Type u) [Ring K] (p : ℕ), 1 ≤ p → RightHalfTrianglePeriodicityConjectureAt p K) := by
  rfl

/-- Logical equivalence unfolding `RightHalfTrianglePeriodicityConjecture`. -/
lemma rightHalfTrianglePeriodicityConjecture_iff :
    RightHalfTrianglePeriodicityConjecture.{u} ↔
      ∀ (K : Type u) [Ring K] (p : ℕ), 1 ≤ p → RightHalfTrianglePeriodicityConjectureAt p K :=
  Iff.rfl

/-- Periodicity conjecture for the trapezoid poset `TrapezoidPoset p s` at fixed `p`, `s`, and
ring `K`: for `1 < p` and `s ≤ p` (ensuring nonemptiness), `R^p f = some g` implies `f ⊥` and
`f ⊤` are units and `g x = f ⊥ * (f ⊤)⁻¹ * f x * (f ⊥)⁻¹ * f ⊤` for all `x` (Grinberg–Roby
2023, lifting Williams's conjecture / Grinberg–Roby 2015 Conjecture 75 and
Dao–Wellman–Yost-Wolff–Zhang 2022). -/
@[expose] def TrapezoidPeriodicityConjectureAt (p s : ℕ) (K : Type u) [Ring K] : Prop :=
  1 < p → s ≤ p →
    ∀ (f g : WithBotTop (TrapezoidPoset p s) → K),
      piterate rowmotion p f = some g →
      ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
        ∀ x : WithBotTop (TrapezoidPoset p s),
          g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤

/-- Definitional unfolding of `TrapezoidPeriodicityConjectureAt`. -/
lemma trapezoidPeriodicityConjectureAt_def (p s : ℕ) (K : Type u) [Ring K] :
    TrapezoidPeriodicityConjectureAt p s K =
      (1 < p → s ≤ p →
        ∀ (f g : WithBotTop (TrapezoidPoset p s) → K),
          piterate rowmotion p f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (TrapezoidPoset p s),
              g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤) := by
  rfl

/-- Logical equivalence unfolding `TrapezoidPeriodicityConjectureAt`. -/
lemma trapezoidPeriodicityConjectureAt_iff (p s : ℕ) (K : Type u) [Ring K] :
    TrapezoidPeriodicityConjectureAt p s K ↔
      (1 < p → s ≤ p →
        ∀ (f g : WithBotTop (TrapezoidPoset p s) → K),
          piterate rowmotion p f = some g →
          ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
            ∀ x : WithBotTop (TrapezoidPoset p s),
              g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤) :=
  Iff.rfl

/-- Periodicity conjecture for `TrapezoidPoset p s` over all associative unital rings `K : Type u`
and all `p > 1`, `s ≤ p` (Grinberg–Roby 2023). -/
@[expose] def TrapezoidPeriodicityConjecture : Prop :=
  ∀ (K : Type u) [Ring K] (p s : ℕ), 1 < p → s ≤ p → TrapezoidPeriodicityConjectureAt p s K

/-- Definitional unfolding of `TrapezoidPeriodicityConjecture`. -/
lemma trapezoidPeriodicityConjecture_def :
    TrapezoidPeriodicityConjecture.{u} =
      (∀ (K : Type u) [Ring K] (p s : ℕ), 1 < p → s ≤ p →
        TrapezoidPeriodicityConjectureAt p s K) := by
  rfl

/-- Logical equivalence unfolding `TrapezoidPeriodicityConjecture`. -/
lemma trapezoidPeriodicityConjecture_iff :
    TrapezoidPeriodicityConjecture.{u} ↔
      ∀ (K : Type u) [Ring K] (p s : ℕ), 1 < p → s ≤ p →
        TrapezoidPeriodicityConjectureAt p s K :=
  Iff.rfl

end Conjectures

/-! ### Section 3: Unconditional base cases for unique-element posets -/

section BaseCases

private lemma rowmotion_coe_of_unique {P K : Type*} [PartialOrder P] [Unique P] [Semiring K]
    {f g : WithBotTop P → K} (h : rowmotion f = some g) :
    ∃ hv : IsUnit (f (default : P)), IsUnit (f ⊤) ∧
      g (default : P) = f ⊥ * invOfIsUnit hv * f ⊤ := by
  have hmin : IsMin (default : P) := fun q _ ↦ (Unique.eq_default q).symm ▸ le_rfl
  have hmax : IsMax (default : P) := fun q _ ↦ (Unique.eq_default q).symm ▸ le_rfl
  have hv : IsUnit (f ((default : P) : WithBotTop P)) :=
    isUnit_apply_of_rowmotion_eq_some h default
  have hb : IsUnit (f ⊤) := isUnit_top_of_rowmotion_ne_none (by simp [h])
  have hsum : (∑ u ∈ upperCovers ((default : P) : WithBotTop P), (invOpt (some (g u))).getD 0) =
      invOfIsUnit hb := by
    rw [upperCovers_coe_of_isMax hmax, Finset.sum_singleton, rowmotion_apply_top h,
      invOpt_some_getD_zero hb]
  have himp := rowmotion_apply_coe h default
  rw [lowerCovers_coe_of_isMin hmin, Finset.sum_singleton] at himp
  have hinv_v : invOfIsUnit (isUnit_apply_of_rowmotion_eq_some h default) = invOfIsUnit hv := by
    rw [invOfIsUnit_eq_iff, mul_invOfIsUnit]
  have hinv_s : invOfIsUnit (isUnit_upperSum_of_rowmotion_eq_some h default) = f ⊤ := by
    rw [invOfIsUnit_eq_iff, hsum, invOfIsUnit_mul]
  refine ⟨hv, hb, ?_⟩
  rw [himp, hinv_v, hinv_s]

/-- Over any associative unital semiring `K`, two applications of birational rowmotion on a
poset with a unique element satisfy twisted periodicity of period `2`. -/
theorem piterate_rowmotion_two_of_unique {P K : Type*} [PartialOrder P] [Unique P] [Semiring K]
    {f g : WithBotTop P → K} (h : piterate rowmotion 2 f = some g) :
    ∃ (ha : IsUnit (f ⊥)) (hb : IsUnit (f ⊤)),
      ∀ x : WithBotTop P,
        g x = f ⊥ * invOfIsUnit hb * f x * invOfIsUnit ha * f ⊤ := by
  have h2 : pcomp rowmotion rowmotion f = some g := by
    rw [piterate_succ_eq, piterate_one_eq] at h
    exact h
  obtain ⟨g₁, hg₁, hg⟩ := pcomp_eq_some_iff.mp h2
  have hne2 : piterate rowmotion 2 f ≠ none := by rw [h]; simp
  obtain ⟨ha, hb⟩ := isUnit_bot_top_of_piterate_rowmotion_two hne2
  refine ⟨ha, hb, fun x ↦ ?_⟩
  induction x using WithBotTop.rec with
  | bot =>
    rw [piterate_rowmotion_apply_bot 2 h]
    calc f ⊥ = f ⊥ * (invOfIsUnit hb * f ⊤) := by rw [invOfIsUnit_mul, mul_one]
      _ = f ⊥ * invOfIsUnit hb * (f ⊥ * invOfIsUnit ha) * f ⊤ := by
        rw [mul_invOfIsUnit, mul_one]; simp only [mul_assoc]
      _ = f ⊥ * invOfIsUnit hb * f ⊥ * invOfIsUnit ha * f ⊤ := by simp only [mul_assoc]
  | top =>
    rw [piterate_rowmotion_apply_top 2 h]
    calc f ⊤ = f ⊥ * invOfIsUnit ha * f ⊤ := by rw [mul_invOfIsUnit, one_mul]
      _ = f ⊥ * (invOfIsUnit hb * f ⊤) * invOfIsUnit ha * f ⊤ := by
        rw [invOfIsUnit_mul, mul_one]
      _ = f ⊥ * invOfIsUnit hb * f ⊤ * invOfIsUnit ha * f ⊤ := by simp only [mul_assoc]
  | coe v =>
    obtain rfl : v = default := Unique.eq_default v
    obtain ⟨hv, _, hg₁_def⟩ := rowmotion_coe_of_unique hg₁
    obtain ⟨hg₁v, _, hg_def⟩ := rowmotion_coe_of_unique hg
    rw [rowmotion_apply_bot hg₁, rowmotion_apply_top hg₁] at hg_def
    have hinv_g₁ : invOfIsUnit hg₁v = invOfIsUnit hb * f ((default : P) : WithBotTop P) *
        invOfIsUnit ha := by
      rw [invOfIsUnit_eq_iff, hg₁_def]
      calc f ⊥ * invOfIsUnit hv * f ⊤ *
            (invOfIsUnit hb * f ((default : P) : WithBotTop P) * invOfIsUnit ha)
          = f ⊥ * (invOfIsUnit hv * (f ⊤ * invOfIsUnit hb) *
              f ((default : P) : WithBotTop P)) * invOfIsUnit ha := by
            simp only [mul_assoc]
        _ = f ⊥ * (invOfIsUnit hv * f ((default : P) : WithBotTop P)) * invOfIsUnit ha := by
            rw [mul_invOfIsUnit, mul_one]
        _ = f ⊥ * invOfIsUnit ha := by rw [invOfIsUnit_mul, mul_one]
        _ = 1 := mul_invOfIsUnit ha
    rw [hg_def, hinv_g₁]
    simp only [mul_assoc]

/-- Non-vacuity witness on any unique-element poset: the constant labeling `1` is fixed by two
steps of birational rowmotion over any semiring `K`. -/
theorem piterate_rowmotion_two_const_one_of_unique (P K : Type*) [PartialOrder P] [Unique P]
    [Semiring K] :
    piterate rowmotion 2 (fun _ : WithBotTop P ↦ (1 : K)) = some (fun _ ↦ 1) := by
  have hmin : IsMin (default : P) := fun q _ ↦ (Unique.eq_default q).symm ▸ le_rfl
  have hmax : IsMax (default : P) := fun q _ ↦ (Unique.eq_default q).symm ▸ le_rfl
  have hL : IsLinExtList [default] :=
    ⟨by simp, fun x ↦ List.mem_singleton.mpr (Unique.eq_default x), fun i j _ ↦ by
      rw [Unique.eq_default ([default] : List P)[j], Unique.eq_default ([default] : List P)[i]]
      exact lt_irrefl _⟩
  have hrm : rowmotion (fun _ : WithBotTop P ↦ (1 : K)) = some (fun _ ↦ 1) := by
    rw [rowmotion_eq_rowmotionList hL, rowmotionList_cons, rowmotionList_nil, pcomp_id_right,
      toggle_eq_some_iff]
    have hsum : (∑ _u ∈ upperCovers ((default : P) : WithBotTop P),
        (invOpt (some (1 : K))).getD 0) = 1 := by
      rw [upperCovers_coe_of_isMax hmax, Finset.sum_singleton, invOpt_some_getD_zero isUnit_one,
        invOfIsUnit_one]
    have hsum_unit : IsUnit (∑ _u ∈ upperCovers ((default : P) : WithBotTop P),
        (invOpt (some (1 : K))).getD 0) := by
      rw [hsum]; exact isUnit_one
    refine ⟨1, toggleVal_eq_some_iff.mpr ⟨fun _ _ ↦ isUnit_one, isUnit_one, hsum_unit, ?_⟩, rfl,
      fun _ _ ↦ rfl⟩
    rw [lowerCovers_coe_of_isMin hmin, Finset.sum_singleton, invOfIsUnit_one, mul_one]
    symm
    rw [one_mul, invOfIsUnit_eq_iff, hsum, one_mul]
  rw [piterate_succ_eq, piterate_one_eq, pcomp_eq_some_iff]
  exact ⟨_, hrm, hrm⟩

universe v

/-- Unconditional reciprocity on the `1 × 1` rectangle over any associative unital semiring
`K`. -/
theorem semiringRectReciprocityAt_one_one (K : Type v) [Semiring K] :
    SemiringRectReciprocityQuestionFor 1 1 K := by
  intro _ _ f g l hg x hx g' hg'
  let _ : Unique (Fin 1 × Fin 1) :=
    ⟨⟨(0, 0)⟩, fun y ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have hx0 : x = (0, 0) := Subsingleton.elim x (0, 0)
  subst hx0
  have hl1 : l - (0 + 0 + 1) + 1 = l := by simp at hx ⊢; omega
  have hstep : rowmotion g' = some g := by
    have hg'' : piterate rowmotion (l - (0 + 0 + 1) + 1) f = some g := by
      rw [hl1]; exact hg
    rw [piterate_succ_eq, pcomp_eq_some_iff] at hg''
    obtain ⟨g0, hg0, hrm0⟩ := hg''
    have heq : g0 = g' := Option.some.inj (hg0.symm.trans (by simpa using hg'))
    exact heq ▸ hrm0
  obtain ⟨hv, _, hval⟩ := rowmotion_coe_of_unique (P := Fin 1 × Fin 1) hstep
  have hrev : ((0 : Fin 1).rev, (0 : Fin 1).rev) = (0, 0) :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hdef : (default : Fin 1 × Fin 1) = (0, 0) :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hv' : IsUnit (g' (((0 : Fin 1).rev, (0 : Fin 1).rev) : WithBotTop (Fin 1 × Fin 1))) := by
    simpa [hrev, hdef] using hv
  refine ⟨hv', ?_⟩
  have hg00 : g (((0, 0) : Fin 1 × Fin 1) : WithBotTop (Fin 1 × Fin 1)) =
      g ((default : Fin 1 × Fin 1) : WithBotTop (Fin 1 × Fin 1)) := by
    congr 1
  rw [hg00, hval, piterate_rowmotion_apply_bot _ hg', piterate_rowmotion_apply_top _ hg']

/-- Unconditional twisted periodicity on the `1 × 1` rectangle over any associative unital
semiring `K`. -/
theorem semiringRectPeriodicityAt_one_one (K : Type v) [Semiring K] :
    SemiringRectPeriodicityQuestionFor 1 1 K := by
  intro _ _ f g h
  let _ : Unique (Fin 1 × Fin 1) :=
    ⟨⟨(0, 0)⟩, fun y ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  exact piterate_rowmotion_two_of_unique h

/-- Unconditional twisted periodicity for `DeltaTriangle 2` ($\Delta(2)$) over any ring `K`. -/
theorem deltaTrianglePeriodicityAt_two (K : Type v) [Ring K] :
    DeltaTrianglePeriodicityConjectureAt 2 K := by
  intro _ f g h
  obtain ⟨ha, hb, hform⟩ := piterate_rowmotion_two_of_unique h
  refine ⟨ha, hb, fun x ↦ ?_⟩
  have hx : withBotTopOrderIso (deltaTranspose 2) x = x := by
    induction x using WithBotTop.rec with
    | bot => rfl
    | top => rfl
    | coe v => rw [withBotTopOrderIso_coe]; congr 1; exact Subsingleton.elim _ _
  rw [hx, hform x]

/-- Unconditional twisted periodicity for `NablaTriangle 2` ($\nabla(2)$) over any ring `K`. -/
theorem nablaTrianglePeriodicityAt_two (K : Type v) [Ring K] :
    NablaTrianglePeriodicityConjectureAt 2 K := by
  intro _ f g h
  obtain ⟨ha, hb, hform⟩ := piterate_rowmotion_two_of_unique h
  refine ⟨ha, hb, fun x ↦ ?_⟩
  have hx : withBotTopOrderIso (nablaTranspose 2) x = x := by
    induction x using WithBotTop.rec with
    | bot => rfl
    | top => rfl
    | coe v => rw [withBotTopOrderIso_coe]; congr 1; exact Subsingleton.elim _ _
  rw [hx, hform x]

/-- Unconditional twisted periodicity for `RightHalfTriangle 1` ($\mathrm{Tria}(1)$) over any
ring `K`. -/
theorem rightHalfTrianglePeriodicityAt_one (K : Type v) [Ring K] :
    RightHalfTrianglePeriodicityConjectureAt 1 K :=
  fun _ _ _ h ↦ piterate_rowmotion_two_of_unique (by simpa using h)

/-- Unconditional twisted periodicity for `TrapezoidPoset 2 2` over any ring `K`. -/
theorem trapezoidPeriodicityAt_two_two (K : Type v) [Ring K] :
    TrapezoidPeriodicityConjectureAt 2 2 K :=
  fun _ _ _ _ h ↦ piterate_rowmotion_two_of_unique h

end BaseCases

end PaperLib.Combinatorics.BirationalRowmotion
