module

public import Mathlib.Basic.Rel
public import Mathlib.Order.Basic

/-!
# Classical Relational and Order-Theoretic Mereology

This module develops the relational and order-theoretic foundations of classical mereology
(Leśniewski, Tarski, and Pietruszczak) in a universe-polymorphic setting:

1. **Order-theoretic extensions of `SetRel`**: Equips binary relations `R : SetRel α α` with
   antisymmetry (`PaperLib.SetRel.IsAntisymm`, `PaperLib.SetRel.antisymm`), the canonical
   order-relation bridge `PaperLib.SetRel.ofLE`, and the partial-order constructor
   `PaperLib.SetRel.toPartialOrder` with round-trip identities
   (`PaperLib.SetRel.toPartialOrder_le_iff`, `PaperLib.SetRel.ofLE_toPartialOrder`,
   `PaperLib.SetRel.toPartialOrder_ofLE`).
2. **Relational mereological primitives and basic calculus**: Defines overlap
   (`PaperLib.Mereology.Overlaps`), disjointness (`PaperLib.Mereology.DisjointRel`), mereological
   sums (`PaperLib.Mereology.IsSum`), strong supplementation
   (`PaperLib.Mereology.StrongSupplementation`), unrestricted sum existence
   (`PaperLib.Mereology.HasUnrestrictedSums`), and sum uniqueness
   (`PaperLib.Mereology.HasUniqueSums`). Establishes symmetry, ball-intersection
   characterizations, singleton and principal-ball sums, Leśniewski's characterization of parthood
   via sums (`PaperLib.Mereology.mem_iff_exists_isSum`), derivation of reflexivity from
   transitivity and strong supplementation
   (`PaperLib.Mereology.StrongSupplementation.isRefl_of_isTrans`), weak supplementation
   (`PaperLib.Mereology.StrongSupplementation.exists_disjointRel_of_lt`), and derivation of sum
   uniqueness from antisymmetry, transitivity, and strong supplementation
   (`PaperLib.Mereology.hasUniqueSums_of_strongSupplementation`).
3. **Pietruszczak's strong supplementation theorem and sharpness**: Proves that any reflexive,
   transitive relation admitting unrestricted unique mereological sums satisfies strong
   supplementation (`PaperLib.Mereology.strongSupplementation_of_hasUniqueSums`), and shows
   sharpness of the sum-uniqueness hypothesis on the two-element chain `Bool`
   (`PaperLib.Mereology.hasUnrestrictedSums_ofLE_bool`,
   `PaperLib.Mereology.not_hasUniqueSums_ofLE_bool`,
   `PaperLib.Mereology.not_strongSupplementation_ofLE_bool`).
4. **Classical mereological classes**: Defines `PaperLib.SetRel.IsMereological` on binary
   relations and `PaperLib.Mereology.IsMereologicalOrder` on partial orders, proves bidirectional
   bridges between the relational and order-theoretic presentations, provides the canonical
   mereological sum operator `PaperLib.Mereology.theSum`, and instantiates
   `PaperLib.Mereology.IsMereologicalOrder` on nonempty subsets `{s : Set α // s.Nonempty}`.

## Main declarations

- `PaperLib.SetRel.IsAntisymm`, `PaperLib.SetRel.antisymm`, `PaperLib.SetRel.isAntisymm_id`,
  `PaperLib.SetRel.ofLE`, `PaperLib.SetRel.mem_ofLE`, `PaperLib.SetRel.toPartialOrder`,
  `PaperLib.SetRel.toPartialOrder_le_iff`, `PaperLib.SetRel.ofLE_toPartialOrder`,
  `PaperLib.SetRel.toPartialOrder_ofLE`: order-theoretic extensions of `SetRel`.
- `PaperLib.Mereology.Overlaps`, `PaperLib.Mereology.DisjointRel`, `PaperLib.Mereology.IsSum`,
  `PaperLib.Mereology.StrongSupplementation`, `PaperLib.Mereology.HasUnrestrictedSums`,
  `PaperLib.Mereology.HasUniqueSums`: relational mereological primitives and axiom predicates.
- `PaperLib.Mereology.StrongSupplementation.isRefl_of_isTrans`,
  `PaperLib.Mereology.StrongSupplementation.le_of_forall_overlaps`,
  `PaperLib.Mereology.StrongSupplementation.exists_disjointRel_of_lt`,
  `PaperLib.Mereology.hasUniqueSums_of_strongSupplementation`: basic mereological calculus.
- `PaperLib.Mereology.strongSupplementation_of_hasUniqueSums`,
  `PaperLib.Mereology.hasUnrestrictedSums_ofLE_bool`,
  `PaperLib.Mereology.not_hasUniqueSums_ofLE_bool`,
  `PaperLib.Mereology.not_strongSupplementation_ofLE_bool`: Pietruszczak's theorem and sharpness
  on `Bool`.
- `PaperLib.SetRel.IsMereological`, `PaperLib.Mereology.IsMereologicalOrder`,
  `PaperLib.Mereology.instIsMereologicalOfLE`,
  `PaperLib.Mereology.isMereologicalOrder_iff_isMereological_ofLE`,
  `PaperLib.Mereology.isMereologicalOrder_of_toPartialOrder`,
  `PaperLib.Mereology.IsMereologicalOrder.of_hasUniqueSums`, `PaperLib.Mereology.theSum`,
  `PaperLib.Mereology.theSum_isSum`, `PaperLib.Mereology.theSum_eq_iff`,
  `PaperLib.Mereology.instIsMereologicalOrderNonemptySet`: classical mereological structures and
  canonical sums.
-/

public section

universe u

open scoped _root_.SetRel

/-! ### Order-theoretic extensions of `SetRel` -/

namespace PaperLib.SetRel

/-- A binary relation `R : SetRel α α` is antisymmetric if `a ~[R] b` and `b ~[R] a` imply
`a = b`. -/
protected abbrev IsAntisymm {α : Type u} (R : _root_.SetRel α α) : Prop :=
  Std.Antisymm (· ~[R] ·)

/-- Antisymmetry elimination for `R : SetRel α α`. -/
protected lemma antisymm {α : Type u} (R : _root_.SetRel α α) [SetRel.IsAntisymm R] {a b : α}
    (hab : a ~[R] b) (hba : b ~[R] a) : a = b :=
  antisymm_of (· ~[R] ·) hab hba

/-- The identity relation on `α` is antisymmetric. -/
instance isAntisymm_id {α : Type u} :
    SetRel.IsAntisymm (_root_.SetRel.id : _root_.SetRel α α) where
  antisymm _ _ hab _ := hab

/-- The binary relation `{(a, b) : α × α | a ≤ b}` associated to an `LE` structure on `α`. -/
@[expose] def ofLE (α : Type u) [LE α] : _root_.SetRel α α :=
  {(a, b) : α × α | a ≤ b}

/-- Explicit set-builder characterization of `PaperLib.SetRel.ofLE`. -/
theorem ofLE_def (α : Type u) [LE α] : ofLE α = {(a, b) : α × α | a ≤ b} :=
  rfl

/-- Two elements are related by `PaperLib.SetRel.ofLE α` if and only if `a ≤ b`. -/
@[simp, grind =]
theorem mem_ofLE {α : Type u} [LE α] {a b : α} : a ~[ofLE α] b ↔ a ≤ b :=
  Iff.rfl

/-- For a preorder `α`, `PaperLib.SetRel.ofLE α` is reflexive. -/
instance instIsReflOfLE {α : Type u} [Preorder α] : (ofLE α).IsRefl where
  refl := le_refl

/-- For a preorder `α`, `PaperLib.SetRel.ofLE α` is transitive. -/
instance instIsTransOfLE {α : Type u} [Preorder α] : (ofLE α).IsTrans where
  trans _ _ _ := le_trans

/-- For a partial order `α`, `PaperLib.SetRel.ofLE α` is antisymmetric. -/
instance instIsAntisymmOfLE {α : Type u} [PartialOrder α] : SetRel.IsAntisymm (ofLE α) where
  antisymm _ _ := le_antisymm

/-- Construct a `PartialOrder` on `α` from a reflexive, antisymmetric, transitive binary relation
`R : SetRel α α`. -/
@[expose, instance_reducible]
def toPartialOrder {α : Type u} (R : _root_.SetRel α α)
    [R.IsRefl] [SetRel.IsAntisymm R] [R.IsTrans] :
    PartialOrder α where
  le a b := a ~[R] b
  le_refl a := R.refl a
  le_trans _ _ _ hab hbc := R.trans hab hbc
  le_antisymm _ _ hab hba := PaperLib.SetRel.antisymm R hab hba

/-- Under `PaperLib.SetRel.toPartialOrder R`, `a ≤ b` holds if and only if `a ~[R] b`. -/
@[simp]
theorem toPartialOrder_le_iff {α : Type u} (R : _root_.SetRel α α)
    [R.IsRefl] [SetRel.IsAntisymm R] [R.IsTrans] {a b : α} :
    @LE.le α (toPartialOrder R).toLE a b ↔ a ~[R] b :=
  Iff.rfl

/-- Recovering `PaperLib.SetRel.ofLE` from `PaperLib.SetRel.toPartialOrder R` yields `R` itself. -/
@[simp]
theorem ofLE_toPartialOrder {α : Type u} (R : _root_.SetRel α α)
    [R.IsRefl] [SetRel.IsAntisymm R] [R.IsTrans] :
    @ofLE α (toPartialOrder R).toLE = R :=
  Set.ext fun ⟨_, _⟩ ↦ Iff.rfl

/-- Constructing `PaperLib.SetRel.toPartialOrder` from `PaperLib.SetRel.ofLE α` on a partial order
recovers the original `PartialOrder` structure. -/
@[simp]
theorem toPartialOrder_ofLE {α : Type u} [inst : PartialOrder α] :
    toPartialOrder (ofLE α) = inst :=
  PartialOrder.ext fun _ _ ↦ Iff.rfl

end PaperLib.SetRel

/-! ### Relational mereological primitives and basic calculus -/

namespace PaperLib.Mereology

section Primitives

variable {M : Type u}

/-- Two elements `x, y : M` overlap with respect to a parthood relation `R : SetRel M M` if they
share a common `R`-part `z`. -/
@[expose] def Overlaps (R : _root_.SetRel M M) (x y : M) : Prop :=
  ∃ z : M, z ~[R] x ∧ z ~[R] y

/-- Explicit existential characterization of `PaperLib.Mereology.Overlaps`. -/
theorem overlaps_def (R : _root_.SetRel M M) (x y : M) :
    Overlaps R x y = (∃ z : M, z ~[R] x ∧ z ~[R] y) := by
  rfl

/-- Two elements overlap with respect to `R` if and only if they share a common `R`-part. -/
@[grind =]
theorem overlaps_iff {R : _root_.SetRel M M} {x y : M} :
    Overlaps R x y ↔ ∃ z : M, z ~[R] x ∧ z ~[R] y :=
  Iff.rfl

/-- Mereological overlap is symmetric. -/
theorem Overlaps.symm {R : _root_.SetRel M M} {x y : M} (h : Overlaps R x y) : Overlaps R y x :=
  let ⟨z, hzx, hzy⟩ := h
  ⟨z, hzy, hzx⟩

/-- Mereological overlap commutes in its two arguments. -/
theorem overlaps_comm {R : _root_.SetRel M M} {x y : M} : Overlaps R x y ↔ Overlaps R y x :=
  ⟨Overlaps.symm, Overlaps.symm⟩

/-- Every element overlaps itself with respect to a reflexive relation `R`. -/
theorem Overlaps.refl {R : _root_.SetRel M M} [R.IsRefl] (x : M) : Overlaps R x x :=
  ⟨x, R.refl x, R.refl x⟩

/-- If `x` is an `R`-part of `y` under a reflexive relation `R`, then `x` and `y` overlap. -/
theorem overlaps_of_mem_left {R : _root_.SetRel M M} [R.IsRefl] {x y : M} (h : x ~[R] y) :
    Overlaps R x y :=
  ⟨x, R.refl x, h⟩

/-- If `y` is an `R`-part of `x` under a reflexive relation `R`, then `x` and `y` overlap. -/
theorem overlaps_of_mem_right {R : _root_.SetRel M M} [R.IsRefl] {x y : M} (h : y ~[R] x) :
    Overlaps R x y :=
  ⟨y, h, R.refl y⟩

/-- Two elements overlap with respect to `R` if and only if their principal `R`-balls have
nonempty intersection. -/
theorem overlaps_iff_ball_inter_nonempty {R : _root_.SetRel M M} {x y : M} :
    Overlaps R x y ↔ (R.ball x ∩ R.ball y).Nonempty :=
  Iff.rfl

/-- Overlap with respect to `PaperLib.SetRel.ofLE M` holds if and only if `x` and `y` have a common
lower bound. -/
@[grind =]
theorem overlaps_ofLE_iff [LE M] {x y : M} :
    Overlaps (PaperLib.SetRel.ofLE M) x y ↔ ∃ z : M, z ≤ x ∧ z ≤ y :=
  Iff.rfl

/-- Two elements `x, y : M` are mereologically disjoint (incompatible) with respect to
`R : SetRel M M` if they have no common `R`-part. -/
@[expose] def DisjointRel (R : _root_.SetRel M M) (x y : M) : Prop :=
  ¬ ∃ z : M, z ~[R] x ∧ z ~[R] y

/-- Explicit negated-existential characterization of `PaperLib.Mereology.DisjointRel`. -/
theorem disjointRel_def (R : _root_.SetRel M M) (x y : M) :
    DisjointRel R x y = ¬ ∃ z : M, z ~[R] x ∧ z ~[R] y := by
  rfl

/-- Universal characterization of `PaperLib.Mereology.DisjointRel`: no `R`-part of `x` is an
`R`-part of `y`. -/
theorem disjointRel_iff {R : _root_.SetRel M M} {x y : M} :
    DisjointRel R x y ↔ ∀ z : M, z ~[R] x → ¬ z ~[R] y :=
  ⟨fun h z hzx hzy ↦ h ⟨z, hzx, hzy⟩, fun h ⟨z, hzx, hzy⟩ ↦ h z hzx hzy⟩

/-- Two elements are `R`-disjoint if and only if they do not `R`-overlap. -/
@[grind =]
theorem disjointRel_iff_not_overlaps {R : _root_.SetRel M M} {x y : M} :
    DisjointRel R x y ↔ ¬ Overlaps R x y :=
  Iff.rfl

/-- Negated `R`-disjointness is equivalent to `R`-overlap. -/
@[simp, grind =]
theorem not_disjointRel_iff {R : _root_.SetRel M M} {x y : M} :
    ¬ DisjointRel R x y ↔ Overlaps R x y :=
  Classical.not_not

/-- Mereological disjointness is symmetric. -/
theorem DisjointRel.symm {R : _root_.SetRel M M} {x y : M} (h : DisjointRel R x y) :
    DisjointRel R y x :=
  fun ⟨z, hzy, hzx⟩ ↦ h ⟨z, hzx, hzy⟩

/-- Mereological disjointness commutes in its two arguments. -/
theorem disjointRel_comm {R : _root_.SetRel M M} {x y : M} :
    DisjointRel R x y ↔ DisjointRel R y x :=
  ⟨DisjointRel.symm, DisjointRel.symm⟩

/-- Two elements are disjoint with respect to `R` if and only if their principal `R`-balls have
empty intersection. -/
theorem disjointRel_iff_ball_inter_eq_empty {R : _root_.SetRel M M} {x y : M} :
    DisjointRel R x y ↔ R.ball x ∩ R.ball y = ∅ := by
  rw [disjointRel_iff_not_overlaps, overlaps_iff_ball_inter_nonempty, Set.not_nonempty_iff_eq_empty]

/-- Under a reflexive relation `R`, no element is `R`-disjoint from itself. -/
@[simp]
theorem not_disjointRel_self {R : _root_.SetRel M M} [R.IsRefl] (x : M) : ¬ DisjointRel R x x :=
  fun h ↦ h ⟨x, R.refl x, R.refl x⟩

/-- An element `x : M` is a mereological sum (fusion) of `X : Set M` with respect to
`R : SetRel M M` if every element of `X` is an `R`-part of `x` and every `R`-part of `x` overlaps
at least one element of `X`. -/
def IsSum (R : _root_.SetRel M M) (x : M) (X : Set M) : Prop :=
  (∀ y ∈ X, y ~[R] x) ∧ ∀ a : M, a ~[R] x → ∃ y ∈ X, Overlaps R a y

/-- Explicit conjunction characterization of `PaperLib.Mereology.IsSum`. -/
theorem isSum_def (R : _root_.SetRel M M) (x : M) (X : Set M) :
    IsSum R x X = ((∀ y ∈ X, y ~[R] x) ∧ ∀ a : M, a ~[R] x → ∃ y ∈ X, Overlaps R a y) := by
  rfl

/-- Equivalence characterization of `PaperLib.Mereology.IsSum`. -/
@[grind =]
theorem isSum_iff {R : _root_.SetRel M M} {x : M} {X : Set M} :
    IsSum R x X ↔ (∀ y ∈ X, y ~[R] x) ∧ ∀ a : M, a ~[R] x → ∃ y ∈ X, Overlaps R a y :=
  Iff.rfl

/-- Every member of `X` is an `R`-part of any `R`-sum of `X`. -/
theorem IsSum.mem_of_mem {R : _root_.SetRel M M} {x y : M} {X : Set M}
    (h : IsSum R x X) (hy : y ∈ X) : y ~[R] x :=
  h.1 y hy

/-- Every `R`-part of an `R`-sum of `X` overlaps some member of `X`. -/
theorem IsSum.exists_overlaps {R : _root_.SetRel M M} {x a : M} {X : Set M}
    (h : IsSum R x X) (ha : a ~[R] x) : ∃ y ∈ X, Overlaps R a y :=
  h.2 a ha

/-- Under a reflexive relation `R`, every element `x` is a mereological sum of `{x}`. -/
theorem isSum_singleton {R : _root_.SetRel M M} [R.IsRefl] (x : M) : IsSum R x {x} :=
  ⟨fun _ hy ↦ hy ▸ R.refl x, fun _ ha ↦ ⟨x, rfl, overlaps_of_mem_left ha⟩⟩

/-- Under a reflexive relation `R`, if `y ~[R] x`, then `x` is a mereological sum of `{x, y}`. -/
theorem isSum_insert_self {R : _root_.SetRel M M} [R.IsRefl] {x y : M} (hyx : y ~[R] x) :
    IsSum R x {x, y} := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ⟨x, Set.mem_insert x {y}, overlaps_of_mem_left ha⟩⟩
  rcases hz with rfl | rfl
  · exact R.refl z
  · exact hyx

/-- Under a reflexive relation `R`, every element `x` is a mereological sum of its principal ball
`R.ball x`. -/
theorem isSum_ball {R : _root_.SetRel M M} [R.IsRefl] (x : M) : IsSum R x (R.ball x) :=
  ⟨fun _ hy ↦ hy, fun a ha ↦ ⟨a, ha, Overlaps.refl a⟩⟩

/-- Leśniewski's characterization of parthood via mereological sums: under a reflexive relation
`R`, `x ~[R] y` holds if and only if `x` belongs to some set `X` of which `y` is an `R`-sum. -/
theorem mem_iff_exists_isSum {R : _root_.SetRel M M} [R.IsRefl] {x y : M} :
    x ~[R] y ↔ ∃ X : Set M, IsSum R y X ∧ x ∈ X :=
  ⟨fun hxy ↦ ⟨{y, x}, isSum_insert_self hxy, Set.mem_insert_of_mem y rfl⟩,
    fun ⟨_, hX, hxX⟩ ↦ hX.mem_of_mem hxX⟩

/-- Under a reflexive relation `R`, no element is a mereological sum of the empty set. -/
@[simp]
theorem not_isSum_empty {R : _root_.SetRel M M} [R.IsRefl] (x : M) : ¬ IsSum R x ∅ :=
  fun h ↦ let ⟨_, hy, _⟩ := h.exists_overlaps (R.refl x); hy

/-- Under a reflexive relation `R`, any subset possessing a mereological sum is nonempty. -/
theorem IsSum.nonempty {R : _root_.SetRel M M} [R.IsRefl] {x : M} {X : Set M} (h : IsSum R x X) :
    X.Nonempty :=
  let ⟨y, hy, _⟩ := h.exists_overlaps (R.refl x)
  ⟨y, hy⟩

/-- The strong supplementation principle for `R : SetRel M M`: whenever `x` is not an `R`-part of
`y`, some `R`-part `z` of `x` shares no common `R`-part with `y`. -/
@[expose] def StrongSupplementation (R : _root_.SetRel M M) : Prop :=
  ∀ ⦃x y : M⦄, ¬ x ~[R] y → ∃ z : M, z ~[R] x ∧ ¬ ∃ u : M, u ~[R] z ∧ u ~[R] y

/-- Explicit relational characterization of `PaperLib.Mereology.StrongSupplementation`. -/
theorem strongSupplementation_def (R : _root_.SetRel M M) :
    StrongSupplementation R =
      (∀ ⦃x y : M⦄, ¬ x ~[R] y → ∃ z : M, z ~[R] x ∧ ¬ ∃ u : M, u ~[R] z ∧ u ~[R] y) := by
  rfl

/-- Reformulation of `PaperLib.Mereology.StrongSupplementation` in terms of
`PaperLib.Mereology.DisjointRel`. -/
theorem strongSupplementation_iff_disjointRel {R : _root_.SetRel M M} :
    StrongSupplementation R ↔ ∀ ⦃x y : M⦄, ¬ x ~[R] y → ∃ z : M, z ~[R] x ∧ DisjointRel R z y :=
  Iff.rfl

/-- Every transitive binary relation satisfying strong supplementation is automatically
reflexive. -/
theorem StrongSupplementation.isRefl_of_isTrans {R : _root_.SetRel M M} [R.IsTrans]
    (h : StrongSupplementation R) : R.IsRefl where
  refl a := Classical.byContradiction fun ha ↦ by
    obtain ⟨z, hza, hdisj⟩ := h ha
    have hnzz : ¬ z ~[R] z := fun hzz ↦ hdisj ⟨z, hzz, hza⟩
    obtain ⟨w, hwz, -⟩ := h hnzz
    exact hdisj ⟨w, hwz, R.trans hwz hza⟩

/-- Contrapositive extensionality criterion from strong supplementation: if every `R`-part of `x`
overlaps `y`, then `x ~[R] y`. -/
theorem StrongSupplementation.le_of_forall_overlaps {R : _root_.SetRel M M}
    (h : StrongSupplementation R) {x y : M} (hov : ∀ z : M, z ~[R] x → Overlaps R z y) :
    x ~[R] y :=
  Classical.byContradiction fun hnxy ↦
    let ⟨z, hzx, hdisj⟩ := h hnxy
    hdisj (hov z hzx)

/-- Weak supplementation derived from antisymmetry and strong supplementation: if `x` is a proper
`R`-part of `y` (`x ~[R] y` and `x ≠ y`), then `y` has an `R`-part disjoint from `x`. -/
theorem StrongSupplementation.exists_disjointRel_of_lt {R : _root_.SetRel M M}
    [PaperLib.SetRel.IsAntisymm R] (h : StrongSupplementation R) {x y : M}
    (hxy : x ~[R] y) (hne : x ≠ y) :
    ∃ z : M, z ~[R] y ∧ DisjointRel R z x :=
  h fun hyx ↦ hne (PaperLib.SetRel.antisymm R hxy hyx)

/-- The unrestricted mereological sum existence principle for `R : SetRel M M`: every nonempty
subset `X : Set M` admits an element `x` having all members of `X` as `R`-parts and whose `R`-parts
all share a common `R`-part with some member of `X`. -/
def HasUnrestrictedSums (R : _root_.SetRel M M) : Prop :=
  ∀ ⦃X : Set M⦄, X.Nonempty →
    ∃ x : M, (∀ y ∈ X, y ~[R] x) ∧ ∀ a : M, a ~[R] x → ∃ y ∈ X, ∃ z : M, z ~[R] y ∧ z ~[R] a

/-- Explicit quantifier characterization of `PaperLib.Mereology.HasUnrestrictedSums`. -/
theorem hasUnrestrictedSums_def (R : _root_.SetRel M M) :
    HasUnrestrictedSums R =
      (∀ ⦃X : Set M⦄, X.Nonempty →
        ∃ x : M, (∀ y ∈ X, y ~[R] x) ∧
          ∀ a : M, a ~[R] x → ∃ y ∈ X, ∃ z : M, z ~[R] y ∧ z ~[R] a) := by
  rfl

/-- `PaperLib.Mereology.HasUnrestrictedSums R` holds if and only if every nonempty subset
`X : Set M` admits an `R`-sum in the sense of `PaperLib.Mereology.IsSum`. -/
theorem hasUnrestrictedSums_iff_isSum {R : _root_.SetRel M M} :
    HasUnrestrictedSums R ↔ ∀ ⦃X : Set M⦄, X.Nonempty → ∃ x : M, IsSum R x X := by
  constructor
  · intro h X hX
    obtain ⟨x, hx₁, hx₂⟩ := h hX
    exact ⟨x, hx₁, fun a ha ↦ let ⟨y, hyX, z, hzy, hza⟩ := hx₂ a ha; ⟨y, hyX, z, hza, hzy⟩⟩
  · intro h X hX
    obtain ⟨x, hx₁, hx₂⟩ := h hX
    exact ⟨x, hx₁, fun a ha ↦ let ⟨y, hyX, z, hza, hzy⟩ := hx₂ a ha; ⟨y, hyX, z, hzy, hza⟩⟩

/-- Uniqueness of mereological sums for `R : SetRel M M`: every subset `X : Set M` has at most one
`R`-sum. -/
def HasUniqueSums (R : _root_.SetRel M M) : Prop :=
  ∀ ⦃x y : M⦄ ⦃X : Set M⦄, IsSum R x X → IsSum R y X → x = y

/-- Explicit quantifier characterization of `PaperLib.Mereology.HasUniqueSums`. -/
theorem hasUniqueSums_def (R : _root_.SetRel M M) :
    HasUniqueSums R = (∀ ⦃x y : M⦄ ⦃X : Set M⦄, IsSum R x X → IsSum R y X → x = y) := by
  rfl

/-- Equivalence characterization of `PaperLib.Mereology.HasUniqueSums`. -/
@[grind =]
theorem hasUniqueSums_iff {R : _root_.SetRel M M} :
    HasUniqueSums R ↔ ∀ ⦃x y : M⦄ ⦃X : Set M⦄, IsSum R x X → IsSum R y X → x = y :=
  Iff.rfl

/-- Every antisymmetric, transitive binary relation satisfying strong supplementation has unique
mereological sums. -/
theorem hasUniqueSums_of_strongSupplementation {R : _root_.SetRel M M}
    [PaperLib.SetRel.IsAntisymm R] [R.IsTrans] (hss : StrongSupplementation R) :
    HasUniqueSums R := by
  have hle : ∀ {u v : M} {X : Set M}, IsSum R u X → IsSum R v X → u ~[R] v := by
    intro u v X hu hv
    refine hss.le_of_forall_overlaps fun z hzu ↦ ?_
    obtain ⟨w, hwX, c, hcz, hcw⟩ := hu.exists_overlaps hzu
    exact ⟨c, hcz, R.trans hcw (hv.mem_of_mem hwX)⟩
  intro x y X hx hy
  exact PaperLib.SetRel.antisymm R (hle hx hy) (hle hy hx)

/-! ### Pietruszczak's strong supplementation theorem and sharpness -/

/-- Pietruszczak's theorem: if a reflexive, transitive relation `R : SetRel M M` admits
unrestricted mereological sums and those sums are unique, then `R` satisfies strong
supplementation. -/
theorem strongSupplementation_of_hasUniqueSums {R : _root_.SetRel M M} [R.IsRefl] [R.IsTrans]
    (hsum : HasUnrestrictedSums R) (huniq : HasUniqueSums R) :
    StrongSupplementation R := by
  intro x y hnxy
  refine Classical.byContradiction fun hno ↦ hnxy ?_
  have hov : ∀ z : M, z ~[R] x → Overlaps R z y := fun z hzx ↦
    Classical.byContradiction fun hz ↦ hno ⟨z, hzx, hz⟩
  obtain ⟨s, hs⟩ := hasUnrestrictedSums_iff_isSum.mp hsum ⟨x, Set.mem_insert x {y}⟩
  have hxs : x ~[R] s := hs.mem_of_mem (Set.mem_insert x {y})
  have hys : y ~[R] s := hs.mem_of_mem (Set.mem_insert_of_mem x rfl)
  have hsy : IsSum R s {y} := by
    refine ⟨fun w hw ↦ hw ▸ hys, fun a has ↦ ⟨y, rfl, ?_⟩⟩
    obtain ⟨w, hw, u, hua, huw⟩ := hs.exists_overlaps has
    rcases hw with rfl | rfl
    · obtain ⟨v, hvu, hvy⟩ := hov u huw
      exact ⟨v, R.trans hvu hua, hvy⟩
    · exact ⟨u, hua, huw⟩
  exact huniq hsy (isSum_singleton y) ▸ hxs

end Primitives

section BoolSharpness

/-- The standard partial order on `Bool` (`false < true`) satisfies unrestricted mereological sum
existence (`true` sums every nonempty subset because `false` is a common lower bound of all
elements). -/
theorem hasUnrestrictedSums_ofLE_bool : HasUnrestrictedSums (PaperLib.SetRel.ofLE Bool) := by
  rw [hasUnrestrictedSums_iff_isSum]
  intro X ⟨y₀, hy₀⟩
  exact ⟨true, fun y _ ↦ Bool.le_true y,
    fun a _ ↦ ⟨y₀, hy₀, false, Bool.false_le a, Bool.false_le y₀⟩⟩

/-- Mereological sums in `PaperLib.SetRel.ofLE Bool` are not unique: both `false` and `true` are
sums of `{false}`. -/
theorem not_hasUniqueSums_ofLE_bool : ¬ HasUniqueSums (PaperLib.SetRel.ofLE Bool) := by
  intro huniq
  have hfalse : IsSum (PaperLib.SetRel.ofLE Bool) false {false} := isSum_singleton false
  have htrue : IsSum (PaperLib.SetRel.ofLE Bool) true {false} :=
    ⟨fun y hy ↦ hy ▸ Bool.false_le true,
      fun a _ ↦ ⟨false, rfl, false, Bool.false_le a, le_refl false⟩⟩
  exact Bool.false_ne_true (huniq hfalse htrue)

/-- Strong supplementation fails for `PaperLib.SetRel.ofLE Bool`: `true` is not below `false`, yet
every element below `true` overlaps `false` at `false`. -/
theorem not_strongSupplementation_ofLE_bool :
    ¬ StrongSupplementation (PaperLib.SetRel.ofLE Bool) := by
  intro hss
  have hntf : ¬ true ~[PaperLib.SetRel.ofLE Bool] false := not_le_of_gt Bool.false_lt_true
  obtain ⟨z, _, hdisj⟩ := hss hntf
  exact hdisj ⟨false, Bool.false_le z, le_refl false⟩

end BoolSharpness

end PaperLib.Mereology

/-! ### Classical mereological classes and order bridges -/

namespace PaperLib.SetRel

/-- A binary relation `R : SetRel M M` is a classical mereological parthood relation if it is a
partial order (reflexive, antisymmetric, and transitive) satisfying strong supplementation and
unrestricted mereological sum existence. -/
class IsMereological {M : Type u} (R : _root_.SetRel M M) : Prop where
  /-- Reflexivity of `R`. -/
  isRefl : R.IsRefl
  /-- Antisymmetry of `R`. -/
  isAntisymm : SetRel.IsAntisymm R
  /-- Transitivity of `R`. -/
  isTrans : R.IsTrans
  /-- Strong supplementation: if `x` is not an `R`-part of `y`, some `R`-part of `x` is
  `R`-disjoint from `y`. -/
  strong_supplementation : PaperLib.Mereology.StrongSupplementation R
  /-- Unrestricted mereological sum existence: every nonempty subset has an `R`-sum. -/
  unrestricted_sums : PaperLib.Mereology.HasUnrestrictedSums R

section IsMereological

variable {M : Type u} {R : _root_.SetRel M M}

/-- Scoped reflexivity instance from `PaperLib.SetRel.IsMereological`. -/
scoped instance IsMereological.toRefl [h : IsMereological R] : R.IsRefl :=
  h.isRefl

/-- Scoped antisymmetry instance from `PaperLib.SetRel.IsMereological`. -/
scoped instance IsMereological.toAntisymm [h : IsMereological R] : SetRel.IsAntisymm R :=
  h.isAntisymm

/-- Scoped transitivity instance from `PaperLib.SetRel.IsMereological`. -/
scoped instance IsMereological.toIsTrans [h : IsMereological R] : R.IsTrans :=
  h.isTrans

/-- Strong supplementation projection in `PaperLib.Mereology.DisjointRel` form for a mereological
relation `R`. -/
theorem IsMereological.exists_disjointRel [IsMereological R] {x y : M} (h : ¬ x ~[R] y) :
    ∃ z : M, z ~[R] x ∧ PaperLib.Mereology.DisjointRel R z y :=
  IsMereological.strong_supplementation h

/-- Unrestricted sum existence in `PaperLib.Mereology.IsSum` form for a mereological relation
`R`. -/
theorem IsMereological.exists_isSum [IsMereological R] {X : Set M} (hX : X.Nonempty) :
    ∃ x : M, PaperLib.Mereology.IsSum R x X :=
  PaperLib.Mereology.hasUnrestrictedSums_iff_isSum.mp IsMereological.unrestricted_sums hX

/-- Every classical mereological relation `R` has unique mereological sums. -/
theorem IsMereological.hasUniqueSums [IsMereological R] : PaperLib.Mereology.HasUniqueSums R :=
  PaperLib.Mereology.hasUniqueSums_of_strongSupplementation IsMereological.strong_supplementation

/-- Uniqueness of `R`-sums for a classical mereological relation `R`. -/
theorem IsMereological.isSum_unique [IsMereological R] {x y : M} {X : Set M}
    (hx : PaperLib.Mereology.IsSum R x X) (hy : PaperLib.Mereology.IsSum R y X) : x = y :=
  IsMereological.hasUniqueSums hx hy

/-- Every nonempty subset `X : Set M` has a unique `R`-sum under a classical mereological relation
`R`. -/
theorem IsMereological.existsUnique_isSum [IsMereological R] {X : Set M} (hX : X.Nonempty) :
    ∃! x : M, PaperLib.Mereology.IsSum R x X :=
  let ⟨x, hx⟩ := IsMereological.exists_isSum hX
  ⟨x, hx, fun _ hy ↦ IsMereological.isSum_unique hy hx⟩

/-- Construct `PaperLib.SetRel.IsMereological R` from a partial-order relation `R` with
unrestricted unique mereological sums via Pietruszczak's theorem. -/
theorem IsMereological.of_hasUniqueSums [R.IsRefl] [SetRel.IsAntisymm R] [R.IsTrans]
    (hsum : PaperLib.Mereology.HasUnrestrictedSums R)
    (huniq : PaperLib.Mereology.HasUniqueSums R) :
    IsMereological R where
  isRefl := inferInstance
  isAntisymm := inferInstance
  isTrans := inferInstance
  strong_supplementation := PaperLib.Mereology.strongSupplementation_of_hasUniqueSums hsum huniq
  unrestricted_sums := hsum

/-- On any subsingleton carrier `M`, the identity relation `SetRel.id` is a classical mereological
relation. -/
instance instIsMereologicalIdOfSubsingleton [Subsingleton M] :
    IsMereological (_root_.SetRel.id : _root_.SetRel M M) where
  isRefl := ⟨fun _ ↦ rfl⟩
  isAntisymm := inferInstance
  isTrans := inferInstance
  strong_supplementation := fun _ _ hnxy ↦ False.elim (hnxy (Subsingleton.elim _ _))
  unrestricted_sums := fun _ ⟨x, hx⟩ ↦
    ⟨x, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ ⟨x, hx, x, rfl, Subsingleton.elim _ _⟩⟩

end IsMereological

end PaperLib.SetRel

namespace PaperLib.Mereology

/-- A partial order `M` is a classical mereological order if its order relation
`PaperLib.SetRel.ofLE M` satisfies strong supplementation and unrestricted mereological sum
existence. -/
class IsMereologicalOrder (M : Type u) [PartialOrder M] : Prop where
  /-- Strong supplementation with respect to `≤`. -/
  strong_supplementation : StrongSupplementation (PaperLib.SetRel.ofLE M)
  /-- Unrestricted mereological sum existence with respect to `≤`. -/
  unrestricted_sums : HasUnrestrictedSums (PaperLib.SetRel.ofLE M)

section OrderBridge

variable {M : Type u}

/-- If `M` is a mereological partial order, then `PaperLib.SetRel.ofLE M` is a classical
mereological relation. -/
instance instIsMereologicalOfLE [PartialOrder M] [IsMereologicalOrder M] :
    PaperLib.SetRel.IsMereological (PaperLib.SetRel.ofLE M) where
  isRefl := inferInstance
  isAntisymm := inferInstance
  isTrans := inferInstance
  strong_supplementation := IsMereologicalOrder.strong_supplementation
  unrestricted_sums := IsMereologicalOrder.unrestricted_sums

/-- A partial order `M` satisfies `PaperLib.Mereology.IsMereologicalOrder M` if and only if
`PaperLib.SetRel.ofLE M` satisfies `PaperLib.SetRel.IsMereological`. -/
theorem isMereologicalOrder_iff_isMereological_ofLE [PartialOrder M] :
    IsMereologicalOrder M ↔ PaperLib.SetRel.IsMereological (PaperLib.SetRel.ofLE M) :=
  ⟨fun _ ↦ inferInstance, fun h ↦ ⟨h.strong_supplementation, h.unrestricted_sums⟩⟩

/-- Every classical mereological relation `R : SetRel M M` induces a
`PaperLib.Mereology.IsMereologicalOrder` on `M` equipped with `PaperLib.SetRel.toPartialOrder R`. -/
theorem isMereologicalOrder_of_toPartialOrder (R : _root_.SetRel M M)
    [hR : PaperLib.SetRel.IsMereological R] :
    @IsMereologicalOrder M
      (@PaperLib.SetRel.toPartialOrder _ R hR.isRefl hR.isAntisymm hR.isTrans) := by
  have : R.IsRefl := hR.isRefl
  have : PaperLib.SetRel.IsAntisymm R := hR.isAntisymm
  have : R.IsTrans := hR.isTrans
  exact @IsMereologicalOrder.mk M (PaperLib.SetRel.toPartialOrder R)
    ((PaperLib.SetRel.ofLE_toPartialOrder R).symm ▸
      PaperLib.SetRel.IsMereological.strong_supplementation (R := R))
    ((PaperLib.SetRel.ofLE_toPartialOrder R).symm ▸
      PaperLib.SetRel.IsMereological.unrestricted_sums (R := R))

/-- Construct `PaperLib.Mereology.IsMereologicalOrder M` on a partial order `M` from unrestricted
unique mereological sums via Pietruszczak's theorem. -/
theorem IsMereologicalOrder.of_hasUniqueSums [PartialOrder M]
    (hsum : HasUnrestrictedSums (PaperLib.SetRel.ofLE M))
    (huniq : HasUniqueSums (PaperLib.SetRel.ofLE M)) :
    IsMereologicalOrder M where
  strong_supplementation := strongSupplementation_of_hasUniqueSums hsum huniq
  unrestricted_sums := hsum

/-- The unique mereological sum of a nonempty subset `X : Set M` in a classical mereological
order `M`. -/
noncomputable def theSum [PartialOrder M] [IsMereologicalOrder M]
    (X : Set M) (hX : X.Nonempty) : M :=
  (PaperLib.SetRel.IsMereological.exists_isSum (R := PaperLib.SetRel.ofLE M) hX).choose

/-- Explicit `Exists.choose` characterization of `PaperLib.Mereology.theSum`. -/
theorem theSum_def [PartialOrder M] [IsMereologicalOrder M]
    (X : Set M) (hX : X.Nonempty) :
    theSum X hX =
      (PaperLib.SetRel.IsMereological.exists_isSum (R := PaperLib.SetRel.ofLE M) hX).choose := by
  rfl

/-- For any nonempty subset `X : Set M` of a classical mereological order, `theSum X hX` is a
mereological sum of `X` with respect to `≤`. -/
theorem theSum_isSum [PartialOrder M] [IsMereologicalOrder M]
    (X : Set M) (hX : X.Nonempty) :
    IsSum (PaperLib.SetRel.ofLE M) (theSum X hX) X :=
  (PaperLib.SetRel.IsMereological.exists_isSum (R := PaperLib.SetRel.ofLE M) hX).choose_spec

/-- In a classical mereological order, `theSum X hX = x` holds if and only if `x` is a
mereological sum of `X` with respect to `≤`. -/
@[simp]
theorem theSum_eq_iff [PartialOrder M] [IsMereologicalOrder M]
    {X : Set M} (hX : X.Nonempty) {x : M} :
    theSum X hX = x ↔ IsSum (PaperLib.SetRel.ofLE M) x X :=
  ⟨fun h ↦ h ▸ theSum_isSum X hX,
    fun hx ↦ PaperLib.SetRel.IsMereological.isSum_unique (theSum_isSum X hX) hx⟩

/-- Every nonempty subset collection `{s : Set α // s.Nonempty}` ordered by inclusion forms a
classical mereological order (the canonical Tarski model of nonempty sets). -/
instance instIsMereologicalOrderNonemptySet {α : Type u} :
    IsMereologicalOrder {s : Set α // s.Nonempty} where
  strong_supplementation := by
    rintro ⟨s, _⟩ ⟨t, _⟩ hnst
    have hex : ∃ a ∈ s, a ∉ t :=
      Classical.byContradiction fun h ↦
        hnst fun a has ↦ Classical.byContradiction fun hat ↦ h ⟨a, has, hat⟩
    obtain ⟨a, has, hat⟩ := hex
    refine ⟨⟨{a}, ⟨a, rfl⟩⟩, fun b hb ↦ hb ▸ has, ?_⟩
    rintro ⟨⟨u, b, hbu⟩, hua, hut⟩
    exact hat (hua hbu ▸ hut hbu)
  unrestricted_sums := by
    rintro X ⟨⟨s₀, a₀, ha₀⟩, hs₀⟩
    refine ⟨⟨{a : α | ∃ s ∈ X, a ∈ s.1}, a₀, ⟨s₀, ⟨a₀, ha₀⟩⟩, hs₀, ha₀⟩,
      fun s hs a has ↦ ⟨s, hs, has⟩, ?_⟩
    rintro ⟨u, a, hau⟩ hux
    obtain ⟨y, hyX, hay⟩ := hux hau
    exact ⟨y, hyX, ⟨{a}, ⟨a, rfl⟩⟩, fun b hb ↦ hb ▸ hay, fun b hb ↦ hb ▸ hau⟩

end OrderBridge

end PaperLib.Mereology
