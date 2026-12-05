/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import TauCeti.MeasureTheory.Constructions.Polish.Graph

/-!
# Borel Abelian Groups, Symmetric 2-Cocycles, and Rational Open Boxes

This module develops foundational structures and lemmas for Borel abelian groups, algebraic
abelian 2-cocycles, and rational open boxes on `EuclideanSpace ℝ (Fin N)`, verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Borel abelian groups** (`BorelAddGroup.IsBorelAddGroup`): standard Borel additive commutative
  groups with Borel measurable addition, automatic instances for countable standard Borel groups
  and Polish topological additive groups, and automatic Borel measurability of negation and
  subtraction via the Borel graph theorem;
- **Symmetric and normalized abelian 2-cocycles** (`BorelAddGroup.IsSymmCocycle`,
  `BorelAddGroup.IsAbelianCocycle`, `BorelAddGroup.AbelianCocycle`), coboundaries
  (`BorelAddGroup.coboundary`, `BorelAddGroup.IsCoboundary`), and recursive multi-argument cocycle
  extensions (`BorelAddGroup.multiCocycle`) satisfying concatenation, permutation invariance,
  coboundary telescoping, and replication formulas;
- **Rational open intervals and boxes** (`BorelAddGroup.RatInterval`, `BorelAddGroup.CohenCond`,
  `BorelAddGroup.CohenPairCond`, `BorelAddGroup.CohenBox`, `BorelAddGroup.boxSet`) ordered
  coordinatewise by reverse inclusion, with openness, non-emptiness, countability, and order
  characterization via box inclusion.

## Main definitions

- `BorelAddGroup.IsBorelAddGroup`: standard Borel additive commutative group class.
- `BorelAddGroup.IsSymmCocycle`, `BorelAddGroup.IsAbelianCocycle`,
  `BorelAddGroup.AbelianCocycle`: symmetric and normalized abelian 2-cocycles.
- `BorelAddGroup.coboundary`, `BorelAddGroup.IsCoboundary`: coboundaries $C_h$ and coboundary
  predicate.
- `BorelAddGroup.multiCocycle`: recursive multi-argument cocycle extension on finite lists.
- `BorelAddGroup.RatInterval`, `BorelAddGroup.RatInterval.len`, `BorelAddGroup.RatInterval.toSet`,
  `BorelAddGroup.RatInterval.midpoint`, `BorelAddGroup.CohenCond`, `BorelAddGroup.CohenPairCond`,
  `BorelAddGroup.CohenBox`, `BorelAddGroup.boxSet`: rational open intervals and multidimensional
  boxes under reverse-inclusion order.

## Main results

- `BorelAddGroup.instIsBorelAddGroupOfCountable`, `BorelAddGroup.instIsBorelAddGroupOfPolish`:
  automatic abelian Borel group instances for countable standard Borel groups and Polish
  topological additive groups.
- `BorelAddGroup.instMeasurableNegOfIsBorelAddGroup`,
  `BorelAddGroup.instMeasurableSub₂OfIsBorelAddGroup`: automatic Borel measurability of negation
  and subtraction.
- `BorelAddGroup.IsSymmCocycle.assoc_eq`, `BorelAddGroup.symmCocycle_swap_sub`,
  `BorelAddGroup.isSymmCocycle_coboundary`, `BorelAddGroup.coboundary_add`,
  `BorelAddGroup.coboundary_neg`, `BorelAddGroup.coboundary_sub`: algebraic cocycle and
  coboundary identities.
- `BorelAddGroup.multiCocycle_append`, `BorelAddGroup.multiCocycle_concat`,
  `BorelAddGroup.multiCocycle_cons_of_ne_nil`, `BorelAddGroup.multiCocycle_perm`,
  `BorelAddGroup.multiCocycle_coboundary`, `BorelAddGroup.multiCocycle_add`,
  `BorelAddGroup.multiCocycle_sub_const`, `BorelAddGroup.multiCocycle_replicate`:
  multi-argument cocycle identities on finite lists.
- `BorelAddGroup.RatInterval.le_iff_toSet_subset`, `BorelAddGroup.isOpen_boxSet`,
  `BorelAddGroup.nonempty_boxSet`, `BorelAddGroup.boxSet_mono`,
  `BorelAddGroup.le_iff_boxSet_subset`: openness, non-emptiness, and reverse-inclusion order
  characterization of rational boxes.

## References

* K. Kunen, *Set Theory: An Introduction to Independence Proofs* (1980), North-Holland, Amsterdam,
  Ch. VII (Forcing with Rational Open Intervals and Finite Product Conditions), ISBN
  978-0-444-85401-8.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics 38, Chapter 6, Section 6.6 (Extensions of Groups and Factor Sets),
  doi:10.1017/cbo9781139644136, ISBN 0-521-43500-5, MR1269324.
* [A. S. Kechris, *Classical descriptive set theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Ch. II, Sections 12.B--C and 14.C (Theorem 14.12), doi:10.1007/978-1-4612-4190-4,
  ISBN 0-387-94374-9, MR1321597.

## Tags

Borel group, standard Borel space, abelian 2-cocycle, coboundary, rational open box, Cohen forcing
-/

public section

namespace BorelAddGroup

open Function MeasureTheory Set

/-! ### Borel abelian groups -/

/-- An additive commutative group equipped with a measurable space is an abelian Borel group if its
measurable structure is standard Borel (equivalently, Borel isomorphic to a Borel subset of a
Polish space) and group addition is Borel measurable. -/
class IsBorelAddGroup (G : Type*) [AddCommGroup G] [MeasurableSpace G] : Prop extends
    StandardBorelSpace G, MeasurableAdd₂ G

/-- Every countable standard Borel additive commutative group is automatically an abelian Borel
group since its measurable space is discrete. -/
instance instIsBorelAddGroupOfCountable (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    [StandardBorelSpace G] [Countable G] : IsBorelAddGroup G :=
  have : DiscreteMeasurableSpace G := ⟨fun s ↦ s.to_countable.measurableSet⟩
  { toStandardBorelSpace := inferInstance, toMeasurableAdd₂ := ⟨measurable_of_countable _⟩ }

/-- Every Polish topological additive group with its Borel measurable structure is an abelian Borel
group. -/
instance instIsBorelAddGroupOfPolish (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [PolishSpace A] [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A] :
    IsBorelAddGroup A where
  toStandardBorelSpace := inferInstance
  toMeasurableAdd₂ := ⟨continuous_add.measurable⟩

/-- In any abelian Borel group, group negation is Borel measurable because its graph
`{(x, y) | x + y = 0}` is Borel in the standard Borel product `G × G`. -/
instance instMeasurableNegOfIsBorelAddGroup (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    [IsBorelAddGroup G] : MeasurableNeg G := by
  constructor
  rw [← TauCeti.measurableSet_graph_iff_measurable]
  have hgraph : (Neg.neg : G → G).graph = {p : G × G | p.1 + p.2 = 0} := by
    ext ⟨x, y⟩
    simp only [Function.mem_graph, Set.mem_ofPred_eq, neg_eq_iff_add_eq_zero]
  rw [hgraph]
  exact measurable_add (measurableSet_singleton 0)

/-- In any abelian Borel group, group subtraction is Borel measurable on `G × G`. -/
instance instMeasurableSub₂OfIsBorelAddGroup (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    [IsBorelAddGroup G] : MeasurableSub₂ G :=
  ⟨by
    have hsub : (fun p : G × G ↦ p.1 - p.2) = fun p : G × G ↦ p.1 + -p.2 :=
      funext fun p ↦ sub_eq_add_neg p.1 p.2
    rw [hsub]
    exact measurable_fst.add measurable_snd.neg⟩

/-! ### Symmetric and normalized abelian 2-cocycles and coboundaries -/

section AlgebraicCocycles

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]

/-- A binary map `C : A × A → G` is a (not necessarily normalized) symmetric 2-cocycle if it is
symmetric and satisfies `C(x, y) + C(x + y, z) = C(x, z) + C(x + z, y)` for all `x, y, z`. -/
def IsSymmCocycle (C : A × A → G) : Prop :=
  (∀ x y : A, C (x, y) = C (y, x)) ∧
    ∀ x y z : A, C (x, y) + C (x + y, z) = C (x, z) + C (x + z, y)

/-- Definitional unfolding of `IsSymmCocycle`. -/
lemma isSymmCocycle_def (C : A × A → G) :
    IsSymmCocycle C = ((∀ x y : A, C (x, y) = C (y, x)) ∧
      ∀ x y z : A, C (x, y) + C (x + y, z) = C (x, z) + C (x + z, y)) := by rfl

/-- Characterization of `IsSymmCocycle` by symmetry and the 2-cocycle identity. -/
@[simp]
lemma isSymmCocycle_iff {C : A × A → G} :
    IsSymmCocycle C ↔ (∀ x y : A, C (x, y) = C (y, x)) ∧
      ∀ x y z : A, C (x, y) + C (x + y, z) = C (x, z) + C (x + z, y) := by rfl

/-- Symmetry of a symmetric 2-cocycle: `C(x, y) = C(y, x)`. -/
lemma IsSymmCocycle.comm {C : A × A → G} (hC : IsSymmCocycle C) (x y : A) :
    C (x, y) = C (y, x) := hC.1 x y

/-- Defining 2-cocycle identity for a symmetric 2-cocycle. -/
lemma IsSymmCocycle.cocycle_eq {C : A × A → G} (hC : IsSymmCocycle C) (x y z : A) :
    C (x, y) + C (x + y, z) = C (x, z) + C (x + z, y) := hC.2 x y z

/-- Associative 2-cocycle identity: `C(x, y) + C(x + y, z) = C(y, z) + C(x, y + z)`. -/
lemma IsSymmCocycle.assoc_eq {C : A × A → G} (hC : IsSymmCocycle C) (x y z : A) :
    C (x, y) + C (x + y, z) = C (y, z) + C (x, y + z) := by
  calc
    C (x, y) + C (x + y, z) = C (y, x) + C (y + x, z) := by rw [hC.comm x y, add_comm x y]
    _ = C (y, z) + C (y + z, x) := hC.cocycle_eq y x z
    _ = C (y, z) + C (x, y + z) := by rw [hC.comm (y + z) x]

/-- A normalized abelian 2-cocycle `C : A × A → G` satisfies `C(x, 0) = 0` together with symmetry
and the 2-cocycle identity `C(x, y) + C(x + y, z) = C(x, z) + C(x + z, y)`. -/
def IsAbelianCocycle (C : A × A → G) : Prop :=
  (∀ x : A, C (x, 0) = 0) ∧ IsSymmCocycle C

/-- Definitional unfolding of `IsAbelianCocycle`. -/
lemma isAbelianCocycle_def (C : A × A → G) :
    IsAbelianCocycle C = ((∀ x : A, C (x, 0) = 0) ∧ IsSymmCocycle C) := by rfl

/-- Characterization of `IsAbelianCocycle` by normalization at `0`, symmetry, and the 2-cocycle
identity. -/
@[simp]
lemma isAbelianCocycle_iff {C : A × A → G} :
    IsAbelianCocycle C ↔ (∀ x : A, C (x, 0) = 0) ∧
      (∀ x y : A, C (x, y) = C (y, x)) ∧
      ∀ x y z : A, C (x, y) + C (x + y, z) = C (x, z) + C (x + z, y) :=
  and_congr_right' isSymmCocycle_iff

/-- Every normalized abelian 2-cocycle is a symmetric 2-cocycle. -/
lemma IsAbelianCocycle.isSymmCocycle {C : A × A → G} (hC : IsAbelianCocycle C) :
    IsSymmCocycle C := hC.2

/-- Right normalization of an abelian 2-cocycle: `C(x, 0) = 0`. -/
lemma IsAbelianCocycle.map_zero_right {C : A × A → G} (hC : IsAbelianCocycle C) (x : A) :
    C (x, 0) = 0 := hC.1 x

/-- Left normalization of an abelian 2-cocycle: `C(0, x) = 0`. -/
lemma IsAbelianCocycle.map_zero_left {C : A × A → G} (hC : IsAbelianCocycle C) (x : A) :
    C (0, x) = 0 := by
  rw [hC.isSymmCocycle.comm, hC.map_zero_right]

/-- Inverse-pair symmetry of an abelian 2-cocycle: `C(x, -x) = C(-x, x)`. -/
lemma IsAbelianCocycle.neg_symm {C : A × A → G} (hC : IsAbelianCocycle C) (x : A) :
    C (x, -x) = C (-x, x) :=
  hC.isSymmCocycle.comm x (-x)

/-- The zero map is a symmetric 2-cocycle. -/
lemma IsSymmCocycle.zero : IsSymmCocycle (0 : A × A → G) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp only [Pi.zero_apply, add_zero]⟩

/-- The zero map is a normalized abelian 2-cocycle. -/
lemma IsAbelianCocycle.zero : IsAbelianCocycle (0 : A × A → G) :=
  ⟨fun _ ↦ rfl, IsSymmCocycle.zero⟩

/-- Pointwise sum of two symmetric 2-cocycles is a symmetric 2-cocycle. -/
lemma IsSymmCocycle.add {C D : A × A → G} (hC : IsSymmCocycle C) (hD : IsSymmCocycle D) :
    IsSymmCocycle (C + D) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [Pi.add_apply, hC.comm x y, hD.comm x y]
  · simp only [Pi.add_apply]
    have h1 := hC.cocycle_eq x y z
    have h2 := hD.cocycle_eq x y z
    calc
      C (x, y) + D (x, y) + (C (x + y, z) + D (x + y, z)) =
          (C (x, y) + C (x + y, z)) + (D (x, y) + D (x + y, z)) := by abel
      _ = (C (x, z) + C (x + z, y)) + (D (x, z) + D (x + z, y)) := by rw [h1, h2]
      _ = C (x, z) + D (x, z) + (C (x + z, y) + D (x + z, y)) := by abel

/-- Pointwise negation of a symmetric 2-cocycle is a symmetric 2-cocycle. -/
lemma IsSymmCocycle.neg {C : A × A → G} (hC : IsSymmCocycle C) :
    IsSymmCocycle (-C) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [Pi.neg_apply, hC.comm x y]
  · have h := hC.cocycle_eq x y z
    simp only [Pi.neg_apply]
    calc
      -C (x, y) + -C (x + y, z) = -(C (x, y) + C (x + y, z)) := by abel
      _ = -(C (x, z) + C (x + z, y)) := by rw [h]
      _ = -C (x, z) + -C (x + z, y) := by abel

/-- Pointwise difference of two symmetric 2-cocycles is a symmetric 2-cocycle. -/
lemma IsSymmCocycle.sub {C D : A × A → G} (hC : IsSymmCocycle C) (hD : IsSymmCocycle D) :
    IsSymmCocycle (C - D) := by
  rw [sub_eq_add_neg]
  exact hC.add hD.neg

/-- Shifting a symmetric 2-cocycle by a constant `-g₀` yields a symmetric 2-cocycle. -/
lemma IsSymmCocycle.sub_const {C : A × A → G} (hC : IsSymmCocycle C) (g₀ : G) :
    IsSymmCocycle (fun p ↦ C p - g₀) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [hC.comm x y]
  · have h := hC.cocycle_eq x y z
    calc
      (C (x, y) - g₀) + (C (x + y, z) - g₀) = (C (x, y) + C (x + y, z)) - (g₀ + g₀) := by abel
      _ = (C (x, z) + C (x + z, y)) - (g₀ + g₀) := by rw [h]
      _ = (C (x, z) - g₀) + (C (x + z, y) - g₀) := by abel

/-- Pointwise sum of two normalized abelian 2-cocycles is a normalized abelian 2-cocycle. -/
lemma IsAbelianCocycle.add {C D : A × A → G} (hC : IsAbelianCocycle C) (hD : IsAbelianCocycle D) :
    IsAbelianCocycle (C + D) :=
  ⟨fun x ↦ by simp only [Pi.add_apply, hC.map_zero_right, hD.map_zero_right, add_zero],
    hC.isSymmCocycle.add hD.isSymmCocycle⟩

/-- Pointwise negation of a normalized abelian 2-cocycle is a normalized abelian 2-cocycle. -/
lemma IsAbelianCocycle.neg {C : A × A → G} (hC : IsAbelianCocycle C) :
    IsAbelianCocycle (-C) :=
  ⟨fun x ↦ by simp only [Pi.neg_apply, hC.map_zero_right, neg_zero], hC.isSymmCocycle.neg⟩

/-- Pointwise difference of two normalized abelian 2-cocycles is a normalized abelian 2-cocycle. -/
lemma IsAbelianCocycle.sub {C D : A × A → G} (hC : IsAbelianCocycle C) (hD : IsAbelianCocycle D) :
    IsAbelianCocycle (C - D) := by
  rw [sub_eq_add_neg]
  exact hC.add hD.neg

/-- Three-element identity for symmetric 2-cocycles:
`C(x₁, x₂) = C(x₁, x₃) + C(x₁ + x₃, x₂) - C(x₁ + x₂, x₃)`. -/
theorem symmCocycle_swap_sub {C : A × A → G} (hC : IsSymmCocycle C) (x₁ x₂ x₃ : A) :
    C (x₁, x₂) = C (x₁, x₃) + C (x₁ + x₃, x₂) - C (x₁ + x₂, x₃) :=
  eq_sub_of_add_eq (hC.cocycle_eq x₁ x₂ x₃)

/-- The coboundary `C_h(x, y) = h(x) + h(y) - h(x + y)` associated to a map `h : A → G`. -/
def coboundary (h : A → G) : A × A → G :=
  fun p ↦ h p.1 + h p.2 - h (p.1 + p.2)

/-- Definitional unfolding of `coboundary`. -/
lemma coboundary_def (h : A → G) :
    coboundary h = fun p ↦ h p.1 + h p.2 - h (p.1 + p.2) := by rfl

/-- Pointwise formula `coboundary h (x, y) = h x + h y - h (x + y)`. -/
@[simp]
lemma coboundary_apply (h : A → G) (x y : A) :
    coboundary h (x, y) = h x + h y - h (x + y) := by rfl

/-- Every coboundary `coboundary h` is a symmetric 2-cocycle. -/
lemma isSymmCocycle_coboundary (h : A → G) : IsSymmCocycle (coboundary h) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [coboundary_apply, add_comm x y, add_comm (h x) (h y)]
  · simp only [coboundary_apply]
    rw [add_assoc x y z, add_assoc x z y, add_comm z y]
    abel

/-- If `h 0 = 0`, then `coboundary h` is a normalized abelian 2-cocycle. -/
lemma isAbelianCocycle_coboundary {h : A → G} (h0 : h 0 = 0) :
    IsAbelianCocycle (coboundary h) :=
  ⟨fun x ↦ by simp only [coboundary_apply, h0, add_zero, sub_self], isSymmCocycle_coboundary h⟩

/-- Any coboundary witness `h` for a normalized abelian 2-cocycle satisfies `h 0 = 0`. -/
lemma apply_zero_of_eq_coboundary {C : A × A → G} (hC : IsAbelianCocycle C) {h : A → G}
    (heq : C = coboundary h) : h 0 = 0 := by
  have h00 := congrFun heq (0, 0)
  simp only [hC.map_zero_right, coboundary_apply, add_zero, add_sub_cancel_right] at h00
  exact h00.symm

/-- The coboundary of the zero function is `0`. -/
@[simp]
lemma coboundary_zero : coboundary (0 : A → G) = 0 := by
  ext ⟨x, y⟩
  simp only [coboundary_apply, Pi.zero_apply, add_zero, sub_self]

/-- The coboundary of a constant function `fun _ ↦ g` is identically `g`. -/
lemma coboundary_const (g : G) (x y : A) :
    coboundary (fun _ : A ↦ g) (x, y) = g := by
  simp only [coboundary_apply, add_sub_cancel_right]

/-- Linearity of coboundaries under pointwise addition: `C_h + C_k = C_{h+k}`. -/
theorem coboundary_add (h k : A → G) :
    coboundary h + coboundary k = coboundary (h + k) := by
  ext ⟨x, y⟩
  simp only [Pi.add_apply, coboundary_apply]
  abel

/-- Negation of coboundaries: `-C_h = C_{-h}`. -/
theorem coboundary_neg (h : A → G) :
    -coboundary h = coboundary (-h) := by
  ext ⟨x, y⟩
  simp only [Pi.neg_apply, coboundary_apply]
  abel

/-- Subtraction of coboundaries: `C_h - C_k = C_{h-k}`. -/
theorem coboundary_sub (h k : A → G) :
    coboundary h - coboundary k = coboundary (h - k) := by
  ext ⟨x, y⟩
  simp only [Pi.sub_apply, coboundary_apply]
  abel

/-- A binary map `C : A × A → G` is a coboundary if `C = coboundary h` for some `h : A → G`. -/
def IsCoboundary (C : A × A → G) : Prop :=
  ∃ h : A → G, C = coboundary h

/-- Definitional unfolding of `IsCoboundary`. -/
lemma isCoboundary_def (C : A × A → G) :
    IsCoboundary C = (∃ h : A → G, C = coboundary h) := by rfl

/-- Characterization of `IsCoboundary` as existence of a coboundary primitive `h`. -/
@[simp]
lemma isCoboundary_iff {C : A × A → G} :
    IsCoboundary C ↔ ∃ h : A → G, C = coboundary h := by rfl

/-- Multi-argument extension of a binary map `C : A × A → G` to finite lists: empty and singleton
lists evaluate to `0`, and appending an element `z` to a nonempty list `xs` adds `C(∑ xs, z)`. -/
def multiCocycle (C : A × A → G) : List A → G
  | [] => 0
  | [_] => 0
  | x :: y :: rest => C (x, y) + multiCocycle C ((x + y) :: rest)

/-- Value of `multiCocycle C` on the empty list. -/
@[simp]
lemma multiCocycle_nil (C : A × A → G) : multiCocycle C [] = 0 := by
  simp [multiCocycle]

/-- Value of `multiCocycle C` on a singleton list. -/
@[simp]
lemma multiCocycle_singleton (C : A × A → G) (x : A) : multiCocycle C [x] = 0 := by
  simp [multiCocycle]

/-- Value of `multiCocycle C` on a two-element list `[x, y]`. -/
@[simp]
lemma multiCocycle_pair (C : A × A → G) (x y : A) : multiCocycle C [x, y] = C (x, y) := by
  simp [multiCocycle]

/-- Recursive equation for `multiCocycle C` on lists of length at least two. -/
lemma multiCocycle_cons_cons (C : A × A → G) (x y : A) (rest : List A) :
    multiCocycle C (x :: y :: rest) = C (x, y) + multiCocycle C ((x + y) :: rest) := by
  simp [multiCocycle]

/-- Concatenation formula for `multiCocycle`: for any two nonempty lists `xs` and `ys`,
`C(xs ++ ys) = C(xs) + C(ys) + C(∑ xs, ∑ ys)`. -/
theorem multiCocycle_append {C : A × A → G} (hC : IsSymmCocycle C) :
    ∀ {xs ys : List A}, xs ≠ [] → ys ≠ [] →
      multiCocycle C (xs ++ ys) =
        multiCocycle C xs + multiCocycle C ys + C (xs.sum, ys.sum)
  | [], _, hxs, _ => absurd rfl hxs
  | [_], [], _, hys => absurd rfl hys
  | [x], [y], _, _ => by simp
  | [x], y :: z :: rest, _, _ => by
      have ih₁ := multiCocycle_append hC (xs := [x + y]) (ys := z :: rest)
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      have ih₂ := multiCocycle_append hC (xs := [y]) (ys := z :: rest)
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      simp only [List.singleton_append, multiCocycle_cons_cons, multiCocycle_singleton, zero_add,
        List.sum_cons, List.sum_nil, add_zero] at ih₁ ih₂ ⊢
      have hassoc := hC.assoc_eq x y (z + rest.sum)
      rw [ih₁, ih₂]
      calc
        C (x, y) + (multiCocycle C (z :: rest) + C (x + y, z + rest.sum)) =
            multiCocycle C (z :: rest) + (C (x, y) + C (x + y, z + rest.sum)) := by abel
        _ = multiCocycle C (z :: rest) + (C (y, z + rest.sum) + C (x, y + (z + rest.sum))) := by
            rw [hassoc]
        _ = multiCocycle C (z :: rest) + C (y, z + rest.sum) + C (x, y + (z + rest.sum)) := by
            abel
  | x :: y :: rest, ys, _, hys => by
      have ih := multiCocycle_append hC (xs := (x + y) :: rest) (ys := ys)
        (List.cons_ne_nil _ _) hys
      simp only [List.cons_append, multiCocycle_cons_cons, List.sum_cons] at ih ⊢
      rw [ih, add_assoc x y rest.sum]
      abel
termination_by xs ys _ _ => xs.length + ys.length

/-- Recursive step on the right: `C(xs ++ [z]) = C(xs) + C(∑ xs, z)` for any nonempty list `xs`. -/
theorem multiCocycle_concat {C : A × A → G} (hC : IsSymmCocycle C) {xs : List A}
    (hxs : xs ≠ []) (z : A) :
    multiCocycle C (xs ++ [z]) = multiCocycle C xs + C (xs.sum, z) := by
  rw [multiCocycle_append hC hxs (List.cons_ne_nil _ _)]
  simp only [multiCocycle_singleton, add_zero, List.sum_cons, List.sum_nil]

/-- Special-case reduction step: prepending an element `x` gives `C(x :: xs) = C(xs) + C(∑ xs, x)`
for any nonempty list `xs`. -/
theorem multiCocycle_cons_of_ne_nil {C : A × A → G} (hC : IsSymmCocycle C) (x : A)
    {xs : List A} (hxs : xs ≠ []) :
    multiCocycle C (x :: xs) = multiCocycle C xs + C (xs.sum, x) := by
  have h := multiCocycle_append hC (xs := [x]) (ys := xs) (List.cons_ne_nil _ _) hxs
  simpa only [List.singleton_append, multiCocycle_singleton, zero_add, List.sum_cons,
    List.sum_nil, add_zero, hC.comm x xs.sum] using h

/-- Invariance of `multiCocycle C` under arbitrary list permutations. -/
theorem multiCocycle_perm {C : A × A → G} (hC : IsSymmCocycle C) {xs ys : List A}
    (hp : xs.Perm ys) : multiCocycle C xs = multiCocycle C ys := by
  induction hp with
  | nil => rfl
  | @cons x l₁ l₂ hp ih =>
      rcases eq_or_ne l₁ [] with hnil | hne
      · subst hnil
        rw [hp.nil_eq]
      · have hne' : l₂ ≠ [] := by
          rintro rfl
          exact hne hp.eq_nil
        rw [multiCocycle_cons_of_ne_nil hC x hne, multiCocycle_cons_of_ne_nil hC x hne',
          ih, hp.sum_eq]
  | swap x y zs =>
      rcases zs with _ | ⟨z, rest⟩
      · simp only [multiCocycle_pair, hC.comm y x]
      · simp only [multiCocycle_cons_cons, add_comm y x, hC.comm y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Multi-argument coboundary formula:
`C_h(x₁, …, xₙ) = h(x₁) + ⋯ + h(xₙ) - h(x₁ + ⋯ + xₙ)` for every nonempty list. -/
theorem multiCocycle_coboundary (h : A → G) :
    ∀ {xs : List A}, xs ≠ [] →
      multiCocycle (coboundary h) xs = (xs.map h).sum - h xs.sum
  | [], hxs => absurd rfl hxs
  | [x], _ => by simp
  | x :: y :: rest, _ => by
      have ih := multiCocycle_coboundary h (xs := (x + y) :: rest) (List.cons_ne_nil _ _)
      simp only [multiCocycle_cons_cons, ih, List.map_cons, List.sum_cons, coboundary_apply]
      rw [add_assoc x y rest.sum]
      abel

/-- Additivity of `multiCocycle` in the cocycle argument. -/
lemma multiCocycle_add (C D : A × A → G) :
    ∀ xs : List A, multiCocycle (C + D) xs = multiCocycle C xs + multiCocycle D xs
  | [] => by simp
  | [_] => by simp
  | x :: y :: rest => by
      simp only [multiCocycle_cons_cons, Pi.add_apply, multiCocycle_add C D ((x + y) :: rest)]
      abel

/-- Shifting `C` by a constant `-g₀` shifts `multiCocycle C xs` by `-(xs.length - 1) • g₀` for
every nonempty list `xs`. -/
lemma multiCocycle_sub_const (C : A × A → G) (g₀ : G) :
    ∀ {xs : List A}, xs ≠ [] →
      multiCocycle (fun p ↦ C p - g₀) xs = multiCocycle C xs - (xs.length - 1) • g₀
  | [], hxs => absurd rfl hxs
  | [_], _ => by simp
  | x :: y :: rest, _ => by
      have ih := multiCocycle_sub_const C g₀ (xs := (x + y) :: rest) (List.cons_ne_nil _ _)
      simp only [multiCocycle_cons_cons, ih, List.length_cons, Nat.add_sub_cancel]
      have hnsmul : (rest.length + 1) • g₀ = rest.length • g₀ + g₀ :=
        succ_nsmul g₀ rest.length
      rw [hnsmul]
      abel

/-- Replication formula for `multiCocycle` on `k ≥ 1` concatenated copies of a nonempty list. -/
lemma multiCocycle_replicate {C : A × A → G} (hC : IsSymmCocycle C) (xs : List A)
    (hxs : xs ≠ []) :
    ∀ k : ℕ, k ≠ 0 →
      multiCocycle C (List.replicate k xs).flatten =
        k • multiCocycle C xs + multiCocycle C (List.replicate k xs.sum)
  | 0, hk => absurd rfl hk
  | 1, _ => by simp
  | k + 2, _ => by
      have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hflat_ne : (List.replicate (k + 1) xs).flatten ≠ [] := by
        rw [List.replicate_succ, List.flatten_cons]
        exact List.append_ne_nil_of_left_ne_nil hxs _
      have hrep_ne : List.replicate (k + 1) xs.sum ≠ [] := by
        rw [List.replicate_succ]
        exact List.cons_ne_nil _ _
      have hsum :
          (List.replicate (k + 1) xs).flatten.sum = (List.replicate (k + 1) xs.sum).sum := by
        simp only [List.sum_flatten, List.map_replicate, List.sum_replicate]
      have hnsmul : (k + 2) • multiCocycle C xs =
          multiCocycle C xs + (k + 1) • multiCocycle C xs :=
        succ_nsmul' (multiCocycle C xs) (k + 1)
      calc
        multiCocycle C (List.replicate (k + 2) xs).flatten =
            multiCocycle C (xs ++ (List.replicate (k + 1) xs).flatten) := by
            rw [List.replicate_succ, List.flatten_cons]
        _ = multiCocycle C xs + multiCocycle C (List.replicate (k + 1) xs).flatten +
              C (xs.sum, (List.replicate (k + 1) xs).flatten.sum) :=
            multiCocycle_append hC hxs hflat_ne
        _ = multiCocycle C xs +
              ((k + 1) • multiCocycle C xs + multiCocycle C (List.replicate (k + 1) xs.sum)) +
              C ((List.replicate (k + 1) xs.sum).sum, xs.sum) := by
            rw [multiCocycle_replicate hC xs hxs (k + 1) hk1, hsum, hC.comm xs.sum _]
        _ = (k + 2) • multiCocycle C xs +
              (multiCocycle C (List.replicate (k + 1) xs.sum) +
                C ((List.replicate (k + 1) xs.sum).sum, xs.sum)) := by
            rw [hnsmul]; abel
        _ = (k + 2) • multiCocycle C xs + multiCocycle C (List.replicate (k + 2) xs.sum) := by
            rw [← multiCocycle_cons_of_ne_nil hC xs.sum hrep_ne]
            rfl

end AlgebraicCocycles

/-- Bundled normalized abelian 2-cocycle `A × A → G`. -/
@[ext]
structure AbelianCocycle (A G : Type*) [AddCommGroup A] [AddCommGroup G] where
  /-- Underlying binary map `A × A → G`. -/
  toFun : A × A → G
  /-- Normalized abelian 2-cocycle property. -/
  isAbelianCocycle' : IsAbelianCocycle toFun

namespace AbelianCocycle

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]

/-- Function coercion instance for `AbelianCocycle`. -/
instance instFunLike : FunLike (AbelianCocycle A G) (A × A) G :=
  ⟨toFun, fun f g h ↦ by cases f; cases g; congr⟩

/-- Coercion of `AbelianCocycle.mk` returns the underlying binary map. -/
@[simp]
lemma coe_mk (f : A × A → G) (hc : IsAbelianCocycle f) : ⇑(mk f hc) = f := rfl

/-- The underlying map of a bundled `AbelianCocycle` is a normalized abelian 2-cocycle. -/
lemma isAbelianCocycle (C : AbelianCocycle A G) : IsAbelianCocycle ⇑C :=
  C.isAbelianCocycle'

/-- The underlying map of a bundled `AbelianCocycle` is a symmetric 2-cocycle. -/
lemma isSymmCocycle (C : AbelianCocycle A G) : IsSymmCocycle ⇑C :=
  C.isAbelianCocycle.isSymmCocycle

instance instZero : Zero (AbelianCocycle A G) where
  zero := ⟨0, IsAbelianCocycle.zero⟩

/-- The zero bundled abelian 2-cocycle coerces to `0`. -/
@[simp]
lemma coe_zero : ⇑(0 : AbelianCocycle A G) = 0 := rfl

end AbelianCocycle

/-! ### Rational open intervals and multidimensional Cohen boxes -/

/-- A non-empty open interval `(lo, hi)` in `ℝ` with rational endpoints `lo < hi`. -/
@[ext]
structure RatInterval where
  /-- Left rational endpoint. -/
  lo : ℚ
  /-- Right rational endpoint. -/
  hi : ℚ
  /-- Strict order `lo < hi` ensuring non-emptiness. -/
  lt : lo < hi
  deriving DecidableEq

namespace RatInterval

/-- Rational length `hi - lo` of a rational interval. -/
def len (I : RatInterval) : ℚ := I.hi - I.lo

/-- Definitional unfolding of `RatInterval.len`. -/
lemma len_def (I : RatInterval) : I.len = I.hi - I.lo := by rfl

/-- Every rational open interval has strictly positive length. -/
@[simp]
lemma len_pos (I : RatInterval) : 0 < I.len :=
  sub_pos.mpr I.lt

/-- Real open interval `(I.lo, I.hi) ⊆ ℝ`. -/
def toSet (I : RatInterval) : Set ℝ := Set.Ioo (I.lo : ℝ) (I.hi : ℝ)

/-- Definitional unfolding of `RatInterval.toSet`. -/
lemma toSet_def (I : RatInterval) : I.toSet = Set.Ioo (I.lo : ℝ) (I.hi : ℝ) := by rfl

/-- Membership characterization for `RatInterval.toSet`. -/
@[simp]
lemma mem_toSet {I : RatInterval} {t : ℝ} :
    t ∈ I.toSet ↔ (I.lo : ℝ) < t ∧ t < (I.hi : ℝ) := by rfl

/-- Every `RatInterval.toSet` is an open subset of `ℝ`. -/
lemma isOpen_toSet (I : RatInterval) : IsOpen I.toSet := isOpen_Ioo

/-- Every `RatInterval.toSet` is nonempty. -/
lemma nonempty_toSet (I : RatInterval) : I.toSet.Nonempty :=
  Set.nonempty_Ioo.mpr (by exact_mod_cast I.lt)

/-- Rational midpoint `(lo + hi) / 2` lying strictly inside `I.toSet`. -/
def midpoint (I : RatInterval) : ℚ := (I.lo + I.hi) / 2

/-- Definitional unfolding of `RatInterval.midpoint`. -/
lemma midpoint_def (I : RatInterval) : I.midpoint = (I.lo + I.hi) / 2 := by rfl

/-- The rational midpoint of `I` lies in `I.toSet`. -/
lemma midpoint_mem_toSet (I : RatInterval) : (I.midpoint : ℝ) ∈ I.toSet := by
  simp only [mem_toSet, midpoint, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  have hlt : (I.lo : ℝ) < (I.hi : ℝ) := by exact_mod_cast I.lt
  constructor <;> linarith

/-- Cohen forcing order: `I ≤ J` (`I` is stronger than `J`) iff `I.toSet ⊆ J.toSet`. -/
instance instPartialOrder : PartialOrder RatInterval where
  le I J := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
  le_refl I := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩
  le_antisymm I J h₁ h₂ := by
    ext
    · exact le_antisymm h₂.1 h₁.1
    · exact le_antisymm h₁.2 h₂.2

/-- Endpoint characterization of the reverse-inclusion order on `RatInterval`. -/
@[simp]
lemma le_iff {I J : RatInterval} : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by rfl

/-- Equivalence between `I ≤ J` and real interval inclusion `I.toSet ⊆ J.toSet`. -/
lemma le_iff_toSet_subset {I J : RatInterval} : I ≤ J ↔ I.toSet ⊆ J.toSet := by
  rw [le_iff, toSet_def, toSet_def, Set.Ioo_subset_Ioo_iff (by exact_mod_cast I.lt)]
  exact_mod_cast Iff.rfl

instance instCountable : Countable RatInterval :=
  Function.Injective.countable (f := fun I : RatInterval ↦ (I.lo, I.hi))
    (fun I J h ↦ by
      ext
      · exact (Prod.mk.inj h).1
      · exact (Prod.mk.inj h).2)

end RatInterval

/-- Classical 1-dimensional Cohen forcing poset $\mathbb{P}$ of rational open intervals. -/
abbrev CohenCond : Type := RatInterval

/-- 2-dimensional Cohen forcing poset $\mathbb{P}_2 = \mathbb{P} \times \mathbb{P}$ of rational
open rectangles. -/
abbrev CohenPairCond : Type := RatInterval × RatInterval

/-- $N$-dimensional rational open box condition $\mathbb{P}_N = (\mathrm{Fin}\ N \to \mathbb{P})$
ordered coordinatewise by reverse inclusion. -/
abbrev CohenBox (N : ℕ) : Type := Fin N → RatInterval

/-- The open axis-parallel box in `EuclideanSpace ℝ (Fin N)` represented by `p : CohenBox N`. -/
def boxSet {N : ℕ} (p : CohenBox N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ i : Fin N, x i ∈ (p i).toSet}

/-- Definitional unfolding of `boxSet`. -/
lemma boxSet_def {N : ℕ} (p : CohenBox N) :
    boxSet p = {x | ∀ i : Fin N, x i ∈ (p i).toSet} := by rfl

/-- Coordinatewise membership characterization of `boxSet p`. -/
@[simp]
lemma mem_boxSet {N : ℕ} {p : CohenBox N} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ boxSet p ↔ ∀ i : Fin N, ((p i).lo : ℝ) < x i ∧ x i < ((p i).hi : ℝ) := by rfl

/-- Every `boxSet p` is an open subset of `EuclideanSpace ℝ (Fin N)`. -/
lemma isOpen_boxSet {N : ℕ} (p : CohenBox N) : IsOpen (boxSet p) := by
  have heq : boxSet p = ⋂ i : Fin N, (EuclideanSpace.proj i) ⁻¹' (p i).toSet := by
    ext x
    simp only [boxSet_def, mem_iInter, mem_preimage, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (p i).isOpen_toSet.preimage (EuclideanSpace.proj i).continuous

/-- Every `boxSet p` is nonempty. -/
lemma nonempty_boxSet {N : ℕ} (p : CohenBox N) : (boxSet p).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i : Fin N ↦ ((p i).midpoint : ℝ)), fun i ↦ ?_⟩
  exact (p i).midpoint_mem_toSet

/-- Reverse-inclusion monotonicity of `boxSet` in the coordinatewise Cohen forcing order. -/
lemma boxSet_mono {N : ℕ} {p q : CohenBox N} (hpq : p ≤ q) : boxSet p ⊆ boxSet q :=
  fun _ hx i ↦ (RatInterval.le_iff_toSet_subset.mp (hpq i)) (hx i)

/-- Equivalence between `p ≤ q` in `CohenBox N` and box inclusion `boxSet p ⊆ boxSet q`. -/
lemma le_iff_boxSet_subset {N : ℕ} {p q : CohenBox N} : p ≤ q ↔ boxSet p ⊆ boxSet q := by
  refine ⟨boxSet_mono, fun hsub i ↦ RatInterval.le_iff_toSet_subset.mpr fun t ht ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (Function.update (fun j : Fin N ↦ ((p j).midpoint : ℝ)) i t)
  have hx : x ∈ boxSet p := by
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [x] using ht
    · simpa [x, hji] using (p j).midpoint_mem_toSet
  simpa [x] using hsub hx i

-- Non-vacuity checks on intended-domain instances (`ℤ`, `ℝ`, nontrivial coboundary, `CohenBox 2`).
example : IsBorelAddGroup ℤ := inferInstance

example : IsBorelAddGroup ℝ := inferInstance

example : ∃ C : AbelianCocycle ℤ ℤ, C (1, 1) ≠ 0 :=
  ⟨⟨coboundary (fun x : ℤ ↦ x ^ 2), isAbelianCocycle_coboundary (by decide)⟩, by
    simp only [AbelianCocycle.coe_mk, coboundary_apply]
    decide⟩

example : ∃ p q : CohenBox 2, p ≤ q ∧ p ≠ q ∧ (boxSet p).Nonempty := by
  let p : CohenBox 2 := ![⟨1, 2, by norm_num⟩, ⟨1, 2, by norm_num⟩]
  let q : CohenBox 2 := ![⟨0, 3, by norm_num⟩, ⟨0, 3, by norm_num⟩]
  refine ⟨p, q, fun i ↦ ?_, fun h ↦ ?_, nonempty_boxSet p⟩
  · fin_cases i <;> simp only [RatInterval.le_iff, p, q] <;> norm_num
  · have h0 := congrArg (fun b : CohenBox 2 ↦ (b 0).lo) h
    norm_num [p, q] at h0

end BorelAddGroup
