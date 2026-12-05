module

public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Atoms

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Disjoint
import Mathlib.Order.Hom.Order

/-!
# Effective Cantor-Schröder-Bernstein, König's Infinity Lemma, Rado Selection, and Back-and-Forth

This module develops four classical pillars of countable combinatorics and order theory under
standard Lean axioms:

1. **Banach's ancestry-chain decomposition and effective Cantor-Schröder-Bernstein:**
   Given injections `f : α → β` and `g : β → α`, the domains `α` and `β` partition into three
   pairwise disjoint orbit classes (`banachEvenA`/`banachOddA`/`banachInfA` on `α` and
   `banachEvenB`/`banachOddB`/`banachInfB` on `β`). From a computable partial left-inverse on the
   odd-originated set, we build the computable bijection `effectiveCantorBernsteinFun` and
   equivalence `effectiveCantorBernsteinEquiv` without `Classical.choice` in the map definition,
   and package the full orbit classification in `banachPartition_cantorBernstein_orbitClassify`.

2. **König's Infinity Lemma and the discrete Rado Selection Principle:**
   For any prefix-closed, finitely branching infinite tree `T : Set (List α)`, we establish level
   finiteness and prove `konigInfinityLemma_finitelyBranchingTree`, producing an infinite branch
   whose every prefix has infinitely many extensions in `T`. As a corollary, we deduce the discrete
   Rado Selection Principle on `ℕ` (`radoSelection_countable_finiteColor`) and on arbitrary
   countable index types (`radoSelection_countable_finset`).

3. **Explicit countable back-and-forth isomorphisms:**
   - For countable dense linear orders without endpoints, an alternating Cantor zigzag of finite
     partial order isomorphisms yields `countableDenseLinearOrder_cantorZigzagIso`, producing an
     order isomorphism `e : α ≃o β` mapping any prescribed `a₀ : α` to `b₀ : β`.
   - For countable atomless Boolean algebras (characterizing atomlessness via `¬ IsAtom`), a
     refining sequence of paired finite partitions of unity yields
     `countableAtomlessBooleanAlgebra_backForthIso`, mapping any proper nonzero `a₀ : A` to any
     proper nonzero `b₀ : B`.

4. **Concrete shift-map orbit characterizations and rational homogeneity:**
   Explicit shift-map Banach orbit characterizations on `ℕ` (`natShift_mem_banachOddA_iff`,
   `natShift_mem_banachOddB_iff`, `natShift_mem_banachEvenA_iff`) and a Cantor zigzag
   automorphism of `ℚ` sending `0 ↦ 1` (`rat_cantorZigzag_zero_to_one`).

## Main definitions

* `PaperLib.Data.Countable.banachEvenA`, `PaperLib.Data.Countable.banachOddA`,
  `PaperLib.Data.Countable.banachInfA`, `PaperLib.Data.Countable.banachEvenB`,
  `PaperLib.Data.Countable.banachOddB`, `PaperLib.Data.Countable.banachInfB`: Banach orbit
  classes of two maps `f : α → β` and `g : β → α`.
* `PaperLib.Data.Countable.effectiveCantorBernsteinFun`,
  `PaperLib.Data.Countable.effectiveCantorBernsteinEquiv`: computable Cantor-Schröder-Bernstein
  bijection and equivalence.
* `PaperLib.Data.Countable.IsPrefixClosedTree`,
  `PaperLib.Data.Countable.IsFinitelyBranchingTree`: prefix-closed and finitely branching trees
  of finite lists.
* `PaperLib.Data.Countable.IsFinitePartialOrderIso`: finite partial order isomorphisms.

## Main results

* `PaperLib.Data.Countable.banachPartition`,
  `PaperLib.Data.Countable.effectiveCantorBernsteinFun_bijective`,
  `PaperLib.Data.Countable.banachPartition_cantorBernstein_orbitClassify`: Banach's partition
  theorem and effective Cantor-Schröder-Bernstein classification.
* `PaperLib.Data.Countable.IsFinitelyBranchingTree.level_finite`,
  `PaperLib.Data.Countable.konigInfinityLemma_finitelyBranchingTree`: level finiteness and
  König's Infinity Lemma.
* `PaperLib.Data.Countable.radoSelection_countable_finiteColor`,
  `PaperLib.Data.Countable.radoSelection_countable_finset`: discrete countable Rado Selection
  Principle.
* `PaperLib.Data.Countable.denseOrder_extend_left`,
  `PaperLib.Data.Countable.denseOrder_extend_right`,
  `PaperLib.Data.Countable.countableDenseLinearOrder_cantorZigzagIso`,
  `PaperLib.Data.Countable.countableDenseLinearOrder_nonempty_orderIso`: Cantor's back-and-forth
  theorem for countable dense linear orders without endpoints.
* `PaperLib.Data.Countable.isAtomless_iff_not_isAtom`,
  `PaperLib.Data.Countable.countableAtomlessBooleanAlgebra_backForthIso`,
  `PaperLib.Data.Countable.countableAtomlessBooleanAlgebra_nonempty_orderIso`: back-and-forth
  isomorphism for countable atomless Boolean algebras.
* `PaperLib.Data.Countable.natShift_mem_banachOddA_iff`,
  `PaperLib.Data.Countable.natShift_mem_banachOddB_iff`,
  `PaperLib.Data.Countable.natShift_mem_banachEvenA_iff`,
  `PaperLib.Data.Countable.rat_cantorZigzag_zero_to_one`: concrete shift-map orbit
  characterizations and Cantor zigzag automorphism of `ℚ`.

## References

* S. Banach, *Un théorème sur les transformations biunivoques* (1924), Fund. Math. **6**,
  236–239, doi:10.4064/fm-6-1-236-239.
* R. Rado, *Axiomatic Treatment of Rank in Infinite Sets* (1949), Canad. J. Math. **1**,
  337–343, doi:10.4153/cjm-1949-031-1.
* T. Jech, *Set Theory* (2003), 3rd Millennium ed., Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, ISBN 978-3-540-44085-7, doi:10.1007/3-540-44761-x.
* W. Hodges, *A Shorter Model Theory* (1997), Cambridge University Press, ISBN 0-521-58713-1.
* H. B. Enderton, *Elements of Set Theory* (1977), Academic Press, ISBN 978-0-12-238440-0.

## Tags

countable combinatorics, Cantor-Schröder-Bernstein, König's infinity lemma, Rado selection,
back-and-forth
-/

public section

namespace PaperLib.Data.Countable

universe u v

/-! ## Part 1: Banach's Ancestry-Chain Decomposition and Effective Cantor-Schröder-Bernstein -/

section BanachCantorBernstein

variable {α : Type u} {β : Type v}

/-- Elements of `α` whose ancestry chain terminates in `α \ range g` after an even number of
steps. -/
def banachEvenA (f : α → β) (g : β → α) : Set α :=
  {a | ∃ n : ℕ, ∃ a₀ : α, a₀ ∉ Set.range g ∧ (g ∘ f)^[n] a₀ = a}

/-- Elements of `α` whose ancestry chain terminates in `β \ range f` after an odd number of
steps. -/
def banachOddA (f : α → β) (g : β → α) : Set α :=
  {a | ∃ n : ℕ, ∃ b₀ : β, b₀ ∉ Set.range f ∧ g ((f ∘ g)^[n] b₀) = a}

/-- Elements of `α` whose ancestry chain extends infinitely backwards or forms a cycle. -/
def banachInfA (f : α → β) (g : β → α) : Set α := (banachEvenA f g ∪ banachOddA f g)ᶜ

/-- Elements of `β` whose ancestry chain terminates in `α \ range g`. -/
def banachEvenB (f : α → β) (g : β → α) : Set β :=
  {b | ∃ n : ℕ, ∃ a₀ : α, a₀ ∉ Set.range g ∧ f ((g ∘ f)^[n] a₀) = b}

/-- Elements of `β` whose ancestry chain terminates in `β \ range f`. -/
def banachOddB (f : α → β) (g : β → α) : Set β :=
  {b | ∃ n : ℕ, ∃ b₀ : β, b₀ ∉ Set.range f ∧ (f ∘ g)^[n] b₀ = b}

/-- Elements of `β` whose ancestry chain extends infinitely backwards or forms a cycle. -/
def banachInfB (f : α → β) (g : β → α) : Set β := (banachEvenB f g ∪ banachOddB f g)ᶜ

/-- Definitional characterization of `banachEvenA`. -/
theorem banachEvenA_def (f : α → β) (g : β → α) :
    banachEvenA f g = {a | ∃ n : ℕ, ∃ a₀ : α, a₀ ∉ Set.range g ∧ (g ∘ f)^[n] a₀ = a} := by rfl

/-- Definitional characterization of `banachOddA`. -/
theorem banachOddA_def (f : α → β) (g : β → α) :
    banachOddA f g = {a | ∃ n : ℕ, ∃ b₀ : β, b₀ ∉ Set.range f ∧ g ((f ∘ g)^[n] b₀) = a} := by rfl

/-- Definitional characterization of `banachInfA`. -/
theorem banachInfA_def (f : α → β) (g : β → α) :
    banachInfA f g = (banachEvenA f g ∪ banachOddA f g)ᶜ := by rfl

/-- Definitional characterization of `banachEvenB`. -/
theorem banachEvenB_def (f : α → β) (g : β → α) :
    banachEvenB f g = {b | ∃ n : ℕ, ∃ a₀ : α, a₀ ∉ Set.range g ∧ f ((g ∘ f)^[n] a₀) = b} := by rfl

/-- Definitional characterization of `banachOddB`. -/
theorem banachOddB_def (f : α → β) (g : β → α) :
    banachOddB f g = {b | ∃ n : ℕ, ∃ b₀ : β, b₀ ∉ Set.range f ∧ (f ∘ g)^[n] b₀ = b} := by rfl

/-- Definitional characterization of `banachInfB`. -/
theorem banachInfB_def (f : α → β) (g : β → α) :
    banachInfB f g = (banachEvenB f g ∪ banachOddB f g)ᶜ := by rfl

/-- Membership characterization for `banachEvenA`. -/
@[simp] theorem mem_banachEvenA {f : α → β} {g : β → α} {a : α} :
    a ∈ banachEvenA f g ↔ ∃ n : ℕ, ∃ a₀ : α, a₀ ∉ Set.range g ∧ (g ∘ f)^[n] a₀ = a := Iff.rfl

/-- Membership characterization for `banachOddA`. -/
@[simp] theorem mem_banachOddA {f : α → β} {g : β → α} {a : α} :
    a ∈ banachOddA f g ↔ ∃ n : ℕ, ∃ b₀ : β, b₀ ∉ Set.range f ∧ g ((f ∘ g)^[n] b₀) = a := Iff.rfl

/-- Membership characterization for `banachInfA`. -/
@[simp] theorem mem_banachInfA {f : α → β} {g : β → α} {a : α} :
    a ∈ banachInfA f g ↔ a ∉ banachEvenA f g ∧ a ∉ banachOddA f g := by simp [banachInfA]

/-- Membership characterization for `banachEvenB`. -/
@[simp] theorem mem_banachEvenB {f : α → β} {g : β → α} {b : β} :
    b ∈ banachEvenB f g ↔ ∃ n : ℕ, ∃ a₀ : α, a₀ ∉ Set.range g ∧ f ((g ∘ f)^[n] a₀) = b := Iff.rfl

/-- Membership characterization for `banachOddB`. -/
@[simp] theorem mem_banachOddB {f : α → β} {g : β → α} {b : β} :
    b ∈ banachOddB f g ↔ ∃ n : ℕ, ∃ b₀ : β, b₀ ∉ Set.range f ∧ (f ∘ g)^[n] b₀ = b := Iff.rfl

/-- Membership characterization for `banachInfB`. -/
@[simp] theorem mem_banachInfB {f : α → β} {g : β → α} {b : β} :
    b ∈ banachInfB f g ↔ b ∉ banachEvenB f g ∧ b ∉ banachOddB f g := by simp [banachInfB]

private theorem banachInfA_swap (f : α → β) (g : β → α) :
    banachInfA g f = banachInfB f g := by ext b; simp [and_comm]

private theorem iterate_gf_ne_g_iterate_fg {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g)
    {a₀ : α} {b₀ : β} (ha₀ : a₀ ∉ Set.range g) (hb₀ : b₀ ∉ Set.range f) :
    ∀ n m : ℕ, (g ∘ f)^[n] a₀ ≠ g ((f ∘ g)^[m] b₀)
  | 0, m, h => ha₀ ⟨(f ∘ g)^[m] b₀, h.symm⟩
  | n + 1, 0, h => by rw [Function.iterate_succ_apply'] at h; exact hb₀ ⟨(g ∘ f)^[n] a₀, hg h⟩
  | n + 1, m + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact iterate_gf_ne_g_iterate_fg hf hg ha₀ hb₀ n m (hf (hg h))

/-- For injective `f` and `g`, `banachEvenA f g` and `banachOddA f g` are disjoint. -/
theorem banachEvenA_disjoint_banachOddA {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Disjoint (banachEvenA f g) (banachOddA f g) :=
  Set.disjoint_left.mpr fun _ ⟨n, _, ha₀, ha⟩ ⟨m, _, hb₀, hb⟩ =>
    iterate_gf_ne_g_iterate_fg hf hg ha₀ hb₀ n m (ha.trans hb.symm)

/-- `banachEvenA f g` and `banachInfA f g` are disjoint. -/
theorem banachEvenA_disjoint_banachInfA (f : α → β) (g : β → α) :
    Disjoint (banachEvenA f g) (banachInfA f g) :=
  Set.disjoint_left.mpr fun _ ha hinf => (mem_banachInfA.mp hinf).1 ha

/-- `banachOddA f g` and `banachInfA f g` are disjoint. -/
theorem banachOddA_disjoint_banachInfA (f : α → β) (g : β → α) :
    Disjoint (banachOddA f g) (banachInfA f g) :=
  Set.disjoint_left.mpr fun _ ha hinf => (mem_banachInfA.mp hinf).2 ha

/-- The three Banach orbit classes cover all of `α`. -/
theorem banachEvenA_union_oddA_union_infA (f : α → β) (g : β → α) :
    banachEvenA f g ∪ banachOddA f g ∪ banachInfA f g = Set.univ := by
  rw [banachInfA_def, Set.union_compl_self]

/-- For injective `f` and `g`, `banachEvenB f g` and `banachOddB f g` are disjoint. -/
theorem banachEvenB_disjoint_banachOddB {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Disjoint (banachEvenB f g) (banachOddB f g) :=
  (banachEvenA_disjoint_banachOddA hg hf).symm

/-- `banachEvenB f g` and `banachInfB f g` are disjoint. -/
theorem banachEvenB_disjoint_banachInfB (f : α → β) (g : β → α) :
    Disjoint (banachEvenB f g) (banachInfB f g) :=
  Set.disjoint_left.mpr fun _ hb hinf => (mem_banachInfB.mp hinf).1 hb

/-- `banachOddB f g` and `banachInfB f g` are disjoint. -/
theorem banachOddB_disjoint_banachInfB (f : α → β) (g : β → α) :
    Disjoint (banachOddB f g) (banachInfB f g) :=
  Set.disjoint_left.mpr fun _ hb hinf => (mem_banachInfB.mp hinf).2 hb

/-- The three Banach orbit classes cover all of `β`. -/
theorem banachEvenB_union_oddB_union_infB (f : α → β) (g : β → α) :
    banachEvenB f g ∪ banachOddB f g ∪ banachInfB f g = Set.univ := by
  rw [banachInfB_def, Set.union_compl_self]

/-- `f` maps `banachEvenA f g` onto `banachEvenB f g`. -/
theorem image_banachEvenA (f : α → β) (g : β → α) :
    f '' banachEvenA f g = banachEvenB f g := by
  ext b; exact ⟨fun ⟨_, ⟨n, a₀, ha₀, ha⟩, hb⟩ => ⟨n, a₀, ha₀, ha.symm ▸ hb⟩,
    fun ⟨n, a₀, ha₀, hb⟩ => ⟨(g ∘ f)^[n] a₀, ⟨n, a₀, ha₀, rfl⟩, hb⟩⟩

/-- `g` maps `banachOddB f g` onto `banachOddA f g`. -/
theorem image_banachOddB (f : α → β) (g : β → α) :
    g '' banachOddB f g = banachOddA f g := image_banachEvenA g f

/-- For injective `f`, `f a ∈ banachEvenB f g` if and only if `a ∈ banachEvenA f g`. -/
theorem apply_mem_banachEvenB_iff {f : α → β} {g : β → α} (hf : Function.Injective f) (a : α) :
    f a ∈ banachEvenB f g ↔ a ∈ banachEvenA f g :=
  ⟨fun ⟨n, a₀, ha₀, h⟩ => ⟨n, a₀, ha₀, hf h⟩, fun ⟨n, a₀, ha₀, h⟩ => ⟨n, a₀, ha₀, h ▸ rfl⟩⟩

/-- For injective `f`, `f a ∈ banachOddB f g` if and only if `a ∈ banachOddA f g`. -/
theorem apply_mem_banachOddB_iff {f : α → β} {g : β → α} (hf : Function.Injective f) (a : α) :
    f a ∈ banachOddB f g ↔ a ∈ banachOddA f g := by
  refine ⟨fun ⟨n, b₀, hb₀, h⟩ => ?_, fun ⟨n, b₀, hb₀, h⟩ => ⟨n + 1, b₀, hb₀, by
      rw [Function.iterate_succ_apply']; exact congrArg f h⟩⟩
  cases n with
  | zero => exact False.elim (hb₀ ⟨a, h.symm⟩)
  | succ n => rw [Function.iterate_succ_apply'] at h; exact ⟨n, b₀, hb₀, hf h⟩

/-- For injective `g`, `g b ∈ banachOddA f g` if and only if `b ∈ banachOddB f g`. -/
theorem apply_mem_banachOddA_iff {f : α → β} {g : β → α} (hg : Function.Injective g) (b : β) :
    g b ∈ banachOddA f g ↔ b ∈ banachOddB f g := apply_mem_banachEvenB_iff hg b

/-- For injective `g`, `g b ∈ banachEvenA f g` if and only if `b ∈ banachEvenB f g`. -/
theorem apply_mem_banachEvenA_iff {f : α → β} {g : β → α} (hg : Function.Injective g) (b : β) :
    g b ∈ banachEvenA f g ↔ b ∈ banachEvenB f g := apply_mem_banachOddB_iff hg b

/-- For injective `f`, `f a ∈ banachInfB f g` if and only if `a ∈ banachInfA f g`. -/
theorem apply_mem_banachInfB_iff {f : α → β} {g : β → α} (hf : Function.Injective f) (a : α) :
    f a ∈ banachInfB f g ↔ a ∈ banachInfA f g := by
  simp [apply_mem_banachEvenB_iff hf, apply_mem_banachOddB_iff hf]

/-- For injective `f`, `f` maps `banachInfA f g` onto `banachInfB f g`. -/
theorem image_banachInfA {f : α → β} {g : β → α} (hf : Function.Injective f) :
    f '' banachInfA f g = banachInfB f g := by
  ext b; refine ⟨fun ⟨a, ha, h⟩ => h ▸ (apply_mem_banachInfB_iff hf a).mpr ha, fun hb => ?_⟩
  have hrange : b ∈ Set.range f := by
    by_contra hnot; exact (mem_banachInfB.mp hb).2 ⟨0, b, hnot, rfl⟩
  rcases hrange with ⟨a, rfl⟩
  exact ⟨a, (apply_mem_banachInfB_iff hf a).mp hb, rfl⟩

/-- For injective `g`, `g` maps `banachInfB f g` onto `banachInfA f g`. -/
theorem image_banachInfB {f : α → β} {g : β → α} (hg : Function.Injective g) :
    g '' banachInfB f g = banachInfA f g := by
  rw [← banachInfA_swap f g, banachInfA_swap g f]; exact image_banachInfA hg

/-- The complement of `banachEvenA f g ∪ banachInfA f g` is `banachOddA f g`. -/
theorem compl_banachEvenA_union_infA {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (banachEvenA f g ∪ banachInfA f g)ᶜ = banachOddA f g := by
  ext a
  simp only [Set.mem_compl_iff, Set.mem_union, mem_banachInfA, not_or, not_and_or, not_not]
  exact ⟨fun ⟨he, h⟩ => h.resolve_left he,
    fun ho => ⟨fun he => Set.disjoint_left.mp (banachEvenA_disjoint_banachOddA hf hg) he ho,
      Or.inr ho⟩⟩

/-- Banach's partition theorem: `f` maps `banachEvenA ∪ banachInfA` onto `banachEvenB ∪ banachInfB`,
while `g` maps `banachOddB` onto the complement `(banachEvenA ∪ banachInfA)ᶜ`. -/
theorem banachPartition {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    f '' (banachEvenA f g ∪ banachInfA f g) = banachEvenB f g ∪ banachInfB f g ∧
    g '' banachOddB f g = (banachEvenA f g ∪ banachInfA f g)ᶜ :=
  ⟨by rw [Set.image_union, image_banachEvenA, image_banachInfA hf],
   by rw [image_banachOddB, compl_banachEvenA_union_infA hf hg]⟩

/-- Computable Cantor-Schröder-Bernstein map: sends `a ∈ banachOddA f g` to its `g`-preimage via
`gInv` and all other `a` to `f a`, without using `Classical.choice`. -/
def effectiveCantorBernsteinFun {f : α → β} {g : β → α}
    [DecidablePred (· ∈ banachOddA f g)]
    (gInv : ∀ a, a ∈ banachOddA f g → {b : β // g b = a}) (a : α) : β :=
  if h : a ∈ banachOddA f g then (gInv a h).1 else f a

/-- Evaluation of `effectiveCantorBernsteinFun` on `banachOddA f g`. -/
@[simp] theorem effectiveCantorBernsteinFun_of_mem {f : α → β} {g : β → α}
    [DecidablePred (· ∈ banachOddA f g)]
    (gInv : ∀ a, a ∈ banachOddA f g → {b : β // g b = a})
    {a : α} (ha : a ∈ banachOddA f g) :
    effectiveCantorBernsteinFun gInv a = (gInv a ha).1 := by
  dsimp only [effectiveCantorBernsteinFun]; split_ifs; rfl

/-- Evaluation of `effectiveCantorBernsteinFun` outside `banachOddA f g`. -/
@[simp] theorem effectiveCantorBernsteinFun_of_not_mem {f : α → β} {g : β → α}
    [DecidablePred (· ∈ banachOddA f g)]
    (gInv : ∀ a, a ∈ banachOddA f g → {b : β // g b = a})
    {a : α} (ha : a ∉ banachOddA f g) :
    effectiveCantorBernsteinFun gInv a = f a := by
  dsimp only [effectiveCantorBernsteinFun]; split_ifs; rfl

/-- The computable map `effectiveCantorBernsteinFun` is a bijection. -/
theorem effectiveCantorBernsteinFun_bijective {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g)
    [DecidablePred (· ∈ banachOddA f g)]
    (gInv : ∀ a, a ∈ banachOddA f g → {b : β // g b = a}) :
    Function.Bijective (effectiveCantorBernsteinFun gInv) := by
  refine ⟨fun a₁ a₂ heq => ?_, fun b => ?_⟩
  · by_cases h₁ : a₁ ∈ banachOddA f g <;> by_cases h₂ : a₂ ∈ banachOddA f g
    · simp only [effectiveCantorBernsteinFun_of_mem gInv h₁,
        effectiveCantorBernsteinFun_of_mem gInv h₂] at heq
      rw [← (gInv a₁ h₁).2, ← (gInv a₂ h₂).2, heq]
    · simp only [effectiveCantorBernsteinFun_of_mem gInv h₁,
        effectiveCantorBernsteinFun_of_not_mem gInv h₂] at heq
      exact False.elim (h₂ ((apply_mem_banachOddB_iff hf a₂).mp
        (heq ▸ (apply_mem_banachOddA_iff hg _).mp (by rw [(gInv a₁ h₁).2]; exact h₁))))
    · simp only [effectiveCantorBernsteinFun_of_not_mem gInv h₁,
        effectiveCantorBernsteinFun_of_mem gInv h₂] at heq
      exact False.elim (h₁ ((apply_mem_banachOddB_iff hf a₁).mp
        (heq.symm ▸ (apply_mem_banachOddA_iff hg _).mp (by rw [(gInv a₂ h₂).2]; exact h₂))))
    · simp only [effectiveCantorBernsteinFun_of_not_mem gInv h₁,
        effectiveCantorBernsteinFun_of_not_mem gInv h₂] at heq
      exact hf heq
  · by_cases hb : b ∈ banachOddB f g
    · have ha : g b ∈ banachOddA f g := (apply_mem_banachOddA_iff hg b).mpr hb
      exact ⟨g b, by rw [effectiveCantorBernsteinFun_of_mem gInv ha]; exact hg (gInv (g b) ha).2⟩
    · have hrange : b ∈ Set.range f := by by_contra hnot; exact hb ⟨0, b, hnot, rfl⟩
      rcases hrange with ⟨a, rfl⟩
      exact ⟨a, effectiveCantorBernsteinFun_of_not_mem gInv
        fun h => hb ((apply_mem_banachOddB_iff hf a).mpr h)⟩

/-- Computable Cantor-Schröder-Bernstein equivalence `α ≃ β` constructed without `Classical.choice`
from decidable membership in `banachOddA f g` / `banachOddB f g` and computable partial left
inverses `gInv` and `fInv`. -/
def effectiveCantorBernsteinEquiv {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g)
    [DecidablePred (· ∈ banachOddA f g)] [DecidablePred (· ∈ banachOddB f g)]
    (gInv : ∀ a, a ∈ banachOddA f g → {b : β // g b = a})
    (fInv : ∀ b, b ∉ banachOddB f g → {a : α // f a = b}) :
    α ≃ β where
  toFun a := if h : a ∈ banachOddA f g then (gInv a h).1 else f a
  invFun b := if h : b ∈ banachOddB f g then g b else (fInv b h).1
  left_inv a := by
    dsimp only
    by_cases ha : a ∈ banachOddA f g
    · have h1 : (if h : a ∈ banachOddA f g then (gInv a h).1 else f a) = (gInv a ha).1 := by
        simp [ha]
      have hb : (gInv a ha).1 ∈ banachOddB f g :=
        (apply_mem_banachOddA_iff hg _).mp (by rw [(gInv a ha).2]; exact ha)
      rw [h1]; simp only [hb, ↓reduceDIte, (gInv a ha).2]
    · have h1 : (if h : a ∈ banachOddA f g then (gInv a h).1 else f a) = f a := by simp [ha]
      have hb : f a ∉ banachOddB f g := fun h => ha ((apply_mem_banachOddB_iff hf a).mp h)
      rw [h1]; simp only [hb, ↓reduceDIte]; exact hf (fInv (f a) hb).2
  right_inv b := by
    dsimp only
    by_cases hb : b ∈ banachOddB f g
    · have h1 : (if h : b ∈ banachOddB f g then g b else (fInv b h).1) = g b := by simp [hb]
      have ha : g b ∈ banachOddA f g := (apply_mem_banachOddA_iff hg b).mpr hb
      rw [h1]; simp only [ha, ↓reduceDIte]; exact hg (gInv (g b) ha).2
    · have h1 : (if h : b ∈ banachOddB f g then g b else (fInv b h).1) = (fInv b hb).1 := by
        simp [hb]
      have ha : (fInv b hb).1 ∉ banachOddA f g := fun h =>
        hb (by rw [← (fInv b hb).2]; exact (apply_mem_banachOddB_iff hf _).mpr h)
      rw [h1]; simp only [ha, ↓reduceDIte, (fInv b hb).2]

section EffectiveEquivSimp

variable {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g)
  [DecidablePred (· ∈ banachOddA f g)] [DecidablePred (· ∈ banachOddB f g)]
  (gInv : ∀ a, a ∈ banachOddA f g → {b : β // g b = a})
  (fInv : ∀ b, b ∉ banachOddB f g → {a : α // f a = b})

/-- Forward action of `effectiveCantorBernsteinEquiv` on `banachOddA f g`. -/
@[simp] theorem effectiveCantorBernsteinEquiv_apply_of_mem {a : α} (ha : a ∈ banachOddA f g) :
    effectiveCantorBernsteinEquiv hf hg gInv fInv a = (gInv a ha).1 := by
  change (if h : a ∈ banachOddA f g then (gInv a h).1 else f a) = _; split_ifs; rfl

/-- Forward action of `effectiveCantorBernsteinEquiv` outside `banachOddA f g`. -/
@[simp] theorem effectiveCantorBernsteinEquiv_apply_of_not_mem {a : α} (ha : a ∉ banachOddA f g) :
    effectiveCantorBernsteinEquiv hf hg gInv fInv a = f a := by
  change (if h : a ∈ banachOddA f g then (gInv a h).1 else f a) = _; split_ifs; rfl

/-- Inverse action of `effectiveCantorBernsteinEquiv` on `banachOddB f g`. -/
@[simp] theorem effectiveCantorBernsteinEquiv_symm_apply_of_mem {b : β} (hb : b ∈ banachOddB f g) :
    (effectiveCantorBernsteinEquiv hf hg gInv fInv).symm b = g b := by
  change (if h : b ∈ banachOddB f g then g b else (fInv b h).1) = _; split_ifs; rfl

/-- Inverse action of `effectiveCantorBernsteinEquiv` outside `banachOddB f g`. -/
@[simp] theorem effectiveCantorBernsteinEquiv_symm_apply_of_not_mem {b : β}
    (hb : b ∉ banachOddB f g) :
    (effectiveCantorBernsteinEquiv hf hg gInv fInv).symm b = (fInv b hb).1 := by
  change (if h : b ∈ banachOddB f g then g b else (fInv b h).1) = _; split_ifs; rfl

end EffectiveEquivSimp

/-- Complete Banach ancestry-chain orbit classification and Cantor-Schröder-Bernstein theorem:
for injective `f : α → β` and `g : β → α`, both `α` and `β` decompose into three pairwise disjoint
orbit classes covering the whole type, Banach's partition equations hold, and there exists a
bijection `e : α ≃ β` agreeing with `f` on `banachEvenA ∪ banachInfA` and with `g⁻¹` on
`banachOddA` (and symmetrically for `e.symm`). -/
theorem banachPartition_cantorBernstein_orbitClassify
    {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (Disjoint (banachEvenA f g) (banachOddA f g) ∧
      Disjoint (banachEvenA f g) (banachInfA f g) ∧
      Disjoint (banachOddA f g) (banachInfA f g) ∧
      banachEvenA f g ∪ banachOddA f g ∪ banachInfA f g = Set.univ) ∧
    (Disjoint (banachEvenB f g) (banachOddB f g) ∧
      Disjoint (banachEvenB f g) (banachInfB f g) ∧
      Disjoint (banachOddB f g) (banachInfB f g) ∧
      banachEvenB f g ∪ banachOddB f g ∪ banachInfB f g = Set.univ) ∧
    (f '' (banachEvenA f g ∪ banachInfA f g) = banachEvenB f g ∪ banachInfB f g ∧
      g '' banachOddB f g = (banachEvenA f g ∪ banachInfA f g)ᶜ) ∧
    ∃ e : α ≃ β,
      (∀ a ∈ banachEvenA f g ∪ banachInfA f g, e a = f a) ∧
      (∀ a ∈ banachOddA f g, g (e a) = a) ∧
      (∀ b ∈ banachOddB f g, e.symm b = g b) ∧
      (∀ b ∈ banachEvenB f g ∪ banachInfB f g, f (e.symm b) = b) := by
  classical
  refine ⟨⟨banachEvenA_disjoint_banachOddA hf hg, banachEvenA_disjoint_banachInfA f g,
      banachOddA_disjoint_banachInfA f g, banachEvenA_union_oddA_union_infA f g⟩,
    ⟨banachEvenB_disjoint_banachOddB hf hg, banachEvenB_disjoint_banachInfB f g,
      banachOddB_disjoint_banachInfB f g, banachEvenB_union_oddB_union_infB f g⟩,
    banachPartition hf hg, ?_⟩
  let gInv : ∀ a, a ∈ banachOddA f g → {b : β // g b = a} := fun a ha =>
    have hex : ∃ b, g b = a := by rcases ha with ⟨n, b₀, _, rfl⟩; exact ⟨(f ∘ g)^[n] b₀, rfl⟩
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let fInv : ∀ b, b ∉ banachOddB f g → {a : α // f a = b} := fun b hb =>
    have hex : ∃ a, f a = b := by by_contra hnot; exact hb ⟨0, b, hnot, rfl⟩
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  refine ⟨effectiveCantorBernsteinEquiv hf hg gInv fInv, fun a ha => ?_, fun a ha => ?_,
    fun b hb => effectiveCantorBernsteinEquiv_symm_apply_of_mem hf hg gInv fInv hb,
    fun b hb => ?_⟩
  · exact effectiveCantorBernsteinEquiv_apply_of_not_mem hf hg gInv fInv
      (by rw [← compl_banachEvenA_union_infA hf hg]; exact (· ha))
  · rw [effectiveCantorBernsteinEquiv_apply_of_mem hf hg gInv fInv ha]; exact (gInv a ha).2
  · have hnot : b ∉ banachOddB f g := hb.elim
      (fun h ho => Set.disjoint_left.mp (banachEvenB_disjoint_banachOddB hf hg) h ho)
      (fun h => (mem_banachInfB.mp h).2)
    rw [effectiveCantorBernsteinEquiv_symm_apply_of_not_mem hf hg gInv fInv hnot]
    exact (fInv b hnot).2

end BanachCantorBernstein

/-! ## Part 2: König's Infinity Lemma and Discrete Rado Selection Principle -/

section KonigAndRado

/-- A set of finite sequences `T : Set (List α)` is a prefix-closed tree if it contains the empty
sequence `[]` and is closed under dropping the last element. -/
def IsPrefixClosedTree {α : Type u} (T : Set (List α)) : Prop :=
  [] ∈ T ∧ ∀ s : List α, ∀ a : α, s ++ [a] ∈ T → s ∈ T

/-- A set of finite sequences `T : Set (List α)` is a finitely branching tree if it is prefix-closed
and every node `s ∈ T` has only finitely many immediate children `a` with `s ++ [a] ∈ T`. -/
def IsFinitelyBranchingTree {α : Type u} (T : Set (List α)) : Prop :=
  IsPrefixClosedTree T ∧ ∀ s ∈ T, {a : α | s ++ [a] ∈ T}.Finite

/-- Definitional characterization of `IsPrefixClosedTree`. -/
theorem isPrefixClosedTree_iff {α : Type u} {T : Set (List α)} :
    IsPrefixClosedTree T ↔ [] ∈ T ∧ ∀ s : List α, ∀ a : α, s ++ [a] ∈ T → s ∈ T := Iff.rfl

/-- Definitional characterization of `IsFinitelyBranchingTree`. -/
theorem isFinitelyBranchingTree_iff {α : Type u} {T : Set (List α)} :
    IsFinitelyBranchingTree T ↔
      IsPrefixClosedTree T ∧ ∀ s ∈ T, {a : α | s ++ [a] ∈ T}.Finite := Iff.rfl

/-- A prefix-closed tree is closed under arbitrary prefixes. -/
theorem IsPrefixClosedTree.append_left {α : Type u} {T : Set (List α)}
    (hT : IsPrefixClosedTree T) {s t : List α} (hst : s ++ t ∈ T) : s ∈ T := by
  induction t using List.reverseRecOn with
  | nil => simpa using hst
  | append_singleton t a ih => rw [← List.append_assoc] at hst; exact ih (hT.2 (s ++ t) a hst)

/-- A prefix-closed tree is closed under `List.take`. -/
theorem IsPrefixClosedTree.take {α : Type u} {T : Set (List α)}
    (hT : IsPrefixClosedTree T) {s : List α} (hs : s ∈ T) (n : ℕ) : s.take n ∈ T :=
  hT.append_left (t := s.drop n) (by simpa [List.take_append_drop] using hs)

/-- Every level `{s ∈ T | s.length = n}` of a finitely branching tree is finite. -/
theorem IsFinitelyBranchingTree.level_finite {α : Type u} {T : Set (List α)}
    (hT : IsFinitelyBranchingTree T) (n : ℕ) :
    {s ∈ T | s.length = n}.Finite := by
  induction n with
  | zero => exact (Set.finite_singleton ([] : List α)).subset fun _ hs =>
      List.eq_nil_of_length_eq_zero hs.2
  | succ n ih =>
    refine (ih.biUnion fun s hs => (hT.2 s hs.1).image (fun a => s ++ [a])).subset fun u hu => ?_
    rcases List.eq_nil_or_concat u with rfl | ⟨s, a, rfl⟩
    · simp at hu
    · rw [List.concat_eq_append] at hu ⊢
      exact Set.mem_iUnion₂.mpr ⟨s, ⟨hT.1.2 s a hu.1, by simpa using hu.2⟩, a, hu.1, rfl⟩

private theorem konig_step {α : Type u} {T : Set (List α)}
    (hT : IsFinitelyBranchingTree T) {s : List α} (hs : s ∈ T)
    (hinf : {u : List α | s ++ u ∈ T}.Infinite) :
    ∃ a : α, s ++ [a] ∈ T ∧ {u : List α | (s ++ [a]) ++ u ∈ T}.Infinite := by
  by_contra hno; push Not at hno
  refine hinf (((Set.finite_singleton ([] : List α)).union
    ((hT.2 s hs).biUnion fun a ha => (hno a ha).image (fun v => a :: v))).subset fun u hu => ?_)
  cases u with
  | nil => exact Or.inl rfl
  | cons a v =>
    have hsv : (s ++ [a]) ++ v ∈ T := by simpa [List.append_assoc] using hu
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, hT.1.append_left hsv, v, hsv, rfl⟩)

/-- **König's Infinity Lemma:** Every infinite finitely branching prefix-closed tree
`T : Set (List α)` contains an infinite branch `p : ℕ → α` whose every finite prefix lies in `T`
and admits infinitely many extensions in `T`. -/
theorem konigInfinityLemma_finitelyBranchingTree {α : Type u} {T : Set (List α)}
    (hT : IsFinitelyBranchingTree T) (hinf : T.Infinite) :
    ∃ p : ℕ → α,
      (∀ n : ℕ, List.ofFn (fun i : Fin n => p i) ∈ T) ∧
      (∀ n : ℕ, {u : List α | List.ofFn (fun i : Fin n => p i) ++ u ∈ T}.Infinite) := by
  let Node := {s : List α // s ∈ T ∧ {u : List α | s ++ u ∈ T}.Infinite}
  let nextA : Node → α := fun s => Classical.choose (konig_step hT s.2.1 s.2.2)
  let seq : ℕ → Node := fun n => Nat.rec ⟨[], hT.1.1, by simpa using hinf⟩
    (fun _ s => ⟨s.1 ++ [nextA s], Classical.choose_spec (konig_step hT s.2.1 s.2.2)⟩) n
  let p : ℕ → α := fun n => nextA (seq n)
  have hseq : ∀ n : ℕ, List.ofFn (fun i : Fin n => p i) = (seq n).1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [List.ofFn_succ', List.concat_eq_append, ih]
  exact ⟨p, fun n => hseq n ▸ (seq n).2.1, fun n => hseq n ▸ (seq n).2.2⟩

/-- **Discrete Rado Selection Principle on `ℕ`:** Given finite color sets `C : ℕ → Finset β` and
local colorings `φ n : Fin n → β` respecting `C`, there exists a global coloring `Φ : ℕ → β`
agreeing with some local coloring `φ m` (`m ≥ n`) on every initial segment `Fin n`. -/
theorem radoSelection_countable_finiteColor {β : Type u}
    (C : ℕ → Finset β) (φ : ∀ n : ℕ, Fin n → β)
    (hφ : ∀ (n : ℕ) (i : Fin n), φ n i ∈ C i) :
    ∃ Φ : ℕ → β,
      (∀ k : ℕ, Φ k ∈ C k) ∧
      ∀ n : ℕ, ∃ m : ℕ, ∃ hm : n ≤ m,
        ∀ i : Fin n, Φ i = φ m ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := by
  let T : Set (List β) :=
    {s | ∃ m : ℕ, ∃ hm : s.length ≤ m,
      ∀ i : Fin s.length, s[i] = φ m ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩}
  have hfb : IsFinitelyBranchingTree T := by
    refine ⟨⟨⟨0, le_rfl, fun i => Fin.elim0 i⟩, ?_⟩, fun s _ => (C s.length).finite_toSet.subset ?_⟩
    · rintro s a ⟨m, hm, hmem⟩
      exact ⟨m, Nat.le_trans (by simp) hm, fun i => by
        simpa [List.getElem_append_left i.2] using hmem ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩⟩
    · rintro a ⟨m, hm, hmem⟩
      have hlt : s.length < (s ++ [a]).length := by simp
      have ha : a = φ m ⟨s.length, Nat.lt_of_lt_of_le hlt hm⟩ := by simpa using hmem ⟨s.length, hlt⟩
      exact ha ▸ hφ m ⟨s.length, Nat.lt_of_lt_of_le hlt hm⟩
  have hinf : T.Infinite := by
    let g : ℕ → List β := fun n => List.ofFn (fun i : Fin n => φ n i)
    refine (Set.infinite_range_of_injective (f := g) fun _ _ h => by
      have hlen := congrArg List.length h; simpa [g] using hlen).mono ?_
    rintro _ ⟨n, rfl⟩; exact ⟨n, by simp [g], fun i => by simp [g]⟩
  rcases konigInfinityLemma_finitelyBranchingTree hfb hinf with ⟨Φ, hΦ, _⟩
  have hlocal : ∀ n : ℕ, ∃ m : ℕ, ∃ hm : n ≤ m,
      ∀ i : Fin n, Φ i = φ m ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := fun n => by
    rcases hΦ n with ⟨m, hm, hmem⟩
    exact ⟨m, by simpa using hm, fun i => by simpa using hmem ⟨i.1, by simp⟩⟩
  refine ⟨Φ, fun k => ?_, hlocal⟩
  rcases hlocal (k + 1) with ⟨m, hm, hagree⟩
  exact hagree ⟨k, Nat.lt_succ_self k⟩ ▸ hφ m ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm⟩

/-- **General countable Rado Selection Principle:** For any countable index type `ι`, finite color
sets `C : ι → Finset β`, and local choice functions `ψ : Finset ι → ι → β` respecting `C` on each
finite subset, there exists a global selection `Ψ : ι → β` agreeing on every finite `S : Finset ι`
with `ψ S'` for some finite superset `S' ⊇ S`. -/
theorem radoSelection_countable_finset {ι : Type u} {β : Type v} [Countable ι]
    (C : ι → Finset β) (ψ : Finset ι → ι → β)
    (hψ : ∀ (S : Finset ι) (x : ι), x ∈ S → ψ S x ∈ C x) :
    ∃ Ψ : ι → β,
      (∀ x : ι, Ψ x ∈ C x) ∧
      ∀ S : Finset ι, ∃ S' : Finset ι, S ⊆ S' ∧ ∀ x ∈ S, Ψ x = ψ S' x := by
  classical
  by_cases hne : Nonempty ι
  · rcases exists_surjective_nat ι with ⟨e, he⟩
    let seg : ℕ → Finset ι := fun n => (Finset.range n).image e
    have hseg : ∀ {n m : ℕ}, n ≤ m → seg n ⊆ seg m := fun h =>
      Finset.image_subset_image (Finset.range_mono h)
    let φ : ∀ n : ℕ, Fin n → β := fun n i => ψ (seg n) (e i)
    have hφ : ∀ (n : ℕ) (i : Fin n), φ n i ∈ C (e i) := fun n i =>
      hψ (seg n) (e i) (Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩)
    rcases radoSelection_countable_finiteColor (fun k => C (e k)) φ hφ with ⟨Φ, hΦC, hΦ⟩
    have hcoh : ∀ k₁ k₂ : ℕ, e k₁ = e k₂ → Φ k₁ = Φ k₂ := fun k₁ k₂ heq => by
      rcases hΦ (max k₁ k₂ + 1) with ⟨m, _, hagree⟩
      have h1 := hagree ⟨k₁, Nat.lt_succ_of_le (le_max_left k₁ k₂)⟩
      have h2 := hagree ⟨k₂, Nat.lt_succ_of_le (le_max_right k₁ k₂)⟩
      dsimp [φ] at h1 h2; rw [h1, h2, heq]
    let Ψ : ι → β := fun x => Φ (Classical.choose (he x))
    have hΨe : ∀ k : ℕ, Ψ (e k) = Φ k := fun k => hcoh _ k (Classical.choose_spec (he (e k)))
    refine ⟨Ψ, fun x => by rcases he x with ⟨k, rfl⟩; exact hΨe k ▸ hΦC k, fun S => ?_⟩
    have hcover : ∃ n : ℕ, S ⊆ seg n := by
      induction S using Finset.induction with
      | empty => exact ⟨0, Finset.empty_subset _⟩
      | insert a s _ ih =>
        rcases ih with ⟨n, hn⟩; rcases he a with ⟨k, rfl⟩
        refine ⟨max n (k + 1), fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right n (k + 1))), rfl⟩
        · exact hseg (le_max_left n (k + 1)) (hn hxs)
    rcases hcover with ⟨n, hSn⟩; rcases hΦ n with ⟨m, hm, hagree⟩
    refine ⟨seg m, hSn.trans (hseg hm), fun x hx => ?_⟩
    rcases Finset.mem_image.mp (hSn hx) with ⟨i, hi, rfl⟩
    exact hΨe i ▸ hagree ⟨i, Finset.mem_range.mp hi⟩
  · have hι : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨hι.elim, fun x => hι.elim x, fun _ => ⟨∅, fun x _ => hι.elim x, fun x _ => hι.elim x⟩⟩

end KonigAndRado

/-! ## Part 3A: Cantor's Back-and-Forth Theorem for Countable Dense Linear Orders -/

section CantorBackForth

/-- A finite list of pairs `L : List (α × β)` is a finite partial order isomorphism if strict order
on first coordinates coincides with strict order on second coordinates across all pairs in `L`. -/
def IsFinitePartialOrderIso {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (L : List (α × β)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, p.1 < q.1 ↔ p.2 < q.2

/-- Definitional characterization of `IsFinitePartialOrderIso`. -/
theorem isFinitePartialOrderIso_iff {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] {L : List (α × β)} :
    IsFinitePartialOrderIso L ↔ ∀ p ∈ L, ∀ q ∈ L, p.1 < q.1 ↔ p.2 < q.2 := Iff.rfl

private theorem isFinitePartialOrderIso_eq_iff {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] {L : List (α × β)}
    (hL : IsFinitePartialOrderIso L) {p q : α × β} (hp : p ∈ L) (hq : q ∈ L) :
    p.1 = q.1 ↔ p.2 = q.2 :=
  ⟨fun h => (lt_trichotomy p.2 q.2).elim (fun hlt => absurd (h ▸ (hL p hp q hq).mpr hlt)
      (lt_irrefl _)) fun h' => h'.elim id (fun hgt =>
        absurd (h ▸ (hL q hq p hp).mpr hgt) (lt_irrefl _)),
   fun h => (lt_trichotomy p.1 q.1).elim (fun hlt => absurd (h ▸ (hL p hp q hq).mp hlt)
      (lt_irrefl _)) fun h' => h'.elim id (fun hgt =>
        absurd (h ▸ (hL q hq p hp).mp hgt) (lt_irrefl _))⟩

private theorem isFinitePartialOrderIso_cons {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] {L : List (α × β)}
    (hL : IsFinitePartialOrderIso L) {a : α} {b : β}
    (hstep : ∀ p ∈ L, (a < p.1 ↔ b < p.2) ∧ (p.1 < a ↔ p.2 < b)) :
    IsFinitePartialOrderIso ((a, b) :: L) := fun p hp q hq => by
  rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
  · simp
  · exact (hstep q hq').1
  · exact (hstep p hp').2
  · exact hL p hp' q hq'

private theorem isFinitePartialOrderIso_swap {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] {L : List (α × β)} :
    IsFinitePartialOrderIso (L.map Prod.swap) ↔ IsFinitePartialOrderIso L :=
  ⟨fun h p hp q hq =>
      (h p.swap (List.mem_map.mpr ⟨p, hp, rfl⟩) q.swap (List.mem_map.mpr ⟨q, hq, rfl⟩)).symm,
   fun h _ hp _ hq => by
      rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
      rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩; exact (h p' hp' q' hq').symm⟩

private def listMax {β : Type v} [LinearOrder β] (b : β) : List β → β
  | [] => b | x :: xs => max x (listMax b xs)

private theorem le_listMax {β : Type v} [LinearOrder β] :
    ∀ (b : β) {xs : List β} {x : β}, x ∈ b :: xs → x ≤ listMax b xs
  | _, [], _, h => (List.mem_singleton.mp h).le
  | b, _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (le_listMax _ List.mem_cons_self).trans (le_max_right _ _)
    · rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (le_listMax b (List.mem_cons_of_mem b h)).trans (le_max_right _ _)

private theorem listMax_mem {β : Type v} [LinearOrder β] :
    ∀ (b : β) (xs : List β), listMax b xs ∈ b :: xs
  | _, [] => List.mem_cons_self
  | b, x :: xs => by
    rcases max_choice x (listMax b xs) with h | h <;> rw [listMax, h]
    · exact List.mem_cons_of_mem b List.mem_cons_self
    · rcases List.mem_cons.mp (listMax_mem b xs) with h1 | h2
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (List.mem_cons_of_mem x h2)

private def listMin {β : Type v} [LinearOrder β] (b : β) : List β → β
  | [] => b | x :: xs => min x (listMin b xs)

private theorem listMin_le {β : Type v} [LinearOrder β] :
    ∀ (b : β) {xs : List β} {x : β}, x ∈ b :: xs → listMin b xs ≤ x
  | _, [], _, h => (List.mem_singleton.mp h).ge
  | b, _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (min_le_right _ _).trans (listMin_le _ List.mem_cons_self)
    · rcases List.mem_cons.mp h with rfl | h
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (listMin_le b (List.mem_cons_of_mem b h))

private theorem listMin_mem {β : Type v} [LinearOrder β] :
    ∀ (b : β) (xs : List β), listMin b xs ∈ b :: xs
  | _, [] => List.mem_cons_self
  | b, x :: xs => by
    rcases min_choice x (listMin b xs) with h | h <;> rw [listMin, h]
    · exact List.mem_cons_of_mem b List.mem_cons_self
    · rcases List.mem_cons.mp (listMin_mem b xs) with h1 | h2
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (List.mem_cons_of_mem x h2)

/-- One-step left extension lemma for finite partial order isomorphisms into a nonempty dense
linear order without endpoints. -/
theorem denseOrder_extend_left {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β] [Nonempty β]
    {L : List (α × β)} (hL : IsFinitePartialOrderIso L) (a : α) :
    ∃ b : β, IsFinitePartialOrderIso ((a, b) :: L) := by
  by_cases hmem : ∃ p ∈ L, p.1 = a
  · rcases hmem with ⟨p, hp, rfl⟩
    exact ⟨p.2, isFinitePartialOrderIso_cons hL fun q hq => ⟨hL p hp q hq, hL q hq p hp⟩⟩
  · push Not at hmem
    let below : List β := (L.filter (fun p => decide (p.1 < a))).map Prod.snd
    let above : List β := (L.filter (fun p => decide (a < p.1))).map Prod.snd
    suffices ∃ b : β, (∀ y ∈ below, y < b) ∧ (∀ y ∈ above, b < y) by
      rcases this with ⟨b, hb_lo, hb_hi⟩
      refine ⟨b, isFinitePartialOrderIso_cons hL fun p hp => ?_⟩
      rcases lt_trichotomy p.1 a with hlt | heq | hgt
      · have hpb : p.2 < b := hb_lo p.2
          (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hlt⟩, rfl⟩)
        exact ⟨⟨fun h => absurd h (lt_asymm hlt), fun h => absurd h (lt_asymm hpb)⟩,
          ⟨fun _ => hpb, fun _ => hlt⟩⟩
      · exact False.elim (hmem p hp heq)
      · have hbp : b < p.2 := hb_hi p.2
          (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hgt⟩, rfl⟩)
        exact ⟨⟨fun _ => hbp, fun _ => hgt⟩,
          ⟨fun h => absurd h (lt_asymm hgt), fun h => absurd h (lt_asymm hbp)⟩⟩
    cases hbl : below with
    | nil =>
      cases hab : above with
      | nil => obtain ⟨b⟩ := ‹Nonempty β›; exact ⟨b, by simp, by simp⟩
      | cons c cs =>
        obtain ⟨b, hb⟩ := exists_lt (listMin c cs)
        exact ⟨b, by simp, fun y hy => lt_of_lt_of_le hb (listMin_le c hy)⟩
    | cons d ds =>
      cases hab : above with
      | nil =>
        obtain ⟨b, hb⟩ := exists_gt (listMax d ds)
        exact ⟨b, fun y hy => lt_of_le_of_lt (le_listMax d hy) hb, by simp⟩
      | cons c cs =>
        rcases List.mem_map.mp (hbl ▸ listMax_mem d ds) with ⟨p₁, hp₁', hlo⟩
        rcases List.mem_filter.mp hp₁' with ⟨hp₁, hlt₁⟩
        rcases List.mem_map.mp (hab ▸ listMin_mem c cs) with ⟨p₂, hp₂', hhi⟩
        rcases List.mem_filter.mp hp₂' with ⟨hp₂, hlt₂⟩
        have hlohi : listMax d ds < listMin c cs := hlo ▸ hhi ▸
          (hL p₁ hp₁ p₂ hp₂).mp (lt_trans (of_decide_eq_true hlt₁) (of_decide_eq_true hlt₂))
        obtain ⟨b, hlob, hbhi⟩ := exists_between hlohi
        exact ⟨b, fun y hy => lt_of_le_of_lt (le_listMax d hy) hlob,
          fun y hy => lt_of_lt_of_le hbhi (listMin_le c hy)⟩

/-- Symmetric one-step right extension lemma for finite partial order isomorphisms. -/
theorem denseOrder_extend_right {α : Type u} {β : Type v}
    [LinearOrder α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
    [LinearOrder β]
    {L : List (α × β)} (hL : IsFinitePartialOrderIso L) (b : β) :
    ∃ a : α, IsFinitePartialOrderIso ((a, b) :: L) := by
  rcases denseOrder_extend_left (isFinitePartialOrderIso_swap.mpr hL) b with ⟨a, ha⟩
  exact ⟨a, isFinitePartialOrderIso_swap.mp (by simpa using ha)⟩

/-- **Cantor's Back-and-Forth Theorem (zigzag construction):** For any two countable dense linear
orders without endpoints and any prescribed pair `a₀ : α`, `b₀ : β`, there exists an explicit order
isomorphism `e : α ≃o β` satisfying `e a₀ = b₀`. -/
theorem countableDenseLinearOrder_cantorZigzagIso
    {α : Type u} {β : Type v}
    [LinearOrder α] [Countable α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    [LinearOrder β] [Countable β] [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β]
    (a₀ : α) (b₀ : β) :
    ∃ e : α ≃o β, e a₀ = b₀ := by
  have : Nonempty α := ⟨a₀⟩; have : Nonempty β := ⟨b₀⟩
  rcases exists_surjective_nat α with ⟨eα, heα⟩; rcases exists_surjective_nat β with ⟨eβ, heβ⟩
  let State := {L : List (α × β) // IsFinitePartialOrderIso L}
  let init : State := ⟨[(a₀, b₀)], fun _ hp _ hq => by
    simp only [List.mem_singleton] at hp hq; rw [hp, hq]; simp⟩
  let step : ℕ → State → State := fun n st =>
    if n % 2 = 0 then
      let h := denseOrder_extend_left st.2 (eα (n / 2))
      ⟨(eα (n / 2), Classical.choose h) :: st.1, Classical.choose_spec h⟩
    else
      let h := denseOrder_extend_right st.2 (eβ (n / 2))
      ⟨(Classical.choose h, eβ (n / 2)) :: st.1, Classical.choose_spec h⟩
  let chain : ℕ → State := fun n => Nat.rec init step n
  have hmono : ∀ {m n : ℕ}, m ≤ n → ∀ p ∈ (chain m).1, p ∈ (chain n).1 := by
    intro m n hmn; induction hmn with
    | refl => exact fun _ hp => hp
    | step _ ih =>
      exact fun p hp => by
        change p ∈ (step _ (chain _)).1; dsimp [step]; split_ifs <;>
          exact List.mem_cons_of_mem _ (ih p hp)
  have hdom : ∀ a : α, ∃ b : β, ∃ n : ℕ, (a, b) ∈ (chain n).1 := fun a => by
    rcases heα a with ⟨k, rfl⟩
    refine ⟨Classical.choose (denseOrder_extend_left (chain (2 * k)).2 (eα k)), 2 * k + 1, ?_⟩
    change (eα k, _) ∈ (step (2 * k) (chain (2 * k))).1
    have hdiv : (2 * k) / 2 = k := by omega
    simp [step, hdiv]
  have hran : ∀ b : β, ∃ a : α, ∃ n : ℕ, (a, b) ∈ (chain n).1 := fun b => by
    rcases heβ b with ⟨k, rfl⟩
    refine ⟨Classical.choose (denseOrder_extend_right (chain (2 * k + 1)).2 (eβ k)), 2 * k + 2, ?_⟩
    change (_, eβ k) ∈ (step (2 * k + 1) (chain (2 * k + 1))).1
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [step, hdiv]
  have hlt_coh : ∀ {n₁ n₂ : ℕ} {a₁ a₂ : α} {b₁ b₂ : β},
      (a₁, b₁) ∈ (chain n₁).1 → (a₂, b₂) ∈ (chain n₂).1 → (a₁ < a₂ ↔ b₁ < b₂) :=
    fun h₁ h₂ => (chain (max _ _)).2 _ (hmono (le_max_left _ _) _ h₁) _
      (hmono (le_max_right _ _) _ h₂)
  have heq_coh : ∀ {n₁ n₂ : ℕ} {a₁ a₂ : α} {b₁ b₂ : β},
      (a₁, b₁) ∈ (chain n₁).1 → (a₂, b₂) ∈ (chain n₂).1 → (a₁ = a₂ ↔ b₁ = b₂) :=
    fun h₁ h₂ => isFinitePartialOrderIso_eq_iff (chain (max _ _)).2
      (hmono (le_max_left _ _) _ h₁) (hmono (le_max_right _ _) _ h₂)
  let toFun : α → β := fun a => Classical.choose (hdom a)
  let invFun : β → α := fun b => Classical.choose (hran b)
  have htoFun : ∀ a : α, ∃ n : ℕ, (a, toFun a) ∈ (chain n).1 := fun a =>
    Classical.choose_spec (hdom a)
  have hinvFun : ∀ b : β, ∃ n : ℕ, (invFun b, b) ∈ (chain n).1 := fun b =>
    Classical.choose_spec (hran b)
  refine ⟨{
    toFun := toFun, invFun := invFun
    left_inv := fun a => by
      rcases htoFun a with ⟨_, h₁⟩; rcases hinvFun (toFun a) with ⟨_, h₂⟩
      exact (heq_coh h₂ h₁).mpr rfl
    right_inv := fun b => by
      rcases hinvFun b with ⟨_, h₁⟩; rcases htoFun (invFun b) with ⟨_, h₂⟩
      exact (heq_coh h₂ h₁).mp rfl
    map_rel_iff' := fun {a₁ a₂} => by
      change toFun a₁ ≤ toFun a₂ ↔ a₁ ≤ a₂
      rcases htoFun a₁ with ⟨_, h₁⟩; rcases htoFun a₂ with ⟨_, h₂⟩
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt_coh h₁ h₂, heq_coh h₁ h₂] }, ?_⟩
  rcases htoFun a₀ with ⟨_, hn⟩; exact (heq_coh hn (n₂ := 0) List.mem_cons_self).mp rfl

/-- Any two countable nonempty dense linear orders without endpoints are order-isomorphic. -/
theorem countableDenseLinearOrder_nonempty_orderIso
    {α : Type u} {β : Type v}
    [LinearOrder α] [Countable α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
    [LinearOrder β] [Countable β] [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β] [Nonempty β] :
    Nonempty (α ≃o β) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; obtain ⟨b₀⟩ := ‹Nonempty β›
  exact ⟨(countableDenseLinearOrder_cantorZigzagIso a₀ b₀).choose⟩

end CantorBackForth

/-! ## Part 3B: Countable Atomless Boolean Algebras Back-and-Forth Theorem -/

section AtomlessBooleanAlgebraBackForth

/-- A partial order with bottom is atomless (every nonzero element strictly bounds a nonzero
element) if and only if it has no atoms in the sense of `IsAtom`. -/
theorem isAtomless_iff_not_isAtom {A : Type u} [PartialOrder A] [OrderBot A] :
    (∀ a : A, a ≠ ⊥ → ∃ b : A, ⊥ < b ∧ b < a) ↔ ∀ a : A, ¬ IsAtom a := by
  refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
  · rcases h a ha.1 with ⟨b, hb_pos, hb_lt⟩; exact hb_pos.ne' (ha.2 b hb_lt)
  · by_contra hno; push Not at hno
    refine h a ⟨ha, fun b hba => ?_⟩
    by_contra hbne; exact hno b (lt_of_le_of_ne bot_le (Ne.symm hbne)) hba

private def listSup {L : Type u} [SemilatticeSup L] [OrderBot L] : List L → L
  | [] => ⊥ | a :: as => a ⊔ listSup as

private theorem listSup_append {L : Type u} [SemilatticeSup L] [OrderBot L] :
    ∀ xs ys : List L, listSup (xs ++ ys) = listSup xs ⊔ listSup ys
  | [], _ => by simp [listSup]
  | x :: xs, ys => by simp [listSup, listSup_append xs ys, sup_assoc]

private theorem listSup_le_of_forall {L : Type u} [SemilatticeSup L] [OrderBot L] {z : L} :
    ∀ {xs : List L}, (∀ x ∈ xs, x ≤ z) → listSup xs ≤ z
  | [], _ => bot_le
  | x :: _, h => sup_le (h x List.mem_cons_self)
      (listSup_le_of_forall fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem inf_listSup {A : Type u} [BooleanAlgebra A] (x : A) :
    ∀ xs : List A, x ⊓ listSup xs = listSup (xs.map (x ⊓ ·))
  | [] => by simp [listSup]
  | a :: as => by simp [listSup, inf_sup_left, inf_listSup x as]

private theorem le_of_partition_measured {A : Type u} [BooleanAlgebra A]
    {L : List A} (htop : listSup L = ⊤) {x z : A}
    (hx : ∀ u ∈ L, u ≤ x ∨ Disjoint u x) (hxz : ∀ u ∈ L, u ≤ x → u ≤ z) : x ≤ z := by
  calc x = x ⊓ listSup L := by rw [htop, inf_top_eq]
    _ = listSup (L.map (x ⊓ ·)) := inf_listSup x L
    _ ≤ z := listSup_le_of_forall fun y hy => by
        rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
        exact (hx u hu).elim (fun hle => inf_le_right.trans (hxz u hu hle))
          fun hdisj => by rw [hdisj.symm.eq_bot]; exact bot_le

private theorem pairwise_symm_of_ne {α : Type u} {R : α → α → Prop}
    (hsymm : ∀ {x y}, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ {x y}, x ∈ l → y ∈ l → x ≠ y → R x y
  | [], _, _, _, hx, _, _ => by cases hx
  | _ :: _, hpw, _, _, hx, hy, hne => by
    rcases List.pairwise_cons.mp hpw with ⟨ha, has⟩
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact ha _ hy'
    · exact hsymm (ha _ hx')
    · exact pairwise_symm_of_ne hsymm has hx' hy' hne

private structure PairedPartition (A : Type u) (B : Type v)
    [BooleanAlgebra A] [BooleanAlgebra B] where
  pairs : List (A × B)
  nonzero : ∀ p ∈ pairs, p.1 ≠ ⊥ ∧ p.2 ≠ ⊥
  pairwise_disjoint : pairs.Pairwise (fun p q => Disjoint p.1 q.1 ∧ Disjoint p.2 q.2)
  sup_fst : listSup (pairs.map Prod.fst) = ⊤
  sup_snd : listSup (pairs.map Prod.snd) = ⊤

section PairedPartitionTheory

variable {A : Type u} {B : Type v} [BooleanAlgebra A] [BooleanAlgebra B]

private theorem PairedPartition.disjoint_of_ne (P : PairedPartition A B)
    {p q : A × B} (hp : p ∈ P.pairs) (hq : q ∈ P.pairs) (hne : p ≠ q) :
    Disjoint p.1 q.1 ∧ Disjoint p.2 q.2 :=
  pairwise_symm_of_ne (fun h => ⟨h.1.symm, h.2.symm⟩) P.pairwise_disjoint hp hq hne

private def PairedPartition.swap (P : PairedPartition A B) : PairedPartition B A where
  pairs := P.pairs.map Prod.swap
  nonzero _ hp := by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (P.nonzero q hq).symm
  pairwise_disjoint := by rw [List.pairwise_map]; exact P.pairwise_disjoint.imp fun h => ⟨h.2, h.1⟩
  sup_fst := by
    have h : (P.pairs.map Prod.swap).map Prod.fst = P.pairs.map Prod.snd := by
      rw [List.map_map]; rfl
    exact h ▸ P.sup_snd
  sup_snd := by
    have h : (P.pairs.map Prod.swap).map Prod.snd = P.pairs.map Prod.fst := by
      rw [List.map_map]; rfl
    exact h ▸ P.sup_fst

private theorem PairedPartition.swap_swap_pairs (P : PairedPartition A B) :
    P.swap.swap.pairs = P.pairs := by
  simp only [PairedPartition.swap, List.map_map]
  change P.pairs.map (Prod.swap ∘ Prod.swap) = P.pairs; simp

private def IsMeasuredLeft (P : PairedPartition A B) (x : A) : Prop :=
  ∀ p ∈ P.pairs, p.1 ≤ x ∨ Disjoint p.1 x

private def IsMeasuredRight (P : PairedPartition A B) (y : B) : Prop :=
  ∀ p ∈ P.pairs, p.2 ≤ y ∨ Disjoint p.2 y

private def Refines (P Q : PairedPartition A B) : Prop :=
  ∀ q ∈ Q.pairs, ∃ p ∈ P.pairs, q.1 ≤ p.1 ∧ q.2 ≤ p.2

private theorem Refines.refl (P : PairedPartition A B) : Refines P P :=
  fun p hp => ⟨p, hp, le_rfl, le_rfl⟩

private theorem Refines.trans {P Q R : PairedPartition A B}
    (hPQ : Refines P Q) (hQR : Refines Q R) : Refines P R := fun r hr =>
  let ⟨q, hq, h1, h2⟩ := hQR r hr; let ⟨p, hp, h3, h4⟩ := hPQ q hq
  ⟨p, hp, le_trans h1 h3, le_trans h2 h4⟩

private theorem Refines.swap {P Q : PairedPartition A B} (h : Refines P Q) :
    Refines P.swap Q.swap := fun _ hq => by
  rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩; rcases h q' hq' with ⟨p', hp', h1, h2⟩
  exact ⟨p'.swap, List.mem_map.mpr ⟨p', hp', rfl⟩, h2, h1⟩

private noncomputable def baEvalAux : List (A × B) → A → B
  | [], _ => ⊥
  | (u, v) :: ps, x =>
    @ite B (u ≤ x) (Classical.propDecidable _) (v ⊔ baEvalAux ps x) (baEvalAux ps x)

private theorem le_baEvalAux {x : A} :
    ∀ {ps : List (A × B)} {p : A × B}, p ∈ ps → p.1 ≤ x → p.2 ≤ baEvalAux ps x
  | [], _, h, _ => by cases h
  | (_, _) :: _, _, h, hle => by
    dsimp [baEvalAux]; split_ifs with hu <;> rcases List.mem_cons.mp h with rfl | hps
    · exact le_sup_left
    · exact (le_baEvalAux hps hle).trans le_sup_right
    · exact absurd hle hu
    · exact le_baEvalAux hps hle

private theorem baEvalAux_le {x : A} {y : B} :
    ∀ {ps : List (A × B)}, (∀ p ∈ ps, p.1 ≤ x → p.2 ≤ y) → baEvalAux ps x ≤ y
  | [], _ => bot_le
  | (u, v) :: _, h => by
    dsimp [baEvalAux]; split_ifs with hu
    · exact sup_le (h (u, v) List.mem_cons_self hu)
        (baEvalAux_le fun p hp => h p (List.mem_cons_of_mem _ hp))
    · exact baEvalAux_le fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem disjoint_baEvalAux {x : A} {z : B} :
    ∀ {ps : List (A × B)}, (∀ p ∈ ps, p.1 ≤ x → Disjoint z p.2) → Disjoint z (baEvalAux ps x)
  | [], _ => disjoint_bot_right
  | (u, v) :: _, h => by
    dsimp [baEvalAux]; split_ifs with hu
    · exact disjoint_sup_right.mpr ⟨h (u, v) List.mem_cons_self hu,
        disjoint_baEvalAux fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
    · exact disjoint_baEvalAux fun p hp => h p (List.mem_cons_of_mem _ hp)

private noncomputable def baEvalLeft (P : PairedPartition A B) (x : A) : B := baEvalAux P.pairs x

private noncomputable def baEvalRight (P : PairedPartition A B) (y : B) : A :=
  baEvalAux P.swap.pairs y

private theorem baEvalLeft_measured (P : PairedPartition A B) (x : A) :
    IsMeasuredRight P (baEvalLeft P x) := fun p hp => by
  by_cases hle : p.1 ≤ x
  · exact Or.inl (le_baEvalAux hp hle)
  · exact Or.inr (disjoint_baEvalAux fun q hq hqx =>
      (P.disjoint_of_ne hp hq fun heq => hle (heq ▸ hqx)).2)

private theorem baEvalLeft_le_iff (P : PairedPartition A B) {x : A} {p : A × B}
    (hp : p ∈ P.pairs) : p.2 ≤ baEvalLeft P x ↔ p.1 ≤ x := by
  refine ⟨fun hle => ?_, le_baEvalAux hp⟩
  by_contra hnot
  have hdisj : Disjoint p.2 (baEvalLeft P x) :=
    disjoint_baEvalAux fun q hq hqx => (P.disjoint_of_ne hp hq fun heq => hnot (heq ▸ hqx)).2
  exact (P.nonzero p hp).2 (disjoint_self.mp (hdisj.mono_right hle))

private theorem baEvalRight_le_iff (P : PairedPartition A B) {y : B} {p : A × B}
    (hp : p ∈ P.pairs) : p.1 ≤ baEvalRight P y ↔ p.2 ≤ y :=
  baEvalLeft_le_iff P.swap (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem isMeasuredLeft_of_refines {P Q : PairedPartition A B}
    (hPQ : Refines P Q) {x : A} (hx : IsMeasuredLeft P x) : IsMeasuredLeft Q x := fun q hq => by
  rcases hPQ q hq with ⟨p, hp, h1, _⟩
  exact (hx p hp).elim (fun hle => Or.inl (h1.trans hle)) fun hd => Or.inr (hd.mono_left h1)

private theorem isMeasuredRight_of_refines {P Q : PairedPartition A B}
    (hPQ : Refines P Q) {y : B} (hy : IsMeasuredRight P y) : IsMeasuredRight Q y := fun q hq => by
  rcases hPQ q hq with ⟨p, hp, _, h2⟩
  exact (hy p hp).elim (fun hle => Or.inl (h2.trans hle)) fun hd => Or.inr (hd.mono_left h2)

private theorem baEvalLeft_eq_of_refines {P Q : PairedPartition A B}
    (hPQ : Refines P Q) {x : A} (hx : IsMeasuredLeft P x) :
    baEvalLeft Q x = baEvalLeft P x := by
  have hyP_meas := isMeasuredRight_of_refines hPQ (baEvalLeft_measured P x)
  have hyQ_meas := baEvalLeft_measured Q x
  have hiff : ∀ q ∈ Q.pairs, q.2 ≤ baEvalLeft Q x ↔ q.2 ≤ baEvalLeft P x := fun q hq => by
    rcases hPQ q hq with ⟨p, hp, h1, h2⟩
    rw [baEvalLeft_le_iff Q hq]
    refine ⟨fun hqx => ?_, fun hqy => ?_⟩
    · have hpx : p.1 ≤ x := (hx p hp).elim id fun hd =>
        absurd (disjoint_self.mp ((hd.mono_left h1).mono_right hqx)) (Q.nonzero q hq).1
      exact h2.trans ((baEvalLeft_le_iff P hp).mpr hpx)
    · have hpy : p.2 ≤ baEvalLeft P x := (baEvalLeft_measured P x p hp).elim id fun hd =>
        absurd (disjoint_self.mp ((hd.mono_left h2).mono_right hqy)) (Q.nonzero q hq).2
      exact h1.trans ((baEvalLeft_le_iff P hp).mp hpy)
  exact le_antisymm
    (le_of_partition_measured Q.sup_snd
      (fun _ hu => by rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩; exact hyQ_meas q hq)
      (fun _ hu hle => by rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩; exact (hiff q hq).mp hle))
    (le_of_partition_measured Q.sup_snd
      (fun _ hu => by rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩; exact hyP_meas q hq)
      (fun _ hu hle => by rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩; exact (hiff q hq).mpr hle))

private theorem baEvalLeft_le_baEvalLeft_iff (P : PairedPartition A B) {x₁ x₂ : A}
    (h₁ : IsMeasuredLeft P x₁) : baEvalLeft P x₁ ≤ baEvalLeft P x₂ ↔ x₁ ≤ x₂ :=
  ⟨fun hle => le_of_partition_measured P.sup_fst
    (fun _ hu => by rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact h₁ p hp)
    (fun _ hu hpx₁ => by
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
      exact (baEvalLeft_le_iff P hp).mp (((baEvalLeft_le_iff P hp).mpr hpx₁).trans hle)),
    fun hle => baEvalAux_le fun _ hp hpx₁ => le_baEvalAux hp (hpx₁.trans hle)⟩

private theorem baEvalRight_baEvalLeft (P : PairedPartition A B) {x : A}
    (hx : IsMeasuredLeft P x) : baEvalRight P (baEvalLeft P x) = x :=
  le_antisymm
    (baEvalAux_le fun _ hq hqy => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact (baEvalLeft_le_iff P hp).mp hqy)
    (le_of_partition_measured P.sup_fst
      (fun _ hu => by rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact hx p hp)
      (fun _ hu hpx => by
        rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
        exact (baEvalRight_le_iff P hp).mpr ((baEvalLeft_le_iff P hp).mpr hpx)))

private theorem baEvalLeft_baEvalRight (P : PairedPartition A B) {y : B}
    (hy : IsMeasuredRight P y) : baEvalLeft P (baEvalRight P y) = y := by
  have hy' : IsMeasuredLeft P.swap y := fun _ hq => by
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hy p hp
  simpa [baEvalLeft, baEvalRight, P.swap_swap_pairs] using baEvalRight_baEvalLeft P.swap hy'

private theorem ba_split_pair (hB : ∀ b : B, b ≠ ⊥ → ∃ w : B, ⊥ < w ∧ w < b)
    (p : A × B) (hp : p.1 ≠ ⊥ ∧ p.2 ≠ ⊥) (x : A) :
    ∃ seg : List (A × B),
      (∀ q ∈ seg, q.1 ≠ ⊥ ∧ q.2 ≠ ⊥) ∧
      seg.Pairwise (fun q₁ q₂ => Disjoint q₁.1 q₂.1 ∧ Disjoint q₁.2 q₂.2) ∧
      listSup (seg.map Prod.fst) = p.1 ∧ listSup (seg.map Prod.snd) = p.2 ∧
      (∀ q ∈ seg, q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∧ (∀ q ∈ seg, q.1 ≤ x ∨ Disjoint q.1 x) := by
  have hdisj_or : (p.1 ≤ x ∨ Disjoint p.1 x) ∨ (p.1 ⊓ x ≠ ⊥ ∧ p.1 ⊓ xᶜ ≠ ⊥) := by
    by_cases h1 : p.1 ⊓ x = ⊥
    · exact Or.inl (Or.inr (disjoint_iff.mpr h1))
    · by_cases h2 : p.1 ⊓ xᶜ = ⊥
      · refine Or.inl (Or.inl ?_)
        calc p.1 = (p.1 ⊓ x) ⊔ (p.1 ⊓ xᶜ) := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
          _ = p.1 ⊓ x := by rw [h2, sup_bot_eq]
          _ ≤ x := inf_le_right
      · exact Or.inr ⟨h1, h2⟩
  rcases hdisj_or with hmeas | ⟨h1, h2⟩
  · exact ⟨[p], fun _ hq => List.mem_singleton.mp hq ▸ hp, List.pairwise_singleton _ _,
      by simp [listSup], by simp [listSup],
      fun _ hq => List.mem_singleton.mp hq ▸ ⟨le_rfl, le_rfl⟩,
      fun _ hq => List.mem_singleton.mp hq ▸ hmeas⟩
  · rcases hB p.2 hp.2 with ⟨w, hw_pos, hw_lt⟩
    have hwc_ne : p.2 ⊓ wᶜ ≠ ⊥ := fun hbot => not_lt_of_ge (by
      calc p.2 = (p.2 ⊓ w) ⊔ (p.2 ⊓ wᶜ) := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
        _ = p.2 ⊓ w := by rw [hbot, sup_bot_eq]
        _ ≤ w := inf_le_right) hw_lt
    have hw_sup : w ⊔ (p.2 ⊓ wᶜ) = p.2 := by
      calc w ⊔ (p.2 ⊓ wᶜ) = (p.2 ⊓ w) ⊔ (p.2 ⊓ wᶜ) := by rw [inf_eq_right.mpr hw_lt.le]
        _ = p.2 ⊓ (w ⊔ wᶜ) := (inf_sup_left p.2 w wᶜ).symm
        _ = p.2 := by simp
    refine ⟨[(p.1 ⊓ x, w), (p.1 ⊓ xᶜ, p.2 ⊓ wᶜ)],
      fun _ hq => (List.mem_cons.mp hq).elim (fun h => h ▸ ⟨h1, hw_pos.ne'⟩)
        fun h => List.mem_singleton.mp h ▸ ⟨h2, hwc_ne⟩,
      by simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
         exact ⟨⟨(disjoint_compl_right (a := x)).mono inf_le_right inf_le_right,
           (disjoint_compl_right (a := w)).mono le_rfl inf_le_right⟩, fun _ h => by cases h⟩,
      by simp only [List.map_cons, List.map_nil, listSup, sup_bot_eq, ← inf_sup_left,
           sup_compl_eq_top, inf_top_eq],
      by simp only [List.map_cons, List.map_nil, listSup, sup_bot_eq]; exact hw_sup,
      fun _ hq => (List.mem_cons.mp hq).elim (fun h => h ▸ ⟨inf_le_left, hw_lt.le⟩)
        fun h => List.mem_singleton.mp h ▸ ⟨inf_le_left, inf_le_left⟩,
      fun _ hq => (List.mem_cons.mp hq).elim (fun h => h ▸ Or.inl inf_le_right)
        fun h => List.mem_singleton.mp h ▸
          Or.inr ((disjoint_compl_left (a := x)).mono_left inf_le_right)⟩

private theorem ba_split_list (hB : ∀ b : B, b ≠ ⊥ → ∃ w : B, ⊥ < w ∧ w < b) (x : A)
    (ps : List (A × B)) (hnz : ∀ p ∈ ps, p.1 ≠ ⊥ ∧ p.2 ≠ ⊥)
    (hpw : ps.Pairwise (fun p q => Disjoint p.1 q.1 ∧ Disjoint p.2 q.2)) :
    ∃ qs : List (A × B),
      (∀ q ∈ qs, q.1 ≠ ⊥ ∧ q.2 ≠ ⊥) ∧
      qs.Pairwise (fun q₁ q₂ => Disjoint q₁.1 q₂.1 ∧ Disjoint q₁.2 q₂.2) ∧
      listSup (qs.map Prod.fst) = listSup (ps.map Prod.fst) ∧
      listSup (qs.map Prod.snd) = listSup (ps.map Prod.snd) ∧
      (∀ q ∈ qs, ∃ p ∈ ps, q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∧
      (∀ q ∈ qs, q.1 ≤ x ∨ Disjoint q.1 x) := by
  induction ps with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, rfl, rfl, by simp, by simp⟩
  | cons p ps ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hp_disj, hps_pw⟩
    rcases ba_split_pair hB p (hnz p List.mem_cons_self) x with
      ⟨seg, hseg_nz, hseg_pw, hseg_fst, hseg_snd, hseg_le, hseg_meas⟩
    rcases ih (fun q hq => hnz q (List.mem_cons_of_mem p hq)) hps_pw with
      ⟨rest, hrest_nz, hrest_pw, hrest_fst, hrest_snd, hrest_ref, hrest_meas⟩
    refine ⟨seg ++ rest,
      fun q hq => (List.mem_append.mp hq).elim (hseg_nz q) (hrest_nz q),
      List.pairwise_append.mpr ⟨hseg_pw, hrest_pw, fun q₁ hq₁ q₂ hq₂ => by
        rcases hseg_le q₁ hq₁ with ⟨h1, h2⟩; rcases hrest_ref q₂ hq₂ with ⟨p', hp', h3, h4⟩
        rcases hp_disj p' hp' with ⟨hd1, hd2⟩; exact ⟨hd1.mono h1 h3, hd2.mono h2 h4⟩⟩,
      by rw [List.map_append, listSup_append, hseg_fst, hrest_fst]; rfl,
      by rw [List.map_append, listSup_append, hseg_snd, hrest_snd]; rfl,
      fun q hq => (List.mem_append.mp hq).elim (fun h => ⟨p, List.mem_cons_self, hseg_le q h⟩)
        fun h => let ⟨p', hp', h1, h2⟩ := hrest_ref q h; ⟨p', List.mem_cons_of_mem p hp', h1, h2⟩,
      fun q hq => (List.mem_append.mp hq).elim (hseg_meas q) (hrest_meas q)⟩

private theorem ba_refine_left (hB : ∀ b : B, b ≠ ⊥ → ∃ w : B, ⊥ < w ∧ w < b)
    (P : PairedPartition A B) (x : A) :
    ∃ Q : PairedPartition A B, Refines P Q ∧ IsMeasuredLeft Q x := by
  rcases ba_split_list hB x P.pairs P.nonzero P.pairwise_disjoint with
    ⟨qs, hnz, hpw, hfst, hsnd, href, hmeas⟩
  exact ⟨⟨qs, hnz, hpw, hfst.trans P.sup_fst, hsnd.trans P.sup_snd⟩, href, hmeas⟩

private theorem ba_refine_right (hA : ∀ a : A, a ≠ ⊥ → ∃ w : A, ⊥ < w ∧ w < a)
    (P : PairedPartition A B) (y : B) :
    ∃ Q : PairedPartition A B, Refines P Q ∧ IsMeasuredRight Q y := by
  rcases ba_refine_left hA P.swap y with ⟨Q, href, hmeas⟩
  refine ⟨Q.swap, by simpa [Refines, P.swap_swap_pairs] using href.swap, fun _ hq => ?_⟩
  rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩; exact hmeas q' hq'

end PairedPartitionTheory

/-- **Countable Atomless Boolean Algebras Back-and-Forth Theorem:** For any two countable atomless
Boolean algebras `A` and `B` and any proper nonzero elements `⊥ < a₀ < ⊤` in `A` and `⊥ < b₀ < ⊤`
in `B`, there exists an order isomorphism `e : A ≃o B` satisfying `e a₀ = b₀`. -/
theorem countableAtomlessBooleanAlgebra_backForthIso
    {A : Type u} {B : Type v}
    [BooleanAlgebra A] [Countable A] [BooleanAlgebra B] [Countable B]
    (hA : ∀ a : A, ¬ IsAtom a) (hB : ∀ b : B, ¬ IsAtom b)
    (a₀ : A) (ha₀_bot : ⊥ < a₀) (ha₀_top : a₀ < ⊤)
    (b₀ : B) (hb₀_bot : ⊥ < b₀) (hb₀_top : b₀ < ⊤) :
    ∃ e : A ≃o B, e a₀ = b₀ := by
  have hA' := isAtomless_iff_not_isAtom.mpr hA; have hB' := isAtomless_iff_not_isAtom.mpr hB
  have : Nonempty A := ⟨a₀⟩; have : Nonempty B := ⟨b₀⟩
  rcases exists_surjective_nat A with ⟨eA, heA⟩; rcases exists_surjective_nat B with ⟨eB, heB⟩
  have ha₀c_ne : a₀ᶜ ≠ ⊥ := fun h => ha₀_top.ne (compl_eq_bot.mp h)
  have hb₀c_ne : b₀ᶜ ≠ ⊥ := fun h => hb₀_top.ne (compl_eq_bot.mp h)
  let P₀ : PairedPartition A B :=
    { pairs := [(a₀, b₀), (a₀ᶜ, b₀ᶜ)]
      nonzero := fun _ hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨ha₀_bot.ne', hb₀_bot.ne'⟩)
        fun hp' => List.mem_singleton.mp hp' ▸ ⟨ha₀c_ne, hb₀c_ne⟩
      pairwise_disjoint := by
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨disjoint_compl_right, disjoint_compl_right⟩, fun _ h => by cases h⟩
      sup_fst := by simp [listSup]
      sup_snd := by simp [listSup] }
  let step : ℕ → PairedPartition A B → PairedPartition A B := fun n P =>
    if n % 2 = 0 then Classical.choose (ba_refine_left hB' P (eA (n / 2)))
    else Classical.choose (ba_refine_right hA' P (eB (n / 2)))
  let chain : ℕ → PairedPartition A B := fun n => Nat.rec P₀ step n
  have href : ∀ {m n : ℕ}, m ≤ n → Refines (chain m) (chain n) := by
    intro m n hmn; induction hmn with
    | refl => exact Refines.refl _
    | step _ ih =>
      refine ih.trans ?_; change Refines (chain _) (step _ (chain _)); dsimp [step]; split_ifs
      · exact (Classical.choose_spec (ba_refine_left hB' _ _)).1
      · exact (Classical.choose_spec (ba_refine_right hA' _ _)).1
  have hmeasL : ∀ x : A, ∃ n : ℕ, IsMeasuredLeft (chain n) x := fun x => by
    rcases heA x with ⟨k, rfl⟩
    refine ⟨2 * k + 1, ?_⟩
    change IsMeasuredLeft (step (2 * k) (chain (2 * k))) (eA k)
    have hev : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [step, hev, ↓reduceIte, hdiv]
    exact (Classical.choose_spec (ba_refine_left hB' (chain (2 * k)) (eA k))).2
  have hmeasR : ∀ y : B, ∃ n : ℕ, IsMeasuredRight (chain n) y := fun y => by
    rcases heB y with ⟨k, rfl⟩
    refine ⟨2 * k + 2, ?_⟩
    change IsMeasuredRight (step (2 * k + 1) (chain (2 * k + 1))) (eB k)
    have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [step, hodd, ↓reduceIte, hdiv]
    exact (Classical.choose_spec (ba_refine_right hA' (chain (2 * k + 1)) (eB k))).2
  let toFun : A → B := fun x => baEvalLeft (chain (Classical.choose (hmeasL x))) x
  let invFun : B → A := fun y => baEvalRight (chain (Classical.choose (hmeasR y))) y
  have htoFun_eq : ∀ {n : ℕ} {x : A}, IsMeasuredLeft (chain n) x →
      toFun x = baEvalLeft (chain n) x := fun hn => by
    change baEvalLeft (chain _) _ = _
    rw [← baEvalLeft_eq_of_refines (href (le_max_left _ _)) (Classical.choose_spec (hmeasL _)),
        ← baEvalLeft_eq_of_refines (href (le_max_right _ _)) hn]
  have hinvFun_eq : ∀ {n : ℕ} {y : B}, IsMeasuredRight (chain n) y →
      invFun y = baEvalRight (chain n) y := fun {n y} hn => by
    have hm' : IsMeasuredLeft (chain (Classical.choose (hmeasR y))).swap y := fun _ hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact Classical.choose_spec (hmeasR y) p hp
    have hn' : IsMeasuredLeft (chain n).swap y := fun _ hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hn p hp
    change baEvalLeft (chain _).swap y = baEvalLeft (chain n).swap y
    rw [← baEvalLeft_eq_of_refines (href (le_max_left _ _)).swap hm',
        ← baEvalLeft_eq_of_refines (href (le_max_right _ _)).swap hn']
  refine ⟨{
    toFun := toFun, invFun := invFun
    left_inv := fun x => by
      rcases hmeasL x with ⟨n, hn⟩
      rw [htoFun_eq hn, hinvFun_eq (baEvalLeft_measured (chain n) x)]
      exact baEvalRight_baEvalLeft (chain n) hn
    right_inv := fun y => by
      rcases hmeasR y with ⟨n, hn⟩
      have hlm : IsMeasuredLeft (chain n) (baEvalRight (chain n) y) := fun p hp =>
        baEvalLeft_measured (chain n).swap y p.swap (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [hinvFun_eq hn, htoFun_eq hlm]; exact baEvalLeft_baEvalRight (chain n) hn
    map_rel_iff' := fun {x₁ x₂} => by
      change toFun x₁ ≤ toFun x₂ ↔ x₁ ≤ x₂
      rcases hmeasL x₁ with ⟨n₁, hn₁⟩; rcases hmeasL x₂ with ⟨n₂, hn₂⟩
      have hN₁ := isMeasuredLeft_of_refines (href (le_max_left n₁ n₂)) hn₁
      have hN₂ := isMeasuredLeft_of_refines (href (le_max_right n₁ n₂)) hn₂
      rw [htoFun_eq hN₁, htoFun_eq hN₂]
      exact baEvalLeft_le_baEvalLeft_iff (chain (max n₁ n₂)) hN₁ }, ?_⟩
  have ha₀_meas : IsMeasuredLeft (chain 0) a₀ := fun _ hp =>
    (List.mem_cons.mp hp).elim (fun h => h ▸ Or.inl le_rfl)
      fun hp' => List.mem_singleton.mp hp' ▸ Or.inr disjoint_compl_left
  change toFun a₀ = b₀; rw [htoFun_eq (n := 0) ha₀_meas]
  change baEvalAux [(a₀, b₀), (a₀ᶜ, b₀ᶜ)] a₀ = b₀
  have hnotle : ¬ a₀ᶜ ≤ a₀ := fun h => ha₀c_ne (disjoint_self.mp (disjoint_compl_left.mono_right h))
  simp [baEvalAux, hnotle]

/-- Any two countable nontrivial atomless Boolean algebras are order-isomorphic. -/
theorem countableAtomlessBooleanAlgebra_nonempty_orderIso
    {A : Type u} {B : Type v}
    [BooleanAlgebra A] [Countable A] [Nontrivial A]
    [BooleanAlgebra B] [Countable B] [Nontrivial B]
    (hA : ∀ a : A, ¬ IsAtom a) (hB : ∀ b : B, ¬ IsAtom b) :
    Nonempty (A ≃o B) := by
  rcases (isAtomless_iff_not_isAtom.mpr hA) ⊤ top_ne_bot with ⟨a₀, ha₀_bot, ha₀_top⟩
  rcases (isAtomless_iff_not_isAtom.mpr hB) ⊤ top_ne_bot with ⟨b₀, hb₀_bot, hb₀_top⟩
  exact ⟨(countableAtomlessBooleanAlgebra_backForthIso hA hB
    a₀ ha₀_bot ha₀_top b₀ hb₀_bot hb₀_top).choose⟩

end AtomlessBooleanAlgebraBackForth

/-! ## Part 4: Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private theorem shift_iterate_gf (k a : ℕ) :
    ((fun n : ℕ => n + 2) ∘ (fun n : ℕ => n + 1))^[k] a = a + 3 * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; dsimp only [Function.comp_apply]; omega

private theorem shift_iterate_fg (k b : ℕ) :
    ((fun n : ℕ => n + 1) ∘ (fun n : ℕ => n + 2))^[k] b = b + 3 * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; dsimp only [Function.comp_apply]; omega

/-- Exact characterization of `banachOddA` for the shift injections `n ↦ n + 1` and `n ↦ n + 2`
on `ℕ`: `a ∈ banachOddA` if and only if `a % 3 = 2`. -/
theorem natShift_mem_banachOddA_iff (a : ℕ) :
    a ∈ banachOddA (fun n : ℕ => n + 1) (fun n : ℕ => n + 2) ↔ a % 3 = 2 := by
  refine ⟨fun ⟨k, b₀, hb₀, h⟩ => ?_, fun hmod =>
    ⟨a / 3, 0, fun ⟨m, hm⟩ => by dsimp only at hm; omega, by rw [shift_iterate_fg]; dsimp; omega⟩⟩
  have hb0 : b₀ = 0 := by cases b₀ with | zero => rfl | succ m => exact absurd ⟨m, rfl⟩ hb₀
  rw [hb0, shift_iterate_fg] at h; dsimp only at h; omega

/-- Exact characterization of `banachOddB` for the shift injections `n ↦ n + 1` and `n ↦ n + 2`
on `ℕ`: `b ∈ banachOddB` if and only if `b % 3 = 0`. -/
theorem natShift_mem_banachOddB_iff (b : ℕ) :
    b ∈ banachOddB (fun n : ℕ => n + 1) (fun n : ℕ => n + 2) ↔ b % 3 = 0 := by
  refine ⟨fun ⟨k, b₀, hb₀, h⟩ => ?_, fun hmod =>
    ⟨b / 3, 0, fun ⟨m, hm⟩ => by dsimp only at hm; omega, by rw [shift_iterate_fg]; omega⟩⟩
  have hb0 : b₀ = 0 := by cases b₀ with | zero => rfl | succ m => exact absurd ⟨m, rfl⟩ hb₀
  rw [hb0, shift_iterate_fg] at h; omega

/-- Exact characterization of `banachEvenA` for the shift injections `n ↦ n + 1` and `n ↦ n + 2`
on `ℕ`: `a ∈ banachEvenA` if and only if `a % 3 ≠ 2`. -/
theorem natShift_mem_banachEvenA_iff (a : ℕ) :
    a ∈ banachEvenA (fun n : ℕ => n + 1) (fun n : ℕ => n + 2) ↔ a % 3 ≠ 2 := by
  refine ⟨fun ⟨k, a₀, ha₀, h⟩ => ?_, fun hmod =>
    ⟨a / 3, a % 3, fun ⟨m, hm⟩ => by dsimp only at hm; omega, by rw [shift_iterate_gf]; omega⟩⟩
  have ha0 : a₀ = 0 ∨ a₀ = 1 := match a₀ with
    | 0 => Or.inl rfl | 1 => Or.inr rfl | m + 2 => absurd ⟨m, rfl⟩ ha₀
  rw [shift_iterate_gf] at h; omega

/-- Explicit computable Cantor-Schröder-Bernstein witness on `ℕ` for `f n = n + 1` and
`g n = n + 2`, computing the 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
private theorem natShift_effectiveCantorBernstein_witness :
    ∃ e : ℕ ≃ ℕ, e 0 = 1 ∧ e 1 = 2 ∧ e 2 = 0 := by
  let f : ℕ → ℕ := (· + 1); let g : ℕ → ℕ := (· + 2)
  have hf : Function.Injective f := fun _ _ h => by dsimp [f] at h; omega
  have hg : Function.Injective g := fun _ _ h => by dsimp [g] at h; omega
  let decA : DecidablePred (· ∈ banachOddA f g) := fun a =>
    decidable_of_iff (a % 3 = 2) (natShift_mem_banachOddA_iff a).symm
  let decB : DecidablePred (· ∈ banachOddB f g) := fun b =>
    decidable_of_iff (b % 3 = 0) (natShift_mem_banachOddB_iff b).symm
  let gInv : ∀ a, a ∈ banachOddA f g → {b : ℕ // g b = a} := fun a ha =>
    ⟨a - 2, by have := (natShift_mem_banachOddA_iff a).mp ha; dsimp [g]; omega⟩
  let fInv : ∀ b, b ∉ banachOddB f g → {a : ℕ // f a = b} := fun b hb =>
    ⟨b - 1, by
      have : b % 3 ≠ 0 := fun h => hb ((natShift_mem_banachOddB_iff b).mpr h)
      dsimp [f]; omega⟩
  refine ⟨@effectiveCantorBernsteinEquiv ℕ ℕ f g hf hg decA decB gInv fInv,
    @effectiveCantorBernsteinEquiv_apply_of_not_mem ℕ ℕ f g hf hg decA decB gInv fInv 0
      (by rw [natShift_mem_banachOddA_iff]; decide),
    @effectiveCantorBernsteinEquiv_apply_of_not_mem ℕ ℕ f g hf hg decA decB gInv fInv 1
      (by rw [natShift_mem_banachOddA_iff]; decide),
    @effectiveCantorBernsteinEquiv_apply_of_mem ℕ ℕ f g hf hg decA decB gInv fInv 2
      ((natShift_mem_banachOddA_iff 2).mpr rfl)⟩

/-- Concrete König's Infinity Lemma witness: the full binary tree `Set.univ : Set (List Bool)` is
an infinite finitely branching prefix-closed tree. -/
private theorem fullBinaryTree_konig_witness :
    IsFinitelyBranchingTree (Set.univ : Set (List Bool)) ∧
    (Set.univ : Set (List Bool)).Infinite := by
  refine ⟨⟨⟨Set.mem_univ _, fun _ _ _ => Set.mem_univ _⟩, fun _ _ => Set.toFinite _⟩, ?_⟩
  exact (Set.infinite_range_of_injective (f := fun n : ℕ => List.replicate n true) fun _ _ h => by
    have hlen := congrArg List.length h; simpa using hlen).mono (Set.subset_univ _)

/-- Concrete Cantor zigzag homogeneity witness on `ℚ`: there exists an order automorphism of `ℚ`
sending `0` to `1`. -/
theorem rat_cantorZigzag_zero_to_one :
    ∃ e : ℚ ≃o ℚ, e 0 = 1 :=
  countableDenseLinearOrder_cantorZigzagIso (0 : ℚ) (1 : ℚ)

end NonVacuityWitnesses

end PaperLib.Data.Countable

end
