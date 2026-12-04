/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.CumulativeHierarchy.Ackermann
public import PaperLib.SetTheory.CumulativeHierarchy.MostowskiCollapse
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

import PaperLib.SetTheory.CumulativeHierarchy.VonNeumannModels
import Mathlib.Data.Finset.Max
import Mathlib.Order.DirSupClosed

/-!
# Cumulative Hierarchy Rank, Mostowski Collapse, Ackermann Coding, and Lévy Reflection

This module develops four interconnected foundational pillars of Zermelo–Fraenkel set theory
on `ZFSet.{u}` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ordinal-indexed von Neumann stages $V_\alpha$ and foundation rank identity**:
   Defines `PaperLib.SetTheory.ZFC.cumulativeStageRank` and establishes the recursive supremum
   identity $\mathrm{rank}(x) = \sup_{y \in x} (\mathrm{rank}(y) + 1)$, strict rank monotonicity,
   rank-bound characterization, stage rank $\mathrm{rank}(V_\alpha) = \alpha$, stage transitivity,
   strict monotonicity, successor powerset identity, limit-stage union continuity, stage membership
   equivalence $x \in V_\alpha \iff \mathrm{rank}(x) < \alpha$, and stage exhaustion.
2. **Mostowski–Shepherdson collapsing lemma**:
   Using `ZFSet.mostowskiCollapseRelIso` and `ZFSet.mostowskiCollapseSet`, establishes uniqueness
   of both the transitive target set $M$ and the collapsing isomorphism, and characterizes when a
   relation admits an `∈`-isomorphism onto a transitive set.
3. **Ackermann's binary-bit bijection and finitary ZF axioms in $V_\omega$**:
   Defines `PaperLib.SetTheory.ZFC.ackermannBitMem` and the relational isomorphism
   `PaperLib.SetTheory.ZFC.ackermannCodingHereditarilyFiniteEquiv` witnessing
   $(\mathbb{N}, \in_{\mathrm{bit}}) \simeq_r (V_\omega, \in)$, and proves that $V_\omega$ satisfies
   all finitary ZF axioms while failing the Axiom of Infinity.
4. **Lévy's reflection principle for finite formula lists**:
   Defines `PaperLib.SetTheory.ZFC.HereditarilyReflectsStage` and
   `PaperLib.SetTheory.ZFC.levyReflectingStages`, proving that for any finite list $\Gamma$ of
   first-order set-theory formulas in $\mathrm{Fin}\, k$ free variables, the class of reflecting
   stages is closed and unbounded (`IsClub`) in `Ordinal.{u}` and yields arbitrarily large
   reflecting limit stages.

## Main definitions

* `PaperLib.SetTheory.ZFC.cumulativeStageRank`: foundation ordinal rank of a ZFC set.
* `PaperLib.SetTheory.ZFC.ackermannBitMem`: Ackermann's binary-bit membership relation on `ℕ`.
* `PaperLib.SetTheory.ZFC.ackermannCodingHereditarilyFiniteEquiv`: relational isomorphism
  `(ℕ, ackermannBitMem) ≃r (V_ω, ∈)`.
* `PaperLib.SetTheory.ZFC.HereditarilyReflectsStage`: hereditary stage-reflection predicate on
  bounded first-order set-theory formulas.
* `PaperLib.SetTheory.ZFC.levyReflectingStages`: the class of ordinals whose cumulative stage
  hereditarily reflects every formula in a finite list `Γ`.

## Main results

* `PaperLib.SetTheory.ZFC.cumulativeStageRank_eq_iSup`,
  `PaperLib.SetTheory.ZFC.mem_cumulativeStage_iff`,
  `PaperLib.SetTheory.ZFC.exists_mem_cumulativeStage`: recursive supremum rank identity, stage
  membership characterization, and cumulative stage exhaustion.
* `PaperLib.SetTheory.ZFC.mostowskiCollapse_unique_transitiveSet`,
  `PaperLib.SetTheory.ZFC.mostowskiCollapse_extensionalIso`,
  `PaperLib.SetTheory.ZFC.exists_transitiveSet_relIso_iff`: Mostowski–Shepherdson collapsing
  uniqueness, existence, and full characterization.
* `PaperLib.SetTheory.ZFC.ackermannCoding_hereditarilyFiniteEquiv`,
  `PaperLib.SetTheory.ZFC.vonNeumann_omega0_image_mem`,
  `PaperLib.SetTheory.ZFC.not_exists_inductive_mem_vonNeumann_omega0`: Ackermann's binary-bit
  isomorphism, verification of all finitary ZF axioms in $V_\omega$, and failure of Infinity.
* `PaperLib.SetTheory.ZFC.levyReflectingStages_isClub`,
  `PaperLib.SetTheory.ZFC.sSup_mem_levyReflectingStages`,
  `PaperLib.SetTheory.ZFC.levyReflection_finiteFormulaList`: Lévy's reflection principle for finite
  formula lists in club and cofinal limit-stage forms.

## References

* E. Zermelo, *Über Grenzzahlen und Mengenbereiche*, Fund. Math. 16 (1930), 29–47,
  doi:10.4064/fm-16-1-29-47.
* W. Ackermann, *Die Widerspruchsfreiheit der allgemeinen Mengenlehre*, Math. Ann. 114 (1937),
  305–315, doi:10.1007/bf01594179.
* A. Mostowski, *An undecidable arithmetical statement*, Fund. Math. 36 (1949), 143–164,
  doi:10.4064/fm-36-1-143-164.
* J. C. Shepherdson, *Inner models for set theory—Part I*, J. Symbolic Logic 16 (1951), 161–190,
  doi:10.2307/2266389.
* A. Lévy, *Axiom schemata of strong infinity in axiomatic set theory*, Pacific J. Math. 10 (1960),
  223–238, doi:10.2140/pjm.1960.10.223.
* K. Kunen, *Set Theory: An Introduction to Independence Proofs* (1980), North-Holland, Amsterdam,
  ISBN 978-0-444-85401-8.
* T. Jech, *Set Theory* (2003), 3rd millennium ed., Springer-Verlag, Berlin,
  doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.

## Tags

set theory, ZFC, cumulative hierarchy, von Neumann rank, Mostowski collapse, Ackermann coding,
Levy reflection
-/

public section

universe u v

namespace PaperLib.SetTheory.ZFC

open FirstOrder FirstOrder.Language Order ZFSet

/-! ### Section 1: Ordinal-Indexed Von Neumann Stages and Foundation Rank Identity -/

section StageAndRank

/-- The von Neumann cumulative stage rank of a ZFC set `x : ZFSet.{u}`, defined as its
foundation ordinal rank `x.rank`. -/
noncomputable def cumulativeStageRank (x : ZFSet.{u}) : Ordinal.{u} :=
  x.rank

/-- Definitional bridge identifying `cumulativeStageRank x` with `x.rank`. -/
theorem cumulativeStageRank_def (x : ZFSet.{u}) : cumulativeStageRank x = x.rank := by
  rfl

/-- Strict rank monotonicity: if `y ∈ x`, then `cumulativeStageRank y < cumulativeStageRank x`. -/
theorem cumulativeStageRank_lt_of_mem {x y : ZFSet.{u}} (hy : y ∈ x) :
    cumulativeStageRank y < cumulativeStageRank x :=
  ZFSet.rank_lt_of_mem hy

/-- Rank upper-bound characterization: `cumulativeStageRank x ≤ o` if and only if every member
`y ∈ x` satisfies `cumulativeStageRank y < o`. -/
theorem cumulativeStageRank_le_iff {o : Ordinal.{u}} {x : ZFSet.{u}} :
    cumulativeStageRank x ≤ o ↔ ∀ ⦃y : ZFSet.{u}⦄, y ∈ x → cumulativeStageRank y < o :=
  ZFSet.rank_le_iff

/-- Exact recursive supremum identity for the von Neumann rank:
`cumulativeStageRank x = ⨆ y : x, Order.succ (cumulativeStageRank y.1)`. -/
theorem cumulativeStageRank_eq_iSup (x : ZFSet.{u}) :
    cumulativeStageRank x = ⨆ y : x, Order.succ (cumulativeStageRank y.1) := by
  have hbdd : BddAbove (Set.range fun y : x ↦ Order.succ (cumulativeStageRank y.1)) :=
    Ordinal.bddAbove_of_small
  apply le_antisymm
  · rw [cumulativeStageRank_le_iff]
    intro y hy
    exact (Order.lt_succ (cumulativeStageRank y)).trans_le (le_ciSup hbdd ⟨y, hy⟩)
  · exact Ordinal.iSup_le fun y ↦
      Order.succ_le_of_lt (cumulativeStageRank_lt_of_mem y.2)

/-- The cumulative stage `ZFSet.vonNeumann o` has rank `o`. -/
@[simp]
theorem cumulativeStageRank_stage (o : Ordinal.{u}) :
    cumulativeStageRank (ZFSet.vonNeumann o) = o :=
  ZFSet.rank_vonNeumann o

/-- Every cumulative stage `ZFSet.vonNeumann o` is a transitive set. -/
theorem cumulativeStage_isTransitive (o : Ordinal.{u}) :
    (ZFSet.vonNeumann o).IsTransitive :=
  ZFSet.isTransitive_vonNeumann o

/-- The cumulative hierarchy `o ↦ ZFSet.vonNeumann o` is strictly monotone under `⊂`. -/
theorem cumulativeStage_strictMono :
    StrictMono (ZFSet.vonNeumann : Ordinal.{u} → ZFSet.{u}) :=
  ZFSet.vonNeumann_strictMono

/-- Successor stage powerset identity: `ZFSet.vonNeumann (o + 1) = powerset (ZFSet.vonNeumann o)`.
-/
theorem cumulativeStage_succ (o : Ordinal.{u}) :
    ZFSet.vonNeumann (o + 1) = (ZFSet.vonNeumann o).powerset :=
  ZFSet.vonNeumann_add_one o

/-- Limit stage union continuity: for any prelimit ordinal `o`,
`ZFSet.vonNeumann o = ⋃ a : Set.Iio o, ZFSet.vonNeumann a.1`. -/
theorem cumulativeStage_limit {o : Ordinal.{u}} (ho : Order.IsSuccPrelimit o) :
    ZFSet.vonNeumann o = ⋃ a : Set.Iio o, ZFSet.vonNeumann a.1 :=
  ZFSet.vonNeumann_of_isSuccPrelimit ho

/-- Stage membership equivalence: `x ∈ ZFSet.vonNeumann o ↔ cumulativeStageRank x < o`. -/
theorem mem_cumulativeStage_iff {o : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ ZFSet.vonNeumann o ↔ cumulativeStageRank x < o :=
  ZFSet.mem_vonNeumann

/-- Stage exhaustion: every ZFC set `x : ZFSet.{u}` belongs to `ZFSet.vonNeumann o` for some
ordinal `o : Ordinal.{u}`. -/
theorem exists_mem_cumulativeStage (x : ZFSet.{u}) :
    ∃ o : Ordinal.{u}, x ∈ ZFSet.vonNeumann o :=
  ⟨Order.succ (cumulativeStageRank x), mem_cumulativeStage_iff.2 (Order.lt_succ _)⟩

-- Non-vacuity witness for Section 1: `{∅, {∅}}` has rank `2` and belongs to `V_3`.
private theorem cumulativeStageRank_pair_empty_singleton_example :
    let x : ZFSet.{u} := {∅, {∅}}
    cumulativeStageRank x = 2 ∧
      (⨆ y : x, Order.succ (cumulativeStageRank y.1)) = 2 ∧
      x ∈ ZFSet.vonNeumann (3 : Ordinal.{u}) := by
  intro x
  have hrank : cumulativeStageRank x = 2 := by
    rw [cumulativeStageRank_def, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_empty,
      Order.succ_eq_add_one, Order.succ_eq_add_one, zero_add, one_add_one_eq_two]
    exact max_eq_right one_le_two
  refine ⟨hrank, (cumulativeStageRank_eq_iSup x).symm.trans hrank, ?_⟩
  rw [mem_cumulativeStage_iff, hrank]
  have h23 : (2 : Ordinal.{u}) < 3 := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_ofNat (n := 3), Nat.cast_lt]
    decide
  exact h23

example :
    let x : ZFSet.{u} := {∅, {∅}}
    cumulativeStageRank x = 2 ∧
      (⨆ y : x, Order.succ (cumulativeStageRank y.1)) = 2 ∧
      x ∈ ZFSet.vonNeumann (3 : Ordinal.{u}) :=
  cumulativeStageRank_pair_empty_singleton_example

end StageAndRank

/-! ### Section 2: Mostowski–Shepherdson Collapsing Lemma -/

section MostowskiCollapse

/-- Mostowski uniqueness for transitive sets: if `M : ZFSet.{u}` is transitive and
`e : r ≃r Subrel (· ∈ ·) (· ∈ M)` is a relational isomorphism, then
`M = ZFSet.mostowskiCollapseSet.{u, v} r` and `e` agrees pointwise with
`ZFSet.mostowskiCollapseRelIso.{u, v} r`. -/
theorem mostowskiCollapse_unique_transitiveSet {α : Type v} (r : α → α → Prop)
    [WellFounded r] [Small.{u} α] [Relation.IsExtensional r]
    {M : ZFSet.{u}} (hM : M.IsTransitive)
    (e : r ≃r Subrel (· ∈ ·) (· ∈ M)) :
    M = ZFSet.mostowskiCollapseSet.{u, v} r ∧
      ∀ a : α, (e a : ZFSet.{u}) = (ZFSet.mostowskiCollapseRelIso.{u, v} r a : ZFSet.{u}) :=
  ZFSet.eq_and_set_eq_mostowskiCollapseSet_of_relIso hM e

/-- **Mostowski–Shepherdson collapsing theorem**: every `u`-small well-founded extensional
relation `r` on `α` is relation-isomorphic to `(M, ∈)` for a unique transitive set
`M : ZFSet.{u}`, witnessed by `ZFSet.mostowskiCollapseRelIso`. -/
theorem mostowskiCollapse_extensionalIso {α : Type v} (r : α → α → Prop)
    [WellFounded r] [Small.{u} α] [Relation.IsExtensional r] :
    ∃ M : ZFSet.{u}, M.IsTransitive ∧
      Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ M)) ∧
      ∀ M' : ZFSet.{u}, M'.IsTransitive →
        Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ M')) → M' = M := by
  refine ⟨ZFSet.mostowskiCollapseSet.{u, v} r, ZFSet.isTransitive_mostowskiCollapseSet,
    ⟨ZFSet.mostowskiCollapseRelIso.{u, v} r⟩, ?_⟩
  rintro M' hM' ⟨e⟩
  exact (mostowskiCollapse_unique_transitiveSet.{u, v} r hM' e).1

/-- Mostowski–Shepherdson characterization theorem: for any binary relation `r : α → α → Prop`
on a `u`-small carrier `α`, there exist a transitive set `M : ZFSet.{u}` and a relation
isomorphism `r ≃r Subrel (· ∈ ·) (· ∈ M)` if and only if `WellFounded r` and
`Relation.IsExtensional r`. -/
theorem exists_transitiveSet_relIso_iff {α : Type v} (r : α → α → Prop) [Small.{u} α] :
    (∃ M : ZFSet.{u}, M.IsTransitive ∧ Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ M))) ↔
      WellFounded r ∧ Relation.IsExtensional r := by
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    have hwfM : WellFounded (Subrel ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ M)) :=
      (Subrel.relEmbedding (· ∈ ·) (· ∈ M)).wellFounded ZFSet.mem_wf
    have hwf : WellFounded r := e.toRelEmbedding.wellFounded hwfM
    have : Relation.IsExtensional (Subrel ((· ∈ ·) : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ M)) :=
      hM.isExtensional_subrel
    exact ⟨hwf, e.isExtensional⟩
  · rintro ⟨hwf, hext⟩
    exact ⟨ZFSet.mostowskiCollapseSet.{u, v} r,
      ZFSet.isTransitive_mostowskiCollapseSet,
      ⟨ZFSet.mostowskiCollapseRelIso.{u, v} r⟩⟩

-- Non-vacuity and sharpness witness for Section 2: `(Fin 3, <)` collapses whereas `(Fin 3, ⊥)`
-- fails extensionality and admits no `∈`-isomorphism onto any transitive set.
private theorem mostowskiCollapse_fin3_example :
    (∃ M : ZFSet.{u}, M.IsTransitive ∧
      Nonempty (((· < ·) : Fin 3 → Fin 3 → Prop) ≃r Subrel (· ∈ ·) (· ∈ M))) ∧
    ¬ (∃ M : ZFSet.{u}, M.IsTransitive ∧
      Nonempty ((fun _ _ : Fin 3 ↦ False) ≃r Subrel (· ∈ ·) (· ∈ M))) := by
  constructor
  · exact (exists_transitiveSet_relIso_iff.{u, 0} ((· < ·) : Fin 3 → Fin 3 → Prop)).mpr
      ⟨inferInstance, inferInstance⟩
  · rw [exists_transitiveSet_relIso_iff.{u, 0}]
    rintro ⟨_, hext⟩
    have h01 : (0 : Fin 3) = 1 := hext.extensional fun _ ↦ Iff.rfl
    exact absurd h01 (by decide)

example :
    (∃ M : ZFSet.{u}, M.IsTransitive ∧
      Nonempty (((· < ·) : Fin 3 → Fin 3 → Prop) ≃r Subrel (· ∈ ·) (· ∈ M))) ∧
    ¬ (∃ M : ZFSet.{u}, M.IsTransitive ∧
      Nonempty ((fun _ _ : Fin 3 ↦ False) ≃r Subrel (· ∈ ·) (· ∈ M))) :=
  mostowskiCollapse_fin3_example

end MostowskiCollapse

/-! ### Section 3: Ackermann's Binary-Bit Bijection and Finitary ZF Axioms in `V_ω` -/

section AckermannAndFinitaryZF

/-- Ackermann's binary-bit membership relation on `ℕ`: `ackermannBitMem m n` holds when the
`m`-th binary digit of `n` is `1` (`n.testBit m = true`). -/
def ackermannBitMem (m n : ℕ) : Prop :=
  n.testBit m = true

/-- Characterization of `ackermannBitMem` via `Nat.testBit`. -/
@[simp, grind =]
theorem ackermannBitMem_iff {m n : ℕ} :
    ackermannBitMem m n ↔ n.testBit m = true :=
  Iff.rfl

/-- Computable decidability of `ackermannBitMem`. -/
instance instDecidableRelAckermannBitMem : DecidableRel ackermannBitMem :=
  fun m n ↦ inferInstanceAs (Decidable (n.testBit m = true))

/-- Well-foundedness of `ackermannBitMem`, since `n.testBit m = true` implies `m < n`. -/
theorem ackermannBitMem_wf : WellFounded ackermannBitMem :=
  Subrelation.wf
    (fun h ↦ Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h))
    Nat.lt_wfRel.wf

/-- Instance registration for `WellFounded ackermannBitMem`. -/
instance instWellFoundedAckermannBitMem : WellFounded ackermannBitMem :=
  ackermannBitMem_wf

/-- Extensionality of `ackermannBitMem`: two natural numbers with the same set of `1`-bits are
equal. -/
theorem ackermannBitMem_isExtensional : Relation.IsExtensional ackermannBitMem :=
  ⟨fun _ _ h ↦ Nat.eq_of_testBit_eq fun k ↦ Bool.eq_iff_iff.mpr (h k)⟩

/-- Instance registration for `Relation.IsExtensional ackermannBitMem`. -/
instance instIsExtensionalAckermannBitMem : Relation.IsExtensional ackermannBitMem :=
  ackermannBitMem_isExtensional

/-- Ackermann's relational isomorphism between `(ℕ, ackermannBitMem)` and
`(ZFSet.vonNeumann Ordinal.omega0, ∈)`. -/
noncomputable def ackermannCodingHereditarilyFiniteEquiv :
    ackermannBitMem ≃r Subrel (· ∈ ·) (· ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) :=
  ZFSet.ackermannRelIso.{u}

/-- The underlying bijection of `ackermannCodingHereditarilyFiniteEquiv` is `ZFSet.ackermannEquiv`.
-/
@[simp]
theorem ackermannCodingHereditarilyFiniteEquiv_toEquiv :
    ackermannCodingHereditarilyFiniteEquiv.{u}.toEquiv = ZFSet.ackermannEquiv.{u} :=
  ZFSet.ackermannRelIso_toEquiv

/-- Coercing `ackermannCodingHereditarilyFiniteEquiv n` to `ZFSet.{u}` yields
`ZFSet.ackermann n`. -/
@[simp]
theorem ackermannCodingHereditarilyFiniteEquiv_apply_coe (n : ℕ) :
    ((ackermannCodingHereditarilyFiniteEquiv.{u} n :
        ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) : ZFSet.{u}) =
      ZFSet.ackermann.{u} n := by
  change ((ZFSet.ackermannRelIso.{u} n : _) : ZFSet.{u}) = _
  rw [ZFSet.ackermannRelIso_apply, ZFSet.ackermannEquiv_apply_coe]

/-- Inverse evaluation of `ackermannCodingHereditarilyFiniteEquiv` on an Ackermann code. -/
@[simp]
theorem ackermannCodingHereditarilyFiniteEquiv_symm_apply (n : ℕ)
    {h : ZFSet.ackermann.{u} n ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})} :
    ackermannCodingHereditarilyFiniteEquiv.{u}.symm ⟨ZFSet.ackermann.{u} n, h⟩ = n := by
  change ZFSet.ackermannRelIso.{u}.symm ⟨ZFSet.ackermann.{u} n, h⟩ = n
  rw [ZFSet.ackermannRelIso_symm_apply, ZFSet.ackermannEquiv_symm_ackermann]

/-- **Ackermann's binary-bit isomorphism theorem**: `(ℕ, ackermannBitMem)` is relation-isomorphic
to `(ZFSet.vonNeumann Ordinal.omega0, ∈)`, witnessed by `ackermannCodingHereditarilyFiniteEquiv`.
-/
theorem ackermannCoding_hereditarilyFiniteEquiv :
    Nonempty (ackermannBitMem ≃r
      Subrel (· ∈ ·) (· ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}))) :=
  ⟨ackermannCodingHereditarilyFiniteEquiv.{u}⟩

/-- **Finitary ZF Axiom 1 (Extensionality)** in $V_\omega$: any two sets in `V_ ω` having the same
members in `V_ ω` are equal. -/
theorem vonNeumann_omega0_extensionality :
    ∀ x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}),
      ∀ y ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}),
        (∀ z ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}), z ∈ x ↔ z ∈ y) → x = y :=
  ZFSet.satisfiesZFCAxiom_extensionality_of_isTransitive
    (ZFSet.isTransitive_vonNeumann Ordinal.omega0)

/-- **Finitary ZF Axiom 2 (Empty Set)** in $V_\omega$: `∅ ∈ ZFSet.vonNeumann Ordinal.omega0`. -/
theorem vonNeumann_omega0_empty_mem :
    (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
  exact Ordinal.omega0_pos

/-- **Finitary ZF Axiom 3 (Pairing)** in $V_\omega$: if `x, y ∈ V_ ω`, then `{x, y} ∈ V_ ω`. -/
theorem vonNeumann_omega0_pair_mem {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (hy : y ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) :
    ({x, y} : ZFSet.{u}) ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  rw [ZFSet.mem_vonNeumann] at hx hy ⊢
  rw [ZFSet.rank_pair]
  exact max_lt (Ordinal.isSuccLimit_omega0.succ_lt hx) (Ordinal.isSuccLimit_omega0.succ_lt hy)

/-- **Finitary ZF Axiom 4 (Union)** in $V_\omega$: if `x ∈ V_ ω`, then `⋃₀ x ∈ V_ ω`. -/
theorem vonNeumann_omega0_sUnion_mem {x : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) :
    (⋃₀ x : ZFSet.{u}) ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  rw [ZFSet.mem_vonNeumann] at hx ⊢
  exact (ZFSet.rank_sUnion_le x).trans_lt hx

/-- **Finitary ZF Axiom 5 (Power Set)** in $V_\omega$: if `x ∈ V_ ω`, then `x.powerset ∈ V_ ω`. -/
theorem vonNeumann_omega0_powerset_mem {x : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) :
    x.powerset ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  rw [ZFSet.mem_vonNeumann] at hx ⊢
  rw [ZFSet.rank_powerset]
  exact Ordinal.isSuccLimit_omega0.succ_lt hx

/-- **Finitary ZF Axiom 6 (Separation)** in $V_\omega$: for any `x ∈ V_ ω` and predicate
`p : ZFSet.{u} → Prop`, `x.sep p ∈ V_ ω`. -/
theorem vonNeumann_omega0_sep_mem (p : ZFSet.{u} → Prop) {x : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) :
    x.sep p ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset hx

private lemma finite_of_mem_vonNeumann_omega0 {x : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) :
    (x : Set ZFSet.{u}).Finite := by
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (ZFSet.mem_vonNeumann.1 hx)
  have hsub : (x : Set ZFSet.{u}) ⊆
      (ZFSet.vonNeumann ((k + 1 : ℕ) : Ordinal.{u}) : Set ZFSet.{u}) := by
    intro z hz
    exact ZFSet.mem_vonNeumann.2 ((ZFSet.rank_lt_of_mem hz).trans
      (hk ▸ Nat.cast_lt.2 (Nat.lt_succ_self k)))
  have hfinVk : Finite (ZFSet.vonNeumann ((k + 1 : ℕ) : Ordinal.{u})) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [ZFSet.natCard_vonNeumann_natCast (k + 1), ZFSet.ackermannTower_succ]
    exact pow_ne_zero _ (by decide)
  exact Set.Finite.subset (Set.toFinite _) hsub

/-- **Finitary ZF Axiom 7 (Replacement / Definable Image)** in $V_\omega$: if `x ∈ V_ ω` and
`f : ZFSet.{u} → ZFSet.{u}` is a definable function sending every member of `x` into `V_ ω`, then
`ZFSet.image f x ∈ V_ ω`. -/
theorem vonNeumann_omega0_image_mem (f : ZFSet.{u} → ZFSet.{u}) [ZFSet.Definable₁ f]
    {x : ZFSet.{u}} (hx : x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (hf : ∀ z ∈ x, f z ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) :
    ZFSet.image f x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  classical
  -- Step 1: Every set in `V_ω` is finite, so its image under `f` is finite.
  have himg_fin : (f '' (x : Set ZFSet.{u})).Finite := (finite_of_mem_vonNeumann_omega0 hx).image f
  -- Step 2: Bound the rank of `ZFSet.image f x` strictly below `ω`.
  rw [ZFSet.mem_vonNeumann]
  let fs : Finset ZFSet.{u} := himg_fin.toFinset
  rcases fs.eq_empty_or_nonempty with hemp | hne
  · have himg_empty : ZFSet.image f x = ∅ := by
      ext y
      simp only [ZFSet.mem_image, ZFSet.notMem_empty, iff_false, not_exists, not_and]
      intro z hzx hfz
      have hy_mem : y ∈ fs := himg_fin.mem_toFinset.2 ⟨z, hzx, hfz⟩
      rw [hemp] at hy_mem
      exact Finset.notMem_empty y hy_mem
    rw [himg_empty, ZFSet.rank_empty]
    exact Ordinal.omega0_pos
  · obtain ⟨w, hw_mem, hw_max⟩ := fs.exists_max_image (fun z : ZFSet.{u} ↦ Order.succ z.rank) hne
    obtain ⟨z, hzx, rfl⟩ := himg_fin.mem_toFinset.1 hw_mem
    have hle : (ZFSet.image f x).rank ≤ Order.succ (f z).rank := by
      rw [ZFSet.rank_le_iff]
      intro y hy
      obtain ⟨u, hux, rfl⟩ := ZFSet.mem_image.1 hy
      exact (Order.lt_succ (f u).rank).trans_le
        (hw_max (f u) (himg_fin.mem_toFinset.2 ⟨u, hux, rfl⟩))
    exact hle.trans_lt (Ordinal.isSuccLimit_omega0.succ_lt (ZFSet.mem_vonNeumann.1 (hf z hzx)))

/-- **Finitary ZF Axiom 8 (Regularity / Foundation)** in $V_\omega$: every nonempty `x ∈ V_ ω`
contains an element `y ∈ V_ ω ∩ x` disjoint from `x` inside `V_ ω`. -/
theorem vonNeumann_omega0_regularity :
    ∀ x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}),
      (∃ y ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}), y ∈ x) →
        ∃ y ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}),
          y ∈ x ∧ ∀ z ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}), z ∈ y → z ∉ x :=
  ZFSet.satisfiesZFCAxiom_foundation_of_isTransitive
    (ZFSet.isTransitive_vonNeumann Ordinal.omega0)

/-- **Failure of Infinity (part 1)**: the von Neumann ordinal `ZFSet.omega` does not belong to
`ZFSet.vonNeumann Ordinal.omega0`. -/
theorem omega_notMem_vonNeumann_omega0 :
    ZFSet.omega.{u} ∉ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_omega]
  exact lt_irrefl _

/-- **Failure of Infinity (part 2)**: no inductive set `I` containing `∅` and closed under
`y ↦ insert y y` belongs to `ZFSet.vonNeumann Ordinal.omega0`. -/
theorem not_exists_inductive_mem_vonNeumann_omega0 :
    ¬ ∃ I ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}),
      (∅ : ZFSet.{u}) ∈ I ∧ ∀ y ∈ I, insert y y ∈ I := by
  rintro ⟨I, hI, h0, hsucc⟩
  have hnat : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ I := by
    intro n
    induction n with
    | zero => simpa [Ordinal.toZFSet_zero] using h0
    | succ n ih =>
        rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
        exact hsucc _ ih
  have hle : Ordinal.omega0.{u} ≤ I.rank := by
    rw [Ordinal.omega0_le]
    intro n
    have hlt := ZFSet.rank_lt_of_mem (hnat n)
    rw [Ordinal.rank_toZFSet] at hlt
    exact hlt.le
  exact (not_lt_of_ge hle) (ZFSet.mem_vonNeumann.1 hI)

-- Non-vacuity and sharpness witness for Section 3: Ackermann evaluations on `0..3`, bit membership
-- `1 ∈_bit 3`, closure of `V_ω` on `{∅, {∅}}`, and failure of Infinity.
private theorem ackermannCoding_and_vonNeumann_omega0_example :
    (ZFSet.ackermann.{u} 0 = ∅ ∧
      ZFSet.ackermann.{u} 1 = {∅} ∧
      ZFSet.ackermann.{u} 2 = {{∅}} ∧
      ZFSet.ackermann.{u} 3 = {∅, {∅}} ∧
      ackermannBitMem 1 3 ∧
      ({∅, {∅}} : ZFSet.{u}) ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) ∧
    ZFSet.omega.{u} ∉ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  have hbit : ackermannBitMem 1 3 := by decide
  have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
    vonNeumann_omega0_empty_mem
  have h1 : ({∅} : ZFSet.{u}) ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
    rw [← ZFSet.pair_eq_singleton]
    exact vonNeumann_omega0_pair_mem h0 h0
  exact ⟨⟨ZFSet.ackermann_zero, ZFSet.ackermann_one, ZFSet.ackermann_two, ZFSet.ackermann_three,
      hbit, vonNeumann_omega0_pair_mem h0 h1⟩,
    omega_notMem_vonNeumann_omega0⟩

example :
    (ZFSet.ackermann.{u} 0 = ∅ ∧
      ZFSet.ackermann.{u} 1 = {∅} ∧
      ZFSet.ackermann.{u} 2 = {{∅}} ∧
      ZFSet.ackermann.{u} 3 = {∅, {∅}} ∧
      ackermannBitMem 1 3 ∧
      ({∅, {∅}} : ZFSet.{u}) ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) ∧
    ZFSet.omega.{u} ∉ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}) :=
  ackermannCoding_and_vonNeumann_omega0_example

end AckermannAndFinitaryZF

/-! ### Section 4: Lévy's Reflection Principle for Finite Formula Lists -/

section LevyReflectionPrinciple

private def ReflectsBoundedFormula {n : ℕ}
    (ψ : FirstOrder.Language.setTheory.BoundedFormula Empty n) (α : Ordinal.{u}) : Prop :=
  ∀ a : Fin n → ZFSet.stageSubstructure α,
    ψ.Realize default a ↔ ψ.Realize default (Subtype.val ∘ a)

/-- Hereditary stage reflection predicate on bounded set-theory formulas:
`HereditarilyReflectsStage φ α` holds when every universal subformula of `φ` reflects between
`ZFSet.stageSubstructure α` and `ZFSet.{u}`. -/
@[expose]
def HereditarilyReflectsStage :
    ∀ {n : ℕ}, FirstOrder.Language.setTheory.BoundedFormula Empty n → Ordinal.{u} → Prop
  | _, .falsum, _ => True
  | _, .equal _ _, _ => True
  | _, .rel _ _, _ => True
  | _, .imp φ₁ φ₂, α => HereditarilyReflectsStage φ₁ α ∧ HereditarilyReflectsStage φ₂ α
  | n, .all ψ, α =>
      (∀ a : Fin n → ZFSet.stageSubstructure α,
        ψ.all.Realize default a ↔ ψ.all.Realize default (Subtype.val ∘ a)) ∧
      HereditarilyReflectsStage ψ α

private lemma term_realize_coe_eq {n : ℕ} {α : Ordinal.{u}}
    (a : Fin n → ZFSet.stageSubstructure α)
    (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :
    FirstOrder.Language.Term.realize (Sum.elim default (Subtype.val ∘ a)) t =
      (FirstOrder.Language.Term.realize
        (M := ZFSet.stageSubstructure α) (Sum.elim default a) t : ZFSet.{u}) := by
  cases t with
  | var x =>
      cases x with
      | inl e => exact Empty.elim e
      | inr i => rfl
  | func f _ => exact isEmptyElim f

private lemma hereditarilyReflectsStage_reflectsBoundedFormula {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) {α : Ordinal.{u}}
    (h : HereditarilyReflectsStage φ α) : ReflectsBoundedFormula φ α := by
  induction φ with
  | falsum =>
      intro a
      rfl
  | equal t₁ t₂ =>
      intro a
      change (FirstOrder.Language.Term.realize
          (M := ZFSet.stageSubstructure α)
          (Sum.elim (default : Empty → ZFSet.stageSubstructure α) a) t₁ =
          FirstOrder.Language.Term.realize
          (M := ZFSet.stageSubstructure α)
          (Sum.elim (default : Empty → ZFSet.stageSubstructure α) a) t₂) ↔
        (FirstOrder.Language.Term.realize
          (M := ZFSet.{u})
          (Sum.elim (default : Empty → ZFSet.{u}) (Subtype.val ∘ a)) t₁ =
          FirstOrder.Language.Term.realize
          (M := ZFSet.{u})
          (Sum.elim (default : Empty → ZFSet.{u}) (Subtype.val ∘ a)) t₂)
      rw [term_realize_coe_eq a t₁, term_realize_coe_eq a t₂, Subtype.coe_inj]
  | rel R ts =>
      intro a
      cases R
      change Structure.RelMap FirstOrder.Language.setTheory.memSymb
        (fun i ↦ FirstOrder.Language.Term.realize
          (M := ZFSet.stageSubstructure α)
          (Sum.elim (default : Empty → ZFSet.stageSubstructure α) a) (ts i)) ↔
        Structure.RelMap FirstOrder.Language.setTheory.memSymb
          (fun i ↦ FirstOrder.Language.Term.realize
            (M := ZFSet.{u})
            (Sum.elim (default : Empty → ZFSet.{u}) (Subtype.val ∘ a)) (ts i))
      rw [ZFSet.relMap_substructure_memSymb, ZFSet.relMap_setTheory_memSymb,
        term_realize_coe_eq a (ts 0), term_realize_coe_eq a (ts 1)]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      intro a
      simp only [BoundedFormula.realize_imp]
      exact imp_congr (ih₁ h.1 a) (ih₂ h.2 a)
  | all ψ _ =>
      exact h.1

private lemma realize_relabel_inr_eq {k : ℕ}
    (φ : FirstOrder.Language.setTheory.Formula (Fin k))
    {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    (v : Empty → M) (a : Fin k → M) :
    (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) φ).Realize v a ↔
      φ.Realize a := by
  rw [BoundedFormula.realize_relabel]
  have h1 : (Sum.elim v (a ∘ Fin.castAdd 0) ∘
      (Sum.inr : Fin k → Empty ⊕ Fin k)) = a := by
    ext i
    simp
  have h2 : a ∘ Fin.natAdd k = (default : Fin 0 → M) := funext fun i ↦ Fin.elim0 i
  rw [h1, h2]
  rfl

/-- The class of ordinals `α` whose cumulative stage substructure `ZFSet.stageSubstructure α`
hereditarily reflects every formula in the finite list `Γ` between `ZFSet.stageSubstructure α`
and `ZFSet.{u}`. -/
def levyReflectingStages {k : ℕ}
    (Γ : List (FirstOrder.Language.setTheory.Formula (Fin k))) : Set Ordinal.{u} :=
  {α : Ordinal.{u} | ∀ φ ∈ Γ, HereditarilyReflectsStage (BoundedFormula.relabel Sum.inr φ) α}

/-- Membership characterization for `levyReflectingStages`. -/
theorem mem_levyReflectingStages_iff {k : ℕ}
    {Γ : List (FirstOrder.Language.setTheory.Formula (Fin k))} {α : Ordinal.{u}} :
    α ∈ levyReflectingStages.{u} Γ ↔
      ∀ φ ∈ Γ, HereditarilyReflectsStage (BoundedFormula.relabel Sum.inr φ) α :=
  Iff.rfl

/-- Every ordinal `α ∈ levyReflectingStages Γ` reflects every formula `φ ∈ Γ` between
`ZFSet.stageSubstructure α` and `ZFSet.{u}`. -/
theorem realize_iff_of_mem_levyReflectingStages {k : ℕ}
    {Γ : List (FirstOrder.Language.setTheory.Formula (Fin k))} {α : Ordinal.{u}}
    (hα : α ∈ levyReflectingStages.{u} Γ)
    {φ : FirstOrder.Language.setTheory.Formula (Fin k)} (hφ : φ ∈ Γ)
    (a : Fin k → ZFSet.stageSubstructure α) :
    φ.Realize a ↔ φ.Realize (Subtype.val ∘ a) := by
  have href := hereditarilyReflectsStage_reflectsBoundedFormula
    (BoundedFormula.relabel Sum.inr φ) (mem_levyReflectingStages_iff.1 hα φ hφ) a
  exact (realize_relabel_inr_eq φ default a).symm.trans
    (href.trans (realize_relabel_inr_eq φ default (Subtype.val ∘ a)))

private lemma exists_fin_max :
    ∀ {k : ℕ} {β : Type*} [LinearOrder β] [Nonempty β] (f : Fin k → β),
      ∃ m : β, ∀ i : Fin k, f i ≤ m
  | 0, _, _, _, _ => ⟨Classical.arbitrary _, fun i ↦ Fin.elim0 i⟩
  | _ + 1, _, _, _, f =>
      let ⟨m, hm⟩ := exists_fin_max (f ∘ Fin.castSucc)
      ⟨max m (f (Fin.last _)),
        Fin.lastCases (le_max_right _ _) fun i ↦ (hm i).trans (le_max_left _ _)⟩

private lemma hereditarilyReflectsStage_of_isElementary {α : Ordinal.{u}}
    (hα : (ZFSet.stageSubstructure α).IsElementary) :
    ∀ {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n),
      HereditarilyReflectsStage φ α
  | _, .falsum => trivial
  | _, .equal _ _ => trivial
  | _, .rel _ _ => trivial
  | _, .imp φ₁ φ₂ =>
      ⟨hereditarilyReflectsStage_of_isElementary hα φ₁,
       hereditarilyReflectsStage_of_isElementary hα φ₂⟩
  | _, .all ψ =>
      ⟨fun a ↦ by
        let E : FirstOrder.Language.setTheory.ElementarySubstructure ZFSet.{u} :=
          ⟨ZFSet.stageSubstructure α, hα⟩
        have hmap := (E.subtype.map_boundedFormula ψ.all default a).symm
        have hdef : (E.subtype ∘ (default : Empty → E)) = default := funext fun e ↦ Empty.elim e
        rw [hdef] at hmap
        exact hmap,
       hereditarilyReflectsStage_of_isElementary hα ψ⟩

private lemma hereditarilyReflectsStage_sSup {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n)
    {T : Set Ordinal.{u}} (hT_ne : T.Nonempty) (hT_bdd : BddAbove T)
    (hnmem : sSup T ∉ T)
    (hT : ∀ γ ∈ T, HereditarilyReflectsStage φ γ) :
    HereditarilyReflectsStage φ (sSup T) := by
  induction φ with
  | falsum => trivial
  | equal _ _ => trivial
  | rel _ _ => trivial
  | imp φ₁ φ₂ ih₁ ih₂ =>
      exact ⟨ih₁ fun γ hγ ↦ (hT γ hγ).1, ih₂ fun γ hγ ↦ (hT γ hγ).2⟩
  | @all m ψ ih =>
      have hψ_sSup : HereditarilyReflectsStage ψ (sSup T) :=
        ih fun γ hγ ↦ (hT γ hγ).2
      refine ⟨fun a ↦ ?_, hψ_sSup⟩
      rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
      constructor
      · intro hsSup b
        by_contra hb
        -- Step 1: Capture the finite parameter tuple `a` inside a single stage `γ₁ ∈ T`.
        have hneT : Nonempty T := hT_ne.to_subtype
        have hex_i : ∀ i : Fin m, ∃ γ : T, (a i : ZFSet.{u}).rank < γ.1 := by
          intro i
          obtain ⟨γ, hγT, hlt⟩ := (lt_csSup_iff hT_bdd hT_ne).1
            (ZFSet.mem_vonNeumann.1 (ZFSet.mem_stageSubstructure_iff.1 (a i).2))
          exact ⟨⟨γ, hγT⟩, hlt⟩
        choose γs hγs using hex_i
        obtain ⟨γ_max, hγ_max⟩ := exists_fin_max γs
        have hγ_lt : γ_max.1 < sSup T :=
          lt_of_le_of_ne (le_csSup hT_bdd γ_max.2) fun heq ↦ hnmem (heq ▸ γ_max.2)
        obtain ⟨γ₁, hγ₁T, hγ_lt₁⟩ := (lt_csSup_iff hT_bdd hT_ne).1 hγ_lt
        let a₁ : Fin m → ZFSet.stageSubstructure γ₁ := fun i ↦
          ⟨(a i).1, ZFSet.mem_stageSubstructure_iff.2
            (ZFSet.mem_vonNeumann.2 ((hγs i).trans (lt_of_le_of_lt (hγ_max i) hγ_lt₁)))⟩
        -- Step 2: Reflect the ambient counterexample `b` down into `V_{γ₁}`.
        have hall₁ : ¬ ψ.all.Realize default a₁ := by
          intro hreal
          have hamb := ((hT γ₁ hγ₁T).1 a₁).1 hreal
          rw [BoundedFormula.realize_all] at hamb
          exact hb (hamb b)
        rw [BoundedFormula.realize_all, not_forall] at hall₁
        obtain ⟨c, hc⟩ := hall₁
        -- Step 3: Lift `c ∈ V_{γ₁} ⊆ V_{sSup T}` and transfer `ψ` back via `hψ_sSup`.
        have hγ₁_le : γ₁ ≤ sSup T := le_csSup hT_bdd hγ₁T
        let c' : ZFSet.stageSubstructure (sSup T) :=
          ⟨c.1, ZFSet.stageSubstructure_mono hγ₁_le c.2⟩
        have hc_sSup : ψ.Realize default
            (@Fin.snoc m (fun _ ↦ ZFSet.{u})
              (((↑) : ZFSet.stageSubstructure (sSup T) → ZFSet.{u}) ∘ a) c'.1) := by
          have hsub := (hereditarilyReflectsStage_reflectsBoundedFormula ψ hψ_sSup
            (Fin.snoc a c')).1 (hsSup c')
          rwa [Fin.comp_snoc] at hsub
        have hc_sub : ψ.Realize default (Fin.snoc a₁ c) := by
          have hsub := (hereditarilyReflectsStage_reflectsBoundedFormula ψ (hT γ₁ hγ₁T).2
            (Fin.snoc a₁ c)).2
          rw [Fin.comp_snoc] at hsub
          have hc_eq : @Fin.snoc m (fun _ ↦ ZFSet.{u})
              (((↑) : ZFSet.stageSubstructure γ₁ → ZFSet.{u}) ∘ a₁) c.1 =
              @Fin.snoc m (fun _ ↦ ZFSet.{u})
              (((↑) : ZFSet.stageSubstructure (sSup T) → ZFSet.{u}) ∘ a) c'.1 :=
            funext (Fin.lastCases rfl fun _ ↦ rfl)
          exact hsub (hc_eq ▸ hc_sSup)
        exact hc hc_sub
      · intro hamb c
        have hsub := (hereditarilyReflectsStage_reflectsBoundedFormula ψ hψ_sSup
          (Fin.snoc a c)).2
        rw [Fin.comp_snoc] at hsub
        exact hsub (hamb c.1)

/-- **Lévy's Reflection Principle for Finite Formula Lists (Club Property)**:
for any `k : ℕ` and finite list `Γ : List (FirstOrder.Language.setTheory.Formula (Fin k))`,
the class `levyReflectingStages.{u} Γ` is closed and unbounded (`IsClub`) in `Ordinal.{u}`. -/
theorem levyReflectingStages_isClub {k : ℕ}
    (Γ : List (FirstOrder.Language.setTheory.Formula (Fin k))) :
    IsClub (levyReflectingStages.{u} Γ) := by
  refine IsClub.mk ?_ ?_
  · rw [dirSupClosed_iff_of_linearOrder]
    intro T hT hT_ne a ha
    rw [← ha.csSup_eq hT_ne]
    rcases em (sSup T ∈ T) with hmem | hnmem
    · exact hT hmem
    · rw [mem_levyReflectingStages_iff]
      intro φ hφ
      exact hereditarilyReflectsStage_sSup (BoundedFormula.relabel Sum.inr φ) hT_ne ⟨a, ha.1⟩ hnmem
        fun γ hγ ↦ mem_levyReflectingStages_iff.1 (hT hγ) φ hφ
  · intro β
    obtain ⟨α, hβα, _, hα⟩ := ZFSet.exists_gt_isSuccLimit_mem_elementaryReflectingStages.{u} β
    exact ⟨α, mem_levyReflectingStages_iff.2 fun φ _ ↦
      hereditarilyReflectsStage_of_isElementary hα _, hβα.le⟩

/-- Bounded supremum closure of `levyReflectingStages Γ`, deduced from
`levyReflectingStages_isClub`. -/
theorem sSup_mem_levyReflectingStages {k : ℕ}
    {Γ : List (FirstOrder.Language.setTheory.Formula (Fin k))}
    {T : Set Ordinal.{u}} (hT : T ⊆ levyReflectingStages.{u} Γ)
    (hT_ne : T.Nonempty) (hT_bdd : BddAbove T) :
    sSup T ∈ levyReflectingStages.{u} Γ :=
  (levyReflectingStages_isClub Γ).csSup_mem hT hT_ne hT_bdd

/-- Strict cofinality of `levyReflectingStages Γ`: above every ordinal `β`, there exists
`α ∈ levyReflectingStages Γ` with `β < α`. -/
theorem exists_lt_mem_levyReflectingStages {k : ℕ}
    (Γ : List (FirstOrder.Language.setTheory.Formula (Fin k))) (β : Ordinal.{u}) :
    ∃ α ∈ levyReflectingStages.{u} Γ, β < α := by
  obtain ⟨α, hα, hle⟩ := (levyReflectingStages_isClub Γ).isCofinal (Order.succ β)
  exact ⟨α, hα, (Order.lt_succ β).trans_le hle⟩

/-- **Lévy's Reflection Principle for Finite Formula Lists (Cofinal Limit Stage Form)**:
for any `k : ℕ`, finite list `Γ : List (FirstOrder.Language.setTheory.Formula (Fin k))`, and
ordinal `β : Ordinal.{u}`, there exists a limit ordinal `α > β` in `levyReflectingStages Γ`
such that for every `φ ∈ Γ` and every valuation `a : Fin k → ZFSet.stageSubstructure α`,
`φ.Realize a ↔ φ.Realize (Subtype.val ∘ a)`. -/
theorem levyReflection_finiteFormulaList {k : ℕ}
    (Γ : List (FirstOrder.Language.setTheory.Formula (Fin k))) (β : Ordinal.{u}) :
    ∃ α : Ordinal.{u}, β < α ∧ Order.IsSuccLimit α ∧
      ∀ φ ∈ Γ, ∀ a : Fin k → ZFSet.stageSubstructure α,
        φ.Realize a ↔ φ.Realize (Subtype.val ∘ a) := by
  obtain ⟨α, hβα, hlim, hα⟩ := ZFSet.exists_gt_isSuccLimit_mem_elementaryReflectingStages.{u} β
  exact ⟨α, hβα, hlim, fun φ _ a ↦ ZFSet.realize_fin_formula_stageSubstructure_iff hα φ a⟩

-- Non-vacuity and sharpness witness for Section 4: `Γ = [v₀ ∈ v₁, v₀ = v₁, ∃ x, v₀ ∈ x]`
-- gives a club `levyReflectingStages Γ` excluding `1` and containing a limit stage `α > ω`.
private theorem levyReflection_concreteFormulaList_example :
    let φMem : FirstOrder.Language.setTheory.Formula (Fin 2) :=
      FirstOrder.Language.setTheory.memSymb.formula₂ (Term.var 0) (Term.var 1)
    let φEq : FirstOrder.Language.setTheory.Formula (Fin 2) :=
      BoundedFormula.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))
    let φEx : FirstOrder.Language.setTheory.Formula (Fin 2) :=
      (FirstOrder.Language.setTheory.memSymb.boundedFormula₂
        (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))).ex
    let Γ : List (FirstOrder.Language.setTheory.Formula (Fin 2)) := [φMem, φEq, φEx]
    IsClub (levyReflectingStages.{u} Γ) ∧
      (1 : Ordinal.{u}) ∉ levyReflectingStages.{u} Γ ∧
      ∃ α : Ordinal.{u}, Ordinal.omega0 < α ∧ Order.IsSuccLimit α ∧
        ∀ φ ∈ Γ, ∀ a : Fin 2 → ZFSet.stageSubstructure α,
          φ.Realize a ↔ φ.Realize (Subtype.val ∘ a) := by
  intro φMem φEq φEx Γ
  refine ⟨levyReflectingStages_isClub Γ, ?_,
    levyReflection_finiteFormulaList Γ Ordinal.omega0⟩
  intro h1
  have hEmptyV1 : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (1 : Ordinal.{u}) := by
    rw [mem_cumulativeStage_iff, cumulativeStageRank_def, ZFSet.rank_empty]
    exact zero_lt_one
  let a : Fin 2 → ZFSet.stageSubstructure (1 : Ordinal.{u}) := fun _ ↦ ⟨∅, hEmptyV1⟩
  have hExV : φEx.Realize (Subtype.val ∘ a) := by
    dsimp only [φEx, FirstOrder.Language.Formula.Realize]
    rw [BoundedFormula.realize_ex]
    refine ⟨({∅} : ZFSet.{u}), ?_⟩
    simp only [FirstOrder.Language.Relations.boundedFormula₂,
      BoundedFormula.realize_rel, ZFSet.relMap_setTheory_memSymb]
    change (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u})
    exact ZFSet.mem_singleton.2 rfl
  have hExV1 : φEx.Realize a :=
    (realize_iff_of_mem_levyReflectingStages h1 (by simp [Γ]) a).mpr hExV
  dsimp only [φEx, FirstOrder.Language.Formula.Realize] at hExV1
  rw [BoundedFormula.realize_ex] at hExV1
  rcases hExV1 with ⟨x, hx⟩
  simp only [FirstOrder.Language.Relations.boundedFormula₂,
    BoundedFormula.realize_rel, ZFSet.relMap_substructure_memSymb] at hx
  have hmem : (∅ : ZFSet.{u}) ∈ x.1 := hx
  have hrank0 : cumulativeStageRank x.1 = 0 :=
    Order.lt_one_iff.mp (mem_cumulativeStage_iff.1 x.2)
  have hlt : cumulativeStageRank (∅ : ZFSet.{u}) < 0 :=
    hrank0 ▸ cumulativeStageRank_lt_of_mem hmem
  exact not_lt_of_ge zero_le hlt

example :
    let φMem : FirstOrder.Language.setTheory.Formula (Fin 2) :=
      FirstOrder.Language.setTheory.memSymb.formula₂ (Term.var 0) (Term.var 1)
    let φEq : FirstOrder.Language.setTheory.Formula (Fin 2) :=
      BoundedFormula.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))
    let φEx : FirstOrder.Language.setTheory.Formula (Fin 2) :=
      (FirstOrder.Language.setTheory.memSymb.boundedFormula₂
        (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))).ex
    let Γ : List (FirstOrder.Language.setTheory.Formula (Fin 2)) := [φMem, φEq, φEx]
    IsClub (levyReflectingStages.{u} Γ) ∧
      (1 : Ordinal.{u}) ∉ levyReflectingStages.{u} Γ ∧
      ∃ α : Ordinal.{u}, Ordinal.omega0 < α ∧ Order.IsSuccLimit α ∧
        ∀ φ ∈ Γ, ∀ a : Fin 2 → ZFSet.stageSubstructure α,
          φ.Realize a ↔ φ.Realize (Subtype.val ∘ a) :=
  levyReflection_concreteFormulaList_example

end LevyReflectionPrinciple

end PaperLib.SetTheory.ZFC

end
