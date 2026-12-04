/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Antichain
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Minimal

import Mathlib.Data.Fintype.Order
import Mathlib.Order.Bounds.OrderIso

/-!
# Minimal Upper-Bound and Maximal Lower-Bound Complete Posets

This module develops the order-theoretic theory of *MUB-complete*, *MLB-complete*, and
*MLUB-complete* partially ordered sets, together with the Hoare, Smyth, universal, and existential
powerdomain subset preorders and their interactions with upper/lower cones and extremal bounds.

A partially ordered set `α` is *MUB-complete* (`PaperLib.Order.IsMUBComplete α`) if below every
upper bound of any nonempty subset `M : Set α` there lies a minimal upper bound of `M`; dually,
it is *MLB-complete* (`PaperLib.Order.IsMLBComplete α`) if above every lower bound of any nonempty
subset `M` there lies a maximal lower bound of `M`; and it is *MLUB-complete*
(`PaperLib.Order.IsMLUBComplete α`) if it is both MUB-complete and MLB-complete. Every complete
lattice, every finite poset, and every poset satisfying the ascending and descending chain
conditions (`WellFoundedGT` and `WellFoundedLT`) is MLUB-complete. Both properties are invariant
under order isomorphisms, swapped by order duality, and closed under arbitrary Cartesian products
(with coordinatewise decomposition of minimal upper bounds and maximal lower bounds).

In an MLB-complete (resp. MUB-complete) poset, the upper cone of the maximal lower bounds of any
nonempty set `M` coincides with `upperBounds (lowerBounds M)` (resp. the lower cone of the minimal
upper bounds of `M` coincides with `lowerBounds (upperBounds M)`). Combined with the Hoare (`≤₁`)
and Smyth (`≤₂`) subset preorders on `Set α` and antichain uniqueness under Hoare/Smyth
equivalence, these polarity-extremum identities yield clean order-preservation and cone-inclusion
criteria for minimal upper bounds and maximal lower bounds. Finally, all four truth-value
combinations of `(IsMUBComplete, IsMLBComplete)` are shown to be inhabited under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Order.IsMUBComplete`, `PaperLib.Order.IsMLBComplete`, `PaperLib.Order.IsMLUBComplete`:
  MUB-, MLB-, and MLUB-completeness predicates on partially ordered sets.
- `PaperLib.Order.relAll`, `PaperLib.Order.relHoare`, `PaperLib.Order.relSmyth`,
  `PaperLib.Order.relEx`, `PaperLib.Order.equivHoare`, `PaperLib.Order.equivSmyth`:
  universal, Hoare, Smyth, and existential subset relations and Hoare/Smyth equivalences.
- `PaperLib.Order.NatTwoTop`: the canonical separating poset `ℕ` adjoined with two incomparable
  maximal elements above all natural numbers.

## Main results

- `PaperLib.Order.IsMLBComplete.of_wellFoundedGT`, `PaperLib.Order.IsMUBComplete.of_wellFoundedLT`,
  `PaperLib.Order.IsMLUBComplete.of_wellFoundedGT_wellFoundedLT`,
  `PaperLib.Order.IsMLUBComplete.of_finite`, `PaperLib.Order.IsMUBComplete.of_completeLattice`,
  `PaperLib.Order.IsMLBComplete.of_completeLattice`,
  `PaperLib.Order.IsMLUBComplete.of_completeLattice`: chain, finiteness, and complete-lattice
  criteria.
- `PaperLib.Order.IsMUBComplete.dual`, `PaperLib.Order.IsMLBComplete.dual`,
  `PaperLib.Order.IsMLUBComplete.dual`, `PaperLib.Order.isMUBComplete_congr`,
  `PaperLib.Order.isMLBComplete_congr`, `PaperLib.Order.isMLUBComplete_congr`,
  `PaperLib.Order.IsMUBComplete.nonempty_minimals_upperBounds`,
  `PaperLib.Order.IsMLBComplete.nonempty_maximals_lowerBounds`: duality, order-isomorphism
  invariance, and bounded existence of extremal bounds.
- `PaperLib.Order.IsMLBComplete.upperBounds_maximals_lowerBounds`,
  `PaperLib.Order.IsMUBComplete.lowerBounds_minimals_upperBounds`,
  `PaperLib.Order.minimal_upperBounds_pi_iff`, `PaperLib.Order.maximal_lowerBounds_pi_iff`,
  `PaperLib.Order.minimals_upperBounds_pi`, `PaperLib.Order.maximals_lowerBounds_pi`,
  `PaperLib.Order.IsMUBComplete.pi`, `PaperLib.Order.IsMLBComplete.pi`,
  `PaperLib.Order.IsMLUBComplete.pi`: polarity-extremum cone identities and arbitrary Cartesian
  product closure.
- `PaperLib.Order.subset_relHoare_relSmyth`, `PaperLib.Order.relHoare_upperBounds`,
  `PaperLib.Order.relSmyth_lowerBounds`, `PaperLib.Order.isAntichain_minimals`,
  `PaperLib.Order.isAntichain_maximals`, `PaperLib.Order.eq_of_isAntichain_equivHoare`,
  `PaperLib.Order.eq_of_isAntichain_equivSmyth`,
  `PaperLib.Order.IsMUBComplete.relHoare_minimals_upperBounds`,
  `PaperLib.Order.IsMLBComplete.relHoare_of_lowerBounds_upperBounds_subset`,
  `PaperLib.Order.IsMLBComplete.relSmyth_maximals_lowerBounds`,
  `PaperLib.Order.IsMUBComplete.relSmyth_of_upperBounds_lowerBounds_subset`:
  cone monotonicity, antichain antisymmetry, and extremum comparison criteria.
- `PaperLib.Order.exists_isMLUBComplete_nontrivial`,
  `PaperLib.Order.exists_isMUBComplete_not_isMLBComplete`,
  `PaperLib.Order.exists_isMLBComplete_not_isMUBComplete`,
  `PaperLib.Order.exists_not_isMUBComplete_not_isMLBComplete`:
  nontriviality and strict independence of MUB- and MLB-completeness.

## References

- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  ISBN `3-540-10111-X`, `doi:10.1007/978-3-642-67678-9`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, ISBN `0-521-78451-4`, `doi:10.1017/cbo9780511809088`.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  ISBN `978-3-0348-0018-1`, `doi:10.1007/978-3-0348-0018-1`.
-/

public section

namespace PaperLib.Order

open Set OrderDual

/-! ### Minimal Upper-Bound and Maximal Lower-Bound Completeness -/

section MLUB

variable (α : Type*) [PartialOrder α]

/-- A partially ordered set `α` is *MUB-complete* if below every upper bound of any nonempty
subset `M : Set α` there lies a minimal upper bound of `M`. -/
@[expose] def IsMUBComplete : Prop :=
  ∀ (M : Set α), M.Nonempty → ∀ x ∈ upperBounds M,
    ∃ y ∈ {z | Minimal (· ∈ upperBounds M) z}, y ≤ x

/-- A partially ordered set `α` is *MLB-complete* if above every lower bound of any nonempty
subset `M : Set α` there lies a maximal lower bound of `M`. -/
@[expose] def IsMLBComplete : Prop :=
  ∀ (M : Set α), M.Nonempty → ∀ x ∈ lowerBounds M,
    ∃ y ∈ {z | Maximal (· ∈ lowerBounds M) z}, x ≤ y

/-- A partially ordered set `α` is *MLUB-complete* if it is both MUB-complete and
MLB-complete. -/
@[expose] def IsMLUBComplete : Prop :=
  IsMUBComplete α ∧ IsMLBComplete α

variable {α}

/-- Definitional unfolding of `PaperLib.Order.IsMUBComplete`. -/
lemma isMUBComplete_def :
    IsMUBComplete α = ∀ (M : Set α), M.Nonempty → ∀ x ∈ upperBounds M,
      ∃ y ∈ {z | Minimal (· ∈ upperBounds M) z}, y ≤ x := rfl

/-- Logical characterization of `PaperLib.Order.IsMUBComplete`. -/
lemma isMUBComplete_iff :
    IsMUBComplete α ↔ ∀ (M : Set α), M.Nonempty → ∀ x ∈ upperBounds M,
      ∃ y ∈ {z | Minimal (· ∈ upperBounds M) z}, y ≤ x := Iff.rfl

/-- Definitional unfolding of `PaperLib.Order.IsMLBComplete`. -/
lemma isMLBComplete_def :
    IsMLBComplete α = ∀ (M : Set α), M.Nonempty → ∀ x ∈ lowerBounds M,
      ∃ y ∈ {z | Maximal (· ∈ lowerBounds M) z}, x ≤ y := rfl

/-- Logical characterization of `PaperLib.Order.IsMLBComplete`. -/
lemma isMLBComplete_iff :
    IsMLBComplete α ↔ ∀ (M : Set α), M.Nonempty → ∀ x ∈ lowerBounds M,
      ∃ y ∈ {z | Maximal (· ∈ lowerBounds M) z}, x ≤ y := Iff.rfl

/-- Definitional unfolding of `PaperLib.Order.IsMLUBComplete`. -/
lemma isMLUBComplete_def :
    IsMLUBComplete α = (IsMUBComplete α ∧ IsMLBComplete α) := rfl

/-- Logical characterization of `PaperLib.Order.IsMLUBComplete`. -/
@[grind =]
lemma isMLUBComplete_iff :
    IsMLUBComplete α ↔ IsMUBComplete α ∧ IsMLBComplete α := Iff.rfl

/-- Every poset satisfying the ascending chain condition (`WellFoundedGT α`) is MLB-complete. -/
theorem IsMLBComplete.of_wellFoundedGT [WellFoundedGT α] : IsMLBComplete α := by
  intro M _ x hx
  obtain ⟨y, hxy, hy⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ lowerBounds M) x hx
  exact ⟨y, hy, hxy⟩

/-- Every poset satisfying the descending chain condition (`WellFoundedLT α`) is MUB-complete. -/
theorem IsMUBComplete.of_wellFoundedLT [WellFoundedLT α] : IsMUBComplete α := by
  intro M _ x hx
  obtain ⟨y, hyx, hy⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ upperBounds M) x hx
  exact ⟨y, hy, hyx⟩

/-- Every poset satisfying both ACC and DCC is MLUB-complete. -/
theorem IsMLUBComplete.of_wellFoundedGT_wellFoundedLT [WellFoundedGT α] [WellFoundedLT α] :
    IsMLUBComplete α :=
  ⟨IsMUBComplete.of_wellFoundedLT, IsMLBComplete.of_wellFoundedGT⟩

/-- Every finite partially ordered set is MLUB-complete. -/
theorem IsMLUBComplete.of_finite [Finite α] : IsMLUBComplete α :=
  IsMLUBComplete.of_wellFoundedGT_wellFoundedLT

/-- Every complete lattice is MUB-complete. -/
theorem IsMUBComplete.of_completeLattice {L : Type*} [CompleteLattice L] : IsMUBComplete L := by
  intro M _ x hx
  exact ⟨sSup M, ⟨(isLUB_sSup M).1, fun y hy _ ↦ sSup_le hy⟩, sSup_le hx⟩

/-- Every complete lattice is MLB-complete. -/
theorem IsMLBComplete.of_completeLattice {L : Type*} [CompleteLattice L] : IsMLBComplete L := by
  intro M _ x hx
  exact ⟨sInf M, ⟨(isGLB_sInf M).1, fun y hy _ ↦ le_sInf hy⟩, le_sInf hx⟩

/-- Every complete lattice is MLUB-complete. -/
theorem IsMLUBComplete.of_completeLattice {L : Type*} [CompleteLattice L] : IsMLUBComplete L :=
  ⟨IsMUBComplete.of_completeLattice, IsMLBComplete.of_completeLattice⟩

/-- Order duality sends MUB-completeness to MLB-completeness. -/
theorem IsMUBComplete.dual (h : IsMUBComplete α) : IsMLBComplete αᵒᵈ := by
  intro M hM x hx
  obtain ⟨y, hy, hyx⟩ := h (ofDual ⁻¹' M) hM (ofDual x) hx
  exact ⟨toDual y, hy, hyx⟩

/-- Order duality sends MLB-completeness to MUB-completeness. -/
theorem IsMLBComplete.dual (h : IsMLBComplete α) : IsMUBComplete αᵒᵈ := by
  intro M hM x hx
  obtain ⟨y, hy, hxy⟩ := h (ofDual ⁻¹' M) hM (ofDual x) hx
  exact ⟨toDual y, hy, hxy⟩

/-- The order dual of an MLUB-complete poset is MLUB-complete. -/
theorem IsMLUBComplete.dual (h : IsMLUBComplete α) : IsMLUBComplete αᵒᵈ :=
  ⟨h.2.dual, h.1.dual⟩

/-- MUB-completeness transfers forward along an order isomorphism. -/
theorem IsMUBComplete.of_orderIso {β : Type*} [PartialOrder β]
    (e : α ≃o β) (h : IsMUBComplete α) : IsMUBComplete β := by
  intro M hM x hx
  have hx' : e.symm x ∈ upperBounds (e.symm '' M) := by
    rintro _ ⟨m, hm, rfl⟩
    exact e.symm.monotone (hx hm)
  obtain ⟨y, hy, hyx⟩ := h (e.symm '' M) (hM.image _) (e.symm x) hx'
  refine ⟨e y, ⟨?_, fun z hz hzy ↦ ?_⟩, ?_⟩
  · intro m hm
    have h1 : e.symm m ≤ y := hy.1 (mem_image_of_mem _ hm)
    simpa using e.monotone h1
  · have hz' : e.symm z ∈ upperBounds (e.symm '' M) := by
      rintro _ ⟨m, hm, rfl⟩
      exact e.symm.monotone (hz hm)
    have hle : y ≤ e.symm z := hy.2 hz' (by simpa using e.symm.monotone hzy)
    simpa using e.monotone hle
  · simpa using e.monotone hyx

/-- MLB-completeness transfers forward along an order isomorphism. -/
theorem IsMLBComplete.of_orderIso {β : Type*} [PartialOrder β]
    (e : α ≃o β) (h : IsMLBComplete α) : IsMLBComplete β := by
  intro M hM x hx
  have hx' : e.symm x ∈ lowerBounds (e.symm '' M) := by
    rintro _ ⟨m, hm, rfl⟩
    exact e.symm.monotone (hx hm)
  obtain ⟨y, hy, hxy⟩ := h (e.symm '' M) (hM.image _) (e.symm x) hx'
  refine ⟨e y, ⟨?_, fun z hz hyz ↦ ?_⟩, ?_⟩
  · intro m hm
    have h1 : y ≤ e.symm m := hy.1 (mem_image_of_mem _ hm)
    simpa using e.monotone h1
  · have hz' : e.symm z ∈ lowerBounds (e.symm '' M) := by
      rintro _ ⟨m, hm, rfl⟩
      exact e.symm.monotone (hz hm)
    have hle : e.symm z ≤ y := hy.2 hz' (by simpa using e.symm.monotone hyz)
    simpa using e.monotone hle
  · simpa using e.monotone hxy

/-- MLUB-completeness transfers forward along an order isomorphism. -/
theorem IsMLUBComplete.of_orderIso {β : Type*} [PartialOrder β]
    (e : α ≃o β) (h : IsMLUBComplete α) : IsMLUBComplete β :=
  ⟨h.1.of_orderIso e, h.2.of_orderIso e⟩

/-- Order-isomorphic posets have equivalent MUB-completeness. -/
theorem isMUBComplete_congr {β : Type*} [PartialOrder β] (e : α ≃o β) :
    IsMUBComplete α ↔ IsMUBComplete β :=
  ⟨IsMUBComplete.of_orderIso e, IsMUBComplete.of_orderIso e.symm⟩

/-- Order-isomorphic posets have equivalent MLB-completeness. -/
theorem isMLBComplete_congr {β : Type*} [PartialOrder β] (e : α ≃o β) :
    IsMLBComplete α ↔ IsMLBComplete β :=
  ⟨IsMLBComplete.of_orderIso e, IsMLBComplete.of_orderIso e.symm⟩

/-- Order-isomorphic posets have equivalent MLUB-completeness. -/
theorem isMLUBComplete_congr {β : Type*} [PartialOrder β] (e : α ≃o β) :
    IsMLUBComplete α ↔ IsMLUBComplete β :=
  ⟨IsMLUBComplete.of_orderIso e, IsMLUBComplete.of_orderIso e.symm⟩

/-- In a bounded MUB-complete poset, every subset `S` has at least one minimal upper bound. -/
theorem IsMUBComplete.nonempty_minimals_upperBounds [BoundedOrder α]
    (hA : IsMUBComplete α) (S : Set α) :
    {y | Minimal (· ∈ upperBounds S) y}.Nonempty := by
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy, _⟩ := hA S hS ⊤ (fun _ _ ↦ le_top)
    exact ⟨y, hy⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨⊥, ?_⟩
    rw [upperBounds_empty]
    exact ⟨Set.mem_univ ⊥, fun _ _ _ ↦ bot_le⟩

/-- In a bounded MLB-complete poset, every subset `S` has at least one maximal lower bound. -/
theorem IsMLBComplete.nonempty_maximals_lowerBounds [BoundedOrder α]
    (hA : IsMLBComplete α) (S : Set α) :
    {y | Maximal (· ∈ lowerBounds S) y}.Nonempty := by
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy, _⟩ := hA S hS ⊥ (fun _ _ ↦ bot_le)
    exact ⟨y, hy⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨⊤, ?_⟩
    rw [lowerBounds_empty]
    exact ⟨Set.mem_univ ⊤, fun _ _ _ ↦ le_top⟩

end MLUB

/-! ### Polarity-Extremum Identities and Arbitrary Cartesian Products -/

section PolarityAndProducts

variable {α : Type*} [PartialOrder α]

/-- In an MLB-complete poset, the upper bounds of the maximal lower bounds of a nonempty set `M`
coincide with `upperBounds (lowerBounds M)`. -/
theorem IsMLBComplete.upperBounds_maximals_lowerBounds (hA : IsMLBComplete α)
    {M : Set α} (hM : M.Nonempty) :
    upperBounds {y | Maximal (· ∈ lowerBounds M) y} = upperBounds (lowerBounds M) := by
  refine Set.Subset.antisymm (fun x hx z hz ↦ ?_)
    (upperBounds_mono_set (setOfPred_maximal_subset _))
  obtain ⟨y₀, hy₀, hzy₀⟩ := hA M hM z hz
  exact hzy₀.trans (hx hy₀)

/-- In an MUB-complete poset, the lower bounds of the minimal upper bounds of a nonempty set `M`
coincide with `lowerBounds (upperBounds M)`. -/
theorem IsMUBComplete.lowerBounds_minimals_upperBounds (hA : IsMUBComplete α)
    {M : Set α} (hM : M.Nonempty) :
    lowerBounds {y | Minimal (· ∈ upperBounds M) y} = lowerBounds (upperBounds M) := by
  refine Set.Subset.antisymm (fun x hx z hz ↦ ?_)
    (lowerBounds_mono_set (setOfPred_minimal_subset _))
  obtain ⟨y₀, hy₀, hy₀z⟩ := hA M hM z hz
  exact (hx hy₀).trans hy₀z

/-- In an MLUB-complete poset, the upper bounds of the maximal lower bounds of a nonempty set `M`
coincide with `upperBounds (lowerBounds M)`. -/
theorem IsMLUBComplete.upperBounds_maximals_lowerBounds (hA : IsMLUBComplete α)
    {M : Set α} (hM : M.Nonempty) :
    upperBounds {y | Maximal (· ∈ lowerBounds M) y} = upperBounds (lowerBounds M) :=
  hA.2.upperBounds_maximals_lowerBounds hM

/-- In an MLUB-complete poset, the lower bounds of the minimal upper bounds of a nonempty set `M`
coincide with `lowerBounds (upperBounds M)`. -/
theorem IsMLUBComplete.lowerBounds_minimals_upperBounds (hA : IsMLUBComplete α)
    {M : Set α} (hM : M.Nonempty) :
    lowerBounds {y | Minimal (· ∈ upperBounds M) y} = lowerBounds (upperBounds M) :=
  hA.1.lowerBounds_minimals_upperBounds hM

/-- In a Cartesian product of posets, `q` is a minimal upper bound of `M` if and only if each
coordinate `q i` is a minimal upper bound of `{m i | m ∈ M}`. -/
theorem minimal_upperBounds_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (M : Set (∀ i, A i)) (q : ∀ i, A i) :
    Minimal (· ∈ upperBounds M) q ↔
      ∀ i, Minimal (· ∈ upperBounds ((fun m : ∀ i, A i ↦ m i) '' M)) (q i) := by
  classical
  refine ⟨fun hq i ↦ ⟨?_, fun y hy hyq ↦ ?_⟩, fun hq ↦ ⟨fun m hm i ↦ (hq i).1 ⟨m, hm, rfl⟩, ?_⟩⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact hq.1 hm i
  · let q' : ∀ j, A j := Function.update q i y
    have hq'_ub : q' ∈ upperBounds M := by
      intro m hm j
      by_cases hji : j = i
      · subst hji
        simpa [q'] using hy ⟨m, hm, rfl⟩
      · simp only [q', Function.update_of_ne hji]
        exact hq.1 hm j
    have hq'_le : q' ≤ q := by
      intro j
      by_cases hji : j = i
      · subst hji
        simpa [q'] using hyq
      · simp [q', hji]
    have hle := hq.2 hq'_ub hq'_le i
    simpa [q'] using hle
  · intro r hr hrq i
    exact (hq i).2 (by rintro _ ⟨m, hm, rfl⟩; exact hr hm i) (hrq i)

/-- In a Cartesian product of posets, `q` is a maximal lower bound of `M` if and only if each
coordinate `q i` is a maximal lower bound of `{m i | m ∈ M}`. -/
theorem maximal_lowerBounds_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (M : Set (∀ i, A i)) (q : ∀ i, A i) :
    Maximal (· ∈ lowerBounds M) q ↔
      ∀ i, Maximal (· ∈ lowerBounds ((fun m : ∀ i, A i ↦ m i) '' M)) (q i) := by
  classical
  refine ⟨fun hq i ↦ ⟨?_, fun y hy hqy ↦ ?_⟩, fun hq ↦ ⟨fun m hm i ↦ (hq i).1 ⟨m, hm, rfl⟩, ?_⟩⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact hq.1 hm i
  · let q' : ∀ j, A j := Function.update q i y
    have hq'_lb : q' ∈ lowerBounds M := by
      intro m hm j
      by_cases hji : j = i
      · subst hji
        simpa [q'] using hy ⟨m, hm, rfl⟩
      · simp only [q', Function.update_of_ne hji]
        exact hq.1 hm j
    have hq_le : q ≤ q' := by
      intro j
      by_cases hji : j = i
      · subst hji
        simpa [q'] using hqy
      · simp [q', hji]
    have hle := hq.2 hq'_lb hq_le i
    simpa [q'] using hle
  · intro r hr hqr i
    exact (hq i).2 (by rintro _ ⟨m, hm, rfl⟩; exact hr hm i) (hqr i)

/-- The Cartesian product of a family of MUB-complete posets is MUB-complete. -/
theorem IsMUBComplete.pi {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (hA : ∀ i, IsMUBComplete (A i)) : IsMUBComplete (∀ i, A i) := by
  intro M hM x hx
  have hcoord : ∀ i, ∃ qᵢ ∈ {z | Minimal (· ∈ upperBounds ((fun m : ∀ i, A i ↦ m i) '' M)) z},
      qᵢ ≤ x i := fun i ↦
    hA i _ (hM.image _) (x i) (by rintro _ ⟨m, hm, rfl⟩; exact hx hm i)
  choose q hq hqx using hcoord
  exact ⟨q, (minimal_upperBounds_pi_iff M q).mpr hq, hqx⟩

/-- The Cartesian product of a family of MLB-complete posets is MLB-complete. -/
theorem IsMLBComplete.pi {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (hA : ∀ i, IsMLBComplete (A i)) : IsMLBComplete (∀ i, A i) := by
  intro M hM x hx
  have hcoord : ∀ i, ∃ qᵢ ∈ {z | Maximal (· ∈ lowerBounds ((fun m : ∀ i, A i ↦ m i) '' M)) z},
      x i ≤ qᵢ := fun i ↦
    hA i _ (hM.image _) (x i) (by rintro _ ⟨m, hm, rfl⟩; exact hx hm i)
  choose q hq hxq using hcoord
  exact ⟨q, (maximal_lowerBounds_pi_iff M q).mpr hq, hxq⟩

/-- The Cartesian product of a family of MLUB-complete posets is MLUB-complete. -/
theorem IsMLUBComplete.pi {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (hA : ∀ i, IsMLUBComplete (A i)) : IsMLUBComplete (∀ i, A i) :=
  ⟨IsMUBComplete.pi fun i ↦ (hA i).1, IsMLBComplete.pi fun i ↦ (hA i).2⟩

/-- Minimal upper bounds of a subset `M` in a product of posets decompose as the Cartesian product
of coordinatewise minimal upper bounds. -/
theorem minimals_upperBounds_pi {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (M : Set (∀ i, A i)) :
    {q | Minimal (· ∈ upperBounds M) q} =
      Set.univ.pi fun i ↦ {z | Minimal (· ∈ upperBounds ((fun m : ∀ i, A i ↦ m i) '' M)) z} := by
  ext q
  simp [minimal_upperBounds_pi_iff]

/-- Maximal lower bounds of a subset `M` in a product of posets decompose as the Cartesian product
of coordinatewise maximal lower bounds. -/
theorem maximals_lowerBounds_pi {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (M : Set (∀ i, A i)) :
    {q | Maximal (· ∈ lowerBounds M) q} =
      Set.univ.pi fun i ↦ {z | Maximal (· ∈ lowerBounds ((fun m : ∀ i, A i ↦ m i) '' M)) z} := by
  ext q
  simp [maximal_lowerBounds_pi_iff]

end PolarityAndProducts

/-! ### Powerdomain Subset Preorders and Antichain Uniqueness -/

section SubsetPreorders

variable {α : Type*} [Preorder α]

/-- Universal subset relation $X \le Y$: every element of `X` is below every element of `Y`. -/
@[expose] def relAll (X Y : Set α) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, x ≤ y

/-- Hoare (lower) subset preorder $X \le_1 Y$: every element of `X` is below some element
of `Y`. -/
@[expose] def relHoare (X Y : Set α) : Prop :=
  ∀ x ∈ X, ∃ y ∈ Y, x ≤ y

/-- Smyth (upper) subset preorder $X \le_2 Y$: every element of `Y` is above some element
of `X`. -/
@[expose] def relSmyth (X Y : Set α) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, x ≤ y

/-- Existential subset relation $X \sqsubseteq Y$: some element of `X` is below some element
of `Y`. -/
@[expose] def relEx (X Y : Set α) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, x ≤ y

/-- Hoare subset equivalence $X \approx_1 Y$: $X \le_1 Y$ and $Y \le_1 X$. -/
@[expose] def equivHoare (X Y : Set α) : Prop :=
  relHoare X Y ∧ relHoare Y X

/-- Smyth subset equivalence $X \approx_2 Y$: $X \le_2 Y$ and $Y \le_2 X$. -/
@[expose] def equivSmyth (X Y : Set α) : Prop :=
  relSmyth X Y ∧ relSmyth Y X

/-- Definitional unfolding of `PaperLib.Order.relAll`. -/
lemma relAll_def {X Y : Set α} : relAll X Y = ∀ x ∈ X, ∀ y ∈ Y, x ≤ y := rfl

/-- Characterization of `PaperLib.Order.relAll`. -/
lemma relAll_iff {X Y : Set α} : relAll X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, x ≤ y := Iff.rfl

/-- Definitional unfolding of `PaperLib.Order.relHoare`. -/
lemma relHoare_def {X Y : Set α} : relHoare X Y = ∀ x ∈ X, ∃ y ∈ Y, x ≤ y := rfl

/-- Characterization of `PaperLib.Order.relHoare`. -/
lemma relHoare_iff {X Y : Set α} : relHoare X Y ↔ ∀ x ∈ X, ∃ y ∈ Y, x ≤ y := Iff.rfl

/-- Definitional unfolding of `PaperLib.Order.relSmyth`. -/
lemma relSmyth_def {X Y : Set α} : relSmyth X Y = ∀ y ∈ Y, ∃ x ∈ X, x ≤ y := rfl

/-- Characterization of `PaperLib.Order.relSmyth`. -/
lemma relSmyth_iff {X Y : Set α} : relSmyth X Y ↔ ∀ y ∈ Y, ∃ x ∈ X, x ≤ y := Iff.rfl

/-- Definitional unfolding of `PaperLib.Order.relEx`. -/
lemma relEx_def {X Y : Set α} : relEx X Y = ∃ x ∈ X, ∃ y ∈ Y, x ≤ y := rfl

/-- Characterization of `PaperLib.Order.relEx`. -/
lemma relEx_iff {X Y : Set α} : relEx X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ≤ y := Iff.rfl

/-- Definitional unfolding of `PaperLib.Order.equivHoare`. -/
lemma equivHoare_def {X Y : Set α} : equivHoare X Y = (relHoare X Y ∧ relHoare Y X) := rfl

/-- Characterization of `PaperLib.Order.equivHoare`. -/
@[grind =]
lemma equivHoare_iff {X Y : Set α} : equivHoare X Y ↔ relHoare X Y ∧ relHoare Y X := Iff.rfl

/-- Definitional unfolding of `PaperLib.Order.equivSmyth`. -/
lemma equivSmyth_def {X Y : Set α} : equivSmyth X Y = (relSmyth X Y ∧ relSmyth Y X) := rfl

/-- Characterization of `PaperLib.Order.equivSmyth`. -/
@[grind =]
lemma equivSmyth_iff {X Y : Set α} : equivSmyth X Y ↔ relSmyth X Y ∧ relSmyth Y X := Iff.rfl

/-- Reflexivity of `PaperLib.Order.relHoare`. -/
lemma relHoare_refl (X : Set α) : relHoare X X := fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Transitivity of `PaperLib.Order.relHoare`. -/
lemma relHoare_trans {X Y Z : Set α} (hXY : relHoare X Y) (hYZ : relHoare Y Z) :
    relHoare X Z := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hXY x hx
  obtain ⟨z, hz, hyz⟩ := hYZ y hy
  exact ⟨z, hz, hxy.trans hyz⟩

/-- Reflexivity of `PaperLib.Order.relSmyth`. -/
lemma relSmyth_refl (X : Set α) : relSmyth X X := fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Transitivity of `PaperLib.Order.relSmyth`. -/
lemma relSmyth_trans {X Y Z : Set α} (hXY : relSmyth X Y) (hYZ : relSmyth Y Z) :
    relSmyth X Z := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := hYZ z hz
  obtain ⟨x, hx, hxy⟩ := hXY y hy
  exact ⟨x, hx, hxy.trans hyz⟩

/-- Reflexivity of `PaperLib.Order.equivHoare`. -/
lemma equivHoare_refl (X : Set α) : equivHoare X X := ⟨relHoare_refl X, relHoare_refl X⟩

/-- Symmetry of `PaperLib.Order.equivHoare`. -/
lemma equivHoare_symm {X Y : Set α} (h : equivHoare X Y) : equivHoare Y X := ⟨h.2, h.1⟩

/-- Transitivity of `PaperLib.Order.equivHoare`. -/
lemma equivHoare_trans {X Y Z : Set α} (hXY : equivHoare X Y) (hYZ : equivHoare Y Z) :
    equivHoare X Z :=
  ⟨relHoare_trans hXY.1 hYZ.1, relHoare_trans hYZ.2 hXY.2⟩

/-- Reflexivity of `PaperLib.Order.equivSmyth`. -/
lemma equivSmyth_refl (X : Set α) : equivSmyth X X := ⟨relSmyth_refl X, relSmyth_refl X⟩

/-- Symmetry of `PaperLib.Order.equivSmyth`. -/
lemma equivSmyth_symm {X Y : Set α} (h : equivSmyth X Y) : equivSmyth Y X := ⟨h.2, h.1⟩

/-- Transitivity of `PaperLib.Order.equivSmyth`. -/
lemma equivSmyth_trans {X Y Z : Set α} (hXY : equivSmyth X Y) (hYZ : equivSmyth Y Z) :
    equivSmyth X Z :=
  ⟨relSmyth_trans hXY.1 hYZ.1, relSmyth_trans hYZ.2 hXY.2⟩

/-- `relAll X Y` implies `relHoare X Y` whenever `Y` is nonempty. -/
lemma relAll.to_relHoare {X Y : Set α} (h : relAll X Y) (hY : Y.Nonempty) : relHoare X Y := by
  intro x hx
  obtain ⟨y, hy⟩ := hY
  exact ⟨y, hy, h x hx y hy⟩

/-- `relAll X Y` implies `relSmyth X Y` whenever `X` is nonempty. -/
lemma relAll.to_relSmyth {X Y : Set α} (h : relAll X Y) (hX : X.Nonempty) : relSmyth X Y := by
  intro y hy
  obtain ⟨x, hx⟩ := hX
  exact ⟨x, hx, h x hx y hy⟩

/-- Inclusion `X ⊆ Y` implies both `relHoare X Y` and `relSmyth Y X`. -/
theorem subset_relHoare_relSmyth {X Y : Set α} (h : X ⊆ Y) :
    relHoare X Y ∧ relSmyth Y X :=
  ⟨fun x hx ↦ ⟨x, h hx, le_rfl⟩, fun x hx ↦ ⟨x, h hx, le_rfl⟩⟩

/-- `relHoare X Y` implies `upperBounds Y ⊆ upperBounds X` and
`lowerBounds (upperBounds X) ⊆ lowerBounds (upperBounds Y)`. -/
theorem relHoare_upperBounds {X Y : Set α} (h : relHoare X Y) :
    upperBounds Y ⊆ upperBounds X ∧
      lowerBounds (upperBounds X) ⊆ lowerBounds (upperBounds Y) := by
  have hU : upperBounds Y ⊆ upperBounds X := by
    intro u hu x hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact hxy.trans (hu hy)
  exact ⟨hU, lowerBounds_mono_set hU⟩

/-- `relSmyth X Y` implies `lowerBounds X ⊆ lowerBounds Y` and
`upperBounds (lowerBounds Y) ⊆ upperBounds (lowerBounds X)`. -/
theorem relSmyth_lowerBounds {X Y : Set α} (h : relSmyth X Y) :
    lowerBounds X ⊆ lowerBounds Y ∧
      upperBounds (lowerBounds Y) ⊆ upperBounds (lowerBounds X) := by
  have hL : lowerBounds X ⊆ lowerBounds Y := by
    intro l hl y hy
    obtain ⟨x, hx, hxy⟩ := h y hy
    exact (hl hx).trans hxy
  exact ⟨hL, upperBounds_mono_set hL⟩

/-- Two antichains in a partial order related by `PaperLib.Order.equivHoare` are equal. -/
theorem eq_of_isAntichain_equivHoare {β : Type*} [PartialOrder β] {X Y : Set β}
    (hX : IsAntichain (· ≤ ·) X) (hY : IsAntichain (· ≤ ·) Y) (h : equivHoare X Y) :
    X = Y := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := h.1 x hx
    obtain ⟨x', hx', hyx'⟩ := h.2 y hy
    have hxx' : x = x' := hX.eq hx hx' (hxy.trans hyx')
    subst hxx'
    exact le_antisymm hxy hyx' ▸ hy
  · obtain ⟨y, hy, hxy⟩ := h.2 x hx
    obtain ⟨x', hx', hyx'⟩ := h.1 y hy
    have hxx' : x = x' := hY.eq hx hx' (hxy.trans hyx')
    subst hxx'
    exact le_antisymm hxy hyx' ▸ hy

/-- Two antichains in a partial order related by `PaperLib.Order.equivSmyth` are equal. -/
theorem eq_of_isAntichain_equivSmyth {β : Type*} [PartialOrder β] {X Y : Set β}
    (hX : IsAntichain (· ≤ ·) X) (hY : IsAntichain (· ≤ ·) Y) (h : equivSmyth X Y) :
    X = Y := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := h.2 x hx
    obtain ⟨x', hx', hx'y⟩ := h.1 y hy
    have hx'x : x' = x := hX.eq hx' hx (hx'y.trans hyx)
    subst hx'x
    exact le_antisymm hyx hx'y ▸ hy
  · obtain ⟨y, hy, hyx⟩ := h.1 x hx
    obtain ⟨x', hx', hx'y⟩ := h.2 y hy
    have hx'x : x' = x := hY.eq hx' hx (hx'y.trans hyx)
    subst hx'x
    exact le_antisymm hyx hx'y ▸ hy

/-- Minimal elements of any subset of a partial order form an antichain. -/
lemma isAntichain_minimals {β : Type*} [PartialOrder β] (S : Set β) :
    IsAntichain (· ≤ ·) {y | Minimal (· ∈ S) y} := by
  intro x hx y hy hne hxy
  exact hne (hy.eq_of_ge hx.1 hxy).symm

/-- Maximal elements of any subset of a partial order form an antichain. -/
lemma isAntichain_maximals {β : Type*} [PartialOrder β] (S : Set β) :
    IsAntichain (· ≤ ·) {y | Maximal (· ∈ S) y} := by
  intro x hx y hy hne hxy
  exact hne (hx.eq_of_le hy.1 hxy)

end SubsetPreorders

/-! ### Extremum Monotonicity in MUB- and MLB-Complete Posets -/

section ExtremumPreorders

variable {α : Type*} [PartialOrder α]

/-- In an MUB-complete poset, `relHoare X Y` with `X` nonempty implies `relSmyth` on the
minimal upper bounds of `X` and `Y`. -/
theorem IsMUBComplete.relHoare_minimals_upperBounds (hA : IsMUBComplete α)
    {X Y : Set α} (hX : X.Nonempty) (hXY : relHoare X Y) :
    relSmyth {y | Minimal (· ∈ upperBounds X) y} {y | Minimal (· ∈ upperBounds Y) y} := by
  intro y hy
  have hyX : y ∈ upperBounds X := (relHoare_upperBounds hXY).1 hy.1
  obtain ⟨x, hx, hxy⟩ := hA X hX y hyX
  exact ⟨x, hx, hxy⟩

/-- In an MLB-complete poset with a top element, if
`lowerBounds (upperBounds X) ⊆ lowerBounds (upperBounds Y)` and `X`, `Y` are the maximal
elements of their respective closures, then `relHoare X Y`. -/
theorem IsMLBComplete.relHoare_of_lowerBounds_upperBounds_subset [OrderTop α]
    (hA : IsMLBComplete α) {X Y : Set α}
    (hLU : lowerBounds (upperBounds X) ⊆ lowerBounds (upperBounds Y))
    (hX : X = {z | Maximal (· ∈ lowerBounds (upperBounds X)) z})
    (hY : Y = {z | Maximal (· ∈ lowerBounds (upperBounds Y)) z}) :
    relHoare X Y := by
  intro x hx
  have hx' : x ∈ lowerBounds (upperBounds Y) := hLU (hX ▸ hx).1
  obtain ⟨y, hy, hxy⟩ := hA (upperBounds Y) ⟨⊤, fun _ _ ↦ le_top⟩ x hx'
  exact ⟨y, hY ▸ hy, hxy⟩

/-- In an MLB-complete poset, `relSmyth X Y` with `Y` nonempty implies `relHoare` on the
maximal lower bounds of `X` and `Y`. -/
theorem IsMLBComplete.relSmyth_maximals_lowerBounds (hA : IsMLBComplete α)
    {X Y : Set α} (hY : Y.Nonempty) (hXY : relSmyth X Y) :
    relHoare {y | Maximal (· ∈ lowerBounds X) y} {y | Maximal (· ∈ lowerBounds Y) y} := by
  intro x hx
  have hxY : x ∈ lowerBounds Y := (relSmyth_lowerBounds hXY).1 hx.1
  obtain ⟨y, hy, hxy⟩ := hA Y hY x hxY
  exact ⟨y, hy, hxy⟩

/-- In an MUB-complete poset with a bottom element, if
`upperBounds (lowerBounds Y) ⊆ upperBounds (lowerBounds X)` and `Y`, `X` are the minimal
elements of their respective closures, then `relSmyth X Y`. -/
theorem IsMUBComplete.relSmyth_of_upperBounds_lowerBounds_subset [OrderBot α]
    (hA : IsMUBComplete α) {X Y : Set α}
    (hUL : upperBounds (lowerBounds Y) ⊆ upperBounds (lowerBounds X))
    (hY : Y = {z | Minimal (· ∈ upperBounds (lowerBounds Y)) z})
    (hX : X = {z | Minimal (· ∈ upperBounds (lowerBounds X)) z}) :
    relSmyth X Y := by
  intro y hy
  have hy' : y ∈ upperBounds (lowerBounds X) := hUL (hY ▸ hy).1
  obtain ⟨x, hx, hxy⟩ := hA (lowerBounds X) ⟨⊥, fun _ _ ↦ bot_le⟩ y hy'
  exact ⟨x, hX ▸ hx, hxy⟩

/-- In an MLUB-complete poset, `relHoare X Y` with `X` nonempty implies `relSmyth` on the
minimal upper bounds of `X` and `Y`. -/
theorem IsMLUBComplete.relHoare_minimals_upperBounds (hA : IsMLUBComplete α)
    {X Y : Set α} (hX : X.Nonempty) (hXY : relHoare X Y) :
    relSmyth {y | Minimal (· ∈ upperBounds X) y} {y | Minimal (· ∈ upperBounds Y) y} :=
  hA.1.relHoare_minimals_upperBounds hX hXY

/-- In an MLUB-complete poset with a top element,
`lowerBounds (upperBounds X) ⊆ lowerBounds (upperBounds Y)` with extremal representations yields
`relHoare X Y`. -/
theorem IsMLUBComplete.relHoare_of_lowerBounds_upperBounds_subset [OrderTop α]
    (hA : IsMLUBComplete α) {X Y : Set α}
    (hLU : lowerBounds (upperBounds X) ⊆ lowerBounds (upperBounds Y))
    (hX : X = {z | Maximal (· ∈ lowerBounds (upperBounds X)) z})
    (hY : Y = {z | Maximal (· ∈ lowerBounds (upperBounds Y)) z}) :
    relHoare X Y :=
  hA.2.relHoare_of_lowerBounds_upperBounds_subset hLU hX hY

/-- In an MLUB-complete poset, `relSmyth X Y` with `Y` nonempty implies `relHoare` on the
maximal lower bounds of `X` and `Y`. -/
theorem IsMLUBComplete.relSmyth_maximals_lowerBounds (hA : IsMLUBComplete α)
    {X Y : Set α} (hY : Y.Nonempty) (hXY : relSmyth X Y) :
    relHoare {y | Maximal (· ∈ lowerBounds X) y} {y | Maximal (· ∈ lowerBounds Y) y} :=
  hA.2.relSmyth_maximals_lowerBounds hY hXY

/-- In an MLUB-complete poset with a bottom element,
`upperBounds (lowerBounds Y) ⊆ upperBounds (lowerBounds X)` with extremal representations yields
`relSmyth X Y`. -/
theorem IsMLUBComplete.relSmyth_of_upperBounds_lowerBounds_subset [OrderBot α]
    (hA : IsMLUBComplete α) {X Y : Set α}
    (hUL : upperBounds (lowerBounds Y) ⊆ upperBounds (lowerBounds X))
    (hY : Y = {z | Minimal (· ∈ upperBounds (lowerBounds Y)) z})
    (hX : X = {z | Minimal (· ∈ upperBounds (lowerBounds X)) z}) :
    relSmyth X Y :=
  hA.1.relSmyth_of_upperBounds_lowerBounds_subset hUL hY hX

end ExtremumPreorders

/-! ### Nontriviality and Independence Witnesses -/

section Witnesses

/-- The canonical separating poset `ℕ` adjoined with two incomparable maximal elements above all
natural numbers: it satisfies the descending chain condition (hence is MUB-complete) but fails to
be MLB-complete because the lower cone of its two top elements is the infinite ascending chain
`ℕ`. -/
inductive NatTwoTop : Type
  /-- A natural number in the ascending chain below the two maximal elements. -/
  | nat : ℕ → NatTwoTop
  /-- One of the two incomparable maximal elements above all natural numbers. -/
  | top : Bool → NatTwoTop
  deriving DecidableEq

namespace NatTwoTop

/-- Order relation on `PaperLib.Order.NatTwoTop`: natural numbers are ordered normally below both
maximal elements, while the two maximal elements are incomparable. -/
@[expose] def le : NatTwoTop → NatTwoTop → Prop
  | .nat m, .nat n => m ≤ n
  | .nat _, .top _ => True
  | .top _, .nat _ => False
  | .top b₁, .top b₂ => b₁ = b₂

instance instPartialOrder : PartialOrder NatTwoTop where
  le := le
  le_refl x := by
    cases x with
    | nat m => exact Nat.le_refl m
    | top b => rfl
  le_trans x y z hxy hyz := by
    cases x with
    | nat m =>
      cases y with
      | nat n =>
        cases z with
        | nat k => exact Nat.le_trans hxy hyz
        | top _ => trivial
      | top _ =>
        cases z with
        | nat _ => exact False.elim hyz
        | top _ => trivial
    | top b₁ =>
      cases y with
      | nat _ => exact False.elim hxy
      | top b₂ =>
        cases z with
        | nat _ => exact False.elim hyz
        | top b₃ => exact hxy.trans hyz
  le_antisymm x y hxy hyx := by
    cases x with
    | nat m =>
      cases y with
      | nat n => exact congrArg nat (Nat.le_antisymm hxy hyx)
      | top _ => exact False.elim hyx
    | top b₁ =>
      cases y with
      | nat _ => exact False.elim hxy
      | top b₂ => exact congrArg top hxy

/-- Characterization of `≤` on `PaperLib.Order.NatTwoTop` for natural-number elements. -/
@[simp, grind =]
lemma nat_le_nat_iff (m n : ℕ) : NatTwoTop.nat m ≤ NatTwoTop.nat n ↔ m ≤ n := Iff.rfl

/-- Every natural-number element lies below both maximal elements of
`PaperLib.Order.NatTwoTop`. -/
@[simp]
lemma nat_le_top (m : ℕ) (b : Bool) : NatTwoTop.nat m ≤ NatTwoTop.top b := trivial

/-- No maximal element lies below a natural-number element in `PaperLib.Order.NatTwoTop`. -/
@[simp]
lemma not_top_le_nat (b : Bool) (m : ℕ) : ¬ NatTwoTop.top b ≤ NatTwoTop.nat m := id

/-- Characterization of `≤` between the two maximal elements of `PaperLib.Order.NatTwoTop`. -/
@[simp, grind =]
lemma top_le_top_iff (b₁ b₂ : Bool) : NatTwoTop.top b₁ ≤ NatTwoTop.top b₂ ↔ b₁ = b₂ := Iff.rfl

private lemma lt_iff_aux (x y : NatTwoTop) :
    x < y ↔ (∃ m n, x = .nat m ∧ y = .nat n ∧ m < n) ∨ (∃ m b, x = .nat m ∧ y = .top b) := by
  rw [lt_iff_le_not_ge]
  cases x with
  | nat m =>
    cases y with
    | nat n =>
      refine ⟨fun ⟨h1, h2⟩ ↦
        Or.inl ⟨m, n, rfl, rfl, lt_iff_le_not_ge.mpr ⟨(nat_le_nat_iff m n).mp h1,
          mt (nat_le_nat_iff n m).mpr h2⟩⟩, ?_⟩
      rintro (⟨_, _, h1, h2, hlt⟩ | ⟨_, _, _, h2⟩)
      · cases h1
        cases h2
        exact ⟨Nat.le_of_lt hlt, Nat.not_le_of_gt hlt⟩
      · cases h2
    | top b =>
      exact ⟨fun _ ↦ Or.inr ⟨m, b, rfl, rfl⟩, fun _ ↦ ⟨nat_le_top m b, not_top_le_nat b m⟩⟩
  | top b₁ =>
    cases y with
    | nat n =>
      refine ⟨fun ⟨h1, _⟩ ↦ False.elim h1, ?_⟩
      rintro (⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _⟩) <;> cases h1
    | top b₂ =>
      refine ⟨fun ⟨h1, h2⟩ ↦ False.elim (h2 h1.symm), ?_⟩
      rintro (⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _⟩) <;> cases h1

private lemma acc_nat (n : ℕ) : Acc (· < ·) (NatTwoTop.nat n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine Acc.intro (NatTwoTop.nat n) fun y hy ↦ ?_
    rw [lt_iff_aux] at hy
    rcases hy with ⟨m, n', rfl, hEq, hmn⟩ | ⟨_, _, _, hEq⟩
    · cases hEq
      exact ih m hmn
    · cases hEq

instance instWellFoundedLT : WellFoundedLT NatTwoTop := by
  refine ⟨fun x ↦ ?_⟩
  cases x with
  | nat n => exact acc_nat n
  | top b =>
    refine Acc.intro (NatTwoTop.top b) fun y hy ↦ ?_
    rw [lt_iff_aux] at hy
    rcases hy with ⟨_, _, _, hEq, _⟩ | ⟨m, _, rfl, _⟩
    · cases hEq
    · exact acc_nat m

/-- `PaperLib.Order.NatTwoTop` is MUB-complete because it satisfies the descending chain
condition. -/
theorem isMUBComplete : IsMUBComplete NatTwoTop :=
  IsMUBComplete.of_wellFoundedLT

/-- `PaperLib.Order.NatTwoTop` is not MLB-complete: the pair `{top false, top true}` has `nat 0`
as a lower bound, yet every lower bound `nat n` is strictly below `nat (n + 1)`. -/
theorem not_isMLBComplete : ¬ IsMLBComplete NatTwoTop := by
  intro hMLB
  let M : Set NatTwoTop := {.top false, .top true}
  have hM : M.Nonempty := ⟨.top false, Or.inl rfl⟩
  have h0 : NatTwoTop.nat 0 ∈ lowerBounds M := by
    intro z hz
    rcases hz with rfl | rfl <;> exact nat_le_top 0 _
  obtain ⟨y, hy, _⟩ := hMLB M hM (.nat 0) h0
  cases y with
  | nat n =>
    have hsucc : NatTwoTop.nat (n + 1) ∈ lowerBounds M := by
      intro z hz
      rcases hz with rfl | rfl <;> exact nat_le_top (n + 1) _
    have hle : NatTwoTop.nat (n + 1) ≤ NatTwoTop.nat n :=
      hy.2 hsucc (Nat.le_succ n)
    exact Nat.not_succ_le_self n hle
  | top b =>
    cases b with
    | false =>
      have hcontra : NatTwoTop.top false ≤ NatTwoTop.top true := hy.1 (Or.inr rfl)
      cases hcontra
    | true =>
      have hcontra : NatTwoTop.top true ≤ NatTwoTop.top false := hy.1 (Or.inl rfl)
      cases hcontra

end NatTwoTop

/-- There exists a nontrivial MLUB-complete partially ordered set. -/
theorem exists_isMLUBComplete_nontrivial :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Nontrivial α), IsMLUBComplete α :=
  ⟨Bool, inferInstance, inferInstance, IsMLUBComplete.of_finite⟩

/-- MUB-completeness does not imply MLB-completeness. -/
theorem exists_isMUBComplete_not_isMLBComplete :
    ∃ (α : Type) (_ : PartialOrder α), IsMUBComplete α ∧ ¬ IsMLBComplete α :=
  ⟨NatTwoTop, inferInstance, NatTwoTop.isMUBComplete, NatTwoTop.not_isMLBComplete⟩

/-- MLB-completeness does not imply MUB-completeness. -/
theorem exists_isMLBComplete_not_isMUBComplete :
    ∃ (α : Type) (_ : PartialOrder α), IsMLBComplete α ∧ ¬ IsMUBComplete α := by
  refine ⟨NatTwoTopᵒᵈ, inferInstance, NatTwoTop.isMUBComplete.dual, fun hMUB ↦ ?_⟩
  exact NatTwoTop.not_isMLBComplete
    ((isMLBComplete_congr (OrderIso.dualDual NatTwoTop)).mpr hMUB.dual)

/-- There exists a partially ordered set that is neither MUB-complete nor MLB-complete. -/
theorem exists_not_isMUBComplete_not_isMLBComplete :
    ∃ (α : Type) (_ : PartialOrder α), ¬ IsMUBComplete α ∧ ¬ IsMLBComplete α := by
  refine ⟨NatTwoTop × NatTwoTopᵒᵈ, inferInstance, ?_, ?_⟩
  · intro hMUB
    let M : Set (NatTwoTop × NatTwoTopᵒᵈ) :=
      {(.nat 0, toDual (.top false)), (.nat 0, toDual (.top true))}
    have hM : M.Nonempty := ⟨(.nat 0, toDual (.top false)), Or.inl rfl⟩
    have hx : (NatTwoTop.nat 0, toDual (NatTwoTop.nat 0)) ∈ upperBounds M := by
      rintro ⟨a, b⟩ (h | h)
      · cases h
        exact ⟨le_rfl, NatTwoTop.nat_le_top 0 false⟩
      · cases h
        exact ⟨le_rfl, NatTwoTop.nat_le_top 0 true⟩
    obtain ⟨⟨y₁, y₂⟩, hy, _⟩ := hMUB M hM (.nat 0, toDual (.nat 0)) hx
    cases h₂ : ofDual y₂ with
    | nat n =>
      have hsucc : (y₁, toDual (NatTwoTop.nat (n + 1))) ∈ upperBounds M := by
        rintro ⟨a, b⟩ (h | h)
        · cases h
          exact ⟨(hy.1 (Or.inl rfl)).1, NatTwoTop.nat_le_top (n + 1) false⟩
        · cases h
          exact ⟨(hy.1 (Or.inr rfl)).1, NatTwoTop.nat_le_top (n + 1) true⟩
      have hle_y : (y₁, toDual (NatTwoTop.nat (n + 1))) ≤ (y₁, y₂) := by
        refine ⟨le_rfl, ?_⟩
        change ofDual y₂ ≤ NatTwoTop.nat (n + 1)
        rw [h₂]
        exact Nat.le_succ n
      have hback : (y₁, y₂) ≤ (y₁, toDual (NatTwoTop.nat (n + 1))) := hy.2 hsucc hle_y
      have hnat : NatTwoTop.nat (n + 1) ≤ NatTwoTop.nat n := by
        have h' : NatTwoTop.nat (n + 1) ≤ ofDual y₂ := hback.2
        rwa [h₂] at h'
      exact Nat.not_succ_le_self n hnat
    | top b =>
      cases b with
      | false =>
        have h1 : (NatTwoTop.nat 0, toDual (.top true)) ≤ (y₁, y₂) := hy.1 (Or.inr rfl)
        have h2 : ofDual y₂ ≤ NatTwoTop.top true := h1.2
        rw [h₂] at h2
        cases h2
      | true =>
        have h1 : (NatTwoTop.nat 0, toDual (.top false)) ≤ (y₁, y₂) := hy.1 (Or.inl rfl)
        have h2 : ofDual y₂ ≤ NatTwoTop.top false := h1.2
        rw [h₂] at h2
        cases h2
  · intro hMLB
    let M : Set (NatTwoTop × NatTwoTopᵒᵈ) :=
      {(.top false, toDual (.nat 0)), (.top true, toDual (.nat 0))}
    have hM : M.Nonempty := ⟨(.top false, toDual (.nat 0)), Or.inl rfl⟩
    have hx : (NatTwoTop.nat 0, toDual (NatTwoTop.nat 0)) ∈ lowerBounds M := by
      rintro ⟨a, b⟩ (h | h)
      · cases h
        exact ⟨NatTwoTop.nat_le_top 0 false, le_rfl⟩
      · cases h
        exact ⟨NatTwoTop.nat_le_top 0 true, le_rfl⟩
    obtain ⟨⟨y₁, y₂⟩, hy, _⟩ := hMLB M hM (.nat 0, toDual (.nat 0)) hx
    cases y₁ with
    | nat n =>
      have hsucc : (NatTwoTop.nat (n + 1), y₂) ∈ lowerBounds M := by
        rintro ⟨a, b⟩ (h | h)
        · cases h
          exact ⟨NatTwoTop.nat_le_top (n + 1) false, (hy.1 (Or.inl rfl)).2⟩
        · cases h
          exact ⟨NatTwoTop.nat_le_top (n + 1) true, (hy.1 (Or.inr rfl)).2⟩
      have hle_y : (NatTwoTop.nat n, y₂) ≤ (NatTwoTop.nat (n + 1), y₂) :=
        ⟨Nat.le_succ n, le_rfl⟩
      have hback : (NatTwoTop.nat (n + 1), y₂) ≤ (NatTwoTop.nat n, y₂) := hy.2 hsucc hle_y
      exact Nat.not_succ_le_self n hback.1
    | top b =>
      cases b with
      | false =>
        have h1 : (NatTwoTop.top false, y₂) ≤ (.top true, toDual (.nat 0)) := hy.1 (Or.inr rfl)
        cases h1.1
      | true =>
        have h1 : (NatTwoTop.top true, y₂) ≤ (.top false, toDual (.nat 0)) := hy.1 (Or.inl rfl)
        cases h1.1

end Witnesses

end PaperLib.Order
