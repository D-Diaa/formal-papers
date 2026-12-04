/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Baire Typicality and Residual Sets

This module defines Baire typicality `TopologicalSpace.IsTypical` (containment of a dense
$G_\delta$ subset), establishes its calculus under supersets and binary/countable intersections in
Baire spaces, proves equivalence with `residual` and nonemptiness in nonempty spaces, and gives
separation witnesses on `ℝ`, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TopologicalSpace.IsTypical`: a subset containing a dense $G_\delta$ subset.

## Main results

* `TopologicalSpace.isTypical_univ`,
  `TopologicalSpace.isTypical_of_isGδ_of_dense`,
  `TopologicalSpace.isTypical_of_isOpen_of_dense`,
  `TopologicalSpace.IsTypical.mono`: basic constructors and upward closure of typicality.
* `TopologicalSpace.IsTypical.inter`,
  `TopologicalSpace.IsTypical.iInter`,
  `TopologicalSpace.isTypical_iff_mem_residual`,
  `TopologicalSpace.IsTypical.nonempty`: binary and countable intersection stability in Baire
  spaces, equivalence with `residual`, and nonemptiness in nonempty spaces.
* `TopologicalSpace.isTypical_compl_range_ratCast_real`,
  `TopologicalSpace.not_isTypical_range_ratCast_real`: separation witnesses on `ℝ` showing that
  the irrationals are typical while the rationals are not.

## References

* J. C. Oxtoby, *Measure and Category* (2nd ed., 1980), Graduate Texts in Mathematics,
  Springer-Verlag, New York, doi:10.1007/978-1-4684-9339-9.
* A. S. Kechris, *Classical Descriptive Set Theory* (1995), Graduate Texts in Mathematics 156,
  Springer-Verlag, New York, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.

## Tags

Baire space, residual set, comeagre, typicality, dense G-delta
-/

public section

open Set Topology

namespace TopologicalSpace

section Typicality

variable {X : Type*} [TopologicalSpace X]

/-- A subset `S : Set X` of a topological space is *typical* if it contains a dense $G_\delta$
subset. -/
@[expose] def IsTypical (S : Set X) : Prop :=
  ∃ G : Set X, IsGδ G ∧ Dense G ∧ G ⊆ S

/-- Definitional unfolding of `TopologicalSpace.IsTypical`. -/
theorem isTypical_def (S : Set X) :
    IsTypical S = ∃ G : Set X, IsGδ G ∧ Dense G ∧ G ⊆ S := rfl

/-- Logical characterization of `TopologicalSpace.IsTypical`. -/
@[simp, grind =]
theorem isTypical_iff {S : Set X} :
    IsTypical S ↔ ∃ G : Set X, IsGδ G ∧ Dense G ∧ G ⊆ S := Iff.rfl

/-- The whole space `Set.univ` is typical. -/
theorem isTypical_univ : IsTypical (Set.univ : Set X) :=
  ⟨Set.univ, IsGδ.univ, dense_univ, Subset.rfl⟩

/-- Any dense $G_\delta$ subset is typical. -/
theorem isTypical_of_isGδ_of_dense {S : Set X} (hG : IsGδ S) (hd : Dense S) : IsTypical S :=
  ⟨S, hG, hd, Subset.rfl⟩

/-- Any dense open subset is typical. -/
theorem isTypical_of_isOpen_of_dense {S : Set X} (hO : IsOpen S) (hd : Dense S) : IsTypical S :=
  isTypical_of_isGδ_of_dense hO.isGδ hd

/-- Supersets of typical subsets are typical. -/
theorem IsTypical.mono {S₁ S₂ : Set X} (hS₁ : IsTypical S₁) (hsub : S₁ ⊆ S₂) : IsTypical S₂ :=
  let ⟨G, hG, hd, hGS⟩ := hS₁; ⟨G, hG, hd, hGS.trans hsub⟩

/-- In a Baire space, the intersection of two typical subsets is typical. -/
theorem IsTypical.inter [BaireSpace X] {S₁ S₂ : Set X}
    (hS₁ : IsTypical S₁) (hS₂ : IsTypical S₂) : IsTypical (S₁ ∩ S₂) := by
  obtain ⟨G₁, hG₁, hd₁, hsub₁⟩ := hS₁
  obtain ⟨G₂, hG₂, hd₂, hsub₂⟩ := hS₂
  exact ⟨G₁ ∩ G₂, hG₁.inter hG₂, hd₁.inter_of_Gδ hG₁ hG₂ hd₂, inter_subset_inter hsub₁ hsub₂⟩

/-- In a Baire space, a countable intersection of typical subsets is typical. -/
theorem IsTypical.iInter [BaireSpace X] {ι : Type*} [Countable ι] {S : ι → Set X}
    (hS : ∀ i, IsTypical (S i)) : IsTypical (⋂ i, S i) := by
  choose G hG hd hsub using hS
  exact ⟨⋂ i, G i, IsGδ.iInter hG, dense_iInter_of_Gδ hG hd, iInter_mono hsub⟩

/-- In a Baire space, `IsTypical S` is equivalent to membership in `residual X`. -/
theorem isTypical_iff_mem_residual [BaireSpace X] {S : Set X} : IsTypical S ↔ S ∈ residual X := by
  rw [mem_residual]
  exact ⟨fun ⟨G, hG, hd, hsub⟩ ↦ ⟨G, hsub, hG, hd⟩, fun ⟨G, hsub, hG, hd⟩ ↦ ⟨G, hG, hd, hsub⟩⟩

/-- In a nonempty topological space, every typical subset is nonempty. -/
theorem IsTypical.nonempty [Nonempty X] {S : Set X} (hS : IsTypical S) :
    S.Nonempty := by
  obtain ⟨G, _, hd, hsub⟩ := hS; exact hd.nonempty.mono hsub

/-- Positive witness on `ℝ`: the irrational numbers `(Set.range (Rat.cast : ℚ → ℝ))ᶜ` form a
typical subset of `ℝ`. -/
theorem isTypical_compl_range_ratCast_real : IsTypical (Set.range (Rat.cast : ℚ → ℝ))ᶜ := by
  rw [show (Set.range (Rat.cast : ℚ → ℝ))ᶜ = ⋂ q : ℚ, ({(q : ℝ)} : Set ℝ)ᶜ from by
    ext x; simp [eq_comm]]
  exact IsTypical.iInter fun q ↦
    isTypical_of_isOpen_of_dense isClosed_singleton.isOpen_compl (dense_compl_singleton (q : ℝ))

/-- Negative witness on `ℝ`: the countable dense set `Set.range (Rat.cast : ℚ → ℝ)` is not
typical in `ℝ`. -/
theorem not_isTypical_range_ratCast_real : ¬ IsTypical (Set.range (Rat.cast : ℚ → ℝ)) := by
  intro hQ
  obtain ⟨_, hxQ, hxnQ⟩ := (hQ.inter isTypical_compl_range_ratCast_real).nonempty
  exact hxnQ hxQ

end Typicality

end TopologicalSpace
