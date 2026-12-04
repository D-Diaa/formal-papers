/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Extension.PreferenceContour
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Order.Real

/-!
# Welfarist Social Cost Functionals and Continuous Representation

This module develops welfarist social cost functionals over outcome spaces `X` and electorate
index types `N`, together with the continuous welfarist representation theorem and sharpness
counterexamples:

1. **Social cost functionals (`SocialCostFunctional`)**: profile-dependent complete and transitive
   binary cost relations `toRel : (N → X → ℝ) → X → X → Prop` backed by `relSet`, induced weak
   (`pref`), strict (`strict`), and indifference (`indiff`) relations, bridges to
   `Order.IsPreferenceRel`, `Order.StrictPart`, and `AntisymmRel`, and preorder/strict-order
   lemmas.
2. **Welfarist axioms**: weak Pareto (`SatisfiesPareto`), strong Pareto (`SatisfiesStrongPareto`),
   Independence of Irrelevant Alternatives (`SatisfiesIIA`), pairwise continuity
   (`SatisfiesPairwiseContinuity`), anonymity (`SatisfiesAnonymity`), dictatorship (`IsDictator`),
   and non-dictatorship (`IsNonDictatorial`).
3. **Canonical social cost aggregator construction (`ofSCF`)**: constructing a social cost
   functional from a real-valued aggregator `C : (N → ℝ) → ℝ` via `C (fun i ↦ J i x) ≤
   C (fun i ↦ J i y)`, with IIA, Pareto, strong Pareto, pairwise continuity, and anonymity
   criteria.
4. **Continuous Welfarism Representation Theorem (`exists_continuous_scf_of_welfarist`)**:
   when `N` is finite and nonempty and `X` contains at least three pairwise distinct outcomes,
   every social cost functional satisfying weak Pareto, IIA, and pairwise continuity is
   represented by a continuous, diagonally normalized social cost aggregator `C : (N → ℝ) → ℝ`.
5. **Sharpness and impossibility counterexamples**: vacuity of weak Pareto for empty electorates
   (`not_satisfiesPareto_of_isEmpty`), failure of welfarist representation when `|X| = 2`
   (`exists_not_representable_of_two_outcomes`), and failure of real-valued representation for
   lexicographic aggregation (`exists_not_representable_lexicographic`).

## Main declarations

- `PaperLib.SocialChoice.SocialCostFunctional`, `PaperLib.SocialChoice.SocialCostFunctional.toRel`,
  `PaperLib.SocialChoice.SocialCostFunctional.pref`,
  `PaperLib.SocialChoice.SocialCostFunctional.strict`,
  `PaperLib.SocialChoice.SocialCostFunctional.indiff`,
  `PaperLib.SocialChoice.SocialCostFunctional.complete`,
  `PaperLib.SocialChoice.SocialCostFunctional.trans`,
  `PaperLib.SocialChoice.SocialCostFunctional.ext`,
  `PaperLib.SocialChoice.SocialCostFunctional.isPreferenceRel`,
  `PaperLib.SocialChoice.SocialCostFunctional.refl`,
  `PaperLib.SocialChoice.SocialCostFunctional.strict_irrefl`,
  `PaperLib.SocialChoice.SocialCostFunctional.strict_asymm`,
  `PaperLib.SocialChoice.SocialCostFunctional.strict_trans`,
  `PaperLib.SocialChoice.SocialCostFunctional.strict_of_strict_of_pref`,
  `PaperLib.SocialChoice.SocialCostFunctional.strict_of_pref_of_strict`,
  `PaperLib.SocialChoice.SocialCostFunctional.not_pref_iff_strict`.
- `PaperLib.SocialChoice.SatisfiesPareto`, `PaperLib.SocialChoice.SatisfiesStrongPareto`,
  `PaperLib.SocialChoice.SatisfiesIIA`, `PaperLib.SocialChoice.SatisfiesPairwiseContinuity`,
  `PaperLib.SocialChoice.SatisfiesAnonymity`, `PaperLib.SocialChoice.IsDictator`,
  `PaperLib.SocialChoice.IsNonDictatorial`.
- `PaperLib.SocialChoice.ofSCF`, `PaperLib.SocialChoice.ofSCF_pref`,
  `PaperLib.SocialChoice.ofSCF_strict`, `PaperLib.SocialChoice.ofSCF_satisfiesIIA`,
  `PaperLib.SocialChoice.ofSCF_satisfiesPareto_of_strictMono`,
  `PaperLib.SocialChoice.ofSCF_satisfiesStrongPareto_of_strictMono`,
  `PaperLib.SocialChoice.ofSCF_satisfiesPairwiseContinuity_of_continuous`,
  `PaperLib.SocialChoice.ofSCF_satisfiesAnonymity`.
- `PaperLib.SocialChoice.exists_continuous_scf_of_welfarist`,
  `PaperLib.SocialChoice.exists_continuous_representsPreference_of_welfarist`.
- `PaperLib.SocialChoice.not_satisfiesPareto_of_isEmpty`,
  `PaperLib.SocialChoice.exists_not_representable_of_two_outcomes`,
  `PaperLib.SocialChoice.exists_not_representable_lexicographic`.

## References

- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  Springer, 2014, doi:10.1007/978-3-662-03961-8.
- C. d'Aspremont and L. Gevers, *Equity and the Informational Basis of Collective Choice*,
  Rev. Econ. Stud. 44 (1977), 199–209.
- W. Bossert and J. A. Weymark, *Utility in Social Choice*, in Handbook of Utility Theory,
  Vol. 2, Springer, 2004, pp. 1099–1177.
- L. Gevers, *On Interpersonal Comparability and Social Welfare Orderings*, Econometrica 47
  (1979), 75–89, doi:10.2307/1912347.
- K. W. S. Roberts, *Interpersonal Comparability and Social Choice Theory*, Rev. Econ. Stud. 47
  (1980), 421–439.
- A. K. Sen, *Social Choice Theory: A Re-Examination*, Econometrica 45 (1977), 53–89,
  doi:10.2307/1913287.
- A. K. Sen, *On Weights and Measures: Informational Constraints in Social Welfare Analysis*,
  Econometrica 45 (1977), 1539–1572, doi:10.2307/1913949.
-/

public section

namespace PaperLib.SocialChoice

open Filter Set
open scoped Topology

/-! ### Social cost functionals and preference relations -/

section SocialCostFunctional

/-- A social cost functional on outcome space `X` and electorate `N` assigns to each individual
cost profile `J : N → X → ℝ` a complete and transitive binary relation `toRel J` on `X`, encoded
via `relSet J : Set (X × X)`, where `toRel J x y` means outcome `x` incurs at most as much social
cost as outcome `y`. -/
structure SocialCostFunctional (X N : Type*) where
  /-- Social weak-cost comparison relation under profile `J`, stored as ordered pairs. -/
  relSet : (N → X → ℝ) → Set (X × X)
  /-- Completeness of `relSet J` for every cost profile `J`. -/
  complete' : ∀ J x y, (x, y) ∈ relSet J ∨ (y, x) ∈ relSet J
  /-- Transitivity of `relSet J` for every cost profile `J`. -/
  trans' : ∀ J x y z, (x, y) ∈ relSet J → (y, z) ∈ relSet J → (x, z) ∈ relSet J

variable {X N : Type*}

/-- Social weak-cost comparison relation under individual cost profile `J`. -/
def SocialCostFunctional.toRel (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y : X) : Prop :=
  (x, y) ∈ F.relSet J

/-- Definitional equality expanding `SocialCostFunctional.toRel`. -/
lemma SocialCostFunctional.toRel_def (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y : X) :
    F.toRel J x y = ((x, y) ∈ F.relSet J) := by rfl

/-- Characterization of `SocialCostFunctional.toRel` via `F.relSet`. -/
@[grind =]
lemma SocialCostFunctional.toRel_iff {F : SocialCostFunctional X N} {J : N → X → ℝ} {x y : X} :
    F.toRel J x y ↔ (x, y) ∈ F.relSet J := by rfl

/-- Completeness of `F.toRel J` for every cost profile `J`. -/
lemma SocialCostFunctional.complete (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y : X) :
    F.toRel J x y ∨ F.toRel J y x := F.complete' J x y

/-- Transitivity of `F.toRel J` for every cost profile `J`. -/
lemma SocialCostFunctional.trans (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y z : X) :
    F.toRel J x y → F.toRel J y z → F.toRel J x z := F.trans' J x y z

/-- Extensionality for `SocialCostFunctional` via `toRel`. -/
@[ext]
theorem SocialCostFunctional.ext {F₁ F₂ : SocialCostFunctional X N}
    (h : ∀ J x y, F₁.toRel J x y ↔ F₂.toRel J x y) : F₁ = F₂ := by
  cases F₁; cases F₂
  congr
  funext J
  ext ⟨x, y⟩
  exact h J x y

/-- Weak social preference (at most as much social cost) between `x` and `y` under profile `J`. -/
def SocialCostFunctional.pref (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y : X) : Prop :=
  F.toRel J x y

/-- Definitional equality expanding `SocialCostFunctional.pref`. -/
lemma SocialCostFunctional.pref_def (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y : X) :
    F.pref J x y = F.toRel J x y := by rfl

/-- Characterization of `SocialCostFunctional.pref` via `F.toRel`. -/
@[simp, grind =]
lemma SocialCostFunctional.pref_iff {F : SocialCostFunctional X N} {J : N → X → ℝ} {x y : X} :
    F.pref J x y ↔ F.toRel J x y := Iff.rfl

/-- Strict social preference (strictly lower social cost) of `x` over `y` under profile `J`. -/
def SocialCostFunctional.strict (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y : X) : Prop :=
  F.toRel J x y ∧ ¬ F.toRel J y x

/-- Definitional equality expanding `SocialCostFunctional.strict`. -/
lemma SocialCostFunctional.strict_def (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y : X) :
    F.strict J x y = (F.toRel J x y ∧ ¬ F.toRel J y x) := by rfl

/-- Characterization of `SocialCostFunctional.strict` via `F.toRel`. -/
@[simp, grind =]
lemma SocialCostFunctional.strict_iff {F : SocialCostFunctional X N} {J : N → X → ℝ} {x y : X} :
    F.strict J x y ↔ F.toRel J x y ∧ ¬ F.toRel J y x := Iff.rfl

/-- Social indifference (equal social cost) between `x` and `y` under profile `J`. -/
def SocialCostFunctional.indiff (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y : X) : Prop :=
  F.toRel J x y ∧ F.toRel J y x

/-- Definitional equality expanding `SocialCostFunctional.indiff`. -/
lemma SocialCostFunctional.indiff_def (F : SocialCostFunctional X N) (J : N → X → ℝ) (x y : X) :
    F.indiff J x y = (F.toRel J x y ∧ F.toRel J y x) := by rfl

/-- Characterization of `SocialCostFunctional.indiff` via `F.toRel`. -/
@[simp, grind =]
lemma SocialCostFunctional.indiff_iff {F : SocialCostFunctional X N} {J : N → X → ℝ} {x y : X} :
    F.indiff J x y ↔ F.toRel J x y ∧ F.toRel J y x := Iff.rfl

/-- For every profile `J`, `F.toRel J` is an `Order.IsPreferenceRel` on `X`. -/
lemma SocialCostFunctional.isPreferenceRel (F : SocialCostFunctional X N) (J : N → X → ℝ) :
    Order.IsPreferenceRel (F.toRel J) := ⟨F.complete J, F.trans J⟩

/-- Strict social preference coincides with `Order.StrictPart (F.toRel J)`. -/
lemma SocialCostFunctional.strict_iff_strictPart (F : SocialCostFunctional X N) (J : N → X → ℝ)
    (x y : X) : F.strict J x y ↔ Order.StrictPart (F.toRel J) x y := Iff.rfl

/-- Social indifference coincides with `AntisymmRel (F.toRel J)`. -/
lemma SocialCostFunctional.indiff_iff_antisymmRel (F : SocialCostFunctional X N) (J : N → X → ℝ)
    (x y : X) : F.indiff J x y ↔ AntisymmRel (F.toRel J) x y := Iff.rfl

/-- Reflexivity of weak social preference under `F`. -/
lemma SocialCostFunctional.refl (F : SocialCostFunctional X N) (J : N → X → ℝ) (x : X) :
    F.pref J x x := (F.isPreferenceRel J).refl x

/-- Irreflexivity of strict social preference under `F`. -/
lemma SocialCostFunctional.strict_irrefl (F : SocialCostFunctional X N) (J : N → X → ℝ) (x : X) :
    ¬ F.strict J x x := fun h ↦ h.2 h.1

/-- Asymmetry of strict social preference under `F`. -/
lemma SocialCostFunctional.strict_asymm {F : SocialCostFunctional X N} {J : N → X → ℝ} {x y : X}
    (hxy : F.strict J x y) : ¬ F.strict J y x := fun hyx ↦ hxy.2 hyx.1

/-- Transitivity of strict social preference under `F`. -/
lemma SocialCostFunctional.strict_trans {F : SocialCostFunctional X N} {J : N → X → ℝ} {x y z : X}
    (hxy : F.strict J x y) (hyz : F.strict J y z) : F.strict J x z :=
  (F.isPreferenceRel J).strictPart_trans hxy hyz

/-- Right mixed transitivity of strict and weak social preference under `F`. -/
lemma SocialCostFunctional.strict_of_strict_of_pref {F : SocialCostFunctional X N}
    {J : N → X → ℝ} {x y z : X} (hxy : F.strict J x y) (hyz : F.pref J y z) :
    F.strict J x z :=
  (F.isPreferenceRel J).strictPart_of_strictPart_of_rel hxy hyz

/-- Left mixed transitivity of weak and strict social preference under `F`. -/
lemma SocialCostFunctional.strict_of_pref_of_strict {F : SocialCostFunctional X N}
    {J : N → X → ℝ} {x y z : X} (hxy : F.pref J x y) (hyz : F.strict J y z) :
    F.strict J x z :=
  (F.isPreferenceRel J).strictPart_of_rel_of_strictPart hxy hyz

/-- Negation of weak social preference is equivalent to converse strict social preference. -/
lemma SocialCostFunctional.not_pref_iff_strict (F : SocialCostFunctional X N) (J : N → X → ℝ)
    (x y : X) : ¬ F.pref J x y ↔ F.strict J y x := by
  rw [SocialCostFunctional.pref_iff, SocialCostFunctional.strict_iff]
  exact ⟨fun h ↦ ⟨(F.complete J x y).resolve_left h, h⟩, fun h ↦ h.2⟩

/-- Strict social preference implies weak social preference. -/
lemma SocialCostFunctional.pref_of_strict {F : SocialCostFunctional X N} {J : N → X → ℝ} {x y : X}
    (hxy : F.strict J x y) : F.pref J x y := hxy.1

/-- Reflexivity of social indifference under `F`. -/
lemma SocialCostFunctional.indiff_refl (F : SocialCostFunctional X N) (J : N → X → ℝ) (x : X) :
    F.indiff J x x := ⟨F.refl J x, F.refl J x⟩

/-- Symmetry of social indifference under `F`. -/
lemma SocialCostFunctional.indiff_symm {F : SocialCostFunctional X N} {J : N → X → ℝ} {x y : X}
    (hxy : F.indiff J x y) : F.indiff J y x := ⟨hxy.2, hxy.1⟩

/-- Transitivity of social indifference under `F`. -/
lemma SocialCostFunctional.indiff_trans {F : SocialCostFunctional X N} {J : N → X → ℝ} {x y z : X}
    (hxy : F.indiff J x y) (hyz : F.indiff J y z) : F.indiff J x z :=
  ⟨F.trans J x y z hxy.1 hyz.1, F.trans J z y x hyz.2 hxy.2⟩

end SocialCostFunctional

/-! ### Welfarist axioms -/

section WelfaristAxioms

variable {X N : Type*}

/-- Weak Pareto axiom: if every individual strictly prefers `x` to `y` (incurs strictly lower
cost at `x` than at `y`), then `x` is strictly socially preferred to `y`. -/
def SatisfiesPareto (F : SocialCostFunctional X N) : Prop :=
  ∀ (J : N → X → ℝ) (x y : X), (∀ i, J i x < J i y) → F.strict J x y

/-- Definitional equality expanding `SatisfiesPareto`. -/
lemma satisfiesPareto_def (F : SocialCostFunctional X N) :
    SatisfiesPareto F =
      (∀ (J : N → X → ℝ) (x y : X), (∀ i, J i x < J i y) → F.strict J x y) := by rfl

/-- Characterization of `SatisfiesPareto`. -/
@[grind =]
lemma satisfiesPareto_iff {F : SocialCostFunctional X N} :
    SatisfiesPareto F ↔
      ∀ (J : N → X → ℝ) (x y : X), (∀ i, J i x < J i y) → F.strict J x y := Iff.rfl

/-- Strong Pareto axiom: if every individual weakly prefers `x` to `y` and at least one
individual strictly prefers `x` to `y`, then `x` is strictly socially preferred to `y`. -/
def SatisfiesStrongPareto (F : SocialCostFunctional X N) : Prop :=
  ∀ (J : N → X → ℝ) (x y : X),
    (∀ i, J i x ≤ J i y) → (∃ i, J i x < J i y) → F.strict J x y

/-- Definitional equality expanding `SatisfiesStrongPareto`. -/
lemma satisfiesStrongPareto_def (F : SocialCostFunctional X N) :
    SatisfiesStrongPareto F =
      (∀ (J : N → X → ℝ) (x y : X),
        (∀ i, J i x ≤ J i y) → (∃ i, J i x < J i y) → F.strict J x y) := by rfl

/-- Characterization of `SatisfiesStrongPareto`. -/
@[grind =]
lemma satisfiesStrongPareto_iff {F : SocialCostFunctional X N} :
    SatisfiesStrongPareto F ↔
      ∀ (J : N → X → ℝ) (x y : X),
        (∀ i, J i x ≤ J i y) → (∃ i, J i x < J i y) → F.strict J x y := Iff.rfl

/-- Over a nonempty electorate, strong Pareto implies weak Pareto. -/
lemma SatisfiesStrongPareto.satisfiesPareto [Nonempty N] {F : SocialCostFunctional X N}
    (hSP : SatisfiesStrongPareto F) : SatisfiesPareto F := by
  intro J x y hlt
  obtain ⟨i₀⟩ := ‹Nonempty N›
  exact hSP J x y (fun i ↦ (hlt i).le) ⟨i₀, hlt i₀⟩

/-- Independence of Irrelevant Alternatives (IIA): the social comparison between `x` and `y`
depends only on the individual cost vectors at `x` and `y`. -/
def SatisfiesIIA (F : SocialCostFunctional X N) : Prop :=
  ∀ (x y : X) (J J' : N → X → ℝ),
    (∀ i, J i x = J' i x ∧ J i y = J' i y) → (F.pref J x y ↔ F.pref J' x y)

/-- Definitional equality expanding `SatisfiesIIA`. -/
lemma satisfiesIIA_def (F : SocialCostFunctional X N) :
    SatisfiesIIA F =
      (∀ (x y : X) (J J' : N → X → ℝ),
        (∀ i, J i x = J' i x ∧ J i y = J' i y) → (F.pref J x y ↔ F.pref J' x y)) := by rfl

/-- Characterization of `SatisfiesIIA`. -/
@[grind =]
lemma satisfiesIIA_iff {F : SocialCostFunctional X N} :
    SatisfiesIIA F ↔
      ∀ (x y : X) (J J' : N → X → ℝ),
        (∀ i, J i x = J' i x ∧ J i y = J' i y) → (F.pref J x y ↔ F.pref J' x y) := Iff.rfl

/-- Under `SatisfiesIIA`, strict social preference between `x` and `y` depends only on
individual costs at `x` and `y`. -/
lemma SatisfiesIIA.strict_iff {F : SocialCostFunctional X N} (hIIA : SatisfiesIIA F)
    {x y : X} {J J' : N → X → ℝ} (h : ∀ i, J i x = J' i x ∧ J i y = J' i y) :
    F.strict J x y ↔ F.strict J' x y := by
  have h1 := hIIA x y J J' h
  have h2 := hIIA y x J J' (fun i ↦ ⟨(h i).2, (h i).1⟩)
  simp only [SocialCostFunctional.strict_iff]
  exact and_congr h1 (not_congr h2)

/-- Pairwise continuity: strict social preference of `x` over `y` is preserved under all
uniformly small perturbations of individual costs at `x` and `y`. -/
def SatisfiesPairwiseContinuity (F : SocialCostFunctional X N) : Prop :=
  ∀ (J : N → X → ℝ) (x y : X), F.strict J x y →
    ∃ δ : ℝ, 0 < δ ∧ ∀ J' : N → X → ℝ,
      (∀ i, |J' i x - J i x| < δ ∧ |J' i y - J i y| < δ) → F.strict J' x y

/-- Definitional equality expanding `SatisfiesPairwiseContinuity`. -/
lemma satisfiesPairwiseContinuity_def (F : SocialCostFunctional X N) :
    SatisfiesPairwiseContinuity F =
      (∀ (J : N → X → ℝ) (x y : X), F.strict J x y →
        ∃ δ : ℝ, 0 < δ ∧ ∀ J' : N → X → ℝ,
          (∀ i, |J' i x - J i x| < δ ∧ |J' i y - J i y| < δ) → F.strict J' x y) := by rfl

/-- Characterization of `SatisfiesPairwiseContinuity`. -/
@[grind =]
lemma satisfiesPairwiseContinuity_iff {F : SocialCostFunctional X N} :
    SatisfiesPairwiseContinuity F ↔
      ∀ (J : N → X → ℝ) (x y : X), F.strict J x y →
        ∃ δ : ℝ, 0 < δ ∧ ∀ J' : N → X → ℝ,
          (∀ i, |J' i x - J i x| < δ ∧ |J' i y - J i y| < δ) → F.strict J' x y := Iff.rfl

/-- Anonymity: permuting individuals across the electorate leaves the social cost relation
unchanged. -/
def SatisfiesAnonymity (F : SocialCostFunctional X N) : Prop :=
  ∀ (π : Equiv.Perm N) (J J' : N → X → ℝ),
    (∀ i x, J' i x = J (π i) x) → F.toRel J = F.toRel J'

/-- Definitional equality expanding `SatisfiesAnonymity`. -/
lemma satisfiesAnonymity_def (F : SocialCostFunctional X N) :
    SatisfiesAnonymity F =
      (∀ (π : Equiv.Perm N) (J J' : N → X → ℝ),
        (∀ i x, J' i x = J (π i) x) → F.toRel J = F.toRel J') := by rfl

/-- Characterization of `SatisfiesAnonymity`. -/
@[grind =]
lemma satisfiesAnonymity_iff {F : SocialCostFunctional X N} :
    SatisfiesAnonymity F ↔
      ∀ (π : Equiv.Perm N) (J J' : N → X → ℝ),
        (∀ i x, J' i x = J (π i) x) → F.toRel J = F.toRel J' := Iff.rfl

/-- Individual `i₀` is a dictator for `F` if whenever `i₀` incurs strictly lower cost at `x`
than at `y`, society strictly prefers `x` to `y`. -/
def IsDictator (F : SocialCostFunctional X N) (i₀ : N) : Prop :=
  ∀ (J : N → X → ℝ) (x y : X), J i₀ x < J i₀ y → F.strict J x y

/-- Definitional equality expanding `IsDictator`. -/
lemma isDictator_def (F : SocialCostFunctional X N) (i₀ : N) :
    IsDictator F i₀ =
      (∀ (J : N → X → ℝ) (x y : X), J i₀ x < J i₀ y → F.strict J x y) := by rfl

/-- Characterization of `IsDictator`. -/
@[grind =]
lemma isDictator_iff {F : SocialCostFunctional X N} {i₀ : N} :
    IsDictator F i₀ ↔
      ∀ (J : N → X → ℝ) (x y : X), J i₀ x < J i₀ y → F.strict J x y := Iff.rfl

/-- A social cost functional is non-dictatorial if no individual `i₀ : N` is a dictator. -/
def IsNonDictatorial (F : SocialCostFunctional X N) : Prop :=
  ∀ i₀ : N, ¬ IsDictator F i₀

/-- Definitional equality expanding `IsNonDictatorial`. -/
lemma isNonDictatorial_def (F : SocialCostFunctional X N) :
    IsNonDictatorial F = (∀ i₀ : N, ¬ IsDictator F i₀) := by rfl

/-- Characterization of `IsNonDictatorial`. -/
@[grind =]
lemma isNonDictatorial_iff {F : SocialCostFunctional X N} :
    IsNonDictatorial F ↔ ∀ i₀ : N, ¬ IsDictator F i₀ := Iff.rfl

end WelfaristAxioms

/-! ### Canonical constructor from a social cost aggregator -/

section CanonicalConstructor

variable {X N : Type*}

/-- Construct a `SocialCostFunctional X N` from a real-valued social cost aggregator
`C : (N → ℝ) → ℝ` by comparing `C (fun i ↦ J i x) ≤ C (fun i ↦ J i y)`. -/
def ofSCF (C : (N → ℝ) → ℝ) : SocialCostFunctional X N where
  relSet J := { p | C (fun i ↦ J i p.1) ≤ C (fun i ↦ J i p.2) }
  complete' _ _ _ := by simp only [Set.mem_ofPred_eq]; exact le_total _ _
  trans' _ _ _ _ hxy hyz := by
    simp only [Set.mem_ofPred_eq] at hxy hyz ⊢
    exact le_trans hxy hyz

/-- Definitional equality expanding `ofSCF`. -/
lemma ofSCF_def (C : (N → ℝ) → ℝ) :
    ofSCF (X := X) C = {
      relSet := fun J ↦ { p | C (fun i ↦ J i p.1) ≤ C (fun i ↦ J i p.2) }
      complete' := fun _ _ _ ↦ by simp only [Set.mem_ofPred_eq]; exact le_total _ _
      trans' := fun _ _ _ _ hxy hyz ↦ by
        simp only [Set.mem_ofPred_eq] at hxy hyz ⊢
        exact le_trans hxy hyz
    } := by rfl

/-- Definitional characterization of `(ofSCF C).toRel`. -/
@[simp, grind =]
lemma ofSCF_toRel (C : (N → ℝ) → ℝ) (J : N → X → ℝ) (x y : X) :
    (ofSCF (X := X) C).toRel J x y ↔ C (fun i ↦ J i x) ≤ C (fun i ↦ J i y) := by rfl

/-- Weak preference under `ofSCF C` compares aggregated social costs via `(· ≤ ·)`. -/
@[grind =]
lemma ofSCF_pref (C : (N → ℝ) → ℝ) (J : N → X → ℝ) (x y : X) :
    (ofSCF (X := X) C).pref J x y ↔ C (fun i ↦ J i x) ≤ C (fun i ↦ J i y) := by rfl

/-- Strict preference under `ofSCF C` compares aggregated social costs via `(· < ·)`. -/
@[grind =]
lemma ofSCF_strict (C : (N → ℝ) → ℝ) (J : N → X → ℝ) (x y : X) :
    (ofSCF (X := X) C).strict J x y ↔ C (fun i ↦ J i x) < C (fun i ↦ J i y) := by
  rw [SocialCostFunctional.strict_iff, ofSCF_toRel, ofSCF_toRel, lt_iff_le_not_ge]

/-- Indifference under `ofSCF C` equates aggregated social costs. -/
@[grind =]
lemma ofSCF_indiff (C : (N → ℝ) → ℝ) (J : N → X → ℝ) (x y : X) :
    (ofSCF (X := X) C).indiff J x y ↔ C (fun i ↦ J i x) = C (fun i ↦ J i y) := by
  rw [SocialCostFunctional.indiff_iff, ofSCF_toRel, ofSCF_toRel, le_antisymm_iff]

/-- Under `ofSCF C`, the negated social cost `- C (fun i ↦ J i ·)` represents `(ofSCF C).toRel J`
in the sense of `Order.RepresentsPreference`. -/
lemma ofSCF_representsPreference (C : (N → ℝ) → ℝ) (J : N → X → ℝ) :
    Order.RepresentsPreference ((ofSCF (X := X) C).toRel J)
      (fun x ↦ - C (fun i ↦ J i x)) := by
  intro x y
  simp only [ofSCF_toRel, neg_le_neg_iff]

/-- Every social cost functional of the form `ofSCF C` satisfies Independence of Irrelevant
Alternatives. -/
lemma ofSCF_satisfiesIIA (C : (N → ℝ) → ℝ) : SatisfiesIIA (ofSCF (X := X) C) := by
  intro x y J J' h
  have hx : (fun i ↦ J i x) = (fun i ↦ J' i x) := funext fun i ↦ (h i).1
  have hy : (fun i ↦ J i y) = (fun i ↦ J' i y) := funext fun i ↦ (h i).2
  simp only [ofSCF_pref, hx, hy]

/-- If `C : (N → ℝ) → ℝ` is strictly monotone with respect to the pointwise order on `N → ℝ`,
then `ofSCF C` satisfies Strong Pareto. -/
lemma ofSCF_satisfiesStrongPareto_of_strictMono {C : (N → ℝ) → ℝ} (hC : StrictMono C) :
    SatisfiesStrongPareto (ofSCF (X := X) C) := by
  intro J x y hle hlt
  rw [ofSCF_strict]
  exact hC (Pi.lt_def.mpr ⟨hle, hlt⟩)

/-- Over a nonempty electorate, if `C : (N → ℝ) → ℝ` is strictly monotone with respect to the
pointwise order on `N → ℝ`, then `ofSCF C` satisfies Weak Pareto. -/
lemma ofSCF_satisfiesPareto_of_strictMono [Nonempty N] {C : (N → ℝ) → ℝ} (hC : StrictMono C) :
    SatisfiesPareto (ofSCF (X := X) C) :=
  (ofSCF_satisfiesStrongPareto_of_strictMono hC).satisfiesPareto

private lemma exists_pos_forall_abs_sub_lt_of_continuousAt {f : (N → ℝ) → ℝ} {u : N → ℝ}
    (hf : ContinuousAt f u) {b : ℝ} (hb : f u < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : N → ℝ, (∀ i, |w i - u i| < δ) → f w < b := by
  classical
  have hU : f ⁻¹' Set.Iio b ∈ nhds u := hf (Iio_mem_nhds hb)
  rw [nhds_pi] at hU
  obtain ⟨I, t, ht, hsub⟩ := Filter.mem_pi'.mp hU
  have hball : ∀ i : N, ∃ r : ℝ, 0 < r ∧ Metric.ball (u i) r ⊆ t i :=
    fun i ↦ Metric.mem_nhds_iff.mp (ht i)
  let r : N → ℝ := fun i ↦ Classical.choose (hball i)
  have hr : ∀ i : N, 0 < r i ∧ Metric.ball (u i) (r i) ⊆ t i :=
    fun i ↦ Classical.choose_spec (hball i)
  let S : Finset ℝ := insert 1 (I.image r)
  have hS : S.Nonempty := Finset.insert_nonempty 1 _
  refine ⟨S.min' hS, (Finset.lt_min'_iff S hS).mpr ?_, fun w hw ↦ hsub fun i hi ↦ ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxI
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxI
      exact (hr i).1
  · have hle : S.min' hS ≤ r i :=
      Finset.min'_le S (r i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hi))
    exact (hr i).2 (Metric.mem_ball.mpr (lt_of_lt_of_le (by simpa [Real.dist_eq] using hw i) hle))

/-- If `C : (N → ℝ) → ℝ` is continuous with respect to the product topology on `N → ℝ`, then
`ofSCF C` satisfies pairwise continuity. -/
lemma ofSCF_satisfiesPairwiseContinuity_of_continuous {C : (N → ℝ) → ℝ} (hC : Continuous C) :
    SatisfiesPairwiseContinuity (ofSCF (X := X) C) := by
  intro J x y hxy
  rw [ofSCF_strict] at hxy
  let u : N → ℝ := fun i ↦ J i x
  let v : N → ℝ := fun i ↦ J i y
  let m : ℝ := (C u + C v) / 2
  have hum : C u < m := by dsimp [m]; linarith
  have hmv : m < C v := by dsimp [m]; linarith
  obtain ⟨δ₁, hδ₁, hu_open⟩ :=
    exists_pos_forall_abs_sub_lt_of_continuousAt hC.continuousAt hum
  obtain ⟨δ₂, hδ₂, hv_open⟩ :=
    exists_pos_forall_abs_sub_lt_of_continuousAt hC.neg.continuousAt (neg_lt_neg hmv)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun J' hJ' ↦ ?_⟩
  rw [ofSCF_strict]
  have h1 : C (fun i ↦ J' i x) < m :=
    hu_open (fun i ↦ J' i x) fun i ↦ lt_of_lt_of_le (hJ' i).1 (min_le_left _ _)
  have h2 : m < C (fun i ↦ J' i y) :=
    neg_lt_neg_iff.mp (hv_open (fun i ↦ J' i y) fun i ↦ lt_of_lt_of_le (hJ' i).2 (min_le_right _ _))
  exact h1.trans h2

/-- If `C : (N → ℝ) → ℝ` is invariant under permutations of `N`, then `ofSCF C` satisfies
anonymity. -/
lemma ofSCF_satisfiesAnonymity {C : (N → ℝ) → ℝ}
    (hC : ∀ (π : Equiv.Perm N) (u : N → ℝ), C (u ∘ π) = C u) :
    SatisfiesAnonymity (ofSCF (X := X) C) := by
  intro π J J' hJ'
  ext x y
  have hx : (fun i ↦ J' i x) = (fun i ↦ J i x) ∘ π := funext fun i ↦ hJ' i x
  have hy : (fun i ↦ J' i y) = (fun i ↦ J i y) ∘ π := funext fun i ↦ hJ' i y
  simp only [ofSCF_toRel, hx, hy, hC]

end CanonicalConstructor

/-! ### Welfarism Representation Theorem -/

section WelfarismRepresentation

variable {X N : Type*}

private noncomputable def twoPointProfile (x _y : X) (u v : N → ℝ) : N → X → ℝ := by
  classical
  exact fun i w ↦ if w = x then u i else v i

private lemma twoPointProfile_left (x y : X) (u v : N → ℝ) (i : N) :
    twoPointProfile x y u v i x = u i := by classical simp [twoPointProfile]

private lemma twoPointProfile_right {x y : X} (hxy : x ≠ y) (u v : N → ℝ) (i : N) :
    twoPointProfile x y u v i y = v i := by classical simp [twoPointProfile, hxy.symm]

private noncomputable def threePointProfile (x y _z : X) (u v w : N → ℝ) : N → X → ℝ := by
  classical
  exact fun i t ↦ if t = x then u i else if t = y then v i else w i

private lemma threePointProfile_fst (x y z : X) (u v w : N → ℝ) (i : N) :
    threePointProfile x y z u v w i x = u i := by classical simp [threePointProfile]

private lemma threePointProfile_snd {x y : X} (hxy : x ≠ y) (z : X) (u v w : N → ℝ) (i : N) :
    threePointProfile x y z u v w i y = v i := by classical simp [threePointProfile, hxy.symm]

private lemma threePointProfile_thd {x y z : X} (hxz : x ≠ z) (hyz : y ≠ z)
    (u v w : N → ℝ) (i : N) : threePointProfile x y z u v w i z = w i := by
  classical simp [threePointProfile, hxz.symm, hyz.symm]

private lemma abs_add_half_sub_lt (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |(x + δ / 2) - x| < δ := by
  rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

private lemma abs_sub_half_sub_lt (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |(x - δ / 2) - x| < δ := by
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

private def relAt (F : SocialCostFunctional X N) (x y : X) (u v : N → ℝ) : Prop :=
  ∃ J : N → X → ℝ, (∀ i, J i x = u i) ∧ (∀ i, J i y = v i) ∧ F.pref J x y

private def strictAt (F : SocialCostFunctional X N) (x y : X) (u v : N → ℝ) : Prop :=
  relAt F x y u v ∧ ¬ relAt F y x v u

private lemma relAt_iff_pref {F : SocialCostFunctional X N} (hIIA : SatisfiesIIA F)
    {x y : X} {J : N → X → ℝ} {u v : N → ℝ}
    (hJx : ∀ i, J i x = u i) (hJy : ∀ i, J i y = v i) :
    relAt F x y u v ↔ F.pref J x y := by
  refine ⟨fun ⟨J', hJ'x, hJ'y, hpref⟩ ↦ ?_, fun hpref ↦ ⟨J, hJx, hJy, hpref⟩⟩
  exact (hIIA x y J' J (fun i ↦ ⟨(hJ'x i).trans (hJx i).symm,
    (hJ'y i).trans (hJy i).symm⟩)).mp hpref

private lemma strictAt_iff_strict {F : SocialCostFunctional X N} (hIIA : SatisfiesIIA F)
    {x y : X} {J : N → X → ℝ} {u v : N → ℝ}
    (hJx : ∀ i, J i x = u i) (hJy : ∀ i, J i y = v i) :
    strictAt F x y u v ↔ F.strict J x y := by
  rw [strictAt, relAt_iff_pref hIIA hJx hJy, relAt_iff_pref hIIA hJy hJx,
    SocialCostFunctional.strict_iff, SocialCostFunctional.pref_iff, SocialCostFunctional.pref_iff]

private lemma relAt_complete {F : SocialCostFunctional X N} (hIIA : SatisfiesIIA F)
    {x y : X} (hxy : x ≠ y) (u v : N → ℝ) :
    relAt F x y u v ∨ relAt F y x v u := by
  rw [relAt_iff_pref hIIA (twoPointProfile_left x y u v) (twoPointProfile_right hxy u v),
    relAt_iff_pref hIIA (twoPointProfile_right hxy u v) (twoPointProfile_left x y u v)]
  exact F.complete (twoPointProfile x y u v) x y

private lemma not_relAt_iff_strictAt {F : SocialCostFunctional X N} (hIIA : SatisfiesIIA F)
    {x y : X} (hxy : x ≠ y) (u v : N → ℝ) :
    ¬ relAt F x y u v ↔ strictAt F y x v u :=
  ⟨fun h ↦ ⟨(relAt_complete hIIA hxy u v).resolve_left h, h⟩, fun h ↦ h.2⟩

private lemma strictAt_of_lt {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) {x y : X} (hxy : x ≠ y) {u v : N → ℝ} (hlt : ∀ i, u i < v i) :
    strictAt F x y u v := by
  rw [strictAt_iff_strict hIIA (twoPointProfile_left x y u v) (twoPointProfile_right hxy u v)]
  exact hP (twoPointProfile x y u v) x y fun i ↦ by
    rw [twoPointProfile_left, twoPointProfile_right hxy]
    exact hlt i

private lemma strictAt_open {F : SocialCostFunctional X N} (hIIA : SatisfiesIIA F)
    (hPC : SatisfiesPairwiseContinuity F) {x y : X} (hxy : x ≠ y) {u v : N → ℝ}
    (h : strictAt F x y u v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u' v' : N → ℝ,
      (∀ i, |u' i - u i| < δ ∧ |v' i - v i| < δ) → strictAt F x y u' v' := by
  obtain ⟨δ, hδ, hJ'⟩ := hPC (twoPointProfile x y u v) x y
    ((strictAt_iff_strict hIIA (twoPointProfile_left x y u v)
      (twoPointProfile_right hxy u v)).mp h)
  refine ⟨δ, hδ, fun u' v' huv ↦ ?_⟩
  rw [strictAt_iff_strict hIIA (twoPointProfile_left x y u' v')
    (twoPointProfile_right hxy u' v')]
  exact hJ' (twoPointProfile x y u' v') fun i ↦ by
    rw [twoPointProfile_left, twoPointProfile_left,
      twoPointProfile_right hxy, twoPointProfile_right hxy]
    exact huv i

private lemma relAt_trans_triple {F : SocialCostFunctional X N} (hIIA : SatisfiesIIA F)
    {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) {u v w : N → ℝ}
    (huv : relAt F x y u v) (hvw : relAt F y z v w) : relAt F x z u w := by
  rw [relAt_iff_pref hIIA (threePointProfile_fst x y z u v w)
    (threePointProfile_thd hxz hyz u v w)]
  exact F.trans (threePointProfile x y z u v w) x y z
    ((relAt_iff_pref hIIA (threePointProfile_fst x y z u v w)
      (threePointProfile_snd hxy z u v w)).mp huv)
    ((relAt_iff_pref hIIA (threePointProfile_snd hxy z u v w)
      (threePointProfile_thd hxz hyz u v w)).mp hvw)

private lemma strictAt_trans_triple {F : SocialCostFunctional X N} (hIIA : SatisfiesIIA F)
    {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) {u v w : N → ℝ}
    (huv : strictAt F x y u v) (hvw : strictAt F y z v w) : strictAt F x z u w := by
  rw [strictAt_iff_strict hIIA (threePointProfile_fst x y z u v w)
    (threePointProfile_thd hxz hyz u v w)]
  exact F.strict_trans
    ((strictAt_iff_strict hIIA (threePointProfile_fst x y z u v w)
      (threePointProfile_snd hxy z u v w)).mp huv)
    ((strictAt_iff_strict hIIA (threePointProfile_snd hxy z u v w)
      (threePointProfile_thd hxz hyz u v w)).mp hvw)

private lemma strictAt_neutral_left {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) {u v : N → ℝ}
    (h : strictAt F x y u v) : strictAt F z y u v := by
  obtain ⟨δ, hδ, hopen⟩ := strictAt_open hIIA hPC hxy h
  have hxy' : strictAt F x y (fun i ↦ u i + δ / 2) v :=
    hopen _ v fun i ↦ ⟨abs_add_half_sub_lt (u i) hδ, by simp [hδ]⟩
  have hzx' : strictAt F z x u (fun i ↦ u i + δ / 2) :=
    strictAt_of_lt hP hIIA hxz.symm fun i ↦ lt_add_of_pos_right (u i) (half_pos hδ)
  exact strictAt_trans_triple hIIA hxz.symm hxy hyz.symm hzx' hxy'

private lemma strictAt_neutral_right {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) {u v : N → ℝ}
    (h : strictAt F x y u v) : strictAt F x z u v := by
  obtain ⟨δ, hδ, hopen⟩ := strictAt_open hIIA hPC hxy h
  have hxy' : strictAt F x y u (fun i ↦ v i - δ / 2) :=
    hopen u _ fun i ↦ ⟨by simp [hδ], abs_sub_half_sub_lt (v i) hδ⟩
  have hyz' : strictAt F y z (fun i ↦ v i - δ / 2) v :=
    strictAt_of_lt hP hIIA hyz fun i ↦ sub_lt_self (v i) (half_pos hδ)
  exact strictAt_trans_triple hIIA hxy hyz hxz hxy' hyz'

private lemma relAt_neutral_left {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (u v : N → ℝ) :
    relAt F x y u v ↔ relAt F z y u v := by
  rw [← not_iff_not, not_relAt_iff_strictAt hIIA hxy, not_relAt_iff_strictAt hIIA hyz.symm]
  exact ⟨strictAt_neutral_right hP hIIA hPC hxy.symm hxz hyz,
    strictAt_neutral_right hP hIIA hPC hyz hxz.symm hxy.symm⟩

private lemma relAt_neutral_right {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (u v : N → ℝ) :
    relAt F x y u v ↔ relAt F x z u v := by
  rw [← not_iff_not, not_relAt_iff_strictAt hIIA hxy, not_relAt_iff_strictAt hIIA hxz]
  exact ⟨strictAt_neutral_left hP hIIA hPC hxy.symm hxz hyz,
    strictAt_neutral_left hP hIIA hPC hxz.symm hxy hyz.symm⟩

private lemma relAt_eq_of_triple {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {x y : X} (hxy : x ≠ y) (u v : N → ℝ) :
    relAt F a b u v ↔ relAt F x y u v := by
  rcases eq_or_ne x b with rfl | hxb
  · have h1 : relAt F a x u v ↔ relAt F c x u v :=
      relAt_neutral_left hP hIIA hPC hab hbc hac u v
    have h2 : relAt F c x u v ↔ relAt F c a u v :=
      relAt_neutral_right hP hIIA hPC hbc.symm hab.symm hac.symm u v
    have h3 : relAt F c a u v ↔ relAt F x a u v :=
      relAt_neutral_left hP hIIA hPC hac.symm hab hbc.symm u v
    rw [h1, h2, h3]
    rcases eq_or_ne y a with rfl | hya
    · rfl
    · exact relAt_neutral_right hP hIIA hPC hab.symm hya.symm hxy u v
  · have h1 : relAt F a b u v ↔ relAt F x b u v := by
      rcases eq_or_ne x a with rfl | hxa
      · rfl
      · exact relAt_neutral_left hP hIIA hPC hab hxb.symm hxa.symm u v
    have h2 : relAt F x b u v ↔ relAt F x y u v := by
      rcases eq_or_ne y b with rfl | hyb
      · rfl
      · exact relAt_neutral_right hP hIIA hPC hxb hyb.symm hxy u v
    exact h1.trans h2

private lemma relAt_trans_base {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {u v w : N → ℝ} (huv : relAt F a b u v) (hvw : relAt F a b v w) :
    relAt F a b u w := by
  rw [relAt_eq_of_triple hP hIIA hPC hab hbc hac hbc] at hvw
  rw [relAt_eq_of_triple hP hIIA hPC hab hbc hac hac]
  exact relAt_trans_triple hIIA hab hbc hac huv hvw

private lemma relAt_mono {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {a b : X} (hab : a ≠ b) {u v : N → ℝ} (hle : ∀ i, u i ≤ v i) :
    relAt F a b u v := by
  by_contra hnot
  rw [not_relAt_iff_strictAt hIIA hab] at hnot
  obtain ⟨δ, hδ, hopen⟩ := strictAt_open hIIA hPC hab.symm hnot
  have h1 : strictAt F b a v (fun i ↦ u i - δ / 2) :=
    hopen v _ fun i ↦ ⟨by simp [hδ], abs_sub_half_sub_lt (u i) hδ⟩
  have h2 : strictAt F a b (fun i ↦ u i - δ / 2) v :=
    strictAt_of_lt hP hIIA hab fun i ↦ lt_of_lt_of_le (sub_lt_self (u i) (half_pos hδ)) (hle i)
  exact h1.2 h2.1

private lemma relAt_refl {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {a b : X} (hab : a ≠ b) (u : N → ℝ) : relAt F a b u u :=
  relAt_mono hP hIIA hPC hab fun _ ↦ le_rfl

private lemma relAt_pref_all {F : SocialCostFunctional X N} (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (J : N → X → ℝ) (x y : X) :
    relAt F a b (fun i ↦ J i x) (fun i ↦ J i y) ↔ F.pref J x y := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun _ ↦ F.refl J x, fun _ ↦ relAt_refl hP hIIA hPC hab (fun i ↦ J i x)⟩
  · rw [relAt_eq_of_triple hP hIIA hPC hab hbc hac hxy]
    exact relAt_iff_pref hIIA (fun _ ↦ rfl) (fun _ ↦ rfl)

private noncomputable def welfaristCost (F : SocialCostFunctional X N) (a b : X)
    (u : N → ℝ) : ℝ :=
  sSup { t : ℝ | relAt F a b (fun _ ↦ t) u }

private lemma welfaristCost_nonempty [Finite N] [Nonempty N]
    {F : SocialCostFunctional X N} (hP : SatisfiesPareto F) (hIIA : SatisfiesIIA F)
    {a b : X} (hab : a ≠ b) (u : N → ℝ) :
    { t : ℝ | relAt F a b (fun _ ↦ t) u }.Nonempty := by
  have := Fintype.ofFinite N
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  refine ⟨m - 1, (strictAt_of_lt hP hIIA hab fun i ↦ ?_).1⟩
  exact lt_of_lt_of_le (sub_lt_self m zero_lt_one) (Finset.inf'_le u (Finset.mem_univ i))

private lemma welfaristCost_bddAbove [Finite N] [Nonempty N]
    {F : SocialCostFunctional X N} (hP : SatisfiesPareto F) (hIIA : SatisfiesIIA F)
    {a b : X} (hab : a ≠ b) (u : N → ℝ) :
    BddAbove { t : ℝ | relAt F a b (fun _ ↦ t) u } := by
  have := Fintype.ofFinite N
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  refine ⟨M, fun t ht ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hstrict : strictAt F b a u (fun _ ↦ t) :=
    strictAt_of_lt hP hIIA hab.symm fun i ↦
      lt_of_le_of_lt (Finset.le_sup' u (Finset.mem_univ i)) hlt
  exact hstrict.2 ht

private lemma relAt_welfaristCost_right [Finite N] [Nonempty N]
    {F : SocialCostFunctional X N} (hP : SatisfiesPareto F) (hIIA : SatisfiesIIA F)
    (hPC : SatisfiesPairwiseContinuity F) {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u : N → ℝ) :
    relAt F a b u (fun _ ↦ welfaristCost F a b u) := by
  by_contra hnot
  rw [not_relAt_iff_strictAt hIIA hab] at hnot
  obtain ⟨δ, hδ, hopen⟩ := strictAt_open hIIA hPC hab.symm hnot
  let cu : ℝ := welfaristCost F a b u
  have hc : strictAt F b a (fun _ ↦ cu + δ / 2) u :=
    hopen (fun _ ↦ cu + δ / 2) u fun _ ↦ ⟨abs_add_half_sub_lt cu hδ, by simp [hδ]⟩
  have hc_ab : relAt F a b (fun _ ↦ cu + δ / 2) u :=
    (relAt_eq_of_triple hP hIIA hPC hab hbc hac hab.symm _ _).mpr hc.1
  have hle : cu + δ / 2 ≤ cu := le_csSup (welfaristCost_bddAbove hP hIIA hab u) hc_ab
  linarith

private lemma relAt_welfaristCost_left [Finite N] [Nonempty N]
    {F : SocialCostFunctional X N} (hP : SatisfiesPareto F) (hIIA : SatisfiesIIA F)
    (hPC : SatisfiesPairwiseContinuity F) {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u : N → ℝ) :
    relAt F a b (fun _ ↦ welfaristCost F a b u) u := by
  by_contra hnot
  rw [not_relAt_iff_strictAt hIIA hab] at hnot
  obtain ⟨δ, hδ, hopen⟩ := strictAt_open hIIA hPC hab.symm hnot
  let cu : ℝ := welfaristCost F a b u
  have hstrict : strictAt F b a u (fun _ ↦ cu - δ / 2) :=
    hopen u (fun _ ↦ cu - δ / 2) fun _ ↦ ⟨by simp [hδ], abs_sub_half_sub_lt cu hδ⟩
  obtain ⟨t, ht_mem, ht_gt⟩ :=
    exists_lt_of_lt_csSup (welfaristCost_nonempty hP hIIA hab u) (sub_lt_self cu (half_pos hδ))
  have hmono : relAt F a b (fun _ ↦ cu - δ / 2) (fun _ ↦ t) :=
    relAt_mono hP hIIA hPC hab fun _ ↦ ht_gt.le
  exact hstrict.2 (relAt_trans_base hP hIIA hPC hab hbc hac hmono ht_mem)

private lemma relAt_const_iff {F : SocialCostFunctional X N}
    (hP : SatisfiesPareto F) (hIIA : SatisfiesIIA F) (hPC : SatisfiesPairwiseContinuity F)
    {a b : X} (hab : a ≠ b) (s t : ℝ) :
    relAt F a b (fun _ ↦ s) (fun _ ↦ t) ↔ s ≤ t := by
  refine ⟨fun hst ↦ ?_, fun hst ↦ relAt_mono hP hIIA hPC hab fun _ ↦ hst⟩
  by_contra hlt
  push Not at hlt
  exact (strictAt_of_lt hP hIIA hab.symm fun _ ↦ hlt).2 hst

private lemma welfaristCost_const
    {F : SocialCostFunctional X N} (hP : SatisfiesPareto F) (hIIA : SatisfiesIIA F)
    (hPC : SatisfiesPairwiseContinuity F) {a b : X} (hab : a ≠ b) (t : ℝ) :
    welfaristCost F a b (fun _ ↦ t) = t := by
  have hset : { s : ℝ | relAt F a b (fun _ ↦ s) (fun _ ↦ t) } = Set.Iic t := by
    ext s
    exact relAt_const_iff hP hIIA hPC hab s t
  rw [welfaristCost, hset, csSup_Iic]

private lemma relAt_iff_welfaristCost_le [Finite N] [Nonempty N]
    {F : SocialCostFunctional X N} (hP : SatisfiesPareto F) (hIIA : SatisfiesIIA F)
    (hPC : SatisfiesPairwiseContinuity F) {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u v : N → ℝ) :
    relAt F a b u v ↔ welfaristCost F a b u ≤ welfaristCost F a b v := by
  rw [← relAt_const_iff hP hIIA hPC hab]
  refine ⟨fun huv ↦ ?_, fun hC ↦ ?_⟩
  · have h1 := relAt_trans_base hP hIIA hPC hab hbc hac
      (relAt_welfaristCost_left hP hIIA hPC hab hbc hac u) huv
    exact relAt_trans_base hP hIIA hPC hab hbc hac h1
      (relAt_welfaristCost_right hP hIIA hPC hab hbc hac v)
  · have h1 := relAt_trans_base hP hIIA hPC hab hbc hac
      (relAt_welfaristCost_right hP hIIA hPC hab hbc hac u) hC
    exact relAt_trans_base hP hIIA hPC hab hbc hac h1
      (relAt_welfaristCost_left hP hIIA hPC hab hbc hac v)

private lemma strictAt_iff_welfaristCost_lt [Finite N] [Nonempty N]
    {F : SocialCostFunctional X N} (hP : SatisfiesPareto F) (hIIA : SatisfiesIIA F)
    (hPC : SatisfiesPairwiseContinuity F) {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u v : N → ℝ) :
    strictAt F a b u v ↔ welfaristCost F a b u < welfaristCost F a b v := by
  rw [strictAt, ← relAt_eq_of_triple hP hIIA hPC hab hbc hac hab.symm v u,
    relAt_iff_welfaristCost_le hP hIIA hPC hab hbc hac u v,
    relAt_iff_welfaristCost_le hP hIIA hPC hab hbc hac v u, lt_iff_le_not_ge]

private lemma continuous_welfaristCost [Finite N] [Nonempty N]
    {F : SocialCostFunctional X N} (hP : SatisfiesPareto F) (hIIA : SatisfiesIIA F)
    (hPC : SatisfiesPairwiseContinuity F) {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Continuous (welfaristCost F a b) := by
  have := Fintype.ofFinite N
  rw [Metric.continuous_iff]
  intro u ε hε
  let cu : ℝ := welfaristCost F a b u
  have hlow : strictAt F a b (fun _ ↦ cu - ε / 2) u := by
    rw [strictAt_iff_welfaristCost_lt hP hIIA hPC hab hbc hac,
      welfaristCost_const hP hIIA hPC hab]
    exact sub_lt_self cu (half_pos hε)
  have hhigh : strictAt F a b u (fun _ ↦ cu + ε / 2) := by
    rw [strictAt_iff_welfaristCost_lt hP hIIA hPC hab hbc hac,
      welfaristCost_const hP hIIA hPC hab]
    exact lt_add_of_pos_right cu (half_pos hε)
  obtain ⟨δ₁, hδ₁, hopen₁⟩ := strictAt_open hIIA hPC hab hlow
  obtain ⟨δ₂, hδ₂, hopen₂⟩ := strictAt_open hIIA hPC hab hhigh
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
  rw [dist_pi_lt_iff (lt_min hδ₁ hδ₂)] at hw
  have h1 : strictAt F a b (fun _ ↦ cu - ε / 2) w :=
    hopen₁ (fun _ ↦ cu - ε / 2) w fun i ↦
      ⟨by simp [hδ₁], lt_of_lt_of_le (by simpa [Real.dist_eq] using hw i) (min_le_left _ _)⟩
  have h2 : strictAt F a b w (fun _ ↦ cu + ε / 2) :=
    hopen₂ w (fun _ ↦ cu + ε / 2) fun i ↦
      ⟨lt_of_lt_of_le (by simpa [Real.dist_eq] using hw i) (min_le_right _ _), by simp [hδ₂]⟩
  rw [strictAt_iff_welfaristCost_lt hP hIIA hPC hab hbc hac,
    welfaristCost_const hP hIIA hPC hab] at h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Welfarism Representation Theorem**: over a finite nonempty electorate `N` and an outcome
space `X` containing at least three pairwise distinct alternatives, every social cost functional
satisfying weak Pareto, Independence of Irrelevant Alternatives, and pairwise continuity is
represented by a continuous, diagonally normalized social cost aggregator `C : (N → ℝ) → ℝ`. -/
theorem exists_continuous_scf_of_welfarist {X N : Type*} [Finite N] [Nonempty N]
    (hX : ∃ a b c : X, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (F : SocialCostFunctional X N)
    (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F)
    (hPC : SatisfiesPairwiseContinuity F) :
    ∃ C : (N → ℝ) → ℝ,
      Continuous C ∧
      (∀ t : ℝ, C (fun _ ↦ t) = t) ∧
      (∀ (J : N → X → ℝ) (x y : X), F.pref J x y ↔ C (fun i ↦ J i x) ≤ C (fun i ↦ J i y)) := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hX
  refine ⟨welfaristCost F a b,
    continuous_welfaristCost hP hIIA hPC hab hbc hac,
    welfaristCost_const hP hIIA hPC hab,
    fun J x y ↦ ?_⟩
  rw [← relAt_pref_all hP hIIA hPC hab hbc hac J x y]
  exact relAt_iff_welfaristCost_le hP hIIA hPC hab hbc hac _ _

/-- Corollary of `exists_continuous_scf_of_welfarist` expressed in terms of `ofSCF` and
`Order.RepresentsPreference`. -/
theorem exists_continuous_representsPreference_of_welfarist {X N : Type*} [Finite N] [Nonempty N]
    (hX : ∃ a b c : X, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (F : SocialCostFunctional X N)
    (hP : SatisfiesPareto F)
    (hIIA : SatisfiesIIA F)
    (hPC : SatisfiesPairwiseContinuity F) :
    ∃ C : (N → ℝ) → ℝ,
      Continuous C ∧
      (∀ t : ℝ, C (fun _ ↦ t) = t) ∧
      F = ofSCF C ∧
      (∀ J : N → X → ℝ, Order.RepresentsPreference (F.toRel J) (fun x ↦ - C (fun i ↦ J i x))) := by
  obtain ⟨C, hC_cont, hC_diag, hC_rep⟩ := exists_continuous_scf_of_welfarist hX F hP hIIA hPC
  refine ⟨C, hC_cont, hC_diag, ?_, fun J x y ↦ ?_⟩
  · ext J x y
    rw [← SocialCostFunctional.pref_iff, hC_rep J x y, ofSCF_toRel]
  · simp only [neg_le_neg_iff]
    exact hC_rep J x y

end WelfarismRepresentation

/-! ### Sharpness counterexamples and concrete witnesses -/

section CounterexamplesAndWitnesses

/-- When the electorate `N` is empty and `X` is nonempty, no social cost functional can satisfy
weak Pareto. -/
theorem not_satisfiesPareto_of_isEmpty {X N : Type*} [IsEmpty N] [Nonempty X]
    (F : SocialCostFunctional X N) : ¬ SatisfiesPareto F := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro hP
  let J : N → X → ℝ := fun i ↦ IsEmpty.elim ‹IsEmpty N› i
  exact F.strict_irrefl J x (hP J x x fun i ↦ IsEmpty.elim ‹IsEmpty N› i)

private noncomputable def cyclePhi (u v : Fin 2 → ℝ) : ℝ :=
  (u 0 - v 0) + (u 1 - v 1) + (u 0 - v 0) * (u 1 + v 1) / (1 + (u 1 + v 1) ^ 2)

private lemma cyclePhi_neg (u v : Fin 2 → ℝ) : cyclePhi v u = - cyclePhi u v := by
  simp only [cyclePhi]
  ring

private lemma cyclePhi_pareto {u v : Fin 2 → ℝ} (h0 : u 0 < v 0) (h1 : u 1 < v 1) :
    cyclePhi u v < 0 := by
  let a : ℝ := u 1 + v 1
  have hden : 0 < 1 + a ^ 2 := by positivity
  have ha_sq : -a ≤ (1 + a ^ 2) / 2 := by linarith [sq_nonneg (a + 1)]
  have ha_div : -a / (1 + a ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    linarith
  have hmul : (u 0 - v 0) * a / (1 + a ^ 2) ≤ (v 0 - u 0) * (1 / 2) := by
    have heq : (u 0 - v 0) * a / (1 + a ^ 2) = (v 0 - u 0) * (-a / (1 + a ^ 2)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left ha_div (by linarith)
  change (u 0 - v 0) + (u 1 - v 1) + (u 0 - v 0) * a / (1 + a ^ 2) < 0
  linarith

private lemma continuous_cyclePhi :
    Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ cyclePhi p.1 p.2) := by
  have h0 : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have h1 : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1) :=
    (continuous_apply 1).comp continuous_fst
  have g0 : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0) :=
    (continuous_apply 0).comp continuous_snd
  have g1 : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1) :=
    (continuous_apply 1).comp continuous_snd
  exact ((h0.sub g0).add (h1.sub g1)).add
    (((h0.sub g0).mul (h1.add g1)).div (continuous_const.add ((h1.add g1).pow 2))
      fun p ↦ by positivity)

private noncomputable def twoOutcomeCounterexample : SocialCostFunctional (Fin 2) (Fin 2) where
  relSet J := { p | cyclePhi (fun i ↦ J i p.1) (fun i ↦ J i p.2) ≤ 0 }
  complete' J x y := by
    rcases le_total (cyclePhi (fun i ↦ J i x) (fun i ↦ J i y)) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (show cyclePhi (fun i ↦ J i y) (fun i ↦ J i x) ≤ 0 by
        rw [cyclePhi_neg]; linarith)
  trans' J x y z hxy hyz := by
    rcases eq_or_ne x y with rfl | hxy'
    · exact hyz
    · rcases eq_or_ne y z with rfl | hyz'
      · exact hxy
      · have hxz : x = z := Fin.ext (by omega)
        subst hxz
        simp [cyclePhi]

@[simp]
private lemma twoOutcomeCounterexample_toRel (J : Fin 2 → Fin 2 → ℝ) (x y : Fin 2) :
    twoOutcomeCounterexample.toRel J x y ↔ cyclePhi (fun i ↦ J i x) (fun i ↦ J i y) ≤ 0 :=
  Iff.rfl

private lemma twoOutcomeCounterexample_strict (J : Fin 2 → Fin 2 → ℝ) (x y : Fin 2) :
    twoOutcomeCounterexample.strict J x y ↔ cyclePhi (fun i ↦ J i x) (fun i ↦ J i y) < 0 := by
  rw [SocialCostFunctional.strict_iff, twoOutcomeCounterexample_toRel,
    twoOutcomeCounterexample_toRel, cyclePhi_neg]
  exact ⟨fun h ↦ by have := h.2; linarith, fun h ↦ ⟨h.le, by linarith⟩⟩

/-- Sharpness of the three-outcome hypothesis in `exists_continuous_scf_of_welfarist`:
when `X = Fin 2` and `N = Fin 2`, there exists a social cost functional satisfying weak Pareto,
IIA, and pairwise continuity that admits no real-valued welfarist representation. -/
theorem exists_not_representable_of_two_outcomes :
    ∃ F : SocialCostFunctional (Fin 2) (Fin 2),
      SatisfiesPareto F ∧ SatisfiesIIA F ∧ SatisfiesPairwiseContinuity F ∧
      ¬ ∃ C : (Fin 2 → ℝ) → ℝ, ∀ J x y, F.pref J x y ↔ C (fun i ↦ J i x) ≤ C (fun i ↦ J i y) := by
  refine ⟨twoOutcomeCounterexample, ?_, ?_, ?_, ?_⟩
  · intro J x y hlt
    rw [twoOutcomeCounterexample_strict]
    exact cyclePhi_pareto (hlt 0) (hlt 1)
  · intro x y J J' h
    have hx : (fun i ↦ J i x) = (fun i ↦ J' i x) := funext fun i ↦ (h i).1
    have hy : (fun i ↦ J i y) = (fun i ↦ J' i y) := funext fun i ↦ (h i).2
    simp only [SocialCostFunctional.pref_iff, twoOutcomeCounterexample_toRel, hx, hy]
  · intro J x y hxy
    rw [twoOutcomeCounterexample_strict] at hxy
    have hopen : IsOpen { p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | cyclePhi p.1 p.2 < 0 } :=
      continuous_cyclePhi.isOpen_preimage _ isOpen_Iio
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen
      ((fun i ↦ J i x), (fun i ↦ J i y)) hxy
    refine ⟨δ, hδ, fun J' hJ' ↦ ?_⟩
    rw [twoOutcomeCounterexample_strict]
    have hdist : dist ((fun i ↦ J' i x), (fun i ↦ J' i y))
        ((fun i ↦ J i x), (fun i ↦ J i y)) < δ := by
      rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, dist_pi_lt_iff hδ]
      exact ⟨fun i ↦ by simpa [Real.dist_eq] using (hJ' i).1,
        fun i ↦ by simpa [Real.dist_eq] using (hJ' i).2⟩
    exact hball hdist
  · rintro ⟨C, hC⟩
    let u : Fin 2 → ℝ := ![9 / 4, -1]
    let v : Fin 2 → ℝ := ![1 / 2, 0]
    let w : Fin 2 → ℝ := ![0, 1]
    have huv : cyclePhi u v < 0 := by
      simp only [cyclePhi, u, v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hvw : cyclePhi v w < 0 := by
      simp only [cyclePhi, v, w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hwu : cyclePhi w u < 0 := by
      simp only [cyclePhi, w, u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hlt_of : ∀ a b : Fin 2 → ℝ, cyclePhi a b < 0 → C a < C b := by
      intro a b hab
      let J : Fin 2 → Fin 2 → ℝ := fun i x ↦ if x = 0 then a i else b i
      have h0 : (fun i ↦ J i 0) = a := funext fun i ↦ by simp [J]
      have h1 : (fun i ↦ J i 1) = b := funext fun i ↦ by simp [J]
      have hst : twoOutcomeCounterexample.strict J 0 1 := by
        rw [twoOutcomeCounterexample_strict, h0, h1]
        exact hab
      have hp1 := (hC J 0 1).mp hst.1
      have hp2 : ¬ C b ≤ C a := fun hle ↦ hst.2 ((hC J 1 0).mpr (by simpa [h0, h1] using hle))
      rw [h0, h1] at hp1
      exact lt_of_le_not_ge hp1 hp2
    have h1 := hlt_of u v huv
    have h2 := hlt_of v w hvw
    have h3 := hlt_of w u hwu
    linarith

private def lexCostRel (u v : Fin 2 → ℝ) : Prop :=
  u 0 < v 0 ∨ (u 0 = v 0 ∧ u 1 ≤ v 1)

private def lexicographicSCF : SocialCostFunctional ℝ (Fin 2) where
  relSet J := { p | lexCostRel (fun i ↦ J i p.1) (fun i ↦ J i p.2) }
  complete' J x y := by
    rcases lt_trichotomy (J 0 x) (J 0 y) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (J 1 x) (J 1 y) with h1 | h1
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
    · exact Or.inr (Or.inl h)
  trans' J x y z hxy hyz := by
    rcases hxy with hxy | ⟨hxy0, hxy1⟩ <;> rcases hyz with hyz | ⟨hyz0, hyz1⟩
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inl (by rw [← hyz0]; exact hxy)
    · exact Or.inl (by rw [hxy0]; exact hyz)
    · exact Or.inr ⟨hxy0.trans hyz0, hxy1.trans hyz1⟩

@[simp]
private lemma lexicographicSCF_toRel (J : Fin 2 → ℝ → ℝ) (x y : ℝ) :
    lexicographicSCF.toRel J x y ↔ lexCostRel (fun i ↦ J i x) (fun i ↦ J i y) :=
  Iff.rfl

/-- Sharpness of pairwise continuity in `exists_continuous_scf_of_welfarist`:
the lexicographic social cost functional on `ℝ` with two individuals satisfies weak Pareto and
IIA, yet admits no real-valued welfarist representation. -/
theorem exists_not_representable_lexicographic :
    ∃ F : SocialCostFunctional ℝ (Fin 2),
      SatisfiesPareto F ∧ SatisfiesIIA F ∧
      ¬ ∃ C : (Fin 2 → ℝ) → ℝ, ∀ J x y, F.pref J x y ↔ C (fun i ↦ J i x) ≤ C (fun i ↦ J i y) := by
  refine ⟨lexicographicSCF, ?_, ?_, ?_⟩
  · intro J x y hlt
    rw [SocialCostFunctional.strict_iff]
    refine ⟨Or.inl (hlt 0), ?_⟩
    rintro (h | ⟨h0, _⟩)
    · exact lt_asymm (hlt 0) h
    · exact (hlt 0).ne h0.symm
  · intro x y J J' h
    have hx : (fun i ↦ J i x) = (fun i ↦ J' i x) := funext fun i ↦ (h i).1
    have hy : (fun i ↦ J i y) = (fun i ↦ J' i y) := funext fun i ↦ (h i).2
    simp only [SocialCostFunctional.pref_iff, lexicographicSCF_toRel, hx, hy]
  · rintro ⟨C, hC⟩
    let mkJ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ → ℝ := fun a b i x ↦
      if x = 0 then a i else b i
    have hmk0 : ∀ a b, (fun i ↦ mkJ a b i 0) = a := fun a b ↦ funext fun i ↦ by simp [mkJ]
    have hmk1 : ∀ a b, (fun i ↦ mkJ a b i 1) = b :=
      fun a b ↦ funext fun i ↦ by simp [mkJ, one_ne_zero]
    have hle_lex : ∀ a b, lexCostRel a b → C a ≤ C b := fun a b hab ↦ by
      have hp := (hC (mkJ a b) 0 1).mp (by
        rw [SocialCostFunctional.pref_iff, lexicographicSCF_toRel, hmk0, hmk1]
        exact hab)
      rwa [hmk0, hmk1] at hp
    have hlt : ∀ t : ℝ, C ![t, 0] < C ![t, 1] := fun t ↦ by
      refine lt_of_le_not_ge (hle_lex ![t, 0] ![t, 1] (Or.inr ⟨rfl, zero_le_one⟩)) fun hge ↦ ?_
      have hp := (hC (mkJ ![t, 0] ![t, 1]) 1 0).mpr (by simpa [hmk0, hmk1] using hge)
      simp only [SocialCostFunctional.pref_iff, lexicographicSCF_toRel, hmk0, hmk1] at hp
      rcases hp with h | ⟨_, h10⟩
      · exact lt_irrefl t h
      · exact not_le_of_gt zero_lt_one h10
    let f : ℝ → ℚ := fun t ↦ Classical.choose (exists_rat_btwn (hlt t))
    have hf : ∀ t : ℝ, C ![t, 0] < (f t : ℝ) ∧ (f t : ℝ) < C ![t, 1] :=
      fun t ↦ Classical.choose_spec (exists_rat_btwn (hlt t))
    have hmono : StrictMono f := fun s t hst ↦
      Rat.cast_lt.mp ((hf s).2.trans_le ((hle_lex ![s, 1] ![t, 0] (Or.inl hst)).trans (hf t).1.le))
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hmono.injective.countable)

-- Joint positive witness on outcome space `Fin 3` and two-person electorate `Fin 2`:
-- the utilitarian sum aggregator `u ↦ u 0 + u 1` satisfies strong Pareto, weak Pareto, IIA,
-- pairwise continuity, anonymity, and non-dictatorship.
example :
    ∃ F : SocialCostFunctional (Fin 3) (Fin 2),
      SatisfiesStrongPareto F ∧ SatisfiesPareto F ∧ SatisfiesIIA F ∧
      SatisfiesPairwiseContinuity F ∧ SatisfiesAnonymity F ∧ IsNonDictatorial F := by
  let C : (Fin 2 → ℝ) → ℝ := fun u ↦ u 0 + u 1
  have hC_mono : StrictMono C := by
    intro u v huv
    rcases Pi.lt_def.mp huv with ⟨hle, i, hlt⟩
    fin_cases i
    · exact add_lt_add_of_lt_of_le hlt (hle 1)
    · exact add_lt_add_of_le_of_lt (hle 0) hlt
  have hC_cont : Continuous C := (continuous_apply 0).add (continuous_apply 1)
  have hC_anon : ∀ (π : Equiv.Perm (Fin 2)) (u : Fin 2 → ℝ), C (u ∘ π) = C u := by
    intro π u
    simp only [C, Function.comp_apply]
    rw [← Fin.sum_univ_two (fun i ↦ u (π i)), Equiv.sum_comp π u, Fin.sum_univ_two]
  refine ⟨ofSCF C,
    ofSCF_satisfiesStrongPareto_of_strictMono hC_mono,
    ofSCF_satisfiesPareto_of_strictMono hC_mono,
    ofSCF_satisfiesIIA C,
    ofSCF_satisfiesPairwiseContinuity_of_continuous hC_cont,
    ofSCF_satisfiesAnonymity hC_anon,
    fun i₀ hdict ↦ ?_⟩
  let J : Fin 2 → Fin 3 → ℝ := fun i x ↦
    if i = i₀ then (if x = 0 then 0 else 1) else (if x = 0 then 2 else 0)
  have hlt_i₀ : J i₀ 0 < J i₀ 1 := by simp [J]
  have hstrict := hdict J 0 1 hlt_i₀
  rw [ofSCF_strict] at hstrict
  fin_cases i₀ <;> simp [C, J] at hstrict

end CounterexamplesAndWitnesses

end PaperLib.SocialChoice
