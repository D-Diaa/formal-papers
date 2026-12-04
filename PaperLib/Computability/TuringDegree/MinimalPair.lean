/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Simple.EffectiveSimple
public import PaperLib.Computability.Simple.MaximalSet
public import PaperLib.Computability.TuringDegree.CEDegree

import PaperLib.Computability.TuringDegree.LachlanYates.AgreementInterpolation
import PaperLib.Computability.TuringDegree.LachlanYates.ModulusInterpolation

/-!
# Minimal Pairs, Set-Degree Greatest Lower Bounds, and Lachlan's 1966 Theorems

This module develops minimal pairs of Turing degrees, relativized minimal pairs, greatest lower
bounds in the poset of total (set) Turing degrees, and Lachlan's two $\mathbf{0}''$ priority
theorems from 1966:

1. **Minimal pairs and set-degree greatest lower bounds**: defines minimal pairs relative to an
   oracle `A` (`PaperLib.Set.IsMinimalPairIn`), unrelativized minimal pairs
   (`PaperLib.Set.IsMinimalPair`), and greatest lower bounds among set Turing degrees
   (`PaperLib.Set.IsSetDegreeGLB`); proves symmetry, congruence under `≡ᵀ`, uniqueness up to `≡ᵀ`,
   equivalence with `IsGLB` in `{d : TuringDegree // d.IsTotal}`, bridges between
   `IsMinimalPairIn A U V` and `IsSetDegreeGLB (U.join A) (V.join A) A`, and Turing
   incomparability of minimal pairs.
2. **Base cases and hypothesis sharpness**: proves comparable and computable base cases for
   set-degree greatest lower bounds, shows via `(∅ : Set ℕ).jump.jump` that dropping the c.e.
   hypothesis in Lachlan's greatest-lower-bound theorem fails, and shows that replacing maximal
   c.e. sets by effectively simple c.e. sets such as Post's simple set refutes the minimal-pair
   property.
3. **Lachlan's 1966 minimal-pair and greatest-lower-bound theorems**: proves Lachlan's
   relativized maximal minimal-pair theorem via an `A`-computable priority-tree complement-marker
   machine and Lachlan's c.e. greatest-lower-bound theorem via agreement-stage modulus
   interpolation, together with their unrelativized and explicit-witness corollaries.

## Main definitions

* `PaperLib.Set.IsMinimalPairIn`: `(U, V)` is a minimal pair relative to oracle `A`.
* `PaperLib.Set.IsMinimalPair`: `(U, V)` is an unrelativized minimal pair.
* `PaperLib.Set.IsSetDegreeGLB`: `A` is a greatest lower bound of `U` and `V` among set Turing
  degrees.

## Main results

* `PaperLib.Set.isMinimalPairIn_empty_iff`, `PaperLib.Set.isMinimalPairIn_congr`,
  `PaperLib.Set.isMinimalPair_congr`, `PaperLib.Set.isSetDegreeGLB_congr`,
  `PaperLib.Set.IsSetDegreeGLB.turingEquivalent`,
  `PaperLib.Set.isSetDegreeGLB_iff_isGLB_subtype_isTotal`,
  `PaperLib.Set.isMinimalPairIn_iff_isSetDegreeGLB_join`,
  `PaperLib.Set.isMinimalPair_iff_isSetDegreeGLB_empty`,
  `PaperLib.Set.IsMinimalPairIn.not_turingReducible_join_left`,
  `PaperLib.Set.IsMinimalPair.not_turingReducible_left`: order-theoretic characterization,
  uniqueness, and Turing incomparability.
* `PaperLib.Set.isSetDegreeGLB_left_of_turingReducible`,
  `PaperLib.Set.isCE_of_rePred_of_turingReducible_isSetDegreeGLB`,
  `PaperLib.Set.isSetDegreeGLB_empty_of_computablePred`,
  `PaperLib.Set.isSetDegreeGLB_jump_jump_empty`,
  `PaperLib.Set.exists_isSetDegreeGLB_and_not_isCE`,
  `PaperLib.Set.not_isMinimalPair_of_effectivelySimple`,
  `PaperLib.Set.not_isMinimalPair_postSimpleSet`: base cases and hypothesis-sharpness
  counterexamples.
* `PaperLib.Set.lachlan_exists_isMaximalIn_isMinimalPairIn`,
  `PaperLib.Set.lachlan_isCE_of_rePred_of_isSetDegreeGLB`,
  `PaperLib.Set.lachlan_exists_isCEMaximal_isMinimalPair`,
  `PaperLib.Set.lachlan_exists_rePred_turingEquivalent_of_isSetDegreeGLB`: Lachlan's 1966
  minimal-pair and c.e. greatest-lower-bound theorems and corollaries.

## References

* A. H. Lachlan, "Lower bounds for pairs of recursively enumerable degrees",
  *Proc. London Math. Soc.* (3) **16** (1966), 537–569 (`doi:10.1112/plms/s3-16.1.537`).
* C. E. M. Yates, "A minimal pair of recursively enumerable degrees", *J. Symbolic Logic* **31**
  (1966), 159–168 (`doi:10.2307/2269807`).
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic,
  Springer-Verlag, Berlin, 1987 (`doi:10.1007/978-3-662-02460-7`, `ISBN 3-540-15299-7`).
* P. Odifreddi, *Classical Recursion Theory*, Vol. II, Studies in Logic and the Foundations of
  Mathematics **143**, North-Holland, Amsterdam, 1999 (`doi:10.1016/s0049-237x(99)x8037-2`).
* M. Lerman, *Degrees of Unsolvability*, Perspectives in Mathematical Logic, Springer-Verlag,
  Berlin, 1983 (`doi:10.1007/978-3-662-21755-9`).
* R. M. Smullyan, "Effectively simple sets", *Proc. Amer. Math. Soc.* **15** (1964), 893–895
  (`doi:10.1090/s0002-9939-1964-0180485-7`).
-/

public section

open scoped Computability

namespace PaperLib.Set

/-! ### Private parity-join helpers -/

private lemma join_turingReducible_mono {U₁ U₂ A₁ A₂ : Set ℕ}
    (hU : U₁.oracle ≤ᵀ U₂.oracle) (hA : A₁.oracle ≤ᵀ A₂.oracle) :
    (U₁.join A₁).oracle ≤ᵀ (U₂.join A₂).oracle :=
  Set.join_turingReducible (hU.trans Set.turingReducible_join_left)
    (hA.trans Set.turingReducible_join_right)

private lemma turingEquivalent_join_empty (U : Set ℕ) :
    (U.join ∅).oracle ≡ᵀ U.oracle :=
  ⟨Set.join_turingReducible .rfl (Set.empty_turingReducible U.oracle),
    Set.turingReducible_join_left⟩

/-! ### Minimal pairs relative to an oracle and unrelativized minimal pairs -/

/-- A pair `(U, V)` of subsets of `ℕ` is a **minimal pair relative to `A`**
(`PaperLib.Set.IsMinimalPairIn A U V`) if neither `U` nor `V` is Turing reducible to `A`, and
every set `X : Set ℕ` reducible to both `U.join A` and `V.join A` is already Turing reducible to
`A`. -/
def IsMinimalPairIn (A U V : Set ℕ) : Prop :=
  ¬ (U.oracle ≤ᵀ A.oracle) ∧ ¬ (V.oracle ≤ᵀ A.oracle) ∧
    ∀ X : Set ℕ, X.oracle ≤ᵀ (U.join A).oracle → X.oracle ≤ᵀ (V.join A).oracle →
      X.oracle ≤ᵀ A.oracle

/-- Definitional unfolding of `PaperLib.Set.IsMinimalPairIn`. -/
theorem isMinimalPairIn_def (A U V : Set ℕ) :
    IsMinimalPairIn A U V =
      (¬ (U.oracle ≤ᵀ A.oracle) ∧ ¬ (V.oracle ≤ᵀ A.oracle) ∧
        ∀ X : Set ℕ, X.oracle ≤ᵀ (U.join A).oracle → X.oracle ≤ᵀ (V.join A).oracle →
          X.oracle ≤ᵀ A.oracle) := by rfl

/-- Equivalence characterization of `PaperLib.Set.IsMinimalPairIn`. -/
theorem isMinimalPairIn_iff {A U V : Set ℕ} :
    IsMinimalPairIn A U V ↔
      ¬ (U.oracle ≤ᵀ A.oracle) ∧ ¬ (V.oracle ≤ᵀ A.oracle) ∧
        ∀ X : Set ℕ, X.oracle ≤ᵀ (U.join A).oracle → X.oracle ≤ᵀ (V.join A).oracle →
          X.oracle ≤ᵀ A.oracle := Iff.rfl

/-- First non-reducibility projection of `PaperLib.Set.IsMinimalPairIn`. -/
theorem IsMinimalPairIn.not_turingReducible_oracle_left {A U V : Set ℕ}
    (h : IsMinimalPairIn A U V) : ¬ (U.oracle ≤ᵀ A.oracle) := h.1

/-- Second non-reducibility projection of `PaperLib.Set.IsMinimalPairIn`. -/
theorem IsMinimalPairIn.not_turingReducible_oracle_right {A U V : Set ℕ}
    (h : IsMinimalPairIn A U V) : ¬ (V.oracle ≤ᵀ A.oracle) := h.2.1

/-- Lower-bound interpolation property of `PaperLib.Set.IsMinimalPairIn`: any set `X` Turing
reducible to both `U.join A` and `V.join A` is Turing reducible to `A`. -/
theorem IsMinimalPairIn.turingReducible_of_join {A U V : Set ℕ}
    (h : IsMinimalPairIn A U V) {X : Set ℕ}
    (hU : X.oracle ≤ᵀ (U.join A).oracle) (hV : X.oracle ≤ᵀ (V.join A).oracle) :
    X.oracle ≤ᵀ A.oracle :=
  h.2.2 X hU hV

/-- Symmetry of minimal pairs relative to `A`. -/
theorem IsMinimalPairIn.symm {A U V : Set ℕ} (h : IsMinimalPairIn A U V) :
    IsMinimalPairIn A V U :=
  ⟨h.2.1, h.1, fun X hV hU ↦ h.2.2 X hU hV⟩

/-- Commutativity of `PaperLib.Set.IsMinimalPairIn` in the pair `(U, V)`. -/
theorem isMinimalPairIn_comm {A U V : Set ℕ} :
    IsMinimalPairIn A U V ↔ IsMinimalPairIn A V U :=
  ⟨IsMinimalPairIn.symm, IsMinimalPairIn.symm⟩

/-- Forward invariance of `PaperLib.Set.IsMinimalPairIn` under Turing equivalence in all three set
arguments. -/
theorem IsMinimalPairIn.congr {A₁ A₂ U₁ U₂ V₁ V₂ : Set ℕ}
    (h : IsMinimalPairIn A₁ U₁ V₁) (hA : A₁.oracle ≡ᵀ A₂.oracle)
    (hU : U₁.oracle ≡ᵀ U₂.oracle) (hV : V₁.oracle ≡ᵀ V₂.oracle) :
    IsMinimalPairIn A₂ U₂ V₂ :=
  ⟨fun hle ↦ h.1 (hU.1.trans (hle.trans hA.2)),
    fun hle ↦ h.2.1 (hV.1.trans (hle.trans hA.2)),
    fun X hXU hXV ↦
      (h.2.2 X (hXU.trans (join_turingReducible_mono hU.2 hA.2))
        (hXV.trans (join_turingReducible_mono hV.2 hA.2))).trans hA.1⟩

/-- Equivalence of `PaperLib.Set.IsMinimalPairIn` under Turing equivalence in all three
arguments. -/
theorem isMinimalPairIn_congr {A₁ A₂ U₁ U₂ V₁ V₂ : Set ℕ}
    (hA : A₁.oracle ≡ᵀ A₂.oracle) (hU : U₁.oracle ≡ᵀ U₂.oracle)
    (hV : V₁.oracle ≡ᵀ V₂.oracle) :
    IsMinimalPairIn A₁ U₁ V₁ ↔ IsMinimalPairIn A₂ U₂ V₂ :=
  ⟨fun h ↦ h.congr hA hU hV, fun h ↦ h.congr hA.symm hU.symm hV.symm⟩

/-- A pair `(U, V)` of subsets of `ℕ` is a **minimal pair** (`PaperLib.Set.IsMinimalPair U V`) if
both `U` and `V` are noncomputable and every set `X : Set ℕ` Turing reducible to both `U` and `V`
is computable. -/
def IsMinimalPair (U V : Set ℕ) : Prop :=
  ¬ ComputablePred (· ∈ U) ∧ ¬ ComputablePred (· ∈ V) ∧
    ∀ X : Set ℕ, X.oracle ≤ᵀ U.oracle → X.oracle ≤ᵀ V.oracle → ComputablePred (· ∈ X)

/-- Definitional unfolding of `PaperLib.Set.IsMinimalPair`. -/
theorem isMinimalPair_def (U V : Set ℕ) :
    IsMinimalPair U V =
      (¬ ComputablePred (· ∈ U) ∧ ¬ ComputablePred (· ∈ V) ∧
        ∀ X : Set ℕ, X.oracle ≤ᵀ U.oracle → X.oracle ≤ᵀ V.oracle →
          ComputablePred (· ∈ X)) := by rfl

/-- Equivalence characterization of `PaperLib.Set.IsMinimalPair`. -/
theorem isMinimalPair_iff {U V : Set ℕ} :
    IsMinimalPair U V ↔
      ¬ ComputablePred (· ∈ U) ∧ ¬ ComputablePred (· ∈ V) ∧
        ∀ X : Set ℕ, X.oracle ≤ᵀ U.oracle → X.oracle ≤ᵀ V.oracle →
          ComputablePred (· ∈ X) := Iff.rfl

/-- First noncomputability projection of `PaperLib.Set.IsMinimalPair`. -/
theorem IsMinimalPair.not_computablePred_left {U V : Set ℕ} (h : IsMinimalPair U V) :
    ¬ ComputablePred (· ∈ U) := h.1

/-- Second noncomputability projection of `PaperLib.Set.IsMinimalPair`. -/
theorem IsMinimalPair.not_computablePred_right {U V : Set ℕ} (h : IsMinimalPair U V) :
    ¬ ComputablePred (· ∈ V) := h.2.1

/-- Any set `X` Turing reducible to both halves of a minimal pair is computable. -/
theorem IsMinimalPair.computablePred_of_turingReducible {U V : Set ℕ}
    (h : IsMinimalPair U V) {X : Set ℕ}
    (hU : X.oracle ≤ᵀ U.oracle) (hV : X.oracle ≤ᵀ V.oracle) :
    ComputablePred (· ∈ X) :=
  h.2.2 X hU hV

/-- A pair `(U, V)` is a minimal pair relative to `∅` if and only if `(U, V)` is an
unrelativized minimal pair. -/
@[simp, grind =] theorem isMinimalPairIn_empty_iff {U V : Set ℕ} :
    IsMinimalPairIn ∅ U V ↔ IsMinimalPair U V := by
  rw [isMinimalPairIn_iff, isMinimalPair_iff]
  refine ⟨fun ⟨hU, hV, hall⟩ ↦ ?_, fun ⟨hU, hV, hall⟩ ↦ ?_⟩
  · refine ⟨fun hc ↦ hU ((U.turingReducible_empty_iff).mpr hc),
      fun hc ↦ hV ((V.turingReducible_empty_iff).mpr hc), fun X hXU hXV ↦ ?_⟩
    exact (X.turingReducible_empty_iff).mp
      (hall X (hXU.trans Set.turingReducible_join_left)
        (hXV.trans Set.turingReducible_join_left))
  · refine ⟨fun hle ↦ hU ((U.turingReducible_empty_iff).mp hle),
      fun hle ↦ hV ((V.turingReducible_empty_iff).mp hle), fun X hXU hXV ↦ ?_⟩
    exact (X.turingReducible_empty_iff).mpr
      (hall X (hXU.trans (turingEquivalent_join_empty U).1)
        (hXV.trans (turingEquivalent_join_empty V).1))

/-- Relative to any computable oracle `A`, `PaperLib.Set.IsMinimalPairIn A U V` coincides with
`PaperLib.Set.IsMinimalPair U V`. -/
theorem isMinimalPairIn_iff_isMinimalPair_of_computablePred {A U V : Set ℕ}
    (hA : ComputablePred (· ∈ A)) :
    IsMinimalPairIn A U V ↔ IsMinimalPair U V :=
  (isMinimalPairIn_congr ⟨(A.turingReducible_empty_iff).mpr hA, Set.empty_turingReducible A.oracle⟩
    .rfl .rfl).trans isMinimalPairIn_empty_iff

/-- Symmetry of unrelativized minimal pairs. -/
theorem IsMinimalPair.symm {U V : Set ℕ} (h : IsMinimalPair U V) :
    IsMinimalPair V U :=
  ⟨h.2.1, h.1, fun X hV hU ↦ h.2.2 X hU hV⟩

/-- Commutativity of `PaperLib.Set.IsMinimalPair`. -/
theorem isMinimalPair_comm {U V : Set ℕ} :
    IsMinimalPair U V ↔ IsMinimalPair V U :=
  ⟨IsMinimalPair.symm, IsMinimalPair.symm⟩

/-- Forward invariance of `PaperLib.Set.IsMinimalPair` under Turing equivalence of both sets. -/
theorem IsMinimalPair.congr {U₁ U₂ V₁ V₂ : Set ℕ} (h : IsMinimalPair U₁ V₁)
    (hU : U₁.oracle ≡ᵀ U₂.oracle) (hV : V₁.oracle ≡ᵀ V₂.oracle) :
    IsMinimalPair U₂ V₂ :=
  isMinimalPairIn_empty_iff.mp ((isMinimalPairIn_empty_iff.mpr h).congr .rfl hU hV)

/-- Equivalence of `PaperLib.Set.IsMinimalPair` under Turing equivalence of both sets. -/
theorem isMinimalPair_congr {U₁ U₂ V₁ V₂ : Set ℕ}
    (hU : U₁.oracle ≡ᵀ U₂.oracle) (hV : V₁.oracle ≡ᵀ V₂.oracle) :
    IsMinimalPair U₁ V₁ ↔ IsMinimalPair U₂ V₂ :=
  ⟨fun h ↦ h.congr hU hV, fun h ↦ h.congr hU.symm hV.symm⟩

/-! ### Greatest lower bounds among set Turing degrees -/

/-- A set `A : Set ℕ` is a **greatest lower bound of `U` and `V` among set Turing degrees**
(`PaperLib.Set.IsSetDegreeGLB U V A`) if `A ≤ᵀ U`, `A ≤ᵀ V`, and every set `X : Set ℕ` reducible
to both `U` and `V` is Turing reducible to `A`. -/
def IsSetDegreeGLB (U V A : Set ℕ) : Prop :=
  A.oracle ≤ᵀ U.oracle ∧ A.oracle ≤ᵀ V.oracle ∧
    ∀ X : Set ℕ, X.oracle ≤ᵀ U.oracle → X.oracle ≤ᵀ V.oracle → X.oracle ≤ᵀ A.oracle

/-- Definitional unfolding of `PaperLib.Set.IsSetDegreeGLB`. -/
theorem isSetDegreeGLB_def (U V A : Set ℕ) :
    IsSetDegreeGLB U V A =
      (A.oracle ≤ᵀ U.oracle ∧ A.oracle ≤ᵀ V.oracle ∧
        ∀ X : Set ℕ, X.oracle ≤ᵀ U.oracle → X.oracle ≤ᵀ V.oracle →
          X.oracle ≤ᵀ A.oracle) := by rfl

/-- Equivalence characterization of `PaperLib.Set.IsSetDegreeGLB`. -/
theorem isSetDegreeGLB_iff {U V A : Set ℕ} :
    IsSetDegreeGLB U V A ↔
      A.oracle ≤ᵀ U.oracle ∧ A.oracle ≤ᵀ V.oracle ∧
        ∀ X : Set ℕ, X.oracle ≤ᵀ U.oracle → X.oracle ≤ᵀ V.oracle →
          X.oracle ≤ᵀ A.oracle := Iff.rfl

/-- Left lower-bound projection of `PaperLib.Set.IsSetDegreeGLB`. -/
theorem IsSetDegreeGLB.turingReducible_left {U V A : Set ℕ} (h : IsSetDegreeGLB U V A) :
    A.oracle ≤ᵀ U.oracle := h.1

/-- Right lower-bound projection of `PaperLib.Set.IsSetDegreeGLB`. -/
theorem IsSetDegreeGLB.turingReducible_right {U V A : Set ℕ} (h : IsSetDegreeGLB U V A) :
    A.oracle ≤ᵀ V.oracle := h.2.1

/-- Greatest-lower-bound universal property of `PaperLib.Set.IsSetDegreeGLB` over set degrees. -/
theorem IsSetDegreeGLB.greatest {U V A : Set ℕ} (h : IsSetDegreeGLB U V A) {X : Set ℕ}
    (hU : X.oracle ≤ᵀ U.oracle) (hV : X.oracle ≤ᵀ V.oracle) :
    X.oracle ≤ᵀ A.oracle :=
  h.2.2 X hU hV

/-- Symmetry of `PaperLib.Set.IsSetDegreeGLB` in `(U, V)`. -/
theorem IsSetDegreeGLB.symm {U V A : Set ℕ} (h : IsSetDegreeGLB U V A) :
    IsSetDegreeGLB V U A :=
  ⟨h.2.1, h.1, fun X hV hU ↦ h.2.2 X hU hV⟩

/-- Commutativity of `PaperLib.Set.IsSetDegreeGLB` in `(U, V)`. -/
theorem isSetDegreeGLB_comm {U V A : Set ℕ} :
    IsSetDegreeGLB U V A ↔ IsSetDegreeGLB V U A :=
  ⟨IsSetDegreeGLB.symm, IsSetDegreeGLB.symm⟩

/-- Forward invariance of `PaperLib.Set.IsSetDegreeGLB` under Turing equivalence in all three
arguments. -/
theorem IsSetDegreeGLB.congr {U₁ U₂ V₁ V₂ A₁ A₂ : Set ℕ} (h : IsSetDegreeGLB U₁ V₁ A₁)
    (hU : U₁.oracle ≡ᵀ U₂.oracle) (hV : V₁.oracle ≡ᵀ V₂.oracle)
    (hA : A₁.oracle ≡ᵀ A₂.oracle) :
    IsSetDegreeGLB U₂ V₂ A₂ :=
  ⟨hA.2.trans (h.1.trans hU.1), hA.2.trans (h.2.1.trans hV.1),
    fun X hXU hXV ↦ (h.2.2 X (hXU.trans hU.2) (hXV.trans hV.2)).trans hA.1⟩

/-- Equivalence of `PaperLib.Set.IsSetDegreeGLB` under Turing equivalence in all three arguments. -/
theorem isSetDegreeGLB_congr {U₁ U₂ V₁ V₂ A₁ A₂ : Set ℕ}
    (hU : U₁.oracle ≡ᵀ U₂.oracle) (hV : V₁.oracle ≡ᵀ V₂.oracle)
    (hA : A₁.oracle ≡ᵀ A₂.oracle) :
    IsSetDegreeGLB U₁ V₁ A₁ ↔ IsSetDegreeGLB U₂ V₂ A₂ :=
  ⟨fun h ↦ h.congr hU hV hA, fun h ↦ h.congr hU.symm hV.symm hA.symm⟩

/-- Uniqueness of set-degree greatest lower bounds up to Turing equivalence. -/
theorem IsSetDegreeGLB.turingEquivalent {U V A₁ A₂ : Set ℕ}
    (h₁ : IsSetDegreeGLB U V A₁) (h₂ : IsSetDegreeGLB U V A₂) :
    A₁.oracle ≡ᵀ A₂.oracle :=
  ⟨h₂.greatest h₁.1 h₁.2.1, h₁.greatest h₂.1 h₂.2.1⟩

/-- Uniqueness of the Turing degree of a set-degree greatest lower bound. -/
theorem IsSetDegreeGLB.ofSet_eq {U V A₁ A₂ : Set ℕ}
    (h₁ : IsSetDegreeGLB U V A₁) (h₂ : IsSetDegreeGLB U V A₂) :
    TuringDegree.ofSet A₁ = TuringDegree.ofSet A₂ :=
  TuringDegree.ofSet_eq_ofSet_iff.mpr (h₁.turingEquivalent h₂)

/-- Order-theoretic characterization: `PaperLib.Set.IsSetDegreeGLB U V A` holds if and only if
`ofSet A` is the greatest lower bound (`IsGLB`) of `ofSet U` and `ofSet V` in the subposet
`{d : TuringDegree // d.IsTotal}` of total Turing degrees. -/
theorem isSetDegreeGLB_iff_isGLB_subtype_isTotal {U V A : Set ℕ} :
    IsSetDegreeGLB U V A ↔
      IsGLB ({⟨TuringDegree.ofSet U, TuringDegree.isTotal_ofSet U⟩,
        ⟨TuringDegree.ofSet V, TuringDegree.isTotal_ofSet V⟩} :
          Set {d : TuringDegree // d.IsTotal})
        ⟨TuringDegree.ofSet A, TuringDegree.isTotal_ofSet A⟩ := by
  rw [isSetDegreeGLB_iff]
  constructor
  · rintro ⟨hAU, hAV, hall⟩
    refine ⟨?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact TuringDegree.ofSet_le_ofSet_iff.mpr hAU
      · exact TuringDegree.ofSet_le_ofSet_iff.mpr hAV
    · rintro ⟨_, hd⟩ hlb
      obtain ⟨X, rfl⟩ := TuringDegree.isTotal_iff.mp hd
      exact TuringDegree.ofSet_le_ofSet_iff.mpr
        (hall X (TuringDegree.ofSet_le_ofSet_iff.mp (hlb (Or.inl rfl)))
          (TuringDegree.ofSet_le_ofSet_iff.mp (hlb (Or.inr rfl))))
  · rintro ⟨hlb, hglb⟩
    refine ⟨TuringDegree.ofSet_le_ofSet_iff.mp (hlb (Or.inl rfl)),
      TuringDegree.ofSet_le_ofSet_iff.mp (hlb (Or.inr rfl)), fun X hXU hXV ↦ ?_⟩
    refine TuringDegree.ofSet_le_ofSet_iff.mp
      (@hglb ⟨TuringDegree.ofSet X, TuringDegree.isTotal_ofSet X⟩ ?_)
    rintro _ (rfl | rfl)
    · exact TuringDegree.ofSet_le_ofSet_iff.mpr hXU
    · exact TuringDegree.ofSet_le_ofSet_iff.mpr hXV

/-! ### Minimal-pair / GLB bridges and Turing incomparability -/

/-- `(U, V)` is a minimal pair relative to `A` if and only if `U ¬≤ᵀ A`, `V ¬≤ᵀ A`, and `A` is
a set-degree greatest lower bound of `U.join A` and `V.join A`. -/
theorem isMinimalPairIn_iff_isSetDegreeGLB_join {A U V : Set ℕ} :
    IsMinimalPairIn A U V ↔
      ¬ (U.oracle ≤ᵀ A.oracle) ∧ ¬ (V.oracle ≤ᵀ A.oracle) ∧
        IsSetDegreeGLB (U.join A) (V.join A) A := by
  rw [isMinimalPairIn_iff, isSetDegreeGLB_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hall ↦ ⟨Set.turingReducible_join_right, Set.turingReducible_join_right, hall⟩,
      fun ⟨_, _, hall⟩ ↦ hall⟩

/-- `(U, V)` is an unrelativized minimal pair if and only if `U` and `V` are noncomputable and
`∅` is a set-degree greatest lower bound of `U` and `V`. -/
theorem isMinimalPair_iff_isSetDegreeGLB_empty {U V : Set ℕ} :
    IsMinimalPair U V ↔
      ¬ ComputablePred (· ∈ U) ∧ ¬ ComputablePred (· ∈ V) ∧
        IsSetDegreeGLB U V ∅ := by
  rw [isMinimalPair_iff, isSetDegreeGLB_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hall ↦ ?_, fun ⟨_, _, hall⟩ ↦ ?_⟩
  · exact ⟨Set.empty_turingReducible U.oracle, Set.empty_turingReducible V.oracle,
      fun X hXU hXV ↦ (X.turingReducible_empty_iff).mpr (hall X hXU hXV)⟩
  · exact fun X hXU hXV ↦ (X.turingReducible_empty_iff).mp (hall X hXU hXV)

/-- If `(U, V)` is a minimal pair relative to `A`, then `U.join A` is not Turing reducible to
`V.join A`. -/
theorem IsMinimalPairIn.not_turingReducible_join_left {A U V : Set ℕ}
    (h : IsMinimalPairIn A U V) :
    ¬ ((U.join A).oracle ≤ᵀ (V.join A).oracle) :=
  fun hle ↦ h.not_turingReducible_oracle_left
    (h.turingReducible_of_join Set.turingReducible_join_left
      (Set.turingReducible_join_left.trans hle))

/-- If `(U, V)` is a minimal pair relative to `A`, then `V.join A` is not Turing reducible to
`U.join A`. -/
theorem IsMinimalPairIn.not_turingReducible_join_right {A U V : Set ℕ}
    (h : IsMinimalPairIn A U V) :
    ¬ ((V.join A).oracle ≤ᵀ (U.join A).oracle) :=
  h.symm.not_turingReducible_join_left

/-- If `(U, V)` is a minimal pair, then `U` is not Turing reducible to `V`. -/
theorem IsMinimalPair.not_turingReducible_left {U V : Set ℕ} (h : IsMinimalPair U V) :
    ¬ (U.oracle ≤ᵀ V.oracle) :=
  fun hle ↦ h.not_computablePred_left (h.computablePred_of_turingReducible .rfl hle)

/-- If `(U, V)` is a minimal pair, then `V` is not Turing reducible to `U`. -/
theorem IsMinimalPair.not_turingReducible_right {U V : Set ℕ} (h : IsMinimalPair U V) :
    ¬ (V.oracle ≤ᵀ U.oracle) :=
  h.symm.not_turingReducible_left

/-- No set forms a minimal pair with itself relative to any oracle `A`. -/
theorem not_isMinimalPairIn_diag (A U : Set ℕ) : ¬ IsMinimalPairIn A U U :=
  fun h ↦ h.not_turingReducible_join_left .rfl

/-- No set forms an unrelativized minimal pair with itself. -/
theorem not_isMinimalPair_self (U : Set ℕ) : ¬ IsMinimalPair U U :=
  fun h ↦ h.not_turingReducible_left .rfl

/-! ### Base cases and hypothesis-sharpness counterexamples -/

/-- Every set `U` is a set-degree greatest lower bound of `U` and `U`. -/
theorem isSetDegreeGLB_self (U : Set ℕ) : IsSetDegreeGLB U U U :=
  ⟨.rfl, .rfl, fun _ hXU _ ↦ hXU⟩

/-- **Comparable base case (left)**: if `U ≤ᵀ V`, then `U` is a set-degree greatest lower bound
of `U` and `V`. -/
theorem isSetDegreeGLB_left_of_turingReducible {U V : Set ℕ} (hUV : U.oracle ≤ᵀ V.oracle) :
    IsSetDegreeGLB U V U :=
  ⟨.rfl, hUV, fun _ hXU _ ↦ hXU⟩

/-- **Comparable base case (right)**: if `V ≤ᵀ U`, then `V` is a set-degree greatest lower
bound of `U` and `V`. -/
theorem isSetDegreeGLB_right_of_turingReducible {U V : Set ℕ} (hVU : V.oracle ≤ᵀ U.oracle) :
    IsSetDegreeGLB U V V :=
  (isSetDegreeGLB_left_of_turingReducible hVU).symm

/-- **Comparable c.e. base case for Lachlan's GLB theorem**: when `U` is c.e. and `U ≤ᵀ V`, any
set-degree greatest lower bound `A` of `U` and `V` has c.e. Turing degree without needing a
priority argument. -/
theorem isCE_of_rePred_of_turingReducible_isSetDegreeGLB {U V A : Set ℕ}
    (hU : REPred (· ∈ U)) (hUV : U.oracle ≤ᵀ V.oracle) (hglb : IsSetDegreeGLB U V A) :
    (TuringDegree.ofSet A).IsCE := by
  rw [hglb.ofSet_eq (isSetDegreeGLB_left_of_turingReducible hUV)]
  exact TuringDegree.isCE_ofSet_of_rePred hU

/-- **Computable base case**: if `U` is computable, then `∅` is a set-degree greatest lower
bound of `U` and `V` for every set `V : Set ℕ`. -/
theorem isSetDegreeGLB_empty_of_computablePred {U V : Set ℕ}
    (hU : ComputablePred (· ∈ U)) :
    IsSetDegreeGLB U V ∅ :=
  ⟨Set.empty_turingReducible U.oracle, Set.empty_turingReducible V.oracle,
    fun _ hXU _ ↦ hXU.trans ((U.turingReducible_empty_iff).mpr hU)⟩

/-- **Computable base case for Lachlan's GLB theorem**: when `U` is computable, any set-degree
greatest lower bound `A` of `U` and `V` has c.e. Turing degree (`⊥`). -/
theorem isCE_of_computablePred_of_isSetDegreeGLB {U V A : Set ℕ}
    (hU : ComputablePred (· ∈ U)) (hglb : IsSetDegreeGLB U V A) :
    (TuringDegree.ofSet A).IsCE := by
  rw [hglb.ofSet_eq (isSetDegreeGLB_empty_of_computablePred hU), TuringDegree.ofSet_empty]
  exact TuringDegree.isCE_bot

/-- The second jump `(∅ : Set ℕ).jump.jump` is a set-degree greatest lower bound of itself with
itself. -/
theorem isSetDegreeGLB_jump_jump_empty :
    IsSetDegreeGLB (∅ : Set ℕ).jump.jump (∅ : Set ℕ).jump.jump (∅ : Set ℕ).jump.jump :=
  isSetDegreeGLB_self _

/-- **Sharpness of the c.e. hypothesis in Lachlan's GLB theorem**: there exist sets
`U, V, A : Set ℕ` such that `A` is a set-degree greatest lower bound of `U` and `V`, yet
`TuringDegree.ofSet A` is *not* a c.e. Turing degree (witnessed by `(∅ : Set ℕ).jump.jump`). -/
theorem exists_isSetDegreeGLB_and_not_isCE :
    ∃ U V A : Set ℕ, IsSetDegreeGLB U V A ∧ ¬ (TuringDegree.ofSet A).IsCE :=
  ⟨(∅ : Set ℕ).jump.jump, (∅ : Set ℕ).jump.jump, (∅ : Set ℕ).jump.jump,
    isSetDegreeGLB_jump_jump_empty, TuringDegree.not_isCE_ofSet_jump_jump_empty⟩

/-- **Sharpness of maximality vs. effective simplicity in Lachlan's minimal-pair theorem**: no
two effectively simple sets `U, V : Set ℕ` can form a minimal pair, because both are Turing
equivalent to the noncomputable halting set `(∅ : Set ℕ).jump`. -/
theorem not_isMinimalPair_of_effectivelySimple {U V : Set ℕ}
    (hU : U.EffectivelySimple) (hV : V.EffectivelySimple) :
    ¬ IsMinimalPair U V :=
  fun hmp ↦ Set.not_computablePred_jump_empty <|
    hmp.computablePred_of_turingReducible
      hU.turingEquivalent_jump_empty.2 hV.turingEquivalent_jump_empty.2

/-- Post's effectively simple set `TauCeti.postSimpleSet` does not form a minimal pair with
itself (nor with any effectively simple c.e. set). -/
theorem not_isMinimalPair_postSimpleSet :
    ¬ IsMinimalPair TauCeti.postSimpleSet TauCeti.postSimpleSet :=
  not_isMinimalPair_of_effectivelySimple
    TauCeti.effectivelySimple_postSimpleSet TauCeti.effectivelySimple_postSimpleSet

/-- Mere simplicity is insufficient for a minimal pair: there exist simple c.e. sets `U, V`
that do not form a minimal pair. -/
theorem exists_simple_and_not_isMinimalPair :
    ∃ U V : Set ℕ, U.Simple ∧ V.Simple ∧ ¬ IsMinimalPair U V :=
  ⟨TauCeti.postSimpleSet, TauCeti.postSimpleSet,
    TauCeti.effectivelySimple_postSimpleSet.simple,
    TauCeti.effectivelySimple_postSimpleSet.simple,
    not_isMinimalPair_postSimpleSet⟩

/-! ### Lachlan's 1966 minimal-pair and greatest-lower-bound theorems and corollaries -/

/-- **Lachlan's Minimal Pair Theorem for Maximal Sets (1966, relativized)**: for every oracle
`A : Set ℕ`, there exist $A$-maximal sets `M, N : Set ℕ` such that `(M, N)` is a minimal pair
relative to `A`.

Reference:
* A. H. Lachlan, "Lower bounds for pairs of recursively enumerable degrees",
  *Proc. London Math. Soc.* (3) **16** (1966), 537–569, Theorem 2, relativized uniformly to `A`
  (see also R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987,
  Chapters IX and XIV). -/
theorem lachlan_exists_isMaximalIn_isMinimalPairIn (A : Set ℕ) :
    ∃ M N : Set ℕ, M.IsMaximalIn A ∧ N.IsMaximalIn A ∧ IsMinimalPairIn A M N := by
  obtain ⟨M, N, hM, hN, hnM, hnN, hglb⟩ :=
    TuringDegree.LachlanYates.exists_isMaximalIn_minimalPair_witness A
  exact ⟨M, N, hM, hN, isMinimalPairIn_iff.mpr ⟨hnM, hnN, hglb⟩⟩

/-- **Lachlan's Greatest Lower Bound Theorem for C.E. Degrees (1966)**: if `U` and `V` are
computably enumerable sets and `A` is a greatest lower bound of `U` and `V` among set Turing
degrees (`PaperLib.Set.IsSetDegreeGLB U V A`), then `TuringDegree.ofSet A` is a computably
enumerable Turing degree.

Reference:
* A. H. Lachlan, "Lower bounds for pairs of recursively enumerable degrees",
  *Proc. London Math. Soc.* (3) **16** (1966), 537–569, Lemma 18 and Theorem 4. -/
theorem lachlan_isCE_of_rePred_of_isSetDegreeGLB {U V A : Set ℕ}
    (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V)) (hglb : IsSetDegreeGLB U V A) :
    (TuringDegree.ofSet A).IsCE :=
  TuringDegree.LachlanYates.isCE_ofSet_of_rePred_of_forall_turingReducible
    hU hV hglb.turingReducible_left hglb.turingReducible_right
    fun _ _ hWU hWV ↦ hglb.greatest hWU hWV

/-- **Lachlan's Minimal Pair Theorem for Maximal Sets (unrelativized)**: there exist maximal
c.e. sets `M, N : Set ℕ` forming a minimal pair. -/
theorem lachlan_exists_isCEMaximal_isMinimalPair :
    ∃ M N : Set ℕ, M.IsCEMaximal ∧ N.IsCEMaximal ∧ IsMinimalPair M N := by
  obtain ⟨M, N, hM, hN, hmp⟩ := lachlan_exists_isMaximalIn_isMinimalPairIn ∅
  exact ⟨M, N, Set.isMaximalIn_empty_iff.mp hM, Set.isMaximalIn_empty_iff.mp hN,
    isMinimalPairIn_empty_iff.mp hmp⟩

/-- **Explicit c.e. witness form of Lachlan's Greatest Lower Bound Theorem**: if `U` and `V`
are c.e. sets and `PaperLib.Set.IsSetDegreeGLB U V A`, then `A` is Turing equivalent to some c.e.
set `W : Set ℕ`. -/
theorem lachlan_exists_rePred_turingEquivalent_of_isSetDegreeGLB {U V A : Set ℕ}
    (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V)) (hglb : IsSetDegreeGLB U V A) :
    ∃ W : Set ℕ, REPred (· ∈ W) ∧ A.oracle ≡ᵀ W.oracle := by
  obtain ⟨W, hW, hdeg⟩ :=
    TuringDegree.isCE_iff.mp (lachlan_isCE_of_rePred_of_isSetDegreeGLB hU hV hglb)
  exact ⟨W, hW, (TuringDegree.ofSet_eq_ofSet_iff.mp hdeg).symm⟩

/-- Every oracle `A : Set ℕ` admits a minimal pair relative to `A`. -/
theorem exists_isMinimalPairIn (A : Set ℕ) :
    ∃ M N : Set ℕ, IsMinimalPairIn A M N := by
  obtain ⟨M, N, _, _, hmp⟩ := lachlan_exists_isMaximalIn_isMinimalPairIn A
  exact ⟨M, N, hmp⟩

/-- There exists an unrelativized minimal pair of subsets of `ℕ`. -/
theorem exists_isMinimalPair :
    ∃ M N : Set ℕ, IsMinimalPair M N := by
  obtain ⟨M, N, _, _, hmp⟩ := lachlan_exists_isCEMaximal_isMinimalPair
  exact ⟨M, N, hmp⟩

/-- Even for Turing-incomparable sets `U, V : Set ℕ`, dropping the c.e. hypothesis in
Lachlan's GLB theorem fails: there exist Turing-incomparable `U, V` whose set-degree greatest
lower bound `(∅ : Set ℕ).jump.jump` does not have c.e. Turing degree. -/
theorem exists_incomparable_isSetDegreeGLB_and_not_isCE :
    ∃ U V A : Set ℕ,
      ¬ (U.oracle ≤ᵀ V.oracle) ∧ ¬ (V.oracle ≤ᵀ U.oracle) ∧
        IsSetDegreeGLB U V A ∧ ¬ (TuringDegree.ofSet A).IsCE := by
  obtain ⟨M, N, _, _, hmp⟩ :=
    lachlan_exists_isMaximalIn_isMinimalPairIn (∅ : Set ℕ).jump.jump
  exact ⟨M.join (∅ : Set ℕ).jump.jump, N.join (∅ : Set ℕ).jump.jump,
    (∅ : Set ℕ).jump.jump, hmp.not_turingReducible_join_left,
    hmp.not_turingReducible_join_right,
    (isMinimalPairIn_iff_isSetDegreeGLB_join.mp hmp).2.2,
    TuringDegree.not_isCE_ofSet_jump_jump_empty⟩

end PaperLib.Set
