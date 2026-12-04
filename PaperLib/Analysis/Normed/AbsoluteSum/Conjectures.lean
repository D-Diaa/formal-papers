/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.AbsoluteSum.Summands

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Open Summand-Inheritance Conjectures for BPBp on Subsets and Numerical-Radius Density

This module formulates as canonical `Prop` predicates the two open summand-inheritance questions
arising from Yun Sung Choi, Sheldon Dantas, Mingu Jung, and Miguel Martín, *The
Bishop-Phelps-Bollobás property and absolute sums*, *Mediterr. J. Math.* **16** (2019), Paper
No. 73, and Corrigendum, *Mediterr. J. Math.* **17** (2020), Paper No. 191:

1. **Global-norm BPBp on bounded closed convex subsets** (`BPBpOnSetSummandConjectureFor`,
   `BPBpOnSetSummandConjecture`): whether range-summand inheritance of `HasBPBpOn 𝕜 X Y D` (in the
   global operator norm on `X →L[𝕜] Y`) holds for arbitrary absolute summands `Y₁` of `Y` and
   arbitrary bounded, closed, convex subsets `D ⊆ Metric.closedBall 0 1` beyond the unconditionally
   established cases (seminorm distance `HasBPBpOnD`, type-$\infty$ summands, polyhedral type-$1$
   summands, sets with nonempty interior or finite-dimensional span, and subsingleton summands).
2. **Numerical-radius density along general type-$1$ and type-$\infty$ summands**
   (`NRADensitySummandConjectureFor`, `NRADensitySummandConjecture`,
   `CompactNRADensitySummandConjectureFor`, `CompactNRADensitySummandConjecture`): whether density
   of $\mathrm{NRA}(X)$ in $\mathcal{L}(X)$ (resp. $\mathcal{K}(X) \subseteq
   \overline{\mathrm{NRA}(X) \cap \mathcal{K}(X)}$) passes to every nontrivial type-$1$ or
   type-$\infty$ absolute summand $W$ of $X$ beyond quadratic-vertex ($C^{1,1}$) type-$1$ and
   type-$\infty$ norms (such as smooth $C^{1,\alpha}$ type-$1$ norms with $\alpha < 1$).

## Main declarations

* `PaperLib.BishopPhelpsBollobas.BPBpOnSetSummandConjectureFor`,
  `PaperLib.BishopPhelpsBollobas.BPBpOnSetSummandConjecture`,
  `PaperLib.BishopPhelpsBollobas.bpbpOnSetSummandConjectureFor_def`,
  `PaperLib.BishopPhelpsBollobas.bpbpOnSetSummandConjectureFor_iff`,
  `PaperLib.BishopPhelpsBollobas.bpbpOnSetSummandConjecture_def`,
  `PaperLib.BishopPhelpsBollobas.bpbpOnSetSummandConjecture_iff`.
* `PaperLib.BishopPhelpsBollobas.NRADensitySummandConjectureFor`,
  `PaperLib.BishopPhelpsBollobas.NRADensitySummandConjecture`,
  `PaperLib.BishopPhelpsBollobas.CompactNRADensitySummandConjectureFor`,
  `PaperLib.BishopPhelpsBollobas.CompactNRADensitySummandConjecture`, and their `_def`/`_iff`
  unfoldings.
* `PaperLib.BishopPhelpsBollobas.bpbpOnSetSummandConjectureFor_self`,
  `PaperLib.BishopPhelpsBollobas.bpbpOnSetSummandConjectureFor_of_subsingleton`,
  `PaperLib.BishopPhelpsBollobas.nraDensitySummandConjectureFor_self`,
  `PaperLib.BishopPhelpsBollobas.compactNRADensitySummandConjectureFor_self`:
  unconditional reflexive and subsingleton base cases.
* `PaperLib.BishopPhelpsBollobas.BPBpOnSetSummandConjectureFor.congr`,
  `PaperLib.BishopPhelpsBollobas.NRADensitySummandConjectureFor.congr`,
  `PaperLib.BishopPhelpsBollobas.CompactNRADensitySummandConjectureFor.congr`:
  invariance under linear isometric equivalences (transporting `D` to `eX '' D`).
* `PaperLib.BishopPhelpsBollobas.AbsoluteSum.subsingletonLeftChangeNorm`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.isCompactOperator_subsingleton_left_field`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.isNumericalRadiusAttaining_subsingleton_left_field`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.dense_nra_subsingleton_left_field`,
  `PaperLib.BishopPhelpsBollobas.AbsoluteSum.compact_subset_closure_nra_subsingleton_left_field`,
  `PaperLib.BishopPhelpsBollobas.exists_subsingleton_summand_dense_nra_not_dense_of_absoluteNorm`,
  `PaperLib.BishopPhelpsBollobas.exists_subsingleton_summand_dense_nra_not_dense`:
  sharpness counterexamples showing `[Nontrivial W]` is indispensable for numerical-radius density
  inheritance for every absolute norm `a`.
-/

public section

namespace PaperLib.BishopPhelpsBollobas

universe w u v

section ConjectureDefs

/-- Open summand-inheritance property for `HasBPBpOn` (in the global operator norm) at a fixed
quadruple `(X, Y, Y₁, D)`: if `D ⊆ B_X` is bounded, closed, and convex over `ℝ`, and `Y₁` is an
absolute summand of `Y`, then `HasBPBpOn 𝕜 X Y D` implies `HasBPBpOn 𝕜 X Y₁ D`. -/
@[expose] def BPBpOnSetSummandConjectureFor (𝕜 : Type w) (X : Type v) (Y Y₁ : Type u) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
    (D : Set X) : Prop :=
  Bornology.IsBounded D → IsClosed D →
    @Convex ℝ X _ _ _ (NormedSpace.restrictScalars ℝ 𝕜 X).toSMul D →
    D ⊆ Metric.closedBall (0 : X) 1 →
    IsAbsoluteSummand 𝕜 Y Y₁ → HasBPBpOn 𝕜 X Y D → HasBPBpOn 𝕜 X Y₁ D

/-- Universe-polymorphic global conjecture asserting `BPBpOnSetSummandConjectureFor` for all Banach
spaces `X, Y, Y₁` and subsets `D ⊆ X`. -/
@[expose] def BPBpOnSetSummandConjecture : Prop :=
  ∀ (𝕜 : Type w) (X : Type v) (Y Y₁ : Type u) [RCLike 𝕜]
    [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [CompleteSpace Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Y₁] [CompleteSpace Y₁] [NormedSpace 𝕜 Y₁] (D : Set X),
    BPBpOnSetSummandConjectureFor 𝕜 X Y Y₁ D

/-- Open Choi–Dantas–Jung–Martín (2020 Corrigendum) problem at `(X, W)`: if `W` is a nontrivial
type-$1$ or type-$\infty$ absolute summand of `X` and `numericalRadiusAttainingSet 𝕜 X` is dense,
then `numericalRadiusAttainingSet 𝕜 W` is dense. -/
@[expose] def NRADensitySummandConjectureFor (𝕜 : Type w) (X W : Type u) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : Prop :=
  Nontrivial W → (IsTypeOneAbsoluteSummand 𝕜 X W ∨ IsTypeInftyAbsoluteSummand 𝕜 X W) →
    Dense (numericalRadiusAttainingSet 𝕜 X) → Dense (numericalRadiusAttainingSet 𝕜 W)

/-- Global open problem asserting `NRADensitySummandConjectureFor` across all Banach spaces `X, W`
over `𝕜`. -/
@[expose] def NRADensitySummandConjecture : Prop :=
  ∀ (𝕜 : Type w) (X W : Type u) [RCLike 𝕜]
    [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup W] [CompleteSpace W] [NormedSpace 𝕜 W],
    NRADensitySummandConjectureFor 𝕜 X W

/-- Open Choi–Dantas–Jung–Martín (2020 Corrigendum) compact-operator problem at `(X, W)`: if `W` is
a nontrivial type-$1$ or type-$\infty$ absolute summand of `X` and compact
numerical-radius-attaining operators are dense in `compactOperators 𝕜 X X`, then they are dense in
`compactOperators 𝕜 W W`. -/
@[expose] def CompactNRADensitySummandConjectureFor (𝕜 : Type w) (X W : Type u) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : Prop :=
  Nontrivial W → (IsTypeOneAbsoluteSummand 𝕜 X W ∨ IsTypeInftyAbsoluteSummand 𝕜 X W) →
    compactOperators 𝕜 X X ⊆
      closure (numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X) →
    compactOperators 𝕜 W W ⊆
      closure (numericalRadiusAttainingSet 𝕜 W ∩ compactOperators 𝕜 W W)

/-- Global open problem asserting `CompactNRADensitySummandConjectureFor` across all Banach spaces
`X, W` over `𝕜`. -/
@[expose] def CompactNRADensitySummandConjecture : Prop :=
  ∀ (𝕜 : Type w) (X W : Type u) [RCLike 𝕜]
    [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup W] [CompleteSpace W] [NormedSpace 𝕜 W],
    CompactNRADensitySummandConjectureFor 𝕜 X W

end ConjectureDefs

section UnfoldingsAndBaseCases

variable {𝕜 : Type w} [RCLike 𝕜]

lemma bpbpOnSetSummandConjectureFor_def {X : Type v} {Y Y₁ : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
    (D : Set X) :
    BPBpOnSetSummandConjectureFor 𝕜 X Y Y₁ D =
      (Bornology.IsBounded D → IsClosed D →
        @Convex ℝ X _ _ _ (NormedSpace.restrictScalars ℝ 𝕜 X).toSMul D →
        D ⊆ Metric.closedBall (0 : X) 1 →
        IsAbsoluteSummand 𝕜 Y Y₁ → HasBPBpOn 𝕜 X Y D → HasBPBpOn 𝕜 X Y₁ D) :=
  rfl

lemma bpbpOnSetSummandConjectureFor_iff {X : Type v} {Y Y₁ : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
    {D : Set X} :
    BPBpOnSetSummandConjectureFor 𝕜 X Y Y₁ D ↔
      (Bornology.IsBounded D → IsClosed D →
        @Convex ℝ X _ _ _ (NormedSpace.restrictScalars ℝ 𝕜 X).toSMul D →
        D ⊆ Metric.closedBall (0 : X) 1 →
        IsAbsoluteSummand 𝕜 Y Y₁ → HasBPBpOn 𝕜 X Y D → HasBPBpOn 𝕜 X Y₁ D) :=
  Iff.rfl

lemma bpbpOnSetSummandConjecture_def :
    BPBpOnSetSummandConjecture.{w, u, v} =
      ∀ (𝕜 : Type w) (X : Type v) (Y Y₁ : Type u) [RCLike 𝕜]
        [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup Y] [CompleteSpace Y] [NormedSpace 𝕜 Y]
        [NormedAddCommGroup Y₁] [CompleteSpace Y₁] [NormedSpace 𝕜 Y₁] (D : Set X),
        BPBpOnSetSummandConjectureFor 𝕜 X Y Y₁ D :=
  rfl

lemma bpbpOnSetSummandConjecture_iff :
    BPBpOnSetSummandConjecture.{w, u, v} ↔
      ∀ (𝕜 : Type w) (X : Type v) (Y Y₁ : Type u) [RCLike 𝕜]
        [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup Y] [CompleteSpace Y] [NormedSpace 𝕜 Y]
        [NormedAddCommGroup Y₁] [CompleteSpace Y₁] [NormedSpace 𝕜 Y₁] (D : Set X),
        BPBpOnSetSummandConjectureFor 𝕜 X Y Y₁ D :=
  Iff.rfl

lemma nraDensitySummandConjectureFor_def {X W : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    NRADensitySummandConjectureFor 𝕜 X W =
      (Nontrivial W → (IsTypeOneAbsoluteSummand 𝕜 X W ∨ IsTypeInftyAbsoluteSummand 𝕜 X W) →
        Dense (numericalRadiusAttainingSet 𝕜 X) → Dense (numericalRadiusAttainingSet 𝕜 W)) :=
  rfl

lemma nraDensitySummandConjectureFor_iff {X W : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    NRADensitySummandConjectureFor 𝕜 X W ↔
      (Nontrivial W → (IsTypeOneAbsoluteSummand 𝕜 X W ∨ IsTypeInftyAbsoluteSummand 𝕜 X W) →
        Dense (numericalRadiusAttainingSet 𝕜 X) → Dense (numericalRadiusAttainingSet 𝕜 W)) :=
  Iff.rfl

lemma nraDensitySummandConjecture_def :
    NRADensitySummandConjecture.{w, u} =
      ∀ (𝕜 : Type w) (X W : Type u) [RCLike 𝕜]
        [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup W] [CompleteSpace W] [NormedSpace 𝕜 W],
        NRADensitySummandConjectureFor 𝕜 X W :=
  rfl

lemma nraDensitySummandConjecture_iff :
    NRADensitySummandConjecture.{w, u} ↔
      ∀ (𝕜 : Type w) (X W : Type u) [RCLike 𝕜]
        [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup W] [CompleteSpace W] [NormedSpace 𝕜 W],
        NRADensitySummandConjectureFor 𝕜 X W :=
  Iff.rfl

lemma compactNRADensitySummandConjectureFor_def {X W : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    CompactNRADensitySummandConjectureFor 𝕜 X W =
      (Nontrivial W → (IsTypeOneAbsoluteSummand 𝕜 X W ∨ IsTypeInftyAbsoluteSummand 𝕜 X W) →
        compactOperators 𝕜 X X ⊆
          closure (numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X) →
        compactOperators 𝕜 W W ⊆
          closure (numericalRadiusAttainingSet 𝕜 W ∩ compactOperators 𝕜 W W)) :=
  rfl

lemma compactNRADensitySummandConjectureFor_iff {X W : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    CompactNRADensitySummandConjectureFor 𝕜 X W ↔
      (Nontrivial W → (IsTypeOneAbsoluteSummand 𝕜 X W ∨ IsTypeInftyAbsoluteSummand 𝕜 X W) →
        compactOperators 𝕜 X X ⊆
          closure (numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X) →
        compactOperators 𝕜 W W ⊆
          closure (numericalRadiusAttainingSet 𝕜 W ∩ compactOperators 𝕜 W W)) :=
  Iff.rfl

lemma compactNRADensitySummandConjecture_def :
    CompactNRADensitySummandConjecture.{w, u} =
      ∀ (𝕜 : Type w) (X W : Type u) [RCLike 𝕜]
        [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup W] [CompleteSpace W] [NormedSpace 𝕜 W],
        CompactNRADensitySummandConjectureFor 𝕜 X W :=
  rfl

lemma compactNRADensitySummandConjecture_iff :
    CompactNRADensitySummandConjecture.{w, u} ↔
      ∀ (𝕜 : Type w) (X W : Type u) [RCLike 𝕜]
        [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
        [NormedAddCommGroup W] [CompleteSpace W] [NormedSpace 𝕜 W],
        CompactNRADensitySummandConjectureFor 𝕜 X W :=
  Iff.rfl

/-- `BPBpOnSetSummandConjecture` instantiates at any Banach spaces `X, Y, Y₁`. -/
theorem BPBpOnSetSummandConjecture.apply {X : Type v} {Y Y₁ : Type u}
    [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [CompleteSpace Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Y₁] [CompleteSpace Y₁] [NormedSpace 𝕜 Y₁]
    (h : BPBpOnSetSummandConjecture.{w, u, v}) (D : Set X) :
    BPBpOnSetSummandConjectureFor 𝕜 X Y Y₁ D :=
  h 𝕜 X Y Y₁ D

/-- `NRADensitySummandConjecture` instantiates at any Banach spaces `X, W`. -/
theorem NRADensitySummandConjecture.apply {X W : Type u}
    [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup W] [CompleteSpace W] [NormedSpace 𝕜 W]
    (h : NRADensitySummandConjecture.{w, u}) :
    NRADensitySummandConjectureFor 𝕜 X W :=
  h 𝕜 X W

/-- `CompactNRADensitySummandConjecture` instantiates at any Banach spaces `X, W`. -/
theorem CompactNRADensitySummandConjecture.apply {X W : Type u}
    [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup W] [CompleteSpace W] [NormedSpace 𝕜 W]
    (h : CompactNRADensitySummandConjecture.{w, u}) :
    CompactNRADensitySummandConjectureFor 𝕜 X W :=
  h 𝕜 X W

/-- Reflexive base case: `BPBpOnSetSummandConjectureFor 𝕜 X Y Y D` holds unconditionally. -/
theorem bpbpOnSetSummandConjectureFor_self (X : Type v) (Y : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (D : Set X) :
    BPBpOnSetSummandConjectureFor 𝕜 X Y Y D :=
  fun _ _ _ _ _ h ↦ h

/-- Subsingleton base case: when `Y₁` is a subsingleton, `HasBPBpOn 𝕜 X Y₁ D` holds vacuously for
every `D` (since `‖T x‖ = 0` for all `x`), so `BPBpOnSetSummandConjectureFor 𝕜 X Y Y₁ D` holds
unconditionally. -/
theorem bpbpOnSetSummandConjectureFor_of_subsingleton (X : Type v) (Y Y₁ : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [Subsingleton Y₁] (D : Set X) :
    BPBpOnSetSummandConjectureFor 𝕜 X Y Y₁ D := by
  intro _ _ _ _ _ _ ε _
  refine ⟨1, zero_lt_one, fun T _ x _ hx ↦ ?_⟩
  rw [Subsingleton.elim (T x) 0, norm_zero, sub_self] at hx
  exact False.elim (lt_irrefl (0 : ℝ) hx)

/-- Reflexive base case: `NRADensitySummandConjectureFor 𝕜 W W` holds unconditionally. -/
theorem nraDensitySummandConjectureFor_self (W : Type u)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    NRADensitySummandConjectureFor 𝕜 W W :=
  fun _ _ h ↦ h

/-- Reflexive base case: `CompactNRADensitySummandConjectureFor 𝕜 W W` holds unconditionally. -/
theorem compactNRADensitySummandConjectureFor_self (W : Type u)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    CompactNRADensitySummandConjectureFor 𝕜 W W :=
  fun _ _ h ↦ h

private lemma norm_sub_conjCLM {X X' : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] (e : X ≃ₗᵢ[𝕜] X')
    (T : X' →L[𝕜] X') (S : X →L[𝕜] X) :
    ‖T - conjCLM e e S‖ = ‖conjCLM e.symm e.symm T - S‖ := by
  rw [show T - conjCLM e e S = conjCLM e e (conjCLM e.symm e.symm T - S) by ext x; simp,
    norm_conjCLM]

/-- Linear-isometry transport of denseness of `numericalRadiusAttainingSet`. -/
lemma Dense.nra_congr {X X' : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] (e : X ≃ₗᵢ[𝕜] X')
    (h : Dense (numericalRadiusAttainingSet 𝕜 X)) :
    Dense (numericalRadiusAttainingSet 𝕜 X') := Metric.dense_iff.mpr fun T ε hε ↦ by
  obtain ⟨S, hS_ball, hS_att⟩ := Metric.dense_iff.mp h (conjCLM e.symm e.symm T) ε hε
  refine ⟨conjCLM e e S, ?_, hS_att.conjCLM (e := e)⟩
  rw [Metric.mem_ball, dist_eq_norm'] at hS_ball ⊢; rwa [norm_sub_conjCLM]

/-- Linear-isometry transport of compact numerical-radius-attaining density. -/
lemma compact_subset_closure_nra_congr {X X' : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] (e : X ≃ₗᵢ[𝕜] X')
    (h : compactOperators 𝕜 X X ⊆
      closure (numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X)) :
    compactOperators 𝕜 X' X' ⊆
      closure (numericalRadiusAttainingSet 𝕜 X' ∩ compactOperators 𝕜 X' X') := fun T hTc ↦
  Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨S, ⟨hS_att, hSc⟩, hS_dist⟩ := Metric.mem_closure_iff.mp
      (h ((isCompactOperator_conjCLM_iff e.symm e.symm T).mpr hTc)) ε hε
    refine ⟨conjCLM e e S,
      ⟨hS_att.conjCLM (e := e), (isCompactOperator_conjCLM_iff e e S).mpr hSc⟩, ?_⟩
    rw [dist_eq_norm] at hS_dist ⊢; rwa [norm_sub_conjCLM]

/-- Isometric transport of `BPBpOnSetSummandConjectureFor` along domain and codomain linear
isometric equivalences, carrying `D` to `eX '' D`. -/
theorem BPBpOnSetSummandConjectureFor.congr {X : Type v} {X' : Type*} {Y Y' Y₁ Y₁' : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']
    [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedAddCommGroup Y₁'] [NormedSpace 𝕜 Y₁']
    {D : Set X} (eX : X ≃ₗᵢ[𝕜] X') (eY : Y ≃ₗᵢ[𝕜] Y') (eY₁ : Y₁ ≃ₗᵢ[𝕜] Y₁')
    (h : BPBpOnSetSummandConjectureFor 𝕜 X Y Y₁ D) :
    BPBpOnSetSummandConjectureFor 𝕜 X' Y' Y₁' (eX '' D) := by
  intro hb hc hconv hsub hsum hBPB
  have hbD : Bornology.IsBounded D := by
    simpa [Set.image_image, eX.symm_apply_apply] using
      eX.symm.isometry.lipschitzWith.isBounded_image hb
  have hcD : IsClosed D := by
    rw [show D = eX ⁻¹' (eX '' D) by ext x; simp]
    exact hc.preimage eX.continuous
  have hconvD : @Convex ℝ X _ _ _ (NormedSpace.restrictScalars ℝ 𝕜 X).toSMul D := by
    intro x hx y hy a b ha hb hab
    obtain ⟨z, hzD, hz⟩ := hconv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hb hab
    have hsmul : ∀ (r : ℝ) (u : X),
        eX (@HSMul.hSMul ℝ X X (@instHSMul ℝ X (NormedSpace.restrictScalars ℝ 𝕜 X).toSMul) r u) =
          @HSMul.hSMul ℝ X' X' (@instHSMul ℝ X' (NormedSpace.restrictScalars ℝ 𝕜 X').toSMul) r
            (eX u) := fun r u ↦ by
      change eX ((algebraMap ℝ 𝕜 r) • u) = (algebraMap ℝ 𝕜 r) • eX u
      exact eX.map_smul _ _
    have hmap : eX (@HSMul.hSMul ℝ X X (@instHSMul ℝ X (NormedSpace.restrictScalars ℝ 𝕜 X).toSMul)
        a x + @HSMul.hSMul ℝ X X (@instHSMul ℝ X (NormedSpace.restrictScalars ℝ 𝕜 X).toSMul)
        b y) = eX z := by
      rw [map_add, hsmul, hsmul, hz]
    rw [eX.injective hmap]
    exact hzD
  have hsubD : D ⊆ Metric.closedBall (0 : X) 1 := fun x hx ↦ by
    have hnx : eX x ∈ Metric.closedBall (0 : X') 1 := hsub ⟨x, hx, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, eX.norm_map] using hnx
  have hBPBD : HasBPBpOn 𝕜 X Y D := by
    simpa [Set.image_image, eX.symm_apply_apply] using hBPB.congr eX.symm eY.symm
  exact (h hbD hcD hconvD hsubD (hsum.congr eY.symm eY₁.symm) hBPBD).congr eX eY₁

/-- Isometric transport of `NRADensitySummandConjectureFor`. -/
theorem NRADensitySummandConjectureFor.congr {X X' W W' : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup W'] [NormedSpace 𝕜 W']
    (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W')
    (h : NRADensitySummandConjectureFor 𝕜 X W) :
    NRADensitySummandConjectureFor 𝕜 X' W' := by
  rintro ⟨w₁, w₂, hw⟩ hsum' hdense'
  have hW : Nontrivial W := ⟨⟨eW.symm w₁, eW.symm w₂, eW.symm.injective.ne hw⟩⟩
  have hsum : IsTypeOneAbsoluteSummand 𝕜 X W ∨ IsTypeInftyAbsoluteSummand 𝕜 X W :=
    hsum'.imp (fun h1 ↦ h1.congr eX.symm eW.symm) (fun h2 ↦ h2.congr eX.symm eW.symm)
  exact Dense.nra_congr eW (h hW hsum (Dense.nra_congr eX.symm hdense'))

/-- Isometric transport of `CompactNRADensitySummandConjectureFor`. -/
theorem CompactNRADensitySummandConjectureFor.congr {X X' W W' : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup W'] [NormedSpace 𝕜 W']
    (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W')
    (h : CompactNRADensitySummandConjectureFor 𝕜 X W) :
    CompactNRADensitySummandConjectureFor 𝕜 X' W' := by
  rintro ⟨w₁, w₂, hw⟩ hsum' hcl'
  have hW : Nontrivial W := ⟨⟨eW.symm w₁, eW.symm w₂, eW.symm.injective.ne hw⟩⟩
  have hsum : IsTypeOneAbsoluteSummand 𝕜 X W ∨ IsTypeInftyAbsoluteSummand 𝕜 X W :=
    hsum'.imp (fun h1 ↦ h1.congr eX.symm eW.symm) (fun h2 ↦ h2.congr eX.symm eW.symm)
  exact compact_subset_closure_nra_congr eW
    (h hW hsum (compact_subset_closure_nra_congr eX.symm hcl'))

end UnfoldingsAndBaseCases

namespace AbsoluteSum

/-- When `W` is a subsingleton, `AbsoluteSum a W Z` is linearly isometric to `AbsoluteSum b W Z`
for every pair of absolute norms `a, b`. -/
@[expose] noncomputable def subsingletonLeftChangeNorm (a b : AbsoluteNorm) (𝕜 W Z : Type*)
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Subsingleton W]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    AbsoluteSum a W Z ≃ₗᵢ[𝕜] AbsoluteSum b W Z where
  toLinearEquiv :=
    { toFun := fun p ↦ mk b p.fst p.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun q ↦ mk a q.fst q.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  norm_map' p := by
    change ‖mk b p.fst p.snd‖ = ‖p‖
    simp [norm_def, Subsingleton.elim p.fst 0]

variable {a : AbsoluteNorm} {𝕜 W : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- When `W` is a subsingleton, every operator on `AbsoluteSum a W 𝕜` is compact. -/
theorem isCompactOperator_subsingleton_left_field [Subsingleton W]
    (S : AbsoluteSum a W 𝕜 →L[𝕜] AbsoluteSum a W 𝕜) :
    IsCompactOperator S := by
  let e : AbsoluteSum a W 𝕜 ≃ₗᵢ[𝕜] 𝕜 :=
    { toLinearEquiv :=
        { toFun := snd
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := mk a 0
          left_inv := fun p ↦ ext (Subsingleton.elim _ _) rfl
          right_inv := fun _ ↦ rfl }
      norm_map' := fun p ↦ by
        change ‖p.snd‖ = ‖p‖
        simp [norm_def, Subsingleton.elim p.fst 0] }
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact (isCompactOperator_conjCLM_iff e e S).mp (isCompactOperator_of_locallyCompactSpace_dom _)

/-- When `W` is a subsingleton, every operator on `AbsoluteSum a W 𝕜` attains its numerical radius
at `(mk a 0 1, sndL a 𝕜 W 𝕜)`. -/
theorem isNumericalRadiusAttaining_subsingleton_left_field [Subsingleton W]
    (S : AbsoluteSum a W 𝕜 →L[𝕜] AbsoluteSum a W 𝕜) :
    IsNumericalRadiusAttaining 𝕜 (AbsoluteSum a W 𝕜) S := by
  have hstate : (mk a (0 : W) (1 : 𝕜), sndL a 𝕜 W 𝕜) ∈ spatialStates 𝕜 (AbsoluteSum a W 𝕜) :=
    mk_mem_spatialStates_iff.mpr ⟨by simp,
      le_antisymm norm_sndL_le (by simpa using (sndL a 𝕜 W 𝕜).le_opNorm (mk a (0 : W) (1 : 𝕜))),
      by simp⟩
  refine ⟨_, hstate, le_antisymm (norm_apply_le_numericalRadius S hstate)
    (numericalRadius_le_of_forall (norm_nonneg _) fun ⟨x, xstar⟩ hx ↦ ?_)⟩
  rcases mk_mem_spatialStates_iff.mp hx with ⟨-, -, hx_eval⟩
  have hSx_eq : S x = (S (mk a 0 1)).snd • x := by
    have hx_eq : x = x.snd • mk a (0 : W) (1 : 𝕜) :=
      AbsoluteSum.ext (Subsingleton.elim _ _) (by simp)
    refine AbsoluteSum.ext (Subsingleton.elim _ _) ?_
    conv_lhs => rw [hx_eq, map_smul]
    simp [mul_comm]
  rw [hSx_eq, map_smul, hx_eval, smul_eq_mul, mul_one, sndL_apply]

private lemma numericalRadiusAttainingSet_subsingleton_left_field [Subsingleton W] :
    numericalRadiusAttainingSet 𝕜 (AbsoluteSum a W 𝕜) = Set.univ :=
  Set.eq_univ_of_forall (isNumericalRadiusAttaining_subsingleton_left_field (a := a))

/-- When `W` is a subsingleton, `numericalRadiusAttainingSet 𝕜 (AbsoluteSum a W 𝕜)` is dense,
whereas `numericalRadiusAttainingSet 𝕜 W = ∅` is not dense. -/
theorem dense_nra_subsingleton_left_field [Subsingleton W] :
    Dense (numericalRadiusAttainingSet 𝕜 (AbsoluteSum a W 𝕜)) := by
  rw [numericalRadiusAttainingSet_subsingleton_left_field]; exact dense_univ

/-- When `W` is a subsingleton, compact numerical-radius-attaining operators are dense in the
compact operators on `AbsoluteSum a W 𝕜`, whereas on `W` their closure is empty. -/
theorem compact_subset_closure_nra_subsingleton_left_field [Subsingleton W] :
    compactOperators 𝕜 (AbsoluteSum a W 𝕜) (AbsoluteSum a W 𝕜) ⊆
      closure (numericalRadiusAttainingSet 𝕜 (AbsoluteSum a W 𝕜) ∩
        compactOperators 𝕜 (AbsoluteSum a W 𝕜) (AbsoluteSum a W 𝕜)) := by
  rw [numericalRadiusAttainingSet_subsingleton_left_field, Set.univ_inter]
  exact subset_closure

end AbsoluteSum

/-- Sharpness of `Nontrivial W` in `NRADensitySummandConjectureFor` and
`CompactNRADensitySummandConjectureFor` for an arbitrary absolute norm `a`: for `W = PUnit` and
`X = W ⊕_a 𝕜`, `W` is simultaneously an $L$-summand, an $M$-summand, a type-$1$ summand, a
type-$\infty$ summand, and an $a$-absolute summand of `X`, and every operator in `X →L[𝕜] X`
belongs to `NRA(X) ∩ K(X)` (so `NRA(X)` and `NRA(X) ∩ K(X)` are dense), yet `NRA(W)` is not dense
and `K(W) ⊈ closure (NRA(W) ∩ K(W))`. -/
theorem exists_subsingleton_summand_dense_nra_not_dense_of_absoluteNorm
    (a : AbsoluteNorm) (𝕜 : Type u) [RCLike 𝕜] :
    let W := PUnit.{u + 1}
    let X := AbsoluteSum a W 𝕜
    IsLSummand 𝕜 X W ∧
      IsMSummand 𝕜 X W ∧
      IsTypeOneAbsoluteSummand 𝕜 X W ∧
      IsTypeInftyAbsoluteSummand 𝕜 X W ∧
      IsAbsoluteSummandWith 𝕜 a X W ∧
      (∀ S : X →L[𝕜] X, S ∈ numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X) ∧
      Dense (numericalRadiusAttainingSet 𝕜 X) ∧
      ¬ Dense (numericalRadiusAttainingSet 𝕜 W) ∧
      compactOperators 𝕜 X X ⊆ closure (numericalRadiusAttainingSet 𝕜 X ∩ compactOperators 𝕜 X X) ∧
      ¬ (compactOperators 𝕜 W W ⊆
          closure (numericalRadiusAttainingSet 𝕜 W ∩ compactOperators 𝕜 W W)) := by
  intro W X
  have hLS : IsLSummand 𝕜 X W :=
    ⟨𝕜, inferInstance, inferInstance,
      ⟨AbsoluteSum.subsingletonLeftChangeNorm a AbsoluteNorm.l1 𝕜 W 𝕜⟩⟩
  have hMS : IsMSummand 𝕜 X W :=
    ⟨𝕜, inferInstance, inferInstance,
      ⟨AbsoluteSum.subsingletonLeftChangeNorm a AbsoluteNorm.linfty 𝕜 W 𝕜⟩⟩
  have hempty : numericalRadiusAttainingSet 𝕜 W = ∅ :=
    Set.eq_empty_of_forall_notMem
      (not_isNumericalRadiusAttaining_of_subsingleton (𝕜 := 𝕜) (X := W))
  refine ⟨hLS, hMS, hLS.isTypeOneAbsoluteSummand, hMS.isTypeInftyAbsoluteSummand,
    ⟨𝕜, inferInstance, inferInstance, ⟨LinearIsometryEquiv.refl 𝕜 _⟩⟩,
    fun S ↦ ⟨AbsoluteSum.isNumericalRadiusAttaining_subsingleton_left_field S,
      AbsoluteSum.isCompactOperator_subsingleton_left_field S⟩,
    AbsoluteSum.dense_nra_subsingleton_left_field, ?_,
    AbsoluteSum.compact_subset_closure_nra_subsingleton_left_field, ?_⟩
  · rw [hempty, dense_iff_closure_eq, closure_empty]
    intro h0
    exact Set.notMem_empty (0 : W →L[𝕜] W) (h0.symm ▸ Set.mem_univ _)
  · intro hsub
    have h0 : (0 : W →L[𝕜] W) ∈ compactOperators 𝕜 W W := isCompactOperator_zero
    have hmem := hsub h0
    rw [hempty, Set.empty_inter, closure_empty] at hmem
    exact hmem

/-- Sharpness of `Nontrivial W` in `NRADensitySummandConjectureFor` and
`CompactNRADensitySummandConjectureFor`: for `W = PUnit` and `X = W ⊕₁ 𝕜`, `W` is an $L$-summand
(hence a type-$1$ absolute summand) of `X` and `NRA(X)` (resp. `NRA(X) ∩ K(X)`) is dense in
`X →L[𝕜] X` (resp. `K(X)`), yet `NRA(W)` is not dense in `W →L[𝕜] W` and `K(W)` is not contained in
`closure (NRA(W) ∩ K(W))`. -/
theorem exists_subsingleton_summand_dense_nra_not_dense (𝕜 : Type u) [RCLike 𝕜] :
    IsLSummand 𝕜 (AbsoluteSum AbsoluteNorm.l1 PUnit.{u + 1} 𝕜) PUnit.{u + 1} ∧
      Dense (numericalRadiusAttainingSet 𝕜 (AbsoluteSum AbsoluteNorm.l1 PUnit.{u + 1} 𝕜)) ∧
      ¬ Dense (numericalRadiusAttainingSet 𝕜 PUnit.{u + 1}) ∧
      compactOperators 𝕜 (AbsoluteSum AbsoluteNorm.l1 PUnit.{u + 1} 𝕜)
          (AbsoluteSum AbsoluteNorm.l1 PUnit.{u + 1} 𝕜) ⊆
        closure (numericalRadiusAttainingSet 𝕜 (AbsoluteSum AbsoluteNorm.l1 PUnit.{u + 1} 𝕜) ∩
          compactOperators 𝕜 (AbsoluteSum AbsoluteNorm.l1 PUnit.{u + 1} 𝕜)
            (AbsoluteSum AbsoluteNorm.l1 PUnit.{u + 1} 𝕜)) ∧
      ¬ (compactOperators 𝕜 PUnit.{u + 1} PUnit.{u + 1} ⊆
          closure (numericalRadiusAttainingSet 𝕜 PUnit.{u + 1} ∩
            compactOperators 𝕜 PUnit.{u + 1} PUnit.{u + 1})) := by
  rcases exists_subsingleton_summand_dense_nra_not_dense_of_absoluteNorm AbsoluteNorm.l1 𝕜 with
    ⟨hLS, -, -, -, -, -, hd, hnd, hc, hnc⟩
  exact ⟨hLS, hd, hnd, hc, hnc⟩

end PaperLib.BishopPhelpsBollobas
