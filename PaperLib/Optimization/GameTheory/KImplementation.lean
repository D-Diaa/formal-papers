module

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weak Dominance and Monderer–Tennenholtz Singleton $k$-Implementation

This module develops weak dominance in strategic-form games and Monderer–Tennenholtz singleton
$k$-implementation theory (Monderer and Tennenholtz, *k-Implementation*, J. Artif. Intell. Res.
21 (2004), 37–62) over arbitrary player index types `ι` and action types `X : ι → Type*`, built
on `PaperLib.Optimization.GameTheory.Basic` under standard Lean axioms:

- **Weak dominance**: constrained and unconstrained weak dominance (`WeaklyDominatesOn`,
  `WeaklyDominates`) and weakly dominant strategies (`IsWeaklyDominantOn`, `IsWeaklyDominant`),
  with strict-to-weak implication, irreflexivity, asymmetry, transitivity, uniqueness, best-response
  inclusion, and Nash equilibrium formation.
- **Nonnegative transfers and singleton $k$-implementation**: nonnegative transfer schedules
  (`IsNonnegTransferOn`, `IsNonnegTransfer`), transfer-augmented payoffs (`transferPayoff`),
  singleton $k$-implementation (`IsSingletonKImplementationOn`, `IsSingletonKImplementation`),
  and total realized payment (`realizedPayment`).
- **Regret lower bound and finite-game identities**: per-player and aggregate regret lower bounds
  (`playerRegretOn_le_of_isSingletonKImplementationOn`,
  `nikaidoIsodaRegretOn_le_realizedPayment_of_isSingletonKImplementationOn`), finite `Finset.sup'`
  identities (`playerRegretOn_univ_eq_sup'`, `nikaidoIsodaRegretOn_univ_eq_sum_sup'`), and
  zero-cost Nash equilibrium equivalence
  (`nikaidoIsodaRegretOn_univ_eq_zero_iff_isNashEquilibrium`).
- **Constructive optimal transfer and attainment**: the Monderer–Tennenholtz transfer rule
  (`optimalSingletonTransferOn`, `optimalSingletonTransfer`) attaining minimum per-player and
  aggregate payments (`isSingletonKImplementationOn_optimalSingletonTransferOn`,
  `isSingletonKImplementation_optimalSingletonTransfer`, `realizedPayment_optimalSingletonTransfer`,
  `isLeast_playerPayment_singletonKImplementation`,
  `isLeast_realizedPayment_singletonKImplementation`).
- **Infimum characterization**: $\varepsilon$-perturbed strict-dominance transfers
  (`epsSingletonTransferOn`, `epsSingletonTransfer`) proving `IsGLB` of realized payments at
  `nikaidoIsodaRegretOn` for arbitrary finite games
  (`isGLB_realizedPayment_singletonKImplementationOn`,
  `isGLB_realizedPayment_singletonKImplementation`).
- **Sharpness and concrete witnesses**: non-attainment of the infimum in a one-player, two-action
  zero game (`realizedPayment_pos_of_isSingletonKImplementation_fin1`,
  `not_exists_min_singletonKImplementation_fin1`), exact Prisoner's Dilemma implementation costs
  (`2` for mutual cooperation, `0` for mutual defection), and weak-without-strict dominance under
  the optimal transfer.

## Main declarations

- `GameTheory.WeaklyDominatesOn`, `GameTheory.WeaklyDominates`, `GameTheory.IsWeaklyDominantOn`,
  `GameTheory.IsWeaklyDominant`: weak dominance and weakly dominant strategies.
- `GameTheory.IsNonnegTransferOn`, `GameTheory.IsNonnegTransfer`, `GameTheory.transferPayoff`,
  `GameTheory.IsSingletonKImplementationOn`, `GameTheory.IsSingletonKImplementation`,
  `GameTheory.realizedPayment`: nonnegative transfers and singleton $k$-implementation.
- `GameTheory.playerRegretOn_le_of_isSingletonKImplementationOn`,
  `GameTheory.nikaidoIsodaRegretOn_le_realizedPayment_of_isSingletonKImplementationOn`,
  `GameTheory.playerRegretOn_univ_eq_sup'`, `GameTheory.nikaidoIsodaRegretOn_univ_eq_sum_sup'`,
  `GameTheory.nikaidoIsodaRegretOn_univ_eq_zero_iff_isNashEquilibrium`: lower bounds and finite
  regret identities.
- `GameTheory.optimalSingletonTransferOn`, `GameTheory.optimalSingletonTransfer`,
  `GameTheory.isSingletonKImplementationOn_optimalSingletonTransferOn`,
  `GameTheory.isSingletonKImplementation_optimalSingletonTransfer`,
  `GameTheory.isLeast_playerPayment_singletonKImplementation`,
  `GameTheory.isLeast_realizedPayment_singletonKImplementation`: Monderer–Tennenholtz attainment
  theorem.
- `GameTheory.epsSingletonTransferOn`, `GameTheory.epsSingletonTransfer`,
  `GameTheory.isGLB_realizedPayment_singletonKImplementationOn`,
  `GameTheory.isGLB_realizedPayment_singletonKImplementation`: infimum characterization for
  arbitrary finite games.
- `GameTheory.not_exists_min_singletonKImplementation_fin1`,
  `GameTheory.prisonersDilemma_singletonKPayment_cooperate`,
  `GameTheory.prisonersDilemma_singletonKPayment_defect`: sharpness and Prisoner's Dilemma
  witnesses.
-/

public section

namespace GameTheory

section WeakDominance

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- Strategy $y \in S_i$ weakly dominates strategy $z \in S_i$ for player $i$ on $S$ if both lie
in $S_i$, $u_i(x_{-i}, z) \le u_i(x_{-i}, y)$ for every feasible profile $x \in \prod_j S_j$,
and strict inequality holds at some feasible profile $x \in \prod_j S_j$. -/
def WeaklyDominatesOn [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (y z : X i) : Prop :=
  y ∈ S i ∧ z ∈ S i ∧
    (∀ x ∈ Set.pi Set.univ S, u i (Function.update x i z) ≤ u i (Function.update x i y)) ∧
    ∃ x ∈ Set.pi Set.univ S, u i (Function.update x i z) < u i (Function.update x i y)

/-- Definitional equality for `WeaklyDominatesOn`. -/
theorem weaklyDominatesOn_def [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (y z : X i) :
    WeaklyDominatesOn S u i y z =
      (y ∈ S i ∧ z ∈ S i ∧
        (∀ x ∈ Set.pi Set.univ S, u i (Function.update x i z) ≤ u i (Function.update x i y)) ∧
        ∃ x ∈ Set.pi Set.univ S, u i (Function.update x i z) < u i (Function.update x i y)) := by
  rfl

/-- Logical characterization of `WeaklyDominatesOn`. -/
@[grind =]
theorem weaklyDominatesOn_iff [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i} :
    WeaklyDominatesOn S u i y z ↔
      y ∈ S i ∧ z ∈ S i ∧
        (∀ x ∈ Set.pi Set.univ S, u i (Function.update x i z) ≤ u i (Function.update x i y)) ∧
        ∃ x ∈ Set.pi Set.univ S, u i (Function.update x i z) < u i (Function.update x i y) := by
  rfl

/-- Strategy $y : X_i$ weakly dominates strategy $z : X_i$ for player $i$ across all profiles
$x : \prod_j X_j$ if $u_i(x_{-i}, z) \le u_i(x_{-i}, y)$ for all $x$ with strict inequality at
some profile $x$. -/
def WeaklyDominates [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (i : ι) (y z : X i) : Prop :=
  (∀ x : ∀ j, X j, u i (Function.update x i z) ≤ u i (Function.update x i y)) ∧
    ∃ x : ∀ j, X j, u i (Function.update x i z) < u i (Function.update x i y)

/-- Definitional equality for `WeaklyDominates`. -/
theorem weaklyDominates_def [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (i : ι) (y z : X i) :
    WeaklyDominates u i y z =
      ((∀ x : ∀ j, X j, u i (Function.update x i z) ≤ u i (Function.update x i y)) ∧
        ∃ x : ∀ j, X j, u i (Function.update x i z) < u i (Function.update x i y)) := by
  rfl

/-- Logical characterization of `WeaklyDominates`. -/
@[simp, grind =]
theorem weaklyDominates_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i} :
    WeaklyDominates u i y z ↔
      (∀ x : ∀ j, X j, u i (Function.update x i z) ≤ u i (Function.update x i y)) ∧
        ∃ x : ∀ j, X j, u i (Function.update x i z) < u i (Function.update x i y) := by
  rfl

/-- Constrained weak dominance on `Set.univ` coincides with `WeaklyDominates`. -/
@[simp]
theorem weaklyDominatesOn_univ_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i} :
    WeaklyDominatesOn (fun _ ↦ Set.univ) u i y z ↔ WeaklyDominates u i y z := by
  simp only [weaklyDominatesOn_iff, Set.mem_univ, Set.mem_pi, implies_true, true_and,
    forall_const, weaklyDominates_iff]

/-- Strict dominance on a nonempty feasible product space implies weak dominance. -/
theorem StrictlyDominatesOn.weaklyDominatesOn [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i}
    (h : StrictlyDominatesOn S u i y z) (hne : (Set.pi Set.univ S).Nonempty) :
    WeaklyDominatesOn S u i y z := by
  rw [strictlyDominatesOn_iff] at h
  rw [weaklyDominatesOn_iff]
  obtain ⟨x, hx⟩ := hne
  exact ⟨h.1, h.2.1, fun x' hx' ↦ (h.2.2 x' hx').le, ⟨x, hx, h.2.2 x hx⟩⟩

/-- Constrained weak dominance is irreflexive. -/
theorem WeaklyDominatesOn.irrefl [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y : X i} :
    ¬ WeaklyDominatesOn S u i y y := by
  intro h
  rw [weaklyDominatesOn_iff] at h
  obtain ⟨x, _, hlt⟩ := h.2.2.2
  exact lt_irrefl _ hlt

/-- Constrained weak dominance is asymmetric in any preorder. -/
theorem WeaklyDominatesOn.asymm [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i}
    (h1 : WeaklyDominatesOn S u i y z) (h2 : WeaklyDominatesOn S u i z y) :
    False := by
  rw [weaklyDominatesOn_iff] at h1 h2
  obtain ⟨x, hx, hlt⟩ := h1.2.2.2
  exact not_lt_of_ge (h2.2.2.1 x hx) hlt

/-- Constrained weak dominance is transitive in any preorder. -/
theorem WeaklyDominatesOn.trans [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y z w : X i}
    (h1 : WeaklyDominatesOn S u i y z) (h2 : WeaklyDominatesOn S u i z w) :
    WeaklyDominatesOn S u i y w := by
  rw [weaklyDominatesOn_iff] at h1 h2 ⊢
  obtain ⟨x, hx, hlt⟩ := h2.2.2.2
  exact ⟨h1.1, h2.2.1, fun x' hx' ↦ (h2.2.2.1 x' hx').trans (h1.2.2.1 x' hx'),
    ⟨x, hx, lt_of_lt_of_le hlt (h1.2.2.1 x hx)⟩⟩

/-- Unconstrained weak dominance is irreflexive. -/
theorem WeaklyDominates.irrefl [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {y : X i} :
    ¬ WeaklyDominates u i y y := by
  rw [← weaklyDominatesOn_univ_iff]
  exact WeaklyDominatesOn.irrefl

/-- Unconstrained weak dominance is asymmetric in any preorder. -/
theorem WeaklyDominates.asymm [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i}
    (h1 : WeaklyDominates u i y z) (h2 : WeaklyDominates u i z y) :
    False :=
  (weaklyDominatesOn_univ_iff.mpr h1).asymm (weaklyDominatesOn_univ_iff.mpr h2)

/-- Strategy $y \in S_i$ is weakly dominant for player $i$ on $S$ if it weakly dominates every
distinct feasible alternative $z \in S_i \setminus \{y\}$. -/
def IsWeaklyDominantOn [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (y : X i) : Prop :=
  y ∈ S i ∧ ∀ z ∈ S i, z ≠ y → WeaklyDominatesOn S u i y z

/-- Definitional equality for `IsWeaklyDominantOn`. -/
theorem isWeaklyDominantOn_def [DecidableEq ι] [Preorder β] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → β) (i : ι) (y : X i) :
    IsWeaklyDominantOn S u i y =
      (y ∈ S i ∧ ∀ z ∈ S i, z ≠ y → WeaklyDominatesOn S u i y z) := by
  rfl

/-- Logical characterization of `IsWeaklyDominantOn`. -/
@[grind =]
theorem isWeaklyDominantOn_iff [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y : X i} :
    IsWeaklyDominantOn S u i y ↔
      y ∈ S i ∧ ∀ z ∈ S i, z ≠ y → WeaklyDominatesOn S u i y z := by
  rfl

/-- Strategy $y : X_i$ is weakly dominant for player $i$ if it weakly dominates every distinct
action $z \ne y$ across all strategy profiles. -/
def IsWeaklyDominant [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (i : ι) (y : X i) : Prop :=
  ∀ z : X i, z ≠ y → WeaklyDominates u i y z

/-- Definitional equality for `IsWeaklyDominant`. -/
theorem isWeaklyDominant_def [DecidableEq ι] [Preorder β]
    (u : ι → (∀ j, X j) → β) (i : ι) (y : X i) :
    IsWeaklyDominant u i y = (∀ z : X i, z ≠ y → WeaklyDominates u i y z) := by
  rfl

/-- Logical characterization of `IsWeaklyDominant`. -/
@[simp, grind =]
theorem isWeaklyDominant_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {y : X i} :
    IsWeaklyDominant u i y ↔ ∀ z : X i, z ≠ y → WeaklyDominates u i y z := by
  rfl

/-- Constrained weak dominance of a strategy on `Set.univ` coincides with `IsWeaklyDominant`. -/
@[simp]
theorem isWeaklyDominantOn_univ_iff [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {y : X i} :
    IsWeaklyDominantOn (fun _ ↦ Set.univ) u i y ↔ IsWeaklyDominant u i y := by
  simp only [isWeaklyDominantOn_iff, Set.mem_univ, true_and, forall_const,
    weaklyDominatesOn_univ_iff, isWeaklyDominant_iff]

/-- A constrained weakly dominant strategy for player $i$ belongs to $S_i$. -/
theorem IsWeaklyDominantOn.mem [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y : X i} (h : IsWeaklyDominantOn S u i y) :
    y ∈ S i :=
  (isWeaklyDominantOn_iff.mp h).1

/-- A constrained weakly dominant strategy for player $i$ is unique if it exists. -/
theorem IsWeaklyDominantOn.unique [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i}
    (hy : IsWeaklyDominantOn S u i y) (hz : IsWeaklyDominantOn S u i z) :
    y = z := by
  rw [isWeaklyDominantOn_iff] at hy hz
  by_contra hne
  exact (hy.2 z hz.1 (Ne.symm hne)).asymm (hz.2 y hy.1 hne)

/-- An unconstrained weakly dominant strategy for player $i$ is unique if it exists. -/
theorem IsWeaklyDominant.unique [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {i : ι} {y z : X i}
    (hy : IsWeaklyDominant u i y) (hz : IsWeaklyDominant u i z) :
    y = z :=
  (isWeaklyDominantOn_univ_iff.mpr hy).unique (isWeaklyDominantOn_univ_iff.mpr hz)

/-- A constrained weakly dominant strategy is a constrained best response against every feasible
profile $x \in \prod_j S_j$. -/
theorem IsWeaklyDominantOn.isBestResponseOn [DecidableEq ι] [Preorder β] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y : X i} {x : ∀ j, X j}
    (hy : IsWeaklyDominantOn S u i y) (hx : x ∈ Set.pi Set.univ S) :
    IsBestResponseOn S u i x y := by
  rw [isWeaklyDominantOn_iff] at hy
  rw [isBestResponseOn_iff]
  refine ⟨hy.1, fun z hz ↦ ?_⟩
  by_cases hzy : z = y
  · subst hzy
    exact le_rfl
  · exact (weaklyDominatesOn_iff.mp (hy.2 z hz hzy)).2.2.1 x hx

/-- Any profile whose coordinates are constrained weakly dominant on $S$ is a constrained pure Nash
equilibrium on $S$. -/
theorem isNashEquilibriumOn_of_forall_isWeaklyDominantOn [DecidableEq ι] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {x : ∀ j, X j}
    (h : ∀ i, IsWeaklyDominantOn S u i (x i)) :
    IsNashEquilibriumOn S u x := by
  rw [isNashEquilibriumOn_iff_forall_isBestResponseOn]
  have hx : x ∈ Set.pi Set.univ S := fun i _ ↦ (h i).mem
  exact fun i ↦ (h i).isBestResponseOn hx

/-- Any profile whose coordinates are unconstrained weakly dominant is a pure Nash equilibrium. -/
theorem isNashEquilibrium_of_forall_isWeaklyDominant [DecidableEq ι] [Preorder β]
    {u : ι → (∀ j, X j) → β} {x : ∀ j, X j} (h : ∀ i, IsWeaklyDominant u i (x i)) :
    IsNashEquilibrium u x :=
  isNashEquilibriumOn_univ_iff.mp
    (isNashEquilibriumOn_of_forall_isWeaklyDominantOn fun i ↦ isWeaklyDominantOn_univ_iff.mpr (h i))

end WeakDominance

section NonnegTransferAndKImplementation

variable {ι : Type*} {X : ι → Type*}

/-- A transfer schedule $v_i : \prod_j X_j \to \mathbb{R}$ is nonnegative on $S$ if
$v_i(x) \ge 0$ for every player $i$ and feasible profile $x \in \prod_j S_j$. -/
def IsNonnegTransferOn (S : ∀ i, Set (X i)) (v : ι → (∀ j, X j) → ℝ) : Prop :=
  ∀ i, ∀ x ∈ Set.pi Set.univ S, 0 ≤ v i x

/-- Definitional equality for `IsNonnegTransferOn`. -/
theorem isNonnegTransferOn_def (S : ∀ i, Set (X i)) (v : ι → (∀ j, X j) → ℝ) :
    IsNonnegTransferOn S v = (∀ i, ∀ x ∈ Set.pi Set.univ S, 0 ≤ v i x) := by
  rfl

/-- Logical characterization of `IsNonnegTransferOn`. -/
@[grind =]
theorem isNonnegTransferOn_iff {S : ∀ i, Set (X i)} {v : ι → (∀ j, X j) → ℝ} :
    IsNonnegTransferOn S v ↔ ∀ i, ∀ x ∈ Set.pi Set.univ S, 0 ≤ v i x := by
  rfl

/-- A transfer schedule $v_i : \prod_j X_j \to \mathbb{R}$ is globally nonnegative if
$v_i(x) \ge 0$ for every player $i$ and every profile $x$. -/
def IsNonnegTransfer (v : ι → (∀ j, X j) → ℝ) : Prop :=
  ∀ i x, 0 ≤ v i x

/-- Definitional equality for `IsNonnegTransfer`. -/
theorem isNonnegTransfer_def (v : ι → (∀ j, X j) → ℝ) :
    IsNonnegTransfer v = (∀ i x, 0 ≤ v i x) := by
  rfl

/-- Logical characterization of `IsNonnegTransfer`. -/
@[simp, grind =]
theorem isNonnegTransfer_iff {v : ι → (∀ j, X j) → ℝ} :
    IsNonnegTransfer v ↔ ∀ i x, 0 ≤ v i x := by
  rfl

/-- Constrained nonnegativity on `Set.univ` coincides with `IsNonnegTransfer`. -/
@[simp]
theorem isNonnegTransferOn_univ_iff {v : ι → (∀ j, X j) → ℝ} :
    IsNonnegTransferOn (fun _ ↦ Set.univ) v ↔ IsNonnegTransfer v := by
  simp only [isNonnegTransferOn_iff, Set.mem_pi, Set.mem_univ, implies_true, forall_const,
    isNonnegTransfer_iff]

/-- The transfer-augmented utility profile $(u + v)_i(x) = u_i(x) + v_i(x)$. -/
def transferPayoff (u v : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) : ℝ :=
  u i x + v i x

/-- Definitional equality for `transferPayoff`. -/
theorem transferPayoff_def (u v : ι → (∀ j, X j) → ℝ) :
    transferPayoff u v = fun i x ↦ u i x + v i x := by
  rfl

/-- Pointwise evaluation of `transferPayoff`. -/
@[simp, grind =]
theorem transferPayoff_apply (u v : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) :
    transferPayoff u v i x = u i x + v i x := by
  rfl

/-- A transfer schedule $v$ is a constrained singleton $k$-implementation of profile $z$ on $S$
if $v$ is nonnegative on $\prod_j S_j$ and $z_i$ is weakly dominant for every player $i$ in the
transfer-augmented game $u + v$ on $S$. -/
def IsSingletonKImplementationOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (v : ι → (∀ j, X j) → ℝ) : Prop :=
  IsNonnegTransferOn S v ∧ ∀ i, IsWeaklyDominantOn S (transferPayoff u v) i (z i)

/-- Definitional equality for `IsSingletonKImplementationOn`. -/
theorem isSingletonKImplementationOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (v : ι → (∀ j, X j) → ℝ) :
    IsSingletonKImplementationOn S u z v =
      (IsNonnegTransferOn S v ∧ ∀ i, IsWeaklyDominantOn S (transferPayoff u v) i (z i)) := by
  rfl

/-- Logical characterization of `IsSingletonKImplementationOn`. -/
@[grind =]
theorem isSingletonKImplementationOn_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {v : ι → (∀ j, X j) → ℝ} :
    IsSingletonKImplementationOn S u z v ↔
      IsNonnegTransferOn S v ∧ ∀ i, IsWeaklyDominantOn S (transferPayoff u v) i (z i) := by
  rfl

/-- A transfer schedule $v$ is an unconstrained singleton $k$-implementation of profile $z$ if $v$
is globally nonnegative and $z_i$ is weakly dominant for every player $i$ in $u + v$. -/
def IsSingletonKImplementation [DecidableEq ι] (u : ι → (∀ j, X j) → ℝ)
    (z : ∀ j, X j) (v : ι → (∀ j, X j) → ℝ) : Prop :=
  IsNonnegTransfer v ∧ ∀ i, IsWeaklyDominant (transferPayoff u v) i (z i)

/-- Definitional equality for `IsSingletonKImplementation`. -/
theorem isSingletonKImplementation_def [DecidableEq ι] (u : ι → (∀ j, X j) → ℝ)
    (z : ∀ j, X j) (v : ι → (∀ j, X j) → ℝ) :
    IsSingletonKImplementation u z v =
      (IsNonnegTransfer v ∧ ∀ i, IsWeaklyDominant (transferPayoff u v) i (z i)) := by
  rfl

/-- Logical characterization of `IsSingletonKImplementation`. -/
@[simp, grind =]
theorem isSingletonKImplementation_iff [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ}
    {z : ∀ j, X j} {v : ι → (∀ j, X j) → ℝ} :
    IsSingletonKImplementation u z v ↔
      IsNonnegTransfer v ∧ ∀ i, IsWeaklyDominant (transferPayoff u v) i (z i) := by
  rfl

/-- Constrained singleton $k$-implementation on `Set.univ` coincides with
`IsSingletonKImplementation`. -/
@[simp]
theorem isSingletonKImplementationOn_univ_iff [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ}
    {z : ∀ j, X j} {v : ι → (∀ j, X j) → ℝ} :
    IsSingletonKImplementationOn (fun _ ↦ Set.univ) u z v ↔ IsSingletonKImplementation u z v := by
  simp only [isSingletonKImplementationOn_iff, isNonnegTransferOn_univ_iff,
    isWeaklyDominantOn_univ_iff, isSingletonKImplementation_iff]

/-- The target profile of a constrained singleton $k$-implementation lies in $\prod_j S_j$. -/
theorem IsSingletonKImplementationOn.mem [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {v : ι → (∀ j, X j) → ℝ}
    (h : IsSingletonKImplementationOn S u z v) :
    z ∈ Set.pi Set.univ S :=
  fun i _ ↦ ((isSingletonKImplementationOn_iff.mp h).2 i).mem

/-- A constrained singleton $k$-implementation makes $z$ a pure Nash equilibrium of $u + v$ on
$S$. -/
theorem IsSingletonKImplementationOn.isNashEquilibriumOn [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {v : ι → (∀ j, X j) → ℝ}
    (h : IsSingletonKImplementationOn S u z v) :
    IsNashEquilibriumOn S (transferPayoff u v) z :=
  isNashEquilibriumOn_of_forall_isWeaklyDominantOn (isSingletonKImplementationOn_iff.mp h).2

/-- An unconstrained singleton $k$-implementation makes $z$ a pure Nash equilibrium of $u + v$. -/
theorem IsSingletonKImplementation.isNashEquilibrium [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ}
    {z : ∀ j, X j} {v : ι → (∀ j, X j) → ℝ} (h : IsSingletonKImplementation u z v) :
    IsNashEquilibrium (transferPayoff u v) z :=
  isNashEquilibrium_of_forall_isWeaklyDominant (isSingletonKImplementation_iff.mp h).2

/-- The aggregate realized payment $\sum_{i \in \iota} v_i(z)$ incurred by a transfer schedule $v$
at profile $z$. -/
def realizedPayment [Fintype ι] (v : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) : ℝ :=
  ∑ i, v i z

/-- Definitional equality for `realizedPayment`. -/
theorem realizedPayment_def [Fintype ι] (v : ι → (∀ j, X j) → ℝ) :
    realizedPayment v = fun z ↦ ∑ i, v i z := by
  rfl

/-- Pointwise evaluation of `realizedPayment`. -/
@[simp, grind =]
theorem realizedPayment_apply [Fintype ι] (v : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    realizedPayment v z = ∑ i, v i z := by
  rfl

/-- The realized payment of a constrained nonnegative transfer schedule at any feasible profile
$z \in \prod_j S_j$ is nonnegative. -/
theorem realizedPayment_nonneg_of_isNonnegTransferOn [Fintype ι] {S : ∀ i, Set (X i)}
    {v : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} (hv : IsNonnegTransferOn S v)
    (hz : z ∈ Set.pi Set.univ S) :
    0 ≤ realizedPayment v z := by
  rw [realizedPayment_apply]
  exact Finset.sum_nonneg fun i _ ↦ isNonnegTransferOn_iff.mp hv i z hz

/-- The realized payment of a globally nonnegative transfer schedule is nonnegative. -/
theorem realizedPayment_nonneg [Fintype ι] {v : ι → (∀ j, X j) → ℝ} (hv : IsNonnegTransfer v)
    (z : ∀ j, X j) :
    0 ≤ realizedPayment v z :=
  realizedPayment_nonneg_of_isNonnegTransferOn (isNonnegTransferOn_univ_iff.mpr hv)
    (fun _ _ ↦ trivial)

end NonnegTransferAndKImplementation

section RegretLowerBound

variable {ι : Type*} {X : ι → Type*}

/-- Helper: updating a feasible profile $x \in \prod_j S_j$ at coordinate $i$ with $y \in S_i$
stays in $\prod_j S_j$. -/
private lemma update_mem_pi [DecidableEq ι] {S : ∀ i, Set (X i)} {x : ∀ j, X j} {i : ι} {y : X i}
    (hx : x ∈ Set.pi Set.univ S) (hy : y ∈ S i) :
    Function.update x i y ∈ Set.pi Set.univ S := by
  intro j _
  by_cases hji : j = i
  · subst hji
    simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j trivial

/-- Monderer–Tennenholtz per-player lower bound: in any constrained singleton $k$-implementation
$v$ of $z$ on $S$, player $i$'s realized transfer $v_i(z)$ is at least player $i$'s unilateral
regret `playerRegretOn S u i z`. -/
theorem playerRegretOn_le_of_isSingletonKImplementationOn [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {v : ι → (∀ j, X j) → ℝ}
    (h : IsSingletonKImplementationOn S u z v) (i : ι) :
    playerRegretOn S u i z ≤ v i z := by
  have hz : z ∈ Set.pi Set.univ S := h.mem
  have hne : IsNashEquilibriumOn S (transferPayoff u v) z := h.isNashEquilibriumOn
  have hv_nonneg_all := isNonnegTransferOn_iff.mp (isSingletonKImplementationOn_iff.mp h).1
  rw [playerRegretOn_def]
  refine csSup_le (Set.Nonempty.image _ ⟨z i, hz i trivial⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hle : u i (Function.update z i y) + v i (Function.update z i y) ≤ u i z + v i z := by
    simpa only [transferPayoff_apply] using hne.le (i := i) hy
  have hv_nonneg : 0 ≤ v i (Function.update z i y) := hv_nonneg_all i _ (update_mem_pi hz hy)
  linarith

/-- Unconstrained per-player lower bound: in any singleton $k$-implementation $v$ of $z$,
player $i$'s realized transfer $v_i(z)$ is at least `playerRegretOn (fun _ ↦ Set.univ) u i z`. -/
theorem playerRegretOn_univ_le_of_isSingletonKImplementation [DecidableEq ι]
    {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {v : ι → (∀ j, X j) → ℝ}
    (h : IsSingletonKImplementation u z v) (i : ι) :
    playerRegretOn (fun _ ↦ Set.univ) u i z ≤ v i z :=
  playerRegretOn_le_of_isSingletonKImplementationOn (isSingletonKImplementationOn_univ_iff.mpr h) i

/-- Monderer–Tennenholtz aggregate lower bound: the total realized payment of any constrained
singleton $k$-implementation $v$ of $z$ on $S$ is at least the aggregate Nikaido–Isoda regret
`nikaidoIsodaRegretOn S u z`. -/
theorem nikaidoIsodaRegretOn_le_realizedPayment_of_isSingletonKImplementationOn [Fintype ι]
    [DecidableEq ι] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j}
    {v : ι → (∀ j, X j) → ℝ} (h : IsSingletonKImplementationOn S u z v) :
    nikaidoIsodaRegretOn S u z ≤ realizedPayment v z := by
  have hz : z ∈ Set.pi Set.univ S := h.mem
  have hne : IsNashEquilibriumOn S (transferPayoff u v) z := h.isNashEquilibriumOn
  have hv_nonneg_all := isNonnegTransferOn_iff.mp (isSingletonKImplementationOn_iff.mp h).1
  rw [nikaidoIsodaRegretOn_def, realizedPayment_apply]
  refine csSup_le ⟨nikaidoIsoda u z z, z, hz, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [nikaidoIsoda_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hyi : y i ∈ S i := hy i trivial
  have hle : u i (Function.update z i (y i)) + v i (Function.update z i (y i)) ≤ u i z + v i z := by
    simpa only [transferPayoff_apply] using hne.le (i := i) hyi
  have hv_nonneg : 0 ≤ v i (Function.update z i (y i)) := hv_nonneg_all i _ (update_mem_pi hz hyi)
  linarith

/-- Unconstrained aggregate lower bound: the realized payment of any singleton $k$-implementation
$v$ of $z$ is at least `nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z`. -/
theorem nikaidoIsodaRegretOn_univ_le_realizedPayment_of_isSingletonKImplementation [Fintype ι]
    [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {v : ι → (∀ j, X j) → ℝ}
    (h : IsSingletonKImplementation u z v) :
    nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z ≤ realizedPayment v z :=
  nikaidoIsodaRegretOn_le_realizedPayment_of_isSingletonKImplementationOn
    (isSingletonKImplementationOn_univ_iff.mpr h)

/-- In a finite action space, unconstrained per-player regret equals the finite maximum
`Finset.sup'` of unilateral deviation gains. -/
theorem playerRegretOn_univ_eq_sup' [DecidableEq ι] {i : ι} [Fintype (X i)] [Nonempty (X i)]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    playerRegretOn (fun _ ↦ Set.univ) u i z =
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ u i (Function.update z i y) - u i z) := by
  rw [playerRegretOn_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨z i, trivial⟩) ?_
    rintro _ ⟨y, -, rfl⟩
    exact Finset.le_sup' (f := fun y ↦ u i (Function.update z i y) - u i z) (Finset.mem_univ y)
  · refine Finset.sup'_le _ _ fun y _ ↦ ?_
    exact le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ (Set.mem_univ y))

/-- In a finite game, unconstrained aggregate Nikaido–Isoda regret equals the sum over players of
their finite maximum unilateral deviation gains. -/
theorem nikaidoIsodaRegretOn_univ_eq_sum_sup' [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z =
      ∑ i, Finset.univ.sup' Finset.univ_nonempty (fun y ↦ u i (Function.update z i y) - u i z) := by
  rw [nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun i ↦ ⟨z i, trivial⟩)
    fun i ↦ (Set.toFinite _).bddAbove]
  exact Finset.sum_congr rfl fun i _ ↦ playerRegretOn_univ_eq_sup' u z

/-- In a finite game, unconstrained Nikaido–Isoda regret vanishes at $z$ if and only if $z$ is a
pure Nash equilibrium. -/
theorem nikaidoIsodaRegretOn_univ_eq_zero_iff_isNashEquilibrium [Fintype ι] [DecidableEq ι]
    [∀ i, Finite (X i)] (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z = 0 ↔ IsNashEquilibrium u z := by
  rw [← isNashEquilibriumOn_univ_iff,
    isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero (fun _ _ ↦ trivial)
      fun i ↦ (Set.toFinite _).bddAbove]

end RegretLowerBound

section OptimalSingletonTransfer

variable {ι : Type*} {X : ι → Type*}

/-- The constructive Monderer–Tennenholtz optimal transfer rule for implementing profile $z$ on
feasible sets $S$: it pays $0$ whenever $x_i \ne z_i$, pays exact unilateral regret
`playerRegretOn S u i z` at the target profile $x = z$, and pays `playerRegretOn S u i x + 1`
whenever $x_i = z_i$ while some other player $j \ne i$ deviates ($x \ne z$). -/
noncomputable def optimalSingletonTransferOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (i : ι) (x : ∀ j, X j) : ℝ :=
  @ite _ (x i = z i) (Classical.propDecidable _)
    (@ite _ (x = z) (Classical.propDecidable _) (playerRegretOn S u i z)
      (playerRegretOn S u i x + 1))
    0

/-- Definitional equality for `optimalSingletonTransferOn`. -/
theorem optimalSingletonTransferOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    optimalSingletonTransferOn S u z = fun i x ↦
      @ite _ (x i = z i) (Classical.propDecidable _)
        (@ite _ (x = z) (Classical.propDecidable _) (playerRegretOn S u i z)
          (playerRegretOn S u i x + 1))
        0 := by
  rfl

/-- At the target profile $z$, `optimalSingletonTransferOn` pays player $i$'s unilateral
regret. -/
@[simp]
theorem optimalSingletonTransferOn_apply_self [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (i : ι) :
    optimalSingletonTransferOn S u z i z = playerRegretOn S u i z := by
  simp only [optimalSingletonTransferOn, ↓reduceIte]

/-- Whenever player $i$ deviates from $z_i$, `optimalSingletonTransferOn` pays $0$. -/
theorem optimalSingletonTransferOn_apply_ne [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {i : ι} {x : ∀ j, X j} (h : x i ≠ z i) :
    optimalSingletonTransferOn S u z i x = 0 := by
  simp only [optimalSingletonTransferOn, h, ↓reduceIte]

/-- Whenever $x_i = z_i$ and some other player deviates ($x \ne z$),
`optimalSingletonTransferOn` pays `playerRegretOn S u i x + 1`. -/
theorem optimalSingletonTransferOn_apply_eq_of_ne [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {i : ι} {x : ∀ j, X j}
    (hi : x i = z i) (hx : x ≠ z) :
    optimalSingletonTransferOn S u z i x = playerRegretOn S u i x + 1 := by
  simp only [optimalSingletonTransferOn, hi, hx, ↓reduceIte]

/-- The unconstrained Monderer–Tennenholtz optimal transfer rule for implementing profile $z$. -/
noncomputable def optimalSingletonTransfer [DecidableEq ι]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (i : ι) (x : ∀ j, X j) : ℝ :=
  optimalSingletonTransferOn (fun _ ↦ Set.univ) u z i x

/-- Definitional equality for `optimalSingletonTransfer`. -/
theorem optimalSingletonTransfer_def [DecidableEq ι] (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    optimalSingletonTransfer u z = optimalSingletonTransferOn (fun _ ↦ Set.univ) u z := by
  rfl

/-- At the target profile $z$, `optimalSingletonTransfer` pays player $i$'s unconstrained
unilateral regret. -/
@[simp]
theorem optimalSingletonTransfer_apply_self [DecidableEq ι] (u : ι → (∀ j, X j) → ℝ)
    (z : ∀ j, X j) (i : ι) :
    optimalSingletonTransfer u z i z = playerRegretOn (fun _ ↦ Set.univ) u i z :=
  optimalSingletonTransferOn_apply_self (fun _ ↦ Set.univ) u z i

/-- Whenever $x_i \ne z_i$, `optimalSingletonTransfer` pays $0$. -/
theorem optimalSingletonTransfer_apply_ne [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ}
    {z : ∀ j, X j} {i : ι} {x : ∀ j, X j} (h : x i ≠ z i) :
    optimalSingletonTransfer u z i x = 0 :=
  optimalSingletonTransferOn_apply_ne h

/-- Whenever $x_i = z_i$ and $x \ne z$, `optimalSingletonTransfer` pays
`playerRegretOn (fun _ ↦ Set.univ) u i x + 1`. -/
theorem optimalSingletonTransfer_apply_eq_of_ne [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ}
    {z : ∀ j, X j} {i : ι} {x : ∀ j, X j} (hi : x i = z i) (hx : x ≠ z) :
    optimalSingletonTransfer u z i x = playerRegretOn (fun _ ↦ Set.univ) u i x + 1 :=
  optimalSingletonTransferOn_apply_eq_of_ne hi hx

/-- Constrained Monderer–Tennenholtz validity theorem: if $z \in \prod_j S_j$, unilateral gains
are bounded above at every feasible profile $x \in \prod_j S_j$, and for every player $i$ some
feasible profile $x \in \prod_j S_j$ differs from $z$ at some other player $j \ne i$, then
`optimalSingletonTransferOn S u z` is a valid constrained singleton $k$-implementation of $z$. -/
theorem isSingletonKImplementationOn_optimalSingletonTransferOn [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j}
    (hz : z ∈ Set.pi Set.univ S)
    (hbdd : ∀ x ∈ Set.pi Set.univ S, ∀ i,
      BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i))
    (hother : ∀ i, ∃ x ∈ Set.pi Set.univ S, ∃ j ≠ i, x j ≠ z j) :
    IsSingletonKImplementationOn S u z (optimalSingletonTransferOn S u z) := by
  rw [isSingletonKImplementationOn_iff]
  refine ⟨?_, ?_⟩
  · rw [isNonnegTransferOn_iff]
    intro i x hx
    by_cases hxi : x i ≠ z i
    · rw [optimalSingletonTransferOn_apply_ne hxi]
    · push Not at hxi
      by_cases hxz : x = z
      · rw [hxz, optimalSingletonTransferOn_apply_self]
        exact playerRegretOn_nonneg (hz i trivial) (hbdd z hz i)
      · rw [optimalSingletonTransferOn_apply_eq_of_ne hxi hxz]
        have hreg : 0 ≤ playerRegretOn S u i x := playerRegretOn_nonneg (hx i trivial) (hbdd x hx i)
        linarith
  · intro i
    rw [isWeaklyDominantOn_iff]
    refine ⟨hz i trivial, fun y hy hyz ↦ ?_⟩
    rw [weaklyDominatesOn_iff]
    refine ⟨hz i trivial, hy, ?_, ?_⟩
    · intro x hx
      simp only [transferPayoff_apply]
      have hupd_z_mem : Function.update x i (z i) ∈ Set.pi Set.univ S :=
        update_mem_pi hx (hz i trivial)
      have hvy : optimalSingletonTransferOn S u z i (Function.update x i y) = 0 :=
        optimalSingletonTransferOn_apply_ne (by simpa only [Function.update_self] using hyz)
      have hgain : u i (Function.update x i y) - u i (Function.update x i (z i)) ≤
          playerRegretOn S u i (Function.update x i (z i)) := by
        rw [playerRegretOn_def]
        have hmem : u i (Function.update x i y) - u i (Function.update x i (z i)) ∈
            (fun w ↦ u i (Function.update (Function.update x i (z i)) i w) -
              u i (Function.update x i (z i))) '' S i :=
          ⟨y, hy, by simp only [Function.update_idem]⟩
        exact le_csSup (hbdd _ hupd_z_mem i) hmem
      rw [hvy]
      by_cases hxz : Function.update x i (z i) = z
      · rw [hxz, optimalSingletonTransferOn_apply_self]
        rw [hxz] at hgain
        linarith
      · rw [optimalSingletonTransferOn_apply_eq_of_ne (Function.update_self i (z i) x) hxz]
        linarith
    · obtain ⟨x, hx, j, hji, hxj⟩ := hother i
      refine ⟨x, hx, ?_⟩
      simp only [transferPayoff_apply]
      have hupd_z_mem : Function.update x i (z i) ∈ Set.pi Set.univ S :=
        update_mem_pi hx (hz i trivial)
      have hupd_ne : Function.update x i (z i) ≠ z := by
        intro heq
        have hj := congr_fun heq j
        rw [Function.update_of_ne hji] at hj
        exact hxj hj
      have hvy : optimalSingletonTransferOn S u z i (Function.update x i y) = 0 :=
        optimalSingletonTransferOn_apply_ne (by simpa only [Function.update_self] using hyz)
      have hvz : optimalSingletonTransferOn S u z i (Function.update x i (z i)) =
          playerRegretOn S u i (Function.update x i (z i)) + 1 :=
        optimalSingletonTransferOn_apply_eq_of_ne (Function.update_self i (z i) x) hupd_ne
      have hgain : u i (Function.update x i y) - u i (Function.update x i (z i)) ≤
          playerRegretOn S u i (Function.update x i (z i)) := by
        rw [playerRegretOn_def]
        have hmem : u i (Function.update x i y) - u i (Function.update x i (z i)) ∈
            (fun w ↦ u i (Function.update (Function.update x i (z i)) i w) -
              u i (Function.update x i (z i))) '' S i :=
          ⟨y, hy, by simp only [Function.update_idem]⟩
        exact le_csSup (hbdd _ hupd_z_mem i) hmem
      rw [hvy, hvz]
      linarith

/-- The realized payment of `optimalSingletonTransferOn S u z` at $z$ equals
`nikaidoIsodaRegretOn S u z` whenever $z \in \prod_j S_j$ and unilateral gains at $z$ are
bounded above. -/
theorem realizedPayment_optimalSingletonTransferOn [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j}
    (hz : z ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update z i y) - u i z) '' S i)) :
    realizedPayment (optimalSingletonTransferOn S u z) z = nikaidoIsodaRegretOn S u z := by
  rw [realizedPayment_apply,
    nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun i ↦ ⟨z i, hz i trivial⟩) hbdd]
  exact Finset.sum_congr rfl fun i _ ↦ optimalSingletonTransferOn_apply_self S u z i

/-- Unconstrained finite-game Monderer–Tennenholtz validity theorem: whenever there are at least
two players and each player has at least two actions, `optimalSingletonTransfer u z` is a valid
singleton $k$-implementation of any profile $z$. -/
theorem isSingletonKImplementation_optimalSingletonTransfer [DecidableEq ι] [Nontrivial ι]
    [∀ i, Finite (X i)] [∀ i, Nontrivial (X i)]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    IsSingletonKImplementation u z (optimalSingletonTransfer u z) := by
  rw [← isSingletonKImplementationOn_univ_iff, optimalSingletonTransfer_def]
  refine isSingletonKImplementationOn_optimalSingletonTransferOn (fun _ _ ↦ trivial)
    (fun _ _ _ ↦ (Set.toFinite _).bddAbove) fun i ↦ ?_
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨w, hw⟩ := exists_ne (z j)
  refine ⟨Function.update z j w, fun _ _ ↦ trivial, j, hji, ?_⟩
  simpa only [Function.update_self] using hw

/-- In a finite game, the realized payment of `optimalSingletonTransfer u z` at $z$ equals
`nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z`. -/
theorem realizedPayment_optimalSingletonTransfer [Fintype ι] [DecidableEq ι]
    [∀ i, Finite (X i)] (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    realizedPayment (optimalSingletonTransfer u z) z =
      nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z := by
  rw [optimalSingletonTransfer_def]
  exact realizedPayment_optimalSingletonTransferOn (fun _ _ ↦ trivial)
    fun _ ↦ (Set.toFinite _).bddAbove

/-- Finite-maximum form of `realizedPayment_optimalSingletonTransfer`. -/
theorem realizedPayment_optimalSingletonTransfer_eq_sum_sup' [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    realizedPayment (optimalSingletonTransfer u z) z =
      ∑ i, Finset.univ.sup' Finset.univ_nonempty (fun y ↦ u i (Function.update z i y) - u i z) := by
  rw [realizedPayment_optimalSingletonTransfer, nikaidoIsodaRegretOn_univ_eq_sum_sup']

/-- Per-player Monderer–Tennenholtz minimum payment attainment: player $i$'s minimum realized
transfer across all singleton $k$-implementations of $z$ equals
`playerRegretOn (fun _ ↦ Set.univ) u i z`. -/
theorem isLeast_playerPayment_singletonKImplementation [DecidableEq ι] [Nontrivial ι]
    [∀ i, Finite (X i)] [∀ i, Nontrivial (X i)]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (i : ι) :
    IsLeast {p : ℝ | ∃ v, IsSingletonKImplementation u z v ∧ v i z = p}
      (playerRegretOn (fun _ ↦ Set.univ) u i z) := by
  refine ⟨⟨optimalSingletonTransfer u z,
    isSingletonKImplementation_optimalSingletonTransfer u z,
    optimalSingletonTransfer_apply_self u z i⟩, ?_⟩
  rintro p ⟨v, hv, rfl⟩
  exact playerRegretOn_univ_le_of_isSingletonKImplementation hv i

/-- Finite-maximum form of `isLeast_playerPayment_singletonKImplementation`. -/
theorem isLeast_playerPayment_singletonKImplementation_sup' [DecidableEq ι] [Nontrivial ι]
    [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (i : ι) :
    IsLeast {p : ℝ | ∃ v, IsSingletonKImplementation u z v ∧ v i z = p}
      (Finset.univ.sup' Finset.univ_nonempty (fun y ↦ u i (Function.update z i y) - u i z)) := by
  rw [← playerRegretOn_univ_eq_sup']
  exact isLeast_playerPayment_singletonKImplementation u z i

/-- Monderer–Tennenholtz singleton $k$-implementation attainment theorem: in any finite game with
at least two players and at least two actions per player, the minimum realized payment required to
implement profile $z$ in weakly dominant strategies is attained and equals
$\sum_i \max_{y \in X_i} (u_i(z_{-i}, y) - u_i(z))$. -/
theorem isLeast_realizedPayment_singletonKImplementation [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    IsLeast {p : ℝ | ∃ v, IsSingletonKImplementation u z v ∧ realizedPayment v z = p}
      (∑ i, Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ u i (Function.update z i y) - u i z)) := by
  refine ⟨⟨optimalSingletonTransfer u z,
    isSingletonKImplementation_optimalSingletonTransfer u z,
    realizedPayment_optimalSingletonTransfer_eq_sum_sup' u z⟩, ?_⟩
  rintro p ⟨v, hv, rfl⟩
  rw [← nikaidoIsodaRegretOn_univ_eq_sum_sup']
  exact nikaidoIsodaRegretOn_univ_le_realizedPayment_of_isSingletonKImplementation hv

/-- Nikaido–Isoda regret form of `isLeast_realizedPayment_singletonKImplementation`. -/
theorem isLeast_realizedPayment_singletonKImplementation_regret [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [∀ i, Finite (X i)] [∀ i, Nontrivial (X i)]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    IsLeast {p : ℝ | ∃ v, IsSingletonKImplementation u z v ∧ realizedPayment v z = p}
      (nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z) := by
  refine ⟨⟨optimalSingletonTransfer u z,
    isSingletonKImplementation_optimalSingletonTransfer u z,
    realizedPayment_optimalSingletonTransfer u z⟩, ?_⟩
  rintro p ⟨v, hv, rfl⟩
  exact nikaidoIsodaRegretOn_univ_le_realizedPayment_of_isSingletonKImplementation hv

end OptimalSingletonTransfer

section InfimumCharacterization

variable {ι : Type*} {X : ι → Type*}

/-- The $\varepsilon$-perturbed transfer schedule on $S$: it pays `playerRegretOn S u i x + ε`
whenever $x_i = z_i$, and $0$ otherwise. For $\varepsilon > 0$ it makes $z_i$ strictly (hence
weakly) dominant without any player-count or action-cardinality assumptions. -/
noncomputable def epsSingletonTransferOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (ε : ℝ) (i : ι) (x : ∀ j, X j) : ℝ :=
  @ite _ (x i = z i) (Classical.propDecidable _) (playerRegretOn S u i x + ε) 0

/-- Definitional equality for `epsSingletonTransferOn`. -/
theorem epsSingletonTransferOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (ε : ℝ) :
    epsSingletonTransferOn S u z ε = fun i x ↦
      @ite _ (x i = z i) (Classical.propDecidable _) (playerRegretOn S u i x + ε) 0 := by
  rfl

/-- Evaluation of `epsSingletonTransferOn` when $x_i = z_i$. -/
theorem epsSingletonTransferOn_apply_eq [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {ε : ℝ} {i : ι} {x : ∀ j, X j} (hi : x i = z i) :
    epsSingletonTransferOn S u z ε i x = playerRegretOn S u i x + ε := by
  simp only [epsSingletonTransferOn, hi, ↓reduceIte]

/-- Evaluation of `epsSingletonTransferOn` at the target profile $z$. -/
@[simp]
theorem epsSingletonTransferOn_apply_self [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (ε : ℝ) (i : ι) :
    epsSingletonTransferOn S u z ε i z = playerRegretOn S u i z + ε :=
  epsSingletonTransferOn_apply_eq rfl

/-- Evaluation of `epsSingletonTransferOn` when $x_i \ne z_i$. -/
theorem epsSingletonTransferOn_apply_ne [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {ε : ℝ} {i : ι} {x : ∀ j, X j} (hi : x i ≠ z i) :
    epsSingletonTransferOn S u z ε i x = 0 := by
  simp only [epsSingletonTransferOn, hi, ↓reduceIte]

/-- The unconstrained $\varepsilon$-perturbed transfer schedule for profile $z$. -/
noncomputable def epsSingletonTransfer [DecidableEq ι]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (ε : ℝ) (i : ι) (x : ∀ j, X j) : ℝ :=
  epsSingletonTransferOn (fun _ ↦ Set.univ) u z ε i x

/-- Definitional equality for `epsSingletonTransfer`. -/
theorem epsSingletonTransfer_def [DecidableEq ι] (u : ι → (∀ j, X j) → ℝ)
    (z : ∀ j, X j) (ε : ℝ) :
    epsSingletonTransfer u z ε = epsSingletonTransferOn (fun _ ↦ Set.univ) u z ε := by
  rfl

/-- Evaluation of `epsSingletonTransfer` when $x_i = z_i$. -/
theorem epsSingletonTransfer_apply_eq [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ}
    {z : ∀ j, X j} {ε : ℝ} {i : ι} {x : ∀ j, X j} (hi : x i = z i) :
    epsSingletonTransfer u z ε i x = playerRegretOn (fun _ ↦ Set.univ) u i x + ε :=
  epsSingletonTransferOn_apply_eq hi

/-- Evaluation of `epsSingletonTransfer` at the target profile $z$. -/
@[simp]
theorem epsSingletonTransfer_apply_self [DecidableEq ι] (u : ι → (∀ j, X j) → ℝ)
    (z : ∀ j, X j) (ε : ℝ) (i : ι) :
    epsSingletonTransfer u z ε i z = playerRegretOn (fun _ ↦ Set.univ) u i z + ε :=
  epsSingletonTransferOn_apply_self (fun _ ↦ Set.univ) u z ε i

/-- Evaluation of `epsSingletonTransfer` when $x_i \ne z_i$. -/
theorem epsSingletonTransfer_apply_ne [DecidableEq ι] {u : ι → (∀ j, X j) → ℝ}
    {z : ∀ j, X j} {ε : ℝ} {i : ι} {x : ∀ j, X j} (hi : x i ≠ z i) :
    epsSingletonTransfer u z ε i x = 0 :=
  epsSingletonTransferOn_apply_ne hi

/-- For any $\varepsilon > 0$, `epsSingletonTransferOn S u z ε` is a valid constrained singleton
$k$-implementation of $z$ whenever $z \in \prod_j S_j$ and unilateral gains are bounded above at
every feasible profile. -/
theorem isSingletonKImplementationOn_epsSingletonTransferOn [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} {ε : ℝ}
    (hε : 0 < ε) (hz : z ∈ Set.pi Set.univ S)
    (hbdd : ∀ x ∈ Set.pi Set.univ S, ∀ i,
      BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    IsSingletonKImplementationOn S u z (epsSingletonTransferOn S u z ε) := by
  rw [isSingletonKImplementationOn_iff]
  refine ⟨?_, ?_⟩
  · rw [isNonnegTransferOn_iff]
    intro i x hx
    by_cases hxi : x i = z i
    · rw [epsSingletonTransferOn_apply_eq hxi]
      have hreg : 0 ≤ playerRegretOn S u i x := playerRegretOn_nonneg (hx i trivial) (hbdd x hx i)
      linarith
    · rw [epsSingletonTransferOn_apply_ne hxi]
  · intro i
    rw [isWeaklyDominantOn_iff]
    refine ⟨hz i trivial, fun y hy hyz ↦ ?_⟩
    have hstrict : StrictlyDominatesOn S (transferPayoff u (epsSingletonTransferOn S u z ε))
        i (z i) y := by
      rw [strictlyDominatesOn_iff]
      refine ⟨hz i trivial, hy, fun x hx ↦ ?_⟩
      simp only [transferPayoff_apply]
      have hupd_z_mem : Function.update x i (z i) ∈ Set.pi Set.univ S :=
        update_mem_pi hx (hz i trivial)
      have hvy : epsSingletonTransferOn S u z ε i (Function.update x i y) = 0 :=
        epsSingletonTransferOn_apply_ne (by simpa only [Function.update_self] using hyz)
      have hvz : epsSingletonTransferOn S u z ε i (Function.update x i (z i)) =
          playerRegretOn S u i (Function.update x i (z i)) + ε :=
        epsSingletonTransferOn_apply_eq (Function.update_self i (z i) x)
      have hgain : u i (Function.update x i y) - u i (Function.update x i (z i)) ≤
          playerRegretOn S u i (Function.update x i (z i)) := by
        rw [playerRegretOn_def]
        have hmem : u i (Function.update x i y) - u i (Function.update x i (z i)) ∈
            (fun w ↦ u i (Function.update (Function.update x i (z i)) i w) -
              u i (Function.update x i (z i))) '' S i :=
          ⟨y, hy, by simp only [Function.update_idem]⟩
        exact le_csSup (hbdd _ hupd_z_mem i) hmem
      rw [hvy, hvz]
      linarith
    exact hstrict.weaklyDominatesOn ⟨z, hz⟩

/-- In any finite-action unconstrained game, `epsSingletonTransfer u z ε` is a valid singleton
$k$-implementation of $z$ for every $\varepsilon > 0$. -/
theorem isSingletonKImplementation_epsSingletonTransfer [DecidableEq ι] [∀ i, Finite (X i)]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) {ε : ℝ} (hε : 0 < ε) :
    IsSingletonKImplementation u z (epsSingletonTransfer u z ε) := by
  rw [← isSingletonKImplementationOn_univ_iff, epsSingletonTransfer_def]
  exact isSingletonKImplementationOn_epsSingletonTransferOn hε (fun _ _ ↦ trivial)
    fun _ _ _ ↦ (Set.toFinite _).bddAbove

/-- The realized payment of `epsSingletonTransferOn S u z ε` at $z$ equals
`nikaidoIsodaRegretOn S u z + (Fintype.card ι : ℝ) * ε`. -/
theorem realizedPayment_epsSingletonTransferOn [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j} (ε : ℝ)
    (hz : z ∈ Set.pi Set.univ S)
    (hbdd : ∀ i, BddAbove ((fun y ↦ u i (Function.update z i y) - u i z) '' S i)) :
    realizedPayment (epsSingletonTransferOn S u z ε) z =
      nikaidoIsodaRegretOn S u z + (Fintype.card ι : ℝ) * ε := by
  rw [realizedPayment_apply,
    nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun i ↦ ⟨z i, hz i trivial⟩) hbdd]
  simp only [epsSingletonTransferOn_apply_self, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- The realized payment of `epsSingletonTransfer u z ε` at $z$ in a finite game equals
`nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z + (Fintype.card ι : ℝ) * ε`. -/
theorem realizedPayment_epsSingletonTransfer [Fintype ι] [DecidableEq ι] [∀ i, Finite (X i)]
    (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) (ε : ℝ) :
    realizedPayment (epsSingletonTransfer u z ε) z =
      nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z + (Fintype.card ι : ℝ) * ε := by
  rw [epsSingletonTransfer_def]
  exact realizedPayment_epsSingletonTransferOn ε (fun _ _ ↦ trivial)
    fun _ ↦ (Set.toFinite _).bddAbove

/-- Constrained infimum characterization: for any finite player set `ι`, any feasible profile
$z \in \prod_j S_j$, and uniformly bounded-above unilateral gains, the greatest lower bound of
realized payments across all constrained singleton $k$-implementations of $z$ equals
`nikaidoIsodaRegretOn S u z`. -/
theorem isGLB_realizedPayment_singletonKImplementationOn [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {z : ∀ j, X j}
    (hz : z ∈ Set.pi Set.univ S)
    (hbdd : ∀ x ∈ Set.pi Set.univ S, ∀ i,
      BddAbove ((fun y ↦ u i (Function.update x i y) - u i x) '' S i)) :
    IsGLB {p : ℝ | ∃ v, IsSingletonKImplementationOn S u z v ∧ realizedPayment v z = p}
      (nikaidoIsodaRegretOn S u z) := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨v, hv, rfl⟩
    exact nikaidoIsodaRegretOn_le_realizedPayment_of_isSingletonKImplementationOn hv
  · intro b hb
    by_cases hcard : Fintype.card ι = 0
    · have hmem : nikaidoIsodaRegretOn S u z ∈
          {p : ℝ | ∃ v, IsSingletonKImplementationOn S u z v ∧ realizedPayment v z = p} := by
        refine ⟨epsSingletonTransferOn S u z 1,
          isSingletonKImplementationOn_epsSingletonTransferOn one_pos hz hbdd, ?_⟩
        rw [realizedPayment_epsSingletonTransferOn 1 hz (hbdd z hz), hcard, Nat.cast_zero,
          zero_mul, add_zero]
      exact hb hmem
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hcpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
      have hε : 0 < δ / Fintype.card ι := div_pos hδ hcpos
      have hmem : nikaidoIsodaRegretOn S u z + δ ∈
          {p : ℝ | ∃ v, IsSingletonKImplementationOn S u z v ∧ realizedPayment v z = p} := by
        refine ⟨epsSingletonTransferOn S u z (δ / Fintype.card ι),
          isSingletonKImplementationOn_epsSingletonTransferOn hε hz hbdd, ?_⟩
        rw [realizedPayment_epsSingletonTransferOn (δ / Fintype.card ι) hz (hbdd z hz),
          mul_div_cancel₀ δ hcpos.ne']
      exact hb hmem

/-- Infimum characterization for arbitrary finite games (including $n = 0$ and $n = 1$): the
greatest lower bound of realized payments across all singleton $k$-implementations of $z$ equals
`nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z`. -/
theorem isGLB_realizedPayment_singletonKImplementation [Fintype ι] [DecidableEq ι]
    [∀ i, Finite (X i)] (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    IsGLB {p : ℝ | ∃ v, IsSingletonKImplementation u z v ∧ realizedPayment v z = p}
      (nikaidoIsodaRegretOn (fun _ ↦ Set.univ) u z) := by
  simpa only [isSingletonKImplementationOn_univ_iff] using
    isGLB_realizedPayment_singletonKImplementationOn (S := fun _ ↦ Set.univ) (u := u) (z := z)
      (fun _ _ ↦ trivial) fun _ _ _ ↦ (Set.toFinite _).bddAbove

/-- Finite-maximum form of `isGLB_realizedPayment_singletonKImplementation`. -/
theorem isGLB_realizedPayment_singletonKImplementation_sup' [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (u : ι → (∀ j, X j) → ℝ) (z : ∀ j, X j) :
    IsGLB {p : ℝ | ∃ v, IsSingletonKImplementation u z v ∧ realizedPayment v z = p}
      (∑ i, Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ u i (Function.update z i y) - u i z)) := by
  rw [← nikaidoIsodaRegretOn_univ_eq_sum_sup']
  exact isGLB_realizedPayment_singletonKImplementation u z

end InfimumCharacterization

section SharpnessAndWitnesses

/-- Sharpness of `[Nontrivial ι]` for minimum attainment: in the one-player, two-action zero game
(`ι = Fin 1`, `X _ = Fin 2`, `u = 0`), every singleton $k$-implementation of any profile $z$ has
strictly positive realized payment. -/
theorem realizedPayment_pos_of_isSingletonKImplementation_fin1
    (z : Fin 1 → Fin 2) {v : Fin 1 → (Fin 1 → Fin 2) → ℝ}
    (hv : IsSingletonKImplementation (fun (_ : Fin 1) (_ : Fin 1 → Fin 2) ↦ (0 : ℝ)) z v) :
    0 < realizedPayment v z := by
  have hne : z 0 + 1 ≠ z 0 := by
    have h : ∀ a : Fin 2, a + 1 ≠ a := by decide
    exact h (z 0)
  have hdom := ((isSingletonKImplementation_iff.mp hv).2 0) (z 0 + 1) hne
  rw [weaklyDominates_iff] at hdom
  obtain ⟨x, hlt⟩ := hdom.2
  have hupd : Function.update x 0 (z 0) = z := by
    ext j
    fin_cases j
    simp only [Fin.zero_eta, Function.update_self]
  rw [transferPayoff_apply, transferPayoff_apply, hupd, zero_add, zero_add] at hlt
  have hnonneg : 0 ≤ v 0 (Function.update x 0 (z 0 + 1)) :=
    (isSingletonKImplementation_iff.mp hv).1 0 _
  rw [realizedPayment_apply, Fin.sum_univ_one]
  linarith

/-- In the one-player, two-action zero game, the realized-payment set has infimum $0$ yet attains
no minimum, demonstrating that `[Nontrivial ι]` cannot be omitted from
`isLeast_realizedPayment_singletonKImplementation`. -/
theorem not_exists_min_singletonKImplementation_fin1 (z : Fin 1 → Fin 2) :
    ¬ ∃ p : ℝ, IsLeast
      {p : ℝ | ∃ v : Fin 1 → (Fin 1 → Fin 2) → ℝ,
        IsSingletonKImplementation (fun (_ : Fin 1) (_ : Fin 1 → Fin 2) ↦ (0 : ℝ)) z v ∧
        realizedPayment v z = p} p := by
  rintro ⟨p, hp⟩
  have hreg0 : nikaidoIsodaRegretOn (fun _ ↦ Set.univ)
      (fun (_ : Fin 1) (_ : Fin 1 → Fin 2) ↦ (0 : ℝ)) z = 0 := by
    rw [nikaidoIsodaRegretOn_univ_eq_zero_iff_isNashEquilibrium, isNashEquilibrium_iff]
    intro _ _
    exact le_rfl
  have hglb0 :=
    isGLB_realizedPayment_singletonKImplementation
      (fun (_ : Fin 1) (_ : Fin 1 → Fin 2) ↦ (0 : ℝ)) z
  rw [hreg0] at hglb0
  have hp0 : p = 0 := hp.isGLB.unique hglb0
  obtain ⟨v, hv, hvp⟩ := hp.1
  have hpos : 0 < realizedPayment v z := realizedPayment_pos_of_isSingletonKImplementation_fin1 z hv
  linarith

/-- In the Prisoner's Dilemma, each player's unilateral regret at mutual cooperation `(fun _ ↦ 0)`
equals $1$. -/
theorem prisonersDilemma_playerRegret_cooperate (i : Fin 2) :
    playerRegretOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff i (fun _ ↦ 0) = 1 := by
  rw [playerRegretOn_univ_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun y _ ↦ ?_
    fin_cases i <;> fin_cases y <;> simp
  · fin_cases i
    · calc (1 : ℝ) = prisonersDilemmaPayoff 0 (Function.update (fun _ ↦ 0) 0 1) -
            prisonersDilemmaPayoff 0 (fun _ ↦ 0) := by simp
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun y ↦ prisonersDilemmaPayoff 0 (Function.update (fun _ ↦ 0) 0 y) -
              prisonersDilemmaPayoff 0 (fun _ ↦ 0)) :=
          Finset.le_sup' (f := fun y ↦ prisonersDilemmaPayoff 0 (Function.update (fun _ ↦ 0) 0 y) -
            prisonersDilemmaPayoff 0 (fun _ ↦ 0)) (Finset.mem_univ (1 : Fin 2))
    · calc (1 : ℝ) = prisonersDilemmaPayoff 1 (Function.update (fun _ ↦ 0) 1 1) -
            prisonersDilemmaPayoff 1 (fun _ ↦ 0) := by simp
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun y ↦ prisonersDilemmaPayoff 1 (Function.update (fun _ ↦ 0) 1 y) -
              prisonersDilemmaPayoff 1 (fun _ ↦ 0)) :=
          Finset.le_sup' (f := fun y ↦ prisonersDilemmaPayoff 1 (Function.update (fun _ ↦ 0) 1 y) -
            prisonersDilemmaPayoff 1 (fun _ ↦ 0)) (Finset.mem_univ (1 : Fin 2))

/-- In the Prisoner's Dilemma, the aggregate Nikaido–Isoda regret (minimum singleton
$k$-implementation cost) of mutual cooperation `(fun _ ↦ 0)` equals $2$. -/
theorem prisonersDilemma_singletonKPayment_cooperate :
    nikaidoIsodaRegretOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff (fun _ ↦ 0) = 2 := by
  rw [nikaidoIsodaRegretOn_eq_sum_playerRegretOn (fun _ ↦ ⟨0, trivial⟩)
    fun _ ↦ (Set.toFinite _).bddAbove]
  simp only [Fin.sum_univ_two, prisonersDilemma_playerRegret_cooperate]
  norm_num

/-- In the Prisoner's Dilemma, the Monderer–Tennenholtz optimal transfer for mutual cooperation pays
each player $1$ at `(fun _ ↦ 0)`. -/
theorem prisonersDilemma_optimalTransfer_cooperate_apply (i : Fin 2) :
    optimalSingletonTransfer prisonersDilemmaPayoff (fun _ ↦ 0) i (fun _ ↦ 0) = 1 := by
  rw [optimalSingletonTransfer_apply_self, prisonersDilemma_playerRegret_cooperate]

/-- Mutual cooperation in the Prisoner's Dilemma has minimum singleton $k$-implementation cost $2$,
attained by `optimalSingletonTransfer`. -/
theorem prisonersDilemma_isLeast_cooperate :
    IsLeast
      {p : ℝ | ∃ v, IsSingletonKImplementation prisonersDilemmaPayoff (fun _ ↦ 0) v ∧
        realizedPayment v (fun _ ↦ 0) = p} 2 := by
  rw [← prisonersDilemma_singletonKPayment_cooperate]
  exact isLeast_realizedPayment_singletonKImplementation_regret prisonersDilemmaPayoff (fun _ ↦ 0)

/-- In the Prisoner's Dilemma, mutual defection `(fun _ ↦ 1)` is a pure Nash equilibrium and
therefore has singleton $k$-implementation cost $0$. -/
theorem prisonersDilemma_singletonKPayment_defect :
    nikaidoIsodaRegretOn (fun _ ↦ Set.univ) prisonersDilemmaPayoff (fun _ ↦ 1) = 0 :=
  (nikaidoIsodaRegretOn_univ_eq_zero_iff_isNashEquilibrium
    prisonersDilemmaPayoff (fun _ ↦ 1)).mpr isNashEquilibrium_const_one_prisonersDilemma

/-- Mutual defection in the Prisoner's Dilemma has minimum singleton $k$-implementation cost $0$. -/
theorem prisonersDilemma_isLeast_defect :
    IsLeast
      {p : ℝ | ∃ v, IsSingletonKImplementation prisonersDilemmaPayoff (fun _ ↦ 1) v ∧
        realizedPayment v (fun _ ↦ 1) = p} 0 := by
  rw [← prisonersDilemma_singletonKPayment_defect]
  exact isLeast_realizedPayment_singletonKImplementation_regret prisonersDilemmaPayoff (fun _ ↦ 1)

/-- In the Prisoner's Dilemma, the zero transfer schedule itself implements mutual defection
`(fun _ ↦ 1)` in weakly dominant strategies. -/
theorem isSingletonKImplementation_zero_prisonersDilemma_defect :
    IsSingletonKImplementation prisonersDilemmaPayoff (fun _ ↦ 1) (fun _ _ ↦ 0) := by
  rw [isSingletonKImplementation_iff]
  refine ⟨fun _ _ ↦ le_rfl, fun i y hy ↦ ?_⟩
  have hy0 : y = 0 := by
    fin_cases y
    · rfl
    · exact absurd rfl hy
  subst hy0
  have hdom : StrictlyDominatesOn (fun _ ↦ Set.univ)
      (transferPayoff prisonersDilemmaPayoff (fun _ _ ↦ 0)) i 1 0 := by
    have hbase := strictlyDominatesOn_prisonersDilemma i
    simpa only [strictlyDominatesOn_iff, transferPayoff_apply, add_zero] using hbase
  exact weaklyDominatesOn_univ_iff.mp (hdom.weaklyDominatesOn ⟨fun _ ↦ 0, fun _ _ ↦ trivial⟩)

/-- Separation witness between weak and strict dominance: under the optimal transfer implementing
mutual cooperation in the Prisoner's Dilemma, action $0$ (cooperate) is weakly dominant for player
$0$ yet does not strictly dominate action $1$ (defect), since both yield payoff $3$ when player $1$
cooperates. -/
theorem prisonersDilemma_optimalTransfer_weakly_not_strictly_dominant :
    IsWeaklyDominant
        (transferPayoff prisonersDilemmaPayoff
          (optimalSingletonTransfer prisonersDilemmaPayoff (fun _ ↦ 0))) 0 0 ∧
      ¬ StrictlyDominatesOn (fun _ ↦ Set.univ)
        (transferPayoff prisonersDilemmaPayoff
          (optimalSingletonTransfer prisonersDilemmaPayoff (fun _ ↦ 0))) 0 0 1 := by
  refine ⟨(isSingletonKImplementation_iff.mp (isSingletonKImplementation_optimalSingletonTransfer
    prisonersDilemmaPayoff (fun _ ↦ 0))).2 0, ?_⟩
  intro hstrict
  rw [strictlyDominatesOn_iff] at hstrict
  have hlt := hstrict.2.2 (fun _ ↦ 0) (fun _ _ ↦ trivial)
  have hupd0 : Function.update (fun _ : Fin 2 ↦ (0 : Fin 2)) 0 0 = fun _ ↦ 0 :=
    Function.update_eq_self 0 (fun _ ↦ 0)
  have hv0 : optimalSingletonTransfer prisonersDilemmaPayoff (fun _ ↦ 0) 0 (fun _ ↦ 0) = 1 :=
    prisonersDilemma_optimalTransfer_cooperate_apply 0
  have hv1 : optimalSingletonTransfer prisonersDilemmaPayoff (fun _ ↦ 0) 0
      (Function.update (fun _ ↦ 0) 0 1) = 0 :=
    optimalSingletonTransfer_apply_ne (by simp)
  rw [transferPayoff_apply, transferPayoff_apply, hupd0, hv0, hv1] at hlt
  have hu0 : prisonersDilemmaPayoff 0 (fun _ ↦ 0) = 2 := by simp
  have hu1 : prisonersDilemmaPayoff 0 (Function.update (fun _ ↦ 0) 0 1) = 3 := by
    simp
    norm_num
  linarith

end SharpnessAndWitnesses

end GameTheory

end
