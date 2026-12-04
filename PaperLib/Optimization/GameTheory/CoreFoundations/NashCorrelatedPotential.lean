module

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.CoarseCorrelatedEquilibrium
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sequences
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Normal-Form Equilibria, No-Regret Dynamics, and Potential/Congestion Games

This module develops a unified foundation for finite normal-form games, Brouwer-fixed-point
existence of mixed Nash equilibria, the equilibrium inclusion hierarchy and polytope geometry,
Foster–Vohra / Hart–Mas-Colell no-regret empirical convergence, Monderer–Shapley potential games,
and Rosenthal congestion games under standard Lean axioms.

## Main declarations

- `Optimization.GameTheory.Equilibrium.FiniteNormalFormGame`: finite normal-form game carrier,
  `expectedPayoff`, `correlatedPayoff`, and equilibrium predicates (`IsPureNashEquilibrium`,
  `IsMixedNashEquilibrium`, `IsEpsCorrelatedEquilibrium`, `IsCorrelatedEquilibrium`,
  `IsEpsCoarseCorrelatedEquilibrium`, `IsCoarseCorrelatedEquilibrium`).
- `Optimization.GameTheory.Equilibrium.nashGainMap`,
  `Optimization.GameTheory.Equilibrium.exists_mixedNashEquilibrium`: Nash's continuous gain map on
  `productSimplexSet` and mixed Nash equilibrium existence via Brouwer's fixed-point theorem.
- Equilibrium hierarchy (`PureNash ⊆ MixedNash ⊆ CE ⊆ CCE`, `ε`-CE `⊆` `ε`-CCE) and convexity,
  closedness, and compactness in both `Convexity.StdSimplex` and weight space.
- `Optimization.GameTheory.Equilibrium.empiricalDistribution`,
  `Optimization.GameTheory.Equilibrium.playerExternalRegretFor`,
  `Optimization.GameTheory.Equilibrium.playerSwapRegretFor`,
  `Optimization.GameTheory.Equilibrium.playerInternalRegretFor`,
  `Optimization.GameTheory.Equilibrium.noExternalRegret_converges_coarseCorrelatedEquilibrium`,
  `Optimization.GameTheory.Equilibrium.noSwapRegret_converges_correlatedEquilibrium`: finite-horizon
  exact bounds and asymptotic convergence to coarse correlated and correlated equilibria.
- `Optimization.GameTheory.Equilibrium.ExactPotentialGame`,
  `Optimization.GameTheory.Equilibrium.OrdinalPotentialGame`,
  `Optimization.GameTheory.Equilibrium.FiniteCongestionGame`,
  `Optimization.GameTheory.Equilibrium.congestionGame_rosenthalPotential_pureNash`: potential
  uniqueness, the finite improvement property, and Rosenthal's exact potential theorem.
- Concrete witnesses for Matching Pennies, a two-link congestion game, and strict `CCE \ CE`
  separation.
-/

namespace Optimization.GameTheory.Equilibrium

public section

/-! ### 1. Finite normal-form games and equilibrium predicates -/

section NormalFormGames

/-- A normal-form game over player type `ι` and action types `A : ι → Type*`, specifying each
player's real-valued payoff function on pure action profiles. -/
@[ext]
structure FiniteNormalFormGame (ι : Type*) (A : ι → Type*) where
  /-- Payoff `payoff i a` received by player `i` under pure action profile `a`. -/
  payoff : ι → (∀ j, A j) → ℝ

variable {ι : Type*} {A : ι → Type*}

/-- Pure-strategy Nash equilibrium predicate for `FiniteNormalFormGame`. -/
def IsPureNashEquilibrium [DecidableEq ι] (G : FiniteNormalFormGame ι A) (a : ∀ j, A j) : Prop :=
  GameTheory.IsNashEquilibrium G.payoff a

/-- Definitional bridge from `IsPureNashEquilibrium` to `GameTheory.IsNashEquilibrium`. -/
theorem isPureNashEquilibrium_def [DecidableEq ι] (G : FiniteNormalFormGame ι A) (a : ∀ j, A j) :
    IsPureNashEquilibrium G a = GameTheory.IsNashEquilibrium G.payoff a := by rfl

/-- Logical equivalence between `IsPureNashEquilibrium` and unilateral no-deviation. -/
@[simp, grind =]
theorem isPureNashEquilibrium_iff [DecidableEq ι] {G : FiniteNormalFormGame ι A} {a : ∀ j, A j} :
    IsPureNashEquilibrium G a ↔
      ∀ i (b : A i), G.payoff i (Function.update a i b) ≤ G.payoff i a := by rfl

/-- Bridge between `IsPureNashEquilibrium` and `GameTheory.IsNashEquilibrium`. -/
theorem isPureNashEquilibrium_iff_gameTheory [DecidableEq ι] {G : FiniteNormalFormGame ι A}
    {a : ∀ j, A j} : IsPureNashEquilibrium G a ↔ GameTheory.IsNashEquilibrium G.payoff a := by rfl

variable [Fintype ι] [∀ i, Fintype (A i)]

/-- Expected payoff of player `i` in `G` under a mixed-strategy profile `σ`. -/
noncomputable def expectedPayoff (G : FiniteNormalFormGame ι A) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) : ℝ :=
  GameTheory.mixedPayoff G.payoff i σ

/-- Definitional equality for `expectedPayoff`. -/
theorem expectedPayoff_def (G : FiniteNormalFormGame ι A) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    expectedPayoff G i σ = GameTheory.mixedPayoff G.payoff i σ := by rfl

/-- Evaluating `expectedPayoff` on pure point-mass strategies recovers `G.payoff`. -/
@[simp]
theorem expectedPayoff_single (G : FiniteNormalFormGame ι A) (i : ι) (a : ∀ j, A j) :
    expectedPayoff G i (fun j ↦ Convexity.StdSimplex.single (a j)) = G.payoff i a := by
  exact GameTheory.mixedPayoff_single G.payoff i a

/-- Continuity of `expectedPayoff` in the mixed-strategy profile. -/
@[fun_prop]
theorem continuous_expectedPayoff (G : FiniteNormalFormGame ι A) (i : ι) :
    Continuous (expectedPayoff G i) := by
  exact GameTheory.continuous_mixedPayoff G.payoff i

variable [DecidableEq ι]

/-- Pointwise evaluation formula for `expectedPayoff`. -/
@[simp, grind =]
theorem expectedPayoff_apply (G : FiniteNormalFormGame ι A) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    expectedPayoff G i σ = ∑ a : (∀ j, A j), (∏ j, (σ j).weights (a j)) * G.payoff i a := by
  exact GameTheory.mixedPayoff_apply

/-- Unilateral linearity of `expectedPayoff` in player `i`'s mixed strategy. -/
theorem expectedPayoff_update_eq_sum (G : FiniteNormalFormGame ι A) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (τ : Convexity.StdSimplex ℝ (A i)) :
    expectedPayoff G i (Function.update σ i τ) =
      ∑ b : A i, τ.weights b * expectedPayoff G i (Function.update σ i (.single b)) := by
  exact GameTheory.mixedPayoff_update_eq_sum G.payoff i σ τ

/-- Expected payoff of player `i` in `G` under a correlated joint distribution `μ`. -/
noncomputable def correlatedPayoff (G : FiniteNormalFormGame ι A) (i : ι)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) : ℝ :=
  ∑ a : (∀ j, A j), μ.weights a * G.payoff i a

/-- Definitional equality for `correlatedPayoff`. -/
theorem correlatedPayoff_def (G : FiniteNormalFormGame ι A) (i : ι)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    correlatedPayoff G i μ = ∑ a : (∀ j, A j), μ.weights a * G.payoff i a := by rfl

/-- Pointwise evaluation formula for `correlatedPayoff`. -/
@[simp, grind =]
theorem correlatedPayoff_apply (G : FiniteNormalFormGame ι A) (i : ι)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    correlatedPayoff G i μ = ∑ a : (∀ j, A j), μ.weights a * G.payoff i a := by rfl

/-- Evaluating `correlatedPayoff` at a point-mass profile recovers `G.payoff`. -/
theorem correlatedPayoff_single (G : FiniteNormalFormGame ι A) (i : ι) (a : ∀ j, A j) :
    correlatedPayoff G i (Convexity.StdSimplex.single a) = G.payoff i a := by
  classical
  rw [correlatedPayoff_apply, Finset.sum_eq_single a]
  · simp
  · intro x _ hxa
    simp [Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne' (Ne.symm hxa)]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Evaluating `correlatedPayoff` on an independent product distribution agrees with
`expectedPayoff`. -/
theorem correlatedPayoff_productStdSimplex (G : FiniteNormalFormGame ι A) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    correlatedPayoff G i (GameTheory.productStdSimplex σ) = expectedPayoff G i σ := by
  simp [correlatedPayoff_apply, expectedPayoff_apply]

/-- Continuity of `correlatedPayoff` in the joint distribution `μ`. -/
@[fun_prop]
theorem continuous_correlatedPayoff (G : FiniteNormalFormGame ι A) (i : ι) :
    Continuous (correlatedPayoff G i) := by
  change Continuous fun μ : Convexity.StdSimplex ℝ (∀ j, A j) ↦
    ∑ a : (∀ j, A j), μ.weights a * G.payoff i a
  fun_prop

/-- Mixed-strategy Nash equilibrium predicate for `FiniteNormalFormGame`. -/
def IsMixedNashEquilibrium (G : FiniteNormalFormGame ι A)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) : Prop :=
  GameTheory.IsMixedNashEquilibrium G.payoff σ

/-- Definitional bridge from `IsMixedNashEquilibrium` to `GameTheory.IsMixedNashEquilibrium`. -/
theorem isMixedNashEquilibrium_def (G : FiniteNormalFormGame ι A)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsMixedNashEquilibrium G σ = GameTheory.IsMixedNashEquilibrium G.payoff σ := by rfl

/-- Bridge between `IsMixedNashEquilibrium` and `GameTheory.IsMixedNashEquilibrium`. -/
theorem isMixedNashEquilibrium_iff_gameTheory {G : FiniteNormalFormGame ι A}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsMixedNashEquilibrium G σ ↔ GameTheory.IsMixedNashEquilibrium G.payoff σ := by rfl

/-- Unilateral mixed-deviation characterization of `IsMixedNashEquilibrium`. -/
@[grind =]
theorem isMixedNashEquilibrium_iff {G : FiniteNormalFormGame ι A}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsMixedNashEquilibrium G σ ↔
      ∀ i (τ : Convexity.StdSimplex ℝ (A i)),
        expectedPayoff G i (Function.update σ i τ) ≤ expectedPayoff G i σ := by
  exact GameTheory.isMixedNashEquilibrium_iff

/-- Pure-deviation characterization of `IsMixedNashEquilibrium`. -/
theorem isMixedNashEquilibrium_iff_pure {G : FiniteNormalFormGame ι A}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsMixedNashEquilibrium G σ ↔
      ∀ i (b : A i),
        expectedPayoff G i (Function.update σ i (.single b)) ≤ expectedPayoff G i σ := by
  exact GameTheory.isMixedNashEquilibrium_iff_pure

/-- Approximate $\varepsilon$-correlated equilibrium predicate for `FiniteNormalFormGame`. -/
def IsEpsCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) (ε : ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) : Prop :=
  ∀ i (φ : A i → A i),
    ∑ a : (∀ j, A j), μ.weights a * G.payoff i (Function.update a i (φ (a i))) ≤
      (∑ a : (∀ j, A j), μ.weights a * G.payoff i a) + ε

/-- Definitional equality for `IsEpsCorrelatedEquilibrium`. -/
theorem isEpsCorrelatedEquilibrium_def (G : FiniteNormalFormGame ι A) (ε : ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    IsEpsCorrelatedEquilibrium G ε μ =
      (∀ i (φ : A i → A i),
        ∑ a : (∀ j, A j), μ.weights a * G.payoff i (Function.update a i (φ (a i))) ≤
          (∑ a : (∀ j, A j), μ.weights a * G.payoff i a) + ε) := by rfl

/-- Logical characterization of `IsEpsCorrelatedEquilibrium`. -/
@[grind =]
theorem isEpsCorrelatedEquilibrium_iff {G : FiniteNormalFormGame ι A} {ε : ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsEpsCorrelatedEquilibrium G ε μ ↔
      ∀ i (φ : A i → A i),
        ∑ a : (∀ j, A j), μ.weights a * G.payoff i (Function.update a i (φ (a i))) ≤
          (∑ a : (∀ j, A j), μ.weights a * G.payoff i a) + ε := by rfl

/-- Monotonicity of `IsEpsCorrelatedEquilibrium` in `ε`. -/
theorem IsEpsCorrelatedEquilibrium.mono_eps {G : FiniteNormalFormGame ι A} {ε₁ ε₂ : ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} (h : IsEpsCorrelatedEquilibrium G ε₁ μ)
    (hε : ε₁ ≤ ε₂) : IsEpsCorrelatedEquilibrium G ε₂ μ := by
  intro i φ; linarith [h i φ]

/-- Exact correlated equilibrium predicate for `FiniteNormalFormGame`. -/
def IsCorrelatedEquilibrium (G : FiniteNormalFormGame ι A)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) : Prop :=
  GameTheory.IsCorrelatedEquilibrium G.payoff μ

/-- Definitional bridge from `IsCorrelatedEquilibrium` to `GameTheory.IsCorrelatedEquilibrium`. -/
theorem isCorrelatedEquilibrium_def (G : FiniteNormalFormGame ι A)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    IsCorrelatedEquilibrium G μ = GameTheory.IsCorrelatedEquilibrium G.payoff μ := by rfl

/-- Bridge between `IsCorrelatedEquilibrium` and `GameTheory.IsCorrelatedEquilibrium`. -/
theorem isCorrelatedEquilibrium_iff_gameTheory {G : FiniteNormalFormGame ι A}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsCorrelatedEquilibrium G μ ↔ GameTheory.IsCorrelatedEquilibrium G.payoff μ := by rfl

/-- Departure-map characterization of `IsCorrelatedEquilibrium`. -/
@[grind =]
theorem isCorrelatedEquilibrium_iff {G : FiniteNormalFormGame ι A}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsCorrelatedEquilibrium G μ ↔
      ∀ i (φ : A i → A i),
        ∑ a : (∀ j, A j), μ.weights a * G.payoff i (Function.update a i (φ (a i))) ≤
          ∑ a : (∀ j, A j), μ.weights a * G.payoff i a := by
  exact GameTheory.isCorrelatedEquilibrium_iff

/-- Pairwise recommendation-switch characterization of `IsCorrelatedEquilibrium`. -/
theorem isCorrelatedEquilibrium_iff_pairwise [∀ i, DecidableEq (A i)]
    {G : FiniteNormalFormGame ι A} {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsCorrelatedEquilibrium G μ ↔
      ∀ i (b c : A i),
        ∑ a : (∀ j, A j) with a i = b,
          μ.weights a * (G.payoff i (Function.update a i c) - G.payoff i a) ≤ 0 := by
  exact GameTheory.isCorrelatedEquilibrium_iff_pairwise

/-- A $0$-correlated equilibrium coincides with an exact correlated equilibrium. -/
@[simp]
theorem isEpsCorrelatedEquilibrium_zero_iff {G : FiniteNormalFormGame ι A}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsEpsCorrelatedEquilibrium G 0 μ ↔ IsCorrelatedEquilibrium G μ := by
  simp only [isEpsCorrelatedEquilibrium_iff, add_zero, isCorrelatedEquilibrium_iff]

/-- Every exact correlated equilibrium is an $\varepsilon$-correlated equilibrium for `0 ≤ ε`. -/
theorem IsCorrelatedEquilibrium.isEpsCorrelatedEquilibrium {G : FiniteNormalFormGame ι A} {ε : ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} (h : IsCorrelatedEquilibrium G μ) (hε : 0 ≤ ε) :
    IsEpsCorrelatedEquilibrium G ε μ :=
  (isEpsCorrelatedEquilibrium_zero_iff.mpr h).mono_eps hε

/-- Approximate $\varepsilon$-coarse correlated equilibrium predicate. -/
def IsEpsCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) (ε : ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) : Prop :=
  GameTheory.IsEpsCoarseCorrelatedEquilibrium G.payoff ε μ

/-- Definitional bridge for `IsEpsCoarseCorrelatedEquilibrium`. -/
theorem isEpsCoarseCorrelatedEquilibrium_def (G : FiniteNormalFormGame ι A) (ε : ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    IsEpsCoarseCorrelatedEquilibrium G ε μ =
      GameTheory.IsEpsCoarseCorrelatedEquilibrium G.payoff ε μ := by rfl

/-- Bridge between `IsEpsCoarseCorrelatedEquilibrium` and `GameTheory`. -/
theorem isEpsCoarseCorrelatedEquilibrium_iff_gameTheory {G : FiniteNormalFormGame ι A} {ε : ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsEpsCoarseCorrelatedEquilibrium G ε μ ↔
      GameTheory.IsEpsCoarseCorrelatedEquilibrium G.payoff ε μ := by rfl

/-- Logical characterization of `IsEpsCoarseCorrelatedEquilibrium`. -/
@[grind =]
theorem isEpsCoarseCorrelatedEquilibrium_iff {G : FiniteNormalFormGame ι A} {ε : ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsEpsCoarseCorrelatedEquilibrium G ε μ ↔
      ∀ i (b : A i),
        ∑ a : (∀ j, A j), μ.weights a * G.payoff i (Function.update a i b) ≤
          (∑ a : (∀ j, A j), μ.weights a * G.payoff i a) + ε := by
  exact GameTheory.isEpsCoarseCorrelatedEquilibrium_iff

/-- Monotonicity of `IsEpsCoarseCorrelatedEquilibrium` in `ε`. -/
theorem IsEpsCoarseCorrelatedEquilibrium.mono_eps {G : FiniteNormalFormGame ι A} {ε₁ ε₂ : ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} (h : IsEpsCoarseCorrelatedEquilibrium G ε₁ μ)
    (hε : ε₁ ≤ ε₂) : IsEpsCoarseCorrelatedEquilibrium G ε₂ μ := by
  exact GameTheory.IsEpsCoarseCorrelatedEquilibrium.mono_eps h hε

/-- Exact coarse correlated equilibrium predicate for `FiniteNormalFormGame`. -/
def IsCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) : Prop :=
  GameTheory.IsCoarseCorrelatedEquilibrium G.payoff μ

/-- Definitional bridge for `IsCoarseCorrelatedEquilibrium`. -/
theorem isCoarseCorrelatedEquilibrium_def (G : FiniteNormalFormGame ι A)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    IsCoarseCorrelatedEquilibrium G μ =
      GameTheory.IsCoarseCorrelatedEquilibrium G.payoff μ := by rfl

/-- Bridge between `IsCoarseCorrelatedEquilibrium` and `GameTheory`. -/
theorem isCoarseCorrelatedEquilibrium_iff_gameTheory {G : FiniteNormalFormGame ι A}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsCoarseCorrelatedEquilibrium G μ ↔ GameTheory.IsCoarseCorrelatedEquilibrium G.payoff μ := by
  rfl

/-- Logical characterization of `IsCoarseCorrelatedEquilibrium`. -/
@[grind =]
theorem isCoarseCorrelatedEquilibrium_iff {G : FiniteNormalFormGame ι A}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsCoarseCorrelatedEquilibrium G μ ↔
      ∀ i (b : A i),
        ∑ a : (∀ j, A j), μ.weights a * G.payoff i (Function.update a i b) ≤
          ∑ a : (∀ j, A j), μ.weights a * G.payoff i a := by
  exact GameTheory.isCoarseCorrelatedEquilibrium_iff

/-- A $0$-coarse correlated equilibrium coincides with an exact coarse correlated equilibrium. -/
@[simp]
theorem isEpsCoarseCorrelatedEquilibrium_zero_iff {G : FiniteNormalFormGame ι A}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsEpsCoarseCorrelatedEquilibrium G 0 μ ↔ IsCoarseCorrelatedEquilibrium G μ := by
  exact GameTheory.isEpsCoarseCorrelatedEquilibrium_zero_iff

/-- Every exact coarse correlated equilibrium is an $\varepsilon$-CCE for `0 ≤ ε`. -/
theorem IsCoarseCorrelatedEquilibrium.isEpsCoarseCorrelatedEquilibrium
    {G : FiniteNormalFormGame ι A} {ε : ℝ} {μ : Convexity.StdSimplex ℝ (∀ j, A j)}
    (h : IsCoarseCorrelatedEquilibrium G μ) (hε : 0 ≤ ε) :
    IsEpsCoarseCorrelatedEquilibrium G ε μ := by
  exact GameTheory.IsCoarseCorrelatedEquilibrium.isEpsCoarseCorrelatedEquilibrium h hε

end NormalFormGames

/-! ### 2. Nash's theorem via Nash's continuous gain map and Brouwer's fixed-point theorem -/

section NashViaBrouwer

variable {ι : Type*} {A : ι → Type*}

/-- Ambient product of probability simplices in `∀ j, A j → ℝ`. -/
def productSimplexSet (A : ι → Type*) : Set (∀ j, A j → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.range fun s : Convexity.StdSimplex ℝ (A j) ↦ ⇑s.weights

/-- Definitional equality for `productSimplexSet`. -/
theorem productSimplexSet_def (A : ι → Type*) :
    productSimplexSet A =
      Set.pi Set.univ fun j ↦ Set.range fun s : Convexity.StdSimplex ℝ (A j) ↦ ⇑s.weights := by
  rfl

/-- Coordinate characterization of membership in `productSimplexSet A`. -/
@[simp, grind =]
theorem mem_productSimplexSet_iff [∀ i, Fintype (A i)] {w : ∀ j, A j → ℝ} :
    w ∈ productSimplexSet A ↔ ∀ j, (∀ a, 0 ≤ w j a) ∧ ∑ a, w j a = 1 := by
  rw [productSimplexSet_def, Set.mem_univ_pi]
  simp only [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- Compactness of `productSimplexSet A`. -/
theorem isCompact_productSimplexSet [∀ i, Finite (A i)] : IsCompact (productSimplexSet A) := by
  have : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  refine isCompact_univ_pi fun j ↦ ?_
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (A j)).continuous

/-- Convexity of `productSimplexSet A`. -/
theorem convex_productSimplexSet : Convex ℝ (productSimplexSet A) := by
  refine convex_pi fun j _ ↦ ?_
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (A j)

/-- Nonemptiness of `productSimplexSet A` when every player has at least one action. -/
theorem nonempty_productSimplexSet [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] :
    (productSimplexSet A).Nonempty := by
  have : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  exact ⟨fun j ↦ ⇑(Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (A j)).weights,
    mem_productSimplexSet_iff.mpr fun j ↦
      ⟨(Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (A j)).weights_nonneg,
        (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (A j)).total_of_fintype⟩⟩

private lemma continuous_update_const {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (i : ι) (v : A i → ℝ) :
    Continuous (fun w : ∀ j, A j → ℝ ↦ Function.update w i v) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp_rw [Function.update_self]; exact continuous_const
  · simp_rw [Function.update_of_ne hji]; exact continuous_apply j

private lemma mixed_weights_update_single {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ j, DecidableEq (A j)] (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) (b : A i) :
    Function.update (fun j ↦ (⇑(σ j).weights : A j → ℝ)) i (Pi.single b 1) =
      fun j ↦ ⇑(Function.update σ i (.single b) j).weights := by
  ext j c
  by_cases hji : j = i
  · subst hji
    simp [Convexity.StdSimplex.weights_single, Finsupp.single_apply, Pi.single_apply, eq_comm]
  · simp [hji]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- Positive unilateral deviation gain `max 0 (U_i(w_{-i}, e_a) - U_i(w))` in Nash's proof. -/
noncomputable def nashGain (G : FiniteNormalFormGame ι A) (i : ι) (w : ∀ j, A j → ℝ)
    [DecidableEq (A i)] (a : A i) : ℝ :=
  max 0 (GameTheory.multilinearPayoff G.payoff i (Function.update w i (Pi.single a 1)) -
    GameTheory.multilinearPayoff G.payoff i w)

/-- Definitional equality for `nashGain`. -/
theorem nashGain_def (G : FiniteNormalFormGame ι A) (i : ι) (w : ∀ j, A j → ℝ)
    [DecidableEq (A i)] (a : A i) :
    nashGain G i w a =
      max 0 (GameTheory.multilinearPayoff G.payoff i (Function.update w i (Pi.single a 1)) -
        GameTheory.multilinearPayoff G.payoff i w) := by rfl

/-- Pointwise evaluation formula for `nashGain`. -/
@[simp, grind =]
theorem nashGain_apply (G : FiniteNormalFormGame ι A) (i : ι) (w : ∀ j, A j → ℝ)
    [DecidableEq (A i)] (a : A i) :
    nashGain G i w a =
      max 0 (GameTheory.multilinearPayoff G.payoff i (Function.update w i (Pi.single a 1)) -
        GameTheory.multilinearPayoff G.payoff i w) := by rfl

/-- Nonnegativity of `nashGain`. -/
theorem nashGain_nonneg (G : FiniteNormalFormGame ι A) (i : ι) (w : ∀ j, A j → ℝ)
    [DecidableEq (A i)] (a : A i) : 0 ≤ nashGain G i w a := by
  rw [nashGain_apply]; exact le_max_left 0 _

/-- Continuity of `w ↦ nashGain G i w a`. -/
@[fun_prop]
theorem continuous_nashGain (G : FiniteNormalFormGame ι A) (i : ι) [DecidableEq (A i)] (a : A i) :
    Continuous (fun w : ∀ j, A j → ℝ ↦ nashGain G i w a) := by
  simp_rw [nashGain_apply]
  refine continuous_const.max (((GameTheory.continuous_multilinearPayoff G.payoff i).comp
    (continuous_update_const i (Pi.single a 1))).sub
    (GameTheory.continuous_multilinearPayoff G.payoff i))

/-- Nash's continuous renormalization map on ambient weight profiles `w : ∀ j, A j → ℝ`. -/
noncomputable def nashGainMap [∀ j, DecidableEq (A j)] (G : FiniteNormalFormGame ι A)
    (w : ∀ j, A j → ℝ) (i : ι) (a : A i) : ℝ :=
  (w i a + nashGain G i w a) / (1 + ∑ b : A i, nashGain G i w b)

/-- Definitional equality for `nashGainMap`. -/
theorem nashGainMap_def [∀ j, DecidableEq (A j)] (G : FiniteNormalFormGame ι A) (w : ∀ j, A j → ℝ)
    (i : ι) (a : A i) :
    nashGainMap G w i a = (w i a + nashGain G i w a) / (1 + ∑ b : A i, nashGain G i w b) := by rfl

/-- Pointwise evaluation formula for `nashGainMap`. -/
@[simp, grind =]
theorem nashGainMap_apply [∀ j, DecidableEq (A j)] (G : FiniteNormalFormGame ι A)
    (w : ∀ j, A j → ℝ) (i : ι) (a : A i) :
    nashGainMap G w i a = (w i a + nashGain G i w a) / (1 + ∑ b : A i, nashGain G i w b) := by rfl

private lemma one_add_sum_nashGain_pos [∀ j, DecidableEq (A j)] (G : FiniteNormalFormGame ι A)
    (w : ∀ j, A j → ℝ) (i : ι) : 0 < 1 + ∑ b : A i, nashGain G i w b := by
  linarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) ↦ nashGain_nonneg G i w b]

/-- Continuity of `nashGainMap G` on the ambient product weight space. -/
@[fun_prop]
theorem continuous_nashGainMap [∀ j, DecidableEq (A j)] (G : FiniteNormalFormGame ι A) :
    Continuous (nashGainMap G) := by
  refine continuous_pi fun i ↦ continuous_pi fun a ↦ ?_
  simp_rw [nashGainMap_apply]
  exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ (one_add_sum_nashGain_pos G w i).ne'

/-- Nash's gain map preserves `productSimplexSet A`. -/
theorem mapsTo_nashGainMap_productSimplexSet [∀ j, DecidableEq (A j)]
    (G : FiniteNormalFormGame ι A) :
    Set.MapsTo (nashGainMap G) (productSimplexSet A) (productSimplexSet A) := by
  intro w hw
  rw [mem_productSimplexSet_iff] at hw ⊢
  intro i
  have hden := one_add_sum_nashGain_pos G w i
  refine ⟨fun a ↦ ?_, ?_⟩
  · rw [nashGainMap_apply]
    exact div_nonneg (add_nonneg ((hw i).1 a) (nashGain_nonneg G i w a)) hden.le
  · simp_rw [nashGainMap_apply, ← Finset.sum_div, Finset.sum_add_distrib, (hw i).2]
    exact div_self hden.ne'

/-- Exact fixed-point characterization of `nashGainMap G` on `productSimplexSet A`. -/
theorem isFixedPt_nashGainMap_iff_isMixedNashEquilibrium [∀ j, DecidableEq (A j)]
    (G : FiniteNormalFormGame ι A) (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    Function.IsFixedPt (nashGainMap G) (fun j ↦ (⇑(σ j).weights : A j → ℝ)) ↔
      IsMixedNashEquilibrium G σ := by
  let w : ∀ j, A j → ℝ := fun j ↦ ⇑(σ j).weights
  constructor
  · intro hfix
    rw [isMixedNashEquilibrium_iff_pure]
    intro i
    have hsum_nn : 0 ≤ ∑ b : A i, nashGain G i w b :=
      Finset.sum_nonneg fun b _ ↦ nashGain_nonneg G i w b
    have hsum_zero : ∑ b : A i, nashGain G i w b = 0 := by
      by_contra hne
      have hS_pos : 0 < ∑ b : A i, nashGain G i w b := lt_of_le_of_ne hsum_nn (Ne.symm hne)
      have hden_pos : 0 < 1 + ∑ b : A i, nashGain G i w b := by linarith
      have hcoord : ∀ a : A i, nashGain G i w a = w i a * ∑ b : A i, nashGain G i w b := by
        intro a
        have ha_eq : nashGainMap G w i a = w i a := congr_fun (congr_fun hfix i) a
        rw [nashGainMap_apply, div_eq_iff hden_pos.ne'] at ha_eq; linarith
      have hself : expectedPayoff G i σ =
          ∑ a : A i, (σ i).weights a * expectedPayoff G i (Function.update σ i (.single a)) := by
        simpa only [Function.update_eq_self] using expectedPayoff_update_eq_sum G i σ (σ i)
      have hex_le : ∃ a : A i, 0 < (σ i).weights a ∧
          expectedPayoff G i (Function.update σ i (.single a)) ≤ expectedPayoff G i σ := by
        by_contra hno
        push Not at hno
        have hpos_ex : ∃ a : A i, 0 < (σ i).weights a := by
          by_contra hall; push Not at hall
          have h0 : ∀ a : A i, (σ i).weights a = 0 := fun a ↦
            le_antisymm (hall a) ((σ i).weights_nonneg a)
          have htot := (σ i).total_of_fintype; simp [h0] at htot
        rcases hpos_ex with ⟨a₀, ha₀⟩
        have hlt_sum : ∑ a : A i, (σ i).weights a * expectedPayoff G i σ <
            ∑ a : A i, (σ i).weights a * expectedPayoff G i (Function.update σ i (.single a)) := by
          refine Finset.sum_lt_sum (fun a _ ↦ ?_)
            ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hno a₀ ha₀) ha₀⟩
          by_cases ha : (σ i).weights a = 0
          · simp [ha]
          · exact mul_le_mul_of_nonneg_left
              (hno a (lt_of_le_of_ne ((σ i).weights_nonneg a) (Ne.symm ha))).le
              ((σ i).weights_nonneg a)
        have hlhs : ∑ a : A i, (σ i).weights a * expectedPayoff G i σ = expectedPayoff G i σ := by
          rw [← Finset.sum_mul, (σ i).total_of_fintype, one_mul]
        linarith
      rcases hex_le with ⟨a, ha_pos, ha_le⟩
      have hgain_zero : nashGain G i w a = 0 := by
        rw [nashGain_apply, mixed_weights_update_single]
        exact max_eq_left (sub_nonpos.mpr ha_le)
      have hgain_pos : 0 < nashGain G i w a := by rw [hcoord a]; exact mul_pos ha_pos hS_pos
      linarith
    intro b
    have hb0 : nashGain G i w b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ nashGain_nonneg G i w c).mp
        hsum_zero b (Finset.mem_univ b)
    rw [nashGain_apply, mixed_weights_update_single] at hb0
    have hmax : expectedPayoff G i (Function.update σ i (.single b)) -
        expectedPayoff G i σ ≤ 0 := max_eq_left_iff.mp hb0
    linarith
  · intro hne
    rw [isMixedNashEquilibrium_iff_pure] at hne
    ext i a
    have hgain0 : ∀ b : A i, nashGain G i w b = 0 := fun b ↦ by
      rw [nashGain_apply, mixed_weights_update_single]
      exact max_eq_left (sub_nonpos.mpr (hne i b))
    change nashGainMap G w i a = w i a
    simp only [nashGainMap_apply, hgain0, add_zero, Finset.sum_const_zero, div_one]

/-- **Nash's existence theorem (via Nash's gain map and Brouwer's fixed-point theorem)**: every
finite normal-form game with nonempty action spaces admits a mixed-strategy Nash equilibrium. -/
theorem exists_mixedNashEquilibrium [∀ i, Nonempty (A i)] (G : FiniteNormalFormGame ι A) :
    ∃ σ : ∀ j, Convexity.StdSimplex ℝ (A j), IsMixedNashEquilibrium G σ := by
  classical
  obtain ⟨w, hw_mem, hw_fix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn
      isCompact_productSimplexSet convex_productSimplexSet nonempty_productSimplexSet
      (continuous_nashGainMap G).continuousOn (mapsTo_nashGainMap_productSimplexSet G)
  have hex : ∀ j, ∃ s : Convexity.StdSimplex ℝ (A j), (⇑s.weights : A j → ℝ) = w j :=
    fun j ↦ Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      (mem_productSimplexSet_iff.mp hw_mem j)
  let σ : ∀ j, Convexity.StdSimplex ℝ (A j) := fun j ↦ (hex j).choose
  have hσw : (fun j ↦ (⇑(σ j).weights : A j → ℝ)) = w := funext fun j ↦ (hex j).choose_spec
  refine ⟨σ, (isFixedPt_nashGainMap_iff_isMixedNashEquilibrium G σ).mp ?_⟩
  simpa only [hσw] using hw_fix

end NashViaBrouwer

/-! ### 3. Equilibrium inclusion hierarchy, convexity, and compactness -/

section HierarchyAndGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- A pure point-mass profile is a mixed Nash equilibrium iff the profile is a pure Nash
equilibrium. -/
@[simp]
theorem isMixedNashEquilibrium_single_iff (G : FiniteNormalFormGame ι A) (a : ∀ j, A j) :
    IsMixedNashEquilibrium G (fun i ↦ Convexity.StdSimplex.single (a i)) ↔
      IsPureNashEquilibrium G a := by
  exact GameTheory.isMixedNashEquilibrium_single_iff

/-- Every pure Nash equilibrium embeds into a mixed Nash equilibrium via point masses. -/
theorem IsPureNashEquilibrium.isMixedNashEquilibrium_single {G : FiniteNormalFormGame ι A}
    {a : ∀ j, A j} (h : IsPureNashEquilibrium G a) :
    IsMixedNashEquilibrium G (fun i ↦ Convexity.StdSimplex.single (a i)) :=
  (isMixedNashEquilibrium_single_iff G a).mpr h

/-- Set-inclusion form of `PureNash ⊆ MixedNash` under pure point-mass embedding. -/
theorem setOf_pureNash_subset_mixedNash (G : FiniteNormalFormGame ι A) :
    (fun a j ↦ Convexity.StdSimplex.single (R := ℝ) (a j)) '' {a | IsPureNashEquilibrium G a} ⊆
      {σ | IsMixedNashEquilibrium G σ} := by
  rintro _ ⟨a, ha, rfl⟩; exact ha.isMixedNashEquilibrium_single

/-- Every mixed Nash equilibrium induces a correlated equilibrium via `productStdSimplex`. -/
theorem IsMixedNashEquilibrium.isCorrelatedEquilibrium_productStdSimplex
    {G : FiniteNormalFormGame ι A} {σ : ∀ j, Convexity.StdSimplex ℝ (A j)}
    (h : IsMixedNashEquilibrium G σ) :
    IsCorrelatedEquilibrium G (GameTheory.productStdSimplex σ) := by
  exact GameTheory.IsMixedNashEquilibrium.isCorrelatedEquilibrium_productStdSimplex h

/-- Set-inclusion form of `MixedNash ⊆ CorrelatedEquilibrium` under `productStdSimplex`. -/
theorem setOf_mixedNash_subset_correlatedEquilibrium (G : FiniteNormalFormGame ι A) :
    GameTheory.productStdSimplex '' {σ | IsMixedNashEquilibrium G σ} ⊆
      {μ | IsCorrelatedEquilibrium G μ} := by
  rintro _ ⟨σ, hσ, rfl⟩; exact hσ.isCorrelatedEquilibrium_productStdSimplex

/-- Every exact correlated equilibrium is an exact coarse correlated equilibrium. -/
theorem IsCorrelatedEquilibrium.isCoarseCorrelatedEquilibrium {G : FiniteNormalFormGame ι A}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} (h : IsCorrelatedEquilibrium G μ) :
    IsCoarseCorrelatedEquilibrium G μ := by
  exact GameTheory.IsCorrelatedEquilibrium.isCoarseCorrelatedEquilibrium h

/-- Set-inclusion form of `CorrelatedEquilibrium ⊆ CoarseCorrelatedEquilibrium`. -/
theorem setOf_correlatedEquilibrium_subset_coarseCorrelatedEquilibrium
    (G : FiniteNormalFormGame ι A) :
    {μ | IsCorrelatedEquilibrium G μ} ⊆ {μ | IsCoarseCorrelatedEquilibrium G μ} :=
  fun _ h ↦ h.isCoarseCorrelatedEquilibrium

/-- Every $\varepsilon$-correlated equilibrium is an $\varepsilon$-coarse correlated equilibrium. -/
theorem IsEpsCorrelatedEquilibrium.isEpsCoarseCorrelatedEquilibrium {G : FiniteNormalFormGame ι A}
    {ε : ℝ} {μ : Convexity.StdSimplex ℝ (∀ j, A j)} (h : IsEpsCorrelatedEquilibrium G ε μ) :
    IsEpsCoarseCorrelatedEquilibrium G ε μ := by
  rw [isEpsCoarseCorrelatedEquilibrium_iff]
  exact fun i b ↦ h i (fun _ ↦ b)

/-- Set-inclusion form of `ε-CE ⊆ ε-CCE`. -/
theorem setOf_isEpsCorrelatedEquilibrium_subset_isEpsCoarseCorrelatedEquilibrium
    (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    {μ | IsEpsCorrelatedEquilibrium G ε μ} ⊆ {μ | IsEpsCoarseCorrelatedEquilibrium G ε μ} :=
  fun _ h ↦ h.isEpsCoarseCorrelatedEquilibrium

/-- An independent product distribution is a coarse correlated equilibrium iff it is mixed Nash. -/
theorem isCoarseCorrelatedEquilibrium_productStdSimplex_iff (G : FiniteNormalFormGame ι A)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsCoarseCorrelatedEquilibrium G (GameTheory.productStdSimplex σ) ↔
      IsMixedNashEquilibrium G σ := by
  exact GameTheory.isCoarseCorrelatedEquilibrium_productStdSimplex_iff

/-- Product embedding of mixed Nash equilibria into coarse correlated equilibria. -/
theorem IsMixedNashEquilibrium.isCoarseCorrelatedEquilibrium_productStdSimplex
    {G : FiniteNormalFormGame ι A} {σ : ∀ j, Convexity.StdSimplex ℝ (A j)}
    (h : IsMixedNashEquilibrium G σ) :
    IsCoarseCorrelatedEquilibrium G (GameTheory.productStdSimplex σ) :=
  (isCoarseCorrelatedEquilibrium_productStdSimplex_iff G σ).mpr h

private lemma sum_weights_convexCombPair_mul {X : Type*} [Fintype X]
    {μ₁ μ₂ : Convexity.StdSimplex ℝ X} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (f : X → ℝ) :
    ∑ x : X, (Convexity.convexCombPair s t hs ht hst μ₁ μ₂).weights x * f x =
      s * (∑ x : X, μ₁.weights x * f x) + t * (∑ x : X, μ₂.weights x * f x) := by
  simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.mul_sum]

private lemma convex_image_weights_of_convexCombPair {X : Type*}
    {S : Set (Convexity.StdSimplex ℝ X)}
    (hS : ∀ ⦃μ₁ μ₂ : Convexity.StdSimplex ℝ X⦄ ⦃s t : ℝ⦄ (hs : 0 ≤ s) (ht : 0 ≤ t)
      (hst : s + t = 1), μ₁ ∈ S → μ₂ ∈ S → Convexity.convexCombPair s t hs ht hst μ₁ μ₂ ∈ S) :
    Convex ℝ ((fun μ : Convexity.StdSimplex ℝ X ↦ (⇑μ.weights : X → ℝ)) '' S) := by
  rintro _ ⟨μ₁, h₁, rfl⟩ _ ⟨μ₂, h₂, rfl⟩ s t hs ht hst
  refine ⟨Convexity.convexCombPair s t hs ht hst μ₁ μ₂, hS hs ht hst h₁ h₂, ?_⟩
  ext x; simp [Convexity.StdSimplex.weights_convexCombPair]

/-- Binary convex-combination closure for `IsEpsCorrelatedEquilibrium`. -/
theorem IsEpsCorrelatedEquilibrium.convexCombPair {G : FiniteNormalFormGame ι A} {ε : ℝ}
    {μ₁ μ₂ : Convexity.StdSimplex ℝ (∀ j, A j)}
    (h₁ : IsEpsCorrelatedEquilibrium G ε μ₁) (h₂ : IsEpsCorrelatedEquilibrium G ε μ₂)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsEpsCorrelatedEquilibrium G ε (Convexity.convexCombPair s t hs ht hst μ₁ μ₂) := by
  intro i φ
  rw [sum_weights_convexCombPair_mul hs ht hst, sum_weights_convexCombPair_mul hs ht hst]
  have hle := add_le_add (mul_le_mul_of_nonneg_left (h₁ i φ) hs)
    (mul_le_mul_of_nonneg_left (h₂ i φ) ht)
  have heq : s * ((∑ a, μ₁.weights a * G.payoff i a) + ε) +
      t * ((∑ a, μ₂.weights a * G.payoff i a) + ε) =
      s * (∑ a, μ₁.weights a * G.payoff i a) + t * (∑ a, μ₂.weights a * G.payoff i a) + ε := by
    calc _ = s * (∑ a, μ₁.weights a * G.payoff i a) +
          t * (∑ a, μ₂.weights a * G.payoff i a) + (s + t) * ε := by ring
      _ = _ := by rw [hst, one_mul]
  linarith

/-- Convexity of the $\varepsilon$-correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isConvexSet_setOf_isEpsCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    Convexity.IsConvexSet ℝ {μ | IsEpsCorrelatedEquilibrium G ε μ} :=
  Convexity.IsConvexSet.of_convexCombPair_mem fun _ _ hs ht hst _ h₁ _ h₂ ↦
    h₁.convexCombPair h₂ hs ht hst

/-- Convexity of the exact correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isConvexSet_setOf_isCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) :
    Convexity.IsConvexSet ℝ {μ | IsCorrelatedEquilibrium G μ} := by
  exact GameTheory.isConvexSet_setOf_isCorrelatedEquilibrium G.payoff

/-- Convexity of the $\varepsilon$-coarse correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isConvexSet_setOf_isEpsCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    Convexity.IsConvexSet ℝ {μ | IsEpsCoarseCorrelatedEquilibrium G ε μ} := by
  exact GameTheory.isConvexSet_setOf_isEpsCoarseCorrelatedEquilibrium G.payoff ε

/-- Convexity of the exact coarse correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isConvexSet_setOf_isCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) :
    Convexity.IsConvexSet ℝ {μ | IsCoarseCorrelatedEquilibrium G μ} := by
  exact GameTheory.isConvexSet_setOf_isCoarseCorrelatedEquilibrium G.payoff

/-- Closedness of the $\varepsilon$-correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isClosed_setOf_isEpsCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    IsClosed {μ | IsEpsCorrelatedEquilibrium G ε μ} := by
  have heq : {μ | IsEpsCorrelatedEquilibrium G ε μ} = ⋂ (i : ι) (φ : A i → A i),
      {μ | ∑ a, μ.weights a * G.payoff i (Function.update a i (φ (a i))) ≤
        (∑ a, μ.weights a * G.payoff i a) + ε} := by
    ext μ; simp [isEpsCorrelatedEquilibrium_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun φ ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- Closedness of the exact correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isClosed_setOf_isCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) :
    IsClosed {μ | IsCorrelatedEquilibrium G μ} := by
  exact GameTheory.isClosed_setOf_isCorrelatedEquilibrium G.payoff

/-- Closedness of the $\varepsilon$-coarse correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isClosed_setOf_isEpsCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    IsClosed {μ | IsEpsCoarseCorrelatedEquilibrium G ε μ} := by
  exact GameTheory.isClosed_setOf_isEpsCoarseCorrelatedEquilibrium G.payoff ε

/-- Closedness of the exact coarse correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isClosed_setOf_isCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) :
    IsClosed {μ | IsCoarseCorrelatedEquilibrium G μ} := by
  exact GameTheory.isClosed_setOf_isCoarseCorrelatedEquilibrium G.payoff

/-- Compactness of the $\varepsilon$-correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isCompact_setOf_isEpsCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    IsCompact {μ | IsEpsCorrelatedEquilibrium G ε μ} :=
  (isClosed_setOf_isEpsCorrelatedEquilibrium G ε).isCompact

/-- Compactness of the exact correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isCompact_setOf_isCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) :
    IsCompact {μ | IsCorrelatedEquilibrium G μ} := by
  exact GameTheory.isCompact_setOf_isCorrelatedEquilibrium G.payoff

/-- Compactness of the $\varepsilon$-coarse correlated equilibrium set. -/
theorem isCompact_setOf_isEpsCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    IsCompact {μ | IsEpsCoarseCorrelatedEquilibrium G ε μ} := by
  exact GameTheory.isCompact_setOf_isEpsCoarseCorrelatedEquilibrium G.payoff ε

/-- Compactness of the exact coarse correlated equilibrium set in `Convexity.StdSimplex`. -/
theorem isCompact_setOf_isCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) :
    IsCompact {μ | IsCoarseCorrelatedEquilibrium G μ} := by
  exact GameTheory.isCompact_setOf_isCoarseCorrelatedEquilibrium G.payoff

/-- Weight-vector polytope of $\varepsilon$-correlated equilibria in `(∀ j, A j) → ℝ`. -/
theorem image_weights_setOf_isEpsCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    (fun μ : Convexity.StdSimplex ℝ (∀ j, A j) ↦ (⇑μ.weights : (∀ j, A j) → ℝ)) ''
        {μ | IsEpsCorrelatedEquilibrium G ε μ} =
      {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
        ∀ i (φ : A i → A i), ∑ a, w a * G.payoff i (Function.update a i (φ (a i))) ≤
          (∑ a, w a * G.payoff i a) + ε} := by
  ext w; constructor
  · rintro ⟨μ, hμ, rfl⟩; exact ⟨μ.weights_nonneg, μ.total_of_fintype, hμ⟩
  · rintro ⟨hnn, hsum, hobey⟩
    obtain ⟨μ, hμw⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hnn, hsum⟩
    exact ⟨μ, fun i φ ↦ by simpa only [hμw] using hobey i φ, hμw⟩

/-- Weight-vector polytope of $\varepsilon$-coarse correlated equilibria in `(∀ j, A j) → ℝ`. -/
theorem image_weights_setOf_isEpsCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A)
    (ε : ℝ) :
    (fun μ : Convexity.StdSimplex ℝ (∀ j, A j) ↦ (⇑μ.weights : (∀ j, A j) → ℝ)) ''
        {μ | IsEpsCoarseCorrelatedEquilibrium G ε μ} =
      {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
        ∀ i (b : A i), ∑ a, w a * G.payoff i (Function.update a i b) ≤
          (∑ a, w a * G.payoff i a) + ε} := by
  ext w; constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨μ.weights_nonneg, μ.total_of_fintype, isEpsCoarseCorrelatedEquilibrium_iff.mp hμ⟩
  · rintro ⟨hnn, hsum, hobey⟩
    obtain ⟨μ, hμw⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hnn, hsum⟩
    exact ⟨μ, isEpsCoarseCorrelatedEquilibrium_iff.mpr fun i b ↦ by
      simpa only [hμw] using hobey i b, hμw⟩

/-- Weight-vector polytope of exact coarse correlated equilibria in `(∀ j, A j) → ℝ`. -/
theorem image_weights_setOf_isCoarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A) :
    (fun μ : Convexity.StdSimplex ℝ (∀ j, A j) ↦ (⇑μ.weights : (∀ j, A j) → ℝ)) ''
        {μ | IsCoarseCorrelatedEquilibrium G μ} =
      {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
        ∀ i (b : A i), ∑ a, w a * G.payoff i (Function.update a i b) ≤
          ∑ a, w a * G.payoff i a} := by
  simpa only [isEpsCoarseCorrelatedEquilibrium_zero_iff, add_zero] using
    image_weights_setOf_isEpsCoarseCorrelatedEquilibrium G 0

/-- Convexity of the $\varepsilon$-correlated equilibrium weight polytope. -/
theorem convex_setOf_epsCorrelatedEquilibrium_weights (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    Convex ℝ {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (φ : A i → A i), ∑ a, w a * G.payoff i (Function.update a i (φ (a i))) ≤
        (∑ a, w a * G.payoff i a) + ε} := by
  rw [← image_weights_setOf_isEpsCorrelatedEquilibrium]
  exact convex_image_weights_of_convexCombPair fun _ _ _ _ hs ht hst h₁ h₂ ↦
    h₁.convexCombPair h₂ hs ht hst

/-- Convexity of the exact correlated equilibrium weight polytope. -/
theorem convex_setOf_correlatedEquilibrium_weights (G : FiniteNormalFormGame ι A) :
    Convex ℝ {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (φ : A i → A i), ∑ a, w a * G.payoff i (Function.update a i (φ (a i))) ≤
        ∑ a, w a * G.payoff i a} :=
  GameTheory.convex_setOf_correlatedEquilibrium_weights G.payoff

/-- Convexity of the $\varepsilon$-coarse correlated equilibrium weight polytope. -/
theorem convex_setOf_epsCoarseCorrelatedEquilibrium_weights (G : FiniteNormalFormGame ι A)
    (ε : ℝ) :
    Convex ℝ {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (b : A i), ∑ a, w a * G.payoff i (Function.update a i b) ≤
        (∑ a, w a * G.payoff i a) + ε} := by
  rw [← image_weights_setOf_isEpsCoarseCorrelatedEquilibrium]
  exact convex_image_weights_of_convexCombPair fun _ _ _ _ hs ht hst h₁ h₂ ↦
    GameTheory.IsEpsCoarseCorrelatedEquilibrium.convexCombPair h₁ h₂ hs ht hst

/-- Convexity of the exact coarse correlated equilibrium weight polytope. -/
theorem convex_setOf_coarseCorrelatedEquilibrium_weights (G : FiniteNormalFormGame ι A) :
    Convex ℝ {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (b : A i), ∑ a, w a * G.payoff i (Function.update a i b) ≤
        ∑ a, w a * G.payoff i a} := by
  simpa only [add_zero] using convex_setOf_epsCoarseCorrelatedEquilibrium_weights G 0

/-- Closedness of the $\varepsilon$-correlated equilibrium weight polytope. -/
theorem isClosed_setOf_epsCorrelatedEquilibrium_weights (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    IsClosed {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (φ : A i → A i), ∑ a, w a * G.payoff i (Function.update a i (φ (a i))) ≤
        (∑ a, w a * G.payoff i a) + ε} := by
  rw [← image_weights_setOf_isEpsCorrelatedEquilibrium]
  exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (∀ j, A j)).isClosedMap _
    (isClosed_setOf_isEpsCorrelatedEquilibrium G ε)

/-- Closedness of the exact correlated equilibrium weight polytope. -/
theorem isClosed_setOf_correlatedEquilibrium_weights (G : FiniteNormalFormGame ι A) :
    IsClosed {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (φ : A i → A i), ∑ a, w a * G.payoff i (Function.update a i (φ (a i))) ≤
        ∑ a, w a * G.payoff i a} :=
  GameTheory.isClosed_setOf_correlatedEquilibrium_weights G.payoff

/-- Closedness of the $\varepsilon$-coarse correlated equilibrium weight polytope. -/
theorem isClosed_setOf_epsCoarseCorrelatedEquilibrium_weights (G : FiniteNormalFormGame ι A)
    (ε : ℝ) :
    IsClosed {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (b : A i), ∑ a, w a * G.payoff i (Function.update a i b) ≤
        (∑ a, w a * G.payoff i a) + ε} := by
  rw [← image_weights_setOf_isEpsCoarseCorrelatedEquilibrium]
  exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (∀ j, A j)).isClosedMap _
    (isClosed_setOf_isEpsCoarseCorrelatedEquilibrium G ε)

/-- Closedness of the exact coarse correlated equilibrium weight polytope. -/
theorem isClosed_setOf_coarseCorrelatedEquilibrium_weights (G : FiniteNormalFormGame ι A) :
    IsClosed {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (b : A i), ∑ a, w a * G.payoff i (Function.update a i b) ≤
        ∑ a, w a * G.payoff i a} := by
  simpa only [add_zero] using isClosed_setOf_epsCoarseCorrelatedEquilibrium_weights G 0

/-- Compactness of the $\varepsilon$-correlated equilibrium weight polytope. -/
theorem isCompact_setOf_epsCorrelatedEquilibrium_weights (G : FiniteNormalFormGame ι A) (ε : ℝ) :
    IsCompact {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (φ : A i → A i), ∑ a, w a * G.payoff i (Function.update a i (φ (a i))) ≤
        (∑ a, w a * G.payoff i a) + ε} := by
  rw [← image_weights_setOf_isEpsCorrelatedEquilibrium]
  exact (isCompact_setOf_isEpsCorrelatedEquilibrium G ε).image
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (∀ j, A j)).continuous

/-- Compactness of the exact correlated equilibrium weight polytope. -/
theorem isCompact_setOf_correlatedEquilibrium_weights (G : FiniteNormalFormGame ι A) :
    IsCompact {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (φ : A i → A i), ∑ a, w a * G.payoff i (Function.update a i (φ (a i))) ≤
        ∑ a, w a * G.payoff i a} :=
  GameTheory.isCompact_setOf_correlatedEquilibrium_weights G.payoff

/-- Compactness of the $\varepsilon$-coarse correlated equilibrium weight polytope. -/
theorem isCompact_setOf_epsCoarseCorrelatedEquilibrium_weights (G : FiniteNormalFormGame ι A)
    (ε : ℝ) :
    IsCompact {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (b : A i), ∑ a, w a * G.payoff i (Function.update a i b) ≤
        (∑ a, w a * G.payoff i a) + ε} := by
  rw [← image_weights_setOf_isEpsCoarseCorrelatedEquilibrium]
  exact (isCompact_setOf_isEpsCoarseCorrelatedEquilibrium G ε).image
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (∀ j, A j)).continuous

/-- Compactness of the exact coarse correlated equilibrium weight polytope. -/
theorem isCompact_setOf_coarseCorrelatedEquilibrium_weights (G : FiniteNormalFormGame ι A) :
    IsCompact {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (b : A i), ∑ a, w a * G.payoff i (Function.update a i b) ≤
        ∑ a, w a * G.payoff i a} := by
  simpa only [add_zero] using isCompact_setOf_epsCoarseCorrelatedEquilibrium_weights G 0

end HierarchyAndGeometry

/-! ### 4. Foster–Vohra and Hart–Mas-Colell no-regret empirical convergence -/

section NoRegretConvergence

variable {ι : Type*} {A : ι → Type*}

/-- Empirical distribution of a play sequence `s : ℕ → ∀ j, A j` over rounds `0, ..., T - 1`. -/
noncomputable def empiricalDistribution [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (s : ℕ → ∀ j, A j) {T : ℕ} (hT : 0 < T) : Convexity.StdSimplex ℝ (∀ j, A j) :=
  GameTheory.averageStdSimplex (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
    fun t ↦ Convexity.StdSimplex.single (s t)

/-- Definitional equality for `empiricalDistribution`. -/
theorem empiricalDistribution_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (s : ℕ → ∀ j, A j) {T : ℕ} (hT : 0 < T) :
    empiricalDistribution s hT =
      GameTheory.averageStdSimplex (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ Convexity.StdSimplex.single (s t)) := by rfl

/-- Pointwise weights of `empiricalDistribution`. -/
@[simp, grind =]
theorem weights_empiricalDistribution_apply [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (s : ℕ → ∀ j, A j) {T : ℕ} (hT : 0 < T) (a : ∀ j, A j) :
    (empiricalDistribution s hT).weights a =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (Convexity.StdSimplex.single (R := ℝ) (s t)).weights a := by
  rw [empiricalDistribution_def, GameTheory.weights_averageStdSimplex_apply, Finset.card_range]

/-- Expectation of `f` under `empiricalDistribution s hT` equals the time average over `range T`. -/
theorem sum_weights_empiricalDistribution_mul [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (s : ℕ → ∀ j, A j) {T : ℕ} (hT : 0 < T) (f : (∀ j, A j) → ℝ) :
    ∑ a : (∀ j, A j), (empiricalDistribution s hT).weights a * f a =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (s t) := by
  classical
  rw [empiricalDistribution_def, GameTheory.sum_weights_averageStdSimplex_mul, Finset.card_range]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single (s t)]
  · simp
  · intro x _ hxs
    simp [Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne' (Ne.symm hxs)]
  · intro hs; exact (hs (Finset.mem_univ (s t))).elim

/-- Time-averaged external regret of player `i` against constant action `b` over `T` rounds. -/
noncomputable def playerExternalRegretFor [DecidableEq ι] (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι) (b : A i) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (G.payoff i (Function.update (s t) i b) - G.payoff i (s t))

/-- Definitional equality for `playerExternalRegretFor`. -/
theorem playerExternalRegretFor_def [DecidableEq ι] (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι) (b : A i) :
    playerExternalRegretFor G s T i b =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (G.payoff i (Function.update (s t) i b) - G.payoff i (s t)) := by rfl

/-- Pointwise evaluation formula for `playerExternalRegretFor`. -/
@[simp, grind =]
theorem playerExternalRegretFor_apply [DecidableEq ι] (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι) (b : A i) :
    playerExternalRegretFor G s T i b =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (G.payoff i (Function.update (s t) i b) - G.payoff i (s t)) := by rfl

/-- Time-averaged swap regret of player `i` against modification `φ` over `T` rounds. -/
noncomputable def playerSwapRegretFor [DecidableEq ι] (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι) (φ : A i → A i) : ℝ :=
  (T : ℝ)⁻¹ *
    ∑ t ∈ Finset.range T, (G.payoff i (Function.update (s t) i (φ (s t i))) - G.payoff i (s t))

/-- Definitional equality for `playerSwapRegretFor`. -/
theorem playerSwapRegretFor_def [DecidableEq ι] (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι) (φ : A i → A i) :
    playerSwapRegretFor G s T i φ =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (G.payoff i (Function.update (s t) i (φ (s t i))) - G.payoff i (s t)) := by rfl

/-- Pointwise evaluation formula for `playerSwapRegretFor`. -/
@[simp, grind =]
theorem playerSwapRegretFor_apply [DecidableEq ι] (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι) (φ : A i → A i) :
    playerSwapRegretFor G s T i φ =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (G.payoff i (Function.update (s t) i (φ (s t i))) - G.payoff i (s t)) := by rfl

/-- Time-averaged internal regret of player `i` for replacing `b` with `c` over `T` rounds. -/
noncomputable def playerInternalRegretFor [DecidableEq ι] (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι) [DecidableEq (A i)] (b c : A i) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ (Finset.range T).filter (fun t ↦ s t i = b),
    (G.payoff i (Function.update (s t) i c) - G.payoff i (s t))

/-- Definitional equality for `playerInternalRegretFor`. -/
theorem playerInternalRegretFor_def [DecidableEq ι] (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι) [DecidableEq (A i)] (b c : A i) :
    playerInternalRegretFor G s T i b c =
      (T : ℝ)⁻¹ * ∑ t ∈ (Finset.range T).filter (fun t ↦ s t i = b),
        (G.payoff i (Function.update (s t) i c) - G.payoff i (s t)) := by rfl

/-- Pointwise evaluation formula for `playerInternalRegretFor`. -/
@[simp, grind =]
theorem playerInternalRegretFor_apply [DecidableEq ι] (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι) [DecidableEq (A i)] (b c : A i) :
    playerInternalRegretFor G s T i b c =
      (T : ℝ)⁻¹ * ∑ t ∈ (Finset.range T).filter (fun t ↦ s t i = b),
        (G.payoff i (Function.update (s t) i c) - G.payoff i (s t)) := by rfl

/-- Exact decomposition of swap regret into the sum of internal regrets over all actions `b`. -/
theorem playerSwapRegretFor_eq_sum_internalRegretFor [DecidableEq ι]
    (G : FiniteNormalFormGame ι A) (s : ℕ → ∀ j, A j) (T : ℕ) (i : ι)
    [Fintype (A i)] [DecidableEq (A i)] (φ : A i → A i) :
    playerSwapRegretFor G s T i φ = ∑ b : A i, playerInternalRegretFor G s T i b (φ b) := by
  simp only [playerSwapRegretFor_apply, playerInternalRegretFor_apply, ← Finset.mul_sum]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range T) (t := Finset.univ)
    (g := fun t ↦ s t i) (fun _ _ ↦ Finset.mem_univ _)
    (fun t ↦ G.payoff i (Function.update (s t) i (φ (s t i))) - G.payoff i (s t))
  rw [← hfib]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  rw [(Finset.mem_filter.mp ht).2]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- Finite-horizon characterization: `empiricalDistribution s hT` is an $\varepsilon$-coarse
correlated equilibrium iff every player's external regret is at most $\varepsilon$. -/
theorem isEpsCoarseCorrelatedEquilibrium_empiricalDistribution_iff (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) {T : ℕ} (hT : 0 < T) (ε : ℝ) :
    IsEpsCoarseCorrelatedEquilibrium G ε (empiricalDistribution s hT) ↔
      ∀ i (b : A i), playerExternalRegretFor G s T i b ≤ ε := by
  rw [isEpsCoarseCorrelatedEquilibrium_iff]
  refine forall₂_congr fun i b ↦ ?_
  rw [sum_weights_empiricalDistribution_mul, sum_weights_empiricalDistribution_mul,
    playerExternalRegretFor_apply, Finset.sum_sub_distrib, mul_sub]
  constructor <;> intro h <;> linarith

/-- Finite-horizon characterization: `empiricalDistribution s hT` is an $\varepsilon$-correlated
equilibrium iff every player's swap regret is at most $\varepsilon$. -/
theorem isEpsCorrelatedEquilibrium_empiricalDistribution_iff (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j) {T : ℕ} (hT : 0 < T) (ε : ℝ) :
    IsEpsCorrelatedEquilibrium G ε (empiricalDistribution s hT) ↔
      ∀ i (φ : A i → A i), playerSwapRegretFor G s T i φ ≤ ε := by
  rw [isEpsCorrelatedEquilibrium_iff]
  refine forall₂_congr fun i φ ↦ ?_
  rw [sum_weights_empiricalDistribution_mul, sum_weights_empiricalDistribution_mul,
    playerSwapRegretFor_apply, Finset.sum_sub_distrib, mul_sub]
  constructor <;> intro h <;> linarith

/-- Finite-horizon internal-regret bound for $\varepsilon$-correlated equilibrium. -/
theorem isEpsCorrelatedEquilibrium_empiricalDistribution_of_internalRegret [∀ i, DecidableEq (A i)]
    (G : FiniteNormalFormGame ι A) (s : ℕ → ∀ j, A j) {T : ℕ} (hT : 0 < T) {δ ε : ℝ}
    (hreg : ∀ i (b c : A i), playerInternalRegretFor G s T i b c ≤ δ)
    (hbound : ∀ i, (Fintype.card (A i) : ℝ) * δ ≤ ε) :
    IsEpsCorrelatedEquilibrium G ε (empiricalDistribution s hT) := by
  rw [isEpsCorrelatedEquilibrium_empiricalDistribution_iff]
  intro i φ
  rw [playerSwapRegretFor_eq_sum_internalRegretFor]
  calc ∑ b : A i, playerInternalRegretFor G s T i b (φ b) ≤ ∑ _b : A i, δ :=
        Finset.sum_le_sum fun b _ ↦ hreg i b (φ b)
    _ = (Fintype.card (A i) : ℝ) * δ := by simp
    _ ≤ ε := hbound i

/-- Every empirical distribution sequence admits a convergent strictly monotone subsequence. -/
theorem exists_subseq_tendsto_empiricalDistribution (s : ℕ → ∀ j, A j) :
    ∃ (μ : Convexity.StdSimplex ℝ (∀ j, A j)) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun k ↦ empiricalDistribution s (Nat.succ_pos (φ k)))
        Filter.atTop (nhds μ) := by
  have : FirstCountableTopology (Convexity.StdSimplex ℝ (∀ j, A j)) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (∀ j, A j)).isInducing
      |>.firstCountableTopology
  obtain ⟨μ, _, φ, hφ, htend⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n ↦ empiricalDistribution s (Nat.succ_pos n))
      fun _ ↦ Set.mem_univ _
  exact ⟨μ, φ, hφ, htend⟩

/-- Any subsequential limit of empirical distributions is a cluster point along `Filter.atTop`. -/
theorem mapClusterPt_of_tendsto_subseq {s : ℕ → ∀ j, A j}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun k ↦ empiricalDistribution s (Nat.succ_pos (φ k)))
      Filter.atTop (nhds μ)) :
    MapClusterPt μ Filter.atTop (fun n ↦ empiricalDistribution s (Nat.succ_pos n)) :=
  ClusterPt.mono htend.mapClusterPt <| by
    have hcomp : (fun k ↦ empiricalDistribution s (Nat.succ_pos (φ k))) =
        (fun n ↦ empiricalDistribution s (Nat.succ_pos n)) ∘ φ := rfl
    rw [hcomp, ← Filter.map_map]
    exact Filter.map_mono hφ.tendsto_atTop

/-- **No-external-regret convergence to coarse correlated equilibria**: if every player's
time-averaged external regret is eventually at most $\varepsilon$ for every $\varepsilon > 0$,
then empirical distributions are eventually $\varepsilon$-CCE, admit a cluster point, and every
cluster point (hence every subsequential limit) is an exact CCE. -/
theorem noExternalRegret_converges_coarseCorrelatedEquilibrium (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j)
    (hreg : ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ i (b : A i), playerExternalRegretFor G s (n + 1) i b ≤ ε) :
    (∀ ε > 0, ∀ᶠ n in Filter.atTop,
      IsEpsCoarseCorrelatedEquilibrium G ε (empiricalDistribution s (Nat.succ_pos n))) ∧
    (∃ μ : Convexity.StdSimplex ℝ (∀ j, A j),
      MapClusterPt μ Filter.atTop (fun n ↦ empiricalDistribution s (Nat.succ_pos n))) ∧
    (∀ μ : Convexity.StdSimplex ℝ (∀ j, A j),
      MapClusterPt μ Filter.atTop (fun n ↦ empiricalDistribution s (Nat.succ_pos n)) →
        IsCoarseCorrelatedEquilibrium G μ) := by
  have hev : ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      IsEpsCoarseCorrelatedEquilibrium G ε (empiricalDistribution s (Nat.succ_pos n)) :=
    fun ε hε ↦ (hreg ε hε).mono fun n hn ↦
      (isEpsCoarseCorrelatedEquilibrium_empiricalDistribution_iff G s (Nat.succ_pos n) ε).mpr hn
  refine ⟨hev, ?_, ?_⟩
  · obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_mapClusterPt (f := Filter.atTop)
      (u := fun n ↦ empiricalDistribution s (Nat.succ_pos n)) (by simp)
    exact ⟨μ, hμ⟩
  · intro μ hμ
    rw [isCoarseCorrelatedEquilibrium_iff]
    intro i b
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact isEpsCoarseCorrelatedEquilibrium_iff.mp
      ((isClosed_setOf_isEpsCoarseCorrelatedEquilibrium G ε).mem_of_mapClusterPt hμ (hev ε hε)) i b

/-- **Foster–Vohra / Hart–Mas-Colell no-swap-regret convergence to correlated equilibria**: if
every player's time-averaged swap regret is eventually at most $\varepsilon$ for every
$\varepsilon > 0$, then empirical distributions are eventually $\varepsilon$-CE, admit a cluster
point, and every cluster point (hence every subsequential limit) is an exact CE. -/
theorem noSwapRegret_converges_correlatedEquilibrium (G : FiniteNormalFormGame ι A)
    (s : ℕ → ∀ j, A j)
    (hreg : ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ i (φ : A i → A i), playerSwapRegretFor G s (n + 1) i φ ≤ ε) :
    (∀ ε > 0, ∀ᶠ n in Filter.atTop,
      IsEpsCorrelatedEquilibrium G ε (empiricalDistribution s (Nat.succ_pos n))) ∧
    (∃ μ : Convexity.StdSimplex ℝ (∀ j, A j),
      MapClusterPt μ Filter.atTop (fun n ↦ empiricalDistribution s (Nat.succ_pos n))) ∧
    (∀ μ : Convexity.StdSimplex ℝ (∀ j, A j),
      MapClusterPt μ Filter.atTop (fun n ↦ empiricalDistribution s (Nat.succ_pos n)) →
        IsCorrelatedEquilibrium G μ) := by
  have hev : ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      IsEpsCorrelatedEquilibrium G ε (empiricalDistribution s (Nat.succ_pos n)) :=
    fun ε hε ↦ (hreg ε hε).mono fun n hn ↦
      (isEpsCorrelatedEquilibrium_empiricalDistribution_iff G s (Nat.succ_pos n) ε).mpr hn
  refine ⟨hev, ?_, ?_⟩
  · obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_mapClusterPt (f := Filter.atTop)
      (u := fun n ↦ empiricalDistribution s (Nat.succ_pos n)) (by simp)
    exact ⟨μ, hμ⟩
  · intro μ hμ
    rw [isCorrelatedEquilibrium_iff]
    intro i φ
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact isEpsCorrelatedEquilibrium_iff.mp
      ((isClosed_setOf_isEpsCorrelatedEquilibrium G ε).mem_of_mapClusterPt hμ (hev ε hε)) i φ

/-- **No-internal-regret convergence to correlated equilibria**: vanishing time-averaged internal
regret implies vanishing swap regret and convergence to the correlated equilibrium polytope. -/
theorem noInternalRegret_converges_correlatedEquilibrium [∀ i, DecidableEq (A i)]
    (G : FiniteNormalFormGame ι A) (s : ℕ → ∀ j, A j)
    (hreg : ∀ δ > 0, ∀ᶠ n in Filter.atTop,
      ∀ i (b c : A i), playerInternalRegretFor G s (n + 1) i b c ≤ δ) :
    (∀ ε > 0, ∀ᶠ n in Filter.atTop,
      IsEpsCorrelatedEquilibrium G ε (empiricalDistribution s (Nat.succ_pos n))) ∧
    (∃ μ : Convexity.StdSimplex ℝ (∀ j, A j),
      MapClusterPt μ Filter.atTop (fun n ↦ empiricalDistribution s (Nat.succ_pos n))) ∧
    (∀ μ : Convexity.StdSimplex ℝ (∀ j, A j),
      MapClusterPt μ Filter.atTop (fun n ↦ empiricalDistribution s (Nat.succ_pos n)) →
        IsCorrelatedEquilibrium G μ) := by
  refine noSwapRegret_converges_correlatedEquilibrium G s fun ε hε ↦ ?_
  let M : ℝ := (∑ i : ι, (Fintype.card (A i) : ℝ)) + 1
  have hM : 0 < M := by
    have hnn : 0 ≤ ∑ i : ι, (Fintype.card (A i) : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
    dsimp only [M]; linarith
  refine (hreg (ε / M) (div_pos hε hM)).mono fun n hn ↦ ?_
  have hce := isEpsCorrelatedEquilibrium_empiricalDistribution_of_internalRegret (ε := ε) G s
    (Nat.succ_pos n) hn fun i ↦ ?_
  · exact (isEpsCorrelatedEquilibrium_empiricalDistribution_iff G s (Nat.succ_pos n) ε).mp hce
  · have hle : (Fintype.card (A i) : ℝ) ≤ M := by
      have hsingle : (Fintype.card (A i) : ℝ) ≤ ∑ j : ι, (Fintype.card (A j) : ℝ) :=
        Finset.single_le_sum (f := fun j ↦ (Fintype.card (A j) : ℝ))
          (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
      dsimp only [M]; linarith
    calc (Fintype.card (A i) : ℝ) * (ε / M) ≤ M * (ε / M) :=
          mul_le_mul_of_nonneg_right hle (div_pos hε hM).le
      _ = ε := mul_div_cancel₀ ε hM.ne'

end NoRegretConvergence

/-! ### 5. Monderer–Shapley potential games and Rosenthal congestion games -/

section PotentialGames

/-- An exact potential game pairing a normal-form game with a real-valued exact potential. -/
structure ExactPotentialGame (ι : Type*) [DecidableEq ι] (A : ι → Type*) where
  /-- Underlying normal-form game. -/
  game : FiniteNormalFormGame ι A
  /-- Exact potential function on pure action profiles. -/
  potential : (∀ j, A j) → ℝ
  /-- Exact potential witness matching unilateral payoff differences. -/
  isExactPotential : GameTheory.IsExactPotential game.payoff potential

/-- An ordinal potential game pairing a normal-form game with a real-valued ordinal potential. -/
structure OrdinalPotentialGame (ι : Type*) [DecidableEq ι] (A : ι → Type*) where
  /-- Underlying normal-form game. -/
  game : FiniteNormalFormGame ι A
  /-- Ordinal potential function on pure action profiles. -/
  potential : (∀ j, A j) → ℝ
  /-- Ordinal potential witness matching strict unilateral improvements. -/
  isOrdinalPotential : GameTheory.IsOrdinalPotentialOn (fun _ ↦ Set.univ) game.payoff potential

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

/-- Every exact potential game is an ordinal potential game with the same potential function. -/
def ExactPotentialGame.toOrdinalPotentialGame (P : ExactPotentialGame ι A) :
    OrdinalPotentialGame ι A where
  game := P.game
  potential := P.potential
  isOrdinalPotential :=
    (P.isExactPotential.isExactPotentialOn (fun _ ↦ Set.univ)).isOrdinalPotentialOn

/-- **Monderer–Shapley uniqueness theorem**: on a finite player set with nonempty action spaces,
any two exact potentials of the same game differ by an additive constant. -/
theorem ExactPotentialGame.potential_unique_up_to_const [Finite ι] [∀ j, Nonempty (A j)]
    (P : ExactPotentialGame ι A) {Ψ : (∀ j, A j) → ℝ}
    (hΨ : GameTheory.IsExactPotential P.game.payoff Ψ) :
    ∃ c : ℝ, ∀ a : (∀ j, A j), P.potential a = Ψ a + c := by
  let a₀ : ∀ j, A j := fun j ↦ Classical.arbitrary (A j)
  refine ⟨P.potential a₀ - Ψ a₀, fun a ↦ ?_⟩
  have hsub := P.isExactPotential.sub_eq_sub hΨ a a₀
  linarith

/-- **Finite improvement property (acyclicity)**: an ordinal potential game admits no strict
unilateral improvement cycle. -/
theorem OrdinalPotentialGame.not_improvementCycle (P : OrdinalPotentialGame ι A) (a : ∀ j, A j) :
    ¬ Relation.TransGen (GameTheory.BetterResponseStepOn (fun _ ↦ Set.univ) P.game.payoff) a a :=
  P.isOrdinalPotential.not_transGen_betterResponseStepOn_self a

/-- **Finite improvement property (length bound)**: every strict improvement path in a finite
ordinal potential game has length strictly less than the number of pure action profiles. -/
theorem OrdinalPotentialGame.improvementPath_length_lt [Fintype ι] [∀ j, Fintype (A j)]
    (P : OrdinalPotentialGame ι A) {m : ℕ} {path : Fin (m + 1) → ∀ j, A j}
    (hpath : GameTheory.IsImprovementPathOn (fun _ ↦ Set.univ) P.game.payoff path) :
    m < Fintype.card (∀ j, A j) := by
  have hfin : (Set.pi Set.univ fun j : ι ↦ (Set.univ : Set (A j))).Finite := Set.toFinite _
  have hlt := P.isOrdinalPotential.improvementPath_length_lt hfin hpath
  have hcard : hfin.toFinset.card = Fintype.card (∀ j, A j) := by
    rw [show hfin.toFinset = Finset.univ by ext a; simp]; rfl
  omega

/-- Every finite ordinal potential game with nonempty action spaces admits a pure Nash
equilibrium. -/
theorem OrdinalPotentialGame.exists_isPureNashEquilibrium [Finite ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] (P : OrdinalPotentialGame ι A) :
    ∃ a : ∀ j, A j, IsPureNashEquilibrium P.game a := by
  have hfin : (Set.pi Set.univ fun j : ι ↦ (Set.univ : Set (A j))).Finite := Set.toFinite _
  have hne : (Set.pi Set.univ fun j : ι ↦ (Set.univ : Set (A j))).Nonempty :=
    ⟨fun j ↦ Classical.arbitrary (A j), by simp⟩
  obtain ⟨a, ha⟩ := GameTheory.exists_isNashEquilibriumOn_of_isOrdinalPotentialOn_finite
    hfin hne P.isOrdinalPotential
  exact ⟨a, GameTheory.isNashEquilibriumOn_univ_iff.mp ha⟩

/-- Every finite exact potential game with nonempty action spaces admits a pure Nash
equilibrium. -/
theorem ExactPotentialGame.exists_isPureNashEquilibrium [Finite ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] (P : ExactPotentialGame ι A) :
    ∃ a : ∀ j, A j, IsPureNashEquilibrium P.game a :=
  P.toOrdinalPotentialGame.exists_isPureNashEquilibrium

end PotentialGames

section CongestionGames

/-- A finite unweighted congestion game over players `ι`, actions `A`, and resources `E`. -/
structure FiniteCongestionGame (ι : Type*) (A : ι → Type*) (E : Type*) where
  /-- Finite set of resources chosen by player `i` under action `a : A i`. -/
  resources : ∀ i, A i → Finset E
  /-- Per-user latency `latency e k` of resource `e` when `k` players use `e`. -/
  latency : E → ℕ → ℝ

variable {ι : Type*} {A : ι → Type*} {E : Type*}

/-- Congestion load (number of players using resource `e`) under pure action profile `a`. -/
def congestionLoad [Fintype ι] [DecidableEq E] (G : FiniteCongestionGame ι A E)
    (a : ∀ j, A j) (e : E) : ℕ :=
  (Finset.univ.filter fun j : ι ↦ e ∈ G.resources j (a j)).card

/-- Definitional equality for `congestionLoad`. -/
theorem congestionLoad_def [Fintype ι] [DecidableEq E] (G : FiniteCongestionGame ι A E)
    (a : ∀ j, A j) (e : E) :
    congestionLoad G a e = (Finset.univ.filter fun j : ι ↦ e ∈ G.resources j (a j)).card := by
  rfl

/-- Pointwise evaluation formula for `congestionLoad`. -/
@[simp, grind =]
theorem congestionLoad_apply [Fintype ι] [DecidableEq E] (G : FiniteCongestionGame ι A E)
    (a : ∀ j, A j) (e : E) :
    congestionLoad G a e = (Finset.univ.filter fun j : ι ↦ e ∈ G.resources j (a j)).card := by
  rfl

/-- Total latency cost incurred by player `i` under pure action profile `a`. -/
def congestionCost [Fintype ι] [DecidableEq E] (G : FiniteCongestionGame ι A E)
    (i : ι) (a : ∀ j, A j) : ℝ :=
  ∑ e ∈ G.resources i (a i), G.latency e (congestionLoad G a e)

/-- Definitional equality for `congestionCost`. -/
theorem congestionCost_def [Fintype ι] [DecidableEq E] (G : FiniteCongestionGame ι A E)
    (i : ι) (a : ∀ j, A j) :
    congestionCost G i a = ∑ e ∈ G.resources i (a i), G.latency e (congestionLoad G a e) := by
  rfl

/-- Pointwise evaluation formula for `congestionCost`. -/
@[simp, grind =]
theorem congestionCost_apply [Fintype ι] [DecidableEq E] (G : FiniteCongestionGame ι A E)
    (i : ι) (a : ∀ j, A j) :
    congestionCost G i a = ∑ e ∈ G.resources i (a i), G.latency e (congestionLoad G a e) := by
  rfl

/-- Normal-form game associated to a congestion game with payoff `payoff i a = -congestionCost`. -/
def FiniteCongestionGame.toNormalFormGame [Fintype ι] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) : FiniteNormalFormGame ι A where
  payoff i a := -congestionCost G i a

/-- Payoff evaluation formula for `FiniteCongestionGame.toNormalFormGame`. -/
@[simp, grind =]
theorem toNormalFormGame_payoff [Fintype ι] [DecidableEq E] (G : FiniteCongestionGame ι A E)
    (i : ι) (a : ∀ j, A j) :
    G.toNormalFormGame.payoff i a = -congestionCost G i a := by rfl

/-- Rosenthal's exact potential `∑ e, ∑ k ∈ Icc 1 (load a e), latency e k` for a congestion game. -/
def rosenthalPotential [Fintype ι] [Fintype E] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (a : ∀ j, A j) : ℝ :=
  ∑ e : E, ∑ k ∈ Finset.Icc 1 (congestionLoad G a e), G.latency e k

/-- Definitional equality for `rosenthalPotential`. -/
theorem rosenthalPotential_def [Fintype ι] [Fintype E] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (a : ∀ j, A j) :
    rosenthalPotential G a =
      ∑ e : E, ∑ k ∈ Finset.Icc 1 (congestionLoad G a e), G.latency e k := by rfl

/-- Pointwise evaluation formula for `rosenthalPotential`. -/
@[simp, grind =]
theorem rosenthalPotential_apply [Fintype ι] [Fintype E] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (a : ∀ j, A j) :
    rosenthalPotential G a =
      ∑ e : E, ∑ k ∈ Finset.Icc 1 (congestionLoad G a e), G.latency e k := by rfl

private lemma congestionLoad_eq_erase_add [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (a : ∀ j, A j) (i : ι) (e : E) :
    congestionLoad G a e =
      ((Finset.univ.erase i).filter fun j ↦ e ∈ G.resources j (a j)).card +
        if e ∈ G.resources i (a i) then 1 else 0 := by
  rw [congestionLoad_apply]
  by_cases h : e ∈ G.resources i (a i)
  · simp only [h, ↓reduceIte]
    rw [Finset.filter_erase, Finset.card_erase_add_one (by simp [h])]
  · simp only [h, ↓reduceIte, add_zero]
    congr 1; ext j
    by_cases hji : j = i
    · subst hji; simp [h]
    · simp [hji]

/-- **Rosenthal's potential theorem**: the negative Rosenthal potential is an exact potential for
the payoff-form normal-form game `G.toNormalFormGame`. -/
theorem isExactPotential_neg_rosenthalPotential [Fintype ι] [DecidableEq ι] [Fintype E]
    [DecidableEq E] (G : FiniteCongestionGame ι A E) :
    GameTheory.IsExactPotential G.toNormalFormGame.payoff (fun a ↦ -rosenthalPotential G a) := by
  rw [GameTheory.isExactPotential_iff]
  intro a i b
  set a' : ∀ j, A j := Function.update a i b
  have hcost : ∀ x : ∀ j, A j, congestionCost G i x =
      ∑ e : E, if e ∈ G.resources i (x i) then G.latency e (congestionLoad G x e) else 0 := by
    intro x
    rw [congestionCost_apply, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp
  have hdiff : rosenthalPotential G a' - rosenthalPotential G a =
      congestionCost G i a' - congestionCost G i a := by
    rw [rosenthalPotential_apply, rosenthalPotential_apply, hcost a', hcost a,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hother :
        ((Finset.univ.erase i).filter fun j ↦ e ∈ G.resources j (a' j)).card =
          ((Finset.univ.erase i).filter fun j ↦ e ∈ G.resources j (a j)).card := by
      congr 1
      refine Finset.filter_congr fun j hj ↦ ?_
      simp [a', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    set n₀ : ℕ := ((Finset.univ.erase i).filter fun j ↦ e ∈ G.resources j (a j)).card
    have hload_a := congestionLoad_eq_erase_add G a i e
    have hload_a' : congestionLoad G a' e = n₀ + if e ∈ G.resources i b then 1 else 0 := by
      simpa only [hother, a', Function.update_self] using congestionLoad_eq_erase_add G a' i e
    rw [show a' i = b from Function.update_self i b a, hload_a', hload_a]
    by_cases h1 : e ∈ G.resources i (a i) <;> by_cases h2 : e ∈ G.resources i b <;>
      simp only [h1, h2, ↓reduceIte, add_zero]
    · ring
    · rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n₀))]; ring
    · rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n₀))]; ring
    · ring
  simp only [toNormalFormGame_payoff]
  linarith

/-- View a finite congestion game as an `ExactPotentialGame` via `-rosenthalPotential G`. -/
def FiniteCongestionGame.toExactPotentialGame [Fintype ι] [DecidableEq ι] [Fintype E]
    [DecidableEq E] (G : FiniteCongestionGame ι A E) : ExactPotentialGame ι A where
  game := G.toNormalFormGame
  potential a := -rosenthalPotential G a
  isExactPotential := isExactPotential_neg_rosenthalPotential G

/-- **Rosenthal's theorem**: every finite unweighted congestion game with nonempty action spaces
has `-rosenthalPotential G` as an exact potential and admits a pure-strategy Nash equilibrium. -/
theorem congestionGame_rosenthalPotential_pureNash [Fintype ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] [Fintype E] [DecidableEq E] (G : FiniteCongestionGame ι A E) :
    GameTheory.IsExactPotential G.toNormalFormGame.payoff (fun a ↦ -rosenthalPotential G a) ∧
      ∃ a : ∀ j, A j, IsPureNashEquilibrium G.toNormalFormGame a :=
  ⟨isExactPotential_neg_rosenthalPotential G, G.toExactPotentialGame.exists_isPureNashEquilibrium⟩

end CongestionGames

/-! ### 6. Concrete non-vacuity witnesses -/

section ConcreteWitnesses

/-- Two-player Matching Pennies as a `FiniteNormalFormGame`. -/
def matchingPenniesGame : FiniteNormalFormGame (Fin 2) (fun _ ↦ Fin 2) where
  payoff := GameTheory.matchingPenniesPayoff

/-- Matching Pennies admits no pure-strategy Nash equilibrium. -/
theorem not_exists_isPureNashEquilibrium_matchingPenniesGame :
    ¬ ∃ a : Fin 2 → Fin 2, IsPureNashEquilibrium matchingPenniesGame a :=
  GameTheory.not_exists_isNashEquilibrium_matchingPennies

/-- The uniform `(1/2, 1/2)` profile (`Convexity.StdSimplex.barycenter`) is a mixed Nash
equilibrium of Matching Pennies. -/
theorem isMixedNashEquilibrium_barycenter_matchingPenniesGame :
    IsMixedNashEquilibrium matchingPenniesGame (fun _ ↦ Convexity.StdSimplex.barycenter) :=
  GameTheory.isMixedNashEquilibrium_barycenter_matchingPennies

/-- Symmetric two-player, two-link unweighted congestion game with linear latency `k`. -/
def twoLinkCongestionGame : FiniteCongestionGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2) where
  resources _ a := {a}
  latency _ k := (k : ℝ)

/-- The negative Rosenthal potential is an exact potential for `twoLinkCongestionGame`. -/
theorem isExactPotential_twoLinkCongestionGame :
    GameTheory.IsExactPotential twoLinkCongestionGame.toNormalFormGame.payoff
      (fun a ↦ -rosenthalPotential twoLinkCongestionGame a) :=
  isExactPotential_neg_rosenthalPotential twoLinkCongestionGame

/-- The load-balanced profile `![0, 1]` is a pure Nash equilibrium of `twoLinkCongestionGame`. -/
theorem isPureNashEquilibrium_twoLinkCongestionGame :
    IsPureNashEquilibrium twoLinkCongestionGame.toNormalFormGame ![0, 1] := by
  rw [isPureNashEquilibrium_iff]
  intro i b
  fin_cases i <;> fin_cases b <;>
    simp only [toNormalFormGame_payoff, congestionCost_apply, twoLinkCongestionGame,
      Finset.sum_singleton, congestionLoad_apply, Finset.mem_singleton, neg_le_neg_iff,
      Nat.cast_le] <;> decide

/-- The congested profile `![0, 0]` is not a pure Nash equilibrium of `twoLinkCongestionGame`. -/
theorem not_isPureNashEquilibrium_twoLinkCongestionGame_zero :
    ¬ IsPureNashEquilibrium twoLinkCongestionGame.toNormalFormGame ![0, 0] := by
  rw [isPureNashEquilibrium_iff]
  push Not
  refine ⟨0, 1, ?_⟩
  simp only [toNormalFormGame_payoff, congestionCost_apply, twoLinkCongestionGame,
    Finset.sum_singleton, congestionLoad_apply, Finset.mem_singleton, neg_lt_neg_iff,
    Nat.cast_lt]
  decide

/-- Strict separation `CCE \ CE ≠ ∅` on a finite normal-form game (`2` players, `3` actions). -/
theorem exists_isCoarseCorrelatedEquilibrium_not_isCorrelatedEquilibrium :
    ∃ (G : FiniteNormalFormGame (Fin 2) (fun _ ↦ Fin 3))
      (μ : Convexity.StdSimplex ℝ (Fin 2 → Fin 3)),
      IsCoarseCorrelatedEquilibrium G μ ∧ ¬ IsCorrelatedEquilibrium G μ := by
  obtain ⟨u, μ, hCCE, hCE⟩ :=
    GameTheory.exists_isCoarseCorrelatedEquilibrium_not_isCorrelatedEquilibrium
  exact ⟨⟨u⟩, μ, hCCE, hCE⟩

end ConcreteWitnesses

end

end Optimization.GameTheory.Equilibrium
