module

public import PaperLib.Optimization.GameTheory.CooperativeCore
public import PaperLib.Optimization.GameTheory.CoreFoundations.NashCorrelatedPotential
public import PaperLib.Optimization.GameTheory.ShapleyUniqueness
public import PaperLib.Optimization.GameTheory.ShapleyValue
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smoothness, Price of Anarchy, Shapley Value, and the Bondareva–Shapley Core Theorem

This module develops Roughgarden's $(\lambda, \mu)$-smoothness framework for robust Price of
Anarchy bounds, explicit congestion and nonatomic routing instantiations, and the foundational
cooperative transferable-utility (TU) game theory around the Shapley value, Harsanyi dividends,
convex games, and the Bondareva–Shapley balancedness characterization of core nonemptiness under
standard Lean axioms.

## Main declarations

- `Optimization.GameTheory.Equilibrium.FiniteCostGame`,
  `Optimization.GameTheory.Equilibrium.FiniteCostGame.toNormalFormGame`,
  `Optimization.GameTheory.Equilibrium.socialCost`,
  `Optimization.GameTheory.Equilibrium.expectedSocialCost`,
  `Optimization.GameTheory.Equilibrium.mixedSocialCost`,
  `Optimization.GameTheory.Equilibrium.optimalSocialCost`,
  `Optimization.GameTheory.Equilibrium.exists_optimalSocialCost_profile`,
  `Optimization.GameTheory.Equilibrium.IsSmoothCostGame`: finite cost-minimization games and
  Roughgarden's $(\lambda, \mu)$-smoothness predicate.
- `Optimization.GameTheory.Equilibrium.ccePriceOfAnarchy`,
  `Optimization.GameTheory.Equilibrium.cePriceOfAnarchy`,
  `Optimization.GameTheory.Equilibrium.mixedPriceOfAnarchy`,
  `Optimization.GameTheory.Equilibrium.purePriceOfAnarchy`,
  `Optimization.GameTheory.Equilibrium.roughgardenSmooth_epsCce_expectedSocialCost_le`,
  `Optimization.GameTheory.Equilibrium.roughgardenSmooth_cce_priceOfAnarchy_le`: Price of Anarchy
  hierarchy and Roughgarden's extension theorem across CCE, CE, mixed Nash, and pure Nash.
- `Optimization.GameTheory.Equilibrium.roughgarden_affine_nat_ineq`,
  `Optimization.GameTheory.Equilibrium.FiniteCongestionGame.toCostGame`,
  `Optimization.GameTheory.Equilibrium.isSmoothCostGame_affineCongestionGame`,
  `Optimization.GameTheory.Equilibrium.affineCongestionGame_cce_priceOfAnarchy_le_five_halves`:
  $(5/3, 1/3)$-smoothness and $5/2$ robust Price of Anarchy for affine unweighted congestion games.
- `Optimization.GameTheory.Equilibrium.pigou_affine_real_ineq`,
  `Optimization.GameTheory.Equilibrium.NonatomicRoutingGame`,
  `Optimization.GameTheory.Equilibrium.IsFeasibleFlow`,
  `Optimization.GameTheory.Equilibrium.nonatomicSocialCost`,
  `Optimization.GameTheory.Equilibrium.IsWardropEquilibrium`,
  `Optimization.GameTheory.Equilibrium.wardrop_variational_ineq`,
  `Optimization.GameTheory.Equilibrium.nonatomicRouting_affine_poa_le_four_thirds`,
  `Optimization.GameTheory.Equilibrium.pigouNetwork`: Wardrop equilibrium variational inequality,
  affine $4/3$ bound, and the tight two-edge Pigou network witness.
- `Optimization.GameTheory.Equilibrium.CooperativeTUGame`,
  `Optimization.GameTheory.Equilibrium.shapleyValue`,
  `Optimization.GameTheory.Equilibrium.unanimityTUGame`,
  `Optimization.GameTheory.Equilibrium.harsanyiDividend`,
  `Optimization.GameTheory.Equilibrium.shapleyValue_eq_sum_harsanyiDividend`,
  `Optimization.GameTheory.Equilibrium.shapleyValue_unique_of_axioms`,
  `Optimization.GameTheory.Equilibrium.existsUnique_shapleyValue_of_axioms`: grounded TU games,
  Shapley value, Harsanyi dividend expansion, and axiomatic uniqueness.
- `Optimization.GameTheory.Equilibrium.core`,
  `Optimization.GameTheory.Equilibrium.IsConvexTUGame`,
  `Optimization.GameTheory.Equilibrium.shapleyValue_mem_core_of_isConvexTUGame`,
  `Optimization.GameTheory.Equilibrium.IsBalancedWeights`,
  `Optimization.GameTheory.Equilibrium.IsBalanced`,
  `Optimization.GameTheory.Equilibrium.bondarevaShapley_coreNonempty_iff_balanced`: Gillies' core,
  Shapley's convex-game core inclusion, and the Bondareva–Shapley theorem via Farkas duality.
- Concrete non-vacuity and separation witnesses: `twoLinkAffineCongestionGame` smoothness,
  `pigouNetwork`, `majorityTUGame3`, `gloveTUGame3`, and `synergyTUGame2`.
-/

namespace Optimization.GameTheory.Equilibrium

public section

/-! ### 1. Roughgarden's `(λ, μ)`-smooth cost-minimization games and robust Price of Anarchy -/

section SmoothCostGames

/-- A finite cost-minimization game over players `ι` and action spaces `A : ι → Type*`, specifying
each player's real-valued cost function on pure action profiles. -/
@[ext]
structure FiniteCostGame (ι : Type*) (A : ι → Type*) where
  /-- Cost `cost i a` incurred by player `i` under pure action profile `a`. -/
  cost : ι → (∀ j, A j) → ℝ

variable {ι : Type*} {A : ι → Type*}

/-- View a cost-minimization game as a payoff-maximization `FiniteNormalFormGame` via negation. -/
def FiniteCostGame.toNormalFormGame (G : FiniteCostGame ι A) : FiniteNormalFormGame ι A where
  payoff i a := -G.cost i a

/-- Payoff evaluation formula for `FiniteCostGame.toNormalFormGame`. -/
@[simp, grind =]
theorem FiniteCostGame.toNormalFormGame_payoff (G : FiniteCostGame ι A) (i : ι) (a : ∀ j, A j) :
    G.toNormalFormGame.payoff i a = -G.cost i a := by rfl

section SocialCost

variable [Fintype ι]

/-- Aggregate social cost `∑ i, G.cost i a` of a pure action profile `a`. -/
def socialCost (G : FiniteCostGame ι A) (a : ∀ j, A j) : ℝ :=
  ∑ i : ι, G.cost i a

/-- Definitional equality for `socialCost`. -/
theorem socialCost_def (G : FiniteCostGame ι A) (a : ∀ j, A j) :
    socialCost G a = ∑ i : ι, G.cost i a := by rfl

/-- Pointwise evaluation formula for `socialCost`. -/
@[simp, grind =]
theorem socialCost_apply (G : FiniteCostGame ι A) (a : ∀ j, A j) :
    socialCost G a = ∑ i : ι, G.cost i a := by rfl

/-- Optimal social cost `sInf (Set.range (socialCost G))` across all pure action profiles. -/
noncomputable def optimalSocialCost (G : FiniteCostGame ι A) : ℝ :=
  sInf (Set.range (socialCost G))

/-- Definitional equality for `optimalSocialCost`. -/
theorem optimalSocialCost_def (G : FiniteCostGame ι A) :
    optimalSocialCost G = sInf (Set.range (socialCost G)) := by rfl

/-- Expected social cost of `G` under a correlated joint distribution `ν`. -/
noncomputable def expectedSocialCost [DecidableEq ι] [∀ i, Fintype (A i)] (G : FiniteCostGame ι A)
    (ν : Convexity.StdSimplex ℝ (∀ j, A j)) : ℝ :=
  ∑ a : (∀ j, A j), ν.weights a * socialCost G a

/-- Definitional equality for `expectedSocialCost`. -/
theorem expectedSocialCost_def [DecidableEq ι] [∀ i, Fintype (A i)] (G : FiniteCostGame ι A)
    (ν : Convexity.StdSimplex ℝ (∀ j, A j)) :
    expectedSocialCost G ν = ∑ a : (∀ j, A j), ν.weights a * socialCost G a := by rfl

/-- Pointwise evaluation formula for `expectedSocialCost`. -/
@[simp, grind =]
theorem expectedSocialCost_apply [DecidableEq ι] [∀ i, Fintype (A i)] (G : FiniteCostGame ι A)
    (ν : Convexity.StdSimplex ℝ (∀ j, A j)) :
    expectedSocialCost G ν = ∑ a : (∀ j, A j), ν.weights a * socialCost G a := by rfl

/-- Evaluating `expectedSocialCost` at a pure point-mass profile recovers `socialCost`. -/
theorem expectedSocialCost_single [DecidableEq ι] [∀ i, Fintype (A i)] (G : FiniteCostGame ι A)
    (a : ∀ j, A j) :
    expectedSocialCost G (Convexity.StdSimplex.single a) = socialCost G a := by
  classical
  rw [expectedSocialCost_apply, Finset.sum_eq_single a]
  · simp
  · intro x _ hxa
    simp [Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne' (Ne.symm hxa)]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Expected social cost of `G` under a mixed-strategy profile `σ`. -/
noncomputable def mixedSocialCost [DecidableEq ι] [∀ i, Fintype (A i)] (G : FiniteCostGame ι A)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) : ℝ :=
  expectedSocialCost G (GameTheory.productStdSimplex σ)

/-- Definitional equality for `mixedSocialCost`. -/
theorem mixedSocialCost_def [DecidableEq ι] [∀ i, Fintype (A i)] (G : FiniteCostGame ι A)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    mixedSocialCost G σ = expectedSocialCost G (GameTheory.productStdSimplex σ) := by rfl

/-- Pointwise evaluation formula for `mixedSocialCost`. -/
@[simp, grind =]
theorem mixedSocialCost_apply [DecidableEq ι] [∀ i, Fintype (A i)] (G : FiniteCostGame ι A)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    mixedSocialCost G σ = ∑ a : (∀ j, A j), (∏ j, (σ j).weights (a j)) * socialCost G a := by
  simp [mixedSocialCost_def, expectedSocialCost_apply]

/-- Evaluating `mixedSocialCost` on pure point-mass strategies recovers `socialCost`. -/
theorem mixedSocialCost_single [DecidableEq ι] [∀ i, Fintype (A i)] (G : FiniteCostGame ι A)
    (a : ∀ j, A j) :
    mixedSocialCost G (fun j ↦ Convexity.StdSimplex.single (a j)) = socialCost G a := by
  classical
  rw [mixedSocialCost_apply, Finset.sum_eq_single a]
  · simp
  · intro x _ hxa
    have hne : ∃ j : ι, x j ≠ a j := by
      by_contra hall; push Not at hall; exact hxa (funext hall)
    rcases hne with ⟨j, hj⟩
    have hprod : ∏ k : ι, (Convexity.StdSimplex.single (R := ℝ) (a k)).weights (x k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by
        simp [Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne' (Ne.symm hj)])
    rw [hprod, zero_mul]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Every pure profile has social cost at least `optimalSocialCost G`. -/
theorem optimalSocialCost_le [∀ i, Finite (A i)] (G : FiniteCostGame ι A) (a : ∀ j, A j) :
    optimalSocialCost G ≤ socialCost G a :=
  csInf_le (Set.finite_range (socialCost G)).bddBelow ⟨a, rfl⟩

/-- When all action spaces are finite and nonempty, some pure action profile attains
`optimalSocialCost G`. -/
theorem exists_optimalSocialCost_profile [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (G : FiniteCostGame ι A) :
    ∃ sStar : ∀ j, A j, socialCost G sStar = optimalSocialCost G := by
  have : Fintype (∀ j, A j) := Fintype.ofFinite (∀ j, A j)
  have hne : (Finset.univ : Finset (∀ j, A j)).Nonempty :=
    ⟨fun j ↦ Classical.arbitrary (A j), Finset.mem_univ _⟩
  obtain ⟨sStar, _, hsStar⟩ := Finset.exists_min_image Finset.univ (socialCost G) hne
  refine ⟨sStar, le_antisymm ?_ (optimalSocialCost_le G sStar)⟩
  rw [optimalSocialCost_def]
  exact le_csInf ⟨socialCost G sStar, sStar, rfl⟩ (by
    rintro _ ⟨a, rfl⟩; exact hsStar a (Finset.mem_univ a))

private lemma expectedSocialCost_le_sum_abs [DecidableEq ι] [∀ i, Fintype (A i)]
    (G : FiniteCostGame ι A) (ν : Convexity.StdSimplex ℝ (∀ j, A j)) :
    expectedSocialCost G ν ≤ ∑ a : (∀ j, A j), |socialCost G a| := by
  rw [expectedSocialCost_apply]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hle1 : ν.weights a ≤ 1 := by
    calc ν.weights a ≤ ∑ b : (∀ j, A j), ν.weights b :=
          Finset.single_le_sum (fun b _ ↦ ν.weights_nonneg b) (Finset.mem_univ a)
      _ = 1 := ν.total_of_fintype
  calc ν.weights a * socialCost G a ≤ ν.weights a * |socialCost G a| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (ν.weights_nonneg a)
    _ ≤ 1 * |socialCost G a| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
    _ = |socialCost G a| := one_mul _

private lemma bddAbove_expectedSocialCost_image [DecidableEq ι] [∀ i, Fintype (A i)]
    (G : FiniteCostGame ι A) (S : Set (Convexity.StdSimplex ℝ (∀ j, A j))) :
    BddAbove (expectedSocialCost G '' S) :=
  ⟨∑ a : (∀ j, A j), |socialCost G a|, by
    rintro _ ⟨ν, _, rfl⟩; exact expectedSocialCost_le_sum_abs G ν⟩

private lemma bddAbove_mixedSocialCost_image [DecidableEq ι] [∀ i, Fintype (A i)]
    (G : FiniteCostGame ι A) (S : Set (∀ j, Convexity.StdSimplex ℝ (A j))) :
    BddAbove (mixedSocialCost G '' S) :=
  ⟨∑ a : (∀ j, A j), |socialCost G a|, by
    rintro _ ⟨σ, _, rfl⟩
    rw [mixedSocialCost_def]
    exact expectedSocialCost_le_sum_abs G (GameTheory.productStdSimplex σ)⟩

/-- Roughgarden's `(λ, μ)`-smoothness predicate for a finite cost-minimization game `G`. -/
def IsSmoothCostGame [DecidableEq ι] (G : FiniteCostGame ι A) (lam mu : ℝ) : Prop :=
  ∀ s sStar : ∀ j, A j,
    ∑ i : ι, G.cost i (Function.update s i (sStar i)) ≤
      lam * socialCost G sStar + mu * socialCost G s

/-- Definitional equality for `IsSmoothCostGame`. -/
theorem isSmoothCostGame_def [DecidableEq ι] (G : FiniteCostGame ι A) (lam mu : ℝ) :
    IsSmoothCostGame G lam mu =
      (∀ s sStar : ∀ j, A j,
        ∑ i : ι, G.cost i (Function.update s i (sStar i)) ≤
          lam * socialCost G sStar + mu * socialCost G s) := by rfl

/-- Logical characterization of `IsSmoothCostGame`. -/
@[simp, grind =]
theorem isSmoothCostGame_iff [DecidableEq ι] {G : FiniteCostGame ι A} {lam mu : ℝ} :
    IsSmoothCostGame G lam mu ↔
      ∀ s sStar : ∀ j, A j,
        ∑ i : ι, G.cost i (Function.update s i (sStar i)) ≤
          lam * socialCost G sStar + mu * socialCost G s := by rfl

/-- Any `(λ, μ)`-smooth cost game admitting a positive-cost profile satisfies `1 - μ ≤ λ`. -/
theorem IsSmoothCostGame.one_sub_le_lam [DecidableEq ι] {G : FiniteCostGame ι A} {lam mu : ℝ}
    (hsmooth : IsSmoothCostGame G lam mu) {s : ∀ j, A j} (hs : 0 < socialCost G s) :
    1 - mu ≤ lam := by
  have h := hsmooth s s
  have hupd : ∑ i : ι, G.cost i (Function.update s i (s i)) = socialCost G s := by
    simp only [Function.update_eq_self, socialCost_apply]
  rw [hupd] at h
  nlinarith

end SocialCost

section PriceOfAnarchy

variable [Fintype ι] [DecidableEq ι]

/-- Pure Nash Price of Anarchy of a finite cost-minimization game `G`. -/
noncomputable def purePriceOfAnarchy (G : FiniteCostGame ι A) : ℝ :=
  sSup (socialCost G '' {a | IsPureNashEquilibrium G.toNormalFormGame a}) /
    optimalSocialCost G

/-- Definitional equality for `purePriceOfAnarchy`. -/
theorem purePriceOfAnarchy_def (G : FiniteCostGame ι A) :
    purePriceOfAnarchy G =
      sSup (socialCost G '' {a | IsPureNashEquilibrium G.toNormalFormGame a}) /
        optimalSocialCost G := by rfl

section FiniteActions

variable [∀ i, Fintype (A i)]

/-- Coarse correlated Price of Anarchy of a finite cost-minimization game `G`. -/
noncomputable def ccePriceOfAnarchy (G : FiniteCostGame ι A) : ℝ :=
  sSup (expectedSocialCost G '' {ν | IsCoarseCorrelatedEquilibrium G.toNormalFormGame ν}) /
    optimalSocialCost G

/-- Definitional equality for `ccePriceOfAnarchy`. -/
theorem ccePriceOfAnarchy_def (G : FiniteCostGame ι A) :
    ccePriceOfAnarchy G =
      sSup (expectedSocialCost G '' {ν | IsCoarseCorrelatedEquilibrium G.toNormalFormGame ν}) /
        optimalSocialCost G := by rfl

/-- Correlated Price of Anarchy of a finite cost-minimization game `G`. -/
noncomputable def cePriceOfAnarchy (G : FiniteCostGame ι A) : ℝ :=
  sSup (expectedSocialCost G '' {ν | IsCorrelatedEquilibrium G.toNormalFormGame ν}) /
    optimalSocialCost G

/-- Definitional equality for `cePriceOfAnarchy`. -/
theorem cePriceOfAnarchy_def (G : FiniteCostGame ι A) :
    cePriceOfAnarchy G =
      sSup (expectedSocialCost G '' {ν | IsCorrelatedEquilibrium G.toNormalFormGame ν}) /
        optimalSocialCost G := by rfl

/-- Mixed Nash Price of Anarchy of a finite cost-minimization game `G`. -/
noncomputable def mixedPriceOfAnarchy (G : FiniteCostGame ι A) : ℝ :=
  sSup (mixedSocialCost G '' {σ | IsMixedNashEquilibrium G.toNormalFormGame σ}) /
    optimalSocialCost G

/-- Definitional equality for `mixedPriceOfAnarchy`. -/
theorem mixedPriceOfAnarchy_def (G : FiniteCostGame ι A) :
    mixedPriceOfAnarchy G =
      sSup (mixedSocialCost G '' {σ | IsMixedNashEquilibrium G.toNormalFormGame σ}) /
        optimalSocialCost G := by rfl

/-- Monotonicity `purePriceOfAnarchy G ≤ mixedPriceOfAnarchy G` when a pure Nash equilibrium exists
and `0 < optimalSocialCost G`. -/
theorem purePriceOfAnarchy_le_mixedPriceOfAnarchy (G : FiniteCostGame ι A)
    (hopt : 0 < optimalSocialCost G)
    (hpure : ∃ a : ∀ j, A j, IsPureNashEquilibrium G.toNormalFormGame a) :
    purePriceOfAnarchy G ≤ mixedPriceOfAnarchy G := by
  rw [purePriceOfAnarchy_def, mixedPriceOfAnarchy_def]
  refine div_le_div_of_nonneg_right ?_ hopt.le
  rcases hpure with ⟨a₀, ha₀⟩
  refine csSup_le_csSup (bddAbove_mixedSocialCost_image G _)
    ⟨socialCost G a₀, a₀, ha₀, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨fun j ↦ Convexity.StdSimplex.single (a j), ha.isMixedNashEquilibrium_single,
    mixedSocialCost_single G a⟩

/-- Monotonicity `mixedPriceOfAnarchy G ≤ cePriceOfAnarchy G` when all action spaces are nonempty
and `0 < optimalSocialCost G`. -/
theorem mixedPriceOfAnarchy_le_cePriceOfAnarchy [∀ i, Nonempty (A i)] (G : FiniteCostGame ι A)
    (hopt : 0 < optimalSocialCost G) :
    mixedPriceOfAnarchy G ≤ cePriceOfAnarchy G := by
  rw [mixedPriceOfAnarchy_def, cePriceOfAnarchy_def]
  refine div_le_div_of_nonneg_right ?_ hopt.le
  obtain ⟨σ₀, hσ₀⟩ := exists_mixedNashEquilibrium G.toNormalFormGame
  refine csSup_le_csSup (bddAbove_expectedSocialCost_image G _)
    ⟨mixedSocialCost G σ₀, σ₀, hσ₀, rfl⟩ ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨GameTheory.productStdSimplex σ, hσ.isCorrelatedEquilibrium_productStdSimplex, rfl⟩

/-- Monotonicity `cePriceOfAnarchy G ≤ ccePriceOfAnarchy G` when all action spaces are nonempty
and `0 < optimalSocialCost G`. -/
theorem cePriceOfAnarchy_le_ccePriceOfAnarchy [∀ i, Nonempty (A i)] (G : FiniteCostGame ι A)
    (hopt : 0 < optimalSocialCost G) :
    cePriceOfAnarchy G ≤ ccePriceOfAnarchy G := by
  rw [cePriceOfAnarchy_def, ccePriceOfAnarchy_def]
  refine div_le_div_of_nonneg_right ?_ hopt.le
  obtain ⟨σ₀, hσ₀⟩ := exists_mixedNashEquilibrium G.toNormalFormGame
  refine csSup_le_csSup (bddAbove_expectedSocialCost_image G _)
    ⟨expectedSocialCost G (GameTheory.productStdSimplex σ₀), GameTheory.productStdSimplex σ₀,
      hσ₀.isCorrelatedEquilibrium_productStdSimplex, rfl⟩ ?_
  rintro _ ⟨ν, hν, rfl⟩
  exact ⟨ν, hν.isCoarseCorrelatedEquilibrium, rfl⟩

/-- **Roughgarden's extension theorem for `ε`-coarse correlated equilibria**: in any
`(λ, μ)`-smooth finite cost game with `μ < 1`, every `ε`-CCE `ν` satisfies
`expectedSocialCost G ν ≤ (λ / (1 - μ)) * socialCost G sStar + (|ι| * ε) / (1 - μ)`
for every reference profile `sStar`. -/
theorem roughgardenSmooth_epsCce_expectedSocialCost_le {G : FiniteCostGame ι A} {lam mu ε : ℝ}
    {ν : Convexity.StdSimplex ℝ (∀ j, A j)}
    (hsmooth : IsSmoothCostGame G lam mu) (hmu : mu < 1)
    (hcce : IsEpsCoarseCorrelatedEquilibrium G.toNormalFormGame ε ν) (sStar : ∀ j, A j) :
    expectedSocialCost G ν ≤
      (lam / (1 - mu)) * socialCost G sStar + ((Fintype.card ι : ℝ) * ε) / (1 - mu) := by
  have h1m : 0 < 1 - mu := by linarith
  have hdev : ∀ i : ι,
      ∑ a : (∀ j, A j), ν.weights a * G.cost i a ≤
        (∑ a : (∀ j, A j), ν.weights a * G.cost i (Function.update a i (sStar i))) + ε := by
    intro i
    have hi := (isEpsCoarseCorrelatedEquilibrium_iff.mp hcce) i (sStar i)
    simp only [FiniteCostGame.toNormalFormGame_payoff, mul_neg, Finset.sum_neg_distrib] at hi
    linarith
  have hsum_dev :
      ∑ i : ι, ∑ a : (∀ j, A j), ν.weights a * G.cost i a ≤
        (∑ i : ι, ∑ a : (∀ j, A j), ν.weights a * G.cost i (Function.update a i (sStar i))) +
          (Fintype.card ι : ℝ) * ε := by
    calc ∑ i : ι, ∑ a : (∀ j, A j), ν.weights a * G.cost i a
        ≤ ∑ i : ι,
            ((∑ a : (∀ j, A j), ν.weights a * G.cost i (Function.update a i (sStar i))) + ε) :=
          Finset.sum_le_sum fun i _ ↦ hdev i
      _ = (∑ i : ι, ∑ a : (∀ j, A j), ν.weights a * G.cost i (Function.update a i (sStar i))) +
            (Fintype.card ι : ℝ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlhs : ∑ i : ι, ∑ a : (∀ j, A j), ν.weights a * G.cost i a = expectedSocialCost G ν := by
    rw [Finset.sum_comm, expectedSocialCost_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [socialCost_apply, Finset.mul_sum]
  have hrhs :
      ∑ i : ι, ∑ a : (∀ j, A j), ν.weights a * G.cost i (Function.update a i (sStar i)) ≤
        lam * socialCost G sStar + mu * expectedSocialCost G ν := by
    calc ∑ i : ι, ∑ a : (∀ j, A j), ν.weights a * G.cost i (Function.update a i (sStar i))
        = ∑ a : (∀ j, A j), ν.weights a *
            ∑ i : ι, G.cost i (Function.update a i (sStar i)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
      _ ≤ ∑ a : (∀ j, A j), ν.weights a * (lam * socialCost G sStar + mu * socialCost G a) :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hsmooth a sStar) (ν.weights_nonneg a)
      _ = (∑ a : (∀ j, A j), ν.weights a) * (lam * socialCost G sStar) +
            mu * ∑ a : (∀ j, A j), ν.weights a * socialCost G a := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = lam * socialCost G sStar + mu * expectedSocialCost G ν := by
          rw [ν.total_of_fintype, one_mul, expectedSocialCost_apply]
  have hmain : (1 - mu) * expectedSocialCost G ν ≤
      lam * socialCost G sStar + (Fintype.card ι : ℝ) * ε := by
    linarith
  have hdiv := (le_div_iff₀ h1m).mpr (by linarith :
    expectedSocialCost G ν * (1 - mu) ≤ lam * socialCost G sStar + (Fintype.card ι : ℝ) * ε)
  linarith [show (lam * socialCost G sStar + (Fintype.card ι : ℝ) * ε) / (1 - mu) =
    (lam / (1 - mu)) * socialCost G sStar + ((Fintype.card ι : ℝ) * ε) / (1 - mu) by ring]

/-- **Roughgarden's extension theorem for exact coarse correlated equilibria**: every CCE `ν` of a
`(λ, μ)`-smooth finite cost game with `μ < 1` satisfies
`expectedSocialCost G ν ≤ (λ / (1 - μ)) * socialCost G sStar`. -/
theorem roughgardenSmooth_cce_expectedSocialCost_le {G : FiniteCostGame ι A} {lam mu : ℝ}
    {ν : Convexity.StdSimplex ℝ (∀ j, A j)}
    (hsmooth : IsSmoothCostGame G lam mu) (hmu : mu < 1)
    (hcce : IsCoarseCorrelatedEquilibrium G.toNormalFormGame ν) (sStar : ∀ j, A j) :
    expectedSocialCost G ν ≤ (lam / (1 - mu)) * socialCost G sStar := by
  have h := roughgardenSmooth_epsCce_expectedSocialCost_le hsmooth hmu
    (isEpsCoarseCorrelatedEquilibrium_zero_iff.mpr hcce) sStar
  simpa using h

/-- **Roughgarden's robust Price-of-Anarchy theorem (CCE)**: in any `(λ, μ)`-smooth finite cost
game with `μ < 1`, `0 < optimalSocialCost G`, and nonempty action spaces,
`ccePriceOfAnarchy G ≤ λ / (1 - μ)`. -/
theorem roughgardenSmooth_cce_priceOfAnarchy_le [∀ i, Nonempty (A i)] {G : FiniteCostGame ι A}
    {lam mu : ℝ} (hmu : mu < 1)
    (hsmooth : IsSmoothCostGame G lam mu) (hopt : 0 < optimalSocialCost G) :
    ccePriceOfAnarchy G ≤ lam / (1 - mu) := by
  rw [ccePriceOfAnarchy_def, div_le_iff₀ hopt]
  obtain ⟨sStar, hsStar⟩ := exists_optimalSocialCost_profile G
  obtain ⟨σ₀, hσ₀⟩ := exists_mixedNashEquilibrium G.toNormalFormGame
  have hne :
      (expectedSocialCost G '' {ν | IsCoarseCorrelatedEquilibrium G.toNormalFormGame ν}).Nonempty :=
    ⟨expectedSocialCost G (GameTheory.productStdSimplex σ₀), GameTheory.productStdSimplex σ₀,
      hσ₀.isCorrelatedEquilibrium_productStdSimplex.isCoarseCorrelatedEquilibrium, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨ν, hν, rfl⟩
  rw [← hsStar]
  exact roughgardenSmooth_cce_expectedSocialCost_le hsmooth hmu hν sStar

/-- **Roughgarden's robust Price-of-Anarchy corollary (CE)**: `cePriceOfAnarchy G ≤ λ / (1 - μ)`. -/
theorem roughgardenSmooth_ce_priceOfAnarchy_le [∀ i, Nonempty (A i)] {G : FiniteCostGame ι A}
    {lam mu : ℝ} (hmu : mu < 1)
    (hsmooth : IsSmoothCostGame G lam mu) (hopt : 0 < optimalSocialCost G) :
    cePriceOfAnarchy G ≤ lam / (1 - mu) :=
  (cePriceOfAnarchy_le_ccePriceOfAnarchy G hopt).trans
    (roughgardenSmooth_cce_priceOfAnarchy_le hmu hsmooth hopt)

/-- **Roughgarden's robust Price-of-Anarchy corollary (mixed Nash)**:
`mixedPriceOfAnarchy G ≤ λ / (1 - μ)`. -/
theorem roughgardenSmooth_mixed_priceOfAnarchy_le [∀ i, Nonempty (A i)] {G : FiniteCostGame ι A}
    {lam mu : ℝ} (hmu : mu < 1)
    (hsmooth : IsSmoothCostGame G lam mu) (hopt : 0 < optimalSocialCost G) :
    mixedPriceOfAnarchy G ≤ lam / (1 - mu) :=
  (mixedPriceOfAnarchy_le_cePriceOfAnarchy G hopt).trans
    (roughgardenSmooth_ce_priceOfAnarchy_le hmu hsmooth hopt)

end FiniteActions

/-- **Roughgarden's robust Price-of-Anarchy corollary (pure Nash)**:
`purePriceOfAnarchy G ≤ λ / (1 - μ)`. -/
theorem roughgardenSmooth_pure_priceOfAnarchy_le [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {G : FiniteCostGame ι A} {lam mu : ℝ} (hmu : mu < 1)
    (hsmooth : IsSmoothCostGame G lam mu) (hopt : 0 < optimalSocialCost G) :
    purePriceOfAnarchy G ≤ lam / (1 - mu) := by
  have : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  by_cases hpure : ∃ a : ∀ j, A j, IsPureNashEquilibrium G.toNormalFormGame a
  · exact (purePriceOfAnarchy_le_mixedPriceOfAnarchy G hopt hpure).trans
      (roughgardenSmooth_mixed_priceOfAnarchy_le hmu hsmooth hopt)
  · obtain ⟨sStar, hsStar⟩ := exists_optimalSocialCost_profile G
    have hlam : 0 < lam := by linarith [hsmooth.one_sub_le_lam (hsStar.symm ▸ hopt)]
    have hempty : {a : ∀ j, A j | IsPureNashEquilibrium G.toNormalFormGame a} = ∅ := by
      ext a; simpa using fun ha ↦ hpure ⟨a, ha⟩
    rw [purePriceOfAnarchy_def, hempty, Set.image_empty, Real.sSup_empty, zero_div]
    exact div_nonneg hlam.le (by linarith)

end PriceOfAnarchy

end SmoothCostGames

/-! ### 2. Explicit instantiations: `5/2` affine atomic congestion and `4/3` nonatomic/Pigou -/

section AffineCongestionInstantiation

/-- **Roughgarden's affine integer inequality**: for all `x, y : ℕ`,
`y (x + 1) ≤ (5/3) y^2 + (1/3) x^2`, tight at `(x, y) ∈ {(1, 1), (2, 1)}`. -/
theorem roughgarden_affine_nat_ineq (x y : ℕ) :
    (y : ℝ) * ((x : ℝ) + 1) ≤ (5 / 3 : ℝ) * (y : ℝ) ^ 2 + (1 / 3 : ℝ) * (x : ℝ) ^ 2 := by
  rcases y with _ | _ | y
  · simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add]
    positivity
  · rcases x with _ | _ | x
    · norm_num
    · norm_num
    · push_cast
      nlinarith [sq_nonneg ((x : ℝ))]
  · push_cast
    nlinarith [sq_nonneg ((x : ℝ) - (3 / 2 : ℝ) * ((y : ℝ) + 2))]

variable {ι : Type*} {A : ι → Type*} {E : Type*}

/-- View a `FiniteCongestionGame` as a `FiniteCostGame` with `cost i a = congestionCost G i a`. -/
def FiniteCongestionGame.toCostGame [Fintype ι] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) : FiniteCostGame ι A where
  cost i a := congestionCost G i a

/-- Cost evaluation formula for `FiniteCongestionGame.toCostGame`. -/
@[simp, grind =]
theorem FiniteCongestionGame.toCostGame_cost [Fintype ι] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (i : ι) (a : ∀ j, A j) :
    G.toCostGame.cost i a = congestionCost G i a := by rfl

/-- Converting a congestion game to a cost game and then to a normal-form game recovers
`FiniteCongestionGame.toNormalFormGame`. -/
@[simp]
theorem FiniteCongestionGame.toCostGame_toNormalFormGame [Fintype ι] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) :
    G.toCostGame.toNormalFormGame = G.toNormalFormGame := by
  ext i a
  rw [FiniteCostGame.toNormalFormGame_payoff, FiniteCongestionGame.toCostGame_cost,
    toNormalFormGame_payoff]

private lemma sum_resources_eq_sum_load_mul [Fintype ι] [Fintype E] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (s : ∀ j, A j) (f : E → ℝ) :
    ∑ i : ι, ∑ e ∈ G.resources i (s i), f e =
      ∑ e : E, (congestionLoad G s e : ℝ) * f e := by
  have hinner : ∀ i : ι, ∑ e ∈ G.resources i (s i), f e =
      ∑ e : E, if e ∈ G.resources i (s i) then f e else 0 := fun i ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, congestionLoad_apply]

private lemma congestionLoad_update_le_succ [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (s : ∀ j, A j) (i : ι) (b : A i) (e : E) :
    congestionLoad G (Function.update s i b) e ≤ congestionLoad G s e + 1 := by
  rw [congestionLoad_apply, congestionLoad_apply]
  have hsub : (Finset.univ.filter fun j : ι ↦ e ∈ G.resources j (Function.update s i b j)) ⊆
      insert i (Finset.univ.filter fun j : ι ↦ e ∈ G.resources j (s j)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_cases hji : j = i
    · subst hji; exact Finset.mem_insert_self j _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, by simpa [Function.update_of_ne hji] using hj.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- **Christodoulou–Koutsoupias / Roughgarden `(5/3, 1/3)`-smoothness of affine unweighted
congestion games**: if every resource has affine latency `a e * k + b e` with `0 ≤ a e` and
`0 ≤ b e`, then `G.toCostGame` is `(5/3, 1/3)`-smooth. -/
theorem isSmoothCostGame_affineCongestionGame [Fintype ι] [DecidableEq ι] [Finite E]
    [DecidableEq E] (G : FiniteCongestionGame ι A E) (a b : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e (k : ℕ), G.latency e k = a e * (k : ℝ) + b e) :
    IsSmoothCostGame G.toCostGame (5 / 3) (1 / 3) := by
  have : Fintype E := Fintype.ofFinite E
  rw [isSmoothCostGame_iff]
  intro s sStar
  have hmono : ∀ e {k₁ k₂ : ℕ}, k₁ ≤ k₂ → G.latency e k₁ ≤ G.latency e k₂ := by
    intro e k₁ k₂ hk
    rw [hlat e k₁, hlat e k₂]
    have hcast : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
    nlinarith [ha e]
  have hstep1 :
      ∑ i : ι, G.toCostGame.cost i (Function.update s i (sStar i)) ≤
        ∑ e : E, (congestionLoad G sStar e : ℝ) * G.latency e (congestionLoad G s e + 1) := by
    calc ∑ i : ι, G.toCostGame.cost i (Function.update s i (sStar i))
        = ∑ i : ι, ∑ e ∈ G.resources i (sStar i),
            G.latency e (congestionLoad G (Function.update s i (sStar i)) e) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [FiniteCongestionGame.toCostGame_cost, congestionCost_apply,
            Function.update_self]
      _ ≤ ∑ i : ι, ∑ e ∈ G.resources i (sStar i), G.latency e (congestionLoad G s e + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
          exact hmono e (congestionLoad_update_le_succ G s i (sStar i) e)
      _ = ∑ e : E, (congestionLoad G sStar e : ℝ) * G.latency e (congestionLoad G s e + 1) :=
          sum_resources_eq_sum_load_mul G sStar (fun e ↦ G.latency e (congestionLoad G s e + 1))
  have hsc : ∀ x : ∀ j, A j,
      socialCost G.toCostGame x =
        ∑ e : E, (congestionLoad G x e : ℝ) * G.latency e (congestionLoad G x e) := fun x ↦ by
    simp_rw [socialCost_apply, FiniteCongestionGame.toCostGame_cost, congestionCost_apply]
    exact sum_resources_eq_sum_load_mul G x (fun e ↦ G.latency e (congestionLoad G x e))
  rw [hsc sStar, hsc s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine hstep1.trans (Finset.sum_le_sum fun e _ ↦ ?_)
  set x := congestionLoad G s e
  set y := congestionLoad G sStar e
  rw [hlat e (x + 1), hlat e y, hlat e x]
  push_cast
  have hineq := roughgarden_affine_nat_ineq x y
  have hae := ha e
  have hbe := hb e
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  nlinarith

/-- **Robust Price of Anarchy `5/2` for affine unweighted congestion games (CCE)**. -/
theorem affineCongestionGame_cce_priceOfAnarchy_le_five_halves [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Finite E] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (a b : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e (k : ℕ), G.latency e k = a e * (k : ℝ) + b e)
    (hopt : 0 < optimalSocialCost G.toCostGame) :
    ccePriceOfAnarchy G.toCostGame ≤ 5 / 2 := by
  have h := roughgardenSmooth_cce_priceOfAnarchy_le (lam := 5 / 3) (mu := 1 / 3)
    (by norm_num) (isSmoothCostGame_affineCongestionGame G a b ha hb hlat) hopt
  linarith [show (5 / 3 : ℝ) / (1 - (1 / 3 : ℝ)) = 5 / 2 by norm_num]

/-- **Robust Price of Anarchy `5/2` for affine unweighted congestion games (CE)**. -/
theorem affineCongestionGame_ce_priceOfAnarchy_le_five_halves [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Finite E] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (a b : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e (k : ℕ), G.latency e k = a e * (k : ℝ) + b e)
    (hopt : 0 < optimalSocialCost G.toCostGame) :
    cePriceOfAnarchy G.toCostGame ≤ 5 / 2 :=
  (cePriceOfAnarchy_le_ccePriceOfAnarchy G.toCostGame hopt).trans
    (affineCongestionGame_cce_priceOfAnarchy_le_five_halves G a b ha hb hlat hopt)

/-- **Robust Price of Anarchy `5/2` for affine unweighted congestion games (mixed Nash)**. -/
theorem affineCongestionGame_mixed_priceOfAnarchy_le_five_halves [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Finite E] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (a b : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e (k : ℕ), G.latency e k = a e * (k : ℝ) + b e)
    (hopt : 0 < optimalSocialCost G.toCostGame) :
    mixedPriceOfAnarchy G.toCostGame ≤ 5 / 2 :=
  (mixedPriceOfAnarchy_le_cePriceOfAnarchy G.toCostGame hopt).trans
    (affineCongestionGame_ce_priceOfAnarchy_le_five_halves G a b ha hb hlat hopt)

/-- **Robust Price of Anarchy `5/2` for affine unweighted congestion games (pure Nash)**. -/
theorem affineCongestionGame_pure_priceOfAnarchy_le_five_halves [Fintype ι] [DecidableEq ι]
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] [Finite E] [DecidableEq E]
    (G : FiniteCongestionGame ι A E) (a b : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e (k : ℕ), G.latency e k = a e * (k : ℝ) + b e)
    (hopt : 0 < optimalSocialCost G.toCostGame) :
    purePriceOfAnarchy G.toCostGame ≤ 5 / 2 := by
  have h := roughgardenSmooth_pure_priceOfAnarchy_le (lam := 5 / 3) (mu := 1 / 3)
    (by norm_num) (isSmoothCostGame_affineCongestionGame G a b ha hb hlat) hopt
  linarith [show (5 / 3 : ℝ) / (1 - (1 / 3 : ℝ)) = 5 / 2 by norm_num]

end AffineCongestionInstantiation

section NonatomicRouting

/-- **Pigou's affine real inequality**: `y * x ≤ y^2 + (1/4) * x^2` for all `x, y : ℝ`,
tight along `x = 2 y`. -/
theorem pigou_affine_real_ineq (x y : ℝ) : y * x ≤ y ^ 2 + (1 / 4 : ℝ) * x ^ 2 := by
  nlinarith [sq_nonneg (y - x / 2)]

/-- A finite-edge parallel nonatomic routing game with nonnegative traffic demand and edge latency
functions `latency : E → ℝ → ℝ`. -/
@[ext]
structure NonatomicRoutingGame (E : Type*) where
  /-- Total traffic demand routed across the parallel edges. -/
  demand : ℝ
  /-- Nonnegativity of total traffic demand. -/
  demand_nonneg : 0 ≤ demand
  /-- Latency function `latency e x` on edge `e` under flow volume `x`. -/
  latency : E → ℝ → ℝ

variable {E : Type*} [Fintype E]

/-- Feasibility predicate for a flow vector `f : E → ℝ` in a parallel nonatomic routing game. -/
def IsFeasibleFlow (G : NonatomicRoutingGame E) (f : E → ℝ) : Prop :=
  (∀ e : E, 0 ≤ f e) ∧ ∑ e : E, f e = G.demand

/-- Definitional equality for `IsFeasibleFlow`. -/
theorem isFeasibleFlow_def (G : NonatomicRoutingGame E) (f : E → ℝ) :
    IsFeasibleFlow G f = ((∀ e : E, 0 ≤ f e) ∧ ∑ e : E, f e = G.demand) := by rfl

/-- Logical characterization of `IsFeasibleFlow`. -/
@[simp, grind =]
theorem isFeasibleFlow_iff {G : NonatomicRoutingGame E} {f : E → ℝ} :
    IsFeasibleFlow G f ↔ (∀ e : E, 0 ≤ f e) ∧ ∑ e : E, f e = G.demand := by rfl

/-- Total latency social cost `∑ e, f e * G.latency e (f e)` of a flow `f`. -/
def nonatomicSocialCost (G : NonatomicRoutingGame E) (f : E → ℝ) : ℝ :=
  ∑ e : E, f e * G.latency e (f e)

/-- Definitional equality for `nonatomicSocialCost`. -/
theorem nonatomicSocialCost_def (G : NonatomicRoutingGame E) (f : E → ℝ) :
    nonatomicSocialCost G f = ∑ e : E, f e * G.latency e (f e) := by rfl

/-- Pointwise evaluation formula for `nonatomicSocialCost`. -/
@[simp, grind =]
theorem nonatomicSocialCost_apply (G : NonatomicRoutingGame E) (f : E → ℝ) :
    nonatomicSocialCost G f = ∑ e : E, f e * G.latency e (f e) := by rfl

/-- Wardrop equilibrium predicate for parallel nonatomic routing: `f` is feasible and every edge
carrying positive flow has latency at most that of every other edge. -/
def IsWardropEquilibrium (G : NonatomicRoutingGame E) (f : E → ℝ) : Prop :=
  IsFeasibleFlow G f ∧ ∀ e₁ e₂ : E, 0 < f e₁ → G.latency e₁ (f e₁) ≤ G.latency e₂ (f e₂)

/-- Definitional equality for `IsWardropEquilibrium`. -/
theorem isWardropEquilibrium_def (G : NonatomicRoutingGame E) (f : E → ℝ) :
    IsWardropEquilibrium G f =
      (IsFeasibleFlow G f ∧ ∀ e₁ e₂ : E, 0 < f e₁ → G.latency e₁ (f e₁) ≤ G.latency e₂ (f e₂)) :=
  by rfl

/-- Logical characterization of `IsWardropEquilibrium`. -/
@[simp, grind =]
theorem isWardropEquilibrium_iff {G : NonatomicRoutingGame E} {f : E → ℝ} :
    IsWardropEquilibrium G f ↔
      IsFeasibleFlow G f ∧ ∀ e₁ e₂ : E, 0 < f e₁ → G.latency e₁ (f e₁) ≤ G.latency e₂ (f e₂) :=
  by rfl

/-- **Wardrop variational inequality**: at any Wardrop equilibrium `f`,
`∑ e, f e * latency e (f e) ≤ ∑ e, fStar e * latency e (f e)` for every feasible flow `fStar`. -/
theorem wardrop_variational_ineq {G : NonatomicRoutingGame E} {f fStar : E → ℝ}
    (hf : IsWardropEquilibrium G f) (hfStar : IsFeasibleFlow G fStar) :
    nonatomicSocialCost G f ≤ ∑ e : E, fStar e * G.latency e (f e) := by
  rcases hf with ⟨⟨hf_nn, hf_sum⟩, hward⟩
  rcases hfStar with ⟨hfStar_nn, hfStar_sum⟩
  by_cases hdem : G.demand = 0
  · have hf0 : ∀ e : E, f e = 0 := fun e ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hf_nn e').mp (hf_sum.trans hdem) e
        (Finset.mem_univ e)
    have hfStar0 : ∀ e : E, fStar e = 0 := fun e ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hfStar_nn e').mp (hfStar_sum.trans hdem) e
        (Finset.mem_univ e)
    simp [nonatomicSocialCost_apply, hf0, hfStar0]
  · have hdem_pos : 0 < G.demand := lt_of_le_of_ne G.demand_nonneg (Ne.symm hdem)
    have hex : ∃ e₀ : E, 0 < f e₀ := by
      by_contra hall; push Not at hall
      have hle0 : ∑ e : E, f e ≤ 0 := Finset.sum_nonpos fun e _ ↦ hall e
      linarith
    rcases hex with ⟨e₀, he₀⟩
    set L : ℝ := G.latency e₀ (f e₀)
    have hlhs : nonatomicSocialCost G f = G.demand * L := by
      rw [nonatomicSocialCost_apply, ← hf_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hfe : f e = 0
      · simp [hfe]
      · have hpos : 0 < f e := lt_of_le_of_ne (hf_nn e) (Ne.symm hfe)
        have hle1 : G.latency e (f e) ≤ L := hward e e₀ hpos
        have hle2 : L ≤ G.latency e (f e) := hward e₀ e he₀
        rw [le_antisymm hle1 hle2]
    rw [hlhs, ← hfStar_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hward e₀ e he₀) (hfStar_nn e)

/-- **Roughgarden–Tardos `4/3` Price-of-Anarchy theorem for affine nonatomic routing**: any Wardrop
equilibrium `f` in a parallel nonatomic routing game with affine nonnegative latencies has social
cost at most `4/3` times that of any feasible flow `fStar`. -/
theorem nonatomicRouting_affine_poa_le_four_thirds {G : NonatomicRoutingGame E} {f fStar : E → ℝ}
    (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e x, G.latency e x = a e * x + b e)
    (hf : IsWardropEquilibrium G f) (hfStar : IsFeasibleFlow G fStar) :
    nonatomicSocialCost G f ≤ (4 / 3 : ℝ) * nonatomicSocialCost G fStar := by
  have hvi := wardrop_variational_ineq hf hfStar
  have hbound : ∑ e : E, fStar e * G.latency e (f e) ≤
      nonatomicSocialCost G fStar + (1 / 4 : ℝ) * nonatomicSocialCost G f := by
    rw [nonatomicSocialCost_apply, nonatomicSocialCost_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [hlat e (f e), hlat e (fStar e)]
    have hineq := pigou_affine_real_ineq (f e) (fStar e)
    have hae := ha e
    have hbe := hb e
    have hfe := hf.1.1 e
    nlinarith
  linarith

/-- **Pigou's two-edge network**: unit demand `1` routed across edge `0` with latency `x` and edge
`1` with constant latency `1`. -/
def pigouNetwork : NonatomicRoutingGame (Fin 2) where
  demand := 1
  demand_nonneg := by norm_num
  latency e x := if e = 0 then x else 1

/-- The flow `![1, 0]` is a Wardrop equilibrium of `pigouNetwork`. -/
theorem isWardropEquilibrium_pigouNetwork : IsWardropEquilibrium pigouNetwork ![1, 0] := by
  rw [isWardropEquilibrium_iff, isFeasibleFlow_iff]
  refine ⟨⟨fun e ↦ by fin_cases e <;> norm_num, ?_⟩, fun e₁ e₂ he₁ ↦ ?_⟩
  · simp [Fin.sum_univ_two, pigouNetwork]
  · fin_cases e₁ <;> fin_cases e₂ <;> simp [pigouNetwork] at he₁ ⊢

/-- The Wardrop equilibrium `![1, 0]` in `pigouNetwork` has social cost `1`. -/
theorem nonatomicSocialCost_pigouNetwork_eq : nonatomicSocialCost pigouNetwork ![1, 0] = 1 := by
  simp [nonatomicSocialCost_apply, Fin.sum_univ_two, pigouNetwork]

/-- The split flow `![1/2, 1/2]` is feasible in `pigouNetwork`. -/
theorem isFeasibleFlow_pigouNetwork_opt : IsFeasibleFlow pigouNetwork ![1 / 2, 1 / 2] := by
  rw [isFeasibleFlow_iff]
  refine ⟨fun e ↦ by fin_cases e <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    pigouNetwork]
  norm_num

/-- The split flow `![1/2, 1/2]` in `pigouNetwork` has social cost `3/4`. -/
theorem nonatomicSocialCost_pigouNetwork_opt :
    nonatomicSocialCost pigouNetwork ![1 / 2, 1 / 2] = 3 / 4 := by
  simp only [nonatomicSocialCost_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, pigouNetwork, ↓reduceIte, Fin.isValue,
    one_ne_zero, mul_one]
  norm_num

/-- Every feasible flow in `pigouNetwork` has social cost at least `3/4`, so `![1/2, 1/2]` is
globally optimal. -/
theorem pigouNetwork_opt_le {f : Fin 2 → ℝ} (hf : IsFeasibleFlow pigouNetwork f) :
    3 / 4 ≤ nonatomicSocialCost pigouNetwork f := by
  have hsum : f 0 + f 1 = 1 := by simpa [Fin.sum_univ_two, pigouNetwork] using hf.2
  have hcost : nonatomicSocialCost pigouNetwork f = f 0 * f 0 + f 1 := by
    simp [nonatomicSocialCost_apply, Fin.sum_univ_two, pigouNetwork]
  rw [hcost]
  nlinarith [sq_nonneg (f 0 - 1 / 2)]

/-- **Tightness of the `4/3` bound**: Pigou's network attains exact ratio
`nonatomicSocialCost pigouNetwork ![1, 0] / nonatomicSocialCost pigouNetwork ![1/2, 1/2] = 4/3`. -/
theorem pigouNetwork_poa_ratio_eq_four_thirds :
    nonatomicSocialCost pigouNetwork ![1, 0] / nonatomicSocialCost pigouNetwork ![1 / 2, 1 / 2] =
      4 / 3 := by
  rw [nonatomicSocialCost_pigouNetwork_eq, nonatomicSocialCost_pigouNetwork_opt]
  norm_num

end NonatomicRouting

/-! ### 3. Cooperative TU games, Shapley value, Harsanyi dividends, and Bondareva–Shapley -/

section CooperativeTUGames

/-- A grounded finite transferable-utility (TU) cooperative game `(ι, v)` consisting of a
characteristic function `val : Finset ι → ℝ` with `val ∅ = 0`. -/
@[ext]
structure CooperativeTUGame (ι : Type*) where
  /-- Coalitional worth `val S` of coalition `S : Finset ι`. -/
  val : Finset ι → ℝ
  /-- Groundedness: the empty coalition has worth zero. -/
  val_empty : val ∅ = 0

variable {ι : Type*}

/-- Every `CooperativeTUGame` satisfies `CooperativeGame.IsGrounded v.val`. -/
theorem CooperativeTUGame.isGrounded (v : CooperativeTUGame ι) :
    CooperativeGame.IsGrounded v.val :=
  CooperativeGame.isGrounded_iff.mpr v.val_empty

/-- Zero TU game assigning worth `0` to every coalition. -/
instance instZeroCooperativeTUGame : Zero (CooperativeTUGame ι) where
  zero := ⟨0, rfl⟩

/-- Pointwise sum of two TU games. -/
instance instAddCooperativeTUGame : Add (CooperativeTUGame ι) where
  add u w := ⟨u.val + w.val, by simp [u.val_empty, w.val_empty]⟩

/-- Scalar multiplication of a TU game by a real scalar. -/
instance instSMulRealCooperativeTUGame : SMul ℝ (CooperativeTUGame ι) where
  smul c v := ⟨c • v.val, by simp [v.val_empty]⟩

/-- Characteristic function of the zero TU game. -/
@[simp, grind =]
theorem CooperativeTUGame.zero_val (S : Finset ι) : (0 : CooperativeTUGame ι).val S = 0 := by rfl

/-- Characteristic function of the sum of two TU games. -/
@[simp, grind =]
theorem CooperativeTUGame.add_val (u w : CooperativeTUGame ι) (S : Finset ι) :
    (u + w).val S = u.val S + w.val S := by rfl

/-- Characteristic function of a scalar multiple of a TU game. -/
@[simp, grind =]
theorem CooperativeTUGame.smul_val (c : ℝ) (v : CooperativeTUGame ι) (S : Finset ι) :
    (c • v).val S = c * v.val S := by rfl

private lemma CooperativeTUGame.zero_val_eq : (0 : CooperativeTUGame ι).val = 0 := rfl

private lemma CooperativeTUGame.add_val_eq (u w : CooperativeTUGame ι) :
    (u + w).val = u.val + w.val := rfl

private lemma CooperativeTUGame.smul_val_eq (c : ℝ) (v : CooperativeTUGame ι) :
    (c • v).val = c • v.val := rfl

/-- Unanimity TU game on a nonempty coalition `T : Finset ι`. -/
noncomputable def unanimityTUGame {T : Finset ι} (hT : T.Nonempty) : CooperativeTUGame ι where
  val := CooperativeGame.unanimityGame T
  val_empty := CooperativeGame.isGrounded_iff.mp (CooperativeGame.isGrounded_unanimityGame hT)

/-- Definitional evaluation of `unanimityTUGame`. -/
@[simp, grind =]
theorem unanimityTUGame_val {T : Finset ι} (hT : T.Nonempty) (S : Finset ι) :
    (unanimityTUGame hT).val S = CooperativeGame.unanimityGame T S := by rfl

/-- `unanimityTUGame hT` assigns worth `1` whenever `T ⊆ S`. -/
theorem unanimityTUGame_val_of_subset {T S : Finset ι} (hT : T.Nonempty) (h : T ⊆ S) :
    (unanimityTUGame hT).val S = 1 :=
  CooperativeGame.unanimityGame_of_subset h

/-- `unanimityTUGame hT` assigns worth `0` whenever `¬ T ⊆ S`. -/
theorem unanimityTUGame_val_of_not_subset {T S : Finset ι} (hT : T.Nonempty) (h : ¬ T ⊆ S) :
    (unanimityTUGame hT).val S = 0 :=
  CooperativeGame.unanimityGame_of_not_subset h

/-- Harsanyi dividend (Möbius transform) of a `CooperativeTUGame`. -/
def harsanyiDividend (v : CooperativeTUGame ι) (T : Finset ι) : ℝ :=
  CooperativeGame.harsanyiDividend v.val T

/-- Definitional equality for `harsanyiDividend`. -/
theorem harsanyiDividend_def (v : CooperativeTUGame ι) (T : Finset ι) :
    harsanyiDividend v T = CooperativeGame.harsanyiDividend v.val T := by rfl

/-- Pointwise evaluation formula for `harsanyiDividend`. -/
@[simp, grind =]
theorem harsanyiDividend_apply (v : CooperativeTUGame ι) (T : Finset ι) :
    harsanyiDividend v T = CooperativeGame.harsanyiDividend v.val T := by rfl

/-- The Harsanyi dividend of the empty coalition vanishes for every grounded TU game. -/
theorem harsanyiDividend_empty (v : CooperativeTUGame ι) : harsanyiDividend v ∅ = 0 := by
  rw [harsanyiDividend_apply, CooperativeGame.harsanyiDividend_empty, v.val_empty]

/-- Harsanyi unanimity basis expansion of a grounded TU game. -/
theorem val_eq_sum_harsanyiDividend [Fintype ι] (v : CooperativeTUGame ι) (S : Finset ι) :
    v.val S = ∑ T : Finset ι, harsanyiDividend v T * CooperativeGame.unanimityGame T S :=
  CooperativeGame.eq_sum_harsanyiDividend_unanimityGame v.val S

section Shapley

variable [Fintype ι] [DecidableEq ι]

/-- **Shapley value** of a grounded TU cooperative game `v : CooperativeTUGame ι`. -/
noncomputable def shapleyValue (v : CooperativeTUGame ι) (i : ι) : ℝ :=
  CooperativeGame.shapleyValue v.val i

/-- Definitional equality for `shapleyValue`. -/
theorem shapleyValue_def (v : CooperativeTUGame ι) (i : ι) :
    shapleyValue v i = CooperativeGame.shapleyValue v.val i := by rfl

/-- Pointwise evaluation formula for `shapleyValue`. -/
@[simp, grind =]
theorem shapleyValue_apply (v : CooperativeTUGame ι) (i : ι) :
    shapleyValue v i = CooperativeGame.shapleyValue v.val i := by rfl

/-- Average marginal-vector characterization of `shapleyValue`. -/
theorem shapleyValue_eq_avg_marginalVector (v : CooperativeTUGame ι) (i : ι) :
    shapleyValue v i =
      (1 / ((Fintype.card ι).factorial : ℝ)) *
        ∑ σ : Fin (Fintype.card ι) ≃ ι, CooperativeGame.marginalVector v.val σ i :=
  CooperativeGame.shapleyValue_eq_avg_marginalVector v.val i

/-- Efficiency of the Shapley value: `∑ i, shapleyValue v i = v.val Finset.univ`. -/
theorem sum_shapleyValue (v : CooperativeTUGame ι) :
    ∑ i : ι, shapleyValue v i = v.val Finset.univ := by
  simpa only [shapleyValue_apply, v.val_empty, sub_zero] using
    CooperativeGame.sum_shapleyValue_eq v.val

/-- Symmetry (equal treatment of symmetric players) of the Shapley value. -/
theorem shapleyValue_eq_of_symmetric {v : CooperativeTUGame ι} {i j : ι}
    (hsym : ∀ S : Finset ι, i ∉ S → j ∉ S → v.val (insert i S) = v.val (insert j S)) :
    shapleyValue v i = shapleyValue v j :=
  CooperativeGame.shapleyValue_eq_of_symmetric hsym

/-- Null-player property of the Shapley value. -/
theorem shapleyValue_eq_zero_of_nullPlayer {v : CooperativeTUGame ι} {i : ι}
    (hnull : ∀ S : Finset ι, i ∉ S → v.val (insert i S) = v.val S) :
    shapleyValue v i = 0 :=
  CooperativeGame.shapleyValue_eq_zero_of_nullPlayer hnull

/-- Shapley value of the zero TU game is identically zero. -/
theorem shapleyValue_zero : shapleyValue (0 : CooperativeTUGame ι) = 0 := by
  ext i
  rw [shapleyValue_apply, CooperativeTUGame.zero_val_eq, CooperativeGame.shapleyValue_zero]

/-- Additivity of the Shapley value on `CooperativeTUGame ι`. -/
theorem shapleyValue_add (u w : CooperativeTUGame ι) :
    shapleyValue (u + w) = shapleyValue u + shapleyValue w := by
  ext i
  change CooperativeGame.shapleyValue (u + w).val i =
    CooperativeGame.shapleyValue u.val i + CooperativeGame.shapleyValue w.val i
  rw [CooperativeTUGame.add_val_eq, CooperativeGame.shapleyValue_add, Pi.add_apply]

/-- Scalar homogeneity of the Shapley value on `CooperativeTUGame ι`. -/
theorem shapleyValue_smul (c : ℝ) (v : CooperativeTUGame ι) :
    shapleyValue (c • v) = c • shapleyValue v := by
  ext i
  change CooperativeGame.shapleyValue (c • v).val i = c * CooperativeGame.shapleyValue v.val i
  rw [CooperativeTUGame.smul_val_eq, CooperativeGame.shapleyValue_smul, Pi.smul_apply, smul_eq_mul]

/-- **Harsanyi dividend formula for the Shapley value**: each player receives an equal share
`harsanyiDividend v T / |T|` of every coalition `T` containing that player. -/
theorem shapleyValue_eq_sum_harsanyiDividend (v : CooperativeTUGame ι) (i : ι) :
    shapleyValue v i =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ i ∈ T),
        harsanyiDividend v T / (T.card : ℝ) := by
  have hexp := CooperativeGame.eq_sum_nonempty_harsanyiDividend_unanimityGame v.isGrounded
  calc shapleyValue v i
      = CooperativeGame.shapleyValue
          (∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.Nonempty),
            CooperativeGame.harsanyiDividend v.val T • CooperativeGame.unanimityGame T) i := by
        rw [shapleyValue_apply, ← hexp]
    _ = ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.Nonempty),
          CooperativeGame.shapleyValue
            (CooperativeGame.harsanyiDividend v.val T • CooperativeGame.unanimityGame T) i := by
        rw [CooperativeGame.shapleyValue_sum, Finset.sum_apply]
    _ = ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.Nonempty),
          if i ∈ T then harsanyiDividend v T / (T.card : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [Finset.mem_filter] at hT
        rw [CooperativeGame.shapleyValue_smul_unanimityGame _ hT.2 i, harsanyiDividend_apply]
    _ = ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ i ∈ T),
          harsanyiDividend v T / (T.card : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun hi ↦ ⟨⟨i, hi⟩, hi⟩⟩

/-- **Shapley's Axiomatic Uniqueness Theorem**: any value operator
`Φ : CooperativeTUGame ι → (ι → ℝ)` satisfying efficiency, symmetry, the null-player property,
and additivity coincides with `shapleyValue`. -/
theorem shapleyValue_unique_of_axioms (Φ : CooperativeTUGame ι → (ι → ℝ))
    (heff : ∀ v : CooperativeTUGame ι, ∑ i : ι, Φ v i = v.val Finset.univ)
    (hsym : ∀ (v : CooperativeTUGame ι) (i j : ι),
      (∀ S : Finset ι, i ∉ S → j ∉ S → v.val (insert i S) = v.val (insert j S)) →
        Φ v i = Φ v j)
    (hnull : ∀ (v : CooperativeTUGame ι) (i : ι),
      (∀ S : Finset ι, i ∉ S → v.val (insert i S) = v.val S) → Φ v i = 0)
    (hadd : ∀ u w : CooperativeTUGame ι, Φ (u + w) = Φ u + Φ w) :
    ∀ v : CooperativeTUGame ι, Φ v = shapleyValue v := by
  classical
  intro v
  let Ψ : (Finset ι → ℝ) → (ι → ℝ) := fun w ↦
    if hw : CooperativeGame.IsGrounded w then Φ ⟨w, CooperativeGame.isGrounded_iff.mp hw⟩ else 0
  have hΨ : ∀ w (hw : CooperativeGame.IsGrounded w),
      Ψ w = Φ ⟨w, CooperativeGame.isGrounded_iff.mp hw⟩ := by
    intro w hw
    dsimp only [Ψ]
    split_ifs
    rfl
  have hEq : Ψ v.val = CooperativeGame.shapleyValue v.val := by
    refine CooperativeGame.eq_shapleyValue_of_axioms Ψ ?_ ?_ ?_ ?_ v.isGrounded
    · intro w hw
      rw [CooperativeGame.isEfficient_iff, hΨ w hw]
      exact heff ⟨w, CooperativeGame.isGrounded_iff.mp hw⟩
    · intro w hw a b hab
      rw [hΨ w hw]
      exact hsym ⟨w, CooperativeGame.isGrounded_iff.mp hw⟩ a b hab
    · intro w hw a ha
      rw [hΨ w hw]
      exact hnull ⟨w, CooperativeGame.isGrounded_iff.mp hw⟩ a ha
    · intro u w hu hw
      have huw : CooperativeGame.IsGrounded (u + w) := hu.add hw
      rw [hΨ (u + w) huw, hΨ u hu, hΨ w hw]
      exact hadd ⟨u, CooperativeGame.isGrounded_iff.mp hu⟩
        ⟨w, CooperativeGame.isGrounded_iff.mp hw⟩
  ext i
  rw [shapleyValue_apply, ← hEq, hΨ v.val v.isGrounded]

/-- **Existential-uniqueness form of Shapley's Theorem** on `CooperativeTUGame ι`. -/
theorem existsUnique_shapleyValue_of_axioms :
    ∃! Φ : CooperativeTUGame ι → (ι → ℝ),
      (∀ v : CooperativeTUGame ι, ∑ i : ι, Φ v i = v.val Finset.univ) ∧
      (∀ (v : CooperativeTUGame ι) (i j : ι),
        (∀ S : Finset ι, i ∉ S → j ∉ S → v.val (insert i S) = v.val (insert j S)) →
          Φ v i = Φ v j) ∧
      (∀ (v : CooperativeTUGame ι) (i : ι),
        (∀ S : Finset ι, i ∉ S → v.val (insert i S) = v.val S) → Φ v i = 0) ∧
      (∀ u w : CooperativeTUGame ι, Φ (u + w) = Φ u + Φ w) := by
  refine ⟨shapleyValue, ⟨sum_shapleyValue, fun _ _ _ h ↦ shapleyValue_eq_of_symmetric h,
    fun _ _ h ↦ shapleyValue_eq_zero_of_nullPlayer h, shapleyValue_add⟩, ?_⟩
  rintro Φ ⟨heff, hsym, hnull, hadd⟩
  exact funext (shapleyValue_unique_of_axioms Φ heff hsym hnull hadd)

end Shapley

section CoreAndBondarevaShapley

/-- **Gillies' core** of a grounded TU cooperative game `v : CooperativeTUGame ι`. -/
def core [Fintype ι] (v : CooperativeTUGame ι) : Set (ι → ℝ) :=
  CooperativeGame.coreSet v.val

/-- Definitional equality for `core`. -/
theorem core_def [Fintype ι] (v : CooperativeTUGame ι) :
    core v = CooperativeGame.coreSet v.val := by rfl

/-- Membership characterization of `core v` via efficiency and all-coalition rationality. -/
@[simp, grind =]
theorem mem_core_iff [Fintype ι] {v : CooperativeTUGame ι} {x : ι → ℝ} :
    x ∈ core v ↔ (∑ i : ι, x i = v.val Finset.univ) ∧ ∀ S : Finset ι, v.val S ≤ ∑ i ∈ S, x i :=
  CooperativeGame.mem_coreSet_iff_forall_finset

/-- Convexity of the core `core v`. -/
theorem convex_core [Fintype ι] (v : CooperativeTUGame ι) : Convex ℝ (core v) :=
  CooperativeGame.convex_coreSet v.val

/-- Closedness of the core `core v`. -/
theorem isClosed_core [Fintype ι] (v : CooperativeTUGame ι) : IsClosed (core v) :=
  CooperativeGame.isClosed_coreSet v.val

/-- Compactness of the core `core v`. -/
theorem isCompact_core [Fintype ι] (v : CooperativeTUGame ι) : IsCompact (core v) :=
  CooperativeGame.isCompact_coreSet v.val

/-- Convexity (Shapley supermodularity) predicate for a grounded TU game `v`. -/
def IsConvexTUGame [DecidableEq ι] (v : CooperativeTUGame ι) : Prop :=
  CooperativeGame.IsSupermodularGame v.val

/-- Definitional equality for `IsConvexTUGame`. -/
theorem isConvexTUGame_def [DecidableEq ι] (v : CooperativeTUGame ι) :
    IsConvexTUGame v = CooperativeGame.IsSupermodularGame v.val := by rfl

/-- Logical characterization of `IsConvexTUGame`. -/
@[simp, grind =]
theorem isConvexTUGame_iff [DecidableEq ι] {v : CooperativeTUGame ι} :
    IsConvexTUGame v ↔ ∀ S T : Finset ι, v.val S + v.val T ≤ v.val (S ∪ T) + v.val (S ∩ T) :=
  CooperativeGame.isSupermodularGame_iff

/-- **Shapley's Core-Inclusion Theorem for Convex TU Games**: for every convex (supermodular) TU
game `v`, `shapleyValue v ∈ core v`. -/
theorem shapleyValue_mem_core_of_isConvexTUGame [Fintype ι] [DecidableEq ι]
    {v : CooperativeTUGame ι} (hconv : IsConvexTUGame v) :
    shapleyValue v ∈ core v :=
  CooperativeGame.shapleyValue_mem_coreSet_of_isSupermodularGame v.isGrounded hconv

/-- A weight vector `δ : Finset ι → ℝ` is a *balanced system of weights* if `δ S ≥ 0` for every
coalition `S` and `∑ S with i ∈ S, δ S = 1` for every player `i`. -/
def IsBalancedWeights [Fintype ι] [DecidableEq ι] (δ : Finset ι → ℝ) : Prop :=
  (∀ S : Finset ι, 0 ≤ δ S) ∧ ∀ i : ι, ∑ S : Finset ι with i ∈ S, δ S = 1

/-- Definitional equality for `IsBalancedWeights`. -/
theorem isBalancedWeights_def [Fintype ι] [DecidableEq ι] (δ : Finset ι → ℝ) :
    IsBalancedWeights δ =
      ((∀ S : Finset ι, 0 ≤ δ S) ∧ ∀ i : ι, ∑ S : Finset ι with i ∈ S, δ S = 1) := by rfl

/-- Logical characterization of `IsBalancedWeights`. -/
@[simp, grind =]
theorem isBalancedWeights_iff [Fintype ι] [DecidableEq ι] {δ : Finset ι → ℝ} :
    IsBalancedWeights δ ↔
      (∀ S : Finset ι, 0 ≤ δ S) ∧ ∀ i : ι, ∑ S : Finset ι with i ∈ S, δ S = 1 := by rfl

/-- A grounded TU cooperative game `v` is *balanced* if every balanced weight system `δ` satisfies
`∑ S, δ S * v.val S ≤ v.val Finset.univ`. -/
def IsBalanced [Fintype ι] [DecidableEq ι] (v : CooperativeTUGame ι) : Prop :=
  ∀ δ : Finset ι → ℝ, IsBalancedWeights δ → ∑ S : Finset ι, δ S * v.val S ≤ v.val Finset.univ

/-- Definitional equality for `IsBalanced`. -/
theorem isBalanced_def [Fintype ι] [DecidableEq ι] (v : CooperativeTUGame ι) :
    IsBalanced v =
      (∀ δ : Finset ι → ℝ, IsBalancedWeights δ →
        ∑ S : Finset ι, δ S * v.val S ≤ v.val Finset.univ) := by rfl

/-- Logical characterization of `IsBalanced`. -/
@[simp, grind =]
theorem isBalanced_iff [Fintype ι] [DecidableEq ι] {v : CooperativeTUGame ι} :
    IsBalanced v ↔
      ∀ δ : Finset ι → ℝ, IsBalancedWeights δ →
        ∑ S : Finset ι, δ S * v.val S ≤ v.val Finset.univ := by rfl

open scoped Matrix in
/-- **Bondareva–Shapley Theorem**: the core of a grounded finite TU cooperative game `v` is
nonempty if and only if `v` is balanced. -/
theorem bondarevaShapley_coreNonempty_iff_balanced [Fintype ι] [DecidableEq ι]
    (v : CooperativeTUGame ι) :
    (core v).Nonempty ↔ IsBalanced v := by
  constructor
  · rintro ⟨x, hx⟩ δ ⟨hδ_nn, hδ_bal⟩
    rw [mem_core_iff] at hx
    rcases hx with ⟨heff, hcoal⟩
    calc ∑ S : Finset ι, δ S * v.val S
        ≤ ∑ S : Finset ι, δ S * ∑ i ∈ S, x i :=
          Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hcoal S) (hδ_nn S)
      _ = ∑ S : Finset ι, ∑ i : ι, if i ∈ S then δ S * x i else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i; simp
      _ = ∑ i : ι, ∑ S : Finset ι, if i ∈ S then δ S * x i else 0 := Finset.sum_comm
      _ = ∑ i : ι, (∑ S : Finset ι with i ∈ S, δ S) * x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_mul]
      _ = ∑ i : ι, x i := by simp only [hδ_bal, one_mul]
      _ = v.val Finset.univ := heff
  · intro hbal
    let D : Matrix (Option (Finset ι)) ι ℝ := Matrix.of fun r i ↦
      match r with
      | none => 1
      | some S => if i ∈ S then -1 else 0
    let d : Option (Finset ι) → ℝ := fun r ↦
      match r with
      | none => v.val Finset.univ
      | some S => -v.val S
    have hfeas : (core v).Nonempty ↔ ∃ x : ι → ℝ, D *ᵥ x ≤ d := by
      constructor
      · rintro ⟨x, hx⟩
        rw [mem_core_iff] at hx
        refine ⟨x, fun r ↦ ?_⟩
        cases r with
        | none =>
          simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, hx.1, le_rfl]
        | some S =>
          simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
            zero_mul, ← Finset.sum_filter, Finset.sum_neg_distrib]
          have hS : Finset.univ.filter (fun i : ι ↦ i ∈ S) = S := by ext i; simp
          rw [hS, neg_le_neg_iff]
          exact hx.2 S
      · rintro ⟨x, hx⟩
        refine ⟨x, mem_core_iff.mpr ?_⟩
        have htop : ∑ i : ι, x i ≤ v.val Finset.univ := by
          simpa [D, d, Matrix.mulVec, dotProduct] using hx none
        have hcoal : ∀ S : Finset ι, v.val S ≤ ∑ i ∈ S, x i := by
          intro S
          have hS' := hx (some S)
          simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
            zero_mul, ← Finset.sum_filter, Finset.sum_neg_distrib] at hS'
          have hS : Finset.univ.filter (fun i : ι ↦ i ∈ S) = S := by ext i; simp
          rw [hS, neg_le_neg_iff] at hS'
          exact hS'
        exact ⟨le_antisymm htop (by simpa using hcoal Finset.univ), hcoal⟩
    rw [hfeas, Matrix.exists_mulVec_le_iff_not_exists_dual]
    rintro ⟨w, hw_nn, hDw, hwd⟩
    have hbal_eq : ∀ i : ι, ∑ S : Finset ι with i ∈ S, w (some S) = w none := by
      intro i
      have hi : (Dᵀ *ᵥ w) i = 0 := congr_fun hDw i
      rw [Matrix.mulVec, dotProduct, Fintype.sum_option] at hi
      simp only [D, Matrix.transpose_apply, Matrix.of_apply, one_mul, ite_mul, neg_mul, zero_mul,
        ← Finset.sum_filter, Finset.sum_neg_distrib] at hi
      linarith
    have hlt : w none * v.val Finset.univ < ∑ S : Finset ι, w (some S) * v.val S := by
      rw [dotProduct, Fintype.sum_option] at hwd
      simp only [d, mul_neg, Finset.sum_neg_distrib] at hwd
      linarith
    rcases eq_or_lt_of_le (hw_nn none) with hw0 | hw_pos
    · have hw0' : w none = 0 := hw0.symm
      have hzero : ∀ S : Finset ι, w (some S) * v.val S = 0 := by
        intro S
        by_cases hS : S = ∅
        · subst hS; rw [v.val_empty, mul_zero]
        · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
          have hsum0 : ∑ T : Finset ι with i ∈ T, w (some T) = 0 := by
            rw [hbal_eq i, hw0']
          have hwS : w (some S) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun T _ ↦ hw_nn (some T)).mp hsum0 S
              (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩)
          rw [hwS, zero_mul]
      simp only [hw0', zero_mul, hzero, Finset.sum_const_zero, lt_self_iff_false] at hlt
    · let δ : Finset ι → ℝ := fun S ↦ w (some S) / w none
      have hδ : IsBalancedWeights δ := by
        refine ⟨fun S ↦ div_nonneg (hw_nn (some S)) hw_pos.le, fun i ↦ ?_⟩
        simp only [δ, ← Finset.sum_div, hbal_eq i, div_self hw_pos.ne']
      have hle := hbal δ hδ
      have hmul : ∑ S : Finset ι, w (some S) * v.val S ≤ w none * v.val Finset.univ := by
        have h1 : (∑ S : Finset ι, w (some S) * v.val S) / w none ≤ v.val Finset.univ := by
          simpa only [δ, div_mul_eq_mul_div, ← Finset.sum_div] using hle
        exact (div_le_iff₀ hw_pos).mp h1 |>.trans_eq (mul_comm _ _)
      linarith

end CoreAndBondarevaShapley

end CooperativeTUGames

/-! ### 4. Concrete non-vacuity and separation witnesses -/

section Witnesses

/-- Symmetric two-player, two-link unweighted congestion game with linear latency `k ↦ k`. -/
def twoLinkAffineCongestionGame : FiniteCongestionGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2) where
  resources _ a := {a}
  latency _ k := (k : ℝ)

/-- Resource evaluation of `twoLinkAffineCongestionGame`. -/
@[simp, grind =]
theorem twoLinkAffineCongestionGame_resources (i a : Fin 2) :
    twoLinkAffineCongestionGame.resources i a = {a} := by rfl

/-- Latency evaluation of `twoLinkAffineCongestionGame`. -/
@[simp, grind =]
theorem twoLinkAffineCongestionGame_latency (e : Fin 2) (k : ℕ) :
    twoLinkAffineCongestionGame.latency e k = (k : ℝ) := by rfl

/-- `twoLinkAffineCongestionGame` (linear latencies `k ↦ k`) is `(5/3, 1/3)`-smooth. -/
theorem isSmoothCostGame_twoLinkAffineCongestionGame :
    IsSmoothCostGame twoLinkAffineCongestionGame.toCostGame (5 / 3) (1 / 3) :=
  isSmoothCostGame_affineCongestionGame twoLinkAffineCongestionGame (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) fun _ k ↦ by simp

/-- The optimal social cost of `twoLinkAffineCongestionGame` equals `2`. -/
theorem optimalSocialCost_twoLinkAffineCongestionGame :
    optimalSocialCost twoLinkAffineCongestionGame.toCostGame = 2 := by
  have hge : ∀ a : Fin 2 → Fin 2, 2 ≤ socialCost twoLinkAffineCongestionGame.toCostGame a := by
    intro a
    have h0 : 1 ≤ congestionLoad twoLinkAffineCongestionGame a (a 0) := by
      rw [congestionLoad_apply]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩
    have h1 : 1 ≤ congestionLoad twoLinkAffineCongestionGame a (a 1) := by
      rw [congestionLoad_apply]
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by simp⟩⟩
    have hsc : socialCost twoLinkAffineCongestionGame.toCostGame a =
        (congestionLoad twoLinkAffineCongestionGame a (a 0) : ℝ) +
          (congestionLoad twoLinkAffineCongestionGame a (a 1) : ℝ) := by
      simp [socialCost_apply, Fin.sum_univ_two]
    rw [hsc]
    have h0r : (1 : ℝ) ≤ (congestionLoad twoLinkAffineCongestionGame a (a 0) : ℝ) := by
      exact_mod_cast h0
    have h1r : (1 : ℝ) ≤ (congestionLoad twoLinkAffineCongestionGame a (a 1) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hat : socialCost twoLinkAffineCongestionGame.toCostGame ![0, 1] = 2 := by
    have h0 : congestionLoad twoLinkAffineCongestionGame ![0, 1] 0 = 1 := by
      rw [congestionLoad_apply]
      have hset : (Finset.univ.filter fun j : Fin 2 ↦
          (0 : Fin 2) ∈ twoLinkAffineCongestionGame.resources j ((![0, 1] : Fin 2 → Fin 2) j)) =
          {0} := by
        ext j; fin_cases j <;> simp
      rw [hset, Finset.card_singleton]
    have h1 : congestionLoad twoLinkAffineCongestionGame ![0, 1] 1 = 1 := by
      rw [congestionLoad_apply]
      have hset : (Finset.univ.filter fun j : Fin 2 ↦
          (1 : Fin 2) ∈ twoLinkAffineCongestionGame.resources j ((![0, 1] : Fin 2 → Fin 2) j)) =
          {1} := by
        ext j; fin_cases j <;> simp
      rw [hset, Finset.card_singleton]
    simp only [socialCost_apply, FiniteCongestionGame.toCostGame_cost, congestionCost_apply,
      twoLinkAffineCongestionGame_resources, twoLinkAffineCongestionGame_latency,
      Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h0, h1]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [← hat]; exact optimalSocialCost_le twoLinkAffineCongestionGame.toCostGame ![0, 1]
  · rw [optimalSocialCost_def]
    exact le_csInf ⟨2, ![0, 1], hat⟩ (by rintro _ ⟨a, rfl⟩; exact hge a)

/-- The coarse correlated Price of Anarchy of `twoLinkAffineCongestionGame` is at most `5/2`. -/
theorem ccePriceOfAnarchy_twoLinkAffineCongestionGame_le :
    ccePriceOfAnarchy twoLinkAffineCongestionGame.toCostGame ≤ 5 / 2 :=
  affineCongestionGame_cce_priceOfAnarchy_le_five_halves twoLinkAffineCongestionGame
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (fun _ k ↦ by simp)
    (by rw [optimalSocialCost_twoLinkAffineCongestionGame]; norm_num)

/-- Three-player simple majority game as a grounded `CooperativeTUGame (Fin 3)`. -/
def majorityTUGame3 : CooperativeTUGame (Fin 3) where
  val := CooperativeGame.majorityGame3
  val_empty := CooperativeGame.isGrounded_iff.mp CooperativeGame.isGrounded_majorityGame3

/-- `majorityTUGame3` has an empty core. -/
theorem core_majorityTUGame3_eq_empty : core majorityTUGame3 = ∅ :=
  CooperativeGame.coreSet_majorityGame3_eq_empty

/-- `majorityTUGame3` is not balanced (non-vacuity of the negative direction of
Bondareva–Shapley). -/
theorem not_isBalanced_majorityTUGame3 : ¬ IsBalanced majorityTUGame3 := by
  rw [← bondarevaShapley_coreNonempty_iff_balanced, core_majorityTUGame3_eq_empty]
  simp

/-- Three-player asymmetric glove game as a grounded `CooperativeTUGame (Fin 3)`. -/
def gloveTUGame3 : CooperativeTUGame (Fin 3) where
  val := CooperativeGame.gloveGame3
  val_empty := CooperativeGame.isGrounded_iff.mp CooperativeGame.isGrounded_gloveGame3

/-- `![1, 0, 0]` belongs to the core of `gloveTUGame3`. -/
theorem mem_core_gloveTUGame3 : (![1, 0, 0] : Fin 3 → ℝ) ∈ core gloveTUGame3 :=
  CooperativeGame.mem_coreSet_gloveGame3

/-- `gloveTUGame3` has a nonempty core. -/
theorem nonempty_core_gloveTUGame3 : (core gloveTUGame3).Nonempty :=
  CooperativeGame.nonempty_coreSet_gloveGame3

/-- `gloveTUGame3` is balanced (by Bondareva–Shapley). -/
theorem isBalanced_gloveTUGame3 : IsBalanced gloveTUGame3 :=
  (bondarevaShapley_coreNonempty_iff_balanced gloveTUGame3).mp nonempty_core_gloveTUGame3

/-- The Shapley value of `gloveTUGame3` lies outside its nonempty core (strict separation between
balanced and convex games). -/
theorem shapleyValue_gloveTUGame3_notMem_core :
    shapleyValue gloveTUGame3 ∉ core gloveTUGame3 :=
  CooperativeGame.shapleyValue_gloveGame3_notMem_coreSet

/-- Symmetric two-player synergy TU game assigning worth `2` to the grand coalition `{0, 1}` and
worth `0` to all proper coalitions. -/
def synergyTUGame2 : CooperativeTUGame (Fin 2) where
  val S := if S.card = 2 then 2 else 0
  val_empty := by simp

/-- `synergyTUGame2` is a convex (supermodular) TU game. -/
theorem isConvexTUGame_synergyTUGame2 : IsConvexTUGame synergyTUGame2 := by
  rw [isConvexTUGame_iff]
  intro S T
  have hle : ∀ U : Finset (Fin 2), U.card = 2 ↔ U = Finset.univ := fun U ↦ by
    constructor
    · intro hc
      exact Finset.eq_univ_of_card U (by simpa using hc)
    · rintro rfl; simp
  change (if S.card = 2 then (2 : ℝ) else 0) + (if T.card = 2 then 2 else 0) ≤
    (if (S ∪ T).card = 2 then 2 else 0) + (if (S ∩ T).card = 2 then 2 else 0)
  simp only [hle]
  by_cases hS : S = Finset.univ <;> by_cases hT : T = Finset.univ <;> simp [hS, hT]
  split_ifs <;> norm_num

/-- The Shapley value of `synergyTUGame2` belongs to `core synergyTUGame2`. -/
theorem shapleyValue_mem_core_synergyTUGame2 :
    shapleyValue synergyTUGame2 ∈ core synergyTUGame2 :=
  shapleyValue_mem_core_of_isConvexTUGame isConvexTUGame_synergyTUGame2

/-- Every player receives Shapley value `1` in `synergyTUGame2`. -/
theorem shapleyValue_synergyTUGame2 (i : Fin 2) : shapleyValue synergyTUGame2 i = 1 := by
  have hsym : shapleyValue synergyTUGame2 0 = shapleyValue synergyTUGame2 1 := by
    refine shapleyValue_eq_of_symmetric fun S h0 h1 ↦ ?_
    change (if (insert (0 : Fin 2) S).card = 2 then (2 : ℝ) else 0) =
      if (insert (1 : Fin 2) S).card = 2 then 2 else 0
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1]
  have hsum : shapleyValue synergyTUGame2 0 + shapleyValue synergyTUGame2 1 = 2 := by
    have h := sum_shapleyValue synergyTUGame2
    rw [Fin.sum_univ_two] at h
    simpa [synergyTUGame2] using h
  fin_cases i
  · change shapleyValue synergyTUGame2 0 = 1; linarith
  · change shapleyValue synergyTUGame2 1 = 1; linarith

end Witnesses

end

end Optimization.GameTheory.Equilibrium
