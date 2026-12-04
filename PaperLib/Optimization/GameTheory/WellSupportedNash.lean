module

public import CslibFrontier.GameTheory.Strategic.ApproxNash
public import CslibFrontier.GameTheory.Strategic.Payoff
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Well-Supported Approximate Nash Equilibria, Simplex Moments, and DGP Pruning

This module builds on `CslibFrontier.GameTheory.Strategic.ApproxNash` and
`CslibFrontier.GameTheory.Strategic.Payoff` to develop well-supported $\varepsilon$-Nash
equilibria, finite mixed-strategy moments and variance bounds, multilinear $\ell^1$ payoff
stability, and the Daskalakis–Goldberg–Papadimitriou (DGP) pruning construction converting an
approximate mixed Nash equilibrium into a well-supported approximate Nash equilibrium.

## Main definitions

- `PaperLib.GameTheory.IsWellSupportedApproxNash`: well-supported $\varepsilon$-Nash equilibrium
  of a `Cslib.GameTheory.CostGame`.
- `PaperLib.GameTheory.PayoffGame.IsApproxMixedNash`,
  `PaperLib.GameTheory.PayoffGame.IsWellSupportedApproxNash`: payoff-maximization counterparts
  bridged directly to `CostGame`.
- `PaperLib.GameTheory.distExpectation`, `PaperLib.GameTheory.distVariance`: finite expectation
  and variance with respect to a probability vector `p : α → ℝ`.
- `PaperLib.GameTheory.dgpBestAction`, `PaperLib.GameTheory.dgpPrunedSet`,
  `PaperLib.GameTheory.dgpPrune`: the DGP strategy-pruning transformation.

## Main results

- `PaperLib.GameTheory.IsWellSupportedApproxNash.isApproxMixedNash`: every well-supported
  $\varepsilon$-Nash equilibrium is an $\varepsilon$-approximate mixed Nash equilibrium.
- `PaperLib.GameTheory.distVariance_le_of_mem_Icc`: Popoviciu's variance bound on `[a, b]`.
- `PaperLib.GameTheory.distExpectation_sub_sq`, `PaperLib.GameTheory.prod_sub_sq_expectation`:
  independent squared-difference and three-variable product expectation factorizations.
- `PaperLib.GameTheory.abs_expectedCost_sub_le`,
  `PaperLib.GameTheory.abs_deviationCost_sub_le`: multilinear $\ell^1$ stability bounds.
- `PaperLib.GameTheory.isWellSupportedApproxNash_dgpPrune`,
  `PaperLib.GameTheory.exists_isWellSupportedApproxNash_of_isApproxMixedNash`: DGP pruning
  theorem yielding a well-supported $O(\sqrt{n M \varepsilon})$-Nash equilibrium.

## References

- C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*, SIAM Journal on Computing 39(1), 195–259, 2009, doi:10.1137/070699652.
-/

public section

namespace PaperLib.GameTheory

open Finset Function Cslib.GameTheory

/-! ### 1. Well-supported approximate Nash equilibria for `CostGame` -/

section WellSupportedCost

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]

/-- A mixed-strategy profile `p` is a **well-supported `ε`-approximate Nash equilibrium** of a
`CostGame` if every player plays a mixed strategy and every pure strategy played with positive
probability achieves within `ε` of the player's minimum expected cost against `p_{-i}`. -/
def IsWellSupportedApproxNash (G : CostGame ι S) (ε : ℝ) (p : ∀ i, S i → ℝ) : Prop :=
  (∀ i, IsMixedStrategy (p i)) ∧
    ∀ i (a b : S i), 0 < p i a → G.deviationCost p i a ≤ G.deviationCost p i b + ε

/-- Characterization of `IsWellSupportedApproxNash`. -/
theorem isWellSupportedApproxNash_iff {G : CostGame ι S} {ε : ℝ} {p : ∀ i, S i → ℝ} :
    IsWellSupportedApproxNash G ε p ↔
      (∀ i, IsMixedStrategy (p i)) ∧
        ∀ i (a b : S i), 0 < p i a → G.deviationCost p i a ≤ G.deviationCost p i b + ε :=
  Iff.rfl

/-- Monotonicity of `IsWellSupportedApproxNash` in the approximation tolerance `ε`. -/
@[gcongr]
theorem IsWellSupportedApproxNash.mono {G : CostGame ι S} {ε₁ ε₂ : ℝ} {p : ∀ i, S i → ℝ}
    (h : IsWellSupportedApproxNash G ε₁ p) (hε : ε₁ ≤ ε₂) :
    IsWellSupportedApproxNash G ε₂ p :=
  ⟨h.1, fun i a b ha ↦ (h.2 i a b ha).trans (by linarith)⟩

/-- At `ε = 0`, well-supported approximate Nash equilibria coincide with exact mixed Nash
equilibria. -/
@[simp]
theorem isWellSupportedApproxNash_zero_iff {G : CostGame ι S} {p : ∀ i, S i → ℝ} :
    IsWellSupportedApproxNash G 0 p ↔ G.IsMixedNash p := by
  constructor
  · rintro ⟨hp, hws⟩
    refine ⟨hp, fun i b ↦ ?_⟩
    rw [← G.sum_mul_deviationCost_eq_expectedCost p (hp i).sum_eq_one]
    have hconst : G.deviationCost p i b = ∑ a : S i, p i a * G.deviationCost p i b := by
      rw [← sum_mul, (hp i).sum_eq_one, one_mul]
    rw [hconst]
    refine sum_le_sum fun a _ ↦ ?_
    rcases ((hp i).nonneg a).lt_or_eq with ha | ha
    · have hle := hws i a b ha
      rw [add_zero] at hle
      exact mul_le_mul_of_nonneg_left hle ((hp i).nonneg a)
    · simp [← ha]
  · intro h
    refine ⟨h.1, fun i a b ha ↦ ?_⟩
    rw [add_zero, h.deviationCost_eq_of_pos i ha]
    exact h.2 i b

/-- Every well-supported `ε`-approximate Nash equilibrium is an `ε`-approximate mixed Nash
equilibrium. -/
theorem IsWellSupportedApproxNash.isApproxMixedNash {G : CostGame ι S} {ε : ℝ} {p : ∀ i, S i → ℝ}
    (h : IsWellSupportedApproxNash G ε p) : G.IsApproxMixedNash ε p := by
  refine ⟨h.1, fun i b ↦ ?_⟩
  rw [← G.sum_mul_deviationCost_eq_expectedCost p (h.1 i).sum_eq_one]
  have hrhs : G.deviationCost p i b + ε = ∑ a : S i, p i a * (G.deviationCost p i b + ε) := by
    rw [← sum_mul, (h.1 i).sum_eq_one, one_mul]
  rw [hrhs]
  refine sum_le_sum fun a _ ↦ ?_
  rcases ((h.1 i).nonneg a).lt_or_eq with ha | ha
  · exact mul_le_mul_of_nonneg_left (h.2 i a b ha) ((h.1 i).nonneg a)
  · simp [← ha]

/-- A pure point-mass profile is a well-supported `ε`-Nash equilibrium iff no player can reduce
its cost by more than `ε` through a unilateral pure deviation. -/
theorem isWellSupportedApproxNash_single_iff [∀ i, DecidableEq (S i)] {G : CostGame ι S}
    {ε : ℝ} {s : ∀ i, S i} :
    IsWellSupportedApproxNash G ε (fun i ↦ Pi.single (s i) 1) ↔
      ∀ i (b : S i), G.cost i s ≤ G.cost i (update s i b) + ε := by
  constructor
  · intro h i b
    have hpos : (0 : ℝ) < (Pi.single (s i) (1 : ℝ) : S i → ℝ) (s i) := by simp
    simpa only [CostGame.deviationCost_single, update_eq_self] using h.2 i (s i) b hpos
  · intro h
    refine ⟨fun i ↦ isMixedStrategy_single (s i), fun i a b ha ↦ ?_⟩
    have has : a = s i := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at ha
    subst has
    simpa only [CostGame.deviationCost_single, update_eq_self] using h i b

/-- Every finite cost game with nonempty strategy sets admits a well-supported `ε`-Nash
equilibrium for every `ε ≥ 0`. -/
theorem exists_isWellSupportedApproxNash [∀ i, Nonempty (S i)] (G : CostGame ι S) {ε : ℝ}
    (hε : 0 ≤ ε) : ∃ p, IsWellSupportedApproxNash G ε p := by
  obtain ⟨p, hp⟩ := G.exists_isMixedNash
  exact ⟨p, (isWellSupportedApproxNash_zero_iff.mpr hp).mono hε⟩

end WellSupportedCost

/-! ### 2. Payoff-maximization approximate and well-supported Nash equilibria -/

section PayoffEquilibria

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]

/-- Expected payoff of player `i` in a `PayoffGame` under mixed-strategy profile `p`. -/
@[expose]
def expectedPayoff (G : PayoffGame ι S) (p : ∀ i, S i → ℝ) (i : ι) : ℝ :=
  ∑ s, productWeight p s * G.payoff i s

/-- Sum formula for `expectedPayoff`. -/
theorem expectedPayoff_eq_sum (G : PayoffGame ι S) (p : ∀ i, S i → ℝ) (i : ι) :
    expectedPayoff G p i = ∑ s, productWeight p s * G.payoff i s := rfl

/-- Expected payoff of player `i` when deviating to pure action `a` against `p_{-i}`. -/
@[expose]
def deviationPayoff (G : PayoffGame ι S) (p : ∀ i, S i → ℝ) (i : ι) (a : S i) : ℝ :=
  ∑ s, productWeight p s * G.payoff i (update s i a)

/-- Sum formula for `deviationPayoff`. -/
theorem deviationPayoff_eq_sum (G : PayoffGame ι S) (p : ∀ i, S i → ℝ) (i : ι) (a : S i) :
    deviationPayoff G p i a = ∑ s, productWeight p s * G.payoff i (update s i a) := rfl

/-- Relation between `expectedPayoff` and `CostGame.expectedCost` on `G.toCostGame`. -/
theorem expectedCost_toCostGame (G : PayoffGame ι S) (p : ∀ i, S i → ℝ) (i : ι) :
    G.toCostGame.expectedCost p i = -expectedPayoff G p i := by
  simp only [CostGame.expectedCost_def, PayoffGame.toCostGame_cost, expectedPayoff, mul_neg,
    sum_neg_distrib]

/-- Relation between `deviationPayoff` and `CostGame.deviationCost` on `G.toCostGame`. -/
theorem deviationCost_toCostGame (G : PayoffGame ι S) (p : ∀ i, S i → ℝ) (i : ι) (a : S i) :
    G.toCostGame.deviationCost p i a = -deviationPayoff G p i a := by
  simp only [CostGame.deviationCost_def, PayoffGame.toCostGame_cost, deviationPayoff, mul_neg,
    sum_neg_distrib]

/-- Payoff-maximization mixed `ε`-Nash equilibrium: no player can increase its expected payoff by
more than `ε` via a unilateral pure deviation. -/
def IsPayoffApproxMixedNash (G : PayoffGame ι S) (ε : ℝ) (p : ∀ i, S i → ℝ) : Prop :=
  (∀ i, IsMixedStrategy (p i)) ∧ ∀ i (a : S i), deviationPayoff G p i a ≤ expectedPayoff G p i + ε

/-- Payoff-maximization well-supported `ε`-Nash equilibrium: every action played with positive
probability is within `ε` of the best pure response against `p_{-i}`. -/
def IsPayoffWellSupportedApproxNash (G : PayoffGame ι S) (ε : ℝ) (p : ∀ i, S i → ℝ) : Prop :=
  (∀ i, IsMixedStrategy (p i)) ∧
    ∀ i (a b : S i), 0 < p i a → deviationPayoff G p i b ≤ deviationPayoff G p i a + ε

/-- `IsPayoffApproxMixedNash` coincides with `CostGame.IsApproxMixedNash` on `G.toCostGame`. -/
theorem isPayoffApproxMixedNash_iff_toCostGame {G : PayoffGame ι S} {ε : ℝ} {p : ∀ i, S i → ℝ} :
    IsPayoffApproxMixedNash G ε p ↔ G.toCostGame.IsApproxMixedNash ε p := by
  simp only [IsPayoffApproxMixedNash, CostGame.IsApproxMixedNash, expectedCost_toCostGame,
    deviationCost_toCostGame]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `IsPayoffWellSupportedApproxNash` coincides with `IsWellSupportedApproxNash` on
`G.toCostGame`. -/
theorem isPayoffWellSupportedApproxNash_iff_toCostGame {G : PayoffGame ι S} {ε : ℝ}
    {p : ∀ i, S i → ℝ} :
    IsPayoffWellSupportedApproxNash G ε p ↔ IsWellSupportedApproxNash G.toCostGame ε p := by
  simp only [IsPayoffWellSupportedApproxNash, IsWellSupportedApproxNash, deviationCost_toCostGame]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every payoff well-supported `ε`-Nash equilibrium is a payoff `ε`-approximate mixed Nash
equilibrium. -/
theorem IsPayoffWellSupportedApproxNash.isPayoffApproxMixedNash {G : PayoffGame ι S} {ε : ℝ}
    {p : ∀ i, S i → ℝ} (h : IsPayoffWellSupportedApproxNash G ε p) :
    IsPayoffApproxMixedNash G ε p :=
  isPayoffApproxMixedNash_iff_toCostGame.mpr
    (isPayoffWellSupportedApproxNash_iff_toCostGame.mp h).isApproxMixedNash

end PayoffEquilibria

/-! ### 3. Finite distribution expectation, variance, and product factorizations -/

section DistMoments

variable {α : Type*} [Fintype α]

/-- Expectation $\mathbb{E}_{a \sim p}[f(a)] = \sum_{a \in \alpha} p(a) f(a)$ of $f : \alpha \to
\mathbb{R}$ under a weight vector `p : α → ℝ`. -/
def distExpectation (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ a, p a * f a

/-- Expectation under a pure point mass equals `f a`. -/
@[simp, grind =]
theorem distExpectation_single [DecidableEq α] (a : α) (f : α → ℝ) :
    distExpectation (Pi.single a (1 : ℝ)) f = f a := by
  rw [distExpectation, sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (mem_univ a)).elim

/-- Expectation of a constant function under a mixed strategy equals that constant. -/
@[simp]
theorem distExpectation_const {p : α → ℝ} (hp : IsMixedStrategy p) (c : ℝ) :
    distExpectation p (fun _ ↦ c) = c := by
  rw [distExpectation, ← sum_mul, hp.sum_eq_one, one_mul]

/-- Additivity of `distExpectation`. -/
theorem distExpectation_add (p : α → ℝ) (f g : α → ℝ) :
    distExpectation p (f + g) = distExpectation p f + distExpectation p g := by
  simp only [distExpectation, Pi.add_apply, mul_add, sum_add_distrib]

/-- Subtraction compatibility of `distExpectation`. -/
theorem distExpectation_sub (p : α → ℝ) (f g : α → ℝ) :
    distExpectation p (f - g) = distExpectation p f - distExpectation p g := by
  simp only [distExpectation, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- Scalar homogeneity of `distExpectation`. -/
theorem distExpectation_smul (p : α → ℝ) (c : ℝ) (f : α → ℝ) :
    distExpectation p (c • f) = c * distExpectation p f := by
  simp only [distExpectation, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `distExpectation` for nonnegative functions under a mixed strategy. -/
theorem distExpectation_nonneg {p : α → ℝ} (hp : IsMixedStrategy p) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ distExpectation p f :=
  sum_nonneg fun a _ ↦ mul_nonneg (hp.nonneg a) (hf a)

/-- Monotonicity of `distExpectation` under pointwise ordering for a mixed strategy. -/
@[gcongr]
theorem distExpectation_le {p : α → ℝ} (hp : IsMixedStrategy p) {f g : α → ℝ}
    (hfg : ∀ a, f a ≤ g a) : distExpectation p f ≤ distExpectation p g :=
  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hfg a) (hp.nonneg a)

/-- Uniform absolute bound for `distExpectation` under a mixed strategy. -/
theorem abs_distExpectation_le {p : α → ℝ} (hp : IsMixedStrategy p) {f : α → ℝ} {M : ℝ}
    (hf : ∀ a, |f a| ≤ M) : |distExpectation p f| ≤ M := by
  rw [distExpectation]
  calc |∑ a, p a * f a|
      ≤ ∑ a, |p a * f a| := abs_sum_le_sum_abs _ _
    _ = ∑ a, p a * |f a| := sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg (hp.nonneg a)]
    _ ≤ ∑ a, p a * M := sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) (hp.nonneg a)
    _ = M := by rw [← sum_mul, hp.sum_eq_one, one_mul]

/-- Variance $\mathrm{Var}_{a \sim p}(f) = \sum_{a \in \alpha} p(a) (f(a) - \mathbb{E}_p[f])^2$.
-/
def distVariance (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ a, p a * (f a - distExpectation p f) ^ 2

/-- Nonnegativity of `distVariance` for a mixed strategy. -/
theorem distVariance_nonneg {p : α → ℝ} (hp : IsMixedStrategy p) (f : α → ℝ) :
    0 ≤ distVariance p f :=
  sum_nonneg fun a _ ↦ mul_nonneg (hp.nonneg a) (sq_nonneg _)

/-- A pure point mass has zero variance. -/
@[simp, grind =]
theorem distVariance_single [DecidableEq α] (a : α) (f : α → ℝ) :
    distVariance (Pi.single a (1 : ℝ)) f = 0 := by
  rw [distVariance, distExpectation_single, sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (mem_univ a)).elim

/-- Second-moment expansion: $\mathrm{Var}_p(f) = \mathbb{E}_p[f^2] - (\mathbb{E}_p[f])^2$. -/
theorem distVariance_eq_expectation_sq_sub {p : α → ℝ} (hp : IsMixedStrategy p) (f : α → ℝ) :
    distVariance p f = distExpectation p (fun a ↦ f a ^ 2) - (distExpectation p f) ^ 2 := by
  rw [distVariance]
  have hexp (a : α) : p a * (f a - distExpectation p f) ^ 2 =
      p a * f a ^ 2 - 2 * distExpectation p f * (p a * f a) + p a * distExpectation p f ^ 2 := by
    ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp.sum_eq_one]
  simp only [distExpectation]
  ring

/-- Support constancy characterization of vanishing variance. -/
theorem distVariance_eq_zero_iff {p : α → ℝ} (hp : IsMixedStrategy p) (f : α → ℝ) :
    distVariance p f = 0 ↔ ∀ a : α, 0 < p a → f a = distExpectation p f := by
  rw [distVariance, sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hp.nonneg a) (sq_nonneg _)]
  constructor
  · intro h a ha
    rcases mul_eq_zero.mp (h a (mem_univ a)) with h0 | hsq
    · exact absurd h0 ha.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h a _
    rcases (hp.nonneg a).lt_or_eq with ha | ha
    · simp [h a ha]
    · simp [← ha]

/-- Popoviciu's variance bound: if `f x ∈ Set.Icc a b` for all `x`, then
`distVariance p f ≤ (b - a) ^ 2 / 4`. -/
theorem distVariance_le_of_mem_Icc {p : α → ℝ} (hp : IsMixedStrategy p) {f : α → ℝ} {a b : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) : distVariance p f ≤ (b - a) ^ 2 / 4 := by
  have hnonneg : 0 ≤ ∑ x, p x * ((b - f x) * (f x - a)) :=
    sum_nonneg fun x _ ↦
      mul_nonneg (hp.nonneg x) (mul_nonneg (sub_nonneg.mpr (hf x).2) (sub_nonneg.mpr (hf x).1))
  have hexp (x : α) : p x * ((b - f x) * (f x - a)) =
      -(p x * f x ^ 2) + (a + b) * (p x * f x) - p x * (a * b) := by ring
  simp_rw [hexp, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← sum_mul,
    hp.sum_eq_one, one_mul] at hnonneg
  rw [distVariance_eq_expectation_sq_sub hp]
  simp only [distExpectation] at hnonneg ⊢
  nlinarith [sq_nonneg (2 * (∑ x, p x * f x) - (a + b))]

/-- Independent two-variable squared-difference expectation identity:
$\mathbb{E}_{b \sim q, c \sim r}[(X(b) - Y(c))^2] = (\mathbb{E}_q[X] - \mathbb{E}_r[Y])^2 +
\mathrm{Var}_q(X) + \mathrm{Var}_r(Y)$. -/
theorem distExpectation_sub_sq {β γ : Type*} [Fintype β] [Fintype γ]
    {q : β → ℝ} {r : γ → ℝ} (hq : IsMixedStrategy q) (hr : IsMixedStrategy r)
    (X : β → ℝ) (Y : γ → ℝ) :
    ∑ b : β, ∑ c : γ, q b * r c * (X b - Y c) ^ 2 =
      (distExpectation q X - distExpectation r Y) ^ 2 + distVariance q X + distVariance r Y := by
  have hterm (b : β) (c : γ) : q b * r c * (X b - Y c) ^ 2 =
      r c * (q b * X b ^ 2) - 2 * (q b * X b) * (r c * Y c) + q b * (r c * Y c ^ 2) := by ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum,
    hq.sum_eq_one, hr.sum_eq_one, one_mul,
    distVariance_eq_expectation_sq_sub hq, distVariance_eq_expectation_sq_sub hr]
  simp only [distExpectation]
  ring

/-- **Product expectation factorization**: for independent finite mixed strategies `p, q, r` and
functions `A, X, Y`, $\mathbb{E}_{a, b, c}[A(a)(X(b) - Y(c))^2] = \mathbb{E}_p[A] \cdot
\bigl((\mathbb{E}_q[X] - \mathbb{E}_r[Y])^2 + \mathrm{Var}_q(X) + \mathrm{Var}_r(Y)\bigr)$. -/
theorem prod_sub_sq_expectation {β γ : Type*} [Fintype β] [Fintype γ]
    {p : α → ℝ} {q : β → ℝ} {r : γ → ℝ}
    (hq : IsMixedStrategy q) (hr : IsMixedStrategy r)
    (A : α → ℝ) (X : β → ℝ) (Y : γ → ℝ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, p a * q b * r c * (A a * (X b - Y c) ^ 2) =
      distExpectation p A *
        ((distExpectation q X - distExpectation r Y) ^ 2 +
          distVariance q X + distVariance r Y) := by
  have hfac (a : α) (b : β) (c : γ) :
      p a * q b * r c * (A a * (X b - Y c) ^ 2) =
        (p a * A a) * (q b * r c * (X b - Y c) ^ 2) := by ring
  simp_rw [hfac, ← mul_sum, ← sum_mul, distExpectation_sub_sq hq hr, distExpectation]

end DistMoments

/-! ### 4. Multilinear $\ell^1$ stability and Daskalakis–Goldberg–Papadimitriou pruning -/

section DGPPruning

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]

/-- Uniform bound on `expectedCost` inherited from a uniform bound on pure costs. -/
theorem abs_expectedCost_le (G : CostGame ι S) {p : ∀ i, S i → ℝ}
    (hp : ∀ j, IsMixedStrategy (p j)) {i : ι} {M : ℝ} (hM : ∀ s, |G.cost i s| ≤ M) :
    |G.expectedCost p i| ≤ M := by
  rw [CostGame.expectedCost_def]
  calc |∑ s, productWeight p s * G.cost i s|
      ≤ ∑ s, |productWeight p s * G.cost i s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, productWeight p s * M := sum_le_sum fun s _ ↦ by
        rw [abs_mul, abs_of_nonneg (productWeight_nonneg (fun j ↦ (hp j).nonneg) s)]
        exact mul_le_mul_of_nonneg_left (hM s) (productWeight_nonneg (fun j ↦ (hp j).nonneg) s)
    _ = M := by rw [← sum_mul, sum_productWeight (fun j ↦ (hp j).sum_eq_one), one_mul]

/-- Expressing `deviationCost` as `expectedCost` under a unilateral pure-strategy update. -/
theorem expectedCost_update_single (G : CostGame ι S) {p : ∀ k, S k → ℝ} {i : ι}
    [DecidableEq (S i)] (hp : IsMixedStrategy (p i)) (a : S i) :
    G.expectedCost (update p i (Pi.single a 1)) i = G.deviationCost p i a := by
  have h1 := G.sum_mul_deviationCost_eq_expectedCost (update p i (Pi.single a 1)) (i := i)
    (by simpa only [update_self] using (isMixedStrategy_single a).sum_eq_one)
  rw [← h1]
  have h2 : ∑ b : S i, update p i (Pi.single a 1) i b *
      G.deviationCost (update p i (Pi.single a 1)) i b =
      G.deviationCost (update p i (Pi.single a 1)) i a := by
    rw [sum_eq_single a]
    · simp [update_self]
    · intro b _ hb; simp [update_self, hb]
    · intro h; exact (h (mem_univ a)).elim
  rw [h2]
  exact G.deviationCost_update_self p
    ((isMixedStrategy_single a).sum_eq_one.trans hp.sum_eq_one.symm) a

/-- **Multilinear $\ell^1$ stability for `expectedCost`**: if `p` and `q` are mixed-strategy
profiles agreeing outside `t ⊆ ι` and `|G.cost i s| ≤ M`, then
`|G.expectedCost q i - G.expectedCost p i| ≤ M * ∑ j ∈ t, ∑ b, |q j b - p j b|`. -/
theorem abs_expectedCost_sub_le (G : CostGame ι S) {p q : ∀ i, S i → ℝ}
    (hp : ∀ j, IsMixedStrategy (p j)) (hq : ∀ j, IsMixedStrategy (q j))
    (i : ι) {M : ℝ} (hM : ∀ s, |G.cost i s| ≤ M) {t : Finset ι}
    (hagree : ∀ j, j ∉ t → q j = p j) :
    |G.expectedCost q i - G.expectedCost p i| ≤ M * ∑ j ∈ t, ∑ b : S j, |q j b - p j b| := by
  classical
  induction t using Finset.induction_on generalizing p with
  | empty =>
    have hEq : q = p := funext fun j ↦ hagree j (notMem_empty j)
    subst hEq; simp
  | @insert j s hj ih =>
    let p' := update p j (q j)
    have hp' : ∀ k, IsMixedStrategy (p' k) := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simpa [p'] using hq k
      · simpa [p', hkj] using hp k
    have hagree_s : ∀ k, k ∉ s → q k = p' k := fun k hk ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [p']
      · simp [p', hkj, hagree k (by simp [hk, hkj])]
    have hih := ih hp' hagree_s
    have hs_eq : (∑ k ∈ s, ∑ b : S k, |q k b - p' k b|) =
        ∑ k ∈ s, ∑ b : S k, |q k b - p k b| :=
      sum_congr rfl fun k hk ↦ by
        have hkj : k ≠ j := fun h ↦ hj (h ▸ hk); simp [p', hkj]
    rw [hs_eq] at hih
    have hsum_eq (r : S j → ℝ) :
        G.expectedCost (update p j r) i =
          ∑ b : S j, r b * G.expectedCost (update p j (Pi.single b 1)) i := by
      simp only [CostGame.expectedCost_def, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      have hpw (u : S j → ℝ) :
          productWeight (update p j u) a = u (a j) * ∏ k ∈ univ.erase j, p k (a k) := by
        rw [productWeight_def, ← mul_prod_erase univ _ (mem_univ j), update_self]
        congr 1
        exact prod_congr rfl fun k hk ↦ by simp [update_of_ne (ne_of_mem_erase hk)]
      simp_rw [hpw]
      have hrhs :
          ∑ b : S j, r b * (((Pi.single b (1 : ℝ) : S j → ℝ) (a j) *
            ∏ k ∈ univ.erase j, p k (a k)) * G.cost i a) =
          ∑ b : S j, if b = a j then r b * ((∏ k ∈ univ.erase j, p k (a k)) * G.cost i a)
            else 0 := by
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases hba : b = a j
        · subst hba; simp
        · simp [hba]
      rw [hrhs, sum_ite_eq' univ (a j)]
      simp only [mem_univ, ↓reduceIte]
      ring
    have hsingle : |G.expectedCost p' i - G.expectedCost p i| ≤
        M * ∑ b : S j, |q j b - p j b| := by
      have hdiff : G.expectedCost p' i - G.expectedCost p i =
          ∑ b : S j, (q j b - p j b) * G.expectedCost (update p j (Pi.single b 1)) i := by
        have hp_upd : update p j (p j) = p := update_eq_self j p
        calc G.expectedCost p' i - G.expectedCost p i
            = G.expectedCost (update p j (q j)) i - G.expectedCost (update p j (p j)) i := by
                rw [hp_upd]
          _ = ∑ b : S j, q j b * G.expectedCost (update p j (Pi.single b 1)) i -
              ∑ b : S j, p j b * G.expectedCost (update p j (Pi.single b 1)) i := by
                rw [hsum_eq (q j), hsum_eq (p j)]
          _ = ∑ b : S j, (q j b - p j b) * G.expectedCost (update p j (Pi.single b 1)) i := by
                rw [← sum_sub_distrib]
                exact sum_congr rfl fun b _ ↦ by ring
      rw [hdiff, mul_sum]
      calc |∑ b : S j, (q j b - p j b) * G.expectedCost (update p j (Pi.single b 1)) i|
          ≤ ∑ b : S j, |(q j b - p j b) * G.expectedCost (update p j (Pi.single b 1)) i| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ b : S j, M * |q j b - p j b| := sum_le_sum fun b _ ↦ by
            have hpb : ∀ k, IsMixedStrategy (update p j (Pi.single b 1) k) := fun k ↦ by
              by_cases hkj : k = j
              · subst hkj; simpa using isMixedStrategy_single b
              · simpa [hkj] using hp k
            rw [abs_mul, mul_comm M]
            exact mul_le_mul_of_nonneg_left (abs_expectedCost_le G hpb hM) (abs_nonneg _)
    calc |G.expectedCost q i - G.expectedCost p i|
        = |(G.expectedCost q i - G.expectedCost p' i) +
            (G.expectedCost p' i - G.expectedCost p i)| := by ring_nf
      _ ≤ |G.expectedCost q i - G.expectedCost p' i| +
            |G.expectedCost p' i - G.expectedCost p i| := abs_add_le _ _
      _ ≤ M * (∑ k ∈ s, ∑ b : S k, |q k b - p k b|) +
            M * (∑ b : S j, |q j b - p j b|) := add_le_add hih hsingle
      _ = M * ∑ k ∈ insert j s, ∑ b : S k, |q k b - p k b| := by
            rw [sum_insert hj]; ring

/-- **Multilinear $\ell^1$ stability for `deviationCost`**: if `p` and `q` are mixed-strategy
profiles agreeing outside `t ⊆ ι` and `|G.cost i s| ≤ M`, then
`|G.deviationCost q i a - G.deviationCost p i a| ≤ M * ∑ j ∈ t.erase i, ∑ b, |q j b - p j b|`. -/
theorem abs_deviationCost_sub_le (G : CostGame ι S) {p q : ∀ i, S i → ℝ}
    (hp : ∀ j, IsMixedStrategy (p j)) (hq : ∀ j, IsMixedStrategy (q j))
    (i : ι) (a : S i) {M : ℝ} (hM : ∀ s, |G.cost i s| ≤ M) {t : Finset ι}
    (hagree : ∀ j, j ∉ t → q j = p j) :
    |G.deviationCost q i a - G.deviationCost p i a| ≤
      M * ∑ j ∈ t.erase i, ∑ b : S j, |q j b - p j b| := by
  classical
  let p₁ := update p i (Pi.single a 1)
  let q₁ := update q i (Pi.single a 1)
  have hp₁ : ∀ j, IsMixedStrategy (p₁ j) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [p₁] using isMixedStrategy_single a
    · simpa [p₁, hji] using hp j
  have hq₁ : ∀ j, IsMixedStrategy (q₁ j) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [q₁] using isMixedStrategy_single a
    · simpa [q₁, hji] using hq j
  have hagree₁ : ∀ j, j ∉ t.erase i → q₁ j = p₁ j := fun j hj ↦ by
    by_cases hji : j = i
    · subst hji; simp [p₁, q₁]
    · have hjt : j ∉ t := fun h ↦ hj (mem_erase.mpr ⟨hji, h⟩)
      simp [p₁, q₁, hji, hagree j hjt]
  have hbound := abs_expectedCost_sub_le G hp₁ hq₁ i hM hagree₁
  rw [expectedCost_update_single G (hp i) a, expectedCost_update_single G (hq i) a] at hbound
  refine hbound.trans_eq (congrArg (M * ·) (sum_congr rfl fun j hj ↦ ?_))
  have hji : j ≠ i := (mem_erase.mp hj).1
  simp [p₁, q₁, hji]

/-- A pure best response of player `i` against mixed-strategy profile `p` in `CostGame G`. -/
noncomputable def dgpBestAction [∀ i, Nonempty (S i)] (G : CostGame ι S)
    (p : ∀ i, S i → ℝ) (i : ι) : S i :=
  (exists_min_image univ (G.deviationCost p i) univ_nonempty).choose

/-- `dgpBestAction` achieves minimum `deviationCost` among all actions of player `i`. -/
theorem dgpBestAction_le [∀ i, Nonempty (S i)] (G : CostGame ι S) (p : ∀ i, S i → ℝ)
    (i : ι) (b : S i) : G.deviationCost p i (dgpBestAction G p i) ≤ G.deviationCost p i b :=
  (exists_min_image univ (G.deviationCost p i) univ_nonempty).choose_spec.2 b (mem_univ b)

/-- The set of `δ`-suboptimal actions of player `i` pruned by the DGP construction. -/
noncomputable def dgpPrunedSet [∀ i, Nonempty (S i)] (G : CostGame ι S) (p : ∀ i, S i → ℝ)
    (δ : ℝ) (i : ι) : Finset (S i) :=
  by
    classical
    exact univ.filter fun a ↦
      G.deviationCost p i (dgpBestAction G p i) + δ < G.deviationCost p i a

/-- The DGP pruning transformation: zero out all `δ`-suboptimal actions and move their combined
probability mass onto `dgpBestAction G p i`. -/
noncomputable def dgpPrune [∀ i, Nonempty (S i)] (G : CostGame ι S) (p : ∀ i, S i → ℝ)
    (δ : ℝ) (i : ι) (a : S i) : ℝ :=
  by
    classical
    exact if a ∈ dgpPrunedSet G p δ i then 0
      else p i a + if a = dgpBestAction G p i then ∑ b ∈ dgpPrunedSet G p δ i, p i b else 0

/-- For `δ > 0`, `dgpBestAction` is never pruned. -/
theorem dgpBestAction_notMem_dgpPrunedSet [∀ i, Nonempty (S i)] (G : CostGame ι S)
    (p : ∀ i, S i → ℝ) {δ : ℝ} (hδ : 0 < δ) (i : ι) :
    dgpBestAction G p i ∉ dgpPrunedSet G p δ i := by
  classical
  simp only [dgpPrunedSet, mem_filter, mem_univ, true_and, not_lt]
  linarith

/-- For `δ > 0`, `dgpPrune G p δ i` is a valid mixed strategy whenever `p i` is. -/
theorem isMixedStrategy_dgpPrune [∀ i, Nonempty (S i)] (G : CostGame ι S)
    {p : ∀ i, S i → ℝ} (hp : ∀ i, IsMixedStrategy (p i)) {δ : ℝ} (hδ : 0 < δ) (i : ι) :
    IsMixedStrategy (dgpPrune G p δ i) := by
  classical
  refine isMixedStrategy_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · simp only [dgpPrune]
    split_ifs with h1 h2
    · exact le_rfl
    · exact add_nonneg ((hp i).nonneg a) (sum_nonneg fun b _ ↦ (hp i).nonneg b)
    · rw [add_zero]; exact (hp i).nonneg a
  · have hbest := dgpBestAction_notMem_dgpPrunedSet G p hδ i
    have hsplit : ∑ a : S i, dgpPrune G p δ i a =
        ∑ a ∈ (dgpPrunedSet G p δ i)ᶜ, p i a +
          ∑ a ∈ (dgpPrunedSet G p δ i)ᶜ,
            (if a = dgpBestAction G p i then ∑ b ∈ dgpPrunedSet G p δ i, p i b else 0) := by
      rw [← sum_add_distrib, ← sum_filter_add_sum_filter_not univ (· ∈ dgpPrunedSet G p δ i)]
      have hzero : ∑ a ∈ univ with a ∈ dgpPrunedSet G p δ i, dgpPrune G p δ i a = 0 :=
        sum_eq_zero fun a ha ↦ by simp [dgpPrune, (mem_filter.mp ha).2]
      rw [hzero, zero_add]
      have hcomp : univ.filter (fun a ↦ a ∉ dgpPrunedSet G p δ i) = (dgpPrunedSet G p δ i)ᶜ := by
        ext a; simp
      rw [hcomp]
      exact sum_congr rfl fun a ha ↦ by
        have hnot : a ∉ dgpPrunedSet G p δ i := mem_compl.mp ha
        simp [dgpPrune, hnot]
    rw [hsplit, sum_ite_eq' (dgpPrunedSet G p δ i)ᶜ (dgpBestAction G p i)]
    simp only [mem_compl.mpr hbest, ↓reduceIte]
    rw [add_comm, sum_add_sum_compl]
    exact (hp i).sum_eq_one

/-- Markov bound on the pruned probability mass of a mixed `ε`-Nash equilibrium. -/
theorem sum_dgpPrunedSet_le [∀ i, Nonempty (S i)] (G : CostGame ι S) {ε δ : ℝ}
    {p : ∀ i, S i → ℝ} (h : G.IsApproxMixedNash ε p) (hδ : 0 < δ) (i : ι) :
    ∑ b ∈ dgpPrunedSet G p δ i, p i b ≤ ε / δ := by
  classical
  rw [le_div_iff₀ hδ]
  have h1 := h.2 i (dgpBestAction G p i)
  rw [← G.sum_mul_deviationCost_eq_expectedCost p (h.1 i).sum_eq_one] at h1
  have hconst : G.deviationCost p i (dgpBestAction G p i) =
      ∑ a : S i, p i a * G.deviationCost p i (dgpBestAction G p i) := by
    rw [← sum_mul, (h.1 i).sum_eq_one, one_mul]
  have hsum_le : ∑ a : S i, p i a *
      (G.deviationCost p i a - G.deviationCost p i (dgpBestAction G p i)) ≤ ε := by
    have heq : ∑ a : S i, p i a *
        (G.deviationCost p i a - G.deviationCost p i (dgpBestAction G p i)) =
        (∑ a : S i, p i a * G.deviationCost p i a) -
          G.deviationCost p i (dgpBestAction G p i) := by
      calc ∑ a : S i, p i a *
              (G.deviationCost p i a - G.deviationCost p i (dgpBestAction G p i))
          = (∑ a : S i, p i a * G.deviationCost p i a) -
              ∑ a : S i, p i a * G.deviationCost p i (dgpBestAction G p i) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
        _ = (∑ a : S i, p i a * G.deviationCost p i a) -
              G.deviationCost p i (dgpBestAction G p i) := by rw [← hconst]
    linarith
  calc (∑ b ∈ dgpPrunedSet G p δ i, p i b) * δ
      = ∑ b ∈ dgpPrunedSet G p δ i, p i b * δ := sum_mul _ _ _
    _ ≤ ∑ b ∈ dgpPrunedSet G p δ i,
          p i b * (G.deviationCost p i b - G.deviationCost p i (dgpBestAction G p i)) := by
        refine sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left ?_ ((h.1 i).nonneg b)
        have hlt := (mem_filter.mp hb).2; linarith
    _ ≤ ∑ a : S i, p i a *
          (G.deviationCost p i a - G.deviationCost p i (dgpBestAction G p i)) :=
        sum_le_univ_sum_of_nonneg fun a ↦
          mul_nonneg ((h.1 i).nonneg a) (sub_nonneg.mpr (dgpBestAction_le G p i a))
    _ ≤ ε := hsum_le

/-- Exact $\ell^1$ displacement of `dgpPrune G p δ i` from `p i`. -/
theorem l1_dgpPrune_sub_eq [∀ i, Nonempty (S i)] (G : CostGame ι S)
    {p : ∀ i, S i → ℝ} (hp : ∀ i, IsMixedStrategy (p i)) {δ : ℝ} (hδ : 0 < δ) (i : ι) :
    ∑ a : S i, |dgpPrune G p δ i a - p i a| = 2 * ∑ b ∈ dgpPrunedSet G p δ i, p i b := by
  classical
  have hbest := dgpBestAction_notMem_dgpPrunedSet G p hδ i
  have hnonneg : 0 ≤ ∑ b ∈ dgpPrunedSet G p δ i, p i b := sum_nonneg fun b _ ↦ (hp i).nonneg b
  rw [← sum_filter_add_sum_filter_not univ (· ∈ dgpPrunedSet G p δ i)]
  have hpart1 : ∑ a ∈ univ with a ∈ dgpPrunedSet G p δ i, |dgpPrune G p δ i a - p i a| =
      ∑ b ∈ dgpPrunedSet G p δ i, p i b := by
    rw [filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun a ha ↦ ?_
    simp [dgpPrune, ha, abs_of_nonneg ((hp i).nonneg a)]
  have hpart2 : ∑ a ∈ univ with a ∉ dgpPrunedSet G p δ i, |dgpPrune G p δ i a - p i a| =
      ∑ b ∈ dgpPrunedSet G p δ i, p i b := by
    have hcomp : univ.filter (fun a ↦ a ∉ dgpPrunedSet G p δ i) = (dgpPrunedSet G p δ i)ᶜ := by
      ext a; simp
    rw [hcomp]
    have hterm : ∀ a ∈ (dgpPrunedSet G p δ i)ᶜ, |dgpPrune G p δ i a - p i a| =
        if a = dgpBestAction G p i then ∑ b ∈ dgpPrunedSet G p δ i, p i b else 0 := by
      intro a ha
      have hnot : a ∉ dgpPrunedSet G p δ i := mem_compl.mp ha
      simp only [dgpPrune, hnot, ↓reduceIte]
      split_ifs
      · simp [abs_of_nonneg hnonneg]
      · simp
    rw [sum_congr rfl hterm, sum_ite_eq' (dgpPrunedSet G p δ i)ᶜ (dgpBestAction G p i)]
    simp only [mem_compl.mpr hbest, ↓reduceIte]
  rw [hpart1, hpart2]; ring

/-- **DGP pruning theorem (parameterized form)**: for any `δ > 0`, pruning an `ε`-approximate mixed
Nash equilibrium of a cost game with `|G.cost i s| ≤ M` yields a well-supported
`(δ + 4 * Fintype.card ι * M * (ε / δ))`-approximate Nash equilibrium. -/
theorem isWellSupportedApproxNash_dgpPrune [∀ i, Nonempty (S i)] (G : CostGame ι S)
    {ε δ M : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ i s, |G.cost i s| ≤ M)
    {p : ∀ i, S i → ℝ} (h : G.IsApproxMixedNash ε p) (hδ : 0 < δ) :
    IsWellSupportedApproxNash G (δ + 4 * (Fintype.card ι : ℝ) * M * (ε / δ))
      (dgpPrune G p δ) := by
  classical
  have hq : ∀ i, IsMixedStrategy (dgpPrune G p δ i) := isMixedStrategy_dgpPrune G h.1 hδ
  refine ⟨hq, fun i a b ha ↦ ?_⟩
  have ha_not : a ∉ dgpPrunedSet G p δ i := by
    intro hmem; simp [dgpPrune, hmem] at ha
  have hpa : G.deviationCost p i a ≤ G.deviationCost p i (dgpBestAction G p i) + δ := by
    simp only [dgpPrunedSet, mem_filter, mem_univ, true_and, not_lt] at ha_not
    exact ha_not
  have hpb : G.deviationCost p i (dgpBestAction G p i) ≤ G.deviationCost p i b :=
    dgpBestAction_le G p i b
  have hl1_sum : ∑ j ∈ univ.erase i, ∑ c : S j, |dgpPrune G p δ j c - p j c| ≤
      (Fintype.card ι : ℝ) * (2 * (ε / δ)) := by
    calc ∑ j ∈ univ.erase i, ∑ c : S j, |dgpPrune G p δ j c - p j c|
        ≤ ∑ j ∈ univ.erase i, (2 * (ε / δ)) := sum_le_sum fun j _ ↦ by
            rw [l1_dgpPrune_sub_eq G h.1 hδ j]
            exact mul_le_mul_of_nonneg_left (sum_dgpPrunedSet_le G h hδ j) (by norm_num)
      _ = ((univ.erase i).card : ℝ) * (2 * (ε / δ)) := by simp
      _ ≤ (Fintype.card ι : ℝ) * (2 * (ε / δ)) := by
            have hcard : ((univ.erase i).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
              exact_mod_cast (card_le_card (erase_subset i univ)).trans_eq card_univ
            have hnonneg_eps : 0 ≤ 2 * (ε / δ) := by
              have h0 := (sum_dgpPrunedSet_le G h hδ i).trans'
                (sum_nonneg fun c _ ↦ (h.1 i).nonneg c)
              linarith
            exact mul_le_mul_of_nonneg_right hcard hnonneg_eps
  have hda := abs_deviationCost_sub_le G h.1 hq i a (hM i) (t := univ)
    (fun j hj ↦ (hj (mem_univ j)).elim)
  have hdb := abs_deviationCost_sub_le G h.1 hq i b (hM i) (t := univ)
    (fun j hj ↦ (hj (mem_univ j)).elim)
  have hda' : |G.deviationCost (dgpPrune G p δ) i a - G.deviationCost p i a| ≤
      2 * (Fintype.card ι : ℝ) * M * (ε / δ) := by
    calc |G.deviationCost (dgpPrune G p δ) i a - G.deviationCost p i a|
        ≤ M * ((Fintype.card ι : ℝ) * (2 * (ε / δ))) :=
          hda.trans (mul_le_mul_of_nonneg_left hl1_sum hM_nonneg)
      _ = 2 * (Fintype.card ι : ℝ) * M * (ε / δ) := by ring
  have hdb' : |G.deviationCost (dgpPrune G p δ) i b - G.deviationCost p i b| ≤
      2 * (Fintype.card ι : ℝ) * M * (ε / δ) := by
    calc |G.deviationCost (dgpPrune G p δ) i b - G.deviationCost p i b|
        ≤ M * ((Fintype.card ι : ℝ) * (2 * (ε / δ))) :=
          hdb.trans (mul_le_mul_of_nonneg_left hl1_sum hM_nonneg)
      _ = 2 * (Fintype.card ι : ℝ) * M * (ε / δ) := by ring
  have h1 := (abs_le.mp hda').2
  have h2 := (abs_le.mp hdb').1
  linarith

/-- **DGP pruning existence theorem**: every `ε`-approximate mixed Nash equilibrium (`ε ≥ 0`) of a
cost game with uniformly bounded costs `|G.cost i s| ≤ M` (`M ≥ 0`) yields a well-supported
`(4 * √(n * M * ε))`-approximate Nash equilibrium. -/
theorem exists_isWellSupportedApproxNash_of_isApproxMixedNash [∀ i, Nonempty (S i)]
    (G : CostGame ι S) {ε M : ℝ} (hε : 0 ≤ ε) (hM_nonneg : 0 ≤ M)
    (hM : ∀ i s, |G.cost i s| ≤ M) {p : ∀ i, S i → ℝ} (h : G.IsApproxMixedNash ε p) :
    ∃ q, IsWellSupportedApproxNash G (4 * Real.sqrt ((Fintype.card ι : ℝ) * M * ε)) q := by
  by_cases hprod : (Fintype.card ι : ℝ) * M * ε = 0
  · rw [hprod, Real.sqrt_zero, mul_zero]
    rcases mul_eq_zero.mp hprod with hnM | hε0
    · rcases mul_eq_zero.mp hnM with hn0 | hM0
      · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hn0)
        exact ⟨p, h.1, fun i ↦ hempty.elim i⟩
      · refine ⟨p, h.1, fun i a b _ ↦ ?_⟩
        have hcost0 : ∀ s, G.cost i s = 0 := fun s ↦ abs_nonpos_iff.mp (hM0 ▸ hM i s)
        simp [CostGame.deviationCost_def, hcost0]
    · rw [hε0] at h
      exact ⟨p, isWellSupportedApproxNash_zero_iff.mpr (G.isApproxMixedNash_zero_iff.mp h)⟩
  · have hpos : 0 < (Fintype.card ι : ℝ) * M * ε :=
      lt_of_le_of_ne (by positivity) (Ne.symm hprod)
    let δ : ℝ := 2 * Real.sqrt ((Fintype.card ι : ℝ) * M * ε)
    have hδ : 0 < δ := by positivity
    refine ⟨dgpPrune G p δ, ?_⟩
    have hws := isWellSupportedApproxNash_dgpPrune G hM_nonneg hM h hδ
    have hval : δ + 4 * (Fintype.card ι : ℝ) * M * (ε / δ) =
        4 * Real.sqrt ((Fintype.card ι : ℝ) * M * ε) := by
      have hsq : Real.sqrt ((Fintype.card ι : ℝ) * M * ε) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq2 : Real.sqrt ((Fintype.card ι : ℝ) * M * ε) *
          Real.sqrt ((Fintype.card ι : ℝ) * M * ε) = (Fintype.card ι : ℝ) * M * ε :=
        Real.mul_self_sqrt hpos.le
      dsimp only [δ]
      field_simp [hsq]
      nlinarith [hsq2]
    rwa [hval] at hws

/-- Payoff-game DGP pruning theorem: every payoff `ε`-approximate mixed Nash equilibrium (`ε ≥ 0`)
of a payoff game with uniformly bounded payoffs `|G.payoff i s| ≤ M` (`M ≥ 0`) yields a payoff
well-supported `(4 * √(n * M * ε))`-approximate Nash equilibrium. -/
theorem exists_isPayoffWellSupportedApproxNash_of_isPayoffApproxMixedNash [∀ i, Nonempty (S i)]
    (G : PayoffGame ι S) {ε M : ℝ} (hε : 0 ≤ ε) (hM_nonneg : 0 ≤ M)
    (hM : ∀ i s, |G.payoff i s| ≤ M) {p : ∀ i, S i → ℝ} (h : IsPayoffApproxMixedNash G ε p) :
    ∃ q, IsPayoffWellSupportedApproxNash G (4 * Real.sqrt ((Fintype.card ι : ℝ) * M * ε)) q := by
  have hM' : ∀ i s, |G.toCostGame.cost i s| ≤ M := fun i s ↦ by
    simpa [PayoffGame.toCostGame_cost] using hM i s
  obtain ⟨q, hq⟩ := exists_isWellSupportedApproxNash_of_isApproxMixedNash G.toCostGame hε hM_nonneg
    hM' (isPayoffApproxMixedNash_iff_toCostGame.mp h)
  exact ⟨q, isPayoffWellSupportedApproxNash_iff_toCostGame.mpr hq⟩

end DGPPruning

/-! ### 5. Non-degeneracy witnesses -/

/-- Strict separation between approximate mixed Nash and well-supported approximate Nash
equilibria on a nontrivial two-player game with `Bool` actions. -/
example :
    let G : CostGame (Fin 2) (fun _ ↦ Bool) := ⟨fun _ s ↦ if s 0 then 0 else 1⟩
    let p : ∀ _ : Fin 2, Bool → ℝ := fun _ b ↦ if b then (9 / 10 : ℝ) else 1 / 10
    G.IsApproxMixedNash (1 / 10) p ∧ ¬ IsWellSupportedApproxNash G (1 / 2) p := by
  classical
  dsimp only
  have hp : ∀ i : Fin 2, IsMixedStrategy (fun b : Bool ↦ if b then (9 / 10 : ℝ) else 1 / 10) :=
    fun _ ↦ isMixedStrategy_iff.mpr ⟨fun b ↦ by cases b <;> norm_num, by simp; norm_num⟩
  have hsum_pair : ∀ f : (Fin 2 → Bool) → ℝ,
      ∑ s : Fin 2 → Bool, f s =
        f (fun i ↦ if i = 0 then true else true) + f (fun i ↦ if i = 0 then true else false) +
        f (fun i ↦ if i = 0 then false else true) + f (fun i ↦ if i = 0 then false else false) :=
    fun f ↦ by
      let e : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun s ↦ (s 0, s 1)
          invFun := fun p i ↦ if i = 0 then p.1 else p.2
          left_inv := fun s ↦ funext fun i ↦ by fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.sum_equiv e f (fun p ↦ f (e.symm p)) (fun s ↦ by simp)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
      ring
  have hdev0 (b : Bool) :
      (⟨fun _ s ↦ if s 0 then 0 else 1⟩ : CostGame (Fin 2) (fun _ ↦ Bool)).deviationCost
        (fun _ b ↦ if b then (9 / 10 : ℝ) else 1 / 10) 0 b = if b then 0 else 1 := by
    rw [CostGame.deviationCost_def, hsum_pair]
    simp only [productWeight_def, Fin.prod_univ_two, update_self]
    cases b <;> norm_num
  have hdev1 (b : Bool) :
      (⟨fun _ s ↦ if s 0 then 0 else 1⟩ : CostGame (Fin 2) (fun _ ↦ Bool)).deviationCost
        (fun _ b ↦ if b then (9 / 10 : ℝ) else 1 / 10) 1 b = 1 / 10 := by
    rw [CostGame.deviationCost_def, hsum_pair]
    simp only [productWeight_def, Fin.prod_univ_two,
      update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    cases b <;> norm_num
  refine ⟨⟨hp, fun i b ↦ ?_⟩, fun hws ↦ ?_⟩
  · have hexp :
        (⟨fun _ s ↦ if s 0 then 0 else 1⟩ : CostGame (Fin 2) (fun _ ↦ Bool)).expectedCost
          (fun _ b ↦ if b then (9 / 10 : ℝ) else 1 / 10) i = 1 / 10 := by
      rw [← CostGame.sum_mul_deviationCost_eq_expectedCost _ _ (hp i).sum_eq_one]
      fin_cases i
      · change ∑ a : Bool, (if a then (9 / 10 : ℝ) else 1 / 10) *
            (⟨fun _ s ↦ if s 0 then 0 else 1⟩ : CostGame (Fin 2) (fun _ ↦ Bool)).deviationCost
              (fun _ b ↦ if b then (9 / 10 : ℝ) else 1 / 10) 0 a = 1 / 10
        rw [Fintype.sum_bool, hdev0 true, hdev0 false]; norm_num
      · change ∑ a : Bool, (if a then (9 / 10 : ℝ) else 1 / 10) *
            (⟨fun _ s ↦ if s 0 then 0 else 1⟩ : CostGame (Fin 2) (fun _ ↦ Bool)).deviationCost
              (fun _ b ↦ if b then (9 / 10 : ℝ) else 1 / 10) 1 a = 1 / 10
        rw [Fintype.sum_bool, hdev1 true, hdev1 false]; norm_num
    rw [hexp]
    fin_cases i
    · change 1 / 10 ≤
        (⟨fun _ s ↦ if s 0 then 0 else 1⟩ : CostGame (Fin 2) (fun _ ↦ Bool)).deviationCost
          (fun _ b ↦ if b then (9 / 10 : ℝ) else 1 / 10) 0 b + 1 / 10
      rw [hdev0]; cases b <;> norm_num
    · change 1 / 10 ≤
        (⟨fun _ s ↦ if s 0 then 0 else 1⟩ : CostGame (Fin 2) (fun _ ↦ Bool)).deviationCost
          (fun _ b ↦ if b then (9 / 10 : ℝ) else 1 / 10) 1 b + 1 / 10
      rw [hdev1]; norm_num
  · have hbad := hws.2 0 false true (by norm_num)
    rw [hdev0 false, hdev0 true] at hbad
    norm_num at hbad

end PaperLib.GameTheory
