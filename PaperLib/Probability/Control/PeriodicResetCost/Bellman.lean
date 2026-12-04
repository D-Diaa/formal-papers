module

public import PaperLib.Probability.Control.PeriodicResetCost.Fubini
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Coupled Backward Bellman Recursion, Scalar Reset Contraction, and Causal Verification

This module establishes the coupled backward dynamic programming recursion, the scalar reset-value
contraction, and infinite-horizon causal policy verification for periodic-reset discounted
stochastic control:

1. **Bellman operators and backward recursion**: expected reset cost
   `ProbabilityTheory.expectedResetCost`, no-reset action $Q$-functional
   `ProbabilityTheory.resetBellmanQ`, no-reset Bellman infimum operator
   `ProbabilityTheory.noResetBellmanOp`, backward state-age recursion
   `ProbabilityTheory.backwardResetValueAux` and `ProbabilityTheory.backwardResetValue`, scalar
   reset map `ProbabilityTheory.resetScalarMap`, and subspace-measurability regularity
   `ProbabilityTheory.HasMeasurableBackwardValue`.
2. **Uniform bounds, monotonicity, Lipschitz regularity, and scalar contraction**: uniform bounds
   $-|J_0| \le \widetilde{J}_{J_0}(x, t) \le |J_0| + C$ (and nonnegativity for $J_0 \ge 0$),
   monotonicity and $1$-Lipschitzness of $J_0 \mapsto \widetilde{J}_{J_0}(x, t)$, monotonicity and
   $\gamma$-contractivity `ProbabilityTheory.contractingWith_resetScalarMap` of $\Psi$, and unique
   nonnegative fixed point `ProbabilityTheory.optimalResetScalar`.
3. **Coupled Bellman equations and causal verification**: optimal value function
   `ProbabilityTheory.optimalResetValue`, coupled Bellman equations at $(\zeta, 0)$, at the horizon
   $t = k$, and for $0 \le t < k$, universal lower bound over all admissible causal policies
   `ProbabilityTheory.optimalResetValue_le_expectedInfiniteResetCost`, Bellman-optimal stationary
   policies `ProbabilityTheory.IsBellmanOptimalResetPolicy`, exact attainment
   `ProbabilityTheory.expectedInfiniteResetCost_eq_optimalResetValue_of_isBellmanOptimal`, and
   `IsLeast` / `sInf` optimality over all admissible causal policies.

## Main declarations

* `ProbabilityTheory.expectedResetCost`, `ProbabilityTheory.resetBellmanQ`,
  `ProbabilityTheory.noResetBellmanOp`: expected reset cost, one-step $Q$-functional, and
  no-reset Bellman infimum operator.
* `ProbabilityTheory.backwardResetValueAux`, `ProbabilityTheory.backwardResetValue`,
  `ProbabilityTheory.resetScalarMap`, `ProbabilityTheory.HasMeasurableBackwardValue`:
  backward state-age recursion, scalar reset map $\Psi$, and subspace-measurability predicate.
* `ProbabilityTheory.optimalResetScalar`, `ProbabilityTheory.optimalResetValue`,
  `ProbabilityTheory.IsBellmanOptimalResetPolicy`: unique fixed point $J_0^* \ge 0$, coupled
  optimal value surface $J(x, t)$, and Bellman-optimal stationary policy predicate.
* `ProbabilityTheory.neg_abs_le_backwardResetValue`,
  `ProbabilityTheory.backwardResetValue_le_abs_add`,
  `ProbabilityTheory.backwardResetValue_nonneg`,
  `ProbabilityTheory.monotone_backwardResetValue`,
  `ProbabilityTheory.abs_backwardResetValue_sub_le`,
  `ProbabilityTheory.monotone_resetScalarMap`,
  `ProbabilityTheory.contractingWith_resetScalarMap`,
  `ProbabilityTheory.resetScalarMap_optimalResetScalar`,
  `ProbabilityTheory.eq_optimalResetScalar_of_isFixedPt`,
  `ProbabilityTheory.existsUnique_fixedPt_resetScalarMap`,
  `ProbabilityTheory.optimalResetScalar_nonneg`,
  `ProbabilityTheory.tendsto_iterate_resetScalarMap`: backward-recursion regularity and Banach
  fixed-point theory for $\Psi$.
* `ProbabilityTheory.optimalResetValue_reset_zero`,
  `ProbabilityTheory.optimalResetValue_horizon`,
  `ProbabilityTheory.optimalResetValue_reset_bellman`,
  `ProbabilityTheory.optimalResetValue_bellman_of_lt`: coupled Bellman equations.
* `ProbabilityTheory.optimalResetValue_le_expectedInfiniteResetCost`,
  `ProbabilityTheory.expectedInfiniteResetCost_eq_optimalResetValue_of_isBellmanOptimal`,
  `ProbabilityTheory.isLeast_expectedInfiniteResetCost_of_isBellmanOptimal`,
  `ProbabilityTheory.optimalResetValue_eq_sInf_expectedInfiniteResetCost`: causal verification and
  optimality over all admissible causal policies.
* `ProbabilityTheory.exists_bellmanOptimalResetPolicy_real`,
  `ProbabilityTheory.exists_not_isBellmanOptimalResetPolicy_real`,
  `ProbabilityTheory.exists_not_hasMeasurableBackwardValue`: positive and negative non-vacuity
  witnesses.
-/

@[expose] public section

namespace ProbabilityTheory

section BellmanDefinitions

open MeasureTheory

variable {X U W : Type*} [MeasurableSpace W]

/-- Expected reset cost $\bar{s}(x, t) = \int_W s(x, t, w)\,\mathrm{d}\mu(w)$. -/
noncomputable def expectedResetCost (μ : Measure W) (s : X → ℕ → W → ℝ) (x : X) (t : ℕ) : ℝ :=
  ∫ w, s x t w ∂μ

/-- Evaluation formula for `expectedResetCost`. -/
@[simp, grind =]
lemma expectedResetCost_apply (μ : Measure W) (s : X → ℕ → W → ℝ) (x : X) (t : ℕ) :
    expectedResetCost μ s x t = ∫ w, s x t w ∂μ := rfl

/-- Nonnegativity of `expectedResetCost` when `s` is pointwise nonnegative. -/
lemma expectedResetCost_nonneg {μ : Measure W} {s : X → ℕ → W → ℝ}
    (hs : ∀ x t w, 0 ≤ s x t w) (x : X) (t : ℕ) : 0 ≤ expectedResetCost μ s x t :=
  integral_nonneg (hs x t)

/-- One-step post-reset Bellman $Q$-functional
$Q_V(\xi, \tau, u) = \int_W (g(\xi, \tau, u, w) + \gamma V(h(\xi, \tau, u, w)))\,\mathrm{d}\mu(w)$.
-/
noncomputable def resetBellmanQ (μ : Measure W) (γ : ℝ) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (V : X → ℝ) (ξ : X) (τ : ℕ) (u : U) : ℝ :=
  ∫ w, (g ξ τ u w + γ * V (h ξ τ u w)) ∂μ

/-- Evaluation formula for `resetBellmanQ`. -/
@[simp, grind =]
lemma resetBellmanQ_apply (μ : Measure W) (γ : ℝ) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (V : X → ℝ) (ξ : X) (τ : ℕ) (u : U) :
    resetBellmanQ μ γ h g V ξ τ u = ∫ w, (g ξ τ u w + γ * V (h ξ τ u w)) ∂μ := rfl

/-- No-reset Bellman infimum operator
$(\mathcal{T}_0 V)(\xi, \tau) = \inf_{u \in \mathcal{U}_0(\xi, \tau)} Q_V(\xi, \tau, u)$. -/
noncomputable def noResetBellmanOp (μ : Measure W) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (V : X → ℝ) (ξ : X) (τ : ℕ) : ℝ :=
  sInf ((fun u ↦ resetBellmanQ μ γ h g V ξ τ u) '' U₀ ξ τ)

/-- Evaluation formula for `noResetBellmanOp`. -/
@[simp, grind =]
lemma noResetBellmanOp_apply (μ : Measure W) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (V : X → ℝ) (ξ : X) (τ : ℕ) :
    noResetBellmanOp μ γ U₀ h g V ξ τ =
      sInf ((fun u ↦ resetBellmanQ μ γ h g V ξ τ u) '' U₀ ξ τ) := rfl

/-- Auxiliary backward recursion for $\widetilde{J}_{J_0}(x, t)$ indexed by remaining steps
$m = k - t$. -/
noncomputable def backwardResetValueAux (μ : Measure W) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (J₀ : ℝ) :
    ℕ → X → ℝ
  | 0, x => J₀ + expectedResetCost μ s x k
  | m + 1, x =>
    min (J₀ + expectedResetCost μ s x (k - (m + 1)))
      (noResetBellmanOp μ γ U₀ h g (backwardResetValueAux μ k γ U₀ h g s J₀ m) x (k - (m + 1)))

/-- Base case of `backwardResetValueAux` at `m = 0` remaining steps (age `k`). -/
@[simp, grind =]
lemma backwardResetValueAux_zero (μ : Measure W) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (J₀ : ℝ) (x : X) :
    backwardResetValueAux μ k γ U₀ h g s J₀ 0 x = J₀ + expectedResetCost μ s x k := rfl

/-- Step equation of `backwardResetValueAux` at `m + 1` remaining steps. -/
@[simp, grind =]
lemma backwardResetValueAux_succ (μ : Measure W) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (J₀ : ℝ) (m : ℕ)
    (x : X) :
    backwardResetValueAux μ k γ U₀ h g s J₀ (m + 1) x =
      min (J₀ + expectedResetCost μ s x (k - (m + 1)))
        (noResetBellmanOp μ γ U₀ h g (backwardResetValueAux μ k γ U₀ h g s J₀ m) x
          (k - (m + 1))) := rfl

/-- Backward state-age value function $\widetilde{J}_{J_0}(x, t)$ parameterized by candidate
post-reset scalar $J_0 \in \mathbb{R}$. -/
noncomputable def backwardResetValue (μ : Measure W) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (J₀ : ℝ) (x : X)
    (t : ℕ) : ℝ :=
  if t < k then backwardResetValueAux μ k γ U₀ h g s J₀ (k - t) x
  else J₀ + expectedResetCost μ s x t

/-- Boundary formula $\widetilde{J}_{J_0}(x, t) = J_0 + \bar{s}(x, t)$ for $k \le t$. -/
@[simp, grind =]
lemma backwardResetValue_of_ge (μ : Measure W) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (J₀ : ℝ) (x : X)
    {t : ℕ} (ht : k ≤ t) :
    backwardResetValue μ k γ U₀ h g s J₀ x t = J₀ + expectedResetCost μ s x t := by
  simp only [backwardResetValue, Nat.not_lt.mpr ht, ↓reduceIte]

/-- One-step backward Bellman recursion for $\widetilde{J}_{J_0}(x, t)$ when $t < k$. -/
@[simp, grind =]
lemma backwardResetValue_of_lt (μ : Measure W) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (J₀ : ℝ) (x : X)
    {t : ℕ} (ht : t < k) :
    backwardResetValue μ k γ U₀ h g s J₀ x t =
      min (J₀ + expectedResetCost μ s x t)
        (noResetBellmanOp μ γ U₀ h g
          (fun y ↦ backwardResetValue μ k γ U₀ h g s J₀ y (t + 1)) x t) := by
  have hsub : k - t = k - (t + 1) + 1 := by omega
  have hback : k - (k - (t + 1) + 1) = t := by omega
  have hfn : backwardResetValueAux μ k γ U₀ h g s J₀ (k - (t + 1)) =
      fun y ↦ backwardResetValue μ k γ U₀ h g s J₀ y (t + 1) := by
    funext y
    by_cases ht1 : t + 1 < k
    · simp only [backwardResetValue, ht1, ↓reduceIte]
    · have heq : t + 1 = k := by omega
      have h0 : k - (t + 1) = 0 := by omega
      rw [h0, backwardResetValueAux_zero, backwardResetValue_of_ge _ _ _ _ _ _ _ _ _
        (Nat.le_of_not_lt ht1), heq]
  conv_lhs => rw [backwardResetValue]
  simp only [ht, ↓reduceIte, hsub, backwardResetValueAux_succ, hback, hfn]

/-- For every elapsed age $t \in \mathbb{N}$, $\widetilde{J}_{J_0}(x, t) \le J_0 + \bar{s}(x, t)$.
-/
lemma backwardResetValue_le_add_expectedResetCost (μ : Measure W) (k : ℕ) (γ : ℝ)
    (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ)
    (J₀ : ℝ) (x : X) (t : ℕ) :
    backwardResetValue μ k γ U₀ h g s J₀ x t ≤ J₀ + expectedResetCost μ s x t := by
  by_cases ht : t < k
  · rw [backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ ht]; exact min_le_left _ _
  · rw [backwardResetValue_of_ge _ _ _ _ _ _ _ _ _ (Nat.le_of_not_lt ht)]

/-- Uniform upper bound $\widetilde{J}_{J_0}(x, t) \le |J_0| + C$ for any expectation bound
$C \ge 0$ on reset costs. -/
theorem backwardResetValue_le_abs_add {μ : Measure W} {S : Set X} {k : ℕ} {γ : ℝ}
    {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}
    {C : ℝ} (hs_bnd : ∀ x ∈ S, ∀ t ≤ k,
      Integrable (fun w : W ↦ s x t w) μ ∧ (∫ w : W, s x t w ∂μ) ≤ C)
    (J₀ : ℝ) {x : X} (hx : x ∈ S) {t : ℕ} (ht : t ≤ k) :
    backwardResetValue μ k γ U₀ h g s J₀ x t ≤ |J₀| + C :=
  le_trans (backwardResetValue_le_add_expectedResetCost μ k γ U₀ h g s J₀ x t)
    (add_le_add (le_abs_self J₀) (hs_bnd x hx t ht).2)

/-- Scalar reset Bellman map
$\Psi(J_0) = (\mathcal{T}_0 \widetilde{J}_{J_0}(\cdot, 1))(\zeta, 0)$. -/
noncomputable def resetScalarMap (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (J₀ : ℝ) : ℝ :=
  noResetBellmanOp μ γ U₀ h g (fun y ↦ backwardResetValue μ k γ U₀ h g s J₀ y 1) ζ 0

/-- Evaluation formula for `resetScalarMap`. -/
@[simp, grind =]
lemma resetScalarMap_apply (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (J₀ : ℝ) :
    resetScalarMap μ ζ k γ U₀ h g s J₀ =
      noResetBellmanOp μ γ U₀ h g (fun y ↦ backwardResetValue μ k γ U₀ h g s J₀ y 1) ζ 0 := rfl

/-- Subspace-measurability of the backward value functions $x \mapsto \widetilde{J}_{J_0}(x, t)$
on $S$ for all $J_0 \in \mathbb{R}$ and $1 \le t \le k$. -/
def HasMeasurableBackwardValue [MeasurableSpace X] (μ : Measure W) (S : Set X) (k : ℕ) (γ : ℝ)
    (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) : Prop :=
  ∀ J₀ : ℝ, ∀ t, 1 ≤ t → t ≤ k →
    Measurable (fun x : S ↦ backwardResetValue μ k γ U₀ h g s J₀ x.1 t)

/-- Characterization of `HasMeasurableBackwardValue`. -/
lemma hasMeasurableBackwardValue_iff [MeasurableSpace X] {μ : Measure W} {S : Set X} {k : ℕ}
    {γ : ℝ} {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ}
    {s : X → ℕ → W → ℝ} :
    HasMeasurableBackwardValue μ S k γ U₀ h g s ↔
      ∀ J₀ : ℝ, ∀ t, 1 ≤ t → t ≤ k →
        Measurable (fun x : S ↦ backwardResetValue μ k γ U₀ h g s J₀ x.1 t) := Iff.rfl

/-- Canonical optimal post-reset scalar $J_0^* \in \mathbb{R}$ selected as the fixed point of
`resetScalarMap` when one exists (and `0` otherwise). -/
noncomputable def optimalResetScalar (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ)
    (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) : ℝ := by
  classical
  exact if hex : ∃ v : ℝ, resetScalarMap μ ζ k γ U₀ h g s v = v then Classical.choose hex else 0

/-- Optimal state-age value function $J(x, t) = \widetilde{J}_{J_0^*}(x, t)$. -/
noncomputable def optimalResetValue (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ)
    (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) (x : X) (t : ℕ) : ℝ :=
  backwardResetValue μ k γ U₀ h g s (optimalResetScalar μ ζ k γ U₀ h g s) x t

/-- Definitional formula for `optimalResetValue`. -/
lemma optimalResetValue_def (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (x : X) (t : ℕ) :
    optimalResetValue μ ζ k γ U₀ h g s x t =
      backwardResetValue μ k γ U₀ h g s (optimalResetScalar μ ζ k γ U₀ h g s) x t := rfl

/-- A stationary Markov reset policy $\pi^*$ is Bellman-optimal on $S$ if it is admissible on $S$
and attains exact one-step Bellman equality for `optimalResetValue` at every $(x, t) \in S \times
\{0, \dots, k\}$. -/
def IsBellmanOptimalResetPolicy [MeasurableSpace X] [MeasurableSpace U] (μ : Measure W)
    (S : Set X) (ζ : X) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X)
    (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (π : StationaryResetPolicy X U) : Prop :=
  IsAdmissibleStationaryResetPolicy S ζ k U₀ π ∧
    ∀ x ∈ S, ∀ t ≤ k,
      (if π.reset x t then expectedResetCost μ s x t else 0) +
        resetBellmanQ μ γ h g
          (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (pseudoAge t (π.reset x t) + 1))
          (pseudoState ζ x (π.reset x t)) (pseudoAge t (π.reset x t)) (π.control x t) =
        optimalResetValue μ ζ k γ U₀ h g s x t

/-- Characterization of `IsBellmanOptimalResetPolicy`. -/
lemma isBellmanOptimalResetPolicy_iff [MeasurableSpace X] [MeasurableSpace U] {μ : Measure W}
    {S : Set X} {ζ : X} {k : ℕ} {γ : ℝ} {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X}
    {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ} {π : StationaryResetPolicy X U} :
    IsBellmanOptimalResetPolicy μ S ζ k γ U₀ h g s π ↔
      IsAdmissibleStationaryResetPolicy S ζ k U₀ π ∧
        ∀ x ∈ S, ∀ t ≤ k,
          (if π.reset x t then expectedResetCost μ s x t else 0) +
            resetBellmanQ μ γ h g
              (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (pseudoAge t (π.reset x t) + 1))
              (pseudoState ζ x (π.reset x t)) (pseudoAge t (π.reset x t)) (π.control x t) =
            optimalResetValue μ ζ k γ U₀ h g s x t := Iff.rfl

end BellmanDefinitions

section BackwardRegularityAndContraction

open MeasureTheory

variable {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
variable {μ : Measure W} [IsProbabilityMeasure μ] {S : Set X} {ζ : X} {k : ℕ} {γ : ℝ}
  {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}

/-- Integrability of $w \mapsto V(h(\xi, \tau, u, w))$ under a probability measure $\mu$ whenever
$V$ is subspace-measurable and bounded on $S$. -/
lemma integrable_transition_of_subspace_measurable_bounded
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) {V : X → ℝ}
    (hV_meas : Measurable (fun x : S ↦ V x.1)) {M : ℝ} (hV_bnd : ∀ y ∈ S, |V y| ≤ M)
    {ξ : X} (hξ : ξ ∈ S) {τ : ℕ} (hτ : τ < k) {u : U} (hu : u ∈ U₀ ξ τ) :
    Integrable (fun w : W ↦ V (h ξ τ u w)) μ := by
  have hh_meas : Measurable (fun w : W ↦ h ξ τ u w) :=
    hm.1.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hsub : Measurable (fun w : W ↦ (⟨h ξ τ u w, hm.2.2.2.2.2.2 ξ hξ τ hτ u hu w⟩ : S)) :=
    hh_meas.subtype_mk
  refine Integrable.of_bound (hV_meas.comp hsub).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hV_bnd _ (hm.2.2.2.2.2.2 ξ hξ τ hτ u hu w)

/-- Pointwise lower and upper bounds $\min(J_0, 0) \le \widetilde{J}_{J_0}(x, t) \le |J_0| + C$
for all $x \in S$ and $t \le k$, with uniform bound $C \ge 0$ from `IsExpectationBoundedReset`. -/
lemma backwardResetValue_bounds_of_expectationBound (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) {C : ℝ} (hC : 0 ≤ C)
    (hg_bnd : ∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ,
      Integrable (fun w : W ↦ g ξ τ u w) μ ∧ (∫ w : W, g ξ τ u w ∂μ) ≤ C)
    (hs_bnd : ∀ x ∈ S, ∀ t ≤ k,
      Integrable (fun w : W ↦ s x t w) μ ∧ (∫ w : W, s x t w ∂μ) ≤ C)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ : ℝ) :
    ∀ m : ℕ, m ≤ k → ∀ x ∈ S,
      min J₀ 0 ≤ backwardResetValue μ k γ U₀ h g s J₀ x (k - m) ∧
        backwardResetValue μ k γ U₀ h g s J₀ x (k - m) ≤ |J₀| + C
  | 0, _, x, hx => by
    simp only [Nat.sub_zero, backwardResetValue_of_ge _ _ _ _ _ _ _ _ _ le_rfl]
    exact ⟨le_trans (min_le_left J₀ 0) (le_add_of_nonneg_right
      (expectedResetCost_nonneg hm.2.2.2.2.1 x k)),
      add_le_add (le_abs_self J₀) (hs_bnd x hx k le_rfl).2⟩
  | m + 1, hmle, x, hx => by
    have ht_lt : k - (m + 1) < k := by omega
    have hsucc : k - (m + 1) + 1 = k - m := by omega
    have ih := backwardResetValue_bounds_of_expectationBound hγ0 hγ1 hm hC hg_bnd hs_bnd hmv J₀ m
      (Nat.le_of_succ_le hmle)
    rw [backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ ht_lt]
    refine ⟨le_min (le_trans (min_le_left J₀ 0)
        (le_add_of_nonneg_right (expectedResetCost_nonneg hm.2.2.2.2.1 x _))) ?_,
      le_trans (min_le_left _ _) (add_le_add (le_abs_self J₀) (hs_bnd x hx _ (by omega)).2)⟩
    rw [noResetBellmanOp_apply]
    refine le_csInf ((hm.2.2.2.2.2.1 x hx _ ht_lt).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    have hV_bnd : ∀ y ∈ S, |backwardResetValue μ k γ U₀ h g s J₀ y (k - m)| ≤ |J₀| + C := by
      intro y hy
      have h1 : -|J₀| ≤ min J₀ 0 := le_min (neg_abs_le J₀) (neg_nonpos.mpr (abs_nonneg J₀))
      exact abs_le.mpr ⟨by linarith [(ih y hy).1], (ih y hy).2⟩
    have hV_int := integrable_transition_of_subspace_measurable_bounded (μ := μ) hm
      (V := fun y ↦ backwardResetValue μ k γ U₀ h g s J₀ y (k - m))
      (hmv J₀ (k - m) (by omega) (Nat.sub_le k m)) hV_bnd hx ht_lt hu
    have hsum_int : Integrable (fun w : W ↦ g x (k - (m + 1)) u w +
        γ * backwardResetValue μ k γ U₀ h g s J₀ (h x (k - (m + 1)) u w) (k - m)) μ :=
      (hg_bnd x hx _ ht_lt u hu).1.add (hV_int.const_mul γ)
    rw [resetBellmanQ_apply, hsucc, show min J₀ 0 = ∫ _ : W, min J₀ 0 ∂μ by simp]
    refine integral_mono (integrable_const _) hsum_int fun w ↦ ?_
    have hmin0 : min J₀ 0 ≤ 0 := min_le_right J₀ 0
    have hmul : min J₀ 0 ≤ γ * min J₀ 0 := by nlinarith
    nlinarith [(ih _ (hm.2.2.2.2.2.2 x hx _ ht_lt u hu w)).1,
      hm.2.2.2.1 x (k - (m + 1)) u w]

/-- Lower bound $-|J_0| \le \widetilde{J}_{J_0}(x, t)$ for all $x \in S$ and $t \le k$. -/
theorem neg_abs_le_backwardResetValue (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ : ℝ) {x : X} (hx : x ∈ S) {t : ℕ}
    (ht : t ≤ k) : -|J₀| ≤ backwardResetValue μ k γ U₀ h g s J₀ x t := by
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  have hlo := (backwardResetValue_bounds_of_expectationBound hγ0 hγ1 hm hC hg_bnd hs_bnd hmv J₀
    (k - t) (Nat.sub_le k t) x hx).1
  rw [show k - (k - t) = t by omega] at hlo
  exact le_trans (le_min (neg_abs_le J₀) (neg_nonpos.mpr (abs_nonneg J₀))) hlo

/-- Nonnegativity $0 \le \widetilde{J}_{J_0}(x, t)$ whenever $0 \le J_0$, $x \in S$, and $t \le k$.
-/
theorem backwardResetValue_nonneg (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {J₀ : ℝ} (hJ₀ : 0 ≤ J₀) {x : X}
    (hx : x ∈ S) {t : ℕ} (ht : t ≤ k) :
    0 ≤ backwardResetValue μ k γ U₀ h g s J₀ x t := by
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  have hlo := (backwardResetValue_bounds_of_expectationBound hγ0 hγ1 hm hC hg_bnd hs_bnd hmv J₀
    (k - t) (Nat.sub_le k t) x hx).1
  rwa [show k - (k - t) = t by omega, min_eq_right hJ₀] at hlo

/-- $\mu$-integrability of $w \mapsto \widetilde{J}_{J_0}(h(\xi, \tau, u, w), \tau + 1)$ for
$\xi \in S$, $\tau < k$, and $u \in \mathcal{U}_0(\xi, \tau)$. -/
lemma integrable_backwardResetValue_transition (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ : ℝ) {ξ : X} (hξ : ξ ∈ S) {τ : ℕ}
    (hτ : τ < k) {u : U} (hu : u ∈ U₀ ξ τ) :
    Integrable (fun w : W ↦ backwardResetValue μ k γ U₀ h g s J₀ (h ξ τ u w) (τ + 1)) μ := by
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  refine integrable_transition_of_subspace_measurable_bounded hm
    (V := fun y ↦ backwardResetValue μ k γ U₀ h g s J₀ y (τ + 1))
    (hmv J₀ (τ + 1) (Nat.succ_le_succ (Nat.zero_le τ)) (Nat.succ_le_of_lt hτ))
    (M := |J₀| + C) (fun y hy ↦ abs_le.mpr ⟨?_, ?_⟩) hξ hτ hu
  · linarith [neg_abs_le_backwardResetValue hγ0 hγ1 hm ⟨C, hC, hg_bnd, hs_bnd⟩ hmv J₀ hy
      (Nat.succ_le_of_lt hτ)]
  · exact backwardResetValue_le_abs_add hs_bnd J₀ hy (Nat.succ_le_of_lt hτ)

/-- $\mu$-integrability of the one-step Bellman integrand
$w \mapsto g(\xi, \tau, u, w) + \gamma \widetilde{J}_{J_0}(h(\xi, \tau, u, w), \tau + 1)$. -/
lemma integrable_resetBellmanQ_backward (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ : ℝ) {ξ : X} (hξ : ξ ∈ S) {τ : ℕ}
    (hτ : τ < k) {u : U} (hu : u ∈ U₀ ξ τ) :
    Integrable (fun w : W ↦ g ξ τ u w +
      γ * backwardResetValue μ k γ U₀ h g s J₀ (h ξ τ u w) (τ + 1)) μ := by
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  exact (hg_bnd ξ hξ τ hτ u hu).1.add
    ((integrable_backwardResetValue_transition hγ0 hγ1 hm ⟨C, hC, hg_bnd, hs_bnd⟩ hmv J₀ hξ hτ
      hu).const_mul γ)

/-- Uniform lower boundedness of the feasible action $Q$-values for `backwardResetValue`. -/
lemma bddBelow_resetBellmanQ_backward (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ : ℝ) {ξ : X} (hξ : ξ ∈ S) {τ : ℕ}
    (hτ : τ < k) :
    BddBelow ((fun u ↦ resetBellmanQ μ γ h g
      (fun y ↦ backwardResetValue μ k γ U₀ h g s J₀ y (τ + 1)) ξ τ u) '' U₀ ξ τ) := by
  refine ⟨-|J₀|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rw [resetBellmanQ_apply, show -|J₀| = ∫ _ : W, -|J₀| ∂μ by simp]
  refine integral_mono (integrable_const _)
    (integrable_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀ hξ hτ hu) fun w ↦ ?_
  have hlo := neg_abs_le_backwardResetValue hγ0 hγ1 hm hb hmv J₀
    (hm.2.2.2.2.2.2 ξ hξ τ hτ u hu w) (Nat.succ_le_of_lt hτ)
  have hmul : -|J₀| ≤ γ * (-|J₀|) := by nlinarith [abs_nonneg J₀]
  nlinarith [hm.2.2.2.1 ξ τ u w]

private lemma backwardResetValue_mono_aux (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {J₀ J₀' : ℝ} (hle : J₀ ≤ J₀') :
    ∀ m : ℕ, m ≤ k → ∀ x ∈ S,
      backwardResetValue μ k γ U₀ h g s J₀ x (k - m) ≤
        backwardResetValue μ k γ U₀ h g s J₀' x (k - m)
  | 0, _, x, _ => by
    simp only [Nat.sub_zero, backwardResetValue_of_ge _ _ _ _ _ _ _ _ _ le_rfl]; linarith
  | m + 1, hmle, x, hx => by
    have ht_lt : k - (m + 1) < k := by omega
    have hsucc : k - (m + 1) + 1 = k - m := by omega
    have ih := backwardResetValue_mono_aux hγ0 hγ1 hm hb hmv hle m (Nat.le_of_succ_le hmle)
    rw [backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ ht_lt,
      backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ ht_lt]
    refine min_le_min (by linarith) (le_csInf ((hm.2.2.2.2.2.1 x hx _ ht_lt).image _) ?_)
    rintro _ ⟨u, hu, rfl⟩
    refine le_trans (csInf_le (bddBelow_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀ hx ht_lt)
      ⟨u, hu, rfl⟩) (integral_mono
        (integrable_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀ hx ht_lt hu)
        (integrable_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀' hx ht_lt hu) fun w ↦ ?_)
    dsimp only; rw [hsucc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ih _ (hm.2.2.2.2.2.2 x hx _ ht_lt u hu w)) hγ0)

/-- Monotonicity of $J_0 \mapsto \widetilde{J}_{J_0}(x, t)$ on $\mathbb{R}$ for $x \in S$ and
$t \le k$. -/
theorem monotone_backwardResetValue (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {x : X} (hx : x ∈ S) {t : ℕ}
    (ht : t ≤ k) : Monotone (fun J₀ : ℝ ↦ backwardResetValue μ k γ U₀ h g s J₀ x t) := by
  intro J₀ J₀' hle
  simpa only [show k - (k - t) = t by omega] using
    backwardResetValue_mono_aux hγ0 hγ1 hm hb hmv hle (k - t) (Nat.sub_le k t) x hx

private lemma resetBellmanQ_backward_le_add (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {ξ : X} (hξ : ξ ∈ S) {τ : ℕ}
    (hτ : τ < k) {u : U} (hu : u ∈ U₀ ξ τ) {J₀ J₀' d : ℝ}
    (hd : ∀ y ∈ S, backwardResetValue μ k γ U₀ h g s J₀ y (τ + 1) ≤
      backwardResetValue μ k γ U₀ h g s J₀' y (τ + 1) + d) :
    resetBellmanQ μ γ h g (fun y ↦ backwardResetValue μ k γ U₀ h g s J₀ y (τ + 1)) ξ τ u ≤
      resetBellmanQ μ γ h g (fun y ↦ backwardResetValue μ k γ U₀ h g s J₀' y (τ + 1)) ξ τ u +
        γ * d := by
  have h1 := integrable_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀ hξ hτ hu
  have h2 := integrable_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀' hξ hτ hu
  have hadd : resetBellmanQ μ γ h g
        (fun y ↦ backwardResetValue μ k γ U₀ h g s J₀' y (τ + 1)) ξ τ u + γ * d =
      ∫ w, ((g ξ τ u w + γ * backwardResetValue μ k γ U₀ h g s J₀' (h ξ τ u w) (τ + 1)) +
        γ * d) ∂μ := by
    rw [integral_add h2 (integrable_const _)]; simp [resetBellmanQ_apply]
  rw [hadd, resetBellmanQ_apply]
  exact integral_mono h1 (h2.add (integrable_const _)) fun w ↦ by
    nlinarith [hd _ (hm.2.2.2.2.2.2 ξ hξ τ hτ u hu w)]

private lemma backwardResetValue_lip_aux (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ J₀' : ℝ) :
    ∀ m : ℕ, m ≤ k → ∀ x ∈ S,
      backwardResetValue μ k γ U₀ h g s J₀ x (k - m) ≤
        backwardResetValue μ k γ U₀ h g s J₀' x (k - m) + |J₀ - J₀'|
  | 0, _, x, _ => by
    simp only [Nat.sub_zero, backwardResetValue_of_ge _ _ _ _ _ _ _ _ _ le_rfl]
    linarith [le_abs_self (J₀ - J₀')]
  | m + 1, hmle, x, hx => by
    have ht_lt : k - (m + 1) < k := by omega
    have hsucc : k - (m + 1) + 1 = k - m := by omega
    have ih := backwardResetValue_lip_aux hγ0 hγ1 hm hb hmv J₀ J₀' m (Nat.le_of_succ_le hmle)
    rw [backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ ht_lt,
      backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ ht_lt, min_add]
    refine min_le_min (by linarith [le_abs_self (J₀ - J₀')]) ?_
    rw [noResetBellmanOp_apply, noResetBellmanOp_apply, ← sub_le_iff_le_add]
    refine le_csInf ((hm.2.2.2.2.2.1 x hx _ ht_lt).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [sub_le_iff_le_add]
    have hq := resetBellmanQ_backward_le_add hγ0 hγ1 hm hb hmv hx ht_lt hu
      (J₀ := J₀) (J₀' := J₀') (d := |J₀ - J₀'|) (fun y hy ↦ by rw [hsucc]; exact ih y hy)
    have hinf := csInf_le (bddBelow_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀ hx ht_lt)
      ⟨u, hu, rfl⟩
    dsimp only at hinf ⊢
    nlinarith [abs_nonneg (J₀ - J₀')]

/-- $1$-Lipschitzness of $J_0 \mapsto \widetilde{J}_{J_0}(x, t)$ on $\mathbb{R}$ for $x \in S$
and $t \le k$. -/
theorem abs_backwardResetValue_sub_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {x : X} (hx : x ∈ S) {t : ℕ}
    (ht : t ≤ k) (J₀ J₀' : ℝ) :
    |backwardResetValue μ k γ U₀ h g s J₀ x t - backwardResetValue μ k γ U₀ h g s J₀' x t| ≤
      |J₀ - J₀'| := by
  have h1 := backwardResetValue_lip_aux hγ0 hγ1 hm hb hmv J₀ J₀' (k - t) (Nat.sub_le k t) x hx
  have h2 := backwardResetValue_lip_aux hγ0 hγ1 hm hb hmv J₀' J₀ (k - t) (Nat.sub_le k t) x hx
  rw [show k - (k - t) = t by omega] at h1 h2
  rw [abs_sub_comm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Monotonicity of the scalar reset map $\Psi$ on $\mathbb{R}$. -/
theorem monotone_resetScalarMap (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    Monotone (resetScalarMap μ ζ k γ U₀ h g s) := by
  intro J₀ J₀' hle
  have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  refine le_csInf ((hm.2.2.2.2.2.1 ζ hζ 0 hk0).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  refine le_trans (csInf_le (bddBelow_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀ hζ hk0)
    ⟨u, hu, rfl⟩) (integral_mono
      (integrable_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀ hζ hk0 hu)
      (integrable_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀' hζ hk0 hu) fun w ↦ ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (monotone_backwardResetValue hγ0 hγ1 hm hb hmv (hm.2.2.2.2.2.2 ζ hζ 0 hk0 u hu w) hk hle) hγ0)

/-- $\gamma$-contractivity of the scalar reset map $\Psi$ on $\mathbb{R}$. -/
theorem contractingWith_resetScalarMap (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    ContractingWith ⟨γ, hγ0⟩ (resetScalarMap μ ζ k γ U₀ h g s) := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hstep : ∀ J₀ J₀' : ℝ,
      resetScalarMap μ ζ k γ U₀ h g s J₀ ≤
        resetScalarMap μ ζ k γ U₀ h g s J₀' + γ * |J₀ - J₀'| := by
    intro J₀ J₀'
    rw [resetScalarMap_apply, resetScalarMap_apply, noResetBellmanOp_apply,
      noResetBellmanOp_apply, ← sub_le_iff_le_add]
    refine le_csInf ((hm.2.2.2.2.2.1 ζ hζ 0 hk0).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [sub_le_iff_le_add]
    have hinf := csInf_le (bddBelow_resetBellmanQ_backward hγ0 hγ1 hm hb hmv J₀ hζ hk0)
      ⟨u, hu, rfl⟩
    have hq := resetBellmanQ_backward_le_add hγ0 hγ1 hm hb hmv hζ hk0 hu
      (J₀ := J₀) (J₀' := J₀') (d := |J₀ - J₀'|) (fun y hy ↦ by
        have hlip := abs_backwardResetValue_sub_le hγ0 hγ1 hm hb hmv hy hk J₀ J₀'
        linarith [(abs_sub_le_iff.mp hlip).1])
    dsimp only at hinf ⊢
    exact le_trans hinf hq
  refine ⟨by exact_mod_cast hγ1, lipschitzWith_iff_dist_le_mul.mpr fun J₀ J₀' ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change |resetScalarMap μ ζ k γ U₀ h g s J₀ - resetScalarMap μ ζ k γ U₀ h g s J₀'| ≤
    γ * |J₀ - J₀'|
  have h1 := hstep J₀ J₀'
  have h2 := hstep J₀' J₀
  rw [abs_sub_comm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Fixed-point equation $\Psi(J_0^*) = J_0^*$ for `optimalResetScalar`. -/
theorem resetScalarMap_optimalResetScalar (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    resetScalarMap μ ζ k γ U₀ h g s (optimalResetScalar μ ζ k γ U₀ h g s) =
      optimalResetScalar μ ζ k γ U₀ h g s := by
  have hc := contractingWith_resetScalarMap hζ hk hγ0 hγ1 hm hb hmv
  have hex : ∃ v : ℝ, resetScalarMap μ ζ k γ U₀ h g s v = v :=
    ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt⟩
  rw [optimalResetScalar]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Uniqueness of the fixed point of `resetScalarMap`. -/
theorem eq_optimalResetScalar_of_isFixedPt (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {v : ℝ}
    (hv : resetScalarMap μ ζ k γ U₀ h g s v = v) :
    v = optimalResetScalar μ ζ k γ U₀ h g s :=
  (contractingWith_resetScalarMap hζ hk hγ0 hγ1 hm hb hmv).fixedPoint_unique' hv
    (resetScalarMap_optimalResetScalar hζ hk hγ0 hγ1 hm hb hmv)

/-- Existence and uniqueness of the fixed point of `resetScalarMap` on $\mathbb{R}$. -/
theorem existsUnique_fixedPt_resetScalarMap (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    ∃! v : ℝ, resetScalarMap μ ζ k γ U₀ h g s v = v :=
  ⟨optimalResetScalar μ ζ k γ U₀ h g s, resetScalarMap_optimalResetScalar hζ hk hγ0 hγ1 hm hb hmv,
    fun _ hv ↦ eq_optimalResetScalar_of_isFixedPt hζ hk hγ0 hγ1 hm hb hmv hv⟩

/-- Nonnegativity $0 \le J_0^*$ of `optimalResetScalar`. -/
theorem optimalResetScalar_nonneg (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    0 ≤ optimalResetScalar μ ζ k γ U₀ h g s := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hΨ0 : 0 ≤ resetScalarMap μ ζ k γ U₀ h g s 0 := by
    refine le_csInf ((hm.2.2.2.2.2.1 ζ hζ 0 hk0).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact integral_nonneg fun w ↦ add_nonneg (hm.2.2.2.1 _ _ _ _)
      (mul_nonneg hγ0 (backwardResetValue_nonneg hγ0 hγ1 hm hb hmv le_rfl
        (hm.2.2.2.2.2.2 ζ hζ 0 hk0 u hu w) hk))
  by_contra hlt
  push Not at hlt
  set J₀ := optimalResetScalar μ ζ k γ U₀ h g s
  have hfix := resetScalarMap_optimalResetScalar hζ hk hγ0 hγ1 hm hb hmv
  have hdist := (contractingWith_resetScalarMap hζ hk hγ0 hγ1 hm hb hmv).dist_le_mul 0 J₀
  rw [Real.dist_eq, Real.dist_eq, hfix, zero_sub, abs_neg, abs_of_neg hlt] at hdist
  have h1 : resetScalarMap μ ζ k γ U₀ h g s 0 - J₀ ≤ γ * -J₀ :=
    le_trans (le_abs_self _) hdist
  nlinarith

/-- Convergence of Picard iterates $\Psi^{[n]}(J_0) \to J_0^*$ for every $J_0 \in \mathbb{R}$. -/
theorem tendsto_iterate_resetScalarMap (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (resetScalarMap μ ζ k γ U₀ h g s)^[n] J₀) Filter.atTop
      (nhds (optimalResetScalar μ ζ k γ U₀ h g s)) := by
  have hc := contractingWith_resetScalarMap hζ hk hγ0 hγ1 hm hb hmv
  rw [← eq_optimalResetScalar_of_isFixedPt hζ hk hγ0 hγ1 hm hb hmv hc.fixedPoint_isFixedPt]
  exact hc.tendsto_iterate_fixedPoint J₀

end BackwardRegularityAndContraction

section CoupledBellmanAndVerification

open MeasureTheory

variable {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
variable {μ : Measure W} [IsProbabilityMeasure μ] {S : Set X} {ζ : X} {k : ℕ} {γ : ℝ}
  {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}

/-- Nonnegativity $0 \le J(x, t)$ for all $x \in S$ and $t \le k$. -/
theorem optimalResetValue_nonneg (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {x : X} (hx : x ∈ S) {t : ℕ}
    (ht : t ≤ k) : 0 ≤ optimalResetValue μ ζ k γ U₀ h g s x t :=
  backwardResetValue_nonneg hγ0 hγ1 hm hb hmv
    (optimalResetScalar_nonneg hζ hk hγ0 hγ1 hm hb hmv) hx ht

/-- Post-reset anchor identity $J(\zeta, 0) = J_0^*$, requiring only $\bar{s}(\zeta, 0) \ge 0$. -/
theorem optimalResetValue_reset_zero (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    optimalResetValue μ ζ k γ U₀ h g s ζ 0 = optimalResetScalar μ ζ k γ U₀ h g s := by
  rw [optimalResetValue_def,
    backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)]
  change min (optimalResetScalar μ ζ k γ U₀ h g s + expectedResetCost μ s ζ 0)
      (resetScalarMap μ ζ k γ U₀ h g s (optimalResetScalar μ ζ k γ U₀ h g s)) =
    optimalResetScalar μ ζ k γ U₀ h g s
  rw [resetScalarMap_optimalResetScalar hζ hk hγ0 hγ1 hm hb hmv]
  exact min_eq_right (le_add_of_nonneg_right (expectedResetCost_nonneg hm.2.2.2.2.1 ζ 0))

/-- Mandatory-reset horizon equation $J(x, k) = J(\zeta, 0) + \bar{s}(x, k)$. -/
theorem optimalResetValue_horizon (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (x : X) :
    optimalResetValue μ ζ k γ U₀ h g s x k =
      optimalResetValue μ ζ k γ U₀ h g s ζ 0 + expectedResetCost μ s x k := by
  rw [optimalResetValue_reset_zero hζ hk hγ0 hγ1 hm hb hmv, optimalResetValue_def,
    backwardResetValue_of_ge _ _ _ _ _ _ _ _ _ le_rfl]

/-- Post-reset Bellman equation $J(\zeta, 0) = (\mathcal{T}_0 J(\cdot, 1))(\zeta, 0)$. -/
theorem optimalResetValue_reset_bellman (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    optimalResetValue μ ζ k γ U₀ h g s ζ 0 =
      noResetBellmanOp μ γ U₀ h g
        (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y 1) ζ 0 := by
  rw [optimalResetValue_reset_zero hζ hk hγ0 hγ1 hm hb hmv]
  exact (resetScalarMap_optimalResetScalar hζ hk hγ0 hγ1 hm hb hmv).symm

/-- Coupled Bellman equation for $0 \le t < k$:
$J(x, t) = \min\bigl(J(\zeta, 0) + \bar{s}(x, t), (\mathcal{T}_0 J(\cdot, t + 1))(x, t)\bigr)$. -/
theorem optimalResetValue_bellman_of_lt (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (x : X) {t : ℕ} (ht : t < k) :
    optimalResetValue μ ζ k γ U₀ h g s x t =
      min (optimalResetValue μ ζ k γ U₀ h g s ζ 0 + expectedResetCost μ s x t)
        (noResetBellmanOp μ γ U₀ h g
          (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (t + 1)) x t) := by
  rw [optimalResetValue_reset_zero hζ hk hγ0 hγ1 hm hb hmv, optimalResetValue_def,
    backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ ht]
  rfl

/-- One-step Bellman inequality for `optimalResetValue` at any feasible decision $(r, u)$. -/
lemma optimalResetValue_le_oneStep (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {x : X} (hx : x ∈ S) {t : ℕ}
    (r : Bool) {u : U} (hτ : pseudoAge t r < k) (hu : u ∈ U₀ (pseudoState ζ x r) (pseudoAge t r)) :
    optimalResetValue μ ζ k γ U₀ h g s x t ≤
      (if r then expectedResetCost μ s x t else 0) +
        resetBellmanQ μ γ h g
          (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (pseudoAge t r + 1))
          (pseudoState ζ x r) (pseudoAge t r) u := by
  cases r with
  | true =>
    simp only [pseudoState_true, pseudoAge_true, ↓reduceIte] at hu ⊢
    have hq : optimalResetValue μ ζ k γ U₀ h g s ζ 0 ≤
        resetBellmanQ μ γ h g (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y 1) ζ 0 u := by
      rw [optimalResetValue_reset_bellman hζ hk hγ0 hγ1 hm hb hmv, noResetBellmanOp_apply]
      exact csInf_le (bddBelow_resetBellmanQ_backward hγ0 hγ1 hm hb hmv _ hζ
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)) ⟨u, hu, rfl⟩
    have hle : optimalResetValue μ ζ k γ U₀ h g s x t ≤
        optimalResetValue μ ζ k γ U₀ h g s ζ 0 + expectedResetCost μ s x t := by
      rw [optimalResetValue_reset_zero hζ hk hγ0 hγ1 hm hb hmv]
      exact backwardResetValue_le_add_expectedResetCost μ k γ U₀ h g s _ x t
    linarith
  | false =>
    simp only [pseudoState_false, pseudoAge_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      at hτ hu ⊢
    rw [optimalResetValue_bellman_of_lt hζ hk hγ0 hγ1 hm hb hmv x hτ]
    exact le_trans (min_le_right _ _)
      (csInf_le (bddBelow_resetBellmanQ_backward hγ0 hγ1 hm hb hmv _ hx hτ) ⟨u, hu, rfl⟩)

private lemma oneStep_cost_add_integral_eq (hζ : ζ ∈ S) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {π : CausalResetPolicy X U W} {x₀ : X}
    (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) :
    (if π.reset x₀ t₀ 0 Fin.elim0 then expectedResetCost μ s x₀ t₀ else 0) +
        resetBellmanQ μ γ h g
          (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1))
          (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) =
      expectedEpochCost μ ζ h g s 0 π x₀ t₀ +
        γ * ∫ w₀, optimalResetValue μ ζ k γ U₀ h g s
          (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) ∂μ := by
  set r₀ := π.reset x₀ t₀ 0 Fin.elim0
  set u₀ := π.control x₀ t₀ 0 Fin.elim0
  have hτ : pseudoAge t₀ r₀ < k := ((ha 0).2.2 Fin.elim0).2.1
  have hu : u₀ ∈ U₀ (pseudoState ζ x₀ r₀) (pseudoAge t₀ r₀) := ((ha 0).2.2 Fin.elim0).2.2
  have ht₀ : t₀ ≤ k := ((ha 0).2.2 Fin.elim0).1
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  have hg_int : Integrable (fun w₀ ↦ g (pseudoState ζ x₀ r₀) (pseudoAge t₀ r₀) u₀ w₀) μ :=
    (hg_bnd _ (pseudoState_mem hζ hx₀ r₀) _ hτ _ hu).1
  have hV_int : Integrable (fun w₀ ↦ γ * optimalResetValue μ ζ k γ U₀ h g s
      (h (pseudoState ζ x₀ r₀) (pseudoAge t₀ r₀) u₀ w₀) (pseudoAge t₀ r₀ + 1)) μ :=
    (integrable_backwardResetValue_transition hγ0 hγ1 hm ⟨C, hC, hg_bnd, hs_bnd⟩ hmv
      (optimalResetScalar μ ζ k γ U₀ h g s) (pseudoState_mem hζ hx₀ r₀) hτ hu).const_mul γ
  have hr_int : Integrable (fun w₀ ↦ if r₀ then s x₀ t₀ w₀ else 0) μ := by
    cases r₀ <;> [exact integrable_const 0; exact (hs_bnd x₀ hx₀ t₀ ht₀).1]
  have hr_eq : (∫ w₀, (if r₀ then s x₀ t₀ w₀ else 0) ∂μ) =
      if r₀ then expectedResetCost μ s x₀ t₀ else 0 := by
    cases r₀ <;> simp [expectedResetCost_apply]
  rw [resetBellmanQ_apply, expectedEpochCost_zero, integral_add hg_int hV_int,
    integral_add hg_int hr_int, integral_const_mul, hr_eq]
  ring

private lemma integrable_expectedFiniteResetCost_shift (hζ : ζ ∈ S)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) (N : ℕ) :
    Integrable (fun w₀ : W ↦
      expectedFiniteResetCost μ ζ γ h g s N (π.shift x₀ t₀ w₀)
        (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
        (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1)) μ := by
  have hint_sum : Integrable (fun w₀ : W ↦
      ∑ m ∈ Finset.range N, γ ^ m *
        expectedEpochCost μ ζ h g s m (π.shift x₀ t₀ w₀)
          (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1)) μ :=
    integrable_finsetSum _ fun m _ ↦
      (integrable_expectedEpochCost_shift hζ hm hb hx₀ ha m).const_mul (γ ^ m)
  exact hint_sum.congr (Filter.Eventually.of_forall fun w₀ ↦
    (expectedFiniteResetCost_eq_sum_at hζ γ hm hb N (ha.step_mem hζ hm hx₀ w₀) (ha.shift w₀)).symm)

private lemma optimalResetValue_le_expectedFiniteResetCost_add (hζ : ζ ∈ S) (hk : 1 ≤ k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s) {C : ℝ} (hC : 0 ≤ C)
    (hg_bnd : ∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ,
      Integrable (fun w : W ↦ g ξ τ u w) μ ∧ (∫ w : W, g ξ τ u w ∂μ) ≤ C)
    (hs_bnd : ∀ x ∈ S, ∀ t ≤ k,
      Integrable (fun w : W ↦ s x t w) μ ∧ (∫ w : W, s x t w ∂μ) ≤ C)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    ∀ (N : ℕ) {π : CausalResetPolicy X U W} {x₀ : X} (_ : x₀ ∈ S) {t₀ : ℕ} (_ : t₀ ≤ k)
      (_ : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀),
      optimalResetValue μ ζ k γ U₀ h g s x₀ t₀ ≤
        expectedFiniteResetCost μ ζ γ h g s N π x₀ t₀ +
          γ ^ N * (|optimalResetScalar μ ζ k γ U₀ h g s| + C)
  | 0, _, _, hx₀, _, ht₀, _ => by
    simp only [expectedFiniteResetCost_zero, pow_zero, one_mul, zero_add, optimalResetValue_def]
    exact backwardResetValue_le_abs_add hs_bnd _ hx₀ ht₀
  | N + 1, π, x₀, hx₀, t₀, _, ha => by
    have hb : IsExpectationBoundedReset μ S k U₀ g s := ⟨C, hC, hg_bnd, hs_bnd⟩
    have hτ : pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) < k := ((ha 0).2.2 Fin.elim0).2.1
    have hu := ((ha 0).2.2 Fin.elim0).2.2
    have h1 := optimalResetValue_le_oneStep hζ hk hγ0 hγ1 hm hb hmv hx₀ _ hτ hu
    rw [oneStep_cost_add_integral_eq hζ hγ0 hγ1 hm hb hmv hx₀ ha] at h1
    have hV_int : Integrable (fun w₀ ↦ optimalResetValue μ ζ k γ U₀ h g s
        (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
        (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1)) μ :=
      integrable_backwardResetValue_transition hγ0 hγ1 hm hb hmv _
        (pseudoState_mem hζ hx₀ _) hτ hu
    have hF_int := integrable_expectedFiniteResetCost_shift (γ := γ) hζ hm hb hx₀ ha N
    have hadd : (∫ w₀, expectedFiniteResetCost μ ζ γ h g s N (π.shift x₀ t₀ w₀)
            (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
              (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) ∂μ) +
          γ ^ N * (|optimalResetScalar μ ζ k γ U₀ h g s| + C) =
        ∫ w₀, (expectedFiniteResetCost μ ζ γ h g s N (π.shift x₀ t₀ w₀)
            (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
              (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) +
          γ ^ N * (|optimalResetScalar μ ζ k γ U₀ h g s| + C)) ∂μ := by
      rw [integral_add hF_int (integrable_const _)]; simp
    have hint_le : (∫ w₀, optimalResetValue μ ζ k γ U₀ h g s
          (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) ∂μ) ≤
        (∫ w₀, expectedFiniteResetCost μ ζ γ h g s N (π.shift x₀ t₀ w₀)
            (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
              (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) ∂μ) +
          γ ^ N * (|optimalResetScalar μ ζ k γ U₀ h g s| + C) := by
      rw [hadd]
      exact integral_mono hV_int (hF_int.add (integrable_const _)) fun w₀ ↦
        optimalResetValue_le_expectedFiniteResetCost_add hζ hk hγ0 hγ1 hm hC hg_bnd hs_bnd hmv
          N (ha.step_mem hζ hm hx₀ w₀) (Nat.succ_le_of_lt hτ) (ha.shift w₀)
    rw [expectedFiniteResetCost_succ, pow_succ']
    nlinarith

/-- Universal lower bound $J(x_0, t_0) \le J_\pi(x_0, t_0)$ over all admissible causal policies
$\pi$, all $x_0 \in S$, and all $t_0 \le k$. -/
theorem optimalResetValue_le_expectedInfiniteResetCost (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {π : CausalResetPolicy X U W}
    (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π) {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ht₀ : t₀ ≤ k) :
    optimalResetValue μ ζ k γ U₀ h g s x₀ t₀ ≤
      expectedInfiniteResetCost μ ζ γ h g s π x₀ t₀ := by
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ expectedFiniteResetCost μ ζ γ h g s N π x₀ t₀ +
        γ ^ N * (|optimalResetScalar μ ζ k γ U₀ h g s| + C))
      Filter.atTop (nhds (expectedInfiniteResetCost μ ζ γ h g s π x₀ t₀ + 0)) :=
    (tendsto_expectedFiniteResetCost hζ hγ0 hγ1 hm ⟨C, hC, hg_bnd, hs_bnd⟩ hπ hx₀ ht₀).add
      (by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const
            (|optimalResetScalar μ ζ k γ U₀ h g s| + C))
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun N ↦
    optimalResetValue_le_expectedFiniteResetCost_add hζ hk hγ0 hγ1 hm hC hg_bnd hs_bnd hmv N
      hx₀ ht₀ (hπ x₀ hx₀ t₀ ht₀)

private lemma expectedFiniteResetCost_le_optimalResetValue_of_isBellmanOptimal (hζ : ζ ∈ S)
    (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {π : StationaryResetPolicy X U}
    (hopt : IsBellmanOptimalResetPolicy μ S ζ k γ U₀ h g s π) :
    ∀ (N : ℕ) {x₀ : X} (_ : x₀ ∈ S) {t₀ : ℕ} (_ : t₀ ≤ k),
      expectedFiniteResetCost μ ζ γ h g s N (CausalResetPolicy.ofStationary ζ h π) x₀ t₀ ≤
        optimalResetValue μ ζ k γ U₀ h g s x₀ t₀
  | 0, _, hx₀, _, ht₀ =>
    optimalResetValue_nonneg hζ hk hγ0 hγ1 hm hb hmv hx₀ ht₀
  | N + 1, x₀, hx₀, t₀, ht₀ => by
    have ha := hopt.1.isAdmissibleCausal hζ hk hm x₀ hx₀ t₀ ht₀
    have hτ := hopt.1.pseudoAge_lt hk hx₀ ht₀
    have hu := hopt.1.2.2.2 x₀ hx₀ t₀ ht₀
    have hV_int : Integrable (fun w₀ ↦ optimalResetValue μ ζ k γ U₀ h g s
        (h (pseudoState ζ x₀ (π.reset x₀ t₀)) (pseudoAge t₀ (π.reset x₀ t₀)) (π.control x₀ t₀) w₀)
        (pseudoAge t₀ (π.reset x₀ t₀) + 1)) μ :=
      integrable_backwardResetValue_transition hγ0 hγ1 hm hb hmv _
        (pseudoState_mem hζ hx₀ (π.reset x₀ t₀)) hτ hu
    have hF_int := integrable_expectedFiniteResetCost_shift (γ := γ) hζ hm hb hx₀ ha N
    have hbell := oneStep_cost_add_integral_eq hζ hγ0 hγ1 hm hb hmv hx₀ ha
    simp only [CausalResetPolicy.ofStationary_reset, CausalResetPolicy.ofStationary_control,
      stationaryResetRolloutFin_zero] at hbell hF_int
    rw [expectedFiniteResetCost_succ]
    simp only [CausalResetPolicy.ofStationary_reset, CausalResetPolicy.ofStationary_control,
      stationaryResetRolloutFin_zero]
    have hint_le := integral_mono hF_int hV_int fun w₀ ↦ by
      rw [expectedFiniteResetCost_shift_ofStationary_eq hζ hk γ hm hb hopt.1 hx₀ ht₀ w₀ N]
      exact expectedFiniteResetCost_le_optimalResetValue_of_isBellmanOptimal hζ hk hγ0 hγ1 hm hb
        hmv hopt N (hm.2.2.2.2.2.2 _ (pseudoState_mem hζ hx₀ _) _ hτ _ hu w₀)
        (Nat.succ_le_of_lt hτ)
    calc
      expectedEpochCost μ ζ h g s 0 (CausalResetPolicy.ofStationary ζ h π) x₀ t₀ +
          γ * ∫ w₀, expectedFiniteResetCost μ ζ γ h g s N
            ((CausalResetPolicy.ofStationary ζ h π).shift x₀ t₀ w₀)
            (h (pseudoState ζ x₀ (π.reset x₀ t₀)) (pseudoAge t₀ (π.reset x₀ t₀))
              (π.control x₀ t₀) w₀) (pseudoAge t₀ (π.reset x₀ t₀) + 1) ∂μ
        ≤ expectedEpochCost μ ζ h g s 0 (CausalResetPolicy.ofStationary ζ h π) x₀ t₀ +
            γ * ∫ w₀, optimalResetValue μ ζ k γ U₀ h g s
              (h (pseudoState ζ x₀ (π.reset x₀ t₀)) (pseudoAge t₀ (π.reset x₀ t₀))
                (π.control x₀ t₀) w₀) (pseudoAge t₀ (π.reset x₀ t₀) + 1) ∂μ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le hγ0)
      _ = optimalResetValue μ ζ k γ U₀ h g s x₀ t₀ := hbell.symm.trans (hopt.2 x₀ hx₀ t₀ ht₀)

/-- Exact attainment $J_{\pi^*}(x_0, t_0) = J(x_0, t_0)$ for any Bellman-optimal stationary policy
$\pi^*$. -/
theorem expectedInfiniteResetCost_eq_optimalResetValue_of_isBellmanOptimal (hζ : ζ ∈ S) (hk : 1 ≤ k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {π : StationaryResetPolicy X U}
    (hopt : IsBellmanOptimalResetPolicy μ S ζ k γ U₀ h g s π) {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ht₀ : t₀ ≤ k) :
    expectedInfiniteResetCost μ ζ γ h g s (CausalResetPolicy.ofStationary ζ h π) x₀ t₀ =
      optimalResetValue μ ζ k γ U₀ h g s x₀ t₀ :=
  le_antisymm
    (le_of_tendsto' (tendsto_expectedFiniteResetCost hζ hγ0 hγ1 hm hb
      (hopt.1.isAdmissibleCausal hζ hk hm) hx₀ ht₀) fun N ↦
        expectedFiniteResetCost_le_optimalResetValue_of_isBellmanOptimal hζ hk hγ0 hγ1 hm hb hmv
          hopt N hx₀ ht₀)
    (optimalResetValue_le_expectedInfiniteResetCost hζ hk hγ0 hγ1 hm hb hmv
      (hopt.1.isAdmissibleCausal hζ hk hm) hx₀ ht₀)

/-- Global causal optimality (`IsLeast`) of `optimalResetValue` over all admissible causal policies
whenever a Bellman-optimal stationary policy exists. -/
theorem isLeast_expectedInfiniteResetCost_of_isBellmanOptimal (hζ : ζ ∈ S) (hk : 1 ≤ k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {π : StationaryResetPolicy X U}
    (hopt : IsBellmanOptimalResetPolicy μ S ζ k γ U₀ h g s π) {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ht₀ : t₀ ≤ k) :
    IsLeast
      ((fun σ : CausalResetPolicy X U W ↦ expectedInfiniteResetCost μ ζ γ h g s σ x₀ t₀) ''
        {σ | IsAdmissibleCausalResetPolicy S ζ k U₀ h σ})
      (optimalResetValue μ ζ k γ U₀ h g s x₀ t₀) := by
  refine ⟨⟨CausalResetPolicy.ofStationary ζ h π, hopt.1.isAdmissibleCausal hζ hk hm,
      expectedInfiniteResetCost_eq_optimalResetValue_of_isBellmanOptimal hζ hk hγ0 hγ1 hm hb hmv
        hopt hx₀ ht₀⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact optimalResetValue_le_expectedInfiniteResetCost hζ hk hγ0 hγ1 hm hb hmv hσ hx₀ ht₀

/-- Infimum characterization of `optimalResetValue` over all admissible causal policies whenever a
Bellman-optimal stationary policy exists. -/
theorem optimalResetValue_eq_sInf_expectedInfiniteResetCost (hζ : ζ ∈ S) (hk : 1 ≤ k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {π : StationaryResetPolicy X U}
    (hopt : IsBellmanOptimalResetPolicy μ S ζ k γ U₀ h g s π) {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ht₀ : t₀ ≤ k) :
    optimalResetValue μ ζ k γ U₀ h g s x₀ t₀ =
      sInf ((fun σ : CausalResetPolicy X U W ↦ expectedInfiniteResetCost μ ζ γ h g s σ x₀ t₀) ''
        {σ | IsAdmissibleCausalResetPolicy S ζ k U₀ h σ}) :=
  (isLeast_expectedInfiniteResetCost_of_isBellmanOptimal hζ hk hγ0 hγ1 hm hb hmv hopt hx₀
    ht₀).csInf_eq.symm

end CoupledBellmanAndVerification

section BellmanWitnesses

open MeasureTheory

private lemma sInf_abs_add_const_Icc {a c : ℝ} (ha : 0 ≤ a) :
    sInf ((fun u : ℝ ↦ |u| + c) '' Set.Icc 0 a) = c := by
  refine IsLeast.csInf_eq ⟨⟨0, ⟨le_rfl, ha⟩, by simp⟩, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  linarith [abs_nonneg u]

/-- Positive non-vacuity witness on $\mathbb{R}$ satisfying all hypotheses of the coupled Bellman
and causal-verification theorem, with an explicit Bellman-optimal stationary policy and exact
fixed point $J_0^* = 1 / 3$. -/
theorem exists_bellmanOptimalResetPolicy_real :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (S : Set ℝ) (ζ : ℝ) (U₀ : ℝ → ℕ → Set ℝ)
      (h : ℝ → ℕ → ℝ → ℝ → ℝ) (g : ℝ → ℕ → ℝ → ℝ → ℝ) (s : ℝ → ℕ → ℝ → ℝ)
      (πs : StationaryResetPolicy ℝ ℝ),
      ζ ∈ S ∧ IsMeasurablePeriodicReset S 2 U₀ h g s ∧
        IsExpectationBoundedReset μ S 2 U₀ g s ∧
        HasMeasurableBackwardValue μ S 2 (1 / 2) U₀ h g s ∧
        IsBellmanOptimalResetPolicy μ S ζ 2 (1 / 2) U₀ h g s πs ∧
        optimalResetScalar μ ζ 2 (1 / 2) U₀ h g s = 1 / 3 := by
  let μ : Measure ℝ := Measure.dirac 0
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  let U₀ : ℝ → ℕ → Set ℝ := fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ)
  let h : ℝ → ℕ → ℝ → ℝ → ℝ := fun ξ _ u w ↦ max (ξ + u - max w 0) 0
  let g : ℝ → ℕ → ℝ → ℝ → ℝ := fun _ _ u _ ↦ |u|
  let s : ℝ → ℕ → ℝ → ℝ := fun _ _ _ ↦ 1
  let πs : StationaryResetPolicy ℝ ℝ := ⟨fun _ t ↦ decide (2 ≤ t), fun _ _ ↦ 0⟩
  have hζ : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have hm : IsMeasurablePeriodicReset S 2 U₀ h g s := by
    refine ⟨((measurable_fst.add measurable_snd.snd.fst).sub
        (measurable_snd.snd.snd.max measurable_const)).max measurable_const,
      continuous_abs.measurable.comp measurable_snd.snd.fst, measurable_const,
      fun _ _ u _ ↦ abs_nonneg u, fun _ _ _ ↦ zero_le_one,
      fun _ hx _ _ ↦ ⟨0, le_rfl, sub_nonneg.mpr hx.2⟩,
      fun ξ _ _ _ u hu w ↦ ⟨le_max_right _ _, max_le (sub_le_iff_le_add.mpr
        ((le_sub_iff_add_le'.mp hu.2).trans (le_add_of_nonneg_right (le_max_right w 0))))
        zero_le_one⟩⟩
  have hb : IsExpectationBoundedReset μ S 2 U₀ g s :=
    ⟨1, zero_le_one, fun _ hξ _ _ u hu ↦ ⟨integrable_const _, by
        simp only [μ, g, integral_dirac]; rw [abs_of_nonneg hu.1]; linarith [hξ.1, hu.2]⟩,
      fun _ _ _ _ ↦ ⟨integrable_const _, by simp [μ, s]⟩⟩
  have hV2 : ∀ (J₀ x : ℝ), backwardResetValue μ 2 (1 / 2) U₀ h g s J₀ x 2 = J₀ + 1 := fun J₀ x ↦ by
    rw [backwardResetValue_of_ge _ _ _ _ _ _ _ _ _ le_rfl]; simp [μ, s]
  have hV1 : ∀ (J₀ : ℝ) {x : ℝ}, x ∈ S →
      backwardResetValue μ 2 (1 / 2) U₀ h g s J₀ x 1 = min (J₀ + 1) ((1 / 2) * (J₀ + 1)) := by
    intro J₀ x hx
    rw [backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ (by decide : 1 < 2)]
    simp only [expectedResetCost_apply, noResetBellmanOp_apply, resetBellmanQ_apply, μ, g, s,
      integral_dirac, hV2]
    rw [sInf_abs_add_const_Icc (sub_nonneg.mpr hx.2)]
  have hmv : HasMeasurableBackwardValue μ S 2 (1 / 2) U₀ h g s := by
    intro J₀ t h1 ht
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [show (fun x : S ↦ backwardResetValue μ 2 (1 / 2) U₀ h g s J₀ x.1 1) =
        fun _ ↦ min (J₀ + 1) ((1 / 2) * (J₀ + 1)) from funext fun x ↦ hV1 J₀ x.2]
      exact measurable_const
    · rw [show (fun x : S ↦ backwardResetValue μ 2 (1 / 2) U₀ h g s J₀ x.1 2) =
        fun _ ↦ J₀ + 1 from funext fun x ↦ hV2 J₀ x.1]
      exact measurable_const
  have hΨ : ∀ J₀ : ℝ, resetScalarMap μ 0 2 (1 / 2) U₀ h g s J₀ =
      (1 / 2) * min (J₀ + 1) ((1 / 2) * (J₀ + 1)) := by
    intro J₀
    rw [resetScalarMap_apply, noResetBellmanOp_apply]
    have himg : (fun u ↦ resetBellmanQ μ (1 / 2) h g
          (fun y ↦ backwardResetValue μ 2 (1 / 2) U₀ h g s J₀ y 1) 0 0 u) '' U₀ 0 0 =
        (fun u : ℝ ↦ |u| + (1 / 2) * min (J₀ + 1) ((1 / 2) * (J₀ + 1))) '' Set.Icc 0 1 := by
      ext r; constructor <;> rintro ⟨u, hu, rfl⟩
      · refine ⟨u, by simpa [U₀] using hu, ?_⟩
        simp only [resetBellmanQ_apply, μ, g, integral_dirac]
        rw [hV1 J₀ (hm.2.2.2.2.2.2 0 hζ 0 (by decide) u hu 0)]
      · have hu' : u ∈ U₀ 0 0 := by simpa [U₀] using hu
        refine ⟨u, hu', ?_⟩
        simp only [resetBellmanQ_apply, μ, g, integral_dirac]
        rw [hV1 J₀ (hm.2.2.2.2.2.2 0 hζ 0 (by decide) u hu' 0)]
    rw [himg, sInf_abs_add_const_Icc zero_le_one]
  have hJstar : optimalResetScalar μ 0 2 (1 / 2) U₀ h g s = 1 / 3 := by
    symm
    refine eq_optimalResetScalar_of_isFixedPt hζ (by decide) (by norm_num) (by norm_num) hm hb
      hmv (by rw [hΨ]; norm_num)
  have hπ_adm : IsAdmissibleStationaryResetPolicy S 0 2 U₀ πs := by
    refine ⟨(Measurable.of_discrete (f := fun t : ℕ ↦ decide (2 ≤ t))).comp measurable_snd,
      measurable_const, fun _ _ ↦ by simp [πs], fun x hx t _ ↦ ?_⟩
    dsimp only [πs, U₀]
    cases decide (2 ≤ t) <;> [exact ⟨le_rfl, sub_nonneg.mpr hx.2⟩; exact ⟨le_rfl, by norm_num⟩]
  have hV0 : ∀ {x : ℝ}, x ∈ S → backwardResetValue μ 2 (1 / 2) U₀ h g s (1 / 3) x 0 = 1 / 3 := by
    intro x hx
    rw [backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ (by decide)]
    have himg : (fun u ↦ resetBellmanQ μ (1 / 2) h g
          (fun y ↦ backwardResetValue μ 2 (1 / 2) U₀ h g s (1 / 3) y 1) x 0 u) '' U₀ x 0 =
        (fun u : ℝ ↦ |u| + (1 / 3 : ℝ)) '' Set.Icc 0 (1 - x) := by
      ext r; constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩ <;>
        (simp only [resetBellmanQ_apply, μ, g, integral_dirac];
         rw [hV1 (1 / 3) (hm.2.2.2.2.2.2 x hx 0 (by decide) u hu 0)]; norm_num)
    rw [noResetBellmanOp_apply, himg, sInf_abs_add_const_Icc (sub_nonneg.mpr hx.2)]
    simp only [expectedResetCost_apply, μ, s, integral_dirac]; norm_num
  have hopt : IsBellmanOptimalResetPolicy μ S 0 2 (1 / 2) U₀ h g s πs := by
    refine ⟨hπ_adm, fun x hx t ht ↦ ?_⟩
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [πs, show ¬ (2 ≤ 0) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
        zero_add, pseudoState_false, pseudoAge_false, resetBellmanQ_apply, μ, g, integral_dirac,
        optimalResetValue_def, hJstar]
      rw [hV1 (1 / 3) (hm.2.2.2.2.2.2 x hx 0 (by decide) 0 ⟨le_rfl, sub_nonneg.mpr hx.2⟩ 0),
        hV0 hx]
      norm_num
    · simp only [πs, show ¬ (2 ≤ 1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
        zero_add, pseudoState_false, pseudoAge_false, resetBellmanQ_apply, μ, g, integral_dirac,
        optimalResetValue_def, hJstar, hV2, hV1 (1 / 3) hx]
      norm_num
    · simp only [πs, le_rfl, decide_true, ↓reduceIte, expectedResetCost_apply, pseudoState_true,
        pseudoAge_true, resetBellmanQ_apply, μ, g, s, integral_dirac, optimalResetValue_def,
        hJstar, hV2]
      rw [hV1 (1 / 3) (hm.2.2.2.2.2.2 0 hζ 0 (by decide) 0 ⟨le_rfl, by norm_num⟩ 0)]
      norm_num
  exact ⟨μ, Measure.dirac.isProbabilityMeasure, S, 0, U₀, h, g, s, πs, hζ, hm, hb, hmv, hopt,
    hJstar⟩

/-- Negative non-tautology witness on $\mathbb{R}$ for `IsBellmanOptimalResetPolicy`. -/
theorem exists_not_isBellmanOptimalResetPolicy_real :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (S : Set ℝ) (ζ : ℝ) (U₀ : ℝ → ℕ → Set ℝ)
      (h : ℝ → ℕ → ℝ → ℝ → ℝ) (g : ℝ → ℕ → ℝ → ℝ → ℝ) (s : ℝ → ℕ → ℝ → ℝ)
      (πs : StationaryResetPolicy ℝ ℝ),
      ¬ IsBellmanOptimalResetPolicy μ S ζ 2 (1 / 2) U₀ h g s πs :=
  ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure, Set.Icc 0 1, 0,
    fun ξ _ ↦ Set.Icc 0 (1 - ξ), fun ξ _ u w ↦ max (ξ + u - max w 0) 0,
    fun _ _ u _ ↦ |u|, fun _ _ _ ↦ 1, ⟨fun _ _ ↦ false, fun _ _ ↦ 0⟩,
    fun hopt ↦ by have hf := hopt.1.2.2.1 0 ⟨le_rfl, zero_le_one⟩; simp at hf⟩

/-- Negative non-tautology witness for `HasMeasurableBackwardValue` on a measurable space with
trivial $\sigma$-algebra. -/
theorem exists_not_hasMeasurableBackwardValue :
    ∃ (X : Type) (mX : MeasurableSpace X) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (S : Set X) (U₀ : X → ℕ → Set ℝ) (h : X → ℕ → ℝ → ℝ → X) (g : X → ℕ → ℝ → ℝ → ℝ)
      (s : X → ℕ → ℝ → ℝ),
      @HasMeasurableBackwardValue X ℝ ℝ _ mX μ S 1 (1 / 2) U₀ h g s → False := by
  refine ⟨Bool, ⊥, Measure.dirac 0, Measure.dirac.isProbabilityMeasure, Set.univ,
    fun _ _ ↦ {0}, fun x _ _ _ ↦ x, fun _ _ _ _ ↦ 0,
    fun x _ _ ↦ if x then (1 : ℝ) else 0, fun hmv ↦ ?_⟩
  have hpre : MeasurableSet[Subtype.instMeasurableSpace (m := ⊥)]
      ((fun x : (Set.univ : Set Bool) ↦
        backwardResetValue (Measure.dirac (0 : ℝ)) 1 (1 / 2) (fun _ _ ↦ {0})
          (fun x _ _ _ ↦ x) (fun _ _ _ _ ↦ 0) (fun x _ _ ↦ if x then (1 : ℝ) else 0) 0 x.1 1)⁻¹'
        {1}) := (hmv 0 1 le_rfl le_rfl) (measurableSet_singleton 1)
  have hset : ((fun x : (Set.univ : Set Bool) ↦
        backwardResetValue (Measure.dirac (0 : ℝ)) 1 (1 / 2) (fun _ _ ↦ {0})
          (fun x _ _ _ ↦ x) (fun _ _ _ _ ↦ 0) (fun x _ _ ↦ if x then (1 : ℝ) else 0) 0 x.1 1)⁻¹'
        {1}) = {⟨true, trivial⟩} := by
    ext ⟨b, _⟩
    cases b <;> simp [Subtype.ext_iff]
  rw [hset] at hpre
  rcases hpre with ⟨t, ht, hteq⟩
  rcases MeasurableSpace.measurableSet_bot_iff.mp ht with rfl | rfl
  · have hmem : (⟨true, trivial⟩ : (Set.univ : Set Bool)) ∈
        (Subtype.val ⁻¹' (∅ : Set Bool) : Set (Set.univ : Set Bool)) := by rw [hteq]; rfl
    exact hmem
  · have hmem : (⟨false, trivial⟩ : (Set.univ : Set Bool)) ∈
        ({⟨true, trivial⟩} : Set (Set.univ : Set Bool)) := by rw [← hteq]; trivial
    exact Bool.noConfusion (congrArg Subtype.val hmem)

end BellmanWitnesses

end ProbabilityTheory
