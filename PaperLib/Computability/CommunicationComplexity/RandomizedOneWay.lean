module

public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized One-Way Communication Protocols, Streaming Reductions, and Yao's Minimax Principle

Foundational theory of finite uniform probability and expectation, two-player randomized one-way
communication protocols, Yao's minimax averaging principle reducing randomized protocols to
deterministic one-way protocols, randomized two-stage and token streaming algorithms with their
canonical one-way reductions, and standard one-way communication problem predicates and scores:

1. **Finite uniform probability and expectation**: `uniformProb` and `uniformExpect` on finite
   sample spaces, monotonicity, complementation, union bound, indicator representation, linearity,
   product Fubini identity, averaging existence lemmas, and Markov's inequality.
2. **Randomized one-way protocols and Yao's minimax principle**: `RandOneWayProtocol`, fixing
   randomness to deterministic `OneWayProtocol`s (`fixRand`), lifting deterministic protocols
   (`OneWayProtocol.toRand`), weighted and uniform payoffs, and Yao's averaging theorems for
   weighted payoffs, uniform payoffs, and uniform event probabilities.
3. **Randomized two-stage and token streaming algorithms**: `RandStreamingAlgorithm` and
   `RandTokenStreamingAlgorithm`, phase-wise execution, and canonical reductions to
   `RandOneWayProtocol`.
4. **Canonical one-way communication predicates, scores, and witnesses**: `searchIndexSuccess`,
   `decisionIndexTarget`, `reconstructScore`, `pairSuccess`, and explicit non-vacuity witnesses.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `CommunicationComplexity.uniformProb`, `CommunicationComplexity.uniformExpect`,
  `CommunicationComplexity.uniformProb_compl`, `CommunicationComplexity.uniformProb_union_le`,
  `CommunicationComplexity.uniformProb_eq_uniformExpect_indicator`,
  `CommunicationComplexity.uniformExpect_prod`, `CommunicationComplexity.exists_ge_uniformExpect`,
  `CommunicationComplexity.exists_le_uniformExpect`,
  `CommunicationComplexity.markov_uniformProb_ge`.
- `CommunicationComplexity.RandOneWayProtocol`, `CommunicationComplexity.RandOneWayProtocol.run`,
  `CommunicationComplexity.RandOneWayProtocol.fixRand`,
  `CommunicationComplexity.OneWayProtocol.toRand`,
  `CommunicationComplexity.RandOneWayProtocol.weightedPayoff`,
  `CommunicationComplexity.RandOneWayProtocol.uniformPayoff`,
  `CommunicationComplexity.RandOneWayProtocol.exists_deterministic_ge_weightedPayoff`,
  `CommunicationComplexity.RandOneWayProtocol.exists_deterministic_ge_uniformPayoff`,
  `CommunicationComplexity.RandOneWayProtocol.exists_deterministic_ge_uniformProb`.
- `CommunicationComplexity.RandStreamingAlgorithm`,
  `CommunicationComplexity.RandStreamingAlgorithm.toRandOneWayProtocol`,
  `CommunicationComplexity.RandTokenStreamingAlgorithm`,
  `CommunicationComplexity.RandTokenStreamingAlgorithm.toRandStreamingAlgorithm`,
  `CommunicationComplexity.RandTokenStreamingAlgorithm.toRandOneWayProtocol`.
- `CommunicationComplexity.searchIndexSuccess`, `CommunicationComplexity.decisionIndexTarget`,
  `CommunicationComplexity.reconstructScore`, `CommunicationComplexity.pairSuccess`,
  `CommunicationComplexity.exists_randOneWayProtocol_searchIndexSuccess_half`,
  `CommunicationComplexity.exists_randTokenStreamingAlgorithm_pairSuccess`.
-/

public section

namespace CommunicationComplexity

/-! ### Finite Uniform Probability and Expectation -/

section UniformProbability

variable {Ω Ω₁ Ω₂ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

/-- Uniform probability of a decidable predicate $P$ on a finite sample space $\Omega$, defined as
$|\{\omega \in \Omega \mid P(\omega)\}| / |\Omega|$. -/
noncomputable def uniformProb (P : Ω → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Definitional equality unfolding `uniformProb`. -/
lemma uniformProb_def (P : Ω → Prop) [DecidablePred P] :
    uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by rfl

/-- Uniform expectation of a real-valued function $f : \Omega \to \mathbb{R}$ on a finite sample
space $\Omega$, defined as $|\Omega|^{-1} \sum_{\omega \in \Omega} f(\omega)$. -/
noncomputable def uniformExpect (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Definitional equality unfolding `uniformExpect`. -/
lemma uniformExpect_def (f : Ω → ℝ) :
    uniformExpect f = (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) := by rfl

private lemma card_pos_real [Nonempty Ω] : (0 : ℝ) < (Fintype.card Ω : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private lemma card_ne_zero_real [Nonempty Ω] : (Fintype.card Ω : ℝ) ≠ 0 :=
  ne_of_gt (card_pos_real (Ω := Ω))

/-- Every finite uniform probability is nonnegative. -/
lemma uniformProb_nonneg (P : Ω → Prop) [DecidablePred P] : 0 ≤ uniformProb P := by
  rw [uniformProb_def]
  positivity

/-- Every finite uniform probability is at most $1$. -/
lemma uniformProb_le_one (P : Ω → Prop) [DecidablePred P] : uniformProb P ≤ 1 := by
  rw [uniformProb_def]
  by_cases h0 : Fintype.card Ω = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_univ (Finset.univ.filter P)

/-- On a nonempty finite sample space, the universally true event has uniform probability $1$. -/
@[simp] lemma uniformProb_true [Nonempty Ω] : uniformProb (fun _ : Ω ↦ True) = 1 := by
  rw [uniformProb_def]
  simp [card_ne_zero_real (Ω := Ω)]

/-- The universally false event has uniform probability $0$. -/
@[simp] lemma uniformProb_false : uniformProb (fun _ : Ω ↦ False) = 0 := by
  rw [uniformProb_def]
  simp

/-- Monotonicity of finite uniform probability under pointwise implication. -/
lemma uniformProb_mono {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω, P ω → Q ω) : uniformProb P ≤ uniformProb Q := by
  rw [uniformProb_def, uniformProb_def]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right Finset.univ fun ω _ ↦ h ω)

/-- Complementation law for finite uniform probability on a nonempty finite space. -/
lemma uniformProb_compl [Nonempty Ω] (P : Ω → Prop) [DecidablePred P] :
    uniformProb (fun ω ↦ ¬ P ω) = 1 - uniformProb P := by
  rw [uniformProb_def, uniformProb_def]
  have hcard :
      ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter (fun ω ↦ ¬ P ω)).card : ℝ) =
        (Fintype.card Ω : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := P)
  have hne : (Fintype.card Ω : ℝ) ≠ 0 := card_ne_zero_real (Ω := Ω)
  field_simp [hne]
  linarith

/-- Finite union bound for two decidable events under uniform probability. -/
lemma uniformProb_union_le (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q] :
    uniformProb (fun ω ↦ P ω ∨ Q ω) ≤ uniformProb P + uniformProb Q := by
  classical
  rw [uniformProb_def, uniformProb_def, uniformProb_def, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub :
      Finset.univ.filter (fun ω ↦ P ω ∨ Q ω) ⊆
        Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    exact hω
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Uniform probability equals the uniform expectation of the $\{0, 1\}$-valued indicator. -/
lemma uniformProb_eq_uniformExpect_indicator (P : Ω → Prop) [DecidablePred P] :
    uniformProb P = uniformExpect (fun ω ↦ if P ω then (1 : ℝ) else 0) := by
  rw [uniformProb_def, uniformExpect_def]
  congr 1
  simp [Finset.sum_boole]

/-- Uniform expectation of a constant function on a nonempty finite space equals the constant. -/
@[simp] lemma uniformExpect_const [Nonempty Ω] (c : ℝ) :
    uniformExpect (fun _ : Ω ↦ c) = c := by
  rw [uniformExpect_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (card_ne_zero_real (Ω := Ω))

/-- Uniform expectation of the identically zero function is $0$. -/
@[simp] lemma uniformExpect_zero : uniformExpect (fun _ : Ω ↦ (0 : ℝ)) = 0 := by
  rw [uniformExpect_def]
  simp

/-- Additivity of finite uniform expectation. -/
lemma uniformExpect_add (f g : Ω → ℝ) :
    uniformExpect (fun ω ↦ f ω + g ω) = uniformExpect f + uniformExpect g := by
  rw [uniformExpect_def, uniformExpect_def, uniformExpect_def, Finset.sum_add_distrib, add_div]

/-- Linearity of finite uniform expectation under subtraction. -/
lemma uniformExpect_sub (f g : Ω → ℝ) :
    uniformExpect (fun ω ↦ f ω - g ω) = uniformExpect f - uniformExpect g := by
  rw [uniformExpect_def, uniformExpect_def, uniformExpect_def, Finset.sum_sub_distrib, sub_div]

/-- Right scalar multiplication factors out of finite uniform expectation. -/
lemma uniformExpect_mul_const (f : Ω → ℝ) (c : ℝ) :
    uniformExpect (fun ω ↦ f ω * c) = uniformExpect f * c := by
  rw [uniformExpect_def, uniformExpect_def, ← Finset.sum_mul, div_mul_eq_mul_div]

/-- Left scalar multiplication factors out of finite uniform expectation. -/
lemma uniformExpect_const_mul (c : ℝ) (f : Ω → ℝ) :
    uniformExpect (fun ω ↦ c * f ω) = c * uniformExpect f := by
  rw [uniformExpect_def, uniformExpect_def, ← Finset.mul_sum, mul_div_assoc]

/-- Monotonicity of finite uniform expectation. -/
lemma uniformExpect_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    uniformExpect f ≤ uniformExpect g := by
  rw [uniformExpect_def, uniformExpect_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ h ω) (Nat.cast_nonneg _)

/-- Nonnegativity of finite uniform expectation for nonnegative functions. -/
lemma uniformExpect_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ uniformExpect f := by
  simpa only [uniformExpect_zero] using uniformExpect_mono h

/-- Finite Fubini identity: uniform expectation over a product space factors as iterated uniform
expectation. -/
lemma uniformExpect_prod (f : Ω₁ × Ω₂ → ℝ) :
    uniformExpect f =
      uniformExpect (fun ω₁ : Ω₁ ↦ uniformExpect (fun ω₂ : Ω₂ ↦ f (ω₁, ω₂))) := by
  rw [uniformExpect_def, uniformExpect_def]
  simp_rw [uniformExpect_def]
  rw [← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm, Fintype.sum_prod_type]

/-- Averaging principle (upper): on any nonempty finite sample space, some point achieves at least
the uniform expectation. -/
theorem exists_ge_uniformExpect [Nonempty Ω] (f : Ω → ℝ) :
    ∃ ω : Ω, uniformExpect f ≤ f ω := by
  by_contra h
  push Not at h
  have hlt : ∑ ω : Ω, f ω < ∑ _ω : Ω, uniformExpect f :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ ↦ h ω)
  have hconst : ∑ _ω : Ω, uniformExpect f = ∑ ω : Ω, f ω := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniformExpect_def,
      mul_div_cancel₀ _ (card_ne_zero_real (Ω := Ω))]
  linarith

/-- Averaging principle (lower): on any nonempty finite sample space, some point achieves at most
the uniform expectation. -/
theorem exists_le_uniformExpect [Nonempty Ω] (f : Ω → ℝ) :
    ∃ ω : Ω, f ω ≤ uniformExpect f := by
  obtain ⟨ω, hω⟩ := exists_ge_uniformExpect (fun ω : Ω ↦ -f ω)
  refine ⟨ω, ?_⟩
  have hneg : uniformExpect (fun ω : Ω ↦ -f ω) = -uniformExpect f := by
    rw [uniformExpect_def, uniformExpect_def, Finset.sum_neg_distrib, neg_div]
  linarith

/-- **Markov's inequality** for finite uniform probability: for any nonnegative $f : \Omega \to
\mathbb{R}$ and threshold $t > 0$, $\Pr[f(\omega) \ge t] \le \mathbb{E}[f] / t$. -/
theorem markov_uniformProb_ge (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t)
    [DecidablePred (fun ω ↦ t ≤ f ω)] :
    uniformProb (fun ω ↦ t ≤ f ω) ≤ uniformExpect f / t := by
  rw [le_div_iff₀' ht, uniformProb_eq_uniformExpect_indicator, ← uniformExpect_const_mul]
  refine uniformExpect_mono fun ω ↦ ?_
  by_cases hω : t ≤ f ω
  · simp [hω]
  · simp [hω, hf ω]

end UniformProbability

/-! ### Randomized One-Way Communication Protocols and Yao's Minimax Principle -/

section RandOneWayProtocols

/-- A two-player public-coin randomized one-way communication protocol from Alice's input space
$X$ to Bob's input space $Y$ with message space $M$, output space $Z$, and shared randomness space
$R$. -/
@[ext] structure RandOneWayProtocol (X Y M Z R : Type*) where
  /-- Alice's randomized message map $R \to X \to M$. -/
  alice : R → X → M
  /-- Bob's randomized decoding map $R \to M \to Y \to Z$. -/
  bob : R → M → Y → Z

variable {X Y M Z R : Type*}

/-- Output produced by a randomized one-way protocol $\pi$ on shared randomness $r \in R$ and
inputs $(x, y) \in X \times Y$. -/
def RandOneWayProtocol.run (π : RandOneWayProtocol X Y M Z R) (r : R) (x : X) (y : Y) : Z :=
  π.bob r (π.alice r x) y

/-- Definitional equality unfolding `RandOneWayProtocol.run`. -/
lemma RandOneWayProtocol.run_def (π : RandOneWayProtocol X Y M Z R) :
    π.run = fun r x y ↦ π.bob r (π.alice r x) y := by rfl

/-- Evaluation formula for `RandOneWayProtocol.run`. -/
@[simp, grind =] lemma RandOneWayProtocol.run_apply (π : RandOneWayProtocol X Y M Z R)
    (r : R) (x : X) (y : Y) : π.run r x y = π.bob r (π.alice r x) y := by rfl

/-- Deterministic one-way protocol obtained by fixing the shared randomness $r \in R$ of a
randomized one-way protocol $\pi$. -/
def RandOneWayProtocol.fixRand (π : RandOneWayProtocol X Y M Z R) (r : R) :
    OneWayProtocol X Y Z M :=
  ⟨π.alice r, fun p ↦ π.bob r p.1 p.2⟩

/-- Definitional equality unfolding `RandOneWayProtocol.fixRand`. -/
lemma RandOneWayProtocol.fixRand_def (π : RandOneWayProtocol X Y M Z R) (r : R) :
    π.fixRand r = ⟨π.alice r, fun p ↦ π.bob r p.1 p.2⟩ := by rfl

/-- Encoding map of `RandOneWayProtocol.fixRand`. -/
@[simp, grind =] lemma RandOneWayProtocol.fixRand_enc (π : RandOneWayProtocol X Y M Z R)
    (r : R) (x : X) : (π.fixRand r).enc x = π.alice r x := by rfl

/-- Decoding map of `RandOneWayProtocol.fixRand`. -/
@[simp, grind =] lemma RandOneWayProtocol.fixRand_dec (π : RandOneWayProtocol X Y M Z R)
    (r : R) (p : M × Y) : (π.fixRand r).dec p = π.bob r p.1 p.2 := by rfl

/-- Running `π.fixRand r` reproduces `π.run r` on all inputs $(x, y)$. -/
@[grind =] lemma RandOneWayProtocol.fixRand_run (π : RandOneWayProtocol X Y M Z R)
    (r : R) (x : X) (y : Y) : (π.fixRand r).run x y = π.run r x y := by rfl

/-- Lift a deterministic one-way protocol into a randomized one-way protocol ignoring the shared
randomness space $R$. -/
def OneWayProtocol.toRand (π : OneWayProtocol X Y Z M) (R : Type*) :
    RandOneWayProtocol X Y M Z R :=
  ⟨fun (_ : R) ↦ π.enc, fun (_ : R) m y ↦ π.dec (m, y)⟩

/-- Definitional equality unfolding `OneWayProtocol.toRand`. -/
lemma OneWayProtocol.toRand_def (π : OneWayProtocol X Y Z M) (R : Type*) :
    π.toRand R = ⟨fun _ ↦ π.enc, fun _ m y ↦ π.dec (m, y)⟩ := by rfl

/-- Alice's map in `OneWayProtocol.toRand`. -/
@[simp, grind =] lemma OneWayProtocol.toRand_alice (π : OneWayProtocol X Y Z M) (R : Type*)
    (r : R) (x : X) : (π.toRand R).alice r x = π.enc x := by rfl

/-- Bob's map in `OneWayProtocol.toRand`. -/
@[simp, grind =] lemma OneWayProtocol.toRand_bob (π : OneWayProtocol X Y Z M) (R : Type*)
    (r : R) (m : M) (y : Y) : (π.toRand R).bob r m y = π.dec (m, y) := by rfl

/-- Running `π.toRand R` reproduces `π.run` independently of the randomness $r \in R$. -/
@[grind =] lemma OneWayProtocol.toRand_run (π : OneWayProtocol X Y Z M) (R : Type*)
    (r : R) (x : X) (y : Y) : (π.toRand R).run r x y = π.run x y := by rfl

/-- Weighted expected payoff of a randomized one-way protocol $\pi$ with respect to input weights
$w : X \times Y \to \mathbb{R}$ and payoff function $\mathrm{payoff} : X \to Y \to Z \to
\mathbb{R}$, averaged uniformly over $R$. -/
noncomputable def RandOneWayProtocol.weightedPayoff [Fintype R] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z R) (w : X × Y → ℝ) (payoff : X → Y → Z → ℝ) : ℝ :=
  uniformExpect (fun r : R ↦ ∑ p : X × Y, w p * payoff p.1 p.2 (π.run r p.1 p.2))

/-- Definitional equality unfolding `RandOneWayProtocol.weightedPayoff`. -/
lemma RandOneWayProtocol.weightedPayoff_def [Fintype R] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z R) (w : X × Y → ℝ) (payoff : X → Y → Z → ℝ) :
    π.weightedPayoff w payoff =
      uniformExpect (fun r : R ↦ ∑ p : X × Y, w p * payoff p.1 p.2 (π.run r p.1 p.2)) := by rfl

/-- Uniform expected payoff of a randomized one-way protocol $\pi$ over the joint product space
$R \times (X \times Y)$. -/
noncomputable def RandOneWayProtocol.uniformPayoff [Fintype R] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z R) (payoff : X → Y → Z → ℝ) : ℝ :=
  uniformExpect (fun p : R × X × Y ↦ payoff p.2.1 p.2.2 (π.run p.1 p.2.1 p.2.2))

/-- Definitional equality unfolding `RandOneWayProtocol.uniformPayoff`. -/
lemma RandOneWayProtocol.uniformPayoff_def [Fintype R] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z R) (payoff : X → Y → Z → ℝ) :
    π.uniformPayoff payoff =
      uniformExpect (fun p : R × X × Y ↦ payoff p.2.1 p.2.2 (π.run p.1 p.2.1 p.2.2)) := by rfl

/-- The uniform payoff of a randomized one-way protocol equals the uniform average over $r \in R$
of the uniform payoff of the fixed-randomness deterministic protocol `π.fixRand r`. -/
theorem RandOneWayProtocol.uniformPayoff_eq_uniformExpect_fixRand
    [Fintype R] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z R) (payoff : X → Y → Z → ℝ) :
    π.uniformPayoff payoff =
      uniformExpect (fun r : R ↦
        uniformExpect (fun p : X × Y ↦ payoff p.1 p.2 ((π.fixRand r).run p.1 p.2))) := by
  rw [uniformPayoff_def, uniformExpect_prod]
  rfl

/-- **Yao's Minimax Averaging Principle (Weighted Payoff)**: for any randomized one-way protocol
$\pi$ over a nonempty finite randomness space $R$, there exists a fixed coin outcome $r \in R$
whose deterministic protocol `π.fixRand r` achieves weighted payoff at least
`π.weightedPayoff w payoff`. -/
theorem RandOneWayProtocol.exists_deterministic_ge_weightedPayoff
    [Fintype R] [Nonempty R] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z R) (w : X × Y → ℝ) (payoff : X → Y → Z → ℝ) :
    ∃ r : R, π.weightedPayoff w payoff ≤
      ∑ p : X × Y, w p * payoff p.1 p.2 ((π.fixRand r).run p.1 p.2) := by
  simpa only [weightedPayoff_def, fixRand_run] using
    exists_ge_uniformExpect (fun r : R ↦ ∑ p : X × Y, w p * payoff p.1 p.2 (π.run r p.1 p.2))

/-- **Yao's Minimax Averaging Principle (Uniform Payoff)**: for any randomized one-way protocol
$\pi$ over a nonempty finite randomness space $R$, there exists $r \in R$ such that the
deterministic protocol `π.fixRand r` achieves uniform payoff at least `π.uniformPayoff payoff`. -/
theorem RandOneWayProtocol.exists_deterministic_ge_uniformPayoff
    [Fintype R] [Nonempty R] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z R) (payoff : X → Y → Z → ℝ) :
    ∃ r : R, π.uniformPayoff payoff ≤
      uniformExpect (fun p : X × Y ↦ payoff p.1 p.2 ((π.fixRand r).run p.1 p.2)) := by
  rw [uniformPayoff_eq_uniformExpect_fixRand]
  exact exists_ge_uniformExpect (fun r : R ↦
    uniformExpect (fun p : X × Y ↦ payoff p.1 p.2 ((π.fixRand r).run p.1 p.2)))

/-- **Yao's Minimax Averaging Principle (Uniform Success Probability)**: for any randomized one-way
protocol $\pi$ over a nonempty finite randomness space $R$ and decidable success predicate $G$,
there exists $r \in R$ such that the deterministic protocol `π.fixRand r` succeeds on at least as
large a fraction of inputs $X \times Y$ as $\pi$ does over $R \times X \times Y$. -/
theorem RandOneWayProtocol.exists_deterministic_ge_uniformProb
    [Fintype R] [Nonempty R] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z R) (G : X → Y → Z → Prop)
    [∀ x y z, Decidable (G x y z)] :
    ∃ r : R,
      uniformProb (fun p : R × X × Y ↦ G p.2.1 p.2.2 (π.run p.1 p.2.1 p.2.2)) ≤
        uniformProb (fun p : X × Y ↦ G p.1 p.2 ((π.fixRand r).run p.1 p.2)) := by
  obtain ⟨r, hr⟩ := π.exists_deterministic_ge_uniformPayoff
    (fun x y z ↦ if G x y z then (1 : ℝ) else 0)
  refine ⟨r, ?_⟩
  rw [uniformProb_eq_uniformExpect_indicator, uniformProb_eq_uniformExpect_indicator]
  exact hr

end RandOneWayProtocols

/-! ### Randomized Two-Stage and Token Streaming Algorithms -/

section RandStreamingAlgorithms

/-- A randomized two-stage streaming algorithm processing $x \in X$ into a memory state in $S$ and
then finishing with $y \in Y$ to produce an output in $Z$, using randomness $r \in R$. -/
@[ext] structure RandStreamingAlgorithm (X Y S Z R : Type*) where
  /-- First-stage processing map $R \to X \to S$. -/
  process : R → X → S
  /-- Second-stage completion map $R \to S \to Y \to Z$. -/
  finish : R → S → Y → Z

variable {X Y S Z R T₁ T₂ : Type*}

/-- Output of a randomized two-stage streaming algorithm $A$ on randomness $r$ and inputs
$(x, y)$. -/
def RandStreamingAlgorithm.run (A : RandStreamingAlgorithm X Y S Z R) (r : R) (x : X) (y : Y) :
    Z :=
  A.finish r (A.process r x) y

/-- Definitional equality unfolding `RandStreamingAlgorithm.run`. -/
lemma RandStreamingAlgorithm.run_def (A : RandStreamingAlgorithm X Y S Z R) :
    A.run = fun r x y ↦ A.finish r (A.process r x) y := by rfl

/-- Evaluation formula for `RandStreamingAlgorithm.run`. -/
@[simp, grind =] lemma RandStreamingAlgorithm.run_apply (A : RandStreamingAlgorithm X Y S Z R)
    (r : R) (x : X) (y : Y) : A.run r x y = A.finish r (A.process r x) y := by rfl

/-- Canonical randomized one-way protocol induced by a randomized two-stage streaming algorithm
$A$, in which Alice transmits the intermediate memory state in $S$ to Bob. -/
def RandStreamingAlgorithm.toRandOneWayProtocol (A : RandStreamingAlgorithm X Y S Z R) :
    RandOneWayProtocol X Y S Z R :=
  ⟨A.process, A.finish⟩

/-- Definitional equality unfolding `RandStreamingAlgorithm.toRandOneWayProtocol`. -/
lemma RandStreamingAlgorithm.toRandOneWayProtocol_def (A : RandStreamingAlgorithm X Y S Z R) :
    A.toRandOneWayProtocol = ⟨A.process, A.finish⟩ := by rfl

/-- Alice's map in `RandStreamingAlgorithm.toRandOneWayProtocol`. -/
@[simp, grind =] lemma RandStreamingAlgorithm.toRandOneWayProtocol_alice
    (A : RandStreamingAlgorithm X Y S Z R) : A.toRandOneWayProtocol.alice = A.process := by rfl

/-- Bob's map in `RandStreamingAlgorithm.toRandOneWayProtocol`. -/
@[simp, grind =] lemma RandStreamingAlgorithm.toRandOneWayProtocol_bob
    (A : RandStreamingAlgorithm X Y S Z R) : A.toRandOneWayProtocol.bob = A.finish := by rfl

/-- The canonical one-way reduction of a randomized two-stage streaming algorithm preserves
outputs on every randomness outcome and input pair. -/
@[grind =] lemma RandStreamingAlgorithm.toRandOneWayProtocol_run
    (A : RandStreamingAlgorithm X Y S Z R) (r : R) (x : X) (y : Y) :
    A.toRandOneWayProtocol.run r x y = A.run r x y := by rfl

/-- A randomized two-phase token streaming algorithm reading a first stream of tokens in $T_1$ and
a second stream of tokens in $T_2$ through memory state space $S$ to produce an output in $Z$. -/
@[ext] structure RandTokenStreamingAlgorithm (T₁ T₂ S Z R : Type*) where
  /-- Initial memory state determined by the randomness $r \in R$. -/
  init : R → S
  /-- Phase-one single-token state transition $R \to S \to T_1 \to S$. -/
  step₁ : R → S → T₁ → S
  /-- Phase-two single-token state transition $R \to S \to T_2 \to S$. -/
  step₂ : R → S → T₂ → S
  /-- Terminal output decoding map $R \to S \to Z$. -/
  out : R → S → Z

/-- Memory state after executing phase one of $A$ on token list `xs : List T₁` with randomness
$r \in R$. -/
def RandTokenStreamingAlgorithm.runPhaseOne (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R)
    (r : R) (xs : List T₁) : S :=
  xs.foldl (A.step₁ r) (A.init r)

/-- Definitional equality unfolding `RandTokenStreamingAlgorithm.runPhaseOne`. -/
lemma RandTokenStreamingAlgorithm.runPhaseOne_def (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R)
    (r : R) (xs : List T₁) : A.runPhaseOne r xs = xs.foldl (A.step₁ r) (A.init r) := by rfl

/-- Running phase one on the empty stream leaves the initial state unchanged. -/
@[simp] lemma RandTokenStreamingAlgorithm.runPhaseOne_nil
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) :
    A.runPhaseOne r [] = A.init r := by rfl

/-- Running phase one on a concatenated stream `xs ++ ys` continues folding `ys` from the state
reached after `xs`. -/
@[simp] lemma RandTokenStreamingAlgorithm.runPhaseOne_append
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (xs ys : List T₁) :
    A.runPhaseOne r (xs ++ ys) = ys.foldl (A.step₁ r) (A.runPhaseOne r xs) := by
  simp [runPhaseOne_def, List.foldl_append]

/-- Memory state after executing phase two of $A$ from state $s \in S$ on token list
`ys : List T₂` with randomness $r \in R$. -/
def RandTokenStreamingAlgorithm.runPhaseTwo (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R)
    (r : R) (s : S) (ys : List T₂) : S :=
  ys.foldl (A.step₂ r) s

/-- Definitional equality unfolding `RandTokenStreamingAlgorithm.runPhaseTwo`. -/
lemma RandTokenStreamingAlgorithm.runPhaseTwo_def (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R)
    (r : R) (s : S) (ys : List T₂) : A.runPhaseTwo r s ys = ys.foldl (A.step₂ r) s := by rfl

/-- Running phase two on the empty stream returns the starting state $s$. -/
@[simp] lemma RandTokenStreamingAlgorithm.runPhaseTwo_nil
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (s : S) :
    A.runPhaseTwo r s [] = s := by rfl

/-- Running phase two on `y :: ys` advances the state by `A.step₂ r s y` and continues on `ys`. -/
@[simp] lemma RandTokenStreamingAlgorithm.runPhaseTwo_cons
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (s : S) (y : T₂) (ys : List T₂) :
    A.runPhaseTwo r s (y :: ys) = A.runPhaseTwo r (A.step₂ r s y) ys := by rfl

/-- Running phase two on a concatenated stream `ys₁ ++ ys₂` composes the two phase-two folds. -/
@[simp] lemma RandTokenStreamingAlgorithm.runPhaseTwo_append
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (s : S) (ys₁ ys₂ : List T₂) :
    A.runPhaseTwo r s (ys₁ ++ ys₂) = A.runPhaseTwo r (A.runPhaseTwo r s ys₁) ys₂ := by
  simp [runPhaseTwo_def, List.foldl_append]

/-- Complete output of a randomized two-phase token streaming algorithm $A$ on randomness $r$ and
phase streams `xs : List T₁`, `ys : List T₂`. -/
def RandTokenStreamingAlgorithm.runStream (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R)
    (r : R) (xs : List T₁) (ys : List T₂) : Z :=
  A.out r (A.runPhaseTwo r (A.runPhaseOne r xs) ys)

/-- Definitional equality unfolding `RandTokenStreamingAlgorithm.runStream`. -/
lemma RandTokenStreamingAlgorithm.runStream_def (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) :
    A.runStream = fun r xs ys ↦ A.out r (A.runPhaseTwo r (A.runPhaseOne r xs) ys) := by rfl

/-- Evaluation formula for `RandTokenStreamingAlgorithm.runStream`. -/
@[simp, grind =] lemma RandTokenStreamingAlgorithm.runStream_apply
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (xs : List T₁) (ys : List T₂) :
    A.runStream r xs ys = A.out r (A.runPhaseTwo r (A.runPhaseOne r xs) ys) := by rfl

/-- Canonical randomized two-stage streaming algorithm induced by a randomized two-phase token
streaming algorithm $A$. -/
def RandTokenStreamingAlgorithm.toRandStreamingAlgorithm
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) :
    RandStreamingAlgorithm (List T₁) (List T₂) S Z R :=
  ⟨A.runPhaseOne, fun r s ys ↦ A.out r (A.runPhaseTwo r s ys)⟩

/-- Definitional equality unfolding `RandTokenStreamingAlgorithm.toRandStreamingAlgorithm`. -/
lemma RandTokenStreamingAlgorithm.toRandStreamingAlgorithm_def
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) :
    A.toRandStreamingAlgorithm =
      ⟨A.runPhaseOne, fun r s ys ↦ A.out r (A.runPhaseTwo r s ys)⟩ := by rfl

/-- First-stage map of `RandTokenStreamingAlgorithm.toRandStreamingAlgorithm`. -/
@[simp, grind =] lemma RandTokenStreamingAlgorithm.toRandStreamingAlgorithm_process
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (xs : List T₁) :
    A.toRandStreamingAlgorithm.process r xs = A.runPhaseOne r xs := by rfl

/-- Second-stage map of `RandTokenStreamingAlgorithm.toRandStreamingAlgorithm`. -/
@[simp, grind =] lemma RandTokenStreamingAlgorithm.toRandStreamingAlgorithm_finish
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (s : S) (ys : List T₂) :
    A.toRandStreamingAlgorithm.finish r s ys = A.out r (A.runPhaseTwo r s ys) := by rfl

/-- Running `A.toRandStreamingAlgorithm` agrees pointwise with `A.runStream`. -/
@[grind =] lemma RandTokenStreamingAlgorithm.toRandStreamingAlgorithm_run
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (xs : List T₁) (ys : List T₂) :
    A.toRandStreamingAlgorithm.run r xs ys = A.runStream r xs ys := by rfl

/-- Canonical randomized one-way communication protocol induced by a randomized two-phase token
streaming algorithm $A$, obtained by composing `toRandStreamingAlgorithm` with
`RandStreamingAlgorithm.toRandOneWayProtocol`. -/
def RandTokenStreamingAlgorithm.toRandOneWayProtocol
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) :
    RandOneWayProtocol (List T₁) (List T₂) S Z R :=
  A.toRandStreamingAlgorithm.toRandOneWayProtocol

/-- Definitional equality unfolding `RandTokenStreamingAlgorithm.toRandOneWayProtocol`. -/
lemma RandTokenStreamingAlgorithm.toRandOneWayProtocol_def
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) :
    A.toRandOneWayProtocol = A.toRandStreamingAlgorithm.toRandOneWayProtocol := by rfl

/-- Alice's map in `RandTokenStreamingAlgorithm.toRandOneWayProtocol`. -/
@[simp, grind =] lemma RandTokenStreamingAlgorithm.toRandOneWayProtocol_alice
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (xs : List T₁) :
    A.toRandOneWayProtocol.alice r xs = A.runPhaseOne r xs := by rfl

/-- Bob's map in `RandTokenStreamingAlgorithm.toRandOneWayProtocol`. -/
@[simp, grind =] lemma RandTokenStreamingAlgorithm.toRandOneWayProtocol_bob
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (s : S) (ys : List T₂) :
    A.toRandOneWayProtocol.bob r s ys = A.out r (A.runPhaseTwo r s ys) := by rfl

/-- Running `A.toRandOneWayProtocol` agrees pointwise with `A.runStream`. -/
@[grind =] lemma RandTokenStreamingAlgorithm.toRandOneWayProtocol_run
    (A : RandTokenStreamingAlgorithm T₁ T₂ S Z R) (r : R) (xs : List T₁) (ys : List T₂) :
    A.toRandOneWayProtocol.run r xs ys = A.runStream r xs ys := by rfl

end RandStreamingAlgorithms

/-! ### Canonical One-Way Communication Problem Predicates, Scores, and Witnesses -/

section CanonicalProblems

variable {α : Type*} {n : ℕ}

/-- Success predicate for the search-index communication problem: output `out` matches the
queried coordinate $x_j$ of Alice's string $x : \mathrm{Fin}\,n \to \Sigma$. -/
def searchIndexSuccess (x : Fin n → α) (j : Fin n) (out : α) : Prop :=
  out = x j

/-- Definitional equality unfolding `searchIndexSuccess`. -/
lemma searchIndexSuccess_def (x : Fin n → α) (j : Fin n) (out : α) :
    searchIndexSuccess x j out = (out = x j) := by rfl

/-- Characterization of `searchIndexSuccess` as equality `out = x j`. -/
@[simp, grind =] lemma searchIndexSuccess_iff {x : Fin n → α} {j : Fin n} {out : α} :
    searchIndexSuccess x j out ↔ out = x j := by rfl

/-- Decidability of `searchIndexSuccess` whenever the alphabet $\Sigma$ has decidable equality. -/
instance instDecidableSearchIndexSuccess [DecidableEq α] (x : Fin n → α) (j : Fin n) (out : α) :
    Decidable (searchIndexSuccess x j out) :=
  decidable_of_iff (out = x j) searchIndexSuccess_iff.symm

/-- Target Boolean value for the decision-index problem testing whether $x_j = a$. -/
def decisionIndexTarget [DecidableEq α] (a : α) (x : Fin n → α) (j : Fin n) : Bool :=
  decide (x j = a)

/-- Definitional equality unfolding `decisionIndexTarget`. -/
lemma decisionIndexTarget_def [DecidableEq α] (a : α) (x : Fin n → α) (j : Fin n) :
    decisionIndexTarget a x j = decide (x j = a) := by rfl

/-- Characterization of when `decisionIndexTarget` evaluates to `true`. -/
@[simp, grind =] lemma decisionIndexTarget_eq_true_iff [DecidableEq α] {a : α}
    {x : Fin n → α} {j : Fin n} : decisionIndexTarget a x j = true ↔ x j = a := by
  rw [decisionIndexTarget_def, decide_eq_true_eq]

/-- Characterization of when `decisionIndexTarget` evaluates to `false`. -/
@[simp, grind =] lemma decisionIndexTarget_eq_false_iff [DecidableEq α] {a : α}
    {x : Fin n → α} {j : Fin n} : decisionIndexTarget a x j = false ↔ x j ≠ a := by
  rw [decisionIndexTarget_def, decide_eq_false_iff_not]

/-- Number of coordinates $i \in \mathrm{Fin}\,n$ at which a reconstruction $b$ agrees with a
target vector $z : \mathrm{Fin}\,n \to \Sigma$. -/
def reconstructScore [DecidableEq α] (z b : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i ↦ b i = z i)).card

/-- Definitional equality unfolding `reconstructScore`. -/
lemma reconstructScore_def [DecidableEq α] (z b : Fin n → α) :
    reconstructScore z b = (Finset.univ.filter (fun i ↦ b i = z i)).card := by rfl

/-- The reconstruction score of any two length-$n$ vectors is at most $n$. -/
lemma reconstructScore_le [DecidableEq α] (z b : Fin n → α) : reconstructScore z b ≤ n := by
  rw [reconstructScore_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Every vector achieves full reconstruction score $n$ against itself. -/
@[simp] lemma reconstructScore_self [DecidableEq α] (z : Fin n → α) :
    reconstructScore z z = n := by
  rw [reconstructScore_def]
  simp

/-- Symmetry of `reconstructScore` in its two vector arguments. -/
lemma reconstructScore_comm [DecidableEq α] (z b : Fin n → α) :
    reconstructScore z b = reconstructScore b z := by
  rw [reconstructScore_def, reconstructScore_def]
  congr 1
  ext i
  simp [eq_comm]

/-- Success predicate for the pair-identification problem: output pair `(a, j)` satisfies
$a = z_j$. -/
def pairSuccess (z : Fin n → α) (out : α × Fin n) : Prop :=
  out.1 = z out.2

/-- Definitional equality unfolding `pairSuccess`. -/
lemma pairSuccess_def (z : Fin n → α) (out : α × Fin n) :
    pairSuccess z out = (out.1 = z out.2) := by rfl

/-- Characterization of `pairSuccess` as `out.1 = z out.2`. -/
@[simp, grind =] lemma pairSuccess_iff {z : Fin n → α} {out : α × Fin n} :
    pairSuccess z out ↔ out.1 = z out.2 := by rfl

/-- Decidability of `pairSuccess` whenever the alphabet $\Sigma$ has decidable equality. -/
instance instDecidablePairSuccess [DecidableEq α] (z : Fin n → α) (out : α × Fin n) :
    Decidable (pairSuccess z out) :=
  decidable_of_iff (out.1 = z out.2) pairSuccess_iff.symm

/-- Non-vacuity witness: there exists a nontrivial zero-bit randomized one-way protocol over
`Bool` for $n = 2$ achieving exact uniform success probability $1 / 2$ on `searchIndexSuccess`. -/
theorem exists_randOneWayProtocol_searchIndexSuccess_half :
    ∃ π : RandOneWayProtocol (Fin 2 → Bool) (Fin 2) Unit Bool Bool,
      (∃ r₁ r₂ x j, π.run r₁ x j ≠ π.run r₂ x j) ∧
        uniformProb
          (fun p : Bool × (Fin 2 → Bool) × Fin 2 ↦
            searchIndexSuccess p.2.1 p.2.2 (π.run p.1 p.2.1 p.2.2)) = 1 / 2 := by
  let π : RandOneWayProtocol (Fin 2 → Bool) (Fin 2) Unit Bool Bool :=
    ⟨fun _ _ ↦ (), fun r _ _ ↦ r⟩
  refine ⟨π, ⟨true, false, fun _ ↦ false, 0, by simp [π]⟩, ?_⟩
  rw [uniformProb_eq_uniformExpect_indicator, uniformExpect_prod]
  have hinner : ∀ xj : (Fin 2 → Bool) × Fin 2,
      uniformExpect (fun r : Bool ↦
        if searchIndexSuccess xj.1 xj.2 (π.run r xj.1 xj.2) then (1 : ℝ) else 0) = 1 / 2 := by
    intro ⟨x, j⟩
    rw [uniformExpect_def, Fintype.sum_bool, Fintype.card_bool]
    cases hx : x j <;> simp [π, hx]
  have hswap :
      uniformExpect (fun r : Bool ↦
        uniformExpect (fun xj : (Fin 2 → Bool) × Fin 2 ↦
          if searchIndexSuccess xj.1 xj.2 (π.run r xj.1 xj.2) then (1 : ℝ) else 0)) =
        uniformExpect (fun xj : (Fin 2 → Bool) × Fin 2 ↦
          uniformExpect (fun r : Bool ↦
            if searchIndexSuccess xj.1 xj.2 (π.run r xj.1 xj.2) then (1 : ℝ) else 0)) := by
    rw [uniformExpect_def, uniformExpect_def]
    simp_rw [uniformExpect_def]
    rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, Finset.sum_comm, mul_comm]
  rw [hswap]
  simp_rw [hinner]
  exact uniformExpect_const (1 / 2 : ℝ)

/-- Non-vacuity witness: there exists a nontrivial $1$-bit randomized token streaming algorithm
that solves `pairSuccess` with probability $1$ on streams encoding length-$2$ Boolean vectors. -/
theorem exists_randTokenStreamingAlgorithm_pairSuccess :
    ∃ A : RandTokenStreamingAlgorithm (Fin 2 × Bool) Unit Bool (Bool × Fin 2) Bool,
      (∃ (r₁ r₂ : Bool) (z : Fin 2 → Bool),
        A.runStream r₁ [(0, z 0), (1, z 1)] [] ≠ A.runStream r₂ [(0, z 0), (1, z 1)] []) ∧
      (∀ (r : Bool) (z : Fin 2 → Bool) (ys : List Unit),
        pairSuccess z (A.runStream r [(0, z 0), (1, z 1)] ys)) ∧
      uniformProb
        (fun p : Bool × (Fin 2 → Bool) ↦
          pairSuccess p.2 (A.runStream p.1 [(0, p.2 0), (1, p.2 1)] [])) = 1 := by
  let A : RandTokenStreamingAlgorithm (Fin 2 × Bool) Unit Bool (Bool × Fin 2) Bool :=
    { init := fun _ ↦ false
      step₁ := fun r s tok ↦ if tok.1 = (if r then 1 else 0) then tok.2 else s
      step₂ := fun _ s _ ↦ s
      out := fun r s ↦ (s, if r then 1 else 0) }
  have hphase2 : ∀ (r : Bool) (s : Bool) (ys : List Unit), A.runPhaseTwo r s ys = s := by
    intro r s ys
    induction ys with
    | nil => rfl
    | cons _ ys ih => simpa [A] using ih
  have hrun : ∀ (r : Bool) (z : Fin 2 → Bool) (ys : List Unit),
      A.runStream r [(0, z 0), (1, z 1)] ys = (z (if r then 1 else 0), if r then 1 else 0) := by
    intro r z ys
    rw [RandTokenStreamingAlgorithm.runStream_apply, hphase2,
      RandTokenStreamingAlgorithm.runPhaseOne_def]
    cases r <;> simp [A]
  refine ⟨A, ⟨true, false, fun _ ↦ false,
    by rw [hrun true (fun _ ↦ false) [], hrun false (fun _ ↦ false) []]; decide⟩, ?_, ?_⟩
  · intro r z ys
    rw [hrun, pairSuccess_iff]
  · have hall : ∀ p : Bool × (Fin 2 → Bool),
        pairSuccess p.2 (A.runStream p.1 [(0, p.2 0), (1, p.2 1)] []) := by
      intro ⟨r, z⟩
      rw [hrun, pairSuccess_iff]
    rw [uniformProb_def]
    have hfilt :
        Finset.univ.filter
          (fun p : Bool × (Fin 2 → Bool) ↦
            pairSuccess p.2 (A.runStream p.1 [(0, p.2 0), (1, p.2 1)] [])) = Finset.univ :=
      Finset.filter_eq_self.mpr fun p _ ↦ hall p
    rw [hfilt, Finset.card_univ]
    exact div_self (card_ne_zero_real (Ω := Bool × (Fin 2 → Bool)))

end CanonicalProblems

end CommunicationComplexity
