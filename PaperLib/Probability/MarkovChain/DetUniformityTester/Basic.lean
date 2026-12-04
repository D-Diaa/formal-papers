module

public import PaperLib.Optimization.Nonconvex.SparseRecovery.Basic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Finite-State Deterministic and Randomized Uniformity Testers

General foundational structures and theorems for finite-memory uniformity testing over an
arbitrary finite alphabet `X` and finite state space `Q` under standard Lean axioms:

1. **Discrete distributions, alternative sets, conditional pair probabilities, and collision
   probability**: basic nonnegativity and summation lemmas for `ProbabilityTheory.uniformDist`,
   the strict and non-strict composite alternative sets `altHypothesisSet` and
   `altHypothesisSetGe` (with non-emptiness witness via Dirac point masses), pairwise conditional
   probabilities `condPairProb`, vector $\ell^q$ bridges to `PaperLib.Matrix.coordLpNorm`, and
   collision probability `collisionProb`.
2. **Finite-state uniformity testers and induced Markov chains**: deterministic testers
   `DetUniformityTester Q X` and randomized testers `RandUniformityTester Q X`, canonical embedding
   `DetUniformityTester.toRandTester`, induced transition matrices `inducedMatrix` (with row-
   stochasticity for all powers), $t$-step and Cesàro decision probabilities `stepDecisionProb`,
   `cesaroDecisionProb`, stationary errors `stationaryErrorH0`/`stationaryErrorH1`, asymptotic
   decision probabilities `asymptoticDecisionProb`, Type-I/II error probabilities `errorProbH0`/
   `errorProbH1`, and Cesàro convergence under `Matrix.IsUnichain`.
3. **Minimax memory complexity and non-vacuity witnesses**: `detMinimaxMemory` and
   `randMinimaxMemory`, the inequality `randMinimaxMemory_le_detMinimaxMemory`, guarded attainment
   lemmas, and explicit `[Nontrivial]` `Fin 2` witnesses.

## Main declarations

* `ProbabilityTheory.uniformDist_nonneg`, `ProbabilityTheory.sum_uniformDist`.
* `ProbabilityTheory.altHypothesisSet`, `ProbabilityTheory.altHypothesisSetGe`,
  `ProbabilityTheory.tvDistVec_pi_single_uniformDist`,
  `ProbabilityTheory.altHypothesisSet_nonempty`.
* `ProbabilityTheory.condPairProb`, `ProbabilityTheory.condPairProb_uniformDist`.
* `ProbabilityTheory.tvDistVec_eq_half_coordLpNorm_one`, `ProbabilityTheory.collisionProb`,
  `ProbabilityTheory.collisionProb_eq_coordLpNorm_two_sq`,
  `ProbabilityTheory.collisionProb_uniformDist`.
* `ProbabilityTheory.DetUniformityTester`, `ProbabilityTheory.RandUniformityTester`,
  `ProbabilityTheory.DetUniformityTester.toRandTester`,
  `ProbabilityTheory.RandUniformityTester.inducedMatrix`,
  `ProbabilityTheory.RandUniformityTester.stepDecisionProb`,
  `ProbabilityTheory.RandUniformityTester.cesaroDecisionProb`,
  `ProbabilityTheory.RandUniformityTester.stationaryErrorH0`,
  `ProbabilityTheory.RandUniformityTester.stationaryErrorH1`,
  `ProbabilityTheory.RandUniformityTester.asymptoticDecisionProb`,
  `ProbabilityTheory.RandUniformityTester.errorProbH0`,
  `ProbabilityTheory.RandUniformityTester.errorProbH1`,
  `ProbabilityTheory.RandUniformityTester.tendsto_cesaro_Icc_of_isUnichain`.
* `ProbabilityTheory.detMinimaxMemory`, `ProbabilityTheory.randMinimaxMemory`,
  `ProbabilityTheory.randMinimaxMemory_le_detMinimaxMemory`,
  `ProbabilityTheory.detTwoStateUniformWitness`.
-/

@[expose] public section

open Filter Finset Matrix
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Uniform distribution properties, alternative hypothesis sets, and norms -/

section Distributions

/-- Every coordinate of `uniformDist X` is nonnegative. -/
theorem uniformDist_nonneg (X : Type*) [Fintype X] (x : X) :
    0 ≤ uniformDist X x := by
  rw [uniformDist_apply]
  positivity

/-- For any nonempty finite alphabet `X`, the coordinates of `uniformDist X` sum to `1`. -/
theorem sum_uniformDist (X : Type*) [Fintype X] [Nonempty X] :
    ∑ x : X, uniformDist X x = 1 :=
  (isProbDist_uniformDist X).sum_eq_one

/-- The strict composite alternative hypothesis set
`{q | IsProbDist q ∧ ε < tvDistVec q (uniformDist X)}`. -/
def altHypothesisSet (X : Type*) [Fintype X] (ε : ℝ) : Set (X → ℝ) :=
  {q | IsProbDist q ∧ ε < tvDistVec q (uniformDist X)}

/-- Unfolding formula for `altHypothesisSet`. -/
theorem altHypothesisSet_def (X : Type*) [Fintype X] (ε : ℝ) :
    altHypothesisSet X ε = {q | IsProbDist q ∧ ε < tvDistVec q (uniformDist X)} :=
  rfl

/-- Membership characterization for `altHypothesisSet`. -/
@[simp, grind =]
theorem mem_altHypothesisSet_iff {X : Type*} [Fintype X] {ε : ℝ} {q : X → ℝ} :
    q ∈ altHypothesisSet X ε ↔ IsProbDist q ∧ ε < tvDistVec q (uniformDist X) :=
  Iff.rfl

/-- The non-strict composite alternative hypothesis set
`{q | IsProbDist q ∧ ε ≤ tvDistVec q (uniformDist X)}`. -/
def altHypothesisSetGe (X : Type*) [Fintype X] (ε : ℝ) : Set (X → ℝ) :=
  {q | IsProbDist q ∧ ε ≤ tvDistVec q (uniformDist X)}

/-- Unfolding formula for `altHypothesisSetGe`. -/
theorem altHypothesisSetGe_def (X : Type*) [Fintype X] (ε : ℝ) :
    altHypothesisSetGe X ε = {q | IsProbDist q ∧ ε ≤ tvDistVec q (uniformDist X)} :=
  rfl

/-- Membership characterization for `altHypothesisSetGe`. -/
@[simp, grind =]
theorem mem_altHypothesisSetGe_iff {X : Type*} [Fintype X] {ε : ℝ} {q : X → ℝ} :
    q ∈ altHypothesisSetGe X ε ↔ IsProbDist q ∧ ε ≤ tvDistVec q (uniformDist X) :=
  Iff.rfl

/-- The strict alternative hypothesis set is contained in the non-strict alternative set. -/
theorem altHypothesisSet_subset_altHypothesisSetGe (X : Type*) [Fintype X] (ε : ℝ) :
    altHypothesisSet X ε ⊆ altHypothesisSetGe X ε := by
  intro _ ⟨hq, hε⟩
  exact ⟨hq, hε.le⟩

/-- Antitonicity of `altHypothesisSet` in the distance threshold `ε`. -/
theorem altHypothesisSet_subset_of_le (X : Type*) [Fintype X] {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    altHypothesisSet X ε₂ ⊆ altHypothesisSet X ε₁ := by
  intro _ ⟨hq, hlt⟩
  exact ⟨hq, hε.trans_lt hlt⟩

/-- Total variation distance between a Dirac point mass `Pi.single x₀ 1` and `uniformDist X`
equals `1 - (Fintype.card X : ℝ)⁻¹`. -/
theorem tvDistVec_pi_single_uniformDist {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (x₀ : X) :
    tvDistVec (Pi.single x₀ (1 : ℝ)) (uniformDist X) = 1 - (Fintype.card X : ℝ)⁻¹ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_le : (Fintype.card X : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  rw [tvDistVec_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
  have h0 :
      |(Pi.single x₀ (1 : ℝ) : X → ℝ) x₀ - uniformDist X x₀| =
        1 - (Fintype.card X : ℝ)⁻¹ := by
    rw [Pi.single_eq_same, uniformDist_apply, abs_of_nonneg (by linarith)]
  have hrest :
      ∑ x ∈ Finset.univ.erase x₀, |(Pi.single x₀ (1 : ℝ) : X → ℝ) x - uniformDist X x| =
        ((Fintype.card X : ℝ) - 1) * (Fintype.card X : ℝ)⁻¹ := by
    have hcongr :
        ∑ x ∈ Finset.univ.erase x₀, |(Pi.single x₀ (1 : ℝ) : X → ℝ) x - uniformDist X x| =
          ∑ _x ∈ Finset.univ.erase x₀, (Fintype.card X : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx), uniformDist_apply, zero_sub, abs_neg,
          abs_of_pos (by positivity)]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [h0, hrest]
  field_simp [hcard_pos.ne']
  ring

/-- Whenever `X` is nonempty and `ε < 1 - (Fintype.card X : ℝ)⁻¹`, `altHypothesisSet X ε` is
nonempty. -/
theorem altHypothesisSet_nonempty {X : Type*} [Fintype X] [Nonempty X] {ε : ℝ}
    (hε : ε < 1 - (Fintype.card X : ℝ)⁻¹) :
    (altHypothesisSet X ε).Nonempty := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨Pi.single x₀ (1 : ℝ), ?_⟩
  rw [mem_altHypothesisSet_iff]
  exact ⟨isProbDist_pi_single x₀, by rwa [tvDistVec_pi_single_uniformDist x₀]⟩

/-- The conditional probability `p i / (p i + p j)` of symbol `i` restricted to `{i, j}`. -/
noncomputable def condPairProb {X : Type*} (p : X → ℝ) (i j : X) : ℝ :=
  p i / (p i + p j)

/-- Unfolding formula for `condPairProb`. -/
theorem condPairProb_def {X : Type*} (p : X → ℝ) (i j : X) :
    condPairProb p i j = p i / (p i + p j) :=
  rfl

/-- Evaluation of `condPairProb`. -/
@[simp, grind =]
theorem condPairProb_apply {X : Type*} (p : X → ℝ) (i j : X) :
    condPairProb p i j = p i / (p i + p j) :=
  rfl

/-- Symmetry of the denominator in `condPairProb`: `p i / (p j + p i) = condPairProb p i j`. -/
theorem condPairProb_comm_denom {X : Type*} (p : X → ℝ) (i j : X) :
    p i / (p j + p i) = condPairProb p i j := by
  rw [condPairProb_apply, add_comm]

/-- Nonnegativity of `condPairProb` when `0 ≤ p i` and `0 ≤ p j`. -/
theorem condPairProb_nonneg {X : Type*} {p : X → ℝ} {i j : X}
    (hi : 0 ≤ p i) (hj : 0 ≤ p j) : 0 ≤ condPairProb p i j := by
  rw [condPairProb_apply]
  positivity

/-- Upper bound `condPairProb p i j ≤ 1` when `0 ≤ p i` and `0 ≤ p j`. -/
theorem condPairProb_le_one {X : Type*} {p : X → ℝ} {i j : X}
    (hi : 0 ≤ p i) (hj : 0 ≤ p j) : condPairProb p i j ≤ 1 := by
  rw [condPairProb_apply]
  rcases eq_or_lt_of_le (add_nonneg hi hj) with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right hj)

/-- Complementary pairwise conditional probabilities sum to `1` whenever `p i + p j ≠ 0`. -/
theorem condPairProb_add_condPairProb_swap {X : Type*} {p : X → ℝ} {i j : X}
    (h : p i + p j ≠ 0) : condPairProb p i j + condPairProb p j i = 1 := by
  rw [condPairProb_apply, condPairProb_apply, add_comm (p j) (p i), ← add_div, div_self h]

/-- Self-conditional probability `condPairProb p i i = 1 / 2` whenever `p i ≠ 0`. -/
theorem condPairProb_self {X : Type*} {p : X → ℝ} {i : X} (h : p i ≠ 0) :
    condPairProb p i i = 1 / 2 := by
  rw [condPairProb_apply, show p i + p i = 2 * p i by ring, div_mul_eq_div_div_swap, div_self h]

/-- Under `uniformDist X` (for nonempty `X`), every pairwise conditional probability is `1 / 2`. -/
theorem condPairProb_uniformDist (X : Type*) [Fintype X] [Nonempty X] (i j : X) :
    condPairProb (uniformDist X) i j = 1 / 2 := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hu : uniformDist X i ≠ 0 := by
    rw [uniformDist_apply]
    exact inv_ne_zero hcard
  simpa [condPairProb_apply, uniformDist_apply] using condPairProb_self hu

/-- Total variation distance is half the coordinate `ℓ¹` norm
`PaperLib.Matrix.coordLpNorm 1 (p - q)`. -/
theorem tvDistVec_eq_half_coordLpNorm_one {X : Type*} [Fintype X] (p q : X → ℝ) :
    tvDistVec p q = (1 / 2 : ℝ) * PaperLib.Matrix.coordLpNorm 1 (p - q) := by
  simp [tvDistVec_apply, PaperLib.Matrix.coordLpNorm_one_eq_sum_abs]

/-- The collision probability `∑ i : X, (p i) ^ 2` of `p : X → ℝ`. -/
def collisionProb {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  ∑ i : X, (p i) ^ 2

/-- Unfolding formula for `collisionProb`. -/
theorem collisionProb_def {X : Type*} [Fintype X] (p : X → ℝ) :
    collisionProb p = ∑ i : X, (p i) ^ 2 :=
  rfl

/-- Nonnegativity of the collision probability. -/
theorem collisionProb_nonneg {X : Type*} [Fintype X] (p : X → ℝ) :
    0 ≤ collisionProb p := by
  rw [collisionProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For any probability distribution `p`, `collisionProb p ≤ 1`. -/
theorem collisionProb_le_one {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    collisionProb p ≤ 1 := by
  rw [collisionProb_def]
  calc ∑ i : X, (p i) ^ 2
      ≤ ∑ i : X, p i := Finset.sum_le_sum fun i _ ↦ by nlinarith [hp.nonneg i, hp.le_one i]
    _ = 1 := hp.sum_eq_one

/-- Collision probability equals the squared `ℓ²` norm `(PaperLib.Matrix.coordLpNorm 2 p) ^ 2`. -/
theorem collisionProb_eq_coordLpNorm_two_sq {X : Type*} [Fintype X] (p : X → ℝ) :
    collisionProb p = (PaperLib.Matrix.coordLpNorm 2 p) ^ 2 := by
  rw [collisionProb_def, PaperLib.Matrix.coordLpNorm_def]
  have hnonneg : 0 ≤ ∑ i : X, |p i| ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsum : ∑ i : X, (p i) ^ 2 = ∑ i : X, |p i| ^ (2 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← sq_abs (p i), ← Real.rpow_natCast |p i| 2]
      norm_num
  rw [hsum, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num

/-- Collision probability of `uniformDist X` (for nonempty `X`) is `(Fintype.card X : ℝ)⁻¹`. -/
@[simp, grind =]
theorem collisionProb_uniformDist (X : Type*) [Fintype X] [Nonempty X] :
    collisionProb (uniformDist X) = (Fintype.card X : ℝ)⁻¹ := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [collisionProb_def]
  simp only [uniformDist_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end Distributions

/-! ### 2. Finite-state uniformity testers, induced Markov chains, and asymptotic error -/

section Testers

/-- A deterministic uniformity tester with state space `Q` and input alphabet `X`, consisting of
an initial memory state `sInit : Q`, a time-invariant state transition function `step : Q → X → Q`,
and a binary decision rule `decide : Q → Bool` (`false` for null, `true` for alternative). -/
@[ext]
structure DetUniformityTester (Q X : Type*) where
  /-- Initial memory state `sInit : Q`. -/
  sInit : Q
  /-- Deterministic state transition function `Q → X → Q`. -/
  step : Q → X → Q
  /-- Binary decision rule `Q → Bool` (`false` for null, `true` for alternative). -/
  decide : Q → Bool

/-- A randomized uniformity tester with finite state space `Q` and input alphabet `X`, specified
by an initial memory state `sInit : Q`, transition probabilities `transProb (i, j) m ∈ [0, 1]` on
input symbol `m : X`, and a binary decision rule `decide : Q → Bool`. -/
@[ext]
structure RandUniformityTester (Q X : Type*) [Fintype Q] where
  /-- Initial memory state `sInit : Q`. -/
  sInit : Q
  /-- Transition probability table from state `i` to state `j` on symbol `m`. -/
  transProb : (Q × Q) → X → ℝ
  /-- Binary decision rule `Q → Bool` (`false` for null, `true` for alternative). -/
  decide : Q → Bool
  /-- Entrywise nonnegativity of transition probabilities. -/
  transProb_nonneg : ∀ i j m, 0 ≤ transProb (i, j) m
  /-- For each state `i` and symbol `m`, transition probabilities sum to `1`. -/
  sum_transProb_eq_one : ∀ i m, ∑ j : Q, transProb (i, j) m = 1

/-- Canonical embedding of a deterministic tester as a randomized tester. -/
def DetUniformityTester.toRandTester {Q X : Type*} [Fintype Q] [DecidableEq Q]
    (T : DetUniformityTester Q X) : RandUniformityTester Q X where
  sInit := T.sInit
  transProb := fun (i, j) m ↦ if T.step i m = j then 1 else 0
  decide := T.decide
  transProb_nonneg := by intro i j m; dsimp; split_ifs <;> norm_num
  sum_transProb_eq_one := by intro i m; dsimp; simp

/-- `toRandTester` preserves the initial state. -/
@[simp, grind =]
theorem DetUniformityTester.toRandTester_sInit {Q X : Type*} [Fintype Q] [DecidableEq Q]
    (T : DetUniformityTester Q X) : T.toRandTester.sInit = T.sInit :=
  rfl

/-- `toRandTester` preserves the decision function. -/
@[simp, grind =]
theorem DetUniformityTester.toRandTester_decide {Q X : Type*} [Fintype Q] [DecidableEq Q]
    (T : DetUniformityTester Q X) : T.toRandTester.decide = T.decide :=
  rfl

/-- Evaluation of the transition probability table of `T.toRandTester`. -/
@[simp, grind =]
theorem DetUniformityTester.toRandTester_transProb {Q X : Type*} [Fintype Q] [DecidableEq Q]
    (T : DetUniformityTester Q X) (i j : Q) (m : X) :
    T.toRandTester.transProb (i, j) m = if T.step i m = j then 1 else 0 :=
  rfl

/-- The Markov transition matrix `P(p) : Matrix Q Q ℝ` induced on a randomized tester `T` by
`p : X → ℝ`, with `(i, j)`-entry `∑ m : X, T.transProb (i, j) m * p m`. -/
def RandUniformityTester.inducedMatrix {Q X : Type*} [Fintype Q] [Fintype X]
    (T : RandUniformityTester Q X) (p : X → ℝ) : Matrix Q Q ℝ :=
  Matrix.of fun i j ↦ ∑ m : X, T.transProb (i, j) m * p m

/-- Unfolding formula for `RandUniformityTester.inducedMatrix`. -/
theorem RandUniformityTester.inducedMatrix_def {Q X : Type*} [Fintype Q] [Fintype X]
    (T : RandUniformityTester Q X) (p : X → ℝ) :
    T.inducedMatrix p = Matrix.of fun i j ↦ ∑ m : X, T.transProb (i, j) m * p m :=
  rfl

/-- Entrywise evaluation of `RandUniformityTester.inducedMatrix`. -/
@[simp, grind =]
theorem RandUniformityTester.inducedMatrix_apply {Q X : Type*} [Fintype Q] [Fintype X]
    (T : RandUniformityTester Q X) (p : X → ℝ) (i j : Q) :
    T.inducedMatrix p i j = ∑ m : X, T.transProb (i, j) m * p m :=
  rfl

/-- For any probability distribution `p`, `T.inducedMatrix p` is row-stochastic. -/
theorem RandUniformityTester.isStochasticMatrix_inducedMatrix {Q X : Type*} [Fintype Q]
    [Fintype X] (T : RandUniformityTester Q X) {p : X → ℝ} (hp : IsProbDist p) :
    IsStochasticMatrix (T.inducedMatrix p) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [inducedMatrix_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (T.transProb_nonneg i j m) (hp.nonneg m)
  · simp only [inducedMatrix_apply]
    rw [Finset.sum_comm]
    calc ∑ m : X, ∑ j : Q, T.transProb (i, j) m * p m
        = ∑ m : X, (∑ j : Q, T.transProb (i, j) m) * p m :=
          Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul ..).symm
      _ = ∑ m : X, p m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [T.sum_transProb_eq_one i m, one_mul]
      _ = 1 := hp.sum_eq_one

/-- For every step `t : ℕ` and probability distribution `p`, `(T.inducedMatrix p) ^ t` is
row-stochastic. -/
theorem RandUniformityTester.isStochasticMatrix_inducedMatrix_pow {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) {p : X → ℝ}
    (hp : IsProbDist p) (t : ℕ) :
    IsStochasticMatrix (T.inducedMatrix p ^ t) := by
  rw [isStochasticMatrix_iff_mem_rowStochastic]
  exact Submonoid.pow_mem (rowStochastic ℝ Q)
    ((isStochasticMatrix_iff_mem_rowStochastic _).mp (T.isStochasticMatrix_inducedMatrix hp)) t

/-- The Markov transition matrix induced on a deterministic tester `T` by `p`. -/
def DetUniformityTester.inducedMatrix {Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X]
    (T : DetUniformityTester Q X) (p : X → ℝ) : Matrix Q Q ℝ :=
  T.toRandTester.inducedMatrix p

/-- Unfolding formula for `DetUniformityTester.inducedMatrix`. -/
theorem DetUniformityTester.inducedMatrix_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) (p : X → ℝ) :
    T.inducedMatrix p = T.toRandTester.inducedMatrix p :=
  rfl

/-- Entrywise evaluation of `DetUniformityTester.inducedMatrix`. -/
@[simp, grind =]
theorem DetUniformityTester.inducedMatrix_apply {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) (p : X → ℝ) (i j : Q) :
    T.inducedMatrix p i j = ∑ m ∈ Finset.univ.filter (fun m : X ↦ T.step i m = j), p m := by
  rw [inducedMatrix_def, RandUniformityTester.inducedMatrix_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [toRandTester_transProb]
  split_ifs <;> ring

/-- For any probability distribution `p`, `T.inducedMatrix p` is row-stochastic. -/
theorem DetUniformityTester.isStochasticMatrix_inducedMatrix {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : DetUniformityTester Q X) {p : X → ℝ}
    (hp : IsProbDist p) :
    IsStochasticMatrix (T.inducedMatrix p) := by
  rw [inducedMatrix_def]
  exact T.toRandTester.isStochasticMatrix_inducedMatrix hp

/-- Probability that `T.decide` outputs `b` at time step `t` under i.i.d. samples from `p`. -/
def RandUniformityTester.stepDecisionProb {Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X]
    (T : RandUniformityTester Q X) (p : X → ℝ) (b : Bool) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Q ↦ T.decide s = b), ((T.inducedMatrix p ^ t) T.sInit s)

/-- Unfolding formula for `RandUniformityTester.stepDecisionProb`. -/
theorem RandUniformityTester.stepDecisionProb_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ) (b : Bool) (t : ℕ) :
    T.stepDecisionProb p b t =
      ∑ s ∈ Finset.univ.filter (fun s : Q ↦ T.decide s = b),
        ((T.inducedMatrix p ^ t) T.sInit s) :=
  rfl

/-- Nonnegativity of `stepDecisionProb` when `p` is a probability distribution. -/
theorem RandUniformityTester.stepDecisionProb_nonneg {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : RandUniformityTester Q X) {p : X → ℝ} (hp : IsProbDist p)
    (b : Bool) (t : ℕ) :
    0 ≤ T.stepDecisionProb p b t := by
  rw [stepDecisionProb_def]
  exact Finset.sum_nonneg fun s _ ↦ (T.isStochasticMatrix_inducedMatrix_pow hp t).nonneg T.sInit s

/-- At any time `t`, decision probabilities for `true` and `false` sum to `1`. -/
theorem RandUniformityTester.stepDecisionProb_true_add_stepDecisionProb_false {Q X : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) {p : X → ℝ}
    (hp : IsProbDist p) (t : ℕ) :
    T.stepDecisionProb p true t + T.stepDecisionProb p false t = 1 := by
  simp only [stepDecisionProb_def]
  have hcompl : Finset.univ.filter (fun s : Q ↦ T.decide s = false) =
      (Finset.univ.filter (fun s : Q ↦ T.decide s = true))ᶜ := by
    ext s; simp
  rw [hcompl, Finset.sum_add_sum_compl]
  exact (T.isStochasticMatrix_inducedMatrix_pow hp t).row_sum T.sInit

/-- Upper bound `stepDecisionProb ≤ 1` when `p` is a probability distribution. -/
theorem RandUniformityTester.stepDecisionProb_le_one {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : RandUniformityTester Q X) {p : X → ℝ} (hp : IsProbDist p)
    (b : Bool) (t : ℕ) :
    T.stepDecisionProb p b t ≤ 1 := by
  have hsum := T.stepDecisionProb_true_add_stepDecisionProb_false hp t
  cases b
  · linarith [T.stepDecisionProb_nonneg hp true t]
  · linarith [T.stepDecisionProb_nonneg hp false t]

/-- The `N`-step Cesàro average decision probability
`(1 / N) * ∑ t ∈ Finset.Icc 1 N, T.stepDecisionProb p b t`. -/
noncomputable def RandUniformityTester.cesaroDecisionProb {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ)
    (b : Bool) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, T.stepDecisionProb p b t

/-- Unfolding formula for `RandUniformityTester.cesaroDecisionProb`. -/
theorem RandUniformityTester.cesaroDecisionProb_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ) (b : Bool) (N : ℕ) :
    T.cesaroDecisionProb p b N =
      (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, T.stepDecisionProb p b t :=
  rfl

/-- Stationary Type-I error probability `∑_{s : decide s = true} π s`. -/
def RandUniformityTester.stationaryErrorH0 {Q X : Type*} [Fintype Q]
    (T : RandUniformityTester Q X) (π : Q → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Q ↦ T.decide s = true), π s

/-- Unfolding formula for `RandUniformityTester.stationaryErrorH0`. -/
theorem RandUniformityTester.stationaryErrorH0_def {Q X : Type*} [Fintype Q]
    (T : RandUniformityTester Q X) (π : Q → ℝ) :
    T.stationaryErrorH0 π =
      ∑ s ∈ Finset.univ.filter (fun s : Q ↦ T.decide s = true), π s :=
  rfl

/-- Stationary Type-II error probability `∑_{s : decide s = false} π s`. -/
def RandUniformityTester.stationaryErrorH1 {Q X : Type*} [Fintype Q]
    (T : RandUniformityTester Q X) (π : Q → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Q ↦ T.decide s = false), π s

/-- Unfolding formula for `RandUniformityTester.stationaryErrorH1`. -/
theorem RandUniformityTester.stationaryErrorH1_def {Q X : Type*} [Fintype Q]
    (T : RandUniformityTester Q X) (π : Q → ℝ) :
    T.stationaryErrorH1 π =
      ∑ s ∈ Finset.univ.filter (fun s : Q ↦ T.decide s = false), π s :=
  rfl

/-- Complementary error identity: if `∑ s, π s = 1`, stationary Type-I and Type-II errors sum
to `1`. -/
theorem RandUniformityTester.stationaryErrorH0_add_stationaryErrorH1 {Q X : Type*} [Fintype Q]
    (T : RandUniformityTester Q X) {π : Q → ℝ} (hπ : ∑ s : Q, π s = 1) :
    T.stationaryErrorH0 π + T.stationaryErrorH1 π = 1 := by
  classical
  rw [stationaryErrorH0_def, stationaryErrorH1_def]
  have hcompl : Finset.univ.filter (fun s : Q ↦ T.decide s = false) =
      (Finset.univ.filter (fun s : Q ↦ T.decide s = true))ᶜ := by
    ext s; simp
  rw [hcompl, Finset.sum_add_sum_compl]
  exact hπ

/-- Under any distribution `π` with `∑ s, π s = 1`, the maximum of `stationaryErrorH0 π` and
`stationaryErrorH1 π` is at least `1 / 2`. -/
theorem RandUniformityTester.half_le_max_stationaryError {Q X : Type*} [Fintype Q]
    (T : RandUniformityTester Q X) {π : Q → ℝ} (hπ : ∑ s : Q, π s = 1) :
    (1 / 2 : ℝ) ≤ max (T.stationaryErrorH0 π) (T.stationaryErrorH1 π) := by
  have hsum := T.stationaryErrorH0_add_stationaryErrorH1 hπ
  rcases le_total (T.stationaryErrorH0 π) (T.stationaryErrorH1 π) with hle | hle
  · rw [max_eq_right hle]; linarith
  · rw [max_eq_left hle]; linarith

/-- The asymptotic Cesàro decision probability as `N → ∞`. -/
noncomputable def RandUniformityTester.asymptoticDecisionProb {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ) (b : Bool) : ℝ :=
  limUnder atTop (fun N : ℕ ↦ T.cesaroDecisionProb p b N)

/-- Unfolding formula for `RandUniformityTester.asymptoticDecisionProb`. -/
theorem RandUniformityTester.asymptoticDecisionProb_def {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ) (b : Bool) :
    T.asymptoticDecisionProb p b = limUnder atTop (fun N : ℕ ↦ T.cesaroDecisionProb p b N) :=
  rfl

/-- Asymptotic Type-I error probability under `uniformDist X`. -/
noncomputable def RandUniformityTester.errorProbH0 {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : RandUniformityTester Q X) : ℝ :=
  T.asymptoticDecisionProb (uniformDist X) true

/-- Unfolding formula for `RandUniformityTester.errorProbH0`. -/
theorem RandUniformityTester.errorProbH0_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : RandUniformityTester Q X) :
    T.errorProbH0 = T.asymptoticDecisionProb (uniformDist X) true :=
  rfl

/-- Worst-case asymptotic Type-II error probability over `altHypothesisSet X ε`. -/
noncomputable def RandUniformityTester.errorProbH1 {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : RandUniformityTester Q X) (ε : ℝ) : ℝ :=
  sSup ((fun p : X → ℝ ↦ T.asymptoticDecisionProb p false) '' altHypothesisSet X ε)

/-- Unfolding formula for `RandUniformityTester.errorProbH1`. -/
theorem RandUniformityTester.errorProbH1_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : RandUniformityTester Q X) (ε : ℝ) :
    T.errorProbH1 ε =
      sSup ((fun p : X → ℝ ↦ T.asymptoticDecisionProb p false) '' altHypothesisSet X ε) :=
  rfl

/-- Rewriting `cesaroDecisionProb` via the `N`-step Cesàro state distribution vector. -/
theorem RandUniformityTester.cesaroDecisionProb_eq_sum_cesaroState {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ) (b : Bool)
    (N : ℕ) :
    T.cesaroDecisionProb p b N =
      ∑ s ∈ Finset.univ.filter (fun s : Q ↦ T.decide s = b),
        ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit) s := by
  rw [cesaroDecisionProb_def]
  simp only [stepDecisionProb_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Convergence of `cesaroDecisionProb` when the `N`-step Cesàro state distribution converges. -/
theorem RandUniformityTester.tendsto_cesaroDecisionProb_of_tendsto_cesaro {Q X : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ)
    (b : Bool) {π : Q → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    Tendsto (fun N : ℕ ↦ T.cesaroDecisionProb p b N)
      atTop (𝓝 (∑ s ∈ Finset.univ.filter (fun s : Q ↦ T.decide s = b), π s)) := by
  simp_rw [T.cesaroDecisionProb_eq_sum_cesaroState p b]
  exact tendsto_finsetSum _ fun s _ ↦ (tendsto_pi_nhds.mp hlim) s

/-- Convergence of `cesaroDecisionProb p true` to `stationaryErrorH0 π`. -/
theorem RandUniformityTester.tendsto_cesaroDecisionProb_true {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ) {π : Q → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    Tendsto (fun N : ℕ ↦ T.cesaroDecisionProb p true N) atTop (𝓝 (T.stationaryErrorH0 π)) := by
  rw [stationaryErrorH0_def]
  exact T.tendsto_cesaroDecisionProb_of_tendsto_cesaro p true hlim

/-- Convergence of `cesaroDecisionProb p false` to `stationaryErrorH1 π`. -/
theorem RandUniformityTester.tendsto_cesaroDecisionProb_false {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ) {π : Q → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    Tendsto (fun N : ℕ ↦ T.cesaroDecisionProb p false N) atTop (𝓝 (T.stationaryErrorH1 π)) := by
  rw [stationaryErrorH1_def]
  exact T.tendsto_cesaroDecisionProb_of_tendsto_cesaro p false hlim

/-- Identification `asymptoticDecisionProb p true = stationaryErrorH0 π`. -/
theorem RandUniformityTester.asymptoticDecisionProb_true_eq_stationaryErrorH0 {Q X : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ)
    {π : Q → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    T.asymptoticDecisionProb p true = T.stationaryErrorH0 π := by
  rw [asymptoticDecisionProb_def]
  exact (T.tendsto_cesaroDecisionProb_true p hlim).limUnder_eq

/-- Identification `asymptoticDecisionProb p false = stationaryErrorH1 π`. -/
theorem RandUniformityTester.asymptoticDecisionProb_false_eq_stationaryErrorH1 {Q X : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ)
    {π : Q → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    T.asymptoticDecisionProb p false = T.stationaryErrorH1 π := by
  rw [asymptoticDecisionProb_def]
  exact (T.tendsto_cesaroDecisionProb_false p hlim).limUnder_eq

/-- Algebraic bridge between `1`-indexed Cesàro sum over `Finset.Icc 1 N` and `0`-indexed sum. -/
theorem sum_Icc_one_pow_apply_eq_sum_range_vecMul {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : Matrix Q Q ℝ) (i : Q) (N : ℕ) :
    (∑ t ∈ Finset.Icc 1 N, (P ^ t) i) = ∑ k ∈ Finset.range N, (P i) ᵥ* (P ^ k) := by
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  ext s
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add, pow_one, Matrix.mul_apply]

/-- Cesàro convergence for any unichain induced matrix `hU : (T.inducedMatrix p).IsUnichain`. -/
theorem RandUniformityTester.tendsto_cesaro_Icc_of_isUnichain {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ)
    (hU : (T.inducedMatrix p).IsUnichain) :
    Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 hU.stationary) := by
  have hrow : IsProbDist (T.inducedMatrix p T.sInit) :=
    isProbDist_iff.mpr
      ⟨fun s ↦ hU.isStochasticMatrix.nonneg T.sInit s, hU.isStochasticMatrix.row_sum T.sInit⟩
  refine (hU.tendsto_cesaro_vecMul_pow_of_isProbDist hrow).congr fun N ↦ ?_
  rw [sum_Icc_one_pow_apply_eq_sum_range_vecMul]

/-- For unichain `T.inducedMatrix p`, `asymptoticDecisionProb p true = stationaryErrorH0`. -/
theorem RandUniformityTester.asymptoticDecisionProb_true_of_isUnichain {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ)
    (hU : (T.inducedMatrix p).IsUnichain) :
    T.asymptoticDecisionProb p true = T.stationaryErrorH0 hU.stationary :=
  T.asymptoticDecisionProb_true_eq_stationaryErrorH0 p (T.tendsto_cesaro_Icc_of_isUnichain p hU)

/-- For unichain `T.inducedMatrix p`, `asymptoticDecisionProb p false = stationaryErrorH1`. -/
theorem RandUniformityTester.asymptoticDecisionProb_false_of_isUnichain {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : RandUniformityTester Q X) (p : X → ℝ)
    (hU : (T.inducedMatrix p).IsUnichain) :
    T.asymptoticDecisionProb p false = T.stationaryErrorH1 hU.stationary :=
  T.asymptoticDecisionProb_false_eq_stationaryErrorH1 p (T.tendsto_cesaro_Icc_of_isUnichain p hU)

/-- Deterministic tester wrapper for `stepDecisionProb`. -/
def DetUniformityTester.stepDecisionProb {Q X : Type*} [Fintype Q] [DecidableEq Q] [Fintype X]
    (T : DetUniformityTester Q X) (p : X → ℝ) (b : Bool) (t : ℕ) : ℝ :=
  T.toRandTester.stepDecisionProb p b t

/-- Unfolding formula for `DetUniformityTester.stepDecisionProb`. -/
theorem DetUniformityTester.stepDecisionProb_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) (p : X → ℝ) (b : Bool) (t : ℕ) :
    T.stepDecisionProb p b t = T.toRandTester.stepDecisionProb p b t :=
  rfl

/-- Deterministic tester wrapper for `cesaroDecisionProb`. -/
noncomputable def DetUniformityTester.cesaroDecisionProb {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) (p : X → ℝ) (b : Bool) (N : ℕ) : ℝ :=
  T.toRandTester.cesaroDecisionProb p b N

/-- Unfolding formula for `DetUniformityTester.cesaroDecisionProb`. -/
theorem DetUniformityTester.cesaroDecisionProb_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) (p : X → ℝ) (b : Bool) (N : ℕ) :
    T.cesaroDecisionProb p b N = T.toRandTester.cesaroDecisionProb p b N :=
  rfl

/-- Deterministic tester wrapper for `stationaryErrorH0`. -/
def DetUniformityTester.stationaryErrorH0 {Q X : Type*} [Fintype Q] [DecidableEq Q]
    (T : DetUniformityTester Q X) (π : Q → ℝ) : ℝ :=
  T.toRandTester.stationaryErrorH0 π

/-- Unfolding formula for `DetUniformityTester.stationaryErrorH0`. -/
theorem DetUniformityTester.stationaryErrorH0_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    (T : DetUniformityTester Q X) (π : Q → ℝ) :
    T.stationaryErrorH0 π = T.toRandTester.stationaryErrorH0 π :=
  rfl

/-- Deterministic tester wrapper for `stationaryErrorH1`. -/
def DetUniformityTester.stationaryErrorH1 {Q X : Type*} [Fintype Q] [DecidableEq Q]
    (T : DetUniformityTester Q X) (π : Q → ℝ) : ℝ :=
  T.toRandTester.stationaryErrorH1 π

/-- Unfolding formula for `DetUniformityTester.stationaryErrorH1`. -/
theorem DetUniformityTester.stationaryErrorH1_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    (T : DetUniformityTester Q X) (π : Q → ℝ) :
    T.stationaryErrorH1 π = T.toRandTester.stationaryErrorH1 π :=
  rfl

/-- Deterministic tester wrapper for `asymptoticDecisionProb`. -/
noncomputable def DetUniformityTester.asymptoticDecisionProb {Q X : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype X] (T : DetUniformityTester Q X) (p : X → ℝ) (b : Bool) : ℝ :=
  T.toRandTester.asymptoticDecisionProb p b

/-- Unfolding formula for `DetUniformityTester.asymptoticDecisionProb`. -/
theorem DetUniformityTester.asymptoticDecisionProb_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) (p : X → ℝ) (b : Bool) :
    T.asymptoticDecisionProb p b = T.toRandTester.asymptoticDecisionProb p b :=
  rfl

/-- Deterministic tester wrapper for `errorProbH0`. -/
noncomputable def DetUniformityTester.errorProbH0 {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) : ℝ :=
  T.toRandTester.errorProbH0

/-- Unfolding formula for `DetUniformityTester.errorProbH0`. -/
theorem DetUniformityTester.errorProbH0_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) :
    T.errorProbH0 = T.toRandTester.errorProbH0 :=
  rfl

/-- Deterministic tester wrapper for `errorProbH1`. -/
noncomputable def DetUniformityTester.errorProbH1 {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) (ε : ℝ) : ℝ :=
  T.toRandTester.errorProbH1 ε

/-- Unfolding formula for `DetUniformityTester.errorProbH1`. -/
theorem DetUniformityTester.errorProbH1_def {Q X : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype X] (T : DetUniformityTester Q X) (ε : ℝ) :
    T.errorProbH1 ε = T.toRandTester.errorProbH1 ε :=
  rfl

end Testers

/-! ### 3. Minimax memory complexity and non-vacuity witnesses -/

section MinimaxMemory

/-- Minimax memory complexity for deterministic uniformity testers on alphabet `X`: the smallest
state count `S : ℕ` admitting a deterministic `(Fin S)`-state tester with `errorProbH0 ≤ δ` and
`errorProbH1 ε ≤ δ`. -/
noncomputable def detMinimaxMemory (X : Type*) [Fintype X] (ε δ : ℝ) : ℕ :=
  sInf {S : ℕ | ∃ T : DetUniformityTester (Fin S) X, T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}

/-- Unfolding formula for `detMinimaxMemory`. -/
theorem detMinimaxMemory_def (X : Type*) [Fintype X] (ε δ : ℝ) :
    detMinimaxMemory X ε δ =
      sInf {S : ℕ |
        ∃ T : DetUniformityTester (Fin S) X, T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ} :=
  rfl

/-- Minimax memory complexity for randomized uniformity testers on alphabet `X`: the smallest
state count `S : ℕ` admitting a randomized `(Fin S)`-state tester with `errorProbH0 ≤ δ` and
`errorProbH1 ε ≤ δ`. -/
noncomputable def randMinimaxMemory (X : Type*) [Fintype X] (ε δ : ℝ) : ℕ :=
  sInf {S : ℕ | ∃ T : RandUniformityTester (Fin S) X, T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}

/-- Unfolding formula for `randMinimaxMemory`. -/
theorem randMinimaxMemory_def (X : Type*) [Fintype X] (ε δ : ℝ) :
    randMinimaxMemory X ε δ =
      sInf {S : ℕ |
        ∃ T : RandUniformityTester (Fin S) X, T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ} :=
  rfl

/-- Upper bound on `detMinimaxMemory` from any valid deterministic `(Fin S)`-state tester. -/
theorem detMinimaxMemory_le_of_tester {S : ℕ} {X : Type*} [Fintype X] {ε δ : ℝ}
    (T : DetUniformityTester (Fin S) X) (h0 : T.errorProbH0 ≤ δ) (h1 : T.errorProbH1 ε ≤ δ) :
    detMinimaxMemory X ε δ ≤ S := by
  rw [detMinimaxMemory_def]
  exact Nat.sInf_le ⟨T, h0, h1⟩

/-- Upper bound on `randMinimaxMemory` from any valid randomized `(Fin S)`-state tester. -/
theorem randMinimaxMemory_le_of_tester {S : ℕ} {X : Type*} [Fintype X] {ε δ : ℝ}
    (T : RandUniformityTester (Fin S) X) (h0 : T.errorProbH0 ≤ δ) (h1 : T.errorProbH1 ε ≤ δ) :
    randMinimaxMemory X ε δ ≤ S := by
  rw [randMinimaxMemory_def]
  exact Nat.sInf_le ⟨T, h0, h1⟩

/-- Every deterministic `(Fin S)`-state tester embeds as a randomized `(Fin S)`-state tester
with the same error probabilities, so `randMinimaxMemory X ε δ ≤ detMinimaxMemory X ε δ`
whenever a valid deterministic tester exists. -/
theorem randMinimaxMemory_le_detMinimaxMemory {X : Type*} [Fintype X] {ε δ : ℝ}
    (hne : ({S : ℕ | ∃ T : DetUniformityTester (Fin S) X,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}).Nonempty) :
    randMinimaxMemory X ε δ ≤ detMinimaxMemory X ε δ := by
  rw [detMinimaxMemory_def]
  obtain ⟨T, h0, h1⟩ := Nat.sInf_mem hne
  rw [DetUniformityTester.errorProbH0_def] at h0
  rw [DetUniformityTester.errorProbH1_def] at h1
  exact randMinimaxMemory_le_of_tester T.toRandTester h0 h1

/-- Guarded attainment for `randMinimaxMemory`: whenever a valid randomized tester exists, there
exists a valid randomized tester on `randMinimaxMemory X ε δ` states. -/
theorem exists_randUniformityTester_randMinimaxMemory {X : Type*} [Fintype X] {ε δ : ℝ}
    (hne : ({S : ℕ | ∃ T : RandUniformityTester (Fin S) X,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}).Nonempty) :
    ∃ T : RandUniformityTester (Fin (randMinimaxMemory X ε δ)) X,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ := by
  rw [randMinimaxMemory_def]
  exact Nat.sInf_mem hne

/-- Guarded attainment for `detMinimaxMemory`: whenever a valid deterministic tester exists, there
exists a valid deterministic tester on `detMinimaxMemory X ε δ` states. -/
theorem exists_detUniformityTester_detMinimaxMemory {X : Type*} [Fintype X] {ε δ : ℝ}
    (hne : ({S : ℕ | ∃ T : DetUniformityTester (Fin S) X,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}).Nonempty) :
    ∃ T : DetUniformityTester (Fin (detMinimaxMemory X ε δ)) X,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ := by
  rw [detMinimaxMemory_def]
  exact Nat.sInf_mem hne

end MinimaxMemory

section Witnesses

/-- Concrete two-state deterministic uniformity tester witness on `Fin 2`: stores the most
recent input symbol `m : Fin 2` and decides `true` iff the current state is `1`. -/
def detTwoStateUniformWitness : DetUniformityTester (Fin 2) (Fin 2) where
  sInit := 0
  step := fun _ m ↦ m
  decide := fun s ↦ if s = 1 then true else false

private lemma detTwoStateUniformWitness_inducedMatrix_apply (p : Fin 2 → ℝ) (i j : Fin 2) :
    detTwoStateUniformWitness.inducedMatrix p i j = p j := by
  rw [DetUniformityTester.inducedMatrix_apply]
  have hf : Finset.univ.filter (fun m : Fin 2 ↦ detTwoStateUniformWitness.step i m = j) =
      {j} := by
    ext m
    simp [detTwoStateUniformWitness]
  rw [hf, Finset.sum_singleton]

private lemma detTwoStateUniformWitness_inducedMatrix_pow_succ (p : Fin 2 → ℝ)
    (hp : IsProbDist p) (t : ℕ) (i j : Fin 2) :
    (detTwoStateUniformWitness.inducedMatrix p ^ (t + 1)) i j = p j := by
  induction t generalizing i j with
  | zero =>
    rw [zero_add, pow_one]
    exact detTwoStateUniformWitness_inducedMatrix_apply p i j
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, detTwoStateUniformWitness_inducedMatrix_apply, ← Finset.sum_mul, hp.sum_eq_one,
      one_mul]

private lemma detTwoStateUniformWitness_asymptoticDecisionProb_true (p : Fin 2 → ℝ)
    (hp : IsProbDist p) :
    detTwoStateUniformWitness.asymptoticDecisionProb p true = p 1 := by
  have hstep (t : ℕ) (ht : 1 ≤ t) :
      detTwoStateUniformWitness.toRandTester.stepDecisionProb p true t = p 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [RandUniformityTester.stepDecisionProb_def]
    have hfilt :
        Finset.univ.filter
            (fun s : Fin 2 ↦ detTwoStateUniformWitness.toRandTester.decide s = true) =
          {1} := by
      ext s
      fin_cases s <;> simp [detTwoStateUniformWitness]
    rw [hfilt, Finset.sum_singleton, ← DetUniformityTester.inducedMatrix_def]
    exact detTwoStateUniformWitness_inducedMatrix_pow_succ p hp k _ 1
  have hlim :
      Tendsto (fun N : ℕ ↦ detTwoStateUniformWitness.toRandTester.cesaroDecisionProb p true N)
        atTop (𝓝 (p 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [RandUniformityTester.cesaroDecisionProb_def]
    have hcongr :
        ∑ t ∈ Finset.Icc 1 N, detTwoStateUniformWitness.toRandTester.stepDecisionProb p true t =
          ∑ _t ∈ Finset.Icc 1 N, p 1 :=
      Finset.sum_congr rfl fun t ht ↦ hstep t (Finset.mem_Icc.mp ht).1
    rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show N + 1 - 1 = N by omega]
    field_simp [hN0]
  rw [DetUniformityTester.asymptoticDecisionProb_def,
    RandUniformityTester.asymptoticDecisionProb_def]
  exact hlim.limUnder_eq

private lemma detTwoStateUniformWitness_asymptoticDecisionProb_false (p : Fin 2 → ℝ)
    (hp : IsProbDist p) :
    detTwoStateUniformWitness.asymptoticDecisionProb p false = p 0 := by
  have hstep (t : ℕ) (ht : 1 ≤ t) :
      detTwoStateUniformWitness.toRandTester.stepDecisionProb p false t = p 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [RandUniformityTester.stepDecisionProb_def]
    have hfilt :
        Finset.univ.filter
            (fun s : Fin 2 ↦ detTwoStateUniformWitness.toRandTester.decide s = false) =
          {0} := by
      ext s
      fin_cases s <;> simp [detTwoStateUniformWitness]
    rw [hfilt, Finset.sum_singleton, ← DetUniformityTester.inducedMatrix_def]
    exact detTwoStateUniformWitness_inducedMatrix_pow_succ p hp k _ 0
  have hlim :
      Tendsto (fun N : ℕ ↦ detTwoStateUniformWitness.toRandTester.cesaroDecisionProb p false N)
        atTop (𝓝 (p 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [RandUniformityTester.cesaroDecisionProb_def]
    have hcongr :
        ∑ t ∈ Finset.Icc 1 N, detTwoStateUniformWitness.toRandTester.stepDecisionProb p false t =
          ∑ _t ∈ Finset.Icc 1 N, p 0 :=
      Finset.sum_congr rfl fun t ht ↦ hstep t (Finset.mem_Icc.mp ht).1
    rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show N + 1 - 1 = N by omega]
    field_simp [hN0]
  rw [DetUniformityTester.asymptoticDecisionProb_def,
    RandUniformityTester.asymptoticDecisionProb_def]
  exact hlim.limUnder_eq

/-- Under `uniformDist (Fin 2)`, `detTwoStateUniformWitness` has Type-I error `1 / 2`. -/
theorem detTwoStateUniformWitness_errorProbH0 :
    Nontrivial (Fin 2) ∧ detTwoStateUniformWitness.errorProbH0 = 1 / 2 := by
  refine ⟨inferInstance, ?_⟩
  rw [DetUniformityTester.errorProbH0_def, RandUniformityTester.errorProbH0_def,
    ← DetUniformityTester.asymptoticDecisionProb_def,
    detTwoStateUniformWitness_asymptoticDecisionProb_true _ (isProbDist_uniformDist (Fin 2)),
    uniformDist_apply, Fintype.card_fin]
  norm_num

/-- On `Fin 2`, `detTwoStateUniformWitness` has Type-II error at most `1` for every `ε`. -/
theorem detTwoStateUniformWitness_errorProbH1_le_one (ε : ℝ) :
    detTwoStateUniformWitness.errorProbH1 ε ≤ 1 := by
  rw [DetUniformityTester.errorProbH1_def, RandUniformityTester.errorProbH1_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨p, hp, rfl⟩
  have hp_prob := (mem_altHypothesisSet_iff.mp hp).1
  dsimp only
  rw [← DetUniformityTester.asymptoticDecisionProb_def,
    detTwoStateUniformWitness_asymptoticDecisionProb_false _ hp_prob]
  exact hp_prob.le_one 0

/-- Concrete `[Nontrivial]` `Fin 2` minimax memory witness:
`randMinimaxMemory (Fin 2) (1 / 4) 1 ≤ detMinimaxMemory (Fin 2) (1 / 4) 1 ≤ 2`. -/
theorem detMinimaxMemory_fin_two_le_two :
    Nontrivial (Fin 2) ∧
      randMinimaxMemory (Fin 2) (1 / 4) 1 ≤ detMinimaxMemory (Fin 2) (1 / 4) 1 ∧
      detMinimaxMemory (Fin 2) (1 / 4) 1 ≤ 2 := by
  have h0 : detTwoStateUniformWitness.errorProbH0 ≤ 1 := by
    rw [detTwoStateUniformWitness_errorProbH0.2]
    norm_num
  have h1 : detTwoStateUniformWitness.errorProbH1 (1 / 4) ≤ 1 :=
    detTwoStateUniformWitness_errorProbH1_le_one (1 / 4)
  exact ⟨inferInstance,
    randMinimaxMemory_le_detMinimaxMemory ⟨2, detTwoStateUniformWitness, h0, h1⟩,
    detMinimaxMemory_le_of_tester detTwoStateUniformWitness h0 h1⟩

/-- Concrete non-uniform pairwise conditional probability witness on `Fin 2`:
`condPairProb (binaryPrior (3 / 4)) 0 1 = 3 / 4`. -/
theorem condPairProb_binaryPrior_witness :
    Nontrivial (Fin 2) ∧ IsProbDist (binaryPrior (3 / 4 : ℝ)) ∧
      condPairProb (binaryPrior (3 / 4 : ℝ)) 0 1 = 3 / 4 := by
  refine ⟨inferInstance, isProbDist_binaryPrior (by norm_num) (by norm_num), ?_⟩
  rw [condPairProb_apply, binaryPrior_zero, binaryPrior_one]
  norm_num

/-- Concrete non-uniform collision probability witness on `Fin 2`:
`collisionProb (binaryPrior (3 / 4)) = 5 / 8`. -/
theorem collisionProb_binaryPrior_witness :
    Nontrivial (Fin 2) ∧ collisionProb (binaryPrior (3 / 4 : ℝ)) = 5 / 8 := by
  refine ⟨inferInstance, ?_⟩
  rw [collisionProb_def, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]
  norm_num

end Witnesses

end ProbabilityTheory
