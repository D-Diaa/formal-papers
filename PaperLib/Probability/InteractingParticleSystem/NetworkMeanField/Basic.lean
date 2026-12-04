module

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Probability.MarkovProcess.ContinuousMixing

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Interacting Particle Systems on Networks: Generator, Semigroup, and NIMFA Well-Posedness

This module establishes the finite-state, finite-network interacting particle system (IPS) framework
on an arbitrary finite node set `V` and finite local state space `S` driven by:
- single-site spontaneous transition rates `qSelf : S → S → ℝ` (off-diagonal nonnegative), and
- pairwise neighbor-mediated transition rates `qPair : S → S → S → ℝ` (where `qPair s₁ s₂ s₃` is
  the rate at which a neighbor in state `s₁` induces a node in state `s₂` to jump to `s₃`)
  modulated by a nonnegative interaction weight matrix `B : Matrix V V ℝ`.

## Main declarations

1. **Diagonal conventions and single-node transition rate operators**:
   - `ProbabilityTheory.diagZeroSelfRate`, `ProbabilityTheory.diagZeroPairRate`: off-diagonal rate
     tables normalized so that `s₂ = s₃` gives `-∑ s' ≠ s₂, ...`, yielding zero row sums.
   - `ProbabilityTheory.networkNodeRate`: effective transition matrix at node `i` given ambient
     configuration `ξ : V → S`, and proof that it is a `Matrix.IsMarkovGenerator`.
2. **Global network CTMC generator, exponential semigroup, and observable expectations**:
   - `ProbabilityTheory.networkGenerator`, `ProbabilityTheory.isMarkovGenerator_networkGenerator`:
     the Markov generator on `(V → S)` induced by `(B, qSelf, qPair)`.
   - `ProbabilityTheory.networkCTMCLaw`: time-`t` distribution `ν₀ ᵥ* NormedSpace.exp (t • Q)` of
     a continuous-time Markov chain started from initial distribution `ν₀` (`IsProbDist ν₀`),
     satisfying `IsProbDist (networkCTMCLaw B qSelf qPair ν₀ t)` for `t ≥ 0`.
   - `ProbabilityTheory.siteStateIndicator`, `ProbabilityTheory.marginalExpectation`,
     `ProbabilityTheory.pairExpectation`: coordinate indicators and exact first/second-moment
     expectations under `networkCTMCLaw`.
   - `ProbabilityTheory.hasDerivAt_marginalExpectation`: exact **non-closed forward Kolmogorov ODE**
     for single-site marginal probabilities involving pairwise joint expectations.
3. **N-Intertwined Mean-Field Approximation (NIMFA) ODE well-posedness and invariants**:
   - `ProbabilityTheory.nimfaField`: nonlinear vector field on `(V × S) → ℝ` (and its
     `EuclideanSpace ℝ (V × S)` lift `ProbabilityTheory.nimfaVecField`).
   - `ProbabilityTheory.nimfaField_sum_coord`, `ProbabilityTheory.nimfaField_inward`: mass
     conservation (`∑ s, F (i, s) = 0`) and boundary inward-pointing nonnegativity on `[0, 1]`.
   - `ProbabilityTheory.lipschitzOnWith_nimfaVecField`: explicit Lipschitz bound on
     `[0, 1]^{V × S}`.
   - `ProbabilityTheory.existsUnique_nimfaSol_on_Icc`: global existence, uniqueness, and
     simplex invariance (`z i s t ∈ [0, 1]`, `∑ s, z i s t = 1`) for the NIMFA ODE system on any
     compact interval `[0, T]` (`0 ≤ T`) started from valid marginal distributions.
4. **Non-vacuity and sharpness witnesses**:
   - Explicit 2-node SI infection dynamics (`qPair true false true = 1`, `B = flip`) with nonzero
     generator, non-trivial NIMFA evolution, and negative witness showing that negative interaction
     rates fail `Matrix.IsMarkovGenerator`.
-/

public section

open scoped BigOperators Matrix NNReal
open Finset

namespace ProbabilityTheory

/-! ### 1. Diagonal-Normalized Rates and Local Transition Generators -/

section Rates
variable {V S : Type*}

/-- Self-interaction rate matrix normalized on the diagonal: agrees with `qSelf` for `s ≠ s'`, and
sets `diagZeroSelfRate qSelf s s = -∑ s' ≠ s, qSelf s s'` so every row sums to `0`. -/
def diagZeroSelfRate [Fintype S] [DecidableEq S] (qSelf : S → S → ℝ) (s s' : S) : ℝ :=
  if s = s' then -∑ u ∈ Finset.univ.erase s, qSelf s u else qSelf s s'

lemma diagZeroSelfRate_def [Fintype S] [DecidableEq S] (qSelf : S → S → ℝ) :
    diagZeroSelfRate qSelf = fun s s' ↦
      if s = s' then -∑ u ∈ Finset.univ.erase s, qSelf s u else qSelf s s' := by
  unfold diagZeroSelfRate; rfl

@[simp, grind =]
lemma diagZeroSelfRate_of_ne [Fintype S] [DecidableEq S] (qSelf : S → S → ℝ)
    {s s' : S} (h : s ≠ s') : diagZeroSelfRate qSelf s s' = qSelf s s' := by
  simp [diagZeroSelfRate, h]

@[simp, grind =]
lemma diagZeroSelfRate_diag [Fintype S] [DecidableEq S] (qSelf : S → S → ℝ) (s : S) :
    diagZeroSelfRate qSelf s s = -∑ u ∈ Finset.univ.erase s, qSelf s u := by
  simp [diagZeroSelfRate]

lemma sum_diagZeroSelfRate [Fintype S] [DecidableEq S] (qSelf : S → S → ℝ) (s : S) :
    ∑ s' : S, diagZeroSelfRate qSelf s s' = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), diagZeroSelfRate_diag]
  have hsum : ∑ u ∈ Finset.univ.erase s, diagZeroSelfRate qSelf s u =
      ∑ u ∈ Finset.univ.erase s, qSelf s u :=
    Finset.sum_congr rfl fun u hu ↦ diagZeroSelfRate_of_ne qSelf (Finset.ne_of_mem_erase hu).symm
  rw [hsum, neg_add_cancel]

/-- Diagonal-normalized pairwise interaction rate: for a catalytic neighbor in state `sTil`,
agrees with `qPair sTil s s'` for `s ≠ s'`, and sets the diagonal `s = s'` to
`-∑ u ≠ s, qPair sTil s u`. -/
def diagZeroPairRate [Fintype S] [DecidableEq S] (qPair : S → S → S → ℝ)
    (sTil s s' : S) : ℝ :=
  if s = s' then -∑ u ∈ Finset.univ.erase s, qPair sTil s u else qPair sTil s s'

lemma diagZeroPairRate_def [Fintype S] [DecidableEq S] (qPair : S → S → S → ℝ) :
    diagZeroPairRate qPair = fun sTil s s' ↦
      if s = s' then -∑ u ∈ Finset.univ.erase s, qPair sTil s u else qPair sTil s s' := by
  unfold diagZeroPairRate; rfl

@[simp, grind =]
lemma diagZeroPairRate_of_ne [Fintype S] [DecidableEq S] (qPair : S → S → S → ℝ)
    (sTil : S) {s s' : S} (h : s ≠ s') :
    diagZeroPairRate qPair sTil s s' = qPair sTil s s' := by
  simp [diagZeroPairRate, h]

@[simp, grind =]
lemma diagZeroPairRate_diag [Fintype S] [DecidableEq S] (qPair : S → S → S → ℝ)
    (sTil s : S) :
    diagZeroPairRate qPair sTil s s = -∑ u ∈ Finset.univ.erase s, qPair sTil s u := by
  simp [diagZeroPairRate]

lemma sum_diagZeroPairRate [Fintype S] [DecidableEq S] (qPair : S → S → S → ℝ)
    (sTil s : S) : ∑ s' : S, diagZeroPairRate qPair sTil s s' = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), diagZeroPairRate_diag]
  have hsum : ∑ u ∈ Finset.univ.erase s, diagZeroPairRate qPair sTil s u =
      ∑ u ∈ Finset.univ.erase s, qPair sTil s u :=
    Finset.sum_congr rfl fun u hu ↦
      diagZeroPairRate_of_ne qPair sTil (Finset.ne_of_mem_erase hu).symm
  rw [hsum, neg_add_cancel]

/-- Effective local Markov jump rate matrix at node `i` when the network configuration is `ξ`.
Note that `j` ranges over `V`, so self-loops `B i i` (if any) act as additional self-rates
`qPair (ξ i) s s'`; on simple graphs `B i i = 0`. -/
def networkNodeRate [Fintype V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ξ : V → S) (i : V) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦
    diagZeroSelfRate qSelf s s' + ∑ j : V, B i j * diagZeroPairRate qPair (ξ j) s s'

lemma networkNodeRate_def [Fintype V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ξ : V → S) (i : V) :
    networkNodeRate B qSelf qPair ξ i = Matrix.of fun s s' ↦
      diagZeroSelfRate qSelf s s' + ∑ j : V, B i j * diagZeroPairRate qPair (ξ j) s s' := by
  unfold networkNodeRate; rfl

@[simp, grind =]
lemma networkNodeRate_apply [Fintype V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ξ : V → S) (i : V) (s s' : S) :
    networkNodeRate B qSelf qPair ξ i s s' =
      diagZeroSelfRate qSelf s s' + ∑ j : V, B i j * diagZeroPairRate qPair (ξ j) s s' := by
  unfold networkNodeRate; rfl

lemma sum_networkNodeRate [Fintype V] [Fintype S] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ξ : V → S) (i : V) (s : S) :
    ∑ s' : S, networkNodeRate B qSelf qPair ξ i s s' = 0 := by
  simp only [networkNodeRate_apply, Finset.sum_add_distrib, sum_diagZeroSelfRate, zero_add]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← Finset.mul_sum, sum_diagZeroPairRate, mul_zero]

/-- Each local node rate matrix `networkNodeRate B qSelf qPair ξ i` is a continuous-time Markov
generator whenever `B` is nonnegative and `qSelf`, `qPair` have nonnegative off-diagonal entries. -/
theorem isMarkovGenerator_networkNodeRate [Fintype V] [Fintype S] [DecidableEq S]
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s')
    (ξ : V → S) (i : V) :
    (networkNodeRate B qSelf qPair ξ i).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun s s' hne ↦ ?_, sum_networkNodeRate B qSelf qPair ξ i⟩
  rw [networkNodeRate_apply, diagZeroSelfRate_of_ne qSelf hne]
  refine add_nonneg (hqS s s' hne) (Finset.sum_nonneg fun j _ ↦ ?_)
  rw [diagZeroPairRate_of_ne qPair (ξ j) hne]
  exact mul_nonneg (hB i j) (hqP (ξ j) s s' hne)

end Rates

/-! ### 2. Global Network CTMC Generator, Exponential Semigroup, and Kolmogorov ODE -/

section NetworkCTMC
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Global CTMC rate matrix on the finite configuration space `V → S`.
At each configuration `ξ`, single-site jumps from `ξ i` to `s'` at site `i` occur at rate
`networkNodeRate B qSelf qPair ξ i (ξ i) s'`, and diagonal entries equal the negative sum of
outgoing off-diagonal rates so every row sums to `0`. -/
def networkGenerator (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ) :
    Matrix (V → S) (V → S) ℝ :=
  fun ξ ξ' ↦
    if ξ = ξ' then
      ∑ i : V, networkNodeRate B qSelf qPair ξ i (ξ i) (ξ i)
    else
      ∑ i : V, if ξ' = Function.update ξ i (ξ' i) then
        networkNodeRate B qSelf qPair ξ i (ξ i) (ξ' i) else 0

lemma networkGenerator_def (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ) :
    networkGenerator B qSelf qPair = fun ξ ξ' ↦
      if ξ = ξ' then
        ∑ i : V, networkNodeRate B qSelf qPair ξ i (ξ i) (ξ i)
      else
        ∑ i : V, if ξ' = Function.update ξ i (ξ' i) then
          networkNodeRate B qSelf qPair ξ i (ξ i) (ξ' i) else 0 := by
  unfold networkGenerator; rfl

lemma networkGenerator_apply_diag (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ξ : V → S) :
    networkGenerator B qSelf qPair ξ ξ =
      ∑ i : V, networkNodeRate B qSelf qPair ξ i (ξ i) (ξ i) := by
  simp [networkGenerator]

lemma networkGenerator_apply_update_ne (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (ξ : V → S) (i : V) {s' : S} (hs' : s' ≠ ξ i) :
    networkGenerator B qSelf qPair ξ (Function.update ξ i s') =
      networkNodeRate B qSelf qPair ξ i (ξ i) s' := by
  have hne : ξ ≠ Function.update ξ i s' := fun h ↦
    hs' (by simpa using (congr_fun h i).symm)
  simp only [networkGenerator, hne, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp [Function.update_self]
  · intro j _ hji
    have hneq : Function.update ξ i s' ≠
        Function.update ξ j (Function.update ξ i s' j) := by
      intro heq
      have := congr_fun heq i
      rw [Function.update_self, Function.update_of_ne hji.symm] at this
      exact hs' this
    simp [hneq]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma networkGenerator_apply_of_two_ne (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) {ξ ξ' : V → S} {i j : V} (hij : i ≠ j)
    (hi : ξ i ≠ ξ' i) (hj : ξ j ≠ ξ' j) :
    networkGenerator B qSelf qPair ξ ξ' = 0 := by
  have hne : ξ ≠ ξ' := fun h ↦ hi (congr_fun h i)
  simp only [networkGenerator, hne, ↓reduceIte]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hneq : ξ' ≠ Function.update ξ k (ξ' k) := by
    intro heq
    by_cases hki : k = i
    · subst hki
      have := congr_fun heq j
      rw [Function.update_of_ne hij.symm] at this
      exact hj this.symm
    · have := congr_fun heq i
      rw [Function.update_of_ne (Ne.symm hki)] at this
      exact hi this.symm
  simp [hneq]

lemma sum_networkGenerator_mul (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ξ : V → S) (f : (V → S) → ℝ) :
    ∑ ξ' : V → S, networkGenerator B qSelf qPair ξ ξ' * f ξ' =
      ∑ i : V, ∑ s' : S, networkNodeRate B qSelf qPair ξ i (ξ i) s' *
        f (Function.update ξ i s') := by
  classical
  have hsplit : ∑ ξ' : V → S, networkGenerator B qSelf qPair ξ ξ' * f ξ' =
      networkGenerator B qSelf qPair ξ ξ * f ξ +
        ∑ ξ' ∈ Finset.univ.erase ξ, networkGenerator B qSelf qPair ξ ξ' * f ξ' :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ξ)).symm
  have hdiag : networkGenerator B qSelf qPair ξ ξ * f ξ =
      ∑ i : V, networkNodeRate B qSelf qPair ξ i (ξ i) (ξ i) *
        f (Function.update ξ i (ξ i)) := by
    rw [networkGenerator_apply_diag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.update_eq_self]
  have hoff_lhs : ∑ ξ' ∈ Finset.univ.erase ξ, networkGenerator B qSelf qPair ξ ξ' * f ξ' =
      ∑ i : V, ∑ s' ∈ Finset.univ.erase (ξ i),
        networkNodeRate B qSelf qPair ξ i (ξ i) s' * f (Function.update ξ i s') := by
    have hterm (ξ' : V → S) (hξ' : ξ' ∈ Finset.univ.erase ξ) :
        networkGenerator B qSelf qPair ξ ξ' * f ξ' =
          ∑ i : V, if ξ' = Function.update ξ i (ξ' i) then
            networkNodeRate B qSelf qPair ξ i (ξ i) (ξ' i) * f ξ' else 0 := by
      have hne : ξ ≠ ξ' := (Finset.ne_of_mem_erase hξ').symm
      simp only [networkGenerator, hne, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    trans (∑ ξ' ∈ Finset.univ.erase ξ, ∑ i : V,
        if ξ' = Function.update ξ i (ξ' i) then
          networkNodeRate B qSelf qPair ξ i (ξ i) (ξ' i) * f ξ' else 0)
    · exact Finset.sum_congr rfl hterm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun ζ _ ↦ ζ i) ?_ ?_ ?_ ?_
      · intro ζ hζ
        rw [Finset.mem_filter, Finset.mem_erase] at hζ
        rw [Finset.mem_erase]
        refine ⟨fun heq ↦ hζ.1.1 (hζ.2.trans (by rw [heq, Function.update_eq_self])),
          Finset.mem_univ _⟩
      · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
        have h1 := (Finset.mem_filter.mp hζ₁).2
        have h2 := (Finset.mem_filter.mp hζ₂).2
        rw [h1, h2, heq]
      · intro s' hs'
        rw [Finset.mem_erase] at hs'
        refine ⟨Function.update ξ i s', Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun heq ↦ hs'.1 (by simpa using congr_fun heq i), Finset.mem_univ _⟩, ?_⟩, ?_⟩
        · simp [Function.update_self]
        · simp [Function.update_self]
      · intro ζ hζ
        rw [(Finset.mem_filter.mp hζ).2]
        simp only [Function.update_self]
  rw [hsplit, hdiag, hoff_lhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (ξ i)), add_comm]

lemma sum_networkGenerator_row (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ξ : V → S) : ∑ ξ' : V → S, networkGenerator B qSelf qPair ξ ξ' = 0 := by
  have h := sum_networkGenerator_mul B qSelf qPair ξ (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  exact Finset.sum_eq_zero fun i _ ↦ sum_networkNodeRate B qSelf qPair ξ i (ξ i)

/-- The global network CTMC matrix `networkGenerator B qSelf qPair` is a continuous-time Markov
generator on `(V → S)`. -/
theorem isMarkovGenerator_networkGenerator
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s') :
    (networkGenerator B qSelf qPair).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun ξ ξ' hne ↦ ?_, sum_networkGenerator_row B qSelf qPair⟩
  simp only [networkGenerator, hne, ↓reduceIte]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with hupd
  · have hdiff : ξ i ≠ ξ' i := fun heq ↦ hne (by rw [hupd, ← heq, Function.update_eq_self])
    exact (isMarkovGenerator_networkNodeRate hB hqS hqP ξ i).offDiag hdiff
  · exact le_rfl

/-- Time-`t` distribution vector on `V → S` for the continuous-time network Markov chain started
from initial probability vector `ν₀ : (V → S) → ℝ`. -/
noncomputable def networkCTMCLaw (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ν₀ : (V → S) → ℝ) (t : ℝ) : (V → S) → ℝ :=
  ν₀ ᵥ* NormedSpace.exp (t • networkGenerator B qSelf qPair)

lemma networkCTMCLaw_def (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ν₀ : (V → S) → ℝ) (t : ℝ) :
    networkCTMCLaw B qSelf qPair ν₀ t =
      ν₀ ᵥ* NormedSpace.exp (t • networkGenerator B qSelf qPair) := by
  unfold networkCTMCLaw; rfl

lemma networkCTMCLaw_zero (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (ν₀ : (V → S) → ℝ) :
    networkCTMCLaw B qSelf qPair ν₀ 0 = ν₀ := by
  simp [networkCTMCLaw_def]

/-- The semigroup pushforward `networkCTMCLaw B qSelf qPair ν₀ t` preserves probability
distributions for all `t ≥ 0`. -/
theorem isProbDist_networkCTMCLaw
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s')
    {ν₀ : (V → S) → ℝ} (hν₀ : IsProbDist ν₀) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (networkCTMCLaw B qSelf qPair ν₀ t) :=
  Matrix.isProbDist_vecMul_exp_smul (isMarkovGenerator_networkGenerator hB hqS hqP) ht hν₀

end NetworkCTMC

section SiteStateIndicator

/-- Coordinate indicator `ξ_{i, s}(ξ) = 1` if `ξ i = s` else `0`. -/
def siteStateIndicator {V S : Type*} [DecidableEq S] (i : V) (s : S) (ξ : V → S) : ℝ :=
  if ξ i = s then 1 else 0

lemma siteStateIndicator_def {V S : Type*} [DecidableEq S] (i : V) (s : S) :
    siteStateIndicator i s = fun ξ : V → S ↦ if ξ i = s then 1 else 0 := by
  unfold siteStateIndicator; rfl

@[simp, grind =]
lemma siteStateIndicator_apply {V S : Type*} [DecidableEq S] (i : V) (s : S) (ξ : V → S) :
    siteStateIndicator i s ξ = if ξ i = s then 1 else 0 := by
  unfold siteStateIndicator; rfl

end SiteStateIndicator

section NetworkCTMCExpectations
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Marginal expectation `E[ξ_{i, s}(t)] = ∑_ξ law(t)(ξ) * siteStateIndicator i s ξ`. -/
noncomputable def marginalExpectation (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (ν₀ : (V → S) → ℝ) (i : V) (s : S) (t : ℝ) : ℝ :=
  ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ t ξ * siteStateIndicator i s ξ

lemma marginalExpectation_def (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (ν₀ : (V → S) → ℝ) (i : V) (s : S) (t : ℝ) :
    marginalExpectation B qSelf qPair ν₀ i s t =
      ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ t ξ * siteStateIndicator i s ξ := by
  unfold marginalExpectation; rfl

/-- Pairwise joint expectation `E[ξ_{i, s'}(t) ξ_{j, sTil}(t)]`. -/
noncomputable def pairExpectation (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (ν₀ : (V → S) → ℝ) (i : V) (s' : S) (j : V) (sTil : S)
    (t : ℝ) : ℝ :=
  ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ t ξ *
    (siteStateIndicator i s' ξ * siteStateIndicator j sTil ξ)

lemma pairExpectation_def (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (ν₀ : (V → S) → ℝ) (i : V) (s' : S) (j : V) (sTil : S)
    (t : ℝ) :
    pairExpectation B qSelf qPair ν₀ i s' j sTil t =
      ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ t ξ *
        (siteStateIndicator i s' ξ * siteStateIndicator j sTil ξ) := by
  unfold pairExpectation; rfl

lemma sum_networkGenerator_mul_siteStateIndicator (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (i : V) (s : S) (ξ : V → S) :
    ∑ ξ' : V → S, networkGenerator B qSelf qPair ξ ξ' * siteStateIndicator i s ξ' =
      ∑ s' : S, diagZeroSelfRate qSelf s' s * siteStateIndicator i s' ξ +
        ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
          ∑ j : V, B i j * (siteStateIndicator i s' ξ * siteStateIndicator j sTil ξ) := by
  rw [sum_networkGenerator_mul]
  have hother (k : V) (hki : k ≠ i) :
      ∑ s' : S, networkNodeRate B qSelf qPair ξ k (ξ k) s' *
        siteStateIndicator i s (Function.update ξ k s') = 0 := by
    simp only [siteStateIndicator_apply, Function.update_of_ne hki.symm, ← Finset.sum_mul,
      sum_networkNodeRate, zero_mul]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ hother k hki) (by simp)]
  have hi_eval :
      ∑ s' : S, networkNodeRate B qSelf qPair ξ i (ξ i) s' *
        siteStateIndicator i s (Function.update ξ i s') =
      networkNodeRate B qSelf qPair ξ i (ξ i) s := by
    rw [Finset.sum_eq_single s]
    · simp [siteStateIndicator_apply]
    · intro u _ hus; simp [siteStateIndicator_apply, hus]
    · intro hs; exact (hs (Finset.mem_univ s)).elim
  rw [hi_eval, networkNodeRate_apply]
  have hself :
      ∑ s' : S, diagZeroSelfRate qSelf s' s * siteStateIndicator i s' ξ =
        diagZeroSelfRate qSelf (ξ i) s := by
    rw [Finset.sum_eq_single (ξ i)]
    · simp [siteStateIndicator_apply]
    · intro s' _ hne; simp [siteStateIndicator_apply, hne.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hpair :
      ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
        ∑ j : V, B i j * (siteStateIndicator i s' ξ * siteStateIndicator j sTil ξ) =
      ∑ j : V, B i j * diagZeroPairRate qPair (ξ j) (ξ i) s := by
    rw [Finset.sum_eq_single (ξ i)]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (ξ j)]
      · simp [siteStateIndicator_apply, mul_comm]
      · intro sTil _ hne; simp [siteStateIndicator_apply, hne.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro s' _ hne
      refine Finset.sum_eq_zero fun sTil _ ↦ ?_
      simp [siteStateIndicator_apply, hne.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hself, hpair]

private lemma hasDerivAt_matrix_apply {m n : Type*} {f : ℝ → Matrix m n ℝ}
    {f' : Matrix m n ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (i : m) (j : n) :
    HasDerivAt (fun u ↦ f u i j) (f' i j) t := by
  refine ⟨⟨fun U hU ↦ ?_⟩⟩
  obtain ⟨V, hV, hle⟩ := hf.isLittleOTVS.exists_eventuallyLE_mul
    ((fun M : Matrix m n ℝ ↦ M i j) ⁻¹' U)
    ((continuous_apply_apply i j).continuousAt.preimage_mem_nhds hU)
  refine ⟨V, hV, fun ε hε ↦
    Filter.EventuallyLE.trans (Filter.Eventually.of_forall fun p ↦ ?_) (hle ε hε)⟩
  simp only [ContinuousLinearMap.toSpanSingleton_apply]
  refine le_iInf₂ fun c hc ↦ ?_
  rcases hc with ⟨y, hy, hyc⟩
  have hij : f p.1 i j - f p.2 i j - (p.1 - p.2) • f' i j = c • y i j := by
    simpa using congr_fun (congr_fun hyc.symm i) j
  exact hij ▸ iInf₂_le c ⟨y i j, hy, rfl⟩

private lemma hasDerivAt_vecMul_exp_smul (Q : Matrix (V → S) (V → S) ℝ)
    (ν₀ : (V → S) → ℝ) (t : ℝ) (ξ : V → S) :
    HasDerivAt (fun u : ℝ ↦ (ν₀ ᵥ* NormedSpace.exp (u • Q)) ξ)
      (((ν₀ ᵥ* NormedSpace.exp (t • Q)) ᵥ* Q) ξ) t := by
  have hexp := Matrix.hasDerivAt_exp_smul Q t
  have hsum := HasDerivAt.fun_sum fun η (_ : η ∈ Finset.univ) ↦
    (hasDerivAt_matrix_apply hexp η ξ).const_mul (ν₀ η)
  have hrhs :
      (∑ η : V → S, ν₀ η * (NormedSpace.exp (t • Q) * Q) η ξ) =
        ((ν₀ ᵥ* NormedSpace.exp (t • Q)) ᵥ* Q) ξ := by
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]
  rw [hrhs] at hsum
  exact hsum

/-- **Exact non-closed forward Kolmogorov ODE** for the single-site marginal probabilities of the
interacting particle system on `(V, B, qSelf, qPair)`:
`d/dt E[ξ_{i,s}(t)] = ∑_{s'} q_{s' → s} E[ξ_{i,s'}(t)] +
  ∑_{s', s̃} q_{s̃; s' → s} ∑_j B_{ij} E[ξ_{i,s'}(t) ξ_{j,s̃}(t)]`. -/
theorem hasDerivAt_marginalExpectation (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (ν₀ : (V → S) → ℝ) (i : V) (s : S) (t : ℝ) :
    HasDerivAt (marginalExpectation B qSelf qPair ν₀ i s)
      (∑ s' : S, diagZeroSelfRate qSelf s' s * marginalExpectation B qSelf qPair ν₀ i s' t +
        ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
          ∑ j : V, B i j * pairExpectation B qSelf qPair ν₀ i s' j sTil t) t := by
  have hsum_deriv : HasDerivAt
      (fun u ↦ ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ u ξ * siteStateIndicator i s ξ)
      (∑ ξ : V → S, (((networkCTMCLaw B qSelf qPair ν₀ t) ᵥ*
        networkGenerator B qSelf qPair) ξ) * siteStateIndicator i s ξ) t := by
    refine HasDerivAt.fun_sum fun ξ _ ↦ ?_
    exact (hasDerivAt_vecMul_exp_smul (networkGenerator B qSelf qPair) ν₀ t ξ).mul_const _
  have hderiv_eq :
      ∑ ξ' : V → S, (((networkCTMCLaw B qSelf qPair ν₀ t) ᵥ*
          networkGenerator B qSelf qPair) ξ') * siteStateIndicator i s ξ' =
        ∑ s' : S, diagZeroSelfRate qSelf s' s * marginalExpectation B qSelf qPair ν₀ i s' t +
          ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
            ∑ j : V, B i j * pairExpectation B qSelf qPair ν₀ i s' j sTil t := by
    calc ∑ ξ' : V → S, (((networkCTMCLaw B qSelf qPair ν₀ t) ᵥ*
            networkGenerator B qSelf qPair) ξ') * siteStateIndicator i s ξ'
      _ = ∑ ξ' : V → S, (∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ t ξ *
            networkGenerator B qSelf qPair ξ ξ') * siteStateIndicator i s ξ' := rfl
      _ = ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ t ξ *
            (∑ ξ' : V → S, networkGenerator B qSelf qPair ξ ξ' * siteStateIndicator i s ξ') := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ t ξ *
            (∑ s' : S, diagZeroSelfRate qSelf s' s * siteStateIndicator i s' ξ +
              ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
                ∑ j : V, B i j * (siteStateIndicator i s' ξ * siteStateIndicator j sTil ξ)) := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [sum_networkGenerator_mul_siteStateIndicator]
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            simp only [marginalExpectation, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ ↦ by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun sTil _ ↦ ?_
            simp only [pairExpectation, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            refine Finset.sum_congr rfl fun ξ _ ↦ by ring
  change HasDerivAt
    (fun u ↦ ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ u ξ * siteStateIndicator i s ξ) _ t
  rw [hderiv_eq] at hsum_deriv
  exact hsum_deriv

end NetworkCTMCExpectations

/-! ### 3. N-Intertwined Mean-Field Approximation (NIMFA) Well-Posedness -/

section NIMFA
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq S]

/-- Right-hand side of the N-Intertwined Mean-Field Approximation (NIMFA) ODE on `(V × S) → ℝ`:
`(nimfaField B qSelf qPair z) (i, s) =
  ∑ s', diagZeroSelfRate qSelf s' s * z (i, s') +
    ∑ s', ∑ sTil, diagZeroPairRate qPair sTil s' s * z (i, s') * ∑ j, B i j * z (j, sTil)`. -/
def nimfaField (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (z : (V × S) → ℝ) : (V × S) → ℝ :=
  fun p ↦
    ∑ s' : S, diagZeroSelfRate qSelf s' p.2 * z (p.1, s') +
      ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
        z (p.1, s') * (∑ j : V, B p.1 j * z (j, sTil))

lemma nimfaField_def (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (z : (V × S) → ℝ) (i : V) (s : S) :
    nimfaField B qSelf qPair z (i, s) =
      ∑ s' : S, diagZeroSelfRate qSelf s' s * z (i, s') +
        ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
          z (i, s') * (∑ j : V, B i j * z (j, sTil)) := by
  unfold nimfaField; rfl

lemma nimfaField_apply (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (z : (V × S) → ℝ) (p : V × S) :
    nimfaField B qSelf qPair z p =
      ∑ s' : S, diagZeroSelfRate qSelf s' p.2 * z (p.1, s') +
        ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
          z (p.1, s') * (∑ j : V, B p.1 j * z (j, sTil)) := by
  unfold nimfaField; rfl

/-- Mass-conservation property of the NIMFA field: at every node `i`, the sum over states `s`
of the NIMFA drift vanishes identically. -/
theorem nimfaField_sum_coord (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (z : (V × S) → ℝ) (i : V) :
    ∑ s : S, nimfaField B qSelf qPair z (i, s) = 0 := by
  simp only [nimfaField_def, Finset.sum_add_distrib]
  have h1 : ∑ s : S, ∑ s' : S, diagZeroSelfRate qSelf s' s * z (i, s') = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun s' _ ↦ by
      rw [← Finset.sum_mul, sum_diagZeroSelfRate, zero_mul]
  have h2 : ∑ s : S, ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
      z (i, s') * (∑ j : V, B i j * z (j, sTil)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun sTil _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.sum_mul, sum_diagZeroPairRate, zero_mul]
  rw [h1, h2, add_zero]

/-- Inward-pointing boundary condition of the NIMFA field on `[0, 1]^{V × S}`: whenever
`z p ∈ [0, 1]` for all `p` and `z (i, s) = 0`, the drift `nimfaField B qSelf qPair z (i, s)` is
nonnegative. -/
theorem nimfaField_inward {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s')
    {z : (V × S) → ℝ} (hz : ∀ p, 0 ≤ z p) {i : V} {s : S} (hz0 : z (i, s) = 0) :
    0 ≤ nimfaField B qSelf qPair z (i, s) := by
  rw [nimfaField_def]
  refine add_nonneg (Finset.sum_nonneg fun s' _ ↦ ?_) (Finset.sum_nonneg fun s' _ ↦
    Finset.sum_nonneg fun sTil _ ↦ ?_)
  · by_cases hss' : s' = s
    · subst hss'; rw [hz0, mul_zero]
    · rw [diagZeroSelfRate_of_ne qSelf hss']
      exact mul_nonneg (hqS s' s hss') (hz (i, s'))
  · by_cases hss' : s' = s
    · subst hss'; rw [hz0, mul_zero, zero_mul]
    · rw [diagZeroPairRate_of_ne qPair sTil hss']
      exact mul_nonneg (mul_nonneg (hqP sTil s' s hss') (hz (i, s')))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hz (j, sTil)))

/-- `EuclideanSpace ℝ (V × S)` lift of `nimfaField`. -/
noncomputable def nimfaVecField (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (z : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  WithLp.toLp 2 (nimfaField B qSelf qPair z)

lemma nimfaVecField_def (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (z : EuclideanSpace ℝ (V × S)) :
    nimfaVecField B qSelf qPair z = WithLp.toLp 2 (nimfaField B qSelf qPair z) := by
  unfold nimfaVecField; rfl

@[simp, grind =]
lemma nimfaVecField_apply (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    (z : EuclideanSpace ℝ (V × S)) (p : V × S) :
    nimfaVecField B qSelf qPair z p = nimfaField B qSelf qPair z p := by
  unfold nimfaVecField; rfl

lemma nimfaVecField_sum_coord (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (z : EuclideanSpace ℝ (V × S)) (i : V) :
    ∑ s : S, nimfaVecField B qSelf qPair z (i, s) = 0 :=
  nimfaField_sum_coord B qSelf qPair z i

lemma nimfaVecField_sum_all (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (z : EuclideanSpace ℝ (V × S)) :
    ∑ p : V × S, nimfaVecField B qSelf qPair z p = 0 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun i _ ↦ nimfaVecField_sum_coord B qSelf qPair z i

private lemma abs_nimfaField_sub_le (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) {z w : EuclideanSpace ℝ (V × S)}
    (hz : z ∈ ODE.boxCube (V × S) 0 1) (hw : w ∈ ODE.boxCube (V × S) 0 1) (i : V) (s : S) :
    |nimfaField B qSelf qPair z (i, s) - nimfaField B qSelf qPair w (i, s)| ≤
      (∑ s' : S, |diagZeroSelfRate qSelf s' s|) * ‖z - w‖ +
        (∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' s| *
          (∑ j : V, |B i j|)) * (2 * ‖z - w‖) := by
  have hz_abs (p : V × S) : |z p| ≤ 1 := abs_le.mpr ⟨by linarith [(hz p).1], (hz p).2⟩
  have hw_abs (p : V × S) : |w p| ≤ 1 := abs_le.mpr ⟨by linarith [(hw p).1], (hw p).2⟩
  have hdiff (p : V × S) : |z p - w p| ≤ ‖z - w‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - w) p
  rw [nimfaField_def, nimfaField_def]
  have hsplit :
      (∑ s' : S, diagZeroSelfRate qSelf s' s * z (i, s') +
        ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
          z (i, s') * (∑ j : V, B i j * z (j, sTil))) -
      (∑ s' : S, diagZeroSelfRate qSelf s' s * w (i, s') +
        ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
          w (i, s') * (∑ j : V, B i j * w (j, sTil))) =
      ∑ s' : S, diagZeroSelfRate qSelf s' s * (z (i, s') - w (i, s')) +
        ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' s *
          (z (i, s') * (∑ j : V, B i j * (z (j, sTil) - w (j, sTil))) +
            (z (i, s') - w (i, s')) * (∑ j : V, B i j * w (j, sTil))) := by
    rw [add_sub_add_comm]
    congr 1
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s' _ ↦ by ring
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun sTil _ ↦ ?_
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s' _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hdiff (i, s')) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s' _ ↦ ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun sTil _ ↦ ?_
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hterm1 : |z (i, s') * ∑ j : V, B i j * (z (j, sTil) - w (j, sTil))| ≤
        (∑ j : V, |B i j|) * ‖z - w‖ := by
      rw [abs_mul]
      calc |z (i, s')| * |∑ j : V, B i j * (z (j, sTil) - w (j, sTil))|
        _ ≤ 1 * ∑ j : V, |B i j * (z (j, sTil) - w (j, sTil))| :=
            mul_le_mul (hz_abs _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ = ∑ j : V, |B i j| * |z (j, sTil) - w (j, sTil)| := by
            rw [one_mul]; refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : V, |B i j| * ‖z - w‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hdiff (j, sTil)) (abs_nonneg _)
        _ = (∑ j : V, |B i j|) * ‖z - w‖ := (Finset.sum_mul ..).symm
    have hterm2 : |(z (i, s') - w (i, s')) * ∑ j : V, B i j * w (j, sTil)| ≤
        (∑ j : V, |B i j|) * ‖z - w‖ := by
      rw [abs_mul]
      calc |z (i, s') - w (i, s')| * |∑ j : V, B i j * w (j, sTil)|
        _ ≤ ‖z - w‖ * ∑ j : V, |B i j * w (j, sTil)| :=
            mul_le_mul (hdiff (i, s')) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
              (norm_nonneg _)
        _ = ‖z - w‖ * ∑ j : V, |B i j| * |w (j, sTil)| := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ‖z - w‖ * ∑ j : V, |B i j| * 1 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hw_abs _) (abs_nonneg _)) (norm_nonneg _)
        _ = (∑ j : V, |B i j|) * ‖z - w‖ := by simp [mul_comm]
    calc |z (i, s') * ∑ j : V, B i j * (z (j, sTil) - w (j, sTil)) +
          (z (i, s') - w (i, s')) * ∑ j : V, B i j * w (j, sTil)|
      _ ≤ |z (i, s') * ∑ j : V, B i j * (z (j, sTil) - w (j, sTil))| +
          |(z (i, s') - w (i, s')) * ∑ j : V, B i j * w (j, sTil)| := abs_add_le _ _
      _ ≤ (∑ j : V, |B i j|) * ‖z - w‖ + (∑ j : V, |B i j|) * ‖z - w‖ :=
          add_le_add hterm1 hterm2
      _ = (∑ j : V, |B i j|) * (2 * ‖z - w‖) := by ring

/-- Lipschitz constant of `nimfaVecField B qSelf qPair` on `ODE.boxCube (V × S) 0 1`. -/
noncomputable def nimfaLipschitzConst (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (∑ p : V × S,
    (∑ s' : S, |diagZeroSelfRate qSelf s' p.2| +
      2 * ∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' p.2| *
        ∑ j : V, |B p.1 j|) ^ 2), Real.sqrt_nonneg _⟩

lemma nimfaLipschitzConst_def (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) :
    nimfaLipschitzConst B qSelf qPair =
      ⟨Real.sqrt (∑ p : V × S,
        (∑ s' : S, |diagZeroSelfRate qSelf s' p.2| +
          2 * ∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' p.2| *
            ∑ j : V, |B p.1 j|) ^ 2), Real.sqrt_nonneg _⟩ := by
  unfold nimfaLipschitzConst; rfl

@[simp, grind =]
lemma coe_nimfaLipschitzConst (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) :
    (nimfaLipschitzConst B qSelf qPair : ℝ) =
      Real.sqrt (∑ p : V × S,
        (∑ s' : S, |diagZeroSelfRate qSelf s' p.2| +
          2 * ∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' p.2| *
            ∑ j : V, |B p.1 j|) ^ 2) := by
  unfold nimfaLipschitzConst; rfl

/-- Explicit Euclidean Lipschitz continuity of `nimfaVecField B qSelf qPair` on `[0, 1]^{V × S}`. -/
theorem lipschitzOnWith_nimfaVecField (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) :
    LipschitzOnWith (nimfaLipschitzConst B qSelf qPair)
      (nimfaVecField B qSelf qPair) (ODE.boxCube (V × S) 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  rw [← Real.sqrt_sq (norm_nonneg (nimfaVecField B qSelf qPair z - nimfaVecField B qSelf qPair w))]
  rw [PiLp.norm_sq_eq_of_L2]
  have hcoord (p : V × S) :
      ‖(nimfaVecField B qSelf qPair z - nimfaVecField B qSelf qPair w) p‖ ^ 2 ≤
        ((∑ s' : S, |diagZeroSelfRate qSelf s' p.2| +
          2 * ∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' p.2| *
            ∑ j : V, |B p.1 j|) * ‖z - w‖) ^ 2 := by
    rw [PiLp.sub_apply, nimfaVecField_apply, nimfaVecField_apply, Real.norm_eq_abs]
    have hle := abs_nimfaField_sub_le B qSelf qPair hz hw p.1 p.2
    have hrewrite :
        (∑ s' : S, |diagZeroSelfRate qSelf s' p.2|) * ‖z - w‖ +
          (∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' p.2| *
            (∑ j : V, |B p.1 j|)) * (2 * ‖z - w‖) =
          (∑ s' : S, |diagZeroSelfRate qSelf s' p.2| +
            2 * ∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' p.2| *
              ∑ j : V, |B p.1 j|) * ‖z - w‖ := by ring
    rw [hrewrite] at hle
    exact sq_le_sq' (by linarith [abs_nonneg (nimfaField B qSelf qPair z p -
      nimfaField B qSelf qPair w p), hle]) hle
  have hsum :
      ∑ p : V × S, ‖(nimfaVecField B qSelf qPair z - nimfaVecField B qSelf qPair w) p‖ ^ 2 ≤
        (nimfaLipschitzConst B qSelf qPair : ℝ) ^ 2 * ‖z - w‖ ^ 2 := by
    calc ∑ p : V × S, ‖(nimfaVecField B qSelf qPair z - nimfaVecField B qSelf qPair w) p‖ ^ 2
      _ ≤ ∑ p : V × S, ((∑ s' : S, |diagZeroSelfRate qSelf s' p.2| +
            2 * ∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' p.2| *
              ∑ j : V, |B p.1 j|) * ‖z - w‖) ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ hcoord p
      _ = (∑ p : V × S, (∑ s' : S, |diagZeroSelfRate qSelf s' p.2| +
            2 * ∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' p.2| *
              ∑ j : V, |B p.1 j|) ^ 2) * ‖z - w‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ = (nimfaLipschitzConst B qSelf qPair : ℝ) ^ 2 * ‖z - w‖ ^ 2 := by
          congr 1
          exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  calc Real.sqrt (∑ p : V × S,
        ‖(nimfaVecField B qSelf qPair z - nimfaVecField B qSelf qPair w) p‖ ^ 2)
    _ ≤ Real.sqrt ((nimfaLipschitzConst B qSelf qPair : ℝ) ^ 2 * ‖z - w‖ ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = (nimfaLipschitzConst B qSelf qPair : ℝ) * ‖z - w‖ := by
        simp [Real.sqrt_mul]

private lemma norm_euclideanSpace_le_sum_abs {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    ‖z‖ ≤ ∑ p : ι, |z p| := by
  have hsq : ‖z‖ ^ 2 ≤ (∑ p : ι, |z p|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ p : ι, z p ^ 2
      _ = ∑ p : ι, |z p| ^ 2 := Finset.sum_congr rfl fun p _ ↦ (sq_abs (z p)).symm
      _ ≤ (∑ p : ι, |z p|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_nn : 0 ≤ ∑ p : ι, |z p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact (sq_le_sq₀ (norm_nonneg z) hsum_nn).mp hsq

private lemma tendsto_finset_sum_zero {α : Type*} (l : Filter ℝ) (s : Finset α)
    (g : α → ℝ → ℝ) (hg : ∀ p ∈ s, Filter.Tendsto (g p) l (nhds 0)) :
    Filter.Tendsto (fun u ↦ ∑ p ∈ s, g p u) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha, add_zero] using
      (hg a (Finset.mem_insert_self a s)).add
        (ih fun p hp ↦ hg p (Finset.mem_insert_of_mem hp))

private lemma nimfaVecSol_node_sum
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    {T : ℝ} {x₀ : EuclideanSpace ℝ (V × S)} (hx₀_sum : ∀ i, ∑ s : S, x₀ (i, s) = 1)
    {x : ℝ → EuclideanSpace ℝ (V × S)}
    (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_0 : x 0 = x₀)
    (hx_dIoo : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (nimfaVecField B qSelf qPair (ODE.clampCube (zero_le_one' ℝ) (x t))) t) :
    ∀ t ∈ Set.Icc 0 T, ∀ i : V, ∑ s : S, x t (i, s) = 1 := by
  let vC : ℝ → EuclideanSpace ℝ (V × S) → EuclideanSpace ℝ (V × S) :=
    fun _ y ↦ nimfaVecField B qSelf qPair (ODE.clampCube (zero_le_one' ℝ) y)
  intro t ht i
  have hsum_const : ∑ s : S, x t (i, s) = ∑ s : S, x 0 (i, s) := by
    let fnode : ℝ → EuclideanSpace ℝ S := fun u ↦ WithLp.toLp 2 (fun s : S ↦ x u (i, s))
    have hfnode_cont : ContinuousOn fnode (Set.Icc 0 T) := by
      intro r hr
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have hsum0 : Filter.Tendsto (fun u ↦ ∑ s : S, |x u (i, s) - x r (i, s)|)
          (nhdsWithin r (Set.Icc 0 T)) (nhds 0) := by
        refine tendsto_finset_sum_zero _ Finset.univ _ fun s _ ↦ ?_
        have hc := (((EuclideanSpace.proj (𝕜 := ℝ) (i, s)).continuous.comp_continuousOn hx_cont)
          r hr).sub_const (x r (i, s))
        simpa using hc.abs
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun u ↦ norm_euclideanSpace_le_sum_abs (fnode u - fnode r)) hsum0
    have hfnode_deriv : ∀ r ∈ Set.Ioo 0 T,
        HasDerivAt fnode (WithLp.toLp 2 (fun s : S ↦ vC r (x r) (i, s))) r := by
      intro r hr
      rw [hasDerivAt_iff_tendsto]
      have hsum0 : Filter.Tendsto (fun u ↦ ∑ s : S,
          ‖u - r‖⁻¹ * |x u (i, s) - x r (i, s) - (u - r) * vC r (x r) (i, s)|)
          (nhds r) (nhds 0) := by
        refine tendsto_finset_sum_zero _ Finset.univ _ fun s _ ↦ ?_
        have hd_s : HasDerivAt (fun u ↦ x u (i, s)) (vC r (x r) (i, s)) r :=
          (EuclideanSpace.proj (𝕜 := ℝ) (i, s)).hasFDerivAt.comp_hasDerivAt r (hx_dIoo r hr)
        have hp := hasDerivAt_iff_tendsto.mp hd_s
        simpa only [Real.norm_eq_abs, smul_eq_mul] using hp
      refine squeeze_zero (fun _ ↦ by positivity) (fun u ↦ ?_) hsum0
      calc ‖u - r‖⁻¹ *
            ‖fnode u - fnode r - (u - r) • WithLp.toLp 2 (fun s : S ↦ vC r (x r) (i, s))‖
        _ ≤ ‖u - r‖⁻¹ * ∑ s : S,
              |(fnode u - fnode r -
                (u - r) • WithLp.toLp 2 (fun s : S ↦ vC r (x r) (i, s))) s| :=
            mul_le_mul_of_nonneg_left (norm_euclideanSpace_le_sum_abs _) (by positivity)
        _ = ∑ s : S,
              ‖u - r‖⁻¹ * |x u (i, s) - x r (i, s) - (u - r) * vC r (x r) (i, s)| := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by
              simp only [fnode, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hcons := ODE.sum_eq_const_of_sum_deriv_eq_zero hfnode_cont hfnode_deriv
      (fun r _ ↦ nimfaVecField_sum_coord B qSelf qPair _ i) t ht
    simpa only [fnode] using hcons
  rw [hsum_const, hx_0]
  exact hx₀_sum i

private lemma nimfaVecSol_uniq
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    {T : ℝ} {x₀ : EuclideanSpace ℝ (V × S)}
    {x y : ℝ → EuclideanSpace ℝ (V × S)}
    (hx_cont : ContinuousOn x (Set.Icc 0 T)) (hx_0 : x 0 = x₀)
    (hx_box : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.boxCube (V × S) 0 1)
    (hx_dIoo : ∀ t ∈ Set.Ioo 0 T, HasDerivAt x (nimfaVecField B qSelf qPair (x t)) t)
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hy_0 : y 0 = x₀)
    (hy_box : ∀ t ∈ Set.Ioo 0 T, y t ∈ ODE.boxCube (V × S) 0 1)
    (hy_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y (nimfaVecField B qSelf qPair (y t)) t) :
    ∀ t ∈ Set.Icc 0 T, y t = x t := by
  intro t ht
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun _ ↦ nimfaVecField B qSelf qPair) (v₂ := fun _ ↦ nimfaVecField B qSelf qPair)
    (s := fun _ ↦ ODE.boxCube (V × S) 0 1)
    (L := nimfaLipschitzConst B qSelf qPair) (δ := 0)
    hy_cont hy_deriv hy_box hx_cont hx_dIoo (fun r hr ↦ hx_box r (Set.Ioo_subset_Icc_self hr))
    (fun r _ u hu w hw ↦ by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (lipschitzOnWith_nimfaVecField B qSelf qPair).dist_le_mul u hu w hw)
    (fun _ _ ↦ by rw [sub_self, norm_zero]) t ht
  rw [hy_0, hx_0, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

private noncomputable def clampedNimfaVecField (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) (y : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  nimfaVecField B qSelf qPair (ODE.clampCube (zero_le_one' ℝ) y)

private lemma lipschitzWith_clampedNimfaVecField (B : Matrix V V ℝ) (qSelf : S → S → ℝ)
    (qPair : S → S → S → ℝ) :
    LipschitzWith (nimfaLipschitzConst B qSelf qPair) (clampedNimfaVecField B qSelf qPair) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  have h1 := (lipschitzOnWith_nimfaVecField B qSelf qPair).dist_le_mul _
    (ODE.clampCube_mem_boxCube (zero_le_one' ℝ) y) _
    (ODE.clampCube_mem_boxCube (zero_le_one' ℝ) z)
  have h2 : dist (ODE.clampCube (zero_le_one' ℝ) y) (ODE.clampCube (zero_le_one' ℝ) z) ≤
      dist y z := by
    simpa only [NNReal.coe_one, one_mul] using
      (ODE.lipschitzWith_one_clampCube (zero_le_one' ℝ)).dist_le_mul y z
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (nimfaLipschitzConst B qSelf qPair).2)

private lemma clampedNimfaVecField_inward
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s')
    (y : EuclideanSpace ℝ (V × S)) (p : V × S) (hp0 : y p = 0) :
    0 ≤ clampedNimfaVecField B qSelf qPair y p := by
  rw [clampedNimfaVecField, nimfaVecField_apply]
  exact nimfaField_inward hB hqS hqP
    (fun q ↦ (ODE.clampCube_mem_boxCube (zero_le_one' ℝ) y q).1)
    (ODE.clampCube_apply_eq_left_of_le (zero_le_one' ℝ) hp0.le)

private lemma exists_clampedNimfaVecSol
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s')
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (V × S)}
    (hx₀_nn : ∀ p, 0 ≤ x₀ p) (hx₀_sum : ∀ i, ∑ s : S, x₀ (i, s) = 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (V × S),
      ContinuousOn x (Set.Icc 0 T) ∧
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ ODE.massSimplex (V × S) (Fintype.card V : ℝ)) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt x (clampedNimfaVecField B qSelf qPair (x t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Ioo 0 T,
        HasDerivAt x (clampedNimfaVecField B qSelf qPair (x t)) t) := by
  have hx₀_mass : x₀ ∈ ODE.massSimplex (V × S) (Fintype.card V : ℝ) :=
    ⟨hx₀_nn, by rw [Fintype.sum_prod_type]; simp [hx₀_sum]⟩
  obtain ⟨x, hx_cont, hx_0, hx_mass, hx_dIcc, hx_dIoo, -⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ clampedNimfaVecField B qSelf qPair)
      hT (Nat.cast_nonneg (Fintype.card V)) hx₀_mass
      (fun _ _ ↦ continuousOn_const)
      (fun _ _ ↦ (lipschitzWith_clampedNimfaVecField B qSelf qPair).lipschitzOnWith)
      (fun _ _ y _ ↦ nimfaVecField_sum_all B qSelf qPair (ODE.clampCube (zero_le_one' ℝ) y))
      (fun _ _ y _ p hp0 ↦ clampedNimfaVecField_inward hB hqS hqP y p hp0)
  exact ⟨x, hx_cont, hx_0, hx_mass, hx_dIcc, hx_dIoo⟩

private lemma existsUnique_nimfaVecSol_on_Icc
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s')
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (V × S)}
    (hx₀_nn : ∀ p, 0 ≤ x₀ p) (hx₀_sum : ∀ i, ∑ s : S, x₀ (i, s) = 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (V × S),
      ContinuousOn x (Set.Icc 0 T) ∧
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ ODE.boxCube (V × S) 0 1) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i, ∑ s : S, x t (i, s) = 1) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt x (nimfaVecField B qSelf qPair (x t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Ioo 0 T,
        HasDerivAt x (nimfaVecField B qSelf qPair (x t)) t) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (V × S), ContinuousOn y (Set.Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Set.Ioo 0 T, y t ∈ ODE.boxCube (V × S) 0 1) →
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt y (nimfaVecField B qSelf qPair (y t)) t) →
        ∀ t ∈ Set.Icc 0 T, y t = x t) := by
  obtain ⟨x, hx_cont, hx_0, hx_mass, hx_dIcc, hx_dIoo⟩ :=
    exists_clampedNimfaVecSol hB hqS hqP hT hx₀_nn hx₀_sum
  have hx_node_sum := nimfaVecSol_node_sum B qSelf qPair hx₀_sum hx_cont hx_0 hx_dIoo
  have hx_box : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.boxCube (V × S) 0 1 := fun t ht ⟨i, s⟩ ↦
    ⟨(hx_mass t ht).1 (i, s), le_of_le_of_eq
      (Finset.single_le_sum (fun u _ ↦ (hx_mass t ht).1 (i, u)) (Finset.mem_univ s))
      (hx_node_sum t ht i)⟩
  have hv_eq : ∀ t ∈ Set.Icc 0 T,
      clampedNimfaVecField B qSelf qPair (x t) = nimfaVecField B qSelf qPair (x t) := fun t ht ↦ by
    rw [clampedNimfaVecField, ODE.clampCube_eq_self (zero_le_one' ℝ) (hx_box t ht)]
  have hx_dIcc' : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x (nimfaVecField B qSelf qPair (x t)) (Set.Icc 0 T) t := fun t ht ↦
    hasDerivWithinAt_iff_isLittleO.mpr <| by
      simpa only [← hv_eq t ht] using hasDerivWithinAt_iff_isLittleO.mp (hx_dIcc t ht)
  have hx_dIoo' : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (nimfaVecField B qSelf qPair (x t)) t := fun t ht ↦
    hasDerivAt_iff_isLittleO.mpr <| by
      simpa only [← hv_eq t (Set.Ioo_subset_Icc_self ht)] using
        hasDerivAt_iff_isLittleO.mp (hx_dIoo t ht)
  exact ⟨x, hx_cont, hx_0, hx_box, hx_node_sum, hx_dIcc', hx_dIoo',
    fun y hy_cont hy_0 hy_box hy_deriv ↦
      nimfaVecSol_uniq B qSelf qPair hx_cont hx_0 hx_box hx_dIoo' hy_cont hy_0 hy_box hy_deriv⟩

/-- **Global existence, uniqueness, and simplex invariance of NIMFA** on `[0, T]` (`0 ≤ T`):
for nonnegative `B`, off-diagonal nonnegative `qSelf` and `qPair`, and initial marginal probability
distributions `z₀ i` (`0 ≤ z₀ (i, s)`, `∑ s, z₀ (i, s) = 1`), there exists a unique continuous
solution `z : ℝ → (V × S) → ℝ` on `[0, T]` solving the NIMFA ODE, satisfying `z t (i, s) ∈ [0, 1]`
and `∑ s, z t (i, s) = 1` for every `i ∈ V` and `t ∈ [0, T]`. -/
theorem existsUnique_nimfaSol_on_Icc
    {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {qSelf : S → S → ℝ} (hqS : ∀ s s', s ≠ s' → 0 ≤ qSelf s s')
    {qPair : S → S → S → ℝ} (hqP : ∀ sTil s s', s ≠ s' → 0 ≤ qPair sTil s s')
    {T : ℝ} (hT : 0 ≤ T) {z₀ : (V × S) → ℝ}
    (hz₀_nn : ∀ i s, 0 ≤ z₀ (i, s)) (hz₀_sum : ∀ i, ∑ s : S, z₀ (i, s) = 1) :
    ∃ z : ℝ → (V × S) → ℝ,
      ContinuousOn z (Set.Icc 0 T) ∧
      z 0 = z₀ ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i s, 0 ≤ z t (i, s) ∧ z t (i, s) ≤ 1) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i, ∑ s : S, z t (i, s) = 1) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i s,
        HasDerivWithinAt (fun u ↦ z u (i, s)) (nimfaField B qSelf qPair (z t) (i, s))
          (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i s,
        HasDerivAt (fun u ↦ z u (i, s)) (nimfaField B qSelf qPair (z t) (i, s)) t) ∧
      (∀ w : ℝ → (V × S) → ℝ, ContinuousOn w (Set.Icc 0 T) → w 0 = z₀ →
        (∀ t ∈ Set.Ioo 0 T, ∀ i s, 0 ≤ w t (i, s) ∧ w t (i, s) ≤ 1) →
        (∀ t ∈ Set.Ioo 0 T, ∀ i s,
          HasDerivAt (fun u ↦ w u (i, s)) (nimfaField B qSelf qPair (w t) (i, s)) t) →
        ∀ t ∈ Set.Icc 0 T, w t = z t) := by
  let x₀ : EuclideanSpace ℝ (V × S) := WithLp.toLp 2 z₀
  obtain ⟨x, hx_cont, hx_0, hx_box, hx_node_sum, hx_dIcc, hx_dIoo, hx_uniq⟩ :=
    existsUnique_nimfaVecSol_on_Icc (x₀ := x₀) hB hqS hqP hT (fun p ↦ hz₀_nn p.1 p.2) hz₀_sum
  let z : ℝ → (V × S) → ℝ := fun t p ↦ x t p
  refine ⟨z, ?_, ?_, fun t ht i s ↦ hx_box t ht (i, s), hx_node_sum, ?_, ?_, ?_⟩
  · exact continuousOn_pi.mpr fun p ↦
      (EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp_continuousOn hx_cont
  · funext p; exact congr_arg (fun y : EuclideanSpace ℝ (V × S) ↦ y p) hx_0
  · intro t ht i s
    have hcomp : HasDerivWithinAt (fun u ↦ z u (i, s))
        (nimfaVecField B qSelf qPair (x t) (i, s)) (Set.Icc 0 T) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i, s)).hasFDerivAt.comp_hasDerivWithinAt t (hx_dIcc t ht)
    rwa [nimfaVecField_apply] at hcomp
  · intro t ht i s
    have hcomp : HasDerivAt (fun u ↦ z u (i, s))
        (nimfaVecField B qSelf qPair (x t) (i, s)) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i, s)).hasFDerivAt.comp_hasDerivAt t (hx_dIoo t ht)
    rwa [nimfaVecField_apply] at hcomp
  · intro w hw_cont hw_0 hw_box hw_deriv t ht
    let y : ℝ → EuclideanSpace ℝ (V × S) := fun u ↦ WithLp.toLp 2 (w u)
    have hy_cont : ContinuousOn y (Set.Icc 0 T) := by
      intro r hr
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Filter.Tendsto (fun u ↦ ∑ p : V × S, |w u p - w r p|)
          (nhdsWithin r (Set.Icc 0 T)) (nhds 0) :=
        tendsto_finset_sum_zero _ Finset.univ (fun p u ↦ |w u p - w r p|) fun p _ ↦ by
          simpa only [Function.comp_apply, sub_self, abs_zero] using
            (((continuous_apply p).continuousAt.comp_continuousWithinAt
              (hw_cont r hr)).sub_const (w r p)).abs
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun u ↦ norm_euclideanSpace_le_sum_abs (y u - y r)) h0
    have hy_0 : y 0 = x₀ := by ext p; exact congr_fun hw_0 p
    have hy_deriv : ∀ r ∈ Set.Ioo 0 T, HasDerivAt y (nimfaVecField B qSelf qPair (y r)) r := by
      intro r hr
      rw [hasDerivAt_iff_tendsto]
      have h0 : Filter.Tendsto
          (fun u ↦ ∑ p : V × S,
            ‖u - r‖⁻¹ * |w u p - w r p - (u - r) * nimfaField B qSelf qPair (w r) p|)
          (nhds r) (nhds 0) :=
        tendsto_finset_sum_zero _ Finset.univ
          (fun p u ↦ ‖u - r‖⁻¹ * |w u p - w r p - (u - r) * nimfaField B qSelf qPair (w r) p|)
          fun p _ ↦ by
            have hp := hasDerivAt_iff_tendsto.mp (hw_deriv r hr p.1 p.2)
            simpa only [Real.norm_eq_abs, smul_eq_mul] using hp
      refine squeeze_zero (fun _ ↦ by positivity) (fun u ↦ ?_) h0
      calc ‖u - r‖⁻¹ * ‖y u - y r - (u - r) • nimfaVecField B qSelf qPair (y r)‖
        _ ≤ ‖u - r‖⁻¹ *
              ∑ p : V × S, |(y u - y r - (u - r) • nimfaVecField B qSelf qPair (y r)) p| :=
            mul_le_mul_of_nonneg_left (norm_euclideanSpace_le_sum_abs _) (by positivity)
        _ = ∑ p : V × S,
              ‖u - r‖⁻¹ * |w u p - w r p - (u - r) * nimfaField B qSelf qPair (w r) p| := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by
              simp only [y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nimfaVecField_apply]
    have heq := hx_uniq y hy_cont hy_0 (fun r hr p ↦ hw_box r hr p.1 p.2) hy_deriv t ht
    funext p
    exact congr_arg (fun u : EuclideanSpace ℝ (V × S) ↦ u p) heq

end NIMFA

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Two-state SI pairwise rate: neighbor in `true` (infected) converts neighbor from `false`
(susceptible) to `true` at rate `1`. -/
def siPairRate (sTil s s' : Bool) : ℝ :=
  if sTil = true ∧ s = false ∧ s' = true then 1 else 0

lemma siPairRate_def (sTil s s' : Bool) :
    siPairRate sTil s s' = if sTil = true ∧ s = false ∧ s' = true then 1 else 0 := by
  unfold siPairRate; rfl

lemma siPairRate_nonneg (sTil s s' : Bool) (_ : s ≠ s') : 0 ≤ siPairRate sTil s s' := by
  dsimp [siPairRate]; split_ifs <;> norm_num

/-- Positive witness: the 2-node SI system with `Matrix.swapMatrixFinTwo` has a nonzero Markov
generator and valid NIMFA solution. -/
theorem exists_si_networkGenerator_ne_zero :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (qSelf : Bool → Bool → ℝ) (qPair : Bool → Bool → Bool → ℝ),
      (networkGenerator B qSelf qPair).IsMarkovGenerator ∧
      networkGenerator B qSelf qPair ≠ 0 := by
  refine ⟨swapMatrixFinTwo, 0, siPairRate, ?_, ?_⟩
  · exact isMarkovGenerator_networkGenerator isStochasticMatrix_swapMatrixFinTwo.nonneg
      (fun _ _ _ ↦ le_rfl) siPairRate_nonneg
  · intro h
    let ξ : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
    have h01 := congr_fun (congr_fun h ξ) (Function.update ξ 1 true)
    rw [networkGenerator_apply_update_ne _ _ _ ξ 1 (by simp [ξ])] at h01
    simp [networkNodeRate_apply, diagZeroSelfRate, diagZeroPairRate, siPairRate,
      swapMatrixFinTwo_apply, ξ] at h01

/-- Negative witness: negating the SI pairwise rate violates `Matrix.IsMarkovGenerator` for the
local node rate and the global network generator. -/
theorem not_isMarkovGenerator_neg_si :
    ¬ (networkGenerator (swapMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℝ) 0
      (fun sTil s s' ↦ -siPairRate sTil s s')).IsMarkovGenerator := by
  intro h
  let ξ : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  have hdiff : ξ ≠ Function.update ξ 1 true := fun heq ↦ by
    have := congr_fun heq 1
    simp [ξ] at this
  have hentry := h.offDiag hdiff
  rw [networkGenerator_apply_update_ne _ _ _ ξ 1 (by simp [ξ])] at hentry
  simp [networkNodeRate_apply, diagZeroSelfRate, diagZeroPairRate, siPairRate,
    swapMatrixFinTwo_apply, ξ] at hentry
  norm_num at hentry

end Witnesses

end ProbabilityTheory
