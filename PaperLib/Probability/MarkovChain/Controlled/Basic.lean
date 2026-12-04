module

public import PaperLib.Probability.Control.BellmanDuality
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ConditionalProbability

/-!
# Controlled Markov Chains: Filtrations, Empirical Counts, Cylinders, and Trajectories

Measure-theoretic foundation for discrete-time controlled Markov chains on finite state spaces `S`
and measurable action spaces `A`:

1. **Controlled Markov chain (`ProbabilityTheory.IsControlledMarkovChain`)**: filtration
   adaptation of `X : ℕ → Ω → S` and `a : ℕ → Ω → A`, row-stochasticity of `M l` via
   `IsStochasticMatrix`, and `P[1_{X_{i+1} = t} | ℱ i] =ᵐ[P] fun ω ↦ M (a i ω) (X i ω) t`.
2. **Natural filtration (`ProbabilityTheory.cmcNaturalFiltration`)**: generated via
   `⨆ j ≤ i, MeasurableSpace.comap (fun ω ↦ (X j ω, a j ω)) inferInstance` without topological
   assumptions, with adaptation and minimality (`ProbabilityTheory.cmcNaturalFiltration_le_iff`).
3. **Empirical counts and estimator**: `ProbabilityTheory.cmcVisitCount`,
   `ProbabilityTheory.cmcTransitionCount`, `ProbabilityTheory.cmcTransitionEst`, row-sum
   conservation, filtration measurability, and the pointwise Pearson chi-square identity
   (`ProbabilityTheory.sum_cmcTransitionCount_sub_sq_div_eq`).
4. **Finite-history cylinders and conditional laws**: `ProbabilityTheory.cmcHistoryEvent`,
   `ProbabilityTheory.cmcPreHistoryEvent`, one-step factorizations
   (`ProbabilityTheory.cmc_measureReal_historyEvent_inter_next_state`,
   `ProbabilityTheory.cmc_measureReal_historyEvent_succ`), and cylinder characterization
   (`ProbabilityTheory.isControlledMarkovChain_natural_iff_cylinder`).
5. **Canonical Ionescu–Tulcea trajectory realization**: `ProbabilityTheory.cmcPolicyTrajMeasure`
   via `ProbabilityTheory.Kernel.trajMeasure`, exact time-0 and one-step cylinder mass formulas,
   `ProbabilityTheory.isControlledMarkovChain_cmcPolicyTrajMeasure`, and non-vacuity and sharpness
   witnesses on `Fin 2 × Fin 2`.

## Main declarations

* `ProbabilityTheory.IsControlledMarkovChain`, `ProbabilityTheory.isControlledMarkovChain_iff`
* `ProbabilityTheory.cmcNaturalFiltration`, `ProbabilityTheory.cmcNaturalFiltration_le_iff`
* `ProbabilityTheory.cmcVisitCount`, `ProbabilityTheory.cmcTransitionCount`,
  `ProbabilityTheory.cmcTransitionEst`, `ProbabilityTheory.sum_cmcTransitionCount_sub_sq_div_eq`
* `ProbabilityTheory.cmcHistoryEvent`, `ProbabilityTheory.cmcPreHistoryEvent`,
  `ProbabilityTheory.cmc_measureReal_historyEvent_inter_next_state`,
  `ProbabilityTheory.cmc_measureReal_historyEvent_succ`,
  `ProbabilityTheory.isControlledMarkovChain_natural_iff_cylinder`
* `ProbabilityTheory.cmcPolicyTrajMeasure`,
  `ProbabilityTheory.cmcPolicyTrajMeasure_measureReal_historyEvent_zero`,
  `ProbabilityTheory.cmcPolicyTrajMeasure_measureReal_historyEvent_succ`,
  `ProbabilityTheory.isControlledMarkovChain_cmcPolicyTrajMeasure`,
  `ProbabilityTheory.exists_nontrivial_isControlledMarkovChain`

## Source correspondence

* Discrete-time controlled Markov chain and MDP trajectory theory (`IsControlledMarkovChain`,
  `cmcNaturalFiltration`, `cmcVisitCount`, `cmcTransitionCount`, `cmcTransitionEst`,
  `cmcHistoryEvent`, `cmcPreHistoryEvent`, `cmcPolicyTrajMeasure`).
-/

@[expose] public section

open Filter Finset Function MeasureTheory MeasurableSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section ControlledMarkovChainClass

/-- A discrete-time state-action process `(X, a)` adapted to a filtration `ℱ` on `(Ω, mΩ, P)` is
a controlled Markov chain with transition matrices `M : A → S → S → ℝ` if each `M l` is
row-stochastic and the conditional probability of `X (i + 1) = t` given `ℱ i` equals
`M (a i ω) (X i ω) t` almost surely. -/
class IsControlledMarkovChain {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (ℱ : Filtration ℕ mΩ)
    (M : A → S → S → ℝ) (P : Measure Ω) : Prop where
  adapted_state : Adapted ℱ X
  adapted_action : Adapted ℱ a
  stochastic : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t)
  condExp_next : ∀ (i : ℕ) (t : S),
    P[(Set.indicator {ω | X (i + 1) ω = t} (fun _ ↦ (1 : ℝ))) | ℱ i] =ᵐ[P]
      fun ω ↦ M (a i ω) (X i ω) t

/-- Unfolding characterization of `IsControlledMarkovChain` into its four defining properties. -/
@[simp, grind =]
theorem isControlledMarkovChain_iff {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (ℱ : Filtration ℕ mΩ)
    (M : A → S → S → ℝ) (P : Measure Ω) :
    IsControlledMarkovChain X a ℱ M P ↔
      Adapted ℱ X ∧ Adapted ℱ a ∧
        (∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t)) ∧
        (∀ (i : ℕ) (t : S),
          P[(Set.indicator {ω | X (i + 1) ω = t} (fun _ ↦ (1 : ℝ))) | ℱ i] =ᵐ[P]
            fun ω ↦ M (a i ω) (X i ω) t) :=
  ⟨fun h ↦ ⟨h.adapted_state, h.adapted_action, h.stochastic, h.condExp_next⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

section Accessors

variable {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ} {P : Measure Ω}

/-- Transition probabilities of a controlled Markov chain are nonnegative. -/
lemma IsControlledMarkovChain.nonneg (h : IsControlledMarkovChain X a ℱ M P) (l : A) (s t : S) :
    0 ≤ M l s t := (h.stochastic l).nonneg s t

/-- For every action `l` and state `s`, transition probabilities sum to `1` over next states. -/
lemma IsControlledMarkovChain.sum_eq_one (h : IsControlledMarkovChain X a ℱ M P) (l : A) (s : S) :
    ∑ t, M l s t = 1 := (h.stochastic l).row_sum s

/-- Transition probabilities of a controlled Markov chain are bounded above by `1`. -/
lemma IsControlledMarkovChain.le_one (h : IsControlledMarkovChain X a ℱ M P)
    (l : A) (s t : S) : M l s t ≤ 1 :=
  (Finset.single_le_sum (fun t' _ ↦ h.nonneg l s t') (Finset.mem_univ t)).trans_eq
    (h.sum_eq_one l s)

/-- Ambient measurability of the state coordinate `X i` for a controlled Markov chain. -/
lemma IsControlledMarkovChain.measurable_state (h : IsControlledMarkovChain X a ℱ M P) (i : ℕ) :
    Measurable (X i) := (h.adapted_state i).mono (ℱ.le i) le_rfl

/-- Ambient measurability of the action coordinate `a i` for a controlled Markov chain. -/
lemma IsControlledMarkovChain.measurable_action (h : IsControlledMarkovChain X a ℱ M P) (i : ℕ) :
    Measurable (a i) := (h.adapted_action i).mono (ℱ.le i) le_rfl

end Accessors

end ControlledMarkovChainClass

section NaturalFiltration

variable {Ω S A : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]

/-- Natural state-action filtration `ℱ_i = σ((X_j, a_j) : j ≤ i)` generated without topological
or Borel assumptions on `S` and `A`. -/
def cmcNaturalFiltration (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq i := ⨆ j ≤ i, MeasurableSpace.comap (fun ω ↦ (X j ω, a j ω)) inferInstance
  mono' _ _ hij := iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hj.trans hij) le_rfl
  le' _ := iSup₂_le fun j _ ↦ ((hX j).prodMk (ha j)).comap_le

/-- Definitional formula for `cmcNaturalFiltration`. -/
lemma cmcNaturalFiltration_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i))
    (ha : ∀ i, Measurable (a i)) : (cmcNaturalFiltration X a hX ha : ℕ → MeasurableSpace Ω) =
    fun i ↦ ⨆ j ≤ i, MeasurableSpace.comap (fun ω ↦ (X j ω, a j ω)) inferInstance := rfl

/-- Evaluation of `cmcNaturalFiltration` at time `i`. -/
@[simp, grind =] lemma cmcNaturalFiltration_apply (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (i : ℕ) :
    cmcNaturalFiltration X a hX ha i =
      ⨆ j ≤ i, MeasurableSpace.comap (fun ω ↦ (X j ω, a j ω)) inferInstance := rfl

/-- The state process `X` is adapted to `cmcNaturalFiltration X a hX ha`. -/
theorem adapted_state_cmcNaturalFiltration (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) :
    Adapted (cmcNaturalFiltration X a hX ha) X := fun i ↦
  (measurable_fst.comp (comap_measurable (fun ω ↦ (X i ω, a i ω)))).mono
    (le_iSup₂_of_le i le_rfl le_rfl) le_rfl

/-- The action process `a` is adapted to `cmcNaturalFiltration X a hX ha`. -/
theorem adapted_action_cmcNaturalFiltration (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) :
    Adapted (cmcNaturalFiltration X a hX ha) a := fun i ↦
  (measurable_snd.comp (comap_measurable (fun ω ↦ (X i ω, a i ω)))).mono
    (le_iSup₂_of_le i le_rfl le_rfl) le_rfl

/-- Universal property of the natural state-action filtration: `cmcNaturalFiltration X a hX ha ≤ ℱ`
if and only if both `X` and `a` are adapted to `ℱ`. -/
theorem cmcNaturalFiltration_le_iff (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) :
    cmcNaturalFiltration X a hX ha ≤ ℱ ↔ Adapted ℱ X ∧ Adapted ℱ a := by
  constructor
  · intro h; exact ⟨fun i ↦ (adapted_state_cmcNaturalFiltration X a hX ha i).mono (h i) le_rfl,
      fun i ↦ (adapted_action_cmcNaturalFiltration X a hX ha i).mono (h i) le_rfl⟩
  · rintro ⟨hXF, haF⟩ i
    rw [cmcNaturalFiltration_apply]
    exact iSup₂_le fun j hji ↦ ((hXF j).prodMk (haF j)).comap_le.trans (ℱ.mono hji)

/-- At time `n`, `cmcNaturalFiltration X a hX ha n` coincides with the comap of the finite prefix
`ω ↦ (fun i : Fin (n + 1) ↦ (X i ω, a i ω))`. -/
lemma cmcNaturalFiltration_eq_comap_prefix (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (n : ℕ) :
    cmcNaturalFiltration X a hX ha n =
      MeasurableSpace.comap (fun ω (i : Fin (n + 1)) ↦ (X i ω, a i ω)) inferInstance := by
  rw [cmcNaturalFiltration_apply,
    MeasurableSpace.comap_process_pi (fun (i : Fin (n + 1)) ω ↦ (X i ω, a i ω))]
  exact le_antisymm
    (iSup₂_le fun j hj ↦ le_iSup_of_le (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) le_rfl)
    (iSup_le fun i ↦ le_iSup₂_of_le i.1 (Nat.lt_succ_iff.1 i.2) le_rfl)

end NaturalFiltration

section EmpiricalCounts

variable {Ω S A : Type*}

/-- Empirical state-action visit count `N_n(s, l) = ∑_{i < n} 1_{X_i = s, a_i = l}`. -/
noncomputable def cmcVisitCount (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s : S) (l : A) (n : ℕ) (ω : Ω) :
    ℕ := by classical exact ∑ i ∈ Finset.range n, if X i ω = s ∧ a i ω = l then 1 else 0

/-- Empirical transition count `N_n(s, l, t) = ∑_{i < n} 1_{X_i = s, X_{i+1} = t, a_i = l}`. -/
noncomputable def cmcTransitionCount (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (s t : S) (l : A) (n : ℕ) (ω : Ω) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range n, if X i ω = s ∧ X (i + 1) ω = t ∧ a i ω = l then 1 else 0

/-- Empirical count-based transition probability estimator
`\hat{M}_n(l, s, t) = N_n(s, l, t) / N_n(s, l)`. -/
noncomputable def cmcTransitionEst (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (s t : S) (l : A) (n : ℕ) (ω : Ω) : ℝ :=
  (cmcTransitionCount X a s t l n ω : ℝ) / (cmcVisitCount X a s l n ω : ℝ)

/-- Definitional formula for `cmcVisitCount`. -/
lemma cmcVisitCount_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s : S) (l : A) (n : ℕ) (ω : Ω) :
    cmcVisitCount X a s l n ω =
      by classical exact ∑ i ∈ Finset.range n, if X i ω = s ∧ a i ω = l then 1 else 0 := rfl

/-- Definitional formula for `cmcTransitionCount`. -/
lemma cmcTransitionCount_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s t : S) (l : A) (n : ℕ) (ω : Ω) :
    cmcTransitionCount X a s t l n ω = by
      classical
      exact ∑ i ∈ Finset.range n, if X i ω = s ∧ X (i + 1) ω = t ∧ a i ω = l then 1 else 0 := rfl

/-- Definitional formula for `cmcTransitionEst`. -/
lemma cmcTransitionEst_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s t : S) (l : A) (n : ℕ) (ω : Ω) :
    cmcTransitionEst X a s t l n ω =
      (cmcTransitionCount X a s t l n ω : ℝ) / (cmcVisitCount X a s l n ω : ℝ) := rfl

/-- At horizon `0`, the empirical visit count vanishes. -/
@[simp, grind =] lemma cmcVisitCount_zero (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s : S) (l : A) (ω : Ω) :
    cmcVisitCount X a s l 0 ω = 0 := by rw [cmcVisitCount_def]; simp

/-- At horizon `0`, the empirical transition count vanishes. -/
@[simp, grind =] lemma cmcTransitionCount_zero
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s t : S) (l : A) (ω : Ω) :
    cmcTransitionCount X a s t l 0 ω = 0 := by rw [cmcTransitionCount_def]; simp

/-- At horizon `0`, the empirical transition estimator vanishes. -/
@[simp, grind =] lemma cmcTransitionEst_zero (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (s t : S) (l : A) (ω : Ω) : cmcTransitionEst X a s t l 0 ω = 0 := by
  rw [cmcTransitionEst_def, cmcTransitionCount_zero, cmcVisitCount_zero]; simp

/-- One-step recurrence for `cmcVisitCount` at horizon `n + 1`. -/
lemma cmcVisitCount_succ (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s : S) (l : A) (n : ℕ) (ω : Ω) :
    cmcVisitCount X a s l (n + 1) ω = cmcVisitCount X a s l n ω +
      by classical exact if X n ω = s ∧ a n ω = l then 1 else 0 := by
  classical simp only [cmcVisitCount_def, Finset.sum_range_succ]

/-- One-step recurrence for `cmcTransitionCount` at horizon `n + 1`. -/
lemma cmcTransitionCount_succ (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s t : S) (l : A) (n : ℕ) (ω : Ω) :
    cmcTransitionCount X a s t l (n + 1) ω = cmcTransitionCount X a s t l n ω +
      by classical exact if X n ω = s ∧ X (n + 1) ω = t ∧ a n ω = l then 1 else 0 := by
  classical simp only [cmcTransitionCount_def, Finset.sum_range_succ]

/-- One-step recurrence for `cmcTransitionEst` at horizon `n + 1`. -/
lemma cmcTransitionEst_succ (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s t : S) (l : A) (n : ℕ) (ω : Ω) :
    cmcTransitionEst X a s t l (n + 1) ω =
      ((cmcTransitionCount X a s t l n ω : ℝ) +
        by classical exact if X n ω = s ∧ X (n + 1) ω = t ∧ a n ω = l then 1 else 0) /
      ((cmcVisitCount X a s l n ω : ℝ) +
        by classical exact if X n ω = s ∧ a n ω = l then 1 else 0) := by
  classical
  rw [cmcTransitionEst_def, cmcTransitionCount_succ, cmcVisitCount_succ]; push_cast; congr 2

/-- Every empirical transition count is bounded above by the corresponding state-action visit
count. -/
lemma cmcTransitionCount_le_cmcVisitCount (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (s t : S) (l : A) (n : ℕ) (ω : Ω) :
    cmcTransitionCount X a s t l n ω ≤ cmcVisitCount X a s l n ω := by
  classical
  rw [cmcTransitionCount_def, cmcVisitCount_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2 <;> [exact le_rfl; exact absurd ⟨h1.1, h1.2.2⟩ h2;
    exact Nat.zero_le _; exact le_rfl]

/-- Every empirical state-action visit count up to horizon `n` is at most `n`. -/
lemma cmcVisitCount_le (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s : S) (l : A) (n : ℕ) (ω : Ω) :
    cmcVisitCount X a s l n ω ≤ n := by
  classical
  rw [cmcVisitCount_def]
  calc (∑ i ∈ Finset.range n, if X i ω = s ∧ a i ω = l then 1 else 0)
      ≤ ∑ _i ∈ Finset.range n, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = n := by simp

/-- Summing empirical transition counts over all next states `t : S` recovers the visit count
`cmcVisitCount X a s l n ω`. -/
theorem sum_cmcTransitionCount_eq_cmcVisitCount [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (s : S) (l : A) (n : ℕ) (ω : Ω) :
    ∑ t : S, cmcTransitionCount X a s t l n ω = cmcVisitCount X a s l n ω := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [cmcTransitionCount_succ, Finset.sum_add_distrib, ih, cmcVisitCount_succ]
    congr 1
    by_cases h : X n ω = s ∧ a n ω = l
    · have h_eq : (∑ t : S, if X n ω = s ∧ X (n + 1) ω = t ∧ a n ω = l then 1 else 0) =
          ∑ t : S, if t = X (n + 1) ω then 1 else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases ht : t = X (n + 1) ω <;> simp [h.1, h.2, ht, eq_comm]
      rw [h_eq, Finset.sum_ite_eq' Finset.univ (X (n + 1) ω)]; simp [h]
    · have h0 : ∀ t : S, ¬ (X n ω = s ∧ X (n + 1) ω = t ∧ a n ω = l) :=
        fun t ht ↦ h ⟨ht.1, ht.2.2⟩
      simp [h, h0]

/-- Summing empirical visit counts over all state-action pairs `(s, l) : S × A` equals `n`. -/
theorem sum_cmcVisitCount_eq [Fintype S] [Fintype A] (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (n : ℕ) (ω : Ω) : ∑ s : S, ∑ l : A, cmcVisitCount X a s l n ω = n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [cmcVisitCount_succ, Finset.sum_add_distrib, ih]
    congr 1
    have h_eq : (∑ s : S, ∑ l : A, if X n ω = s ∧ a n ω = l then 1 else 0) =
        ∑ s : S, if X n ω = s then (∑ l : A, if l = a n ω then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by by_cases hs : X n ω = s <;> simp [hs, eq_comm]
    rw [h_eq]; simp [eq_comm]

/-- Empirical transition probability estimates are nonnegative. -/
lemma cmcTransitionEst_nonneg (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s t : S) (l : A) (n : ℕ) (ω : Ω) :
    0 ≤ cmcTransitionEst X a s t l n ω := by rw [cmcTransitionEst_def]; positivity

/-- Empirical transition probability estimates are bounded above by `1`. -/
lemma cmcTransitionEst_le_one (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s t : S) (l : A) (n : ℕ) (ω : Ω) :
    cmcTransitionEst X a s t l n ω ≤ 1 := by
  rw [cmcTransitionEst_def]
  by_cases hv : cmcVisitCount X a s l n ω = 0
  · simp [hv]
  · exact div_le_one_of_le₀
      (Nat.cast_le.mpr (cmcTransitionCount_le_cmcVisitCount X a s t l n ω)) (Nat.cast_nonneg _)

private lemma sum_cmcTransitionEst_eq_div [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (s : S) (l : A) (n : ℕ) (ω : Ω) :
    ∑ t : S, cmcTransitionEst X a s t l n ω =
      (cmcVisitCount X a s l n ω : ℝ) / (cmcVisitCount X a s l n ω : ℝ) := by
  simp_rw [cmcTransitionEst_def, ← Finset.sum_div]
  rw [← Nat.cast_sum, sum_cmcTransitionCount_eq_cmcVisitCount]

/-- Across all next states `t : S`, the empirical transition estimates sum to at most `1`. -/
lemma sum_cmcTransitionEst_le_one [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (s : S) (l : A) (n : ℕ) (ω : Ω) : ∑ t : S, cmcTransitionEst X a s t l n ω ≤ 1 := by
  rw [sum_cmcTransitionEst_eq_div]
  by_cases hv : cmcVisitCount X a s l n ω = 0
  · simp [hv]
  · rw [div_self (Nat.cast_ne_zero.mpr hv)]

/-- Whenever `(s, l)` has been visited at least once (`0 < cmcVisitCount X a s l n ω`), the
empirical transition estimates sum to `1`. -/
lemma sum_cmcTransitionEst_eq_one_of_pos [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (s : S) (l : A) (n : ℕ) (ω : Ω) (hpos : 0 < cmcVisitCount X a s l n ω) :
    ∑ t : S, cmcTransitionEst X a s t l n ω = 1 := by
  rw [sum_cmcTransitionEst_eq_div]; exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

section Measurability

private lemma measurable_cmcVisitCount_aux {m : MeasurableSpace Ω} [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s : S) (l : A) (n : ℕ)
    (hX : ∀ i < n, Measurable[m] (X i)) (ha : ∀ i < n, Measurable[m] (a i)) :
    Measurable[m] (cmcVisitCount X a s l n) := by
  classical
  change Measurable[m] fun ω ↦ ∑ i ∈ Finset.range n, if X i ω = s ∧ a i ω = l then 1 else 0
  refine Finset.measurable_sum (Finset.range n) fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact Measurable.ite (((hX i hi) (measurableSet_singleton s)).inter
    ((ha i hi) (measurableSet_singleton l))) measurable_const measurable_const

private lemma measurable_cmcTransitionCount_aux {m : MeasurableSpace Ω} [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (s t : S) (l : A) (n : ℕ)
    (hX : ∀ i ≤ n, Measurable[m] (X i)) (ha : ∀ i < n, Measurable[m] (a i)) :
    Measurable[m] (cmcTransitionCount X a s t l n) := by
  classical
  change Measurable[m] fun ω ↦
    ∑ i ∈ Finset.range n, if X i ω = s ∧ X (i + 1) ω = t ∧ a i ω = l then 1 else 0
  refine Finset.measurable_sum (Finset.range n) fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact Measurable.ite (((hX i (Nat.le_of_lt hi)) (measurableSet_singleton s)).inter
    (((hX (i + 1) hi) (measurableSet_singleton t)).inter
      ((ha i hi) (measurableSet_singleton l)))) measurable_const measurable_const

section AmbientMeasurability
variable [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Ambient measurability of `cmcVisitCount X a s l n`. -/
lemma measurable_cmcVisitCount (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (s : S) (l : A) (n : ℕ) :
    Measurable (cmcVisitCount X a s l n) :=
  measurable_cmcVisitCount_aux X a s l n (fun i _ ↦ hX i) (fun i _ ↦ ha i)

/-- Ambient measurability of `cmcTransitionCount X a s t l n`. -/
lemma measurable_cmcTransitionCount (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (s t : S) (l : A) (n : ℕ) :
    Measurable (cmcTransitionCount X a s t l n) :=
  measurable_cmcTransitionCount_aux X a s t l n (fun i _ ↦ hX i) (fun i _ ↦ ha i)

/-- Ambient measurability of `cmcTransitionEst X a s t l n`. -/
lemma measurable_cmcTransitionEst (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (s t : S) (l : A) (n : ℕ) :
    Measurable (cmcTransitionEst X a s t l n) :=
  (measurable_from_top.comp (measurable_cmcTransitionCount X a hX ha s t l n)).div
    (measurable_from_top.comp (measurable_cmcVisitCount X a hX ha s l n))
end AmbientMeasurability

section FiltrationMeasurability
variable {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ}

/-- Filtration measurability of `cmcVisitCount X a s l n` with respect to `ℱ n` when `X` and `a`
are `ℱ`-adapted. -/
lemma Adapted.measurable_cmcVisitCount (hX : Adapted ℱ X) (ha : Adapted ℱ a) (s : S) (l : A)
    (n : ℕ) : Measurable[ℱ n] (cmcVisitCount X a s l n) := measurable_cmcVisitCount_aux X a s l n
  (fun _ hi ↦ hX.measurable_le (Nat.le_of_lt hi)) (fun _ hi ↦ ha.measurable_le (Nat.le_of_lt hi))

/-- Filtration measurability of `cmcTransitionCount X a s t l n` with respect to `ℱ n` when `X`
and `a` are `ℱ`-adapted. -/
lemma Adapted.measurable_cmcTransitionCount (hX : Adapted ℱ X) (ha : Adapted ℱ a)
    (s t : S) (l : A) (n : ℕ) : Measurable[ℱ n] (cmcTransitionCount X a s t l n) :=
  measurable_cmcTransitionCount_aux X a s t l n
    (fun _ hi ↦ hX.measurable_le hi) (fun _ hi ↦ ha.measurable_le (Nat.le_of_lt hi))

/-- Filtration measurability of `cmcTransitionEst X a s t l n` with respect to `ℱ n` when `X`
and `a` are `ℱ`-adapted. -/
lemma Adapted.measurable_cmcTransitionEst (hX : Adapted ℱ X) (ha : Adapted ℱ a)
    (s t : S) (l : A) (n : ℕ) : Measurable[ℱ n] (cmcTransitionEst X a s t l n) :=
  (measurable_from_top.comp (Adapted.measurable_cmcTransitionCount hX ha s t l n)).div
    (measurable_from_top.comp (Adapted.measurable_cmcVisitCount hX ha s l n))
end FiltrationMeasurability

end Measurability

/-- Pointwise algebraic Pearson chi-square identity: for every row `M_row : S → ℝ`, state `s`,
action `l`, horizon `n`, and sample `ω` (with totalized division),
`∑ t, (N_n(s, l, t) - N_n(s, l) * M_row t)^2 / (N_n(s, l) * M_row t)` equals
`∑ t, (√N_n(s, l) * (\hat{M}_n(l, s, t) - M_row t))^2 / M_row t`. -/
theorem sum_cmcTransitionCount_sub_sq_div_eq [Fintype S] (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (M_row : S → ℝ) (s : S) (l : A) (n : ℕ) (ω : Ω) :
    ∑ t : S, ((cmcTransitionCount X a s t l n ω : ℝ) -
        (cmcVisitCount X a s l n ω : ℝ) * M_row t) ^ 2 /
        ((cmcVisitCount X a s l n ω : ℝ) * M_row t) =
      ∑ t : S, (Real.sqrt (cmcVisitCount X a s l n ω) *
        (cmcTransitionEst X a s t l n ω - M_row t)) ^ 2 / M_row t := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [cmcTransitionEst_def]
  by_cases hv : cmcVisitCount X a s l n ω = 0
  · have hc : cmcTransitionCount X a s t l n ω = 0 :=
      Nat.eq_zero_of_le_zero (hv ▸ cmcTransitionCount_le_cmcVisitCount X a s t l n ω)
    simp [hv, hc]
  · by_cases hp : M_row t = 0
    · simp [hp]
    · have hv_ne : (cmcVisitCount X a s l n ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp

end EmpiricalCounts

section CylinderEvents

variable {Ω S A : Type*}

/-- Finite-history cylinder event `{ω | ∀ i : Fin (n + 1), (X i ω, a i ω) = w i}` up to step
`n` inclusive. -/
def cmcHistoryEvent (X : ℕ → Ω → S) (a : ℕ → Ω → A) (n : ℕ) (w : Fin (n + 1) → S × A) :
    Set Ω := {ω | ∀ i : Fin (n + 1), (X i ω, a i ω) = w i}

/-- Pre-horizon cylinder event `{ω | ∀ i : Fin n, (X i ω, a i ω) = h i}` strictly before step
`n`. -/
def cmcPreHistoryEvent (X : ℕ → Ω → S) (a : ℕ → Ω → A) (n : ℕ) (h : Fin n → S × A) :
    Set Ω := {ω | ∀ i : Fin n, (X i ω, a i ω) = h i}

/-- Definitional formula for `cmcHistoryEvent`. -/
lemma cmcHistoryEvent_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (n : ℕ) (w : Fin (n + 1) → S × A) :
    cmcHistoryEvent X a n w = {ω | ∀ i : Fin (n + 1), (X i ω, a i ω) = w i} := rfl

/-- Definitional formula for `cmcPreHistoryEvent`. -/
lemma cmcPreHistoryEvent_def (X : ℕ → Ω → S) (a : ℕ → Ω → A) (n : ℕ) (h : Fin n → S × A) :
    cmcPreHistoryEvent X a n h = {ω | ∀ i : Fin n, (X i ω, a i ω) = h i} := rfl

/-- Membership characterization for `cmcHistoryEvent`. -/
@[simp, grind =] lemma mem_cmcHistoryEvent_iff
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (n : ℕ) (w : Fin (n + 1) → S × A) (ω : Ω) :
    ω ∈ cmcHistoryEvent X a n w ↔ ∀ i : Fin (n + 1), (X i ω, a i ω) = w i := Iff.rfl

/-- Membership characterization for `cmcPreHistoryEvent`. -/
@[simp, grind =] lemma mem_cmcPreHistoryEvent_iff
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (n : ℕ) (h : Fin n → S × A) (ω : Ω) :
    ω ∈ cmcPreHistoryEvent X a n h ↔ ∀ i : Fin n, (X i ω, a i ω) = h i := Iff.rfl

/-- At horizon `0`, `cmcPreHistoryEvent` is `Set.univ`. -/
@[simp] lemma cmcPreHistoryEvent_zero (X : ℕ → Ω → S) (a : ℕ → Ω → A) (h : Fin 0 → S × A) :
    cmcPreHistoryEvent X a 0 h = Set.univ := by ext ω; simp

/-- At horizon `0`, `cmcHistoryEvent` is `{ω | (X 0 ω, a 0 ω) = w 0}`. -/
lemma cmcHistoryEvent_zero (X : ℕ → Ω → S) (a : ℕ → Ω → A) (w : Fin 1 → S × A) :
    cmcHistoryEvent X a 0 w = {ω | (X 0 ω, a 0 ω) = w 0} := by ext ω; simp [Fin.forall_fin_one]

/-- `cmcPreHistoryEvent` at `n + 1` coincides with `cmcHistoryEvent` at `n`. -/
lemma cmcPreHistoryEvent_succ (X : ℕ → Ω → S) (a : ℕ → Ω → A) (n : ℕ) (w : Fin (n + 1) → S × A) :
    cmcPreHistoryEvent X a (n + 1) w = cmcHistoryEvent X a n w := rfl

/-- Decomposition of `cmcHistoryEvent` at `n + 1` into `cmcHistoryEvent X a n (Fin.init w)`
intersected with the step-`n + 1` state and action conditions. -/
lemma cmcHistoryEvent_succ (X : ℕ → Ω → S) (a : ℕ → Ω → A) (n : ℕ) (w : Fin (n + 2) → S × A) :
    cmcHistoryEvent X a (n + 1) w =
      (cmcHistoryEvent X a n (Fin.init w) ∩
        {ω | a (n + 1) ω = (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2}) ∩
        {ω | X (n + 1) ω = (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1} := by
  ext ω; simp only [mem_cmcHistoryEvent_iff, Fin.forall_fin_succ', Fin.init_def, Fin.val_castSucc,
    Fin.val_last, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.ext_iff]; tauto

/-- Appending `(t, l')` via `Fin.snoc` to `w : Fin (n + 1) → S × A` intersects
`cmcHistoryEvent X a n w` with `{ω | X (n + 1) ω = t ∧ a (n + 1) ω = l'}`. -/
lemma cmcHistoryEvent_snoc (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (n : ℕ) (w : Fin (n + 1) → S × A) (t : S) (l' : A) :
    cmcHistoryEvent X a (n + 1) (Fin.snoc w (t, l')) =
      cmcHistoryEvent X a n w ∩ {ω | X (n + 1) ω = t ∧ a (n + 1) ω = l'} := by
  ext ω; simp only [mem_cmcHistoryEvent_iff, Fin.forall_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.ext_iff]; tauto

/-- Every point in `cmcHistoryEvent X a n w` has `(X n ω, a n ω) = w ⟨n, Nat.lt_succ_self n⟩`. -/
lemma eq_of_mem_cmcHistoryEvent {X : ℕ → Ω → S} {a : ℕ → Ω → A}
    {n : ℕ} {w : Fin (n + 1) → S × A} {ω : Ω} (hω : ω ∈ cmcHistoryEvent X a n w) :
    (X n ω, a n ω) = w ⟨n, Nat.lt_succ_self n⟩ := hω ⟨n, Nat.lt_succ_self n⟩

section Measurability

/-- Filtration measurability of `cmcHistoryEvent X a n w` with respect to `ℱ n` when `X` and `a`
are `ℱ`-adapted. -/
lemma Adapted.measurableSet_cmcHistoryEvent {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ}
    (hX : Adapted ℱ X) (ha : Adapted ℱ a) (n : ℕ) (w : Fin (n + 1) → S × A) :
    MeasurableSet[ℱ n] (cmcHistoryEvent X a n w) := by
  rw [show cmcHistoryEvent X a n w = ⋂ i : Fin (n + 1), (fun ω ↦ (X i ω, a i ω)) ⁻¹' {w i}
    from by ext ω; simp [cmcHistoryEvent]]
  exact MeasurableSet.iInter fun i ↦ ((hX.measurable_le (Nat.lt_succ_iff.1 i.2)).prodMk
    (ha.measurable_le (Nat.lt_succ_iff.1 i.2))) (measurableSet_singleton (w i))

/-- Filtration measurability of `cmcPreHistoryEvent X a n h` with respect to `ℱ n` when `X` and
`a` are `ℱ`-adapted. -/
lemma Adapted.measurableSet_cmcPreHistoryEvent {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ}
    (hX : Adapted ℱ X) (ha : Adapted ℱ a) (n : ℕ) (h : Fin n → S × A) :
    MeasurableSet[ℱ n] (cmcPreHistoryEvent X a n h) := by
  cases n with
  | zero => rw [cmcPreHistoryEvent_zero]; exact MeasurableSet.univ
  | succ k =>
    rw [cmcPreHistoryEvent_succ]
    exact ℱ.mono (Nat.le_succ k) _ (Adapted.measurableSet_cmcHistoryEvent hX ha k h)

variable [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Measurability of `cmcHistoryEvent X a n w` in `cmcNaturalFiltration X a hX ha n`. -/
lemma measurableSet_cmcHistoryEvent_cmcNaturalFiltration (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (n : ℕ) (w : Fin (n + 1) → S × A) :
    MeasurableSet[cmcNaturalFiltration X a hX ha n] (cmcHistoryEvent X a n w) :=
  Adapted.measurableSet_cmcHistoryEvent (adapted_state_cmcNaturalFiltration X a hX ha)
    (adapted_action_cmcNaturalFiltration X a hX ha) n w

/-- Measurability of `cmcPreHistoryEvent X a n h` in `cmcNaturalFiltration X a hX ha n`. -/
lemma measurableSet_cmcPreHistoryEvent_cmcNaturalFiltration (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (n : ℕ) (h : Fin n → S × A) :
    MeasurableSet[cmcNaturalFiltration X a hX ha n] (cmcPreHistoryEvent X a n h) :=
  Adapted.measurableSet_cmcPreHistoryEvent (adapted_state_cmcNaturalFiltration X a hX ha)
    (adapted_action_cmcNaturalFiltration X a hX ha) n h

/-- Ambient measurability of `cmcHistoryEvent X a n w`. -/
lemma measurableSet_cmcHistoryEvent (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (n : ℕ) (w : Fin (n + 1) → S × A) :
    MeasurableSet (cmcHistoryEvent X a n w) :=
  (cmcNaturalFiltration X a hX ha).le n _
    (measurableSet_cmcHistoryEvent_cmcNaturalFiltration X a hX ha n w)

/-- Ambient measurability of `cmcPreHistoryEvent X a n h`. -/
lemma measurableSet_cmcPreHistoryEvent (X : ℕ → Ω → S) (a : ℕ → Ω → A)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (n : ℕ) (h : Fin n → S × A) :
    MeasurableSet (cmcPreHistoryEvent X a n h) :=
  (cmcNaturalFiltration X a hX ha).le n _
    (measurableSet_cmcPreHistoryEvent_cmcNaturalFiltration X a hX ha n h)

end Measurability

section ConditionalProbabilities

section
variable {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ} {P : Measure Ω}

private lemma cmc_measureReal_inter_next_state_of_measurableSet
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    (n : ℕ) {E : Set Ω} (hE : MeasurableSet[ℱ n] E)
    {s₀ : S} {l₀ : A} (hEn : ∀ ω ∈ E, X n ω = s₀ ∧ a n ω = l₀) (t : S) :
    P.real (E ∩ {ω | X (n + 1) ω = t}) = M l₀ s₀ t * P.real E := by
  classical
  have hEm : MeasurableSet E := ℱ.le n _ hE
  have hXt : MeasurableSet {ω | X (n + 1) ω = t} :=
    hcmc.measurable_state (n + 1) (measurableSet_singleton t)
  have hf_int : Integrable ({ω | X (n + 1) ω = t}.indicator (fun _ ↦ (1 : ℝ))) P := by
    refine Integrable.of_bound (measurable_const.indicator hXt).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num
  calc P.real (E ∩ {ω | X (n + 1) ω = t})
      = ∫ ω in E ∩ {ω | X (n + 1) ω = t}, (1 : ℝ) ∂P := by rw [setIntegral_one_eq_measureReal]
    _ = ∫ ω in E, ({ω | X (n + 1) ω = t}.indicator (fun _ ↦ (1 : ℝ))) ω ∂P :=
      (setIntegral_indicator hXt).symm
    _ = ∫ ω in E, P[{ω | X (n + 1) ω = t}.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω ∂P :=
      (setIntegral_condExp (ℱ.le n) hf_int hE).symm
    _ = ∫ ω in E, M (a n ω) (X n ω) t ∂P :=
      setIntegral_congr_ae hEm ((hcmc.condExp_next n t).mono fun ω hω _ ↦ hω)
    _ = ∫ _ω in E, M l₀ s₀ t ∂P :=
      setIntegral_congr_fun hEm fun ω hω ↦ by rw [(hEn ω hω).1, (hEn ω hω).2]
    _ = M l₀ s₀ t * P.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Conditional next-state factorization for a controlled Markov chain on a finite-history
cylinder event: `P.real (cmcHistoryEvent X a n w ∩ {ω | X (n + 1) ω = t}) =
M (w_n).2 (w_n).1 t * P.real (cmcHistoryEvent X a n w)`. -/
theorem cmc_measureReal_historyEvent_inter_next_state
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    (n : ℕ) (w : Fin (n + 1) → S × A) (t : S) :
    P.real (cmcHistoryEvent X a n w ∩ {ω | X (n + 1) ω = t}) =
      M (w ⟨n, Nat.lt_succ_self n⟩).2 (w ⟨n, Nat.lt_succ_self n⟩).1 t *
        P.real (cmcHistoryEvent X a n w) :=
  cmc_measureReal_inter_next_state_of_measurableSet hcmc n
    (Adapted.measurableSet_cmcHistoryEvent hcmc.adapted_state hcmc.adapted_action n w)
    (fun _ hω ↦ Prod.ext_iff.mp (eq_of_mem_cmcHistoryEvent hω)) t

/-- One-step cylinder factorization for a controlled Markov chain when the step-`(n + 1)` action
`a (n + 1)` is `ℱ n`-measurable (predictable at step `n + 1`). -/
theorem cmc_measureReal_historyEvent_succ
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    (n : ℕ) (w : Fin (n + 2) → S × A) (ha_pred : Measurable[ℱ n] (a (n + 1))) :
    P.real (cmcHistoryEvent X a (n + 1) w) =
      M (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).2
        (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).1
        (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1 *
        P.real (cmcHistoryEvent X a n (Fin.init w) ∩
          {ω | a (n + 1) ω = (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2}) := by
  rw [cmcHistoryEvent_succ]
  have hE : MeasurableSet[ℱ n]
      (cmcHistoryEvent X a n (Fin.init w) ∩
        {ω | a (n + 1) ω = (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2}) :=
    (Adapted.measurableSet_cmcHistoryEvent hcmc.adapted_state hcmc.adapted_action n
      (Fin.init w)).inter (ha_pred (measurableSet_singleton _))
  exact cmc_measureReal_inter_next_state_of_measurableSet hcmc n hE
    (fun _ hω ↦ Prod.ext_iff.mp (eq_of_mem_cmcHistoryEvent hω.1)) _

/-- Unconditional upper bound on one-step cylinder probability for any controlled Markov chain:
`P.real (cmcHistoryEvent X a (n + 1) w) ≤ M (w_n).2 (w_n).1 (w_{n+1}).1 *
P.real (cmcHistoryEvent X a n (Fin.init w))`. -/
theorem cmc_measureReal_historyEvent_succ_le
    (hcmc : IsControlledMarkovChain X a ℱ M P) [IsProbabilityMeasure P]
    (n : ℕ) (w : Fin (n + 2) → S × A) :
    P.real (cmcHistoryEvent X a (n + 1) w) ≤
      M (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).2
        (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).1
        (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1 *
        P.real (cmcHistoryEvent X a n (Fin.init w)) := by
  have hsub : cmcHistoryEvent X a (n + 1) w ⊆
      cmcHistoryEvent X a n (Fin.init w) ∩
        {ω | X (n + 1) ω = (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1} := by
    rw [cmcHistoryEvent_succ]; exact fun ω hω ↦ ⟨hω.1.1, hω.2⟩
  calc P.real (cmcHistoryEvent X a (n + 1) w)
      ≤ P.real (cmcHistoryEvent X a n (Fin.init w) ∩
          {ω | X (n + 1) ω = (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1}) := measureReal_mono hsub
    _ = M (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).2
          (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).1
          (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1 *
          P.real (cmcHistoryEvent X a n (Fin.init w)) :=
      cmc_measureReal_historyEvent_inter_next_state (hcmc := hcmc) n (Fin.init w) _

end

/-- Cylinder characterization of controlled Markov chains with respect to the natural filtration on
finite state and action spaces `S` and `A`. -/
theorem isControlledMarkovChain_natural_iff_cylinder {Ω S A : Type*}
    [MeasurableSpace Ω] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i))
    (M : A → S → S → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsControlledMarkovChain X a (cmcNaturalFiltration X a hX ha) M P ↔
      (∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t)) ∧
        ∀ (n : ℕ) (w : Fin (n + 1) → S × A) (t : S),
          P.real (cmcHistoryEvent X a n w ∩ {ω | X (n + 1) ω = t}) =
            M (w ⟨n, Nat.lt_succ_self n⟩).2 (w ⟨n, Nat.lt_succ_self n⟩).1 t *
              P.real (cmcHistoryEvent X a n w) := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let ℱ := cmcNaturalFiltration X a hX ha
  constructor
  · exact fun hcmc ↦ ⟨hcmc.stochastic, fun n w t ↦
      cmc_measureReal_historyEvent_inter_next_state (hcmc := hcmc) n w t⟩
  · rintro ⟨hM, hcyl⟩
    refine ⟨adapted_state_cmcNaturalFiltration X a hX ha,
      adapted_action_cmcNaturalFiltration X a hX ha, hM, fun n t ↦ ?_⟩
    let f : Ω → ℝ := Set.indicator {ω | X (n + 1) ω = t} (fun _ ↦ (1 : ℝ))
    let g : Ω → ℝ := fun ω ↦ M (a n ω) (X n ω) t
    have hXt : MeasurableSet {ω | X (n + 1) ω = t} := hX (n + 1) (measurableSet_singleton t)
    have hf_int : Integrable f P := by
      refine Integrable.of_bound (measurable_const.indicator hXt).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      change |Set.indicator {ω | X (n + 1) ω = t} (fun _ ↦ (1 : ℝ)) ω| ≤ 1
      rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hg_meas : Measurable[ℱ n] g :=
      (measurable_of_countable fun p : S × A ↦ M p.2 p.1 t).comp
        ((adapted_state_cmcNaturalFiltration X a hX ha n).prodMk
          (adapted_action_cmcNaturalFiltration X a hX ha n))
    have hg_bound : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
      have h0 : 0 ≤ M (a n ω) (X n ω) t := (hM (a n ω)).nonneg (X n ω) t
      have hrow : ∑ t' : S, M (a n ω) (X n ω) t' = 1 := (hM (a n ω)).row_sum (X n ω)
      change |M (a n ω) (X n ω) t| ≤ 1; rw [abs_of_nonneg h0]
      exact (Finset.single_le_sum (fun t' _ ↦ (hM (a n ω)).nonneg (X n ω) t')
        (Finset.mem_univ t)).trans_eq hrow
    have hg_int_all : Integrable g P :=
      Integrable.of_bound (hg_meas.mono (ℱ.le n) le_rfl).stronglyMeasurable.aestronglyMeasurable
        1 (Eventually.of_forall hg_bound)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hf_int
      (fun _ _ _ ↦ hg_int_all.integrableOn) (fun E hE _ ↦ ?_)
      hg_meas.stronglyMeasurable.aestronglyMeasurable).symm
    let Φ : Ω → (Fin (n + 1) → S × A) := fun ω i ↦ (X i ω, a i ω)
    have hE_comap : MeasurableSet[MeasurableSpace.comap Φ inferInstance] E :=
      (cmcNaturalFiltration_eq_comap_prefix X a hX ha n) ▸ hE
    obtain ⟨B, _, rfl⟩ := hE_comap
    let s : Finset (Fin (n + 1) → S × A) := B.toFinset
    have hpre_eq : Φ ⁻¹' B = ⋃ w ∈ s, cmcHistoryEvent X a n w := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_toFinset, s, mem_cmcHistoryEvent_iff]
      exact ⟨fun hω ↦ ⟨Φ ω, hω, fun _ ↦ rfl⟩, fun ⟨w, hwB, hωw⟩ ↦ (funext hωw : Φ ω = w) ▸ hwB⟩
    have h_meas_w : ∀ w ∈ s, MeasurableSet (cmcHistoryEvent X a n w) :=
      fun w _ ↦ measurableSet_cmcHistoryEvent X a hX ha n w
    have h_disj : Set.Pairwise (s : Set (Fin (n + 1) → S × A))
        (Disjoint on cmcHistoryEvent X a n) := by
      intro w₁ _ w₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
      intro ω hω₁ hω₂; exact hne (funext fun i ↦ (hω₁ i).symm.trans (hω₂ i))
    rw [hpre_eq, integral_biUnion_finset s h_meas_w h_disj (fun w _ ↦ hg_int_all.integrableOn),
      integral_biUnion_finset s h_meas_w h_disj (fun w _ ↦ hf_int.integrableOn)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have h_lhs : ∫ ω in cmcHistoryEvent X a n w, g ω ∂P =
        M (w ⟨n, Nat.lt_succ_self n⟩).2 (w ⟨n, Nat.lt_succ_self n⟩).1 t *
          P.real (cmcHistoryEvent X a n w) := by
      have hcongr : ∫ ω in cmcHistoryEvent X a n w, g ω ∂P =
          ∫ _ω in cmcHistoryEvent X a n w,
            M (w ⟨n, Nat.lt_succ_self n⟩).2 (w ⟨n, Nat.lt_succ_self n⟩).1 t ∂P :=
        setIntegral_congr_fun (h_meas_w w hw) fun ω hω ↦ by
          have hX_eq : X n ω = (w ⟨n, Nat.lt_succ_self n⟩).1 :=
            congrArg Prod.fst (eq_of_mem_cmcHistoryEvent hω)
          have ha_eq : a n ω = (w ⟨n, Nat.lt_succ_self n⟩).2 :=
            congrArg Prod.snd (eq_of_mem_cmcHistoryEvent hω)
          change M (a n ω) (X n ω) t = _; rw [hX_eq, ha_eq]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    have h_rhs : ∫ ω in cmcHistoryEvent X a n w, f ω ∂P =
        P.real (cmcHistoryEvent X a n w ∩ {ω | X (n + 1) ω = t}) := by
      rw [setIntegral_indicator hXt, setIntegral_one_eq_measureReal]
    rw [h_lhs, h_rhs, hcyl n w t]

end ConditionalProbabilities

end CylinderEvents

section PolicyTrajectoryMeasure

variable {S A : Type*}
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- One-step transition `PMF (S × A)` given history prefix `x : Finset.Iic n → S × A`, action
kernel `π`, and transition matrix family `M`. -/
noncomputable def cmcStepPMF (π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (n : ℕ) (x : (Finset.Iic n → S × A)) : PMF (S × A) :=
  let : Fintype A := Fintype.ofFinite A
  let h : Fin (n + 1) → S × A := fun i ↦ x ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩
  let s₀ : S := (h ⟨n, Nat.lt_succ_self n⟩).1; let l₀ : A := (h ⟨n, Nat.lt_succ_self n⟩).2
  PMF.ofFintype (fun p : S × A ↦ ENNReal.ofReal (M l₀ s₀ p.1) * π n h p.1 p.2) (by
    rw [Fintype.sum_prod_type]
    have h_inner : ∀ s' : S,
        (∑ l' : A, ENNReal.ofReal (M l₀ s₀ s') * π n h s' l') = ENNReal.ofReal (M l₀ s₀ s') :=
      fun s' ↦ by
        rw [← Finset.mul_sum]
        have hsum1 : ∑ l' : A, π n h s' l' = 1 := by simpa using (π n h s').tsum_coe
        rw [hsum1, mul_one]
    have h_nonneg : ∀ s' ∈ Finset.univ, 0 ≤ M l₀ s₀ s' := fun s' _ ↦ (hM l₀).nonneg s₀ s'
    have hrow : ∑ s' : S, M l₀ s₀ s' = 1 := (hM l₀).row_sum s₀
    simp_rw [h_inner]; rw [← ENNReal.ofReal_sum_of_nonneg h_nonneg, hrow, ENNReal.ofReal_one])

/-- One-step Markov transition kernel `Kernel (Finset.Iic n → S × A) (S × A)` for Ionescu–Tulcea
trajectory construction. -/
noncomputable def cmcStepKernel (π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (n : ℕ) : Kernel (Finset.Iic n → S × A) (S × A) := Kernel.ofPMF (cmcStepPMF π M hM n)

instance instIsMarkovKernel_cmcStepKernel (π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (n : ℕ) : IsMarkovKernel (cmcStepKernel π M hM n) := by rw [cmcStepKernel]; infer_instance

/-- Canonical Ionescu–Tulcea trajectory measure on `ℕ → S × A` induced by an initial state-action
distribution `μ₀ : PMF (S × A)`, history-dependent randomized action kernels
`π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A`, and transition matrices `M : A → S → S → ℝ`. -/
noncomputable def cmcPolicyTrajMeasure
    (μ₀ : PMF (S × A)) (π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t)) :
    Measure (ℕ → S × A) := Kernel.trajMeasure μ₀.toMeasure (cmcStepKernel π M hM)

/-- Definitional formula for `cmcPolicyTrajMeasure`. -/
lemma cmcPolicyTrajMeasure_def (μ₀ : PMF (S × A)) (π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t)) :
    cmcPolicyTrajMeasure μ₀ π M hM = Kernel.trajMeasure μ₀.toMeasure (cmcStepKernel π M hM) := rfl

/-- `cmcPolicyTrajMeasure μ₀ π M hM` is a probability measure on `ℕ → S × A`. -/
instance instIsProbabilityMeasure_cmcPolicyTrajMeasure
    (μ₀ : PMF (S × A)) (π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t)) :
    IsProbabilityMeasure (cmcPolicyTrajMeasure μ₀ π M hM) := by
  rw [cmcPolicyTrajMeasure_def]; infer_instance

/-- Time-0 cylinder mass identity for `cmcPolicyTrajMeasure`: the probability of
`cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) 0 w` equals `(μ₀ (w 0)).toReal`. -/
theorem cmcPolicyTrajMeasure_measureReal_historyEvent_zero
    (μ₀ : PMF (S × A)) (π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (w : Fin 1 → S × A) :
    (cmcPolicyTrajMeasure μ₀ π M hM).real
        (cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) 0 w) = (μ₀ (w 0)).toReal := by
  let P := cmcPolicyTrajMeasure μ₀ π M hM
  let e := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S × A)).symm; let u₀ := e (w 0)
  have h_pre : cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) 0 w =
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ S × A) 0) ⁻¹'
        ({u₀} : Set (Finset.Iic 0 → S × A)) := by
    refine Set.ext fun ω : ℕ → S × A ↦ ?_
    simp only [cmcHistoryEvent_zero, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      funext_iff, Preorder.frestrictLe_apply, u₀, e, MeasurableEquiv.piUnique_symm_apply]
    exact ⟨fun hω i ↦ by
      have hi : i = ⟨0, Finset.mem_Iic.2 le_rfl⟩ :=
        Subtype.ext (Nat.le_zero.mp (Finset.mem_Iic.1 i.2))
      subst hi; exact hω, fun hω ↦ hω ⟨0, Finset.mem_Iic.2 le_rfl⟩⟩
  have h_map0 : P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ S × A) 0) = μ₀.toMeasure.map e := by
    dsimp only [P]; rw [cmcPolicyTrajMeasure_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have h_meas : P (cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) 0 w) = μ₀ (w 0) := by
    rw [h_pre, ← Measure.map_apply (Preorder.measurable_frestrictLe 0) (measurableSet_singleton u₀),
      h_map0, Measure.map_apply e.measurable (measurableSet_singleton u₀),
      (by ext p; simp [u₀, e.injective.eq_iff] :
        e ⁻¹' ({u₀} : Set (Finset.Iic 0 → S × A)) = {w 0}),
      μ₀.toMeasure_apply_singleton (w 0) (measurableSet_singleton (w 0))]
  rw [Measure.real, h_meas]

/-- Exact one-step finite-history mass identity for `cmcPolicyTrajMeasure`. -/
theorem cmcPolicyTrajMeasure_measureReal_historyEvent_succ
    (μ₀ : PMF (S × A)) (π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (n : ℕ) (w : Fin (n + 2) → S × A) :
    (cmcPolicyTrajMeasure μ₀ π M hM).real
        (cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) (n + 1) w) =
      (π n (Fin.init w) (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1
        (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2).toReal *
        M (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).2
          (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).1
          (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1 *
        (cmcPolicyTrajMeasure μ₀ π M hM).real
          (cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) n (Fin.init w)) := by
  let : Fintype A := Fintype.ofFinite A
  let P := cmcPolicyTrajMeasure μ₀ π M hM; let κ := cmcStepKernel π M hM
  let u : Finset.Iic n → S × A := fun i ↦ Fin.init w ⟨i.1, Nat.lt_succ_iff.2 (Finset.mem_Iic.1 i.2)⟩
  let v : S × A := w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  have h_pre_init : cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) n (Fin.init w) =
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ S × A) n) ⁻¹'
        ({u} : Set (Finset.Iic n → S × A)) := by
    refine Set.ext fun ω : ℕ → S × A ↦ ?_
    simp only [mem_cmcHistoryEvent_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Preorder.frestrictLe_apply, u]
    exact ⟨fun hω i ↦ hω ⟨i.1, Nat.lt_succ_iff.2 (Finset.mem_Iic.1 i.2)⟩,
      fun hω i ↦ hω ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩⟩
  have h_pre_succ :
      cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) (n + 1) w =
        (fun ω : ℕ → S × A ↦ (Preorder.frestrictLe (π := fun _ : ℕ ↦ S × A) n ω, ω (n + 1))) ⁻¹'
          ({(u, v)} : Set ((Finset.Iic n → S × A) × (S × A))) := by
    refine Set.ext fun ω : ℕ → S × A ↦ ?_
    rw [mem_cmcHistoryEvent_iff, Fin.forall_fin_succ']
    simp only [Fin.init_def, Fin.val_castSucc, Fin.val_last, Set.mem_preimage,
      Set.mem_singleton_iff, Prod.ext_iff, funext_iff, Preorder.frestrictLe_apply, u, v]
    exact ⟨fun ⟨h_init, h_last⟩ ↦ ⟨fun i ↦ h_init ⟨i.1, Nat.lt_succ_iff.2 (Finset.mem_Iic.1 i.2)⟩,
      h_last⟩, fun ⟨h_init, h_last⟩ ↦
      ⟨fun i ↦ h_init ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩, h_last⟩⟩
  have h_map_prod : (P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ S × A) n) ⊗ₘ κ n) =
      P.map (fun ω : ℕ → S × A ↦
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ S × A) n ω, ω (n + 1))) := by
    dsimp only [P]; rw [cmcPolicyTrajMeasure_def]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have h_meas_succ :
      P (cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) (n + 1) w) =
        κ n u {v} * P (cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) n (Fin.init w)) := by
    rw [h_pre_succ, ← Measure.map_apply
      ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
      (measurableSet_singleton (u, v)), ← h_map_prod, ← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton u) (measurableSet_singleton v),
      lintegral_singleton,
      Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton u),
      ← h_pre_init]
  have hκ_val : κ n u {v} =
      ENNReal.ofReal (M (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).2
        (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).1 v.1) * π n (Fin.init w) v.1 v.2 := by
    have hu_eq : (fun i : Fin (n + 1) ↦ u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) =
        Fin.init w := by funext i; rfl
    dsimp only [κ]
    rw [cmcStepKernel, Kernel.ofPMF_apply_singleton, cmcStepPMF, PMF.ofFintype_apply]
    simp only [hu_eq, Fin.init_def]; rfl
  have hM_nonneg : 0 ≤ M (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).2
      (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).1 v.1 := (hM _).nonneg _ _
  rw [Measure.real, h_meas_succ, hκ_val, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hM_nonneg]
  change (M (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).2
      (w ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).1 v.1 * (π n (Fin.init w) v.1 v.2).toReal) *
      P.real (cmcHistoryEvent (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) n (Fin.init w)) = _
  ring

/-- The canonical coordinate process `(X_n(ω) = (ω n).1, a_n(ω) = (ω n).2)` under
`cmcPolicyTrajMeasure μ₀ π M hM` is a controlled Markov chain with respect to its natural
filtration. -/
theorem isControlledMarkovChain_cmcPolicyTrajMeasure
    (μ₀ : PMF (S × A)) (π : (n : ℕ) → (Fin (n + 1) → S × A) → S → PMF A)
    (M : A → S → S → ℝ) (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t)) :
    IsControlledMarkovChain
      (fun n (ω : ℕ → S × A) ↦ (ω n).1) (fun n (ω : ℕ → S × A) ↦ (ω n).2)
      (cmcNaturalFiltration
        (fun n (ω : ℕ → S × A) ↦ (ω n).1) (fun n (ω : ℕ → S × A) ↦ (ω n).2)
        (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
        (fun n ↦ measurable_snd.comp (measurable_pi_apply n)))
      M (cmcPolicyTrajMeasure μ₀ π M hM) := by
  let : Fintype A := Fintype.ofFinite A
  let X : ℕ → (ℕ → S × A) → S := fun n ω ↦ (ω n).1
  let a : ℕ → (ℕ → S × A) → A := fun n ω ↦ (ω n).2
  have hX : ∀ n, Measurable (X n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have ha : ∀ n, Measurable (a n) := fun n ↦ measurable_snd.comp (measurable_pi_apply n)
  let P := cmcPolicyTrajMeasure μ₀ π M hM
  rw [isControlledMarkovChain_natural_iff_cylinder X a hX ha M P]
  refine ⟨hM, fun n w t ↦ ?_⟩
  have hunion : cmcHistoryEvent X a n w ∩ {ω | X (n + 1) ω = t} =
      ⋃ l' : A, cmcHistoryEvent X a (n + 1) (Fin.snoc w (t, l')) := by
    ext ω; simp only [cmcHistoryEvent_snoc, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨a (n + 1) ω, h1, h2, rfl⟩, fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  have h_meas_l : ∀ l' : A, MeasurableSet (cmcHistoryEvent X a (n + 1) (Fin.snoc w (t, l'))) :=
    fun l' ↦ measurableSet_cmcHistoryEvent X a hX ha (n + 1) (Fin.snoc w (t, l'))
  have h_disj : Pairwise (Disjoint on fun l' : A ↦
      cmcHistoryEvent X a (n + 1) (Fin.snoc w (t, l'))) := by
    intro l₁ l₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro ω hω₁ hω₂
    have h1 : (ω (n + 1)).2 = l₁ := by
      simpa [a, Fin.snoc] using congrArg Prod.snd (hω₁ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    have h2 : (ω (n + 1)).2 = l₂ := by
      simpa [a, Fin.snoc] using congrArg Prod.snd (hω₂ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    exact hne (h1.symm.trans h2)
  have h_real_sum : P.real (⋃ l' : A, cmcHistoryEvent X a (n + 1) (Fin.snoc w (t, l'))) =
      ∑ l' : A, P.real (cmcHistoryEvent X a (n + 1) (Fin.snoc w (t, l'))) := by
    simp_rw [← setIntegral_one_eq_measureReal]
    exact integral_iUnion_fintype h_meas_l h_disj (fun l' ↦ (integrable_const (1 : ℝ)).integrableOn)
  rw [hunion, h_real_sum]
  have hterm : ∀ l' : A, P.real (cmcHistoryEvent X a (n + 1) (Fin.snoc w (t, l'))) =
      (π n w t l').toReal * (M (w ⟨n, Nat.lt_succ_self n⟩).2 (w ⟨n, Nat.lt_succ_self n⟩).1 t *
        P.real (cmcHistoryEvent X a n w)) := by
    intro l'; let w' : Fin (n + 2) → S × A := Fin.snoc w (t, l')
    have hstep := cmcPolicyTrajMeasure_measureReal_historyEvent_succ μ₀ π M hM n w'
    have h_init : Fin.init w' = w := by
      funext i; simp only [w', Fin.init_def, Fin.snoc, Fin.val_castSucc, i.isLt, dite_true,
        cast_eq, Fin.castLT_castSucc]
    have h_last : w' ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = (t, l') := by simp [w', Fin.snoc]
    have h_prev : w' ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ =
        w ⟨n, Nat.lt_succ_self n⟩ := by simp [w', Fin.snoc]
    rw [h_init, h_last, h_prev, mul_assoc] at hstep; exact hstep
  simp_rw [hterm, ← Finset.sum_mul]
  have h_enn : ∑ l' : A, π n w t l' = 1 := by simpa using (π n w t).tsum_coe
  rw [← ENNReal.toReal_sum (fun l' _ ↦ (π n w t).apply_ne_top l'), h_enn, ENNReal.toReal_one,
    one_mul]

private noncomputable def cmcFinTwoFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 × Fin 2)) :=
  cmcNaturalFiltration
    (fun n (ω : ℕ → Fin 2 × Fin 2) ↦ (ω n).1) (fun n (ω : ℕ → Fin 2 × Fin 2) ↦ (ω n).2)
    (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
    (fun n ↦ measurable_snd.comp (measurable_pi_apply n))

/-- Concrete `[Nontrivial]` non-vacuity witness for `IsControlledMarkovChain` on `Fin 2 × Fin 2`
with strictly action-dependent transition kernels and positive initial cylinder probability. -/
theorem exists_nontrivial_isControlledMarkovChain :
    Nontrivial (Fin 2) ∧
      ∃ (X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2) (a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2)
        (ℱ : Filtration ℕ inferInstance) (M : Fin 2 → Fin 2 → Fin 2 → ℝ)
        (P : Measure (ℕ → Fin 2 × Fin 2)),
        IsProbabilityMeasure P ∧ IsControlledMarkovChain X a ℱ M P ∧
          M 0 0 1 ≠ M 1 0 1 ∧ 0 < P.real (cmcHistoryEvent X a 0 (fun _ ↦ (0, 0))) := by
  let M : Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun l s t ↦ if l = 0 then (if t ≠ s then 3 / 4 else 1 / 4) else (if t = s then 3 / 4 else 1 / 4)
  have hM : ∀ l : Fin 2, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t) := fun l ↦
    (isStochasticMatrix_iff _).2
      ⟨fun s t ↦ by fin_cases l <;> fin_cases s <;> fin_cases t <;> norm_num [M],
       fun s ↦ by fin_cases l <;> fin_cases s <;> norm_num [M, Fin.sum_univ_two]⟩
  let μ₀ : PMF (Fin 2 × Fin 2) := PMF.ofFintype (fun _ ↦ ((4 : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, ← two_mul, ← two_mul,
      ← mul_assoc]
    norm_num; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let P := cmcPolicyTrajMeasure μ₀ (fun _ _ s ↦ PMF.pure s) M hM
  refine ⟨inferInstance, (fun n ω ↦ (ω n).1), (fun n ω ↦ (ω n).2), cmcFinTwoFiltration, M, P,
    inferInstance, isControlledMarkovChain_cmcPolicyTrajMeasure μ₀ _ M hM, by norm_num [M], ?_⟩
  rw [cmcPolicyTrajMeasure_measureReal_historyEvent_zero]; norm_num [μ₀]

/-- Non-tautology witness: the identically zero transition array on `Fin 2 × Fin 2` does not
define a controlled Markov chain. -/
theorem exists_not_isControlledMarkovChain :
    Nontrivial (Fin 2) ∧
      ∃ (X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2) (a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2)
        (ℱ : Filtration ℕ inferInstance) (M : Fin 2 → Fin 2 → Fin 2 → ℝ)
        (P : Measure (ℕ → Fin 2 × Fin 2)),
        IsProbabilityMeasure P ∧ ¬ IsControlledMarkovChain X a ℱ M P :=
  ⟨inferInstance, (fun n ω ↦ (ω n).1), (fun n ω ↦ (ω n).2), cmcFinTwoFiltration,
    (fun _ _ _ ↦ 0), Measure.dirac (fun _ ↦ ((0 : Fin 2), (0 : Fin 2))), inferInstance,
    fun hcmc ↦ by have hsum := hcmc.sum_eq_one 0 0; norm_num at hsum⟩

/-- Sharpness witness showing that the predictability hypothesis `Measurable[ℱ n] (a (n + 1))` in
`cmc_measureReal_historyEvent_succ` is necessary: when `a 1 = X 1` is chosen by a state-feedback
policy on `Fin 2 × Fin 2` under uniform transitions `M l s t = 1 / 2`, the unconditioned product
identity fails (`0 ≠ 1 / 4`). -/
theorem exists_cmc_measureReal_historyEvent_succ_ne :
    Nontrivial (Fin 2) ∧
      ∃ (X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2) (a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2)
        (ℱ : Filtration ℕ inferInstance) (M : Fin 2 → Fin 2 → Fin 2 → ℝ)
        (P : Measure (ℕ → Fin 2 × Fin 2)) (w : Fin 2 → Fin 2 × Fin 2),
        IsProbabilityMeasure P ∧ IsControlledMarkovChain X a ℱ M P ∧
          P.real (cmcHistoryEvent X a 1 w) ≠
            M (w ⟨0, Nat.lt_succ_of_lt (Nat.lt_succ_self 0)⟩).2
              (w ⟨0, Nat.lt_succ_of_lt (Nat.lt_succ_self 0)⟩).1
              (w ⟨1, Nat.lt_succ_self 1⟩).1 *
              P.real (cmcHistoryEvent X a 0 (Fin.init w) ∩
                {ω | a 1 ω = (w ⟨1, Nat.lt_succ_self 1⟩).2}) := by
  let M : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2
  have hM : ∀ l : Fin 2, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t) := fun l ↦
    (isStochasticMatrix_iff _).2
      ⟨fun _ _ ↦ by norm_num [M], fun _ ↦ by norm_num [M, Fin.sum_univ_two]⟩
  let μ₀ : PMF (Fin 2 × Fin 2) := PMF.pure ((0 : Fin 2), (0 : Fin 2))
  let P := cmcPolicyTrajMeasure μ₀ (fun _ _ s ↦ PMF.pure s) M hM
  let X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).1
  let a : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).2
  let w : Fin 2 → Fin 2 × Fin 2 := ![(0, 0), (0, 1)]
  have hX : ∀ n, Measurable (X n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have ha : ∀ n, Measurable (a n) := fun n ↦ measurable_snd.comp (measurable_pi_apply n)
  have hlhs : P.real (cmcHistoryEvent X a 1 w) = 0 := by
    have hstep := cmcPolicyTrajMeasure_measureReal_historyEvent_succ μ₀
      (fun _ _ s ↦ PMF.pure s) M hM 0 w
    have hw1 : w ⟨1, Nat.lt_succ_self 1⟩ = (0, 1) := rfl
    have hpmf : ((PMF.pure (0 : Fin 2) : PMF (Fin 2)) 1).toReal = 0 := by simp
    rw [hw1, hpmf, zero_mul, zero_mul] at hstep; exact hstep
  have hunion : cmcHistoryEvent X a 0 (Fin.init w) ∩ {ω | a 1 ω = 1} =
      cmcHistoryEvent X a 1 ![(0, 0), (0, 1)] ∪ cmcHistoryEvent X a 1 ![(0, 0), (1, 1)] := by
    ext ω; simp only [mem_cmcHistoryEvent_iff, Fin.init_def, Fin.isValue, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_union, Prod.ext_iff, X, a, w]
    rcases (by omega : (ω 1).1 = 0 ∨ (ω 1).1 = 1) with hX1 | hX1 <;> simp [hX1]
  have h_disj : Disjoint (cmcHistoryEvent X a 1 ![(0, 0), (0, 1)])
      (cmcHistoryEvent X a 1 ![(0, 0), (1, 1)]) := by
    rw [Set.disjoint_left]; intro ω h1 h2
    exact absurd ((by simpa [X] using congrArg Prod.fst (h1 1) : (ω 1).1 = 0).symm.trans
      (by simpa [X] using congrArg Prod.fst (h2 1) : (ω 1).1 = 1)) (by decide)
  have h_rhs_inter :
      P.real (cmcHistoryEvent X a 0 (Fin.init w) ∩
        {ω | a 1 ω = (w ⟨1, Nat.lt_succ_self 1⟩).2}) = 1 / 2 := by
    let w11 : Fin 2 → Fin 2 × Fin 2 := ![(0, 0), (1, 1)]
    have hw12 : (w ⟨1, Nat.lt_succ_self 1⟩).2 = 1 := rfl
    rw [hw12, hunion, measureReal_union h_disj (measurableSet_cmcHistoryEvent X a hX ha 1 w11)]
    have h11 : P.real (cmcHistoryEvent X a 1 w11) = 1 / 2 := by
      have hstep := cmcPolicyTrajMeasure_measureReal_historyEvent_succ μ₀
        (fun _ _ s ↦ PMF.pure s) M hM 0 w11
      have hinit : Fin.init w11 = (fun _ : Fin 1 ↦ ((0 : Fin 2), (0 : Fin 2))) :=
        funext fun i ↦ by fin_cases i; rfl
      have h0 : P.real (cmcHistoryEvent X a 0 (Fin.init w11)) = 1 := by
        rw [hinit, cmcPolicyTrajMeasure_measureReal_historyEvent_zero]; simp [μ₀]
      have hw1' : w11 ⟨1, Nat.lt_succ_self 1⟩ = (1, 1) := rfl
      have hpmf1 : ((PMF.pure (1 : Fin 2) : PMF (Fin 2)) 1).toReal = 1 := by simp
      rw [hw1', hpmf1, h0, one_mul, mul_one] at hstep; exact hstep
    linarith
  refine ⟨inferInstance, X, a, cmcFinTwoFiltration, M, P, w, inferInstance,
    isControlledMarkovChain_cmcPolicyTrajMeasure μ₀ _ M hM, ?_⟩
  rw [hlhs, h_rhs_inter]; norm_num [M]

end PolicyTrajectoryMeasure

end ProbabilityTheory
