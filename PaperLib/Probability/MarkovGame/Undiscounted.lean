module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Probability.MarkovGame.Trajectory

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Undiscounted Single-Controller Stochastic Games and Markov Flow Duality

This module proves existence and initial-state independence of the undiscounted ($\liminf$)
value for single-controller two-player zero-sum stochastic games whose state space $J$ tracks
Player 2's previous action ($s_{t + 1} = j_t$), identifying it with the variational minimax over
Markov circulation flows (`flowMinimaxValue`) and characterizing the minimax value against static
Player 2 strategies (`staticMinimaxValue`):

1. **Flow and static minimax objectives**:
   `flowObjective`, `flowMinimaxValue`, `staticObjective`, `staticMinimaxValue`, continuity and
   attainment on compact domains (`exists_isMarkovFlow_eq_flowMinimaxValue`,
   `exists_isProbDist_eq_staticMinimaxValue`), `flowMinimaxValue_le_staticMinimaxValue`, and the
   Bellman–Ford potential lower-bound certificate `le_flowMinimaxValue_of_potential`.
2. **Stationary optimal strategies and minimax equalities**:
   Sion saddle-point duality between Markov circulation flows and stationary Player 1 policies,
   yielding exact initial-state-independent stationary optimal strategies against arbitrary
   history-dependent behavioral strategies (`exists_stationary_optimal_singleController`),
   equality of stationary and behavioral maximin/minimax values with `flowMinimaxValue`, and
   exact identification of the static minimax value
   (`sSup_singleControllerPayoff_staticToBehavioral_eq`, `singleController_static_minimax_eq`).
3. **Non-vacuity and separation witnesses**:
   a binary-state game where stationary strategies strictly outperform static strategies, and a
   repeated Matching Pennies `flowMinimaxValue` computation.

## Main declarations

* `ProbabilityTheory.flowObjective`, `ProbabilityTheory.flowMinimaxValue`,
  `ProbabilityTheory.staticObjective`, `ProbabilityTheory.staticMinimaxValue`.
* `ProbabilityTheory.exists_isMarkovFlow_eq_flowMinimaxValue`,
  `ProbabilityTheory.flowMinimaxValue_le`,
  `ProbabilityTheory.exists_isProbDist_eq_staticMinimaxValue`,
  `ProbabilityTheory.staticMinimaxValue_le`,
  `ProbabilityTheory.flowMinimaxValue_le_staticMinimaxValue`,
  `ProbabilityTheory.le_flowMinimaxValue_of_potential`.
* `ProbabilityTheory.exists_stationary_optimal_singleController`,
  `ProbabilityTheory.exists_stationary_saddle_potential`,
  `ProbabilityTheory.singleController_stationary_minimax_eq`,
  `ProbabilityTheory.singleController_stationary_maximin_eq`,
  `ProbabilityTheory.singleController_behavioral_minimax_eq`,
  `ProbabilityTheory.singleController_behavioral_maximin_eq`,
  `ProbabilityTheory.sSup_singleControllerPayoff_staticToBehavioral_eq`,
  `ProbabilityTheory.singleController_static_minimax_eq`.
* `ProbabilityTheory.exists_nontrivial_stationary_lt_static_singleController`,
  `ProbabilityTheory.exists_nontrivial_flowMinimaxValue_witness`.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Markov-Flow and Static Minimax Objectives and Potential Duality -/

section MarkovFlowMinimax

open Filter Finset MeasureTheory Preorder TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-- Row-wise supremum circulation objective
$F_r(\rho) = \sum_{k \in J} \max_{i \in I} \sum_{j \in J} \rho(k, j)\,r(k, i, j)$. -/
noncomputable def flowObjective {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) (ρ : J × J → ℝ) : ℝ :=
  ∑ k : J, Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ j : J, ρ (k, j) * r k i j

/-- Unfolding formula for `ProbabilityTheory.flowObjective`. -/
lemma flowObjective_def {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) (ρ : J × J → ℝ) :
    flowObjective r ρ =
      ∑ k : J, Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ j : J, ρ (k, j) * r k i j :=
  rfl

/-- Variational minimax value over Markov circulation flows:
$\inf_{\rho \in \mathcal{F}(J)} F_r(\rho)$. -/
noncomputable def flowMinimaxValue {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) : ℝ :=
  sInf (flowObjective r '' {ρ : J × J → ℝ | IsMarkovFlow ρ})

/-- Unfolding formula for `ProbabilityTheory.flowMinimaxValue`. -/
lemma flowMinimaxValue_def {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) :
    flowMinimaxValue r = sInf (flowObjective r '' {ρ : J × J → ℝ | IsMarkovFlow ρ}) :=
  rfl

/-- Static best-response objective of Player 2 playing `y : J → ℝ` repeatedly:
$\sum_{k \in J} y_k \max_{i \in I} \sum_{j \in J} y_j\,r(k, i, j)$. -/
noncomputable def staticObjective {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) (y : J → ℝ) : ℝ :=
  ∑ k : J, y k * Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ j : J, y j * r k i j

/-- Unfolding formula for `ProbabilityTheory.staticObjective`. -/
lemma staticObjective_def {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) (y : J → ℝ) :
    staticObjective r y =
      ∑ k : J, y k * Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ j : J, y j * r k i j :=
  rfl

/-- Static minimax value $\inf_{y \in \Delta(J)} \mathrm{staticObjective}(r, y)$. -/
noncomputable def staticMinimaxValue {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) : ℝ :=
  sInf (staticObjective r '' {y : J → ℝ | IsProbDist y})

/-- Unfolding formula for `ProbabilityTheory.staticMinimaxValue`. -/
lemma staticMinimaxValue_def {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) :
    staticMinimaxValue r = sInf (staticObjective r '' {y : J → ℝ | IsProbDist y}) :=
  rfl

/-- Evaluation of `flowObjective` on the zero payoff function. -/
@[simp]
lemma flowObjective_zero {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (ρ : J × J → ℝ) : flowObjective (fun (_ : J) (_ : I) (_ : J) ↦ (0 : ℝ)) ρ = 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hrow : Finset.univ.sup' Finset.univ_nonempty (fun _ : I ↦ (0 : ℝ)) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : I ↦ (0 : ℝ)) (Finset.mem_univ i₀))
  simp [flowObjective_def, hrow]

/-- Evaluation of `staticObjective` on the zero payoff function. -/
@[simp]
lemma staticObjective_zero {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (y : J → ℝ) : staticObjective (fun (_ : J) (_ : I) (_ : J) ↦ (0 : ℝ)) y = 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hrow : Finset.univ.sup' Finset.univ_nonempty (fun _ : I ↦ (0 : ℝ)) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : I ↦ (0 : ℝ)) (Finset.mem_univ i₀))
  simp [staticObjective_def, hrow]

/-- Evaluation of `flowObjective` on a state-and-action-independent payoff at any Markov flow. -/
lemma flowObjective_const {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ) (c : ℝ) :
    flowObjective (fun (_ : J) (_ : I) (_ : J) ↦ c) ρ = c := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hrow (k : J) : Finset.univ.sup' Finset.univ_nonempty (fun _ : I ↦ ∑ j : J, ρ (k, j) * c) =
      (∑ j : J, ρ (k, j)) * c := by
    simp only [← Finset.sum_mul]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : I ↦ (∑ j : J, ρ (k, j)) * c) (Finset.mem_univ i₀))
  rw [flowObjective_def]
  simp_rw [hrow, ← Finset.sum_mul, ← Fintype.sum_prod_type, hρ.sum_eq_one, one_mul]

/-- Evaluation of `staticObjective` on a constant payoff at any probability distribution. -/
lemma staticObjective_const {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    {y : J → ℝ} (hy : IsProbDist y) (c : ℝ) :
    staticObjective (fun (_ : J) (_ : I) (_ : J) ↦ c) y = c := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hrow : Finset.univ.sup' Finset.univ_nonempty (fun _ : I ↦ ∑ j : J, y j * c) = c := by
    simp only [← Finset.sum_mul, hy.sum_eq_one, one_mul]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : I ↦ c) (Finset.mem_univ i₀))
  rw [staticObjective_def]
  simp_rw [hrow, ← Finset.sum_mul, hy.sum_eq_one, one_mul]

/-- Continuity of `flowObjective r`. -/
@[continuity, fun_prop]
theorem continuous_flowObjective {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) : Continuous (flowObjective r) := by
  change Continuous fun ρ : J × J → ℝ ↦
    ∑ k : J, Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ j : J, ρ (k, j) * r k i j
  have hterm (k : J) : Continuous fun ρ : J × J → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ j : J, ρ (k, j) * r k i j :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop
  fun_prop

/-- Continuity of `staticObjective r`. -/
@[continuity, fun_prop]
theorem continuous_staticObjective {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) : Continuous (staticObjective r) := by
  change Continuous fun y : J → ℝ ↦
    ∑ k : J, y k * Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ j : J, y j * r k i j
  have hterm (k : J) : Continuous fun y : J → ℝ ↦
      y k * Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ j : J, y j * r k i j :=
    (continuous_apply k).mul
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop)
  fun_prop

/-- Attainment of `flowMinimaxValue r` at some Markov circulation flow `ρ`. -/
theorem exists_isMarkovFlow_eq_flowMinimaxValue {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (r : J → I → J → ℝ) :
    ∃ ρ : J × J → ℝ, IsMarkovFlow ρ ∧ flowObjective r ρ = flowMinimaxValue r := by
  have hne : (flowObjective r '' {ρ : J × J → ℝ | IsMarkovFlow ρ}).Nonempty :=
    (nonempty_markovFlowSet).image _
  have hcpt : IsCompact (flowObjective r '' {ρ : J × J → ℝ | IsMarkovFlow ρ}) :=
    (isCompact_markovFlowSet).image (continuous_flowObjective r)
  obtain ⟨v, hv_least⟩ := hcpt.exists_isLeast hne
  obtain ⟨ρ, hρ, rfl⟩ := hv_least.1
  exact ⟨ρ, hρ, (hv_least.csInf_eq).symm⟩

/-- Every Markov circulation flow provides an upper bound on `flowMinimaxValue r`. -/
theorem flowMinimaxValue_le {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) {ρ : J × J → ℝ} (hρ : IsMarkovFlow ρ) :
    flowMinimaxValue r ≤ flowObjective r ρ := by
  refine csInf_le ?_ ⟨ρ, hρ, rfl⟩
  exact ((isCompact_markovFlowSet).image (continuous_flowObjective r)).bddBelow

private lemma isCompact_probDistSet {X : Type*} [Fintype X] :
    IsCompact {p : X → ℝ | IsProbDist p} := by
  have hbox : IsCompact (Set.univ.pi fun _ : X ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {p : X → ℝ | IsProbDist p} ⊆ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 :=
    fun p hp x _ ↦ ⟨hp.nonneg x, hp.le_one x⟩
  have hclosed : IsClosed {p : X → ℝ | IsProbDist p} := by
    have heq : {p : X → ℝ | IsProbDist p} =
        (⋂ x : X, {p | 0 ≤ p x}) ∩ {p | ∑ x, p x = 1} := by
      ext p; simp [isProbDist_iff]
    rw [heq]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

private lemma convex_probDistSet {X : Type*} [Fintype X] :
    Convex ℝ {p : X → ℝ | IsProbDist p} := by
  rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isProbDist_iff] at hp₁ hp₂ ⊢
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp₁.1 x)) (mul_nonneg hb (hp₂.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp₁.2, hp₂.2, mul_one, hab]

private lemma nonempty_probDistSet {X : Type*} [Fintype X] [Nonempty X] :
    {p : X → ℝ | IsProbDist p}.Nonempty := by
  classical obtain ⟨x₀⟩ := ‹Nonempty X›; exact ⟨_, isProbDist_ite_eq x₀⟩

/-- Attainment of `staticMinimaxValue r` at some probability distribution `y : J → ℝ`. -/
theorem exists_isProbDist_eq_staticMinimaxValue {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (r : J → I → J → ℝ) :
    ∃ y : J → ℝ, IsProbDist y ∧ staticObjective r y = staticMinimaxValue r := by
  have hne : (staticObjective r '' {y : J → ℝ | IsProbDist y}).Nonempty :=
    (nonempty_probDistSet).image _
  have hcpt : IsCompact (staticObjective r '' {y : J → ℝ | IsProbDist y}) :=
    (isCompact_probDistSet).image (continuous_staticObjective r)
  obtain ⟨v, hv_least⟩ := hcpt.exists_isLeast hne
  obtain ⟨y, hy, rfl⟩ := hv_least.1
  exact ⟨y, hy, (hv_least.csInf_eq).symm⟩

/-- Every probability distribution `y` provides an upper bound on `staticMinimaxValue r`. -/
theorem staticMinimaxValue_le {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (r : J → I → J → ℝ) {y : J → ℝ} (hy : IsProbDist y) :
    staticMinimaxValue r ≤ staticObjective r y := by
  refine csInf_le ?_ ⟨y, hy, rfl⟩
  exact ((isCompact_probDistSet).image (continuous_staticObjective r)).bddBelow

/-- Every static distribution `y` induces a rank-1 Markov flow `(k, j) ↦ y k * y j` with
`flowObjective = staticObjective`, so `flowMinimaxValue r ≤ staticMinimaxValue r`. -/
theorem flowMinimaxValue_le_staticMinimaxValue {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (r : J → I → J → ℝ) :
    flowMinimaxValue r ≤ staticMinimaxValue r := by
  obtain ⟨y, hy, hy_eq⟩ := exists_isProbDist_eq_staticMinimaxValue r
  rw [← hy_eq]
  let ρ : J × J → ℝ := fun p ↦ y p.1 * y p.2
  have hρ : IsMarkovFlow ρ := by
    refine ⟨fun p ↦ mul_nonneg (hy.nonneg p.1) (hy.nonneg p.2), ?_, fun s ↦ ?_⟩
    · rw [Fintype.sum_prod_type]
      simp_rw [ρ, ← Finset.mul_sum, hy.sum_eq_one, mul_one]
      exact hy.sum_eq_one
    · simp only [ρ, ← Finset.sum_mul, ← Finset.mul_sum, hy.sum_eq_one, one_mul, mul_one]
  have hobj : flowObjective r ρ = staticObjective r y := by
    rw [flowObjective_def, staticObjective_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow : (fun i : I ↦ ∑ j : J, ρ (k, j) * r k i j) =
        fun i : I ↦ y k * ∑ j : J, y j * r k i j := by
      ext i; simp only [ρ, Finset.mul_sum, mul_assoc]
    rw [hrow]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i hi ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun i ↦ ∑ j : J, y j * r k i j) hi) (hy.nonneg k)
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i ↦ ∑ j : J, y j * r k i j)
      rw [heq]
      exact Finset.le_sup' (fun i ↦ y k * ∑ j : J, y j * r k i j) hi₀
  exact (flowMinimaxValue_le r hρ).trans_eq hobj

/-- **Bellman–Ford potential certificate for lower bounds**: if a stationary Player 1 policy
`x : J → I → ℝ` (`∀ k, IsProbDist (x k)`) and node potential `w : J → ℝ` satisfy
`v + w k - w j ≤ ∑ i, x k i * r k i j` for all `k, j : J`, then `v ≤ flowMinimaxValue r`. -/
theorem le_flowMinimaxValue_of_potential {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] (r : J → I → J → ℝ) {x : J → I → ℝ} (hx : ∀ k, IsProbDist (x k))
    (w : J → ℝ) {v : ℝ} (hpot : ∀ k j, v + w k - w j ≤ ∑ i : I, x k i * r k i j) :
    v ≤ flowMinimaxValue r := by
  obtain ⟨ρ, hρ, hρ_eq⟩ := exists_isMarkovFlow_eq_flowMinimaxValue r
  rw [← hρ_eq]
  calc v = ∑ k : J, ∑ j : J, ρ (k, j) * v := by
        simp_rw [← Finset.sum_mul]; rw [← Fintype.sum_prod_type, hρ.sum_eq_one, one_mul]
    _ = ∑ k : J, ∑ j : J, ρ (k, j) * (v + w k - w j) := by
        have hw : ∑ k : J, ∑ j : J, ρ (k, j) * (w k - w j) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hL : ∑ k : J, ∑ j : J, ρ (k, j) * w k = ∑ k : J, (∑ j : J, ρ (k, j)) * w k :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
          have hR : ∑ k : J, ∑ j : J, ρ (k, j) * w j = ∑ j : J, (∑ k : J, ρ (k, j)) * w j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
          rw [hL, hR]
          have heq : ∑ k : J, (∑ j : J, ρ (k, j)) * w k =
              ∑ j : J, (∑ k : J, ρ (k, j)) * w j :=
            Finset.sum_congr rfl fun s _ ↦ by rw [hρ.flow_eq s]
          linarith
        have hadd : ∑ k : J, ∑ j : J, ρ (k, j) * (v + w k - w j) =
            (∑ k : J, ∑ j : J, ρ (k, j) * v) + ∑ k : J, ∑ j : J, ρ (k, j) * (w k - w j) := by
          simp_rw [← Finset.sum_add_distrib, ← mul_add]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
    _ ≤ ∑ k : J, ∑ j : J, ρ (k, j) * ∑ i : I, x k i * r k i j :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hpot k j) (hρ.nonneg (k, j))
    _ = ∑ k : J, ∑ i : I, x k i * ∑ j : J, ρ (k, j) * r k i j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ flowObjective r ρ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc ∑ i : I, x k i * ∑ j : J, ρ (k, j) * r k i j
            ≤ ∑ i : I, x k i *
                Finset.univ.sup' Finset.univ_nonempty (fun i' ↦ ∑ j : J, ρ (k, j) * r k i' j) :=
              Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun i' ↦ ∑ j : J, ρ (k, j) * r k i' j) hi) ((hx k).nonneg i)
          _ = Finset.univ.sup' Finset.univ_nonempty (fun i' ↦ ∑ j : J, ρ (k, j) * r k i' j) := by
              rw [← Finset.sum_mul, (hx k).sum_eq_one, one_mul]

/-- **Saddle potential existence for single-controller games**: there exist a stationary Player 1
policy `x : J → I → ℝ` (`∀ k, IsProbDist (x k)`) and potential `w : J → ℝ` satisfying the
Bellman–Ford lower-bound inequalities `flowMinimaxValue r + w k - w j ≤ ∑ i, x k i * r k i j` for
all `k, j : J`. -/
theorem exists_stationary_saddle_potential {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (r : J → I → J → ℝ) :
    ∃ (x : J → I → ℝ) (w : J → ℝ), (∀ k, IsProbDist (x k)) ∧
      ∀ k j, flowMinimaxValue r + w k - w j ≤ ∑ i : I, x k i * r k i j := by
  classical
  let X : Set (J × J → ℝ) := {ρ | IsMarkovFlow ρ}
  let Y : Set (J → I → ℝ) := {x | ∀ k, IsProbDist (x k)}
  let f : (J × J → ℝ) → (J → I → ℝ) → ℝ :=
    fun ρ x ↦ ∑ k : J, ∑ i : I, ∑ j : J, ρ (k, j) * x k i * r k i j
  have hX_ne : X.Nonempty := nonempty_markovFlowSet
  have hX_cpt : IsCompact X := isCompact_markovFlowSet
  have hX_conv : Convex ℝ X := convex_markovFlowSet
  have hY_ne : Y.Nonempty := ⟨fun _ ↦ (Classical.choose nonempty_probDistSet : I → ℝ),
    fun _ ↦ Classical.choose_spec nonempty_probDistSet⟩
  have hY_cpt : IsCompact Y := by
    have heq : Y = Set.univ.pi (fun _ : J ↦ {p : I → ℝ | IsProbDist p}) := by
      ext x; simp [Y]
    rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_probDistSet
  have hY_conv : Convex ℝ Y := fun _ hx₁ _ hx₂ _ _ ha hb hab k ↦
    convex_probDistSet (hx₁ k) (hx₂ k) ha hb hab
  have hcont : ContinuousOn (Function.uncurry f) (X ×ˢ Y) := by
    have hc : Continuous (Function.uncurry f) := by
      change Continuous (fun p : (J × J → ℝ) × (J → I → ℝ) ↦
        ∑ k : J, ∑ i : I, ∑ j : J, p.1 (k, j) * p.2 k i * r k i j)
      fun_prop
    exact hc.continuousOn
  have hqconv : ∀ x ∈ Y, QuasiconvexOn ℝ X (fun ρ ↦ f ρ x) := fun x _ ↦ by
    have hconv : ConvexOn ℝ X (fun ρ ↦ f ρ x) := by
      refine ⟨hX_conv, fun ρ₁ _ ρ₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hconv.quasiconvexOn
  have hqconc : ∀ ρ ∈ X, QuasiconcaveOn ℝ Y (fun x ↦ f ρ x) := fun ρ _ ↦ by
    have hconc : ConcaveOn ℝ Y (fun x ↦ f ρ x) := by
      refine ⟨hY_conv, fun x₁ _ x₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hconc.quasiconcaveOn
  obtain ⟨ρstar, hρstar, xstar, hxstar, hsaddle, _, hminimax⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
      hX_ne hX_cpt hY_ne hY_cpt hcont hqconv hqconc
  have hval_eq : f ρstar xstar = flowMinimaxValue r := by
    rw [hminimax, GameTheory.minimaxValue_def]
    have hsSup (ρ : J × J → ℝ) : sSup ((fun x ↦ f ρ x) '' Y) = flowObjective r ρ := by
      let c (k : J) (i : I) : ℝ := ∑ j : J, ρ (k, j) * r k i j
      have hf_eq (x : J → I → ℝ) : f ρ x = ∑ k : J, ∑ i : I, x k i * c k i := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hf_le : ∀ x ∈ Y, f ρ x ≤ flowObjective r ρ := fun x hx ↦ by
        rw [hf_eq, flowObjective_def]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc ∑ i : I, x k i * c k i
            ≤ ∑ i : I, x k i * Finset.univ.sup' Finset.univ_nonempty (fun i' ↦ c k i') :=
              Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun i' ↦ c k i') hi) ((hx k).nonneg i)
          _ = Finset.univ.sup' Finset.univ_nonempty (fun i' ↦ c k i') := by
              rw [← Finset.sum_mul, (hx k).sum_eq_one, one_mul]
      let i_best (k : J) : I :=
        Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty (c k))
      have hi_best (k : J) : c k (i_best k) = Finset.univ.sup' Finset.univ_nonempty (c k) :=
        (Classical.choose_spec (Finset.exists_mem_eq_sup' Finset.univ_nonempty (c k))).2.symm
      let x_best : J → I → ℝ := fun k i ↦ if i = i_best k then 1 else 0
      have hx_best : x_best ∈ Y := fun k ↦ isProbDist_ite_eq (i_best k)
      have hf_best : f ρ x_best = flowObjective r ρ := by
        rw [hf_eq, flowObjective_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single (i_best k)]
        · simp only [x_best, ite_true, one_mul]; exact hi_best k
        · intro i _ hi; simp [x_best, hi]
        · intro hk; exact False.elim (hk (Finset.mem_univ _))
      refine le_antisymm (csSup_le (hY_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hf_le x hx))
        (hf_best ▸ le_csSup ⟨flowObjective r ρ, by rintro _ ⟨x, hx, rfl⟩; exact hf_le x hx⟩
          ⟨x_best, hx_best, rfl⟩)
    simp_rw [hsSup]
    rfl
  have hnonneg : ∀ ρ : J × J → ℝ, IsMarkovFlow ρ →
      0 ≤ ∑ k : J, ∑ j : J, ρ (k, j) * ((∑ i : I, xstar k i * r k i j) - flowMinimaxValue r) := by
    intro ρ hρ
    have hs := hval_eq ▸ hsaddle ρ hρ xstar hxstar
    have hsum1 : ∑ k : J, ∑ j : J, ρ (k, j) * (∑ i : I, xstar k i * r k i j) = f ρ xstar := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum2 : ∑ k : J, ∑ j : J, ρ (k, j) * flowMinimaxValue r = flowMinimaxValue r := by
      simp_rw [← Finset.sum_mul]; rw [← Fintype.sum_prod_type, hρ.sum_eq_one, one_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  obtain ⟨w, hw⟩ := exists_potential_le_of_forall_isMarkovFlow_nonneg
    (fun k j ↦ (∑ i : I, xstar k i * r k i j) - flowMinimaxValue r) hnonneg
  exact ⟨xstar, w, hxstar, fun k j ↦ by linarith [hw k j]⟩

end MarkovFlowMinimax

/-! ### 2. Stationary Optimal Strategies and Minimax Value Identities -/

section MinimaxIdentities

open Filter Finset MeasureTheory Preorder TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma bounded_cesaro_of_r {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] (r : J → I → J → ℝ) (s₀ : J) (ω : ℕ → I × J) (T : ℕ) :
    |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, r (singleControllerState s₀ ω t) (ω t).1 (ω t).2| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|) := by
  let B := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  have hb_r (k : J) (i : I) (j : J) : |r k i j| ≤ B :=
    Finset.le_sup' (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|) (Finset.mem_univ (k, i, j))
  exact abs_cesaro_le_of_bound ((abs_nonneg _).trans (hb_r s₀ (Classical.arbitrary I) s₀))
    (fun t ↦ hb_r _ _ _) T

private lemma liminf_le_of_tendsto_eventually {u v : ℕ → ℝ} {c B : ℝ} (hc : Tendsto u atTop (𝓝 c))
    (hbv : ∀ T, |v T| ≤ B) (h : ∀ᶠ T in atTop, u T ≤ v T) :
    c ≤ Filter.liminf v atTop := by
  rw [← hc.liminf_eq]
  exact liminf_le_liminf h hc.isBoundedUnder_ge
    (isBoundedUnder_of ⟨B, fun T ↦ (le_abs_self (v T)).trans (hbv T)⟩).isCoboundedUnder_ge

private lemma liminf_le_tendsto_of_bounded {u v : ℕ → ℝ} {c B : ℝ} (hbu : ∀ T, |u T| ≤ B)
    (hc : Tendsto v atTop (𝓝 c)) (h : ∀ᶠ T in atTop, u T ≤ v T) :
    Filter.liminf u atTop ≤ c := by
  rw [← hc.liminf_eq]
  exact liminf_le_liminf h
    (isBoundedUnder_of ⟨-B, fun T ↦ neg_le_of_abs_le (hbu T)⟩) hc.isCoboundedUnder_ge

private lemma add_liminf_le_of_tendsto_zero {u d : ℕ → ℝ} {B C : ℝ} (hbu : ∀ T, |u T| ≤ B)
    (hbd : ∀ T, |d T| ≤ C) (hd : Tendsto d atTop (𝓝 0)) :
    Filter.liminf u atTop ≤ Filter.liminf (fun T ↦ u T + d T) atTop := by
  have h1 := le_liminf_add (f := atTop) (u := u) (v := d)
    (isBoundedUnder_of ⟨-B, fun T ↦ neg_le_of_abs_le (hbu T)⟩)
    (isBoundedUnder_of ⟨B, fun T ↦ (le_abs_self (u T)).trans (hbu T)⟩)
    (isBoundedUnder_of ⟨-C, fun T ↦ neg_le_of_abs_le (hbd T)⟩)
    (isBoundedUnder_of ⟨C, fun T ↦ (le_abs_self (d T)).trans (hbd T)⟩).isCoboundedUnder_ge
  rw [hd.liminf_eq, add_zero] at h1
  exact h1

/-- For any strongly connected Markov circulation flow `(C, ρ')`, the induced stationary
Player 2 strategy `flowTransitionPMF ρ' C hC hρ' hpos` guarantees expected undiscounted $\liminf$
payoff at most `flowObjective r ρ'` from every initial state `s₀` and against every behavioral
Player 1 strategy `σ`. -/
theorem singleControllerPayoff_flowTransitionPMF_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [DecidableEq J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) {C : Finset J} {ρ' : J × J → ℝ}
    (hC : C.Nonempty) (hρ' : IsMarkovFlow ρ')
    (hsupp : ∀ k j, 0 < ρ' (k, j) → k ∈ C ∧ j ∈ C)
    (hpos : ∀ k ∈ C, 0 < ∑ j, ρ' (k, j))
    (hconn : ∀ k ∈ C, ∀ k' ∈ C, ∃ m : ℕ, 0 < m ∧ ∃ p : Fin (m + 1) → J,
      p 0 = k ∧ p (Fin.last m) = k' ∧ ∀ t : Fin m, 0 < ρ' (p t.castSucc, p t.succ))
    (s₀ : J) (σ : BehavioralStrategy I J I) :
    singleControllerPayoff r s₀ σ (stationaryToBehavioral (flowTransitionPMF ρ' C hC hρ' hpos)) ≤
      flowObjective r ρ' := by
  classical
  let ystar : J → PMF J := flowTransitionPMF ρ' C hC hρ' hpos
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  have hb_r (k : J) (i : I) (j : J) : |r k i j| ≤ B :=
    Finset.le_sup' (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|) (Finset.mem_univ (k, i, j))
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hb_r (Classical.arbitrary J) (Classical.arbitrary I) (Classical.arbitrary J))
  let P := singleControllerTrajMeasure s₀ σ (stationaryToBehavioral ystar)
  have hD := ae_tendsto_zero_P2_stationary r s₀ σ ystar
  have hlaw := hasLaw_singleControllerState_markovChainLaw s₀ σ ystar
  have hfreq (k : J) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (visitCount (fun t ↦ singleControllerState s₀ ω (t + 1)) k n : ℝ) / n)
      atTop (𝓝 (∑ j, ρ' (k, j))) := by
    have h := ae_tendsto_visitCount_div_flowTransitionKernel hC hρ' hpos hsupp hconn s₀ k
    have hk_law : ∀ (κ₁ κ₂ : Kernel J J) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂],
        κ₁ = κ₂ → markovChainLaw (Measure.dirac s₀) κ₁ = markovChainLaw (Measure.dirac s₀) κ₂ :=
      fun κ₁ κ₂ _ _ hκ ↦ by subst hκ; exact congrArg _ (Subsingleton.elim _ _)
    rw [hk_law _ (Kernel.ofPMF ystar) (flowTransitionKernel_def _ _ _ _ _), ← hlaw.map_eq] at h
    exact ae_of_ae_map hlaw.aemeasurable h
  have hfreq_all : ∀ᵐ ω ∂P, ∀ k : J, Tendsto (fun n : ℕ ↦
      (visitCount (fun t ↦ singleControllerState s₀ ω (t + 1)) k n : ℝ) / n)
      atTop (𝓝 (∑ j, ρ' (k, j))) :=
    ae_all_iff.mpr hfreq
  let φ (k : J) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
    ∑ j : J, (ystar k).toProbDist j * r k i j
  have hsum_obj : ∑ k : J, (∑ j, ρ' (k, j)) * φ k = flowObjective r ρ' := by
    rw [flowObjective_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ C
    · have hpos_k : 0 < ∑ j, ρ' (k, j) := hpos k hk
      have hy_eq (j : J) : (ystar k).toProbDist j = ρ' (k, j) / ∑ j', ρ' (k, j') := by
        simp only [PMF.toProbDist_apply, ystar, flowTransitionPMF_apply_of_mem _ _ _ _ _ hk]
        exact ENNReal.toReal_ofReal (div_nonneg (hρ'.nonneg (k, j)) hpos_k.le)
      have hrow : (fun i : I ↦ ∑ j : J, (ystar k).toProbDist j * r k i j) =
          fun i : I ↦ (∑ j', ρ' (k, j'))⁻¹ * ∑ j : J, ρ' (k, j) * r k i j := by
        ext i; simp_rw [hy_eq, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
      dsimp only [φ]
      rw [hrow]
      apply le_antisymm
      · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : I ↦ (∑ j', ρ' (k, j'))⁻¹ * ∑ j : J, ρ' (k, j) * r k i j)
        rw [heq, ← mul_assoc, mul_inv_cancel₀ hpos_k.ne', one_mul]
        exact Finset.le_sup' (fun i ↦ ∑ j : J, ρ' (k, j) * r k i j) hi₀
      · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : I ↦ ∑ j : J, ρ' (k, j) * r k i j)
        rw [heq]
        have hle_sup := Finset.le_sup'
          (fun i : I ↦ (∑ j', ρ' (k, j'))⁻¹ * ∑ j : J, ρ' (k, j) * r k i j) hi₀
        calc ∑ j : J, ρ' (k, j) * r k i₀ j
            = (∑ j, ρ' (k, j)) * ((∑ j', ρ' (k, j'))⁻¹ * ∑ j : J, ρ' (k, j) * r k i₀ j) := by
              rw [← mul_assoc, mul_inv_cancel₀ hpos_k.ne', one_mul]
          _ ≤ (∑ j, ρ' (k, j)) * Finset.univ.sup' Finset.univ_nonempty
              (fun i : I ↦ (∑ j', ρ' (k, j'))⁻¹ * ∑ j : J, ρ' (k, j) * r k i j) :=
              mul_le_mul_of_nonneg_left hle_sup hpos_k.le
    · have h0 : ∀ j, ρ' (k, j) = 0 := fun j ↦
        le_antisymm (not_lt.mp fun hlt ↦ hk (hsupp k j hlt).1) (hρ'.nonneg (k, j))
      have hsup0 : Finset.univ.sup' Finset.univ_nonempty (fun _ : I ↦ (0 : ℝ)) = 0 := by
        obtain ⟨i₀⟩ := ‹Nonempty I›
        exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
          (Finset.le_sup' (fun _ : I ↦ (0 : ℝ)) (Finset.mem_univ i₀))
      simp [h0, hsup0]
  have hae_le : ∀ᵐ ω ∂P,
      Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) atTop ≤ flowObjective r ρ' := by
    filter_upwards [hD, hfreq_all] with ω hωD hωf
    have hφ_tend : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        φ (singleControllerState s₀ ω t)) atTop (𝓝 (flowObjective r ρ')) := by
      have hpos_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          φ (singleControllerState s₀ ω (t + 1))) atTop (𝓝 (flowObjective r ρ')) := by
        have heq_sum (n : ℕ) : (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
            φ (singleControllerState s₀ ω (t + 1)) =
            ∑ k : J, ((visitCount (fun t ↦ singleControllerState s₀ ω (t + 1)) k n : ℝ) / n) *
              φ k := by
          have hvc : ∀ t ∈ Finset.range n, φ (singleControllerState s₀ ω (t + 1)) =
              ∑ k : J, (if singleControllerState s₀ ω (t + 1) = k then (1 : ℝ) else 0) * φ k :=
            fun t _ ↦ by
              symm
              rw [Finset.sum_eq_single (singleControllerState s₀ ω (t + 1))]
              · simp
              · intro k _ hk
                rw [singleControllerState_succ] at hk
                simp [Ne.symm hk]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [Finset.sum_congr rfl hvc, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_mul, visitCount_eq_count, Nat.count_eq_card_filter_range,
            Finset.card_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; ring
        simp_rw [heq_sum, ← hsum_obj]
        exact tendsto_finsetSum _ fun k _ ↦ (hωf k).mul_const (φ k)
      have hbd_φ (k : J) : |φ k| ≤ B := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : I ↦ ∑ j : J, (ystar k).toProbDist j * r k i j)
        change |Finset.univ.sup' Finset.univ_nonempty
          (fun i : I ↦ ∑ j : J, (ystar k).toProbDist j * r k i j)| ≤ B
        rw [hi₀]
        exact abs_sum_isProbDist_mul_le (ystar k).isProbDist_toProbDist fun j ↦ hb_r k i₀ j
      have hdiff_tail : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          φ (singleControllerState s₀ ω t) -
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ (singleControllerState s₀ ω (t + 1)))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 * B))
        refine eventually_atTop.mpr ⟨1, fun T _ ↦ ?_⟩
        have htel : ∑ t ∈ Finset.range T, (φ (singleControllerState s₀ ω t) -
            φ (singleControllerState s₀ ω (t + 1))) =
            φ s₀ - φ (singleControllerState s₀ ω T) := by
          simpa only [singleControllerState_zero] using
            Finset.sum_range_sub' (fun t ↦ φ (singleControllerState s₀ ω t)) T
        rw [Real.norm_eq_abs, ← mul_sub, ← Finset.sum_sub_distrib, htel, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by linarith [hbd_φ s₀, hbd_φ (singleControllerState s₀ ω T)]))
          (inv_nonneg.mpr (Nat.cast_nonneg T))
      simpa only [zero_add, sub_add_cancel] using hdiff_tail.add hpos_tend
    have hsum_tend : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        φ (singleControllerState s₀ ω t) +
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
          ∑ j : J, (ystar (singleControllerState s₀ ω t)).toProbDist j *
            r (singleControllerState s₀ ω t) (ω t).1 j))
        atTop (𝓝 (flowObjective r ρ')) := by
      simpa only [add_zero] using hφ_tend.add hωD
    have hpw (T : ℕ) : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ (singleControllerState s₀ ω t) +
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
          ∑ j : J, (ystar (singleControllerState s₀ ω t)).toProbDist j *
            r (singleControllerState s₀ ω t) (ω t).1 j) := by
      have hle_t (t : ℕ) : r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 ≤
          φ (singleControllerState s₀ ω t) + (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
            ∑ j : J, (ystar (singleControllerState s₀ ω t)).toProbDist j *
              r (singleControllerState s₀ ω t) (ω t).1 j) := by
        linarith [Finset.le_sup' (fun i : I ↦ ∑ j : J,
          (ystar (singleControllerState s₀ ω t)).toProbDist j *
            r (singleControllerState s₀ ω t) i j) (Finset.mem_univ (ω t).1)]
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hle_t t)
        (inv_nonneg.mpr (Nat.cast_nonneg T))
    exact liminf_le_tendsto_of_bounded
      (abs_cesaro_le_of_bound hB fun t ↦ hb_r _ _ _) hsum_tend (Eventually.of_forall hpw)
  calc singleControllerPayoff r s₀ σ (stationaryToBehavioral ystar)
      ≤ ∫ _, flowObjective r ρ' ∂P :=
        integral_mono_ae (integrable_singleControllerLimInf r s₀ σ _ hB hb_r)
          (integrable_const _) hae_le
    _ = flowObjective r ρ' := by simp

/-- **Main Minimax Existence Theorem for Single-Controller Undiscounted Games**:
every single-controller stochastic game with state space $J$ ($s_{t + 1} = j_t$) admits stationary
strategies $x^* : J \to \mathrm{PMF}\ I$ and $y^* : J \to \mathrm{PMF}\ J$ such that, starting
from every initial state $s_0 \in J$ and against arbitrary history-dependent behavioral strategies
$\sigma, \tau$, Player 1 guarantees at least `flowMinimaxValue r` and Player 2 guarantees at most
`flowMinimaxValue r`. -/
theorem exists_stationary_optimal_singleController {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) :
    ∃ (xstar : J → PMF I) (ystar : J → PMF J),
      (∀ (s₀ : J) (τ : BehavioralStrategy I J J),
        flowMinimaxValue r ≤ singleControllerPayoff r s₀ (stationaryToBehavioral xstar) τ) ∧
      (∀ (s₀ : J) (σ : BehavioralStrategy I J I),
        singleControllerPayoff r s₀ σ (stationaryToBehavioral ystar) ≤ flowMinimaxValue r) := by
  classical
  obtain ⟨x_dist, w, hx_dist, hpot⟩ := exists_stationary_saddle_potential r
  let xstar : J → PMF I := fun k ↦ (hx_dist k).toPMF
  obtain ⟨ρ₀, hρ₀, hρ₀_eq⟩ := exists_isMarkovFlow_eq_flowMinimaxValue r
  obtain ⟨C, ρ', hC, hρ', hsupp, hpos, hconn, hle⟩ := exists_stronglyConnected_isMarkovFlow_le r hρ₀
  let ystar : J → PMF J := flowTransitionPMF ρ' C hC hρ' hpos
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  have hb_r (k : J) (i : I) (j : J) : |r k i j| ≤ B :=
    Finset.le_sup' (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|) (Finset.mem_univ (k, i, j))
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hb_r (Classical.arbitrary J) (Classical.arbitrary I) (Classical.arbitrary J))
  refine ⟨xstar, ystar, fun s₀ τ ↦ ?_, fun s₀ σ ↦ ?_⟩
  · let P := singleControllerTrajMeasure s₀ (stationaryToBehavioral xstar) τ
    have hD := ae_tendsto_zero_P1_stationary r s₀ xstar τ
    let W : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : J ↦ |w k|)
    have hw_bd (k : J) : |w k| ≤ W := Finset.le_sup' (fun k : J ↦ |w k|) (Finset.mem_univ k)
    have hae_le : ∀ᵐ ω ∂P, flowMinimaxValue r ≤
        Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) atTop := by
      filter_upwards [hD] with ω hω
      have htel (T : ℕ) (hT : 1 ≤ T) :
          flowMinimaxValue r + (w s₀ - w (singleControllerState s₀ ω T)) / T ≤
            (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
              ∑ i : I, (xstar (singleControllerState s₀ ω t)).toProbDist i *
                r (singleControllerState s₀ ω t) i (ω t).2 := by
        have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
        have hstep (t : ℕ) : flowMinimaxValue r + w (singleControllerState s₀ ω t) -
            w (singleControllerState s₀ ω (t + 1)) ≤
            ∑ i : I, (xstar (singleControllerState s₀ ω t)).toProbDist i *
              r (singleControllerState s₀ ω t) i (ω t).2 := by
          rw [(hx_dist (singleControllerState s₀ ω t)).toProbDist_toPMF, singleControllerState_succ]
          exact hpot (singleControllerState s₀ ω t) (ω t).2
        have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
        have htel_sum : ∑ t ∈ Finset.range T, (w (singleControllerState s₀ ω t) -
            w (singleControllerState s₀ ω (t + 1))) = w s₀ - w (singleControllerState s₀ ω T) := by
          simpa only [singleControllerState_zero] using
            Finset.sum_range_sub' (fun t ↦ w (singleControllerState s₀ ω t)) T
        have hlhs : ∑ t ∈ Finset.range T, (flowMinimaxValue r + w (singleControllerState s₀ ω t) -
            w (singleControllerState s₀ ω (t + 1))) =
            (T : ℝ) * flowMinimaxValue r + (w s₀ - w (singleControllerState s₀ ω T)) := by
          simp_rw [add_sub_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, htel_sum]
        rw [hlhs] at hsum
        have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
        have heq1 : (T : ℝ)⁻¹ * ((T : ℝ) * flowMinimaxValue r +
            (w s₀ - w (singleControllerState s₀ ω T))) =
            flowMinimaxValue r + (w s₀ - w (singleControllerState s₀ ω T)) / T := by
          field_simp [hTpos.ne']
        linarith
      have htel_tend : Tendsto (fun T : ℕ ↦
          flowMinimaxValue r + (w s₀ - w (singleControllerState s₀ ω T)) / T)
          atTop (𝓝 (flowMinimaxValue r)) := by
        have hzero : Tendsto (fun T : ℕ ↦ (w s₀ - w (singleControllerState s₀ ω T)) / T)
            atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 * W))
          refine eventually_atTop.mpr ⟨1, fun T _ ↦ ?_⟩
          rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
          exact div_le_div_of_nonneg_right
            ((abs_sub _ _).trans (by linarith [hw_bd s₀, hw_bd (singleControllerState s₀ ω T)]))
            (Nat.cast_nonneg T)
        simpa only [add_zero] using tendsto_const_nhds.add hzero
      have havg_bd (t : ℕ) : |∑ i : I, (xstar (singleControllerState s₀ ω t)).toProbDist i *
          r (singleControllerState s₀ ω t) i (ω t).2| ≤ B :=
        abs_sum_isProbDist_mul_le (xstar (singleControllerState s₀ ω t)).isProbDist_toProbDist
          fun i ↦ hb_r _ i _
      have hdiff_bd (t : ℕ) : |r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
          ∑ i : I, (xstar (singleControllerState s₀ ω t)).toProbDist i *
            r (singleControllerState s₀ ω t) i (ω t).2| ≤ 2 * B :=
        (abs_sub _ _).trans ((add_le_add (hb_r _ _ _) (havg_bd t)).trans_eq (two_mul B).symm)
      have htel_lim := liminf_le_of_tendsto_eventually htel_tend
        (abs_cesaro_le_of_bound hB havg_bd) (eventually_atTop.mpr ⟨1, htel⟩)
      have hadd_lim := add_liminf_le_of_tendsto_zero (abs_cesaro_le_of_bound hB havg_bd)
        (abs_cesaro_le_of_bound (by positivity) hdiff_bd) hω
      have hsum_eq : (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            ∑ i : I, (xstar (singleControllerState s₀ ω t)).toProbDist i *
              r (singleControllerState s₀ ω t) i (ω t).2 +
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
            ∑ i : I, (xstar (singleControllerState s₀ ω t)).toProbDist i *
              r (singleControllerState s₀ ω t) i (ω t).2)) =
          fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 := by
        ext T; simp only [← mul_add, ← Finset.sum_add_distrib, add_sub_cancel]
      rw [hsum_eq] at hadd_lim
      exact htel_lim.trans hadd_lim
    calc flowMinimaxValue r = ∫ _, flowMinimaxValue r ∂P := by simp
      _ ≤ singleControllerPayoff r s₀ (stationaryToBehavioral xstar) τ :=
          integral_mono_ae (integrable_const _)
            (integrable_singleControllerLimInf r s₀ _ τ hB hb_r) hae_le
  · exact (singleControllerPayoff_flowTransitionPMF_le r hC hρ' hsupp hpos hconn s₀ σ).trans
      (hle.trans_eq hρ₀_eq)

private lemma exists_stationary_saddle_eq_flowMinimaxValue {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) :
    ∃ (xstar : J → PMF I) (ystar : J → PMF J),
      (∀ (τ : BehavioralStrategy I J J),
        flowMinimaxValue r ≤ singleControllerPayoff r s₀ (stationaryToBehavioral xstar) τ) ∧
      (∀ (σ : BehavioralStrategy I J I),
        singleControllerPayoff r s₀ σ (stationaryToBehavioral ystar) ≤ flowMinimaxValue r) ∧
      singleControllerPayoff r s₀ (stationaryToBehavioral xstar) (stationaryToBehavioral ystar) =
        flowMinimaxValue r := by
  obtain ⟨xstar, ystar, hxstar, hystar⟩ := exists_stationary_optimal_singleController r
  exact ⟨xstar, ystar, hxstar s₀, hystar s₀,
    le_antisymm (hystar s₀ (stationaryToBehavioral xstar))
      (hxstar s₀ (stationaryToBehavioral ystar))⟩

/-- The minimax value over stationary strategies $\inf_{y \in \mathcal{T}} \sup_{x \in \Sigma}
\gamma(s_0, x, y)$ is independent of $s_0$ and equals `flowMinimaxValue r`. -/
theorem singleController_stationary_minimax_eq {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) :
    GameTheory.minimaxValue Set.univ Set.univ
        (fun (y : J → PMF J) (x : J → PMF I) ↦
          singleControllerPayoff r s₀ (stationaryToBehavioral x) (stationaryToBehavioral y)) =
      flowMinimaxValue r := by
  obtain ⟨xstar, ystar, hxstar, hystar, hval⟩ :=
    exists_stationary_saddle_eq_flowMinimaxValue r s₀
  rw [← hval]
  refine GameTheory.minimaxValue_eq_of_isSaddlePointOn (Set.mem_univ ystar) (Set.mem_univ xstar)
    (fun y _ x _ ↦ (hystar (stationaryToBehavioral x)).trans (hxstar (stationaryToBehavioral y)))
    fun y _ ↦ ?_
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  exact ⟨B, by
    rintro _ ⟨x, -, rfl⟩; exact (le_abs_self _).trans (abs_singleControllerPayoff_le r s₀ _ _)⟩

/-- The maximin value over stationary strategies $\sup_{x \in \Sigma} \inf_{y \in \mathcal{T}}
\gamma(s_0, x, y)$ is independent of $s_0$ and equals `flowMinimaxValue r`. -/
theorem singleController_stationary_maximin_eq {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) :
    GameTheory.maximinValue Set.univ Set.univ
        (fun (y : J → PMF J) (x : J → PMF I) ↦
          singleControllerPayoff r s₀ (stationaryToBehavioral x) (stationaryToBehavioral y)) =
      flowMinimaxValue r := by
  obtain ⟨xstar, ystar, hxstar, hystar, hval⟩ :=
    exists_stationary_saddle_eq_flowMinimaxValue r s₀
  rw [← hval]
  refine GameTheory.maximinValue_eq_of_isSaddlePointOn (Set.mem_univ ystar) (Set.mem_univ xstar)
    (fun y _ x _ ↦ (hystar (stationaryToBehavioral x)).trans (hxstar (stationaryToBehavioral y)))
    fun x _ ↦ ?_
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  exact ⟨-B, by
    rintro _ ⟨y, -, rfl⟩; exact neg_le_of_abs_le (abs_singleControllerPayoff_le r s₀ _ _)⟩

/-- The minimax value over all behavioral (history-dependent) strategies equals
`flowMinimaxValue r`. -/
theorem singleController_behavioral_minimax_eq {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) :
    GameTheory.minimaxValue Set.univ Set.univ
        (fun (τ : BehavioralStrategy I J J) (σ : BehavioralStrategy I J I) ↦
          singleControllerPayoff r s₀ σ τ) =
      flowMinimaxValue r := by
  obtain ⟨xstar, ystar, hxstar, hystar, hval⟩ :=
    exists_stationary_saddle_eq_flowMinimaxValue r s₀
  rw [← hval]
  refine GameTheory.minimaxValue_eq_of_isSaddlePointOn
    (Set.mem_univ (stationaryToBehavioral ystar)) (Set.mem_univ (stationaryToBehavioral xstar))
    (fun τ _ σ _ ↦ (hystar σ).trans (hxstar τ)) fun τ _ ↦ ?_
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  exact ⟨B, by
    rintro _ ⟨σ, -, rfl⟩; exact (le_abs_self _).trans (abs_singleControllerPayoff_le r s₀ _ _)⟩

/-- The maximin value over all behavioral (history-dependent) strategies equals
`flowMinimaxValue r`. -/
theorem singleController_behavioral_maximin_eq {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) :
    GameTheory.maximinValue Set.univ Set.univ
        (fun (τ : BehavioralStrategy I J J) (σ : BehavioralStrategy I J I) ↦
          singleControllerPayoff r s₀ σ τ) =
      flowMinimaxValue r := by
  obtain ⟨xstar, ystar, hxstar, hystar, hval⟩ :=
    exists_stationary_saddle_eq_flowMinimaxValue r s₀
  rw [← hval]
  refine GameTheory.maximinValue_eq_of_isSaddlePointOn
    (Set.mem_univ (stationaryToBehavioral ystar)) (Set.mem_univ (stationaryToBehavioral xstar))
    (fun τ _ σ _ ↦ (hystar σ).trans (hxstar τ)) fun σ _ ↦ ?_
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  exact ⟨-B, by
    rintro _ ⟨τ, -, rfl⟩; exact neg_le_of_abs_le (abs_singleControllerPayoff_le r s₀ _ _)⟩

/-- For any static Player 2 strategy `y : PMF J`, the supremum payoff Player 1 can achieve across
arbitrary behavioral strategies (and equally across stationary strategies) equals
`staticObjective r y.toProbDist`, and is attained by a pure stationary best response. -/
theorem sSup_singleControllerPayoff_staticToBehavioral_eq {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) (y : PMF J) :
    sSup ((fun σ : BehavioralStrategy I J I ↦
        singleControllerPayoff r s₀ σ (staticToBehavioral y)) '' Set.univ) =
      staticObjective r y.toProbDist ∧
    sSup ((fun x : J → PMF I ↦
        singleControllerPayoff r s₀ (stationaryToBehavioral x)
          (staticToBehavioral y)) '' Set.univ) =
      staticObjective r y.toProbDist := by
  classical
  let P_fun (σ : BehavioralStrategy I J I) :=
    singleControllerTrajMeasure s₀ σ (staticToBehavioral y)
  let φ (k : J) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ j : J, y.toProbDist j * r k i j
  let c₀ : ℝ := staticObjective r y.toProbDist
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  have hb_r (k : J) (i : I) (j : J) : |r k i j| ≤ B :=
    Finset.le_sup' (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|) (Finset.mem_univ (k, i, j))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb_r s₀ (Classical.arbitrary I) s₀)
  have hupper (σ : BehavioralStrategy I J I) :
      singleControllerPayoff r s₀ σ (staticToBehavioral y) ≤ c₀ := by
    have hD := ae_tendsto_zero_P2_stationary r s₀ σ (staticToStationary y)
    have hS := ae_tendsto_upper_of_static_P2 r s₀ σ y
    have hae : ∀ᵐ ω ∂P_fun σ,
        Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) atTop ≤ c₀ := by
      filter_upwards [hD, hS] with ω hωD hωS
      simp only [staticToStationary_apply] at hωD
      have hωS' : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (φ (singleControllerState s₀ ω t) - c₀)) atTop (𝓝 0) := hωS
      have htot : Tendsto (fun T : ℕ ↦ c₀ + ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (φ (singleControllerState s₀ ω t) - c₀) +
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
              ∑ j : J, y.toProbDist j * r (singleControllerState s₀ ω t) (ω t).1 j)))
          atTop (𝓝 c₀) := by
        have hadd := (tendsto_const_nhds (x := c₀)).add (hωS'.add hωD)
        rw [add_zero, add_zero] at hadd
        exact hadd
      have hpw : ∀ᶠ T : ℕ in atTop, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 ≤
          c₀ + ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (φ (singleControllerState s₀ ω t) - c₀) +
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
              ∑ j : J, y.toProbDist j * r (singleControllerState s₀ ω t) (ω t).1 j)) := by
        refine eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
        have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
        have hle_t (t : ℕ) : r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 ≤
            c₀ + (φ (singleControllerState s₀ ω t) - c₀) +
            (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
              ∑ j : J, y.toProbDist j * r (singleControllerState s₀ ω t) (ω t).1 j) := by
          linarith [Finset.le_sup' (fun i : I ↦ ∑ j : J,
            y.toProbDist j * r (singleControllerState s₀ ω t) i j) (Finset.mem_univ (ω t).1)]
        have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hle_t t
        have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
        have heq_rhs : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            (c₀ + (φ (singleControllerState s₀ ω t) - c₀) +
              (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
                ∑ j : J, y.toProbDist j * r (singleControllerState s₀ ω t) (ω t).1 j)) =
            c₀ + ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (φ (singleControllerState s₀ ω t) - c₀) +
              (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
                (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
                  ∑ j : J, y.toProbDist j * r (singleControllerState s₀ ω t) (ω t).1 j)) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_add]
          have hT0 : (T : ℝ)⁻¹ * ((T : ℝ) * c₀) = c₀ := by field_simp [hTpos.ne']
          rw [hT0]; ring
        exact hmul.trans_eq heq_rhs
      exact liminf_le_tendsto_of_bounded (abs_cesaro_le_of_bound hB fun t ↦ hb_r _ _ _) htot hpw
    calc singleControllerPayoff r s₀ σ (staticToBehavioral y)
        ≤ ∫ _, c₀ ∂(P_fun σ) :=
          integral_mono_ae (integrable_singleControllerLimInf r s₀ σ _ hB hb_r)
            (integrable_const _) hae
      _ = c₀ := by simp
  let i_best (k : J) : I := Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ ∑ j : J, y.toProbDist j * r k i j))
  have hi_best (k : J) : ∑ j : J, y.toProbDist j * r k (i_best k) j = φ k :=
    (Classical.choose_spec (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : I ↦ ∑ j : J, y.toProbDist j * r k i j))).2.symm
  let x_best : J → PMF I := fun k ↦ PMF.pure (i_best k)
  have hlower : singleControllerPayoff r s₀ (stationaryToBehavioral x_best) (staticToBehavioral y) =
      c₀ := by
    let P := singleControllerTrajMeasure s₀ (stationaryToBehavioral x_best) (staticToBehavioral y)
    have hae_act (t : ℕ) : ∀ᵐ ω ∂P, (ω t).1 = i_best (singleControllerState s₀ ω t) := by
      rw [ae_iff]
      have heq0 : ∫ ω, (if (ω t).1 = i_best (singleControllerState s₀ ω t) then (0 : ℝ) else 1) ∂P =
          0 := by
        cases t with
        | zero =>
          have hmap0 : P.map (fun ω : ℕ → I × J ↦ ω 0) =
              (pairPMF (PMF.pure (i_best s₀)) y).toMeasure := by
            simpa only [P, stationaryToBehavioral_zero, staticToBehavioral_apply, x_best] using
              singleControllerTrajMeasure_map_zero s₀
                (stationaryToBehavioral x_best) (staticToBehavioral y)
          have heq1 : ∫ ω,
              (if (ω 0).1 = i_best (singleControllerState s₀ ω 0) then (0 : ℝ) else 1) ∂P =
              ∫ z : I × J, (if z.1 = i_best s₀ then (0 : ℝ) else 1)
                ∂(P.map (fun ω : ℕ → I × J ↦ ω 0)) := by
            rw [integral_map (measurable_pi_apply 0).aemeasurable
              Integrable.of_finite.aestronglyMeasurable]
            rfl
          rw [heq1, hmap0, PMF.integral_eq_sum]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hz : z.1 = i_best s₀ <;> simp [pairPMF_apply, hz]
        | succ a =>
          refine integral_trajMeasure_step_zero s₀ (stationaryToBehavioral x_best)
            (staticToBehavioral y) a
            (fun v z ↦ if z.1 = i_best (v ⟨a, mem_Iic.mpr le_rfl⟩).2 then (0 : ℝ) else 1)
            ⟨1, fun v z ↦ by split_ifs <;> norm_num⟩ fun v ↦ ?_
          have hstep : singleControllerStepKernel s₀ (stationaryToBehavioral x_best)
              (staticToBehavioral y) a v =
              (pairPMF (PMF.pure (i_best (v ⟨a, mem_Iic.mpr le_rfl⟩).2)) y).toMeasure := by
            rw [singleControllerStepKernel_def, Kernel.ofPMF_apply]
            congr 2
          rw [hstep, PMF.integral_eq_sum]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hz : z.1 = i_best (v ⟨a, mem_Iic.mpr le_rfl⟩).2 <;> simp [pairPMF_apply, hz]
      let S : Set (ℕ → I × J) :=
        {ω : ℕ → I × J | ¬ (ω t).1 = i_best (singleControllerState s₀ ω t)}
      have hmeas_set : MeasurableSet S := by
        cases t with
        | zero =>
          have hpre : S = (fun ω : ℕ → I × J ↦ ω 0) ⁻¹'
              {z : I × J | ¬ z.1 = i_best s₀} := rfl
          rw [hpre]
          exact (MeasurableSet.of_discrete).preimage (measurable_pi_apply 0)
        | succ k =>
          have hpre : S = (fun ω : ℕ → I × J ↦ (ω k, ω (k + 1))) ⁻¹'
              {p : (I × J) × (I × J) | ¬ p.2.1 = i_best p.1.2} := rfl
          rw [hpre]
          exact (MeasurableSet.of_discrete).preimage
            ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
      have hind_eq : (fun ω : ℕ → I × J ↦
            if (ω t).1 = i_best (singleControllerState s₀ ω t) then (0 : ℝ) else 1) =
          S.indicator (fun _ ↦ 1) := by
        ext ω; simp [S, Set.indicator_apply, Set.mem_ofPred_eq]
      have hsum_ind : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real S :=
        integral_indicator_one hmeas_set
      have hreal0 : P.real S = 0 := hsum_ind.symm.trans (hind_eq ▸ heq0)
      simpa only [S, Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top,
        or_false] using hreal0
    have hae_all : ∀ᵐ ω ∂P, ∀ t, (ω t).1 = i_best (singleControllerState s₀ ω t) :=
      ae_all_iff.mpr hae_act
    have hD :=
      ae_tendsto_zero_P2_stationary r s₀ (stationaryToBehavioral x_best) (staticToStationary y)
    have hS := ae_tendsto_upper_of_static_P2 r s₀ (stationaryToBehavioral x_best) y
    have hae_lim : ∀ᵐ ω ∂P, Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) atTop = c₀ := by
      filter_upwards [hae_all, hD, hS] with ω hω_act hωD hωS
      simp only [staticToStationary_apply] at hωD
      have hωS' : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (φ (singleControllerState s₀ ω t) - c₀)) atTop (𝓝 0) := hωS
      have hsum_eq : (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) =
          fun T : ℕ ↦ (if T = 0 then 0 else c₀) +
            ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (φ (singleControllerState s₀ ω t) - c₀) +
              (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
                (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
                  ∑ j : J, y.toProbDist j * r (singleControllerState s₀ ω t) (ω t).1 j)) := by
        ext T
        by_cases hT : T = 0
        · simp [hT]
        · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
          rw [ite_eq_right (fun h ↦ False.elim (hT h))]
          have hstep_eq (t : ℕ) : r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 =
              c₀ + (φ (singleControllerState s₀ ω t) - c₀) +
              (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
                ∑ j : J, y.toProbDist j * r (singleControllerState s₀ ω t) (ω t).1 j) := by
            have hφ_eq : ∑ j : J, y.toProbDist j * r (singleControllerState s₀ ω t) (ω t).1 j =
                φ (singleControllerState s₀ ω t) := by
              rw [hω_act t]; exact hi_best _
            linarith
          rw [Finset.sum_congr rfl fun t _ ↦ hstep_eq t]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_add]
          have hT0 : (T : ℝ)⁻¹ * ((T : ℝ) * c₀) = c₀ := by field_simp [hTpos.ne']
          rw [hT0]; ring
      have htend : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) atTop (𝓝 c₀) := by
        rw [hsum_eq]
        have hif : Tendsto (fun T : ℕ ↦ if T = 0 then (0 : ℝ) else c₀) atTop (𝓝 c₀) :=
          tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ by
            simp [Nat.one_le_iff_ne_zero.mp hT]⟩)
        have hadd := hif.add (hωS'.add hωD)
        rw [add_zero, add_zero] at hadd
        exact hadd
      exact htend.liminf_eq
    calc singleControllerPayoff r s₀ (stationaryToBehavioral x_best) (staticToBehavioral y)
        = ∫ _, c₀ ∂P := integral_congr_ae hae_lim
      _ = c₀ := by simp
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨_, ⟨stationaryToBehavioral x_best, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨σ, -, rfl⟩; exact hupper σ
  · change c₀ ≤ _
    rw [← hlower]
    exact le_csSup ⟨c₀, by rintro _ ⟨σ, -, rfl⟩; exact hupper σ⟩
      ⟨stationaryToBehavioral x_best, Set.mem_univ _, rfl⟩
  · refine csSup_le ⟨_, ⟨x_best, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨x, -, rfl⟩; exact hupper (stationaryToBehavioral x)
  · change c₀ ≤ _
    rw [← hlower]
    exact le_csSup ⟨c₀, by rintro _ ⟨x, -, rfl⟩; exact hupper (stationaryToBehavioral x)⟩
      ⟨x_best, Set.mem_univ _, rfl⟩

/-- The minimax value when Player 2 is restricted to static strategies `PMF J` (against arbitrary
behavioral or stationary Player 1 strategies) equals `staticMinimaxValue r`. -/
theorem singleController_static_minimax_eq {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) :
    sInf ((fun y : PMF J ↦ sSup ((fun σ : BehavioralStrategy I J I ↦
        singleControllerPayoff r s₀ σ (staticToBehavioral y)) '' Set.univ)) '' Set.univ) =
      staticMinimaxValue r ∧
    sInf ((fun y : PMF J ↦ sSup ((fun x : J → PMF I ↦
        singleControllerPayoff r s₀ (stationaryToBehavioral x)
          (staticToBehavioral y)) '' Set.univ)) '' Set.univ) =
      staticMinimaxValue r := by
  have himg1 : ((fun y : PMF J ↦ sSup ((fun σ : BehavioralStrategy I J I ↦
      singleControllerPayoff r s₀ σ (staticToBehavioral y)) '' Set.univ)) '' Set.univ) =
      staticObjective r '' {p : J → ℝ | IsProbDist p} := by
    ext v; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.toProbDist, y.isProbDist_toProbDist,
        (sSup_singleControllerPayoff_staticToBehavioral_eq r s₀ y).1.symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hp.toPMF, ?_⟩
      rw [(sSup_singleControllerPayoff_staticToBehavioral_eq r s₀ hp.toPMF).1, hp.toProbDist_toPMF]
  have himg2 : ((fun y : PMF J ↦ sSup ((fun x : J → PMF I ↦
      singleControllerPayoff r s₀ (stationaryToBehavioral x)
        (staticToBehavioral y)) '' Set.univ)) '' Set.univ) =
      staticObjective r '' {p : J → ℝ | IsProbDist p} := by
    ext v; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.toProbDist, y.isProbDist_toProbDist,
        (sSup_singleControllerPayoff_staticToBehavioral_eq r s₀ y).2.symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hp.toPMF, ?_⟩
      rw [(sSup_singleControllerPayoff_staticToBehavioral_eq r s₀ hp.toPMF).2, hp.toProbDist_toPMF]
  rw [himg1, himg2, staticMinimaxValue_def]
  exact ⟨rfl, rfl⟩

end MinimaxIdentities

/-! ### 3. Non-vacuity and Separation Witnesses -/

section Witnesses

open Finset

/-- Strict stationary-vs-static separation witness on `Fin 2`: a binary-state game where
alternating yields stationary value `0`, whereas every static strategy pays at least `1 / 2`. -/
theorem exists_nontrivial_stationary_lt_static_singleController :
    ∃ r : Fin 2 → Fin 1 → Fin 2 → ℝ,
      flowMinimaxValue r = 0 ∧ staticMinimaxValue r = 1 / 2 ∧
        flowMinimaxValue r < staticMinimaxValue r := by
  let r : Fin 2 → Fin 1 → Fin 2 → ℝ := fun k _ j ↦ if k = j then 1 else 0
  have hflow_le : flowMinimaxValue r ≤ 0 := by
    let p : Fin 3 → Fin 2 := ![0, 1, 0]
    have hp0 : p 0 = p (Fin.last 2) := rfl
    have hρ : IsMarkovFlow (cycleFlow p) := isMarkovFlow_cycle Nat.zero_lt_two hp0
    have hobj : flowObjective r (cycleFlow p) = 0 := by
      simp [flowObjective_def, cycleFlow_apply, Fin.sum_univ_two, p, r]
    exact hobj ▸ flowMinimaxValue_le r hρ
  have hflow_ge : 0 ≤ flowMinimaxValue r := by
    refine le_flowMinimaxValue_of_potential r (fun _ ↦ isProbDist_ite_eq (0 : Fin 1))
      (fun _ ↦ 0) fun k j ↦ ?_
    simp only [sub_zero, add_zero, Fin.sum_univ_one, Fin.isValue]
    by_cases h : k = j <;> simp [r, h]
  have hflow_eq : flowMinimaxValue r = 0 := le_antisymm hflow_le hflow_ge
  have hstat_le : staticMinimaxValue r ≤ 1 / 2 := by
    let y : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hy : IsProbDist y := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [y]⟩
    have hobj : staticObjective r y = 1 / 2 := by
      simp [staticObjective_def, y, r]
    exact hobj ▸ staticMinimaxValue_le r hy
  have hstat_ge : 1 / 2 ≤ staticMinimaxValue r := by
    obtain ⟨y, hy, hy_eq⟩ := exists_isProbDist_eq_staticMinimaxValue r
    rw [← hy_eq, staticObjective_def]
    have hsum : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.sum_eq_one
    have hobj : ∑ k : Fin 2, y k * Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 1 ↦ ∑ j : Fin 2, y j * r k i j) = y 0 ^ 2 + y 1 ^ 2 := by
      simp [Fin.sum_univ_two, r]; ring
    rw [hobj]
    nlinarith [sq_nonneg (y 0 - y 1)]
  have hstat_eq : staticMinimaxValue r = 1 / 2 := le_antisymm hstat_le hstat_ge
  exact ⟨r, hflow_eq, hstat_eq, by linarith⟩

/-- Non-vacuity witness on `Fin 2 × Fin 2`: Matching Pennies repeated without switching costs has
`flowMinimaxValue = 1 / 2`, strictly between `0` and the pure minimax `1`. -/
theorem exists_nontrivial_flowMinimaxValue_witness :
    ∃ r : Fin 2 → Fin 2 → Fin 2 → ℝ,
      flowMinimaxValue r = 1 / 2 ∧
      (∀ _s₀ : Fin 2, 0 < flowMinimaxValue r ∧ flowMinimaxValue r < 1) := by
  let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ i j ↦ if i = j then 1 else 0
  have hle : flowMinimaxValue r ≤ 1 / 2 := by
    let ρ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
    have hρ : IsMarkovFlow ρ := isMarkovFlow_iff.mpr
      ⟨fun _ ↦ by norm_num, by simp [ρ], fun s ↦ by simp [ρ]⟩
    have hobj : flowObjective r ρ = 1 / 2 := by
      rw [flowObjective_def]
      have hrow (k : Fin 2) : Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ ∑ j : Fin 2, ρ (k, j) * r k i j) = 1 / 4 := by
        have h0 : ∑ j : Fin 2, ρ (k, j) * r k 0 j = 1 / 4 := by simp [ρ, r]
        have h1 : ∑ j : Fin 2, ρ (k, j) * r k 1 j = 1 / 4 := by simp [ρ, r]
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> [exact h0.le; exact h1.le]
        · exact h0 ▸ Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, ρ (k, j) * r k i j)
            (Finset.mem_univ (0 : Fin 2))
      simp_rw [hrow]; simp; norm_num
    exact hobj ▸ flowMinimaxValue_le r hρ
  have hge : 1 / 2 ≤ flowMinimaxValue r := by
    refine le_flowMinimaxValue_of_potential r (fun _ ↦ isProbDist_binaryPrior (p := 1 / 2)
      (by norm_num) (by norm_num)) (fun _ ↦ 0) fun k j ↦ ?_
    simp only [sub_zero, add_zero, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]
    fin_cases k <;> fin_cases j <;> norm_num [r]
  have heq : flowMinimaxValue r = 1 / 2 := le_antisymm hle hge
  exact ⟨r, heq, fun _ ↦ ⟨by linarith, by linarith⟩⟩

end Witnesses

end ProbabilityTheory
