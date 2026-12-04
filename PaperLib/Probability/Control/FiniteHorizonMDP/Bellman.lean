module

public import PaperLib.Probability.Control.FiniteHorizonMDP.Trajectory

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# Backward Dynamic Programming and Bellman Optimality for Finite-Horizon MDPs

This module defines backward dynamic programming policy evaluation `policyEval`, regular MDPs
`IsRegularMDP`, backward Bellman optimality value functions `bellmanValue`, state-action
value functions `bellmanQ`, and greedy Markov policies `IsBellmanGreedyPolicy`, and proves backward
dynamic programming optimality over deterministic Markov policies, mixed Markov policies, and
causal history-dependent policies.

## Main declarations

- `ProbabilityTheory.policyEval`, `ProbabilityTheory.policyEval_last`,
  `ProbabilityTheory.policyEval_castSucc`, `ProbabilityTheory.measurable_policyEval`,
  `ProbabilityTheory.bounded_policyEval`, `ProbabilityTheory.policyEval_zero_eq_expectedTrajCost`.
- `ProbabilityTheory.IsBellmanGreedyPolicy`, `ProbabilityTheory.isBellmanGreedyPolicy_iff`,
  `ProbabilityTheory.IsRegularMDP`, `ProbabilityTheory.IsRegularMDP.tail`,
  `ProbabilityTheory.IsRegularMDP.withCosts`.
- `ProbabilityTheory.bellmanValue`, `ProbabilityTheory.bellmanValue_last`,
  `ProbabilityTheory.bellmanQ`, `ProbabilityTheory.bellmanValue_castSucc`,
  `ProbabilityTheory.bellmanValue_castSucc_eq_caratheodoryMinVal`,
  `ProbabilityTheory.measurable_bellmanValue`, `ProbabilityTheory.bounded_bellmanValue`,
  `ProbabilityTheory.measurable_bellmanQ`, `ProbabilityTheory.continuous_bellmanQ`.
- `ProbabilityTheory.bellmanValue_le_bellmanQ`,
  `ProbabilityTheory.exists_isGreedyPolicy_bellmanValue`,
  `ProbabilityTheory.policyEval_eq_bellmanValue_of_isGreedyPolicy`,
  `ProbabilityTheory.bellmanValue_le_policyEval`,
  `ProbabilityTheory.bellmanValue_zero_le_expectedTrajCost`,
  `ProbabilityTheory.expectedTrajCost_eq_bellmanValue_of_isGreedyPolicy`,
  `ProbabilityTheory.bellmanValue_zero_le_expectedMixedCost`,
  `ProbabilityTheory.bellmanValue_zero_le_expectedCausalCost`.
-/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace ProbabilityTheory

section BellmanOptimality

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Backward dynamic programming policy evaluation $J_k^\pi(x)$ for $k \in \mathrm{Fin}(N + 1)$
under deterministic Markov policy $\pi$. -/
noncomputable def policyEval :
    ∀ {N : ℕ}, KernelMDP X U N → DetMarkovPolicy X U N → Fin (N + 1) → X → ℝ
  | 0, M, _, _ => M.terminalCost
  | _ + 1, M, π, k => Fin.cases
      (fun x ↦ M.stageCost 0 x (π.act 0 x) +
        ∫ y, policyEval M.tail π.tail 0 y ∂(M.kernel (x, π.act 0 x)))
      (policyEval M.tail π.tail) k

private lemma policyEval_succ {N : ℕ} (M : KernelMDP X U (N + 1))
    (π : DetMarkovPolicy X U (N + 1)) (k : Fin (N + 1)) :
    policyEval M π k.succ = policyEval M.tail π.tail k := rfl

@[simp] theorem policyEval_last :
    ∀ {N : ℕ} (M : KernelMDP X U N) (π : DetMarkovPolicy X U N) (x : X),
      policyEval M π (Fin.last N) x = M.terminalCost x
  | 0, _, _, _ => rfl
  | N + 1, M, π, x => by
      have h_last : Fin.last (N + 1) = (Fin.last N).succ := rfl
      rw [h_last, policyEval_succ, policyEval_last M.tail π.tail x,
        KernelMDP.tail_terminalCost]

theorem policyEval_castSucc :
    ∀ {N : ℕ} (M : KernelMDP X U N) (π : DetMarkovPolicy X U N) (k : Fin N) (x : X),
      policyEval M π k.castSucc x =
        M.stageCost k x (π.act k x) + ∫ y, policyEval M π k.succ y ∂(M.kernel (x, π.act k x))
  | 0, _, _, k, _ => k.elim0
  | _ + 1, M, π, k, x => by
      cases k using Fin.cases with
      | zero => rfl
      | succ j =>
          have h_cs : j.succ.castSucc = j.castSucc.succ := rfl
          rw [h_cs, policyEval_succ, policyEval_castSucc M.tail π.tail j x,
            KernelMDP.tail_stageCost, DetMarkovPolicy.tail_act,
            KernelMDP.tail_kernel, policyEval_succ]

theorem measurable_policyEval [TopologicalSpace U] [SecondCountableTopology U]
    [PseudoMetrizableSpace U] [BorelSpace U] :
    ∀ {N : ℕ} (M : KernelMDP X U N), (∀ k x, Continuous (M.stageCost k x)) →
      ∀ (π : DetMarkovPolicy X U N) (k : Fin (N + 1)), Measurable (policyEval M π k)
  | 0, M, _, _, _ => M.measurable_terminalCost
  | _ + 1, M, h_cont, π, k => by
      have h_tail := measurable_policyEval M.tail (fun j x ↦ h_cont j.succ x) π.tail
      cases k using Fin.cases with
      | zero =>
          refine (measurable_caratheodory_comp (M.measurable_stageCost 0) (h_cont 0)
            (π.measurable_act 0)).add ?_
          exact ((h_tail 0).stronglyMeasurable.integral_kernel).measurable.comp
            (measurable_id.prodMk (π.measurable_act 0))
      | succ j => rw [policyEval_succ]; exact h_tail j

theorem bounded_policyEval :
    ∀ {N : ℕ} (M : KernelMDP X U N),
      (∀ k, ∃ C : ℝ, ∀ x u, |M.stageCost k x u| ≤ C) →
      (∃ C : ℝ, ∀ x, |M.terminalCost x| ≤ C) →
      ∀ (π : DetMarkovPolicy X U N), ∃ C : ℝ, ∀ k x, |policyEval M π k x| ≤ C
  | 0, M, _, h_term, _ => by obtain ⟨C, hC⟩ := h_term; exact ⟨C, fun _ x ↦ hC x⟩
  | _ + 1, M, h_stage, h_term, π => by
      obtain ⟨C_tail, hC_tail⟩ := bounded_policyEval M.tail (fun k ↦ h_stage k.succ) h_term π.tail
      obtain ⟨C₀, hC₀⟩ := h_stage 0
      refine ⟨max (C₀ + max C_tail 0) (max C_tail 0), fun k x ↦ ?_⟩
      cases k using Fin.cases with
      | zero => exact (abs_add_le _ _).trans ((add_le_add (hC₀ x (π.act 0 x))
          (abs_integral_le_of_bounded _ (hC_tail 0))).trans (le_max_left _ _))
      | succ j => exact (hC_tail j x).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem policyEval_zero_eq_expectedTrajCost [TopologicalSpace U] [SecondCountableTopology U]
    [PseudoMetrizableSpace U] [BorelSpace U] :
    ∀ {N : ℕ} (M : KernelMDP X U N), (∀ k x, Continuous (M.stageCost k x)) →
      (∀ k, ∃ C : ℝ, ∀ x u, |M.stageCost k x u| ≤ C) →
      (∃ C : ℝ, ∀ x, |M.terminalCost x| ≤ C) →
      ∀ (π : DetMarkovPolicy X U N) (x₀ : X), policyEval M π 0 x₀ = expectedTrajCost M π x₀
  | 0, M, _, _, _, π, x₀ => by
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0, policyEval_last, expectedTrajCost_zero]
  | _ + 1, M, h_cont, h_stage_bdd, h_term_bdd, π, x₀ => by
      rw [expectedTrajCost_succ M h_cont h_stage_bdd h_term_bdd π x₀]
      simp_rw [← policyEval_zero_eq_expectedTrajCost M.tail (fun k x ↦ h_cont k.succ x)
        (fun k ↦ h_stage_bdd k.succ) h_term_bdd π.tail]; rfl

/-- Predicate asserting that deterministic Markov policy $\pi$ attains the pointwise Bellman
infimum with respect to value tuple $J_{0:N}$ at every step and state. -/
def IsBellmanGreedyPolicy {N : ℕ} (M : KernelMDP X U N) (J : Fin (N + 1) → X → ℝ)
    (π : DetMarkovPolicy X U N) : Prop :=
  ∀ (k : Fin N) (x : X),
    M.stageCost k x (π.act k x) + ∫ y, J k.succ y ∂(M.kernel (x, π.act k x)) =
      sInf (Set.range fun u : U ↦ M.stageCost k x u + ∫ y, J k.succ y ∂(M.kernel (x, u)))

@[simp, grind =] lemma isBellmanGreedyPolicy_iff {N : ℕ} (M : KernelMDP X U N)
    (J : Fin (N + 1) → X → ℝ) (π : DetMarkovPolicy X U N) : IsBellmanGreedyPolicy M J π ↔
      ∀ (k : Fin N) (x : X),
        M.stageCost k x (π.act k x) + ∫ y, J k.succ y ∂(M.kernel (x, π.act k x)) =
          sInf (Set.range fun u : U ↦ M.stageCost k x u + ∫ y, J k.succ y ∂(M.kernel (x, u))) :=
  Iff.rfl

section RegularBellman

variable [TopologicalSpace U]

/-- Carathéodory and setwise continuity regularity hypotheses for a finite-horizon MDP with
topological action space $U$. -/
class IsRegularMDP {N : ℕ} (M : KernelMDP X U N) : Prop where
  stageCost_continuous : ∀ k x, Continuous (M.stageCost k x)
  kernel_setwise_continuous : ∀ x s, MeasurableSet s → Continuous fun u ↦ (M.kernel (x, u)).real s
  stageCost_bounded : ∀ k, ∃ C : ℝ, ∀ x u, |M.stageCost k x u| ≤ C
  terminalCost_bounded : ∃ C : ℝ, ∀ x, |M.terminalCost x| ≤ C

instance IsRegularMDP.tail {N : ℕ} (M : KernelMDP X U (N + 1)) [hM : IsRegularMDP M] :
    IsRegularMDP M.tail where
  stageCost_continuous := fun k x ↦ hM.stageCost_continuous k.succ x
  kernel_setwise_continuous := hM.kernel_setwise_continuous
  stageCost_bounded := fun k ↦ hM.stageCost_bounded k.succ
  terminalCost_bounded := hM.terminalCost_bounded

lemma IsRegularMDP.withCosts {N : ℕ} (M : KernelMDP X U N) [hM : IsRegularMDP M]
    (stageCost' : Fin N → X → U → ℝ) (terminalCost' : X → ℝ)
    (h_stage_meas : ∀ k u, Measurable fun x ↦ stageCost' k x u)
    (h_term_meas : Measurable terminalCost')
    (h_stage_cont : ∀ k x, Continuous (stageCost' k x))
    (h_stage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |stageCost' k x u| ≤ C)
    (h_term_bdd : ∃ C : ℝ, ∀ x, |terminalCost' x| ≤ C) :
    IsRegularMDP (M.withCosts stageCost' terminalCost' h_stage_meas h_term_meas) where
  stageCost_continuous := h_stage_cont
  kernel_setwise_continuous := hM.kernel_setwise_continuous
  stageCost_bounded := h_stage_bdd
  terminalCost_bounded := h_term_bdd

/-- Backward Bellman optimality value functions $J_k^\star(x)$ for $k \in \mathrm{Fin}(N + 1)$. -/
noncomputable def bellmanValue :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M], Fin (N + 1) → X → ℝ
  | 0, M, _, _ => M.terminalCost
  | _ + 1, M, _, k => Fin.cases
      (fun x ↦ sInf (Set.range fun u : U ↦
        M.stageCost 0 x u + ∫ y, bellmanValue M.tail 0 y ∂(M.kernel (x, u))))
      (bellmanValue M.tail) k

private lemma bellmanValue_succ {N : ℕ} (M : KernelMDP X U (N + 1)) [IsRegularMDP M]
    (k : Fin (N + 1)) : bellmanValue M k.succ = bellmanValue M.tail k := rfl

@[simp] theorem bellmanValue_last :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (x : X),
      bellmanValue M (Fin.last N) x = M.terminalCost x
  | 0, _, _, _ => rfl
  | N + 1, M, _, x => by
      have h_last : Fin.last (N + 1) = (Fin.last N).succ := rfl
      rw [h_last, bellmanValue_succ, bellmanValue_last M.tail x,
        KernelMDP.tail_terminalCost]

/-- Optimal state-action value function $Q_k^\star(x, u) = \ell_k(x, u) + \int J_{k+1}^\star(y)\,
T(dy \mid x, u)$. -/
noncomputable def bellmanQ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (k : Fin N) (x : X) (u : U) : ℝ :=
  M.stageCost k x u + ∫ y, bellmanValue M k.succ y ∂(M.kernel (x, u))

lemma bellmanQ_def {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (k : Fin N) (x : X) (u : U) :
    bellmanQ M k x u = M.stageCost k x u + ∫ y, bellmanValue M k.succ y ∂(M.kernel (x, u)) := rfl

private lemma bellmanQ_succ {N : ℕ} (M : KernelMDP X U (N + 1)) [IsRegularMDP M]
    (k : Fin N) (x : X) (u : U) : bellmanQ M k.succ x u = bellmanQ M.tail k x u := rfl

theorem bellmanValue_castSucc :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (k : Fin N) (x : X),
      bellmanValue M k.castSucc x = sInf (Set.range (bellmanQ M k x))
  | 0, _, _, k, _ => k.elim0
  | _ + 1, M, _, k, x => by
      cases k using Fin.cases with
      | zero => rfl
      | succ j =>
          have h_cs : j.succ.castSucc = j.castSucc.succ := rfl
          rw [h_cs, bellmanValue_succ, bellmanValue_castSucc M.tail j x]; rfl

theorem bellmanValue_castSucc_eq_caratheodoryMinVal {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (k : Fin N) (x : X) :
    bellmanValue M k.castSucc x = caratheodoryMinVal (bellmanQ M k) x :=
  bellmanValue_castSucc M k x

lemma isGreedyPolicy_bellmanValue_iff {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (π : DetMarkovPolicy X U N) :
    IsBellmanGreedyPolicy M (bellmanValue M) π ↔
      ∀ (k : Fin N) (x : X), bellmanQ M k x (π.act k x) = bellmanValue M k.castSucc x := by
  simp only [isBellmanGreedyPolicy_iff, bellmanValue_castSucc]; rfl

private lemma isGreedyPolicy_tail {N : ℕ} (M : KernelMDP X U (N + 1)) [IsRegularMDP M]
    {π : DetMarkovPolicy X U (N + 1)} (hπ : IsBellmanGreedyPolicy M (bellmanValue M) π) :
    IsBellmanGreedyPolicy M.tail (bellmanValue M.tail) π.tail := by
  rw [isGreedyPolicy_bellmanValue_iff] at hπ ⊢
  intro k x; simpa [bellmanQ_succ, bellmanValue_succ] using hπ k.succ x

theorem policyEval_eq_bellmanValue_of_isGreedyPolicy :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
      {π : DetMarkovPolicy X U N} (_ : IsBellmanGreedyPolicy M (bellmanValue M) π)
      (k : Fin (N + 1)) (x : X), policyEval M π k x = bellmanValue M k x
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, M, _, π, hπ, k, x => by
      have h_ih := policyEval_eq_bellmanValue_of_isGreedyPolicy M.tail (isGreedyPolicy_tail M hπ)
      cases k using Fin.cases with
      | zero =>
          change M.stageCost 0 x (π.act 0 x) +
            ∫ y, policyEval M.tail π.tail 0 y ∂(M.kernel (x, π.act 0 x)) = _
          simp_rw [h_ih 0]; exact ((isGreedyPolicy_bellmanValue_iff M π).mp hπ) 0 x
      | succ j => rw [policyEval_succ, bellmanValue_succ]; exact h_ih j x

private lemma bellmanValue_measurable_and_bounded [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M],
      (∀ k, Measurable (bellmanValue M k)) ∧ ∃ C : ℝ, ∀ k x, |bellmanValue M k x| ≤ C
  | 0, M, hM => by
      obtain ⟨C, hC⟩ := hM.terminalCost_bounded
      exact ⟨fun _ ↦ M.measurable_terminalCost, ⟨C, fun _ x ↦ hC x⟩⟩
  | N + 1, M, hM => by
      obtain ⟨h_tail_meas, C_tail, hC_tail⟩ := bellmanValue_measurable_and_bounded M.tail
      obtain ⟨C₀, hC₀⟩ := hM.stageCost_bounded 0
      let Q₀ : X → U → ℝ := bellmanQ M 0
      have hQ₀_meas : ∀ u, Measurable fun x ↦ Q₀ x u := fun u ↦ (M.measurable_stageCost 0 u).add
        (((h_tail_meas 0).stronglyMeasurable.integral_kernel).measurable.comp
          (measurable_id.prodMk measurable_const))
      have hQ₀_cont : ∀ x, Continuous (Q₀ x) := fun x ↦ (hM.stageCost_continuous 0 x).add
        (continuous_integral_of_setwise_continuous (fun u ↦ M.kernel (x, u))
          (hM.kernel_setwise_continuous x) (h_tail_meas 0) ⟨C_tail, hC_tail 0⟩)
      have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
      have hV₀_meas : Measurable (bellmanValue M 0) := by
        have h_eq : bellmanValue M 0 = caratheodoryMinVal Q₀ :=
          funext fun x ↦ h0 ▸ bellmanValue_castSucc_eq_caratheodoryMinVal M 0 x
        rw [h_eq]; exact measurable_caratheodoryMinVal Q₀ hQ₀_meas hQ₀_cont
      have hQ₀_bdd : ∀ x u, |Q₀ x u| ≤ C₀ + max C_tail 0 := fun x u ↦
        (abs_add_le _ _).trans (add_le_add (hC₀ x u) (abs_integral_le_of_bounded _ (hC_tail 0)))
      have hV₀_bdd : ∀ x, |bellmanValue M 0 x| ≤ C₀ + max C_tail 0 := fun x ↦ by
        rw [h0, bellmanValue_castSucc_eq_caratheodoryMinVal M 0 x]
        refine abs_le.mpr ⟨le_csInf (Set.range_nonempty (Q₀ x)) ?_, ?_⟩
        · rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hQ₀_bdd x u)).1
        · let u₀ : U := Classical.arbitrary U
          exact (caratheodoryMinVal_le Q₀ hQ₀_cont x u₀).trans (abs_le.mp (hQ₀_bdd x u₀)).2
      refine ⟨Fin.cases hV₀_meas h_tail_meas,
        ⟨max (C₀ + max C_tail 0) C_tail, fun k x ↦ ?_⟩⟩
      cases k using Fin.cases with
      | zero => exact (hV₀_bdd x).trans (le_max_left _ _)
      | succ j => exact (hC_tail j x).trans (le_max_right _ _)

theorem measurable_bellmanValue [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (k : Fin (N + 1)) :
    Measurable (bellmanValue M k) := (bellmanValue_measurable_and_bounded M).1 k

theorem bounded_bellmanValue [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] :
    ∃ C : ℝ, ∀ k x, |bellmanValue M k x| ≤ C := (bellmanValue_measurable_and_bounded M).2

theorem measurable_bellmanQ [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (k : Fin N) (u : U) :
    Measurable fun x ↦ bellmanQ M k x u :=
  (M.measurable_stageCost k u).add
    (((measurable_bellmanValue M k.succ).stronglyMeasurable.integral_kernel).measurable.comp
      (measurable_id.prodMk measurable_const))

theorem continuous_bellmanQ [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    {N : ℕ} (M : KernelMDP X U N) [hM : IsRegularMDP M] (k : Fin N) (x : X) :
    Continuous (bellmanQ M k x) := by
  obtain ⟨C, hC⟩ := bounded_bellmanValue M
  exact (hM.stageCost_continuous k x).add
    (continuous_integral_of_setwise_continuous (fun u ↦ M.kernel (x, u))
      (hM.kernel_setwise_continuous x) (measurable_bellmanValue M k.succ) ⟨C, hC k.succ⟩)

theorem bellmanValue_le_bellmanQ [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
    {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (k : Fin N) (x : X) (u : U) :
    bellmanValue M k.castSucc x ≤ bellmanQ M k x u := by
  rw [bellmanValue_castSucc_eq_caratheodoryMinVal]
  exact caratheodoryMinVal_le (bellmanQ M k) (continuous_bellmanQ M k) x u

theorem exists_isGreedyPolicy_bellmanValue [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] :
    ∃ π : DetMarkovPolicy X U N, IsBellmanGreedyPolicy M (bellmanValue M) π := by
  let μ : Fin N → X → U := fun k ↦
    caratheodorySelector (bellmanQ M k) (measurable_bellmanQ M k) (continuous_bellmanQ M k)
  refine ⟨⟨μ, fun k ↦ measurable_caratheodorySelector _ _ _⟩, ?_⟩
  rw [isGreedyPolicy_bellmanValue_iff]
  intro k x
  rw [bellmanValue_castSucc_eq_caratheodoryMinVal]
  exact caratheodorySelector_spec (bellmanQ M k)
    (measurable_bellmanQ M k) (continuous_bellmanQ M k) x

theorem bellmanValue_le_policyEval [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U] :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
      (π : DetMarkovPolicy X U N) (k : Fin (N + 1)) (x : X),
      bellmanValue M k x ≤ policyEval M π k x
  | 0, _, _, _, _, _ => le_rfl
  | N + 1, M, hM, π, k, x => by
      have h_ih := bellmanValue_le_policyEval M.tail π.tail
      cases k using Fin.cases with
      | zero =>
          have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
          rw [h0]
          refine (bellmanValue_le_bellmanQ M 0 x (π.act 0 x)).trans ?_
          rw [bellmanQ_def, policyEval_castSucc, bellmanValue_succ, policyEval_succ]
          refine add_le_add le_rfl (integral_mono (μ := M.kernel (x, π.act 0 x)) ?_ ?_ (h_ih 0))
          · obtain ⟨C, hC⟩ := bounded_bellmanValue M.tail
            exact integrable_of_bounded_measurable _ (measurable_bellmanValue M.tail 0) ⟨C, hC 0⟩
          · obtain ⟨C, hC⟩ := bounded_policyEval M.tail (fun j ↦ hM.stageCost_bounded j.succ)
              hM.terminalCost_bounded π.tail
            exact integrable_of_bounded_measurable _
              (measurable_policyEval M.tail (fun j y ↦ hM.stageCost_continuous j.succ y) π.tail 0)
              ⟨C, hC 0⟩
      | succ j => rw [bellmanValue_succ, policyEval_succ]; exact h_ih j x

theorem bellmanValue_zero_le_expectedTrajCost [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] {N : ℕ} (M : KernelMDP X U N) [hM : IsRegularMDP M]
    (π : DetMarkovPolicy X U N) (x₀ : X) :
    bellmanValue M 0 x₀ ≤ expectedTrajCost M π x₀ := by
  rw [← policyEval_zero_eq_expectedTrajCost M hM.stageCost_continuous
    hM.stageCost_bounded hM.terminalCost_bounded π x₀]
  exact bellmanValue_le_policyEval M π 0 x₀

theorem expectedTrajCost_eq_bellmanValue_of_isGreedyPolicy [PolishSpace U] [BorelSpace U] {N : ℕ}
    (M : KernelMDP X U N) [hM : IsRegularMDP M] {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M (bellmanValue M) π) (x₀ : X) :
    expectedTrajCost M π x₀ = bellmanValue M 0 x₀ := by
  rw [← policyEval_zero_eq_expectedTrajCost M hM.stageCost_continuous
    hM.stageCost_bounded hM.terminalCost_bounded π x₀]
  exact policyEval_eq_bellmanValue_of_isGreedyPolicy M hπ 0 x₀

theorem bellmanValue_zero_le_expectedMixedCost [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] {N : ℕ} (M : KernelMDP X U N) [hM : IsRegularMDP M]
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N)) (x₀ : X) :
    bellmanValue M 0 x₀ ≤ expectedMixedCost M ν x₀ := by
  let _ := trajMeasurableSpace M.kernel N
  rw [expectedMixedCost_eq_integral M hM.stageCost_continuous
    hM.stageCost_bounded hM.terminalCost_bounded ν x₀]
  have h_int_traj : Integrable (fun π ↦ expectedTrajCost M π x₀) ν.law :=
    integrable_integral_trajKernel M.kernel ν x₀
      (integrable_of_bounded_measurable _ (measurable_trajCostIntegrand M hM.stageCost_continuous)
        (bounded_trajCostIntegrand M hM.stageCost_bounded hM.terminalCost_bounded))
  simpa using integral_mono (integrable_const (bellmanValue M 0 x₀)) h_int_traj
    (fun π ↦ bellmanValue_zero_le_expectedTrajCost M π x₀)

theorem bellmanValue_zero_le_expectedCausalCost [PolishSpace U] [CompactSpace U] [Nonempty U]
    [BorelSpace U] :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
      (π : CausalPolicy X U N) (x₀ : X), bellmanValue M 0 x₀ ≤ expectedCausalCost M π x₀
  | 0, M, _, π, x₀ => by
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0, bellmanValue_last, expectedCausalCost_def, causalTrajKernel_zero]
      have h_eq : M.terminalCost x₀ =
          ∫ ω : (Fin 0 → X × U) × X, M.terminalCost ω.2
            ∂(Measure.dirac ((Fin.elim0 : Fin 0 → X × U), x₀)) :=
        (integral_dirac' (fun ω ↦ M.terminalCost ω.2) ((Fin.elim0 : Fin 0 → X × U), x₀)
          (M.measurable_terminalCost.comp measurable_snd).stronglyMeasurable).symm
      rw [h_eq]; simp
  | N + 1, M, hM, π, x₀ => by
      rw [expectedCausalCost_def, integral_causalTrajKernel_succ M.kernel π x₀
        (measurable_trajCostIntegrand M hM.stageCost_continuous)
        (bounded_trajCostIntegrand M hM.stageCost_bounded hM.terminalCost_bounded)]
      simp_rw [integral_trajCost_cons M hM.stageCost_continuous
        hM.stageCost_bounded hM.terminalCost_bounded _ x₀ _]
      obtain ⟨C_tail, hC_tail⟩ := bounded_trajCostIntegrand M.tail
        (fun k ↦ hM.stageCost_bounded k.succ) hM.terminalCost_bounded
      have h_tail_meas : Measurable fun x₁ ↦ expectedCausalCost M.tail (π.tail x₀) x₁ :=
        ((measurable_trajCostIntegrand M.tail
          fun k x ↦ hM.stageCost_continuous k.succ x).stronglyMeasurable.integral_kernel).measurable
      have h_tail_bdd : ∃ C : ℝ, ∀ x₁, |expectedCausalCost M.tail (π.tail x₀) x₁| ≤ C :=
        ⟨max C_tail 0, fun x₁ ↦ abs_integral_le_of_bounded _ hC_tail⟩
      have h_pull : ∀ u₀, (∫ x₁, (M.stageCost 0 x₀ u₀ + expectedCausalCost M.tail (π.tail x₀) x₁)
          ∂(M.kernel (x₀, u₀))) =
          M.stageCost 0 x₀ u₀ +
            ∫ x₁, expectedCausalCost M.tail (π.tail x₀) x₁ ∂(M.kernel (x₀, u₀)) := fun u₀ ↦ by
        rw [integral_add (integrable_const _)
          (integrable_of_bounded_measurable _ h_tail_meas h_tail_bdd),
          MeasureTheory.integral_const]; simp
      change bellmanValue M 0 x₀ ≤ ∫ u₀, (∫ x₁, (M.stageCost 0 x₀ u₀ +
        expectedCausalCost M.tail (π.tail x₀) x₁) ∂(M.kernel (x₀, u₀)))
        ∂(π.actKernel 0 (fun _ ↦ x₀))
      simp_rw [h_pull]
      have h_mid : ∀ u₀, bellmanValue M 0 x₀ ≤ M.stageCost 0 x₀ u₀ +
          ∫ x₁, expectedCausalCost M.tail (π.tail x₀) x₁ ∂(M.kernel (x₀, u₀)) := fun u₀ ↦ by
        have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
        refine (h0 ▸ bellmanValue_le_bellmanQ M 0 x₀ u₀).trans ?_
        rw [bellmanQ_def, bellmanValue_succ]
        refine add_le_add le_rfl (integral_mono (μ := M.kernel (x₀, u₀)) ?_ ?_
          (bellmanValue_zero_le_expectedCausalCost M.tail (π.tail x₀)))
        · obtain ⟨C_v, hC_v⟩ := bounded_bellmanValue M.tail
          exact integrable_of_bounded_measurable _ (measurable_bellmanValue M.tail 0) ⟨C_v, hC_v 0⟩
        · exact integrable_of_bounded_measurable _ h_tail_meas h_tail_bdd
      have h_outer_meas : Measurable fun u₀ : U ↦ M.stageCost 0 x₀ u₀ +
          ∫ x₁, expectedCausalCost M.tail (π.tail x₀) x₁ ∂(M.kernel (x₀, u₀)) :=
        (hM.stageCost_continuous 0 x₀).measurable.add
          ((h_tail_meas.stronglyMeasurable.integral_kernel).measurable.comp
            (measurable_const.prodMk measurable_id))
      obtain ⟨C₀, hC₀⟩ := hM.stageCost_bounded 0
      obtain ⟨C_oc, hC_oc⟩ := h_tail_bdd
      have h_outer_int := integrable_of_bounded_measurable (π.actKernel 0 (fun _ ↦ x₀))
        h_outer_meas ⟨C₀ + max C_oc 0, fun u₀ ↦ (abs_add_le _ _).trans
          (add_le_add (hC₀ x₀ u₀) (abs_integral_le_of_bounded _ hC_oc))⟩
      simpa only [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul] using
        integral_mono (integrable_const (bellmanValue M 0 x₀)) h_outer_int h_mid

end RegularBellman

end BellmanOptimality

end ProbabilityTheory
