module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.ParametricLP

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Instances.Matrix

/-!
# Constrained Finite Unichain Markov Decision Processes and Beutler–Ross Randomization

Lagrangian duality and optimal policy structure for finite-state, finite-action constrained
average-cost Markov decision processes (CMDPs) under the unichain hypothesis `IsUnichainMDP P`,
with objective cost `c : S → A → ℝ`, single average constraint cost `u : S → A → ℝ`, and budget
`ν : ℝ` (Beutler & Ross 1985):

1. **Policy convex mixtures, total average-cost functional, and continuity**: convex policy
   mixtures `stochasticPolicyMix π₀ π₁ q = (1 - q) • π₀ + q • π₁`, totalized shifted-inverse
   average cost `policyAverageCostTotal P u π` agreeing with `policyAverageCost` on unichains, and
   continuity of `q ↦ policyAverageCostTotal P u (stochasticPolicyMix π₀ π₁ q)` on `[0, 1]` via
   matrix-inverse continuity (`ContinuousAt.matrix_inv`) and `IsUnichain.isUnit_one_sub_add_ones`.
2. **Lagrangian weak duality, complementary slackness, and monotonicity**: weak duality over both
   stationary randomized policies (`cmdpWeakDuality_stationary`) and nonstationary Markov strategies
   satisfying a `Filter.limsup` constraint (`cmdpWeakDuality_markovStrategy`), optimality and dual
   maximality from Lagrangian complementary slackness
   (`policyAverageCost_le_of_lagrangian_optimal_eq`), and antitonicity of optimal constraint usage
   in the Lagrange multiplier (`policyAverageCost_antitone_of_lagrangian_optimal`).
3. **Everywhere-greedy modification, strong duality, and Beutler–Ross randomization**:
   `modifyOffClosedClass` turns any `c`-optimal deterministic policy into an everywhere-greedy
   deterministic policy preserving the stationary distribution, closed class, and every average
   cost; convex mixtures of two everywhere-greedy policies remain optimal for all `q ∈ [0, 1]`;
   feasibility implies Lagrangian strong duality (`unichain_cmdp_strong_duality`) and existence of
   either an unconstrained-optimal feasible deterministic rule (`λ* = 0`) or two `λ*`-optimal
   deterministic rules differing at **at most one state**
   (`beutler_ross_single_state_randomization`, `beutler_ross_two_policy_randomization`) whose
   mixture attains `g_u = ν` and CMDP optimality.
4. **Sharp `[Nontrivial]` `Fin 2 × Bool` witnesses on `absorbentUnichainMDP`**: positive witness at
   `ν = 1 / 2` attaining optimal value `1 / 2` at `λ* = 1`, `q* = 1 / 2` and strictly separating
   randomized CMDP optimality from every feasible deterministic policy (`g_c = 1`), and an
   infeasibility / dual-unboundedness witness at `ν = -1`.

## Main declarations

* `ProbabilityTheory.stochasticPolicyMix`,
  `ProbabilityTheory.isStochasticMatrix_stochasticPolicyMix`,
  `ProbabilityTheory.policyAverageCostTotal`,
  `ProbabilityTheory.policyAverageCostTotal_eq_policyAverageCost`,
  `ProbabilityTheory.continuousOn_policyAverageCostTotal_stochasticPolicyMix`.
* `ProbabilityTheory.cmdpWeakDuality_stationary`,
  `ProbabilityTheory.cmdpWeakDuality_markovStrategy`,
  `ProbabilityTheory.policyAverageCost_le_of_lagrangian_optimal_eq`,
  `ProbabilityTheory.policyAverageCost_antitone_of_lagrangian_optimal`.
* `ProbabilityTheory.modifyOffClosedClass`,
  `ProbabilityTheory.policyStationary_modifyOffClosedClass`,
  `ProbabilityTheory.policyAverageCost_modifyOffClosedClass`,
  `ProbabilityTheory.uniqueClosedClass_modifyOffClosedClass`,
  `ProbabilityTheory.bellmanEq_modifyOffClosedClass`,
  `ProbabilityTheory.policyAverageCost_stochasticPolicyMix_eq_optimalAverageCost`.
* `ProbabilityTheory.beutler_ross_single_state_randomization`,
  `ProbabilityTheory.beutler_ross_two_policy_randomization`,
  `ProbabilityTheory.unichain_cmdp_strong_duality`,
  `ProbabilityTheory.cmdp_optimal_of_greedy_feasible`.
* `ProbabilityTheory.absorbentUnichainMDP_cmdp_witness`,
  `ProbabilityTheory.absorbentUnichainMDP_cmdp_infeasible_witness`.
-/

public section

open Filter Finset ProbabilityTheory Topology
open scoped BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### Part 1: Policy Convex Mixtures and Totalized Average-Cost Continuity -/

section PolicyConvexMix

variable {S A : Type*}

/-- Convex mixture `(1 - q) • π₀ + q • π₁` of two policy matrices `π₀, π₁ : Matrix S A ℝ`
with mixing parameter `q : ℝ`. -/
def stochasticPolicyMix (π₀ π₁ : Matrix S A ℝ) (q : ℝ) : Matrix S A ℝ :=
  (1 - q) • π₀ + q • π₁

/-- Definitional equality for `ProbabilityTheory.stochasticPolicyMix`. -/
lemma stochasticPolicyMix_def (π₀ π₁ : Matrix S A ℝ) (q : ℝ) :
    stochasticPolicyMix π₀ π₁ q = (1 - q) • π₀ + q • π₁ := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.stochasticPolicyMix`. -/
@[simp, grind =]
lemma stochasticPolicyMix_apply (π₀ π₁ : Matrix S A ℝ) (q : ℝ) (s : S) (a : A) :
    stochasticPolicyMix π₀ π₁ q s a = (1 - q) * π₀ s a + q * π₁ s a := (rfl)

/-- At `q = 0`, `stochasticPolicyMix π₀ π₁ 0` reduces to `π₀`. -/
lemma stochasticPolicyMix_zero (π₀ π₁ : Matrix S A ℝ) :
    stochasticPolicyMix π₀ π₁ 0 = π₀ := by
  ext s a
  simp

/-- At `q = 1`, `stochasticPolicyMix π₀ π₁ 1` reduces to `π₁`. -/
lemma stochasticPolicyMix_one (π₀ π₁ : Matrix S A ℝ) :
    stochasticPolicyMix π₀ π₁ 1 = π₁ := by
  ext s a
  simp

variable [Fintype A]

/-- Convex combinations of row-stochastic policy matrices with `q ∈ [0, 1]` are row-stochastic.
-/
theorem isStochasticMatrix_stochasticPolicyMix {π₀ π₁ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) (hπ₁ : IsStochasticMatrix π₁) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (stochasticPolicyMix π₀ π₁ q) := by
  rw [isStochasticMatrix_iff]
  have hq0 : 0 ≤ q := hq.1
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [stochasticPolicyMix_apply]
    exact add_nonneg (mul_nonneg h1q (hπ₀.nonneg s a)) (mul_nonneg hq0 (hπ₁.nonneg s a))
  · simp_rw [stochasticPolicyMix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      hπ₀.row_sum s, hπ₁.row_sum s]
    ring

/-- Affine linearity of the induced transition matrix under `stochasticPolicyMix`. -/
theorem mdpPolicyTransitionMatrix_stochasticPolicyMix (P : S → A → S → ℝ)
    (π₀ π₁ : Matrix S A ℝ) (q : ℝ) :
    mdpPolicyTransitionMatrix P (stochasticPolicyMix π₀ π₁ q) =
      (1 - q) • mdpPolicyTransitionMatrix P π₀ + q • mdpPolicyTransitionMatrix P π₁ := by
  ext s s'
  simp only [mdpPolicyTransitionMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    stochasticPolicyMix_apply]
  have hterm (a : A) :
      P s a s' * ((1 - q) * π₀ s a + q * π₁ s a) =
        (1 - q) * (P s a s' * π₀ s a) + q * (P s a s' * π₁ s a) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Affine linearity of expected one-step cost under `stochasticPolicyMix`. -/
theorem mdpPolicyCost_stochasticPolicyMix (c : S → A → ℝ) (π₀ π₁ : Matrix S A ℝ) (q : ℝ) :
    mdpPolicyCost c (stochasticPolicyMix π₀ π₁ q) =
      (1 - q) • mdpPolicyCost c π₀ + q • mdpPolicyCost c π₁ := by
  ext s
  simp only [mdpPolicyCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    stochasticPolicyMix_apply]
  have hterm (a : A) :
      c s a * ((1 - q) * π₀ s a + q * π₁ s a) =
        (1 - q) * (c s a * π₀ s a) + q * (c s a * π₁ s a) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

end PolicyConvexMix

section TotalAverageCostContinuity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Totalized stationary average cost `∑ s, ((1 - P^π + 1 1ᵀ)⁻¹ *ᵥ c_π) s` defined for any
policy matrix `π : Matrix S A ℝ`, coinciding with `policyAverageCost` whenever `P^π` is
unichain. -/
noncomputable def policyAverageCostTotal (P : S → A → S → ℝ) (u : S → A → ℝ)
    (π : Matrix S A ℝ) : ℝ :=
  ∑ s : S,
    ((1 - mdpPolicyTransitionMatrix P π + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ
      mdpPolicyCost u π) s

/-- Definitional equality for `ProbabilityTheory.policyAverageCostTotal`. -/
lemma policyAverageCostTotal_def (P : S → A → S → ℝ) (u : S → A → ℝ) (π : Matrix S A ℝ) :
    policyAverageCostTotal P u π =
      ∑ s : S,
        ((1 - mdpPolicyTransitionMatrix P π + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ
          mdpPolicyCost u π) s := (rfl)

/-- On every unichain stationary policy `π`, `policyAverageCostTotal P u π` agrees with
`policyAverageCost u hPπ`. -/
theorem policyAverageCostTotal_eq_policyAverageCost {P : S → A → S → ℝ} (u : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageCostTotal P u π = policyAverageCost u hPπ := by
  rw [policyAverageCostTotal_def, ← unichainPotential_def u hPπ, sum_unichainPotential]

/-- Continuity of `q ↦ policyAverageCostTotal P u (stochasticPolicyMix π₀ π₁ q)` on `[0, 1]`
for any finite unichain MDP `P` and stochastic policies `π₀, π₁`. -/
theorem continuousOn_policyAverageCostTotal_stochasticPolicyMix {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (u : S → A → ℝ) {π₀ π₁ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) (hπ₁ : IsStochasticMatrix π₁) :
    ContinuousOn
      (fun q : ℝ ↦ policyAverageCostTotal P u (stochasticPolicyMix π₀ π₁ q))
      (Set.Icc (0 : ℝ) 1) := by
  let E : Matrix S S ℝ := Matrix.of fun _ _ : S ↦ (1 : ℝ)
  let B : ℝ → Matrix S S ℝ := fun q ↦
    1 - mdpPolicyTransitionMatrix P (stochasticPolicyMix π₀ π₁ q) + E
  have hB_cont : Continuous B := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun q : ℝ ↦
      (1 : Matrix S S ℝ) i j -
        mdpPolicyTransitionMatrix P (stochasticPolicyMix π₀ π₁ q) i j + E i j
    simp_rw [mdpPolicyTransitionMatrix_stochasticPolicyMix, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    fun_prop
  have hcost_cont (s' : S) :
      Continuous fun q : ℝ ↦ mdpPolicyCost u (stochasticPolicyMix π₀ π₁ q) s' := by
    simp_rw [mdpPolicyCost_stochasticPolicyMix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  intro q hq
  have hπq : IsStochasticMatrix (stochasticPolicyMix π₀ π₁ q) :=
    isStochasticMatrix_stochasticPolicyMix hπ₀ hπ₁ hq
  have hPπq : (mdpPolicyTransitionMatrix P (stochasticPolicyMix π₀ π₁ q)).IsUnichain :=
    hU.isUnichain_stochastic hπq
  have hdet : (B q).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hPπq.isUnit_one_sub_add_ones).ne_zero
  have hAt : ContinuousAt
      (fun r : ℝ ↦ policyAverageCostTotal P u (stochasticPolicyMix π₀ π₁ r)) q := by
    have hfun :
        (fun r : ℝ ↦ policyAverageCostTotal P u (stochasticPolicyMix π₀ π₁ r)) =
          fun r : ℝ ↦ ∑ s : S, ∑ s' : S,
            (B r)⁻¹ s s' * mdpPolicyCost u (stochasticPolicyMix π₀ π₁ r) s' := by
      ext r
      rw [policyAverageCostTotal_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mulVec, dotProduct]
    rw [hfun]
    refine tendsto_finsetSum Finset.univ fun s _ ↦
      tendsto_finsetSum Finset.univ fun s' _ ↦ ?_
    exact (hB_cont.continuousAt.matrix_inv_apply hdet s s').mul (hcost_cont s').continuousAt
  exact hAt.continuousWithinAt

end TotalAverageCostContinuity

/-! ### Part 2: Lagrangian Weak Duality, Equality Sufficiency, and Monotonicity -/

section LagrangianDuality

private lemma mdpPolicyCost_add_smul {S A : Type*} [Fintype A] (c u : S → A → ℝ) (lam : ℝ)
    (π : Matrix S A ℝ) :
    mdpPolicyCost (c + lam • u) π = mdpPolicyCost c π + lam • mdpPolicyCost u π := by
  ext s
  simp only [mdpPolicyCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma cesaro_mdpStrategyTransitionOp_add_smul {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (c u : S → A → ℝ) (lam : ℝ) (σ : ℕ → Matrix S A ℝ) (s : S) (N : ℕ) :
    (1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost (c + lam • u) (σ t)) s =
      (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s +
        lam * ((1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s) := by
  have hterm (t : ℕ) :
      mdpStrategyTransitionOp P σ t (mdpPolicyCost (c + lam • u) (σ t)) s =
        mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s +
          lam * mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s := by
    rw [mdpPolicyCost_add_smul, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **Lagrangian weak duality (stationary randomized policies):** for any `0 ≤ lam` and any
stationary policy `π` satisfying `policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν`,
`optimalAverageCost hU (c + lam • u) - lam * ν ≤ policyAverageCost c (hU.isUnichain_stochastic hπ)`.
-/
theorem cmdpWeakDuality_stationary [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c u : S → A → ℝ) (ν : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π)
    (hcon : policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν) :
    optimalAverageCost hU (c + lam • u) - lam * ν ≤
      policyAverageCost c (hU.isUnichain_stochastic hπ) := by
  have hopt := optimalAverageCost_le_policyAverageCost hU (c + lam • u) hπ
  rw [policyAverageCost_linear c u lam (hU.isUnichain_stochastic hπ)] at hopt
  nlinarith

/-- **Lagrangian weak duality (nonstationary Markov strategies):** for any `0 ≤ lam` and any
Markov strategy `σ` whose Cesàro expected constraint usage from initial state `s` has `limsup ≤ ν`,
`optimalAverageCost hU (c + lam • u) - lam * ν` lower-bounds its `liminf` Cesàro average cost. -/
theorem cmdpWeakDuality_markovStrategy [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c u : S → A → ℝ) (ν : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {σ : ℕ → Matrix S A ℝ}
    (hσ : IsMarkovStrategy σ) (s : S)
    (hcon : Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s)
      Filter.atTop ≤ ν) :
    optimalAverageCost hU (c + lam • u) - lam * ν ≤
      Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s)
        Filter.atTop := by
  let avgC : ℕ → ℝ := fun N ↦ (1 / (N : ℝ)) *
    ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s
  let avgU : ℕ → ℝ := fun N ↦ (1 / (N : ℝ)) *
    ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s
  let avgL : ℕ → ℝ := fun N ↦ (1 / (N : ℝ)) *
    ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost (c + lam • u) (σ t)) s
  have hbddC := isBoundedUnder_cesaro_mdpStrategyTransitionOp hU.isMDPTransitionKernel c hσ s
  have hbddU := isBoundedUnder_cesaro_mdpStrategyTransitionOp hU.isMDPTransitionKernel u hσ s
  have hbddL :=
    isBoundedUnder_cesaro_mdpStrategyTransitionOp hU.isMDPTransitionKernel (c + lam • u) hσ s
  have hlow := optimalAverageCost_le_liminf_mdpStrategy hU (c + lam • u) hσ s
  change optimalAverageCost hU (c + lam • u) ≤ Filter.liminf avgL Filter.atTop at hlow
  have hL_eq : avgL = fun N ↦ avgC N + lam * avgU N :=
    funext fun N ↦ cesaro_mdpStrategyTransitionOp_add_smul P c u lam σ s N
  suffices h : optimalAverageCost hU (c + lam • u) ≤ Filter.liminf avgC Filter.atTop + lam * ν by
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hlim_eq : avgL = avgC := by
      ext N
      simp [hL_eq]
    rw [hlim_eq] at hlow
    linarith
  · have hev : ∀ᶠ N in Filter.atTop, avgU N < ν + ε / lam :=
      Filter.eventually_lt_of_limsup_lt (hcon.trans_lt (by
        have hpos : 0 < ε / lam := div_pos hε hlam_pos
        linarith)) hbddU.1
    have hle_ev : ∀ᶠ N in Filter.atTop, avgL N ≤ avgC N + (lam * ν + ε) := by
      filter_upwards [hev] with N hN
      rw [hL_eq]
      have hmul : lam * avgU N ≤ lam * (ν + ε / lam) := mul_le_mul_of_nonneg_left hN.le hlam
      have heq : lam * (ν + ε / lam) = lam * ν + ε := by field_simp [hlam_pos.ne']
      linarith
    have hbdd_shift : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun N ↦ avgC N + (lam * ν + ε)) := by
      obtain ⟨M, hM⟩ := hbddC.1
      rw [Filter.eventually_map] at hM
      exact ⟨M + (lam * ν + ε), Filter.eventually_map.mpr (hM.mono fun N hN ↦ by linarith)⟩
    have hlim_le : Filter.liminf avgL Filter.atTop ≤
        Filter.liminf (fun N ↦ avgC N + (lam * ν + ε)) Filter.atTop :=
      Filter.liminf_le_liminf hle_ev hbddL.2 hbdd_shift.isCoboundedUnder_ge
    have hadd_const : Filter.liminf (fun N ↦ avgC N + (lam * ν + ε)) Filter.atTop =
        Filter.liminf avgC Filter.atTop + (lam * ν + ε) :=
      _root_.liminf_add_const Filter.atTop avgC (lam * ν + ε)
        hbddC.1.isCoboundedUnder_ge hbddC.2
    linarith

/-- **Complementary slackness sufficiency:** if `0 ≤ lam`, `πStar` is `(c + lam • u)`-optimal,
feasible (`g_u ≤ ν`), and satisfies `lam * (g_u - ν) = 0`, then `πStar` achieves zero duality gap,
minimizes `g_c` over all feasible stationary policies and all feasible Markov strategies, and `lam`
maximizes the Lagrangian dual over `[0, ∞)`. -/
theorem policyAverageCost_le_of_lagrangian_optimal_eq [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c u : S → A → ℝ) (ν : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {πStar : Matrix S A ℝ} (hπStar : IsStochasticMatrix πStar)
    (hopt : policyAverageCost (c + lam • u) (hU.isUnichain_stochastic hπStar) =
      optimalAverageCost hU (c + lam • u))
    (hcon : policyAverageCost u (hU.isUnichain_stochastic hπStar) ≤ ν)
    (hcs : lam * (policyAverageCost u (hU.isUnichain_stochastic hπStar) - ν) = 0) :
    let hPπStar := hU.isUnichain_stochastic hπStar
    policyAverageCost c hPπStar = optimalAverageCost hU (c + lam • u) - lam * ν ∧
      (∀ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
          policyAverageCost c hPπStar ≤ policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
      (∀ (σ : ℕ → Matrix S A ℝ), IsMarkovStrategy σ → ∀ s : S,
        Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s)
          Filter.atTop ≤ ν →
        policyAverageCost c hPπStar ≤ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s)
          Filter.atTop) ∧
      IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
        (policyAverageCost c hPπStar) := by
  dsimp only
  let hPπStar := hU.isUnichain_stochastic hπStar
  have hlin := policyAverageCost_linear c u lam hPπStar
  have hgap : policyAverageCost c hPπStar = optimalAverageCost hU (c + lam • u) - lam * ν := by
    linarith
  refine ⟨hgap, fun π hπ hπ_con ↦ ?_, fun σ hσ s hσ_con ↦ ?_, ?_⟩
  · rw [hgap]
    exact cmdpWeakDuality_stationary hU c u ν hlam hπ hπ_con
  · rw [hgap]
    exact cmdpWeakDuality_markovStrategy hU c u ν hlam hσ s hσ_con
  · refine ⟨⟨lam, hlam, hgap.symm⟩, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    exact cmdpWeakDuality_stationary hU c u ν hl hπStar hcon

/-- **Monotonicity of optimal constraint usage:** if `lam₁ < lam₂` and `π₁, π₂` are optimal for
`c + lam₁ • u` and `c + lam₂ • u` respectively, then `g_u(π₂) ≤ g_u(π₁)`. -/
theorem policyAverageCost_antitone_of_lagrangian_optimal [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c u : S → A → ℝ) {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂)
    {π₁ π₂ : Matrix S A ℝ} (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (hopt₁ : policyAverageCost (c + lam₁ • u) (hU.isUnichain_stochastic hπ₁) =
      optimalAverageCost hU (c + lam₁ • u))
    (hopt₂ : policyAverageCost (c + lam₂ • u) (hU.isUnichain_stochastic hπ₂) =
      optimalAverageCost hU (c + lam₂ • u)) :
    policyAverageCost u (hU.isUnichain_stochastic hπ₂) ≤
      policyAverageCost u (hU.isUnichain_stochastic hπ₁) := by
  let hP₁ := hU.isUnichain_stochastic hπ₁
  let hP₂ := hU.isUnichain_stochastic hπ₂
  have h1 : policyAverageCost (c + lam₁ • u) hP₁ ≤ policyAverageCost (c + lam₁ • u) hP₂ :=
    hopt₁ ▸ optimalAverageCost_le_policyAverageCost hU (c + lam₁ • u) hπ₂
  have h2 : policyAverageCost (c + lam₂ • u) hP₂ ≤ policyAverageCost (c + lam₂ • u) hP₁ :=
    hopt₂ ▸ optimalAverageCost_le_policyAverageCost hU (c + lam₂ • u) hπ₁
  rw [policyAverageCost_linear c u lam₁ hP₁, policyAverageCost_linear c u lam₁ hP₂] at h1
  rw [policyAverageCost_linear c u lam₂ hP₂, policyAverageCost_linear c u lam₂ hP₁] at h2
  have hmul : (lam₂ - lam₁) * policyAverageCost u hP₂ ≤
      (lam₂ - lam₁) * policyAverageCost u hP₁ := by linarith
  exact le_of_mul_le_mul_left hmul (sub_pos.mpr hlam)

end LagrangianDuality

/-! ### Part 3: Everywhere-Greedy Modification, Strong Duality, and Beutler–Ross Randomization -/

section EverywhereGreedyModification

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Modify a deterministic decision rule `d : S → A` off its unique closed communicating class
`hPd.uniqueClosedClass` by replacing actions on transient states with `optimalAvgGreedyRule hU c`.
-/
noncomputable def modifyOffClosedClass [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (d : S → A) (s : S) : A := by
  classical
  exact if s ∈ (hU.isUnichain_deterministic d).uniqueClosedClass then d s else
    optimalAvgGreedyRule hU c s

/-- Definitional equality for `ProbabilityTheory.modifyOffClosedClass`. -/
lemma modifyOffClosedClass_def [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (d : S → A) :
    modifyOffClosedClass hU c d = fun s ↦ by
      classical
      exact if s ∈ (hU.isUnichain_deterministic d).uniqueClosedClass then d s else
        optimalAvgGreedyRule hU c s := (rfl)

/-- Inside the unique closed communicating class of `d`, `modifyOffClosedClass` agrees with `d`.
-/
lemma modifyOffClosedClass_of_mem [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (d : S → A) {s : S}
    (hs : s ∈ (hU.isUnichain_deterministic d).uniqueClosedClass) :
    modifyOffClosedClass hU c d s = d s := by
  rw [modifyOffClosedClass_def]
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Outside the unique closed communicating class of `d`, `modifyOffClosedClass` equals
`optimalAvgGreedyRule hU c`. -/
lemma modifyOffClosedClass_of_notMem [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (d : S → A) {s : S}
    (hs : s ∉ (hU.isUnichain_deterministic d).uniqueClosedClass) :
    modifyOffClosedClass hU c d s = optimalAvgGreedyRule hU c s := by
  rw [modifyOffClosedClass_def]
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

/-- `modifyOffClosedClass hU c d` preserves the stationary distribution `policyStationary`. -/
theorem policyStationary_modifyOffClosedClass [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) (d : S → A) :
    policyStationary (hU.isUnichain_deterministic (modifyOffClosedClass hU c d)) =
      policyStationary (hU.isUnichain_deterministic d) := by
  let d' := modifyOffClosedClass hU c d
  let hPd := hU.isUnichain_deterministic d
  let hPd' := hU.isUnichain_deterministic d'
  symm
  refine eq_policyStationary hPd' (isProbDist_policyStationary hPd) ?_
  rw [isStationaryMeasure_iff]
  ext s'
  rw [Matrix.vecMul, dotProduct]
  have hsum : ∑ s : S, policyStationary hPd s *
        mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d') s s' =
      ∑ s : S, policyStationary hPd s *
        mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) s s' := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s ∈ hPd.uniqueClosedClass
    · dsimp only [d']
      rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
        mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
        modifyOffClosedClass_of_mem hU c d hs]
    · rw [policyStationary_apply, hPd.stationary_eq_zero_of_notMem_uniqueClosedClass hs,
        zero_mul, zero_mul]
  rw [hsum]
  exact congrFun (isStationaryMeasure_policyStationary hPd) s'

/-- `modifyOffClosedClass hU c d` preserves `policyAverageCost` for every cost function `f`. -/
theorem policyAverageCost_modifyOffClosedClass [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c f : S → A → ℝ) (d : S → A) :
    policyAverageCost f (hU.isUnichain_deterministic (modifyOffClosedClass hU c d)) =
      policyAverageCost f (hU.isUnichain_deterministic d) := by
  let hPd := hU.isUnichain_deterministic d
  rw [policyAverageCost_deterministic, policyAverageCost_deterministic,
    policyStationary_modifyOffClosedClass hU c d]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s ∈ hPd.uniqueClosedClass
  · rw [modifyOffClosedClass_of_mem hU c d hs]
  · rw [policyStationary_apply, hPd.stationary_eq_zero_of_notMem_uniqueClosedClass hs,
      zero_mul, zero_mul]

/-- `modifyOffClosedClass hU c d` preserves the unique closed communicating class. -/
theorem uniqueClosedClass_modifyOffClosedClass [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) (d : S → A) :
    (hU.isUnichain_deterministic (modifyOffClosedClass hU c d)).uniqueClosedClass =
      (hU.isUnichain_deterministic d).uniqueClosedClass := by
  ext s
  simp only [← policyStationary_pos_iff_mem_uniqueClosedClass,
    policyStationary_modifyOffClosedClass]

/-- If `d` attains `optimalAverageCost hU c`, then `modifyOffClosedClass hU c d` attains equality
in `isAvgBellmanSol_optimalAverageCost hU c` at **every** state `s : S`. -/
theorem bellmanEq_modifyOffClosedClass [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {d : S → A}
    (hd : policyAverageCost c (hU.isUnichain_deterministic d) = optimalAverageCost hU c) (s : S) :
    let d' := modifyOffClosedClass hU c d
    c s (d' s) + ∑ s' : S, P s (d' s) s' * optimalAverageBias hU c s' =
      optimalAverageCost hU c + optimalAverageBias hU c s := by
  dsimp only
  let hPd := hU.isUnichain_deterministic d
  by_cases hs : s ∈ hPd.uniqueClosedClass
  · rw [modifyOffClosedClass_of_mem hU c d hs]
    exact ((policyAverageCost_deterministic_eq_optimalAverageCost_iff hU c d).mp hd) s hs
  · rw [modifyOffClosedClass_of_notMem hU c d hs, optimalAvgGreedyRule_def,
      avgGreedyRule_spec, ← isAvgBellmanSol_optimalAverageCost hU c s]

/-- Any convex mixture (`q ∈ [0, 1]`) of two everywhere-greedy deterministic policies `d₀, d₁`
for `(optimalAverageCost hU c, optimalAverageBias hU c)` attains `optimalAverageCost hU c`. -/
theorem policyAverageCost_stochasticPolicyMix_eq_optimalAverageCost [Nonempty A]
    {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ) {d₀ d₁ : S → A}
    (hd₀ : ∀ s : S, c s (d₀ s) + ∑ s' : S, P s (d₀ s) s' * optimalAverageBias hU c s' =
      optimalAverageCost hU c + optimalAverageBias hU c s)
    (hd₁ : ∀ s : S, c s (d₁ s) + ∑ s' : S, P s (d₁ s) s' * optimalAverageBias hU c s' =
      optimalAverageCost hU c + optimalAverageBias hU c s)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let hπ := isStochasticMatrix_stochasticPolicyMix
      (isStochasticMatrix_deterministicPolicyMatrix d₀)
      (isStochasticMatrix_deterministicPolicyMatrix d₁) hq
    policyAverageCost c (hU.isUnichain_stochastic hπ) = optimalAverageCost hU c := by
  dsimp only
  let π := stochasticPolicyMix (deterministicPolicyMatrix d₀) (deterministicPolicyMatrix d₁) q
  let hπ := isStochasticMatrix_stochasticPolicyMix
    (isStochasticMatrix_deterministicPolicyMatrix d₀)
    (isStochasticMatrix_deterministicPolicyMatrix d₁) hq
  refine (policyAverageCost_eq_optimalAverageCost_iff hU c hπ).mpr fun s _ a ha ↦ ?_
  by_cases ha0 : a = d₀ s
  · subst ha0; exact hd₀ s
  · by_cases ha1 : a = d₁ s
    · subst ha1; exact hd₁ s
    · have hzero : π s a = 0 := by
        simp [π, stochasticPolicyMix_apply,
          deterministicPolicyMatrix_apply_of_ne d₀ (Ne.symm ha0),
          deterministicPolicyMatrix_apply_of_ne d₁ (Ne.symm ha1)]
      dsimp only [π] at hzero
      rw [hzero] at ha
      exact False.elim (lt_irrefl 0 ha)

end EverywhereGreedyModification

section StrongDualityAndBeutlerRoss

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

private lemma exists_adjacent_le_crossing {n : ℕ} (g : ℕ → ℝ) (ν : ℝ)
    (h0 : ν < g 0) (hn : g n ≤ ν) :
    ∃ m : ℕ, m < n ∧ ν < g m ∧ g (m + 1) ≤ ν := by
  classical
  let S₁ : Finset ℕ := (Finset.range (n + 1)).filter (fun j ↦ g j ≤ ν)
  have hn_mem : n ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩
  have hS₁ : S₁.Nonempty := ⟨n, hn_mem⟩
  let k := S₁.min' hS₁
  have hk_mem : k ∈ S₁ := Finset.min'_mem S₁ hS₁
  have hk_range : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_le : g k ≤ ν := (Finset.mem_filter.mp hk_mem).2
  have hk_ne0 : k ≠ 0 := fun hk0 ↦ by rw [hk0] at hk_le; linarith
  let m := k - 1
  have hm_lt : m < n := by omega
  have hm_succ : m + 1 = k := by omega
  have hm_not : m ∉ S₁ := fun hm_mem ↦ by
    have hle := Finset.min'_le S₁ m hm_mem
    change k ≤ m at hle
    omega
  have hm_gt : ν < g m := by
    by_contra hle
    push Not at hle
    exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
  exact ⟨m, hm_lt, hm_gt, hm_succ ▸ hk_le⟩

private lemma exists_lagrangian_crossing [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c u : S → A → ℝ) (ν : ℝ)
    (hfeas : ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν) :
    (∃ d : S → A,
      policyAverageCost c (hU.isUnichain_deterministic d) = optimalAverageCost hU c ∧
      policyAverageCost u (hU.isUnichain_deterministic d) ≤ ν) ∨
    (∃ (lamStar : ℝ) (d₀ d₁ : S → A),
      0 < lamStar ∧
      policyAverageCost (c + lamStar • u) (hU.isUnichain_deterministic d₀) =
        optimalAverageCost hU (c + lamStar • u) ∧
      policyAverageCost (c + lamStar • u) (hU.isUnichain_deterministic d₁) =
        optimalAverageCost hU (c + lamStar • u) ∧
      policyAverageCost u (hU.isUnichain_deterministic d₁) ≤ ν ∧
      ν < policyAverageCost u (hU.isUnichain_deterministic d₀)) := by
  classical
  obtain ⟨K, hK, y, d, hy0, hyK, hy_strict, _, hopt⟩ :=
    exists_critical_intervals_unichain_linear_ereal hU c u
  let S₀ : Finset (Fin (K + 1)) := Finset.univ.filter (fun i ↦ y i ≤ (0 : EReal))
  have h0_mem : ⟨0, Nat.zero_lt_succ K⟩ ∈ S₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0 ▸ bot_le⟩
  let m : Fin (K + 1) := S₀.max' ⟨_, h0_mem⟩
  have hm_mem : m ∈ S₀ := Finset.max'_mem S₀ ⟨_, h0_mem⟩
  have hym : y m ≤ (0 : EReal) := (Finset.mem_filter.mp hm_mem).2
  have hm_ne_K : m ≠ ⟨K, Nat.lt_succ_self K⟩ := fun hmK ↦ by
    rw [hmK, hyK] at hym
    exact not_lt.mpr hym (EReal.coe_lt_top 0)
  have hm_lt : m.val < K := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt)
    (fun h ↦ hm_ne_K (Fin.ext h))
  let k₀ : Fin K := ⟨m.val, hm_lt⟩
  have hk₀_cast : k₀.castSucc = m := Fin.ext rfl
  have hk₀_succ_gt : (0 : EReal) < y k₀.succ := by
    by_contra hle
    push Not at hle
    have hsucc_mem : k₀.succ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have hle_m : k₀.succ ≤ m := Finset.le_max' S₀ k₀.succ hsucc_mem
    have hlt_m : m < k₀.succ := by rw [← hk₀_cast]; exact Fin.castSucc_lt_succ
    exact (lt_irrefl m) (hlt_m.trans_le hle_m)
  have hk₀_0_mem : (0 : EReal) ∈ Set.Icc (y k₀.castSucc) (y k₀.succ) :=
    ⟨hk₀_cast ▸ hym, hk₀_succ_gt.le⟩
  have hd₀_opt : policyAverageCost c (hU.isUnichain_deterministic (d k₀)) =
      optimalAverageCost hU c := by
    simpa only [zero_smul, add_zero] using (hopt k₀ 0 hk₀_0_mem).2
  by_cases hd₀_con : policyAverageCost u (hU.isUnichain_deterministic (d k₀)) ≤ ν
  · exact Or.inl ⟨d k₀, hd₀_opt, hd₀_con⟩
  · push Not at hd₀_con
    let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩
    have hkLast_succ : kLast.succ = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext (by
      simp only [Fin.val_succ, kLast]; omega)
    have hyLast_lt_top : y kLast.castSucc < ⊤ :=
      hyK ▸ hkLast_succ ▸ hy_strict Fin.castSucc_lt_succ
    have hkLast_con : policyAverageCost u (hU.isUnichain_deterministic (d kLast)) ≤ ν := by
      by_contra hgt
      push Not at hgt
      obtain ⟨π₀, hπ₀, hπ₀_con⟩ := hfeas
      let hPπ₀ := hU.isUnichain_stochastic hπ₀
      let hPLast := hU.isUnichain_deterministic (d kLast)
      have hdiff_pos : 0 < policyAverageCost u hPLast - policyAverageCost u hPπ₀ := by
        change 0 < policyAverageCost u (hU.isUnichain_deterministic (d kLast)) -
          policyAverageCost u (hU.isUnichain_stochastic hπ₀)
        linarith
      let z : ℝ := max ((y kLast.castSucc).toReal + 1)
        ((policyAverageCost c hPπ₀ - policyAverageCost c hPLast) /
          (policyAverageCost u hPLast - policyAverageCost u hPπ₀) + 1)
      have hz_low : y kLast.castSucc ≤ (z : EReal) := by
        induction hy_eq : y kLast.castSucc using EReal.rec with
        | bot => exact bot_le
        | coe r =>
          have hr : (y kLast.castSucc).toReal = r := by rw [hy_eq]; rfl
          refine EReal.coe_le_coe_iff.mpr ?_
          have hle : r + 1 ≤ z := hr ▸ le_max_left _ _
          linarith
        | top => exact absurd hy_eq hyLast_lt_top.ne
      have hz_mem : (z : EReal) ∈ Set.Icc (y kLast.castSucc) (y kLast.succ) :=
        ⟨hz_low, hkLast_succ ▸ hyK ▸ le_top⟩
      have hz_opt := (hopt kLast z hz_mem).2
      have hle_π₀ : policyAverageCost (c + z • u) hPLast ≤
          policyAverageCost (c + z • u) hPπ₀ :=
        hz_opt ▸ optimalAverageCost_le_policyAverageCost hU (c + z • u) hπ₀
      rw [policyAverageCost_linear c u z hPLast, policyAverageCost_linear c u z hPπ₀] at hle_π₀
      have hmul : z * (policyAverageCost u hPLast - policyAverageCost u hPπ₀) ≤
          policyAverageCost c hPπ₀ - policyAverageCost c hPLast := by linarith
      have hdiv : z ≤ (policyAverageCost c hPπ₀ - policyAverageCost c hPLast) /
          (policyAverageCost u hPLast - policyAverageCost u hPπ₀) :=
        (le_div_iff₀ hdiff_pos).mpr hmul
      have hz_gt : (policyAverageCost c hPπ₀ - policyAverageCost c hPLast) /
          (policyAverageCost u hPLast - policyAverageCost u hPπ₀) < z :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
    let S₁ : Finset (Fin K) := Finset.univ.filter (fun j ↦
      k₀ ≤ j ∧ policyAverageCost u (hU.isUnichain_deterministic (d j)) ≤ ν)
    have hkLast_mem : kLast ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (by simp [kLast]; omega), hkLast_con⟩
    let kStar := S₁.min' ⟨kLast, hkLast_mem⟩
    have hkStar_mem := Finset.min'_mem S₁ ⟨kLast, hkLast_mem⟩
    have hkStar_ge : k₀ ≤ kStar := (Finset.mem_filter.mp hkStar_mem).2.1
    have hkStar_con : policyAverageCost u (hU.isUnichain_deterministic (d kStar)) ≤ ν :=
      (Finset.mem_filter.mp hkStar_mem).2.2
    have hk₀_lt_kStar : k₀ < kStar := lt_of_le_of_ne hkStar_ge fun hEq ↦ by
      rw [← hEq] at hkStar_con; linarith
    let jMinus : Fin K := ⟨kStar.val - 1, by omega⟩
    have hjMinus_le : k₀ ≤ jMinus := Fin.le_iff_val_le_val.mpr (by
      rw [Fin.lt_def] at hk₀_lt_kStar; simp only [jMinus]; omega)
    have hjMinus_lt : jMinus < kStar := Fin.lt_def.mpr (by
      rw [Fin.lt_def] at hk₀_lt_kStar; simp only [jMinus]; omega)
    have hjMinus_not : jMinus ∉ S₁ := fun hj_mem ↦
      (not_le_of_gt hjMinus_lt) (Finset.min'_le S₁ jMinus hj_mem)
    have hjMinus_con : ν < policyAverageCost u (hU.isUnichain_deterministic (d jMinus)) := by
      by_contra hle
      push Not at hle
      exact hjMinus_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjMinus_le, hle⟩)
    have hk₀_succ_le : k₀.succ ≤ kStar.castSucc := Fin.le_iff_val_le_val.mpr (by
      rw [Fin.lt_def] at hk₀_lt_kStar; simp; omega)
    have hkStar_lt_K : kStar.castSucc < ⟨K, Nat.lt_succ_self K⟩ := Fin.lt_def.mpr (by
      simp [kStar.isLt])
    have hy_pos_e : (0 : EReal) < y kStar.castSucc :=
      hk₀_succ_gt.trans_le (hy_strict.monotone hk₀_succ_le)
    have hy_lt_top_e : y kStar.castSucc < ⊤ := hyK ▸ hy_strict hkStar_lt_K
    let lamStar : ℝ := (y kStar.castSucc).toReal
    have hlam_coe : (lamStar : EReal) = y kStar.castSucc :=
      EReal.coe_toReal hy_lt_top_e.ne (EReal.bot_lt_coe 0 |>.trans hy_pos_e).ne'
    have hlam_pos : 0 < lamStar := EReal.coe_lt_coe_iff.mp (hlam_coe ▸ hy_pos_e)
    have hjMinus_succ : jMinus.succ = kStar.castSucc := Fin.ext (by
      rw [Fin.lt_def] at hk₀_lt_kStar; simp [jMinus]; omega)
    have hmem_minus : (lamStar : EReal) ∈ Set.Icc (y jMinus.castSucc) (y jMinus.succ) := by
      rw [hlam_coe, hjMinus_succ]
      exact ⟨hy_strict.monotone (hjMinus_succ ▸ Fin.castSucc_le_succ jMinus), le_rfl⟩
    have hmem_plus : (lamStar : EReal) ∈ Set.Icc (y kStar.castSucc) (y kStar.succ) := by
      rw [hlam_coe]
      exact ⟨le_rfl, hy_strict.monotone (Fin.castSucc_le_succ kStar)⟩
    exact Or.inr ⟨lamStar, d jMinus, d kStar, hlam_pos,
      (hopt jMinus lamStar hmem_minus).2, (hopt kStar lamStar hmem_plus).2,
      hkStar_con, hjMinus_con⟩

/-- **Beutler–Ross single-state randomization theorem:** for any finite unichain CMDP satisfying
stationary feasibility (`∃ π, g_u(π) ≤ ν`), either there exists an unconstrained-optimal
deterministic stationary policy `d` (`λ* = 0`) that is feasible and optimal over all feasible
stationary policies and Markov strategies, OR there exist `λ* > 0`, `q* ∈ [0, 1]`, and two
`λ*`-optimal deterministic rules `dMinus, dPlus` differing at **at most one state**
(`∃ s₀, ∀ s ≠ s₀, dMinus s = dPlus s`) whose convex mixture `q*` attains `g_u = ν`, minimizes `g_c`
over all feasible stationary policies and all feasible Markov strategies, and achieves zero duality
gap with dual maximizer `λ*`. -/
theorem beutler_ross_single_state_randomization [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c u : S → A → ℝ) (ν : ℝ)
    (hfeas : ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν) :
    (∃ d : S → A,
      policyAverageCost c (hU.isUnichain_deterministic d) = optimalAverageCost hU c ∧
      policyAverageCost u (hU.isUnichain_deterministic d) ≤ ν ∧
      (∀ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
          policyAverageCost c (hU.isUnichain_deterministic d) ≤
            policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
      (∀ (σ : ℕ → Matrix S A ℝ), IsMarkovStrategy σ → ∀ s : S,
        Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s)
          Filter.atTop ≤ ν →
        policyAverageCost c (hU.isUnichain_deterministic d) ≤
          Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s)
            Filter.atTop) ∧
      IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
        (policyAverageCost c (hU.isUnichain_deterministic d))) ∨
    (∃ (lamStar qStar : ℝ) (dMinus dPlus : S → A),
      0 < lamStar ∧ qStar ∈ Set.Icc (0 : ℝ) 1 ∧
      (∃ s₀ : S, ∀ s ≠ s₀, dMinus s = dPlus s) ∧
      policyAverageCost (c + lamStar • u) (hU.isUnichain_deterministic dMinus) =
        optimalAverageCost hU (c + lamStar • u) ∧
      policyAverageCost (c + lamStar • u) (hU.isUnichain_deterministic dPlus) =
        optimalAverageCost hU (c + lamStar • u) ∧
      ∃ (hπStar : IsStochasticMatrix
          (stochasticPolicyMix (deterministicPolicyMatrix dMinus)
            (deterministicPolicyMatrix dPlus) qStar)),
        let hPπStar := hU.isUnichain_stochastic hπStar
        policyAverageCost (c + lamStar • u) hPπStar = optimalAverageCost hU (c + lamStar • u) ∧
        policyAverageCost u hPπStar = ν ∧
        policyAverageCost c hPπStar = optimalAverageCost hU (c + lamStar • u) - lamStar * ν ∧
        (∀ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
          policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
            policyAverageCost c hPπStar ≤ policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
        (∀ (σ : ℕ → Matrix S A ℝ), IsMarkovStrategy σ → ∀ s : S,
          Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s)
            Filter.atTop ≤ ν →
          policyAverageCost c hPπStar ≤ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s)
            Filter.atTop) ∧
        IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
          (policyAverageCost c hPπStar)) := by
  classical
  rcases exists_lagrangian_crossing hU c u ν hfeas with
    ⟨d, hd_opt, hd_con⟩ | ⟨lamStar, d₀, d₁, hlam_pos, hd₀_opt, hd₁_opt, hd₁_con, hd₀_con⟩
  · left
    have hcs := policyAverageCost_le_of_lagrangian_optimal_eq hU c u ν (le_refl (0 : ℝ))
      (isStochasticMatrix_deterministicPolicyMatrix d) (by simpa using hd_opt) hd_con (by ring)
    exact ⟨d, hd_opt, hd_con, hcs.2.1, hcs.2.2.1, hcs.2.2.2⟩
  · right
    let cLam : S → A → ℝ := c + lamStar • u
    let e₀ : S → A := modifyOffClosedClass hU cLam d₀
    let e₁ : S → A := modifyOffClosedClass hU cLam d₁
    have he₀_con : ν < policyAverageCost u (hU.isUnichain_deterministic e₀) := by
      rwa [policyAverageCost_modifyOffClosedClass hU cLam u d₀]
    have he₁_con : policyAverageCost u (hU.isUnichain_deterministic e₁) ≤ ν := by
      rwa [policyAverageCost_modifyOffClosedClass hU cLam u d₁]
    have he₀_eq : ∀ s : S, cLam s (e₀ s) +
        ∑ s' : S, P s (e₀ s) s' * optimalAverageBias hU cLam s' =
        optimalAverageCost hU cLam + optimalAverageBias hU cLam s :=
      bellmanEq_modifyOffClosedClass hU cLam hd₀_opt
    have he₁_eq : ∀ s : S, cLam s (e₁ s) +
        ∑ s' : S, P s (e₁ s) s' * optimalAverageBias hU cLam s' =
        optimalAverageCost hU cLam + optimalAverageBias hU cLam s :=
      bellmanEq_modifyOffClosedClass hU cLam hd₁_opt
    let n : ℕ := Fintype.card S
    let enum : S ≃ Fin n := Fintype.equivFin S
    let f : ℕ → S → A := fun k s ↦ if (enum s).val < k then e₁ s else e₀ s
    have hf0 : f 0 = e₀ := by
      ext s
      simp [f]
    have hfn : f n = e₁ := by
      ext s
      simp [f, (enum s).isLt]
    let g : ℕ → ℝ := fun k ↦ policyAverageCost u (hU.isUnichain_deterministic (f k))
    have hg0 : ν < g 0 := by
      dsimp only [g]; rw [hf0]; exact he₀_con
    have hgn : g n ≤ ν := by
      dsimp only [g]; rw [hfn]; exact he₁_con
    obtain ⟨m, hm_lt, hm_gt, hm1_le⟩ := exists_adjacent_le_crossing g ν hg0 hgn
    let dMinus : S → A := f m
    let dPlus : S → A := f (m + 1)
    let s₀ : S := enum.symm ⟨m, hm_lt⟩
    have hs₀_diff : ∀ s ≠ s₀, dMinus s = dPlus s := fun s hs ↦ by
      have hne : (enum s).val ≠ m := by
        intro heq
        apply hs
        apply enum.injective
        ext
        simp [s₀, heq]
      dsimp only [dMinus, dPlus, f]
      have hiff : (enum s).val < m ↔ (enum s).val < m + 1 := by omega
      simp_rw [hiff]
    have hdMinus_eq : ∀ s : S, cLam s (dMinus s) +
        ∑ s' : S, P s (dMinus s) s' * optimalAverageBias hU cLam s' =
        optimalAverageCost hU cLam + optimalAverageBias hU cLam s := fun s ↦ by
      dsimp only [dMinus, f]
      split_ifs
      · exact he₁_eq s
      · exact he₀_eq s
    have hdPlus_eq : ∀ s : S, cLam s (dPlus s) +
        ∑ s' : S, P s (dPlus s) s' * optimalAverageBias hU cLam s' =
        optimalAverageCost hU cLam + optimalAverageBias hU cLam s := fun s ↦ by
      dsimp only [dPlus, f]
      split_ifs
      · exact he₁_eq s
      · exact he₀_eq s
    have hdMinus_opt : policyAverageCost cLam (hU.isUnichain_deterministic dMinus) =
        optimalAverageCost hU cLam := by
      simpa only [stochasticPolicyMix_zero] using
        policyAverageCost_stochasticPolicyMix_eq_optimalAverageCost hU cLam hdMinus_eq hdPlus_eq
          (q := 0) ⟨le_rfl, zero_le_one⟩
    have hdPlus_opt : policyAverageCost cLam (hU.isUnichain_deterministic dPlus) =
        optimalAverageCost hU cLam := by
      simpa only [stochasticPolicyMix_one] using
        policyAverageCost_stochasticPolicyMix_eq_optimalAverageCost hU cLam hdMinus_eq hdPlus_eq
          (q := 1) ⟨zero_le_one, le_rfl⟩
    let φ : ℝ → ℝ := fun q ↦ policyAverageCostTotal P u
      (stochasticPolicyMix (deterministicPolicyMatrix dMinus) (deterministicPolicyMatrix dPlus) q)
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
      continuousOn_policyAverageCostTotal_stochasticPolicyMix hU u
        (isStochasticMatrix_deterministicPolicyMatrix dMinus)
        (isStochasticMatrix_deterministicPolicyMatrix dPlus)
    have hφ0 : φ 0 = g m := by
      dsimp only [φ, g, dMinus]
      rw [stochasticPolicyMix_zero, policyAverageCostTotal_eq_policyAverageCost]
    have hφ1 : φ 1 = g (m + 1) := by
      dsimp only [φ, g, dPlus]
      rw [stochasticPolicyMix_one, policyAverageCostTotal_eq_policyAverageCost]
    have hν_mem : ν ∈ Set.Icc (φ 1) (φ 0) := ⟨hφ1 ▸ hm1_le, hφ0 ▸ hm_gt.le⟩
    obtain ⟨qStar, hqStar, hφqStar⟩ := intermediate_value_Icc' zero_le_one hφ_cont hν_mem
    have hπStar : IsStochasticMatrix
        (stochasticPolicyMix (deterministicPolicyMatrix dMinus)
          (deterministicPolicyMatrix dPlus) qStar) :=
      isStochasticMatrix_stochasticPolicyMix
        (isStochasticMatrix_deterministicPolicyMatrix dMinus)
        (isStochasticMatrix_deterministicPolicyMatrix dPlus) hqStar
    have hmix_opt :
        policyAverageCost cLam (hU.isUnichain_stochastic hπStar) = optimalAverageCost hU cLam :=
      policyAverageCost_stochasticPolicyMix_eq_optimalAverageCost hU cLam hdMinus_eq hdPlus_eq
        hqStar
    have hmix_con : policyAverageCost u (hU.isUnichain_stochastic hπStar) = ν := by
      rw [← policyAverageCostTotal_eq_policyAverageCost u (hU.isUnichain_stochastic hπStar)]
      exact hφqStar
    have hcs := policyAverageCost_le_of_lagrangian_optimal_eq hU c u ν hlam_pos.le hπStar hmix_opt
      hmix_con.le (by rw [hmix_con, sub_self, mul_zero])
    exact ⟨lamStar, qStar, dMinus, dPlus, hlam_pos, hqStar, ⟨s₀, hs₀_diff⟩, hdMinus_opt,
      hdPlus_opt, hπStar, hmix_opt, hmix_con, hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2⟩

/-- **Beutler–Ross two-policy randomization theorem:** under stationary feasibility, either there
exists a feasible `c`-optimal deterministic rule (`λ* = 0`), OR there exist `λ* > 0`,
`q* ∈ [0, 1]`, and two `λ*`-optimal deterministic rules `dMinus, dPlus` whose convex mixture `q*`
attains `g_u = ν`, minimizes `g_c` over all feasible stationary policies and Markov strategies, and
attains the dual maximum. -/
theorem beutler_ross_two_policy_randomization [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c u : S → A → ℝ) (ν : ℝ)
    (hfeas : ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν) :
    (∃ d : S → A,
      policyAverageCost c (hU.isUnichain_deterministic d) = optimalAverageCost hU c ∧
      policyAverageCost u (hU.isUnichain_deterministic d) ≤ ν ∧
      (∀ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
          policyAverageCost c (hU.isUnichain_deterministic d) ≤
            policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
      (∀ (σ : ℕ → Matrix S A ℝ), IsMarkovStrategy σ → ∀ s : S,
        Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s)
          Filter.atTop ≤ ν →
        policyAverageCost c (hU.isUnichain_deterministic d) ≤
          Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s)
            Filter.atTop) ∧
      IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
        (policyAverageCost c (hU.isUnichain_deterministic d))) ∨
    (∃ (lamStar qStar : ℝ) (dMinus dPlus : S → A),
      0 < lamStar ∧ qStar ∈ Set.Icc (0 : ℝ) 1 ∧
      policyAverageCost (c + lamStar • u) (hU.isUnichain_deterministic dMinus) =
        optimalAverageCost hU (c + lamStar • u) ∧
      policyAverageCost (c + lamStar • u) (hU.isUnichain_deterministic dPlus) =
        optimalAverageCost hU (c + lamStar • u) ∧
      ∃ (hπStar : IsStochasticMatrix
          (stochasticPolicyMix (deterministicPolicyMatrix dMinus)
            (deterministicPolicyMatrix dPlus) qStar)),
        let hPπStar := hU.isUnichain_stochastic hπStar
        policyAverageCost (c + lamStar • u) hPπStar = optimalAverageCost hU (c + lamStar • u) ∧
        policyAverageCost u hPπStar = ν ∧
        policyAverageCost c hPπStar = optimalAverageCost hU (c + lamStar • u) - lamStar * ν ∧
        (∀ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
          policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
            policyAverageCost c hPπStar ≤ policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
        (∀ (σ : ℕ → Matrix S A ℝ), IsMarkovStrategy σ → ∀ s : S,
          Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s)
            Filter.atTop ≤ ν →
          policyAverageCost c hPπStar ≤ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s)
            Filter.atTop) ∧
        IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
          (policyAverageCost c hPπStar)) := by
  rcases beutler_ross_single_state_randomization hU c u ν hfeas with hleft |
    ⟨lamStar, qStar, dMinus, dPlus, hlam, hq, _, hdM, hdP, hπ, hrest⟩
  · exact Or.inl hleft
  · exact Or.inr ⟨lamStar, qStar, dMinus, dPlus, hlam, hq, hdM, hdP, hπ, hrest⟩

/-- **Strong Lagrangian duality for finite unichain CMDPs:** under stationary feasibility, there
exists a dual multiplier `lamStar ≥ 0` and an optimal stationary policy `πStar` satisfying the
constraint, complementary slackness, zero duality gap, optimality over all feasible stationary
policies and all feasible Markov strategies, and dual maximality over `[0, ∞)`. -/
theorem unichain_cmdp_strong_duality [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c u : S → A → ℝ) (ν : ℝ)
    (hfeas : ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν) :
    ∃ (lamStar : ℝ) (πStar : Matrix S A ℝ) (hπStar : IsStochasticMatrix πStar),
      let hPπStar := hU.isUnichain_stochastic hπStar
      0 ≤ lamStar ∧
      policyAverageCost u hPπStar ≤ ν ∧
      lamStar * (policyAverageCost u hPπStar - ν) = 0 ∧
      policyAverageCost c hPπStar = optimalAverageCost hU (c + lamStar • u) - lamStar * ν ∧
      (∀ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
          policyAverageCost c hPπStar ≤ policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
      (∀ (σ : ℕ → Matrix S A ℝ), IsMarkovStrategy σ → ∀ s : S,
        Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s)
          Filter.atTop ≤ ν →
        policyAverageCost c hPπStar ≤ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s)
          Filter.atTop) ∧
      IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
        (policyAverageCost c hPπStar) := by
  rcases beutler_ross_two_policy_randomization hU c u ν hfeas with
    ⟨d, hd_opt, hd_con, hstat, hmark, hdual⟩ |
    ⟨lamStar, qStar, dMinus, dPlus, hlam, _, _, _, hπStar, _, hu_eq, hgap, hstat, hmark, hdual⟩
  · refine ⟨0, deterministicPolicyMatrix d, isStochasticMatrix_deterministicPolicyMatrix d,
      le_rfl, hd_con, zero_mul _, by simpa using hd_opt, hstat, hmark, hdual⟩
  · refine ⟨lamStar, _, hπStar, hlam.le, hu_eq.le, by rw [hu_eq, sub_self, mul_zero], hgap,
      hstat, hmark, hdual⟩

/-- Whenever the canonical unconstrained greedy rule `optimalAvgGreedyRule hU c` already satisfies
the constraint `g_u ≤ ν`, it is CMDP-optimal over all feasible stationary policies and Markov
strategies with dual multiplier `λ* = 0`. -/
theorem cmdp_optimal_of_greedy_feasible [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c u : S → A → ℝ) (ν : ℝ)
    (hgreedy : policyAverageCost u (hU.isUnichain_deterministic (optimalAvgGreedyRule hU c)) ≤
      ν) :
    let d := optimalAvgGreedyRule hU c
    let hPd := hU.isUnichain_deterministic d
    policyAverageCost c hPd = optimalAverageCost hU c ∧
      (∀ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ ν →
          policyAverageCost c hPd ≤ policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
      (∀ (σ : ℕ → Matrix S A ℝ), IsMarkovStrategy σ → ∀ s : S,
        Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost u (σ t)) s)
          Filter.atTop ≤ ν →
        policyAverageCost c hPd ≤ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s)
          Filter.atTop) ∧
      IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * ν) '' Set.Ici (0 : ℝ))
        (policyAverageCost c hPd) := by
  dsimp only
  let d := optimalAvgGreedyRule hU c
  have hd_opt := policyAverageCost_optimalAvgGreedyRule hU c
  have hcs := policyAverageCost_le_of_lagrangian_optimal_eq hU c u ν (le_refl (0 : ℝ))
    (isStochasticMatrix_deterministicPolicyMatrix d) (by simpa using hd_opt) hgreedy (by ring)
  exact ⟨hd_opt, hcs.2.1, hcs.2.2.1, hcs.2.2.2⟩

end StrongDualityAndBeutlerRoss

/-! ### Part 4: Sharp `[Nontrivial]` `Fin 2 × Bool` CMDP Witnesses -/

section Witnesses

private lemma stationary_absorbent_eq (π : Matrix (Fin 2) Bool ℝ)
    (hπ : IsStochasticMatrix π) :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    policyStationary (hU.isUnichain_stochastic hπ) =
      fun s : Fin 2 ↦ if s = 1 then 1 else 0 := by
  dsimp only
  let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  symm
  refine eq_policyStationary (hU.isUnichain_stochastic hπ)
    (isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num, by norm_num [Fin.sum_univ_two]⟩)
    ?_
  rw [isStationaryMeasure_iff]
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hrow1 : π 1 true + π 1 false = 1 := by
    simpa [Fintype.sum_bool] using hπ.row_sum 1
  fin_cases j
  · simp [mdpPolicyTransitionMatrix_apply, absorbentUnichainMDP_apply]
  · simp [mdpPolicyTransitionMatrix_apply, absorbentUnichainMDP_apply, hrow1]

private lemma policyAverageCost_absorbent_base (π : Matrix (Fin 2) Bool ℝ)
    (hπ : IsStochasticMatrix π) :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    policyAverageCost paramSwitchBaseCost (hU.isUnichain_stochastic hπ) = π 1 true := by
  dsimp only
  rw [policyAverageCost_def, stationary_absorbent_eq π hπ, Fin.sum_univ_two]
  simp [mdpPolicyCost_apply, paramSwitchBaseCost_apply]

private lemma policyAverageCost_absorbent_perturb (π : Matrix (Fin 2) Bool ℝ)
    (hπ : IsStochasticMatrix π) :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    policyAverageCost paramSwitchPerturbCost (hU.isUnichain_stochastic hπ) = π 1 false := by
  dsimp only
  rw [policyAverageCost_def, stationary_absorbent_eq π hπ, Fin.sum_univ_two]
  simp [mdpPolicyCost_apply, paramSwitchPerturbCost_apply]

private lemma mdpStrategyTransitionOp_nonneg {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {σ : ℕ → Matrix S A ℝ}
    (hσ : IsMarkovStrategy σ) (t : ℕ) {v : S → ℝ} (hv : ∀ w, 0 ≤ v w) (s : S) :
    0 ≤ mdpStrategyTransitionOp P σ t v s := by
  induction t generalizing v s with
  | zero => exact hv s
  | succ t ih =>
    rw [mdpStrategyTransitionOp_succ]
    refine ih (fun x ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg ?_ (hv y)) s
    exact (isStochasticMatrix_mdpPolicyTransitionMatrix hP (hσ t)).nonneg x y

/-- Positive `[Nontrivial]` `Fin 2 × Bool` CMDP witness on `absorbentUnichainMDP` with
`c = paramSwitchBaseCost`, `u = paramSwitchPerturbCost`, and budget `ν = 1 / 2`:
- `dMinus := fun s ↦ if s = 0 then true else false` and `dPlus := fun _ ↦ true` differ only at
  state `1` and are both optimal for `c + 1 • u`;
- their `1 / 2`-mixture `πStar` attains `g_u = 1 / 2`, `g_c = 1 / 2`, optimality over all feasible
  stationary policies and Markov strategies, and dual maximality at `λ* = 1`;
- every feasible deterministic policy has `g_c = 1 > 1 / 2`, strictly separating Beutler–Ross
  randomization from deterministic policies. -/
theorem absorbentUnichainMDP_cmdp_witness :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let c := paramSwitchBaseCost
    let u := paramSwitchPerturbCost
    let dMinus : Fin 2 → Bool := fun s ↦ if s = 0 then true else false
    let dPlus : Fin 2 → Bool := fun _ ↦ true
    let πStar := stochasticPolicyMix (deterministicPolicyMatrix dMinus)
      (deterministicPolicyMatrix dPlus) (1 / 2)
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      (∀ s ≠ (1 : Fin 2), dMinus s = dPlus s) ∧
      policyAverageCost (c + (1 : ℝ) • u) (hU.isUnichain_deterministic dMinus) =
        optimalAverageCost hU (c + (1 : ℝ) • u) ∧
      policyAverageCost (c + (1 : ℝ) • u) (hU.isUnichain_deterministic dPlus) =
        optimalAverageCost hU (c + (1 : ℝ) • u) ∧
      ∃ (hπStar : IsStochasticMatrix πStar),
        let hPπStar := hU.isUnichain_stochastic hπStar
        policyAverageCost u hPπStar = 1 / 2 ∧
        policyAverageCost c hPπStar = 1 / 2 ∧
        (∀ (π : Matrix (Fin 2) Bool ℝ) (hπ : IsStochasticMatrix π),
          policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ 1 / 2 →
            1 / 2 ≤ policyAverageCost c (hU.isUnichain_stochastic hπ)) ∧
        (∀ (σ : ℕ → Matrix (Fin 2) Bool ℝ), IsMarkovStrategy σ → ∀ s : Fin 2,
          Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N, mdpStrategyTransitionOp absorbentUnichainMDP σ t
              (mdpPolicyCost u (σ t)) s) Filter.atTop ≤ 1 / 2 →
          1 / 2 ≤ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ t ∈ Finset.range N, mdpStrategyTransitionOp absorbentUnichainMDP σ t
              (mdpPolicyCost c (σ t)) s) Filter.atTop) ∧
        IsGreatest ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * (1 / 2)) ''
          Set.Ici (0 : ℝ)) (1 / 2) ∧
        ∀ d : Fin 2 → Bool,
          policyAverageCost u (hU.isUnichain_deterministic d) ≤ 1 / 2 →
            1 / 2 < policyAverageCost c (hU.isUnichain_deterministic d) := by
  dsimp only
  let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let c := paramSwitchBaseCost
  let u := paramSwitchPerturbCost
  let dMinus : Fin 2 → Bool := fun s ↦ if s = 0 then true else false
  let dPlus : Fin 2 → Bool := fun _ ↦ true
  let πStar := stochasticPolicyMix (deterministicPolicyMatrix dMinus)
    (deterministicPolicyMatrix dPlus) (1 / 2)
  have hπStar : IsStochasticMatrix πStar :=
    isStochasticMatrix_stochasticPolicyMix
      (isStochasticMatrix_deterministicPolicyMatrix dMinus)
      (isStochasticMatrix_deterministicPolicyMatrix dPlus) (by norm_num)
  have hopt_val : ∀ y : ℝ, optimalAverageCost hU (c + y • u) = min y 1 := fun y ↦
    (absorbentUnichainMDP_param_switch_witness.2.2.2.2.2.2 y).2.2
  have hopt_one : optimalAverageCost hU (c + (1 : ℝ) • u) = 1 := by
    rw [hopt_val 1]; norm_num
  have hdMinus_1 : policyAverageCost (c + (1 : ℝ) • u) (hU.isUnichain_deterministic dMinus) =
      optimalAverageCost hU (c + (1 : ℝ) • u) := by
    rw [hopt_one, policyAverageCost_linear,
      policyAverageCost_absorbent_base _ (isStochasticMatrix_deterministicPolicyMatrix dMinus),
      policyAverageCost_absorbent_perturb _ (isStochasticMatrix_deterministicPolicyMatrix dMinus)]
    simp [dMinus]
  have hdPlus_1 : policyAverageCost (c + (1 : ℝ) • u) (hU.isUnichain_deterministic dPlus) =
      optimalAverageCost hU (c + (1 : ℝ) • u) := by
    rw [hopt_one, policyAverageCost_linear,
      policyAverageCost_absorbent_base _ (isStochasticMatrix_deterministicPolicyMatrix dPlus),
      policyAverageCost_absorbent_perturb _ (isStochasticMatrix_deterministicPolicyMatrix dPlus)]
    simp [dPlus]
  have hπStar_1 : policyAverageCost (c + (1 : ℝ) • u) (hU.isUnichain_stochastic hπStar) =
      optimalAverageCost hU (c + (1 : ℝ) • u) := by
    rw [hopt_one, policyAverageCost_linear, policyAverageCost_absorbent_base πStar hπStar,
      policyAverageCost_absorbent_perturb πStar hπStar]
    simp [πStar, stochasticPolicyMix_apply, dMinus, dPlus]
  have hπStar_u : policyAverageCost u (hU.isUnichain_stochastic hπStar) = 1 / 2 := by
    rw [policyAverageCost_absorbent_perturb πStar hπStar]
    norm_num [πStar, stochasticPolicyMix_apply, dMinus, dPlus]
  have hπStar_c : policyAverageCost c (hU.isUnichain_stochastic hπStar) = 1 / 2 := by
    rw [policyAverageCost_absorbent_base πStar hπStar]
    norm_num [πStar, stochasticPolicyMix_apply, dMinus, dPlus]
  have hcs := policyAverageCost_le_of_lagrangian_optimal_eq hU c u (1 / 2) zero_le_one hπStar
    hπStar_1 hπStar_u.le (by rw [hπStar_u]; ring)
  dsimp only at hcs
  rw [hπStar_c] at hcs
  refine ⟨inferInstance, inferInstance, fun s hs ↦ ?_, hdMinus_1, hdPlus_1, hπStar,
    hπStar_u, hπStar_c, hcs.2.1, hcs.2.2.1, hcs.2.2.2, fun d hd_con ↦ ?_⟩
  · fin_cases s
    · rfl
    · exact absurd rfl hs
  · rw [policyAverageCost_absorbent_perturb _ (isStochasticMatrix_deterministicPolicyMatrix d),
      deterministicPolicyMatrix_apply] at hd_con
    rw [policyAverageCost_absorbent_base _ (isStochasticMatrix_deterministicPolicyMatrix d),
      deterministicPolicyMatrix_apply]
    cases hd1 : d 1
    · rw [hd1] at hd_con
      norm_num at hd_con
    · norm_num

/-- Negative `[Nontrivial]` `Fin 2 × Bool` CMDP feasibility witness on `absorbentUnichainMDP`
with `c = paramSwitchBaseCost`, `u = paramSwitchPerturbCost`, and budget `ν = -1`: no stationary
policy or Markov strategy is feasible (`0 ≤ g_u`), and the Lagrangian dual objective is unbounded
above on `[0, ∞)`. -/
private theorem absorbentUnichainMDP_cmdp_infeasible_witness :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let c := paramSwitchBaseCost
    let u := paramSwitchPerturbCost
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      (∀ (π : Matrix (Fin 2) Bool ℝ) (hπ : IsStochasticMatrix π),
        ¬ policyAverageCost u (hU.isUnichain_stochastic hπ) ≤ -1) ∧
      (∀ (σ : ℕ → Matrix (Fin 2) Bool ℝ), IsMarkovStrategy σ → ∀ s : Fin 2,
        ¬ Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp absorbentUnichainMDP σ t
            (mdpPolicyCost u (σ t)) s) Filter.atTop ≤ -1) ∧
      ¬ BddAbove ((fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * (-1)) ''
        Set.Ici (0 : ℝ)) := by
  dsimp only
  let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let c := paramSwitchBaseCost
  let u := paramSwitchPerturbCost
  have hopt_val : ∀ y : ℝ, optimalAverageCost hU (c + y • u) = min y 1 := fun y ↦
    (absorbentUnichainMDP_param_switch_witness.2.2.2.2.2.2 y).2.2
  refine ⟨inferInstance, inferInstance, fun π hπ hle ↦ ?_, fun σ hσ s hle ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · rw [policyAverageCost_absorbent_perturb π hπ] at hle
    have hnn := hπ.nonneg 1 false
    linarith
  · have hu_nn (t : ℕ) (w : Fin 2) : 0 ≤ mdpPolicyCost u (σ t) w := by
      rw [mdpPolicyCost_apply]
      exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (by
        fin_cases w <;> cases a <;> norm_num [u, paramSwitchPerturbCost_apply]) ((hσ t).nonneg w a)
    have havg_nn (N : ℕ) : 0 ≤ (1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N, mdpStrategyTransitionOp absorbentUnichainMDP σ t
          (mdpPolicyCost u (σ t)) s :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
        mdpStrategyTransitionOp_nonneg hU.isMDPTransitionKernel hσ t (hu_nn t) s)
    have hbddU := isBoundedUnder_cesaro_mdpStrategyTransitionOp hU.isMDPTransitionKernel u hσ s
    have hlimsup_nn : 0 ≤ Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N, mdpStrategyTransitionOp absorbentUnichainMDP σ t
          (mdpPolicyCost u (σ t)) s) Filter.atTop :=
      Filter.le_limsup_of_frequently_le
        ((Filter.Eventually.of_forall havg_nn).frequently) hbddU.1
    linarith
  · let lam : ℝ := max 1 (|B| + 1)
    have hlam_ge1 : 1 ≤ lam := le_max_left _ _
    have hlam_ge0 : 0 ≤ lam := zero_le_one.trans hlam_ge1
    have hmem : optimalAverageCost hU (c + lam • u) - lam * (-1) ∈
        (fun l : ℝ ↦ optimalAverageCost hU (c + l • u) - l * (-1)) '' Set.Ici (0 : ℝ) :=
      ⟨lam, hlam_ge0, rfl⟩
    have hle := hB hmem
    rw [hopt_val lam, min_eq_right hlam_ge1] at hle
    have hgt : B < 1 - lam * (-1) := by
      have : |B| + 1 ≤ lam := le_max_right _ _
      linarith [le_abs_self B]
    linarith

end Witnesses

end ProbabilityTheory
