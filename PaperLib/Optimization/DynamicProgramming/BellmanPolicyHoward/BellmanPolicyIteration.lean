module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discounted MDPs: Bellman Contraction, Howard Policy Iteration, Ye Bound, and LP Duality

This module develops finite-state, finite-action discounted Markov decision process (MDP) theory
on canonical `Mathlib` carriers under standard Lean axioms.

## Main declarations

1. **Discounted MDP carrier and Bellman operators** (`DiscountedMarkovDecisionProcess`,
   `bellmanActionValue`, `bellmanPolicyOp`, `bellmanOptOp`), together with equivalence transport
   (`DiscountedMarkovDecisionProcess.mapEquiv`), monotonicity, and constant-shift equivariance.
2. **Banach contraction and Blackwell simultaneous optimality**
   (`bellmanOperator_gammaContraction_uniqueOpt`): both `bellmanPolicyOp` and `bellmanOptOp` are
   `γ`-contractions in the supremum norm on `S → ℝ`, yielding unique fixed points `policyValue`
   and `optValue`, geometric value-iteration convergence, and a stationary deterministic greedy
   policy simultaneously optimal at every initial state.
3. **Discounted resolvent and exact performance-difference identity**
   (`discountResolventMatrix`, `isUnit_one_sub_discount_mul_policyTransitionMatrix`,
   `discountResolventMatrix_nonneg`, `one_le_discountResolventMatrix_diag`,
   `discountResolventMatrix_rowSum`, `policyValue_eq_discountResolventMatrix_mulVec`,
   `performanceDifference_eq`), establishing entrywise nonnegativity, diagonal dominance, exact
   row sums `(1 - γ)⁻¹`, and strict monotone policy improvement.
4. **Howard's policy iteration, finite exactness, and Ye's strongly polynomial bound**
   (`howardPolicyIter`, `howardPolicyIteration_monotone_finiteExact`,
   `howardPolicyIter_ye_stronglyPolynomial`): monotone strict improvement, geometric and
   exponential decay to `optValue`, finite exact termination in at most `|A|^|S|` steps, and
   Ye's action-elimination bound `|S| (|A| - 1) m` whenever `γ^m < 1 - γ`.
5. **Exact primal-dual linear programming formulation**
   (`IsPrimalBellmanFeasible`, `IsDualOccupancyFeasible`, `mdp_lp_weakDuality`,
   `mdp_lp_strongDuality`), characterizing `optValue` as the unique minimal primal-feasible vector
   and constructing an explicit optimal occupancy measure via the optimal policy resolvent.
6. **Concrete non-vacuity witness**: an explicit 2-state, 2-action stochastic discounted MDP
   computing exact `policyValue`, `optValue`, optimal policy, LP duality, and 2-step Howard
   policy iteration convergence.

## Source correspondence

- Bellman contraction and simultaneous optimal deterministic stationary policies follow
  Bellman (1957), Blackwell (1965), and Puterman (*Markov Decision Processes*, Ch. 6).
- Howard's policy iteration, the discounted resolvent `(I - γ P_π)⁻¹`, and LP duality follow
  Howard (1960), d'Epenoux (1963), and Puterman (Ch. 6).
- The strongly polynomial action-elimination bound `|S| (|A| - 1) m` for `γ^m < 1 - γ` follows
  Ye (2011), *The simplex and policy-iteration methods are strongly polynomial for the Markov
  decision problem with a fixed discount rate*, Math. Oper. Res. 36(4), 593–603.
-/

namespace Combinatorics.KasteleynConleyBellman

open scoped BigOperators NNReal

universe u v u' v'

public section

/-! ### 1. Discounted MDP Carrier and Bellman Operators -/

/-- A finite-state, finite-action discounted Markov decision process with stochastic transition
kernel `transition`, immediate reward `reward`, and discount factor `discount ∈ [0, 1)`. -/
@[ext]
structure DiscountedMarkovDecisionProcess (S : Type u) (A : Type v)
    [Fintype S] [Fintype A] where
  /-- One-step transition probabilities `P(s, a, s')`. -/
  transition : S → A → S → ℝ
  /-- Every transition probability is nonnegative. -/
  transition_nonneg : ∀ s a s', 0 ≤ transition s a s'
  /-- For each state-action pair, transition probabilities sum to `1`. -/
  transition_sum_one : ∀ s a, ∑ s', transition s a s' = 1
  /-- Immediate bounded reward `r(s, a)`. -/
  reward : S → A → ℝ
  /-- Discount factor `γ ∈ [0, 1)`. -/
  discount : ℝ
  /-- Nonnegativity of the discount factor. -/
  discount_nonneg : 0 ≤ discount
  /-- Strict contractivity bound `γ < 1`. -/
  discount_lt_one : discount < 1

section CarrierAPI

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]
variable {S' : Type u'} {A' : Type v'} [Fintype S'] [Fintype A']
variable (M : DiscountedMarkovDecisionProcess S A)

namespace DiscountedMarkovDecisionProcess

/-- The discount gap `1 - γ` is strictly positive. -/
theorem one_sub_discount_pos : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one

/-- Every individual transition probability is at most `1`. -/
theorem transition_le_one (s : S) (a : A) (s' : S) : M.transition s a s' ≤ 1 :=
  (Finset.single_le_sum (fun t _ => M.transition_nonneg s a t) (Finset.mem_univ s')).trans_eq
    (M.transition_sum_one s a)

/-- Transport a discounted MDP along equivalences of state and action spaces. -/
def mapEquiv (eS : S ≃ S') (eA : A ≃ A') : DiscountedMarkovDecisionProcess S' A' where
  transition s' a' t' := M.transition (eS.symm s') (eA.symm a') (eS.symm t')
  transition_nonneg _ _ _ := M.transition_nonneg _ _ _
  transition_sum_one s' a' := by
    rw [eS.symm.sum_comp (fun t => M.transition (eS.symm s') (eA.symm a') t)]
    exact M.transition_sum_one _ _
  reward s' a' := M.reward (eS.symm s') (eA.symm a')
  discount := M.discount
  discount_nonneg := M.discount_nonneg
  discount_lt_one := M.discount_lt_one

/-- Evaluating the transition kernel of `mapEquiv`. -/
@[simp] theorem mapEquiv_transition (eS : S ≃ S') (eA : A ≃ A') (s' : S') (a' : A') (t' : S') :
    (M.mapEquiv eS eA).transition s' a' t' =
      M.transition (eS.symm s') (eA.symm a') (eS.symm t') := by rfl

/-- Evaluating the reward of `mapEquiv`. -/
@[simp] theorem mapEquiv_reward (eS : S ≃ S') (eA : A ≃ A') (s' : S') (a' : A') :
    (M.mapEquiv eS eA).reward s' a' = M.reward (eS.symm s') (eA.symm a') := by rfl

/-- The discount factor is invariant under `mapEquiv`. -/
@[simp] theorem mapEquiv_discount (eS : S ≃ S') (eA : A ≃ A') :
    (M.mapEquiv eS eA).discount = M.discount := by rfl

/-- Transport along identity equivalences is the identity on MDPs. -/
@[simp] theorem mapEquiv_refl : M.mapEquiv (Equiv.refl S) (Equiv.refl A) = M := by ext <;> rfl

/-- Transport along composed equivalences is functorial. -/
theorem mapEquiv_trans {S'' : Type*} {A'' : Type*} [Fintype S''] [Fintype A'']
    (eS₁ : S ≃ S') (eA₁ : A ≃ A') (eS₂ : S' ≃ S'') (eA₂ : A' ≃ A'') :
    (M.mapEquiv eS₁ eA₁).mapEquiv eS₂ eA₂ = M.mapEquiv (eS₁.trans eS₂) (eA₁.trans eA₂) := by
  ext <;> rfl

end DiscountedMarkovDecisionProcess

/-- One-step Bellman action-value (Q-value) for `V`, state `s`, and action `a`. -/
def bellmanActionValue (V : S → ℝ) (s : S) (a : A) : ℝ :=
  M.reward s a + M.discount * ∑ s', M.transition s a s' * V s'

/-- Unapplied definitional equation for `bellmanActionValue`. -/
theorem bellmanActionValue_def : bellmanActionValue M =
    fun V s a => M.reward s a + M.discount * ∑ s', M.transition s a s' * V s' := by rfl

/-- Applied evaluation rule for `bellmanActionValue`. -/
@[simp] theorem bellmanActionValue_apply (V : S → ℝ) (s : S) (a : A) :
    bellmanActionValue M V s a =
      M.reward s a + M.discount * ∑ s', M.transition s a s' * V s' := by rfl

/-- The Bellman policy evaluation operator `T_π` associated to policy `π : S → A`. -/
def bellmanPolicyOp (π : S → A) (V : S → ℝ) (s : S) : ℝ := bellmanActionValue M V s (π s)

/-- Unapplied definitional equation for `bellmanPolicyOp`. -/
theorem bellmanPolicyOp_def (π : S → A) :
    bellmanPolicyOp M π = fun V s => bellmanActionValue M V s (π s) := by rfl

/-- Applied evaluation rule for `bellmanPolicyOp`. -/
@[simp] theorem bellmanPolicyOp_apply (π : S → A) (V : S → ℝ) (s : S) :
    bellmanPolicyOp M π V s = bellmanActionValue M V s (π s) := by rfl

/-- The Bellman optimality operator `T*` maximizing `bellmanActionValue` over all actions. -/
def bellmanOptOp [Nonempty A] (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => bellmanActionValue M V s a)

/-- Unapplied definitional equation for `bellmanOptOp`. -/
theorem bellmanOptOp_def [Nonempty A] : bellmanOptOp M =
    fun V s => Finset.univ.sup' Finset.univ_nonempty (fun a => bellmanActionValue M V s a) := by rfl

/-- Applied evaluation rule for `bellmanOptOp`. -/
@[simp] theorem bellmanOptOp_apply [Nonempty A] (V : S → ℝ) (s : S) :
    bellmanOptOp M V s =
      Finset.univ.sup' Finset.univ_nonempty (fun a => bellmanActionValue M V s a) := by rfl

/-- Every action value is bounded above by the Bellman optimality operator. -/
theorem bellmanActionValue_le_bellmanOptOp [Nonempty A] (V : S → ℝ) (s : S) (a : A) :
    bellmanActionValue M V s a ≤ bellmanOptOp M V s :=
  Finset.le_sup' (f := fun b => bellmanActionValue M V s b) (Finset.mem_univ a)

/-- Every policy evaluation operator is pointwise bounded above by `bellmanOptOp`. -/
theorem bellmanPolicyOp_le_bellmanOptOp [Nonempty A] (π : S → A) (V : S → ℝ) :
    bellmanPolicyOp M π V ≤ bellmanOptOp M V :=
      fun s => bellmanActionValue_le_bellmanOptOp M V s (π s)

/-- Monotonicity of `bellmanActionValue` in the value function. -/
theorem bellmanActionValue_mono {V W : S → ℝ} (hVW : V ≤ W) (s : S) (a : A) :
    bellmanActionValue M V s a ≤ bellmanActionValue M W s a := by
  simp only [bellmanActionValue_apply]
  gcongr with s'
  · exact M.discount_nonneg
  · exact M.transition_nonneg s a s'
  · exact hVW s'

/-- Monotonicity of the Bellman policy evaluation operator. -/
theorem bellmanPolicyOp_mono (π : S → A) : Monotone (bellmanPolicyOp M π) :=
  fun _ _ hVW s => bellmanActionValue_mono M hVW s (π s)

/-- Monotonicity of the Bellman optimality operator. -/
theorem bellmanOptOp_mono [Nonempty A] : Monotone (bellmanOptOp M) := fun _ W hVW s => by
  simp only [bellmanOptOp_apply]
  exact Finset.sup'_le _ _ fun a _ => (bellmanActionValue_mono M hVW s a).trans
    (Finset.le_sup' (f := fun b => bellmanActionValue M W s b) (Finset.mem_univ a))

/-- Constant-shift equivariance of `bellmanActionValue`. -/
theorem bellmanActionValue_add_const (V : S → ℝ) (c : ℝ) (s : S) (a : A) :
    bellmanActionValue M (V + Function.const S c) s a =
      bellmanActionValue M V s a + M.discount * c := by
  simp only [bellmanActionValue_apply, Pi.add_apply, Function.const_apply]
  have hsum : ∑ s', M.transition s a s' * (V s' + c) = (∑ s', M.transition s a s' * V s') + c := by
    rw [Finset.sum_congr rfl fun _ _ => mul_add _ _ _, Finset.sum_add_distrib, ← Finset.sum_mul,
      M.transition_sum_one s a, one_mul]
  rw [hsum]; ring

/-- Constant-shift equivariance of `bellmanPolicyOp`. -/
theorem bellmanPolicyOp_add_const (π : S → A) (V : S → ℝ) (c : ℝ) :
    bellmanPolicyOp M π (V + Function.const S c) =
      bellmanPolicyOp M π V + Function.const S (M.discount * c) :=
  funext fun s => bellmanActionValue_add_const M V c s (π s)

/-- Constant-shift equivariance of `bellmanOptOp`. -/
theorem bellmanOptOp_add_const [Nonempty A] (V : S → ℝ) (c : ℝ) :
    bellmanOptOp M (V + Function.const S c) =
      bellmanOptOp M V + Function.const S (M.discount * c) := by
  funext s; apply le_antisymm
  · simp only [bellmanOptOp_apply, Pi.add_apply, Function.const_apply]
    refine Finset.sup'_le _ _ fun a _ => ?_
    rw [bellmanActionValue_add_const]
    linarith [Finset.le_sup' (f := fun b => bellmanActionValue M V s b) (Finset.mem_univ a)]
  · simp only [bellmanOptOp_apply, Pi.add_apply, Function.const_apply]
    suffices h : Finset.univ.sup' Finset.univ_nonempty (fun a => bellmanActionValue M V s a) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun a => bellmanActionValue M (V + Function.const S c) s a) - M.discount * c by linarith
    refine Finset.sup'_le _ _ fun a _ => ?_
    have ha := Finset.le_sup'
      (f := fun b => bellmanActionValue M (V + Function.const S c) s b) (Finset.mem_univ a)
    rw [bellmanActionValue_add_const] at ha; linarith

/-- Functorial transport of `bellmanActionValue` along `mapEquiv`. -/
theorem bellmanActionValue_mapEquiv (eS : S ≃ S') (eA : A ≃ A') (V : S' → ℝ) (s' : S') (a' : A') :
    bellmanActionValue (M.mapEquiv eS eA) V s' a' =
      bellmanActionValue M (V ∘ eS) (eS.symm s') (eA.symm a') := by
  simp only [bellmanActionValue_apply, DiscountedMarkovDecisionProcess.mapEquiv_reward,
    DiscountedMarkovDecisionProcess.mapEquiv_discount,
    DiscountedMarkovDecisionProcess.mapEquiv_transition]
  congr 2
  rw [← eS.symm.sum_comp (fun t => M.transition (eS.symm s') (eA.symm a') t * (V ∘ eS) t)]
  exact Finset.sum_congr rfl fun _ _ => by simp

/-- Functorial transport of `bellmanPolicyOp` along `mapEquiv`. -/
theorem bellmanPolicyOp_mapEquiv (eS : S ≃ S') (eA : A ≃ A') (π : S' → A') (V : S' → ℝ) (s' : S') :
    bellmanPolicyOp (M.mapEquiv eS eA) π V s' =
      bellmanPolicyOp M (eA.symm ∘ π ∘ eS) (V ∘ eS) (eS.symm s') := by
  simp only [bellmanPolicyOp_apply, bellmanActionValue_mapEquiv, Function.comp_apply,
    Equiv.apply_symm_apply]

/-- Functorial transport of `bellmanOptOp` along `mapEquiv`. -/
theorem bellmanOptOp_mapEquiv [Nonempty A] [Nonempty A'] (eS : S ≃ S') (eA : A ≃ A')
    (V : S' → ℝ) (s' : S') :
    bellmanOptOp (M.mapEquiv eS eA) V s' = bellmanOptOp M (V ∘ eS) (eS.symm s') := by
  apply le_antisymm
  · simp only [bellmanOptOp_apply]
    refine Finset.sup'_le _ _ fun a' _ => ?_
    rw [bellmanActionValue_mapEquiv]
    exact Finset.le_sup' (f := fun a => bellmanActionValue M (V ∘ eS) (eS.symm s') a)
      (Finset.mem_univ (eA.symm a'))
  · simp only [bellmanOptOp_apply]
    refine Finset.sup'_le _ _ fun a _ => ?_
    have h := Finset.le_sup'
      (f := fun a' => bellmanActionValue (M.mapEquiv eS eA) V s' a') (Finset.mem_univ (eA a))
    rwa [bellmanActionValue_mapEquiv, Equiv.symm_apply_apply] at h

end CarrierAPI

/-! ### 2. Contraction, Unique Fixed Point, and Blackwell Simultaneous Optimality -/

section ContractionAndOptimality

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]
variable (M : DiscountedMarkovDecisionProcess S A)

private lemma abs_bellmanActionValue_sub_le (V W : S → ℝ) (s : S) (a : A) :
    |bellmanActionValue M V s a - bellmanActionValue M W s a| ≤ M.discount * dist V W := by
  have hdiff : bellmanActionValue M V s a - bellmanActionValue M W s a =
      M.discount * ∑ s', M.transition s a s' * (V s' - W s') := by
    simp only [bellmanActionValue_apply]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]; congr 2; ext s'; ring
  rw [hdiff, abs_mul, abs_of_nonneg M.discount_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.discount_nonneg
  calc |∑ s', M.transition s a s' * (V s' - W s')|
      ≤ ∑ s', |M.transition s a s' * (V s' - W s')| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', M.transition s a s' * |V s' - W s'| := Finset.sum_congr rfl fun s' _ => by
          rw [abs_mul, abs_of_nonneg (M.transition_nonneg s a s')]
    _ ≤ ∑ s', M.transition s a s' * dist V W := Finset.sum_le_sum fun s' _ =>
          mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using dist_le_pi_dist V W s')
            (M.transition_nonneg s a s')
    _ = dist V W := by rw [← Finset.sum_mul, M.transition_sum_one s a, one_mul]

/-- The Bellman policy evaluation operator is a `γ`-contraction on `S → ℝ`. -/
theorem contractingWith_bellmanPolicyOp (π : S → A) :
    ContractingWith ⟨M.discount, M.discount_nonneg⟩ (bellmanPolicyOp M π) := by
  refine ⟨by exact_mod_cast M.discount_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  change dist (bellmanPolicyOp M π V) (bellmanPolicyOp M π W) ≤ M.discount * dist V W
  rw [dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  exact fun s => by simpa [Real.dist_eq, bellmanPolicyOp_apply] using
    abs_bellmanActionValue_sub_le M V W s (π s)

/-- The Bellman optimality operator is a `γ`-contraction on `S → ℝ`. -/
theorem contractingWith_bellmanOptOp [Nonempty A] :
    ContractingWith ⟨M.discount, M.discount_nonneg⟩ (bellmanOptOp M) := by
  refine ⟨by exact_mod_cast M.discount_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  change dist (bellmanOptOp M V) (bellmanOptOp M W) ≤ M.discount * dist V W
  rw [dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)]
  intro s
  have hone : ∀ X Y : S → ℝ, bellmanOptOp M X s - bellmanOptOp M Y s ≤ M.discount * dist X Y := by
    intro X Y; suffices hle : bellmanOptOp M X s ≤ bellmanOptOp M Y s + M.discount * dist X Y by
      linarith
    simp only [bellmanOptOp_apply]
    refine Finset.sup'_le _ _ fun a _ => ?_
    have hsub := (le_abs_self _).trans (abs_bellmanActionValue_sub_le M X Y s a)
    linarith [Finset.le_sup' (f := fun b => bellmanActionValue M Y s b) (Finset.mem_univ a)]
  rw [Real.dist_eq, abs_le]
  exact ⟨by have := hone W V; rw [dist_comm] at this; linarith, hone V W⟩

/-- The unique discounted value function `V_π` of a stationary deterministic policy `π`. -/
noncomputable def policyValue (π : S → A) : S → ℝ :=
  (contractingWith_bellmanPolicyOp M π).fixedPoint (bellmanPolicyOp M π)

/-- Unapplied definitional equation for `policyValue`. -/
theorem policyValue_def (π : S → A) :
    policyValue M π = (contractingWith_bellmanPolicyOp M π).fixedPoint (bellmanPolicyOp M π) := by
  rfl

/-- `policyValue M π` is a fixed point of `bellmanPolicyOp M π`. -/
@[simp] theorem bellmanPolicyOp_policyValue (π : S → A) :
    bellmanPolicyOp M π (policyValue M π) = policyValue M π :=
  (contractingWith_bellmanPolicyOp M π).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point of `bellmanPolicyOp M π`. -/
theorem policyValue_unique (π : S → A) {V : S → ℝ} (hV : bellmanPolicyOp M π V = V) :
    V = policyValue M π := (contractingWith_bellmanPolicyOp M π).fixedPoint_unique hV

/-- The unique optimal discounted value function `V*` solving the Bellman optimality equation. -/
noncomputable def optValue [Nonempty A] : S → ℝ :=
  (contractingWith_bellmanOptOp M).fixedPoint (bellmanOptOp M)

/-- Unapplied definitional equation for `optValue`. -/
theorem optValue_def [Nonempty A] :
    optValue M = (contractingWith_bellmanOptOp M).fixedPoint (bellmanOptOp M) := by rfl

/-- `optValue M` is a fixed point of `bellmanOptOp M`. -/
@[simp] theorem bellmanOptOp_optValue [Nonempty A] : bellmanOptOp M (optValue M) = optValue M :=
  (contractingWith_bellmanOptOp M).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point of `bellmanOptOp M`. -/
theorem optValue_unique [Nonempty A] {V : S → ℝ} (hV : bellmanOptOp M V = V) : V = optValue M :=
  (contractingWith_bellmanOptOp M).fixedPoint_unique hV

/-- Geometric convergence of value iteration `(T*)^[k] V₀` to `optValue M`. -/
theorem valueIteration_dist_le [Nonempty A] (V₀ : S → ℝ) (k : ℕ) :
    ‖(bellmanOptOp M)^[k] V₀ - optValue M‖ ≤ M.discount ^ k * ‖V₀ - optValue M‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ‖bellmanOptOp M ((bellmanOptOp M)^[k] V₀) - optValue M‖ ≤
        M.discount * ‖(bellmanOptOp M)^[k] V₀ - optValue M‖ := by
      have h := (contractingWith_bellmanOptOp M).dist_le_mul ((bellmanOptOp M)^[k] V₀) (optValue M)
      rw [bellmanOptOp_optValue, dist_eq_norm, dist_eq_norm] at h; exact h
    calc ‖bellmanOptOp M ((bellmanOptOp M)^[k] V₀) - optValue M‖
        ≤ M.discount * ‖(bellmanOptOp M)^[k] V₀ - optValue M‖ := hstep
      _ ≤ M.discount * (M.discount ^ k * ‖V₀ - optValue M‖) :=
            mul_le_mul_of_nonneg_left ih M.discount_nonneg
      _ = M.discount ^ (k + 1) * ‖V₀ - optValue M‖ := by rw [pow_succ']; ring

/-- Functorial transport of `policyValue` along `mapEquiv`. -/
theorem policyValue_mapEquiv {S' : Type u'} {A' : Type v'} [Fintype S'] [Fintype A']
    (eS : S ≃ S') (eA : A ≃ A') (π : S' → A') :
    policyValue (M.mapEquiv eS eA) π ∘ eS = policyValue M (eA.symm ∘ π ∘ eS) := by
  apply policyValue_unique; funext s
  have h := congr_fun (bellmanPolicyOp_policyValue (M.mapEquiv eS eA) π) (eS s)
  rw [bellmanPolicyOp_mapEquiv] at h; simpa using h

/-- Functorial transport of `optValue` along `mapEquiv`. -/
theorem optValue_mapEquiv [Nonempty A] {S' : Type u'} {A' : Type v'} [Fintype S'] [Fintype A']
    [Nonempty A'] (eS : S ≃ S') (eA : A ≃ A') : optValue (M.mapEquiv eS eA) ∘ eS = optValue M := by
  apply optValue_unique; funext s
  have h := congr_fun (bellmanOptOp_optValue (M.mapEquiv eS eA)) (eS s)
  rw [bellmanOptOp_mapEquiv] at h; simpa using h

/-- A stationary policy `π` is greedy for `V` if it attains the Bellman maximum at every state. -/
def IsGreedyPolicy [Nonempty A] (V : S → ℝ) (π : S → A) : Prop :=
  ∀ s, bellmanActionValue M V s (π s) = bellmanOptOp M V s

/-- Characterization of greedy policies as attaining `bellmanOptOp M V`. -/
theorem isGreedyPolicy_iff [Nonempty A] (V : S → ℝ) (π : S → A) :
    IsGreedyPolicy M V π ↔ bellmanPolicyOp M π V = bellmanOptOp M V :=
  ⟨fun h => funext h, fun h s => congr_fun h s⟩

/-- Existence of a stationary deterministic greedy policy for any value function `V`. -/
theorem exists_isGreedyPolicy [Nonempty A] (V : S → ℝ) : ∃ π : S → A, IsGreedyPolicy M V π := by
  have hstate : ∀ s : S, ∃ a : A, bellmanActionValue M V s a = bellmanOptOp M V s := fun s => by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
      Finset.univ_nonempty (fun a => bellmanActionValue M V s a)
    exact ⟨a, ha.symm⟩
  exact ⟨fun s => (hstate s).choose, fun s => (hstate s).choose_spec⟩

/-- A chosen stationary deterministic greedy policy with respect to `V`. -/
noncomputable def greedyPolicy [Nonempty A] (V : S → ℝ) : S → A :=
  (exists_isGreedyPolicy M V).choose

/-- `greedyPolicy M V` is greedy with respect to `V`. -/
theorem isGreedyPolicy_greedyPolicy [Nonempty A] (V : S → ℝ) :
    IsGreedyPolicy M V (greedyPolicy M V) := (exists_isGreedyPolicy M V).choose_spec

/-- `bellmanPolicyOp` of a greedy policy equals `bellmanOptOp`. -/
@[simp] theorem bellmanPolicyOp_greedyPolicy [Nonempty A] (V : S → ℝ) :
    bellmanPolicyOp M (greedyPolicy M V) V = bellmanOptOp M V :=
  (isGreedyPolicy_iff M V (greedyPolicy M V)).mp (isGreedyPolicy_greedyPolicy M V)

private lemma le_of_bellmanPolicyOp_le_self (π : S → A) {V W : S → ℝ}
    (hV : V ≤ bellmanPolicyOp M π V) (hW : bellmanPolicyOp M π W ≤ W) : V ≤ W := by
  by_contra hnot
  have ⟨s₁, hs₁⟩ : ∃ s, W s < V s := by by_contra hall; push Not at hall; exact hnot hall
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' ⟨s₁, Finset.mem_univ s₁⟩ (fun s => V s - W s)
  have hmax : ∀ s, V s - W s ≤ V s₀ - W s₀ :=
    fun s => hs₀ ▸ Finset.le_sup' (f := fun t => V t - W t) (Finset.mem_univ s)
  have hpos : 0 < V s₀ - W s₀ := lt_of_lt_of_le (sub_pos.mpr hs₁) (hmax s₁)
  have hstep : V s₀ - W s₀ ≤ M.discount * (V s₀ - W s₀) := calc
    V s₀ - W s₀ ≤ bellmanPolicyOp M π V s₀ - bellmanPolicyOp M π W s₀ := sub_le_sub (hV s₀) (hW s₀)
    _ = M.discount * ∑ s', M.transition s₀ (π s₀) s' * (V s' - W s') := by
          simp only [bellmanPolicyOp_apply, bellmanActionValue_apply]
          rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]; congr 2; ext s'; ring
    _ ≤ M.discount * ∑ s', M.transition s₀ (π s₀) s' * (V s₀ - W s₀) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (hmax s')
              (M.transition_nonneg s₀ (π s₀) s')) M.discount_nonneg
    _ = M.discount * (V s₀ - W s₀) := by
      rw [← Finset.sum_mul, M.transition_sum_one s₀ (π s₀), one_mul]
  nlinarith [M.discount_lt_one]

/-- Any sub-fixed point of `bellmanPolicyOp M π` is bounded above by `policyValue M π`. -/
theorem le_policyValue_of_le_bellmanPolicyOp (π : S → A) {V : S → ℝ}
    (hV : V ≤ bellmanPolicyOp M π V) : V ≤ policyValue M π :=
  le_of_bellmanPolicyOp_le_self M π hV (bellmanPolicyOp_policyValue M π).le

/-- Any super-fixed point of `bellmanPolicyOp M π` bounds `policyValue M π` from above. -/
theorem policyValue_le_of_bellmanPolicyOp_le (π : S → A) {V : S → ℝ}
    (hV : bellmanPolicyOp M π V ≤ V) : policyValue M π ≤ V :=
  le_of_bellmanPolicyOp_le_self M π (bellmanPolicyOp_policyValue M π).ge hV

/-- Every stationary policy value is pointwise bounded above by `optValue M`. -/
theorem policyValue_le_optValue [Nonempty A] (π : S → A) : policyValue M π ≤ optValue M :=
  policyValue_le_of_bellmanPolicyOp_le M π
    ((bellmanPolicyOp_le_bellmanOptOp M π (optValue M)).trans (bellmanOptOp_optValue M).le)

/-- Any policy greedy with respect to `optValue M` attains `optValue M`. -/
theorem policyValue_eq_optValue_of_isGreedyPolicy [Nonempty A] {π : S → A}
    (hπ : IsGreedyPolicy M (optValue M) π) : policyValue M π = optValue M :=
  (policyValue_unique M π
    (by rw [(isGreedyPolicy_iff M (optValue M) π).mp hπ, bellmanOptOp_optValue])).symm

/-- Any super-fixed point of `bellmanOptOp M` bounds `optValue M` from above. -/
theorem optValue_le_of_bellmanOptOp_le [Nonempty A] {V : S → ℝ} (hV : bellmanOptOp M V ≤ V) :
    optValue M ≤ V := by
  let πStar := greedyPolicy M (optValue M)
  rw [← policyValue_eq_optValue_of_isGreedyPolicy M (isGreedyPolicy_greedyPolicy M (optValue M))]
  exact policyValue_le_of_bellmanPolicyOp_le M πStar
    ((bellmanPolicyOp_le_bellmanOptOp M πStar V).trans hV)

/-- Bellman contraction, unique optimal value function, and Blackwell simultaneous optimality of a
stationary deterministic greedy policy across all initial states. -/
theorem bellmanOperator_gammaContraction_uniqueOpt [Nonempty A] :
    ContractingWith ⟨M.discount, M.discount_nonneg⟩ (bellmanOptOp M) ∧
    (bellmanOptOp M (optValue M) = optValue M ∧
      ∀ V, bellmanOptOp M V = V → V = optValue M) ∧
    ∃ πStar : S → A, IsGreedyPolicy M (optValue M) πStar ∧
      policyValue M πStar = optValue M ∧
      ∀ π : S → A, ∀ s : S, policyValue M π s ≤ policyValue M πStar s := by
  have hopt := policyValue_eq_optValue_of_isGreedyPolicy M
    (isGreedyPolicy_greedyPolicy M (optValue M))
  refine ⟨contractingWith_bellmanOptOp M,
    ⟨bellmanOptOp_optValue M, fun V hV => optValue_unique M hV⟩,
    ⟨greedyPolicy M (optValue M), isGreedyPolicy_greedyPolicy M (optValue M), hopt, fun π s => ?_⟩⟩
  rw [hopt]; exact policyValue_le_optValue M π s

end ContractionAndOptimality

/-! ### 3. Resolvent `(I - γ P_π)⁻¹` and Exact Performance-Difference Lemma -/

section ResolventAndPerformanceDifference

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]
variable (M : DiscountedMarkovDecisionProcess S A)

/-- The Markov transition matrix `P_π` induced by a stationary deterministic policy `π`. -/
def policyTransitionMatrix (π : S → A) : Matrix S S ℝ :=
  Matrix.of fun s s' => M.transition s (π s) s'

/-- Unapplied definitional equation for `policyTransitionMatrix`. -/
theorem policyTransitionMatrix_def (π : S → A) :
    policyTransitionMatrix M π = Matrix.of fun s s' => M.transition s (π s) s' := by rfl

/-- Applied entry formula for `policyTransitionMatrix`. -/
@[simp] theorem policyTransitionMatrix_apply (π : S → A) (s s' : S) :
    policyTransitionMatrix M π s s' = M.transition s (π s) s' := by rfl

/-- The immediate reward vector `r_π` induced by a stationary deterministic policy `π`. -/
def policyRewardVec (π : S → A) : S → ℝ := fun s => M.reward s (π s)

/-- Unapplied definitional equation for `policyRewardVec`. -/
theorem policyRewardVec_def (π : S → A) :
    policyRewardVec M π = fun s => M.reward s (π s) := by rfl

/-- Applied coordinate formula for `policyRewardVec`. -/
@[simp] theorem policyRewardVec_apply (π : S → A) (s : S) :
    policyRewardVec M π s = M.reward s (π s) := by rfl

/-- Matrix-vector form of the Bellman policy evaluation operator. -/
theorem bellmanPolicyOp_eq_reward_add_smul_mulVec (π : S → A) (V : S → ℝ) :
    bellmanPolicyOp M π V =
      policyRewardVec M π + M.discount • (policyTransitionMatrix M π).mulVec V :=
  funext fun s => by
    simp [bellmanPolicyOp_apply, bellmanActionValue_apply, policyRewardVec_apply,
      policyTransitionMatrix_apply, Matrix.mulVec, dotProduct]

/-- The discounted resolvent matrix `(I - γ P_π)⁻¹` of policy `π`. -/
noncomputable def discountResolventMatrix [DecidableEq S] (π : S → A) : Matrix S S ℝ :=
  (1 - M.discount • policyTransitionMatrix M π)⁻¹

/-- Unapplied definitional equation for `discountResolventMatrix`. -/
theorem discountResolventMatrix_def [DecidableEq S] (π : S → A) :
    discountResolventMatrix M π = (1 - M.discount • policyTransitionMatrix M π)⁻¹ := by rfl

private lemma one_sub_discount_mulVec_apply [DecidableEq S] (π : S → A) (v : S → ℝ) (s : S) :
    ((1 - M.discount • policyTransitionMatrix M π).mulVec v) s =
      v s - M.discount * ∑ s', M.transition s (π s) s' * v s' := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp [Matrix.mulVec, dotProduct, policyTransitionMatrix_apply]

private lemma one_sub_discount_mulVec_eq_zero_imp [DecidableEq S] (π : S → A) {v : S → ℝ}
    (hv : (1 - M.discount • policyTransitionMatrix M π).mulVec v = 0) : v = 0 := by
  by_contra hne
  have ⟨s₁, hs₁⟩ : ∃ s, v s ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' ⟨s₁, Finset.mem_univ s₁⟩ (fun s => |v s|)
  have hmax : ∀ s, |v s| ≤ |v s₀| :=
    fun s => hs₀ ▸ Finset.le_sup' (f := fun t => |v t|) (Finset.mem_univ s)
  have hpos : 0 < |v s₀| := lt_of_lt_of_le (abs_pos.mpr hs₁) (hmax s₁)
  have hrow := congr_fun hv s₀; rw [one_sub_discount_mulVec_apply, Pi.zero_apply] at hrow
  have hvs₀ : v s₀ = M.discount * ∑ s', M.transition s₀ (π s₀) s' * v s' := sub_eq_zero.mp hrow
  have hbound : |v s₀| ≤ M.discount * |v s₀| := calc
    |v s₀| = M.discount * |∑ s', M.transition s₀ (π s₀) s' * v s'| := by
          rw [hvs₀, abs_mul, abs_of_nonneg M.discount_nonneg]
    _ ≤ M.discount * ∑ s', |M.transition s₀ (π s₀) s' * v s'| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) M.discount_nonneg
    _ = M.discount * ∑ s', M.transition s₀ (π s₀) s' * |v s'| := by
          congr 1; exact Finset.sum_congr rfl fun s' _ => by
            rw [abs_mul, abs_of_nonneg (M.transition_nonneg s₀ (π s₀) s')]
    _ ≤ M.discount * ∑ s', M.transition s₀ (π s₀) s' * |v s₀| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (hmax s')
              (M.transition_nonneg s₀ (π s₀) s')) M.discount_nonneg
    _ = M.discount * |v s₀| := by rw [← Finset.sum_mul, M.transition_sum_one s₀ (π s₀), one_mul]
  nlinarith [M.discount_lt_one]

/-- The matrix `I - γ P_π` is invertible (a unit in `Matrix S S ℝ`). -/
theorem isUnit_one_sub_discount_mul_policyTransitionMatrix [DecidableEq S] (π : S → A) :
    IsUnit (1 - M.discount • policyTransitionMatrix M π) := by
  let B : Matrix S S ℝ := 1 - M.discount • policyTransitionMatrix M π
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun v hv => one_sub_discount_mulVec_eq_zero_imp M π hv
  let e : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) :=
    LinearEquiv.ofBijective B.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let C : Matrix S S ℝ := Matrix.of fun i j => e.symm (Pi.single j 1) i
  have hCmul : ∀ v : S → ℝ, C.mulVec v = e.symm v := fun v => by
    have hv : v = ∑ j : S, v j • Pi.single j (1 : ℝ) :=
      funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, C, Matrix.of_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hBC : B * C = 1 := by
    ext i j; let ej : S → ℝ := Pi.single j 1
    have h1 : ((B * C).mulVec ej) i = ej i := by
      rw [← Matrix.mulVec_mulVec, hCmul]; exact congr_fun (e.apply_symm_apply ej) i
    simpa [ej, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  have hCB : C * B = 1 := by
    ext i j; let ej : S → ℝ := Pi.single j 1
    have h1 : ((C * B).mulVec ej) i = ej i := by
      rw [← Matrix.mulVec_mulVec, hCmul]; exact congr_fun (e.symm_apply_apply ej) i
    simpa [ej, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  exact isUnit_iff_exists.mpr ⟨C, hBC, hCB⟩

/-- Right-inverse identity `(I - γ P_π) (I - γ P_π)⁻¹ = I`. -/
theorem one_sub_discount_mul_discountResolventMatrix [DecidableEq S] (π : S → A) :
    (1 - M.discount • policyTransitionMatrix M π) * discountResolventMatrix M π = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_discount_mul_policyTransitionMatrix M π))

/-- Left-inverse identity `(I - γ P_π)⁻¹ (I - γ P_π) = I`. -/
theorem discountResolventMatrix_mul_one_sub_discount [DecidableEq S] (π : S → A) :
    discountResolventMatrix M π * (1 - M.discount • policyTransitionMatrix M π) = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_discount_mul_policyTransitionMatrix M π))

/-- Uniqueness characterization of `discountResolventMatrix`. -/
theorem discountResolventMatrix_unique [DecidableEq S] (π : S → A) {X : Matrix S S ℝ}
    (hX : (1 - M.discount • policyTransitionMatrix M π) * X = 1) :
    X = discountResolventMatrix M π := calc
  X = (discountResolventMatrix M π * (1 - M.discount • policyTransitionMatrix M π)) * X := by
        rw [discountResolventMatrix_mul_one_sub_discount, one_mul]
  _ = discountResolventMatrix M π * ((1 - M.discount • policyTransitionMatrix M π) * X) :=
        Matrix.mul_assoc _ _ _
  _ = discountResolventMatrix M π := by rw [hX, mul_one]

/-- The discounted resolvent preserves nonnegativity of vectors (discrete minimum principle). -/
theorem discountResolventMatrix_mulVec_nonneg [DecidableEq S] (π : S → A)
    {w : S → ℝ} (hw : 0 ≤ w) : 0 ≤ (discountResolventMatrix M π).mulVec w := by
  set u := (discountResolventMatrix M π).mulVec w
  have hu : (1 - M.discount • policyTransitionMatrix M π).mulVec u = w := by
    rw [Matrix.mulVec_mulVec, one_sub_discount_mul_discountResolventMatrix, Matrix.one_mulVec]
  by_contra hnot
  have ⟨s₁, hs₁⟩ : ∃ s, u s < 0 := by by_contra hall; push Not at hall; exact hnot hall
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_inf' ⟨s₁, Finset.mem_univ s₁⟩ u
  have hmin : ∀ s, u s₀ ≤ u s := fun s => hs₀ ▸ Finset.inf'_le u (Finset.mem_univ s)
  have hneg : u s₀ < 0 := lt_of_le_of_lt (hmin s₁) hs₁
  have hrow := congr_fun hu s₀; rw [one_sub_discount_mulVec_apply] at hrow
  have hws₀ : 0 ≤ w s₀ := hw s₀
  have hge : M.discount * u s₀ ≤ u s₀ := calc
    M.discount * u s₀ = M.discount * ∑ s', M.transition s₀ (π s₀) s' * u s₀ := by
          rw [← Finset.sum_mul, M.transition_sum_one s₀ (π s₀), one_mul]
    _ ≤ M.discount * ∑ s', M.transition s₀ (π s₀) s' * u s' :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (hmin s')
              (M.transition_nonneg s₀ (π s₀) s')) M.discount_nonneg
    _ ≤ u s₀ := by linarith
  nlinarith [M.discount_lt_one]

/-- Every entry of the discounted resolvent matrix is nonnegative. -/
theorem discountResolventMatrix_nonneg [DecidableEq S] (π : S → A) (i j : S) :
    0 ≤ discountResolventMatrix M π i j := by
  have hsingle : (0 : S → ℝ) ≤ Pi.single j (1 : ℝ) := fun k => by by_cases hk : k = j <;> simp [hk]
  simpa [Matrix.mulVec_single] using discountResolventMatrix_mulVec_nonneg M π hsingle i

/-- For any nonnegative vector `w`, the resolvent satisfies `w ≤ (I - γ P_π)⁻¹ w` entrywise. -/
theorem le_discountResolventMatrix_mulVec [DecidableEq S] (π : S → A)
    {w : S → ℝ} (hw : 0 ≤ w) (i : S) : w i ≤ (discountResolventMatrix M π).mulVec w i := by
  set u := (discountResolventMatrix M π).mulVec w
  have hu_nonneg : 0 ≤ u := discountResolventMatrix_mulVec_nonneg M π hw
  have hu : (1 - M.discount • policyTransitionMatrix M π).mulVec u = w := by
    rw [Matrix.mulVec_mulVec, one_sub_discount_mul_discountResolventMatrix, Matrix.one_mulVec]
  have hrow := congr_fun hu i; rw [one_sub_discount_mulVec_apply] at hrow
  have hsum : 0 ≤ M.discount * ∑ s', M.transition i (π i) s' * u s' := mul_nonneg M.discount_nonneg
    (Finset.sum_nonneg fun s' _ => mul_nonneg (M.transition_nonneg i (π i) s') (hu_nonneg s'))
  linarith

/-- Every diagonal entry of the discounted resolvent matrix is at least `1`. -/
theorem one_le_discountResolventMatrix_diag [DecidableEq S] (π : S → A) (i : S) :
    1 ≤ discountResolventMatrix M π i i := by
  have hsingle : (0 : S → ℝ) ≤ Pi.single i (1 : ℝ) := fun k => by by_cases hk : k = i <;> simp [hk]
  simpa [Matrix.mulVec_single] using le_discountResolventMatrix_mulVec M π hsingle i

/-- Every row of the discounted resolvent sums to `(1 - γ)⁻¹`. -/
theorem discountResolventMatrix_rowSum [DecidableEq S] (π : S → A) (i : S) :
    ∑ j, discountResolventMatrix M π i j = (1 - M.discount)⁻¹ := by
  let ones : S → ℝ := fun _ => 1
  have hB : (1 - M.discount • policyTransitionMatrix M π).mulVec ones =
      (1 - M.discount) • ones := funext fun s => by
    rw [one_sub_discount_mulVec_apply]
    simp only [ones, mul_one, Pi.smul_apply, smul_eq_mul, M.transition_sum_one s (π s)]
  have hR : (discountResolventMatrix M π).mulVec ((1 - M.discount) • ones) = ones := by
    rw [← hB, Matrix.mulVec_mulVec, discountResolventMatrix_mul_one_sub_discount, Matrix.one_mulVec]
  rw [Matrix.mulVec_smul] at hR
  have hi := congr_fun hR i; simp only [ones, Pi.smul_apply, smul_eq_mul] at hi
  simpa [Matrix.mulVec, dotProduct, ones] using eq_inv_of_mul_eq_one_right hi

/-- Exact resolvent formula `V_π = (I - γ P_π)⁻¹ r_π`. -/
theorem policyValue_eq_discountResolventMatrix_mulVec [DecidableEq S] (π : S → A) :
    policyValue M π = (discountResolventMatrix M π).mulVec (policyRewardVec M π) := by
  have hfix : (1 - M.discount • policyTransitionMatrix M π).mulVec (policyValue M π) =
      policyRewardVec M π := funext fun s => by
    have h := congr_fun (bellmanPolicyOp_policyValue M π) s
    rw [one_sub_discount_mulVec_apply]
    simp only [bellmanPolicyOp_apply, bellmanActionValue_apply] at h
    simp only [policyRewardVec_apply]; linarith
  rw [← hfix, Matrix.mulVec_mulVec, discountResolventMatrix_mul_one_sub_discount, Matrix.one_mulVec]

/-- Exact performance-difference identity:
`V_π - V_{π'} = (I - γ P_π)⁻¹ (T_π V_{π'} - V_{π'})`. -/
theorem performanceDifference_eq [DecidableEq S] (π π' : S → A) :
    policyValue M π - policyValue M π' =
      (discountResolventMatrix M π).mulVec
        (bellmanPolicyOp M π (policyValue M π') - policyValue M π') := by
  have hlin : (1 - M.discount • policyTransitionMatrix M π).mulVec
        (policyValue M π - policyValue M π') =
        bellmanPolicyOp M π (policyValue M π') - policyValue M π' := funext fun s => by
    have hπ := congr_fun (bellmanPolicyOp_policyValue M π) s
    rw [one_sub_discount_mulVec_apply]
    simp only [Pi.sub_apply, bellmanPolicyOp_apply, bellmanActionValue_apply] at hπ ⊢
    rw [Finset.sum_congr rfl fun _ _ => mul_sub _ _ _, Finset.sum_sub_distrib]; linarith
  rw [← hlin, Matrix.mulVec_mulVec, discountResolventMatrix_mul_one_sub_discount, Matrix.one_mulVec]

/-- Monotone policy improvement: `V_{π'} ≤ T_π V_{π'}` implies `V_{π'} ≤ V_π`. -/
theorem policyValue_le_of_le_bellmanPolicyOp {π π' : S → A}
    (h : policyValue M π' ≤ bellmanPolicyOp M π (policyValue M π')) :
    policyValue M π' ≤ policyValue M π := le_policyValue_of_le_bellmanPolicyOp M π h

/-- Strict monotone policy improvement: if `V_{π'} ≤ T_π V_{π'}` with strict inequality at some
state, then `V_{π'} < V_π`. -/
theorem policyValue_lt_of_lt_bellmanPolicyOp {π π' : S → A}
    (hle : policyValue M π' ≤ bellmanPolicyOp M π (policyValue M π'))
    (hlt : ∃ s, policyValue M π' s < bellmanPolicyOp M π (policyValue M π') s) :
    policyValue M π' < policyValue M π := by
  classical
  refine lt_of_le_of_ne (policyValue_le_of_le_bellmanPolicyOp M hle) fun heq => ?_
  obtain ⟨s, hs⟩ := hlt
  have hnonneg : (0 : S → ℝ) ≤ bellmanPolicyOp M π (policyValue M π') - policyValue M π' :=
    fun t => sub_nonneg.mpr (hle t)
  have hdiff := congr_fun (performanceDifference_eq M π π') s
  have hge := le_discountResolventMatrix_mulVec M π hnonneg s
  simp only [Pi.sub_apply] at hdiff hge
  have hzero : policyValue M π s - policyValue M π' s = 0 := by rw [heq, sub_self]
  linarith

end ResolventAndPerformanceDifference

/-! ### 4. Howard's Policy Iteration, Finite Termination, and Ye's Strongly Polynomial Bound -/

section HowardAndYe

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]
variable (M : DiscountedMarkovDecisionProcess S A)

/-- One step of Howard's policy improvement: keep `π s` whenever it already achieves the Bellman
maximum for `V_π`, and otherwise replace it by a greedy action. -/
noncomputable def howardImprovePolicy [Nonempty A] (π : S → A) : S → A :=
  fun s =>
    @ite A (bellmanActionValue M (policyValue M π) s (π s) =
      bellmanOptOp M (policyValue M π) s) (Classical.propDecidable _)
      (π s) (greedyPolicy M (policyValue M π) s)

/-- Unapplied definitional equation for `howardImprovePolicy`. -/
theorem howardImprovePolicy_def [Nonempty A] (π : S → A) :
    howardImprovePolicy M π = fun s =>
      @ite A (bellmanActionValue M (policyValue M π) s (π s) =
        bellmanOptOp M (policyValue M π) s) (Classical.propDecidable _)
        (π s) (greedyPolicy M (policyValue M π) s) := by rfl

/-- `howardImprovePolicy M π` is greedy with respect to `policyValue M π`. -/
theorem isGreedyPolicy_howardImprovePolicy [Nonempty A] (π : S → A) :
    IsGreedyPolicy M (policyValue M π) (howardImprovePolicy M π) := fun s => by
  rw [howardImprovePolicy_def]; dsimp only
  split_ifs with h
  · exact h
  · exact isGreedyPolicy_greedyPolicy M (policyValue M π) s

/-- `howardImprovePolicy M π` leaves any optimal policy unchanged. -/
theorem howardImprovePolicy_eq_self_of_policyValue_eq_optValue [Nonempty A] {π : S → A}
    (hπ : policyValue M π = optValue M) : howardImprovePolicy M π = π := funext fun s => by
  rw [howardImprovePolicy_def]; dsimp only
  have hcond : bellmanActionValue M (policyValue M π) s (π s) =
      bellmanOptOp M (policyValue M π) s := by
    have h1 := congr_fun (bellmanPolicyOp_policyValue M π) s
    have h2 := congr_fun (bellmanOptOp_optValue M) s
    rw [bellmanPolicyOp_apply] at h1; rw [hπ, h2]; simpa [hπ] using h1
  exact ite_eq_left_iff.mpr fun hne => (hne hcond).elim

/-- Howard's policy iteration sequence starting from `π₀`. -/
noncomputable def howardPolicyIter [Nonempty A] (π₀ : S → A) : ℕ → (S → A) :=
  Nat.rec π₀ (fun _ π => howardImprovePolicy M π)

/-- Base step of Howard's policy iteration. -/
@[simp] theorem howardPolicyIter_zero [Nonempty A] (π₀ : S → A) :
    howardPolicyIter M π₀ 0 = π₀ := by rfl

/-- Recursive step of Howard's policy iteration. -/
@[simp] theorem howardPolicyIter_succ [Nonempty A] (π₀ : S → A) (k : ℕ) :
    howardPolicyIter M π₀ (k + 1) = howardImprovePolicy M (howardPolicyIter M π₀ k) := by rfl

/-- Semigroup property of Howard's policy iteration. -/
theorem howardPolicyIter_add [Nonempty A] (π₀ : S → A) (k d : ℕ) :
    howardPolicyIter M π₀ (k + d) = howardPolicyIter M (howardPolicyIter M π₀ k) d := by
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, howardPolicyIter_succ, howardPolicyIter_succ, ih]

private lemma howard_step_le [Nonempty A] (π : S → A) :
    policyValue M π ≤ policyValue M (howardImprovePolicy M π) := by
  apply policyValue_le_of_le_bellmanPolicyOp
  rw [(isGreedyPolicy_iff M (policyValue M π) (howardImprovePolicy M π)).mp
    (isGreedyPolicy_howardImprovePolicy M π)]
  exact (bellmanPolicyOp_policyValue M π).ge.trans
    (bellmanPolicyOp_le_bellmanOptOp M π (policyValue M π))

private lemma howard_step_lt [Nonempty A] {π : S → A} (hne : policyValue M π ≠ optValue M) :
    policyValue M π < policyValue M (howardImprovePolicy M π) := by
  have hgreedy := (isGreedyPolicy_iff M (policyValue M π) (howardImprovePolicy M π)).mp
    (isGreedyPolicy_howardImprovePolicy M π)
  have hle : policyValue M π ≤ bellmanPolicyOp M (howardImprovePolicy M π) (policyValue M π) := by
    rw [hgreedy]
    exact (bellmanPolicyOp_policyValue M π).ge.trans
      (bellmanPolicyOp_le_bellmanOptOp M π (policyValue M π))
  refine policyValue_lt_of_lt_bellmanPolicyOp M hle ?_
  by_contra hall; push Not at hall
  exact hne (optValue_unique M (funext fun s => by
    have h1 := hle s; have h2 := hall s; rw [hgreedy] at h1 h2; exact le_antisymm h2 h1))

private lemma howard_step_norm_le [Nonempty A] (π : S → A) :
    ‖optValue M - policyValue M (howardImprovePolicy M π)‖ ≤
      M.discount * ‖optValue M - policyValue M π‖ := by
  have hmono : bellmanOptOp M (policyValue M π) ≤ policyValue M (howardImprovePolicy M π) := by
    calc bellmanOptOp M (policyValue M π)
        = bellmanPolicyOp M (howardImprovePolicy M π) (policyValue M π) :=
          ((isGreedyPolicy_iff M (policyValue M π) (howardImprovePolicy M π)).mp
            (isGreedyPolicy_howardImprovePolicy M π)).symm
      _ ≤ bellmanPolicyOp M (howardImprovePolicy M π) (policyValue M (howardImprovePolicy M π)) :=
          bellmanPolicyOp_mono M (howardImprovePolicy M π) (howard_step_le M π)
      _ = policyValue M (howardImprovePolicy M π) :=
          bellmanPolicyOp_policyValue M (howardImprovePolicy M π)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.discount_nonneg (norm_nonneg _))]
  intro s
  have hnonneg : 0 ≤ optValue M s - policyValue M (howardImprovePolicy M π) s :=
    sub_nonneg.mpr (policyValue_le_optValue M (howardImprovePolicy M π) s)
  have hupper : optValue M s - policyValue M (howardImprovePolicy M π) s ≤
      bellmanOptOp M (optValue M) s - bellmanOptOp M (policyValue M π) s := by
    rw [bellmanOptOp_optValue]; exact sub_le_sub_left (hmono s) (optValue M s)
  have hcontr : |bellmanOptOp M (optValue M) s - bellmanOptOp M (policyValue M π) s| ≤
      M.discount * ‖optValue M - policyValue M π‖ := by
    have h1 := dist_le_pi_dist (bellmanOptOp M (optValue M))
      (bellmanOptOp M (policyValue M π)) s
    have h2 : dist (bellmanOptOp M (optValue M)) (bellmanOptOp M (policyValue M π)) ≤
        M.discount * dist (optValue M) (policyValue M π) :=
      (contractingWith_bellmanOptOp M).dist_le_mul (optValue M) (policyValue M π)
    have h3 := h1.trans h2
    rwa [Real.dist_eq, dist_eq_norm] at h3
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hupper.trans ((le_abs_self _).trans hcontr)

/-- Monotonicity of values along Howard's policy iteration. -/
theorem howardPolicyIter_mono [Nonempty A] (π₀ : S → A) :
    Monotone (fun k => policyValue M (howardPolicyIter M π₀ k)) :=
  monotone_nat_of_le_succ fun k => howard_step_le M (howardPolicyIter M π₀ k)

/-- Geometric contraction of optimality gap under Howard's policy iteration. -/
theorem howardPolicyIter_norm_le [Nonempty A] (π₀ : S → A) (k : ℕ) :
    ‖optValue M - policyValue M (howardPolicyIter M π₀ k)‖ ≤
      M.discount ^ k * ‖optValue M - policyValue M π₀‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [howardPolicyIter_succ]
    calc ‖optValue M - policyValue M (howardImprovePolicy M (howardPolicyIter M π₀ k))‖
        ≤ M.discount * ‖optValue M - policyValue M (howardPolicyIter M π₀ k)‖ :=
          howard_step_norm_le M (howardPolicyIter M π₀ k)
      _ ≤ M.discount * (M.discount ^ k * ‖optValue M - policyValue M π₀‖) :=
          mul_le_mul_of_nonneg_left ih M.discount_nonneg
      _ = M.discount ^ (k + 1) * ‖optValue M - policyValue M π₀‖ := by rw [pow_succ']; ring

/-- Exponential decay bound `γ^k ≤ exp(-(1 - γ) k)` for the discount factor. -/
theorem discount_pow_le_exp (k : ℕ) : M.discount ^ k ≤ Real.exp (-(1 - M.discount) * k) := by
  have h1 : M.discount ≤ Real.exp (-(1 - M.discount)) := by
    linarith [Real.add_one_le_exp (-(1 - M.discount))]
  calc M.discount ^ k ≤ (Real.exp (-(1 - M.discount))) ^ k :=
        pow_le_pow_left₀ M.discount_nonneg h1 k
    _ = Real.exp (k * -(1 - M.discount)) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp (-(1 - M.discount) * k) := by ring_nf

/-- Howard's policy iteration theorem: monotone improvement, strict improvement prior to
optimality, geometric and exponential decay to `optValue`, and exact finite termination within
`Fintype.card A ^ Fintype.card S` iterations. -/
theorem howardPolicyIteration_monotone_finiteExact [Nonempty A] (π₀ : S → A) :
    (∀ k, policyValue M (howardPolicyIter M π₀ k) ≤
      policyValue M (howardPolicyIter M π₀ (k + 1))) ∧
    (∀ k, policyValue M (howardPolicyIter M π₀ k) ≠ optValue M →
      policyValue M (howardPolicyIter M π₀ k) <
        policyValue M (howardPolicyIter M π₀ (k + 1))) ∧
    (∀ k, ‖optValue M - policyValue M (howardPolicyIter M π₀ k)‖ ≤
        M.discount ^ k * ‖optValue M - policyValue M π₀‖ ∧
      ‖optValue M - policyValue M (howardPolicyIter M π₀ k)‖ ≤
        Real.exp (-(1 - M.discount) * k) * ‖optValue M - policyValue M π₀‖) ∧
    ∃ k ≤ Fintype.card A ^ Fintype.card S,
      ∀ n ≥ k, policyValue M (howardPolicyIter M π₀ n) = optValue M := by
  classical
  refine ⟨fun k => howard_step_le M (howardPolicyIter M π₀ k),
    fun k hne => howard_step_lt M hne, fun k => ⟨howardPolicyIter_norm_le M π₀ k,
      (howardPolicyIter_norm_le M π₀ k).trans
        (mul_le_mul_of_nonneg_right (discount_pow_le_exp M k) (norm_nonneg _))⟩, ?_⟩
  let N := Fintype.card A ^ Fintype.card S
  have hex : ∃ k ≤ N, policyValue M (howardPolicyIter M π₀ k) = optValue M := by
    by_contra hnone; push Not at hnone
    have hlt_ne : ∀ i j : Fin (N + 1), i.1 < j.1 →
        howardPolicyIter M π₀ i.1 ≠ howardPolicyIter M π₀ j.1 := fun i j hlt hij => by
      have hltV : policyValue M (howardPolicyIter M π₀ i.1) <
          policyValue M (howardPolicyIter M π₀ j.1) :=
        lt_of_lt_of_le (howard_step_lt M (hnone i.1 (Nat.lt_succ_iff.mp i.2)))
          (howardPolicyIter_mono M π₀ (Nat.succ_le_of_lt hlt))
      rw [hij] at hltV; exact lt_irrefl _ hltV
    have hinj : Function.Injective (fun i : Fin (N + 1) => howardPolicyIter M π₀ i.1) := by
      intro i j hij; dsimp only at hij; by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hlt_ne i j hlt hij
      · exact hlt_ne j i hgt hij.symm
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_fun] at hcard; omega
  obtain ⟨k, hkN, hkOpt⟩ := hex
  exact ⟨k, hkN, fun n hn =>
    le_antisymm (policyValue_le_optValue M _) (hkOpt ▸ howardPolicyIter_mono M π₀ hn)⟩

/-- Explicit logarithmic threshold guaranteeing `γ^m < 1 - γ`. -/
theorem discount_pow_lt_one_sub_of_log_lt {m : ℕ}
    (hm : (1 - M.discount)⁻¹ * Real.log (1 - M.discount)⁻¹ < m) :
    M.discount ^ m < 1 - M.discount := by
  have hpos := M.one_sub_discount_pos
  have hlog : Real.log (1 - M.discount)⁻¹ < (1 - M.discount) * m := by
    have := mul_lt_mul_of_pos_left hm hpos
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at this
  have hneg : -(1 - M.discount) * m < Real.log (1 - M.discount) := by
    rw [Real.log_inv] at hlog; linarith
  calc M.discount ^ m ≤ Real.exp (-(1 - M.discount) * m) := discount_pow_le_exp M m
    _ < Real.exp (Real.log (1 - M.discount)) := Real.exp_lt_exp.mpr hneg
    _ = 1 - M.discount := Real.exp_log hpos

/-- For every discounted MDP, there exists `m : ℕ` with `γ^m < 1 - γ`. -/
theorem exists_discount_pow_lt_one_sub : ∃ m : ℕ, M.discount ^ m < 1 - M.discount := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 - M.discount)⁻¹ * Real.log (1 - M.discount)⁻¹)
  exact ⟨m, discount_pow_lt_one_sub_of_log_lt M hm⟩

private lemma optValue_sub_policyValue_eq_resolvent_gap [Nonempty A] [DecidableEq S] (π : S → A) :
    optValue M - policyValue M π = (discountResolventMatrix M π).mulVec
      (fun s => optValue M s - bellmanActionValue M (optValue M) s (π s)) := by
  have hlin : (1 - M.discount • policyTransitionMatrix M π).mulVec (optValue M - policyValue M π) =
      fun s => optValue M s - bellmanActionValue M (optValue M) s (π s) := funext fun s => by
    have hπ := congr_fun (bellmanPolicyOp_policyValue M π) s
    rw [one_sub_discount_mulVec_apply]
    simp only [Pi.sub_apply, bellmanPolicyOp_apply, bellmanActionValue_apply] at hπ ⊢
    rw [Finset.sum_congr rfl fun _ _ => mul_sub _ _ _, Finset.sum_sub_distrib]; linarith
  rw [← hlin, Matrix.mulVec_mulVec, discountResolventMatrix_mul_one_sub_discount, Matrix.one_mulVec]

/-- Ye's strongly polynomial action-elimination theorem: for any `m` satisfying `γ^m < 1 - γ`,
Howard's policy iteration reaches the exact optimal value function within
`|S| * (|A| - 1) * m` iterations. -/
theorem howardPolicyIter_ye_stronglyPolynomial [Nonempty A] (π₀ : S → A) {m : ℕ}
    (hm : M.discount ^ m < 1 - M.discount) :
    policyValue M (howardPolicyIter M π₀ (Fintype.card S * (Fintype.card A - 1) * m)) =
      optValue M := by
  classical
  let K := Fintype.card S * (Fintype.card A - 1)
  by_contra hne
  have hnotOpt : ∀ j : Fin (K + 1),
      policyValue M (howardPolicyIter M π₀ (j.1 * m)) ≠ optValue M := fun j hj =>
    hne (le_antisymm (policyValue_le_optValue M _)
      (hj ▸ howardPolicyIter_mono M π₀ (Nat.mul_le_mul_right m (Nat.lt_succ_iff.mp j.2))))
  let gap : (S → A) → S → ℝ :=
    fun π s => optValue M s - bellmanActionValue M (optValue M) s (π s)
  have hgap_nonneg : ∀ π s, 0 ≤ gap π s := fun π s => by
    have h1 := bellmanActionValue_le_bellmanOptOp M (optValue M) s (π s)
    rw [bellmanOptOp_optValue] at h1; exact sub_nonneg.mpr h1
  have hgap_le_norm : ∀ π s, gap π s ≤ ‖optValue M - policyValue M π‖ := fun π s => by
    have hdiff := congr_fun (optValue_sub_policyValue_eq_resolvent_gap M π) s
    rw [Pi.sub_apply] at hdiff
    have hge := le_discountResolventMatrix_mulVec M π (hgap_nonneg π) s
    have hleN : |optValue M s - policyValue M π s| ≤ ‖optValue M - policyValue M π‖ := by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (optValue M - policyValue M π) s
    linarith [le_abs_self (optValue M s - policyValue M π s)]
  have hnorm_le_gap : ∀ π, ‖optValue M - policyValue M π‖ ≤ (1 - M.discount)⁻¹ * ‖gap π‖ :=
    fun π => (pi_norm_le_iff_of_nonneg
      (mul_nonneg (inv_nonneg.mpr M.one_sub_discount_pos.le) (norm_nonneg _))).mpr fun s => by
      have hdiff := congr_fun (optValue_sub_policyValue_eq_resolvent_gap M π) s
      rw [Pi.sub_apply] at hdiff
      rw [Pi.sub_apply, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (policyValue_le_optValue M π s)), hdiff]
      calc (discountResolventMatrix M π).mulVec (gap π) s
          = ∑ s', discountResolventMatrix M π s s' * gap π s' := rfl
        _ ≤ ∑ s', discountResolventMatrix M π s s' * ‖gap π‖ := Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (by
              have := norm_le_pi_norm (gap π) s'
              rwa [Real.norm_eq_abs, abs_of_nonneg (hgap_nonneg π s')] at this)
              (discountResolventMatrix_nonneg M π s s')
        _ = (1 - M.discount)⁻¹ * ‖gap π‖ := by rw [← Finset.sum_mul, discountResolventMatrix_rowSum]
  have hS_ne : (Finset.univ : Finset S).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hne (funext fun s => absurd (Finset.mem_univ s) (by simp [hempty]))
  have hpick : ∀ j : Fin (K + 1), ∃ s : S,
      0 < gap (howardPolicyIter M π₀ (j.1 * m)) s ∧
      ‖gap (howardPolicyIter M π₀ (j.1 * m))‖ = gap (howardPolicyIter M π₀ (j.1 * m)) s := by
    intro j; let πj := howardPolicyIter M π₀ (j.1 * m)
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' hS_ne (gap πj)
    have hmax : ∀ s, gap πj s ≤ gap πj s₀ :=
      fun s => hs₀ ▸ Finset.le_sup' (f := gap πj) (Finset.mem_univ s)
    have hnorm : ‖gap πj‖ = gap πj s₀ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (hgap_nonneg πj s₀)).mpr fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgap_nonneg πj s)]; exact hmax s)
      (by have := norm_le_pi_norm (gap πj) s₀
          rwa [Real.norm_eq_abs, abs_of_nonneg (hgap_nonneg πj s₀)] at this)
    have hpos : 0 < gap πj s₀ := by
      by_contra hle0
      have hzero : gap πj s₀ = 0 := le_antisymm (not_lt.mp hle0) (hgap_nonneg πj s₀)
      exact hnotOpt j (sub_eq_zero.mp (norm_le_zero_iff.mp
        ((hnorm_le_gap πj).trans_eq (by rw [hnorm, hzero, mul_zero])))).symm
    exact ⟨s₀, hpos, hnorm⟩
  let nonOpt : Finset (S × A) :=
    Finset.univ.filter fun p => bellmanActionValue M (optValue M) p.1 p.2 < optValue M p.1
  let f : Fin (K + 1) → {p : S × A // p ∈ nonOpt} := fun j =>
    ⟨((hpick j).choose, howardPolicyIter M π₀ (j.1 * m) (hpick j).choose), by
      simp only [nonOpt, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos := (hpick j).choose_spec.1; dsimp only [gap] at hpos; linarith⟩
  have hlt_ne : ∀ i j : Fin (K + 1), i.1 < j.1 → f i ≠ f j := fun i j hlt hij => by
    let si := (hpick i).choose; let πi := howardPolicyIter M π₀ (i.1 * m)
    let πj := howardPolicyIter M π₀ (j.1 * m)
    have hpair : (si, πi si) = ((hpick j).choose, πj (hpick j).choose) := congr_arg Subtype.val hij
    have ha_eq : πi si = πj si := by
      have hs : si = (hpick j).choose := congr_arg Prod.fst hpair
      have ha : πi si = πj (hpick j).choose := congr_arg Prod.snd hpair
      rw [← hs] at ha; exact ha
    have hd_ge : m ≤ j.1 * m - i.1 * m := by
      have h1 : (i.1 + 1) * m ≤ j.1 * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hiter : πj = howardPolicyIter M πi (j.1 * m - i.1 * m) := by
      have hsum : i.1 * m + (j.1 * m - i.1 * m) = j.1 * m :=
        Nat.add_sub_of_le (Nat.mul_le_mul_right m (le_of_lt hlt))
      dsimp only [πj, πi]; conv_lhs => rw [← hsum]; rw [howardPolicyIter_add]
    have hcontr : M.discount ^ m * (1 - M.discount)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ M.one_sub_discount_pos]; simpa using hm
    have hgap_lt : gap πj si < gap πi si := calc
      gap πj si ≤ ‖optValue M - policyValue M πj‖ := hgap_le_norm πj si
      _ ≤ M.discount ^ (j.1 * m - i.1 * m) * ‖optValue M - policyValue M πi‖ := by
            rw [hiter]; exact howardPolicyIter_norm_le M πi (j.1 * m - i.1 * m)
      _ ≤ M.discount ^ m * ‖optValue M - policyValue M πi‖ := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one M.discount_nonneg M.discount_lt_one.le hd_ge) (norm_nonneg _)
      _ ≤ M.discount ^ m * ((1 - M.discount)⁻¹ * ‖gap πi‖) :=
            mul_le_mul_of_nonneg_left (hnorm_le_gap πi) (pow_nonneg M.discount_nonneg m)
      _ = (M.discount ^ m * (1 - M.discount)⁻¹) * gap πi si := by
            rw [(hpick i).choose_spec.2]; ring
      _ < 1 * gap πi si := mul_lt_mul_of_pos_right hcontr (hpick i).choose_spec.1
      _ = gap πi si := one_mul _
    have hgap_eq : gap πj si = gap πi si := by dsimp only [gap]; rw [ha_eq]
    linarith
  have hfinj : Function.Injective f := fun i j hij => by
    by_contra hne_ij; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
    · exact hlt_ne i j hlt hij
    · exact hlt_ne j i hgt hij.symm
  have hcard_le : K + 1 ≤ nonOpt.card := by
    simpa [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hfinj
  let optImg : Finset (S × A) := Finset.univ.image fun s : S => (s, greedyPolicy M (optValue M) s)
  have hdisj : Disjoint nonOpt optImg := Finset.disjoint_left.mpr fun p hpNon hpOpt => by
    simp only [nonOpt, Finset.mem_filter, Finset.mem_univ, true_and] at hpNon
    simp only [optImg, Finset.mem_image, Finset.mem_univ, true_and] at hpOpt
    obtain ⟨s, rfl⟩ := hpOpt
    have hgreedy := isGreedyPolicy_greedyPolicy M (optValue M) s
    rw [bellmanOptOp_optValue] at hgreedy; linarith
  have hcard_sum : nonOpt.card + optImg.card ≤ Fintype.card (S × A) := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  rw [Finset.card_image_of_injective _ (fun _ _ h => congr_arg Prod.fst h), Finset.card_univ,
    Fintype.card_prod] at hcard_sum
  have hK : Fintype.card S * (Fintype.card A - 1) + Fintype.card S =
      Fintype.card S * Fintype.card A := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  omega

end HowardAndYe

/-! ### 5. Exact Primal-Dual Linear Programming Formulation of `optValue` -/

section PrimalDualLP

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]
variable (M : DiscountedMarkovDecisionProcess S A)

/-- Primal LP feasibility: `V` satisfies all Bellman inequalities
`r(s, a) + γ ∑_{s'} P(s, a, s') V(s') ≤ V(s)`. -/
def IsPrimalBellmanFeasible (V : S → ℝ) : Prop := ∀ s a, bellmanActionValue M V s a ≤ V s

/-- Unapplied definitional equation for `IsPrimalBellmanFeasible`. -/
theorem isPrimalBellmanFeasible_def :
    IsPrimalBellmanFeasible M = fun V => ∀ s a, bellmanActionValue M V s a ≤ V s := by rfl

/-- Primal LP feasibility is equivalent to `T* V ≤ V`. -/
theorem isPrimalBellmanFeasible_iff [Nonempty A] (V : S → ℝ) :
    IsPrimalBellmanFeasible M V ↔ bellmanOptOp M V ≤ V :=
  ⟨fun h s => by simp only [bellmanOptOp_apply]; exact Finset.sup'_le _ _ fun a _ => h s a,
   fun h s a => (bellmanActionValue_le_bellmanOptOp M V s a).trans (h s)⟩

/-- Dual LP (occupancy measure) feasibility for nonnegative state weights `c`:
`x ≥ 0` and `∑_a x(s', a) - γ ∑_{s, a} P(s, a, s') x(s, a) = c(s')`. -/
def IsDualOccupancyFeasible (c : S → ℝ) (x : S × A → ℝ) : Prop :=
  (∀ sa, 0 ≤ x sa) ∧
    ∀ s', ∑ a, x (s', a) - M.discount * ∑ s, ∑ a, M.transition s a s' * x (s, a) = c s'

/-- Unapplied definitional equation for `IsDualOccupancyFeasible`. -/
theorem isDualOccupancyFeasible_def (c : S → ℝ) :
    IsDualOccupancyFeasible M c = fun x => (∀ sa, 0 ≤ x sa) ∧
      ∀ s', ∑ a, x (s', a) - M.discount * ∑ s, ∑ a, M.transition s a s' * x (s, a) = c s' := by rfl

/-- `optValue M` is primal Bellman feasible. -/
theorem isPrimalBellmanFeasible_optValue [Nonempty A] :
    IsPrimalBellmanFeasible M (optValue M) :=
  (isPrimalBellmanFeasible_iff M (optValue M)).mpr (bellmanOptOp_optValue M).le

/-- Every primal Bellman-feasible vector dominates `optValue M` pointwise. -/
theorem optValue_le_of_isPrimalBellmanFeasible [Nonempty A] {V : S → ℝ}
    (hV : IsPrimalBellmanFeasible M V) : optValue M ≤ V :=
  optValue_le_of_bellmanOptOp_le M ((isPrimalBellmanFeasible_iff M V).mp hV)

/-- Primal LP optimality: for any nonnegative weights `c`, `optValue M` minimizes `∑_s c_s V_s`
over all primal Bellman-feasible `V`. -/
theorem sum_mul_optValue_le_of_isPrimalBellmanFeasible [Nonempty A] {c V : S → ℝ}
    (hc : ∀ s, 0 ≤ c s) (hV : IsPrimalBellmanFeasible M V) :
    ∑ s, c s * optValue M s ≤ ∑ s, c s * V s :=
  Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (optValue_le_of_isPrimalBellmanFeasible M hV s) (hc s)

/-- Strict uniqueness of the primal LP minimizer for strictly positive weights `c > 0`. -/
theorem sum_mul_optValue_eq_iff_of_isPrimalBellmanFeasible [Nonempty A] {c V : S → ℝ}
    (hc : ∀ s, 0 < c s) (hV : IsPrimalBellmanFeasible M V) :
    ∑ s, c s * optValue M s = ∑ s, c s * V s ↔ V = optValue M := by
  refine ⟨fun heq => ?_, fun hEq => by rw [hEq]⟩
  have hle := optValue_le_of_isPrimalBellmanFeasible M hV
  have hdiff : ∑ s, c s * (V s - optValue M s) = 0 := by
    rw [Finset.sum_congr rfl fun _ _ => mul_sub _ _ _, Finset.sum_sub_distrib]; linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (hc s).le (sub_nonneg.mpr (hle s))).mp hdiff
  funext s
  rcases mul_eq_zero.mp (hterm s (Finset.mem_univ s)) with hcs | hsub
  · exact absurd hcs (ne_of_gt (hc s))
  · exact sub_eq_zero.mp hsub

/-- Weak LP duality: any dual-feasible occupancy measure `x` yields a lower bound on the primal
objective of any primal Bellman-feasible value function `V`. -/
theorem mdp_lp_weakDuality {c V : S → ℝ} {x : S × A → ℝ}
    (hV : IsPrimalBellmanFeasible M V) (hx : IsDualOccupancyFeasible M c x) :
    ∑ s, ∑ a, M.reward s a * x (s, a) ≤ ∑ s, c s * V s := by
  have hstep : ∑ s, ∑ a, M.reward s a * x (s, a) ≤
      ∑ s, ∑ a, (V s - M.discount * ∑ s', M.transition s a s' * V s') * x (s, a) :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => by
      have hsa := hV s a; simp only [bellmanActionValue_apply] at hsa
      exact mul_le_mul_of_nonneg_right (by linarith) (hx.1 (s, a))
  refine hstep.trans_eq ?_
  have hsplit : ∑ s, ∑ a, (V s - M.discount * ∑ s', M.transition s a s' * V s') * x (s, a) =
      (∑ s, V s * ∑ a, x (s, a)) -
        M.discount * ∑ s, ∑ a, ∑ s', V s' * (M.transition s a s' * x (s, a)) := by
    have h1 : ∑ s, ∑ a, (V s - M.discount * ∑ s', M.transition s a s' * V s') * x (s, a) =
        (∑ s, ∑ a, V s * x (s, a)) -
          ∑ s, ∑ a, M.discount * ((∑ s', M.transition s a s' * V s') * x (s, a)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]; congr 1
    · exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
          congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hswap : ∑ s, ∑ a, ∑ s', V s' * (M.transition s a s' * x (s, a)) =
      ∑ s', V s' * ∑ s, ∑ a, M.transition s a s' * x (s, a) := by
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hsplit, hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s' _ => by rw [← hx.2 s']; ring

/-- Exact strong LP duality: for every nonnegative weight vector `c`, there exists a dual-feasible
occupancy measure `x*` achieving `∑_{s, a} r(s, a) x*(s, a) = ∑_s c(s) V*(s)`. -/
theorem mdp_lp_strongDuality [Nonempty A] {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) :
    ∃ xStar : S × A → ℝ, IsDualOccupancyFeasible M c xStar ∧
      ∑ s, ∑ a, M.reward s a * xStar (s, a) = ∑ s, c s * optValue M s := by
  classical
  let πStar : S → A := greedyPolicy M (optValue M)
  have hVStar : policyValue M πStar = optValue M :=
    policyValue_eq_optValue_of_isGreedyPolicy M (isGreedyPolicy_greedyPolicy M (optValue M))
  let R : Matrix S S ℝ := discountResolventMatrix M πStar
  let μ : S → ℝ := fun s => ∑ s₀, c s₀ * R s₀ s
  let xStar : S × A → ℝ := fun p => if p.2 = πStar p.1 then μ p.1 else 0
  refine ⟨xStar, ⟨fun ⟨s, a⟩ => by
    dsimp only [xStar]; split_ifs
    · exact Finset.sum_nonneg fun s₀ _ =>
        mul_nonneg (hc s₀) (discountResolventMatrix_nonneg M πStar s₀ s)
    · exact le_rfl, fun s' => ?_⟩, ?_⟩
  · have hsum_a : ∑ a, xStar (s', a) = μ s' := by simp [xStar]
    have hsum_sa : ∑ s, ∑ a, M.transition s a s' * xStar (s, a) =
        ∑ s, M.transition s (πStar s) s' * μ s := Finset.sum_congr rfl fun _ _ => by simp [xStar]
    rw [hsum_a, hsum_sa]
    have hcol : ∀ s₀ : S, R s₀ s' - M.discount * ∑ s, R s₀ s * M.transition s (πStar s) s' =
        if s₀ = s' then 1 else 0 := fun s₀ => by
      have h := congr_fun (congr_fun (discountResolventMatrix_mul_one_sub_discount M πStar) s₀) s'
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, policyTransitionMatrix_apply] at h
      have hexp : ∑ s, R s₀ s * ((if s = s' then (1 : ℝ) else 0) -
          M.discount * M.transition s (πStar s) s') =
          R s₀ s' - M.discount * ∑ s, R s₀ s * M.transition s (πStar s) s' := by
        rw [Finset.sum_congr rfl fun _ _ => mul_sub _ _ _, Finset.sum_sub_distrib]
        have h2 : ∑ s, R s₀ s * (M.discount * M.transition s (πStar s) s') =
            M.discount * ∑ s, R s₀ s * M.transition s (πStar s) s' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h2]; simp
      exact hexp.symm.trans h
    have hswap : ∑ s, M.transition s (πStar s) s' * μ s =
        ∑ s₀, c s₀ * ∑ s, R s₀ s * M.transition s (πStar s) s' := by
      calc ∑ s, M.transition s (πStar s) s' * ∑ s₀, c s₀ * R s₀ s
          = ∑ s, ∑ s₀, c s₀ * (R s₀ s * M.transition s (πStar s) s') :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ s₀, ∑ s, c s₀ * (R s₀ s * M.transition s (πStar s) s') := Finset.sum_comm
        _ = ∑ s₀, c s₀ * ∑ s, R s₀ s * M.transition s (πStar s) s' :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]; dsimp only [μ]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hrew : ∑ s₀, (c s₀ * R s₀ s' - M.discount * (c s₀ *
        ∑ s, R s₀ s * M.transition s (πStar s) s')) =
        ∑ s₀, c s₀ * (if s₀ = s' then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun s₀ _ => by rw [← hcol s₀]; ring
    rw [hrew]; simp
  · calc ∑ s, ∑ a, M.reward s a * xStar (s, a) = ∑ s, M.reward s (πStar s) * μ s :=
          Finset.sum_congr rfl fun _ _ => by simp [xStar]
      _ = ∑ s, ∑ s₀, c s₀ * (R s₀ s * policyRewardVec M πStar s) :=
            Finset.sum_congr rfl fun _ _ => by
              dsimp only [μ]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by simp only [policyRewardVec_apply]; ring
      _ = ∑ s₀, ∑ s, c s₀ * (R s₀ s * policyRewardVec M πStar s) := Finset.sum_comm
      _ = ∑ s₀, c s₀ * (R.mulVec (policyRewardVec M πStar) s₀) :=
            Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum]; rfl
      _ = ∑ s₀, c s₀ * optValue M s₀ := Finset.sum_congr rfl fun _ _ => by
            rw [← policyValue_eq_discountResolventMatrix_mulVec M πStar, hVStar]

end PrimalDualLP

/-! ### 6. Concrete Non-Vacuity Witness: 2-State, 2-Action Stochastic MDP -/

section ConcreteWitness

/-- A concrete 2-state, 2-action stochastic discounted MDP (`γ = 1/2`) whose Howard policy
iteration starting from `π₀ ≡ 0` takes strictly two improvement steps to reach optimality. -/
noncomputable def twoStateWitnessMDP : DiscountedMarkovDecisionProcess (Fin 2) (Fin 2) where
  transition s a s' := match s.1, a.1, s'.1 with
    | 0, 0, 0 => 1 | 0, 1, 1 => 1 | 1, 0, 0 => 1 / 2 | 1, 0, 1 => 1 / 2 | 1, 1, 1 => 1 | _, _,
      _ => 0
  transition_nonneg s a s' := by fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num
  transition_sum_one s a := by fin_cases s <;> fin_cases a <;> norm_num [Fin.sum_univ_two]
  reward s a := match s.1, a.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 2 | 1, 1 => 3 | _, _ => 0
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num

/-- Discount factor of `twoStateWitnessMDP`. -/
@[simp] theorem twoStateWitnessMDP_discount : twoStateWitnessMDP.discount = 1 / 2 := by rfl

private lemma sup'_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma twoStateWitnessMDP_q00 (V : Fin 2 → ℝ) :
    bellmanActionValue twoStateWitnessMDP V 0 0 = 1 + (1 / 2) * V 0 := by
  simp [bellmanActionValue_apply, twoStateWitnessMDP, Fin.sum_univ_two]

private lemma twoStateWitnessMDP_q01 (V : Fin 2 → ℝ) :
    bellmanActionValue twoStateWitnessMDP V 0 1 = (1 / 2) * V 1 := by
  simp [bellmanActionValue_apply, twoStateWitnessMDP, Fin.sum_univ_two]

private lemma twoStateWitnessMDP_q10 (V : Fin 2 → ℝ) :
    bellmanActionValue twoStateWitnessMDP V 1 0 = 2 + (1 / 4) * V 0 + (1 / 4) * V 1 := by
  simp [bellmanActionValue_apply, twoStateWitnessMDP, Fin.sum_univ_two]; ring

private lemma twoStateWitnessMDP_q11 (V : Fin 2 → ℝ) :
    bellmanActionValue twoStateWitnessMDP V 1 1 = 3 + (1 / 2) * V 1 := by
  simp [bellmanActionValue_apply, twoStateWitnessMDP, Fin.sum_univ_two]

private lemma twoStateWitnessMDP_opt0 (V : Fin 2 → ℝ) :
    bellmanOptOp twoStateWitnessMDP V 0 = max (1 + (1 / 2) * V 0) ((1 / 2) * V 1) := by
  rw [bellmanOptOp_apply, sup'_fin2, twoStateWitnessMDP_q00, twoStateWitnessMDP_q01]

private lemma twoStateWitnessMDP_opt1 (V : Fin 2 → ℝ) :
    bellmanOptOp twoStateWitnessMDP V 1 =
      max (2 + (1 / 4) * V 0 + (1 / 4) * V 1) (3 + (1 / 2) * V 1) := by
  rw [bellmanOptOp_apply, sup'_fin2, twoStateWitnessMDP_q10, twoStateWitnessMDP_q11]

private lemma greedy_fin2_eq (V : Fin 2 → ℝ) {s a c : Fin 2}
    (hg : bellmanActionValue twoStateWitnessMDP V s a = bellmanOptOp twoStateWitnessMDP V s)
    (hstrict : ∀ b : Fin 2, b ≠ c →
      bellmanActionValue twoStateWitnessMDP V s b < bellmanOptOp twoStateWitnessMDP V s) :
    a = c := by_contra fun hne => ne_of_lt (hstrict a hne) hg

/-- Exact optimal value function of `twoStateWitnessMDP`: `V*(0) = 3`, `V*(1) = 6`. -/
theorem twoStateWitnessMDP_optValue : optValue twoStateWitnessMDP = ![3, 6] := by
  symm; apply optValue_unique; funext s; fin_cases s
  · change bellmanOptOp twoStateWitnessMDP ![3, 6] 0 = 3; rw [twoStateWitnessMDP_opt0]; norm_num
  · change bellmanOptOp twoStateWitnessMDP ![3, 6] 1 = 6; rw [twoStateWitnessMDP_opt1]; norm_num

/-- Exact value function of the all-`0` policy on `twoStateWitnessMDP`: `V₀ = ![2, 10/3]`. -/
theorem twoStateWitnessMDP_policyValue_zero :
    policyValue twoStateWitnessMDP (fun _ => 0) = ![2, 10 / 3] := by
  symm; apply policyValue_unique; funext s; fin_cases s
  · change bellmanActionValue twoStateWitnessMDP ![2, 10 / 3] 0 0 = 2
    rw [twoStateWitnessMDP_q00]; norm_num
  · change bellmanActionValue twoStateWitnessMDP ![2, 10 / 3] 1 0 = 10 / 3
    rw [twoStateWitnessMDP_q10]; norm_num

/-- Exact value function of the intermediate policy `![0, 1]` on `twoStateWitnessMDP`. -/
theorem twoStateWitnessMDP_policyValue_mid : policyValue twoStateWitnessMDP ![0, 1] = ![2, 6] := by
  symm; apply policyValue_unique; funext s; fin_cases s
  · change bellmanActionValue twoStateWitnessMDP ![2, 6] 0 0 = 2
    rw [twoStateWitnessMDP_q00]; norm_num
  · change bellmanActionValue twoStateWitnessMDP ![2, 6] 1 1 = 6
    rw [twoStateWitnessMDP_q11]; norm_num

/-- Exact value function of the all-`1` policy on `twoStateWitnessMDP`: `V* = ![3, 6]`. -/
theorem twoStateWitnessMDP_policyValue_one :
    policyValue twoStateWitnessMDP (fun _ => 1) = ![3, 6] := by
  symm; apply policyValue_unique; funext s; fin_cases s
  · change bellmanActionValue twoStateWitnessMDP ![3, 6] 0 1 = 3
    rw [twoStateWitnessMDP_q01]; norm_num
  · change bellmanActionValue twoStateWitnessMDP ![3, 6] 1 1 = 6
    rw [twoStateWitnessMDP_q11]; norm_num

/-- The constant all-`1` policy is greedy for `optValue twoStateWitnessMDP`. -/
theorem twoStateWitnessMDP_isGreedyPolicy_one :
    IsGreedyPolicy twoStateWitnessMDP (optValue twoStateWitnessMDP) (fun _ => 1) := by
  intro s; rw [twoStateWitnessMDP_optValue]; fin_cases s
  · change bellmanActionValue twoStateWitnessMDP ![3, 6] 0 1 =
      bellmanOptOp twoStateWitnessMDP ![3, 6] 0
    rw [twoStateWitnessMDP_q01, twoStateWitnessMDP_opt0]; norm_num
  · change bellmanActionValue twoStateWitnessMDP ![3, 6] 1 1 =
      bellmanOptOp twoStateWitnessMDP ![3, 6] 1
    rw [twoStateWitnessMDP_q11, twoStateWitnessMDP_opt1]; norm_num

private lemma twoStateWitnessMDP_step (k : ℕ) (π : Fin 2 → Fin 2) (V : Fin 2 → ℝ)
    (hk : howardPolicyIter twoStateWitnessMDP (fun _ => 0) k = π)
    (hV : policyValue twoStateWitnessMDP π = V) (c0 c1 : Fin 2)
    (h0 : bellmanActionValue twoStateWitnessMDP V 0 (1 - c0) < bellmanOptOp twoStateWitnessMDP V 0)
    (h1 : bellmanActionValue twoStateWitnessMDP V 1 (1 -
      c1) < bellmanOptOp twoStateWitnessMDP V 1) :
    howardPolicyIter twoStateWitnessMDP (fun _ => 0) (k + 1) = ![c0, c1] := by
  have hne : ∀ x y : Fin 2, x ≠ y → x = 1 - y := fun x y hne => by
    fin_cases x <;> fin_cases y <;> simp_all
  rw [howardPolicyIter_succ, hk]; funext s; fin_cases s
  · exact greedy_fin2_eq V
      (by have hg := isGreedyPolicy_howardImprovePolicy twoStateWitnessMDP π 0; rwa [hV] at hg)
      (fun b hb => by rwa [hne b c0 hb])
  · exact greedy_fin2_eq V
      (by have hg := isGreedyPolicy_howardImprovePolicy twoStateWitnessMDP π 1; rwa [hV] at hg)
      (fun b hb => by rwa [hne b c1 hb])

/-- Howard policy iteration from `π₀ ≡ 0` takes step 1 to `![0, 1]`, step 2 to `fun _ => 1`,
and attains exact optimality in 2 steps while still suboptimal at step 1. -/
theorem twoStateWitnessMDP_howard_twoSteps :
    howardPolicyIter twoStateWitnessMDP (fun _ => 0) 1 = ![0, 1] ∧
    howardPolicyIter twoStateWitnessMDP (fun _ => 0) 2 = (fun _ => 1) ∧
    policyValue twoStateWitnessMDP (howardPolicyIter twoStateWitnessMDP (fun _ => 0) 1) <
      optValue twoStateWitnessMDP ∧
    policyValue twoStateWitnessMDP (howardPolicyIter twoStateWitnessMDP (fun _ => 0) 2) =
      optValue twoStateWitnessMDP := by
  have hstep1 : howardPolicyIter twoStateWitnessMDP (fun _ => 0) 1 = ![0, 1] :=
    twoStateWitnessMDP_step 0 (fun _ => 0) ![2, 10 / 3] rfl
      twoStateWitnessMDP_policyValue_zero 0 1
      (by change bellmanActionValue twoStateWitnessMDP ![2, 10 / 3] 0 1 < _
          rw [twoStateWitnessMDP_q01, twoStateWitnessMDP_opt0]; norm_num)
      (by change bellmanActionValue twoStateWitnessMDP ![2, 10 / 3] 1 0 < _
          rw [twoStateWitnessMDP_q10, twoStateWitnessMDP_opt1]; norm_num)
  have hstep2 : howardPolicyIter twoStateWitnessMDP (fun _ => 0) 2 = (fun _ => 1) := by
    have h := twoStateWitnessMDP_step 1 ![0, 1] ![2, 6] hstep1
      twoStateWitnessMDP_policyValue_mid 1 1
      (by change bellmanActionValue twoStateWitnessMDP ![2, 6] 0 0 < _
          rw [twoStateWitnessMDP_q00, twoStateWitnessMDP_opt0]; norm_num)
      (by change bellmanActionValue twoStateWitnessMDP ![2, 6] 1 0 < _
          rw [twoStateWitnessMDP_q10, twoStateWitnessMDP_opt1]; norm_num)
    rwa [show (![1, 1] : Fin 2 → Fin 2) = (fun _ => 1) by funext s; fin_cases s <;> rfl] at h
  refine ⟨hstep1, hstep2, ?_, ?_⟩
  · rw [hstep1, twoStateWitnessMDP_policyValue_mid, twoStateWitnessMDP_optValue]
    refine lt_of_le_of_ne (fun s => by fin_cases s <;> norm_num) fun heq => ?_
    have h0 := congr_fun heq 0; norm_num at h0
  · rw [hstep2, twoStateWitnessMDP_policyValue_one, twoStateWitnessMDP_optValue]

/-- Joint non-vacuity witness for primal and dual LP feasibility and strong duality on
`twoStateWitnessMDP` with uniform state weights `c ≡ 1`. -/
theorem twoStateWitnessMDP_lp_witness :
    IsPrimalBellmanFeasible twoStateWitnessMDP (optValue twoStateWitnessMDP) ∧
    ∃ xStar : Fin 2 × Fin 2 → ℝ,
      IsDualOccupancyFeasible twoStateWitnessMDP (fun _ => 1) xStar ∧
      ∑ s, ∑ a, twoStateWitnessMDP.reward s a * xStar (s, a) = 9 := by
  refine ⟨isPrimalBellmanFeasible_optValue twoStateWitnessMDP, ?_⟩
  obtain ⟨xStar, hxFeas, hxObj⟩ :=
    mdp_lp_strongDuality twoStateWitnessMDP (c := fun _ => 1) (fun _ => zero_le_one)
  refine ⟨xStar, hxFeas, ?_⟩
  rw [hxObj, twoStateWitnessMDP_optValue]; simp [Fin.sum_univ_two]; norm_num

end ConcreteWitness

end

end Combinatorics.KasteleynConleyBellman
