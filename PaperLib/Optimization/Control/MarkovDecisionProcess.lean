module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Finite Discounted Markov Decision Processes and Bellman Operators

Canonical formulation of finite-state, finite-action discounted Markov decision processes (MDPs),
stationary randomized and deterministic policies, policy evaluation and Bellman optimality
operators, contraction properties in the supremum norm, value functions, and greedy policy
attainment:

1. **Finite discounted MDP (`Optimization.FiniteMDP`)**: finite nonempty state space `S`, finite
   nonempty action space `A`, row-stochastic transition kernel `kernel : S → A → S → ℝ`,
   reward function `reward : S → A → ℝ`, initial distribution `initDist : S → ℝ`, and discount
   factor `discount ∈ (0, 1)`.
2. **Stationary policies (`Optimization.FiniteMDP.IsPolicy`, `Optimization.FiniteMDP.detPolicy`)**:
   state-indexed probability distributions over `A`, deterministic policy embeddings, induced
   stochastic transition matrix `policyMatrix`, and induced one-step expected reward
   `policyReward`.
3. **Bellman operators (`Optimization.FiniteMDP.policyBellmanOperator`,
   `Optimization.FiniteMDP.bellmanOperator`)**: monotonicity and `discount`-contraction in the
   supremum norm on `S → ℝ`.
4. **Value functions & greedy policies (`Optimization.FiniteMDP.valueVector`,
   `Optimization.FiniteMDP.optimalValue`, `Optimization.FiniteMDP.greedyDetPolicy`)**: unique
   fixed-point characterizations, linear system `(1 - discount • policyMatrix π) *ᵥ valueVector π
   = policyReward π`, optimality inequality `valueVector π ≤ optimalValue`, and greedy attainment.

## Main declarations

- `Optimization.FiniteMDP`, `Optimization.FiniteMDP.IsPolicy`,
  `Optimization.FiniteMDP.isPolicy_iff`, `Optimization.FiniteMDP.detPolicy`,
  `Optimization.FiniteMDP.isPolicy_detPolicy`, `Optimization.FiniteMDP.policyMatrix`,
  `Optimization.FiniteMDP.policyReward`, `Optimization.FiniteMDP.policyBellmanOperator`,
  `Optimization.FiniteMDP.bellmanOperator`.
- `Optimization.FiniteMDP.monotone_policyBellmanOperator`,
  `Optimization.FiniteMDP.monotone_bellmanOperator`,
  `Optimization.FiniteMDP.contractingWith_policyBellmanOperator`,
  `Optimization.FiniteMDP.contractingWith_bellmanOperator`.
- `Optimization.FiniteMDP.valueVector`, `Optimization.FiniteMDP.valueVector_isFixedPt`,
  `Optimization.FiniteMDP.valueVector_eq_of_isFixedPt`,
  `Optimization.FiniteMDP.linearSystem_valueVector`,
  `Optimization.FiniteMDP.expectedDiscountedReward`, `Optimization.FiniteMDP.optimalValue`,
  `Optimization.FiniteMDP.optimalValue_isFixedPt`,
  `Optimization.FiniteMDP.optimalValue_eq_of_isFixedPt`,
  `Optimization.FiniteMDP.greedyDetPolicy`,
  `Optimization.FiniteMDP.policyBellmanOperator_greedyDetPolicy`,
  `Optimization.FiniteMDP.valueVector_le_optimalValue`,
  `Optimization.FiniteMDP.valueVector_greedyDetPolicy_eq_optimalValue`,
  `Optimization.FiniteMDP.exists_nontrivial_finiteMDP_witness`.
-/

public section

namespace Optimization

open Matrix

universe u v

/-- A finite-state, finite-action infinite-horizon discounted Markov decision process
`(S, A, kernel, reward, initDist, discount)` with `0 < discount < 1`. -/
@[ext]
structure FiniteMDP (S : Type u) (A : Type v) [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] where
  /-- Transition probability kernel `kernel s a s'` from `(s, a)` to `s'`. -/
  kernel : S → A → S → ℝ
  /-- One-step state-action reward `reward s a`. -/
  reward : S → A → ℝ
  /-- Initial state probability distribution `initDist s`. -/
  initDist : S → ℝ
  /-- Discount factor `discount ∈ (0, 1)`. -/
  discount : ℝ
  /-- Nonnegativity of transition probabilities. -/
  kernel_nonneg : ∀ s a s', 0 ≤ kernel s a s'
  /-- Transition probabilities sum to `1` over next states for each `(s, a)`. -/
  kernel_sum_one : ∀ s a, ∑ s', kernel s a s' = 1
  /-- Nonnegativity of initial state probabilities. -/
  initDist_nonneg : ∀ s, 0 ≤ initDist s
  /-- Initial state probabilities sum to `1`. -/
  initDist_sum_one : ∑ s, initDist s = 1
  /-- Strict positivity of the discount factor. -/
  discount_pos : 0 < discount
  /-- Strict upper bound `discount < 1`. -/
  discount_lt_one : discount < 1

namespace FiniteMDP

section Basic
variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- A stationary randomized policy `π : S → A → ℝ` assigns a probability distribution over
actions to every state. -/
def IsPolicy (_M : FiniteMDP S A) (π : S → A → ℝ) : Prop :=
  ∀ s, (∀ a, 0 ≤ π s a) ∧ ∑ a, π s a = 1

/-- Unfolding characterization of `Optimization.FiniteMDP.IsPolicy`. -/
@[simp]
theorem isPolicy_iff (M : FiniteMDP S A) (π : S → A → ℝ) :
    M.IsPolicy π ↔ ∀ s, (∀ a, 0 ≤ π s a) ∧ ∑ a, π s a = 1 := by
  rfl

/-- Nonnegativity of action probabilities under a stationary policy. -/
theorem IsPolicy.nonneg {M : FiniteMDP S A} {π : S → A → ℝ}
    (hπ : M.IsPolicy π) (s : S) (a : A) : 0 ≤ π s a :=
  (hπ s).1 a

/-- Normalization of action probabilities at each state under a stationary policy. -/
theorem IsPolicy.sum_one {M : FiniteMDP S A} {π : S → A → ℝ}
    (hπ : M.IsPolicy π) (s : S) : ∑ a, π s a = 1 :=
  (hπ s).2

/-- Deterministic stationary policy induced by an action selector `d : S → A`. -/
noncomputable def detPolicy (d : S → A) (s : S) (a : A) : ℝ := by
  classical
  exact if a = d s then 1 else 0

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] in
/-- Evaluation lemma for `Optimization.FiniteMDP.detPolicy`. -/
@[simp]
theorem detPolicy_apply (d : S → A) (s : S) (a : A) [DecidableEq A] :
    detPolicy d s a = if a = d s then 1 else 0 := by
  classical
  simp only [detPolicy]
  split_ifs <;> rfl

/-- Every deterministic policy `detPolicy d` is a valid stationary policy. -/
theorem isPolicy_detPolicy (M : FiniteMDP S A) (d : S → A) :
    M.IsPolicy (detPolicy d) := by
  classical
  intro s
  refine ⟨fun a ↦ ?_, ?_⟩
  · simp only [detPolicy_apply]
    split_ifs <;> norm_num
  · simp [detPolicy_apply]

/-- Transition probability matrix `P_π : Matrix S S ℝ` induced by policy `π`. -/
def policyMatrix (M : FiniteMDP S A) (π : S → A → ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a, π s a * M.kernel s a s'

/-- Entrywise evaluation of `Optimization.FiniteMDP.policyMatrix`. -/
@[simp]
theorem policyMatrix_apply (M : FiniteMDP S A) (π : S → A → ℝ) (s s' : S) :
    M.policyMatrix π s s' = ∑ a, π s a * M.kernel s a s' := by
  rfl

/-- One-step expected reward vector `r_π : S → ℝ` induced by policy `π`. -/
def policyReward (M : FiniteMDP S A) (π : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * M.reward s a

/-- Entrywise evaluation of `Optimization.FiniteMDP.policyReward`. -/
@[simp]
theorem policyReward_apply (M : FiniteMDP S A) (π : S → A → ℝ) (s : S) :
    M.policyReward π s = ∑ a, π s a * M.reward s a := by
  rfl

/-- Nonnegativity of entries of `policyMatrix` for a stationary policy. -/
theorem policyMatrix_nonneg {M : FiniteMDP S A} {π : S → A → ℝ}
    (hπ : M.IsPolicy π) (s s' : S) : 0 ≤ M.policyMatrix π s s' :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ.nonneg s a) (M.kernel_nonneg s a s')

/-- Each row of `policyMatrix` sums to `1` for a stationary policy. -/
theorem policyMatrix_row_sum_one {M : FiniteMDP S A} {π : S → A → ℝ}
    (hπ : M.IsPolicy π) (s : S) : ∑ s', M.policyMatrix π s s' = 1 := by
  simp only [policyMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.kernel_sum_one, mul_one]
  exact hπ.sum_one s

/-- Affine policy evaluation Bellman operator `T_π : (S → ℝ) → (S → ℝ)` associated with `π`. -/
def policyBellmanOperator (M : FiniteMDP S A) (π : S → A → ℝ) (v : S → ℝ) (s : S) : ℝ :=
  ∑ a, π s a * (M.reward s a + M.discount * ∑ s', M.kernel s a s' * v s')

/-- Matrix-vector form of `Optimization.FiniteMDP.policyBellmanOperator`. -/
theorem policyBellmanOperator_apply (M : FiniteMDP S A) (π : S → A → ℝ) (v : S → ℝ) (s : S) :
    M.policyBellmanOperator π v s =
      M.policyReward π s + M.discount * (M.policyMatrix π *ᵥ v) s := by
  simp only [policyBellmanOperator, policyReward_apply, policyMatrix_apply, Matrix.mulVec,
    dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Optimal Bellman operator `T : (S → ℝ) → (S → ℝ)` taking the maximum over actions. -/
noncomputable def bellmanOperator (M : FiniteMDP S A) (v : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (f := fun a ↦ M.reward s a + M.discount * ∑ s', M.kernel s a s' * v s')

/-- Entrywise evaluation of `Optimization.FiniteMDP.bellmanOperator`. -/
theorem bellmanOperator_apply (M : FiniteMDP S A) (v : S → ℝ) (s : S) :
    M.bellmanOperator v s = Finset.univ.sup' Finset.univ_nonempty
      (f := fun a ↦ M.reward s a + M.discount * ∑ s', M.kernel s a s' * v s') := by
  rfl

/-- Componentwise upper bound of `policyBellmanOperator` by `bellmanOperator`. -/
theorem policyBellmanOperator_le_bellmanOperator {M : FiniteMDP S A} {π : S → A → ℝ}
    (hπ : M.IsPolicy π) (v : S → ℝ) :
    M.policyBellmanOperator π v ≤ M.bellmanOperator v := by
  intro s
  calc
    M.policyBellmanOperator π v s
      ≤ ∑ a, π s a * M.bellmanOperator v s := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg s a)
        exact Finset.le_sup'
          (f := fun a' ↦ M.reward s a' + M.discount * ∑ s', M.kernel s a' s' * v s')
          (Finset.mem_univ a)
    _ = (∑ a, π s a) * M.bellmanOperator v s := by rw [Finset.sum_mul]
    _ = M.bellmanOperator v s := by rw [hπ.sum_one s, one_mul]

/-- Monotonicity of `policyBellmanOperator` for any stationary policy `π`. -/
theorem monotone_policyBellmanOperator {M : FiniteMDP S A} {π : S → A → ℝ}
    (hπ : M.IsPolicy π) : Monotone (M.policyBellmanOperator π) := by
  intro v w hvw s
  refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg s a)
  gcongr
  exacts [le_of_lt M.discount_pos, M.kernel_nonneg s a _, hvw _]

/-- Monotonicity of the optimal Bellman operator `bellmanOperator`. -/
theorem monotone_bellmanOperator (M : FiniteMDP S A) : Monotone M.bellmanOperator := by
  intro v w hvw s
  refine Finset.sup'_le _ _ fun a ha ↦ le_trans ?_ (Finset.le_sup' _ ha)
  gcongr
  exacts [le_of_lt M.discount_pos, M.kernel_nonneg s a _, hvw _]

/-- Nonnegative discount factor packaged as an `NNReal` in `[0, 1)`. -/
def discountNNReal (M : FiniteMDP S A) : NNReal :=
  ⟨M.discount, le_of_lt M.discount_pos⟩

@[simp]
theorem coe_discountNNReal (M : FiniteMDP S A) :
    (M.discountNNReal : ℝ) = M.discount := by
  rfl

theorem discountNNReal_lt_one (M : FiniteMDP S A) :
    M.discountNNReal < 1 := by
  exact_mod_cast M.discount_lt_one

private lemma abs_sum_kernel_mul_sub_le (M : FiniteMDP S A) (s : S) (a : A) (v w : S → ℝ) :
    |∑ s', M.kernel s a s' * (v s' - w s')| ≤ ‖v - w‖ := by
  calc
    |∑ s', M.kernel s a s' * (v s' - w s')|
      ≤ ∑ s', |M.kernel s a s' * (v s' - w s')| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', M.kernel s a s' * |v s' - w s'| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (M.kernel_nonneg s a s')]
    _ ≤ ∑ s', M.kernel s a s' * ‖v - w‖ := by
        refine Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left ?_ (M.kernel_nonneg s a s')
        simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) s'
    _ = (∑ s', M.kernel s a s') * ‖v - w‖ := by rw [Finset.sum_mul]
    _ = ‖v - w‖ := by rw [M.kernel_sum_one s a, one_mul]

/-- `policyBellmanOperator π` is a `discount`-contraction in the supremum norm on `S → ℝ`. -/
theorem contractingWith_policyBellmanOperator {M : FiniteMDP S A} {π : S → A → ℝ}
    (hπ : M.IsPolicy π) :
    ContractingWith M.discountNNReal (M.policyBellmanOperator π) := by
  refine ⟨M.discountNNReal_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, coe_discountNNReal]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt M.discount_pos) (norm_nonneg _))]
  intro s
  have hsub : M.policyBellmanOperator π v s - M.policyBellmanOperator π w s =
      M.discount * ∑ a, π s a * ∑ s', M.kernel s a s' * (v s' - w s') := by
    simp only [policyBellmanOperator]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    ring
  rw [Pi.sub_apply, Real.norm_eq_abs, hsub, abs_mul, abs_of_pos M.discount_pos]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt M.discount_pos)
  calc
    |∑ a, π s a * ∑ s', M.kernel s a s' * (v s' - w s')|
      ≤ ∑ a, |π s a * ∑ s', M.kernel s a s' * (v s' - w s')| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, π s a * |∑ s', M.kernel s a s' * (v s' - w s')| := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hπ.nonneg s a)]
    _ ≤ ∑ a, π s a * ‖v - w‖ := by
        refine Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (abs_sum_kernel_mul_sub_le M s a v w) (hπ.nonneg s a)
    _ = (∑ a, π s a) * ‖v - w‖ := by rw [Finset.sum_mul]
    _ = ‖v - w‖ := by rw [hπ.sum_one s, one_mul]

/-- `bellmanOperator` is a `discount`-contraction in the supremum norm on `S → ℝ`. -/
theorem contractingWith_bellmanOperator (M : FiniteMDP S A) :
    ContractingWith M.discountNNReal M.bellmanOperator := by
  refine ⟨M.discountNNReal_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, coe_discountNNReal]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt M.discount_pos) (norm_nonneg _))]
  intro s
  have h1 : M.bellmanOperator v s - M.bellmanOperator w s ≤ M.discount * ‖v - w‖ := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (f := fun a ↦ M.reward s a + M.discount * ∑ s', M.kernel s a s' * v s')
    rw [bellmanOperator_apply, ha]
    have hle : M.reward s a + M.discount * ∑ s', M.kernel s a s' * w s' ≤ M.bellmanOperator w s :=
      Finset.le_sup' (f := fun a' ↦ M.reward s a' + M.discount * ∑ s', M.kernel s a' s' * w s')
        (Finset.mem_univ a)
    have hdiff : (M.reward s a + M.discount * ∑ s', M.kernel s a s' * v s') -
        (M.reward s a + M.discount * ∑ s', M.kernel s a s' * w s') =
        M.discount * ∑ s', M.kernel s a s' * (v s' - w s') := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
    have hmul : M.discount * ∑ s', M.kernel s a s' * (v s' - w s') ≤ M.discount * ‖v - w‖ :=
      mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_sum_kernel_mul_sub_le M s a v w)) (le_of_lt M.discount_pos)
    linarith
  have h2 : M.bellmanOperator w s - M.bellmanOperator v s ≤ M.discount * ‖v - w‖ := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (f := fun a ↦ M.reward s a + M.discount * ∑ s', M.kernel s a s' * w s')
    rw [bellmanOperator_apply, ha]
    have hle : M.reward s a + M.discount * ∑ s', M.kernel s a s' * v s' ≤ M.bellmanOperator v s :=
      Finset.le_sup' (f := fun a' ↦ M.reward s a' + M.discount * ∑ s', M.kernel s a' s' * v s')
        (Finset.mem_univ a)
    have hdiff : (M.reward s a + M.discount * ∑ s', M.kernel s a s' * w s') -
        (M.reward s a + M.discount * ∑ s', M.kernel s a s' * v s') =
        M.discount * ∑ s', M.kernel s a s' * (w s' - v s') := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
    have hmul : M.discount * ∑ s', M.kernel s a s' * (w s' - v s') ≤ M.discount * ‖w - v‖ :=
      mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_sum_kernel_mul_sub_le M s a w v)) (le_of_lt M.discount_pos)
    rw [norm_sub_rev]
    linarith
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h1⟩

/-- Value vector `v^π : S → ℝ` of a stationary policy `π`, defined as the unique fixed point of
`policyBellmanOperator π` (and totalized to `0` when `π` is not a valid policy). -/
noncomputable def valueVector (M : FiniteMDP S A) (π : S → A → ℝ) : S → ℝ := by
  classical
  exact if hπ : M.IsPolicy π then
    (M.contractingWith_policyBellmanOperator hπ).fixedPoint (M.policyBellmanOperator π)
  else 0

private lemma valueVector_eq_fixedPoint {M : FiniteMDP S A} {π : S → A → ℝ} (hπ : M.IsPolicy π) :
    M.valueVector π =
      (M.contractingWith_policyBellmanOperator hπ).fixedPoint (M.policyBellmanOperator π) := by
  classical
  simp only [valueVector, hπ, ↓reduceDIte]

/-- Fixed-point equation `T_π(v^π) = v^π` for any stationary policy `π`. -/
theorem valueVector_isFixedPt {M : FiniteMDP S A} {π : S → A → ℝ} (hπ : M.IsPolicy π) :
    Function.IsFixedPt (M.policyBellmanOperator π) (M.valueVector π) := by
  rw [M.valueVector_eq_fixedPoint hπ]
  exact (M.contractingWith_policyBellmanOperator hπ).fixedPoint_isFixedPt

/-- Uniqueness of `valueVector π` as a fixed point of `policyBellmanOperator π`. -/
theorem valueVector_eq_of_isFixedPt {M : FiniteMDP S A} {π : S → A → ℝ} (hπ : M.IsPolicy π)
    {v : S → ℝ} (hv : Function.IsFixedPt (M.policyBellmanOperator π) v) :
    v = M.valueVector π := by
  rw [M.valueVector_eq_fixedPoint hπ]
  exact (M.contractingWith_policyBellmanOperator hπ).fixedPoint_unique hv

/-- Linear system `(1 - discount • policyMatrix π) *ᵥ valueVector π = policyReward π`. -/
theorem linearSystem_valueVector [DecidableEq S] {M : FiniteMDP S A} {π : S → A → ℝ}
    (hπ : M.IsPolicy π) :
    (1 - M.discount • M.policyMatrix π) *ᵥ M.valueVector π = M.policyReward π := by
  ext s
  have hfp : M.policyBellmanOperator π (M.valueVector π) s = M.valueVector π s :=
    congr_fun (M.valueVector_isFixedPt hπ).eq s
  rw [M.policyBellmanOperator_apply] at hfp
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linarith

/-- Infinite-horizon expected discounted reward `R(π) = initDist ⬝ᵥ valueVector π`. -/
noncomputable def expectedDiscountedReward (M : FiniteMDP S A) (π : S → A → ℝ) : ℝ :=
  M.initDist ⬝ᵥ M.valueVector π

/-- Optimal value vector `v^* : S → ℝ`, defined as the unique fixed point of
`bellmanOperator`. -/
noncomputable def optimalValue (M : FiniteMDP S A) : S → ℝ :=
  M.contractingWith_bellmanOperator.fixedPoint M.bellmanOperator

/-- Fixed-point equation `T(v^*) = v^*` for `optimalValue`. -/
theorem optimalValue_isFixedPt (M : FiniteMDP S A) :
    Function.IsFixedPt M.bellmanOperator M.optimalValue :=
  M.contractingWith_bellmanOperator.fixedPoint_isFixedPt

/-- Uniqueness of `optimalValue` as a fixed point of `bellmanOperator`. -/
theorem optimalValue_eq_of_isFixedPt (M : FiniteMDP S A) {v : S → ℝ}
    (hv : Function.IsFixedPt M.bellmanOperator v) :
    v = M.optimalValue :=
  M.contractingWith_bellmanOperator.fixedPoint_unique hv

/-- Deterministic greedy action selector attaining `bellmanOperator v s` at every state `s`. -/
noncomputable def greedyDetPolicy (M : FiniteMDP S A) (v : S → ℝ) (s : S) : A :=
  Classical.choose <| Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (f := fun a ↦ M.reward s a + M.discount * ∑ s', M.kernel s a s' * v s')

/-- The deterministic greedy policy `detPolicy (greedyDetPolicy M v)` attains
`bellmanOperator v`. -/
theorem policyBellmanOperator_greedyDetPolicy (M : FiniteMDP S A) (v : S → ℝ) :
    M.policyBellmanOperator (detPolicy (M.greedyDetPolicy v)) v = M.bellmanOperator v := by
  classical
  ext s
  have hspec := (Classical.choose_spec <| Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (f := fun a ↦ M.reward s a + M.discount * ∑ s', M.kernel s a s' * v s')).2
  simp only [policyBellmanOperator, detPolicy_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hspec.symm

/-- Every stationary policy satisfies `valueVector π ≤ optimalValue`. -/
theorem valueVector_le_optimalValue {M : FiniteMDP S A} {π : S → A → ℝ} (hπ : M.IsPolicy π) :
    M.valueVector π ≤ M.optimalValue := by
  have hiter : ∀ k : ℕ, (M.policyBellmanOperator π)^[k] M.optimalValue ≤ M.optimalValue := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans ((M.monotone_policyBellmanOperator hπ) ih)
        (le_trans (M.policyBellmanOperator_le_bellmanOperator hπ M.optimalValue)
          (le_of_eq M.optimalValue_isFixedPt.eq))
  have htend : Filter.Tendsto (fun k ↦ (M.policyBellmanOperator π)^[k] M.optimalValue)
      Filter.atTop (nhds (M.valueVector π)) := by
    rw [M.valueVector_eq_fixedPoint hπ]
    exact (M.contractingWith_policyBellmanOperator hπ).tendsto_iterate_fixedPoint M.optimalValue
  intro s
  exact le_of_tendsto' ((continuous_apply s).continuousAt.tendsto.comp htend) fun k ↦ hiter k s

/-- Any greedy deterministic policy wrt `optimalValue` attains `optimalValue`. -/
theorem valueVector_greedyDetPolicy_eq_optimalValue (M : FiniteMDP S A) :
    M.valueVector (detPolicy (M.greedyDetPolicy M.optimalValue)) = M.optimalValue := by
  have hπ := M.isPolicy_detPolicy (M.greedyDetPolicy M.optimalValue)
  refine (M.valueVector_eq_of_isFixedPt hπ ?_).symm
  change M.policyBellmanOperator (detPolicy (M.greedyDetPolicy M.optimalValue)) M.optimalValue =
    M.optimalValue
  rw [M.policyBellmanOperator_greedyDetPolicy, M.optimalValue_isFixedPt.eq]

/-- Non-vacuity witness: a non-degenerate two-state, two-action discounted MDP with distinct
rewards and deterministic/uniform transitions. -/
theorem exists_nontrivial_finiteMDP_witness :
    ∃ M : FiniteMDP (Fin 2) (Fin 2),
      M.discount = 1 / 2 ∧
      M.optimalValue 0 = 2 ∧
      M.optimalValue 1 = 1 := by
  let M : FiniteMDP (Fin 2) (Fin 2) := {
    kernel := fun s a s' ↦ if a = 0 then (if s' = s then 1 else 0) else 1 / 2
    reward := fun s a ↦ if a = 0 then (if s = 0 then 1 else 1 / 2) else 0
    initDist := fun _ ↦ 1 / 2
    discount := 1 / 2
    kernel_nonneg := fun _ a s' ↦ by split_ifs <;> norm_num
    kernel_sum_one := fun s a ↦ by
      fin_cases s <;> fin_cases a <;> simp
    initDist_nonneg := fun _ ↦ by norm_num
    initDist_sum_one := by simp
    discount_pos := by norm_num
    discount_lt_one := by norm_num
  }
  refine ⟨M, rfl, ?_⟩
  have hfp : Function.IsFixedPt M.bellmanOperator ![2, 1] := by
    ext s
    fin_cases s <;> simp [M, bellmanOperator_apply, Fin.univ_succ] <;> norm_num
  have heq : ![2, 1] = M.optimalValue := M.optimalValue_eq_of_isFixedPt hfp
  exact ⟨by simpa using (congr_fun heq 0).symm, by simpa using (congr_fun heq 1).symm⟩

end Basic

end FiniteMDP

end Optimization
