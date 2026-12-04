module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Episodic Finite-Horizon Markov Decision Processes with Randomized Policies

This module formalizes finite-horizon episodic Markov decision processes over arbitrary state and
action types `X : Type u` and `A : Type v` with fixed initial state distribution `initState` and
nonstationary Markov transition kernels `trans : Fin H → X → A → PMF X`. It defines randomized and
deterministic nonstationary Markov policies, uniform policy mixtures, policy splicing, induced
trajectory distributions, state and state-action occupancy measures, expected cumulative returns,
dynamic-programming value functions, and the episodic performance difference identity.

## Main declarations

- `ProbabilityTheory.RandPolicy`, `ProbabilityTheory.DetPolicy`,
  `ProbabilityTheory.DetPolicy.toRandPolicy`, `ProbabilityTheory.detPolicySet`: randomized and
  deterministic nonstationary Markov policies.
- `ProbabilityTheory.policyComp`, `ProbabilityTheory.unifPolicy`,
  `ProbabilityTheory.uniformPolicyMix`: step-indexed policy splicing, the uniform action policy, and
  uniform policy mixtures.
- `ProbabilityTheory.RewardFreeMDP`: finite-horizon episodic MDP with `initState` and nonstationary
  transition kernels `trans`.
- `ProbabilityTheory.RewardFreeMDP.prefixTrajPMF`, `ProbabilityTheory.RewardFreeMDP.trajPMF`,
  `ProbabilityTheory.RewardFreeMDP.mixTrajPMF`: prefix and full trajectory distributions under
  individual policies and policy mixtures.
- `ProbabilityTheory.RewardFreeMDP.stateActionOccupancy`,
  `ProbabilityTheory.RewardFreeMDP.stateOccupancy`,
  `ProbabilityTheory.RewardFreeMDP.mixStateActionOccupancy`,
  `ProbabilityTheory.RewardFreeMDP.mixStateOccupancy`: layerwise occupancy measures.
- `ProbabilityTheory.RewardFreeMDP.expectedReturn`, `ProbabilityTheory.RewardFreeMDP.vValue`,
  `ProbabilityTheory.RewardFreeMDP.qValue`: expected return and backward dynamic programming value
  functions for bounded rewards.
- `ProbabilityTheory.RewardFreeMDP.trajPMF_apply_of_pos`,
  `ProbabilityTheory.RewardFreeMDP.stateActionOccupancy_eq_stateOccupancy_bind`,
  `ProbabilityTheory.RewardFreeMDP.stateActionOccupancy_policyComp_unif`,
  `ProbabilityTheory.RewardFreeMDP.expectedReturn_eq_tsum_initState_vValue`,
  `ProbabilityTheory.RewardFreeMDP.performanceDifference`: trajectory factorization, policy-splicing
  occupancy identities, and the finite-horizon performance difference theorem.
- `ProbabilityTheory.exists_nontrivial_rewardFreeMDP`: non-degenerate witness on `Bool` states and
  actions with strictly separated policy occupancies and expected returns.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

universe u v w

namespace ProbabilityTheory

/-! ### Randomized and deterministic nonstationary policies -/

/-- A randomized nonstationary Markov policy over horizon `H` chooses an action distribution
`PMF A` given layer `h : Fin H` and current state `x : X`. -/
abbrev RandPolicy (X : Type u) (A : Type v) (H : ℕ) : Type (max u v) :=
  Fin H → X → PMF A

/-- A deterministic nonstationary Markov policy over horizon `H` chooses an action `A` given
layer `h : Fin H` and current state `x : X`. -/
abbrev DetPolicy (X : Type u) (A : Type v) (H : ℕ) : Type (max u v) :=
  Fin H → X → A

/-- Canonical embedding of a deterministic nonstationary policy into randomized policies via Dirac
point masses. -/
noncomputable def DetPolicy.toRandPolicy {X : Type u} {A : Type v} {H : ℕ}
    (π : DetPolicy X A H) : RandPolicy X A H :=
  fun h x ↦ PMF.pure (π h x)

/-- Unfolding formula for `DetPolicy.toRandPolicy`. -/
lemma DetPolicy.toRandPolicy_def {X : Type u} {A : Type v} {H : ℕ} (π : DetPolicy X A H) :
    π.toRandPolicy = fun h x ↦ PMF.pure (π h x) :=
  rfl

/-- Evaluating an embedded deterministic policy returns a Dirac distribution at `π h x`. -/
@[simp, grind =]
lemma DetPolicy.toRandPolicy_apply {X : Type u} {A : Type v} {H : ℕ}
    (π : DetPolicy X A H) (h : Fin H) (x : X) :
    π.toRandPolicy h x = PMF.pure (π h x) :=
  rfl

/-- The set of randomized policies arising from deterministic policies. -/
noncomputable def detPolicySet (X : Type u) (A : Type v) (H : ℕ) : Set (RandPolicy X A H) :=
  Set.range DetPolicy.toRandPolicy

/-- Unfolding formula for `detPolicySet`. -/
lemma detPolicySet_def (X : Type u) (A : Type v) (H : ℕ) :
    detPolicySet X A H = Set.range DetPolicy.toRandPolicy :=
  rfl

/-- Membership characterization for `detPolicySet`. -/
@[simp, grind =]
lemma mem_detPolicySet_iff {X : Type u} {A : Type v} {H : ℕ} (π : RandPolicy X A H) :
    π ∈ detPolicySet X A H ↔ ∃ π₀ : DetPolicy X A H, π₀.toRandPolicy = π :=
  Iff.rfl

/-- Policy splicing `policyComp π π' k` executes `π` at layers `h.1 < k` and switches to `π'` at
layers `k ≤ h.1`. -/
def policyComp {X : Type u} {A : Type v} {H : ℕ}
    (π π' : RandPolicy X A H) (k : ℕ) : RandPolicy X A H :=
  fun h ↦ if h.1 < k then π h else π' h

/-- Unfolding formula for `policyComp`. -/
lemma policyComp_def {X : Type u} {A : Type v} {H : ℕ}
    (π π' : RandPolicy X A H) (k : ℕ) :
    policyComp π π' k = fun h ↦ if h.1 < k then π h else π' h :=
  rfl

/-- Evaluating `policyComp` at layer `h`. -/
lemma policyComp_apply {X : Type u} {A : Type v} {H : ℕ}
    (π π' : RandPolicy X A H) (k : ℕ) (h : Fin H) :
    policyComp π π' k h = if h.1 < k then π h else π' h :=
  rfl

/-- Evaluating `policyComp` before the switch layer `k`. -/
@[simp, grind =]
lemma policyComp_of_lt {X : Type u} {A : Type v} {H : ℕ}
    (π π' : RandPolicy X A H) {k : ℕ} {h : Fin H} (hh : h.1 < k) :
    policyComp π π' k h = π h :=
  ite_eq_left hh

/-- Evaluating `policyComp` at or after the switch layer `k`. -/
@[simp, grind =]
lemma policyComp_of_le {X : Type u} {A : Type v} {H : ℕ}
    (π π' : RandPolicy X A H) {k : ℕ} {h : Fin H} (hh : k ≤ h.1) :
    policyComp π π' k h = π' h :=
  ite_eq_right (Nat.not_lt.mpr hh)

/-- Splicing at `k = 0` recovers the second policy. -/
@[simp, grind =]
lemma policyComp_zero {X : Type u} {A : Type v} {H : ℕ}
    (π π' : RandPolicy X A H) :
    policyComp π π' 0 = π' := by
  ext h x a
  rw [policyComp_of_le π π' (Nat.zero_le h.1)]

/-- Splicing a policy with itself recovers the policy. -/
@[simp, grind =]
lemma policyComp_self {X : Type u} {A : Type v} {H : ℕ}
    (π : RandPolicy X A H) (k : ℕ) :
    policyComp π π k = π := by
  ext h x a
  dsimp [policyComp]
  simp

/-- Splicing at `k ≥ H` recovers the first policy. -/
lemma policyComp_eq_of_ge {X : Type u} {A : Type v} {H : ℕ}
    (π π' : RandPolicy X A H) {k : ℕ} (hk : H ≤ k) :
    policyComp π π' k = π := by
  ext h x a
  rw [policyComp_of_lt π π' (Nat.lt_of_lt_of_le h.2 hk)]

/-- The stationary uniform policy over a finite nonempty action space `A`. -/
noncomputable def unifPolicy (X : Type u) {A : Type v} [Fintype A] [Nonempty A]
    (H : ℕ) : RandPolicy X A H :=
  fun _ _ ↦ PMF.uniformFintype A

/-- Unfolding formula for `unifPolicy`. -/
lemma unifPolicy_def (X : Type u) {A : Type v} [Fintype A] [Nonempty A] (H : ℕ) :
    unifPolicy X (A := A) H = fun _ _ ↦ PMF.uniformFintype A :=
  rfl

/-- Evaluating `unifPolicy` at any layer and state yields the uniform distribution on `A`. -/
@[simp, grind =]
lemma unifPolicy_apply (X : Type u) {A : Type v} [Fintype A] [Nonempty A] {H : ℕ}
    (h : Fin H) (x : X) :
    unifPolicy X (A := A) H h x = PMF.uniformFintype A :=
  rfl

/-- The uniform mixture over a finite family of `T > 0` policies `π : Fin T → RandPolicy X A H`. -/
noncomputable def uniformPolicyMix {X : Type u} {A : Type v} {H : ℕ}
    (T : ℕ) (hT : 0 < T) (π : Fin T → RandPolicy X A H) : PMF (RandPolicy X A H) :=
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  (PMF.uniformFintype (Fin T)).map π

/-- Unfolding formula for `uniformPolicyMix`. -/
lemma uniformPolicyMix_def {X : Type u} {A : Type v} {H : ℕ}
    (T : ℕ) (hT : 0 < T) (π : Fin T → RandPolicy X A H) :
    uniformPolicyMix T hT π =
      have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
      (PMF.uniformFintype (Fin T)).map π :=
  rfl

/-- Binding any kernel against a uniform policy mixture averages over the `T` component
policies. -/
lemma uniformPolicyMix_bind_eq {X : Type u} {A : Type v} {β : Type w} {H : ℕ}
    (T : ℕ) (hT : 0 < T) (π : Fin T → RandPolicy X A H)
    (F : RandPolicy X A H → PMF β) :
    (uniformPolicyMix T hT π).bind F =
      have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
      (PMF.uniformFintype (Fin T)).bind (fun t ↦ F (π t)) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [uniformPolicyMix_def, PMF.bind_map]
  rfl

/-- Integrating an `ℝ≥0∞`-valued function against `uniformPolicyMix` averages the `T` component
evaluations. -/
lemma tsum_uniformPolicyMix_mul {X : Type u} {A : Type v} {H : ℕ}
    (T : ℕ) (hT : 0 < T) (π : Fin T → RandPolicy X A H)
    (f : RandPolicy X A H → ℝ≥0∞) :
    ∑' ρ, uniformPolicyMix T hT π ρ * f ρ = (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, f (π t) := by
  classical
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [uniformPolicyMix_def]
  simp_rw [PMF.map_apply, PMF.uniformFintype_apply, Fintype.card_fin, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  have ht : ∀ t : Fin T,
      (∑' ρ : RandPolicy X A H, (if ρ = π t then (T : ℝ≥0∞)⁻¹ else 0) * f ρ) =
        (T : ℝ≥0∞)⁻¹ * f (π t) := by
    intro t
    rw [tsum_eq_single (π t)]
    · rw [ite_eq_left rfl]
    · intro ρ hρ
      rw [ite_eq_right hρ, zero_mul]
  simp_rw [ht, tsum_fintype, Finset.mul_sum]

/-! ### Episodic MDPs, trajectory distributions, and occupancy measures -/

/-- A finite-horizon episodic Markov decision process over horizon `H` with state space `X`,
action space `A`, initial state distribution `initState : PMF X`, and nonstationary transition
kernels `trans : Fin H → X → A → PMF X`. -/
@[ext]
structure RewardFreeMDP (X : Type u) (A : Type v) (H : ℕ) : Type (max u v) where
  /-- Initial state distribution at the start of an episode. -/
  initState : PMF X
  /-- Transition kernel at step `h : Fin H`. -/
  trans : Fin H → X → A → PMF X

namespace RewardFreeMDP

variable {X : Type u} {A : Type v} {H : ℕ} (M : RewardFreeMDP X A H)

/-- Joint `PMF` over prefix state-action trajectories `(x₀, a₀), …, (x_{k-1}, a_{k-1})` of
length `k ≤ H` induced by policy `π` in `M`. -/
noncomputable def prefixTrajPMF (π : RandPolicy X A H) :
    ∀ k : ℕ, k ≤ H → PMF (Fin k → X × A)
  | 0, _ => PMF.pure Fin.elim0
  | 1, h1 =>
      M.initState.bind fun x ↦
        (π ⟨0, h1⟩ x).map fun a _ ↦ (x, a)
  | k + 2, hk =>
      (prefixTrajPMF π (k + 1) (Nat.le_of_succ_le hk)).bind fun τ ↦
        let last := τ (Fin.last k)
        (M.trans ⟨k, by omega⟩ last.1 last.2).bind fun x' ↦
          (π ⟨k + 1, hk⟩ x').map fun a' ↦ Fin.snoc τ (x', a')

/-- Definitional equation for `prefixTrajPMF` at `k = 0`. -/
lemma prefixTrajPMF_zero_eq (π : RandPolicy X A H) (h0 : 0 ≤ H) :
    M.prefixTrajPMF π 0 h0 = PMF.pure Fin.elim0 :=
  rfl

/-- Definitional equation for `prefixTrajPMF` at `k = 1`. -/
lemma prefixTrajPMF_one_eq (π : RandPolicy X A H) (h1 : 1 ≤ H) :
    M.prefixTrajPMF π 1 h1 =
      M.initState.bind fun x ↦ (π ⟨0, h1⟩ x).map fun a _ ↦ (x, a) :=
  rfl

/-- Evaluating `prefixTrajPMF` at `k = 0`. -/
@[simp, grind =]
lemma prefixTrajPMF_zero (π : RandPolicy X A H) (τ : Fin 0 → X × A) :
    M.prefixTrajPMF π 0 (Nat.zero_le H) τ = 1 := by
  have hτ : τ = Fin.elim0 := Subsingleton.elim _ _
  subst hτ
  simp [prefixTrajPMF]

/-- Evaluating `prefixTrajPMF` at `k = 1` gives the product of the initial state and first action
probabilities. -/
lemma prefixTrajPMF_one_apply (π : RandPolicy X A H) (h1 : 1 ≤ H) (τ : Fin 1 → X × A) :
    M.prefixTrajPMF π 1 h1 τ = M.initState (τ 0).1 * π ⟨0, h1⟩ (τ 0).1 (τ 0).2 := by
  classical
  simp only [prefixTrajPMF, PMF.bind_apply, PMF.map_apply]
  have hunique (x : X) (a : A) :
      (τ = fun _ ↦ (x, a)) ↔ x = (τ 0).1 ∧ a = (τ 0).2 := by
    constructor
    · intro h
      have h0 := congrFun h 0
      exact ⟨congrArg Prod.fst h0.symm, congrArg Prod.snd h0.symm⟩
    · rintro ⟨rfl, rfl⟩
      ext i <;> simp [Subsingleton.elim i 0]
  rw [tsum_eq_single (τ 0).1]
  · congr 1
    rw [tsum_eq_single (τ 0).2]
    · exact ite_eq_left ((hunique (τ 0).1 (τ 0).2).mpr ⟨rfl, rfl⟩)
    · intro a ha
      exact ite_eq_right fun h ↦ ha ((hunique (τ 0).1 a).mp h).2
  · intro x hx
    exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun a ↦
      ite_eq_right fun h ↦ hx ((hunique x a).mp h).1))

/-- Evaluating `prefixTrajPMF` at `k + 2` factors into the `k + 1`-prefix probability, the
transition probability from step `k`, and the action probability at step `k + 1`. -/
lemma prefixTrajPMF_succ_succ_apply (π : RandPolicy X A H) {k : ℕ} (hk : k + 2 ≤ H)
    (τ : Fin (k + 2) → X × A) :
    M.prefixTrajPMF π (k + 2) hk τ =
      M.prefixTrajPMF π (k + 1) (Nat.le_of_succ_le hk) (Fin.init τ) *
        M.trans ⟨k, by omega⟩ (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2 (τ (Fin.last (k + 1))).1 *
          π ⟨k + 1, hk⟩ (τ (Fin.last (k + 1))).1 (τ (Fin.last (k + 1))).2 := by
  classical
  simp only [prefixTrajPMF, PMF.bind_apply, PMF.map_apply]
  have hsnoc (τ' : Fin (k + 1) → X × A) (x' : X) (a' : A) :
      (τ = Fin.snoc τ' (x', a')) ↔
        τ' = Fin.init τ ∧ x' = (τ (Fin.last (k + 1))).1 ∧ a' = (τ (Fin.last (k + 1))).2 := by
    constructor
    · intro h
      rw [h]
      exact ⟨(Fin.init_snoc (α := fun _ ↦ X × A) (x', a') τ').symm, by simp, by simp⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp [Fin.snoc_init_self]
  rw [tsum_eq_single (Fin.init τ)]
  · rw [mul_assoc]
    refine congrArg (M.prefixTrajPMF π (k + 1) (Nat.le_of_succ_le hk) (Fin.init τ) * ·) ?_
    rw [tsum_eq_single (τ (Fin.last (k + 1))).1]
    · have hlast_eq : (Fin.init τ) (Fin.last k) = τ ⟨k, by omega⟩ := rfl
      rw [hlast_eq]
      congr 1
      rw [tsum_eq_single (τ (Fin.last (k + 1))).2]
      · exact ite_eq_left ((hsnoc (Fin.init τ) _ _).mpr ⟨rfl, rfl, rfl⟩)
      · intro a' ha'
        exact ite_eq_right fun h ↦ ha' ((hsnoc (Fin.init τ) _ a').mp h).2.2
    · intro x' hx'
      exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun a' ↦
        ite_eq_right fun h ↦ hx' ((hsnoc (Fin.init τ) x' a').mp h).2.1))
  · intro τ' hτ'
    exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun x' ↦
      mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun a' ↦
        ite_eq_right fun h ↦ hτ' ((hsnoc τ' x' a').mp h).1))))

/-- Definitional recurrence for `prefixTrajPMF` at `k + 2`. -/
lemma prefixTrajPMF_succ_succ_eq (π : RandPolicy X A H) (k : ℕ) (hk : k + 2 ≤ H) :
    M.prefixTrajPMF π (k + 2) hk =
      (M.prefixTrajPMF π (k + 1) (Nat.le_of_succ_le hk)).bind fun τ ↦
        (M.trans ⟨k, by omega⟩ (τ (Fin.last k)).1 (τ (Fin.last k)).2).bind fun x' ↦
          (π ⟨k + 1, hk⟩ x').map fun a' ↦ Fin.snoc τ (x', a') :=
  rfl

/-- Marginalizing the final step of `prefixTrajPMF` at length `k + 2` recovers `prefixTrajPMF` at
length `k + 1`. -/
lemma prefixTrajPMF_map_init (π : RandPolicy X A H) {k : ℕ} (hk : k + 2 ≤ H) :
    (M.prefixTrajPMF π (k + 2) hk).map Fin.init =
      M.prefixTrajPMF π (k + 1) (Nat.le_of_succ_le hk) := by
  rw [M.prefixTrajPMF_succ_succ_eq π k hk, PMF.map_bind]
  have hstep : ∀ τ : Fin (k + 1) → X × A,
      ((M.trans ⟨k, by omega⟩ (τ (Fin.last k)).1 (τ (Fin.last k)).2).bind fun x' ↦
        (π ⟨k + 1, hk⟩ x').map fun a' ↦ Fin.snoc (α := fun _ ↦ X × A) τ (x', a')).map
          (Fin.init : (Fin (k + 2) → X × A) → Fin (k + 1) → X × A) = PMF.pure τ := by
    intro τ
    rw [PMF.map_bind]
    have hinner : ∀ x' : X,
        ((π ⟨k + 1, hk⟩ x').map fun a' ↦ Fin.snoc (α := fun _ ↦ X × A) τ (x', a')).map
          (Fin.init : (Fin (k + 2) → X × A) → Fin (k + 1) → X × A) = PMF.pure τ := by
      intro x'
      rw [PMF.map_comp]
      have hfn :
          ((Fin.init : (Fin (k + 2) → X × A) → Fin (k + 1) → X × A) ∘
            fun a' : A ↦ Fin.snoc (α := fun _ ↦ X × A) τ (x', a')) =
            Function.const A τ := by
        funext a'
        exact Fin.init_snoc (α := fun _ ↦ X × A) (x', a') τ
      rw [hfn]
      exact PMF.map_const (π ⟨k + 1, hk⟩ x') τ
    simp_rw [hinner]
    exact PMF.bind_const _ _
  simp_rw [hstep]
  exact PMF.bind_pure _

/-- Marginalizing `prefixTrajPMF` from `m ≤ H` down to a shorter prefix `k ≤ m` recovers
`prefixTrajPMF` at length `k`. -/
lemma prefixTrajPMF_map_restrict (π : RandPolicy X A H) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ H),
      (M.prefixTrajPMF π m hm).map
          (fun (τ : Fin m → X × A) (i : Fin k) ↦ τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩) =
        M.prefixTrajPMF π k (Nat.le_trans hkm hm)
  | k, 0, hkm, _ => by
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0
      have hfn : (fun (τ' : Fin 0 → X × A) (i : Fin 0) ↦
          τ' ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_refl 0)⟩) = id := by
        funext τ' i
        exact Fin.elim0 i
      rw [hfn, PMF.map_id]
  | k, 1, hkm, hm => by
      by_cases hk_eq : k = 1
      · subst hk_eq
        have hfn : (fun (τ : Fin 1 → X × A) (i : Fin 1) ↦
            τ ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_refl 1)⟩) = id := by
          funext τ i
          rfl
        rw [hfn, PMF.map_id]
      · have hk0 : k = 0 := by omega
        subst hk0
        have hfn : (fun (τ' : Fin 1 → X × A) (i : Fin 0) ↦
            τ' ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩) =
            Function.const (Fin 1 → X × A) Fin.elim0 := by
          funext τ'
          exact Subsingleton.elim _ _
        rw [hfn, PMF.map_const]
        rfl
  | k, m + 2, hkm, hm => by
      by_cases hk_eq : k = m + 2
      · subst hk_eq
        have hfn : (fun (τ : Fin (m + 2) → X × A) (i : Fin (m + 2)) ↦
            τ ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_refl (m + 2))⟩) = id := by
          funext τ i
          rfl
        rw [hfn, PMF.map_id]
      · have hkm' : k ≤ m + 1 := Nat.le_of_lt_succ (lt_of_le_of_ne hkm hk_eq)
        have hcomp :
            (fun (τ : Fin (m + 2) → X × A) (i : Fin k) ↦
                τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩) =
              (fun (τ : Fin (m + 1) → X × A) (i : Fin k) ↦
                τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm'⟩) ∘ Fin.init := by
          funext τ i
          rfl
        rw [hcomp, ← PMF.map_comp, M.prefixTrajPMF_map_init π hm]
        exact prefixTrajPMF_map_restrict π hkm' (Nat.le_of_succ_le hm)
termination_by _ m _ _ => m

/-- The full trajectory distribution over `(Fin H → X × A)` induced by executing `π` in `M`. -/
noncomputable def trajPMF (π : RandPolicy X A H) : PMF (Fin H → X × A) :=
  M.prefixTrajPMF π H le_rfl

/-- Unfolding formula for `trajPMF`. -/
lemma trajPMF_def (π : RandPolicy X A H) :
    M.trajPMF π = M.prefixTrajPMF π H le_rfl :=
  rfl

/-- Restricting the full trajectory distribution `trajPMF` to a prefix `k ≤ H` yields
`prefixTrajPMF`. -/
lemma trajPMF_map_restrict (π : RandPolicy X A H) {k : ℕ} (hk : k ≤ H) :
    (M.trajPMF π).map (fun τ (i : Fin k) ↦ τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) =
      M.prefixTrajPMF π k hk :=
  M.prefixTrajPMF_map_restrict π hk le_rfl

/-- Closed-form product formula for the probability of a trajectory `τ : Fin H → X × A` under
`M.trajPMF π` when `H > 0`. -/
lemma trajPMF_apply_of_pos (π : RandPolicy X A H) (hH : 0 < H) (τ : Fin H → X × A) :
    M.trajPMF π τ =
      M.initState (τ ⟨0, hH⟩).1 *
        (∏ h : Fin H, π h (τ h).1 (τ h).2) *
        (∏ k : Fin (H - 1),
          M.trans ⟨k.1, by omega⟩
            (τ ⟨k.1, by omega⟩).1 (τ ⟨k.1, by omega⟩).2 (τ ⟨k.1 + 1, by omega⟩).1) := by
  have hgen :
      ∀ (m : ℕ) (hk : m + 1 ≤ H) (σ : Fin (m + 1) → X × A),
        M.prefixTrajPMF π (m + 1) hk σ =
          M.initState (σ ⟨0, Nat.succ_pos m⟩).1 *
            (∏ i : Fin (m + 1), π ⟨i.1, by omega⟩ (σ i).1 (σ i).2) *
            (∏ j : Fin m,
              M.trans ⟨j.1, by omega⟩
                (σ ⟨j.1, by omega⟩).1 (σ ⟨j.1, by omega⟩).2
                (σ ⟨j.1 + 1, by omega⟩).1) := by
    intro m hk σ
    induction m with
    | zero =>
        rw [M.prefixTrajPMF_one_apply π hk σ]
        simp
    | succ m' ih =>
        rw [M.prefixTrajPMF_succ_succ_apply π hk σ,
          ih (Nat.le_of_succ_le hk) (Fin.init σ)]
        have h0 : (Fin.init σ ⟨0, Nat.succ_pos m'⟩).1 = (σ ⟨0, Nat.succ_pos (m' + 1)⟩).1 := rfl
        have hpi :
            (∏ i : Fin (m' + 2), π ⟨i.1, by omega⟩ (σ i).1 (σ i).2) =
              (∏ i : Fin (m' + 1), π ⟨i.1, by omega⟩ (Fin.init σ i).1 (Fin.init σ i).2) *
                π ⟨m' + 1, hk⟩ (σ (Fin.last (m' + 1))).1 (σ (Fin.last (m' + 1))).2 := by
          rw [Fin.prod_univ_castSucc]
          rfl
        have htr :
            (∏ j : Fin (m' + 1),
              M.trans ⟨j.1, by omega⟩
                (σ ⟨j.1, by omega⟩).1 (σ ⟨j.1, by omega⟩).2
                (σ ⟨j.1 + 1, by omega⟩).1) =
              (∏ j : Fin m',
                M.trans ⟨j.1, by omega⟩
                  (Fin.init σ ⟨j.1, by omega⟩).1 (Fin.init σ ⟨j.1, by omega⟩).2
                  (Fin.init σ ⟨j.1 + 1, by omega⟩).1) *
                M.trans ⟨m', by omega⟩
                  (σ ⟨m', by omega⟩).1 (σ ⟨m', by omega⟩).2
                  (σ (Fin.last (m' + 1))).1 := by
          rw [Fin.prod_univ_castSucc]
          rfl
        rw [h0, hpi, htr]
        ring
  rcases Nat.exists_eq_succ_of_ne_zero hH.ne' with ⟨m, rfl⟩
  exact hgen m le_rfl τ

/-- At horizon `H = 0`, the unique empty trajectory has probability `1`. -/
@[simp, grind =]
lemma trajPMF_zero_horizon {M : RewardFreeMDP X A 0} (π : RandPolicy X A 0)
    (τ : Fin 0 → X × A) :
    M.trajPMF π τ = 1 :=
  M.prefixTrajPMF_zero π τ

/-- Trajectory distribution induced by sampling a policy from a mixture `p : PMF (RandPolicy X A H)`
and executing it in `M`. -/
noncomputable def mixTrajPMF (p : PMF (RandPolicy X A H)) : PMF (Fin H → X × A) :=
  p.bind M.trajPMF

/-- Unfolding formula for `mixTrajPMF`. -/
lemma mixTrajPMF_def (p : PMF (RandPolicy X A H)) :
    M.mixTrajPMF p = p.bind M.trajPMF :=
  rfl

/-- State-action occupancy measure `d_h^{M, π} : PMF (X × A)` at layer `h : Fin H`. -/
noncomputable def stateActionOccupancy (π : RandPolicy X A H) (h : Fin H) : PMF (X × A) :=
  (M.trajPMF π).map (· h)

/-- Unfolding formula for `stateActionOccupancy`. -/
lemma stateActionOccupancy_def (π : RandPolicy X A H) (h : Fin H) :
    M.stateActionOccupancy π h = (M.trajPMF π).map (· h) :=
  rfl

/-- State occupancy measure `d_h^{M, π} : PMF X` at layer `h : Fin H`. -/
noncomputable def stateOccupancy (π : RandPolicy X A H) (h : Fin H) : PMF X :=
  (M.trajPMF π).map (fun τ ↦ (τ h).1)

/-- Unfolding formula for `stateOccupancy`. -/
lemma stateOccupancy_def (π : RandPolicy X A H) (h : Fin H) :
    M.stateOccupancy π h = (M.trajPMF π).map (fun τ ↦ (τ h).1) :=
  rfl

/-- Mixture state-action occupancy measure `d_h^{M, p} : PMF (X × A)` at layer `h : Fin H`. -/
noncomputable def mixStateActionOccupancy (p : PMF (RandPolicy X A H)) (h : Fin H) :
    PMF (X × A) :=
  (M.mixTrajPMF p).map (· h)

/-- Unfolding formula for `mixStateActionOccupancy`. -/
lemma mixStateActionOccupancy_def (p : PMF (RandPolicy X A H)) (h : Fin H) :
    M.mixStateActionOccupancy p h = (M.mixTrajPMF p).map (· h) :=
  rfl

/-- Mixture state occupancy measure `d_h^{M, p} : PMF X` at layer `h : Fin H`. -/
noncomputable def mixStateOccupancy (p : PMF (RandPolicy X A H)) (h : Fin H) : PMF X :=
  (M.mixTrajPMF p).map (fun τ ↦ (τ h).1)

/-- Unfolding formula for `mixStateOccupancy`. -/
lemma mixStateOccupancy_def (p : PMF (RandPolicy X A H)) (h : Fin H) :
    M.mixStateOccupancy p h = (M.mixTrajPMF p).map (fun τ ↦ (τ h).1) :=
  rfl

/-- Marginalizing `stateActionOccupancy` onto its first coordinate yields `stateOccupancy`. -/
@[simp, grind =]
lemma stateActionOccupancy_map_fst (π : RandPolicy X A H) (h : Fin H) :
    (M.stateActionOccupancy π h).map Prod.fst = M.stateOccupancy π h := by
  rw [stateActionOccupancy_def, stateOccupancy_def, PMF.map_comp]
  rfl

/-- State occupancy expressed as the prefix marginal at `h.1 + 1`. -/
private lemma stateActionOccupancy_eq_prefix_last (π : RandPolicy X A H) (h : Fin H) :
    M.stateActionOccupancy π h =
      (M.prefixTrajPMF π (h.1 + 1) h.2).map (· (Fin.last h.1)) := by
  rw [stateActionOccupancy_def, ← M.trajPMF_map_restrict π h.2, PMF.map_comp]
  congr 1

/-- State-action occupancy at layer `0` (`h.1 = 0`). -/
lemma stateActionOccupancy_zero (π : RandPolicy X A H) (h0 : 0 < H) :
    M.stateActionOccupancy π ⟨0, h0⟩ =
      M.initState.bind fun x ↦ (π ⟨0, h0⟩ x).map (x, ·) := by
  rw [M.stateActionOccupancy_eq_prefix_last π ⟨0, h0⟩]
  change (M.initState.bind fun x ↦ (π ⟨0, h0⟩ x).map fun a _ ↦ (x, a)).map (· (Fin.last 0)) = _
  rw [PMF.map_bind]
  refine congrArg (M.initState.bind ·) (funext fun x ↦ ?_)
  rw [PMF.map_comp]
  rfl

/-- Forward recurrence for state-action occupancy from layer `k` to `k + 1`. -/
lemma stateActionOccupancy_succ (π : RandPolicy X A H) {k : ℕ} (hk : k + 1 < H) :
    M.stateActionOccupancy π ⟨k + 1, hk⟩ =
      (M.stateActionOccupancy π ⟨k, Nat.lt_of_succ_lt hk⟩).bind fun xa ↦
        (M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2).bind fun x' ↦
          (π ⟨k + 1, hk⟩ x').map (x', ·) := by
  rw [M.stateActionOccupancy_eq_prefix_last π ⟨k + 1, hk⟩,
    M.stateActionOccupancy_eq_prefix_last π ⟨k, Nat.lt_of_succ_lt hk⟩]
  rw [M.prefixTrajPMF_succ_succ_eq π k hk]
  rw [PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun τ ↦ ?_)
  rw [PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun x' ↦ ?_)
  rw [PMF.map_comp]
  have hfn :
      ((fun z : Fin (k + 2) → X × A ↦ z (Fin.last (k + 1))) ∘
        fun a' : A ↦ Fin.snoc (α := fun _ ↦ X × A) τ (x', a')) = (x', ·) := by
    ext a' <;> simp [Fin.snoc_last]
  rw [hfn]

/-- State occupancy at layer `0` (`h.1 = 0`) equals `M.initState`. -/
@[simp, grind =]
lemma stateOccupancy_zero (π : RandPolicy X A H) (h0 : 0 < H) :
    M.stateOccupancy π ⟨0, h0⟩ = M.initState := by
  rw [← M.stateActionOccupancy_map_fst π ⟨0, h0⟩, M.stateActionOccupancy_zero π h0, PMF.map_bind]
  have hconst : ∀ x : X, ((π ⟨0, h0⟩ x).map (x, ·)).map Prod.fst = PMF.pure x := by
    intro x
    rw [PMF.map_comp]
    exact PMF.map_const (π ⟨0, h0⟩ x) x
  simp_rw [hconst]
  exact PMF.bind_pure M.initState

/-- Forward recurrence for state occupancy from layer `k` to `k + 1`. -/
lemma stateOccupancy_succ (π : RandPolicy X A H) {k : ℕ} (hk : k + 1 < H) :
    M.stateOccupancy π ⟨k + 1, hk⟩ =
      (M.stateActionOccupancy π ⟨k, Nat.lt_of_succ_lt hk⟩).bind fun xa ↦
        M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2 := by
  rw [← M.stateActionOccupancy_map_fst π ⟨k + 1, hk⟩, M.stateActionOccupancy_succ π hk,
    PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun xa ↦ ?_)
  rw [PMF.map_bind]
  have hconst : ∀ x' : X, ((π ⟨k + 1, hk⟩ x').map (x', ·)).map Prod.fst = PMF.pure x' := by
    intro x'
    rw [PMF.map_comp]
    exact PMF.map_const (π ⟨k + 1, hk⟩ x') x'
  simp_rw [hconst]
  exact PMF.bind_pure _

/-- Factorization of `stateActionOccupancy` as `stateOccupancy` followed by action kernel `π h`. -/
lemma stateActionOccupancy_eq_stateOccupancy_bind (π : RandPolicy X A H) (h : Fin H) :
    M.stateActionOccupancy π h =
      (M.stateOccupancy π h).bind fun x ↦ (π h x).map (x, ·) := by
  rcases h with ⟨k, hk⟩
  rcases k with _ | k'
  · rw [M.stateActionOccupancy_zero π hk, M.stateOccupancy_zero π hk]
  · rw [M.stateActionOccupancy_succ π hk, M.stateOccupancy_succ π hk, PMF.bind_bind]

/-- Pointwise factorization `d_h^{M, π}(x, a) = d_h^{M, π}(x) * π_h(a ∣ x)`. -/
lemma stateActionOccupancy_apply (π : RandPolicy X A H) (h : Fin H) (x : X) (a : A) :
    M.stateActionOccupancy π h (x, a) = M.stateOccupancy π h x * π h x a := by
  classical
  rw [M.stateActionOccupancy_eq_stateOccupancy_bind π h, PMF.bind_apply]
  simp_rw [PMF.map_apply]
  rw [tsum_eq_single x]
  · congr 1
    rw [tsum_eq_single a]
    · exact ite_eq_left rfl
    · intro a' ha'
      exact ite_eq_right fun heq ↦ ha' (congrArg Prod.snd heq).symm
  · intro x' hx'
    exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun a' ↦
      ite_eq_right fun heq ↦ hx' (congrArg Prod.fst heq).symm))

/-- State-action occupancy is pointwise bounded by state occupancy. -/
lemma stateActionOccupancy_apply_le_stateOccupancy (π : RandPolicy X A H) (h : Fin H)
    (x : X) (a : A) :
    M.stateActionOccupancy π h (x, a) ≤ M.stateOccupancy π h x := by
  rw [M.stateActionOccupancy_apply π h x a]
  exact mul_le_of_le_one_right' (PMF.coe_le_one (π h x) a)

/-- Marginalizing `stateActionOccupancy` over actions yields `stateOccupancy`. -/
lemma stateOccupancy_apply (π : RandPolicy X A H) (h : Fin H) (x : X) :
    M.stateOccupancy π h x = ∑' a : A, M.stateActionOccupancy π h (x, a) := by
  simp_rw [M.stateActionOccupancy_apply π h x]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- Mixture state-action occupancy expressed as a `PMF.bind` over `p`. -/
lemma mixStateActionOccupancy_eq_bind (p : PMF (RandPolicy X A H)) (h : Fin H) :
    M.mixStateActionOccupancy p h = p.bind fun π ↦ M.stateActionOccupancy π h := by
  rw [mixStateActionOccupancy_def, mixTrajPMF_def, PMF.map_bind]
  rfl

/-- Mixture state occupancy expressed as a `PMF.bind` over `p`. -/
lemma mixStateOccupancy_eq_bind (p : PMF (RandPolicy X A H)) (h : Fin H) :
    M.mixStateOccupancy p h = p.bind fun π ↦ M.stateOccupancy π h := by
  rw [mixStateOccupancy_def, mixTrajPMF_def, PMF.map_bind]
  rfl

/-- Evaluating `mixStateActionOccupancy` at `(x, a)` as a `tsum` over policies. -/
lemma mixStateActionOccupancy_apply (p : PMF (RandPolicy X A H)) (h : Fin H) (xa : X × A) :
    M.mixStateActionOccupancy p h xa = ∑' π, p π * M.stateActionOccupancy π h xa := by
  rw [M.mixStateActionOccupancy_eq_bind p h, PMF.bind_apply]

/-- Evaluating `mixStateOccupancy` at `x` as a `tsum` over policies. -/
lemma mixStateOccupancy_apply (p : PMF (RandPolicy X A H)) (h : Fin H) (x : X) :
    M.mixStateOccupancy p h x = ∑' π, p π * M.stateOccupancy π h x := by
  rw [M.mixStateOccupancy_eq_bind p h, PMF.bind_apply]

/-- Marginalizing `mixStateActionOccupancy` onto `X` yields `mixStateOccupancy`. -/
@[simp, grind =]
lemma mixStateActionOccupancy_map_fst (p : PMF (RandPolicy X A H)) (h : Fin H) :
    (M.mixStateActionOccupancy p h).map Prod.fst = M.mixStateOccupancy p h := by
  rw [mixStateActionOccupancy_def, mixStateOccupancy_def, PMF.map_comp]
  rfl

/-- Mixture state occupancy equals the action marginal of mixture state-action occupancy. -/
lemma mixStateOccupancy_eq_tsum_action (p : PMF (RandPolicy X A H)) (h : Fin H) (x : X) :
    M.mixStateOccupancy p h x = ∑' a : A, M.mixStateActionOccupancy p h (x, a) := by
  simp_rw [M.mixStateOccupancy_apply p h x, M.mixStateActionOccupancy_apply p h,
    M.stateOccupancy_apply]
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_comm

/-- Evaluating `mixStateActionOccupancy` for a uniform policy mixture `uniformPolicyMix T hT π`. -/
lemma mixStateActionOccupancy_uniformPolicyMix (T : ℕ) (hT : 0 < T)
    (π : Fin T → RandPolicy X A H) (h : Fin H) (xa : X × A) :
    M.mixStateActionOccupancy (uniformPolicyMix T hT π) h xa =
      (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, M.stateActionOccupancy (π t) h xa := by
  rw [M.mixStateActionOccupancy_apply]
  exact tsum_uniformPolicyMix_mul T hT π (fun ρ ↦ M.stateActionOccupancy ρ h xa)

/-- Evaluating `mixStateOccupancy` for a uniform policy mixture `uniformPolicyMix T hT π`. -/
lemma mixStateOccupancy_uniformPolicyMix (T : ℕ) (hT : 0 < T)
    (π : Fin T → RandPolicy X A H) (h : Fin H) (x : X) :
    M.mixStateOccupancy (uniformPolicyMix T hT π) h x =
      (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, M.stateOccupancy (π t) h x := by
  rw [M.mixStateOccupancy_apply]
  exact tsum_uniformPolicyMix_mul T hT π (fun ρ ↦ M.stateOccupancy ρ h x)

/-! ### Policy splicing invariance for prefix distributions and occupancies -/

/-- Prefix trajectory distributions up to length `k ≤ c` depend only on policy choices before
layer `c`. -/
lemma prefixTrajPMF_policyComp_of_le (π π' : RandPolicy X A H) (c : ℕ) :
    ∀ (k : ℕ), k ≤ c → ∀ (hkH : k ≤ H),
      M.prefixTrajPMF (policyComp π π' c) k hkH = M.prefixTrajPMF π k hkH
  | 0, _, _ => rfl
  | 1, hkc, hkH => by
      simp only [prefixTrajPMF]
      refine congrArg (M.initState.bind ·) (funext fun x ↦ ?_)
      rw [policyComp_of_lt π π' (show (⟨0, hkH⟩ : Fin H).1 < c by dsimp; omega)]
  | k + 2, hkc, hkH => by
      simp only [prefixTrajPMF]
      rw [prefixTrajPMF_policyComp_of_le π π' c (k + 1) (Nat.le_of_succ_le hkc)
        (Nat.le_of_succ_le hkH)]
      refine congrArg (PMF.bind _) (funext fun τ ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun x' ↦ ?_)
      rw [policyComp_of_lt π π' (show (⟨k + 1, hkH⟩ : Fin H).1 < c by dsimp; omega)]

/-- State occupancy at any layer `h` with `h.1 ≤ c` is unaffected by splicing at `c`. -/
lemma stateOccupancy_policyComp_of_le (π π' : RandPolicy X A H) {c : ℕ} {h : Fin H}
    (hhc : h.1 ≤ c) :
    M.stateOccupancy (policyComp π π' c) h = M.stateOccupancy π h := by
  rcases h with ⟨k, hk⟩
  rcases k with _ | k'
  · simp [M.stateOccupancy_zero]
  · have hsa :
        M.stateActionOccupancy (policyComp π π' c) ⟨k', Nat.lt_of_succ_lt hk⟩ =
          M.stateActionOccupancy π ⟨k', Nat.lt_of_succ_lt hk⟩ := by
      rw [M.stateActionOccupancy_eq_prefix_last, M.stateActionOccupancy_eq_prefix_last,
        M.prefixTrajPMF_policyComp_of_le π π' c (k' + 1) hhc (Nat.le_of_lt hk)]
    rw [M.stateOccupancy_succ _ hk, M.stateOccupancy_succ π hk, hsa]

/-- State-action occupancy at any layer `h` with `h.1 < c` is unaffected by splicing at `c`. -/
lemma stateActionOccupancy_policyComp_of_lt (π π' : RandPolicy X A H) {c : ℕ} {h : Fin H}
    (hhc : h.1 < c) :
    M.stateActionOccupancy (policyComp π π' c) h = M.stateActionOccupancy π h := by
  rw [M.stateActionOccupancy_eq_prefix_last, M.stateActionOccupancy_eq_prefix_last,
    M.prefixTrajPMF_policyComp_of_le π π' c (h.1 + 1) hhc h.2]

/-- Splicing `π` with `π'` at `c = h.1` produces state-action occupancy equal to following `π` to
layer `h` and then sampling from `π' h`. -/
lemma stateActionOccupancy_policyComp_at (π π' : RandPolicy X A H) (h : Fin H) :
    M.stateActionOccupancy (policyComp π π' h.1) h =
      (M.stateOccupancy π h).bind fun x ↦ (π' h x).map (x, ·) := by
  rw [M.stateActionOccupancy_eq_stateOccupancy_bind (policyComp π π' h.1) h,
    M.stateOccupancy_policyComp_of_le π π' (le_refl h.1)]
  refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
  rw [policyComp_of_le π π' (le_refl h.1)]

/-- Pointwise occupancy formula for splicing `π` with the uniform policy `unifPolicy` at layer
`h.1`. -/
lemma stateActionOccupancy_policyComp_unif [Fintype A] [Nonempty A]
    (π : RandPolicy X A H) (h : Fin H) (x : X) (a : A) :
    M.stateActionOccupancy (policyComp π (unifPolicy X H) h.1) h (x, a) =
      M.stateOccupancy π h x / Fintype.card A := by
  rw [M.stateActionOccupancy_apply, M.stateOccupancy_policyComp_of_le π _ (le_refl h.1),
    policyComp_of_le π _ (le_refl h.1), unifPolicy_apply, PMF.uniformFintype_apply,
    div_eq_mul_inv]

/-! ### Expected returns, backward dynamic programming, and performance difference -/

/-- Expected cumulative deterministic return `J_r^M(π) = ∑_h E^{M,π}[r_h(x_h, a_h)]`. -/
noncomputable def expectedReturn (r : Fin H → X → A → ℝ) (π : RandPolicy X A H) : ℝ :=
  ∑ h : Fin H, ∑' xa : X × A, (M.stateActionOccupancy π h xa).toReal * r h xa.1 xa.2

/-- Unfolding formula for `expectedReturn`. -/
lemma expectedReturn_def (r : Fin H → X → A → ℝ) (π : RandPolicy X A H) :
    M.expectedReturn r π =
      ∑ h : Fin H, ∑' xa : X × A, (M.stateActionOccupancy π h xa).toReal * r h xa.1 xa.2 :=
  rfl

/-- Backward expected return-to-go helper `vValueAux r π rem k hkr x` for remaining steps `rem`
from layer `k` (`k + rem = H`). -/
noncomputable def vValueAux (r : Fin H → X → A → ℝ) (π : RandPolicy X A H) :
    ∀ (rem k : ℕ), k + rem = H → X → ℝ
  | 0, _, _, _ => 0
  | rem + 1, k, hkr, x =>
      let hk : k < H := by omega
      ∑' a : A, (π ⟨k, hk⟩ x a).toReal *
        (r ⟨k, hk⟩ x a +
          ∑' x' : X, (M.trans ⟨k, hk⟩ x a x').toReal *
            vValueAux r π rem (k + 1) (by omega) x')

/-- Definitional equation for `vValueAux` at `rem = 0`. -/
lemma vValueAux_zero (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    (k : ℕ) (hkr : k + 0 = H) (x : X) :
    M.vValueAux r π 0 k hkr x = 0 :=
  rfl

/-- Definitional equation for `vValueAux` at `rem + 1`. -/
lemma vValueAux_succ (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    (rem k : ℕ) (hkr : k + (rem + 1) = H) (x : X) :
    M.vValueAux r π (rem + 1) k hkr x =
      ∑' a : A, (π ⟨k, by omega⟩ x a).toReal *
        (r ⟨k, by omega⟩ x a +
          ∑' x' : X, (M.trans ⟨k, by omega⟩ x a x').toReal *
            M.vValueAux r π rem (k + 1) (by omega) x') :=
  rfl

/-- State value function `V_k^{M, π}(x)` for `k ≤ H` under reward `r`. -/
noncomputable def vValue (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    (k : ℕ) (hk : k ≤ H) (x : X) : ℝ :=
  M.vValueAux r π (H - k) k (Nat.add_sub_of_le hk) x

/-- Unfolding formula for `vValue`. -/
lemma vValue_def (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    (k : ℕ) (hk : k ≤ H) (x : X) :
    M.vValue r π k hk x = M.vValueAux r π (H - k) k (Nat.add_sub_of_le hk) x :=
  rfl

/-- State-action Q-function `Q_h^{M, π}(x, a)` at layer `h : Fin H` under reward `r`. -/
noncomputable def qValue (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    (h : Fin H) (x : X) (a : A) : ℝ :=
  r h x a + ∑' x' : X, (M.trans h x a x').toReal * M.vValue r π (h.1 + 1) h.2 x'

/-- Unfolding formula for `qValue`. -/
lemma qValue_def (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    (h : Fin H) (x : X) (a : A) :
    M.qValue r π h x a =
      r h x a + ∑' x' : X, (M.trans h x a x').toReal * M.vValue r π (h.1 + 1) h.2 x' :=
  rfl

private lemma vValueAux_eq_of_eq (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    {r₁ r₂ k : ℕ} (hr : r₁ = r₂) (hkr₁ : k + r₁ = H) (hkr₂ : k + r₂ = H) (x : X) :
    M.vValueAux r π r₁ k hkr₁ x = M.vValueAux r π r₂ k hkr₂ x := by
  subst hr
  rfl

/-- At the terminal horizon `k = H`, the value function vanishes identically. -/
@[simp, grind =]
lemma vValue_last (r : Fin H → X → A → ℝ) (π : RandPolicy X A H) (x : X) :
    M.vValue r π H (le_refl H) x = 0 := by
  unfold vValue
  rw [M.vValueAux_eq_of_eq r π (Nat.sub_self H) (Nat.add_sub_of_le (le_refl H)) (Nat.add_zero H) x]
  rfl

/-- Bellman expectation relation expressing `vValue` at layer `h.1` as the `π h`-average of
`qValue`. -/
lemma vValue_eq_tsum_qValue (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    (h : Fin H) (x : X) :
    M.vValue r π h.1 (Nat.le_of_lt h.2) x =
      ∑' a : A, (π h x a).toReal * M.qValue r π h x a := by
  rcases h with ⟨k, hk⟩
  unfold vValue qValue
  rw [M.vValueAux_eq_of_eq r π (r₂ := (H - (k + 1)) + 1) (by omega)
    (Nat.add_sub_of_le (Nat.le_of_lt hk)) (by omega) x]
  rfl

/-- Helper lemma: `PMF.toReal` weights are summable over any type. -/
private lemma pmf_summable_toReal {α : Type*} (p : PMF α) :
    Summable (fun z ↦ (p z).toReal) := by
  have hs : Summable (fun z ↦ (p z).toNNReal) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have hcoe : (fun z ↦ ((p z).toNNReal : ℝ≥0∞)) = p := by
      funext z
      exact ENNReal.coe_toNNReal (p.apply_ne_top z)
    rw [hcoe]
    exact p.tsum_coe_ne_top
  exact NNReal.summable_coe.mpr hs

/-- Helper lemma: `PMF.toReal` weights sum to `1`. -/
private lemma pmf_tsum_toReal {α : Type*} (p : PMF α) :
    ∑' z, (p z).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one]

/-- Helper lemma: integrating a bounded function against `PMF.toReal` is summable. -/
private lemma summable_pmf_toReal_mul {α : Type*} (p : PMF α) (f : α → ℝ)
    {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    Summable (fun z ↦ (p z).toReal * f z) := by
  have habs : Summable (fun z ↦ (p z).toReal * C) := (pmf_summable_toReal p).mul_right C
  refine Summable.of_norm_bounded habs fun z ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf z) ENNReal.toReal_nonneg

private lemma tsum_pmf_toReal_mul_le {α : Type*} (p : PMF α) (f : α → ℝ)
    {C : ℝ} (_hC : 0 ≤ C) (hf : ∀ z, |f z| ≤ C) :
    |∑' z, (p z).toReal * f z| ≤ C := by
  have hsum : Summable (fun z ↦ (p z).toReal * f z) := summable_pmf_toReal_mul p f hf
  calc
    |∑' z, (p z).toReal * f z|
      ≤ ∑' z, |(p z).toReal * f z| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' z, (p z).toReal * C := by
        refine Summable.tsum_le_tsum (fun z ↦ ?_) hsum.abs
          ((pmf_summable_toReal p).mul_right C)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hf z) ENNReal.toReal_nonneg
    _ = (∑' z, (p z).toReal) * C := tsum_mul_right
    _ = C := by rw [pmf_tsum_toReal p, one_mul]

/-- Summability and uniform bound on `vValue` when rewards are uniformly bounded. -/
lemma abs_vValue_le (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    {B : ℝ} (hB : 0 ≤ B) (hr : ∀ h x a, |r h x a| ≤ B) :
    ∀ (rem k : ℕ) (hkr : k + rem = H) (x : X),
      |M.vValueAux r π rem k hkr x| ≤ (rem : ℝ) * B
  | 0, k, hkr, x => by simp [vValueAux]
  | rem + 1, k, hkr, x => by
      have hk : k < H := by omega
      have ih := abs_vValue_le r π hB hr rem (k + 1) (by omega)
      have hq : ∀ a : A, |r ⟨k, hk⟩ x a +
          ∑' x' : X, (M.trans ⟨k, hk⟩ x a x').toReal *
            M.vValueAux r π rem (k + 1) (by omega) x'| ≤ ((rem + 1 : ℕ) : ℝ) * B := by
        intro a
        have hstep := tsum_pmf_toReal_mul_le (M.trans ⟨k, hk⟩ x a)
          (M.vValueAux r π rem (k + 1) (by omega)) (by positivity) ih
        calc
          |r ⟨k, hk⟩ x a + ∑' x' : X, (M.trans ⟨k, hk⟩ x a x').toReal *
              M.vValueAux r π rem (k + 1) (by omega) x'|
            ≤ |r ⟨k, hk⟩ x a| + |∑' x' : X, (M.trans ⟨k, hk⟩ x a x').toReal *
                M.vValueAux r π rem (k + 1) (by omega) x'| := abs_add_le _ _
          _ ≤ B + (rem : ℝ) * B := add_le_add (hr ⟨k, hk⟩ x a) hstep
          _ = ((rem + 1 : ℕ) : ℝ) * B := by push_cast; ring
      exact tsum_pmf_toReal_mul_le (π ⟨k, hk⟩ x) _ (by positivity) hq

/-- Uniform bound on `qValue` when rewards are uniformly bounded by `B ≥ 0`. -/
lemma abs_qValue_le (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    {B : ℝ} (hB : 0 ≤ B) (hr : ∀ h x a, |r h x a| ≤ B) (h : Fin H) (x : X) (a : A) :
    |M.qValue r π h x a| ≤ (H : ℝ) * B := by
  have hv : ∀ x', |M.vValue r π (h.1 + 1) h.2 x'| ≤ ((H - (h.1 + 1) : ℕ) : ℝ) * B :=
    M.abs_vValue_le r π hB hr (H - (h.1 + 1)) (h.1 + 1) (Nat.add_sub_of_le h.2)
  have htail := tsum_pmf_toReal_mul_le (M.trans h x a) (M.vValue r π (h.1 + 1) h.2)
    (by positivity) hv
  have hle : (1 : ℝ) + ((H - (h.1 + 1) : ℕ) : ℝ) ≤ H := by
    have hh : h.1 + 1 ≤ H := h.2
    have hnat : 1 + (H - (h.1 + 1)) ≤ H := by omega
    exact_mod_cast hnat
  calc
    |M.qValue r π h x a|
      ≤ |r h x a| + |∑' x' : X, (M.trans h x a x').toReal *
          M.vValue r π (h.1 + 1) h.2 x'| := abs_add_le _ _
    _ ≤ B + ((H - (h.1 + 1) : ℕ) : ℝ) * B := add_le_add (hr h x a) htail
    _ = (1 + ((H - (h.1 + 1) : ℕ) : ℝ)) * B := by ring
    _ ≤ (H : ℝ) * B := mul_le_mul_of_nonneg_right hle hB

/-- Helper: double sum over `X × A` equals iterated sum of `PMF` over `X` then `A` for bounded
functions. -/
private lemma tsum_stateActionOccupancy_toReal_mul (π : RandPolicy X A H) (h : Fin H)
    (f : X → A → ℝ) {C : ℝ} (hf : ∀ x a, |f x a| ≤ C) :
    ∑' xa : X × A, (M.stateActionOccupancy π h xa).toReal * f xa.1 xa.2 =
      ∑' x : X, (M.stateOccupancy π h x).toReal * ∑' a : A, (π h x a).toReal * f x a := by
  have hsum_prod :
      Summable (fun xa : X × A ↦ (M.stateActionOccupancy π h xa).toReal * f xa.1 xa.2) :=
    summable_pmf_toReal_mul (M.stateActionOccupancy π h) (fun xa ↦ f xa.1 xa.2)
      fun xa ↦ hf xa.1 xa.2
  rw [hsum_prod.tsum_prod' fun x ↦
    hsum_prod.comp_injective fun a₁ a₂ heq ↦ (Prod.mk.inj heq).2]
  refine tsum_congr fun x ↦ ?_
  have hsum_a : Summable (fun a : A ↦ (π h x a).toReal * f x a) :=
    summable_pmf_toReal_mul (π h x) (f x) (hf x)
  rw [← hsum_a.tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  rw [M.stateActionOccupancy_apply π h x a, ENNReal.toReal_mul, mul_assoc]

/-- Helper: Fubini interchange for integrating a bounded function against `p.bind κ`. -/
private lemma tsum_bind_toReal_mul {α β : Type*} [Nonempty α] [Nonempty β]
    (p : PMF α) (κ : α → PMF β) (g : β → ℝ) {C : ℝ} (hg : ∀ b, |g b| ≤ C) :
    ∑' b : β, (p.bind κ b).toReal * g b =
      ∑' a : α, (p a).toReal * ∑' b : β, (κ a b).toReal * g b := by
  let a₀ : α := Classical.arbitrary α
  let b₀ : β := Classical.arbitrary β
  have hC : 0 ≤ C := le_trans (abs_nonneg (g b₀)) (hg b₀)
  let fb : α × β → ℝ := fun z ↦ (p z.1).toReal * ((κ z.1 z.2).toReal * C)
  have hfb_nonneg : (0 : α × β → ℝ) ≤ fb := fun z ↦
    mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg hC)
  have h1 : ∀ a : α, Summable (fun b : β ↦ fb (a, b)) := fun a ↦
    ((pmf_summable_toReal (κ a)).mul_right C).mul_left (p a).toReal
  have h2 : Summable (fun a : α ↦ ∑' b : β, fb (a, b)) := by
    have heq : (fun a : α ↦ ∑' b : β, fb (a, b)) = fun a ↦ (p a).toReal * C := by
      funext a
      dsimp only [fb]
      rw [tsum_mul_left, tsum_mul_right, pmf_tsum_toReal (κ a), one_mul]
    rw [heq]
    exact (pmf_summable_toReal p).mul_right C
  have hpb : Summable fb := (summable_prod_of_nonneg hfb_nonneg).mpr ⟨h1, h2⟩
  have hnorm : Summable (fun z : α × β ↦ ‖(p z.1).toReal * (κ z.1 z.2).toReal * g z.2‖) := by
    refine hpb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun z ↦ ?_
    dsimp only [fb]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hg z.2) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hsum_all : Summable (fun z : α × β ↦ (p z.1).toReal * (κ z.1 z.2).toReal * g z.2) :=
    hnorm.of_norm
  have hrow_all : ∀ b : β, Summable (fun a : α ↦ (p a).toReal * (κ a b).toReal * g b) := by
    intro b
    have hrow : Summable (fun a : α ↦ (p a).toReal * (κ a b).toReal) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (κ a) b)))
        (pmf_summable_toReal p)
    exact hrow.mul_right (g b)
  have hcol_all : ∀ a : α, Summable (fun b : β ↦ (p a).toReal * (κ a b).toReal * g b) := by
    intro a
    have hcol : Summable (fun b : β ↦ (κ a b).toReal * g b) :=
      summable_pmf_toReal_mul (κ a) g hg
    simpa only [mul_assoc] using hcol.mul_left (p a).toReal
  have hleft :
      ∑' b : β, (p.bind κ b).toReal * g b =
        ∑' b : β, ∑' a : α, (p a).toReal * (κ a b).toReal * g b := by
    refine tsum_congr fun b ↦ ?_
    rw [PMF.bind_apply]
    have hne_pt : ∀ a : α, p a * κ a b ≠ ⊤ :=
      fun a ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((κ a).apply_ne_top b)
    have htoReal : (∑' a : α, p a * κ a b).toReal = ∑' a : α, (p a).toReal * (κ a b).toReal := by
      rw [ENNReal.tsum_toReal_eq hne_pt]
      exact tsum_congr fun a ↦ ENNReal.toReal_mul
    rw [htoReal, ← tsum_mul_right]
  rw [hleft, hsum_all.tsum_comm' hcol_all hrow_all]
  refine tsum_congr fun a ↦ ?_
  have hcol : Summable (fun b : β ↦ (κ a b).toReal * g b) :=
    summable_pmf_toReal_mul (κ a) g hg
  rw [← hcol.tsum_mul_left]
  exact tsum_congr fun b ↦ mul_assoc _ _ _

/-- Helper: pushing a bounded function forward by one MDP step equals integrating its `trans`
expectation under `stateActionOccupancy`. -/
private lemma tsum_stateOccupancy_succ_toReal_mul (π : RandPolicy X A H)
    {k : ℕ} (hk : k + 1 < H) (g : X → ℝ) {C : ℝ} (hg : ∀ x, |g x| ≤ C) :
    ∑' x' : X, (M.stateOccupancy π ⟨k + 1, hk⟩ x').toReal * g x' =
      ∑' xa : X × A, (M.stateActionOccupancy π ⟨k, Nat.lt_of_succ_lt hk⟩ xa).toReal *
        ∑' x' : X, (M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2 x').toReal * g x' := by
  let ⟨xa₀, _⟩ := (M.stateActionOccupancy π ⟨k, Nat.lt_of_succ_lt hk⟩).support_nonempty
  let ⟨x₀, _⟩ := (M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa₀.1 xa₀.2).support_nonempty
  have : Nonempty (X × A) := ⟨xa₀⟩
  have : Nonempty X := ⟨x₀⟩
  rw [M.stateOccupancy_succ π hk]
  exact tsum_bind_toReal_mul (M.stateActionOccupancy π ⟨k, Nat.lt_of_succ_lt hk⟩)
    (fun xa ↦ M.trans ⟨k, Nat.lt_of_succ_lt hk⟩ xa.1 xa.2) g hg

private lemma vValue_eq_zero_of_eq (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    {k : ℕ} (hk : k ≤ H) (hkH : k = H) (x : X) :
    M.vValue r π k hk x = 0 := by
  subst hkH
  exact M.vValue_last r π x

/-- Expected cumulative reward from layer `k` onward equals the initial-of-subtrajectory
expectation of `vValue`. -/
private lemma tsum_tail_expectedReturn_eq_vValue (r : Fin H → X → A → ℝ) (π : RandPolicy X A H)
    {B : ℝ} (hB : 0 ≤ B) (hr : ∀ h x a, |r h x a| ≤ B) :
    ∀ (rem k : ℕ) (hkr : k + rem = H),
      (∑ i : Fin rem,
        ∑' xa : X × A,
          (M.stateActionOccupancy π ⟨k + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 k) hkr⟩
            xa).toReal *
            r ⟨k + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 k) hkr⟩ xa.1 xa.2) =
        if hlt : k < H then
          ∑' x : X, (M.stateOccupancy π ⟨k, hlt⟩ x).toReal *
            M.vValue r π k (Nat.le_of_lt hlt) x
        else 0
  | 0, k, hkr => by
      have hkH : ¬ k < H := by omega
      simp [hkH]
  | rem + 1, k, hkr => by
      have hk : k < H := by omega
      rw [dite_eq_left hk]
      have ih := tsum_tail_expectedReturn_eq_vValue r π hB hr rem (k + 1) (by omega)
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ]
      have htail :
          (∑ i : Fin rem,
            ∑' xa : X × A,
              (M.stateActionOccupancy π
                ⟨k + (i.1 + 1),
                  Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (Nat.succ_lt_succ i.2) k) hkr⟩
                  xa).toReal *
                r ⟨k + (i.1 + 1),
                  Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (Nat.succ_lt_succ i.2) k) hkr⟩
                  xa.1 xa.2) =
            ∑' xa : X × A, (M.stateActionOccupancy π ⟨k, hk⟩ xa).toReal *
              ∑' x' : X, (M.trans ⟨k, hk⟩ xa.1 xa.2 x').toReal * M.vValue r π (k + 1) hk x' := by
        have hreidx :
            (∑ i : Fin rem,
              ∑' xa : X × A,
                (M.stateActionOccupancy π
                  ⟨k + (i.1 + 1),
                    Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (Nat.succ_lt_succ i.2) k) hkr⟩
                    xa).toReal *
                  r ⟨k + (i.1 + 1),
                    Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (Nat.succ_lt_succ i.2) k) hkr⟩
                    xa.1 xa.2) =
              ∑ i : Fin rem,
                ∑' xa : X × A,
                  (M.stateActionOccupancy π
                    ⟨(k + 1) + i.1,
                      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 (k + 1)) (by omega)⟩
                      xa).toReal *
                    r ⟨(k + 1) + i.1,
                      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 (k + 1)) (by omega)⟩
                      xa.1 xa.2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfin : (⟨k + (i.1 + 1),
              Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (Nat.succ_lt_succ i.2) k) hkr⟩ : Fin H) =
              ⟨(k + 1) + i.1,
                Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 (k + 1)) (by omega)⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
        rw [hreidx, ih]
        by_cases hlt' : k + 1 < H
        · rw [dite_eq_left hlt']
          exact M.tsum_stateOccupancy_succ_toReal_mul π hlt' (M.vValue r π (k + 1) hk)
            (M.abs_vValue_le r π hB hr (H - (k + 1)) (k + 1) (Nat.add_sub_of_le hk))
        · rw [dite_eq_right hlt']
          have heqH : k + 1 = H := by omega
          have hv0 : ∀ x', M.vValue r π (k + 1) hk x' = 0 :=
            fun x' ↦ M.vValue_eq_zero_of_eq r π hk heqH x'
          simp [hv0]
      rw [htail]
      have hsum_r : Summable (fun xa : X × A ↦
          (M.stateActionOccupancy π ⟨k, hk⟩ xa).toReal * r ⟨k, hk⟩ xa.1 xa.2) :=
        summable_pmf_toReal_mul _ _ fun xa ↦ hr ⟨k, hk⟩ xa.1 xa.2
      have hsum_tail : Summable (fun xa : X × A ↦
          (M.stateActionOccupancy π ⟨k, hk⟩ xa).toReal *
            ∑' x' : X, (M.trans ⟨k, hk⟩ xa.1 xa.2 x').toReal * M.vValue r π (k + 1) hk x') :=
        summable_pmf_toReal_mul _ _ fun xa ↦
          tsum_pmf_toReal_mul_le (M.trans ⟨k, hk⟩ xa.1 xa.2) _ (by positivity)
            (M.abs_vValue_le r π hB hr (H - (k + 1)) (k + 1) (Nat.add_sub_of_le hk))
      rw [← hsum_r.tsum_add hsum_tail]
      have hq :
          (∑' xa : X × A,
            ((M.stateActionOccupancy π ⟨k, hk⟩ xa).toReal * r ⟨k, hk⟩ xa.1 xa.2 +
              (M.stateActionOccupancy π ⟨k, hk⟩ xa).toReal *
                ∑' x' : X, (M.trans ⟨k, hk⟩ xa.1 xa.2 x').toReal * M.vValue r π (k + 1) hk x')) =
            ∑' xa : X × A, (M.stateActionOccupancy π ⟨k, hk⟩ xa).toReal *
              M.qValue r π ⟨k, hk⟩ xa.1 xa.2 := by
        refine tsum_congr fun xa ↦ ?_
        rw [M.qValue_def, mul_add]
      rw [hq, M.tsum_stateActionOccupancy_toReal_mul π ⟨k, hk⟩
        (M.qValue r π ⟨k, hk⟩) (M.abs_qValue_le r π hB hr ⟨k, hk⟩)]
      refine tsum_congr fun x ↦ ?_
      rw [M.vValue_eq_tsum_qValue r π ⟨k, hk⟩ x]

/-- Under bounded rewards, `expectedReturn M r π` equals the initial-state expectation of
`vValue M r π 0`. -/
theorem expectedReturn_eq_tsum_initState_vValue (r : Fin H → X → A → ℝ)
    (π : RandPolicy X A H) {B : ℝ} (hB : 0 ≤ B) (hr : ∀ h x a, |r h x a| ≤ B) :
    M.expectedReturn r π =
      ∑' x : X, (M.initState x).toReal * M.vValue r π 0 (Nat.zero_le H) x := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [expectedReturn, vValue_last]
  · rw [expectedReturn_def]
    have h0 := M.tsum_tail_expectedReturn_eq_vValue r π hB hr H 0 (zero_add H)
    rw [dite_eq_left hH, M.stateOccupancy_zero π hH] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hfin :
        (⟨0 + h.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left h.2 0) (zero_add H)⟩ : Fin H) = h :=
      Fin.ext (zero_add h.1)
    rw [hfin]

/-- **Finite-horizon performance difference lemma** (Kakade–Langford): for any policies `π, π'`
and bounded deterministic rewards `r`, `J_r^M(π') - J_r^M(π)` equals
`∑ h, ∑' x, d_h^{M,π'}(x) * (E_{a ~ π'_h(x)}[Q_h^{M,π}(x,a)] - V_h^{M,π}(x))`. -/
theorem performanceDifference (r : Fin H → X → A → ℝ) (π π' : RandPolicy X A H)
    {B : ℝ} (hB : 0 ≤ B) (hr : ∀ h x a, |r h x a| ≤ B) :
    M.expectedReturn r π' - M.expectedReturn r π =
      ∑ h : Fin H, ∑' x : X, (M.stateOccupancy π' h x).toReal *
        ((∑' a : A, (π' h x a).toReal * M.qValue r π h x a) -
          M.vValue r π h.1 (Nat.le_of_lt h.2) x) := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [expectedReturn]
  · rw [expectedReturn_def, M.expectedReturn_eq_tsum_initState_vValue r π hB hr]
    let EV : ∀ k : ℕ, k ≤ H → ℝ := fun k hk ↦
      if hlt : k < H then
        ∑' x : X, (M.stateOccupancy π' ⟨k, hlt⟩ x).toReal * M.vValue r π k hk x
      else 0
    have hEV_zero :
        EV 0 (Nat.zero_le H) =
          ∑' x : X, (M.initState x).toReal * M.vValue r π 0 (Nat.zero_le H) x := by
      simp [EV, hH, M.stateOccupancy_zero]
    have hEV_top : EV H (le_refl H) = 0 := by simp [EV]
    have hterm : ∀ h : Fin H,
        ∑' x : X, (M.stateOccupancy π' h x).toReal *
            ((∑' a : A, (π' h x a).toReal * M.qValue r π h x a) -
              M.vValue r π h.1 (Nat.le_of_lt h.2) x) =
          (∑' xa : X × A, (M.stateActionOccupancy π' h xa).toReal * r h xa.1 xa.2) +
            (EV (h.1 + 1) h.2 - EV h.1 (Nat.le_of_lt h.2)) := by
      intro h
      let g1 : X → ℝ := fun x ↦ ∑' a : A, (π' h x a).toReal * M.qValue r π h x a
      let g2 : X → ℝ := fun x ↦ M.vValue r π h.1 (Nat.le_of_lt h.2) x
      have hg1_bd : ∀ x : X, |g1 x| ≤ (H : ℝ) * B := fun x ↦
        tsum_pmf_toReal_mul_le (π' h x) (M.qValue r π h x) (by positivity)
          (M.abs_qValue_le r π hB hr h x)
      have hg2_bd : ∀ x : X, |g2 x| ≤ ((H - h.1 : ℕ) : ℝ) * B :=
        M.abs_vValue_le r π hB hr (H - h.1) h.1 (Nat.add_sub_of_le (Nat.le_of_lt h.2))
      have hsum1 : Summable (fun x : X ↦ (M.stateOccupancy π' h x).toReal * g1 x) :=
        summable_pmf_toReal_mul (M.stateOccupancy π' h) g1 hg1_bd
      have hsum2 : Summable (fun x : X ↦ (M.stateOccupancy π' h x).toReal * g2 x) :=
        summable_pmf_toReal_mul (M.stateOccupancy π' h) g2 hg2_bd
      have hsub :
          (∑' x : X, (M.stateOccupancy π' h x).toReal * (g1 x - g2 x)) =
            (∑' x : X, (M.stateOccupancy π' h x).toReal * g1 x) -
              ∑' x : X, (M.stateOccupancy π' h x).toReal * g2 x := by
        simp_rw [mul_sub]
        exact hsum1.tsum_sub hsum2
      have hq1 :
          (∑' x : X, (M.stateOccupancy π' h x).toReal * g1 x) =
            ∑' xa : X × A, (M.stateActionOccupancy π' h xa).toReal * M.qValue r π h xa.1 xa.2 :=
        (M.tsum_stateActionOccupancy_toReal_mul π' h (M.qValue r π h)
          (M.abs_qValue_le r π hB hr h)).symm
      have hv_bd :
          ∀ x', |M.vValue r π (h.1 + 1) h.2 x'| ≤ ((H - (h.1 + 1) : ℕ) : ℝ) * B :=
        M.abs_vValue_le r π hB hr (H - (h.1 + 1)) (h.1 + 1) (Nat.add_sub_of_le h.2)
      have hsum_r : Summable (fun xa : X × A ↦
          (M.stateActionOccupancy π' h xa).toReal * r h xa.1 xa.2) :=
        summable_pmf_toReal_mul _ _ fun xa ↦ hr h xa.1 xa.2
      have hsum_tail : Summable (fun xa : X × A ↦
          (M.stateActionOccupancy π' h xa).toReal *
            ∑' x' : X, (M.trans h xa.1 xa.2 x').toReal * M.vValue r π (h.1 + 1) h.2 x') :=
        summable_pmf_toReal_mul _ _ fun xa ↦
          tsum_pmf_toReal_mul_le (M.trans h xa.1 xa.2) _ (by positivity) hv_bd
      have hq_split :
          (∑' xa : X × A, (M.stateActionOccupancy π' h xa).toReal *
              M.qValue r π h xa.1 xa.2) =
            (∑' xa : X × A, (M.stateActionOccupancy π' h xa).toReal * r h xa.1 xa.2) +
              ∑' xa : X × A, (M.stateActionOccupancy π' h xa).toReal *
                ∑' x' : X, (M.trans h xa.1 xa.2 x').toReal * M.vValue r π (h.1 + 1) h.2 x' := by
        rw [← hsum_r.tsum_add hsum_tail]
        refine tsum_congr fun xa ↦ ?_
        rw [M.qValue_def, mul_add]
      have hnext :
          (∑' xa : X × A, (M.stateActionOccupancy π' h xa).toReal *
              ∑' x' : X, (M.trans h xa.1 xa.2 x').toReal * M.vValue r π (h.1 + 1) h.2 x') =
            EV (h.1 + 1) h.2 := by
        by_cases hlt : h.1 + 1 < H
        · dsimp only [EV]
          rw [dite_eq_left hlt]
          exact (M.tsum_stateOccupancy_succ_toReal_mul π' hlt
            (M.vValue r π (h.1 + 1) h.2) hv_bd).symm
        · have heqH : h.1 + 1 = H := by omega
          have hv0 : ∀ x', M.vValue r π (h.1 + 1) h.2 x' = 0 :=
            fun x' ↦ M.vValue_eq_zero_of_eq r π h.2 heqH x'
          dsimp only [EV]
          rw [dite_eq_right hlt]
          simp [hv0]
      have hcurr :
          (∑' x : X, (M.stateOccupancy π' h x).toReal * g2 x) =
            EV h.1 (Nat.le_of_lt h.2) := by
        dsimp only [EV, g2]
        rw [dite_eq_left h.2]
      rw [hsub, hq1, hq_split, hnext, hcurr]
      ring
    have hsum_tele :
        ∀ (k : ℕ) (hk : k ≤ H),
          (∑ i : Fin k, (EV (i.1 + 1) (Nat.lt_of_lt_of_le i.2 hk) -
              EV i.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le i.2 hk)))) =
            EV k hk - EV 0 (Nat.zero_le H) := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (Nat.le_of_succ_le hk)]
          ring
    rw [Finset.sum_congr rfl fun h _ ↦ hterm h, Finset.sum_add_distrib,
      hsum_tele H (le_refl H), hEV_top, zero_sub, hEV_zero]
    ring

end RewardFreeMDP

/-- Concrete non-degenerate `RewardFreeMDP` on `Bool` states and actions over horizon `2` whose
deterministic policies achieve strictly distinct state occupancies and expected returns. -/
theorem exists_nontrivial_rewardFreeMDP :
    ∃ (M : RewardFreeMDP.{0, 0} Bool Bool 2) (r : Fin 2 → Bool → Bool → ℝ)
      (π π' : RandPolicy Bool Bool 2),
      π ∈ detPolicySet Bool Bool 2 ∧ π' ∈ detPolicySet Bool Bool 2 ∧
      M.stateOccupancy π ⟨1, by decide⟩ ≠ M.stateOccupancy π' ⟨1, by decide⟩ ∧
      M.expectedReturn r π < M.expectedReturn r π' := by
  let M : RewardFreeMDP.{0, 0} Bool Bool 2 :=
    { initState := PMF.pure false
      trans := fun h x a ↦ if h.1 = 0 then PMF.pure a else PMF.pure x }
  let r : Fin 2 → Bool → Bool → ℝ := fun h x _ ↦
    if h.1 = 1 ∧ x = true then 1 else 0
  let π0 : DetPolicy Bool Bool 2 := fun _ _ ↦ false
  let π1 : DetPolicy Bool Bool 2 := fun _ _ ↦ true
  let π := π0.toRandPolicy
  let π' := π1.toRandPolicy
  have hso0 : M.stateOccupancy π ⟨1, by decide⟩ = PMF.pure false := by
    rw [M.stateOccupancy_succ π (by decide), M.stateActionOccupancy_zero π (by decide)]
    ext x
    simp [M, π, π0]
  have hso1 : M.stateOccupancy π' ⟨1, by decide⟩ = PMF.pure true := by
    rw [M.stateOccupancy_succ π' (by decide), M.stateActionOccupancy_zero π' (by decide)]
    ext x
    simp [M, π', π1]
  have hne : M.stateOccupancy π ⟨1, by decide⟩ ≠ M.stateOccupancy π' ⟨1, by decide⟩ := by
    intro h
    have htrue := congrArg (fun p : PMF Bool ↦ p true) h
    rw [hso0, hso1] at htrue
    simp at htrue
  have hz0 : M.stateOccupancy π (0 : Fin 2) = PMF.pure false :=
    M.stateOccupancy_zero π (by decide)
  have hs0 : M.stateOccupancy π (1 : Fin 2) = PMF.pure false := hso0
  have hz1 : M.stateOccupancy π' (0 : Fin 2) = PMF.pure false :=
    M.stateOccupancy_zero π' (by decide)
  have hs1 : M.stateOccupancy π' (1 : Fin 2) = PMF.pure true := hso1
  have hret0 : M.expectedReturn r π = 0 := by
    rw [M.expectedReturn_def, Fin.sum_univ_two]
    simp_rw [tsum_fintype, Fintype.sum_prod_type, M.stateActionOccupancy_apply, hz0, hs0]
    dsimp [M, r, π, π0]
    simp
  have hret1 : M.expectedReturn r π' = 1 := by
    rw [M.expectedReturn_def, Fin.sum_univ_two]
    simp_rw [tsum_fintype, Fintype.sum_prod_type, M.stateActionOccupancy_apply, hz1, hs1]
    dsimp [M, r, π', π1]
    simp
  refine ⟨M, r, π, π', ⟨π0, rfl⟩, ⟨π1, rfl⟩, hne, ?_⟩
  linarith

end ProbabilityTheory
