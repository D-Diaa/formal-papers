module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Stochastic Multi-Location Inventory Control: Dynamics, Policies, and Trajectory Rollout

Discrete-time stochastic multi-location inventory control models over `M` locations with
nonnegative order quantities `u_k ∈ ℝ≥0^M` and nonnegative demands `w_k ∈ ℝ≥0^M`:

`x_{k+1, i} = x_{0, i} + ∑_{j=0}^{k} (u_{j, i} - w_{j, i})`.

1. **State trajectory (`invState`)**: cumulative inventory after `k` periods, recursion
   (`invState_zero`, `invState_succ`, `invState_succ_init`), and joint measurability
   (`measurable_invState`).
2. **Policies (`MarkovPolicy`, `CausalPolicy`, `SingleMarkovPolicy`, `decoupledPolicy`)**:
   Markov and causal randomized policies as Mathlib `ProbabilityTheory.Kernel`s, stationary
   and deterministic specializations, `SingleMarkovPolicy.toMulti`, and inductive product
   kernels (`piKernel`, `decoupledPolicy`) with coordinate marginal `decoupledPolicy_map_eval`.
3. **Trajectory rollout (`stepKernel`, `rolloutKernel`, `deterministicTrajectory`)**:
   finite-horizon trajectory law on `Fin N → Fin M → ℝ≥0` via `Kernel.compProd`, with
   `rolloutKernel_isMarkov`, `lintegral_rolloutKernel_succ`, `rolloutKernel_snoc_integral`,
   `rolloutKernel_restrict_eq`, `rolloutKernel_deterministic`, and `rolloutKernel_decoupled_map`.
4. **Problems and regularity (`InventoryProblem`, `InventoryProblem.loc`)**: pure-data
   multi-location problem specification and regularity predicates (`IsRegularOrderingCost`,
   `IsRegularHoldingCost`, `IsIndependentBoundedDemand`, `IsIIDBoundedDemand`,
   `IsBoundedDemandUpTo`) together with projection transfers to single-location subproblems.

## Main declarations

- `Optimization.InventoryControl.invState`, `invState_def`, `invState_apply`, `invState_zero`,
  `invState_succ`, `invState_succ_init`, `measurable_invState`.
- `Optimization.InventoryControl.MarkovPolicy`, `CausalPolicy`, `MarkovPolicy.toCausal`,
  `IsStationaryPolicy`, `deterministicCausalPolicy`, `deterministicMarkovPolicy`,
  `SingleMarkovPolicy`, `SingleMarkovPolicy.toMulti`, `piKernel`, `decoupledPolicy`,
  `decoupledPolicy_map_eval`, `decoupledPolicy_map_coord_pi`, `decoupledPolicy_eq_toMulti`.
- `Optimization.InventoryControl.stepKernel`, `rolloutKernel`, `rolloutKernel_isMarkov`,
  `lintegral_rolloutKernel_succ`, `rolloutKernel_snoc_integral`, `rolloutKernel_restrict_eq`,
  `deterministicTrajectory`, `rolloutKernel_deterministic`, `rolloutKernel_decoupled_map`.
- `Optimization.InventoryControl.InventoryProblem`, `InventoryProblem.loc`,
  `IsRegularOrderingCost`, `isRegularOrderingCost_fixedPlusLinear`, `IsRegularHoldingCost`,
  `IsIndependentBoundedDemand`, `IsIIDBoundedDemand`, `IsBoundedDemandUpTo`,
  `isBoundedDemandUpTo_loc`, `isIndependentBoundedDemand_loc`, `isIIDBoundedDemand_loc`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

/-! ### 1. State trajectory -/

section StateTrajectory

/-- Multi-location inventory state after `k` periods from initial inventory `x₀`, under
order trajectory `u : Fin k → Fin M → ℝ≥0` and demand sequence `w : ℕ → Fin M → ℝ≥0`. -/
def invState {M : ℕ} (x₀ : Fin M → ℝ) (k : ℕ) (u : Fin k → Fin M → ℝ≥0)
    (w : ℕ → Fin M → ℝ≥0) : Fin M → ℝ :=
  fun i ↦ x₀ i + ∑ j : Fin k, ((u j i : ℝ) - (w j i : ℝ))

lemma invState_def {M : ℕ} (x₀ : Fin M → ℝ) (k : ℕ) (u : Fin k → Fin M → ℝ≥0)
    (w : ℕ → Fin M → ℝ≥0) :
    invState x₀ k u w = fun i ↦ x₀ i + ∑ j : Fin k, ((u j i : ℝ) - (w j i : ℝ)) := by rfl

lemma invState_apply {M : ℕ} (x₀ : Fin M → ℝ) (k : ℕ) (u : Fin k → Fin M → ℝ≥0)
    (w : ℕ → Fin M → ℝ≥0) (i : Fin M) :
    invState x₀ k u w i = x₀ i + ∑ j : Fin k, ((u j i : ℝ) - (w j i : ℝ)) := by rfl

@[simp, grind =]
lemma invState_zero {M : ℕ} (x₀ : Fin M → ℝ) (u : Fin 0 → Fin M → ℝ≥0)
    (w : ℕ → Fin M → ℝ≥0) : invState x₀ 0 u w = x₀ := by ext i; simp [invState]

@[simp, grind =]
lemma invState_succ {M : ℕ} (x₀ : Fin M → ℝ) (k : ℕ) (u : Fin k → Fin M → ℝ≥0)
    (a : Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0) :
    invState x₀ (k + 1) (Fin.snoc u a) w =
      fun i ↦ invState x₀ k u w i + ((a i : ℝ) - (w k i : ℝ)) := by
  ext i
  simp only [invState, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.snoc_last, Fin.val_last]
  ring

/-- Recursion for `invState` at step `k + 1` in terms of `Fin.init u` and `u (Fin.last k)`. -/
lemma invState_succ_init {M : ℕ} (x₀ : Fin M → ℝ) (k : ℕ) (u : Fin (k + 1) → Fin M → ℝ≥0)
    (w : ℕ → Fin M → ℝ≥0) (i : Fin M) :
    invState x₀ (k + 1) u w i =
      invState x₀ k (Fin.init u) w i + (u (Fin.last k) i : ℝ) - (w k i : ℝ) := by
  have h := congrFun (invState_succ x₀ k (Fin.init u) (u (Fin.last k)) w) i
  rw [Fin.snoc_init_self] at h; linarith

/-- Joint measurability of `invState` in initial state, order prefix, and demand sequence. -/
@[fun_prop]
lemma measurable_invState {M k : ℕ} :
    Measurable (fun p : (Fin M → ℝ) × (Fin k → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) ↦
      invState p.1 k p.2.1 p.2.2) := by
  refine measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i |>.comp measurable_fst).add
    (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact (NNReal.continuous_coe.measurable.comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd.fst))).sub
    (NNReal.continuous_coe.measurable.comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply (j : ℕ)).comp measurable_snd.snd)))

/-- Measurability of `invState` in `(x₀, u)` for fixed demand sequence `w`. -/
lemma measurable_invState_pair {M k : ℕ} (w : ℕ → Fin M → ℝ≥0) :
    Measurable (fun p : (Fin M → ℝ) × (Fin k → Fin M → ℝ≥0) ↦ invState p.1 k p.2 w) :=
  measurable_invState.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- Measurability of `invState` in `(w, u)` for fixed initial inventory `x₀`. -/
lemma measurable_invState_traj {M k : ℕ} (x₀ : Fin M → ℝ) :
    Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin k → Fin M → ℝ≥0) ↦ invState x₀ k p.2 p.1) :=
  measurable_invState.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))

end StateTrajectory

/-! ### 2. Policies and decoupled product kernels -/

section Policies

/-- Randomized Markov policy for `M` locations. -/
abbrev MarkovPolicy (M : ℕ) := ℕ → Kernel (Fin M → ℝ) (Fin M → ℝ≥0)

/-- Randomized causal (history-dependent) policy for `M` locations. -/
abbrev CausalPolicy (M : ℕ) :=
  (k : ℕ) → Kernel ((Fin M → ℝ) × (Fin k → Fin M → ℝ≥0)) (Fin M → ℝ≥0)

/-- Embedding of a Markov policy as a causal policy ignoring order history. -/
def MarkovPolicy.toCausal {M : ℕ} (π : MarkovPolicy M) : CausalPolicy M :=
  fun k ↦ (π k).comap Prod.fst measurable_fst

lemma MarkovPolicy.toCausal_def {M : ℕ} (π : MarkovPolicy M) :
    π.toCausal = fun k ↦ (π k).comap Prod.fst measurable_fst := by rfl

@[simp, grind =]
lemma MarkovPolicy.toCausal_apply {M : ℕ} (π : MarkovPolicy M) (k : ℕ)
    (p : (Fin M → ℝ) × (Fin k → Fin M → ℝ≥0)) : π.toCausal k p = π k p.1 := by rfl

/-- `MarkovPolicy.toCausal` preserves `IsMarkovKernel` at every time step. -/
instance MarkovPolicy.instIsMarkovKernel_toCausal {M : ℕ} (π : MarkovPolicy M) (k : ℕ)
    [IsMarkovKernel (π k)] : IsMarkovKernel (π.toCausal k) := by
  rw [MarkovPolicy.toCausal]; infer_instance

/-- A Markov policy is stationary if its transition kernel is time-invariant. -/
def IsStationaryPolicy {M : ℕ} (π : MarkovPolicy M) : Prop := ∀ k, π k = π 0

lemma isStationaryPolicy_def {M : ℕ} (π : MarkovPolicy M) :
    IsStationaryPolicy π = (∀ k, π k = π 0) := by rfl

@[simp, grind =]
lemma isStationaryPolicy_iff {M : ℕ} {π : MarkovPolicy M} :
    IsStationaryPolicy π ↔ ∀ k, π k = π 0 := by rfl

/-- Deterministic causal policy constructed from jointly measurable feedback maps. -/
noncomputable def deterministicCausalPolicy {M : ℕ}
    (f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0))
    (hf : ∀ k, Measurable (Function.uncurry (f k))) : CausalPolicy M :=
  fun k ↦ Kernel.deterministic (fun p ↦ f k p.1 p.2) (hf k)

lemma deterministicCausalPolicy_def {M : ℕ}
    (f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0))
    (hf : ∀ k, Measurable (Function.uncurry (f k))) :
    deterministicCausalPolicy f hf = fun k ↦ Kernel.deterministic (fun p ↦ f k p.1 p.2) (hf k) :=
  by rfl

@[simp, grind =]
lemma deterministicCausalPolicy_apply {M : ℕ}
    (f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0))
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (k : ℕ)
    (p : (Fin M → ℝ) × (Fin k → Fin M → ℝ≥0)) :
    deterministicCausalPolicy f hf k p = Measure.dirac (f k p.1 p.2) :=
  Kernel.deterministic_apply (hf k) p

/-- Deterministic causal policies are Markov kernels at every step. -/
instance deterministicCausalPolicy_isMarkov {M : ℕ}
    (f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0))
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (k : ℕ) :
    IsMarkovKernel (deterministicCausalPolicy f hf k) :=
  Kernel.isMarkovKernel_deterministic (hf k)

/-- Deterministic Markov policy constructed from measurable state-feedback maps. -/
noncomputable def deterministicMarkovPolicy {M : ℕ}
    (f : ℕ → (Fin M → ℝ) → (Fin M → ℝ≥0)) (hf : ∀ k, Measurable (f k)) : MarkovPolicy M :=
  fun k ↦ Kernel.deterministic (f k) (hf k)

lemma deterministicMarkovPolicy_def {M : ℕ}
    (f : ℕ → (Fin M → ℝ) → (Fin M → ℝ≥0)) (hf : ∀ k, Measurable (f k)) :
    deterministicMarkovPolicy f hf = fun k ↦ Kernel.deterministic (f k) (hf k) := by rfl

@[simp, grind =]
lemma deterministicMarkovPolicy_apply {M : ℕ}
    (f : ℕ → (Fin M → ℝ) → (Fin M → ℝ≥0)) (hf : ∀ k, Measurable (f k))
    (k : ℕ) (x : Fin M → ℝ) :
    deterministicMarkovPolicy f hf k x = Measure.dirac (f k x) :=
  Kernel.deterministic_apply (hf k) x

/-- Deterministic Markov policies are Markov kernels at every step. -/
instance deterministicMarkovPolicy_isMarkov {M : ℕ}
    (f : ℕ → (Fin M → ℝ) → (Fin M → ℝ≥0)) (hf : ∀ k, Measurable (f k)) (k : ℕ) :
    IsMarkovKernel (deterministicMarkovPolicy f hf k) :=
  Kernel.isMarkovKernel_deterministic (hf k)

/-- Casting a deterministic Markov policy to causal agrees with `deterministicCausalPolicy`. -/
lemma deterministicMarkovPolicy_toCausal {M : ℕ}
    (f : ℕ → (Fin M → ℝ) → (Fin M → ℝ≥0)) (hf : ∀ k, Measurable (f k))
    (hf' : ∀ k, Measurable (Function.uncurry fun x (_ : Fin k → Fin M → ℝ≥0) ↦ f k x) :=
      fun k ↦ (hf k).comp measurable_fst) :
    (deterministicMarkovPolicy f hf).toCausal =
      deterministicCausalPolicy (fun k x _ ↦ f k x) hf' := by
  ext1 k; ext1 p
  rw [MarkovPolicy.toCausal_apply, deterministicMarkovPolicy_apply,
    deterministicCausalPolicy_apply]

/-- Randomized Markov policy for a single location on scalar state `ℝ` and order `ℝ≥0`. -/
abbrev SingleMarkovPolicy := ℕ → Kernel ℝ ℝ≥0

/-- Embed a single-location Markov policy as a `1`-location `MarkovPolicy 1`. -/
noncomputable def SingleMarkovPolicy.toMulti (π : SingleMarkovPolicy) : MarkovPolicy 1 :=
  fun k ↦ ((π k).comap (MeasurableEquiv.funUnique (Fin 1) ℝ)
    (MeasurableEquiv.measurable _)).map (MeasurableEquiv.funUnique (Fin 1) ℝ≥0).symm

lemma SingleMarkovPolicy.toMulti_def (π : SingleMarkovPolicy) :
    π.toMulti = fun k ↦ ((π k).comap (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (MeasurableEquiv.measurable _)).map (MeasurableEquiv.funUnique (Fin 1) ℝ≥0).symm := by rfl

@[simp, grind =]
lemma SingleMarkovPolicy.toMulti_apply (π : SingleMarkovPolicy) (k : ℕ) (x : Fin 1 → ℝ) :
    π.toMulti k x = (π k (x 0)).map (fun y _ ↦ y) := by
  simp only [toMulti, Kernel.map_apply _ (MeasurableEquiv.measurable _), Kernel.comap_apply]; rfl

/-- `SingleMarkovPolicy.toMulti` preserves `IsMarkovKernel`. -/
instance SingleMarkovPolicy.instIsMarkovKernel_toMulti (π : SingleMarkovPolicy) (k : ℕ)
    [IsMarkovKernel (π k)] : IsMarkovKernel (π.toMulti k) :=
  Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- Inductive product of `M` scalar kernels `κ i : Kernel ℝ ℝ≥0`. -/
noncomputable def piKernel :
    {M : ℕ} → (Fin M → Kernel ℝ ℝ≥0) → Kernel (Fin M → ℝ) (Fin M → ℝ≥0)
  | 0, _ => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | M + 1, κ =>
    let head := (κ 0).comap (fun x : Fin (M + 1) → ℝ ↦ x 0) (measurable_pi_apply 0)
    let tail := (piKernel (Fin.tail κ)).comap Fin.tail
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ)
    (head ×ₖ tail).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ≥0) 0).symm

@[simp, grind =]
lemma piKernel_zero (κ : Fin 0 → Kernel ℝ ℝ≥0) (x : Fin 0 → ℝ) :
    piKernel κ x = Measure.dirac Fin.elim0 := Kernel.deterministic_apply measurable_const x

/-- Every product of scalar Markov kernels is a Markov kernel. -/
instance piKernel_isMarkov :
    {M : ℕ} → (κ : Fin M → Kernel ℝ ℝ≥0) → [∀ i, IsMarkovKernel (κ i)] →
      IsMarkovKernel (piKernel κ)
  | 0, _, _ => by rw [piKernel]; exact Kernel.isMarkovKernel_deterministic measurable_const
  | M + 1, κ, hκ => by
    have htail : ∀ i : Fin M, IsMarkovKernel (Fin.tail κ i) := fun i ↦ hκ i.succ
    have ih : IsMarkovKernel (piKernel (Fin.tail κ)) := piKernel_isMarkov (Fin.tail κ)
    rw [piKernel]; exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- When each `κ i` is Markov, `piKernel κ x` equals `Measure.pi fun i ↦ κ i (x i)`. -/
lemma piKernel_apply_eq_pi :
    {M : ℕ} → (κ : Fin M → Kernel ℝ ℝ≥0) → [∀ i, IsMarkovKernel (κ i)] →
      (x : Fin M → ℝ) → piKernel κ x = Measure.pi fun i ↦ κ i (x i)
  | 0, κ, _, x => by
    rw [piKernel_zero]
    refine Measure.ext fun s _ ↦ ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨y, hy⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ Subsingleton.elim z y ▸ hy
      rw [huniv, measure_univ, measure_univ]
  | M + 1, κ, hκ, x => by
    have htail : ∀ i : Fin M, IsMarkovKernel (Fin.tail κ i) := fun i ↦ hκ i.succ
    have ih := piKernel_apply_eq_pi (Fin.tail κ) (Fin.tail x)
    have h_isM : IsMarkovKernel (piKernel (Fin.tail κ)) := piKernel_isMarkov (Fin.tail κ)
    have hmeas : Measurable
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ≥0) 0).symm :=
      MeasurableEquiv.measurable _
    change ((_ ×ₖ _).map _) x = _
    rw [Kernel.map_apply _ hmeas, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply, ih]
    exact (measurePreserving_piFinSuccAbove (fun i ↦ κ i (x i)) 0).symm.map_eq

/-- Pushing `piKernel κ x` forward to coordinate `i` recovers `κ i (x i)`. -/
lemma piKernel_map_eval {M : ℕ} (κ : Fin M → Kernel ℝ ℝ≥0) [∀ i, IsMarkovKernel (κ i)]
    (x : Fin M → ℝ) (i : Fin M) : (piKernel κ x).map (fun a ↦ a i) = κ i (x i) := by
  rw [piKernel_apply_eq_pi κ x, (measurePreserving_eval (fun j ↦ κ j (x j)) i).map_eq]

/-- Decoupled multi-location Markov policy formed from independent single-location policies. -/
noncomputable def decoupledPolicy {M : ℕ} (πloc : Fin M → SingleMarkovPolicy) :
    MarkovPolicy M := fun k ↦ piKernel fun i ↦ πloc i k

lemma decoupledPolicy_def {M : ℕ} (πloc : Fin M → SingleMarkovPolicy) :
    decoupledPolicy πloc = fun k ↦ piKernel fun i ↦ πloc i k := by rfl

@[simp, grind =]
lemma decoupledPolicy_apply {M : ℕ} (πloc : Fin M → SingleMarkovPolicy) (k : ℕ) :
    decoupledPolicy πloc k = piKernel fun i ↦ πloc i k := by rfl

/-- A decoupled policy of Markov single-location policies is a Markov kernel at each step. -/
instance decoupledPolicy_isMarkov {M : ℕ} (πloc : Fin M → SingleMarkovPolicy) (k : ℕ)
    [∀ i, IsMarkovKernel (πloc i k)] : IsMarkovKernel (decoupledPolicy πloc k) := by
  rw [decoupledPolicy_apply]; infer_instance

/-- At each step `k` and state `x`, `decoupledPolicy` equals the coordinate product measure. -/
lemma decoupledPolicy_apply_eq_pi {M : ℕ} (πloc : Fin M → SingleMarkovPolicy) (k : ℕ)
    [∀ i, IsMarkovKernel (πloc i k)] (x : Fin M → ℝ) :
    decoupledPolicy πloc k x = Measure.pi fun i ↦ πloc i k (x i) :=
  piKernel_apply_eq_pi (fun i ↦ πloc i k) x

/-- Pushing `decoupledPolicy πloc k x` forward along coordinate `i` gives `πloc i k (x i)`. -/
lemma decoupledPolicy_map_eval {M : ℕ} (πloc : Fin M → SingleMarkovPolicy) (k : ℕ)
    [∀ i, IsMarkovKernel (πloc i k)] (x : Fin M → ℝ) (i : Fin M) :
    (decoupledPolicy πloc k x).map (fun a ↦ a i) = πloc i k (x i) :=
  piKernel_map_eval (fun j ↦ πloc j k) x i

/-- Pushing `decoupledPolicy πloc k x` forward along `fun a (_ : Fin 1) ↦ a i` equals
`(πloc i).toMulti k (fun _ ↦ x i)`. -/
lemma decoupledPolicy_map_coord_pi {M : ℕ} (πloc : Fin M → SingleMarkovPolicy) (k : ℕ)
    [∀ i, IsMarkovKernel (πloc i k)] (x : Fin M → ℝ) (i : Fin M) :
    (decoupledPolicy πloc k x).map (fun a (_ : Fin 1) ↦ a i) =
      (πloc i).toMulti k (fun _ ↦ x i) := by
  have hm2 : Measurable (fun y : ℝ≥0 ↦ fun _ : Fin 1 ↦ y) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [SingleMarkovPolicy.toMulti_apply, ← decoupledPolicy_map_eval πloc k x i]
  exact (Measure.map_map hm2 (measurable_pi_apply i)).symm

/-- For `M = 1`, `decoupledPolicy πloc` coincides with `(πloc 0).toMulti`. -/
lemma decoupledPolicy_eq_toMulti (πloc : Fin 1 → SingleMarkovPolicy)
    [h0 : ∀ k, IsMarkovKernel (πloc 0 k)] :
    decoupledPolicy πloc = (πloc 0).toMulti := by
  ext1 k; ext1 x
  have : ∀ i : Fin 1, IsMarkovKernel (πloc i k) := fun i ↦ by fin_cases i; exact h0 k
  have h0_id : (fun a : Fin 1 → ℝ≥0 ↦ fun _ : Fin 1 ↦ a 0) = id := by
    ext a j; fin_cases j; rfl
  have hfx : (fun _ : Fin 1 ↦ x 0) = x := by ext j; fin_cases j; rfl
  have h := decoupledPolicy_map_coord_pi πloc k x 0
  rwa [h0_id, Measure.map_id, hfx] at h

end Policies

/-! ### 3. Trajectory rollout kernel -/

section RolloutKernel

private lemma measurable_pair_snoc {N : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : (Fin N → α) × α ↦ @Fin.snoc N (fun _ ↦ α) p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst

/-- One-step action kernel at stage `N` given demand sequence `w` and action prefix `u`. -/
noncomputable def stepKernel {M : ℕ} (π : CausalPolicy M) (x₀ : Fin M → ℝ)
    (N : ℕ) : Kernel ((ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0)) (Fin M → ℝ≥0) :=
  (π N).comap (fun p ↦ (invState x₀ N p.2 p.1, p.2))
    ((measurable_invState_traj x₀).prodMk measurable_snd)

lemma stepKernel_def {M : ℕ} (π : CausalPolicy M) (x₀ : Fin M → ℝ) (N : ℕ) :
    stepKernel π x₀ N =
      (π N).comap (fun p ↦ (invState x₀ N p.2 p.1, p.2))
        ((measurable_invState_traj x₀).prodMk measurable_snd) := by rfl

@[simp, grind =]
lemma stepKernel_apply {M : ℕ} (π : CausalPolicy M) (x₀ : Fin M → ℝ) (N : ℕ)
    (p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0)) :
    stepKernel π x₀ N p = π N (invState x₀ N p.2 p.1, p.2) := by rfl

/-- `stepKernel` is a Markov kernel whenever `π N` is Markov. -/
instance stepKernel_isMarkov {M : ℕ} (π : CausalPolicy M) (x₀ : Fin M → ℝ)
    (N : ℕ) [IsMarkovKernel (π N)] : IsMarkovKernel (stepKernel π x₀ N) := by
  rw [stepKernel]; infer_instance

/-- Finite-horizon trajectory rollout kernel mapping demand sequence `w` to the conditional law
of order trajectories `Fin N → Fin M → ℝ≥0` under causal policy `π` starting from `x₀`. -/
noncomputable def rolloutKernel {M : ℕ} (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)]
    (x₀ : Fin M → ℝ) : (N : ℕ) → Kernel (ℕ → Fin M → ℝ≥0) (Fin N → Fin M → ℝ≥0)
  | 0 => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | N + 1 =>
    (rolloutKernel π x₀ N ⊗ₖ stepKernel π x₀ N).map
      (fun p ↦ @Fin.snoc N (fun _ ↦ (Fin M → ℝ≥0)) p.1 p.2)

@[simp, grind =]
lemma rolloutKernel_zero {M : ℕ} (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)]
    (x₀ : Fin M → ℝ) :
    rolloutKernel π x₀ 0 = Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const := by rfl

lemma rolloutKernel_succ {M : ℕ} (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)]
    (x₀ : Fin M → ℝ) (N : ℕ) :
    rolloutKernel π x₀ (N + 1) =
      (rolloutKernel π x₀ N ⊗ₖ stepKernel π x₀ N).map
        (fun p ↦ @Fin.snoc N (fun _ ↦ (Fin M → ℝ≥0)) p.1 p.2) := by rfl

/-- Congruence of `rolloutKernel` under equal causal policies. -/
lemma rolloutKernel_congr {M : ℕ} {π₁ π₂ : CausalPolicy M}
    [h₁ : ∀ k, IsMarkovKernel (π₁ k)] [h₂ : ∀ k, IsMarkovKernel (π₂ k)]
    (h : π₁ = π₂) (x₀ : Fin M → ℝ) (N : ℕ) :
    rolloutKernel π₁ x₀ N = rolloutKernel π₂ x₀ N := by
  subst h; cases Subsingleton.elim h₁ h₂; rfl

/-- Every finite-horizon rollout kernel is a Markov kernel. -/
instance rolloutKernel_isMarkov {M : ℕ} (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)]
    (x₀ : Fin M → ℝ) : (N : ℕ) → IsMarkovKernel (rolloutKernel π x₀ N)
  | 0 => by rw [rolloutKernel_zero]; exact Kernel.isMarkovKernel_deterministic measurable_const
  | N + 1 => by
    have ih := rolloutKernel_isMarkov π x₀ N
    rw [rolloutKernel_succ]; exact Kernel.IsMarkovKernel.map _ measurable_pair_snoc

/-- One-step disintegration of Lebesgue integrals against `rolloutKernel π x₀ (N + 1)`. -/
lemma lintegral_rolloutKernel_succ {M : ℕ} (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)]
    (x₀ : Fin M → ℝ) (N : ℕ) (w : ℕ → Fin M → ℝ≥0)
    {g : (Fin (N + 1) → Fin M → ℝ≥0) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v, g v ∂(rolloutKernel π x₀ (N + 1) w) =
      ∫⁻ u, ∫⁻ a, g (Fin.snoc u a) ∂(π N (invState x₀ N u w, u))
        ∂(rolloutKernel π x₀ N w) := by
  rw [rolloutKernel_succ, Kernel.lintegral_map _ measurable_pair_snoc _ hg]
  exact Kernel.lintegral_compProd _ _ _ (hg.comp measurable_pair_snoc)

/-- One-step disintegration of Bochner integrals against `rolloutKernel π x₀ (N + 1)`. -/
lemma rolloutKernel_snoc_integral {M : ℕ} (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)]
    (x₀ : Fin M → ℝ) (N : ℕ) (w : ℕ → Fin M → ℝ≥0)
    {g : (Fin (N + 1) → Fin M → ℝ≥0) → ℝ}
    (hg : Integrable g (rolloutKernel π x₀ (N + 1) w)) :
    ∫ v, g v ∂(rolloutKernel π x₀ (N + 1) w) =
      ∫ u, ∫ a, g (Fin.snoc u a) ∂(π N (invState x₀ N u w, u))
        ∂(rolloutKernel π x₀ N w) := by
  have hm : Measurable (fun p : (Fin N → Fin M → ℝ≥0) × (Fin M → ℝ≥0) ↦
      @Fin.snoc N (fun _ ↦ (Fin M → ℝ≥0)) p.1 p.2) := measurable_pair_snoc
  rw [rolloutKernel_succ, Kernel.map_apply _ hm] at hg ⊢
  have hcomp : Integrable (fun p ↦ g (@Fin.snoc N (fun _ ↦ (Fin M → ℝ≥0)) p.1 p.2))
      ((rolloutKernel π x₀ N ⊗ₖ stepKernel π x₀ N) w) :=
    (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hg
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable, integral_compProd hcomp]; rfl

/-- Marginalizing `rolloutKernel π x₀ (N + 1)` via `Fin.init` yields `rolloutKernel π x₀ N`. -/
lemma rolloutKernel_restrict_eq {M : ℕ} (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)]
    (x₀ : Fin M → ℝ) (N : ℕ) :
    (rolloutKernel π x₀ (N + 1)).map Fin.init = rolloutKernel π x₀ N := by
  have hinit : Measurable (@Fin.init N (fun _ ↦ (Fin M → ℝ≥0))) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  rw [rolloutKernel_succ, ← Kernel.map_comp_right _ measurable_pair_snoc hinit]
  have hfst : Fin.init ∘ (fun p : (Fin N → Fin M → ℝ≥0) × (Fin M → ℝ≥0) ↦
      @Fin.snoc N (fun _ ↦ (Fin M → ℝ≥0)) p.1 p.2) = Prod.fst := by
    ext p i; simp [Fin.init_def]
  rw [hfst, ← Kernel.fst_eq]; exact Kernel.fst_compProd _ _

/-- Pointwise marginalization of `rolloutKernel π x₀ (N + 1) w` along `Fin.init`. -/
lemma rolloutKernel_restrict_apply_eq {M : ℕ} (π : CausalPolicy M)
    [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (N : ℕ) (w : ℕ → Fin M → ℝ≥0) :
    (rolloutKernel π x₀ (N + 1) w).map Fin.init = rolloutKernel π x₀ N w := by
  have hinit : Measurable (@Fin.init N (fun _ ↦ (Fin M → ℝ≥0))) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  rw [← Kernel.map_apply _ hinit, rolloutKernel_restrict_eq]

/-- Deterministic order trajectory generated by causal feedback maps `f`. -/
def deterministicTrajectory {M : ℕ}
    (f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0))
    (x₀ : Fin M → ℝ) : (N : ℕ) → (ℕ → Fin M → ℝ≥0) → (Fin N → Fin M → ℝ≥0)
  | 0, _ => Fin.elim0
  | N + 1, w =>
    let u := deterministicTrajectory f x₀ N w
    Fin.snoc u (f N (invState x₀ N u w) u)

@[simp, grind =]
lemma deterministicTrajectory_zero {M : ℕ}
    (f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0))
    (x₀ : Fin M → ℝ) (w : ℕ → Fin M → ℝ≥0) :
    deterministicTrajectory f x₀ 0 w = Fin.elim0 := by rfl

@[simp, grind =]
lemma deterministicTrajectory_succ {M : ℕ}
    (f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0))
    (x₀ : Fin M → ℝ) (N : ℕ) (w : ℕ → Fin M → ℝ≥0) :
    deterministicTrajectory f x₀ (N + 1) w =
      Fin.snoc (deterministicTrajectory f x₀ N w)
        (f N (invState x₀ N (deterministicTrajectory f x₀ N w) w)
          (deterministicTrajectory f x₀ N w)) := by rfl

/-- Under a deterministic causal policy, `rolloutKernel` collapses to `Measure.dirac`. -/
lemma rolloutKernel_deterministic {M : ℕ}
    (f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0))
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (x₀ : Fin M → ℝ) :
    (N : ℕ) → (w : ℕ → Fin M → ℝ≥0) →
      rolloutKernel (deterministicCausalPolicy f hf) x₀ N w =
        Measure.dirac (deterministicTrajectory f x₀ N w)
  | 0, w => by simp [rolloutKernel_zero, Kernel.deterministic_apply]
  | N + 1, w => by
    have ih := rolloutKernel_deterministic f hf x₀ N w
    refine Measure.ext fun s hs ↦ ?_
    let ind : (Fin (N + 1) → Fin M → ℝ≥0) → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
    have hind : Measurable ind := measurable_one.indicator hs
    have hm_pair : Measurable (fun p : (Fin N → Fin M → ℝ≥0) × (Fin M → ℝ≥0) ↦
        ind (@Fin.snoc N (fun _ ↦ (Fin M → ℝ≥0)) p.1 p.2)) :=
      hind.comp measurable_pair_snoc
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    change ∫⁻ v, ind v ∂(rolloutKernel (deterministicCausalPolicy f hf) x₀ (N + 1) w) =
      ∫⁻ v, ind v ∂(Measure.dirac (deterministicTrajectory f x₀ (N + 1) w))
    rw [lintegral_rolloutKernel_succ _ _ _ _ hind, ih, lintegral_dirac' _ hind]
    have hstep : ∀ u : Fin N → Fin M → ℝ≥0,
        ∫⁻ a, ind (Fin.snoc u a) ∂(deterministicCausalPolicy f hf N
          (invState x₀ N u w, u)) = ind (Fin.snoc u (f N (invState x₀ N u w) u)) := fun u ↦ by
      rw [deterministicCausalPolicy_apply]
      exact lintegral_dirac' _ (hm_pair.comp measurable_prodMk_left)
    simp_rw [hstep]
    have hm_outer : Measurable fun u : Fin N → Fin M → ℝ≥0 ↦
        ind (Fin.snoc u (f N (invState x₀ N u w) u)) :=
      hm_pair.comp (measurable_id.prodMk ((hf N).comp
        (((measurable_invState_pair w).comp (measurable_const.prodMk measurable_id)).prodMk
          measurable_id)))
    rw [lintegral_dirac' _ hm_outer]; rfl

/-- Pushing forward the rollout kernel of a decoupled policy to coordinate `i` recovers the
single-location rollout kernel of `πloc i` along the projected demand path. -/
lemma rolloutKernel_decoupled_map {M : ℕ} (πloc : Fin M → SingleMarkovPolicy)
    [∀ i k, IsMarkovKernel (πloc i k)] (x₀ : Fin M → ℝ) (i : Fin M) :
    (N : ℕ) → (w : ℕ → Fin M → ℝ≥0) →
      (rolloutKernel (decoupledPolicy πloc).toCausal x₀ N w).map
          (fun u j (_ : Fin 1) ↦ u j i) =
        rolloutKernel (πloc i).toMulti.toCausal (fun _ ↦ x₀ i) N (fun t _ ↦ w t i)
  | 0, _ => by
    have hproj : Measurable (fun u : Fin 0 → Fin M → ℝ≥0 ↦ fun j (_ : Fin 1) ↦ u j i) :=
      measurable_pi_iff.mpr fun j ↦ j.elim0
    rw [rolloutKernel_zero, rolloutKernel_zero, Kernel.deterministic_apply,
      Kernel.deterministic_apply, Measure.map_dirac' hproj]
    congr 1; ext j; exact j.elim0
  | N + 1, w => by
    have ih := rolloutKernel_decoupled_map πloc x₀ i N w
    have hprojN : Measurable (fun u : Fin N → Fin M → ℝ≥0 ↦ fun j (_ : Fin 1) ↦ u j i) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun _ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply j)
    have hprojS :
        Measurable (fun u : Fin (N + 1) → Fin M → ℝ≥0 ↦ fun j (_ : Fin 1) ↦ u j i) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun _ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply j)
    have hprojA : Measurable (fun a : Fin M → ℝ≥0 ↦ fun (_ : Fin 1) ↦ a i) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply i
    refine Measure.ext fun s hs ↦ ?_
    let ind : (Fin (N + 1) → Fin 1 → ℝ≥0) → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
    have hind : Measurable ind := measurable_one.indicator hs
    have hm_pair : Measurable (fun p : (Fin N → Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0) ↦
        ind (@Fin.snoc N (fun _ ↦ (Fin 1 → ℝ≥0)) p.1 p.2)) :=
      hind.comp measurable_pair_snoc
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    change ∫⁻ v, ind v ∂((rolloutKernel (decoupledPolicy πloc).toCausal x₀ (N + 1) w).map _) =
      ∫⁻ v, ind v ∂(rolloutKernel (πloc i).toMulti.toCausal (fun _ ↦ x₀ i) (N + 1)
        (fun t _ ↦ w t i))
    rw [MeasureTheory.lintegral_map hind hprojS]
    have hgS : Measurable (fun v : Fin (N + 1) → Fin M → ℝ≥0 ↦ ind (fun j _ ↦ v j i)) :=
      hind.comp hprojS
    change ∫⁻ v, ind (fun j _ ↦ v j i) ∂(rolloutKernel _ x₀ (N + 1) w) = _
    rw [lintegral_rolloutKernel_succ _ _ _ _ hgS, lintegral_rolloutKernel_succ _ _ _ _ hind]
    have hstep : ∀ u : Fin N → Fin M → ℝ≥0,
        ∫⁻ a, ind (fun j _ ↦ (@Fin.snoc N (fun _ ↦ (Fin M → ℝ≥0)) u a) j i)
            ∂((decoupledPolicy πloc).toCausal N (invState x₀ N u w, u)) =
          ∫⁻ b, ind (Fin.snoc (fun j _ ↦ u j i) b)
            ∂((πloc i).toMulti.toCausal N
              (invState (fun _ ↦ x₀ i) N (fun j _ ↦ u j i) (fun t _ ↦ w t i),
                fun j _ ↦ u j i)) := fun u ↦ by
      have hinv : invState (fun _ ↦ x₀ i) N (fun j _ ↦ u j i) (fun t _ ↦ w t i) =
          fun _ : Fin 1 ↦ invState x₀ N u w i := by
        ext _; simp [invState]
      have hm_b : Measurable (fun b : Fin 1 → ℝ≥0 ↦ ind (Fin.snoc (fun j _ ↦ u j i) b)) :=
        hm_pair.comp measurable_prodMk_left
      rw [MarkovPolicy.toCausal_apply, MarkovPolicy.toCausal_apply]
      dsimp only
      rw [hinv, ← decoupledPolicy_map_coord_pi πloc N (invState x₀ N u w) i,
        MeasureTheory.lintegral_map hm_b hprojA]
      refine lintegral_congr fun a ↦ ?_
      have hsnoc : (fun j (_ : Fin 1) ↦ (@Fin.snoc N (fun _ ↦ (Fin M → ℝ≥0)) u a) j i) =
          Fin.snoc (fun j _ ↦ u j i) (fun _ ↦ a i) := by
        ext j _; refine Fin.lastCases ?_ ?_ j <;> simp
      rw [hsnoc]
    simp_rw [hstep]
    let κ : Kernel (Fin N → Fin 1 → ℝ≥0) (Fin 1 → ℝ≥0) :=
      ((πloc i).toMulti.toCausal N).comap
        (fun u' ↦ (invState (fun _ ↦ x₀ i) N u' (fun t _ ↦ w t i), u'))
        (((measurable_invState_pair (fun t _ ↦ w t i)).comp
          (measurable_const.prodMk measurable_id)).prodMk measurable_id)
    have hm_kern : Measurable fun u' : Fin N → Fin 1 → ℝ≥0 ↦
        ∫⁻ b, ind (Fin.snoc u' b) ∂(κ u') := hm_pair.lintegral_kernel_prod_right'
    have hκ_apply : ∀ u' : Fin N → Fin 1 → ℝ≥0,
        κ u' = (πloc i).toMulti.toCausal N
          (invState (fun _ ↦ x₀ i) N u' (fun t _ ↦ w t i), u') := fun _ ↦ rfl
    change ∫⁻ u, (fun u' ↦ ∫⁻ b, ind (Fin.snoc u' b) ∂(κ u')) (fun j _ ↦ u j i)
        ∂(rolloutKernel (decoupledPolicy πloc).toCausal x₀ N w) = _
    rw [← MeasureTheory.lintegral_map hm_kern hprojN, ih]
    exact lintegral_congr fun u' ↦ by simp_rw [hκ_apply]

end RolloutKernel

/-! ### 4. Inventory problems and regularity predicates -/

section InventoryProblems

/-- Pure-data specification of an `M`-location stochastic inventory problem. -/
@[ext]
structure InventoryProblem (M : ℕ) where
  /-- Joint ordering cost as a function of total order quantity. -/
  c : ℝ → ℝ
  /-- Holding/backorder cost at each location `i : Fin M`. -/
  r : Fin M → ℝ → ℝ
  /-- Probability law of the demand process `ℕ → Fin M → ℝ≥0`. -/
  demandLaw : Measure (ℕ → Fin M → ℝ≥0)

/-- Single-location projection of `P` onto location `i : Fin M`. -/
noncomputable def InventoryProblem.loc {M : ℕ} (P : InventoryProblem M) (i : Fin M) :
    InventoryProblem 1 where
  c := P.c
  r := fun _ ↦ P.r i
  demandLaw := P.demandLaw.map (fun w k _ ↦ w k i)

@[simp, grind =]
lemma InventoryProblem.loc_c {M : ℕ} (P : InventoryProblem M) (i : Fin M) :
    (P.loc i).c = P.c := by rfl

@[simp, grind =]
lemma InventoryProblem.loc_r {M : ℕ} (P : InventoryProblem M) (i : Fin M) :
    (P.loc i).r = fun _ ↦ P.r i := by rfl

@[simp, grind =]
lemma InventoryProblem.loc_demandLaw {M : ℕ} (P : InventoryProblem M) (i : Fin M) :
    (P.loc i).demandLaw = P.demandLaw.map (fun w k _ ↦ w k i) := by rfl

/-- Regularity predicate for ordering cost `c`: nonnegative on `[0, ∞)`, measurable,
bounded above on compact `[0, R]`, and lower semicontinuous on `[0, ∞)`. -/
def IsRegularOrderingCost (c : ℝ → ℝ) : Prop :=
  (∀ z ≥ 0, 0 ≤ c z) ∧ Measurable c ∧
    (∀ R ≥ 0, ∃ B, ∀ z ∈ Set.Icc 0 R, c z ≤ B) ∧ LowerSemicontinuousOn c (Set.Ici 0)

lemma isRegularOrderingCost_def (c : ℝ → ℝ) :
    IsRegularOrderingCost c =
      ((∀ z ≥ 0, 0 ≤ c z) ∧ Measurable c ∧
        (∀ R ≥ 0, ∃ B, ∀ z ∈ Set.Icc 0 R, c z ≤ B) ∧
        LowerSemicontinuousOn c (Set.Ici 0)) := by rfl

@[simp, grind =]
lemma isRegularOrderingCost_iff {c : ℝ → ℝ} :
    IsRegularOrderingCost c ↔
      (∀ z ≥ 0, 0 ≤ c z) ∧ Measurable c ∧
        (∀ R ≥ 0, ∃ B, ∀ z ∈ Set.Icc 0 R, c z ≤ B) ∧
        LowerSemicontinuousOn c (Set.Ici 0) := by rfl

/-- Fixed-plus-linear ordering cost `z ↦ K * 1_{z > 0} + m * z` (`K ≥ 0`, `m ≥ 0`) is
regular. -/
lemma isRegularOrderingCost_fixedPlusLinear {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) :
    IsRegularOrderingCost (fun z ↦ K * (if 0 < z then 1 else 0) + m * z) := by
  refine ⟨fun z hz ↦ by dsimp only; split_ifs <;> positivity, ?_, ?_, ?_⟩
  · exact (measurable_const.mul (measurable_const.ite
      (measurableSet_lt measurable_const measurable_id) measurable_const)).add
      (measurable_const.mul measurable_id)
  · intro R _; refine ⟨K + m * R, fun z hz ↦ ?_⟩
    dsimp only; split_ifs <;> linarith [mul_le_mul_of_nonneg_left hz.2 hm]
  · have h_eq : (fun z : ℝ ↦ K * (if 0 < z then (1 : ℝ) else 0)) =
        Set.indicator (Set.Ioi 0) (fun _ ↦ K) := by
      ext z; simp [Set.indicator_apply, Set.mem_Ioi]
    have h_lsc1 : LowerSemicontinuousOn (fun z : ℝ ↦ K * (if 0 < z then (1 : ℝ) else 0))
        (Set.Ici 0) := by
      rw [h_eq]; exact isOpen_Ioi.lowerSemicontinuousOn_indicator hK
    exact h_lsc1.add
      ((continuous_const.mul continuous_id).lowerSemicontinuous.lowerSemicontinuousOn _)

/-- Regularity predicate for holding/backorder cost `r`: nonnegative, convex on `ℝ`, and
coercive along `cocompact ℝ`. -/
def IsRegularHoldingCost (r : ℝ → ℝ) : Prop :=
  (∀ z, 0 ≤ r z) ∧ ConvexOn ℝ Set.univ r ∧ Filter.Tendsto r (Filter.cocompact ℝ) Filter.atTop

lemma isRegularHoldingCost_def (r : ℝ → ℝ) :
    IsRegularHoldingCost r =
      ((∀ z, 0 ≤ r z) ∧ ConvexOn ℝ Set.univ r ∧
        Filter.Tendsto r (Filter.cocompact ℝ) Filter.atTop) := by rfl

@[simp, grind =]
lemma isRegularHoldingCost_iff {r : ℝ → ℝ} :
    IsRegularHoldingCost r ↔
      (∀ z, 0 ≤ r z) ∧ ConvexOn ℝ Set.univ r ∧
        Filter.Tendsto r (Filter.cocompact ℝ) Filter.atTop := by rfl

/-- A regular holding cost is continuous on `ℝ`. -/
lemma IsRegularHoldingCost.continuous {r : ℝ → ℝ} (hr : IsRegularHoldingCost r) :
    Continuous r := continuousOn_univ.mp (hr.2.1.continuousOn isOpen_univ)

/-- A regular holding cost is measurable. -/
lemma IsRegularHoldingCost.measurable {r : ℝ → ℝ} (hr : IsRegularHoldingCost r) :
    Measurable r := hr.continuous.measurable

/-- A regular holding cost is bounded above on every compact interval `[a, b]`. -/
lemma IsRegularHoldingCost.bddAbove_Icc {r : ℝ → ℝ} (hr : IsRegularHoldingCost r)
    (a b : ℝ) : ∃ B, ∀ z ∈ Set.Icc a b, r z ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hr.continuous).bddAbove
  exact ⟨B, fun z hz ↦ hB ⟨z, hz, rfl⟩⟩

/-- Independent bounded demand across periods `k` and locations `i`. -/
def IsIndependentBoundedDemand {M : ℕ} (demandLaw : Measure (ℕ → Fin M → ℝ≥0)) : Prop :=
  IsProbabilityMeasure demandLaw ∧
    ProbabilityTheory.iIndepFun
      (fun (p : ℕ × Fin M) (w : ℕ → Fin M → ℝ≥0) ↦ w p.1 p.2) demandLaw ∧
    ∀ k i, ∃ B : ℝ, ∀ᵐ w ∂demandLaw, (w k i : ℝ) ≤ B

lemma isIndependentBoundedDemand_def {M : ℕ} (demandLaw : Measure (ℕ → Fin M → ℝ≥0)) :
    IsIndependentBoundedDemand demandLaw =
      (IsProbabilityMeasure demandLaw ∧
        ProbabilityTheory.iIndepFun
          (fun (p : ℕ × Fin M) (w : ℕ → Fin M → ℝ≥0) ↦ w p.1 p.2) demandLaw ∧
        ∀ k i, ∃ B : ℝ, ∀ᵐ w ∂demandLaw, (w k i : ℝ) ≤ B) := by rfl

@[simp, grind =]
lemma isIndependentBoundedDemand_iff {M : ℕ} {demandLaw : Measure (ℕ → Fin M → ℝ≥0)} :
    IsIndependentBoundedDemand demandLaw ↔
      IsProbabilityMeasure demandLaw ∧
        ProbabilityTheory.iIndepFun
          (fun (p : ℕ × Fin M) (w : ℕ → Fin M → ℝ≥0) ↦ w p.1 p.2) demandLaw ∧
        ∀ k i, ∃ B : ℝ, ∀ᵐ w ∂demandLaw, (w k i : ℝ) ≤ B := by rfl

/-- I.i.d. bounded demand across periods `k` at each location `i`. -/
def IsIIDBoundedDemand {M : ℕ} (demandLaw : Measure (ℕ → Fin M → ℝ≥0)) : Prop :=
  IsProbabilityMeasure demandLaw ∧
    ProbabilityTheory.iIndepFun
      (fun (p : ℕ × Fin M) (w : ℕ → Fin M → ℝ≥0) ↦ w p.1 p.2) demandLaw ∧
    (∀ k i, demandLaw.map (fun w ↦ w k i) = demandLaw.map (fun w ↦ w 0 i)) ∧
    ∃ B : ℝ, ∀ k i, ∀ᵐ w ∂demandLaw, (w k i : ℝ) ≤ B

lemma isIIDBoundedDemand_def {M : ℕ} (demandLaw : Measure (ℕ → Fin M → ℝ≥0)) :
    IsIIDBoundedDemand demandLaw =
      (IsProbabilityMeasure demandLaw ∧
        ProbabilityTheory.iIndepFun
          (fun (p : ℕ × Fin M) (w : ℕ → Fin M → ℝ≥0) ↦ w p.1 p.2) demandLaw ∧
        (∀ k i, demandLaw.map (fun w ↦ w k i) = demandLaw.map (fun w ↦ w 0 i)) ∧
        ∃ B : ℝ, ∀ k i, ∀ᵐ w ∂demandLaw, (w k i : ℝ) ≤ B) := by rfl

@[simp, grind =]
lemma isIIDBoundedDemand_iff {M : ℕ} {demandLaw : Measure (ℕ → Fin M → ℝ≥0)} :
    IsIIDBoundedDemand demandLaw ↔
      IsProbabilityMeasure demandLaw ∧
        ProbabilityTheory.iIndepFun
          (fun (p : ℕ × Fin M) (w : ℕ → Fin M → ℝ≥0) ↦ w p.1 p.2) demandLaw ∧
        (∀ k i, demandLaw.map (fun w ↦ w k i) = demandLaw.map (fun w ↦ w 0 i)) ∧
        ∃ B : ℝ, ∀ k i, ∀ᵐ w ∂demandLaw, (w k i : ℝ) ≤ B := by rfl

/-- `IsIIDBoundedDemand` implies `IsIndependentBoundedDemand`. -/
lemma IsIIDBoundedDemand.isIndependentBoundedDemand {M : ℕ}
    {demandLaw : Measure (ℕ → Fin M → ℝ≥0)} (h : IsIIDBoundedDemand demandLaw) :
    IsIndependentBoundedDemand demandLaw :=
  ⟨h.1, h.2.1, fun k i ↦ let ⟨B, hB⟩ := h.2.2.2; ⟨B, hB k i⟩⟩

/-- Identical marginal distribution across time `k` for `IsIIDBoundedDemand`. -/
lemma IsIIDBoundedDemand.identDistrib {M : ℕ}
    {demandLaw : Measure (ℕ → Fin M → ℝ≥0)} (h : IsIIDBoundedDemand demandLaw)
    (k : ℕ) (i : Fin M) :
    IdentDistrib (fun w ↦ w k i) (fun w ↦ w 0 i) demandLaw demandLaw :=
  ⟨((measurable_pi_apply i).comp (measurable_pi_apply k)).aemeasurable,
    ((measurable_pi_apply i).comp (measurable_pi_apply 0)).aemeasurable, h.2.2.1 k i⟩

/-- Demand boundedness up to horizon `N` without independence assumptions. -/
def IsBoundedDemandUpTo (N : ℕ) {M : ℕ} (demandLaw : Measure (ℕ → Fin M → ℝ≥0)) : Prop :=
  IsProbabilityMeasure demandLaw ∧
    ∃ B : ℝ, ∀ k < N, ∀ i : Fin M, ∀ᵐ w ∂demandLaw, (w k i : ℝ) ≤ B

lemma isBoundedDemandUpTo_def (N : ℕ) {M : ℕ} (demandLaw : Measure (ℕ → Fin M → ℝ≥0)) :
    IsBoundedDemandUpTo N demandLaw =
      (IsProbabilityMeasure demandLaw ∧
        ∃ B : ℝ, ∀ k < N, ∀ i : Fin M, ∀ᵐ w ∂demandLaw, (w k i : ℝ) ≤ B) := by rfl

@[simp, grind =]
lemma isBoundedDemandUpTo_iff (N : ℕ) {M : ℕ} {demandLaw : Measure (ℕ → Fin M → ℝ≥0)} :
    IsBoundedDemandUpTo N demandLaw ↔
      IsProbabilityMeasure demandLaw ∧
        ∃ B : ℝ, ∀ k < N, ∀ i : Fin M, ∀ᵐ w ∂demandLaw, (w k i : ℝ) ≤ B := by rfl

/-- Independent bounded demand satisfies `IsBoundedDemandUpTo N` for every `N`. -/
lemma IsIndependentBoundedDemand.isBoundedDemandUpTo {M : ℕ}
    {demandLaw : Measure (ℕ → Fin M → ℝ≥0)} (h : IsIndependentBoundedDemand demandLaw)
    (N : ℕ) : IsBoundedDemandUpTo N demandLaw := by
  refine ⟨h.1, ?_⟩
  choose B hB using h.2.2
  refine ⟨∑ k ∈ Finset.range N, ∑ i : Fin M, max 0 (B k i), fun k hk i ↦ ?_⟩
  filter_upwards [hB k i] with w hw
  have h1 : max 0 (B k i) ≤ ∑ i' : Fin M, max 0 (B k i') :=
    Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _) (Finset.mem_univ i)
  have h2 : (∑ i' : Fin M, max 0 (B k i')) ≤
      ∑ k' ∈ Finset.range N, ∑ i' : Fin M, max 0 (B k' i') :=
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
      (Finset.mem_range.mpr hk)
  exact hw.trans ((le_max_right 0 (B k i)).trans (h1.trans h2))

private lemma measurable_projW {M : ℕ} (i : Fin M) :
    Measurable (fun (w : ℕ → Fin M → ℝ≥0) (k : ℕ) (_ : Fin 1) ↦ w k i) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun _ ↦
    (measurable_pi_apply i).comp (measurable_pi_apply k)

private lemma ae_le_loc_of_ae_le {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    {k : ℕ} {B : ℝ} (hB : ∀ᵐ w ∂P.demandLaw, (w k i : ℝ) ≤ B) (j : Fin 1) :
    ∀ᵐ w' ∂(P.loc i).demandLaw, (w' k j : ℝ) ≤ B := by
  have hm := measurable_projW i
  have hms : MeasurableSet {w : ℕ → Fin 1 → ℝ≥0 | (w k j : ℝ) ≤ B} :=
    measurableSet_le (NNReal.continuous_coe.measurable.comp
      ((measurable_pi_apply j).comp (measurable_pi_apply k))) measurable_const
  rw [InventoryProblem.loc_demandLaw]
  exact (ae_map_iff hm.aemeasurable hms).mpr hB

/-- Boundedness up to `N` transfers to `(P.loc i).demandLaw`. -/
lemma isBoundedDemandUpTo_loc {M : ℕ} (P : InventoryProblem M) (i : Fin M) (N : ℕ)
    (h : IsBoundedDemandUpTo N P.demandLaw) : IsBoundedDemandUpTo N (P.loc i).demandLaw := by
  obtain ⟨B, hB⟩ := h.2
  exact ⟨(Measure.isProbabilityMeasure_map_iff (measurable_projW i).aemeasurable).mpr h.1,
    B, fun k hk j ↦ ae_le_loc_of_ae_le P i (hB k hk i) j⟩

/-- Independence and boundedness transfer to `(P.loc i).demandLaw`. -/
lemma isIndependentBoundedDemand_loc {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    (h : IsIndependentBoundedDemand P.demandLaw) :
    IsIndependentBoundedDemand (P.loc i).demandLaw := by
  have hm := measurable_projW i
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr h.1, ?_, ?_⟩
  · have hpre : ProbabilityTheory.iIndepFun
        (fun (p : ℕ × Fin 1) (w : ℕ → Fin M → ℝ≥0) ↦ w p.1 i) P.demandLaw := by
      let e : ℕ × Fin 1 ↪ ℕ × Fin M :=
        ⟨fun p ↦ (p.1, i), fun _ _ hpq ↦
          Prod.ext (Prod.mk.inj hpq).1 (Subsingleton.elim _ _)⟩
      exact h.2.1.precomp e.injective
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpre ⊢
    intro S s hs
    have hm_inter : MeasurableSet
        (⋂ p ∈ S, (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ w' p.1 p.2) ⁻¹' s p) :=
      MeasurableSet.biInter S.countable_toSet fun p hp ↦
        (hs p hp).preimage ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
    rw [InventoryProblem.loc_demandLaw, Measure.map_apply hm hm_inter]
    have hpre_eq : (fun (w : ℕ → Fin M → ℝ≥0) k (_ : Fin 1) ↦ w k i) ⁻¹'
        (⋂ p ∈ S, (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ w' p.1 p.2) ⁻¹' s p) =
        ⋂ p ∈ S, (fun w : ℕ → Fin M → ℝ≥0 ↦ w p.1 i) ⁻¹' s p := by ext w; simp
    rw [hpre_eq, hpre S hs]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Measure.map_apply hm
      ((hs p hp).preimage ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)))]
    rfl
  · intro k j; obtain ⟨B, hB⟩ := h.2.2 k i; exact ⟨B, ae_le_loc_of_ae_le P i hB j⟩

/-- I.i.d. boundedness transfers to `(P.loc i).demandLaw`. -/
lemma isIIDBoundedDemand_loc {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    (h : IsIIDBoundedDemand P.demandLaw) : IsIIDBoundedDemand (P.loc i).demandLaw := by
  have hind := isIndependentBoundedDemand_loc P i h.isIndependentBoundedDemand
  have hm := measurable_projW i
  refine ⟨hind.1, hind.2.1, ?_, ?_⟩
  · intro k j
    have hmk : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ w' k j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply k)
    have hm0 : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ w' 0 j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply 0)
    rw [InventoryProblem.loc_demandLaw, Measure.map_map hmk hm, Measure.map_map hm0 hm]
    exact h.2.2.1 k i
  · obtain ⟨B, hB⟩ := h.2.2.2; exact ⟨B, fun k j ↦ ae_le_loc_of_ae_le P i (hB k i) j⟩

end InventoryProblems

end Optimization.InventoryControl
