module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.MarkovChain.MarkovProperty

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Directed Polymers in Random Environments: Environment Law, Partition Functions, and Free Energy

Foundational framework for discrete-time directed polymers in i.i.d. random environments over a
countable discrete state space `V` with Markov kernel `κ`: environment product law and shifts,
log-MGF `λ(β)` and second-moment exponent `λ(2β) - 2λ(β)`, partition functions, quenched free
energy, disorder regimes, annealed moments, starting-point invariance, and high-`β` disorder.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Environment space, shifts, and logarithmic moment generating function -/

section Environment

/-- Space of space-time real-valued random environments `ω : ℕ → V → ℝ`. -/
abbrev PolymerEnv (V : Type*) := ℕ → V → ℝ
/-- Doubly-infinite i.i.d. product probability measure on `PolymerEnv V` with marginal `ν`. -/
noncomputable def polymerEnvMeasure (V : Type*) (ν : Measure ℝ) :
    Measure (PolymerEnv V) := Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))
/-- Definitional expansion of `polymerEnvMeasure`. -/
theorem polymerEnvMeasure_def (V : Type*) (ν : Measure ℝ) :
    polymerEnvMeasure V ν = Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)) :=
  by rfl
/-- `polymerEnvMeasure V ν` is a probability measure. -/
instance instIsProbabilityMeasurePolymerEnvMeasure (V : Type*) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (polymerEnvMeasure V ν) := by
  rw [polymerEnvMeasure_def]; infer_instance

/-- Temporal shift of a space-time environment: `(shiftEnvTime k ω) i x = ω (i + k) x`. -/
def shiftEnvTime {V : Type*} (k : ℕ) (ω : PolymerEnv V) : PolymerEnv V := fun i x ↦ ω (i + k) x
/-- Definitional expansion of `shiftEnvTime`. -/
theorem shiftEnvTime_def {V : Type*} (k : ℕ) (ω : PolymerEnv V) :
    shiftEnvTime k ω = fun i x ↦ ω (i + k) x := by rfl
/-- Pointwise evaluation of `shiftEnvTime`. -/
@[simp, grind =] theorem shiftEnvTime_apply {V : Type*} (k : ℕ) (ω : PolymerEnv V) (i : ℕ)
    (x : V) : shiftEnvTime k ω i x = ω (i + k) x := by rfl
/-- Temporal shift by `0` is the identity. -/
@[simp, grind =] theorem shiftEnvTime_zero {V : Type*} (ω : PolymerEnv V) :
    shiftEnvTime 0 ω = ω := by ext i x; simp
/-- Composition of temporal shifts adds the shift amounts. -/
@[simp, grind =] theorem shiftEnvTime_shiftEnvTime {V : Type*} (k m : ℕ) (ω : PolymerEnv V) :
    shiftEnvTime k (shiftEnvTime m ω) = shiftEnvTime (k + m) ω := by ext i x; simp [Nat.add_assoc]
/-- `shiftEnvTime k` is measurable on `PolymerEnv V`. -/
theorem measurable_shiftEnvTime {V : Type*} (k : ℕ) : Measurable (shiftEnvTime (V := V) k) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i + k)

/-- Spatial shift of a space-time environment by `z : V`. -/
def shiftEnvSpace {V : Type*} [Add V] (z : V) (ω : PolymerEnv V) : PolymerEnv V :=
  fun i x ↦ ω i (x + z)
/-- Definitional expansion of `shiftEnvSpace`. -/
theorem shiftEnvSpace_def {V : Type*} [Add V] (z : V) (ω : PolymerEnv V) :
    shiftEnvSpace z ω = fun i x ↦ ω i (x + z) := by rfl
/-- Pointwise evaluation of `shiftEnvSpace`. -/
@[simp, grind =] theorem shiftEnvSpace_apply {V : Type*} [Add V] (z : V) (ω : PolymerEnv V)
    (i : ℕ) (x : V) : shiftEnvSpace z ω i x = ω i (x + z) := by rfl
/-- `shiftEnvSpace z` is measurable on `PolymerEnv V`. -/
theorem measurable_shiftEnvSpace {V : Type*} [Add V] (z : V) :
    Measurable (shiftEnvSpace (V := V) z) :=
  Measurable.of_eval fun i ↦
    (Measurable.of_eval fun x ↦ measurable_pi_apply (x + z)).comp (measurable_pi_apply i)

section EnvMeasureProps
variable (V : Type*) (ν : Measure ℝ) [IsProbabilityMeasure ν]
/-- `shiftEnvTime k` preserves `polymerEnvMeasure V ν`. -/
theorem measurePreserving_shiftEnvTime (k : ℕ) :
    MeasurePreserving (shiftEnvTime (V := V) k) (polymerEnvMeasure V ν) (polymerEnvMeasure V ν) :=
  ⟨measurable_shiftEnvTime k, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)) (add_left_injective k)⟩
/-- Restrictions of `PolymerEnv V` to disjoint time sets are independent. -/
theorem indepFun_domRestrict_polymerEnvMeasure {S T : Set ℕ} (hST : Disjoint S T) :
    IndepFun (fun ω : PolymerEnv V ↦ S.domRestrict ω) (fun ω : PolymerEnv V ↦ T.domRestrict ω)
      (polymerEnvMeasure V ν) := TauCeti.Probability.indepFun_domRestrict_infinitePi _ hST
/-- Time slices strictly before `k` are independent of `shiftEnvTime k`. -/
theorem indepFun_restrict_Iio_shiftEnvTime (k : ℕ) :
    IndepFun (fun ω : PolymerEnv V ↦ (Set.Iio k).domRestrict ω) (shiftEnvTime (V := V) k)
      (polymerEnvMeasure V ν) :=
  (indepFun_domRestrict_polymerEnvMeasure V ν (S := Set.Iio k) (T := Set.Ici k)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1))).comp measurable_id
    (Measurable.of_eval (f := fun (y : ↥(Set.Ici k) → V → ℝ) (i : ℕ) ↦
      y ⟨i + k, Nat.le_add_left k i⟩) fun _ ↦ measurable_pi_apply _)
/-- Time slices `1, …, k` are independent of `i ↦ shiftEnvTime k ω (i + 1)`. -/
theorem indepFun_restrict_Icc_shiftEnvTime_succ (k : ℕ) :
    IndepFun (fun ω : PolymerEnv V ↦ (Set.Icc 1 k).domRestrict ω)
      (fun ω : PolymerEnv V ↦ fun i : ℕ ↦ shiftEnvTime k ω (i + 1)) (polymerEnvMeasure V ν) :=
  (indepFun_domRestrict_polymerEnvMeasure V ν (S := Set.Icc 1 k) (T := Set.Ioi k)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)).comp measurable_id
    (Measurable.of_eval (f := fun (y : ↥(Set.Ioi k) → V → ℝ) (i : ℕ) ↦
      y ⟨i + 1 + k, Set.mem_Ioi.mpr (by omega)⟩) fun _ ↦ measurable_pi_apply _)
/-- When `V` is an additive group, `shiftEnvSpace z` preserves `polymerEnvMeasure V ν`. -/
theorem measurePreserving_shiftEnvSpace [AddGroup V] (z : V) :
    MeasurePreserving (shiftEnvSpace (V := V) z) (polymerEnvMeasure V ν) (polymerEnvMeasure V ν) :=
  ⟨measurable_shiftEnvSpace z, by
    rw [polymerEnvMeasure_def]
    change (Measure.infinitePi _).map (fun ω i ↦ (fun s : V → ℝ ↦ fun x ↦ s (x + z)) (ω i)) = _
    rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))
      (fun _ ↦ Measurable.of_eval fun x ↦ measurable_pi_apply (x + z))]
    exact congrArg Measure.infinitePi (funext fun _ ↦
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : V ↦ ν) (add_left_injective z))⟩
/-- Marginal distribution of a single time slice `ω ↦ ω i` under `polymerEnvMeasure V ν`. -/
@[simp] theorem map_eval_time_polymerEnvMeasure (i : ℕ) :
    (polymerEnvMeasure V ν).map (fun ω : PolymerEnv V ↦ ω i) =
      Measure.infinitePi (fun _ : V ↦ ν) := Measure.infinitePi_map_eval _ i
/-- Marginal distribution of a single coordinate `ω ↦ ω i x` under `polymerEnvMeasure V ν`. -/
@[simp] theorem map_eval_polymerEnvMeasure (i : ℕ) (x : V) :
    (polymerEnvMeasure V ν).map (fun ω : PolymerEnv V ↦ ω i x) = ν := by
  change (polymerEnvMeasure V ν).map ((fun s : V → ℝ ↦ s x) ∘ (fun ω : PolymerEnv V ↦ ω i)) = ν
  rw [← Measure.map_map (measurable_pi_apply x) (measurable_pi_apply i),
    map_eval_time_polymerEnvMeasure, Measure.infinitePi_map_eval]
end EnvMeasureProps

/-- Logarithmic moment generating function `λ(β) = log ∫ exp (β * r) ∂ν`. -/
noncomputable def envLogMGF (ν : Measure ℝ) (β : ℝ) : ℝ := Real.log (∫ r, Real.exp (β * r) ∂ν)
/-- Definitional expansion of `envLogMGF`. -/
theorem envLogMGF_def (ν : Measure ℝ) (β : ℝ) :
    envLogMGF ν β = Real.log (∫ r, Real.exp (β * r) ∂ν) := by rfl
/-- `envLogMGF ν β` coincides with Mathlib's `cgf id ν β`. -/
theorem envLogMGF_eq_cgf (ν : Measure ℝ) (β : ℝ) : envLogMGF ν β = cgf id ν β := by rfl
/-- For a probability measure `ν`, `envLogMGF ν 0 = 0`. -/
@[simp, grind =] theorem envLogMGF_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    envLogMGF ν 0 = 0 := by simp [envLogMGF_def]
/-- Second-moment exponent `λ(2β) - 2λ(β)` of `ν`. -/
noncomputable def envSecondMomentExp (ν : Measure ℝ) (β : ℝ) : ℝ :=
  envLogMGF ν (2 * β) - 2 * envLogMGF ν β
/-- Definitional expansion of `envSecondMomentExp`. -/
theorem envSecondMomentExp_def (ν : Measure ℝ) (β : ℝ) :
    envSecondMomentExp ν β = envLogMGF ν (2 * β) - 2 * envLogMGF ν β := by rfl
/-- For a probability measure `ν`, `envSecondMomentExp ν 0 = 0`. -/
@[simp, grind =] theorem envSecondMomentExp_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    envSecondMomentExp ν 0 = 0 := by simp [envSecondMomentExp_def]
/-- Predicate stating that `ν` has finite exponential moments on `[-a, ∞)` for some `a > 0`. -/
def HasRightExpMoments (ν : Measure ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, -a ≤ β → Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν
/-- Definitional characterization of `HasRightExpMoments`. -/
theorem hasRightExpMoments_iff (ν : Measure ℝ) :
    HasRightExpMoments ν ↔
      ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, -a ≤ β → Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν := by
  rfl
/-- Predicate stating that `ν` has finite exponential moments of all real orders. -/
def HasAllExpMoments (ν : Measure ℝ) : Prop := ∀ β : ℝ, Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν
/-- Definitional characterization of `HasAllExpMoments`. -/
theorem hasAllExpMoments_iff (ν : Measure ℝ) :
    HasAllExpMoments ν ↔ ∀ β : ℝ, Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν := Iff.rfl
/-- Finite exponential moments of all real orders imply `HasRightExpMoments ν`. -/
theorem HasAllExpMoments.hasRightExpMoments {ν : Measure ℝ} (hν : HasAllExpMoments ν) :
    HasRightExpMoments ν := ⟨1, zero_lt_one, fun β _ ↦ hν β⟩
/-- Under `HasRightExpMoments ν`, `exp (β * r)` is `ν`-integrable for every `β ≥ 0`. -/
theorem HasRightExpMoments.integrable_exp_of_nonneg {ν : Measure ℝ} (hν : HasRightExpMoments ν)
    {β : ℝ} (hβ : 0 ≤ β) : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν :=
  let ⟨a, ha, h⟩ := hν; h β (by linarith)
/-- Under `HasRightExpMoments ν`, every `β ≥ 0` lies in `interior (integrableExpSet id ν)`. -/
theorem HasRightExpMoments.mem_interior_integrableExpSet {ν : Measure ℝ}
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) :
    β ∈ interior (integrableExpSet (id : ℝ → ℝ) ν) := by
  obtain ⟨a, ha, h⟩ := hν
  refine mem_interior.mpr ⟨Set.Ioi (-a), fun t ht ↦ h t (le_of_lt ht), isOpen_Ioi, ?_⟩
  exact Set.mem_Ioi.mpr (by linarith)
/-- Predicate stating that `ν` is unbounded above: `ν (M, ∞) ≠ 0` for every `M : ℝ`. -/
def IsUnboundedAbove (ν : Measure ℝ) : Prop := ∀ M : ℝ, ν (Set.Ioi M) ≠ 0
/-- Definitional characterization of `IsUnboundedAbove`. -/
theorem isUnboundedAbove_iff (ν : Measure ℝ) :
    IsUnboundedAbove ν ↔ ∀ M : ℝ, ν (Set.Ioi M) ≠ 0 := Iff.rfl

section ExpMoments
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
/-- Under `HasRightExpMoments ν` and `0 ≤ β`, `0 < ∫ r, exp (β * r) ∂ν`. -/
theorem integral_exp_mul_pos_of_nonneg (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) :
    0 < ∫ r, Real.exp (β * r) ∂ν := mgf_pos (X := id) (hν.integrable_exp_of_nonneg hβ)
/-- Under `HasAllExpMoments ν`, `0 < ∫ r, exp (β * r) ∂ν`. -/
theorem integral_exp_mul_pos (hν : HasAllExpMoments ν) (β : ℝ) :
    0 < ∫ r, Real.exp (β * r) ∂ν := mgf_pos (X := id) (hν β)
/-- Under `HasRightExpMoments ν` and `0 ≤ β`, `exp (envLogMGF ν β) = ∫ r, exp (β * r) ∂ν`. -/
theorem exp_envLogMGF_of_nonneg (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (envLogMGF ν β) = ∫ r, Real.exp (β * r) ∂ν :=
  Real.exp_log (integral_exp_mul_pos_of_nonneg hν hβ)
/-- Under `HasAllExpMoments ν`, `exp (envLogMGF ν β) = ∫ r, exp (β * r) ∂ν`. -/
theorem exp_envLogMGF (hν : HasAllExpMoments ν) (β : ℝ) :
    Real.exp (envLogMGF ν β) = ∫ r, Real.exp (β * r) ∂ν := Real.exp_log (integral_exp_mul_pos hν β)
omit [IsProbabilityMeasure ν] in
private lemma interior_integrableExpSet_id (hν : HasAllExpMoments ν) :
    interior (integrableExpSet (id : ℝ → ℝ) ν) = Set.univ := by
  rw [show integrableExpSet (id : ℝ → ℝ) ν = Set.univ from by ext β; simp [integrableExpSet, hν β],
    interior_univ]
/-- Under `HasRightExpMoments ν`, `id : ℝ → ℝ` is `ν`-integrable. -/
theorem integrable_id_of_hasRightExpMoments (hν : HasRightExpMoments ν) :
    Integrable (fun r : ℝ ↦ r) ν :=
  (memLp_of_mem_interior_integrableExpSet (hν.mem_interior_integrableExpSet le_rfl) 1).integrable
    le_rfl
/-- Under `HasAllExpMoments ν`, `id : ℝ → ℝ` is `ν`-integrable. -/
theorem integrable_id_of_hasAllExpMoments (hν : HasAllExpMoments ν) :
    Integrable (fun r : ℝ ↦ r) ν :=
  integrable_id_of_hasRightExpMoments hν.hasRightExpMoments
omit [IsProbabilityMeasure ν] in
/-- Under `HasRightExpMoments ν`, `envLogMGF ν` is continuous on `[0, ∞)`. -/
theorem continuousOn_envLogMGF_Ici (hν : HasRightExpMoments ν) :
    ContinuousOn (envLogMGF ν) (Set.Ici 0) := fun β hβ ↦ by
  change ContinuousWithinAt (cgf (id : ℝ → ℝ) ν) (Set.Ici 0) β
  exact (analyticAt_cgf (hν.mem_interior_integrableExpSet hβ)).continuousAt.continuousWithinAt
/-- Under `HasAllExpMoments ν`, `envLogMGF ν` is continuous on `ℝ`. -/
theorem continuous_envLogMGF (hν : HasAllExpMoments ν) : Continuous (envLogMGF ν) :=
  (continuous_mgf (X := id) hν).log fun β ↦ (integral_exp_mul_pos hν β).ne'
omit [IsProbabilityMeasure ν] in
/-- Under `HasRightExpMoments ν`, `envSecondMomentExp ν` is continuous on `[0, ∞)`. -/
theorem continuousOn_envSecondMomentExp_Ici (hν : HasRightExpMoments ν) :
    ContinuousOn (envSecondMomentExp ν) (Set.Ici 0) :=
  ((continuousOn_envLogMGF_Ici hν).comp (continuous_const.mul continuous_id).continuousOn
    fun _ hβ ↦ mul_nonneg zero_le_two hβ).sub
    (continuousOn_const.mul (continuousOn_envLogMGF_Ici hν))
/-- Under `HasAllExpMoments ν`, `envSecondMomentExp ν` is continuous on `ℝ`. -/
theorem continuous_envSecondMomentExp (hν : HasAllExpMoments ν) :
    Continuous (envSecondMomentExp ν) :=
  ((continuous_envLogMGF hν).comp (continuous_const.mul continuous_id)).sub
    (continuous_const.mul (continuous_envLogMGF hν))

/-- Under `HasRightExpMoments ν`, `envLogMGF ν` is convex on `[0, ∞)`. -/
theorem convexOn_envLogMGF_Ici (hν : HasRightExpMoments ν) :
    ConvexOn ℝ (Set.Ici 0) (envLogMGF ν) := by
  change ConvexOn ℝ (Set.Ici 0) (cgf (id : ℝ → ℝ) ν)
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), AnalyticAt ℝ (cgf (id : ℝ → ℝ) ν) x := fun x hx ↦
    analyticAt_cgf (hν.mem_interior_integrableExpSet hx)
  refine convexOn_of_deriv2_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).deriv.differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hx0 : 0 ≤ x := interior_subset hx
  rw [← iteratedDeriv_eq_iterate,
    iteratedDeriv_two_cgf_eq_integral (hν.mem_interior_integrableExpSet hx0)]
  exact div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    (mgf_pos (X := id) (hν.integrable_exp_of_nonneg hx0)).le

/-- Under `HasAllExpMoments ν`, `envLogMGF ν` is convex on `ℝ`. -/
theorem convexOn_envLogMGF (hν : HasAllExpMoments ν) : ConvexOn ℝ Set.univ (envLogMGF ν) := by
  change ConvexOn ℝ Set.univ (cgf (id : ℝ → ℝ) ν); have hint := interior_integrableExpSet_id hν
  have hd : Differentiable ℝ (cgf (id : ℝ → ℝ) ν) := fun x ↦
    (analyticAt_cgf (hint.symm ▸ Set.mem_univ x)).differentiableAt
  refine convexOn_of_deriv2_nonneg convex_univ hd.continuous.continuousOn hd.differentiableOn
    (fun x _ ↦ (analyticAt_cgf
      (hint.symm ▸ Set.mem_univ x)).deriv.differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_two_cgf_eq_integral (hint.symm ▸ Set.mem_univ x)]
  exact div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    (mgf_pos (X := id) (hν x)).le

/-- Under `HasRightExpMoments ν`, `0 ≤ envSecondMomentExp ν β` for every `β ≥ 0`. -/
theorem envSecondMomentExp_nonneg_of_nonneg (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ envSecondMomentExp ν β := by
  have h := (convexOn_envLogMGF_Ici hν).2 (show 0 ≤ 2 * β by linarith) (le_rfl : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (2 * β) + (1 / 2 : ℝ) • (0 : ℝ) = β by simp, smul_eq_mul, smul_eq_mul,
    envLogMGF_zero] at h; rw [envSecondMomentExp_def]; linarith

/-- Under `HasAllExpMoments ν`, `0 ≤ envSecondMomentExp ν β` for every `β : ℝ`. -/
theorem envSecondMomentExp_nonneg (hν : HasAllExpMoments ν) (β : ℝ) :
    0 ≤ envSecondMomentExp ν β := by
  have h := (convexOn_envLogMGF hν).2 (Set.mem_univ (2 * β)) (Set.mem_univ (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (2 * β) + (1 / 2 : ℝ) • (0 : ℝ) = β by simp, smul_eq_mul, smul_eq_mul,
    envLogMGF_zero] at h; rw [envSecondMomentExp_def]; linarith

/-- Under `HasRightExpMoments ν`, `envSecondMomentExp ν` is monotone on `[0, ∞)`. -/
theorem monotoneOn_envSecondMomentExp_of_right (hν : HasRightExpMoments ν) :
    MonotoneOn (envSecondMomentExp ν) (Set.Ici 0) := by
  intro a ha b hb hab; rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  have ha0 : 0 ≤ a := ha; have hb0 : 0 ≤ b := hb; have hc := convexOn_envLogMGF_Ici hν
  have h1 := hc.secant_mono ha hb (show 0 ≤ 2 * b by linarith)
    (ne_of_gt hlt) (ne_of_gt (by linarith)) (by linarith)
  have h2 := hc.secant_mono (show 0 ≤ 2 * b by linarith) ha (show 0 ≤ 2 * a by linarith)
    (ne_of_lt (by linarith)) (ne_of_lt (by linarith)) (by linarith)
  have hf : ∀ u v : ℝ, (envLogMGF ν u - envLogMGF ν v) / (u - v) =
      (envLogMGF ν v - envLogMGF ν u) / (v - u) :=
    fun _ _ ↦ by rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hf a (2 * b), hf (2 * a) (2 * b)] at h2
  have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 2 * (b - a) by linarith)
  rw [show 2 * (b - a) * ((envLogMGF ν b - envLogMGF ν a) / (b - a)) =
      2 * (envLogMGF ν b - envLogMGF ν a) by field_simp [(sub_pos.mpr hlt).ne'],
    show 2 * (b - a) * ((envLogMGF ν (2 * b) - envLogMGF ν (2 * a)) / (2 * b - 2 * a)) =
      envLogMGF ν (2 * b) - envLogMGF ν (2 * a) by
      field_simp [show 2 * b - 2 * a ≠ 0 by linarith]] at hmul
  rw [envSecondMomentExp_def, envSecondMomentExp_def]; linarith

/-- Under `HasAllExpMoments ν`, `envSecondMomentExp ν` is monotone on `[0, ∞)`. -/
theorem monotoneOn_envSecondMomentExp (hν : HasAllExpMoments ν) :
    MonotoneOn (envSecondMomentExp ν) (Set.Ici 0) :=
  monotoneOn_envSecondMomentExp_of_right hν.hasRightExpMoments

/-- If `ν` has right exponential moments and is unbounded above, then
`envSecondMomentExp ν β → +∞` as `β → +∞`. -/
theorem tendsto_envSecondMomentExp_atTop_of_right (hν : HasRightExpMoments ν)
    (hunb : IsUnboundedAbove ν) :
    Tendsto (envSecondMomentExp ν) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro K
  have h_enn : Tendsto (fun n : ℕ ↦ ν (Set.Ioi (n : ℝ))) atTop (𝓝 0) := by
    have hi : (⋂ n : ℕ, Set.Ioi (n : ℝ)) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦
      let ⟨n, hn⟩ := exists_nat_ge r; not_lt_of_ge hn (Set.mem_iInter.mp hr n)
    simpa [Function.comp_def, hi] using tendsto_measure_iInter_atTop (μ := ν)
      (fun n : ℕ ↦ (measurableSet_Ioi (a := (n : ℝ))).nullMeasurableSet)
      (fun _ _ hmn _ hr ↦ lt_of_le_of_lt (Nat.cast_le.mpr hmn) hr) ⟨0, measure_ne_top ν _⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (show Tendsto (fun n : ℕ ↦ ν.real (Set.Ioi (n : ℝ)))
      atTop (𝓝 0) by simpa [Function.comp_def, measureReal_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_enn))
    _ (by positivity : 0 < (4 * Real.exp K)⁻¹)
  let M : ℝ := (N : ℝ)
  have hS_lt : ν.real (Set.Ioi M) < (4 * Real.exp K)⁻¹ := by
    simpa [M, Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN N le_rfl
  have hS_pos : 0 < ν.real (Set.Ioi M) := ENNReal.toReal_pos (hunb M) (measure_ne_top ν _)
  have hS1_pos : 0 < ν.real (Set.Ioi (M + 1)) :=
    ENNReal.toReal_pos (hunb (M + 1)) (measure_ne_top ν _)
  refine ⟨max 1 (Real.log (1 / ν.real (Set.Ioi (M + 1)))), fun β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hβ)
  have hνβ := hν.integrable_exp_of_nonneg hβ_pos.le
  have hν2β := hν.integrable_exp_of_nonneg (show 0 ≤ 2 * β by linarith)
  have h_low : ∫ r in Set.Iic M, Real.exp (β * r) ∂ν ≤ Real.exp (β * M) :=
    ((setIntegral_mono_on hνβ.integrableOn
      (integrableOn_const (C := Real.exp (β * M)) (hs := measure_ne_top ν _)) measurableSet_Iic
      fun _ hr ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hβ_pos.le)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])).trans (mul_le_of_le_one_left (Real.exp_nonneg _)
        ((measureReal_mono (Set.subset_univ _) (measure_ne_top ν _)).trans_eq probReal_univ))
  have h_high : Real.exp (β * M) ≤ ∫ r in Set.Ioi M, Real.exp (β * r) ∂ν := by
    have hexp : 1 ≤ ν.real (Set.Ioi (M + 1)) * Real.exp β := by
      have := Real.exp_le_exp.mpr ((le_max_right _ _).trans hβ)
      rwa [Real.exp_log (div_pos one_pos hS1_pos), div_le_iff₀ hS1_pos, mul_comm] at this
    refine (le_trans ?_ (setIntegral_mono_on (s := Set.Ioi (M + 1))
        (integrableOn_const (C := Real.exp (β * (M + 1))) (hs := measure_ne_top _ _))
        hνβ.integrableOn measurableSet_Ioi fun _ hr ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le hβ_pos.le))).trans
      (setIntegral_mono_set hνβ.integrableOn (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        (Set.Ioi_subset_Ioi (by linarith)).eventuallySubset)
    rw [setIntegral_const, smul_eq_mul, show β * (M + 1) = β + β * M by ring, Real.exp_add,
      ← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (β * M))
  have h_cs : (∫ r in Set.Ioi M, Real.exp (β * r) ∂ν) ^ 2 ≤
      ν.real (Set.Ioi M) * ∫ r, Real.exp (2 * β * r) ∂ν := by
    let I₁ := ∫ r in Set.Ioi M, Real.exp (β * r) ∂ν; let m := ν.real (Set.Ioi M); let t := I₁ / m
    have hq := (setIntegral_mono_on (s := Set.Ioi M)
        ((hνβ.integrableOn.const_mul (2 * t)).sub
          (integrableOn_const (C := t ^ 2) (hs := measure_ne_top ν (Set.Ioi M))))
        hν2β.integrableOn measurableSet_Ioi fun r _ ↦ by
          simp only [Pi.sub_apply]
          have : Real.exp (β * r) ^ 2 = Real.exp (2 * β * r) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          nlinarith [sq_nonneg (Real.exp (β * r) - t)]).trans
      (setIntegral_le_integral hν2β (Eventually.of_forall fun _ ↦ Real.exp_nonneg _))
    simp only [Pi.sub_apply] at hq
    rw [integral_sub (hνβ.integrableOn.const_mul _)
      (integrableOn_const (hs := measure_ne_top _ _)),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hq
    have hmul := mul_le_mul_of_nonneg_left hq hS_pos.le
    have hsimp : m * (2 * t * I₁ - m * t ^ 2) = I₁ ^ 2 := by
      dsimp [t]; have hm : m ≠ 0 := hS_pos.ne'; field_simp [hm]; ring
    linarith [hsimp]
  have h_split : ∫ r, Real.exp (β * r) ∂ν =
      (∫ r in Set.Iic M, Real.exp (β * r) ∂ν) + (∫ r in Set.Ioi M, Real.exp (β * r) ∂ν) := by
    rw [← Set.compl_Iic]; exact (integral_add_compl measurableSet_Iic hνβ).symm
  have h_pos1 := integral_exp_mul_pos_of_nonneg hν hβ_pos.le
  have h2_le : 4 * Real.exp K * ν.real (Set.Ioi M) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hS_lt.le (show 0 ≤ 4 * Real.exp K by positivity)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  refine Real.exp_le_exp.mp ?_
  rw [envSecondMomentExp_def, Real.exp_sub, exp_envLogMGF_of_nonneg hν (show 0 ≤ 2 * β by linarith),
    show 2 * envLogMGF ν β = (2 : ℕ) * envLogMGF ν β by norm_num, Real.exp_nat_mul,
    exp_envLogMGF_of_nonneg hν hβ_pos.le, le_div_iff₀ (sq_pos_of_pos h_pos1)]
  have := pow_le_pow_left₀ h_pos1.le (show ∫ r, Real.exp (β * r) ∂ν ≤
    2 * ∫ r in Set.Ioi M, Real.exp (β * r) ∂ν by linarith) 2
  nlinarith [integral_exp_mul_pos_of_nonneg hν (show 0 ≤ 2 * β by linarith)]

/-- If `ν` has all exponential moments and is unbounded above, then
`envSecondMomentExp ν β → +∞` as `β → +∞`. -/
theorem tendsto_envSecondMomentExp_atTop (hν : HasAllExpMoments ν) (hunb : IsUnboundedAbove ν) :
    Tendsto (envSecondMomentExp ν) atTop atTop :=
  tendsto_envSecondMomentExp_atTop_of_right hν.hasRightExpMoments hunb

end ExpMoments
end Environment

/-! ### Directed polymer partition functions, quenched free energy, and critical points -/

section PartitionDefinitions
variable {V : Type*} [MeasurableSpace V]
/-- Finite one-step support of a Markov kernel `κ`. -/
def HasFiniteStepSupport (κ : Kernel V V) : Prop := ∀ v : V, ∃ S : Finset V, κ v (S : Set V)ᶜ = 0
/-- Definitional characterization of `HasFiniteStepSupport`. -/
theorem hasFiniteStepSupport_iff (κ : Kernel V V) :
    HasFiniteStepSupport κ ↔ ∀ v : V, ∃ S : Finset V, κ v (S : Set V)ᶜ = 0 := Iff.rfl
/-- Uniformly bounded one-step support of size at most `D` for a Markov kernel `κ`. -/
def HasBoundedStepSupport (κ : Kernel V V) (D : ℕ) : Prop :=
  ∀ v : V, ∃ S : Finset V, S.card ≤ D ∧ κ v (S : Set V)ᶜ = 0
/-- Definitional characterization of `HasBoundedStepSupport`. -/
theorem hasBoundedStepSupport_iff (κ : Kernel V V) (D : ℕ) :
    HasBoundedStepSupport κ D ↔ ∀ v : V, ∃ S : Finset V, S.card ≤ D ∧ κ v (S : Set V)ᶜ = 0 :=
  Iff.rfl
/-- Every kernel with uniformly bounded step support has finite step support. -/
theorem HasBoundedStepSupport.hasFiniteStepSupport {κ : Kernel V V} {D : ℕ}
    (hκ : HasBoundedStepSupport κ D) : HasFiniteStepSupport κ := fun v ↦
  let ⟨S, _, hS⟩ := hκ v; ⟨S, hS⟩

section WithKernel
variable (κ : Kernel V V) [IsMarkovKernel κ] (ν : Measure ℝ)
/-- Normalized directed polymer partition function restricted to a path event `A ⊆ (ℕ → V)`. -/
noncomputable def restrictedPartitionFn (β : ℝ) (n : ℕ) (A : Set (ℕ → V)) (ω : PolymerEnv V)
    (x : V) : ℝ :=
  ∫ path, A.indicator (fun path ↦ Real.exp (β * (∑ i ∈ Finset.Icc 1 n, ω i (path i)) -
    (n : ℝ) * envLogMGF ν β)) path ∂(markovChainLaw (Measure.dirac x) κ)
/-- Definitional expansion of `restrictedPartitionFn`. -/
theorem restrictedPartitionFn_def (β : ℝ) (n : ℕ) (A : Set (ℕ → V)) (ω : PolymerEnv V) (x : V) :
    restrictedPartitionFn κ ν β n A ω x = ∫ path, A.indicator (fun path ↦ Real.exp (β *
      (∑ i ∈ Finset.Icc 1 n, ω i (path i)) - (n : ℝ) * envLogMGF ν β)) path
      ∂(markovChainLaw (Measure.dirac x) κ) := by rfl
/-- Full normalized directed polymer partition function `W_n(ω, x) = W_n(Set.univ; ω, x)`. -/
noncomputable def normalizedPartitionFn (β : ℝ) (n : ℕ) (ω : PolymerEnv V) (x : V) : ℝ :=
  restrictedPartitionFn κ ν β n Set.univ ω x
/-- Definitional expansion of `normalizedPartitionFn`. -/
theorem normalizedPartitionFn_def (β : ℝ) (n : ℕ) (ω : PolymerEnv V) (x : V) :
    normalizedPartitionFn κ ν β n ω x = restrictedPartitionFn κ ν β n Set.univ ω x := by rfl
/-- Point-to-point (pinned) normalized partition function `W_n(x → y; ω)`. -/
noncomputable def pinnedPartitionFn (β : ℝ) (n : ℕ) (ω : PolymerEnv V) (x y : V) : ℝ :=
  restrictedPartitionFn κ ν β n {path | path n = y} ω x
/-- Definitional expansion of `pinnedPartitionFn`. -/
theorem pinnedPartitionFn_def (β : ℝ) (n : ℕ) (ω : PolymerEnv V) (x y : V) :
    pinnedPartitionFn κ ν β n ω x y =
      restrictedPartitionFn κ ν β n {path | path n = y} ω x := by rfl
/-- `restrictedPartitionFn` is unconditionally nonnegative. -/
theorem restrictedPartitionFn_nonneg (β : ℝ) (n : ℕ) (A : Set (ℕ → V)) (ω : PolymerEnv V)
    (x : V) : 0 ≤ restrictedPartitionFn κ ν β n A ω x :=
  integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
/-- At horizon `n = 0`, `normalizedPartitionFn κ ν β 0 ω x = 1`. -/
@[simp] theorem normalizedPartitionFn_zero (β : ℝ) (ω : PolymerEnv V) (x : V) :
    normalizedPartitionFn κ ν β 0 ω x = 1 := by simp [normalizedPartitionFn, restrictedPartitionFn]

/-- Quenched free energy `p(β; x) = limsup_{n → ∞} n⁻¹ * 𝔼[log W_n(ω, x)]`. -/
noncomputable def quenchedFreeEnergy (β : ℝ) (x : V) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x)
    ∂(polymerEnvMeasure V ν)) Filter.atTop
/-- Definitional expansion of `quenchedFreeEnergy`. -/
theorem quenchedFreeEnergy_def (β : ℝ) (x : V) : quenchedFreeEnergy κ ν β x = Filter.limsup
    (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x)
      ∂(polymerEnvMeasure V ν)) Filter.atTop := by rfl
/-- Very strong disorder regime: `quenchedFreeEnergy κ ν β x < 0`. -/
def IsVeryStrongDisorder (β : ℝ) (x : V) : Prop := quenchedFreeEnergy κ ν β x < 0
/-- Definitional characterization of `IsVeryStrongDisorder`. -/
theorem isVeryStrongDisorder_iff (β : ℝ) (x : V) :
    IsVeryStrongDisorder κ ν β x ↔ quenchedFreeEnergy κ ν β x < 0 := Iff.rfl
/-- Critical inverse temperature for very strong disorder. -/
noncomputable def veryStrongCriticalBeta (x : V) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ IsVeryStrongDisorder κ ν β x}
/-- Definitional expansion of `veryStrongCriticalBeta`. -/
theorem veryStrongCriticalBeta_def (x : V) :
    veryStrongCriticalBeta κ ν x = sInf {β : ℝ | 0 ≤ β ∧ IsVeryStrongDisorder κ ν β x} := by rfl
/-- Strong disorder regime: `W_n(ω, x) → 0` almost surely as `n → ∞`. -/
def IsStrongDisorder (β : ℝ) (x : V) : Prop := ∀ᵐ ω ∂(polymerEnvMeasure V ν),
  Filter.Tendsto (fun n ↦ normalizedPartitionFn κ ν β n ω x) Filter.atTop (𝓝 0)
/-- Definitional characterization of `IsStrongDisorder`. -/
theorem isStrongDisorder_iff (β : ℝ) (x : V) : IsStrongDisorder κ ν β x ↔
    ∀ᵐ ω ∂(polymerEnvMeasure V ν),
      Filter.Tendsto (fun n ↦ normalizedPartitionFn κ ν β n ω x) Filter.atTop (𝓝 0) := Iff.rfl
/-- Critical inverse temperature for strong disorder. -/
noncomputable def criticalBeta (x : V) : ℝ := sInf {β : ℝ | 0 ≤ β ∧ IsStrongDisorder κ ν β x}
/-- Definitional expansion of `criticalBeta`. -/
theorem criticalBeta_def (x : V) :
    criticalBeta κ ν x = sInf {β : ℝ | 0 ≤ β ∧ IsStrongDisorder κ ν β x} := by rfl
/-- `0 ≤ veryStrongCriticalBeta κ ν x` unconditionally. -/
theorem veryStrongCriticalBeta_nonneg (x : V) : 0 ≤ veryStrongCriticalBeta κ ν x :=
  Real.sInf_nonneg fun _ hβ ↦ hβ.1
/-- If `0 ≤ β` and `IsVeryStrongDisorder κ ν β x`, then `veryStrongCriticalBeta κ ν x ≤ β`. -/
theorem veryStrongCriticalBeta_le_of_isVeryStrongDisorder {β : ℝ} (hβ : 0 ≤ β) {x : V}
    (hvsd : IsVeryStrongDisorder κ ν β x) : veryStrongCriticalBeta κ ν x ≤ β :=
  csInf_le ⟨0, fun _ hb ↦ hb.1⟩ ⟨hβ, hvsd⟩
/-- `0 ≤ criticalBeta κ ν x` unconditionally. -/
theorem criticalBeta_nonneg (x : V) : 0 ≤ criticalBeta κ ν x := Real.sInf_nonneg fun _ hβ ↦ hβ.1
variable [IsProbabilityMeasure ν]
/-- At `β = 0`, `normalizedPartitionFn κ ν 0 n ω x = 1` for any probability law `ν`. -/
@[simp] theorem normalizedPartitionFn_beta_zero (n : ℕ) (ω : PolymerEnv V) (x : V) :
    normalizedPartitionFn κ ν 0 n ω x = 1 := by simp [normalizedPartitionFn, restrictedPartitionFn]
/-- At `β = 0`, `quenchedFreeEnergy κ ν 0 x = 0` for any probability law `ν`. -/
@[simp] theorem quenchedFreeEnergy_zero (x : V) : quenchedFreeEnergy κ ν 0 x = 0 := by
  simp [quenchedFreeEnergy]
end WithKernel
end PartitionDefinitions

/-! ### Annealed moments, starting-point invariance, and high-`β` very strong disorder -/

section PartitionTheorems
private def pathPrefix {V : Type*} (n : ℕ) (path : ℕ → V) : Fin (n + 1) → V := fun i ↦ path i.1
private lemma measurable_pathPrefix {V : Type*} [MeasurableSpace V] (n : ℕ) :
    Measurable (pathPrefix (V := V) n) := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
private noncomputable def prefixBoltzmann {V : Type*} (ν : Measure ℝ) (β : ℝ) (n : ℕ)
    (ω : PolymerEnv V) (w : Fin (n + 1) → V) : ℝ :=
  Real.exp (β * (∑ i : Fin n, ω (i.1 + 1) (w i.succ)) - (n : ℝ) * envLogMGF ν β)
private lemma sum_fin_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ i : Fin n, f (i.1 + 1) = ∑ i ∈ Finset.Icc 1 n, f i :=
  Finset.sum_bij (fun (i : Fin n) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _,
      by dsimp only; have := Finset.mem_Icc.mp hm; omega⟩) fun _ _ ↦ rfl
private lemma prefixBoltzmann_pathPrefix {V : Type*} (ν : Measure ℝ) (β : ℝ) (n : ℕ)
    (ω : PolymerEnv V) (path : ℕ → V) :
    prefixBoltzmann ν β n ω (pathPrefix n path) =
      Real.exp (β * (∑ i ∈ Finset.Icc 1 n, ω i (path i)) - (n : ℝ) * envLogMGF ν β) := by
  dsimp [prefixBoltzmann, pathPrefix]; congr 3; exact sum_fin_succ_eq_sum_Icc n fun i ↦ ω i (path i)
private lemma integrable_and_integral_comp_of_map {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {g : α → β} (hg : Measurable g)
    (hmap : μ.map g = ν) {f : β → ℝ} (hf : Integrable f ν) :
    Integrable (fun x ↦ f (g x)) μ ∧ ∫ x, f (g x) ∂μ = ∫ y, f y ∂ν := by
  have hf' : Integrable f (μ.map g) := hmap.symm ▸ hf
  have heq := integral_map (μ := μ) hg.aemeasurable hf'.1; rw [hmap] at heq
  exact ⟨(integrable_map_measure hf'.1 hg.aemeasurable).mp hf', heq.symm⟩
private lemma integrable_and_integral_prod_timeSlice {V : Type*} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {n : ℕ} (f : Fin n → (V → ℝ) → ℝ)
    (hf : ∀ i, Integrable (f i) (Measure.infinitePi (fun _ : V ↦ ν))) :
    Integrable (fun ω : PolymerEnv V ↦ ∏ i : Fin n, f i (ω (i.1 + 1))) (polymerEnvMeasure V ν) ∧
      ∫ ω, (∏ i : Fin n, f i (ω (i.1 + 1))) ∂(polymerEnvMeasure V ν) =
        ∏ i : Fin n, ∫ ξ, f i ξ ∂(Measure.infinitePi (fun _ : V ↦ ν)) := by
  have hmap : (polymerEnvMeasure V ν).map (fun (ω : PolymerEnv V) (i : Fin n) ↦ ω (i.1 + 1)) =
      Measure.pi (fun _ : Fin n ↦ Measure.infinitePi (fun _ : V ↦ ν)) := by
    rw [polymerEnvMeasure_def, Measure.map_infinitePi_infinitePi_of_inj
      (fun _ _ h ↦ Fin.ext (Nat.succ.inj h)), Measure.infinitePi_eq_pi]
  obtain ⟨hi, he⟩ := integrable_and_integral_comp_of_map
    (measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply (i.1 + 1)) hmap
    (Integrable.fintype_prod hf)
  exact ⟨hi, he.trans (integral_fintype_prod_eq_prod f)⟩
private lemma integrable_and_integral_eval_exp {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {a : ℝ} (ha : Integrable (fun r : ℝ ↦ Real.exp (a * r)) ν)
    (c : ℝ) (v : V) :
    Integrable (fun ξ : V → ℝ ↦ Real.exp (a * ξ v - c)) (Measure.infinitePi (fun _ : V ↦ ν)) ∧
      ∫ ξ, Real.exp (a * ξ v - c) ∂(Measure.infinitePi (fun _ : V ↦ ν)) =
        Real.exp (envLogMGF ν a - c) := by
  have h1 := integrable_and_integral_comp_of_map (measurable_pi_apply v)
    (Measure.infinitePi_map_eval (fun _ : V ↦ ν) v) (ha.mul_const (Real.exp (-c)))
  simp_rw [sub_eq_add_neg, Real.exp_add]
  exact ⟨h1.1, h1.2.trans (by
    rw [integral_mul_const, envLogMGF_def,
      Real.exp_log (show 0 < ∫ r, Real.exp (a * r) ∂ν from mgf_pos (X := id) ha)])⟩
private lemma integrable_and_integral_prefixBoltzmann_pow {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {β c : ℝ} (hcβ : Integrable (fun r : ℝ ↦ Real.exp ((c * β) * r)) ν)
    (n : ℕ) (w : Fin (n + 1) → V) :
    Integrable (fun ω : PolymerEnv V ↦ Real.exp (c * (β * (∑ i : Fin n, ω (i.1 + 1) (w i.succ)) -
      (n : ℝ) * envLogMGF ν β))) (polymerEnvMeasure V ν) ∧
    ∫ ω, Real.exp (c * (β * (∑ i : Fin n, ω (i.1 + 1) (w i.succ)) - (n : ℝ) * envLogMGF ν β))
      ∂(polymerEnvMeasure V ν) =
      Real.exp ((n : ℝ) * (envLogMGF ν (c * β) - c * envLogMGF ν β)) := by
  simp_rw [show ∀ ω : PolymerEnv V, Real.exp (c * (β * (∑ i : Fin n, ω (i.1 + 1) (w i.succ)) -
      (n : ℝ) * envLogMGF ν β)) = ∏ i : Fin n, Real.exp ((c * β) * ω (i.1 + 1) (w i.succ) -
      c * envLogMGF ν β) from fun _ ↦ by
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1; ring]
  have hfac := fun i : Fin n ↦
    integrable_and_integral_eval_exp hcβ (c * envLogMGF ν β) (w i.succ)
  obtain ⟨hi, he⟩ := integrable_and_integral_prod_timeSlice ν
    (fun i ξ ↦ Real.exp ((c * β) * ξ (w i.succ) - c * envLogMGF ν β)) fun i ↦ (hfac i).1
  exact ⟨hi, he.trans (by rw [Finset.prod_congr rfl fun i _ ↦ (hfac i).2, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul])⟩
private lemma integrable_and_integral_prefixLogBoltzmann {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hid : Integrable (fun r : ℝ ↦ r) ν) (β : ℝ) (n : ℕ)
    (w : Fin (n + 1) → V) :
    Integrable (fun ω : PolymerEnv V ↦ β * (∑ i : Fin n, ω (i.1 + 1) (w i.succ)) -
      (n : ℝ) * envLogMGF ν β) (polymerEnvMeasure V ν) ∧
    ∫ ω, (β * (∑ i : Fin n, ω (i.1 + 1) (w i.succ)) - (n : ℝ) * envLogMGF ν β)
      ∂(polymerEnvMeasure V ν) = (n : ℝ) * (β * ∫ r, r ∂ν - envLogMGF ν β) := by
  have hev := fun i : Fin n ↦ integrable_and_integral_comp_of_map
    (g := fun ω : PolymerEnv V ↦ ω (i.1 + 1) (w i.succ))
    ((measurable_pi_apply (w i.succ)).comp (measurable_pi_apply (i.1 + 1)))
    (map_eval_polymerEnvMeasure V ν (i.1 + 1) (w i.succ)) hid
  have hs := integrable_finsetSum Finset.univ fun i _ ↦ (hev i).1
  refine ⟨(hs.const_mul β).sub (integrable_const _), ?_⟩
  rw [integral_sub (hs.const_mul β) (integrable_const _), integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ (hev i).1, Finset.sum_congr rfl fun i _ ↦ (hev i).2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
    probReal_univ, one_smul]; ring
private lemma integral_indicator_eq_sum_of_partition {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {B : Set α} (hB : MeasurableSet B)
    {S : Finset ι} {C : ι → Set α} (hC : ∀ i ∈ S, MeasurableSet (C i))
    (hdisj : Set.PairwiseDisjoint (S : Set ι) C) (hnull : μ (⋃ i ∈ S, C i)ᶜ = 0)
    {F : α → ℝ} {v : ι → ℝ} (hv : ∀ i ∈ S, Set.EqOn F (fun _ ↦ v i) (B ∩ C i)) :
    ∫ x, B.indicator F x ∂μ = ∑ i ∈ S, μ.real (B ∩ C i) * v i := by
  let U : Set α := ⋃ i ∈ S, C i
  have hae : B.indicator F =ᵐ[μ] (B ∩ U).indicator F := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    by_cases h : x ∈ B <;> simp [h, show x ∈ U by simpa [U] using hx]
  have hm : ∀ i ∈ S, MeasurableSet (B ∩ C i) := fun i hi ↦ hB.inter (hC i hi)
  rw [integral_congr_ae hae, integral_indicator (hB.inter (Finset.measurableSet_biUnion S hC)),
    show B ∩ U = ⋃ i ∈ S, B ∩ C i from by ext x; simp [U], integral_biUnion_finset S hm
      (fun _ hi _ hj hne ↦ (hdisj hi hj hne).mono Set.inter_subset_right Set.inter_subset_right)
      fun i hi ↦ (integrableOn_const (C := v i) (hs := measure_ne_top _ _)).congr_fun
        (hv i hi).symm (hm i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [setIntegral_congr_fun (hm i hi) (hv i hi), setIntegral_const, smul_eq_mul]

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
private lemma measurable_boltzmannPath (ν : Measure ℝ) (β : ℝ) (n : ℕ) (ω : PolymerEnv V) :
    Measurable fun path : ℕ → V ↦
      Real.exp (β * (∑ i ∈ Finset.Icc 1 n, ω i (path i)) - (n : ℝ) * envLogMGF ν β) :=
  Real.measurable_exp.comp ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    (measurable_of_countable _).comp (measurable_pi_apply i))).sub measurable_const)
private lemma exists_finset_prefix_support_aux (κ : Kernel V V) [IsMarkovKernel κ]
    {D : ℕ} (hstep : ∀ v : V, ∃ S : Finset V, (D = 0 ∨ S.card ≤ D) ∧ κ v (S : Set V)ᶜ = 0)
    (x : V) (n : ℕ) :
    ∃ W : Finset (Fin (n + 1) → V), (D = 0 ∨ W.card ≤ D ^ n) ∧
      markovChainLaw (Measure.dirac x) κ (pathPrefix n ⁻¹' (W : Set _)ᶜ) = 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨{fun _ : Fin 1 ↦ x}, Or.inr (by simp), measure_mono_null (t := {p : ℕ → V | ¬p 0 = x})
      (fun path hp (heq : path 0 = x) ↦ hp (by
        rw [Finset.coe_singleton, Set.mem_singleton_iff]; ext i; rw [Fin.eq_zero i]; exact heq))
      (ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (κ := κ) x))⟩
  | succ n ih =>
    obtain ⟨W, hWcard, hWnull⟩ := ih; choose S hScard hSnull using hstep
    refine ⟨W.biUnion fun w ↦ (S (w (Fin.last n))).image (Fin.snoc w), if hD : D = 0 then Or.inl hD
      else Or.inr <| (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ ↦
        Finset.card_image_le.trans ((hScard _).resolve_left hD))).trans (by
          rw [Finset.sum_const, smul_eq_mul, pow_succ]
          exact Nat.mul_le_mul_right D (hWcard.resolve_left hD)), ?_⟩
    refine measure_mono_null (t := (pathPrefix n ⁻¹' (W : Set _)ᶜ) ∪ ⋃ w ∈ W,
        (pathPrefix n ⁻¹' {w} ∩ (fun p : ℕ → V ↦ p (n + 1)) ⁻¹' (S (w (Fin.last n)) : Set V)ᶜ))
      (fun p hp ↦ by
        by_cases hw : pathPrefix n p ∈ W
        · right; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff, Set.mem_compl_iff, Finset.mem_coe]
          exact ⟨pathPrefix n p, hw, rfl, fun hs ↦ hp (Finset.mem_biUnion.mpr
            ⟨pathPrefix n p, hw, Finset.mem_image.mpr ⟨p (n + 1), by simpa [pathPrefix] using hs,
              funext (Fin.lastCases (by simp [pathPrefix]) fun j ↦ by simp [pathPrefix])⟩⟩)⟩
        · exact Or.inl hw)
      (measure_union_null hWnull ((measure_biUnion_null_iff (Finset.countable_toSet W)).mpr
        fun w _ ↦ ?_))
    have hmap_eq : (markovChainLaw (Measure.dirac x) κ).map
        (fun p : ℕ → V ↦ (pathPrefix n p, p (n + 1))) =
        ((markovChainLaw (Measure.dirac x) κ).map (pathPrefix n)).compProd
          (κ.comap (fun u : Fin (n + 1) → V ↦ u (Fin.last n))
            (measurable_pi_apply (Fin.last n))) :=
      markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac x) κ n
    change markovChainLaw (Measure.dirac x) κ ((fun p ↦ (pathPrefix n p, p (n + 1))) ⁻¹'
      ({w} ×ˢ (S (w (Fin.last n)) : Set V)ᶜ)) = 0
    rw [← Measure.map_apply ((measurable_pathPrefix n).prodMk (measurable_pi_apply (n + 1)))
      (.prod (measurableSet_singleton w) MeasurableSet.of_discrete), hmap_eq,
      Measure.compProd_apply_prod (measurableSet_singleton w) MeasurableSet.of_discrete,
      setLIntegral_congr_fun (measurableSet_singleton w) (fun u hu ↦ by
        rw [Set.mem_singleton_iff.mp hu, Kernel.comap_apply, hSnull]), lintegral_zero]
private lemma exists_finset_prefix_support {κ : Kernel V V} [IsMarkovKernel κ]
    (hκ : HasFiniteStepSupport κ) (x : V) (n : ℕ) : ∃ W : Finset (Fin (n + 1) → V),
      markovChainLaw (Measure.dirac x) κ (pathPrefix n ⁻¹' (W : Set _)ᶜ) = 0 :=
  let ⟨W, _, h⟩ := exists_finset_prefix_support_aux κ (D := 0)
    (fun v ↦ let ⟨S, hS⟩ := hκ v; ⟨S, Or.inl rfl, hS⟩) x n; ⟨W, h⟩
private lemma exists_finset_prefix_support_card_le {κ : Kernel V V} [IsMarkovKernel κ] {D : ℕ}
    (hD : 1 ≤ D) (hκ : HasBoundedStepSupport κ D) (x : V) (n : ℕ) :
    ∃ W : Finset (Fin (n + 1) → V), W.card ≤ D ^ n ∧
      markovChainLaw (Measure.dirac x) κ (pathPrefix n ⁻¹' (W : Set _)ᶜ) = 0 :=
  let ⟨W, hc, h⟩ := exists_finset_prefix_support_aux κ (D := D)
    (fun v ↦ let ⟨S, hc, hS⟩ := hκ v; ⟨S, Or.inr hc, hS⟩) x n; ⟨W, hc.resolve_left (by omega), h⟩
private lemma restrictedPartitionFn_eq_sum_of_support {κ : Kernel V V} [IsMarkovKernel κ]
    (ν : Measure ℝ) (β : ℝ) (n : ℕ) {A : Set (ℕ → V)} (hA : MeasurableSet A)
    (ω : PolymerEnv V) (x : V) {W : Finset (Fin (n + 1) → V)}
    (hW : markovChainLaw (Measure.dirac x) κ (pathPrefix n ⁻¹' (W : Set _)ᶜ) = 0) :
    restrictedPartitionFn κ ν β n A ω x = ∑ w ∈ W,
      (markovChainLaw (Measure.dirac x) κ).real (A ∩ pathPrefix n ⁻¹' {w}) *
        prefixBoltzmann ν β n ω w :=
  integral_indicator_eq_sum_of_partition hA
    (fun w _ ↦ (measurableSet_singleton w).preimage (measurable_pathPrefix n))
    (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
    (by rwa [show (⋃ w ∈ W, pathPrefix n ⁻¹' {w})ᶜ = pathPrefix n ⁻¹' (W : Set _)ᶜ by ext; simp])
    fun _ _ _ hp ↦ by rw [← prefixBoltzmann_pathPrefix, Set.mem_singleton_iff.mp hp.2]
private lemma sum_prefix_event_weights {κ : Kernel V V} [IsMarkovKernel κ] {A : Set (ℕ → V)}
    (hA : MeasurableSet A) (x : V) (n : ℕ) {W : Finset (Fin (n + 1) → V)}
    (hW : markovChainLaw (Measure.dirac x) κ (pathPrefix n ⁻¹' (W : Set _)ᶜ) = 0) :
    ∑ w ∈ W, (markovChainLaw (Measure.dirac x) κ).real (A ∩ pathPrefix n ⁻¹' {w}) =
      (markovChainLaw (Measure.dirac x) κ).real A := by
  have h := restrictedPartitionFn_eq_sum_of_support (κ := κ) (Measure.dirac (0 : ℝ)) 0 n
    hA (fun _ _ ↦ 0) x hW
  simp only [prefixBoltzmann, zero_mul, envLogMGF_zero, mul_zero, sub_self, Real.exp_zero,
    mul_one, restrictedPartitionFn, integral_indicator hA, setIntegral_const, smul_eq_mul] at h
  exact h.symm

section FiniteSupportTheorems
variable {κ : Kernel V V} [IsMarkovKernel κ]
/-- Under `HasFiniteStepSupport κ`, `normalizedPartitionFn κ ν β n ω x` is strictly positive. -/
theorem normalizedPartitionFn_pos (hκ : HasFiniteStepSupport κ) (ν : Measure ℝ) (β : ℝ) (n : ℕ)
    (ω : PolymerEnv V) (x : V) : 0 < normalizedPartitionFn κ ν β n ω x := by
  obtain ⟨W, hW⟩ := exists_finset_prefix_support hκ x n
  rw [normalizedPartitionFn_def,
    restrictedPartitionFn_eq_sum_of_support ν β n MeasurableSet.univ ω x hW]
  have hsum := (sum_prefix_event_weights MeasurableSet.univ x n hW).trans probReal_univ
  have ⟨w₀, hw₀, hpos⟩ : ∃ w ∈ W,
      0 < (markovChainLaw (Measure.dirac x) κ).real (Set.univ ∩ pathPrefix n ⁻¹' {w}) := by
    by_contra h; push Not at h
    linarith [Finset.sum_eq_zero fun w hw ↦ le_antisymm (h w hw) measureReal_nonneg]
  exact lt_of_lt_of_le (mul_pos hpos (Real.exp_pos _)) (Finset.single_le_sum
    (f := fun w ↦ (markovChainLaw (Measure.dirac x) κ).real (Set.univ ∩ pathPrefix n ⁻¹' {w}) *
      prefixBoltzmann ν β n ω w) (fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_nonneg _)) hw₀)
/-- Measurability of `ω ↦ restrictedPartitionFn κ ν β n A ω x` under `HasFiniteStepSupport κ`. -/
theorem measurable_restrictedPartitionFn (hκ : HasFiniteStepSupport κ) (ν : Measure ℝ) (β : ℝ)
    (n : ℕ) {A : Set (ℕ → V)} (hA : MeasurableSet A) (x : V) :
    Measurable (fun ω : PolymerEnv V ↦ restrictedPartitionFn κ ν β n A ω x) := by
  obtain ⟨W, hW⟩ := exists_finset_prefix_support hκ x n
  simp_rw [restrictedPartitionFn_eq_sum_of_support ν β n hA _ x hW]
  exact Finset.measurable_sum W fun w _ ↦ measurable_const.mul (Real.measurable_exp.comp
    ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply (w i.succ)).comp (measurable_pi_apply (i.1 + 1)))).sub measurable_const))
/-- Measurability of `ω ↦ normalizedPartitionFn κ ν β n ω x` under `HasFiniteStepSupport κ`. -/
theorem measurable_normalizedPartitionFn (hκ : HasFiniteStepSupport κ) (ν : Measure ℝ) (β : ℝ)
    (n : ℕ) (x : V) : Measurable (fun ω : PolymerEnv V ↦ normalizedPartitionFn κ ν β n ω x) :=
  measurable_restrictedPartitionFn hκ ν β n MeasurableSet.univ x

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
/-- Integrability and annealed first moment: `𝔼[W_n(A; ω, x)] = P_x(A)`, under
`HasRightExpMoments ν` and `0 ≤ β`. -/
theorem integrable_and_integral_restrictedPartitionFn_of_nonneg (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) {A : Set (ℕ → V)}
    (hA : MeasurableSet A) (x : V) :
    Integrable (fun ω : PolymerEnv V ↦ restrictedPartitionFn κ ν β n A ω x)
      (polymerEnvMeasure V ν) ∧
    ∫ ω, restrictedPartitionFn κ ν β n A ω x ∂(polymerEnvMeasure V ν) =
      (markovChainLaw (Measure.dirac x) κ).real A := by
  obtain ⟨W, hW⟩ := exists_finset_prefix_support hκ x n
  simp_rw [restrictedPartitionFn_eq_sum_of_support ν β n hA _ x hW]
  have h1 : ∀ w, Integrable (fun ω ↦ prefixBoltzmann ν β n ω w) (polymerEnvMeasure V ν) ∧
      ∫ ω, prefixBoltzmann ν β n ω w ∂(polymerEnvMeasure V ν) = 1 := fun w ↦ by
    simpa [prefixBoltzmann] using
      integrable_and_integral_prefixBoltzmann_pow (c := 1)
        (by simpa using hν.integrable_exp_of_nonneg hβ) n w
  exact ⟨integrable_finsetSum W fun w _ ↦ (h1 w).1.const_mul _, by
    rw [integral_finsetSum W fun w _ ↦ (h1 w).1.const_mul _,
      Finset.sum_congr rfl fun w _ ↦ by rw [integral_const_mul, (h1 w).2, mul_one]]
    exact sum_prefix_event_weights hA x n hW⟩
/-- Integrability and annealed first moment: `𝔼[W_n(A; ω, x)] = P_x(A)`. -/
theorem integrable_and_integral_restrictedPartitionFn (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) (β : ℝ) (n : ℕ) {A : Set (ℕ → V)} (hA : MeasurableSet A) (x : V) :
    Integrable (fun ω : PolymerEnv V ↦ restrictedPartitionFn κ ν β n A ω x)
      (polymerEnvMeasure V ν) ∧
    ∫ ω, restrictedPartitionFn κ ν β n A ω x ∂(polymerEnvMeasure V ν) =
      (markovChainLaw (Measure.dirac x) κ).real A := by
  obtain ⟨W, hW⟩ := exists_finset_prefix_support hκ x n
  simp_rw [restrictedPartitionFn_eq_sum_of_support ν β n hA _ x hW]
  have h1 : ∀ w, Integrable (fun ω ↦ prefixBoltzmann ν β n ω w) (polymerEnvMeasure V ν) ∧
      ∫ ω, prefixBoltzmann ν β n ω w ∂(polymerEnvMeasure V ν) = 1 := fun w ↦ by
    simpa [prefixBoltzmann] using
      integrable_and_integral_prefixBoltzmann_pow (c := 1) (by simpa using hν β) n w
  exact ⟨integrable_finsetSum W fun w _ ↦ (h1 w).1.const_mul _, by
    rw [integral_finsetSum W fun w _ ↦ (h1 w).1.const_mul _,
      Finset.sum_congr rfl fun w _ ↦ by rw [integral_const_mul, (h1 w).2, mul_one]]
    exact sum_prefix_event_weights hA x n hW⟩
/-- Annealed first moment of the full normalized partition function under `HasRightExpMoments ν`
and `0 ≤ β`: `𝔼[W_n(ω, x)] = 1`. -/
theorem integral_normalizedPartitionFn_of_nonneg (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (x : V) :
    ∫ ω, normalizedPartitionFn κ ν β n ω x ∂(polymerEnvMeasure V ν) = 1 := by
  simp_rw [normalizedPartitionFn_def]
  rw [(integrable_and_integral_restrictedPartitionFn_of_nonneg hκ hν hβ n MeasurableSet.univ x).2,
    probReal_univ]
/-- Annealed first moment of the full normalized partition function: `𝔼[W_n(ω, x)] = 1`. -/
theorem integral_normalizedPartitionFn (hκ : HasFiniteStepSupport κ) (hν : HasAllExpMoments ν)
    (β : ℝ) (n : ℕ) (x : V) :
    ∫ ω, normalizedPartitionFn κ ν β n ω x ∂(polymerEnvMeasure V ν) = 1 := by
  simp_rw [normalizedPartitionFn_def]
  rw [(integrable_and_integral_restrictedPartitionFn hκ hν β n MeasurableSet.univ x).2,
    probReal_univ]
private lemma integrable_and_bounds_log_normalizedPartitionFn_aux (hκ : HasFiniteStepSupport κ)
    (hid : Integrable (fun r : ℝ ↦ r) ν) {β : ℝ} {n : ℕ} {x : V}
    (hW_int : Integrable (fun ω : PolymerEnv V ↦ normalizedPartitionFn κ ν β n ω x)
      (polymerEnvMeasure V ν))
    (hW_mean : ∫ ω, normalizedPartitionFn κ ν β n ω x ∂(polymerEnvMeasure V ν) = 1) :
    Integrable (fun ω : PolymerEnv V ↦ Real.log (normalizedPartitionFn κ ν β n ω x))
      (polymerEnvMeasure V ν) ∧
    (n : ℝ) * (β * ∫ r, r ∂ν - envLogMGF ν β) ≤
      ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) ∧
    ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) ≤ 0 := by
  obtain ⟨W, hW⟩ := exists_finset_prefix_support hκ x n
  let p : (Fin (n + 1) → V) → ℝ :=
    fun w ↦ (markovChainLaw (Measure.dirac x) κ).real (pathPrefix n ⁻¹' {w})
  have hp_sum : ∑ w ∈ W, p w = 1 := by
    simpa [p, probReal_univ] using sum_prefix_event_weights MeasurableSet.univ x n hW
  let L : PolymerEnv V → ℝ := fun ω ↦ ∑ w ∈ W, p w *
    (β * (∑ i : Fin n, ω (i.1 + 1) (w i.succ)) - (n : ℝ) * envLogMGF ν β)
  have hlow : ∀ ω, L ω ≤ Real.log (normalizedPartitionFn κ ν β n ω x) := fun ω ↦ by
    have hj := convexOn_exp.map_sum_le (fun _ _ ↦ measureReal_nonneg) hp_sum
      (fun w _ ↦ Set.mem_univ (β * (∑ i : Fin n, ω (i.1 + 1) (w i.succ)) -
        (n : ℝ) * envLogMGF ν β))
    simp only [smul_eq_mul] at hj
    rw [show normalizedPartitionFn κ ν β n ω x = ∑ w ∈ W, p w * prefixBoltzmann ν β n ω w by
      simpa [normalizedPartitionFn_def, p] using
        restrictedPartitionFn_eq_sum_of_support ν β n MeasurableSet.univ ω x hW]
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hj)
  have hup := fun ω ↦ Real.log_le_sub_one_of_pos (normalizedPartitionFn_pos hκ ν β n ω x)
  have hpl := fun w : Fin (n + 1) → V ↦ integrable_and_integral_prefixLogBoltzmann hid β n w
  have hL_int : Integrable L (polymerEnvMeasure V ν) :=
    integrable_finsetSum W fun w _ ↦ (hpl w).1.const_mul _
  have hint_log : Integrable (fun ω ↦ Real.log (normalizedPartitionFn κ ν β n ω x))
      (polymerEnvMeasure V ν) :=
    (hW_int.add hL_int.abs).mono'
      (Real.measurable_log.comp (measurable_normalizedPartitionFn hκ ν β n x)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, Pi.add_apply, abs_le]
        have := (normalizedPartitionFn_pos hκ ν β n ω x).le
        exact ⟨by linarith [hlow ω, neg_abs_le (L ω)], by linarith [hup ω, abs_nonneg (L ω)]⟩)
  refine ⟨hint_log, ?_, ?_⟩
  · have hmono := integral_mono hL_int hint_log hlow
    rwa [integral_finsetSum W fun w _ ↦ (hpl w).1.const_mul (p w),
      Finset.sum_congr rfl fun w _ ↦ by rw [integral_const_mul, (hpl w).2],
      ← Finset.sum_mul, hp_sum, one_mul] at hmono
  · have hmono := integral_mono hint_log (hW_int.sub (integrable_const (1 : ℝ))) hup
    simp only [Pi.sub_apply] at hmono
    rwa [integral_sub hW_int (integrable_const 1), hW_mean,
      integral_const, probReal_univ, one_smul, sub_self] at hmono
/-- Integrability of `log W_n(ω, x)` and uniform bounds under `HasRightExpMoments ν` and `0 ≤ β`. -/
theorem integrable_and_bounds_log_normalizedPartitionFn_of_nonneg (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (x : V) :
    Integrable (fun ω : PolymerEnv V ↦ Real.log (normalizedPartitionFn κ ν β n ω x))
      (polymerEnvMeasure V ν) ∧
    (n : ℝ) * (β * ∫ r, r ∂ν - envLogMGF ν β) ≤
      ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) ∧
    ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) ≤ 0 :=
  integrable_and_bounds_log_normalizedPartitionFn_aux hκ (integrable_id_of_hasRightExpMoments hν)
    (integrable_and_integral_restrictedPartitionFn_of_nonneg hκ hν hβ n MeasurableSet.univ x).1
    (integral_normalizedPartitionFn_of_nonneg hκ hν hβ n x)
/-- Integrability of `log W_n(ω, x)` and uniform bounds
`n * (β * 𝔼[r] - λ(β)) ≤ 𝔼[log W_n(ω, x)] ≤ 0`. -/
theorem integrable_and_bounds_log_normalizedPartitionFn (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) (β : ℝ) (n : ℕ) (x : V) :
    Integrable (fun ω : PolymerEnv V ↦ Real.log (normalizedPartitionFn κ ν β n ω x))
      (polymerEnvMeasure V ν) ∧
    (n : ℝ) * (β * ∫ r, r ∂ν - envLogMGF ν β) ≤
      ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) ∧
    ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) ≤ 0 :=
  integrable_and_bounds_log_normalizedPartitionFn_aux hκ (integrable_id_of_hasAllExpMoments hν)
    (integrable_and_integral_restrictedPartitionFn hκ hν β n MeasurableSet.univ x).1
    (integral_normalizedPartitionFn hκ hν β n x)
omit [DiscreteMeasurableSpace V] [Countable V] [IsProbabilityMeasure ν] in
private lemma isCoboundedUnder_avg_log_normalizedPartitionFn_aux (β : ℝ) (x : V)
    (hlow_all : ∀ n : ℕ, (n : ℝ) * (β * ∫ r, r ∂ν - envLogMGF ν β) ≤
      ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν)) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν)) := by
  have hlow : ∀ᶠ n : ℕ in atTop, β * ∫ r, r ∂ν - envLogMGF ν β ≤
      (n : ℝ)⁻¹ * ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← mul_le_mul_iff_right₀ hn_pos, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    exact hlow_all n
  exact ⟨_, fun _ ha ↦ let ⟨_, h1, h2⟩ := (hlow.and ha).exists; h1.trans h2⟩
/-- Jensen's inequality implies `quenchedFreeEnergy κ ν β x ≤ 0` under `HasRightExpMoments ν`
and `0 ≤ β`. -/
theorem quenchedFreeEnergy_nonpos_of_nonneg (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) (x : V) :
    quenchedFreeEnergy κ ν β x ≤ 0 :=
  limsup_le_of_le (isCoboundedUnder_avg_log_normalizedPartitionFn_aux (κ := κ) β x fun n ↦
      (integrable_and_bounds_log_normalizedPartitionFn_of_nonneg hκ hν hβ n x).2.1)
    (Eventually.of_forall fun n ↦ mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (Nat.cast_nonneg n))
      (integrable_and_bounds_log_normalizedPartitionFn_of_nonneg hκ hν hβ n x).2.2)
/-- Jensen's inequality implies `quenchedFreeEnergy κ ν β x ≤ 0`. -/
theorem quenchedFreeEnergy_nonpos (hκ : HasFiniteStepSupport κ) (hν : HasAllExpMoments ν)
    (β : ℝ) (x : V) : quenchedFreeEnergy κ ν β x ≤ 0 :=
  limsup_le_of_le (isCoboundedUnder_avg_log_normalizedPartitionFn_aux (κ := κ) β x fun n ↦
      (integrable_and_bounds_log_normalizedPartitionFn hκ hν β n x).2.1)
    (Eventually.of_forall fun n ↦ mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (Nat.cast_nonneg n))
      (integrable_and_bounds_log_normalizedPartitionFn hκ hν β n x).2.2)

private lemma integral_sq_restrictedPartitionFn_aux [DecidableEq V] (hκ : HasFiniteStepSupport κ)
    {β : ℝ} (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hν2β : Integrable (fun r : ℝ ↦ Real.exp ((2 * β) * r)) ν)
    (n : ℕ) {A : Set (ℕ → V)} (hA : MeasurableSet A) (x : V) :
    ∫ ω, (restrictedPartitionFn κ ν β n A ω x) ^ 2 ∂(polymerEnvMeasure V ν) =
      ∫ p : (ℕ → V) × (ℕ → V), (A ×ˢ A).indicator (fun p ↦ Real.exp (envSecondMomentExp ν β *
          ((Finset.Icc 1 n).filter (fun i ↦ p.1 i = p.2 i)).card)) p
        ∂((markovChainLaw (Measure.dirac x) κ).prod (markovChainLaw (Measure.dirac x) κ)) := by
  obtain ⟨W, hW⟩ := exists_finset_prefix_support hκ x n; set P := markovChainLaw (Measure.dirac x) κ
  let q : (Fin (n + 1) → V) → ℝ := fun w ↦ P.real (A ∩ pathPrefix n ⁻¹' {w})
  have hpair_exp : ∀ (w₁ w₂ : Fin (n + 1) → V),
      Integrable (fun ω ↦ prefixBoltzmann ν β n ω w₁ * prefixBoltzmann ν β n ω w₂)
        (polymerEnvMeasure V ν) ∧
      ∫ ω, prefixBoltzmann ν β n ω w₁ * prefixBoltzmann ν β n ω w₂ ∂(polymerEnvMeasure V ν) =
        Real.exp (envSecondMomentExp ν β *
          ((Finset.univ.filter fun i : Fin n ↦ w₁ i.succ = w₂ i.succ).card : ℝ)) := fun w₁ w₂ ↦ by
    let g : Fin n → (V → ℝ) → ℝ := fun i ξ ↦
      Real.exp (β * ξ (w₁ i.succ) - envLogMGF ν β) * Real.exp (β * ξ (w₂ i.succ) - envLogMGF ν β)
    have hfac : ∀ i : Fin n, Integrable (g i) (Measure.infinitePi (fun _ : V ↦ ν)) ∧
        ∫ ξ, g i ξ ∂(Measure.infinitePi (fun _ : V ↦ ν)) =
          if w₁ i.succ = w₂ i.succ then Real.exp (envSecondMomentExp ν β) else 1 := fun i ↦ by
      by_cases heq : w₁ i.succ = w₂ i.succ
      · simp only [heq, ↓reduceIte]
        rw [show g i = fun ξ ↦ Real.exp ((2 * β) * ξ (w₂ i.succ) - 2 * envLogMGF ν β) from
          funext fun _ ↦ by dsimp [g]; rw [heq, ← Real.exp_add]; congr 1; ring]
        exact integrable_and_integral_eval_exp hν2β (2 * envLogMGF ν β) (w₂ i.succ)
      · simp only [heq, ↓reduceIte]
        let idx : Bool → V := fun b ↦ if b then w₁ i.succ else w₂ i.succ
        let h1 : ℝ → ℝ := fun r ↦ Real.exp (β * r) * Real.exp (-envLogMGF ν β)
        obtain ⟨hi, he⟩ := integrable_and_integral_comp_of_map
          (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (idx b))
          (by rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : V ↦ ν) (by
                rintro (_ | _) (_ | _) h <;> first | rfl | exact absurd h heq |
                  exact absurd h.symm heq), Measure.infinitePi_eq_pi])
          (Integrable.fintype_prod fun _ : Bool ↦ hνβ.mul_const (Real.exp (-envLogMGF ν β)))
        rw [show (fun ξ : V → ℝ ↦ ∏ b : Bool, h1 (ξ (idx b))) = g i from
          funext fun _ ↦ by simp [h1, idx, g, sub_eq_add_neg, Real.exp_add]] at hi he
        exact ⟨hi, he.trans (by
          rw [integral_fintype_prod_eq_prod (μ := fun _ : Bool ↦ ν) (fun _ : Bool ↦ h1),
            Fintype.prod_bool, show ∫ r, h1 r ∂ν = 1 by
              dsimp [h1]
              have hpos : 0 < ∫ r, Real.exp (β * r) ∂ν := mgf_pos (X := id) hνβ
              rw [integral_mul_const, envLogMGF_def, Real.exp_neg, Real.exp_log hpos,
                mul_inv_cancel₀ hpos.ne'], mul_one])⟩
    simp_rw [show ∀ ω, prefixBoltzmann ν β n ω w₁ * prefixBoltzmann ν β n ω w₂ =
        ∏ i : Fin n, g i (ω (i.1 + 1)) from fun _ ↦ by
      simp only [g, ← Real.exp_add, ← Real.exp_sum, prefixBoltzmann, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]]
    obtain ⟨hint, heq⟩ := integrable_and_integral_prod_timeSlice ν g fun i ↦ (hfac i).1
    exact ⟨hint, heq.trans (by rw [Finset.prod_congr rfl fun i _ ↦ (hfac i).2, Finset.prod_ite,
      Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul, mul_comm])⟩
  rw [show ∫ ω, (restrictedPartitionFn κ ν β n A ω x) ^ 2 ∂(polymerEnvMeasure V ν) =
      ∑ w₁ ∈ W, ∑ w₂ ∈ W, (q w₁ * q w₂) * Real.exp (envSecondMomentExp ν β *
        ((Finset.univ.filter fun i : Fin n ↦ w₁ i.succ = w₂ i.succ).card : ℝ)) from by
    simp_rw [show ∀ ω, (restrictedPartitionFn κ ν β n A ω x) ^ 2 = ∑ w₁ ∈ W, ∑ w₂ ∈ W,
        (q w₁ * q w₂) * (prefixBoltzmann ν β n ω w₁ * prefixBoltzmann ν β n ω w₂) from fun ω ↦ by
      rw [sq, restrictedPartitionFn_eq_sum_of_support ν β n hA ω x hW, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [integral_finsetSum W fun w₁ _ ↦
      integrable_finsetSum W fun w₂ _ ↦ (hpair_exp w₁ w₂).1.const_mul _]
    exact Finset.sum_congr rfl fun w₁ _ ↦ by
      rw [integral_finsetSum W fun w₂ _ ↦ (hpair_exp w₁ w₂).1.const_mul _]
      exact Finset.sum_congr rfl fun w₂ _ ↦ by rw [integral_const_mul, (hpair_exp w₁ w₂).2]]
  let PW : Set (ℕ → V) := pathPrefix n ⁻¹' (W : Set _)
  rw [integral_indicator_eq_sum_of_partition (hA.prod hA) (S := W ×ˢ W)
      (C := fun w ↦ (pathPrefix n ⁻¹' {w.1}) ×ˢ (pathPrefix n ⁻¹' {w.2}))
      (fun w _ ↦ ((measurableSet_singleton w.1).preimage (measurable_pathPrefix n)).prod
        ((measurableSet_singleton w.2).preimage (measurable_pathPrefix n)))
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)))
      (by rw [show (⋃ w ∈ W ×ˢ W, (pathPrefix n ⁻¹' {w.1}) ×ˢ (pathPrefix n ⁻¹' {w.2})) = PW ×ˢ PW
            by ext ⟨_, _⟩; simp [PW], Set.compl_prod_eq_union]
          exact measure_union_null (by rw [Measure.prod_prod, show P PWᶜ = 0 from hW, zero_mul])
            (by rw [Measure.prod_prod, show P PWᶜ = 0 from hW, mul_zero]))
      (v := fun w ↦ Real.exp (envSecondMomentExp ν β *
        ((Finset.univ.filter fun i : Fin n ↦ w.1 i.succ = w.2 i.succ).card : ℝ)))
      (fun w _ ⟨p₁, p₂⟩ hp ↦ by
        have hc := sum_fin_succ_eq_sum_Icc n (fun i ↦ if p₁ i = p₂ i then (1 : ℕ) else 0)
        simp only [Finset.sum_boole, Nat.cast_id] at hc; dsimp only; rw [← hc]
        simp only [show ∀ i : Fin n, p₁ (i.1 + 1) = w.1 i.succ from fun i ↦ congrFun hp.2.1 i.succ,
          show ∀ i : Fin n, p₂ (i.1 + 1) = w.2 i.succ from fun i ↦ congrFun hp.2.2 i.succ]),
      Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Set.prod_inter_prod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl

/-- **Two-replica second-moment identity** under `HasRightExpMoments ν` and `0 ≤ β`. -/
theorem integral_sq_restrictedPartitionFn_of_nonneg [DecidableEq V] (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) {A : Set (ℕ → V)}
    (hA : MeasurableSet A) (x : V) :
    ∫ ω, (restrictedPartitionFn κ ν β n A ω x) ^ 2 ∂(polymerEnvMeasure V ν) =
      ∫ p : (ℕ → V) × (ℕ → V), (A ×ˢ A).indicator (fun p ↦ Real.exp (envSecondMomentExp ν β *
          ((Finset.Icc 1 n).filter (fun i ↦ p.1 i = p.2 i)).card)) p
        ∂((markovChainLaw (Measure.dirac x) κ).prod (markovChainLaw (Measure.dirac x) κ)) :=
  integral_sq_restrictedPartitionFn_aux hκ (hν.integrable_exp_of_nonneg hβ)
    (hν.integrable_exp_of_nonneg (by linarith)) n hA x

/-- **Two-replica second-moment identity**: for any measurable path event `A ⊆ (ℕ → V)`,
`𝔼[W_n(A; ω, x)^2]` equals the two-replica expectation of
`1_{A × A}(S, S') * exp(envSecondMomentExp ν β * #{1 ≤ i ≤ n | S_i = S'_i})`. -/
theorem integral_sq_restrictedPartitionFn [DecidableEq V] (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) (β : ℝ) (n : ℕ) {A : Set (ℕ → V)} (hA : MeasurableSet A) (x : V) :
    ∫ ω, (restrictedPartitionFn κ ν β n A ω x) ^ 2 ∂(polymerEnvMeasure V ν) =
      ∫ p : (ℕ → V) × (ℕ → V), (A ×ˢ A).indicator (fun p ↦ Real.exp (envSecondMomentExp ν β *
          ((Finset.Icc 1 n).filter (fun i ↦ p.1 i = p.2 i)).card)) p
        ∂((markovChainLaw (Measure.dirac x) κ).prod (markovChainLaw (Measure.dirac x) κ)) :=
  integral_sq_restrictedPartitionFn_aux hκ (hν β) (hν (2 * β)) n hA x

private lemma quenchedFreeEnergy_le_of_pow_pos_aux (hκ : HasFiniteStepSupport κ)
    (hid : Integrable (fun r : ℝ ↦ r) ν) (β : ℝ)
    (hlog_b : ∀ (n : ℕ) (z : V),
      Integrable (fun ω : PolymerEnv V ↦ Real.log (normalizedPartitionFn κ ν β n ω z))
        (polymerEnvMeasure V ν) ∧
      (n : ℝ) * (β * ∫ r, r ∂ν - envLogMGF ν β) ≤
        ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω z) ∂(polymerEnvMeasure V ν) ∧
      ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω z) ∂(polymerEnvMeasure V ν) ≤ 0)
    {x y : V} {k : ℕ} (hreach : 0 < (κ ^ k) x {y}) :
    quenchedFreeEnergy κ ν β y ≤ quenchedFreeEnergy κ ν β x := by
  classical
  set P := markovChainLaw (Measure.dirac x) κ; obtain ⟨W, hW⟩ := exists_finset_prefix_support hκ x k
  have hP_pos : 0 < P.real {p : ℕ → V | p k = y} := ENNReal.toReal_pos (by
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
    exact hreach.ne') (measure_ne_top P _)
  have ⟨w₀, _, hw₀_pos⟩ : ∃ w₀ ∈ W, 0 < P.real ({p : ℕ → V | p k = y} ∩ pathPrefix k ⁻¹' {w₀}) := by
    by_contra h; push Not at h
    have := sum_prefix_event_weights (A := {p : ℕ → V | p k = y})
      ((measurableSet_singleton y).preimage (measurable_pi_apply k)) x k hW
    linarith [Finset.sum_eq_zero fun w hw ↦ le_antisymm (h w hw) measureReal_nonneg]
  have hw₀_last : w₀ (Fin.last k) = y := by
    obtain ⟨p, hp⟩ : ({p : ℕ → V | p k = y} ∩ pathPrefix k ⁻¹' {w₀}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hw₀_pos
    exact (show p k = w₀ (Fin.last k) from congrFun hp.2 (Fin.last k)).symm.trans hp.1
  let C₀ : Set (ℕ → V) := pathPrefix k ⁻¹' {w₀}; let p₀ : ℝ := P.real C₀
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le hw₀_pos (measureReal_mono Set.inter_subset_right)
  have hC₀_m : MeasurableSet C₀ := (measurableSet_singleton w₀).preimage (measurable_pathPrefix k)
  have hmap_shift : (P.restrict C₀).map (TauCeti.Probability.shift V)^[k] =
      P C₀ • markovChainLaw (Measure.dirac y) κ := by
    have hmk : (P.restrict C₀).map (TauCeti.Probability.shift V)^[k] =
        markovChainLaw ((P.restrict C₀).map fun path : ℕ → V ↦ path k) κ :=
      Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ k
        (measurableSet_singleton w₀)
    rw [hmk, show (P.restrict C₀).map (fun p : ℕ → V ↦ p k) = P C₀ • Measure.dirac y by
        rw [Measure.map_congr (ae_restrict_of_forall_mem hC₀_m fun p hp ↦
          (show p k = w₀ (Fin.last k) from congrFun hp (Fin.last k)).trans hw₀_last),
          Measure.map_const, Measure.restrict_apply_univ],
      Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp, Measure.bind_smul]
    exact (Kernel.measurable _).aemeasurable
  have hstep_ineq : ∀ (n : ℕ) (ω : PolymerEnv V),
      p₀ * prefixBoltzmann ν β k ω w₀ * normalizedPartitionFn κ ν β n (shiftEnvTime k ω) y ≤
        normalizedPartitionFn κ ν β (k + n) ω x := fun n ω ↦ by
    let g : ℕ → PolymerEnv V → (ℕ → V) → ℝ := fun m ω' p ↦ Real.exp
      (β * (∑ i ∈ Finset.Icc 1 m, ω' i (p i)) - (m : ℝ) * envLogMGF ν β)
    have hsplit : ∀ p ∈ C₀, g (k + n) ω p = prefixBoltzmann ν β k ω w₀ *
        g n (shiftEnvTime k ω) ((TauCeti.Probability.shift V)^[k] p) := fun p hp ↦ by
      have h1 : ∑ i ∈ Finset.Icc 1 (k + n), ω i (p i) = (∑ i : Fin k, ω (i.1 + 1) (w₀ i.succ)) +
          ∑ i ∈ Finset.Icc 1 n, (shiftEnvTime k ω) i (((TauCeti.Probability.shift V)^[k] p) i) := by
        rw [← sum_fin_succ_eq_sum_Icc, Fin.sum_univ_add, ← sum_fin_succ_eq_sum_Icc]; congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.val_castAdd,
            show p (i.1 + 1) = w₀ i.succ by simpa [pathPrefix] using congrFun hp i.succ]
        · exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [Fin.val_natAdd, shiftEnvTime_apply, TauCeti.Probability.shift_iterate_apply,
              show i.1 + 1 + k = k + i.1 + 1 by omega]
      dsimp only [g, prefixBoltzmann]; rw [h1, ← Real.exp_add]; congr 1; push_cast; ring
    have hint_gkn : Integrable (g (k + n) ω) P := by
      obtain ⟨Wkn, hWkn⟩ := exists_finset_prefix_support hκ x (k + n)
      refine (integrable_const (∑ w ∈ Wkn, prefixBoltzmann ν β (k + n) ω w)).mono'
        (measurable_boltzmannPath ν β (k + n) ω).aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr hWkn] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← prefixBoltzmann_pathPrefix]
      exact Finset.single_le_sum (f := fun w ↦ prefixBoltzmann ν β (k + n) ω w)
        (fun _ _ ↦ Real.exp_nonneg _) (by simpa using hp)
    calc p₀ * prefixBoltzmann ν β k ω w₀ * normalizedPartitionFn κ ν β n (shiftEnvTime k ω) y
        = prefixBoltzmann ν β k ω w₀ *
            ∫ p in C₀, g n (shiftEnvTime k ω) ((TauCeti.Probability.shift V)^[k] p) ∂P := by
          have heq := integral_map (μ := P.restrict C₀)
            (TauCeti.Probability.measurable_shift_iterate k).aemeasurable
            (measurable_boltzmannPath ν β n (shiftEnvTime k ω)).aestronglyMeasurable
          rw [hmap_shift, integral_smul_measure, smul_eq_mul] at heq
          rw [← heq]; simp [normalizedPartitionFn, restrictedPartitionFn, p₀, measureReal_def]; ring
      _ = ∫ p in C₀, g (k + n) ω p ∂P := by
          rw [← integral_const_mul]; exact setIntegral_congr_fun hC₀_m fun p hp ↦ (hsplit p hp).symm
      _ ≤ normalizedPartitionFn κ ν β (k + n) ω x := by
          simpa [normalizedPartitionFn, restrictedPartitionFn, g] using
            setIntegral_le_integral hint_gkn (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
  let c₀ : ℝ := Real.log p₀ + (k : ℝ) * (β * ∫ r, r ∂ν - envLogMGF ν β)
  have hint_ineq : ∀ n : ℕ,
      c₀ + ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω y) ∂(polymerEnvMeasure V ν) ≤
        ∫ ω, Real.log (normalizedPartitionFn κ ν β (k + n) ω x) ∂(polymerEnvMeasure V ν) := by
    intro n
    obtain ⟨hH_int, hH_mean⟩ := integrable_and_integral_prefixLogBoltzmann hid β k w₀
    obtain ⟨hlog_s_int, hlog_s_mean⟩ := integrable_and_integral_comp_of_map
      (measurable_shiftEnvTime k) (measurePreserving_shiftEnvTime V ν k).map_eq (hlog_b n y).1
    have hadd1 : Integrable (fun ω : PolymerEnv V ↦ Real.log p₀ +
        (β * (∑ i : Fin k, ω (i.1 + 1) (w₀ i.succ)) - (k : ℝ) * envLogMGF ν β))
        (polymerEnvMeasure V ν) := (integrable_const (Real.log p₀)).add hH_int
    have hmono := integral_mono (hadd1.add hlog_s_int) (hlog_b (k + n) x).1 fun ω ↦ by
      have hpW := normalizedPartitionFn_pos hκ ν β n (shiftEnvTime k ω) y
      have h1 := Real.log_le_log (mul_pos (mul_pos hp₀_pos (Real.exp_pos _)) hpW) (hstep_ineq n ω)
      rwa [Real.log_mul (mul_pos hp₀_pos (Real.exp_pos _)).ne' hpW.ne',
        Real.log_mul hp₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    simp only [Pi.add_apply] at hmono
    rwa [integral_add hadd1 hlog_s_int, integral_add (integrable_const (Real.log p₀)) hH_int,
      integral_const, probReal_univ, one_smul, hH_mean, hlog_s_mean] at hmono
  let a : ℕ → ℝ := fun n ↦
    (n : ℝ)⁻¹ * ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω y) ∂(polymerEnvMeasure V ν)
  let b : ℕ → ℝ := fun n ↦
    (n : ℝ)⁻¹ * ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν)
  change limsup a atTop ≤ limsup b atTop
  refine le_of_forall_pos_le_add fun ε hε ↦
    limsup_le_of_le (isCoboundedUnder_avg_log_normalizedPartitionFn_aux (κ := κ) β y fun n ↦
      (hlog_b n y).2.1) ?_
  have hb_shift : ∀ᶠ n : ℕ in atTop, b (n + k) < limsup b atTop + ε / 2 :=
    (tendsto_add_atTop_nat k).eventually (eventually_lt_of_limsup_lt
      (b := limsup b atTop + ε / 2) (by linarith) ⟨0, by
        simp only [eventually_map]; exact Eventually.of_forall fun n ↦
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg n)) (hlog_b n x).2.2⟩)
  have hc_ev : ∀ᶠ n : ℕ in atTop, -(ε / 2) ≤ ((n + k : ℕ) : ℝ)⁻¹ * c₀ :=
    (show Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ)⁻¹ * c₀) atTop (𝓝 0) by
      simpa only [zero_mul, Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k))).mul_const c₀).eventually
      (Ici_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 1, hb_shift, hc_ev] with n hn hb_lt hc_ge
  rw [Nat.add_comm n k] at hb_lt hc_ge
  have hinv_le : ((k + n : ℕ) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_add_left n k)
  have hdiv := mul_le_mul_of_nonneg_left (hint_ineq n) (inv_nonneg.mpr (Nat.cast_nonneg (k + n)))
  rw [mul_add] at hdiv; dsimp [a, b] at hb_lt ⊢
  nlinarith [mul_le_mul_of_nonpos_right hinv_le (hlog_b n y).2.2]

/-- **Starting-point comparison (one-sided)** under `HasRightExpMoments ν` and `0 ≤ β`. -/
theorem quenchedFreeEnergy_le_of_pow_pos_of_nonneg (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) {x y : V} {k : ℕ}
    (hreach : 0 < (κ ^ k) x {y}) :
    quenchedFreeEnergy κ ν β y ≤ quenchedFreeEnergy κ ν β x :=
  quenchedFreeEnergy_le_of_pow_pos_aux hκ (integrable_id_of_hasRightExpMoments hν) β
    (fun n z ↦ integrable_and_bounds_log_normalizedPartitionFn_of_nonneg hκ hν hβ n z) hreach

/-- **Starting-point comparison (one-sided)**: if `0 < (κ ^ k) x {y}` then
`quenchedFreeEnergy κ ν β y ≤ quenchedFreeEnergy κ ν β x`. -/
theorem quenchedFreeEnergy_le_of_pow_pos (hκ : HasFiniteStepSupport κ) (hν : HasAllExpMoments ν)
    (β : ℝ) {x y : V} {k : ℕ} (hreach : 0 < (κ ^ k) x {y}) :
    quenchedFreeEnergy κ ν β y ≤ quenchedFreeEnergy κ ν β x :=
  quenchedFreeEnergy_le_of_pow_pos_aux hκ (integrable_id_of_hasAllExpMoments hν) β
    (fun n z ↦ integrable_and_bounds_log_normalizedPartitionFn hκ hν β n z) hreach

/-- **Starting-point invariance of quenched free energy** under `HasRightExpMoments ν`
and `0 ≤ β`. -/
theorem quenchedFreeEnergy_eq_of_communicates_of_nonneg (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) {x y : V} {k m : ℕ}
    (hxy : 0 < (κ ^ k) x {y}) (hyx : 0 < (κ ^ m) y {x}) :
    quenchedFreeEnergy κ ν β x = quenchedFreeEnergy κ ν β y :=
  le_antisymm (quenchedFreeEnergy_le_of_pow_pos_of_nonneg hκ hν hβ hyx)
    (quenchedFreeEnergy_le_of_pow_pos_of_nonneg hκ hν hβ hxy)

/-- **Starting-point invariance of quenched free energy**: communicating starting states have
equal quenched free energy. -/
theorem quenchedFreeEnergy_eq_of_communicates (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) (β : ℝ) {x y : V} {k m : ℕ}
    (hxy : 0 < (κ ^ k) x {y}) (hyx : 0 < (κ ^ m) y {x}) :
    quenchedFreeEnergy κ ν β x = quenchedFreeEnergy κ ν β y :=
  le_antisymm (quenchedFreeEnergy_le_of_pow_pos hκ hν β hyx)
    (quenchedFreeEnergy_le_of_pow_pos hκ hν β hxy)
/-- Very strong disorder is invariant between communicating starting states (`0 ≤ β`). -/
theorem isVeryStrongDisorder_iff_of_communicates_of_nonneg (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) {x y : V} {k m : ℕ}
    (hxy : 0 < (κ ^ k) x {y}) (hyx : 0 < (κ ^ m) y {x}) :
    IsVeryStrongDisorder κ ν β x ↔ IsVeryStrongDisorder κ ν β y := by
  simp only [isVeryStrongDisorder_iff,
    quenchedFreeEnergy_eq_of_communicates_of_nonneg hκ hν hβ hxy hyx]
/-- Very strong disorder is invariant between communicating starting states. -/
theorem isVeryStrongDisorder_iff_of_communicates (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) (β : ℝ) {x y : V} {k m : ℕ}
    (hxy : 0 < (κ ^ k) x {y}) (hyx : 0 < (κ ^ m) y {x}) :
    IsVeryStrongDisorder κ ν β x ↔ IsVeryStrongDisorder κ ν β y := by
  simp only [isVeryStrongDisorder_iff, quenchedFreeEnergy_eq_of_communicates hκ hν β hxy hyx]
/-- The very strong disorder critical point is invariant between communicating starting states
under `HasRightExpMoments ν`. -/
theorem veryStrongCriticalBeta_eq_of_communicates_of_right (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {x y : V} {k m : ℕ}
    (hxy : 0 < (κ ^ k) x {y}) (hyx : 0 < (κ ^ m) y {x}) :
    veryStrongCriticalBeta κ ν x = veryStrongCriticalBeta κ ν y := by
  rw [veryStrongCriticalBeta_def, veryStrongCriticalBeta_def]
  congr 1; ext β; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hβ ↦
    isVeryStrongDisorder_iff_of_communicates_of_nonneg hκ hν hβ hxy hyx
/-- The very strong disorder critical point is invariant between communicating starting states. -/
theorem veryStrongCriticalBeta_eq_of_communicates (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) {x y : V} {k m : ℕ}
    (hxy : 0 < (κ ^ k) x {y}) (hyx : 0 < (κ ^ m) y {x}) :
    veryStrongCriticalBeta κ ν x = veryStrongCriticalBeta κ ν y :=
  veryStrongCriticalBeta_eq_of_communicates_of_right hκ hν.hasRightExpMoments hxy hyx

private lemma quenchedFreeEnergy_le_of_boundedStepSupport_aux {D : ℕ} (hD : 1 ≤ D)
    (hκ : HasBoundedStepSupport κ D) {β : ℝ} (x : V)
    (hνhalf : Integrable (fun r : ℝ ↦ Real.exp ((1 / 2 * β) * r)) ν)
    (hlog_b : ∀ n : ℕ,
      Integrable (fun ω : PolymerEnv V ↦ Real.log (normalizedPartitionFn κ ν β n ω x))
        (polymerEnvMeasure V ν) ∧
      (n : ℝ) * (β * ∫ r, r ∂ν - envLogMGF ν β) ≤
        ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) ∧
      ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) ≤ 0) :
    quenchedFreeEnergy κ ν β x ≤ Real.log (D : ℝ) - envSecondMomentExp ν (β / 2) := by
  classical
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfin := hκ.hasFiniteStepSupport
  refine limsup_le_of_le (isCoboundedUnder_avg_log_normalizedPartitionFn_aux (κ := κ) β x fun n ↦
    (hlog_b n).2.1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨W, hWcard, hW⟩ := exists_finset_prefix_support_card_le hD hκ x n
  let p : (Fin (n + 1) → V) → ℝ :=
    fun w ↦ (markovChainLaw (Measure.dirac x) κ).real (pathPrefix n ⁻¹' {w})
  have hp_sum : ∑ w ∈ W, p w = 1 := by
    simpa [p, probReal_univ] using sum_prefix_event_weights MeasurableSet.univ x n hW
  have hpt_sqrt : ∀ ω : PolymerEnv V, Real.sqrt (normalizedPartitionFn κ ν β n ω x) ≤
      ∑ w ∈ W, Real.sqrt (p w) * Real.exp ((1 / 2 : ℝ) *
        (β * (∑ i : Fin n, ω (i.1 + 1) (w i.succ)) - (n : ℝ) * envLogMGF ν β)) := fun ω ↦ by
    rw [show normalizedPartitionFn κ ν β n ω x = ∑ w ∈ W, p w * prefixBoltzmann ν β n ω w from by
      simpa [normalizedPartitionFn_def, p] using
        restrictedPartitionFn_eq_sum_of_support ν β n MeasurableSet.univ ω x hW]
    have hnn : ∀ u, 0 ≤ p u * prefixBoltzmann ν β n ω u := fun _ ↦
      mul_nonneg measureReal_nonneg (Real.exp_nonneg _)
    refine (Finset.induction_on W (by simp) fun w s hw ih ↦ by
      rw [Finset.sum_insert hw, Finset.sum_insert hw]
      refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩).trans (add_le_add le_rfl ih)
      rw [add_sq, Real.sq_sqrt (hnn w), Real.sq_sqrt (Finset.sum_nonneg fun u _ ↦ hnn u)]
      nlinarith [Real.sqrt_nonneg (p w * prefixBoltzmann ν β n ω w),
        Real.sqrt_nonneg (∑ u ∈ s, p u * prefixBoltzmann ν β n ω u)] :
      Real.sqrt (∑ w ∈ W, p w * prefixBoltzmann ν β n ω w) ≤
        ∑ w ∈ W, Real.sqrt (p w * prefixBoltzmann ν β n ω w)).trans_eq
      (Finset.sum_congr rfl fun w _ ↦ by
        rw [Real.sqrt_mul measureReal_nonneg, prefixBoltzmann,
          ← Real.sqrt_sq (Real.exp_nonneg ((1 / 2 : ℝ) * _)), ← Real.exp_nat_mul]
        congr 3; push_cast; ring)
  have hfac := fun w : Fin (n + 1) → V ↦
    integrable_and_integral_prefixBoltzmann_pow (c := 1 / 2) hνhalf n w
  have hdom_int := integrable_finsetSum W fun w _ ↦ (hfac w).1.const_mul (Real.sqrt (p w))
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (normalizedPartitionFn κ ν β n ω x))
      (polymerEnvMeasure V ν) :=
    hdom_int.mono' (Real.continuous_sqrt.measurable.comp
      (measurable_normalizedPartitionFn hfin ν β n x)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hpt_sqrt ω)
  have hcs_w : ∑ w ∈ W, Real.sqrt (p w) ≤ Real.sqrt ((D : ℝ) ^ n) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun w ↦ Real.sqrt (p w)) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
    rw [show ∑ w ∈ W, Real.sqrt (p w) ^ 2 = 1 from
      (Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt measureReal_nonneg).trans hp_sum, one_mul] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans (by exact_mod_cast hWcard))
  let θ : ℝ := (n : ℝ) * (Real.log (D : ℝ) / 2 - envSecondMomentExp ν (β / 2) / 2)
  have hint_sqrt_le : ∫ ω, Real.sqrt (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) ≤
      Real.exp θ := by
    have h1 := integral_mono hsqrt_int hdom_int hpt_sqrt
    rw [integral_finsetSum W fun w _ ↦ (hfac w).1.const_mul _,
      Finset.sum_congr rfl fun w _ ↦ by rw [integral_const_mul, (hfac w).2], ← Finset.sum_mul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right hcs_w (Real.exp_nonneg _)).trans_eq ?_)
    rw [show Real.sqrt ((D : ℝ) ^ n) = Real.exp ((n : ℝ) * (Real.log (D : ℝ) / 2)) from by
        rw [← Real.sqrt_sq (Real.exp_nonneg _), ← Real.exp_nat_mul]; congr 1
        rw [← Real.exp_log (pow_pos hD_pos n), Real.log_pow]; congr 1; push_cast; ring,
      show envLogMGF ν (1 / 2 * β) - 1 / 2 * envLogMGF ν β = -(envSecondMomentExp ν (β / 2) / 2) by
        rw [envSecondMomentExp_def, show 2 * (β / 2) = β by ring, show 1 / 2 * β = β / 2 by ring]
        ring, ← Real.exp_add]
    congr 1; dsimp [θ]; ring
  have hmono := integral_mono ((hlog_b n).1.div_const 2)
    ((hsqrt_int.div_const (Real.exp θ)).add (integrable_const (θ - 1))) fun ω ↦ by
      simp only [Pi.add_apply]
      have hpos := normalizedPartitionFn_pos hfin ν β n ω x
      have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hpos) (Real.exp_pos θ))
      rw [Real.log_div (Real.sqrt_pos.mpr hpos).ne' (Real.exp_pos θ).ne',
        Real.log_sqrt hpos.le, Real.log_exp] at h; linarith
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hsqrt_int.div_const _) (integrable_const _), integral_div, integral_div,
    integral_const, probReal_univ, one_smul] at hmono
  have hdiv := (div_le_one (Real.exp_pos θ)).mpr hint_sqrt_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_le_mul_iff_right₀ hn_pos, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  dsimp [θ] at hmono; linarith

/-- **Quantitative fractional-moment upper bound** under `HasRightExpMoments ν` and `0 ≤ β`. -/
theorem quenchedFreeEnergy_le_of_boundedStepSupport_of_nonneg {D : ℕ} (hD : 1 ≤ D)
    (hκ : HasBoundedStepSupport κ D) (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) (x : V) :
    quenchedFreeEnergy κ ν β x ≤ Real.log (D : ℝ) - envSecondMomentExp ν (β / 2) :=
  quenchedFreeEnergy_le_of_boundedStepSupport_aux hD hκ x
    (hν.integrable_exp_of_nonneg (by linarith)) fun n ↦
      integrable_and_bounds_log_normalizedPartitionFn_of_nonneg hκ.hasFiniteStepSupport hν hβ n x

/-- **Quantitative fractional-moment upper bound**: under `HasBoundedStepSupport κ D` (`1 ≤ D`),
`quenchedFreeEnergy κ ν β x ≤ log D - envSecondMomentExp ν (β / 2)`. -/
theorem quenchedFreeEnergy_le_of_boundedStepSupport {D : ℕ} (hD : 1 ≤ D)
    (hκ : HasBoundedStepSupport κ D) (hν : HasAllExpMoments ν) (β : ℝ) (x : V) :
    quenchedFreeEnergy κ ν β x ≤ Real.log (D : ℝ) - envSecondMomentExp ν (β / 2) :=
  quenchedFreeEnergy_le_of_boundedStepSupport_aux hD hκ x (hν (1 / 2 * β)) fun n ↦
    integrable_and_bounds_log_normalizedPartitionFn hκ.hasFiniteStepSupport hν β n x

/-- **High-`β` very strong disorder** under `HasRightExpMoments ν` and `IsUnboundedAbove ν`. -/
theorem exists_veryStrongDisorder_of_boundedStepSupport_of_right {D : ℕ} (hD : 1 ≤ D)
    (hκ : HasBoundedStepSupport κ D) (hν : HasRightExpMoments ν) (hunb : IsUnboundedAbove ν)
    (x : V) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ (∀ β : ℝ, β₀ ≤ β → IsVeryStrongDisorder κ ν β x) ∧
      veryStrongCriticalBeta κ ν x ≤ β₀ := by
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp (tendsto_envSecondMomentExp_atTop_of_right hν hunb)
    (Real.log (D : ℝ) + 1)
  have hall : ∀ β : ℝ, max 0 (2 * M) ≤ β → IsVeryStrongDisorder κ ν β x := fun β hβ ↦ by
    have hβ0 : 0 ≤ β := (le_max_left 0 (2 * M)).trans hβ
    have := quenchedFreeEnergy_le_of_boundedStepSupport_of_nonneg hD hκ hν hβ0 x
    have := hM (β / 2) (by linarith [(le_max_right 0 (2 * M)).trans hβ])
    rw [isVeryStrongDisorder_iff]; linarith
  exact ⟨max 0 (2 * M), le_max_left 0 _, hall,
    veryStrongCriticalBeta_le_of_isVeryStrongDisorder κ ν (le_max_left 0 _) (hall _ le_rfl)⟩

/-- **High-`β` very strong disorder**: under `HasBoundedStepSupport κ D`
(`1 ≤ D`), `HasAllExpMoments ν`, and `IsUnboundedAbove ν`, there exists `β₀ ≥ 0` such that
`IsVeryStrongDisorder κ ν β x` holds for every `β ≥ β₀` and `veryStrongCriticalBeta κ ν x ≤ β₀`. -/
theorem exists_veryStrongDisorder_of_boundedStepSupport {D : ℕ} (hD : 1 ≤ D)
    (hκ : HasBoundedStepSupport κ D) (hν : HasAllExpMoments ν) (hunb : IsUnboundedAbove ν)
    (x : V) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ (∀ β : ℝ, β₀ ≤ β → IsVeryStrongDisorder κ ν β x) ∧
      veryStrongCriticalBeta κ ν x ≤ β₀ :=
  exists_veryStrongDisorder_of_boundedStepSupport_of_right hD hκ hν.hasRightExpMoments hunb x

end FiniteSupportTheorems

/-- Non-vacuity witness: the uniform two-state Markov kernel on `Bool` with standard Gaussian
environment `gaussianReal 0 1` satisfies `HasBoundedStepSupport κ 2`, `HasAllExpMoments`,
`IsUnboundedAbove`, state communication, and high-`β` very strong disorder. -/
private theorem exists_nontrivial_directedPolymer_witness :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      HasBoundedStepSupport κ 2 ∧ HasAllExpMoments ν ∧ IsUnboundedAbove ν ∧
      (∀ x y : Bool, 0 < (κ ^ 1) x {y}) ∧
      ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β ≥ β₀, IsVeryStrongDisorder κ ν β true := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let κ : Kernel Bool Bool := Kernel.const Bool μ
  have hκ_bdd : HasBoundedStepSupport κ 2 := fun _ ↦
    ⟨Finset.univ, by decide, by rw [Finset.coe_univ, Set.compl_univ, measure_empty]⟩
  have hν_exp : HasAllExpMoments (gaussianReal 0 1) := fun β ↦ integrable_exp_mul_gaussianReal β
  have hν_unb : IsUnboundedAbove (gaussianReal 0 1) := fun M hzero ↦ by
    rw [gaussianReal_apply 0 one_ne_zero (Set.Ioi M),
      lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)] at hzero
    have h := hzero.mono fun r hr ↦ (gaussianPDF_pos 0 one_ne_zero r).ne' hr
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
      Real.volume_Ioi] at h; exact ENNReal.top_ne_zero h
  have hreach : ∀ x y : Bool, 0 < (κ ^ 1) x {y} := fun _ y ↦ by
    rw [pow_one]; cases y <;> simp [κ, μ, Measure.dirac_apply' _ (measurableSet_singleton _)]
  obtain ⟨β₀, hβ₀_nn, hall, _⟩ :=
    exists_veryStrongDisorder_of_boundedStepSupport (by omega : 1 ≤ 2) hκ_bdd hν_exp hν_unb true
  exact ⟨κ, inferInstance, gaussianReal 0 1, inferInstance, hκ_bdd, hν_exp, hν_unb, hreach,
    β₀, hβ₀_nn, hall⟩

private lemma geom_half_succ_tsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  rw [show (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k by
    ext k; rw [pow_succ']]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma isProbabilityMeasure_geom_dirac (pts : ℕ → ℝ) :
    IsProbabilityMeasure (Measure.sum fun k : ℕ ↦
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac (pts k)) := by
  refine ⟨?_⟩
  simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (by simpa [pow_succ'] using (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)),
    geom_half_succ_tsum, ENNReal.ofReal_one]

private lemma integrable_exp_geom_dirac_of_le {c : ℝ} {pts : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hc : ∀ k : ℕ, Real.exp (c * pts k) ≤ 2 * (2 * r) ^ k) :
    Integrable (fun x : ℝ ↦ Real.exp (c * x))
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac (pts k)) := by
  refine ⟨(Real.continuous_exp.comp (continuous_const_mul c)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
  have hle : ∀ k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * ‖Real.exp (c * pts k)‖ₑ ≤
      ENNReal.ofReal (r ^ k) := fun k ↦ by
    rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 / 2 : ℝ) ^ (k + 1) * Real.exp (c * pts k)
        ≤ (1 / 2 : ℝ) ^ (k + 1) * (2 * (2 * r) ^ k) :=
          mul_le_mul_of_nonneg_left (hc k) (by positivity)
      _ = r ^ k := by
          rw [pow_succ', mul_pow]
          calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (2 * (2 ^ k * r ^ k))
              = ((1 / 2 : ℝ) * 2) * (((1 / 2 : ℝ) * 2) ^ k * r ^ k) := by rw [mul_pow]; ring
            _ = r ^ k := by norm_num
  calc ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * ‖Real.exp (c * pts k)‖ₑ
      ≤ ∑' k : ℕ, ENNReal.ofReal (r ^ k) := tsum_le_tsum hle
    _ = ENNReal.ofReal (∑' k : ℕ, r ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hr0 k)
          (summable_geometric_of_lt_one hr0 hr1)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma not_integrable_exp_geom_dirac {c : ℝ} {pts : ℕ → ℝ}
    (hc : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) ≤ Real.exp (c * pts k)) :
    ¬ Integrable (fun r : ℝ ↦ Real.exp (c * r))
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac (pts k)) := by
  intro hint
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  simp only [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac] at hfin
  have hge1 : ∀ k : ℕ,
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * ‖Real.exp (c * pts k)‖ₑ := fun k ↦ by
    rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.one_le_ofReal.mpr ?_
    calc (1 : ℝ) = (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) * Real.exp (c * pts k) :=
          mul_le_mul_of_nonneg_left (hc k) (by positivity)
  have htop : (⊤ : ℝ≥0∞) ≤
      ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * ‖Real.exp (c * pts k)‖ₑ := by
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)]
    exact tsum_le_tsum hge1
  exact not_lt_of_ge htop hfin

/-- Separating witness: the shifted negative geometric law
`∑_{k ≥ 0} 2^{-(k+1)} δ_{-(k+1) * log 2}` satisfies `HasRightExpMoments` (finite `∫ exp (β * r) dν`
for all `β ≥ -1 / 2`) while failing `HasAllExpMoments` (divergent `∫ exp (-r) dν`). -/
theorem exists_hasRightExpMoments_not_hasAllExpMoments :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      HasRightExpMoments ν ∧ ¬ HasAllExpMoments ν := by
  let pts : ℕ → ℝ := fun k ↦ -((k + 1 : ℝ) * Real.log 2)
  let ν : Measure ℝ :=
    Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac (pts k)
  refine ⟨ν, isProbabilityMeasure_geom_dirac pts, ?_, fun hall ↦
    not_integrable_exp_geom_dirac (c := -1) (pts := pts) (fun k ↦ by
      dsimp [pts]
      rw [show (-1 : ℝ) * -((k + 1 : ℝ) * Real.log 2) = (((k + 1 : ℕ) : ℝ) * Real.log 2) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log zero_lt_two]) (hall (-1))⟩
  refine ⟨1 / 2, by norm_num, fun β hβ ↦ ?_⟩
  have h12 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  have hlt1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  refine integrable_exp_geom_dirac_of_le (r := 1 / Real.sqrt 2) h12 hlt1 fun k ↦ ?_
  have hexp_le : Real.exp (β * pts k) ≤ Real.exp (-(1 / 2 : ℝ) * pts k) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hβ (by
      dsimp [pts]; nlinarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]))
  refine hexp_le.trans ?_
  have hmul : -(1 / 2 : ℝ) * pts k =
      Real.log 2 / 2 + ((k : ℝ) * Real.log (2 / Real.sqrt 2)) := by
    dsimp [pts]
    rw [Real.log_div two_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne',
      Real.log_sqrt zero_le_two]
    ring
  rw [hmul, Real.exp_add, ← Real.log_sqrt zero_le_two, Real.exp_log (Real.sqrt_pos.mpr zero_lt_two),
    show (k : ℝ) * Real.log (2 / Real.sqrt 2) =
      ((k : ℕ) : ℝ) * Real.log (2 * (1 / Real.sqrt 2)) by rw [mul_one_div],
    Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
  exact mul_le_mul_of_nonneg_right hsq2 (by positivity)

/-- Negative witness: the discrete law `∑_{k ≥ 0} 2^{-(k+1)} δ_{(k+1) * log 2}` fails
`HasRightExpMoments` since `∫ exp r dν = ∞`. -/
theorem exists_not_hasRightExpMoments :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ¬ HasRightExpMoments ν := by
  let pts : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) * Real.log 2
  refine ⟨_, isProbabilityMeasure_geom_dirac pts, fun hright ↦ ?_⟩
  exact not_integrable_exp_geom_dirac (c := 1) (pts := pts) (fun k ↦ by
    dsimp [pts]
    rw [one_mul, show (k + 1 : ℝ) * Real.log 2 = ((k + 1 : ℕ) : ℝ) * Real.log 2 by
      push_cast; rfl, Real.exp_nat_mul, Real.exp_log zero_lt_two])
    (hright.integrable_exp_of_nonneg zero_le_one)

end PartitionTheorems
end PaperLib.ProbabilityTheory
