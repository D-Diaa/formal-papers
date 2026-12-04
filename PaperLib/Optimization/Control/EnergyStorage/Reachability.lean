/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.EnergyStorage.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Reachable State Envelopes and Dynamic Programming for Energy Storage

Closed-form lower and upper reachable state envelopes, semigroup composition laws, constructive
attainment of the entire reachable terminal interval via net-rate convex combinations, and
fixed-endpoint splicing and Bellman splitting theorems for discrete-time energy storage schedules,
all proved under standard Lean axioms.

## Main definitions

* `EnergyStorage.minReachableFrom`, `EnergyStorage.maxReachableFrom`: closed-form lower and upper
  reachable state envelopes after `T` steps from an initial state `s0`.
* `EnergyStorage.minReachable`, `EnergyStorage.maxReachable`: lower and upper reachable state
  envelopes from `dev.sInit`.
* `EnergyStorage.minReachableNetRate`, `EnergyStorage.maxReachableNetRate`: greedy net-rate
  profiles steering `Schedule.ofNetRate` along the lower and upper reachable envelopes.
* `EnergyStorage.Schedule.suffix`: extraction of the `T₂`-step suffix of a `(T₁ + T₂)`-step
  schedule.

## Main results

* `EnergyStorage.minReachableFrom_le_maxReachableFrom`, `EnergyStorage.minReachableFrom_le_state`,
  `EnergyStorage.state_le_maxReachableFrom`: envelope ordering and trajectory containment for every
  feasible schedule.
* `EnergyStorage.minReachableFrom_add`, `EnergyStorage.maxReachableFrom_add`,
  `EnergyStorage.minReachable_add`, `EnergyStorage.maxReachable_add`: semigroup composition laws
  for the lower and upper reachable envelopes.
* `EnergyStorage.exists_isFeasibleFrom_state_eq_of_mem_Icc`,
  `EnergyStorage.mem_Icc_reachable_iff_exists_isFeasibleFrom`,
  `EnergyStorage.mem_Icc_reachable_iff_exists_isFeasible`: constructive attainment and exact
  closed-interval characterization of reachable terminal states.
* `EnergyStorage.isFeasibleFrom_splice_fixedEnd`, `EnergyStorage.isMaxOn_splice_fixedMid`,
  `EnergyStorage.isMaxOn_splice_fixedEnd`, `EnergyStorage.isMaxOn_splice_of_bellman`,
  `EnergyStorage.exists_split_isMaxOn_fixedEnd`: fixed-endpoint splicing and Bellman splitting
  and recombination theorems.

## References

* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
* L. Grüne and J. Pannek, *Nonlinear Model Predictive Control*, Springer, 2017,
  doi:10.1007/978-3-319-46024-6.
* P. M. van de Ven, N. Hegde, L. Massoulié, and T. Salonidis, *Optimal Control of End-User Energy
  Storage*, IEEE Transactions on Smart Grid 4 (2013), 789–797, doi:10.1109/tsg.2012.2232943.
* R. Bellman, *The theory of dynamic programming*, Bull. Amer. Math. Soc. 60 (1954), 503–515,
  doi:10.1090/s0002-9904-1954-09848-8.

## Tags

energy storage, reachable set, dynamic programming, Bellman principle, optimal control
-/

public section

namespace EnergyStorage

/-! ### Reachable state envelopes -/

/-- Minimum reachable stored energy after `T` steps starting from initial state `s0`. -/
@[expose] noncomputable def minReachableFrom (dev : Device) (s0 : ℝ) (T : ℕ) : ℝ :=
  max dev.sMin (dev.rho ^ T * s0 -
    dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) * (1 / dev.etaDischarge) * dev.pDischargeMax)

/-- Definitional equation unfolding `minReachableFrom`. -/
theorem minReachableFrom_def (dev : Device) (s0 : ℝ) (T : ℕ) :
    minReachableFrom dev s0 T = max dev.sMin (dev.rho ^ T * s0 -
      dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) *
        (1 / dev.etaDischarge) * dev.pDischargeMax) := rfl

/-- Maximum reachable stored energy after `T` steps starting from initial state `s0`. -/
@[expose] noncomputable def maxReachableFrom (dev : Device) (s0 : ℝ) (T : ℕ) : ℝ :=
  min dev.sMax (dev.rho ^ T * s0 +
    dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) * dev.etaCharge * dev.pChargeMax)

/-- Definitional equation unfolding `maxReachableFrom`. -/
theorem maxReachableFrom_def (dev : Device) (s0 : ℝ) (T : ℕ) :
    maxReachableFrom dev s0 T = min dev.sMax (dev.rho ^ T * s0 +
      dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) * dev.etaCharge * dev.pChargeMax) := rfl

/-- Minimum reachable stored energy after `T` steps starting from `dev.sInit`. -/
@[expose] noncomputable def minReachable (dev : Device) (T : ℕ) : ℝ :=
  minReachableFrom dev dev.sInit T

/-- Definitional equation unfolding `minReachable`. -/
theorem minReachable_def (dev : Device) (T : ℕ) :
    minReachable dev T = minReachableFrom dev dev.sInit T := rfl

/-- Maximum reachable stored energy after `T` steps starting from `dev.sInit`. -/
@[expose] noncomputable def maxReachable (dev : Device) (T : ℕ) : ℝ :=
  maxReachableFrom dev dev.sInit T

/-- Definitional equation unfolding `maxReachable`. -/
theorem maxReachable_def (dev : Device) (T : ℕ) :
    maxReachable dev T = maxReachableFrom dev dev.sInit T := rfl

/-- Zero-step lower reachable envelope from `s0`. -/
@[simp, grind =] theorem minReachableFrom_zero (dev : Device) (s0 : ℝ) :
    minReachableFrom dev s0 0 = max dev.sMin s0 := by
  simp [minReachableFrom]

/-- Zero-step upper reachable envelope from `s0`. -/
@[simp, grind =] theorem maxReachableFrom_zero (dev : Device) (s0 : ℝ) :
    maxReachableFrom dev s0 0 = min dev.sMax s0 := by
  simp [maxReachableFrom]

/-- Zero-step lower reachable envelope from `dev.sInit`. -/
@[simp, grind =] theorem minReachable_zero (dev : Device) :
    minReachable dev 0 = max dev.sMin dev.sInit := by
  simp [minReachable]

/-- Zero-step upper reachable envelope from `dev.sInit`. -/
@[simp, grind =] theorem maxReachable_zero (dev : Device) :
    maxReachable dev 0 = min dev.sMax dev.sInit := by
  simp [maxReachable]

/-- Zero-step lower reachable envelope from `s0 ≥ dev.sMin` equals `s0`. -/
theorem minReachableFrom_zero_of_le {dev : Device} {s0 : ℝ} (hs0 : dev.sMin ≤ s0) :
    minReachableFrom dev s0 0 = s0 := by
  simp [hs0]

/-- Zero-step upper reachable envelope from `s0 ≤ dev.sMax` equals `s0`. -/
theorem maxReachableFrom_zero_of_le {dev : Device} {s0 : ℝ} (hs0 : s0 ≤ dev.sMax) :
    maxReachableFrom dev s0 0 = s0 := by
  simp [hs0]

/-- For a valid device, `minReachable dev 0 = dev.sInit`. -/
theorem Device.Valid.minReachable_zero {dev : Device} (hdev : dev.Valid) :
    minReachable dev 0 = dev.sInit := by
  simp [hdev.sMin_le_sInit]

/-- For a valid device, `maxReachable dev 0 = dev.sInit`. -/
theorem Device.Valid.maxReachable_zero {dev : Device} (hdev : dev.Valid) :
    maxReachable dev 0 = dev.sInit := by
  simp [hdev.sInit_le_sMax]

/-- One-step lower reachable envelope from `s0`. -/
theorem minReachableFrom_one (dev : Device) (s0 : ℝ) :
    minReachableFrom dev s0 1 =
      max dev.sMin (dev.rho * s0 - dev.dt * (1 / dev.etaDischarge) * dev.pDischargeMax) := by
  simp [minReachableFrom]

/-- One-step upper reachable envelope from `s0`. -/
theorem maxReachableFrom_one (dev : Device) (s0 : ℝ) :
    maxReachableFrom dev s0 1 =
      min dev.sMax (dev.rho * s0 + dev.dt * dev.etaCharge * dev.pChargeMax) := by
  simp [maxReachableFrom]

/-- Monotonicity of `minReachableFrom` in the initial state `s0` when `0 ≤ dev.rho`. -/
@[gcongr]
theorem minReachableFrom_mono_s0 {dev : Device} (hrho : 0 ≤ dev.rho) {s0 s1 : ℝ}
    (hs : s0 ≤ s1) (T : ℕ) : minReachableFrom dev s0 T ≤ minReachableFrom dev s1 T := by
  simp only [minReachableFrom]
  gcongr

/-- Monotonicity of `maxReachableFrom` in the initial state `s0` when `0 ≤ dev.rho`. -/
@[gcongr]
theorem maxReachableFrom_mono_s0 {dev : Device} (hrho : 0 ≤ dev.rho) {s0 s1 : ℝ}
    (hs : s0 ≤ s1) (T : ℕ) : maxReachableFrom dev s0 T ≤ maxReachableFrom dev s1 T := by
  simp only [maxReachableFrom]
  gcongr

/-! ### Pointwise envelope bounds and feasibility containment -/

/-- The lower reachable envelope is always at least `dev.sMin`. -/
theorem sMin_le_minReachableFrom (dev : Device) (s0 : ℝ) (T : ℕ) :
    dev.sMin ≤ minReachableFrom dev s0 T :=
  le_max_left _ _

/-- The upper reachable envelope never exceeds `dev.sMax`. -/
theorem maxReachableFrom_le_sMax (dev : Device) (s0 : ℝ) (T : ℕ) :
    maxReachableFrom dev s0 T ≤ dev.sMax :=
  min_le_left _ _

private lemma sMin_le_rho_pow_add_charge {dev : Device} (hdev : dev.Valid) (T : ℕ) :
    dev.sMin ≤ dev.rho ^ T * dev.sMin +
      dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) * dev.etaCharge * dev.pChargeMax := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ']
    have hrew : dev.rho ^ (T + 1) * dev.sMin +
        dev.dt * ((∑ t ∈ Finset.range T, dev.rho ^ (t + 1)) + dev.rho ^ 0) *
          dev.etaCharge * dev.pChargeMax =
        dev.rho * (dev.rho ^ T * dev.sMin +
          dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) * dev.etaCharge * dev.pChargeMax) +
          dev.dt * dev.etaCharge * dev.pChargeMax := by
      simp_rw [pow_succ', ← Finset.mul_sum]; ring
    rw [hrew]
    have hstep := mul_le_mul_of_nonneg_left ih hdev.rho_pos.le
    linarith [hdev.sMin_maintainable]

private lemma rho_pow_sub_discharge_le_sMax {dev : Device} (hdev : dev.Valid) (T : ℕ) :
    dev.rho ^ T * dev.sMax - dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) *
      (1 / dev.etaDischarge) * dev.pDischargeMax ≤ dev.sMax := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ']
    have hrew : dev.rho ^ (T + 1) * dev.sMax -
        dev.dt * ((∑ t ∈ Finset.range T, dev.rho ^ (t + 1)) + dev.rho ^ 0) *
          (1 / dev.etaDischarge) * dev.pDischargeMax =
        dev.rho * (dev.rho ^ T * dev.sMax -
          dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) *
            (1 / dev.etaDischarge) * dev.pDischargeMax) -
          (dev.dt / dev.etaDischarge) * dev.pDischargeMax := by
      simp_rw [pow_succ', ← Finset.mul_sum]; ring
    rw [hrew]
    have hstep := mul_le_mul_of_nonneg_left ih hdev.rho_pos.le
    linarith [hdev.sMax_maintainable]

/-- For a valid device and `dev.sMin ≤ s0 ≤ dev.sMax`, the lower reachable envelope does not
exceed the upper reachable envelope. -/
theorem minReachableFrom_le_maxReachableFrom {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0_min : dev.sMin ≤ s0) (hs0_max : s0 ≤ dev.sMax) (T : ℕ) :
    minReachableFrom dev s0 T ≤ maxReachableFrom dev s0 T := by
  simp only [minReachableFrom, maxReachableFrom]
  refine max_le (le_min hdev.sMin_le_sMax ?_) (le_min ?_ ?_)
  · have h1 : dev.rho ^ T * dev.sMin ≤ dev.rho ^ T * s0 :=
      mul_le_mul_of_nonneg_left hs0_min (pow_nonneg hdev.rho_pos.le T)
    linarith [sMin_le_rho_pow_add_charge hdev T]
  · have h1 : dev.rho ^ T * s0 ≤ dev.rho ^ T * dev.sMax :=
      mul_le_mul_of_nonneg_left hs0_max (pow_nonneg hdev.rho_pos.le T)
    linarith [rho_pow_sub_discharge_le_sMax hdev T]
  · have hc : 0 ≤ dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) *
        (1 / dev.etaDischarge) * dev.pDischargeMax :=
      mul_nonneg (mul_nonneg (mul_nonneg hdev.dt_pos.le
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hdev.rho_pos.le _))
        (one_div_nonneg.mpr hdev.etaDischarge_pos.le)) hdev.pDischargeMax_pos.le
    have hd : 0 ≤ dev.dt * (∑ t ∈ Finset.range T, dev.rho ^ t) *
        dev.etaCharge * dev.pChargeMax :=
      mul_nonneg (mul_nonneg (mul_nonneg hdev.dt_pos.le
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hdev.rho_pos.le _))
        hdev.etaCharge_pos.le) hdev.pChargeMax_pos.le
    linarith

/-- For a valid device, `minReachable dev T ≤ maxReachable dev T`. -/
theorem minReachable_le_maxReachable {dev : Device} (hdev : dev.Valid) (T : ℕ) :
    minReachable dev T ≤ maxReachable dev T :=
  minReachableFrom_le_maxReachableFrom hdev hdev.sMin_le_sInit hdev.sInit_le_sMax T

private lemma sum_range_reflect_pow (r : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (n - 1 - k) = ∑ k ∈ Finset.range n, r ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_zero]
    have hcongr : ∑ k ∈ Finset.range n, r ^ (n - (k + 1)) =
        ∑ k ∈ Finset.range n, r ^ (n - 1 - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show n - (k + 1) = n - 1 - k by omega]
    rw [hcongr, ih, add_comm]

/-- Lower reachable envelope bound along any feasible schedule starting from `s0 ≥ dev.sMin`. -/
theorem minReachableFrom_le_state {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0 : dev.sMin ≤ s0) {T : ℕ} {x : Schedule T} (hx : IsFeasibleFrom dev s0 T x)
    (j : ℕ) (hj : j ≤ T) :
    minReachableFrom dev s0 j ≤ x.state ⟨j, Nat.lt_succ_of_le hj⟩ := by
  refine max_le (hx.sMin_le_state_all hs0 ⟨j, Nat.lt_succ_of_le hj⟩) ?_
  rw [state_eq_sum dev x hx.state_succ j hj, hx.state_zero, ← sum_range_reflect_pow dev.rho j]
  have hsum : -(dev.dt * (∑ k ∈ Finset.range j, dev.rho ^ (j - 1 - k)) *
      (1 / dev.etaDischarge) * dev.pDischargeMax) =
      dev.dt * ∑ k ∈ Finset.range j,
        dev.rho ^ (j - 1 - k) * (-(1 / dev.etaDischarge) * dev.pDischargeMax) := by
    have h1 : -(dev.dt * (∑ k ∈ Finset.range j, dev.rho ^ (j - 1 - k)) *
        (1 / dev.etaDischarge) * dev.pDischargeMax) =
        dev.dt * ((∑ k ∈ Finset.range j, dev.rho ^ (j - 1 - k)) *
          (-(1 / dev.etaDischarge) * dev.pDischargeMax)) := by ring
    rw [h1, Finset.sum_mul]
  have hle : ∑ k ∈ Finset.range j,
      dev.rho ^ (j - 1 - k) * (-(1 / dev.etaDischarge) * dev.pDischargeMax) ≤
      ∑ k ∈ Finset.range j, if hk : k < T then dev.rho ^ (j - 1 - k) *
        (dev.etaCharge * x.pCharge ⟨k, hk⟩ - (1 / dev.etaDischarge) * x.pDischarge ⟨k, hk⟩)
      else 0 := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkT : k < T := lt_of_lt_of_le (Finset.mem_range.mp hk) hj
    rw [dite_eq_left hkT]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hdev.rho_pos.le _)
    have hc : 0 ≤ dev.etaCharge * x.pCharge ⟨k, hkT⟩ :=
      mul_nonneg hdev.etaCharge_pos.le (hx.pCharge_nonneg _)
    have hd : (1 / dev.etaDischarge) * x.pDischarge ⟨k, hkT⟩ ≤
        (1 / dev.etaDischarge) * dev.pDischargeMax :=
      mul_le_mul_of_nonneg_left (hx.pDischarge_le_max _)
        (one_div_nonneg.mpr hdev.etaDischarge_pos.le)
    linarith
  have hdt := mul_le_mul_of_nonneg_left hle hdev.dt_pos.le
  linarith

/-- Upper reachable envelope bound along any feasible schedule starting from `s0 ≤ dev.sMax`. -/
theorem state_le_maxReachableFrom {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0 : s0 ≤ dev.sMax) {T : ℕ} {x : Schedule T} (hx : IsFeasibleFrom dev s0 T x)
    (j : ℕ) (hj : j ≤ T) :
    x.state ⟨j, Nat.lt_succ_of_le hj⟩ ≤ maxReachableFrom dev s0 j := by
  refine le_min (hx.state_le_sMax_all hs0 ⟨j, Nat.lt_succ_of_le hj⟩) ?_
  rw [state_eq_sum dev x hx.state_succ j hj, hx.state_zero, ← sum_range_reflect_pow dev.rho j]
  have hsum : dev.dt * (∑ k ∈ Finset.range j, dev.rho ^ (j - 1 - k)) *
      dev.etaCharge * dev.pChargeMax =
      dev.dt * ∑ k ∈ Finset.range j,
        dev.rho ^ (j - 1 - k) * (dev.etaCharge * dev.pChargeMax) := by
    have h1 : dev.dt * (∑ k ∈ Finset.range j, dev.rho ^ (j - 1 - k)) *
        dev.etaCharge * dev.pChargeMax =
        dev.dt * ((∑ k ∈ Finset.range j, dev.rho ^ (j - 1 - k)) *
          (dev.etaCharge * dev.pChargeMax)) := by ring
    rw [h1, Finset.sum_mul]
  have hle : ∑ k ∈ Finset.range j, (if hk : k < T then dev.rho ^ (j - 1 - k) *
      (dev.etaCharge * x.pCharge ⟨k, hk⟩ - (1 / dev.etaDischarge) * x.pDischarge ⟨k, hk⟩)
      else 0) ≤
      ∑ k ∈ Finset.range j, dev.rho ^ (j - 1 - k) * (dev.etaCharge * dev.pChargeMax) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkT : k < T := lt_of_lt_of_le (Finset.mem_range.mp hk) hj
    rw [dite_eq_left hkT]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hdev.rho_pos.le _)
    have hc : dev.etaCharge * x.pCharge ⟨k, hkT⟩ ≤ dev.etaCharge * dev.pChargeMax :=
      mul_le_mul_of_nonneg_left (hx.pCharge_le_max _) hdev.etaCharge_pos.le
    have hd : 0 ≤ (1 / dev.etaDischarge) * x.pDischarge ⟨k, hkT⟩ :=
      mul_nonneg (one_div_nonneg.mpr hdev.etaDischarge_pos.le) (hx.pDischarge_nonneg _)
    linarith
  have hdt := mul_le_mul_of_nonneg_left hle hdev.dt_pos.le
  linarith

/-- Terminal lower reachable envelope bound for any feasible schedule `x : Schedule T`. -/
theorem minReachable_le_state_last {dev : Device} (hdev : dev.Valid) {T : ℕ}
    {x : Schedule T} (hx : IsFeasible dev T x) :
    minReachable dev T ≤ x.state (Fin.last T) :=
  minReachableFrom_le_state hdev hdev.sMin_le_sInit hx T le_rfl

/-- Terminal upper reachable envelope bound for any feasible schedule `x : Schedule T`. -/
theorem state_last_le_maxReachable {dev : Device} (hdev : dev.Valid) {T : ℕ}
    {x : Schedule T} (hx : IsFeasible dev T x) :
    x.state (Fin.last T) ≤ maxReachable dev T :=
  state_le_maxReachableFrom hdev hdev.sInit_le_sMax hx T le_rfl

/-! ### Semigroup composition laws -/

private lemma sum_range_add_pow (r : ℝ) (T₁ T₂ : ℕ) :
    ∑ t ∈ Finset.range (T₁ + T₂), r ^ t =
      r ^ T₂ * (∑ t ∈ Finset.range T₁, r ^ t) + ∑ t ∈ Finset.range T₂, r ^ t := by
  rw [Nat.add_comm T₁ T₂, Finset.sum_range_add, Finset.mul_sum]
  simp_rw [pow_add]
  ring

private lemma one_sub_mul_sum_range_pow (r : ℝ) (T : ℕ) :
    (1 - r) * (∑ t ∈ Finset.range T, r ^ t) = 1 - r ^ T := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma max_affine_semigroup {r b c s0 : ℝ} (hr : 0 ≤ r) (hs0 : b ≤ s0) (T₁ T₂ : ℕ) :
    max b (r ^ T₂ * max b (r ^ T₁ * s0 - c * ∑ t ∈ Finset.range T₁, r ^ t) -
      c * ∑ t ∈ Finset.range T₂, r ^ t) =
      max b (r ^ (T₁ + T₂) * s0 - c * ∑ t ∈ Finset.range (T₁ + T₂), r ^ t) := by
  let S : ℕ → ℝ := fun T ↦ ∑ t ∈ Finset.range T, r ^ t
  have hS_add : S (T₁ + T₂) = r ^ T₂ * S T₁ + S T₂ := sum_range_add_pow r T₁ T₂
  have hr2 : 0 ≤ r ^ T₂ := pow_nonneg hr T₂
  have hrew : r ^ T₂ * max b (r ^ T₁ * s0 - c * S T₁) - c * S T₂ =
      max (r ^ T₂ * b - c * S T₂) (r ^ (T₁ + T₂) * s0 - c * S (T₁ + T₂)) := by
    rw [mul_max_of_nonneg _ _ hr2, sub_eq_add_neg, ← max_add_add_right, ← sub_eq_add_neg,
      ← sub_eq_add_neg]
    congr 1
    rw [pow_add, hS_add]
    ring
  change max b (r ^ T₂ * max b (r ^ T₁ * s0 - c * S T₁) - c * S T₂) =
    max b (r ^ (T₁ + T₂) * s0 - c * S (T₁ + T₂))
  rw [hrew]
  by_cases hle : r ^ T₂ * b - c * S T₂ ≤ b
  · rw [← max_assoc, max_eq_left hle]
  · have hlt : b < r ^ T₂ * b - c * S T₂ := lt_of_not_ge hle
    have hS₁ : 0 ≤ S T₁ := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr _
    have hS₂ : 0 ≤ S T₂ := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr _
    let α : ℝ := (1 - r) * b + c
    have hdiff : ∀ T : ℕ, b - (r ^ T * b - c * S T) = S T * α := fun T ↦ by
      have h1r := one_sub_mul_sum_range_pow r T
      calc b - (r ^ T * b - c * S T)
          = (1 - r ^ T) * b + c * S T := by ring
        _ = ((1 - r) * S T) * b + c * S T := by rw [h1r]
        _ = S T * α := by simp only [α]; ring
    have hα : α ≤ 0 := by
      by_contra hα_pos
      have hprod : 0 ≤ S T₂ * α := mul_nonneg hS₂ (le_of_not_ge hα_pos)
      linarith [hdiff T₂]
    have hprod1 : S T₁ * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS₁ hα
    have hs1 : b ≤ r ^ T₁ * s0 - c * S T₁ := by
      have hm : r ^ T₁ * b ≤ r ^ T₁ * s0 := mul_le_mul_of_nonneg_left hs0 (pow_nonneg hr T₁)
      linarith [hdiff T₁]
    have hAB : r ^ T₂ * b - c * S T₂ ≤ r ^ (T₁ + T₂) * s0 - c * S (T₁ + T₂) := by
      have hm := mul_le_mul_of_nonneg_left hs1 hr2
      rw [pow_add, hS_add]
      linarith
    rw [max_eq_right hAB]

/-- Semigroup composition law for the lower reachable envelope `minReachableFrom` when
`dev.sMin ≤ s0`. -/
theorem minReachableFrom_add {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0 : dev.sMin ≤ s0) (T₁ T₂ : ℕ) :
    minReachableFrom dev (minReachableFrom dev s0 T₁) T₂ =
      minReachableFrom dev s0 (T₁ + T₂) := by
  have h := max_affine_semigroup (c := dev.dt * (1 / dev.etaDischarge) * dev.pDischargeMax)
    hdev.rho_pos.le hs0 T₁ T₂
  simp only [minReachableFrom]
  convert h using 2 <;> ring

/-- Semigroup composition law for the upper reachable envelope `maxReachableFrom` when
`s0 ≤ dev.sMax`. -/
theorem maxReachableFrom_add {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0 : s0 ≤ dev.sMax) (T₁ T₂ : ℕ) :
    maxReachableFrom dev (maxReachableFrom dev s0 T₁) T₂ =
      maxReachableFrom dev s0 (T₁ + T₂) := by
  have h := max_affine_semigroup (c := dev.dt * dev.etaCharge * dev.pChargeMax)
    hdev.rho_pos.le (neg_le_neg hs0) T₁ T₂
  have hneg : ∀ a b : ℝ, max (-a) b = -min a (-b) := fun a b ↦ by
    simp only [max_def, min_def]; split_ifs <;> linarith
  simp only [hneg, neg_inj, maxReachableFrom] at h ⊢
  convert h using 2 <;> ring

/-- Semigroup composition law for `minReachable`. -/
theorem minReachable_add {dev : Device} (hdev : dev.Valid) (T₁ T₂ : ℕ) :
    minReachableFrom dev (minReachable dev T₁) T₂ = minReachable dev (T₁ + T₂) :=
  minReachableFrom_add hdev hdev.sMin_le_sInit T₁ T₂

/-- Semigroup composition law for `maxReachable`. -/
theorem maxReachable_add {dev : Device} (hdev : dev.Valid) (T₁ T₂ : ℕ) :
    maxReachableFrom dev (maxReachable dev T₁) T₂ = maxReachable dev (T₁ + T₂) :=
  maxReachableFrom_add hdev hdev.sInit_le_sMax T₁ T₂

/-! ### Constructive attainment of reachable envelopes and terminal interval -/

/-- Sufficient conditions for `Schedule.ofNetRate dev T s0 u` to be feasible from `s0`. -/
theorem isFeasibleFrom_ofNetRate {dev : Device} (hdev : dev.Valid) (s0 : ℝ) (T : ℕ)
    (u : Fin T → ℝ)
    (hu_lb : ∀ t : Fin T, -dev.pDischargeMax / dev.etaDischarge ≤ u t)
    (hu_ub : ∀ t : Fin T, u t ≤ dev.etaCharge * dev.pChargeMax)
    (hs_lb : ∀ t : Fin T, dev.sMin ≤ (Schedule.ofNetRate dev T s0 u).state t.succ)
    (hs_ub : ∀ t : Fin T, (Schedule.ofNetRate dev T s0 u).state t.succ ≤ dev.sMax) :
    IsFeasibleFrom dev s0 T (Schedule.ofNetRate dev T s0 u) := by
  refine ⟨Schedule.ofNetRate_state_zero dev T s0 u, Schedule.ofNetRate_state_succ dev T s0 u,
    hs_lb, hs_ub, fun t ↦ div_nonneg (le_max_right _ _) hdev.etaCharge_pos.le,
    fun t ↦ ?_, fun t ↦ mul_nonneg hdev.etaDischarge_pos.le (le_max_right _ _),
    fun t ↦ ?_, Schedule.ofNetRate_complementarity dev T s0 u⟩
  · rw [Schedule.ofNetRate_pCharge, div_le_iff₀' hdev.etaCharge_pos]
    exact max_le (hu_ub t) (mul_nonneg hdev.etaCharge_pos.le hdev.pChargeMax_pos.le)
  · rw [Schedule.ofNetRate_pDischarge]
    have hneg : -u t ≤ dev.pDischargeMax / dev.etaDischarge := by
      have := hu_lb t; rw [neg_div] at this; linarith
    have hmax : max (-u t) 0 ≤ dev.pDischargeMax / dev.etaDischarge :=
      max_le hneg (div_nonneg hdev.pDischargeMax_pos.le hdev.etaDischarge_pos.le)
    exact (mul_le_mul_of_nonneg_left hmax hdev.etaDischarge_pos.le).trans_eq
      (mul_div_cancel₀ _ hdev.etaDischarge_pos.ne')

/-- Net power profile steering `Schedule.ofNetRate` along the lower reachable envelope
`minReachableFrom dev s0`. -/
@[expose] noncomputable def minReachableNetRate (dev : Device) (s0 : ℝ) (T : ℕ) (t : Fin T) : ℝ :=
  max (-dev.pDischargeMax / dev.etaDischarge)
    ((dev.sMin - dev.rho * minReachableFrom dev s0 t.1) / dev.dt)

/-- Definitional equation unfolding `minReachableNetRate`. -/
theorem minReachableNetRate_def (dev : Device) (s0 : ℝ) (T : ℕ) (t : Fin T) :
    minReachableNetRate dev s0 T t = max (-dev.pDischargeMax / dev.etaDischarge)
      ((dev.sMin - dev.rho * minReachableFrom dev s0 t.1) / dev.dt) := rfl

/-- Net power profile steering `Schedule.ofNetRate` along the upper reachable envelope
`maxReachableFrom dev s0`. -/
@[expose] noncomputable def maxReachableNetRate (dev : Device) (s0 : ℝ) (T : ℕ) (t : Fin T) : ℝ :=
  min (dev.etaCharge * dev.pChargeMax)
    ((dev.sMax - dev.rho * maxReachableFrom dev s0 t.1) / dev.dt)

/-- Definitional equation unfolding `maxReachableNetRate`. -/
theorem maxReachableNetRate_def (dev : Device) (s0 : ℝ) (T : ℕ) (t : Fin T) :
    maxReachableNetRate dev s0 T t = min (dev.etaCharge * dev.pChargeMax)
      ((dev.sMax - dev.rho * maxReachableFrom dev s0 t.1) / dev.dt) := rfl

/-- Along `minReachableNetRate dev s0 T`, the state of `Schedule.ofNetRate` at every step `k`
equals `minReachableFrom dev s0 k.1`. -/
theorem ofNetRate_minReachableNetRate_state {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0 : dev.sMin ≤ s0) (T : ℕ) (k : Fin (T + 1)) :
    (Schedule.ofNetRate dev T s0 (minReachableNetRate dev s0 T)).state k =
      minReachableFrom dev s0 k.1 := by
  induction k using Fin.induction with
  | zero => simp [hs0]
  | succ t ih =>
    rw [Schedule.ofNetRate_state_succ_of_ne_zero dev hdev.etaCharge_pos.ne'
      hdev.etaDischarge_pos.ne', ih]
    simp only [minReachableNetRate, Fin.val_succ, Fin.val_castSucc]
    rw [mul_max_of_nonneg _ _ hdev.dt_pos.le, add_max,
      mul_div_cancel₀ _ hdev.dt_pos.ne', add_sub_cancel, max_comm]
    have h1 : dev.rho * minReachableFrom dev s0 t.1 +
        dev.dt * (-dev.pDischargeMax / dev.etaDischarge) =
        dev.rho ^ 1 * minReachableFrom dev s0 t.1 -
          dev.dt * (∑ i ∈ Finset.range 1, dev.rho ^ i) *
            (1 / dev.etaDischarge) * dev.pDischargeMax := by
      simp; ring
    rw [h1]
    exact minReachableFrom_add hdev hs0 t.1 1

/-- Along `maxReachableNetRate dev s0 T`, the state of `Schedule.ofNetRate` at every step `k`
equals `maxReachableFrom dev s0 k.1`. -/
theorem ofNetRate_maxReachableNetRate_state {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0 : s0 ≤ dev.sMax) (T : ℕ) (k : Fin (T + 1)) :
    (Schedule.ofNetRate dev T s0 (maxReachableNetRate dev s0 T)).state k =
      maxReachableFrom dev s0 k.1 := by
  induction k using Fin.induction with
  | zero => simp [hs0]
  | succ t ih =>
    rw [Schedule.ofNetRate_state_succ_of_ne_zero dev hdev.etaCharge_pos.ne'
      hdev.etaDischarge_pos.ne', ih]
    simp only [maxReachableNetRate, Fin.val_succ, Fin.val_castSucc]
    rw [mul_min_of_nonneg _ _ hdev.dt_pos.le, add_min,
      mul_div_cancel₀ _ hdev.dt_pos.ne', add_sub_cancel, min_comm]
    have h1 : dev.rho * maxReachableFrom dev s0 t.1 +
        dev.dt * (dev.etaCharge * dev.pChargeMax) =
        dev.rho ^ 1 * maxReachableFrom dev s0 t.1 +
          dev.dt * (∑ i ∈ Finset.range 1, dev.rho ^ i) *
            dev.etaCharge * dev.pChargeMax := by
      simp; ring
    rw [h1]
    exact maxReachableFrom_add hdev hs0 t.1 1

private lemma neg_discharge_div_le_charge {dev : Device} (hdev : dev.Valid) :
    -dev.pDischargeMax / dev.etaDischarge ≤ dev.etaCharge * dev.pChargeMax := by
  have h1 : -dev.pDischargeMax / dev.etaDischarge ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdev.pDischargeMax_pos.le)
      hdev.etaDischarge_pos.le
  have h2 : 0 ≤ dev.etaCharge * dev.pChargeMax :=
    mul_nonneg hdev.etaCharge_pos.le hdev.pChargeMax_pos.le
  linarith

private lemma minReachableNetRate_bounds {dev : Device} (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (t : Fin T) :
    -dev.pDischargeMax / dev.etaDischarge ≤ minReachableNetRate dev s0 T t ∧
      minReachableNetRate dev s0 T t ≤ dev.etaCharge * dev.pChargeMax := by
  refine ⟨le_max_left _ _, max_le (neg_discharge_div_le_charge hdev) ?_⟩
  rw [div_le_iff₀ hdev.dt_pos]
  have hs := mul_le_mul_of_nonneg_left (sMin_le_minReachableFrom dev s0 t.1) hdev.rho_pos.le
  linarith [hdev.sMin_maintainable]

private lemma maxReachableNetRate_bounds {dev : Device} (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (t : Fin T) :
    -dev.pDischargeMax / dev.etaDischarge ≤ maxReachableNetRate dev s0 T t ∧
      maxReachableNetRate dev s0 T t ≤ dev.etaCharge * dev.pChargeMax := by
  refine ⟨le_min (neg_discharge_div_le_charge hdev) ?_, min_le_left _ _⟩
  rw [le_div_iff₀ hdev.dt_pos]
  have hs := mul_le_mul_of_nonneg_left (maxReachableFrom_le_sMax dev s0 t.1) hdev.rho_pos.le
  have hdiv : (dev.dt / dev.etaDischarge) * dev.pDischargeMax =
      -((-dev.pDischargeMax / dev.etaDischarge) * dev.dt) := by ring
  linarith [hdev.sMax_maintainable]

/-- The greedy lower-envelope schedule `Schedule.ofNetRate dev T s0 (minReachableNetRate dev s0 T)`
is feasible from `s0` whenever `dev.Valid` and `dev.sMin ≤ s0 ≤ dev.sMax`. -/
theorem isFeasibleFrom_minReachableSchedule {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0_min : dev.sMin ≤ s0) (hs0_max : s0 ≤ dev.sMax) (T : ℕ) :
    IsFeasibleFrom dev s0 T (Schedule.ofNetRate dev T s0 (minReachableNetRate dev s0 T)) :=
  isFeasibleFrom_ofNetRate hdev s0 T (minReachableNetRate dev s0 T)
    (fun t ↦ (minReachableNetRate_bounds hdev s0 T t).1)
    (fun t ↦ (minReachableNetRate_bounds hdev s0 T t).2)
    (fun t ↦ by
      rw [ofNetRate_minReachableNetRate_state hdev hs0_min]
      exact sMin_le_minReachableFrom dev s0 t.succ.1)
    (fun t ↦ by
      rw [ofNetRate_minReachableNetRate_state hdev hs0_min]
      exact (minReachableFrom_le_maxReachableFrom hdev hs0_min hs0_max t.succ.1).trans
        (maxReachableFrom_le_sMax dev s0 t.succ.1))

/-- The greedy upper-envelope schedule `Schedule.ofNetRate dev T s0 (maxReachableNetRate dev s0 T)`
is feasible from `s0` whenever `dev.Valid` and `dev.sMin ≤ s0 ≤ dev.sMax`. -/
theorem isFeasibleFrom_maxReachableSchedule {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0_min : dev.sMin ≤ s0) (hs0_max : s0 ≤ dev.sMax) (T : ℕ) :
    IsFeasibleFrom dev s0 T (Schedule.ofNetRate dev T s0 (maxReachableNetRate dev s0 T)) :=
  isFeasibleFrom_ofNetRate hdev s0 T (maxReachableNetRate dev s0 T)
    (fun t ↦ (maxReachableNetRate_bounds hdev s0 T t).1)
    (fun t ↦ (maxReachableNetRate_bounds hdev s0 T t).2)
    (fun t ↦ by
      rw [ofNetRate_maxReachableNetRate_state hdev hs0_max]
      exact (sMin_le_minReachableFrom dev s0 t.succ.1).trans
        (minReachableFrom_le_maxReachableFrom hdev hs0_min hs0_max t.succ.1))
    (fun t ↦ by
      rw [ofNetRate_maxReachableNetRate_state hdev hs0_max]
      exact maxReachableFrom_le_sMax dev s0 t.succ.1)

/-- For a valid device and `dev.sMin ≤ s0 ≤ dev.sMax`, `minReachableFrom dev s0 T` is achieved
at `Fin.last T` by a feasible schedule from `s0`. -/
theorem exists_isFeasibleFrom_state_eq_minReachableFrom {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0_min : dev.sMin ≤ s0) (hs0_max : s0 ≤ dev.sMax) (T : ℕ) :
    ∃ x : Schedule T, IsFeasibleFrom dev s0 T x ∧
      x.state (Fin.last T) = minReachableFrom dev s0 T :=
  ⟨Schedule.ofNetRate dev T s0 (minReachableNetRate dev s0 T),
    isFeasibleFrom_minReachableSchedule hdev hs0_min hs0_max T,
    by simpa using ofNetRate_minReachableNetRate_state hdev hs0_min T (Fin.last T)⟩

/-- For a valid device and `dev.sMin ≤ s0 ≤ dev.sMax`, `maxReachableFrom dev s0 T` is achieved
at `Fin.last T` by a feasible schedule from `s0`. -/
theorem exists_isFeasibleFrom_state_eq_maxReachableFrom {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0_min : dev.sMin ≤ s0) (hs0_max : s0 ≤ dev.sMax) (T : ℕ) :
    ∃ x : Schedule T, IsFeasibleFrom dev s0 T x ∧
      x.state (Fin.last T) = maxReachableFrom dev s0 T :=
  ⟨Schedule.ofNetRate dev T s0 (maxReachableNetRate dev s0 T),
    isFeasibleFrom_maxReachableSchedule hdev hs0_min hs0_max T,
    by simpa using ofNetRate_maxReachableNetRate_state hdev hs0_max T (Fin.last T)⟩

/-- For a valid device, `minReachable dev T` is achieved at `Fin.last T` by a feasible schedule. -/
theorem exists_isFeasible_state_eq_minReachable {dev : Device} (hdev : dev.Valid) (T : ℕ) :
    ∃ x : Schedule T, IsFeasible dev T x ∧ x.state (Fin.last T) = minReachable dev T :=
  exists_isFeasibleFrom_state_eq_minReachableFrom hdev hdev.sMin_le_sInit hdev.sInit_le_sMax T

/-- For a valid device, `maxReachable dev T` is achieved at `Fin.last T` by a feasible schedule. -/
theorem exists_isFeasible_state_eq_maxReachable {dev : Device} (hdev : dev.Valid) (T : ℕ) :
    ∃ x : Schedule T, IsFeasible dev T x ∧ x.state (Fin.last T) = maxReachable dev T :=
  exists_isFeasibleFrom_state_eq_maxReachableFrom hdev hdev.sMin_le_sInit hdev.sInit_le_sMax T

/-- Affine superposition of state trajectories under convex combinations of net power profiles. -/
theorem ofNetRate_state_convex {dev : Device} (hc : dev.etaCharge ≠ 0) (hd : dev.etaDischarge ≠ 0)
    (T : ℕ) (s0 : ℝ) (u₁ u₂ : Fin T → ℝ) (lam : ℝ) (k : Fin (T + 1)) :
    (Schedule.ofNetRate dev T s0 (fun t ↦ (1 - lam) * u₁ t + lam * u₂ t)).state k =
      (1 - lam) * (Schedule.ofNetRate dev T s0 u₁).state k +
        lam * (Schedule.ofNetRate dev T s0 u₂).state k := by
  induction k using Fin.induction with
  | zero => simp; ring
  | succ t ih =>
    rw [Schedule.ofNetRate_state_succ_of_ne_zero dev hc hd,
      Schedule.ofNetRate_state_succ_of_ne_zero dev hc hd,
      Schedule.ofNetRate_state_succ_of_ne_zero dev hc hd, ih]
    ring

private lemma convex_mem_Icc {a b x y lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : a ≤ y) (hy2 : y ≤ b) :
    a ≤ (1 - lam) * x + lam * y ∧ (1 - lam) * x + lam * y ≤ b := by
  have h1m : 0 ≤ 1 - lam := sub_nonneg.mpr h1
  refine ⟨?_, ?_⟩
  · calc a = (1 - lam) * a + lam * a := by ring
      _ ≤ (1 - lam) * x + lam * y :=
        add_le_add (mul_le_mul_of_nonneg_left hx1 h1m) (mul_le_mul_of_nonneg_left hy1 h0)
  · calc (1 - lam) * x + lam * y
        ≤ (1 - lam) * b + lam * b :=
          add_le_add (mul_le_mul_of_nonneg_left hx2 h1m) (mul_le_mul_of_nonneg_left hy2 h0)
      _ = b := by ring

/-- Every terminal state `sEnd` in `[minReachableFrom dev s0 T, maxReachableFrom dev s0 T]` is
achieved at `Fin.last T` by a convex combination of the net-rate vectors achieving the lower and
upper envelopes. -/
theorem exists_isFeasibleFrom_state_eq_of_mem_Icc {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0_min : dev.sMin ≤ s0) (hs0_max : s0 ≤ dev.sMax) (T : ℕ) {sEnd : ℝ}
    (hsEnd : sEnd ∈ Set.Icc (minReachableFrom dev s0 T) (maxReachableFrom dev s0 T)) :
    ∃ x : Schedule T, IsFeasibleFrom dev s0 T x ∧ x.state (Fin.last T) = sEnd := by
  rcases hsEnd with ⟨hsLow, hsHigh⟩
  set sLow := minReachableFrom dev s0 T
  set sHigh := maxReachableFrom dev s0 T
  obtain ⟨lam, hlam0, hlam1, hlam_eq⟩ :
      ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ (1 - lam) * sLow + lam * sHigh = sEnd := by
    rcases eq_or_lt_of_le (hsLow.trans hsHigh) with heq | hlt
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · refine ⟨(sEnd - sLow) / (sHigh - sLow),
        div_nonneg (sub_nonneg.mpr hsLow) (sub_pos.mpr hlt).le,
        (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hsHigh sLow), ?_⟩
      field_simp [(sub_pos.mpr hlt).ne']
      ring
  let u₁ := minReachableNetRate dev s0 T
  let u₂ := maxReachableNetRate dev s0 T
  let u : Fin T → ℝ := fun t ↦ (1 - lam) * u₁ t + lam * u₂ t
  have hu_mem : ∀ t : Fin T,
      -dev.pDischargeMax / dev.etaDischarge ≤ u t ∧ u t ≤ dev.etaCharge * dev.pChargeMax :=
    fun t ↦ convex_mem_Icc hlam0 hlam1
      (minReachableNetRate_bounds hdev s0 T t).1 (minReachableNetRate_bounds hdev s0 T t).2
      (maxReachableNetRate_bounds hdev s0 T t).1 (maxReachableNetRate_bounds hdev s0 T t).2
  have hs_mem : ∀ t : Fin T,
      dev.sMin ≤ (Schedule.ofNetRate dev T s0 u).state t.succ ∧
        (Schedule.ofNetRate dev T s0 u).state t.succ ≤ dev.sMax := fun t ↦ by
    rw [ofNetRate_state_convex hdev.etaCharge_pos.ne' hdev.etaDischarge_pos.ne',
      ofNetRate_minReachableNetRate_state hdev hs0_min,
      ofNetRate_maxReachableNetRate_state hdev hs0_max]
    have hlo_hi := minReachableFrom_le_maxReachableFrom hdev hs0_min hs0_max t.succ.1
    exact convex_mem_Icc hlam0 hlam1 (sMin_le_minReachableFrom dev s0 t.succ.1)
      (hlo_hi.trans (maxReachableFrom_le_sMax dev s0 t.succ.1))
      ((sMin_le_minReachableFrom dev s0 t.succ.1).trans hlo_hi)
      (maxReachableFrom_le_sMax dev s0 t.succ.1)
  refine ⟨Schedule.ofNetRate dev T s0 u,
    isFeasibleFrom_ofNetRate hdev s0 T u (fun t ↦ (hu_mem t).1) (fun t ↦ (hu_mem t).2)
      (fun t ↦ (hs_mem t).1) (fun t ↦ (hs_mem t).2), ?_⟩
  rw [ofNetRate_state_convex hdev.etaCharge_pos.ne' hdev.etaDischarge_pos.ne',
    ofNetRate_minReachableNetRate_state hdev hs0_min,
    ofNetRate_maxReachableNetRate_state hdev hs0_max]
  simpa [sLow, sHigh] using hlam_eq

/-- Every terminal state `sEnd` in `[minReachable dev T, maxReachable dev T]` is achieved at
`Fin.last T` by a feasible schedule. -/
theorem exists_isFeasible_state_eq_of_mem_Icc {dev : Device} (hdev : dev.Valid) (T : ℕ)
    {sEnd : ℝ} (hsEnd : sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T)) :
    ∃ x : Schedule T, IsFeasible dev T x ∧ x.state (Fin.last T) = sEnd :=
  exists_isFeasibleFrom_state_eq_of_mem_Icc hdev hdev.sMin_le_sInit hdev.sInit_le_sMax T hsEnd

/-- Exact closed-interval characterization of reachable terminal states from `s0`. -/
theorem mem_Icc_reachable_iff_exists_isFeasibleFrom {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs0_min : dev.sMin ≤ s0) (hs0_max : s0 ≤ dev.sMax) (T : ℕ) (sEnd : ℝ) :
    sEnd ∈ Set.Icc (minReachableFrom dev s0 T) (maxReachableFrom dev s0 T) ↔
      ∃ x : Schedule T, IsFeasibleFrom dev s0 T x ∧ x.state (Fin.last T) = sEnd :=
  ⟨exists_isFeasibleFrom_state_eq_of_mem_Icc hdev hs0_min hs0_max T, fun ⟨_, hx, hEnd⟩ ↦
    ⟨hEnd ▸ minReachableFrom_le_state hdev hs0_min hx T le_rfl,
      hEnd ▸ state_le_maxReachableFrom hdev hs0_max hx T le_rfl⟩⟩

/-- Exact closed-interval characterization of reachable terminal states from `dev.sInit`. -/
theorem mem_Icc_reachable_iff_exists_isFeasible {dev : Device} (hdev : dev.Valid) (T : ℕ)
    (sEnd : ℝ) :
    sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T) ↔
      ∃ x : Schedule T, IsFeasible dev T x ∧ x.state (Fin.last T) = sEnd :=
  mem_Icc_reachable_iff_exists_isFeasibleFrom hdev hdev.sMin_le_sInit hdev.sInit_le_sMax T sEnd

/-! ### Suffix extraction, splicing optimality, and Bellman splitting -/

/-- Extract the suffix of a schedule over `T₁ + T₂` steps starting at step `T₁`. -/
@[expose] def Schedule.suffix (T₁ T₂ : ℕ) (x : Schedule (T₁ + T₂)) : Schedule T₂ where
  pCharge t := x.pCharge (Fin.natAdd T₁ t)
  pDischarge t := x.pDischarge (Fin.natAdd T₁ t)
  state t := x.state ⟨T₁ + t.1, by omega⟩

/-- Definitional equation unfolding `Schedule.suffix`. -/
theorem Schedule.suffix_def (T₁ T₂ : ℕ) (x : Schedule (T₁ + T₂)) :
    x.suffix T₁ T₂ = ⟨fun t ↦ x.pCharge (Fin.natAdd T₁ t),
      fun t ↦ x.pDischarge (Fin.natAdd T₁ t), fun t ↦ x.state ⟨T₁ + t.1, by omega⟩⟩ := rfl

/-- Charging power of a suffix schedule. -/
@[simp, grind =] theorem Schedule.suffix_pCharge (T₁ T₂ : ℕ) (x : Schedule (T₁ + T₂))
    (t : Fin T₂) : (x.suffix T₁ T₂).pCharge t = x.pCharge (Fin.natAdd T₁ t) := rfl

/-- Discharging power of a suffix schedule. -/
@[simp, grind =] theorem Schedule.suffix_pDischarge (T₁ T₂ : ℕ) (x : Schedule (T₁ + T₂))
    (t : Fin T₂) : (x.suffix T₁ T₂).pDischarge t = x.pDischarge (Fin.natAdd T₁ t) := rfl

/-- Stored energy state of a suffix schedule. -/
@[simp, grind =] theorem Schedule.suffix_state (T₁ T₂ : ℕ) (x : Schedule (T₁ + T₂))
    (t : Fin (T₂ + 1)) : (x.suffix T₁ T₂).state t = x.state ⟨T₁ + t.1, by omega⟩ := rfl

/-- Splicing the `T₁`-prefix and `T₂`-suffix of `x : Schedule (T₁ + T₂)` recovers `x`. -/
@[simp] theorem Schedule.restrict_splice_suffix (T₁ T₂ : ℕ) (x : Schedule (T₁ + T₂)) :
    (x.restrict T₁ (Nat.le_add_right T₁ T₂)).splice (x.suffix T₁ T₂) = x := by
  rw [Schedule.splice_def]
  ext t
  · dsimp only; split_ifs with h
    · rfl
    · exact congrArg x.pCharge (Fin.ext (by simp; omega))
  · dsimp only; split_ifs with h
    · rfl
    · exact congrArg x.pDischarge (Fin.ext (by simp; omega))
  · dsimp only; split_ifs with h
    · rfl
    · exact congrArg x.state (Fin.ext (by simp; omega))

/-- Extracting the `T₂`-suffix of `x₁.splice x₂` recovers `x₂` when the seam states match. -/
theorem Schedule.suffix_splice_right {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂)
    (hmatch : x₁.state (Fin.last T₁) = x₂.state 0) :
    (x₁.splice x₂).suffix T₁ T₂ = x₂ := by
  ext t
  · exact Schedule.splice_pCharge_natAdd x₁ x₂ t
  · exact Schedule.splice_pDischarge_natAdd x₁ x₂ t
  · exact Schedule.splice_state_add x₁ x₂ hmatch t

/-- The `T₂`-suffix of a feasible schedule over `T₁ + T₂` steps is feasible from the intermediate
state at step `T₁`. -/
theorem IsFeasibleFrom.suffix {dev : Device} {s0 : ℝ} {T₁ T₂ : ℕ} {x : Schedule (T₁ + T₂)}
    (hx : IsFeasibleFrom dev s0 (T₁ + T₂) x) :
    IsFeasibleFrom dev (x.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩) T₂
      (x.suffix T₁ T₂) := by
  let x₁ := x.restrict T₁ (Nat.le_add_right T₁ T₂)
  let x₂ := x.suffix T₁ T₂
  have hmatch : x₁.state (Fin.last T₁) = x₂.state 0 := congrArg x.state (Fin.ext (by simp))
  have hx' : IsFeasibleFrom dev s0 (T₁ + T₂) (x₁.splice x₂) := by
    simpa [x₁, x₂] using hx
  have h2 := ((isFeasibleFrom_splice_iff dev s0 x₁ x₂ hmatch).mp hx').2
  have hstate : x₁.state (Fin.last T₁) =
      x.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩ :=
    congrArg x.state (Fin.ext (by simp))
  exact hstate ▸ h2

/-- Splicing two fixed-endpoint feasible schedules `x₁` (from `s0` to `sMid`) and `x₂` (from `sMid`
to `sEnd`) yields a feasible schedule from `s0` to `sEnd` over `T₁ + T₂` steps. -/
theorem isFeasibleFrom_splice_fixedEnd {dev : Device} {s0 sMid sEnd : ℝ} {T₁ T₂ : ℕ}
    {x₁ : Schedule T₁} {x₂ : Schedule T₂}
    (hx₁ : IsFeasibleFrom dev s0 T₁ x₁) (hx₁_end : x₁.state (Fin.last T₁) = sMid)
    (hx₂ : IsFeasibleFrom dev sMid T₂ x₂) (hx₂_end : x₂.state (Fin.last T₂) = sEnd) :
    IsFeasibleFrom dev s0 (T₁ + T₂) (x₁.splice x₂) ∧
      (x₁.splice x₂).state (Fin.last (T₁ + T₂)) = sEnd := by
  have hmatch : x₁.state (Fin.last T₁) = x₂.state 0 := hx₁_end.trans hx₂.state_zero.symm
  refine ⟨isFeasibleFrom_splice hx₁ (hx₁_end ▸ hx₂) hmatch, ?_⟩
  rw [show Fin.last (T₁ + T₂) = ⟨T₁ + (Fin.last T₂).1, by omega⟩ from Fin.ext (by simp),
    Schedule.splice_state_add x₁ x₂ hmatch (Fin.last T₂), hx₂_end]

/-- Splicing fixed-endpoint maximizers `x₁` (on `[0, T₁]`) and `x₂` (on `[T₁, T₁ + T₂]`)
maximizes the `(T₁ + T₂)`-horizon objective among all schedules passing through `sMid` at step
`T₁`. -/
theorem isMaxOn_splice_fixedMid {dev : Device} {s0 sMid sEnd : ℝ} {T₁ T₂ : ℕ}
    {price : Fin (T₁ + T₂) → ℝ} {price₁ : Fin T₁ → ℝ} {price₂ : Fin T₂ → ℝ}
    (hprice₁ : price₁ = fun t ↦ price (Fin.castAdd T₂ t))
    (hprice₂ : price₂ = fun t ↦ price (Fin.natAdd T₁ t))
    {x₁ : Schedule T₁} {x₂ : Schedule T₂}
    (hmax₁ : IsMaxOn (objective dev T₁ price₁)
      {y | IsFeasibleFrom dev s0 T₁ y ∧ y.state (Fin.last T₁) = sMid} x₁)
    (hmax₂ : IsMaxOn (objective dev T₂ price₂)
      {y | IsFeasibleFrom dev sMid T₂ y ∧ y.state (Fin.last T₂) = sEnd} x₂) :
    IsMaxOn (objective dev (T₁ + T₂) price)
      {y | IsFeasibleFrom dev s0 (T₁ + T₂) y ∧
        y.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩ = sMid ∧
        y.state (Fin.last (T₁ + T₂)) = sEnd}
      (x₁.splice x₂) := by
  subst hprice₁ hprice₂
  rintro y ⟨hy, hy_mid, hy_end⟩
  let y₁ := y.restrict T₁ (Nat.le_add_right T₁ T₂)
  let y₂ := y.suffix T₁ T₂
  have hy₁_end : y₁.state (Fin.last T₁) = sMid :=
    (congrArg y.state (Fin.ext (by simp))).trans hy_mid
  have hy₂ : IsFeasibleFrom dev sMid T₂ y₂ := hy_mid ▸ hy.suffix
  have hy₂_end : y₂.state (Fin.last T₂) = sEnd :=
    (congrArg y.state (Fin.ext (by simp))).trans hy_end
  have h1 : objective dev T₁ (fun t ↦ price (Fin.castAdd T₂ t)) y₁ ≤
      objective dev T₁ (fun t ↦ price (Fin.castAdd T₂ t)) x₁ :=
    hmax₁ ⟨hy.restrict T₁ (Nat.le_add_right T₁ T₂), hy₁_end⟩
  have h2 : objective dev T₂ (fun t ↦ price (Fin.natAdd T₁ t)) y₂ ≤
      objective dev T₂ (fun t ↦ price (Fin.natAdd T₁ t)) x₂ :=
    hmax₂ ⟨hy₂, hy₂_end⟩
  rw [← Schedule.restrict_splice_suffix T₁ T₂ y]
  change objective dev (T₁ + T₂) price (y₁.splice y₂) ≤
    objective dev (T₁ + T₂) price (x₁.splice x₂)
  rw [objective_splice, objective_splice]
  linarith

/-- Bellman recombination: if `sMid` is realized at step `T₁` by an optimal `(T₁ + T₂)`-horizon
schedule connecting `s0` to `sEnd`, and `x₁`, `x₂` maximize the prefix and suffix objectives with
junction state `sMid`, then `x₁.splice x₂` maximizes `objective dev (T₁ + T₂) price` on
`{y | IsFeasibleFrom dev s0 (T₁ + T₂) y ∧ y.state (Fin.last (T₁ + T₂)) = sEnd}`. -/
theorem isMaxOn_splice_fixedEnd {dev : Device} {s0 sMid sEnd : ℝ} {T₁ T₂ : ℕ}
    {price : Fin (T₁ + T₂) → ℝ} {price₁ : Fin T₁ → ℝ} {price₂ : Fin T₂ → ℝ}
    (hprice₁ : price₁ = fun t ↦ price (Fin.castAdd T₂ t))
    (hprice₂ : price₂ = fun t ↦ price (Fin.natAdd T₁ t))
    {x₁ : Schedule T₁} {x₂ : Schedule T₂}
    (hmax₁ : IsMaxOn (objective dev T₁ price₁)
      {y | IsFeasibleFrom dev s0 T₁ y ∧ y.state (Fin.last T₁) = sMid} x₁)
    (hmax₂ : IsMaxOn (objective dev T₂ price₂)
      {y | IsFeasibleFrom dev sMid T₂ y ∧ y.state (Fin.last T₂) = sEnd} x₂)
    (hopt : ∃ xOpt : Schedule (T₁ + T₂),
      IsFeasibleFrom dev s0 (T₁ + T₂) xOpt ∧
      xOpt.state (Fin.last (T₁ + T₂)) = sEnd ∧
      xOpt.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩ = sMid ∧
      IsMaxOn (objective dev (T₁ + T₂) price)
        {y | IsFeasibleFrom dev s0 (T₁ + T₂) y ∧
          y.state (Fin.last (T₁ + T₂)) = sEnd} xOpt) :
    IsMaxOn (objective dev (T₁ + T₂) price)
      {y | IsFeasibleFrom dev s0 (T₁ + T₂) y ∧ y.state (Fin.last (T₁ + T₂)) = sEnd}
      (x₁.splice x₂) := by
  obtain ⟨xOpt, hxOpt, hxOpt_end, hxOpt_mid, hmaxOpt⟩ := hopt
  have hmid : IsMaxOn (objective dev (T₁ + T₂) price)
      {y | IsFeasibleFrom dev s0 (T₁ + T₂) y ∧
        y.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩ = sMid ∧
        y.state (Fin.last (T₁ + T₂)) = sEnd}
      (x₁.splice x₂) :=
    isMaxOn_splice_fixedMid hprice₁ hprice₂ hmax₁ hmax₂
  intro y hy
  exact (hmaxOpt hy).trans (hmid ⟨hxOpt, hxOpt_mid, hxOpt_end⟩)

/-- Bellman value-optimality recombination: if `(x₁, x₂)` achieves the global Bellman maximum of
`objective dev T₁ price₁ y₁ + objective dev T₂ price₂ y₂` across all intermediate states `s'`
connecting `s0` to `sEnd`, then `x₁.splice x₂` maximizes `objective dev (T₁ + T₂) price` on
`{y | IsFeasibleFrom dev s0 (T₁ + T₂) y ∧ y.state (Fin.last (T₁ + T₂)) = sEnd}`. -/
theorem isMaxOn_splice_of_bellman {dev : Device} {s0 sEnd : ℝ} {T₁ T₂ : ℕ}
    {price : Fin (T₁ + T₂) → ℝ} {price₁ : Fin T₁ → ℝ} {price₂ : Fin T₂ → ℝ}
    (hprice₁ : price₁ = fun t ↦ price (Fin.castAdd T₂ t))
    (hprice₂ : price₂ = fun t ↦ price (Fin.natAdd T₁ t))
    {x₁ : Schedule T₁} {x₂ : Schedule T₂}
    (hbellman : ∀ s' : ℝ, ∀ y₁ : Schedule T₁,
      IsFeasibleFrom dev s0 T₁ y₁ → y₁.state (Fin.last T₁) = s' →
      ∀ y₂ : Schedule T₂,
      IsFeasibleFrom dev s' T₂ y₂ → y₂.state (Fin.last T₂) = sEnd →
      objective dev T₁ price₁ y₁ + objective dev T₂ price₂ y₂ ≤
        objective dev T₁ price₁ x₁ + objective dev T₂ price₂ x₂) :
    IsMaxOn (objective dev (T₁ + T₂) price)
      {y | IsFeasibleFrom dev s0 (T₁ + T₂) y ∧ y.state (Fin.last (T₁ + T₂)) = sEnd}
      (x₁.splice x₂) := by
  subst hprice₁ hprice₂
  rintro y ⟨hy, hy_end⟩
  let s' := y.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩
  let y₁ := y.restrict T₁ (Nat.le_add_right T₁ T₂)
  let y₂ := y.suffix T₁ T₂
  have hy₁_end : y₁.state (Fin.last T₁) = s' := congrArg y.state (Fin.ext (by simp))
  have hy₂ : IsFeasibleFrom dev s' T₂ y₂ := hy.suffix
  have hy₂_end : y₂.state (Fin.last T₂) = sEnd :=
    (congrArg y.state (Fin.ext (by simp))).trans hy_end
  have hle := hbellman s' y₁ (hy.restrict T₁ (Nat.le_add_right T₁ T₂)) hy₁_end y₂ hy₂ hy₂_end
  rw [← Schedule.restrict_splice_suffix T₁ T₂ y]
  change objective dev (T₁ + T₂) price (y₁.splice y₂) ≤
    objective dev (T₁ + T₂) price (x₁.splice x₂)
  rw [objective_splice, objective_splice]
  exact hle

/-- Bellman principle of optimality (splitting): any optimal schedule `x` over `T₁ + T₂` steps
connecting `s0` to `sEnd` splits at `T₁` into an intermediate state `sMid`, an optimal prefix
schedule `x₁` from `s0` to `sMid` over `T₁` steps, and an optimal suffix schedule `x₂` from `sMid`
to `sEnd` over `T₂` steps satisfying `x₁.splice x₂ = x`. -/
theorem exists_split_isMaxOn_fixedEnd {dev : Device} {s0 sEnd : ℝ} {T₁ T₂ : ℕ}
    {price : Fin (T₁ + T₂) → ℝ} {x : Schedule (T₁ + T₂)}
    (hx : IsFeasibleFrom dev s0 (T₁ + T₂) x)
    (hx_end : x.state (Fin.last (T₁ + T₂)) = sEnd)
    (hmax : IsMaxOn (objective dev (T₁ + T₂) price)
      {y | IsFeasibleFrom dev s0 (T₁ + T₂) y ∧ y.state (Fin.last (T₁ + T₂)) = sEnd} x) :
    ∃ (sMid : ℝ) (x₁ : Schedule T₁) (x₂ : Schedule T₂),
      IsFeasibleFrom dev s0 T₁ x₁ ∧ x₁.state (Fin.last T₁) = sMid ∧
      IsMaxOn (objective dev T₁ (fun t ↦ price (Fin.castAdd T₂ t)))
        {y | IsFeasibleFrom dev s0 T₁ y ∧ y.state (Fin.last T₁) = sMid} x₁ ∧
      IsFeasibleFrom dev sMid T₂ x₂ ∧ x₂.state (Fin.last T₂) = sEnd ∧
      IsMaxOn (objective dev T₂ (fun t ↦ price (Fin.natAdd T₁ t)))
        {y | IsFeasibleFrom dev sMid T₂ y ∧ y.state (Fin.last T₂) = sEnd} x₂ ∧
      x₁.splice x₂ = x := by
  let sMid := x.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩
  let x₁ := x.restrict T₁ (Nat.le_add_right T₁ T₂)
  let x₂ := x.suffix T₁ T₂
  have hx₁ : IsFeasibleFrom dev s0 T₁ x₁ := hx.restrict T₁ (Nat.le_add_right T₁ T₂)
  have hx₁_end : x₁.state (Fin.last T₁) = sMid := congrArg x.state (Fin.ext (by simp))
  have hx₂ : IsFeasibleFrom dev sMid T₂ x₂ := hx.suffix
  have hx₂_end : x₂.state (Fin.last T₂) = sEnd :=
    (congrArg x.state (Fin.ext (by simp))).trans hx_end
  have hsplice : x₁.splice x₂ = x := Schedule.restrict_splice_suffix T₁ T₂ x
  refine ⟨sMid, x₁, x₂, hx₁, hx₁_end, ?_, hx₂, hx₂_end, ?_, hsplice⟩
  · rintro y₁ ⟨hy₁, hy₁_end⟩
    have hsp := isFeasibleFrom_splice_fixedEnd hy₁ hy₁_end hx₂ hx₂_end
    have hle := hmax hsp
    change objective dev (T₁ + T₂) price (y₁.splice x₂) ≤ objective dev (T₁ + T₂) price x at hle
    change objective dev T₁ (fun t ↦ price (Fin.castAdd T₂ t)) y₁ ≤
      objective dev T₁ (fun t ↦ price (Fin.castAdd T₂ t)) x₁
    rw [← hsplice, objective_splice, objective_splice] at hle
    linarith
  · rintro y₂ ⟨hy₂, hy₂_end⟩
    have hsp := isFeasibleFrom_splice_fixedEnd hx₁ hx₁_end hy₂ hy₂_end
    have hle := hmax hsp
    change objective dev (T₁ + T₂) price (x₁.splice y₂) ≤ objective dev (T₁ + T₂) price x at hle
    change objective dev T₂ (fun t ↦ price (Fin.natAdd T₁ t)) y₂ ≤
      objective dev T₂ (fun t ↦ price (Fin.natAdd T₁ t)) x₂
    rw [← hsplice, objective_splice, objective_splice] at hle
    linarith

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: on a valid lossy storage device with `0 < sMin < sMax` and asymmetric
efficiencies `< 1`, the reachable interval over horizon `2` is nondegenerate, attains every
intermediate state, and admits Bellman splitting of an optimal schedule. -/
theorem exists_valid_device_and_reachable_witness :
    ∃ (dev : Device) (sMid : ℝ) (x₁ : Schedule 1) (x₂ : Schedule 1),
      dev.Valid ∧ 0 < dev.sMin ∧ dev.sMin < dev.sMax ∧ dev.rho < 1 ∧
        dev.roundTripEff < 1 ∧ minReachable dev 2 < maxReachable dev 2 ∧
        IsFeasibleFrom dev dev.sInit 1 x₁ ∧ x₁.state (Fin.last 1) = sMid ∧
        IsFeasibleFrom dev sMid 1 x₂ ∧ x₂.state (Fin.last 1) = dev.sInit ∧
        IsMaxOn (objective dev (1 + 1) ![1, 2])
          {y | IsFeasibleFrom dev dev.sInit (1 + 1) y ∧
            y.state (Fin.last (1 + 1)) = dev.sInit}
          (x₁.splice x₂) := by
  let dev : Device := ⟨1, 10, 100, 50, 20, 25, 9 / 10, 4 / 5, 9 / 10⟩
  have hdev : dev.Valid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [dev]
  have hmem : dev.sInit ∈ Set.Icc (minReachable dev 2) (maxReachable dev 2) := by
    simp only [Set.mem_Icc, minReachable, maxReachable, minReachableFrom, maxReachableFrom]
    norm_num [dev, Finset.sum_range_succ]
  obtain ⟨x, hx, hx_end⟩ := exists_isFeasible_state_eq_of_mem_Icc hdev 2 hmem
  have hne : {y : Schedule 2 | IsFeasibleFrom dev dev.sInit 2 y ∧
      y.state (Fin.last 2) = dev.sInit}.Nonempty := ⟨x, hx, hx_end⟩
  obtain ⟨xOpt, hxOpt_mem, hxOpt_max⟩ :=
    (isCompact_feasibleFromSet_fixedEnd hdev.etaCharge_pos hdev.etaDischarge_pos
      dev.sInit dev.sInit 2).exists_isMaxOn hne (continuous_objective dev 2 ![1, 2]).continuousOn
  obtain ⟨sMid, x₁, x₂, hx₁, hx₁_end, hmax₁, hx₂, hx₂_end, hmax₂, hsplice⟩ :=
    exists_split_isMaxOn_fixedEnd (T₁ := 1) (T₂ := 1) hxOpt_mem.1 hxOpt_mem.2 hxOpt_max
  have hxOpt_mid : xOpt.state ⟨1, Nat.lt_succ_of_le (Nat.le_add_right 1 1)⟩ = sMid := by
    rw [← hsplice]
    exact (Schedule.splice_state_left x₁ x₂ (Fin.last 1)).trans hx₁_end
  have hmax_splice := isMaxOn_splice_fixedEnd rfl rfl hmax₁ hmax₂
    ⟨xOpt, hxOpt_mem.1, hxOpt_mem.2, hxOpt_mid, hxOpt_max⟩
  refine ⟨dev, sMid, x₁, x₂, hdev, ?_, ?_, ?_, ?_, ?_, hx₁, hx₁_end, hx₂, hx₂_end, hmax_splice⟩
  · norm_num [dev]
  · norm_num [dev]
  · norm_num [dev]
  · rw [Device.roundTripEff_def]; norm_num [dev]
  · simp only [minReachable, maxReachable, minReachableFrom, maxReachableFrom]
    norm_num [dev, Finset.sum_range_succ]

end EnergyStorage
