module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Time-Coupled Energy Storage Co-Scheduling Linear Programs

Multi-period time-coupled energy storage co-scheduling linear programs and their Karush–Kuhn–Tucker
(KKT) duality theory over ordered rings and linearly ordered fields:

1. **Canonical carriers**: `StorageUnit`, `DispatchParameters`, `DispatchHorizon`,
   `DispatchSchedule`, and `DispatchDuals` with physical well-posedness predicates.
2. **Primal formulation & single-period unlinking**: `DispatchSchedule.objective`,
   `multiDispatchObjective`, power balance, box and inter-period state-of-charge constraints,
   `IsDispatchPrimalFeasible`, `IsDispatchPrimalOptimal`, unlinked single-period (`R = 1`) zero
   storage operation theorems, objective nonnegativity, and `nspDispatchSchedule` feasibility.
3. **Dual formulation, weak duality & KKT sufficiency**: `nextSocMultiplier`,
   `IsDispatchDualNonneg`, `IsDispatchStationary`, `IsDispatchDualFeasible`,
   `DispatchDuals.objective`, `IsDispatchComplementarySlack`, `IsDispatchDualOptimal`,
   `dispatch_duality_gap_eq`, `dispatch_weak_duality`, and KKT optimality sufficiency
   (`isDispatchPrimalOptimal_of_kkt`, `isDispatchDualOptimal_of_kkt`). Strong KKT existence
   (`exists_dispatch_kkt_of_isPrimalOptimal`) and concrete multi-period witnesses live in
   `PaperLib.Optimization.LinearProgramming.StorageDispatch.Duality`.

## References

- J. A. Taylor, *Convex Optimization of Power Systems*, CUP, 2015. `10.1017/cbo9781139924672`.
- G. B. Dantzig, *Linear Programming and Extensions*, PUP, 1963. `10.1515/9781400884179`.
- P. H. Zipkin, *Bounds on the Effect of Aggregating Variables in LPs*, Oper. Res. 28 (1980).
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Canonical Carriers and Physical Parameters -/

section Carriers

/-- Technical and cost parameters of a single energy storage unit over scalar ring `K`. -/
@[ext] structure StorageUnit (K : Type*) where
  /-- Marginal discharge operating cost per unit of energy discharged. -/
  disCost : K
  /-- Maximum charging power capacity. -/
  maxCharge : K
  /-- Maximum discharging power capacity. -/
  maxDischarge : K
  /-- Charging efficiency factor in `(0, 1]`. -/
  effCharge : K
  /-- Discharging efficiency factor in `(0, 1]`. -/
  effDischarge : K
  /-- Minimum allowable state of charge. -/
  socMin : K
  /-- Maximum allowable state of charge. -/
  socMax : K

/-- Eta expansion for `StorageUnit`. -/
@[simp] theorem StorageUnit.eta {K : Type*} (u : StorageUnit K) :
    (⟨u.disCost, u.maxCharge, u.maxDischarge, u.effCharge, u.effDischarge,
      u.socMin, u.socMax⟩ : StorageUnit K) = u := by rfl

/-- Physical well-posedness of a storage unit: nonnegative power capacities, strictly positive
charge/discharge efficiencies, and ordered state-of-charge bounds `socMin ≤ socMax`. -/
def StorageUnit.IsPhysical {K : Type*} [Preorder K] [Zero K] (u : StorageUnit K) : Prop :=
  0 ≤ u.maxCharge ∧ 0 ≤ u.maxDischarge ∧ 0 < u.effCharge ∧ 0 < u.effDischarge ∧
    u.socMin ≤ u.socMax
theorem StorageUnit.isPhysical_def {K : Type*} [Preorder K] [Zero K] (u : StorageUnit K) :
    u.IsPhysical = (0 ≤ u.maxCharge ∧ 0 ≤ u.maxDischarge ∧ 0 < u.effCharge ∧
      0 < u.effDischarge ∧ u.socMin ≤ u.socMax) := by rfl
@[grind =] theorem StorageUnit.isPhysical_iff {K : Type*} [Preorder K] [Zero K]
    (u : StorageUnit K) : u.IsPhysical ↔ 0 ≤ u.maxCharge ∧ 0 ≤ u.maxDischarge ∧
      0 < u.effCharge ∧ 0 < u.effDischarge ∧ u.socMin ≤ u.socMax := by rfl

/-- Nonnegativity of maximum charging power for a physical storage unit. -/
theorem StorageUnit.IsPhysical.maxCharge_nonneg {K : Type*} [Preorder K] [Zero K]
    {u : StorageUnit K} (hu : u.IsPhysical) : 0 ≤ u.maxCharge := by exact hu.1
/-- Nonnegativity of maximum discharging power for a physical storage unit. -/
theorem StorageUnit.IsPhysical.maxDischarge_nonneg {K : Type*} [Preorder K] [Zero K]
    {u : StorageUnit K} (hu : u.IsPhysical) : 0 ≤ u.maxDischarge := by exact hu.2.1
/-- Strict positivity of charging efficiency for a physical storage unit. -/
theorem StorageUnit.IsPhysical.effCharge_pos {K : Type*} [Preorder K] [Zero K]
    {u : StorageUnit K} (hu : u.IsPhysical) : 0 < u.effCharge := by exact hu.2.2.1
/-- Strict positivity of discharging efficiency for a physical storage unit. -/
theorem StorageUnit.IsPhysical.effDischarge_pos {K : Type*} [Preorder K] [Zero K]
    {u : StorageUnit K} (hu : u.IsPhysical) : 0 < u.effDischarge := by exact hu.2.2.2.1
/-- State-of-charge bound ordering `socMin ≤ socMax` for a physical storage unit. -/
theorem StorageUnit.IsPhysical.socMin_le_socMax {K : Type*} [Preorder K] [Zero K]
    {u : StorageUnit K} (hu : u.IsPhysical) : u.socMin ≤ u.socMax := by exact hu.2.2.2.2

/-- Generation, non-served power, and storage parameters for a co-scheduling dispatch submodel. -/
@[ext] structure DispatchParameters (VRE Therm Stor : Type*) (K : Type*) where
  /-- Marginal generation cost of each variable renewable energy (VRE) unit. -/
  genCostVRE : VRE → K
  /-- Marginal generation cost of each thermal unit. -/
  genCostTherm : Therm → K
  /-- Value of lost load / penalty cost per unit of non-served power (NSP). -/
  nspCost : K
  /-- Installed nameplate capacity of each VRE unit. -/
  maxPowerVRE : VRE → K
  /-- Maximum power capacity of each thermal unit. -/
  maxPowerTherm : Therm → K
  /-- Technical and cost parameters of each energy storage unit. -/
  storage : Stor → StorageUnit K

/-- Eta expansion for `DispatchParameters`. -/
@[simp] theorem DispatchParameters.eta {VRE Therm Stor K : Type*}
    (P : DispatchParameters VRE Therm Stor K) :
    (⟨P.genCostVRE, P.genCostTherm, P.nspCost, P.maxPowerVRE, P.maxPowerTherm,
      P.storage⟩ : DispatchParameters VRE Therm Stor K) = P := by rfl

/-- Physical well-posedness of dispatch parameters: nonnegative VRE and thermal capacities and
physical storage units. -/
def DispatchParameters.IsPhysical {VRE Therm Stor K : Type*} [Preorder K] [Zero K]
    (P : DispatchParameters VRE Therm Stor K) : Prop :=
  (∀ v, 0 ≤ P.maxPowerVRE v) ∧ (∀ t, 0 ≤ P.maxPowerTherm t) ∧ (∀ s, (P.storage s).IsPhysical)
theorem DispatchParameters.isPhysical_def {VRE Therm Stor K : Type*} [Preorder K] [Zero K]
    (P : DispatchParameters VRE Therm Stor K) : P.IsPhysical = ((∀ v, 0 ≤ P.maxPowerVRE v) ∧
      (∀ t, 0 ≤ P.maxPowerTherm t) ∧ (∀ s, (P.storage s).IsPhysical)) := by rfl
@[grind =] theorem DispatchParameters.isPhysical_iff {VRE Therm Stor K : Type*}
    [Preorder K] [Zero K] (P : DispatchParameters VRE Therm Stor K) : P.IsPhysical ↔
      (∀ v, 0 ≤ P.maxPowerVRE v) ∧ (∀ t, 0 ≤ P.maxPowerTherm t) ∧
        (∀ s, (P.storage s).IsPhysical) := by rfl

/-- Nonnegativity of VRE nameplate capacity under physical dispatch parameters. -/
theorem DispatchParameters.IsPhysical.maxPowerVRE_nonneg {VRE Therm Stor K : Type*}
    [Preorder K] [Zero K] {P : DispatchParameters VRE Therm Stor K} (hP : P.IsPhysical)
    (v : VRE) : 0 ≤ P.maxPowerVRE v := by exact hP.1 v
/-- Nonnegativity of thermal capacity under physical dispatch parameters. -/
theorem DispatchParameters.IsPhysical.maxPowerTherm_nonneg {VRE Therm Stor K : Type*}
    [Preorder K] [Zero K] {P : DispatchParameters VRE Therm Stor K} (hP : P.IsPhysical)
    (t : Therm) : 0 ≤ P.maxPowerTherm t := by exact hP.2.1 t
/-- Physical well-posedness of each storage unit under physical dispatch parameters. -/
theorem DispatchParameters.IsPhysical.storage_isPhysical {VRE Therm Stor K : Type*}
    [Preorder K] [Zero K] {P : DispatchParameters VRE Therm Stor K} (hP : P.IsPhysical)
    (s : Stor) : (P.storage s).IsPhysical := by exact hP.2.2 s

/-- Time-step horizon data over `R` periods: period durations/weights, demands, and VRE
capacity factors. -/
@[ext] structure DispatchHorizon (VRE : Type*) (R : ℕ) (K : Type*) where
  /-- Duration or probability weight of each time period `r : Fin R`. -/
  weight : Fin R → K
  /-- Electrical power demand in each time period `r : Fin R`. -/
  demand : Fin R → K
  /-- Per-unit VRE availability capacity factor in period `r` for unit `v`. -/
  capFactor : Fin R → VRE → K

/-- Eta expansion for `DispatchHorizon`. -/
@[simp] theorem DispatchHorizon.eta {VRE : Type*} {R : ℕ} {K : Type*}
    (H : DispatchHorizon VRE R K) :
    (⟨H.weight, H.demand, H.capFactor⟩ : DispatchHorizon VRE R K) = H := by rfl

/-- Well-posedness of a dispatch horizon: strictly positive period weights, nonnegative demands,
and nonnegative VRE capacity factors. -/
def DispatchHorizon.IsWellPosed {VRE : Type*} {R : ℕ} {K : Type*} [Preorder K] [Zero K]
    (H : DispatchHorizon VRE R K) : Prop :=
  (∀ r, 0 < H.weight r) ∧ (∀ r, 0 ≤ H.demand r) ∧ (∀ r v, 0 ≤ H.capFactor r v)
theorem DispatchHorizon.isWellPosed_def {VRE : Type*} {R : ℕ} {K : Type*} [Preorder K] [Zero K]
    (H : DispatchHorizon VRE R K) : H.IsWellPosed =
      ((∀ r, 0 < H.weight r) ∧ (∀ r, 0 ≤ H.demand r) ∧ (∀ r v, 0 ≤ H.capFactor r v)) := by rfl
@[grind =] theorem DispatchHorizon.isWellPosed_iff {VRE : Type*} {R : ℕ} {K : Type*}
    [Preorder K] [Zero K] (H : DispatchHorizon VRE R K) : H.IsWellPosed ↔
      (∀ r, 0 < H.weight r) ∧ (∀ r, 0 ≤ H.demand r) ∧ (∀ r v, 0 ≤ H.capFactor r v) := by rfl

/-- Strict positivity of period weight in a well-posed horizon. -/
theorem DispatchHorizon.IsWellPosed.weight_pos {VRE : Type*} {R : ℕ} {K : Type*}
    [Preorder K] [Zero K] {H : DispatchHorizon VRE R K} (hH : H.IsWellPosed) (r : Fin R) :
    0 < H.weight r := by exact hH.1 r
/-- Nonnegativity of demand in a well-posed horizon. -/
theorem DispatchHorizon.IsWellPosed.demand_nonneg {VRE : Type*} {R : ℕ} {K : Type*}
    [Preorder K] [Zero K] {H : DispatchHorizon VRE R K} (hH : H.IsWellPosed) (r : Fin R) :
    0 ≤ H.demand r := by exact hH.2.1 r
/-- Nonnegativity of VRE capacity factor in a well-posed horizon. -/
theorem DispatchHorizon.IsWellPosed.capFactor_nonneg {VRE : Type*} {R : ℕ} {K : Type*}
    [Preorder K] [Zero K] {H : DispatchHorizon VRE R K} (hH : H.IsWellPosed) (r : Fin R)
    (v : VRE) : 0 ≤ H.capFactor r v := by exact hH.2.2 r v

/-- Primal dispatch decision variables over `R` time periods. -/
@[ext] structure DispatchSchedule (VRE Therm Stor : Type*) (R : ℕ) (K : Type*) where
  /-- VRE power dispatch in period `r` for unit `v`. -/
  genVRE : Fin R → VRE → K
  /-- Thermal power dispatch in period `r` for unit `t`. -/
  genTherm : Fin R → Therm → K
  /-- Non-served (curtailed load) power in period `r`. -/
  nsp : Fin R → K
  /-- Storage charging power in period `r` for unit `s`. -/
  charge : Fin R → Stor → K
  /-- Storage discharging power in period `r` for unit `s`. -/
  discharge : Fin R → Stor → K
  /-- Storage state of charge at the end of period `r` for unit `s`. -/
  soc : Fin R → Stor → K

/-- Eta expansion for `DispatchSchedule`. -/
@[simp] theorem DispatchSchedule.eta {VRE Therm Stor : Type*} {R : ℕ} {K : Type*}
    (x : DispatchSchedule VRE Therm Stor R K) :
    (⟨x.genVRE, x.genTherm, x.nsp, x.charge, x.discharge, x.soc⟩ :
      DispatchSchedule VRE Therm Stor R K) = x := by rfl

/-- Dual multipliers (shadow prices and bound multipliers) for the storage co-scheduling LP. -/
@[ext] structure DispatchDuals (VRE Therm Stor : Type*) (R : ℕ) (K : Type*) where
  /-- Shadow price of the period `r` power balance equality. -/
  muBal : Fin R → K
  /-- Lower-bound multiplier for thermal generation `0 ≤ genTherm r t`. -/
  lamThermLo : Fin R → Therm → K
  /-- Upper-bound multiplier for thermal generation `genTherm r t ≤ maxPowerTherm t`. -/
  lamThermHi : Fin R → Therm → K
  /-- Lower-bound multiplier for VRE generation `0 ≤ genVRE r v`. -/
  lamVRELo : Fin R → VRE → K
  /-- Upper-bound multiplier for VRE generation `genVRE r v ≤ maxPowerVRE v * capFactor r v`. -/
  lamVREHi : Fin R → VRE → K
  /-- Lower-bound multiplier for non-served power `0 ≤ nsp r`. -/
  lamNspLo : Fin R → K
  /-- Upper-bound multiplier for non-served power `nsp r ≤ demand r`. -/
  lamNspHi : Fin R → K
  /-- Shadow price of the initial (`r = 0`) and intra-period (`r ≥ 1`) state-of-charge
  conservation equations. -/
  muSoc : Fin R → Stor → K
  /-- Shadow price of the terminal cyclic state-of-charge equation `soc (R - 1) s = socMin`. -/
  muFin : Stor → K
  /-- Lower-bound multiplier for state of charge `socMin ≤ soc r s`. -/
  lamSocLo : Fin R → Stor → K
  /-- Upper-bound multiplier for state of charge `soc r s ≤ socMax`. -/
  lamSocHi : Fin R → Stor → K
  /-- Lower-bound multiplier for charging power `0 ≤ charge r s`. -/
  lamChargeLo : Fin R → Stor → K
  /-- Upper-bound multiplier for charging power `charge r s ≤ maxCharge`. -/
  lamChargeHi : Fin R → Stor → K
  /-- Lower-bound multiplier for discharging power `0 ≤ discharge r s`. -/
  lamDischargeLo : Fin R → Stor → K
  /-- Upper-bound multiplier for discharging power `discharge r s ≤ maxDischarge`. -/
  lamDischargeHi : Fin R → Stor → K

/-- Eta expansion for `DispatchDuals`. -/
@[simp] theorem DispatchDuals.eta {VRE Therm Stor : Type*} {R : ℕ} {K : Type*}
    (d : DispatchDuals VRE Therm Stor R K) :
    (⟨d.muBal, d.lamThermLo, d.lamThermHi, d.lamVRELo, d.lamVREHi, d.lamNspLo, d.lamNspHi,
      d.muSoc, d.muFin, d.lamSocLo, d.lamSocHi, d.lamChargeLo, d.lamChargeHi,
      d.lamDischargeLo, d.lamDischargeHi⟩ :
      DispatchDuals VRE Therm Stor R K) = d := by rfl

end Carriers

/-! ### 2. Primal Objective, Constraints, Feasibility, and Optimality -/

section Primal

/-- Weighted multi-period dispatch objective value of schedule `x` under parameters `P` and
horizon `H`. -/
def DispatchSchedule.objective {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (x : DispatchSchedule VRE Therm Stor R K) (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) : K :=
  ∑ r : Fin R, H.weight r *
    ((∑ v : VRE, P.genCostVRE v * x.genVRE r v) +
      (∑ t : Therm, P.genCostTherm t * x.genTherm r t) +
      (∑ s : Stor, (P.storage s).disCost * x.discharge r s) + P.nspCost * x.nsp r)
theorem DispatchSchedule.objective_def {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (x : DispatchSchedule VRE Therm Stor R K) (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) : x.objective P H = ∑ r : Fin R, H.weight r *
      ((∑ v : VRE, P.genCostVRE v * x.genVRE r v) +
        (∑ t : Therm, P.genCostTherm t * x.genTherm r t) +
        (∑ s : Stor, (P.storage s).disCost * x.discharge r s) + P.nspCost * x.nsp r) := by rfl
@[simp, grind =] theorem DispatchSchedule.objective_eq {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (x : DispatchSchedule VRE Therm Stor R K) (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) : x.objective P H = ∑ r : Fin R, H.weight r *
      ((∑ v : VRE, P.genCostVRE v * x.genVRE r v) +
        (∑ t : Therm, P.genCostTherm t * x.genTherm r t) +
        (∑ s : Stor, (P.storage s).disCost * x.discharge r s) + P.nspCost * x.nsp r) := by rfl

/-- Total expected dispatch objective summed across an indexed family of horizons `H i` and
schedules `x i`. -/
def multiDispatchObjective {ι VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype ι] [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (P : DispatchParameters VRE Therm Stor K) (H : ι → DispatchHorizon VRE R K)
    (x : ι → DispatchSchedule VRE Therm Stor R K) : K :=
  ∑ i : ι, (x i).objective P (H i)
theorem multiDispatchObjective_def {ι VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype ι] [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (P : DispatchParameters VRE Therm Stor K) (H : ι → DispatchHorizon VRE R K)
    (x : ι → DispatchSchedule VRE Therm Stor R K) :
    multiDispatchObjective P H x = ∑ i : ι, (x i).objective P (H i) := by rfl
@[simp, grind =] theorem multiDispatchObjective_eq {ι VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype ι] [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (P : DispatchParameters VRE Therm Stor K) (H : ι → DispatchHorizon VRE R K)
    (x : ι → DispatchSchedule VRE Therm Stor R K) :
    multiDispatchObjective P H x = ∑ i : ι, (x i).objective P (H i) := by rfl

/-- Period-by-period active power balance: VRE generation plus thermal generation plus net
storage discharge plus non-served power equals period demand. -/
def IsPowerBalanced {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [AddCommMonoid K] [Sub K]
    (_P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ r : Fin R, (∑ v : VRE, x.genVRE r v) + (∑ t : Therm, x.genTherm r t) +
    (∑ s : Stor, (x.discharge r s - x.charge r s)) + x.nsp r = H.demand r
theorem isPowerBalanced_def {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [AddCommMonoid K] [Sub K]
    (_P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) : IsPowerBalanced _P H x = ∀ r : Fin R,
      (∑ v : VRE, x.genVRE r v) + (∑ t : Therm, x.genTherm r t) +
        (∑ s : Stor, (x.discharge r s - x.charge r s)) + x.nsp r = H.demand r := by rfl
@[grind =] theorem isPowerBalanced_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [AddCommMonoid K] [Sub K]
    (_P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) : IsPowerBalanced _P H x ↔ ∀ r : Fin R,
      (∑ v : VRE, x.genVRE r v) + (∑ t : Therm, x.genTherm r t) +
        (∑ s : Stor, (x.discharge r s - x.charge r s)) + x.nsp r = H.demand r := by rfl

/-- Thermal dispatch box bounds `0 ≤ x.genTherm r t ≤ P.maxPowerTherm t`. -/
def IsThermWithinBounds {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ (r : Fin R) (t : Therm), 0 ≤ x.genTherm r t ∧ x.genTherm r t ≤ P.maxPowerTherm t
theorem isThermWithinBounds_def {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsThermWithinBounds P x =
      ∀ (r : Fin R) (t : Therm), 0 ≤ x.genTherm r t ∧ x.genTherm r t ≤ P.maxPowerTherm t := by rfl
@[grind =] theorem isThermWithinBounds_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Preorder K] [Zero K] (P : DispatchParameters VRE Therm Stor K)
    (x : DispatchSchedule VRE Therm Stor R K) : IsThermWithinBounds P x ↔
      ∀ (r : Fin R) (t : Therm), 0 ≤ x.genTherm r t ∧ x.genTherm r t ≤ P.maxPowerTherm t := by rfl

/-- VRE dispatch availability bounds `0 ≤ x.genVRE r v ≤ P.maxPowerVRE v * H.capFactor r v`. -/
def IsVREWithinBounds {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K] [Mul K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ (r : Fin R) (v : VRE), 0 ≤ x.genVRE r v ∧ x.genVRE r v ≤ P.maxPowerVRE v * H.capFactor r v
theorem isVREWithinBounds_def {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K] [Mul K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) : IsVREWithinBounds P H x = ∀ (r : Fin R) (v : VRE),
      0 ≤ x.genVRE r v ∧ x.genVRE r v ≤ P.maxPowerVRE v * H.capFactor r v := by rfl
@[grind =] theorem isVREWithinBounds_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Preorder K] [Zero K] [Mul K] (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsVREWithinBounds P H x ↔ ∀ (r : Fin R) (v : VRE),
      0 ≤ x.genVRE r v ∧ x.genVRE r v ≤ P.maxPowerVRE v * H.capFactor r v := by rfl

/-- Non-served power box bounds `0 ≤ x.nsp r ≤ H.demand r`. -/
def IsNspWithinBounds {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (H : DispatchHorizon VRE R K) (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ r : Fin R, 0 ≤ x.nsp r ∧ x.nsp r ≤ H.demand r
theorem isNspWithinBounds_def {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (H : DispatchHorizon VRE R K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsNspWithinBounds H x = ∀ r : Fin R, 0 ≤ x.nsp r ∧ x.nsp r ≤ H.demand r := by rfl
@[grind =] theorem isNspWithinBounds_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Preorder K] [Zero K] (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) :
    IsNspWithinBounds H x ↔ ∀ r : Fin R, 0 ≤ x.nsp r ∧ x.nsp r ≤ H.demand r := by rfl

/-- Initial period (`r = 0`) state-of-charge update starting from `socMin`. -/
def IsSocInitialized {VRE Therm Stor K : Type*} {R : ℕ} [Add K] [Sub K] [Mul K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ (h : 0 < R) (s : Stor), x.soc ⟨0, h⟩ s = (P.storage s).socMin + H.weight ⟨0, h⟩ *
    ((P.storage s).effCharge * x.charge ⟨0, h⟩ s -
      x.discharge ⟨0, h⟩ s / (P.storage s).effDischarge)
theorem isSocInitialized_def {VRE Therm Stor K : Type*} {R : ℕ} [Add K] [Sub K] [Mul K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) :
    IsSocInitialized P H x = ∀ (h : 0 < R) (s : Stor), x.soc ⟨0, h⟩ s = (P.storage s).socMin +
      H.weight ⟨0, h⟩ * ((P.storage s).effCharge * x.charge ⟨0, h⟩ s -
        x.discharge ⟨0, h⟩ s / (P.storage s).effDischarge) := by rfl
@[grind =] theorem isSocInitialized_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Add K] [Sub K] [Mul K] [Div K] (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsSocInitialized P H x ↔ ∀ (h : 0 < R) (s : Stor), x.soc ⟨0, h⟩ s = (P.storage s).socMin +
      H.weight ⟨0, h⟩ * ((P.storage s).effCharge * x.charge ⟨0, h⟩ s -
        x.discharge ⟨0, h⟩ s / (P.storage s).effDischarge) := by rfl

/-- Inter-period (`k + 1 < R`) state-of-charge transition equation. -/
def IsSocStepConsistent {VRE Therm Stor K : Type*} {R : ℕ} [Add K] [Sub K] [Mul K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < R) (s : Stor),
    x.soc ⟨k + 1, hk⟩ s = x.soc ⟨k, Nat.lt_of_succ_lt hk⟩ s + H.weight ⟨k + 1, hk⟩ *
      ((P.storage s).effCharge * x.charge ⟨k + 1, hk⟩ s -
        x.discharge ⟨k + 1, hk⟩ s / (P.storage s).effDischarge)
theorem isSocStepConsistent_def {VRE Therm Stor K : Type*} {R : ℕ} [Add K] [Sub K] [Mul K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) :
    IsSocStepConsistent P H x = ∀ (k : ℕ) (hk : k + 1 < R) (s : Stor),
      x.soc ⟨k + 1, hk⟩ s = x.soc ⟨k, Nat.lt_of_succ_lt hk⟩ s + H.weight ⟨k + 1, hk⟩ *
        ((P.storage s).effCharge * x.charge ⟨k + 1, hk⟩ s -
          x.discharge ⟨k + 1, hk⟩ s / (P.storage s).effDischarge) := by rfl
@[grind =] theorem isSocStepConsistent_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Add K] [Sub K] [Mul K] [Div K] (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsSocStepConsistent P H x ↔ ∀ (k : ℕ) (hk : k + 1 < R) (s : Stor),
      x.soc ⟨k + 1, hk⟩ s = x.soc ⟨k, Nat.lt_of_succ_lt hk⟩ s + H.weight ⟨k + 1, hk⟩ *
        ((P.storage s).effCharge * x.charge ⟨k + 1, hk⟩ s -
          x.discharge ⟨k + 1, hk⟩ s / (P.storage s).effDischarge) := by rfl

/-- Terminal cyclic boundary condition requiring final state of charge to return to `socMin`. -/
def IsSocTerminal {VRE Therm Stor K : Type*} {R : ℕ}
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ (h : 0 < R) (s : Stor), x.soc ⟨R - 1, Nat.sub_lt h Nat.zero_lt_one⟩ s = (P.storage s).socMin
theorem isSocTerminal_def {VRE Therm Stor K : Type*} {R : ℕ}
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsSocTerminal P x = ∀ (h : 0 < R) (s : Stor),
      x.soc ⟨R - 1, Nat.sub_lt h Nat.zero_lt_one⟩ s = (P.storage s).socMin := by rfl
@[grind =] theorem isSocTerminal_iff {VRE Therm Stor K : Type*} {R : ℕ}
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsSocTerminal P x ↔ ∀ (h : 0 < R) (s : Stor),
      x.soc ⟨R - 1, Nat.sub_lt h Nat.zero_lt_one⟩ s = (P.storage s).socMin := by rfl

/-- State-of-charge box bounds `(P.storage s).socMin ≤ x.soc r s ≤ (P.storage s).socMax`. -/
def IsSocWithinBounds {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K]
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ (r : Fin R) (s : Stor), (P.storage s).socMin ≤ x.soc r s ∧ x.soc r s ≤ (P.storage s).socMax
theorem isSocWithinBounds_def {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K]
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsSocWithinBounds P x = ∀ (r : Fin R) (s : Stor),
      (P.storage s).socMin ≤ x.soc r s ∧ x.soc r s ≤ (P.storage s).socMax := by rfl
@[grind =] theorem isSocWithinBounds_iff {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K]
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsSocWithinBounds P x ↔ ∀ (r : Fin R) (s : Stor),
      (P.storage s).socMin ≤ x.soc r s ∧ x.soc r s ≤ (P.storage s).socMax := by rfl

/-- Storage charging power bounds `0 ≤ x.charge r s ≤ (P.storage s).maxCharge`. -/
def IsChargeWithinBounds {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ (r : Fin R) (s : Stor), 0 ≤ x.charge r s ∧ x.charge r s ≤ (P.storage s).maxCharge
theorem isChargeWithinBounds_def {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsChargeWithinBounds P x = ∀ (r : Fin R) (s : Stor),
      0 ≤ x.charge r s ∧ x.charge r s ≤ (P.storage s).maxCharge := by rfl
@[grind =] theorem isChargeWithinBounds_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Preorder K] [Zero K] (P : DispatchParameters VRE Therm Stor K)
    (x : DispatchSchedule VRE Therm Stor R K) : IsChargeWithinBounds P x ↔
      ∀ (r : Fin R) (s : Stor), 0 ≤ x.charge r s ∧ x.charge r s ≤ (P.storage s).maxCharge := by rfl

/-- Storage discharging power bounds `0 ≤ x.discharge r s ≤ (P.storage s).maxDischarge`. -/
def IsDischargeWithinBounds {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  ∀ (r : Fin R) (s : Stor), 0 ≤ x.discharge r s ∧ x.discharge r s ≤ (P.storage s).maxDischarge
theorem isDischargeWithinBounds_def {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (x : DispatchSchedule VRE Therm Stor R K) :
    IsDischargeWithinBounds P x = ∀ (r : Fin R) (s : Stor),
      0 ≤ x.discharge r s ∧ x.discharge r s ≤ (P.storage s).maxDischarge := by rfl
@[grind =] theorem isDischargeWithinBounds_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Preorder K] [Zero K] (P : DispatchParameters VRE Therm Stor K)
    (x : DispatchSchedule VRE Therm Stor R K) : IsDischargeWithinBounds P x ↔
      ∀ (r : Fin R) (s : Stor),
        0 ≤ x.discharge r s ∧ x.discharge r s ≤ (P.storage s).maxDischarge := by rfl

/-- Joint primal feasibility for the time-coupled storage co-scheduling LP. -/
def IsDispatchPrimalFeasible {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  IsPowerBalanced P H x ∧ IsThermWithinBounds P x ∧ IsVREWithinBounds P H x ∧
    IsNspWithinBounds H x ∧ IsSocInitialized P H x ∧ IsSocStepConsistent P H x ∧
    IsSocTerminal P x ∧ IsSocWithinBounds P x ∧ IsChargeWithinBounds P x ∧
    IsDischargeWithinBounds P x
theorem isDispatchPrimalFeasible_def {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) :
    IsDispatchPrimalFeasible P H x = (IsPowerBalanced P H x ∧ IsThermWithinBounds P x ∧
      IsVREWithinBounds P H x ∧ IsNspWithinBounds H x ∧ IsSocInitialized P H x ∧
      IsSocStepConsistent P H x ∧ IsSocTerminal P x ∧ IsSocWithinBounds P x ∧
      IsChargeWithinBounds P x ∧ IsDischargeWithinBounds P x) := by rfl
@[grind =] theorem isDispatchPrimalFeasible_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) :
    IsDispatchPrimalFeasible P H x ↔ IsPowerBalanced P H x ∧ IsThermWithinBounds P x ∧
      IsVREWithinBounds P H x ∧ IsNspWithinBounds H x ∧ IsSocInitialized P H x ∧
      IsSocStepConsistent P H x ∧ IsSocTerminal P x ∧ IsSocWithinBounds P x ∧
      IsChargeWithinBounds P x ∧ IsDischargeWithinBounds P x := by rfl

section PrimalFeasibleProjections
variable {VRE Therm Stor K : Type*} {R : ℕ}
  [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
  {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
  {x : DispatchSchedule VRE Therm Stor R K}

/-- Power balance projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.powerBalanced (hx : IsDispatchPrimalFeasible P H x) :
    IsPowerBalanced P H x := by exact hx.1
/-- Thermal box bounds projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.thermWithinBounds (hx : IsDispatchPrimalFeasible P H x) :
    IsThermWithinBounds P x := by exact hx.2.1
/-- VRE box bounds projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.vreWithinBounds (hx : IsDispatchPrimalFeasible P H x) :
    IsVREWithinBounds P H x := by exact hx.2.2.1
/-- NSP box bounds projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.nspWithinBounds (hx : IsDispatchPrimalFeasible P H x) :
    IsNspWithinBounds H x := by exact hx.2.2.2.1
/-- Initial SOC projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.socInitialized (hx : IsDispatchPrimalFeasible P H x) :
    IsSocInitialized P H x := by exact hx.2.2.2.2.1
/-- Step SOC projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.socStepConsistent (hx : IsDispatchPrimalFeasible P H x) :
    IsSocStepConsistent P H x := by exact hx.2.2.2.2.2.1
/-- Terminal SOC projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.socTerminal (hx : IsDispatchPrimalFeasible P H x) :
    IsSocTerminal P x := by exact hx.2.2.2.2.2.2.1
/-- SOC box bounds projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.socWithinBounds (hx : IsDispatchPrimalFeasible P H x) :
    IsSocWithinBounds P x := by exact hx.2.2.2.2.2.2.2.1
/-- Charge box bounds projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.chargeWithinBounds (hx : IsDispatchPrimalFeasible P H x) :
    IsChargeWithinBounds P x := by exact hx.2.2.2.2.2.2.2.2.1
/-- Discharge box bounds projection from `IsDispatchPrimalFeasible`. -/
theorem IsDispatchPrimalFeasible.dischargeWithinBounds (hx : IsDispatchPrimalFeasible P H x) :
    IsDischargeWithinBounds P x := by exact hx.2.2.2.2.2.2.2.2.2

end PrimalFeasibleProjections

/-- Primal optimality for the time-coupled storage co-scheduling LP: `x` is primal feasible and
minimizes `x.objective P H` over all primal feasible schedules. -/
def IsDispatchPrimalOptimal {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) : Prop :=
  IsDispatchPrimalFeasible P H x ∧
    ∀ x', IsDispatchPrimalFeasible P H x' → x.objective P H ≤ x'.objective P H
theorem isDispatchPrimalOptimal_def {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) :
    IsDispatchPrimalOptimal P H x = (IsDispatchPrimalFeasible P H x ∧
      ∀ x', IsDispatchPrimalFeasible P H x' → x.objective P H ≤ x'.objective P H) := by rfl
@[grind =] theorem isDispatchPrimalOptimal_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) :
    IsDispatchPrimalOptimal P H x ↔ IsDispatchPrimalFeasible P H x ∧
      ∀ x', IsDispatchPrimalFeasible P H x' → x.objective P H ≤ x'.objective P H := by rfl

/-- Primal feasibility projection from `IsDispatchPrimalOptimal`. -/
theorem IsDispatchPrimalOptimal.isDispatchPrimalFeasible {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} (hx : IsDispatchPrimalOptimal P H x) :
    IsDispatchPrimalFeasible P H x := by exact hx.1
/-- Objective minimality projection from `IsDispatchPrimalOptimal`. -/
theorem IsDispatchPrimalOptimal.objective_le {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x x' : DispatchSchedule VRE Therm Stor R K} (hx : IsDispatchPrimalOptimal P H x)
    (hx' : IsDispatchPrimalFeasible P H x') :
    x.objective P H ≤ x'.objective P H := by exact hx.2 x' hx'

/-- When `R = 1` (single unlinked period), initial and terminal state-of-charge constraints force
zero net energy injection `(P.storage s).effCharge * x.charge 0 s - x.discharge 0 s /
(P.storage s).effDischarge = 0` for every storage unit `s`. -/
theorem IsDispatchPrimalFeasible.unlinked_netCharge_eq_zero
    {VRE Therm Stor K : Type*} [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [CommRing K] [PartialOrder K] [IsOrderedRing K] [NoZeroDivisors K] [Div K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE 1 K}
    {x : DispatchSchedule VRE Therm Stor 1 K}
    (hx : IsDispatchPrimalFeasible P H x) (hH : H.IsWellPosed) (s : Stor) :
    (P.storage s).effCharge * x.charge 0 s - x.discharge 0 s / (P.storage s).effDischarge = 0 := by
  have hinit := hx.socInitialized Nat.zero_lt_one s
  have hterm := hx.socTerminal Nat.zero_lt_one s
  change x.soc 0 s = (P.storage s).socMin at hterm
  change x.soc 0 s = (P.storage s).socMin + H.weight 0 *
    ((P.storage s).effCharge * x.charge 0 s - x.discharge 0 s / (P.storage s).effDischarge) at hinit
  rw [hterm] at hinit
  have hmul : H.weight 0 * ((P.storage s).effCharge * x.charge 0 s -
      x.discharge 0 s / (P.storage s).effDischarge) = 0 := by linear_combination -hinit
  exact (mul_eq_zero.mp hmul).resolve_left (hH.weight_pos 0).ne'

private lemma unlinked_discharge_eq_mul_charge
    {VRE Therm Stor K : Type*} [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE 1 K}
    {x : DispatchSchedule VRE Therm Stor 1 K}
    (hx : IsDispatchPrimalFeasible P H x) (hP : P.IsPhysical) (hH : H.IsWellPosed) (s : Stor) :
    x.discharge 0 s = (P.storage s).effCharge * (P.storage s).effDischarge * x.charge 0 s := by
  have hdiv : x.discharge 0 s / (P.storage s).effDischarge =
      (P.storage s).effCharge * x.charge 0 s :=
    (sub_eq_zero.mp (hx.unlinked_netCharge_eq_zero hH s)).symm
  calc x.discharge 0 s
      = (x.discharge 0 s / (P.storage s).effDischarge) * (P.storage s).effDischarge :=
          (div_mul_cancel₀ _ (hP.storage_isPhysical s).effDischarge_pos.ne').symm
    _ = (P.storage s).effCharge * (P.storage s).effDischarge * x.charge 0 s := by rw [hdiv]; ring

private lemma unlinked_zero_storage_reduction
    {VRE Therm Stor K : Type*} [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE 1 K}
    {x : DispatchSchedule VRE Therm Stor 1 K}
    (hx : IsDispatchPrimalOptimal P H x) (hP : P.IsPhysical) (hH : H.IsWellPosed)
    (hrt : ∀ s', (P.storage s').effCharge * (P.storage s').effDischarge ≤ 1) (s : Stor) :
    let S := (∑ v, x.genVRE 0 v) + (∑ t, x.genTherm 0 t) + x.nsp 0
    let Δ := x.charge 0 s - x.discharge 0 s
    let θ := if S = 0 then (1 : K) else 1 - Δ / S
    0 ≤ Δ ∧ Δ ≤ S ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      H.weight 0 * ((1 - θ) * ((∑ v, P.genCostVRE v * x.genVRE 0 v) +
        (∑ t, P.genCostTherm t * x.genTherm 0 t) + P.nspCost * x.nsp 0) +
        (P.storage s).disCost * x.discharge 0 s) ≤ 0 := by
  classical
  intro S Δ θ
  have hfeas := hx.isDispatchPrimalFeasible
  have hle : ∀ s', x.discharge 0 s' ≤ x.charge 0 s' := fun s' ↦ by
    rw [unlinked_discharge_eq_mul_charge hfeas hP hH s']
    exact (mul_le_mul_of_nonneg_right (hrt s') (hfeas.chargeWithinBounds 0 s').1).trans_eq
      (one_mul _)
  have hΔ_nonneg : 0 ≤ Δ := sub_nonneg.mpr (hle s)
  have hbal := hfeas.powerBalanced 0
  have hS_eq : S = H.demand 0 + ∑ s', (x.charge 0 s' - x.discharge 0 s') := by
    have hbal' : S + ∑ s', (x.discharge 0 s' - x.charge 0 s') = H.demand 0 := by
      simp only [S]; linear_combination hbal
    have hneg : ∑ s', (x.discharge 0 s' - x.charge 0 s') =
        - ∑ s', (x.charge 0 s' - x.discharge 0 s') := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hneg] at hbal'; linear_combination hbal'
  have hΔ_le_S : Δ ≤ S := hS_eq ▸ (Finset.single_le_sum (fun s' _ ↦ sub_nonneg.mpr (hle s'))
    (Finset.mem_univ s)).trans (le_add_of_nonneg_left (hH.demand_nonneg 0))
  have hθ_bounds : 0 ≤ θ ∧ θ ≤ 1 ∧ θ * S = S - Δ := by
    by_cases hS0 : S = 0
    · have hΔ0 : Δ = 0 := le_antisymm (hΔ_le_S.trans_eq hS0) hΔ_nonneg
      simp [θ, hS0, hΔ0]
    · have hS_pos : 0 < S := lt_of_le_of_ne (hΔ_nonneg.trans hΔ_le_S) (Ne.symm hS0)
      simp only [θ, hS0, ↓reduceIte]
      exact ⟨sub_nonneg.mpr ((div_le_one hS_pos).mpr hΔ_le_S),
        sub_le_self 1 (div_nonneg hΔ_nonneg hS_pos.le),
        by rw [sub_mul, one_mul, div_mul_cancel₀ _ hS0]⟩
  rcases hθ_bounds with ⟨hθ0, hθ1, hθS⟩
  let x' : DispatchSchedule VRE Therm Stor 1 K :=
    { genVRE := fun _ v ↦ θ * x.genVRE 0 v, genTherm := fun _ t ↦ θ * x.genTherm 0 t
      nsp := fun _ ↦ θ * x.nsp 0, charge := fun _ s' ↦ if s' = s then 0 else x.charge 0 s'
      discharge := fun _ s' ↦ if s' = s then 0 else x.discharge 0 s'
      soc := fun _ s' ↦ if s' = s then (P.storage s).socMin else x.soc 0 s' }
  have hscale : ∀ {a b : K}, 0 ≤ a → a ≤ b → 0 ≤ θ * a ∧ θ * a ≤ b := fun ha hab ↦
    ⟨mul_nonneg hθ0 ha, (mul_le_mul_of_nonneg_right hθ1 ha).trans ((one_mul _).le.trans hab)⟩
  have hx' : IsDispatchPrimalFeasible P H x' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r
      have hsub : ∀ s', ((if s' = s then (0 : K) else x.discharge 0 s') -
          (if s' = s then (0 : K) else x.charge 0 s')) =
          (x.discharge 0 s' - x.charge 0 s') + if s' = s then Δ else 0 := fun s' ↦ by
        split_ifs with h <;> simp [Δ, h]
      simp only [x', hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
      have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := by rfl
      have hmulS : θ * (∑ v, x.genVRE 0 v) + θ * (∑ t, x.genTherm 0 t) + θ * x.nsp 0 = θ * S := by
        simp only [S]; ring
      rw [h0]; linear_combination hmulS + hθS + hbal
    · intro r t; fin_cases r
      exact hscale (hfeas.thermWithinBounds 0 t).1 (hfeas.thermWithinBounds 0 t).2
    · intro r v; fin_cases r
      exact hscale (hfeas.vreWithinBounds 0 v).1 (hfeas.vreWithinBounds 0 v).2
    · intro r; fin_cases r
      exact hscale (hfeas.nspWithinBounds 0).1 (hfeas.nspWithinBounds 0).2
    · intro h s'; by_cases hs' : s' = s
      · subst hs'; simp [x']
      · simpa [x', hs'] using hfeas.socInitialized h s'
    · intro k hk; omega
    · intro h s'; by_cases hs' : s' = s
      · subst hs'; simp [x']
      · simpa [x', hs'] using hfeas.socTerminal h s'
    · intro r s'; fin_cases r; by_cases hs' : s' = s
      · subst hs'; simp [x', (hP.storage_isPhysical s').socMin_le_socMax]
      · simpa [x', hs'] using hfeas.socWithinBounds 0 s'
    · intro r s'; fin_cases r; by_cases hs' : s' = s
      · subst hs'; simp [x', (hP.storage_isPhysical s').maxCharge_nonneg]
      · simpa [x', hs'] using hfeas.chargeWithinBounds 0 s'
    · intro r s'; fin_cases r; by_cases hs' : s' = s
      · subst hs'; simp [x', (hP.storage_isPhysical s').maxDischarge_nonneg]
      · simpa [x', hs'] using hfeas.dischargeWithinBounds 0 s'
  have hobj_le := hx.objective_le hx'
  refine ⟨hΔ_nonneg, hΔ_le_S, hθ0, hθ1, ?_⟩
  have hdiff : x.objective P H - x'.objective P H =
      H.weight 0 * ((1 - θ) * ((∑ v, P.genCostVRE v * x.genVRE 0 v) +
        (∑ t, P.genCostTherm t * x.genTherm 0 t) + P.nspCost * x.nsp 0) +
        (P.storage s).disCost * x.discharge 0 s) := by
    simp only [DispatchSchedule.objective_eq, Fin.sum_univ_one, Fin.isValue, x']
    have hdis_split : (∑ s', (P.storage s').disCost *
        (if s' = s then (0 : K) else x.discharge 0 s')) =
        (∑ s', (P.storage s').disCost * x.discharge 0 s') -
          (P.storage s).disCost * x.discharge 0 s := by
      have hite : ∀ s', (P.storage s').disCost * (if s' = s then (0 : K) else x.discharge 0 s') =
          (P.storage s').disCost * x.discharge 0 s' -
            if s' = s then (P.storage s).disCost * x.discharge 0 s else 0 := fun s' ↦ by
        split_ifs with h <;> simp [h]
      simp [hite, Finset.sum_sub_distrib]
    have hv : (∑ v, P.genCostVRE v * (θ * x.genVRE 0 v)) =
        θ * ∑ v, P.genCostVRE v * x.genVRE 0 v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    have ht : (∑ t, P.genCostTherm t * (θ * x.genTherm 0 t)) =
        θ * ∑ t, P.genCostTherm t * x.genTherm 0 t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hv, ht, hdis_split]; ring
  linarith

/-- For `R = 1`, if all marginal costs are nonnegative, round-trip efficiencies satisfy
`effCharge * effDischarge ≤ 1`, and storage unit `s` has strictly positive discharge cost
`0 < (P.storage s).disCost`, then any primal optimal schedule has zero charge and discharge for
unit `s`. -/
theorem IsDispatchPrimalOptimal.unlinked_charge_discharge_eq_zero_of_disCost_pos
    {VRE Therm Stor K : Type*} [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE 1 K}
    {x : DispatchSchedule VRE Therm Stor 1 K}
    (hx : IsDispatchPrimalOptimal P H x) (hP : P.IsPhysical) (hH : H.IsWellPosed)
    (hcVRE : ∀ v, 0 ≤ P.genCostVRE v) (hcTherm : ∀ t, 0 ≤ P.genCostTherm t)
    (hcNsp : 0 ≤ P.nspCost)
    (hrt : ∀ s', (P.storage s').effCharge * (P.storage s').effDischarge ≤ 1)
    {s : Stor} (hdis : 0 < (P.storage s).disCost) :
    x.charge 0 s = 0 ∧ x.discharge 0 s = 0 := by
  have hfeas := hx.isDispatchPrimalFeasible
  obtain ⟨_, _, _, hθ1, hgap⟩ := unlinked_zero_storage_reduction hx hP hH hrt s
  have hsupply_nonneg : 0 ≤ (∑ v, P.genCostVRE v * x.genVRE 0 v) +
      (∑ t, P.genCostTherm t * x.genTherm 0 t) + P.nspCost * x.nsp 0 :=
    add_nonneg (add_nonneg
      (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hcVRE v) (hfeas.vreWithinBounds 0 v).1)
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hcTherm t) (hfeas.thermWithinBounds 0 t).1))
      (mul_nonneg hcNsp (hfeas.nspWithinBounds 0).1)
  have hterm1 : 0 ≤ (1 - (if (∑ v, x.genVRE 0 v) + (∑ t, x.genTherm 0 t) + x.nsp 0 = 0
      then (1 : K) else 1 - (x.charge 0 s - x.discharge 0 s) /
        ((∑ v, x.genVRE 0 v) + (∑ t, x.genTherm 0 t) + x.nsp 0))) *
      ((∑ v, P.genCostVRE v * x.genVRE 0 v) +
        (∑ t, P.genCostTherm t * x.genTherm 0 t) + P.nspCost * x.nsp 0) :=
    mul_nonneg (sub_nonneg.mpr hθ1) hsupply_nonneg
  have hterm2 : 0 ≤ (P.storage s).disCost * x.discharge 0 s :=
    mul_nonneg hdis.le (hfeas.dischargeWithinBounds 0 s).1
  have hle0 : (1 - (if (∑ v, x.genVRE 0 v) + (∑ t, x.genTherm 0 t) + x.nsp 0 = 0
      then (1 : K) else 1 - (x.charge 0 s - x.discharge 0 s) /
        ((∑ v, x.genVRE 0 v) + (∑ t, x.genTherm 0 t) + x.nsp 0))) *
      ((∑ v, P.genCostVRE v * x.genVRE 0 v) +
        (∑ t, P.genCostTherm t * x.genTherm 0 t) + P.nspCost * x.nsp 0) +
      (P.storage s).disCost * x.discharge 0 s ≤ 0 := by
    by_contra hgt; push Not at hgt
    exact absurd (mul_pos (hH.weight_pos 0) hgt) (not_lt.mpr hgap)
  have hd0 : x.discharge 0 s = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hdis.ne'
  have hnet := hfeas.unlinked_netCharge_eq_zero hH s
  rw [hd0, zero_div, sub_zero] at hnet
  exact ⟨(mul_eq_zero.mp hnet).resolve_left (hP.storage_isPhysical s).effCharge_pos.ne', hd0⟩

/-- For `R = 1`, if generation and NSP marginal costs are strictly positive, discharge costs are
nonnegative, round-trip efficiencies satisfy `effCharge * effDischarge ≤ 1`, and storage unit `s`
has strictly lossy round-trip efficiency `(P.storage s).effCharge * (P.storage s).effDischarge < 1`,
then any primal optimal schedule has zero charge and discharge for unit `s`. -/
theorem IsDispatchPrimalOptimal.unlinked_charge_discharge_eq_zero_of_roundTrip_lt_one
    {VRE Therm Stor K : Type*} [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE 1 K}
    {x : DispatchSchedule VRE Therm Stor 1 K}
    (hx : IsDispatchPrimalOptimal P H x) (hP : P.IsPhysical) (hH : H.IsWellPosed)
    (hcVRE : ∀ v, 0 < P.genCostVRE v) (hcTherm : ∀ t, 0 < P.genCostTherm t)
    (hcDis : ∀ s', 0 ≤ (P.storage s').disCost) (hcNsp : 0 < P.nspCost)
    (hrt : ∀ s', (P.storage s').effCharge * (P.storage s').effDischarge ≤ 1)
    {s : Stor} (hrt_lt : (P.storage s).effCharge * (P.storage s).effDischarge < 1) :
    x.charge 0 s = 0 ∧ x.discharge 0 s = 0 := by
  have hfeas := hx.isDispatchPrimalFeasible
  obtain ⟨_, hΔ_le_S, _, _, hgap⟩ := unlinked_zero_storage_reduction hx hP hH hrt s
  have hc0 : x.charge 0 s = 0 := by
    by_contra hc_ne
    have hc_pos : 0 < x.charge 0 s :=
      lt_of_le_of_ne (hfeas.chargeWithinBounds 0 s).1 (Ne.symm hc_ne)
    have hΔ_pos : 0 < x.charge 0 s - x.discharge 0 s := by
      rw [unlinked_discharge_eq_mul_charge hfeas hP hH s]
      have hlt := mul_lt_mul_of_pos_right hrt_lt hc_pos
      linarith
    set S := (∑ v, x.genVRE 0 v) + (∑ t, x.genTherm 0 t) + x.nsp 0
    have hS_pos : 0 < S := hΔ_pos.trans_le hΔ_le_S
    have hone_sub : 1 - (if S = 0 then (1 : K) else 1 - (x.charge 0 s - x.discharge 0 s) / S) =
        (x.charge 0 s - x.discharge 0 s) / S := by
      split_ifs with h <;> [exact absurd h hS_pos.ne'; ring]
    have hsupply_pos : 0 < (∑ v, P.genCostVRE v * x.genVRE 0 v) +
        (∑ t, P.genCostTherm t * x.genTherm 0 t) + P.nspCost * x.nsp 0 := by
      by_contra hle0; push Not at hle0
      have hv_nn : ∀ v, 0 ≤ P.genCostVRE v * x.genVRE 0 v := fun v ↦
        mul_nonneg (hcVRE v).le (hfeas.vreWithinBounds 0 v).1
      have ht_nn : ∀ t, 0 ≤ P.genCostTherm t * x.genTherm 0 t := fun t ↦
        mul_nonneg (hcTherm t).le (hfeas.thermWithinBounds 0 t).1
      have hn_nn : 0 ≤ P.nspCost * x.nsp 0 := mul_nonneg hcNsp.le (hfeas.nspWithinBounds 0).1
      have hvs : 0 ≤ ∑ v, P.genCostVRE v * x.genVRE 0 v := Finset.sum_nonneg fun v _ ↦ hv_nn v
      have hts : 0 ≤ ∑ t, P.genCostTherm t * x.genTherm 0 t := Finset.sum_nonneg fun t _ ↦ ht_nn t
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hv_nn v).mp (by linarith)
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ ht_nn t).mp (by linarith)
      have hvx : ∑ v, x.genVRE 0 v = 0 := Finset.sum_eq_zero fun v hv ↦
        (mul_eq_zero.mp (hv0 v hv)).resolve_left (hcVRE v).ne'
      have htx : ∑ t, x.genTherm 0 t = 0 := Finset.sum_eq_zero fun t ht ↦
        (mul_eq_zero.mp (ht0 t ht)).resolve_left (hcTherm t).ne'
      have hnx : x.nsp 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hcNsp.ne'
      exact hS_pos.ne' (by simp [S, hvx, htx, hnx])
    rw [hone_sub] at hgap
    exact absurd (mul_pos (hH.weight_pos 0) (add_pos_of_pos_of_nonneg
      (mul_pos (div_pos hΔ_pos hS_pos) hsupply_pos)
      (mul_nonneg (hcDis s) (hfeas.dischargeWithinBounds 0 s).1))) (not_lt.mpr hgap)
  exact ⟨hc0, by rw [unlinked_discharge_eq_mul_charge hfeas hP hH s, hc0, mul_zero]⟩

/-- Nonnegativity of the dispatch objective for any primal feasible schedule when period weights
and all marginal costs are nonnegative. -/
theorem IsDispatchPrimalFeasible.objective_nonneg
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [CommRing K] [PartialOrder K] [IsOrderedRing K] [Div K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} (hx : IsDispatchPrimalFeasible P H x)
    (hw : ∀ r, 0 ≤ H.weight r) (hcVRE : ∀ v, 0 ≤ P.genCostVRE v)
    (hcTherm : ∀ t, 0 ≤ P.genCostTherm t) (hcDis : ∀ s, 0 ≤ (P.storage s).disCost)
    (hcNsp : 0 ≤ P.nspCost) : 0 ≤ x.objective P H := by
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (add_nonneg (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hcVRE v) (hx.vreWithinBounds r v).1)
    (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hcTherm t) (hx.thermWithinBounds r t).1))
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hcDis s) (hx.dischargeWithinBounds r s).1))
    (mul_nonneg hcNsp (hx.nspWithinBounds r).1))

/-- Baseline zero-generation, full non-served power schedule with storage held at `socMin`. -/
def nspDispatchSchedule {VRE Therm Stor K : Type*} {R : ℕ} [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K) :
    DispatchSchedule VRE Therm Stor R K where
  genVRE := 0
  genTherm := 0
  nsp := H.demand
  charge := 0
  discharge := 0
  soc := fun _ s ↦ (P.storage s).socMin
theorem nspDispatchSchedule_def {VRE Therm Stor K : Type*} {R : ℕ} [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K) :
    nspDispatchSchedule P H = ⟨0, 0, H.demand, 0, 0, fun _ s ↦ (P.storage s).socMin⟩ := by rfl
@[simp, grind =] theorem nspDispatchSchedule_genVRE {VRE Therm Stor K : Type*} {R : ℕ} [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (r : Fin R) (v : VRE) : (nspDispatchSchedule P H).genVRE r v = 0 := by rfl
@[simp, grind =] theorem nspDispatchSchedule_genTherm {VRE Therm Stor K : Type*} {R : ℕ} [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (r : Fin R) (t : Therm) : (nspDispatchSchedule P H).genTherm r t = 0 := by rfl
@[simp, grind =] theorem nspDispatchSchedule_nsp {VRE Therm Stor K : Type*} {R : ℕ} [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (r : Fin R) : (nspDispatchSchedule P H).nsp r = H.demand r := by rfl
@[simp, grind =] theorem nspDispatchSchedule_charge {VRE Therm Stor K : Type*} {R : ℕ} [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (r : Fin R) (s : Stor) : (nspDispatchSchedule P H).charge r s = 0 := by rfl
@[simp, grind =] theorem nspDispatchSchedule_discharge {VRE Therm Stor K : Type*} {R : ℕ}
    [Zero K] (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (r : Fin R) (s : Stor) : (nspDispatchSchedule P H).discharge r s = 0 := by rfl
@[simp, grind =] theorem nspDispatchSchedule_soc {VRE Therm Stor K : Type*} {R : ℕ} [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (r : Fin R) (s : Stor) : (nspDispatchSchedule P H).soc r s = (P.storage s).socMin := by rfl

/-- Unconditional primal feasibility of `nspDispatchSchedule P H` for any physical dispatch
parameters `P` and well-posed horizon `H`. -/
theorem nspDispatchSchedule_isDispatchPrimalFeasible
    {VRE Therm Stor K : Type*} {R : ℕ} [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [PartialOrder K] [IsOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    (hP : P.IsPhysical) (hH : H.IsWellPosed) :
    IsDispatchPrimalFeasible P H (nspDispatchSchedule P H) := by
  refine ⟨fun r ↦ by simp, fun r t ↦ ⟨le_rfl, hP.maxPowerTherm_nonneg t⟩,
    fun r v ↦ ⟨le_rfl, mul_nonneg (hP.maxPowerVRE_nonneg v) (hH.capFactor_nonneg r v)⟩,
    fun r ↦ ⟨hH.demand_nonneg r, le_rfl⟩, fun h s ↦ by simp, fun k hk s ↦ by simp,
    fun h s ↦ by simp, fun r s ↦ ⟨le_rfl, (hP.storage_isPhysical s).socMin_le_socMax⟩,
    fun r s ↦ ⟨le_rfl, (hP.storage_isPhysical s).maxCharge_nonneg⟩,
    fun r s ↦ ⟨le_rfl, (hP.storage_isPhysical s).maxDischarge_nonneg⟩⟩

end Primal

/-! ### 3. Dual Objective, KKT Stationarity, Weak Duality, and Strong KKT Existence -/

section Dual

/-- Next-period state-of-charge shadow price multiplier: `-d.muSoc ⟨r.val + 1, h⟩ s` for
interior periods `r.val + 1 < R`, and `d.muFin s` at the terminal period `r.val + 1 = R`
(unifying `R = 0`, `R = 1`, and `R ≥ 2`). -/
def nextSocMultiplier {VRE Therm Stor K : Type*} {R : ℕ} [Neg K]
    (d : DispatchDuals VRE Therm Stor R K) (r : Fin R) (s : Stor) : K :=
  if h : r.val + 1 < R then -d.muSoc ⟨r.val + 1, h⟩ s else d.muFin s

theorem nextSocMultiplier_def {VRE Therm Stor K : Type*} {R : ℕ} [Neg K]
    (d : DispatchDuals VRE Therm Stor R K) (r : Fin R) (s : Stor) :
    nextSocMultiplier d r s =
      if h : r.val + 1 < R then -d.muSoc ⟨r.val + 1, h⟩ s else d.muFin s := by rfl

@[simp, grind =] theorem nextSocMultiplier_lt {VRE Therm Stor K : Type*} {R : ℕ} [Neg K]
    (d : DispatchDuals VRE Therm Stor R K) {r : Fin R} (h : r.val + 1 < R) (s : Stor) :
    nextSocMultiplier d r s = -d.muSoc ⟨r.val + 1, h⟩ s := by exact dite_eq_left h

@[simp, grind =] theorem nextSocMultiplier_last {VRE Therm Stor K : Type*} {R : ℕ} [Neg K]
    (d : DispatchDuals VRE Therm Stor R K) {r : Fin R} (h : ¬ r.val + 1 < R) (s : Stor) :
    nextSocMultiplier d r s = d.muFin s := by exact dite_eq_right h

/-- Nonnegativity of all inequality bound dual multipliers in `d`. -/
def IsDispatchDualNonneg {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (d : DispatchDuals VRE Therm Stor R K) : Prop :=
  (∀ r t, 0 ≤ d.lamThermLo r t ∧ 0 ≤ d.lamThermHi r t) ∧
  (∀ r v, 0 ≤ d.lamVRELo r v ∧ 0 ≤ d.lamVREHi r v) ∧
  (∀ r, 0 ≤ d.lamNspLo r ∧ 0 ≤ d.lamNspHi r) ∧
  (∀ r s, 0 ≤ d.lamSocLo r s ∧ 0 ≤ d.lamSocHi r s) ∧
  (∀ r s, 0 ≤ d.lamChargeLo r s ∧ 0 ≤ d.lamChargeHi r s) ∧
  (∀ r s, 0 ≤ d.lamDischargeLo r s ∧ 0 ≤ d.lamDischargeHi r s)

theorem isDispatchDualNonneg_def {VRE Therm Stor K : Type*} {R : ℕ} [Preorder K] [Zero K]
    (d : DispatchDuals VRE Therm Stor R K) :
    IsDispatchDualNonneg d = ((∀ r t, 0 ≤ d.lamThermLo r t ∧ 0 ≤ d.lamThermHi r t) ∧
      (∀ r v, 0 ≤ d.lamVRELo r v ∧ 0 ≤ d.lamVREHi r v) ∧
      (∀ r, 0 ≤ d.lamNspLo r ∧ 0 ≤ d.lamNspHi r) ∧
      (∀ r s, 0 ≤ d.lamSocLo r s ∧ 0 ≤ d.lamSocHi r s) ∧
      (∀ r s, 0 ≤ d.lamChargeLo r s ∧ 0 ≤ d.lamChargeHi r s) ∧
      (∀ r s, 0 ≤ d.lamDischargeLo r s ∧ 0 ≤ d.lamDischargeHi r s)) := by rfl

@[grind =] theorem isDispatchDualNonneg_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Preorder K] [Zero K] (d : DispatchDuals VRE Therm Stor R K) :
    IsDispatchDualNonneg d ↔ (∀ r t, 0 ≤ d.lamThermLo r t ∧ 0 ≤ d.lamThermHi r t) ∧
      (∀ r v, 0 ≤ d.lamVRELo r v ∧ 0 ≤ d.lamVREHi r v) ∧
      (∀ r, 0 ≤ d.lamNspLo r ∧ 0 ≤ d.lamNspHi r) ∧
      (∀ r s, 0 ≤ d.lamSocLo r s ∧ 0 ≤ d.lamSocHi r s) ∧
      (∀ r s, 0 ≤ d.lamChargeLo r s ∧ 0 ≤ d.lamChargeHi r s) ∧
      (∀ r s, 0 ≤ d.lamDischargeLo r s ∧ 0 ≤ d.lamDischargeHi r s) := by rfl

/-- KKT first-order stationarity conditions of the Lagrangian with respect to `genVRE`, `genTherm`,
`nsp`, `charge`, `discharge`, and `soc`. -/
def IsDispatchStationary {VRE Therm Stor K : Type*} {R : ℕ} [CommRing K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) : Prop :=
  (∀ r v, H.weight r * P.genCostVRE v - d.muBal r - d.lamVRELo r v + d.lamVREHi r v = 0) ∧
  (∀ r t, H.weight r * P.genCostTherm t - d.muBal r - d.lamThermLo r t + d.lamThermHi r t = 0) ∧
  (∀ r, H.weight r * P.nspCost - d.muBal r - d.lamNspLo r + d.lamNspHi r = 0) ∧
  (∀ r s, d.muBal r - H.weight r * (P.storage s).effCharge * d.muSoc r s -
    d.lamChargeLo r s + d.lamChargeHi r s = 0) ∧
  (∀ r s, H.weight r * (P.storage s).disCost - d.muBal r +
    H.weight r * d.muSoc r s / (P.storage s).effDischarge -
    d.lamDischargeLo r s + d.lamDischargeHi r s = 0) ∧
  (∀ r s, d.muSoc r s + nextSocMultiplier d r s - d.lamSocLo r s + d.lamSocHi r s = 0)

theorem isDispatchStationary_def {VRE Therm Stor K : Type*} {R : ℕ} [CommRing K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) : IsDispatchStationary P H d =
      ((∀ r v, H.weight r * P.genCostVRE v - d.muBal r - d.lamVRELo r v + d.lamVREHi r v = 0) ∧
       (∀ r t, H.weight r * P.genCostTherm t - d.muBal r -
         d.lamThermLo r t + d.lamThermHi r t = 0) ∧
       (∀ r, H.weight r * P.nspCost - d.muBal r - d.lamNspLo r + d.lamNspHi r = 0) ∧
       (∀ r s, d.muBal r - H.weight r * (P.storage s).effCharge * d.muSoc r s -
         d.lamChargeLo r s + d.lamChargeHi r s = 0) ∧
       (∀ r s, H.weight r * (P.storage s).disCost - d.muBal r +
         H.weight r * d.muSoc r s / (P.storage s).effDischarge -
         d.lamDischargeLo r s + d.lamDischargeHi r s = 0) ∧
       (∀ r s, d.muSoc r s + nextSocMultiplier d r s -
         d.lamSocLo r s + d.lamSocHi r s = 0)) := by rfl

@[grind =] theorem isDispatchStationary_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [CommRing K] [Div K] (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) (d : DispatchDuals VRE Therm Stor R K) :
    IsDispatchStationary P H d ↔
      (∀ r v, H.weight r * P.genCostVRE v - d.muBal r - d.lamVRELo r v + d.lamVREHi r v = 0) ∧
      (∀ r t, H.weight r * P.genCostTherm t - d.muBal r -
        d.lamThermLo r t + d.lamThermHi r t = 0) ∧
      (∀ r, H.weight r * P.nspCost - d.muBal r - d.lamNspLo r + d.lamNspHi r = 0) ∧
      (∀ r s, d.muBal r - H.weight r * (P.storage s).effCharge * d.muSoc r s -
        d.lamChargeLo r s + d.lamChargeHi r s = 0) ∧
      (∀ r s, H.weight r * (P.storage s).disCost - d.muBal r +
        H.weight r * d.muSoc r s / (P.storage s).effDischarge -
        d.lamDischargeLo r s + d.lamDischargeHi r s = 0) ∧
      (∀ r s, d.muSoc r s + nextSocMultiplier d r s - d.lamSocLo r s + d.lamSocHi r s = 0) := by rfl

/-- Joint dual feasibility: dual nonnegativity together with KKT stationarity. -/
def IsDispatchDualFeasible {VRE Therm Stor K : Type*} {R : ℕ}
    [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) : Prop :=
  IsDispatchDualNonneg d ∧ IsDispatchStationary P H d

theorem isDispatchDualFeasible_def {VRE Therm Stor K : Type*} {R : ℕ}
    [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) :
    IsDispatchDualFeasible P H d = (IsDispatchDualNonneg d ∧ IsDispatchStationary P H d) := by rfl

@[simp, grind =] theorem isDispatchDualFeasible_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) :
    IsDispatchDualFeasible P H d ↔ IsDispatchDualNonneg d ∧ IsDispatchStationary P H d := by rfl

/-- Dual nonnegativity projection from `IsDispatchDualFeasible`. -/
theorem IsDispatchDualFeasible.nonneg {VRE Therm Stor K : Type*} {R : ℕ}
    [CommRing K] [PartialOrder K] [Div K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {d : DispatchDuals VRE Therm Stor R K} (hd : IsDispatchDualFeasible P H d) :
    IsDispatchDualNonneg d := by exact hd.1

/-- KKT stationarity projection from `IsDispatchDualFeasible`. -/
theorem IsDispatchDualFeasible.stationary {VRE Therm Stor K : Type*} {R : ℕ}
    [CommRing K] [PartialOrder K] [Div K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {d : DispatchDuals VRE Therm Stor R K} (hd : IsDispatchDualFeasible P H d) :
    IsDispatchStationary P H d := by exact hd.2

/-- Lagrangian dual objective value of dual multipliers `d` under parameters `P` and
horizon `H`. -/
def DispatchDuals.objective {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K]
    (d : DispatchDuals VRE Therm Stor R K) (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) : K :=
  (∑ r : Fin R, (d.muBal r * H.demand r -
    (∑ t : Therm, d.lamThermHi r t * P.maxPowerTherm t) -
    (∑ v : VRE, d.lamVREHi r v * (P.maxPowerVRE v * H.capFactor r v)) -
    d.lamNspHi r * H.demand r +
    (∑ s : Stor, (d.lamSocLo r s * (P.storage s).socMin -
      d.lamSocHi r s * (P.storage s).socMax -
      d.lamChargeHi r s * (P.storage s).maxCharge -
      d.lamDischargeHi r s * (P.storage s).maxDischarge)))) -
  (if h : 0 < R then
    ∑ s : Stor, (d.muSoc ⟨0, h⟩ s + d.muFin s) * (P.storage s).socMin else 0)

theorem DispatchDuals.objective_def {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K]
    (d : DispatchDuals VRE Therm Stor R K) (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) :
    d.objective P H = (∑ r : Fin R, (d.muBal r * H.demand r -
      (∑ t : Therm, d.lamThermHi r t * P.maxPowerTherm t) -
      (∑ v : VRE, d.lamVREHi r v * (P.maxPowerVRE v * H.capFactor r v)) -
      d.lamNspHi r * H.demand r +
      (∑ s : Stor, (d.lamSocLo r s * (P.storage s).socMin -
        d.lamSocHi r s * (P.storage s).socMax -
        d.lamChargeHi r s * (P.storage s).maxCharge -
        d.lamDischargeHi r s * (P.storage s).maxDischarge)))) -
      (if h : 0 < R then
        ∑ s : Stor, (d.muSoc ⟨0, h⟩ s + d.muFin s) * (P.storage s).socMin else 0) := by rfl

@[simp, grind =] theorem DispatchDuals.objective_eq {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K]
    (d : DispatchDuals VRE Therm Stor R K) (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) :
    d.objective P H = (∑ r : Fin R, (d.muBal r * H.demand r -
      (∑ t : Therm, d.lamThermHi r t * P.maxPowerTherm t) -
      (∑ v : VRE, d.lamVREHi r v * (P.maxPowerVRE v * H.capFactor r v)) -
      d.lamNspHi r * H.demand r +
      (∑ s : Stor, (d.lamSocLo r s * (P.storage s).socMin -
        d.lamSocHi r s * (P.storage s).socMax -
        d.lamChargeHi r s * (P.storage s).maxCharge -
        d.lamDischargeHi r s * (P.storage s).maxDischarge)))) -
      (if h : 0 < R then
        ∑ s : Stor, (d.muSoc ⟨0, h⟩ s + d.muFin s) * (P.storage s).socMin else 0) := by rfl

/-- Complementary slackness between primal dispatch schedule `x` and dual multipliers `d`
across all 12 inequality bound families. -/
def IsDispatchComplementarySlack {VRE Therm Stor K : Type*} {R : ℕ} [Sub K] [Mul K] [Zero K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) (d : DispatchDuals VRE Therm Stor R K) : Prop :=
  (∀ r t, d.lamThermLo r t * x.genTherm r t = 0) ∧
  (∀ r t, d.lamThermHi r t * (P.maxPowerTherm t - x.genTherm r t) = 0) ∧
  (∀ r v, d.lamVRELo r v * x.genVRE r v = 0) ∧
  (∀ r v, d.lamVREHi r v * (P.maxPowerVRE v * H.capFactor r v - x.genVRE r v) = 0) ∧
  (∀ r, d.lamNspLo r * x.nsp r = 0) ∧
  (∀ r, d.lamNspHi r * (H.demand r - x.nsp r) = 0) ∧
  (∀ r s, d.lamSocLo r s * (x.soc r s - (P.storage s).socMin) = 0) ∧
  (∀ r s, d.lamSocHi r s * ((P.storage s).socMax - x.soc r s) = 0) ∧
  (∀ r s, d.lamChargeLo r s * x.charge r s = 0) ∧
  (∀ r s, d.lamChargeHi r s * ((P.storage s).maxCharge - x.charge r s) = 0) ∧
  (∀ r s, d.lamDischargeLo r s * x.discharge r s = 0) ∧
  (∀ r s, d.lamDischargeHi r s * ((P.storage s).maxDischarge - x.discharge r s) = 0)

theorem isDispatchComplementarySlack_def {VRE Therm Stor K : Type*} {R : ℕ}
    [Sub K] [Mul K] [Zero K] (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) (x : DispatchSchedule VRE Therm Stor R K)
    (d : DispatchDuals VRE Therm Stor R K) : IsDispatchComplementarySlack P H x d =
      ((∀ r t, d.lamThermLo r t * x.genTherm r t = 0) ∧
       (∀ r t, d.lamThermHi r t * (P.maxPowerTherm t - x.genTherm r t) = 0) ∧
       (∀ r v, d.lamVRELo r v * x.genVRE r v = 0) ∧
       (∀ r v, d.lamVREHi r v * (P.maxPowerVRE v * H.capFactor r v - x.genVRE r v) = 0) ∧
       (∀ r, d.lamNspLo r * x.nsp r = 0) ∧
       (∀ r, d.lamNspHi r * (H.demand r - x.nsp r) = 0) ∧
       (∀ r s, d.lamSocLo r s * (x.soc r s - (P.storage s).socMin) = 0) ∧
       (∀ r s, d.lamSocHi r s * ((P.storage s).socMax - x.soc r s) = 0) ∧
       (∀ r s, d.lamChargeLo r s * x.charge r s = 0) ∧
       (∀ r s, d.lamChargeHi r s * ((P.storage s).maxCharge - x.charge r s) = 0) ∧
       (∀ r s, d.lamDischargeLo r s * x.discharge r s = 0) ∧
       (∀ r s, d.lamDischargeHi r s * ((P.storage s).maxDischarge - x.discharge r s) = 0)) := by rfl

@[grind =] theorem isDispatchComplementarySlack_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Sub K] [Mul K] [Zero K] (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) (x : DispatchSchedule VRE Therm Stor R K)
    (d : DispatchDuals VRE Therm Stor R K) : IsDispatchComplementarySlack P H x d ↔
      (∀ r t, d.lamThermLo r t * x.genTherm r t = 0) ∧
      (∀ r t, d.lamThermHi r t * (P.maxPowerTherm t - x.genTherm r t) = 0) ∧
      (∀ r v, d.lamVRELo r v * x.genVRE r v = 0) ∧
      (∀ r v, d.lamVREHi r v * (P.maxPowerVRE v * H.capFactor r v - x.genVRE r v) = 0) ∧
      (∀ r, d.lamNspLo r * x.nsp r = 0) ∧
      (∀ r, d.lamNspHi r * (H.demand r - x.nsp r) = 0) ∧
      (∀ r s, d.lamSocLo r s * (x.soc r s - (P.storage s).socMin) = 0) ∧
      (∀ r s, d.lamSocHi r s * ((P.storage s).socMax - x.soc r s) = 0) ∧
      (∀ r s, d.lamChargeLo r s * x.charge r s = 0) ∧
      (∀ r s, d.lamChargeHi r s * ((P.storage s).maxCharge - x.charge r s) = 0) ∧
      (∀ r s, d.lamDischargeLo r s * x.discharge r s = 0) ∧
      (∀ r s, d.lamDischargeHi r s * ((P.storage s).maxDischarge - x.discharge r s) = 0) := by rfl

/-- Dual optimality for the time-coupled storage co-scheduling LP: `d` is dual feasible and
maximizes `d.objective P H` over all dual feasible multiplier schedules. -/
def IsDispatchDualOptimal {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) : Prop :=
  IsDispatchDualFeasible P H d ∧
    ∀ d', IsDispatchDualFeasible P H d' → d'.objective P H ≤ d.objective P H

theorem isDispatchDualOptimal_def {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) :
    IsDispatchDualOptimal P H d = (IsDispatchDualFeasible P H d ∧
      ∀ d', IsDispatchDualFeasible P H d' → d'.objective P H ≤ d.objective P H) := by rfl

@[grind =] theorem isDispatchDualOptimal_iff {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) :
    IsDispatchDualOptimal P H d ↔ IsDispatchDualFeasible P H d ∧
      ∀ d', IsDispatchDualFeasible P H d' → d'.objective P H ≤ d.objective P H := by rfl

/-- Dual feasibility projection from `IsDispatchDualOptimal`. -/
theorem IsDispatchDualOptimal.isDispatchDualFeasible {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {d : DispatchDuals VRE Therm Stor R K} (hd : IsDispatchDualOptimal P H d) :
    IsDispatchDualFeasible P H d := by exact hd.1

/-- Objective maximality projection from `IsDispatchDualOptimal`. -/
theorem IsDispatchDualOptimal.objective_le {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommRing K] [PartialOrder K] [Div K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {d' d : DispatchDuals VRE Therm Stor R K} (hd : IsDispatchDualOptimal P H d)
    (hd' : IsDispatchDualFeasible P H d') :
    d'.objective P H ≤ d.objective P H := by exact hd.2 d' hd'

private lemma storage_dynamic_duality_identity {K : Type*} [Field K] (R : ℕ)
    (w e c dis : Fin R → K) (μ : Fin R → K) (μFin effCh effDis eMin : K) :
    (∑ r : Fin R, (-w r * effCh * μ r) * c r) +
    (∑ r : Fin R, (w r * μ r / effDis) * dis r) +
    (∑ r : Fin R, (μ r + (if h : r.val + 1 < R then -μ ⟨r.val + 1, h⟩ else μFin)) * e r) -
    (if h : 0 < R then (μ ⟨0, h⟩ + μFin) * eMin else 0) =
    (if h : 0 < R then μ ⟨0, h⟩ *
      (e ⟨0, h⟩ - (eMin + w ⟨0, h⟩ * (effCh * c ⟨0, h⟩ - dis ⟨0, h⟩ / effDis))) else 0) +
    (∑ r : Fin R, if h : r.val + 1 < R then μ ⟨r.val + 1, h⟩ *
      (e ⟨r.val + 1, h⟩ - (e r + w ⟨r.val + 1, h⟩ *
        (effCh * c ⟨r.val + 1, h⟩ - dis ⟨r.val + 1, h⟩ / effDis))) else 0) +
    (if h : 0 < R then μFin * (e ⟨R - 1, Nat.sub_lt h Nat.zero_lt_one⟩ - eMin) else 0) := by
  cases R with
  | zero => simp
  | succ n =>
    have hstepL : (∑ r : Fin (n + 1),
        (if h : r.val + 1 < n + 1 then -μ ⟨r.val + 1, h⟩ else μFin) * e r) =
        (∑ k : Fin n, -μ k.succ * e k.castSucc) + μFin * e (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
      · split_ifs with h
        · rfl
        · exact absurd (Nat.succ_lt_succ k.isLt) h
      · split_ifs with h
        · simp at h
        · rfl
    have hstepR : (∑ r : Fin (n + 1), if h : r.val + 1 < n + 1 then μ ⟨r.val + 1, h⟩ *
        (e ⟨r.val + 1, h⟩ - (e r + w ⟨r.val + 1, h⟩ *
          (effCh * c ⟨r.val + 1, h⟩ - dis ⟨r.val + 1, h⟩ / effDis))) else 0) =
        ∑ k : Fin n, μ k.succ * (e k.succ - (e k.castSucc + w k.succ *
          (effCh * c k.succ - dis k.succ / effDis))) := by
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ k : Fin n, if h : k.castSucc.val + 1 < n + 1 then μ ⟨k.castSucc.val + 1, h⟩ *
          (e ⟨k.castSucc.val + 1, h⟩ - (e k.castSucc + w ⟨k.castSucc.val + 1, h⟩ *
            (effCh * c ⟨k.castSucc.val + 1, h⟩ - dis ⟨k.castSucc.val + 1, h⟩ / effDis)))
          else 0) =
          ∑ k : Fin n, μ k.succ * (e k.succ - (e k.castSucc + w k.succ *
            (effCh * c k.succ - dis k.succ / effDis))) :=
        Finset.sum_congr rfl fun k _ ↦ by
          split_ifs with h
          · rfl
          · exact absurd (Nat.succ_lt_succ k.isLt) h
      rw [h1]; split_ifs with h <;> [simp at h; rw [add_zero]]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hstepL, hstepR, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := by rfl
    have hfin : (⟨n + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ n) Nat.zero_lt_one⟩ : Fin (n + 1)) =
        Fin.last n := Fin.ext (by simp)
    rw [h0, hfin]
    have hsum_eq :
        (∑ k : Fin n, (-w k.succ * effCh * μ k.succ) * c k.succ) +
        (∑ k : Fin n, (w k.succ * μ k.succ / effDis) * dis k.succ) +
        (∑ k : Fin n, μ k.succ * e k.succ) +
        (∑ k : Fin n, -μ k.succ * e k.castSucc) =
        ∑ k : Fin n, μ k.succ * (e k.succ - (e k.castSucc + w k.succ *
          (effCh * c k.succ - dis k.succ / effDis))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linear_combination hsum_eq

private lemma storage_dynamic_duality_sum
    {VRE Therm Stor K : Type*} {R : ℕ} [Fintype Stor] [Field K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) (d : DispatchDuals VRE Therm Stor R K) :
    (if h : 0 < R then ∑ s : Stor, d.muSoc ⟨0, h⟩ s * (x.soc ⟨0, h⟩ s -
      ((P.storage s).socMin + H.weight ⟨0, h⟩ * ((P.storage s).effCharge * x.charge ⟨0, h⟩ s -
        x.discharge ⟨0, h⟩ s / (P.storage s).effDischarge))) else 0) =
    (∑ r : Fin R, ∑ s : Stor, (-H.weight r * (P.storage s).effCharge * d.muSoc r s) *
      x.charge r s) +
    (∑ r : Fin R, ∑ s : Stor, (H.weight r * d.muSoc r s / (P.storage s).effDischarge) *
      x.discharge r s) +
    (∑ r : Fin R, ∑ s : Stor, (d.muSoc r s + nextSocMultiplier d r s) * x.soc r s) -
    (if h : 0 < R then ∑ s : Stor, (d.muSoc ⟨0, h⟩ s + d.muFin s) * (P.storage s).socMin else 0) -
    (∑ r : Fin R, ∑ s : Stor, if h : r.val + 1 < R then
      d.muSoc ⟨r.val + 1, h⟩ s * (x.soc ⟨r.val + 1, h⟩ s - (x.soc r s +
        H.weight ⟨r.val + 1, h⟩ * ((P.storage s).effCharge * x.charge ⟨r.val + 1, h⟩ s -
          x.discharge ⟨r.val + 1, h⟩ s / (P.storage s).effDischarge))) else 0) -
    (if h : 0 < R then ∑ s : Stor,
      d.muFin s * (x.soc ⟨R - 1, Nat.sub_lt h Nat.zero_lt_one⟩ s - (P.storage s).socMin)
      else 0) := by
  cases R with
  | zero => simp
  | succ n =>
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 1))))
      (t := (Finset.univ : Finset Stor))]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, nextSocMultiplier]
    have hsum : (∑ s : Stor, ((∑ r : Fin (n + 1),
        (-H.weight r * (P.storage s).effCharge * d.muSoc r s) * x.charge r s) +
        (∑ r : Fin (n + 1), (H.weight r * d.muSoc r s / (P.storage s).effDischarge) *
          x.discharge r s) +
        (∑ r : Fin (n + 1), (d.muSoc r s + (if h : r.val + 1 < n + 1 then
          -d.muSoc ⟨r.val + 1, h⟩ s else d.muFin s)) * x.soc r s) -
        (d.muSoc ⟨0, Nat.zero_lt_succ n⟩ s + d.muFin s) * (P.storage s).socMin)) =
        ∑ s : Stor, (d.muSoc ⟨0, Nat.zero_lt_succ n⟩ s * (x.soc ⟨0, Nat.zero_lt_succ n⟩ s -
          ((P.storage s).socMin + H.weight ⟨0, Nat.zero_lt_succ n⟩ *
            ((P.storage s).effCharge * x.charge ⟨0, Nat.zero_lt_succ n⟩ s -
              x.discharge ⟨0, Nat.zero_lt_succ n⟩ s / (P.storage s).effDischarge))) +
        (∑ r : Fin (n + 1), if h : r.val + 1 < n + 1 then d.muSoc ⟨r.val + 1, h⟩ s *
          (x.soc ⟨r.val + 1, h⟩ s - (x.soc r s + H.weight ⟨r.val + 1, h⟩ *
            ((P.storage s).effCharge * x.charge ⟨r.val + 1, h⟩ s -
              x.discharge ⟨r.val + 1, h⟩ s / (P.storage s).effDischarge))) else 0) +
        d.muFin s * (x.soc ⟨n + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ n) Nat.zero_lt_one⟩ s -
          (P.storage s).socMin)) :=
      Finset.sum_congr rfl fun s _ ↦ by
        simpa only [Nat.zero_lt_succ, ↓reduceDIte] using storage_dynamic_duality_identity (n + 1)
          H.weight (fun r ↦ x.soc r s) (fun r ↦ x.charge r s) (fun r ↦ x.discharge r s)
          (fun r ↦ d.muSoc r s) (d.muFin s) (P.storage s).effCharge (P.storage s).effDischarge
          (P.storage s).socMin
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    linear_combination -hsum

/-- Exact algebraic duality-gap identity relating `x.objective P H - d.objective P H` to KKT
stationarity residuals, primal equality constraint residuals, and complementarity products. -/
theorem dispatch_duality_gap_eq
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) (d : DispatchDuals VRE Therm Stor R K) :
    x.objective P H - d.objective P H =
      (∑ r : Fin R, ∑ v : VRE,
        (H.weight r * P.genCostVRE v - d.muBal r - d.lamVRELo r v + d.lamVREHi r v) *
          x.genVRE r v) +
      (∑ r : Fin R, ∑ t : Therm,
        (H.weight r * P.genCostTherm t - d.muBal r - d.lamThermLo r t + d.lamThermHi r t) *
          x.genTherm r t) +
      (∑ r : Fin R,
        (H.weight r * P.nspCost - d.muBal r - d.lamNspLo r + d.lamNspHi r) * x.nsp r) +
      (∑ r : Fin R, ∑ s : Stor,
        (d.muBal r - H.weight r * (P.storage s).effCharge * d.muSoc r s -
          d.lamChargeLo r s + d.lamChargeHi r s) * x.charge r s) +
      (∑ r : Fin R, ∑ s : Stor,
        (H.weight r * (P.storage s).disCost - d.muBal r +
          H.weight r * d.muSoc r s / (P.storage s).effDischarge -
          d.lamDischargeLo r s + d.lamDischargeHi r s) * x.discharge r s) +
      (∑ r : Fin R, ∑ s : Stor,
        (d.muSoc r s + nextSocMultiplier d r s - d.lamSocLo r s + d.lamSocHi r s) *
          x.soc r s) +
      (∑ r : Fin R, d.muBal r * ((∑ v : VRE, x.genVRE r v) + (∑ t : Therm, x.genTherm r t) +
        (∑ s : Stor, (x.discharge r s - x.charge r s)) + x.nsp r - H.demand r)) -
      (if h : 0 < R then ∑ s : Stor, d.muSoc ⟨0, h⟩ s * (x.soc ⟨0, h⟩ s -
        ((P.storage s).socMin + H.weight ⟨0, h⟩ * ((P.storage s).effCharge * x.charge ⟨0, h⟩ s -
          x.discharge ⟨0, h⟩ s / (P.storage s).effDischarge))) else 0) -
      (∑ r : Fin R, ∑ s : Stor, if h : r.val + 1 < R then
        d.muSoc ⟨r.val + 1, h⟩ s * (x.soc ⟨r.val + 1, h⟩ s - (x.soc r s +
          H.weight ⟨r.val + 1, h⟩ * ((P.storage s).effCharge * x.charge ⟨r.val + 1, h⟩ s -
            x.discharge ⟨r.val + 1, h⟩ s / (P.storage s).effDischarge))) else 0) -
      (if h : 0 < R then ∑ s : Stor,
        d.muFin s * (x.soc ⟨R - 1, Nat.sub_lt h Nat.zero_lt_one⟩ s - (P.storage s).socMin)
        else 0) +
      (∑ r : Fin R, ∑ t : Therm, (d.lamThermLo r t * x.genTherm r t +
        d.lamThermHi r t * (P.maxPowerTherm t - x.genTherm r t))) +
      (∑ r : Fin R, ∑ v : VRE, (d.lamVRELo r v * x.genVRE r v +
        d.lamVREHi r v * (P.maxPowerVRE v * H.capFactor r v - x.genVRE r v))) +
      (∑ r : Fin R, (d.lamNspLo r * x.nsp r + d.lamNspHi r * (H.demand r - x.nsp r))) +
      (∑ r : Fin R, ∑ s : Stor, (d.lamSocLo r s * (x.soc r s - (P.storage s).socMin) +
        d.lamSocHi r s * ((P.storage s).socMax - x.soc r s))) +
      (∑ r : Fin R, ∑ s : Stor, (d.lamChargeLo r s * x.charge r s +
        d.lamChargeHi r s * ((P.storage s).maxCharge - x.charge r s))) +
      (∑ r : Fin R, ∑ s : Stor, (d.lamDischargeLo r s * x.discharge r s +
        d.lamDischargeHi r s * ((P.storage s).maxDischarge - x.discharge r s))) := by
  have hdyn := storage_dynamic_duality_sum P H x d
  have hch_neg : (∑ r : Fin R, ∑ s : Stor,
      (-H.weight r * (P.storage s).effCharge * d.muSoc r s) * x.charge r s) =
      - ∑ r : Fin R, ∑ s : Stor,
        H.weight r * (P.storage s).effCharge * d.muSoc r s * x.charge r s := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  rw [hdyn, hch_neg]
  simp only [DispatchSchedule.objective_eq, DispatchDuals.objective_eq]
  simp only [mul_add, mul_sub, sub_mul, add_mul, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc]
  ring

private lemma sum1_mul_zero {α K : Type*} [Fintype α] [NonUnitalNonAssocSemiring K]
    {f g : α → K} (hf : ∀ i, f i = 0) : (∑ i : α, f i * g i) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [hf i, zero_mul]

private lemma sum2_mul_zero {α β K : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring K] {f g : α → β → K} (hf : ∀ i j, f i j = 0) :
    (∑ i : α, ∑ j : β, f i j * g i j) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hf i j, zero_mul]

/-- Simplified duality-gap identity when `x` is primal feasible and `d` is dual feasible: the
objective gap `x.objective P H - d.objective P H` equals the sum of the 12 complementarity
products. -/
theorem dispatch_duality_gap_eq_of_feasible
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K] [PartialOrder K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} {d : DispatchDuals VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) (hd : IsDispatchDualFeasible P H d) :
    x.objective P H - d.objective P H =
      (∑ r : Fin R, ∑ t : Therm, (d.lamThermLo r t * x.genTherm r t +
        d.lamThermHi r t * (P.maxPowerTherm t - x.genTherm r t))) +
      (∑ r : Fin R, ∑ v : VRE, (d.lamVRELo r v * x.genVRE r v +
        d.lamVREHi r v * (P.maxPowerVRE v * H.capFactor r v - x.genVRE r v))) +
      (∑ r : Fin R, (d.lamNspLo r * x.nsp r + d.lamNspHi r * (H.demand r - x.nsp r))) +
      (∑ r : Fin R, ∑ s : Stor, (d.lamSocLo r s * (x.soc r s - (P.storage s).socMin) +
        d.lamSocHi r s * ((P.storage s).socMax - x.soc r s))) +
      (∑ r : Fin R, ∑ s : Stor, (d.lamChargeLo r s * x.charge r s +
        d.lamChargeHi r s * ((P.storage s).maxCharge - x.charge r s))) +
      (∑ r : Fin R, ∑ s : Stor, (d.lamDischargeLo r s * x.discharge r s +
        d.lamDischargeHi r s * ((P.storage s).maxDischarge - x.discharge r s))) := by
  have hgap := dispatch_duality_gap_eq P H x d
  rcases hd.stationary with ⟨hsVRE, hsTherm, hsNsp, hsCh, hsDis, hsSoc⟩
  have hz7 : (∑ r : Fin R, d.muBal r * ((∑ v : VRE, x.genVRE r v) + (∑ t : Therm, x.genTherm r t) +
      (∑ s : Stor, (x.discharge r s - x.charge r s)) + x.nsp r - H.demand r)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hx.powerBalanced r, sub_self, mul_zero]
  have hz8 : (if h : 0 < R then ∑ s : Stor, d.muSoc ⟨0, h⟩ s * (x.soc ⟨0, h⟩ s -
      ((P.storage s).socMin + H.weight ⟨0, h⟩ * ((P.storage s).effCharge * x.charge ⟨0, h⟩ s -
        x.discharge ⟨0, h⟩ s / (P.storage s).effDischarge))) else 0) = 0 := by
    split_ifs with h
    · exact Finset.sum_eq_zero fun s _ ↦ by rw [hx.socInitialized h s, sub_self, mul_zero]
    · rfl
  have hz9 : (∑ r : Fin R, ∑ s : Stor, if h : r.val + 1 < R then
      d.muSoc ⟨r.val + 1, h⟩ s * (x.soc ⟨r.val + 1, h⟩ s - (x.soc r s +
        H.weight ⟨r.val + 1, h⟩ * ((P.storage s).effCharge * x.charge ⟨r.val + 1, h⟩ s -
          x.discharge ⟨r.val + 1, h⟩ s / (P.storage s).effDischarge))) else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ by
      split_ifs with h
      · have hs := hx.socStepConsistent r.val h s
        change x.soc ⟨r.val + 1, h⟩ s = x.soc r s + H.weight ⟨r.val + 1, h⟩ *
          ((P.storage s).effCharge * x.charge ⟨r.val + 1, h⟩ s -
            x.discharge ⟨r.val + 1, h⟩ s / (P.storage s).effDischarge) at hs
        rw [hs, sub_self, mul_zero]
      · rfl
  have hz10 : (if h : 0 < R then ∑ s : Stor,
      d.muFin s * (x.soc ⟨R - 1, Nat.sub_lt h Nat.zero_lt_one⟩ s - (P.storage s).socMin)
      else 0) = 0 := by
    split_ifs with h
    · exact Finset.sum_eq_zero fun s _ ↦ by rw [hx.socTerminal h s, sub_self, mul_zero]
    · rfl
  rw [sum2_mul_zero hsVRE, sum2_mul_zero hsTherm, sum1_mul_zero hsNsp, sum2_mul_zero hsCh,
    sum2_mul_zero hsDis, sum2_mul_zero hsSoc, hz7, hz8, hz9, hz10] at hgap
  simpa using hgap

private lemma cs_sums_nonneg {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K] [PartialOrder K] [IsOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} {d : DispatchDuals VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) (hd : IsDispatchDualFeasible P H d) :
    (0 ≤ ∑ r : Fin R, ∑ t : Therm, (d.lamThermLo r t * x.genTherm r t +
      d.lamThermHi r t * (P.maxPowerTherm t - x.genTherm r t))) ∧
    (0 ≤ ∑ r : Fin R, ∑ v : VRE, (d.lamVRELo r v * x.genVRE r v +
      d.lamVREHi r v * (P.maxPowerVRE v * H.capFactor r v - x.genVRE r v))) ∧
    (0 ≤ ∑ r : Fin R, (d.lamNspLo r * x.nsp r + d.lamNspHi r * (H.demand r - x.nsp r))) ∧
    (0 ≤ ∑ r : Fin R, ∑ s : Stor, (d.lamSocLo r s * (x.soc r s - (P.storage s).socMin) +
      d.lamSocHi r s * ((P.storage s).socMax - x.soc r s))) ∧
    (0 ≤ ∑ r : Fin R, ∑ s : Stor, (d.lamChargeLo r s * x.charge r s +
      d.lamChargeHi r s * ((P.storage s).maxCharge - x.charge r s))) ∧
    (0 ≤ ∑ r : Fin R, ∑ s : Stor, (d.lamDischargeLo r s * x.discharge r s +
      d.lamDischargeHi r s * ((P.storage s).maxDischarge - x.discharge r s))) := by
  rcases hd.nonneg with ⟨hnTherm, hnVRE, hnNsp, hnSoc, hnCh, hnDis⟩
  exact ⟨Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun t _ ↦ add_nonneg
      (mul_nonneg (hnTherm r t).1 (hx.thermWithinBounds r t).1)
      (mul_nonneg (hnTherm r t).2 (sub_nonneg.mpr (hx.thermWithinBounds r t).2)),
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun v _ ↦ add_nonneg
      (mul_nonneg (hnVRE r v).1 (hx.vreWithinBounds r v).1)
      (mul_nonneg (hnVRE r v).2 (sub_nonneg.mpr (hx.vreWithinBounds r v).2)),
    Finset.sum_nonneg fun r _ ↦ add_nonneg
      (mul_nonneg (hnNsp r).1 (hx.nspWithinBounds r).1)
      (mul_nonneg (hnNsp r).2 (sub_nonneg.mpr (hx.nspWithinBounds r).2)),
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ add_nonneg
      (mul_nonneg (hnSoc r s).1 (sub_nonneg.mpr (hx.socWithinBounds r s).1))
      (mul_nonneg (hnSoc r s).2 (sub_nonneg.mpr (hx.socWithinBounds r s).2)),
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ add_nonneg
      (mul_nonneg (hnCh r s).1 (hx.chargeWithinBounds r s).1)
      (mul_nonneg (hnCh r s).2 (sub_nonneg.mpr (hx.chargeWithinBounds r s).2)),
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ add_nonneg
      (mul_nonneg (hnDis r s).1 (hx.dischargeWithinBounds r s).1)
      (mul_nonneg (hnDis r s).2 (sub_nonneg.mpr (hx.dischargeWithinBounds r s).2))⟩

/-- **Weak LP duality** for time-coupled storage co-scheduling: for any primal feasible schedule
`x` and dual feasible multipliers `d`, `d.objective P H ≤ x.objective P H`. -/
theorem dispatch_weak_duality
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K] [PartialOrder K] [IsOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} {d : DispatchDuals VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) (hd : IsDispatchDualFeasible P H d) :
    d.objective P H ≤ x.objective P H := by
  rw [← sub_nonneg, dispatch_duality_gap_eq_of_feasible hx hd]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cs_sums_nonneg hx hd
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5) h6

private lemma sum_pair_eq_zero_iff {α K : Type*} [Fintype α] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] {a b : α → K} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i : α, (a i + b i)) = 0 ↔ (∀ i, a i = 0) ∧ (∀ i, b i = 0) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ add_nonneg (ha i) (hb i)]
  simp only [Finset.mem_univ, forall_const, add_eq_zero_iff_of_nonneg (ha _) (hb _), forall_and]

private lemma sum2_pair_eq_zero_iff {α β K : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {a b : α → β → K} (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j) :
    (∑ i : α, ∑ j : β, (a i j + b i j)) = 0 ↔ (∀ i j, a i j = 0) ∧ (∀ i j, b i j = 0) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ add_nonneg (ha i j) (hb i j)]
  simp only [Finset.mem_univ, forall_const, sum_pair_eq_zero_iff (ha _) (hb _), forall_and]

/-- Zero duality gap characterization via complementary slackness for feasible primal–dual pairs
`(x, d)`. -/
theorem dispatch_objective_eq_iff_complementarySlack
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K] [PartialOrder K] [IsOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} {d : DispatchDuals VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) (hd : IsDispatchDualFeasible P H d) :
    x.objective P H = d.objective P H ↔ IsDispatchComplementarySlack P H x d := by
  rw [← sub_eq_zero, dispatch_duality_gap_eq_of_feasible hx hd]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cs_sums_nonneg hx hd
  rcases hd.nonneg with ⟨hnTherm, hnVRE, hnNsp, hnSoc, hnCh, hnDis⟩
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5)
      h6,
    add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5,
    add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4,
    add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3,
    add_eq_zero_iff_of_nonneg h1 h2,
    sum2_pair_eq_zero_iff (fun r t ↦ mul_nonneg (hnTherm r t).1 (hx.thermWithinBounds r t).1)
      (fun r t ↦ mul_nonneg (hnTherm r t).2 (sub_nonneg.mpr (hx.thermWithinBounds r t).2)),
    sum2_pair_eq_zero_iff (fun r v ↦ mul_nonneg (hnVRE r v).1 (hx.vreWithinBounds r v).1)
      (fun r v ↦ mul_nonneg (hnVRE r v).2 (sub_nonneg.mpr (hx.vreWithinBounds r v).2)),
    sum_pair_eq_zero_iff (fun r ↦ mul_nonneg (hnNsp r).1 (hx.nspWithinBounds r).1)
      (fun r ↦ mul_nonneg (hnNsp r).2 (sub_nonneg.mpr (hx.nspWithinBounds r).2)),
    sum2_pair_eq_zero_iff
      (fun r s ↦ mul_nonneg (hnSoc r s).1 (sub_nonneg.mpr (hx.socWithinBounds r s).1))
      (fun r s ↦ mul_nonneg (hnSoc r s).2 (sub_nonneg.mpr (hx.socWithinBounds r s).2)),
    sum2_pair_eq_zero_iff (fun r s ↦ mul_nonneg (hnCh r s).1 (hx.chargeWithinBounds r s).1)
      (fun r s ↦ mul_nonneg (hnCh r s).2 (sub_nonneg.mpr (hx.chargeWithinBounds r s).2)),
    sum2_pair_eq_zero_iff (fun r s ↦ mul_nonneg (hnDis r s).1 (hx.dischargeWithinBounds r s).1)
      (fun r s ↦ mul_nonneg (hnDis r s).2 (sub_nonneg.mpr (hx.dischargeWithinBounds r s).2)),
    isDispatchComplementarySlack_iff]
  tauto

/-- **KKT sufficiency for primal optimality**: any primal feasible schedule `x` admitting dual
feasible multipliers `d` satisfying complementary slackness is primal optimal. -/
theorem isDispatchPrimalOptimal_of_kkt
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K] [PartialOrder K] [IsOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} {d : DispatchDuals VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) (hd : IsDispatchDualFeasible P H d)
    (hcs : IsDispatchComplementarySlack P H x d) :
    IsDispatchPrimalOptimal P H x := by
  exact ⟨hx, fun _ hx' ↦ ((dispatch_objective_eq_iff_complementarySlack hx hd).mpr hcs).trans_le
    (dispatch_weak_duality hx' hd)⟩

/-- **KKT sufficiency for dual optimality**: any dual feasible multipliers `d` admitting a primal
feasible schedule `x` satisfying complementary slackness are dual optimal. -/
theorem isDispatchDualOptimal_of_kkt
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K] [PartialOrder K] [IsOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} {d : DispatchDuals VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) (hd : IsDispatchDualFeasible P H d)
    (hcs : IsDispatchComplementarySlack P H x d) :
    IsDispatchDualOptimal P H d := by
  exact ⟨hd, fun _ hd' ↦ (dispatch_weak_duality hx hd').trans_eq
    ((dispatch_objective_eq_iff_complementarySlack hx hd).mpr hcs)⟩

end Dual

end PaperLib.Optimization
