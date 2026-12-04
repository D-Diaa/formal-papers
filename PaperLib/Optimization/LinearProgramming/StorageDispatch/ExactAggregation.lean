module

public import PaperLib.Optimization.LinearProgramming.StorageDispatch.Aggregation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Active Constraint Sets and Dual-Preserving Exact Aggregation

Active bound indicator sets, dual aggregation and disaggregation, and exact primal–dual
aggregation theorems for time-coupled and unlinked storage co-scheduling linear programs:

1. **Period active constraint sets**: `PeriodActiveSet`, `periodActiveSet`, and exact
   preservation of active bound sets under chronological block aggregation on active-set
   homogeneous blocks (`HorizonPartition.periodActiveSet_aggregateSchedule`).
2. **Chronological dual aggregation & disaggregation**: weight-normalized constant block duals
   (`HorizonPartition.IsConstantBlockDuals`), `HorizonPartition.aggregateDuals`, dual
   feasibility preservation (`HorizonPartition.isDispatchDualFeasible_aggregateDuals`),
   complementary slackness preservation (`HorizonPartition.isDispatchComplementarySlack_aggregate`),
   exact chronological aggregation
   (`HorizonPartition.exact_chronological_aggregation_of_constant_duals`),
   and dual disaggregation (`HorizonPartition.disaggregateDuals`,
   `HorizonPartition.isDispatchDualFeasible_disaggregateDuals`,
   `HorizonPartition.objective_disaggregateDuals`).
3. **Arbitrary cluster aggregation for unlinked storage**: non-contiguous cluster aggregation
   (`clusterAggregateHorizon`, `clusterAggregateSchedule`, `clusterAggregateDuals`),
   unconditional primal feasibility and lower bound for zero-energy-capacity (`socMin = socMax`)
   storage (`isDispatchPrimalFeasible_clusterAggregateSchedule`, `clusterAggregate_optObj_le`),
   and exact primal–dual aggregation under constant cluster duals
   (`exact_unlinked_aggregation_of_constant_duals`).

## References

- J. A. Taylor (2015); G. B. Dantzig (1963); P. H. Zipkin (*Oper. Res.* 28, 1980).
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Period Active Constraint Sets and Aggregation Preservation -/

section ActiveSets

/-- Active inequality bound indicators for a single dispatch period across thermal units,
VRE units, non-served power, storage state of charge, charging, and discharging. -/
@[ext] structure PeriodActiveSet (VRE Therm Stor : Type*) where
  /-- Thermal generation lower bound active (`genTherm = 0`). -/
  thermLo : Therm → Bool
  /-- Thermal generation upper bound active (`genTherm = maxPowerTherm`). -/
  thermHi : Therm → Bool
  /-- VRE generation lower bound active (`genVRE = 0`). -/
  vreLo : VRE → Bool
  /-- VRE generation upper bound active (`genVRE = maxPowerVRE * capFactor`). -/
  vreHi : VRE → Bool
  /-- Non-served power lower bound active (`nsp = 0`). -/
  nspLo : Bool
  /-- Non-served power upper bound active (`nsp = demand`). -/
  nspHi : Bool
  /-- Storage state-of-charge lower bound active (`soc = socMin`). -/
  socLo : Stor → Bool
  /-- Storage state-of-charge upper bound active (`soc = socMax`). -/
  socHi : Stor → Bool
  /-- Storage charging lower bound active (`charge = 0`). -/
  chargeLo : Stor → Bool
  /-- Storage charging upper bound active (`charge = maxCharge`). -/
  chargeHi : Stor → Bool
  /-- Storage discharging lower bound active (`discharge = 0`). -/
  dischargeLo : Stor → Bool
  /-- Storage discharging upper bound active (`discharge = maxDischarge`). -/
  dischargeHi : Stor → Bool

/-- Eta expansion for `PeriodActiveSet`. -/
@[simp] theorem PeriodActiveSet.eta {VRE Therm Stor : Type*}
    (A : PeriodActiveSet VRE Therm Stor) :
    (⟨A.thermLo, A.thermHi, A.vreLo, A.vreHi, A.nspLo, A.nspHi, A.socLo, A.socHi,
      A.chargeLo, A.chargeHi, A.dischargeLo, A.dischargeHi⟩ :
      PeriodActiveSet VRE Therm Stor) = A := by rfl

/-- Active bound indicator set of schedule `x` at period `r` under parameters `P` and
horizon `H`. -/
def periodActiveSet {VRE Therm Stor K : Type*} {R : ℕ} [Zero K] [Mul K] [DecidableEq K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) (r : Fin R) :
    PeriodActiveSet VRE Therm Stor where
  thermLo t := decide (x.genTherm r t = 0)
  thermHi t := decide (x.genTherm r t = P.maxPowerTherm t)
  vreLo v := decide (x.genVRE r v = 0)
  vreHi v := decide (x.genVRE r v = P.maxPowerVRE v * H.capFactor r v)
  nspLo := decide (x.nsp r = 0)
  nspHi := decide (x.nsp r = H.demand r)
  socLo s := decide (x.soc r s = (P.storage s).socMin)
  socHi s := decide (x.soc r s = (P.storage s).socMax)
  chargeLo s := decide (x.charge r s = 0)
  chargeHi s := decide (x.charge r s = (P.storage s).maxCharge)
  dischargeLo s := decide (x.discharge r s = 0)
  dischargeHi s := decide (x.discharge r s = (P.storage s).maxDischarge)

private lemma weightedAvg_eq_iff_of_le {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (w a b : ι → K)
    (hw : ∀ i ∈ s, 0 < w i) (hab : ∀ i ∈ s, a i ≤ b i) (hs : s.Nonempty) :
    (∑ i ∈ s, w i * a i) / (∑ i ∈ s, w i) = (∑ i ∈ s, w i * b i) / (∑ i ∈ s, w i) ↔
      ∀ i ∈ s, a i = b i := by
  have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  rw [div_left_inj₀ hW.ne', eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    mul_nonneg (hw i hi).le (sub_nonneg.mpr (hab i hi))]
  refine forall₂_congr fun i hi ↦ ?_
  rw [mul_eq_zero, or_iff_right (hw i hi).ne', sub_eq_zero, eq_comm]

private lemma weightedAvg_eq_const_iff {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (w a : ι → K) (c : K)
    (hw : ∀ i ∈ s, 0 < w i) (hac : ∀ i ∈ s, a i ≤ c) (hs : s.Nonempty) :
    (∑ i ∈ s, w i * a i) / (∑ i ∈ s, w i) = c ↔ ∀ i ∈ s, a i = c := by
  have hW : (∑ i ∈ s, w i) ≠ 0 := (Finset.sum_pos hw hs).ne'
  have hc : (∑ i ∈ s, w i * c) / (∑ i ∈ s, w i) = c := by
    rw [← Finset.sum_mul, mul_div_cancel_left₀ c hW]
  conv_lhs => rw [← hc]
  exact weightedAvg_eq_iff_of_le s w a (fun _ ↦ c) hw hac hs

private lemma weightedAvg_eq_zero_iff {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (w a : ι → K)
    (hw : ∀ i ∈ s, 0 < w i) (ha : ∀ i ∈ s, 0 ≤ a i) (hs : s.Nonempty) :
    (∑ i ∈ s, w i * a i) / (∑ i ∈ s, w i) = 0 ↔ ∀ i ∈ s, a i = 0 := by
  have h0 : (∑ i ∈ s, w i * (0 : K)) / (∑ i ∈ s, w i) = 0 := by simp
  conv_lhs => rw [← h0]
  exact eq_comm.trans ((weightedAvg_eq_iff_of_le s w (fun _ ↦ 0) a hw ha hs).trans
    (forall₂_congr fun _ _ ↦ eq_comm))

private lemma decide_eq_bool_of_iff {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (Q : Prop) [Decidable Q] {b : Bool}
    (hb : ∀ i ∈ s, decide (P i) = b) (hs : s.Nonempty) (hpq : Q ↔ ∀ i ∈ s, P i) :
    decide Q = b := by
  obtain ⟨i₀, hi₀⟩ := hs
  rw [Bool.eq_iff_iff, decide_eq_true_eq, hpq]
  exact ⟨fun h ↦ by simpa [hb i₀ hi₀] using decide_eq_true (h i₀ hi₀),
    fun h i hi ↦ of_decide_eq_true ((hb i hi).trans h)⟩

/-- Chronological block aggregation preserves the exact `PeriodActiveSet` on every block whose
constituent periods share a common active bound set `A`. -/
theorem HorizonPartition.periodActiveSet_aggregateSchedule
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {x : DispatchSchedule VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) (k : Fin M)
    (A : PeriodActiveSet VRE Therm Stor)
    (hA : ∀ j : Fin (part.blockLen k),
      periodActiveSet P H x (part.globalIdx hpart k j) = A) :
    periodActiveSet P (part.aggregateHorizon hpart H)
      (part.aggregateSchedule hpart H x) k = A := by
  let jEnd : Fin (part.blockLen k) :=
    ⟨part.blockLen k - 1, Nat.sub_lt (hpart.blockLen_pos k) Nat.zero_lt_one⟩
  have hs : (Finset.univ : Finset (Fin (part.blockLen k))).Nonempty :=
    ⟨⟨0, hpart.blockLen_pos k⟩, Finset.mem_univ _⟩
  have hw : ∀ j ∈ (Finset.univ : Finset (Fin (part.blockLen k))),
      0 < H.weight (part.globalIdx hpart k j) := fun j _ ↦ hH.weight_pos _
  have htb := (isThermWithinBounds_iff _ _).mp hx.thermWithinBounds
  have hvb := (isVREWithinBounds_iff _ _ _).mp hx.vreWithinBounds
  have hnb := (isNspWithinBounds_iff _ _).mp hx.nspWithinBounds
  have hcb := (isChargeWithinBounds_iff _ _).mp hx.chargeWithinBounds
  have hdb := (isDischargeWithinBounds_iff _ _).mp hx.dischargeWithinBounds
  ext t
  · exact decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.thermLo t) (hA j)) hs
      (weightedAvg_eq_zero_iff Finset.univ _ _ hw
        (fun j _ ↦ (htb (part.globalIdx hpart k j) t).1) hs)
  · exact decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.thermHi t) (hA j)) hs
      (weightedAvg_eq_const_iff Finset.univ _ _ (P.maxPowerTherm t) hw
        (fun j _ ↦ (htb (part.globalIdx hpart k j) t).2) hs)
  · exact decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.vreLo t) (hA j)) hs
      (weightedAvg_eq_zero_iff Finset.univ _ _ hw
        (fun j _ ↦ (hvb (part.globalIdx hpart k j) t).1) hs)
  · refine decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.vreHi t) (hA j)) hs ?_
    have hmul : P.maxPowerVRE t * (part.aggregateHorizon hpart H).capFactor k t =
        (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) *
          (P.maxPowerVRE t * H.capFactor (part.globalIdx hpart k j) t)) /
        ∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) := by
      change P.maxPowerVRE t * ((∑ j : Fin (part.blockLen k),
          H.weight (part.globalIdx hpart k j) * H.capFactor (part.globalIdx hpart k j) t) /
          ∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j)) = _
      rw [mul_div_assoc', Finset.mul_sum]
      exact congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hmul]
    exact weightedAvg_eq_iff_of_le Finset.univ _ _ _ hw
      (fun j _ ↦ (hvb (part.globalIdx hpart k j) t).2) hs
  · exact decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.nspLo) (hA j)) hs
      (weightedAvg_eq_zero_iff Finset.univ _ _ hw
        (fun j _ ↦ (hnb (part.globalIdx hpart k j)).1) hs)
  · exact decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.nspHi) (hA j)) hs
      (weightedAvg_eq_iff_of_le Finset.univ _ _ _ hw
        (fun j _ ↦ (hnb (part.globalIdx hpart k j)).2) hs)
  · have hsoc : (part.aggregateSchedule hpart H x).soc k t =
        x.soc (part.globalIdx hpart k jEnd) t :=
      congrArg (fun r ↦ x.soc r t) (part.blockEnd_eq_globalIdx hpart k)
    simpa [periodActiveSet, hsoc] using congrArg (fun B ↦ B.socLo t) (hA jEnd)
  · have hsoc : (part.aggregateSchedule hpart H x).soc k t =
        x.soc (part.globalIdx hpart k jEnd) t :=
      congrArg (fun r ↦ x.soc r t) (part.blockEnd_eq_globalIdx hpart k)
    simpa [periodActiveSet, hsoc] using congrArg (fun B ↦ B.socHi t) (hA jEnd)
  · exact decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.chargeLo t) (hA j)) hs
      (weightedAvg_eq_zero_iff Finset.univ _ _ hw
        (fun j _ ↦ (hcb (part.globalIdx hpart k j) t).1) hs)
  · exact decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.chargeHi t) (hA j)) hs
      (weightedAvg_eq_const_iff Finset.univ _ _ (P.storage t).maxCharge hw
        (fun j _ ↦ (hcb (part.globalIdx hpart k j) t).2) hs)
  · exact decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.dischargeLo t) (hA j)) hs
      (weightedAvg_eq_zero_iff Finset.univ _ _ hw
        (fun j _ ↦ (hdb (part.globalIdx hpart k j) t).1) hs)
  · exact decide_eq_bool_of_iff Finset.univ _ _
      (fun j _ ↦ congrArg (fun B ↦ B.dischargeHi t) (hA j)) hs
      (weightedAvg_eq_const_iff Finset.univ _ _ (P.storage t).maxDischarge hw
        (fun j _ ↦ (hdb (part.globalIdx hpart k j) t).2) hs)

end ActiveSets

/-! ### 2. Chronological Dual Aggregation, Disaggregation, and Exactness -/

section ChronologicalExactAggregation

/-- Weight-normalized constant block duals predicate: on every block `k : Fin M`, the
per-unit-weight balance and flow bound multipliers `(d.muBal / H.weight)`, `(d.lam* / H.weight)`
are constant across block `k`, the state-of-charge equation multiplier `d.muSoc` is constant across
block `k`, and interior state-of-charge bound multipliers `d.lamSocLo`, `d.lamSocHi` vanish at
non-terminal periods `j.val + 1 < part.blockLen k`. -/
def HorizonPartition.IsConstantBlockDuals {VRE Therm Stor K : Type*} {R M : ℕ} [Div K] [Zero K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (H : DispatchHorizon VRE R K) (d : DispatchDuals VRE Therm Stor R K) : Prop :=
  ∀ (k : Fin M) (j : Fin (part.blockLen k)),
    let r := part.globalIdx hpart k j
    let rEnd := part.blockEnd hpart k
    d.muBal r / H.weight r = d.muBal rEnd / H.weight rEnd ∧
    (∀ t, d.lamThermLo r t / H.weight r = d.lamThermLo rEnd t / H.weight rEnd ∧
          d.lamThermHi r t / H.weight r = d.lamThermHi rEnd t / H.weight rEnd) ∧
    (∀ v, d.lamVRELo r v / H.weight r = d.lamVRELo rEnd v / H.weight rEnd ∧
          d.lamVREHi r v / H.weight r = d.lamVREHi rEnd v / H.weight rEnd) ∧
    (d.lamNspLo r / H.weight r = d.lamNspLo rEnd / H.weight rEnd ∧
     d.lamNspHi r / H.weight r = d.lamNspHi rEnd / H.weight rEnd) ∧
    (∀ s, d.muSoc r s = d.muSoc rEnd s ∧
          d.lamChargeLo r s / H.weight r = d.lamChargeLo rEnd s / H.weight rEnd ∧
          d.lamChargeHi r s / H.weight r = d.lamChargeHi rEnd s / H.weight rEnd ∧
          d.lamDischargeLo r s / H.weight r = d.lamDischargeLo rEnd s / H.weight rEnd ∧
          d.lamDischargeHi r s / H.weight r = d.lamDischargeHi rEnd s / H.weight rEnd) ∧
    (j.val + 1 < part.blockLen k → ∀ s, d.lamSocLo r s = 0 ∧ d.lamSocHi r s = 0)

theorem HorizonPartition.isConstantBlockDuals_def {VRE Therm Stor K : Type*} {R M : ℕ}
    [Div K] [Zero K] (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (H : DispatchHorizon VRE R K) (d : DispatchDuals VRE Therm Stor R K) :
    part.IsConstantBlockDuals hpart H d =
      (∀ (k : Fin M) (j : Fin (part.blockLen k)),
        let r := part.globalIdx hpart k j
        let rEnd := part.blockEnd hpart k
        d.muBal r / H.weight r = d.muBal rEnd / H.weight rEnd ∧
        (∀ t, d.lamThermLo r t / H.weight r = d.lamThermLo rEnd t / H.weight rEnd ∧
              d.lamThermHi r t / H.weight r = d.lamThermHi rEnd t / H.weight rEnd) ∧
        (∀ v, d.lamVRELo r v / H.weight r = d.lamVRELo rEnd v / H.weight rEnd ∧
              d.lamVREHi r v / H.weight r = d.lamVREHi rEnd v / H.weight rEnd) ∧
        (d.lamNspLo r / H.weight r = d.lamNspLo rEnd / H.weight rEnd ∧
         d.lamNspHi r / H.weight r = d.lamNspHi rEnd / H.weight rEnd) ∧
        (∀ s, d.muSoc r s = d.muSoc rEnd s ∧
              d.lamChargeLo r s / H.weight r = d.lamChargeLo rEnd s / H.weight rEnd ∧
              d.lamChargeHi r s / H.weight r = d.lamChargeHi rEnd s / H.weight rEnd ∧
              d.lamDischargeLo r s / H.weight r = d.lamDischargeLo rEnd s / H.weight rEnd ∧
              d.lamDischargeHi r s / H.weight r = d.lamDischargeHi rEnd s / H.weight rEnd) ∧
        (j.val + 1 < part.blockLen k → ∀ s, d.lamSocLo r s = 0 ∧ d.lamSocHi r s = 0)) := by rfl

@[grind =] theorem HorizonPartition.isConstantBlockDuals_iff
    {VRE Therm Stor K : Type*} {R M : ℕ} [Div K] [Zero K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (H : DispatchHorizon VRE R K) (d : DispatchDuals VRE Therm Stor R K) :
    part.IsConstantBlockDuals hpart H d ↔
      ∀ (k : Fin M) (j : Fin (part.blockLen k)),
        let r := part.globalIdx hpart k j
        let rEnd := part.blockEnd hpart k
        d.muBal r / H.weight r = d.muBal rEnd / H.weight rEnd ∧
        (∀ t, d.lamThermLo r t / H.weight r = d.lamThermLo rEnd t / H.weight rEnd ∧
              d.lamThermHi r t / H.weight r = d.lamThermHi rEnd t / H.weight rEnd) ∧
        (∀ v, d.lamVRELo r v / H.weight r = d.lamVRELo rEnd v / H.weight rEnd ∧
              d.lamVREHi r v / H.weight r = d.lamVREHi rEnd v / H.weight rEnd) ∧
        (d.lamNspLo r / H.weight r = d.lamNspLo rEnd / H.weight rEnd ∧
         d.lamNspHi r / H.weight r = d.lamNspHi rEnd / H.weight rEnd) ∧
        (∀ s, d.muSoc r s = d.muSoc rEnd s ∧
              d.lamChargeLo r s / H.weight r = d.lamChargeLo rEnd s / H.weight rEnd ∧
              d.lamChargeHi r s / H.weight r = d.lamChargeHi rEnd s / H.weight rEnd ∧
              d.lamDischargeLo r s / H.weight r = d.lamDischargeLo rEnd s / H.weight rEnd ∧
              d.lamDischargeHi r s / H.weight r = d.lamDischargeHi rEnd s / H.weight rEnd) ∧
        (j.val + 1 < part.blockLen k → ∀ s, d.lamSocLo r s = 0 ∧ d.lamSocHi r s = 0) := by rfl

/-- Aggregate a dual multiplier schedule `d` over `R` periods into `M` chronological blocks by
summing power-balance and flow-bound multipliers across each block and evaluating state-of-charge
multipliers at block-end periods `part.blockEnd hpart k`. -/
def HorizonPartition.aggregateDuals {VRE Therm Stor K : Type*} {R M : ℕ} [AddCommMonoid K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (d : DispatchDuals VRE Therm Stor R K) : DispatchDuals VRE Therm Stor M K where
  muBal k := ∑ j : Fin (part.blockLen k), d.muBal (part.globalIdx hpart k j)
  lamThermLo k t := ∑ j : Fin (part.blockLen k), d.lamThermLo (part.globalIdx hpart k j) t
  lamThermHi k t := ∑ j : Fin (part.blockLen k), d.lamThermHi (part.globalIdx hpart k j) t
  lamVRELo k v := ∑ j : Fin (part.blockLen k), d.lamVRELo (part.globalIdx hpart k j) v
  lamVREHi k v := ∑ j : Fin (part.blockLen k), d.lamVREHi (part.globalIdx hpart k j) v
  lamNspLo k := ∑ j : Fin (part.blockLen k), d.lamNspLo (part.globalIdx hpart k j)
  lamNspHi k := ∑ j : Fin (part.blockLen k), d.lamNspHi (part.globalIdx hpart k j)
  muSoc k s := d.muSoc (part.blockEnd hpart k) s
  muFin s := d.muFin s
  lamSocLo k s := d.lamSocLo (part.blockEnd hpart k) s
  lamSocHi k s := d.lamSocHi (part.blockEnd hpart k) s
  lamChargeLo k s := ∑ j : Fin (part.blockLen k), d.lamChargeLo (part.globalIdx hpart k j) s
  lamChargeHi k s := ∑ j : Fin (part.blockLen k), d.lamChargeHi (part.globalIdx hpart k j) s
  lamDischargeLo k s := ∑ j : Fin (part.blockLen k),
    d.lamDischargeLo (part.globalIdx hpart k j) s
  lamDischargeHi k s := ∑ j : Fin (part.blockLen k),
    d.lamDischargeHi (part.globalIdx hpart k j) s

/-- Disaggregate a block-level dual multiplier schedule `D` into an `R`-period dual schedule by
distributing balance and flow multipliers proportionally to `H.weight`, copying `D.muSoc` across
each block, and placing `D.lamSocLo`, `D.lamSocHi` at block-end periods. -/
def HorizonPartition.disaggregateDuals {VRE Therm Stor K : Type*} {R M : ℕ} [Field K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (H : DispatchHorizon VRE R K) (D : DispatchDuals VRE Therm Stor M K) :
    DispatchDuals VRE Therm Stor R K where
  muBal r := let k := part.findBlock hpart r
    H.weight r * (D.muBal k / (part.aggregateHorizon hpart H).weight k)
  lamThermLo r t := let k := part.findBlock hpart r
    H.weight r * (D.lamThermLo k t / (part.aggregateHorizon hpart H).weight k)
  lamThermHi r t := let k := part.findBlock hpart r
    H.weight r * (D.lamThermHi k t / (part.aggregateHorizon hpart H).weight k)
  lamVRELo r v := let k := part.findBlock hpart r
    H.weight r * (D.lamVRELo k v / (part.aggregateHorizon hpart H).weight k)
  lamVREHi r v := let k := part.findBlock hpart r
    H.weight r * (D.lamVREHi k v / (part.aggregateHorizon hpart H).weight k)
  lamNspLo r := let k := part.findBlock hpart r
    H.weight r * (D.lamNspLo k / (part.aggregateHorizon hpart H).weight k)
  lamNspHi r := let k := part.findBlock hpart r
    H.weight r * (D.lamNspHi k / (part.aggregateHorizon hpart H).weight k)
  muSoc r s := D.muSoc (part.findBlock hpart r) s
  muFin s := D.muFin s
  lamSocLo r s := let k := part.findBlock hpart r
    if (part.findLocalIdx hpart r).val + 1 = part.blockLen k then D.lamSocLo k s else 0
  lamSocHi r s := let k := part.findBlock hpart r
    if (part.findLocalIdx hpart r).val + 1 = part.blockLen k then D.lamSocHi k s else 0
  lamChargeLo r s := let k := part.findBlock hpart r
    H.weight r * (D.lamChargeLo k s / (part.aggregateHorizon hpart H).weight k)
  lamChargeHi r s := let k := part.findBlock hpart r
    H.weight r * (D.lamChargeHi k s / (part.aggregateHorizon hpart H).weight k)
  lamDischargeLo r s := let k := part.findBlock hpart r
    H.weight r * (D.lamDischargeLo k s / (part.aggregateHorizon hpart H).weight k)
  lamDischargeHi r s := let k := part.findBlock hpart r
    H.weight r * (D.lamDischargeHi k s / (part.aggregateHorizon hpart H).weight k)

private lemma nextSocMultiplier_aggregateDuals {VRE Therm Stor K : Type*} {R M : ℕ} [Ring K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (d : DispatchDuals VRE Therm Stor R K)
    (hmu : ∀ (k : Fin M) (j : Fin (part.blockLen k)) (s : Stor),
      d.muSoc (part.globalIdx hpart k j) s = d.muSoc (part.blockEnd hpart k) s)
    (k : Fin M) (s : Stor) :
    nextSocMultiplier (part.aggregateDuals hpart d) k s =
      nextSocMultiplier d (part.blockEnd hpart k) s := by
  by_cases hk : k.val + 1 < M
  · let k' : Fin M := ⟨k.val + 1, hk⟩
    let j' : Fin (part.blockLen k') := ⟨0, hpart.blockLen_pos k'⟩
    have hlt : (part.blockEnd hpart k).val + 1 < R := by
      have hsucc := part.globalIdx_succ_zero_val hpart hk
      rw [show (⟨k.val, Nat.lt_of_succ_lt hk⟩ : Fin M) = k from Fin.ext rfl] at hsucc
      rw [← hsucc]; exact (part.globalIdx hpart k' j').isLt
    have hidx : (⟨(part.blockEnd hpart k).val + 1, hlt⟩ : Fin R) =
        part.globalIdx hpart k' j' := by
      ext
      have hsucc := part.globalIdx_succ_zero_val hpart hk
      rw [show (⟨k.val, Nat.lt_of_succ_lt hk⟩ : Fin M) = k from Fin.ext rfl] at hsucc
      exact hsucc.symm
    rw [nextSocMultiplier_lt _ hk, nextSocMultiplier_lt _ hlt, hidx]
    exact congrArg Neg.neg (hmu k' j' s).symm
  · have hM : 0 < M := Nat.zero_lt_of_lt k.isLt
    have hR : 0 < R := Nat.zero_lt_of_lt (part.blockEnd hpart k).isLt
    have hk_eq : k = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ := by ext; simp only; omega
    have hnot : ¬ (part.blockEnd hpart k).val + 1 < R := by
      rw [hk_eq, part.blockEnd_last hpart hM hR]; simp only; omega
    rw [nextSocMultiplier_last _ hk, nextSocMultiplier_last _ hnot]
    rfl

/-- Chronological dual aggregation preserves dual feasibility whenever `d.muSoc` is constant on
each block (and in particular whenever `part.IsConstantBlockDuals hpart H d` holds). -/
theorem HorizonPartition.isDispatchDualFeasible_aggregateDuals
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Field K] [PartialOrder K] [IsOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    {d : DispatchDuals VRE Therm Stor R K} (hd : IsDispatchDualFeasible P H d)
    (hmu : ∀ (k : Fin M) (j : Fin (part.blockLen k)) (s : Stor),
      d.muSoc (part.globalIdx hpart k j) s = d.muSoc (part.blockEnd hpart k) s) :
    IsDispatchDualFeasible P (part.aggregateHorizon hpart H) (part.aggregateDuals hpart d) := by
  rcases (isDispatchDualNonneg_iff _).mp hd.nonneg with
    ⟨hnTherm, hnVRE, hnNsp, hnSoc, hnCh, hnDis⟩
  rcases (isDispatchStationary_iff _ _ _).mp hd.stationary with
    ⟨hsVRE, hsTherm, hsNsp, hsCh, hsDis, hsSoc⟩
  rw [isDispatchDualFeasible_iff, isDispatchDualNonneg_iff, isDispatchStationary_iff]
  refine ⟨⟨?_, ?_, ?_, fun k s ↦ hnSoc (part.blockEnd hpart k) s, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k t; simp only [HorizonPartition.aggregateDuals]
    exact ⟨Finset.sum_nonneg fun j _ ↦ (hnTherm (part.globalIdx hpart k j) t).1,
      Finset.sum_nonneg fun j _ ↦ (hnTherm (part.globalIdx hpart k j) t).2⟩
  · intro k v; simp only [HorizonPartition.aggregateDuals]
    exact ⟨Finset.sum_nonneg fun j _ ↦ (hnVRE (part.globalIdx hpart k j) v).1,
      Finset.sum_nonneg fun j _ ↦ (hnVRE (part.globalIdx hpart k j) v).2⟩
  · intro k; simp only [HorizonPartition.aggregateDuals]
    exact ⟨Finset.sum_nonneg fun j _ ↦ (hnNsp (part.globalIdx hpart k j)).1,
      Finset.sum_nonneg fun j _ ↦ (hnNsp (part.globalIdx hpart k j)).2⟩
  · intro k s; simp only [HorizonPartition.aggregateDuals]
    exact ⟨Finset.sum_nonneg fun j _ ↦ (hnCh (part.globalIdx hpart k j) s).1,
      Finset.sum_nonneg fun j _ ↦ (hnCh (part.globalIdx hpart k j) s).2⟩
  · intro k s; simp only [HorizonPartition.aggregateDuals]
    exact ⟨Finset.sum_nonneg fun j _ ↦ (hnDis (part.globalIdx hpart k j) s).1,
      Finset.sum_nonneg fun j _ ↦ (hnDis (part.globalIdx hpart k j) s).2⟩
  · intro k v
    simp only [HorizonPartition.aggregateDuals]
    have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (part.blockLen k))))
      fun j _ ↦ hsVRE (part.globalIdx hpart k j) v
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    exact hsum
  · intro k t
    simp only [HorizonPartition.aggregateDuals]
    have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (part.blockLen k))))
      fun j _ ↦ hsTherm (part.globalIdx hpart k j) t
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    exact hsum
  · intro k
    simp only [HorizonPartition.aggregateDuals]
    have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (part.blockLen k))))
      fun j _ ↦ hsNsp (part.globalIdx hpart k j)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    exact hsum
  · intro k s
    simp only [HorizonPartition.aggregateDuals]
    have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (part.blockLen k))))
      fun j _ ↦ hsCh (part.globalIdx hpart k j) s
    have hterm : (∑ j : Fin (part.blockLen k),
        H.weight (part.globalIdx hpart k j) * (P.storage s).effCharge *
          d.muSoc (part.globalIdx hpart k j) s) =
        (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j)) *
          (P.storage s).effCharge * d.muSoc (part.blockEnd hpart k) s := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hmu k j s]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    rw [hterm] at hsum
    exact hsum
  · intro k s
    simp only [HorizonPartition.aggregateDuals]
    have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (part.blockLen k))))
      fun j _ ↦ hsDis (part.globalIdx hpart k j) s
    have hterm : (∑ j : Fin (part.blockLen k),
        H.weight (part.globalIdx hpart k j) * d.muSoc (part.globalIdx hpart k j) s /
          (P.storage s).effDischarge) =
        (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j)) *
          d.muSoc (part.blockEnd hpart k) s / (P.storage s).effDischarge := by
      rw [← Finset.sum_div, Finset.sum_mul]
      exact congrArg (· / (P.storage s).effDischarge)
        (Finset.sum_congr rfl fun j _ ↦ by rw [hmu k j s])
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    rw [hterm] at hsum
    exact hsum
  · intro k s
    rw [nextSocMultiplier_aggregateDuals part hpart d hmu k s]
    exact hsSoc (part.blockEnd hpart k) s

private lemma agg_cs_of_ratio {ι K : Type*} [Field K]
    (s : Finset ι) (w lam u v : ι → K) (W : K)
    (hw : ∀ i ∈ s, w i ≠ 0)
    (hratio : ∃ c : K, ∀ i ∈ s, lam i / w i = c)
    (hcs : ∀ i ∈ s, lam i * (u i - v i) = 0) :
    (∑ i ∈ s, lam i) * ((∑ i ∈ s, w i * u i) / W - (∑ i ∈ s, w i * v i) / W) = 0 := by
  classical
  rcases hratio with ⟨c, hc⟩
  by_cases hc0 : c = 0
  · have hsum0 : ∑ i ∈ s, lam i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hdiv := (hc i hi).trans hc0
      exact (div_eq_zero_iff.mp hdiv).resolve_right (hw i hi)
    rw [hsum0, zero_mul]
  · have huv : ∀ i ∈ s, u i = v i := fun i hi ↦ by
      have hlam_ne : lam i ≠ 0 := fun h0 ↦ hc0 (by simpa [h0] using (hc i hi).symm)
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hcs i hi)).resolve_left hlam_ne)
    have hdiff0 : (∑ i ∈ s, w i * u i) / W - (∑ i ∈ s, w i * v i) / W = 0 := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [huv i hi], sub_self]
    rw [hdiff0, mul_zero]

private lemma agg_cs_zero {ι K : Type*} [Field K]
    (s : Finset ι) (w lam u : ι → K) (W : K)
    (hw : ∀ i ∈ s, w i ≠ 0)
    (hratio : ∃ c : K, ∀ i ∈ s, lam i / w i = c)
    (hcs : ∀ i ∈ s, lam i * u i = 0) :
    (∑ i ∈ s, lam i) * ((∑ i ∈ s, w i * u i) / W) = 0 := by
  simpa using agg_cs_of_ratio s w lam u (fun _ ↦ 0) W hw hratio (by simpa using hcs)

private lemma block_weightedAvg_const {VRE K : Type*} {R M : ℕ}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    {H : DispatchHorizon VRE R K} (hH : H.IsWellPosed) (k : Fin M) (c : K) :
    (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) * c) /
      (part.aggregateHorizon hpart H).weight k = c := by
  change (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) * c) /
    (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j)) = c
  rw [← Finset.sum_mul, mul_div_cancel_left₀]
  exact (Finset.sum_pos (fun j _ ↦ hH.weight_pos _)
    ⟨⟨0, hpart.blockLen_pos k⟩, Finset.mem_univ _⟩).ne'

/-- Chronological block aggregation preserves complementary slackness whenever `d` has
weight-normalized constant block duals (`part.IsConstantBlockDuals hpart H d`). -/
theorem HorizonPartition.isDispatchComplementarySlack_aggregate
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {x : DispatchSchedule VRE Therm Stor R K}
    {d : DispatchDuals VRE Therm Stor R K}
    (hcs : IsDispatchComplementarySlack P H x d)
    (hdconst : part.IsConstantBlockDuals hpart H d) :
    IsDispatchComplementarySlack P (part.aggregateHorizon hpart H)
      (part.aggregateSchedule hpart H x) (part.aggregateDuals hpart d) := by
  rcases (isDispatchComplementarySlack_iff _ _ _ _).mp hcs with
    ⟨csThLo, csThHi, csVLo, csVHi, csNLo, csNHi,
      csSLo, csSHi, csCLo, csCHi, csDLo, csDHi⟩
  have hw : ∀ (k : Fin M) (j : Fin (part.blockLen k)),
      H.weight (part.globalIdx hpart k j) ≠ 0 := fun k j ↦ (hH.weight_pos _).ne'
  rw [isDispatchComplementarySlack_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    fun k s ↦ csSLo (part.blockEnd hpart k) s,
    fun k s ↦ csSHi (part.blockEnd hpart k) s,
    ?_, ?_, ?_, ?_⟩
  · intro k t
    exact agg_cs_zero Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamThermLo (part.globalIdx hpart k j) t)
      (fun j ↦ x.genTherm (part.globalIdx hpart k j) t)
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ ((hdconst k j).2.1 t).1⟩ (fun j _ ↦ csThLo _ t)
  · intro k t
    have h := agg_cs_of_ratio Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamThermHi (part.globalIdx hpart k j) t)
      (fun _ ↦ P.maxPowerTherm t) (fun j ↦ x.genTherm (part.globalIdx hpart k j) t)
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ ((hdconst k j).2.1 t).2⟩ (fun j _ ↦ csThHi _ t)
    rw [block_weightedAvg_const part hpart hH k] at h
    exact h
  · intro k v
    exact agg_cs_zero Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamVRELo (part.globalIdx hpart k j) v)
      (fun j ↦ x.genVRE (part.globalIdx hpart k j) v)
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ ((hdconst k j).2.2.1 v).1⟩ (fun j _ ↦ csVLo _ v)
  · intro k v
    have hcap : (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) *
        (P.maxPowerVRE v * H.capFactor (part.globalIdx hpart k j) v)) /
        (part.aggregateHorizon hpart H).weight k =
        P.maxPowerVRE v * (part.aggregateHorizon hpart H).capFactor k v := by
      change _ = P.maxPowerVRE v * ((∑ j : Fin (part.blockLen k),
        H.weight (part.globalIdx hpart k j) * H.capFactor (part.globalIdx hpart k j) v) /
        (part.aggregateHorizon hpart H).weight k)
      rw [mul_div_assoc', Finset.mul_sum]
      exact congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ by ring)
    have h := agg_cs_of_ratio Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamVREHi (part.globalIdx hpart k j) v)
      (fun j ↦ P.maxPowerVRE v * H.capFactor (part.globalIdx hpart k j) v)
      (fun j ↦ x.genVRE (part.globalIdx hpart k j) v)
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ ((hdconst k j).2.2.1 v).2⟩ (fun j _ ↦ csVHi _ v)
    rw [hcap] at h
    exact h
  · intro k
    exact agg_cs_zero Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamNspLo (part.globalIdx hpart k j))
      (fun j ↦ x.nsp (part.globalIdx hpart k j))
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ (hdconst k j).2.2.2.1.1⟩ (fun j _ ↦ csNLo _)
  · intro k
    exact agg_cs_of_ratio Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamNspHi (part.globalIdx hpart k j))
      (fun j ↦ H.demand (part.globalIdx hpart k j))
      (fun j ↦ x.nsp (part.globalIdx hpart k j))
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ (hdconst k j).2.2.2.1.2⟩ (fun j _ ↦ csNHi _)
  · intro k s
    exact agg_cs_zero Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamChargeLo (part.globalIdx hpart k j) s)
      (fun j ↦ x.charge (part.globalIdx hpart k j) s)
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ (hdconst k j).2.2.2.2.1 s |>.2.1⟩ (fun j _ ↦ csCLo _ s)
  · intro k s
    have h := agg_cs_of_ratio Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamChargeHi (part.globalIdx hpart k j) s)
      (fun _ ↦ (P.storage s).maxCharge) (fun j ↦ x.charge (part.globalIdx hpart k j) s)
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ (hdconst k j).2.2.2.2.1 s |>.2.2.1⟩ (fun j _ ↦ csCHi _ s)
    rw [block_weightedAvg_const part hpart hH k] at h
    exact h
  · intro k s
    exact agg_cs_zero Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamDischargeLo (part.globalIdx hpart k j) s)
      (fun j ↦ x.discharge (part.globalIdx hpart k j) s)
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ (hdconst k j).2.2.2.2.1 s |>.2.2.2.1⟩ (fun j _ ↦ csDLo _ s)
  · intro k s
    have h := agg_cs_of_ratio Finset.univ (fun j ↦ H.weight (part.globalIdx hpart k j))
      (fun j ↦ d.lamDischargeHi (part.globalIdx hpart k j) s)
      (fun _ ↦ (P.storage s).maxDischarge) (fun j ↦ x.discharge (part.globalIdx hpart k j) s)
      ((part.aggregateHorizon hpart H).weight k) (fun j _ ↦ hw k j)
      ⟨_, fun j _ ↦ (hdconst k j).2.2.2.2.1 s |>.2.2.2.2⟩ (fun j _ ↦ csDHi _ s)
    rw [block_weightedAvg_const part hpart hH k] at h
    exact h

/-- **Exact chronological aggregation theorem under constant block duals**: if `(x, d)` is a KKT
primal–dual optimal pair on `(P, H)` and `d` has weight-normalized constant block duals on
contiguous partition `part`, then:
1. `part.aggregateDuals hpart d` is dual feasible on `part.aggregateHorizon hpart H`,
2. `(part.aggregateSchedule hpart H x, part.aggregateDuals hpart d)` satisfies complementary
   slackness,
3. `part.aggregateSchedule hpart H x` is primal optimal on `part.aggregateHorizon hpart H`,
4. `part.aggregateDuals hpart d` is dual optimal on `part.aggregateHorizon hpart H`,
5. the aggregated primal and dual objective values equal `x.objective P H`
   (and `d.objective P H`), and every primal optimal schedule on `part.aggregateHorizon hpart H`
   attains `x.objective P H`. -/
theorem HorizonPartition.exact_chronological_aggregation_of_constant_duals
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {x : DispatchSchedule VRE Therm Stor R K}
    {d : DispatchDuals VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) (hd : IsDispatchDualFeasible P H d)
    (hcs : IsDispatchComplementarySlack P H x d)
    (hdconst : part.IsConstantBlockDuals hpart H d) :
    let aggH := part.aggregateHorizon hpart H
    let aggX := part.aggregateSchedule hpart H x
    let aggD := part.aggregateDuals hpart d
    IsDispatchDualFeasible P aggH aggD ∧
    IsDispatchComplementarySlack P aggH aggX aggD ∧
    IsDispatchPrimalOptimal P aggH aggX ∧
    IsDispatchDualOptimal P aggH aggD ∧
    aggX.objective P aggH = x.objective P H ∧
    aggD.objective P aggH = d.objective P H ∧
    (∀ y, IsDispatchPrimalOptimal P aggH y → y.objective P aggH = x.objective P H) := by
  intro aggH aggX aggD
  have haggX := part.isDispatchPrimalFeasible_aggregateSchedule hpart P hH hx
  have haggD := part.isDispatchDualFeasible_aggregateDuals hpart P H hd
    (fun k j s ↦ ((hdconst k j).2.2.2.2.1 s).1)
  have haggCS := part.isDispatchComplementarySlack_aggregate hpart P hH hcs hdconst
  have haggX_opt := isDispatchPrimalOptimal_of_kkt haggX haggD haggCS
  have haggD_opt := isDispatchDualOptimal_of_kkt haggX haggD haggCS
  have hobjX := part.objective_aggregateSchedule hpart P hH x
  have hobjD : aggD.objective P aggH = d.objective P H := by
    rw [← (dispatch_objective_eq_iff_complementarySlack haggX haggD).mpr haggCS,
      hobjX, (dispatch_objective_eq_iff_complementarySlack hx hd).mpr hcs]
  refine ⟨haggD, haggCS, haggX_opt, haggD_opt, hobjX, hobjD, fun y hy ↦ ?_⟩
  exact le_antisymm (hy.objective_le haggX) (haggX_opt.objective_le hy.isDispatchPrimalFeasible)
    |>.trans hobjX

private lemma disagg_stat_zero {K : Type*} [Field K] {w a W b c d : K} (hW : W ≠ 0)
    (h : W * a - b - c + d = 0) :
    w * a - w * (b / W) - w * (c / W) + w * (d / W) = 0 := by
  rw [show w * a - w * (b / W) - w * (c / W) + w * (d / W) =
    (w / W) * (W * a - b - c + d) by field_simp [hW], h, mul_zero]

private lemma disagg_stat_ch {K : Type*} [Field K] {w a μ₁ μ₂ c d W : K} (hW : W ≠ 0)
    (h : a - W * μ₁ * μ₂ - c + d = 0) :
    w * (a / W) - w * μ₁ * μ₂ - w * (c / W) + w * (d / W) = 0 := by
  rw [show w * (a / W) - w * μ₁ * μ₂ - w * (c / W) + w * (d / W) =
    (w / W) * (a - W * μ₁ * μ₂ - c + d) by field_simp [hW], h, mul_zero]

private lemma disagg_stat_dis {K : Type*} [Field K] {w a b μ₁ μ₂ c d W : K} (hW : W ≠ 0)
    (h : W * a - b + W * μ₁ / μ₂ - c + d = 0) :
    w * a - w * (b / W) + w * μ₁ / μ₂ - w * (c / W) + w * (d / W) = 0 := by
  rw [show w * a - w * (b / W) + w * μ₁ / μ₂ - w * (c / W) + w * (d / W) =
    (w / W) * (W * a - b + W * μ₁ / μ₂ - c + d) by field_simp [hW], h, mul_zero]

/-- Disaggregating any dual feasible schedule `D` on `part.aggregateHorizon hpart H` via
`part.disaggregateDuals hpart H D` yields a dual feasible schedule on `(P, H)`. -/
theorem HorizonPartition.isDispatchDualFeasible_disaggregateDuals
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {D : DispatchDuals VRE Therm Stor M K}
    (hD : IsDispatchDualFeasible P (part.aggregateHorizon hpart H) D) :
    IsDispatchDualFeasible P H (part.disaggregateDuals hpart H D) := by
  rcases (isDispatchDualNonneg_iff _).mp hD.nonneg with
    ⟨hnTherm, hnVRE, hnNsp, hnSoc, hnCh, hnDis⟩
  rcases (isDispatchStationary_iff _ _ _).mp hD.stationary with
    ⟨hsVRE, hsTherm, hsNsp, hsCh, hsDis, hsSoc⟩
  have hscale : ∀ r : Fin R, ∀ c : K, 0 ≤ c →
      0 ≤ H.weight r * (c / (part.aggregateHorizon hpart H).weight (part.findBlock hpart r)) :=
    fun r c hc ↦ mul_nonneg (hH.weight_pos r).le
      (div_nonneg hc (part.aggregateHorizon_weight_pos hpart hH _).le)
  rw [isDispatchDualFeasible_iff, isDispatchDualNonneg_iff, isDispatchStationary_iff]
  refine ⟨⟨fun r t ↦ ⟨hscale r _ (hnTherm _ t).1, hscale r _ (hnTherm _ t).2⟩,
    fun r v ↦ ⟨hscale r _ (hnVRE _ v).1, hscale r _ (hnVRE _ v).2⟩,
    fun r ↦ ⟨hscale r _ (hnNsp _).1, hscale r _ (hnNsp _).2⟩,
    fun r s ↦ ⟨by dsimp [HorizonPartition.disaggregateDuals]; split_ifs <;> simp [(hnSoc _ s).1],
      by dsimp [HorizonPartition.disaggregateDuals]; split_ifs <;> simp [(hnSoc _ s).2]⟩,
    fun r s ↦ ⟨hscale r _ (hnCh _ s).1, hscale r _ (hnCh _ s).2⟩,
    fun r s ↦ ⟨hscale r _ (hnDis _ s).1, hscale r _ (hnDis _ s).2⟩⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r v
    set k := part.findBlock hpart r
    exact disagg_stat_zero (part.aggregateHorizon_weight_pos hpart hH k).ne' (hsVRE k v)
  · intro r t
    set k := part.findBlock hpart r
    exact disagg_stat_zero (part.aggregateHorizon_weight_pos hpart hH k).ne' (hsTherm k t)
  · intro r
    set k := part.findBlock hpart r
    exact disagg_stat_zero (part.aggregateHorizon_weight_pos hpart hH k).ne' (hsNsp k)
  · intro r s
    set k := part.findBlock hpart r
    exact disagg_stat_ch (part.aggregateHorizon_weight_pos hpart hH k).ne' (hsCh k s)
  · intro r s
    set k := part.findBlock hpart r
    exact disagg_stat_dis (part.aggregateHorizon_weight_pos hpart hH k).ne' (hsDis k s)
  · intro r s
    let k := part.findBlock hpart r
    let j := part.findLocalIdx hpart r
    have hr : part.globalIdx hpart k j = r := part.globalIdx_findBlock hpart r
    by_cases hj : j.val + 1 < part.blockLen k
    · have hne : j.val + 1 ≠ part.blockLen k := hj.ne
      let r' := part.globalIdx hpart k ⟨j.val + 1, hj⟩
      have hlt : r.val + 1 < R := by
        rw [← hr, ← part.globalIdx_succ_val hpart k hj]; exact r'.isLt
      have hr' : (⟨r.val + 1, hlt⟩ : Fin R) = r' := by
        have hval := part.globalIdx_succ_val hpart k hj
        rw [hr] at hval; exact Fin.ext hval.symm
      have hk' : part.findBlock hpart ⟨r.val + 1, hlt⟩ = k := by
        rw [hr']; exact part.findBlock_globalIdx hpart k ⟨j.val + 1, hj⟩
      rw [nextSocMultiplier_lt _ hlt]
      simp only [HorizonPartition.disaggregateDuals, k, j, hne, ↓reduceIte, hk']
      ring
    · have hj_lt : j.val < part.blockLen k := j.isLt
      have hlast : j.val + 1 = part.blockLen k := by omega
      have hrend : r = part.blockEnd hpart k := by
        rw [← hr, part.blockEnd_eq_globalIdx]; congr 1; ext; simp only; omega
      have hnext : nextSocMultiplier (part.disaggregateDuals hpart H D) r s =
          nextSocMultiplier D k s := by
        by_cases hk : k.val + 1 < M
        · let k' : Fin M := ⟨k.val + 1, hk⟩
          let j' : Fin (part.blockLen k') := ⟨0, hpart.blockLen_pos k'⟩
          have hlt : r.val + 1 < R := by
            rw [hrend, show (part.blockEnd hpart k).val + 1 =
              (part.globalIdx hpart k' j').val from by
                have hs := part.globalIdx_succ_zero_val hpart hk
                rw [show (⟨k.val, Nat.lt_of_succ_lt hk⟩ : Fin M) = k from Fin.ext rfl] at hs
                exact hs.symm]
            exact (part.globalIdx hpart k' j').isLt
          have hr' : (⟨r.val + 1, hlt⟩ : Fin R) = part.globalIdx hpart k' j' := by
            ext; simp only; rw [hrend]
            have hs := part.globalIdx_succ_zero_val hpart hk
            rw [show (⟨k.val, Nat.lt_of_succ_lt hk⟩ : Fin M) = k from Fin.ext rfl] at hs
            exact hs.symm
          rw [nextSocMultiplier_lt _ hlt, nextSocMultiplier_lt _ hk]
          simp only [HorizonPartition.disaggregateDuals, hr', part.findBlock_globalIdx]
          rfl
        · have hM : 0 < M := Nat.zero_lt_of_lt k.isLt
          have hR : 0 < R := Nat.zero_lt_of_lt r.isLt
          have hk_eq : k = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ := by
            ext; simp only; omega
          have hnot : ¬ r.val + 1 < R := by
            rw [hrend, hk_eq, part.blockEnd_last hpart hM hR]; simp only; omega
          rw [nextSocMultiplier_last _ hnot, nextSocMultiplier_last _ hk]
          rfl
      rw [hnext]
      simp only [HorizonPartition.disaggregateDuals, k, j, hlast, ↓reduceIte]
      exact hsSoc k s

/-- Dual disaggregation preserves the exact Lagrangian dual objective value whenever `H` is
well-posed. -/
theorem HorizonPartition.objective_disaggregateDuals
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (part : HorizonPartition R M) (hpart : part.IsContiguous)
    (P : DispatchParameters VRE Therm Stor K) {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) (D : DispatchDuals VRE Therm Stor M K) :
    (part.disaggregateDuals hpart H D).objective P H =
      D.objective P (part.aggregateHorizon hpart H) := by
  simp only [DispatchDuals.objective_eq]
  rw [part.sum_horizonPartition_eq hpart]
  have hblock : ∀ k : Fin M,
      (∑ j : Fin (part.blockLen k),
        ((part.disaggregateDuals hpart H D).muBal (part.globalIdx hpart k j) *
          H.demand (part.globalIdx hpart k j) -
        (∑ t : Therm, (part.disaggregateDuals hpart H D).lamThermHi
          (part.globalIdx hpart k j) t * P.maxPowerTherm t) -
        (∑ v : VRE, (part.disaggregateDuals hpart H D).lamVREHi
          (part.globalIdx hpart k j) v *
          (P.maxPowerVRE v * H.capFactor (part.globalIdx hpart k j) v)) -
        (part.disaggregateDuals hpart H D).lamNspHi (part.globalIdx hpart k j) *
          H.demand (part.globalIdx hpart k j) +
        (∑ s : Stor, ((part.disaggregateDuals hpart H D).lamSocLo
          (part.globalIdx hpart k j) s * (P.storage s).socMin -
          (part.disaggregateDuals hpart H D).lamSocHi
            (part.globalIdx hpart k j) s * (P.storage s).socMax -
          (part.disaggregateDuals hpart H D).lamChargeHi
            (part.globalIdx hpart k j) s * (P.storage s).maxCharge -
          (part.disaggregateDuals hpart H D).lamDischargeHi
            (part.globalIdx hpart k j) s * (P.storage s).maxDischarge)))) =
      (D.muBal k * (part.aggregateHorizon hpart H).demand k -
        (∑ t : Therm, D.lamThermHi k t * P.maxPowerTherm t) -
        (∑ v : VRE, D.lamVREHi k v *
          (P.maxPowerVRE v * (part.aggregateHorizon hpart H).capFactor k v)) -
        D.lamNspHi k * (part.aggregateHorizon hpart H).demand k +
        (∑ s : Stor, (D.lamSocLo k s * (P.storage s).socMin -
          D.lamSocHi k s * (P.storage s).socMax -
          D.lamChargeHi k s * (P.storage s).maxCharge -
          D.lamDischargeHi k s * (P.storage s).maxDischarge))) := by
    intro k
    have hW := (part.aggregateHorizon_weight_pos hpart hH k).ne'
    let W := (part.aggregateHorizon hpart H).weight k
    have hsumW : (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j)) = W := rfl
    simp only [HorizonPartition.disaggregateDuals, part.findBlock_globalIdx,
      part.findLocalIdx_globalIdx_val]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (part.blockLen k))))
        (t := (Finset.univ : Finset Stor))]
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (part.blockLen k))))
        (t := (Finset.univ : Finset Therm)),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (part.blockLen k))))
        (t := (Finset.univ : Finset VRE))]
    have hconstMul : ∀ c : K, (∑ j : Fin (part.blockLen k),
        H.weight (part.globalIdx hpart k j) * (c / W)) = c := fun c ↦ by
      rw [← Finset.sum_mul, hsumW, mul_div_cancel₀ c hW]
    have hpairMul : ∀ (c : K) (f : Fin (part.blockLen k) → K),
        (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) * (c / W) * f j) =
        c * ((∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) * f j) / W) :=
      fun c f ↦ by
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hW]
    have h2 : ∀ t, (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) *
        (D.lamThermHi k t / W) * P.maxPowerTherm t) =
        D.lamThermHi k t * P.maxPowerTherm t := fun t ↦ by
      rw [← Finset.sum_mul]; exact congrArg (· * P.maxPowerTherm t) (hconstMul _)
    have h3 : ∀ v, (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) *
        (D.lamVREHi k v / W) * (P.maxPowerVRE v * H.capFactor (part.globalIdx hpart k j) v)) =
        D.lamVREHi k v * (P.maxPowerVRE v * (part.aggregateHorizon hpart H).capFactor k v) :=
      fun v ↦ by
        have hcap : (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) *
            (P.maxPowerVRE v * H.capFactor (part.globalIdx hpart k j) v)) =
            P.maxPowerVRE v * ∑ j : Fin (part.blockLen k),
              H.weight (part.globalIdx hpart k j) * H.capFactor (part.globalIdx hpart k j) v := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpairMul (D.lamVREHi k v), hcap]
        change D.lamVREHi k v * ((P.maxPowerVRE v * _) / W) =
          D.lamVREHi k v * (P.maxPowerVRE v * (_ / W))
        rw [← mul_div_assoc']
    have h5 : (∑ s : Stor, ∑ j : Fin (part.blockLen k),
        ((if j.val + 1 = part.blockLen k then D.lamSocLo k s else 0) * (P.storage s).socMin -
         (if j.val + 1 = part.blockLen k then D.lamSocHi k s else 0) * (P.storage s).socMax -
         H.weight (part.globalIdx hpart k j) * (D.lamChargeHi k s / W) *
           (P.storage s).maxCharge -
         H.weight (part.globalIdx hpart k j) * (D.lamDischargeHi k s / W) *
           (P.storage s).maxDischarge)) =
        ∑ s : Stor, (D.lamSocLo k s * (P.storage s).socMin -
          D.lamSocHi k s * (P.storage s).socMax -
          D.lamChargeHi k s * (P.storage s).maxCharge -
          D.lamDischargeHi k s * (P.storage s).maxDischarge) :=
      Finset.sum_congr rfl fun s _ ↦ by
        simp only [Finset.sum_sub_distrib]
        have hkpos := hpart.blockLen_pos k
        let jEnd : Fin (part.blockLen k) :=
          ⟨part.blockLen k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩
        have hjEnd : ∀ j : Fin (part.blockLen k), j.val + 1 = part.blockLen k ↔ j = jEnd :=
          fun j ↦ ⟨fun h ↦ Fin.ext (by simp [jEnd]; omega),
            fun h ↦ by subst h; simp [jEnd]; omega⟩
        have hSLo : (∑ j : Fin (part.blockLen k),
            (if j.val + 1 = part.blockLen k then D.lamSocLo k s else 0) *
              (P.storage s).socMin) = D.lamSocLo k s * (P.storage s).socMin := by simp [hjEnd]
        have hSHi : (∑ j : Fin (part.blockLen k),
            (if j.val + 1 = part.blockLen k then D.lamSocHi k s else 0) *
              (P.storage s).socMax) = D.lamSocHi k s * (P.storage s).socMax := by simp [hjEnd]
        have hCh : (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) *
            (D.lamChargeHi k s / W) * (P.storage s).maxCharge) =
            D.lamChargeHi k s * (P.storage s).maxCharge := by
          rw [← Finset.sum_mul]; exact congrArg (· * (P.storage s).maxCharge) (hconstMul _)
        have hDis : (∑ j : Fin (part.blockLen k), H.weight (part.globalIdx hpart k j) *
            (D.lamDischargeHi k s / W) * (P.storage s).maxDischarge) =
            D.lamDischargeHi k s * (P.storage s).maxDischarge := by
          rw [← Finset.sum_mul]; exact congrArg (· * (P.storage s).maxDischarge) (hconstMul _)
        rw [hSLo, hSHi, hCh, hDis]
    dsimp only [W] at h5
    simp only [Finset.sum_sub_distrib] at h5
    rw [hpairMul (D.muBal k) (fun j ↦ H.demand (part.globalIdx hpart k j)),
      Finset.sum_congr rfl fun t _ ↦ h2 t, Finset.sum_congr rfl fun v _ ↦ h3 v,
      hpairMul (D.lamNspHi k) (fun j ↦ H.demand (part.globalIdx hpart k j)), h5]
    rfl
  rw [Finset.sum_congr rfl fun k _ ↦ hblock k]
  congr 1
  by_cases hM : 0 < M
  · have hR : 0 < R := by
      have hsum := hpart.sum_blockLen
      have hle := Finset.single_le_sum (f := part.blockLen) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ ⟨0, hM⟩)
      have hpos := hpart.blockLen_pos ⟨0, hM⟩
      omega
    have hfb : part.findBlock hpart ⟨0, hR⟩ = ⟨0, hM⟩ := by
      rw [← part.globalIdx_zero_zero hpart hM hR, part.findBlock_globalIdx]
    simp only [hR, hM, ↓reduceDIte, HorizonPartition.disaggregateDuals, hfb]
  · have hR0 : R = 0 := by
      have hsum := hpart.sum_blockLen
      have hM0 : M = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hM)
      subst hM0; simp at hsum; exact hsum.symm
    have hnotR : ¬ 0 < R := by omega
    simp only [hnotR, hM, ↓reduceDIte]

end ChronologicalExactAggregation

/-! ### 3. Arbitrary Cluster Aggregation for Unlinked Storage -/

section UnlinkedClusterAggregation

/-- Aggregate a dispatch horizon `H` over `R` periods into `M` clusters via a surjective cluster
assignment `cluster : Fin R → Fin M`. -/
def clusterAggregateHorizon {VRE K : Type*} {R M : ℕ} [Field K]
    (cluster : Fin R → Fin M) (H : DispatchHorizon VRE R K) :
    DispatchHorizon VRE M K where
  weight k := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r
  demand k := (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r * H.demand r) /
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r)
  capFactor k v :=
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r * H.capFactor r v) /
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r)

/-- Cluster weights of `clusterAggregateHorizon cluster H` are strictly positive when `cluster`
is surjective and `H` is well-posed. -/
theorem clusterAggregateHorizon_weight_pos {VRE K : Type*} {R M : ℕ}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cluster : Fin R → Fin M) (hsurj : Function.Surjective cluster)
    {H : DispatchHorizon VRE R K} (hH : H.IsWellPosed) (k : Fin M) :
    0 < (clusterAggregateHorizon cluster H).weight k := by
  obtain ⟨r, hr⟩ := hsurj k
  exact Finset.sum_pos (fun r' _ ↦ hH.weight_pos r')
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩

/-- Arbitrary cluster aggregation preserves horizon well-posedness when `cluster` is surjective. -/
theorem clusterAggregateHorizon_isWellPosed {VRE K : Type*} {R M : ℕ}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cluster : Fin R → Fin M) (hsurj : Function.Surjective cluster)
    {H : DispatchHorizon VRE R K} (hH : H.IsWellPosed) :
    (clusterAggregateHorizon cluster H).IsWellPosed :=
  (DispatchHorizon.isWellPosed_iff _).mpr
    ⟨fun k ↦ clusterAggregateHorizon_weight_pos cluster hsurj hH k,
      fun k ↦ div_nonneg (Finset.sum_nonneg fun r _ ↦
        mul_nonneg (hH.weight_pos r).le (hH.demand_nonneg r))
        (clusterAggregateHorizon_weight_pos cluster hsurj hH k).le,
      fun k v ↦ div_nonneg (Finset.sum_nonneg fun r _ ↦
        mul_nonneg (hH.weight_pos r).le (hH.capFactor_nonneg r v))
        (clusterAggregateHorizon_weight_pos cluster hsurj hH k).le⟩

/-- Aggregate a dispatch schedule `x` across arbitrary clusters `cluster : Fin R → Fin M` using
`H.weight`-weighted cluster averages for flow variables and `socMin` for state of charge. -/
def clusterAggregateSchedule {VRE Therm Stor K : Type*} {R M : ℕ} [Field K]
    (cluster : Fin R → Fin M) (P : DispatchParameters VRE Therm Stor K)
    (H : DispatchHorizon VRE R K) (x : DispatchSchedule VRE Therm Stor R K) :
    DispatchSchedule VRE Therm Stor M K where
  genVRE k v :=
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r * x.genVRE r v) /
      (clusterAggregateHorizon cluster H).weight k
  genTherm k t :=
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r * x.genTherm r t) /
      (clusterAggregateHorizon cluster H).weight k
  nsp k :=
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r * x.nsp r) /
      (clusterAggregateHorizon cluster H).weight k
  charge k s :=
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r * x.charge r s) /
      (clusterAggregateHorizon cluster H).weight k
  discharge k s :=
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r * x.discharge r s) /
      (clusterAggregateHorizon cluster H).weight k
  soc _ s := (P.storage s).socMin

private lemma sum_clusterAvg {ι κ K : Type*} [Fintype κ] [Field K]
    (s : Finset ι) (w : ι → K) (f : ι → κ → K) (W : K) :
    (∑ c : κ, (∑ i ∈ s, w i * f i c) / W) = (∑ i ∈ s, w i * ∑ c : κ, f i c) / W := by
  rw [← Finset.sum_div, Finset.sum_comm]
  exact congrArg (· / W) (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm)

private lemma sum_mul_clusterAvg {ι κ K : Type*} [Fintype κ] [Field K]
    (s : Finset ι) (w : ι → K) (c : κ → K) (g : ι → κ → K) (W : K) :
    (∑ i : κ, c i * ((∑ j ∈ s, w j * g j i) / W)) =
      (∑ j ∈ s, w j * ∑ i : κ, c i * g j i) / W := by
  simp_rw [mul_div_assoc', Finset.mul_sum]; rw [← Finset.sum_div, Finset.sum_comm]
  exact congrArg (· / W) (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma clusterAvg_box {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w a : ι → K) (c : K) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hac : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ c) (hW : 0 < ∑ i ∈ s, w i) :
    0 ≤ (∑ i ∈ s, w i * a i) / (∑ i ∈ s, w i) ∧
      (∑ i ∈ s, w i * a i) / (∑ i ∈ s, w i) ≤ c := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hac i hi).1) hW.le, ?_⟩
  rw [div_le_iff₀ hW, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    (mul_le_mul_of_nonneg_left (hac i hi).2 (hw i hi)).trans_eq (mul_comm _ _)

/-- Arbitrary cluster aggregation preserves the exact dispatch objective value when `cluster` is
surjective and `H` is well-posed. -/
theorem objective_clusterAggregateSchedule {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cluster : Fin R → Fin M) (hsurj : Function.Surjective cluster)
    (P : DispatchParameters VRE Therm Stor K) {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) (x : DispatchSchedule VRE Therm Stor R K) :
    (clusterAggregateSchedule cluster P H x).objective P (clusterAggregateHorizon cluster H) =
      x.objective P H := by
  rw [DispatchSchedule.objective_eq, DispatchSchedule.objective_eq,
    ← Finset.sum_fiberwise Finset.univ cluster]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hW := (clusterAggregateHorizon_weight_pos cluster hsurj hH k).ne'
  let C := Finset.univ.filter (fun r : Fin R ↦ cluster r = k)
  simp only [clusterAggregateSchedule, clusterAggregateHorizon] at hW ⊢
  change (∑ r ∈ C, H.weight r) *
      ((∑ v : VRE, P.genCostVRE v * ((∑ r ∈ C, H.weight r * x.genVRE r v) / ∑ r ∈ C, H.weight r)) +
       (∑ t : Therm, P.genCostTherm t *
         ((∑ r ∈ C, H.weight r * x.genTherm r t) / ∑ r ∈ C, H.weight r)) +
       (∑ s : Stor, (P.storage s).disCost *
         ((∑ r ∈ C, H.weight r * x.discharge r s) / ∑ r ∈ C, H.weight r)) +
       P.nspCost * ((∑ r ∈ C, H.weight r * x.nsp r) / ∑ r ∈ C, H.weight r)) =
    ∑ r ∈ C, H.weight r * ((∑ v : VRE, P.genCostVRE v * x.genVRE r v) +
      (∑ t : Therm, P.genCostTherm t * x.genTherm r t) +
      (∑ s : Stor, (P.storage s).disCost * x.discharge r s) + P.nspCost * x.nsp r)
  rw [sum_mul_clusterAvg C H.weight P.genCostVRE x.genVRE,
    sum_mul_clusterAvg C H.weight P.genCostTherm x.genTherm,
    sum_mul_clusterAvg C H.weight (fun s ↦ (P.storage s).disCost) x.discharge,
    mul_div_assoc', Finset.mul_sum,
    ← add_div, ← add_div, ← add_div, mul_div_cancel₀ _ hW,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [mul_add, Finset.mul_sum, mul_left_comm P.nspCost]

private lemma unlinked_netCharge_eq_zero_of_socMin_eq_socMax
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {x : DispatchSchedule VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x)
    (hsocCap : ∀ s : Stor, (P.storage s).socMin = (P.storage s).socMax)
    (r : Fin R) (s : Stor) :
    (P.storage s).effCharge * x.charge r s - x.discharge r s / (P.storage s).effDischarge = 0 := by
  have hsb := (isSocWithinBounds_iff _ _).mp hx.socWithinBounds
  have hsocEq : ∀ r' : Fin R, x.soc r' s = (P.storage s).socMin := fun r' ↦
    le_antisymm ((hsb r' s).2.trans_eq (hsocCap s).symm) (hsb r' s).1
  have hmul : H.weight r * ((P.storage s).effCharge * x.charge r s -
      x.discharge r s / (P.storage s).effDischarge) = 0 := by
    rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
    · have hR : 0 < R := Nat.zero_lt_of_lt r.isLt
      have hr_eq : r = ⟨0, hR⟩ := Fin.ext hr0
      subst hr_eq
      have hinit := (isSocInitialized_iff _ _ _).mp hx.socInitialized hR s
      rw [hsocEq ⟨0, hR⟩] at hinit
      linear_combination -hinit
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
      have hmR : m + 1 < R := by have := r.isLt; omega
      have hr_eq : r = ⟨m + 1, hmR⟩ := Fin.ext hm
      subst hr_eq
      have hstep := (isSocStepConsistent_iff _ _ _).mp hx.socStepConsistent m hmR s
      rw [hsocEq ⟨m + 1, hmR⟩, hsocEq ⟨m, Nat.lt_of_succ_lt hmR⟩] at hstep
      linear_combination -hstep
  exact (mul_eq_zero.mp hmul).resolve_left (hH.weight_pos r).ne'

/-- When storage has zero energy capacity (`∀ s, (P.storage s).socMin = (P.storage s).socMax`),
arbitrary non-contiguous cluster aggregation preserves primal feasibility unconditionally. -/
theorem isDispatchPrimalFeasible_clusterAggregateSchedule
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cluster : Fin R → Fin M) (hsurj : Function.Surjective cluster)
    (P : DispatchParameters VRE Therm Stor K) {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {x : DispatchSchedule VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x)
    (hsocCap : ∀ s : Stor, (P.storage s).socMin = (P.storage s).socMax) :
    IsDispatchPrimalFeasible P (clusterAggregateHorizon cluster H)
      (clusterAggregateSchedule cluster P H x) := by
  have hW_pos := fun k ↦ clusterAggregateHorizon_weight_pos cluster hsurj hH k
  have hnet : ∀ k : Fin M, ∀ s : Stor,
      (P.storage s).effCharge * (clusterAggregateSchedule cluster P H x).charge k s -
        (clusterAggregateSchedule cluster P H x).discharge k s /
          (P.storage s).effDischarge = 0 := fun k s ↦ by
    simp only [clusterAggregateSchedule]
    let W := (clusterAggregateHorizon cluster H).weight k
    have hsum : (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k),
        H.weight r * ((P.storage s).effCharge * x.charge r s -
          x.discharge r s / (P.storage s).effDischarge)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [unlinked_netCharge_eq_zero_of_socMin_eq_socMax hH hx hsocCap r s, mul_zero]
    calc (P.storage s).effCharge * ((∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k),
            H.weight r * x.charge r s) / W) -
          ((∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k),
            H.weight r * x.discharge r s) / W) / (P.storage s).effDischarge
        = (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k),
            H.weight r * ((P.storage s).effCharge * x.charge r s -
              x.discharge r s / (P.storage s).effDischarge)) / W := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_div_assoc', Finset.mul_sum,
            div_right_comm, ← Finset.sum_div, ← sub_div, mul_left_comm (P.storage s).effCharge]
      _ = 0 := by rw [hsum, zero_div]
  have hpb := (isPowerBalanced_iff _ _ _).mp hx.powerBalanced
  have htb := (isThermWithinBounds_iff _ _).mp hx.thermWithinBounds
  have hvb := (isVREWithinBounds_iff _ _ _).mp hx.vreWithinBounds
  have hnb := (isNspWithinBounds_iff _ _).mp hx.nspWithinBounds
  have hcb := (isChargeWithinBounds_iff _ _).mp hx.chargeWithinBounds
  have hdb := (isDischargeWithinBounds_iff _ _).mp hx.dischargeWithinBounds
  rw [isDispatchPrimalFeasible_iff, isPowerBalanced_iff, isThermWithinBounds_iff,
    isVREWithinBounds_iff, isNspWithinBounds_iff, isSocInitialized_iff, isSocStepConsistent_iff,
    isSocTerminal_iff, isSocWithinBounds_iff, isChargeWithinBounds_iff,
    isDischargeWithinBounds_iff]
  refine ⟨?_,
    fun k t ↦ clusterAvg_box _ _ _ (P.maxPowerTherm t) (fun r _ ↦ (hH.weight_pos r).le)
      (fun r _ ↦ htb r t) (hW_pos k),
    ?_,
    fun k ↦ ⟨div_nonneg (Finset.sum_nonneg fun r _ ↦
        mul_nonneg (hH.weight_pos r).le (hnb r).1) (hW_pos k).le,
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (hnb r).2 (hH.weight_pos r).le)
        (hW_pos k).le⟩,
    ?_, ?_,
    fun _ s ↦ by simp [clusterAggregateSchedule],
    fun _ s ↦ ⟨le_rfl, (hsocCap s).le⟩,
    fun k s ↦ clusterAvg_box _ _ _ (P.storage s).maxCharge (fun r _ ↦ (hH.weight_pos r).le)
      (fun r _ ↦ hcb r s) (hW_pos k),
    fun k s ↦ clusterAvg_box _ _ _ (P.storage s).maxDischarge (fun r _ ↦ (hH.weight_pos r).le)
      (fun r _ ↦ hdb r s) (hW_pos k)⟩
  · intro k
    let C := Finset.univ.filter (fun r : Fin R ↦ cluster r = k)
    let W := (clusterAggregateHorizon cluster H).weight k
    simp only [clusterAggregateSchedule, clusterAggregateHorizon]
    change (∑ v : VRE, (∑ r ∈ C, H.weight r * x.genVRE r v) / W) +
      (∑ t : Therm, (∑ r ∈ C, H.weight r * x.genTherm r t) / W) +
      (∑ s : Stor, ((∑ r ∈ C, H.weight r * x.discharge r s) / W -
        (∑ r ∈ C, H.weight r * x.charge r s) / W)) +
      (∑ r ∈ C, H.weight r * x.nsp r) / W = _ / W
    rw [Finset.sum_sub_distrib, sum_clusterAvg C H.weight x.genVRE W,
      sum_clusterAvg C H.weight x.genTherm W, sum_clusterAvg C H.weight x.discharge W,
      sum_clusterAvg C H.weight x.charge W, ← sub_div, ← add_div, ← add_div, ← add_div,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine congrArg (· / W) (Finset.sum_congr rfl fun r _ ↦ ?_)
    have hmul := congrArg (H.weight r * ·) (hpb r)
    rw [← hmul]; simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  · intro k v
    refine ⟨div_nonneg (Finset.sum_nonneg fun r _ ↦
        mul_nonneg (hH.weight_pos r).le (hvb r v).1) (hW_pos k).le, ?_⟩
    simp only [clusterAggregateSchedule, clusterAggregateHorizon]
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_) (hW_pos k).le
    calc H.weight r * x.genVRE r v
        ≤ H.weight r * (P.maxPowerVRE v * H.capFactor r v) :=
          mul_le_mul_of_nonneg_left (hvb r v).2 (hH.weight_pos r).le
      _ = P.maxPowerVRE v * (H.weight r * H.capFactor r v) := by ring
  · intro hM s
    change (P.storage s).socMin = (P.storage s).socMin +
      (clusterAggregateHorizon cluster H).weight ⟨0, hM⟩ * _
    rw [hnet ⟨0, hM⟩ s, mul_zero, add_zero]
  · intro k hk s
    change (P.storage s).socMin = (P.storage s).socMin +
      (clusterAggregateHorizon cluster H).weight ⟨k + 1, hk⟩ * _
    rw [hnet ⟨k + 1, hk⟩ s, mul_zero, add_zero]

/-- **Unconditional non-contiguous cluster aggregation lower bound** for zero-energy-capacity
storage (`∀ s, (P.storage s).socMin = (P.storage s).socMax`). -/
theorem clusterAggregate_optObj_le
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cluster : Fin R → Fin M) (hsurj : Function.Surjective cluster)
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {x : DispatchSchedule VRE Therm Stor R K}
    (hx : IsDispatchPrimalOptimal P H x)
    (hsocCap : ∀ s : Stor, (P.storage s).socMin = (P.storage s).socMax)
    {y : DispatchSchedule VRE Therm Stor M K}
    (hy : IsDispatchPrimalOptimal P (clusterAggregateHorizon cluster H) y) :
    y.objective P (clusterAggregateHorizon cluster H) ≤ x.objective P H :=
  (hy.objective_le (isDispatchPrimalFeasible_clusterAggregateSchedule cluster hsurj P hH
    hx.isDispatchPrimalFeasible hsocCap)).trans_eq
    (objective_clusterAggregateSchedule cluster hsurj P hH x)

/-- Weight-normalized constant cluster duals predicate: within every cluster `cluster⁻¹(k)`, the
per-unit-weight balance and flow bound multipliers `(d.muBal / H.weight)`, `(d.lam* / H.weight)`
are constant across all periods in that cluster. -/
def IsConstantClusterDuals {VRE Therm Stor K : Type*} {R M : ℕ} [Div K]
    (cluster : Fin R → Fin M) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) : Prop :=
  ∀ ⦃r₁ r₂ : Fin R⦄, cluster r₁ = cluster r₂ →
    d.muBal r₁ / H.weight r₁ = d.muBal r₂ / H.weight r₂ ∧
    (∀ t, d.lamThermLo r₁ t / H.weight r₁ = d.lamThermLo r₂ t / H.weight r₂ ∧
          d.lamThermHi r₁ t / H.weight r₁ = d.lamThermHi r₂ t / H.weight r₂) ∧
    (∀ v, d.lamVRELo r₁ v / H.weight r₁ = d.lamVRELo r₂ v / H.weight r₂ ∧
          d.lamVREHi r₁ v / H.weight r₁ = d.lamVREHi r₂ v / H.weight r₂) ∧
    (d.lamNspLo r₁ / H.weight r₁ = d.lamNspLo r₂ / H.weight r₂ ∧
     d.lamNspHi r₁ / H.weight r₁ = d.lamNspHi r₂ / H.weight r₂) ∧
    (∀ s, d.lamChargeLo r₁ s / H.weight r₁ = d.lamChargeLo r₂ s / H.weight r₂ ∧
          d.lamChargeHi r₁ s / H.weight r₁ = d.lamChargeHi r₂ s / H.weight r₂ ∧
          d.lamDischargeLo r₁ s / H.weight r₁ = d.lamDischargeLo r₂ s / H.weight r₂ ∧
          d.lamDischargeHi r₁ s / H.weight r₁ = d.lamDischargeHi r₂ s / H.weight r₂)

theorem isConstantClusterDuals_def {VRE Therm Stor K : Type*} {R M : ℕ} [Div K]
    (cluster : Fin R → Fin M) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) :
    IsConstantClusterDuals cluster H d =
      (∀ ⦃r₁ r₂ : Fin R⦄, cluster r₁ = cluster r₂ →
        d.muBal r₁ / H.weight r₁ = d.muBal r₂ / H.weight r₂ ∧
        (∀ t, d.lamThermLo r₁ t / H.weight r₁ = d.lamThermLo r₂ t / H.weight r₂ ∧
              d.lamThermHi r₁ t / H.weight r₁ = d.lamThermHi r₂ t / H.weight r₂) ∧
        (∀ v, d.lamVRELo r₁ v / H.weight r₁ = d.lamVRELo r₂ v / H.weight r₂ ∧
              d.lamVREHi r₁ v / H.weight r₁ = d.lamVREHi r₂ v / H.weight r₂) ∧
        (d.lamNspLo r₁ / H.weight r₁ = d.lamNspLo r₂ / H.weight r₂ ∧
         d.lamNspHi r₁ / H.weight r₁ = d.lamNspHi r₂ / H.weight r₂) ∧
        (∀ s, d.lamChargeLo r₁ s / H.weight r₁ = d.lamChargeLo r₂ s / H.weight r₂ ∧
              d.lamChargeHi r₁ s / H.weight r₁ = d.lamChargeHi r₂ s / H.weight r₂ ∧
              d.lamDischargeLo r₁ s / H.weight r₁ = d.lamDischargeLo r₂ s / H.weight r₂ ∧
              d.lamDischargeHi r₁ s / H.weight r₁ = d.lamDischargeHi r₂ s / H.weight r₂)) := by rfl

@[grind =] theorem isConstantClusterDuals_iff {VRE Therm Stor K : Type*} {R M : ℕ} [Div K]
    (cluster : Fin R → Fin M) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) :
    IsConstantClusterDuals cluster H d ↔
      ∀ ⦃r₁ r₂ : Fin R⦄, cluster r₁ = cluster r₂ →
        d.muBal r₁ / H.weight r₁ = d.muBal r₂ / H.weight r₂ ∧
        (∀ t, d.lamThermLo r₁ t / H.weight r₁ = d.lamThermLo r₂ t / H.weight r₂ ∧
              d.lamThermHi r₁ t / H.weight r₁ = d.lamThermHi r₂ t / H.weight r₂) ∧
        (∀ v, d.lamVRELo r₁ v / H.weight r₁ = d.lamVRELo r₂ v / H.weight r₂ ∧
              d.lamVREHi r₁ v / H.weight r₁ = d.lamVREHi r₂ v / H.weight r₂) ∧
        (d.lamNspLo r₁ / H.weight r₁ = d.lamNspLo r₂ / H.weight r₂ ∧
         d.lamNspHi r₁ / H.weight r₁ = d.lamNspHi r₂ / H.weight r₂) ∧
        (∀ s, d.lamChargeLo r₁ s / H.weight r₁ = d.lamChargeLo r₂ s / H.weight r₂ ∧
              d.lamChargeHi r₁ s / H.weight r₁ = d.lamChargeHi r₂ s / H.weight r₂ ∧
              d.lamDischargeLo r₁ s / H.weight r₁ = d.lamDischargeLo r₂ s / H.weight r₂ ∧
              d.lamDischargeHi r₁ s / H.weight r₁ = d.lamDischargeHi r₂ s / H.weight r₂) := by rfl

/-- Weighted cluster average state-of-charge shadow price. -/
def clusterMuSoc {VRE Stor K : Type*} {R M : ℕ} [Field K]
    (cluster : Fin R → Fin M) (H : DispatchHorizon VRE R K) (muSoc : Fin R → Stor → K)
    (k : Fin M) (s : Stor) : K :=
  (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r * muSoc r s) /
    (clusterAggregateHorizon cluster H).weight k

/-- Aggregate a dual schedule `d` over arbitrary clusters `cluster : Fin R → Fin M` for unlinked
(`socMin = socMax`) storage, summing balance/flow multipliers across each cluster and setting
cluster state-of-charge shadow prices via weighted cluster averages and positive/negative parts of
the resulting state-of-charge stationarity residual. -/
def clusterAggregateDuals {VRE Therm Stor K : Type*} {R M : ℕ}
    [Field K] [LinearOrder K]
    (cluster : Fin R → Fin M) (H : DispatchHorizon VRE R K)
    (d : DispatchDuals VRE Therm Stor R K) : DispatchDuals VRE Therm Stor M K where
  muBal k := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.muBal r
  lamThermLo k t := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamThermLo r t
  lamThermHi k t := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamThermHi r t
  lamVRELo k v := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamVRELo r v
  lamVREHi k v := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamVREHi r v
  lamNspLo k := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamNspLo r
  lamNspHi k := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamNspHi r
  muSoc k s := clusterMuSoc cluster H d.muSoc k s
  muFin _ := 0
  lamSocLo k s := max 0 (clusterMuSoc cluster H d.muSoc k s +
    if h : k.val + 1 < M then -clusterMuSoc cluster H d.muSoc ⟨k.val + 1, h⟩ s else 0)
  lamSocHi k s := max 0 (-(clusterMuSoc cluster H d.muSoc k s +
    if h : k.val + 1 < M then -clusterMuSoc cluster H d.muSoc ⟨k.val + 1, h⟩ s else 0))
  lamChargeLo k s := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamChargeLo r s
  lamChargeHi k s := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamChargeHi r s
  lamDischargeLo k s := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamDischargeLo r s
  lamDischargeHi k s := ∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), d.lamDischargeHi r s

private lemma cluster_ratio_exists {R M : ℕ} {K : Type*} [Div K]
    (cluster : Fin R → Fin M) (hsurj : Function.Surjective cluster)
    (w f : Fin R → K)
    (hf : ∀ ⦃r₁ r₂ : Fin R⦄, cluster r₁ = cluster r₂ → f r₁ / w r₁ = f r₂ / w r₂)
    (k : Fin M) :
    ∃ c : K, ∀ r ∈ Finset.univ.filter (fun r : Fin R ↦ cluster r = k), f r / w r = c := by
  obtain ⟨r₀, hr₀⟩ := hsurj k
  exact ⟨f r₀ / w r₀, fun r hr ↦ hf ((Finset.mem_filter.mp hr).2.trans hr₀.symm)⟩

private lemma cluster_cs_zero {R M : ℕ} {K : Type*} [Field K]
    (cluster : Fin R → Fin M) (hsurj : Function.Surjective cluster)
    (w lam u : Fin R → K) (W : K) (hw : ∀ r, w r ≠ 0)
    (hd : ∀ ⦃r₁ r₂ : Fin R⦄, cluster r₁ = cluster r₂ → lam r₁ / w r₁ = lam r₂ / w r₂)
    (hcs : ∀ r, lam r * u r = 0) (k : Fin M) :
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), lam r) *
      ((∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), w r * u r) / W) = 0 :=
  agg_cs_zero _ w lam u W (fun r _ ↦ hw r) (cluster_ratio_exists cluster hsurj w lam hd k)
    (fun r _ ↦ hcs r)

private lemma cluster_cs_hi {R M : ℕ} {K : Type*} [Field K]
    (cluster : Fin R → Fin M) (hsurj : Function.Surjective cluster)
    (w lam hi u : Fin R → K) (W : K) (hw : ∀ r, w r ≠ 0)
    (hd : ∀ ⦃r₁ r₂ : Fin R⦄, cluster r₁ = cluster r₂ → lam r₁ / w r₁ = lam r₂ / w r₂)
    (hcs : ∀ r, lam r * (hi r - u r) = 0) (k : Fin M) :
    (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), lam r) *
      ((∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), w r * hi r) / W -
       (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), w r * u r) / W) = 0 :=
  agg_cs_of_ratio _ w lam hi u W (fun r _ ↦ hw r)
    (cluster_ratio_exists cluster hsurj w lam hd k) (fun r _ ↦ hcs r)

/-- **Exact unlinked cluster aggregation theorem under constant cluster duals**: for any
surjective (possibly non-contiguous) clustering `cluster : Fin R → Fin M` and zero-energy-capacity
storage (`∀ s, (P.storage s).socMin = (P.storage s).socMax`), if `(x, d)` is a KKT primal–dual
optimal pair on `(P, H)` and `d` has weight-normalized constant cluster duals on `cluster`, then
`clusterAggregateDuals cluster H d` is dual feasible, `(clusterAggregateSchedule cluster P H x,
clusterAggregateDuals cluster H d)` satisfies complementary slackness, both aggregated schedules
are optimal on `clusterAggregateHorizon cluster H`, and the aggregated primal and dual objectives
equal `x.objective P H` (and `d.objective P H`). -/
theorem exact_unlinked_aggregation_of_constant_duals
    {VRE Therm Stor K : Type*} {R M : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cluster : Fin R → Fin M) (hsurj : Function.Surjective cluster)
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    (hH : H.IsWellPosed) {x : DispatchSchedule VRE Therm Stor R K}
    {d : DispatchDuals VRE Therm Stor R K}
    (hx : IsDispatchPrimalFeasible P H x) (hd : IsDispatchDualFeasible P H d)
    (hcs : IsDispatchComplementarySlack P H x d)
    (hsocCap : ∀ s : Stor, (P.storage s).socMin = (P.storage s).socMax)
    (hdconst : IsConstantClusterDuals cluster H d) :
    let aggH := clusterAggregateHorizon cluster H
    let aggX := clusterAggregateSchedule cluster P H x
    let aggD := clusterAggregateDuals cluster H d
    IsDispatchDualFeasible P aggH aggD ∧
    IsDispatchComplementarySlack P aggH aggX aggD ∧
    IsDispatchPrimalOptimal P aggH aggX ∧
    IsDispatchDualOptimal P aggH aggD ∧
    aggX.objective P aggH = x.objective P H ∧
    aggD.objective P aggH = d.objective P H ∧
    (∀ y, IsDispatchPrimalOptimal P aggH y → y.objective P aggH = x.objective P H) := by
  intro aggH aggX aggD
  have haggX := isDispatchPrimalFeasible_clusterAggregateSchedule cluster hsurj P hH hx hsocCap
  have haggD : IsDispatchDualFeasible P aggH aggD := by
    rcases (isDispatchDualNonneg_iff _).mp hd.nonneg with ⟨hnTherm, hnVRE, hnNsp, _, hnCh, hnDis⟩
    rcases (isDispatchStationary_iff _ _ _).mp hd.stationary with
      ⟨hsVRE, hsTherm, hsNsp, hsCh, hsDis, _⟩
    have hsn : ∀ (k : Fin M) (f : Fin R → K), (∀ r, 0 ≤ f r) →
        0 ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin R ↦ cluster r = k), f r :=
      fun k f hf ↦ Finset.sum_nonneg fun r _ ↦ hf r
    rw [isDispatchDualFeasible_iff, isDispatchDualNonneg_iff, isDispatchStationary_iff]
    refine ⟨⟨fun k t ↦ ⟨hsn k _ fun r ↦ (hnTherm r t).1, hsn k _ fun r ↦ (hnTherm r t).2⟩,
      fun k v ↦ ⟨hsn k _ fun r ↦ (hnVRE r v).1, hsn k _ fun r ↦ (hnVRE r v).2⟩,
      fun k ↦ ⟨hsn k _ fun r ↦ (hnNsp r).1, hsn k _ fun r ↦ (hnNsp r).2⟩,
      fun k s ↦ ⟨le_max_left _ _, le_max_left _ _⟩,
      fun k s ↦ ⟨hsn k _ fun r ↦ (hnCh r s).1, hsn k _ fun r ↦ (hnCh r s).2⟩,
      fun k s ↦ ⟨hsn k _ fun r ↦ (hnDis r s).1, hsn k _ fun r ↦ (hnDis r s).2⟩⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro k v
      have hsum := Finset.sum_eq_zero
        (s := Finset.univ.filter (fun r : Fin R ↦ cluster r = k)) fun r _ ↦ hsVRE r v
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
      exact hsum
    · intro k t
      have hsum := Finset.sum_eq_zero
        (s := Finset.univ.filter (fun r : Fin R ↦ cluster r = k)) fun r _ ↦ hsTherm r t
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
      exact hsum
    · intro k
      have hsum := Finset.sum_eq_zero
        (s := Finset.univ.filter (fun r : Fin R ↦ cluster r = k)) fun r _ ↦ hsNsp r
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
      exact hsum
    · intro k s
      have hW := (clusterAggregateHorizon_weight_pos cluster hsurj hH k).ne'
      have hsum := Finset.sum_eq_zero
        (s := Finset.univ.filter (fun r : Fin R ↦ cluster r = k)) fun r _ ↦ hsCh r s
      have hterm : (∑ r ∈ Finset.univ.filter (fun r : Fin R ↦ cluster r = k),
          H.weight r * (P.storage s).effCharge * d.muSoc r s) =
          (clusterAggregateHorizon cluster H).weight k * (P.storage s).effCharge *
            clusterMuSoc cluster H d.muSoc k s := by
        have h1 : (clusterAggregateHorizon cluster H).weight k * (P.storage s).effCharge *
            clusterMuSoc cluster H d.muSoc k s =
            (∑ r ∈ Finset.univ.filter (fun r : Fin R ↦ cluster r = k),
              H.weight r * d.muSoc r s) * (P.storage s).effCharge := by
          simp only [clusterMuSoc]; field_simp [hW]
        rw [h1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
      rw [hterm] at hsum
      simp only [aggD, clusterAggregateDuals, aggH, clusterAggregateHorizon] at hsum ⊢
      exact hsum
    · intro k s
      have hW := (clusterAggregateHorizon_weight_pos cluster hsurj hH k).ne'
      have hsum := Finset.sum_eq_zero
        (s := Finset.univ.filter (fun r : Fin R ↦ cluster r = k)) fun r _ ↦ hsDis r s
      have hterm : (∑ r ∈ Finset.univ.filter (fun r : Fin R ↦ cluster r = k),
          H.weight r * d.muSoc r s / (P.storage s).effDischarge) =
          (clusterAggregateHorizon cluster H).weight k *
            clusterMuSoc cluster H d.muSoc k s / (P.storage s).effDischarge := by
        simp only [clusterMuSoc]; rw [mul_div_cancel₀ _ hW, ← Finset.sum_div]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
      rw [hterm] at hsum
      simp only [aggD, clusterAggregateDuals, aggH, clusterAggregateHorizon] at hsum ⊢
      exact hsum
    · intro k s
      have hnext : nextSocMultiplier aggD k s = if h : k.val + 1 < M then
          -clusterMuSoc cluster H d.muSoc ⟨k.val + 1, h⟩ s else 0 := by
        by_cases hk : k.val + 1 < M
        · rw [nextSocMultiplier_lt _ hk]; simp [hk, aggD, clusterAggregateDuals]
        · rw [nextSocMultiplier_last _ hk]; simp [hk, aggD, clusterAggregateDuals]
      simp only [aggD, clusterAggregateDuals] at hnext ⊢
      rw [hnext]
      set a := clusterMuSoc cluster H d.muSoc k s +
        if h : k.val + 1 < M then -clusterMuSoc cluster H d.muSoc ⟨k.val + 1, h⟩ s else 0
      rcases le_total 0 a with ha | ha
      · rw [max_eq_right ha, max_eq_left (neg_nonpos.mpr ha)]; ring
      · rw [max_eq_left ha, max_eq_right (neg_nonneg.mpr ha)]; ring
  have haggCS : IsDispatchComplementarySlack P aggH aggX aggD := by
    rcases (isDispatchComplementarySlack_iff _ _ _ _).mp hcs with
      ⟨csThLo, csThHi, csVLo, csVHi, csNLo, csNHi, _, _, csCLo, csCHi, csDLo, csDHi⟩
    have hw : ∀ r : Fin R, H.weight r ≠ 0 := fun r ↦ (hH.weight_pos r).ne'
    rw [isDispatchComplementarySlack_iff]
    have hconstMul : ∀ k : Fin M, ∀ c : K,
        (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k), H.weight r * c) /
          (clusterAggregateHorizon cluster H).weight k = c := fun k c ↦ by
      have hW := (clusterAggregateHorizon_weight_pos cluster hsurj hH k).ne'
      simp only [clusterAggregateHorizon] at hW ⊢
      rw [← Finset.sum_mul, mul_div_cancel_left₀ c hW]
    refine ⟨fun k t ↦ cluster_cs_zero cluster hsurj H.weight (fun r ↦ d.lamThermLo r t)
        (fun r ↦ x.genTherm r t) _ hw (fun r₁ r₂ h ↦ (hdconst h).2.1 t |>.1)
        (fun r ↦ csThLo r t) k,
      fun k t ↦ by
        have h := cluster_cs_hi cluster hsurj H.weight (fun r ↦ d.lamThermHi r t)
          (fun _ ↦ P.maxPowerTherm t) (fun r ↦ x.genTherm r t)
          ((clusterAggregateHorizon cluster H).weight k) hw
          (fun r₁ r₂ h ↦ (hdconst h).2.1 t |>.2) (fun r ↦ csThHi r t) k
        simpa [aggD, clusterAggregateDuals, aggX, clusterAggregateSchedule, hconstMul k] using h,
      fun k v ↦ cluster_cs_zero cluster hsurj H.weight (fun r ↦ d.lamVRELo r v)
        (fun r ↦ x.genVRE r v) _ hw (fun r₁ r₂ h ↦ (hdconst h).2.2.1 v |>.1)
        (fun r ↦ csVLo r v) k,
      fun k v ↦ by
        have hcap : (∑ r ∈ Finset.univ.filter (fun r ↦ cluster r = k),
            H.weight r * (P.maxPowerVRE v * H.capFactor r v)) /
            (clusterAggregateHorizon cluster H).weight k =
            P.maxPowerVRE v * (clusterAggregateHorizon cluster H).capFactor k v := by
          simp only [clusterAggregateHorizon]; rw [mul_div_assoc', Finset.mul_sum]
          exact congrArg (· / _) (Finset.sum_congr rfl fun r _ ↦ by ring)
        have h := cluster_cs_hi cluster hsurj H.weight (fun r ↦ d.lamVREHi r v)
          (fun r ↦ P.maxPowerVRE v * H.capFactor r v) (fun r ↦ x.genVRE r v)
          ((clusterAggregateHorizon cluster H).weight k) hw
          (fun r₁ r₂ h ↦ (hdconst h).2.2.1 v |>.2) (fun r ↦ csVHi r v) k
        simpa [aggD, clusterAggregateDuals, aggX, clusterAggregateSchedule, hcap] using h,
      fun k ↦ cluster_cs_zero cluster hsurj H.weight d.lamNspLo x.nsp _ hw
        (fun r₁ r₂ h ↦ (hdconst h).2.2.2.1.1) csNLo k,
      fun k ↦ by
        have h := cluster_cs_hi cluster hsurj H.weight d.lamNspHi H.demand x.nsp
          ((clusterAggregateHorizon cluster H).weight k) hw
          (fun r₁ r₂ h ↦ (hdconst h).2.2.2.1.2) csNHi k
        simpa [aggD, clusterAggregateDuals, aggX, clusterAggregateSchedule, aggH,
          clusterAggregateHorizon] using h,
      fun k s ↦ by simp [aggX, clusterAggregateSchedule],
      fun k s ↦ by simp [aggX, clusterAggregateSchedule, hsocCap s],
      fun k s ↦ cluster_cs_zero cluster hsurj H.weight (fun r ↦ d.lamChargeLo r s)
        (fun r ↦ x.charge r s) _ hw (fun r₁ r₂ h ↦ (hdconst h).2.2.2.2 s |>.1)
        (fun r ↦ csCLo r s) k,
      fun k s ↦ by
        have h := cluster_cs_hi cluster hsurj H.weight (fun r ↦ d.lamChargeHi r s)
          (fun _ ↦ (P.storage s).maxCharge) (fun r ↦ x.charge r s)
          ((clusterAggregateHorizon cluster H).weight k) hw
          (fun r₁ r₂ h ↦ (hdconst h).2.2.2.2 s |>.2.1) (fun r ↦ csCHi r s) k
        simpa [aggD, clusterAggregateDuals, aggX, clusterAggregateSchedule, hconstMul k] using h,
      fun k s ↦ cluster_cs_zero cluster hsurj H.weight (fun r ↦ d.lamDischargeLo r s)
        (fun r ↦ x.discharge r s) _ hw (fun r₁ r₂ h ↦ (hdconst h).2.2.2.2 s |>.2.2.1)
        (fun r ↦ csDLo r s) k,
      fun k s ↦ by
        have h := cluster_cs_hi cluster hsurj H.weight (fun r ↦ d.lamDischargeHi r s)
          (fun _ ↦ (P.storage s).maxDischarge) (fun r ↦ x.discharge r s)
          ((clusterAggregateHorizon cluster H).weight k) hw
          (fun r₁ r₂ h ↦ (hdconst h).2.2.2.2 s |>.2.2.2) (fun r ↦ csDHi r s) k
        simpa [aggD, clusterAggregateDuals, aggX, clusterAggregateSchedule, hconstMul k] using h⟩
  have haggX_opt := isDispatchPrimalOptimal_of_kkt haggX haggD haggCS
  have haggD_opt := isDispatchDualOptimal_of_kkt haggX haggD haggCS
  have hobjX := objective_clusterAggregateSchedule cluster hsurj P hH x
  have hobjD : aggD.objective P aggH = d.objective P H := by
    rw [← (dispatch_objective_eq_iff_complementarySlack haggX haggD).mpr haggCS,
      hobjX, (dispatch_objective_eq_iff_complementarySlack hx hd).mpr hcs]
  refine ⟨haggD, haggCS, haggX_opt, haggD_opt, hobjX, hobjD, fun y hy ↦ ?_⟩
  exact le_antisymm (hy.objective_le haggX) (haggX_opt.objective_le hy.isDispatchPrimalFeasible)
    |>.trans hobjX

end UnlinkedClusterAggregation

end PaperLib.Optimization
