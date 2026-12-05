module

public import PaperLib.Optimization.LinearProgramming.StorageDispatch.Submodel
public import Mathlib.Basic.Real.Basic
import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strong KKT Duality and Multi-Period Witnesses for Storage Co-Scheduling

Unconditional Karush–Kuhn–Tucker (KKT) strong duality for time-coupled multi-period energy storage
co-scheduling linear programs over linearly ordered fields, together with an explicit concrete
three-period (`R = 3`) instance over `ℝ`:

1. **Unconditional strong KKT existence**: variable-splitting and row-stacked inequality LP
   equivalence (`exists_dispatch_kkt_of_isPrimalOptimal`, `isDispatchPrimalOptimal_iff_exists_kkt`),
   showing that every primal optimal schedule `x` admits dual feasible multipliers `d` satisfying
   complementary slackness, dual optimality, and zero duality gap
   `d.objective P H = x.objective P H`.
2. **Concrete three-period (`R = 3`) instance over `ℝ`**: explicit non-degenerate multi-period
   co-scheduling parameters, horizon, and primal–dual schedules
   (`threePeriodStorageDispatchParams`, `threePeriodStorageDispatchHorizon`,
   `threePeriodStorageDispatchPrimal`, `threePeriodStorageDispatchDual`) exhibiting inter-temporal
   solar-to-thermal storage arbitrage, active charging capacity shadow prices, and verified primal
   and dual optimality.

## References

- J. A. Taylor, *Convex Optimization of Power Systems*, CUP, 2015. `10.1017/cbo9781139924672`.
- G. B. Dantzig, *Linear Programming and Extensions*, PUP, 1963. `10.1515/9781400884179`.
- P. H. Zipkin, *Bounds on the Effect of Aggregating Variables in LPs*, Oper. Res. 28 (1980).
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### 1. Unconditional Strong KKT Existence via Inequality LP Duality -/

section StrongKKT

private inductive DispatchVar (VRE Therm Stor : Type*) (R : ℕ)
  | vre : Fin R → VRE → DispatchVar VRE Therm Stor R
  | therm : Fin R → Therm → DispatchVar VRE Therm Stor R
  | nsp : Fin R → DispatchVar VRE Therm Stor R
  | charge : Fin R → Stor → DispatchVar VRE Therm Stor R
  | discharge : Fin R → Stor → DispatchVar VRE Therm Stor R
  | soc : Fin R → Stor → DispatchVar VRE Therm Stor R

private def dispatchVarEquiv (VRE Therm Stor : Type*) (R : ℕ) :
    DispatchVar VRE Therm Stor R ≃
      (Fin R × VRE) ⊕ (Fin R × Therm) ⊕ Fin R ⊕
        (Fin R × Stor) ⊕ (Fin R × Stor) ⊕ (Fin R × Stor) where
  toFun
    | .vre r v => .inl (r, v)
    | .therm r t => .inr (.inl (r, t))
    | .nsp r => .inr (.inr (.inl r))
    | .charge r s => .inr (.inr (.inr (.inl (r, s))))
    | .discharge r s => .inr (.inr (.inr (.inr (.inl (r, s)))))
    | .soc r s => .inr (.inr (.inr (.inr (.inr (r, s)))))
  invFun
    | .inl (r, v) => .vre r v
    | .inr (.inl (r, t)) => .therm r t
    | .inr (.inr (.inl r)) => .nsp r
    | .inr (.inr (.inr (.inl (r, s)))) => .charge r s
    | .inr (.inr (.inr (.inr (.inl (r, s))))) => .discharge r s
    | .inr (.inr (.inr (.inr (.inr (r, s))))) => .soc r s
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private instance instFintypeDispatchVar (VRE Therm Stor : Type*) (R : ℕ)
    [Fintype VRE] [Fintype Therm] [Fintype Stor] :
    Fintype (DispatchVar VRE Therm Stor R) :=
  Fintype.ofEquiv _ (dispatchVarEquiv VRE Therm Stor R).symm

private inductive DispatchRow (VRE Therm Stor : Type*) (R : ℕ)
  | bal : Bool → Fin R → DispatchRow VRE Therm Stor R
  | init : Bool → Fin (if 0 < R then 1 else 0) → Stor → DispatchRow VRE Therm Stor R
  | step : Bool → Fin (R - 1) → Stor → DispatchRow VRE Therm Stor R
  | fin : Bool → Fin (if 0 < R then 1 else 0) → Stor → DispatchRow VRE Therm Stor R
  | thermLo : Fin R → Therm → DispatchRow VRE Therm Stor R
  | thermHi : Fin R → Therm → DispatchRow VRE Therm Stor R
  | vreLo : Fin R → VRE → DispatchRow VRE Therm Stor R
  | vreHi : Fin R → VRE → DispatchRow VRE Therm Stor R
  | nspLo : Fin R → DispatchRow VRE Therm Stor R
  | nspHi : Fin R → DispatchRow VRE Therm Stor R
  | socLo : Fin R → Stor → DispatchRow VRE Therm Stor R
  | socHi : Fin R → Stor → DispatchRow VRE Therm Stor R
  | chargeLo : Fin R → Stor → DispatchRow VRE Therm Stor R
  | chargeHi : Fin R → Stor → DispatchRow VRE Therm Stor R
  | dischargeLo : Fin R → Stor → DispatchRow VRE Therm Stor R
  | dischargeHi : Fin R → Stor → DispatchRow VRE Therm Stor R

private def dispatchRowEquiv (VRE Therm Stor : Type*) (R : ℕ) :
    DispatchRow VRE Therm Stor R ≃
      (Bool × Fin R) ⊕
      (Bool × Fin (if 0 < R then 1 else 0) × Stor) ⊕
      (Bool × Fin (R - 1) × Stor) ⊕
      (Bool × Fin (if 0 < R then 1 else 0) × Stor) ⊕
      (Fin R × Therm) ⊕ (Fin R × Therm) ⊕
      (Fin R × VRE) ⊕ (Fin R × VRE) ⊕
      Fin R ⊕ Fin R ⊕
      (Fin R × Stor) ⊕ (Fin R × Stor) ⊕
      (Fin R × Stor) ⊕ (Fin R × Stor) ⊕
      (Fin R × Stor) ⊕ (Fin R × Stor) where
  toFun
    | .bal b r => .inl (b, r)
    | .init b k s => .inr (.inl (b, k, s))
    | .step b k s => .inr (.inr (.inl (b, k, s)))
    | .fin b k s => .inr (.inr (.inr (.inl (b, k, s))))
    | .thermLo r t => .inr (.inr (.inr (.inr (.inl (r, t)))))
    | .thermHi r t => .inr (.inr (.inr (.inr (.inr (.inl (r, t))))))
    | .vreLo r v => .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, v)))))))
    | .vreHi r v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, v))))))))
    | .nspLo r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r))))))))
    | .nspHi r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r)))))))))
    | .socLo r s =>
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, s)))))))))))
    | .socHi r s =>
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, s))))))))))))
    | .chargeLo r s =>
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (r, s)))))))))))))
    | .chargeHi r s =>
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (r, s))))))))))))))
    | .dischargeLo r s =>
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (r, s)))))))))))))))
    | .dischargeHi r s =>
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inr (r, s)))))))))))))))
  invFun
    | .inl (b, r) => .bal b r
    | .inr (.inl (b, k, s)) => .init b k s
    | .inr (.inr (.inl (b, k, s))) => .step b k s
    | .inr (.inr (.inr (.inl (b, k, s)))) => .fin b k s
    | .inr (.inr (.inr (.inr (.inl (r, t))))) => .thermLo r t
    | .inr (.inr (.inr (.inr (.inr (.inl (r, t)))))) => .thermHi r t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, v))))))) => .vreLo r v
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, v)))))))) => .vreHi r v
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r)))))))) => .nspLo r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r))))))))) => .nspHi r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, s))))))))))) =>
        .socLo r s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, s)))))))))))) =>
        .socHi r s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (r, s))))))))))))) => .chargeLo r s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (r, s)))))))))))))) => .chargeHi r s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (r, s))))))))))))))) => .dischargeLo r s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (r, s))))))))))))))) => .dischargeHi r s
  left_inv r := by cases r <;> rfl
  right_inv r := by
    rcases r with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private instance instFintypeDispatchRow (VRE Therm Stor : Type*) (R : ℕ)
    [Fintype VRE] [Fintype Therm] [Fintype Stor] :
    Fintype (DispatchRow VRE Therm Stor R) :=
  Fintype.ofEquiv _ (dispatchRowEquiv VRE Therm Stor R).symm

private lemma sum_dispatchVar {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [AddCommMonoid K]
    (g : DispatchVar VRE Therm Stor R → K) :
    (∑ v : DispatchVar VRE Therm Stor R, g v) =
      (∑ r : Fin R, ∑ v : VRE, g (.vre r v)) +
      (∑ r : Fin R, ∑ t : Therm, g (.therm r t)) +
      (∑ r : Fin R, g (.nsp r)) +
      (∑ r : Fin R, ∑ s : Stor, g (.charge r s)) +
      (∑ r : Fin R, ∑ s : Stor, g (.discharge r s)) +
      (∑ r : Fin R, ∑ s : Stor, g (.soc r s)) := by
  rw [Fintype.sum_equiv (dispatchVarEquiv VRE Therm Stor R) _
    (fun z ↦ g ((dispatchVarEquiv VRE Therm Stor R).symm z)) (fun v ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, dispatchVarEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

private lemma sum_dispatchRow {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [AddCommMonoid K]
    (f : DispatchRow VRE Therm Stor R → K) :
    (∑ row : DispatchRow VRE Therm Stor R, f row) =
      (∑ b : Bool, ∑ r : Fin R, f (.bal b r)) +
      (∑ b : Bool, ∑ k : Fin (if 0 < R then 1 else 0), ∑ s : Stor, f (.init b k s)) +
      (∑ b : Bool, ∑ k : Fin (R - 1), ∑ s : Stor, f (.step b k s)) +
      (∑ b : Bool, ∑ k : Fin (if 0 < R then 1 else 0), ∑ s : Stor, f (.fin b k s)) +
      (∑ r : Fin R, ∑ t : Therm, f (.thermLo r t)) +
      (∑ r : Fin R, ∑ t : Therm, f (.thermHi r t)) +
      (∑ r : Fin R, ∑ v : VRE, f (.vreLo r v)) +
      (∑ r : Fin R, ∑ v : VRE, f (.vreHi r v)) +
      (∑ r : Fin R, f (.nspLo r)) +
      (∑ r : Fin R, f (.nspHi r)) +
      (∑ r : Fin R, ∑ s : Stor, f (.socLo r s)) +
      (∑ r : Fin R, ∑ s : Stor, f (.socHi r s)) +
      (∑ r : Fin R, ∑ s : Stor, f (.chargeLo r s)) +
      (∑ r : Fin R, ∑ s : Stor, f (.chargeHi r s)) +
      (∑ r : Fin R, ∑ s : Stor, f (.dischargeLo r s)) +
      (∑ r : Fin R, ∑ s : Stor, f (.dischargeHi r s)) := by
  rw [Fintype.sum_equiv (dispatchRowEquiv VRE Therm Stor R) _
    (fun z ↦ f ((dispatchRowEquiv VRE Therm Stor R).symm z)) (fun r ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, dispatchRowEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

private lemma pos_of_fin_pos {R : ℕ} (k : Fin (if 0 < R then 1 else 0)) : 0 < R := by
  by_contra h
  simp only [h, ↓reduceIte] at k
  exact Fin.elim0 k

private def boolSgn {K : Type*} [Ring K] (b : Bool) : K := if b then 1 else -1

@[simp] private lemma boolSgn_true {K : Type*} [Ring K] : (boolSgn true : K) = 1 := rfl

@[simp] private lemma boolSgn_false {K : Type*} [Ring K] : (boolSgn false : K) = -1 := rfl

private lemma boolSgn_le_iff {K : Type*} [Ring K] [PartialOrder K] [IsOrderedRing K]
    {a c : K} : (∀ b : Bool, boolSgn b * c ≤ boolSgn b * a) ↔ a = c := by
  rw [Bool.forall_bool]
  simp only [boolSgn_true, boolSgn_false, one_mul, neg_mul, neg_le_neg_iff, ← le_antisymm_iff]

private def toDispatchVec {VRE Therm Stor K : Type*} {R : ℕ}
    (x : DispatchSchedule VRE Therm Stor R K) : DispatchVar VRE Therm Stor R → K
  | .vre r v => x.genVRE r v
  | .therm r t => x.genTherm r t
  | .nsp r => x.nsp r
  | .charge r s => x.charge r s
  | .discharge r s => x.discharge r s
  | .soc r s => x.soc r s

private def ofDispatchVec {VRE Therm Stor K : Type*} {R : ℕ}
    (z : DispatchVar VRE Therm Stor R → K) : DispatchSchedule VRE Therm Stor R K where
  genVRE r v := z (.vre r v)
  genTherm r t := z (.therm r t)
  nsp r := z (.nsp r)
  charge r s := z (.charge r s)
  discharge r s := z (.discharge r s)
  soc r s := z (.soc r s)

private def dispatchCost {VRE Therm Stor K : Type*} {R : ℕ} [Zero K] [Mul K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K) :
    DispatchVar VRE Therm Stor R → K
  | .vre r v => H.weight r * P.genCostVRE v
  | .therm r t => H.weight r * P.genCostTherm t
  | .nsp r => H.weight r * P.nspCost
  | .charge _ _ => 0
  | .discharge r s => H.weight r * (P.storage s).disCost
  | .soc _ _ => 0

private lemma dispatchCost_dotProduct {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [CommSemiring K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) :
    dispatchCost P H ⬝ᵥ toDispatchVec x = x.objective P H := by
  simp only [dotProduct, sum_dispatchVar, dispatchCost, toDispatchVec, zero_mul,
    Finset.sum_const_zero, add_zero, DispatchSchedule.objective_eq, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, ← mul_assoc]
  ring

private def dispatchMatrix
    {VRE Therm Stor K : Type*} {R : ℕ}
    [DecidableEq VRE] [DecidableEq Therm] [DecidableEq Stor] [Field K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K) :
    Matrix (DispatchRow VRE Therm Stor R) (DispatchVar VRE Therm Stor R) K
  | .bal b r, .vre r' _ => if r' = r then boolSgn b else 0
  | .bal b r, .therm r' _ => if r' = r then boolSgn b else 0
  | .bal b r, .nsp r' => if r' = r then boolSgn b else 0
  | .bal b r, .charge r' _ => if r' = r then -boolSgn b else 0
  | .bal b r, .discharge r' _ => if r' = r then boolSgn b else 0
  | .bal _ _, .soc _ _ => 0
  | .init b k s, .charge r' s' =>
      let r₀ : Fin R := ⟨0, pos_of_fin_pos k⟩
      if r' = r₀ ∧ s' = s then boolSgn b * (H.weight r₀ * (P.storage s).effCharge) else 0
  | .init b k s, .discharge r' s' =>
      let r₀ : Fin R := ⟨0, pos_of_fin_pos k⟩
      if r' = r₀ ∧ s' = s then boolSgn b * (-H.weight r₀ / (P.storage s).effDischarge) else 0
  | .init b k s, .soc r' s' =>
      let r₀ : Fin R := ⟨0, pos_of_fin_pos k⟩
      if r' = r₀ ∧ s' = s then -boolSgn b else 0
  | .init _ _ _, _ => 0
  | .step b k s, .charge r' s' =>
      let r₁ : Fin R := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
      if r' = r₁ ∧ s' = s then boolSgn b * (H.weight r₁ * (P.storage s).effCharge) else 0
  | .step b k s, .discharge r' s' =>
      let r₁ : Fin R := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
      if r' = r₁ ∧ s' = s then boolSgn b * (-H.weight r₁ / (P.storage s).effDischarge) else 0
  | .step b k s, .soc r' s' =>
      let hk : k.val + 1 < R := Nat.add_lt_of_lt_sub k.isLt
      let r₀ : Fin R := ⟨k.val, Nat.lt_of_succ_lt hk⟩
      let r₁ : Fin R := ⟨k.val + 1, hk⟩
      if s' = s then (if r' = r₀ then boolSgn b else if r' = r₁ then -boolSgn b else 0) else 0
  | .step _ _ _, _ => 0
  | .fin b k s, .soc r' s' =>
      let rL : Fin R := ⟨R - 1, Nat.sub_lt (pos_of_fin_pos k) Nat.zero_lt_one⟩
      if r' = rL ∧ s' = s then -boolSgn b else 0
  | .fin _ _ _, _ => 0
  | .thermLo r t, .therm r' t' => if r' = r ∧ t' = t then 1 else 0
  | .thermLo _ _, _ => 0
  | .thermHi r t, .therm r' t' => if r' = r ∧ t' = t then -1 else 0
  | .thermHi _ _, _ => 0
  | .vreLo r v, .vre r' v' => if r' = r ∧ v' = v then 1 else 0
  | .vreLo _ _, _ => 0
  | .vreHi r v, .vre r' v' => if r' = r ∧ v' = v then -1 else 0
  | .vreHi _ _, _ => 0
  | .nspLo r, .nsp r' => if r' = r then 1 else 0
  | .nspLo _, _ => 0
  | .nspHi r, .nsp r' => if r' = r then -1 else 0
  | .nspHi _, _ => 0
  | .socLo r s, .soc r' s' => if r' = r ∧ s' = s then 1 else 0
  | .socLo _ _, _ => 0
  | .socHi r s, .soc r' s' => if r' = r ∧ s' = s then -1 else 0
  | .socHi _ _, _ => 0
  | .chargeLo r s, .charge r' s' => if r' = r ∧ s' = s then 1 else 0
  | .chargeLo _ _, _ => 0
  | .chargeHi r s, .charge r' s' => if r' = r ∧ s' = s then -1 else 0
  | .chargeHi _ _, _ => 0
  | .dischargeLo r s, .discharge r' s' => if r' = r ∧ s' = s then 1 else 0
  | .dischargeLo _ _, _ => 0
  | .dischargeHi r s, .discharge r' s' => if r' = r ∧ s' = s then -1 else 0
  | .dischargeHi _ _, _ => 0

private def dispatchRhs {VRE Therm Stor K : Type*} {R : ℕ} [Ring K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K) :
    DispatchRow VRE Therm Stor R → K
  | .bal b r => boolSgn b * H.demand r
  | .init b _ s => boolSgn b * (-(P.storage s).socMin)
  | .step _ _ _ => 0
  | .fin b _ s => boolSgn b * (-(P.storage s).socMin)
  | .thermLo _ _ => 0
  | .thermHi _ t => -P.maxPowerTherm t
  | .vreLo _ _ => 0
  | .vreHi r v => -(P.maxPowerVRE v * H.capFactor r v)
  | .nspLo _ => 0
  | .nspHi r => -H.demand r
  | .socLo _ s => (P.storage s).socMin
  | .socHi _ s => -(P.storage s).socMax
  | .chargeLo _ _ => 0
  | .chargeHi _ s => -(P.storage s).maxCharge
  | .dischargeLo _ _ => 0
  | .dischargeHi _ s => -(P.storage s).maxDischarge

private lemma sum_ite_eq_left_apply {α K : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid K] (a : α) (f : α → K) :
    (∑ x : α, if x = a then f x else 0) = f a := by simp

private lemma sum_ite_eq_right_apply {α K : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid K] (a : α) (f : α → K) :
    (∑ x : α, if a = x then f x else 0) = f a := by simp

@[simp] private lemma sum2_ite_and_eq_left {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid K]
    (a : α) (b : β) (f : α → β → K) :
    (∑ x : α, ∑ y : β, if x = a ∧ y = b then f x y else 0) = f a b := by
  simp [ite_and]

@[simp] private lemma sum2_ite_and_eq_right {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid K]
    (a : α) (b : β) (f : α → β → K) :
    (∑ x : α, ∑ y : β, if a = x ∧ b = y then f x y else 0) = f a b := by
  simp [ite_and]

private lemma sum2_ite_fst_eq_left {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [AddCommMonoid K] (a : α) (f : α → β → K) :
    (∑ x : α, ∑ y : β, if x = a then f x y else 0) = ∑ y : β, f a y := by
  simp

private lemma sum2_ite_snd_eq_left {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [AddCommMonoid K] (b : β) (f : α → β → K) :
    (∑ x : α, ∑ y : β, if y = b then f x y else 0) = ∑ x : α, f x b := by
  simp

private lemma sum2_ite_snd_eq_right {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [AddCommMonoid K] (b : β) (f : α → β → K) :
    (∑ x : α, ∑ y : β, if b = y then f x y else 0) = ∑ x : α, f x b := by
  simp

private lemma sum_ite_two_eq {α K : Type*} [Fintype α] [DecidableEq α] [AddCommGroup K]
    {a b : α} (hne : b ≠ a) (f g : α → K) :
    (∑ x : α, if x = a then f x else if x = b then g x else 0) = f a + g b := by
  have h : ∀ x : α, (if x = a then f x else if x = b then g x else 0) =
      (if x = a then f x else 0) + (if x = b then g x else 0) := fun x ↦ by
    by_cases h1 : x = a <;> by_cases h2 : x = b
    · exact absurd (h2.symm.trans h1) hne
    · simp only [ite_eq_left h1, ite_eq_right h2, add_zero]
    · simp only [ite_eq_right h1, ite_eq_left h2, zero_add]
    · simp only [ite_eq_right h1, ite_eq_right h2, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma isUnrestrictedIneqPrimalFeasible_dispatch_iff
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [DecidableEq VRE] [DecidableEq Therm] [DecidableEq Stor]
    [Field K] [PartialOrder K] [IsOrderedRing K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (x : DispatchSchedule VRE Therm Stor R K) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (dispatchMatrix P H) (dispatchRhs P H) (toDispatchVec x) ↔
      IsDispatchPrimalFeasible P H x := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isDispatchPrimalFeasible_iff,
    isThermWithinBounds_iff, isVREWithinBounds_iff, isNspWithinBounds_iff,
    isSocWithinBounds_iff, isChargeWithinBounds_iff, isDischargeWithinBounds_iff]
  have hbal : (∀ b r, dispatchRhs P H (.bal b r) ≤
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.bal b r)) ↔ IsPowerBalanced P H x := by
    rw [forall_comm, isPowerBalanced_iff]
    refine forall_congr' fun r ↦ ?_
    have hmv : ∀ b, ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.bal b r) =
        boolSgn b * ((∑ v : VRE, x.genVRE r v) + (∑ t : Therm, x.genTherm r t) +
          (∑ s : Stor, (x.discharge r s - x.charge r s)) + x.nsp r) := fun b ↦ by
      simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
        ite_mul, zero_mul, sum2_ite_fst_eq_left, sum_ite_eq_left_apply,
        Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    simp_rw [hmv, dispatchRhs]
    exact boolSgn_le_iff
  have hinit : (∀ b k s, dispatchRhs P H (.init b k s) ≤
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.init b k s)) ↔ IsSocInitialized P H x := by
    rw [isSocInitialized_iff]
    refine ⟨fun h hR s ↦ ?_, fun h b k s ↦ ?_⟩
    · let k : Fin (if 0 < R then 1 else 0) := ⟨0, by simp [hR]⟩
      have hk := fun b ↦ h b k s
      have hmv : ∀ b, ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.init b k s) =
          boolSgn b * (-x.soc ⟨0, hR⟩ s + H.weight ⟨0, hR⟩ *
            ((P.storage s).effCharge * x.charge ⟨0, hR⟩ s -
              x.discharge ⟨0, hR⟩ s / (P.storage s).effDischarge)) := fun b ↦ by
        simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
          ite_mul, zero_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero, zero_add]
        ring
      simp_rw [hmv, dispatchRhs] at hk
      linear_combination -(boolSgn_le_iff.mp hk)
    · have hR := pos_of_fin_pos k
      have hmv : ∀ b', ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.init b' k s) =
          boolSgn b' * (-x.soc ⟨0, hR⟩ s + H.weight ⟨0, hR⟩ *
            ((P.storage s).effCharge * x.charge ⟨0, hR⟩ s -
              x.discharge ⟨0, hR⟩ s / (P.storage s).effDischarge)) := fun b' ↦ by
        simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
          ite_mul, zero_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero, zero_add]
        ring
      rw [hmv, dispatchRhs]
      have hs := h hR s
      have heq : -x.soc ⟨0, hR⟩ s + H.weight ⟨0, hR⟩ *
          ((P.storage s).effCharge * x.charge ⟨0, hR⟩ s -
            x.discharge ⟨0, hR⟩ s / (P.storage s).effDischarge) = -(P.storage s).socMin := by
        linear_combination -hs
      exact (boolSgn_le_iff.mpr heq) b
  have hstep : (∀ b k s, dispatchRhs P H (.step b k s) ≤
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.step b k s)) ↔ IsSocStepConsistent P H x := by
    rw [isSocStepConsistent_iff]
    have hmv : ∀ b (k : Fin (R - 1)) (s : Stor),
        ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.step b k s) =
          boolSgn b * (x.soc ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ s -
            x.soc ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ s +
              H.weight ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ *
                ((P.storage s).effCharge * x.charge ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ s -
                  x.discharge ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ s /
                    (P.storage s).effDischarge)) := fun b k s ↦ by
      have hne : (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin R) ≠
          ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ := by
        intro heq; exact Nat.succ_ne_self k.val (Fin.ext_iff.mp heq)
      simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
        ite_mul, zero_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero, zero_add]
      have hsoc : (∑ x_1 : Fin R, ∑ x_2 : Stor,
          if x_2 = s then
            if x_1 = ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ then
              boolSgn b * x.soc x_1 x_2
            else if x_1 = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ then
              -boolSgn b * x.soc x_1 x_2
            else 0
          else 0) =
          boolSgn b * x.soc ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ s -
            boolSgn b * x.soc ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ s := by
        rw [sum2_ite_snd_eq_left, sum_ite_two_eq hne]
        ring
      rw [hsoc]; ring
    refine ⟨fun h k hk s ↦ ?_, fun h b k s ↦ ?_⟩
    · have hlt : k < R - 1 := Nat.lt_sub_of_add_lt hk
      have hle : ∀ b, boolSgn b * 0 ≤ boolSgn b * (x.soc ⟨k, Nat.lt_of_succ_lt hk⟩ s -
          x.soc ⟨k + 1, hk⟩ s + H.weight ⟨k + 1, hk⟩ * ((P.storage s).effCharge *
            x.charge ⟨k + 1, hk⟩ s - x.discharge ⟨k + 1, hk⟩ s /
              (P.storage s).effDischarge)) := fun b ↦ by
        have hb := h b ⟨k, hlt⟩ s
        rw [hmv, dispatchRhs, ← mul_zero (boolSgn b)] at hb
        exact hb
      linear_combination -(boolSgn_le_iff.mp hle)
    · rw [hmv, dispatchRhs]
      have hs := h k.val (Nat.add_lt_of_lt_sub k.isLt) s
      have heq : x.soc ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ s -
          x.soc ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ s +
            H.weight ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ *
              ((P.storage s).effCharge * x.charge ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ s -
                x.discharge ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ s /
                  (P.storage s).effDischarge) = 0 := by linear_combination -hs
      simpa using (boolSgn_le_iff.mpr heq) b
  have hfin : (∀ b k s, dispatchRhs P H (.fin b k s) ≤
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.fin b k s)) ↔ IsSocTerminal P x := by
    rw [isSocTerminal_iff]
    have hmv : ∀ b (k : Fin (if 0 < R then 1 else 0)) (s : Stor),
        ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.fin b k s) =
          boolSgn b * (-x.soc ⟨R - 1, Nat.sub_lt (pos_of_fin_pos k) Nat.zero_lt_one⟩ s) :=
      fun b k s ↦ by
        simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
          ite_mul, zero_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero, zero_add]
        ring
    refine ⟨fun h hR s ↦ ?_, fun h b k s ↦ ?_⟩
    · let k : Fin (if 0 < R then 1 else 0) := ⟨0, by simp [hR]⟩
      have hk := fun b ↦ h b k s
      simp_rw [hmv, dispatchRhs] at hk
      linear_combination -(boolSgn_le_iff.mp hk)
    · rw [hmv, dispatchRhs]
      exact (boolSgn_le_iff.mpr (by rw [h (pos_of_fin_pos k) s])) b
  have hthermLo : ∀ r t,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.thermLo r t) = x.genTherm r t := fun r t ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero, zero_add]
  have hthermHi : ∀ r t,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.thermHi r t) = -x.genTherm r t := fun r t ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, neg_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero,
      zero_add]
  have hvreLo : ∀ r v,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.vreLo r v) = x.genVRE r v := fun r v ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero]
  have hvreHi : ∀ r v,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.vreHi r v) = -x.genVRE r v := fun r v ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, neg_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero]
  have hnspLo : ∀ r,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.nspLo r) = x.nsp r := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, one_mul, sum_ite_eq_left_apply, Finset.sum_const_zero, add_zero,
      zero_add]
  have hnspHi : ∀ r,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.nspHi r) = -x.nsp r := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, neg_mul, one_mul, sum_ite_eq_left_apply, Finset.sum_const_zero, add_zero,
      zero_add]
  have hsocLo : ∀ r s,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.socLo r s) = x.soc r s := fun r s ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, zero_add]
  have hsocHi : ∀ r s,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.socHi r s) = -x.soc r s := fun r s ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, neg_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, zero_add]
  have hchargeLo : ∀ r s,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.chargeLo r s) = x.charge r s := fun r s ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero, zero_add]
  have hchargeHi : ∀ r s,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.chargeHi r s) = -x.charge r s := fun r s ↦ by
    simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
      ite_mul, zero_mul, neg_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero,
      zero_add]
  have hdischargeLo : ∀ r s,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.dischargeLo r s) = x.discharge r s :=
    fun r s ↦ by
      simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
        ite_mul, zero_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero,
        zero_add]
  have hdischargeHi : ∀ r s,
      ((dispatchMatrix P H) *ᵥ toDispatchVec x) (.dischargeHi r s) = -x.discharge r s :=
    fun r s ↦ by
      simp only [Matrix.mulVec, dotProduct, sum_dispatchVar, dispatchMatrix, toDispatchVec,
        ite_mul, zero_mul, neg_mul, one_mul, sum2_ite_and_eq_left, Finset.sum_const_zero, add_zero,
        zero_add]
  constructor
  · intro h
    have h' : ∀ row, dispatchRhs P H row ≤ ((dispatchMatrix P H) *ᵥ toDispatchVec x) row := h
    refine ⟨hbal.mp fun b r ↦ h' (.bal b r),
      fun r t ↦ ⟨by simpa [hthermLo, dispatchRhs] using h' (.thermLo r t),
        by simpa [hthermHi, dispatchRhs] using h' (.thermHi r t)⟩,
      fun r v ↦ ⟨by simpa [hvreLo, dispatchRhs] using h' (.vreLo r v),
        by simpa [hvreHi, dispatchRhs] using h' (.vreHi r v)⟩,
      fun r ↦ ⟨by simpa [hnspLo, dispatchRhs] using h' (.nspLo r),
        by simpa [hnspHi, dispatchRhs] using h' (.nspHi r)⟩,
      hinit.mp fun b k s ↦ h' (.init b k s),
      hstep.mp fun b k s ↦ h' (.step b k s),
      hfin.mp fun b k s ↦ h' (.fin b k s),
      fun r s ↦ ⟨by simpa [hsocLo, dispatchRhs] using h' (.socLo r s),
        by simpa [hsocHi, dispatchRhs] using h' (.socHi r s)⟩,
      fun r s ↦ ⟨by simpa [hchargeLo, dispatchRhs] using h' (.chargeLo r s),
        by simpa [hchargeHi, dispatchRhs] using h' (.chargeHi r s)⟩,
      fun r s ↦ ⟨by simpa [hdischargeLo, dispatchRhs] using h' (.dischargeLo r s),
        by simpa [hdischargeHi, dispatchRhs] using h' (.dischargeHi r s)⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ row
    cases row with
    | bal b r => exact (hbal.mpr h1) b r
    | init b k s => exact (hinit.mpr h5) b k s
    | step b k s => exact (hstep.mpr h6) b k s
    | fin b k s => exact (hfin.mpr h7) b k s
    | thermLo r t => simpa [hthermLo, dispatchRhs] using (h2 r t).1
    | thermHi r t => simpa [hthermHi, dispatchRhs] using (h2 r t).2
    | vreLo r v => simpa [hvreLo, dispatchRhs] using (h3 r v).1
    | vreHi r v => simpa [hvreHi, dispatchRhs] using (h3 r v).2
    | nspLo r => simpa [hnspLo, dispatchRhs] using (h4 r).1
    | nspHi r => simpa [hnspHi, dispatchRhs] using (h4 r).2
    | socLo r s => simpa [hsocLo, dispatchRhs] using (h8 r s).1
    | socHi r s => simpa [hsocHi, dispatchRhs] using (h8 r s).2
    | chargeLo r s => simpa [hchargeLo, dispatchRhs] using (h9 r s).1
    | chargeHi r s => simpa [hchargeHi, dispatchRhs] using (h9 r s).2
    | dischargeLo r s => simpa [hdischargeLo, dispatchRhs] using (h10 r s).1
    | dischargeHi r s => simpa [hdischargeHi, dispatchRhs] using (h10 r s).2

private def toDispatchDuals {VRE Therm Stor K : Type*} {R : ℕ} [Zero K] [Sub K]
    (y : DispatchRow VRE Therm Stor R → K) : DispatchDuals VRE Therm Stor R K where
  muBal r := y (.bal true r) - y (.bal false r)
  lamThermLo r t := y (.thermLo r t)
  lamThermHi r t := y (.thermHi r t)
  lamVRELo r v := y (.vreLo r v)
  lamVREHi r v := y (.vreHi r v)
  lamNspLo r := y (.nspLo r)
  lamNspHi r := y (.nspHi r)
  muSoc r s :=
    if hr : r.val = 0 then
      let k : Fin (if 0 < R then 1 else 0) := ⟨0, by simp [Nat.zero_lt_of_lt r.isLt]⟩
      y (.init true k s) - y (.init false k s)
    else
      let k : Fin (R - 1) := ⟨r.val - 1, Nat.pred_lt_pred hr r.isLt⟩
      y (.step true k s) - y (.step false k s)
  muFin s :=
    if hR : 0 < R then
      let k : Fin (if 0 < R then 1 else 0) := ⟨0, by simp [hR]⟩
      y (.fin true k s) - y (.fin false k s)
    else 0
  lamSocLo r s := y (.socLo r s)
  lamSocHi r s := y (.socHi r s)
  lamChargeLo r s := y (.chargeLo r s)
  lamChargeHi r s := y (.chargeHi r s)
  lamDischargeLo r s := y (.dischargeLo r s)
  lamDischargeHi r s := y (.dischargeHi r s)

private lemma sum_fin_pos {K : Type*} [AddCommMonoid K] {R : ℕ} (hR : 0 < R)
    (f : Fin (if 0 < R then 1 else 0) → K) :
    (∑ k, f k) = f ⟨0, by simp [hR]⟩ :=
  Fintype.sum_eq_single (⟨0, by simp [hR]⟩ : Fin (if 0 < R then 1 else 0)) fun k hne ↦ by
    rcases k with ⟨k, hk⟩
    simp only [ite_eq_left hR, Nat.lt_one_iff] at hk
    exact absurd (Fin.ext hk) hne

private lemma sum_fin_neg {K : Type*} [AddCommMonoid K] {R : ℕ} (hR : ¬ 0 < R)
    (f : Fin (if 0 < R then 1 else 0) → K) : (∑ k, f k) = 0 :=
  Fintype.sum_eq_zero f fun ⟨k, hk⟩ ↦ by simp [hR] at hk

@[simp] private lemma sum_init_eq {Stor K : Type*} {R : ℕ} [Fintype Stor] [DecidableEq Stor]
    [AddCommMonoid K] (r₀ : Fin R) (s₀ : Stor)
    (g : Fin (if 0 < R then 1 else 0) → Stor → K) :
    (∑ k : Fin (if 0 < R then 1 else 0), ∑ s : Stor,
      if r₀ = ⟨0, pos_of_fin_pos k⟩ ∧ s₀ = s then g k s else 0) =
      if r₀.val = 0 then g ⟨0, by simp [Nat.zero_lt_of_lt r₀.isLt]⟩ s₀ else 0 := by
  have h0R : 0 < R := Nat.zero_lt_of_lt r₀.isLt
  rw [sum_fin_pos h0R]
  by_cases hr : r₀.val = 0
  · have hr0 : r₀ = ⟨0, h0R⟩ := Fin.ext hr
    simp only [hr, ↓reduceIte]; rw [hr0]; simp
  · have hr0 : r₀ ≠ ⟨0, h0R⟩ := fun h ↦ hr (Fin.ext_iff.mp h)
    simp [hr, hr0]

@[simp] private lemma sum_fin_eq {Stor K : Type*} {R : ℕ} [Fintype Stor] [DecidableEq Stor]
    [AddCommMonoid K] (r₀ : Fin R) (s₀ : Stor)
    (g : Fin (if 0 < R then 1 else 0) → Stor → K) :
    (∑ k : Fin (if 0 < R then 1 else 0), ∑ s : Stor,
      if r₀ = ⟨R - 1, Nat.sub_lt (pos_of_fin_pos k) Nat.zero_lt_one⟩ ∧ s₀ = s then g k s
      else 0) =
      if ¬ r₀.val + 1 < R then g ⟨0, by simp [Nat.zero_lt_of_lt r₀.isLt]⟩ s₀ else 0 := by
  have h0R : 0 < R := Nat.zero_lt_of_lt r₀.isLt
  have hrLt := r₀.isLt
  rw [sum_fin_pos h0R]
  by_cases hr : ¬ r₀.val + 1 < R
  · have hrL : r₀ = ⟨R - 1, Nat.sub_lt h0R Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    simp only [hr]; rw [hrL]; simp
  · have hrL : r₀ ≠ ⟨R - 1, Nat.sub_lt h0R Nat.zero_lt_one⟩ := fun h ↦
      hr (by have h1 : r₀.val = R - 1 := Fin.ext_iff.mp h; omega)
    simp [hr, hrL]

@[simp] private lemma sum_step_succ_eq {Stor K : Type*} {R : ℕ} [Fintype Stor] [DecidableEq Stor]
    [AddCommMonoid K] (r₀ : Fin R) (s₀ : Stor) (g : Fin (R - 1) → Stor → K) :
    (∑ k : Fin (R - 1), ∑ s : Stor,
      if r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ ∧ s₀ = s then g k s else 0) =
      if hr : r₀.val = 0 then 0 else g ⟨r₀.val - 1, Nat.pred_lt_pred hr r₀.isLt⟩ s₀ := by
  have hinner : (∑ k : Fin (R - 1), ∑ s : Stor,
      if r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ ∧ s₀ = s then g k s else 0) =
      ∑ k : Fin (R - 1),
        if r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ then g k s₀ else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ <;> simp [hk]
  rw [hinner]
  have _hrLt := r₀.isLt
  by_cases hr : r₀.val = 0
  · simp only [hr, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have _hkLt := Nat.add_lt_of_lt_sub k.isLt
      split_ifs with h
      · have h1 : r₀.val = k.val + 1 := Fin.ext_iff.mp h; omega
      · simp
  · simp only [hr, ↓reduceDIte]
    let k₀ : Fin (R - 1) := ⟨r₀.val - 1, Nat.pred_lt_pred hr r₀.isLt⟩
    have hiff : ∀ k : Fin (R - 1),
        (r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) ↔ k = k₀ := fun k ↦ by
      have hkLt := Nat.add_lt_of_lt_sub k.isLt
      simp only [Fin.ext_iff, k₀]; omega
    simp_rw [hiff]
    simp [k₀]

@[simp] private lemma sum_step_soc_eq {K : Type*} {R : ℕ} [AddCommMonoid K]
    (r₀ : Fin R) (f g : Fin (R - 1) → K) :
    (∑ k : Fin (R - 1),
      if r₀ = ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ then f k
      else if r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ then g k else 0) =
      (if hr : r₀.val + 1 < R then f ⟨r₀.val, Nat.lt_sub_of_add_lt hr⟩ else 0) +
      (if hr : r₀.val = 0 then 0 else g ⟨r₀.val - 1, Nat.pred_lt_pred hr r₀.isLt⟩) := by
  have hsplit : ∀ k : Fin (R - 1),
      (if r₀ = ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ then f k
       else if r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ then g k else 0) =
      (if r₀ = ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ then f k else 0) +
      (if r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ then g k else 0) := by
    intro k
    have hne : (⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ : Fin R) ≠
        ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := fun h ↦
      Nat.ne_of_lt (Nat.lt_succ_self k.val) (Fin.ext_iff.mp h)
    by_cases h1 : r₀ = ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ <;>
      by_cases h2 : r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
    · exact absurd (h1.symm.trans h2) hne
    · simp only [ite_eq_left h1, ite_eq_right h2, add_zero]
    · simp only [ite_eq_right h1, ite_eq_left h2, zero_add]
    · simp only [ite_eq_right h1, ite_eq_right h2, add_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]
  have hrLt := r₀.isLt
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases hr : r₀.val + 1 < R
    · simp only [hr, ↓reduceDIte]
      let k₀ : Fin (R - 1) := ⟨r₀.val, Nat.lt_sub_of_add_lt hr⟩
      have hiff : ∀ k : Fin (R - 1),
          (r₀ = ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ↔ k = k₀ := fun k ↦
        ⟨fun h ↦ Fin.ext (Fin.ext_iff.mp h).symm, fun h ↦ h ▸ Fin.ext rfl⟩
      simp_rw [hiff]
      simp [k₀]
    · simp only [hr, ↓reduceDIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hkLt := Nat.add_lt_of_lt_sub k.isLt
        split_ifs with h
        · have h1 : r₀.val = k.val := Fin.ext_iff.mp h; omega
        · rfl
  · by_cases hr : r₀.val = 0
    · simp only [hr, ↓reduceDIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have _hkLt := Nat.add_lt_of_lt_sub k.isLt
        split_ifs with h
        · have h1 : r₀.val = k.val + 1 := Fin.ext_iff.mp h; omega
        · rfl
    · simp only [hr, ↓reduceDIte]
      let k₀ : Fin (R - 1) := ⟨r₀.val - 1, Nat.pred_lt_pred hr r₀.isLt⟩
      have hiff : ∀ k : Fin (R - 1),
          (r₀ = ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) ↔ k = k₀ := fun k ↦ by
        have hkLt := Nat.add_lt_of_lt_sub k.isLt
        simp only [Fin.ext_iff, k₀]; omega
      simp_rw [hiff]
      simp [k₀]

private lemma transpose_mulVec_charge {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [DecidableEq VRE] [DecidableEq Therm] [DecidableEq Stor] [Field K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (y : DispatchRow VRE Therm Stor R → K) (r : Fin R) (s : Stor) :
    ((dispatchMatrix P H)ᵀ *ᵥ y) (.charge r s) =
      y (.bal false r) - y (.bal true r) +
      (if r.val = 0 then
        H.weight r * (P.storage s).effCharge *
          (y (.init true ⟨0, by simp [Nat.zero_lt_of_lt r.isLt]⟩ s) -
           y (.init false ⟨0, by simp [Nat.zero_lt_of_lt r.isLt]⟩ s))
       else 0) +
      (if hr : r.val = 0 then 0 else
        H.weight r * (P.storage s).effCharge *
          (y (.step true ⟨r.val - 1, Nat.pred_lt_pred hr r.isLt⟩ s) -
           y (.step false ⟨r.val - 1, Nat.pred_lt_pred hr r.isLt⟩ s))) +
      y (.chargeLo r s) - y (.chargeHi r s) := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_dispatchRow,
    dispatchMatrix, ite_mul, zero_mul, one_mul, neg_mul,
    sum_ite_eq_right_apply, sum2_ite_and_eq_right,
    sum_init_eq, sum_step_succ_eq, Finset.sum_const_zero, add_zero,
    Fintype.sum_bool, boolSgn_true, boolSgn_false]
  by_cases hr : r.val = 0
  · simp only [dite_eq_left hr, ite_eq_left hr]
    have hr0 : (⟨0, Nat.zero_lt_of_lt r.isLt⟩ : Fin R) = r := Fin.ext hr.symm
    rw [hr0]; ring
  · simp only [dite_eq_right hr, ite_eq_right hr]
    have hr1 : (⟨r.val - 1 + 1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr) ▸ r.isLt⟩ :
        Fin R) = r := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hr))
    rw [hr1]; ring

private lemma transpose_mulVec_discharge {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [DecidableEq VRE] [DecidableEq Therm] [DecidableEq Stor] [Field K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (y : DispatchRow VRE Therm Stor R → K) (r : Fin R) (s : Stor) :
    ((dispatchMatrix P H)ᵀ *ᵥ y) (.discharge r s) =
      y (.bal true r) - y (.bal false r) -
      (if r.val = 0 then
        H.weight r *
          (y (.init true ⟨0, by simp [Nat.zero_lt_of_lt r.isLt]⟩ s) -
           y (.init false ⟨0, by simp [Nat.zero_lt_of_lt r.isLt]⟩ s)) / (P.storage s).effDischarge
       else 0) -
      (if hr : r.val = 0 then 0 else
        H.weight r *
          (y (.step true ⟨r.val - 1, Nat.pred_lt_pred hr r.isLt⟩ s) -
           y (.step false ⟨r.val - 1, Nat.pred_lt_pred hr r.isLt⟩ s)) /
          (P.storage s).effDischarge) +
      y (.dischargeLo r s) - y (.dischargeHi r s) := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_dispatchRow,
    dispatchMatrix, ite_mul, zero_mul, one_mul, neg_mul,
    sum_ite_eq_right_apply, sum2_ite_and_eq_right,
    sum_init_eq, sum_step_succ_eq, Finset.sum_const_zero, add_zero,
    Fintype.sum_bool, boolSgn_true, boolSgn_false]
  by_cases hr : r.val = 0
  · simp only [dite_eq_left hr, ite_eq_left hr]
    have hr0 : (⟨0, Nat.zero_lt_of_lt r.isLt⟩ : Fin R) = r := Fin.ext hr.symm
    rw [hr0]; ring
  · simp only [dite_eq_right hr, ite_eq_right hr]
    have hr1 : (⟨r.val - 1 + 1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr) ▸ r.isLt⟩ :
        Fin R) = r := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hr))
    rw [hr1]; ring

private lemma isDispatchDualFeasible_toDispatchDuals
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [DecidableEq VRE] [DecidableEq Therm] [DecidableEq Stor]
    [Field K] [PartialOrder K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {y : DispatchRow VRE Therm Stor R → K}
    (hy : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (dispatchMatrix P H) (dispatchCost P H) y) :
    IsDispatchDualFeasible P H (toDispatchDuals y) := by
  rw [isDispatchDualFeasible_iff, isDispatchDualNonneg_iff, isDispatchStationary_iff]
  refine ⟨⟨fun r t ↦ ⟨hy.nonneg (.thermLo r t), hy.nonneg (.thermHi r t)⟩,
    fun r v ↦ ⟨hy.nonneg (.vreLo r v), hy.nonneg (.vreHi r v)⟩,
    fun r ↦ ⟨hy.nonneg (.nspLo r), hy.nonneg (.nspHi r)⟩,
    fun r s ↦ ⟨hy.nonneg (.socLo r s), hy.nonneg (.socHi r s)⟩,
    fun r s ↦ ⟨hy.nonneg (.chargeLo r s), hy.nonneg (.chargeHi r s)⟩,
    fun r s ↦ ⟨hy.nonneg (.dischargeLo r s), hy.nonneg (.dischargeHi r s)⟩⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r v
    have hcol := congrFun hy.transpose_mulVec_eq (.vre r v)
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_dispatchRow,
      dispatchMatrix, dispatchCost, ite_mul, zero_mul, one_mul, neg_mul,
      sum_ite_eq_right_apply, sum2_ite_and_eq_right, Finset.sum_const_zero, add_zero,
      Fintype.sum_bool, boolSgn_true, boolSgn_false] at hcol
    simp only [toDispatchDuals]
    linear_combination -hcol
  · intro r t
    have hcol := congrFun hy.transpose_mulVec_eq (.therm r t)
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_dispatchRow,
      dispatchMatrix, dispatchCost, ite_mul, zero_mul, one_mul, neg_mul,
      sum_ite_eq_right_apply, sum2_ite_and_eq_right, Finset.sum_const_zero, add_zero,
      Fintype.sum_bool, boolSgn_true, boolSgn_false] at hcol
    simp only [toDispatchDuals]
    linear_combination -hcol
  · intro r
    have hcol := congrFun hy.transpose_mulVec_eq (.nsp r)
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_dispatchRow,
      dispatchMatrix, dispatchCost, ite_mul, zero_mul, one_mul, neg_mul,
      sum_ite_eq_right_apply, Finset.sum_const_zero, add_zero,
      Fintype.sum_bool, boolSgn_true, boolSgn_false] at hcol
    simp only [toDispatchDuals]
    linear_combination -hcol
  · intro r s
    have hcol := congrFun hy.transpose_mulVec_eq (.charge r s)
    rw [transpose_mulVec_charge] at hcol
    simp only [toDispatchDuals, dispatchCost] at hcol ⊢
    split_ifs at hcol ⊢ <;> linear_combination -hcol
  · intro r s
    have hcol := congrFun hy.transpose_mulVec_eq (.discharge r s)
    rw [transpose_mulVec_discharge] at hcol
    simp only [toDispatchDuals, dispatchCost] at hcol ⊢
    split_ifs at hcol ⊢ <;> linear_combination -hcol
  · intro r s
    have hcol := congrFun hy.transpose_mulVec_eq (.soc r s)
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, sum_dispatchRow,
      dispatchMatrix, dispatchCost, ite_mul, zero_mul, one_mul, neg_mul,
      sum2_ite_and_eq_right, sum2_ite_snd_eq_right, sum_init_eq, sum_step_soc_eq, sum_fin_eq,
      Finset.sum_const_zero, add_zero, zero_add,
      Fintype.sum_bool, boolSgn_true, boolSgn_false] at hcol
    simp only [toDispatchDuals, nextSocMultiplier_def]
    have h0R : 0 < R := Nat.zero_lt_of_lt r.isLt
    have _hrLt := r.isLt
    by_cases hr0 : r.val = 0 <;> by_cases hrL : r.val + 1 < R
    · have hne0 : r.val + 1 ≠ 0 := by omega
      have hk : (⟨r.val + 1 - 1, Nat.pred_lt_pred hne0 hrL⟩ : Fin (R - 1)) =
          ⟨r.val, Nat.lt_sub_of_add_lt hrL⟩ := Fin.ext (by simp)
      simp only [dite_eq_left hr0, ite_eq_left hr0, dite_eq_left hrL, dite_eq_right hne0,
        ite_eq_right (not_not.mpr hrL), hk] at hcol ⊢
      linear_combination -hcol
    · simp only [dite_eq_left hr0, ite_eq_left hr0, dite_eq_right hrL, ite_eq_left hrL,
        dite_eq_left h0R] at hcol ⊢
      linear_combination -hcol
    · have hne0 : r.val + 1 ≠ 0 := by omega
      have hk : (⟨r.val + 1 - 1, Nat.pred_lt_pred hne0 hrL⟩ : Fin (R - 1)) =
          ⟨r.val, Nat.lt_sub_of_add_lt hrL⟩ := Fin.ext (by simp)
      simp only [dite_eq_right hr0, ite_eq_right hr0, dite_eq_left hrL, dite_eq_right hne0,
        ite_eq_right (not_not.mpr hrL), hk] at hcol ⊢
      linear_combination -hcol
    · simp only [dite_eq_right hr0, ite_eq_right hr0, dite_eq_right hrL, ite_eq_left hrL,
        dite_eq_left h0R] at hcol ⊢
      linear_combination -hcol

private lemma dispatchDuals_objective_toDispatchDuals
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor] [Field K]
    (P : DispatchParameters VRE Therm Stor K) (H : DispatchHorizon VRE R K)
    (y : DispatchRow VRE Therm Stor R → K) :
    (toDispatchDuals y).objective P H = dispatchRhs P H ⬝ᵥ y := by
  rw [dotProduct_comm]
  simp only [dotProduct, sum_dispatchRow, dispatchRhs, mul_zero, Finset.sum_const_zero, add_zero,
    Fintype.sum_bool, boolSgn_true, boolSgn_false, one_mul, neg_mul, mul_neg,
    DispatchDuals.objective_eq, toDispatchDuals]
  by_cases hR : 0 < R
  · simp only [hR, ↓reduceDIte, sum_fin_pos hR, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, add_mul, sub_mul]
    abel
  · simp only [hR, ↓reduceDIte, sum_fin_neg hR, sub_zero, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_mul]
    abel

/-- **Strong KKT existence** for time-coupled storage co-scheduling over any linearly ordered field
`K`: whenever `x` is primal optimal for `(P, H)`, there exist dual multipliers `d` that are dual
feasible, satisfy complementary slackness with `x`, and are dual optimal with
`d.objective P H = x.objective P H`. -/
theorem exists_dispatch_kkt_of_isPrimalOptimal
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K}
    (hx : IsDispatchPrimalOptimal P H x) :
    ∃ d : DispatchDuals VRE Therm Stor R K,
      IsDispatchDualFeasible P H d ∧
      IsDispatchComplementarySlack P H x d ∧
      IsDispatchDualOptimal P H d ∧
      d.objective P H = x.objective P H := by
  classical
  have hxLP : LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (dispatchMatrix P H) (dispatchRhs P H) (dispatchCost P H) (toDispatchVec x) := by
    refine ⟨(isUnrestrictedIneqPrimalFeasible_dispatch_iff P H x).mpr hx.isDispatchPrimalFeasible,
      fun z hz ↦ ?_⟩
    have hz' : toDispatchVec (ofDispatchVec z) = z := by
      ext v; cases v <;> rfl
    rw [← hz', dispatchCost_dotProduct, dispatchCost_dotProduct]
    exact hx.objective_le ((isUnrestrictedIneqPrimalFeasible_dispatch_iff P H (ofDispatchVec z)).mp
      (hz' ▸ hz))
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal hxLP
  refine ⟨toDispatchDuals y, isDispatchDualFeasible_toDispatchDuals hy, ?_, ?_, ?_⟩
  · have hobj : x.objective P H = (toDispatchDuals y).objective P H := by
      rw [dispatchDuals_objective_toDispatchDuals, hEq, dispatchCost_dotProduct]
    exact (dispatch_objective_eq_iff_complementarySlack hx.isDispatchPrimalFeasible
      (isDispatchDualFeasible_toDispatchDuals hy)).mp hobj
  · have hobj : x.objective P H = (toDispatchDuals y).objective P H := by
      rw [dispatchDuals_objective_toDispatchDuals, hEq, dispatchCost_dotProduct]
    exact isDispatchDualOptimal_of_kkt hx.isDispatchPrimalFeasible
      (isDispatchDualFeasible_toDispatchDuals hy)
      ((dispatch_objective_eq_iff_complementarySlack hx.isDispatchPrimalFeasible
        (isDispatchDualFeasible_toDispatchDuals hy)).mp hobj)
  · rw [dispatchDuals_objective_toDispatchDuals, hEq, dispatchCost_dotProduct]

/-- **Necessary and sufficient KKT optimality characterization** for time-coupled storage
co-scheduling over any linearly ordered field `K`. -/
theorem isDispatchPrimalOptimal_iff_exists_kkt
    {VRE Therm Stor K : Type*} {R : ℕ}
    [Fintype VRE] [Fintype Therm] [Fintype Stor]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : DispatchParameters VRE Therm Stor K} {H : DispatchHorizon VRE R K}
    {x : DispatchSchedule VRE Therm Stor R K} :
    IsDispatchPrimalOptimal P H x ↔
      IsDispatchPrimalFeasible P H x ∧
        ∃ d : DispatchDuals VRE Therm Stor R K,
          IsDispatchDualFeasible P H d ∧ IsDispatchComplementarySlack P H x d := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, d, hd, hcs⟩ ↦ isDispatchPrimalOptimal_of_kkt hx hd hcs⟩
  obtain ⟨d, hd, hcs, _⟩ := exists_dispatch_kkt_of_isPrimalOptimal hx
  exact ⟨hx.isDispatchPrimalFeasible, d, hd, hcs⟩

end StrongKKT

/-! ### 2. Concrete Three-Period (`R = 3`) Witness over `ℝ` -/

section Witness

/-- Concrete three-period co-scheduling parameters over `ℝ` with zero-cost VRE (`4` MW),
thermal generation (`10`/MWh, `2` MW), non-served power (`100`/MWh), and one storage unit
(`disCost = 1`, `maxCharge = 2`, `maxDischarge = 2`, unit efficiencies, `soc ∈ [0, 4]`). -/
def threePeriodStorageDispatchParams : DispatchParameters Unit Unit Unit ℝ where
  genCostVRE := fun _ ↦ 0
  genCostTherm := fun _ ↦ 10
  nspCost := 100
  maxPowerVRE := fun _ ↦ 4
  maxPowerTherm := fun _ ↦ 2
  storage := fun _ ↦ ⟨1, 2, 2, 1, 1, 0, 4⟩

/-- Concrete three-period horizon over `ℝ` with unit period weights, demands `![1, 3, 2]`, and
solar availability capacity factors `![1, 0, 0]`. -/
def threePeriodStorageDispatchHorizon : DispatchHorizon Unit 3 ℝ where
  weight := ![1, 1, 1]
  demand := ![1, 3, 2]
  capFactor := fun r _ ↦ (![1, 0, 0] : Fin 3 → ℝ) r

/-- Optimal primal dispatch schedule for `threePeriodStorageDispatchParams` and
`threePeriodStorageDispatchHorizon`, charging `2` MWh of free VRE energy in period `0` and
discharging `1` MWh in each of periods `1` and `2` (`objective = 32`). -/
def threePeriodStorageDispatchPrimal : DispatchSchedule Unit Unit Unit 3 ℝ where
  genVRE := fun r _ ↦ (![3, 0, 0] : Fin 3 → ℝ) r
  genTherm := fun r _ ↦ (![0, 2, 1] : Fin 3 → ℝ) r
  nsp := ![0, 0, 0]
  charge := fun r _ ↦ (![2, 0, 0] : Fin 3 → ℝ) r
  discharge := fun r _ ↦ (![0, 1, 1] : Fin 3 → ℝ) r
  soc := fun r _ ↦ (![2, 1, 0] : Fin 3 → ℝ) r

/-- Optimal KKT dual multipliers for `threePeriodStorageDispatchParams` and
`threePeriodStorageDispatchHorizon` (`muBal = ![0, 10, 10]`, `muSoc = ![9, 9, 9]`, `muFin = -9`,
binding period-`0` charge upper-bound multiplier `lamChargeHi 0 () = 9`, `objective = 32`). -/
def threePeriodStorageDispatchDual : DispatchDuals Unit Unit Unit 3 ℝ where
  muBal := ![0, 10, 10]
  lamThermLo := fun r _ ↦ (![10, 0, 0] : Fin 3 → ℝ) r
  lamThermHi := fun _ _ ↦ 0
  lamVRELo := fun _ _ ↦ 0
  lamVREHi := fun r _ ↦ (![0, 10, 10] : Fin 3 → ℝ) r
  lamNspLo := ![100, 90, 90]
  lamNspHi := ![0, 0, 0]
  muSoc := fun _ _ ↦ 9
  muFin := fun _ ↦ -9
  lamSocLo := fun _ _ ↦ 0
  lamSocHi := fun _ _ ↦ 0
  lamChargeLo := fun r _ ↦ (![0, 1, 1] : Fin 3 → ℝ) r
  lamChargeHi := fun r _ ↦ (![9, 0, 0] : Fin 3 → ℝ) r
  lamDischargeLo := fun r _ ↦ (![10, 0, 0] : Fin 3 → ℝ) r
  lamDischargeHi := fun _ _ ↦ 0

/-- Physical well-posedness of `threePeriodStorageDispatchParams`. -/
theorem threePeriodStorageDispatchParams_isPhysical :
    threePeriodStorageDispatchParams.IsPhysical := by
  rw [DispatchParameters.isPhysical_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    simp [StorageUnit.isPhysical_iff, threePeriodStorageDispatchParams]

/-- Horizon well-posedness of `threePeriodStorageDispatchHorizon`. -/
theorem threePeriodStorageDispatchHorizon_isWellPosed :
    threePeriodStorageDispatchHorizon.IsWellPosed := by
  rw [DispatchHorizon.isWellPosed_iff]
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r _ ↦ ?_⟩ <;> fin_cases r <;> norm_num
    [threePeriodStorageDispatchHorizon]

/- Non-degenerate three-period KKT strong-duality witness over `ℝ`: verifies primal feasibility,
dual feasibility, complementary slackness, primal optimality, dual optimality, exact zero duality
gap (`objective = 32`), positive inter-temporal charge/discharge (`charge 0 = 2`,
`discharge 1 = discharge 2 = 1`), and active period-`0` charging capacity shadow price
(`lamChargeHi 0 = 9`). -/
example :
    IsDispatchPrimalFeasible threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon threePeriodStorageDispatchPrimal ∧
    IsDispatchDualFeasible threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon threePeriodStorageDispatchDual ∧
    IsDispatchComplementarySlack threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon threePeriodStorageDispatchPrimal
      threePeriodStorageDispatchDual ∧
    IsDispatchPrimalOptimal threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon threePeriodStorageDispatchPrimal ∧
    IsDispatchDualOptimal threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon threePeriodStorageDispatchDual ∧
    threePeriodStorageDispatchPrimal.objective threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon = 32 ∧
    threePeriodStorageDispatchDual.objective threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon = 32 ∧
    threePeriodStorageDispatchPrimal.charge 0 () = 2 ∧
    threePeriodStorageDispatchPrimal.discharge 1 () = 1 ∧
    threePeriodStorageDispatchPrimal.discharge 2 () = 1 ∧
    threePeriodStorageDispatchDual.lamChargeHi 0 () = 9 := by
  have hx : IsDispatchPrimalFeasible threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon threePeriodStorageDispatchPrimal := by
    rw [isDispatchPrimalFeasible_iff, isPowerBalanced_iff, isThermWithinBounds_iff,
      isVREWithinBounds_iff, isNspWithinBounds_iff, isSocInitialized_iff,
      isSocStepConsistent_iff, isSocTerminal_iff, isSocWithinBounds_iff,
      isChargeWithinBounds_iff, isDischargeWithinBounds_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> (simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchHorizon]; norm_num)
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchParams]
    · intro r _; fin_cases r <;> norm_num [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchParams, threePeriodStorageDispatchHorizon]
    · intro r; fin_cases r <;> simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchHorizon]
    · intro _ _; simp [threePeriodStorageDispatchPrimal, threePeriodStorageDispatchParams,
        threePeriodStorageDispatchHorizon]
    · intro k hk _
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> norm_num [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchParams, threePeriodStorageDispatchHorizon]
    · intro _ _; simp [threePeriodStorageDispatchPrimal, threePeriodStorageDispatchParams]
    · intro r _; fin_cases r <;> norm_num [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchParams]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchParams]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchParams]
  have hd : IsDispatchDualFeasible threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon threePeriodStorageDispatchDual := by
    rw [isDispatchDualFeasible_iff, isDispatchDualNonneg_iff, isDispatchStationary_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchDual]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchDual]
    · intro r; fin_cases r <;> simp [threePeriodStorageDispatchDual]
    · intro _ _; simp [threePeriodStorageDispatchDual]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchDual]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchDual]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchDual,
        threePeriodStorageDispatchParams, threePeriodStorageDispatchHorizon]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchDual,
        threePeriodStorageDispatchParams, threePeriodStorageDispatchHorizon]
    · intro r; fin_cases r <;> simp [threePeriodStorageDispatchDual,
        threePeriodStorageDispatchParams, threePeriodStorageDispatchHorizon] <;> norm_num
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchDual,
        threePeriodStorageDispatchParams, threePeriodStorageDispatchHorizon] <;> norm_num
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchDual,
        threePeriodStorageDispatchParams, threePeriodStorageDispatchHorizon] <;> norm_num
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchDual]
  have hcs : IsDispatchComplementarySlack threePeriodStorageDispatchParams
      threePeriodStorageDispatchHorizon threePeriodStorageDispatchPrimal
      threePeriodStorageDispatchDual := by
    rw [isDispatchComplementarySlack_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchDual]
    · intro _ _; simp [threePeriodStorageDispatchDual]
    · intro _ _; simp [threePeriodStorageDispatchDual]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchDual, threePeriodStorageDispatchParams,
        threePeriodStorageDispatchHorizon]
    · intro r; fin_cases r <;> simp [threePeriodStorageDispatchPrimal]
    · intro r; fin_cases r <;> simp [threePeriodStorageDispatchDual]
    · intro _ _; simp [threePeriodStorageDispatchDual]
    · intro _ _; simp [threePeriodStorageDispatchDual]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchDual]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchDual, threePeriodStorageDispatchParams]
    · intro r _; fin_cases r <;> simp [threePeriodStorageDispatchPrimal,
        threePeriodStorageDispatchDual]
    · intro _ _; simp [threePeriodStorageDispatchDual]
  refine ⟨hx, hd, hcs, isDispatchPrimalOptimal_of_kkt hx hd hcs,
    isDispatchDualOptimal_of_kkt hx hd hcs, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp [DispatchSchedule.objective_eq, Fin.sum_univ_three, threePeriodStorageDispatchPrimal,
      threePeriodStorageDispatchParams, threePeriodStorageDispatchHorizon]
    norm_num
  · simp [DispatchDuals.objective_eq, Fin.sum_univ_three, threePeriodStorageDispatchDual,
      threePeriodStorageDispatchParams, threePeriodStorageDispatchHorizon]
    norm_num

end Witness

end PaperLib.Optimization
