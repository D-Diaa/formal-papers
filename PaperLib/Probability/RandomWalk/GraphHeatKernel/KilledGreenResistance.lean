module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
public import Mathlib.Data.Set.Card

import PaperLib.Probability.RandomWalk.ElectricalNetwork.CutSetLaws
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Killed Graph Random Walks, Green Potentials, and Variational Exit-Time Bounds

Following T. Kumagai and J. Misumi (*J. Theoret. Probab.* **21**, 2008, 910–935, Section 3) and
M. T. Barlow (*Ann. Probab.* **32**, 2004, 3024–3084), this module develops the finite-box killed
simple random walk on a locally finite simple graph `H : SimpleGraph α`, its killed Green kernel,
and the exact Dirichlet variational bridge to `ProbabilityTheory.effectiveConductance` and
`ProbabilityTheory.effectiveResistance`:

1. **Killed walk transitions, Chapman–Kolmogorov, and detailed balance**:
   `PaperLib.ProbabilityTheory.killedGraphProb`, `killedGraphProb_add`, and
   `killedGraphProb_detailed_balance` on infinite connected components.
2. **Geometric exit decay, Green summability, and expected exit time**:
   `PaperLib.ProbabilityTheory.killedGreen` and
   `PaperLib.ProbabilityTheory.killedExitTime`, proving `summable_sum_killedGraphProb`,
   `killedExitTime_ne_top`, and `killedExitTime_toReal_eq_sum_killedGreen` on bounded-degree
   infinite components.
3. **Green–Dirichlet variational identity, two-sided exit-time resistance bounds, and Khaśminskii
   survival lower bound**:
   exact identification of diagonal Green potential with inverse box `effectiveConductance`,
   maximum-principle upper bound on `killedExitTime`, point-to-point `effectiveResistance` lower
   bound on `killedExitTime`, and Khaśminskii survival lower bound for `∑ y ∈ S, killedGraphProb`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section DefinitionsAndProducers

/-- `t`-step transition probability of the simple random walk on `H` killed upon exiting `S`. -/
@[expose] def killedGraphProb {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (S : Finset α) : ℕ → α → α → ℝ
  | 0, x, y => if x ∈ S ∧ x = y then 1 else 0
  | t + 1, x, y =>
      if x ∈ S then
        let N := H.neighborFinset x
        if N.Nonempty then (N.card : ℝ)⁻¹ * ∑ z ∈ N, killedGraphProb H S t z y
        else if x = y then 1 else 0
      else 0

/-- Initial value of `killedGraphProb` at `t = 0`. -/
@[simp]
theorem killedGraphProb_zero {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (S : Finset α) (x y : α) :
    killedGraphProb H S 0 x y = if x ∈ S ∧ x = y then 1 else 0 := rfl

/-- One-step recursion for `killedGraphProb` at `t + 1`. -/
theorem killedGraphProb_succ {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (S : Finset α) (t : ℕ) (x y : α) :
    killedGraphProb H S (t + 1) x y =
      if x ∈ S then
        if (H.neighborFinset x).Nonempty then
          ((H.neighborFinset x).card : ℝ)⁻¹ * ∑ z ∈ H.neighborFinset x, killedGraphProb H S t z y
        else if x = y then 1 else 0
      else 0 := rfl

/-- Killed Green function `g_S(x, y) = ∑' t, killedGraphProb H S t x y`. -/
@[expose] def killedGreen {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (S : Finset α) (x y : α) : ℝ :=
  ∑' t : ℕ, killedGraphProb H S t x y

/-- Definitional formula for `killedGreen`. -/
theorem killedGreen_def {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (S : Finset α) (x y : α) :
    killedGreen H S x y = ∑' t : ℕ, killedGraphProb H S t x y := rfl

/-- Expected exit time `E_x[τ_S] = ∑' t, ENNReal.ofReal (∑ y ∈ S, killedGraphProb H S t x y)` from
a finite vertex set `S`. -/
@[expose] def killedExitTime {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (S : Finset α) (x : α) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (∑ y ∈ S, killedGraphProb H S t x y)

/-- Definitional formula for `killedExitTime`. -/
theorem killedExitTime_def {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (S : Finset α) (x : α) :
    killedExitTime H S x = ∑' t : ℕ, ENNReal.ofReal (∑ y ∈ S, killedGraphProb H S t x y) := rfl

/-- Explicit `Fin 2` complete-graph evaluation for `killedGraphProb` killed outside `{0}`. -/
theorem killedGraphProb_top_fin_two_singleton :
    killedGraphProb (⊤ : SimpleGraph (Fin 2)) {0} 0 0 0 = 1 ∧
      ∀ k : ℕ, killedGraphProb (⊤ : SimpleGraph (Fin 2)) {0} (k + 1) 0 0 = 0 := by
  refine ⟨by simp, fun k ↦ ?_⟩
  have hadj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by
    change (0 : Fin 2) ≠ 1
    norm_num
  have hne : ((⊤ : SimpleGraph (Fin 2)).neighborFinset 0).Nonempty :=
    ⟨1, (mem_neighborFinset _ 0 1).mpr hadj01⟩
  have hsub : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by
    ext z
    rw [mem_neighborFinset, Finset.mem_singleton]
    fin_cases z
    · simp
    · simp
  rw [killedGraphProb_succ, ite_eq_left (Finset.mem_singleton_self 0), ite_eq_left hne, hsub,
    Finset.sum_singleton, killedGraphProb_eq_zero_of_notMem_left_fin_two k, mul_zero]
where
  killedGraphProb_eq_zero_of_notMem_left_fin_two (k : ℕ) :
      killedGraphProb (⊤ : SimpleGraph (Fin 2)) {0} k 1 0 = 0 := by
    cases k with
    | zero => simp
    | succ m => simp [killedGraphProb_succ]

/-- Explicit `Fin 2` complete-graph evaluation for `killedGreen` on `{0}`. -/
theorem killedGreen_top_fin_two_singleton :
    killedGreen (⊤ : SimpleGraph (Fin 2)) {0} 0 0 = 1 := by
  rw [killedGreen, tsum_eq_single 0]
  · exact killedGraphProb_top_fin_two_singleton.1
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact killedGraphProb_top_fin_two_singleton.2 k

/-- Explicit `Fin 2` complete-graph evaluation for `killedExitTime` on `{0}`. -/
theorem killedExitTime_top_fin_two_singleton :
    killedExitTime (⊤ : SimpleGraph (Fin 2)) {0} 0 = 1 := by
  rw [killedExitTime, tsum_eq_single 0]
  · rw [Finset.sum_singleton, killedGraphProb_top_fin_two_singleton.1, ENNReal.ofReal_one]
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [Finset.sum_singleton, killedGraphProb_top_fin_two_singleton.2 k, ENNReal.ofReal_zero]

end DefinitionsAndProducers

section BasicKernelProperties

variable {α : Type*} [DecidableEq α] (H : SimpleGraph α) [∀ x, Fintype (H.neighborSet x)]

/-- Nonnegativity of `killedGraphProb`. -/
theorem killedGraphProb_nonneg (S : Finset α) (t : ℕ) (x y : α) :
    0 ≤ killedGraphProb H S t x y := by
  induction t generalizing x with
  | zero =>
    rw [killedGraphProb_zero]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ t ih =>
    rw [killedGraphProb_succ]
    split_ifs with hx hne hxy
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ ↦ ih z)
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl

/-- `killedGraphProb` vanishes when the starting vertex lies outside `S`. -/
theorem killedGraphProb_eq_zero_of_notMem_left {S : Finset α} {x : α} (hx : x ∉ S)
    (t : ℕ) (y : α) : killedGraphProb H S t x y = 0 := by
  cases t with
  | zero => exact ite_eq_right fun h : x ∈ S ∧ x = y ↦ hx h.1
  | succ t => exact ite_eq_right hx

/-- `killedGraphProb` vanishes when the target vertex lies outside `S`. -/
theorem killedGraphProb_eq_zero_of_notMem_right {S : Finset α} {y : α} (hy : y ∉ S)
    (t : ℕ) (x : α) : killedGraphProb H S t x y = 0 := by
  induction t generalizing x with
  | zero => exact ite_eq_right fun h : x ∈ S ∧ x = y ↦ hy (h.2 ▸ h.1)
  | succ t ih =>
    rw [killedGraphProb_succ]
    split_ifs with hx hne hxy
    · rw [Finset.sum_eq_zero fun z _ ↦ ih z, mul_zero]
    · exact absurd (hxy ▸ hx) hy
    · rfl
    · rfl

/-- `killedGraphProb` cannot transition out of a connected component of `H`. -/
theorem killedGraphProb_eq_zero_of_not_reachable {x₀ x y : α} (hx : H.Reachable x₀ x)
    (hy : ¬ H.Reachable x₀ y) (S : Finset α) (t : ℕ) :
    killedGraphProb H S t x y = 0 := by
  induction t generalizing x with
  | zero => exact ite_eq_right fun h : x ∈ S ∧ x = y ↦ hy (h.2 ▸ hx)
  | succ t ih =>
    rw [killedGraphProb_succ]
    split_ifs with hxS hne hxy
    · exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz ↦
        ih (hx.trans ((mem_neighborFinset H x z).mp hz).reachable))
    · exact absurd (hxy ▸ hx) hy
    · rfl
    · rfl

/-- Chapman–Kolmogorov identity for `killedGraphProb`. -/
theorem killedGraphProb_add (S : Finset α) (t s : ℕ) (x y : α) :
    killedGraphProb H S (t + s) x y =
      ∑ z ∈ S, killedGraphProb H S t x z * killedGraphProb H S s z y := by
  induction t generalizing x with
  | zero =>
    rw [zero_add]
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x]
      · dsimp [killedGraphProb]
        rw [ite_eq_left (⟨hx, rfl⟩ : x ∈ S ∧ x = x), one_mul]
      · intro z _ hzx
        dsimp [killedGraphProb]
        rw [ite_eq_right (fun h : x ∈ S ∧ x = z ↦ hzx h.2.symm), zero_mul]
      · intro hx'
        exact absurd hx hx'
    · rw [killedGraphProb_eq_zero_of_notMem_left H hx]
      refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
      rw [killedGraphProb_eq_zero_of_notMem_left H hx, zero_mul]
  | succ t ih =>
    rw [Nat.succ_add]
    by_cases hx : x ∈ S
    · dsimp only [killedGraphProb]
      rw [ite_eq_left hx]
      by_cases hne : (H.neighborFinset x).Nonempty
      · rw [ite_eq_left hne]
        have lhs_eq :
            ∑ z ∈ H.neighborFinset x, killedGraphProb H S (t + s) z y =
              ∑ w ∈ S, (∑ z ∈ H.neighborFinset x, killedGraphProb H S t z w) *
                killedGraphProb H S s w y := by
          simp_rw [ih, Finset.sum_mul]
          exact Finset.sum_comm
        rw [lhs_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [ite_eq_left hx, ite_eq_left hne, mul_assoc]
      · rw [ite_eq_right hne]
        have hsum :
            ∑ z ∈ S, (if x ∈ S then
              let N := H.neighborFinset x
              if N.Nonempty then (N.card : ℝ)⁻¹ * ∑ w ∈ N, killedGraphProb H S t w z
              else if x = z then 1 else 0 else 0) * killedGraphProb H S s z y =
              killedGraphProb H S s x y := by
          rw [Finset.sum_eq_single x]
          · rw [ite_eq_left hx, ite_eq_right hne, ite_eq_left rfl, one_mul]
          · intro z _ hzx
            rw [ite_eq_left hx, ite_eq_right hne, ite_eq_right hzx.symm, zero_mul]
          · intro hx'
            exact absurd hx hx'
        rw [hsum]
        cases s with
        | zero =>
          dsimp [killedGraphProb]
          split_ifs with hxy h1 h2
          · rfl
          · exact absurd ⟨hx, hxy⟩ h1
          · exact absurd h2.2 hxy
          · rfl
        | succ s' =>
          dsimp [killedGraphProb]
          rw [ite_eq_left hx, ite_eq_right hne]
    · rw [killedGraphProb_eq_zero_of_notMem_left H hx]
      refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
      rw [killedGraphProb_eq_zero_of_notMem_left H hx, zero_mul]

omit [DecidableEq α] in
/-- Every vertex in an infinite connected component of `H` has positive degree. -/
theorem degree_pos_of_reachable_infinite {x₀ x : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (hx : H.Reachable x₀ x) :
    1 ≤ H.degree x := by
  classical
  by_contra hdeg0
  have hzero : H.degree x = 0 := by omega
  have hemp : H.neighborFinset x = ∅ := Finset.card_eq_zero.mp
    ((card_neighborFinset_eq_degree H x).trans hzero)
  have hsub : {z : α | H.Reachable x₀ z} ⊆ ({x} : Set α) := by
    intro z hz
    rw [Set.mem_singleton_iff]
    have hxz : H.Reachable x z := hx.symm.trans hz
    obtain ⟨w⟩ := hxz
    cases w with
    | nil => rfl
    | @cons _ b _ hadj _ =>
      have hb : b ∈ H.neighborFinset x := (mem_neighborFinset H x b).mpr hadj
      rw [hemp] at hb
      exact False.elim (Finset.notMem_empty b hb)
  exact hinf ((Set.finite_singleton x).subset hsub)

/-- Detailed balance `(deg x) * killedGraphProb H S t x y = (deg y) * killedGraphProb H S t y x`
on an infinite connected component of `H`. -/
theorem killedGraphProb_detailed_balance {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (S : Finset α) (t : ℕ)
    {x y : α} (hx : H.Reachable x₀ x) (hy : H.Reachable x₀ y) :
    (H.degree x : ℝ) * killedGraphProb H S t x y =
      (H.degree y : ℝ) * killedGraphProb H S t y x := by
  have hone : ∀ {u v : α}, H.Reachable x₀ u → H.Reachable x₀ v →
      (H.degree u : ℝ) * killedGraphProb H S 1 u v =
        (H.degree v : ℝ) * killedGraphProb H S 1 v u := by
    intro u v hu hv
    by_cases huS : u ∈ S
    · by_cases hvS : v ∈ S
      · have hdu : 1 ≤ H.degree u := degree_pos_of_reachable_infinite H hinf hu
        have hdv : 1 ≤ H.degree v := degree_pos_of_reachable_infinite H hinf hv
        have hneu : (H.neighborFinset u).Nonempty :=
          Finset.card_pos.mp ((card_neighborFinset_eq_degree H u).symm ▸ hdu)
        have hnev : (H.neighborFinset v).Nonempty :=
          Finset.card_pos.mp ((card_neighborFinset_eq_degree H v).symm ▸ hdv)
        have hdu_ne : (H.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdv_ne : (H.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [killedGraphProb]
        rw [ite_eq_left huS, ite_eq_left hvS, ite_eq_left hneu, ite_eq_left hnev,
          ← mul_assoc, mul_inv_cancel₀ hdu_ne, one_mul,
          ← mul_assoc, mul_inv_cancel₀ hdv_ne, one_mul]
        by_cases hadj : H.Adj u v
        · have huv : v ∈ H.neighborFinset u := (mem_neighborFinset H u v).mpr hadj
          have hvu : u ∈ H.neighborFinset v := (mem_neighborFinset H v u).mpr hadj.symm
          rw [Finset.sum_eq_single v, Finset.sum_eq_single u]
          · rw [ite_eq_left (⟨huS, rfl⟩ : u ∈ S ∧ u = u),
              ite_eq_left (⟨hvS, rfl⟩ : v ∈ S ∧ v = v)]
          · intro z _ hzu
            exact ite_eq_right fun h : z ∈ S ∧ z = u ↦ hzu h.2
          · intro hu'
            exact absurd hvu hu'
          · intro z _ hzv
            exact ite_eq_right fun h : z ∈ S ∧ z = v ↦ hzv h.2
          · intro hv'
            exact absurd huv hv'
        · have huv : v ∉ H.neighborFinset u := fun h ↦ hadj ((mem_neighborFinset H u v).mp h)
          have hvu : u ∉ H.neighborFinset v :=
            fun h ↦ hadj ((mem_neighborFinset H v u).mp h).symm
          rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
          · intro z hz
            exact ite_eq_right fun h : z ∈ S ∧ z = u ↦ hvu (h.2 ▸ hz)
          · intro z hz
            exact ite_eq_right fun h : z ∈ S ∧ z = v ↦ huv (h.2 ▸ hz)
      · rw [killedGraphProb_eq_zero_of_notMem_right H hvS,
          killedGraphProb_eq_zero_of_notMem_left H hvS, mul_zero, mul_zero]
    · rw [killedGraphProb_eq_zero_of_notMem_left H huS,
        killedGraphProb_eq_zero_of_notMem_right H huS, mul_zero, mul_zero]
  induction t generalizing x y with
  | zero =>
    dsimp [killedGraphProb]
    by_cases hxy : x = y
    · subst hxy
      rfl
    · rw [ite_eq_right (fun h : x ∈ S ∧ x = y ↦ hxy h.2),
        ite_eq_right (fun h : y ∈ S ∧ y = x ↦ hxy h.2.symm), mul_zero, mul_zero]
  | succ t ih =>
    have hrhs : killedGraphProb H S (t + 1) y x =
        ∑ z ∈ S, killedGraphProb H S 1 y z * killedGraphProb H S t z x := by
      rw [Nat.add_comm t 1, killedGraphProb_add H S 1 t y x]
    rw [killedGraphProb_add H S t 1 x y, hrhs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : H.Reachable x₀ z
    · calc (H.degree x : ℝ) * (killedGraphProb H S t x z * killedGraphProb H S 1 z y)
          = ((H.degree x : ℝ) * killedGraphProb H S t x z) * killedGraphProb H S 1 z y := by ring
        _ = ((H.degree z : ℝ) * killedGraphProb H S t z x) * killedGraphProb H S 1 z y := by
            rw [ih hx hz]
        _ = killedGraphProb H S t z x * ((H.degree z : ℝ) * killedGraphProb H S 1 z y) := by ring
        _ = killedGraphProb H S t z x * ((H.degree y : ℝ) * killedGraphProb H S 1 y z) := by
            rw [hone hz hy]
        _ = (H.degree y : ℝ) * (killedGraphProb H S 1 y z * killedGraphProb H S t z x) := by ring
    · rw [killedGraphProb_eq_zero_of_not_reachable H hx hz,
        killedGraphProb_eq_zero_of_not_reachable H hy hz]
      ring

end BasicKernelProperties

section SummabilityAndExitTime

variable {α : Type*} [DecidableEq α] (H : SimpleGraph α) [∀ x, Fintype (H.neighborSet x)]

/-- Survival probability `∑ y ∈ S, killedGraphProb H S t x y` never exceeds `1`. -/
theorem sum_killedGraphProb_le_one (S : Finset α) (t : ℕ) (x : α) :
    ∑ y ∈ S, killedGraphProb H S t x y ≤ 1 := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x]
      · dsimp [killedGraphProb]
        rw [ite_eq_left (⟨hx, rfl⟩ : x ∈ S ∧ x = x)]
      · intro y _ hyx
        dsimp [killedGraphProb]
        rw [ite_eq_right (fun h : x ∈ S ∧ x = y ↦ hyx h.2.symm)]
      · intro hx'
        exact absurd hx hx'
    · rw [Finset.sum_eq_zero fun y _ ↦ killedGraphProb_eq_zero_of_notMem_left H hx 0 y]
      exact zero_le_one
  | succ t ih =>
    by_cases hx : x ∈ S
    · dsimp [killedGraphProb]
      simp_rw [ite_eq_left hx]
      by_cases hne : (H.neighborFinset x).Nonempty
      · simp_rw [ite_eq_left hne]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hsum : ∑ z ∈ H.neighborFinset x, ∑ y ∈ S, killedGraphProb H S t z y ≤
            ((H.neighborFinset x).card : ℝ) := by
          calc ∑ z ∈ H.neighborFinset x, ∑ y ∈ S, killedGraphProb H S t z y
              ≤ ∑ _z ∈ H.neighborFinset x, (1 : ℝ) := Finset.sum_le_sum fun z _ ↦ ih z
            _ = ((H.neighborFinset x).card : ℝ) := by simp
        have hpos : (0 : ℝ) < ((H.neighborFinset x).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        exact (inv_mul_le_iff₀ hpos).mpr (by linarith)
      · simp_rw [ite_eq_right hne]
        rw [Finset.sum_eq_single x]
        · rw [ite_eq_left rfl]
        · intro y _ hyx
          rw [ite_eq_right hyx.symm]
        · intro hx'
          exact absurd hx hx'
    · rw [Finset.sum_eq_zero fun y _ ↦ killedGraphProb_eq_zero_of_notMem_left H hx (t + 1) y]
      exact zero_le_one

private theorem sum_killedGraphProb_anti (S : Finset α) {t s : ℕ} (hts : t ≤ s) (x : α) :
    ∑ y ∈ S, killedGraphProb H S s x y ≤ ∑ y ∈ S, killedGraphProb H S t x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
  have hck : ∑ y ∈ S, killedGraphProb H S (t + d) x y =
      ∑ z ∈ S, killedGraphProb H S t x z * ∑ y ∈ S, killedGraphProb H S d z y := by
    simp_rw [killedGraphProb_add H S t d x, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hck]
  refine Finset.sum_le_sum fun z _ ↦
    mul_le_of_le_one_right (killedGraphProb_nonneg H S t x z) (sum_killedGraphProb_le_one H S d z)

omit [DecidableEq α] [∀ x, Fintype (H.neighborSet x)] in
private theorem exists_short_exit_walk {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (S : Finset α)
    {x : α} (hxS : x ∈ S) (hx : H.Reachable x₀ x) :
    ∃ (u v : α) (p : H.Walk x u),
      p.IsPath ∧ (∀ z ∈ p.support, z ∈ S ∧ H.Reachable x₀ z) ∧ v ∉ S ∧ H.Adj u v := by
  classical
  have hnot_sub : ¬ {z : α | H.Reachable x₀ z} ⊆ (S : Set α) :=
    fun hsub ↦ hinf (S.finite_toSet.subset hsub)
  obtain ⟨y_out, hy_reach, hy_notS⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨w₀⟩ := hx.symm.trans hy_reach
  suffices haux : ∀ {a b : α}, H.Walk a b →
      a ∈ S → H.Reachable x₀ a → b ∉ S →
      ∃ (u v : α) (p : H.Walk a u),
        p.IsPath ∧ (∀ z ∈ p.support, z ∈ S ∧ H.Reachable x₀ z) ∧ v ∉ S ∧ H.Adj u v by
    exact haux w₀ hxS hx hy_notS
  intro a b w haS haR hbS
  induction w with
  | nil => exact False.elim (hbS haS)
  | @cons a c b hadj _ ih =>
    by_cases hcS : c ∈ S
    · obtain ⟨u, v, p', _, hp'_mem, hvS, huv⟩ := ih hcS (haR.trans hadj.reachable) hbS
      refine ⟨u, v, (Walk.cons hadj p').toPath.1, (Walk.cons hadj p').toPath.2,
        fun z hz ↦ ?_, hvS, huv⟩
      have hsub_supp := Walk.support_toPath_subset_support (Walk.cons hadj p') hz
      rw [Walk.support_cons, List.mem_cons] at hsub_supp
      rcases hsub_supp with rfl | hz'
      · exact ⟨haS, haR⟩
      · exact hp'_mem z hz'
    · refine ⟨a, c, Walk.nil, Walk.IsPath.nil, fun z hz ↦ ?_, hcS, hadj⟩
      rw [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ⟨haS, haR⟩

omit [DecidableEq α] [∀ x, Fintype (H.neighborSet x)] in
private theorem neighbor_avg_le_one_sub {N : Finset α} {b : α} (hbN : b ∈ N)
    {D : ℕ} (hcard_le : (N.card : ℝ) ≤ (D : ℝ))
    {f : α → ℝ} (hf1 : ∀ z ∈ N, f z ≤ 1) {δ : ℝ} (hδ_nn : 0 ≤ δ) (hfb : f b ≤ 1 - δ) :
    (N.card : ℝ)⁻¹ * ∑ z ∈ N, f z ≤ 1 - (D : ℝ)⁻¹ * δ := by
  classical
  have hpos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨b, hbN⟩)
  have herase : ∑ z ∈ N.erase b, f z ≤ (N.card : ℝ) - 1 := by
    calc ∑ z ∈ N.erase b, f z
        ≤ ∑ _z ∈ N.erase b, (1 : ℝ) :=
          Finset.sum_le_sum fun z hz ↦ hf1 z (Finset.mem_of_mem_erase hz)
      _ = (((N.erase b).card : ℝ)) := by simp
      _ = (N.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hbN, Nat.cast_sub (Finset.card_pos.mpr ⟨b, hbN⟩),
            Nat.cast_one]
  have hsum_le : ∑ z ∈ N, f z ≤ (N.card : ℝ) - δ := by
    rw [← Finset.add_sum_erase _ _ hbN]
    linarith
  have hinv_ge : (D : ℝ)⁻¹ ≤ (N.card : ℝ)⁻¹ := inv_anti₀ hpos hcard_le
  calc (N.card : ℝ)⁻¹ * ∑ z ∈ N, f z
      ≤ (N.card : ℝ)⁻¹ * ((N.card : ℝ) - δ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 - (N.card : ℝ)⁻¹ * δ := by rw [mul_sub, inv_mul_cancel₀ hpos.ne']
    _ ≤ 1 - (D : ℝ)⁻¹ * δ := by linarith [mul_le_mul_of_nonneg_right hinv_ge hδ_nn]

private theorem survival_walk_bound {x₀ : α} {D : ℕ}
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D) (S : Finset α) :
    ∀ {a u : α} (p : H.Walk a u) {v : α},
      (∀ z ∈ p.support, z ∈ S ∧ H.Reachable x₀ z) → v ∉ S → H.Adj u v →
      ∑ y ∈ S, killedGraphProb H S (p.length + 1) a y ≤
        1 - ((D : ℝ)⁻¹) ^ (p.length + 1) := by
  intro a u p
  induction p with
  | @nil a =>
    intro v hp hvS hadj
    obtain ⟨haS, haR⟩ := hp a (Walk.start_mem_support _)
    have hvN : v ∈ H.neighborFinset a := (mem_neighborFinset H a v).mpr hadj
    have hne : (H.neighborFinset a).Nonempty := ⟨v, hvN⟩
    have hstep : ∑ y ∈ S, killedGraphProb H S 1 a y =
        ((H.neighborFinset a).card : ℝ)⁻¹ *
          ∑ z ∈ H.neighborFinset a, ∑ y ∈ S, killedGraphProb H S 0 z y := by
      dsimp [killedGraphProb]
      simp_rw [ite_eq_left haS, ite_eq_left hne]
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hv_zero : ∑ y ∈ S, killedGraphProb H S 0 v y = 0 :=
      Finset.sum_eq_zero fun y _ ↦ killedGraphProb_eq_zero_of_notMem_left H hvS 0 y
    have hcard_le : ((H.neighborFinset a).card : ℝ) ≤ (D : ℝ) := by
      rw [card_neighborFinset_eq_degree]
      exact_mod_cast hdeg a haR
    rw [Walk.length_nil, zero_add, pow_one, hstep]
    simpa only [mul_one] using neighbor_avg_le_one_sub hvN hcard_le
      (fun z _ ↦ sum_killedGraphProb_le_one H S 0 z) zero_le_one (by linarith)
  | @cons a b u hadj_ab p' ih =>
    intro v hp hvS hadj_uv
    obtain ⟨haS, haR⟩ := hp a (Walk.start_mem_support _)
    have hbN : b ∈ H.neighborFinset a := (mem_neighborFinset H a b).mpr hadj_ab
    have hne : (H.neighborFinset a).Nonempty := ⟨b, hbN⟩
    have hstep : ∑ y ∈ S, killedGraphProb H S ((Walk.cons hadj_ab p').length + 1) a y =
        ((H.neighborFinset a).card : ℝ)⁻¹ *
          ∑ z ∈ H.neighborFinset a, ∑ y ∈ S, killedGraphProb H S (p'.length + 1) z y := by
      rw [Walk.length_cons]
      dsimp [killedGraphProb]
      simp_rw [ite_eq_left haS, ite_eq_left hne]
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hcard_le : ((H.neighborFinset a).card : ℝ) ≤ (D : ℝ) := by
      rw [card_neighborFinset_eq_degree]
      exact_mod_cast hdeg a haR
    rw [hstep, Walk.length_cons, pow_succ, mul_comm (((D : ℝ)⁻¹) ^ (p'.length + 1)) (D : ℝ)⁻¹]
    exact neighbor_avg_le_one_sub hbN hcard_le
      (fun z _ ↦ sum_killedGraphProb_le_one H S (p'.length + 1) z) (by positivity)
      (ih (fun z hz ↦ hp z (List.mem_cons_of_mem a hz)) hvS hadj_uv)

/-- Summability of total box survival probability `t ↦ ∑ y ∈ S, killedGraphProb H S t x y` on a
bounded-degree infinite connected component. -/
theorem summable_sum_killedGraphProb {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    (S : Finset α) (x : α) (hx : H.Reachable x₀ x) :
    Summable (fun t : ℕ ↦ ∑ y ∈ S, killedGraphProb H S t x y) := by
  by_cases hxS : x ∈ S
  · let K : ℕ := S.card
    have hK_pos : 0 < K := Finset.card_pos.mpr ⟨x, hxS⟩
    let r : ℝ := 1 - ((D : ℝ)⁻¹) ^ K
    have hr_lt_one : r < 1 := by
      have hpow_pos : (0 : ℝ) < ((D : ℝ)⁻¹) ^ K := by positivity
      linarith
    have hr_nonneg : 0 ≤ r := by
      have hinv_le : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hD)
      have hpow_le : ((D : ℝ)⁻¹) ^ K ≤ 1 := pow_le_one₀ (by positivity) hinv_le
      linarith
    have hblock : ∀ z ∈ S, H.Reachable x₀ z →
        ∑ y ∈ S, killedGraphProb H S K z y ≤ r := by
      intro z hzS hzR
      obtain ⟨u, v, p, hp_path, hp_mem, hvS, huv⟩ :=
        exists_short_exit_walk H hinf S hzS hzR
      have hsub : p.support.toFinset ⊆ S := by
        intro w hw
        exact (hp_mem w (List.mem_toFinset.mp hw)).1
      have hlen_le : p.length + 1 ≤ K := by
        have hnodup := hp_path.support_nodup
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnodup, Walk.length_support] at hcard
        exact hcard
      have hsurv1 := sum_killedGraphProb_anti H S hlen_le z
      have hsurv2 := survival_walk_bound H hdeg S p hp_mem hvS huv
      have hpow_anti : ((D : ℝ)⁻¹) ^ K ≤ ((D : ℝ)⁻¹) ^ (p.length + 1) :=
        pow_le_pow_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast hD)) hlen_le
      linarith
    have hiter : ∀ m : ℕ, ∀ z ∈ S, H.Reachable x₀ z →
        ∑ y ∈ S, killedGraphProb H S (m * K) z y ≤ r ^ m := by
      intro m
      induction m with
      | zero =>
        intro z _ _
        rw [zero_mul, pow_zero]
        exact sum_killedGraphProb_le_one H S 0 z
      | succ m ih =>
        intro z hzS hzR
        rw [Nat.succ_mul, pow_succ]
        have hck : ∑ y ∈ S, killedGraphProb H S (m * K + K) z y =
            ∑ w ∈ S, killedGraphProb H S (m * K) z w *
              ∑ y ∈ S, killedGraphProb H S K w y := by
          simp_rw [killedGraphProb_add H S (m * K) K z, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hck]
        calc ∑ w ∈ S, killedGraphProb H S (m * K) z w * ∑ y ∈ S, killedGraphProb H S K w y
            ≤ ∑ w ∈ S, killedGraphProb H S (m * K) z w * r := by
              refine Finset.sum_le_sum fun w hwS ↦ ?_
              by_cases hwR : H.Reachable x₀ w
              · exact mul_le_mul_of_nonneg_left (hblock w hwS hwR)
                  (killedGraphProb_nonneg H S (m * K) z w)
              · rw [killedGraphProb_eq_zero_of_not_reachable H hzR hwR, zero_mul, zero_mul]
          _ = (∑ w ∈ S, killedGraphProb H S (m * K) z w) * r := (Finset.sum_mul _ _ _).symm
          _ ≤ r ^ m * r := mul_le_mul_of_nonneg_right (ih z hzS hzR) hr_nonneg
    have hgeom : Summable (fun m : ℕ ↦ r ^ m) :=
      summable_geometric_of_lt_one hr_nonneg hr_lt_one
    have hmaj : Summable (fun t : ℕ ↦ r ^ (t / K)) := by
      have hbij : ∀ N : ℕ, ∑ t ∈ Finset.range (N * K), r ^ (t / K) =
          (K : ℝ) * ∑ m ∈ Finset.range N, r ^ m := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [Nat.succ_mul, Finset.sum_range_add, ihN, Finset.sum_range_succ, mul_add]
          congr 1
          have hconst : ∀ j ∈ Finset.range K, r ^ ((N * K + j) / K) = r ^ N := by
            intro j hj
            have hjlt : j < K := Finset.mem_range.mp hj
            rw [Nat.mul_comm N K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hjlt, add_zero]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine summable_of_sum_range_le (fun _ ↦ pow_nonneg hr_nonneg _)
        (c := (K : ℝ) * ∑' m : ℕ, r ^ m) fun n ↦ ?_
      have hn : n ≤ (n + 1) * K := by nlinarith
      calc ∑ t ∈ Finset.range n, r ^ (t / K)
          ≤ ∑ t ∈ Finset.range ((n + 1) * K), r ^ (t / K) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
              (fun _ _ _ ↦ pow_nonneg hr_nonneg _)
        _ = (K : ℝ) * ∑ m ∈ Finset.range (n + 1), r ^ m := hbij (n + 1)
        _ ≤ (K : ℝ) * ∑' m : ℕ, r ^ m :=
            mul_le_mul_of_nonneg_left
              (hgeom.sum_le_tsum (Finset.range (n + 1)) (fun _ _ ↦ pow_nonneg hr_nonneg _))
              (by positivity)
    refine Summable.of_nonneg_of_le
      (fun t ↦ Finset.sum_nonneg fun y _ ↦ killedGraphProb_nonneg H S t x y)
      (fun t ↦ ?_) hmaj
    have hdiv_le : (t / K) * K ≤ t := Nat.div_mul_le_self t K
    exact (sum_killedGraphProb_anti H S hdiv_le x).trans (hiter (t / K) x hxS hx)
  · have hzero : (fun t : ℕ ↦ ∑ y ∈ S, killedGraphProb H S t x y) = fun _ ↦ 0 := by
      ext t
      exact Finset.sum_eq_zero fun y _ ↦ killedGraphProb_eq_zero_of_notMem_left H hxS t y
    rw [hzero]
    exact summable_zero

/-- Pointwise Green-series summability `Summable (fun t ↦ killedGraphProb H S t x y)`. -/
theorem summable_killedGraphProb {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    (S : Finset α) {x : α} (hx : H.Reachable x₀ x) (y : α) :
    Summable (fun t : ℕ ↦ killedGraphProb H S t x y) := by
  by_cases hyS : y ∈ S
  · refine Summable.of_nonneg_of_le (fun t ↦ killedGraphProb_nonneg H S t x y)
      (fun t ↦ Finset.single_le_sum (fun z _ ↦ killedGraphProb_nonneg H S t x z) hyS)
      (summable_sum_killedGraphProb H hD hinf hdeg S x hx)
  · have hzero : (fun t : ℕ ↦ killedGraphProb H S t x y) = fun _ ↦ 0 :=
      funext fun t ↦ killedGraphProb_eq_zero_of_notMem_right H hyS t x
    rw [hzero]
    exact summable_zero

/-- Finiteness `killedExitTime H S x ≠ ⊤` on a bounded-degree infinite component. -/
theorem killedExitTime_ne_top {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    (S : Finset α) {x : α} (hx : H.Reachable x₀ x) :
    killedExitTime H S x ≠ ⊤ := by
  have hsum := summable_sum_killedGraphProb H hD hinf hdeg S x hx
  have hnn : ∀ t : ℕ, 0 ≤ ∑ y ∈ S, killedGraphProb H S t x y :=
    fun t ↦ Finset.sum_nonneg fun y _ ↦ killedGraphProb_nonneg H S t x y
  rw [killedExitTime, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact ENNReal.ofReal_ne_top

/-- Exact Green-sum representation
`(killedExitTime H S x).toReal = ∑ y ∈ S, killedGreen H S x y`. -/
theorem killedExitTime_toReal_eq_sum_killedGreen {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    (S : Finset α) {x : α} (hx : H.Reachable x₀ x) :
    (killedExitTime H S x).toReal = ∑ y ∈ S, killedGreen H S x y := by
  have hsum := summable_sum_killedGraphProb H hD hinf hdeg S x hx
  have hnn : ∀ t : ℕ, 0 ≤ ∑ y ∈ S, killedGraphProb H S t x y :=
    fun t ↦ Finset.sum_nonneg fun y _ ↦ killedGraphProb_nonneg H S t x y
  rw [killedExitTime, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnn),
    Summable.tsum_finsetSum (fun y _ ↦ summable_killedGraphProb H hD hinf hdeg S hx y)]
  rfl

end SummabilityAndExitTime

section GreenDirichletVariational

private theorem lip_max_sub_sq (x y c : ℝ) :
    (max (x - c) 0 - max (y - c) 0) ^ 2 ≤ (max (x - c) 0 - max (y - c) 0) * (x - y) := by
  rcases le_total x c with hx | hx
  · rw [max_eq_right (by linarith)]
    rcases le_total y c with hy | hy
    · rw [max_eq_right (by linarith)]
      norm_num
    · rw [max_eq_left (by linarith)]
      nlinarith
  · rw [max_eq_left (by linarith)]
    rcases le_total y c with hy | hy
    · rw [max_eq_right (by linarith)]
      nlinarith
    · rw [max_eq_left (by linarith)]
      nlinarith

private theorem eq_of_networkEnergy_le_zero_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {f : V → ℝ} (hE : networkEnergy G.unitConductance f ≤ 0)
    {u w : V} (hadj : G.Adj u w) : f u = f w := by
  let row : V → ℝ := fun x ↦ ∑ z : V, (G.unitConductance x z : ℝ) * (f x - f z) ^ 2
  have hrow_ge : (f u - f w) ^ 2 ≤ row u := by
    have h1 := Finset.single_le_sum
      (fun z _ ↦ mul_nonneg (NNReal.coe_nonneg (G.unitConductance u z))
        (sq_nonneg (f u - f z))) (Finset.mem_univ w)
    rwa [unitConductance_of_adj hadj, NNReal.coe_one, one_mul] at h1
  have hsum_ge : (f u - f w) ^ 2 ≤ ∑ x : V, row x :=
    hrow_ge.trans (Finset.single_le_sum (f := row)
      (fun x _ ↦ Finset.sum_nonneg fun z _ ↦
        mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)) (Finset.mem_univ u))
  rw [networkEnergy_eq_half_sum_sq] at hE
  change (1 / 2 : ℝ) * ∑ x : V, row x ≤ 0 at hE
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- **Point-to-point Dirichlet drop inequality**: on any finite simple graph `G`, if `u` and `v`
are reachable in `G`, then `(f u - f v) ^ 2 ≤ networkEnergy G.unitConductance f *
effectiveResistance G.unitConductance u v`. -/
theorem sq_sub_le_networkEnergy_mul_effectiveResistance {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (hreach : G.Reachable u v) (f : V → ℝ) :
    (f u - f v) ^ 2 ≤
      networkEnergy G.unitConductance f * effectiveResistance G.unitConductance u v := by
  by_cases hdiff : f u = f v
  · rw [hdiff, sub_self, sq, zero_mul]
    exact mul_nonneg (networkEnergy_nonneg _ _) (effectiveResistance_nonneg _ _ _)
  · have huv : u ≠ v := fun heq ↦ hdiff (heq ▸ rfl)
    have hsub_ne : f u - f v ≠ 0 := sub_ne_zero.mpr hdiff
    have hceff_pos : 0 < effectiveConductance G.unitConductance {u} {v} :=
      effectiveConductance_singleton_pos_of_reachable G hreach huv
    let ψ : V → ℝ := fun x ↦ (f u - f v)⁻¹ * (f x - f v)
    have hψ_volt : ψ ∈ voltageSet ({u} : Set V) {v} := by
      rw [mem_voltageSet_iff]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [Set.mem_singleton_iff.mp hx]
        simp [ψ, inv_mul_cancel₀ hsub_ne]
      · rw [Set.mem_singleton_iff.mp hx]
        simp [ψ]
    have hEψ : networkEnergy G.unitConductance ψ =
        (f u - f v)⁻¹ ^ 2 * networkEnergy G.unitConductance f := by
      have hψ_eq : ψ = (f u - f v)⁻¹ • (fun x ↦ f x + (-f v)) :=
        funext fun x ↦ by simp [ψ, sub_eq_add_neg]
      rw [hψ_eq, networkEnergy_def, networkDirichlet_smul_left, networkDirichlet_smul_right,
        networkDirichlet_add_const_left, networkDirichlet_add_const_right, ← networkEnergy_def]
      ring
    have hle := hEψ ▸ effectiveConductance_le_networkEnergy G.unitConductance hψ_volt
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hceff_pos.le)) (sq_nonneg (f u - f v))
    have hsq_ne : (f u - f v) ^ 2 ≠ 0 := sq_pos_of_ne_zero hsub_ne |>.ne'
    rw [mul_inv_cancel₀ hceff_pos.ne', mul_one, inv_pow, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hsq_ne, one_mul, ← effectiveResistance_def] at hm
    exact hm

private theorem sq_mul_conductance_le_networkEnergy {V : Type*} [Fintype V]
    (G : SimpleGraph V) {x : V} {B : Set V} {f : V → ℝ} (hfB : ∀ b ∈ B, f b = 0) :
    (f x) ^ 2 * effectiveConductance G.unitConductance {x} B ≤
      networkEnergy G.unitConductance f := by
  by_cases hfx : f x = 0
  · rw [hfx, sq, zero_mul, zero_mul]
    exact networkEnergy_nonneg _ _
  · let ψ : V → ℝ := (f x)⁻¹ • f
    have hψ_volt : ψ ∈ voltageSet ({x} : Set V) B := by
      rw [mem_voltageSet_iff]
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rw [Set.mem_singleton_iff.mp hv]
        simp [ψ, inv_mul_cancel₀ hfx]
      · simp [ψ, hfB v hv]
    have hEψ : networkEnergy G.unitConductance ψ =
        (f x)⁻¹ ^ 2 * networkEnergy G.unitConductance f := by
      rw [networkEnergy_def, networkDirichlet_smul_left, networkDirichlet_smul_right,
        ← networkEnergy_def]
      ring
    have hle := hEψ ▸ effectiveConductance_le_networkEnergy G.unitConductance hψ_volt
    have hm := mul_le_mul_of_nonneg_left hle (sq_nonneg (f x))
    have hsq_ne : (f x) ^ 2 ≠ 0 := (sq_pos_of_ne_zero hfx).ne'
    rwa [inv_pow, ← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul] at hm

variable {α : Type*} [DecidableEq α] (H : SimpleGraph α) [∀ x, Fintype (H.neighborSet x)]

private def greenPotential (x₀ : α) (S S' : Finset α) (a : α) : ↥(S' : Set α) → ℝ := by
  classical
  exact fun v ↦ if H.Reachable x₀ v.1 then killedGreen H S v.1 a / (H.degree a : ℝ) else 0

private theorem greenPotential_nonneg {x₀ : α} (S S' : Finset α) (a : α)
    (v : ↥(S' : Set α)) : 0 ≤ greenPotential H x₀ S S' a v := by
  classical
  dsimp [greenPotential]
  split_ifs with hv
  · exact div_nonneg (tsum_nonneg fun t ↦ killedGraphProb_nonneg H S t v.1 a)
      (Nat.cast_nonneg _)
  · exact le_rfl

private theorem greenPotential_eq_zero_of_notMem {x₀ : α} (S S' : Finset α) (a : α)
    {v : ↥(S' : Set α)} (hv : v.1 ∉ S) : greenPotential H x₀ S S' a v = 0 := by
  classical
  dsimp [greenPotential]
  split_ifs with hR
  · have hzero : (fun t : ℕ ↦ killedGraphProb H S t v.1 a) = fun _ ↦ 0 :=
      funext fun t ↦ killedGraphProb_eq_zero_of_notMem_left H hv t a
    rw [killedGreen, hzero, tsum_zero, zero_div]
  · rfl

private theorem killedGreen_step_eq {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    {S : Finset α} {u a : α} (huS : u ∈ S) (huR : H.Reachable x₀ u) :
    (H.degree u : ℝ) * killedGreen H S u a -
      ∑ w ∈ H.neighborFinset u, killedGreen H S w a =
      if u = a then (H.degree u : ℝ) else 0 := by
  have hsum_u := summable_killedGraphProb H hD hinf hdeg S huR a
  rw [killedGreen, hsum_u.tsum_eq_zero_add]
  have hdu_pos : 1 ≤ H.degree u := degree_pos_of_reachable_infinite H hinf huR
  have hne : (H.neighborFinset u).Nonempty :=
    Finset.card_pos.mp ((card_neighborFinset_eq_degree H u).symm ▸ hdu_pos)
  have hdu_ne : (H.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htail : ∑' t : ℕ, killedGraphProb H S (t + 1) u a =
      (H.degree u : ℝ)⁻¹ * ∑ w ∈ H.neighborFinset u, killedGreen H S w a := by
    have hterm : (fun t : ℕ ↦ killedGraphProb H S (t + 1) u a) =
        fun t ↦ (H.degree u : ℝ)⁻¹ * ∑ w ∈ H.neighborFinset u, killedGraphProb H S t w a := by
      ext t
      dsimp [killedGraphProb]
      rw [ite_eq_left huS, ite_eq_left hne]
    rw [hterm, tsum_mul_left,
      Summable.tsum_finsetSum (fun w hw ↦
        summable_killedGraphProb H hD hinf hdeg S
          (huR.trans ((mem_neighborFinset H u w).mp hw).reachable) a)]
    rfl
  rw [htail, mul_add, ← mul_assoc, mul_inv_cancel₀ hdu_ne, one_mul]
  dsimp [killedGraphProb]
  by_cases hua : u = a
  · rw [ite_eq_left (⟨huS, hua⟩ : u ∈ S ∧ u = a), ite_eq_left hua]
    ring
  · rw [ite_eq_right (fun h : u ∈ S ∧ u = a ↦ hua h.2), ite_eq_right hua]
    ring

private theorem networkDirichlet_greenPotential {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    {S S' : Finset α} (hSS' : S ⊆ S')
    (hstep : ∀ u ∈ S, H.Reachable x₀ u → ∀ w, H.Adj u w → w ∈ S')
    {a : α} (haS : a ∈ S) (haR : H.Reachable x₀ a)
    (f : ↥(S' : Set α) → ℝ) (hf : ∀ v : ↥(S' : Set α), v.1 ∉ S → f v = 0) :
    networkDirichlet (H.induce (S' : Set α)).unitConductance f
      (greenPotential H x₀ S S' a) = f ⟨a, hSS' haS⟩ := by
  classical
  set G' : SimpleGraph ↥(S' : Set α) := H.induce (S' : Set α)
  set h := greenPotential H x₀ S S' a
  have hc : IsConductanceNetwork G'.unitConductance := isConductanceNetwork_unitConductance G'
  have hsplit : networkDirichlet G'.unitConductance f h =
      ∑ u : ↥(S' : Set α), f u *
        ∑ w : ↥(S' : Set α), (G'.unitConductance u w : ℝ) * (h u - h w) := by
    have hpair : ∀ u w : ↥(S' : Set α),
        (G'.unitConductance u w : ℝ) * (f u - f w) * (h u - h w) =
          f u * ((G'.unitConductance u w : ℝ) * (h u - h w)) +
            f w * ((G'.unitConductance w u : ℝ) * (h w - h u)) := fun u w ↦ by
      rw [hc.symm w u]
      ring
    rw [networkDirichlet_def]
    simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun u w : ↥(S' : Set α) ↦
      f w * ((G'.unitConductance w u : ℝ) * (h w - h u)))]
    simp_rw [← Finset.mul_sum]
    ring
  rw [hsplit]
  have hda_pos : 1 ≤ H.degree a := degree_pos_of_reachable_infinite H hinf haR
  have hda_ne : (H.degree a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow : ∀ u : ↥(S' : Set α),
      f u * ∑ w : ↥(S' : Set α), (G'.unitConductance u w : ℝ) * (h u - h w) =
        if u = ⟨a, hSS' haS⟩ then f ⟨a, hSS' haS⟩ else 0 := by
    intro u
    by_cases huS : u.1 ∈ S
    · by_cases huR : H.Reachable x₀ u.1
      · have hbij : ∑ w : ↥(S' : Set α), (G'.unitConductance u w : ℝ) * (h u - h w) =
            ∑ z ∈ H.neighborFinset u.1,
              (killedGreen H S u.1 a - killedGreen H S z a) / (H.degree a : ℝ) := by
          let emb : ↥(S' : Set α) ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
          have h1 : ∑ w : ↥(S' : Set α), (G'.unitConductance u w : ℝ) * (h u - h w) =
              ∑ z ∈ Finset.univ.map emb,
                if H.Adj u.1 z then
                  (killedGreen H S u.1 a - killedGreen H S z a) / (H.degree a : ℝ)
                else 0 := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases hadj : H.Adj u.1 w.1
            · have hadj' : G'.Adj u w := induce_adj.mpr hadj
              have hwR : H.Reachable x₀ w.1 := huR.trans hadj.reachable
              rw [unitConductance_of_adj hadj', NNReal.coe_one, one_mul]
              dsimp [emb, h, greenPotential]
              rw [ite_eq_left huR, ite_eq_left hwR, ite_eq_left hadj, sub_div]
            · have hadj' : ¬ G'.Adj u w := fun h' ↦ hadj (induce_adj.mp h')
              rw [unitConductance_of_not_adj hadj', NNReal.coe_zero, zero_mul]
              dsimp [emb]
              rw [ite_eq_right hadj]
          rw [h1, ← Finset.sum_filter]
          have hfilt : (Finset.univ.map emb).filter (fun z ↦ H.Adj u.1 z) =
              H.neighborFinset u.1 := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
              mem_neighborFinset, emb, Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨_, hadj⟩ ↦ hadj,
              fun hadj ↦ ⟨⟨⟨z, hstep u.1 huS huR z hadj⟩, rfl⟩, hadj⟩⟩
          rw [hfilt]
        have hsum_deg : ∑ z ∈ H.neighborFinset u.1,
            (killedGreen H S u.1 a - killedGreen H S z a) / (H.degree a : ℝ) =
            ((H.degree u.1 : ℝ) * killedGreen H S u.1 a -
              ∑ z ∈ H.neighborFinset u.1, killedGreen H S z a) / (H.degree a : ℝ) := by
          simp_rw [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
            card_neighborFinset_eq_degree, nsmul_eq_mul]
        rw [hbij, hsum_deg, killedGreen_step_eq H hD hinf hdeg huS huR]
        by_cases hua : u = ⟨a, hSS' haS⟩
        · subst hua
          rw [ite_eq_left rfl, ite_eq_left rfl, div_self hda_ne, mul_one]
        · have hua1 : u.1 ≠ a := fun h' ↦ hua (Subtype.ext h')
          rw [ite_eq_right hua1, ite_eq_right hua, zero_div, mul_zero]
      · have hsum0 : ∑ w : ↥(S' : Set α), (G'.unitConductance u w : ℝ) * (h u - h w) = 0 := by
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          by_cases hadj : H.Adj u.1 w.1
          · have hwR : ¬ H.Reachable x₀ w.1 := fun hw ↦ huR (hw.trans hadj.symm.reachable)
            dsimp [h, greenPotential]
            rw [ite_eq_right huR, ite_eq_right hwR, sub_self, mul_zero]
          · have hadj' : ¬ G'.Adj u w := fun h' ↦ hadj (induce_adj.mp h')
            rw [unitConductance_of_not_adj hadj', NNReal.coe_zero, zero_mul]
        have hua : u ≠ ⟨a, hSS' haS⟩ := fun h' ↦ huR (h' ▸ haR)
        rw [hsum0, mul_zero, ite_eq_right hua]
    · have hua : u ≠ ⟨a, hSS' haS⟩ := fun h' ↦ huS (h' ▸ haS)
      rw [hf u huS, zero_mul, ite_eq_right hua]
  simp_rw [hrow]
  simp

/-- **Exact diagonal Green–conductance identity**: on an infinite component of `H` of degree at
most `D`, `killedGreen H S a a` equals `(H.degree a : ℝ)` divided by the box-to-exterior
`effectiveConductance` in `H.induce S'`. -/
theorem killedGreen_diag_eq_mul_inv_conductance {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    {S S' : Finset α} (hSS' : S ⊆ S')
    (hstep : ∀ u ∈ S, H.Reachable x₀ u → ∀ w, H.Adj u w → w ∈ S')
    {a : α} (haS : a ∈ S) (haR : H.Reachable x₀ a) :
    0 < effectiveConductance (H.induce (S' : Set α)).unitConductance
        {⟨a, hSS' haS⟩} {v : ↥(S' : Set α) | v.1 ∉ S} ∧
      killedGreen H S a a =
        (H.degree a : ℝ) *
          (effectiveConductance (H.induce (S' : Set α)).unitConductance
            {⟨a, hSS' haS⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹ := by
  classical
  set G' : SimpleGraph ↥(S' : Set α) := H.induce (S' : Set α)
  set a' : ↥(S' : Set α) := ⟨a, hSS' haS⟩
  set B : Set ↥(S' : Set α) := {v | v.1 ∉ S}
  set h := greenPotential H x₀ S S' a with hh_def
  have hda_pos : (0 : ℝ) < (H.degree a : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf haR)
  have hgaa_ge : 1 ≤ killedGreen H S a a := by
    have hsum := summable_killedGraphProb H hD hinf hdeg S haR a
    rw [killedGreen, hsum.tsum_eq_zero_add]
    have h0 : killedGraphProb H S 0 a a = 1 := by
      dsimp [killedGraphProb]
      exact ite_eq_left ⟨haS, rfl⟩
    have htail : 0 ≤ ∑' t : ℕ, killedGraphProb H S (t + 1) a a :=
      tsum_nonneg fun t ↦ killedGraphProb_nonneg H S (t + 1) a a
    linarith
  have hha_eq : h a' = killedGreen H S a a / (H.degree a : ℝ) := by
    rw [hh_def]
    dsimp [greenPotential, a']
    exact ite_eq_left haR
  have hha_pos : 0 < h a' := by
    rw [hha_eq]
    exact div_pos (by linarith) hda_pos
  let φ : ↥(S' : Set α) → ℝ := (h a')⁻¹ • h
  have hφ_volt : φ ∈ voltageSet ({a'} : Set ↥(S' : Set α)) B := by
    rw [mem_voltageSet_iff]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hv]
      simp [φ, inv_mul_cancel₀ hha_pos.ne']
    · simp [φ, hh_def, greenPotential_eq_zero_of_notMem H S S' a hv]
  have hdir_h : networkDirichlet G'.unitConductance h h = h a' :=
    networkDirichlet_greenPotential H hD hinf hdeg hSS' hstep haS haR h
      (fun v hv ↦ hh_def ▸ greenPotential_eq_zero_of_notMem H S S' a hv)
  have hEφ : networkEnergy G'.unitConductance φ = (h a')⁻¹ := by
    rw [networkEnergy_def, networkDirichlet_smul_left, networkDirichlet_smul_right, hdir_h]
    field_simp [hha_pos.ne']
  have hceff_eq : effectiveConductance G'.unitConductance {a'} B = (h a')⁻¹ := by
    refine le_antisymm (hEφ ▸ effectiveConductance_le_networkEnergy G'.unitConductance hφ_volt) ?_
    rw [effectiveConductance_def]
    refine le_csInf ⟨(h a')⁻¹, φ, hφ_volt, hEφ⟩ ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨hψA, hψB⟩ := mem_voltageSet_iff.mp hψ
    obtain ⟨hφA, hφB⟩ := mem_voltageSet_iff.mp hφ_volt
    let η : ↥(S' : Set α) → ℝ := ψ - φ
    have hη_B : ∀ v : ↥(S' : Set α), v.1 ∉ S → η v = 0 := fun v hv ↦ by
      simp [η, hψB v hv, hφB v hv]
    have hη_a : η a' = 0 := by
      simp [η, hψA a' rfl, hφA a' rfl]
    have hdir_η : networkDirichlet G'.unitConductance η h = 0 :=
      (networkDirichlet_greenPotential H hD hinf hdeg hSS' hstep haS haR η hη_B).trans hη_a
    have horth : networkDirichlet G'.unitConductance η φ = 0 := by
      dsimp only [φ]
      rw [networkDirichlet_smul_right, hdir_η, mul_zero]
    have hψ_split : ψ = φ + η := funext fun v ↦ by simp [η]
    have hpyth : networkEnergy G'.unitConductance ψ =
        networkEnergy G'.unitConductance φ + networkEnergy G'.unitConductance η := by
      rw [hψ_split, networkEnergy_def, networkDirichlet_add_left, networkDirichlet_add_right,
        networkDirichlet_add_right, networkDirichlet_symm G'.unitConductance φ η, horth]
      simp [networkEnergy_def]
    linarith [networkEnergy_nonneg G'.unitConductance η]
  rw [hceff_eq]
  refine ⟨inv_pos.mpr hha_pos, ?_⟩
  rw [inv_inv, hha_eq]
  field_simp [hda_pos.ne']

private theorem killedGreen_le_diag {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    {S S' : Finset α} (hSS' : S ⊆ S')
    (hstep : ∀ u ∈ S, H.Reachable x₀ u → ∀ w, H.Adj u w → w ∈ S')
    {a y : α} (haS : a ∈ S) (haR : H.Reachable x₀ a) (hyR : H.Reachable x₀ y) :
    killedGreen H S y a ≤ killedGreen H S a a := by
  classical
  have hgaa_nonneg : 0 ≤ killedGreen H S a a :=
    tsum_nonneg fun t ↦ killedGraphProb_nonneg H S t a a
  by_cases hyS : y ∈ S
  · set G' : SimpleGraph ↥(S' : Set α) := H.induce (S' : Set α)
    set h := greenPotential H x₀ S S' a with hh_def
    set a' : ↥(S' : Set α) := ⟨a, hSS' haS⟩
    set y' : ↥(S' : Set α) := ⟨y, hSS' hyS⟩
    set f : ↥(S' : Set α) → ℝ := fun v ↦ max (h v - h a') 0 with hf_def
    have hha_nonneg : 0 ≤ h a' := hh_def ▸ greenPotential_nonneg H S S' a a'
    have hf_B : ∀ v : ↥(S' : Set α), v.1 ∉ S → f v = 0 := fun v hv ↦ by
      have hv0 : h v = 0 := hh_def ▸ greenPotential_eq_zero_of_notMem H S S' a hv
      rw [hf_def]
      dsimp only
      rw [hv0]
      exact max_eq_right (by linarith)
    have hf_a : f a' = 0 := by simp [hf_def]
    have hdir0 : networkDirichlet G'.unitConductance f h = 0 :=
      (networkDirichlet_greenPotential H hD hinf hdeg hSS' hstep haS haR f hf_B).trans hf_a
    have hlip : ∀ u w : ↥(S' : Set α), (f u - f w) ^ 2 ≤ (f u - f w) * (h u - h w) := fun u w ↦ by
      rw [hf_def]
      exact lip_max_sub_sq (h u) (h w) (h a')
    have hE0 : networkEnergy G'.unitConductance f ≤ 0 := by
      calc networkEnergy G'.unitConductance f
          = (1 / 2 : ℝ) * ∑ u : ↥(S' : Set α), ∑ w : ↥(S' : Set α),
              (G'.unitConductance u w : ℝ) * (f u - f w) ^ 2 := networkEnergy_eq_half_sum_sq _ _
        _ ≤ (1 / 2 : ℝ) * ∑ u : ↥(S' : Set α), ∑ w : ↥(S' : Set α),
              (G'.unitConductance u w : ℝ) * ((f u - f w) * (h u - h w)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦
              mul_le_mul_of_nonneg_left (hlip u w) (NNReal.coe_nonneg _)) (by positivity)
        _ = networkDirichlet G'.unitConductance f h := by
            rw [networkDirichlet_def]
            exact congrArg ((1 / 2 : ℝ) * ·)
              (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
        _ = 0 := hdir0
    have hedge_eq : ∀ {u w : ↥(S' : Set α)}, G'.Adj u w → f u = f w :=
      fun hadj ↦ eq_of_networkEnergy_le_zero_of_adj hE0 hadj
    obtain ⟨u_in, v_out, p, _, hp_mem, hv_notS, hadj_uv⟩ :=
      exists_short_exit_walk H hinf S hyS hyR
    have hv_S' : v_out ∈ S' :=
      hstep u_in (hp_mem u_in p.end_mem_support).1 (hp_mem u_in p.end_mem_support).2 v_out hadj_uv
    have hwalk_const : ∀ {z₁ z₂ : α} (q : H.Walk z₁ z₂),
        (∀ z ∈ q.support, z ∈ S) → ∀ (hz₁ : z₁ ∈ S') (hz₂ : z₂ ∈ S'),
        f ⟨z₁, hz₁⟩ = f ⟨z₂, hz₂⟩ := by
      intro z₁ z₂ q
      induction q with
      | nil => exact fun _ _ _ ↦ rfl
      | @cons z₁ z_mid z₂ hadj_step q' ih =>
        intro hq hz₁ hz₂
        have hz_mid : z_mid ∈ S' := hSS' (hq z_mid (List.mem_cons_of_mem z₁ q'.start_mem_support))
        exact (hedge_eq (induce_adj.mpr hadj_step)).trans
          (ih (fun z hz ↦ hq z (List.mem_cons_of_mem z₁ hz)) hz_mid hz₂)
    have hfy0 : f y' = 0 :=
      ((hwalk_const p (fun z hz ↦ (hp_mem z hz).1) (hSS' hyS)
        (hSS' (hp_mem u_in p.end_mem_support).1)).trans
        (hedge_eq (induce_adj.mpr hadj_uv))).trans (hf_B ⟨v_out, hv_S'⟩ hv_notS)
    have hle_pot : h y' ≤ h a' := by
      rw [hf_def] at hfy0
      linarith [(le_max_left (h y' - h a') 0).trans hfy0.le]
    have hda_pos : (0 : ℝ) < (H.degree a : ℝ) :=
      Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf haR)
    rw [hh_def] at hle_pot
    dsimp [greenPotential, y', a'] at hle_pot
    rwa [ite_eq_left hyR, ite_eq_left haR, div_le_div_iff_of_pos_right hda_pos] at hle_pot
  · have hzero : (fun t : ℕ ↦ killedGraphProb H S t y a) = fun _ ↦ 0 :=
      funext fun t ↦ killedGraphProb_eq_zero_of_notMem_left H hyS t a
    rw [killedGreen, hzero, tsum_zero]
    exact hgaa_nonneg

/-- **Maximum-principle exit-time upper bound**: `(killedExitTime H S a).toReal` is at most
`D * |C₀ ∩ S| * R_box(a)`. -/
theorem killedExitTime_toReal_le_mul_inv_conductance {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    {S S' : Finset α} (hSS' : S ⊆ S')
    (hstep : ∀ u ∈ S, H.Reachable x₀ u → ∀ w, H.Adj u w → w ∈ S')
    {a : α} (haS : a ∈ S) (haR : H.Reachable x₀ a) :
    (killedExitTime H S a).toReal ≤
      (D : ℝ) * (({z : α | H.Reachable x₀ z} ∩ (S : Set α)).ncard : ℝ) *
        (effectiveConductance (H.induce (S' : Set α)).unitConductance
          {⟨a, hSS' haS⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹ := by
  classical
  rw [killedExitTime_toReal_eq_sum_killedGreen H hD hinf hdeg S haR]
  set R_box : ℝ := (effectiveConductance (H.induce (S' : Set α)).unitConductance
    {⟨a, hSS' haS⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹
  have hdiag := (killedGreen_diag_eq_mul_inv_conductance H hD hinf hdeg hSS' hstep haS haR).2
  have hda_pos : (0 : ℝ) < (H.degree a : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf haR)
  let S₀ : Finset α := S.filter (fun y ↦ H.Reachable x₀ y)
  have hsum_eq : ∑ y ∈ S, killedGreen H S a y = ∑ y ∈ S₀, killedGreen H S a y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyR : H.Reachable x₀ y
    · exact (ite_eq_left hyR).symm
    · have hzero : (fun t : ℕ ↦ killedGraphProb H S t a y) = fun _ ↦ 0 :=
        funext fun t ↦ killedGraphProb_eq_zero_of_not_reachable H haR hyR S t
      rw [ite_eq_right hyR, killedGreen, hzero, tsum_zero]
  have hterm_le : ∀ y ∈ S₀, killedGreen H S a y ≤ (D : ℝ) * R_box := by
    intro y hyS₀
    have hyR : H.Reachable x₀ y := (Finset.mem_filter.mp hyS₀).2
    have hdb : (H.degree a : ℝ) * killedGreen H S a y =
        (H.degree y : ℝ) * killedGreen H S y a := by
      rw [killedGreen, killedGreen, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun t ↦ killedGraphProb_detailed_balance H hinf S t haR hyR
    have hle1 := killedGreen_le_diag H hD hinf hdeg hSS' hstep haS haR hyR
    have hdy_le : (H.degree y : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (hdeg y hyR)
    have hgaa_nn : 0 ≤ killedGreen H S a a :=
      tsum_nonneg fun t ↦ killedGraphProb_nonneg H S t a a
    have hmul : (H.degree a : ℝ) * killedGreen H S a y ≤
        (H.degree a : ℝ) * ((D : ℝ) * R_box) := by
      calc (H.degree a : ℝ) * killedGreen H S a y
          = (H.degree y : ℝ) * killedGreen H S y a := hdb
        _ ≤ (H.degree y : ℝ) * killedGreen H S a a :=
            mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
        _ ≤ (D : ℝ) * killedGreen H S a a :=
            mul_le_mul_of_nonneg_right hdy_le hgaa_nn
        _ = (D : ℝ) * ((H.degree a : ℝ) * R_box) := by rw [hdiag]
        _ = (H.degree a : ℝ) * ((D : ℝ) * R_box) := by ring
    exact le_of_mul_le_mul_left hmul hda_pos
  have hncard : (S₀.card : ℝ) = (({z : α | H.Reachable x₀ z} ∩ (S : Set α)).ncard : ℝ) := by
    have hcoe : (S₀ : Set α) = {z : α | H.Reachable x₀ z} ∩ (S : Set α) := by
      ext z
      simp [S₀, Set.mem_inter_iff, and_comm]
    rw [← hcoe, Set.ncard_coe_finset]
  rw [hsum_eq]
  calc ∑ y ∈ S₀, killedGreen H S a y
      ≤ ∑ _y ∈ S₀, (D : ℝ) * R_box := Finset.sum_le_sum hterm_le
    _ = (S₀.card : ℝ) * ((D : ℝ) * R_box) := by simp
    _ = (D : ℝ) * (({z : α | H.Reachable x₀ z} ∩ (S : Set α)).ncard : ℝ) * R_box := by
        rw [hncard]
        ring

private theorem extended_green_energy_eq {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    {S S' S'' : Finset α} (hSS' : S ⊆ S') (hS'S'' : S' ⊆ S'')
    (hstep : ∀ u ∈ S, H.Reachable x₀ u → ∀ w, H.Adj u w → w ∈ S')
    {a : α} (haS : a ∈ S) (haR : H.Reachable x₀ a) :
    networkEnergy (H.induce (S'' : Set α)).unitConductance
      (fun v : ↥(S'' : Set α) ↦
        if hv : v.1 ∈ S' then
          (greenPotential H x₀ S S' a ⟨a, hSS' haS⟩)⁻¹ *
            greenPotential H x₀ S S' a ⟨v.1, hv⟩
        else 0) =
      effectiveConductance (H.induce (S' : Set α)).unitConductance
        {⟨a, hSS' haS⟩} {v : ↥(S' : Set α) | v.1 ∉ S} := by
  classical
  let h := greenPotential H x₀ S S' a
  let ha' : a ∈ S' := hSS' haS
  let Φ : ↥(S'' : Set α) → ℝ := fun v ↦
    if hv : v.1 ∈ S' then (h ⟨a, ha'⟩)⁻¹ * h ⟨v.1, hv⟩ else 0
  change networkEnergy (H.induce (S'' : Set α)).unitConductance Φ =
    effectiveConductance (H.induce (S' : Set α)).unitConductance
      {⟨a, ha'⟩} {v : ↥(S' : Set α) | v.1 ∉ S}
  set G' : SimpleGraph ↥(S' : Set α) := H.induce (S' : Set α)
  set G'' : SimpleGraph ↥(S'' : Set α) := H.induce (S'' : Set α)
  let a' : ↥(S' : Set α) := ⟨a, ha'⟩
  let φ : ↥(S' : Set α) → ℝ := (h a')⁻¹ • h
  have hdiag := killedGreen_diag_eq_mul_inv_conductance H hD hinf hdeg hSS' hstep haS haR
  have hda_pos : (0 : ℝ) < (H.degree a : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf haR)
  have hha_eq : h a' = killedGreen H S a a / (H.degree a : ℝ) := ite_eq_left haR
  have hha_inv : (h a')⁻¹ =
      effectiveConductance G'.unitConductance {a'} {v : ↥(S' : Set α) | v.1 ∉ S} := by
    rw [hha_eq, hdiag.2, mul_div_cancel_left₀ _ hda_pos.ne', inv_inv]
  have hdir_h : networkDirichlet G'.unitConductance h h = h a' :=
    networkDirichlet_greenPotential H hD hinf hdeg hSS' hstep haS haR h
      (fun v hv ↦ greenPotential_eq_zero_of_notMem H S S' a hv)
  have hEφ : networkEnergy G'.unitConductance φ = (h a')⁻¹ := by
    have hha_pos : 0 < h a' := inv_pos.mp (hha_inv.symm ▸ hdiag.1)
    rw [networkEnergy_def, networkDirichlet_smul_left, networkDirichlet_smul_right, hdir_h]
    field_simp [hha_pos.ne']
  rw [← hha_inv, ← hEφ, networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
  congr 1
  let emb : ↥(S' : Set α) ↪ ↥(S'' : Set α) :=
    ⟨fun v ↦ ⟨v.1, hS'S'' v.2⟩, fun v₁ v₂ heq ↦ Subtype.ext (Subtype.mk.inj heq)⟩
  have hΦ_zero : ∀ u : ↥(S'' : Set α), (u.1 ∉ S ∨ ¬ H.Reachable x₀ u.1) → Φ u = 0 := by
    intro u hu
    dsimp [Φ, h]
    split_ifs with hu'
    · rcases hu with huS | huR
      · rw [greenPotential_eq_zero_of_notMem H S S' a (v := ⟨u.1, hu'⟩) huS, mul_zero]
      · rw [show greenPotential H x₀ S S' a ⟨u.1, hu'⟩ = 0 from ite_eq_right huR, mul_zero]
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hadj_iff : G''.Adj (emb u) (emb w) ↔ G'.Adj u w := by simp [G'', G', emb]
      have hΦu : Φ (emb u) = φ u := dite_eq_left u.2
      have hΦw : Φ (emb w) = φ w := dite_eq_left w.2
      rw [hΦu, hΦw]
      by_cases hadj : G'.Adj u w
      · rw [unitConductance_of_adj (hadj_iff.mpr hadj), unitConductance_of_adj hadj]
      · rw [unitConductance_of_not_adj (fun h' ↦ hadj (hadj_iff.mp h')),
          unitConductance_of_not_adj hadj]
    · intro w _ hw_not
      have hw_notS' : w.1 ∉ S' := fun hw' ↦
        hw_not (Finset.mem_map.mpr ⟨⟨w.1, hw'⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      have hw_notS : w.1 ∉ S := fun hwS ↦ hw_notS' (hSS' hwS)
      rw [hΦ_zero w (Or.inl hw_notS)]
      by_cases hadj : H.Adj (emb u).1 w.1
      · have hu_bad : u.1 ∉ S ∨ ¬ H.Reachable x₀ u.1 := by
          by_contra hgood
          push Not at hgood
          exact hw_notS' (hstep u.1 hgood.1 hgood.2 w.1 hadj)
        rw [hΦ_zero (emb u) hu_bad, sub_self, sq, mul_zero, mul_zero]
      · have hadj'' : ¬ G''.Adj (emb u) w := fun h' ↦ hadj (induce_adj.mp h')
        rw [unitConductance_of_not_adj hadj'', NNReal.coe_zero, zero_mul]
  · intro u _ hu_not
    have hu_notS' : u.1 ∉ S' := fun hu' ↦
      hu_not (Finset.mem_map.mpr ⟨⟨u.1, hu'⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    have hu_notS : u.1 ∉ S := fun huS ↦ hu_notS' (hSS' huS)
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [hΦ_zero u (Or.inl hu_notS)]
    by_cases hadj : H.Adj u.1 w.1
    · have hw_bad : w.1 ∉ S ∨ ¬ H.Reachable x₀ w.1 := by
        by_contra hgood
        push Not at hgood
        exact hu_notS' (hstep w.1 hgood.1 hgood.2 u.1 hadj.symm)
      rw [hΦ_zero w hw_bad, sub_self, sq, mul_zero, mul_zero]
    · have hadj'' : ¬ G''.Adj u w := fun h' ↦ hadj (induce_adj.mp h')
      rw [unitConductance_of_not_adj hadj'', NNReal.coe_zero, zero_mul]

/-- **Point-to-point resistance lower bound on exit time**: if every `y ∈ C₀ ∩ S_in` (`S_in ⊆ S`)
has effective resistance at most `(1 / 4) * R_box(x₀)` from `x₀` in some induced finite box
`S'' ⊇ S'`, then `(killedExitTime H S x₀).toReal ≥ (1 / 2) * |C₀ ∩ S_in| * R_box(x₀)`. -/
theorem killedExitTime_toReal_ge_of_point_resistance {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    {S_in S S' : Finset α} (hSinS : S_in ⊆ S) (hSS' : S ⊆ S')
    (hstep : ∀ u ∈ S, H.Reachable x₀ u → ∀ w, H.Adj u w → w ∈ S')
    (hx₀S : x₀ ∈ S)
    (hp2p : ∀ (y : α) (hySin : y ∈ S_in), H.Reachable x₀ y →
      ∃ (S'' : Finset α) (hS'S'' : S' ⊆ S''),
        (H.induce (S'' : Set α)).Reachable ⟨x₀, hS'S'' (hSS' hx₀S)⟩
          ⟨y, hS'S'' (hSS' (hSinS hySin))⟩ ∧
        effectiveResistance (H.induce (S'' : Set α)).unitConductance
          ⟨x₀, hS'S'' (hSS' hx₀S)⟩ ⟨y, hS'S'' (hSS' (hSinS hySin))⟩ ≤
          (1 / 4 : ℝ) *
            (effectiveConductance (H.induce (S' : Set α)).unitConductance
              {⟨x₀, hSS' hx₀S⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹) :
    (1 / 2 : ℝ) * (({z : α | H.Reachable x₀ z} ∩ (S_in : Set α)).ncard : ℝ) *
      (effectiveConductance (H.induce (S' : Set α)).unitConductance
        {⟨x₀, hSS' hx₀S⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹ ≤
      (killedExitTime H S x₀).toReal := by
  classical
  have hx₀R : H.Reachable x₀ x₀ := Reachable.refl x₀
  rw [killedExitTime_toReal_eq_sum_killedGreen H hD hinf hdeg S hx₀R]
  set C_box : ℝ := effectiveConductance (H.induce (S' : Set α)).unitConductance
    {⟨x₀, hSS' hx₀S⟩} {v : ↥(S' : Set α) | v.1 ∉ S}
  set R_box : ℝ := C_box⁻¹
  have hdiag := killedGreen_diag_eq_mul_inv_conductance H hD hinf hdeg hSS' hstep hx₀S hx₀R
  have hC_pos : 0 < C_box := hdiag.1
  have hR_pos : 0 < R_box := inv_pos.mpr hC_pos
  have hdx₀_pos : (0 : ℝ) < (H.degree x₀ : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf hx₀R)
  set h := greenPotential H x₀ S S' x₀ with hh_def
  have hhx₀ : h ⟨x₀, hSS' hx₀S⟩ = R_box := by
    rw [hh_def]
    dsimp [greenPotential]
    rw [ite_eq_left hx₀R, hdiag.2, mul_div_cancel_left₀ _ hdx₀_pos.ne']
  let M₀ : Finset α := S_in.filter (fun y ↦ H.Reachable x₀ y)
  have hM₀_sub : M₀ ⊆ S := (Finset.filter_subset _ S_in).trans hSinS
  have hterm_ge : ∀ y ∈ M₀, (1 / 2 : ℝ) * R_box ≤ killedGreen H S x₀ y := by
    intro y hyM₀
    obtain ⟨hySin, hyR⟩ := Finset.mem_filter.mp hyM₀
    obtain ⟨S'', hS'S'', hreach'', hres_le⟩ := hp2p y hySin hyR
    let x₀'' : ↥(S'' : Set α) := ⟨x₀, hS'S'' (hSS' hx₀S)⟩
    let y'' : ↥(S'' : Set α) := ⟨y, hS'S'' (hSS' (hSinS hySin))⟩
    let Φ : ↥(S'' : Set α) → ℝ := fun v ↦
      if hv : v.1 ∈ S' then (h ⟨x₀, hSS' hx₀S⟩)⁻¹ * h ⟨v.1, hv⟩ else 0
    have hEΦ : networkEnergy (H.induce (S'' : Set α)).unitConductance Φ = C_box := by
      have hext := extended_green_energy_eq H hD hinf hdeg hSS' hS'S'' hstep hx₀S hx₀R
      simpa only [Φ, ← hh_def] using hext
    have hΦx₀ : Φ x₀'' = 1 := by
      dsimp [Φ, x₀'']
      rw [dite_eq_left (hSS' hx₀S), hhx₀, inv_mul_cancel₀ hR_pos.ne']
    have hΦy : Φ y'' = R_box⁻¹ * (killedGreen H S y x₀ / (H.degree x₀ : ℝ)) := by
      dsimp [Φ, y'']
      rw [dite_eq_left (hSS' (hSinS hySin)), hhx₀]
      congr 1
      rw [hh_def]
      dsimp [greenPotential]
      exact ite_eq_left hyR
    have hdrop_sq : (1 - Φ y'') ^ 2 ≤ 1 / 4 := by
      have hd := sq_sub_le_networkEnergy_mul_effectiveResistance
        (H.induce (S'' : Set α)) hreach'' Φ
      rw [hΦx₀, hEΦ] at hd
      calc (1 - Φ y'') ^ 2
          ≤ C_box * ((1 / 4 : ℝ) * R_box) :=
            hd.trans (mul_le_mul_of_nonneg_left hres_le hC_pos.le)
        _ = 1 / 4 := by
            change C_box * ((1 / 4 : ℝ) * C_box⁻¹) = 1 / 4
            field_simp [hC_pos.ne']
    have hΦy_ge : (1 / 2 : ℝ) ≤ Φ y'' := by
      have habs : |1 - Φ y''| ≤ 1 / 2 := by
        nlinarith [sq_abs (1 - Φ y''), abs_nonneg (1 - Φ y'')]
      linarith [(abs_le.mp habs).2]
    have hgyx₀_ge : (1 / 2 : ℝ) * R_box * (H.degree x₀ : ℝ) ≤ killedGreen H S y x₀ := by
      rw [hΦy] at hΦy_ge
      have hm1 := mul_le_mul_of_nonneg_left hΦy_ge hR_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at hm1
      have hm2 := mul_le_mul_of_nonneg_right hm1 hdx₀_pos.le
      rwa [div_mul_cancel₀ _ hdx₀_pos.ne', mul_comm R_box (1 / 2 : ℝ)] at hm2
    have hdb : (H.degree x₀ : ℝ) * killedGreen H S x₀ y =
        (H.degree y : ℝ) * killedGreen H S y x₀ := by
      rw [killedGreen, killedGreen, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun t ↦ killedGraphProb_detailed_balance H hinf S t hx₀R hyR
    have hdy_ge : (1 : ℝ) ≤ (H.degree y : ℝ) :=
      Nat.one_le_cast.mpr (degree_pos_of_reachable_infinite H hinf hyR)
    have hgyx₀_nn : 0 ≤ killedGreen H S y x₀ :=
      tsum_nonneg fun t ↦ killedGraphProb_nonneg H S t y x₀
    have hmul_db : (H.degree x₀ : ℝ) * ((1 / 2 : ℝ) * R_box) ≤
        (H.degree x₀ : ℝ) * killedGreen H S x₀ y := by
      calc (H.degree x₀ : ℝ) * ((1 / 2 : ℝ) * R_box)
          = (1 / 2 : ℝ) * R_box * (H.degree x₀ : ℝ) := by ring
        _ ≤ 1 * killedGreen H S y x₀ := by linarith
        _ ≤ (H.degree y : ℝ) * killedGreen H S y x₀ :=
            mul_le_mul_of_nonneg_right hdy_ge hgyx₀_nn
        _ = (H.degree x₀ : ℝ) * killedGreen H S x₀ y := hdb.symm
    exact le_of_mul_le_mul_left hmul_db hdx₀_pos
  have hncard : (M₀.card : ℝ) = (({z : α | H.Reachable x₀ z} ∩ (S_in : Set α)).ncard : ℝ) := by
    have hcoe : (M₀ : Set α) = {z : α | H.Reachable x₀ z} ∩ (S_in : Set α) := by
      ext z
      simp [M₀, Set.mem_inter_iff, and_comm]
    rw [← hcoe, Set.ncard_coe_finset]
  calc (1 / 2 : ℝ) * (({z : α | H.Reachable x₀ z} ∩ (S_in : Set α)).ncard : ℝ) * R_box
      = (M₀.card : ℝ) * ((1 / 2 : ℝ) * R_box) := by
        rw [hncard]
        ring
    _ = ∑ _y ∈ M₀, (1 / 2 : ℝ) * R_box := by simp
    _ ≤ ∑ y ∈ M₀, killedGreen H S x₀ y := Finset.sum_le_sum hterm_ge
    _ ≤ ∑ y ∈ S, killedGreen H S x₀ y :=
        Finset.sum_le_sum_of_subset_of_nonneg hM₀_sub
          (fun y _ _ ↦ tsum_nonneg fun t ↦ killedGraphProb_nonneg H S t x₀ y)

omit [DecidableEq α] in
/-- **Shifted-center box resistance bound**: for every `z ∈ C₀ ∩ S` connected to `x₀` in
some `S'' ⊇ S'`, `R_box(z) ≤ 2 * (R_eff(H[S'']; x₀, z) + R_box(x₀))`. -/
theorem inv_conductance_le_two_mul_add {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    {S S' S'' : Finset α} (hSS' : S ⊆ S') (hS'S'' : S' ⊆ S'')
    (hstep : ∀ u ∈ S, H.Reachable x₀ u → ∀ w, H.Adj u w → w ∈ S')
    (hx₀S : x₀ ∈ S) {z : α} (hzS : z ∈ S) (hzR : H.Reachable x₀ z)
    (hreach'' : (H.induce (S'' : Set α)).Reachable
      ⟨x₀, hS'S'' (hSS' hx₀S)⟩ ⟨z, hS'S'' (hSS' hzS)⟩) :
    (effectiveConductance (H.induce (S' : Set α)).unitConductance
      {⟨z, hSS' hzS⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹ ≤
      2 * (effectiveResistance (H.induce (S'' : Set α)).unitConductance
        ⟨x₀, hS'S'' (hSS' hx₀S)⟩ ⟨z, hS'S'' (hSS' hzS)⟩ +
        (effectiveConductance (H.induce (S' : Set α)).unitConductance
          {⟨x₀, hSS' hx₀S⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹) := by
  classical
  set G' : SimpleGraph ↥(S' : Set α) := H.induce (S' : Set α)
  set B : Set ↥(S' : Set α) := {v | v.1 ∉ S}
  set C_z : ℝ := effectiveConductance G'.unitConductance {⟨z, hSS' hzS⟩} B
  set R_box : ℝ := (effectiveConductance G'.unitConductance {⟨x₀, hSS' hx₀S⟩} B)⁻¹
  set R_xz : ℝ := effectiveResistance (H.induce (S'' : Set α)).unitConductance
    ⟨x₀, hS'S'' (hSS' hx₀S)⟩ ⟨z, hS'S'' (hSS' hzS)⟩
  have hC₀_pos : 0 < effectiveConductance G'.unitConductance {⟨x₀, hSS' hx₀S⟩} B :=
    (killedGreen_diag_eq_mul_inv_conductance H hD hinf hdeg hSS' hstep hx₀S (Reachable.refl x₀)).1
  have hR₀_pos : 0 < R_box := inv_pos.mpr hC₀_pos
  have hCz_pos : 0 < C_z :=
    (killedGreen_diag_eq_mul_inv_conductance H hD hinf hdeg hSS' hstep hzS hzR).1
  set hz := greenPotential H x₀ S S' z with hhz_def
  let Φ_z : ↥(S'' : Set α) → ℝ := fun v ↦
    if hv : v.1 ∈ S' then (hz ⟨z, hSS' hzS⟩)⁻¹ * hz ⟨v.1, hv⟩ else 0
  have hEΦ_z : networkEnergy (H.induce (S'' : Set α)).unitConductance Φ_z = C_z := by
    have hext := extended_green_energy_eq H hD hinf hdeg hSS' hS'S'' hstep hzS hzR
    simpa only [Φ_z, ← hhz_def] using hext
  have hdz_pos : (0 : ℝ) < (H.degree z : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf hzR)
  have hhz_pos : 0 < hz ⟨z, hSS' hzS⟩ := by
    rw [hhz_def]
    dsimp [greenPotential]
    rw [ite_eq_left hzR,
      (killedGreen_diag_eq_mul_inv_conductance H hD hinf hdeg hSS' hstep hzS hzR).2,
      mul_div_cancel_left₀ _ hdz_pos.ne']
    exact inv_pos.mpr hCz_pos
  let x₀'' : ↥(S'' : Set α) := ⟨x₀, hS'S'' (hSS' hx₀S)⟩
  let z'' : ↥(S'' : Set α) := ⟨z, hS'S'' (hSS' hzS)⟩
  have hΦzz : Φ_z z'' = 1 := by
    dsimp [Φ_z, z'']
    rw [dite_eq_left (hSS' hzS), inv_mul_cancel₀ hhz_pos.ne']
  have hΦx₀_sq : (Φ_z x₀'') ^ 2 ≤ C_z * R_box := by
    let φ_z : ↥(S' : Set α) → ℝ := fun v ↦ (hz ⟨z, hSS' hzS⟩)⁻¹ * hz v
    have hΦx₀_eq : Φ_z x₀'' = φ_z ⟨x₀, hSS' hx₀S⟩ := dite_eq_left (hSS' hx₀S)
    have hEφ_z : networkEnergy G'.unitConductance φ_z = C_z := by
      have hext := extended_green_energy_eq H hD hinf hdeg hSS' (Finset.Subset.refl S') hstep hzS
        hzR
      have hfun : (fun v : ↥(S' : Set α) ↦
          if hv : v.1 ∈ S' then
            (greenPotential H x₀ S S' z ⟨z, hSS' hzS⟩)⁻¹ *
              greenPotential H x₀ S S' z ⟨v.1, hv⟩
          else 0) = φ_z :=
        funext fun v ↦ by rw [dite_eq_left (Finset.mem_coe.mp v.2), ← hhz_def]
      simpa only [hfun, G', C_z, B] using hext
    have hle_c := sq_mul_conductance_le_networkEnergy G' (x := ⟨x₀, hSS' hx₀S⟩) (B := B)
      (f := φ_z) (fun b hb ↦ by simp [φ_z, hhz_def, greenPotential_eq_zero_of_notMem H S S' z hb])
    rw [hEφ_z] at hle_c
    have hm := mul_le_mul_of_nonneg_right hle_c hR₀_pos.le
    have hCR : effectiveConductance G'.unitConductance {⟨x₀, hSS' hx₀S⟩} B * R_box = 1 :=
      mul_inv_cancel₀ hC₀_pos.ne'
    rwa [← hΦx₀_eq, mul_assoc, hCR, mul_one] at hm
  have hdrop_sq : (1 - Φ_z x₀'') ^ 2 ≤ C_z * R_xz := by
    have hd := sq_sub_le_networkEnergy_mul_effectiveResistance
      (H.induce (S'' : Set α)) hreach'' Φ_z
    rwa [hΦzz, hEΦ_z, show (Φ_z x₀'' - 1) ^ 2 = (1 - Φ_z x₀'') ^ 2 by ring] at hd
  have hone_le : 1 ≤ 2 * (C_z * R_xz + C_z * R_box) := by
    have hcs : 1 ≤ 2 * ((1 - Φ_z x₀'') ^ 2 + (Φ_z x₀'') ^ 2) := by
      nlinarith [sq_nonneg ((1 - Φ_z x₀'') - Φ_z x₀'')]
    linarith
  have hm := mul_le_mul_of_nonneg_left hone_le (inv_nonneg.mpr hCz_pos.le)
  rw [mul_one] at hm
  have hsimp : C_z⁻¹ * (2 * (C_z * R_xz + C_z * R_box)) = 2 * (R_xz + R_box) := by
    field_simp [hCz_pos.ne']
  linarith

end GreenDirichletVariational

end PaperLib.ProbabilityTheory
