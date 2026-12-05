module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Probability.MarkovChain.PositiveRecurrence
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Continuous-Time Kelly–Whittle Networks: Rates, Traffic, Balance, and Norton Aggregation

Continuous-time open and closed Kelly–Whittle queueing networks on `Fin J → ℕ` with state-dependent
weights (`ψ`, `φ`), row-stochastic routing matrices (`P`), traffic equations, product-form
stationary and Palm weights, station-local and global balance, and Norton level aggregation.

## Main declarations

* `ProbabilityTheory.kwOpenRate`, `ProbabilityTheory.kwClosedRate`: open (`Fin (J + 1)`) and
  closed (`Fin J`) Kelly–Whittle off-diagonal transition rates.
* `ProbabilityTheory.IsKellyTrafficSolution`, `ProbabilityTheory.kwSubRoutingMatrix`,
  `ProbabilityTheory.existsUnique_isKellyTrafficSolution`,
  `ProbabilityTheory.isKellyTrafficSolution_pos`,
  `ProbabilityTheory.sum_mul_exit_eq_one_sub_zero_zero`,
  `ProbabilityTheory.IsClosedTrafficSolution`,
  `ProbabilityTheory.exists_pos_isClosedTrafficSolution`: traffic equations, existence and
  positivity via `PositiveRecurrence.lean`, signed uniqueness via `‖P_sub^(J+1)‖_∞ < 1`, and
  outside-flux conservation.
* `ProbabilityTheory.kwStatWeight`, `ProbabilityTheory.kwPalmWeight`,
  `ProbabilityTheory.kwOpenRate_station_local_balance`,
  `ProbabilityTheory.kwOpenRate_outside_local_balance`,
  `ProbabilityTheory.kwOpenRate_global_balance`,
  `ProbabilityTheory.kwClosedRate_station_local_balance`,
  `ProbabilityTheory.kwClosedRate_global_balance`: stationary/Palm weights and balance equations.
* `ProbabilityTheory.kwLevelFinset`, `ProbabilityTheory.mem_kwLevelFinset`,
  `ProbabilityTheory.kwNormConst`, `ProbabilityTheory.sum_kwStatWeight_kwLevelFinset`,
  `ProbabilityTheory.kwOpenRate_norton_upward_flux`,
  `ProbabilityTheory.kwOpenRate_norton_downward_flux`,
  `ProbabilityTheory.kwOpenRate_norton_conditional_arrival_flux`,
  `ProbabilityTheory.kwOpenRate_norton_conditional_departure_flux`: normalizing constants and
  Norton level aggregation.
-/

@[expose] public section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology
namespace ProbabilityTheory

section TupleHelpers
private abbrev e1 {J : ℕ} (i : Fin J) : Fin J → ℕ := Pi.single i 1

private lemma add_e1_inj {J : ℕ} (n : Fin J → ℕ) {i j : Fin J} (h : n + e1 i = n + e1 j) :
    i = j := by have hi := congr_fun (add_left_cancel h) i; by_contra hij; simp [e1, hij] at hi

private lemma add_e1_ne_self {J : ℕ} (n : Fin J → ℕ) (j : Fin J) : n + e1 j ≠ n := fun h ↦ by
  have hj := congr_fun h j; simp [e1] at hj

private lemma sub_e1_add_e1 {J : ℕ} {n : Fin J → ℕ} {i : Fin J} (hi : 0 < n i) :
    n - e1 i + e1 i = n := by
  ext k; by_cases hki : k = i; · subst hki; simp [e1]; omega
  · simp [e1, hki]

private lemma add_e1_sub_e1 {J : ℕ} (n : Fin J → ℕ) (i : Fin J) : n + e1 i - e1 i = n := by
  ext k; by_cases hki : k = i <;> simp [e1, hki]

private lemma sum_add_e1 {J : ℕ} (n : Fin J → ℕ) (j : Fin J) :
    ∑ k : Fin J, (n + e1 j) k = (∑ k : Fin J, n k) + 1 := by
  change ∑ k : Fin J, (n k + e1 j k) = _; rw [sum_add_distrib, Finset.sum_pi_single']; simp

private lemma pair_add_e1_uniq {J : ℕ} (m : Fin J → ℕ) {i j a b : Fin J} (hab : a ≠ b)
    (heq : m + e1 j + e1 a = m + e1 i + e1 b) : a = i ∧ b = j := by
  have hc : e1 j + e1 a = e1 i + e1 b := add_left_cancel (by rwa [← add_assoc, ← add_assoc])
  have hai : a = i := by
    by_contra hne; have ha := congr_fun hc a
    by_cases haj : a = j
    · subst haj; have hi := congr_fun hc i; simp [e1, Ne.symm hne] at hi
      have hbi : b = i := by omega
      subst hbi; have hj := congr_fun hc a; simp [e1, hne] at hj
    · simp [e1, hne, haj, hab.symm] at ha
  subst hai
  have hb : e1 b = e1 j :=
    add_left_cancel (a := e1 a) (by simpa only [add_comm (e1 j)] using hc.symm)
  exact ⟨rfl, add_e1_inj m (congrArg (m + ·) hb)⟩

private lemma prod_pow_add_e1 {R : Type*} [CommMonoid R] {J : ℕ} (a : Fin J → R)
    (n : Fin J → ℕ) (j : Fin J) :
    ∏ k : Fin J, a k ^ (n + e1 j) k = a j * ∏ k : Fin J, a k ^ n k := by
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
  congr 1
  · change a j ^ (n j + e1 j j) = _; simp [e1, pow_succ']
  · refine prod_congr rfl fun k hk ↦ ?_
    change a k ^ (n k + e1 j k) = _; simp [e1, ne_of_mem_erase hk]

private lemma sum_erase_comm {J : ℕ} (f : Fin J → Fin J → ℝ) :
    ∑ i : Fin J, ∑ j ∈ univ.erase i, f i j = ∑ j : Fin J, ∑ i ∈ univ.erase j, f i j := by
  have h1 : ∀ i : Fin J, ∑ j ∈ univ.erase i, f i j = ∑ j : Fin J, if j ≠ i then f i j else 0 :=
    fun i ↦ by rw [← sum_filter]; congr 1; ext j; simp
  have h2 : ∀ j : Fin J, ∑ i ∈ univ.erase j, f i j = ∑ i : Fin J, if j ≠ i then f i j else 0 :=
    fun j ↦ by rw [← sum_filter]; congr 1; ext i; simp [ne_comm]
  simp_rw [h1, h2]; exact Finset.sum_comm

private lemma hasSum_of_ite_eq {α : Type*} [DecidableEq α] (a : α) (v : ℝ) (f : α → ℝ)
    (hf : ∀ x, f x = if x = a then v else 0) : HasSum f v := by
  rw [show f = fun x ↦ if x = a then v else 0 from funext hf]; exact hasSum_ite_eq a v

private lemma eq_sub_e1_add_e1 {J : ℕ} {m n : Fin J → ℕ} {i j : Fin J}
    (hnj : 0 < n j) (heq : m + e1 j = n + e1 i) : m = n - e1 j + e1 i := by
  ext k; have hk := congr_fun heq k
  by_cases hkj : k = j <;> by_cases hki : k = i
  · subst hkj; subst hki; simp [e1] at hk ⊢; omega
  · subst hkj; simp [e1, hki] at hk ⊢; omega
  · subst hki; simp [e1, hkj] at hk ⊢; omega
  · simp [e1, hkj, hki] at hk ⊢; omega

private lemma sum_transfer_eval {J : ℕ} (c : Fin J → Fin J → (Fin J → ℕ) → ℝ)
    (m : Fin J → ℕ) {i j : Fin J} (hij : i ≠ j) :
    ∑ a : Fin J, ∑ b ∈ univ.erase a,
      (if 0 < (m + e1 i) a ∧ m + e1 j + e1 a = m + e1 i + e1 b then
        c a b (m + e1 i - e1 a) else 0) = c i j m := by
  rw [Fintype.sum_eq_single i fun a hai ↦ sum_eq_zero fun b hb ↦ ite_eq_right fun ⟨_, heq⟩ ↦
    hai (pair_add_e1_uniq m (ne_of_mem_erase hb).symm heq).1]
  rw [sum_eq_single j (fun b hb hbj ↦ ite_eq_right fun ⟨_, heq⟩ ↦
      hbj (pair_add_e1_uniq m (ne_of_mem_erase hb).symm heq).2)
    (fun hmem ↦ (hmem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)).elim)]
  have hpos : 0 < (m + e1 i) i := by change 0 < m i + e1 i i; simp [e1]
  rw [ite_eq_left ⟨hpos, add_right_comm m _ _⟩, add_e1_sub_e1]
end TupleHelpers

/-! ### 1. Open and closed Kelly–Whittle transition rates -/

section TransitionRates
variable {J : ℕ}
/-- Continuous-time off-diagonal transition rate $q(n, n')$ of an open Kelly–Whittle network with
`J` stations (`0` = outside, `j.succ` = station `j : Fin J`), routing matrix `P`, service rates
`mu`, and state-modulation weights `psi`, `phi`. -/
noncomputable def kwOpenRate (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) (mu : Fin (J + 1) → ℝ)
    (psi phi : (Fin J → ℕ) → ℝ) (n n' : Fin J → ℕ) : ℝ :=
  (∑ j : Fin J, if n' = n + (Pi.single j 1 : Fin J → ℕ) then
      mu 0 * P 0 j.succ * (psi n / phi n) else 0) +
    (∑ i : Fin J, if n = n' + (Pi.single i 1 : Fin J → ℕ) then
      mu i.succ * P i.succ 0 * (psi n' / phi n) else 0) +
    ∑ i : Fin J, ∑ j ∈ univ.erase i,
      if 0 < n i ∧ n' + (Pi.single i 1 : Fin J → ℕ) = n + (Pi.single j 1 : Fin J → ℕ) then
        mu i.succ * P i.succ j.succ * (psi (n - (Pi.single i 1 : Fin J → ℕ)) / phi n) else 0

lemma kwOpenRate_def (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) (mu : Fin (J + 1) → ℝ)
    (psi phi : (Fin J → ℕ) → ℝ) (n n' : Fin J → ℕ) :
    kwOpenRate P mu psi phi n n' =
      (∑ j : Fin J, if n' = n + (Pi.single j 1 : Fin J → ℕ) then
        mu 0 * P 0 j.succ * (psi n / phi n) else 0) +
      (∑ i : Fin J, if n = n' + (Pi.single i 1 : Fin J → ℕ) then
        mu i.succ * P i.succ 0 * (psi n' / phi n) else 0) +
      ∑ i : Fin J, ∑ j ∈ univ.erase i,
        if 0 < n i ∧ n' + (Pi.single i 1 : Fin J → ℕ) = n + (Pi.single j 1 : Fin J → ℕ) then
          mu i.succ * P i.succ j.succ * (psi (n - (Pi.single i 1 : Fin J → ℕ)) / phi n)
        else 0 := rfl

@[simp, grind =] lemma kwOpenRate_self (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ)
    (mu : Fin (J + 1) → ℝ) (psi phi : (Fin J → ℕ) → ℝ) (n : Fin J → ℕ) :
    kwOpenRate P mu psi phi n n = 0 := by
  rw [kwOpenRate_def]
  have h1 : ∀ j : Fin J, n ≠ n + e1 j := fun j h ↦ add_e1_ne_self n j h.symm
  rw [sum_eq_zero fun j _ ↦ ite_eq_right (h1 j), sum_eq_zero fun i _ ↦ ite_eq_right (h1 i),
    zero_add, zero_add]
  exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦
    ite_eq_right fun h ↦ ne_of_mem_erase hj (add_e1_inj n h.2).symm

@[simp, grind =] lemma kwOpenRate_arrival (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ)
    (mu : Fin (J + 1) → ℝ) (psi phi : (Fin J → ℕ) → ℝ) (n : Fin J → ℕ) (j : Fin J) :
    kwOpenRate P mu psi phi n (n + (Pi.single j 1 : Fin J → ℕ)) =
      mu 0 * P 0 j.succ * (psi n / phi n) := by
  rw [kwOpenRate_def]
  have h1 : (∑ k : Fin J, if n + e1 j = n + e1 k then mu 0 * P 0 k.succ * (psi n / phi n)
      else 0) = mu 0 * P 0 j.succ * (psi n / phi n) := by
    rw [Fintype.sum_eq_single j (fun k hkj ↦ ite_eq_right fun heq ↦ hkj (add_e1_inj n heq).symm),
      ite_eq_left rfl]
  have h2 : (∑ i : Fin J, if n = n + e1 j + e1 i then
      mu i.succ * P i.succ 0 * (psi (n + e1 j) / phi n) else 0) = 0 :=
    sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ by
      have hs := congr_arg (fun f ↦ ∑ k : Fin J, f k) h; rw [sum_add_e1, sum_add_e1] at hs; omega
  have h3 : (∑ i : Fin J, ∑ k ∈ univ.erase i, if 0 < n i ∧ n + e1 j + e1 i = n + e1 k then
      mu i.succ * P i.succ k.succ * (psi (n - e1 i) / phi n) else 0) = 0 :=
    sum_eq_zero fun i _ ↦ sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨_, h⟩ ↦ by
      have hs := congr_arg (fun f ↦ ∑ m : Fin J, f m) h
      rw [sum_add_e1, sum_add_e1, sum_add_e1] at hs; omega
  rw [h1, h2, h3, add_zero, add_zero]

@[simp, grind =] lemma kwOpenRate_departure (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ)
    (mu : Fin (J + 1) → ℝ) (psi phi : (Fin J → ℕ) → ℝ) (n' : Fin J → ℕ) (i : Fin J) :
    kwOpenRate P mu psi phi (n' + (Pi.single i 1 : Fin J → ℕ)) n' =
      mu i.succ * P i.succ 0 * (psi n' / phi (n' + (Pi.single i 1 : Fin J → ℕ))) := by
  rw [kwOpenRate_def]
  have h1 : (∑ j : Fin J, if n' = n' + e1 i + e1 j then
      mu 0 * P 0 j.succ * (psi (n' + e1 i) / phi (n' + e1 i)) else 0) = 0 :=
    sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ by
      have hs := congr_arg (fun f ↦ ∑ k : Fin J, f k) h; rw [sum_add_e1, sum_add_e1] at hs; omega
  have h2 : (∑ k : Fin J, if n' + e1 i = n' + e1 k then
      mu k.succ * P k.succ 0 * (psi n' / phi (n' + e1 i)) else 0) =
      mu i.succ * P i.succ 0 * (psi n' / phi (n' + e1 i)) := by
    rw [Fintype.sum_eq_single i (fun k hki ↦ ite_eq_right fun heq ↦ hki (add_e1_inj n' heq).symm),
      ite_eq_left rfl]
  have h3 : (∑ k : Fin J, ∑ j ∈ univ.erase k, if 0 < (n' + e1 i) k ∧ n' + e1 k = n' + e1 i + e1 j
      then mu k.succ * P k.succ j.succ * (psi (n' + e1 i - e1 k) / phi (n' + e1 i)) else 0) = 0 :=
    sum_eq_zero fun k _ ↦ sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨_, h⟩ ↦ by
      have hs := congr_arg (fun f ↦ ∑ m : Fin J, f m) h
      rw [sum_add_e1, sum_add_e1, sum_add_e1] at hs; omega
  rw [h1, h2, h3, zero_add, add_zero]

/-- Internal routing transition rate from `m + Pi.single i 1` to `m + Pi.single j 1` (`i ≠ j`). -/
lemma kwOpenRate_transfer (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) (mu : Fin (J + 1) → ℝ)
    (psi phi : (Fin J → ℕ) → ℝ) (m : Fin J → ℕ) {i j : Fin J} (hij : i ≠ j) :
    kwOpenRate P mu psi phi (m + (Pi.single i 1 : Fin J → ℕ)) (m + (Pi.single j 1 : Fin J → ℕ)) =
      mu i.succ * P i.succ j.succ * (psi m / phi (m + (Pi.single i 1 : Fin J → ℕ))) := by
  rw [kwOpenRate_def]
  have h1 : (∑ k : Fin J, if m + e1 j = m + e1 i + e1 k then
      mu 0 * P 0 k.succ * (psi (m + e1 i) / phi (m + e1 i)) else 0) = 0 :=
    sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ by
      have hs := congr_arg (fun f ↦ ∑ r : Fin J, f r) h
      rw [sum_add_e1, sum_add_e1, sum_add_e1] at hs; omega
  have h2 : (∑ k : Fin J, if m + e1 i = m + e1 j + e1 k then
      mu k.succ * P k.succ 0 * (psi (m + e1 j) / phi (m + e1 i)) else 0) = 0 :=
    sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ by
      have hs := congr_arg (fun f ↦ ∑ r : Fin J, f r) h
      rw [sum_add_e1, sum_add_e1, sum_add_e1] at hs; omega
  rw [h1, h2, zero_add, zero_add]
  exact sum_transfer_eval (fun a b u ↦ mu a.succ * P a.succ b.succ * (psi u / phi (m + e1 i))) m hij

/-- Nonnegativity of `ProbabilityTheory.kwOpenRate`. -/
theorem kwOpenRate_nonneg {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} {mu : Fin (J + 1) → ℝ}
    {psi phi : (Fin J → ℕ) → ℝ} (hP : ∀ u v, 0 ≤ P u v) (hmu : ∀ u, 0 ≤ mu u)
    (hpsi : ∀ m, 0 ≤ psi m) (hphi : ∀ m, 0 < phi m) (n n' : Fin J → ℕ) :
    0 ≤ kwOpenRate P mu psi phi n n' := by
  rw [kwOpenRate_def]
  refine add_nonneg (add_nonneg (sum_nonneg fun j _ ↦ ?_) (sum_nonneg fun i _ ↦ ?_))
    (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_)
  · split_ifs
    · exact mul_nonneg (mul_nonneg (hmu 0) (hP 0 j.succ)) (div_nonneg (hpsi n) (hphi n).le)
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (mul_nonneg (hmu i.succ) (hP i.succ 0)) (div_nonneg (hpsi n') (hphi n).le)
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (mul_nonneg (hmu i.succ) (hP i.succ j.succ))
        (div_nonneg (hpsi _) (hphi n).le)
    · exact le_rfl

/-- Continuous-time off-diagonal transition rate of a closed Kelly–Whittle network with `J`
stations on constant-population levels `{n | ∑ j, n j = N}`. -/
noncomputable def kwClosedRate (P : Matrix (Fin J) (Fin J) ℝ) (mu : Fin J → ℝ)
    (psi : (Fin J → ℕ) → ℝ) (n n' : Fin J → ℕ) : ℝ :=
  ∑ i : Fin J, ∑ j ∈ univ.erase i,
    if 0 < n i ∧ n' + (Pi.single i 1 : Fin J → ℕ) = n + (Pi.single j 1 : Fin J → ℕ) then
      mu i * P i j * (psi (n - (Pi.single i 1 : Fin J → ℕ)) / psi n) else 0

lemma kwClosedRate_def (P : Matrix (Fin J) (Fin J) ℝ) (mu : Fin J → ℝ) (psi : (Fin J → ℕ) → ℝ)
    (n n' : Fin J → ℕ) :
    kwClosedRate P mu psi n n' = ∑ i : Fin J, ∑ j ∈ univ.erase i,
      if 0 < n i ∧ n' + (Pi.single i 1 : Fin J → ℕ) = n + (Pi.single j 1 : Fin J → ℕ) then
        mu i * P i j * (psi (n - (Pi.single i 1 : Fin J → ℕ)) / psi n) else 0 := rfl

@[simp, grind =] lemma kwClosedRate_self (P : Matrix (Fin J) (Fin J) ℝ) (mu : Fin J → ℝ)
    (psi : (Fin J → ℕ) → ℝ) (n : Fin J → ℕ) : kwClosedRate P mu psi n n = 0 := by
  rw [kwClosedRate_def]
  exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦
    ite_eq_right fun h ↦ ne_of_mem_erase hj (add_e1_inj n h.2).symm

/-- Internal routing transition rate of `ProbabilityTheory.kwClosedRate` from `m + Pi.single i 1`
to `m + Pi.single j 1` (`i ≠ j`). -/
lemma kwClosedRate_transfer (P : Matrix (Fin J) (Fin J) ℝ) (mu : Fin J → ℝ)
    (psi : (Fin J → ℕ) → ℝ) (m : Fin J → ℕ) {i j : Fin J} (hij : i ≠ j) :
    kwClosedRate P mu psi (m + (Pi.single i 1 : Fin J → ℕ)) (m + (Pi.single j 1 : Fin J → ℕ)) =
      mu i * P i j * (psi m / psi (m + (Pi.single i 1 : Fin J → ℕ))) := by
  rw [kwClosedRate_def]
  exact sum_transfer_eval (fun a b u ↦ mu a * P a b * (psi u / psi (m + e1 i))) m hij

/-- `ProbabilityTheory.kwClosedRate` vanishes between configurations with different total
populations. -/
lemma kwClosedRate_eq_zero_of_sum_ne (P : Matrix (Fin J) (Fin J) ℝ) (mu : Fin J → ℝ)
    (psi : (Fin J → ℕ) → ℝ) {n n' : Fin J → ℕ} (hne : ∑ k : Fin J, n k ≠ ∑ k : Fin J, n' k) :
    kwClosedRate P mu psi n n' = 0 := by
  rw [kwClosedRate_def]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨_, heq⟩ ↦ hne ?_
  have hs := congr_arg (fun f ↦ ∑ k : Fin J, f k) heq; rw [sum_add_e1, sum_add_e1] at hs; omega

/-- Nonnegativity of `ProbabilityTheory.kwClosedRate`. -/
theorem kwClosedRate_nonneg {P : Matrix (Fin J) (Fin J) ℝ} {mu : Fin J → ℝ}
    {psi : (Fin J → ℕ) → ℝ} (hP : ∀ i j, 0 ≤ P i j) (hmu : ∀ i, 0 ≤ mu i)
    (hpsi : ∀ m, 0 < psi m) (n n' : Fin J → ℕ) : 0 ≤ kwClosedRate P mu psi n n' := by
  rw [kwClosedRate_def]
  refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (hmu i) (hP i j)) (div_nonneg (hpsi _).le (hpsi n).le)
  · exact le_rfl
end TransitionRates

/-! ### 2. Traffic equations: contraction, existence, positivity, uniqueness, and conservation -/

section TrafficEquations
variable {J : ℕ}
/-- Open Kelly–Whittle traffic equation `lam j = P 0 j.succ + ∑ i, lam i * P i.succ j.succ`. -/
def IsKellyTrafficSolution (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) (lam : Fin J → ℝ) : Prop :=
  ∀ j : Fin J, lam j = P 0 j.succ + ∑ i : Fin J, lam i * P i.succ j.succ

@[simp, grind =] lemma isKellyTrafficSolution_iff
    {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} {lam : Fin J → ℝ} :
    IsKellyTrafficSolution P lam ↔
      ∀ j : Fin J, lam j = P 0 j.succ + ∑ i : Fin J, lam i * P i.succ j.succ := Iff.rfl

/-- Internal station-to-station substochastic routing matrix `P_sub i j = P i.succ j.succ`. -/
def kwSubRoutingMatrix (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun i j ↦ P i.succ j.succ

lemma kwSubRoutingMatrix_def (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) :
    kwSubRoutingMatrix P = Matrix.of fun i j ↦ P i.succ j.succ := rfl

@[simp, grind =] lemma kwSubRoutingMatrix_apply (P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ)
    (i j : Fin J) : kwSubRoutingMatrix P i j = P i.succ j.succ := rfl

/-- Closed Kelly–Whittle traffic equation `lam j = ∑ i, lam i * P i j`. -/
def IsClosedTrafficSolution (P : Matrix (Fin J) (Fin J) ℝ) (lam : Fin J → ℝ) : Prop :=
  ∀ j : Fin J, lam j = ∑ i : Fin J, lam i * P i j

@[simp, grind =] lemma isClosedTrafficSolution_iff {P : Matrix (Fin J) (Fin J) ℝ}
    {lam : Fin J → ℝ} :
    IsClosedTrafficSolution P lam ↔ ∀ j : Fin J, lam j = ∑ i : Fin J, lam i * P i j := Iff.rfl

/-- Outside-flux conservation: for any traffic solution `lam` of a row-1-sum matrix `P`, total
departure flux to `0` equals total arrival probability `1 - P 0 0`. -/
theorem sum_mul_exit_eq_one_sub_zero_zero {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    {lam : Fin J → ℝ} (hP_row : ∀ i : Fin (J + 1), ∑ j : Fin (J + 1), P i j = 1)
    (hlam : IsKellyTrafficSolution P lam) : ∑ i : Fin J, lam i * P i.succ 0 = 1 - P 0 0 := by
  have hsum : ∑ j : Fin J, lam j =
      (∑ j : Fin J, P 0 j.succ) + ∑ i : Fin J, lam i * ∑ j : Fin J, P i.succ j.succ := by
    rw [sum_congr rfl fun j _ ↦ hlam j, sum_add_distrib, sum_comm]
    exact congrArg _ (sum_congr rfl fun i _ ↦ (mul_sum univ _ (lam i)).symm)
  have h0 : ∑ j : Fin J, P 0 j.succ = 1 - P 0 0 := by
    have h := hP_row 0; rw [Fin.sum_univ_succ] at h; linarith
  have hi : ∀ i : Fin J, ∑ j : Fin J, P i.succ j.succ = 1 - P i.succ 0 := fun i ↦ by
    have h := hP_row i.succ; rw [Fin.sum_univ_succ] at h; linarith
  simp_rw [h0, hi, mul_sub, mul_one, sum_sub_distrib] at hsum; linarith

/-- Exact survival-plus-exit decomposition for powers of `kwSubRoutingMatrix P`:
`(∑ j, (P_sub^k) i j) + ∑ s < k, (P_sub^s *ᵥ q₀) i = 1`, where `q₀ m = P m.succ 0`. -/
theorem sum_kwSubRoutingMatrix_pow_add_eq_one {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hP_row : ∀ i : Fin (J + 1), ∑ j : Fin (J + 1), P i j = 1) (k : ℕ) (i : Fin J) :
    (∑ j : Fin J, (kwSubRoutingMatrix P ^ k) i j) +
      ∑ s ∈ range k, ((kwSubRoutingMatrix P ^ s) *ᵥ (fun m ↦ P m.succ 0)) i = 1 := by
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    have hstep : ∑ j : Fin J, (kwSubRoutingMatrix P ^ (k + 1)) i j =
        (∑ m : Fin J, (kwSubRoutingMatrix P ^ k) i m) -
          ((kwSubRoutingMatrix P ^ k) *ᵥ (fun m ↦ P m.succ 0)) i := by
      rw [pow_succ]; simp_rw [Matrix.mul_apply]; rw [sum_comm]
      have h1 : ∀ m : Fin J, ∑ j : Fin J, (kwSubRoutingMatrix P ^ k) i m * P m.succ j.succ =
          (kwSubRoutingMatrix P ^ k) i m * (1 - P m.succ 0) := fun m ↦ by
        rw [← mul_sum]; congr 1; have h := hP_row m.succ; rw [Fin.sum_univ_succ] at h; linarith
      simp_rw [kwSubRoutingMatrix_apply, h1, mul_sub, mul_one, sum_sub_distrib, Matrix.mulVec,
        dotProduct]
    rw [hstep, sum_range_succ]; linarith

private lemma matrix_pow_nonneg {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ m i j, 0 ≤ (A ^ m) i j := fun m ↦ by
  induction m with
  | zero => intro i j; by_cases h : i = j <;> simp [h]
  | succ m ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun c _ ↦ mul_nonneg (ih i c) (hA c j)

private lemma exists_pos_of_sum_mul_pos {n : Type*} [Fintype n] {f g : n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : 0 < ∑ i : n, f i * g i) : ∃ i : n, 0 < f i ∧ 0 < g i := by
  by_contra h; push Not at h
  exact hsum.not_ge (sum_nonpos fun i _ ↦ (hf i).eq_or_lt.elim
    (fun h0 ↦ by rw [← h0, zero_mul]) (fun hp ↦ mul_nonpos_of_nonneg_of_nonpos (hf i) (h i hp)))

private lemma reachZero_within_univ {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hP_nonneg : ∀ u v, 0 ≤ P u v) (hP_irr : ∀ u v : Fin (J + 1), ∃ m : ℕ, 0 < (P ^ m) u v)
    (u : Fin (J + 1)) : ∃ t ≤ J, 0 < (P ^ t) u 0 := by
  classical
  let reach : ℕ → Finset (Fin (J + 1)) := fun k ↦ univ.filter fun w ↦ ∃ t ≤ k, 0 < (P ^ t) w 0
  have hpow_nn := matrix_pow_nonneg hP_nonneg
  have h0k : ∀ k, (0 : Fin (J + 1)) ∈ reach k := fun k ↦
    mem_filter.mpr ⟨mem_univ 0, 0, Nat.zero_le k, by simp⟩
  have hcard : ∀ k : ℕ, min (k + 1) (J + 1) ≤ (reach k).card := fun k ↦ by
    induction k with
    | zero => simpa [Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le J))] using
        Finset.card_pos.mpr ⟨0, h0k 0⟩
    | succ k ih =>
      have hsub : reach k ⊆ reach (k + 1) := fun w hw ↦ by
        simp only [reach, mem_filter, mem_univ, true_and] at hw ⊢
        rcases hw with ⟨t, ht, hpos⟩; exact ⟨t, ht.trans (Nat.le_succ k), hpos⟩
      by_cases hfull : (reach k).card = J + 1
      · have hle := card_le_card hsub; have := Nat.min_le_right (k + 1 + 1) (J + 1); omega
      · have hne : reach k ≠ univ := fun h ↦ hfull (by simp [h])
        have hss : reach k ⊂ reach (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
          obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin (J + 1), w₀ ∉ reach k := by
            by_contra h; push Not at h; exact hne (eq_univ_iff_forall.mpr h)
          have hstay : ∀ m z, 0 < (P ^ m) w₀ z → z ∉ reach k := fun m ↦ by
            induction m with
            | zero => intro z hz; by_cases hzw : w₀ = z; · rwa [← hzw]
                      · simp [hzw] at hz
            | succ m ihm =>
              intro z hz hzk; rw [pow_succ, Matrix.mul_apply] at hz
              obtain ⟨y, hy1, hy2⟩ := exists_pos_of_sum_mul_pos (fun y ↦ hpow_nn m w₀ y) hz
              rcases (mem_filter.mp hzk).2 with ⟨t, ht, htpos⟩
              exact ihm y hy1 (heq ▸ mem_filter.mpr ⟨mem_univ y, t + 1, Nat.succ_le_succ ht, by
                rw [pow_succ', Matrix.mul_apply]
                exact lt_of_lt_of_le (mul_pos hy2 htpos) (single_le_sum (fun b _ ↦
                  mul_nonneg (hP_nonneg y b) (hpow_nn t b 0)) (mem_univ z))⟩)
          obtain ⟨m, hm⟩ := hP_irr w₀ 0; exact hstay m 0 hm (h0k k)⟩
        have hlt := card_lt_card hss
        have hk : (reach k).card < J + 1 :=
          lt_of_le_of_ne ((card_le_univ _).trans_eq (Fintype.card_fin (J + 1))) hfull
        omega
  have hall : (reach J).card = J + 1 :=
    le_antisymm ((card_le_univ _).trans_eq (Fintype.card_fin (J + 1))) (by simpa using hcard J)
  have hu : u ∈ reach J := (eq_univ_of_card (reach J) (by simp [hall])) ▸ mem_univ u
  exact (mem_filter.mp hu).2

private lemma exists_subMatrix_exit_pos {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hP_nonneg : ∀ u v, 0 ≤ P u v) :
    ∀ s : ℕ, ∀ u : Fin J, 0 < (P ^ (s + 1)) u.succ 0 →
      ∃ r ≤ s, 0 < ((kwSubRoutingMatrix P ^ r) *ᵥ (fun m ↦ P m.succ 0)) u := by
  have hsub_nn := matrix_pow_nonneg (A := kwSubRoutingMatrix P) fun i j ↦ hP_nonneg i.succ j.succ
  intro s; induction s with
  | zero => intro u hu; exact ⟨0, le_rfl, by simpa using hu⟩
  | succ s ih =>
    intro u hu; rw [pow_succ', Matrix.mul_apply] at hu
    obtain ⟨v, hv1, hv2⟩ := exists_pos_of_sum_mul_pos (fun v ↦ hP_nonneg u.succ v) hu
    induction v using Fin.cases with
    | zero => exact ⟨0, Nat.zero_le _, by simpa using hv1⟩
    | succ w =>
      obtain ⟨r, hrs, hr⟩ := ih w hv2; refine ⟨r + 1, Nat.succ_le_succ hrs, ?_⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      have hvec_nn : ∀ m, 0 ≤ ((kwSubRoutingMatrix P ^ r) *ᵥ (fun x ↦ P x.succ 0)) m := fun m ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact sum_nonneg fun x _ ↦ mul_nonneg (hsub_nn r m x) (hP_nonneg x.succ 0)
      exact lt_of_lt_of_le (mul_pos hv1 hr)
        (single_le_sum (fun m _ ↦ mul_nonneg (hP_nonneg u.succ m.succ) (hvec_nn m)) (mem_univ w))

/-- Strict `ℓ^∞` row-sum contraction `∑ j, |(P_sub ^ (J + 1)) i j| < 1` for every station `i`,
valid for any row-stochastic irreducible routing matrix `P`. -/
theorem sum_abs_kwSubRoutingMatrix_pow_lt_one {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hP_nonneg : ∀ u v, 0 ≤ P u v)
    (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1)
    (hP_irr : ∀ u v : Fin (J + 1), ∃ k : ℕ, 0 < (P ^ k) u v) (i : Fin J) :
    ∑ j : Fin J, |(kwSubRoutingMatrix P ^ (J + 1)) i j| < 1 := by
  have hsub_nn := matrix_pow_nonneg (A := kwSubRoutingMatrix P) fun a b ↦ hP_nonneg a.succ b.succ
  rw [sum_congr rfl fun j _ ↦ abs_of_nonneg (hsub_nn (J + 1) i j)]
  obtain ⟨t, htJ, htpos⟩ := reachZero_within_univ hP_nonneg hP_irr i.succ
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at htpos : t ≠ 0)
  obtain ⟨r, hrs, hrpos⟩ := exists_subMatrix_exit_pos hP_nonneg s i htpos
  have hterm_nn : ∀ m, 0 ≤ ((kwSubRoutingMatrix P ^ m) *ᵥ (fun x ↦ P x.succ 0)) i := fun m ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact sum_nonneg fun x _ ↦ mul_nonneg (hsub_nn m i x) (hP_nonneg x.succ 0)
  have hsum_pos : 0 < ∑ m ∈ range (J + 1),
      ((kwSubRoutingMatrix P ^ m) *ᵥ (fun x ↦ P x.succ 0)) i :=
    lt_of_lt_of_le hrpos (single_le_sum (fun m _ ↦ hterm_nn m) (mem_range.mpr (by omega)))
  linarith [sum_kwSubRoutingMatrix_pow_add_eq_one hP_row (J + 1) i]

/-- Uniqueness of solutions to `IsKellyTrafficSolution P` across all signed vectors `Fin J → ℝ`,
proved by `ℓ¹` contraction against `‖P_sub ^ (J + 1)‖_∞ < 1`. -/
theorem eq_of_isKellyTrafficSolution {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hP_nonneg : ∀ u v, 0 ≤ P u v)
    (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1)
    (hP_irr : ∀ u v : Fin (J + 1), ∃ k : ℕ, 0 < (P ^ k) u v)
    {lam₁ lam₂ : Fin J → ℝ} (h₁ : IsKellyTrafficSolution P lam₁)
    (h₂ : IsKellyTrafficSolution P lam₂) : lam₁ = lam₂ := by
  rcases eq_or_ne J 0 with rfl | hJ; · ext i; exact Fin.elim0 i
  have hne : (univ : Finset (Fin J)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hJ⟩, mem_univ _⟩
  set A := kwSubRoutingMatrix P; let δ : Fin J → ℝ := fun j ↦ lam₁ j - lam₂ j
  have hstep : ∀ j : Fin J, δ j = (δ ᵥ* A) j := fun j ↦ by
    have h := congrArg₂ (· - ·) (h₁ j) (h₂ j); dsimp only [δ, A] at h ⊢
    rw [h, Matrix.vecMul, dotProduct]
    simp only [kwSubRoutingMatrix_apply, add_sub_add_left_eq_sub, ← sum_sub_distrib, sub_mul]
  have hpow : ∀ k : ℕ, δ = δ ᵥ* (A ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ← ih]; exact funext hstep
  let c : ℝ := univ.sup' hne fun i : Fin J ↦ ∑ j : Fin J, |(A ^ (J + 1)) i j|
  have hc_lt : c < 1 := (sup'_lt_iff hne).mpr fun i _ ↦
    sum_abs_kwSubRoutingMatrix_pow_lt_one hP_nonneg hP_row hP_irr i
  have hle : ∑ j : Fin J, |δ j| ≤ c * ∑ i : Fin J, |δ i| := by
    calc ∑ j : Fin J, |δ j|
        = ∑ j : Fin J, |∑ i : Fin J, δ i * (A ^ (J + 1)) i j| :=
          sum_congr rfl fun j _ ↦ by rw [congr_fun (hpow (J + 1)) j, Matrix.vecMul, dotProduct]
      _ ≤ ∑ j : Fin J, ∑ i : Fin J, |δ i| * |(A ^ (J + 1)) i j| := sum_le_sum fun j _ ↦
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ ↦ abs_mul _ _)
      _ = ∑ i : Fin J, |δ i| * ∑ j : Fin J, |(A ^ (J + 1)) i j| := by
          rw [sum_comm]; exact sum_congr rfl fun i _ ↦ (mul_sum univ _ _).symm
      _ ≤ ∑ i : Fin J, |δ i| * c := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (le_sup' (fun u : Fin J ↦ ∑ j : Fin J, |(A ^ (J + 1)) u j|) (mem_univ i)) (abs_nonneg _)
      _ = c * ∑ i : Fin J, |δ i| := by rw [← sum_mul, mul_comm]
  have hsum_nn : 0 ≤ ∑ j : Fin J, |δ j| := sum_nonneg fun j _ ↦ abs_nonneg _
  have hzero : ∑ j : Fin J, |δ j| = 0 := by nlinarith
  ext j; exact sub_eq_zero.mp (abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (δ i)).mp hzero j (mem_univ j)))

private lemma exists_pos_stationary_vec_of_irreducible {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hP_irr : ∀ i j : Fin n, ∃ k : ℕ, 0 < (P ^ k) i j) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∑ i, v i = 1 ∧ v ᵥ* P = v := by
  let M : Matrix.rowStochastic ℝ≥0 (Fin n) :=
    ⟨Matrix.of fun i j ↦ Real.toNNReal (P i j), by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun _ _ ↦ NNReal.zero_le_coe, fun i ↦ NNReal.coe_injective ?_⟩
      rw [NNReal.coe_sum, NNReal.coe_one, ← hP_row i]
      exact sum_congr rfl fun j _ ↦ Real.coe_toNNReal _ (hP_nonneg i j)⟩
  let κ := Matrix.rowStochastic.toKernel M
  have hM_pow : ∀ k i j, (((M ^ k).val i j : ℝ≥0) : ℝ) = (P ^ k) i j := fun k ↦ by
    induction k with
    | zero => intro i j; by_cases h : i = j <;> simp [h]
    | succ k ih =>
      intro i j; rw [pow_succ, pow_succ, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
        NNReal.coe_sum]
      refine sum_congr rfl fun w _ ↦ ?_
      rw [NNReal.coe_mul, ih i w]; exact congrArg _ (Real.coe_toNNReal _ (hP_nonneg w j))
  have hirr : κ.IsIrreducible Measure.count := by
    rw [Kernel.isIrreducible_count_iff_forall_reaches]
    intro i j; obtain ⟨k, hk⟩ := hP_irr i j; refine (Kernel.reaches_def i j).mpr ⟨k, ?_⟩
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton]
    exact ENNReal.coe_pos.mpr (by exact_mod_cast (hM_pow k i j).symm ▸ hk)
  obtain ⟨π, ⟨_, hinv⟩, _⟩ := Kernel.existsUnique_invariant_probabilityMeasure κ
  have hvec := (Matrix.rowStochastic.invariant_toKernel_iff_vecMul M π).mp hinv
  refine ⟨fun i ↦ (π {i}).toReal, fun i ↦
    ENNReal.toReal_pos (hinv.apply_singleton_pos_of_isIrreducible i).ne' (measure_ne_top π {i}),
    ?_, funext fun j ↦ ?_⟩
  · rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top π {i}, show ∑ i : Fin n, π {i} = π Set.univ
      by simp, measure_univ, ENNReal.toReal_one]
  · have hj := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (congr_fun hvec j)
    simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul] at hj
    have hM_real : ∀ i, ((M.val i j : ℝ≥0) : ℝ) = P i j := fun i ↦
      Real.coe_toNNReal _ (hP_nonneg i j)
    have hreal : ∀ i, ((π {i}).toNNReal : ℝ) = (π {i}).toReal := fun i ↦
      ENNReal.coe_toNNReal_eq_toReal (π {i})
    simpa only [Matrix.vecMul, dotProduct, hM_real, hreal] using hj

private lemma kellyTraffic_of_stationary_vec {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    {v : Fin (J + 1) → ℝ} (hv0 : v 0 ≠ 0) (hv_eq : v ᵥ* P = v) :
    IsKellyTrafficSolution P (fun j ↦ v j.succ / v 0) := fun j ↦ by
  have hj := congr_fun hv_eq j.succ; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at hj
  dsimp only; rw [← hj, add_div, mul_div_cancel_left₀ _ hv0, sum_div]
  congr 1; exact sum_congr rfl fun i _ ↦ (div_mul_eq_mul_div _ _ _).symm

/-- Existence and uniqueness of the solution to `IsKellyTrafficSolution P`, via
`PositiveRecurrence.lean` on the canonical finite Markov kernel for `P`. -/
theorem existsUnique_isKellyTrafficSolution {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hP_nonneg : ∀ u v, 0 ≤ P u v)
    (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1)
    (hP_irr : ∀ u v : Fin (J + 1), ∃ k : ℕ, 0 < (P ^ k) u v) :
    ∃! lam : Fin J → ℝ, IsKellyTrafficSolution P lam := by
  obtain ⟨v, hv_pos, _, hv_eq⟩ := exists_pos_stationary_vec_of_irreducible hP_nonneg hP_row hP_irr
  have hsol := kellyTraffic_of_stationary_vec (hv_pos 0).ne' hv_eq
  exact ⟨_, hsol, fun lam' hlam' ↦ eq_of_isKellyTrafficSolution hP_nonneg hP_row hP_irr hlam' hsol⟩

/-- Strict positivity `0 < lam j` of the unique open Kelly–Whittle traffic solution. -/
theorem isKellyTrafficSolution_pos {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hP_nonneg : ∀ u v, 0 ≤ P u v)
    (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1)
    (hP_irr : ∀ u v : Fin (J + 1), ∃ k : ℕ, 0 < (P ^ k) u v)
    {lam : Fin J → ℝ} (hlam : IsKellyTrafficSolution P lam) (j : Fin J) : 0 < lam j := by
  obtain ⟨v, hv_pos, _, hv_eq⟩ := exists_pos_stationary_vec_of_irreducible hP_nonneg hP_row hP_irr
  rw [eq_of_isKellyTrafficSolution hP_nonneg hP_row hP_irr hlam
    (kellyTraffic_of_stationary_vec (hv_pos 0).ne' hv_eq)]
  exact div_pos (hv_pos j.succ) (hv_pos 0)

/-- Existence of a strictly positive traffic solution `lam` (`∑ j, lam j = 1`) for an irreducible
row-stochastic closed routing matrix `P : Matrix (Fin J) (Fin J) ℝ` (`[NeZero J]`). -/
theorem exists_pos_isClosedTrafficSolution [NeZero J] {P : Matrix (Fin J) (Fin J) ℝ}
    (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i : Fin J, ∑ j : Fin J, P i j = 1)
    (hP_irr : ∀ i j : Fin J, ∃ k : ℕ, 0 < (P ^ k) i j) :
    ∃ lam : Fin J → ℝ, (∀ j, 0 < lam j) ∧ ∑ j, lam j = 1 ∧ IsClosedTrafficSolution P lam := by
  obtain ⟨v, hv_pos, hv_sum, hv_eq⟩ :=
    exists_pos_stationary_vec_of_irreducible hP_nonneg hP_row hP_irr
  exact ⟨v, hv_pos, hv_sum, fun j ↦ (congr_fun hv_eq j).symm⟩
end TrafficEquations

/-! ### 3. Stationary and Palm weights, station-local balance, and global balance -/

section BalanceEquations
variable {J : ℕ}
/-- Stationary product weight `phi n * ∏ j, (mu0 * rho j) ^ (n j)` for state `n : Fin J → ℕ`. -/
def kwStatWeight (phi : (Fin J → ℕ) → ℝ) (mu0 : ℝ) (rho : Fin J → ℝ) (n : Fin J → ℕ) : ℝ :=
  phi n * ∏ j : Fin J, (mu0 * rho j) ^ (n j)

lemma kwStatWeight_def (phi : (Fin J → ℕ) → ℝ) (mu0 : ℝ) (rho : Fin J → ℝ) (n : Fin J → ℕ) :
    kwStatWeight phi mu0 rho n = phi n * ∏ j : Fin J, (mu0 * rho j) ^ (n j) := rfl

@[simp, grind =] lemma kwStatWeight_apply (phi : (Fin J → ℕ) → ℝ) (mu0 : ℝ) (rho : Fin J → ℝ)
    (n : Fin J → ℕ) : kwStatWeight phi mu0 rho n = phi n * ∏ j : Fin J, (mu0 * rho j) ^ (n j) :=
  rfl

theorem kwStatWeight_pos {phi : (Fin J → ℕ) → ℝ} {mu0 : ℝ} {rho : Fin J → ℝ}
    (hphi : ∀ n, 0 < phi n) (hmu0 : 0 < mu0) (hrho : ∀ j, 0 < rho j) (n : Fin J → ℕ) :
    0 < kwStatWeight phi mu0 rho n :=
  mul_pos (hphi n) (prod_pos fun j _ ↦ pow_pos (mul_pos hmu0 (hrho j)) (n j))

/-- Palm / departure-potential weight `psi n * ∏ j, (mu0 * rho j) ^ (n j)`. -/
def kwPalmWeight (psi : (Fin J → ℕ) → ℝ) (mu0 : ℝ) (rho : Fin J → ℝ) (n : Fin J → ℕ) : ℝ :=
  psi n * ∏ j : Fin J, (mu0 * rho j) ^ (n j)

lemma kwPalmWeight_def (psi : (Fin J → ℕ) → ℝ) (mu0 : ℝ) (rho : Fin J → ℝ) (n : Fin J → ℕ) :
    kwPalmWeight psi mu0 rho n = psi n * ∏ j : Fin J, (mu0 * rho j) ^ (n j) := rfl

@[simp, grind =] lemma kwPalmWeight_apply (psi : (Fin J → ℕ) → ℝ) (mu0 : ℝ) (rho : Fin J → ℝ)
    (n : Fin J → ℕ) : kwPalmWeight psi mu0 rho n = psi n * ∏ j : Fin J, (mu0 * rho j) ^ (n j) :=
  rfl

private lemma statWeight_mul_step_rate {psi phi : (Fin J → ℕ) → ℝ} {mu0 : ℝ} {rho : Fin J → ℝ}
    (m : Fin J → ℕ) (i : Fin J) (mu_i lam_i p : ℝ) (hphi : phi (m + e1 i) ≠ 0) (hmu : mu_i ≠ 0)
    (hrho : rho i = lam_i / mu_i) :
    kwStatWeight phi mu0 rho (m + e1 i) * (mu_i * p * (psi m / phi (m + e1 i))) =
      mu0 * (lam_i * p) * kwPalmWeight psi mu0 rho m := by
  rw [kwStatWeight_apply, prod_pow_add_e1, kwPalmWeight_apply, hrho]; field_simp [hphi, hmu]

/-- **Station-local balance for open Kelly–Whittle networks**: at any state `n` with `0 < n j`,
total stationary inflow into `n` via an arrival to station `j` equals total stationary outflow from
`n` via a departure from station `j`. -/
theorem kwOpenRate_station_local_balance {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    {mu : Fin (J + 1) → ℝ} {psi phi : (Fin J → ℕ) → ℝ} {lam rho : Fin J → ℝ}
    (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1)
    (hlam : IsKellyTrafficSolution P lam) (hmu : ∀ j : Fin J, mu j.succ ≠ 0)
    (hphi : ∀ k, phi k ≠ 0) (hrho : ∀ j : Fin J, rho j = lam j / mu j.succ)
    {n : Fin J → ℕ} {j : Fin J} (hnj : 0 < n j) :
    kwStatWeight phi (mu 0) rho (n - Pi.single j 1) *
        kwOpenRate P mu psi phi (n - Pi.single j 1) n +
      ∑ i ∈ univ.erase j,
        kwStatWeight phi (mu 0) rho (n - Pi.single j 1 + Pi.single i 1) *
          kwOpenRate P mu psi phi (n - Pi.single j 1 + Pi.single i 1) n =
      kwStatWeight phi (mu 0) rho n *
        (kwOpenRate P mu psi phi n (n - Pi.single j 1) +
          ∑ i ∈ univ.erase j, kwOpenRate P mu psi phi n (n - Pi.single j 1 + Pi.single i 1)) := by
  set m := n - e1 j; have hnm : n = m + e1 j := (sub_e1_add_e1 hnj).symm
  have h_in0 : kwStatWeight phi (mu 0) rho m * kwOpenRate P mu psi phi m n =
      mu 0 * P 0 j.succ * kwPalmWeight psi (mu 0) rho m := by
    rw [hnm, kwOpenRate_arrival, kwStatWeight_apply, kwPalmWeight_apply]; field_simp [hphi m]
  have h_ini : ∀ i ∈ univ.erase j, kwStatWeight phi (mu 0) rho (m + e1 i) *
        kwOpenRate P mu psi phi (m + e1 i) n =
        mu 0 * (lam i * P i.succ j.succ) * kwPalmWeight psi (mu 0) rho m := fun i hi ↦ by
    rw [hnm, kwOpenRate_transfer P mu psi phi m (ne_of_mem_erase hi)]
    exact statWeight_mul_step_rate m i _ _ _ (hphi _) (hmu i) (hrho i)
  have h_out0 : kwStatWeight phi (mu 0) rho n * kwOpenRate P mu psi phi n m =
      mu 0 * (lam j * P j.succ 0) * kwPalmWeight psi (mu 0) rho m := by
    rw [hnm, kwOpenRate_departure]
    exact statWeight_mul_step_rate m j _ _ _ (hphi _) (hmu j) (hrho j)
  have h_outi : ∀ i ∈ univ.erase j, kwStatWeight phi (mu 0) rho n *
        kwOpenRate P mu psi phi n (m + e1 i) =
        mu 0 * (lam j * P j.succ i.succ) * kwPalmWeight psi (mu 0) rho m := fun i hi ↦ by
    rw [hnm, kwOpenRate_transfer P mu psi phi m (ne_of_mem_erase hi).symm]
    exact statWeight_mul_step_rate m j _ _ _ (hphi _) (hmu j) (hrho j)
  rw [h_in0, sum_congr rfl h_ini, mul_add, h_out0, mul_sum, sum_congr rfl h_outi]
  have hlj := hlam j; rw [← add_sum_erase _ _ (mem_univ j)] at hlj
  have hp := hP_row j.succ; rw [Fin.sum_univ_succ, ← add_sum_erase _ _ (mem_univ j)] at hp
  have htot : P 0 j.succ + ∑ i ∈ univ.erase j, lam i * P i.succ j.succ =
      lam j * P j.succ 0 + ∑ i ∈ univ.erase j, lam j * P j.succ i.succ := by
    rw [show P 0 j.succ + ∑ i ∈ univ.erase j, lam i * P i.succ j.succ =
        lam j * (1 - P j.succ j.succ) by linarith,
      ← mul_sum, ← mul_add, show P j.succ 0 + ∑ i ∈ univ.erase j, P j.succ i.succ =
        1 - P j.succ j.succ by linarith]
  simpa only [add_mul, mul_add, sum_mul, mul_sum] using
    congrArg (fun t ↦ mu 0 * t * kwPalmWeight psi (mu 0) rho m) htot

/-- **Outside local balance for open Kelly–Whittle networks**: at any state `n`, total stationary
inflow from departures to `0` equals total stationary outflow from external arrivals from `0`. -/
theorem kwOpenRate_outside_local_balance {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    {mu : Fin (J + 1) → ℝ} {psi phi : (Fin J → ℕ) → ℝ} {lam rho : Fin J → ℝ}
    (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1)
    (hlam : IsKellyTrafficSolution P lam) (hmu : ∀ j : Fin J, mu j.succ ≠ 0)
    (hphi : ∀ k, phi k ≠ 0) (hrho : ∀ j : Fin J, rho j = lam j / mu j.succ) (n : Fin J → ℕ) :
    ∑ i : Fin J, kwStatWeight phi (mu 0) rho (n + Pi.single i 1) *
        kwOpenRate P mu psi phi (n + Pi.single i 1) n =
      kwStatWeight phi (mu 0) rho n *
        ∑ j : Fin J, kwOpenRate P mu psi phi n (n + Pi.single j 1) := by
  have h_in : ∀ i : Fin J, kwStatWeight phi (mu 0) rho (n + e1 i) *
        kwOpenRate P mu psi phi (n + e1 i) n =
        mu 0 * (lam i * P i.succ 0) * kwPalmWeight psi (mu 0) rho n := fun i ↦ by
    rw [kwOpenRate_departure]; exact statWeight_mul_step_rate n i _ _ _ (hphi _) (hmu i) (hrho i)
  have h_out : ∀ j : Fin J, kwStatWeight phi (mu 0) rho n *
        kwOpenRate P mu psi phi n (n + e1 j) =
        mu 0 * P 0 j.succ * kwPalmWeight psi (mu 0) rho n := fun j ↦ by
    rw [kwOpenRate_arrival, kwStatWeight_apply, kwPalmWeight_apply]; field_simp [hphi n]
  rw [sum_congr rfl fun i _ ↦ h_in i, mul_sum, sum_congr rfl fun j _ ↦ h_out j]
  have h0 : ∑ j : Fin J, P 0 j.succ = 1 - P 0 0 := by
    have h := hP_row 0; rw [Fin.sum_univ_succ] at h; linarith
  simpa only [sum_mul, mul_sum] using congrArg (fun t ↦ mu 0 * t * kwPalmWeight psi (mu 0) rho n)
    ((sum_mul_exit_eq_one_sub_zero_zero hP_row hlam).trans h0.symm)

private lemma hasSum_ite_sub_e1 {J : ℕ} (n : Fin J → ℕ) (j : Fin J) (g : (Fin J → ℕ) → ℝ) :
    HasSum (fun m : Fin J → ℕ ↦ if n = m + e1 j then g m else 0)
      (if 0 < n j then g (n - e1 j) else 0) := by
  classical
  by_cases hnj : 0 < n j
  · rw [ite_eq_left hnj]; have hsub := sub_e1_add_e1 hnj
    refine hasSum_of_ite_eq (n - e1 j) _ _ fun m ↦ ?_
    by_cases hm : m = n - e1 j
    · subst hm; rw [ite_eq_left hsub.symm, ite_eq_left rfl]
    · rw [ite_eq_right fun h ↦ hm (by rw [h, add_e1_sub_e1]), ite_eq_right hm]
  · rw [ite_eq_right hnj]
    have hz : (fun m : Fin J → ℕ ↦ if n = m + e1 j then g m else 0) = 0 := funext fun m ↦
      ite_eq_right fun h ↦ hnj <| by have hc := congr_fun h j; simp [e1] at hc; omega
    rw [hz]; exact hasSum_zero

private lemma hasSum_ite_pair_in {J : ℕ} (n : Fin J → ℕ) {i j : Fin J} (hij : i ≠ j)
    (g : (Fin J → ℕ) → ℝ) :
    HasSum (fun m : Fin J → ℕ ↦ if 0 < m i ∧ n + e1 i = m + e1 j then g m else 0)
      (if 0 < n j then g (n - e1 j + e1 i) else 0) := by
  classical
  by_cases hnj : 0 < n j
  · rw [ite_eq_left hnj]; have hsub := sub_e1_add_e1 hnj
    refine hasSum_of_ite_eq (n - e1 j + e1 i) _ _ fun m ↦ ?_
    by_cases hm : m = n - e1 j + e1 i
    · subst hm; have hpos : 0 < (n - e1 j + e1 i) i := by
        change 0 < (n - e1 j) i + e1 i i; simp [e1]
      rw [ite_eq_left ⟨hpos, by rw [add_right_comm, hsub]⟩, ite_eq_left rfl]
    · rw [ite_eq_right hm, ite_eq_right fun ⟨_, heq'⟩ ↦ hm (eq_sub_e1_add_e1 hnj heq'.symm)]
  · rw [ite_eq_right hnj]
    have hz : (fun m : Fin J → ℕ ↦ if 0 < m i ∧ n + e1 i = m + e1 j then g m else 0) = 0 :=
      funext fun m ↦ ite_eq_right fun ⟨_, heq'⟩ ↦ hnj <| by
        have hc := congr_fun heq' j; simp [e1, hij] at hc; omega
    rw [hz]; exact hasSum_zero

private lemma hasSum_ite_pair_out {J : ℕ} (n : Fin J → ℕ) (j i : Fin J) (c : ℝ) :
    HasSum (fun m : Fin J → ℕ ↦ if 0 < n j ∧ m + e1 j = n + e1 i then c else 0)
      (if 0 < n j then c else 0) := by
  classical
  by_cases hnj : 0 < n j
  · rw [ite_eq_left hnj]; have hsub := sub_e1_add_e1 hnj
    refine hasSum_of_ite_eq (n - e1 j + e1 i) _ _ fun m ↦ ?_
    by_cases hm : m = n - e1 j + e1 i
    · subst hm; rw [ite_eq_left ⟨hnj, by rw [add_right_comm, hsub]⟩, ite_eq_left rfl]
    · rw [ite_eq_right hm, ite_eq_right fun ⟨_, heq'⟩ ↦ hm (eq_sub_e1_add_e1 hnj heq')]
  · rw [ite_eq_right hnj]
    rw [show (fun m : Fin J → ℕ ↦ if 0 < n j ∧ m + e1 j = n + e1 i then c else 0) = 0 from
      funext fun _ ↦ ite_eq_right fun ⟨h, _⟩ ↦ hnj h]; exact hasSum_zero

private lemma hasSum_transfer_in_gen {J : ℕ} (n : Fin J → ℕ)
    (F : Fin J → Fin J → (Fin J → ℕ) → ℝ) (G : Fin J → Fin J → ℝ)
    (hG : ∀ j, 0 < n j → ∀ i ∈ univ.erase j, F i j (n - e1 j + e1 i) = G j i) :
    HasSum (fun m : Fin J → ℕ ↦ ∑ i : Fin J, ∑ j ∈ univ.erase i,
        if 0 < m i ∧ n + e1 i = m + e1 j then F i j m else 0)
      (∑ j : Fin J, if 0 < n j then ∑ i ∈ univ.erase j, G j i else 0) :=
  (hasSum_sum fun j _ ↦ by
    have hs := hasSum_sum fun i (hi : i ∈ univ.erase j) ↦
      hasSum_ite_pair_in n (ne_of_mem_erase hi) (F i j)
    have heq : (∑ i ∈ univ.erase j, if 0 < n j then F i j (n - e1 j + e1 i) else 0) =
        if 0 < n j then ∑ i ∈ univ.erase j, G j i else 0 := by
      by_cases hnj : 0 < n j
      · rw [ite_eq_left hnj]; exact sum_congr rfl fun i hi ↦ by rw [ite_eq_left hnj, hG j hnj i hi]
      · rw [ite_eq_right hnj]; exact sum_eq_zero fun _ _ ↦ ite_eq_right hnj
    rwa [heq] at hs).congr_fun fun _ ↦ (sum_erase_comm _).symm

private lemma hasSum_transfer_out_gen {J : ℕ} (n : Fin J → ℕ) (C G : Fin J → Fin J → ℝ)
    (hG : ∀ j, 0 < n j → ∀ i ∈ univ.erase j, C j i = G j i) :
    HasSum (fun m : Fin J → ℕ ↦ ∑ j : Fin J, ∑ i ∈ univ.erase j,
        if 0 < n j ∧ m + e1 j = n + e1 i then C j i else 0)
      (∑ j : Fin J, if 0 < n j then ∑ i ∈ univ.erase j, G j i else 0) :=
  hasSum_sum fun j _ ↦ by
    have hs := hasSum_sum fun i (_ : i ∈ univ.erase j) ↦ hasSum_ite_pair_out n j i (C j i)
    have heq : (∑ i ∈ univ.erase j, if 0 < n j then C j i else 0) =
        if 0 < n j then ∑ i ∈ univ.erase j, G j i else 0 := by
      by_cases hnj : 0 < n j
      · rw [ite_eq_left hnj]; exact sum_congr rfl fun i hi ↦ by rw [ite_eq_left hnj, hG j hnj i hi]
      · rw [ite_eq_right hnj]; exact sum_eq_zero fun _ _ ↦ ite_eq_right hnj
    rwa [heq] at hs

private lemma sum_ite_add_ite {J : ℕ} (p : Fin J → Prop) [DecidablePred p] (f g : Fin J → ℝ) :
    (∑ j : Fin J, if p j then f j else 0) + (∑ j : Fin J, if p j then g j else 0) =
      ∑ j ∈ univ.filter p, (f j + g j) := by
  rw [← sum_add_distrib, sum_filter]; exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- **Global balance for open Kelly–Whittle networks**: for every state `n : Fin J → ℕ`, the total
incoming stationary flux `∑' m, w(m) q(m, n)` equals the total outgoing stationary flux
`w(n) * ∑' m, q(n, m)`. -/
theorem kwOpenRate_global_balance {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    {mu : Fin (J + 1) → ℝ} {psi phi : (Fin J → ℕ) → ℝ} {lam rho : Fin J → ℝ}
    (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1)
    (hlam : IsKellyTrafficSolution P lam) (hmu : ∀ j : Fin J, mu j.succ ≠ 0)
    (hphi : ∀ k, phi k ≠ 0) (hrho : ∀ j : Fin J, rho j = lam j / mu j.succ) (n : Fin J → ℕ) :
    ∑' m : Fin J → ℕ, kwStatWeight phi (mu 0) rho m * kwOpenRate P mu psi phi m n =
      kwStatWeight phi (mu 0) rho n * ∑' m : Fin J → ℕ, kwOpenRate P mu psi phi n m := by
  classical
  have h1_in : HasSum (fun m ↦ ∑ j : Fin J, if n = m + e1 j then
      kwStatWeight phi (mu 0) rho m * (mu 0 * P 0 j.succ * (psi m / phi m)) else 0)
      (∑ j : Fin J, if 0 < n j then
        kwStatWeight phi (mu 0) rho (n - e1 j) * kwOpenRate P mu psi phi (n - e1 j) n else 0) :=
    hasSum_sum fun j _ ↦ by
      have hs := hasSum_ite_sub_e1 n j fun m ↦
        kwStatWeight phi (mu 0) rho m * (mu 0 * P 0 j.succ * (psi m / phi m))
      have heq : (if 0 < n j then kwStatWeight phi (mu 0) rho (n - e1 j) * (mu 0 * P 0 j.succ *
            (psi (n - e1 j) / phi (n - e1 j))) else 0) =
          if 0 < n j then kwStatWeight phi (mu 0) rho (n - e1 j) *
            kwOpenRate P mu psi phi (n - e1 j) n else 0 := by
        split_ifs with hnj; · have h := kwOpenRate_arrival P mu psi phi (n - e1 j) j
                              rw [sub_e1_add_e1 hnj] at h; rw [h]
        · rfl
      rwa [heq] at hs
  have h2_in : HasSum (fun m ↦ ∑ i : Fin J, if m = n + e1 i then
      kwStatWeight phi (mu 0) rho m * (mu i.succ * P i.succ 0 * (psi n / phi m)) else 0)
      (∑ i : Fin J, kwStatWeight phi (mu 0) rho (n + e1 i) *
        kwOpenRate P mu psi phi (n + e1 i) n) :=
    hasSum_sum fun i _ ↦ hasSum_of_ite_eq (n + e1 i) _ _ fun m ↦ by
      by_cases hm : m = n + e1 i
      · subst hm; rw [ite_eq_left rfl, ite_eq_left rfl, kwOpenRate_departure]
      · rw [ite_eq_right hm, ite_eq_right hm]
  have h3_in := hasSum_transfer_in_gen n
    (fun i j m ↦ kwStatWeight phi (mu 0) rho m *
      (mu i.succ * P i.succ j.succ * (psi (m - e1 i) / phi m)))
    (fun j i ↦ kwStatWeight phi (mu 0) rho (n - e1 j + e1 i) *
      kwOpenRate P mu psi phi (n - e1 j + e1 i) n)
    (fun j hnj i hi ↦ by
      rw [add_e1_sub_e1]; have h := kwOpenRate_transfer P mu psi phi (n - e1 j) (ne_of_mem_erase hi)
      rw [sub_e1_add_e1 hnj] at h; rw [h])
  have h_in : HasSum (fun m : Fin J → ℕ ↦
        kwStatWeight phi (mu 0) rho m * kwOpenRate P mu psi phi m n)
      ((∑ j ∈ univ.filter fun j : Fin J ↦ 0 < n j,
          (kwStatWeight phi (mu 0) rho (n - e1 j) * kwOpenRate P mu psi phi (n - e1 j) n +
            ∑ i ∈ univ.erase j, kwStatWeight phi (mu 0) rho (n - e1 j + e1 i) *
              kwOpenRate P mu psi phi (n - e1 j + e1 i) n)) +
        ∑ i : Fin J, kwStatWeight phi (mu 0) rho (n + e1 i) *
          kwOpenRate P mu psi phi (n + e1 i) n) := by
    have hs := (h1_in.add h3_in).add h2_in; rw [sum_ite_add_ite] at hs
    refine hs.congr_fun fun m ↦ ?_
    rw [kwOpenRate_def, mul_add, mul_add, mul_sum, mul_sum, mul_sum]
    simp_rw [mul_sum, mul_ite, mul_zero]; ring
  have h1_out : HasSum (fun m ↦ ∑ j : Fin J, if m = n + e1 j then
      mu 0 * P 0 j.succ * (psi n / phi n) else 0)
      (∑ j : Fin J, kwOpenRate P mu psi phi n (n + e1 j)) :=
    hasSum_sum fun j _ ↦ hasSum_of_ite_eq (n + e1 j) _ _ fun m ↦ by
      by_cases hm : m = n + e1 j
      · subst hm; rw [ite_eq_left rfl, ite_eq_left rfl, kwOpenRate_arrival]
      · rw [ite_eq_right hm, ite_eq_right hm]
  have h2_out : HasSum (fun m ↦ ∑ j : Fin J, if n = m + e1 j then
      mu j.succ * P j.succ 0 * (psi m / phi n) else 0)
      (∑ j : Fin J, if 0 < n j then kwOpenRate P mu psi phi n (n - e1 j) else 0) :=
    hasSum_sum fun j _ ↦ by
      have hs := hasSum_ite_sub_e1 n j fun m ↦ mu j.succ * P j.succ 0 * (psi m / phi n)
      have heq : (if 0 < n j then mu j.succ * P j.succ 0 * (psi (n - e1 j) / phi n) else 0) =
          if 0 < n j then kwOpenRate P mu psi phi n (n - e1 j) else 0 := by
        split_ifs with hnj; · have h := kwOpenRate_departure P mu psi phi (n - e1 j) j
                              rw [sub_e1_add_e1 hnj] at h; rw [h]
        · rfl
      rwa [heq] at hs
  have h3_out := hasSum_transfer_out_gen n
    (fun j i ↦ mu j.succ * P j.succ i.succ * (psi (n - e1 j) / phi n))
    (fun j i ↦ kwOpenRate P mu psi phi n (n - e1 j + e1 i))
    (fun j hnj i hi ↦ by
      have h := kwOpenRate_transfer P mu psi phi (n - e1 j) (ne_of_mem_erase hi).symm
      rw [sub_e1_add_e1 hnj] at h; rw [h])
  have h_out : HasSum (fun m : Fin J → ℕ ↦ kwOpenRate P mu psi phi n m)
      ((∑ j ∈ univ.filter fun j : Fin J ↦ 0 < n j, (kwOpenRate P mu psi phi n (n - e1 j) +
          ∑ i ∈ univ.erase j, kwOpenRate P mu psi phi n (n - e1 j + e1 i))) +
        ∑ j : Fin J, kwOpenRate P mu psi phi n (n + e1 j)) := by
    have hs := (h2_out.add h3_out).add h1_out; rw [sum_ite_add_ite] at hs
    exact hs.congr_fun fun m ↦ by rw [kwOpenRate_def]; ring
  rw [h_in.tsum_eq, h_out.tsum_eq, mul_add, mul_sum]
  congr 1
  · exact sum_congr rfl fun j hj ↦
      kwOpenRate_station_local_balance hP_row hlam hmu hphi hrho (mem_filter.mp hj).2
  · exact kwOpenRate_outside_local_balance hP_row hlam hmu hphi hrho n

/-- **Station-local balance for closed Kelly–Whittle networks**: at any state `n` with `0 < n j`,
stationary inflow to `n` via an internal arrival to `j` equals stationary outflow via a departure
from `j`. -/
theorem kwClosedRate_station_local_balance {P : Matrix (Fin J) (Fin J) ℝ} {mu : Fin J → ℝ}
    {psi : (Fin J → ℕ) → ℝ} {lam rho : Fin J → ℝ} (mu0 : ℝ)
    (hP_row : ∀ i : Fin J, ∑ j : Fin J, P i j = 1) (hlam : IsClosedTrafficSolution P lam)
    (hmu : ∀ i : Fin J, mu i ≠ 0) (hpsi : ∀ k, psi k ≠ 0)
    (hrho : ∀ i : Fin J, rho i = lam i / mu i) {n : Fin J → ℕ} {j : Fin J} (hnj : 0 < n j) :
    ∑ i ∈ univ.erase j,
        kwStatWeight psi mu0 rho (n - Pi.single j 1 + Pi.single i 1) *
          kwClosedRate P mu psi (n - Pi.single j 1 + Pi.single i 1) n =
      kwStatWeight psi mu0 rho n *
        ∑ i ∈ univ.erase j, kwClosedRate P mu psi n (n - Pi.single j 1 + Pi.single i 1) := by
  set m := n - e1 j; have hnm : n = m + e1 j := (sub_e1_add_e1 hnj).symm
  have h_in : ∀ i ∈ univ.erase j, kwStatWeight psi mu0 rho (m + e1 i) *
        kwClosedRate P mu psi (m + e1 i) n =
        mu0 * (lam i * P i j) * kwPalmWeight psi mu0 rho m := fun i hi ↦ by
    rw [hnm, kwClosedRate_transfer P mu psi m (ne_of_mem_erase hi)]
    exact statWeight_mul_step_rate m i _ _ _ (hpsi _) (hmu i) (hrho i)
  have h_out : ∀ i ∈ univ.erase j, kwStatWeight psi mu0 rho n *
        kwClosedRate P mu psi n (m + e1 i) =
        mu0 * (lam j * P j i) * kwPalmWeight psi mu0 rho m := fun i hi ↦ by
    rw [hnm, kwClosedRate_transfer P mu psi m (ne_of_mem_erase hi).symm]
    exact statWeight_mul_step_rate m j _ _ _ (hpsi _) (hmu j) (hrho j)
  rw [sum_congr rfl h_in, mul_sum, sum_congr rfl h_out]
  have hlj := hlam j; rw [← add_sum_erase _ _ (mem_univ j)] at hlj
  have hp := hP_row j; rw [← add_sum_erase _ _ (mem_univ j)] at hp
  have hs : ∑ i ∈ univ.erase j, lam i * P i j = ∑ i ∈ univ.erase j, lam j * P j i := by
    rw [show ∑ i ∈ univ.erase j, lam i * P i j = lam j * (1 - P j j) by linarith,
      ← mul_sum, show ∑ i ∈ univ.erase j, P j i = 1 - P j j by linarith]
  simpa only [sum_mul, mul_sum] using congrArg (fun t ↦ mu0 * t * kwPalmWeight psi mu0 rho m) hs
end BalanceEquations

/-! ### 4. Level finsets, normalizing constants, closed balance, and Norton aggregation -/

section NormalizingConstantsAndNorton
variable {J : ℕ}
/-- Explicit finite set `{n : Fin J → ℕ | ∑ j, n j = N}` of population-`N` network states. -/
def kwLevelFinset (J N : ℕ) : Finset (Fin J → ℕ) := Finset.finAntidiagonal J N

lemma kwLevelFinset_def (J N : ℕ) : kwLevelFinset J N = Finset.finAntidiagonal J N := rfl

@[simp, grind =] lemma mem_kwLevelFinset {J N : ℕ} {n : Fin J → ℕ} :
    n ∈ kwLevelFinset J N ↔ ∑ j : Fin J, n j = N := Finset.mem_finAntidiagonal

@[simp, grind =] lemma kwLevelFinset_zero (J : ℕ) : kwLevelFinset J 0 = {0} := by
  ext n; simp [Finset.sum_eq_zero_iff, funext_iff]

lemma kwLevelFinset_eq_piAntidiag (J N : ℕ) :
    kwLevelFinset J N = Finset.piAntidiag (univ : Finset (Fin J)) N := by ext n; simp

/-- Closed-network **global balance** on `kwLevelFinset J N`: for every `n ∈ kwLevelFinset J N`,
total stationary inflow into `n` over level `N` equals total stationary outflow from `n`. -/
theorem kwClosedRate_global_balance {P : Matrix (Fin J) (Fin J) ℝ} {mu : Fin J → ℝ}
    {psi : (Fin J → ℕ) → ℝ} {lam rho : Fin J → ℝ} (mu0 : ℝ) (N : ℕ)
    (hP_row : ∀ i : Fin J, ∑ j : Fin J, P i j = 1) (hlam : IsClosedTrafficSolution P lam)
    (hmu : ∀ i : Fin J, mu i ≠ 0) (hpsi : ∀ k, psi k ≠ 0)
    (hrho : ∀ i : Fin J, rho i = lam i / mu i) {n : Fin J → ℕ} (hn : n ∈ kwLevelFinset J N) :
    ∑ m ∈ kwLevelFinset J N, kwStatWeight psi mu0 rho m * kwClosedRate P mu psi m n =
      kwStatWeight psi mu0 rho n * ∑ m ∈ kwLevelFinset J N, kwClosedRate P mu psi n m := by
  classical
  have hN : ∑ k : Fin J, n k = N := mem_kwLevelFinset.mp hn
  have h_in : HasSum (fun m : Fin J → ℕ ↦ kwStatWeight psi mu0 rho m * kwClosedRate P mu psi m n)
      (∑ j ∈ univ.filter fun j : Fin J ↦ 0 < n j, ∑ i ∈ univ.erase j,
        kwStatWeight psi mu0 rho (n - e1 j + e1 i) *
          kwClosedRate P mu psi (n - e1 j + e1 i) n) := by
    have h3 := hasSum_transfer_in_gen n
      (fun i j m ↦ kwStatWeight psi mu0 rho m * (mu i * P i j * (psi (m - e1 i) / psi m)))
      (fun j i ↦ kwStatWeight psi mu0 rho (n - e1 j + e1 i) *
        kwClosedRate P mu psi (n - e1 j + e1 i) n)
      (fun j hnj i hi ↦ by
        rw [add_e1_sub_e1]; have h := kwClosedRate_transfer P mu psi (n - e1 j) (ne_of_mem_erase hi)
        rw [sub_e1_add_e1 hnj] at h; rw [h])
    rw [← sum_filter] at h3
    refine h3.congr_fun fun m ↦ ?_
    rw [kwClosedRate_def, mul_sum]; simp_rw [mul_sum, mul_ite, mul_zero]
  have h_out : HasSum (fun m : Fin J → ℕ ↦ kwClosedRate P mu psi n m)
      (∑ j ∈ univ.filter fun j : Fin J ↦ 0 < n j, ∑ i ∈ univ.erase j,
        kwClosedRate P mu psi n (n - e1 j + e1 i)) := by
    have h3 := hasSum_transfer_out_gen n (fun j i ↦ mu j * P j i * (psi (n - e1 j) / psi n))
      (fun j i ↦ kwClosedRate P mu psi n (n - e1 j + e1 i))
      (fun j hnj i hi ↦ by
        have h := kwClosedRate_transfer P mu psi (n - e1 j) (ne_of_mem_erase hi).symm
        rw [sub_e1_add_e1 hnj] at h; rw [h])
    rw [← sum_filter] at h3; exact h3.congr_fun fun m ↦ by rw [kwClosedRate_def]
  have h_in_fin : ∑ m ∈ kwLevelFinset J N,
      kwStatWeight psi mu0 rho m * kwClosedRate P mu psi m n =
      ∑' m : Fin J → ℕ, kwStatWeight psi mu0 rho m * kwClosedRate P mu psi m n :=
    (tsum_eq_sum (s := kwLevelFinset J N) fun m hm ↦ by
      rw [kwClosedRate_eq_zero_of_sum_ne P mu psi
        (fun h ↦ hm (mem_kwLevelFinset.mpr (h.trans hN))), mul_zero]).symm
  have h_out_fin : ∑ m ∈ kwLevelFinset J N, kwClosedRate P mu psi n m =
      ∑' m : Fin J → ℕ, kwClosedRate P mu psi n m :=
    (tsum_eq_sum (s := kwLevelFinset J N) fun m hm ↦ kwClosedRate_eq_zero_of_sum_ne P mu psi
      fun h ↦ hm (mem_kwLevelFinset.mpr (h.symm.trans hN))).symm
  rw [h_in_fin, h_out_fin, h_in.tsum_eq, h_out.tsum_eq, mul_sum]
  exact sum_congr rfl fun j hj ↦
    kwClosedRate_station_local_balance mu0 hP_row hlam hmu hpsi hrho (mem_filter.mp hj).2

/-- Level-`N` normalizing constant `∑ n ∈ kwLevelFinset J N, w n * ∏ j, rho j ^ (n j)`. -/
def kwNormConst (w : (Fin J → ℕ) → ℝ) (rho : Fin J → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ kwLevelFinset J N, w n * ∏ j : Fin J, rho j ^ n j

lemma kwNormConst_def (w : (Fin J → ℕ) → ℝ) (rho : Fin J → ℝ) (N : ℕ) :
    kwNormConst w rho N = ∑ n ∈ kwLevelFinset J N, w n * ∏ j : Fin J, rho j ^ n j := rfl

@[simp, grind =] lemma kwNormConst_zero (w : (Fin J → ℕ) → ℝ) (rho : Fin J → ℝ) :
    kwNormConst w rho 0 = w 0 := by simp [kwNormConst_def]

theorem kwNormConst_pos [NeZero J] {w : (Fin J → ℕ) → ℝ} {rho : Fin J → ℝ}
    (hw : ∀ n, 0 < w n) (hrho : ∀ j, 0 < rho j) (N : ℕ) : 0 < kwNormConst w rho N := by
  rw [kwNormConst_def]
  have hmem : (Pi.single 0 N : Fin J → ℕ) ∈ kwLevelFinset J N := by
    rw [mem_kwLevelFinset, Finset.sum_pi_single']; simp
  exact sum_pos' (fun n _ ↦ mul_nonneg (hw n).le (prod_nonneg fun j _ ↦ pow_nonneg (hrho j).le _))
    ⟨Pi.single 0 N, hmem, mul_pos (hw _) (prod_pos fun j _ ↦ pow_pos (hrho j) _)⟩

/-- **Total stationary level mass**: `∑ n ∈ kwLevelFinset J N, kwStatWeight phi mu0 rho n =
mu0 ^ N * kwNormConst phi rho N`. -/
theorem sum_kwStatWeight_kwLevelFinset (phi : (Fin J → ℕ) → ℝ) (mu0 : ℝ) (rho : Fin J → ℝ)
    (N : ℕ) :
    ∑ n ∈ kwLevelFinset J N, kwStatWeight phi mu0 rho n = mu0 ^ N * kwNormConst phi rho N := by
  rw [kwNormConst_def, mul_sum]; refine sum_congr rfl fun n hn ↦ ?_
  rw [kwStatWeight_apply, show mu0 ^ N * (phi n * ∏ j : Fin J, rho j ^ n j) =
    phi n * (mu0 ^ N * ∏ j : Fin J, rho j ^ n j) by ring]
  congr 1; simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, mem_kwLevelFinset.mp hn]

/-- **Norton upward flux aggregation**: total stationary upward flux from level `N` to `N + 1`
equals `(1 - P 0 0) * (mu 0) ^ (N + 1) * kwNormConst psi rho N`. -/
theorem kwOpenRate_norton_upward_flux {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    {mu : Fin (J + 1) → ℝ} {psi phi : (Fin J → ℕ) → ℝ} {rho : Fin J → ℝ}
    (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1) (hphi : ∀ n, phi n ≠ 0)
    (N : ℕ) :
    ∑ n ∈ kwLevelFinset J N, kwStatWeight phi (mu 0) rho n *
          ∑ n' ∈ kwLevelFinset J (N + 1), kwOpenRate P mu psi phi n n' =
      (1 - P 0 0) * (mu 0) ^ (N + 1) * kwNormConst psi rho N := by
  have h0 : ∑ j : Fin J, P 0 j.succ = 1 - P 0 0 := by
    have h := hP_row 0; rw [Fin.sum_univ_succ] at h; linarith
  have hstep : ∀ n ∈ kwLevelFinset J N,
      ∑ n' ∈ kwLevelFinset J (N + 1), kwOpenRate P mu psi phi n n' =
        mu 0 * (1 - P 0 0) * (psi n / phi n) := fun n hn ↦ by
    rw [sum_congr rfl fun n' _ ↦ kwOpenRate_def P mu psi phi n n']; simp only [sum_add_distrib]
    have h2 : ∑ x ∈ kwLevelFinset J (N + 1), ∑ i : Fin J,
        (if n = x + e1 i then mu i.succ * P i.succ 0 * (psi x / phi n) else 0) = 0 :=
      sum_eq_zero fun x hx ↦ sum_eq_zero fun i _ ↦ ite_eq_right fun heq ↦ by
        have hs := congr_arg (fun f ↦ ∑ k : Fin J, f k) heq
        rw [mem_kwLevelFinset.mp hn, sum_add_e1, mem_kwLevelFinset.mp hx] at hs; omega
    have h3 : ∑ x ∈ kwLevelFinset J (N + 1), ∑ i : Fin J, ∑ j ∈ univ.erase i,
        (if 0 < n i ∧ x + e1 i = n + e1 j then
          mu i.succ * P i.succ j.succ * (psi (n - e1 i) / phi n) else 0) = 0 :=
      sum_eq_zero fun x hx ↦ sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦
        ite_eq_right fun ⟨_, heq⟩ ↦ by
          have hs := congr_arg (fun f ↦ ∑ k : Fin J, f k) heq
          rw [sum_add_e1, sum_add_e1, mem_kwLevelFinset.mp hx, mem_kwLevelFinset.mp hn] at hs; omega
    rw [h2, h3, add_zero, add_zero, sum_comm]
    calc ∑ j : Fin J, ∑ x ∈ kwLevelFinset J (N + 1),
          (if x = n + e1 j then mu 0 * P 0 j.succ * (psi n / phi n) else 0)
        = ∑ j : Fin J, mu 0 * P 0 j.succ * (psi n / phi n) := sum_congr rfl fun j _ ↦
          (sum_ite_eq' _ _ _).trans <|
            ite_eq_left (mem_kwLevelFinset.mpr (by rw [sum_add_e1, mem_kwLevelFinset.mp hn]))
      _ = mu 0 * (1 - P 0 0) * (psi n / phi n) := by rw [← sum_mul, ← mul_sum, h0]
  calc ∑ n ∈ kwLevelFinset J N, kwStatWeight phi (mu 0) rho n *
          ∑ n' ∈ kwLevelFinset J (N + 1), kwOpenRate P mu psi phi n n'
      = ∑ n ∈ kwLevelFinset J N, (1 - P 0 0) * mu 0 * kwStatWeight psi (mu 0) rho n :=
        sum_congr rfl fun n hn ↦ by
          rw [hstep n hn, kwStatWeight_apply, kwStatWeight_apply]; field_simp [hphi n]
    _ = (1 - P 0 0) * (mu 0) ^ (N + 1) * kwNormConst psi rho N := by
        rw [← mul_sum, sum_kwStatWeight_kwLevelFinset, pow_succ]; ring

/-- Conditional aggregate arrival flux at level `N`. -/
theorem kwOpenRate_norton_conditional_arrival_flux [NeZero J]
    {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} {mu : Fin (J + 1) → ℝ}
    {psi phi : (Fin J → ℕ) → ℝ} {rho : Fin J → ℝ}
    (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1) (hmu0 : 0 < mu 0)
    (hphi : ∀ n, 0 < phi n) (hrho : ∀ j, 0 < rho j) (N : ℕ) :
    (∑ n ∈ kwLevelFinset J N, kwStatWeight phi (mu 0) rho n *
        ∑ n' ∈ kwLevelFinset J (N + 1), kwOpenRate P mu psi phi n n') /
      (∑ n ∈ kwLevelFinset J N, kwStatWeight phi (mu 0) rho n) =
      (1 - P 0 0) * mu 0 * kwNormConst psi rho N / kwNormConst phi rho N := by
  rw [kwOpenRate_norton_upward_flux hP_row (fun n ↦ (hphi n).ne') N,
    sum_kwStatWeight_kwLevelFinset, pow_succ]
  field_simp [pow_ne_zero N hmu0.ne', (kwNormConst_pos hphi hrho N).ne']

/-- **Norton downward flux aggregation**: total stationary downward flux from level `N + 1` to
level `N` equals `(1 - P 0 0) * (mu 0) ^ (N + 1) * kwNormConst psi rho N`. -/
theorem kwOpenRate_norton_downward_flux {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    {mu : Fin (J + 1) → ℝ} {psi phi : (Fin J → ℕ) → ℝ} {lam rho : Fin J → ℝ}
    (hlam : IsKellyTrafficSolution P lam) (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1)
    (hmu : ∀ j : Fin J, mu j.succ ≠ 0) (hphi : ∀ n, phi n ≠ 0)
    (hrho : ∀ j : Fin J, rho j = lam j / mu j.succ) (N : ℕ) :
    ∑ n ∈ kwLevelFinset J (N + 1), kwStatWeight phi (mu 0) rho n *
          ∑ n' ∈ kwLevelFinset J N, kwOpenRate P mu psi phi n n' =
      (1 - P 0 0) * (mu 0) ^ (N + 1) * kwNormConst psi rho N := by
  have hrate : ∀ n ∈ kwLevelFinset J (N + 1), ∀ n' ∈ kwLevelFinset J N,
      kwOpenRate P mu psi phi n n' = ∑ i : Fin J, if n = n' + e1 i then
        mu i.succ * P i.succ 0 * (psi n' / phi n) else 0 := fun n hn n' hn' ↦ by
    rw [kwOpenRate_def]
    have h1 : ∑ j : Fin J, (if n' = n + e1 j then mu 0 * P 0 j.succ * (psi n / phi n) else 0) = 0 :=
      sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ by
        have hs := congr_arg (fun f ↦ ∑ k : Fin J, f k) heq
        rw [mem_kwLevelFinset.mp hn', sum_add_e1, mem_kwLevelFinset.mp hn] at hs; omega
    have h3 : ∑ i : Fin J, ∑ j ∈ univ.erase i, (if 0 < n i ∧ n' + e1 i = n + e1 j then
        mu i.succ * P i.succ j.succ * (psi (n - e1 i) / phi n) else 0) = 0 :=
      sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨_, heq⟩ ↦ by
        have hs := congr_arg (fun f ↦ ∑ k : Fin J, f k) heq
        rw [sum_add_e1, sum_add_e1, mem_kwLevelFinset.mp hn', mem_kwLevelFinset.mp hn] at hs; omega
    rw [h1, h3, zero_add, add_zero]
  calc ∑ n ∈ kwLevelFinset J (N + 1), kwStatWeight phi (mu 0) rho n *
          ∑ n' ∈ kwLevelFinset J N, kwOpenRate P mu psi phi n n'
      = ∑ n ∈ kwLevelFinset J (N + 1), ∑ n' ∈ kwLevelFinset J N, ∑ i : Fin J,
          if n = n' + e1 i then kwStatWeight phi (mu 0) rho n *
            (mu i.succ * P i.succ 0 * (psi n' / phi n)) else 0 :=
        sum_congr rfl fun n hn ↦ by
          rw [mul_sum]; refine sum_congr rfl fun n' hn' ↦ ?_
          rw [hrate n hn n' hn', mul_sum]; exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    _ = ∑ n' ∈ kwLevelFinset J N, ∑ i : Fin J, ∑ n ∈ kwLevelFinset J (N + 1),
          if n = n' + e1 i then kwStatWeight phi (mu 0) rho n *
            (mu i.succ * P i.succ 0 * (psi n' / phi n)) else 0 :=
        by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ n' ∈ kwLevelFinset J N, ∑ i : Fin J, kwStatWeight phi (mu 0) rho (n' + e1 i) *
          (mu i.succ * P i.succ 0 * (psi n' / phi (n' + e1 i))) :=
        sum_congr rfl fun n' hn' ↦ sum_congr rfl fun i _ ↦ (sum_ite_eq' _ _ _).trans <|
          ite_eq_left (mem_kwLevelFinset.mpr (by rw [sum_add_e1, mem_kwLevelFinset.mp hn']))
    _ = ∑ n' ∈ kwLevelFinset J N, mu 0 * (∑ i : Fin J, lam i * P i.succ 0) *
          kwStatWeight psi (mu 0) rho n' := sum_congr rfl fun n' _ ↦ by
        have hs : ∑ i : Fin J, kwStatWeight phi (mu 0) rho (n' + e1 i) *
              (mu i.succ * P i.succ 0 * (psi n' / phi (n' + e1 i))) =
            ∑ i : Fin J, mu 0 * (lam i * P i.succ 0) * kwPalmWeight psi (mu 0) rho n' :=
          sum_congr rfl fun i _ ↦ statWeight_mul_step_rate (psi := psi) (phi := phi)
            (mu0 := mu 0) n' i (mu i.succ) (lam i) (P i.succ 0) (hphi _) (hmu i) (hrho i)
        rw [hs, ← sum_mul, ← mul_sum, kwPalmWeight_apply, kwStatWeight_apply]
    _ = (1 - P 0 0) * (mu 0) ^ (N + 1) * kwNormConst psi rho N := by
        rw [sum_mul_exit_eq_one_sub_zero_zero hP_row hlam, ← mul_sum,
          sum_kwStatWeight_kwLevelFinset, pow_succ]; ring

/-- Conditional aggregate departure flux at level `N ≥ 1`. -/
theorem kwOpenRate_norton_conditional_departure_flux [NeZero J]
    {P : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} {mu : Fin (J + 1) → ℝ}
    {psi phi : (Fin J → ℕ) → ℝ} {lam rho : Fin J → ℝ}
    (hlam : IsKellyTrafficSolution P lam) (hP_row : ∀ u : Fin (J + 1), ∑ v : Fin (J + 1), P u v = 1)
    (hmu0 : 0 < mu 0) (hmu : ∀ j : Fin J, mu j.succ ≠ 0) (hphi : ∀ n, 0 < phi n)
    (hrho : ∀ j, 0 < rho j) (hrho_eq : ∀ j : Fin J, rho j = lam j / mu j.succ)
    {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ kwLevelFinset J N, kwStatWeight phi (mu 0) rho n *
        ∑ n' ∈ kwLevelFinset J (N - 1), kwOpenRate P mu psi phi n n') /
      (∑ n ∈ kwLevelFinset J N, kwStatWeight phi (mu 0) rho n) =
      (1 - P 0 0) * kwNormConst psi rho (N - 1) / kwNormConst phi rho N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Nat.succ_sub_one,
    kwOpenRate_norton_downward_flux hlam hP_row hmu (fun n ↦ (hphi n).ne') hrho_eq M,
    sum_kwStatWeight_kwLevelFinset]
  field_simp [pow_ne_zero (M + 1) hmu0.ne', (kwNormConst_pos hphi hrho (M + 1)).ne']
end NormalizingConstantsAndNorton

end ProbabilityTheory
