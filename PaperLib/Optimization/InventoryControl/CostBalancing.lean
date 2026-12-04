module

public import PaperLib.Optimization.InventoryControl.Model
public import PaperLib.Optimization.InventoryControl.CostStructure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Stochastic Inventory Control: Marginal Cost Accounting and Cost-Balancing Policy

Marginal cost accounting and the randomized cost-balancing Markov policy of
Levi--Pál--Roundy--Shmoys (2007) and Levi--Shi (2013) for single-location finite-horizon
stochastic inventory control with fixed-plus-linear ordering costs
`c(z) = K * 1_{z > 0} + m * z` (`0 ≤ K`, `0 ≤ m`) and piecewise-linear holding/backorder
costs `r(z) = a * max 0 z + b * max 0 (-z)` (`0 < a`, `m ≤ b`).

## Main declarations

- `Optimization.InventoryControl.pwLinearHoldingCost`,
  `isRegularHoldingCost_pwLinearHoldingCost`, `adjHoldingWeight`, `adjBacklogWeight`,
  `cumDemRange`, `scalarState`, `marginalHoldingCost`, `oneStepBacklogCost`, `initialConst`,
  `marginalHoldingCost_eq_posPart_sub`, `sum_stageCost_pwLinear_eq_marginal`.
- `Optimization.InventoryControl.expMarginalHolding`, `expOneStepBacklog`,
  `balancingOrder`, `balancingCost`, `holdingKOrder`, `balancingProb`,
  `costBalancing_params_spec`, `costBalancingPolicy`, `costBalancingPolicy_isMarkov`,
  `costBalancingPolicy_apply`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

/-! ### 1. Marginal cost accounting and exact cost transformation -/

section MarginalAccounting

/-- Piecewise-linear holding and backorder cost `a * max 0 z + b * max 0 (-z)`. -/
def pwLinearHoldingCost (a b z : ℝ) : ℝ := a * max 0 z + b * max 0 (-z)

lemma pwLinearHoldingCost_def (a b z : ℝ) :
    pwLinearHoldingCost a b z = a * max 0 z + b * max 0 (-z) := by rfl

lemma pwLinearHoldingCost_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ) :
    0 ≤ pwLinearHoldingCost a b z := by
  rw [pwLinearHoldingCost_def]
  exact add_nonneg (mul_nonneg ha (le_max_left 0 z)) (mul_nonneg hb (le_max_left 0 (-z)))

lemma continuous_pwLinearHoldingCost (a b : ℝ) : Continuous (pwLinearHoldingCost a b) := by
  unfold pwLinearHoldingCost
  exact (continuous_const.mul (continuous_const.max continuous_id)).add
    (continuous_const.mul (continuous_const.max continuous_neg))

lemma measurable_pwLinearHoldingCost (a b : ℝ) : Measurable (pwLinearHoldingCost a b) :=
  (continuous_pwLinearHoldingCost a b).measurable

/-- Piecewise-linear holding/backorder cost is regular when `0 < a` and `0 < b`. -/
theorem isRegularHoldingCost_pwLinearHoldingCost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsRegularHoldingCost (pwLinearHoldingCost a b) := by
  refine isRegularHoldingCost_iff.mpr ⟨pwLinearHoldingCost_nonneg ha.le hb.le, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ t s ht hs _ ↦ ?_⟩
    simp only [pwLinearHoldingCost_def, smul_eq_mul]
    have hpos : max 0 (t * x + s * y) ≤ t * max 0 x + s * max 0 y := by
      refine max_le (by positivity) ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 x) ht)
        (mul_le_mul_of_nonneg_left (le_max_right 0 y) hs)
    have hneg : max 0 (-(t * x + s * y)) ≤ t * max 0 (-x) + s * max 0 (-y) := by
      refine max_le (by positivity) ?_
      have h1 : -(t * x + s * y) = t * (-x) + s * (-y) := by ring
      rw [h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 (-x)) ht)
        (mul_le_mul_of_nonneg_left (le_max_right 0 (-y)) hs)
    nlinarith
  · have hmin : 0 < min a b := lt_min ha hb
    have htend : Tendsto (fun z : ℝ ↦ min a b * ‖z‖) (cocompact ℝ) atTop :=
      Tendsto.const_mul_atTop hmin tendsto_norm_cocompact_atTop
    refine tendsto_atTop_mono (fun z ↦ ?_) htend
    rw [pwLinearHoldingCost_def, Real.norm_eq_abs]
    have habs : |z| = max 0 z + max 0 (-z) := by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz, max_eq_right hz, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonpos hz, max_eq_left hz, max_eq_right (by linarith)]; ring
    rw [habs, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left a b) (le_max_left 0 z))
      (mul_le_mul_of_nonneg_right (min_le_right a b) (le_max_left 0 (-z)))

/-- Effective terminal-adjusted holding weight at period `n` over horizon `N`. -/
def adjHoldingWeight (N : ℕ) (a m : ℝ) (n : ℕ) : ℝ := if n + 1 = N then a + m else a

lemma adjHoldingWeight_def (N : ℕ) (a m : ℝ) (n : ℕ) :
    adjHoldingWeight N a m n = if n + 1 = N then a + m else a := by rfl

lemma adjHoldingWeight_nonneg {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (n : ℕ) :
    0 ≤ adjHoldingWeight N a m n := by
  rw [adjHoldingWeight_def]; split_ifs <;> linarith

lemma adjHoldingWeight_pos {N : ℕ} {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (n : ℕ) :
    0 < adjHoldingWeight N a m n := by
  rw [adjHoldingWeight_def]; split_ifs <;> linarith

/-- Effective terminal-adjusted backlog weight at period `n` over horizon `N`. -/
def adjBacklogWeight (N : ℕ) (b m : ℝ) (n : ℕ) : ℝ := if n + 1 = N then b - m else b

lemma adjBacklogWeight_def (N : ℕ) (b m : ℝ) (n : ℕ) :
    adjBacklogWeight N b m n = if n + 1 = N then b - m else b := by rfl

lemma adjBacklogWeight_nonneg {N : ℕ} {b m : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b) (n : ℕ) :
    0 ≤ adjBacklogWeight N b m n := by
  rw [adjBacklogWeight_def]; split_ifs <;> linarith

/-- Cumulative demand from period `k` through period `n` inclusive. -/
def cumDemRange (w : ℕ → ℝ≥0) (k n : ℕ) : ℝ := ∑ j ∈ Finset.Icc k n, (w j : ℝ)

lemma cumDemRange_def (w : ℕ → ℝ≥0) (k n : ℕ) :
    cumDemRange w k n = ∑ j ∈ Finset.Icc k n, (w j : ℝ) := by rfl

lemma cumDemRange_nonneg (w : ℕ → ℝ≥0) (k n : ℕ) : 0 ≤ cumDemRange w k n :=
  Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

/-- Scalar inventory state after `k` periods under order vector `u : Fin N → ℝ≥0` and
demand path `w : ℕ → ℝ≥0`. -/
def scalarState (x₀ : ℝ) {N : ℕ} (u : Fin N → ℝ≥0) (w : ℕ → ℝ≥0) (k : ℕ) : ℝ :=
  x₀ + ∑ j : Fin N, if (j : ℕ) < k then ((u j : ℝ) - (w j : ℝ)) else 0

lemma scalarState_def (x₀ : ℝ) {N : ℕ} (u : Fin N → ℝ≥0) (w : ℕ → ℝ≥0) (k : ℕ) :
    scalarState x₀ u w k =
      x₀ + ∑ j : Fin N, if (j : ℕ) < k then ((u j : ℝ) - (w j : ℝ)) else 0 := by rfl

@[simp, grind =]
lemma scalarState_zero (x₀ : ℝ) {N : ℕ} (u : Fin N → ℝ≥0) (w : ℕ → ℝ≥0) :
    scalarState x₀ u w 0 = x₀ := by simp [scalarState_def]

lemma scalarState_succ (x₀ : ℝ) {N : ℕ} (u : Fin N → ℝ≥0) (w : ℕ → ℝ≥0) (k : Fin N) :
    scalarState x₀ u w ((k : ℕ) + 1) = scalarState x₀ u w k + (u k : ℝ) - (w k : ℝ) := by
  simp only [scalarState_def]
  have hsum : (∑ j : Fin N, if (j : ℕ) < (k : ℕ) + 1 then ((u j : ℝ) - (w j : ℝ)) else 0) =
      (∑ j : Fin N, if (j : ℕ) < (k : ℕ) then ((u j : ℝ) - (w j : ℝ)) else 0) +
        ((u k : ℝ) - (w k : ℝ)) := by
    have hpt : ∀ j : Fin N,
        (if (j : ℕ) < (k : ℕ) + 1 then ((u j : ℝ) - (w j : ℝ)) else 0) =
          (if (j : ℕ) < (k : ℕ) then ((u j : ℝ) - (w j : ℝ)) else 0) +
            (if j = k then ((u j : ℝ) - (w j : ℝ)) else 0) := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
        have hiff : ((j : ℕ) < (k : ℕ) + 1) ↔ ((j : ℕ) < (k : ℕ)) := by omega
        simp [hjk, hiff]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  linarith

/-- `scalarState` agrees with coordinate `i` of `invState` along any `Fin N` trajectory. -/
lemma scalarState_eq_invState {M N : ℕ} (x₀ : Fin M → ℝ) (u : Fin N → Fin M → ℝ≥0)
    (w : ℕ → Fin M → ℝ≥0) (i : Fin M) {k : ℕ} (hk : k ≤ N) :
    scalarState (x₀ i) (fun j ↦ u j i) (fun t ↦ w t i) k =
      invState x₀ k (fun j ↦ u (Fin.castLE hk j)) w i := by
  induction k with
  | zero => simp [invState_zero]
  | succ k ih =>
    have hk' : k < N := Nat.lt_of_succ_le hk
    rw [scalarState_succ _ _ _ ⟨k, hk'⟩, ih (Nat.le_of_lt hk')]
    have hinit := invState_succ_init x₀ k (fun j ↦ u (Fin.castLE hk j)) w i
    have h1 : Fin.init (fun j : Fin (k + 1) ↦ u (Fin.castLE hk j)) =
        fun j : Fin k ↦ u (Fin.castLE (Nat.le_of_lt hk') j) := by
      ext j l; simp [Fin.init_def]
    have h2 : Fin.castLE hk (Fin.last k) = ⟨k, hk'⟩ := by ext; rfl
    rw [h1, h2] at hinit
    linarith

/-- Marginal holding cost attributable to ordering `u` at period `k` from state `x` over
remaining periods `k ≤ n < N`. -/
def marginalHoldingCost (N : ℕ) (a m : ℝ) (k : ℕ) (x u : ℝ) (w : ℕ → ℝ≥0) : ℝ :=
  ∑ n ∈ Finset.Ico k N, adjHoldingWeight N a m n * max 0 (u - max 0 (cumDemRange w k n - x))

lemma marginalHoldingCost_def (N : ℕ) (a m : ℝ) (k : ℕ) (x u : ℝ) (w : ℕ → ℝ≥0) :
    marginalHoldingCost N a m k x u w =
      ∑ n ∈ Finset.Ico k N,
        adjHoldingWeight N a m n * max 0 (u - max 0 (cumDemRange w k n - x)) := by rfl

lemma marginalHoldingCost_nonneg {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (k : ℕ) (x u : ℝ) (w : ℕ → ℝ≥0) : 0 ≤ marginalHoldingCost N a m k x u w :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (adjHoldingWeight_nonneg ha hm n) (le_max_left 0 _)

@[simp, grind =]
lemma marginalHoldingCost_zero (N : ℕ) (a m : ℝ) (k : ℕ) (x : ℝ) (w : ℕ → ℝ≥0) :
    marginalHoldingCost N a m k x 0 w = 0 := by
  rw [marginalHoldingCost_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hle : 0 - max 0 (cumDemRange w k n - x) ≤ 0 := by
    linarith [le_max_left 0 (cumDemRange w k n - x)]
  rw [max_eq_left hle, mul_zero]

/-- One-step terminal-adjusted backlog cost incurred at period `k` from state `x` and order `u`. -/
def oneStepBacklogCost (N : ℕ) (b m : ℝ) (k : ℕ) (x u : ℝ) (w : ℕ → ℝ≥0) : ℝ :=
  adjBacklogWeight N b m k * max 0 ((w k : ℝ) - (x + u))

lemma oneStepBacklogCost_def (N : ℕ) (b m : ℝ) (k : ℕ) (x u : ℝ) (w : ℕ → ℝ≥0) :
    oneStepBacklogCost N b m k x u w =
      adjBacklogWeight N b m k * max 0 ((w k : ℝ) - (x + u)) := by rfl

lemma oneStepBacklogCost_nonneg {N : ℕ} {b m : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b)
    (k : ℕ) (x u : ℝ) (w : ℕ → ℝ≥0) : 0 ≤ oneStepBacklogCost N b m k x u w :=
  mul_nonneg (adjBacklogWeight_nonneg hm hmb k) (le_max_left 0 _)

/-- Policy-independent initial-inventory constant in the marginal cost decomposition. -/
def initialConst (N : ℕ) (a m : ℝ) (x₀ : ℝ) (w : ℕ → ℝ≥0) : ℝ :=
  m * max 0 (cumDemRange w 0 (N - 1) - x₀) +
    ∑ n ∈ Finset.range N, a * max 0 (x₀ - cumDemRange w 0 n)

lemma initialConst_def (N : ℕ) (a m : ℝ) (x₀ : ℝ) (w : ℕ → ℝ≥0) :
    initialConst N a m x₀ w =
      m * max 0 (cumDemRange w 0 (N - 1) - x₀) +
        ∑ n ∈ Finset.range N, a * max 0 (x₀ - cumDemRange w 0 n) := by rfl

lemma initialConst_nonneg {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (x₀ : ℝ) (w : ℕ → ℝ≥0) : 0 ≤ initialConst N a m x₀ w :=
  add_nonneg (mul_nonneg hm (le_max_left 0 _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ha (le_max_left 0 _))

/-- Scalar positive-part identity underlying marginal holding cost accounting:
for `0 ≤ u`, `max 0 (u - max 0 (D - x)) = max 0 (x + u - D) - max 0 (x - D)`. -/
lemma posPart_sub_posPart_eq {x u D : ℝ} (hu : 0 ≤ u) :
    max 0 (u - max 0 (D - x)) = max 0 (x + u - D) - max 0 (x - D) := by
  rcases le_or_gt D x with hDx | hDx
  · rw [max_eq_left (by linarith : D - x ≤ 0), sub_zero, max_eq_right hu,
      max_eq_right (by linarith : 0 ≤ x + u - D), max_eq_right (by linarith : 0 ≤ x - D)]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ D - x), max_eq_left (by linarith : x - D ≤ 0), sub_zero]
    congr 1; ring

/-- Exact positive-part difference representation of `marginalHoldingCost` for `0 ≤ u`. -/
lemma marginalHoldingCost_eq_posPart_sub (N : ℕ) (a m : ℝ) (k : ℕ) (x : ℝ) {u : ℝ}
    (hu : 0 ≤ u) (w : ℕ → ℝ≥0) :
    marginalHoldingCost N a m k x u w =
      ∑ n ∈ Finset.Ico k N,
        adjHoldingWeight N a m n *
          (max 0 (x + u - cumDemRange w k n) - max 0 (x - cumDemRange w k n)) := by
  rw [marginalHoldingCost_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [posPart_sub_posPart_eq hu]

private lemma cumDemRange_split (w : ℕ → ℝ≥0) {k n : ℕ} (hkn : k ≤ n) :
    cumDemRange w 0 n = (∑ j ∈ Finset.range k, (w j : ℝ)) + cumDemRange w k n := by
  simp only [cumDemRange_def]
  have hdisj : Disjoint (Finset.range k) (Finset.Icc k n) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
  have hunion : Finset.range k ∪ Finset.Icc k n = Finset.Icc 0 n := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma scalarState_sub_cumDemRange (x₀ : ℝ) {N : ℕ} (u : Fin N → ℝ≥0) (w : ℕ → ℝ≥0)
    {k n : ℕ} (hkn : k ≤ n) (hn : n < N) :
    scalarState x₀ u w k - cumDemRange w k n =
      x₀ + (∑ j : Fin N, if (j : ℕ) < k then (u j : ℝ) else 0) - cumDemRange w 0 n := by
  have hkN : k ≤ N := hkn.trans hn.le
  rw [scalarState_def, cumDemRange_split w hkn]
  have hsplit : (∑ j : Fin N, if (j : ℕ) < k then ((u j : ℝ) - (w j : ℝ)) else 0) =
      (∑ j : Fin N, if (j : ℕ) < k then (u j : ℝ) else 0) -
        (∑ j : Fin N, if (j : ℕ) < k then (w j : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  have hw_filt : (∑ j : Fin N, if (j : ℕ) < k then (w j : ℝ) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), (w j : ℝ) := by
    rw [Finset.sum_filter]
  have hw_eq2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), (w j : ℝ) =
      ∑ j ∈ Finset.range k, (w j : ℝ) := by
    refine Finset.sum_bij (fun (j : Fin N) _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm
      exact ⟨⟨m, (Finset.mem_range.mp hm).trans_le hkN⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    · intro j _; rfl
  linarith [hw_filt, hw_eq2]

/-- Exact finite-horizon telescoping identity decomposing total fixed-plus-linear ordering and
piecewise-linear holding/backorder costs into `initialConst` plus marginal holding, fixed
ordering, and one-step backlog costs. -/
theorem sum_stageCost_pwLinear_eq_marginal {N : ℕ} (hN : 1 ≤ N)
    (K a b m x₀ : ℝ) (u : Fin N → ℝ≥0) (w : ℕ → ℝ≥0) :
    ∑ k : Fin N,
        (K * (if 0 < (u k : ℝ) then 1 else 0) + m * (u k : ℝ) +
          pwLinearHoldingCost a b (scalarState x₀ u w ((k : ℕ) + 1))) =
      initialConst N a m x₀ w +
        ∑ k : Fin N,
          (K * (if 0 < (u k : ℝ) then 1 else 0) +
            marginalHoldingCost N a m k (scalarState x₀ u w k) (u k) w +
            oneStepBacklogCost N b m k (scalarState x₀ u w k) (u k) w) := by
  let U : ℕ → ℝ := fun k ↦ ∑ j : Fin N, if (j : ℕ) < k then (u j : ℝ) else 0
  have hU0 : U 0 = 0 := by simp [U]
  have hUN : U N = ∑ k : Fin N, (u k : ℝ) := by
    simp [U]
  have hUsucc : ∀ k : Fin N, U ((k : ℕ) + 1) = U k + (u k : ℝ) := by
    intro k
    have hpt : ∀ j : Fin N,
        (if (j : ℕ) < (k : ℕ) + 1 then (u j : ℝ) else 0) =
          (if (j : ℕ) < (k : ℕ) then (u j : ℝ) else 0) + (if j = k then (u j : ℝ) else 0) := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
        have hiff : ((j : ℕ) < (k : ℕ) + 1) ↔ ((j : ℕ) < (k : ℕ)) := by omega
        simp [hjk, hiff]
    simp only [U]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hx_eq : ∀ n : Fin N, scalarState x₀ u w ((n : ℕ) + 1) =
      x₀ + U ((n : ℕ) + 1) - cumDemRange w 0 n := by
    intro n
    have h1 := scalarState_sub_cumDemRange x₀ u w (le_refl (n : ℕ)) n.isLt
    have h2 : cumDemRange w n n = (w n : ℝ) := by simp [cumDemRange_def]
    rw [scalarState_succ _ _ _ n, hUsucc n]
    linarith [h1, h2]
  have hH_sum : ∑ k : Fin N, marginalHoldingCost N a m k (scalarState x₀ u w k) (u k) w =
      ∑ n ∈ Finset.range N, adjHoldingWeight N a m n *
        (max 0 (x₀ + U (n + 1) - cumDemRange w 0 n) - max 0 (x₀ - cumDemRange w 0 n)) := by
    have hrewrite : ∀ k : Fin N,
        marginalHoldingCost N a m k (scalarState x₀ u w k) (u k) w =
          ∑ n ∈ Finset.range N, if (k : ℕ) ≤ n then
            adjHoldingWeight N a m n *
              (max 0 (x₀ + U ((k : ℕ) + 1) - cumDemRange w 0 n) -
                max 0 (x₀ + U k - cumDemRange w 0 n)) else 0 := by
      intro k
      rw [marginalHoldingCost_eq_posPart_sub N a m k _ (NNReal.coe_nonneg (u k)) w]
      have hIco : Finset.Ico (k : ℕ) N = (Finset.range N).filter (fun n ↦ (k : ℕ) ≤ n) := by
        ext n; simp [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hIco, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      split_ifs with hkn
      · have hsub := scalarState_sub_cumDemRange x₀ u w hkn (Finset.mem_range.mp hn)
        have hsub' : scalarState x₀ u w k + (u k : ℝ) - cumDemRange w k n =
            x₀ + U ((k : ℕ) + 1) - cumDemRange w 0 n := by
          rw [hUsucc k]; linarith
        rw [hsub, hsub']
      · rfl
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n < N := Finset.mem_range.mp hn
    have htele : (∑ k : Fin N, if (k : ℕ) ≤ n then
        adjHoldingWeight N a m n *
          (max 0 (x₀ + U ((k : ℕ) + 1) - cumDemRange w 0 n) -
            max 0 (x₀ + U k - cumDemRange w 0 n)) else 0) =
        adjHoldingWeight N a m n *
          ∑ k ∈ Finset.range (n + 1),
            (max 0 (x₀ + U (k + 1) - cumDemRange w 0 n) -
              max 0 (x₀ + U k - cumDemRange w 0 n)) := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (k : Fin N) _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro m hm
        exact ⟨⟨m, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans_lt hnN⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩,
          rfl⟩
      · intro k _; rfl
    rw [htele, Finset.sum_range_sub (fun t ↦ max 0 (x₀ + U t - cumDemRange w 0 n)) (n + 1),
      hU0, add_zero]
  have hlast_mem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hH_split : ∑ n ∈ Finset.range N, adjHoldingWeight N a m n *
        (max 0 (x₀ + U (n + 1) - cumDemRange w 0 n) - max 0 (x₀ - cumDemRange w 0 n)) =
      (∑ n ∈ Finset.range N, a * max 0 (x₀ + U (n + 1) - cumDemRange w 0 n)) -
        (∑ n ∈ Finset.range N, a * max 0 (x₀ - cumDemRange w 0 n)) +
        m * (max 0 (x₀ + U N - cumDemRange w 0 (N - 1)) -
          max 0 (x₀ - cumDemRange w 0 (N - 1))) := by
    have hpt : ∀ n ∈ Finset.range N,
        adjHoldingWeight N a m n *
          (max 0 (x₀ + U (n + 1) - cumDemRange w 0 n) - max 0 (x₀ - cumDemRange w 0 n)) =
        (a * max 0 (x₀ + U (n + 1) - cumDemRange w 0 n) - a * max 0 (x₀ - cumDemRange w 0 n)) +
          if n = N - 1 then m * (max 0 (x₀ + U (n + 1) - cumDemRange w 0 n) -
            max 0 (x₀ - cumDemRange w 0 n)) else 0 := by
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      have hiff : (n + 1 = N) ↔ (n = N - 1) := by omega
      rw [adjHoldingWeight_def, if_congr hiff rfl rfl]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hlast_mem h, Nat.sub_add_cancel hN]
  have hB_sum : ∑ k : Fin N, oneStepBacklogCost N b m k (scalarState x₀ u w k) (u k) w =
      (∑ k : Fin N, b * max 0 (-(scalarState x₀ u w ((k : ℕ) + 1)))) -
        m * max 0 (-(x₀ + U N - cumDemRange w 0 (N - 1))) := by
    let kLast : Fin N := ⟨N - 1, by omega⟩
    have hpt : ∀ k : Fin N,
        oneStepBacklogCost N b m k (scalarState x₀ u w k) (u k) w =
          b * max 0 (-(scalarState x₀ u w ((k : ℕ) + 1))) -
            if k = kLast then m * max 0 (-(scalarState x₀ u w ((k : ℕ) + 1))) else 0 := by
      intro k
      rw [oneStepBacklogCost_def, adjBacklogWeight_def]
      have harg : (w k : ℝ) - (scalarState x₀ u w k + (u k : ℝ)) =
          -(scalarState x₀ u w ((k : ℕ) + 1)) := by
        rw [scalarState_succ _ _ _ k]; ring
      rw [harg]
      have hiff : ((k : ℕ) + 1 = N) ↔ (k = kLast) := by
        constructor
        · intro h; apply Fin.ext; change (k : ℕ) = N - 1; omega
        · intro h; rw [h]; change (N - 1) + 1 = N; omega
      rw [if_congr hiff rfl rfl]
      split_ifs <;> ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ kLast) h]
    have hlast_x := hx_eq kLast
    change scalarState x₀ u w (N - 1 + 1) = x₀ + U (N - 1 + 1) - cumDemRange w 0 (N - 1) at hlast_x
    rw [Nat.sub_add_cancel hN] at hlast_x
    have hkLast_val : (kLast : ℕ) + 1 = N := by change (N - 1) + 1 = N; omega
    rw [hkLast_val, hlast_x]
  have hH_fin : ∑ k : Fin N, a * max 0 (scalarState x₀ u w ((k : ℕ) + 1)) =
      ∑ n ∈ Finset.range N, a * max 0 (x₀ + U (n + 1) - cumDemRange w 0 n) := by
    simp_rw [hx_eq]
    refine Finset.sum_bij (fun (k : Fin N) _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr k.isLt
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro n hn; exact ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩
    · intro k _; rfl
  -- Combine via the scalar identity z = max 0 z - max 0 (-z)
  have hsplit_z : ∀ z : ℝ, z = max 0 z - max 0 (-z) := fun z ↦ by
    rcases le_total 0 z with hz | hz
    · rw [max_eq_right hz, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hz, max_eq_right (by linarith)]; ring
  have hU_ident : U N =
      (max 0 (x₀ + U N - cumDemRange w 0 (N - 1)) -
        max 0 (-(x₀ + U N - cumDemRange w 0 (N - 1)))) -
      (max 0 (x₀ - cumDemRange w 0 (N - 1)) -
        max 0 (cumDemRange w 0 (N - 1) - x₀)) := by
    have h1 := hsplit_z (x₀ + U N - cumDemRange w 0 (N - 1))
    have h2 := hsplit_z (x₀ - cumDemRange w 0 (N - 1))
    have h3 : -(x₀ - cumDemRange w 0 (N - 1)) = cumDemRange w 0 (N - 1) - x₀ := by ring
    rw [h3] at h2
    linarith
  have hLHS : ∑ k : Fin N,
      (K * (if 0 < (u k : ℝ) then 1 else 0) + m * (u k : ℝ) +
        pwLinearHoldingCost a b (scalarState x₀ u w ((k : ℕ) + 1))) =
      (∑ k : Fin N, K * (if 0 < (u k : ℝ) then 1 else 0)) + m * U N +
        (∑ k : Fin N, a * max 0 (scalarState x₀ u w ((k : ℕ) + 1))) +
        (∑ k : Fin N, b * max 0 (-(scalarState x₀ u w ((k : ℕ) + 1)))) := by
    simp only [pwLinearHoldingCost_def, Finset.sum_add_distrib, ← Finset.mul_sum, hUN]
    ring
  have hRHS : initialConst N a m x₀ w +
      ∑ k : Fin N,
        (K * (if 0 < (u k : ℝ) then 1 else 0) +
          marginalHoldingCost N a m k (scalarState x₀ u w k) (u k) w +
          oneStepBacklogCost N b m k (scalarState x₀ u w k) (u k) w) =
      initialConst N a m x₀ w +
        (∑ k : Fin N, K * (if 0 < (u k : ℝ) then 1 else 0)) +
        (∑ k : Fin N, marginalHoldingCost N a m k (scalarState x₀ u w k) (u k) w) +
        (∑ k : Fin N, oneStepBacklogCost N b m k (scalarState x₀ u w k) (u k) w) := by
    simp only [Finset.sum_add_distrib]; ring
  have hmU : m * U N =
      m * (max 0 (x₀ + U N - cumDemRange w 0 (N - 1)) -
        max 0 (x₀ - cumDemRange w 0 (N - 1))) -
      m * max 0 (-(x₀ + U N - cumDemRange w 0 (N - 1))) +
      m * max 0 (cumDemRange w 0 (N - 1) - x₀) := by
    have h1 := congrArg (m * ·) hU_ident
    linarith [h1]
  rw [hLHS, hRHS, initialConst_def]
  linarith [hH_sum, hH_split, hB_sum, hH_fin, hmU]

end MarginalAccounting

/-! ### 2. Expected marginal costs, balancing parameters, and policy kernel -/

section CostBalancingPolicyDef

/-- Expected marginal holding cost of order `u` at period `k` from state `x` under scalar
demand law `μ`. -/
noncomputable def expMarginalHolding (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (a m : ℝ)
    (k : ℕ) (x u : ℝ) : ℝ :=
  ∫ w, marginalHoldingCost N a m k x u w ∂μ

lemma expMarginalHolding_def (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (a m : ℝ) (k : ℕ) (x u : ℝ) :
    expMarginalHolding μ N a m k x u = ∫ w, marginalHoldingCost N a m k x u w ∂μ := by rfl

/-- Expected one-step backlog cost at period `k` from state `x` and order `u` under scalar
demand law `μ`. -/
noncomputable def expOneStepBacklog (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (b m : ℝ)
    (k : ℕ) (x u : ℝ) : ℝ :=
  ∫ w, oneStepBacklogCost N b m k x u w ∂μ

lemma expOneStepBacklog_def (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (b m : ℝ) (k : ℕ) (x u : ℝ) :
    expOneStepBacklog μ N b m k x u = ∫ w, oneStepBacklogCost N b m k x u w ∂μ := by rfl

@[simp, grind =]
lemma expMarginalHolding_zero (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (a m : ℝ) (k : ℕ) (x : ℝ) :
    expMarginalHolding μ N a m k x 0 = 0 := by
  simp [expMarginalHolding_def]

lemma expMarginalHolding_nonneg (μ : Measure (ℕ → ℝ≥0)) {N : ℕ} {a m : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (k : ℕ) (x u : ℝ) :
    0 ≤ expMarginalHolding μ N a m k x u :=
  integral_nonneg fun w ↦ marginalHoldingCost_nonneg ha hm k x u w

lemma expOneStepBacklog_nonneg (μ : Measure (ℕ → ℝ≥0)) {N : ℕ} {b m : ℝ}
    (hm : 0 ≤ m) (hmb : m ≤ b) (k : ℕ) (x u : ℝ) :
    0 ≤ expOneStepBacklog μ N b m k x u :=
  integral_nonneg fun w ↦ oneStepBacklogCost_nonneg hm hmb k x u w

/-- Cost-balancing order quantity `û_k(x) := inf {u ≥ 0 | B_k(x, u) ≤ H_k(x, u)}`. -/
noncomputable def balancingOrder (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (a b m : ℝ)
    (k : ℕ) (x : ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ expOneStepBacklog μ N b m k x u ≤ expMarginalHolding μ N a m k x u}

lemma balancingOrder_def (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (a b m : ℝ) (k : ℕ) (x : ℝ) :
    balancingOrder μ N a b m k x =
      sInf {u : ℝ | 0 ≤ u ∧
        expOneStepBacklog μ N b m k x u ≤ expMarginalHolding μ N a m k x u} := by rfl

/-- Cost-balancing threshold `θ_k(x) := H_k(x, û_k(x))`. -/
noncomputable def balancingCost (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (a b m : ℝ)
    (k : ℕ) (x : ℝ) : ℝ :=
  expMarginalHolding μ N a m k x (balancingOrder μ N a b m k x)

lemma balancingCost_def (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (a b m : ℝ) (k : ℕ) (x : ℝ) :
    balancingCost μ N a b m k x =
      expMarginalHolding μ N a m k x (balancingOrder μ N a b m k x) := by rfl

/-- Holding-level order quantity `ũ_k(x) := inf {u ≥ 0 | K ≤ H_k(x, u)}`. -/
noncomputable def holdingKOrder (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (K a m : ℝ)
    (k : ℕ) (x : ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ K ≤ expMarginalHolding μ N a m k x u}

lemma holdingKOrder_def (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (K a m : ℝ) (k : ℕ) (x : ℝ) :
    holdingKOrder μ N K a m k x =
      sInf {u : ℝ | 0 ≤ u ∧ K ≤ expMarginalHolding μ N a m k x u} := by rfl

/-- Randomization probability `p_k(x)` in the Levi--Shi cost-balancing policy: equals `1` when
`K ≤ θ_k(x)` and `B_k(x, 0) / (K + B_k(x, 0) - B_k(x, ũ_k(x)))` when `θ_k(x) < K`. -/
noncomputable def balancingProb (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (K a b m : ℝ)
    (k : ℕ) (x : ℝ) : ℝ :=
  if K ≤ balancingCost μ N a b m k x then 1
  else expOneStepBacklog μ N b m k x 0 /
    (K + expOneStepBacklog μ N b m k x 0 -
      expOneStepBacklog μ N b m k x (holdingKOrder μ N K a m k x))

lemma balancingProb_def (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (K a b m : ℝ) (k : ℕ) (x : ℝ) :
    balancingProb μ N K a b m k x =
      if K ≤ balancingCost μ N a b m k x then 1
      else expOneStepBacklog μ N b m k x 0 /
        (K + expOneStepBacklog μ N b m k x 0 -
          expOneStepBacklog μ N b m k x (holdingKOrder μ N K a m k x)) := by rfl

private lemma abs_max_zero_sub_max_zero_le (s t : ℝ) : |max 0 s - max 0 t| ≤ |s - t| := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [max_eq_right hs, max_eq_right ht]
  · rw [max_eq_right hs, max_eq_left ht, sub_zero, abs_of_nonneg hs, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hs, max_eq_right ht, zero_sub, abs_neg, abs_of_nonneg ht,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hs, max_eq_left ht, sub_self, abs_zero]; exact abs_nonneg _

private lemma measurable_cumDemRange (k n : ℕ) : Measurable (fun w : ℕ → ℝ≥0 ↦ cumDemRange w k n) :=
  Finset.measurable_sum (Finset.Icc k n) fun j _ ↦
    NNReal.continuous_coe.measurable.comp (measurable_pi_apply j)

private lemma measurable_marginalHoldingCost (N : ℕ) (a m : ℝ) (k : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × (ℕ → ℝ≥0) ↦ marginalHoldingCost N a m k p.1.1 p.1.2 p.2) := by
  refine Finset.measurable_sum (Finset.Ico k N) fun n _ ↦ measurable_const.mul ?_
  refine measurable_const.max (measurable_fst.snd.sub (measurable_const.max ?_))
  exact ((measurable_cumDemRange k n).comp measurable_snd).sub measurable_fst.fst

private lemma measurable_oneStepBacklogCost (N : ℕ) (b m : ℝ) (k : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × (ℕ → ℝ≥0) ↦ oneStepBacklogCost N b m k p.1.1 p.1.2 p.2) := by
  refine measurable_const.mul (measurable_const.max ?_)
  exact (NNReal.continuous_coe.measurable.comp ((measurable_pi_apply k).comp measurable_snd)).sub
    (measurable_fst.fst.add measurable_fst.snd)

private lemma marginalHoldingCost_lipschitz {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (k : ℕ) (x₁ u₁ x₂ u₂ : ℝ) (w : ℕ → ℝ≥0) :
    |marginalHoldingCost N a m k x₁ u₁ w - marginalHoldingCost N a m k x₂ u₂ w| ≤
      (∑ n ∈ Finset.Ico k N, adjHoldingWeight N a m n) * (|x₁ - x₂| + |u₁ - u₂|) := by
  rw [marginalHoldingCost_def, marginalHoldingCost_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (adjHoldingWeight_nonneg ha hm n)]
  refine mul_le_mul_of_nonneg_left ?_ (adjHoldingWeight_nonneg ha hm n)
  calc |max 0 (u₁ - max 0 (cumDemRange w k n - x₁)) -
          max 0 (u₂ - max 0 (cumDemRange w k n - x₂))|
      ≤ |(u₁ - max 0 (cumDemRange w k n - x₁)) -
          (u₂ - max 0 (cumDemRange w k n - x₂))| := abs_max_zero_sub_max_zero_le _ _
    _ = |(u₁ - u₂) - (max 0 (cumDemRange w k n - x₁) - max 0 (cumDemRange w k n - x₂))| := by
        ring_nf
    _ ≤ |u₁ - u₂| + |max 0 (cumDemRange w k n - x₁) - max 0 (cumDemRange w k n - x₂)| :=
        abs_sub _ _
    _ ≤ |u₁ - u₂| + |(cumDemRange w k n - x₁) - (cumDemRange w k n - x₂)| :=
        add_le_add le_rfl (abs_max_zero_sub_max_zero_le _ _)
    _ = |x₁ - x₂| + |u₁ - u₂| := by
        rw [show (cumDemRange w k n - x₁) - (cumDemRange w k n - x₂) = -(x₁ - x₂) by ring,
          abs_neg, add_comm]

private lemma oneStepBacklogCost_lipschitz {N : ℕ} {b m : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b)
    (k : ℕ) (x₁ u₁ x₂ u₂ : ℝ) (w : ℕ → ℝ≥0) :
    |oneStepBacklogCost N b m k x₁ u₁ w - oneStepBacklogCost N b m k x₂ u₂ w| ≤
      adjBacklogWeight N b m k * (|x₁ - x₂| + |u₁ - u₂|) := by
  rw [oneStepBacklogCost_def, oneStepBacklogCost_def, ← mul_sub, abs_mul,
    abs_of_nonneg (adjBacklogWeight_nonneg hm hmb k)]
  refine mul_le_mul_of_nonneg_left ?_ (adjBacklogWeight_nonneg hm hmb k)
  calc |max 0 ((w k : ℝ) - (x₁ + u₁)) - max 0 ((w k : ℝ) - (x₂ + u₂))|
      ≤ |((w k : ℝ) - (x₁ + u₁)) - ((w k : ℝ) - (x₂ + u₂))| := abs_max_zero_sub_max_zero_le _ _
    _ = |-((x₁ - x₂) + (u₁ - u₂))| := by ring_nf
    _ = |(x₁ - x₂) + (u₁ - u₂)| := abs_neg _
    _ ≤ |x₁ - x₂| + |u₁ - u₂| := abs_add_le _ _

private lemma integrable_marginalHoldingCost {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (k : ℕ) (x u : ℝ) :
    Integrable (fun w ↦ marginalHoldingCost N a m k x u w) μ := by
  have hmeas : Measurable (fun w ↦ marginalHoldingCost N a m k x u w) :=
    (measurable_marginalHoldingCost N a m k).comp
      ((measurable_const : Measurable fun _ : ℕ → ℝ≥0 ↦ (x, u)).prodMk measurable_id)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((∑ n ∈ Finset.Ico k N, adjHoldingWeight N a m n) * max 0 u)
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (marginalHoldingCost_nonneg ha hm k x u w), marginalHoldingCost_def,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (adjHoldingWeight_nonneg ha hm n)
  exact max_le_max le_rfl (by linarith [le_max_left 0 (cumDemRange w k n - x)])

private lemma integrable_oneStepBacklogCost {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {b m B : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b) (k : ℕ) (x u : ℝ)
    (hB : ∀ᵐ w ∂μ, (w k : ℝ) ≤ B) :
    Integrable (fun w ↦ oneStepBacklogCost N b m k x u w) μ := by
  have hmeas : Measurable (fun w ↦ oneStepBacklogCost N b m k x u w) :=
    (measurable_oneStepBacklogCost N b m k).comp
      ((measurable_const : Measurable fun _ : ℕ → ℝ≥0 ↦ (x, u)).prodMk measurable_id)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (adjBacklogWeight N b m k * max 0 (B - (x + u))) ?_
  filter_upwards [hB] with w hw
  rw [Real.norm_of_nonneg (oneStepBacklogCost_nonneg hm hmb k x u w), oneStepBacklogCost_def]
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith))
    (adjBacklogWeight_nonneg hm hmb k)

private lemma continuous_expMarginalHolding {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ expMarginalHolding μ N a m k p.1 p.2) := by
  let L : ℝ := ∑ n ∈ Finset.Ico k N, adjHoldingWeight N a m n
  have hL : 0 ≤ L := Finset.sum_nonneg fun n _ ↦ adjHoldingWeight_nonneg ha hm n
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / (2 * (L + 1)), by positivity, fun q hq ↦ ?_⟩
  rw [Real.dist_eq, expMarginalHolding_def, expMarginalHolding_def,
    ← integral_sub (integrable_marginalHoldingCost ha hm k q.1 q.2)
      (integrable_marginalHoldingCost ha hm k p.1 p.2)]
  have hle : |∫ w, (marginalHoldingCost N a m k q.1 q.2 w -
      marginalHoldingCost N a m k p.1 p.2 w) ∂μ| ≤ L * (|q.1 - p.1| + |q.2 - p.2|) := by
    calc |∫ w, (marginalHoldingCost N a m k q.1 q.2 w -
            marginalHoldingCost N a m k p.1 p.2 w) ∂μ|
        ≤ ∫ w, |marginalHoldingCost N a m k q.1 q.2 w -
            marginalHoldingCost N a m k p.1 p.2 w| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _w, L * (|q.1 - p.1| + |q.2 - p.2|) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun w ↦
              marginalHoldingCost_lipschitz ha hm k q.1 q.2 p.1 p.2 w)
      _ = L * (|q.1 - p.1| + |q.2 - p.2|) := by simp
  have hd1 : |q.1 - p.1| < ε / (2 * (L + 1)) :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  have hd2 : |q.2 - p.2| < ε / (2 * (L + 1)) :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  have hlt : L * (|q.1 - p.1| + |q.2 - p.2|) < ε := by
    calc L * (|q.1 - p.1| + |q.2 - p.2|)
        ≤ L * (ε / (2 * (L + 1)) + ε / (2 * (L + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) hL
      _ = (L / (L + 1)) * ε := by
          have hne : L + 1 ≠ 0 := by linarith
          field_simp [hne]; ring
      _ < 1 * ε := by
          refine mul_lt_mul_of_pos_right ?_ hε
          rw [div_lt_one (by linarith)]; linarith
      _ = ε := one_mul ε
  exact hle.trans_lt hlt

private lemma continuous_expOneStepBacklog {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {b m B : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b) (k : ℕ)
    (hB : ∀ᵐ w ∂μ, (w k : ℝ) ≤ B) :
    Continuous (fun p : ℝ × ℝ ↦ expOneStepBacklog μ N b m k p.1 p.2) := by
  let L : ℝ := adjBacklogWeight N b m k
  have hL : 0 ≤ L := adjBacklogWeight_nonneg hm hmb k
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / (2 * (L + 1)), by positivity, fun q hq ↦ ?_⟩
  rw [Real.dist_eq, expOneStepBacklog_def, expOneStepBacklog_def,
    ← integral_sub (integrable_oneStepBacklogCost hm hmb k q.1 q.2 hB)
      (integrable_oneStepBacklogCost hm hmb k p.1 p.2 hB)]
  have hle : |∫ w, (oneStepBacklogCost N b m k q.1 q.2 w -
      oneStepBacklogCost N b m k p.1 p.2 w) ∂μ| ≤ L * (|q.1 - p.1| + |q.2 - p.2|) := by
    calc |∫ w, (oneStepBacklogCost N b m k q.1 q.2 w -
            oneStepBacklogCost N b m k p.1 p.2 w) ∂μ|
        ≤ ∫ w, |oneStepBacklogCost N b m k q.1 q.2 w -
            oneStepBacklogCost N b m k p.1 p.2 w| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _w, L * (|q.1 - p.1| + |q.2 - p.2|) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun w ↦
              oneStepBacklogCost_lipschitz hm hmb k q.1 q.2 p.1 p.2 w)
      _ = L * (|q.1 - p.1| + |q.2 - p.2|) := by simp
  have hd1 : |q.1 - p.1| < ε / (2 * (L + 1)) :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  have hd2 : |q.2 - p.2| < ε / (2 * (L + 1)) :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  have hlt : L * (|q.1 - p.1| + |q.2 - p.2|) < ε := by
    calc L * (|q.1 - p.1| + |q.2 - p.2|)
        ≤ L * (ε / (2 * (L + 1)) + ε / (2 * (L + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) hL
      _ = (L / (L + 1)) * ε := by
          have hne : L + 1 ≠ 0 := by linarith
          field_simp [hne]; ring
      _ < 1 * ε := by
          refine mul_lt_mul_of_pos_right ?_ hε
          rw [div_lt_one (by linarith)]; linarith
      _ = ε := one_mul ε
  exact hle.trans_lt hlt

private lemma expMarginalHolding_mono_x {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (k : ℕ) (u : ℝ) :
    Monotone (fun x ↦ expMarginalHolding μ N a m k x u) := by
  intro x₁ x₂ hx
  refine integral_mono (integrable_marginalHoldingCost ha hm k x₁ u)
    (integrable_marginalHoldingCost ha hm k x₂ u) fun w ↦ ?_
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (adjHoldingWeight_nonneg ha hm n)
  exact max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl (by linarith)) u)

private lemma expMarginalHolding_mono_u {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (k : ℕ) (x : ℝ) :
    Monotone (fun u ↦ expMarginalHolding μ N a m k x u) := by
  intro u₁ u₂ hu
  refine integral_mono (integrable_marginalHoldingCost ha hm k x u₁)
    (integrable_marginalHoldingCost ha hm k x u₂) fun w ↦ ?_
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (adjHoldingWeight_nonneg ha hm n)
  exact max_le_max le_rfl (by linarith)

private lemma expOneStepBacklog_anti_x {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {b m B : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b) (k : ℕ) (u : ℝ)
    (hB : ∀ᵐ w ∂μ, (w k : ℝ) ≤ B) :
    Antitone (fun x ↦ expOneStepBacklog μ N b m k x u) := by
  intro x₁ x₂ hx
  refine integral_mono (integrable_oneStepBacklogCost hm hmb k x₂ u hB)
    (integrable_oneStepBacklogCost hm hmb k x₁ u hB) fun w ↦ ?_
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith))
    (adjBacklogWeight_nonneg hm hmb k)

private lemma expOneStepBacklog_anti_u {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {b m B : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b) (k : ℕ) (x : ℝ)
    (hB : ∀ᵐ w ∂μ, (w k : ℝ) ≤ B) :
    Antitone (fun u ↦ expOneStepBacklog μ N b m k x u) := by
  intro u₁ u₂ hu
  refine integral_mono (integrable_oneStepBacklogCost hm hmb k x u₂ hB)
    (integrable_oneStepBacklogCost hm hmb k x u₁ hB) fun w ↦ ?_
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith))
    (adjBacklogWeight_nonneg hm hmb k)

private lemma expMarginalHolding_ge_linear {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {a m B : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (x u : ℝ)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) :
    (a + m) * (u - max 0 ((N : ℝ) * max 0 B - x)) ≤ expMarginalHolding μ N a m k x u := by
  have hall : ∀ᵐ w ∂μ, ∀ j ∈ Finset.Icc k (N - 1), (w j : ℝ) ≤ max 0 B := by
    have hfin : ∀ j ∈ Finset.Icc k (N - 1), ∀ᵐ w ∂μ, (w j : ℝ) ≤ max 0 B := fun j hj ↦ by
      have hjN : j < N := by rw [Finset.mem_Icc] at hj; omega
      filter_upwards [hB j hjN] with w hw using hw.trans (le_max_right 0 B)
    exact (ae_ball_iff (Finset.countable_toSet _)).mpr hfin
  have hle : ∀ᵐ w ∂μ,
      (a + m) * (u - max 0 ((N : ℝ) * max 0 B - x)) ≤ marginalHoldingCost N a m k x u w := by
    filter_upwards [hall] with w hw
    have hmem : N - 1 ∈ Finset.Ico k N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hterm : adjHoldingWeight N a m (N - 1) *
        max 0 (u - max 0 (cumDemRange w k (N - 1) - x)) ≤ marginalHoldingCost N a m k x u w := by
      rw [marginalHoldingCost_def]
      exact Finset.single_le_sum
        (f := fun n ↦ adjHoldingWeight N a m n * max 0 (u - max 0 (cumDemRange w k n - x)))
        (fun n _ ↦ mul_nonneg (adjHoldingWeight_nonneg ha.le hm n) (le_max_left 0 _)) hmem
    have hwt : adjHoldingWeight N a m (N - 1) = a + m := by
      rw [adjHoldingWeight_def, ite_eq_left_iff.mpr (by omega)]
    have hcum : cumDemRange w k (N - 1) ≤ (N : ℝ) * max 0 B := by
      calc cumDemRange w k (N - 1)
          ≤ ∑ _j ∈ Finset.Icc k (N - 1), max 0 B := Finset.sum_le_sum fun j hj ↦ hw j hj
        _ = ((Finset.Icc k (N - 1)).card : ℝ) * max 0 B := by simp [nsmul_eq_mul]
        _ ≤ (N : ℝ) * max 0 B := by
            refine mul_le_mul_of_nonneg_right ?_ (le_max_left 0 B)
            have hcard : (Finset.Icc k (N - 1)).card ≤ N := by simp; omega
            exact_mod_cast hcard
    have h1 : (a + m) * (u - max 0 ((N : ℝ) * max 0 B - x)) ≤
        (a + m) * max 0 (u - max 0 (cumDemRange w k (N - 1) - x)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact (sub_le_sub_left (max_le_max le_rfl (by linarith)) u).trans (le_max_right 0 _)
    rw [hwt] at hterm
    exact h1.trans hterm
  calc (a + m) * (u - max 0 ((N : ℝ) * max 0 B - x))
      = ∫ _w, (a + m) * (u - max 0 ((N : ℝ) * max 0 B - x)) ∂μ := by simp
    _ ≤ expMarginalHolding μ N a m k x u :=
        integral_mono_ae (integrable_const _) (integrable_marginalHoldingCost ha.le hm k x u) hle

private lemma expOneStepBacklog_eq_zero_of_large {μ : Measure (ℕ → ℝ≥0)}
    {N : ℕ} {b m B : ℝ} (k : ℕ) (x u : ℝ) (hB : ∀ᵐ w ∂μ, (w k : ℝ) ≤ B)
    (hu : B - x ≤ u) : expOneStepBacklog μ N b m k x u = 0 := by
  rw [expOneStepBacklog_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hB] with w hw
  change oneStepBacklogCost N b m k x u w = 0
  rw [oneStepBacklogCost_def, max_eq_left (by linarith), mul_zero]

/-- Key equilibrium and regularity properties of `balancingOrder`, `balancingCost`,
`holdingKOrder`, and `balancingProb` at any stage `k < N`. -/
theorem costBalancing_params_spec {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {K a b m B : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) (x : ℝ) :
    0 ≤ balancingOrder μ N a b m k x ∧
    expMarginalHolding μ N a m k x (balancingOrder μ N a b m k x) =
      expOneStepBacklog μ N b m k x (balancingOrder μ N a b m k x) ∧
    0 ≤ balancingCost μ N a b m k x ∧
    0 ≤ holdingKOrder μ N K a m k x ∧
    expMarginalHolding μ N a m k x (holdingKOrder μ N K a m k x) = K ∧
    (balancingCost μ N a b m k x < K →
      0 < holdingKOrder μ N K a m k x ∧
      0 ≤ balancingProb μ N K a b m k x ∧
      balancingProb μ N K a b m k x < 1 ∧
      balancingProb μ N K a b m k x * K =
        balancingProb μ N K a b m k x *
          expOneStepBacklog μ N b m k x (holdingKOrder μ N K a m k x) +
        (1 - balancingProb μ N K a b m k x) * expOneStepBacklog μ N b m k x 0) := by
  have hBk : ∀ᵐ w ∂μ, (w k : ℝ) ≤ B := hB k hk
  let H : ℝ → ℝ := expMarginalHolding μ N a m k x
  let Bl : ℝ → ℝ := expOneStepBacklog μ N b m k x
  have hH_cont : Continuous H :=
    (continuous_expMarginalHolding ha.le hm k).comp (continuous_const.prodMk continuous_id)
  have hBl_cont : Continuous Bl :=
    (continuous_expOneStepBacklog hm hmb k hBk).comp (continuous_const.prodMk continuous_id)
  have hH0 : H 0 = 0 := expMarginalHolding_zero μ N a m k x
  have hH_nn : ∀ u, 0 ≤ H u := fun u ↦ expMarginalHolding_nonneg μ ha.le hm k x u
  have hBl_nn : ∀ u, 0 ≤ Bl u := fun u ↦ expOneStepBacklog_nonneg μ hm hmb k x u
  have hH_mono : Monotone H := expMarginalHolding_mono_u ha.le hm k x
  have hBl_anti : Antitone Bl := expOneStepBacklog_anti_u hm hmb k x hBk
  let S_bal : Set ℝ := {u | 0 ≤ u ∧ Bl u ≤ H u}
  have hS_bal_ne : S_bal.Nonempty := by
    refine ⟨max 0 (B - x), le_max_left 0 _, ?_⟩
    dsimp only [Bl]
    rw [expOneStepBacklog_eq_zero_of_large k x _ hBk (le_max_right 0 _)]
    exact hH_nn _
  have hS_bal_bdd : BddBelow S_bal := ⟨0, fun _ hu ↦ hu.1⟩
  have hS_bal_closed : IsClosed S_bal :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hBl_cont hH_cont)
  have hu_hat_mem : balancingOrder μ N a b m k x ∈ S_bal := by
    rw [balancingOrder_def]
    exact hS_bal_closed.csInf_mem hS_bal_ne hS_bal_bdd
  have hu_hat_nn : 0 ≤ balancingOrder μ N a b m k x := hu_hat_mem.1
  have hu_hat_le : Bl (balancingOrder μ N a b m k x) ≤ H (balancingOrder μ N a b m k x) :=
    hu_hat_mem.2
  have hu_hat_eq : H (balancingOrder μ N a b m k x) = Bl (balancingOrder μ N a b m k x) := by
    by_contra hne
    have hlt : Bl (balancingOrder μ N a b m k x) < H (balancingOrder μ N a b m k x) :=
      lt_of_le_of_ne hu_hat_le (Ne.symm hne)
    have hpos : 0 < balancingOrder μ N a b m k x := by
      rcases hu_hat_nn.eq_or_lt with heq | hpos
      · exfalso; rw [← heq, hH0] at hlt; linarith [hBl_nn 0]
      · exact hpos
    have hopen : IsOpen {u : ℝ | Bl u < H u} := isOpen_lt hBl_cont hH_cont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (balancingOrder μ N a b m k x) hlt
    let u' := max 0 (balancingOrder μ N a b m k x - δ / 2)
    have hu'_lt : u' < balancingOrder μ N a b m k x := max_lt hpos (by linarith)
    have hu'_dist : dist u' (balancingOrder μ N a b m k x) < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : balancingOrder μ N a b m k x - δ / 2 ≤ u' := le_max_right _ _
      linarith
    have hu'_mem : u' ∈ S_bal := ⟨le_max_left 0 _, (hball hu'_dist).le⟩
    exact not_lt_of_ge (csInf_le hS_bal_bdd hu'_mem) hu'_lt
  let S_K : Set ℝ := {u | 0 ≤ u ∧ K ≤ H u}
  have hS_K_ne : S_K.Nonempty := by
    let u_big := max 0 (max 0 ((N : ℝ) * max 0 B - x) + K / (a + m))
    refine ⟨u_big, le_max_left 0 _, ?_⟩
    have hlin := expMarginalHolding_ge_linear hk ha hm x u_big hB
    have hge : max 0 ((N : ℝ) * max 0 B - x) + K / (a + m) ≤ u_big := le_max_right 0 _
    have ham : 0 < a + m := by linarith
    have h1 : (a + m) * (K / (a + m)) ≤ (a + m) * (u_big - max 0 ((N : ℝ) * max 0 B - x)) :=
      mul_le_mul_of_nonneg_left (by linarith) ham.le
    rw [mul_div_cancel₀ K ham.ne'] at h1
    exact h1.trans hlin
  have hS_K_bdd : BddBelow S_K := ⟨0, fun _ hu ↦ hu.1⟩
  have hS_K_closed : IsClosed S_K :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hH_cont)
  have hu_tilde_mem : holdingKOrder μ N K a m k x ∈ S_K := by
    rw [holdingKOrder_def]
    exact hS_K_closed.csInf_mem hS_K_ne hS_K_bdd
  have hu_tilde_nn : 0 ≤ holdingKOrder μ N K a m k x := hu_tilde_mem.1
  have hu_tilde_eq : H (holdingKOrder μ N K a m k x) = K := by
    by_contra hne
    have hlt : K < H (holdingKOrder μ N K a m k x) := lt_of_le_of_ne hu_tilde_mem.2 (Ne.symm hne)
    have hpos : 0 < holdingKOrder μ N K a m k x := by
      rcases hu_tilde_nn.eq_or_lt with heq | hpos
      · exfalso; rw [← heq, hH0] at hlt; linarith
      · exact hpos
    have hopen : IsOpen {u : ℝ | K < H u} := isOpen_lt continuous_const hH_cont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (holdingKOrder μ N K a m k x) hlt
    let u' := max 0 (holdingKOrder μ N K a m k x - δ / 2)
    have hu'_lt : u' < holdingKOrder μ N K a m k x := max_lt hpos (by linarith)
    have hu'_dist : dist u' (holdingKOrder μ N K a m k x) < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : holdingKOrder μ N K a m k x - δ / 2 ≤ u' := le_max_right _ _
      linarith
    have hu'_mem : u' ∈ S_K := ⟨le_max_left 0 _, (hball hu'_dist).le⟩
    exact not_lt_of_ge (csInf_le hS_K_bdd hu'_mem) hu'_lt
  refine ⟨hu_hat_nn, hu_hat_eq, hH_nn _, hu_tilde_nn, hu_tilde_eq, fun hθ_lt ↦ ?_⟩
  have hu_tilde_pos : 0 < holdingKOrder μ N K a m k x := by
    rcases hu_tilde_nn.eq_or_lt with heq | hpos
    · exfalso
      rw [← heq, hH0] at hu_tilde_eq
      rw [balancingCost_def] at hθ_lt
      linarith [hH_nn (balancingOrder μ N a b m k x)]
    · exact hpos
  have hu_hat_le_tilde : balancingOrder μ N a b m k x ≤ holdingKOrder μ N K a m k x := by
    by_contra hgt
    have hle := hH_mono (le_of_not_ge hgt)
    rw [hu_tilde_eq] at hle
    exact not_lt_of_ge hle hθ_lt
  have hBl_tilde_le_θ : Bl (holdingKOrder μ N K a m k x) ≤ balancingCost μ N a b m k x := by
    rw [balancingCost_def]
    change Bl (holdingKOrder μ N K a m k x) ≤ H (balancingOrder μ N a b m k x)
    rw [hu_hat_eq]
    exact hBl_anti hu_hat_le_tilde
  have hBl_tilde_le_0 : Bl (holdingKOrder μ N K a m k x) ≤ Bl 0 := hBl_anti hu_tilde_nn
  have hden_pos : 0 < K + Bl 0 - Bl (holdingKOrder μ N K a m k x) := by linarith [hBl_nn 0]
  have hp_eq : balancingProb μ N K a b m k x =
      Bl 0 / (K + Bl 0 - Bl (holdingKOrder μ N K a m k x)) := by
    rw [balancingProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hθ_lt)]
  have hp_nn : 0 ≤ balancingProb μ N K a b m k x := by
    rw [hp_eq]; exact div_nonneg (hBl_nn 0) hden_pos.le
  have hp_lt_one : balancingProb μ N K a b m k x < 1 := by
    rw [hp_eq, div_lt_one hden_pos]; linarith
  have hp_bal : balancingProb μ N K a b m k x * K =
      balancingProb μ N K a b m k x * Bl (holdingKOrder μ N K a m k x) +
        (1 - balancingProb μ N K a b m k x) * Bl 0 := by
    rw [hp_eq]
    field_simp [hden_pos.ne']
    ring
  exact ⟨hu_tilde_pos, hp_nn, hp_lt_one, hp_bal⟩

private lemma balancingOrder_antitone {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {a b m B : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) :
    Antitone (balancingOrder μ N a b m k) := by
  intro x₁ x₂ hx
  have hBk : ∀ᵐ w ∂μ, (w k : ℝ) ≤ B := hB k hk
  rw [balancingOrder_def, balancingOrder_def]
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ?_ ?_
  · refine ⟨max 0 (B - x₁), le_max_left 0 _, ?_⟩
    rw [expOneStepBacklog_eq_zero_of_large k x₁ _ hBk (le_max_right 0 _)]
    exact expMarginalHolding_nonneg μ ha.le hm k x₁ _
  · intro u hu
    refine ⟨hu.1, ?_⟩
    calc expOneStepBacklog μ N b m k x₂ u
        ≤ expOneStepBacklog μ N b m k x₁ u := expOneStepBacklog_anti_x hm hmb k u hBk hx
      _ ≤ expMarginalHolding μ N a m k x₁ u := hu.2
      _ ≤ expMarginalHolding μ N a m k x₂ u := expMarginalHolding_mono_x ha.le hm k u hx

private lemma holdingKOrder_antitone {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {K a m B : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) :
    Antitone (holdingKOrder μ N K a m k) := by
  intro x₁ x₂ hx
  rw [holdingKOrder_def, holdingKOrder_def]
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ?_ ?_
  · let u_big := max 0 (max 0 ((N : ℝ) * max 0 B - x₁) + max 0 K / (a + m))
    refine ⟨u_big, le_max_left 0 _, ?_⟩
    have hlin := expMarginalHolding_ge_linear hk ha hm x₁ u_big hB
    have hge : max 0 ((N : ℝ) * max 0 B - x₁) + max 0 K / (a + m) ≤ u_big := le_max_right 0 _
    have ham : 0 < a + m := by linarith
    have h1 : (a + m) * (max 0 K / (a + m)) ≤
        (a + m) * (u_big - max 0 ((N : ℝ) * max 0 B - x₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) ham.le
    rw [mul_div_cancel₀ (max 0 K) ham.ne'] at h1
    exact (le_max_right 0 K).trans (h1.trans hlin)
  · intro u hu
    exact ⟨hu.1, hu.2.trans (expMarginalHolding_mono_x ha.le hm k u hx)⟩

private lemma measurable_balancingOrder {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {a b m B : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) :
    Measurable (balancingOrder μ N a b m k) :=
  (balancingOrder_antitone hk ha hm hmb hB).measurable

private lemma measurable_holdingKOrder {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {K a m B : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) :
    Measurable (holdingKOrder μ N K a m k) :=
  (holdingKOrder_antitone hk ha hm hB).measurable

private lemma measurable_balancingCost {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {a b m B : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) :
    Measurable (balancingCost μ N a b m k) := by
  have hm_u := measurable_balancingOrder hk ha hm hmb hB
  exact (continuous_expMarginalHolding ha.le hm k).measurable.comp (measurable_id.prodMk hm_u)

private lemma measurable_balancingProb {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {K a b m B : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) :
    Measurable (balancingProb μ N K a b m k) := by
  have hθ := measurable_balancingCost hk ha hm hmb hB
  have hu := measurable_holdingKOrder hk (K := K) ha hm hB
  have hBl_cont := continuous_expOneStepBacklog (N := N) hm hmb k (hB k hk)
  have hB0 : Measurable (fun x ↦ expOneStepBacklog μ N b m k x 0) :=
    hBl_cont.measurable.comp (measurable_id.prodMk measurable_const)
  have hBu : Measurable (fun x ↦ expOneStepBacklog μ N b m k x (holdingKOrder μ N K a m k x)) :=
    hBl_cont.measurable.comp (measurable_id.prodMk hu)
  refine Measurable.ite (measurableSet_le measurable_const hθ) measurable_const ?_
  exact hB0.div ((measurable_const.add hB0).sub hBu)

private noncomputable def twoPointKernel (p : ℝ → ℝ) (u : ℝ → ℝ≥0)
    (hp_meas : Measurable p) (hu_meas : Measurable u) : Kernel ℝ ℝ≥0 where
  toFun x := ENNReal.ofReal (p x) • Measure.dirac (u x) +
    ENNReal.ofReal (1 - p x) • Measure.dirac 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun x ↦ ((ENNReal.ofReal (p x) • Measure.dirac (u x) +
        ENNReal.ofReal (1 - p x) • Measure.dirac 0 : Measure ℝ≥0) s)) =
      fun x ↦ ENNReal.ofReal (p x) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u x) +
        ENNReal.ofReal (1 - p x) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) 0 := by
      ext x
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
        smul_eq_mul, smul_eq_mul]
      rfl
    rw [heq]
    have h1 : Measurable (fun x ↦ ENNReal.ofReal (p x)) := ENNReal.measurable_ofReal.comp hp_meas
    have h2 : Measurable (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u x)) :=
      (measurable_const.indicator hs).comp hu_meas
    have h3 : Measurable (fun x ↦ ENNReal.ofReal (1 - p x)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hp_meas)
    exact (h1.mul h2).add (h3.mul measurable_const)

private lemma twoPointKernel_isMarkov (p : ℝ → ℝ) (u : ℝ → ℝ≥0)
    (hp_meas : Measurable p) (hu_meas : Measurable u)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_le : ∀ x, p x ≤ 1) :
    IsMarkovKernel (twoPointKernel p u hp_meas hu_meas) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  change ((ENNReal.ofReal (p x) • Measure.dirac (u x) +
    ENNReal.ofReal (1 - p x) • Measure.dirac 0 : Measure ℝ≥0) Set.univ) = 1
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← ENNReal.ofReal_add (hp_nn x) (sub_nonneg.mpr (hp_le x)),
    add_sub_cancel, ENNReal.ofReal_one]

section PolicyKernel

/-- Single-location randomized cost-balancing Markov policy of Levi--Pál--Roundy--Shmoys (2007)
and Levi--Shi (2013). At stages `k < N`, when `K ≤ θ_k(x)` it orders `û_k(x)` deterministically,
and when `θ_k(x) < K` it orders `ũ_k(x)` with probability `p_k(x)` and `0` with probability
`1 - p_k(x)` (clamping `p_k` to `[0, 1]` and falling back to zero orders if regularity fails). -/
noncomputable def costBalancingPolicy (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (K a b m : ℝ) :
    SingleMarkovPolicy := fun k ↦
  let _ := Classical.propDecidable
  let p : ℝ → ℝ := fun x ↦
    if K ≤ balancingCost μ N a b m k x then 1
    else min 1 (max 0 (balancingProb μ N K a b m k x))
  let u : ℝ → ℝ≥0 := fun x ↦
    if K ≤ balancingCost μ N a b m k x then Real.toNNReal (balancingOrder μ N a b m k x)
    else Real.toNNReal (holdingKOrder μ N K a m k x)
  if h : k < N ∧ Measurable p ∧ Measurable u then
    twoPointKernel p u h.2.1 h.2.2
  else Kernel.deterministic (fun _ ↦ 0) measurable_const

/-- `costBalancingPolicy` is a Markov kernel at every stage `k`. -/
instance costBalancingPolicy_isMarkov (μ : Measure (ℕ → ℝ≥0)) (N : ℕ) (K a b m : ℝ) (k : ℕ) :
    IsMarkovKernel (costBalancingPolicy μ N K a b m k) := by
  classical
  dsimp only [costBalancingPolicy]
  split_ifs with h
  · exact twoPointKernel_isMarkov _ _ h.2.1 h.2.2
      (fun x ↦ by
        split_ifs
        · exact zero_le_one
        · exact le_min zero_le_one (le_max_left 0 _))
      (fun x ↦ by
        split_ifs
        · exact le_rfl
        · exact min_le_left 1 _)
  · exact Kernel.isMarkovKernel_deterministic measurable_const

/-- Explicit evaluation of `costBalancingPolicy` at stage `k < N` under bounded demands. -/
lemma costBalancingPolicy_apply {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {K a b m B : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) (x : ℝ) :
    costBalancingPolicy μ N K a b m k x =
      if K ≤ balancingCost μ N a b m k x then
        Measure.dirac (Real.toNNReal (balancingOrder μ N a b m k x))
      else
        ENNReal.ofReal (balancingProb μ N K a b m k x) •
          Measure.dirac (Real.toNNReal (holdingKOrder μ N K a m k x)) +
        ENNReal.ofReal (1 - balancingProb μ N K a b m k x) • Measure.dirac 0 := by
  classical
  have hθ_meas := measurable_balancingCost hk ha hm hmb hB
  have hp_meas_raw := measurable_balancingProb hk (K := K) ha hm hmb hB
  have hu_hat_meas := measurable_balancingOrder hk ha hm hmb hB
  have hu_tilde_meas := measurable_holdingKOrder hk (K := K) ha hm hB
  have hp_meas : Measurable (fun y ↦ if K ≤ balancingCost μ N a b m k y then 1
      else min 1 (max 0 (balancingProb μ N K a b m k y))) :=
    Measurable.ite (measurableSet_le measurable_const hθ_meas) measurable_const
      (measurable_const.min (measurable_const.max hp_meas_raw))
  have hu_meas : Measurable (fun y ↦ if K ≤ balancingCost μ N a b m k y then
      Real.toNNReal (balancingOrder μ N a b m k y)
      else Real.toNNReal (holdingKOrder μ N K a m k y)) :=
    Measurable.ite (measurableSet_le measurable_const hθ_meas)
      (continuous_real_toNNReal.measurable.comp hu_hat_meas)
      (continuous_real_toNNReal.measurable.comp hu_tilde_meas)
  have hcond : k < N ∧
      Measurable (fun y ↦ if K ≤ balancingCost μ N a b m k y then 1
        else min 1 (max 0 (balancingProb μ N K a b m k y))) ∧
      Measurable (fun y ↦ if K ≤ balancingCost μ N a b m k y then
        Real.toNNReal (balancingOrder μ N a b m k y)
        else Real.toNNReal (holdingKOrder μ N K a m k y)) := ⟨hk, hp_meas, hu_meas⟩
  dsimp only [costBalancingPolicy]
  rw [dite_eq_left hcond]
  change ENNReal.ofReal (if K ≤ balancingCost μ N a b m k x then 1
      else min 1 (max 0 (balancingProb μ N K a b m k x))) •
      Measure.dirac (if K ≤ balancingCost μ N a b m k x then
        Real.toNNReal (balancingOrder μ N a b m k x)
        else Real.toNNReal (holdingKOrder μ N K a m k x)) +
    ENNReal.ofReal (1 - if K ≤ balancingCost μ N a b m k x then 1
      else min 1 (max 0 (balancingProb μ N K a b m k x))) • Measure.dirac 0 = _
  split_ifs with hθ
  · simp
  · have hspec := costBalancing_params_spec hk hK ha hm hmb hB x
    have hlt := hspec.2.2.2.2.2 (lt_of_not_ge hθ)
    have hclamp : min 1 (max 0 (balancingProb μ N K a b m k x)) =
        balancingProb μ N K a b m k x := by
      rw [max_eq_right hlt.2.1, min_eq_right hlt.2.2.1.le]
    rw [hclamp]

end PolicyKernel

end CostBalancingPolicyDef

end Optimization.InventoryControl
