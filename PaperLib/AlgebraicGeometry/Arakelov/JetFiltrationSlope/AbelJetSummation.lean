module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert–Samuel Jet Capacities, Double Hockey-Stick Summation, and Bost's Rearrangement Bound

In Bost's slope method for multi-order jet evaluation maps along a `t`-dimensional formal leaf (or
smooth germ) twisted by a rank-`m₀` bundle, the `i`-th graded quotient of a decreasing jet
filtration embeds into the space of homogeneous `m₀`-valued jets of order `i` in `t` formal
variables, whose dimension is `m₀ * Nat.choose (i + t - 1) (t - 1)`. Bounding the Arakelov slope of
the ambient evaluation space requires minimizing the weighted order sum `∑ i < T, i * r_i` over all
nonnegative graded rank sequences `r_i` of prescribed total rank `R = ∑ i < T, r_i` subject to the
pointwise jet capacity constraints `r_i ≤ jetHomogeneousDim m₀ t i`.

This module develops the complete combinatorial and real-analytic engine underlying Bost's Lemma
4.12 and the asymptotic `d > t` vanishing-section criterion under standard Lean axioms:

1. **Hilbert–Samuel Jet Capacities**: definitions and structural identities for `jetHomogeneousDim`,
   `jetCumulativeDim`, and `jetWeightedSum` across all ranks `m₀`, variables `t`, and horizons `k`.
2. **Double Pascal Hockey-Stick & Binomial Absorption**: closed-form evaluations
   `jetCumulativeDim m₀ t k = m₀ * Nat.choose (k + t - 1) t` and
   `∑ j ∈ Finset.Icc 1 k, jetCumulativeDim m₀ t j = m₀ * Nat.choose (k + t) (t + 1)` (`1 ≤ t`),
   `(t + 1) * Nat.choose (k + t) (t + 1) = (k + t) * Nat.choose (k + t - 1) t`, and the exact real
   deficit formula for `k * R - m₀ * Nat.choose (k + t) (t + 1) - (t / (t + 1)) * (k - 1) * R`.
3. **Hardy–Littlewood–Abel Jet Rearrangement**: Abel tail-sum identities and the unconditional bound
   `∑ j ∈ Finset.Icc 1 k, max 0 (R - ∑ i ∈ Finset.range j, g i) ≤ ∑ i ∈ Finset.range T, i * r i`
   for all `T, k : ℕ` (including `T < k`), specialized to homogeneous jet capacities.
4. **Linear-Slope Bost Evaluation & `d > t` Divergence**: `bost_linear_jet_sum_le`, horizon-free
   `bost_linear_jet_sum_le_rpow`, unique horizon bracketing, `d > t` superlinear divergence against
   any linear lower slope `γ * D + δ`, `D ^ (d / t) / D → +∞`, and the `d = t` linear barrier.
5. **Exact Attainment & Sanity Checks**: full-capacity equality attainment across the entire chain,
   numerical checks `(1, 1, 4)` and `(1, 2, 2)`, and a concrete `T < k` clipping witness.

## Main declarations

* `jetHomogeneousDim`, `jetCumulativeDim`, `jetWeightedSum`: homogeneous jet capacity, cumulative
  jet capacity up to order `< k`, and exact weighted sum `∑ i < k, i * jetHomogeneousDim m₀ t i`.
* `jetCumulativeDim_eq_choose`, `sum_Icc_jetCumulativeDim_eq_choose`, `mul_choose_succ_eq`,
  `jet_deficit_sub_bost_lower_eq`, `bost_lower_le_jet_deficit`: double Pascal hockey-stick
  identities, binomial absorption, and exact real deficit formula.
* `sum_range_mul_eq_sum_Icc_tail`, `sum_Icc_max_sub_le_sum_range_mul`,
  `jet_deficit_le_sum_range_mul`, `bost_jet_rearrangement_le`, `bost_jet_rearrangement_chain`:
  Abel tail-sum identity and unconditional Hardy–Littlewood–Abel jet rearrangement bounds.
* `bost_linear_jet_sum_le`, `bost_linear_jet_sum_le_of_lt`, `bost_linear_jet_sum_le_sharp`,
  `bost_linear_jet_sum_le_rpow`: Bost's linear-slope weighted jet evaluation bounds.
* `choose_add_sub_one_le_add_pow`, `exists_unique_bracketing_jet_horizon`,
  `bost_superlinear_divergence`, `bost_superlinear_bracketing_divergence`,
  `bost_asymptotic_slope_lt_linear`, `tendsto_rpow_exponent_ratio_atTop`,
  `bost_equal_dim_linear_barrier`: binomial power bounds, unique bracketing, `d > t` superlinear
  divergence, and `d = t` sharpness barrier.
* `sum_range_mul_eq_bost_lower_of_eq_jetHomogeneousDim`,
  `bost_linear_jet_sum_eq_of_full_capacity`, `jet_sanity_one_one_four`,
  `jet_sanity_one_two_two`, `jet_clipping_witness_lt_horizon`: exact attainment and sanity checks.

## References

* Jean-Benoît Bost, *Algebraic leaves of algebraic foliations over number fields*, Publications
  Mathématiques de l'IHÉS **93** (2001), 161–221, Section 4.2.3, Lemma 4.12.
* Huayi Chen, *Maximal slope of tensor product of Hermitian vector bundles*, Journal of Algebraic
  Geometry **19** (2010), 575–603.
* Enrico Bombieri and Walter Gubler, *Heights in Diophantine Geometry*, Cambridge University Press,
  2006.
-/

@[expose] public section

namespace Arakelov.JetFiltrationSlope

/-! ### Interval Finset Combinatorics Helpers -/

private lemma Icc_one_succ (k : ℕ) : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma notMem_Icc_one_succ (k : ℕ) : k + 1 ∉ Finset.Icc 1 k := by
  simp only [Finset.mem_Icc]
  omega

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (k + 1), f j = (∑ j ∈ Finset.Icc 1 k, f j) + f (k + 1) := by
  rw [Icc_one_succ, Finset.sum_insert (notMem_Icc_one_succ k), add_comm]

private lemma card_Icc_one (k : ℕ) : (Finset.Icc 1 k).card = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Icc_one_succ, Finset.card_insert_of_notMem (notMem_Icc_one_succ k), ih]

private lemma Ico_succ_right {j T : ℕ} (hj : j ≤ T) :
    Finset.Ico j (T + 1) = insert T (Finset.Ico j T) := by
  ext i
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

private lemma notMem_Ico_self (j T : ℕ) : T ∉ Finset.Ico j T := by
  simp only [Finset.mem_Ico]
  omega

private lemma range_union_Ico_eq_range {j T : ℕ} (hj : j ≤ T) :
    Finset.range j ∪ Finset.Ico j T = Finset.range T := by
  ext i
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  omega

private lemma disjoint_range_Ico (j T : ℕ) : Disjoint (Finset.range j) (Finset.Ico j T) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [Finset.mem_range, Finset.mem_Ico] at hi₁ hi₂
  omega

private lemma sum_range_add_sum_Ico {M : Type*} [AddCommMonoid M] (f : ℕ → M) {j T : ℕ}
    (hj : j ≤ T) :
    (∑ i ∈ Finset.range j, f i) + (∑ i ∈ Finset.Ico j T, f i) = ∑ i ∈ Finset.range T, f i := by
  rw [← Finset.sum_union (disjoint_range_Ico j T), range_union_Ico_eq_range hj]

private lemma Icc_subset_union_Icc_Ico (k m : ℕ) :
    Finset.Icc 1 k ⊆ Finset.Icc 1 m ∪ Finset.Ico (m + 1) (k + 1) := by
  intro j hj
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
  omega

private lemma disjoint_Icc_Ico_succ (m k : ℕ) :
    Disjoint (Finset.Icc 1 m) (Finset.Ico (m + 1) (k + 1)) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  simp only [Finset.mem_Icc, Finset.mem_Ico] at hj₁ hj₂
  omega

/-! ### Homogeneous and Cumulative Hilbert–Samuel Jet Capacities -/

/-- The dimension `jetHomogeneousDim m₀ t i` of the space of homogeneous `m₀`-valued jets of order
`i` in `t` formal variables: equal to `m₀ * Nat.choose (i + t - 1) (t - 1)` when `1 ≤ t`, and
concentrated at order `i = 0` with value `m₀` when `t = 0`. -/
def jetHomogeneousDim (m₀ t i : ℕ) : ℕ :=
  if t = 0 then (if i = 0 then m₀ else 0) else m₀ * Nat.choose (i + t - 1) (t - 1)

/-- Explicit unfolding equation for `jetHomogeneousDim`. -/
theorem jetHomogeneousDim_def (m₀ t i : ℕ) :
    jetHomogeneousDim m₀ t i =
      if t = 0 then (if i = 0 then m₀ else 0) else m₀ * Nat.choose (i + t - 1) (t - 1) :=
  rfl

/-- Zero fiber rank `m₀ = 0` yields zero homogeneous jet capacity in every order and dimension. -/
@[simp] theorem jetHomogeneousDim_zero_left (t i : ℕ) : jetHomogeneousDim 0 t i = 0 := by
  unfold jetHomogeneousDim
  split_ifs
  · rfl
  · rfl
  · simp

/-- At jet order `i = 0`, the homogeneous jet capacity equals the fiber rank `m₀` for every
formal variable count `t` (including `t = 0`). -/
@[simp] theorem jetHomogeneousDim_zero_order (m₀ t : ℕ) : jetHomogeneousDim m₀ t 0 = m₀ := by
  cases t with
  | zero => rfl
  | succ t' => simp [jetHomogeneousDim]

/-- Over a zero-dimensional center (`t = 0`), positive-order homogeneous jet spaces vanish. -/
@[simp] theorem jetHomogeneousDim_zero_vars_succ (m₀ i : ℕ) : jetHomogeneousDim m₀ 0 (i + 1) = 0 :=
  by simp [jetHomogeneousDim]

/-- In one formal variable (`t = 1`), homogeneous jet spaces of order `i` have dimension `m₀`. -/
@[simp] theorem jetHomogeneousDim_one_var (m₀ i : ℕ) : jetHomogeneousDim m₀ 1 i = m₀ := by
  simp [jetHomogeneousDim]

/-- For `1 ≤ t`, `jetHomogeneousDim m₀ t i = m₀ * Nat.choose (i + t - 1) (t - 1)`. -/
theorem jetHomogeneousDim_eq_choose {m₀ t : ℕ} (ht : 1 ≤ t) (i : ℕ) :
    jetHomogeneousDim m₀ t i = m₀ * Nat.choose (i + t - 1) (t - 1) := by
  have ht0 : t ≠ 0 := by omega
  simp [jetHomogeneousDim, ht0]

/-- In `t + 1` formal variables, `jetHomogeneousDim m₀ (t + 1) i = m₀ * Nat.choose (i + t) t`. -/
theorem jetHomogeneousDim_succ_vars (m₀ t i : ℕ) :
    jetHomogeneousDim m₀ (t + 1) i = m₀ * Nat.choose (i + t) t := by simp [jetHomogeneousDim]

/-- In two formal variables (`t = 2`), `jetHomogeneousDim m₀ 2 i = m₀ * (i + 1)`. -/
theorem jetHomogeneousDim_two_vars (m₀ i : ℕ) : jetHomogeneousDim m₀ 2 i = m₀ * (i + 1) := by
  rw [jetHomogeneousDim_succ_vars m₀ 1 i, Nat.choose_one_right]

/-- Homogeneous jet capacity scales linearly with the fiber rank `m₀`. -/
theorem jetHomogeneousDim_eq_mul_one (m₀ t i : ℕ) :
    jetHomogeneousDim m₀ t i = m₀ * jetHomogeneousDim 1 t i := by
  unfold jetHomogeneousDim
  split_ifs
  · simp
  · simp
  · simp

/-- Homogeneous jet capacity is additive in the fiber rank `m₀`. -/
theorem jetHomogeneousDim_add_left (m₁ m₂ t i : ℕ) :
    jetHomogeneousDim (m₁ + m₂) t i = jetHomogeneousDim m₁ t i + jetHomogeneousDim m₂ t i := by
  rw [jetHomogeneousDim_eq_mul_one (m₁ + m₂), jetHomogeneousDim_eq_mul_one m₁,
    jetHomogeneousDim_eq_mul_one m₂, Nat.add_mul]

/-- Pascal recurrence for homogeneous jet spaces: homogeneous jets of order `i + 1` in `t + 1`
variables (`1 ≤ t`) decompose into jets restricting to `t` variables plus multiples of the last
coordinate of order `i`. -/
theorem jetHomogeneousDim_pascal (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (i : ℕ) :
    jetHomogeneousDim m₀ (t + 1) (i + 1) =
      jetHomogeneousDim m₀ t (i + 1) + jetHomogeneousDim m₀ (t + 1) i := by
  cases t with
  | zero => omega
  | succ t' =>
    rw [jetHomogeneousDim_succ_vars, jetHomogeneousDim_succ_vars, jetHomogeneousDim_succ_vars]
    have hidx : i + 1 + (t' + 1) = (i + (t' + 1)) + 1 := by omega
    have hidx2 : i + 1 + t' = i + (t' + 1) := by omega
    rw [hidx, hidx2, ← Nat.mul_add, ← Nat.choose_succ_succ]

/-- When `1 ≤ m₀` and `1 ≤ t`, every homogeneous jet capacity `jetHomogeneousDim m₀ t i` is
strictly positive. -/
theorem jetHomogeneousDim_pos {m₀ t : ℕ} (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t) (i : ℕ) :
    0 < jetHomogeneousDim m₀ t i := by
  cases t with
  | zero => omega
  | succ t' =>
    rw [jetHomogeneousDim_succ_vars]
    exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))

/-- For `1 ≤ t`, the homogeneous jet capacity `jetHomogeneousDim m₀ t i` is monotone in the jet
order `i`. -/
theorem jetHomogeneousDim_mono_order (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    Monotone (jetHomogeneousDim m₀ t) := by
  cases t with
  | zero => omega
  | succ t' =>
    intro i j hij
    rw [jetHomogeneousDim_succ_vars, jetHomogeneousDim_succ_vars]
    exact Nat.mul_le_mul_left m₀ (Nat.choose_le_choose t' (by omega))

/-- The cumulative Hilbert–Samuel jet capacity `jetCumulativeDim m₀ t k` counting all `m₀`-valued
jets of order strictly less than `k` in `t` formal variables. -/
def jetCumulativeDim (m₀ t k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, jetHomogeneousDim m₀ t i

/-- Explicit unfolding equation for `jetCumulativeDim`. -/
theorem jetCumulativeDim_def (m₀ t k : ℕ) :
    jetCumulativeDim m₀ t k = ∑ i ∈ Finset.range k, jetHomogeneousDim m₀ t i :=
  rfl

/-- At truncation horizon `k = 0`, the cumulative jet capacity vanishes. -/
@[simp] theorem jetCumulativeDim_zero (m₀ t : ℕ) : jetCumulativeDim m₀ t 0 = 0 := by
  simp [jetCumulativeDim]

/-- Zero fiber rank `m₀ = 0` yields zero cumulative jet capacity at every horizon. -/
@[simp] theorem jetCumulativeDim_zero_left (t k : ℕ) : jetCumulativeDim 0 t k = 0 := by
  simp [jetCumulativeDim]

/-- At truncation horizon `k = 1`, the cumulative jet capacity equals `m₀` for every `t`. -/
@[simp] theorem jetCumulativeDim_one (m₀ t : ℕ) : jetCumulativeDim m₀ t 1 = m₀ := by
  simp [jetCumulativeDim]

/-- In one formal variable (`t = 1`), the cumulative jet capacity up to order `< k` is `m₀ * k`. -/
@[simp] theorem jetCumulativeDim_one_var (m₀ k : ℕ) : jetCumulativeDim m₀ 1 k = m₀ * k := by
  simp [jetCumulativeDim, Nat.mul_comm]

/-- Stepping the truncation horizon from `k` to `k + 1` adds `jetHomogeneousDim m₀ t k`. -/
theorem jetCumulativeDim_succ (m₀ t k : ℕ) :
    jetCumulativeDim m₀ t (k + 1) = jetCumulativeDim m₀ t k + jetHomogeneousDim m₀ t k := by
  rw [jetCumulativeDim, Finset.sum_range_succ, ← jetCumulativeDim]

/-- Over a zero-dimensional center (`t = 0`), the cumulative jet capacity equals `m₀` for every
horizon `1 ≤ k`. -/
theorem jetCumulativeDim_zero_vars (m₀ : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    jetCumulativeDim m₀ 0 k = m₀ := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [jetCumulativeDim_succ, ih (by omega), jetHomogeneousDim_zero_vars_succ, add_zero]

/-- Cumulative jet capacity scales linearly with the fiber rank `m₀`. -/
theorem jetCumulativeDim_eq_mul_one (m₀ t k : ℕ) :
    jetCumulativeDim m₀ t k = m₀ * jetCumulativeDim 1 t k := by
  unfold jetCumulativeDim
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ jetHomogeneousDim_eq_mul_one m₀ t i)

/-- Cumulative jet capacity `jetCumulativeDim m₀ t` is monotone in the truncation horizon `k`. -/
theorem jetCumulativeDim_mono (m₀ t : ℕ) : Monotone (jetCumulativeDim m₀ t) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- When `1 ≤ m₀` and `1 ≤ t`, `jetCumulativeDim m₀ t` is strictly increasing in the horizon `k`. -/
theorem jetCumulativeDim_strictMono {m₀ t : ℕ} (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t) :
    StrictMono (jetCumulativeDim m₀ t) := by
  refine strictMono_nat_of_lt_succ (fun k ↦ ?_)
  rw [jetCumulativeDim_succ]
  have hpos := jetHomogeneousDim_pos hm₀ ht k
  omega

/-- When `1 ≤ m₀` and `1 ≤ k`, the cumulative jet capacity `jetCumulativeDim m₀ t k` is strictly
positive for every `t`. -/
theorem jetCumulativeDim_pos {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 < jetCumulativeDim m₀ t k := by
  have hle := jetCumulativeDim_mono m₀ t hk
  rw [jetCumulativeDim_one] at hle
  omega

/-- For `1 ≤ m₀` and `1 ≤ t`, `k ≤ jetCumulativeDim m₀ t k` for every `k : ℕ`. -/
theorem le_jetCumulativeDim {m₀ t : ℕ} (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t) (k : ℕ) :
    k ≤ jetCumulativeDim m₀ t k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [jetCumulativeDim_succ]
    have hpos := jetHomogeneousDim_pos hm₀ ht k
    omega

/-- The exact weighted homogeneous jet sum `∑ i ∈ Finset.range k, i * jetHomogeneousDim m₀ t i`. -/
def jetWeightedSum (m₀ t k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, i * jetHomogeneousDim m₀ t i

/-- Explicit unfolding equation for `jetWeightedSum`. -/
theorem jetWeightedSum_def (m₀ t k : ℕ) :
    jetWeightedSum m₀ t k = ∑ i ∈ Finset.range k, i * jetHomogeneousDim m₀ t i :=
  rfl

/-- At horizon `k = 0`, the weighted jet sum vanishes. -/
@[simp] theorem jetWeightedSum_zero (m₀ t : ℕ) : jetWeightedSum m₀ t 0 = 0 := by
  simp [jetWeightedSum]

/-- At horizon `k = 1`, the weighted jet sum vanishes because the sole term has weight `i = 0`. -/
@[simp] theorem jetWeightedSum_one (m₀ t : ℕ) : jetWeightedSum m₀ t 1 = 0 := by
  simp [jetWeightedSum]

/-- Zero fiber rank `m₀ = 0` yields zero weighted jet sum. -/
@[simp] theorem jetWeightedSum_zero_left (t k : ℕ) : jetWeightedSum 0 t k = 0 := by
  simp [jetWeightedSum]

/-- Stepping the horizon from `k` to `k + 1` in `jetWeightedSum` adds
`k * jetHomogeneousDim m₀ t k`. -/
theorem jetWeightedSum_succ (m₀ t k : ℕ) :
    jetWeightedSum m₀ t (k + 1) = jetWeightedSum m₀ t k + k * jetHomogeneousDim m₀ t k := by
  rw [jetWeightedSum, Finset.sum_range_succ, ← jetWeightedSum]

/-! ### Double Pascal Hockey-Stick Identities & Binomial Absorption -/

/-- **First Hockey-Stick Identity**: for `1 ≤ t` and every `k : ℕ`, the cumulative jet capacity up
to order `< k` equals `m₀ * Nat.choose (k + t - 1) t`. -/
theorem jetCumulativeDim_eq_choose (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    jetCumulativeDim m₀ t k = m₀ * Nat.choose (k + t - 1) t := by
  cases t with
  | zero => omega
  | succ t' =>
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub0 : k + (t' + 1) - 1 = k + t' := by omega
      have hsub1 : k + 1 + (t' + 1) - 1 = (k + t') + 1 := by omega
      rw [jetCumulativeDim_succ, ih, hsub0, hsub1, jetHomogeneousDim_succ_vars, ← Nat.mul_add,
        Nat.add_comm (Nat.choose (k + t') (t' + 1)), ← Nat.choose_succ_succ]

/-- **Second Hockey-Stick Identity**: for `1 ≤ t` and every `k : ℕ`, summing the cumulative jet
capacities `jetCumulativeDim m₀ t j` over `j ∈ Finset.Icc 1 k` yields
`m₀ * Nat.choose (k + t) (t + 1)`. -/
theorem sum_Icc_jetCumulativeDim_eq_choose (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, jetCumulativeDim m₀ t j = m₀ * Nat.choose (k + t) (t + 1) := by
  induction k with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by simp
    rw [hempty, Finset.sum_empty, zero_add, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t), mul_zero]
  | succ k ih =>
    rw [sum_Icc_one_succ, ih, jetCumulativeDim_eq_choose m₀ ht (k + 1)]
    have hsub : k + 1 + t - 1 = k + t := by omega
    have hadd : k + 1 + t = (k + t) + 1 := by omega
    rw [hsub, hadd, ← Nat.mul_add, Nat.add_comm (Nat.choose (k + t) (t + 1)),
      ← Nat.choose_succ_succ]

/-- **Binomial Absorption Identity**: for `1 ≤ t` and every `k : ℕ`,
`(t + 1) * Nat.choose (k + t) (t + 1) = (k + t) * Nat.choose (k + t - 1) t`. -/
theorem mul_choose_succ_eq {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    (t + 1) * Nat.choose (k + t) (t + 1) = (k + t) * Nat.choose (k + t - 1) t := by
  cases t with
  | zero => omega
  | succ t' =>
    have hsub : k + (t' + 1) - 1 = k + t' := by omega
    have hadd : k + (t' + 1) = (k + t') + 1 := by omega
    rw [hsub, hadd]
    have habs := Nat.add_one_mul_choose_eq (k + t') (t' + 1)
    rw [Nat.mul_comm (Nat.choose (k + t' + 1) (t' + 1 + 1))] at habs
    exact habs.symm

/-- Scaled absorption identity relating the second hockey-stick sum of `jetCumulativeDim` directly
to `jetCumulativeDim m₀ t k`. -/
theorem mul_sum_Icc_jetCumulativeDim_eq (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    (t + 1) * ∑ j ∈ Finset.Icc 1 k, jetCumulativeDim m₀ t j =
      (k + t) * jetCumulativeDim m₀ t k := by
  rw [sum_Icc_jetCumulativeDim_eq_choose m₀ ht k, jetCumulativeDim_eq_choose m₀ ht k]
  calc
    (t + 1) * (m₀ * Nat.choose (k + t) (t + 1))
      = m₀ * ((t + 1) * Nat.choose (k + t) (t + 1)) := by ring
    _ = m₀ * ((k + t) * Nat.choose (k + t - 1) t) := by rw [mul_choose_succ_eq ht k]
    _ = (k + t) * (m₀ * Nat.choose (k + t - 1) t) := by ring

/-- Exact complementary identity in `ℕ`: for `1 ≤ t` and any `k : ℕ`, the weighted jet sum plus
the second hockey-stick binomial term equals `k * jetCumulativeDim m₀ t k`. -/
theorem jetWeightedSum_add_choose_eq (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    jetWeightedSum m₀ t k + m₀ * Nat.choose (k + t) (t + 1) = k * jetCumulativeDim m₀ t k := by
  rw [← sum_Icc_jetCumulativeDim_eq_choose m₀ ht k]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [jetWeightedSum_succ, sum_Icc_one_succ, jetCumulativeDim_succ]
    calc
      jetWeightedSum m₀ t k + k * jetHomogeneousDim m₀ t k +
          ((∑ j ∈ Finset.Icc 1 k, jetCumulativeDim m₀ t j) +
            (jetCumulativeDim m₀ t k + jetHomogeneousDim m₀ t k))
        = (jetWeightedSum m₀ t k + ∑ j ∈ Finset.Icc 1 k, jetCumulativeDim m₀ t j) +
            jetCumulativeDim m₀ t k + (k + 1) * jetHomogeneousDim m₀ t k := by ring
      _ = k * jetCumulativeDim m₀ t k + jetCumulativeDim m₀ t k +
            (k + 1) * jetHomogeneousDim m₀ t k := by rw [ih]
      _ = (k + 1) * (jetCumulativeDim m₀ t k + jetHomogeneousDim m₀ t k) := by ring

/-- Exact closed-form polynomial identity in `ℕ` for `jetWeightedSum`: for `1 ≤ t` and any `k : ℕ`,
`(t + 1) * jetWeightedSum m₀ t k = t * (k - 1) * jetCumulativeDim m₀ t k`. -/
theorem mul_jetWeightedSum_eq (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    (t + 1) * jetWeightedSum m₀ t k = t * (k - 1) * jetCumulativeDim m₀ t k := by
  cases k with
  | zero => simp
  | succ k' =>
    have hcomp := jetWeightedSum_add_choose_eq m₀ ht (k' + 1)
    have habs := mul_sum_Icc_jetCumulativeDim_eq m₀ ht (k' + 1)
    rw [sum_Icc_jetCumulativeDim_eq_choose m₀ ht (k' + 1)] at habs
    have hmul : (t + 1) * jetWeightedSum m₀ t (k' + 1) +
        (t + 1) * (m₀ * Nat.choose (k' + 1 + t) (t + 1)) =
        (t + 1) * ((k' + 1) * jetCumulativeDim m₀ t (k' + 1)) := by rw [← Nat.mul_add, hcomp]
    rw [habs] at hmul
    have hrhs : (t + 1) * ((k' + 1) * jetCumulativeDim m₀ t (k' + 1)) =
        t * k' * jetCumulativeDim m₀ t (k' + 1) +
          (k' + 1 + t) * jetCumulativeDim m₀ t (k' + 1) := by ring
    rw [hrhs] at hmul
    have hsub : k' + 1 - 1 = k' := by omega
    rw [hsub]
    exact Nat.add_right_cancel hmul

/-- Real-cast absorption formula expressing `(m₀ * Nat.choose (k + t) (t + 1) : ℝ)` as
`((k + t : ℝ) / (t + 1 : ℝ)) * (jetCumulativeDim m₀ t k : ℝ)`. -/
theorem choose_succ_cast_eq_div_mul (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) =
      (((k : ℝ) + (t : ℝ)) / ((t : ℝ) + 1)) * (jetCumulativeDim m₀ t k : ℝ) := by
  have habs : ((t + 1) * (m₀ * Nat.choose (k + t) (t + 1)) : ℕ) =
      (k + t) * jetCumulativeDim m₀ t k := by
    rw [← sum_Icc_jetCumulativeDim_eq_choose m₀ ht k]
    exact mul_sum_Icc_jetCumulativeDim_eq m₀ ht k
  have habsR : (((t : ℝ) + 1) * ((m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ))) =
      ((k : ℝ) + (t : ℝ)) * (jetCumulativeDim m₀ t k : ℝ) := by exact_mod_cast habs
  have htpos : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff htpos]
  linarith

/-- **Exact Deficit Formula**: the difference between the binomial jet bound
`k * R - m₀ * Nat.choose (k + t) (t + 1)` and Bost's linearized lower bound
`(t / (t + 1)) * (k - 1) * R` equals `((k + t) / (t + 1)) * (R - jetCumulativeDim m₀ t k)`. -/
theorem jet_deficit_sub_bost_lower_eq (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) (R : ℝ) :
    (k : ℝ) * R - (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) -
        ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) * R =
      (((k : ℝ) + (t : ℝ)) / ((t : ℝ) + 1)) * (R - (jetCumulativeDim m₀ t k : ℝ)) := by
  rw [choose_succ_cast_eq_div_mul m₀ ht k]
  have htpos : ((t : ℝ) + 1) ≠ 0 := by positivity
  field_simp [htpos]
  ring

/-- Whenever `(jetCumulativeDim m₀ t k : ℝ) ≤ R` and `1 ≤ t`, Bost's closed-form expression
`((t : ℝ) / (t + 1 : ℝ)) * ((k : ℝ) - 1) * R` bounds
`(k : ℝ) * R - m₀ * Nat.choose (k + t) (t + 1)` from below. -/
theorem bost_lower_le_jet_deficit (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) {R : ℝ}
    (hR : (jetCumulativeDim m₀ t k : ℝ) ≤ R) :
    ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) * R ≤
      (k : ℝ) * R - (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) := by
  have hdiff := jet_deficit_sub_bost_lower_eq m₀ ht k R
  have hnonneg :
      0 ≤ (((k : ℝ) + (t : ℝ)) / ((t : ℝ) + 1)) * (R - (jetCumulativeDim m₀ t k : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- At exact capacity `R = (jetCumulativeDim m₀ t k : ℝ)`, the binomial deficit expression
coincides identically with Bost's linearized form `((t : ℝ) / (t + 1 : ℝ)) * ((k : ℝ) - 1) * R`. -/
theorem jet_deficit_eq_bost_lower (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    (k : ℝ) * (jetCumulativeDim m₀ t k : ℝ) - (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) =
      ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) * (jetCumulativeDim m₀ t k : ℝ) := by
  have hdiff := jet_deficit_sub_bost_lower_eq m₀ ht k (jetCumulativeDim m₀ t k : ℝ)
  rw [sub_self, mul_zero] at hdiff
  linarith

/-! ### Hardy–Littlewood–Abel Jet Rearrangement Inequality -/

/-- **Abel Tail-Sum Identity**: for any real sequence `r : ℕ → ℝ` and horizon `T : ℕ`, the
order-weighted sum `∑ i ∈ Finset.range T, (i : ℝ) * r i` equals the sum of tail sums
`∑ j ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico j T, r i`. -/
theorem sum_range_mul_eq_sum_Icc_tail (r : ℕ → ℝ) (T : ℕ) :
    ∑ i ∈ Finset.range T, (i : ℝ) * r i =
      ∑ j ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico j T, r i := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, sum_Icc_one_succ]
    have hempty : Finset.Ico (T + 1) (T + 1) = ∅ := by simp
    rw [hempty, Finset.sum_empty, add_zero]
    have hstep :
        ∑ j ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico j (T + 1), r i =
          ∑ j ∈ Finset.Icc 1 T, ((∑ i ∈ Finset.Ico j T, r i) + r T) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [Ico_succ_right hj.2, Finset.sum_insert (notMem_Ico_self j T), add_comm]
    rw [hstep, Finset.sum_add_distrib, Finset.sum_const, card_Icc_one, nsmul_eq_mul]

/-- **Abel Partial-Sum Identity**: for any real sequence `r : ℕ → ℝ` and horizon `T : ℕ`,
`∑ i ∈ Finset.range T, (i : ℝ) * r i = T * R - ∑ j ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range j, r i`. -/
theorem sum_range_mul_eq_sub_sum_Icc_prefix (r : ℕ → ℝ) (T : ℕ) :
    ∑ i ∈ Finset.range T, (i : ℝ) * r i =
      (T : ℝ) * (∑ i ∈ Finset.range T, r i) -
        ∑ j ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range j, r i := by
  rw [sum_range_mul_eq_sum_Icc_tail]
  have hrewrite :
      ∑ j ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico j T, r i =
        ∑ j ∈ Finset.Icc 1 T, ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, r i) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hsplit := sum_range_add_sum_Ico r hj.2
    linarith
  rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_const, card_Icc_one, nsmul_eq_mul]

/-- **Unconditional Hardy–Littlewood–Abel Clipped Rearrangement Lower Bound**: for arbitrary
nonnegative sequences `r g : ℕ → ℝ` satisfying `r i ≤ g i` for `i < k`, and for ALL `T, k : ℕ`
(including when `T < k`), the sum of clipped capacity remainders `max 0 (R - ∑ i < j, g i)` over
`j ∈ Finset.Icc 1 k` bounds `∑ i ∈ Finset.range T, (i : ℝ) * r i` from below. -/
theorem sum_Icc_max_sub_le_sum_range_mul {r g : ℕ → ℝ} (T k : ℕ)
    (hr : ∀ i, 0 ≤ r i) (hg : ∀ i, 0 ≤ g i) (hrg : ∀ i < k, r i ≤ g i) :
    ∑ j ∈ Finset.Icc 1 k,
        max 0 ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, g i) ≤
      ∑ i ∈ Finset.range T, (i : ℝ) * r i := by
  rw [sum_range_mul_eq_sum_Icc_tail]
  let m := min k T
  have hterm_le :
      ∀ j ∈ Finset.Icc 1 m,
        max 0 ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, g i) ≤
          ∑ i ∈ Finset.Ico j T, r i := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj_le_k : j ≤ k := le_trans hj.2 (min_le_left k T)
    have hj_le_T : j ≤ T := le_trans hj.2 (min_le_right k T)
    apply max_le (Finset.sum_nonneg (fun i _ ↦ hr i))
    have hsplit := sum_range_add_sum_Ico r hj_le_T
    have hpref : ∑ i ∈ Finset.range j, r i ≤ ∑ i ∈ Finset.range j, g i := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.mem_range] at hi
      exact hrg i (lt_of_lt_of_le hi hj_le_k)
    linarith
  have hextra_zero :
      ∀ j ∈ Finset.Ico (m + 1) (k + 1),
        max 0 ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, g i) = 0 := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hT_lt_j : T < j := by
      have hmin : m = min k T := rfl
      omega
    have hj_le_k : j ≤ k := by omega
    have hR_le_G : ∑ i ∈ Finset.range T, r i ≤ ∑ i ∈ Finset.range j, g i := by
      calc
        ∑ i ∈ Finset.range T, r i
          ≤ ∑ i ∈ Finset.range T, g i := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_range] at hi
            exact hrg i (lt_trans hi (lt_of_lt_of_le hT_lt_j hj_le_k))
        _ ≤ ∑ i ∈ Finset.range j, g i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt hT_lt_j))
              (fun i _ _ ↦ hg i)
    exact max_eq_left (by linarith)
  have hsub_m_T : Finset.Icc 1 m ⊆ Finset.Icc 1 T := by
    intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, le_trans hj.2 (min_le_right k T)⟩
  calc
    ∑ j ∈ Finset.Icc 1 k,
        max 0 ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, g i)
      ≤ ∑ j ∈ Finset.Icc 1 m ∪ Finset.Ico (m + 1) (k + 1),
          max 0 ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, g i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_union_Icc_Ico k m)
          (fun _ _ _ ↦ le_max_left 0 _)
    _ = (∑ j ∈ Finset.Icc 1 m,
          max 0 ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, g i)) +
        ∑ j ∈ Finset.Ico (m + 1) (k + 1),
          max 0 ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, g i) := by
        rw [Finset.sum_union (disjoint_Icc_Ico_succ m k)]
    _ = ∑ j ∈ Finset.Icc 1 m,
          max 0 ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, g i) := by
        rw [Finset.sum_eq_zero hextra_zero, add_zero]
    _ ≤ ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Ico j T, r i :=
        Finset.sum_le_sum hterm_le
    _ ≤ ∑ j ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Ico j T, r i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_m_T
          (fun _ _ _ ↦ Finset.sum_nonneg (fun i _ ↦ hr i))

/-- Unconditional unclipped rearrangement inequality: dropping `max 0` preserves the lower bound
`k * R - ∑ j ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range j, g i ≤ ∑ i ∈ Finset.range T, (i : ℝ) * r i`
for ALL `T, k : ℕ`. -/
theorem mul_sum_sub_sum_Icc_le_sum_range_mul {r g : ℕ → ℝ} (T k : ℕ)
    (hr : ∀ i, 0 ≤ r i) (hg : ∀ i, 0 ≤ g i) (hrg : ∀ i < k, r i ≤ g i) :
    (k : ℝ) * (∑ i ∈ Finset.range T, r i) -
        ∑ j ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range j, g i ≤
      ∑ i ∈ Finset.range T, (i : ℝ) * r i := by
  have hconst :
      (k : ℝ) * (∑ i ∈ Finset.range T, r i) -
          ∑ j ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range j, g i =
        ∑ j ∈ Finset.Icc 1 k,
          ((∑ i ∈ Finset.range T, r i) - ∑ i ∈ Finset.range j, g i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_Icc_one, nsmul_eq_mul]
  refine le_trans ?_ (sum_Icc_max_sub_le_sum_range_mul T k hr hg hrg)
  rw [hconst]
  exact Finset.sum_le_sum (fun _ _ ↦ le_max_right 0 _)

/-- When `∑ i ∈ Finset.range k, g i ≤ R` and `0 ≤ g i`, every prefix remainder `R - ∑ i < j, g i`
for `j ∈ Finset.Icc 1 k` is nonnegative, so the clipped sum equals the unclipped linear form. -/
theorem sum_Icc_max_sub_eq_of_sum_le {g : ℕ → ℝ} (k : ℕ) {R : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hR : ∑ i ∈ Finset.range k, g i ≤ R) :
    ∑ j ∈ Finset.Icc 1 k, max 0 (R - ∑ i ∈ Finset.range j, g i) =
      (k : ℝ) * R - ∑ j ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range j, g i := by
  have hcongr :
      ∑ j ∈ Finset.Icc 1 k, max 0 (R - ∑ i ∈ Finset.range j, g i) =
        ∑ j ∈ Finset.Icc 1 k, (R - ∑ i ∈ Finset.range j, g i) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hpref :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.2) (fun i _ _ ↦ hg i)
    exact max_eq_right (by linarith)
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, card_Icc_one, nsmul_eq_mul]

/-- **Specialized Binomial Jet Rearrangement Bound**: for `1 ≤ t` and any `T, k : ℕ`, if `0 ≤ r i`
and `r i ≤ (jetHomogeneousDim m₀ t i : ℝ)` for `i < k`, then
`(k : ℝ) * R - m₀ * Nat.choose (k + t) (t + 1)` is bounded above by `∑ i < T, (i : ℝ) * r i`. -/
theorem jet_deficit_le_sum_range_mul {r : ℕ → ℝ} (T m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ)
    (hr : ∀ i, 0 ≤ r i) (hrg : ∀ i < k, r i ≤ (jetHomogeneousDim m₀ t i : ℝ)) :
    (k : ℝ) * (∑ i ∈ Finset.range T, r i) - (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) ≤
      ∑ i ∈ Finset.range T, (i : ℝ) * r i := by
  have hg : ∀ i, 0 ≤ (jetHomogeneousDim m₀ t i : ℝ) := fun i ↦ Nat.cast_nonneg _
  have hbase := mul_sum_sub_sum_Icc_le_sum_range_mul T k hr hg hrg
  have hsum_cast :
      ∑ j ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range j, (jetHomogeneousDim m₀ t i : ℝ) =
        (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) := by
    have hnat := sum_Icc_jetCumulativeDim_eq_choose m₀ ht k
    unfold jetCumulativeDim at hnat
    exact_mod_cast hnat
  linarith

/-- **Bost's Closed-Form Jet Rearrangement Inequality** (Bost 2001, Lemma 4.12): when `1 ≤ t`,
`0 ≤ r i`, `r i ≤ (jetHomogeneousDim m₀ t i : ℝ)` for `i < k`, and
`(jetCumulativeDim m₀ t k : ℝ) ≤ R`, the weighted order sum satisfies
`((t : ℝ) / (t + 1 : ℝ)) * ((k : ℝ) - 1) * R ≤ ∑ i < T, i * r i`. -/
theorem bost_jet_rearrangement_le {r : ℕ → ℝ} (T m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ)
    (hr : ∀ i, 0 ≤ r i) (hrg : ∀ i < k, r i ≤ (jetHomogeneousDim m₀ t i : ℝ))
    (hR : (jetCumulativeDim m₀ t k : ℝ) ≤ ∑ i ∈ Finset.range T, r i) :
    ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) * (∑ i ∈ Finset.range T, r i) ≤
      ∑ i ∈ Finset.range T, (i : ℝ) * r i :=
  le_trans (bost_lower_le_jet_deficit m₀ ht k hR)
    (jet_deficit_le_sum_range_mul T m₀ ht k hr hrg)

/-- Combined two-step chain linking Bost's absorbed lower bound, the binomial hockey-stick deficit,
and the weighted order sum `∑ i ∈ Finset.range T, (i : ℝ) * r i`. -/
theorem bost_jet_rearrangement_chain {r : ℕ → ℝ} (T m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ)
    (hr : ∀ i, 0 ≤ r i) (hrg : ∀ i < k, r i ≤ (jetHomogeneousDim m₀ t i : ℝ))
    (hR : (jetCumulativeDim m₀ t k : ℝ) ≤ ∑ i ∈ Finset.range T, r i) :
    ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) * (∑ i ∈ Finset.range T, r i) ≤
        (k : ℝ) * (∑ i ∈ Finset.range T, r i) - (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) ∧
      (k : ℝ) * (∑ i ∈ Finset.range T, r i) - (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) ≤
        ∑ i ∈ Finset.range T, (i : ℝ) * r i :=
  ⟨bost_lower_le_jet_deficit m₀ ht k hR, jet_deficit_le_sum_range_mul T m₀ ht k hr hrg⟩

/-! ### Linear-Slope Bost Jet Evaluation Upper Bounds -/

private lemma sum_mul_le_linear_sub {r μ_step : ℕ → ℝ} (T : ℕ) {β α_pos : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hμ : ∀ i < T, μ_step i ≤ β - α_pos * (i : ℝ)) :
    ∑ i ∈ Finset.range T, r i * μ_step i ≤
      β * (∑ i ∈ Finset.range T, r i) - α_pos * ∑ i ∈ Finset.range T, (i : ℝ) * r i := by
  calc
    ∑ i ∈ Finset.range T, r i * μ_step i
      ≤ ∑ i ∈ Finset.range T, (β * r i - α_pos * ((i : ℝ) * r i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hmul := mul_le_mul_of_nonneg_left (hμ i (Finset.mem_range.mp hi)) (hr i)
        linarith
    _ = β * (∑ i ∈ Finset.range T, r i) - α_pos * ∑ i ∈ Finset.range T, (i : ℝ) * r i := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Unnormalized linear-slope weighted jet evaluation bound: if each graded step slope satisfies
`μ_step i ≤ β - α_pos * (i : ℝ)` for `i < T` with `0 ≤ α_pos` and
`(jetCumulativeDim m₀ t k : ℝ) ≤ R`, then
`∑ i < T, r i * μ_step i ≤ (β - α_pos * (t / (t + 1)) * (k - 1)) * R`. -/
theorem sum_mul_le_bost_linear_jet_bound {r μ_step : ℕ → ℝ} (T m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (k : ℕ) {β α_pos : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hrg : ∀ i < k, r i ≤ (jetHomogeneousDim m₀ t i : ℝ))
    (hμ : ∀ i < T, μ_step i ≤ β - α_pos * (i : ℝ)) (hα : 0 ≤ α_pos)
    (hR : (jetCumulativeDim m₀ t k : ℝ) ≤ ∑ i ∈ Finset.range T, r i) :
    ∑ i ∈ Finset.range T, r i * μ_step i ≤
      (β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1)) * ∑ i ∈ Finset.range T, r i := by
  have hstep := sum_mul_le_linear_sub T hr hμ
  have hscaled := mul_le_mul_of_nonneg_left (bost_jet_rearrangement_le T m₀ ht k hr hrg hR) hα
  have hexp :
      (β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1)) * ∑ i ∈ Finset.range T, r i =
        β * (∑ i ∈ Finset.range T, r i) -
          α_pos * (((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) * ∑ i ∈ Finset.range T, r i) := by
    ring
  linarith

/-- **Bost's Linear-Slope Jet Evaluation Bound** (bounded-index hypothesis `i < T`): when
`μ_step i ≤ β - α_pos * (i : ℝ)` for `i < T` with `0 ≤ α_pos`, `1 ≤ t`, `0 < R`, and
`(jetCumulativeDim m₀ t k : ℝ) ≤ R`, the normalized weighted evaluation slope is bounded above by
`β - α_pos * ((t : ℝ) / (t + 1 : ℝ)) * ((k : ℝ) - 1)`. -/
theorem bost_linear_jet_sum_le_of_lt {r μ_step : ℕ → ℝ} (T m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (k : ℕ) {β α_pos : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hrg : ∀ i < k, r i ≤ (jetHomogeneousDim m₀ t i : ℝ))
    (hμ : ∀ i < T, μ_step i ≤ β - α_pos * (i : ℝ)) (hα : 0 ≤ α_pos)
    (hR_pos : 0 < ∑ i ∈ Finset.range T, r i)
    (hR : (jetCumulativeDim m₀ t k : ℝ) ≤ ∑ i ∈ Finset.range T, r i) :
    (1 / ∑ i ∈ Finset.range T, r i) * ∑ i ∈ Finset.range T, r i * μ_step i ≤
      β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) := by
  have hunnorm := sum_mul_le_bost_linear_jet_bound T m₀ ht k hr hrg hμ hα hR
  have hmul := mul_le_mul_of_nonneg_left hunnorm (by positivity : 0 ≤ 1 / ∑ i ∈ Finset.range T, r i)
  have hR_ne : ∑ i ∈ Finset.range T, r i ≠ 0 := ne_of_gt hR_pos
  have hrhs : (1 / ∑ i ∈ Finset.range T, r i) *
      ((β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1)) * ∑ i ∈ Finset.range T, r i) =
      β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) := by field_simp [hR_ne]
  linarith

/-- **Bost's Linear-Slope Jet Evaluation Bound** (`bost_linear_jet_sum_le`): when
`μ_step i ≤ β - α_pos * (i : ℝ)` with `0 ≤ α_pos`, `1 ≤ t`, `0 < R`, and
`(jetCumulativeDim m₀ t k : ℝ) ≤ R`, the normalized weighted evaluation sum satisfies
`(1 / R) * ∑ i < T, r i * μ_step i ≤ β - α_pos * ((t : ℝ) / (t + 1 : ℝ)) * ((k : ℝ) - 1)`. -/
theorem bost_linear_jet_sum_le {r μ_step : ℕ → ℝ} (T m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ)
    {β α_pos : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hrg : ∀ i < k, r i ≤ (jetHomogeneousDim m₀ t i : ℝ))
    (hμ : ∀ i, μ_step i ≤ β - α_pos * (i : ℝ)) (hα : 0 ≤ α_pos)
    (hR_pos : 0 < ∑ i ∈ Finset.range T, r i)
    (hR : (jetCumulativeDim m₀ t k : ℝ) ≤ ∑ i ∈ Finset.range T, r i) :
    (1 / ∑ i ∈ Finset.range T, r i) * ∑ i ∈ Finset.range T, r i * μ_step i ≤
      β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) :=
  bost_linear_jet_sum_le_of_lt T m₀ ht k hr hrg (fun i _ ↦ hμ i) hα hR_pos hR

/-- Variant of `bost_linear_jet_sum_le` deducing `0 < R` automatically from `1 ≤ m₀`, `1 ≤ k`, and
`(jetCumulativeDim m₀ t k : ℝ) ≤ R`. -/
theorem bost_linear_jet_sum_le_of_pos_rank {r μ_step : ℕ → ℝ} (T : ℕ) {m₀ t k : ℕ}
    (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t) (hk : 1 ≤ k) {β α_pos : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hrg : ∀ i < k, r i ≤ (jetHomogeneousDim m₀ t i : ℝ))
    (hμ : ∀ i < T, μ_step i ≤ β - α_pos * (i : ℝ)) (hα : 0 ≤ α_pos)
    (hR : (jetCumulativeDim m₀ t k : ℝ) ≤ ∑ i ∈ Finset.range T, r i) :
    (1 / ∑ i ∈ Finset.range T, r i) * ∑ i ∈ Finset.range T, r i * μ_step i ≤
      β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) := by
  have hcap_pos : 0 < (jetCumulativeDim m₀ t k : ℝ) := by
    exact_mod_cast jetCumulativeDim_pos hm₀ t hk
  exact bost_linear_jet_sum_le_of_lt T m₀ ht k hr hrg hμ hα (lt_of_lt_of_le hcap_pos hR) hR

/-- Sharper unabsorbed binomial version of Bost's linear-slope evaluation bound, retaining the
exact hockey-stick ratio `(m₀ * Nat.choose (k + t) (t + 1) : ℝ) / R` without requiring
`(jetCumulativeDim m₀ t k : ℝ) ≤ R`. -/
theorem bost_linear_jet_sum_le_sharp {r μ_step : ℕ → ℝ} (T m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (k : ℕ) {β α_pos : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hrg : ∀ i < k, r i ≤ (jetHomogeneousDim m₀ t i : ℝ))
    (hμ : ∀ i < T, μ_step i ≤ β - α_pos * (i : ℝ)) (hα : 0 ≤ α_pos)
    (hR_pos : 0 < ∑ i ∈ Finset.range T, r i) :
    (1 / ∑ i ∈ Finset.range T, r i) * ∑ i ∈ Finset.range T, r i * μ_step i ≤
      β - α_pos * ((k : ℝ) - ((m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ)) /
        ∑ i ∈ Finset.range T, r i) := by
  have hstep := sum_mul_le_linear_sub T hr hμ
  have hscaled := mul_le_mul_of_nonneg_left (jet_deficit_le_sum_range_mul T m₀ ht k hr hrg) hα
  have hunnorm : ∑ i ∈ Finset.range T, r i * μ_step i ≤
      β * (∑ i ∈ Finset.range T, r i) - α_pos * ((k : ℝ) * (∑ i ∈ Finset.range T, r i) -
        (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hunnorm (by positivity : 0 ≤ 1 / ∑ i ∈ Finset.range T, r i)
  have hR_ne : ∑ i ∈ Finset.range T, r i ≠ 0 := ne_of_gt hR_pos
  have hrhs : (1 / ∑ i ∈ Finset.range T, r i) *
      (β * (∑ i ∈ Finset.range T, r i) - α_pos * ((k : ℝ) * (∑ i ∈ Finset.range T, r i) -
        (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ))) =
      β - α_pos * ((k : ℝ) - ((m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ)) /
        ∑ i ∈ Finset.range T, r i) := by field_simp [hR_ne]
  linarith

/-! ### Polynomial Binomial Upper Bounds, Bracketing & `d > t` Superlinear Divergence -/

/-- Factorial-scaled binomial upper bound `t ! * Nat.choose n t ≤ n ^ t` for all `n, t : ℕ`. -/
theorem factorial_mul_choose_le_pow (n t : ℕ) :
    Nat.factorial t * Nat.choose n t ≤ n ^ t := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n t

/-- Elementary binomial upper bound `Nat.choose n t ≤ n ^ t` for all `n, t : ℕ`. -/
theorem choose_le_pow (n t : ℕ) : Nat.choose n t ≤ n ^ t := by
  calc
    Nat.choose n t = 1 * Nat.choose n t := (Nat.one_mul _).symm
    _ ≤ Nat.factorial t * Nat.choose n t := Nat.mul_le_mul_right _ (Nat.factorial_pos t)
    _ ≤ n ^ t := factorial_mul_choose_le_pow n t

/-- Elementary upper bound `Nat.choose (k + t - 1) t ≤ (k + t) ^ t` for all `k, t : ℕ`. -/
theorem choose_add_sub_one_le_add_pow (k t : ℕ) :
    Nat.choose (k + t - 1) t ≤ (k + t) ^ t :=
  le_trans (choose_le_pow (k + t - 1) t) (Nat.pow_le_pow_left (Nat.sub_le (k + t) 1) t)

/-- Homogeneous degree-`t` comparison in `k`: for `1 ≤ k`,
`Nat.choose (k + t - 1) t ≤ (t + 1) ^ t * k ^ t`. -/
theorem choose_add_sub_one_le_mul_pow {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    Nat.choose (k + t - 1) t ≤ (t + 1) ^ t * k ^ t := by
  have hlin : k + t ≤ (t + 1) * k := by
    have hmul : t ≤ t * k := Nat.le_mul_of_pos_right t hk
    calc
      k + t ≤ k + t * k := Nat.add_le_add_left hmul k
      _ = (t + 1) * k := by ring
  calc
    Nat.choose (k + t - 1) t ≤ (k + t) ^ t := choose_add_sub_one_le_add_pow k t
    _ ≤ ((t + 1) * k) ^ t := Nat.pow_le_pow_left hlin t
    _ = (t + 1) ^ t * k ^ t := Nat.mul_pow (t + 1) k t

/-- Polynomial upper bound on cumulative jet capacity: for `1 ≤ t` and any `m₀, k : ℕ`,
`jetCumulativeDim m₀ t k ≤ m₀ * (k + t) ^ t`. -/
theorem jetCumulativeDim_le_mul_add_pow (m₀ : ℕ) {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    jetCumulativeDim m₀ t k ≤ m₀ * (k + t) ^ t := by
  rw [jetCumulativeDim_eq_choose m₀ ht k]
  exact Nat.mul_le_mul_left m₀ (choose_add_sub_one_le_add_pow k t)

/-- Pure `k ^ t` upper bound on cumulative jet capacity: for `1 ≤ t` and `1 ≤ k`,
`jetCumulativeDim m₀ t k ≤ m₀ * (t + 1) ^ t * k ^ t`. -/
theorem jetCumulativeDim_le_const_mul_pow (m₀ : ℕ) {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    jetCumulativeDim m₀ t k ≤ m₀ * (t + 1) ^ t * k ^ t := by
  rw [jetCumulativeDim_eq_choose m₀ ht k, Nat.mul_assoc]
  exact Nat.mul_le_mul_left m₀ (choose_add_sub_one_le_mul_pow hk t)

/-- **Unique Jet-Horizon Bracketing**: whenever `1 ≤ m₀`, `1 ≤ t`, and `(m₀ : ℝ) ≤ R`, there exists
a unique truncation horizon `k : ℕ` satisfying `(jetCumulativeDim m₀ t k : ℝ) ≤ R` and
`R < (jetCumulativeDim m₀ t (k + 1) : ℝ)`, and this `k` satisfies `1 ≤ k`. -/
theorem exists_unique_bracketing_jet_horizon {m₀ t : ℕ} (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t) {R : ℝ}
    (hR : (m₀ : ℝ) ≤ R) :
    ∃! k : ℕ, 1 ≤ k ∧ (jetCumulativeDim m₀ t k : ℝ) ≤ R ∧
      R < (jetCumulativeDim m₀ t (k + 1) : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hex : ∃ n : ℕ, R < (jetCumulativeDim m₀ t n : ℝ) := by
    refine ⟨N, lt_of_lt_of_le hN ?_⟩
    exact_mod_cast le_jetCumulativeDim hm₀ ht N
  classical
  let n₀ := Nat.find hex
  have hn₀_spec : R < (jetCumulativeDim m₀ t n₀ : ℝ) := Nat.find_spec hex
  have hn₀_gt_one : 1 < n₀ := by
    by_contra hle
    rcases (by omega : n₀ = 0 ∨ n₀ = 1) with hn₀ | hn₀
    · rw [hn₀] at hn₀_spec
      simp only [jetCumulativeDim_zero, Nat.cast_zero] at hn₀_spec
      have hm₀_nonneg : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
      linarith
    · rw [hn₀] at hn₀_spec
      simp only [jetCumulativeDim_one] at hn₀_spec
      linarith
  let k := n₀ - 1
  have hk_succ : k + 1 = n₀ := by omega
  have hk_ge_one : 1 ≤ k := by omega
  have hk_le_R : (jetCumulativeDim m₀ t k : ℝ) ≤ R := by
    have hnot : ¬ R < (jetCumulativeDim m₀ t k : ℝ) := Nat.find_min hex (by omega)
    linarith
  have hk_upper : R < (jetCumulativeDim m₀ t (k + 1) : ℝ) := by
    rw [hk_succ]
    exact hn₀_spec
  refine ⟨k, ⟨hk_ge_one, hk_le_R, hk_upper⟩, fun k' ⟨_, hk'_le, hk'_gt⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : (jetCumulativeDim m₀ t (k' + 1) : ℝ) ≤ (jetCumulativeDim m₀ t k : ℝ) := by
      exact_mod_cast (jetCumulativeDim_strictMono hm₀ ht).monotone (by omega)
    linarith
  · have hmono : (jetCumulativeDim m₀ t (k + 1) : ℝ) ≤ (jetCumulativeDim m₀ t k' : ℝ) := by
      exact_mod_cast (jetCumulativeDim_strictMono hm₀ ht).monotone (by omega)
    linarith

/-- Quantitative `R ^ (1 / t)` lower bound on any bracketing jet horizon `k`: if `1 ≤ m₀`, `1 ≤ t`,
`0 ≤ R`, and `R < (jetCumulativeDim m₀ t (k + 1) : ℝ)`, then
`((t ! * R) / m₀) ^ (1 / t) - (t + 1) < (k : ℝ) - 1`. -/
theorem rpow_lt_bracketing_jet_horizon {m₀ t k : ℕ} (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t) {R : ℝ}
    (hR_nonneg : 0 ≤ R) (hupper : R < (jetCumulativeDim m₀ t (k + 1) : ℝ)) :
    (((Nat.factorial t : ℝ) * R) / (m₀ : ℝ)) ^ (1 / (t : ℝ)) - ((t : ℝ) + 1) < (k : ℝ) - 1 := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hfact_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hnat_cap : Nat.factorial t * jetCumulativeDim m₀ t (k + 1) ≤ m₀ * (k + t) ^ t := by
    rw [jetCumulativeDim_eq_choose m₀ ht (k + 1)]
    have hsub : k + 1 + t - 1 = k + t := by omega
    rw [hsub]
    calc
      Nat.factorial t * (m₀ * Nat.choose (k + t) t)
        = m₀ * (Nat.factorial t * Nat.choose (k + t) t) := by ring
      _ ≤ m₀ * (k + t) ^ t := Nat.mul_le_mul_left m₀ (factorial_mul_choose_le_pow (k + t) t)
  have hreal_cap : (Nat.factorial t : ℝ) * R < (m₀ : ℝ) * ((k : ℝ) + (t : ℝ)) ^ t := by
    have h2 : (Nat.factorial t : ℝ) * (jetCumulativeDim m₀ t (k + 1) : ℝ) ≤
        (m₀ : ℝ) * ((k : ℝ) + (t : ℝ)) ^ t := by exact_mod_cast hnat_cap
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hupper hfact_pos) h2
  have hdiv_lt : (((Nat.factorial t : ℝ) * R) / (m₀ : ℝ)) < (((k : ℝ) + (t : ℝ)) ^ (t : ℝ)) := by
    rw [Real.rpow_natCast, div_lt_iff₀ hm₀_pos]
    linarith
  have hkt_pos : 0 < (k : ℝ) + (t : ℝ) := by positivity
  have hrpow := Real.rpow_lt_rpow (by positivity) hdiv_lt (one_div_pos.mpr ht_pos)
  have hcancel : (((k : ℝ) + (t : ℝ)) ^ (t : ℝ)) ^ (1 / (t : ℝ)) = (k : ℝ) + (t : ℝ) := by
    rw [← Real.rpow_mul hkt_pos.le, mul_one_div_cancel (ne_of_gt ht_pos), Real.rpow_one]
  rw [hcancel] at hrpow
  linarith

/-- **Bost's Horizon-Free `R ^ (1 / t)` Jet Evaluation Bound**: when `1 ≤ m₀`, `1 ≤ t`,
`(m₀ : ℝ) ≤ R`, `r i ≤ (jetHomogeneousDim m₀ t i : ℝ)`, and `μ_step i ≤ β - α_pos * i`
(`0 ≤ α_pos`), choosing the unique bracketing horizon yields the explicit rank-power slope bound
`β - α_pos * (t / (t + 1)) * (((t ! * R) / m₀) ^ (1 / t) - (t + 1))` without any free `k`. -/
theorem bost_linear_jet_sum_le_rpow {r μ_step : ℕ → ℝ} (T : ℕ) {m₀ t : ℕ}
    (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t) {β α_pos : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hrg : ∀ i, r i ≤ (jetHomogeneousDim m₀ t i : ℝ))
    (hμ : ∀ i < T, μ_step i ≤ β - α_pos * (i : ℝ)) (hα : 0 ≤ α_pos)
    (hR : (m₀ : ℝ) ≤ ∑ i ∈ Finset.range T, r i) :
    (1 / ∑ i ∈ Finset.range T, r i) * ∑ i ∈ Finset.range T, r i * μ_step i ≤
      β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) *
        (((((Nat.factorial t : ℝ) * ∑ i ∈ Finset.range T, r i) / (m₀ : ℝ)) ^ (1 / (t : ℝ))) -
          ((t : ℝ) + 1)) := by
  obtain ⟨k, ⟨hk_ge, hk_le, hk_gt⟩, _⟩ := exists_unique_bracketing_jet_horizon hm₀ ht hR
  have hbost :=
    bost_linear_jet_sum_le_of_pos_rank T hm₀ ht hk_ge hr (fun i _ ↦ hrg i) hμ hα hk_le
  have hR_nn : 0 ≤ ∑ i ∈ Finset.range T, r i :=
    le_trans (Nat.cast_nonneg m₀) hR
  have hrpow_lt := rpow_lt_bracketing_jet_horizon hm₀ ht hR_nn hk_gt
  have hη_nn : 0 ≤ α_pos * ((t : ℝ) / ((t : ℝ) + 1)) := by positivity
  have hpen := mul_le_mul_of_nonneg_left hrpow_lt.le hη_nn
  linarith

/-- **`d > t` Superlinear Divergence Theorem**: when ambient section rank satisfies
`c * (D : ℝ) ^ d ≤ R D` (`0 < c`, `1 ≤ t < d`) and `0 < α_pos`, for any leading coefficient `β`
and any linear lower bound `γ * D + δ` there exists `D₀ : ℕ` such that for all `D ≥ D₀`, there
exists `k ≥ 1` with `(jetCumulativeDim m₀ t k : ℝ) ≤ R D` and
`β * (D : ℝ) - α_pos * ((t : ℝ) / (t + 1 : ℝ)) * ((k : ℝ) - 1) < γ * (D : ℝ) + δ`. -/
theorem bost_superlinear_divergence (m₀ : ℕ) {t d : ℕ} (ht : 1 ≤ t) (htd : t < d)
    {R : ℕ → ℝ} {c α_pos : ℝ} (hc : 0 < c) (hα : 0 < α_pos)
    (hR : ∀ D : ℕ, c * (D : ℝ) ^ d ≤ R D) (β γ δ : ℝ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ k : ℕ, 1 ≤ k ∧
      (jetCumulativeDim m₀ t k : ℝ) ≤ R D ∧
      β * (D : ℝ) - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) < γ * (D : ℝ) + δ := by
  let η : ℝ := α_pos * ((t : ℝ) / ((t : ℝ) + 1))
  have hη_pos : 0 < η := by
    dsimp [η]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((|β - γ| + |δ| + 1) / η)
  have hηM : |β - γ| + |δ| + 1 < η * (M : ℝ) := by
    have hdiv := (div_lt_iff₀ hη_pos).mp hM_gt
    linarith
  let K_cap : ℝ := (m₀ : ℝ) * (((M : ℝ) + (t : ℝ) + 1) ^ t)
  obtain ⟨D₁, hD₁_gt⟩ := exists_nat_gt (K_cap / c)
  refine ⟨max 1 D₁, ?_⟩
  intro D hD
  have hD_ge_one : 1 ≤ D := le_trans (le_max_left 1 D₁) hD
  have hD_ge_D₁ : D₁ ≤ D := le_trans (le_max_right 1 D₁) hD
  have hD_real_ge_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge_one
  let k : ℕ := M * D + 1
  refine ⟨k, by omega, ?_, ?_⟩
  · have hkt_le : k + t ≤ (M + t + 1) * D := by
      have htD : t ≤ t * D := Nat.le_mul_of_pos_right t hD_ge_one
      calc
        k + t = M * D + 1 + t := rfl
        _ ≤ M * D + D + t * D := by omega
        _ = (M + t + 1) * D := by ring
    have hcap_nat : jetCumulativeDim m₀ t k ≤ m₀ * ((M + t + 1) ^ t * D ^ t) := by
      calc
        jetCumulativeDim m₀ t k ≤ m₀ * (k + t) ^ t := jetCumulativeDim_le_mul_add_pow m₀ ht k
        _ ≤ m₀ * ((M + t + 1) * D) ^ t :=
            Nat.mul_le_mul_left m₀ (Nat.pow_le_pow_left hkt_le t)
        _ = m₀ * ((M + t + 1) ^ t * D ^ t) := by rw [Nat.mul_pow]
    have hcap_real : (jetCumulativeDim m₀ t k : ℝ) ≤ K_cap * (D : ℝ) ^ t := by
      have hcast : ((m₀ * ((M + t + 1) ^ t * D ^ t) : ℕ) : ℝ) = K_cap * (D : ℝ) ^ t := by
        dsimp [K_cap]
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hcap_nat
    have hK_le_cD : K_cap ≤ c * (D : ℝ) := by
      have hdiv := (div_lt_iff₀ hc).mp hD₁_gt
      have hD₁_le_D : (D₁ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge_D₁
      have hcD₁_le : c * (D₁ : ℝ) ≤ c * (D : ℝ) := mul_le_mul_of_nonneg_left hD₁_le_D hc.le
      linarith
    have hpow_step : (D : ℝ) ^ (t + 1) ≤ (D : ℝ) ^ d :=
      pow_le_pow_right₀ hD_real_ge_one (by omega)
    calc
      (jetCumulativeDim m₀ t k : ℝ) ≤ K_cap * (D : ℝ) ^ t := hcap_real
      _ ≤ (c * (D : ℝ)) * (D : ℝ) ^ t := mul_le_mul_of_nonneg_right hK_le_cD (by positivity)
      _ = c * (D : ℝ) ^ (t + 1) := by ring
      _ ≤ c * (D : ℝ) ^ d := mul_le_mul_of_nonneg_left hpow_step hc.le
      _ ≤ R D := hR D
  · have hk_sub : (k : ℝ) - 1 = (M : ℝ) * (D : ℝ) := by
      dsimp [k]
      push_cast
      ring
    have hexpr : β * (D : ℝ) - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) =
        (β - η * (M : ℝ)) * (D : ℝ) := by
      rw [hk_sub]
      dsimp [η]
      ring
    rw [hexpr]
    have hβ_sub := le_abs_self (β - γ)
    have hneg_δ := neg_abs_le δ
    have hmul_D : (β - η * (M : ℝ)) * (D : ℝ) < (γ - |δ| - 1) * (D : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have hD_bound : (|δ| + 1) * 1 ≤ (|δ| + 1) * (D : ℝ) :=
      mul_le_mul_of_nonneg_left hD_real_ge_one (by positivity)
    linarith

/-- Bracketing refinement of Bost's `d > t` superlinear divergence theorem: when `1 ≤ m₀` and
`1 ≤ t < d`, the unique maximal admissible jet horizon `k` satisfying BOTH
`(jetCumulativeDim m₀ t k : ℝ) ≤ R D` and `R D < (jetCumulativeDim m₀ t (k + 1) : ℝ)` forces the
Bost slope upper bound below `γ * D + δ` for all `D ≥ D₀`. -/
theorem bost_superlinear_bracketing_divergence {m₀ t d : ℕ} (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t)
    (htd : t < d) {R : ℕ → ℝ} {c α_pos : ℝ} (hc : 0 < c) (hα : 0 < α_pos)
    (hR : ∀ D : ℕ, c * (D : ℝ) ^ d ≤ R D) (β γ δ : ℝ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ k : ℕ, 1 ≤ k ∧
      (jetCumulativeDim m₀ t k : ℝ) ≤ R D ∧
      R D < (jetCumulativeDim m₀ t (k + 1) : ℝ) ∧
      β * (D : ℝ) - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) < γ * (D : ℝ) + δ := by
  obtain ⟨D₁, hD₁⟩ := bost_superlinear_divergence m₀ ht htd hc hα hR β γ δ
  refine ⟨D₁, fun D hD ↦ ?_⟩
  obtain ⟨k₀, hk₀_ge, hk₀_cap, hk₀_slope⟩ := hD₁ D hD
  have hm₀_le_cap : (m₀ : ℝ) ≤ (jetCumulativeDim m₀ t k₀ : ℝ) := by
    have hmono := jetCumulativeDim_mono m₀ t hk₀_ge
    rw [jetCumulativeDim_one] at hmono
    exact_mod_cast hmono
  obtain ⟨k, ⟨hk_ge, hk_le, hk_gt⟩, _⟩ :=
    exists_unique_bracketing_jet_horizon hm₀ ht (le_trans hm₀_le_cap hk₀_cap)
  have hk₀_le_k : k₀ ≤ k := by
    by_contra hlt
    have hmono : (jetCumulativeDim m₀ t (k + 1) : ℝ) ≤ (jetCumulativeDim m₀ t k₀ : ℝ) := by
      exact_mod_cast (jetCumulativeDim_strictMono hm₀ ht).monotone (by omega)
    linarith
  have hk₀_real_le : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₀_le_k
  have hpen_le :=
    mul_le_mul_of_nonneg_left (by linarith : (k₀ : ℝ) - 1 ≤ (k : ℝ) - 1)
      (by positivity : 0 ≤ α_pos * ((t : ℝ) / ((t : ℝ) + 1)))
  exact ⟨k, hk_ge, hk_le, hk_gt, by linarith⟩

/-- **Asymptotic Weighted Jet Slope Contradiction Principle**: for any sequence of graded jet
ranks `r D` and step slopes `μ_step D` at degree `D` whose total rank `R D = ∑ i < T D, r D i`
grows at least as `c * D ^ d` with `1 ≤ t < d` and whose graded slopes satisfy
`μ_step D i ≤ β * D - α_pos * i` (`α_pos > 0`), the normalized weighted slope eventually falls
strictly below any prescribed linear lower bound `γ * D + δ`. -/
theorem bost_asymptotic_slope_lt_linear (m₀ : ℕ) {t d : ℕ} (ht : 1 ≤ t) (htd : t < d)
    (T : ℕ → ℕ) (r μ_step : ℕ → ℕ → ℝ) {c α_pos : ℝ} (hc : 0 < c) (hα : 0 < α_pos)
    (hr : ∀ D i, 0 ≤ r D i) (hrg : ∀ D i, r D i ≤ (jetHomogeneousDim m₀ t i : ℝ))
    (hR : ∀ D : ℕ, c * (D : ℝ) ^ d ≤ ∑ i ∈ Finset.range (T D), r D i) (β γ δ : ℝ)
    (hμ : ∀ D : ℕ, ∀ i < T D, μ_step D i ≤ β * (D : ℝ) - α_pos * (i : ℝ)) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D ≥ D₀,
      (1 / ∑ i ∈ Finset.range (T D), r D i) *
          ∑ i ∈ Finset.range (T D), r D i * μ_step D i <
        γ * (D : ℝ) + δ := by
  obtain ⟨D₁, hD₁⟩ := bost_superlinear_divergence m₀ ht htd hc hα hR β γ δ
  refine ⟨max 1 D₁, le_max_left 1 D₁, fun D hD ↦ ?_⟩
  have hD_ge_one : 1 ≤ D := le_trans (le_max_left 1 D₁) hD
  obtain ⟨k, _, hk_cap, hk_lt⟩ := hD₁ D (le_trans (le_max_right 1 D₁) hD)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_ge_one
  have hRD_pos : 0 < ∑ i ∈ Finset.range (T D), r D i :=
    lt_of_lt_of_le (by positivity : 0 < c * (D : ℝ) ^ d) (hR D)
  exact lt_of_le_of_lt
    (bost_linear_jet_sum_le_of_lt (T D) m₀ ht k (hr D) (fun i _ ↦ hrg D i) (hμ D) hα.le
      hRD_pos hk_cap) hk_lt

/-- Real-power superlinear divergence underlying Bost's `d > t` exponent gap: when `1 ≤ t < d`,
`(D : ℝ) ^ ((d : ℝ) / (t : ℝ)) / (D : ℝ) → +∞` as `(D : ℕ) → ∞`. -/
theorem tendsto_rpow_exponent_ratio_atTop {t d : ℕ} (ht : 1 ≤ t) (htd : t < d) :
    Filter.Tendsto (fun D : ℕ ↦ (D : ℝ) ^ ((d : ℝ) / (t : ℝ)) / (D : ℝ))
      Filter.atTop Filter.atTop := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have htd_real : (t : ℝ) < (d : ℝ) := by exact_mod_cast htd
  have hgt_one : 1 < (d : ℝ) / (t : ℝ) := (one_lt_div ht_pos).mpr htd_real
  have hbase :
      Filter.Tendsto (fun D : ℕ ↦ (D : ℝ) ^ ((d : ℝ) / (t : ℝ) - 1))
        Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine hbase.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with D hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [Real.rpow_sub hD_pos, Real.rpow_one]

/-- **Equal-Dimension Linear Barrier (`d = t` Sharpness)**: when the ambient space has the exact
cumulative jet rank `R D = jetCumulativeDim m₀ t (D + 1)` (`1 ≤ m₀`, `1 ≤ t`, as for polynomials of
degree `≤ D` in `t` variables), every admissible horizon `k` with `jetCumulativeDim m₀ t k ≤ R D`
satisfies `k ≤ D + 1`, so Bost's upper bound never drops below
`(β - α_pos * (t / (t + 1))) * D`. -/
theorem bost_equal_dim_linear_barrier {m₀ t : ℕ} (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t)
    {β α_pos : ℝ} (hα : 0 ≤ α_pos) (D k : ℕ)
    (hk_cap : (jetCumulativeDim m₀ t k : ℝ) ≤ (jetCumulativeDim m₀ t (D + 1) : ℝ)) :
    (β - α_pos * ((t : ℝ) / ((t : ℝ) + 1))) * (D : ℝ) ≤
      β * (D : ℝ) - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) := by
  have hk_nat : jetCumulativeDim m₀ t k ≤ jetCumulativeDim m₀ t (D + 1) := by exact_mod_cast hk_cap
  have hk_le : k ≤ D + 1 := by
    by_contra hgt
    have hlt := jetCumulativeDim_strictMono hm₀ ht (by omega : D + 1 < k)
    omega
  have hcast : (k : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hk_le
  have hmul := mul_le_mul_of_nonneg_left (by linarith : (k : ℝ) - 1 ≤ (D : ℝ))
    (by positivity : 0 ≤ α_pos * ((t : ℝ) / ((t : ℝ) + 1)))
  linarith

/-! ### Exact Equality Attainment & Small-Parameter Sanity Witnesses -/

/-- **Exact Rearrangement Attainment**: when `T = k` and `r i = (jetHomogeneousDim m₀ t i : ℝ)` for
all `i < k` (`1 ≤ t`), the total rank is `R = (jetCumulativeDim m₀ t k : ℝ)` and the weighted jet
sum `∑ i ∈ Finset.range k, (i : ℝ) * r i` attains BOTH `k * R - m₀ * Nat.choose (k + t) (t + 1)`
and `((t : ℝ) / (t + 1 : ℝ)) * ((k : ℝ) - 1) * R` with exact equality. -/
theorem sum_range_mul_eq_bost_lower_of_eq_jetHomogeneousDim {r : ℕ → ℝ} (m₀ : ℕ) {t : ℕ}
    (ht : 1 ≤ t) (k : ℕ) (hr_eq : ∀ i < k, r i = (jetHomogeneousDim m₀ t i : ℝ)) :
    (∑ i ∈ Finset.range k, r i = (jetCumulativeDim m₀ t k : ℝ)) ∧
      (∑ i ∈ Finset.range k, (i : ℝ) * r i =
        (k : ℝ) * (∑ i ∈ Finset.range k, r i) -
          (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ)) ∧
      (∑ i ∈ Finset.range k, (i : ℝ) * r i =
        ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) * ∑ i ∈ Finset.range k, r i) := by
  have hR_eq : ∑ i ∈ Finset.range k, r i = (jetCumulativeDim m₀ t k : ℝ) := by
    unfold jetCumulativeDim
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i hi ↦ hr_eq i (Finset.mem_range.mp hi))
  have hW_eq : ∑ i ∈ Finset.range k, (i : ℝ) * r i = (jetWeightedSum m₀ t k : ℝ) := by
    unfold jetWeightedSum
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hr_eq i (Finset.mem_range.mp hi), Nat.cast_mul]
  have hcomp_real : (jetWeightedSum m₀ t k : ℝ) + (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) =
      (k : ℝ) * (jetCumulativeDim m₀ t k : ℝ) := by
    exact_mod_cast jetWeightedSum_add_choose_eq m₀ ht k
  have hfirst : ∑ i ∈ Finset.range k, (i : ℝ) * r i =
      (k : ℝ) * (∑ i ∈ Finset.range k, r i) - (m₀ : ℝ) * (Nat.choose (k + t) (t + 1) : ℝ) := by
    rw [hW_eq, hR_eq]
    linarith
  have hsecond : ∑ i ∈ Finset.range k, (i : ℝ) * r i =
      ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) * ∑ i ∈ Finset.range k, r i := by
    rw [hfirst, hR_eq, jet_deficit_eq_bost_lower m₀ ht k]
  exact ⟨hR_eq, hfirst, hsecond⟩

/-- **Exact Linear-Slope Attainment**: when `T = k` (`1 ≤ k`), `1 ≤ m₀`, `1 ≤ t`,
`r i = (jetHomogeneousDim m₀ t i : ℝ)` for `i < k`, and `μ_step i = β - α_pos * (i : ℝ)` for
`i < k`, Bost's normalized evaluation bound `bost_linear_jet_sum_le` holds with exact equality. -/
theorem bost_linear_jet_sum_eq_of_full_capacity {r μ_step : ℕ → ℝ} {m₀ t k : ℕ}
    (hm₀ : 1 ≤ m₀) (ht : 1 ≤ t) (hk : 1 ≤ k) (β α_pos : ℝ)
    (hr_eq : ∀ i < k, r i = (jetHomogeneousDim m₀ t i : ℝ))
    (hμ_eq : ∀ i < k, μ_step i = β - α_pos * (i : ℝ)) :
    (1 / ∑ i ∈ Finset.range k, r i) * ∑ i ∈ Finset.range k, r i * μ_step i =
      β - α_pos * ((t : ℝ) / ((t : ℝ) + 1)) * ((k : ℝ) - 1) := by
  obtain ⟨hR_eq, _, hW_eq⟩ := sum_range_mul_eq_bost_lower_of_eq_jetHomogeneousDim m₀ ht k hr_eq
  have hsum_step : ∑ i ∈ Finset.range k, r i * μ_step i =
      β * (∑ i ∈ Finset.range k, r i) - α_pos * ∑ i ∈ Finset.range k, (i : ℝ) * r i := by
    calc
      ∑ i ∈ Finset.range k, r i * μ_step i
        = ∑ i ∈ Finset.range k, (β * r i - α_pos * ((i : ℝ) * r i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hμ_eq i (Finset.mem_range.mp hi)]
          ring
      _ = β * (∑ i ∈ Finset.range k, r i) - α_pos * ∑ i ∈ Finset.range k, (i : ℝ) * r i := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hR_pos : 0 < ∑ i ∈ Finset.range k, r i := by
    rw [hR_eq]
    exact_mod_cast jetCumulativeDim_pos hm₀ t hk
  have hR_ne : ∑ i ∈ Finset.range k, r i ≠ 0 := ne_of_gt hR_pos
  rw [hsum_step, hW_eq]
  field_simp [hR_ne]

/-- **Small-Parameter Sanity Check `(m₀, t, k) = (1, 1, 4)`**: cumulative jet rank `R = 4`,
weighted order sum `∑ i < 4, i * r_i = 6`, binomial deficit `4 * 4 - Nat.choose 5 2 = 6`, and
absorbed Bost bound `(1 / 2) * 3 * 4 = 6`. -/
theorem jet_sanity_one_one_four :
    jetCumulativeDim 1 1 4 = 4 ∧ jetWeightedSum 1 1 4 = 6 ∧
      (∑ i ∈ Finset.range 4, (i : ℝ) * (jetHomogeneousDim 1 1 i : ℝ)) = 6 ∧
      (4 : ℝ) * (jetCumulativeDim 1 1 4 : ℝ) - (1 : ℝ) * (Nat.choose (4 + 1) (1 + 1) : ℝ) = 6 ∧
      ((1 : ℝ) / ((1 : ℝ) + 1)) * ((4 : ℝ) - 1) * (jetCumulativeDim 1 1 4 : ℝ) = 6 := by
  have hcap : jetCumulativeDim 1 1 4 = 4 := by simp
  have hw : jetWeightedSum 1 1 4 = 6 := by simp [jetWeightedSum, Finset.sum_range_succ]
  have hchoose : Nat.choose 5 2 = 10 := by decide
  refine ⟨hcap, hw, ?_, ?_, ?_⟩
  · have hcast : (∑ i ∈ Finset.range 4, (i : ℝ) * (jetHomogeneousDim 1 1 i : ℝ)) =
        (jetWeightedSum 1 1 4 : ℝ) := by
      unfold jetWeightedSum
      simp
    rw [hcast, hw]
    norm_num
  · rw [hcap]
    change (4 : ℝ) * (4 : ℕ) - (1 : ℝ) * (Nat.choose 5 2 : ℝ) = 6
    rw [hchoose]
    norm_num
  · rw [hcap]
    norm_num

/-- **Small-Parameter Sanity Check `(m₀, t, k) = (1, 2, 2)`**: cumulative jet rank `R = 3`,
weighted order sum `∑ i < 2, i * r_i = 2`, binomial deficit `2 * 3 - Nat.choose 4 3 = 2`, and
absorbed Bost bound `(2 / 3) * 1 * 3 = 2`. -/
theorem jet_sanity_one_two_two :
    jetCumulativeDim 1 2 2 = 3 ∧ jetWeightedSum 1 2 2 = 2 ∧
      (∑ i ∈ Finset.range 2, (i : ℝ) * (jetHomogeneousDim 1 2 i : ℝ)) = 2 ∧
      (2 : ℝ) * (jetCumulativeDim 1 2 2 : ℝ) - (1 : ℝ) * (Nat.choose (2 + 2) (2 + 1) : ℝ) = 2 ∧
      ((2 : ℝ) / ((2 : ℝ) + 1)) * ((2 : ℝ) - 1) * (jetCumulativeDim 1 2 2 : ℝ) = 2 := by
  have h1 : jetHomogeneousDim 1 2 1 = 2 := jetHomogeneousDim_two_vars 1 1
  have hcap : jetCumulativeDim 1 2 2 = 3 := by rw [jetCumulativeDim_succ, jetCumulativeDim_one, h1]
  have hw : jetWeightedSum 1 2 2 = 2 := by rw [jetWeightedSum_succ, jetWeightedSum_one, h1]
  have hchoose : Nat.choose 4 3 = 4 := by decide
  refine ⟨hcap, hw, ?_, ?_, ?_⟩
  · have hcast : (∑ i ∈ Finset.range 2, (i : ℝ) * (jetHomogeneousDim 1 2 i : ℝ)) =
        (jetWeightedSum 1 2 2 : ℝ) := by
      unfold jetWeightedSum
      simp
    rw [hcast, hw]
    norm_num
  · rw [hcap]
    change (2 : ℝ) * (3 : ℕ) - (1 : ℝ) * (Nat.choose 4 3 : ℝ) = 2
    rw [hchoose]
    norm_num
  · rw [hcap]
    norm_num

/-- **Truncation-Below-Horizon Clipping Witness (`T < k`)**: for `T = 1 < k = 3` and
`(m₀, t) = (1, 1)` with `r = fun i ↦ if i = 0 then 1 else 0` (`R = 1 < jetCumulativeDim 1 1 3`),
the clipped Abel sum equals `0` (matching `∑ i < 1, i * r i = 0`), whereas the unclipped binomial
deficit is `-3 < 0` and Bost's absorbed expression `(1 / 2) * (3 - 1) * 1 = 1` strictly exceeds
`0`, proving that `(jetCumulativeDim m₀ t k : ℝ) ≤ R` in `bost_jet_rearrangement_le` is needed. -/
theorem jet_clipping_witness_lt_horizon :
    let r : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
    (∑ i ∈ Finset.range 1, r i = 1) ∧ (∑ i ∈ Finset.range 1, (i : ℝ) * r i = 0) ∧
      (∑ j ∈ Finset.Icc 1 3,
          max 0 ((∑ i ∈ Finset.range 1, r i) -
            ∑ i ∈ Finset.range j, (jetHomogeneousDim 1 1 i : ℝ)) = 0) ∧
      ((3 : ℝ) * (∑ i ∈ Finset.range 1, r i) -
          (1 : ℝ) * (Nat.choose (3 + 1) (1 + 1) : ℝ) = -3) ∧
      (∑ i ∈ Finset.range 1, (i : ℝ) * r i <
        ((1 : ℝ) / ((1 : ℝ) + 1)) * ((3 : ℝ) - 1) * ∑ i ∈ Finset.range 1, r i) := by
  intro r
  have hsum : ∑ i ∈ Finset.range 1, r i = 1 := by simp [r]
  have hw : ∑ i ∈ Finset.range 1, (i : ℝ) * r i = 0 := by simp [r]
  have hchoose : Nat.choose 4 2 = 6 := by decide
  refine ⟨hsum, hw, ?_, ?_, ?_⟩
  · rw [hsum, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ]
    have hempty : Finset.Icc 1 0 = ∅ := by simp
    rw [hempty, Finset.sum_empty]
    simp
  · rw [hsum]
    change (3 : ℝ) * 1 - (1 : ℝ) * (Nat.choose 4 2 : ℝ) = -3
    rw [hchoose]
    norm_num
  · rw [hw, hsum]
    norm_num

end Arakelov.JetFiltrationSlope
