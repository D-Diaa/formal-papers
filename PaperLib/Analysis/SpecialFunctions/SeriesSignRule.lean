module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Power Series Sign Rule

This module formalizes the real power series sign rule of Yang, Qian, Chu, and Zhang (2018) and
Yang and Tian (2019) for real power series whose coefficient sequences undergo exactly one sign
change from nonpositive to nonnegative (NP-type) or from nonnegative to nonpositive (PN-type)
(with sign-definite sequences handled separately by `IsNonnegNonzeroSeq`/`IsNonposNonzeroSeq`).

Given a real sequence $a : \mathbb{N} \to \mathbb{R}$ of NP-type and a power series
$S(t) = \sum_{n=0}^{\infty} a_n t^n$ converging on $(0, r)$ with $r > 0$, $H(t) = t^{-m} S(t)$
is continuous and strictly increasing on $(0, r)$ and negative near $0^+$. Thus either
$S(t) \le 0$ near $r^-$ (so $S < 0$ on $(0, r)$), or $S(t_2) > 0$ for some $t_2 \in (0, r)$ (so
$S$ has a unique zero $t_0 \in (0, r)$, with $S < 0$ on $(0, t_0)$ and $S > 0$ on $(t_0, r)$).
Dual PN-type rules, $t \to r^-$ limit criteria, polynomial sign rules, and witnesses follow.

## Main declarations

* `Real.IsNonnegNonzeroSeq`, `Real.IsNonposNonzeroSeq`, `Real.IsNPTypeSeq`, `Real.IsPNTypeSeq`
  with `_def` and `_iff` characterizations, negation bridges, and tail decompositions.
* `Real.continuousOn_powerSeries`, `Real.strictMonoOn_inv_pow_mul_of_npType`,
  `Real.exists_neg_of_npTypePowerSeries`, `Real.npTypePowerSeries_neg_of_lt`,
  `Real.npTypePowerSeries_pos_of_gt`, `Real.pnTypePowerSeries_pos_of_lt`,
  `Real.pnTypePowerSeries_neg_of_gt`: continuity, monotonicity, small-$t$ sign, sign propagation.
* `Real.npTypePowerSeries_sign_rule`, `Real.pnTypePowerSeries_sign_rule`, and corollaries
  (`*_neg_of_nonpos`, `*_neg_of_tendsto_nhds`, `*_neg_of_tendsto_atBot`, `*_pos_of_nonneg`,
  `*_pos_of_tendsto_nhds`, `*_pos_of_tendsto_atTop`, `*_existsUnique_zero_of_tendsto_*`).
* `Real.hasSum_polynomial_eval`, `Real.npTypePolynomial_sign_rule_Ioo`,
  `Real.npTypePolynomial_sign_rule`, `Real.pnTypePolynomial_sign_rule_Ioo`,
  `Real.pnTypePolynomial_sign_rule`, plus quadratic and exponential witnesses.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Sign-definite and single-sign-change coefficient sequences -/

/-- A real sequence is nonnegative and nonzero if every term is nonnegative and at least one
term is strictly positive. -/
@[expose] def IsNonnegNonzeroSeq (a : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ a n) ∧ ∃ k : ℕ, 0 < a k

/-- Definitional unfolding of `Real.IsNonnegNonzeroSeq`. -/
theorem isNonnegNonzeroSeq_def (a : ℕ → ℝ) :
    IsNonnegNonzeroSeq a = ((∀ n : ℕ, 0 ≤ a n) ∧ ∃ k : ℕ, 0 < a k) := rfl

/-- Characterization of `Real.IsNonnegNonzeroSeq`. -/
theorem isNonnegNonzeroSeq_iff (a : ℕ → ℝ) :
    IsNonnegNonzeroSeq a ↔ (∀ n : ℕ, 0 ≤ a n) ∧ ∃ k : ℕ, 0 < a k := Iff.rfl

/-- A real sequence is nonpositive and nonzero if every term is nonpositive and at least one
term is strictly negative. -/
@[expose] def IsNonposNonzeroSeq (a : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, a n ≤ 0) ∧ ∃ k : ℕ, a k < 0

/-- Definitional unfolding of `Real.IsNonposNonzeroSeq`. -/
theorem isNonposNonzeroSeq_def (a : ℕ → ℝ) :
    IsNonposNonzeroSeq a = ((∀ n : ℕ, a n ≤ 0) ∧ ∃ k : ℕ, a k < 0) := rfl

/-- Characterization of `Real.IsNonposNonzeroSeq`. -/
theorem isNonposNonzeroSeq_iff (a : ℕ → ℝ) :
    IsNonposNonzeroSeq a ↔ (∀ n : ℕ, a n ≤ 0) ∧ ∃ k : ℕ, a k < 0 := Iff.rfl

/-- A real sequence `a` is of NP-type if there exists `m : ℕ` such that `a n ≤ 0` for all
`n ≤ m` (with `a k₁ < 0` for some `k₁ ≤ m`) and `0 ≤ a n` for all `n > m` (with `0 < a k₂` for
some `k₂ > m`). -/
@[expose] def IsNPTypeSeq (a : ℕ → ℝ) : Prop :=
  ∃ m : ℕ, (∀ n ≤ m, a n ≤ 0) ∧ (∃ k₁ ≤ m, a k₁ < 0) ∧
    (∀ n : ℕ, m < n → 0 ≤ a n) ∧ (∃ k₂ : ℕ, m < k₂ ∧ 0 < a k₂)

/-- Definitional unfolding of `Real.IsNPTypeSeq`. -/
theorem isNPTypeSeq_def (a : ℕ → ℝ) :
    IsNPTypeSeq a = ∃ m : ℕ, (∀ n ≤ m, a n ≤ 0) ∧ (∃ k₁ ≤ m, a k₁ < 0) ∧
      (∀ n : ℕ, m < n → 0 ≤ a n) ∧ (∃ k₂ : ℕ, m < k₂ ∧ 0 < a k₂) := rfl

/-- Characterization of `Real.IsNPTypeSeq`. -/
theorem isNPTypeSeq_iff (a : ℕ → ℝ) :
    IsNPTypeSeq a ↔ ∃ m : ℕ, (∀ n ≤ m, a n ≤ 0) ∧ (∃ k₁ ≤ m, a k₁ < 0) ∧
      (∀ n : ℕ, m < n → 0 ≤ a n) ∧ (∃ k₂ : ℕ, m < k₂ ∧ 0 < a k₂) := Iff.rfl

/-- A real sequence `a` is of PN-type if `-a` is of NP-type. -/
@[expose] def IsPNTypeSeq (a : ℕ → ℝ) : Prop :=
  IsNPTypeSeq (fun n ↦ -a n)

/-- Definitional unfolding of `Real.IsPNTypeSeq`. -/
theorem isPNTypeSeq_def (a : ℕ → ℝ) :
    IsPNTypeSeq a = IsNPTypeSeq (fun n ↦ -a n) := rfl

/-- Characterization of `Real.IsPNTypeSeq` in terms of nonnegativity up to a threshold `m` and
nonpositivity beyond `m`. -/
theorem isPNTypeSeq_iff (a : ℕ → ℝ) :
    IsPNTypeSeq a ↔ ∃ m : ℕ, (∀ n ≤ m, 0 ≤ a n) ∧ (∃ k₁ ≤ m, 0 < a k₁) ∧
      (∀ n : ℕ, m < n → a n ≤ 0) ∧ (∃ k₂ : ℕ, m < k₂ ∧ a k₂ < 0) := by
  simp [isPNTypeSeq_def, isNPTypeSeq_iff]

/-- Equivalence between `IsNonposNonzeroSeq a` and `IsNonnegNonzeroSeq (-a)`. -/
theorem isNonposNonzeroSeq_iff_neg (a : ℕ → ℝ) :
    IsNonposNonzeroSeq a ↔ IsNonnegNonzeroSeq (fun n ↦ -a n) := by
  simp [isNonposNonzeroSeq_iff, isNonnegNonzeroSeq_iff]

/-- Equivalence between `IsNonnegNonzeroSeq a` and `IsNonposNonzeroSeq (-a)`. -/
theorem isNonnegNonzeroSeq_iff_neg (a : ℕ → ℝ) :
    IsNonnegNonzeroSeq a ↔ IsNonposNonzeroSeq (fun n ↦ -a n) := by
  simp [isNonnegNonzeroSeq_iff, isNonposNonzeroSeq_iff]

/-- Equivalence between `IsPNTypeSeq a` and `IsNPTypeSeq (-a)`. -/
theorem isPNTypeSeq_iff_neg (a : ℕ → ℝ) :
    IsPNTypeSeq a ↔ IsNPTypeSeq (fun n ↦ -a n) := Iff.rfl

/-- Equivalence between `IsNPTypeSeq a` and `IsPNTypeSeq (-a)`. -/
theorem isNPTypeSeq_iff_neg (a : ℕ → ℝ) :
    IsNPTypeSeq a ↔ IsPNTypeSeq (fun n ↦ -a n) := by
  simp [isPNTypeSeq_def]

/-- Decomposition of an NP-type sequence into a nonpositive prefix and a nonnegative nonzero
shifted tail. -/
theorem isNPTypeSeq_iff_exists_tail (a : ℕ → ℝ) :
    IsNPTypeSeq a ↔ ∃ m : ℕ, (∀ n ≤ m, a n ≤ 0) ∧ (∃ k₁ ≤ m, a k₁ < 0) ∧
      IsNonnegNonzeroSeq (fun j : ℕ ↦ a (m + 1 + j)) := by
  rw [isNPTypeSeq_iff]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [isNonnegNonzeroSeq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hge, k₂, hk₂, hpos⟩
    refine ⟨fun j ↦ hge _ (by omega), k₂ - (m + 1), ?_⟩
    simpa [show m + 1 + (k₂ - (m + 1)) = k₂ by omega] using hpos
  · rintro ⟨hge, j, hj⟩
    refine ⟨fun n hn ↦ ?_, m + 1 + j, by omega, hj⟩
    simpa [show m + 1 + (n - (m + 1)) = n by omega] using hge (n - (m + 1))

/-- Decomposition of a PN-type sequence into a nonnegative prefix and a nonpositive nonzero
shifted tail. -/
theorem isPNTypeSeq_iff_exists_tail (a : ℕ → ℝ) :
    IsPNTypeSeq a ↔ ∃ m : ℕ, (∀ n ≤ m, 0 ≤ a n) ∧ (∃ k₁ ≤ m, 0 < a k₁) ∧
      IsNonposNonzeroSeq (fun j : ℕ ↦ a (m + 1 + j)) := by
  rw [isPNTypeSeq_iff_neg, isNPTypeSeq_iff_exists_tail]
  simp [isNonposNonzeroSeq_iff_neg]

/-! ### Continuity, rescaled strict monotonicity, and small-argument negativity -/

/-- Any real power series converging pointwise on `(0, r)` is continuous on `(0, r)`. -/
theorem continuousOn_powerSeries {a : ℕ → ℝ} {r : ℝ} {S : ℝ → ℝ}
    (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t)) :
    ContinuousOn S (Set.Ioo 0 r) := by
  rw [isOpen_Ioo.continuousOn_iff]
  intro t₀ ht₀
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (t₀ + r) / 2 := ⟨_, rfl⟩
  have hR_mem : R ∈ Set.Ioo 0 r := ⟨by linarith [ht₀.1, ht₀.2], by linarith [ht₀.1, ht₀.2]⟩
  have hR_pos : 0 < R := hR_mem.1
  have hsum_R := (hS R hR_mem).summable
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_R.tendsto_atTop_zero 1 zero_lt_one
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + ∑ k ∈ Finset.range N, ‖a k * R ^ k‖ := ⟨_, rfl⟩
  have hbound : ∀ n : ℕ, ‖a n * R ^ n‖ ≤ C := by
    intro n
    by_cases hn : n < N
    · have hle := Finset.single_le_sum (f := fun k ↦ ‖a k * R ^ k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
      linarith
    · have hlt : ‖a n * R ^ n‖ < 1 := by
        simpa [Real.dist_eq] using hN n (Nat.le_of_not_lt hn)
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖a k * R ^ k‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = (t₀ + R) / 2 := ⟨_, rfl⟩
  have ht₀_mem_R₁ : t₀ ∈ Set.Ioo 0 R₁ := ⟨ht₀.1, by linarith [ht₀.1, ht₀.2]⟩
  have hq_nonneg : 0 ≤ R₁ / R :=
    div_nonneg (le_trans ht₀.1.le (by linarith [ht₀.1, ht₀.2])) hR_pos.le
  have hq_lt_one : R₁ / R < 1 := (div_lt_one hR_pos).mpr (by linarith [ht₀.1, ht₀.2])
  have hcont_tsum : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, a n * t ^ n) (Set.Ioo 0 R₁) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop)
      ((summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left C) fun n t ht ↦ ?_
    have hpow_le : |t| ^ n ≤ R₁ ^ n := by
      rw [abs_of_pos ht.1]
      exact pow_le_pow_left₀ ht.1.le ht.2.le n
    calc
      ‖a n * t ^ n‖ = |a n| * |t| ^ n := by rw [Real.norm_eq_abs, abs_mul, abs_pow]
      _ ≤ |a n| * R₁ ^ n := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      _ = |a n * R ^ n| * (R₁ / R) ^ n := by
        rw [abs_mul, abs_pow, abs_of_pos hR_pos, div_pow]; field_simp [hR_pos.ne']
      _ ≤ C * (R₁ / R) ^ n :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hbound n)
          (pow_nonneg hq_nonneg n)
  refine ((isOpen_Ioo.continuousOn_iff.mp hcont_tsum) ht₀_mem_R₁).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
  exact (hS t ht).tsum_eq.symm

private lemma inv_pow_mul_eq_sum_add_tail {a : ℕ → ℝ} {r : ℝ} {S : ℝ → ℝ}
    (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo 0 r) :
    (t ^ m)⁻¹ * S t =
      (∑ n ∈ Finset.range (m + 1), a n * (t ^ (m - n))⁻¹) +
        t * ∑' j : ℕ, a (m + 1 + j) * t ^ j := by
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hsplit : S t =
      (∑ n ∈ Finset.range (m + 1), a n * t ^ n) +
        ∑' j : ℕ, a (m + 1 + j) * t ^ (m + 1 + j) := by
    rw [← (hS t ht).tsum_eq]
    exact ((hS t ht).summable.sum_add_tsum_nat_add (m + 1)).symm.trans
      (congrArg _ (tsum_congr fun j ↦ by rw [add_comm j (m + 1)]))
  have htail : (∑' j : ℕ, a (m + 1 + j) * t ^ (m + 1 + j)) =
      t ^ (m + 1) * ∑' j : ℕ, a (m + 1 + j) * t ^ j := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [pow_add]; ring
  rw [hsplit, htail, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hm_eq : m = (m - n) + n := (Nat.sub_add_cancel (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hn))).symm
    conv_lhs => rw [hm_eq, pow_add]
    field_simp [ht_ne]
  · rw [pow_succ]; field_simp [ht_ne]

private lemma summable_tail_of_mem_Ioo {a : ℕ → ℝ} {r : ℝ} {S : ℝ → ℝ}
    (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo 0 r) :
    Summable (fun j : ℕ ↦ a (m + 1 + j) * t ^ j) := by
  have h1 : Summable (fun j : ℕ ↦ a (j + (m + 1)) * t ^ (j + (m + 1))) :=
    (summable_nat_add_iff (m + 1)).mpr (hS t ht).summable
  refine (h1.mul_left (t ^ (m + 1))⁻¹).congr fun j ↦ ?_
  rw [add_comm j (m + 1), pow_add]; field_simp [ht.1.ne']; ring

/-- If `a` is an NP-type sequence with threshold `m` and `S(t) = ∑' n, a n * t ^ n` converges
on `(0, r)`, then the rescaled function `t ↦ (t ^ m)⁻¹ * S t` is strictly increasing on `(0, r)`.
-/
theorem strictMonoOn_inv_pow_mul_of_npType {a : ℕ → ℝ} {m : ℕ}
    (hm_le : ∀ n ≤ m, a n ≤ 0) (hm_gt : ∀ n : ℕ, m < n → 0 ≤ a n)
    (hk₂ : ∃ k₂ : ℕ, m < k₂ ∧ 0 < a k₂) {r : ℝ} {S : ℝ → ℝ}
    (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t)) :
    StrictMonoOn (fun t : ℝ ↦ (t ^ m)⁻¹ * S t) (Set.Ioo 0 r) := by
  intro x hx y hy hxy
  dsimp only
  rw [inv_pow_mul_eq_sum_add_tail hS m hx, inv_pow_mul_eq_sum_add_tail hS m hy]
  have hF_le : (∑ n ∈ Finset.range (m + 1), a n * (x ^ (m - n))⁻¹) ≤
      ∑ n ∈ Finset.range (m + 1), a n * (y ^ (m - n))⁻¹ :=
    Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonpos_left
      (inv_anti₀ (pow_pos hx.1 (m - n)) (pow_le_pow_left₀ hx.1.le hxy.le (m - n)))
      (hm_le n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  have hsum_x := summable_tail_of_mem_Ioo hS m hx
  have hsum_y := summable_tail_of_mem_Ioo hS m hy
  have hTx_le_Ty := hsum_x.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx.1.le hxy.le j) (hm_gt _ (by omega))) hsum_y
  obtain ⟨k₂, hk₂_gt, hk₂_pos⟩ := hk₂
  let j₂ : ℕ := k₂ - (m + 1)
  have hk₂_eq : m + 1 + j₂ = k₂ := by omega
  have hTx_pos : 0 < ∑' j : ℕ, a (m + 1 + j) * x ^ j :=
    lt_of_lt_of_le (by rw [hk₂_eq]; exact mul_pos hk₂_pos (pow_pos hx.1 j₂))
      (hsum_x.le_tsum j₂ fun j _ ↦ mul_nonneg (hm_gt _ (by omega)) (pow_nonneg hx.1.le j))
  exact add_lt_add_of_le_of_lt hF_le (lt_of_lt_of_le (mul_lt_mul_of_pos_right hxy hTx_pos)
    (mul_le_mul_of_nonneg_left hTx_le_Ty hy.1.le))

/-- Every NP-type power series on `(0, r)` (`r > 0`) attains a strictly negative value at some
point `t₁ ∈ (0, r)`. -/
theorem exists_neg_of_npTypePowerSeries {a : ℕ → ℝ} (ha : IsNPTypeSeq a) {r : ℝ} (hr : 0 < r)
    {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t)) :
    ∃ t₁ ∈ Set.Ioo 0 r, S t₁ < 0 := by
  obtain ⟨m, hm_le, ⟨k₁, hk₁_le, hk₁_neg⟩, hm_gt, _⟩ := ha
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = r / 2 := ⟨_, rfl⟩
  have hR_pos : 0 < R := by linarith
  have hR_lt : R < r := by linarith
  have hR_mem : R ∈ Set.Ioo 0 r := ⟨hR_pos, hR_lt⟩
  obtain ⟨TR, hTR⟩ : ∃ TR : ℝ, TR = ∑' j : ℕ, a (m + 1 + j) * R ^ j := ⟨_, rfl⟩
  have hTR_nn : 0 ≤ TR :=
    hTR ▸ tsum_nonneg fun j ↦ mul_nonneg (hm_gt _ (by omega)) (pow_nonneg hR_pos.le j)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -(a k₁ * (R ^ (m - k₁))⁻¹) := ⟨_, rfl⟩
  have hc_pos : 0 < c :=
    hc ▸ neg_pos.mpr (mul_neg_of_neg_of_pos hk₁_neg (inv_pos.mpr (pow_pos hR_pos _)))
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, t₁ = min (R / 2) (c / (2 * (TR + 1))) := ⟨_, rfl⟩
  have ht₁_pos : 0 < t₁ :=
    ht₁ ▸ lt_min (half_pos hR_pos) (div_pos hc_pos (mul_pos zero_lt_two (by linarith)))
  have ht₁_lt_R : t₁ < R := lt_of_le_of_lt (ht₁ ▸ min_le_left _ _) (half_lt_self hR_pos)
  have ht₁_mem : t₁ ∈ Set.Ioo 0 r := ⟨ht₁_pos, lt_trans ht₁_lt_R hR_lt⟩
  have hF_le : (∑ n ∈ Finset.range (m + 1), a n * (t₁ ^ (m - n))⁻¹) ≤ -c := by
    have hsingle : (∑ n ∈ Finset.range (m + 1), a n * (t₁ ^ (m - n))⁻¹) ≤
        a k₁ * (t₁ ^ (m - k₁))⁻¹ := by
      have hle := Finset.single_le_sum (f := fun n ↦ -(a n * (t₁ ^ (m - n))⁻¹))
        (fun n hn ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (hm_le n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
          (inv_nonneg.mpr (pow_nonneg ht₁_pos.le _))))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁_le))
      rw [Finset.sum_neg_distrib] at hle
      linarith
    have hinv_le : (R ^ (m - k₁))⁻¹ ≤ (t₁ ^ (m - k₁))⁻¹ :=
      inv_anti₀ (pow_pos ht₁_pos _) (pow_le_pow_left₀ ht₁_pos.le ht₁_lt_R.le (m - k₁))
    linarith [mul_le_mul_of_nonpos_left hinv_le hk₁_neg.le]
  have hTt₁_le : (∑' j : ℕ, a (m + 1 + j) * t₁ ^ j) ≤ TR :=
    hTR ▸ (summable_tail_of_mem_Ioo hS m ht₁_mem).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₁_pos.le ht₁_lt_R.le j)
        (hm_gt _ (by omega)))
      (summable_tail_of_mem_Ioo hS m hR_mem)
  have htail_lt : t₁ * (∑' j : ℕ, a (m + 1 + j) * t₁ ^ j) < c := by
    have h1 := mul_le_mul_of_nonneg_left hTt₁_le ht₁_pos.le
    have h2 := mul_le_mul_of_nonneg_right (ht₁ ▸ min_le_right (R / 2) (c / (2 * (TR + 1)))) hTR_nn
    have h3 : (c / (2 * (TR + 1))) * TR < c := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos zero_lt_two (by linarith))]
      nlinarith
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  have hH_neg : (t₁ ^ m)⁻¹ * S t₁ < 0 := by
    rw [inv_pow_mul_eq_sum_add_tail hS m ht₁_mem]; linarith
  refine ⟨t₁, ht₁_mem, ?_⟩
  rw [show S t₁ = t₁ ^ m * ((t₁ ^ m)⁻¹ * S t₁) by field_simp [ht₁_pos.ne']]
  exact mul_neg_of_pos_of_neg (pow_pos ht₁_pos m) hH_neg

/-! ### Pointwise sign propagation -/

/-- For an NP-type power series on `(0, r)`, if `S t₀ ≤ 0` at `t₀ ∈ (0, r)`, then `S t < 0` for
all `t ∈ (0, t₀)`. -/
theorem npTypePowerSeries_neg_of_lt {a : ℕ → ℝ} (ha : IsNPTypeSeq a) {r : ℝ}
    {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 r) (hSt₀ : S t₀ ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 t₀) : S t < 0 := by
  obtain ⟨m, hm_le, _, hm_gt, hk₂⟩ := ha
  have hH_neg : (t ^ m)⁻¹ * S t < 0 := lt_of_lt_of_le
    (strictMonoOn_inv_pow_mul_of_npType hm_le hm_gt hk₂ hS ⟨ht.1, lt_trans ht.2 ht₀.2⟩ ht₀ ht.2)
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pow_nonneg ht₀.1.le m)) hSt₀)
  rw [show S t = t ^ m * ((t ^ m)⁻¹ * S t) by field_simp [ht.1.ne']]
  exact mul_neg_of_pos_of_neg (pow_pos ht.1 m) hH_neg

/-- For an NP-type power series on `(0, r)`, if `0 ≤ S t₀` at `t₀ ∈ (0, r)`, then `0 < S t` for
all `t ∈ (t₀, r)`. -/
theorem npTypePowerSeries_pos_of_gt {a : ℕ → ℝ} (ha : IsNPTypeSeq a) {r : ℝ}
    {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 r) (hSt₀ : 0 ≤ S t₀)
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ r) : 0 < S t := by
  obtain ⟨m, hm_le, _, hm_gt, hk₂⟩ := ha
  have ht_mem : t ∈ Set.Ioo 0 r := ⟨lt_trans ht₀.1 ht.1, ht.2⟩
  have hH_pos : 0 < (t ^ m)⁻¹ * S t := lt_of_le_of_lt
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg ht₀.1.le m)) hSt₀)
    (strictMonoOn_inv_pow_mul_of_npType hm_le hm_gt hk₂ hS ht₀ ht_mem ht.1)
  rw [show S t = t ^ m * ((t ^ m)⁻¹ * S t) by field_simp [ht_mem.1.ne']]
  exact mul_pos (pow_pos ht_mem.1 m) hH_pos

/-- For a PN-type power series on `(0, r)`, if `0 ≤ S t₀` at `t₀ ∈ (0, r)`, then `0 < S t` for
all `t ∈ (0, t₀)`. -/
theorem pnTypePowerSeries_pos_of_lt {a : ℕ → ℝ} (ha : IsPNTypeSeq a) {r : ℝ}
    {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 r) (hSt₀ : 0 ≤ S t₀)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 t₀) : 0 < S t := by
  have hS_neg : ∀ x ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ (-a n) * x ^ n) (-S x) :=
    fun x hx ↦ by simpa [neg_mul] using (hS x hx).neg
  exact neg_lt_zero.mp (npTypePowerSeries_neg_of_lt ((isPNTypeSeq_iff_neg a).mp ha)
    hS_neg ht₀ (neg_nonpos.mpr hSt₀) ht)

/-- For a PN-type power series on `(0, r)`, if `S t₀ ≤ 0` at `t₀ ∈ (0, r)`, then `S t < 0` for
all `t ∈ (t₀, r)`. -/
theorem pnTypePowerSeries_neg_of_gt {a : ℕ → ℝ} (ha : IsPNTypeSeq a) {r : ℝ}
    {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 r) (hSt₀ : S t₀ ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ r) : S t < 0 := by
  have hS_neg : ∀ x ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ (-a n) * x ^ n) (-S x) :=
    fun x hx ↦ by simpa [neg_mul] using (hS x hx).neg
  exact neg_pos.mp (npTypePowerSeries_pos_of_gt ((isPNTypeSeq_iff_neg a).mp ha)
    hS_neg ht₀ (neg_nonneg.mpr hSt₀) ht)

/-! ### Main power series sign rules (NP-type and PN-type) -/

/-- **Power Series Sign Rule (NP-type)**: Let `a : ℕ → ℝ` be an NP-type sequence, let `r > 0`, and
let `S(t) = ∑' n, a n * t ^ n` converge on `(0, r)`.
1. If `S(t) ≤ 0` eventually as `t → r⁻`, then `S(t) < 0` for all `t ∈ (0, r)`.
2. If `S(t₂) > 0` for some `t₂ ∈ (0, r)`, then there exists a unique `t₀ ∈ (0, r)` such that
   `S(t₀) = 0`, `S(t) < 0` for all `t ∈ (0, t₀)`, and `S(t) > 0` for all `t ∈ (t₀, r)`. -/
theorem npTypePowerSeries_sign_rule {a : ℕ → ℝ} (ha : IsNPTypeSeq a) {r : ℝ} (hr : 0 < r)
    {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t)) :
    ((∀ᶠ t in 𝓝[<] r, S t ≤ 0) → ∀ t ∈ Set.Ioo 0 r, S t < 0) ∧
      ((∃ t₂ ∈ Set.Ioo 0 r, 0 < S t₂) →
        ∃! t₀ ∈ Set.Ioo 0 r, S t₀ = 0 ∧
          (∀ t ∈ Set.Ioo 0 t₀, S t < 0) ∧ (∀ t ∈ Set.Ioo t₀ r, 0 < S t)) := by
  refine ⟨?_, ?_⟩
  · intro h_ev t ht
    obtain ⟨t', ht'_Ioo, hSt'⟩ := (Filter.eventually_and.mpr ⟨Ioo_mem_nhdsLT ht.2, h_ev⟩).exists
    exact npTypePowerSeries_neg_of_lt ha hS ⟨lt_trans ht.1 ht'_Ioo.1, ht'_Ioo.2⟩
      hSt' ⟨ht.1, ht'_Ioo.1⟩
  · rintro ⟨t₂, ht₂, hSt₂⟩
    obtain ⟨t₁, ht₁, hSt₁⟩ := exists_neg_of_npTypePowerSeries ha hr hS
    have ht₁_lt_t₂ : t₁ < t₂ := by
      by_contra hnot
      rcases eq_or_lt_of_le (le_of_not_gt hnot) with rfl | ht₂_lt_t₁
      · linarith
      · exact absurd (npTypePowerSeries_neg_of_lt ha hS ht₁ hSt₁.le ⟨ht₂.1, ht₂_lt_t₁⟩)
          (not_lt.mpr hSt₂.le)
    have hcont : ContinuousOn S (Set.Icc t₁ t₂) :=
      (continuousOn_powerSeries hS).mono fun x hx ↦
        ⟨lt_of_lt_of_le ht₁.1 hx.1, lt_of_le_of_lt hx.2 ht₂.2⟩
    obtain ⟨t₀, ht₀_Ioo, hSt₀⟩ := intermediate_value_Ioo ht₁_lt_t₂.le hcont ⟨hSt₁, hSt₂⟩
    have ht₀_mem : t₀ ∈ Set.Ioo 0 r := ⟨lt_trans ht₁.1 ht₀_Ioo.1, lt_trans ht₀_Ioo.2 ht₂.2⟩
    have hneg_left : ∀ t ∈ Set.Ioo 0 t₀, S t < 0 :=
      fun t ht ↦ npTypePowerSeries_neg_of_lt ha hS ht₀_mem hSt₀.le ht
    have hpos_right : ∀ t ∈ Set.Ioo t₀ r, 0 < S t :=
      fun t ht ↦ npTypePowerSeries_pos_of_gt ha hS ht₀_mem hSt₀.symm.le ht
    refine ⟨t₀, ⟨ht₀_mem, hSt₀, hneg_left, hpos_right⟩, ?_⟩
    rintro t₀' ⟨ht₀'_mem, hSt₀', _, _⟩
    rcases lt_trichotomy t₀' t₀ with hlt | rfl | hgt
    · linarith [hneg_left t₀' ⟨ht₀'_mem.1, hlt⟩]
    · rfl
    · linarith [hpos_right t₀' ⟨hgt, ht₀'_mem.2⟩]

/-- If an NP-type power series satisfies `S(t) ≤ 0` for all `t ∈ (0, r)`, then `S(t) < 0` for
all `t ∈ (0, r)`. -/
theorem npTypePowerSeries_neg_of_nonpos {a : ℕ → ℝ} (ha : IsNPTypeSeq a) {r : ℝ} (hr : 0 < r)
    {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    (hnonpos : ∀ t ∈ Set.Ioo 0 r, S t ≤ 0) :
    ∀ t ∈ Set.Ioo 0 r, S t < 0 :=
  (npTypePowerSeries_sign_rule ha hr hS).1
    (by filter_upwards [Ioo_mem_nhdsLT hr] with t ht; exact hnonpos t ht)

/-- If an NP-type power series satisfies `Tendsto S (𝓝[<] r) (𝓝 L)` with `L ≤ 0`, then
`S(t) < 0` for all `t ∈ (0, r)`. -/
theorem npTypePowerSeries_neg_of_tendsto_nhds {a : ℕ → ℝ} (ha : IsNPTypeSeq a) {r : ℝ}
    (hr : 0 < r) {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    {L : ℝ} (hlim : Tendsto S (𝓝[<] r) (𝓝 L)) (hL : L ≤ 0) :
    ∀ t ∈ Set.Ioo 0 r, S t < 0 := by
  obtain ⟨m, hm_le, _, hm_gt, hk₂⟩ := ha
  have hmono := strictMonoOn_inv_pow_mul_of_npType hm_le hm_gt hk₂ hS
  have hlim_H : Tendsto (fun t : ℝ ↦ (t ^ m)⁻¹ * S t) (𝓝[<] r) (𝓝 ((r ^ m)⁻¹ * L)) :=
    ((ContinuousAt.inv₀ (continuousAt_pow r m) (pow_ne_zero m hr.ne')).tendsto.mono_left
      nhdsWithin_le_nhds).mul hlim
  intro t ht
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, t₁ = (t + r) / 2 := ⟨_, rfl⟩
  have ht₁_gt : t < t₁ := by linarith [ht.2]
  have ht₁_lt : t₁ < r := by linarith [ht.2]
  have ht₁_mem : t₁ ∈ Set.Ioo 0 r := ⟨lt_trans ht.1 ht₁_gt, ht₁_lt⟩
  have hle_lim : (t₁ ^ m)⁻¹ * S t₁ ≤ (r ^ m)⁻¹ * L := by
    refine ge_of_tendsto hlim_H ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁_lt] with x hx
    exact (hmono ht₁_mem ⟨lt_trans ht₁_mem.1 hx.1, hx.2⟩ hx.1).le
  have hH_neg : (t ^ m)⁻¹ * S t < 0 := lt_of_lt_of_le (hmono ht ht₁_mem ht₁_gt)
    (le_trans hle_lim (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pow_nonneg hr.le m)) hL))
  rw [show S t = t ^ m * ((t ^ m)⁻¹ * S t) by field_simp [ht.1.ne']]
  exact mul_neg_of_pos_of_neg (pow_pos ht.1 m) hH_neg

/-- If an NP-type power series satisfies `Tendsto S (𝓝[<] r) atBot`, then `S(t) < 0` for all
`t ∈ (0, r)`. -/
theorem npTypePowerSeries_neg_of_tendsto_atBot {a : ℕ → ℝ} (ha : IsNPTypeSeq a) {r : ℝ}
    (hr : 0 < r) {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    (hlim : Tendsto S (𝓝[<] r) atBot) :
    ∀ t ∈ Set.Ioo 0 r, S t < 0 :=
  (npTypePowerSeries_sign_rule ha hr hS).1 (tendsto_atBot.mp hlim 0)

/-- If an NP-type power series satisfies `Tendsto S (𝓝[<] r) (𝓝 L)` with `0 < L`, then `S` has
a unique zero `t₀ ∈ (0, r)`, with `S < 0` on `(0, t₀)` and `S > 0` on `(t₀, r)`. -/
theorem npTypePowerSeries_existsUnique_zero_of_tendsto_nhds {a : ℕ → ℝ} (ha : IsNPTypeSeq a)
    {r : ℝ} (hr : 0 < r) {S : ℝ → ℝ}
    (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    {L : ℝ} (hlim : Tendsto S (𝓝[<] r) (𝓝 L)) (hL : 0 < L) :
    ∃! t₀ ∈ Set.Ioo 0 r, S t₀ = 0 ∧
      (∀ t ∈ Set.Ioo 0 t₀, S t < 0) ∧ (∀ t ∈ Set.Ioo t₀ r, 0 < S t) :=
  (npTypePowerSeries_sign_rule ha hr hS).2
    (Filter.eventually_and.mpr ⟨Ioo_mem_nhdsLT hr, hlim.eventually (lt_mem_nhds hL)⟩).exists

/-- If an NP-type power series satisfies `Tendsto S (𝓝[<] r) atTop`, then `S` has a unique zero
`t₀ ∈ (0, r)`, with `S < 0` on `(0, t₀)` and `S > 0` on `(t₀, r)`. -/
theorem npTypePowerSeries_existsUnique_zero_of_tendsto_atTop {a : ℕ → ℝ} (ha : IsNPTypeSeq a)
    {r : ℝ} (hr : 0 < r) {S : ℝ → ℝ}
    (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    (hlim : Tendsto S (𝓝[<] r) atTop) :
    ∃! t₀ ∈ Set.Ioo 0 r, S t₀ = 0 ∧
      (∀ t ∈ Set.Ioo 0 t₀, S t < 0) ∧ (∀ t ∈ Set.Ioo t₀ r, 0 < S t) := by
  obtain ⟨t₂, ht₂, h1⟩ :=
    (Filter.eventually_and.mpr ⟨Ioo_mem_nhdsLT hr, tendsto_atTop.mp hlim 1⟩).exists
  exact (npTypePowerSeries_sign_rule ha hr hS).2 ⟨t₂, ht₂, lt_of_lt_of_le zero_lt_one h1⟩

/-- **Power Series Sign Rule (PN-type)**: Let `a : ℕ → ℝ` be a PN-type sequence, let `r > 0`, and
let `S(t) = ∑' n, a n * t ^ n` converge on `(0, r)`.
1. If `0 ≤ S(t)` eventually as `t → r⁻`, then `0 < S(t)` for all `t ∈ (0, r)`.
2. If `S(t₂) < 0` for some `t₂ ∈ (0, r)`, then there exists a unique `t₀ ∈ (0, r)` such that
   `S(t₀) = 0`, `0 < S(t)` for all `t ∈ (0, t₀)`, and `S(t) < 0` for all `t ∈ (t₀, r)`. -/
theorem pnTypePowerSeries_sign_rule {a : ℕ → ℝ} (ha : IsPNTypeSeq a) {r : ℝ} (hr : 0 < r)
    {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t)) :
    ((∀ᶠ t in 𝓝[<] r, 0 ≤ S t) → ∀ t ∈ Set.Ioo 0 r, 0 < S t) ∧
      ((∃ t₂ ∈ Set.Ioo 0 r, S t₂ < 0) →
        ∃! t₀ ∈ Set.Ioo 0 r, S t₀ = 0 ∧
          (∀ t ∈ Set.Ioo 0 t₀, 0 < S t) ∧ (∀ t ∈ Set.Ioo t₀ r, S t < 0)) := by
  have hS_neg : ∀ x ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ (-a n) * x ^ n) (-S x) :=
    fun x hx ↦ by simpa [neg_mul] using (hS x hx).neg
  obtain ⟨h1, h2⟩ := npTypePowerSeries_sign_rule ((isPNTypeSeq_iff_neg a).mp ha) hr hS_neg
  refine ⟨fun h_ev t ht ↦ neg_lt_zero.mp (h1 (h_ev.mono fun x hx ↦ neg_nonpos.mpr hx) t ht), ?_⟩
  rintro ⟨t₂, ht₂, hSt₂⟩
  obtain ⟨t₀, ⟨ht₀, hSt₀, hneg, hpos⟩, huniq⟩ := h2 ⟨t₂, ht₂, neg_pos.mpr hSt₂⟩
  refine ⟨t₀, ⟨ht₀, neg_eq_zero.mp hSt₀, fun t ht ↦ neg_lt_zero.mp (hneg t ht),
    fun t ht ↦ neg_pos.mp (hpos t ht)⟩, ?_⟩
  rintro t₀' ⟨ht₀', hSt₀', hpos', hneg'⟩
  exact huniq t₀' ⟨ht₀', neg_eq_zero.mpr hSt₀', fun t ht ↦ neg_lt_zero.mpr (hpos' t ht),
    fun t ht ↦ neg_pos.mpr (hneg' t ht)⟩

/-- If a PN-type power series satisfies `0 ≤ S(t)` for all `t ∈ (0, r)`, then `0 < S(t)` for
all `t ∈ (0, r)`. -/
theorem pnTypePowerSeries_pos_of_nonneg {a : ℕ → ℝ} (ha : IsPNTypeSeq a) {r : ℝ} (hr : 0 < r)
    {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    (hnonneg : ∀ t ∈ Set.Ioo 0 r, 0 ≤ S t) :
    ∀ t ∈ Set.Ioo 0 r, 0 < S t :=
  (pnTypePowerSeries_sign_rule ha hr hS).1
    (by filter_upwards [Ioo_mem_nhdsLT hr] with t ht; exact hnonneg t ht)

/-- If a PN-type power series satisfies `Tendsto S (𝓝[<] r) (𝓝 L)` with `0 ≤ L`, then
`0 < S(t)` for all `t ∈ (0, r)`. -/
theorem pnTypePowerSeries_pos_of_tendsto_nhds {a : ℕ → ℝ} (ha : IsPNTypeSeq a) {r : ℝ}
    (hr : 0 < r) {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    {L : ℝ} (hlim : Tendsto S (𝓝[<] r) (𝓝 L)) (hL : 0 ≤ L) :
    ∀ t ∈ Set.Ioo 0 r, 0 < S t := fun t ht ↦
  neg_lt_zero.mp (npTypePowerSeries_neg_of_tendsto_nhds ((isPNTypeSeq_iff_neg a).mp ha) hr
    (fun x hx ↦ by simpa [neg_mul] using (hS x hx).neg) hlim.neg (neg_nonpos.mpr hL) t ht)

/-- If a PN-type power series satisfies `Tendsto S (𝓝[<] r) atTop`, then `0 < S(t)` for all
`t ∈ (0, r)`. -/
theorem pnTypePowerSeries_pos_of_tendsto_atTop {a : ℕ → ℝ} (ha : IsPNTypeSeq a) {r : ℝ}
    (hr : 0 < r) {S : ℝ → ℝ} (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    (hlim : Tendsto S (𝓝[<] r) atTop) :
    ∀ t ∈ Set.Ioo 0 r, 0 < S t :=
  (pnTypePowerSeries_sign_rule ha hr hS).1 (tendsto_atTop.mp hlim 0)

/-- If a PN-type power series satisfies `Tendsto S (𝓝[<] r) (𝓝 L)` with `L < 0`, then `S` has
a unique zero `t₀ ∈ (0, r)`, with `S > 0` on `(0, t₀)` and `S < 0` on `(t₀, r)`. -/
theorem pnTypePowerSeries_existsUnique_zero_of_tendsto_nhds {a : ℕ → ℝ} (ha : IsPNTypeSeq a)
    {r : ℝ} (hr : 0 < r) {S : ℝ → ℝ}
    (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    {L : ℝ} (hlim : Tendsto S (𝓝[<] r) (𝓝 L)) (hL : L < 0) :
    ∃! t₀ ∈ Set.Ioo 0 r, S t₀ = 0 ∧
      (∀ t ∈ Set.Ioo 0 t₀, 0 < S t) ∧ (∀ t ∈ Set.Ioo t₀ r, S t < 0) :=
  (pnTypePowerSeries_sign_rule ha hr hS).2
    (Filter.eventually_and.mpr ⟨Ioo_mem_nhdsLT hr, hlim.eventually (gt_mem_nhds hL)⟩).exists

/-- If a PN-type power series satisfies `Tendsto S (𝓝[<] r) atBot`, then `S` has a unique zero
`t₀ ∈ (0, r)`, with `S > 0` on `(0, t₀)` and `S < 0` on `(t₀, r)`. -/
theorem pnTypePowerSeries_existsUnique_zero_of_tendsto_atBot {a : ℕ → ℝ} (ha : IsPNTypeSeq a)
    {r : ℝ} (hr : 0 < r) {S : ℝ → ℝ}
    (hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ a n * t ^ n) (S t))
    (hlim : Tendsto S (𝓝[<] r) atBot) :
    ∃! t₀ ∈ Set.Ioo 0 r, S t₀ = 0 ∧
      (∀ t ∈ Set.Ioo 0 t₀, 0 < S t) ∧ (∀ t ∈ Set.Ioo t₀ r, S t < 0) := by
  obtain ⟨t₂, ht₂, h1⟩ :=
    (Filter.eventually_and.mpr ⟨Ioo_mem_nhdsLT hr, tendsto_atBot.mp hlim (-1)⟩).exists
  exact (pnTypePowerSeries_sign_rule ha hr hS).2 ⟨t₂, ht₂, lt_of_le_of_lt h1 (by norm_num)⟩

/-! ### Polynomial specializations -/

/-- Every real polynomial `p` satisfies `HasSum (fun n ↦ p.coeff n * t ^ n) (p.eval t)`. -/
theorem hasSum_polynomial_eval (p : Polynomial ℝ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ p.coeff n * t ^ n) (p.eval t) := by
  rw [p.eval_eq_sum_range]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (not_lt.mp (Finset.mem_range.not.mp hn))), zero_mul]

/-- **Polynomial Sign Rule on `(0, r)` (NP-type)**: Let `p : Polynomial ℝ` have an NP-type
coefficient sequence `p.coeff` and let `r > 0`.
1. If `p.eval r ≤ 0`, then `p.eval t < 0` for all `t ∈ (0, r)`.
2. If `0 < p.eval r`, then `p` has a unique root `t₀ ∈ (0, r)`, with `p.eval t < 0` on
   `(0, t₀)` and `0 < p.eval t` on `(t₀, r)`. -/
theorem npTypePolynomial_sign_rule_Ioo {p : Polynomial ℝ} (hp : IsNPTypeSeq p.coeff)
    {r : ℝ} (hr : 0 < r) :
    (p.eval r ≤ 0 → ∀ t ∈ Set.Ioo 0 r, p.eval t < 0) ∧
      (0 < p.eval r → ∃! t₀ ∈ Set.Ioo 0 r, p.eval t₀ = 0 ∧
        (∀ t ∈ Set.Ioo 0 t₀, p.eval t < 0) ∧ (∀ t ∈ Set.Ioo t₀ r, 0 < p.eval t)) := by
  have hS : ∀ t ∈ Set.Ioo 0 r, HasSum (fun n : ℕ ↦ p.coeff n * t ^ n) (p.eval t) :=
    fun t _ ↦ hasSum_polynomial_eval p t
  have hlim : Tendsto (fun t : ℝ ↦ p.eval t) (𝓝[<] r) (𝓝 (p.eval r)) :=
    p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨fun hle ↦ npTypePowerSeries_neg_of_tendsto_nhds hp hr hS hlim hle,
    fun hpos ↦ npTypePowerSeries_existsUnique_zero_of_tendsto_nhds hp hr hS hlim hpos⟩

/-- **Global Positive Polynomial Sign Rule (NP-type)**: Every real polynomial `p : Polynomial ℝ`
whose coefficient sequence `p.coeff` is of NP-type has a unique positive root `t₀ ∈ (0, ∞)`, with
`p.eval t < 0` for all `t ∈ (0, t₀)` and `0 < p.eval t` for all `t ∈ (t₀, ∞)`. -/
theorem npTypePolynomial_sign_rule {p : Polynomial ℝ} (hp : IsNPTypeSeq p.coeff) :
    ∃! t₀ ∈ Set.Ioi (0 : ℝ), p.eval t₀ = 0 ∧
      (∀ t ∈ Set.Ioo 0 t₀, p.eval t < 0) ∧ (∀ t ∈ Set.Ioi t₀, 0 < p.eval t) := by
  rcases id hp with ⟨m, _, _, hm_gt, ⟨k₂, hk₂_gt, hk₂_pos⟩⟩
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hk₂_pos; exact lt_irrefl 0 hk₂_pos
  have hk₂_le_deg : k₂ ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hk₂_pos.ne'
  have hdeg_pos : 0 < p.natDegree :=
    lt_of_le_of_lt (Nat.zero_le m) (lt_of_lt_of_le hk₂_gt hk₂_le_deg)
  have hlead_pos : 0 < p.leadingCoeff := lt_of_le_of_ne
    (hm_gt p.natDegree (lt_of_lt_of_le hk₂_gt hk₂_le_deg))
    (Polynomial.leadingCoeff_ne_zero.mpr hp_ne).symm
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ n ∈ Finset.range p.natDegree, |p.coeff n| := ⟨_, rfl⟩
  have hC_nn : 0 ≤ C := hC ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ℝ, t₂ = max 1 ((C + 1) / p.leadingCoeff) := ⟨_, rfl⟩
  have ht₂_ge_one : 1 ≤ t₂ := ht₂ ▸ le_max_left _ _
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le zero_lt_one ht₂_ge_one
  have hpt₂_pos : 0 < p.eval t₂ := by
    rw [p.eval_eq_sum_range, Finset.sum_range_succ]
    change 0 < (∑ n ∈ Finset.range p.natDegree, p.coeff n * t₂ ^ n) +
      p.leadingCoeff * t₂ ^ p.natDegree
    have habs : |∑ n ∈ Finset.range p.natDegree, p.coeff n * t₂ ^ n| ≤
        C * t₂ ^ (p.natDegree - 1) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [hC, Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [abs_mul, abs_pow, abs_of_pos ht₂_pos]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht₂_ge_one (Nat.le_pred_of_lt (Finset.mem_range.mp hn))) (abs_nonneg _)
    have hlow := neg_le_of_abs_le habs
    have hlead_mul : C + 1 ≤ p.leadingCoeff * t₂ :=
      (div_le_iff₀' hlead_pos).mp (ht₂ ▸ le_max_right _ _)
    have hpow_pos : 0 < t₂ ^ (p.natDegree - 1) := pow_pos ht₂_pos _
    have hfactor : -(C * t₂ ^ (p.natDegree - 1)) + p.leadingCoeff * t₂ ^ p.natDegree =
        t₂ ^ (p.natDegree - 1) * (p.leadingCoeff * t₂ - C) := by
      conv_lhs => rhs; rw [(Nat.sub_add_cancel hdeg_pos).symm, pow_add, pow_one]
      ring
    nlinarith
  obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, r = t₂ + 1 := ⟨_, rfl⟩
  have hr : 0 < r := by linarith
  have hS_all : ∀ R : ℝ, ∀ t ∈ Set.Ioo 0 R, HasSum (fun n : ℕ ↦ p.coeff n * t ^ n) (p.eval t) :=
    fun _ t _ ↦ hasSum_polynomial_eval p t
  obtain ⟨t₀, ⟨ht₀_mem, hpt₀, hneg_left, _⟩, _⟩ :=
    (npTypePowerSeries_sign_rule hp hr (hS_all r)).2 ⟨t₂, ⟨ht₂_pos, by linarith⟩, hpt₂_pos⟩
  have hpos_right : ∀ t ∈ Set.Ioi t₀, 0 < p.eval t := by
    intro t ht
    obtain ⟨R, hR_eq⟩ : ∃ R : ℝ, R = max r (t + 1) := ⟨_, rfl⟩
    exact npTypePowerSeries_pos_of_gt hp (hS_all R)
      ⟨ht₀_mem.1, lt_of_lt_of_le ht₀_mem.2 (hR_eq ▸ le_max_left _ _)⟩
      hpt₀.symm.le ⟨ht, lt_of_lt_of_le (by linarith) (hR_eq ▸ le_max_right _ _)⟩
  refine ⟨t₀, ⟨ht₀_mem.1, hpt₀, hneg_left, hpos_right⟩, ?_⟩
  rintro t₀' ⟨ht₀'_pos, hpt₀', _, _⟩
  rcases lt_trichotomy t₀' t₀ with hlt | rfl | hgt
  · linarith [hneg_left t₀' ⟨ht₀'_pos, hlt⟩]
  · rfl
  · linarith [hpos_right t₀' hgt]

private lemma isNPTypeSeq_neg_poly {p : Polynomial ℝ} (hp : IsPNTypeSeq p.coeff) :
    IsNPTypeSeq (-p).coeff := by
  simpa [isNPTypeSeq_iff, Polynomial.coeff_neg] using (isPNTypeSeq_iff_neg p.coeff).mp hp

/-- **Polynomial Sign Rule on `(0, r)` (PN-type)**: Let `p : Polynomial ℝ` have a PN-type
coefficient sequence `p.coeff` and let `r > 0`.
1. If `0 ≤ p.eval r`, then `0 < p.eval t` for all `t ∈ (0, r)`.
2. If `p.eval r < 0`, then `p` has a unique root `t₀ ∈ (0, r)`, with `0 < p.eval t` on
   `(0, t₀)` and `p.eval t < 0` on `(t₀, r)`. -/
theorem pnTypePolynomial_sign_rule_Ioo {p : Polynomial ℝ} (hp : IsPNTypeSeq p.coeff)
    {r : ℝ} (hr : 0 < r) :
    (0 ≤ p.eval r → ∀ t ∈ Set.Ioo 0 r, 0 < p.eval t) ∧
      (p.eval r < 0 → ∃! t₀ ∈ Set.Ioo 0 r, p.eval t₀ = 0 ∧
        (∀ t ∈ Set.Ioo 0 t₀, 0 < p.eval t) ∧ (∀ t ∈ Set.Ioo t₀ r, p.eval t < 0)) := by
  obtain ⟨h1, h2⟩ := npTypePolynomial_sign_rule_Ioo (isNPTypeSeq_neg_poly hp) hr
  refine ⟨fun hnn t ht ↦ ?_, fun hneg ↦ ?_⟩
  · have hlt := h1 (by rw [Polynomial.eval_neg]; exact neg_nonpos.mpr hnn) t ht
    rw [Polynomial.eval_neg, neg_lt_zero] at hlt
    exact hlt
  · obtain ⟨t₀, ⟨ht₀, hpt₀, hnl, hpr⟩, huniq⟩ :=
      h2 (by rw [Polynomial.eval_neg, neg_pos]; exact hneg)
    simp only [Polynomial.eval_neg, neg_eq_zero, neg_lt_zero, neg_pos] at hpt₀ hnl hpr
    refine ⟨t₀, ⟨ht₀, hpt₀, hnl, hpr⟩, fun t₀' ⟨ht₀', hpt₀', hpos', hneg'⟩ ↦ ?_⟩
    exact huniq t₀' ⟨ht₀', by simpa [Polynomial.eval_neg] using hpt₀',
      fun t ht ↦ by simpa [Polynomial.eval_neg] using hpos' t ht,
      fun t ht ↦ by simpa [Polynomial.eval_neg] using hneg' t ht⟩

/-- **Global Positive Polynomial Sign Rule (PN-type)**: Every real polynomial `p : Polynomial ℝ`
whose coefficient sequence `p.coeff` is of PN-type has a unique positive root `t₀ ∈ (0, ∞)`, with
`0 < p.eval t` for all `t ∈ (0, t₀)` and `p.eval t < 0` for all `t ∈ (t₀, ∞)`. -/
theorem pnTypePolynomial_sign_rule {p : Polynomial ℝ} (hp : IsPNTypeSeq p.coeff) :
    ∃! t₀ ∈ Set.Ioi (0 : ℝ), p.eval t₀ = 0 ∧
      (∀ t ∈ Set.Ioo 0 t₀, 0 < p.eval t) ∧ (∀ t ∈ Set.Ioi t₀, p.eval t < 0) := by
  obtain ⟨t₀, ⟨ht₀, hpt₀, hnl, hpr⟩, huniq⟩ :=
    npTypePolynomial_sign_rule (isNPTypeSeq_neg_poly hp)
  simp only [Polynomial.eval_neg, neg_eq_zero, neg_lt_zero, neg_pos] at hpt₀ hnl hpr
  refine ⟨t₀, ⟨ht₀, hpt₀, hnl, hpr⟩, fun t₀' ⟨ht₀', hpt₀', hpos', hneg'⟩ ↦ ?_⟩
  exact huniq t₀' ⟨ht₀', by simpa [Polynomial.eval_neg] using hpt₀',
    fun t ht ↦ by simpa [Polynomial.eval_neg] using hpos' t ht,
    fun t ht ↦ by simpa [Polynomial.eval_neg] using hneg' t ht⟩

/-! ### Concrete examples -/

/-- Witness that the coefficient sequence of `t ^ 2 - 1` is of NP-type. -/
theorem isNPTypeSeq_quadratic_sub_one :
    IsNPTypeSeq (fun n : ℕ ↦ if n = 0 then (-1 : ℝ) else if n = 2 then 1 else 0) := by
  refine ⟨1, fun n hn ↦ ?_, ⟨0, by omega, by norm_num⟩, fun n hn ↦ ?_, ⟨2, by omega, by norm_num⟩⟩
  · interval_cases n <;> norm_num
  · have hn0 : n ≠ 0 := by omega
    by_cases hn2 : n = 2 <;> simp [hn0, hn2]

/-- Concrete NP-type polynomial witness: `t ^ 2 - 1` has a unique positive root on `(0, ∞)`
(namely `t₀ = 1`), negative on `(0, t₀)` and positive on `(t₀, ∞)`. -/
theorem quadratic_sub_one_existsUnique_zero :
    ∃! t₀ ∈ Set.Ioi (0 : ℝ), t₀ ^ 2 - 1 = 0 ∧
      (∀ t ∈ Set.Ioo 0 t₀, t ^ 2 - 1 < 0) ∧ (∀ t ∈ Set.Ioi t₀, 0 < t ^ 2 - 1) := by
  refine ⟨1, ⟨zero_lt_one, by norm_num, fun t ht ↦ by nlinarith [ht.1, ht.2],
    fun t ht ↦ by have h1 : 1 < t := ht; nlinarith⟩, ?_⟩
  rintro t₀' ⟨ht₀'_pos, hzero, _, _⟩
  have h0 : 0 < t₀' := ht₀'_pos; nlinarith

/-- Witness that the coefficient sequence of `1 - t - t ^ 2` is of PN-type. -/
theorem isPNTypeSeq_one_sub_linear_sub_sq :
    IsPNTypeSeq (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else if n ≤ 2 then -1 else 0) := by
  refine ⟨0, fun n hn ↦ ?_, ⟨0, le_rfl, by norm_num⟩, fun n hn ↦ ?_, ⟨1, by omega, by norm_num⟩⟩
  · obtain rfl : n = 0 := Nat.le_zero.mp hn; norm_num
  · have hn0 : n ≠ 0 := hn.ne'
    by_cases hn2 : n ≤ 2 <;> simp [hn0, hn2]

/-- Concrete PN-type sign-rule witness: `1 - t - t ^ 2` has a unique zero in `(0, 1)`, positive
to its left and negative to its right. -/
theorem one_sub_linear_sub_sq_existsUnique_zero :
    ∃! t₀ ∈ Set.Ioo (0 : ℝ) 1, 1 - t₀ - t₀ ^ 2 = 0 ∧
      (∀ t ∈ Set.Ioo 0 t₀, 0 < 1 - t - t ^ 2) ∧
      (∀ t ∈ Set.Ioo t₀ 1, 1 - t - t ^ 2 < 0) := by
  let S : ℝ → ℝ := fun t ↦ 1 - t - t ^ 2
  have hS : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasSum
      (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else if n ≤ 2 then -1 else 0) * t ^ n) (S t) := by
    intro t _
    have hsum : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else if n ≤ 2 then -1 else 0) * t ^ n)
        (∑ n ∈ Finset.range 3,
          (if n = 0 then (1 : ℝ) else if n ≤ 2 then -1 else 0) * t ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        simp [show n ≠ 0 by omega, show ¬ n ≤ 2 by omega]
    convert hsum using 1
    simp [S, Finset.sum_range_succ]; ring
  refine (pnTypePowerSeries_sign_rule isPNTypeSeq_one_sub_linear_sub_sq zero_lt_one hS).2
    ⟨4 / 5, ⟨by norm_num, by norm_num⟩, by norm_num [S]⟩

/-- Witness that the coefficient sequence of `exp t - 3` (`a 0 = -2`, `a n = 1 / n!` for `n ≥ 1`)
is of NP-type. -/
theorem isNPTypeSeq_exp_sub_three :
    IsNPTypeSeq (fun n : ℕ ↦ if n = 0 then (-2 : ℝ) else (1 : ℝ) / (Nat.factorial n : ℝ)) := by
  refine ⟨0, fun n hn ↦ ?_, ⟨0, le_rfl, by norm_num⟩, fun n hn ↦ ?_, ⟨1, by omega, by norm_num⟩⟩
  · obtain rfl : n = 0 := Nat.le_zero.mp hn; norm_num
  · simp [hn.ne']

private lemma hasSum_exp_sub_three (t : ℝ) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (-2 : ℝ) else (1 : ℝ) / (Nat.factorial n : ℝ)) * t ^ n)
      (Real.exp t - 3) := by
  have hexp := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) t
  simp_rw [NormedSpace.expSeries_apply_eq_div, ← Real.exp_eq_exp_ℝ] at hexp
  convert hexp.add (hasSum_ite_eq 0 (-3 : ℝ)) using 1
  ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp_all <;> ring

/-- Concrete transcendental sign-rule witness (case 1): `exp t - 3 < 0` on `(0, 1)`. -/
theorem exp_sub_three_neg_on_Ioo_one :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, Real.exp t - 3 < 0 := by
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp t - 3) (𝓝[<] 1) (𝓝 (Real.exp 1 - 3)) :=
    (Real.continuous_exp.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact npTypePowerSeries_neg_of_tendsto_nhds isNPTypeSeq_exp_sub_three zero_lt_one
    (fun t _ ↦ hasSum_exp_sub_three t) hlim (by linarith [Real.exp_one_lt_d9])

/-- Concrete transcendental sign-rule witness (case 2): `exp t - 3` has a unique zero in
`(0, 2)`, negative to its left and positive to its right. -/
theorem exp_sub_three_existsUnique_zero :
    ∃! t₀ ∈ Set.Ioo (0 : ℝ) 2, Real.exp t₀ - 3 = 0 ∧
      (∀ t ∈ Set.Ioo 0 t₀, Real.exp t - 3 < 0) ∧
      (∀ t ∈ Set.Ioo t₀ 2, 0 < Real.exp t - 3) := by
  refine (npTypePowerSeries_sign_rule isNPTypeSeq_exp_sub_three zero_lt_two
    (fun t _ ↦ hasSum_exp_sub_three t)).2 ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hbound : (∑ i ∈ Finset.range 4, (3 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤
      Real.exp (3 / 2) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hsum_val : (∑ i ∈ Finset.range 4, (3 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 67 / 16 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  linarith

end Real

end
