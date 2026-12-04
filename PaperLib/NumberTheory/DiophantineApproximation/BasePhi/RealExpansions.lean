module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.NumberTheory.DiophantineApproximation.BasePhi.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Infinite Base-$\varphi$ Expansions, Fibonacci Ratio Limits, and Self-Similar Unit Interval

This module extends the finite base-$\varphi$ Bergman numeration of
`PaperLib.NumberTheory.DiophantineApproximation.BasePhi.Basic` to infinite base-$\varphi$
representations of arbitrary nonnegative real numbers, the unit-interval self-similar iterated
function system, shifted Fibonacci ratio limits, and the density of Fibonacci-denominator rationals
in $[0, 1]$.

## Main declarations

* `PaperLib.Real.tendsto_fib_add_div_fib_add_atTop`,
  `PaperLib.Real.tendsto_intFib_add_div_intFib_add_atTop`: general shifted ratio limits
  `F_{j+m} / F_{n+m} → φ ^ (j - n)` as `m → ∞`.
* `PaperLib.BasePhi.IsBergmanSet`, `PaperLib.BasePhi.setEval`: bounded-above Bergman subsets of `ℤ`
  and their base-$\varphi$ series evaluation, with tail bound `PaperLib.BasePhi.setEval_le_zpow`.
* `PaperLib.BasePhi.bergmanGreedyRem` (with compatibility alias `PaperLib.BasePhi.greedyRem`),
  `PaperLib.BasePhi.greedyExp`, `PaperLib.BasePhi.greedySupport`,
  `PaperLib.BasePhi.goldenRatio_zpow_greedyExp_le`,
  `PaperLib.BasePhi.lt_goldenRatio_zpow_greedyExp_add_one`,
  `PaperLib.BasePhi.tendsto_bergmanGreedyRem_atTop`, `PaperLib.BasePhi.exists_isBergmanSet_hasSum`:
  the greedy base-$\varphi$ Bergman expansion algorithm proving every nonnegative real number
  `R ≥ 0` has an infinite Bergman expansion in base $\varphi$, together with comparison lemmas
  `PaperLib.BasePhi.bergmanGreedyRem_zero_of_nonneg`, `PaperLib.BasePhi.bergmanGreedyRem_half_one`,
  and `PaperLib.BasePhi.bergmanGreedyRem_half_one_ne_intFract` distinguishing unscaled
  base-$\varphi$ subtraction from integer-base rescaled remainders `Int.fract (b * ·)` (as used by
  `Real.greedyRem` in `PaperLib.NumberTheory.Transcendental.Stammering`).
* `PaperLib.BasePhi.IsAdmissibleUnitSeq`, `PaperLib.BasePhi.unitEval`, `PaperLib.BasePhi.unitSet`,
  `PaperLib.BasePhi.unitSet_eq_Icc`: infinite fractional base-$\varphi$ expansions
  $\sum_{k=0}^\infty b_k \varphi^{-(k+1)}$ with no adjacent ones, showing
  `PaperLib.BasePhi.unitSet = Set.Icc 0 1`.
* `PaperLib.BasePhi.unitBranch`, `PaperLib.BasePhi.unitBranchIFS`,
  `PaperLib.BasePhi.unitSet_zeroBranch_eq`, `PaperLib.BasePhi.unitSet_oneBranch_eq`,
  `PaperLib.BasePhi.unitSet_eq_union_branches`, `PaperLib.BasePhi.unitSet_branches_inter`,
  `PaperLib.BasePhi.isHyperbolicIFSWith_unitBranchIFS`,
  `PaperLib.BasePhi.satisfiesOSC_unitBranchIFS`, `PaperLib.BasePhi.attractor_unitBranchIFS`:
  self-similar iterated function system characterization of `[0, 1]` via $\varphi^{-1} x$ and
  $\varphi^{-1} + \varphi^{-2} x$, satisfying the Open Set Condition with single-point boundary
  intersection `{φ⁻¹}`.
* `PaperLib.BasePhi.fibUnitRationals`, `PaperLib.BasePhi.closure_fibUnitRationals`: density of
  Fibonacci fractions `{N / F_n | 0 < F_n, N ≤ F_n}` in `[0, 1]`.
-/

public section

open Filter Topology

namespace PaperLib.Real

open _root_.Real

private lemma abs_goldenConj_div_goldenRatio_lt_one :
    |goldenConj / goldenRatio| < 1 := by
  rw [abs_div, div_lt_one (abs_pos.mpr goldenRatio_ne_zero), abs_of_pos goldenRatio_pos,
    abs_of_neg goldenConj_neg]
  have hadd : goldenRatio + goldenConj = 1 := goldenRatio_add_goldenConj
  linarith

private lemma tendsto_goldenConj_div_goldenRatio_pow :
    Tendsto (fun m : ℕ ↦ (goldenConj / goldenRatio) ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_goldenConj_div_goldenRatio_lt_one

/-- Shifted two-sided Fibonacci ratio limit: for every `j n : ℤ`,
`Int.fib (j + m) / Int.fib (n + m) → Real.goldenRatio ^ (j - n)` as `m → ∞`. -/
theorem tendsto_intFib_add_div_intFib_add_atTop (j n : ℤ) :
    Tendsto (fun m : ℕ ↦ (Int.fib (j + m) : ℝ) / (Int.fib (n + m) : ℝ))
      atTop (𝓝 (goldenRatio ^ (j - n))) := by
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  have hratio : (fun m : ℕ ↦ (Int.fib (j + m) : ℝ) / (Int.fib (n + m) : ℝ)) =
      fun m : ℕ ↦ (goldenRatio ^ j - goldenConj ^ j * (goldenConj / goldenRatio) ^ m) /
        (goldenRatio ^ n - goldenConj ^ n * (goldenConj / goldenRatio) ^ m) := by
    ext m
    have hpow : goldenRatio ^ m ≠ 0 := pow_ne_zero m goldenRatio_ne_zero
    have hcj : goldenConj ^ m / goldenRatio ^ m = (goldenConj / goldenRatio) ^ m :=
      (div_pow goldenConj goldenRatio m).symm
    have hdiv_num : (goldenRatio ^ j * goldenRatio ^ m - goldenConj ^ j * goldenConj ^ m) /
        goldenRatio ^ m =
        goldenRatio ^ j - goldenConj ^ j * (goldenConj / goldenRatio) ^ m := by
      rw [sub_div, mul_div_cancel_right₀ _ hpow, mul_div_assoc, hcj]
    have hdiv_den : (goldenRatio ^ n * goldenRatio ^ m - goldenConj ^ n * goldenConj ^ m) /
        goldenRatio ^ m =
        goldenRatio ^ n - goldenConj ^ n * (goldenConj / goldenRatio) ^ m := by
      rw [sub_div, mul_div_cancel_right₀ _ hpow, mul_div_assoc, hcj]
    rw [coe_intFib_eq, coe_intFib_eq, div_div_div_cancel_right₀ hsqrt,
      zpow_add₀ goldenRatio_ne_zero, zpow_add₀ goldenConj_ne_zero,
      zpow_add₀ goldenRatio_ne_zero, zpow_add₀ goldenConj_ne_zero,
      zpow_natCast, zpow_natCast, ← hdiv_num, ← hdiv_den, div_div_div_cancel_right₀ hpow]
  rw [hratio]
  have hnum : Tendsto
      (fun m : ℕ ↦ goldenRatio ^ j - goldenConj ^ j * (goldenConj / goldenRatio) ^ m)
      atTop (𝓝 (goldenRatio ^ j)) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_goldenConj_div_goldenRatio_pow)
  have hden : Tendsto
      (fun m : ℕ ↦ goldenRatio ^ n - goldenConj ^ n * (goldenConj / goldenRatio) ^ m)
      atTop (𝓝 (goldenRatio ^ n)) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_goldenConj_div_goldenRatio_pow)
  have hdiv := hnum.div hden (zpow_ne_zero n goldenRatio_ne_zero)
  rwa [zpow_sub₀ goldenRatio_ne_zero]

/-- Shifted Fibonacci ratio limit: for every `j n : ℕ`,
`Nat.fib (j + m) / Nat.fib (n + m) → Real.goldenRatio ^ ((j : ℤ) - (n : ℤ))` as `m → ∞`. -/
theorem tendsto_fib_add_div_fib_add_atTop (j n : ℕ) :
    Tendsto (fun m : ℕ ↦ (Nat.fib (j + m) : ℝ) / (Nat.fib (n + m) : ℝ))
      atTop (𝓝 (goldenRatio ^ ((j : ℤ) - (n : ℤ)))) := by
  have h := tendsto_intFib_add_div_intFib_add_atTop (j : ℤ) (n : ℤ)
  refine h.congr fun m ↦ ?_
  simp only [← Int.natCast_add, Int.fib_natCast, Int.cast_natCast]

end PaperLib.Real

namespace PaperLib.BasePhi

/-! ### Bounded-above Bergman subsets of `ℤ` and geometric tail bounds -/

/-- A subset `S ⊆ ℤ` is a (possibly infinite) Bergman set if it is bounded above and contains no
two consecutive integers. -/
def IsBergmanSet (S : Set ℤ) : Prop :=
  BddAbove S ∧ ∀ i ∈ S, i + 1 ∉ S

/-- Definitional equality for `PaperLib.BasePhi.IsBergmanSet`. -/
lemma isBergmanSet_def (S : Set ℤ) :
    IsBergmanSet S = (BddAbove S ∧ ∀ i ∈ S, i + 1 ∉ S) := by
  rfl

/-- Characterization of `PaperLib.BasePhi.IsBergmanSet`. -/
@[grind =]
lemma isBergmanSet_iff {S : Set ℤ} :
    IsBergmanSet S ↔ BddAbove S ∧ ∀ i ∈ S, i + 1 ∉ S := by
  rfl

/-- Every finite Bergman set `S : Finset ℤ` induces a `PaperLib.BasePhi.IsBergmanSet`. -/
lemma IsBergman.isBergmanSet {S : Finset ℤ} (hS : IsBergman S) :
    IsBergmanSet (S : Set ℤ) :=
  ⟨S.bddAbove, fun i hi ↦ by simpa [Finset.mem_coe] using hS i hi⟩

private lemma goldenRatio_inv_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma goldenRatio_zpow_neg_two_lt_one : Real.goldenRatio ^ (-2 : ℤ) < 1 := by
  have h : (1 : ℝ) < Real.goldenRatio ^ (2 : ℕ) :=
    one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num)
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ h

private lemma summable_goldenRatio_zpow_le (M : ℤ) :
    Summable fun i : ℤ ↦ if i ≤ M then Real.goldenRatio ^ i else 0 := by
  let e : ℕ ≃ Set.Iic M :=
    { toFun := fun n ↦ ⟨M - n, by simp [Set.mem_Iic]⟩
      invFun := fun ⟨i, _⟩ ↦ (M - i).toNat
      left_inv := fun n ↦ by simp
      right_inv := fun ⟨i, hi⟩ ↦ by ext; simp [Set.mem_Iic] at hi ⊢; omega }
  have hind : (fun i : ℤ ↦ if i ≤ M then Real.goldenRatio ^ i else 0) =
      (Set.Iic M).indicator fun i : ℤ ↦ Real.goldenRatio ^ i := by
    ext i
    simp [Set.indicator_apply]
  have hgeom : Summable fun n : ℕ ↦ Real.goldenRatio ^ M * (Real.goldenRatio⁻¹) ^ n :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le)
      goldenRatio_inv_lt_one).mul_left _
  have hcomp : Summable (((fun i : ℤ ↦ Real.goldenRatio ^ i) ∘
      (Subtype.val : Set.Iic M → ℤ)) ∘ e) := by
    refine hgeom.congr fun n ↦ ?_
    change Real.goldenRatio ^ M * (Real.goldenRatio⁻¹) ^ n = Real.goldenRatio ^ (M - (n : ℤ))
    rw [sub_eq_add_neg, zpow_add₀ Real.goldenRatio_ne_zero, zpow_neg, zpow_natCast, inv_pow]
  have hsub : Summable ((fun i : ℤ ↦ Real.goldenRatio ^ i) ∘
      (Subtype.val : Set.Iic M → ℤ)) :=
    (e.summable_iff (f := (fun i : ℤ ↦ Real.goldenRatio ^ i) ∘
      (Subtype.val : Set.Iic M → ℤ))).mp hcomp
  rw [hind, ← summable_subtype_iff_indicator]
  exact hsub

/-- Any bounded-above subset `S ⊆ ℤ` has a summable base-`φ` indicator series. -/
theorem summable_goldenRatio_indicator {S : Set ℤ} (hS : BddAbove S) :
    Summable (S.indicator fun i : ℤ ↦ Real.goldenRatio ^ i) := by
  classical
  rcases hS with ⟨M, hM⟩
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (summable_goldenRatio_zpow_le M)
  · simp only [Set.indicator_apply]; split_ifs <;> positivity
  · simp only [Set.indicator_apply]
    by_cases hi : i ∈ S
    · have hle : i ≤ M := hM hi
      simp [hi, hle]
    · simp only [hi, ↓reduceIte]
      split_ifs <;> positivity

/-- Base-`φ` series evaluation `∑' i : ℤ, S.indicator (fun i ↦ φ ^ i) i` of `S ⊆ ℤ`. -/
noncomputable def setEval (S : Set ℤ) : ℝ :=
  ∑' i : ℤ, S.indicator (fun i : ℤ ↦ Real.goldenRatio ^ i) i

/-- Definitional equality for `PaperLib.BasePhi.setEval`. -/
lemma setEval_def (S : Set ℤ) :
    setEval S = ∑' i : ℤ, S.indicator (fun i : ℤ ↦ Real.goldenRatio ^ i) i := by
  rfl

/-- `PaperLib.BasePhi.setEval` is nonnegative for every `S : Set ℤ`. -/
lemma setEval_nonneg (S : Set ℤ) : 0 ≤ setEval S := by
  classical
  rw [setEval_def]
  exact tsum_nonneg fun i ↦ by simp only [Set.indicator_apply]; split_ifs <;> positivity

/-- Every bounded-above Bergman set `S ⊆ Set.Iic (m - 1)` satisfies `setEval S ≤ φ ^ m`. -/
theorem setEval_le_zpow {S : Set ℤ} {m : ℤ} (hS : IsBergmanSet S)
    (hm : ∀ i ∈ S, i ≤ m - 1) : setEval S ≤ Real.goldenRatio ^ m := by
  classical
  rw [setEval_def]
  have hsum : Summable (S.indicator fun i : ℤ ↦ Real.goldenRatio ^ i) :=
    summable_goldenRatio_indicator hS.1
  refine hsum.tsum_le_of_sum_le fun F ↦ ?_
  let B : Finset ℤ := F.filter (· ∈ S)
  have hB : IsBergman B := fun i hi ↦ by
    simp only [B, Finset.mem_filter] at hi ⊢
    exact fun hmem ↦ hS.2 i hi.2 hmem.2
  have hBm : ∀ i ∈ B, i ≤ m - 1 := fun i hi ↦ hm i (Finset.mem_filter.mp hi).2
  have hlt : eval B < Real.goldenRatio ^ m := eval_lt_zpow_of_isBergman hB hBm
  have heq : (∑ i ∈ F, S.indicator (fun i : ℤ ↦ Real.goldenRatio ^ i) i) = eval B := by
    simp_rw [Set.indicator_apply]
    rw [eval_def, ← Finset.sum_filter]
  rw [heq]
  exact hlt.le

/-! ### Greedy base-`φ` algorithm for nonnegative reals -/

private lemma goldenRatio_zpow_floor_log_le {r : ℝ} (hr : 0 < r) :
    Real.goldenRatio ^ ⌊Real.log r / Real.log Real.goldenRatio⌋ ≤ r := by
  have hlog_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hmul : (⌊Real.log r / Real.log Real.goldenRatio⌋ : ℝ) * Real.log Real.goldenRatio ≤
      Real.log r :=
    (le_div_iff₀ hlog_pos).mp (Int.floor_le _)
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hr] at hexp
  have hrpow : Real.goldenRatio ^ (⌊Real.log r / Real.log Real.goldenRatio⌋ : ℝ) =
      Real.exp ((⌊Real.log r / Real.log Real.goldenRatio⌋ : ℝ) * Real.log Real.goldenRatio) := by
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos, mul_comm]
  rw [← hrpow, Real.rpow_intCast] at hexp
  exact hexp

private lemma lt_goldenRatio_zpow_floor_log_add_one {r : ℝ} (hr : 0 < r) :
    r < Real.goldenRatio ^ (⌊Real.log r / Real.log Real.goldenRatio⌋ + 1) := by
  have hlog_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlt : Real.log r <
      ((⌊Real.log r / Real.log Real.goldenRatio⌋ : ℝ) + 1) * Real.log Real.goldenRatio :=
    (div_lt_iff₀ hlog_pos).mp (Int.lt_floor_add_one _)
  have hexp := Real.exp_lt_exp.mpr hlt
  rw [Real.exp_log hr] at hexp
  have hcast : ((⌊Real.log r / Real.log Real.goldenRatio⌋ + 1 : ℤ) : ℝ) =
      (⌊Real.log r / Real.log Real.goldenRatio⌋ : ℝ) + 1 := by push_cast; rfl
  have hrpow : Real.goldenRatio ^ ((⌊Real.log r / Real.log Real.goldenRatio⌋ + 1 : ℤ) : ℝ) =
      Real.exp (((⌊Real.log r / Real.log Real.goldenRatio⌋ : ℝ) + 1) *
        Real.log Real.goldenRatio) := by
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos, hcast, mul_comm]
  rw [← hrpow, Real.rpow_intCast] at hexp
  exact hexp

/-- Remainder sequence of the greedy base-`φ` Bergman expansion starting from `R : ℝ`. -/
noncomputable def bergmanGreedyRem (R : ℝ) : ℕ → ℝ
  | 0 => if 0 ≤ R then R else 0
  | k + 1 => if 0 < bergmanGreedyRem R k then
      bergmanGreedyRem R k -
        Real.goldenRatio ^ ⌊Real.log (bergmanGreedyRem R k) / Real.log Real.goldenRatio⌋
    else 0

/-- Definitional equation for `PaperLib.BasePhi.bergmanGreedyRem` at `0`. -/
@[simp, grind =]
lemma bergmanGreedyRem_zero (R : ℝ) : bergmanGreedyRem R 0 = if 0 ≤ R then R else 0 := by
  rfl

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `PaperLib.BasePhi.bergmanGreedyRem`. -/
noncomputable abbrev greedyRem : ℝ → ℕ → ℝ := bergmanGreedyRem

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `PaperLib.BasePhi.bergmanGreedyRem_zero`. -/
lemma greedyRem_zero (R : ℝ) : greedyRem R 0 = if 0 ≤ R then R else 0 :=
  bergmanGreedyRem_zero R

private lemma bergmanGreedyRem_succ_eq (R : ℝ) (k : ℕ) :
    bergmanGreedyRem R (k + 1) = if 0 < bergmanGreedyRem R k then
      bergmanGreedyRem R k -
        Real.goldenRatio ^ ⌊Real.log (bergmanGreedyRem R k) / Real.log Real.goldenRatio⌋
    else 0 :=
  rfl

/-- Exponent chosen at step `k` of the greedy base-`φ` algorithm on `R`. -/
noncomputable def greedyExp (R : ℝ) (k : ℕ) : ℤ :=
  ⌊Real.log (bergmanGreedyRem R k) / Real.log Real.goldenRatio⌋

/-- Definitional equality for `PaperLib.BasePhi.greedyExp`. -/
lemma greedyExp_def (R : ℝ) (k : ℕ) :
    greedyExp R k = ⌊Real.log (bergmanGreedyRem R k) / Real.log Real.goldenRatio⌋ := by
  rfl

/-- Definitional equation for `PaperLib.BasePhi.bergmanGreedyRem` at `k + 1`. -/
lemma bergmanGreedyRem_succ (R : ℝ) (k : ℕ) :
    bergmanGreedyRem R (k + 1) = if 0 < bergmanGreedyRem R k then
      bergmanGreedyRem R k - Real.goldenRatio ^ greedyExp R k
    else 0 := by
  rfl

/-- Definitional equality for `PaperLib.BasePhi.bergmanGreedyRem`. -/
lemma bergmanGreedyRem_def (R : ℝ) (k : ℕ) :
    bergmanGreedyRem R k = match k with
      | 0 => if 0 ≤ R then R else 0
      | j + 1 => if 0 < bergmanGreedyRem R j then
          bergmanGreedyRem R j - Real.goldenRatio ^ greedyExp R j
        else 0 := by
  cases k <;> rfl

/-- Support set of exponents produced by the greedy base-`φ` algorithm on `R`. -/
def greedySupport (R : ℝ) : Set ℤ :=
  { i : ℤ | ∃ k : ℕ, 0 < bergmanGreedyRem R k ∧ greedyExp R k = i }

/-- Definitional equality for `PaperLib.BasePhi.greedySupport`. -/
lemma greedySupport_def (R : ℝ) :
    greedySupport R = { i : ℤ | ∃ k : ℕ, 0 < bergmanGreedyRem R k ∧ greedyExp R k = i } := by
  rfl

/-- Membership characterization for `PaperLib.BasePhi.greedySupport`. -/
@[grind =]
lemma mem_greedySupport_iff {R : ℝ} {i : ℤ} :
    i ∈ greedySupport R ↔ ∃ k : ℕ, 0 < bergmanGreedyRem R k ∧ greedyExp R k = i := by
  rfl

/-- Lower greedy bound: whenever `0 < bergmanGreedyRem R k`,
`φ ^ greedyExp R k ≤ bergmanGreedyRem R k`. -/
theorem goldenRatio_zpow_greedyExp_le {R : ℝ} {k : ℕ} (hk : 0 < bergmanGreedyRem R k) :
    Real.goldenRatio ^ greedyExp R k ≤ bergmanGreedyRem R k :=
  goldenRatio_zpow_floor_log_le hk

/-- Upper greedy bound: whenever `0 < bergmanGreedyRem R k`,
`bergmanGreedyRem R k < φ ^ (greedyExp R k + 1)`. -/
theorem lt_goldenRatio_zpow_greedyExp_add_one {R : ℝ} {k : ℕ} (hk : 0 < bergmanGreedyRem R k) :
    bergmanGreedyRem R k < Real.goldenRatio ^ (greedyExp R k + 1) :=
  lt_goldenRatio_zpow_floor_log_add_one hk

private lemma bergmanGreedyRem_succ_of_pos {R : ℝ} {k : ℕ} (hk : 0 < bergmanGreedyRem R k) :
    bergmanGreedyRem R (k + 1) = bergmanGreedyRem R k - Real.goldenRatio ^ greedyExp R k := by
  rw [bergmanGreedyRem_succ_eq, ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]
  rfl

private lemma bergmanGreedyRem_succ_of_nonpos {R : ℝ} {k : ℕ} (hk : ¬ 0 < bergmanGreedyRem R k) :
    bergmanGreedyRem R (k + 1) = 0 := by
  rw [bergmanGreedyRem_succ_eq, ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]

private lemma bergmanGreedyRem_nonneg (R : ℝ) (k : ℕ) : 0 ≤ bergmanGreedyRem R k := by
  induction k with
  | zero => simp only [bergmanGreedyRem_zero]; split_ifs with h <;> [exact h; exact le_rfl]
  | succ k _ =>
    rw [bergmanGreedyRem_succ_eq]
    split_ifs with h
    · exact sub_nonneg.mpr (goldenRatio_zpow_floor_log_le h)
    · exact le_rfl

private lemma bergmanGreedyRem_pos_of_succ_pos {R : ℝ} {k : ℕ}
    (hk : 0 < bergmanGreedyRem R (k + 1)) : 0 < bergmanGreedyRem R k := by
  by_contra h
  rw [bergmanGreedyRem_succ_of_nonpos h] at hk
  exact lt_irrefl 0 hk

private lemma bergmanGreedyRem_succ_lt {R : ℝ} {k : ℕ} (hk : 0 < bergmanGreedyRem R k) :
    bergmanGreedyRem R (k + 1) < Real.goldenRatio ^ (greedyExp R k - 1) := by
  rw [bergmanGreedyRem_succ_of_pos hk]
  have hlt := lt_goldenRatio_zpow_greedyExp_add_one hk
  have hsub := Real.goldenRatio_zpow_sub (greedyExp R k)
  linarith

private lemma greedyExp_step_add_two_le {R : ℝ} {k : ℕ} (hk : 0 < bergmanGreedyRem R (k + 1)) :
    greedyExp R (k + 1) + 2 ≤ greedyExp R k := by
  have hk0 : 0 < bergmanGreedyRem R k := bergmanGreedyRem_pos_of_succ_pos hk
  have h1 : Real.goldenRatio ^ greedyExp R (k + 1) ≤ bergmanGreedyRem R (k + 1) :=
    goldenRatio_zpow_greedyExp_le hk
  have h2 : bergmanGreedyRem R (k + 1) < Real.goldenRatio ^ (greedyExp R k - 1) :=
    bergmanGreedyRem_succ_lt hk0
  have h3 : greedyExp R (k + 1) < greedyExp R k - 1 :=
    (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mp (h1.trans_lt h2)
  omega

private lemma greedyExp_le_sub_two_mul {R : ℝ} :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → 0 < bergmanGreedyRem R k₂ →
      greedyExp R k₂ + 2 * ((k₂ - k₁ : ℕ) : ℤ) ≤ greedyExp R k₁ := by
  intro k₁ k₂ hle hk₂
  induction hle with
  | refl => simp
  | @step m hm ih =>
    have hm_pos : 0 < bergmanGreedyRem R m := bergmanGreedyRem_pos_of_succ_pos hk₂
    have hstep : greedyExp R (m + 1) + 2 ≤ greedyExp R m := greedyExp_step_add_two_le hk₂
    have hih : greedyExp R m + 2 * ((m - k₁ : ℕ) : ℤ) ≤ greedyExp R k₁ := ih hm_pos
    have hsub : ((Nat.succ m - k₁ : ℕ) : ℤ) = ((m - k₁ : ℕ) : ℤ) + 1 := by
      have : k₁ ≤ m := hm
      omega
    have hsucc : greedyExp R (Nat.succ m) = greedyExp R (m + 1) := rfl
    omega

/-- The greedy base-`φ` support `greedySupport R` is a bounded-above Bergman set. -/
theorem isBergmanSet_greedySupport (R : ℝ) : IsBergmanSet (greedySupport R) := by
  refine ⟨⟨greedyExp R 0, ?_⟩, ?_⟩
  · rintro i ⟨k, hk, rfl⟩
    have h := greedyExp_le_sub_two_mul (Nat.zero_le k) hk
    omega
  · rintro i ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, hi⟩
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have h := greedyExp_le_sub_two_mul hlt.le hk₂
      omega
    · omega
    · have h := greedyExp_le_sub_two_mul hgt.le hk₁
      omega

private lemma bergmanGreedyRem_add_sum {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    (∑ k ∈ Finset.range m,
      if 0 < bergmanGreedyRem R k then Real.goldenRatio ^ greedyExp R k else 0) +
      bergmanGreedyRem R m = R := by
  induction m with
  | zero => simp [bergmanGreedyRem_zero, hR]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    by_cases hm : 0 < bergmanGreedyRem R m
    · have hite : (if 0 < bergmanGreedyRem R m then Real.goldenRatio ^ greedyExp R m else 0) =
          Real.goldenRatio ^ greedyExp R m := ite_eq_left_iff.mpr fun h ↦ (h hm).elim
      rw [hite, bergmanGreedyRem_succ_of_pos hm]
      linarith
    · have hm0 : bergmanGreedyRem R m = 0 :=
        le_antisymm (not_lt.mp hm) (bergmanGreedyRem_nonneg R m)
      have hite : (if 0 < bergmanGreedyRem R m then Real.goldenRatio ^ greedyExp R m else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hm h).elim
      rw [hite, bergmanGreedyRem_succ_of_nonpos hm, add_zero]
      simpa [hm0] using ih

private lemma bergmanGreedyRem_le_mul_pow {R : ℝ} (k : ℕ) :
    bergmanGreedyRem R k ≤
      Real.goldenRatio ^ (greedyExp R 0 + 1) * (Real.goldenRatio ^ (-2 : ℤ)) ^ k := by
  rcases le_or_gt (bergmanGreedyRem R k) 0 with hk0 | hkpos
  · have hk_eq : bergmanGreedyRem R k = 0 := le_antisymm hk0 (bergmanGreedyRem_nonneg R k)
    rw [hk_eq]
    positivity
  · have hlt := lt_goldenRatio_zpow_greedyExp_add_one hkpos
    have hexp := greedyExp_le_sub_two_mul (Nat.zero_le k) hkpos
    have hpow : Real.goldenRatio ^ (greedyExp R k + 1) ≤
        Real.goldenRatio ^ (greedyExp R 0 + 1 - 2 * (k : ℤ)) :=
      (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
    have hrew : Real.goldenRatio ^ (greedyExp R 0 + 1 - 2 * (k : ℤ)) =
        Real.goldenRatio ^ (greedyExp R 0 + 1) * (Real.goldenRatio ^ (-2 : ℤ)) ^ k := by
      rw [sub_eq_add_neg, zpow_add₀ Real.goldenRatio_ne_zero, ← zpow_natCast,
        ← zpow_mul, mul_comm (-2 : ℤ) (k : ℤ)]
      ring_nf
    exact hlt.le.trans (hpow.trans_eq hrew)

/-- The unscaled base-`φ` Bergman greedy remainder decays to `0` as `k → ∞` for every `R : ℝ`. -/
theorem tendsto_bergmanGreedyRem_atTop (R : ℝ) :
    Tendsto (bergmanGreedyRem R) atTop (𝓝 0) := by
  have hgeom : Tendsto (fun k : ℕ ↦
      Real.goldenRatio ^ (greedyExp R 0 + 1) * (Real.goldenRatio ^ (-2 : ℤ)) ^ k)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
        rw [abs_of_pos (zpow_pos Real.goldenRatio_pos (-2 : ℤ))]
        exact goldenRatio_zpow_neg_two_lt_one))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
    (bergmanGreedyRem_nonneg R) (bergmanGreedyRem_le_mul_pow (R := R))

/-- The greedy base-`φ` support sums to `R` for every nonnegative real `R ≥ 0`. -/
theorem hasSum_greedySupport {R : ℝ} (hR : 0 ≤ R) :
    HasSum ((greedySupport R).indicator fun i : ℤ ↦ Real.goldenRatio ^ i) R := by
  classical
  let f : ℕ → ℝ := fun k ↦ if 0 < bergmanGreedyRem R k then Real.goldenRatio ^ greedyExp R k else 0
  have hlim : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, f k) atTop (𝓝 R) := by
    have heq : (fun m ↦ ∑ k ∈ Finset.range m, f k) = fun m ↦ R - bergmanGreedyRem R m := by
      ext m
      linarith [bergmanGreedyRem_add_sum hR m]
    rw [heq]
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_bergmanGreedyRem_atTop R)
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by dsimp [f]; split_ifs <;> positivity
  have hf_le : ∀ m : ℕ, ∑ k ∈ Finset.range m, f k ≤ R := fun m ↦ by
    linarith [bergmanGreedyRem_add_sum hR m, bergmanGreedyRem_nonneg R m]
  have hf_summable : Summable f := summable_of_sum_range_le hf_nonneg hf_le
  have hf_sum : HasSum f R := hf_summable.hasSum_iff_tendsto_nat.mpr hlim
  let posIdx : Set ℕ := { k : ℕ | 0 < bergmanGreedyRem R k }
  have hind : posIdx.indicator (fun k : ℕ ↦ Real.goldenRatio ^ greedyExp R k) = f := by
    ext k
    simp only [posIdx, Set.indicator_apply, Set.mem_ofPred_eq, f]
  have hsub : HasSum ((fun k : ℕ ↦ Real.goldenRatio ^ greedyExp R k) ∘
      (Subtype.val : posIdx → ℕ)) R := by
    rw [hasSum_subtype_iff_indicator, hind]
    exact hf_sum
  have hinj : ∀ k₁ k₂ : ℕ, 0 < bergmanGreedyRem R k₁ → 0 < bergmanGreedyRem R k₂ →
      greedyExp R k₁ = greedyExp R k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have h := greedyExp_le_sub_two_mul hlt.le hk₂
      omega
    · rfl
    · have h := greedyExp_le_sub_two_mul hgt.le hk₁
      omega
  let e : posIdx ≃ greedySupport R :=
    Equiv.ofBijective
      (fun k ↦ ⟨greedyExp R k.1, ⟨k.1, k.2, rfl⟩⟩)
      ⟨fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h ↦ by
        ext; exact hinj k₁ k₂ hk₁ hk₂ (Subtype.ext_iff.mp h),
       fun ⟨i, k, hk, hi⟩ ↦ ⟨⟨k, hk⟩, Subtype.ext hi⟩⟩
  have hS : HasSum ((fun i : ℤ ↦ Real.goldenRatio ^ i) ∘
      (Subtype.val : greedySupport R → ℤ)) R := by
    rw [← e.hasSum_iff]
    exact hsub
  rwa [hasSum_subtype_iff_indicator] at hS

/-- Every nonnegative real number `R ≥ 0` admits a bounded-above Bergman base-`φ` expansion
summing to `R`. -/
theorem exists_isBergmanSet_hasSum {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Set ℤ, IsBergmanSet S ∧
      HasSum (S.indicator fun i : ℤ ↦ Real.goldenRatio ^ i) R :=
  ⟨greedySupport R, isBergmanSet_greedySupport R, hasSum_greedySupport hR⟩

/-- On nonnegative reals, the initial base-`φ` Bergman remainder equals `R`, matching the initial
remainder of standard integer-base greedy expansions (`Real.greedyRem b R 0 = R`). -/
theorem bergmanGreedyRem_zero_of_nonneg {R : ℝ} (hR : 0 ≤ R) :
    bergmanGreedyRem R 0 = R := by
  rw [bergmanGreedyRem_zero, ite_eq_left hR]

/-- At `R = 1 / 2`, the first base-`φ` Bergman greedy remainder equals `φ - 3 / 2`. -/
theorem bergmanGreedyRem_half_one :
    bergmanGreedyRem (1 / 2) 1 = Real.goldenRatio - 3 / 2 := by
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hphi_gt : (3 / 2 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    linarith
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    exact inv_eq_of_mul_eq_one_right (by nlinarith)
  have hneg2 : Real.goldenRatio ^ (-2 : ℤ) = 2 - Real.goldenRatio := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow, hinv]
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    nlinarith
  have hlog_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hfloor : ⌊Real.log (1 / 2 : ℝ) / Real.log Real.goldenRatio⌋ = -2 := by
    rw [Int.floor_eq_iff]
    refine ⟨(le_div_iff₀ hlog_pos).mpr ?_, (div_lt_iff₀ hlog_pos).mpr ?_⟩
    · have hle : Real.goldenRatio ^ (-2 : ℤ) ≤ (1 / 2 : ℝ) := by linarith
      have hexp := Real.log_le_log (zpow_pos Real.goldenRatio_pos (-2 : ℤ)) hle
      rwa [Real.log_zpow] at hexp
    · have hlt : (1 / 2 : ℝ) < Real.goldenRatio ^ (-1 : ℤ) := by
        rw [zpow_neg_one, hinv]; linarith
      have hexp := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2) hlt
      rw [Real.log_zpow] at hexp
      push_cast at hexp ⊢
      linarith
  have hrem0 : bergmanGreedyRem (1 / 2) 0 = 1 / 2 :=
    bergmanGreedyRem_zero_of_nonneg (by norm_num)
  rw [bergmanGreedyRem_succ_eq, hrem0, ite_eq_left (by norm_num : (0 : ℝ) < 1 / 2), hfloor, hneg2]
  ring

/-- Structural separation from integer-base greedy remainders: `PaperLib.BasePhi.bergmanGreedyRem`
performs unscaled subtraction of powers of the irrational golden ratio `φ`, whereas integer-base
greedy remainders (`Real.greedyRem` in `PaperLib.NumberTheory.Transcendental.Stammering`)
rescale by an integer base `b : ℕ` via `Int.fract (b * ·)`. At `R = 1 / 2`, the first base-`φ`
remainder `φ - 3 / 2` is irrational while `Int.fract (b * (1 / 2))` is rational for every `b : ℕ`,
so the two remainder sequences are genuinely distinct. -/
theorem bergmanGreedyRem_half_one_ne_intFract (b : ℕ) :
    bergmanGreedyRem (1 / 2) 1 ≠ Int.fract ((b : ℝ) * (1 / 2)) := by
  rw [bergmanGreedyRem_half_one, Int.fract]
  intro h
  refine Real.goldenRatio_irrational ⟨(b : ℚ) / 2 - (⌊(b : ℝ) * (1 / 2)⌋ : ℚ) + 3 / 2, ?_⟩
  push_cast
  linarith

/-! ### Unit-interval base-`φ` expansions and self-similar IFS -/

/-- Admissibility predicate for infinite fractional base-`φ` digit sequences `b : ℕ → ℕ`:
binary digits `{0, 1}` with no two consecutive `1`s. -/
def IsAdmissibleUnitSeq (b : ℕ → ℕ) : Prop :=
  (∀ k, b k = 0 ∨ b k = 1) ∧ ∀ k, b k + b (k + 1) ≤ 1

/-- Definitional equality for `PaperLib.BasePhi.IsAdmissibleUnitSeq`. -/
lemma isAdmissibleUnitSeq_def (b : ℕ → ℕ) :
    IsAdmissibleUnitSeq b = ((∀ k, b k = 0 ∨ b k = 1) ∧ ∀ k, b k + b (k + 1) ≤ 1) := by
  rfl

/-- Characterization of `PaperLib.BasePhi.IsAdmissibleUnitSeq`. -/
@[grind =]
lemma isAdmissibleUnitSeq_iff {b : ℕ → ℕ} :
    IsAdmissibleUnitSeq b ↔ (∀ k, b k = 0 ∨ b k = 1) ∧ ∀ k, b k + b (k + 1) ≤ 1 := by
  rfl

/-- Evaluation of a fractional base-`φ` digit sequence `b : ℕ → ℕ` as
`∑' k : ℕ, (b k : ℝ) * φ ^ (-(k + 1 : ℤ))`. -/
noncomputable def unitEval (b : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ))

/-- Definitional equality for `PaperLib.BasePhi.unitEval`. -/
lemma unitEval_def (b : ℕ → ℕ) :
    unitEval b = ∑' k : ℕ, (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ)) := by
  rfl

/-- Summability of the fractional base-`φ` series for any `{0, 1}`-bounded sequence. -/
theorem summable_unitEval {b : ℕ → ℕ} (hb : ∀ k, b k ≤ 1) :
    Summable fun k : ℕ ↦ (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ)) := by
  have hgeom : Summable fun k : ℕ ↦ Real.goldenRatio⁻¹ * (Real.goldenRatio⁻¹) ^ k :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le)
      goldenRatio_inv_lt_one).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  have hbk : (b k : ℝ) ≤ 1 := by exact_mod_cast hb k
  have hpow : Real.goldenRatio ^ (-(k + 1 : ℤ)) =
      Real.goldenRatio⁻¹ * (Real.goldenRatio⁻¹) ^ k := by
    rw [show (-(k + 1 : ℤ)) = -(((k + 1 : ℕ) : ℤ)) by push_cast; rfl,
      zpow_neg, zpow_natCast, pow_succ', mul_inv_rev, ← inv_pow,
      mul_comm ((Real.goldenRatio⁻¹) ^ k)]
  rw [hpow]
  exact mul_le_of_le_one_left (by positivity) hbk

/-- Summability of `PaperLib.BasePhi.unitEval` for admissible sequences. -/
lemma IsAdmissibleUnitSeq.summable {b : ℕ → ℕ} (hb : IsAdmissibleUnitSeq b) :
    Summable fun k : ℕ ↦ (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ)) :=
  summable_unitEval fun k ↦ by rcases hb.1 k with h | h <;> omega

/-- Nonnegativity of `PaperLib.BasePhi.unitEval`. -/
lemma unitEval_nonneg (b : ℕ → ℕ) : 0 ≤ unitEval b := by
  rw [unitEval_def]
  exact tsum_nonneg fun k ↦ by positivity

/-- Left-shift of an admissible unit digit sequence remains admissible. -/
lemma IsAdmissibleUnitSeq.shift {b : ℕ → ℕ} (hb : IsAdmissibleUnitSeq b) :
    IsAdmissibleUnitSeq (fun k ↦ b (k + 1)) :=
  ⟨fun k ↦ hb.1 (k + 1), fun k ↦ hb.2 (k + 1)⟩

/-- Double left-shift of an admissible unit digit sequence remains admissible. -/
lemma IsAdmissibleUnitSeq.shiftTwo {b : ℕ → ℕ} (hb : IsAdmissibleUnitSeq b) :
    IsAdmissibleUnitSeq (fun k ↦ b (k + 2)) :=
  ⟨fun k ↦ hb.1 (k + 2), fun k ↦ hb.2 (k + 2)⟩

/-- Prepending `0` preserves admissibility. -/
lemma IsAdmissibleUnitSeq.cons_zero {b : ℕ → ℕ} (hb : IsAdmissibleUnitSeq b) :
    IsAdmissibleUnitSeq (fun k ↦ match k with | 0 => 0 | k + 1 => b k) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · cases k with
    | zero => left; rfl
    | succ k => exact hb.1 k
  · cases k with
    | zero => rcases hb.1 0 with h | h <;> simp [h]
    | succ k => exact hb.2 k

/-- Prepending `1, 0` preserves admissibility. -/
lemma IsAdmissibleUnitSeq.cons_one_zero {b : ℕ → ℕ} (hb : IsAdmissibleUnitSeq b) :
    IsAdmissibleUnitSeq (fun k ↦ match k with | 0 => 1 | 1 => 0 | k + 2 => b k) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rcases k with _ | _ | k
    · right; rfl
    · left; rfl
    · exact hb.1 k
  · rcases k with _ | _ | k
    · simp
    · rcases hb.1 0 with h | h <;> simp [h]
    · exact hb.2 k

private lemma one_sub_goldenRatio_zpow_neg_two :
    1 - Real.goldenRatio ^ (-2 : ℤ) = Real.goldenRatio⁻¹ := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hmul : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by nlinarith
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right hmul
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow, hinv]
  nlinarith

private lemma tsum_goldenRatio_neg_odd_pow :
    (∑' m : ℕ, Real.goldenRatio ^ (-(2 * m + 1 : ℤ))) = 1 := by
  have heq : (fun m : ℕ ↦ Real.goldenRatio ^ (-(2 * m + 1 : ℤ))) =
      fun m : ℕ ↦ Real.goldenRatio⁻¹ * (Real.goldenRatio ^ (-2 : ℤ)) ^ m := by
    ext m
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ Real.goldenRatio_ne_zero]
    congr 1; omega
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (zpow_nonneg Real.goldenRatio_pos.le _)
    goldenRatio_zpow_neg_two_lt_one, one_sub_goldenRatio_zpow_neg_two, inv_inv]
  exact inv_mul_cancel₀ Real.goldenRatio_ne_zero

/-- For any admissible sequence `b`, `unitEval b ≤ 1`. -/
theorem unitEval_le_one {b : ℕ → ℕ} (hb : IsAdmissibleUnitSeq b) : unitEval b ≤ 1 := by
  have hs := hb.summable
  let f : ℕ → ℝ := fun k ↦ (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ))
  have hpair : Summable fun m : ℕ ↦ f (2 * m) + f (2 * m + 1) := by
    have he := hs.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)
    have ho := hs.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
    exact he.add ho
  have htsum : ∑' k : ℕ, f k = ∑' m : ℕ, (f (2 * m) + f (2 * m + 1)) := by
    have hmul : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun a ha ↦ by omega⟩
    have hlim1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), f k) atTop (𝓝 (∑' k, f k)) :=
      (hs.hasSum.tendsto_sum_nat).comp hmul
    have hlim2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)))
        atTop (𝓝 (∑' m, (f (2 * m) + f (2 * m + 1)))) :=
      hpair.hasSum.tendsto_sum_nat
    have heq_sum : ∀ N : ℕ,
        ∑ k ∈ Finset.range (2 * N), f k = ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
    simp_rw [heq_sum] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hdom : Summable fun m : ℕ ↦ Real.goldenRatio ^ (-(2 * m + 1 : ℤ)) := by
    have heq : (fun m : ℕ ↦ Real.goldenRatio ^ (-(2 * m + 1 : ℤ))) =
        fun m : ℕ ↦ Real.goldenRatio⁻¹ * (Real.goldenRatio ^ (-2 : ℤ)) ^ m := by
      ext m
      rw [← zpow_natCast, ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ Real.goldenRatio_ne_zero]
      congr 1; omega
    rw [heq]
    exact (summable_geometric_of_lt_one (zpow_nonneg Real.goldenRatio_pos.le _)
      goldenRatio_zpow_neg_two_lt_one).mul_left _
  rw [unitEval_def]
  change ∑' k : ℕ, f k ≤ 1
  rw [htsum, ← tsum_goldenRatio_neg_odd_pow]
  refine hpair.tsum_le_tsum (fun m ↦ ?_) hdom
  have hle : Real.goldenRatio ^ (-(((2 * m + 1 : ℕ) : ℤ) + 1)) ≤
      Real.goldenRatio ^ (-(2 * m + 1 : ℤ)) :=
    (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
  have hsum_b := hb.2 (2 * m)
  rcases hb.1 (2 * m) with h0 | h1 <;> rcases hb.1 (2 * m + 1) with h0' | h1'
  · simp only [f, h0, h0', Nat.cast_zero, zero_mul, add_zero]
    positivity
  · simp only [f, h0, h1', Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
    exact (le_of_eq (by congr 1)).trans hle
  · simp only [f, h1, h0', Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
    exact le_of_eq (by congr 1)
  · omega

/-- Shifting formula for `PaperLib.BasePhi.unitEval`. -/
lemma unitEval_eq_add_shift {b : ℕ → ℕ} (hb : IsAdmissibleUnitSeq b) :
    unitEval b = (b 0 : ℝ) * Real.goldenRatio⁻¹ +
      Real.goldenRatio⁻¹ * unitEval (fun k ↦ b (k + 1)) := by
  have hs := hb.summable
  rw [unitEval_def, hs.tsum_eq_zero_add, unitEval_def, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun k ↦ ?_
    rw [← mul_left_comm, ← zpow_neg_one, ← zpow_add₀ Real.goldenRatio_ne_zero]
    congr 2; omega

/-- Double-shift formula for `PaperLib.BasePhi.unitEval` when `b 0 = 1` (forcing `b 1 = 0`). -/
lemma unitEval_eq_of_zero_eq_one {b : ℕ → ℕ} (hb : IsAdmissibleUnitSeq b) (hb0 : b 0 = 1) :
    unitEval b = Real.goldenRatio⁻¹ +
      Real.goldenRatio ^ (-2 : ℤ) * unitEval (fun k ↦ b (k + 2)) := by
  have hb1 : b 1 = 0 := by
    have h01 : b 0 + b 1 ≤ 1 := hb.2 0
    rcases hb.1 1 with h | h
    · exact h
    · exfalso; omega
  have hs := hb.summable
  rw [unitEval_def, hs.tsum_eq_zero_add, (summable_nat_add_iff 1 |>.mpr hs).tsum_eq_zero_add,
    unitEval_def, ← tsum_mul_left]
  simp only [Nat.cast_zero, zero_add, hb0, Nat.cast_one, one_mul, zpow_neg_one, hb1,
    zero_mul]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← mul_left_comm, ← zpow_add₀ Real.goldenRatio_ne_zero]
  congr 2; omega

/-- The set of all real numbers represented in base `φ` with negative exponents and no adjacent
ones: `S = { ∑' k, b k * φ^(-(k+1)) | b admissible }`. -/
def unitSet : Set ℝ :=
  { x : ℝ | ∃ b : ℕ → ℕ, IsAdmissibleUnitSeq b ∧ unitEval b = x }

/-- Definitional equality for `PaperLib.BasePhi.unitSet`. -/
lemma unitSet_def :
    unitSet = { x : ℝ | ∃ b : ℕ → ℕ, IsAdmissibleUnitSeq b ∧ unitEval b = x } := by
  rfl

/-- Membership characterization for `PaperLib.BasePhi.unitSet`. -/
@[grind =]
lemma mem_unitSet_iff {x : ℝ} :
    x ∈ unitSet ↔ ∃ b : ℕ → ℕ, IsAdmissibleUnitSeq b ∧ unitEval b = x := by
  rfl

/-- Every `ρ ∈ [0, 1]` has an admissible fractional base-`φ` representation `unitEval b = ρ`. -/
theorem exists_isAdmissibleUnitSeq_unitEval {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∃ b : ℕ → ℕ, IsAdmissibleUnitSeq b ∧ unitEval b = ρ := by
  classical
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · refine ⟨fun k ↦ if Even k then 1 else 0, ⟨fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩
    · by_cases hk : Even k <;> simp [hk]
    · by_cases hk : Even k
      · have hko : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hko]
      · have hke : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hke]
    · rw [unitEval_def]
      have hs : Summable fun k : ℕ ↦
          ((if Even k then 1 else 0 : ℕ) : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ)) :=
        summable_unitEval fun k ↦ by split_ifs <;> omega
      let g : ℕ → ℝ := fun k ↦
        ((if Even k then 1 else 0 : ℕ) : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ))
      have hpair : Summable fun m : ℕ ↦ g (2 * m) + g (2 * m + 1) :=
        (hs.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)).add
          (hs.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega))
      have hmul : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun a ha ↦ by omega⟩
      have hlim1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), g k) atTop (𝓝 (∑' k, g k)) :=
        (hs.hasSum.tendsto_sum_nat).comp hmul
      have hlim2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (g (2 * m) + g (2 * m + 1)))
          atTop (𝓝 (∑' m, (g (2 * m) + g (2 * m + 1)))) :=
        hpair.hasSum.tendsto_sum_nat
      have heq_sum : ∀ N : ℕ,
          ∑ k ∈ Finset.range (2 * N), g k = ∑ m ∈ Finset.range N, (g (2 * m) + g (2 * m + 1)) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      simp_rw [heq_sum] at hlim1
      have hts := tendsto_nhds_unique hlim1 hlim2
      change ∑' k : ℕ, g k = 1
      rw [hts]
      have hterm : (fun m : ℕ ↦ g (2 * m) + g (2 * m + 1)) =
          fun m : ℕ ↦ Real.goldenRatio ^ (-(2 * m + 1 : ℤ)) := by
        ext m
        have he : Even (2 * m) := even_two_mul m
        have ho : ¬ Even (2 * m + 1) := by simp
        simp [g, he, ho]
      rw [hterm, tsum_goldenRatio_neg_odd_pow]
  · rcases eq_or_lt_of_le h0 with rfl | hpos
    · refine ⟨fun _ ↦ 0, ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num⟩, ?_⟩
      simp [unitEval_def]
    · have hsupp_neg : ∀ i ∈ greedySupport ρ, i ≤ -1 := by
        rintro i ⟨k, hk, rfl⟩
        have h1 : greedyExp ρ k ≤ greedyExp ρ 0 := by
          have := greedyExp_le_sub_two_mul (Nat.zero_le k) hk
          omega
        have h0_le : greedyExp ρ 0 ≤ -1 := by
          by_contra hnot
          have hge : (0 : ℤ) ≤ greedyExp ρ 0 := by omega
          have hpow : (1 : ℝ) ≤ Real.goldenRatio ^ greedyExp ρ 0 := by
            rw [← zpow_zero Real.goldenRatio]
            exact (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr hge
          have hrem_eq : bergmanGreedyRem ρ 0 = ρ := by
            rw [bergmanGreedyRem_zero, ite_eq_left_iff]
            exact fun h ↦ absurd h0 h
          have hrem0 : 0 < bergmanGreedyRem ρ 0 := hrem_eq.symm ▸ hpos
          have hle := goldenRatio_zpow_greedyExp_le hrem0
          rw [hrem_eq] at hle
          linarith
        omega
      let b : ℕ → ℕ := fun k ↦ if -(k + 1 : ℤ) ∈ greedySupport ρ then 1 else 0
      have hb : IsAdmissibleUnitSeq b := by
        refine ⟨fun k ↦ by dsimp [b]; split_ifs <;> [right; left] <;> rfl, fun k ↦ ?_⟩
        dsimp [b]
        by_cases h1 : -(k + 1 : ℤ) ∈ greedySupport ρ
        · have h2 : -(k + 1 + 1 : ℤ) ∉ greedySupport ρ := by
            intro hm
            have hnext := (isBergmanSet_greedySupport ρ).2 _ hm
            have heq : -(k + 1 + 1 : ℤ) + 1 = -(k + 1 : ℤ) := by omega
            rw [heq] at hnext
            exact hnext h1
          have h1eq : (if -(k + 1 : ℤ) ∈ greedySupport ρ then 1 else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ (h h1).elim
          have h2eq : (if -(k + 1 + 1 : ℤ) ∈ greedySupport ρ then 1 else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ (h2 h).elim
          rw [h1eq, h2eq]
        · have h1eq : (if -(k + 1 : ℤ) ∈ greedySupport ρ then 1 else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim
          by_cases h2 : -(k + 1 + 1 : ℤ) ∈ greedySupport ρ
          · have h2eq : (if -(k + 1 + 1 : ℤ) ∈ greedySupport ρ then 1 else 0) = 1 :=
              ite_eq_left_iff.mpr fun h ↦ (h h2).elim
            rw [h1eq, h2eq]
          · have h2eq : (if -(k + 1 + 1 : ℤ) ∈ greedySupport ρ then 1 else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ (h2 h).elim
            rw [h1eq, h2eq]
            norm_num
      refine ⟨b, hb, ?_⟩
      have hsum := hasSum_greedySupport h0
      let e : ℕ ≃ Set.Iic (-1 : ℤ) :=
        { toFun := fun k ↦ ⟨-(k + 1 : ℤ), by simp [Set.mem_Iic]⟩
          invFun := fun ⟨i, _⟩ ↦ (-i - 1).toNat
          left_inv := fun k ↦ by simp
          right_inv := fun ⟨i, hi⟩ ↦ by ext; simp [Set.mem_Iic] at hi ⊢; omega }
      have hsub : HasSum ((fun i : ℤ ↦ if i ∈ greedySupport ρ then Real.goldenRatio ^ i else 0) ∘
          (Subtype.val : Set.Iic (-1 : ℤ) → ℤ)) ρ := by
        rw [hasSum_subtype_iff_indicator]
        refine hsum.congr_fun fun i ↦ ?_
        simp only [Set.indicator_apply, Set.mem_Iic]
        by_cases hle : i ≤ -1 <;> by_cases hi : i ∈ greedySupport ρ
        · simp [hle, hi]
        · simp [hle, hi]
        · exact False.elim (hle (hsupp_neg i hi))
        · simp [hle, hi]
      have hnat : HasSum (fun k : ℕ ↦ (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ))) ρ := by
        have h1 := (e.hasSum_iff (f := (fun i : ℤ ↦
          if i ∈ greedySupport ρ then Real.goldenRatio ^ i else 0) ∘
          (Subtype.val : Set.Iic (-1 : ℤ) → ℤ))).mpr hsub
        refine h1.congr_fun fun k ↦ ?_
        dsimp [e, b]
        by_cases hk : -(k + 1 : ℤ) ∈ greedySupport ρ
        · have hite : (if -(k + 1 : ℤ) ∈ greedySupport ρ then 1 else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ (h hk).elim
          have hite2 : (if -(k + 1 : ℤ) ∈ greedySupport ρ then
              Real.goldenRatio ^ (-(k + 1 : ℤ)) else 0) = Real.goldenRatio ^ (-(k + 1 : ℤ)) :=
            ite_eq_left_iff.mpr fun h ↦ (h hk).elim
          rw [hite, hite2]
          simp
        · have hite : (if -(k + 1 : ℤ) ∈ greedySupport ρ then 1 else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ (hk h).elim
          have hite2 : (if -(k + 1 : ℤ) ∈ greedySupport ρ then
              Real.goldenRatio ^ (-(k + 1 : ℤ)) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ (hk h).elim
          rw [hite, hite2]
          simp
      rw [unitEval_def]
      exact hnat.tsum_eq

/-- The set `PaperLib.BasePhi.unitSet` of unit-interval base-`φ` expansions equals `[0, 1]`. -/
theorem unitSet_eq_Icc : unitSet = Set.Icc (0 : ℝ) 1 := by
  ext x
  refine ⟨fun ⟨b, hb, hx⟩ ↦ hx ▸ ⟨unitEval_nonneg b, unitEval_le_one hb⟩,
    fun ⟨h0, h1⟩ ↦ exists_isAdmissibleUnitSeq_unitEval h0 h1⟩

/-- The two affine contraction branches of the unit-interval base-`φ` iterated function system:
`unitBranch 0 x = φ⁻¹ * x` and `unitBranch 1 x = φ⁻¹ + φ⁻² * x`. -/
noncomputable def unitBranch (d : Fin 2) (x : ℝ) : ℝ :=
  if d = 0 then Real.goldenRatio⁻¹ * x
  else Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) * x

/-- Definitional equality for `PaperLib.BasePhi.unitBranch`. -/
lemma unitBranch_def (d : Fin 2) (x : ℝ) :
    unitBranch d x = if d = 0 then Real.goldenRatio⁻¹ * x
      else Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) * x := by
  rfl

/-- Evaluation of `PaperLib.BasePhi.unitBranch` at branch `0`. -/
@[simp, grind =]
lemma unitBranch_zero (x : ℝ) : unitBranch 0 x = Real.goldenRatio⁻¹ * x := by
  rw [unitBranch_def, ite_eq_left_iff]
  intro h; exact (h rfl).elim

/-- Evaluation of `PaperLib.BasePhi.unitBranch` at branch `1`. -/
@[simp, grind =]
lemma unitBranch_one (x : ℝ) :
    unitBranch 1 x = Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) * x := by
  rw [unitBranch_def, ite_eq_right_iff]
  intro h; exact absurd h (by decide)

/-- The self-similar iterated function system `Fin 2 → ℝ → ℝ` on `[0, 1]` corresponding to
`b 0 = 0` and `b 0 = 1`. -/
noncomputable def unitBranchIFS : Fin 2 → ℝ → ℝ :=
  unitBranch

/-- Definitional equality for `PaperLib.BasePhi.unitBranchIFS`. -/
lemma unitBranchIFS_def : unitBranchIFS = unitBranch := by
  rfl

/-- Evaluation of `PaperLib.BasePhi.unitBranchIFS`. -/
@[simp, grind =]
lemma unitBranchIFS_apply (d : Fin 2) (x : ℝ) : unitBranchIFS d x = unitBranch d x := by
  rfl

private lemma goldenRatio_inv_add_neg_two :
    Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) = 1 := by
  have h := one_sub_goldenRatio_zpow_neg_two
  linarith

/-- Self-similar image of the zero branch: `unitBranch 0 '' unitSet = [0, φ⁻¹]`. -/
theorem unitSet_zeroBranch_eq :
    unitBranch 0 '' unitSet = Set.Icc (0 : ℝ) Real.goldenRatio⁻¹ := by
  rw [unitSet_eq_Icc]
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    rw [unitBranch_zero]
    have hpos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
    exact ⟨mul_nonneg hpos.le hx0, mul_le_of_le_one_right hpos.le hx1⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨Real.goldenRatio * y, ⟨mul_nonneg Real.goldenRatio_pos.le hy0, ?_⟩, ?_⟩
    · calc
        Real.goldenRatio * y ≤ Real.goldenRatio * Real.goldenRatio⁻¹ :=
          mul_le_mul_of_nonneg_left hy1 Real.goldenRatio_pos.le
        _ = 1 := mul_inv_cancel₀ Real.goldenRatio_ne_zero
    · rw [unitBranch_zero, ← mul_assoc, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_mul]

/-- Self-similar image of the one branch: `unitBranch 1 '' unitSet = [φ⁻¹, 1]`. -/
theorem unitSet_oneBranch_eq :
    unitBranch 1 '' unitSet = Set.Icc Real.goldenRatio⁻¹ 1 := by
  rw [unitSet_eq_Icc]
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    rw [unitBranch_one]
    have hpos2 : 0 ≤ Real.goldenRatio ^ (-2 : ℤ) := zpow_nonneg Real.goldenRatio_pos.le (-2)
    refine ⟨by linarith [mul_nonneg hpos2 hx0], ?_⟩
    calc
      Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) * x
        ≤ Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) * 1 := by gcongr
      _ = 1 := by rw [mul_one, goldenRatio_inv_add_neg_two]
  · rintro ⟨hy0, hy1⟩
    refine ⟨Real.goldenRatio ^ 2 * (y - Real.goldenRatio⁻¹), ⟨?_, ?_⟩, ?_⟩
    · exact mul_nonneg (pow_nonneg Real.goldenRatio_pos.le 2) (sub_nonneg.mpr hy0)
    · have hinv : Real.goldenRatio ^ 2 * (1 - Real.goldenRatio⁻¹) = 1 := by
        have h : Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹ = 1 := by
          simpa [zpow_neg, zpow_natCast] using goldenRatio_inv_add_neg_two
        have h2 : (Real.goldenRatio ^ 2)⁻¹ = 1 - Real.goldenRatio⁻¹ := by linarith
        rw [← h2]
        exact mul_inv_cancel₀ (pow_ne_zero 2 Real.goldenRatio_ne_zero)
      calc
        Real.goldenRatio ^ 2 * (y - Real.goldenRatio⁻¹)
          ≤ Real.goldenRatio ^ 2 * (1 - Real.goldenRatio⁻¹) := by gcongr
        _ = 1 := hinv
    · rw [unitBranch_one, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 Real.goldenRatio_ne_zero), one_mul]
      ring

/-- Self-similar decomposition `unitSet = unitBranch 0 '' unitSet ∪ unitBranch 1 '' unitSet`. -/
theorem unitSet_eq_union_branches :
    unitSet = (unitBranch 0 '' unitSet) ∪ (unitBranch 1 '' unitSet) := by
  rw [unitSet_zeroBranch_eq, unitSet_oneBranch_eq, unitSet_eq_Icc]
  ext x
  simp only [Set.mem_Icc, Set.mem_union]
  have hpos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hlt : Real.goldenRatio⁻¹ < 1 := goldenRatio_inv_lt_one
  constructor
  · intro ⟨h0, h1⟩
    rcases le_total x Real.goldenRatio⁻¹ with hle | hge
    · exact Or.inl ⟨h0, hle⟩
    · exact Or.inr ⟨hge, h1⟩
  · rintro (⟨h0, hle⟩ | ⟨hge, h1⟩)
    · exact ⟨h0, hle.trans hlt.le⟩
    · exact ⟨hpos.le.trans hge, h1⟩

/-- The two branches `unitBranch 0 '' unitSet` and `unitBranch 1 '' unitSet` intersect precisely at
the single boundary point `φ⁻¹`. -/
theorem unitSet_branches_inter :
    (unitBranch 0 '' unitSet) ∩ (unitBranch 1 '' unitSet) = {Real.goldenRatio⁻¹} := by
  rw [unitSet_zeroBranch_eq, unitSet_oneBranch_eq, Set.Icc_inter_Icc, max_eq_right
    (inv_nonneg.mpr Real.goldenRatio_pos.le), min_eq_left goldenRatio_inv_lt_one.le, Set.Icc_self]

/-- The golden-ratio unit-interval IFS `unitBranchIFS` is hyperbolic with contraction factor
`φ⁻¹ < 1`. -/
theorem isHyperbolicIFSWith_unitBranchIFS :
    Dynamics.IsHyperbolicIFSWith
      ⟨Real.goldenRatio⁻¹, inv_nonneg.mpr Real.goldenRatio_pos.le⟩ unitBranchIFS := by
  refine ⟨Subtype.mk_lt_mk.mpr goldenRatio_inv_lt_one, fun d ↦ LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · simp only [unitBranchIFS_apply, unitBranch_zero, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le)]
    exact le_rfl
  · simp only [unitBranchIFS_apply, unitBranch_one, Real.dist_eq]
    have hsub : Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) * x -
        (Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) * y) =
        Real.goldenRatio ^ (-2 : ℤ) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (zpow_nonneg Real.goldenRatio_pos.le (-2))]
    have hle : Real.goldenRatio ^ (-2 : ℤ) ≤ Real.goldenRatio⁻¹ := by
      rw [← zpow_neg_one]
      exact (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- `PaperLib.BasePhi.unitBranchIFS` satisfies the Open Set Condition on `ℝ`, witnessed by
`(0, 1)`. -/
theorem satisfiesOSC_unitBranchIFS : Dynamics.SatisfiesOSC unitBranchIFS := by
  refine ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo, Metric.isBounded_Ioo 0 1,
    Set.nonempty_Ioo.mpr zero_lt_one, ?_, ?_⟩
  · intro d
    rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · simp only [unitBranchIFS_apply, unitBranch_zero, Set.mem_Ioo]
      have hpos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
      exact ⟨mul_pos hpos hx0, (mul_lt_of_lt_one_right hpos hx1).trans goldenRatio_inv_lt_one⟩
    · simp only [unitBranchIFS_apply, unitBranch_one, Set.mem_Ioo]
      have hpos2 : 0 < Real.goldenRatio ^ (-2 : ℤ) := zpow_pos Real.goldenRatio_pos (-2)
      refine ⟨by linarith [mul_pos hpos2 hx0, inv_pos.mpr Real.goldenRatio_pos], ?_⟩
      calc
        Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) * x
          < Real.goldenRatio⁻¹ + Real.goldenRatio ^ (-2 : ℤ) * 1 := by gcongr
        _ = 1 := by rw [mul_one, goldenRatio_inv_add_neg_two]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hy0 : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact hij rfl
    · have h1 : unitBranchIFS 0 x < Real.goldenRatio⁻¹ := by
        simp only [unitBranchIFS_apply, unitBranch_zero]
        exact mul_lt_of_lt_one_right (inv_pos.mpr Real.goldenRatio_pos) hx1
      have h2 : Real.goldenRatio⁻¹ < unitBranchIFS 1 y := by
        simp only [unitBranchIFS_apply, unitBranch_one]
        linarith [mul_pos (zpow_pos Real.goldenRatio_pos (-2 : ℤ)) hy0]
      linarith
    · have h1 : unitBranchIFS 1 x > Real.goldenRatio⁻¹ := by
        simp only [unitBranchIFS_apply, unitBranch_one]
        linarith [mul_pos (zpow_pos Real.goldenRatio_pos (-2 : ℤ)) hx0]
      have h2 : Real.goldenRatio⁻¹ > unitBranchIFS 0 y := by
        simp only [unitBranchIFS_apply, unitBranch_zero]
        exact mul_lt_of_lt_one_right (inv_pos.mpr Real.goldenRatio_pos) hy1
      linarith
    · exact hij rfl

/-- The unique Hutchinson attractor of `PaperLib.BasePhi.unitBranchIFS` is `[0, 1]`. -/
theorem attractor_unitBranchIFS :
    (isHyperbolicIFSWith_unitBranchIFS.isHyperbolicIFS.attractor : Set ℝ) = Set.Icc (0 : ℝ) 1 := by
  let B : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨Set.Icc (0 : ℝ) 1, isCompact_Icc⟩, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  have hB_coe : (B : Set ℝ) = Set.Icc (0 : ℝ) 1 := rfl
  have hB : (⋃ i : Fin 2, unitBranchIFS i '' (B : Set ℝ)) = (B : Set ℝ) := by
    have h01 : (⋃ i : Fin 2, unitBranchIFS i '' (B : Set ℝ)) =
        (unitBranch 0 '' Set.Icc 0 1) ∪ (unitBranch 1 '' Set.Icc 0 1) := by
      ext x
      simp only [Set.mem_iUnion, Fin.exists_fin_two, unitBranchIFS_apply, hB_coe, Set.mem_union]
    rw [h01, hB_coe, ← unitSet_eq_Icc, ← unitSet_eq_union_branches]
  have heq := Dynamics.eq_attractor_of_iUnion_image_eq
    isHyperbolicIFSWith_unitBranchIFS.isHyperbolicIFS hB
  exact (congr_arg SetLike.coe heq).symm.trans hB_coe

/-! ### Density of Fibonacci-denominator rationals in `[0, 1]` -/

/-- The set of rational numbers `N / F_n ∈ [0, 1]` with Fibonacci denominator `F_n > 0`. -/
def fibUnitRationals : Set ℝ :=
  { x : ℝ | ∃ n N : ℕ, 0 < Nat.fib n ∧ N ≤ Nat.fib n ∧ x = (N : ℝ) / Nat.fib n }

/-- Definitional equality for `PaperLib.BasePhi.fibUnitRationals`. -/
lemma fibUnitRationals_def :
    fibUnitRationals =
      { x : ℝ | ∃ n N : ℕ, 0 < Nat.fib n ∧ N ≤ Nat.fib n ∧ x = (N : ℝ) / Nat.fib n } := by
  rfl

/-- Membership characterization for `PaperLib.BasePhi.fibUnitRationals`. -/
@[grind =]
lemma mem_fibUnitRationals_iff {x : ℝ} :
    x ∈ fibUnitRationals ↔
      ∃ n N : ℕ, 0 < Nat.fib n ∧ N ≤ Nat.fib n ∧ x = (N : ℝ) / Nat.fib n := by
  rfl

private lemma fib_ge_self (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · have h1 := ih (m + 1) (by omega)
      have hadd : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      have hpos : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
      have h2 : m + 1 ≤ Nat.fib (m + 2) := h1
      change m + 2 ≤ Nat.fib (m + 3)
      omega

/-- The closure of `PaperLib.BasePhi.fibUnitRationals` is the entire closed unit interval
`[0, 1]`. -/
theorem closure_fibUnitRationals : closure fibUnitRationals = Set.Icc (0 : ℝ) 1 := by
  have hsub : fibUnitRationals ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨n, N, hpos, hle, rfl⟩
    refine ⟨by positivity, ?_⟩
    exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr hle)
  apply Set.Subset.antisymm
  · exact isClosed_Icc.closure_subset_iff.mpr hsub
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * ε))
    let m : ℕ := n + 1
    have hm_pos : 0 < Nat.fib m := Nat.fib_pos.mpr (Nat.succ_pos n)
    have hfib_gt : 1 / (2 * ε) < (Nat.fib m : ℝ) := by
      have hle : (n : ℝ) ≤ (Nat.fib m : ℝ) := by exact_mod_cast fib_ge_self n
      linarith
    have hfib_pos : (0 : ℝ) < (Nat.fib m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hstep : 1 / (Nat.fib m : ℝ) < 2 * ε := by
      rw [div_lt_iff₀ hfib_pos]
      rw [div_lt_iff₀ (by positivity)] at hfib_gt
      linarith
    let N : ℕ := ⌊x * (Nat.fib m : ℝ) + 1 / 2⌋₊
    have hN_le : N ≤ Nat.fib m := by
      have h1 : x * (Nat.fib m : ℝ) + 1 / 2 < ((Nat.fib m + 1 : ℕ) : ℝ) := by
        have hxm : x * (Nat.fib m : ℝ) ≤ (Nat.fib m : ℝ) :=
          mul_le_of_le_one_left hfib_pos.le hx.2
        push_cast
        linarith
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (Nat.succ_ne_zero _)).mpr h1)
    refine ⟨(N : ℝ) / Nat.fib m, ⟨m, N, hm_pos, hN_le, rfl⟩, ?_⟩
    have hlow : x * (Nat.fib m : ℝ) + 1 / 2 - 1 < (N : ℝ) :=
      Nat.sub_one_lt_floor (x * (Nat.fib m : ℝ) + 1 / 2)
    have hhigh : (N : ℝ) ≤ x * (Nat.fib m : ℝ) + 1 / 2 :=
      Nat.floor_le (by linarith [mul_nonneg hx.1 hfib_pos.le])
    have habs : |x * (Nat.fib m : ℝ) - (N : ℝ)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    have hsub_eq : x - (N : ℝ) / (Nat.fib m : ℝ) =
        (x * (Nat.fib m : ℝ) - (N : ℝ)) / (Nat.fib m : ℝ) := by
      field_simp [hfib_pos.ne']
    have hdiv_le : |x - (N : ℝ) / (Nat.fib m : ℝ)| ≤ (1 / 2) / (Nat.fib m : ℝ) := by
      rw [hsub_eq, abs_div, abs_of_pos hfib_pos]
      exact div_le_div_of_nonneg_right habs hfib_pos.le
    have hhalf : (1 / 2) / (Nat.fib m : ℝ) < ε := by
      have : (1 / 2) / (Nat.fib m : ℝ) = (1 / (Nat.fib m : ℝ)) / 2 := by ring
      linarith
    exact hdiv_le.trans_lt hhalf

end PaperLib.BasePhi
