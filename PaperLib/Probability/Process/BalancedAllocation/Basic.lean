module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Allocation Processes: Load Vectors, Gap, and Prefix Majorization

Foundational definitions and general theory for sequential balls-into-bins allocation processes
on `n` bins over a filtered probability space `(Ω, ℱ, μ)`.

## Main declarations

- `ProbabilityTheory.BalancedAllocation.loadVec`: cumulative bin load vector after `t` allocations.
- `ProbabilityTheory.BalancedAllocation.normalizedLoad`: centered load vector `x_i - t / n`.
- `ProbabilityTheory.BalancedAllocation.rankPerm`: descending-load bin permutation.
- `ProbabilityTheory.BalancedAllocation.sortedNormalizedLoad`: non-increasingly sorted normalized
  load vector `y_1 ≥ ⋯ ≥ y_n`.
- `ProbabilityTheory.BalancedAllocation.gap`: maximum normalized load `max_i x_i - t / n`.
- `ProbabilityTheory.BalancedAllocation.overloadedBins` and
  `ProbabilityTheory.BalancedAllocation.underloadedBins`: index sets `{i | y_i ≥ 0}` and
  `{i | y_i < 0}`.
- `ProbabilityTheory.BalancedAllocation.stepDiff` and
  `ProbabilityTheory.BalancedAllocation.posPart`: discrete step increment `X_{t+1} - X_t` and
  positive part `max u 0`.
- `ProbabilityTheory.BalancedAllocation.IsProbAllocVec`,
  `ProbabilityTheory.BalancedAllocation.oneChoiceProbVec`,
  `ProbabilityTheory.BalancedAllocation.twoChoiceProbVec`: probability allocation vectors and the
  canonical one-choice and two-choice distributions.
- `ProbabilityTheory.BalancedAllocation.PrefixMajorizes`: prefix-sum majorization on `Fin n → ℝ`,
  its equivalence with `TauCeti.MajorizedBy` on antitone equal-sum vectors, Abel summation
  (`prefixMajorizes_sum_mul_le`), and mass-transfer monotonicity (`prefixMajorizes_shift_left`).
- `ProbabilityTheory.BalancedAllocation.AllocationProcess` and
  `ProbabilityTheory.BalancedAllocation.HasProbAllocVec`: adapted sequential allocation processes
  and their one-step conditional expectation formula (`HasProbAllocVec.condExp_apply`).
-/

open MeasureTheory Finset

namespace ProbabilityTheory.BalancedAllocation

noncomputable section

public section

/-! ### Step differences and positive part -/

/-- One-step forward difference `X (t + 1) ω - X t ω` of a discrete-time process. -/
def stepDiff {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  X (t + 1) ω - X t ω

theorem stepDiff_def {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    stepDiff X t ω = X (t + 1) ω - X t ω := by rfl

@[simp]
theorem stepDiff_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    stepDiff X t ω = X (t + 1) ω - X t ω := by rfl

/-- Telescoping sum of one-step forward differences over `[t₀, t₁)`. -/
theorem sum_stepDiff {Ω : Type*} (X : ℕ → Ω → ℝ) {t₀ t₁ : ℕ} (h : t₀ ≤ t₁) (ω : Ω) :
    ∑ s ∈ Ico t₀ t₁, stepDiff X s ω = X t₁ ω - X t₀ ω := by
  simp only [stepDiff_apply]
  exact Finset.sum_Ico_sub (fun s ↦ X s ω) h

/-- Positive part `u⁺ = max u 0` of a real number. -/
def posPart (u : ℝ) : ℝ := max u 0

theorem posPart_def (u : ℝ) : posPart u = max u 0 := by rfl

@[simp]
theorem posPart_nonneg (u : ℝ) : 0 ≤ posPart u := le_max_right u 0

theorem le_posPart (u : ℝ) : u ≤ posPart u := le_max_left u 0

@[simp]
theorem posPart_eq_self {u : ℝ} (hu : 0 ≤ u) : posPart u = u := max_eq_left hu

@[simp]
theorem posPart_eq_zero {u : ℝ} (hu : u ≤ 0) : posPart u = 0 := max_eq_right hu

theorem posPart_mono : Monotone posPart := fun _ _ h ↦ max_le_max_right 0 h

theorem posPart_add_le (u v : ℝ) : posPart (u + v) ≤ posPart u + posPart v := by
  unfold posPart
  exact max_le (add_le_add (le_max_left u 0) (le_max_left v 0))
    (add_nonneg (le_max_right u 0) (le_max_right v 0))

theorem abs_posPart_sub_posPart_le (u v : ℝ) : |posPart u - posPart v| ≤ |u - v| :=
  abs_max_sub_max_le_abs u v 0

/-! ### Load vectors, normalized loads, and gap -/

/-- Cumulative bin load vector after `t` sequential allocations given bin-choice sequence
`ballBin`. Entry `i` counts how many steps `s < t` allocated a ball to bin `i`. -/
def loadVec {Ω : Type*} {n : ℕ} (ballBin : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) (i : Fin n) : ℕ :=
  ((Finset.range t).filter (fun s ↦ ballBin s ω = i)).card

theorem loadVec_def {Ω : Type*} {n : ℕ} (ballBin : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) (i : Fin n) :
    loadVec ballBin t ω i = ((Finset.range t).filter (fun s ↦ ballBin s ω = i)).card := by rfl

@[simp]
theorem loadVec_zero {Ω : Type*} {n : ℕ} (ballBin : ℕ → Ω → Fin n) (ω : Ω) (i : Fin n) :
    loadVec ballBin 0 ω i = 0 := by
  simp [loadVec]

theorem loadVec_succ {Ω : Type*} {n : ℕ} (ballBin : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) (i : Fin n) :
    loadVec ballBin (t + 1) ω i = loadVec ballBin t ω i + if ballBin t ω = i then 1 else 0 := by
  simp only [loadVec, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem loadVec_succ_eq_update {Ω : Type*} {n : ℕ} (ballBin : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) :
    loadVec ballBin (t + 1) ω =
      Function.update (loadVec ballBin t ω) (ballBin t ω)
        (loadVec ballBin t ω (ballBin t ω) + 1) := by
  ext i
  rw [loadVec_succ]
  by_cases h : i = ballBin t ω
  · subst h; simp
  · simp [Function.update_of_ne h, Ne.symm h]

/-- Total number of balls across all `n` bins after `t` steps equals `t`. -/
@[simp]
theorem sum_loadVec {Ω : Type*} {n : ℕ} (ballBin : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) :
    ∑ i : Fin n, loadVec ballBin t ω i = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp_rw [loadVec_succ, Finset.sum_add_distrib, ih]
    simp

/-- Bin loads are monotonically non-decreasing in the time step. -/
theorem loadVec_mono {Ω : Type*} {n : ℕ} (ballBin : ℕ → Ω → Fin n) (ω : Ω) (i : Fin n) :
    Monotone (fun t ↦ loadVec ballBin t ω i) := by
  intro s t hst
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hst))

/-- Over any time interval `[s, t]`, a bin's load increases by at most `t - s`. -/
theorem loadVec_sub_le {Ω : Type*} {n : ℕ} (ballBin : ℕ → Ω → Fin n) {s t : ℕ}
    (hst : s ≤ t) (ω : Ω) (i : Fin n) :
    loadVec ballBin t ω i - loadVec ballBin s ω i ≤ t - s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hle : loadVec ballBin (s + d) ω i ≤ loadVec ballBin s ω i + d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, loadVec_succ]
      split_ifs <;> omega
  omega

/-- Centered (normalized) load vector `x_i - t / n` after `t` allocations into `n` bins. -/
def normalizedLoad {n : ℕ} (x : Fin n → ℕ) (t : ℕ) (i : Fin n) : ℝ :=
  (x i : ℝ) - (t : ℝ) / (n : ℝ)

theorem normalizedLoad_def {n : ℕ} (x : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    normalizedLoad x t i = (x i : ℝ) - (t : ℝ) / (n : ℝ) := by rfl

@[simp]
theorem normalizedLoad_apply {n : ℕ} (x : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    normalizedLoad x t i = (x i : ℝ) - (t : ℝ) / (n : ℝ) := by rfl

theorem normalizedLoad_zero {n : ℕ} (i : Fin n) :
    normalizedLoad (0 : Fin n → ℕ) 0 i = 0 := by
  simp [normalizedLoad]

/-- If the bin loads sum to `t` and `0 < n`, the normalized loads sum to `0`. -/
theorem sum_normalizedLoad {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ} {t : ℕ}
    (hsum : ∑ i, x i = t) :
    ∑ i, normalizedLoad x t i = 0 := by
  simp only [normalizedLoad, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hcast : (∑ i : Fin n, (x i : ℝ)) = (t : ℝ) := by
    exact_mod_cast hsum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [hcast, mul_div_cancel₀ _ hn0, sub_self]

/-- Canonical permutation ordering the bins in non-increasing order of load. -/
def rankPerm {n : ℕ} (x : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Tuple.sortDesc (fun i ↦ (x i : ℝ))

theorem rankPerm_def {n : ℕ} (x : Fin n → ℕ) :
    rankPerm x = Tuple.sortDesc (fun i ↦ (x i : ℝ)) := by rfl

/-- The loads ordered by `rankPerm x` are non-increasing. -/
theorem antitone_comp_rankPerm {n : ℕ} (x : Fin n → ℕ) :
    Antitone (fun i ↦ (x (rankPerm x i) : ℝ)) :=
  Tuple.antitone_sortDesc (fun i ↦ (x i : ℝ))

/-- Non-increasingly sorted normalized load vector `y_1 ≥ y_2 ≥ ⋯ ≥ y_n`. -/
def sortedNormalizedLoad {n : ℕ} (x : Fin n → ℕ) (t : ℕ) : Fin n → ℝ :=
  TauCeti.decSort (normalizedLoad x t)

theorem sortedNormalizedLoad_def {n : ℕ} (x : Fin n → ℕ) (t : ℕ) :
    sortedNormalizedLoad x t = TauCeti.decSort (normalizedLoad x t) := by rfl

theorem sortedNormalizedLoad_antitone {n : ℕ} (x : Fin n → ℕ) (t : ℕ) :
    Antitone (sortedNormalizedLoad x t) :=
  TauCeti.decSort_antitone (normalizedLoad x t)

/-- Sorting the normalized loads agrees with applying `rankPerm x` and subtracting `t / n`. -/
theorem sortedNormalizedLoad_eq_comp_rankPerm {n : ℕ} (x : Fin n → ℕ) (t : ℕ) :
    sortedNormalizedLoad x t = normalizedLoad x t ∘ rankPerm x := by
  rw [sortedNormalizedLoad_def, TauCeti.decSort_eq_comp_sortDesc]
  have hmono : Monotone (fun r : ℝ ↦ r - (t : ℝ) / (n : ℝ)) :=
    fun _ _ h ↦ sub_le_sub_right h _
  have heq : normalizedLoad x t = (fun r : ℝ ↦ r - (t : ℝ) / (n : ℝ)) ∘ (fun i ↦ (x i : ℝ)) := rfl
  rw [heq, ← TauCeti.decSort_eq_comp_sortDesc, TauCeti.decSort_comp_monotone hmono,
    TauCeti.decSort_eq_comp_sortDesc]
  rfl

/-- Sum of sorted normalized loads equals `0` whenever `∑ i, x i = t` and `0 < n`. -/
theorem sum_sortedNormalizedLoad {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ} {t : ℕ}
    (hsum : ∑ i, x i = t) :
    ∑ i, sortedNormalizedLoad x t i = 0 := by
  rw [sortedNormalizedLoad_def, TauCeti.sum_decSort, sum_normalizedLoad hn hsum]

/-- The gap `max_{i ∈ [n]} x_i - t / n` between the maximum load and the average load `t / n`
(defined as `0` in the degenerate `n = 0` case). -/
def gap {n : ℕ} (x : Fin n → ℕ) (t : ℕ) : ℝ :=
  if h : 0 < n then sortedNormalizedLoad x t ⟨0, h⟩ else 0

theorem gap_def {n : ℕ} (x : Fin n → ℕ) (t : ℕ) :
    gap x t = if h : 0 < n then sortedNormalizedLoad x t ⟨0, h⟩ else 0 := by rfl

theorem gap_eq_sortedNormalizedLoad_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (t : ℕ) :
    gap x t = sortedNormalizedLoad x t ⟨0, hn⟩ := by
  simp [gap, hn]

/-- Every bin's normalized load is bounded above by the gap. -/
theorem normalizedLoad_le_gap {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    normalizedLoad x t i ≤ gap x t := by
  rw [gap_eq_sortedNormalizedLoad_zero hn, sortedNormalizedLoad_def]
  exact TauCeti.le_decSort_zero (normalizedLoad x t) hn i

/-- Every sorted normalized load entry is bounded above by the gap. -/
theorem sortedNormalizedLoad_le_gap {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (t : ℕ) (i : Fin n) :
    sortedNormalizedLoad x t i ≤ gap x t := by
  rw [gap_eq_sortedNormalizedLoad_zero hn]
  exact sortedNormalizedLoad_antitone x t (Nat.zero_le (i : ℕ))

/-- The gap attains the maximum normalized load at some bin. -/
theorem exists_normalizedLoad_eq_gap {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (t : ℕ) :
    ∃ i : Fin n, normalizedLoad x t i = gap x t := by
  refine ⟨rankPerm x ⟨0, hn⟩, ?_⟩
  rw [gap_eq_sortedNormalizedLoad_zero hn, sortedNormalizedLoad_eq_comp_rankPerm]
  rfl

/-- Gap equals the `Finset.sup'` of normalized loads when `0 < n`. -/
theorem gap_eq_sup' {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (t : ℕ) :
    gap x t = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (normalizedLoad x t) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_normalizedLoad_eq_gap hn x t
    rw [← hi]
    exact Finset.le_sup' (normalizedLoad x t) (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ (fun i _ ↦ normalizedLoad_le_gap hn x t i)

/-- The gap is nonnegative whenever `∑ i, x i = t` and `0 < n`. -/
theorem gap_nonneg {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ} {t : ℕ} (hsum : ∑ i, x i = t) :
    0 ≤ gap x t := by
  by_contra hlt
  push Not at hlt
  have hsum_neg : ∑ i : Fin n, normalizedLoad x t i < 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_neg (fun i _ ↦ lt_of_le_of_lt (normalizedLoad_le_gap hn x t i) hlt)
      Finset.univ_nonempty
  linarith [sum_normalizedLoad hn hsum]

@[simp]
theorem gap_zero {n : ℕ} : gap (0 : Fin n → ℕ) 0 = 0 := by
  by_cases hn : 0 < n
  · rw [gap_eq_sortedNormalizedLoad_zero hn, sortedNormalizedLoad_eq_comp_rankPerm]
    simp
  · simp [gap, hn]

/-- Adding one ball to any bin `b` changes the gap by at most `1` in either direction. -/
theorem abs_gap_update_sub_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (t : ℕ) (b : Fin n) :
    |gap (Function.update x b (x b + 1)) (t + 1) - gap x t| ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact hn1
  have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
  rw [abs_le]
  constructor
  · obtain ⟨i, hi⟩ := exists_normalizedLoad_eq_gap hn x t
    have hle := normalizedLoad_le_gap hn (Function.update x b (x b + 1)) (t + 1) i
    simp only [normalizedLoad_apply] at hi hle
    have hxi : (x i : ℝ) ≤ (Function.update x b (x b + 1) i : ℝ) := by
      by_cases hbi : i = b
      · subst hbi; simp
      · simp [Function.update_of_ne hbi]
    have hdiv : ((t + 1 : ℕ) : ℝ) / (n : ℝ) = (t : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
      push_cast; ring
    linarith
  · obtain ⟨i, hi⟩ := exists_normalizedLoad_eq_gap hn (Function.update x b (x b + 1)) (t + 1)
    have hle := normalizedLoad_le_gap hn x t i
    simp only [normalizedLoad_apply] at hi hle
    have hxi : (Function.update x b (x b + 1) i : ℝ) ≤ (x i : ℝ) + 1 := by
      by_cases hbi : i = b
      · subst hbi; simp
      · simp [Function.update_of_ne hbi]
    have hdiv : ((t + 1 : ℕ) : ℝ) / (n : ℝ) = (t : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
      push_cast; ring
    linarith

/-! ### Overloaded and underloaded bins -/

/-- Set `B_+ = {i ∈ Fin n | y_i ≥ 0}` of overloaded bins. -/
def overloadedBins {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ 0 ≤ y i)

/-- Set `B_- = {i ∈ Fin n | y_i < 0}` of underloaded bins. -/
def underloadedBins {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ y i < 0)

theorem overloadedBins_def {n : ℕ} (y : Fin n → ℝ) :
    overloadedBins y = Finset.univ.filter (fun i ↦ 0 ≤ y i) := by rfl

theorem underloadedBins_def {n : ℕ} (y : Fin n → ℝ) :
    underloadedBins y = Finset.univ.filter (fun i ↦ y i < 0) := by rfl

@[simp]
theorem mem_overloadedBins {n : ℕ} {y : Fin n → ℝ} {i : Fin n} :
    i ∈ overloadedBins y ↔ 0 ≤ y i := by
  simp [overloadedBins]

@[simp]
theorem mem_underloadedBins {n : ℕ} {y : Fin n → ℝ} {i : Fin n} :
    i ∈ underloadedBins y ↔ y i < 0 := by
  simp [underloadedBins]

theorem disjoint_overloadedBins_underloadedBins {n : ℕ} (y : Fin n → ℝ) :
    Disjoint (overloadedBins y) (underloadedBins y) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [mem_overloadedBins, mem_underloadedBins] at hi₁ hi₂
  linarith

theorem overloadedBins_union_underloadedBins {n : ℕ} (y : Fin n → ℝ) :
    overloadedBins y ∪ underloadedBins y = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_overloadedBins, mem_underloadedBins, Finset.mem_univ, iff_true]
  exact le_or_gt 0 (y i)

theorem card_overloadedBins_add_card_underloadedBins {n : ℕ} (y : Fin n → ℝ) :
    (overloadedBins y).card + (underloadedBins y).card = n := by
  rw [← Finset.card_union_of_disjoint (disjoint_overloadedBins_underloadedBins y),
    overloadedBins_union_underloadedBins, Finset.card_univ, Fintype.card_fin]

/-- Splitting any sum over `Fin n` into overloaded and underloaded bins. -/
theorem sum_eq_sum_overloadedBins_add_sum_underloadedBins {n : ℕ} (y : Fin n → ℝ)
    (f : Fin n → ℝ) :
    ∑ i, f i = ∑ i ∈ overloadedBins y, f i + ∑ i ∈ underloadedBins y, f i := by
  rw [← Finset.sum_union (disjoint_overloadedBins_underloadedBins y),
    overloadedBins_union_underloadedBins]

/-- For any zero-sum vector `y`, the sum over overloaded bins equals the negative of the sum over
underloaded bins. -/
theorem sum_overloadedBins_eq_neg_sum_underloadedBins {n : ℕ} {y : Fin n → ℝ}
    (hsum : ∑ i, y i = 0) :
    ∑ i ∈ overloadedBins y, y i = -(∑ i ∈ underloadedBins y, y i) := by
  have h := sum_eq_sum_overloadedBins_add_sum_underloadedBins y y
  linarith

/-- For any zero-sum vector `y`, twice the sum of overloaded entries equals `∑ i, |y i|`. -/
theorem two_mul_sum_overloadedBins_eq_sum_abs {n : ℕ} {y : Fin n → ℝ}
    (hsum : ∑ i, y i = 0) :
    2 * ∑ i ∈ overloadedBins y, y i = ∑ i, |y i| := by
  rw [sum_eq_sum_overloadedBins_add_sum_underloadedBins y (fun i ↦ |y i|)]
  have h1 : ∑ i ∈ overloadedBins y, |y i| = ∑ i ∈ overloadedBins y, y i := by
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    exact abs_of_nonneg (mem_overloadedBins.mp hi)
  have h2 : ∑ i ∈ underloadedBins y, |y i| = -(∑ i ∈ underloadedBins y, y i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    exact abs_of_neg (mem_underloadedBins.mp hi)
  rw [h1, h2, ← sum_overloadedBins_eq_neg_sum_underloadedBins hsum]
  ring

/-! ### Probability allocation vectors and prefix majorization -/

/-- A vector `r : Fin n → ℝ` is a probability allocation vector if its entries are nonnegative
and sum to `1`. -/
def IsProbAllocVec {n : ℕ} (r : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1

theorem isProbAllocVec_def {n : ℕ} (r : Fin n → ℝ) :
    IsProbAllocVec r ↔ (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1 := Iff.rfl

@[simp]
theorem isProbAllocVec_iff {n : ℕ} (r : Fin n → ℝ) :
    IsProbAllocVec r ↔ (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1 := Iff.rfl

/-- Uniform probability allocation vector `(1/n, ..., 1/n)` of the one-choice process. -/
def oneChoiceProbVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)

theorem oneChoiceProbVec_def (n : ℕ) : oneChoiceProbVec n = fun _ ↦ 1 / (n : ℝ) := by rfl

@[simp]
theorem oneChoiceProbVec_apply (n : ℕ) (i : Fin n) : oneChoiceProbVec n i = 1 / (n : ℝ) := by rfl

theorem isProbAllocVec_oneChoice {n : ℕ} (hn : 0 < n) :
    IsProbAllocVec (oneChoiceProbVec n) := by
  refine ⟨fun i ↦ by rw [oneChoiceProbVec_apply]; positivity, ?_⟩
  simp only [oneChoiceProbVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn0]

/-- Probability allocation vector `p_i = (2i + 1) / n^2` (`0 ≤ i < n`, corresponding to
`(2j - 1) / n^2` for 1-indexed `j = i + 1 ∈ {1, ..., n}`) of the noiseless two-choice process. -/
def twoChoiceProbVec (n : ℕ) : Fin n → ℝ := fun i ↦ (2 * (i : ℝ) + 1) / ((n : ℝ) ^ 2)

theorem twoChoiceProbVec_def (n : ℕ) :
    twoChoiceProbVec n = fun i : Fin n ↦ (2 * (i : ℝ) + 1) / ((n : ℝ) ^ 2) := by rfl

@[simp]
theorem twoChoiceProbVec_apply (n : ℕ) (i : Fin n) :
    twoChoiceProbVec n i = (2 * (i : ℝ) + 1) / ((n : ℝ) ^ 2) := by rfl

/-- The two-choice probability allocation vector is non-decreasing in rank index. -/
theorem twoChoiceProbVec_monotone (n : ℕ) : Monotone (twoChoiceProbVec n) := by
  intro i j hij
  simp only [twoChoiceProbVec_apply]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  linarith

/-- Prefix sum of the first `k` entries of `twoChoiceProbVec n` equals `(min k n)^2 / n^2`. -/
theorem prefixSum_twoChoiceProbVec (n k : ℕ) :
    TauCeti.prefixSum k (twoChoiceProbVec n) = ((min k n : ℕ) : ℝ) ^ 2 / ((n : ℝ) ^ 2) := by
  have heq : twoChoiceProbVec n = fun i : Fin n ↦ (2 * ((i : ℕ) : ℝ) + 1) / ((n : ℝ) ^ 2) := rfl
  rw [heq, TauCeti.prefixSum_eq_sum_range k (fun i : ℕ ↦ (2 * (i : ℝ) + 1) / ((n : ℝ) ^ 2))]
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * (i : ℝ) + 1) = (m : ℝ) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  rw [← Finset.sum_div, hsum]

/-- Prefix sum of the first `k` entries of `oneChoiceProbVec n` equals `(min k n) / n`. -/
theorem prefixSum_oneChoiceProbVec (n k : ℕ) :
    TauCeti.prefixSum k (oneChoiceProbVec n) = ((min k n : ℕ) : ℝ) / (n : ℝ) := by
  have heq : oneChoiceProbVec n = fun i : Fin n ↦ (fun _ : ℕ ↦ 1 / (n : ℝ)) i := rfl
  rw [heq, TauCeti.prefixSum_eq_sum_range k (fun _ : ℕ ↦ 1 / (n : ℝ))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

theorem isProbAllocVec_twoChoice {n : ℕ} (hn : 0 < n) :
    IsProbAllocVec (twoChoiceProbVec n) := by
  refine ⟨fun i ↦ by simp only [twoChoiceProbVec_apply]; positivity, ?_⟩
  have h := prefixSum_twoChoiceProbVec n n
  rw [TauCeti.prefixSum_of_le le_rfl, min_self] at h
  have hn0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  rw [h, div_self hn0]

theorem twoChoiceProbVec_le_two_div {n : ℕ} (i : Fin n) :
    twoChoiceProbVec n i ≤ 2 / (n : ℝ) := by
  simp only [twoChoiceProbVec_apply]
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ i))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hi : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
  nlinarith

/-- Prefix majorization `PrefixMajorizes q r`: for every `k`, the sum of the first `k` entries
of `q` is at least that of `r` (`∑_{j < k} q_j ≥ ∑_{j < k} r_j`). Used for both probability
allocation vectors (in rank order) and non-increasingly sorted load vectors. -/
def PrefixMajorizes {n : ℕ} (q r : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k q

theorem prefixMajorizes_def {n : ℕ} (q r : Fin n → ℝ) :
    PrefixMajorizes q r ↔ ∀ k : ℕ, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k q := Iff.rfl

@[simp]
theorem prefixMajorizes_iff {n : ℕ} (q r : Fin n → ℝ) :
    PrefixMajorizes q r ↔ ∀ k : ℕ, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k q := Iff.rfl

theorem PrefixMajorizes.refl {n : ℕ} (q : Fin n → ℝ) : PrefixMajorizes q q :=
  fun _ ↦ le_rfl

theorem PrefixMajorizes.trans {n : ℕ} {p q r : Fin n → ℝ}
    (hpq : PrefixMajorizes p q) (hqr : PrefixMajorizes q r) : PrefixMajorizes p r :=
  fun k ↦ (hqr k).trans (hpq k)

/-- The one-choice probability vector prefix-majorizes the two-choice probability vector. -/
theorem prefixMajorizes_oneChoice_twoChoice (n : ℕ) :
    PrefixMajorizes (oneChoiceProbVec n) (twoChoiceProbVec n) := by
  intro k
  rw [prefixSum_twoChoiceProbVec, prefixSum_oneChoiceProbVec]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hm : ((min k n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_right k n
    have hm0 : (0 : ℝ) ≤ ((min k n : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    have hsq : ((min k n : ℕ) : ℝ) ^ 2 ≤ ((min k n : ℕ) : ℝ) * (n : ℝ) := by
      nlinarith
    nlinarith

/-- On antitone vectors with equal total sum (such as sorted normalized load vectors),
`PrefixMajorizes y₁ y₂` is equivalent to `TauCeti.MajorizedBy y₂ y₁`. -/
theorem prefixMajorizes_iff_majorizedBy_of_antitone {n : ℕ} {y₁ y₂ : Fin n → ℝ}
    (h₁ : Antitone y₁) (h₂ : Antitone y₂) (hsum : ∑ i, y₂ i = ∑ i, y₁ i) :
    PrefixMajorizes y₁ y₂ ↔ TauCeti.MajorizedBy y₂ y₁ := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff, TauCeti.decSort_eq_self_of_antitone h₁,
    TauCeti.decSort_eq_self_of_antitone h₂, prefixMajorizes_iff]
  exact ⟨fun h ↦ ⟨h, hsum⟩, fun h ↦ h.1⟩

/-- Shifting nonnegative mass `δ ≥ 0` from a heavier-indexed (lighter) bin `j` to a
smaller-indexed (heavier) bin `i ≤ j` produces a prefix-majorizing vector. -/
theorem prefixMajorizes_shift_left {n : ℕ} (r : Fin n → ℝ) {i j : Fin n} (hij : i ≤ j)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    PrefixMajorizes (TauCeti.robinHood r j i δ) r := by
  intro k
  rw [TauCeti.prefixSum_robinHood]
  have hij_val : (i : ℕ) ≤ (j : ℕ) := hij
  split_ifs with hj hi hi
  · linarith
  · omega
  · linarith
  · linarith

/-- Discrete summation by parts (Abel summation) for prefix sums on `Fin n`. -/
theorem sum_mul_eq_prefixSum_mul_sub {n : ℕ} (a c : Fin n → ℝ) :
    ∑ k : Fin n, a k * c k =
      (if h : 0 < n then TauCeti.prefixSum n a * c ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0) +
      ∑ k : Fin n, if hk : (k : ℕ) + 1 < n then
        TauCeti.prefixSum (k + 1) a * (c k - c ⟨(k : ℕ) + 1, hk⟩) else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hinit := ih (Fin.init a) (Fin.init c)
    simp only [Fin.init_def] at hinit
    have h0 : 0 < m + 1 := Nat.succ_pos m
    simp only [h0, ↓reduceDIte, Nat.add_sub_cancel, Fin.val_last, lt_self_iff_false, add_zero]
    have hsum_cast :
        ∑ x : Fin m, (if hk : (x : ℕ) + 1 < m + 1 then
          TauCeti.prefixSum ((x : ℕ) + 1) a * (c x.castSucc - c ⟨(x : ℕ) + 1, hk⟩) else 0) =
        ∑ x : Fin m, (if hk : (x : ℕ) + 1 < m then
          TauCeti.prefixSum ((x : ℕ) + 1) (Fin.init a) *
            (c x.castSucc - c ⟨(x : ℕ) + 1, Nat.lt_succ_of_lt hk⟩) else 0) +
        (if hm : 0 < m then
          TauCeti.prefixSum m (Fin.init a) *
            (c ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm Nat.one_pos)⟩ - c (Fin.last m))
          else 0) := by
      by_cases hm : 0 < m
      · simp only [hm, ↓reduceDIte]
        have hlast_eq : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).castSucc =
            ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm Nat.one_pos)⟩ := rfl
        have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin m)))
          (a := (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m))
          (f := fun x : Fin m ↦ if hk : (x : ℕ) + 1 < m + 1 then
            TauCeti.prefixSum ((x : ℕ) + 1) a * (c x.castSucc - c ⟨(x : ℕ) + 1, hk⟩) else 0)
          (Finset.mem_univ _)
        have hsplit2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin m)))
          (a := (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m))
          (f := fun x : Fin m ↦ if hk : (x : ℕ) + 1 < m then
            TauCeti.prefixSum ((x : ℕ) + 1) (Fin.init a) *
              (c x.castSucc - c ⟨(x : ℕ) + 1, Nat.lt_succ_of_lt hk⟩) else 0)
          (Finset.mem_univ _)
        rw [← hsplit, ← hsplit2]
        have hval : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1 = m := by
          simp; omega
        have hterm1 : (if hk : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1 < m + 1 then
            TauCeti.prefixSum ((⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1) a *
              (c (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).castSucc -
                c ⟨(⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1, hk⟩) else 0) =
            TauCeti.prefixSum m (Fin.init a) *
              (c ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm Nat.one_pos)⟩ - c (Fin.last m)) := by
          have hlt : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1 < m + 1 := by omega
          rw [dite_eq_left hlt]
          have heq_fin : (⟨(⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1, hlt⟩ :
              Fin (m + 1)) = Fin.last m := by
            ext; exact hval
          rw [heq_fin, hval, TauCeti.prefixSum_init le_rfl, hlast_eq]
        have hterm2 : (if hk : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1 < m then
            TauCeti.prefixSum ((⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1) (Fin.init a) *
              (c (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).castSucc -
                c ⟨(⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1,
                  Nat.lt_succ_of_lt hk⟩) else 0) = 0 := by
          have hnot : ¬ ((⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).val + 1 < m) := by omega
          rw [dite_eq_right hnot]
        rw [hterm1, hterm2, zero_add]
        have hrest :
            ∑ x ∈ (Finset.univ : Finset (Fin m)).erase ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩,
              (if hk : (x : ℕ) + 1 < m + 1 then
                TauCeti.prefixSum ((x : ℕ) + 1) a * (c x.castSucc - c ⟨(x : ℕ) + 1, hk⟩)
              else 0) =
            ∑ x ∈ (Finset.univ : Finset (Fin m)).erase ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩,
              (if hk : (x : ℕ) + 1 < m then
                TauCeti.prefixSum ((x : ℕ) + 1) (Fin.init a) *
                  (c x.castSucc - c ⟨(x : ℕ) + 1, Nat.lt_succ_of_lt hk⟩)
              else 0) := by
          refine Finset.sum_congr rfl (fun x hx ↦ ?_)
          have hne : x ≠ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Finset.ne_of_mem_erase hx
          have hxlt : (x : ℕ) + 1 < m := by
            have := x.isLt
            have hne' : (x : ℕ) ≠ m - 1 := fun h ↦ hne (Fin.ext h)
            omega
          rw [dite_eq_left (Nat.lt_succ_of_lt hxlt), dite_eq_left hxlt,
            TauCeti.prefixSum_init (le_of_lt hxlt)]
        rw [hrest, add_comm]
      · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
        subst hm0; simp
    simp only [Fin.val_castSucc]
    rw [hsum_cast]
    have hps_succ : TauCeti.prefixSum (m + 1) a =
        TauCeti.prefixSum m (Fin.init a) + a (Fin.last m) := by
      rw [TauCeti.prefixSum_succ (Nat.lt_succ_self m), TauCeti.prefixSum_init le_rfl]
      rfl
    have hinit' : ∑ x : Fin m, a x.castSucc * c x.castSucc =
        (if hm : 0 < m then
          TauCeti.prefixSum m (Fin.init a) *
            c ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm Nat.one_pos)⟩
        else 0) +
        ∑ x : Fin m, if hk : (x : ℕ) + 1 < m then
          TauCeti.prefixSum ((x : ℕ) + 1) (Fin.init a) *
            (c x.castSucc - c ⟨(x : ℕ) + 1, Nat.lt_succ_of_lt hk⟩) else 0 := by
      simpa only [Fin.init_def, Fin.castSucc_mk] using hinit
    have hlast_fin : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hinit', hps_succ, hlast_fin]
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte]; ring
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst hm0
      simp [TauCeti.prefixSum_zero]

/-- Hardy–Littlewood / Abel majorization inequality: if `b` prefix-majorizes `a` and `c` is
nonnegative and non-increasing, then `∑ k, a k * c k ≤ ∑ k, b k * c k`. -/
theorem prefixMajorizes_sum_mul_le {n : ℕ} {a b c : Fin n → ℝ}
    (hmaj : PrefixMajorizes b a) (hc_nonneg : ∀ k, 0 ≤ c k) (hc_anti : Antitone c) :
    ∑ k, a k * c k ≤ ∑ k, b k * c k := by
  rw [sum_mul_eq_prefixSum_mul_sub a c, sum_mul_eq_prefixSum_mul_sub b c]
  apply add_le_add
  · split_ifs with hn
    · exact mul_le_mul_of_nonneg_right (hmaj n) (hc_nonneg _)
    · exact le_rfl
  · refine Finset.sum_le_sum (fun k _ ↦ ?_)
    split_ifs with hk
    · apply mul_le_mul_of_nonneg_right (hmaj (k + 1))
      have hle : k ≤ (⟨(k : ℕ) + 1, hk⟩ : Fin n) := Nat.le_succ _
      linarith [hc_anti hle]
    · exact le_rfl

/-- Equal-sum Abel majorization inequality: if `b` prefix-majorizes `a`, `∑ k, a k = ∑ k, b k`,
and `c` is non-increasing (not necessarily nonnegative), then `∑ k, a k * c k ≤ ∑ k, b k * c k`. -/
theorem prefixMajorizes_sum_mul_le_of_sum_eq {n : ℕ} {a b c : Fin n → ℝ}
    (hmaj : PrefixMajorizes b a) (hsum : ∑ k, a k = ∑ k, b k) (hc_anti : Antitone c) :
    ∑ k, a k * c k ≤ ∑ k, b k * c k := by
  rw [sum_mul_eq_prefixSum_mul_sub a c, sum_mul_eq_prefixSum_mul_sub b c]
  have hn_eq : TauCeti.prefixSum n a = TauCeti.prefixSum n b := by
    rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl, hsum]
  rw [hn_eq]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  split_ifs with hk
  · apply mul_le_mul_of_nonneg_right (hmaj (k + 1))
    have hle : k ≤ (⟨(k : ℕ) + 1, hk⟩ : Fin n) := Nat.le_succ _
    linarith [hc_anti hle]
  · exact le_rfl

/-! ### Sequential allocation processes on a filtered probability space -/

/-- A sequential balls-into-bins allocation process on `n` bins over a filtered probability space
`(Ω, mΩ, μ, ℱ)`. At each step `t` (transitioning from `t` balls to `t + 1` balls), the process
allocates a ball to the `ℱ (t + 1)`-measurable bin `ballBin t ω`. -/
structure AllocationProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n : ℕ) where
  /-- Bin chosen at step `t` (for the `(t + 1)`-th ball). -/
  ballBin : ℕ → Ω → Fin n
  /-- The bin choice at step `t` is measurable with respect to `ℱ (t + 1)`. -/
  measurable_ballBin : ∀ t, Measurable[ℱ (t + 1)] (ballBin t)

namespace AllocationProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}

/-- Load vector of `P` after `t` allocations. -/
def load (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) : Fin n → ℕ :=
  loadVec P.ballBin t ω

theorem load_def (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) :
    P.load t ω = loadVec P.ballBin t ω := by rfl

@[simp]
theorem load_zero (P : AllocationProcess μ ℱ n) (ω : Ω) : P.load 0 ω = 0 := by
  ext i; exact loadVec_zero P.ballBin ω i

theorem load_succ (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) (i : Fin n) :
    P.load (t + 1) ω i = P.load t ω i + if P.ballBin t ω = i then 1 else 0 :=
  loadVec_succ P.ballBin t ω i

@[simp]
theorem sum_load (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) :
    ∑ i, P.load t ω i = t :=
  sum_loadVec P.ballBin t ω

/-- Normalized load vector `x_i^t - t / n` of `P` after `t` allocations. -/
def normLoad (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) : Fin n → ℝ :=
  normalizedLoad (P.load t ω) t

theorem normLoad_def (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) :
    P.normLoad t ω = normalizedLoad (P.load t ω) t := by rfl

/-- Sorted normalized load vector `y^t` (`y_1^t ≥ ⋯ ≥ y_n^t`) of `P` after `t` allocations. -/
def sortedLoad (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) : Fin n → ℝ :=
  sortedNormalizedLoad (P.load t ω) t

theorem sortedLoad_def (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) :
    P.sortedLoad t ω = sortedNormalizedLoad (P.load t ω) t := by rfl

/-- Gap `max_i x_i^t - t / n` of `P` after `t` allocations. -/
def gapAt (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) : ℝ :=
  gap (P.load t ω) t

theorem gapAt_def (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) :
    P.gapAt t ω = gap (P.load t ω) t := by rfl

/-- The load vector `P.load t` is `ℱ t`-measurable. -/
theorem measurable_load (P : AllocationProcess μ ℱ n) (t : ℕ) :
    Measurable[ℱ t] (P.load t) := by
  induction t with
  | zero =>
    have : P.load 0 = fun _ ↦ (0 : Fin n → ℕ) := by ext ω i; simp
    rw [this]
    exact measurable_const
  | succ t ih =>
    refine @Measurable.of_eval _ _ _ (ℱ (t + 1)) _ _ (fun i ↦ ?_)
    have heq : (fun ω ↦ P.load (t + 1) ω i) =
        fun ω ↦ P.load t ω i + if P.ballBin t ω = i then 1 else 0 := by
      ext ω; exact P.load_succ t ω i
    rw [heq]
    have h1 : Measurable[ℱ (t + 1)] (fun ω ↦ P.load t ω i) :=
      ((measurable_pi_apply i).comp ih).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[ℱ (t + 1)] (fun ω ↦ if P.ballBin t ω = i then (1 : ℕ) else 0) :=
      Measurable.ite (measurableSet_eq_fun (P.measurable_ballBin t) measurable_const)
        measurable_const measurable_const
    exact h1.add h2

/-- Any real-valued functional of the load vector `P.load t` is `ℱ t`-strongly measurable. -/
theorem stronglyMeasurable_comp_load (P : AllocationProcess μ ℱ n) (t : ℕ)
    (F : (Fin n → ℕ) → ℝ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ F (P.load t ω)) := by
  have hm : Measurable[ℱ t] (fun ω ↦ F (P.load t ω)) :=
    (measurable_of_countable F).comp (P.measurable_load t)
  exact hm.stronglyMeasurable

/-- Any real-valued functional of `P.load t` is bounded, hence integrable under a finite
measure `μ`. -/
theorem integrable_comp_load [IsFiniteMeasure μ] (P : AllocationProcess μ ℱ n) (t : ℕ)
    (F : (Fin n → ℕ) → ℝ) :
    Integrable (fun ω ↦ F (P.load t ω)) μ := by
  have hsm : StronglyMeasurable (fun ω ↦ F (P.load t ω)) :=
    (P.stronglyMeasurable_comp_load t F).mono (ℱ.le t)
  let S : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ : Fin n ↦ Finset.range (t + 1))
  have hS_ne : S.Nonempty := ⟨fun _ ↦ 0, by simp [S, Fintype.mem_piFinset]⟩
  have hmem : ∀ ω, P.load t ω ∈ S := by
    intro ω
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hle : P.load t ω i ≤ t := by
      calc P.load t ω i ≤ ∑ j, P.load t ω j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = t := P.sum_load t ω
    omega
  refine Integrable.of_bound hsm.aestronglyMeasurable (S.sup' hS_ne (fun x ↦ ‖F x‖)) ?_
  filter_upwards with ω
  exact Finset.le_sup' (fun x ↦ ‖F x‖) (hmem ω)

end AllocationProcess

/-- Predicate asserting that `r : ℕ → Ω → Fin n → ℝ` is an adapted probability allocation vector
for the allocation process `P`, meaning `r t` is `ℱ t`-measurable, forms a probability vector,
and `r t ω i` equals the conditional probability given `ℱ t` that step `t` allocates to the
`i`-th most loaded bin `rankPerm (P.load t ω) i`. -/
def HasProbAllocVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : AllocationProcess μ ℱ n) (r : ℕ → Ω → Fin n → ℝ) : Prop :=
  (∀ t, StronglyMeasurable[ℱ t] (r t)) ∧
  (∀ t ω, IsProbAllocVec (r t ω)) ∧
  (∀ t (i : Fin n),
    μ[fun ω ↦ if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
      fun ω ↦ r t ω i)

theorem hasProbAllocVec_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    (P : AllocationProcess μ ℱ n) (r : ℕ → Ω → Fin n → ℝ) :
    HasProbAllocVec P r ↔
      (∀ t, StronglyMeasurable[ℱ t] (r t)) ∧
      (∀ t ω, IsProbAllocVec (r t ω)) ∧
      (∀ t (i : Fin n),
        μ[fun ω ↦ if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
          fun ω ↦ r t ω i) := Iff.rfl

/-- One-step conditional expectation formula: for any observable `F (P.load t ω) (P.ballBin t ω)`
depending on the current load vector and the chosen bin, its conditional expectation given `ℱ t`
equals `∑ i : Fin n, r t ω i * F (P.load t ω) (rankPerm (P.load t ω) i)` almost surely. -/
theorem HasProbAllocVec.condExp_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {P : AllocationProcess μ ℱ n} {r : ℕ → Ω → Fin n → ℝ}
    (hr : HasProbAllocVec P r) (t : ℕ) (F : (Fin n → ℕ) → Fin n → ℝ) :
    μ[fun ω ↦ F (P.load t ω) (P.ballBin t ω) | ℱ t] =ᵐ[μ]
      fun ω ↦ ∑ i : Fin n, r t ω i * F (P.load t ω) (rankPerm (P.load t ω) i) := by
  have hdecomp : (fun ω ↦ F (P.load t ω) (P.ballBin t ω)) =
      fun ω ↦ ∑ i : Fin n,
        F (P.load t ω) (rankPerm (P.load t ω) i) *
          (if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0) := by
    ext ω
    let j : Fin n := (rankPerm (P.load t ω)).symm (P.ballBin t ω)
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hij
      have hne : P.ballBin t ω ≠ rankPerm (P.load t ω) i := by
        intro h
        apply hij
        have := congrArg (rankPerm (P.load t ω)).symm h
        simpa [j] using this.symm
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hdecomp]
  have hint_ind : ∀ i : Fin n,
      Integrable (fun ω ↦ if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0) μ := by
    intro i
    have hm1 : Measurable (P.ballBin t) := (P.measurable_ballBin t).mono (ℱ.le (t + 1)) le_rfl
    have hm2 : Measurable (fun ω ↦ rankPerm (P.load t ω) i) :=
      ((measurable_of_countable (fun x : Fin n → ℕ ↦ rankPerm x i)).comp
        (P.measurable_load t)).mono (ℱ.le t) le_rfl
    have hsm : StronglyMeasurable
        (fun ω ↦ if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0) :=
      (Measurable.ite (measurableSet_eq_fun hm1 hm2) measurable_const
        measurable_const).stronglyMeasurable
    refine Integrable.of_bound hsm.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    split_ifs <;> norm_num
  have hint_term : ∀ i : Fin n,
      Integrable (fun ω ↦ F (P.load t ω) (rankPerm (P.load t ω) i) *
        (if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0)) μ := by
    intro i
    have hFi := P.integrable_comp_load t (fun x ↦ F x (rankPerm x i))
    have hsm := (P.stronglyMeasurable_comp_load t (fun x ↦ F x (rankPerm x i))).mono (ℱ.le t)
    have hbm : StronglyMeasurable
        (fun ω ↦ if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0) := by
      have hm1 : Measurable (P.ballBin t) := (P.measurable_ballBin t).mono (ℱ.le (t + 1)) le_rfl
      have hm2 : Measurable (fun ω ↦ rankPerm (P.load t ω) i) :=
        ((measurable_of_countable (fun x : Fin n → ℕ ↦ rankPerm x i)).comp
          (P.measurable_load t)).mono (ℱ.le t) le_rfl
      exact (Measurable.ite (measurableSet_eq_fun hm1 hm2) measurable_const
        measurable_const).stronglyMeasurable
    refine hFi.norm.mono' (hsm.mul hbm).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [norm_mul]
    split_ifs <;> simp
  have hint_sum : ∀ s : Finset (Fin n),
      Integrable (fun ω ↦ ∑ i ∈ s, F (P.load t ω) (rankPerm (P.load t ω) i) *
        (if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0)) μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero _ _ _
    | @insert a s ha ih =>
      have hfun : (fun ω ↦ ∑ i ∈ insert a s, F (P.load t ω) (rankPerm (P.load t ω) i) *
          (if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0)) =
        (fun ω ↦ F (P.load t ω) (rankPerm (P.load t ω) a) *
          (if P.ballBin t ω = rankPerm (P.load t ω) a then (1 : ℝ) else 0)) +
        (fun ω ↦ ∑ i ∈ s, F (P.load t ω) (rankPerm (P.load t ω) i) *
          (if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0)) := by
        ext ω; simp [Finset.sum_insert ha]
      rw [hfun]
      exact (hint_term a).add ih
  have hsum_eq : ∀ s : Finset (Fin n),
      μ[fun ω ↦ ∑ i ∈ s, F (P.load t ω) (rankPerm (P.load t ω) i) *
        (if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0) | ℱ t] =ᵐ[μ]
      fun ω ↦ ∑ i ∈ s,
        (μ[fun ω' ↦ F (P.load t ω') (rankPerm (P.load t ω') i) *
          (if P.ballBin t ω' = rankPerm (P.load t ω') i then (1 : ℝ) else 0) | ℱ t]) ω := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (condExp_const (m := ℱ t) (μ := μ) (ℱ.le t) (0 : ℝ)).eventuallyEq
    | @insert a s ha ih =>
      have hfun : (fun ω ↦ ∑ i ∈ insert a s, F (P.load t ω) (rankPerm (P.load t ω) i) *
          (if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0)) =
        (fun ω ↦ F (P.load t ω) (rankPerm (P.load t ω) a) *
          (if P.ballBin t ω = rankPerm (P.load t ω) a then (1 : ℝ) else 0)) +
        (fun ω ↦ ∑ i ∈ s, F (P.load t ω) (rankPerm (P.load t ω) i) *
          (if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0)) := by
        ext ω; simp [Finset.sum_insert ha]
      rw [hfun]
      have hadd := condExp_add (m := ℱ t) (μ := μ) (hint_term a) (hint_sum s)
      filter_upwards [hadd, ih] with ω h1 h2
      simp only [Pi.add_apply, Finset.sum_insert ha] at h1 ⊢
      rw [h1, h2]
  have hterm_eq : ∀ i : Fin n,
      μ[fun ω ↦ F (P.load t ω) (rankPerm (P.load t ω) i) *
        (if P.ballBin t ω = rankPerm (P.load t ω) i then (1 : ℝ) else 0) | ℱ t] =ᵐ[μ]
      fun ω ↦ r t ω i * F (P.load t ω) (rankPerm (P.load t ω) i) := by
    intro i
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ t) (μ := μ)
      (P.stronglyMeasurable_comp_load t (fun x ↦ F x (rankPerm x i)))
      (hint_term i) (hint_ind i)
    filter_upwards [hpull, hr.2.2 t i] with ω h1 h2
    have h1' : (μ[fun ω' ↦ F (P.load t ω') (rankPerm (P.load t ω') i) *
          (if P.ballBin t ω' = rankPerm (P.load t ω') i then (1 : ℝ) else 0) | ℱ t]) ω =
        F (P.load t ω) (rankPerm (P.load t ω) i) *
          (μ[fun ω' ↦ if P.ballBin t ω' = rankPerm (P.load t ω') i then (1 : ℝ) else 0 | ℱ t])
            ω := h1
    rw [h1', h2, mul_comm]
  have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      μ[fun ω' ↦ F (P.load t ω') (rankPerm (P.load t ω') i) *
        (if P.ballBin t ω' = rankPerm (P.load t ω') i then (1 : ℝ) else 0) | ℱ t] ω =
      r t ω i * F (P.load t ω) (rankPerm (P.load t ω) i) :=
    ae_all_iff.mpr hterm_eq
  filter_upwards [hsum_eq Finset.univ, hall] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl (fun i _ ↦ h2 i)

end

end

end ProbabilityTheory.BalancedAllocation
