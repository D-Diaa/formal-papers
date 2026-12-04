module

public import PaperLib.Probability.Process.BalancedAllocation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Allocation Processes: Potential Functions

Reusable potential-function library for sequential balls-into-bins allocation processes on `n` bins.
Provides deterministic bounds, permutation invariance, one-step Lipschitz/smoothness inequalities,
and process-level measurability and integrability for the standard potential hierarchy used in
balanced-allocation analyses.

## Main declarations

- `ProbabilityTheory.BalancedAllocation.maxAbsNormLoad`: maximum absolute normalized load
  `max_i |y_i|`, with permutation invariance, domination of `gap`, and unit one-step variation.
- `ProbabilityTheory.BalancedAllocation.absPotential` and
  `ProbabilityTheory.BalancedAllocation.quadPotential`: absolute value potential `∑_i |y_i|` and
  quadratic potential `∑_i y_i^2`, Cauchy–Schwarz comparison
  `absPotential_sq_le_n_mul_quadPotential`, and the exact one-step quadratic identity
  `quadPotential_update_sub`.
- `ProbabilityTheory.BalancedAllocation.coshPotential`: hyperbolic cosine potential
  `∑_i (exp (γ y_i) + exp (-γ y_i))`, logarithmic bound on `maxAbsNormLoad`, and multiplicative
  one-step smoothness `coshPotential_update_le`.
- `ProbabilityTheory.BalancedAllocation.shiftedCoshPotential`: shifted hyperbolic cosine potential
  `∑_i (exp (α (y_i - z)^+) + exp (α (-y_i - z)^+))`, logarithmic bound on `maxAbsNormLoad`, and
  one-step smoothness `shiftedCoshPotential_update_le`.
- `ProbabilityTheory.BalancedAllocation.superExpPotential`: one-sided super-exponential potential
  `∑_i exp (φ (y_i - z)^+)`, logarithmic gap bound `gap_le_add_log_superExpPotential`, Markov-type
  bin-counting bound `card_ge_le_of_superExpPotential`, and one-step smoothness
  `superExpPotential_update_le`.
- `ProbabilityTheory.BalancedAllocation.AllocationProcess.maxAbsNormLoadAt`,
  `absPotentialAt`, `quadPotentialAt`, `coshPotentialAt`, `shiftedCoshPotentialAt`,
  `superExpPotentialAt`: process-level observables with `ℱ t`-strong measurability and
  integrability under finite measures.
-/

open MeasureTheory Finset

namespace ProbabilityTheory.BalancedAllocation

noncomputable section

public section

/-! ### Private one-step normalized-load helpers -/

private theorem normalizedLoad_update_sub {n : ℕ} (x : Fin n → ℕ) (t : ℕ) (b i : Fin n) :
    normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - normalizedLoad x t i =
      (if i = b then (1 : ℝ) else 0) - 1 / (n : ℝ) := by
  simp only [normalizedLoad_apply]
  have hdiv : ((t + 1 : ℕ) : ℝ) / (n : ℝ) = (t : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
    push_cast; ring
  rw [hdiv]
  by_cases h : i = b
  · subst h
    simp only [Function.update_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [Function.update_of_ne h, h, ↓reduceIte]
    ring

private theorem abs_normalizedLoad_update_sub_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (t : ℕ)
    (b i : Fin n) :
    |normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - normalizedLoad x t i| ≤ 1 := by
  rw [normalizedLoad_update_sub]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn1
  have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-! ### Maximum absolute normalized load -/

/-- Maximum absolute coordinate `max_{i ∈ Fin n} |y_i|` (defined as `0` when `n = 0`). -/
def maxAbsNormLoad {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) else 0

theorem maxAbsNormLoad_def {n : ℕ} (y : Fin n → ℝ) :
    maxAbsNormLoad y =
      if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) else 0 := by
  rfl

/-- The maximum absolute normalized load is always nonnegative. -/
theorem maxAbsNormLoad_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ maxAbsNormLoad y := by
  rw [maxAbsNormLoad_def]
  split_ifs with hn
  · exact le_trans (abs_nonneg (y ⟨0, hn⟩))
      (Finset.le_sup' (fun i ↦ |y i|) (Finset.mem_univ ⟨0, hn⟩))
  · exact le_rfl

@[simp]
theorem maxAbsNormLoad_zero {n : ℕ} : maxAbsNormLoad (0 : Fin n → ℝ) = 0 := by
  rw [maxAbsNormLoad_def]
  split_ifs with hn
  · apply le_antisymm
    · exact Finset.sup'_le _ _ (fun _ _ ↦ by simp)
    · exact le_trans (by simp) (Finset.le_sup' (fun i : Fin n ↦ |(0 : Fin n → ℝ) i|)
        (Finset.mem_univ ⟨0, hn⟩))
  · rfl

/-- Every coordinate's absolute value is bounded above by `maxAbsNormLoad`. -/
theorem abs_le_maxAbsNormLoad {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    |y i| ≤ maxAbsNormLoad y := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ i))
  rw [maxAbsNormLoad_def, dite_eq_left hn]
  exact Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i)

/-- Characterization of upper bounds on `maxAbsNormLoad` when `0 < n`. -/
theorem maxAbsNormLoad_le_iff {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} {c : ℝ} :
    maxAbsNormLoad y ≤ c ↔ ∀ i, |y i| ≤ c := by
  rw [maxAbsNormLoad_def, dite_eq_left hn]
  exact ⟨fun h i ↦ (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i)).trans h,
    fun h ↦ Finset.sup'_le _ _ (fun i _ ↦ h i)⟩

/-- `maxAbsNormLoad` is invariant under permuting coordinates. -/
theorem maxAbsNormLoad_perm {n : ℕ} (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    maxAbsNormLoad (y ∘ σ) = maxAbsNormLoad y := by
  by_cases hn : 0 < n
  · apply le_antisymm
    · rw [maxAbsNormLoad_le_iff hn]
      intro i
      exact abs_le_maxAbsNormLoad y (σ i)
    · rw [maxAbsNormLoad_le_iff hn]
      intro i
      have h := abs_le_maxAbsNormLoad (y ∘ σ) (σ.symm i)
      simpa [Function.comp] using h
  · simp [maxAbsNormLoad_def, hn]

/-- Sorting normalized loads does not change `maxAbsNormLoad`. -/
theorem maxAbsNormLoad_sortedNormalizedLoad_eq {n : ℕ} (x : Fin n → ℕ) (t : ℕ) :
    maxAbsNormLoad (sortedNormalizedLoad x t) = maxAbsNormLoad (normalizedLoad x t) := by
  rw [sortedNormalizedLoad_eq_comp_rankPerm]
  exact maxAbsNormLoad_perm (normalizedLoad x t) (rankPerm x)

/-- The gap is bounded above by `maxAbsNormLoad` of the normalized load vector. -/
theorem gap_le_maxAbsNormLoad {n : ℕ} (x : Fin n → ℕ) (t : ℕ) :
    gap x t ≤ maxAbsNormLoad (normalizedLoad x t) := by
  by_cases hn : 0 < n
  · obtain ⟨i, hi⟩ := exists_normalizedLoad_eq_gap hn x t
    rw [← hi]
    exact (le_abs_self _).trans (abs_le_maxAbsNormLoad (normalizedLoad x t) i)
  · rw [gap_def, maxAbsNormLoad_def, dite_eq_right hn, dite_eq_right hn]

/-- Allocating one ball to any bin `b` changes `maxAbsNormLoad` by at most `1`. -/
theorem abs_maxAbsNormLoad_update_sub_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (t : ℕ)
    (b : Fin n) :
    |maxAbsNormLoad (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) -
      maxAbsNormLoad (normalizedLoad x t)| ≤ 1 := by
  rw [abs_le]
  constructor
  · have hle : maxAbsNormLoad (normalizedLoad x t) ≤
        maxAbsNormLoad (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) + 1 := by
      rw [maxAbsNormLoad_le_iff hn]
      intro i
      have h1 := abs_normalizedLoad_update_sub_le hn x t b i
      have h2 := abs_le_maxAbsNormLoad (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) i
      have htri : |normalizedLoad x t i| -
          |normalizedLoad (Function.update x b (x b + 1)) (t + 1) i| ≤
          |normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - normalizedLoad x t i| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      linarith
    linarith
  · have hle : maxAbsNormLoad (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) ≤
        maxAbsNormLoad (normalizedLoad x t) + 1 := by
      rw [maxAbsNormLoad_le_iff hn]
      intro i
      have h1 := abs_normalizedLoad_update_sub_le hn x t b i
      have h2 := abs_le_maxAbsNormLoad (normalizedLoad x t) i
      have htri : |normalizedLoad (Function.update x b (x b + 1)) (t + 1) i| -
          |normalizedLoad x t i| ≤
          |normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - normalizedLoad x t i| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    linarith

/-! ### Absolute value potential and quadratic potential -/

/-- Absolute value potential `Δ(y) = ∑_i |y_i|`. -/
def absPotential {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i, |y i|

theorem absPotential_def {n : ℕ} (y : Fin n → ℝ) : absPotential y = ∑ i, |y i| := by rfl

/-- The absolute value potential is always nonnegative. -/
theorem absPotential_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ absPotential y :=
  Finset.sum_nonneg (fun i _ ↦ abs_nonneg (y i))

@[simp]
theorem absPotential_zero {n : ℕ} : absPotential (0 : Fin n → ℝ) = 0 := by
  simp [absPotential_def]

/-- `absPotential` is invariant under permuting coordinates. -/
theorem absPotential_perm {n : ℕ} (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    absPotential (y ∘ σ) = absPotential y := by
  simpa only [absPotential_def, Function.comp_apply] using Equiv.sum_comp σ (fun i ↦ |y i|)

/-- Sorting normalized loads does not change `absPotential`. -/
theorem absPotential_sortedNormalizedLoad {n : ℕ} (x : Fin n → ℕ) (t : ℕ) :
    absPotential (sortedNormalizedLoad x t) = absPotential (normalizedLoad x t) := by
  rw [sortedNormalizedLoad_eq_comp_rankPerm]
  exact absPotential_perm (normalizedLoad x t) (rankPerm x)

/-- For any zero-sum vector `y`, `absPotential y` equals twice the sum over overloaded bins. -/
theorem absPotential_eq_two_mul_sum_overloadedBins {n : ℕ} {y : Fin n → ℝ}
    (hsum : ∑ i, y i = 0) :
    absPotential y = 2 * ∑ i ∈ overloadedBins y, y i := by
  rw [absPotential_def]
  exact (two_mul_sum_overloadedBins_eq_sum_abs hsum).symm

/-- Quadratic potential `Υ(y) = ∑_i y_i^2`. -/
def quadPotential {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i, (y i) ^ 2

theorem quadPotential_def {n : ℕ} (y : Fin n → ℝ) : quadPotential y = ∑ i, (y i) ^ 2 := by rfl

/-- The quadratic potential is always nonnegative. -/
theorem quadPotential_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ quadPotential y :=
  Finset.sum_nonneg (fun i _ ↦ sq_nonneg (y i))

@[simp]
theorem quadPotential_zero {n : ℕ} : quadPotential (0 : Fin n → ℝ) = 0 := by
  simp [quadPotential_def]

/-- `quadPotential` is invariant under permuting coordinates. -/
theorem quadPotential_perm {n : ℕ} (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    quadPotential (y ∘ σ) = quadPotential y := by
  simpa only [quadPotential_def, Function.comp_apply] using Equiv.sum_comp σ (fun i ↦ (y i) ^ 2)

/-- Sorting normalized loads does not change `quadPotential`. -/
theorem quadPotential_sortedNormalizedLoad {n : ℕ} (x : Fin n → ℕ) (t : ℕ) :
    quadPotential (sortedNormalizedLoad x t) = quadPotential (normalizedLoad x t) := by
  rw [sortedNormalizedLoad_eq_comp_rankPerm]
  exact quadPotential_perm (normalizedLoad x t) (rankPerm x)

/-- Cauchy–Schwarz inequality relating the absolute value and quadratic potentials:
`(Δ(y))^2 ≤ n · Υ(y)`. -/
theorem absPotential_sq_le_n_mul_quadPotential {n : ℕ} (y : Fin n → ℝ) :
    (absPotential y) ^ 2 ≤ (n : ℝ) * quadPotential y := by
  rw [absPotential_def, quadPotential_def]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|y i| - |y j|) ^ 2 :=
    Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ sq_nonneg _))
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, (|y i| - |y j|) ^ 2 =
      2 * (n : ℝ) * ∑ i : Fin n, (y i) ^ 2 - 2 * (∑ i : Fin n, |y i|) ^ 2 := by
    have hterm : ∀ i j : Fin n, (|y i| - |y j|) ^ 2 =
        (y i) ^ 2 + (y j) ^ 2 - 2 * (|y i| * |y j|) := by
      intro i j
      rw [sub_sq, sq_abs, sq_abs]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Exact deterministic one-step identity for the quadratic potential when allocating one ball
to bin `b`: `Υ(y') - Υ(y) = 2 y_b + 1 - 1 / n`. -/
theorem quadPotential_update_sub {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ} {t : ℕ}
    (hsum : ∑ i, x i = t) (b : Fin n) :
    quadPotential (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) -
      quadPotential (normalizedLoad x t) =
      2 * normalizedLoad x t b + 1 - 1 / (n : ℝ) := by
  rw [quadPotential_def, quadPotential_def, ← Finset.sum_sub_distrib]
  have hstep : ∀ i : Fin n,
      (normalizedLoad (Function.update x b (x b + 1)) (t + 1) i) ^ 2 -
        (normalizedLoad x t i) ^ 2 =
      2 * (if i = b then normalizedLoad x t i else 0) -
        (2 / (n : ℝ)) * normalizedLoad x t i +
        (if i = b then (1 : ℝ) else 0) -
        (2 / (n : ℝ)) * (if i = b then (1 : ℝ) else 0) +
        1 / ((n : ℝ) ^ 2) := by
    intro i
    have hdiff := normalizedLoad_update_sub x t b i
    have heq : normalizedLoad (Function.update x b (x b + 1)) (t + 1) i =
        normalizedLoad x t i + ((if i = b then (1 : ℝ) else 0) - 1 / (n : ℝ)) := by
      linarith
    rw [heq]
    split_ifs <;> ring
  simp_rw [hstep]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hzero : ∑ i : Fin n, normalizedLoad x t i = 0 := sum_normalizedLoad hn hsum
  have hite1 : ∑ i : Fin n, (if i = b then normalizedLoad x t i else 0) =
      normalizedLoad x t b := by
    simp
  have hite2 : ∑ i : Fin n, (if i = b then (1 : ℝ) else 0) = 1 := by
    simp
  have hconst : ∑ _i : Fin n, (1 / ((n : ℝ) ^ 2)) = 1 / (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    field_simp [hn0]
  rw [hzero, hite1, hite2, hconst]
  ring

/-- Deterministic one-step bound on the change in the quadratic potential:
`|Υ(y') - Υ(y)| ≤ 2 max_i |y_i| + 1`. -/
theorem abs_quadPotential_update_sub_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ} {t : ℕ}
    (hsum : ∑ i, x i = t) (b : Fin n) :
    |quadPotential (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) -
      quadPotential (normalizedLoad x t)| ≤
      2 * maxAbsNormLoad (normalizedLoad x t) + 1 := by
  rw [quadPotential_update_sub hn hsum b]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn1
  have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
  have hmax := abs_le_maxAbsNormLoad (normalizedLoad x t) b
  rw [abs_le] at hmax ⊢
  constructor <;> linarith

/-- Coarse one-step bound on the quadratic potential variation:
`|Υ(y') - Υ(y)| ≤ 4 max_i |y_i| + 2`. -/
theorem abs_quadPotential_update_sub_le_four_mul {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ} {t : ℕ}
    (hsum : ∑ i, x i = t) (b : Fin n) :
    |quadPotential (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) -
      quadPotential (normalizedLoad x t)| ≤
      4 * maxAbsNormLoad (normalizedLoad x t) + 2 := by
  have h := abs_quadPotential_update_sub_le hn hsum b
  have h0 := maxAbsNormLoad_nonneg (normalizedLoad x t)
  linarith

/-! ### Hyperbolic cosine potential `Γ(γ)` -/

/-- Hyperbolic cosine potential `Γ(γ, y) = ∑_i (exp (γ y_i) + exp (-γ y_i))`. -/
def coshPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (Real.exp (γ * y i) + Real.exp (-γ * y i))

theorem coshPotential_def {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    coshPotential γ y = ∑ i, (Real.exp (γ * y i) + Real.exp (-γ * y i)) := by rfl

/-- `coshPotential` is invariant under permuting coordinates. -/
theorem coshPotential_perm {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    coshPotential γ (y ∘ σ) = coshPotential γ y := by
  simpa only [coshPotential_def, Function.comp_apply] using
    Equiv.sum_comp σ (fun i ↦ Real.exp (γ * y i) + Real.exp (-γ * y i))

/-- Sorting normalized loads does not change `coshPotential`. -/
theorem coshPotential_sortedNormalizedLoad {n : ℕ} (γ : ℝ) (x : Fin n → ℕ) (t : ℕ) :
    coshPotential γ (sortedNormalizedLoad x t) = coshPotential γ (normalizedLoad x t) := by
  rw [sortedNormalizedLoad_eq_comp_rankPerm]
  exact coshPotential_perm γ (normalizedLoad x t) (rankPerm x)

@[simp]
theorem coshPotential_zero {n : ℕ} (γ : ℝ) :
    coshPotential γ (0 : Fin n → ℝ) = 2 * (n : ℝ) := by
  simp only [coshPotential_def, Pi.zero_apply, mul_zero, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Universal lower bound `2 n ≤ Γ(γ, y)` following from `exp u + exp (-u) ≥ 2`. -/
theorem two_mul_n_le_coshPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    2 * (n : ℝ) ≤ coshPotential γ y := by
  rw [coshPotential_def]
  have hterm : ∀ i : Fin n, (2 : ℝ) ≤ Real.exp (γ * y i) + Real.exp (-γ * y i) := by
    intro i
    have h1 := Real.add_one_le_exp (γ * y i)
    have h2 := Real.add_one_le_exp (-γ * y i)
    linarith
  calc 2 * (n : ℝ) = ∑ _i : Fin n, (2 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ i : Fin n, (Real.exp (γ * y i) + Real.exp (-γ * y i)) :=
        Finset.sum_le_sum (fun i _ ↦ hterm i)

/-- The hyperbolic cosine potential is strictly positive whenever `0 < n`. -/
theorem coshPotential_pos {n : ℕ} (hn : 0 < n) (γ : ℝ) (y : Fin n → ℝ) :
    0 < coshPotential γ y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  linarith [two_mul_n_le_coshPotential γ y]

/-- Single-coordinate exponential bound `exp (γ |y_i|) ≤ Γ(γ, y)`. -/
theorem exp_mul_abs_le_coshPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    Real.exp (γ * |y i|) ≤ coshPotential γ y := by
  rw [coshPotential_def]
  have hsingle : Real.exp (γ * |y i|) ≤ Real.exp (γ * y i) + Real.exp (-γ * y i) := by
    rcases le_total 0 (y i) with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos (-γ * y i)]
    · rw [abs_of_nonpos hy, show γ * -y i = -γ * y i by ring]
      linarith [Real.exp_pos (γ * y i)]
  exact hsingle.trans (Finset.single_le_sum
    (f := fun j ↦ Real.exp (γ * y j) + Real.exp (-γ * y j))
    (fun j _ ↦ add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Finset.mem_univ i))

/-- Logarithmic bound on `maxAbsNormLoad` in terms of `coshPotential`:
`max_i |y_i| ≤ log (Γ(γ, y)) / γ` for `0 < n` and `0 < γ`. -/
theorem maxAbsNormLoad_le_log_coshPotential {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ)
    (y : Fin n → ℝ) :
    maxAbsNormLoad y ≤ Real.log (coshPotential γ y) / γ := by
  rw [maxAbsNormLoad_le_iff hn]
  intro i
  rw [le_div_iff₀' hγ, Real.le_log_iff_exp_le (coshPotential_pos hn γ y)]
  exact exp_mul_abs_le_coshPotential γ y i

/-- Multiplicative one-step smoothness of `coshPotential`: allocating one ball to any bin
multiplies `Γ(γ, ·)` by at most `exp γ` for `0 ≤ γ`. -/
theorem coshPotential_update_le {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : Fin n → ℕ) (t : ℕ) (b : Fin n) :
    coshPotential γ (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) ≤
      Real.exp γ * coshPotential γ (normalizedLoad x t) := by
  rw [coshPotential_def, coshPotential_def, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  have hdiff := abs_normalizedLoad_update_sub_le hn x t b i
  rw [abs_le] at hdiff
  have hpos : Real.exp (γ * normalizedLoad (Function.update x b (x b + 1)) (t + 1) i) ≤
      Real.exp γ * Real.exp (γ * normalizedLoad x t i) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hneg : Real.exp (-γ * normalizedLoad (Function.update x b (x b + 1)) (t + 1) i) ≤
      Real.exp γ * Real.exp (-γ * normalizedLoad x t i) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-! ### Shifted hyperbolic cosine potential `Λ(α, z)` -/

/-- Shifted hyperbolic cosine potential
`Λ(α, z, y) = ∑_i (exp (α (y_i - z)^+) + exp (α (-y_i - z)^+))`. -/
def shiftedCoshPotential {n : ℕ} (α z : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (Real.exp (α * posPart (y i - z)) + Real.exp (α * posPart (-y i - z)))

theorem shiftedCoshPotential_def {n : ℕ} (α z : ℝ) (y : Fin n → ℝ) :
    shiftedCoshPotential α z y =
      ∑ i, (Real.exp (α * posPart (y i - z)) + Real.exp (α * posPart (-y i - z))) := by rfl

/-- `shiftedCoshPotential` is invariant under permuting coordinates. -/
theorem shiftedCoshPotential_perm {n : ℕ} (α z : ℝ) (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    shiftedCoshPotential α z (y ∘ σ) = shiftedCoshPotential α z y := by
  simpa only [shiftedCoshPotential_def, Function.comp_apply] using
    Equiv.sum_comp σ (fun i ↦
      Real.exp (α * posPart (y i - z)) + Real.exp (α * posPart (-y i - z)))

/-- Sorting normalized loads does not change `shiftedCoshPotential`. -/
theorem shiftedCoshPotential_sortedNormalizedLoad {n : ℕ} (α z : ℝ) (x : Fin n → ℕ) (t : ℕ) :
    shiftedCoshPotential α z (sortedNormalizedLoad x t) =
      shiftedCoshPotential α z (normalizedLoad x t) := by
  rw [sortedNormalizedLoad_eq_comp_rankPerm]
  exact shiftedCoshPotential_perm α z (normalizedLoad x t) (rankPerm x)

@[simp]
theorem shiftedCoshPotential_zero {n : ℕ} (α : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    shiftedCoshPotential α z (0 : Fin n → ℝ) = 2 * (n : ℝ) := by
  have hneg : -z ≤ 0 := by linarith
  simp only [shiftedCoshPotential_def, Pi.zero_apply, neg_zero, zero_sub, posPart_eq_zero hneg,
    mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Universal lower bound `2 n ≤ Λ(α, z, y)` whenever `0 ≤ α`. -/
theorem two_mul_n_le_shiftedCoshPotential {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (z : ℝ)
    (y : Fin n → ℝ) :
    2 * (n : ℝ) ≤ shiftedCoshPotential α z y := by
  rw [shiftedCoshPotential_def]
  have hterm : ∀ i : Fin n,
      (2 : ℝ) ≤ Real.exp (α * posPart (y i - z)) + Real.exp (α * posPart (-y i - z)) := by
    intro i
    have h1 : 1 ≤ Real.exp (α * posPart (y i - z)) :=
      Real.one_le_exp (mul_nonneg hα (posPart_nonneg _))
    have h2 : 1 ≤ Real.exp (α * posPart (-y i - z)) :=
      Real.one_le_exp (mul_nonneg hα (posPart_nonneg _))
    linarith
  calc 2 * (n : ℝ) = ∑ _i : Fin n, (2 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ i : Fin n, (Real.exp (α * posPart (y i - z)) + Real.exp (α * posPart (-y i - z))) :=
        Finset.sum_le_sum (fun i _ ↦ hterm i)

/-- The shifted hyperbolic cosine potential is strictly positive whenever `0 < n`. -/
theorem shiftedCoshPotential_pos {n : ℕ} (hn : 0 < n) (α z : ℝ) (y : Fin n → ℝ) :
    0 < shiftedCoshPotential α z y := by
  rw [shiftedCoshPotential_def]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ ↦ add_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty

/-- Single-coordinate exponential bound `exp (α (|y_i| - z)^+) ≤ Λ(α, z, y)`. -/
theorem exp_mul_posPart_abs_sub_le_shiftedCoshPotential {n : ℕ} (α z : ℝ) (y : Fin n → ℝ)
    (i : Fin n) :
    Real.exp (α * posPart (|y i| - z)) ≤ shiftedCoshPotential α z y := by
  rw [shiftedCoshPotential_def]
  have hsingle : Real.exp (α * posPart (|y i| - z)) ≤
      Real.exp (α * posPart (y i - z)) + Real.exp (α * posPart (-y i - z)) := by
    rcases le_total 0 (y i) with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos (α * posPart (-y i - z))]
    · rw [abs_of_nonpos hy]
      linarith [Real.exp_pos (α * posPart (y i - z))]
  exact hsingle.trans (Finset.single_le_sum
    (f := fun j ↦ Real.exp (α * posPart (y j - z)) + Real.exp (α * posPart (-y j - z)))
    (fun j _ ↦ add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Finset.mem_univ i))

/-- Logarithmic bound on `maxAbsNormLoad` in terms of `shiftedCoshPotential`:
`max_i |y_i| ≤ z + log (Λ(α, z, y)) / α` for `0 < n` and `0 < α`. -/
theorem maxAbsNormLoad_le_add_log_shiftedCoshPotential {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : 0 < α) (z : ℝ) (y : Fin n → ℝ) :
    maxAbsNormLoad y ≤ z + Real.log (shiftedCoshPotential α z y) / α := by
  rw [maxAbsNormLoad_le_iff hn]
  intro i
  have h1 : α * (|y i| - z) ≤ α * posPart (|y i| - z) :=
    mul_le_mul_of_nonneg_left (le_posPart _) hα.le
  have h2 : α * posPart (|y i| - z) ≤ Real.log (shiftedCoshPotential α z y) :=
    (Real.le_log_iff_exp_le (shiftedCoshPotential_pos hn α z y)).mpr
      (exp_mul_posPart_abs_sub_le_shiftedCoshPotential α z y i)
  have h3 : |y i| - z ≤ Real.log (shiftedCoshPotential α z y) / α :=
    (le_div_iff₀' hα).mpr (h1.trans h2)
  linarith

/-- Multiplicative one-step smoothness of `shiftedCoshPotential`: allocating one ball to any bin
multiplies `Λ(α, z, ·)` by at most `exp α` for `0 ≤ α`. -/
theorem shiftedCoshPotential_update_le {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α) (z : ℝ)
    (x : Fin n → ℕ) (t : ℕ) (b : Fin n) :
    shiftedCoshPotential α z (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) ≤
      Real.exp α * shiftedCoshPotential α z (normalizedLoad x t) := by
  rw [shiftedCoshPotential_def, shiftedCoshPotential_def, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  have hdiff := abs_normalizedLoad_update_sub_le hn x t b i
  rw [abs_le] at hdiff
  have hp1 : posPart (normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - z) ≤
      posPart (normalizedLoad x t i - z) + 1 := by
    calc posPart (normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - z)
        ≤ posPart ((normalizedLoad x t i - z) + 1) := posPart_mono (by linarith)
      _ ≤ posPart (normalizedLoad x t i - z) + posPart 1 := posPart_add_le _ _
      _ = posPart (normalizedLoad x t i - z) + 1 := by rw [posPart_eq_self zero_le_one]
  have hp2 : posPart (-normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - z) ≤
      posPart (-normalizedLoad x t i - z) + 1 := by
    calc posPart (-normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - z)
        ≤ posPart ((-normalizedLoad x t i - z) + 1) := posPart_mono (by linarith)
      _ ≤ posPart (-normalizedLoad x t i - z) + posPart 1 := posPart_add_le _ _
      _ = posPart (-normalizedLoad x t i - z) + 1 := by rw [posPart_eq_self zero_le_one]
  have hpos :
      Real.exp (α * posPart (normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - z)) ≤
      Real.exp α * Real.exp (α * posPart (normalizedLoad x t i - z)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hneg :
      Real.exp (α * posPart (-normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - z)) ≤
      Real.exp α * Real.exp (α * posPart (-normalizedLoad x t i - z)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-! ### One-sided super-exponential potential `Φ(φ, z)` -/

/-- One-sided super-exponential potential `Φ(φ, z, y) = ∑_i exp (φ (y_i - z)^+)`. -/
def superExpPotential {n : ℕ} (φ z : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, Real.exp (φ * posPart (y i - z))

theorem superExpPotential_def {n : ℕ} (φ z : ℝ) (y : Fin n → ℝ) :
    superExpPotential φ z y = ∑ i, Real.exp (φ * posPart (y i - z)) := by rfl

/-- `superExpPotential` is invariant under permuting coordinates. -/
theorem superExpPotential_perm {n : ℕ} (φ z : ℝ) (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    superExpPotential φ z (y ∘ σ) = superExpPotential φ z y := by
  simpa only [superExpPotential_def, Function.comp_apply] using
    Equiv.sum_comp σ (fun i ↦ Real.exp (φ * posPart (y i - z)))

/-- Sorting normalized loads does not change `superExpPotential`. -/
theorem superExpPotential_sortedNormalizedLoad {n : ℕ} (φ z : ℝ) (x : Fin n → ℕ) (t : ℕ) :
    superExpPotential φ z (sortedNormalizedLoad x t) =
      superExpPotential φ z (normalizedLoad x t) := by
  rw [sortedNormalizedLoad_eq_comp_rankPerm]
  exact superExpPotential_perm φ z (normalizedLoad x t) (rankPerm x)

@[simp]
theorem superExpPotential_zero {n : ℕ} (φ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    superExpPotential φ z (0 : Fin n → ℝ) = (n : ℝ) := by
  have hneg : -z ≤ 0 := by linarith
  simp only [superExpPotential_def, Pi.zero_apply, zero_sub, posPart_eq_zero hneg, mul_zero,
    Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Universal lower bound `n ≤ Φ(φ, z, y)` whenever `0 ≤ φ`. -/
theorem n_le_superExpPotential {n : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (z : ℝ) (y : Fin n → ℝ) :
    (n : ℝ) ≤ superExpPotential φ z y := by
  rw [superExpPotential_def]
  calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ ≤ ∑ i : Fin n, Real.exp (φ * posPart (y i - z)) :=
        Finset.sum_le_sum (fun i _ ↦ Real.one_le_exp (mul_nonneg hφ (posPart_nonneg _)))

/-- The one-sided super-exponential potential is strictly positive whenever `0 < n`. -/
theorem superExpPotential_pos {n : ℕ} (hn : 0 < n) (φ z : ℝ) (y : Fin n → ℝ) :
    0 < superExpPotential φ z y := by
  rw [superExpPotential_def]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- The one-sided super-exponential potential is dominated by `shiftedCoshPotential`. -/
theorem superExpPotential_le_shiftedCoshPotential {n : ℕ} (φ z : ℝ) (y : Fin n → ℝ) :
    superExpPotential φ z y ≤ shiftedCoshPotential φ z y := by
  rw [superExpPotential_def, shiftedCoshPotential_def]
  exact Finset.sum_le_sum (fun i _ ↦ by linarith [Real.exp_pos (φ * posPart (-y i - z))])

/-- Single-coordinate exponential bound `exp (φ (y_i - z)^+) ≤ Φ(φ, z, y)`. -/
theorem exp_mul_posPart_sub_le_superExpPotential {n : ℕ} (φ z : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    Real.exp (φ * posPart (y i - z)) ≤ superExpPotential φ z y := by
  rw [superExpPotential_def]
  exact Finset.single_le_sum (f := fun j ↦ Real.exp (φ * posPart (y j - z)))
    (fun j _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)

/-- Logarithmic upper bound on `gap` in terms of `superExpPotential`:
`gap x t ≤ z + log (Φ(φ, z, y)) / φ` for `0 < n` and `0 < φ`. -/
theorem gap_le_add_log_superExpPotential {n : ℕ} (hn : 0 < n) {φ : ℝ} (hφ : 0 < φ) (z : ℝ)
    (x : Fin n → ℕ) (t : ℕ) :
    gap x t ≤ z + Real.log (superExpPotential φ z (normalizedLoad x t)) / φ := by
  obtain ⟨i, hi⟩ := exists_normalizedLoad_eq_gap hn x t
  have h1 : φ * (normalizedLoad x t i - z) ≤ φ * posPart (normalizedLoad x t i - z) :=
    mul_le_mul_of_nonneg_left (le_posPart _) hφ.le
  have h2 : φ * posPart (normalizedLoad x t i - z) ≤
      Real.log (superExpPotential φ z (normalizedLoad x t)) :=
    (Real.le_log_iff_exp_le (superExpPotential_pos hn φ z (normalizedLoad x t))).mpr
      (exp_mul_posPart_sub_le_superExpPotential φ z (normalizedLoad x t) i)
  have h3 : normalizedLoad x t i - z ≤
      Real.log (superExpPotential φ z (normalizedLoad x t)) / φ :=
    (le_div_iff₀' hφ).mpr (h1.trans h2)
  linarith

/-- Markov-type counting bound for heavily loaded bins: for `0 ≤ φ` and `0 ≤ c`,
`|{i | z + c ≤ y_i}| · exp (φ c) ≤ Φ(φ, z, y)`. -/
theorem card_ge_le_of_superExpPotential {n : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (z : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (y : Fin n → ℝ) :
    ((Finset.univ.filter (fun i ↦ z + c ≤ y i)).card : ℝ) * Real.exp (φ * c) ≤
      superExpPotential φ z y := by
  rw [superExpPotential_def]
  let S := Finset.univ.filter (fun i ↦ z + c ≤ y i)
  calc (S.card : ℝ) * Real.exp (φ * c)
      = ∑ _i ∈ S, Real.exp (φ * c) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, Real.exp (φ * posPart (y i - z)) := by
          refine Finset.sum_le_sum (fun i hi ↦ ?_)
          have hy : z + c ≤ y i := (Finset.mem_filter.mp hi).2
          have hc_le : c ≤ posPart (y i - z) := by
            calc c = posPart c := (posPart_eq_self hc).symm
              _ ≤ posPart (y i - z) := posPart_mono (by linarith)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_le hφ)
    _ ≤ ∑ i : Fin n, Real.exp (φ * posPart (y i - z)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun i ↦ Real.exp_nonneg _)

/-- Multiplicative one-step smoothness of `superExpPotential`: allocating one ball to any bin
multiplies `Φ(φ, z, ·)` by at most `exp φ` for `0 ≤ φ`. -/
theorem superExpPotential_update_le {n : ℕ} (hn : 0 < n) {φ : ℝ} (hφ : 0 ≤ φ) (z : ℝ)
    (x : Fin n → ℕ) (t : ℕ) (b : Fin n) :
    superExpPotential φ z (normalizedLoad (Function.update x b (x b + 1)) (t + 1)) ≤
      Real.exp φ * superExpPotential φ z (normalizedLoad x t) := by
  rw [superExpPotential_def, superExpPotential_def, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  have hdiff := abs_normalizedLoad_update_sub_le hn x t b i
  rw [abs_le] at hdiff
  have hp : posPart (normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - z) ≤
      posPart (normalizedLoad x t i - z) + 1 := by
    calc posPart (normalizedLoad (Function.update x b (x b + 1)) (t + 1) i - z)
        ≤ posPart ((normalizedLoad x t i - z) + 1) := posPart_mono (by linarith)
      _ ≤ posPart (normalizedLoad x t i - z) + posPart 1 := posPart_add_le _ _
      _ = posPart (normalizedLoad x t i - z) + 1 := by rw [posPart_eq_self zero_le_one]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-! ### Process-level potential observables, measurability, and integrability -/

namespace AllocationProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}

/-- Maximum absolute normalized load of `P` after `t` allocations. -/
def maxAbsNormLoadAt (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) : ℝ :=
  maxAbsNormLoad (P.normLoad t ω)

theorem maxAbsNormLoadAt_def (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) :
    P.maxAbsNormLoadAt t ω = maxAbsNormLoad (P.normLoad t ω) := by rfl

theorem stronglyMeasurable_maxAbsNormLoadAt (P : AllocationProcess μ ℱ n) (t : ℕ) :
    StronglyMeasurable[ℱ t] (P.maxAbsNormLoadAt t) := by
  have heq : P.maxAbsNormLoadAt t = fun ω ↦ maxAbsNormLoad (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [maxAbsNormLoadAt_def, normLoad_def]
  rw [heq]
  exact P.stronglyMeasurable_comp_load t (fun x ↦ maxAbsNormLoad (normalizedLoad x t))

theorem integrable_maxAbsNormLoadAt [IsFiniteMeasure μ] (P : AllocationProcess μ ℱ n) (t : ℕ) :
    Integrable (P.maxAbsNormLoadAt t) μ := by
  have heq : P.maxAbsNormLoadAt t = fun ω ↦ maxAbsNormLoad (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [maxAbsNormLoadAt_def, normLoad_def]
  rw [heq]
  exact P.integrable_comp_load t (fun x ↦ maxAbsNormLoad (normalizedLoad x t))

/-- Absolute value potential `Δ` of `P` after `t` allocations. -/
def absPotentialAt (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) : ℝ :=
  absPotential (P.normLoad t ω)

theorem absPotentialAt_def (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) :
    P.absPotentialAt t ω = absPotential (P.normLoad t ω) := by rfl

theorem stronglyMeasurable_absPotentialAt (P : AllocationProcess μ ℱ n) (t : ℕ) :
    StronglyMeasurable[ℱ t] (P.absPotentialAt t) := by
  have heq : P.absPotentialAt t = fun ω ↦ absPotential (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [absPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.stronglyMeasurable_comp_load t (fun x ↦ absPotential (normalizedLoad x t))

theorem integrable_absPotentialAt [IsFiniteMeasure μ] (P : AllocationProcess μ ℱ n) (t : ℕ) :
    Integrable (P.absPotentialAt t) μ := by
  have heq : P.absPotentialAt t = fun ω ↦ absPotential (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [absPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.integrable_comp_load t (fun x ↦ absPotential (normalizedLoad x t))

/-- Quadratic potential `Υ` of `P` after `t` allocations. -/
def quadPotentialAt (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) : ℝ :=
  quadPotential (P.normLoad t ω)

theorem quadPotentialAt_def (P : AllocationProcess μ ℱ n) (t : ℕ) (ω : Ω) :
    P.quadPotentialAt t ω = quadPotential (P.normLoad t ω) := by rfl

theorem stronglyMeasurable_quadPotentialAt (P : AllocationProcess μ ℱ n) (t : ℕ) :
    StronglyMeasurable[ℱ t] (P.quadPotentialAt t) := by
  have heq : P.quadPotentialAt t = fun ω ↦ quadPotential (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [quadPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.stronglyMeasurable_comp_load t (fun x ↦ quadPotential (normalizedLoad x t))

theorem integrable_quadPotentialAt [IsFiniteMeasure μ] (P : AllocationProcess μ ℱ n) (t : ℕ) :
    Integrable (P.quadPotentialAt t) μ := by
  have heq : P.quadPotentialAt t = fun ω ↦ quadPotential (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [quadPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.integrable_comp_load t (fun x ↦ quadPotential (normalizedLoad x t))

/-- Hyperbolic cosine potential `Γ(γ)` of `P` after `t` allocations. -/
def coshPotentialAt (P : AllocationProcess μ ℱ n) (γ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  coshPotential γ (P.normLoad t ω)

theorem coshPotentialAt_def (P : AllocationProcess μ ℱ n) (γ : ℝ) (t : ℕ) (ω : Ω) :
    P.coshPotentialAt γ t ω = coshPotential γ (P.normLoad t ω) := by rfl

theorem stronglyMeasurable_coshPotentialAt (P : AllocationProcess μ ℱ n) (γ : ℝ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (P.coshPotentialAt γ t) := by
  have heq : P.coshPotentialAt γ t = fun ω ↦ coshPotential γ (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [coshPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.stronglyMeasurable_comp_load t (fun x ↦ coshPotential γ (normalizedLoad x t))

theorem integrable_coshPotentialAt [IsFiniteMeasure μ] (P : AllocationProcess μ ℱ n) (γ : ℝ)
    (t : ℕ) :
    Integrable (P.coshPotentialAt γ t) μ := by
  have heq : P.coshPotentialAt γ t = fun ω ↦ coshPotential γ (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [coshPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.integrable_comp_load t (fun x ↦ coshPotential γ (normalizedLoad x t))

/-- Shifted hyperbolic cosine potential `Λ(α, z)` of `P` after `t` allocations. -/
def shiftedCoshPotentialAt (P : AllocationProcess μ ℱ n) (α z : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  shiftedCoshPotential α z (P.normLoad t ω)

theorem shiftedCoshPotentialAt_def (P : AllocationProcess μ ℱ n) (α z : ℝ) (t : ℕ) (ω : Ω) :
    P.shiftedCoshPotentialAt α z t ω = shiftedCoshPotential α z (P.normLoad t ω) := by rfl

theorem stronglyMeasurable_shiftedCoshPotentialAt (P : AllocationProcess μ ℱ n) (α z : ℝ)
    (t : ℕ) :
    StronglyMeasurable[ℱ t] (P.shiftedCoshPotentialAt α z t) := by
  have heq : P.shiftedCoshPotentialAt α z t =
      fun ω ↦ shiftedCoshPotential α z (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [shiftedCoshPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.stronglyMeasurable_comp_load t (fun x ↦ shiftedCoshPotential α z (normalizedLoad x t))

theorem integrable_shiftedCoshPotentialAt [IsFiniteMeasure μ] (P : AllocationProcess μ ℱ n)
    (α z : ℝ) (t : ℕ) :
    Integrable (P.shiftedCoshPotentialAt α z t) μ := by
  have heq : P.shiftedCoshPotentialAt α z t =
      fun ω ↦ shiftedCoshPotential α z (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [shiftedCoshPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.integrable_comp_load t (fun x ↦ shiftedCoshPotential α z (normalizedLoad x t))

/-- One-sided super-exponential potential `Φ(φ, z)` of `P` after `t` allocations. -/
def superExpPotentialAt (P : AllocationProcess μ ℱ n) (φ z : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  superExpPotential φ z (P.normLoad t ω)

theorem superExpPotentialAt_def (P : AllocationProcess μ ℱ n) (φ z : ℝ) (t : ℕ) (ω : Ω) :
    P.superExpPotentialAt φ z t ω = superExpPotential φ z (P.normLoad t ω) := by rfl

theorem stronglyMeasurable_superExpPotentialAt (P : AllocationProcess μ ℱ n) (φ z : ℝ)
    (t : ℕ) :
    StronglyMeasurable[ℱ t] (P.superExpPotentialAt φ z t) := by
  have heq : P.superExpPotentialAt φ z t =
      fun ω ↦ superExpPotential φ z (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [superExpPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.stronglyMeasurable_comp_load t (fun x ↦ superExpPotential φ z (normalizedLoad x t))

theorem integrable_superExpPotentialAt [IsFiniteMeasure μ] (P : AllocationProcess μ ℱ n)
    (φ z : ℝ) (t : ℕ) :
    Integrable (P.superExpPotentialAt φ z t) μ := by
  have heq : P.superExpPotentialAt φ z t =
      fun ω ↦ superExpPotential φ z (normalizedLoad (P.load t ω) t) := by
    ext ω; rw [superExpPotentialAt_def, normLoad_def]
  rw [heq]
  exact P.integrable_comp_load t (fun x ↦ superExpPotential φ z (normalizedLoad x t))

end AllocationProcess

end

end

end ProbabilityTheory.BalancedAllocation
