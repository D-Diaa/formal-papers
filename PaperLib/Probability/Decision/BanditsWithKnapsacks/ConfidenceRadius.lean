module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Confidence Radii, Empirical Means, and UCB/LCB Estimates for Bandits with Knapsacks

This module provides deterministic confidence-radius, empirical-mean, and clamped upper/lower
confidence bound (UCB/LCB) infrastructure for finite-horizon bandits with knapsacks over `Fin T`,
`Fintype`, `Option R`, and `ℝ`:

1. **Empirical-Bernstein-style confidence radius**: `bwkConfRadius v N δ`, together with
   nonnegativity, monotonicity in the variance/mean proxy `v`, antitonicity in the sample count
   `N`, and evaluation at `v = 0`.
2. **Pull counts and empirical means**: Given an action trace `A : Fin T → α` and observation
   sequence `X : Fin T → ℝ`, we define the prefix pull count `bwkPullCount`, its positive floor
   `bwkPullCountPos`, and the empirical mean `bwkEmpMean`, proving monotonicity, single-step
   updates, total pull conservation (`sum_bwkPullCount`), and `[0, 1]` range preservation.
3. **Clamped UCB/LCB and null-resource augmentation**: We prove generic containment and
   factor-of-two error inequalities for arbitrary-radius `[0, 1]`-clamped bounds
   (`le_min_add_one_of_abs_le`, `abs_min_add_one_sub_le`, `max_sub_zero_le_of_abs_le`,
   `abs_max_sub_zero_sub_le`), and specialize them to `bwkUCB`, `bwkLCB`, and `bwkAugLCB`
   (extending resource LCBs to `Option R` with `0` for the null resource `none`).

## Main declarations

- `ProbabilityTheory.bwkConfRadius`: confidence radius
  $\sqrt{2 v \log(1/\delta) / N} + 4 \log(1/\delta) / N$.
- `ProbabilityTheory.bwkPullCount`, `ProbabilityTheory.bwkPullCountPos`,
  `ProbabilityTheory.bwkEmpMean`: prefix action pull counts and empirical means.
- `ProbabilityTheory.sum_bwkPullCount`: total pull count identity
  `∑ a, bwkPullCount A t a = min t T`.
- `ProbabilityTheory.le_min_add_one_of_abs_le`, `ProbabilityTheory.abs_min_add_one_sub_le`,
  `ProbabilityTheory.max_sub_zero_le_of_abs_le`, `ProbabilityTheory.abs_max_sub_zero_sub_le`:
  generic containment and factor-of-two error inequalities for `[0, 1]`-clamped confidence bounds
  of arbitrary radius.
- `ProbabilityTheory.bwkUCB`, `ProbabilityTheory.bwkLCB`, `ProbabilityTheory.bwkAugLCB`:
  clamped UCB, LCB, and null-augmented LCB estimators.
- `ProbabilityTheory.le_bwkUCB_of_abs_le`, `ProbabilityTheory.abs_bwkUCB_sub_le`,
  `ProbabilityTheory.bwkLCB_le_of_abs_le`, `ProbabilityTheory.abs_bwkLCB_sub_le`:
  containment and error-bound inequalities for `bwkUCB` and `bwkLCB`.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Confidence Radius -/

section ConfidenceRadius

/-- Confidence radius `√(2 v log(1 / δ) / N) + 4 log(1 / δ) / N` used to construct empirical
upper and lower confidence bounds in bandits with knapsacks. -/
noncomputable def bwkConfRadius (v N δ : ℝ) : ℝ :=
  Real.sqrt (2 * v * Real.log (1 / δ) / N) + 4 * Real.log (1 / δ) / N

/-- Definitional unfolding of `ProbabilityTheory.bwkConfRadius`. -/
lemma bwkConfRadius_def (v N δ : ℝ) :
    bwkConfRadius v N δ =
      Real.sqrt (2 * v * Real.log (1 / δ) / N) + 4 * Real.log (1 / δ) / N := by rfl

private lemma log_one_div_nonneg {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ Real.log (1 / δ) :=
  Real.log_nonneg (one_le_one_div hδ.1 hδ.2)

private lemma log_one_div_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < Real.log (1 / δ) :=
  Real.log_pos (one_lt_one_div hδ₀ hδ₁)

/-- For `N ≥ 0` and `δ ∈ (0, 1]`, the confidence radius `bwkConfRadius v N δ` is nonnegative. -/
lemma bwkConfRadius_nonneg (v : ℝ) {N δ : ℝ} (hN : 0 ≤ N) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ bwkConfRadius v N δ := by
  rw [bwkConfRadius_def]
  have hlog : 0 ≤ Real.log (1 / δ) := log_one_div_nonneg hδ
  exact add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by positivity) hN)

/-- For `N > 0` and `δ ∈ (0, 1)`, the confidence radius `bwkConfRadius v N δ` is strictly
positive. -/
lemma bwkConfRadius_pos (v : ℝ) {N δ : ℝ} (hN : 0 < N) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < bwkConfRadius v N δ := by
  rw [bwkConfRadius_def]
  have hlog : 0 < Real.log (1 / δ) := log_one_div_pos hδ₀ hδ₁
  exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (div_pos (by positivity) hN)

/-- Monotonicity of `bwkConfRadius` in its first argument `v` for `N ≥ 0` and `δ ∈ (0, 1]`. -/
lemma bwkConfRadius_mono_left {v₁ v₂ N δ : ℝ} (hv : v₁ ≤ v₂) (hN : 0 ≤ N)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    bwkConfRadius v₁ N δ ≤ bwkConfRadius v₂ N δ := by
  rw [bwkConfRadius_def, bwkConfRadius_def]
  refine add_le_add (Real.sqrt_le_sqrt ?_) le_rfl
  have hlog : 0 ≤ Real.log (1 / δ) := log_one_div_nonneg hδ
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hlog) hN

/-- Antitonicity of `bwkConfRadius` in the sample count `N > 0` for `v ≥ 0` and `δ ∈ (0, 1]`. -/
lemma bwkConfRadius_anti_middle {v N₁ N₂ δ : ℝ} (hv : 0 ≤ v) (hN₁ : 0 < N₁) (hN : N₁ ≤ N₂)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    bwkConfRadius v N₂ δ ≤ bwkConfRadius v N₁ δ := by
  rw [bwkConfRadius_def, bwkConfRadius_def]
  have hlog : 0 ≤ Real.log (1 / δ) := log_one_div_nonneg hδ
  refine add_le_add (Real.sqrt_le_sqrt ?_) ?_
  · exact div_le_div_of_nonneg_left (by positivity) hN₁ hN
  · exact div_le_div_of_nonneg_left (by positivity) hN₁ hN

@[simp]
lemma bwkConfRadius_zero_left (N δ : ℝ) :
    bwkConfRadius 0 N δ = 4 * Real.log (1 / δ) / N := by
  simp [bwkConfRadius_def]

end ConfidenceRadius

/-! ### Pull Counts and Empirical Means -/

section PullCountsAndEmpiricalMeans

variable {α : Type*} [DecidableEq α] {T : ℕ}

/-- Number of rounds `s < t` in which action `a` was selected along the action trace
`A : Fin T → α`. -/
def bwkPullCount (A : Fin T → α) (t : ℕ) (a : α) : ℕ :=
  ∑ s : Fin T, if (s : ℕ) < t ∧ A s = a then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.bwkPullCount`. -/
lemma bwkPullCount_def (A : Fin T → α) (t : ℕ) (a : α) :
    bwkPullCount A t a = ∑ s : Fin T, if (s : ℕ) < t ∧ A s = a then 1 else 0 := by rfl

@[simp]
lemma bwkPullCount_zero (A : Fin T → α) (a : α) : bwkPullCount A 0 a = 0 := by
  simp [bwkPullCount_def]

private lemma sum_fin_lt_eq_min (T t : ℕ) :
    (∑ s : Fin T, if (s : ℕ) < t then (1 : ℕ) else 0) = min t T := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t < T
    · have hterm :
          (∑ s : Fin T, if (s : ℕ) < t + 1 then (1 : ℕ) else 0) =
            ∑ s : Fin T,
              ((if (s : ℕ) < t then (1 : ℕ) else 0) + if s = ⟨t, ht⟩ then 1 else 0) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hlt : (s : ℕ) < t
        · have hne : s ≠ ⟨t, ht⟩ := fun h ↦ by simp [h] at hlt
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : s = ⟨t, ht⟩
          · subst heq; simp
          · have hnot : ¬ (s : ℕ) < t + 1 := by
              intro h
              have hval : (s : ℕ) = t := by omega
              exact heq (Fin.ext hval)
            simp [hlt, heq, hnot]
      rw [hterm, Finset.sum_add_distrib, ih]
      simp [Nat.min_eq_left (Nat.le_of_lt ht), Nat.min_eq_left (Nat.succ_le_of_lt ht)]
    · have hge : T ≤ t := Nat.le_of_not_lt ht
      have hconst : (∑ s : Fin T, if (s : ℕ) < t + 1 then (1 : ℕ) else 0) = T := by
        calc
          (∑ s : Fin T, if (s : ℕ) < t + 1 then (1 : ℕ) else 0) =
              ∑ _s : Fin T, (1 : ℕ) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (lt_of_lt_of_le s.isLt (Nat.le_succ_of_le hge))
              h)]
          _ = T := by simp
      rw [hconst, Nat.min_eq_right (Nat.le_succ_of_le hge)]

/-- Any action's pull count before round `t` is bounded above by `min t T`. -/
lemma bwkPullCount_le (A : Fin T → α) (t : ℕ) (a : α) :
    bwkPullCount A t a ≤ min t T := by
  rw [bwkPullCount_def, ← sum_fin_lt_eq_min T t]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd h₁.1 h₂
  · exact Nat.zero_le 1
  · exact le_rfl

/-- Pull counts are monotone nondecreasing in the round index `t`. -/
lemma bwkPullCount_mono (A : Fin T → α) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (a : α) :
    bwkPullCount A t₁ a ≤ bwkPullCount A t₂ a := by
  rw [bwkPullCount_def, bwkPullCount_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd ⟨lt_of_lt_of_le h₁.1 ht, h₁.2⟩ h₂
  · exact Nat.zero_le 1
  · exact le_rfl

/-- One-step recurrence for the pull count at a valid round `t < T`. -/
lemma bwkPullCount_succ_of_lt (A : Fin T → α) {t : ℕ} (ht : t < T) (a : α) :
    bwkPullCount A (t + 1) a = bwkPullCount A t a + if A ⟨t, ht⟩ = a then 1 else 0 := by
  rw [bwkPullCount_def, bwkPullCount_def]
  have hterm :
      (∑ s : Fin T, if (s : ℕ) < t + 1 ∧ A s = a then (1 : ℕ) else 0) =
        ∑ s : Fin T,
          ((if (s : ℕ) < t ∧ A s = a then (1 : ℕ) else 0) +
            if s = ⟨t, ht⟩ ∧ A s = a then 1 else 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hlt : (s : ℕ) < t
    · have hne : s ≠ ⟨t, ht⟩ := fun h ↦ by simp [h] at hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : s = ⟨t, ht⟩
      · subst heq; simp
      · have hnot : ¬ (s : ℕ) < t + 1 := by
          intro h
          have hval : (s : ℕ) = t := by omega
          exact heq (Fin.ext hval)
        simp [hlt, heq, hnot]
  rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨t, ht⟩]
  · simp
  · intro s _ hs
    simp [hs]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Total pull conservation: summing `bwkPullCount A t a` over all actions `a` yields `min t T`. -/
lemma sum_bwkPullCount [Fintype α] (A : Fin T → α) (t : ℕ) :
    ∑ a : α, bwkPullCount A t a = min t T := by
  simp_rw [bwkPullCount_def]
  rw [Finset.sum_comm, ← sum_fin_lt_eq_min T t]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hlt : (s : ℕ) < t
  · simp [hlt]
  · simp [hlt]

/-- Positive denominator `max (bwkPullCount A t a) 1` used to guard empirical means before an
action has been pulled. -/
def bwkPullCountPos (A : Fin T → α) (t : ℕ) (a : α) : ℕ :=
  max (bwkPullCount A t a) 1

/-- Definitional unfolding of `ProbabilityTheory.bwkPullCountPos`. -/
lemma bwkPullCountPos_def (A : Fin T → α) (t : ℕ) (a : α) :
    bwkPullCountPos A t a = max (bwkPullCount A t a) 1 := by rfl

/-- The floored pull count `bwkPullCountPos A t a` is strictly positive. -/
lemma bwkPullCountPos_pos (A : Fin T → α) (t : ℕ) (a : α) :
    0 < bwkPullCountPos A t a := by
  rw [bwkPullCountPos_def]
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

/-- The true pull count is bounded above by its positive floor. -/
lemma bwkPullCount_le_bwkPullCountPos (A : Fin T → α) (t : ℕ) (a : α) :
    bwkPullCount A t a ≤ bwkPullCountPos A t a := by
  rw [bwkPullCountPos_def]
  exact le_max_left _ _

/-- Empirical mean of observations `X` on rounds `s < t` where action `a` was played, normalized
by `bwkPullCountPos A t a` (so that it evaluates to `0` when `a` has not yet been played). -/
noncomputable def bwkEmpMean (A : Fin T → α) (X : Fin T → ℝ) (t : ℕ) (a : α) : ℝ :=
  (∑ s : Fin T, if (s : ℕ) < t ∧ A s = a then X s else 0) / (bwkPullCountPos A t a : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.bwkEmpMean`. -/
lemma bwkEmpMean_def (A : Fin T → α) (X : Fin T → ℝ) (t : ℕ) (a : α) :
    bwkEmpMean A X t a =
      (∑ s : Fin T, if (s : ℕ) < t ∧ A s = a then X s else 0) / (bwkPullCountPos A t a : ℝ) :=
  by rfl

@[simp]
lemma bwkEmpMean_zero (A : Fin T → α) (X : Fin T → ℝ) (a : α) :
    bwkEmpMean A X 0 a = 0 := by
  simp [bwkEmpMean_def]

/-- Nonnegativity of the empirical mean for nonnegative observations. -/
lemma bwkEmpMean_nonneg (A : Fin T → α) {X : Fin T → ℝ} (hX : ∀ s, 0 ≤ X s) (t : ℕ) (a : α) :
    0 ≤ bwkEmpMean A X t a := by
  rw [bwkEmpMean_def]
  refine div_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact hX s
  · exact le_rfl

/-- Upper bound `bwkEmpMean A X t a ≤ 1` when every observation satisfies `X s ≤ 1`. -/
lemma bwkEmpMean_le_one (A : Fin T → α) {X : Fin T → ℝ} (hX : ∀ s, X s ≤ 1) (t : ℕ) (a : α) :
    bwkEmpMean A X t a ≤ 1 := by
  rw [bwkEmpMean_def]
  have hpos : (0 : ℝ) < (bwkPullCountPos A t a : ℝ) :=
    Nat.cast_pos.mpr (bwkPullCountPos_pos A t a)
  rw [div_le_one hpos]
  have hsum :
      (∑ s : Fin T, if (s : ℕ) < t ∧ A s = a then X s else 0) ≤
        ∑ s : Fin T, if (s : ℕ) < t ∧ A s = a then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs
    · exact hX s
    · exact le_rfl
  have hcast :
      (∑ s : Fin T, if (s : ℕ) < t ∧ A s = a then (1 : ℝ) else 0) =
        (bwkPullCount A t a : ℝ) := by
    rw [bwkPullCount_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  calc
    (∑ s : Fin T, if (s : ℕ) < t ∧ A s = a then X s else 0) ≤ (bwkPullCount A t a : ℝ) := by
      rwa [← hcast]
    _ ≤ (bwkPullCountPos A t a : ℝ) :=
      Nat.cast_le.mpr (bwkPullCount_le_bwkPullCountPos A t a)

/-- When all observations lie in `[0, 1]`, the empirical mean lies in `[0, 1]`. -/
lemma bwkEmpMean_mem_Icc (A : Fin T → α) {X : Fin T → ℝ}
    (hX : ∀ s, X s ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (a : α) :
    bwkEmpMean A X t a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bwkEmpMean_nonneg A (fun s ↦ (hX s).1) t a, bwkEmpMean_le_one A (fun s ↦ (hX s).2) t a⟩

end PullCountsAndEmpiricalMeans

/-! ### Clamped UCB, LCB, and Null-Augmented LCB -/

section ClampedBounds

/-- Generic optimism containment for a `[0, 1]`-clamped upper confidence bound with radius `w`:
if `r ≤ 1` and `|rHat - r| ≤ w`, then `r ≤ min (rHat + w) 1`. -/
lemma le_min_add_one_of_abs_le {r rHat w : ℝ} (hr : r ≤ 1) (habs : |rHat - r| ≤ w) :
    r ≤ min (rHat + w) 1 := by
  refine le_min ?_ hr
  have hsub : -(rHat - r) ≤ w := le_trans (neg_le_abs _) habs
  linarith

/-- Generic error bound for a `[0, 1]`-clamped upper confidence bound with radius `w`:
if `r ≤ 1` and `|rHat - r| ≤ w`, then `|min (rHat + w) 1 - r| ≤ 2 * w`. -/
theorem abs_min_add_one_sub_le {r rHat w : ℝ} (hr : r ≤ 1) (habs : |rHat - r| ≤ w) :
    |min (rHat + w) 1 - r| ≤ 2 * w := by
  have hlo : r ≤ min (rHat + w) 1 := le_min_add_one_of_abs_le hr habs
  have hhi : min (rHat + w) 1 ≤ rHat + w := min_le_left _ _
  have hsub : rHat - r ≤ w := le_trans (le_abs_self _) habs
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Generic pessimism containment for a `[0, 1]`-clamped lower confidence bound with radius `w`:
if `0 ≤ c` and `|cHat - c| ≤ w`, then `max (cHat - w) 0 ≤ c`. -/
lemma max_sub_zero_le_of_abs_le {c cHat w : ℝ} (hc : 0 ≤ c) (habs : |cHat - c| ≤ w) :
    max (cHat - w) 0 ≤ c := by
  refine max_le ?_ hc
  have hsub : cHat - c ≤ w := le_trans (le_abs_self _) habs
  linarith

/-- Generic error bound for a `[0, 1]`-clamped lower confidence bound with radius `w`:
if `0 ≤ c` and `|cHat - c| ≤ w`, then `|max (cHat - w) 0 - c| ≤ 2 * w`. -/
theorem abs_max_sub_zero_sub_le {c cHat w : ℝ} (hc : 0 ≤ c) (habs : |cHat - c| ≤ w) :
    |max (cHat - w) 0 - c| ≤ 2 * w := by
  have hhi : max (cHat - w) 0 ≤ c := max_sub_zero_le_of_abs_le hc habs
  have hlo : cHat - w ≤ max (cHat - w) 0 := le_max_left _ _
  have hsub : -(cHat - c) ≤ w := le_trans (neg_le_abs _) habs
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
  linarith

/-- Upper confidence bound clamped to `1` from above, using the positive sample count `max N 1`. -/
noncomputable def bwkUCB (rHat : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  min (rHat + bwkConfRadius rHat (max N 1 : ℕ) δ) 1

/-- Definitional unfolding of `ProbabilityTheory.bwkUCB`. -/
lemma bwkUCB_def (rHat : ℝ) (N : ℕ) (δ : ℝ) :
    bwkUCB rHat N δ = min (rHat + bwkConfRadius rHat (max N 1 : ℕ) δ) 1 := by rfl

/-- The clamped UCB is always at most `1`. -/
lemma bwkUCB_le_one (rHat : ℝ) (N : ℕ) (δ : ℝ) : bwkUCB rHat N δ ≤ 1 := by
  rw [bwkUCB_def]
  exact min_le_right _ _

/-- For `rHat ≥ 0` and `δ ∈ (0, 1]`, the clamped UCB is nonnegative. -/
lemma bwkUCB_nonneg {rHat : ℝ} (hr : 0 ≤ rHat) (N : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ bwkUCB rHat N δ := by
  rw [bwkUCB_def]
  exact le_min (add_nonneg hr (bwkConfRadius_nonneg rHat (Nat.cast_nonneg _) hδ)) zero_le_one

/-- For `rHat ≥ 0` and `δ ∈ (0, 1]`, the clamped UCB lies in `[0, 1]`. -/
lemma bwkUCB_mem_Icc {rHat : ℝ} (hr : 0 ≤ rHat) (N : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    bwkUCB rHat N δ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bwkUCB_nonneg hr N hδ, bwkUCB_le_one rHat N δ⟩

/-- Optimism containment: if `r ≤ 1` and `|rHat - r|` is bounded by the confidence radius, then
`r ≤ bwkUCB rHat N δ`. -/
lemma le_bwkUCB_of_abs_le {r rHat : ℝ} {N : ℕ} {δ : ℝ} (hr : r ≤ 1)
    (habs : |rHat - r| ≤ bwkConfRadius rHat (max N 1 : ℕ) δ) :
    r ≤ bwkUCB rHat N δ := by
  rw [bwkUCB_def]
  exact le_min_add_one_of_abs_le hr habs

/-- Clamped UCB error bound: if `r ≤ 1` and `|rHat - r| ≤ rad`, then
`|bwkUCB rHat N δ - r| ≤ 2 * rad`. -/
theorem abs_bwkUCB_sub_le {r rHat : ℝ} {N : ℕ} {δ : ℝ} (hr : r ≤ 1)
    (habs : |rHat - r| ≤ bwkConfRadius rHat (max N 1 : ℕ) δ) :
    |bwkUCB rHat N δ - r| ≤ 2 * bwkConfRadius rHat (max N 1 : ℕ) δ := by
  rw [bwkUCB_def]
  exact abs_min_add_one_sub_le hr habs

/-- Lower confidence bound clamped to `0` from below, using the positive sample count `max N 1`. -/
noncomputable def bwkLCB (cHat : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  max (cHat - bwkConfRadius cHat (max N 1 : ℕ) δ) 0

/-- Definitional unfolding of `ProbabilityTheory.bwkLCB`. -/
lemma bwkLCB_def (cHat : ℝ) (N : ℕ) (δ : ℝ) :
    bwkLCB cHat N δ = max (cHat - bwkConfRadius cHat (max N 1 : ℕ) δ) 0 := by rfl

/-- The clamped LCB is always nonnegative. -/
lemma bwkLCB_nonneg (cHat : ℝ) (N : ℕ) (δ : ℝ) : 0 ≤ bwkLCB cHat N δ := by
  rw [bwkLCB_def]
  exact le_max_right _ _

/-- For `cHat ≤ 1` and `δ ∈ (0, 1]`, the clamped LCB is at most `1`. -/
lemma bwkLCB_le_one {cHat : ℝ} (hc : cHat ≤ 1) (N : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    bwkLCB cHat N δ ≤ 1 := by
  rw [bwkLCB_def]
  have hrad : 0 ≤ bwkConfRadius cHat (max N 1 : ℕ) δ :=
    bwkConfRadius_nonneg cHat (Nat.cast_nonneg _) hδ
  exact max_le (by linarith) zero_le_one

/-- For `cHat ≤ 1` and `δ ∈ (0, 1]`, the clamped LCB lies in `[0, 1]`. -/
lemma bwkLCB_mem_Icc {cHat : ℝ} (hc : cHat ≤ 1) (N : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    bwkLCB cHat N δ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bwkLCB_nonneg cHat N δ, bwkLCB_le_one hc N hδ⟩

/-- Pessimism containment: if `0 ≤ c` and `|cHat - c|` is bounded by the confidence radius, then
`bwkLCB cHat N δ ≤ c`. -/
lemma bwkLCB_le_of_abs_le {c cHat : ℝ} {N : ℕ} {δ : ℝ} (hc : 0 ≤ c)
    (habs : |cHat - c| ≤ bwkConfRadius cHat (max N 1 : ℕ) δ) :
    bwkLCB cHat N δ ≤ c := by
  rw [bwkLCB_def]
  exact max_sub_zero_le_of_abs_le hc habs

/-- Clamped LCB error bound: if `0 ≤ c` and `|cHat - c| ≤ rad`, then
`|bwkLCB cHat N δ - c| ≤ 2 * rad`. -/
theorem abs_bwkLCB_sub_le {c cHat : ℝ} {N : ℕ} {δ : ℝ} (hc : 0 ≤ c)
    (habs : |cHat - c| ≤ bwkConfRadius cHat (max N 1 : ℕ) δ) :
    |bwkLCB cHat N δ - c| ≤ 2 * bwkConfRadius cHat (max N 1 : ℕ) δ := by
  rw [bwkLCB_def]
  exact abs_max_sub_zero_sub_le hc habs

/-- Resource LCB vector augmented with a null resource `none` whose lower confidence bound is
`0`. -/
noncomputable def bwkAugLCB {R : Type*} (cHat : R → ℝ) (N : ℕ) (δ : ℝ) : Option R → ℝ
  | some i => bwkLCB (cHat i) N δ
  | none => 0

/-- Definitional unfolding of `ProbabilityTheory.bwkAugLCB`. -/
lemma bwkAugLCB_def {R : Type*} (cHat : R → ℝ) (N : ℕ) (δ : ℝ) (i : Option R) :
    bwkAugLCB cHat N δ i = match i with
      | some r => bwkLCB (cHat r) N δ
      | none => 0 := by
  cases i <;> rfl

@[simp]
lemma bwkAugLCB_some {R : Type*} (cHat : R → ℝ) (N : ℕ) (δ : ℝ) (i : R) :
    bwkAugLCB cHat N δ (some i) = bwkLCB (cHat i) N δ := by rfl

@[simp]
lemma bwkAugLCB_none {R : Type*} (cHat : R → ℝ) (N : ℕ) (δ : ℝ) :
    bwkAugLCB cHat N δ none = 0 := by rfl

/-- Every coordinate of `bwkAugLCB` lies in `[0, 1]` whenever `cHat i ≤ 1` and `δ ∈ (0, 1]`. -/
lemma bwkAugLCB_mem_Icc {R : Type*} {cHat : R → ℝ} (hc : ∀ i, cHat i ≤ 1) (N : ℕ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (i : Option R) :
    bwkAugLCB cHat N δ i ∈ Set.Icc (0 : ℝ) 1 := by
  cases i with
  | none =>
    simp
  | some r =>
    exact bwkLCB_mem_Icc (hc r) N hδ

end ClampedBounds

/-! ### Non-Vacuity Witness -/

section NonVacuity

/-- Concrete two-action, three-step non-vacuity witness showing strictly positive confidence
radius, non-degenerate empirical mean, `[0, 1]`-valued confidence bounds, and strict separation
`bwkLCB < bwkUCB`. -/
theorem exists_nontrivial_bwkConfRadius_witness :
    ∃ (A : Fin 3 → Fin 2) (X : Fin 3 → ℝ) (δ : ℝ),
      (∀ s, X s ∈ Set.Icc (0 : ℝ) 1) ∧
      δ ∈ Set.Ioc (0 : ℝ) 1 ∧
      bwkPullCount A 3 0 = 2 ∧
      bwkEmpMean A X 3 0 = (1 : ℝ) / 2 ∧
      0 < bwkConfRadius (bwkEmpMean A X 3 0) (bwkPullCountPos A 3 0 : ℝ) δ ∧
      bwkUCB (bwkEmpMean A X 3 0) (bwkPullCount A 3 0) δ ∈ Set.Icc (0 : ℝ) 1 ∧
      bwkLCB (bwkEmpMean A X 3 0) (bwkPullCount A 3 0) δ ∈ Set.Icc (0 : ℝ) 1 ∧
      bwkLCB (bwkEmpMean A X 3 0) (bwkPullCount A 3 0) δ <
        bwkUCB (bwkEmpMean A X 3 0) (bwkPullCount A 3 0) δ := by
  let A : Fin 3 → Fin 2 := ![0, 1, 0]
  let X : Fin 3 → ℝ := ![(1 : ℝ) / 2, 1 / 4, 1 / 2]
  let δ : ℝ := Real.exp (-(1 : ℝ) / 32)
  have hX : ∀ s, X s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by fin_cases s <;> norm_num [X]
  have hδ₁ : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hδ : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _, le_of_lt hδ₁⟩
  have hpull : bwkPullCount A 3 0 = 2 := by
    rw [bwkPullCount_def, Fin.sum_univ_three]
    decide
  have hpullPos : bwkPullCountPos A 3 0 = 2 := by
    rw [bwkPullCountPos_def, hpull]
    decide
  have hmean : bwkEmpMean A X 3 0 = (1 : ℝ) / 2 := by
    rw [bwkEmpMean_def, hpullPos, Fin.sum_univ_three]
    norm_num [A, X]
  refine ⟨A, X, δ, hX, hδ, hpull, hmean, ?_, ?_, ?_, ?_⟩
  · rw [hpullPos]
    exact bwkConfRadius_pos _ (by norm_num) (Real.exp_pos _) hδ₁
  · exact bwkUCB_mem_Icc (bwkEmpMean_nonneg A (fun s ↦ (hX s).1) 3 0) _ hδ
  · exact bwkLCB_mem_Icc (bwkEmpMean_le_one A (fun s ↦ (hX s).2) 3 0) _ hδ
  · have hlog : Real.log (1 / δ) = (1 : ℝ) / 32 := by
      dsimp only [δ]
      rw [one_div, ← Real.exp_neg, Real.log_exp]
      ring
    have hrad : bwkConfRadius ((1 : ℝ) / 2) ((max 2 1 : ℕ) : ℝ) δ = (3 : ℝ) / 16 := by
      rw [bwkConfRadius_def, hlog]
      have hsq : Real.sqrt (2 * ((1 : ℝ) / 2) * (1 / 32) / ((max 2 1 : ℕ) : ℝ)) = 1 / 8 := by
        rw [show (2 * ((1 : ℝ) / 2) * (1 / 32) / ((max 2 1 : ℕ) : ℝ)) = ((1 : ℝ) / 8) ^ 2 by
          norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [hsq]
      norm_num
    rw [hpull, hmean, bwkLCB_def, bwkUCB_def, hrad]
    norm_num

end NonVacuity

end ProbabilityTheory
