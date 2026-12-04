module

public import PaperLib.Optimization.IntegerProgramming.BinaryKnapsack.Basic
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Window Knapsack and Xu's Minimum-Filling FPTAS

Formalizes the two-sided window binary knapsack problem (`L ≤ totalWeight w P ≤ c`, equivalently
`β * c ≤ totalWeight w P ≤ c` for `β ∈ [0, 1)`) and Xu's (2013) FPTAS running in time
polynomial in `n`, `1 / ε`, and `1 / (1 - β)`.

## Main definitions

- **Window knapsack problem**: `PaperLib.Optimization.IsWindowKnapsackFeasible`,
  `PaperLib.Optimization.optWindowKnapsack`, `PaperLib.Optimization.optWindowKnapsackNat`,
  `PaperLib.Optimization.IsWindowKnapsackApprox`, `PaperLib.Optimization.ceilMulRat`.
- **Unified weight-bucketed and value-scaled FPTAS**: `PaperLib.Optimization.windowBucketStep`,
  `PaperLib.Optimization.windowKnapsackApprox`, `PaperLib.Optimization.windowKnapsackApproxCapped`,
  `PaperLib.Optimization.windowKnapsackBetaApprox`,
  `PaperLib.Optimization.windowKnapsackBetaRatApprox`.

## Main results

- `PaperLib.Optimization.IsLUB_optWindowKnapsack`,
  `PaperLib.Optimization.exists_isWindowKnapsackFeasible_eq_optWindowKnapsack`,
  `PaperLib.Optimization.natCast_optWindowKnapsackNat`.
- `PaperLib.Optimization.windowKnapsackApprox_eq_none_iff`,
  `PaperLib.Optimization.windowKnapsackApprox_spec`,
  `PaperLib.Optimization.windowKnapsackApprox_isWindowKnapsackApprox`,
  `PaperLib.Optimization.windowBucket_div_le_real`,
  `PaperLib.Optimization.windowKnapsackBetaApprox_spec`,
  `PaperLib.Optimization.windowKnapsackBetaRatApprox_spec`.

## References

- E. L. Lawler, *Fast Approximation Algorithms for Knapsack Problems*, Mathematics of Operations
  Research 4(4) (1979), 339–356, DOI `10.1287/moor.4.4.339`.
- S. Martello, D. Pisinger, and P. Toth, *Dynamic Programming and Strong Bounds for the 0-1
  Knapsack Problem*, Management Science 45(3) (1999), 414–424,
  DOI `10.1287/mnsc.45.3.414`.
-/

public section

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### Section 1: Window Knapsack Formulation, Optimal Values, and Bridges -/

section WindowFormulation

/-- Two-sided window knapsack feasibility: `L ≤ totalWeight w P ∧ totalWeight w P ≤ c`. -/
def IsWindowKnapsackFeasible {ι : Type*} (w : ι → ℕ) (L c : ℕ) (P : Finset ι) : Prop :=
  L ≤ totalWeight w P ∧ totalWeight w P ≤ c

/-- Definitional unfolding lemma for `PaperLib.Optimization.IsWindowKnapsackFeasible`. -/
lemma isWindowKnapsackFeasible_def {ι : Type*} (w : ι → ℕ) (L c : ℕ) (P : Finset ι) :
    IsWindowKnapsackFeasible w L c P = (L ≤ totalWeight w P ∧ totalWeight w P ≤ c) := by rfl

/-- Characterization equivalence for `PaperLib.Optimization.IsWindowKnapsackFeasible`. -/
@[simp, grind =] lemma isWindowKnapsackFeasible_iff {ι : Type*} (w : ι → ℕ) (L c : ℕ)
    (P : Finset ι) :
    IsWindowKnapsackFeasible w L c P ↔ L ≤ totalWeight w P ∧ totalWeight w P ≤ c := by rfl

/-- Decidability of `PaperLib.Optimization.IsWindowKnapsackFeasible` on finite subsets. -/
instance instDecidablePredIsWindowKnapsackFeasible {ι : Type*} (w : ι → ℕ) (L c : ℕ) :
    DecidablePred (IsWindowKnapsackFeasible w L c) := fun P ↦
  decidable_of_iff _ (isWindowKnapsackFeasible_iff w L c P).symm

/-- Relaxing `[L₁, c₁]` to a wider window `[L₂, c₂]` preserves feasibility. -/
theorem IsWindowKnapsackFeasible.mono_bounds {ι : Type*} {w : ι → ℕ} {L₁ L₂ c₁ c₂ : ℕ}
    {P : Finset ι} (hL : L₂ ≤ L₁) (hc : c₁ ≤ c₂) (hP : IsWindowKnapsackFeasible w L₁ c₁ P) :
    IsWindowKnapsackFeasible w L₂ c₂ P :=
  ⟨le_trans hL ((isWindowKnapsackFeasible_iff _ _ _ _).mp hP).1,
   le_trans ((isWindowKnapsackFeasible_iff _ _ _ _).mp hP).2 hc⟩

/-- The empty subset `∅` is window knapsack feasible iff `L = 0`. -/
theorem isWindowKnapsackFeasible_empty_iff {ι : Type*} (w : ι → ℕ) (L c : ℕ) :
    IsWindowKnapsackFeasible w L c (∅ : Finset ι) ↔ L = 0 := by
  simp [isWindowKnapsackFeasible_iff]

/-- If `c < L`, no finite subset can be window knapsack feasible. -/
theorem not_isWindowKnapsackFeasible_of_lt {ι : Type*} (w : ι → ℕ) {L c : ℕ} (hlt : c < L)
    (P : Finset ι) : ¬ IsWindowKnapsackFeasible w L c P := by
  rw [isWindowKnapsackFeasible_iff]; intro ⟨_, _⟩; omega

/-- Compatibility between `knapsackWeight` on indicator Booleans and `totalWeight`. -/
theorem knapsackWeight_decide_mem_eq_totalWeight {n : ℕ} (w : Fin n → ℕ) (P : Finset (Fin n)) :
    knapsackWeight w (fun i ↦ decide (i ∈ P)) = totalWeight w P := by
  rw [knapsackWeight_def, totalWeight_def, ← Finset.sum_filter]; congr 1; ext i; simp

/-- Equivalence between `IsWindowKnapsackFeasible` and lower-bounded binary knapsack. -/
theorem isWindowKnapsackFeasible_iff_isBinaryKnapsackFeasible {n : ℕ} (w : Fin n → ℕ)
    (L c : ℕ) (P : Finset (Fin n)) : IsWindowKnapsackFeasible w L c P ↔
      L ≤ totalWeight w P ∧ IsBinaryKnapsackFeasible w c (fun i ↦ decide (i ∈ P)) := by
  rw [isWindowKnapsackFeasible_iff, isBinaryKnapsackFeasible_iff,
    knapsackWeight_decide_mem_eq_totalWeight]

/-- Exact integer ceiling `⌈(num / den) * c⌉` computed as `(num * c + den - 1) / den`. -/
def ceilMulRat (num den c : ℕ) : ℕ := (num * c + den - 1) / den

/-- Definitional unfolding lemma for `PaperLib.Optimization.ceilMulRat`. -/
lemma ceilMulRat_def (num den c : ℕ) : ceilMulRat num den c = (num * c + den - 1) / den := by rfl

/-- Exact integer inequality `ceilMulRat num den c ≤ k ↔ num * c ≤ k * den` for `0 < den`. -/
theorem ceilMulRat_le_iff {num den c k : ℕ} (hden : 0 < den) :
    ceilMulRat num den c ≤ k ↔ num * c ≤ k * den := by
  rw [ceilMulRat_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hden, Nat.succ_mul]; omega

/-- Rational `β = num / den` window feasibility equivalence via `ceilMulRat`. -/
theorem isWindowKnapsackFeasible_ceilMulRat_iff {ι : Type*} (w : ι → ℕ) {num den : ℕ}
    (hden : 0 < den) (c : ℕ) (P : Finset ι) :
    IsWindowKnapsackFeasible w (ceilMulRat num den c) c P ↔
      (num : ℝ) / (den : ℝ) * (c : ℝ) ≤ (totalWeight w P : ℝ) ∧
        (totalWeight w P : ℝ) ≤ (c : ℝ) := by
  rw [isWindowKnapsackFeasible_iff, ceilMulRat_le_iff hden, div_mul_eq_mul_div,
    div_le_iff₀ (Nat.cast_pos.mpr hden)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

/-- Real `β * c` window feasibility equivalence via `Nat.ceil (β * c)`. -/
theorem isWindowKnapsackFeasible_natCeil_iff {ι : Type*} (w : ι → ℕ) (β : ℝ) (c : ℕ)
    (P : Finset ι) : IsWindowKnapsackFeasible w (Nat.ceil (β * (c : ℝ))) c P ↔
      β * (c : ℝ) ≤ (totalWeight w P : ℝ) ∧ (totalWeight w P : ℝ) ≤ (c : ℝ) := by
  rw [isWindowKnapsackFeasible_iff, Nat.ceil_le, Nat.cast_le]

/-- Optimal real objective value of the window binary knapsack problem (`0` when infeasible). -/
noncomputable def optWindowKnapsack {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (L c : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧ totalValue v P = x}

/-- Definitional unfolding lemma for `PaperLib.Optimization.optWindowKnapsack`. -/
lemma optWindowKnapsack_def {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (L c : ℕ) :
    optWindowKnapsack w v L c =
      sSup {x : ℝ | ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧ totalValue v P = x} := by
  rfl

/-- When no subset is window knapsack feasible, `optWindowKnapsack w v L c = 0`. -/
theorem optWindowKnapsack_eq_zero_of_not_feasible {ι : Type*} (w : ι → ℕ) (v : ι → ℝ)
    (L c : ℕ) (h : ¬ ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P) :
    optWindowKnapsack w v L c = 0 := by
  have hemp : {x : ℝ | ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧ totalValue v P = x} =
      ∅ := by
    ext _; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨P, hP, _⟩ ↦ h ⟨P, hP⟩
  rw [optWindowKnapsack_def, hemp, Real.sSup_empty]

private lemma exists_window_max {ι α : Type*} [Finite ι] [LinearOrder α] (w : ι → ℕ)
    (f : Finset ι → α) (L c : ℕ) {P₀ : Finset ι} (hP₀ : IsWindowKnapsackFeasible w L c P₀) :
    ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧
      ∀ Q : Finset ι, IsWindowKnapsackFeasible w L c Q → f Q ≤ f P := by
  classical let _ := Fintype.ofFinite ι
  let S := Finset.univ.powerset.filter (IsWindowKnapsackFeasible w L c)
  obtain ⟨P, hPm, hPx⟩ := Finset.exists_mem_eq_sup' (s := S)
    ⟨P₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hP₀⟩⟩ f
  exact ⟨P, (Finset.mem_filter.mp hPm).2, fun Q hQ ↦ hPx ▸ Finset.le_sup' f
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hQ⟩)⟩

/-- On any feasible finite instance, `optWindowKnapsack` is the least upper bound. -/
theorem IsLUB_optWindowKnapsack {ι : Type*} [Finite ι] (w : ι → ℕ) (v : ι → ℝ) (L c : ℕ)
    (h : ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P) :
    IsLUB {x : ℝ | ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧ totalValue v P = x}
      (optWindowKnapsack w v L c) := by
  obtain ⟨P, hP, hmax⟩ := exists_window_max w (totalValue v) L c h.choose_spec
  have hlub :
      IsLUB {x : ℝ | ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧ totalValue v P = x}
        (totalValue v P) :=
    ⟨by rintro _ ⟨Q, hQ, rfl⟩; exact hmax Q hQ, fun _ hy ↦ hy ⟨P, hP, rfl⟩⟩
  rwa [optWindowKnapsack_def, hlub.csSup_eq ⟨_, P, hP, rfl⟩]

/-- Every feasible finite window knapsack instance attains `optWindowKnapsack`. -/
theorem exists_isWindowKnapsackFeasible_eq_optWindowKnapsack {ι : Type*} [Finite ι]
    (w : ι → ℕ) (v : ι → ℝ) (L c : ℕ) (h : ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P) :
    ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧
      totalValue v P = optWindowKnapsack w v L c := by
  obtain ⟨P, hP, hmax⟩ := exists_window_max w (totalValue v) L c h.choose_spec
  exact ⟨P, hP, ((IsLUB_optWindowKnapsack w v L c h).unique
    ⟨by rintro _ ⟨Q, hQ, rfl⟩; exact hmax Q hQ, fun _ hy ↦ hy ⟨P, hP, rfl⟩⟩).symm⟩

/-- Every feasible subset has value at most `optWindowKnapsack`. -/
theorem le_optWindowKnapsack_of_isWindowKnapsackFeasible {ι : Type*} [Finite ι]
    (w : ι → ℕ) (v : ι → ℝ) (L c : ℕ) {P : Finset ι} (hP : IsWindowKnapsackFeasible w L c P) :
    totalValue v P ≤ optWindowKnapsack w v L c :=
  (IsLUB_optWindowKnapsack w v L c ⟨P, hP⟩).1 ⟨P, hP, rfl⟩

/-- Optimal integer objective value of the window knapsack problem (`0` when infeasible). -/
noncomputable def optWindowKnapsackNat {ι : Type*} (w v : ι → ℕ) (L c : ℕ) : ℕ :=
  sSup {x : ℕ | ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧ totalValue v P = x}

/-- Definitional unfolding lemma for `PaperLib.Optimization.optWindowKnapsackNat`. -/
lemma optWindowKnapsackNat_def {ι : Type*} (w v : ι → ℕ) (L c : ℕ) :
    optWindowKnapsackNat w v L c =
      sSup {x : ℕ | ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧ totalValue v P = x} := by
  rfl

/-- When no subset is window knapsack feasible, `optWindowKnapsackNat w v L c = 0`. -/
theorem optWindowKnapsackNat_eq_zero_of_not_feasible {ι : Type*} (w v : ι → ℕ) (L c : ℕ)
    (h : ¬ ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P) :
    optWindowKnapsackNat w v L c = 0 := by
  have hemp : {x : ℕ | ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧ totalValue v P = x} =
      ∅ := by
    ext _; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨P, hP, _⟩ ↦ h ⟨P, hP⟩
  rw [optWindowKnapsackNat_def, hemp, csSup_empty, Nat.bot_eq_zero]

/-- Every feasible subset has natural-number value at most `optWindowKnapsackNat`. -/
theorem le_optWindowKnapsackNat_of_isWindowKnapsackFeasible {ι : Type*} [Finite ι]
    (w v : ι → ℕ) (L c : ℕ) {P : Finset ι} (hP : IsWindowKnapsackFeasible w L c P) :
    totalValue v P ≤ optWindowKnapsackNat w v L c := by
  obtain ⟨M, _, hmax⟩ := exists_window_max w (totalValue v) L c hP
  exact optWindowKnapsackNat_def w v L c ▸ le_csSup
    ⟨totalValue v M, by rintro _ ⟨Q, hQ, rfl⟩; exact hmax Q hQ⟩ ⟨P, hP, rfl⟩

/-- Every feasible finite window knapsack instance attains `optWindowKnapsackNat`. -/
theorem exists_isWindowKnapsackFeasible_eq_optWindowKnapsackNat {ι : Type*} [Finite ι]
    (w v : ι → ℕ) (L c : ℕ) (h : ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P) :
    ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P ∧
      totalValue v P = optWindowKnapsackNat w v L c := by
  obtain ⟨P, hP, hmax⟩ := exists_window_max w (totalValue v) L c h.choose_spec
  refine ⟨P, hP, le_antisymm (le_optWindowKnapsackNat_of_isWindowKnapsackFeasible w v L c hP) ?_⟩
  exact optWindowKnapsackNat_def w v L c ▸
    csSup_le ⟨totalValue v P, P, hP, rfl⟩ (by rintro _ ⟨Q, hQ, rfl⟩; exact hmax Q hQ)

/-- Real-cast compatibility `(optWindowKnapsackNat w v L c : ℝ) = optWindowKnapsack w v L c`. -/
@[simp] theorem natCast_optWindowKnapsackNat {ι : Type*} [Finite ι] (w v : ι → ℕ) (L c : ℕ) :
    (optWindowKnapsackNat w v L c : ℝ) = optWindowKnapsack w (fun i ↦ (v i : ℝ)) L c := by
  by_cases hfeas : ∃ P : Finset ι, IsWindowKnapsackFeasible w L c P
  · obtain ⟨P₁, hP₁, hv₁⟩ := exists_isWindowKnapsackFeasible_eq_optWindowKnapsackNat w v L c hfeas
    obtain ⟨P₂, hP₂, hv₂⟩ :=
      exists_isWindowKnapsackFeasible_eq_optWindowKnapsack w (fun i ↦ (v i : ℝ)) L c hfeas
    have hcast :
        ∀ P : Finset ι, ((totalValue v P : ℕ) : ℝ) = totalValue (fun i ↦ (v i : ℝ)) P :=
      fun P ↦ by simp [totalValue_def]
    have h21 := le_optWindowKnapsack_of_isWindowKnapsackFeasible w (fun i ↦ (v i : ℝ)) L c hP₁
    rw [← hcast P₁, hv₁] at h21; refine le_antisymm h21 ?_; rw [← hv₂, ← hcast P₂]
    exact Nat.cast_le.mpr (le_optWindowKnapsackNat_of_isWindowKnapsackFeasible w v L c hP₂)
  · rw [optWindowKnapsackNat_eq_zero_of_not_feasible w v L c hfeas,
      optWindowKnapsack_eq_zero_of_not_feasible w (fun i ↦ (v i : ℝ)) L c hfeas]; simp

/-- Multiplicative `α`-approximation predicate: feasible and attains
`α * OPT ≤ totalValue v P`. -/
def IsWindowKnapsackApprox {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (L c : ℕ) (α : ℝ)
    (P : Finset ι) : Prop :=
  IsWindowKnapsackFeasible w L c P ∧ α * optWindowKnapsack w v L c ≤ totalValue v P

/-- Definitional unfolding lemma for `PaperLib.Optimization.IsWindowKnapsackApprox`. -/
lemma isWindowKnapsackApprox_def {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (L c : ℕ) (α : ℝ)
    (P : Finset ι) : IsWindowKnapsackApprox w v L c α P =
      (IsWindowKnapsackFeasible w L c P ∧ α * optWindowKnapsack w v L c ≤ totalValue v P) := by
  rfl

/-- Characterization equivalence for `PaperLib.Optimization.IsWindowKnapsackApprox`. -/
@[simp, grind =] lemma isWindowKnapsackApprox_iff {ι : Type*} (w : ι → ℕ) (v : ι → ℝ) (L c : ℕ)
    (α : ℝ) (P : Finset ι) : IsWindowKnapsackApprox w v L c α P ↔
      IsWindowKnapsackFeasible w L c P ∧ α * optWindowKnapsack w v L c ≤ totalValue v P := by rfl

end WindowFormulation

/-! ### Section 2: Xu's Window Knapsack FPTAS and Approximation Guarantees -/

section XuFPTAS

/-- Weight-scaling granularity `u = max 1 ((c - L) / (n + 1))` for Xu's window knapsack FPTAS. -/
def windowBucketStep (n L c : ℕ) : ℕ := max 1 ((c - L) / (n + 1))

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowBucketStep`. -/
lemma windowBucketStep_def (n L c : ℕ) : windowBucketStep n L c = max 1 ((c - L) / (n + 1)) := by
  rfl

/-- Positivity of the weight-scaling granularity `windowBucketStep`. -/
theorem windowBucketStep_pos (n L c : ℕ) : 0 < windowBucketStep n L c :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Chooses between two optional `(weight, payload)` entries according to `isMin` (`true` for
minimum weight, `false` for maximum value/weight). -/
def pickEntryOpt {α : Type*} (isMin : Bool) (a b : Option (ℕ × α)) : Option (ℕ × α) :=
  match a, b with
  | none, y => y | x, none => x
  | some (kx, x), some (ky, y) =>
    if (if isMin then ky < kx else kx < ky) then some (ky, y) else some (kx, x)

/-- Definitional unfolding lemma for `PaperLib.Optimization.pickEntryOpt`. -/
lemma pickEntryOpt_def {α : Type*} (isMin : Bool) (a b : Option (ℕ × α)) :
    pickEntryOpt isMin a b = match a, b with
      | none, y => y | x, none => x
      | some (kx, x), some (ky, y) =>
        if (if isMin then ky < kx else kx < ky) then some (ky, y) else some (kx, x) := by rfl

/-- Left identity of `pickEntryOpt` at `none`. -/
lemma pickEntryOpt_none_left {α : Type*} (isMin : Bool) (b : Option (ℕ × α)) :
    pickEntryOpt isMin none b = b := by rfl

/-- Right identity of `pickEntryOpt` at `none`. -/
lemma pickEntryOpt_none_right {α : Type*} (isMin : Bool) (a : Option (ℕ × α)) :
    pickEntryOpt isMin a none = a := by cases a <;> rfl

/-- Evaluation of `pickEntryOpt` on two `some` entries. -/
lemma pickEntryOpt_some_some {α : Type*} (isMin : Bool) (kx ky : ℕ) (x y : α) :
    pickEntryOpt isMin (some (kx, x)) (some (ky, y)) =
      if (if isMin then ky < kx else kx < ky) then some (ky, y) else some (kx, x) := by rfl

private lemma pickEntryOpt_mem {α : Type*} (isMin : Bool) {a b : Option (ℕ × α)} {p : ℕ × α}
    (h : pickEntryOpt isMin a b = some p) : a = some p ∨ b = some p := by
  rcases a with _ | pa <;> rcases b with _ | pb
  exacts [Or.inr h, Or.inr h, Or.inl h, by
    rcases isMin with _ | _ <;> simp only [pickEntryOpt, Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> [exact Or.inr h; exact Or.inl h; exact Or.inr h; exact Or.inl h]]

private lemma pickEntryOpt_best {α : Type*} (isMin : Bool) {a b : Option (ℕ × α)} :
    (∀ pa, a = some pa → ∃ p, pickEntryOpt isMin a b = some p ∧
      (if isMin then p.1 ≤ pa.1 else pa.1 ≤ p.1)) ∧
    (∀ pb, b = some pb → ∃ p, pickEntryOpt isMin a b = some p ∧
      (if isMin then p.1 ≤ pb.1 else pb.1 ≤ p.1)) := by
  refine ⟨?_, ?_⟩ <;> intro px hpx <;> subst hpx <;>
    [rcases b with _ | pb; rcases a with _ | pa] <;>
    try exact ⟨px, rfl, by cases isMin <;> simp⟩
  all_goals rcases isMin with _ | _ <;>
    simp only [pickEntryOpt, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> exact ⟨_, rfl, by omega⟩

/-- Left fold selecting the maximum-key entry `f x` over a list `xs`. -/
def foldBest {α β : Type*} (xs : List α) (f : α → Option (ℕ × β)) : Option (ℕ × β) :=
  xs.foldl (fun acc x ↦ match f x with | none => acc | some p => pickEntryOpt false acc (some p))
    none

/-- Definitional unfolding lemma for `PaperLib.Optimization.foldBest`. -/
lemma foldBest_def {α β : Type*} (xs : List α) (f : α → Option (ℕ × β)) :
    foldBest xs f = xs.foldl
      (fun acc x ↦ match f x with | none => acc | some p => pickEntryOpt false acc (some p))
      none := by rfl

/-- Evaluation of `foldBest` on the empty list. -/
lemma foldBest_nil {α β : Type*} (f : α → Option (ℕ × β)) : foldBest [] f = none := by rfl

/-- One-step recurrence for `foldBest` over `List.range (m + 1)`. -/
lemma foldBest_range_succ {β : Type*} (m : ℕ) (f : ℕ → Option (ℕ × β)) :
    foldBest (List.range (m + 1)) f =
      match f m with
      | none => foldBest (List.range m) f
      | some p => pickEntryOpt false (foldBest (List.range m) f) (some p) := by
  rw [foldBest_def, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    ← foldBest_def]

/-- Soundness and optimality specification for `foldBest`. -/
theorem foldBest_spec {α β : Type*} (xs : List α) (f : α → Option (ℕ × β))
    (P : ℕ × β → Prop) (hP : ∀ x ∈ xs, ∀ p, f x = some p → P p) :
    (∀ p, foldBest xs f = some p → P p) ∧
      (∀ x ∈ xs, ∀ p, f x = some p → ∃ q, foldBest xs f = some q ∧ p.1 ≤ q.1) := by
  refine ⟨?_, ?_⟩
  · induction xs using List.reverseRecOn with
    | nil => intro _ h; nomatch h
    | append_singleton xs a ih =>
      dsimp only [foldBest] at ih ⊢; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro p hp; cases ha : f a with
      | none => rw [ha] at hp; exact ih (fun x hx ↦ hP x (List.mem_append_left _ hx)) p hp
      | some pa =>
        rw [ha] at hp; rcases pickEntryOpt_mem false hp with h1 | h2
        · exact ih (fun x hx ↦ hP x (List.mem_append_left _ hx)) p h1
        · obtain rfl := Option.some.inj h2
          exact hP a (List.mem_append_right _ (List.mem_singleton.mpr rfl)) pa ha
  · induction xs using List.reverseRecOn with
    | nil => intro _ h; nomatch h
    | append_singleton xs a ih =>
      dsimp only [foldBest] at ih ⊢; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro x hx p hfx; rcases List.mem_append.mp hx with hx' | hx'
      · obtain ⟨q, hq, hle⟩ := ih (fun y hy ↦ hP y (List.mem_append_left _ hy)) x hx' p hfx
        cases ha : f a with
        | none => exact ⟨q, hq, hle⟩
        | some pa =>
          obtain ⟨r, hr, hle2⟩ := (pickEntryOpt_best false).1 q hq
          exact ⟨r, hr, le_trans hle (by simpa using hle2)⟩
      · obtain rfl := List.mem_singleton.mp hx'; rw [hfx]
        obtain ⟨r, hr, hle⟩ := (pickEntryOpt_best false).2 p rfl
        exact ⟨r, hr, by simpa using hle⟩

/-- Item eligibility predicate for pass `pass` of Xu's FPTAS. -/
def passEligible {n : ℕ} (w v : Fin n → ℕ) (c pass : ℕ) (j : Fin n) : Bool :=
  if h : pass < n then decide (j.1 ≠ pass ∧ w j ≤ c ∧ v j ≤ v ⟨pass, h⟩) else decide (w j ≤ c)

/-- Definitional unfolding lemma for `PaperLib.Optimization.passEligible`. -/
lemma passEligible_def {n : ℕ} (w v : Fin n → ℕ) (c pass : ℕ) (j : Fin n) :
    passEligible w v c pass j =
      if h : pass < n then decide (j.1 ≠ pass ∧ w j ≤ c ∧ v j ≤ v ⟨pass, h⟩)
      else decide (w j ≤ c) := by rfl

/-- Scaled profit bucket index for item `j` in pass `pass`. -/
def passScaledV {n : ℕ} (v : Fin n → ℕ) (kInv pass : ℕ) (j : Fin n) : ℕ :=
  if h : pass < n then (v j * (kInv * n)) / v ⟨pass, h⟩ else 0

/-- Definitional unfolding lemma for `PaperLib.Optimization.passScaledV`. -/
lemma passScaledV_def {n : ℕ} (v : Fin n → ℕ) (kInv pass : ℕ) (j : Fin n) :
    passScaledV v kInv pass j =
      if h : pass < n then (v j * (kInv * n)) / v ⟨pass, h⟩ else 0 := by rfl

/-- Scaled profit bucket upper bound `Q` for pass `pass`. -/
def passQMax (n kInv pass : ℕ) : ℕ := if pass < n then n * (kInv * n) else 0

/-- Definitional unfolding lemma for `PaperLib.Optimization.passQMax`. -/
lemma passQMax_def (n kInv pass : ℕ) :
    passQMax n kInv pass = if pass < n then n * (kInv * n) else 0 := by rfl

/-- Pair of `(min-weight, max-weight)` DP bucket representatives for `Fin n` subsets. -/
abbrev BucketCell (n : ℕ) := Option (ℕ × Finset (Fin n)) × Option (ℕ × Finset (Fin n))

/-- Extracts either the minimum-weight (`true`) or maximum-weight (`false`) entry of a cell. -/
def getEntry {n : ℕ} (isMin : Bool) (c : BucketCell n) : Option (ℕ × Finset (Fin n)) :=
  if isMin then c.1 else c.2

/-- Definitional unfolding lemma for `PaperLib.Optimization.getEntry`. -/
lemma getEntry_def {n : ℕ} (isMin : Bool) (c : BucketCell n) :
    getEntry isMin c = if isMin then c.1 else c.2 := by rfl

/-- Evaluation of `getEntry` on `true`. -/
lemma getEntry_true {n : ℕ} (c : BucketCell n) : getEntry true c = c.1 := by rfl

/-- Evaluation of `getEntry` on `false`. -/
lemma getEntry_false {n : ℕ} (c : BucketCell n) : getEntry false c = c.2 := by rfl

/-- One-item transition layer of Xu's `(min, max)`-weight DP table. -/
def windowDPLayer {n : ℕ} (w v : Fin n → ℕ) (c u kInv B Q pass : ℕ)
    (j : Fin n) (prev : List (BucketCell n)) : List (BucketCell n) :=
  if !passEligible w v c pass j then prev else
    let bj := w j / u; let qj := passScaledV v kInv pass j
    (List.range ((B + 1) * (Q + 1))).map fun idx ↦
      let b := idx / (Q + 1); let q := idx % (Q + 1); let skip := prev.getD idx (none, none)
      if bj ≤ b ∧ qj ≤ q then
        let fr := prev.getD ((b - bj) * (Q + 1) + (q - qj)) (none, none)
        (pickEntryOpt true skip.1 (fr.1.map fun p ↦ (p.1 + w j, insert j p.2)),
         pickEntryOpt false skip.2 (fr.2.map fun p ↦ (p.1 + w j, insert j p.2)))
      else skip

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowDPLayer`. -/
lemma windowDPLayer_def {n : ℕ} (w v : Fin n → ℕ) (c u kInv B Q pass : ℕ)
    (j : Fin n) (prev : List (BucketCell n)) :
    windowDPLayer w v c u kInv B Q pass j prev =
      if !passEligible w v c pass j then prev else
        let bj := w j / u; let qj := passScaledV v kInv pass j
        (List.range ((B + 1) * (Q + 1))).map fun idx ↦
          let b := idx / (Q + 1); let q := idx % (Q + 1); let skip := prev.getD idx (none, none)
          if bj ≤ b ∧ qj ≤ q then
            let fr := prev.getD ((b - bj) * (Q + 1) + (q - qj)) (none, none)
            (pickEntryOpt true skip.1 (fr.1.map fun p ↦ (p.1 + w j, insert j p.2)),
             pickEntryOpt false skip.2 (fr.2.map fun p ↦ (p.1 + w j, insert j p.2)))
          else skip := by rfl

/-- Dynamic programming table after processing the first `r` items in pass `pass`. -/
def windowDPTableAux {n : ℕ} (w v : Fin n → ℕ) (c u kInv B Q pass : ℕ) :
    ℕ → List (BucketCell n)
  | 0 => (some (0, ∅), some (0, ∅)) :: List.replicate ((B + 1) * (Q + 1) - 1) (none, none)
  | r + 1 =>
    let prev := windowDPTableAux w v c u kInv B Q pass r
    if h : r < n then windowDPLayer w v c u kInv B Q pass ⟨r, h⟩ prev else prev

/-- Base case `r = 0` of `windowDPTableAux`. -/
lemma windowDPTableAux_zero {n : ℕ} (w v : Fin n → ℕ) (c u kInv B Q pass : ℕ) :
    windowDPTableAux w v c u kInv B Q pass 0 =
      (some (0, ∅), some (0, ∅)) :: List.replicate ((B + 1) * (Q + 1) - 1) (none, none) := by
  rfl

/-- Inductive step `r + 1` of `windowDPTableAux` when `r < n`. -/
lemma windowDPTableAux_succ_of_lt {n : ℕ} (w v : Fin n → ℕ) (c u kInv B Q pass : ℕ)
    {r : ℕ} (hr : r < n) :
    windowDPTableAux w v c u kInv B Q pass (r + 1) =
      windowDPLayer w v c u kInv B Q pass ⟨r, hr⟩
        (windowDPTableAux w v c u kInv B Q pass r) := by
  dsimp only [windowDPTableAux]; exact dite_eq_left hr

/-- Length invariant of `windowDPTableAux`. -/
theorem windowDPTableAux_length {n : ℕ} (w v : Fin n → ℕ) (c u kInv B Q pass : ℕ) :
    ∀ t ≤ n, (windowDPTableAux w v c u kInv B Q pass t).length = (B + 1) * (Q + 1) := by
  intro t ht; induction t with
  | zero =>
    dsimp only [windowDPTableAux]
    rw [List.length_cons, List.length_replicate]
    have : 1 ≤ (B + 1) * (Q + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
  | succ t' iht' =>
    dsimp only [windowDPTableAux]; rw [dite_eq_left (by omega)]
    dsimp only [windowDPLayer]; split_ifs
    · exact iht' (Nat.le_of_lt ht)
    · simp

/-- Soundness and extremal optimality invariant for a DP table entry at `(r, b, q)`. -/
def CellSpec {n : ℕ} (w v : Fin n → ℕ) (c u kInv pass r b q : ℕ) (isMin : Bool)
    (e : Option (ℕ × Finset (Fin n))) : Prop :=
  (∀ wt S, e = some (wt, S) → (∀ x ∈ S, x.1 < r ∧ passEligible w v c pass x = true) ∧
    totalWeight w S = wt ∧ (∑ x ∈ S, w x / u) = b ∧ (∑ x ∈ S, passScaledV v kInv pass x) = q) ∧
  (∀ T : Finset (Fin n), (∀ x ∈ T, x.1 < r ∧ passEligible w v c pass x = true) →
    (∑ x ∈ T, w x / u) = b → (∑ x ∈ T, passScaledV v kInv pass x) = q →
    ∃ wt S, e = some (wt, S) ∧ (if isMin then wt ≤ totalWeight w T else totalWeight w T ≤ wt))

/-- Definitional unfolding lemma for `PaperLib.Optimization.CellSpec`. -/
lemma cellSpec_def {n : ℕ} (w v : Fin n → ℕ) (c u kInv pass r b q : ℕ) (isMin : Bool)
    (e : Option (ℕ × Finset (Fin n))) :
    CellSpec w v c u kInv pass r b q isMin e =
      ((∀ wt S, e = some (wt, S) → (∀ x ∈ S, x.1 < r ∧ passEligible w v c pass x = true) ∧
        totalWeight w S = wt ∧ (∑ x ∈ S, w x / u) = b ∧
        (∑ x ∈ S, passScaledV v kInv pass x) = q) ∧
      (∀ T : Finset (Fin n), (∀ x ∈ T, x.1 < r ∧ passEligible w v c pass x = true) →
        (∑ x ∈ T, w x / u) = b → (∑ x ∈ T, passScaledV v kInv pass x) = q →
        ∃ wt S, e = some (wt, S) ∧
          (if isMin then wt ≤ totalWeight w T else totalWeight w T ≤ wt))) := by rfl

/-- Main inductive invariant of `windowDPTableAux` against `CellSpec`. -/
theorem windowDPTableAux_spec {n : ℕ} (w v : Fin n → ℕ) (c u kInv B Q pass : ℕ) :
    ∀ r ≤ n, ∀ idx < (B + 1) * (Q + 1), ∀ isMin : Bool,
      CellSpec w v c u kInv pass r (idx / (Q + 1)) (idx % (Q + 1)) isMin
        (getEntry isMin
          ((windowDPTableAux w v c u kInv B Q pass r).getD idx (none, none))) := by
  intro r hr; induction r with
  | zero =>
    intro idx _ isMin
    have hz : ∀ T : Finset (Fin n), (∀ x ∈ T, x.1 < 0 ∧ passEligible w v c pass x = true) →
        T = ∅ := fun T hT ↦ Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have := (hT x hx).1; omega
    cases idx with
    | zero =>
      have h0 :
          getEntry isMin ((windowDPTableAux w v c u kInv B Q pass 0).getD 0 (none, none)) =
            some (0, ∅) := by cases isMin <;> simp [getEntry, windowDPTableAux]
      rw [h0, Nat.zero_div, Nat.zero_mod]
      exact ⟨fun _ _ h ↦ by cases h; exact ⟨fun _ h ↦ by simp at h, rfl, by simp, by simp⟩,
        fun T hT _ _ ↦ ⟨0, ∅, rfl, by rw [hz T hT, totalWeight_empty]; cases isMin <;> simp⟩⟩
    | succ idx' =>
      have he : getEntry isMin
          ((windowDPTableAux w v c u kInv B Q pass 0).getD (idx' + 1) (none, none)) = none := by
        dsimp only [getEntry, windowDPTableAux]
        rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        cases isMin <;> split_ifs <;> rfl
      rw [he]; refine ⟨(fun _ _ h ↦ by cases h), fun T hT hTb hTq ↦ ?_⟩
      rw [hz T hT, Finset.sum_empty] at hTb hTq
      have := Nat.div_add_mod (idx' + 1) (Q + 1); rw [← hTb, ← hTq] at this; omega
  | succ r ih =>
    have hrn : r < n := hr; have ih' := ih (Nat.le_of_lt hrn); intro idx hidx isMin
    let rf : Fin n := ⟨r, hrn⟩
    rw [show windowDPTableAux w v c u kInv B Q pass (r + 1) =
      windowDPLayer w v c u kInv B Q pass rf (windowDPTableAux w v c u kInv B Q pass r) by
        simp [windowDPTableAux, hrn, rf]]
    dsimp only [windowDPLayer]; set prev := windowDPTableAux w v c u kInv B Q pass r
    set b := idx / (Q + 1); set q := idx % (Q + 1)
    have hmono : ∀ e, CellSpec w v c u kInv pass r b q isMin e →
        (∀ T : Finset (Fin n), (∀ x ∈ T, x.1 < r + 1 ∧ passEligible w v c pass x = true) →
          (∑ x ∈ T, w x / u) = b → (∑ x ∈ T, passScaledV v kInv pass x) = q →
          ∀ x ∈ T, x.1 < r ∧ passEligible w v c pass x = true) →
        CellSpec w v c u kInv pass (r + 1) b q isMin e := fun e he hg ↦
      ⟨fun wt S hs ↦ let ⟨h1, h2⟩ := he.1 wt S hs
        ⟨fun x hx ↦ ⟨Nat.lt_succ_of_lt (h1 x hx).1, (h1 x hx).2⟩, h2⟩,
       fun T hT hTb hTq ↦ he.2 T (hg T hT hTb hTq) hTb hTq⟩
    by_cases hel : passEligible w v c pass rf = true
    · rw [hel, Bool.not_true, ite_eq_right (by decide), List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_range]; exact hidx),
        Option.map_some, Option.getD_some, List.getElem_range]
      set bj := w rf / u; set qj := passScaledV v kInv pass rf
      have hmem : ∀ T : Finset (Fin n),
          (∀ x ∈ T, x.1 < r + 1 ∧ passEligible w v c pass x = true) → rf ∉ T →
          ∀ x ∈ T, x.1 < r ∧ passEligible w v c pass x = true := fun T hT hnot x hx ↦
        ⟨by have hne : x ≠ rf := fun e ↦ hnot (e ▸ hx)
            have hv : x.1 ≠ r := fun e ↦ hne (Fin.ext e); have := (hT x hx).1; omega,
         (hT x hx).2⟩
      by_cases hle : bj ≤ b ∧ qj ≤ q
      · rw [ite_eq_left hle]
        have hbB : b ≤ B := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos Q)).mpr
          (by simpa [b, Nat.mul_comm] using hidx))
        have hq' : q - qj < Q + 1 :=
          lt_of_le_of_lt (Nat.sub_le q qj) (Nat.mod_lt _ (Nat.succ_pos Q))
        have hprev : (b - bj) * (Q + 1) + (q - qj) < (B + 1) * (Q + 1) := by
          have : b - bj ≤ B := Nat.le_trans (Nat.sub_le b bj) hbB; nlinarith
        have hskip := ih' idx hidx isMin
        have hfrom := ih' ((b - bj) * (Q + 1) + (q - qj)) hprev isMin
        rw [show ((b - bj) * (Q + 1) + (q - qj)) / (Q + 1) = b - bj by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos Q),
              Nat.div_eq_of_lt hq', zero_add],
          show ((b - bj) * (Q + 1) + (q - qj)) % (Q + 1) = q - qj by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq']] at hfrom
        rw [show getEntry isMin (pickEntryOpt true (prev.getD idx (none, none)).1
              ((prev.getD ((b - bj) * (Q + 1) + (q - qj)) (none, none)).1.map
                fun p ↦ (p.1 + w rf, insert rf p.2)),
              pickEntryOpt false (prev.getD idx (none, none)).2
                ((prev.getD ((b - bj) * (Q + 1) + (q - qj)) (none, none)).2.map
                  fun p ↦ (p.1 + w rf, insert rf p.2))) =
            pickEntryOpt isMin (getEntry isMin (prev.getD idx (none, none)))
              ((getEntry isMin (prev.getD ((b - bj) * (Q + 1) + (q - qj))
                (none, none))).map fun p ↦ (p.1 + w rf, insert rf p.2)) by
              cases isMin <;> rfl]
        refine ⟨fun wt S hmem_eq ↦ ?_, fun T hT hTb hTq ↦ ?_⟩
        · rcases pickEntryOpt_mem isMin hmem_eq with hs | ht
          · obtain ⟨h1, h2⟩ := hskip.1 wt S hs
            exact ⟨fun x hx ↦ ⟨Nat.lt_succ_of_lt (h1 x hx).1, (h1 x hx).2⟩, h2⟩
          · obtain ⟨fp, hfp, hpeq⟩ := Option.map_eq_some_iff.mp ht
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
            obtain ⟨h1, h2, h3, h4⟩ := hfrom.1 fp.1 fp.2 hfp
            have hnot : rf ∉ fp.2 := fun h ↦ by have := (h1 rf h).1; simp [rf] at this
            refine ⟨fun x hx ↦ ?_, by rw [totalWeight_insert w hnot, h2]; omega,
              by rw [Finset.sum_insert hnot, h3]; change bj + (b - bj) = b; omega,
              by rw [Finset.sum_insert hnot, h4]; change qj + (q - qj) = q; omega⟩
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ⟨Nat.lt_succ_self r, hel⟩
            · exact ⟨Nat.lt_succ_of_lt (h1 x hx').1, (h1 x hx').2⟩
        · by_cases hrT : rf ∈ T
          · have hTe := hmem _ (fun y hy ↦ hT y (Finset.erase_subset _ _ hy))
              (Finset.notMem_erase rf T)
            have hTeb : (∑ x ∈ T.erase rf, w x / u) = b - bj := by
              have hs := Finset.add_sum_erase T (fun x ↦ w x / u) hrT
              change bj + _ = _ at hs; omega
            have hTeq : (∑ x ∈ T.erase rf, passScaledV v kInv pass x) = q - qj := by
              have hs := Finset.add_sum_erase T (fun x ↦ passScaledV v kInv pass x) hrT
              change qj + _ = _ at hs; omega
            obtain ⟨fwt, fS, hfr, hopt⟩ := hfrom.2 (T.erase rf) hTe hTeb hTeq
            have hfr' : (getEntry isMin (prev.getD ((b - bj) * (Q + 1) + (q - qj))
                (none, none))).map (fun p ↦ (p.1 + w rf, insert rf p.2)) =
                some (fwt + w rf, insert rf fS) := by rw [hfr]; rfl
            obtain ⟨p, hp, hcmp⟩ := (pickEntryOpt_best isMin).2 (fwt + w rf, insert rf fS) hfr'
            have hTw := totalWeight_erase_add w hrT
            exact ⟨p.1, p.2, hp, by cases isMin <;> simp at hopt hcmp ⊢ <;> omega⟩
          · obtain ⟨swt, sS, hsk, hopt⟩ := hskip.2 T (hmem T hT hrT) hTb hTq
            obtain ⟨p, hp, hcmp⟩ := (pickEntryOpt_best isMin).1 _ hsk
            exact ⟨p.1, p.2, hp, by cases isMin <;> simp at hopt hcmp ⊢ <;> omega⟩
      · rw [ite_eq_right hle]
        refine hmono _ (ih' idx hidx isMin) fun T hT hTb hTq ↦ hmem T hT fun hrT ↦ hle
          ⟨by simpa [bj, ← hTb] using Finset.single_le_sum (fun x _ ↦ Nat.zero_le (w x / u)) hrT,
           by simpa [qj, ← hTq] using
             Finset.single_le_sum (fun x _ ↦ Nat.zero_le (passScaledV v kInv pass x)) hrT⟩
    · have hnot : passEligible w v c pass rf = false := Bool.eq_false_iff.mpr hel
      rw [hnot, Bool.not_false, ite_eq_left rfl]
      exact hmono _ (ih' idx hidx isMin) fun T hT _ _ x hx ↦
        ⟨by have h1 := hT x hx
            have hne : x ≠ rf := fun e ↦ by rw [e, hnot] at h1; cases h1.2
            have hv : x.1 ≠ r := fun e ↦ hne (Fin.ext e); omega, (hT x hx).2⟩

/-- Best feasible `(value, subset)` candidate found by scanning the DP table in pass `pass`. -/
def windowPassBest {n : ℕ} (w v : Fin n → ℕ) (L c kInv B pass : ℕ) :
    Option (ℕ × Finset (Fin n)) :=
  let u := windowBucketStep n L c; let Q := passQMax n kInv pass
  let tbl := windowDPTableAux w v c u kInv B Q pass n
  foldBest (List.range (2 * ((B + 1) * (Q + 1)))) fun k ↦
    match getEntry (decide (k % 2 = 0)) (tbl.getD (k / 2) (none, none)) with
    | none => none
    | some (wt, S) =>
      let candW := wt + if h : pass < n then w ⟨pass, h⟩ else 0
      let candS := if h : pass < n then insert ⟨pass, h⟩ S else S
      if L ≤ candW ∧ candW ≤ c then some (totalValue v candS, candS) else none

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowPassBest`. -/
lemma windowPassBest_def {n : ℕ} (w v : Fin n → ℕ) (L c kInv B pass : ℕ) :
    windowPassBest w v L c kInv B pass =
      (let u := windowBucketStep n L c; let Q := passQMax n kInv pass
      let tbl := windowDPTableAux w v c u kInv B Q pass n
      foldBest (List.range (2 * ((B + 1) * (Q + 1)))) fun k ↦
        match getEntry (decide (k % 2 = 0)) (tbl.getD (k / 2) (none, none)) with
        | none => none
        | some (wt, S) =>
          let candW := wt + if h : pass < n then w ⟨pass, h⟩ else 0
          let candS := if h : pass < n then insert ⟨pass, h⟩ S else S
          if L ≤ candW ∧ candW ≤ c then some (totalValue v candS, candS) else none) := by rfl

/-- Every output of `windowPassBest` is window knapsack feasible with matching `totalValue`. -/
theorem windowPassBest_sound {n : ℕ} (w v : Fin n → ℕ) (L c kInv B pass : ℕ) :
    ∀ p, windowPassBest w v L c kInv B pass = some p →
      IsWindowKnapsackFeasible w L c p.2 ∧ totalValue v p.2 = p.1 := by
  refine (foldBest_spec _ _
    (fun p ↦ IsWindowKnapsackFeasible w L c p.2 ∧ totalValue v p.2 = p.1)
    fun k hk p hfk ↦ ?_).1
  have hklt := List.mem_range.mp hk
  have hsp := (windowDPTableAux_spec w v c (windowBucketStep n L c) kInv B
    (passQMax n kInv pass) pass n le_rfl (k / 2) (by omega) (decide (k % 2 = 0))).1
  cases hent : getEntry (decide (k % 2 = 0))
      ((windowDPTableAux w v c (windowBucketStep n L c) kInv B
        (passQMax n kInv pass) pass n).getD (k / 2) (none, none)) with
  | none => simp only [hent] at hfk; nomatch hfk
  | some q =>
    obtain ⟨hSel, hSwt, _⟩ := hsp q.1 q.2 hent
    have hcandW : totalWeight w (if h : pass < n then insert ⟨pass, h⟩ q.2 else q.2) =
        q.1 + if h : pass < n then w ⟨pass, h⟩ else 0 := by
      by_cases hp : pass < n
      · have hnot : ⟨pass, hp⟩ ∉ q.2 := fun hi ↦ by
          have := (hSel ⟨pass, hp⟩ hi).2; simp [passEligible, hp] at this
        rw [dite_eq_left hp, dite_eq_left hp, totalWeight_insert w hnot, hSwt, add_comm]
      · rw [dite_eq_right hp, dite_eq_right hp, hSwt, add_zero]
    dsimp only at hfk; rw [hent] at hfk; dsimp only at hfk
    by_cases hfeas : L ≤ q.1 + (if h : pass < n then w ⟨pass, h⟩ else 0) ∧
        q.1 + (if h : pass < n then w ⟨pass, h⟩ else 0) ≤ c
    · rw [ite_eq_left hfeas] at hfk; obtain rfl := Option.some.inj hfk
      exact ⟨by rw [isWindowKnapsackFeasible_iff]; dsimp only; rw [hcandW]; exact hfeas, rfl⟩
    · rw [ite_eq_right hfeas] at hfk; nomatch hfk

/-- Outer loop maximizing `windowPassBest` across passes `0, ..., n`. -/
def windowApproxLoop {n : ℕ} (w v : Fin n → ℕ) (L c kInv B : ℕ) :
    Option (ℕ × Finset (Fin n)) :=
  foldBest (List.range (n + 1)) fun pass ↦
    if (if h : pass < n then w ⟨pass, h⟩ ≤ c ∧ 0 < v ⟨pass, h⟩ else pass = n) then
      windowPassBest w v L c kInv B pass
    else none

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowApproxLoop`. -/
lemma windowApproxLoop_def {n : ℕ} (w v : Fin n → ℕ) (L c kInv B : ℕ) :
    windowApproxLoop w v L c kInv B =
      foldBest (List.range (n + 1)) fun pass ↦
        if (if h : pass < n then w ⟨pass, h⟩ ≤ c ∧ 0 < v ⟨pass, h⟩ else pass = n) then
          windowPassBest w v L c kInv B pass
        else none := by rfl

/-- Xu's minimum-filling two-sided window knapsack FPTAS for integer weights and values. -/
def windowKnapsackApprox {n : ℕ} (w v : Fin n → ℕ) (L c kInv : ℕ) : Option (Finset (Fin n)) :=
  if kInv = 0 ∨ c < L then none
  else (windowApproxLoop w v L c kInv (c / windowBucketStep n L c)).map Prod.snd

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowKnapsackApprox`. -/
lemma windowKnapsackApprox_def {n : ℕ} (w v : Fin n → ℕ) (L c kInv : ℕ) :
    windowKnapsackApprox w v L c kInv =
      if kInv = 0 ∨ c < L then none
      else (windowApproxLoop w v L c kInv (c / windowBucketStep n L c)).map Prod.snd := by rfl

/-- Capped variant of Xu's FPTAS with unary bucket bound `R`. -/
def windowKnapsackApproxCapped {n : ℕ} (w v : Fin n → ℕ) (L c kInv R : ℕ) :
    Option (Finset (Fin n)) :=
  if kInv = 0 ∨ c < L then none
  else (windowApproxLoop w v L c kInv
    (min (c / windowBucketStep n L c) (2 * (n + 1) * (R + 1)))).map Prod.snd

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowKnapsackApproxCapped`. -/
lemma windowKnapsackApproxCapped_def {n : ℕ} (w v : Fin n → ℕ) (L c kInv R : ℕ) :
    windowKnapsackApproxCapped w v L c kInv R =
      if kInv = 0 ∨ c < L then none
      else (windowApproxLoop w v L c kInv
        (min (c / windowBucketStep n L c) (2 * (n + 1) * (R + 1)))).map Prod.snd := by rfl

private lemma bucket_bound_of_le {n L c R : ℕ} (hR : c / max 1 (c - L) ≤ R) :
    c / windowBucketStep n L c ≤ 2 * (n + 1) * (R + 1) := by
  dsimp only [windowBucketStep]
  by_cases hsmall : c - L < n + 1
  · rw [Nat.div_eq_of_lt hsmall, max_eq_left zero_le_one, Nat.div_one]
    by_cases h0 : c - L = 0
    · rw [show max 1 (c - L) = 1 by omega, Nat.div_one] at hR; nlinarith
    · rw [show max 1 (c - L) = c - L by omega] at hR
      have := Nat.div_add_mod c (c - L)
      have := Nat.mod_lt c (by omega : 0 < c - L); nlinarith
  · have hge : n + 1 ≤ c - L := le_of_not_gt hsmall
    rw [max_eq_right ((Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr (by omega))]
    set u := (c - L) / (n + 1)
    have h1 := Nat.div_add_mod (c - L) (n + 1); have h2 := Nat.mod_lt (c - L) (Nat.succ_pos n)
    have hpos : 0 < c - L := by omega
    rw [show max 1 (c - L) = c - L by omega] at hR
    have h3 := Nat.div_add_mod c (c - L); have h4 := Nat.mod_lt c hpos
    have hcR : c < (R + 1) * (c - L) := by nlinarith
    have hu1 : 1 ≤ u := Nat.div_pos hge (Nat.succ_pos n)
    have hgap : c - L ≤ 2 * (n + 1) * u := by
      dsimp only [u] at hu1 ⊢
      have hnu : n + 1 ≤ (n + 1) * ((c - L) / (n + 1)) := Nat.le_mul_of_pos_right _ hu1
      nlinarith
    have hmul : (c / u) * (c - L) < 2 * (n + 1) * (R + 1) * (c - L) := by
      calc (c / u) * (c - L) ≤ (c / u) * (2 * (n + 1) * u) := Nat.mul_le_mul_left _ hgap
        _ = 2 * (n + 1) * ((c / u) * u) := by ring
        _ ≤ 2 * (n + 1) * c := Nat.mul_le_mul_left _ (Nat.div_mul_le_self c u)
        _ < 2 * (n + 1) * ((R + 1) * (c - L)) := Nat.mul_lt_mul_of_pos_left hcR (by omega)
        _ = 2 * (n + 1) * (R + 1) * (c - L) := by ring
    exact le_of_lt ((Nat.mul_lt_mul_right hpos).mp hmul)

/-- Whenever `L ≤ c → c / max 1 (c - L) ≤ R`, `windowKnapsackApproxCapped` equals
`windowKnapsackApprox`. -/
theorem windowKnapsackApproxCapped_eq_windowKnapsackApprox {n : ℕ} (w v : Fin n → ℕ)
    (L c kInv R : ℕ) (hR : L ≤ c → c / max 1 (c - L) ≤ R) :
    windowKnapsackApproxCapped w v L c kInv R = windowKnapsackApprox w v L c kInv := by
  dsimp only [windowKnapsackApproxCapped, windowKnapsackApprox]
  by_cases hbad : kInv = 0 ∨ c < L
  · simp [hbad]
  · rw [ite_eq_right hbad, ite_eq_right hbad,
      min_eq_left (bucket_bound_of_le (hR (by omega)))]

private lemma exists_feasible_in_pass {n : ℕ} (w v : Fin n → ℕ) (L c kInv pass : ℕ)
    (hLc : L ≤ c) (Pstar P' : Finset (Fin n)) (hfeas : IsWindowKnapsackFeasible w L c Pstar)
    (hdecomp : Pstar = if h : pass < n then insert ⟨pass, h⟩ P' else P')
    (helig : ∀ x ∈ P', passEligible w v c pass x = true)
    (hq_bound : (∑ x ∈ P', passScaledV v kInv pass x) ≤ passQMax n kInv pass) :
    let u := windowBucketStep n L c; let q := ∑ x ∈ P', passScaledV v kInv pass x
    ∃ val P, windowPassBest w v L c kInv (c / u) pass = some (val, P) ∧
      ∃ S : Finset (Fin n), (∀ x ∈ S, passEligible w v c pass x = true) ∧
        (∑ x ∈ S, passScaledV v kInv pass x) = q ∧
        totalValue v (if h : pass < n then insert ⟨pass, h⟩ S else S) ≤ val := by
  intro u q; have hupos : 0 < u := windowBucketStep_pos n L c
  rw [isWindowKnapsackFeasible_iff] at hfeas; set Q := passQMax n kInv pass
  set b := ∑ x ∈ P', w x / u
  have hP'w_le : totalWeight w P' ≤ c := by
    by_cases hp : pass < n
    · rw [dite_eq_left hp] at hdecomp
      exact le_trans (totalWeight_subset_le w (hdecomp ▸ Finset.subset_insert _ _)) hfeas.2
    · rw [dite_eq_right hp] at hdecomp; rw [← hdecomp]; exact hfeas.2
  have hb_le : b ≤ c / u := (Nat.le_div_iff_mul_le hupos).mpr (le_trans (by
    rw [Finset.sum_mul, totalWeight_def]
    exact Finset.sum_le_sum fun x _ ↦ Nat.div_mul_le_self (w x) u) hP'w_le)
  have hq_lt : q < Q + 1 := Nat.lt_succ_of_le hq_bound
  have hidx_lt : b * (Q + 1) + q < (c / u + 1) * (Q + 1) := by nlinarith
  have hspMin := windowDPTableAux_spec w v c u kInv (c / u) Q pass n le_rfl
    (b * (Q + 1) + q) hidx_lt true
  have hspMax := windowDPTableAux_spec w v c u kInv (c / u) Q pass n le_rfl
    (b * (Q + 1) + q) hidx_lt false
  rw [show (b * (Q + 1) + q) / (Q + 1) = b by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos Q),
        Nat.div_eq_of_lt hq_lt, zero_add],
    show (b * (Q + 1) + q) % (Q + 1) = q by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq_lt]] at hspMin hspMax
  have hP'mem : ∀ x ∈ P', x.1 < n ∧ passEligible w v c pass x = true :=
    fun x hx ↦ ⟨x.2, helig x hx⟩
  obtain ⟨wtMin, Smin, hmin, hmin_le⟩ := hspMin.2 P' hP'mem rfl rfl
  obtain ⟨wtMax, Smax, hmax, hle_max⟩ := hspMax.2 P' hP'mem rfl rfl
  obtain ⟨hmin1, hmin2, hmin3, hmin4⟩ := hspMin.1 wtMin Smin hmin
  obtain ⟨hmax1, hmax2, hmax3, hmax4⟩ := hspMax.1 wtMax Smax hmax
  simp only [↓reduceIte, Bool.false_eq_true] at hmin_le hle_max
  have hPstar_w : totalWeight w Pstar =
      totalWeight w P' + if h : pass < n then w ⟨pass, h⟩ else 0 := by
    rw [hdecomp]; by_cases hp : pass < n
    · have hi : ⟨pass, hp⟩ ∉ P' := fun hiP ↦ by
        have := helig ⟨pass, hp⟩ hiP; simp [passEligible, hp] at this
      rw [dite_eq_left hp, dite_eq_left hp, totalWeight_insert w hi, add_comm]
    · rw [dite_eq_right hp, dite_eq_right hp, add_zero]
  have hmin_c : wtMin + (if h : pass < n then w ⟨pass, h⟩ else 0) ≤ c := by omega
  have hmax_L : L ≤ wtMax + (if h : pass < n then w ⟨pass, h⟩ else 0) := by omega
  let stepFn : ℕ → Option (ℕ × Finset (Fin n)) := fun k ↦
    match getEntry (decide (k % 2 = 0))
        ((windowDPTableAux w v c u kInv (c / u) Q pass n).getD (k / 2) (none, none)) with
    | none => none
    | some (wt, S) =>
      let candW := wt + if h : pass < n then w ⟨pass, h⟩ else 0
      let candS := if h : pass < n then insert ⟨pass, h⟩ S else S
      if L ≤ candW ∧ candW ≤ c then some (totalValue v candS, candS) else none
  have hbest := (foldBest_spec (List.range (2 * ((c / u + 1) * (Q + 1)))) stepFn
    (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)).2
  by_cases hmin_L : L ≤ wtMin + (if h : pass < n then w ⟨pass, h⟩ else 0)
  · set hk := 2 * (b * (Q + 1) + q)
    let cMin := if h : pass < n then insert ⟨pass, h⟩ Smin else Smin
    have hfk : stepFn hk = some (totalValue v cMin, cMin) := by
      dsimp only [stepFn, cMin]
      rw [show hk / 2 = b * (Q + 1) + q by omega, show hk % 2 = 0 by omega,
        show decide (0 = 0) = true by decide, hmin]
      simp only [hmin_L, hmin_c, and_self, ↓reduceIte]
    obtain ⟨q₀, hq₀, hval⟩ := hbest hk (List.mem_range.mpr (by omega)) _ hfk
    exact ⟨q₀.1, q₀.2, hq₀, Smin, fun x hx ↦ (hmin1 x hx).2, hmin4, hval⟩
  · have hwt_le : wtMin ≤ wtMax := le_trans hmin_le hle_max
    have hge_n1 : n + 1 ≤ c - L := by
      by_contra hsmall; push Not at hsmall
      have hu1 : u = 1 := by
        dsimp only [u, windowBucketStep]; rw [Nat.div_eq_of_lt hsmall, max_eq_left zero_le_one]
      have heqMin : wtMin = b := by
        rw [← hmin2, totalWeight_def, ← hmin3]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hu1, Nat.div_one]
      have heqMax : wtMax = b := by
        rw [← hmax2, totalWeight_def, ← hmax3]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hu1, Nat.div_one]
      omega
    have hu_eq : u = (c - L) / (n + 1) := by
      dsimp only [u, windowBucketStep]
      rw [max_eq_right ((Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr (by omega))]
    have h1 : (n + 1) * u ≤ c - L := by rw [hu_eq, mul_comm]; exact Nat.div_mul_le_self _ _
    have hnu_lt : n * (u - 1) < c - L := by
      have : n * (u - 1) + u ≤ (n + 1) * u := by nlinarith [Nat.sub_le u 1]
      omega
    have hlt_max : wtMax ≤ u * b + Smax.card * (u - 1) := by
      rw [← hmax2, totalWeight_def, ← hmax3, Finset.mul_sum, Finset.card_eq_sum_ones,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have := Nat.div_add_mod (w x) u; have := Nat.mod_lt (w x) hupos; omega
    have hle_min : u * b ≤ wtMin := by
      rw [← hmin2, totalWeight_def, ← hmin3, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦ Nat.mul_div_le (w x) u
    have hcu : Smax.card * (u - 1) ≤ n * (u - 1) :=
      Nat.mul_le_mul_right _ (by simpa using Smax.card_le_univ)
    have hmax_c : wtMax + (if h : pass < n then w ⟨pass, h⟩ else 0) ≤ c := by omega
    set hk := 2 * (b * (Q + 1) + q) + 1
    let cMax := if h : pass < n then insert ⟨pass, h⟩ Smax else Smax
    have hfk : stepFn hk = some (totalValue v cMax, cMax) := by
      dsimp only [stepFn, cMax]
      rw [show hk / 2 = b * (Q + 1) + q by omega, show hk % 2 = 1 by omega,
        show decide (1 = 0) = false by decide, hmax]
      simp only [hmax_L, hmax_c, and_self, ↓reduceIte]
    obtain ⟨q₀, hq₀, hval⟩ := hbest hk (List.mem_range.mpr (by omega)) _ hfk
    exact ⟨q₀.1, q₀.2, hq₀, Smax, fun x hx ↦ (hmax1 x hx).2, hmax4, hval⟩

/-- Exact feasibility reflection for `windowKnapsackApprox` whenever `1 ≤ kInv`. -/
theorem windowKnapsackApprox_eq_none_iff {n : ℕ} (w v : Fin n → ℕ) (L c kInv : ℕ)
    (hk : 1 ≤ kInv) :
    windowKnapsackApprox w v L c kInv = none ↔
      ¬ ∃ P : Finset (Fin n), IsWindowKnapsackFeasible w L c P := by
  dsimp only [windowKnapsackApprox, windowApproxLoop]
  by_cases hLc : L ≤ c
  · have hcond : ¬ (kInv = 0 ∨ c < L) := by omega
    rw [ite_eq_right hcond, Option.map_eq_none_iff]
    have hloop := foldBest_spec (List.range (n + 1))
      (fun pass ↦
        if (if h : pass < n then w ⟨pass, h⟩ ≤ c ∧ 0 < v ⟨pass, h⟩ else pass = n) then
          windowPassBest w v L c kInv (c / windowBucketStep n L c) pass else none)
      (fun p ↦ IsWindowKnapsackFeasible w L c p.2 ∧ totalValue v p.2 = p.1)
      fun pass _ p hp ↦ by
        by_cases hif : (if h : pass < n then w ⟨pass, h⟩ ≤ c ∧ 0 < v ⟨pass, h⟩ else pass = n)
        · rw [ite_eq_left hif] at hp; exact windowPassBest_sound w v L c kInv _ pass p hp
        · rw [ite_eq_right hif] at hp; nomatch hp
    constructor
    · intro hnone ⟨P₀, hP₀⟩
      have hP0w := (isWindowKnapsackFeasible_iff _ _ _ _).mp hP₀
      have hel : ∀ x ∈ P₀, passEligible w v c n x = true := fun x hx ↦ by
        simp only [passEligible, Nat.lt_irrefl, ↓reduceDIte, decide_eq_true_eq]
        exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx) hP0w.2
      obtain ⟨val, P, hpass, _⟩ := exists_feasible_in_pass w v L c kInv n hLc P₀ P₀ hP₀
        (by simp) hel (by simp [passScaledV, passQMax])
      obtain ⟨q, hq, _⟩ := hloop.2 n (List.mem_range.mpr (Nat.lt_succ_self n)) (val, P)
        (by simp [hpass])
      rw [hnone] at hq; nomatch hq
    · intro hno; by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨p, hp⟩
      exact hno ⟨p.2, (hloop.1 p hp).1⟩
  · rw [ite_eq_left (Or.inr (by omega))]
    exact ⟨fun _ ⟨P, hP⟩ ↦ not_isWindowKnapsackFeasible_of_lt w (by omega) P hP, fun _ ↦ rfl⟩

/-- Main correctness and `(1 - 1 / kInv)`-approximation theorem for `windowKnapsackApprox`. -/
theorem windowKnapsackApprox_spec {n : ℕ} (w v : Fin n → ℕ) (L c kInv : ℕ) (hk : 1 ≤ kInv)
    {T : Finset (Fin n)} (hT : windowKnapsackApprox w v L c kInv = some T) :
    IsWindowKnapsackFeasible w L c T ∧
      (kInv - 1) * optWindowKnapsackNat w v L c ≤ kInv * totalValue v T ∧
      (1 - (kInv : ℝ)⁻¹) * optWindowKnapsack w (fun i ↦ (v i : ℝ)) L c ≤
        totalValue (fun i ↦ (v i : ℝ)) T := by
  dsimp only [windowKnapsackApprox, windowApproxLoop] at hT
  have hcond : ¬ (kInv = 0 ∨ c < L) := fun hbad ↦ by rw [ite_eq_left hbad] at hT; cases hT
  have hLc : L ≤ c := by omega
  rw [ite_eq_right hcond] at hT
  obtain ⟨⟨valT, PT⟩, hloop, hPT⟩ := Option.map_eq_some_iff.mp hT
  dsimp only at hPT; subst hPT
  have hspec := foldBest_spec (List.range (n + 1))
    (fun pass ↦
      if (if h : pass < n then w ⟨pass, h⟩ ≤ c ∧ 0 < v ⟨pass, h⟩ else pass = n) then
        windowPassBest w v L c kInv (c / windowBucketStep n L c) pass else none)
    (fun p ↦ IsWindowKnapsackFeasible w L c p.2 ∧ totalValue v p.2 = p.1)
    fun pass _ p hp ↦ by
      by_cases hif : (if h : pass < n then w ⟨pass, h⟩ ≤ c ∧ 0 < v ⟨pass, h⟩ else pass = n)
      · rw [ite_eq_left hif] at hp; exact windowPassBest_sound w v L c kInv _ pass p hp
      · rw [ite_eq_right hif] at hp; nomatch hp
  obtain ⟨hTfeas, hTval⟩ := hspec.1 (valT, PT) hloop
  obtain ⟨Pstar, hPfeas, hPopt⟩ :=
    exists_isWindowKnapsackFeasible_eq_optWindowKnapsackNat w v L c ⟨PT, hTfeas⟩
  have hPfeas' := (isWindowKnapsackFeasible_iff _ _ _ _).mp hPfeas
  have hnat : (kInv - 1) * optWindowKnapsackNat w v L c ≤ kInv * totalValue v PT := by
    rw [← hPopt]; by_cases h0 : totalValue v Pstar = 0
    · rw [h0, mul_zero]; exact Nat.zero_le _
    · have hne : Pstar.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, totalValue_empty] at h0; exact h0 rfl
      obtain ⟨iStar, hiStar, hmaxV⟩ := Finset.exists_max_image Pstar v hne
      have hv_pos : 0 < v iStar := by
        by_contra hv0; exact h0 (Finset.sum_eq_zero fun x hx ↦ by have := hmaxV x hx; omega)
      have hw_le : w iStar ≤ c :=
        le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hiStar) hPfeas'.2
      let P' := Pstar.erase iStar
      have helig : ∀ x ∈ P', passEligible w v c iStar.1 x = true := fun x hx ↦ by
        simp only [passEligible, iStar.2, ↓reduceDIte, decide_eq_true_eq]
        have hxP := Finset.erase_subset _ _ hx
        exact ⟨fun heq ↦ Finset.ne_of_mem_erase hx (Fin.ext heq),
          le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hxP) hPfeas'.2, hmaxV x hxP⟩
      have hq_le : (∑ x ∈ P', passScaledV v kInv iStar.1 x) ≤ passQMax n kInv iStar.1 := by
        have hterm : ∀ x ∈ P', passScaledV v kInv iStar.1 x ≤ kInv * n := fun x hx ↦ by
          rw [passScaledV, dite_eq_left iStar.2, Nat.div_le_iff_le_mul_add_pred hv_pos]
          have := Nat.mul_le_mul_right (kInv * n) (hmaxV x (Finset.erase_subset _ _ hx))
          nlinarith
        calc (∑ x ∈ P', passScaledV v kInv iStar.1 x) ≤ ∑ _ ∈ P', (kInv * n) :=
              Finset.sum_le_sum hterm
          _ = P'.card * (kInv * n) := by simp
          _ ≤ n * (kInv * n) := Nat.mul_le_mul_right _ (by simpa using P'.card_le_univ)
          _ = passQMax n kInv iStar.1 := by simp [passQMax, iStar.2]
      obtain ⟨valP, Ppass, hpass, S, hSel, hSq, hSle⟩ := exists_feasible_in_pass w v L c kInv
        iStar.1 hLc Pstar P' hPfeas (by simp [P', iStar.2, Finset.insert_erase hiStar])
        helig hq_le
      obtain ⟨q', hq', hval'⟩ := hspec.2 iStar.1
        (List.mem_range.mpr (Nat.lt_succ_of_lt iStar.2)) (valP, Ppass)
        (by simp [iStar.2, hw_le, hv_pos, hpass])
      obtain rfl := Option.some.inj (hloop.symm.trans hq')
      have hiS : iStar ∉ S := fun h ↦ by
        have := hSel iStar h; simp [passEligible, iStar.2] at this
      have hP'ub : totalValue v P' * (kInv * n) ≤
          (∑ x ∈ P', passScaledV v kInv iStar.1 x) * v iStar + n * v iStar := by
        have hsum : totalValue v P' * (kInv * n) ≤
            (∑ x ∈ P', passScaledV v kInv iStar.1 x) * v iStar + P'.card * v iStar := by
          rw [totalValue_def, Finset.sum_mul, Finset.sum_mul, Finset.card_eq_sum_ones,
            Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ ↦ ?_; rw [passScaledV, dite_eq_left iStar.2]
          have := Nat.div_add_mod (v x * (kInv * n)) (v iStar)
          have := Nat.mod_lt (v x * (kInv * n)) hv_pos; nlinarith
        exact le_trans hsum (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by simpa using P'.card_le_univ)) _)
      have hSlb : (∑ x ∈ S, passScaledV v kInv iStar.1 x) * v iStar ≤
          totalValue v S * (kInv * n) := by
        rw [totalValue_def, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_le_sum fun x _ ↦ by
          rw [passScaledV, dite_eq_left iStar.2, mul_comm (v x)]; exact Nat.div_mul_le_self _ _
      rw [hSq] at hSlb
      have hPstar_v : totalValue v Pstar = v iStar + totalValue v P' := by
        rw [← totalValue_erase_add v hiStar, add_comm]
      have hcandS_v : totalValue v (insert iStar S) = v iStar + totalValue v S :=
        totalValue_insert v hiS
      have hSle' : totalValue v (insert iStar S) ≤ valP := by simpa [iStar.2] using hSle
      have hvi_le_opt : v iStar ≤ totalValue v Pstar := by rw [hPstar_v]; omega
      have hmid : totalValue v Pstar * (kInv * n) ≤
          totalValue v (insert iStar S) * (kInv * n) + n * totalValue v Pstar := by
        rw [hPstar_v, hcandS_v]; nlinarith
      have hsub_le : n * totalValue v Pstar ≤ totalValue v Pstar * (kInv * n) :=
        le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hk))
      have hcancel : n * ((kInv - 1) * totalValue v Pstar) ≤ n * (kInv * totalValue v PT) := by
        calc n * ((kInv - 1) * totalValue v Pstar)
            = totalValue v Pstar * (kInv * n) - n * totalValue v Pstar := by
                zify [hk, hsub_le]; ring
          _ ≤ totalValue v (insert iStar S) * (kInv * n) := by omega
          _ ≤ totalValue v PT * (kInv * n) :=
              Nat.mul_le_mul_right _ (by rw [hTval]; exact le_trans hSle' hval')
          _ = n * (kInv * totalValue v PT) := by ring
      exact Nat.le_of_mul_le_mul_left hcancel iStar.pos
  refine ⟨hTfeas, hnat, ?_⟩
  have hkpos : (0 : ℝ) < (kInv : ℝ) := Nat.cast_pos.mpr hk
  have hcastNat : (((kInv - 1) * optWindowKnapsackNat w v L c : ℕ) : ℝ) ≤
      ((kInv * totalValue v PT : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast [Nat.cast_sub hk] at hcastNat; rw [natCast_optWindowKnapsackNat] at hcastNat
  have hdiv := (div_le_iff₀' hkpos).mpr hcastNat
  have heq1 : ((kInv : ℝ) - 1) / (kInv : ℝ) = 1 - (kInv : ℝ)⁻¹ := by field_simp [ne_of_gt hkpos]
  have hcastT : ((totalValue v PT : ℕ) : ℝ) = totalValue (fun i ↦ (v i : ℝ)) PT := by
    simp [totalValue_def]
  rw [mul_div_right_comm, heq1, hcastT] at hdiv; exact hdiv

/-- `IsWindowKnapsackApprox` packaging of `windowKnapsackApprox_spec`. -/
theorem windowKnapsackApprox_isWindowKnapsackApprox {n : ℕ} (w v : Fin n → ℕ)
    (L c kInv : ℕ) (hk : 1 ≤ kInv) {T : Finset (Fin n)}
    (hT : windowKnapsackApprox w v L c kInv = some T) :
    IsWindowKnapsackApprox w (fun i ↦ (v i : ℝ)) L c (1 - (kInv : ℝ)⁻¹) T :=
  let ⟨h1, _, h3⟩ := windowKnapsackApprox_spec w v L c kInv hk hT; ⟨h1, h3⟩

/-- Real-threshold wrapper `windowKnapsackApprox w v ⌈β * c⌉ c kInv`. -/
noncomputable def windowKnapsackBetaApprox {n : ℕ} (w v : Fin n → ℕ) (c : ℕ) (β : ℝ)
    (kInv : ℕ) : Option (Finset (Fin n)) :=
  windowKnapsackApprox w v (Nat.ceil (β * (c : ℝ))) c kInv

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowKnapsackBetaApprox`. -/
lemma windowKnapsackBetaApprox_def {n : ℕ} (w v : Fin n → ℕ) (c : ℕ) (β : ℝ) (kInv : ℕ) :
    windowKnapsackBetaApprox w v c β kInv =
      windowKnapsackApprox w v (Nat.ceil (β * (c : ℝ))) c kInv := by rfl

/-- Exact feasibility reflection for `windowKnapsackBetaApprox` against `β * c ≤ w(P) ≤ c`. -/
theorem windowKnapsackBetaApprox_eq_none_iff {n : ℕ} (w v : Fin n → ℕ) (c : ℕ) (β : ℝ)
    (kInv : ℕ) (hk : 1 ≤ kInv) :
    windowKnapsackBetaApprox w v c β kInv = none ↔
      ¬ ∃ P : Finset (Fin n),
        β * (c : ℝ) ≤ (totalWeight w P : ℝ) ∧ (totalWeight w P : ℝ) ≤ (c : ℝ) := by
  rw [windowKnapsackBetaApprox_def, windowKnapsackApprox_eq_none_iff _ _ _ _ _ hk]
  simp only [isWindowKnapsackFeasible_natCeil_iff]

/-- Main guarantee for `windowKnapsackBetaApprox`: feasibility in `[β * c, c]` and optimality. -/
theorem windowKnapsackBetaApprox_spec {n : ℕ} (w v : Fin n → ℕ) (c : ℕ) (β : ℝ) (kInv : ℕ)
    (hk : 1 ≤ kInv) {T : Finset (Fin n)} (hT : windowKnapsackBetaApprox w v c β kInv = some T) :
    (β * (c : ℝ) ≤ (totalWeight w T : ℝ) ∧ (totalWeight w T : ℝ) ≤ (c : ℝ)) ∧
      (1 - (kInv : ℝ)⁻¹) *
          optWindowKnapsack w (fun i ↦ (v i : ℝ)) (Nat.ceil (β * (c : ℝ))) c ≤
        totalValue (fun i ↦ (v i : ℝ)) T := by
  rw [windowKnapsackBetaApprox_def] at hT
  obtain ⟨hfeas, _, hval⟩ := windowKnapsackApprox_spec w v (Nat.ceil (β * (c : ℝ))) c kInv hk hT
  exact ⟨(isWindowKnapsackFeasible_natCeil_iff w β c T).mp hfeas, hval⟩

/-- Xu's explicit `O((n + 1) / (1 - β))` bucket-count bound for `L = ⌈β * c⌉` (`0 ≤ β < 1`). -/
theorem windowBucket_div_le_real (n c : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ((c / windowBucketStep n (Nat.ceil (β * (c : ℝ))) c : ℕ) : ℝ) ≤
      4 * ((n : ℝ) + 1) / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  set L := Nat.ceil (β * (c : ℝ)); set u := windowBucketStep n L c
  have hupos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (windowBucketStep_pos n L c)
  by_cases hsmall : (1 - β) * (c : ℝ) ≤ 2 * ((n : ℝ) + 1)
  · have hdiv_le : ((c / u : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.div_le_self c u
    have hc_le : (c : ℝ) ≤ 2 * ((n : ℝ) + 1) / (1 - β) := (le_div_iff₀' h1β).mpr hsmall
    have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    exact le_trans (le_trans hdiv_le hc_le)
      (div_le_div_of_nonneg_right (by linarith) (le_of_lt h1β))
  · have hbig : 2 * ((n : ℝ) + 1) < (1 - β) * (c : ℝ) := lt_of_not_ge hsmall
    have hLlt : (L : ℝ) < β * (c : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hβ0 (Nat.cast_nonneg c))
    have hLc : L < c := by exact_mod_cast (by linarith : (L : ℝ) < (c : ℝ))
    have hge_n1 : n + 1 ≤ c - L := by
      have : (n : ℝ) + 1 ≤ ((c - L : ℕ) : ℝ) := by rw [Nat.cast_sub (le_of_lt hLc)]; linarith
      exact_mod_cast this
    have hu_eq : u = (c - L) / (n + 1) := by
      dsimp only [u, windowBucketStep]
      rw [max_eq_right ((Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr (by omega))]
    have hlt1 : c - L < (n + 1) * (u + 1) := by
      rw [hu_eq]; have := Nat.div_add_mod (c - L) (n + 1)
      have := Nat.mod_lt (c - L) (Nat.succ_pos n); nlinarith
    have h1u : 1 ≤ u := windowBucketStep_pos n L c
    have h2u : c - L < 2 * (n + 1) * u := by nlinarith
    have h2uR : (1 - β) * (c : ℝ) / 2 < 2 * ((n : ℝ) + 1) * (u : ℝ) := by
      have hcast : ((c - L : ℕ) : ℝ) < 2 * ((n : ℝ) + 1) * (u : ℝ) := by exact_mod_cast h2u
      rw [Nat.cast_sub (le_of_lt hLc)] at hcast; linarith
    have hcu_div : ((c / u : ℕ) : ℝ) ≤ (c : ℝ) / (u : ℝ) := by
      rw [le_div_iff₀ hupos]; exact_mod_cast Nat.div_mul_le_self c u
    have hc_lt : (c : ℝ) / (u : ℝ) < 4 * ((n : ℝ) + 1) / (1 - β) := by
      rw [div_lt_div_iff₀ hupos h1β]; linarith
    exact le_of_lt (lt_of_le_of_lt hcu_div hc_lt)

/-- Rational-threshold FPTAS taking `β = num / den` and unary slack bound `rInv`. -/
def windowKnapsackBetaRatApprox {n : ℕ} (w v : Fin n → ℕ) (c num den kInv rInv : ℕ) :
    Option (Finset (Fin n)) :=
  if 0 < den ∧ num < den ∧ den ≤ rInv * (den - num) then
    windowKnapsackApproxCapped w v (ceilMulRat num den c) c kInv (2 * rInv)
  else none

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowKnapsackBetaRatApprox`. -/
lemma windowKnapsackBetaRatApprox_def {n : ℕ} (w v : Fin n → ℕ) (c num den kInv rInv : ℕ) :
    windowKnapsackBetaRatApprox w v c num den kInv rInv =
      if 0 < den ∧ num < den ∧ den ≤ rInv * (den - num) then
        windowKnapsackApproxCapped w v (ceilMulRat num den c) c kInv (2 * rInv)
      else none := by rfl

private lemma ceilMulRat_bucket_ratio_le {c num den rInv : ℕ} (hden : 0 < den) (hnum : num < den)
    (hr : den ≤ rInv * (den - num)) : c / max 1 (c - ceilMulRat num den c) ≤ 2 * rInv := by
  set L := ceilMulRat num den c; set d := den - num; have hd : 0 < d := by omega
  have hrpos : 0 < rInv := by cases rInv <;> simp_all
  have hL : den * L ≤ num * c + den - 1 := by
    have := Nat.div_mul_le_self (num * c + den - 1) den; dsimp only [L, ceilMulRat]
    rw [mul_comm]; omega
  by_cases hsmall : d * c < 2 * den
  · have hlt : d * c < d * (2 * rInv) := by nlinarith
    exact le_trans (Nat.div_le_self c _) (le_of_lt ((Nat.mul_lt_mul_left hd).mp hlt))
  · have hbig : 2 * den ≤ d * c := le_of_not_gt hsmall
    have hden_c : den * c = num * c + d * c := by rw [← Nat.add_mul, show num + d = den by omega]
    have hLc : L ≤ c := by
      by_contra hlt; push Not at hlt
      have h1 : den * c + den * 1 ≤ den * L := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left den (Nat.succ_le_of_lt hlt)
      omega
    have hgap : d * c < 2 * (den * (c - L)) := by rw [Nat.mul_sub, hden_c]; omega
    have hcL_pos : 0 < c - L := by
      by_contra h0; push Not at h0; have hc0 : c - L = 0 := by omega
      rw [hc0, mul_zero, mul_zero] at hgap; omega
    rw [show max 1 (c - L) = c - L by omega]
    by_cases hq : c / (c - L) = 0
    · rw [hq]; exact Nat.zero_le _
    · have hdc_pos : 0 < d * c := by omega
      have hmul : (c / (c - L)) * (d * c) < (2 * rInv) * (d * c) := by
        calc (c / (c - L)) * (d * c) < (c / (c - L)) * (2 * (den * (c - L))) :=
              Nat.mul_lt_mul_of_pos_left hgap (Nat.pos_of_ne_zero hq)
          _ = 2 * den * ((c / (c - L)) * (c - L)) := by ring
          _ ≤ 2 * den * c := Nat.mul_le_mul_left _ (Nat.div_mul_le_self c (c - L))
          _ ≤ (2 * rInv) * (d * c) := by nlinarith
      exact le_of_lt ((Nat.mul_lt_mul_right hdc_pos).mp hmul)

/-- Equivalence between `windowKnapsackBetaRatApprox` and `windowKnapsackApprox`. -/
theorem windowKnapsackBetaRatApprox_eq_windowKnapsackApprox {n : ℕ} (w v : Fin n → ℕ)
    (c num den kInv rInv : ℕ) (hden : 0 < den) (hnum : num < den)
    (hr : den ≤ rInv * (den - num)) :
    windowKnapsackBetaRatApprox w v c num den kInv rInv =
      windowKnapsackApprox w v (ceilMulRat num den c) c kInv := by
  rw [windowKnapsackBetaRatApprox_def, ite_eq_left ⟨hden, hnum, hr⟩]
  exact windowKnapsackApproxCapped_eq_windowKnapsackApprox w v _ c kInv (2 * rInv)
    fun _ ↦ ceilMulRat_bucket_ratio_le hden hnum hr

/-- Exact feasibility reflection for `windowKnapsackBetaRatApprox`. -/
theorem windowKnapsackBetaRatApprox_eq_none_iff {n : ℕ} (w v : Fin n → ℕ)
    (c num den kInv rInv : ℕ) (hk : 1 ≤ kInv) (hden : 0 < den) (hnum : num < den)
    (hr : den ≤ rInv * (den - num)) :
    windowKnapsackBetaRatApprox w v c num den kInv rInv = none ↔
      ¬ ∃ P : Finset (Fin n),
        (num : ℝ) / (den : ℝ) * (c : ℝ) ≤ (totalWeight w P : ℝ) ∧
          (totalWeight w P : ℝ) ≤ (c : ℝ) := by
  rw [windowKnapsackBetaRatApprox_eq_windowKnapsackApprox w v c num den kInv rInv hden hnum hr,
    windowKnapsackApprox_eq_none_iff _ _ _ _ _ hk]
  simp only [isWindowKnapsackFeasible_ceilMulRat_iff w hden]

/-- Main correctness and approximation guarantee for `windowKnapsackBetaRatApprox`. -/
theorem windowKnapsackBetaRatApprox_spec {n : ℕ} (w v : Fin n → ℕ) (c num den kInv rInv : ℕ)
    (hk : 1 ≤ kInv) (hden : 0 < den) (hnum : num < den) (hr : den ≤ rInv * (den - num))
    {T : Finset (Fin n)} (hT : windowKnapsackBetaRatApprox w v c num den kInv rInv = some T) :
    ((num : ℝ) / (den : ℝ) * (c : ℝ) ≤ (totalWeight w T : ℝ) ∧
        (totalWeight w T : ℝ) ≤ (c : ℝ)) ∧
      (1 - (kInv : ℝ)⁻¹) *
          optWindowKnapsack w (fun i ↦ (v i : ℝ)) (ceilMulRat num den c) c ≤
        totalValue (fun i ↦ (v i : ℝ)) T := by
  rw [windowKnapsackBetaRatApprox_eq_windowKnapsackApprox
    w v c num den kInv rInv hden hnum hr] at hT
  obtain ⟨hfeas, _, hval⟩ := windowKnapsackApprox_spec w v (ceilMulRat num den c) c kInv hk hT
  exact ⟨(isWindowKnapsackFeasible_ceilMulRat_iff w hden c T).mp hfeas, hval⟩

end XuFPTAS

end PaperLib.Optimization
