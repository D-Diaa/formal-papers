/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Fin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Biogeography-Based Optimization

Domain-agnostic theory of Biogeography-Based Optimization (BBO; D. Simon, *IEEE Transactions on
Evolutionary Computation*, 12(6):702–713, 2008) over finite island populations `Fin N → H` and
product Suitability Index Variable (SIV) spaces `S → α`:

1. **Emigration and immigration rate schedules**: unit-interval rate schedules
   `PaperLib.Optimization.Biogeography.IsRateSchedule`, complementary immigration rates
   `PaperLib.Optimization.Biogeography.immigrationRate`, order-duality laws, and the canonical
   linear suitability schedule `PaperLib.Optimization.Biogeography.linearEmigrationRate`.
2. **Cost-ranked sorting, best habitat, and sharp elitism**: deterministic stable cost-ranking
   permutations `PaperLib.Optimization.Biogeography.rankPerm`, sorted populations
   `PaperLib.Optimization.Biogeography.sortedPop`, empirical minimum cost
   `PaperLib.Optimization.Biogeography.popMinCost`, canonical best habitat
   `PaperLib.Optimization.Biogeography.bestHabitat`, elitist replacement
   `PaperLib.Optimization.Biogeography.replaceWorstWithElites`, the sharp minimum-cost formula
   `min (popMinCost cost x) (popMinCost cost z)` under `1 ≤ E` and `E < N`, and boundary
   counterexamples at `E = 0` and `E = N`.
3. **Feature-space migration and elitist BBO trajectories**: SIV-level migration
   `PaperLib.Optimization.Biogeography.migrateHabitat`, generational elitist transitions
   `PaperLib.Optimization.Biogeography.bboGenStep`, multi-generation trajectories
   `PaperLib.Optimization.Biogeography.bboTrajectory`, product-space migration-plus-mutation
   operators `PaperLib.Optimization.Biogeography.productBboEvolve`, antitone minimum-cost descent,
   invariant and box-feasibility persistence, homogeneous consensus fixed points, and an explicit
   two-generation strict-descent witness on `N = 3` habitats in `Fin 2 → ℝ` illustrating both
   pure-migration recombination and mutation-driven escape from coordinate consensus.

## Main declarations

- `PaperLib.Optimization.Biogeography.immigrationRate`,
  `PaperLib.Optimization.Biogeography.IsRateSchedule`,
  `PaperLib.Optimization.Biogeography.isRateSchedule_immigrationRate_iff`,
  `PaperLib.Optimization.Biogeography.emigration_add_immigration`,
  `PaperLib.Optimization.Biogeography.immigrationRate_mono_of_antitone`,
  `PaperLib.Optimization.Biogeography.immigrationRate_strictMono_of_strictAnti`,
  `PaperLib.Optimization.Biogeography.linearEmigrationRate`,
  `PaperLib.Optimization.Biogeography.isRateSchedule_linearEmigrationRate`,
  `PaperLib.Optimization.Biogeography.strictAnti_linearEmigrationRate`,
  `PaperLib.Optimization.Biogeography.immigrationRate_linearEmigrationRate`.
- `PaperLib.Optimization.Biogeography.rankPerm`,
  `PaperLib.Optimization.Biogeography.monotone_cost_rankPerm`,
  `PaperLib.Optimization.Biogeography.sortedPop`,
  `PaperLib.Optimization.Biogeography.monotone_cost_sortedPop`,
  `PaperLib.Optimization.Biogeography.sortedPop_mem_range`,
  `PaperLib.Optimization.Biogeography.popMinCost`,
  `PaperLib.Optimization.Biogeography.popMinCost_sortedPop`,
  `PaperLib.Optimization.Biogeography.cost_sortedPop_zero_eq_popMinCost`,
  `PaperLib.Optimization.Biogeography.bestHabitat`,
  `PaperLib.Optimization.Biogeography.cost_bestHabitat_eq_popMinCost`,
  `PaperLib.Optimization.Biogeography.replaceWorstWithElites`,
  `PaperLib.Optimization.Biogeography.replaceWorstWithElites_preserves`,
  `PaperLib.Optimization.Biogeography.popMinCost_replaceWorstWithElites_le_left`,
  `PaperLib.Optimization.Biogeography.popMinCost_replaceWorstWithElites_le_right`,
  `PaperLib.Optimization.Biogeography.popMinCost_replaceWorstWithElites_eq_min`,
  `PaperLib.Optimization.Biogeography.exists_popMinCost_lt_replaceWorstWithElites_zero`,
  `PaperLib.Optimization.Biogeography.exists_popMinCost_lt_replaceWorstWithElites_self`.
- `PaperLib.Optimization.Biogeography.migrateHabitat`,
  `PaperLib.Optimization.Biogeography.migrateHabitat_const`,
  `PaperLib.Optimization.Biogeography.migrateHabitat_mem_feature_set`,
  `PaperLib.Optimization.Biogeography.bboGenStep`,
  `PaperLib.Optimization.Biogeography.bboTrajectory`,
  `PaperLib.Optimization.Biogeography.popMinCost_bboGenStep_le`,
  `PaperLib.Optimization.Biogeography.popMinCost_bboGenStep_eq_min`,
  `PaperLib.Optimization.Biogeography.antitone_popMinCost_bboTrajectory`,
  `PaperLib.Optimization.Biogeography.bboTrajectory_preserves`,
  `PaperLib.Optimization.Biogeography.bboGenStep_const_of_evolve_const`,
  `PaperLib.Optimization.Biogeography.productBboEvolve`,
  `PaperLib.Optimization.Biogeography.one_le_traceCost_migrateHabitat_step1`,
  `PaperLib.Optimization.Biogeography.tracePopMinCost_strict_descent`.
-/

public section

namespace PaperLib.Optimization.Biogeography

/-! ### Emigration and immigration rate schedules -/

section RateSchedules
variable {N : ℕ}

/-- Complementary immigration rate schedule `λ k = 1 - μ k` associated with an emigration rate
schedule `μ : Fin N → ℝ`. -/
@[expose] noncomputable def immigrationRate (μ : Fin N → ℝ) (k : Fin N) : ℝ := 1 - μ k

/-- Definitional equality for `PaperLib.Optimization.Biogeography.immigrationRate`. -/
lemma immigrationRate_def (μ : Fin N → ℝ) : immigrationRate μ = fun k ↦ 1 - μ k := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.Biogeography.immigrationRate`. -/
@[simp, grind =] lemma immigrationRate_apply (μ : Fin N → ℝ) (k : Fin N) :
    immigrationRate μ k = 1 - μ k := rfl

/-- Applying `immigrationRate` twice recovers the original rate schedule. -/
@[simp] theorem immigrationRate_immigrationRate (μ : Fin N → ℝ) :
    immigrationRate (immigrationRate μ) = μ := by ext k; simp

/-- The complementary rate transform `immigrationRate` is injective. -/
theorem immigrationRate_injective : Function.Injective (immigrationRate (N := N)) :=
  Function.LeftInverse.injective immigrationRate_immigrationRate

/-- Unit-interval rate-schedule predicate requiring `μ k ∈ [0, 1]` for every rank `k : Fin N`. -/
@[expose] def IsRateSchedule (μ : Fin N → ℝ) : Prop := ∀ k, μ k ∈ Set.Icc 0 1

/-- Definitional equality for `PaperLib.Optimization.Biogeography.IsRateSchedule`. -/
lemma isRateSchedule_def (μ : Fin N → ℝ) : IsRateSchedule μ = ∀ k, μ k ∈ Set.Icc 0 1 := rfl

/-- Logical characterization of `PaperLib.Optimization.Biogeography.IsRateSchedule`. -/
lemma isRateSchedule_iff {μ : Fin N → ℝ} :
    IsRateSchedule μ ↔ ∀ k, μ k ∈ Set.Icc 0 1 := Iff.rfl

/-- Every entry of a rate schedule belongs to `Set.Icc 0 1`. -/
lemma IsRateSchedule.mem_Icc {μ : Fin N → ℝ} (h : IsRateSchedule μ) (k : Fin N) :
    μ k ∈ Set.Icc 0 1 := h k

/-- Every entry of a rate schedule is nonnegative. -/
lemma IsRateSchedule.nonneg {μ : Fin N → ℝ} (h : IsRateSchedule μ) (k : Fin N) :
    0 ≤ μ k := (h k).1

/-- Every entry of a rate schedule is at most `1`. -/
lemma IsRateSchedule.le_one {μ : Fin N → ℝ} (h : IsRateSchedule μ) (k : Fin N) :
    μ k ≤ 1 := (h k).2

/-- A rate schedule preserves `IsRateSchedule` under `immigrationRate`. -/
theorem IsRateSchedule.immigrationRate {μ : Fin N → ℝ} (h : IsRateSchedule μ) :
    IsRateSchedule (immigrationRate μ) := fun k ↦
  ⟨sub_nonneg.mpr (h.le_one k), sub_le_self 1 (h.nonneg k)⟩

/-- Complementary immigration rates form a unit-interval schedule if and only if the emigration
rates form a unit-interval schedule. -/
theorem isRateSchedule_immigrationRate_iff {μ : Fin N → ℝ} :
    IsRateSchedule (immigrationRate μ) ↔ IsRateSchedule μ :=
  ⟨fun h ↦ immigrationRate_immigrationRate μ ▸ h.immigrationRate, IsRateSchedule.immigrationRate⟩

/-- Emigration rate and complementary immigration rate sum to `1` at every rank `k`. -/
theorem emigration_add_immigration (μ : Fin N → ℝ) (k : Fin N) :
    μ k + immigrationRate μ k = 1 := by simp

/-- Complementary immigration rate and emigration rate sum to `1` at every rank `k`. -/
theorem immigration_add_emigration (μ : Fin N → ℝ) (k : Fin N) :
    immigrationRate μ k + μ k = 1 := by rw [add_comm, emigration_add_immigration]

/-- If the emigration schedule `μ` is antitone in cost rank, then `immigrationRate μ` is monotone
in cost rank. -/
theorem immigrationRate_mono_of_antitone {μ : Fin N → ℝ} (hμ : Antitone μ) :
    Monotone (immigrationRate μ) := fun _ _ hij ↦ sub_le_sub_left (hμ hij) 1

/-- `immigrationRate μ` is monotone if and only if `μ` is antitone. -/
theorem monotone_immigrationRate_iff {μ : Fin N → ℝ} :
    Monotone (immigrationRate μ) ↔ Antitone μ :=
  ⟨fun h _ _ hij ↦ by simpa using sub_le_sub_left (h hij) 1, immigrationRate_mono_of_antitone⟩

/-- If the emigration schedule `μ` is strictly antitone in cost rank, then `immigrationRate μ` is
strictly monotone in cost rank. -/
theorem immigrationRate_strictMono_of_strictAnti {μ : Fin N → ℝ} (hμ : StrictAnti μ) :
    StrictMono (immigrationRate μ) := fun _ _ hij ↦ sub_lt_sub_left (hμ hij) 1

/-- `immigrationRate μ` is strictly monotone if and only if `μ` is strictly antitone. -/
theorem strictMono_immigrationRate_iff {μ : Fin N → ℝ} :
    StrictMono (immigrationRate μ) ↔ StrictAnti μ :=
  ⟨fun h _ _ hij ↦ by simpa using sub_lt_sub_left (h hij) 1,
    immigrationRate_strictMono_of_strictAnti⟩

/-- Canonical normalized linear suitability emigration rate `μ_k = (N - k) / N` on cost-ranked
slots `k : Fin N`, assigning species count `N - k` to rank `k`. -/
@[expose] noncomputable def linearEmigrationRate (N : ℕ) (k : Fin N) : ℝ :=
  ((N : ℝ) - (k.val : ℝ)) / (N : ℝ)

/-- Definitional equality for `PaperLib.Optimization.Biogeography.linearEmigrationRate`. -/
lemma linearEmigrationRate_def (N : ℕ) :
    linearEmigrationRate N = fun k : Fin N ↦ ((N : ℝ) - (k.val : ℝ)) / (N : ℝ) := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.Biogeography.linearEmigrationRate`. -/
@[simp, grind =] lemma linearEmigrationRate_apply (N : ℕ) (k : Fin N) :
    linearEmigrationRate N k = ((N : ℝ) - (k.val : ℝ)) / (N : ℝ) := rfl

/-- At the best rank `k = 0`, `linearEmigrationRate N 0 = 1`. -/
theorem linearEmigrationRate_zero (N : ℕ) [NeZero N] : linearEmigrationRate N 0 = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [hN]

/-- The canonical linear emigration schedule `linearEmigrationRate N` takes values in `[0, 1]`. -/
theorem isRateSchedule_linearEmigrationRate (N : ℕ) [NeZero N] :
    IsRateSchedule (linearEmigrationRate N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  intro k
  have hk_le : (k.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr k.isLt.le
  have hk_nonneg : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
  exact ⟨div_nonneg (sub_nonneg.mpr hk_le) hNpos.le,
    (div_le_one hNpos).mpr (sub_le_self (N : ℝ) hk_nonneg)⟩

/-- The canonical linear emigration schedule is strictly decreasing with respect to cost rank. -/
theorem strictAnti_linearEmigrationRate (N : ℕ) [NeZero N] :
    StrictAnti (linearEmigrationRate N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  intro i j hij
  exact div_lt_div_of_pos_right (sub_lt_sub_left (Nat.cast_lt.mpr hij) (N : ℝ)) hNpos

/-- Closed-form complementary immigration rate `λ_k = k / N` for `linearEmigrationRate N`. -/
theorem immigrationRate_linearEmigrationRate (N : ℕ) [NeZero N] (k : Fin N) :
    immigrationRate (linearEmigrationRate N) k = (k.val : ℝ) / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [immigrationRate_apply, linearEmigrationRate_apply, one_sub_div hN]
  ring

/-- At the best rank `k = 0`, the linear immigration rate vanishes (`λ_0 = 0`). -/
theorem immigrationRate_linearEmigrationRate_zero (N : ℕ) [NeZero N] :
    immigrationRate (linearEmigrationRate N) 0 = 0 := by
  rw [immigrationRate_linearEmigrationRate]; simp

/-- The complementary linear immigration schedule is strictly increasing in cost rank. -/
theorem strictMono_immigrationRate_linearEmigrationRate (N : ℕ) [NeZero N] :
    StrictMono (immigrationRate (linearEmigrationRate N)) :=
  immigrationRate_strictMono_of_strictAnti (strictAnti_linearEmigrationRate N)

/-- The constant function `2` fails `IsRateSchedule` because it exceeds `1`. -/
theorem not_isRateSchedule_const_two : ¬ IsRateSchedule (fun _ : Fin 2 ↦ (2 : ℝ)) := by
  intro h; have hle := h.le_one 0; norm_num at hle

/-- The constant function `-1` fails `IsRateSchedule` because it is negative. -/
theorem not_isRateSchedule_const_neg_one : ¬ IsRateSchedule (fun _ : Fin 2 ↦ (-1 : ℝ)) := by
  intro h; have hnn := h.nonneg 0; norm_num at hnn

end RateSchedules

/-! ### Cost-ranked sorting, empirical best habitat, and sharp elitist replacement -/

section SortingAndElitism
variable {H : Type*} {N : ℕ}

/-- Stable cost-ranking permutation sorting a population `x : Fin N → H` in nondecreasing order of
`cost ∘ x`, breaking equal-cost ties by increasing habitat index via `Tuple.sort`. -/
@[expose] noncomputable def rankPerm (cost : H → ℝ) (x : Fin N → H) : Equiv.Perm (Fin N) :=
  Tuple.sort (cost ∘ x)

/-- Definitional equality for `PaperLib.Optimization.Biogeography.rankPerm`. -/
lemma rankPerm_def (cost : H → ℝ) (x : Fin N → H) : rankPerm cost x = Tuple.sort (cost ∘ x) := rfl

/-- Costs along `rankPerm cost x` are monotone nondecreasing in rank `k : Fin N`. -/
theorem monotone_cost_rankPerm (cost : H → ℝ) (x : Fin N → H) :
    Monotone (fun k ↦ cost (x (rankPerm cost x k))) :=
  Tuple.monotone_sort (cost ∘ x)

/-- Among two ranks `k₁ ≤ k₂` of equal cost, `rankPerm` places the smaller original index first. -/
theorem rankPerm_le_of_cost_eq {cost : H → ℝ} {x : Fin N → H} {k₁ k₂ : Fin N}
    (hk : k₁ ≤ k₂) (hc : cost (x (rankPerm cost x k₁)) = cost (x (rankPerm cost x k₂))) :
    rankPerm cost x k₁ ≤ rankPerm cost x k₂ :=
  Tuple.isStable_sort (cost ∘ x) hk hc

/-- `rankPerm cost x` is the identity permutation if and only if `k ↦ cost (x k)` is already
monotone. -/
theorem rankPerm_eq_refl_iff_monotone {cost : H → ℝ} {x : Fin N → H} :
    rankPerm cost x = Equiv.refl (Fin N) ↔ Monotone (cost ∘ x) :=
  Tuple.sort_eq_refl_iff_monotone

/-- If `σ` orders `x` into strictly increasing cost, then `rankPerm cost x = σ`. -/
theorem rankPerm_eq_of_strictMono {cost : H → ℝ} {x : Fin N → H} {σ : Equiv.Perm (Fin N)}
    (hσ : StrictMono (fun k ↦ cost (x (σ k)))) :
    rankPerm cost x = σ := by
  symm; rw [rankPerm_def, Tuple.eq_sort_iff]
  refine ⟨hσ.monotone, fun i j _ hij ↦ ?_⟩
  obtain rfl : i = j := hσ.injective hij
  exact le_rfl

/-- For a constant population `fun _ ↦ h`, `rankPerm` is the identity permutation. -/
@[simp] theorem rankPerm_const (cost : H → ℝ) (h : H) :
    rankPerm cost (fun _ : Fin N ↦ h) = Equiv.refl (Fin N) :=
  rankPerm_eq_refl_iff_monotone.mpr monotone_const

/-- Population `x : Fin N → H` rearranged in nondecreasing cost order via `rankPerm cost x`. -/
@[expose] noncomputable def sortedPop (cost : H → ℝ) (x : Fin N → H) (k : Fin N) : H :=
  x (rankPerm cost x k)

/-- Definitional equality for `PaperLib.Optimization.Biogeography.sortedPop`. -/
lemma sortedPop_def (cost : H → ℝ) (x : Fin N → H) :
    sortedPop cost x = fun k ↦ x (rankPerm cost x k) := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.Biogeography.sortedPop`. -/
@[simp, grind =] lemma sortedPop_apply (cost : H → ℝ) (x : Fin N → H) (k : Fin N) :
    sortedPop cost x k = x (rankPerm cost x k) := rfl

/-- Costs along `sortedPop cost x` are monotone nondecreasing in rank `k : Fin N`. -/
theorem monotone_cost_sortedPop (cost : H → ℝ) (x : Fin N → H) :
    Monotone (fun k ↦ cost (sortedPop cost x k)) :=
  monotone_cost_rankPerm cost x

/-- Every habitat in `sortedPop cost x` belongs to the original population `x`. -/
theorem sortedPop_mem_range (cost : H → ℝ) (x : Fin N → H) (k : Fin N) :
    ∃ i, sortedPop cost x k = x i := ⟨rankPerm cost x k, rfl⟩

/-- Every habitat `x i` of the original population appears at some rank of `sortedPop cost x`. -/
theorem exists_sortedPop_eq (cost : H → ℝ) (x : Fin N → H) (i : Fin N) :
    ∃ k, sortedPop cost x k = x i := ⟨(rankPerm cost x).symm i, by simp⟩

/-- Sorting a population whose costs are already monotone leaves the population unchanged. -/
theorem sortedPop_eq_self_of_monotone {cost : H → ℝ} {x : Fin N → H}
    (hx : Monotone (fun k ↦ cost (x k))) : sortedPop cost x = x := by
  have hperm : rankPerm cost x = Equiv.refl (Fin N) := rankPerm_eq_refl_iff_monotone.mpr hx
  ext k; simp [hperm]

/-- Cost-ranked sorting is idempotent. -/
@[simp] theorem sortedPop_sortedPop (cost : H → ℝ) (x : Fin N → H) :
    sortedPop cost (sortedPop cost x) = sortedPop cost x :=
  sortedPop_eq_self_of_monotone (monotone_cost_sortedPop cost x)

/-- Cost-ranked sorting fixes any homogeneous constant population `fun _ ↦ h`. -/
@[simp] theorem sortedPop_const (cost : H → ℝ) (h : H) :
    sortedPop cost (fun _ : Fin N ↦ h) = fun _ ↦ h := by ext k; simp

/-- `sortedPop` preserves any habitat predicate `P` satisfied across `x`. -/
theorem sortedPop_preserves {P : H → Prop} (cost : H → ℝ) {x : Fin N → H}
    (hx : ∀ i, P (x i)) (k : Fin N) : P (sortedPop cost x k) := hx (rankPerm cost x k)

/-- Empirical minimum cost across a nonempty population `x : Fin N → H`. -/
@[expose] noncomputable def popMinCost [NeZero N] (cost : H → ℝ) (x : Fin N → H) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ cost (x i))

/-- Definitional equality for `PaperLib.Optimization.Biogeography.popMinCost`. -/
lemma popMinCost_def [NeZero N] (cost : H → ℝ) (x : Fin N → H) :
    popMinCost cost x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ cost (x i)) := rfl

/-- `popMinCost cost x` is a lower bound on `cost (x i)` for every slot `i : Fin N`. -/
theorem popMinCost_le [NeZero N] (cost : H → ℝ) (x : Fin N → H) (i : Fin N) :
    popMinCost cost x ≤ cost (x i) :=
  Finset.inf'_le (fun j ↦ cost (x j)) (Finset.mem_univ i)

/-- A threshold `c` bounds `popMinCost cost x` from below iff it bounds `cost (x i)` for all `i`. -/
theorem le_popMinCost_iff [NeZero N] {cost : H → ℝ} {x : Fin N → H} {c : ℝ} :
    c ≤ popMinCost cost x ↔ ∀ i, c ≤ cost (x i) := by simp [popMinCost_def]

/-- `popMinCost cost x` is strictly below `c` iff some habitat `x i` has cost strictly below `c`. -/
theorem popMinCost_lt_iff [NeZero N] {cost : H → ℝ} {x : Fin N → H} {c : ℝ} :
    popMinCost cost x < c ↔ ∃ i, cost (x i) < c := by simp [popMinCost_def]

/-- Attainment of `popMinCost cost x` by at least one habitat in `x`. -/
theorem exists_eq_popMinCost [NeZero N] (cost : H → ℝ) (x : Fin N → H) :
    ∃ i, cost (x i) = popMinCost cost x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin N ↦ cost (x j))
  exact ⟨i, hi.symm⟩

/-- `popMinCost` is invariant under arbitrary permutations of the population slots. -/
theorem popMinCost_comp_perm [NeZero N] (cost : H → ℝ) (x : Fin N → H) (σ : Equiv.Perm (Fin N)) :
    popMinCost cost (x ∘ σ) = popMinCost cost x := by
  refine le_antisymm ?_ ?_
  · rw [le_popMinCost_iff]; intro i; simpa using popMinCost_le cost (x ∘ σ) (σ.symm i)
  · rw [le_popMinCost_iff]; intro i; exact popMinCost_le cost x (σ i)

/-- Cost-ranked sorting preserves `popMinCost`. -/
@[simp] theorem popMinCost_sortedPop [NeZero N] (cost : H → ℝ) (x : Fin N → H) :
    popMinCost cost (sortedPop cost x) = popMinCost cost x :=
  popMinCost_comp_perm cost x (rankPerm cost x)

/-- Rank `0` of `sortedPop cost x` attains `popMinCost cost x`. -/
theorem cost_sortedPop_zero_eq_popMinCost [NeZero N] (cost : H → ℝ) (x : Fin N → H) :
    cost (sortedPop cost x 0) = popMinCost cost x := by
  refine le_antisymm ?_ (popMinCost_le cost x (rankPerm cost x 0))
  rw [le_popMinCost_iff]; intro i
  simpa using monotone_cost_sortedPop cost x (Fin.zero_le ((rankPerm cost x).symm i))

/-- Minimum cost of a homogeneous constant population `fun _ ↦ h` equals `cost h`. -/
@[simp] theorem popMinCost_const [NeZero N] (cost : H → ℝ) (h : H) :
    popMinCost cost (fun _ : Fin N ↦ h) = cost h := by
  rw [← cost_sortedPop_zero_eq_popMinCost, sortedPop_const]

/-- `rankPerm cost x 0` is the least index attaining `popMinCost cost x`. -/
theorem rankPerm_zero_le_of_cost_eq_popMinCost [NeZero N] {cost : H → ℝ} {x : Fin N → H}
    {i : Fin N} (hi : cost (x i) = popMinCost cost x) :
    rankPerm cost x 0 ≤ i := by
  let k := (rankPerm cost x).symm i
  have hk : cost (x (rankPerm cost x 0)) = cost (x (rankPerm cost x k)) := by
    have h0 : cost (x (rankPerm cost x 0)) = popMinCost cost x :=
      cost_sortedPop_zero_eq_popMinCost cost x
    simpa [k, hi] using h0
  simpa [k] using rankPerm_le_of_cost_eq (Fin.zero_le k) hk

/-- Canonical best habitat `sortedPop cost x 0` of a nonempty population `x : Fin N → H`. -/
@[expose] noncomputable def bestHabitat [NeZero N] (cost : H → ℝ) (x : Fin N → H) : H :=
  sortedPop cost x 0

/-- Definitional equality for `PaperLib.Optimization.Biogeography.bestHabitat`. -/
lemma bestHabitat_def [NeZero N] (cost : H → ℝ) (x : Fin N → H) :
    bestHabitat cost x = sortedPop cost x 0 := rfl

/-- The cost of `bestHabitat cost x` equals `popMinCost cost x`. -/
theorem cost_bestHabitat_eq_popMinCost [NeZero N] (cost : H → ℝ) (x : Fin N → H) :
    cost (bestHabitat cost x) = popMinCost cost x :=
  cost_sortedPop_zero_eq_popMinCost cost x

/-- `bestHabitat cost x` has cost at most `cost (x i)` for every slot `i : Fin N`. -/
theorem cost_bestHabitat_le [NeZero N] (cost : H → ℝ) (x : Fin N → H) (i : Fin N) :
    cost (bestHabitat cost x) ≤ cost (x i) :=
  (cost_bestHabitat_eq_popMinCost cost x).trans_le (popMinCost_le cost x i)

/-- `bestHabitat cost x` is realized by one of the habitats in `x`. -/
theorem bestHabitat_mem_range [NeZero N] (cost : H → ℝ) (x : Fin N → H) :
    ∃ i, bestHabitat cost x = x i := sortedPop_mem_range cost x 0

/-- Elitist replacement operator combining parent population `x` and candidate offspring population
`z` with elitism count `E : ℕ`: letting `e := min E N`, slots `0, ..., N - e - 1` retain the
`N - e` lowest-cost habitats of `sortedPop cost z`, while the `e` worst slots `N - e, ..., N - 1`
are overwritten by the `e` lowest-cost parent elites `sortedPop cost x 0, ...,
sortedPop cost x (e - 1)`. -/
@[expose] noncomputable def replaceWorstWithElites (cost : H → ℝ) (E : ℕ) (x z : Fin N → H)
    (k : Fin N) : H :=
  let e := min E N
  if hk : k.val < N - e then sortedPop cost z k
  else sortedPop cost x ⟨k.val - (N - e), by omega⟩

/-- Definitional equality for `PaperLib.Optimization.Biogeography.replaceWorstWithElites`. -/
lemma replaceWorstWithElites_def (cost : H → ℝ) (E : ℕ) (x z : Fin N → H) :
    replaceWorstWithElites cost E x z = fun k ↦
      let e := min E N
      if hk : k.val < N - e then sortedPop cost z k
      else sortedPop cost x ⟨k.val - (N - e), by omega⟩ := rfl

/-- Evaluation of `replaceWorstWithElites` in the surviving offspring regime
`k.val < N - min E N`. -/
theorem replaceWorstWithElites_apply_of_lt (cost : H → ℝ) (E : ℕ) (x z : Fin N → H)
    {k : Fin N} (hk : k.val < N - min E N) :
    replaceWorstWithElites cost E x z k = sortedPop cost z k := by
  simp [replaceWorstWithElites_def, hk]

/-- Evaluation of `replaceWorstWithElites` in the parent-elite replacement regime
`N - min E N ≤ k.val`. -/
theorem replaceWorstWithElites_apply_of_ge (cost : H → ℝ) (E : ℕ) (x z : Fin N → H)
    {k : Fin N} (hk : N - min E N ≤ k.val) :
    replaceWorstWithElites cost E x z k =
      sortedPop cost x ⟨k.val - (N - min E N), by omega⟩ := by
  have hnot : ¬ k.val < N - min E N := not_lt.mpr hk
  simp [replaceWorstWithElites_def, hnot]

/-- With zero elites (`E = 0`), `replaceWorstWithElites` reduces to `sortedPop cost z`. -/
@[simp] theorem replaceWorstWithElites_zero (cost : H → ℝ) (x z : Fin N → H) :
    replaceWorstWithElites cost 0 x z = sortedPop cost z := by
  ext k; rw [replaceWorstWithElites_apply_of_lt cost 0 x z (by simp [k.isLt])]

/-- When `N ≤ E`, all `N` slots are overwritten by `sortedPop cost x`. -/
theorem replaceWorstWithElites_of_ge (cost : H → ℝ) {E : ℕ} (hEN : N ≤ E) (x z : Fin N → H) :
    replaceWorstWithElites cost E x z = sortedPop cost x := by
  ext k
  have hmin : min E N = N := min_eq_right hEN
  rw [replaceWorstWithElites_apply_of_ge cost E x z (by omega)]; simp [hmin]

/-- Every habitat in `replaceWorstWithElites cost E x z` originates from either `x` or `z`. -/
theorem replaceWorstWithElites_mem_or (cost : H → ℝ) (E : ℕ) (x z : Fin N → H) (k : Fin N) :
    (∃ i, replaceWorstWithElites cost E x z k = x i) ∨
      (∃ j, replaceWorstWithElites cost E x z k = z j) := by
  by_cases hk : k.val < N - min E N
  · right; rw [replaceWorstWithElites_apply_of_lt cost E x z hk]; exact sortedPop_mem_range cost z k
  · left
    rw [replaceWorstWithElites_apply_of_ge cost E x z (not_lt.mp hk)]
    exact sortedPop_mem_range cost x _

/-- `replaceWorstWithElites` preserves any habitat invariant `P` satisfied by both `x` and `z`. -/
theorem replaceWorstWithElites_preserves {P : H → Prop} (cost : H → ℝ) (E : ℕ)
    {x z : Fin N → H} (hx : ∀ i, P (x i)) (hz : ∀ i, P (z i)) (k : Fin N) :
    P (replaceWorstWithElites cost E x z k) := by
  rcases replaceWorstWithElites_mem_or cost E x z k with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [hi]; exact hx i
  · rw [hj]; exact hz j

/-- Unconditional lower bound: `replaceWorstWithElites` never produces a habitat strictly cheaper
than both `popMinCost cost x` and `popMinCost cost z`. -/
theorem min_popMinCost_le_replaceWorstWithElites [NeZero N] (cost : H → ℝ) (E : ℕ)
    (x z : Fin N → H) :
    min (popMinCost cost x) (popMinCost cost z) ≤
      popMinCost cost (replaceWorstWithElites cost E x z) := by
  rw [le_popMinCost_iff]; intro k
  rcases replaceWorstWithElites_mem_or cost E x z k with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [hi]; exact (min_le_left _ _).trans (popMinCost_le cost x i)
  · rw [hj]; exact (min_le_right _ _).trans (popMinCost_le cost z j)

/-- Parent-elite retention bound: whenever `1 ≤ E`, `replaceWorstWithElites cost E x z` has
minimum cost at most `popMinCost cost x`, witnessed at slot `N - min E N`. -/
theorem popMinCost_replaceWorstWithElites_le_left [NeZero N] (cost : H → ℝ) {E : ℕ}
    (hE : 1 ≤ E) (x z : Fin N → H) :
    popMinCost cost (replaceWorstWithElites cost E x z) ≤ popMinCost cost x := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let k₀ : Fin N := ⟨N - min E N, by omega⟩
  have hk₀ : replaceWorstWithElites cost E x z k₀ = sortedPop cost x 0 := by
    rw [replaceWorstWithElites_apply_of_ge cost E x z (le_refl k₀.val)]
    congr 1; ext; dsimp [k₀]; omega
  calc
    popMinCost cost (replaceWorstWithElites cost E x z)
      ≤ cost (replaceWorstWithElites cost E x z k₀) := popMinCost_le _ _ k₀
    _ = cost (sortedPop cost x 0) := by rw [hk₀]
    _ = popMinCost cost x := cost_sortedPop_zero_eq_popMinCost cost x

/-- Offspring-best retention bound: whenever `E < N`, `replaceWorstWithElites cost E x z` has
minimum cost at most `popMinCost cost z`, witnessed at slot `0`. -/
theorem popMinCost_replaceWorstWithElites_le_right [NeZero N] (cost : H → ℝ) {E : ℕ}
    (hEN : E < N) (x z : Fin N → H) :
    popMinCost cost (replaceWorstWithElites cost E x z) ≤ popMinCost cost z := by
  have hk₀ : (0 : Fin N).val < N - min E N := by change 0 < N - min E N; omega
  calc
    popMinCost cost (replaceWorstWithElites cost E x z)
      ≤ cost (replaceWorstWithElites cost E x z 0) := popMinCost_le _ _ 0
    _ = cost (sortedPop cost z 0) := by rw [replaceWorstWithElites_apply_of_lt cost E x z hk₀]
    _ = popMinCost cost z := cost_sortedPop_zero_eq_popMinCost cost z

/-- Sharp elitism identity: when `1 ≤ E` and `E < N`, elitist replacement achieves the exact
minimum of the parent and candidate minimum costs. -/
theorem popMinCost_replaceWorstWithElites_eq_min [NeZero N] (cost : H → ℝ) {E : ℕ}
    (hE₁ : 1 ≤ E) (hE₂ : E < N) (x z : Fin N → H) :
    popMinCost cost (replaceWorstWithElites cost E x z) =
      min (popMinCost cost x) (popMinCost cost z) :=
  le_antisymm
    (le_min (popMinCost_replaceWorstWithElites_le_left cost hE₁ x z)
      (popMinCost_replaceWorstWithElites_le_right cost hE₂ x z))
    (min_popMinCost_le_replaceWorstWithElites cost E x z)

/-- Sharpness of `1 ≤ E`: without elitism (`E = 0`), replacing `x` by `z` can strictly degrade
`popMinCost`. -/
theorem exists_popMinCost_lt_replaceWorstWithElites_zero :
    ∃ x z : Fin 2 → ℝ,
      popMinCost id x < popMinCost id (replaceWorstWithElites id 0 x z) := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  let z : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  refine ⟨x, z, ?_⟩
  have hx : popMinCost id x = 0 :=
    le_antisymm (by simpa [x] using popMinCost_le id x 0)
      (le_popMinCost_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x])
  have hz : popMinCost id z = 1 :=
    le_antisymm (by simpa [z] using popMinCost_le id z 0)
      (le_popMinCost_iff.mpr fun i ↦ by fin_cases i <;> norm_num [z])
  rw [replaceWorstWithElites_zero, popMinCost_sortedPop, hx, hz]; norm_num

/-- Sharpness of `E < N`: when `E = N = 2`, elitist replacement overwrites every candidate slot
and discards a strictly better offspring population `z`. -/
theorem exists_popMinCost_lt_replaceWorstWithElites_self :
    ∃ x z : Fin 2 → ℝ,
      popMinCost id z < popMinCost id (replaceWorstWithElites id 2 x z) := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  let z : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  refine ⟨x, z, ?_⟩
  have hx : popMinCost id x = 1 :=
    le_antisymm (by simpa [x] using popMinCost_le id x 0)
      (le_popMinCost_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x])
  have hz : popMinCost id z = 0 :=
    le_antisymm (by simpa [z] using popMinCost_le id z 0)
      (le_popMinCost_iff.mpr fun i ↦ by fin_cases i <;> norm_num [z])
  rw [replaceWorstWithElites_of_ge id le_rfl, popMinCost_sortedPop, hx, hz]; norm_num

end SortingAndElitism

/-! ### Feature-space migration and generational elitist BBO trajectories -/

section FeatureMigration
variable {N : ℕ} {S α : Type*}

/-- Coordinatewise Suitability Index Variable (SIV) migration into destination habitat `dst : S → α`
from population `x : Fin N → S → α` under immigration decision `immigrate : S → Bool` and donor
index map `srcIdx : S → Fin N`. -/
@[expose] def migrateHabitat (immigrate : S → Bool) (srcIdx : S → Fin N) (x : Fin N → S → α)
    (dst : S → α) (s : S) : α :=
  if immigrate s then x (srcIdx s) s else dst s

/-- Definitional equality for `PaperLib.Optimization.Biogeography.migrateHabitat`. -/
lemma migrateHabitat_def (immigrate : S → Bool) (srcIdx : S → Fin N) (x : Fin N → S → α)
    (dst : S → α) :
    migrateHabitat immigrate srcIdx x dst =
      fun s ↦ if immigrate s then x (srcIdx s) s else dst s := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.Biogeography.migrateHabitat`. -/
@[simp, grind =] lemma migrateHabitat_apply (immigrate : S → Bool) (srcIdx : S → Fin N)
    (x : Fin N → S → α) (dst : S → α) (s : S) :
    migrateHabitat immigrate srcIdx x dst s =
      if immigrate s then x (srcIdx s) s else dst s := rfl

/-- With zero immigration (`fun _ ↦ false`), `migrateHabitat` leaves `dst` unchanged. -/
@[simp] theorem migrateHabitat_false (srcIdx : S → Fin N) (x : Fin N → S → α) (dst : S → α) :
    migrateHabitat (fun _ ↦ false) srcIdx x dst = dst := by ext s; simp

/-- With full immigration (`fun _ ↦ true`), `migrateHabitat` assembles `s ↦ x (srcIdx s) s`. -/
@[simp] theorem migrateHabitat_true (srcIdx : S → Fin N) (x : Fin N → S → α) (dst : S → α) :
    migrateHabitat (fun _ ↦ true) srcIdx x dst = fun s ↦ x (srcIdx s) s := by ext s; simp

/-- Every post-migration SIV value at feature `s` comes either from `dst s` or from `x i s` for
some donor island `i : Fin N`. -/
theorem migrateHabitat_mem_feature_set (immigrate : S → Bool) (srcIdx : S → Fin N)
    (x : Fin N → S → α) (dst : S → α) (s : S) :
    migrateHabitat immigrate srcIdx x dst s = dst s ∨
      ∃ i : Fin N, migrateHabitat immigrate srcIdx x dst s = x i s := by
  cases h : immigrate s
  · left; simp [h]
  · right; exact ⟨srcIdx s, by simp [h]⟩

/-- Migration preserves any coordinatewise feasible family `P : S → α → Prop`. -/
theorem migrateHabitat_preserves_coord {P : S → α → Prop} (immigrate : S → Bool)
    (srcIdx : S → Fin N) {x : Fin N → S → α} {dst : S → α}
    (hx : ∀ i s, P s (x i s)) (hdst : ∀ s, P s (dst s)) (s : S) :
    P s (migrateHabitat immigrate srcIdx x dst s) := by
  rcases migrateHabitat_mem_feature_set immigrate srcIdx x dst s with h | ⟨i, hi⟩
  · rw [h]; exact hdst s
  · rw [hi]; exact hx i s

/-- A homogeneous consensus population `fun _ ↦ h` is a fixed point of `migrateHabitat` at
`dst = h` for all immigration and donor schedules. -/
@[simp] theorem migrateHabitat_const (immigrate : S → Bool) (srcIdx : S → Fin N) (h : S → α) :
    migrateHabitat immigrate srcIdx (fun _ ↦ h) h = h := by ext s; simp

/-- Product-habitat generational evolution operator applying `migrateHabitat` to each island
`k : Fin N` followed by a per-slot mutation map `mutate k : (S → α) → (S → α)`. -/
@[expose] def productBboEvolve (immigrate : Fin N → S → Bool) (srcIdx : Fin N → S → Fin N)
    (mutate : Fin N → (S → α) → (S → α)) (x : Fin N → S → α) (k : Fin N) : S → α :=
  mutate k (migrateHabitat (immigrate k) (srcIdx k) x (x k))

/-- Definitional equality for `PaperLib.Optimization.Biogeography.productBboEvolve`. -/
lemma productBboEvolve_def (immigrate : Fin N → S → Bool) (srcIdx : Fin N → S → Fin N)
    (mutate : Fin N → (S → α) → (S → α)) (x : Fin N → S → α) :
    productBboEvolve immigrate srcIdx mutate x =
      fun k ↦ mutate k (migrateHabitat (immigrate k) (srcIdx k) x (x k)) := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.Biogeography.productBboEvolve`. -/
@[simp, grind =] lemma productBboEvolve_apply (immigrate : Fin N → S → Bool)
    (srcIdx : Fin N → S → Fin N) (mutate : Fin N → (S → α) → (S → α))
    (x : Fin N → S → α) (k : Fin N) :
    productBboEvolve immigrate srcIdx mutate x k =
      mutate k (migrateHabitat (immigrate k) (srcIdx k) x (x k)) := rfl

/-- Under zero immigration and identity mutation, `productBboEvolve` is the identity on
populations. -/
@[simp] theorem productBboEvolve_id_false (srcIdx : Fin N → S → Fin N) (x : Fin N → S → α) :
    productBboEvolve (fun _ _ ↦ false) srcIdx (fun _ ↦ id) x = x := by ext k s; simp

/-- If `mutate k` fixes `h` for every slot `k`, then `productBboEvolve` fixes `fun _ ↦ h`. -/
theorem productBboEvolve_const_of_mutate_fix (immigrate : Fin N → S → Bool)
    (srcIdx : Fin N → S → Fin N) {mutate : Fin N → (S → α) → (S → α)} {h : S → α}
    (hmut : ∀ k, mutate k h = h) :
    productBboEvolve immigrate srcIdx mutate (fun _ ↦ h) = fun _ ↦ h := by ext k s; simp [hmut k]

/-- If every `mutate k` preserves `∀ s, P s (h s)`, then `productBboEvolve` preserves
`∀ i s, P s (x i s)`. -/
theorem productBboEvolve_preserves_coord {P : S → α → Prop} (immigrate : Fin N → S → Bool)
    (srcIdx : Fin N → S → Fin N) {mutate : Fin N → (S → α) → (S → α)}
    (hmut : ∀ k h, (∀ s, P s (h s)) → ∀ s, P s (mutate k h s))
    {x : Fin N → S → α} (hx : ∀ i s, P s (x i s)) (k : Fin N) (s : S) :
    P s (productBboEvolve immigrate srcIdx mutate x k s) :=
  hmut k _ (migrateHabitat_preserves_coord (immigrate k) (srcIdx k) hx (hx k)) s

end FeatureMigration

section GenerationalDynamics
variable {H : Type*} {N : ℕ}

/-- Single generational transition of elitist BBO: evolves `x` via `evolve` and applies
`replaceWorstWithElites cost E x (evolve x)`. -/
@[expose] noncomputable def bboGenStep (cost : H → ℝ) (E : ℕ)
    (evolve : (Fin N → H) → (Fin N → H)) (x : Fin N → H) : Fin N → H :=
  replaceWorstWithElites cost E x (evolve x)

/-- Definitional equality for `PaperLib.Optimization.Biogeography.bboGenStep`. -/
lemma bboGenStep_def (cost : H → ℝ) (E : ℕ) (evolve : (Fin N → H) → (Fin N → H))
    (x : Fin N → H) :
    bboGenStep cost E evolve x = replaceWorstWithElites cost E x (evolve x) := rfl

/-- Slotwise evaluation of `PaperLib.Optimization.Biogeography.bboGenStep`. -/
lemma bboGenStep_apply (cost : H → ℝ) (E : ℕ) (evolve : (Fin N → H) → (Fin N → H))
    (x : Fin N → H) (k : Fin N) :
    bboGenStep cost E evolve x k = replaceWorstWithElites cost E x (evolve x) k := rfl

/-- Multi-generation elitist BBO trajectory starting at `x₀` under a generation-indexed evolution
schedule `evolve : ℕ → (Fin N → H) → (Fin N → H)`. -/
@[expose] noncomputable def bboTrajectory (cost : H → ℝ) (E : ℕ)
    (evolve : ℕ → (Fin N → H) → (Fin N → H)) (x₀ : Fin N → H) : ℕ → Fin N → H
  | 0 => x₀
  | t + 1 => bboGenStep cost E (evolve t) (bboTrajectory cost E evolve x₀ t)

/-- Generation `0` of `bboTrajectory` equals the initial population `x₀`. -/
@[simp, grind =] theorem bboTrajectory_zero (cost : H → ℝ) (E : ℕ)
    (evolve : ℕ → (Fin N → H) → (Fin N → H)) (x₀ : Fin N → H) :
    bboTrajectory cost E evolve x₀ 0 = x₀ := rfl

/-- Generation `t + 1` of `bboTrajectory` applies `bboGenStep cost E (evolve t)` to generation
`t`. -/
@[simp, grind =] theorem bboTrajectory_succ (cost : H → ℝ) (E : ℕ)
    (evolve : ℕ → (Fin N → H) → (Fin N → H)) (x₀ : Fin N → H) (t : ℕ) :
    bboTrajectory cost E evolve x₀ (t + 1) =
      bboGenStep cost E (evolve t) (bboTrajectory cost E evolve x₀ t) := rfl

/-- With at least one elite (`1 ≤ E`), a generational BBO step never worsens `popMinCost`. -/
theorem popMinCost_bboGenStep_le [NeZero N] (cost : H → ℝ) {E : ℕ} (hE : 1 ≤ E)
    (evolve : (Fin N → H) → (Fin N → H)) (x : Fin N → H) :
    popMinCost cost (bboGenStep cost E evolve x) ≤ popMinCost cost x :=
  popMinCost_replaceWorstWithElites_le_left cost hE x (evolve x)

/-- When `E < N`, a generational BBO step achieves minimum cost at most that of `evolve x`. -/
theorem popMinCost_bboGenStep_le_evolve [NeZero N] (cost : H → ℝ) {E : ℕ} (hEN : E < N)
    (evolve : (Fin N → H) → (Fin N → H)) (x : Fin N → H) :
    popMinCost cost (bboGenStep cost E evolve x) ≤ popMinCost cost (evolve x) :=
  popMinCost_replaceWorstWithElites_le_right cost hEN x (evolve x)

/-- When `1 ≤ E` and `E < N`, `popMinCost` after `bboGenStep` equals the exact minimum of the
incumbent and evolved minimum costs. -/
theorem popMinCost_bboGenStep_eq_min [NeZero N] (cost : H → ℝ) {E : ℕ}
    (hE₁ : 1 ≤ E) (hE₂ : E < N) (evolve : (Fin N → H) → (Fin N → H)) (x : Fin N → H) :
    popMinCost cost (bboGenStep cost E evolve x) =
      min (popMinCost cost x) (popMinCost cost (evolve x)) :=
  popMinCost_replaceWorstWithElites_eq_min cost hE₁ hE₂ x (evolve x)

/-- Under elitism `1 ≤ E`, the population minimum cost along any `bboTrajectory` is antitone in
the generation index `t : ℕ`. -/
theorem antitone_popMinCost_bboTrajectory [NeZero N] (cost : H → ℝ) {E : ℕ} (hE : 1 ≤ E)
    (evolve : ℕ → (Fin N → H) → (Fin N → H)) (x₀ : Fin N → H) :
    Antitone (fun t ↦ popMinCost cost (bboTrajectory cost E evolve x₀ t)) :=
  antitone_nat_of_succ_le fun t ↦
    popMinCost_bboGenStep_le cost hE (evolve t) (bboTrajectory cost E evolve x₀ t)

/-- Under elitism `1 ≤ E`, `popMinCost` at any generation `t` is bounded above by the initial
minimum cost `popMinCost cost x₀`. -/
theorem popMinCost_bboTrajectory_le_init [NeZero N] (cost : H → ℝ) {E : ℕ} (hE : 1 ≤ E)
    (evolve : ℕ → (Fin N → H) → (Fin N → H)) (x₀ : Fin N → H) (t : ℕ) :
    popMinCost cost (bboTrajectory cost E evolve x₀ t) ≤ popMinCost cost x₀ :=
  antitone_popMinCost_bboTrajectory cost hE evolve x₀ (Nat.zero_le t)

/-- Under elitism `1 ≤ E`, the cost of `bestHabitat` along `bboTrajectory` is antitone in `t`. -/
theorem antitone_cost_bestHabitat_bboTrajectory [NeZero N] (cost : H → ℝ) {E : ℕ} (hE : 1 ≤ E)
    (evolve : ℕ → (Fin N → H) → (Fin N → H)) (x₀ : Fin N → H) :
    Antitone (fun t ↦ cost (bestHabitat cost (bboTrajectory cost E evolve x₀ t))) := by
  intro t₁ t₂ ht
  simpa [cost_bestHabitat_eq_popMinCost] using
    antitone_popMinCost_bboTrajectory cost hE evolve x₀ ht

/-- `bboGenStep` preserves any habitat predicate `P` preserved by `evolve`. -/
theorem bboGenStep_preserves {P : H → Prop} (cost : H → ℝ) (E : ℕ)
    {evolve : (Fin N → H) → (Fin N → H)}
    (hevolve : ∀ x, (∀ i, P (x i)) → ∀ i, P (evolve x i))
    {x : Fin N → H} (hx : ∀ i, P (x i)) (k : Fin N) :
    P (bboGenStep cost E evolve x k) :=
  replaceWorstWithElites_preserves cost E hx (hevolve x hx) k

/-- `bboTrajectory` preserves any habitat invariant `P` preserved by `evolve t` at every
generation `t : ℕ`. -/
theorem bboTrajectory_preserves {P : H → Prop} (cost : H → ℝ) (E : ℕ)
    {evolve : ℕ → (Fin N → H) → (Fin N → H)}
    (hevolve : ∀ t x, (∀ i, P (x i)) → ∀ i, P (evolve t x i))
    {x₀ : Fin N → H} (hx₀ : ∀ i, P (x₀ i)) (t : ℕ) (k : Fin N) :
    P (bboTrajectory cost E evolve x₀ t k) := by
  induction t generalizing k with
  | zero => exact hx₀ k
  | succ t ih => exact bboGenStep_preserves cost E (hevolve t) ih k

/-- Product-space BBO trajectories preserve coordinatewise box/domain constraints `P : S → α → Prop`
whenever initial habitats satisfy `P` and each generation's mutation maps preserve `P`. -/
theorem bboTrajectory_productBboEvolve_preserves_coord {S α : Type*} {P : S → α → Prop}
    (cost : (S → α) → ℝ) (E : ℕ)
    (immigrate : ℕ → Fin N → S → Bool) (srcIdx : ℕ → Fin N → S → Fin N)
    {mutate : ℕ → Fin N → (S → α) → (S → α)}
    (hmut : ∀ t k h, (∀ s, P s (h s)) → ∀ s, P s (mutate t k h s))
    {x₀ : Fin N → S → α} (hx₀ : ∀ i s, P s (x₀ i s)) (t : ℕ) (k : Fin N) (s : S) :
    P s (bboTrajectory cost E
      (fun n ↦ productBboEvolve (immigrate n) (srcIdx n) (mutate n)) x₀ t k s) :=
  bboTrajectory_preserves (P := fun h ↦ ∀ s, P s (h s))
    (evolve := fun n ↦ productBboEvolve (immigrate n) (srcIdx n) (mutate n)) cost E
    (fun n x hx i ↦
      productBboEvolve_preserves_coord (immigrate n) (srcIdx n) (hmut n) (x := x) hx i)
    hx₀ t k s

/-- If `evolve` fixes the homogeneous consensus population `fun _ ↦ h`, then `bboGenStep` fixes
`fun _ ↦ h` as well. -/
theorem bboGenStep_const_of_evolve_const (cost : H → ℝ) (E : ℕ)
    {evolve : (Fin N → H) → (Fin N → H)} {h : H}
    (hevolve : evolve (fun _ ↦ h) = fun _ ↦ h) :
    bboGenStep cost E evolve (fun _ ↦ h) = fun _ ↦ h := by
  ext k; rw [bboGenStep_apply, hevolve]
  by_cases hk : k.val < N - min E N
  · rw [replaceWorstWithElites_apply_of_lt cost E _ _ hk, sortedPop_const]
  · rw [replaceWorstWithElites_apply_of_ge cost E _ _ (not_lt.mp hk), sortedPop_const]

/-- If `evolve t` fixes `fun _ ↦ h` at every generation `t`, then the entire `bboTrajectory`
starting from `fun _ ↦ h` remains fixed at `fun _ ↦ h`. -/
theorem bboTrajectory_const_of_evolve_const (cost : H → ℝ) (E : ℕ)
    {evolve : ℕ → (Fin N → H) → (Fin N → H)} {h : H}
    (hevolve : ∀ t, evolve t (fun _ ↦ h) = fun _ ↦ h) (t : ℕ) :
    bboTrajectory cost E evolve (fun _ ↦ h) t = fun _ ↦ h := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, bboGenStep_const_of_evolve_const cost E (hevolve t)]

/-- Product-space BBO without active mutation at `h` leaves the consensus population `fun _ ↦ h`
stationary across all generations `t : ℕ`. -/
theorem bboTrajectory_productBboEvolve_const {S α : Type*} (cost : (S → α) → ℝ) (E : ℕ)
    (immigrate : ℕ → Fin N → S → Bool) (srcIdx : ℕ → Fin N → S → Fin N)
    {mutate : ℕ → Fin N → (S → α) → (S → α)} {h : S → α}
    (hmut : ∀ t k, mutate t k h = h) (t : ℕ) :
    bboTrajectory cost E
      (fun n ↦ productBboEvolve (immigrate n) (srcIdx n) (mutate n)) (fun _ ↦ h) t = fun _ ↦ h :=
  bboTrajectory_const_of_evolve_const cost E
    (fun n ↦ productBboEvolve_const_of_mutate_fix (immigrate n) (srcIdx n) (hmut n)) t

end GenerationalDynamics

/-! ### Concrete two-generation strict-descent witness on three islands -/

section StrictDescentWitness

/-- Quadratic two-feature cost functional `h ↦ (h 0) ^ 2 + (h 1) ^ 2` on `Fin 2 → ℝ`. -/
noncomputable def traceCost (h : Fin 2 → ℝ) : ℝ := (h 0) ^ 2 + (h 1) ^ 2

/-- Initial three-island population on `Fin 2 → ℝ`: island `0 = (1, 2)` (cost `5`),
island `1 = (3, 0)` (cost `9`), and island `2 = (2, 3)` (cost `13`). -/
noncomputable def traceInitPop : Fin 3 → Fin 2 → ℝ
  | 0 => fun s ↦ if s = 0 then 1 else 2
  | 1 => fun s ↦ if s = 0 then 3 else 0
  | 2 => fun s ↦ if s = 0 then 2 else 3

/-- Generation-indexed immigration schedule for the three-island strict-descent trace. -/
def traceImmigrate : ℕ → Fin 3 → Fin 2 → Bool
  | 0, 0, s => s == 1
  | 0, 1, _ => true
  | 0, 2, _ => false
  | _, 2, s => s == 1
  | _, _, _ => false

/-- Generation-indexed emigrating donor schedule for the three-island strict-descent trace. -/
def traceSrcIdx : ℕ → Fin 3 → Fin 2 → Fin 3
  | 0, 0, _ => 1
  | 0, 1, s => if s = 0 then 0 else 2
  | _, _, _ => 0

/-- Generation-indexed mutation operator: pure migration (`id`) at generation `0`, and halving of
coordinate `0` on island `2` from generation `1` onward. -/
noncomputable def traceMutate : ℕ → Fin 3 → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | 0, _, h => h
  | _ + 1, 2, h => fun s ↦ if s = 0 then h 0 / 2 else h 1
  | _ + 1, _, h => h

/-- Generation-indexed product-space BBO evolution operator for the three-island trace. -/
noncomputable def traceEvolve (t : ℕ) : (Fin 3 → Fin 2 → ℝ) → (Fin 3 → Fin 2 → ℝ) :=
  productBboEvolve (traceImmigrate t) (traceSrcIdx t) (traceMutate t)

/-- Elitist (`E = 1`) three-island BBO trajectory starting from `traceInitPop`. -/
noncomputable def traceTrajectory (t : ℕ) : Fin 3 → Fin 2 → ℝ :=
  bboTrajectory traceCost 1 traceEvolve traceInitPop t

/-- Population minimum cost sequence `t ↦ popMinCost traceCost (traceTrajectory t)`. -/
noncomputable def tracePopMinCost (t : ℕ) : ℝ :=
  popMinCost traceCost (traceTrajectory t)

private noncomputable def tracePopStep1 : Fin 3 → Fin 2 → ℝ
  | 0 => fun s ↦ if s = 0 then 1 else 0
  | 1 => fun s ↦ if s = 0 then 1 else 3
  | 2 => fun s ↦ if s = 0 then 1 else 2

private lemma monotone_fin3_of_le {f : Fin 3 → ℝ} (h01 : f 0 ≤ f 1) (h12 : f 1 ≤ f 2) :
    Monotone f := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  linarith

private lemma trace_step1_eq : traceTrajectory 1 = tracePopStep1 := by
  have hinit_mono : Monotone (fun k : Fin 3 ↦ traceCost (traceInitPop k)) :=
    monotone_fin3_of_le (by norm_num [traceCost, traceInitPop])
      (by norm_num [traceCost, traceInitPop])
  let z₀ : Fin 3 → Fin 2 → ℝ := traceEvolve 0 traceInitPop
  have hz₀_0 : z₀ 0 = fun s ↦ if s = 0 then 1 else 0 := by
    ext s; fin_cases s <;> simp [z₀, traceEvolve, traceImmigrate, traceSrcIdx, traceMutate,
      traceInitPop]
  have hz₀_1 : z₀ 1 = fun s ↦ if s = 0 then 1 else 3 := by
    ext s; fin_cases s <;> simp [z₀, traceEvolve, traceImmigrate, traceSrcIdx, traceMutate,
      traceInitPop]
  have hz₀_2 : z₀ 2 = fun s ↦ if s = 0 then 2 else 3 := by
    ext s; fin_cases s <;> simp [z₀, traceEvolve, traceImmigrate, traceMutate, traceInitPop]
  have hz₀_mono : Monotone (fun k : Fin 3 ↦ traceCost (z₀ k)) :=
    monotone_fin3_of_le (by rw [hz₀_0, hz₀_1]; norm_num [traceCost])
      (by rw [hz₀_1, hz₀_2]; norm_num [traceCost])
  have hsort_init : sortedPop traceCost traceInitPop = traceInitPop :=
    sortedPop_eq_self_of_monotone hinit_mono
  have hsort_z₀ : sortedPop traceCost z₀ = z₀ := sortedPop_eq_self_of_monotone hz₀_mono
  ext k s
  change replaceWorstWithElites traceCost 1 traceInitPop z₀ k s = tracePopStep1 k s
  fin_cases k <;> dsimp
  · rw [replaceWorstWithElites_apply_of_lt traceCost 1 traceInitPop z₀ (by decide),
      hsort_z₀, hz₀_0]; rfl
  · rw [replaceWorstWithElites_apply_of_lt traceCost 1 traceInitPop z₀ (by decide),
      hsort_z₀, hz₀_1]; rfl
  · rw [replaceWorstWithElites_apply_of_ge traceCost 1 traceInitPop z₀ (by decide)]
    have hidx : (⟨(2 : Fin 3).val - (3 - min 1 3), by omega⟩ : Fin 3) = 0 := by decide
    rw [hidx, hsort_init]; rfl

/-- At generation `1`, all three islands have first coordinate `1`, so any candidate produced by
pure feature migration alone without mutation has cost at least `1`. -/
theorem one_le_traceCost_migrateHabitat_step1 (imm : Fin 2 → Bool) (src : Fin 2 → Fin 3)
    (k : Fin 3) :
    1 ≤ traceCost (migrateHabitat imm src (traceTrajectory 1) (traceTrajectory 1 k)) := by
  rw [trace_step1_eq]
  have h0 : migrateHabitat imm src tracePopStep1 (tracePopStep1 k) 0 = 1 := by
    rcases migrateHabitat_mem_feature_set imm src tracePopStep1 (tracePopStep1 k) 0 with h | ⟨i, hi⟩
    · rw [h]; fin_cases k <;> rfl
    · rw [hi]; fin_cases i <;> rfl
  rw [traceCost, h0]
  linarith [sq_nonneg (migrateHabitat imm src tracePopStep1 (tracePopStep1 k) 1)]

/-- Generation-0 population minimum cost of the three-island witness equals `5`. -/
theorem tracePopMinCost_zero : tracePopMinCost 0 = 5 := by
  rw [tracePopMinCost, traceTrajectory, bboTrajectory_zero]
  refine le_antisymm ?_ (le_popMinCost_iff.mpr fun i ↦ ?_)
  · exact (popMinCost_le traceCost traceInitPop 0).trans_eq (by norm_num [traceCost, traceInitPop])
  · fin_cases i <;> norm_num [traceCost, traceInitPop]

/-- Generation-1 population minimum cost of the three-island witness equals `1`, attained strictly
via cross-island SIV migration with zero mutation. -/
theorem tracePopMinCost_one : tracePopMinCost 1 = 1 := by
  rw [tracePopMinCost, trace_step1_eq]
  refine le_antisymm ?_ (le_popMinCost_iff.mpr fun i ↦ ?_)
  · exact (popMinCost_le traceCost tracePopStep1 0).trans_eq
      (by norm_num [traceCost, tracePopStep1])
  · fin_cases i <;> norm_num [traceCost, tracePopStep1]

/-- Generation-2 population minimum cost of the three-island witness equals `1 / 4`, escaping the
generation-1 coordinate-0 consensus via SIV migration plus mutation. -/
theorem tracePopMinCost_two : tracePopMinCost 2 = 1 / 4 := by
  rw [tracePopMinCost, traceTrajectory, bboTrajectory_succ]
  change popMinCost traceCost (bboGenStep traceCost 1 (traceEvolve 1) (traceTrajectory 1)) = 1 / 4
  rw [popMinCost_bboGenStep_eq_min traceCost (le_refl 1) (by decide : 1 < 3),
    ← tracePopMinCost, tracePopMinCost_one, trace_step1_eq]
  have hz₁_0 : traceEvolve 1 tracePopStep1 0 = fun s ↦ if s = 0 then 1 else 0 := by
    ext s; fin_cases s <;> simp [traceEvolve, traceImmigrate, traceMutate, tracePopStep1]
  have hz₁_1 : traceEvolve 1 tracePopStep1 1 = fun s ↦ if s = 0 then 1 else 3 := by
    ext s; fin_cases s <;> simp [traceEvolve, traceImmigrate, traceMutate, tracePopStep1]
  have hz₁_2 : traceEvolve 1 tracePopStep1 2 = fun s ↦ if s = 0 then 1 / 2 else 0 := by
    ext s; fin_cases s <;> simp [traceEvolve, traceImmigrate, traceSrcIdx, traceMutate,
      tracePopStep1]
  have hmin_z₁ : popMinCost traceCost (traceEvolve 1 tracePopStep1) = 1 / 4 := by
    refine le_antisymm ?_ (le_popMinCost_iff.mpr fun i ↦ ?_)
    · exact (popMinCost_le traceCost (traceEvolve 1 tracePopStep1) 2).trans_eq
        (by rw [hz₁_2]; norm_num [traceCost])
    · fin_cases i <;> dsimp
      · rw [hz₁_0]; norm_num [traceCost]
      · rw [hz₁_1]; norm_num [traceCost]
      · rw [hz₁_2]; norm_num [traceCost]
  rw [hmin_z₁]; norm_num

/-- Two-generation strict descent on `N = 3` islands over `Fin 2 → ℝ`:
`tracePopMinCost 2 < tracePopMinCost 1` and `tracePopMinCost 1 < tracePopMinCost 0`. -/
theorem tracePopMinCost_strict_descent :
    tracePopMinCost 2 < tracePopMinCost 1 ∧ tracePopMinCost 1 < tracePopMinCost 0 := by
  rw [tracePopMinCost_zero, tracePopMinCost_one, tracePopMinCost_two]
  constructor <;> norm_num

end StrictDescentWitness

end PaperLib.Optimization.Biogeography

end
