/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.Tendsto

import Mathlib.Tactic

/-!
# Finite-Sample and Asymptotic Replacement Breakdown Points

This module formalizes finite-sample and asymptotic replacement breakdown points (Huber 1984;
Lopuhaä and Rousseeuw 1991) for real-valued estimators `est : (ι → ℝ) → ℝ` under standard Lean
axioms:

1. **Coordinate replacement and breakdown counts**:
   `PaperLib.Statistics.Robust.replaceSubvec` replaces coordinates of a baseline vector
   `y₀ : ι → α` on an index subset `I : Finset ι` by arbitrary values `δ : ι → α`.
   `PaperLib.Statistics.Robust.IsBreakdownCount` characterizes corruption counts `k`
   (`1 ≤ k ≤ Fintype.card ι`) at which there exists a `k`-subset `I` whose replacement drives
   `|est (replaceSubvec y₀ I δ)|` unbounded above, and
   `PaperLib.Statistics.Robust.IsBreakdownCount.mono` establishes monotonicity in `k`.
2. **Finite-sample and asymptotic breakdown points**:
   `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint` defines the finite-sample breakdown
   point as `(Nat.find h : ℝ) / Fintype.card ι` when a breakdown count exists and `1` otherwise,
   lying in `[0, 1]`. `PaperLib.Statistics.Robust.HasAsympBreakdownPoint` and
   `PaperLib.Statistics.Robust.asympBreakdownPoint` capture the large-sample limit along
   `Filter.atTop` for sequences of estimators on `Fin N → ℝ`.
3. **Coordinate projections, difference-in-means, and constant estimators**:
   Any coordinate projection `fun y ↦ y i₀` breaks down at `k = 1` with finite-sample breakdown
   point `(Fintype.card ι : ℝ)⁻¹`. On the fixed-size binary set
   `PaperLib.Statistics.Robust.binarySumSet N m` with `1 ≤ m < N`, the difference-in-means
   estimator `fun y ↦ PaperLib.Statistics.Robust.diffInMeans y z` breaks down at `k = 1`,
   yielding finite-sample breakdown point `(N : ℝ)⁻¹` and asymptotic breakdown point `0`, in
   contrast to constant estimators whose finite-sample and asymptotic breakdown points equal `1`.

## Main declarations

- `PaperLib.Statistics.Robust.replaceSubvec`, `PaperLib.Statistics.Robust.replaceSubvec_apply`,
  `PaperLib.Statistics.Robust.replaceSubvec_of_mem`,
  `PaperLib.Statistics.Robust.replaceSubvec_of_notMem`.
- `PaperLib.Statistics.Robust.IsBreakdownCount`, `PaperLib.Statistics.Robust.isBreakdownCount_iff`,
  `PaperLib.Statistics.Robust.IsBreakdownCount.mono`.
- `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint`,
  `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint_eq_of_natFind`,
  `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint_eq_div_of_min`,
  `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint_eq_one_of_not_exists`,
  `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint_nonneg`,
  `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint_le_one`,
  `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint_le_of_isBreakdownCount`,
  `PaperLib.Statistics.Robust.isBreakdownCount_eval_one`,
  `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint_eval_eq_inv`.
- `PaperLib.Statistics.Robust.HasAsympBreakdownPoint`,
  `PaperLib.Statistics.Robust.hasAsympBreakdownPoint_iff`,
  `PaperLib.Statistics.Robust.asympBreakdownPoint`,
  `PaperLib.Statistics.Robust.asympBreakdownPoint_def`,
  `PaperLib.Statistics.Robust.asympBreakdownPoint_eq_of_has`.
- `PaperLib.Statistics.Robust.binarySumSet`, `PaperLib.Statistics.Robust.mem_binarySumSet_iff`,
  `PaperLib.Statistics.Robust.binarySumSet_nonempty`, `PaperLib.Statistics.Robust.diffInMeans`,
  `PaperLib.Statistics.Robust.diffInMeans_apply`,
  `PaperLib.Statistics.Robust.isBreakdownCount_diffInMeans_one`,
  `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint_diffInMeans_eq_inv`,
  `PaperLib.Statistics.Robust.hasAsympBreakdownPoint_diffInMeans_zero`,
  `PaperLib.Statistics.Robust.asympBreakdownPoint_diffInMeans_zero`,
  `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint_const_eq_one`,
  `PaperLib.Statistics.Robust.hasAsympBreakdownPoint_const`,
  `PaperLib.Statistics.Robust.asympBreakdownPoint_const`.
-/

public section

noncomputable section

namespace PaperLib.Statistics.Robust

/-! ### 1. Finite-Sample Replacement Breakdown Point -/

section FiniteSampleBreakdown

/-- Replace the coordinates of `y₀ : ι → α` indexed by `I : Finset ι` with the corresponding
entries of `δ : ι → α`. -/
def replaceSubvec {ι α : Type*} [DecidableEq ι] (y₀ : ι → α) (I : Finset ι) (δ : ι → α)
    (j : ι) : α :=
  if j ∈ I then δ j else y₀ j

/-- Pointwise evaluation of `PaperLib.Statistics.Robust.replaceSubvec`. -/
@[simp, grind =]
theorem replaceSubvec_apply {ι α : Type*} [DecidableEq ι] (y₀ : ι → α) (I : Finset ι)
    (δ : ι → α) (j : ι) :
    replaceSubvec y₀ I δ j = if j ∈ I then δ j else y₀ j := by
  rfl

/-- Replaced coordinates take values from `δ`. -/
theorem replaceSubvec_of_mem {ι α : Type*} [DecidableEq ι] {y₀ : ι → α} {I : Finset ι}
    {δ : ι → α} {j : ι} (hj : j ∈ I) :
    replaceSubvec y₀ I δ j = δ j := by
  rw [replaceSubvec_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hj h

/-- Unreplaced coordinates retain their baseline values from `y₀`. -/
theorem replaceSubvec_of_notMem {ι α : Type*} [DecidableEq ι] {y₀ : ι → α} {I : Finset ι}
    {δ : ι → α} {j : ι} (hj : j ∉ I) :
    replaceSubvec y₀ I δ j = y₀ j := by
  rw [replaceSubvec_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- An estimator `est : (ι → ℝ) → ℝ` breaks down at corruption count `k` at baseline `y₀` if
`1 ≤ k ≤ Fintype.card ι` and there exists a `k`-element subset `I` of coordinates such that
varying `δ : ι → ℝ` makes `|est (replaceSubvec y₀ I δ)|` unbounded above. -/
def IsBreakdownCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (est : (ι → ℝ) → ℝ) (y₀ : ι → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ Fintype.card ι ∧
    ∃ I : Finset ι, I.card = k ∧
      ¬ BddAbove (Set.range fun δ : ι → ℝ ↦ |est (replaceSubvec y₀ I δ)|)

/-- Characterization of `PaperLib.Statistics.Robust.IsBreakdownCount`. -/
theorem isBreakdownCount_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {est : (ι → ℝ) → ℝ} {y₀ : ι → ℝ} {k : ℕ} :
    IsBreakdownCount est y₀ k ↔
      (1 ≤ k ∧ k ≤ Fintype.card ι ∧
        ∃ I : Finset ι, I.card = k ∧
          ¬ BddAbove (Set.range fun δ : ι → ℝ ↦ |est (replaceSubvec y₀ I δ)|)) := by
  exact Iff.rfl

private lemma replaceSubvec_replaceSubvec_of_subset {ι α : Type*} [DecidableEq ι] (y₀ : ι → α)
    {I I' : Finset ι} (hII' : I ⊆ I') (δ : ι → α) :
    replaceSubvec y₀ I' (replaceSubvec y₀ I δ) = replaceSubvec y₀ I δ := by
  ext j
  by_cases hj : j ∈ I
  · rw [replaceSubvec_of_mem (hII' hj), replaceSubvec_of_mem hj]
  · by_cases hj' : j ∈ I'
    · rw [replaceSubvec_of_mem hj', replaceSubvec_of_notMem hj]
    · rw [replaceSubvec_of_notMem hj', replaceSubvec_of_notMem hj]

/-- Monotonicity of breakdown counts: if corrupting `k` units can cause breakdown, then corrupting
`k'` units with `k ≤ k' ≤ Fintype.card ι` also causes breakdown. -/
theorem IsBreakdownCount.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {est : (ι → ℝ) → ℝ} {y₀ : ι → ℝ} {k k' : ℕ}
    (hk : IsBreakdownCount est y₀ k) (hkk' : k ≤ k') (hk'N : k' ≤ Fintype.card ι) :
    IsBreakdownCount est y₀ k' := by
  rw [isBreakdownCount_iff] at hk ⊢
  obtain ⟨hk1, -, I, hI, hI_unbdd⟩ := hk
  obtain ⟨I', hII', hI'⟩ := Finset.exists_superset_card_eq (hI ▸ hkk') hk'N
  refine ⟨hk1.trans hkk', hk'N, I', hI', fun hbdd ↦ hI_unbdd ?_⟩
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨δ, rfl⟩
  dsimp only
  rw [← replaceSubvec_replaceSubvec_of_subset y₀ hII' δ]
  exact hM ⟨replaceSubvec y₀ I δ, rfl⟩

/-- The finite-sample replacement breakdown point of `est : (ι → ℝ) → ℝ` at baseline `y₀`,
defined as the minimum breakdown fraction `k / Fintype.card ι` when a breakdown count exists and
`1` otherwise. -/
def finiteSampleBreakdownPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (est : (ι → ℝ) → ℝ) (y₀ : ι → ℝ) : ℝ := by
  classical exact if h : ∃ k, IsBreakdownCount est y₀ k then
    (Nat.find h : ℝ) / (Fintype.card ι : ℝ)
  else 1

/-- Evaluation of `PaperLib.Statistics.Robust.finiteSampleBreakdownPoint` via `Nat.find` when a
breakdown count exists. -/
theorem finiteSampleBreakdownPoint_eq_of_natFind {ι : Type*} [Fintype ι] [DecidableEq ι]
    (est : (ι → ℝ) → ℝ) (y₀ : ι → ℝ) (h : ∃ k, IsBreakdownCount est y₀ k) :
    finiteSampleBreakdownPoint est y₀ = by
      classical exact (Nat.find h : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  rw [finiteSampleBreakdownPoint]
  split_ifs
  rfl

/-- If `k` is the smallest breakdown count for `(est, y₀)`, then the finite-sample breakdown point
equals `k / Fintype.card ι`. -/
theorem finiteSampleBreakdownPoint_eq_div_of_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    (est : (ι → ℝ) → ℝ) (y₀ : ι → ℝ) {k : ℕ} (hk : IsBreakdownCount est y₀ k)
    (hmin : ∀ m, IsBreakdownCount est y₀ m → k ≤ m) :
    finiteSampleBreakdownPoint est y₀ = (k : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  have h : ∃ m, IsBreakdownCount est y₀ m := ⟨k, hk⟩
  rw [finiteSampleBreakdownPoint_eq_of_natFind est y₀ h]
  have hfind : Nat.find h = k :=
    le_antisymm (Nat.find_min' h hk) (hmin _ (Nat.find_spec h))
  rw [hfind]

/-- If no corruption count causes breakdown, then
`PaperLib.Statistics.Robust.finiteSampleBreakdownPoint` equals `1`. -/
theorem finiteSampleBreakdownPoint_eq_one_of_not_exists {ι : Type*} [Fintype ι] [DecidableEq ι]
    (est : (ι → ℝ) → ℝ) (y₀ : ι → ℝ) (h : ¬ ∃ k, IsBreakdownCount est y₀ k) :
    finiteSampleBreakdownPoint est y₀ = 1 := by
  classical
  rw [finiteSampleBreakdownPoint]
  split_ifs
  rfl

/-- The finite-sample breakdown point is always nonnegative. -/
theorem finiteSampleBreakdownPoint_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (est : (ι → ℝ) → ℝ) (y₀ : ι → ℝ) :
    0 ≤ finiteSampleBreakdownPoint est y₀ := by
  classical
  by_cases h : ∃ k, IsBreakdownCount est y₀ k
  · rw [finiteSampleBreakdownPoint_eq_of_natFind est y₀ h]
    positivity
  · rw [finiteSampleBreakdownPoint_eq_one_of_not_exists est y₀ h]
    norm_num

/-- The finite-sample breakdown point is always at most `1`. -/
theorem finiteSampleBreakdownPoint_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (est : (ι → ℝ) → ℝ) (y₀ : ι → ℝ) :
    finiteSampleBreakdownPoint est y₀ ≤ 1 := by
  classical
  by_cases h : ∃ k, IsBreakdownCount est y₀ k
  · rw [finiteSampleBreakdownPoint_eq_of_natFind est y₀ h]
    have hspec : Nat.find h ≤ Fintype.card ι := (isBreakdownCount_iff.mp (Nat.find_spec h)).2.1
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hzero | hpos
    · simp [hzero]
    · exact div_le_one_of_le₀ (by exact_mod_cast hspec) (by positivity)
  · rw [finiteSampleBreakdownPoint_eq_one_of_not_exists est y₀ h]

/-- Any breakdown count `k` yields the upper bound `k / Fintype.card ι` on the finite-sample
breakdown point. -/
theorem finiteSampleBreakdownPoint_le_of_isBreakdownCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {est : (ι → ℝ) → ℝ} {y₀ : ι → ℝ} (hk : IsBreakdownCount est y₀ k) :
    finiteSampleBreakdownPoint est y₀ ≤ (k : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  have h : ∃ m, IsBreakdownCount est y₀ m := ⟨k, hk⟩
  rw [finiteSampleBreakdownPoint_eq_of_natFind est y₀ h]
  have hle : (Nat.find h : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.find_min' h hk
  exact div_le_div_of_nonneg_right hle (by positivity)

/-- Any coordinate projection `fun y : ι → ℝ ↦ y i₀` breaks down at corruption count `k = 1`. -/
theorem isBreakdownCount_eval_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (y₀ : ι → ℝ) :
    IsBreakdownCount (fun y ↦ y i₀) y₀ 1 := by
  rw [isBreakdownCount_iff]
  refine ⟨le_rfl, Fintype.card_pos_iff.mpr ⟨i₀⟩, {i₀}, Finset.card_singleton i₀, ?_⟩
  rintro ⟨M, hM⟩
  have hle : |replaceSubvec y₀ {i₀} (fun _ ↦ |M| + 1) i₀| ≤ M :=
    hM ⟨fun _ ↦ |M| + 1, rfl⟩
  rw [replaceSubvec_of_mem (Finset.mem_singleton_self i₀)] at hle
  have hnonneg : 0 ≤ |M| + 1 := by positivity
  rw [abs_of_nonneg hnonneg] at hle
  linarith [le_abs_self M]

/-- Any coordinate projection `fun y : ι → ℝ ↦ y i₀` has finite-sample breakdown point
`(Fintype.card ι : ℝ)⁻¹`. -/
theorem finiteSampleBreakdownPoint_eval_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (y₀ : ι → ℝ) :
    finiteSampleBreakdownPoint (fun y ↦ y i₀) y₀ = (Fintype.card ι : ℝ)⁻¹ := by
  have hk1 := isBreakdownCount_eval_one i₀ y₀
  rw [finiteSampleBreakdownPoint_eq_div_of_min (fun y ↦ y i₀) y₀ hk1
    fun k hk ↦ (isBreakdownCount_iff.mp hk).1]
  simp [one_div]

end FiniteSampleBreakdown

/-! ### 2. Asymptotic Breakdown Point -/

section AsymptoticBreakdown

/-- Predicate stating that the finite-sample breakdown points of a sequence of estimators
`est N : (Fin N → ℝ) → ℝ` at baselines `y₀ N` converge to `β` as `N → ∞`. -/
def HasAsympBreakdownPoint (est : ∀ N, (Fin N → ℝ) → ℝ)
    (y₀ : ∀ N, Fin N → ℝ) (β : ℝ) : Prop :=
  Filter.Tendsto (fun N ↦ finiteSampleBreakdownPoint (est N) (y₀ N))
    Filter.atTop (nhds β)

/-- Characterization of `PaperLib.Statistics.Robust.HasAsympBreakdownPoint`. -/
theorem hasAsympBreakdownPoint_iff {est : ∀ N, (Fin N → ℝ) → ℝ}
    {y₀ : ∀ N, Fin N → ℝ} {β : ℝ} :
    HasAsympBreakdownPoint est y₀ β ↔
      Filter.Tendsto (fun N ↦ finiteSampleBreakdownPoint (est N) (y₀ N))
        Filter.atTop (nhds β) := by
  exact Iff.rfl

/-- The asymptotic breakdown point defined via `Filter.limUnder` along `Filter.atTop`. -/
def asympBreakdownPoint (est : ∀ N, (Fin N → ℝ) → ℝ)
    (y₀ : ∀ N, Fin N → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun N ↦ finiteSampleBreakdownPoint (est N) (y₀ N))

/-- Definitional unfolding of `PaperLib.Statistics.Robust.asympBreakdownPoint`. -/
theorem asympBreakdownPoint_def (est : ∀ N, (Fin N → ℝ) → ℝ)
    (y₀ : ∀ N, Fin N → ℝ) :
    asympBreakdownPoint est y₀ =
      Filter.limUnder Filter.atTop (fun N ↦ finiteSampleBreakdownPoint (est N) (y₀ N)) := by
  rfl

/-- Whenever a sequence of estimators has asymptotic breakdown point `β`, `asympBreakdownPoint`
equals `β`. -/
theorem asympBreakdownPoint_eq_of_has {est : ∀ N, (Fin N → ℝ) → ℝ}
    {y₀ : ∀ N, Fin N → ℝ} {β : ℝ}
    (h : HasAsympBreakdownPoint est y₀ β) :
    asympBreakdownPoint est y₀ = β := by
  exact (hasAsympBreakdownPoint_iff.mp h).limUnder_eq

end AsymptoticBreakdown

/-! ### 3. Difference-in-Means and Constant Estimators -/

section DiffInMeansAndConstant

/-- The set of binary indicator vectors `z : Fin N → ℝ` with `m` entries equal to `1`. -/
def binarySumSet (N m : ℕ) : Set (Fin N → ℝ) :=
  {z : Fin N → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧ ∑ i : Fin N, z i = (m : ℝ)}

/-- Membership characterization for `PaperLib.Statistics.Robust.binarySumSet`. -/
theorem mem_binarySumSet_iff {N m : ℕ} {z : Fin N → ℝ} :
    z ∈ binarySumSet N m ↔ (∀ i, z i = 0 ∨ z i = 1) ∧ ∑ i : Fin N, z i = (m : ℝ) := by
  exact Iff.rfl

private lemma card_filter_val_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.val < m).card = m := by
  have hcard : (Finset.univ.filter fun i : Fin N ↦ i.val < m).card = (Finset.range m).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩, ?_, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_range.mp hk
  rw [hcard, Finset.card_range]

/-- For `m ≤ N`, `PaperLib.Statistics.Robust.binarySumSet N m` is nonempty. -/
theorem binarySumSet_nonempty {N m : ℕ} (hm : m ≤ N) : (binarySumSet N m).Nonempty := by
  refine ⟨fun i ↦ if i.val < m then 1 else 0, ?_⟩
  rw [mem_binarySumSet_iff]
  refine ⟨fun i ↦ by split_ifs <;> simp, ?_⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_val_lt hm]

/-- The difference-in-means estimator for outcomes `y : Fin N → ℝ` under binary indicator
`z : Fin N → ℝ`. -/
def diffInMeans {N : ℕ} (y z : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, z i)⁻¹ * ∑ i : Fin N, z i * y i -
    (∑ i : Fin N, (1 - z i))⁻¹ * ∑ i : Fin N, (1 - z i) * y i

/-- Pointwise evaluation of `PaperLib.Statistics.Robust.diffInMeans`. -/
@[simp, grind =]
theorem diffInMeans_apply {N : ℕ} (y z : Fin N → ℝ) :
    diffInMeans y z =
      (∑ i : Fin N, z i)⁻¹ * ∑ i : Fin N, z i * y i -
        (∑ i : Fin N, (1 - z i))⁻¹ * ∑ i : Fin N, (1 - z i) * y i := by
  rfl

private lemma sum_mul_replaceSubvec_singleton {N : ℕ} (w y₀ : Fin N → ℝ) (i₀ : Fin N)
    (t : ℝ) :
    ∑ i : Fin N, w i * replaceSubvec y₀ {i₀} (fun _ ↦ t) i =
      w i₀ * t + ∑ i ∈ Finset.univ.erase i₀, w i * y₀ i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    replaceSubvec_of_mem (Finset.mem_singleton_self i₀)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ∉ ({i₀} : Finset (Fin N)) := by
    simpa [Finset.mem_singleton] using (Finset.mem_erase.mp hi).1
  rw [replaceSubvec_of_notMem hne]

private lemma lt_abs_add_of_mul_add {a C M : ℝ} (ha : a ≠ 0) :
    M < |a * ((|M| + 1 + |C|) * a⁻¹) + C| := by
  have hmul : a * ((|M| + 1 + |C|) * a⁻¹) = |M| + 1 + |C| := by
    field_simp [ha]
  rw [hmul]
  have hnonneg : 0 ≤ |M| + 1 + |C| + C := by
    linarith [abs_nonneg M, neg_le_abs C]
  rw [abs_of_nonneg hnonneg]
  linarith [le_abs_self M, neg_le_abs C]

/-- For `1 ≤ m < N` and any binary indicator `z ∈ binarySumSet N m`, the difference-in-means
estimator `fun y ↦ diffInMeans y z` breaks down at corruption count `k = 1`. -/
theorem isBreakdownCount_diffInMeans_one {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N)
    {z : Fin N → ℝ} (hz : z ∈ binarySumSet N m) (y₀ : Fin N → ℝ) :
    IsBreakdownCount (fun y ↦ diffInMeans y z) y₀ 1 := by
  rw [isBreakdownCount_iff]
  let i₀ : Fin N := ⟨0, by omega⟩
  refine ⟨le_rfl, by simpa using (by omega : 1 ≤ N), {i₀}, Finset.card_singleton i₀, ?_⟩
  rw [mem_binarySumSet_iff] at hz
  rintro ⟨M, hM⟩
  have hS1 : ∑ i : Fin N, z i = (m : ℝ) := hz.2
  have hS0 : ∑ i : Fin N, (1 - z i) = (N : ℝ) - (m : ℝ) := by
    simp [Finset.sum_sub_distrib, hS1]
  have hS1_ne : (∑ i : Fin N, z i) ≠ 0 := by
    rw [hS1]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hS0_ne : (∑ i : Fin N, (1 - z i)) ≠ 0 := by
    rw [hS0]
    have hlt : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
    linarith
  let C : ℝ :=
    (∑ i : Fin N, z i)⁻¹ * (∑ i ∈ Finset.univ.erase i₀, z i * y₀ i) -
      (∑ i : Fin N, (1 - z i))⁻¹ * (∑ i ∈ Finset.univ.erase i₀, (1 - z i) * y₀ i)
  have hval : ∀ t : ℝ,
      diffInMeans (replaceSubvec y₀ {i₀} fun _ ↦ t) z =
        ((∑ i : Fin N, z i)⁻¹ * z i₀ - (∑ i : Fin N, (1 - z i))⁻¹ * (1 - z i₀)) * t + C := by
    intro t
    rw [diffInMeans_apply, sum_mul_replaceSubvec_singleton z y₀ i₀ t,
      sum_mul_replaceSubvec_singleton (fun i ↦ 1 - z i) y₀ i₀ t]
    dsimp only [C]
    ring
  rcases hz.1 i₀ with hzi | hzi
  · let a : ℝ := -((∑ i : Fin N, (1 - z i))⁻¹)
    have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hS0_ne)
    let t : ℝ := (|M| + 1 + |C|) * a⁻¹
    have hle : |diffInMeans (replaceSubvec y₀ {i₀} fun _ ↦ t) z| ≤ M :=
      hM ⟨fun _ ↦ t, rfl⟩
    have heq : diffInMeans (replaceSubvec y₀ {i₀} fun _ ↦ t) z = a * t + C := by
      rw [hval t, hzi]
      dsimp only [a]
      ring
    rw [heq] at hle
    exact absurd (lt_abs_add_of_mul_add (a := a) (C := C) (M := M) ha) (not_lt.mpr hle)
  · let a : ℝ := (∑ i : Fin N, z i)⁻¹
    have ha : a ≠ 0 := inv_ne_zero hS1_ne
    let t : ℝ := (|M| + 1 + |C|) * a⁻¹
    have hle : |diffInMeans (replaceSubvec y₀ {i₀} fun _ ↦ t) z| ≤ M :=
      hM ⟨fun _ ↦ t, rfl⟩
    have heq : diffInMeans (replaceSubvec y₀ {i₀} fun _ ↦ t) z = a * t + C := by
      rw [hval t, hzi]
      dsimp only [a]
      ring
    rw [heq] at hle
    exact absurd (lt_abs_add_of_mul_add (a := a) (C := C) (M := M) ha) (not_lt.mpr hle)

/-- For `1 ≤ m < N` and any binary indicator `z ∈ binarySumSet N m`, the finite-sample breakdown
point of `fun y ↦ diffInMeans y z` is `(N : ℝ)⁻¹`. -/
theorem finiteSampleBreakdownPoint_diffInMeans_eq_inv {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N)
    {z : Fin N → ℝ} (hz : z ∈ binarySumSet N m) (y₀ : Fin N → ℝ) :
    finiteSampleBreakdownPoint (fun y ↦ diffInMeans y z) y₀ = (N : ℝ)⁻¹ := by
  have hk1 := isBreakdownCount_diffInMeans_one hm1 hmN hz y₀
  rw [finiteSampleBreakdownPoint_eq_div_of_min (fun y ↦ diffInMeans y z) y₀ hk1
    fun k hk ↦ (isBreakdownCount_iff.mp hk).1]
  simp [one_div]

/-- If `1 ≤ m N < N` and `z N ∈ binarySumSet N (m N)` eventually as `N → ∞`, then the
difference-in-means estimator has asymptotic breakdown point `0`. -/
theorem hasAsympBreakdownPoint_diffInMeans_zero {m : ℕ → ℕ}
    (hm : ∀ᶠ N in Filter.atTop, 1 ≤ m N ∧ m N < N)
    {z : ∀ N, Fin N → ℝ} (hz : ∀ᶠ N in Filter.atTop, z N ∈ binarySumSet N (m N))
    (y₀ : ∀ N, Fin N → ℝ) :
    HasAsympBreakdownPoint (fun N y ↦ diffInMeans y (z N)) y₀ 0 := by
  rw [hasAsympBreakdownPoint_iff]
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine hlim.congr' ?_
  filter_upwards [hm, hz] with N hN hzN
  exact (finiteSampleBreakdownPoint_diffInMeans_eq_inv hN.1 hN.2 hzN (y₀ N)).symm

/-- Corollary: `asympBreakdownPoint` of `fun N y ↦ diffInMeans y (z N)` equals `0` whenever
`1 ≤ m N < N` and `z N ∈ binarySumSet N (m N)` eventually. -/
theorem asympBreakdownPoint_diffInMeans_zero {m : ℕ → ℕ}
    (hm : ∀ᶠ N in Filter.atTop, 1 ≤ m N ∧ m N < N)
    {z : ∀ N, Fin N → ℝ} (hz : ∀ᶠ N in Filter.atTop, z N ∈ binarySumSet N (m N))
    (y₀ : ∀ N, Fin N → ℝ) :
    asympBreakdownPoint (fun N y ↦ diffInMeans y (z N)) y₀ = 0 :=
  asympBreakdownPoint_eq_of_has (hasAsympBreakdownPoint_diffInMeans_zero hm hz y₀)

/-- Any constant estimator `fun _ ↦ c` has finite-sample breakdown point `1`. -/
theorem finiteSampleBreakdownPoint_const_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (y₀ : ι → ℝ) :
    finiteSampleBreakdownPoint (fun _ ↦ c) y₀ = 1 := by
  refine finiteSampleBreakdownPoint_eq_one_of_not_exists (fun _ ↦ c) y₀ ?_
  rintro ⟨k, hk⟩
  obtain ⟨_, _, I, _, hI_unbdd⟩ := isBreakdownCount_iff.mp hk
  exact hI_unbdd ⟨|c|, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- Any sequence of constant estimators `fun _ _ ↦ c N` has asymptotic breakdown point `1`. -/
theorem hasAsympBreakdownPoint_const (c : ℕ → ℝ) (y₀ : ∀ N, Fin N → ℝ) :
    HasAsympBreakdownPoint (fun N _ ↦ c N) y₀ 1 := by
  rw [hasAsympBreakdownPoint_iff]
  simp [finiteSampleBreakdownPoint_const_eq_one]

/-- Corollary: `asympBreakdownPoint` of a sequence of constant estimators `fun _ _ ↦ c N`
equals `1`. -/
theorem asympBreakdownPoint_const (c : ℕ → ℝ) (y₀ : ∀ N, Fin N → ℝ) :
    asympBreakdownPoint (fun N _ ↦ c N) y₀ = 1 :=
  asympBreakdownPoint_eq_of_has (hasAsympBreakdownPoint_const c y₀)

end DiffInMeansAndConstant

end PaperLib.Statistics.Robust
