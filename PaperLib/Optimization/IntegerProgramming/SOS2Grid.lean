/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Benders.IntegerLShaped
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyFinite

/-!
# Special Ordered Sets of Type 2 (`SOS2`) and One-Dimensional Breakpoint Grids

Reusable mixed-integer optimization infrastructure for Special Ordered Sets of type 2 (`SOS2`),
binary `SOS2` selector families, and non-uniform one-dimensional breakpoint grids over `ℝ`:

1. **`SOS2` vectors and integer ceiling**: `IsSOS2` on `Fin m → ℝ`, adjacent-pair support bounds
   (`ncard ≤ 2`), coordinatewise integer ceiling `ceilVec`, least-binary-dominator property
   `ceilVec_le_of_le_isBinaryVec`, and binary domination characterization
   `IsUnitIntervalVec v ∧ IsSOS2 v ↔ ∃ ζ, IsBinaryVec ζ ∧ IsSOS2 ζ ∧ v ≤ ζ` for nonnegative `v`.
2. **Binary `SOS2` selector families**: `IsSOS2Selector`, finiteness of selector and joint
   selector-binary pools (`finite_sos2Selector`, `finite_sos2Selector_prod_binary`), and
   preservation under coordinatewise ceilings (`isSOS2Selector_ceilVec`).
3. **One-dimensional breakpoint grids and barycentric weights**: `BreakpointGrid m` storing
   strictly increasing breakpoints, `IsGridWeights g x ξ`, global existence and uniqueness of
   nonnegative `SOS2` barycentric weights on `[g.minPoint, g.maxPoint]`, canonical
   `BreakpointGrid.gridWeights` with nodal and affine segment formulas, continuity on
   `[g.minPoint, g.maxPoint]`, convex-hull identity `convexHull ℝ (Set.range g.point) =
   Set.Icc g.minPoint g.maxPoint`, and adjacent-cell localization under `ξ ≤ ζ`.
4. **Non-vacuity witness**: explicit `3`-breakpoint non-uniform grid `[0, 1, 4]` verifying unique
   fractional barycentric weights and `SOS2` binary ceiling at an interior point.

## Main declarations

- **`SOS2` vectors & ceiling**: `IsSOS2`, `isSOS2_def`, `isSOS2_iff`, `isSOS2_zero`,
  `isSOS2_single`, `isSOS2_pair_succ`, `IsSOS2.exists_adjacent_pair`, `IsSOS2.exists_pair_lt`,
  `IsSOS2.ncard_support_le_two`, `ceilVec`, `ceilVec_def`, `ceilVec_apply`, `le_ceilVec`,
  `ceilVec_eq_ite_of_mem_Icc`, `isBinaryVec_ceilVec`, `ceilVec_le_of_le_isBinaryVec`,
  `isSOS2_ceilVec`, `isSOS2_iff_exists_binary_ge`.
- **Binary `SOS2` selectors**: `IsSOS2Selector`, `isSOS2Selector_def`, `isSOS2Selector_iff`,
  `finite_sos2Selector`, `finite_sos2Selector_prod_binary`, `isSOS2Selector_ceilVec`,
  `isSOS2Selector_has_one_of_sum_eq_one`, `IsSOS2Selector.exists_pair_succ`.
- **1D grids & weights**: `BreakpointGrid`, `BreakpointGrid.minPoint`, `BreakpointGrid.maxPoint`,
  `BreakpointGrid.minPoint_le_maxPoint`, `BreakpointGrid.point_mem_Icc`, `IsGridWeights`,
  `isGridWeights_def`, `isGridWeights_iff`, `IsGridWeights.unique`,
  `exists_isGridWeights_of_mem_Icc`, `existsUnique_isGridWeights_of_mem_Icc`,
  `BreakpointGrid.gridWeights`, `BreakpointGrid.gridWeights_def`, `isGridWeights_gridWeights`,
  `gridWeights_eq_of_isGridWeights`, `BreakpointGrid.gridWeights_point`, `gridWeights_segment`,
  `continuousOn_gridWeights`, `IsGridWeights.mem_cell_of_le_sos2`,
  `BreakpointGrid.convexHull_point_eq_Icc`, `exists_nontrivial_sos2_gridWeights_witness`.
-/

public section

namespace Optimization.MultilinearInterp

/-! ### 1. `SOS2` vectors and binary ceiling characterization -/

section SOS2

/-- A vector `v : Fin m → ℝ` satisfies the Special Ordered Set of type 2 (`SOS2`) condition if
any two indices with nonzero entries are consecutive (at distance at most `1`). -/
def IsSOS2 {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ k₁ k₂ : Fin m, v k₁ ≠ 0 → v k₂ ≠ 0 → (k₁ : ℕ) ≤ (k₂ : ℕ) + 1 ∧ (k₂ : ℕ) ≤ (k₁ : ℕ) + 1

/-- Definitional equality for `IsSOS2`. -/
lemma isSOS2_def {m : ℕ} (v : Fin m → ℝ) :
    IsSOS2 v =
      (∀ k₁ k₂ : Fin m, v k₁ ≠ 0 → v k₂ ≠ 0 →
        (k₁ : ℕ) ≤ (k₂ : ℕ) + 1 ∧ (k₂ : ℕ) ≤ (k₁ : ℕ) + 1) :=
  by rfl

@[simp, grind =]
lemma isSOS2_iff {m : ℕ} {v : Fin m → ℝ} :
    IsSOS2 v ↔
      ∀ k₁ k₂ : Fin m, v k₁ ≠ 0 → v k₂ ≠ 0 →
        (k₁ : ℕ) ≤ (k₂ : ℕ) + 1 ∧ (k₂ : ℕ) ≤ (k₁ : ℕ) + 1 :=
  by rfl

/-- The zero vector satisfies `IsSOS2`. -/
theorem isSOS2_zero (m : ℕ) : IsSOS2 (0 : Fin m → ℝ) := by
  intro k₁ _ h₁ _
  exact absurd rfl h₁

/-- A vector supported at a single coordinate satisfies `IsSOS2`. -/
theorem isSOS2_single {m : ℕ} (k : Fin m) (a : ℝ) : IsSOS2 (Pi.single k a) := by
  intro k₁ k₂ h₁ h₂
  have hk₁ : k₁ = k := by
    by_contra hne
    exact absurd (by simp [hne]) h₁
  have hk₂ : k₂ = k := by
    by_contra hne
    exact absurd (by simp [hne]) h₂
  subst hk₁ hk₂
  omega

/-- A linear combination of two consecutive coordinate basis vectors satisfies `IsSOS2`. -/
theorem isSOS2_pair_succ {m : ℕ} (k : Fin m) (a b : ℝ) :
    IsSOS2 (fun j : Fin (m + 1) ↦ (if j = k.castSucc then a else 0) +
      (if j = k.succ then b else 0)) := by
  intro j₁ j₂ h₁ h₂
  have hmem (j : Fin (m + 1))
      (hj : (if j = k.castSucc then a else 0) + (if j = k.succ then b else 0) ≠ 0) :
      (j : ℕ) = (k : ℕ) ∨ (j : ℕ) = (k : ℕ) + 1 := by
    by_cases hcs : j = k.castSucc
    · left; rw [hcs, Fin.val_castSucc]
    · by_cases hs : j = k.succ
      · right; rw [hs, Fin.val_succ]
      · exact absurd (by simp [hcs, hs]) hj
  rcases hmem j₁ h₁ with hj₁ | hj₁ <;> rcases hmem j₂ h₂ with hj₂ | hj₂ <;> omega

/-- Every `SOS2` vector on `Fin (m + 1)` has all nonzero entries contained in `{k, k + 1}` for
some `k : Fin (m + 1)`. -/
theorem IsSOS2.exists_adjacent_pair {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : IsSOS2 v) :
    ∃ k : Fin (m + 1), ∀ j : Fin (m + 1), v j ≠ 0 → j = k ∨ (j : ℕ) = (k : ℕ) + 1 := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ v j ≠ 0)
  by_cases hs : s.Nonempty
  · let k := s.min' hs
    have hk_mem : k ∈ s := Finset.min'_mem s hs
    have hk_ne : v k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    refine ⟨k, fun j hj ↦ ?_⟩
    have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hle : k ≤ j := Finset.min'_le s j hj_mem
    have hup := (hv j k hj hk_ne).1
    have hval : (k : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hle
    rcases eq_or_lt_of_le hval with heq | _
    · left; exact Fin.ext heq.symm
    · right; omega
  · refine ⟨0, fun j hj ↦ ?_⟩
    exfalso
    exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- When the ambient dimension is `m + 2`, every `SOS2` vector has all nonzero entries contained in
`{k.castSucc, k.succ}` for some `k : Fin (m + 1)`. -/
theorem IsSOS2.exists_pair_lt {m : ℕ} {v : Fin (m + 2) → ℝ} (hv : IsSOS2 v) :
    ∃ k : Fin (m + 1), ∀ j : Fin (m + 2), v j ≠ 0 →
      (j : ℕ) = (k : ℕ) ∨ (j : ℕ) = (k : ℕ) + 1 := by
  rcases hv.exists_adjacent_pair with ⟨k₀, hk₀⟩
  by_cases hlast : (k₀ : ℕ) = m + 1
  · refine ⟨⟨m, Nat.lt_succ_self m⟩, fun j hj ↦ ?_⟩
    rcases hk₀ j hj with rfl | hsucc
    · right; simpa using hlast
    · exfalso; omega
  · have hlt : (k₀ : ℕ) < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k₀.isLt) hlast
    refine ⟨⟨k₀, hlt⟩, fun j hj ↦ ?_⟩
    rcases hk₀ j hj with rfl | hsucc
    · left; rfl
    · right; exact hsucc

/-- Every `SOS2` vector has at most `2` nonzero entries. -/
theorem IsSOS2.ncard_support_le_two {m : ℕ} {v : Fin m → ℝ} (hv : IsSOS2 v) :
    {k : Fin m | v k ≠ 0}.ncard ≤ 2 := by
  cases m with
  | zero =>
    have hempty : {k : Fin 0 | v k ≠ 0} = ∅ := by
      ext k; exact k.elim0
    rw [hempty, Set.ncard_empty]
    omega
  | succ m =>
    rcases hv.exists_adjacent_pair with ⟨k₀, hk₀⟩
    let pair : Finset (Fin (m + 1)) :=
      if h : (k₀ : ℕ) + 1 < m + 1 then {k₀, ⟨(k₀ : ℕ) + 1, h⟩} else {k₀}
    have hsub : {k : Fin (m + 1) | v k ≠ 0} ⊆ (pair : Set (Fin (m + 1))) := by
      intro j hj
      rcases hk₀ j hj with rfl | hsucc
      · simp only [Finset.mem_coe, pair]
        split_ifs <;> simp
      · have hlt : (k₀ : ℕ) + 1 < m + 1 := hsucc ▸ j.isLt
        simp only [Finset.mem_coe, pair, dite_eq_left hlt, Finset.mem_insert,
          Finset.mem_singleton]
        right
        exact Fin.ext hsucc
    have hcard : pair.card ≤ 2 := by
      dsimp [pair]
      split_ifs
      · exact le_trans (Finset.card_insert_le _ _) (by simp)
      · simp
    exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (by simpa using hcard)

/-- Coordinatewise integer ceiling `ceilVec v k = ⌈v k⌉` cast to `ℝ`. -/
noncomputable def ceilVec {m : ℕ} (v : Fin m → ℝ) (k : Fin m) : ℝ :=
  ((⌈v k⌉ : ℤ) : ℝ)

/-- Definitional equality for `ceilVec`. -/
lemma ceilVec_def {m : ℕ} (v : Fin m → ℝ) (k : Fin m) :
    ceilVec v k = ((⌈v k⌉ : ℤ) : ℝ) :=
  by rfl

@[simp, grind =]
lemma ceilVec_apply {m : ℕ} (v : Fin m → ℝ) (k : Fin m) :
    ceilVec v k = ((⌈v k⌉ : ℤ) : ℝ) :=
  by rfl

/-- Every vector lies coordinatewise below its integer ceiling `ceilVec v`. -/
theorem le_ceilVec {m : ℕ} (v : Fin m → ℝ) : v ≤ ceilVec v :=
  fun k ↦ Int.le_ceil (v k)

/-- On `[0, 1]`, `ceilVec v k` equals `0` when `v k = 0` and `1` otherwise. -/
theorem ceilVec_eq_ite_of_mem_Icc {m : ℕ} {v : Fin m → ℝ} {k : Fin m}
    (hk : v k ∈ Set.Icc (0 : ℝ) 1) :
    ceilVec v k = if v k = 0 then 0 else 1 := by
  rw [ceilVec_apply]
  by_cases h0 : v k = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    have hpos : (0 : ℝ) < v k := lt_of_le_of_ne hk.1 (Ne.symm h0)
    have hceil : ⌈v k⌉ = 1 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num; exact hpos, by norm_num; exact hk.2⟩
    simp [hceil]

/-- The ceiling of any vector in `[0, 1]^m` is binary. -/
theorem isBinaryVec_ceilVec {m : ℕ} {v : Fin m → ℝ} (hv : IsUnitIntervalVec v) :
    IsBinaryVec (ceilVec v) := by
  intro k
  rw [ceilVec_eq_ite_of_mem_Icc (hv k)]
  split_ifs
  · exact isBinary_zero
  · exact isBinary_one

/-- For `v ∈ [0, 1]^m` and any binary dominating vector `ζ` (`v ≤ ζ`), `ceilVec v ≤ ζ`:
`ceilVec v` is the coordinatewise least binary vector dominating `v`. -/
theorem ceilVec_le_of_le_isBinaryVec {m : ℕ} {v ζ : Fin m → ℝ} (hv : IsUnitIntervalVec v)
    (hbin : IsBinaryVec ζ) (hle : v ≤ ζ) :
    ceilVec v ≤ ζ := by
  intro k
  rw [ceilVec_eq_ite_of_mem_Icc (hv k)]
  split_ifs with h0
  · exact (hbin k).nonneg
  · have hpos : (0 : ℝ) < v k := lt_of_le_of_ne (hv k).1 (Ne.symm h0)
    have hζ1 : ζ k = 1 := (hbin k).eq_one_of_ne_zero (lt_of_lt_of_le hpos (hle k)).ne'
    rw [hζ1]

/-- For `v ∈ [0, 1]^m`, `ceilVec v` preserves the `SOS2` condition. -/
theorem isSOS2_ceilVec {m : ℕ} {v : Fin m → ℝ} (hv : IsUnitIntervalVec v) (hsos : IsSOS2 v) :
    IsSOS2 (ceilVec v) := by
  intro k₁ k₂ h₁ h₂
  have hv₁ : v k₁ ≠ 0 := by
    intro hz
    apply h₁
    rw [ceilVec_eq_ite_of_mem_Icc (hv k₁), ite_eq_left hz]
  have hv₂ : v k₂ ≠ 0 := by
    intro hz
    apply h₂
    rw [ceilVec_eq_ite_of_mem_Icc (hv k₂), ite_eq_left hz]
  exact hsos k₁ k₂ hv₁ hv₂

/-- Binary `SOS2` domination characterization: for a nonnegative vector `v : Fin m → ℝ`,
`IsUnitIntervalVec v ∧ IsSOS2 v` holds if and only if there exists a binary `SOS2` vector
`ζ` satisfying `v ≤ ζ`. -/
theorem isSOS2_iff_exists_binary_ge {m : ℕ} {v : Fin m → ℝ} (hv0 : ∀ k, 0 ≤ v k) :
    (IsUnitIntervalVec v ∧ IsSOS2 v) ↔
      ∃ ζ : Fin m → ℝ, IsBinaryVec ζ ∧ IsSOS2 ζ ∧ v ≤ ζ := by
  refine ⟨fun ⟨hv, hsos⟩ ↦ ⟨ceilVec v, isBinaryVec_ceilVec hv, isSOS2_ceilVec hv hsos,
      le_ceilVec v⟩, ?_⟩
  rintro ⟨ζ, hbin, hsos, hle⟩
  refine ⟨fun k ↦ ⟨hv0 k, le_trans (hle k) (hbin k).le_one⟩, fun k₁ k₂ h₁ h₂ ↦ ?_⟩
  have hz₁ : ζ k₁ ≠ 0 := fun hz ↦ h₁ (le_antisymm (hz ▸ hle k₁) (hv0 k₁))
  have hz₂ : ζ k₂ ≠ 0 := fun hz ↦ h₂ (le_antisymm (hz ▸ hle k₂) (hv0 k₂))
  exact hsos k₁ k₂ hz₁ hz₂

end SOS2

/-! ### 2. Binary `SOS2` selector families -/

section Selectors

/-- Family of binary `SOS2` selector vectors `ζ j : Fin (dims j + 1) → ℝ` across `j : Fin n`. -/
def IsSOS2Selector {n : ℕ} {dims : Fin n → ℕ}
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) : Prop :=
  ∀ j : Fin n, IsBinaryVec (ζ j) ∧ IsSOS2 (ζ j)

/-- Definitional equality for `IsSOS2Selector`. -/
lemma isSOS2Selector_def {n : ℕ} {dims : Fin n → ℕ}
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    IsSOS2Selector ζ = (∀ j : Fin n, IsBinaryVec (ζ j) ∧ IsSOS2 (ζ j)) :=
  by rfl

@[simp, grind =]
lemma isSOS2Selector_iff {n : ℕ} {dims : Fin n → ℕ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} :
    IsSOS2Selector ζ ↔ ∀ j : Fin n, IsBinaryVec (ζ j) ∧ IsSOS2 (ζ j) :=
  by rfl

/-- Every coordinate vector of an `IsSOS2Selector` is binary. -/
theorem IsSOS2Selector.isBinaryVec {n : ℕ} {dims : Fin n → ℕ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ : IsSOS2Selector ζ) (j : Fin n) :
    IsBinaryVec (ζ j) :=
  (hζ j).1

/-- Every coordinate vector of an `IsSOS2Selector` satisfies `IsSOS2`. -/
theorem IsSOS2Selector.isSOS2 {n : ℕ} {dims : Fin n → ℕ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ : IsSOS2Selector ζ) (j : Fin n) :
    IsSOS2 (ζ j) :=
  (hζ j).2

/-- The set of binary `SOS2` selectors `ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ` is finite. -/
theorem finite_sos2Selector {n : ℕ} (dims : Fin n → ℕ) :
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ | IsSOS2Selector ζ}.Finite := by
  have hbin : {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ | ∀ j, IsBinaryVec (ζ j)}.Finite :=
    Set.Finite.pi' fun j ↦ Optimization.finite_isBinaryVec (Fin (dims j + 1))
  exact hbin.subset fun _ h j ↦ (h j).1

/-- The joint set of binary `SOS2` selector and binary variable pairs `(ζ, y)` is finite. -/
theorem finite_sos2Selector_prod_binary {n : ℕ} (dims : Fin n → ℕ) (p : ℕ) :
    {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ) |
      IsSOS2Selector q.1 ∧ IsBinaryVec q.2}.Finite :=
  ((finite_sos2Selector dims).prod (Optimization.finite_isBinaryVec (Fin p))).subset fun _ h ↦ h

/-- Taking coordinatewise ceilings on unit-interval `SOS2` axis weights preserves `IsSOS2Selector`.
-/
theorem isSOS2Selector_ceilVec {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    (hunit : ∀ j, IsUnitIntervalVec (ξ j)) (hsos : ∀ j, IsSOS2 (ξ j)) :
    IsSOS2Selector (fun j ↦ ceilVec (ξ j)) :=
  fun j ↦ ⟨isBinaryVec_ceilVec (hunit j), isSOS2_ceilVec (hunit j) (hsos j)⟩

/-- Any binary selector dominating normalized axis weights `ξ` has at least one entry equal to `1`
along every axis. -/
theorem isSOS2Selector_has_one_of_sum_eq_one {n : ℕ} {dims : Fin n → ℕ}
    {ξ ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hsum : ∀ j, ∑ i, ξ j i = 1)
    (hbin : IsSOS2Selector ζ) (hle : ∀ j, ξ j ≤ ζ j) (j : Fin n) :
    ∃ i : Fin (dims j + 1), ζ j i = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ i : Fin (dims j + 1), ζ j i = 0 := fun i ↦
    (hbin.isBinaryVec j i).eq_zero_of_ne_one (hnone i)
  have hsumLe : ∑ i : Fin (dims j + 1), ξ j i ≤ ∑ i : Fin (dims j + 1), (0 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ (hzero i) ▸ hle j i
  simp only [Finset.sum_const_zero, hsum j] at hsumLe
  linarith

/-- On any axis with `0 < dims j`, an `IsSOS2Selector` concentrates its `1` entries in a pair of
consecutive indices `{k, k + 1}`. -/
theorem IsSOS2Selector.exists_pair_succ {n : ℕ} {dims : Fin n → ℕ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ : IsSOS2Selector ζ) (j : Fin n)
    (hd : 0 < dims j) :
    ∃ k : Fin (dims j), ∀ i : Fin (dims j + 1), ζ j i = 1 →
      (i : ℕ) = (k : ℕ) ∨ (i : ℕ) = (k : ℕ) + 1 := by
  rcases (hζ.isSOS2 j).exists_adjacent_pair with ⟨k₀, hk₀⟩
  by_cases hlt : (k₀ : ℕ) < dims j
  · refine ⟨⟨k₀, hlt⟩, fun i hi ↦ ?_⟩
    rcases hk₀ i (by simp [hi]) with rfl | hsucc
    · left; rfl
    · right; exact hsucc
  · have hk₀Eq : (k₀ : ℕ) = dims j := by
      have hklt : (k₀ : ℕ) < dims j + 1 := k₀.isLt
      omega
    refine ⟨⟨dims j - 1, Nat.sub_lt hd zero_lt_one⟩, fun i hi ↦ ?_⟩
    rcases hk₀ i (by simp [hi]) with rfl | hsucc
    · right
      dsimp only
      omega
    · exfalso
      have hilt : (i : ℕ) < dims j + 1 := i.isLt
      omega

end Selectors

/-! ### 3. One-dimensional breakpoint grids and barycentric weights -/

section BreakpointGridSection

/-- A non-uniform one-dimensional grid of `m + 1` strictly increasing real breakpoints. -/
@[ext]
structure BreakpointGrid (m : ℕ) where
  /-- Strictly increasing sequence of breakpoints. -/
  point : Fin (m + 1) → ℝ
  /-- Strict monotonicity of the breakpoint values. -/
  strictMono : StrictMono point

namespace BreakpointGrid

variable {m : ℕ} (g : BreakpointGrid m)

/-- Smallest breakpoint in `g`. -/
def minPoint : ℝ := g.point 0

/-- Largest breakpoint in `g`. -/
def maxPoint : ℝ := g.point (Fin.last m)

/-- Definitional equality for `BreakpointGrid.minPoint`. -/
lemma minPoint_def : g.minPoint = g.point 0 := by rfl

/-- Definitional equality for `BreakpointGrid.maxPoint`. -/
lemma maxPoint_def : g.maxPoint = g.point (Fin.last m) := by rfl

/-- `g.minPoint ≤ g.maxPoint`. -/
@[simp]
theorem minPoint_le_maxPoint : g.minPoint ≤ g.maxPoint :=
  g.strictMono.monotone (Fin.zero_le (Fin.last m))

/-- Every breakpoint of `g` lies in `[g.minPoint, g.maxPoint]`. -/
theorem point_mem_Icc (k : Fin (m + 1)) : g.point k ∈ Set.Icc g.minPoint g.maxPoint :=
  ⟨g.strictMono.monotone (Fin.zero_le k), g.strictMono.monotone (Fin.le_last k)⟩

/-- Monotonicity of `g.point`. -/
theorem point_mono : Monotone g.point := g.strictMono.monotone

end BreakpointGrid

/-- Predicate asserting that `ξ : Fin (m + 1) → ℝ` gives nonnegative `SOS2` barycentric weights
representing `x` on `g : BreakpointGrid m`. -/
def IsGridWeights {m : ℕ} (g : BreakpointGrid m) (x : ℝ) (ξ : Fin (m + 1) → ℝ) : Prop :=
  (∀ k, 0 ≤ ξ k) ∧ (∑ k, ξ k = 1) ∧ (∑ k, ξ k * g.point k = x) ∧ IsSOS2 ξ

/-- Definitional equality for `IsGridWeights`. -/
lemma isGridWeights_def {m : ℕ} (g : BreakpointGrid m) (x : ℝ) (ξ : Fin (m + 1) → ℝ) :
    IsGridWeights g x ξ =
      ((∀ k, 0 ≤ ξ k) ∧ (∑ k, ξ k = 1) ∧ (∑ k, ξ k * g.point k = x) ∧ IsSOS2 ξ) :=
  by rfl

@[simp, grind =]
lemma isGridWeights_iff {m : ℕ} {g : BreakpointGrid m} {x : ℝ} {ξ : Fin (m + 1) → ℝ} :
    IsGridWeights g x ξ ↔
      (∀ k, 0 ≤ ξ k) ∧ (∑ k, ξ k = 1) ∧ (∑ k, ξ k * g.point k = x) ∧ IsSOS2 ξ :=
  by rfl

/-- Nonnegativity of `IsGridWeights` coordinates. -/
theorem IsGridWeights.nonneg {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) (k : Fin (m + 1)) : 0 ≤ ξ k :=
  hξ.1 k

/-- Normalization `∑ k, ξ k = 1` for `IsGridWeights`. -/
theorem IsGridWeights.sum_eq_one {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : ∑ k, ξ k = 1 :=
  hξ.2.1

/-- Barycentric coordinate identity `∑ k, ξ k * g.point k = x` for `IsGridWeights`. -/
theorem IsGridWeights.sum_mul_point {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : ∑ k, ξ k * g.point k = x :=
  hξ.2.2.1

/-- `SOS2` property for `IsGridWeights`. -/
theorem IsGridWeights.isSOS2 {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : IsSOS2 ξ :=
  hξ.2.2.2

/-- Every grid-weight vector lies in `[0, 1]^(m + 1)`. -/
theorem IsGridWeights.isUnitIntervalVec {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : IsUnitIntervalVec ξ := by
  intro k
  refine ⟨hξ.1 k, ?_⟩
  rw [← hξ.2.1]
  exact Finset.single_le_sum (fun j _ ↦ hξ.1 j) (Finset.mem_univ k)

/-- If `IsGridWeights g x ξ`, then `x` lies in `[g.minPoint, g.maxPoint]`. -/
theorem IsGridWeights.mem_Icc {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) :
    x ∈ Set.Icc g.minPoint g.maxPoint := by
  rw [← hξ.2.2.1]
  refine ⟨?_, ?_⟩
  · calc
      g.minPoint = ∑ k : Fin (m + 1), ξ k * g.minPoint := by
        rw [← Finset.sum_mul, hξ.2.1, one_mul]
      _ ≤ ∑ k : Fin (m + 1), ξ k * g.point k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (g.point_mem_Icc k).1 (hξ.1 k)
  · calc
      ∑ k : Fin (m + 1), ξ k * g.point k ≤ ∑ k : Fin (m + 1), ξ k * g.maxPoint :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (g.point_mem_Icc k).2 (hξ.1 k)
      _ = g.maxPoint := by
        rw [← Finset.sum_mul, hξ.2.1, one_mul]

/-- Existence of nonnegative `SOS2` barycentric weights for any `x ∈ [g.minPoint, g.maxPoint]`. -/
theorem exists_isGridWeights_of_mem_Icc {m : ℕ} (g : BreakpointGrid m) {x : ℝ}
    (hx : x ∈ Set.Icc g.minPoint g.maxPoint) :
    ∃ ξ : Fin (m + 1) → ℝ, IsGridWeights g x ξ := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ g.point k ≤ x
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx.1⟩⟩
  let k₀ := s.max' hs
  have hk₀_le : g.point k₀ ≤ x := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  by_cases heq : g.point k₀ = x
  · refine ⟨Pi.single k₀ 1, fun j ↦ ?_, by simp, by simp [Pi.single_apply, heq],
        isSOS2_single k₀ 1⟩
    by_cases hj : j = k₀ <;> simp [hj]
  · have hlt : g.point k₀ < x := lt_of_le_of_ne hk₀_le heq
    have hk₀_not_last : (k₀ : ℕ) < m := by
      by_contra hge
      have hlast : k₀ = Fin.last m := Fin.ext (by
        have hklt : (k₀ : ℕ) ≤ m := Nat.lt_succ_iff.mp k₀.isLt
        rw [Fin.val_last]
        omega)
      have hx2 : x ≤ g.point k₀ := by
        simpa only [hlast, BreakpointGrid.maxPoint_def] using hx.2
      linarith
    let kbase : Fin m := ⟨k₀, hk₀_not_last⟩
    have hlt₁ : x < g.point kbase.succ := by
      by_contra hle
      have hmem : kbase.succ ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ kbase.succ, not_lt.mp hle⟩
      have hle' := Finset.le_max' s kbase.succ hmem
      have hval : (kbase.succ : ℕ) ≤ (k₀ : ℕ) := Fin.le_def.mp hle'
      simp [kbase] at hval
    have hk₀_cs : k₀ = kbase.castSucc := Fin.ext rfl
    have hx_ge_cs : g.point kbase.castSucc ≤ x := by simpa [hk₀_cs] using hk₀_le
    have hstep : 0 < g.point kbase.succ - g.point kbase.castSucc := by linarith
    let t : ℝ := (x - g.point kbase.castSucc) / (g.point kbase.succ - g.point kbase.castSucc)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_ge_cs) hstep.le
    have ht1 : t ≤ 1 := (div_le_one hstep).mpr (by linarith)
    let ξ : Fin (m + 1) → ℝ := fun j ↦
      (if j = kbase.castSucc then 1 - t else 0) + (if j = kbase.succ then t else 0)
    have hne : g.point kbase.succ - g.point kbase.castSucc ≠ 0 := hstep.ne'
    refine ⟨ξ, fun j ↦ ?_, ?_, ?_, isSOS2_pair_succ kbase (1 - t) t⟩
    · dsimp [ξ]; split_ifs <;> linarith
    · simp only [ξ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · simp only [ξ, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      dsimp [t]
      field_simp [hne]
      ring

private lemma isGridWeights_eq_single_of_point {m : ℕ} {g : BreakpointGrid m}
    {k : Fin (m + 1)} {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g (g.point k) ξ) :
    ξ = Pi.single k 1 := by
  have hzero : ∀ j : Fin (m + 1), j ≠ k → ξ j = 0 := by
    intro j hne
    by_contra hj0
    have hjpos : 0 < ξ j := lt_of_le_of_ne (hξ.1 j) (Ne.symm hj0)
    have hrhs : ∑ i : Fin (m + 1), ξ i * g.point k = g.point k := by
      rw [← Finset.sum_mul, hξ.2.1, one_mul]
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · have hrest : ∑ i ∈ Finset.univ.erase j, ξ i * g.point i ≤
          ∑ i ∈ Finset.univ.erase j, ξ i * g.point k := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hxi : ξ i = 0
        · simp [hxi]
        · have hisos := (hξ.2.2.2 i j hxi hj0).1
          have hik : (i : ℕ) ≤ (k : ℕ) := by
            have : (j : ℕ) < (k : ℕ) := Fin.lt_def.mp hjk
            omega
          exact mul_le_mul_of_nonneg_left (g.strictMono.monotone (Fin.le_def.mpr hik)) (hξ.1 i)
      have hsplit1 := (Finset.add_sum_erase Finset.univ (fun i ↦ ξ i * g.point i)
        (Finset.mem_univ j)).symm
      have hsplit2 := (Finset.add_sum_erase Finset.univ (fun i ↦ ξ i * g.point k)
        (Finset.mem_univ j)).symm
      have hlt_mul : ξ j * g.point j < ξ j * g.point k :=
        mul_lt_mul_of_pos_left (g.strictMono hjk) hjpos
      linarith [hξ.2.2.1]
    · have hrest : ∑ i ∈ Finset.univ.erase j, ξ i * g.point k ≤
          ∑ i ∈ Finset.univ.erase j, ξ i * g.point i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hxi : ξ i = 0
        · simp [hxi]
        · have hisos := (hξ.2.2.2 j i hj0 hxi).1
          have hki : (k : ℕ) ≤ (i : ℕ) := by
            have : (k : ℕ) < (j : ℕ) := Fin.lt_def.mp hkj
            omega
          exact mul_le_mul_of_nonneg_left (g.strictMono.monotone (Fin.le_def.mpr hki)) (hξ.1 i)
      have hsplit1 := (Finset.add_sum_erase Finset.univ (fun i ↦ ξ i * g.point i)
        (Finset.mem_univ j)).symm
      have hsplit2 := (Finset.add_sum_erase Finset.univ (fun i ↦ ξ i * g.point k)
        (Finset.mem_univ j)).symm
      have hlt_mul : ξ j * g.point k < ξ j * g.point j :=
        mul_lt_mul_of_pos_left (g.strictMono hkj) hjpos
      linarith [hξ.2.2.1]
  ext j
  by_cases hj : j = k
  · subst hj
    have hsplit := (Finset.add_sum_erase Finset.univ ξ (Finset.mem_univ j)).symm
    have hrest : ∑ i ∈ Finset.univ.erase j, ξ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_erase.mp hi).1
    have hj1 : ξ j = 1 := by linarith [hξ.2.1]
    simp [hj1]
  · rw [hzero j hj, Pi.single_eq_of_ne hj]

private lemma isGridWeights_on_Ioo {m : ℕ} {g : BreakpointGrid (m + 1)} {k : Fin (m + 1)}
    {x : ℝ} (hx : x ∈ Set.Ioo (g.point k.castSucc) (g.point k.succ)) {ξ : Fin (m + 2) → ℝ}
    (hξ : IsGridWeights g x ξ) :
    (∀ j : Fin (m + 2), j ≠ k.castSucc → j ≠ k.succ → ξ j = 0) ∧
      ξ k.castSucc = (g.point k.succ - x) / (g.point k.succ - g.point k.castSucc) ∧
      ξ k.succ = (x - g.point k.castSucc) / (g.point k.succ - g.point k.castSucc) := by
  have hex_le : ∃ a : Fin (m + 2), (a : ℕ) ≤ (k : ℕ) ∧ ξ a ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hxge : g.point k.succ ≤ x := by
      rw [← hξ.2.2.1]
      calc
        g.point k.succ = ∑ j : Fin (m + 2), ξ j * g.point k.succ := by
          rw [← Finset.sum_mul, hξ.2.1, one_mul]
        _ ≤ ∑ j : Fin (m + 2), ξ j * g.point j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hzj : ξ j = 0
          · simp [hzj]
          · have hgt : ¬ (j : ℕ) ≤ (k : ℕ) := fun hle ↦ hzj (hnone j hle)
            have hsucc_le : k.succ ≤ j := Fin.le_def.mpr (by simp; omega)
            exact mul_le_mul_of_nonneg_left (g.strictMono.monotone hsucc_le) (hξ.1 j)
    linarith [hx.2]
  have hex_ge : ∃ b : Fin (m + 2), (k : ℕ) + 1 ≤ (b : ℕ) ∧ ξ b ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hxle : x ≤ g.point k.castSucc := by
      rw [← hξ.2.2.1]
      calc
        ∑ j : Fin (m + 2), ξ j * g.point j ≤ ∑ j : Fin (m + 2), ξ j * g.point k.castSucc := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hzj : ξ j = 0
          · simp [hzj]
          · have hlt : ¬ (k : ℕ) + 1 ≤ (j : ℕ) := fun hge ↦ hzj (hnone j hge)
            have hle_cs : j ≤ k.castSucc := Fin.le_def.mpr (by simp; omega)
            exact mul_le_mul_of_nonneg_left (g.strictMono.monotone hle_cs) (hξ.1 j)
        _ = g.point k.castSucc := by
          rw [← Finset.sum_mul, hξ.2.1, one_mul]
    linarith [hx.1]
  rcases hex_le with ⟨a, ha_le, ha_ne⟩
  rcases hex_ge with ⟨b, hb_ge, hb_ne⟩
  have hab := (hξ.2.2.2 a b ha_ne hb_ne).2
  have ha_eq : (a : ℕ) = (k : ℕ) := by omega
  have hb_eq : (b : ℕ) = (k : ℕ) + 1 := by omega
  have ha_fin : a = k.castSucc := Fin.ext (by simp [ha_eq])
  have hb_fin : b = k.succ := Fin.ext (by simp [hb_eq])
  subst ha_fin hb_fin
  have hzero : ∀ j : Fin (m + 2), j ≠ k.castSucc → j ≠ k.succ → ξ j = 0 := by
    intro j hjcs hjs
    by_contra hj_ne
    have h1 := (hξ.2.2.2 j k.castSucc hj_ne ha_ne).1
    have h2 := (hξ.2.2.2 k.succ j hb_ne hj_ne).1
    have hj_val : (j : ℕ) = (k : ℕ) ∨ (j : ℕ) = (k : ℕ) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    rcases hj_val with hval | hval
    · exact hjcs (Fin.ext (by simp [hval]))
    · exact hjs (Fin.ext (by simp [hval]))
  have hne : k.castSucc ≠ k.succ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have hsum1 : ξ k.castSucc + ξ k.succ = 1 := by
    have h1 := Finset.add_sum_erase Finset.univ ξ (Finset.mem_univ k.castSucc)
    have h2 := Finset.add_sum_erase (Finset.univ.erase k.castSucc) ξ
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩)
    have hrest : ∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ, ξ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      exact hzero j hj.2.1 hj.1
    linarith [hξ.2.1]
  have hsum2 : ξ k.castSucc * g.point k.castSucc + ξ k.succ * g.point k.succ = x := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ ξ j * g.point j)
      (Finset.mem_univ k.castSucc)
    have h2 := Finset.add_sum_erase (Finset.univ.erase k.castSucc) (fun j ↦ ξ j * g.point j)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩)
    have hrest : ∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ, ξ j * g.point j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      rw [hzero j hj.2.1 hj.1, zero_mul]
    linarith [hξ.2.2.1]
  have hdiff : g.point k.succ - g.point k.castSucc ≠ 0 :=
    (sub_pos.mpr (g.strictMono k.castSucc_lt_succ)).ne'
  refine ⟨hzero, ?_, ?_⟩
  · have hs : ξ k.succ = 1 - ξ k.castSucc := eq_sub_of_add_eq' hsum1
    have hmul : ξ k.castSucc * (g.point k.succ - g.point k.castSucc) = g.point k.succ - x := by
      rw [← hsum2, hs]; ring
    exact (eq_div_iff hdiff).mpr hmul
  · have hcs : ξ k.castSucc = 1 - ξ k.succ := eq_sub_of_add_eq hsum1
    have hmul : ξ k.succ * (g.point k.succ - g.point k.castSucc) = x - g.point k.castSucc := by
      rw [← hsum2, hcs]; ring
    exact (eq_div_iff hdiff).mpr hmul

/-- Global uniqueness of nonnegative `SOS2` barycentric weights on any `BreakpointGrid m`,
including at exact breakpoints. -/
theorem IsGridWeights.unique {m : ℕ} {g : BreakpointGrid m} {x : ℝ} {ξ₁ ξ₂ : Fin (m + 1) → ℝ}
    (h₁ : IsGridWeights g x ξ₁) (h₂ : IsGridWeights g x ξ₂) :
    ξ₁ = ξ₂ := by
  classical
  by_cases hex : ∃ k : Fin (m + 1), g.point k = x
  · rcases hex with ⟨k, rfl⟩
    rw [isGridWeights_eq_single_of_point h₁, isGridWeights_eq_single_of_point h₂]
  · cases m with
    | zero =>
      exfalso
      apply hex
      refine ⟨0, ?_⟩
      have hx := h₁.mem_Icc
      exact le_antisymm hx.1 hx.2
    | succ m =>
      have hx := h₁.mem_Icc
      let s : Finset (Fin (m + 2)) := Finset.univ.filter fun k ↦ g.point k ≤ x
      have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx.1⟩⟩
      let k₀ := s.max' hs
      have hk₀_le : g.point k₀ ≤ x := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
      have hlt : g.point k₀ < x := lt_of_le_of_ne hk₀_le fun heq ↦ hex ⟨k₀, heq⟩
      have hk₀_lt_last : (k₀ : ℕ) < m + 1 := by
        by_contra hge
        have hlast : k₀ = Fin.last (m + 1) := Fin.ext (by
          have hklt : (k₀ : ℕ) ≤ m + 1 := Nat.lt_succ_iff.mp k₀.isLt
          rw [Fin.val_last]
          omega)
        have hx2 : x ≤ g.point k₀ := by
          simpa only [hlast, BreakpointGrid.maxPoint_def] using hx.2
        linarith
      let k : Fin (m + 1) := ⟨k₀, hk₀_lt_last⟩
      have hlt₁ : x < g.point k.succ := by
        by_contra hle
        have hmem : k.succ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ k.succ, not_lt.mp hle⟩
        have hle' := Finset.le_max' s k.succ hmem
        have : (k.succ : ℕ) ≤ (k₀ : ℕ) := Fin.le_def.mp hle'
        simp [k] at this
      have hk_ioo : x ∈ Set.Ioo (g.point k.castSucc) (g.point k.succ) :=
        ⟨by simpa [k] using hlt, hlt₁⟩
      have hprop₁ := isGridWeights_on_Ioo hk_ioo h₁
      have hprop₂ := isGridWeights_on_Ioo hk_ioo h₂
      ext j
      by_cases hj1 : j = k.castSucc
      · rw [hj1, hprop₁.2.1, hprop₂.2.1]
      · by_cases hj2 : j = k.succ
        · rw [hj2, hprop₁.2.2, hprop₂.2.2]
        · rw [hprop₁.1 j hj1 hj2, hprop₂.1 j hj1 hj2]

/-- Existence and uniqueness of nonnegative `SOS2` barycentric weights for any
`x ∈ [g.minPoint, g.maxPoint]`. -/
theorem existsUnique_isGridWeights_of_mem_Icc {m : ℕ} (g : BreakpointGrid m) {x : ℝ}
    (hx : x ∈ Set.Icc g.minPoint g.maxPoint) :
    ∃! ξ : Fin (m + 1) → ℝ, IsGridWeights g x ξ := by
  rcases exists_isGridWeights_of_mem_Icc g hx with ⟨ξ, hξ⟩
  exact ⟨ξ, hξ, fun _ h₂ ↦ h₂.unique hξ⟩

namespace BreakpointGrid

/-- Canonical nonnegative `SOS2` barycentric weights representing `x ∈ [g.minPoint, g.maxPoint]` on
`g : BreakpointGrid m` (defaulting to `0` off `[g.minPoint, g.maxPoint]`). -/
noncomputable def gridWeights {m : ℕ} (g : BreakpointGrid m) (x : ℝ) : Fin (m + 1) → ℝ :=
  if hx : x ∈ Set.Icc g.minPoint g.maxPoint then
    Classical.choose (exists_isGridWeights_of_mem_Icc g hx)
  else 0

/-- Definitional equality for `BreakpointGrid.gridWeights`. -/
lemma gridWeights_def {m : ℕ} (g : BreakpointGrid m) (x : ℝ) :
    g.gridWeights x =
      if hx : x ∈ Set.Icc g.minPoint g.maxPoint then
        Classical.choose (exists_isGridWeights_of_mem_Icc g hx)
      else 0 :=
  by rfl

end BreakpointGrid

/-- For `x ∈ [g.minPoint, g.maxPoint]`, `g.gridWeights x` satisfies `IsGridWeights g x`. -/
theorem isGridWeights_gridWeights {m : ℕ} (g : BreakpointGrid m) {x : ℝ}
    (hx : x ∈ Set.Icc g.minPoint g.maxPoint) :
    IsGridWeights g x (g.gridWeights x) := by
  rw [BreakpointGrid.gridWeights_def, dite_eq_left hx]
  exact Classical.choose_spec (exists_isGridWeights_of_mem_Icc g hx)

/-- Uniqueness characterization: any `ξ` satisfying `IsGridWeights g x ξ` equals
`g.gridWeights x`. -/
theorem gridWeights_eq_of_isGridWeights {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) :
    g.gridWeights x = ξ :=
  (isGridWeights_gridWeights g hξ.mem_Icc).unique hξ

/-- At every breakpoint `g.point k`, `g.gridWeights (g.point k) = Pi.single k 1`. -/
@[simp]
theorem BreakpointGrid.gridWeights_point {m : ℕ} (g : BreakpointGrid m) (k : Fin (m + 1)) :
    g.gridWeights (g.point k) = Pi.single k 1 := by
  refine gridWeights_eq_of_isGridWeights ⟨fun j ↦ ?_, by simp, ?_, isSOS2_single k 1⟩
  · by_cases hj : j = k <;> simp [hj]
  · simp [Pi.single_apply]

/-- Explicit closed-form formula for `gridWeights` on any consecutive breakpoint interval
`[g.point k.castSucc, g.point k.succ]`. -/
theorem gridWeights_segment {m : ℕ} (g : BreakpointGrid (m + 1)) (k : Fin (m + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (g.point k.castSucc) (g.point k.succ)) :
    g.gridWeights x = fun j : Fin (m + 2) ↦
      (if j = k.castSucc then
        (g.point k.succ - x) / (g.point k.succ - g.point k.castSucc) else 0) +
      (if j = k.succ then
        (x - g.point k.castSucc) / (g.point k.succ - g.point k.castSucc) else 0) := by
  have hstep : 0 < g.point k.succ - g.point k.castSucc :=
    sub_pos.mpr (g.strictMono k.castSucc_lt_succ)
  have hne : g.point k.succ - g.point k.castSucc ≠ 0 := hstep.ne'
  refine gridWeights_eq_of_isGridWeights ⟨fun j ↦ ?_, ?_, ?_, isSOS2_pair_succ k _ _⟩
  · dsimp only
    split_ifs
    · exact add_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hstep.le)
        (div_nonneg (sub_nonneg.mpr hx.1) hstep.le)
    · exact add_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hstep.le) le_rfl
    · exact add_nonneg le_rfl (div_nonneg (sub_nonneg.mpr hx.1) hstep.le)
    · norm_num
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hne]
    ring
  · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    field_simp [hne]
    ring

/-- The barycentric weight map `x ↦ g.gridWeights x` is continuous on `[g.minPoint, g.maxPoint]`. -/
theorem continuousOn_gridWeights {m : ℕ} (g : BreakpointGrid m) :
    ContinuousOn g.gridWeights (Set.Icc g.minPoint g.maxPoint) := by
  rw [continuousOn_pi]
  intro j
  cases m with
  | zero =>
    have hconst : Set.EqOn (fun x ↦ g.gridWeights x j) (fun _ ↦ (1 : ℝ))
        (Set.Icc g.minPoint g.maxPoint) := by
      intro x hx
      have heq : x = g.point 0 :=
        le_antisymm (hx.2.trans_eq g.maxPoint_def) (g.minPoint_def.symm.trans_le hx.1)
      dsimp only
      rw [heq, BreakpointGrid.gridWeights_point]
      fin_cases j
      simp
    exact continuousOn_const.congr hconst
  | succ m =>
    let cell (k : Fin (m + 1)) : Set ℝ := Set.Icc (g.point k.castSucc) (g.point k.succ)
    have hcover : Set.Icc g.minPoint g.maxPoint ⊆ ⋃ k : Fin (m + 1), cell k := by
      intro x hx
      rw [Set.mem_iUnion]
      classical
      let s : Finset (Fin (m + 2)) := Finset.univ.filter fun i ↦ g.point i ≤ x
      have hs : s.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, g.minPoint_def.symm.trans_le hx.1⟩⟩
      let i₀ := s.max' hs
      by_cases hlast : (i₀ : ℕ) = m + 1
      · refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_, ?_⟩
        · have hle := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
          have hcs : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc ≤ i₀ :=
            Fin.le_def.mpr (by simp; omega)
          exact le_trans (g.strictMono.monotone hcs) hle
        · exact (hx.2.trans_eq g.maxPoint_def).trans_eq (congrArg g.point (Fin.ext (by simp)))
      · have hlt : (i₀ : ℕ) < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.isLt) hlast
        let k : Fin (m + 1) := ⟨i₀, hlt⟩
        refine ⟨k, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2, ?_⟩
        by_contra hlt'
        have hmem : k.succ ∈ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hlt').le⟩
        have hle' := Finset.le_max' s k.succ hmem
        have : (k.succ : ℕ) ≤ (i₀ : ℕ) := Fin.le_def.mp hle'
        simp [k] at this
    have hseg (k : Fin (m + 1)) : ContinuousOn (fun x ↦ g.gridWeights x j) (cell k) := by
      let f : ℝ → ℝ := fun x ↦
        (if j = k.castSucc then
          (g.point k.succ - x) / (g.point k.succ - g.point k.castSucc) else 0) +
        (if j = k.succ then
          (x - g.point k.castSucc) / (g.point k.succ - g.point k.castSucc) else 0)
      have hf : Continuous f := by
        dsimp [f]
        refine Continuous.add ?_ ?_ <;> split_ifs <;> fun_prop
      exact hf.continuousOn.congr fun x hx ↦ congrFun (gridWeights_segment g k hx) j
    have hbi : ContinuousOn (fun x ↦ g.gridWeights x j) (⋃ k : Fin (m + 1), cell k) :=
      (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) (fun k ↦ hseg k)
    exact hbi.mono hcover

/-- For any `SOS2` dominating vector `ζ : Fin (m + 2) → ℝ` with `ξ ≤ ζ` and
`IsGridWeights g x ξ`, `x` lies in `[g.point k.castSucc, g.point k.succ]` for some adjacent cell
`k : Fin (m + 1)`. -/
theorem IsGridWeights.mem_cell_of_le_sos2 {m : ℕ} {g : BreakpointGrid (m + 1)} {x : ℝ}
    {ξ ζ : Fin (m + 2) → ℝ} (hξ : IsGridWeights g x ξ) (hsos : IsSOS2 ζ) (hle : ξ ≤ ζ) :
    ∃ k : Fin (m + 1), x ∈ Set.Icc (g.point k.castSucc) (g.point k.succ) := by
  rcases hsos.exists_pair_lt with ⟨k, hk⟩
  refine ⟨k, ?_, ?_⟩
  · rw [← hξ.2.2.1]
    calc
      g.point k.castSucc = ∑ j : Fin (m + 2), ξ j * g.point k.castSucc := by
        rw [← Finset.sum_mul, hξ.2.1, one_mul]
      _ ≤ ∑ j : Fin (m + 2), ξ j * g.point j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hzj : ξ j = 0
        · simp [hzj]
        · have hζ : ζ j ≠ 0 := fun hz ↦ hzj (le_antisymm (hz ▸ hle j) (hξ.1 j))
          have hkcs_le : (k.castSucc : ℕ) ≤ (j : ℕ) := by
            rcases hk j hζ with h0 | h1 <;> simp only [Fin.val_castSucc] <;> omega
          exact mul_le_mul_of_nonneg_left (g.strictMono.monotone (Fin.le_def.mpr hkcs_le)) (hξ.1 j)
  · rw [← hξ.2.2.1]
    calc
      ∑ j : Fin (m + 2), ξ j * g.point j ≤ ∑ j : Fin (m + 2), ξ j * g.point k.succ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hzj : ξ j = 0
        · simp [hzj]
        · have hζ : ζ j ≠ 0 := fun hz ↦ hzj (le_antisymm (hz ▸ hle j) (hξ.1 j))
          have hj_le_succ : (j : ℕ) ≤ (k.succ : ℕ) := by
            rcases hk j hζ with h0 | h1 <;> simp only [Fin.val_succ] <;> omega
          exact mul_le_mul_of_nonneg_left
            (g.strictMono.monotone (Fin.le_def.mpr hj_le_succ)) (hξ.1 j)
      _ = g.point k.succ := by
        rw [← Finset.sum_mul, hξ.2.1, one_mul]

/-- The convex hull of the breakpoints of `g` equals the closed interval
`[g.minPoint, g.maxPoint]`. -/
theorem BreakpointGrid.convexHull_point_eq_Icc {m : ℕ} (g : BreakpointGrid m) :
    convexHull ℝ (Set.range g.point) = Set.Icc g.minPoint g.maxPoint := by
  refine subset_antisymm ?_ ?_
  · exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact g.point_mem_Icc k) (convex_Icc _ _)
  · intro x hx
    let ξ := g.gridWeights x
    have hξ := isGridWeights_gridWeights g hx
    have hmem : (Finset.univ : Finset (Fin (m + 1))).centerMass ξ g.point ∈
        convexHull ℝ (Set.range g.point) :=
      Finset.centerMass_mem_convexHull Finset.univ (fun k _ ↦ hξ.1 k)
        (by rw [hξ.2.1]; exact zero_lt_one) (fun k _ ↦ Set.mem_range_self k)
    have hsum1 : (∑ i : Fin (m + 1), ξ i) = 1 := hξ.2.1
    have hsum2 : (∑ i : Fin (m + 1), ξ i * g.point i) = x := hξ.2.2.1
    have hce : (Finset.univ : Finset (Fin (m + 1))).centerMass ξ g.point = x := by
      rw [Finset.centerMass, hsum1, inv_one, one_smul]
      simpa [smul_eq_mul] using hsum2
    rwa [hce] at hmem

end BreakpointGridSection

/-! ### 4. Non-vacuity witness -/

section Witnesses

/-- Concrete non-uniform `3`-breakpoint grid `[0, 1, 4]` verifying unique fractional `SOS2`
barycentric weights `![0, 2 / 3, 1 / 3]` and binary ceiling `![0, 1, 1]` at `x = 2`. -/
theorem exists_nontrivial_sos2_gridWeights_witness :
    ∃ (g : BreakpointGrid 2),
      g.gridWeights 2 = ![0, 2 / 3, 1 / 3] ∧
      ceilVec (g.gridWeights 2) = ![0, 1, 1] ∧
      IsBinaryVec (ceilVec (g.gridWeights 2)) ∧
      IsSOS2 (ceilVec (g.gridWeights 2)) := by
  let g : BreakpointGrid 2 :=
    { point := ![0, 1, 4]
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all }
  have hw : g.gridWeights 2 = ![0, 2 / 3, 1 / 3] := by
    refine gridWeights_eq_of_isGridWeights (isGridWeights_iff.mpr
      ⟨fun k ↦ by fin_cases k <;> norm_num, ?_, ?_, ?_⟩)
    · simp [Fin.sum_univ_three]; norm_num
    · simp [Fin.sum_univ_three, g]; norm_num
    · have hvec : (![0, 2 / 3, 1 / 3] : Fin 3 → ℝ) = fun j : Fin 3 ↦
          (if j = (1 : Fin 2).castSucc then (2 / 3 : ℝ) else 0) +
            (if j = (1 : Fin 2).succ then 1 / 3 else 0) := by
        ext j; fin_cases j <;> norm_num
      rw [hvec]
      exact isSOS2_pair_succ (1 : Fin 2) (2 / 3) (1 / 3)
  have hunit : IsUnitIntervalVec (g.gridWeights 2) := by
    rw [hw]; intro k; fin_cases k <;> simp <;> norm_num
  have hceil : ceilVec (g.gridWeights 2) = ![0, 1, 1] := by
    ext k
    rw [ceilVec_eq_ite_of_mem_Icc (hunit k), hw]
    fin_cases k <;> norm_num
  have hsos : IsSOS2 (g.gridWeights 2) :=
    (isGridWeights_iff.mp (isGridWeights_gridWeights g
      ⟨by simp [g, BreakpointGrid.minPoint_def],
       by simp [g, BreakpointGrid.maxPoint_def]; norm_num⟩)).2.2.2
  exact ⟨g, hw, hceil, isBinaryVec_ceilVec hunit, isSOS2_ceilVec hunit hsos⟩

end Witnesses

end Optimization.MultilinearInterp
