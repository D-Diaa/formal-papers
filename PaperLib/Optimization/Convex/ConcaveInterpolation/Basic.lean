/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Integer-Breakpoint Piecewise-Linear Concave Interpolation and SOS2 Adjacency

Integer-breakpoint piecewise-linear approximation of concave and strictly concave functions,
establishing secant dominance and automatic Special Ordered Sets of type 2 (SOS2) adjacency in
separable maximization problems:

1. **Breakpoint convex combinations and SOS2 adjacency (`PaperLib.Optimization.IsBreakpointCombo`,
   `PaperLib.Optimization.IsAdjacentWeights`)**: nonnegative weights `μ` on integer breakpoints
   `Finset.Icc a b` summing to `1` with barycenter `y`, together with the adjacency condition that
   all nonzero weights lie in `{k, k + 1}` for some `k ∈ [a, b]` (equivalently, at most two
   nonzero weights with pairwise distance at most `1`).
2. **Canonical interpolation cell, piecewise-linear interpolant, and secant lines
   (`PaperLib.Optimization.interpCell`, `PaperLib.Optimization.pwlInterp`,
   `PaperLib.Optimization.interpWeights`, `PaperLib.Optimization.secantLine`)**: exact
   interpolation at integer breakpoints, canonical adjacent weight realization, and concave
   lower-envelope inequality `pwlInterp f a b y ≤ f y`.
3. **Concave secant envelope and forced adjacency**: for concave `f`, `f j ≤ secantLine f k j` at
   all integer breakpoints (strict off `{k, k + 1}` under strict concavity), giving the global upper
   bound `∑ j ∈ Finset.Icc a b, μ j * f j ≤ pwlInterp f a b y` and forcing `IsAdjacentWeights`
   and exact equality `μ = interpWeights a b y` on `Finset.Icc a b` whenever equality holds under
   strict concavity.
4. **Separable multivariate extension (`PaperLib.Optimization.IsSepPwlFeasible`,
   `PaperLib.Optimization.sepPwlObj`)**: over any finite index type `ι` and arbitrary coupling
   constraint set `S : Set (ι → ℝ)`, replacing `μ i` by `interpWeights (a i) (b i) (y i)` preserves
   feasibility, enforces coordinatewise adjacency, and never decreases `sepPwlObj`; under
   coordinatewise strict concavity, every maximizer of `sepPwlObj` over `IsSepPwlFeasible`
   automatically satisfies `IsAdjacentWeights` on every coordinate.
5. **Logarithmic diminishing-returns specialization**: strict concavity of
   `y ↦ α + β * Real.log (y + c)` (`0 < β`) on `Set.Ioi (-c)` and `Set.Icc u v`, and
   coordinatewise logarithmic SOS2 adjacency.

## Main declarations

All public declarations below live in `namespace PaperLib.Optimization`:

- **Breakpoint combinations & adjacency**: `IsBreakpointCombo`,
  `isBreakpointCombo_def`, `isBreakpointCombo_iff`,
  `IsBreakpointCombo.nonneg`, `IsBreakpointCombo.sum_eq_one`,
  `IsBreakpointCombo.sum_mul_eq`, `IsBreakpointCombo.le`,
  `IsBreakpointCombo.mem_Icc`, `IsBreakpointCombo.le_one`,
  `IsBreakpointCombo.congr`, `IsBreakpointCombo.eq_one_of_eq`,
  `IsAdjacentWeights`, `isAdjacentWeights_def`,
  `isAdjacentWeights_iff`, `IsAdjacentWeights.le`,
  `IsAdjacentWeights.congr`, `IsAdjacentWeights.card_filter_le_two`,
  `IsAdjacentWeights.dist_le_one`,
  `isAdjacentWeights_iff_card_filter_le_two_and_dist`.
- **Interpolation & canonical weights**: `interpCell`, `interpCell_def`,
  `interpCell_self`, `le_interpCell`,
  `interpCell_le_sub_one`, `interpCell_le`,
  `interpCell_mem_Icc`, `interpCell_add_one_mem_Icc`,
  `secantLine`, `secantLine_def`, `secantLine_self`,
  `secantLine_add_one`, `sum_mul_secantLine_eq`,
  `pwlInterp`, `pwlInterp_def`, `pwlInterp_eq_secantLine`,
  `pwlInterp_self`, `pwlInterp_int_eq`,
  `pwlInterp_le_of_concaveOn`, `pwlInterp_lt_of_strictConcaveOn`,
  `interpWeights`, `interpWeights_def`, `interpWeights_self`,
  `interpWeights_succ`, `interpWeights_eq_zero_of_ne`,
  `interpWeights_isBreakpointCombo`, `exists_isBreakpointCombo_iff`,
  `interpWeights_isAdjacentWeights`, `sum_interpWeights_mul_eq_pwlInterp`.
- **Concave secant envelope**: `le_secantLine_of_concaveOn`,
  `lt_secantLine_of_strictConcaveOn`, `sum_mul_le_pwlInterp_of_concaveOn`,
  `eqOn_interpWeights_of_sum_mul_eq_of_strictConcaveOn`,
  `isAdjacentWeights_of_sum_mul_eq_of_strictConcaveOn`,
  `sum_mul_lt_pwlInterp_of_not_isAdjacentWeights`.
- **Separable multivariate optimization**: `IsSepPwlFeasible`,
  `isSepPwlFeasible_def`, `isSepPwlFeasible_iff`,
  `IsSepPwlFeasible.mem`, `IsSepPwlFeasible.combo`,
  `IsSepPwlFeasible.interpWeights`, `sepPwlObj`,
  `sepPwlObj_def`, `sepPwlObj_interpWeights`,
  `sepPwlObj_le_interpWeights_of_concaveOn`,
  `exists_isAdjacentWeights_sepPwl_of_concaveOn`,
  `isAdjacentWeights_of_isMaxOn_sepPwl_add_of_strictConcaveOn`,
  `isAdjacentWeights_of_isMaxOn_sepPwl_of_strictConcaveOn`,
  `eqOn_interpWeights_of_isMaxOn_sepPwl_of_strictConcaveOn`.
- **Logarithmic specialization**: `strictConcaveOn_affineLog`,
  `strictConcaveOn_affineLog_Icc`,
  `isAdjacentWeights_of_isMaxOn_sepPwl_affineLog`.
-/

public section

namespace PaperLib.Optimization

private lemma sum_Icc_eq_add_pair {a b k : ℤ} (hk : k ∈ Finset.Icc a b)
    (hk1 : k + 1 ∈ Finset.Icc a b) (g : ℤ → ℝ)
    (hg : ∀ j ∈ Finset.Icc a b, j ≠ k → j ≠ k + 1 → g j = 0) :
    ∑ j ∈ Finset.Icc a b, g j = g k + g (k + 1) := by
  have hne : k + 1 ≠ k := by omega
  have hk1' : k + 1 ∈ (Finset.Icc a b).erase k := Finset.mem_erase.mpr ⟨hne, hk1⟩
  rw [← Finset.add_sum_erase _ g hk, ← Finset.add_sum_erase _ g hk1']
  have hrest : ∑ j ∈ ((Finset.Icc a b).erase k).erase (k + 1), g j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
    have hj0 : j ∈ (Finset.Icc a b).erase k := (Finset.mem_erase.mp hj).2
    exact hg j (Finset.mem_erase.mp hj0).2 (Finset.mem_erase.mp hj0).1 hj1
  rw [hrest, add_zero]

/-! ### Breakpoint convex combinations and SOS2 adjacency -/

section BreakpointComboAndAdjacent

/-- Breakpoint convex-combination predicate on `[a, b] ∩ ℤ`: weights `μ` are nonnegative on
`Finset.Icc a b`, sum to `1`, and satisfy the barycenter identity
`∑ j ∈ Finset.Icc a b, (j : ℝ) * μ j = y`. -/
def IsBreakpointCombo (a b : ℤ) (y : ℝ) (μ : ℤ → ℝ) : Prop :=
  (∀ j ∈ Finset.Icc a b, 0 ≤ μ j) ∧
    ∑ j ∈ Finset.Icc a b, μ j = 1 ∧
    ∑ j ∈ Finset.Icc a b, (j : ℝ) * μ j = y

/-- Definitional unfolding equality for `IsBreakpointCombo`. -/
theorem isBreakpointCombo_def (a b : ℤ) (y : ℝ) (μ : ℤ → ℝ) :
    IsBreakpointCombo a b y μ =
      ((∀ j ∈ Finset.Icc a b, 0 ≤ μ j) ∧
        ∑ j ∈ Finset.Icc a b, μ j = 1 ∧
        ∑ j ∈ Finset.Icc a b, (j : ℝ) * μ j = y) := by rfl

/-- Logical equivalence unfolding `IsBreakpointCombo`. -/
theorem isBreakpointCombo_iff (a b : ℤ) (y : ℝ) (μ : ℤ → ℝ) :
    IsBreakpointCombo a b y μ ↔
      (∀ j ∈ Finset.Icc a b, 0 ≤ μ j) ∧
        ∑ j ∈ Finset.Icc a b, μ j = 1 ∧
        ∑ j ∈ Finset.Icc a b, (j : ℝ) * μ j = y := Iff.rfl

/-- Every breakpoint weight in `IsBreakpointCombo a b y μ` is nonnegative on `Finset.Icc a b`. -/
theorem IsBreakpointCombo.nonneg {a b : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (h : IsBreakpointCombo a b y μ) {j : ℤ} (hj : j ∈ Finset.Icc a b) : 0 ≤ μ j := h.1 j hj

/-- The weights in `IsBreakpointCombo a b y μ` sum to `1` over `Finset.Icc a b`. -/
theorem IsBreakpointCombo.sum_eq_one {a b : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (h : IsBreakpointCombo a b y μ) : ∑ j ∈ Finset.Icc a b, μ j = 1 := h.2.1

/-- The weighted breakpoint sum in `IsBreakpointCombo a b y μ` equals `y`. -/
theorem IsBreakpointCombo.sum_mul_eq {a b : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (h : IsBreakpointCombo a b y μ) : ∑ j ∈ Finset.Icc a b, (j : ℝ) * μ j = y := h.2.2

/-- Existence of a breakpoint convex combination forces `a ≤ b`. -/
theorem IsBreakpointCombo.le {a b : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (h : IsBreakpointCombo a b y μ) : a ≤ b := by
  by_contra hba
  have hsum := h.sum_eq_one
  rw [Finset.Icc_eq_empty hba, Finset.sum_empty] at hsum
  norm_num at hsum

/-- Any barycenter `y` realized by `IsBreakpointCombo a b y μ` lies in `Set.Icc (a : ℝ) b`. -/
theorem IsBreakpointCombo.mem_Icc {a b : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (h : IsBreakpointCombo a b y μ) : y ∈ Set.Icc (a : ℝ) b := by
  have hlo : (a : ℝ) ≤ y := by
    calc (a : ℝ) = (a : ℝ) * ∑ j ∈ Finset.Icc a b, μ j := by rw [h.sum_eq_one, mul_one]
      _ = ∑ j ∈ Finset.Icc a b, (a : ℝ) * μ j := Finset.mul_sum ..
      _ ≤ ∑ j ∈ Finset.Icc a b, (j : ℝ) * μ j :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_right (Int.cast_le.mpr (Finset.mem_Icc.mp hj).1) (h.nonneg hj)
      _ = y := h.sum_mul_eq
  have hhi : y ≤ (b : ℝ) := by
    calc y = ∑ j ∈ Finset.Icc a b, (j : ℝ) * μ j := h.sum_mul_eq.symm
      _ ≤ ∑ j ∈ Finset.Icc a b, (b : ℝ) * μ j :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_right (Int.cast_le.mpr (Finset.mem_Icc.mp hj).2) (h.nonneg hj)
      _ = (b : ℝ) * ∑ j ∈ Finset.Icc a b, μ j := (Finset.mul_sum ..).symm
      _ = (b : ℝ) := by rw [h.sum_eq_one, mul_one]
  exact ⟨hlo, hhi⟩

/-- Every breakpoint weight in `IsBreakpointCombo a b y μ` is at most `1`. -/
theorem IsBreakpointCombo.le_one {a b : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (h : IsBreakpointCombo a b y μ) {j : ℤ} (hj : j ∈ Finset.Icc a b) : μ j ≤ 1 := by
  calc μ j ≤ ∑ l ∈ Finset.Icc a b, μ l := Finset.single_le_sum (fun l hl ↦ h.nonneg hl) hj
    _ = 1 := h.sum_eq_one

/-- Congruence: `IsBreakpointCombo a b y μ` depends on `μ` only through `Finset.Icc a b`. -/
theorem IsBreakpointCombo.congr {a b : ℤ} {y : ℝ} {μ₁ μ₂ : ℤ → ℝ}
    (h : ∀ j ∈ Finset.Icc a b, μ₁ j = μ₂ j) :
    IsBreakpointCombo a b y μ₁ ↔ IsBreakpointCombo a b y μ₂ := by
  simp only [isBreakpointCombo_iff]
  refine and_congr (forall₂_congr fun j hj ↦ by rw [h j hj]) (and_congr ?_ ?_)
  · rw [Finset.sum_congr rfl h]
  · rw [Finset.sum_congr rfl fun j hj ↦ by rw [h j hj]]

/-- On a degenerate interval `[a, a]`, any `IsBreakpointCombo a a y μ` forces `μ a = 1` and
`y = a`. -/
theorem IsBreakpointCombo.eq_one_of_eq {a : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (h : IsBreakpointCombo a a y μ) : μ a = 1 ∧ y = a := by
  have h1 := h.sum_eq_one
  have h2 := h.sum_mul_eq
  rw [Finset.Icc_self, Finset.sum_singleton] at h1 h2
  exact ⟨h1, by rw [← h2, h1, mul_one]⟩

/-- SOS2 adjacency predicate on `[a, b] ∩ ℤ`: there exists a cell index `k ∈ [a, b]` such that
every nonzero weight `μ j ≠ 0` on `Finset.Icc a b` satisfies `j = k` or `j = k + 1`. -/
def IsAdjacentWeights (a b : ℤ) (μ : ℤ → ℝ) : Prop :=
  ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ ∀ j ∈ Finset.Icc a b, μ j ≠ 0 → j = k ∨ j = k + 1

/-- Definitional unfolding equality for `IsAdjacentWeights`. -/
theorem isAdjacentWeights_def (a b : ℤ) (μ : ℤ → ℝ) :
    IsAdjacentWeights a b μ =
      (∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ ∀ j ∈ Finset.Icc a b, μ j ≠ 0 → j = k ∨ j = k + 1) := by rfl

/-- Logical equivalence unfolding `IsAdjacentWeights`. -/
theorem isAdjacentWeights_iff (a b : ℤ) (μ : ℤ → ℝ) :
    IsAdjacentWeights a b μ ↔
      ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ ∀ j ∈ Finset.Icc a b, μ j ≠ 0 → j = k ∨ j = k + 1 := Iff.rfl

/-- Adjacency on `[a, b]` implies `a ≤ b`. -/
theorem IsAdjacentWeights.le {a b : ℤ} {μ : ℤ → ℝ} (h : IsAdjacentWeights a b μ) : a ≤ b := by
  obtain ⟨k, hak, hkb, _⟩ := h
  exact le_trans hak hkb

/-- Congruence: `IsAdjacentWeights a b μ` depends on `μ` only through `Finset.Icc a b`. -/
theorem IsAdjacentWeights.congr {a b : ℤ} {μ₁ μ₂ : ℤ → ℝ}
    (h : ∀ j ∈ Finset.Icc a b, μ₁ j = μ₂ j) :
    IsAdjacentWeights a b μ₁ ↔ IsAdjacentWeights a b μ₂ := by
  simp only [isAdjacentWeights_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun j hj ↦ by rw [h j hj]

/-- Any adjacent weight vector has at most two nonzero coordinates on `Finset.Icc a b`. -/
theorem IsAdjacentWeights.card_filter_le_two {a b : ℤ} {μ : ℤ → ℝ}
    (h : IsAdjacentWeights a b μ) :
    ((Finset.Icc a b).filter (fun j ↦ μ j ≠ 0)).card ≤ 2 := by
  obtain ⟨k, _, _, hk⟩ := h
  have hsub : (Finset.Icc a b).filter (fun j ↦ μ j ≠ 0) ⊆ {k, k + 1} := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjIcc, hjnz⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using hk j hjIcc hjnz
  exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

/-- Any two nonzero coordinates on `Finset.Icc a b` of an adjacent weight vector lie at distance
at most `1`. -/
theorem IsAdjacentWeights.dist_le_one {a b : ℤ} {μ : ℤ → ℝ}
    (h : IsAdjacentWeights a b μ) {j l : ℤ} (hj : j ∈ Finset.Icc a b)
    (hl : l ∈ Finset.Icc a b) (hμj : μ j ≠ 0) (hμl : μ l ≠ 0) : |j - l| ≤ 1 := by
  obtain ⟨k, _, _, hk⟩ := h
  rcases hk j hj hμj with rfl | rfl <;> rcases hk l hl hμl with rfl | rfl <;> simp

/-- SOS2 cardinality-and-distance characterization: `IsAdjacentWeights a b μ` holds if and only
if `a ≤ b`, at most two weights in `Finset.Icc a b` are nonzero, and every pair of nonzero
weights in `Finset.Icc a b` lies at integer distance at most `1`. -/
theorem isAdjacentWeights_iff_card_filter_le_two_and_dist (a b : ℤ) (μ : ℤ → ℝ) :
    IsAdjacentWeights a b μ ↔
      a ≤ b ∧ ((Finset.Icc a b).filter (fun j ↦ μ j ≠ 0)).card ≤ 2 ∧
        ∀ j ∈ Finset.Icc a b, ∀ l ∈ Finset.Icc a b, μ j ≠ 0 → μ l ≠ 0 → |j - l| ≤ 1 := by
  constructor
  · intro h
    exact ⟨h.le, h.card_filter_le_two, fun j hj l hl hμj hμl ↦ h.dist_le_one hj hl hμj hμl⟩
  · rintro ⟨hab, _, hdist⟩
    let S := (Finset.Icc a b).filter (fun j ↦ μ j ≠ 0)
    by_cases hne : S.Nonempty
    · let k := S.min' hne
      have hkS : k ∈ S := Finset.min'_mem S hne
      have hkIcc : k ∈ Finset.Icc a b := (Finset.mem_filter.mp hkS).1
      refine ⟨k, (Finset.mem_Icc.mp hkIcc).1, (Finset.mem_Icc.mp hkIcc).2, fun j hj hμj ↦ ?_⟩
      have hkj : k ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨hj, hμj⟩)
      have hjk : |j - k| ≤ 1 := hdist j hj k hkIcc hμj (Finset.mem_filter.mp hkS).2
      rw [abs_le] at hjk; omega
    · refine ⟨a, le_rfl, hab, fun j hj hμj ↦
        False.elim (hne ⟨j, Finset.mem_filter.mpr ⟨hj, hμj⟩⟩)⟩

end BreakpointComboAndAdjacent

/-! ### Canonical interpolation cell, piecewise-linear interpolant, and weights -/

section PwlInterpolation

/-- Canonical active left-endpoint cell index `max a (min (b - 1) ⌊y⌋)` for piecewise-linear
interpolation on `[a, b]`. Equals `⌊y⌋` on `[a, b)` and `b - 1` at `y = b` when `a < b`. -/
noncomputable def interpCell (a b : ℤ) (y : ℝ) : ℤ :=
  max a (min (b - 1) ⌊y⌋)

/-- Definitional unfolding equality for `interpCell`. -/
theorem interpCell_def (a b : ℤ) (y : ℝ) :
    interpCell a b y = max a (min (b - 1) ⌊y⌋) := by rfl

/-- On a singleton interval `[a, a]`, `interpCell a a y = a`. -/
@[simp, grind =]
theorem interpCell_self (a : ℤ) (y : ℝ) : interpCell a a y = a := by
  rw [interpCell, max_eq_left]
  exact le_trans (min_le_left _ _) (by omega)

/-- The canonical cell index always satisfies `a ≤ interpCell a b y`. -/
theorem le_interpCell (a b : ℤ) (y : ℝ) : a ≤ interpCell a b y :=
  le_max_left _ _

/-- Whenever `a < b`, the canonical cell index satisfies `interpCell a b y ≤ b - 1`. -/
theorem interpCell_le_sub_one {a b : ℤ} (hab : a < b) (y : ℝ) : interpCell a b y ≤ b - 1 :=
  max_le (by omega) (min_le_left _ _)

/-- Whenever `a ≤ b`, the canonical cell index satisfies `interpCell a b y ≤ b`. -/
theorem interpCell_le {a b : ℤ} (hab : a ≤ b) (y : ℝ) : interpCell a b y ≤ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · exact le_trans (interpCell_le_sub_one hlt y) (by omega)

/-- Whenever `a ≤ b`, `interpCell a b y` belongs to `Finset.Icc a b`. -/
theorem interpCell_mem_Icc {a b : ℤ} (hab : a ≤ b) (y : ℝ) :
    interpCell a b y ∈ Finset.Icc a b :=
  Finset.mem_Icc.mpr ⟨le_interpCell a b y, interpCell_le hab y⟩

/-- Whenever `a < b`, `interpCell a b y + 1` belongs to `Finset.Icc a b`. -/
theorem interpCell_add_one_mem_Icc {a b : ℤ} (hab : a < b) (y : ℝ) :
    interpCell a b y + 1 ∈ Finset.Icc a b :=
  Finset.mem_Icc.mpr ⟨by have := le_interpCell a b y; omega,
    by have := interpCell_le_sub_one hab y; omega⟩

/-- On the half-open interval `[a, b)`, `interpCell a b y = ⌊y⌋`. -/
theorem interpCell_eq_floor {a b : ℤ} {y : ℝ} (ha : (a : ℝ) ≤ y) (hb : y < b) :
    interpCell a b y = ⌊y⌋ := by
  have hfl_lt : ⌊y⌋ < b := Int.cast_lt.mp (lt_of_le_of_lt (Int.floor_le y) hb)
  have hle : a ≤ ⌊y⌋ := Int.le_floor.mpr ha
  rw [interpCell, min_eq_right (by omega), max_eq_right hle]

/-- At the right endpoint `y = b` with `a < b`, `interpCell a b b = b - 1`. -/
theorem interpCell_eq_sub_one {a b : ℤ} (hab : a < b) : interpCell a b (b : ℝ) = b - 1 := by
  rw [interpCell, Int.floor_intCast, min_eq_left (by omega), max_eq_right (by omega)]

/-- For any `y ∈ Set.Icc (a : ℝ) b`, `y` lies in `[interpCell a b y, interpCell a b y + 1]`. -/
theorem interpCell_le_and_le_add_one {a b : ℤ} {y : ℝ} (hy : y ∈ Set.Icc (a : ℝ) b) :
    (interpCell a b y : ℝ) ≤ y ∧ y ≤ (interpCell a b y : ℝ) + 1 := by
  have hab : a ≤ b := Int.cast_le.mp (le_trans hy.1 hy.2)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hya : y = a := le_antisymm hy.2 hy.1
    rw [hya, interpCell_self]
    exact ⟨le_rfl, by linarith⟩
  · rcases lt_or_eq_of_le hy.2 with hyb | rfl
    · rw [interpCell_eq_floor hy.1 hyb]
      exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
    · rw [interpCell_eq_sub_one hlt, Int.cast_sub, Int.cast_one]
      exact ⟨by linarith, by linarith⟩

/-- Affine secant line passing through `(k, f k)` and `(k + 1, f ((k : ℝ) + 1))`. -/
def secantLine (f : ℝ → ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  f k + (f ((k : ℝ) + 1) - f k) * (t - k)

/-- Definitional unfolding equality for `secantLine`. -/
theorem secantLine_def (f : ℝ → ℝ) (k : ℤ) (t : ℝ) :
    secantLine f k t = f k + (f ((k : ℝ) + 1) - f k) * (t - k) := by rfl

/-- Exact interpolation of `secantLine f k` at the left endpoint `k`. -/
@[simp, grind =]
theorem secantLine_self (f : ℝ → ℝ) (k : ℤ) : secantLine f k k = f k := by
  simp [secantLine]

/-- Exact interpolation of `secantLine f k` at the right endpoint `k + 1`. -/
@[simp, grind =]
theorem secantLine_add_one (f : ℝ → ℝ) (k : ℤ) :
    secantLine f k ((k : ℝ) + 1) = f ((k : ℝ) + 1) := by
  simp [secantLine]

/-- Evaluating any breakpoint convex combination against the affine secant line `secantLine f k`
yields `secantLine f k y`. -/
theorem sum_mul_secantLine_eq {f : ℝ → ℝ} {a b : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (hμ : IsBreakpointCombo a b y μ) (k : ℤ) :
    ∑ j ∈ Finset.Icc a b, μ j * secantLine f k j = secantLine f k y := by
  simp only [secantLine]
  have hsplit : ∀ j ∈ Finset.Icc a b,
      μ j * (f k + (f ((k : ℝ) + 1) - f k) * ((j : ℝ) - k)) =
        f k * μ j + (f ((k : ℝ) + 1) - f k) * ((j : ℝ) * μ j - (k : ℝ) * μ j) := fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hμ.sum_eq_one, hμ.sum_mul_eq]
  ring

/-- Continuous piecewise-linear interpolant of `f` on integer breakpoints `[a, b] ∩ ℤ`. -/
noncomputable def pwlInterp (f : ℝ → ℝ) (a b : ℤ) (y : ℝ) : ℝ :=
  let k := interpCell a b y
  (1 - (y - k)) * f k + (y - k) * f ((k : ℝ) + 1)

/-- Definitional unfolding equality for `pwlInterp`. -/
theorem pwlInterp_def (f : ℝ → ℝ) (a b : ℤ) (y : ℝ) :
    pwlInterp f a b y =
      let k := interpCell a b y
      (1 - (y - k)) * f k + (y - k) * f ((k : ℝ) + 1) := by rfl

/-- `pwlInterp f a b y` coincides with the active cell's secant line evaluated at `y`. -/
theorem pwlInterp_eq_secantLine (f : ℝ → ℝ) (a b : ℤ) (y : ℝ) :
    pwlInterp f a b y = secantLine f (interpCell a b y) y := by
  simp only [pwlInterp, secantLine]
  ring

/-- On a singleton interval `[a, a]`, `pwlInterp f a a a = f a`. -/
@[simp, grind =]
theorem pwlInterp_self (f : ℝ → ℝ) (a : ℤ) : pwlInterp f a a (a : ℝ) = f a := by
  simp [pwlInterp]

/-- Exact agreement of `pwlInterp f a b` with `f` at every integer breakpoint `m ∈ Finset.Icc a b`.
-/
theorem pwlInterp_int_eq {f : ℝ → ℝ} {a b m : ℤ} (hm : m ∈ Finset.Icc a b) :
    pwlInterp f a b (m : ℝ) = f m := by
  rcases Finset.mem_Icc.mp hm with ⟨ham, hmb⟩
  rcases eq_or_lt_of_le (le_trans ham hmb) with rfl | hlt
  · have hma : m = a := le_antisymm hmb ham
    rw [hma, pwlInterp_self]
  · rcases lt_or_eq_of_le hmb with hm_lt | rfl
    · rw [pwlInterp, interpCell_eq_floor (Int.cast_le.mpr ham) (Int.cast_lt.mpr hm_lt)]
      simp
    · rw [pwlInterp, interpCell_eq_sub_one hlt]
      simp only [Int.cast_sub, Int.cast_one]
      ring_nf

private lemma interpCell_endpoints_mem {a b : ℤ} (hlt : a < b) (y : ℝ) :
    (interpCell a b y : ℝ) ∈ Set.Icc (a : ℝ) b ∧
      (interpCell a b y : ℝ) + 1 ∈ Set.Icc (a : ℝ) b := by
  have hkIcc := interpCell_mem_Icc hlt.le y
  have hk1Icc := interpCell_add_one_mem_Icc hlt y
  exact ⟨⟨Int.cast_le.mpr (Finset.mem_Icc.mp hkIcc).1,
      Int.cast_le.mpr (Finset.mem_Icc.mp hkIcc).2⟩,
    ⟨by exact_mod_cast (Finset.mem_Icc.mp hk1Icc).1,
      by exact_mod_cast (Finset.mem_Icc.mp hk1Icc).2⟩⟩

/-- For a concave function `f` on `Set.Icc (a : ℝ) b`, its piecewise-linear interpolant lies at or
below `f` everywhere on `[a, b]`. -/
theorem pwlInterp_le_of_concaveOn {f : ℝ → ℝ} {a b : ℤ} {y : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc (a : ℝ) b) f) (hy : y ∈ Set.Icc (a : ℝ) b) :
    pwlInterp f a b y ≤ f y := by
  have hab : a ≤ b := Int.cast_le.mp (le_trans hy.1 hy.2)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [le_antisymm hy.2 hy.1, pwlInterp_self]
  · have hcell := interpCell_le_and_le_add_one hy
    obtain ⟨hk_mem, hk1_mem⟩ := interpCell_endpoints_mem hlt y
    let k := interpCell a b y
    have hconc := hf.2 hk_mem hk1_mem (sub_nonneg.mpr (sub_le_iff_le_add'.mpr hcell.2))
      (sub_nonneg.mpr hcell.1) (by ring)
    simp only [smul_eq_mul] at hconc
    rw [show (1 - (y - (k : ℝ))) * (k : ℝ) + (y - (k : ℝ)) * ((k : ℝ) + 1) = y by ring] at hconc
    exact hconc

/-- For a strictly concave function `f` on `Set.Icc (a : ℝ) b`, its piecewise-linear interpolant
is strictly below `f y` at every non-integral point `y ∈ Set.Icc (a : ℝ) b`. -/
theorem pwlInterp_lt_of_strictConcaveOn {f : ℝ → ℝ} {a b : ℤ} {y : ℝ}
    (hf : StrictConcaveOn ℝ (Set.Icc (a : ℝ) b) f) (hy : y ∈ Set.Icc (a : ℝ) b)
    (hnonint : ∀ m : ℤ, y ≠ m) :
    pwlInterp f a b y < f y := by
  have hab : a ≤ b := Int.cast_le.mp (le_trans hy.1 hy.2)
  have hlt : a < b := lt_of_le_of_ne hab fun heq ↦
    hnonint a (le_antisymm (by subst heq; exact hy.2) hy.1)
  have hcell := interpCell_le_and_le_add_one hy
  obtain ⟨hk_mem, hk1_mem⟩ := interpCell_endpoints_mem hlt y
  let k := interpCell a b y
  have hne2 : y ≠ (k : ℝ) + 1 := by
    have h := hnonint (k + 1)
    rwa [Int.cast_add, Int.cast_one] at h
  have ht0 : 0 < y - (k : ℝ) := sub_pos.mpr (lt_of_le_of_ne hcell.1 (hnonint k).symm)
  have hs0 : 0 < 1 - (y - (k : ℝ)) := by linarith [lt_of_le_of_ne hcell.2 hne2]
  have hconc := hf.2 hk_mem hk1_mem (by linarith) hs0 ht0 (by ring)
  simp only [smul_eq_mul] at hconc
  rw [show (1 - (y - (k : ℝ))) * (k : ℝ) + (y - (k : ℝ)) * ((k : ℝ) + 1) = y by ring] at hconc
  exact hconc

/-- Canonical adjacent breakpoint weights `interpWeights a b y : ℤ → ℝ` realizing `y` on
`{k, k + 1}` where `k = interpCell a b y`. -/
noncomputable def interpWeights (a b : ℤ) (y : ℝ) (j : ℤ) : ℝ :=
  let k := interpCell a b y
  if j = k then 1 - (y - k) else if j = k + 1 then y - k else 0

/-- Definitional unfolding equality for `interpWeights`. -/
theorem interpWeights_def (a b : ℤ) (y : ℝ) (j : ℤ) :
    interpWeights a b y j =
      let k := interpCell a b y
      if j = k then 1 - (y - k) else if j = k + 1 then y - k else 0 := by rfl

/-- Evaluation of `interpWeights` at the active left cell endpoint `interpCell a b y`. -/
@[simp, grind =]
theorem interpWeights_self (a b : ℤ) (y : ℝ) :
    interpWeights a b y (interpCell a b y) = 1 - (y - interpCell a b y) := by
  simp [interpWeights]

/-- Evaluation of `interpWeights` at the active right cell endpoint `interpCell a b y + 1`. -/
@[simp, grind =]
theorem interpWeights_succ (a b : ℤ) (y : ℝ) :
    interpWeights a b y (interpCell a b y + 1) = y - interpCell a b y := by
  have hne : interpCell a b y + 1 ≠ interpCell a b y := by omega
  simp [interpWeights, hne]

/-- `interpWeights a b y` vanishes outside `{interpCell a b y, interpCell a b y + 1}`. -/
@[simp]
theorem interpWeights_eq_zero_of_ne {a b : ℤ} {y : ℝ} {j : ℤ}
    (h1 : j ≠ interpCell a b y) (h2 : j ≠ interpCell a b y + 1) :
    interpWeights a b y j = 0 := by
  simp [interpWeights, h1, h2]

/-- Canonical interpolation weights `interpWeights a b y` form a valid `IsBreakpointCombo` for
any `y ∈ Set.Icc (a : ℝ) b`. -/
theorem interpWeights_isBreakpointCombo {a b : ℤ} {y : ℝ} (hy : y ∈ Set.Icc (a : ℝ) b) :
    IsBreakpointCombo a b y (interpWeights a b y) := by
  have hab : a ≤ b := Int.cast_le.mp (le_trans hy.1 hy.2)
  have hcell := interpCell_le_and_le_add_one hy
  let k := interpCell a b y
  have hnonneg : ∀ j ∈ Finset.Icc a b, 0 ≤ interpWeights a b y j := by
    intro j _
    by_cases h1 : j = k
    · rw [h1, interpWeights_self]; linarith
    · by_cases h2 : j = k + 1
      · rw [h2, interpWeights_succ]; linarith
      · rw [interpWeights_eq_zero_of_ne h1 h2]
  refine ⟨hnonneg, ?_, ?_⟩
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · have hya : y = a := le_antisymm hy.2 hy.1
      rw [Finset.Icc_self, Finset.sum_singleton, hya]
      simp [interpWeights]
    · rw [sum_Icc_eq_add_pair (interpCell_mem_Icc hab y) (interpCell_add_one_mem_Icc hlt y)
        (interpWeights a b y) (fun j _ h1 h2 ↦ interpWeights_eq_zero_of_ne h1 h2),
        interpWeights_self, interpWeights_succ]
      ring
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · have hya : y = a := le_antisymm hy.2 hy.1
      rw [Finset.Icc_self, Finset.sum_singleton, hya]
      simp [interpWeights]
    · rw [sum_Icc_eq_add_pair (interpCell_mem_Icc hab y) (interpCell_add_one_mem_Icc hlt y)
        (fun j ↦ (j : ℝ) * interpWeights a b y j)
        (fun j _ h1 h2 ↦ by rw [interpWeights_eq_zero_of_ne h1 h2, mul_zero]),
        interpWeights_self, interpWeights_succ, Int.cast_add, Int.cast_one]
      ring

/-- Exact feasibility characterization for breakpoint convex combinations: `y` admits a
`IsBreakpointCombo a b y μ` if and only if `y ∈ Set.Icc (a : ℝ) b`. -/
theorem exists_isBreakpointCombo_iff (a b : ℤ) (y : ℝ) :
    (∃ μ, IsBreakpointCombo a b y μ) ↔ y ∈ Set.Icc (a : ℝ) b :=
  ⟨fun ⟨_, hμ⟩ ↦ hμ.mem_Icc, fun hy ↦ ⟨interpWeights a b y, interpWeights_isBreakpointCombo hy⟩⟩

/-- Canonical interpolation weights always satisfy `IsAdjacentWeights` whenever `a ≤ b`. -/
theorem interpWeights_isAdjacentWeights {a b : ℤ} (hab : a ≤ b) (y : ℝ) :
    IsAdjacentWeights a b (interpWeights a b y) :=
  ⟨interpCell a b y, le_interpCell a b y, interpCell_le hab y, fun j _ hj ↦ by
    by_contra hnone
    push Not at hnone
    exact hj (interpWeights_eq_zero_of_ne hnone.1 hnone.2)⟩

/-- Evaluating the piecewise-linear objective against `interpWeights a b y` recovers
`pwlInterp f a b y` for any `y ∈ Set.Icc (a : ℝ) b`. -/
theorem sum_interpWeights_mul_eq_pwlInterp (f : ℝ → ℝ) {a b : ℤ} {y : ℝ}
    (hy : y ∈ Set.Icc (a : ℝ) b) :
    ∑ j ∈ Finset.Icc a b, interpWeights a b y j * f j = pwlInterp f a b y := by
  have hab : a ≤ b := Int.cast_le.mp (le_trans hy.1 hy.2)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hya : y = a := le_antisymm hy.2 hy.1
    rw [Finset.Icc_self, Finset.sum_singleton, hya, pwlInterp_self]
    simp [interpWeights]
  · rw [sum_Icc_eq_add_pair (interpCell_mem_Icc hab y) (interpCell_add_one_mem_Icc hlt y)
      (fun j ↦ interpWeights a b y j * f j)
      (fun j _ h1 h2 ↦ by rw [interpWeights_eq_zero_of_ne h1 h2, zero_mul]),
      interpWeights_self, interpWeights_succ, pwlInterp, Int.cast_add, Int.cast_one]

end PwlInterpolation

/-! ### Concave secant envelope and forced SOS2 adjacency -/

section ConcaveSecantEnvelope

/-- Secant-line dominance for concave functions: if `f` is concave on `s` and `k, k + 1, j ∈ s`,
then `f j ≤ secantLine f k j`. -/
theorem le_secantLine_of_concaveOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f)
    {k j : ℤ} (hk : (k : ℝ) ∈ s) (hk1 : (k : ℝ) + 1 ∈ s) (hj : (j : ℝ) ∈ s) :
    f j ≤ secantLine f k j := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have h1 : (j : ℝ) < (k : ℝ) := Int.cast_lt.mpr hjk
    have hsl := hf.slope_anti_adjacent hj hk1 h1 (lt_add_one (k : ℝ))
    rw [show (k : ℝ) + 1 - k = 1 by ring, div_one, le_div_iff₀ (sub_pos.mpr h1)] at hsl
    rw [secantLine]; linarith
  · simp
  · rcases eq_or_lt_of_le (show k + 1 ≤ j from hkj) with rfl | hlt
    · simp
    · have h2 : (k : ℝ) + 1 < (j : ℝ) := by exact_mod_cast hlt
      have hsl := hf.slope_anti_adjacent hk hj (lt_add_one (k : ℝ)) h2
      rw [show (k : ℝ) + 1 - k = 1 by ring, div_one, div_le_iff₀ (sub_pos.mpr h2)] at hsl
      rw [secantLine]; linarith

/-- Strict secant-line dominance off `{k, k + 1}` for strictly concave functions: if `f` is
strictly concave on `s` and `j ∉ {k, k + 1}`, then `f j < secantLine f k j`. -/
theorem lt_secantLine_of_strictConcaveOn {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ s f)
    {k j : ℤ} (hk : (k : ℝ) ∈ s) (hk1 : (k : ℝ) + 1 ∈ s) (hj : (j : ℝ) ∈ s)
    (hjk : j ≠ k) (hjk1 : j ≠ k + 1) :
    f j < secantLine f k j := by
  rcases show j < k ∨ k + 1 < j by omega with hlt | hgt
  · have h1 : (j : ℝ) < (k : ℝ) := Int.cast_lt.mpr hlt
    have hsl := hf.slope_anti_adjacent hj hk1 h1 (lt_add_one (k : ℝ))
    rw [show (k : ℝ) + 1 - k = 1 by ring, div_one, lt_div_iff₀ (sub_pos.mpr h1)] at hsl
    rw [secantLine]; linarith
  · have h2 : (k : ℝ) + 1 < (j : ℝ) := by exact_mod_cast hgt
    have hsl := hf.slope_anti_adjacent hk hj (lt_add_one (k : ℝ)) h2
    rw [show (k : ℝ) + 1 - k = 1 by ring, div_one, div_lt_iff₀ (sub_pos.mpr h2)] at hsl
    rw [secantLine]; linarith

/-- Global maximization bound on `[a, b]`: for any concave function `f` on `Set.Icc (a : ℝ) b`
and any `IsBreakpointCombo a b y μ`, the piecewise-linear interpolant `pwlInterp f a b y` bounds
`∑ j ∈ Finset.Icc a b, μ j * f j` from above. -/
theorem sum_mul_le_pwlInterp_of_concaveOn {f : ℝ → ℝ} {a b : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc (a : ℝ) b) f) (hμ : IsBreakpointCombo a b y μ) :
    ∑ j ∈ Finset.Icc a b, μ j * f j ≤ pwlInterp f a b y := by
  rcases eq_or_lt_of_le hμ.le with rfl | hlt
  · obtain ⟨hμa, hya⟩ := hμ.eq_one_of_eq
    rw [Finset.Icc_self, Finset.sum_singleton, hya, hμa, one_mul, pwlInterp_self]
  · obtain ⟨hk_mem, hk1_mem⟩ := interpCell_endpoints_mem hlt y
    let k := interpCell a b y
    calc ∑ j ∈ Finset.Icc a b, μ j * f j
        ≤ ∑ j ∈ Finset.Icc a b, μ j * secantLine f k j := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hμ.nonneg hj)
          exact le_secantLine_of_concaveOn hf hk_mem hk1_mem
            ⟨Int.cast_le.mpr (Finset.mem_Icc.mp hj).1, Int.cast_le.mpr (Finset.mem_Icc.mp hj).2⟩
      _ = secantLine f k y := sum_mul_secantLine_eq hμ k
      _ = pwlInterp f a b y := (pwlInterp_eq_secantLine f a b y).symm

/-- Exact weight uniqueness at equality under strict concavity: if `f` is strictly concave on
`Set.Icc (a : ℝ) b` and `μ` attains `∑ j ∈ Finset.Icc a b, μ j * f j = pwlInterp f a b y`, then
`μ` agrees with `interpWeights a b y` at every breakpoint `j ∈ Finset.Icc a b`. -/
theorem eqOn_interpWeights_of_sum_mul_eq_of_strictConcaveOn {f : ℝ → ℝ} {a b : ℤ} {y : ℝ}
    {μ : ℤ → ℝ} (hf : StrictConcaveOn ℝ (Set.Icc (a : ℝ) b) f) (hμ : IsBreakpointCombo a b y μ)
    (heq : ∑ j ∈ Finset.Icc a b, μ j * f j = pwlInterp f a b y) :
    ∀ j ∈ Finset.Icc a b, μ j = interpWeights a b y j := by
  rcases eq_or_lt_of_le hμ.le with rfl | hlt
  · obtain ⟨hμa, hya⟩ := hμ.eq_one_of_eq
    intro j hj
    have hja : j = a := Finset.mem_singleton.mp (Finset.Icc_self a ▸ hj)
    rw [hja, hya, hμa]
    simp [interpWeights]
  · obtain ⟨hk_mem, hk1_mem⟩ := interpCell_endpoints_mem hlt y
    let k := interpCell a b y
    have hdiff_nonneg : ∀ j ∈ Finset.Icc a b, 0 ≤ μ j * (secantLine f k j - f j) := fun j hj ↦
      mul_nonneg (hμ.nonneg hj) (sub_nonneg.mpr (le_secantLine_of_concaveOn hf.concaveOn hk_mem
        hk1_mem ⟨Int.cast_le.mpr (Finset.mem_Icc.mp hj).1,
          Int.cast_le.mpr (Finset.mem_Icc.mp hj).2⟩))
    have hsum_zero : ∑ j ∈ Finset.Icc a b, μ j * (secantLine f k j - f j) = 0 := by
      have hterm : ∀ j ∈ Finset.Icc a b,
          μ j * (secantLine f k j - f j) = μ j * secantLine f k j - μ j * f j := fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_mul_secantLine_eq hμ k,
        ← pwlInterp_eq_secantLine f a b y, heq, sub_self]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_zero
    have hzero_off : ∀ j ∈ Finset.Icc a b, j ≠ k → j ≠ k + 1 → μ j = 0 := by
      intro j hj h1 h2
      have hlt_sec := lt_secantLine_of_strictConcaveOn hf hk_mem hk1_mem
        ⟨Int.cast_le.mpr (Finset.mem_Icc.mp hj).1, Int.cast_le.mpr (Finset.mem_Icc.mp hj).2⟩ h1 h2
      exact (mul_eq_zero.mp (hterm_zero j hj)).resolve_right (sub_ne_zero.mpr hlt_sec.ne')
    have hkIcc := interpCell_mem_Icc hμ.le y
    have hk1Icc := interpCell_add_one_mem_Icc hlt y
    have hsum1 := hμ.sum_eq_one
    rw [sum_Icc_eq_add_pair hkIcc hk1Icc μ hzero_off] at hsum1
    have hsum2 := hμ.sum_mul_eq
    rw [sum_Icc_eq_add_pair hkIcc hk1Icc (fun j ↦ (j : ℝ) * μ j)
      (fun j hj h1 h2 ↦ by rw [hzero_off j hj h1 h2, mul_zero]),
      Int.cast_add, Int.cast_one] at hsum2
    have hμk1 : μ (interpCell a b y + 1) = y - interpCell a b y := by
      linear_combination hsum2 - (interpCell a b y : ℝ) * hsum1
    have hμk : μ (interpCell a b y) = 1 - (y - interpCell a b y) := by linarith
    intro j hj
    by_cases h1 : j = k
    · rw [h1, hμk, interpWeights_self]
    · by_cases h2 : j = k + 1
      · rw [h2, hμk1, interpWeights_succ]
      · rw [hzero_off j hj h1 h2, interpWeights_eq_zero_of_ne h1 h2]

/-- Forced SOS2 adjacency at equality under strict concavity: if `f` is strictly concave on
`Set.Icc (a : ℝ) b` and `μ` attains `∑ j ∈ Finset.Icc a b, μ j * f j = pwlInterp f a b y`, then
`IsAdjacentWeights a b μ`. -/
theorem isAdjacentWeights_of_sum_mul_eq_of_strictConcaveOn {f : ℝ → ℝ} {a b : ℤ} {y : ℝ}
    {μ : ℤ → ℝ} (hf : StrictConcaveOn ℝ (Set.Icc (a : ℝ) b) f) (hμ : IsBreakpointCombo a b y μ)
    (heq : ∑ j ∈ Finset.Icc a b, μ j * f j = pwlInterp f a b y) :
    IsAdjacentWeights a b μ :=
  (IsAdjacentWeights.congr (eqOn_interpWeights_of_sum_mul_eq_of_strictConcaveOn hf hμ heq)).mpr
    (interpWeights_isAdjacentWeights hμ.le y)

/-- Strict suboptimality of non-adjacent breakpoint combinations under strict concavity. -/
theorem sum_mul_lt_pwlInterp_of_not_isAdjacentWeights {f : ℝ → ℝ} {a b : ℤ} {y : ℝ} {μ : ℤ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Icc (a : ℝ) b) f) (hμ : IsBreakpointCombo a b y μ)
    (hnot : ¬ IsAdjacentWeights a b μ) :
    ∑ j ∈ Finset.Icc a b, μ j * f j < pwlInterp f a b y :=
  lt_of_le_of_ne (sum_mul_le_pwlInterp_of_concaveOn hf.concaveOn hμ)
    fun heq ↦ hnot (isAdjacentWeights_of_sum_mul_eq_of_strictConcaveOn hf hμ heq)

end ConcaveSecantEnvelope

/-! ### Separable multivariate extension and automatic adjacency -/

section SeparableConcaveAdjacency

variable {ι : Type*}

/-- Feasibility predicate for separable piecewise-linear optimization over index type `ι`: the
continuous vector `y` belongs to the coupling constraint set `S` and each coordinate weight `μ i`
forms a breakpoint convex combination realizing `y i` on `[a i, b i] ∩ ℤ`. -/
def IsSepPwlFeasible (a b : ι → ℤ) (S : Set (ι → ℝ)) (y : ι → ℝ) (μ : ι → ℤ → ℝ) : Prop :=
  y ∈ S ∧ ∀ i, IsBreakpointCombo (a i) (b i) (y i) (μ i)

/-- Definitional unfolding equality for `IsSepPwlFeasible`. -/
theorem isSepPwlFeasible_def (a b : ι → ℤ) (S : Set (ι → ℝ)) (y : ι → ℝ) (μ : ι → ℤ → ℝ) :
    IsSepPwlFeasible a b S y μ =
      (y ∈ S ∧ ∀ i, IsBreakpointCombo (a i) (b i) (y i) (μ i)) := by rfl

/-- Logical equivalence unfolding `IsSepPwlFeasible`. -/
theorem isSepPwlFeasible_iff (a b : ι → ℤ) (S : Set (ι → ℝ)) (y : ι → ℝ) (μ : ι → ℤ → ℝ) :
    IsSepPwlFeasible a b S y μ ↔
      y ∈ S ∧ ∀ i, IsBreakpointCombo (a i) (b i) (y i) (μ i) := Iff.rfl

/-- A feasible separable pair `(y, μ)` satisfies `y ∈ S`. -/
theorem IsSepPwlFeasible.mem {a b : ι → ℤ} {S : Set (ι → ℝ)} {y : ι → ℝ} {μ : ι → ℤ → ℝ}
    (h : IsSepPwlFeasible a b S y μ) : y ∈ S := h.1

/-- Each coordinate weight `μ i` of a feasible pair `(y, μ)` satisfies `IsBreakpointCombo`. -/
theorem IsSepPwlFeasible.combo {a b : ι → ℤ} {S : Set (ι → ℝ)} {y : ι → ℝ} {μ : ι → ℤ → ℝ}
    (h : IsSepPwlFeasible a b S y μ) (i : ι) :
    IsBreakpointCombo (a i) (b i) (y i) (μ i) := h.2 i

/-- Replacing `μ i` by `interpWeights (a i) (b i) (y i)` preserves `IsSepPwlFeasible`. -/
theorem IsSepPwlFeasible.interpWeights {a b : ι → ℤ} {S : Set (ι → ℝ)} {y : ι → ℝ}
    {μ : ι → ℤ → ℝ} (h : IsSepPwlFeasible a b S y μ) :
    IsSepPwlFeasible a b S y (fun i ↦ interpWeights (a i) (b i) (y i)) :=
  ⟨h.mem, fun i ↦ interpWeights_isBreakpointCombo (h.combo i).mem_Icc⟩

/-- Separable piecewise-linear objective `∑ i, ∑ j ∈ Finset.Icc (a i) (b i), μ i j * f i j` over
a finite index type `ι`. -/
def sepPwlObj [Fintype ι] (f : ι → ℝ → ℝ) (a b : ι → ℤ) (μ : ι → ℤ → ℝ) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.Icc (a i) (b i), μ i j * f i j

/-- Definitional unfolding equality for `sepPwlObj`. -/
theorem sepPwlObj_def [Fintype ι] (f : ι → ℝ → ℝ) (a b : ι → ℤ) (μ : ι → ℤ → ℝ) :
    sepPwlObj f a b μ = ∑ i : ι, ∑ j ∈ Finset.Icc (a i) (b i), μ i j * f i j := by rfl

/-- Evaluating `sepPwlObj` at the canonical coordinatewise interpolation weights recovers
`∑ i, pwlInterp (f i) (a i) (b i) (y i)`. -/
theorem sepPwlObj_interpWeights [Fintype ι] (f : ι → ℝ → ℝ) {a b : ι → ℤ} {y : ι → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc (a i : ℝ) (b i)) :
    sepPwlObj f a b (fun i ↦ interpWeights (a i) (b i) (y i)) =
      ∑ i : ι, pwlInterp (f i) (a i) (b i) (y i) :=
  Finset.sum_congr rfl fun i _ ↦ sum_interpWeights_mul_eq_pwlInterp (f i) (hy i)

/-- Under coordinatewise concavity, replacing any feasible weight family `μ` by the canonical
interpolation weights preserves or increases `sepPwlObj`. -/
theorem sepPwlObj_le_interpWeights_of_concaveOn [Fintype ι] {a b : ι → ℤ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ConcaveOn ℝ (Set.Icc (a i : ℝ) (b i)) (f i)) {y : ι → ℝ} {μ : ι → ℤ → ℝ}
    (hμ : ∀ i, IsBreakpointCombo (a i) (b i) (y i) (μ i)) :
    sepPwlObj f a b μ ≤ sepPwlObj f a b (fun i ↦ interpWeights (a i) (b i) (y i)) := by
  rw [sepPwlObj_interpWeights f fun i ↦ (hμ i).mem_Icc]
  exact Finset.sum_le_sum fun i _ ↦ sum_mul_le_pwlInterp_of_concaveOn (hf i) (hμ i)

/-- Every feasible solution `(y, μ)` of a separable concave piecewise-linear program admits an
adjacent weight family `μ'` (explicitly `fun i ↦ interpWeights (a i) (b i) (y i)`) with the
same continuous vector `y ∈ S` and nondecreasing objective. -/
theorem exists_isAdjacentWeights_sepPwl_of_concaveOn [Fintype ι]
    {a b : ι → ℤ} {S : Set (ι → ℝ)} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ConcaveOn ℝ (Set.Icc (a i : ℝ) (b i)) (f i))
    {y : ι → ℝ} {μ : ι → ℤ → ℝ} (hfeas : IsSepPwlFeasible a b S y μ) :
    ∃ μ' : ι → ℤ → ℝ, IsSepPwlFeasible a b S y μ' ∧
      (∀ i, IsAdjacentWeights (a i) (b i) (μ' i)) ∧
      sepPwlObj f a b μ ≤ sepPwlObj f a b μ' :=
  ⟨fun i ↦ interpWeights (a i) (b i) (y i), hfeas.interpWeights,
    fun i ↦ interpWeights_isAdjacentWeights (hfeas.combo i).le (y i),
    sepPwlObj_le_interpWeights_of_concaveOn hf hfeas.2⟩

/-- Coordinatewise exactness at any maximizer of `g y + sepPwlObj f a b μ` over `IsSepPwlFeasible`
under coordinatewise strict concavity: every `μ i` equals `interpWeights (a i) (b i) (y i)` on
`Finset.Icc (a i) (b i)` and satisfies `IsAdjacentWeights`. -/
theorem isAdjacentWeights_of_isMaxOn_sepPwl_add_of_strictConcaveOn [Fintype ι]
    {a b : ι → ℤ} {S : Set (ι → ℝ)} {g : (ι → ℝ) → ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, StrictConcaveOn ℝ (Set.Icc (a i : ℝ) (b i)) (f i))
    {y : ι → ℝ} {μ : ι → ℤ → ℝ} (hfeas : IsSepPwlFeasible a b S y μ)
    (hmax : IsMaxOn (fun p : (ι → ℝ) × (ι → ℤ → ℝ) ↦ g p.1 + sepPwlObj f a b p.2)
      {p | IsSepPwlFeasible a b S p.1 p.2} (y, μ)) :
    (∀ i, IsAdjacentWeights (a i) (b i) (μ i)) ∧
      (∀ i, ∀ j ∈ Finset.Icc (a i) (b i), μ i j = interpWeights (a i) (b i) (y i) j) := by
  let μ' : ι → ℤ → ℝ := fun i ↦ interpWeights (a i) (b i) (y i)
  have hfeas' : (y, μ') ∈ {p : (ι → ℝ) × (ι → ℤ → ℝ) | IsSepPwlFeasible a b S p.1 p.2} :=
    hfeas.interpWeights
  have hmax_le : g y + sepPwlObj f a b μ' ≤ g y + sepPwlObj f a b μ := hmax hfeas'
  have hobj_ge : sepPwlObj f a b μ' ≤ sepPwlObj f a b μ := by linarith
  have hterm_le : ∀ i ∈ Finset.univ,
      ∑ j ∈ Finset.Icc (a i) (b i), μ i j * f i j ≤ pwlInterp (f i) (a i) (b i) (y i) :=
    fun i _ ↦ sum_mul_le_pwlInterp_of_concaveOn (hf i).concaveOn (hfeas.combo i)
  have hsum_eq : ∑ i : ι, ∑ j ∈ Finset.Icc (a i) (b i), μ i j * f i j =
      ∑ i : ι, pwlInterp (f i) (a i) (b i) (y i) := by
    refine le_antisymm (Finset.sum_le_sum hterm_le) ?_
    dsimp only [μ'] at hobj_ge
    rw [sepPwlObj_interpWeights f fun i ↦ (hfeas.combo i).mem_Icc] at hobj_ge
    simpa [sepPwlObj_def] using hobj_ge
  have hcoord : ∀ i ∈ Finset.univ,
      ∑ j ∈ Finset.Icc (a i) (b i), μ i j * f i j = pwlInterp (f i) (a i) (b i) (y i) :=
    (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
  exact ⟨fun i ↦ isAdjacentWeights_of_sum_mul_eq_of_strictConcaveOn (hf i) (hfeas.combo i)
      (hcoord i (Finset.mem_univ i)),
    fun i ↦ eqOn_interpWeights_of_sum_mul_eq_of_strictConcaveOn (hf i) (hfeas.combo i)
      (hcoord i (Finset.mem_univ i))⟩

/-- Under coordinatewise strict concavity, every maximizer `μ` of `sepPwlObj f a b` over
`IsSepPwlFeasible a b S` automatically satisfies `IsAdjacentWeights (a i) (b i) (μ i)` on every
coordinate `i`. -/
theorem isAdjacentWeights_of_isMaxOn_sepPwl_of_strictConcaveOn [Fintype ι]
    {a b : ι → ℤ} {S : Set (ι → ℝ)} {f : ι → ℝ → ℝ}
    (hf : ∀ i, StrictConcaveOn ℝ (Set.Icc (a i : ℝ) (b i)) (f i))
    {y : ι → ℝ} {μ : ι → ℤ → ℝ} (hfeas : IsSepPwlFeasible a b S y μ)
    (hmax : IsMaxOn (sepPwlObj f a b) {μ' | ∃ y', IsSepPwlFeasible a b S y' μ'} μ) :
    ∀ i, IsAdjacentWeights (a i) (b i) (μ i) :=
  (isAdjacentWeights_of_isMaxOn_sepPwl_add_of_strictConcaveOn (g := fun _ ↦ (0 : ℝ)) hf hfeas
    fun p hp ↦ by simpa using hmax ⟨p.1, hp⟩).1

/-- Under coordinatewise strict concavity, every maximizer `μ` of `sepPwlObj f a b` over
`IsSepPwlFeasible a b S` agrees with `interpWeights (a i) (b i) (y i)` on `Finset.Icc (a i) (b i)`
for every coordinate `i`. -/
theorem eqOn_interpWeights_of_isMaxOn_sepPwl_of_strictConcaveOn [Fintype ι]
    {a b : ι → ℤ} {S : Set (ι → ℝ)} {f : ι → ℝ → ℝ}
    (hf : ∀ i, StrictConcaveOn ℝ (Set.Icc (a i : ℝ) (b i)) (f i))
    {y : ι → ℝ} {μ : ι → ℤ → ℝ} (hfeas : IsSepPwlFeasible a b S y μ)
    (hmax : IsMaxOn (sepPwlObj f a b) {μ' | ∃ y', IsSepPwlFeasible a b S y' μ'} μ) :
    ∀ i, ∀ j ∈ Finset.Icc (a i) (b i), μ i j = interpWeights (a i) (b i) (y i) j :=
  (isAdjacentWeights_of_isMaxOn_sepPwl_add_of_strictConcaveOn (g := fun _ ↦ (0 : ℝ)) hf hfeas
    fun p hp ↦ by simpa using hmax ⟨p.1, hp⟩).2

end SeparableConcaveAdjacency

/-! ### Logarithmic diminishing-returns specialization -/

section LogarithmicSpecialization

/-- Any shifted and positively scaled logarithmic curve `y ↦ α + β * Real.log (y + c)` with
`0 < β` is strictly concave on `Set.Ioi (-c)`. -/
theorem strictConcaveOn_affineLog (α : ℝ) {β : ℝ} (c : ℝ) (hβ : 0 < β) :
    StrictConcaveOn ℝ (Set.Ioi (-c)) (fun y ↦ α + β * Real.log (y + c)) := by
  refine ⟨convex_Ioi (-c), fun x hx y hy hxy s t hs ht hst ↦ ?_⟩
  have hx' : 0 < x + c := by linarith [Set.mem_Ioi.mp hx]
  have hy' : 0 < y + c := by linarith [Set.mem_Ioi.mp hy]
  have hxy' : x + c ≠ y + c := fun h ↦ hxy (by linarith)
  have hlog := strictConcaveOn_log_Ioi.2 hx' hy' hxy' hs ht hst
  simp only [smul_eq_mul] at hlog ⊢
  have harg : s * (x + c) + t * (y + c) = s * x + t * y + c := by linear_combination c * hst
  rw [harg] at hlog
  have hlin : s * (α + β * Real.log (x + c)) + t * (α + β * Real.log (y + c)) =
      α + β * (s * Real.log (x + c) + t * Real.log (y + c)) := by
    linear_combination α * hst
  rw [hlin]
  linarith [mul_lt_mul_of_pos_left hlog hβ]

/-- Any shifted and positively scaled logarithmic curve `y ↦ α + β * Real.log (y + c)` with
`0 < β` and `-c < u` is strictly concave on the closed interval `Set.Icc u v`. -/
theorem strictConcaveOn_affineLog_Icc (α : ℝ) {β : ℝ} (c : ℝ) {u v : ℝ}
    (hβ : 0 < β) (hu : -c < u) :
    StrictConcaveOn ℝ (Set.Icc u v) (fun y ↦ α + β * Real.log (y + c)) := by
  have hsub : Set.Icc u v ⊆ Set.Ioi (-c) := fun _ hx ↦ lt_of_lt_of_le hu hx.1
  exact (strictConcaveOn_affineLog α c hβ).subset hsub (convex_Icc u v)

/-- Logarithmic diminishing-returns specialization: for separable affine-logarithmic utility
functions `f i y = α i + β i * Real.log (y + c i)` with `0 < β i` and `-c i < (a i : ℝ)`, every
maximizer of `sepPwlObj f a b` over `IsSepPwlFeasible a b S` satisfies `IsAdjacentWeights` and
coincides with `interpWeights` on `Finset.Icc (a i) (b i)` for every coordinate `i`. -/
theorem isAdjacentWeights_of_isMaxOn_sepPwl_affineLog {ι : Type*} [Fintype ι]
    {a b : ι → ℤ} {S : Set (ι → ℝ)} (α β c : ι → ℝ)
    (hβ : ∀ i, 0 < β i) (hc : ∀ i, -c i < (a i : ℝ))
    {y : ι → ℝ} {μ : ι → ℤ → ℝ} (hfeas : IsSepPwlFeasible a b S y μ)
    (hmax : IsMaxOn (sepPwlObj (fun i y ↦ α i + β i * Real.log (y + c i)) a b)
      {μ' | ∃ y', IsSepPwlFeasible a b S y' μ'} μ) :
    (∀ i, IsAdjacentWeights (a i) (b i) (μ i)) ∧
      (∀ i, ∀ j ∈ Finset.Icc (a i) (b i), μ i j = interpWeights (a i) (b i) (y i) j) := by
  have hf : ∀ i, StrictConcaveOn ℝ (Set.Icc (a i : ℝ) (b i))
      (fun y ↦ α i + β i * Real.log (y + c i)) :=
    fun i ↦ strictConcaveOn_affineLog_Icc (α i) (c i) (hβ i) (hc i)
  exact ⟨isAdjacentWeights_of_isMaxOn_sepPwl_of_strictConcaveOn hf hfeas hmax,
    eqOn_interpWeights_of_isMaxOn_sepPwl_of_strictConcaveOn hf hfeas hmax⟩

end LogarithmicSpecialization

end PaperLib.Optimization
