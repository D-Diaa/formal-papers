module

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Strict Pareto Efficiency and Strict Efficiency of Order 2

This module develops strict global and local Pareto efficiency, strict global and local efficiency
of order 2 in the sense of Jiménez (2002), and the sequential characterization of failure of strict
local efficiency of order 2 over a normed space under standard Lean axioms, together with positive
and separating witnesses:

- **Strict global and local Pareto efficiency**: `IsStrictEfficient` over `[LE α]` and
  `IsStrictLocallyEfficient` over `[TopologicalSpace U] [LE α]`, connecting directly to
  `IsEfficient`, `IsWeaklyEfficient`, and `IsLocallyEfficient` from
  `PaperLib.Optimization.Multiobjective.Basic` and
  `PaperLib.Optimization.Multiobjective.LocalCriticality`, together with open-ball
  characterization on `[PseudoMetricSpace U]`.
- **Strict global and local efficiency of order 2**: `nonnegOrthant` in `EuclideanSpace ℝ ι`,
  `IsStrictEfficientOrder2` and `IsStrictLocallyEfficientOrder2` over
  `[PseudoMetricSpace U] [Fintype ι]`, disjointness and Euclidean-norm lower-bound
  characterizations, open-ball characterization, and the implications
  `IsStrictEfficientOrder2.isStrictEfficient` and
  `IsStrictLocallyEfficientOrder2.isStrictLocallyEfficient` over `[MetricSpace U]`.
- **Sequential characterization (Jiménez 2002)**:
  `not_isStrictLocallyEfficientOrder2_iff_exists_seq` and its coordinatewise limit form
  `not_isStrictLocallyEfficientOrder2_iff_exists_seq_coord` over
  `[NormedAddCommGroup E] [Fintype ι]`.
- **Positive and separating witnesses**: `isStrictEfficientOrder2_sq_fin_two` showing
  `x ↦ (x ^ 2, x ^ 2)` at `0` on `Set.univ : Set ℝ` is strictly efficient of order 2, and
  `isStrictEfficient_pow_four_not_order2_fin_two` showing `x ↦ (x ^ 4, x ^ 4)` at `0` is strictly
  efficient (hence strictly locally efficient) yet not strictly locally efficient of order 2.

## Main definitions

- `PaperLib.Multiobjective.IsStrictEfficient`,
  `PaperLib.Multiobjective.IsStrictLocallyEfficient`: strict global and local Pareto efficiency.
- `PaperLib.Multiobjective.nonnegOrthant`,
  `PaperLib.Multiobjective.IsStrictEfficientOrder2`,
  `PaperLib.Multiobjective.IsStrictLocallyEfficientOrder2`: the nonnegative orthant in
  `EuclideanSpace ℝ ι` and Jiménez's strict global and local efficiency of order 2.

## Main results

- `PaperLib.Multiobjective.IsStrictEfficient.isEfficient`,
  `PaperLib.Multiobjective.IsStrictEfficient.isWeaklyEfficient`,
  `PaperLib.Multiobjective.IsStrictLocallyEfficient.isLocallyEfficient`,
  `PaperLib.Multiobjective.isStrictLocallyEfficient_iff_exists_ball_pos`: implications to standard
  Pareto efficiency and open-ball characterization of strict local Pareto efficiency.
- `PaperLib.Multiobjective.isStrictEfficientOrder2_iff_disjoint`,
  `PaperLib.Multiobjective.isStrictEfficientOrder2_iff_norm_ge`,
  `PaperLib.Multiobjective.IsStrictEfficientOrder2.isStrictEfficient`,
  `PaperLib.Multiobjective.IsStrictLocallyEfficientOrder2.isStrictLocallyEfficient`,
  `PaperLib.Multiobjective.isStrictLocallyEfficientOrder2_iff_exists_ball_pos`: disjointness,
  Euclidean-norm lower-bound, and open-ball characterizations of order-2 strict efficiency, and
  implications to strict Pareto efficiency.
- `PaperLib.Multiobjective.not_isStrictLocallyEfficientOrder2_iff_exists_seq`,
  `PaperLib.Multiobjective.not_isStrictLocallyEfficientOrder2_iff_exists_seq_coord`: sequential
  characterizations of failure of strict local efficiency of order 2.
- `PaperLib.Multiobjective.isStrictEfficientOrder2_sq_fin_two`,
  `PaperLib.Multiobjective.isStrictEfficient_pow_four_not_order2_fin_two`: positive quadratic and
  separating quartic witnesses.

## References

- B. Jiménez, *Strict Efficiency in Vector Optimization*, J. Math. Anal. Appl. (2002),
  `doi:10.1006/jmaa.2001.7588`.
- J. Jahn, *Vector Optimization*, Springer (2004), `doi:10.1007/978-3-540-24828-6`.
- J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer (2000),
  `doi:10.1007/978-1-4612-1394-9`.
-/

public section

open Filter Topology Multiobjective

namespace PaperLib.Multiobjective

/-! ### Strict global and local Pareto efficiency -/

section StrictEfficiency

section LE

variable {U ι α : Type*} [LE α]

/-- `xBar` is a strict global Pareto efficient solution of minimizing `f` on `S` if `xBar ∈ S`
and no `x ∈ S` with `x ≠ xBar` satisfies `f x j ≤ f xBar j` for every criterion `j : ι`. -/
@[expose]
def IsStrictEfficient (S : Set U) (f : U → ι → α) (xBar : U) : Prop :=
  xBar ∈ S ∧ ∀ x ∈ S, x ≠ xBar → ¬ (∀ j, f x j ≤ f xBar j)

/-- Definitional equality for `PaperLib.Multiobjective.IsStrictEfficient`. -/
theorem isStrictEfficient_def (S : Set U) (f : U → ι → α) (xBar : U) :
    IsStrictEfficient S f xBar =
      (xBar ∈ S ∧ ∀ x ∈ S, x ≠ xBar → ¬ (∀ j, f x j ≤ f xBar j)) := rfl

/-- Logical characterization of `IsStrictEfficient`. -/
@[grind =]
theorem isStrictEfficient_iff {S : Set U} {f : U → ι → α} {xBar : U} :
    IsStrictEfficient S f xBar ↔
      xBar ∈ S ∧ ∀ x ∈ S, x ≠ xBar → ¬ (∀ j, f x j ≤ f xBar j) := Iff.rfl

/-- Feasibility projection for `IsStrictEfficient`. -/
theorem IsStrictEfficient.mem {S : Set U} {f : U → ι → α} {xBar : U}
    (h : IsStrictEfficient S f xBar) : xBar ∈ S := h.1

/-- Non-domination projection for `IsStrictEfficient`. -/
theorem IsStrictEfficient.not_le {S : Set U} {f : U → ι → α} {xBar x : U}
    (h : IsStrictEfficient S f xBar) (hx : x ∈ S) (hne : x ≠ xBar) :
    ¬ (∀ j, f x j ≤ f xBar j) := h.2 x hx hne

/-- Restriction of `IsStrictEfficient` to a subset `S ⊆ T` containing `xBar`. -/
theorem IsStrictEfficient.of_subset {S T : Set U} {f : U → ι → α} {xBar : U}
    (hT : IsStrictEfficient T f xBar) (hST : S ⊆ T) (hxBar : xBar ∈ S) :
    IsStrictEfficient S f xBar := ⟨hxBar, fun _ hx hne ↦ hT.not_le (hST hx) hne⟩

end LE

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- Every strictly Pareto-efficient solution is Pareto efficient. -/
theorem IsStrictEfficient.isEfficient {S : Set U} {f : U → ι → α} {xBar : U}
    (h : IsStrictEfficient S f xBar) : IsEfficient S f xBar := by
  refine isEfficient_iff.mpr ⟨h.mem, fun x hx hlt ↦ ?_⟩
  by_cases hxeq : x = xBar
  · subst hxeq; exact lt_irrefl _ hlt
  · exact h.not_le hx hxeq hlt.le

/-- On `[Nonempty ι]`, every strictly Pareto-efficient solution is weakly Pareto efficient. -/
theorem IsStrictEfficient.isWeaklyEfficient [Nonempty ι] {S : Set U} {f : U → ι → α} {xBar : U}
    (h : IsStrictEfficient S f xBar) : IsWeaklyEfficient S f xBar :=
  h.isEfficient.isWeaklyEfficient

end Preorder

section LocalStrict

variable {U ι α : Type*} [TopologicalSpace U] [LE α]

/-- `xBar` is a strict local Pareto efficient solution of minimizing `f` on `S` if `xBar ∈ S` and
there exists a neighborhood `N ∈ 𝓝 xBar` such that `xBar` is strictly globally Pareto efficient
on `S ∩ N`. -/
@[expose]
def IsStrictLocallyEfficient (S : Set U) (f : U → ι → α) (xBar : U) : Prop :=
  xBar ∈ S ∧ ∃ N ∈ 𝓝 xBar, IsStrictEfficient (S ∩ N) f xBar

/-- Definitional equality for `PaperLib.Multiobjective.IsStrictLocallyEfficient`. -/
theorem isStrictLocallyEfficient_def (S : Set U) (f : U → ι → α) (xBar : U) :
    IsStrictLocallyEfficient S f xBar =
      (xBar ∈ S ∧ ∃ N ∈ 𝓝 xBar, IsStrictEfficient (S ∩ N) f xBar) := rfl

/-- Logical characterization of `IsStrictLocallyEfficient`. -/
@[grind =]
theorem isStrictLocallyEfficient_iff {S : Set U} {f : U → ι → α} {xBar : U} :
    IsStrictLocallyEfficient S f xBar ↔
      xBar ∈ S ∧ ∃ N ∈ 𝓝 xBar, IsStrictEfficient (S ∩ N) f xBar := Iff.rfl

/-- Feasibility projection for `IsStrictLocallyEfficient`. -/
theorem IsStrictLocallyEfficient.mem {S : Set U} {f : U → ι → α} {xBar : U}
    (h : IsStrictLocallyEfficient S f xBar) : xBar ∈ S := h.1

/-- Restriction of `IsStrictLocallyEfficient` to a subset `S ⊆ T` containing `xBar`. -/
theorem IsStrictLocallyEfficient.of_subset {S T : Set U} {f : U → ι → α} {xBar : U}
    (hT : IsStrictLocallyEfficient T f xBar) (hST : S ⊆ T) (hxBar : xBar ∈ S) :
    IsStrictLocallyEfficient S f xBar := by
  obtain ⟨_, N, hN, hSN⟩ := hT
  exact ⟨hxBar, N, hN, hSN.of_subset (Set.inter_subset_inter_left N hST)
    ⟨hxBar, mem_of_mem_nhds hN⟩⟩

/-- Every strict global Pareto-efficient solution is strictly locally Pareto efficient. -/
theorem IsStrictEfficient.isStrictLocallyEfficient {S : Set U} {f : U → ι → α} {xBar : U}
    (h : IsStrictEfficient S f xBar) : IsStrictLocallyEfficient S f xBar :=
  ⟨h.mem, Set.univ, Filter.univ_mem, by simpa only [Set.inter_univ] using h⟩

end LocalStrict

section LocalStrictPreorder

variable {U ι α : Type*} [TopologicalSpace U] [Preorder α]

/-- Every strict local Pareto-efficient solution is locally Pareto efficient. -/
theorem IsStrictLocallyEfficient.isLocallyEfficient {S : Set U} {f : U → ι → α} {xBar : U}
    (h : IsStrictLocallyEfficient S f xBar) : IsLocallyEfficient S f xBar := by
  obtain ⟨hxBar, N, hN, hSN⟩ := h
  exact ⟨hxBar, N, hN, hSN.isEfficient⟩

end LocalStrictPreorder

section LocalStrictMetric

variable {U ι α : Type*} [PseudoMetricSpace U] [LE α]

/-- On a pseudometric space, strict local Pareto efficiency is equivalent to strict global Pareto
efficiency on `S ∩ Metric.ball xBar r` for some radius `r > 0`. -/
theorem isStrictLocallyEfficient_iff_exists_ball_pos {S : Set U} {f : U → ι → α} {xBar : U} :
    IsStrictLocallyEfficient S f xBar ↔
      xBar ∈ S ∧ ∃ r > 0, IsStrictEfficient (S ∩ Metric.ball xBar r) f xBar := by
  refine and_congr_right fun hxBar ↦ ⟨?_, ?_⟩
  · rintro ⟨N, hN, hSN⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
    exact ⟨r, hr, hSN.of_subset (Set.inter_subset_inter_right S hball)
      ⟨hxBar, Metric.mem_ball_self hr⟩⟩
  · rintro ⟨r, hr, hS⟩
    exact ⟨Metric.ball xBar r, Metric.ball_mem_nhds xBar hr, hS⟩

end LocalStrictMetric

end StrictEfficiency

/-! ### Strict global and local efficiency of order 2 (Jiménez 2002) -/

section StrictEfficiencyOrder2

/-- The nonnegative orthant `ℝ₊^ι` inside `EuclideanSpace ℝ ι`. -/
@[expose]
def nonnegOrthant (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {a | ∀ j, 0 ≤ a j}

/-- Definitional equality for `PaperLib.Multiobjective.nonnegOrthant`. -/
theorem nonnegOrthant_def (ι : Type*) :
    nonnegOrthant ι = {a : EuclideanSpace ℝ ι | ∀ j, 0 ≤ a j} := rfl

/-- Membership characterization for `PaperLib.Multiobjective.nonnegOrthant`. -/
@[grind =]
theorem mem_nonnegOrthant_iff {ι : Type*} {a : EuclideanSpace ℝ ι} :
    a ∈ nonnegOrthant ι ↔ ∀ j, 0 ≤ a j := Iff.rfl

section PseudoMetric

variable {U ι : Type*} [PseudoMetricSpace U] [Fintype ι]

/-- `xBar` is a strict global efficient solution of order 2 (Jiménez 2002) for minimizing `f` on
`S` if `xBar ∈ S` and there exists `α > 0` such that for all `x ∈ S` with `x ≠ xBar`, the shifted
nonnegative orthant `f(x) + ℝ₊^ι` is disjoint from the open Euclidean ball
`B(f(xBar), α * dist x xBar ^ 2)`. -/
@[expose]
def IsStrictEfficientOrder2 (S : Set U) (f : U → ι → ℝ) (xBar : U) : Prop :=
  xBar ∈ S ∧ ∃ α > 0, ∀ x ∈ S, x ≠ xBar →
    ((WithLp.toLp 2 (f x) + ·) '' nonnegOrthant ι) ∩
      Metric.ball (WithLp.toLp 2 (f xBar)) (α * dist x xBar ^ 2) = ∅

/-- Definitional equality for `PaperLib.Multiobjective.IsStrictEfficientOrder2`. -/
theorem isStrictEfficientOrder2_def (S : Set U) (f : U → ι → ℝ) (xBar : U) :
    IsStrictEfficientOrder2 S f xBar =
      (xBar ∈ S ∧ ∃ α > 0, ∀ x ∈ S, x ≠ xBar →
        ((WithLp.toLp 2 (f x) + ·) '' nonnegOrthant ι) ∩
          Metric.ball (WithLp.toLp 2 (f xBar)) (α * dist x xBar ^ 2) = ∅) := rfl

/-- Logical characterization of `IsStrictEfficientOrder2`. -/
@[grind =]
theorem isStrictEfficientOrder2_iff {S : Set U} {f : U → ι → ℝ} {xBar : U} :
    IsStrictEfficientOrder2 S f xBar ↔
      xBar ∈ S ∧ ∃ α > 0, ∀ x ∈ S, x ≠ xBar →
        ((WithLp.toLp 2 (f x) + ·) '' nonnegOrthant ι) ∩
          Metric.ball (WithLp.toLp 2 (f xBar)) (α * dist x xBar ^ 2) = ∅ := Iff.rfl

/-- Disjointness characterization of `IsStrictEfficientOrder2`. -/
theorem isStrictEfficientOrder2_iff_disjoint {S : Set U} {f : U → ι → ℝ} {xBar : U} :
    IsStrictEfficientOrder2 S f xBar ↔
      xBar ∈ S ∧ ∃ α > 0, ∀ x ∈ S, x ≠ xBar →
        Disjoint ((WithLp.toLp 2 (f x) + ·) '' nonnegOrthant ι)
          (Metric.ball (WithLp.toLp 2 (f xBar)) (α * dist x xBar ^ 2)) := by
  simp only [isStrictEfficientOrder2_iff, Set.disjoint_iff_inter_eq_empty]

/-- Euclidean-norm lower-bound characterization of `IsStrictEfficientOrder2`. -/
theorem isStrictEfficientOrder2_iff_norm_ge {S : Set U} {f : U → ι → ℝ} {xBar : U} :
    IsStrictEfficientOrder2 S f xBar ↔
      xBar ∈ S ∧ ∃ α > 0, ∀ x ∈ S, x ≠ xBar → ∀ a : ι → ℝ, (∀ j, 0 ≤ a j) →
        α * dist x xBar ^ 2 ≤ ‖WithLp.toLp 2 (fun j ↦ f x j - f xBar j + a j)‖ := by
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hempty a ha
    by_contra hlt
    push Not at hlt
    have hmem_orth : WithLp.toLp 2 (f x) + WithLp.toLp 2 a ∈
        (WithLp.toLp 2 (f x) + ·) '' nonnegOrthant ι :=
      ⟨WithLp.toLp 2 a, ha, rfl⟩
    have hmem_ball : WithLp.toLp 2 (f x) + WithLp.toLp 2 a ∈
        Metric.ball (WithLp.toLp 2 (f xBar)) (α * dist x xBar ^ 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : WithLp.toLp 2 (f x) + WithLp.toLp 2 a - WithLp.toLp 2 (f xBar) =
          WithLp.toLp 2 (fun j ↦ f x j - f xBar j + a j) := by
        ext j; simp; ring
      rwa [heq]
    have hne : (WithLp.toLp 2 (f x) + WithLp.toLp 2 a) ∈ (∅ : Set (EuclideanSpace ℝ ι)) :=
      hempty ▸ ⟨hmem_orth, hmem_ball⟩
    exact hne
  · intro hge
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨⟨a, ha, rfl⟩, hyball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hyball
    have heq : WithLp.toLp 2 (f x) + a - WithLp.toLp 2 (f xBar) =
        WithLp.toLp 2 (fun j ↦ f x j - f xBar j + a.ofLp j) := by
      ext j; simp; ring
    rw [heq] at hyball
    exact not_lt_of_ge (hge a.ofLp ha) hyball

/-- Feasibility projection for `IsStrictEfficientOrder2`. -/
theorem IsStrictEfficientOrder2.mem {S : Set U} {f : U → ι → ℝ} {xBar : U}
    (h : IsStrictEfficientOrder2 S f xBar) : xBar ∈ S := h.1

/-- Restriction of `IsStrictEfficientOrder2` to a subset `S ⊆ T` containing `xBar`. -/
theorem IsStrictEfficientOrder2.of_subset {S T : Set U} {f : U → ι → ℝ} {xBar : U}
    (hT : IsStrictEfficientOrder2 T f xBar) (hST : S ⊆ T) (hxBar : xBar ∈ S) :
    IsStrictEfficientOrder2 S f xBar := by
  obtain ⟨_, α, hα, hord⟩ := hT
  exact ⟨hxBar, α, hα, fun x hx hne ↦ hord x (hST hx) hne⟩

/-- `xBar` is a strict local efficient solution of order 2 for minimizing `f` on `S` if `xBar ∈ S`
and there exists a neighborhood `N ∈ 𝓝 xBar` such that `xBar` is strictly globally efficient of
order 2 on `S ∩ N`. -/
@[expose]
def IsStrictLocallyEfficientOrder2 (S : Set U) (f : U → ι → ℝ) (xBar : U) : Prop :=
  xBar ∈ S ∧ ∃ N ∈ 𝓝 xBar, IsStrictEfficientOrder2 (S ∩ N) f xBar

/-- Definitional equality for `PaperLib.Multiobjective.IsStrictLocallyEfficientOrder2`. -/
theorem isStrictLocallyEfficientOrder2_def (S : Set U) (f : U → ι → ℝ) (xBar : U) :
    IsStrictLocallyEfficientOrder2 S f xBar =
      (xBar ∈ S ∧ ∃ N ∈ 𝓝 xBar, IsStrictEfficientOrder2 (S ∩ N) f xBar) := rfl

/-- Logical characterization of `IsStrictLocallyEfficientOrder2`. -/
@[grind =]
theorem isStrictLocallyEfficientOrder2_iff {S : Set U} {f : U → ι → ℝ} {xBar : U} :
    IsStrictLocallyEfficientOrder2 S f xBar ↔
      xBar ∈ S ∧ ∃ N ∈ 𝓝 xBar, IsStrictEfficientOrder2 (S ∩ N) f xBar := Iff.rfl

/-- Feasibility projection for `IsStrictLocallyEfficientOrder2`. -/
theorem IsStrictLocallyEfficientOrder2.mem {S : Set U} {f : U → ι → ℝ} {xBar : U}
    (h : IsStrictLocallyEfficientOrder2 S f xBar) : xBar ∈ S := h.1

/-- Restriction of `IsStrictLocallyEfficientOrder2` to a subset `S ⊆ T` containing `xBar`. -/
theorem IsStrictLocallyEfficientOrder2.of_subset {S T : Set U} {f : U → ι → ℝ} {xBar : U}
    (hT : IsStrictLocallyEfficientOrder2 T f xBar) (hST : S ⊆ T) (hxBar : xBar ∈ S) :
    IsStrictLocallyEfficientOrder2 S f xBar := by
  obtain ⟨_, N, hN, hSN⟩ := hT
  exact ⟨hxBar, N, hN, hSN.of_subset (Set.inter_subset_inter_left N hST)
    ⟨hxBar, mem_of_mem_nhds hN⟩⟩

/-- Every strict global efficient solution of order 2 is strictly locally efficient of order 2. -/
theorem IsStrictEfficientOrder2.isStrictLocallyEfficientOrder2 {S : Set U} {f : U → ι → ℝ}
    {xBar : U} (h : IsStrictEfficientOrder2 S f xBar) : IsStrictLocallyEfficientOrder2 S f xBar :=
  ⟨h.mem, Set.univ, Filter.univ_mem, by simpa only [Set.inter_univ] using h⟩

/-- On a pseudometric space, strict local efficiency of order 2 is equivalent to strict global
efficiency of order 2 on `S ∩ Metric.ball xBar r` for some radius `r > 0`. -/
theorem isStrictLocallyEfficientOrder2_iff_exists_ball_pos {S : Set U} {f : U → ι → ℝ}
    {xBar : U} :
    IsStrictLocallyEfficientOrder2 S f xBar ↔
      xBar ∈ S ∧ ∃ r > 0, IsStrictEfficientOrder2 (S ∩ Metric.ball xBar r) f xBar := by
  refine and_congr_right fun hxBar ↦ ⟨?_, ?_⟩
  · rintro ⟨N, hN, hSN⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
    exact ⟨r, hr, hSN.of_subset (Set.inter_subset_inter_right S hball)
      ⟨hxBar, Metric.mem_ball_self hr⟩⟩
  · rintro ⟨r, hr, hS⟩
    exact ⟨Metric.ball xBar r, Metric.ball_mem_nhds xBar hr, hS⟩

end PseudoMetric

section Metric

variable {U ι : Type*} [MetricSpace U] [Fintype ι]

/-- On a metric space, every strict global efficient solution of order 2 is strictly globally
Pareto efficient. -/
theorem IsStrictEfficientOrder2.isStrictEfficient {S : Set U} {f : U → ι → ℝ} {xBar : U}
    (h : IsStrictEfficientOrder2 S f xBar) : IsStrictEfficient S f xBar := by
  obtain ⟨hxBar, α, hα, hge⟩ := isStrictEfficientOrder2_iff_norm_ge.mp h
  refine isStrictEfficient_iff.mpr ⟨hxBar, fun x hx hne hle ↦ ?_⟩
  have hbound := hge x hx hne (fun j ↦ f xBar j - f x j) (fun j ↦ sub_nonneg.mpr (hle j))
  have hzero : WithLp.toLp 2 (fun j ↦ f x j - f xBar j + (f xBar j - f x j)) = 0 := by
    ext j; simp
  rw [hzero, norm_zero] at hbound
  have hpos : 0 < α * dist x xBar ^ 2 := mul_pos hα (sq_pos_of_pos (dist_pos.mpr hne))
  linarith

/-- On a metric space, every strict local efficient solution of order 2 is strictly locally
Pareto efficient. -/
theorem IsStrictLocallyEfficientOrder2.isStrictLocallyEfficient {S : Set U} {f : U → ι → ℝ}
    {xBar : U} (h : IsStrictLocallyEfficientOrder2 S f xBar) :
    IsStrictLocallyEfficient S f xBar := by
  obtain ⟨hxBar, N, hN, hSN⟩ := h
  exact ⟨hxBar, N, hN, hSN.isStrictEfficient⟩

end Metric

end StrictEfficiencyOrder2

/-! ### Sequential characterization (Jiménez 2002) -/

section SequentialCharacterization

variable {E ι : Type*} [NormedAddCommGroup E] [Fintype ι]

/-- **Sequential characterization of failure of strict local efficiency of order 2**
(Jiménez 2002): for `xBar ∈ S` in a normed space `E`, `xBar` fails to be strictly locally
efficient of order 2 on `S` if and only if there exist sequences `x k ∈ S \ {xBar}` converging to
`xBar` and `a k ∈ ℝ₊^ι` such that `(‖x k - xBar‖ ^ 2)⁻¹ • (f (x k) - f xBar + a k) → 0` in
`EuclideanSpace ℝ ι`. -/
theorem not_isStrictLocallyEfficientOrder2_iff_exists_seq {S : Set E} {f : E → ι → ℝ} {xBar : E}
    (hx : xBar ∈ S) :
    ¬ IsStrictLocallyEfficientOrder2 S f xBar ↔
      ∃ (x : ℕ → E) (a : ℕ → ι → ℝ),
        (∀ k, x k ∈ S ∧ x k ≠ xBar) ∧
        (∀ k j, 0 ≤ a k j) ∧
        Tendsto x atTop (𝓝 xBar) ∧
        Tendsto (fun k ↦ (‖x k - xBar‖ ^ 2)⁻¹ •
          WithLp.toLp 2 (fun j ↦ f (x k) j - f xBar j + a k j)) atTop (𝓝 0) := by
  constructor
  · intro hnot
    have hstep : ∀ k : ℕ, ∃ (y : E) (b : ι → ℝ),
        (y ∈ S ∧ y ≠ xBar) ∧ dist y xBar < (1 : ℝ) / ((k : ℝ) + 1) ∧
        (∀ j, 0 ≤ b j) ∧
        ‖WithLp.toLp 2 (fun j ↦ f y j - f xBar j + b j)‖ <
          ((1 : ℝ) / ((k : ℝ) + 1)) * ‖y - xBar‖ ^ 2 := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hfail : ¬ IsStrictEfficientOrder2
          (S ∩ Metric.ball xBar (1 / ((k : ℝ) + 1))) f xBar := by
        intro hord
        exact hnot (isStrictLocallyEfficientOrder2_iff_exists_ball_pos.mpr
          ⟨hx, 1 / ((k : ℝ) + 1), hk_pos, hord⟩)
      rw [isStrictEfficientOrder2_iff_norm_ge] at hfail
      push Not at hfail
      obtain ⟨y, ⟨hyS, hyball⟩, hyne, b, hb_nn, hlt⟩ :=
        hfail ⟨hx, Metric.mem_ball_self hk_pos⟩ (1 / ((k : ℝ) + 1)) hk_pos
      rw [Metric.mem_ball] at hyball
      rw [dist_eq_norm] at hlt
      exact ⟨y, b, ⟨hyS, hyne⟩, hyball, hb_nn, hlt⟩
    choose x a hxa hdist ha_nn hnorm using hstep
    refine ⟨x, a, hxa, ha_nn, ?_, ?_⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ (hdist k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hpos : 0 < ‖x k - xBar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr (hxa k).2)
      have hne0 : ‖x k - xBar‖ ≠ 0 := (norm_sub_pos_iff.mpr (hxa k).2).ne'
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      have hmul : (‖x k - xBar‖ ^ 2)⁻¹ *
          ‖WithLp.toLp 2 (fun j ↦ f (x k) j - f xBar j + a k j)‖ <
          (‖x k - xBar‖ ^ 2)⁻¹ * ((1 / ((k : ℝ) + 1)) * ‖x k - xBar‖ ^ 2) :=
        mul_lt_mul_of_pos_left (hnorm k) (inv_pos.mpr hpos)
      have hsimp : (‖x k - xBar‖ ^ 2)⁻¹ * ((1 / ((k : ℝ) + 1)) * ‖x k - xBar‖ ^ 2) =
          1 / ((k : ℝ) + 1) := by
        field_simp [hne0]
      exact (hsimp ▸ hmul).le
  · rintro ⟨x, a, hxa, ha_nn, hx_lim, hq_lim⟩ hloc
    obtain ⟨_, N, hN, hord⟩ := hloc
    obtain ⟨_, α, hα, hge⟩ := isStrictEfficientOrder2_iff_norm_ge.mp hord
    have hev_N : ∀ᶠ k in atTop, x k ∈ N := hx_lim.eventually hN
    have hnorm_lim : Tendsto (fun k ↦
        ‖(‖x k - xBar‖ ^ 2)⁻¹ •
          WithLp.toLp 2 (fun j ↦ f (x k) j - f xBar j + a k j)‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hq_lim
    have hev_lt : ∀ᶠ k in atTop,
        ‖(‖x k - xBar‖ ^ 2)⁻¹ •
          WithLp.toLp 2 (fun j ↦ f (x k) j - f xBar j + a k j)‖ < α :=
      hnorm_lim.eventually (Iio_mem_nhds hα)
    obtain ⟨k, hkN, hklt⟩ := (hev_N.and hev_lt).exists
    have hbound := hge (x k) ⟨(hxa k).1, hkN⟩ (hxa k).2 (a k) (ha_nn k)
    rw [dist_eq_norm] at hbound
    have hpos : 0 < ‖x k - xBar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr (hxa k).2)
    have hne0 : ‖x k - xBar‖ ≠ 0 := (norm_sub_pos_iff.mpr (hxa k).2).ne'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)] at hklt
    have hge_α : α ≤ (‖x k - xBar‖ ^ 2)⁻¹ *
        ‖WithLp.toLp 2 (fun j ↦ f (x k) j - f xBar j + a k j)‖ := by
      calc α = (‖x k - xBar‖ ^ 2)⁻¹ * (α * ‖x k - xBar‖ ^ 2) := by field_simp [hne0]
        _ ≤ (‖x k - xBar‖ ^ 2)⁻¹ *
            ‖WithLp.toLp 2 (fun j ↦ f (x k) j - f xBar j + a k j)‖ :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
    linarith

/-- Coordinatewise sequential characterization of failure of strict local efficiency of order 2
for `xBar ∈ S` in a normed space `E`. -/
theorem not_isStrictLocallyEfficientOrder2_iff_exists_seq_coord {S : Set E} {f : E → ι → ℝ}
    {xBar : E} (hx : xBar ∈ S) :
    ¬ IsStrictLocallyEfficientOrder2 S f xBar ↔
      ∃ (x : ℕ → E) (a : ℕ → ι → ℝ),
        (∀ k, x k ∈ S ∧ x k ≠ xBar) ∧
        (∀ k j, 0 ≤ a k j) ∧
        Tendsto x atTop (𝓝 xBar) ∧
        ∀ j, Tendsto (fun k ↦ (f (x k) j - f xBar j + a k j) / ‖x k - xBar‖ ^ 2)
          atTop (𝓝 0) := by
  rw [not_isStrictLocallyEfficientOrder2_iff_exists_seq hx]
  refine exists_congr fun x ↦ exists_congr fun a ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hpi : Tendsto (fun k ↦ (‖x k - xBar‖ ^ 2)⁻¹ •
      WithLp.toLp 2 (fun j ↦ f (x k) j - f xBar j + a k j)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ (‖x k - xBar‖ ^ 2)⁻¹ •
        fun j ↦ f (x k) j - f xBar j + a k j) atTop (𝓝 0) := by
    constructor
    · intro h
      have hc : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) :=
        PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)
      have hcomp := (hc.tendsto 0).comp h
      simpa [Function.comp_def, WithLp.ofLp_smul, WithLp.ofLp_zero] using hcomp
    · intro h
      have hc : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
        PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)
      have hcomp := (hc.tendsto 0).comp h
      simpa [Function.comp_def, WithLp.toLp_smul, WithLp.toLp_zero] using hcomp
  rw [hpi, tendsto_pi_nhds]
  refine forall_congr' fun j ↦ ?_
  have hfun : (fun k ↦ ((‖x k - xBar‖ ^ 2)⁻¹ • fun i ↦ f (x k) i - f xBar i + a k i) j) =
      fun k ↦ (f (x k) j - f xBar j + a k j) / ‖x k - xBar‖ ^ 2 := by
    ext k
    simp [div_eq_inv_mul]
  rw [hfun, Pi.zero_apply]

end SequentialCharacterization

/-! ### Positive and separating witnesses -/

section Witnesses

/-- Positive witness: `x ↦ (x ^ 2, x ^ 2)` at `0` on `Set.univ : Set ℝ` is strictly globally
efficient of order 2. -/
theorem isStrictEfficientOrder2_sq_fin_two :
    IsStrictEfficientOrder2 (Set.univ : Set ℝ) (fun x : ℝ ↦ ![x ^ 2, x ^ 2]) 0 := by
  refine isStrictEfficientOrder2_iff_norm_ge.mpr ⟨Set.mem_univ 0, 1, zero_lt_one,
    fun x _ _ a ha ↦ ?_⟩
  rw [one_mul, Real.dist_eq, sub_zero, sq_abs]
  have hle : x ^ 2 ≤ x ^ 2 - (0 : ℝ) ^ 2 + a 0 := by linarith [ha 0]
  have hcoord : |x ^ 2 - (0 : ℝ) ^ 2 + a 0| ≤
      ‖WithLp.toLp 2 (fun j : Fin 2 ↦ (![x ^ 2, x ^ 2] : Fin 2 → ℝ) j -
        (![(0 : ℝ) ^ 2, (0 : ℝ) ^ 2] : Fin 2 → ℝ) j + a j)‖ := by
    have h0 := PiLp.norm_apply_le
      (WithLp.toLp 2 (fun j : Fin 2 ↦ (![x ^ 2, x ^ 2] : Fin 2 → ℝ) j -
        (![(0 : ℝ) ^ 2, (0 : ℝ) ^ 2] : Fin 2 → ℝ) j + a j)) (0 : Fin 2)
    simpa [Real.norm_eq_abs] using h0
  exact (le_abs_self _).trans' hle |>.trans hcoord

/-- Separating witness: `x ↦ (x ^ 4, x ^ 4)` at `0` on `Set.univ : Set ℝ` is strictly globally
Pareto efficient (hence strictly locally Pareto efficient) yet fails strict local efficiency of
order 2. -/
theorem isStrictEfficient_pow_four_not_order2_fin_two :
    IsStrictEfficient (Set.univ : Set ℝ) (fun x : ℝ ↦ ![x ^ 4, x ^ 4]) 0 ∧
      ¬ IsStrictLocallyEfficientOrder2 (Set.univ : Set ℝ) (fun x : ℝ ↦ ![x ^ 4, x ^ 4]) 0 := by
  constructor
  · refine isStrictEfficient_iff.mpr ⟨Set.mem_univ 0, fun x _ hne hle ↦ ?_⟩
    have h0 : x ^ 4 ≤ (0 : ℝ) ^ 4 := by simpa using hle 0
    have hpos : (0 : ℝ) < x ^ 4 := by
      have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hne
      nlinarith [show x ^ 4 = (x ^ 2) ^ 2 by ring]
    linarith [show (0 : ℝ) ^ 4 = 0 by norm_num]
  · rw [not_isStrictLocallyEfficientOrder2_iff_exists_seq_coord (Set.mem_univ 0)]
    refine ⟨fun k : ℕ ↦ 1 / ((k : ℝ) + 1), fun _ _ ↦ 0, ?_, fun _ _ ↦ le_rfl,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun j ↦ ?_⟩
    · intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨Set.mem_univ _, hk_pos.ne'⟩
    · have hfun : (fun k : ℕ ↦
          ((![(1 / ((k : ℝ) + 1)) ^ 4, (1 / ((k : ℝ) + 1)) ^ 4] : Fin 2 → ℝ) j -
            (![(0 : ℝ) ^ 4, (0 : ℝ) ^ 4] : Fin 2 → ℝ) j + 0) /
          ‖1 / ((k : ℝ) + 1) - (0 : ℝ)‖ ^ 2) =
          fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2 := by
        ext k
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        fin_cases j <;>
          simp [Real.norm_eq_abs] <;>
          field_simp [hk_pos.ne']
      rw [hfun]
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2

end Witnesses

end PaperLib.Multiobjective
