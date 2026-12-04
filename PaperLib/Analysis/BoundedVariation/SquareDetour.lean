/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Analysis.BoundedVariation.CubeSlicing
import TauCeti.Topology.Path.Variation

/-!
# 2D Axis-Aligned Square-Complement Detours

This module develops planar avoidance of finite square families and compact sets of small
`1`-dimensional Hausdorff measure inside an open axis-aligned square
`Q = (x₀, x₀ + δ) × (y₀, y₀ + δ)` in `EuclideanSpace ℝ (Fin 2)`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.BoundedVariation.closedAxisSquare`: closed axis-aligned square
  `[a, a + s] × [b, b + s]` in `EuclideanSpace ℝ (Fin 2)`.
- `PaperLib.Analysis.BoundedVariation.openAxisSquare`: open axis-aligned square
  `(x₀, x₀ + δ) × (y₀, y₀ + δ)` in `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `PaperLib.Analysis.BoundedVariation.isClosed_closedAxisSquare`,
  `PaperLib.Analysis.BoundedVariation.isCompact_closedAxisSquare`,
  `PaperLib.Analysis.BoundedVariation.measurableSet_closedAxisSquare`,
  `PaperLib.Analysis.BoundedVariation.convex_closedAxisSquare`,
  `PaperLib.Analysis.BoundedVariation.volume_closedAxisSquare`: topological, convexity,
  measurability, and Lebesgue area properties of closed axis-aligned squares.
- `PaperLib.Analysis.BoundedVariation.isOpen_openAxisSquare`,
  `PaperLib.Analysis.BoundedVariation.measurableSet_openAxisSquare`,
  `PaperLib.Analysis.BoundedVariation.convex_openAxisSquare`,
  `PaperLib.Analysis.BoundedVariation.volume_openAxisSquare`: topological, convexity,
  measurability, and Lebesgue area properties of open axis-aligned squares.
- `PaperLib.Analysis.BoundedVariation.exists_pairwiseDisjoint_squares_covering`: merges any
  finite family of closed axis-aligned squares into pairwise disjoint closed axis-aligned squares
  without increasing the sum of side lengths.
- `PaperLib.Analysis.BoundedVariation.exists_curve_avoiding_disjoint_squares`: proves that
  removing pairwise disjoint closed axis-aligned squares of total side length `< δ / 4` from
  `openAxisSquare x₀ y₀ δ` leaves an open path-connected domain `D` in which any two points
  `x, y ∈ D` are joined by a curve of length at most `dist x y + 4 * ∑ j, s j + η`.
- `exists_open_pathConnected_avoiding_compact_of_hausdorffMeasure_le`
  (in `PaperLib.Analysis.BoundedVariation`): Hausdorff-1 cover and detour corollary for compact
  sets `K` with `μH[1] K < ENNReal.ofReal L` and `16 * L < δ`.
- `PaperLib.Analysis.BoundedVariation.not_isPathConnected_openAxisSquare_sdiff_wall`: barrier
  counterexample showing that without the small-measure condition, a compact horizontal segment
  disconnects `openAxisSquare 0 0 4`.

## References

* [P. Mattila, *Geometry of sets and measures in Euclidean spaces*][mattila1995] (1995), Cambridge
  Studies in Advanced Mathematics 44, xii+343, Chapter 4 & Chapter 5, doi:10.1017/cbo9780511623813,
  ISBN 0-521-46576-1.
* [L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of
  functions*][lawrenceronald2025] (2025), Boca Raton, FL: CRC Press, Chapter 2 & Chapter 5,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.Analysis.BoundedVariation

section SquareComplementDetour

/-- The closed axis-aligned square `[a, a + s] × [b, b + s]` in `EuclideanSpace ℝ (Fin 2)`. -/
def closedAxisSquare (a b s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a ≤ x 0 ∧ x 0 ≤ a + s ∧ b ≤ x 1 ∧ x 1 ≤ b + s}

/-- Definitional expansion of `PaperLib.Analysis.BoundedVariation.closedAxisSquare`. -/
theorem closedAxisSquare_def (a b s : ℝ) :
    closedAxisSquare a b s = {x | a ≤ x 0 ∧ x 0 ≤ a + s ∧ b ≤ x 1 ∧ x 1 ≤ b + s} := by
  rfl

/-- Membership characterization for `PaperLib.Analysis.BoundedVariation.closedAxisSquare`. -/
theorem mem_closedAxisSquare_iff {a b s : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedAxisSquare a b s ↔ a ≤ x 0 ∧ x 0 ≤ a + s ∧ b ≤ x 1 ∧ x 1 ≤ b + s := by
  rfl

/-- First coordinate bound for a point in `closedAxisSquare a b s`. -/
theorem fst_mem_Icc_of_mem_closedAxisSquare {a b s : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedAxisSquare a b s) : x 0 ∈ Icc a (a + s) :=
  ⟨hx.1, hx.2.1⟩

/-- Second coordinate bound for a point in `closedAxisSquare a b s`. -/
theorem snd_mem_Icc_of_mem_closedAxisSquare {a b s : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedAxisSquare a b s) : x 1 ∈ Icc b (b + s) :=
  ⟨hx.2.2.1, hx.2.2.2⟩

/-- A closed axis-aligned square of negative side length is empty. -/
theorem closedAxisSquare_eq_empty_of_lt {a b s : ℝ} (hs : s < 0) :
    closedAxisSquare a b s = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ by linarith [hx.1, hx.2.1]

/-- The open axis-aligned square `(x₀, x₀ + δ) × (y₀, y₀ + δ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def openAxisSquare (x₀ y₀ δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x₀ < x 0 ∧ x 0 < x₀ + δ ∧ y₀ < x 1 ∧ x 1 < y₀ + δ}

/-- Definitional expansion of `PaperLib.Analysis.BoundedVariation.openAxisSquare`. -/
theorem openAxisSquare_def (x₀ y₀ δ : ℝ) :
    openAxisSquare x₀ y₀ δ = {x | x₀ < x 0 ∧ x 0 < x₀ + δ ∧ y₀ < x 1 ∧ x 1 < y₀ + δ} := by
  rfl

/-- Membership characterization for `PaperLib.Analysis.BoundedVariation.openAxisSquare`. -/
theorem mem_openAxisSquare_iff {x₀ y₀ δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openAxisSquare x₀ y₀ δ ↔ x₀ < x 0 ∧ x 0 < x₀ + δ ∧ y₀ < x 1 ∧ x 1 < y₀ + δ := by
  rfl

/-- First coordinate bound for a point in `openAxisSquare x₀ y₀ δ`. -/
theorem fst_mem_Ioo_of_mem_openAxisSquare {x₀ y₀ δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openAxisSquare x₀ y₀ δ) : x 0 ∈ Ioo x₀ (x₀ + δ) :=
  ⟨hx.1, hx.2.1⟩

/-- Second coordinate bound for a point in `openAxisSquare x₀ y₀ δ`. -/
theorem snd_mem_Ioo_of_mem_openAxisSquare {x₀ y₀ δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openAxisSquare x₀ y₀ δ) : x 1 ∈ Ioo y₀ (y₀ + δ) :=
  ⟨hx.2.2.1, hx.2.2.2⟩

/-- An open axis-aligned square of nonpositive side length is empty. -/
theorem openAxisSquare_eq_empty_of_nonpos {x₀ y₀ δ : ℝ} (hδ : δ ≤ 0) :
    openAxisSquare x₀ y₀ δ = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ by linarith [hx.1, hx.2.1]

/-- Every open axis-aligned square is contained in the corresponding closed square. -/
theorem openAxisSquare_subset_closedAxisSquare (a b s : ℝ) :
    openAxisSquare a b s ⊆ closedAxisSquare a b s :=
  fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩

private lemma closedAxisSquare_eq_inter_proj (a b s : ℝ) :
    closedAxisSquare a b s =
      (EuclideanSpace.proj 0 ⁻¹' Icc a (a + s)) ∩
        (EuclideanSpace.proj 1 ⁻¹' Icc b (b + s)) := by
  ext x
  simp only [mem_closedAxisSquare_iff, mem_inter_iff, mem_preimage, mem_Icc]
  change (a ≤ x 0 ∧ x 0 ≤ a + s ∧ b ≤ x 1 ∧ x 1 ≤ b + s) ↔
    ((a ≤ x 0 ∧ x 0 ≤ a + s) ∧ (b ≤ x 1 ∧ x 1 ≤ b + s))
  tauto

private lemma openAxisSquare_eq_inter_proj (x₀ y₀ δ : ℝ) :
    openAxisSquare x₀ y₀ δ =
      (EuclideanSpace.proj 0 ⁻¹' Ioo x₀ (x₀ + δ)) ∩
        (EuclideanSpace.proj 1 ⁻¹' Ioo y₀ (y₀ + δ)) := by
  ext x
  simp only [mem_openAxisSquare_iff, mem_inter_iff, mem_preimage, mem_Ioo]
  change (x₀ < x 0 ∧ x 0 < x₀ + δ ∧ y₀ < x 1 ∧ x 1 < y₀ + δ) ↔
    ((x₀ < x 0 ∧ x 0 < x₀ + δ) ∧ (y₀ < x 1 ∧ x 1 < y₀ + δ))
  tauto

private lemma volume_preimage_proj_inter {s₀ s₁ : Set ℝ}
    (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁) :
    volume ((EuclideanSpace.proj 0 ⁻¹' s₀) ∩ (EuclideanSpace.proj 1 ⁻¹' s₁) :
        Set (EuclideanSpace ℝ (Fin 2))) = volume s₀ * volume s₁ := by
  have heq : ((EuclideanSpace.proj 0 ⁻¹' s₀) ∩ (EuclideanSpace.proj 1 ⁻¹' s₁) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      WithLp.ofLp ⁻¹' Set.pi univ (fun i : Fin 2 ↦ ![s₀, s₁] i) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, Set.mem_pi, mem_univ, forall_true_left,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi (Fin.forall_fin_two.2 ⟨hs₀, hs₁⟩)).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Every `closedAxisSquare a b s` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_closedAxisSquare (a b s : ℝ) : IsClosed (closedAxisSquare a b s) := by
  rw [closedAxisSquare_eq_inter_proj]
  exact (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)

/-- Every `closedAxisSquare a b s` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_closedAxisSquare (a b s : ℝ) : IsCompact (closedAxisSquare a b s) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph
  have heq : closedAxisSquare a b s =
      e ⁻¹' Set.pi univ (fun i : Fin 2 ↦ ![Icc a (a + s), Icc b (b + s)] i) := by
    ext x
    simp only [e, mem_closedAxisSquare_iff, mem_preimage, Set.mem_pi, mem_univ,
      forall_true_left, Fin.forall_fin_two, ContinuousLinearEquiv.coe_toHomeomorph,
      PiLp.coe_continuousLinearEquiv, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc]
    tauto
  rw [heq]
  exact e.isCompact_preimage.2 (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc)

/-- Every `closedAxisSquare a b s` is measurable. -/
@[measurability]
theorem measurableSet_closedAxisSquare (a b s : ℝ) : MeasurableSet (closedAxisSquare a b s) :=
  (isClosed_closedAxisSquare a b s).measurableSet

/-- Every `closedAxisSquare a b s` is convex. -/
theorem convex_closedAxisSquare (a b s : ℝ) : Convex ℝ (closedAxisSquare a b s) := by
  rw [closedAxisSquare_eq_inter_proj]
  exact ((convex_Icc a (a + s)).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Icc b (b + s)).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

/-- Every `openAxisSquare x₀ y₀ δ` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openAxisSquare (x₀ y₀ δ : ℝ) : IsOpen (openAxisSquare x₀ y₀ δ) := by
  rw [openAxisSquare_eq_inter_proj]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

/-- Every `openAxisSquare x₀ y₀ δ` is measurable. -/
@[measurability]
theorem measurableSet_openAxisSquare (x₀ y₀ δ : ℝ) : MeasurableSet (openAxisSquare x₀ y₀ δ) :=
  (isOpen_openAxisSquare x₀ y₀ δ).measurableSet

/-- Every `openAxisSquare x₀ y₀ δ` is convex. -/
theorem convex_openAxisSquare (x₀ y₀ δ : ℝ) : Convex ℝ (openAxisSquare x₀ y₀ δ) := by
  rw [openAxisSquare_eq_inter_proj]
  exact ((convex_Ioo x₀ (x₀ + δ)).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo y₀ (y₀ + δ)).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

/-- The Lebesgue area of `closedAxisSquare a b s` (`0 ≤ s`) is `ENNReal.ofReal (s ^ 2)`. -/
theorem volume_closedAxisSquare (a b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    volume (closedAxisSquare a b s) = ENNReal.ofReal (s ^ 2) := by
  rw [closedAxisSquare_eq_inter_proj,
    volume_preimage_proj_inter measurableSet_Icc measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, add_sub_cancel_left, sq,
    ← ENNReal.ofReal_mul hs]

/-- The Lebesgue area of `openAxisSquare x₀ y₀ δ` (`0 ≤ δ`) is `ENNReal.ofReal (δ ^ 2)`. -/
theorem volume_openAxisSquare (x₀ y₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (openAxisSquare x₀ y₀ δ) = ENNReal.ofReal (δ ^ 2) := by
  rw [openAxisSquare_eq_inter_proj,
    volume_preimage_proj_inter measurableSet_Ioo measurableSet_Ioo,
    Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left, sq,
    ← ENNReal.ofReal_mul hδ]

/-- Two intersecting closed axis-aligned squares can be enclosed in a single closed axis-aligned
square whose side length is at most the sum of their side lengths. -/
private lemma exists_closedAxisSquare_superset_of_nonempty_inter
    {a₁ b₁ s₁ a₂ b₂ s₂ : ℝ} (hs₁ : 0 < s₁) (_hs₂ : 0 < s₂)
    (hne : (closedAxisSquare a₁ b₁ s₁ ∩ closedAxisSquare a₂ b₂ s₂).Nonempty) :
    ∃ a b s, 0 < s ∧ s ≤ s₁ + s₂ ∧
      closedAxisSquare a₁ b₁ s₁ ∪ closedAxisSquare a₂ b₂ s₂ ⊆ closedAxisSquare a b s := by
  obtain ⟨z, hz₁, hz₂⟩ := hne
  let a := min a₁ a₂
  let b := min b₁ b₂
  let w := max (a₁ + s₁) (a₂ + s₂) - a
  let h := max (b₁ + s₁) (b₂ + s₂) - b
  have hw_le : w ≤ s₁ + s₂ := by
    dsimp only [w, a]
    rcases min_cases a₁ a₂ with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases max_cases (a₁ + s₁) (a₂ + s₂) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      linarith [hz₁.1, hz₁.2.1, hz₂.1, hz₂.2.1]
  have hh_le : h ≤ s₁ + s₂ := by
    dsimp only [h, b]
    rcases min_cases b₁ b₂ with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      rcases max_cases (b₁ + s₁) (b₂ + s₂) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      linarith [hz₁.2.2.1, hz₁.2.2.2, hz₂.2.2.1, hz₂.2.2.2]
  have hw_pos : 0 < w := by
    dsimp only [w]
    linarith [min_le_left a₁ a₂, le_max_left (a₁ + s₁) (a₂ + s₂)]
  refine ⟨a, b, max w h, lt_max_of_lt_left hw_pos, max_le hw_le hh_le, ?_⟩
  rintro x (hx | hx)
  · refine ⟨(min_le_left _ _).trans hx.1, ?_, (min_le_left _ _).trans hx.2.2.1, ?_⟩
    · dsimp only [w] at *; linarith [hx.2.1, le_max_left (a₁ + s₁) (a₂ + s₂), le_max_left w h]
    · dsimp only [h] at *; linarith [hx.2.2.2, le_max_left (b₁ + s₁) (b₂ + s₂), le_max_right w h]
  · refine ⟨(min_le_right _ _).trans hx.1, ?_, (min_le_right _ _).trans hx.2.2.1, ?_⟩
    · dsimp only [w] at *; linarith [hx.2.1, le_max_right (a₁ + s₁) (a₂ + s₂), le_max_left w h]
    · dsimp only [h] at *; linarith [hx.2.2.2, le_max_right (b₁ + s₁) (b₂ + s₂), le_max_right w h]

/-- **Square Merging Lemma.** Any finite family of `n` closed axis-aligned squares of positive side
lengths `s i` can be merged into `M ≤ n` pairwise disjoint closed axis-aligned squares of positive
side lengths `s' j` covering their union and satisfying `∑ j, s' j ≤ ∑ i, s i`. -/
theorem exists_pairwiseDisjoint_squares_covering
    (n : ℕ) (a b s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ (M : ℕ) (a' b' s' : Fin M → ℝ),
      M ≤ n ∧ (∀ j, 0 < s' j) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (closedAxisSquare (a' j₁) (b' j₁) (s' j₁))
        (closedAxisSquare (a' j₂) (b' j₂) (s' j₂))) ∧
      (⋃ i, closedAxisSquare (a i) (b i) (s i)) ⊆
        (⋃ j, closedAxisSquare (a' j) (b' j) (s' j)) ∧
      ∑ j, s' j ≤ ∑ i, s i := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hpair : Pairwise (fun i₁ i₂ ↦
        Disjoint (closedAxisSquare (a i₁) (b i₁) (s i₁))
          (closedAxisSquare (a i₂) (b i₂) (s i₂)))
    · exact ⟨n, a, b, s, le_rfl, hs, hpair, Subset.rfl, le_rfl⟩
    · simp only [Pairwise, not_forall] at hpair
      obtain ⟨i₁, i₂, hne, hndisj⟩ := hpair
      rw [Set.not_disjoint_iff_nonempty_inter] at hndisj
      rcases n with _ | m
      · exact Fin.elim0 i₁
      obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hne
      obtain ⟨am, bm, sm, hsm_pos, hsm_le, hsm_cov⟩ :=
        exists_closedAxisSquare_superset_of_nonempty_inter (hs i₁) (hs i₂) hndisj
      let a₁ : Fin m → ℝ := Function.update (a ∘ i₂.succAbove) k₀ am
      let b₁ : Fin m → ℝ := Function.update (b ∘ i₂.succAbove) k₀ bm
      let s₁ : Fin m → ℝ := Function.update (s ∘ i₂.succAbove) k₀ sm
      have hs₁_pos (k : Fin m) : 0 < s₁ k := by
        by_cases hk : k = k₀
        · subst hk; simp [s₁, hsm_pos]
        · simp [s₁, hk, hs]
      obtain ⟨M, a', b', s', hMm, hs'_pos, hdisj', hcov', hsum'⟩ :=
        ih m (Nat.lt_succ_self m) a₁ b₁ s₁ hs₁_pos
      have h_eq_k₀ : closedAxisSquare am bm sm ⊆ ⋃ j, closedAxisSquare (a₁ j) (b₁ j) (s₁ j) := by
        simpa [a₁, b₁, s₁] using subset_iUnion (fun j ↦ closedAxisSquare (a₁ j) (b₁ j) (s₁ j)) k₀
      refine ⟨M, a', b', s', hMm.trans (Nat.le_succ m), hs'_pos, hdisj', ?_, ?_⟩
      · refine (iUnion_subset fun i ↦ ?_).trans hcov'
        by_cases hi2 : i = i₂
        · subst hi2; exact (subset_union_right.trans hsm_cov).trans h_eq_k₀
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi2
          by_cases hk : k = k₀
          · rw [hk, hk₀]; exact (subset_union_left.trans hsm_cov).trans h_eq_k₀
          · simpa [a₁, b₁, s₁, hk] using
              subset_iUnion (fun j ↦ closedAxisSquare (a₁ j) (b₁ j) (s₁ j)) k
      · refine hsum'.trans ?_
        rw [Fin.sum_univ_succAbove s i₂, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        simp only [s₁, Function.update_self, hk₀]
        rw [Finset.sum_congr rfl fun x hx ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hx) sm (s ∘ i₂.succAbove)]
        simp only [Function.comp_apply]; linarith

private lemma eVariationOn_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : eVariationOn (Path.segment x y) univ = edist x y := by
  rw [← (Path.segment x y).eVariationOn_extend,
    eVariationOn.eq_of_eqOn (Path.eqOn_extend_segment x y),
    (TauCeti.isGeodesicSegment_lineMap x y).eVariationOn_eq]

private def vec2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u, v]

private lemma dist_vec2_eq_abs_left (u₁ u₂ v : ℝ) :
    dist (vec2 u₁ v) (vec2 u₂ v) = |u₁ - u₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [vec2, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma dist_vec2_eq_abs_right (u v₁ v₂ : ℝ) :
    dist (vec2 u v₁) (vec2 u v₂) = |v₁ - v₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [vec2, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma exists_path_boundary_square_inter_openAxisSquare
    {x₀ y₀ δ a b w : ℝ} (hw : 0 < w) (hwδ : w < δ / 2)
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hpB : p ∈ closedAxisSquare a b w) (hpO : p ∉ openAxisSquare a b w)
    (hpQ : p ∈ openAxisSquare x₀ y₀ δ)
    (hqB : q ∈ closedAxisSquare a b w) (hqO : q ∉ openAxisSquare a b w)
    (hqQ : q ∈ openAxisSquare x₀ y₀ δ) :
    ∃ γ : Path p q,
      range γ ⊆ (closedAxisSquare a b w \ openAxisSquare a b w) ∩ openAxisSquare x₀ y₀ δ ∧
      eVariationOn γ univ ≤ ENNReal.ofReal (4 * w) := by
  -- Step 1: Select an interior corner `c = (uStar, vStar)` of the boundary of `B` inside `Q`.
  let uStar : ℝ := if x₀ < a then a else a + w
  let vStar : ℝ := if y₀ < b then b else b + w
  have huStar_side : uStar = a ∨ uStar = a + w := by dsimp only [uStar]; split_ifs <;> simp
  have hvStar_side : vStar = b ∨ vStar = b + w := by dsimp only [vStar]; split_ifs <;> simp
  have huB : a ≤ uStar ∧ uStar ≤ a + w := by
    rcases huStar_side with h | h <;> constructor <;> linarith
  have hvB : b ≤ vStar ∧ vStar ≤ b + w := by
    rcases hvStar_side with h | h <;> constructor <;> linarith
  have huStar_Q : x₀ < uStar ∧ uStar < x₀ + δ := by
    dsimp only [uStar]; split_ifs with hxa
    · exact ⟨hxa, by linarith [hpB.1, hpQ.2.1]⟩
    · exact ⟨by linarith [hpB.2.1, hpQ.1], by linarith [hpB.1, hpQ.2.1]⟩
  have hvStar_Q : y₀ < vStar ∧ vStar < y₀ + δ := by
    dsimp only [vStar]; split_ifs with hyb
    · exact ⟨hyb, by linarith [hpB.2.2.1, hpQ.2.2.2]⟩
    · exact ⟨by linarith [hpB.2.2.2, hpQ.2.2.1], by linarith [hpB.2.2.1, hpQ.2.2.2]⟩
  let c : EuclideanSpace ℝ (Fin 2) := vec2 uStar vStar
  have hcB : c ∈ closedAxisSquare a b w := ⟨huB.1, huB.2, hvB.1, hvB.2⟩
  have hcQ : c ∈ openAxisSquare x₀ y₀ δ := ⟨huStar_Q.1, huStar_Q.2, hvStar_Q.1, hvStar_Q.2⟩
  -- Step 2: Any segment along a fixed coordinate face of `B` stays in `(∂B) ∩ Q`.
  have hseg_bdry {r s : EuclideanSpace ℝ (Fin 2)}
      (hrB : r ∈ closedAxisSquare a b w) (hrQ : r ∈ openAxisSquare x₀ y₀ δ)
      (hsB : s ∈ closedAxisSquare a b w) (hsQ : s ∈ openAxisSquare x₀ y₀ δ)
      (hside : (r 0 = s 0 ∧ (r 0 = a ∨ r 0 = a + w)) ∨ (r 1 = s 1 ∧ (r 1 = b ∨ r 1 = b + w))) :
      range (Path.segment r s) ⊆
        (closedAxisSquare a b w \ openAxisSquare a b w) ∩ openAxisSquare x₀ y₀ δ := by
    rw [Path.range_segment]
    intro y hy
    have hyQ : y ∈ openAxisSquare x₀ y₀ δ :=
      (convex_openAxisSquare x₀ y₀ δ).segment_subset hrQ hsQ hy
    have hyB : y ∈ closedAxisSquare a b w :=
      (convex_closedAxisSquare a b w).segment_subset hrB hsB hy
    refine ⟨⟨hyB, fun ho ↦ ?_⟩, hyQ⟩
    obtain ⟨u, v, _, _, huv, rfl⟩ := hy
    have hyi (i : Fin 2) : (u • r + v • s) i = u * r i + v * s i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hside with ⟨heq0, ha0 | ha0⟩ | ⟨heq1, hb1 | hb1⟩
    · exact ho.1.ne' (by rw [hyi 0, ← heq0, ha0, ← add_mul, huv, one_mul])
    · exact ho.2.1.ne (by rw [hyi 0, ← heq0, ha0, ← add_mul, huv, one_mul])
    · exact ho.2.2.1.ne' (by rw [hyi 1, ← heq1, hb1, ← add_mul, huv, one_mul])
    · exact ho.2.2.2.ne (by rw [hyi 1, ← heq1, hb1, ← add_mul, huv, one_mul])
  -- Step 3: Route any boundary point `z ∈ (∂B) ∩ Q` to `c` in ≤ 2 segments of total length ≤ `2w`.
  have hroute (z : EuclideanSpace ℝ (Fin 2)) (hzB : z ∈ closedAxisSquare a b w)
      (hzO : z ∉ openAxisSquare a b w) (hzQ : z ∈ openAxisSquare x₀ y₀ δ) :
      ∃ γz : Path z c,
        range γz ⊆ (closedAxisSquare a b w \ openAxisSquare a b w) ∩ openAxisSquare x₀ y₀ δ ∧
        eVariationOn γz univ ≤ ENNReal.ofReal (2 * w) := by
    have hz_eq : z = vec2 (z 0) (z 1) := by ext i; fin_cases i <;> rfl
    have hz_side : (z 0 = a ∨ z 0 = a + w) ∨ (z 1 = b ∨ z 1 = b + w) := by
      by_contra hnot; push Not at hnot
      exact hzO ⟨lt_of_le_of_ne hzB.1 hnot.1.1.symm, lt_of_le_of_ne hzB.2.1 hnot.1.2,
        lt_of_le_of_ne hzB.2.2.1 hnot.2.1.symm, lt_of_le_of_ne hzB.2.2.2 hnot.2.2⟩
    have h_u : |z 0 - uStar| ≤ w :=
      abs_le.2 ⟨by linarith [hzB.1, huB.2], by linarith [hzB.2.1, huB.1]⟩
    have h_v : |z 1 - vStar| ≤ w :=
      abs_le.2 ⟨by linarith [hzB.2.2.1, hvB.2], by linarith [hzB.2.2.2, hvB.1]⟩
    rcases hz_side with hz0 | hz1
    · let m := vec2 (z 0) vStar
      have hmB : m ∈ closedAxisSquare a b w := ⟨hzB.1, hzB.2.1, hvB.1, hvB.2⟩
      have hmQ : m ∈ openAxisSquare x₀ y₀ δ := ⟨hzQ.1, hzQ.2.1, hvStar_Q.1, hvStar_Q.2⟩
      refine ⟨(Path.segment z m).trans (Path.segment m c), ?_, ?_⟩
      · rw [Path.trans_range, union_subset_iff]
        exact ⟨hseg_bdry hzB hzQ hmB hmQ (Or.inl ⟨rfl, hz0⟩),
          hseg_bdry hmB hmQ hcB hcQ (Or.inr ⟨rfl, hvStar_side⟩)⟩
      · rw [Path.eVariationOn_trans, eVariationOn_segment, eVariationOn_segment, edist_dist,
          edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        have hd1 : dist z m = |z 1 - vStar| := by rw [hz_eq]; exact dist_vec2_eq_abs_right _ _ _
        have hd2 : dist m c = |z 0 - uStar| := dist_vec2_eq_abs_left _ _ _
        exact ENNReal.ofReal_le_ofReal (by linarith)
    · let m := vec2 uStar (z 1)
      have hmB : m ∈ closedAxisSquare a b w := ⟨huB.1, huB.2, hzB.2.2.1, hzB.2.2.2⟩
      have hmQ : m ∈ openAxisSquare x₀ y₀ δ := ⟨huStar_Q.1, huStar_Q.2, hzQ.2.2.1, hzQ.2.2.2⟩
      refine ⟨(Path.segment z m).trans (Path.segment m c), ?_, ?_⟩
      · rw [Path.trans_range, union_subset_iff]
        exact ⟨hseg_bdry hzB hzQ hmB hmQ (Or.inr ⟨rfl, hz1⟩),
          hseg_bdry hmB hmQ hcB hcQ (Or.inl ⟨rfl, huStar_side⟩)⟩
      · rw [Path.eVariationOn_trans, eVariationOn_segment, eVariationOn_segment, edist_dist,
          edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        have hd1 : dist z m = |z 0 - uStar| := by rw [hz_eq]; exact dist_vec2_eq_abs_left _ _ _
        have hd2 : dist m c = |z 1 - vStar| := dist_vec2_eq_abs_right _ _ _
        exact ENNReal.ofReal_le_ofReal (by linarith)
  -- Step 4: Concatenate routes `p → c → q`.
  obtain ⟨γp, hγp_sub, hγp_len⟩ := hroute p hpB hpO hpQ
  obtain ⟨γq, hγq_sub, hγq_len⟩ := hroute q hqB hqO hqQ
  refine ⟨γp.trans γq.symm, ?_, ?_⟩
  · rw [Path.trans_range, Path.symm_range, union_subset_iff]; exact ⟨hγp_sub, hγq_sub⟩
  · rw [Path.eVariationOn_trans, Path.eVariationOn_symm]
    calc eVariationOn γp univ + eVariationOn γq univ
        ≤ ENNReal.ofReal (2 * w) + ENNReal.ofReal (2 * w) := add_le_add hγp_len hγq_len
      _ = ENNReal.ofReal (4 * w) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma exists_detour_exit_points
    {M : ℕ} {a' b' w : Fin M → ℝ}
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint (closedAxisSquare (a' j₁) (b' j₁) (w j₁))
        (closedAxisSquare (a' j₂) (b' j₂) (w j₂)))
    {J : Finset (Fin M)} {x y : EuclideanSpace ℝ (Fin 2)}
    (hxB : ∀ j, x ∉ closedAxisSquare (a' j) (b' j) (w j))
    (hyB : ∀ j, y ∉ closedAxisSquare (a' j) (b' j) (w j))
    (hJ_hit : ∀ j, (segment ℝ x y ∩ closedAxisSquare (a' j) (b' j) (w j)).Nonempty → j ∈ J)
    (hhit : ∃ j, (segment ℝ x y ∩ closedAxisSquare (a' j) (b' j) (w j)).Nonempty) :
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap x y
    ∃ (j₁ : Fin M) (t₁ t₂ t₃ : ℝ),
      j₁ ∈ J ∧ t₁ ∈ Icc (0 : ℝ) 1 ∧ t₂ ∈ Icc (0 : ℝ) 1 ∧ t₃ ∈ Icc (0 : ℝ) 1 ∧
      0 < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < t₃ ∧ t₃ < 1 ∧
      φ t₁ ∈ closedAxisSquare (a' j₁) (b' j₁) (w j₁) ∧
      φ t₁ ∉ openAxisSquare (a' j₁) (b' j₁) (w j₁) ∧
      φ t₂ ∈ closedAxisSquare (a' j₁) (b' j₁) (w j₁) ∧
      φ t₂ ∉ openAxisSquare (a' j₁) (b' j₁) (w j₁) ∧
      (∀ j, φ t₃ ∉ closedAxisSquare (a' j) (b' j) (w j)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t < t₁ → ∀ j, φ t ∉ closedAxisSquare (a' j) (b' j) (w j)) ∧
      (∀ t ∈ Icc t₂ t₃, t ≠ t₂ → t ≤ 1 →
        φ t ∉ closedAxisSquare (a' j₁) (b' j₁) (w j₁)) ∧
      (∀ t ∈ Icc t₂ t₃, ∀ j ≠ j₁, φ t ∉ closedAxisSquare (a' j) (b' j) (w j)) ∧
      (∀ j, (segment ℝ (φ t₃) y ∩ closedAxisSquare (a' j) (b' j) (w j)).Nonempty →
        j ∈ J.erase j₁) := by
  classical
  -- Step 1: First hitting time `t₁` of `⋃ j, B j`, identifying the first obstacle `j₁`.
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap x y
  have hφc : Continuous φ := AffineMap.lineMap_continuous
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j : Fin M, closedAxisSquare (a' j) (b' j) (w j)
  have hU_closed : IsClosed U :=
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closedAxisSquare _ _ _
  let T : Set ℝ := Icc (0 : ℝ) 1 ∩ φ ⁻¹' U
  have hT_compact : IsCompact T := isCompact_Icc.inter_right (hU_closed.preimage hφc)
  obtain ⟨j₀, z₀, hz₀_seg, hz₀_B⟩ := hhit
  rw [segment_eq_image_lineMap] at hz₀_seg
  obtain ⟨t₀, ht₀I, rfl⟩ := hz₀_seg
  set t₁ : ℝ := sInf T
  have ht₁_mem : t₁ ∈ T :=
    hT_compact.isClosed.csInf_mem ⟨t₀, ht₀I, mem_iUnion.2 ⟨j₀, hz₀_B⟩⟩ hT_compact.bddBelow
  have ht₁_I : t₁ ∈ Icc (0 : ℝ) 1 := ht₁_mem.1
  obtain ⟨j₁, hφt₁_B⟩ := mem_iUnion.1 ht₁_mem.2
  have hj₁J : j₁ ∈ J := hJ_hit j₁ ⟨φ t₁,
    segment_eq_image_lineMap ℝ x y ▸ mem_image_of_mem _ ht₁_I, hφt₁_B⟩
  -- Step 2: Last hitting time `t₂` of `B j₁`, showing `φ t₁` and `φ t₂` lie on `∂(B j₁)`.
  let T₁ : Set ℝ := Icc (0 : ℝ) 1 ∩ φ ⁻¹' closedAxisSquare (a' j₁) (b' j₁) (w j₁)
  have hT₁_compact : IsCompact T₁ := isCompact_Icc.inter_right
    ((isClosed_closedAxisSquare _ _ _).preimage hφc)
  set t₂ : ℝ := sSup T₁
  have ht₂_mem : t₂ ∈ T₁ :=
    hT₁_compact.isClosed.csSup_mem ⟨t₁, ht₁_I, hφt₁_B⟩ hT₁_compact.bddAbove
  have ht₂_I : t₂ ∈ Icc (0 : ℝ) 1 := ht₂_mem.1
  have ht₁_le_t₂ : t₁ ≤ t₂ := le_csSup hT₁_compact.bddAbove ⟨ht₁_I, hφt₁_B⟩
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_I.1 fun h0 ↦
    hxB j₁ (by simpa [φ, ← h0] using hφt₁_B)
  have ht₂_lt1 : t₂ < 1 := lt_of_le_of_ne ht₂_I.2 fun h1 ↦
    hyB j₁ (by simpa [φ, h1] using ht₂_mem.2)
  have hpO : φ t₁ ∉ openAxisSquare (a' j₁) (b' j₁) (w j₁) := fun hp_in ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1
      (((isOpen_openAxisSquare _ _ _).preimage hφc).mem_nhds hp_in)
    set t' := max (t₁ / 2) (t₁ - r / 2)
    have ht'_lt : t' < t₁ := max_lt (half_lt_self ht₁_pos) (by linarith)
    have ht'_ball : t' ∈ ball t₁ r := by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht'_lt)]
      linarith [le_max_right (t₁ / 2) (t₁ - r / 2)]
    exact ht'_lt.not_ge (csInf_le hT_compact.bddBelow ⟨⟨by positivity, ht'_lt.le.trans ht₁_I.2⟩,
      mem_iUnion.2 ⟨j₁, openAxisSquare_subset_closedAxisSquare _ _ _ (hr_sub ht'_ball)⟩⟩)
  have hqO : φ t₂ ∉ openAxisSquare (a' j₁) (b' j₁) (w j₁) := fun hq_in ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1
      (((isOpen_openAxisSquare _ _ _).preimage hφc).mem_nhds hq_in)
    set t' := min ((t₂ + 1) / 2) (t₂ + r / 2)
    have ht'_gt : t₂ < t' := lt_min (by linarith) (by linarith)
    have ht'_ball : t' ∈ ball t₂ r := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht'_gt)]
      linarith [min_le_right ((t₂ + 1) / 2) (t₂ + r / 2)]
    exact ht'_gt.not_ge (le_csSup hT₁_compact.bddAbove
      ⟨⟨ht₂_I.1.trans ht'_gt.le, (min_le_left _ _).trans (by linarith)⟩,
        openAxisSquare_subset_closedAxisSquare _ _ _ (hr_sub ht'_ball)⟩)
  -- Step 3: Step slightly past `t₂` to `t₃ ∈ (t₂, 1)` while avoiding `⋃ j ≠ j₁, B j`.
  let U_other : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ j ∈ Finset.univ.erase j₁, closedAxisSquare (a' j) (b' j) (w j)
  have hUo_closed : IsClosed U_other :=
    (Finset.univ.erase j₁).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedAxisSquare _ _ _
  have hq_not_Uo : φ t₂ ∉ U_other := fun hqU ↦ by
    obtain ⟨j, hj, hqBj⟩ := mem_iUnion₂.1 hqU
    exact Set.disjoint_left.1 (hdisj (Finset.ne_of_mem_erase hj)) hqBj ht₂_mem.2
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.mem_nhds_iff.1
    ((hUo_closed.isOpen_compl.preimage hφc).mem_nhds hq_not_Uo)
  set t₃ : ℝ := min ((t₂ + 1) / 2) (t₂ + r₃ / 2)
  have ht₂_lt_t₃ : t₂ < t₃ := lt_min (by linarith) (by linarith)
  have ht₃_lt1 : t₃ < 1 := (min_le_left _ _).trans_lt (by linarith)
  have ht₃_I : t₃ ∈ Icc (0 : ℝ) 1 := ⟨ht₂_I.1.trans ht₂_lt_t₃.le, ht₃_lt1.le⟩
  have hφ_not_Bj1 {t : ℝ} (ht_gt : t₂ < t) (ht_le1 : t ≤ 1) :
      φ t ∉ closedAxisSquare (a' j₁) (b' j₁) (w j₁) := fun hB ↦
    ht_gt.not_ge (le_csSup hT₁_compact.bddAbove ⟨⟨ht₂_I.1.trans ht_gt.le, ht_le1⟩, hB⟩)
  have hφ_not_Uo {t : ℝ} (ht_ge : t₂ ≤ t) (ht_le : t ≤ t₃) : φ t ∉ U_other := by
    apply hr₃_sub
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht_ge)]
    linarith [min_le_right ((t₂ + 1) / 2) (t₂ + r₃ / 2)]
  have hq'B (j : Fin M) : φ t₃ ∉ closedAxisSquare (a' j) (b' j) (w j) := by
    rcases eq_or_ne j j₁ with rfl | hne
    · exact hφ_not_Bj1 ht₂_lt_t₃ ht₃_lt1.le
    · exact fun hB ↦ hφ_not_Uo ht₂_lt_t₃.le le_rfl
        (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩, hB⟩)
  have hq'y_hit (j : Fin M)
      (hne_int : (segment ℝ (φ t₃) y ∩ closedAxisSquare (a' j) (b' j) (w j)).Nonempty) :
      j ∈ J.erase j₁ := by
    obtain ⟨z, hz_seg, hz_B⟩ := hne_int
    rw [segment_eq_image_lineMap] at hz_seg
    obtain ⟨u, huI, rfl⟩ := hz_seg
    set t := AffineMap.lineMap t₃ 1 u
    have hφt : AffineMap.lineMap (φ t₃) y u = φ t := by
      simp only [φ, t, AffineMap.lineMap_apply_module]; module
    rw [hφt] at hz_B
    have ht_ge : t₃ ≤ t := by
      simp only [t, AffineMap.lineMap_apply_ring']; nlinarith [huI.1, huI.2]
    have ht_le1 : t ≤ 1 := by
      simp only [t, AffineMap.lineMap_apply_ring']; nlinarith [huI.1, huI.2, ht₃_lt1.le]
    exact Finset.mem_erase.2 ⟨fun h ↦ hφ_not_Bj1 (ht₂_lt_t₃.trans_le ht_ge) ht_le1 (h ▸ hz_B),
      hJ_hit j ⟨φ t, segment_eq_image_lineMap ℝ x y ▸
        mem_image_of_mem _ ⟨ht₃_I.1.trans ht_ge, ht_le1⟩, hz_B⟩⟩
  refine ⟨j₁, t₁, t₂, t₃, hj₁J, ht₁_I, ht₂_I, ht₃_I, ht₁_pos, ht₁_le_t₂, ht₂_lt_t₃, ht₃_lt1,
    hφt₁_B, hpO, ht₂_mem.2, hqO, hq'B, fun t htI ht_lt j hB ↦ ?_,
    fun t htI hne ht1 ↦ hφ_not_Bj1 (lt_of_le_of_ne htI.1 hne.symm) ht1,
    fun t htI j hne hB ↦ hφ_not_Uo htI.1 htI.2
      (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩, hB⟩), hq'y_hit⟩
  exact ht_lt.not_ge (csInf_le hT_compact.bddBelow ⟨htI, mem_iUnion.2 ⟨j, hB⟩⟩)

private lemma exists_detour_prefix
    {M : ℕ} {x₀ y₀ δ : ℝ} {a' b' w : Fin M → ℝ}
    (hw : ∀ j, 0 < w j) (hwδ : ∀ j, w j < δ / 2)
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint (closedAxisSquare (a' j₁) (b' j₁) (w j₁))
        (closedAxisSquare (a' j₂) (b' j₂) (w j₂)))
    {J : Finset (Fin M)} {x y : EuclideanSpace ℝ (Fin 2)}
    (hxQ : x ∈ openAxisSquare x₀ y₀ δ) (hyQ : y ∈ openAxisSquare x₀ y₀ δ)
    (hxB : ∀ j, x ∉ closedAxisSquare (a' j) (b' j) (w j))
    (hyB : ∀ j, y ∉ closedAxisSquare (a' j) (b' j) (w j))
    (hJ_hit : ∀ j, (segment ℝ x y ∩ closedAxisSquare (a' j) (b' j) (w j)).Nonempty → j ∈ J)
    (hhit : ∃ j, (segment ℝ x y ∩ closedAxisSquare (a' j) (b' j) (w j)).Nonempty) :
    ∃ (j₁ : Fin M) (q' : EuclideanSpace ℝ (Fin 2)) (γ_pre : Path x q'),
      j₁ ∈ J ∧ q' ∈ openAxisSquare x₀ y₀ δ ∧
      (∀ j, q' ∉ closedAxisSquare (a' j) (b' j) (w j)) ∧
      (∀ j, (segment ℝ q' y ∩ closedAxisSquare (a' j) (b' j) (w j)).Nonempty → j ∈ J.erase j₁) ∧
      range γ_pre ⊆ openAxisSquare x₀ y₀ δ ∧
      (∀ j, ∀ z ∈ range γ_pre, z ∉ openAxisSquare (a' j) (b' j) (w j)) ∧
      eVariationOn γ_pre univ + edist q' y ≤ edist x y + ENNReal.ofReal (4 * w j₁) := by
  obtain ⟨j₁, t₁, t₂, t₃, hj₁J, ht₁_I, ht₂_I, ht₃_I, ht₁_pos, ht₁_le_t₂, ht₂_lt_t₃, ht₃_lt1,
      hpB, hpO, hqB, hqO, hq'B, hlt1_notB, h23_notBj1, h23_notUo, hq'y_hit⟩ :=
    exists_detour_exit_points hdisj hxB hyB hJ_hit hhit
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap x y
  let p := φ t₁
  let q := φ t₂
  let q' := φ t₃
  have hφ_Q {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ t ∈ openAxisSquare x₀ y₀ δ :=
    (convex_openAxisSquare x₀ y₀ δ).segment_subset hxQ hyQ
      (segment_eq_image_lineMap ℝ x y ▸ mem_image_of_mem _ ht)
  have hpQ : p ∈ openAxisSquare x₀ y₀ δ := hφ_Q ht₁_I
  have hqQ : q ∈ openAxisSquare x₀ y₀ δ := hφ_Q ht₂_I
  have hq'Q : q' ∈ openAxisSquare x₀ y₀ δ := hφ_Q ht₃_I
  -- Step 1: Straight segment `[x, p]` avoids all open obstacles.
  let γ_xp : Path x p := Path.segment x p
  have hxp_avoid (j : Fin M) (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ range γ_xp) :
      z ∉ openAxisSquare (a' j) (b' j) (w j) := fun hzo ↦ by
    rw [Path.range_segment, segment_eq_image_lineMap] at hz
    obtain ⟨u, huI, rfl⟩ := hz
    have hφ_ut : AffineMap.lineMap x p u = φ (u * t₁) := by
      simp only [p, φ, AffineMap.lineMap_apply_module]; module
    rw [hφ_ut] at hzo
    rcases eq_or_lt_of_le huI.2 with rfl | hu_lt1
    · rw [one_mul] at hzo
      rcases eq_or_ne j j₁ with rfl | hne
      · exact hpO hzo
      · exact Set.disjoint_left.1 (hdisj hne)
          (openAxisSquare_subset_closedAxisSquare _ _ _ hzo) hpB
    · have hut_lt : u * t₁ < t₁ := mul_lt_of_lt_one_left ht₁_pos hu_lt1
      exact hlt1_notB (u * t₁) ⟨mul_nonneg huI.1 ht₁_pos.le, hut_lt.le.trans ht₁_I.2⟩ hut_lt j
        (openAxisSquare_subset_closedAxisSquare _ _ _ hzo)
  -- Step 2: Boundary arc `γ_pq` around `∂(B j₁)` inside `Q`.
  obtain ⟨γ_pq, hγpq_sub, hγpq_len⟩ :=
    exists_path_boundary_square_inter_openAxisSquare (hw j₁) (hwδ j₁)
      hpB hpO hpQ hqB hqO hqQ
  have hpq_avoid (j : Fin M) (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ range γ_pq) :
      z ∉ openAxisSquare (a' j) (b' j) (w j) := fun hzo ↦ by
    rcases eq_or_ne j j₁ with rfl | hne
    · exact (hγpq_sub hz).1.2 hzo
    · exact Set.disjoint_left.1 (hdisj hne)
        (openAxisSquare_subset_closedAxisSquare _ _ _ hzo) (hγpq_sub hz).1.1
  -- Step 3: Exit segment `[q, q']` avoids all open obstacles.
  let γ_qq' : Path q q' := Path.segment q q'
  have hqq'_avoid (j : Fin M) (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ range γ_qq') :
      z ∉ openAxisSquare (a' j) (b' j) (w j) := fun hzo ↦ by
    rw [Path.range_segment, segment_eq_image_lineMap] at hz
    obtain ⟨u, huI, rfl⟩ := hz
    set t := AffineMap.lineMap t₂ t₃ u
    have hφt : AffineMap.lineMap q q' u = φ t := by
      simp only [q, q', φ, t, AffineMap.lineMap_apply_module]; module
    rw [hφt] at hzo
    have ht_ge : t₂ ≤ t := by
      simp only [t, AffineMap.lineMap_apply_ring']; nlinarith [huI.1, huI.2, ht₂_lt_t₃.le]
    have ht_le : t ≤ t₃ := by
      simp only [t, AffineMap.lineMap_apply_ring']; nlinarith [huI.1, huI.2, ht₂_lt_t₃.le]
    rcases eq_or_ne j j₁ with rfl | hne
    · rcases eq_or_lt_of_le ht_ge with h_eq | h_gt
      · rw [← h_eq] at hzo; exact hqO hzo
      · exact h23_notBj1 t ⟨ht_ge, ht_le⟩ h_gt.ne' (ht_le.trans ht₃_lt1.le)
          (openAxisSquare_subset_closedAxisSquare _ _ _ hzo)
    · exact h23_notUo t ⟨ht_ge, ht_le⟩ j hne
        (openAxisSquare_subset_closedAxisSquare _ _ _ hzo)
  -- Step 4: Concatenate `[x, p]`, `γ_pq`, and `[q, q']`, and bound the variation.
  refine ⟨j₁, q', (γ_xp.trans γ_pq).trans γ_qq', hj₁J, hq'Q, hq'B, hq'y_hit, ?_, ?_, ?_⟩
  · rw [Path.trans_range, Path.trans_range, Path.range_segment, Path.range_segment]
    exact union_subset (union_subset
      ((convex_openAxisSquare x₀ y₀ δ).segment_subset hxQ hpQ) fun _ hz ↦ (hγpq_sub hz).2)
      ((convex_openAxisSquare x₀ y₀ δ).segment_subset hqQ hq'Q)
  · intro j z hz
    rw [Path.trans_range, Path.trans_range] at hz
    rcases hz with (hz | hz) | hz
    · exact hxp_avoid j z hz
    · exact hpq_avoid j z hz
    · exact hqq'_avoid j z hz
  · rw [Path.eVariationOn_trans, Path.eVariationOn_trans,
      eVariationOn_segment, eVariationOn_segment]
    have hgeo := TauCeti.isGeodesicSegment_lineMap x y
    have hd_xp : dist x p = t₁ * dist x y := hgeo.dist_source_apply ht₁_I
    have hd_qq' : dist q q' = (t₃ - t₂) * dist x y := by
      rw [hgeo.dist_eq t₂ ht₂_I t₃ ht₃_I, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 ht₂_lt_t₃.le)]
    have hd_q'y : dist q' y = (1 - t₃) * dist x y := hgeo.dist_apply_target ht₃_I
    have hsum_dist : edist x p + edist q q' + edist q' y ≤ edist x y := by
      rw [edist_dist, edist_dist, edist_dist, edist_dist,
        ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hd_xp, hd_qq', hd_q'y]
      nlinarith [mul_nonneg (sub_nonneg.2 ht₁_le_t₂) (dist_nonneg (x := x) (y := y))]
    calc (edist x p + eVariationOn γ_pq univ + edist q q') + edist q' y
        = (edist x p + edist q q' + edist q' y) + eVariationOn γ_pq univ := by abel
      _ ≤ edist x y + ENNReal.ofReal (4 * w j₁) := add_le_add hsum_dist hγpq_len

private lemma exists_path_avoiding_inflated_squares_aux
    {M : ℕ} {x₀ y₀ δ : ℝ} {a' b' w : Fin M → ℝ}
    (hw : ∀ j, 0 < w j) (hwδ : ∀ j, w j < δ / 2)
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint (closedAxisSquare (a' j₁) (b' j₁) (w j₁))
        (closedAxisSquare (a' j₂) (b' j₂) (w j₂))) :
    ∀ (J : Finset (Fin M)) {x y : EuclideanSpace ℝ (Fin 2)},
      x ∈ openAxisSquare x₀ y₀ δ → y ∈ openAxisSquare x₀ y₀ δ →
      (∀ j, x ∉ closedAxisSquare (a' j) (b' j) (w j)) →
      (∀ j, y ∉ closedAxisSquare (a' j) (b' j) (w j)) →
      (∀ j, (segment ℝ x y ∩ closedAxisSquare (a' j) (b' j) (w j)).Nonempty → j ∈ J) →
      ∃ γ : Path x y,
        range γ ⊆ openAxisSquare x₀ y₀ δ ∧
        (∀ j, ∀ z ∈ range γ, z ∉ openAxisSquare (a' j) (b' j) (w j)) ∧
        eVariationOn γ univ ≤ edist x y + ∑ j ∈ J, ENNReal.ofReal (4 * w j) := by
  classical
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro x y hxQ hyQ hxB hyB hJ_hit
    by_cases hhit : ∃ j, (segment ℝ x y ∩ closedAxisSquare (a' j) (b' j) (w j)).Nonempty
    · obtain ⟨j₁, q', γ_pre, hj₁J, hq'Q, hq'B, hq'y_hit, hpre_Q, hpre_avoid, hpre_len⟩ :=
        exists_detour_prefix hw hwδ hdisj hxQ hyQ hxB hyB hJ_hit hhit
      obtain ⟨γ_q'y, hq'y_Q, hq'y_avoid, hq'y_len⟩ :=
        ih (J.erase j₁) (Finset.erase_ssubset hj₁J) hq'Q hyQ hq'B hyB hq'y_hit
      refine ⟨γ_pre.trans γ_q'y, ?_, ?_, ?_⟩
      · rw [Path.trans_range]; exact union_subset hpre_Q hq'y_Q
      · intro j z hz
        rw [Path.trans_range] at hz
        rcases hz with hz | hz
        · exact hpre_avoid j z hz
        · exact hq'y_avoid j z hz
      · rw [Path.eVariationOn_trans]
        calc eVariationOn γ_pre univ + eVariationOn γ_q'y univ
            ≤ eVariationOn γ_pre univ + (edist q' y + ∑ j ∈ J.erase j₁, ENNReal.ofReal (4 * w j)) :=
              add_le_add le_rfl hq'y_len
          _ = (eVariationOn γ_pre univ + edist q' y) +
                ∑ j ∈ J.erase j₁, ENNReal.ofReal (4 * w j) := by abel
          _ ≤ (edist x y + ENNReal.ofReal (4 * w j₁)) +
                ∑ j ∈ J.erase j₁, ENNReal.ofReal (4 * w j) := add_le_add hpre_len le_rfl
          _ = edist x y + ∑ j ∈ J, ENNReal.ofReal (4 * w j) := by
              rw [add_assoc, Finset.add_sum_erase J (fun j ↦ ENNReal.ofReal (4 * w j)) hj₁J]
    · push Not at hhit
      refine ⟨Path.segment x y, ?_, fun j z hz hzo ↦ ?_, ?_⟩
      · rw [Path.range_segment]; exact (convex_openAxisSquare x₀ y₀ δ).segment_subset hxQ hyQ
      · rw [Path.range_segment] at hz
        exact Set.eq_empty_iff_forall_notMem.1 (hhit j) z
          ⟨hz, openAxisSquare_subset_closedAxisSquare _ _ _ hzo⟩
      · rw [eVariationOn_segment]; exact self_le_add_right _ _

private lemma sum_sq_le_sq_sum {ι : Type*} (F : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ F, 0 ≤ f i) :
    ∑ i ∈ F, f i ^ 2 ≤ (∑ i ∈ F, f i) ^ 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a G haG ih =>
    rw [Finset.sum_insert haG, Finset.sum_insert haG, add_sq]
    nlinarith [hf a (Finset.mem_insert_self a G),
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_inflated_disjoint_gap {M : ℕ} {a b s : Fin M → ℝ}
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint (closedAxisSquare (a j₁) (b j₁) (s j₁))
        (closedAxisSquare (a j₂) (b j₂) (s j₂)))
    {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂) :
    ∃ g > 0, ∀ r, 0 < r → r < g →
      Disjoint (closedAxisSquare (a j₁ - r) (b j₁ - r) (s j₁ + 2 * r))
        (closedAxisSquare (a j₂ - r) (b j₂ - r) (s j₂ + 2 * r)) := by
  have hne_int : ¬(max (a j₁) (a j₂) ≤ min (a j₁ + s j₁) (a j₂ + s j₂) ∧
      max (b j₁) (b j₂) ≤ min (b j₁ + s j₁) (b j₂ + s j₂)) := fun ⟨ha, hb⟩ ↦ by
    let z := vec2 (max (a j₁) (a j₂)) (max (b j₁) (b j₂))
    have hz1 : z ∈ closedAxisSquare (a j₁) (b j₁) (s j₁) :=
      ⟨le_max_left _ _, ha.trans (min_le_left _ _), le_max_left _ _, hb.trans (min_le_left _ _)⟩
    exact Set.disjoint_left.1 (hdisj hne) hz1 ⟨le_max_right _ _, ha.trans (min_le_right _ _),
      le_max_right _ _, hb.trans (min_le_right _ _)⟩
  rw [not_and_or, not_le, not_le] at hne_int
  rcases hne_int with ha_lt | hb_lt
  · refine ⟨(max (a j₁) (a j₂) - min (a j₁ + s j₁) (a j₂ + s j₂)) / 2, by linarith,
      fun r _ hr ↦ Set.disjoint_left.2 fun z hz1 hz2 ↦ ?_⟩
    rcases min_cases (a j₁ + s j₁) (a j₂ + s j₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases max_cases (a j₁) (a j₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith [hz1.1, hz1.2.1, hz2.1, hz2.2.1]
  · refine ⟨(max (b j₁) (b j₂) - min (b j₁ + s j₁) (b j₂ + s j₂)) / 2, by linarith,
      fun r _ hr ↦ Set.disjoint_left.2 fun z hz1 hz2 ↦ ?_⟩
    rcases min_cases (b j₁ + s j₁) (b j₂ + s j₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases max_cases (b j₁) (b j₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith [hz1.2.2.1, hz1.2.2.2, hz2.2.2.1, hz2.2.2.2]

private lemma exists_inflated_pt_gap {M : ℕ} {a b s : Fin M → ℝ}
    (z : EuclideanSpace ℝ (Fin 2)) (j : Fin M)
    (hz : z ∉ closedAxisSquare (a j) (b j) (s j)) :
    ∃ g > 0, ∀ r, 0 < r → r < g →
      z ∉ closedAxisSquare (a j - r) (b j - r) (s j + 2 * r) := by
  simp only [mem_closedAxisSquare_iff, not_and_or, not_le] at hz
  rcases hz with h | h | h | h
  · exact ⟨a j - z 0, by linarith, fun r _ hr hmem ↦ by linarith [hmem.1]⟩
  · exact ⟨z 0 - (a j + s j), by linarith, fun r _ hr hmem ↦ by linarith [hmem.2.1]⟩
  · exact ⟨b j - z 1, by linarith, fun r _ hr hmem ↦ by linarith [hmem.2.2.1]⟩
  · exact ⟨z 1 - (b j + s j), by linarith, fun r _ hr hmem ↦ by linarith [hmem.2.2.2]⟩

/-- **Square-Complement Detour Theorem.** Let `Q = openAxisSquare x₀ y₀ δ` (`δ > 0`) and let
`S j = closedAxisSquare (a j) (b j) (s j)` (`j : Fin M`, `s j > 0`) be pairwise disjoint closed
axis-aligned squares with `∑ j, s j < δ / 4`. Set `D := Q \ ⋃ j, S j`. Then `D` is open and
path-connected, `volume (Q \ D) ≤ ENNReal.ofReal ((∑ j, s j) ^ 2)`, and every `x, y ∈ D`, `η > 0`
are joined in `D` by a curve of length at most `dist x y + 4 * ∑ j, s j + η`. -/
theorem exists_curve_avoiding_disjoint_squares
    {M : ℕ} {x₀ y₀ δ : ℝ} (hδ : 0 < δ) {a b s : Fin M → ℝ}
    (hs : ∀ j, 0 < s j)
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint (closedAxisSquare (a j₁) (b j₁) (s j₁))
        (closedAxisSquare (a j₂) (b j₂) (s j₂)))
    (hsum : ∑ j, s j < δ / 4) :
    let Q := openAxisSquare x₀ y₀ δ
    let D := Q \ ⋃ j, closedAxisSquare (a j) (b j) (s j)
    IsOpen D ∧ IsPathConnected D ∧ volume (Q \ D) ≤ ENNReal.ofReal ((∑ j, s j) ^ 2) ∧
      ∀ x ∈ D, ∀ y ∈ D, ∀ η > 0,
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
          TauCeti.IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) D ∧
          eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (dist x y + 4 * ∑ j, s j + η) := by
  intro Q D
  -- Step 1: Establish openness and the Lebesgue area bound for `Q \ D`.
  have hD_open : IsOpen D := (isOpen_openAxisSquare x₀ y₀ δ).sdiff
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedAxisSquare _ _ _)
  have hvol : volume (Q \ D) ≤ ENNReal.ofReal ((∑ j, s j) ^ 2) := by
    have hsub : Q \ D ⊆ ⋃ j, closedAxisSquare (a j) (b j) (s j) := fun _ ⟨hzQ, hzD⟩ ↦ by
      by_contra hnot; exact hzD ⟨hzQ, hnot⟩
    calc volume (Q \ D) ≤ volume (⋃ j, closedAxisSquare (a j) (b j) (s j)) := measure_mono hsub
      _ ≤ ∑ j, volume (closedAxisSquare (a j) (b j) (s j)) := measure_iUnion_fintype_le volume _
      _ = ∑ j, ENNReal.ofReal (s j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ volume_closedAxisSquare _ _ (hs j).le
      _ = ENNReal.ofReal (∑ j, s j ^ 2) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg (s j)).symm
      _ ≤ ENNReal.ofReal ((∑ j, s j) ^ 2) :=
          ENNReal.ofReal_le_ofReal (sum_sq_le_sq_sum Finset.univ fun j _ ↦ (hs j).le)
  -- Step 2: Given `x, y ∈ D` and `η > 0`, inflate the obstacles slightly while staying disjoint.
  have hcurve (x : EuclideanSpace ℝ (Fin 2)) (hxD : x ∈ D)
      (y : EuclideanSpace ℝ (Fin 2)) (hyD : y ∈ D) (η : ℝ) (hη : 0 < η) :
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        TauCeti.IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) D ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (dist x y + 4 * ∑ j, s j + η) := by
    classical
    let P_pair := {p : Fin M × Fin M // p.1 ≠ p.2}
    choose g_pair hg_pair_pos hg_pair using fun p : P_pair ↦
      exists_inflated_disjoint_gap hdisj p.2
    choose g_x hgx_pos hgx using fun j : Fin M ↦
      exists_inflated_pt_gap x j fun hxS ↦ hxD.2 (mem_iUnion.2 ⟨j, hxS⟩)
    choose g_y hgy_pos hgy using fun j : Fin M ↦
      exists_inflated_pt_gap y j fun hyS ↦ hyD.2 (mem_iUnion.2 ⟨j, hyS⟩)
    let r₀ : ℝ := min (η / (8 * (M : ℝ) + 1)) (δ / 16)
    have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
    let S_bounds : Finset ℝ :=
      insert r₀ ((Finset.univ.image g_pair) ∪ (Finset.univ.image g_x) ∪ (Finset.univ.image g_y))
    have hS_ne : S_bounds.Nonempty := ⟨r₀, Finset.mem_insert_self _ _⟩
    let r : ℝ := S_bounds.min' hS_ne / 2
    have hS_pos : ∀ v ∈ S_bounds, 0 < v := by
      intro v hv
      simp only [S_bounds, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hv
      rcases hv with rfl | ((⟨p, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact hr₀_pos
      · exact hg_pair_pos p
      · exact hgx_pos j
      · exact hgy_pos j
    have hr_pos : 0 < r := half_pos (hS_pos _ (Finset.min'_mem S_bounds hS_ne))
    have hr_lt : ∀ v ∈ S_bounds, r < v := fun v hv ↦
      (half_lt_self (hS_pos _ (Finset.min'_mem S_bounds hS_ne))).trans_le
        (Finset.min'_le S_bounds v hv)
    have hr_lt_r₀ : r < r₀ := hr_lt r₀ (Finset.mem_insert_self _ _)
    let a' : Fin M → ℝ := fun j ↦ a j - r
    let b' : Fin M → ℝ := fun j ↦ b j - r
    let w : Fin M → ℝ := fun j ↦ s j + 2 * r
    have hw_pos (j : Fin M) : 0 < w j := by dsimp only [w]; linarith [hs j]
    have hw_δ (j : Fin M) : w j < δ / 2 := by
      have hsj_le : s j ≤ ∑ i, s i :=
        Finset.single_le_sum (fun i _ ↦ (hs i).le) (Finset.mem_univ j)
      have hr_δ : r < δ / 16 := hr_lt_r₀.trans_le (min_le_right _ _)
      dsimp only [w]; linarith
    have hdisj' : Pairwise fun j₁ j₂ ↦
        Disjoint (closedAxisSquare (a' j₁) (b' j₁) (w j₁))
          (closedAxisSquare (a' j₂) (b' j₂) (w j₂)) := fun j₁ j₂ hne ↦
      hg_pair ⟨(j₁, j₂), hne⟩ r hr_pos (hr_lt _ (by simp [S_bounds]))
    have hxB' (j : Fin M) : x ∉ closedAxisSquare (a' j) (b' j) (w j) :=
      hgx j r hr_pos (hr_lt _ (by simp [S_bounds]))
    have hyB' (j : Fin M) : y ∉ closedAxisSquare (a' j) (b' j) (w j) :=
      hgy j r hr_pos (hr_lt _ (by simp [S_bounds]))
    obtain ⟨γP, hγP_Q, hγP_avoid, hγP_len⟩ :=
      exists_path_avoiding_inflated_squares_aux hw_pos hw_δ hdisj' Finset.univ
        hxD.1 hyD.1 hxB' hyB' (fun j _ ↦ Finset.mem_univ j)
    refine ⟨γP.extend, TauCeti.isCurveJoining_extend γP, fun t ht ↦ ?_, ?_⟩
    · rw [γP.extend_extends' ⟨t, ht⟩]
      refine ⟨hγP_Q ⟨⟨t, ht⟩, rfl⟩, fun hzU ↦ ?_⟩
      obtain ⟨j, hzS⟩ := mem_iUnion.1 hzU
      exact hγP_avoid j _ ⟨⟨t, ht⟩, rfl⟩
        ⟨by dsimp only [a']; linarith [hzS.1], by dsimp only [a', w]; linarith [hzS.2.1],
          by dsimp only [b']; linarith [hzS.2.2.1], by dsimp only [b', w]; linarith [hzS.2.2.2]⟩
    · rw [γP.eVariationOn_extend]
      refine hγP_len.trans ?_
      have h4w_nn : ∀ j ∈ (Finset.univ : Finset (Fin M)), 0 ≤ 4 * w j :=
        fun j _ ↦ mul_nonneg (by positivity) (hw_pos j).le
      rw [edist_dist, ← ENNReal.ofReal_sum_of_nonneg h4w_nn,
        ← ENNReal.ofReal_add dist_nonneg (Finset.sum_nonneg h4w_nn)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_w : ∑ j : Fin M, 4 * w j = 4 * ∑ j, s j + 8 * (M : ℝ) * r := by
        simp only [w, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hr_η : 8 * (M : ℝ) * r ≤ η := by
        have hr_le : r ≤ η / (8 * (M : ℝ) + 1) := hr_lt_r₀.le.trans (min_le_left _ _)
        calc 8 * (M : ℝ) * r ≤ (8 * (M : ℝ) + 1) * (η / (8 * (M : ℝ) + 1)) := by nlinarith
          _ = η := mul_div_cancel₀ η (by positivity)
      linarith
  -- Step 3: Deduce nonemptiness of `D` from the area bound and assemble path-connectedness.
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hQD : Q \ D = Q := by rw [hemp, sdiff_empty]
    rw [hQD, volume_openAxisSquare x₀ y₀ hδ.le] at hvol
    have hsq_lt : (∑ j, s j) ^ 2 < δ ^ 2 := by
      nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hs j).le]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hδ)).2 hsq_lt |>.not_ge hvol
  obtain ⟨x_base, hx_base⟩ := hD_ne
  refine ⟨hD_open, ⟨x_base, hx_base, fun {y} hy ↦ ?_⟩, hvol, hcurve⟩
  obtain ⟨γ, hγj, hγm, -⟩ := hcurve x_base hx_base y hy 1 one_pos
  exact ⟨⟨⟨fun t ↦ γ t.1, hγj.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
    hγj.source, hγj.target⟩, fun t ↦ hγm t.2⟩

/-- **Hausdorff-1 Cover & Detour Corollary.** Let `Q = openAxisSquare x₀ y₀ δ` and let
`K ⊆ EuclideanSpace ℝ (Fin 2)` be compact with `μH[1] K < ENNReal.ofReal L` (`0 < L`, `16 * L < δ`).
Then there exists an open path-connected set `D ⊆ Q \ K` satisfying
`volume (Q \ D) ≤ ENNReal.ofReal (4 * L ^ 2)` such that for every `x, y ∈ D` and `η > 0`, there is
a curve `γ` in `D` joining `x` to `y` with
`eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (dist x y + 8 * L + η)`. -/
theorem exists_open_pathConnected_avoiding_compact_of_hausdorffMeasure_le
    {x₀ y₀ δ L : ℝ} (hL : 0 < L) (hLδ : 16 * L < δ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKc : IsCompact K)
    (hKH : μH[1] K < ENNReal.ofReal L) :
    ∃ D : Set (EuclideanSpace ℝ (Fin 2)),
      D ⊆ openAxisSquare x₀ y₀ δ \ K ∧ IsOpen D ∧ IsPathConnected D ∧
      volume (openAxisSquare x₀ y₀ δ \ D) ≤ ENNReal.ofReal (4 * L ^ 2) ∧
      ∀ x ∈ D, ∀ y ∈ D, ∀ η > 0,
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
          TauCeti.IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) D ∧
          eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (dist x y + 8 * L + η) := by
  -- Step 1: Cover `K` by finitely many balls of total diameter `< 2 * L`.
  have hδ_pos : 0 < δ := by linarith
  have hKH_ne : μH[1] K ≠ ⊤ := (hKH.trans_le le_top).ne
  have hKH_top : μH[((1 : ℕ) : ℝ)] K < ⊤ := by simpa using hKH.trans_le le_top
  set hval : ℝ := (μH[1] K).toReal
  have hhval_lt : hval < L := by
    rwa [← ENNReal.ofReal_lt_ofReal_iff hL, ENNReal.ofReal_toReal hKH_ne]
  set ε : ℝ := (L - hval) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨F, c, r, hr_pos, -, -, hKcov, hFsum₀⟩ :=
    TauCeti.exists_finset_ball_cover_of_hausdorffMeasure_nat_lt_top hKc 1 hKH_top one_pos hε_pos
  have hFsum : ∑ i ∈ F, ENNReal.ofReal (2 * r i) < (2 : ℝ≥0∞) * (μH[1] K + ENNReal.ofReal ε) := by
    simpa using hFsum₀
  -- Step 2: Enclose each ball in a closed axis-aligned square and merge into disjoint squares.
  let n := F.card
  let e := F.equivFin.symm
  let a₀ : Fin n → ℝ := fun i ↦ c (e i).1 0 - r (e i).1
  let b₀ : Fin n → ℝ := fun i ↦ c (e i).1 1 - r (e i).1
  let s₀ : Fin n → ℝ := fun i ↦ 2 * r (e i).1
  have hs₀_pos (i : Fin n) : 0 < s₀ i := mul_pos two_pos (hr_pos (e i).1 (e i).2)
  have hK_sq : K ⊆ ⋃ i : Fin n, closedAxisSquare (a₀ i) (b₀ i) (s₀ i) := fun z hz ↦ by
    obtain ⟨k, hkF, hzk⟩ := mem_iUnion₂.1 (hKcov hz)
    refine mem_iUnion.2 ⟨F.equivFin ⟨k, hkF⟩, ?_⟩
    simp only [mem_closedAxisSquare_iff, a₀, b₀, s₀,
      show (e (F.equivFin ⟨k, hkF⟩)).1 = k by simp [e]]
    have h0 : |z 0 - c k 0| ≤ dist z (c k) := by
      simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (z - c k) 0
    have h1 : |z 1 - c k 1| ≤ dist z (c k) := by
      simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (z - c k) 1
    have hd : dist z (c k) < r k := mem_ball.1 hzk
    rw [abs_le] at h0 h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hs₀_sum : ∑ i : Fin n, s₀ i < 2 * L := by
    have hsum_eq : ENNReal.ofReal (∑ i : Fin n, s₀ i) = ∑ k ∈ F, ENNReal.ofReal (2 * r k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hs₀_pos i).le, ← Finset.sum_attach F]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hK_eq : μH[1] K = ENNReal.ofReal hval := (ENNReal.ofReal_toReal hKH_ne).symm
    have h2_eq : (2 : ℝ≥0∞) * (μH[1] K + ENNReal.ofReal ε) = ENNReal.ofReal (2 * (hval + ε)) := by
      calc (2 : ℝ≥0∞) * (μH[1] K + ENNReal.ofReal ε)
          = ENNReal.ofReal 2 * (ENNReal.ofReal hval + ENNReal.ofReal ε) := by rw [hK_eq]; norm_num
        _ = ENNReal.ofReal (2 * (hval + ε)) := by
              rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hε_pos.le,
                ← ENNReal.ofReal_mul zero_le_two]
    have hrhs : (2 : ℝ≥0∞) * (μH[1] K + ENNReal.ofReal ε) < ENNReal.ofReal (2 * L) := by
      rw [h2_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by dsimp only [ε]; linarith)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (hsum_eq ▸ hFsum.trans hrhs)
  obtain ⟨M, a', b', s', -, hs'_pos, hdisj', hcov', hsum'⟩ :=
    exists_pairwiseDisjoint_squares_covering n a₀ b₀ s₀ hs₀_pos
  have hs'_lt_2L : ∑ j, s' j < 2 * L := hsum'.trans_lt hs₀_sum
  -- Step 3: Apply the square-complement detour theorem to the merged disjoint squares.
  obtain ⟨hD_open, hD_pc, hD_vol, hD_curve⟩ :=
    exists_curve_avoiding_disjoint_squares (x₀ := x₀) (y₀ := y₀) hδ_pos hs'_pos hdisj' (by linarith)
  let D := openAxisSquare x₀ y₀ δ \ ⋃ j, closedAxisSquare (a' j) (b' j) (s' j)
  refine ⟨D, fun z hz ↦ ⟨hz.1, fun hzK ↦ hz.2 (hcov' (hK_sq hzK))⟩, hD_open, hD_pc,
    hD_vol.trans (ENNReal.ofReal_le_ofReal (by
      nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hs'_pos j).le])),
    fun x hx y hy η hη ↦ ?_⟩
  obtain ⟨γ, hγj, hγm, hγlen⟩ := hD_curve x hx y hy η hη
  exact ⟨γ, hγj, hγm, hγlen.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-! #### Sharpness Barrier and Sanity Examples -/

-- Non-vacuity check: in `(0, 10) × (0, 10)` minus `[4.5, 5.5] × [4.5, 5.5]`, the points `(2, 5)`
-- and `(8, 5)` (whose segment hits the obstacle) are joined in the complement with length ≤ d + 5.
example :
    let Q := openAxisSquare 0 0 10
    let S : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ closedAxisSquare (9 / 2) (9 / 2) 1
    let D := Q \ ⋃ j, S j
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 5]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8, 5]
    IsOpen D ∧ IsPathConnected D ∧ volume (Q \ D) ≤ ENNReal.ofReal 1 ∧
      p ∈ D ∧ q ∈ D ∧
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        TauCeti.IsCurveJoining γ p q ∧ MapsTo γ (Icc 0 1) D ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (dist p q + 5) := by
  rcases exists_curve_avoiding_disjoint_squares (M := 1) (x₀ := 0) (y₀ := 0) (δ := 10)
    (by norm_num) (a := fun _ ↦ 9 / 2) (b := fun _ ↦ 9 / 2) (s := fun _ ↦ 1)
    (fun _ ↦ by norm_num) Subsingleton.pairwise (by norm_num) with ⟨hopen, hpc, hvol, hcurve⟩
  have hxD : WithLp.toLp 2 ![2, 5] ∈
      openAxisSquare 0 0 10 \ ⋃ _ : Fin 1, closedAxisSquare (9 / 2) (9 / 2) 1 :=
    ⟨by norm_num [mem_openAxisSquare_iff], fun h ↦ by
      obtain ⟨_, hS⟩ := mem_iUnion.1 h; norm_num [mem_closedAxisSquare_iff] at hS⟩
  have hyD : WithLp.toLp 2 ![8, 5] ∈
      openAxisSquare 0 0 10 \ ⋃ _ : Fin 1, closedAxisSquare (9 / 2) (9 / 2) 1 :=
    ⟨by norm_num [mem_openAxisSquare_iff], fun h ↦ by
      obtain ⟨_, hS⟩ := mem_iUnion.1 h; norm_num [mem_closedAxisSquare_iff] at hS⟩
  obtain ⟨γ, hγj, hγm, hγlen⟩ := hcurve _ hxD _ hyD 1 one_pos
  exact ⟨hopen, hpc, by simpa using hvol, hxD, hyD, γ, hγj, hγm,
    hγlen.trans (ENNReal.ofReal_le_ofReal (by simp; linarith))⟩

-- Positive Hausdorff-1 check: removing `{(5, 5)}` from `(0, 10) × (0, 10)` leaves an open
-- path-connected detour domain with controlled complement area.
example :
    ∃ D : Set (EuclideanSpace ℝ (Fin 2)),
      D ⊆ openAxisSquare 0 0 10 \ {WithLp.toLp 2 ![5, 5]} ∧ IsOpen D ∧ IsPathConnected D ∧
      volume (openAxisSquare 0 0 10 \ D) ≤ ENNReal.ofReal 1 := by
  have hns := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) one_pos
  have hKH : μH[1] ({WithLp.toLp 2 ![5, 5]} : Set (EuclideanSpace ℝ (Fin 2))) <
      ENNReal.ofReal (1 / 2) := by
    simp only [measure_singleton]; exact ENNReal.ofReal_pos.2 (by norm_num)
  obtain ⟨D, hsub, hopen, hpc, hvol, -⟩ :=
    exists_open_pathConnected_avoiding_compact_of_hausdorffMeasure_le
      (x₀ := 0) (y₀ := 0) (δ := 10) (L := 1 / 2) (by norm_num) (by norm_num)
      isCompact_singleton hKH
  exact ⟨D, hsub, hopen, hpc, hvol.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩

/-- **Sharpness / negative barrier:** without the small-measure hypothesis (`16 * L < δ`), the
complement of a compact horizontal barrier inside `openAxisSquare 0 0 4` is not path-connected. -/
theorem not_isPathConnected_openAxisSquare_sdiff_wall :
    let Q := openAxisSquare 0 0 4
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0 ∧ z 0 ≤ 4 ∧ z 1 = 2}
    IsCompact K ∧ WithLp.toLp 2 ![2, 1] ∈ Q \ K ∧ WithLp.toLp 2 ![2, 3] ∈ Q \ K ∧
      ¬ IsPathConnected (Q \ K) := by
  intro Q K
  have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 := (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 := (EuclideanSpace.proj 1).continuous
  have hK_closed : IsClosed K := (isClosed_le continuous_const hc0).inter <|
    (isClosed_le hc0 continuous_const).inter (isClosed_eq hc1 continuous_const)
  have hK_cpt : IsCompact K := (isCompact_closedAxisSquare 0 0 4).of_isClosed_subset hK_closed
    fun z ⟨h0, h4, h2⟩ ↦ ⟨h0, by linarith, by linarith, by linarith⟩
  have hx : WithLp.toLp 2 ![2, 1] ∈ Q \ K := ⟨by norm_num [Q, mem_openAxisSquare_iff],
    fun h ↦ by have := h.2.2; norm_num at this⟩
  have hy : WithLp.toLp 2 ![2, 3] ∈ Q \ K := ⟨by norm_num [Q, mem_openAxisSquare_iff],
    fun h ↦ by have := h.2.2; norm_num at this⟩
  refine ⟨hK_cpt, hx, hy, fun hpc ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ hx _ hy
  let f : ℝ → ℝ := fun t ↦ (γ.extend t) 1
  have h2_mem : (2 : ℝ) ∈ Icc (f 0) (f 1) := by simp [f]; norm_num
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one
    (hc1.comp γ.continuous_extend).continuousOn h2_mem
  have hγt : γ.extend t ∈ Q \ K := γ.extend_extends' ⟨t, ht⟩ ▸ hγ ⟨t, ht⟩
  exact hγt.2 ⟨hγt.1.1.le, by linarith [hγt.1.2.1], hft⟩

end SquareComplementDetour

end PaperLib.Analysis.BoundedVariation
