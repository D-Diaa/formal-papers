/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.UniversalDifferentiability.Basic

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Doré–Maleva Compact Lebesgue-Null Universal Differentiability Pillar and Corollaries

This module states the foundational Doré–Maleva compact Lebesgue-null universal differentiability
megatheorem (`PaperLib.NormedSpace.dore_maleva_exists_isCompact_volume_eq_zero_isUniversalDiffSet`)
in `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`) and deduces its coordinate-free, localized, and
`σ`-compact corollaries across finite-dimensional real normed vector spaces of dimension at least
`2`:

- **Doré–Maleva pillar (`2 ≤ d`)**: existence of a compact subset `C ⊆ EuclideanSpace ℝ (Fin d)`
  with `volume C = 0` that is a universal differentiability set (Doré and Maleva,
  *Math. Ann.* 351 (2011), 633–663).
- **Coordinate-free additive-Haar existence**: in any finite-dimensional real normed space `E` with
  `2 ≤ Module.finrank ℝ E` and any Borel additive Haar measure `μ` on `E`, there exists a compact
  universal differentiability set `C ⊆ E` with `μ C = 0`.
- **Open-set localization**: inside every nonempty open set `U ⊆ E` (`2 ≤ Module.finrank ℝ E`),
  there exists a compact subset `C ⊆ U` with `μ C = 0` (and hence `volume C = 0` on
  `EuclideanSpace ℝ (Fin d)`) that is a universal differentiability set in `E`.
- **Dense `σ`-compact Haar-null universal differentiability sets**: every finite-dimensional real
  normed space `E` with `2 ≤ Module.finrank ℝ E` contains a dense `σ`-compact universal
  differentiability set `S ⊆ E` of `μ`-measure zero (recovering Preiss's 1990 `F_σ` theorem from
  the Doré–Maleva compact construction).

Standard Lean axioms positive base cases (`isUniversalDiffSet_of_measure_ne_zero`,
`exists_isCompact_isUniversalDiffSet`) and zero-dimensional / hyperplane sharpness counterexamples
(`not_exists_volume_eq_zero_isUniversalDiffSet_fin_zero`,
`isNonUniversalDiffSet_levelSet_continuousLinearMap`, `not_isUniversalDiffSet_singleton`) live in
`PaperLib.Analysis.Calculus.UniversalDifferentiability.Basic`.

## Main declarations

- `PaperLib.NormedSpace.dore_maleva_exists_isCompact_volume_eq_zero_isUniversalDiffSet`: the
  Doré–Maleva compact Lebesgue-null universal differentiability megatheorem in
  `EuclideanSpace ℝ (Fin d)` for `2 ≤ d`.
- `PaperLib.NormedSpace.exists_isCompact_volume_eq_zero_isUniversalDiffSet_fin_two`: planar
  specialization (`d = 2`).
- `PaperLib.NormedSpace.exists_isCompact_measure_eq_zero_isUniversalDiffSet`: coordinate-free
  existence on any finite-dimensional real normed space `E` (`2 ≤ Module.finrank ℝ E`) with Borel
  additive Haar measure `μ`.
- `PaperLib.NormedSpace.exists_isCompact_subset_isOpen_measure_eq_zero_isUniversalDiffSet`,
  `PaperLib.NormedSpace.exists_isCompact_subset_isOpen_volume_eq_zero_isUniversalDiffSet`:
  localization of a compact Haar-null / Lebesgue-null universal differentiability set inside any
  nonempty open set.
- `PaperLib.NormedSpace.exists_dense_isSigmaCompact_measure_eq_zero_isUniversalDiffSet`,
  `PaperLib.NormedSpace.exists_dense_isSigmaCompact_volume_eq_zero_isUniversalDiffSet`: existence
  of a dense `σ`-compact Haar-null / Lebesgue-null universal differentiability set.

## Source correspondence

- `\label{thm:ud-dore-maleva}`, `\label{rem:ud-dore-maleva-pillar}`:
  `PaperLib.NormedSpace.dore_maleva_exists_isCompact_volume_eq_zero_isUniversalDiffSet` (M. Doré
  and O. Maleva, *A compact null set containing a differentiability point of every Lipschitz
  function*, Math. Ann. 351 (2011), no. 3, 633–663, Theorem 1.2 & Corollary 1.3; D. Preiss,
  *Differentiability of Lipschitz functions on Banach spaces*, J. Funct. Anal. 91 (1990), no. 2,
  312–345).
- `\label{cor:ud-dore-maleva-corollaries}`:
  `PaperLib.NormedSpace.exists_isCompact_volume_eq_zero_isUniversalDiffSet_fin_two`,
  `PaperLib.NormedSpace.exists_isCompact_measure_eq_zero_isUniversalDiffSet`,
  `PaperLib.NormedSpace.exists_isCompact_subset_isOpen_measure_eq_zero_isUniversalDiffSet`,
  `PaperLib.NormedSpace.exists_isCompact_subset_isOpen_volume_eq_zero_isUniversalDiffSet`,
  `PaperLib.NormedSpace.exists_dense_isSigmaCompact_measure_eq_zero_isUniversalDiffSet`,
  `PaperLib.NormedSpace.exists_dense_isSigmaCompact_volume_eq_zero_isUniversalDiffSet`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Pointwise Topology

namespace PaperLib.NormedSpace

/-- **Doré–Maleva compact Lebesgue-null universal differentiability theorem**
(Doré and Maleva, *Math. Ann.* 351 (2011), 633–663): for every integer `d ≥ 2`, Euclidean space
`ℝ^d` (`EuclideanSpace ℝ (Fin d)`) contains a compact subset `C` of `d`-dimensional Lebesgue
measure zero (`volume C = 0`) that is a universal differentiability set (`IsUniversalDiffSet C`),
i.e., every globally Lipschitz function `f : EuclideanSpace ℝ (Fin d) → ℝ` is Fréchet
differentiable at some point of `C`. -/
megatheorem dore_maleva_exists_isCompact_volume_eq_zero_isUniversalDiffSet {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact C ∧ MeasureTheory.volume C = 0 ∧ IsUniversalDiffSet C

/-- Planar Doré–Maleva specialization: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` contains a
compact Lebesgue-null universal differentiability set. -/
@[megatheorem_corollary]
theorem exists_isCompact_volume_eq_zero_isUniversalDiffSet_fin_two :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact C ∧ MeasureTheory.volume C = 0 ∧ IsUniversalDiffSet C :=
  dore_maleva_exists_isCompact_volume_eq_zero_isUniversalDiffSet (le_refl 2)

/-- Coordinate-free Doré–Maleva theorem: every finite-dimensional real normed vector space `E` of
dimension `2 ≤ Module.finrank ℝ E` equipped with a Borel additive Haar measure `μ` contains a
compact subset `C ⊆ E` with `μ C = 0` that is a universal differentiability set in `E`. -/
@[megatheorem_corollary]
theorem exists_isCompact_measure_eq_zero_isUniversalDiffSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ C : Set E, IsCompact C ∧ μ C = 0 ∧ IsUniversalDiffSet C := by
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨C₀, hC₀_comp, hC₀_vol, hC₀_uds⟩ :=
    dore_maleva_exists_isCompact_volume_eq_zero_isUniversalDiffSet (d := d) hdim
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    simp [d]
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin d)) E hfin).toContinuousLinearEquiv
  refine ⟨e '' C₀, hC₀_comp.image e.continuous, ?_,
    (isUniversalDiffSet_image_iff_cle e).mpr hC₀_uds⟩
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := Measure.map e.symm μ
  have hν_haar : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μ
  have hmap : ν C₀ = μ (e '' C₀) := by
    have h1 : ν C₀ = μ (e.symm ⁻¹' C₀) :=
      e.symm.toHomeomorph.toMeasurableEquiv.map_apply C₀
    rw [h1, e.image_eq_preimage_symm]
  rw [← hmap]
  have hcl : IsCompact (closure C₀) := by
    rwa [hC₀_comp.isClosed.closure_eq]
  have hsmul := Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure ν volume hcl
  rw [hsmul, hC₀_vol, smul_zero]

/-- Open-set localization of Doré–Maleva: in any finite-dimensional real normed vector space `E`
with `2 ≤ Module.finrank ℝ E` and Borel additive Haar measure `μ`, every nonempty open set `U ⊆ E`
contains a compact subset `C ⊆ U` with `μ C = 0` that is a universal differentiability set in
`E`. -/
@[megatheorem_corollary]
theorem exists_isCompact_subset_isOpen_measure_eq_zero_isUniversalDiffSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hdim : 2 ≤ Module.finrank ℝ E) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C : Set E, IsCompact C ∧ C ⊆ U ∧ μ C = 0 ∧ IsUniversalDiffSet C := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨C₁, hC₁_comp, hC₁_null, hC₁_uds⟩ :=
    exists_isCompact_measure_eq_zero_isUniversalDiffSet μ hdim
  obtain ⟨R, hR_sub⟩ := hC₁_comp.isBounded.subset_ball (0 : E)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let r : ℝ := δ / (2 * M)
  have hr_pos : 0 < r := div_pos hδ_pos (mul_pos zero_lt_two hM_pos)
  have hcomp_vadd : IsCompact (x₀ +ᵥ (r • C₁)) := by
    rw [← image_vadd]
    exact (hC₁_comp.smul r).image (continuous_const.add continuous_id)
  refine ⟨x₀ +ᵥ (r • C₁), hcomp_vadd, ?_, ?_, hC₁_uds.vadd_smul_set hr_pos.ne' x₀⟩
  · rintro _ ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    apply hball
    rw [Metric.mem_ball]
    dsimp only
    rw [vadd_eq_add, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le]
    have hy_lt : ‖y‖ < M := by
      have hy_R : dist y 0 < R := Metric.mem_ball.mp (hR_sub hy)
      rw [dist_zero_right] at hy_R
      exact lt_of_lt_of_le hy_R (le_max_left R 1)
    calc
      r * ‖y‖ ≤ r * M := mul_le_mul_of_nonneg_left hy_lt.le hr_pos.le
      _ = δ / 2 := by
        dsimp [r]
        field_simp [hM_pos.ne']
      _ < δ := half_lt_self hδ_pos
  · have hvadd : x₀ +ᵥ (r • C₁) = (fun z ↦ -x₀ + z) ⁻¹' (r • C₁) := by
      ext z
      simp [Set.mem_vadd_set_iff_neg_vadd_mem]
    rw [hvadd, measure_preimage_add, Measure.addHaar_smul, hC₁_null, mul_zero]

/-- Euclidean open-set localization of Doré–Maleva: for `2 ≤ d`, every nonempty open set
`U ⊆ EuclideanSpace ℝ (Fin d)` contains a compact Lebesgue-null universal differentiability
set. -/
@[megatheorem_corollary]
theorem exists_isCompact_subset_isOpen_volume_eq_zero_isUniversalDiffSet {d : ℕ} (hd : 2 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact C ∧ C ⊆ U ∧ MeasureTheory.volume C = 0 ∧ IsUniversalDiffSet C := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa using hd
  exact exists_isCompact_subset_isOpen_measure_eq_zero_isUniversalDiffSet volume hdim hU hne

/-- Preiss–Doré–Maleva dense `σ`-compact Haar-null universal differentiability theorem: every
finite-dimensional real normed vector space `E` with `2 ≤ Module.finrank ℝ E` equipped with a Borel
additive Haar measure `μ` contains a dense `σ`-compact subset `S ⊆ E` with `μ S = 0` that is a
universal differentiability set in `E`. -/
@[megatheorem_corollary]
theorem exists_dense_isSigmaCompact_measure_eq_zero_isUniversalDiffSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ S : Set E, Dense S ∧ IsSigmaCompact S ∧ μ S = 0 ∧ IsUniversalDiffSet S := by
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq E
  have hex : ∀ p : ℕ × ℕ, ∃ C : Set E,
      IsCompact C ∧ C ⊆ Metric.ball (q p.1) (1 / ((p.2 : ℝ) + 1)) ∧ μ C = 0 ∧
        IsUniversalDiffSet C := by
    intro p
    have hpos : (0 : ℝ) < 1 / ((p.2 : ℝ) + 1) := by positivity
    exact exists_isCompact_subset_isOpen_measure_eq_zero_isUniversalDiffSet μ hdim
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hpos)
  choose C hC_comp hC_sub hC_null hC_uds using hex
  refine ⟨⋃ p : ℕ × ℕ, C p, ?_, ?_, ?_, ?_⟩
  · rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    have hq_ball : (Metric.ball x (ε / 2) ∩ range q).Nonempty :=
      hq_dense.inter_open_nonempty (Metric.ball x (ε / 2)) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (half_pos hε))
    obtain ⟨_, hqn, ⟨n, rfl⟩⟩ := hq_ball
    obtain ⟨z, hz⟩ := (hC_uds (n, m)).nonempty
    refine ⟨z, ?_, mem_iUnion.mpr ⟨(n, m), hz⟩⟩
    have hz_ball : dist z (q n) < 1 / ((m : ℝ) + 1) :=
      Metric.mem_ball.mp (hC_sub (n, m) hz)
    have hqn_ball : dist (q n) x < ε / 2 := Metric.mem_ball.mp hqn
    rw [Metric.mem_ball]
    calc
      dist z x ≤ dist z (q n) + dist (q n) x := dist_triangle z (q n) x
      _ < 1 / ((m : ℝ) + 1) + ε / 2 := add_lt_add hz_ball hqn_ball
      _ < ε / 2 + ε / 2 := add_lt_add_left hm (ε / 2)
      _ = ε := add_halves ε
  · exact isSigmaCompact_iUnion_of_isCompact C hC_comp
  · exact measure_iUnion_null hC_null
  · exact (hC_uds (0, 0)).mono (subset_iUnion C (0, 0))

/-- Euclidean dense `σ`-compact Lebesgue-null universal differentiability theorem (`2 ≤ d`). -/
@[megatheorem_corollary]
theorem exists_dense_isSigmaCompact_volume_eq_zero_isUniversalDiffSet {d : ℕ} (hd : 2 ≤ d) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      Dense S ∧ IsSigmaCompact S ∧ MeasureTheory.volume S = 0 ∧ IsUniversalDiffSet S := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa using hd
  exact exists_dense_isSigmaCompact_measure_eq_zero_isUniversalDiffSet volume hdim

end PaperLib.NormedSpace
