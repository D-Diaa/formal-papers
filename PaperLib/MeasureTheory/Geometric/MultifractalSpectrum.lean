/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.PointwiseDimension
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.MeasureDimension

/-!
# Multifractal Level Sets, Spectra, and One-Lipschitz Envelopes

This module defines the local dimension level sets (`E_μ(h)`, `E_μ(≤ h)`, `E_μ(< h)`, and the exact
level set `\widetilde{E}_μ(h)` restricted to `μ.support`), the Hausdorff multifractal spectra
(`D_μ(h)`, `D_μ^≤(h)`, `D_μ^<(h)`), and the least `1`-Lipschitz majorant `\widehat{g}` on `ℝ`.
It establishes Borel measurability, monotonicity, the Frostman upper bound `D_μ^≤(h) ≤ h`, the
pointwise decomposition `D_μ^≤(h) = max (D_μ(h)) (⨆ t < h, D_μ^≤(t))`, the McShane–Whitney
characterization of the least `1`-Lipschitz majorant, and concrete evaluations on `ℝ`. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

- `MeasureTheory.localDimLevelSet`, `MeasureTheory.localDimLeLevelSet`,
  `MeasureTheory.localDimLtLevelSet`, `MeasureTheory.exactLocalDimLevelSet`: level sets of
  `lowerPointwiseDim` and exact local dimension inside `μ.support`.
- `MeasureTheory.multifractalSpectrum`, `MeasureTheory.multifractalLeSpectrum`,
  `MeasureTheory.multifractalLtSpectrum`, `MeasureTheory.exactMultifractalSpectrum`: Hausdorff
  dimension spectra of the local dimension level sets.
- `MeasureTheory.leastOneLipschitzMajorant`: least `1`-Lipschitz majorant `\widehat{g}` on `ℝ`.

## Main results

- `MeasureTheory.measurableSet_localDimLevelSet`, `MeasureTheory.measurableSet_localDimLeLevelSet`,
  `MeasureTheory.measurableSet_localDimLtLevelSet`,
  `MeasureTheory.measurableSet_exactLocalDimLevelSet`: Borel measurability of the level sets.
- `MeasureTheory.multifractalLeSpectrum_le_ofReal`: Frostman upper bound `D_μ^≤(h) ≤ h`.
- `MeasureTheory.multifractalLeSpectrum_eq_max_iSup_lt`,
  `MeasureTheory.multifractalLtSpectrum_eq_iSup_le`: left-continuity decomposition of the sublevel
  spectra.
- `MeasureTheory.lipschitzWith_one_leastOneLipschitzMajorant`,
  `MeasureTheory.leastOneLipschitzMajorant_eq_iSup_sub_abs`: `1`-Lipschitz regularity and the
  McShane–Whitney supremum formula.
- `MeasureTheory.multifractalSpectrum_dirac`, `MeasureTheory.multifractalLeSpectrum_volume_Icc`:
  concrete evaluations for Dirac masses and Lebesgue measure on `[0, 1]`.

## References

- K. J. Falconer, *Techniques in Fractal Geometry*, John Wiley & Sons, 1997.
- K. J. Falconer, *Fractal Geometry*, John Wiley & Sons, 2003, doi:10.1002/0470013850.
- J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer-Verlag, 2001,
  doi:10.1007/978-1-4613-0131-8.
- E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. 40 (1934), 837–842,
  doi:10.1090/s0002-9904-1934-05978-0.
- L. Olsen, *A multifractal formalism*, Adv. Math. 116 (1995), 82–196,
  doi:10.1006/aima.1995.1066.
- Y. B. Pesin, *Dimension Theory in Dynamical Systems*, Univ. of Chicago Press, 1997,
  doi:10.7208/chicago/9780226662237.001.0001.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### Local Dimension Level Sets and Multifractal Spectra -/

section LevelSets

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The lower local dimension `h`-level set `E_μ(h)` inside `μ.support`:
`{x ∈ μ.support | lowerPointwiseDim μ x = ENNReal.ofReal h}`. -/
@[expose] def localDimLevelSet (μ : Measure X) (h : ℝ) : Set X :=
  {x ∈ μ.support | lowerPointwiseDim μ x = ENNReal.ofReal h}

/-- The lower local dimension sublevel set `E_μ(≤ h)` inside `μ.support`. -/
@[expose] def localDimLeLevelSet (μ : Measure X) (h : ℝ) : Set X :=
  {x ∈ μ.support | lowerPointwiseDim μ x ≤ ENNReal.ofReal h}

/-- The lower local dimension strict sublevel set `E_μ(< h)` inside `μ.support`. -/
@[expose] def localDimLtLevelSet (μ : Measure X) (h : ℝ) : Set X :=
  {x ∈ μ.support | lowerPointwiseDim μ x < ENNReal.ofReal h}

/-- The exact local dimension level set `\widetilde{E}_μ(h)` inside `μ.support`. -/
@[expose] def exactLocalDimLevelSet (μ : Measure X) (h : ℝ) : Set X :=
  {x ∈ μ.support |
    lowerPointwiseDim μ x = ENNReal.ofReal h ∧ upperPointwiseDim μ x = ENNReal.ofReal h}

/-- Definitional unfolding of `MeasureTheory.localDimLevelSet`. -/
theorem localDimLevelSet_def (μ : Measure X) (h : ℝ) :
    localDimLevelSet μ h = {x ∈ μ.support | lowerPointwiseDim μ x = ENNReal.ofReal h} := rfl

/-- Definitional unfolding of `MeasureTheory.localDimLeLevelSet`. -/
theorem localDimLeLevelSet_def (μ : Measure X) (h : ℝ) :
    localDimLeLevelSet μ h = {x ∈ μ.support | lowerPointwiseDim μ x ≤ ENNReal.ofReal h} := rfl

/-- Definitional unfolding of `MeasureTheory.localDimLtLevelSet`. -/
theorem localDimLtLevelSet_def (μ : Measure X) (h : ℝ) :
    localDimLtLevelSet μ h = {x ∈ μ.support | lowerPointwiseDim μ x < ENNReal.ofReal h} := rfl

/-- Definitional unfolding of `MeasureTheory.exactLocalDimLevelSet`. -/
theorem exactLocalDimLevelSet_def (μ : Measure X) (h : ℝ) :
    exactLocalDimLevelSet μ h =
      {x ∈ μ.support |
        lowerPointwiseDim μ x = ENNReal.ofReal h ∧ upperPointwiseDim μ x = ENNReal.ofReal h} :=
  rfl

/-- Membership characterization for `MeasureTheory.localDimLevelSet`. -/
@[simp, grind =]
theorem mem_localDimLevelSet_iff {μ : Measure X} {h : ℝ} {x : X} :
    x ∈ localDimLevelSet μ h ↔ x ∈ μ.support ∧ lowerPointwiseDim μ x = ENNReal.ofReal h :=
  Iff.rfl

/-- Membership characterization for `MeasureTheory.localDimLeLevelSet`. -/
@[simp, grind =]
theorem mem_localDimLeLevelSet_iff {μ : Measure X} {h : ℝ} {x : X} :
    x ∈ localDimLeLevelSet μ h ↔ x ∈ μ.support ∧ lowerPointwiseDim μ x ≤ ENNReal.ofReal h :=
  Iff.rfl

/-- Membership characterization for `MeasureTheory.localDimLtLevelSet`. -/
@[simp, grind =]
theorem mem_localDimLtLevelSet_iff {μ : Measure X} {h : ℝ} {x : X} :
    x ∈ localDimLtLevelSet μ h ↔ x ∈ μ.support ∧ lowerPointwiseDim μ x < ENNReal.ofReal h :=
  Iff.rfl

/-- Membership characterization for `MeasureTheory.exactLocalDimLevelSet`. -/
@[simp, grind =]
theorem mem_exactLocalDimLevelSet_iff {μ : Measure X} {h : ℝ} {x : X} :
    x ∈ exactLocalDimLevelSet μ h ↔
      x ∈ μ.support ∧
        lowerPointwiseDim μ x = ENNReal.ofReal h ∧ upperPointwiseDim μ x = ENNReal.ofReal h :=
  Iff.rfl

/-- Inclusion `E_μ(h) ⊆ E_μ(≤ h)`. -/
theorem localDimLevelSet_subset_le (μ : Measure X) (h : ℝ) :
    localDimLevelSet μ h ⊆ localDimLeLevelSet μ h := fun _ ⟨hx, heq⟩ ↦ ⟨hx, heq.le⟩

/-- Inclusion `E_μ(< h) ⊆ E_μ(≤ h)`. -/
theorem localDimLtLevelSet_subset_le (μ : Measure X) (h : ℝ) :
    localDimLtLevelSet μ h ⊆ localDimLeLevelSet μ h := fun _ ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩

/-- Inclusion `\widetilde{E}_μ(h) ⊆ E_μ(h)`. -/
theorem exactLocalDimLevelSet_subset (μ : Measure X) (h : ℝ) :
    exactLocalDimLevelSet μ h ⊆ localDimLevelSet μ h := fun _ ⟨hx, heq, _⟩ ↦ ⟨hx, heq⟩

/-- Monotonicity of `localDimLeLevelSet` in the threshold `h`. -/
@[gcongr]
theorem localDimLeLevelSet_mono (μ : Measure X) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    localDimLeLevelSet μ h₁ ⊆ localDimLeLevelSet μ h₂ := fun _ ⟨hx, hle⟩ ↦
  ⟨hx, hle.trans (ENNReal.ofReal_le_ofReal hh)⟩

/-- Monotonicity of `localDimLtLevelSet` in the threshold `h`. -/
@[gcongr]
theorem localDimLtLevelSet_mono (μ : Measure X) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    localDimLtLevelSet μ h₁ ⊆ localDimLtLevelSet μ h₂ := fun _ ⟨hx, hlt⟩ ↦
  ⟨hx, hlt.trans_le (ENNReal.ofReal_le_ofReal hh)⟩

/-- For nonpositive thresholds `h ≤ 0`, the strict sublevel set `E_μ(< h)` is empty. -/
theorem localDimLtLevelSet_of_nonpos (μ : Measure X) {h : ℝ} (hh : h ≤ 0) :
    localDimLtLevelSet μ h = ∅ := by
  ext x
  simp [ENNReal.ofReal_eq_zero.mpr hh]

/-- Partition of `E_μ(≤ h)` into `E_μ(h) ∪ E_μ(< h)`. -/
theorem localDimLeLevelSet_eq_union_lt_level (μ : Measure X) (h : ℝ) :
    localDimLeLevelSet μ h = localDimLevelSet μ h ∪ localDimLtLevelSet μ h := by
  ext x
  simp only [mem_localDimLeLevelSet_iff, mem_union, mem_localDimLevelSet_iff,
    mem_localDimLtLevelSet_iff]
  constructor
  · rintro ⟨hx, hle⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl ⟨hx, heq⟩
    · exact Or.inr ⟨hx, hlt⟩
  · rintro (⟨hx, heq⟩ | ⟨hx, hlt⟩)
    · exact ⟨hx, heq.le⟩
    · exact ⟨hx, hlt.le⟩

/-- Countable exhaustion of `E_μ(< h)` by sublevel sets `E_μ(≤ h - 1 / (n + 1))` for `0 < h`. -/
theorem localDimLtLevelSet_eq_iUnion_le (μ : Measure X) {h : ℝ} (hh : 0 < h) :
    localDimLtLevelSet μ h = ⋃ n : ℕ, localDimLeLevelSet μ (h - 1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_localDimLtLevelSet_iff, mem_iUnion, mem_localDimLeLevelSet_iff]
  constructor
  · rintro ⟨hx, hlt⟩
    have hlt_real : (lowerPointwiseDim μ x).toReal < h := by
      have htop : lowerPointwiseDim μ x ≠ ⊤ := ne_top_of_lt hlt
      simpa [ENNReal.toReal_ofReal hh.le] using
        (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_real)
    refine ⟨n, hx, ?_⟩
    have hsub : (lowerPointwiseDim μ x).toReal ≤ h - 1 / ((n : ℝ) + 1) := by linarith
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hlt)]
    exact ENNReal.ofReal_le_ofReal hsub
  · rintro ⟨n, hx, hle⟩
    refine ⟨hx, hle.trans_lt ?_⟩
    by_cases hnonneg : 0 ≤ h - 1 / ((n : ℝ) + 1)
    · exact (ENNReal.ofReal_lt_ofReal_iff hh).mpr
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hnonneg)]
      exact ENNReal.ofReal_pos.mpr hh

/-- Borel measurability of `localDimLevelSet` on Borel pseudometric spaces. -/
@[measurability]
theorem measurableSet_localDimLevelSet [OpensMeasurableSpace X]
    (μ : Measure X) (h : ℝ) : MeasurableSet (localDimLevelSet μ h) :=
  μ.isClosed_support.measurableSet.inter
    ((measurable_lowerPointwiseDim μ) (measurableSet_singleton _))

/-- Borel measurability of `localDimLeLevelSet` on Borel pseudometric spaces. -/
@[measurability]
theorem measurableSet_localDimLeLevelSet [OpensMeasurableSpace X]
    (μ : Measure X) (h : ℝ) : MeasurableSet (localDimLeLevelSet μ h) :=
  μ.isClosed_support.measurableSet.inter
    ((measurable_lowerPointwiseDim μ) measurableSet_Iic)

/-- Borel measurability of `localDimLtLevelSet` on Borel pseudometric spaces. -/
@[measurability]
theorem measurableSet_localDimLtLevelSet [OpensMeasurableSpace X]
    (μ : Measure X) (h : ℝ) : MeasurableSet (localDimLtLevelSet μ h) :=
  μ.isClosed_support.measurableSet.inter
    ((measurable_lowerPointwiseDim μ) measurableSet_Iio)

/-- Borel measurability of `exactLocalDimLevelSet` on Borel pseudometric spaces. -/
@[measurability]
theorem measurableSet_exactLocalDimLevelSet [OpensMeasurableSpace X]
    (μ : Measure X) (h : ℝ) : MeasurableSet (exactLocalDimLevelSet μ h) :=
  μ.isClosed_support.measurableSet.inter <|
    ((measurable_lowerPointwiseDim μ) (measurableSet_singleton _)).inter
      ((measurable_upperPointwiseDim μ) (measurableSet_singleton _))

end LevelSets

/-! ### Multifractal Spectra and Frostman Bounds -/

section MetricSpectra

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The Hausdorff multifractal spectrum `D_μ(h) := dimH (E_μ(h))`. -/
@[expose] noncomputable def multifractalSpectrum (μ : Measure X) (h : ℝ) : ℝ≥0∞ :=
  dimH (localDimLevelSet μ h)

/-- The sublevel Hausdorff multifractal spectrum `D_μ^≤(h) := dimH (E_μ(≤ h))`. -/
@[expose] noncomputable def multifractalLeSpectrum (μ : Measure X) (h : ℝ) : ℝ≥0∞ :=
  dimH (localDimLeLevelSet μ h)

/-- The strict-sublevel Hausdorff multifractal spectrum `D_μ^<(h) := dimH (E_μ(< h))`. -/
@[expose] noncomputable def multifractalLtSpectrum (μ : Measure X) (h : ℝ) : ℝ≥0∞ :=
  dimH (localDimLtLevelSet μ h)

/-- The exact local dimension Hausdorff spectrum
`\widetilde{D}_μ(h) := dimH (\widetilde{E}_μ(h))`. -/
@[expose] noncomputable def exactMultifractalSpectrum (μ : Measure X) (h : ℝ) : ℝ≥0∞ :=
  dimH (exactLocalDimLevelSet μ h)

/-- Definitional unfolding of `MeasureTheory.multifractalSpectrum`. -/
theorem multifractalSpectrum_def (μ : Measure X) (h : ℝ) :
    multifractalSpectrum μ h = dimH (localDimLevelSet μ h) := rfl

/-- Definitional unfolding of `MeasureTheory.multifractalLeSpectrum`. -/
theorem multifractalLeSpectrum_def (μ : Measure X) (h : ℝ) :
    multifractalLeSpectrum μ h = dimH (localDimLeLevelSet μ h) := rfl

/-- Definitional unfolding of `MeasureTheory.multifractalLtSpectrum`. -/
theorem multifractalLtSpectrum_def (μ : Measure X) (h : ℝ) :
    multifractalLtSpectrum μ h = dimH (localDimLtLevelSet μ h) := rfl

/-- Definitional unfolding of `MeasureTheory.exactMultifractalSpectrum`. -/
theorem exactMultifractalSpectrum_def (μ : Measure X) (h : ℝ) :
    exactMultifractalSpectrum μ h = dimH (exactLocalDimLevelSet μ h) := rfl

/-- Inequality `D_μ(h) ≤ D_μ^≤(h)`. -/
theorem multifractalSpectrum_le_multifractalLeSpectrum (μ : Measure X) (h : ℝ) :
    multifractalSpectrum μ h ≤ multifractalLeSpectrum μ h :=
  dimH_mono (localDimLevelSet_subset_le μ h)

/-- Inequality `D_μ^<(h) ≤ D_μ^≤(h)`. -/
theorem multifractalLtSpectrum_le_multifractalLeSpectrum (μ : Measure X) (h : ℝ) :
    multifractalLtSpectrum μ h ≤ multifractalLeSpectrum μ h :=
  dimH_mono (localDimLtLevelSet_subset_le μ h)

/-- Inequality `\widetilde{D}_μ(h) ≤ D_μ(h)`. -/
theorem exactMultifractalSpectrum_le_multifractalSpectrum (μ : Measure X) (h : ℝ) :
    exactMultifractalSpectrum μ h ≤ multifractalSpectrum μ h :=
  dimH_mono (exactLocalDimLevelSet_subset μ h)

/-- Monotonicity of `multifractalLeSpectrum` in the threshold `h`. -/
@[gcongr]
theorem multifractalLeSpectrum_mono (μ : Measure X) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    multifractalLeSpectrum μ h₁ ≤ multifractalLeSpectrum μ h₂ :=
  dimH_mono (localDimLeLevelSet_mono μ hh)

/-- Monotonicity of `multifractalLtSpectrum` in the threshold `h`. -/
@[gcongr]
theorem multifractalLtSpectrum_mono (μ : Measure X) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    multifractalLtSpectrum μ h₁ ≤ multifractalLtSpectrum μ h₂ :=
  dimH_mono (localDimLtLevelSet_mono μ hh)

/-- The sublevel spectrum `D_μ^≤(h)` is bounded above by `dimH μ.support`. -/
theorem multifractalLeSpectrum_le_dimH_support (μ : Measure X) (h : ℝ) :
    multifractalLeSpectrum μ h ≤ dimH μ.support :=
  dimH_mono fun _ hx ↦ hx.1

/-- For nonpositive thresholds `h ≤ 0`, the strict-sublevel spectrum `D_μ^<(h)` vanishes. -/
@[simp]
theorem multifractalLtSpectrum_of_nonpos (μ : Measure X) {h : ℝ} (hh : h ≤ 0) :
    multifractalLtSpectrum μ h = 0 := by
  rw [multifractalLtSpectrum_def, localDimLtLevelSet_of_nonpos μ hh, dimH_empty]

/-- At `h = 0`, the sublevel spectrum coincides with the level spectrum: `D_μ^≤(0) = D_μ(0)`. -/
theorem multifractalLeSpectrum_zero (μ : Measure X) :
    multifractalLeSpectrum μ 0 = multifractalSpectrum μ 0 := by
  rw [multifractalLeSpectrum_def, localDimLeLevelSet_eq_union_lt_level,
    localDimLtLevelSet_of_nonpos μ le_rfl, union_empty, multifractalSpectrum_def]

/-- Decomposition of the sublevel spectrum:
`D_μ^≤(h) = max (D_μ(h)) (⨆ n : ℕ, D_μ^≤(h - 1 / (n + 1)))` for `0 < h`. -/
theorem multifractalLeSpectrum_eq_max_iSup_lt (μ : Measure X) {h : ℝ} (hh : 0 < h) :
    multifractalLeSpectrum μ h =
      max (multifractalSpectrum μ h)
        (⨆ n : ℕ, multifractalLeSpectrum μ (h - 1 / ((n : ℝ) + 1))) := by
  rw [multifractalLeSpectrum_def, localDimLeLevelSet_eq_union_lt_level, dimH_union,
    localDimLtLevelSet_eq_iUnion_le μ hh, dimH_iUnion]
  rfl

/-- Strict-sublevel spectrum equals the countable left limit of sublevel spectra for `0 < h`. -/
theorem multifractalLtSpectrum_eq_iSup_le (μ : Measure X) {h : ℝ} (hh : 0 < h) :
    multifractalLtSpectrum μ h = ⨆ n : ℕ, multifractalLeSpectrum μ (h - 1 / ((n : ℝ) + 1)) := by
  rw [multifractalLtSpectrum_def, localDimLtLevelSet_eq_iUnion_le μ hh, dimH_iUnion]
  rfl

/-- **Frostman upper bound for the sublevel spectrum**: for any finite measure `μ` on a separable
Borel metric space and `0 ≤ h`, `D_μ^≤(h) ≤ ENNReal.ofReal h`. -/
theorem multifractalLeSpectrum_le_ofReal [SeparableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {h : ℝ} (hh : 0 ≤ h) :
    multifractalLeSpectrum μ h ≤ ENNReal.ofReal h :=
  dimH_le_of_forall_lowerPointwiseDim_le (μ := μ) hh fun _ hx ↦ hx.2

end MetricSpectra

/-! ### Least 1-Lipschitz Majorant on ℝ -/

section OneLipschitzEnvelope

private lemma sub_le_abs_of_lipschitzWith_one {h : ℝ → ℝ} (hlip : LipschitzWith 1 h)
    (a b : ℝ) : h a - h b ≤ |a - b| := by
  have hL := hlip.dist_le_mul a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hL
  exact (le_abs_self _).trans hL

private lemma lipschitzWith_one_of_le_add_abs {f : ℝ → ℝ}
    (hle : ∀ a b : ℝ, f a ≤ f b + |a - b|) : LipschitzWith 1 f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  have h1 := hle x y
  have h2 := hle y x
  rw [abs_sub_comm y x] at h2
  exact ⟨by linarith, by linarith⟩

/-- The least `1`-Lipschitz majorant of a real-valued function `g : ℝ → ℝ`, defined at `x` by
`sInf {v : ℝ | ∃ h : ℝ → ℝ, LipschitzWith 1 h ∧ (∀ y, g y ≤ h y) ∧ h x = v}`. -/
@[expose] noncomputable def leastOneLipschitzMajorant (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ h : ℝ → ℝ, LipschitzWith 1 h ∧ (∀ y, g y ≤ h y) ∧ h x = v}

/-- Definitional unfolding of `MeasureTheory.leastOneLipschitzMajorant`. -/
theorem leastOneLipschitzMajorant_def (g : ℝ → ℝ) (x : ℝ) :
    leastOneLipschitzMajorant g x =
      sInf {v : ℝ | ∃ h : ℝ → ℝ, LipschitzWith 1 h ∧ (∀ y, g y ≤ h y) ∧ h x = v} := rfl

/-- Any function admitting a `1`-Lipschitz majorant is bounded above by
`leastOneLipschitzMajorant g`. -/
theorem le_leastOneLipschitzMajorant {g : ℝ → ℝ}
    (hmaj : ∃ h : ℝ → ℝ, LipschitzWith 1 h ∧ ∀ y, g y ≤ h y) (x : ℝ) :
    g x ≤ leastOneLipschitzMajorant g x := by
  obtain ⟨h₀, hh₀_lip, hh₀_ge⟩ := hmaj
  rw [leastOneLipschitzMajorant_def]
  exact le_csInf ⟨h₀ x, h₀, hh₀_lip, hh₀_ge, rfl⟩ fun _ ⟨_, _, hge, hv⟩ ↦ hv ▸ hge x

/-- Minimality of `leastOneLipschitzMajorant g` among all `1`-Lipschitz majorants `h` of `g`. -/
theorem leastOneLipschitzMajorant_le_of_lipschitz {g h : ℝ → ℝ}
    (hlip : LipschitzWith 1 h) (hge : ∀ y, g y ≤ h y) (x : ℝ) :
    leastOneLipschitzMajorant g x ≤ h x := by
  rw [leastOneLipschitzMajorant_def]
  exact csInf_le ⟨g x, fun _ ⟨_, _, h'ge, hv⟩ ↦ hv ▸ h'ge x⟩ ⟨h, hlip, hge, rfl⟩

/-- Whenever `g` admits a `1`-Lipschitz majorant, `leastOneLipschitzMajorant g` is itself
`1`-Lipschitz. -/
theorem lipschitzWith_one_leastOneLipschitzMajorant {g : ℝ → ℝ}
    (hmaj : ∃ h : ℝ → ℝ, LipschitzWith 1 h ∧ ∀ y, g y ≤ h y) :
    LipschitzWith 1 (leastOneLipschitzMajorant g) := by
  obtain ⟨h₀, hh₀_lip, hh₀_ge⟩ := hmaj
  refine lipschitzWith_one_of_le_add_abs fun a b ↦ ?_
  rw [← sub_le_iff_le_add]
  nth_rw 2 [leastOneLipschitzMajorant_def]
  refine le_csInf ⟨h₀ b, h₀, hh₀_lip, hh₀_ge, rfl⟩ ?_
  rintro _ ⟨h, hlip, hge, hv⟩
  rw [← hv, sub_le_iff_le_add]
  have hstep : leastOneLipschitzMajorant g a ≤ h a :=
    leastOneLipschitzMajorant_le_of_lipschitz hlip hge a
  have hdist : h a - h b ≤ |a - b| := sub_le_abs_of_lipschitzWith_one hlip a b
  linarith

/-- McShane–Whitney formula: whenever `g` admits a `1`-Lipschitz majorant,
`leastOneLipschitzMajorant g x = sSup (Set.range fun y ↦ g y - |x - y|)`. -/
theorem leastOneLipschitzMajorant_eq_iSup_sub_abs {g : ℝ → ℝ}
    (hmaj : ∃ h : ℝ → ℝ, LipschitzWith 1 h ∧ ∀ y, g y ≤ h y) (x : ℝ) :
    leastOneLipschitzMajorant g x = sSup (Set.range fun y : ℝ ↦ g y - |x - y|) := by
  obtain ⟨h₀, hh₀_lip, hh₀_ge⟩ := hmaj
  let φ : ℝ → ℝ := fun z ↦ sSup (Set.range fun y : ℝ ↦ g y - |z - y|)
  have hbdd : ∀ z, BddAbove (Set.range fun y : ℝ ↦ g y - |z - y|) := fun z ↦
    ⟨h₀ z, by
      rintro _ ⟨y, rfl⟩
      have hdist : h₀ y - h₀ z ≤ |z - y| := by
        simpa [abs_sub_comm y z] using sub_le_abs_of_lipschitzWith_one hh₀_lip y z
      linarith [hh₀_ge y]⟩
  have hφ_ge : ∀ z, g z ≤ φ z := fun z ↦
    le_csSup (hbdd z) ⟨z, by simp⟩
  have hφ_lip : LipschitzWith 1 φ := by
    refine lipschitzWith_one_of_le_add_abs fun p q ↦ ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    have htri : |q - y| ≤ |p - y| + |p - q| := by
      simpa [abs_sub_comm p q, add_comm] using abs_sub_le q p y
    have hle_q : g y - |q - y| ≤ φ q := le_csSup (hbdd q) ⟨y, rfl⟩
    linarith
  refine le_antisymm (leastOneLipschitzMajorant_le_of_lipschitz hφ_lip hφ_ge x) ?_
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  have hdist : leastOneLipschitzMajorant g y - leastOneLipschitzMajorant g x ≤ |x - y| := by
    simpa [abs_sub_comm y x] using sub_le_abs_of_lipschitzWith_one
      (lipschitzWith_one_leastOneLipschitzMajorant ⟨h₀, hh₀_lip, hh₀_ge⟩) y x
  linarith [le_leastOneLipschitzMajorant ⟨h₀, hh₀_lip, hh₀_ge⟩ y]

end OneLipschitzEnvelope

/-! ### Concrete Witnesses on ℝ -/

section Witnesses

/-- A Dirac point mass `δ_x` on `ℝ` has multifractal spectrum `0` at every `h`
(since its support is contained in `{x}`). -/
theorem multifractalSpectrum_dirac (x : ℝ) (h : ℝ) :
    multifractalSpectrum (Measure.dirac x) h = 0 := by
  rw [multifractalSpectrum_def]
  refine nonpos_iff_eq_zero.mp ?_
  calc dimH (localDimLevelSet (Measure.dirac x) h)
      ≤ dimH (Measure.dirac x).support := dimH_mono fun _ hx ↦ hx.1
    _ ≤ dimH ({x} : Set ℝ) := dimH_mono <| by
        intro y hy
        rw [mem_singleton_iff]
        by_contra hne
        rw [Measure.mem_support_iff] at hy
        have hsmall : ∀ᶠ u : Set ℝ in (𝓝 y).smallSets, u ⊆ ({x} : Set ℝ)ᶜ :=
          eventually_smallSets_subset.mpr (isOpen_compl_singleton.mem_nhds hne)
        obtain ⟨u, hu_pos, hu_sub⟩ := (hy.and_eventually hsmall).exists
        have hzero : (Measure.dirac x) u = 0 :=
          measure_mono_null hu_sub (by simp)
        exact hu_pos.ne' hzero
    _ = 0 := dimH_singleton x

/-- For `volume.restrict (Icc 0 1)` on `ℝ`, `D_μ^≤(1) = 1` and `D_μ^≤(1/2) = 0`. -/
theorem multifractalLeSpectrum_volume_Icc :
    multifractalLeSpectrum (volume.restrict (Icc (0 : ℝ) 1)) 1 = 1 ∧
      multifractalLeSpectrum (volume.restrict (Icc (0 : ℝ) 1)) (1 / 2) = 0 := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have h1 : multifractalLeSpectrum μ 1 = 1 := by
    refine le_antisymm ?_ ?_
    · simpa using multifractalLeSpectrum_le_ofReal (μ := μ) zero_le_one
    · have hsub : Ioo (0 : ℝ) 1 ⊆ localDimLeLevelSet μ 1 := fun y hy ↦ by
        refine ⟨?_, ?_⟩
        · rw [Measure.mem_support_iff, (Metric.nhds_basis_ball.smallSets).frequently_iff]
          intro r hr
          refine ⟨Metric.ball y r, Subset.rfl, ?_⟩
          rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
          have hIoo : (Ioo (max 0 (y - r)) (min 1 (y + r))).Nonempty := by
            rw [nonempty_Ioo]
            simp only [lt_min_iff, max_lt_iff]
            exact ⟨⟨zero_lt_one, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith⟩⟩
          have hvol : 0 < volume (Ioo (max 0 (y - r)) (min 1 (y + r))) := by
            rw [Real.volume_Ioo, ENNReal.ofReal_pos]
            exact sub_pos.mpr (nonempty_Ioo.mp hIoo)
          refine lt_of_lt_of_le hvol (measure_mono ?_)
          rintro z ⟨hz1, hz2⟩
          simp only [max_lt_iff, lt_min_iff] at hz1 hz2
          exact ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith),
            ⟨hz1.1.le, hz2.1.le⟩⟩
        · have hcongr : (fun r ↦ pointwiseDimRatio μ y r) =ᶠ[𝓝[>] 0]
              fun r ↦ pointwiseDimRatio (volume : Measure ℝ) y r := by
            filter_upwards [Ioo_mem_nhdsGT (lt_min hy.1 (sub_pos.mpr hy.2))] with r hr
            have hball_sub : Metric.ball y r ⊆ Icc (0 : ℝ) 1 := fun z hz ↦ by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
              have hry : r < y := hr.2.trans_le (min_le_left _ _)
              have hr1 : r < 1 - y := hr.2.trans_le (min_le_right _ _)
              exact ⟨by linarith, by linarith⟩
            have hmeq : μ (Metric.ball y r) = volume (Metric.ball y r) := by
              dsimp [μ]
              rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
                inter_eq_left.mpr hball_sub]
            simp only [pointwiseDimRatio_def, Measure.real, hmeq]
          have hdim_eq : lowerPointwiseDim μ y = lowerPointwiseDim (volume : Measure ℝ) y :=
            Filter.liminf_congr hcongr
          rw [hdim_eq, lowerPointwiseDim_volume y, ENNReal.ofReal_one]
      have hdim_Ioo : (1 : ℝ≥0∞) ≤ dimH (Ioo (0 : ℝ) 1) := by
        have hpos : 0 < (volume : Measure ℝ) (Ioo (0 : ℝ) 1) := by
          rw [Real.volume_Ioo]; simp
        have hdim_ofReal := ofReal_le_dimH_of_forall_le_lowerPointwiseDim
          (μ := (volume : Measure ℝ)) (E := Ioo (0 : ℝ) 1) hpos
          (fun y _ ↦ by rw [lowerPointwiseDim_volume y, ENNReal.ofReal_one])
        simpa only [ENNReal.ofReal_one] using hdim_ofReal
      exact hdim_Ioo.trans (dimH_mono hsub)
  have h2 : multifractalLeSpectrum μ (1 / 2) = 0 := by
    have hemp : localDimLeLevelSet μ (1 / 2) = ∅ := by
      ext y
      simp only [mem_localDimLeLevelSet_iff, mem_empty_iff_false, iff_false, not_and]
      intro _
      have hlow : ENNReal.ofReal 1 ≤ lowerPointwiseDim μ y := by
        refine ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow (C := 2) ?_
        refine eventually_nhdsWithin_of_forall fun r hr ↦ ?_
        refine (Measure.restrict_le_self _).trans ?_
        rw [Real.volume_ball]
        simp [mul_comm, hr.le]
      exact not_le_of_gt <|
        ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)).trans_le hlow
    rw [multifractalLeSpectrum_def, hemp, dimH_empty]
  exact ⟨h1, h2⟩

end Witnesses

end MeasureTheory
