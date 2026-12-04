module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Planar Axis-Parallel Rectangles, Differentiation Bases, Oscillation, and Zygmund Spaces

This module develops foundational planar strong differentiation infrastructure with respect to
families of half-open axis-parallel rectangles `[a, b) × [c, d)` in `ℝ × ℝ` equipped with planar
Lebesgue measure `volume : Measure (ℝ × ℝ)` and the canonical product sup-metric:

1. **Axis-parallel rectangles and differentiation bases**: half-open rectangles
   `PaperLib.MeasureTheory.axisRect`, the full planar rectangle family
   `PaperLib.MeasureTheory.allAxisRects` (`ℛ`), side-restricted families
   `PaperLib.MeasureTheory.sideAxisRects` (`ℛ_C`), exact Lebesgue volume and metric diameter
   formulas, the differentiation basis predicate `PaperLib.MeasureTheory.IsRectDiffBasis`, and
   metric, closure, and infimum characterizations of `IsRectDiffBasis (sideAxisRects C)`.
2. **Shrinking rectangle filters, averages, oscillation, and differentiability classes**: the
   shrinking filter `PaperLib.MeasureTheory.rectShrinkFilter`, integral average
   `PaperLib.MeasureTheory.rectAvg`, `ℝ≥0∞`-valued upper oscillation functional
   `PaperLib.MeasureTheory.rectOscillation` (`δ_M(z, f)`), zero-oscillation limit characterization,
   infinite-oscillation characterization, subadditivity, vanishing at continuity points, and the
   strong differentiation class `PaperLib.MeasureTheory.rectDiffClass` (`ℱ(M)`).
3. **Planar Orlicz and Zygmund `L(1 + log⁺ L)(ℝ²)` classes**: modular planar Orlicz membership
   `PaperLib.MeasureTheory.MemPlanarOrlicz`, the Zygmund profile
   `PaperLib.MeasureTheory.zygmundProfile` (`|t| * (1 + log (max 1 |t|))`) with convexity,
   monotonicity, `Δ₂` doubling, and submultiplicativity, and the planar Zygmund class
   `PaperLib.MeasureTheory.MemPlanarLLogL` with `L¹` embedding, vector-space closure, and
   bounded-function inclusion criteria.

## Main declarations

* `PaperLib.MeasureTheory.axisRect`, `PaperLib.MeasureTheory.allAxisRects`,
  `PaperLib.MeasureTheory.sideAxisRects`, `PaperLib.MeasureTheory.IsRectDiffBasis`.
* `PaperLib.MeasureTheory.volume_axisRect`, `PaperLib.MeasureTheory.volume_real_axisRect`,
  `PaperLib.MeasureTheory.diam_axisRect`, `PaperLib.MeasureTheory.diam_axisRect_le`,
  `PaperLib.MeasureTheory.max_le_diam_axisRect`,
  `PaperLib.MeasureTheory.isRectDiffBasis_allAxisRects`,
  `PaperLib.MeasureTheory.not_isRectDiffBasis_empty`,
  `PaperLib.MeasureTheory.isRectDiffBasis_sideAxisRects_iff`,
  `PaperLib.MeasureTheory.isRectDiffBasis_sideAxisRects_iff_closure`,
  `PaperLib.MeasureTheory.isRectDiffBasis_sideAxisRects_iff_sInf`.
* `PaperLib.MeasureTheory.rectShrinkFilter`, `PaperLib.MeasureTheory.hasBasis_rectShrinkFilter`,
  `PaperLib.MeasureTheory.IsRectDiffBasis.rectShrinkFilter_neBot`,
  `PaperLib.MeasureTheory.rectAvg`, `PaperLib.MeasureTheory.rectOscillation`,
  `PaperLib.MeasureTheory.rectOscillation_eq_zero_iff_tendsto`,
  `PaperLib.MeasureTheory.rectOscillation_eq_top_iff`,
  `PaperLib.MeasureTheory.rectOscillation_add_le`,
  `PaperLib.MeasureTheory.rectOscillation_eq_zero_of_continuousWithinAt`,
  `PaperLib.MeasureTheory.rectOscillation_eq_zero_of_continuousAt`,
  `PaperLib.MeasureTheory.rectOscillation_eq_zero_of_continuous`,
  `PaperLib.MeasureTheory.rectDiffClass`, `PaperLib.MeasureTheory.rectDiffClass_antitone`,
  `PaperLib.MeasureTheory.mem_rectDiffClass_of_continuous`.
* `PaperLib.MeasureTheory.MemPlanarOrlicz`, `PaperLib.MeasureTheory.zygmundProfile`,
  `PaperLib.MeasureTheory.convexOn_zygmundProfile`,
  `PaperLib.MeasureTheory.zygmundProfile_two_mul_le`,
  `PaperLib.MeasureTheory.MemPlanarLLogL`, `PaperLib.MeasureTheory.MemPlanarLLogL.integrable`,
  `PaperLib.MeasureTheory.memPlanarLLogL_of_integrable_of_bdd`,
  `PaperLib.MeasureTheory.memPlanarLLogL_of_support_subset_Icc_of_bdd`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Section 1: Half-Open Axis-Parallel Rectangles and Differentiation Bases -/

section AxisRectangles

/-- The half-open axis-parallel planar rectangle `[a, b) × [c, d)` in `ℝ × ℝ`. -/
def axisRect (a b c d : ℝ) : Set (ℝ × ℝ) :=
  Set.Ico a b ×ˢ Set.Ico c d

/-- Definitional unfolding of `PaperLib.MeasureTheory.axisRect`. -/
theorem axisRect_def (a b c d : ℝ) :
    axisRect a b c d = Set.Ico a b ×ˢ Set.Ico c d :=
  (rfl)

@[grind =]
theorem mem_axisRect_iff {a b c d : ℝ} {z : ℝ × ℝ} :
    z ∈ axisRect a b c d ↔ (a ≤ z.1 ∧ z.1 < b) ∧ c ≤ z.2 ∧ z.2 < d := by
  simp [axisRect_def]

/-- Every half-open axis-parallel rectangle `[a, b) × [c, d)` is Borel measurable. -/
theorem measurableSet_axisRect (a b c d : ℝ) : MeasurableSet (axisRect a b c d) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- Every half-open axis-parallel rectangle `[a, b) × [c, d)` is metrically bounded. -/
theorem isBounded_axisRect (a b c d : ℝ) : Bornology.IsBounded (axisRect a b c d) :=
  (Metric.isBounded_Ico (a := a) (b := b)).prod (Metric.isBounded_Ico (a := c) (b := d))

/-- `[a, b) × [c, d)` is nonempty if and only if `a < b` and `c < d`. -/
@[simp]
theorem axisRect_nonempty_iff {a b c d : ℝ} :
    (axisRect a b c d).Nonempty ↔ a < b ∧ c < d := by
  rw [axisRect_def, prod_nonempty_iff, nonempty_Ico, nonempty_Ico]

/-- Planar Lebesgue measure of `[a, b) × [c, d)` in `ℝ≥0∞`. -/
theorem volume_axisRect (a b c d : ℝ) :
    volume (axisRect a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [axisRect_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]

/-- Every half-open axis-parallel rectangle has finite planar Lebesgue measure. -/
theorem volume_axisRect_lt_top (a b c d : ℝ) : volume (axisRect a b c d) < ⊤ := by
  rw [volume_axisRect]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Real-valued planar Lebesgue measure of `[a, b) × [c, d)` when `a ≤ b` and `c ≤ d`. -/
theorem volume_real_axisRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (axisRect a b c d) = (b - a) * (d - c) := by
  rw [measureReal_def, volume_axisRect, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab), ENNReal.toReal_ofReal (sub_nonneg.2 hcd)]

/-- Strictly positive real planar Lebesgue measure of a nondegenerate rectangle
`[a, b) × [c, d)`. -/
theorem volume_real_axisRect_pos {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    0 < volume.real (axisRect a b c d) := by
  rw [volume_real_axisRect hab.le hcd.le]
  exact mul_pos (sub_pos.2 hab) (sub_pos.2 hcd)

/-- Extended metric diameter upper bound on `[a, b) × [c, d)`. -/
theorem ediam_axisRect_le (a b c d : ℝ) :
    Metric.ediam (axisRect a b c d) ≤ ENNReal.ofReal (max (b - a) (d - c)) := by
  refine Metric.ediam_le fun z hz w hw ↦ ?_
  rw [axisRect_def] at hz hw
  rw [Prod.edist_eq]
  refine max_le ?_ ?_
  · exact (Metric.edist_le_ediam_of_mem hz.1 hw.1).trans
      (by rw [Real.ediam_Ico]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact (Metric.edist_le_ediam_of_mem hz.2 hw.2).trans
      (by rw [Real.ediam_Ico]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- Exact extended metric diameter of a nondegenerate rectangle `[a, b) × [c, d)` in `ℝ × ℝ`. -/
theorem ediam_axisRect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Metric.ediam (axisRect a b c d) = ENNReal.ofReal (max (b - a) (d - c)) := by
  refine le_antisymm (ediam_axisRect_le a b c d) ?_
  rw [ENNReal.ofReal_max]
  refine max_le ?_ ?_
  · rw [← Real.ediam_Ico]
    refine Metric.ediam_le fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have hc : c ∈ Set.Ico c d := left_mem_Ico.2 hcd
    have h1 : (x₁, c) ∈ axisRect a b c d := ⟨hx₁, hc⟩
    have h2 : (x₂, c) ∈ axisRect a b c d := ⟨hx₂, hc⟩
    exact (le_max_left (edist x₁ x₂) (edist c c)).trans
      (Prod.edist_eq (x₁, c) (x₂, c) ▸ Metric.edist_le_ediam_of_mem h1 h2)
  · rw [← Real.ediam_Ico]
    refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have ha : a ∈ Set.Ico a b := left_mem_Ico.2 hab
    have h1 : (a, y₁) ∈ axisRect a b c d := ⟨ha, hy₁⟩
    have h2 : (a, y₂) ∈ axisRect a b c d := ⟨ha, hy₂⟩
    exact (le_max_right (edist a a) (edist y₁ y₂)).trans
      (Prod.edist_eq (a, y₁) (a, y₂) ▸ Metric.edist_le_ediam_of_mem h1 h2)

/-- Exact metric diameter of a nondegenerate rectangle `[a, b) × [c, d)` in the product sup-metric
on `ℝ × ℝ`. -/
theorem diam_axisRect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Metric.diam (axisRect a b c d) = max (b - a) (d - c) := by
  have h0 : 0 ≤ max (b - a) (d - c) := le_trans (sub_pos.2 hab).le (le_max_left _ _)
  rw [Metric.diam, ediam_axisRect hab hcd, ENNReal.toReal_ofReal h0]

/-- Sup-side-length lower bound on the diameter of a nondegenerate rectangle `[a, b) × [c, d)`. -/
theorem max_le_diam_axisRect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    max (b - a) (d - c) ≤ Metric.diam (axisRect a b c d) :=
  (diam_axisRect hab hcd).ge

/-- Sup-side-length upper bound on the diameter of `[a, b) × [c, d)` when `a ≤ b` or `c ≤ d`. -/
theorem diam_axisRect_le_max {a b c d : ℝ} (h : a ≤ b ∨ c ≤ d) :
    Metric.diam (axisRect a b c d) ≤ max (b - a) (d - c) := by
  have h0 : 0 ≤ max (b - a) (d - c) := by
    rcases h with hab | hcd
    · exact le_trans (sub_nonneg.2 hab) (le_max_left _ _)
    · exact le_trans (sub_nonneg.2 hcd) (le_max_right _ _)
  rw [Metric.diam]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ediam_axisRect_le a b c d)).trans_eq
    (ENNReal.toReal_ofReal h0)

/-- Sum-of-sides upper bound on the diameter of `[a, b) × [c, d)` when `a ≤ b` and `c ≤ d`. -/
theorem diam_axisRect_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Metric.diam (axisRect a b c d) ≤ (b - a) + (d - c) := by
  refine (diam_axisRect_le_max (.inl hab)).trans ?_
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hdc : 0 ≤ d - c := sub_nonneg.2 hcd
  exact max_le (by linarith) (by linarith)

/-- The family `ℛ` of all nondegenerate half-open axis-parallel planar rectangles
`[a, b) × [c, d)` with `a < b` and `c < d`. -/
def allAxisRects : Set (Set (ℝ × ℝ)) :=
  {R | ∃ a b c d : ℝ, a < b ∧ c < d ∧ R = axisRect a b c d}

/-- Definitional unfolding of `PaperLib.MeasureTheory.allAxisRects`. -/
theorem allAxisRects_def :
    allAxisRects = {R | ∃ a b c d : ℝ, a < b ∧ c < d ∧ R = axisRect a b c d} :=
  (rfl)

@[grind =]
theorem mem_allAxisRects_iff {R : Set (ℝ × ℝ)} :
    R ∈ allAxisRects ↔ ∃ a b c d : ℝ, a < b ∧ c < d ∧ R = axisRect a b c d :=
  (Iff.rfl)

/-- Every nondegenerate `[a, b) × [c, d)` belongs to `allAxisRects`. -/
theorem axisRect_mem_allAxisRects {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    axisRect a b c d ∈ allAxisRects :=
  ⟨a, b, c, d, hab, hcd, rfl⟩

/-- Every rectangle in `allAxisRects` is Borel measurable. -/
theorem measurableSet_of_mem_allAxisRects {R : Set (ℝ × ℝ)} (hR : R ∈ allAxisRects) :
    MeasurableSet R := by
  rcases hR with ⟨a, b, c, d, -, -, rfl⟩
  exact measurableSet_axisRect a b c d

/-- Every rectangle in `allAxisRects` is metrically bounded. -/
theorem isBounded_of_mem_allAxisRects {R : Set (ℝ × ℝ)} (hR : R ∈ allAxisRects) :
    Bornology.IsBounded R := by
  rcases hR with ⟨a, b, c, d, -, -, rfl⟩
  exact isBounded_axisRect a b c d

/-- Every rectangle in `allAxisRects` is nonempty. -/
theorem nonempty_of_mem_allAxisRects {R : Set (ℝ × ℝ)} (hR : R ∈ allAxisRects) :
    R.Nonempty := by
  rcases hR with ⟨a, b, c, d, hab, hcd, rfl⟩
  exact axisRect_nonempty_iff.2 ⟨hab, hcd⟩

/-- Every rectangle in `allAxisRects` has finite planar Lebesgue measure. -/
theorem volume_lt_top_of_mem_allAxisRects {R : Set (ℝ × ℝ)} (hR : R ∈ allAxisRects) :
    volume R < ⊤ := by
  rcases hR with ⟨a, b, c, d, -, -, rfl⟩
  exact volume_axisRect_lt_top a b c d

/-- Every rectangle in `allAxisRects` has strictly positive real planar Lebesgue measure. -/
theorem volume_real_pos_of_mem_allAxisRects {R : Set (ℝ × ℝ)} (hR : R ∈ allAxisRects) :
    0 < volume.real R := by
  rcases hR with ⟨a, b, c, d, hab, hcd, rfl⟩
  exact volume_real_axisRect_pos hab hcd

/-- Every rectangle in `allAxisRects` has strictly positive planar Lebesgue measure. -/
theorem volume_pos_of_mem_allAxisRects {R : Set (ℝ × ℝ)} (hR : R ∈ allAxisRects) :
    0 < volume R := by
  have hpos := volume_real_pos_of_mem_allAxisRects hR
  rw [measureReal_def, ENNReal.toReal_pos_iff] at hpos
  exact hpos.1

/-- Every rectangle in `allAxisRects` has strictly positive metric diameter. -/
theorem diam_pos_of_mem_allAxisRects {R : Set (ℝ × ℝ)} (hR : R ∈ allAxisRects) :
    0 < Metric.diam R := by
  rcases hR with ⟨a, b, c, d, hab, hcd, rfl⟩
  rw [diam_axisRect hab hcd]
  exact lt_of_lt_of_le (sub_pos.2 hab) (le_max_left _ _)

/-- Every locally integrable planar function is integrable on each rectangle in `allAxisRects`. -/
theorem LocallyIntegrable.integrableOn_of_mem_allAxisRects {f : ℝ × ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {R : Set (ℝ × ℝ)} (hR : R ∈ allAxisRects) :
    IntegrableOn f R volume := by
  rcases hR with ⟨a, b, c, d, -, -, rfl⟩
  exact (hf.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

/-- The family `ℛ_C` of all nondegenerate half-open axis-parallel planar rectangles
`[a, b) × [c, d)` whose horizontal and vertical side lengths `b - a` and `d - c` belong to `C`. -/
def sideAxisRects (C : Set ℝ) : Set (Set (ℝ × ℝ)) :=
  {R | ∃ a b c d : ℝ, a < b ∧ c < d ∧ b - a ∈ C ∧ d - c ∈ C ∧ R = axisRect a b c d}

/-- Definitional unfolding of `PaperLib.MeasureTheory.sideAxisRects`. -/
theorem sideAxisRects_def (C : Set ℝ) :
    sideAxisRects C =
      {R | ∃ a b c d : ℝ, a < b ∧ c < d ∧ b - a ∈ C ∧ d - c ∈ C ∧ R = axisRect a b c d} :=
  (rfl)

@[grind =]
theorem mem_sideAxisRects_iff {C : Set ℝ} {R : Set (ℝ × ℝ)} :
    R ∈ sideAxisRects C ↔
      ∃ a b c d : ℝ, a < b ∧ c < d ∧ b - a ∈ C ∧ d - c ∈ C ∧ R = axisRect a b c d :=
  (Iff.rfl)

/-- Constructor for membership of `[a, b) × [c, d)` in `sideAxisRects C`. -/
theorem axisRect_mem_sideAxisRects {C : Set ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hba : b - a ∈ C) (hdc : d - c ∈ C) :
    axisRect a b c d ∈ sideAxisRects C :=
  ⟨a, b, c, d, hab, hcd, hba, hdc, rfl⟩

/-- Every side-restricted rectangle family `sideAxisRects C` is contained in `allAxisRects`. -/
theorem sideAxisRects_subset_allAxisRects (C : Set ℝ) :
    sideAxisRects C ⊆ allAxisRects := by
  rintro R ⟨a, b, c, d, hab, hcd, -, -, rfl⟩
  exact ⟨a, b, c, d, hab, hcd, rfl⟩

/-- `sideAxisRects` is monotone with respect to inclusion of side-length sets. -/
theorem sideAxisRects_mono {C₁ C₂ : Set ℝ} (h : C₁ ⊆ C₂) :
    sideAxisRects C₁ ⊆ sideAxisRects C₂ := by
  rintro R ⟨a, b, c, d, hab, hcd, hba, hdc, rfl⟩
  exact ⟨a, b, c, d, hab, hcd, h hba, h hdc, rfl⟩

@[simp]
theorem sideAxisRects_empty : sideAxisRects ∅ = ∅ := by
  ext R
  simp [mem_sideAxisRects_iff]

/-- A collection `M` of nondegenerate half-open axis-parallel planar rectangles is a *basis of
differentiation* if `M ⊆ allAxisRects` and every point `z ∈ ℝ × ℝ` belongs to a sequence of
rectangles in `M` whose diameters tend to `0`. -/
def IsRectDiffBasis (M : Set (Set (ℝ × ℝ))) : Prop :=
  M ⊆ allAxisRects ∧
    ∀ z : ℝ × ℝ, ∃ R : ℕ → Set (ℝ × ℝ),
      (∀ k, R k ∈ M ∧ z ∈ R k) ∧
        Filter.Tendsto (fun k ↦ Metric.diam (R k)) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsRectDiffBasis`. -/
theorem isRectDiffBasis_def (M : Set (Set (ℝ × ℝ))) :
    IsRectDiffBasis M =
      (M ⊆ allAxisRects ∧
        ∀ z : ℝ × ℝ, ∃ R : ℕ → Set (ℝ × ℝ),
          (∀ k, R k ∈ M ∧ z ∈ R k) ∧
            Filter.Tendsto (fun k ↦ Metric.diam (R k)) Filter.atTop (𝓝 0)) :=
  (rfl)

@[grind =]
theorem isRectDiffBasis_iff {M : Set (Set (ℝ × ℝ))} :
    IsRectDiffBasis M ↔
      M ⊆ allAxisRects ∧
        ∀ z : ℝ × ℝ, ∃ R : ℕ → Set (ℝ × ℝ),
          (∀ k, R k ∈ M ∧ z ∈ R k) ∧
            Filter.Tendsto (fun k ↦ Metric.diam (R k)) Filter.atTop (𝓝 0) :=
  (Iff.rfl)

/-- Every differentiation basis is a subfamily of `allAxisRects`. -/
theorem IsRectDiffBasis.subset_allAxisRects {M : Set (Set (ℝ × ℝ))}
    (hM : IsRectDiffBasis M) : M ⊆ allAxisRects :=
  hM.1

/-- The full family `allAxisRects` of nondegenerate axis-parallel rectangles is a basis of
differentiation. -/
theorem isRectDiffBasis_allAxisRects : IsRectDiffBasis allAxisRects := by
  refine ⟨Subset.rfl, fun z ↦ ?_⟩
  refine ⟨fun k ↦ axisRect z.1 (z.1 + 1 / ((k : ℝ) + 1)) z.2 (z.2 + 1 / ((k : ℝ) + 1)),
    fun k ↦ ?_, ?_⟩
  · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨axisRect_mem_allAxisRects (lt_add_of_pos_right z.1 hk) (lt_add_of_pos_right z.2 hk),
      ⟨⟨le_rfl, lt_add_of_pos_right z.1 hk⟩, le_rfl, lt_add_of_pos_right z.2 hk⟩⟩
  · have hdiam : (fun k : ℕ ↦ Metric.diam
        (axisRect z.1 (z.1 + 1 / ((k : ℝ) + 1)) z.2 (z.2 + 1 / ((k : ℝ) + 1)))) =
        fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
      ext k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [diam_axisRect (lt_add_of_pos_right z.1 hk) (lt_add_of_pos_right z.2 hk)]
      simp
    rw [hdiam]
    exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The empty family of rectangles is not a basis of differentiation. -/
theorem not_isRectDiffBasis_empty : ¬ IsRectDiffBasis ∅ := by
  rintro ⟨-, h⟩
  obtain ⟨R, hR, -⟩ := h (0, 0)
  exact (hR 0).1

/-- For `C ⊆ (0, ∞)`, `sideAxisRects C` is a basis of differentiation if and only if `C` contains a
sequence converging to `0`. -/
theorem isRectDiffBasis_sideAxisRects_iff {C : Set ℝ} (hC : C ⊆ Set.Ioi 0) :
    IsRectDiffBasis (sideAxisRects C) ↔
      ∃ u : ℕ → ℝ, (∀ k, u k ∈ C) ∧ Filter.Tendsto u Filter.atTop (𝓝 0) := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨R, hR, hdiam⟩ := h (0, 0)
    have hex : ∀ k, ∃ u ∈ C, 0 ≤ u ∧ u ≤ Metric.diam (R k) := fun k ↦ by
      rcases (hR k).1 with ⟨a, b, c, d, hab, hcd, hba, -, hRk⟩
      refine ⟨b - a, hba, (sub_pos.2 hab).le, ?_⟩
      rw [hRk, diam_axisRect hab hcd]
      exact le_max_left _ _
    choose u huC hu0 hudiam using hex
    exact ⟨u, huC, squeeze_zero hu0 hudiam hdiam⟩
  · rintro ⟨u, huC, hu0⟩
    refine ⟨sideAxisRects_subset_allAxisRects C, fun z ↦ ?_⟩
    refine ⟨fun k ↦ axisRect z.1 (z.1 + u k) z.2 (z.2 + u k), fun k ↦ ?_, ?_⟩
    · have huk : 0 < u k := hC (huC k)
      have hba : z.1 + u k - z.1 ∈ C := by simpa using huC k
      have hdc : z.2 + u k - z.2 ∈ C := by simpa using huC k
      refine ⟨axisRect_mem_sideAxisRects (lt_add_of_pos_right z.1 huk)
        (lt_add_of_pos_right z.2 huk) hba hdc, ?_⟩
      exact ⟨⟨le_rfl, lt_add_of_pos_right z.1 huk⟩, le_rfl, lt_add_of_pos_right z.2 huk⟩
    · have hdiam : (fun k ↦ Metric.diam (axisRect z.1 (z.1 + u k) z.2 (z.2 + u k))) = u := by
        ext k
        have huk : 0 < u k := hC (huC k)
        rw [diam_axisRect (lt_add_of_pos_right z.1 huk) (lt_add_of_pos_right z.2 huk)]
        simp
      rwa [hdiam]

/-- For `C ⊆ (0, ∞)`, `sideAxisRects C` is a basis of differentiation if and only if
`0 ∈ closure C`. -/
theorem isRectDiffBasis_sideAxisRects_iff_closure {C : Set ℝ} (hC : C ⊆ Set.Ioi 0) :
    IsRectDiffBasis (sideAxisRects C) ↔ (0 : ℝ) ∈ closure C := by
  rw [isRectDiffBasis_sideAxisRects_iff hC, mem_closure_iff_seq_limit]

/-- For `C ⊆ (0, 1]`, `sideAxisRects C` is a basis of differentiation if and only if `C` is
nonempty and `sInf C = 0`. -/
theorem isRectDiffBasis_sideAxisRects_iff_sInf {C : Set ℝ} (hC : C ⊆ Set.Ioc 0 1) :
    IsRectDiffBasis (sideAxisRects C) ↔ C.Nonempty ∧ sInf C = 0 := by
  have hC0 : C ⊆ Set.Ioi 0 := hC.trans Set.Ioc_subset_Ioi_self
  have hbdd : BddBelow C := ⟨0, fun x hx ↦ (hC0 hx).le⟩
  rw [isRectDiffBasis_sideAxisRects_iff_closure hC0]
  constructor
  · intro h0
    have hne : C.Nonempty := by
      rcases C.eq_empty_or_nonempty with rfl | hne
      · simp at h0
      · exact hne
    refine ⟨hne, le_antisymm ?_ (le_csInf hne fun x hx ↦ (hC0 hx).le)⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨y, hyC, hydist⟩ := Metric.mem_closure_iff.1 h0 ε hε
    have hy0 : 0 < y := hC0 hyC
    have hylt : y < ε := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hy0] at hydist
      exact hydist
    exact (csInf_le hbdd hyC).trans_lt hylt
  · rintro ⟨hne, hsInf⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlt : sInf C < ε := hsInf.symm ▸ hε
    obtain ⟨y, hyC, hylt⟩ := (csInf_lt_iff hbdd hne).1 hlt
    have hy0 : 0 < y := hC0 hyC
    refine ⟨y, hyC, ?_⟩
    rwa [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hy0]

end AxisRectangles

/-! ### Section 2: Shrinking Filter, Averages, Oscillation, and Differentiability Class -/

section Oscillation

/-- The shrinking rectangle filter at `z ∈ ℝ × ℝ` generated by rectangles `R ∈ M` containing `z`
with `Metric.diam R < r` as `r → 0⁺`. -/
def rectShrinkFilter (M : Set (Set (ℝ × ℝ))) (z : ℝ × ℝ) : Filter (Set (ℝ × ℝ)) :=
  ⨅ r > (0 : ℝ), Filter.principal {R ∈ M | z ∈ R ∧ Metric.diam R < r}

/-- Definitional unfolding of `PaperLib.MeasureTheory.rectShrinkFilter`. -/
theorem rectShrinkFilter_def (M : Set (Set (ℝ × ℝ))) (z : ℝ × ℝ) :
    rectShrinkFilter M z =
      ⨅ r > (0 : ℝ), Filter.principal {R ∈ M | z ∈ R ∧ Metric.diam R < r} :=
  (rfl)

/-- Explicit filter basis of `rectShrinkFilter M z` indexed by radii `r > 0`. -/
theorem hasBasis_rectShrinkFilter (M : Set (Set (ℝ × ℝ))) (z : ℝ × ℝ) :
    (rectShrinkFilter M z).HasBasis (0 < ·)
      (fun r ↦ {R ∈ M | z ∈ R ∧ Metric.diam R < r}) := by
  refine Filter.hasBasis_biInf_principal' ?_ ⟨1, zero_lt_one⟩
  rintro r₁ hr₁ r₂ hr₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_⟩
  · exact fun R hR ↦ ⟨hR.1, hR.2.1, hR.2.2.trans_le (min_le_left _ _)⟩
  · exact fun R hR ↦ ⟨hR.1, hR.2.1, hR.2.2.trans_le (min_le_right _ _)⟩

/-- Characterization of eventual properties along `rectShrinkFilter M z`. -/
theorem eventually_rectShrinkFilter_iff {M : Set (Set (ℝ × ℝ))} {z : ℝ × ℝ}
    {P : Set (ℝ × ℝ) → Prop} :
    (∀ᶠ R in rectShrinkFilter M z, P R) ↔
      ∃ r > 0, ∀ R ∈ M, z ∈ R → Metric.diam R < r → P R := by
  rw [(hasBasis_rectShrinkFilter M z).eventually_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, fun R hRM hzR hdiam ↦ h ⟨hRM, hzR, hdiam⟩⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, fun R hR ↦ h R hR.1 hR.2.1 hR.2.2⟩

/-- Characterization of frequent properties along `rectShrinkFilter M z`. -/
theorem frequently_rectShrinkFilter_iff {M : Set (Set (ℝ × ℝ))} {z : ℝ × ℝ}
    {P : Set (ℝ × ℝ) → Prop} :
    (∃ᶠ R in rectShrinkFilter M z, P R) ↔
      ∀ r > 0, ∃ R ∈ M, z ∈ R ∧ Metric.diam R < r ∧ P R := by
  rw [(hasBasis_rectShrinkFilter M z).frequently_iff]
  constructor
  · intro h r hr
    obtain ⟨R, ⟨hRM, hzR, hdiam⟩, hP⟩ := h r hr
    exact ⟨R, hRM, hzR, hdiam, hP⟩
  · intro h r hr
    obtain ⟨R, hRM, hzR, hdiam, hP⟩ := h r hr
    exact ⟨R, ⟨hRM, hzR, hdiam⟩, hP⟩

/-- Monotonicity of `rectShrinkFilter M z` in the rectangle family `M`. -/
theorem rectShrinkFilter_mono {M₁ M₂ : Set (Set (ℝ × ℝ))} (h : M₁ ⊆ M₂) (z : ℝ × ℝ) :
    rectShrinkFilter M₁ z ≤ rectShrinkFilter M₂ z := by
  refine iInf₂_mono fun r _ ↦ Filter.principal_mono.2 ?_
  exact fun R hR ↦ ⟨h hR.1, hR.2⟩

/-- For any differentiation basis `M` and every point `z ∈ ℝ × ℝ`, `rectShrinkFilter M z` is
nontrivial (`NeBot`). -/
theorem IsRectDiffBasis.rectShrinkFilter_neBot {M : Set (Set (ℝ × ℝ))}
    (hM : IsRectDiffBasis M) (z : ℝ × ℝ) : (rectShrinkFilter M z).NeBot := by
  rw [(hasBasis_rectShrinkFilter M z).neBot_iff]
  intro r hr
  obtain ⟨R, hR, hdiam⟩ := hM.2 z
  have hev : ∀ᶠ k in Filter.atTop, Metric.diam (R k) < r :=
    hdiam.eventually (Iio_mem_nhds hr)
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨R k, (hR k).1, (hR k).2, hk⟩

/-- Characterization of `IsRectDiffBasis M` in terms of `rectShrinkFilter M z`. -/
theorem isRectDiffBasis_iff_rectShrinkFilter_neBot {M : Set (Set (ℝ × ℝ))} :
    IsRectDiffBasis M ↔ M ⊆ allAxisRects ∧ ∀ z, (rectShrinkFilter M z).NeBot := by
  refine ⟨fun hM ↦ ⟨hM.1, hM.rectShrinkFilter_neBot⟩, fun ⟨hsub, hne⟩ ↦ ⟨hsub, fun z ↦ ?_⟩⟩
  have hex : ∀ k : ℕ, ∃ R ∈ M, z ∈ R ∧ Metric.diam R < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨R, hRM, hzR, hdiam⟩ := ((hasBasis_rectShrinkFilter M z).neBot_iff.1 (hne z)) hk
    exact ⟨R, hRM, hzR, hdiam⟩
  choose R hRM hzR hdiam using hex
  refine ⟨R, fun k ↦ ⟨hRM k, hzR k⟩, ?_⟩
  exact squeeze_zero (fun k ↦ Metric.diam_nonneg) (fun k ↦ (hdiam k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- The Lebesgue integral average `(volume.real R)⁻¹ * ∫ w in R, f w` of a planar function `f`
over a set `R ⊆ ℝ × ℝ`. -/
noncomputable def rectAvg (f : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) : ℝ :=
  (volume.real R)⁻¹ * ∫ w in R, f w

/-- Definitional unfolding of `PaperLib.MeasureTheory.rectAvg`. -/
theorem rectAvg_def (f : ℝ × ℝ → ℝ) :
    rectAvg f = fun R ↦ (volume.real R)⁻¹ * ∫ w in R, f w :=
  (rfl)

@[simp, grind =]
theorem rectAvg_apply (f : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) :
    rectAvg f R = (volume.real R)⁻¹ * ∫ w in R, f w :=
  (rfl)

/-- Linearity of `rectAvg` under negation. -/
theorem rectAvg_neg (f : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) :
    rectAvg (-f) R = -rectAvg f R := by
  simp [Pi.neg_def, integral_neg, mul_neg]

/-- Additivity of `rectAvg` for functions integrable on `R`. -/
theorem rectAvg_add {f g : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hf : IntegrableOn f R volume) (hg : IntegrableOn g R volume) :
    rectAvg (f + g) R = rectAvg f R + rectAvg g R := by
  simp [Pi.add_def, integral_add hf hg, mul_add]

/-- Subtractivity of `rectAvg` for functions integrable on `R`. -/
theorem rectAvg_sub {f g : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hf : IntegrableOn f R volume) (hg : IntegrableOn g R volume) :
    rectAvg (f - g) R = rectAvg f R - rectAvg g R := by
  simp [Pi.sub_def, integral_sub hf hg, mul_sub]

/-- Scalar homogeneity of `rectAvg`. -/
theorem rectAvg_smul (c : ℝ) (f : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) :
    rectAvg (c • f) R = c * rectAvg f R := by
  simp only [rectAvg_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

/-- Average of a constant function `c` over a set `R` with `0 < volume.real R`. -/
theorem rectAvg_const (c : ℝ) {R : Set (ℝ × ℝ)} (hR : 0 < volume.real R) :
    rectAvg (fun _ ↦ c) R = c := by
  rw [rectAvg_apply, setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]

/-- Subadditivity of `Filter.limsup` in `ℝ≥0∞` along an arbitrary filter (without requiring
`CountableInterFilter`). -/
private lemma ennreal_limsup_add_le {ι : Type*} (F : Filter ι) (u v : ι → ℝ≥0∞) :
    F.limsup (fun i ↦ u i + v i) ≤ F.limsup u + F.limsup v := by
  by_cases htop : F.limsup u = ⊤ ∨ F.limsup v = ⊤
  · rcases htop with hu | hv
    · simp [hu]
    · simp [hv]
  push Not at htop
  rcases htop with ⟨hu_ne, hv_ne⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofNat_ne_top
  have hu_lt : F.limsup u < F.limsup u + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hu_ne hε2.ne'
  have hv_lt : F.limsup v < F.limsup v + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hv_ne hε2.ne'
  have hev_u : ∀ᶠ i in F, u i < F.limsup u + (ε : ℝ≥0∞) / 2 := eventually_lt_of_limsup_lt hu_lt
  have hev_v : ∀ᶠ i in F, v i < F.limsup v + (ε : ℝ≥0∞) / 2 := eventually_lt_of_limsup_lt hv_lt
  refine limsup_le_of_le ⟨0, fun _ _ ↦ _root_.zero_le⟩ ?_
  filter_upwards [hev_u, hev_v] with i hi_u hi_v
  calc
    u i + v i ≤ (F.limsup u + (ε : ℝ≥0∞) / 2) + (F.limsup v + (ε : ℝ≥0∞) / 2) :=
      add_le_add hi_u.le hi_v.le
    _ = F.limsup u + F.limsup v + ε := by
      calc
        (F.limsup u + (ε : ℝ≥0∞) / 2) + (F.limsup v + (ε : ℝ≥0∞) / 2)
            = F.limsup u + F.limsup v + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ac_rfl
        _ = F.limsup u + F.limsup v + ε := by rw [ENNReal.add_halves]

/-- The planar upper oscillation functional `δ_M(z, f)` of `f` at `z` with respect to a rectangle
family `M`, valued in `ℝ≥0∞`. -/
noncomputable def rectOscillation
    (M : Set (Set (ℝ × ℝ))) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun R ↦ ENNReal.ofReal |rectAvg f R - f z|) (rectShrinkFilter M z)

/-- Definitional unfolding of `PaperLib.MeasureTheory.rectOscillation`. -/
theorem rectOscillation_def (M : Set (Set (ℝ × ℝ))) (f : ℝ × ℝ → ℝ) :
    rectOscillation M f =
      fun z ↦ Filter.limsup (fun R ↦ ENNReal.ofReal |rectAvg f R - f z|) (rectShrinkFilter M z) :=
  (rfl)

@[simp, grind =]
theorem rectOscillation_apply (M : Set (Set (ℝ × ℝ))) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    rectOscillation M f z =
      Filter.limsup (fun R ↦ ENNReal.ofReal |rectAvg f R - f z|) (rectShrinkFilter M z) :=
  (rfl)

/-- `rectOscillation M f z = 0` if and only if the integral averages `rectAvg f R` converge to
`f z` along `rectShrinkFilter M z`. -/
theorem rectOscillation_eq_zero_iff_tendsto {M : Set (Set (ℝ × ℝ))} {f : ℝ × ℝ → ℝ}
    {z : ℝ × ℝ} :
    rectOscillation M f z = 0 ↔
      Filter.Tendsto (fun R ↦ rectAvg f R) (rectShrinkFilter M z) (𝓝 (f z)) := by
  rw [rectOscillation_apply, Metric.tendsto_nhds]
  constructor
  · intro h0 ε hε
    have hlt : Filter.limsup (fun R ↦ ENNReal.ofReal |rectAvg f R - f z|) (rectShrinkFilter M z) <
        ENNReal.ofReal ε := by
      rw [h0]
      exact ENNReal.ofReal_pos.2 hε
    filter_upwards [eventually_lt_of_limsup_lt hlt] with R hR
    rw [Real.dist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 hR
  · intro htend
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
    refine limsup_le_of_le ⟨0, fun _ _ ↦ _root_.zero_le⟩ ?_
    filter_upwards [htend (ε : ℝ) hεR] with R hR
    rw [Real.dist_eq] at hR
    calc
      ENNReal.ofReal |rectAvg f R - f z| ≤ ENNReal.ofReal (ε : ℝ) :=
        ENNReal.ofReal_le_ofReal hR.le
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- `rectOscillation M f z = ⊤` if and only if `|rectAvg f R - f z|` exceeds every real bound `K`
frequently along `rectShrinkFilter M z`. -/
theorem rectOscillation_eq_top_iff {M : Set (Set (ℝ × ℝ))} {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} :
    rectOscillation M f z = ⊤ ↔
      ∀ K : ℝ, ∃ᶠ R in rectShrinkFilter M z, K < |rectAvg f R - f z| := by
  rw [rectOscillation_apply]
  constructor
  · intro htop K
    let B : ℝ := max K 0
    have hlt : ENNReal.ofReal B <
        Filter.limsup (fun R ↦ ENNReal.ofReal |rectAvg f R - f z|) (rectShrinkFilter M z) := by
      rw [htop]
      exact ENNReal.ofReal_lt_top
    refine (frequently_lt_of_lt_limsup ⟨0, fun _ _ ↦ _root_.zero_le⟩ hlt).mono fun R hR ↦ ?_
    have hB : B < |rectAvg f R - f z| :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right K 0)).1 hR
    exact (le_max_left K 0).trans_lt hB
  · intro hfreq
    rw [eq_top_iff]
    refine le_sInf fun a ha ↦ ?_
    by_contra! ha_lt
    have hfreq_a := hfreq a.toReal
    have hev_a : ∀ᶠ R in rectShrinkFilter M z, |rectAvg f R - f z| ≤ a.toReal := by
      filter_upwards [ha] with R hR
      exact (ENNReal.ofReal_le_iff_le_toReal ha_lt.ne).1 hR
    exact hfreq_a (hev_a.mono fun R hR ↦ not_lt_of_ge hR)

/-- Monotonicity of `rectOscillation M f z` in the rectangle family `M`. -/
theorem rectOscillation_mono {M₁ M₂ : Set (Set (ℝ × ℝ))} (h : M₁ ⊆ M₂)
    (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    rectOscillation M₁ f z ≤ rectOscillation M₂ f z :=
  Filter.limsup_le_limsup_of_le (rectShrinkFilter_mono h z)

/-- Invariance of `rectOscillation` under negation. -/
theorem rectOscillation_neg (M : Set (Set (ℝ × ℝ))) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    rectOscillation M (-f) z = rectOscillation M f z := by
  simp only [rectOscillation_apply]
  congr with R
  rw [rectAvg_neg, Pi.neg_apply, ← neg_add', abs_neg, sub_eq_add_neg]

/-- Positive homogeneity of `rectOscillation` under scalar multiplication. -/
theorem rectOscillation_smul (M : Set (Set (ℝ × ℝ))) (c : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    rectOscillation M (c • f) z = ENNReal.ofReal |c| * rectOscillation M f z := by
  simp only [rectOscillation_apply]
  have hcongr : (fun R ↦ ENNReal.ofReal |rectAvg (c • f) R - (c • f) z|) =
      fun R ↦ ENNReal.ofReal |c| * ENNReal.ofReal |rectAvg f R - f z| := by
    ext R
    rw [rectAvg_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg c)]
  rw [hcongr, ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]

/-- Subadditivity of `rectOscillation` for locally integrable functions when `M ⊆ allAxisRects`. -/
theorem rectOscillation_add_le {M : Set (Set (ℝ × ℝ))} (hM : M ⊆ allAxisRects)
    {f g : ℝ × ℝ → ℝ} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (z : ℝ × ℝ) :
    rectOscillation M (f + g) z ≤ rectOscillation M f z + rectOscillation M g z := by
  simp only [rectOscillation_apply]
  have hev_mem : ∀ᶠ R in rectShrinkFilter M z, R ∈ M :=
    eventually_rectShrinkFilter_iff.2 ⟨1, zero_lt_one, fun R hRM _ _ ↦ hRM⟩
  have hev_le : ∀ᶠ R in rectShrinkFilter M z,
      ENNReal.ofReal |rectAvg (f + g) R - (f + g) z| ≤
        ENNReal.ofReal |rectAvg f R - f z| + ENNReal.ofReal |rectAvg g R - g z| := by
    filter_upwards [hev_mem] with R hRM
    have hR : R ∈ allAxisRects := hM hRM
    rw [rectAvg_add (LocallyIntegrable.integrableOn_of_mem_allAxisRects hf hR)
      (LocallyIntegrable.integrableOn_of_mem_allAxisRects hg hR), Pi.add_apply]
    have htri : |(rectAvg f R + rectAvg g R) - (f z + g z)| ≤
        |rectAvg f R - f z| + |rectAvg g R - g z| := by
      have heq : (rectAvg f R + rectAvg g R) - (f z + g z) =
          (rectAvg f R - f z) + (rectAvg g R - g z) := by ring
      rw [heq]
      exact abs_add_le _ _
    exact (ENNReal.ofReal_le_ofReal htri).trans
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).le
  exact (Filter.limsup_le_limsup hev_le).trans (ennreal_limsup_add_le _ _ _)

/-- Subadditivity of `rectOscillation` for differences of locally integrable functions when
`M ⊆ allAxisRects`. -/
theorem rectOscillation_sub_le {M : Set (Set (ℝ × ℝ))} (hM : M ⊆ allAxisRects)
    {f g : ℝ × ℝ → ℝ} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (z : ℝ × ℝ) :
    rectOscillation M (f - g) z ≤ rectOscillation M f z + rectOscillation M g z := by
  rw [sub_eq_add_neg, ← rectOscillation_neg M g z]
  exact rectOscillation_add_le hM hf hg.neg z

/-- If `M ⊆ allAxisRects`, `f` is strongly measurable on `s`, shrinking rectangles in `M` at `z`
eventually lie in `s`, and `f` is continuous within `s` at `z`, then `rectOscillation M f z = 0`. -/
theorem rectOscillation_eq_zero_of_continuousWithinAt {M : Set (Set (ℝ × ℝ))}
    (hM : M ⊆ allAxisRects) {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict s)) {z : ℝ × ℝ}
    (hs : ∀ᶠ R in rectShrinkFilter M z, R ⊆ s) (hf : ContinuousWithinAt f s z) :
    rectOscillation M f z = 0 := by
  rw [rectOscillation_eq_zero_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 hf (ε / 2) (half_pos hε)
  have hev_shrink : ∀ᶠ R in rectShrinkFilter M z, R ∈ M ∧ z ∈ R ∧ Metric.diam R < δ :=
    eventually_rectShrinkFilter_iff.2 ⟨δ, hδ, fun R hRM hzR hdiam ↦ ⟨hRM, hzR, hdiam⟩⟩
  filter_upwards [hev_shrink, hs] with R ⟨hRM, hzR, hdiam⟩ hRs
  have hR : R ∈ allAxisRects := hM hRM
  have hmeasR : MeasurableSet R := measurableSet_of_mem_allAxisRects hR
  have hfinR : volume R < ⊤ := volume_lt_top_of_mem_allAxisRects hR
  have hposR : 0 < volume.real R := volume_real_pos_of_mem_allAxisRects hR
  have hbddR : Bornology.IsBounded R := isBounded_of_mem_allAxisRects hR
  have hpt : ∀ w ∈ R, |f w - f z| ≤ ε / 2 := fun w hwR ↦ by
    have hdist : dist w z < δ := (Metric.dist_le_diam_of_mem hbddR hwR hzR).trans_lt hdiam
    exact (Real.dist_eq (f w) (f z) ▸ hcont (hRs hwR) hdist).le
  have hint_diff : IntegrableOn (fun w ↦ f w - f z) R volume := by
    refine Integrable.mono' (integrableOn_const (C := ε / 2) hfinR.ne) ?_ ?_
    · exact (hf_meas.mono_set hRs).sub aestronglyMeasurable_const
    · refine (ae_restrict_mem hmeasR).mono fun w hwR ↦ ?_
      rw [Real.norm_eq_abs]
      exact hpt w hwR
  have hint_const : IntegrableOn (fun _ : ℝ × ℝ ↦ f z) R volume := integrableOn_const hfinR.ne
  have hint_f : IntegrableOn f R volume := by
    have heq : f = (fun w ↦ f w - f z) + fun _ ↦ f z := by ext w; simp
    rw [heq]
    exact hint_diff.add hint_const
  have havg_diff : rectAvg f R - f z = (volume.real R)⁻¹ * ∫ w in R, (f w - f z) := by
    calc
      rectAvg f R - f z = rectAvg f R - rectAvg (fun _ ↦ f z) R := by
        rw [rectAvg_const (f z) hposR]
      _ = rectAvg (fun w ↦ f w - f z) R := (rectAvg_sub hint_f hint_const).symm
      _ = (volume.real R)⁻¹ * ∫ w in R, (f w - f z) := rfl
  rw [Real.dist_eq, havg_diff, abs_mul, abs_of_pos (inv_pos.2 hposR)]
  have hint_bound : |∫ w in R, (f w - f z)| ≤ (ε / 2) * volume.real R := by
    have hnorm := norm_setIntegral_le_of_norm_le_const (f := fun w ↦ f w - f z) (C := ε / 2)
      hfinR fun w hwR ↦ by
        rw [Real.norm_eq_abs]
        exact hpt w hwR
    rwa [Real.norm_eq_abs] at hnorm
  calc
    (volume.real R)⁻¹ * |∫ w in R, (f w - f z)|
        ≤ (volume.real R)⁻¹ * ((ε / 2) * volume.real R) :=
      mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.2 hposR.le)
    _ = ε / 2 := by field_simp [hposR.ne']
    _ < ε := half_lt_self hε

/-- If `M ⊆ allAxisRects`, `f` is strongly measurable on `ℝ × ℝ`, and `f` is continuous at `z`,
then `rectOscillation M f z = 0`. -/
theorem rectOscillation_eq_zero_of_continuousAt {M : Set (Set (ℝ × ℝ))}
    (hM : M ⊆ allAxisRects) {f : ℝ × ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {z : ℝ × ℝ} (hf : ContinuousAt f z) :
    rectOscillation M f z = 0 :=
  rectOscillation_eq_zero_of_continuousWithinAt hM
    (by simpa using hf_meas) (.of_forall fun _ ↦ subset_univ _)
    ((continuousWithinAt_univ f z).2 hf)

/-- Every continuous planar function has zero oscillation everywhere with respect to any
subfamily `M ⊆ allAxisRects`. -/
theorem rectOscillation_eq_zero_of_continuous {M : Set (Set (ℝ × ℝ))} (hM : M ⊆ allAxisRects)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (z : ℝ × ℝ) :
    rectOscillation M f z = 0 :=
  rectOscillation_eq_zero_of_continuousAt hM hf.aestronglyMeasurable hf.continuousAt

/-- The planar strong differentiation class `ℱ(M)` of Lebesgue integrable functions `f : ℝ × ℝ → ℝ`
whose oscillation `rectOscillation M f z` vanishes almost everywhere on `ℝ × ℝ`. -/
def rectDiffClass (M : Set (Set (ℝ × ℝ))) : Set (ℝ × ℝ → ℝ) :=
  {f | Integrable f volume ∧ ∀ᵐ z ∂volume, rectOscillation M f z = 0}

/-- Definitional unfolding of `PaperLib.MeasureTheory.rectDiffClass`. -/
theorem rectDiffClass_def (M : Set (Set (ℝ × ℝ))) :
    rectDiffClass M = {f | Integrable f volume ∧ ∀ᵐ z ∂volume, rectOscillation M f z = 0} :=
  (rfl)

@[grind =]
theorem mem_rectDiffClass_iff {M : Set (Set (ℝ × ℝ))} {f : ℝ × ℝ → ℝ} :
    f ∈ rectDiffClass M ↔ Integrable f volume ∧ ∀ᵐ z ∂volume, rectOscillation M f z = 0 :=
  (Iff.rfl)

/-- Larger rectangle families yield smaller strong differentiation classes: `M₁ ⊆ M₂` implies
`rectDiffClass M₂ ⊆ rectDiffClass M₁`. -/
theorem rectDiffClass_antitone : Antitone rectDiffClass := by
  intro M₁ M₂ h f hf
  refine ⟨hf.1, hf.2.mono fun z hz ↦ le_antisymm ?_ _root_.zero_le⟩
  exact (rectOscillation_mono h f z).trans_eq hz

/-- Closure of `rectDiffClass M` under addition when `M ⊆ allAxisRects`. -/
theorem add_mem_rectDiffClass {M : Set (Set (ℝ × ℝ))} (hM : M ⊆ allAxisRects)
    {f g : ℝ × ℝ → ℝ} (hf : f ∈ rectDiffClass M) (hg : g ∈ rectDiffClass M) :
    f + g ∈ rectDiffClass M := by
  refine ⟨hf.1.add hg.1,
    (hf.2.and hg.2).mono fun z ⟨hzf, hzg⟩ ↦ le_antisymm ?_ _root_.zero_le⟩
  calc
    rectOscillation M (f + g) z
        ≤ rectOscillation M f z + rectOscillation M g z :=
      rectOscillation_add_le hM hf.1.locallyIntegrable hg.1.locallyIntegrable z
    _ = 0 := by rw [hzf, hzg, add_zero]

/-- Closure of `rectDiffClass M` under negation. -/
theorem neg_mem_rectDiffClass {M : Set (Set (ℝ × ℝ))} {f : ℝ × ℝ → ℝ}
    (hf : f ∈ rectDiffClass M) : -f ∈ rectDiffClass M :=
  ⟨hf.1.neg, hf.2.mono fun z hz ↦ by rw [rectOscillation_neg, hz]⟩

/-- Closure of `rectDiffClass M` under scalar multiplication. -/
theorem smul_mem_rectDiffClass {M : Set (Set (ℝ × ℝ))} (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : f ∈ rectDiffClass M) : c • f ∈ rectDiffClass M :=
  ⟨hf.1.smul c, hf.2.mono fun z hz ↦ by rw [rectOscillation_smul, hz, mul_zero]⟩

/-- Every integrable continuous planar function belongs to `rectDiffClass M` for any
`M ⊆ allAxisRects`. -/
theorem mem_rectDiffClass_of_continuous {M : Set (Set (ℝ × ℝ))} (hM : M ⊆ allAxisRects)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hint : Integrable f volume) :
    f ∈ rectDiffClass M :=
  ⟨hint, .of_forall (rectOscillation_eq_zero_of_continuous hM hf)⟩

end Oscillation

/-! ### Section 3: Planar Orlicz and Zygmund `L(1 + log⁺ L)(ℝ²)` Classes -/

section PlanarZygmund

/-- Membership of a planar function `f : ℝ × ℝ → ℝ` in the modular Orlicz class `Φ(L)(ℝ²)`:
`f` is strongly measurable a.e. and `z ↦ Φ ‖f z‖` is Lebesgue integrable on `ℝ × ℝ`. -/
def MemPlanarOrlicz (Φ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ Integrable (fun z ↦ Φ ‖f z‖) volume

/-- Definitional unfolding of `PaperLib.MeasureTheory.MemPlanarOrlicz`. -/
theorem memPlanarOrlicz_def (Φ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    MemPlanarOrlicz Φ f =
      (AEStronglyMeasurable f volume ∧ Integrable (fun z ↦ Φ ‖f z‖) volume) :=
  (rfl)

@[simp, grind =]
theorem memPlanarOrlicz_iff {Φ : ℝ → ℝ} {f : ℝ × ℝ → ℝ} :
    MemPlanarOrlicz Φ f ↔ AEStronglyMeasurable f volume ∧ Integrable (fun z ↦ Φ ‖f z‖) volume :=
  (Iff.rfl)

/-- Every function in `MemPlanarOrlicz Φ` is a.e. strongly measurable. -/
theorem MemPlanarOrlicz.aestronglyMeasurable {Φ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemPlanarOrlicz Φ f) : AEStronglyMeasurable f volume :=
  hf.1

/-- Modular integrability projection from `MemPlanarOrlicz Φ f`. -/
theorem MemPlanarOrlicz.integrable_comp_norm {Φ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemPlanarOrlicz Φ f) : Integrable (fun z ↦ Φ ‖f z‖) volume :=
  hf.2

/-- Symmetry of `MemPlanarOrlicz Φ` under negation. -/
theorem MemPlanarOrlicz.neg {Φ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemPlanarOrlicz Φ f) : MemPlanarOrlicz Φ (-f) := by
  refine ⟨hf.1.neg, ?_⟩
  simpa [Pi.neg_apply] using hf.2

/-- The Zygmund profile `Φ(t) = |t| * (1 + log (max 1 |t|))`, equal to `t * (1 + log⁺ t)` for
`t ≥ 0`. -/
noncomputable def zygmundProfile (t : ℝ) : ℝ :=
  |t| * (1 + Real.log (max 1 |t|))

/-- Definitional unfolding of `PaperLib.MeasureTheory.zygmundProfile`. -/
theorem zygmundProfile_def :
    zygmundProfile = fun t : ℝ ↦ |t| * (1 + Real.log (max 1 |t|)) :=
  (rfl)

@[simp, grind =]
theorem zygmundProfile_apply (t : ℝ) :
    zygmundProfile t = |t| * (1 + Real.log (max 1 |t|)) :=
  (rfl)

/-- Formula for `zygmundProfile t` on `[0, ∞)`. -/
theorem zygmundProfile_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    zygmundProfile t = t * (1 + Real.log (max 1 t)) := by
  rw [zygmundProfile_apply, abs_of_nonneg ht]

/-- Evenness of `zygmundProfile`. -/
theorem zygmundProfile_neg (t : ℝ) : zygmundProfile (-t) = zygmundProfile t := by
  simp [zygmundProfile_apply]

/-- `zygmundProfile |t| = zygmundProfile t`. -/
theorem zygmundProfile_abs (t : ℝ) : zygmundProfile |t| = zygmundProfile t := by
  simp [zygmundProfile_apply]

/-- On `[-1, 1]`, `zygmundProfile t = |t|`. -/
theorem zygmundProfile_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    zygmundProfile t = |t| := by
  rw [zygmundProfile_apply, max_eq_left ht, Real.log_one, add_zero, mul_one]

/-- For `t ≥ 1`, `zygmundProfile t = t * (1 + log t)`. -/
theorem zygmundProfile_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    zygmundProfile t = t * (1 + Real.log t) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  rw [zygmundProfile_of_nonneg ht0, max_eq_right ht]

/-- Nonnegativity of `zygmundProfile`. -/
theorem zygmundProfile_nonneg (t : ℝ) : 0 ≤ zygmundProfile t := by
  rw [zygmundProfile_apply]
  have hlog : 0 ≤ Real.log (max 1 |t|) := Real.log_nonneg (le_max_left 1 |t|)
  exact mul_nonneg (abs_nonneg t) (by linarith)

/-- Pointwise `L¹` lower bound `|t| ≤ zygmundProfile t`. -/
theorem abs_le_zygmundProfile (t : ℝ) : |t| ≤ zygmundProfile t := by
  rw [zygmundProfile_apply]
  have hlog : 0 ≤ Real.log (max 1 |t|) := Real.log_nonneg (le_max_left 1 |t|)
  nlinarith [abs_nonneg t]

/-- Continuity of `zygmundProfile` on `ℝ`. -/
theorem continuous_zygmundProfile : Continuous zygmundProfile := by
  rw [zygmundProfile_def]
  refine continuous_abs.mul (continuous_const.add ?_)
  refine Continuous.log (continuous_const.max continuous_abs) fun t ↦ ?_
  exact (lt_of_lt_of_le zero_lt_one (le_max_left 1 |t|)).ne'

/-- Monotonicity of `zygmundProfile` in `|t|`. -/
theorem zygmundProfile_mono_abs {x y : ℝ} (h : |x| ≤ |y|) :
    zygmundProfile x ≤ zygmundProfile y := by
  rw [zygmundProfile_apply, zygmundProfile_apply]
  have hmax : max 1 |x| ≤ max 1 |y| := max_le_max_left 1 h
  have hpos : 0 < max 1 |x| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |x|)
  have hlog : Real.log (max 1 |x|) ≤ Real.log (max 1 |y|) := Real.log_le_log hpos hmax
  have hlog0 : 0 ≤ Real.log (max 1 |x|) := Real.log_nonneg (le_max_left 1 |x|)
  exact mul_le_mul h (by linarith) (by linarith) (abs_nonneg y)

/-- Monotonicity of `zygmundProfile` on `[0, ∞)`. -/
theorem monotoneOn_zygmundProfile : MonotoneOn zygmundProfile (Set.Ici 0) := by
  intro x hx y hy hxy
  exact zygmundProfile_mono_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])

/-- Supporting affine tangent bound `(2 + log u) * t - u ≤ zygmundProfile t` for all `t ≥ 0` and
`u ≥ 1`. -/
private lemma affine_le_zygmundProfile {u t : ℝ} (hu : 1 ≤ u) (ht : 0 ≤ t) :
    (2 + Real.log u) * t - u ≤ zygmundProfile t := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  rcases le_or_gt t 1 with ht1 | ht1
  · have habs : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
    rw [zygmundProfile_of_abs_le_one habs, abs_of_nonneg ht]
    have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu
    have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hmul : (1 + Real.log u) * t ≤ 1 + Real.log u :=
      mul_le_of_le_one_right (by linarith) ht1
    linarith
  · rw [zygmundProfile_of_one_le ht1.le]
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hdiv_pos : 0 < u / t := div_pos hu_pos ht_pos
    have hlog_div : Real.log (u / t) ≤ u / t - 1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hu_pos.ne' ht_pos.ne'] at hlog_div
    have hmul : (Real.log u - Real.log t + 1) * t ≤ u := by
      have h1 := mul_le_mul_of_nonneg_right hlog_div ht_pos.le
      have h2 : (u / t - 1) * t = u - t := by field_simp [ht_pos.ne']
      linarith
    linarith

/-- Convexity of `zygmundProfile` on `[0, ∞)`. -/
theorem convexOn_zygmundProfile : ConvexOn ℝ (Set.Ici 0) zygmundProfile := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let z : ℝ := a * x + b * y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  rcases le_or_gt z 1 with hz1 | hz1
  · have habs : |z| ≤ 1 := by rwa [abs_of_nonneg hz]
    calc
      zygmundProfile z = z := by rw [zygmundProfile_of_abs_le_one habs, abs_of_nonneg hz]
      _ = a * |x| + b * |y| := by rw [abs_of_nonneg hx, abs_of_nonneg hy]
      _ ≤ a * zygmundProfile x + b * zygmundProfile y :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_le_zygmundProfile x) ha)
          (mul_le_mul_of_nonneg_left (abs_le_zygmundProfile y) hb)
  · have hx_aff := affine_le_zygmundProfile hz1.le hx
    have hy_aff := affine_le_zygmundProfile hz1.le hy
    calc
      zygmundProfile z = z * (1 + Real.log z) := zygmundProfile_of_one_le hz1.le
      _ = (2 + Real.log z) * z - z := by ring
      _ = a * ((2 + Real.log z) * x - z) + b * ((2 + Real.log z) * y - z) := by
        have hz_def : z = a * x + b * y := rfl
        calc
          (2 + Real.log z) * z - z
              = (2 + Real.log z) * (a * x + b * y) - 1 * z := by
            nth_rw 2 [hz_def]
            ring
          _ = (2 + Real.log z) * (a * x + b * y) - (a + b) * z := by rw [hab]
          _ = a * ((2 + Real.log z) * x - z) + b * ((2 + Real.log z) * y - z) := by ring
      _ ≤ a * zygmundProfile x + b * zygmundProfile y :=
        add_le_add (mul_le_mul_of_nonneg_left hx_aff ha) (mul_le_mul_of_nonneg_left hy_aff hb)

/-- Global `Δ₂` doubling bound `zygmundProfile (2 * t) ≤ 4 * zygmundProfile t`. -/
theorem zygmundProfile_two_mul_le (t : ℝ) :
    zygmundProfile (2 * t) ≤ 4 * zygmundProfile t := by
  rw [zygmundProfile_apply, zygmundProfile_apply, abs_mul, abs_of_pos zero_lt_two]
  have hmax : max 1 (2 * |t|) ≤ 2 * max 1 |t| := by
    refine max_le ?_ (mul_le_mul_of_nonneg_left (le_max_right 1 |t|) zero_le_two)
    linarith [le_max_left 1 |t|]
  have hpos1 : 0 < max 1 (2 * |t|) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hpos2 : 0 < max 1 |t| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |t|)
  have hlog : Real.log (max 1 (2 * |t|)) ≤ Real.log 2 + Real.log (max 1 |t|) := by
    calc
      Real.log (max 1 (2 * |t|)) ≤ Real.log (2 * max 1 |t|) := Real.log_le_log hpos1 hmax
      _ = Real.log 2 + Real.log (max 1 |t|) := Real.log_mul two_ne_zero hpos2.ne'
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog0 : 0 ≤ Real.log (max 1 |t|) := Real.log_nonneg (le_max_left 1 |t|)
  have hfac : 1 + Real.log (max 1 (2 * |t|)) ≤ 2 * (1 + Real.log (max 1 |t|)) := by linarith
  calc
    2 * |t| * (1 + Real.log (max 1 (2 * |t|)))
        ≤ 2 * |t| * (2 * (1 + Real.log (max 1 |t|))) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 4 * (|t| * (1 + Real.log (max 1 |t|))) := by ring

/-- Submultiplicativity `zygmundProfile (c * t) ≤ zygmundProfile c * zygmundProfile t`. -/
theorem zygmundProfile_mul_le (c t : ℝ) :
    zygmundProfile (c * t) ≤ zygmundProfile c * zygmundProfile t := by
  rw [zygmundProfile_apply, zygmundProfile_apply, zygmundProfile_apply, abs_mul]
  have hmax : max 1 (|c| * |t|) ≤ max 1 |c| * max 1 |t| := by
    refine max_le ?_ (mul_le_mul (le_max_right 1 |c|) (le_max_right 1 |t|) (abs_nonneg t)
      (zero_le_one.trans (le_max_left 1 |c|)))
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ max 1 |c| * max 1 |t| :=
        mul_le_mul (le_max_left 1 |c|) (le_max_left 1 |t|) zero_le_one
          (zero_le_one.trans (le_max_left 1 |c|))
  have hpos_ct : 0 < max 1 (|c| * |t|) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hpos_c : 0 < max 1 |c| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |c|)
  have hpos_t : 0 < max 1 |t| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |t|)
  have hlog : Real.log (max 1 (|c| * |t|)) ≤ Real.log (max 1 |c|) + Real.log (max 1 |t|) := by
    calc
      Real.log (max 1 (|c| * |t|)) ≤ Real.log (max 1 |c| * max 1 |t|) :=
        Real.log_le_log hpos_ct hmax
      _ = Real.log (max 1 |c|) + Real.log (max 1 |t|) := Real.log_mul hpos_c.ne' hpos_t.ne'
  have hc0 : 0 ≤ Real.log (max 1 |c|) := Real.log_nonneg (le_max_left 1 |c|)
  have ht0 : 0 ≤ Real.log (max 1 |t|) := Real.log_nonneg (le_max_left 1 |t|)
  have hfac : 1 + Real.log (max 1 (|c| * |t|)) ≤
      (1 + Real.log (max 1 |c|)) * (1 + Real.log (max 1 |t|)) := by
    nlinarith
  calc
    |c| * |t| * (1 + Real.log (max 1 (|c| * |t|)))
        ≤ |c| * |t| * ((1 + Real.log (max 1 |c|)) * (1 + Real.log (max 1 |t|))) :=
      mul_le_mul_of_nonneg_left hfac (mul_nonneg (abs_nonneg c) (abs_nonneg t))
    _ = |c| * (1 + Real.log (max 1 |c|)) * (|t| * (1 + Real.log (max 1 |t|))) := by ring

/-- Quasi-triangle inequality `zygmundProfile (x + y) ≤ 2 * (zygmundProfile x + zygmundProfile y)`
combining convexity and `Δ₂` doubling. -/
theorem zygmundProfile_add_le (x y : ℝ) :
    zygmundProfile (x + y) ≤ 2 * (zygmundProfile x + zygmundProfile y) := by
  have hconv := convexOn_zygmundProfile.2 (Set.mem_Ici.2 (abs_nonneg x))
    (Set.mem_Ici.2 (abs_nonneg y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, zygmundProfile_abs] at hconv
  calc
    zygmundProfile (x + y)
        ≤ zygmundProfile (|x| + |y|) := by
      refine zygmundProfile_mono_abs ?_
      rw [abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))]
      exact abs_add_le x y
    _ = zygmundProfile (2 * ((1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * |y|)) := by ring_nf
    _ ≤ 4 * zygmundProfile ((1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * |y|) :=
      zygmundProfile_two_mul_le _
    _ ≤ 4 * ((1 / 2 : ℝ) * zygmundProfile x + (1 / 2 : ℝ) * zygmundProfile y) :=
      mul_le_mul_of_nonneg_left hconv (by norm_num)
    _ = 2 * (zygmundProfile x + zygmundProfile y) := by ring

/-- Membership of a planar function `f : ℝ × ℝ → ℝ` in the Zygmund class
`L(1 + log⁺ L)(ℝ²)`. -/
def MemPlanarLLogL (f : ℝ × ℝ → ℝ) : Prop :=
  MemPlanarOrlicz zygmundProfile f

/-- Definitional unfolding of `PaperLib.MeasureTheory.MemPlanarLLogL`. -/
theorem memPlanarLLogL_def (f : ℝ × ℝ → ℝ) :
    MemPlanarLLogL f = MemPlanarOrlicz zygmundProfile f :=
  (rfl)

@[simp, grind =]
theorem memPlanarLLogL_iff {f : ℝ × ℝ → ℝ} :
    MemPlanarLLogL f ↔ MemPlanarOrlicz zygmundProfile f :=
  (Iff.rfl)

/-- Every function in `L(1 + log⁺ L)(ℝ²)` is Lebesgue integrable on `ℝ × ℝ`. -/
theorem MemPlanarLLogL.integrable {f : ℝ × ℝ → ℝ} (hf : MemPlanarLLogL f) :
    Integrable f volume := by
  refine Integrable.mono' hf.2 hf.1 (.of_forall fun z ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_le_zygmundProfile (f z)

/-- Closure of `MemPlanarLLogL` under addition. -/
theorem MemPlanarLLogL.add {f g : ℝ × ℝ → ℝ}
    (hf : MemPlanarLLogL f) (hg : MemPlanarLLogL g) :
    MemPlanarLLogL (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  refine Integrable.mono' ((hf.2.add hg.2).const_mul 2)
    (continuous_zygmundProfile.comp_aestronglyMeasurable (hf.1.add hg.1).norm)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (zygmundProfile_nonneg _)]
  calc
    zygmundProfile ‖(f + g) z‖
        ≤ zygmundProfile (‖f z‖ + ‖g z‖) := by
      refine zygmundProfile_mono_abs ?_
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact norm_add_le (f z) (g z)
    _ ≤ 2 * (zygmundProfile ‖f z‖ + zygmundProfile ‖g z‖) := zygmundProfile_add_le _ _

/-- Closure of `MemPlanarLLogL` under negation. -/
theorem MemPlanarLLogL.neg {f : ℝ × ℝ → ℝ} (hf : MemPlanarLLogL f) :
    MemPlanarLLogL (-f) :=
  MemPlanarOrlicz.neg hf

/-- Closure of `MemPlanarLLogL` under subtraction. -/
theorem MemPlanarLLogL.sub {f g : ℝ × ℝ → ℝ}
    (hf : MemPlanarLLogL f) (hg : MemPlanarLLogL g) :
    MemPlanarLLogL (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Closure of `MemPlanarLLogL` under multiplication by a real constant. -/
theorem MemPlanarLLogL.const_mul {f : ℝ × ℝ → ℝ} (hf : MemPlanarLLogL f) (c : ℝ) :
    MemPlanarLLogL (fun z ↦ c * f z) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  refine Integrable.mono' (hf.2.const_mul (zygmundProfile c))
    (continuous_zygmundProfile.comp_aestronglyMeasurable (hf.1.const_mul c).norm)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (zygmundProfile_nonneg _), norm_mul]
  simpa [zygmundProfile_abs] using zygmundProfile_mul_le c ‖f z‖

/-- Every integrable and essentially bounded planar function belongs to `L(1 + log⁺ L)(ℝ²)`. -/
theorem memPlanarLLogL_of_integrable_of_bdd {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (hbdd : ∃ C ≥ 0, ∀ᵐ z ∂volume, ‖f z‖ ≤ C) :
    MemPlanarLLogL f := by
  rcases hbdd with ⟨C, -, hC⟩
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  refine Integrable.mono' (hf.norm.const_mul (1 + Real.log (max 1 C)))
    (continuous_zygmundProfile.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm) ?_
  refine hC.mono fun z hz ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (zygmundProfile_nonneg _),
    zygmundProfile_of_nonneg (norm_nonneg _)]
  have hmax : max 1 ‖f z‖ ≤ max 1 C := max_le_max_left 1 hz
  have hpos : 0 < max 1 ‖f z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hlog : Real.log (max 1 ‖f z‖) ≤ Real.log (max 1 C) := Real.log_le_log hpos hmax
  calc
    ‖f z‖ * (1 + Real.log (max 1 ‖f z‖))
        ≤ ‖f z‖ * (1 + Real.log (max 1 C)) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = (1 + Real.log (max 1 C)) * ‖f z‖ := mul_comm _ _

/-- Every a.e. strongly measurable, essentially bounded planar function supported in the unit
square `[0, 1] × [0, 1]` belongs to `L(1 + log⁺ L)(ℝ²)`. -/
theorem memPlanarLLogL_of_support_subset_Icc_of_bdd {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hbdd : ∃ C ≥ 0, ∀ᵐ z ∂volume, ‖f z‖ ≤ C) :
    MemPlanarLLogL f := by
  rcases hbdd with ⟨C, hC0, hC⟩
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_fin : volume Q < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint_ind : Integrable (Q.indicator fun _ : ℝ × ℝ ↦ C) volume :=
    (integrableOn_const hQ_fin.ne).integrable_indicator hQ_meas
  have hint_f : Integrable f volume := by
    refine Integrable.mono' hint_ind hf (hC.mono fun z hz ↦ ?_)
    by_cases hzQ : z ∈ Q
    · simpa [hzQ] using hz
    · have hfz : f z = 0 := Function.notMem_support.1 fun hmem ↦ hzQ (hsupp hmem)
      simp [hzQ, hfz]
  exact memPlanarLLogL_of_integrable_of_bdd hint_f ⟨C, hC0, hC⟩

end PlanarZygmund

end PaperLib.MeasureTheory
