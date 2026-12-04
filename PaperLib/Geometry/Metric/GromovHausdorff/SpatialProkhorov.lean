module

public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

import Mathlib.Topology.MetricSpace.Kuratowski

/-!
# Spatial Gromov–Hausdorff–Prokhorov–Function Distances (`GHf`, `GHP`, `GHPf`, `rGHPf`)

This module develops the compact spatial and measured variants of the Gromov–Hausdorff metric used
for scaling limits of embedded random metric-measure spaces (Villani 2009, Chapter 27; Miermont
2009; Croydon 2018):

- **Ambient spatial function discrepancy** (`GromovHausdorff.ambientFuncDist`): for maps
  `f₁ : X₁ → Z` and `f₂ : X₂ → Z` alongside embeddings `ψ₁ : X₁ → W` and `ψ₂ : X₂ → W`, measures the
  infimum `δ > 0` such that every `x₁ : X₁` has `x₂ : X₂` within `δ` in both `W` and `Z`, and
  symmetrically.
- **Gromov–Hausdorff–function (`GHf`), Gromov–Hausdorff–Prokhorov (`GHP`),
  Gromov–Hausdorff–Prokhorov–function (`GHPf`), and rooted `rGHPf` distances**:
  `GromovHausdorff.ghfDist`, `GromovHausdorff.ghpDist`, `GromovHausdorff.ghpfDist`, and
  `GromovHausdorff.rghpfDist`, defined universe-polymorphically via isometric embeddings into
  `GromovHausdorff.UniversalAmbientSpace` (`ℓ^∞(ℕ, ℝ)` with its Borel σ-algebra) and proved
  bounded above by any isometric embedding into an arbitrary ambient metric space via Kuratowski's
  embedding.
- **Countable-family product metric** (`GromovHausdorff.countableProductDist`):
  `∑' m : ℕ, (1 / 2) ^ (m + 1) * min (max (d m) 0) 1`, metrizing componentwise convergence across
  ordered countable sequences of metric discrepancies.

## Main declarations

- `GromovHausdorff.UniversalAmbientSpace`, `GromovHausdorff.ambientFuncDist`,
  `GromovHausdorff.ghfDist`, `GromovHausdorff.ghpDist`, `GromovHausdorff.ghpfDist`,
  `GromovHausdorff.rghpfDist`.
- `GromovHausdorff.ghDist_le_ghfDist`, `GromovHausdorff.ghDist_le_ghpDist`,
  `GromovHausdorff.ghfDist_le_ghpfDist`, `GromovHausdorff.ghpDist_le_ghpfDist`,
  `GromovHausdorff.ghpfDist_le_rghpfDist`.
- `GromovHausdorff.countableProductDist`, `GromovHausdorff.tendsto_countableProductDist_zero_iff`.
- Non-vacuity and sharpness witnesses: `GromovHausdorff.ghpfDist_self`,
  `GromovHausdorff.rghpfDist_self`, `GromovHausdorff.ghfDist_const_Unit_eq_dist`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace GromovHausdorff

/-! ### Section 1: Ambient Function Discrepancy -/

section AmbientFuncDist

variable {X₁ : Type*} {X₂ : Type*} {W : Type*} {Z : Type*}
  [PseudoMetricSpace W] [PseudoMetricSpace Z]

/-- Predicate that `(ψ₁, f₁)` and `(ψ₂, f₂)` match within tolerance `δ` in both the ambient metric
space `W` and the target space `Z`. -/
def IsAmbientFuncApprox (ψ₁ : X₁ → W) (ψ₂ : X₂ → W) (f₁ : X₁ → Z) (f₂ : X₂ → Z) (δ : ℝ) : Prop :=
  0 < δ ∧
    (∀ x₁ : X₁, ∃ x₂ : X₂, dist (ψ₁ x₁) (ψ₂ x₂) ≤ δ ∧ dist (f₁ x₁) (f₂ x₂) ≤ δ) ∧
    (∀ x₂ : X₂, ∃ x₁ : X₁, dist (ψ₂ x₂) (ψ₁ x₁) ≤ δ ∧ dist (f₂ x₂) (f₁ x₁) ≤ δ)

/-- Definitional equality for `GromovHausdorff.IsAmbientFuncApprox`. -/
lemma isAmbientFuncApprox_def (ψ₁ : X₁ → W) (ψ₂ : X₂ → W) (f₁ : X₁ → Z) (f₂ : X₂ → Z) (δ : ℝ) :
    IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ =
      (0 < δ ∧
        (∀ x₁ : X₁, ∃ x₂ : X₂, dist (ψ₁ x₁) (ψ₂ x₂) ≤ δ ∧ dist (f₁ x₁) (f₂ x₂) ≤ δ) ∧
        (∀ x₂ : X₂, ∃ x₁ : X₁, dist (ψ₂ x₂) (ψ₁ x₁) ≤ δ ∧ dist (f₂ x₂) (f₁ x₁) ≤ δ)) := by
  rfl

/-- Unfolding equivalence for `GromovHausdorff.IsAmbientFuncApprox`. -/
@[simp, grind =]
lemma isAmbientFuncApprox_iff {ψ₁ : X₁ → W} {ψ₂ : X₂ → W} {f₁ : X₁ → Z} {f₂ : X₂ → Z} {δ : ℝ} :
    IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ ↔
      0 < δ ∧
        (∀ x₁ : X₁, ∃ x₂ : X₂, dist (ψ₁ x₁) (ψ₂ x₂) ≤ δ ∧ dist (f₁ x₁) (f₂ x₂) ≤ δ) ∧
        (∀ x₂ : X₂, ∃ x₁ : X₁, dist (ψ₂ x₂) (ψ₁ x₁) ≤ δ ∧ dist (f₂ x₂) (f₁ x₁) ≤ δ) := by
  rfl

/-- Symmetry of `IsAmbientFuncApprox` upon swapping `(X₁, ψ₁, f₁)` and `(X₂, ψ₂, f₂)`. -/
lemma IsAmbientFuncApprox.symm {ψ₁ : X₁ → W} {ψ₂ : X₂ → W} {f₁ : X₁ → Z} {f₂ : X₂ → Z} {δ : ℝ}
    (h : IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ) : IsAmbientFuncApprox ψ₂ ψ₁ f₂ f₁ δ :=
  ⟨h.1, h.2.2, h.2.1⟩

/-- Post-composing `ψ₁` and `ψ₂` by an isometry preserves `IsAmbientFuncApprox`. -/
lemma IsAmbientFuncApprox.comp_isometry {W' : Type*} [PseudoMetricSpace W'] {ι : W → W'}
    (hι : Isometry ι) {ψ₁ : X₁ → W} {ψ₂ : X₂ → W} {f₁ : X₁ → Z} {f₂ : X₂ → Z} {δ : ℝ}
    (h : IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ) :
    IsAmbientFuncApprox (ι ∘ ψ₁) (ι ∘ ψ₂) f₁ f₂ δ := by
  refine ⟨h.1, fun x₁ ↦ ?_, fun x₂ ↦ ?_⟩
  · obtain ⟨x₂, hw, hz⟩ := h.2.1 x₁
    exact ⟨x₂, by simpa [Function.comp_apply, hι.dist_eq] using hw, hz⟩
  · obtain ⟨x₁, hw, hz⟩ := h.2.2 x₂
    exact ⟨x₁, by simpa [Function.comp_apply, hι.dist_eq] using hw, hz⟩

/-- Ambient function discrepancy `Δ_f(f₁ ∘ ψ₁⁻¹, f₂ ∘ ψ₂⁻¹)`, defined as the infimum of `δ > 0`
satisfying `IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ`. -/
def ambientFuncDist (ψ₁ : X₁ → W) (ψ₂ : X₂ → W) (f₁ : X₁ → Z) (f₂ : X₂ → Z) : ℝ :=
  sInf {δ : ℝ | IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ}

/-- Definitional formula for `GromovHausdorff.ambientFuncDist`. -/
lemma ambientFuncDist_def (ψ₁ : X₁ → W) (ψ₂ : X₂ → W) (f₁ : X₁ → Z) (f₂ : X₂ → Z) :
    ambientFuncDist ψ₁ ψ₂ f₁ f₂ = sInf {δ : ℝ | IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ} := by
  rfl

/-- `ambientFuncDist` is always nonnegative. -/
lemma ambientFuncDist_nonneg (ψ₁ : X₁ → W) (ψ₂ : X₂ → W) (f₁ : X₁ → Z) (f₂ : X₂ → Z) :
    0 ≤ ambientFuncDist ψ₁ ψ₂ f₁ f₂ :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- `ambientFuncDist` vanishes when comparing `(ψ, f)` with itself. -/
@[simp, grind =]
lemma ambientFuncDist_self (ψ : X₁ → W) (f : X₁ → Z) : ambientFuncDist ψ ψ f f = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (ambientFuncDist_nonneg ψ ψ f f)
  rw [zero_add]
  refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hε, fun x ↦ ⟨x, ?_, ?_⟩, fun x ↦ ⟨x, ?_, ?_⟩⟩ <;>
    simp [hε.le]

/-- Symmetry of `ambientFuncDist`. -/
lemma ambientFuncDist_symm (ψ₁ : X₁ → W) (ψ₂ : X₂ → W) (f₁ : X₁ → Z) (f₂ : X₂ → Z) :
    ambientFuncDist ψ₁ ψ₂ f₁ f₂ = ambientFuncDist ψ₂ ψ₁ f₂ f₁ := by
  rw [ambientFuncDist_def, ambientFuncDist_def]
  congr 1
  ext δ
  exact ⟨IsAmbientFuncApprox.symm, IsAmbientFuncApprox.symm⟩

/-- Invariance of `ambientFuncDist` under post-composition by an ambient isometry. -/
lemma ambientFuncDist_comp_isometry {W' : Type*} [PseudoMetricSpace W'] {ι : W → W'}
    (hι : Isometry ι) (ψ₁ : X₁ → W) (ψ₂ : X₂ → W) (f₁ : X₁ → Z) (f₂ : X₂ → Z) :
    ambientFuncDist (ι ∘ ψ₁) (ι ∘ ψ₂) f₁ f₂ = ambientFuncDist ψ₁ ψ₂ f₁ f₂ := by
  rw [ambientFuncDist_def, ambientFuncDist_def]
  congr 1
  ext δ
  refine ⟨fun h ↦ ⟨h.1, fun x₁ ↦ ?_, fun x₂ ↦ ?_⟩, fun h ↦ h.comp_isometry hι⟩
  · obtain ⟨x₂, hw, hz⟩ := h.2.1 x₁
    exact ⟨x₂, by simpa [Function.comp_apply, hι.dist_eq] using hw, hz⟩
  · obtain ⟨x₁, hw, hz⟩ := h.2.2 x₂
    exact ⟨x₁, by simpa [Function.comp_apply, hι.dist_eq] using hw, hz⟩

/-- On nonempty compact spaces with continuous maps `f₁, f₂`, the set of tolerances `δ > 0`
satisfying `IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ` is nonempty whenever `ψ₁` and `ψ₂` are continuous. -/
lemma exists_isAmbientFuncApprox_of_compact
    [TopologicalSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    {ψ₁ : X₁ → W} {ψ₂ : X₂ → W} {f₁ : X₁ → Z} {f₂ : X₂ → Z}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    ∃ δ : ℝ, IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ := by
  obtain ⟨x₁₀⟩ := ‹Nonempty X₁›
  obtain ⟨x₂₀⟩ := ‹Nonempty X₂›
  have hbW₁ : Bornology.IsBounded (range ψ₁) := (isCompact_range hψ₁).isBounded
  have hbW₂ : Bornology.IsBounded (range ψ₂) := (isCompact_range hψ₂).isBounded
  have hbZ₁ : Bornology.IsBounded (range f₁) := (isCompact_range hf₁).isBounded
  have hbZ₂ : Bornology.IsBounded (range f₂) := (isCompact_range hf₂).isBounded
  obtain ⟨CW, hCW0, hCW⟩ := Metric.isBounded_iff_exists_ge (0 : ℝ) |>.mp (hbW₁.union hbW₂)
  obtain ⟨CZ, hCZ0, hCZ⟩ := Metric.isBounded_iff_exists_ge (0 : ℝ) |>.mp (hbZ₁.union hbZ₂)
  refine ⟨CW + CZ + 1, by positivity, fun x₁ ↦ ⟨x₂₀, ?_, ?_⟩, fun x₂ ↦ ⟨x₁₀, ?_, ?_⟩⟩
  · have h1 := hCW (mem_union_left _ (mem_range_self x₁))
      (mem_union_right _ (mem_range_self x₂₀))
    linarith
  · have h1 := hCZ (mem_union_left _ (mem_range_self x₁))
      (mem_union_right _ (mem_range_self x₂₀))
    linarith
  · have h1 := hCW (mem_union_right _ (mem_range_self x₂))
      (mem_union_left _ (mem_range_self x₁₀))
    linarith
  · have h1 := hCZ (mem_union_right _ (mem_range_self x₂))
      (mem_union_left _ (mem_range_self x₁₀))
    linarith

/-- Upper bound on `ambientFuncDist` from any explicit `IsAmbientFuncApprox` witness. -/
lemma ambientFuncDist_le_of_isAmbientFuncApprox {ψ₁ : X₁ → W} {ψ₂ : X₂ → W}
    {f₁ : X₁ → Z} {f₂ : X₂ → Z} {δ : ℝ} (h : IsAmbientFuncApprox ψ₁ ψ₂ f₁ f₂ δ) :
    ambientFuncDist ψ₁ ψ₂ f₁ f₂ ≤ δ :=
  csInf_le ⟨0, fun _ h' ↦ h'.1.le⟩ h

end AmbientFuncDist

/-! ### Section 2: `GHf`, `GHP`, `GHPf`, and Rooted `rGHPf` Distances -/

section SpatialProkhorovDistances

universe u v w

/-- Canonical universal ambient metric space `ℓ^∞(ℕ, ℝ)` into which every compact metric space
embeds isometrically via Kuratowski's theorem, equipped with its Borel measurable structure. -/
def UniversalAmbientSpace : Type := lp (fun _ : ℕ ↦ ℝ) ∞

instance instMetricSpaceUniversalAmbientSpace : MetricSpace UniversalAmbientSpace :=
  inferInstanceAs (MetricSpace (lp (fun _ : ℕ ↦ ℝ) ∞))

instance instZeroUniversalAmbientSpace : Zero UniversalAmbientSpace :=
  inferInstanceAs (Zero (lp (fun _ : ℕ ↦ ℝ) ∞))

instance instMeasurableSpaceUniversalAmbientSpace : MeasurableSpace UniversalAmbientSpace :=
  borel UniversalAmbientSpace

instance instBorelSpaceUniversalAmbientSpace : BorelSpace UniversalAmbientSpace := ⟨rfl⟩

/-- Isometric embedding of any compact metric space into `UniversalAmbientSpace` via Kuratowski's
embedding. -/
lemma exists_isometry_universalAmbientSpace (X : Type u) [MetricSpace X] [CompactSpace X] :
    ∃ ψ : X → UniversalAmbientSpace, Isometry ψ :=
  ⟨(kuratowskiEmbedding X : X → lp (fun _ : ℕ ↦ ℝ) ∞), kuratowskiEmbedding.isometry X⟩

/-- Nonincreasing property of `MeasureTheory.levyProkhorovEDist` under pushforward along an
isometry between metric Borel spaces. -/
private lemma levyProkhorovEDist_map_le_of_isometry {W W' : Type*}
    [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace W'] [MeasurableSpace W'] [BorelSpace W']
    {ι : W → W'} (hι : Isometry ι) (μ ν : Measure W) :
    levyProkhorovEDist (μ.map ι) (ν.map ι) ≤ levyProkhorovEDist μ ν := by
  refine levyProkhorovEDist_le_of_forall (μ.map ι) (ν.map ι) (levyProkhorovEDist μ ν)
    fun ε B hε _ hBm ↦ ?_
  have hpre_m : MeasurableSet (ι ⁻¹' B) := hBm.preimage hι.continuous.measurable
  have hsub : thickening ε.toReal (ι ⁻¹' B) ⊆ ι ⁻¹' thickening ε.toReal B := by
    intro x hx
    rw [mem_preimage, mem_thickening_iff]
    rw [mem_thickening_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨ι y, hy, by rwa [hι.dist_eq]⟩
  refine ⟨?_, ?_⟩
  · rw [Measure.map_apply hι.continuous.measurable hBm,
      Measure.map_apply hι.continuous.measurable isOpen_thickening.measurableSet]
    exact (left_measure_le_of_levyProkhorovEDist_lt hε hpre_m).trans
      (add_le_add_left (measure_mono hsub) ε)
  · rw [Measure.map_apply hι.continuous.measurable hBm,
      Measure.map_apply hι.continuous.measurable isOpen_thickening.measurableSet]
    exact (right_measure_le_of_levyProkhorovEDist_lt hε hpre_m).trans
      (add_le_add_left (measure_mono hsub) ε)

/-- Pushforward along an isometry cannot increase real `levyProkhorovDist` for finite measures. -/
lemma levyProkhorovDist_map_le_of_isometry {W W' : Type*}
    [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace W'] [MeasurableSpace W'] [BorelSpace W']
    {ι : W → W'} (hι : Isometry ι) (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    levyProkhorovDist (μ.map ι) (ν.map ι) ≤ levyProkhorovDist μ ν :=
  ENNReal.toReal_mono (levyProkhorovEDist_lt_top μ ν).ne
    (levyProkhorovEDist_map_le_of_isometry hι μ ν)

/-- **Gromov–Hausdorff–function (`GHf`) distance** between metric spaces `(X₁, f₁)` and `(X₂, f₂)`
equipped with maps into a pseudometric target `Z`. -/
def ghfDist {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MetricSpace X₂] [PseudoMetricSpace Z]
    (f₁ : X₁ → Z) (f₂ : X₂ → Z) : ℝ :=
  sInf {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
    Isometry ψ₁ ∧ Isometry ψ₂ ∧
      hausdorffDist (range ψ₁) (range ψ₂) + ambientFuncDist ψ₁ ψ₂ f₁ f₂ = r}

/-- Definitional formula for `GromovHausdorff.ghfDist`. -/
lemma ghfDist_def {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MetricSpace X₂] [PseudoMetricSpace Z]
    (f₁ : X₁ → Z) (f₂ : X₂ → Z) :
    ghfDist f₁ f₂ =
      sInf {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
        Isometry ψ₁ ∧ Isometry ψ₂ ∧
          hausdorffDist (range ψ₁) (range ψ₂) + ambientFuncDist ψ₁ ψ₂ f₁ f₂ = r} := by
  rfl

/-- **Gromov–Hausdorff–Prokhorov (`GHP`) distance** between measured metric spaces `(X₁, μ₁)` and
`(X₂, μ₂)`. -/
def ghpDist {X₁ : Type u} {X₂ : Type v}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) : ℝ :=
  sInf {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
    Isometry ψ₁ ∧ Isometry ψ₂ ∧
      hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) = r}

/-- Definitional formula for `GromovHausdorff.ghpDist`. -/
lemma ghpDist_def {X₁ : Type u} {X₂ : Type v}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) :
    ghpDist μ₁ μ₂ =
      sInf {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
        Isometry ψ₁ ∧ Isometry ψ₂ ∧
          hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) = r} := by
  rfl

/-- **Gromov–Hausdorff–Prokhorov–function (`GHPf`) distance** between measured metric spaces
`(X₁, μ₁, f₁)` and `(X₂, μ₂, f₂)` equipped with maps into `Z`. -/
def ghpfDist {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂]
    [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (μ₂ : Measure X₂) (f₂ : X₂ → Z) : ℝ :=
  sInf {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
    Isometry ψ₁ ∧ Isometry ψ₂ ∧
      hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) +
        ambientFuncDist ψ₁ ψ₂ f₁ f₂ = r}

/-- Definitional formula for `GromovHausdorff.ghpfDist`. -/
lemma ghpfDist_def {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂]
    [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (μ₂ : Measure X₂) (f₂ : X₂ → Z) :
    ghpfDist μ₁ f₁ μ₂ f₂ =
      sInf {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
        Isometry ψ₁ ∧ Isometry ψ₂ ∧
          hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) +
            ambientFuncDist ψ₁ ψ₂ f₁ f₂ = r} := by
  rfl

/-- **Rooted Gromov–Hausdorff–Prokhorov–function (`rGHPf`) distance** between rooted
metric-measure-function tuples `(X₁, μ₁, f₁, ρ₁)` and `(X₂, μ₂, f₂, ρ₂)`. -/
def rghpfDist {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂]
    [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (ρ₁ : X₁)
    (μ₂ : Measure X₂) (f₂ : X₂ → Z) (ρ₂ : X₂) : ℝ :=
  sInf {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
    Isometry ψ₁ ∧ Isometry ψ₂ ∧
      hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) +
        ambientFuncDist ψ₁ ψ₂ f₁ f₂ + dist (ψ₁ ρ₁) (ψ₂ ρ₂) = r}

/-- Definitional formula for `GromovHausdorff.rghpfDist`. -/
lemma rghpfDist_def {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂]
    [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (ρ₁ : X₁)
    (μ₂ : Measure X₂) (f₂ : X₂ → Z) (ρ₂ : X₂) :
    rghpfDist μ₁ f₁ ρ₁ μ₂ f₂ ρ₂ =
      sInf {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
        Isometry ψ₁ ∧ Isometry ψ₂ ∧
          hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) +
            ambientFuncDist ψ₁ ψ₂ f₁ f₂ + dist (ψ₁ ρ₁) (ψ₂ ρ₂) = r} := by
  rfl

private lemma bddBelow_ghfSet {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MetricSpace X₂] [PseudoMetricSpace Z] (f₁ : X₁ → Z) (f₂ : X₂ → Z) :
    BddBelow {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
      Isometry ψ₁ ∧ Isometry ψ₂ ∧
        hausdorffDist (range ψ₁) (range ψ₂) + ambientFuncDist ψ₁ ψ₂ f₁ f₂ = r} :=
  ⟨0, by
    rintro _ ⟨ψ₁, ψ₂, _, _, rfl⟩
    exact add_nonneg hausdorffDist_nonneg (ambientFuncDist_nonneg ψ₁ ψ₂ f₁ f₂)⟩

private lemma bddBelow_ghpSet {X₁ : Type u} {X₂ : Type v}
    [MetricSpace X₁] [MeasurableSpace X₁] [MetricSpace X₂] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) :
    BddBelow {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
      Isometry ψ₁ ∧ Isometry ψ₂ ∧
        hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) = r} :=
  ⟨0, by
    rintro _ ⟨_, _, _, _, rfl⟩
    exact add_nonneg hausdorffDist_nonneg ENNReal.toReal_nonneg⟩

private lemma bddBelow_ghpfSet {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁] [MetricSpace X₂] [MeasurableSpace X₂]
    [PseudoMetricSpace Z] (μ₁ : Measure X₁) (f₁ : X₁ → Z) (μ₂ : Measure X₂) (f₂ : X₂ → Z) :
    BddBelow {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
      Isometry ψ₁ ∧ Isometry ψ₂ ∧
        hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) +
          ambientFuncDist ψ₁ ψ₂ f₁ f₂ = r} :=
  ⟨0, by
    rintro _ ⟨ψ₁, ψ₂, _, _, rfl⟩
    exact add_nonneg (add_nonneg hausdorffDist_nonneg ENNReal.toReal_nonneg)
      (ambientFuncDist_nonneg ψ₁ ψ₂ f₁ f₂)⟩

private lemma bddBelow_rghpfSet {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁] [MetricSpace X₂] [MeasurableSpace X₂]
    [PseudoMetricSpace Z] (μ₁ : Measure X₁) (f₁ : X₁ → Z) (ρ₁ : X₁)
    (μ₂ : Measure X₂) (f₂ : X₂ → Z) (ρ₂ : X₂) :
    BddBelow {r : ℝ | ∃ (ψ₁ : X₁ → UniversalAmbientSpace) (ψ₂ : X₂ → UniversalAmbientSpace),
      Isometry ψ₁ ∧ Isometry ψ₂ ∧
        hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) +
          ambientFuncDist ψ₁ ψ₂ f₁ f₂ + dist (ψ₁ ρ₁) (ψ₂ ρ₂) = r} :=
  ⟨0, by
    rintro _ ⟨ψ₁, ψ₂, _, _, rfl⟩
    exact add_nonneg (add_nonneg (add_nonneg hausdorffDist_nonneg ENNReal.toReal_nonneg)
      (ambientFuncDist_nonneg ψ₁ ψ₂ f₁ f₂)) dist_nonneg⟩

/-- Nonnegativity of `ghfDist`. -/
lemma ghfDist_nonneg {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MetricSpace X₂] [PseudoMetricSpace Z]
    (f₁ : X₁ → Z) (f₂ : X₂ → Z) : 0 ≤ ghfDist f₁ f₂ :=
  Real.sInf_nonneg fun _ ⟨ψ₁, ψ₂, _, _, hr⟩ ↦ hr ▸ add_nonneg hausdorffDist_nonneg
    (ambientFuncDist_nonneg ψ₁ ψ₂ f₁ f₂)

/-- Nonnegativity of `ghpDist`. -/
lemma ghpDist_nonneg {X₁ : Type u} {X₂ : Type v}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) : 0 ≤ ghpDist μ₁ μ₂ :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ add_nonneg hausdorffDist_nonneg
    ENNReal.toReal_nonneg

/-- Nonnegativity of `ghpfDist`. -/
lemma ghpfDist_nonneg {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂] [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (μ₂ : Measure X₂) (f₂ : X₂ → Z) :
    0 ≤ ghpfDist μ₁ f₁ μ₂ f₂ :=
  Real.sInf_nonneg fun _ ⟨ψ₁, ψ₂, _, _, hr⟩ ↦ hr ▸ add_nonneg
    (add_nonneg hausdorffDist_nonneg ENNReal.toReal_nonneg) (ambientFuncDist_nonneg ψ₁ ψ₂ f₁ f₂)

/-- Nonnegativity of `rghpfDist`. -/
lemma rghpfDist_nonneg {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂] [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (ρ₁ : X₁)
    (μ₂ : Measure X₂) (f₂ : X₂ → Z) (ρ₂ : X₂) :
    0 ≤ rghpfDist μ₁ f₁ ρ₁ μ₂ f₂ ρ₂ :=
  Real.sInf_nonneg fun _ ⟨ψ₁, ψ₂, _, _, hr⟩ ↦ hr ▸ add_nonneg (add_nonneg
    (add_nonneg hausdorffDist_nonneg ENNReal.toReal_nonneg) (ambientFuncDist_nonneg ψ₁ ψ₂ f₁ f₂))
    dist_nonneg

/-- Any ambient metric space `W` with isometric embeddings `Φ₁ : X₁ → W` and `Φ₂ : X₂ → W` gives an
upper bound on `ghfDist f₁ f₂`. -/
theorem ghfDist_le_of_isometry {X₁ : Type u} {X₂ : Type v} {Z : Type w} {W : Type*}
    [MetricSpace X₁] [CompactSpace X₁]
    [MetricSpace X₂] [CompactSpace X₂]
    [PseudoMetricSpace Z] [MetricSpace W]
    {Φ₁ : X₁ → W} {Φ₂ : X₂ → W} (hΦ₁ : Isometry Φ₁) (hΦ₂ : Isometry Φ₂)
    (f₁ : X₁ → Z) (f₂ : X₂ → Z) :
    ghfDist f₁ f₂ ≤ hausdorffDist (range Φ₁) (range Φ₂) + ambientFuncDist Φ₁ Φ₂ f₁ f₂ := by
  let s : Set W := range Φ₁ ∪ range Φ₂
  let Φ₁' : X₁ → s := fun x ↦ ⟨Φ₁ x, mem_union_left _ (mem_range_self x)⟩
  let Φ₂' : X₂ → s := fun x ↦ ⟨Φ₂ x, mem_union_right _ (mem_range_self x)⟩
  have hI₁ : Isometry Φ₁' := fun x y ↦ hΦ₁ x y
  have hI₂ : Isometry Φ₂' := fun x y ↦ hΦ₂ x y
  have hs_comp : IsCompact s := (isCompact_range hΦ₁.continuous).union
    (isCompact_range hΦ₂.continuous)
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs_comp
  obtain ⟨F, hIF⟩ := exists_isometry_universalAmbientSpace s
  have hHaus : hausdorffDist (range (F ∘ Φ₁')) (range (F ∘ Φ₂')) =
      hausdorffDist (range Φ₁) (range Φ₂) := by
    rw [range_comp, range_comp, hausdorffDist_image hIF]
    have h1 : range Φ₁ = Subtype.val '' range Φ₁' := by rw [← range_comp]; rfl
    have h2 : range Φ₂ = Subtype.val '' range Φ₂' := by rw [← range_comp]; rfl
    rw [h1, h2, hausdorffDist_image isometry_subtype_coe]
  have hAmb : ambientFuncDist (F ∘ Φ₁') (F ∘ Φ₂') f₁ f₂ = ambientFuncDist Φ₁ Φ₂ f₁ f₂ := by
    rw [ambientFuncDist_comp_isometry hIF]
    exact (ambientFuncDist_comp_isometry (ι := (Subtype.val : s → W))
      isometry_subtype_coe Φ₁' Φ₂' f₁ f₂).symm
  refine csInf_le (bddBelow_ghfSet f₁ f₂) ⟨F ∘ Φ₁', F ∘ Φ₂', hIF.comp hI₁, hIF.comp hI₂, ?_⟩
  rw [hHaus, hAmb]

/-- Any ambient metric space `W` with isometric embeddings `Φ₁ : X₁ → W` and `Φ₂ : X₂ → W` gives an
upper bound on `rghpfDist` for finite Borel measures. -/
theorem rghpfDist_le_of_isometry {X₁ : Type u} {X₂ : Type v} {Z : Type w} {W : Type*}
    [MetricSpace X₁] [CompactSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [MetricSpace X₂] [CompactSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [PseudoMetricSpace Z] [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    {Φ₁ : X₁ → W} {Φ₂ : X₂ → W} (hΦ₁ : Isometry Φ₁) (hΦ₂ : Isometry Φ₂)
    (μ₁ : Measure X₁) [IsFiniteMeasure μ₁] (f₁ : X₁ → Z) (ρ₁ : X₁)
    (μ₂ : Measure X₂) [IsFiniteMeasure μ₂] (f₂ : X₂ → Z) (ρ₂ : X₂) :
    rghpfDist μ₁ f₁ ρ₁ μ₂ f₂ ρ₂ ≤
      hausdorffDist (range Φ₁) (range Φ₂) + levyProkhorovDist (μ₁.map Φ₁) (μ₂.map Φ₂) +
        ambientFuncDist Φ₁ Φ₂ f₁ f₂ + dist (Φ₁ ρ₁) (Φ₂ ρ₂) := by
  let s : Set W := range Φ₁ ∪ range Φ₂
  let Φ₁' : X₁ → s := fun x ↦ ⟨Φ₁ x, mem_union_left _ (mem_range_self x)⟩
  let Φ₂' : X₂ → s := fun x ↦ ⟨Φ₂ x, mem_union_right _ (mem_range_self x)⟩
  have hI₁ : Isometry Φ₁' := fun x y ↦ hΦ₁ x y
  have hI₂ : Isometry Φ₂' := fun x y ↦ hΦ₂ x y
  have hs_comp : IsCompact s := (isCompact_range hΦ₁.continuous).union
    (isCompact_range hΦ₂.continuous)
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs_comp
  obtain ⟨F, hIF⟩ := exists_isometry_universalAmbientSpace s
  have hHaus : hausdorffDist (range (F ∘ Φ₁')) (range (F ∘ Φ₂')) =
      hausdorffDist (range Φ₁) (range Φ₂) := by
    rw [range_comp, range_comp, hausdorffDist_image hIF]
    have h1 : range Φ₁ = Subtype.val '' range Φ₁' := by rw [← range_comp]; rfl
    have h2 : range Φ₂ = Subtype.val '' range Φ₂' := by rw [← range_comp]; rfl
    rw [h1, h2, hausdorffDist_image isometry_subtype_coe]
  have hAmb : ambientFuncDist (F ∘ Φ₁') (F ∘ Φ₂') f₁ f₂ = ambientFuncDist Φ₁ Φ₂ f₁ f₂ := by
    rw [ambientFuncDist_comp_isometry hIF]
    exact (ambientFuncDist_comp_isometry (ι := (Subtype.val : s → W))
      isometry_subtype_coe Φ₁' Φ₂' f₁ f₂).symm
  have hRoot : dist ((F ∘ Φ₁') ρ₁) ((F ∘ Φ₂') ρ₂) = dist (Φ₁ ρ₁) (Φ₂ ρ₂) :=
    (hIF.dist_eq (Φ₁' ρ₁) (Φ₂' ρ₂)).trans rfl
  have hLP : levyProkhorovDist (μ₁.map (F ∘ Φ₁')) (μ₂.map (F ∘ Φ₂')) ≤
      levyProkhorovDist (μ₁.map Φ₁) (μ₂.map Φ₂) := by
    have hm1 : μ₁.map (F ∘ Φ₁') = (μ₁.map Φ₁').map F :=
      (Measure.map_map hIF.continuous.measurable hI₁.continuous.measurable).symm
    have hm2 : μ₂.map (F ∘ Φ₂') = (μ₂.map Φ₂').map F :=
      (Measure.map_map hIF.continuous.measurable hI₂.continuous.measurable).symm
    have : IsFiniteMeasure (μ₁.map Φ₁') := Measure.isFiniteMeasure_map μ₁ Φ₁'
    have : IsFiniteMeasure (μ₂.map Φ₂') := Measure.isFiniteMeasure_map μ₂ Φ₂'
    rw [hm1, hm2]
    refine (levyProkhorovDist_map_le_of_isometry hIF _ _).trans ?_
    have hc1 : μ₁.map Φ₁ = (μ₁.map Φ₁').map Subtype.val :=
      (Measure.map_map continuous_subtype_val.measurable hI₁.continuous.measurable).symm
    have hc2 : μ₂.map Φ₂ = (μ₂.map Φ₂').map Subtype.val :=
      (Measure.map_map continuous_subtype_val.measurable hI₂.continuous.measurable).symm
    rw [hc1, hc2]
    have : IsFiniteMeasure ((μ₁.map Φ₁').map Subtype.val) :=
      Measure.isFiniteMeasure_map (μ₁.map Φ₁') Subtype.val
    have : IsFiniteMeasure ((μ₂.map Φ₂').map Subtype.val) :=
      Measure.isFiniteMeasure_map (μ₂.map Φ₂') Subtype.val
    refine ENNReal.toReal_mono (levyProkhorovEDist_lt_top _ _).ne ?_
    refine levyProkhorovEDist_le_of_forall (μ₁.map Φ₁') (μ₂.map Φ₂') _ fun ε B hε _ hBm ↦ ?_
    have hs_closed : IsClosed s := hs_comp.isClosed
    have hB_im : MeasurableSet ((Subtype.val : s → W) '' B) :=
      MeasurableSet.subtype_image hs_closed.measurableSet hBm
    have hpre_eq : (Subtype.val : s → W) ⁻¹' ((Subtype.val : s → W) '' B) = B :=
      preimage_image_eq B Subtype.val_injective
    have hth_sub : (Subtype.val : s → W) ⁻¹' thickening ε.toReal ((Subtype.val : s → W) '' B) ⊆
        thickening ε.toReal B := by
      intro x hx
      rw [mem_preimage, mem_thickening_iff] at hx
      obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hx
      exact mem_thickening_iff.mpr ⟨y, hy, hxy⟩
    refine ⟨?_, ?_⟩
    · have hleft := left_measure_le_of_levyProkhorovEDist_lt (μ := (μ₁.map Φ₁').map Subtype.val)
        (ν := (μ₂.map Φ₂').map Subtype.val) hε hB_im
      rw [Measure.map_apply continuous_subtype_val.measurable hB_im, hpre_eq,
        Measure.map_apply continuous_subtype_val.measurable isOpen_thickening.measurableSet]
        at hleft
      exact hleft.trans (add_le_add_left (measure_mono hth_sub) ε)
    · have hright := right_measure_le_of_levyProkhorovEDist_lt (μ := (μ₁.map Φ₁').map Subtype.val)
        (ν := (μ₂.map Φ₂').map Subtype.val) hε hB_im
      rw [Measure.map_apply continuous_subtype_val.measurable hB_im, hpre_eq,
        Measure.map_apply continuous_subtype_val.measurable isOpen_thickening.measurableSet]
        at hright
      exact hright.trans (add_le_add_left (measure_mono hth_sub) ε)
  refine le_trans (csInf_le (bddBelow_rghpfSet μ₁ f₁ ρ₁ μ₂ f₂ ρ₂)
    ⟨F ∘ Φ₁', F ∘ Φ₂', hIF.comp hI₁, hIF.comp hI₂, rfl⟩) ?_
  rw [hHaus, hAmb, hRoot]
  linarith

/-- Self-distance vanishes for `ghfDist`. -/
@[simp, grind =]
theorem ghfDist_self {X : Type u} {Z : Type w}
    [MetricSpace X] [CompactSpace X] [PseudoMetricSpace Z] (f : X → Z) :
    ghfDist f f = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_isometry_universalAmbientSpace X
  refine le_antisymm ?_ (ghfDist_nonneg f f)
  refine (csInf_le (bddBelow_ghfSet f f) ⟨ψ, ψ, hψ, hψ, rfl⟩).trans ?_
  simp

/-- Self-distance vanishes for `ghpDist`. -/
@[simp, grind =]
theorem ghpDist_self {X : Type u}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] (μ : Measure X) :
    ghpDist μ μ = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_isometry_universalAmbientSpace X
  refine le_antisymm ?_ (ghpDist_nonneg μ μ)
  refine (csInf_le (bddBelow_ghpSet μ μ) ⟨ψ, ψ, hψ, hψ, rfl⟩).trans ?_
  simp [levyProkhorovDist_self]

/-- Self-distance vanishes for `ghpfDist`. -/
@[simp, grind =]
theorem ghpfDist_self {X : Type u} {Z : Type w}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [PseudoMetricSpace Z]
    (μ : Measure X) (f : X → Z) : ghpfDist μ f μ f = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_isometry_universalAmbientSpace X
  refine le_antisymm ?_ (ghpfDist_nonneg μ f μ f)
  refine (csInf_le (bddBelow_ghpfSet μ f μ f) ⟨ψ, ψ, hψ, hψ, rfl⟩).trans ?_
  simp [levyProkhorovDist_self]

/-- Self-distance vanishes for `rghpfDist`. -/
@[simp, grind =]
theorem rghpfDist_self {X : Type u} {Z : Type w}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [PseudoMetricSpace Z]
    (μ : Measure X) (f : X → Z) (ρ : X) : rghpfDist μ f ρ μ f ρ = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_isometry_universalAmbientSpace X
  refine le_antisymm ?_ (rghpfDist_nonneg μ f ρ μ f ρ)
  refine (csInf_le (bddBelow_rghpfSet μ f ρ μ f ρ) ⟨ψ, ψ, hψ, hψ, rfl⟩).trans ?_
  simp [levyProkhorovDist_self]

/-- Symmetry of `ghfDist`. -/
theorem ghfDist_symm {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MetricSpace X₂] [PseudoMetricSpace Z]
    (f₁ : X₁ → Z) (f₂ : X₂ → Z) : ghfDist f₁ f₂ = ghfDist f₂ f₁ := by
  rw [ghfDist_def, ghfDist_def]
  congr 1
  ext r
  refine ⟨fun ⟨ψ₁, ψ₂, h₁, h₂, hr⟩ ↦ ⟨ψ₂, ψ₁, h₂, h₁, ?_⟩,
    fun ⟨ψ₂, ψ₁, h₂, h₁, hr⟩ ↦ ⟨ψ₁, ψ₂, h₁, h₂, ?_⟩⟩
  · rw [hausdorffDist_comm, ambientFuncDist_symm, hr]
  · rw [hausdorffDist_comm, ambientFuncDist_symm, hr]

/-- Symmetry of `ghpDist`. -/
theorem ghpDist_symm {X₁ : Type u} {X₂ : Type v}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) : ghpDist μ₁ μ₂ = ghpDist μ₂ μ₁ := by
  rw [ghpDist_def, ghpDist_def]
  congr 1
  ext r
  refine ⟨fun ⟨ψ₁, ψ₂, h₁, h₂, hr⟩ ↦ ⟨ψ₂, ψ₁, h₂, h₁, ?_⟩,
    fun ⟨ψ₂, ψ₁, h₂, h₁, hr⟩ ↦ ⟨ψ₁, ψ₂, h₁, h₂, ?_⟩⟩
  · rw [hausdorffDist_comm, levyProkhorovDist_comm, hr]
  · rw [hausdorffDist_comm, levyProkhorovDist_comm, hr]

/-- Symmetry of `ghpfDist`. -/
theorem ghpfDist_symm {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂] [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (μ₂ : Measure X₂) (f₂ : X₂ → Z) :
    ghpfDist μ₁ f₁ μ₂ f₂ = ghpfDist μ₂ f₂ μ₁ f₁ := by
  rw [ghpfDist_def, ghpfDist_def]
  congr 1
  ext r
  refine ⟨fun ⟨ψ₁, ψ₂, h₁, h₂, hr⟩ ↦ ⟨ψ₂, ψ₁, h₂, h₁, ?_⟩,
    fun ⟨ψ₂, ψ₁, h₂, h₁, hr⟩ ↦ ⟨ψ₁, ψ₂, h₁, h₂, ?_⟩⟩
  · rw [hausdorffDist_comm, levyProkhorovDist_comm, ambientFuncDist_symm, hr]
  · rw [hausdorffDist_comm, levyProkhorovDist_comm, ambientFuncDist_symm, hr]

/-- Symmetry of `rghpfDist`. -/
theorem rghpfDist_symm {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂] [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (ρ₁ : X₁)
    (μ₂ : Measure X₂) (f₂ : X₂ → Z) (ρ₂ : X₂) :
    rghpfDist μ₁ f₁ ρ₁ μ₂ f₂ ρ₂ = rghpfDist μ₂ f₂ ρ₂ μ₁ f₁ ρ₁ := by
  rw [rghpfDist_def, rghpfDist_def]
  congr 1
  ext r
  refine ⟨fun ⟨ψ₁, ψ₂, h₁, h₂, hr⟩ ↦ ⟨ψ₂, ψ₁, h₂, h₁, ?_⟩,
    fun ⟨ψ₂, ψ₁, h₂, h₁, hr⟩ ↦ ⟨ψ₁, ψ₂, h₁, h₂, ?_⟩⟩
  · rw [hausdorffDist_comm, levyProkhorovDist_comm, ambientFuncDist_symm, dist_comm, hr]
  · rw [hausdorffDist_comm, levyProkhorovDist_comm, ambientFuncDist_symm, dist_comm, hr]

/-- `ghDist X₁ X₂` is bounded above by `ghfDist f₁ f₂`. -/
theorem ghDist_le_ghfDist {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂] [PseudoMetricSpace Z]
    (f₁ : X₁ → Z) (f₂ : X₂ → Z) : ghDist X₁ X₂ ≤ ghfDist f₁ f₂ := by
  obtain ⟨ψ₁₀, h₁₀⟩ := exists_isometry_universalAmbientSpace X₁
  obtain ⟨ψ₂₀, h₂₀⟩ := exists_isometry_universalAmbientSpace X₂
  refine le_csInf ⟨_, ψ₁₀, ψ₂₀, h₁₀, h₂₀, rfl⟩ ?_
  rintro _ ⟨ψ₁, ψ₂, h₁, h₂, rfl⟩
  linarith [ghDist_le_hausdorffDist h₁ h₂, ambientFuncDist_nonneg ψ₁ ψ₂ f₁ f₂]

/-- `ghDist X₁ X₂` is bounded above by `ghpDist μ₁ μ₂`. -/
theorem ghDist_le_ghpDist {X₁ : Type u} {X₂ : Type v}
    [MetricSpace X₁] [CompactSpace X₁] [Nonempty X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [CompactSpace X₂] [Nonempty X₂] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) : ghDist X₁ X₂ ≤ ghpDist μ₁ μ₂ := by
  obtain ⟨ψ₁₀, h₁₀⟩ := exists_isometry_universalAmbientSpace X₁
  obtain ⟨ψ₂₀, h₂₀⟩ := exists_isometry_universalAmbientSpace X₂
  refine le_csInf ⟨_, ψ₁₀, ψ₂₀, h₁₀, h₂₀, rfl⟩ ?_
  rintro _ ⟨ψ₁, ψ₂, h₁, h₂, rfl⟩
  have hlp : 0 ≤ levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) := ENNReal.toReal_nonneg
  linarith [ghDist_le_hausdorffDist h₁ h₂]

/-- `ghfDist f₁ f₂` is bounded above by `ghpfDist μ₁ f₁ μ₂ f₂`. -/
theorem ghfDist_le_ghpfDist {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [CompactSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [CompactSpace X₂] [MeasurableSpace X₂] [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (μ₂ : Measure X₂) (f₂ : X₂ → Z) :
    ghfDist f₁ f₂ ≤ ghpfDist μ₁ f₁ μ₂ f₂ := by
  obtain ⟨ψ₁₀, h₁₀⟩ := exists_isometry_universalAmbientSpace X₁
  obtain ⟨ψ₂₀, h₂₀⟩ := exists_isometry_universalAmbientSpace X₂
  refine le_csInf ⟨_, ψ₁₀, ψ₂₀, h₁₀, h₂₀, rfl⟩ ?_
  rintro _ ⟨ψ₁, ψ₂, h₁, h₂, rfl⟩
  have hle : ghfDist f₁ f₂ ≤ hausdorffDist (range ψ₁) (range ψ₂) + ambientFuncDist ψ₁ ψ₂ f₁ f₂ :=
    csInf_le (bddBelow_ghfSet f₁ f₂) ⟨ψ₁, ψ₂, h₁, h₂, rfl⟩
  have hlp : 0 ≤ levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) := ENNReal.toReal_nonneg
  linarith

/-- `ghpDist μ₁ μ₂` is bounded above by `ghpfDist μ₁ f₁ μ₂ f₂`. -/
theorem ghpDist_le_ghpfDist {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [CompactSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [CompactSpace X₂] [MeasurableSpace X₂] [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (μ₂ : Measure X₂) (f₂ : X₂ → Z) :
    ghpDist μ₁ μ₂ ≤ ghpfDist μ₁ f₁ μ₂ f₂ := by
  obtain ⟨ψ₁₀, h₁₀⟩ := exists_isometry_universalAmbientSpace X₁
  obtain ⟨ψ₂₀, h₂₀⟩ := exists_isometry_universalAmbientSpace X₂
  refine le_csInf ⟨_, ψ₁₀, ψ₂₀, h₁₀, h₂₀, rfl⟩ ?_
  rintro _ ⟨ψ₁, ψ₂, h₁, h₂, rfl⟩
  have hle : ghpDist μ₁ μ₂ ≤
      hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) :=
    csInf_le (bddBelow_ghpSet μ₁ μ₂) ⟨ψ₁, ψ₂, h₁, h₂, rfl⟩
  linarith [ambientFuncDist_nonneg ψ₁ ψ₂ f₁ f₂]

/-- `ghpfDist μ₁ f₁ μ₂ f₂` is bounded above by `rghpfDist μ₁ f₁ ρ₁ μ₂ f₂ ρ₂`. -/
theorem ghpfDist_le_rghpfDist {X₁ : Type u} {X₂ : Type v} {Z : Type w}
    [MetricSpace X₁] [CompactSpace X₁] [MeasurableSpace X₁]
    [MetricSpace X₂] [CompactSpace X₂] [MeasurableSpace X₂] [PseudoMetricSpace Z]
    (μ₁ : Measure X₁) (f₁ : X₁ → Z) (ρ₁ : X₁)
    (μ₂ : Measure X₂) (f₂ : X₂ → Z) (ρ₂ : X₂) :
    ghpfDist μ₁ f₁ μ₂ f₂ ≤ rghpfDist μ₁ f₁ ρ₁ μ₂ f₂ ρ₂ := by
  obtain ⟨ψ₁₀, h₁₀⟩ := exists_isometry_universalAmbientSpace X₁
  obtain ⟨ψ₂₀, h₂₀⟩ := exists_isometry_universalAmbientSpace X₂
  refine le_csInf ⟨_, ψ₁₀, ψ₂₀, h₁₀, h₂₀, rfl⟩ ?_
  rintro _ ⟨ψ₁, ψ₂, h₁, h₂, rfl⟩
  have hle : ghpfDist μ₁ f₁ μ₂ f₂ ≤
      hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist (μ₁.map ψ₁) (μ₂.map ψ₂) +
        ambientFuncDist ψ₁ ψ₂ f₁ f₂ :=
    csInf_le (bddBelow_ghpfSet μ₁ f₁ μ₂ f₂) ⟨ψ₁, ψ₂, h₁, h₂, rfl⟩
  have hd : 0 ≤ dist (ψ₁ ρ₁) (ψ₂ ρ₂) := dist_nonneg
  linarith

/-- Sharpness witness: on the one-point space `Unit`, `ghfDist` between constant maps taking values
`z₁, z₂ : Z` equals `dist z₁ z₂` (whereas `ghDist Unit Unit = 0`). -/
theorem ghfDist_const_Unit_eq_dist {Z : Type w} [PseudoMetricSpace Z] (z₁ z₂ : Z) :
    ghfDist (fun _ : Unit ↦ z₁) (fun _ : Unit ↦ z₂) = dist z₁ z₂ := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ψ₀ : Unit → UniversalAmbientSpace := fun _ ↦ 0
    have hψ₀ : Isometry ψ₀ := Isometry.of_dist_eq fun _ _ ↦ by simp [ψ₀]
    refine (csInf_le (bddBelow_ghfSet _ _) ⟨ψ₀, ψ₀, hψ₀, hψ₀, rfl⟩).trans ?_
    rw [hausdorffDist_self_zero, zero_add]
    refine ambientFuncDist_le_of_isAmbientFuncApprox ⟨by linarith [(dist_nonneg : 0 ≤ dist z₁ z₂)],
      fun _ ↦ ⟨(), by simp [ψ₀]; linarith [(dist_nonneg : 0 ≤ dist z₁ z₂)], by linarith⟩,
      fun _ ↦ ⟨(), by simp [ψ₀]; linarith [(dist_nonneg : 0 ≤ dist z₁ z₂)],
        by rw [dist_comm]; linarith⟩⟩
  · obtain ⟨ψ₀, hψ₀⟩ := exists_isometry_universalAmbientSpace Unit
    refine le_csInf ⟨_, ψ₀, ψ₀, hψ₀, hψ₀, rfl⟩ ?_
    rintro _ ⟨ψ₁, ψ₂, _, _, rfl⟩
    have hle : dist z₁ z₂ ≤ ambientFuncDist ψ₁ ψ₂ (fun _ : Unit ↦ z₁) (fun _ : Unit ↦ z₂) := by
      refine le_csInf ⟨dist z₁ z₂ + 1 + dist (ψ₁ ()) (ψ₂ ()), by positivity,
        fun _ ↦ ⟨(), by linarith [(dist_nonneg : 0 ≤ dist z₁ z₂)],
          by linarith [(dist_nonneg : 0 ≤ dist (ψ₁ ()) (ψ₂ ()))]⟩,
        fun _ ↦ ⟨(), by rw [dist_comm]; linarith [(dist_nonneg : 0 ≤ dist z₁ z₂)],
          by rw [dist_comm]; linarith [(dist_nonneg : 0 ≤ dist (ψ₁ ()) (ψ₂ ()))]⟩⟩ ?_
      intro δ hδ
      obtain ⟨⟨⟩, _, hz⟩ := hδ.2.1 ()
      exact hz
    linarith [(hausdorffDist_nonneg : 0 ≤ hausdorffDist (range ψ₁) (range ψ₂))]

end SpatialProkhorovDistances

/-! ### Section 3: Countable-Cluster Product Distance `Δ^∞` -/

section CountableProductDist

/-- Dyadic weighted series `Δ^∞(d) = ∑' m : ℕ, (1 / 2) ^ (m + 1) * min (max (d m) 0) 1` metrizing
coordinatewise convergence to `0` across a countable sequence of nonnegative discrepancies `d m`. -/
def countableProductDist (d : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, ((1 / 2 : ℝ) ^ (m + 1)) * min (max (d m) 0) 1

/-- Definitional formula for `GromovHausdorff.countableProductDist`. -/
lemma countableProductDist_def (d : ℕ → ℝ) :
    countableProductDist d = ∑' m : ℕ, ((1 / 2 : ℝ) ^ (m + 1)) * min (max (d m) 0) 1 := by
  rfl

private lemma summable_countableProductTerm (d : ℕ → ℝ) :
    Summable (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ (m + 1)) * min (max (d m) 0) 1) := by
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity)
    (le_min (le_max_right _ _) zero_le_one))
    (fun m ↦ mul_le_of_le_one_right (by positivity) (min_le_right _ _)) ?_
  exact (summable_geometric_two.mul_right (1 / 2 : ℝ)).congr fun m ↦ by ring

/-- `countableProductDist d` is nonnegative for every `d : ℕ → ℝ`. -/
lemma countableProductDist_nonneg (d : ℕ → ℝ) : 0 ≤ countableProductDist d := by
  rw [countableProductDist_def]
  exact tsum_nonneg fun m ↦ mul_nonneg (by positivity) (le_min (le_max_right _ _) zero_le_one)

/-- `countableProductDist` of the zero sequence is `0`. -/
@[simp, grind =]
lemma countableProductDist_zero : countableProductDist (fun _ ↦ 0) = 0 := by
  simp [countableProductDist_def]

/-- `countableProductDist d` is bounded above by `1`. -/
lemma countableProductDist_le_one (d : ℕ → ℝ) : countableProductDist d ≤ 1 := by
  have hsum : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
    have hgeom : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1))
        = ∑' m : ℕ, (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) := tsum_congr fun m ↦ by ring
      _ = (∑' m : ℕ, (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) := tsum_mul_right
      _ = 1 := by rw [hgeom]; norm_num
  rw [← hsum, countableProductDist_def]
  exact (summable_countableProductTerm d).tsum_le_tsum
    (fun m ↦ mul_le_of_le_one_right (by positivity) (min_le_right _ _))
    ((summable_geometric_two.mul_right (1 / 2 : ℝ)).congr fun m ↦ by ring)

/-- Each truncated coordinate is controlled by `2 ^ (m + 1) * countableProductDist d`. -/
lemma min_le_two_pow_mul_countableProductDist (d : ℕ → ℝ) (m : ℕ) (hd : 0 ≤ d m) :
    min (d m) 1 ≤ (2 : ℝ) ^ (m + 1) * countableProductDist d := by
  have hle : ((1 / 2 : ℝ) ^ (m + 1)) * min (max (d m) 0) 1 ≤ countableProductDist d := by
    rw [countableProductDist_def]
    exact (summable_countableProductTerm d).le_tsum m fun k _ ↦
      mul_nonneg (by positivity) (le_min (le_max_right _ _) zero_le_one)
  rw [max_eq_left hd] at hle
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  calc min (d m) 1
      = (2 : ℝ) ^ (m + 1) * (((1 / 2 : ℝ) ^ (m + 1)) * min (d m) 1) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ (2 : ℝ) ^ (m + 1) * countableProductDist d :=
          mul_le_mul_of_nonneg_left hle hpow.le

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
      have h1 : Tendsto (g a) atTop (𝓝 0) := hg a (Finset.mem_insert_self a s)
      have h2 : Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) :=
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert ha, add_zero] using h1.add h2

/-- For sequences `d n : ℕ → ℝ` with `0 ≤ d n m`, `countableProductDist (d n) → 0` if and only if
`d n m → 0` for every coordinate `m : ℕ`. -/
theorem tendsto_countableProductDist_zero_iff {d : ℕ → ℕ → ℝ} (hd : ∀ n m, 0 ≤ d n m) :
    Tendsto (fun n ↦ countableProductDist (d n)) atTop (𝓝 0) ↔
      ∀ m : ℕ, Tendsto (fun n ↦ d n m) atTop (𝓝 0) := by
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    let η : ℝ := min (ε / 2) (1 / 2)
    have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
    obtain ⟨N, hN⟩ := h (η / (2 : ℝ) ^ (m + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hc := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (countableProductDist_nonneg (d n))] at hc
    have hpow_ne : ((2 : ℝ) ^ (m + 1)) ≠ 0 := by positivity
    have hm : min (d n m) 1 < η :=
      (min_le_two_pow_mul_countableProductDist (d n) m (hd n m)).trans_lt
        ((mul_lt_mul_of_pos_left hc (by positivity)).trans_eq
          (mul_div_cancel₀ η hpow_ne))
    have hlt1 : min (d n m) 1 < 1 := hm.trans_le ((min_le_right _ _).trans (by norm_num))
    have hdm_eq : min (d n m) 1 = d n m := min_eq_left_of_lt (lt_of_not_ge fun hge ↦
      hlt1.ne (min_eq_right hge))
    rw [hdm_eq] at hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd n m)]
    exact hm.trans_le ((min_le_left _ _).trans (half_le_self hε.le))
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 / 2 : ℝ) ^ K < ε / 2 :=
      exists_pow_lt_of_lt_one (half_pos hε) (by norm_num)
    have hfin : Tendsto (fun n ↦ ∑ m ∈ Finset.range K,
        ((1 / 2 : ℝ) ^ (m + 1)) * min (max (d n m) 0) 1) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero (Finset.range K) fun m _ ↦ ?_
      have hm0 : Tendsto (fun n ↦ min (max (d n m) 0) 1) atTop (𝓝 0) := by
        have hm1 := ((h m).max (tendsto_const_nhds (x := (0 : ℝ)))).min
          (tendsto_const_nhds (x := (1 : ℝ)))
        simpa using hm1
      simpa using hm0.const_mul ((1 / 2 : ℝ) ^ (m + 1))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (countableProductDist_nonneg (d n))]
    have hsplit := (summable_countableProductTerm (d n)).sum_add_tsum_nat_add K
    have htail : (∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + K + 1)) * min (max (d n (k + K)) 0) 1) ≤
        (1 / 2 : ℝ) ^ K := by
      have hgeomK : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K + 1)) = (1 / 2 : ℝ) ^ K := by
        have hgeom : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        calc (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K + 1))
            = ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ K * (1 / 2 : ℝ)) :=
                tsum_congr fun k ↦ by ring
          _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ K * (1 / 2 : ℝ)) := tsum_mul_right
          _ = (1 / 2 : ℝ) ^ K := by rw [hgeom]; ring
      rw [← hgeomK]
      exact (((summable_countableProductTerm (d n)).comp_injective
        (add_left_injective K)).tsum_le_tsum
        (fun k ↦ mul_le_of_le_one_right (by positivity) (min_le_right _ _))
        (((summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ K * (1 / 2 : ℝ)))).congr
          fun k ↦ by ring))
    have hhead : ∑ m ∈ Finset.range K, ((1 / 2 : ℝ) ^ (m + 1)) * min (max (d n m) 0) 1 < ε / 2 := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (by positivity) (le_min (le_max_right _ _) zero_le_one))] at h1
      exact h1
    rw [countableProductDist_def, ← hsplit]
    linarith

end CountableProductDist

end GromovHausdorff
