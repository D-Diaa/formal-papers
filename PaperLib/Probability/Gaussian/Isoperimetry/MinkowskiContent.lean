module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Thickening

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Topology.Instances.ENNReal

/-!
# Lower Minkowski Content, Isoperimetric Profile, and Cheeger Constant

This module (`PaperLib.Probability.Gaussian.Isoperimetry.MinkowskiContent`) defines the lower
Minkowski content, isoperimetric profile, Cheeger constant, and Cheeger sets for measures on
pseudo-extended metric spaces, together with half-space thickening identities and standard Gaussian
half-space evaluations on finite-dimensional real inner product spaces.

## Main definitions

- `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent`: the lower Minkowski content (outer
  Minkowski boundary measure) of a set with respect to a measure on a pseudo-extended metric space.
- `PaperLib.MeasureTheory.Measure.isoperimetricProfile`: the isoperimetric profile of a measure
  at real volume `v`.
- `PaperLib.MeasureTheory.Measure.cheegerConstant`: the Cheeger isoperimetric constant of a
  measure.
- `PaperLib.MeasureTheory.Measure.IsCheegerSet`: predicate asserting that a measurable set
  attains the Cheeger constant.

## Main results

- `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent_def`,
  `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent_empty`,
  `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent_univ`,
  `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent_smul_measure`,
  `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent_add_measure_ge`,
  `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent_vadd`,
  `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent_map_add_const`,
  `PaperLib.MeasureTheory.Isometry.lowerMinkowskiContent_map`,
  `PaperLib.MeasureTheory.Isometry.lowerMinkowskiContent_preimage`: structural, scaling,
  superadditivity, translation, and isometry properties of lower Minkowski content.
- `PaperLib.MeasureTheory.Measure.isoperimetricProfile_def`,
  `PaperLib.MeasureTheory.Measure.isoperimetricProfile_le`,
  `PaperLib.MeasureTheory.Measure.le_isoperimetricProfile`: upper and lower bound characterizations
  of the isoperimetric profile.
- `PaperLib.MeasureTheory.Measure.cheegerConstant_def`,
  `PaperLib.MeasureTheory.Measure.cheegerConstant_le_div`,
  `PaperLib.MeasureTheory.Measure.le_cheegerConstant_iff`,
  `PaperLib.MeasureTheory.Measure.cheegerConstant_eq_iInf_isoperimetricProfile`,
  `PaperLib.MeasureTheory.Isometry.cheegerConstant_map`,
  `PaperLib.MeasureTheory.Measure.isCheegerSet_def`,
  `PaperLib.MeasureTheory.Measure.isCheegerSet_iff`,
  `PaperLib.MeasureTheory.Measure.IsCheegerSet.cheegerRatio_eq`,
  `PaperLib.MeasureTheory.Isometry.isCheegerSet_preimage_iff`: Cheeger constant characterizations,
  profile infimum formula, and isometry invariance.
- `PaperLib.MeasureTheory.thickening_setOf_inner_lt`,
  `PaperLib.MeasureTheory.thickening_setOf_lt_inner`,
  `PaperLib.ProbabilityTheory.stdGaussian_setOf_inner_lt`,
  `PaperLib.ProbabilityTheory.stdGaussian_real_setOf_inner_lt`,
  `PaperLib.ProbabilityTheory.lowerMinkowskiContent_stdGaussian_setOf_inner_lt`,
  `PaperLib.ProbabilityTheory.lowerMinkowskiContent_stdGaussian_setOf_lt_inner`,
  `PaperLib.ProbabilityTheory.lowerMinkowskiContent_map_add_stdGaussian_setOf_inner_lt`,
  `PaperLib.ProbabilityTheory.lowerMinkowskiContent_map_add_stdGaussian_setOf_lt_inner`:
  half-space thickening identities and standard Gaussian half-space evaluations.
- `PaperLib.ProbabilityTheory.lowerMinkowskiContent_stdGaussian_euclidean_halfSpace_zero` and
  `lowerMinkowskiContent_stdGaussian_euclidean_halfSpace_union_rat_eq_top` (in
  `PaperLib.ProbabilityTheory`): benchmark Euclidean half-space witnesses and null-modification
  sensitivity.

## References

- Michel Ledoux, *The Concentration of Measure Phenomenon*, American Mathematical Society, 2005,
  doi:10.1090/surv/089.
- Vladimir I. Bogachev, *Measure Theory*, Springer, 2007,
  doi:10.1007/978-3-540-34514-5.
- Christer Borell, *The Brunn-Minkowski inequality in Gauss space*, Inventiones Mathematicae 30
  (1975), 207–216, doi:10.1007/bf01425510.
- D. Bakry and M. Ledoux, *Lévy-Gromov's isoperimetric inequality for an infinite dimensional
  diffusion generator*, Inventiones Mathematicae 123 (1996), 259–281,
  doi:10.1007/s002220050026.
- Marco Barchiesi, Alessio Brancolini, and Vesa Julin, *Sharp dimension free quantitative
  estimates for the Gaussian isoperimetric inequality*, The Annals of Probability 45 (2017),
  668–697, doi:10.1214/15-aop1072.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 1. Lower Minkowski Content -/

namespace Measure

section LowerMinkowskiContent

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]

/-- The **lower Minkowski content** (outer Minkowski boundary measure) of `A : Set E` with respect
to `μ : Measure E`, defined as `liminf_{ε → 0⁺} μ (Metric.thickening ε A \ A) / ENNReal.ofReal ε`.
-/
def lowerMinkowskiContent (μ : Measure E) (A : Set E) : ℝ≥0∞ :=
  Filter.liminf (fun ε : ℝ ↦ μ (Metric.thickening ε A \ A) / ENNReal.ofReal ε) (𝓝[>] 0)

/-- Definitional unfolding of `PaperLib.MeasureTheory.Measure.lowerMinkowskiContent`. -/
theorem lowerMinkowskiContent_def (μ : Measure E) (A : Set E) :
    lowerMinkowskiContent μ A = Filter.liminf
      (fun ε : ℝ ↦ μ (Metric.thickening ε A \ A) / ENNReal.ofReal ε) (𝓝[>] 0) := by rfl

/-- The empty set has zero lower Minkowski content. -/
@[simp] theorem lowerMinkowskiContent_empty (μ : Measure E) :
    lowerMinkowskiContent μ ∅ = 0 := by
  simp [lowerMinkowskiContent_def]

/-- The whole space has zero lower Minkowski content. -/
@[simp] theorem lowerMinkowskiContent_univ (μ : Measure E) :
    lowerMinkowskiContent μ Set.univ = 0 := by
  simp [lowerMinkowskiContent_def]

/-- Scaling a measure by a finite factor `c ≠ ⊤` scales its lower Minkowski content by `c`. -/
theorem lowerMinkowskiContent_smul_measure (μ : Measure E) {c : ℝ≥0∞} (hc : c ≠ ⊤) (A : Set E) :
    lowerMinkowskiContent (c • μ) A = c * lowerMinkowskiContent μ A := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [lowerMinkowskiContent_def]
  rw [lowerMinkowskiContent_def, lowerMinkowskiContent_def]
  have hfn : (fun ε : ℝ ↦ (c • μ) (Metric.thickening ε A \ A) / ENNReal.ofReal ε) =
      fun ε : ℝ ↦ c * (μ (Metric.thickening ε A \ A) / ENNReal.ofReal ε) := by
    funext ε; rw [smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      mul_left_comm]
  rw [hfn]
  exact (Monotone.map_liminf_of_continuousAt (fun _ _ h ↦ mul_le_mul_right h c) _
    (ENNReal.continuous_const_mul hc).continuousAt
    (by isBoundedDefault) (by isBoundedDefault)).symm

/-- Lower Minkowski content is superadditive in the measure:
`lowerMinkowskiContent μ₁ A + lowerMinkowskiContent μ₂ A ≤ lowerMinkowskiContent (μ₁ + μ₂) A`.
-/
theorem lowerMinkowskiContent_add_measure_ge (μ₁ μ₂ : Measure E) (A : Set E) :
    lowerMinkowskiContent μ₁ A + lowerMinkowskiContent μ₂ A ≤
      lowerMinkowskiContent (μ₁ + μ₂) A := by
  rw [lowerMinkowskiContent_def, lowerMinkowskiContent_def, lowerMinkowskiContent_def]
  have hfn : (fun ε : ℝ ↦ (μ₁ + μ₂) (Metric.thickening ε A \ A) / ENNReal.ofReal ε) =
      fun ε : ℝ ↦ μ₁ (Metric.thickening ε A \ A) / ENNReal.ofReal ε +
        μ₂ (Metric.thickening ε A \ A) / ENNReal.ofReal ε := by
    funext ε; rw [add_apply, ENNReal.add_div]
  rw [hfn]; exact ENNReal.le_liminf_add _ _

end LowerMinkowskiContent

end Measure

namespace Isometry

private theorem preimage_thickening {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (e : E ≃ᵢ F) (ε : ℝ) (A : Set F) :
    e ⁻¹' Metric.thickening ε A = Metric.thickening ε (e ⁻¹' A) := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_thickening_iff_exists_edist_lt]
  refine ⟨fun ⟨z, hz, hxz⟩ ↦ ⟨e.symm z, ?_, ?_⟩, fun ⟨y, hy, hxy⟩ ↦ ⟨e y, hy, ?_⟩⟩
  · simpa [Set.mem_preimage] using hz
  · rwa [← e.edist_eq, e.apply_symm_apply]
  · exact (e.edist_eq x y).symm ▸ hxy

private theorem image_thickening {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (e : E ≃ᵢ F) (ε : ℝ) (A : Set E) :
    e '' Metric.thickening ε A = Metric.thickening ε (e '' A) := by
  rw [Set.image_eq_preimage_of_inverse e.symm_apply_apply e.apply_symm_apply]
  exact preimage_thickening e.symm ε A

variable {E F : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoEMetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- Pulling a set back along a surjective isometry `e : E ≃ᵢ F` preserves lower Minkowski content
relative to the pushforward measure `μ.map e`. -/
theorem lowerMinkowskiContent_preimage (e : E ≃ᵢ F) (μ : Measure E) (A : Set F) :
    Measure.lowerMinkowskiContent μ (e ⁻¹' A) =
      Measure.lowerMinkowskiContent (μ.map e) A := by
  rw [Measure.lowerMinkowskiContent_def, Measure.lowerMinkowskiContent_def]
  congr 1; funext ε
  have hmeas : (μ.map e) (Metric.thickening ε A \ A) = μ (e ⁻¹' (Metric.thickening ε A \ A)) :=
    MeasurableEquiv.map_apply e.toHomeomorph.toMeasurableEquiv _
  rw [hmeas, Set.preimage_sdiff, preimage_thickening]

/-- Pushing forward a measure and a set along a surjective isometry `e : E ≃ᵢ F` preserves lower
Minkowski content. -/
theorem lowerMinkowskiContent_map (e : E ≃ᵢ F) (μ : Measure E) (A : Set E) :
    Measure.lowerMinkowskiContent (μ.map e) (e '' A) = Measure.lowerMinkowskiContent μ A := by
  rw [← lowerMinkowskiContent_preimage e μ (e '' A), Set.preimage_image_eq A e.injective]

end Isometry

namespace Measure

section Translation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Left-invariant measures have translation-invariant lower Minkowski content. -/
theorem lowerMinkowskiContent_vadd (μ : Measure E) [μ.IsAddLeftInvariant] (a : E) (A : Set E) :
    lowerMinkowskiContent μ (a +ᵥ A) = lowerMinkowskiContent μ A := by
  rw [lowerMinkowskiContent_def, lowerMinkowskiContent_def]
  congr 1; funext ε
  have hth : Metric.thickening ε (a +ᵥ A) = a +ᵥ Metric.thickening ε A := by
    have him := Isometry.image_thickening (IsometryEquiv.constVAdd a : E ≃ᵢ E) ε A
    change (a +ᵥ ·) '' Metric.thickening ε A = Metric.thickening ε ((a +ᵥ ·) '' A) at him
    simpa only [Set.image_vadd] using him.symm
  rw [hth, ← Set.vadd_set_sdiff, measure_vadd]

/-- Lower Minkowski content under a translated measure `(μ.map (· + a))` equals the content of the
preimage `(· + a) ⁻¹' A` under `μ`. -/
theorem lowerMinkowskiContent_map_add_const (μ : Measure E) (a : E) (A : Set E) :
    lowerMinkowskiContent (μ.map (· + a)) A = lowerMinkowskiContent μ ((· + a) ⁻¹' A) :=
  (Isometry.lowerMinkowskiContent_preimage (IsometryEquiv.addRight a) μ A).symm

end Translation

/-! ### 2. Isoperimetric Profile -/

section IsoperimetricProfile

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]

/-- The **isoperimetric profile** of `μ : Measure E` at volume `v : ℝ`, defined as the infimum of
`lowerMinkowskiContent μ A` over measurable sets `A` with `μ.real A = v`. -/
def isoperimetricProfile (μ : Measure E) (v : ℝ) : ℝ≥0∞ :=
  ⨅ (A : Set E) (_ : MeasurableSet A) (_ : μ.real A = v), lowerMinkowskiContent μ A

/-- Definitional unfolding of `PaperLib.MeasureTheory.Measure.isoperimetricProfile`. -/
theorem isoperimetricProfile_def (μ : Measure E) (v : ℝ) : isoperimetricProfile μ v =
    ⨅ (A : Set E) (_ : MeasurableSet A) (_ : μ.real A = v), lowerMinkowskiContent μ A := by rfl

/-- Any measurable set `A` with `μ.real A = v` bounds `isoperimetricProfile μ v` from above. -/
theorem isoperimetricProfile_le (μ : Measure E) {v : ℝ} {A : Set E} (hA : MeasurableSet A)
    (hv : μ.real A = v) : isoperimetricProfile μ v ≤ lowerMinkowskiContent μ A :=
  iInf₂_le_of_le A hA (iInf_le _ hv)

/-- Lower bound characterization of `PaperLib.MeasureTheory.Measure.isoperimetricProfile`. -/
theorem le_isoperimetricProfile (μ : Measure E) {v : ℝ} {c : ℝ≥0∞}
    (h : ∀ A : Set E, MeasurableSet A → μ.real A = v → c ≤ lowerMinkowskiContent μ A) :
    c ≤ isoperimetricProfile μ v := by
  simpa only [isoperimetricProfile_def, le_iInf_iff] using h

end IsoperimetricProfile

/-! ### 3. Cheeger Constant and Cheeger Sets -/

section Cheeger

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]

/-- The **Cheeger constant** of `μ : Measure E`, defined as the infimum over measurable sets `A`
with `0 < μ A < μ Set.univ` of `lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A)`. -/
def cheegerConstant (μ : Measure E) : ℝ≥0∞ :=
  ⨅ (A : Set E) (_ : MeasurableSet A) (_ : 0 < μ A) (_ : μ A < μ Set.univ),
    lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A)

/-- Definitional unfolding of `PaperLib.MeasureTheory.Measure.cheegerConstant`. -/
theorem cheegerConstant_def (μ : Measure E) : cheegerConstant μ =
    ⨅ (A : Set E) (_ : MeasurableSet A) (_ : 0 < μ A) (_ : μ A < μ Set.univ),
      lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A) := by rfl

/-- Any measurable set `A` with `0 < μ A < μ Set.univ` bounds `cheegerConstant μ` from above by
its Cheeger ratio. -/
theorem cheegerConstant_le_div (μ : Measure E) {A : Set E} (hAm : MeasurableSet A)
    (hA0 : 0 < μ A) (hA1 : μ A < μ Set.univ) :
    cheegerConstant μ ≤ lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A) :=
  iInf₂_le_of_le A hAm (iInf₂_le hA0 hA1)

/-- Lower-bound characterization of `PaperLib.MeasureTheory.Measure.cheegerConstant`. -/
theorem le_cheegerConstant_iff (μ : Measure E) {c : ℝ≥0∞} :
    c ≤ cheegerConstant μ ↔
      ∀ A : Set E, MeasurableSet A → 0 < μ A → μ A < μ Set.univ →
        c ≤ lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A) := by
  simp only [cheegerConstant_def, le_iInf_iff]

/-- For a probability measure `μ`, the Cheeger constant equals the infimum of
`isoperimetricProfile μ v / ENNReal.ofReal (min v (1 - v))` over `v ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem cheegerConstant_eq_iInf_isoperimetricProfile (μ : Measure E) [IsProbabilityMeasure μ] :
    cheegerConstant μ =
      ⨅ v ∈ Set.Ioo (0 : ℝ) 1, isoperimetricProfile μ v / ENNReal.ofReal (min v (1 - v)) := by
  have hmin_eq {A : Set E} (hA1 : μ A < μ Set.univ) :
      min (μ A) (μ Set.univ - μ A) = ENNReal.ofReal (min (μ.real A) (1 - μ.real A)) := by
    have hfin := hA1.ne_top
    rw [measure_univ, ENNReal.ofReal_min, ofReal_measureReal hfin,
      ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal hfin]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun v hv ↦ ?_
    have hd0 : ENNReal.ofReal (min v (1 - v)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_min hv.1 (sub_pos.mpr hv.2))).ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl ENNReal.ofReal_ne_top)]
    refine le_isoperimetricProfile μ fun A hAm hAv ↦ ?_
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl ENNReal.ofReal_ne_top)]
    have hA_eq : μ A = ENNReal.ofReal v := hAv ▸ (ofReal_measureReal (measure_ne_top μ A)).symm
    have hA1 : μ A < μ Set.univ := by rw [hA_eq, measure_univ, ENNReal.ofReal_lt_one]; exact hv.2
    simpa only [hmin_eq hA1, hAv] using
      cheegerConstant_le_div μ hAm (hA_eq ▸ ENNReal.ofReal_pos.mpr hv.1) hA1
  · rw [le_cheegerConstant_iff]
    intro A hAm hA0 hA1
    have hv_pos : 0 < μ.real A := ENNReal.toReal_pos hA0.ne' hA1.ne_top
    have hv_lt1 : μ.real A < 1 := by
      simpa only [measureReal_def, ENNReal.toReal_one] using
        ENNReal.toReal_strict_mono ENNReal.one_ne_top (by simpa only [measure_univ] using hA1)
    calc
      (⨅ v ∈ Set.Ioo (0 : ℝ) 1, isoperimetricProfile μ v / ENNReal.ofReal (min v (1 - v)))
          ≤ isoperimetricProfile μ (μ.real A) / ENNReal.ofReal (min (μ.real A) (1 - μ.real A)) :=
        iInf₂_le (μ.real A) ⟨hv_pos, hv_lt1⟩
      _ ≤ lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A) := by
        rw [hmin_eq hA1]; exact ENNReal.div_le_div_right (isoperimetricProfile_le μ hAm rfl) _

/-- Predicate asserting that `A : Set E` is a **Cheeger set** for `μ : Measure E`: it is
measurable, has `0 < μ A < μ Set.univ`, and attains the Cheeger constant `cheegerConstant μ`. -/
def IsCheegerSet (μ : Measure E) (A : Set E) : Prop :=
  MeasurableSet A ∧ 0 < μ A ∧ μ A < μ Set.univ ∧
    lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A) = cheegerConstant μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.Measure.IsCheegerSet`. -/
theorem isCheegerSet_def (μ : Measure E) (A : Set E) :
    IsCheegerSet μ A ↔ MeasurableSet A ∧ 0 < μ A ∧ μ A < μ Set.univ ∧
      lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A) = cheegerConstant μ := by rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.Measure.IsCheegerSet`. -/
@[grind =]
theorem isCheegerSet_iff {μ : Measure E} {A : Set E} :
    IsCheegerSet μ A ↔ MeasurableSet A ∧ 0 < μ A ∧ μ A < μ Set.univ ∧
      lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A) = cheegerConstant μ := by rfl

/-- A Cheeger set attains the Cheeger constant with its Cheeger ratio. -/
theorem IsCheegerSet.cheegerRatio_eq {μ : Measure E} {A : Set E} (h : IsCheegerSet μ A) :
    lowerMinkowskiContent μ A / min (μ A) (μ Set.univ - μ A) = cheegerConstant μ :=
  h.2.2.2

end Cheeger

end Measure

namespace Isometry

variable {E F : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoEMetricSpace F] [MeasurableSpace F] [BorelSpace F]

private lemma cheegerConstant_le_map (e : E ≃ᵢ F) (μ : Measure E) :
    Measure.cheegerConstant μ ≤ Measure.cheegerConstant (μ.map e) := by
  let em : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  have huniv : (μ.map e) Set.univ = μ Set.univ := by
    change (μ.map em) Set.univ = _; rw [MeasurableEquiv.map_apply, Set.preimage_univ]
  rw [Measure.le_cheegerConstant_iff]
  intro B hBm hB0 hB1
  have hmapB : (μ.map e) B = μ (e ⁻¹' B) := MeasurableEquiv.map_apply em B
  calc
    Measure.cheegerConstant μ
        ≤ Measure.lowerMinkowskiContent μ (e ⁻¹' B) /
            min (μ (e ⁻¹' B)) (μ Set.univ - μ (e ⁻¹' B)) :=
      Measure.cheegerConstant_le_div μ (hBm.preimage e.continuous.measurable)
        (hmapB ▸ hB0) (hmapB ▸ huniv ▸ hB1)
    _ = Measure.lowerMinkowskiContent (μ.map e) B /
          min ((μ.map e) B) ((μ.map e) Set.univ - (μ.map e) B) := by
      rw [lowerMinkowskiContent_preimage e μ B, hmapB, huniv]

/-- The Cheeger constant is invariant under pushing forward along a surjective isometry
`e : E ≃ᵢ F`. -/
theorem cheegerConstant_map (e : E ≃ᵢ F) (μ : Measure E) :
    Measure.cheegerConstant (μ.map e) = Measure.cheegerConstant μ := by
  refine le_antisymm ?_ (cheegerConstant_le_map e μ)
  have hle := cheegerConstant_le_map e.symm (μ.map e)
  rwa [show (μ.map e).map e.symm = μ from
    by simpa using e.toHomeomorph.toMeasurableEquiv.map_symm_map (μ := μ)] at hle

/-- Preimage under a surjective isometry `e : E ≃ᵢ F` preserves Cheeger sets between `μ.map e`
and `μ`. -/
theorem isCheegerSet_preimage_iff (e : E ≃ᵢ F) (μ : Measure E) (A : Set F) :
    Measure.IsCheegerSet μ (e ⁻¹' A) ↔ Measure.IsCheegerSet (μ.map e) A := by
  let em : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  have hmapA : (μ.map e) A = μ (e ⁻¹' A) := MeasurableEquiv.map_apply em A
  have huniv : (μ.map e) Set.univ = μ Set.univ := by
    change (μ.map em) Set.univ = _; rw [MeasurableEquiv.map_apply, Set.preimage_univ]
  simp only [Measure.isCheegerSet_iff, show MeasurableSet (e ⁻¹' A) ↔ MeasurableSet A from
    em.measurableSet_preimage, hmapA, huniv, lowerMinkowskiContent_preimage e μ A,
    cheegerConstant_map e μ]

end Isometry

/-! ### 4. Half-Space Thickenings -/

section HalfSpaceThickening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open `ε`-thickening of the open half-space `{x : E | ⟪x, ν⟫_ℝ < c}` (with `‖ν‖ = 1` and
`0 < ε`) is `{x : E | ⟪x, ν⟫_ℝ < c + ε}`. -/
theorem thickening_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Metric.thickening ε {x : E | ⟪x, ν⟫_ℝ < c} = {x : E | ⟪x, ν⟫_ℝ < c + ε} := by
  ext x; simp only [Metric.mem_thickening_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨z, hz, hxz⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hcs : ⟪x - z, ν⟫_ℝ ≤ ‖x - z‖ * ‖ν‖ := real_inner_le_norm (x - z) ν
    rw [hν, mul_one, ← dist_eq_norm] at hcs
    have hsub : ⟪x, ν⟫_ℝ - ⟪z, ν⟫_ℝ = ⟪x - z, ν⟫_ℝ := (inner_sub_left x z ν).symm
    linarith
  · by_cases hxc : ⟪x, ν⟫_ℝ < c
    · exact ⟨x, hxc, by simpa only [dist_self] using hε⟩
    · let t : ℝ := (⟪x, ν⟫_ℝ - c + ε) / 2
      have ht_pos : 0 < t := by dsimp [t]; linarith [not_lt.mp hxc]
      refine ⟨x - t • ν, ?_, ?_⟩
      · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
        dsimp [t]; linarith
      · rw [dist_eq_norm, show x - (x - t • ν) = t • ν by abel, norm_smul, hν, mul_one,
          Real.norm_of_nonneg ht_pos.le]
        dsimp [t]; linarith

/-- The open `ε`-thickening of the open half-space `{x : E | c < ⟪x, ν⟫_ℝ}` (with `‖ν‖ = 1` and
`0 < ε`) is `{x : E | c - ε < ⟪x, ν⟫_ℝ}`. -/
theorem thickening_setOf_lt_inner {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Metric.thickening ε {x : E | c < ⟪x, ν⟫_ℝ} = {x : E | c - ε < ⟪x, ν⟫_ℝ} := by
  rw [show {x : E | c < ⟪x, ν⟫_ℝ} = {x : E | ⟪x, -ν⟫_ℝ < -c} from
      by ext x; simp only [Set.mem_ofPred_eq, inner_neg_right, neg_lt_neg_iff],
    show {x : E | c - ε < ⟪x, ν⟫_ℝ} = {x : E | ⟪x, -ν⟫_ℝ < -c + ε} from by
      ext x; simp only [Set.mem_ofPred_eq, inner_neg_right]; constructor <;> intro h <;> linarith]
  exact thickening_setOf_inner_lt (by simpa only [norm_neg] using hν) (-c) hε

end HalfSpaceThickening

end PaperLib.MeasureTheory

/-! ### 5. Standard Gaussian Half-Space Evaluations and Benchmark Witnesses -/

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory PaperLib.MeasureTheory.Measure PaperLib.MeasureTheory.Isometry

section StandardGaussianHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_inner_stdGaussian {ν : E} (hν : ‖ν‖ = 1) :
    (stdGaussian E).map (fun x : E ↦ ⟪x, ν⟫_ℝ) = gaussianReal 0 1 := by
  let L : StrongDual ℝ E := innerSL ℝ ν
  have hL_apply : (fun x : E ↦ ⟪x, ν⟫_ℝ) = L :=
    funext fun x ↦ by simpa [L, innerSL_apply_apply] using real_inner_comm ν x
  have hnorm : ‖L‖ = 1 := by simpa [L] using (innerSL_apply_norm (𝕜 := ℝ) ν).trans hν
  rw [hL_apply, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, hnorm, one_pow, Real.toNNReal_one]

/-- The standard Gaussian measure of an open half-space `{x : E | ⟪x, ν⟫_ℝ < c}` (`‖ν‖ = 1`)
equals `ENNReal.ofReal (cdf (gaussianReal 0 1) c)`. -/
theorem stdGaussian_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    stdGaussian E {x : E | ⟪x, ν⟫_ℝ < c} = ENNReal.ofReal (cdf (gaussianReal 0 1) c) := by
  have hmeas : Measurable (fun x : E ↦ ⟪x, ν⟫_ℝ) := by fun_prop
  rw [show {x : E | ⟪x, ν⟫_ℝ < c} = (fun x : E ↦ ⟪x, ν⟫_ℝ) ⁻¹' Set.Iio c from rfl,
    ← MeasureTheory.Measure.map_apply hmeas measurableSet_Iio, map_inner_stdGaussian hν,
    ofReal_cdf (gaussianReal 0 1) c]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine le_antisymm (measure_mono Set.Iio_subset_Iic_self) ?_
  rw [← Set.Iio_union_right]
  simpa only [measure_singleton, add_zero] using
    measure_union_le (μ := gaussianReal 0 1) (Set.Iio c) {c}

/-- The real-valued standard Gaussian probability of `{x : E | ⟪x, ν⟫_ℝ < c}` (`‖ν‖ = 1`)
equals `cdf (gaussianReal 0 1) c`. -/
theorem stdGaussian_real_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    (stdGaussian E).real {x : E | ⟪x, ν⟫_ℝ < c} = cdf (gaussianReal 0 1) c := by
  rw [MeasureTheory.Measure.real_def, stdGaussian_setOf_inner_lt hν c,
    ENNReal.toReal_ofReal (cdf_nonneg _ c)]

/-- The lower Minkowski content of an open half-space `{x : E | ⟪x, ν⟫_ℝ < c}` (`‖ν‖ = 1`) under
`stdGaussian E` equals `ENNReal.ofReal (gaussianPDFReal 0 1 c)`. -/
theorem lowerMinkowskiContent_stdGaussian_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    lowerMinkowskiContent (stdGaussian E) {x : E | ⟪x, ν⟫_ℝ < c} =
      ENNReal.ofReal (gaussianPDFReal 0 1 c) := by
  rw [lowerMinkowskiContent_def]
  have hd : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 c) (c + 0) := by
    simpa only [add_zero] using TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero c
  have hslope : Filter.Tendsto (slope (fun ε : ℝ ↦ cdf (gaussianReal 0 1) (c + ε)) 0)
      (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 c)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1
      (by simpa [Function.comp_def] using
        (hd.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add c)).hasDerivWithinAt)
  refine Filter.Tendsto.liminf_eq ((ENNReal.tendsto_ofReal hslope).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hdiff : Metric.thickening ε {x : E | ⟪x, ν⟫_ℝ < c} \ {x : E | ⟪x, ν⟫_ℝ < c} =
      (fun x : E ↦ ⟪x, ν⟫_ℝ) ⁻¹' Set.Ico c (c + ε) := by
    rw [PaperLib.MeasureTheory.thickening_setOf_inner_lt hν c hε]
    ext x; simp [Set.mem_Ico, and_comm, not_lt]
  have hreal : (gaussianReal 0 1).real (Set.Ico c (c + ε)) =
      cdf (gaussianReal 0 1) (c + ε) - cdf (gaussianReal 0 1) c := by
    simpa using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (le_add_of_nonneg_right hε.le) Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self
  rw [hdiff, ← MeasureTheory.Measure.map_apply (by fun_prop) measurableSet_Ico,
    map_inner_stdGaussian hν, ← ofReal_measureReal (measure_ne_top (gaussianReal 0 1) _), hreal,
    ← ENNReal.ofReal_div_of_pos hε, slope_def_field, sub_zero, add_zero]

/-- The lower Minkowski content of an open half-space `{x : E | c < ⟪x, ν⟫_ℝ}` (`‖ν‖ = 1`) under
`stdGaussian E` equals `ENNReal.ofReal (gaussianPDFReal 0 1 c)`. -/
theorem lowerMinkowskiContent_stdGaussian_setOf_lt_inner {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    lowerMinkowskiContent (stdGaussian E) {x : E | c < ⟪x, ν⟫_ℝ} =
      ENNReal.ofReal (gaussianPDFReal 0 1 c) := by
  let e : E ≃ᵢ E := (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
  have he_map : (stdGaussian E).map e = stdGaussian E := stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  rw [show {x : E | c < ⟪x, ν⟫_ℝ} = e ⁻¹' {x : E | ⟪x, ν⟫_ℝ < -c} from
      by ext x; simp [e, inner_neg_left, neg_lt_neg_iff],
    PaperLib.MeasureTheory.Isometry.lowerMinkowskiContent_preimage e (stdGaussian E), he_map,
    lowerMinkowskiContent_stdGaussian_setOf_inner_lt hν (-c),
    TauCeti.Probability.gaussianPDFReal_zero_neg]

/-- Under a translated standard Gaussian `(stdGaussian E).map (· + a)`, the lower Minkowski content
of `{x : E | ⟪x, ν⟫_ℝ < c}` (`‖ν‖ = 1`) equals
`ENNReal.ofReal (gaussianPDFReal 0 1 (c - ⟪a, ν⟫_ℝ))`. -/
theorem lowerMinkowskiContent_map_add_stdGaussian_setOf_inner_lt
    (a : E) {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    lowerMinkowskiContent ((stdGaussian E).map (· + a)) {x : E | ⟪x, ν⟫_ℝ < c} =
      ENNReal.ofReal (gaussianPDFReal 0 1 (c - ⟪a, ν⟫_ℝ)) := by
  rw [lowerMinkowskiContent_map_add_const,
    show (· + a) ⁻¹' {x : E | ⟪x, ν⟫_ℝ < c} = {x : E | ⟪x, ν⟫_ℝ < c - ⟪a, ν⟫_ℝ} from by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, inner_add_left, lt_sub_iff_add_lt],
    lowerMinkowskiContent_stdGaussian_setOf_inner_lt hν]

/-- Under a translated standard Gaussian `(stdGaussian E).map (· + a)`, the lower Minkowski content
of `{x : E | c < ⟪x, ν⟫_ℝ}` (`‖ν‖ = 1`) equals
`ENNReal.ofReal (gaussianPDFReal 0 1 (c - ⟪a, ν⟫_ℝ))`. -/
theorem lowerMinkowskiContent_map_add_stdGaussian_setOf_lt_inner
    (a : E) {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    lowerMinkowskiContent ((stdGaussian E).map (· + a)) {x : E | c < ⟪x, ν⟫_ℝ} =
      ENNReal.ofReal (gaussianPDFReal 0 1 (c - ⟪a, ν⟫_ℝ)) := by
  rw [lowerMinkowskiContent_map_add_const,
    show (· + a) ⁻¹' {x : E | c < ⟪x, ν⟫_ℝ} = {x : E | c - ⟪a, ν⟫_ℝ < ⟪x, ν⟫_ℝ} from by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, inner_add_left, sub_lt_iff_lt_add],
    lowerMinkowskiContent_stdGaussian_setOf_lt_inner hν]

end StandardGaussianHalfSpace

/-! ### 6. Benchmark Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

private lemma norm_euclideanSingle_zero : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℝ)).1 0

private lemma inner_euclideanSingle_zero (x : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ = x 0 := by
  simpa using EuclideanSpace.inner_single_right (0 : Fin 1) (1 : ℝ) x

/-- **Positive witness**: on `EuclideanSpace ℝ (Fin 1)`, the half-space `{x | x 0 < 0}` has finite
positive standard Gaussian lower Minkowski content equal to
`ENNReal.ofReal (gaussianPDFReal 0 1 0)`. -/
theorem lowerMinkowskiContent_stdGaussian_euclidean_halfSpace_zero :
    lowerMinkowskiContent (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        {x : EuclideanSpace ℝ (Fin 1) | x 0 < 0} =
      ENNReal.ofReal (gaussianPDFReal 0 1 0) ∧
      lowerMinkowskiContent (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        {x : EuclideanSpace ℝ (Fin 1) | x 0 < 0} ≠ ⊤ := by
  rw [show {x : EuclideanSpace ℝ (Fin 1) | x 0 < 0} =
      {x | ⟪x, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ < 0} from
    Set.ext fun x ↦ by simp [inner_euclideanSingle_zero],
    lowerMinkowskiContent_stdGaussian_setOf_inner_lt norm_euclideanSingle_zero 0]
  exact ⟨rfl, ENNReal.ofReal_ne_top⟩

/-- **Negative witness (null-modification sensitivity)**: on `EuclideanSpace ℝ (Fin 1)`, adding the
dense `stdGaussian`-null set `{x | ∃ q : ℚ, x 0 = q}` to the half-space `{x | x 0 < 0}` gives a
measurable set agreeing almost everywhere with `{x | x 0 < 0}` whose lower Minkowski content
jumps to `⊤`. -/
theorem lowerMinkowskiContent_stdGaussian_euclidean_halfSpace_union_rat_eq_top :
    MeasurableSet ({x : EuclideanSpace ℝ (Fin 1) | x 0 < 0} ∪
        {x : EuclideanSpace ℝ (Fin 1) | ∃ q : ℚ, x 0 = q}) ∧
      ({x : EuclideanSpace ℝ (Fin 1) | x 0 < 0} ∪
          {x : EuclideanSpace ℝ (Fin 1) | ∃ q : ℚ, x 0 = q} =ᵐ[
            stdGaussian (EuclideanSpace ℝ (Fin 1))]
        {x : EuclideanSpace ℝ (Fin 1) | x 0 < 0}) ∧
      lowerMinkowskiContent (stdGaussian (EuclideanSpace ℝ (Fin 1)))
          ({x : EuclideanSpace ℝ (Fin 1) | x 0 < 0} ∪
            {x : EuclideanSpace ℝ (Fin 1) | ∃ q : ℚ, x 0 = q}) = ⊤ := by
  let E₁ := EuclideanSpace ℝ (Fin 1); let γ := stdGaussian E₁
  let H : Set E₁ := {x | x 0 < 0}; let Q : Set E₁ := {x | ∃ q : ℚ, x 0 = q}
  have hcoord : Measurable (fun x : E₁ ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hQ_eq : Q = ⋃ q : ℚ, (fun x : E₁ ↦ x 0) ⁻¹' {(q : ℝ)} := by ext x; simp [Q]
  have hQ_meas : MeasurableSet Q :=
    hQ_eq ▸ MeasurableSet.iUnion fun q ↦ (measurableSet_singleton _).preimage hcoord
  have hmap : γ.map (fun x : E₁ ↦ x 0) = gaussianReal 0 1 := by
    rw [show (fun x : E₁ ↦ x 0) = fun x ↦ ⟪x, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ from
      funext fun x ↦ (inner_euclideanSingle_zero x).symm]
    exact map_inner_stdGaussian norm_euclideanSingle_zero
  have hQ_null : γ Q = 0 := hQ_eq ▸ measure_iUnion_null fun q ↦ by
    rw [← MeasureTheory.Measure.map_apply hcoord (measurableSet_singleton _), hmap]
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton (q : ℝ)
  have hthick : ∀ ε : ℝ, 0 < ε → Metric.thickening ε (H ∪ Q) = Set.univ := fun ε hε ↦
    Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨q, hqx, hqx'⟩ := exists_rat_btwn (lt_add_of_pos_right (x 0) hε)
      let z : E₁ := (q : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      refine Metric.mem_thickening_iff.mpr ⟨z, Or.inr ⟨q, by simp [z]⟩, ?_⟩
      have hdiff : x - z = (x 0 - (q : ℝ)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        refine PiLp.ext fun i ↦ ?_; fin_cases i
        change x 0 - z 0 = ((x 0 - (q : ℝ)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
        simp [z]
      rw [dist_eq_norm, hdiff, norm_smul, norm_euclideanSingle_zero, mul_one, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hqx)]
      linarith
  have hcompl : (1 / 2 : ℝ≥0∞) ≤ γ (H ∪ Q)ᶜ := by
    have hB : {x : E₁ | 0 < x 0} ⊆ (H ∪ Q)ᶜ ∪ Q := fun x hx ↦ by
      by_cases hxQ : x ∈ Q
      · exact Or.inr hxQ
      · exact Or.inl <| fun h ↦ h.elim
          (fun hxH ↦ absurd (Set.mem_ofPred_eq.mp hxH) (not_lt.mpr hx.le)) hxQ
    calc
      (1 / 2 : ℝ≥0∞) = γ {x : E₁ | 0 < x 0} := by
        rw [show {x : E₁ | 0 < x 0} = (fun x : E₁ ↦ x 0) ⁻¹' Set.Ioi 0 from rfl,
          ← MeasureTheory.Measure.map_apply hcoord measurableSet_Ioi, hmap,
          ← ofReal_measureReal (measure_ne_top (gaussianReal 0 1) _),
          TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 0, sub_zero,
          zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
          show (1 / 2 : ℝ) = 2⁻¹ from one_div 2, ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat, ← one_div]
      _ ≤ γ ((H ∪ Q)ᶜ ∪ Q) := measure_mono hB
      _ ≤ γ (H ∪ Q)ᶜ + γ Q := measure_union_le _ _
      _ = γ (H ∪ Q)ᶜ := by rw [hQ_null, add_zero]
  have hMink : lowerMinkowskiContent γ (H ∪ Q) = ⊤ := by
    rw [lowerMinkowskiContent_def]
    have hlow : Filter.Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ≥0∞) / ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 ⊤) := by
      convert ENNReal.Tendsto.const_div (a := (1 / 2 : ℝ≥0∞))
        ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).mono_left nhdsWithin_le_nhds)
        (Or.inl ENNReal.zero_ne_top)
      rw [ENNReal.div_zero (by norm_num)]
    refine top_unique (hlow.liminf_eq ▸ liminf_le_liminf ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hthick ε hε, ← Set.compl_eq_univ_sdiff]
    exact ENNReal.div_le_div_right hcompl _
  exact ⟨(measurableSet_lt hcoord measurable_const).union hQ_meas,
    union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 hQ_null), hMink⟩

end Witnesses

end PaperLib.ProbabilityTheory
