module

public import PaperLib.Statistics.OptimalDesign.KieferWolfowitz
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Compactness.Compact

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# General Measure-Valued $D$- and $G$-Optimal Designs and Kiefer–Wolfowitz Equivalence

Extends `PaperLib.Statistics.OptimalDesign.KieferWolfowitz` with discrete support saturation,
locally $c$- and $G$-optimal discrete designs (`IsLocallyCOptimal`, `IsLocallyGOptimal`) and
$D$- and $G$-equivalence, and Borel probability-measure Fisher information (`designInfoMatrix`)
with measure-valued Kiefer–Wolfowitz equivalence, uniqueness, and existence on compact spaces.

## Main declarations

* `ProbabilityTheory.isLocallyDOptimal_support_quadForm_eq_card`, `IsLocallyCOptimal*`,
  `IsLocallyGOptimal*`, `iSup_quadForm_ge_card`, `isLocallyDOptimal_iff_isLocallyGOptimal`.
* `ProbabilityTheory.designInfoMatrix*`, `integrable_elemInfoMatrix_of_continuous`,
  `trace_mul_designInfoMatrix`, `sum_quadForm_inv_designInfoMatrix_eq_card`.
* `ProbabilityTheory.IsDOptimalMeasure*`, `IsGOptimalMeasure*`, `isDOptimalMeasure_*`,
  `isDOptimalMeasure_iff_isGOptimalMeasure`, `exists_isDOptimalMeasure_of_compact`, witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Discrete Support-Point Equality, $c$-Optimality, and $G$-Optimality -/

section DiscreteCG

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every support point `x ∈ ξ_star.support` of a locally $D$-optimal discrete design satisfies
`f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x) = |ι|`. -/
theorem isLocallyDOptimal_support_quadForm_eq_card {f : X → ι → ℝ} {ξ_star : DiscreteDesign X}
    (hopt : IsLocallyDOptimal f ξ_star) :
    ∀ x ∈ ξ_star.support, f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x) = Fintype.card ι := by
  have hpos := ((isLocallyDOptimal_iff f ξ_star).mp hopt).1
  have hle := (isLocallyDOptimal_iff_quadForm_le_card f hpos).mp hopt
  have hzero : ∑ x ∈ ξ_star.support,
      ξ_star x * ((Fintype.card ι : ℝ) - f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ξ_star.sum_support_eq_one,
      one_mul, sum_quadForm_inv_infoMatrix_eq_card f ξ_star hpos, sub_self]
  intro x hx
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (ξ_star.apply_nonneg y)
    (sub_nonneg.mpr (hle y))).mp hzero x hx
  exact (mul_eq_zero.mp h0).elim (absurd · (ξ_star.apply_pos_of_mem_support hx).ne')
    (fun hd ↦ by linarith)

/-- A discrete design `ξ_star` is locally $c$-optimal for `c : ι → ℝ` and `f : X → ι → ℝ`. -/
def IsLocallyCOptimal (c : ι → ℝ) (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) : Prop :=
  (infoMatrix f ξ_star).PosDef ∧ ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
    c ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ c) ≤ c ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ c)

theorem isLocallyCOptimal_def (c : ι → ℝ) (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsLocallyCOptimal c f ξ_star = ((infoMatrix f ξ_star).PosDef ∧ ∀ ξ : DiscreteDesign X,
      (infoMatrix f ξ).PosDef → c ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ c) ≤
        c ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ c)) := by rfl

@[simp, grind =] theorem isLocallyCOptimal_iff (c : ι → ℝ) (f : X → ι → ℝ)
    (ξ_star : DiscreteDesign X) : IsLocallyCOptimal c f ξ_star ↔ (infoMatrix f ξ_star).PosDef ∧
      ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef → c ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ c) ≤
        c ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ c) := by rfl

/-- A discrete design `ξ_star` is locally $G$-optimal for `f : X → ι → ℝ`. -/
def IsLocallyGOptimal (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) : Prop :=
  (infoMatrix f ξ_star).PosDef ∧
    BddAbove (Set.range fun x : X ↦ f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x)) ∧
    ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      BddAbove (Set.range fun y : X ↦ f y ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f y)) →
      (⨆ x : X, f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x)) ≤
        ⨆ y : X, f y ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f y)

theorem isLocallyGOptimal_def (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsLocallyGOptimal f ξ_star = ((infoMatrix f ξ_star).PosDef ∧ BddAbove (Set.range fun x : X ↦
      f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x)) ∧ ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      BddAbove (Set.range fun y : X ↦ f y ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f y)) →
      (⨆ x : X, f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x)) ≤
        ⨆ y : X, f y ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f y)) := by rfl

@[simp, grind =] theorem isLocallyGOptimal_iff (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsLocallyGOptimal f ξ_star ↔ (infoMatrix f ξ_star).PosDef ∧ BddAbove (Set.range fun x : X ↦
      f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x)) ∧ ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      BddAbove (Set.range fun y : X ↦ f y ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f y)) →
      (⨆ x : X, f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x)) ≤
        ⨆ y : X, f y ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f y) := by rfl

/-- For any discrete design `ξ` with positive-definite information and bounded directional
variance, `|ι| ≤ ⨆ x, f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x)`. -/
theorem iSup_quadForm_ge_card (f : X → ι → ℝ) (ξ : DiscreteDesign X)
    (hpos : (infoMatrix f ξ).PosDef)
    (hbdd : BddAbove (Set.range fun x : X ↦ f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x))) :
    (Fintype.card ι : ℝ) ≤ ⨆ x : X, f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x) := by
  have hle := Finset.sum_le_sum fun x (_ : x ∈ ξ.support) ↦
    mul_le_mul_of_nonneg_left (le_ciSup hbdd x) (ξ.apply_nonneg x)
  rwa [sum_quadForm_inv_infoMatrix_eq_card f ξ hpos, ← Finset.sum_mul,
    ξ.sum_support_eq_one, one_mul] at hle

/-- Every locally $D$-optimal discrete design on any space `X` is locally $G$-optimal. -/
theorem IsLocallyDOptimal.isLocallyGOptimal {f : X → ι → ℝ} {ξ_star : DiscreteDesign X}
    (hopt : IsLocallyDOptimal f ξ_star) : IsLocallyGOptimal f ξ_star := by
  have hpos := ((isLocallyDOptimal_iff f ξ_star).mp hopt).1
  have hle := (isLocallyDOptimal_iff_quadForm_le_card f hpos).mp hopt
  obtain ⟨x₀, _⟩ := ξ_star.support_nonempty; have : Nonempty X := ⟨x₀⟩
  exact ⟨hpos, ⟨Fintype.card ι, Set.forall_mem_range.mpr hle⟩,
    fun ξ hξ hbdd_ξ ↦ (ciSup_le hle).trans (iSup_quadForm_ge_card f ξ hξ hbdd_ξ)⟩

/-- **Kiefer–Wolfowitz $D$- and $G$-equivalence** on nonempty compact design spaces. -/
theorem isLocallyDOptimal_iff_isLocallyGOptimal [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : X → ι → ℝ) (hf : Continuous f) (ξ_star : DiscreteDesign X) :
    IsLocallyDOptimal f ξ_star ↔ IsLocallyGOptimal f ξ_star := by
  refine ⟨IsLocallyDOptimal.isLocallyGOptimal, fun hg ↦ ?_⟩
  obtain ⟨hpos, hbdd, hmin⟩ := (isLocallyGOptimal_iff f ξ_star).mp hg
  obtain ⟨ξ_D, hD⟩ := exists_isLocallyDOptimal_of_compact f hf <| eq_top_iff.mpr <|
    ((infoMatrix_posDef_iff_span_eq_top f ξ_star).mp hpos) ▸
      Submodule.span_mono (Set.image_subset_range f _)
  have hD_pos := ((isLocallyDOptimal_iff f ξ_D).mp hD).1
  have hD_le := (isLocallyDOptimal_iff_quadForm_le_card f hD_pos).mp hD
  have hsup := (hmin ξ_D hD_pos ⟨Fintype.card ι, Set.forall_mem_range.mpr hD_le⟩).trans
    (ciSup_le hD_le)
  exact (isLocallyDOptimal_iff_quadForm_le_card f hpos).mpr fun x ↦ (le_ciSup hbdd x).trans hsup

end DiscreteCG

/-! ### 2. Borel Probability-Measure Information Matrices and Kiefer–Wolfowitz Equivalence -/

section MeasureKieferWolfowitz

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def matrixQuadFormCLM (v : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨⟨⟨fun A ↦ v ⬝ᵥ (A *ᵥ v), fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]⟩,
    fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]⟩,
    by change Continuous fun A : Matrix ι ι ℝ ↦ ∑ i, v i * ∑ j, A i j * v j; fun_prop⟩

private noncomputable def matrixTraceMulCLM (A : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨⟨⟨fun B ↦ Matrix.trace (A * B), fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]⟩,
    fun _ _ ↦ by simp [Matrix.trace_smul]⟩,
    by change Continuous fun B : Matrix ι ι ℝ ↦ ∑ i, ∑ j, A i j * B j i; fun_prop⟩

/-- The Fisher information matrix `∫ x, elemInfoMatrix (f x) ∂(ξ : Measure X)` of a Borel
probability measure `ξ : ProbabilityMeasure X` with respect to `f : X → ι → ℝ`. -/
def designInfoMatrix [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    Matrix ι ι ℝ := ∫ x, elemInfoMatrix (f x) ∂(ξ : Measure X)

theorem designInfoMatrix_def [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    designInfoMatrix f ξ = ∫ x, elemInfoMatrix (f x) ∂(ξ : Measure X) := by rfl

/-- On `[MeasurableSingletonClass X]`, `designInfoMatrix` agrees with `infoMatrix`. -/
theorem designInfoMatrix_toMeasure [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ι → ℝ) (ξ : DiscreteDesign X) :
    designInfoMatrix f ξ.toMeasure.toProbabilityMeasure = infoMatrix f ξ := by
  rw [designInfoMatrix_def, Measure.coe_toProbabilityMeasure, DiscreteDesign.integral_toMeasure,
    infoMatrix_def]

/-- For measurable `f`, `designInfoMatrix` agrees with `infoMatrix` without
`[MeasurableSingletonClass X]`. -/
theorem designInfoMatrix_toMeasure_of_measurable [MeasurableSpace X] {f : X → ι → ℝ}
    (hf : Measurable f) (ξ : DiscreteDesign X) :
    designInfoMatrix f ξ.toMeasure.toProbabilityMeasure = infoMatrix f ξ := by
  have hsm : StronglyMeasurable (fun x ↦ elemInfoMatrix (f x)) :=
    (Matrix.measurable_iff.mpr fun i j ↦ ((measurable_pi_apply i).comp hf).mul
      ((measurable_pi_apply j).comp hf)).stronglyMeasurable
  rw [designInfoMatrix_def, Measure.coe_toProbabilityMeasure, DiscreteDesign.toMeasure_def,
    integral_finsetSum_measure, infoMatrix_def]
  · exact Finset.sum_congr rfl fun x _ ↦ by
      rw [integral_smul_measure, integral_dirac' _ _ hsm, ENNReal.toReal_ofReal (ξ.apply_nonneg x)]
  · exact fun x _ ↦ (integrable_dirac' hsm (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Entrywise Bochner integral representation of `designInfoMatrix` under integrability. -/
theorem designInfoMatrix_apply [MeasurableSpace X] {f : X → ι → ℝ} {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X)) (i j : ι) :
    designInfoMatrix f ξ i j = ∫ x, f x i * f x j ∂(ξ : Measure X) := by
  let clm : Matrix ι ι ℝ →L[ℝ] ℝ := ⟨⟨⟨fun A ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, by fun_prop⟩
  rw [designInfoMatrix_def]; change clm (∫ x, elemInfoMatrix (f x) ∂(ξ : Measure X)) = _
  rw [← clm.integral_comp_comm hint]; rfl

/-- Every `designInfoMatrix f ξ` is real symmetric (`IsHermitian`). -/
theorem designInfoMatrix_isHermitian [MeasurableSpace X] (f : X → ι → ℝ)
    (ξ : ProbabilityMeasure X) : (designInfoMatrix f ξ).IsHermitian := by
  rw [designInfoMatrix_def]
  by_cases hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X)
  · let clm : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
      ⟨⟨⟨Matrix.conjTranspose, Matrix.conjTranspose_add⟩, fun _ _ ↦ by ext a b; simp⟩,
        continuous_matrix fun a b ↦ (continuous_apply a).comp (continuous_apply b)⟩
    change clm (∫ x, elemInfoMatrix (f x) ∂(ξ : Measure X)) = _
    rw [← clm.integral_comp_comm hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (elemInfoMatrix_isHermitian _).eq)
  · rw [integral_undef hint]; exact Matrix.isHermitian_zero

/-- Under integrability of `elemInfoMatrix ∘ f`, `designInfoMatrix f ξ` is positive semidefinite. -/
theorem designInfoMatrix_posSemidef [MeasurableSpace X] {f : X → ι → ℝ} {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X)) :
    (designInfoMatrix f ξ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (designInfoMatrix_isHermitian f ξ) fun v ↦ ?_
  rw [star_trivial, designInfoMatrix_def]
  change 0 ≤ matrixQuadFormCLM v (∫ x, elemInfoMatrix (f x) ∂(ξ : Measure X))
  rw [← (matrixQuadFormCLM v).integral_comp_comm hint]
  exact integral_nonneg fun x ↦ by
    simpa [matrixQuadFormCLM, dotProduct_elemInfoMatrix_mulVec] using sq_nonneg (v ⬝ᵥ f x)

/-- Continuous maps on compact spaces with `[OpensMeasurableSpace X]` have integrable
`elemInfoMatrix ∘ f` for every Borel probability measure. -/
theorem integrable_elemInfoMatrix_of_continuous [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ι → ℝ} (hf : Continuous f)
    (ξ : ProbabilityMeasure X) : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X) := by
  have hcont : Continuous (fun x ↦ elemInfoMatrix (f x)) :=
    continuous_matrix fun i j ↦ ((continuous_apply i).comp hf).mul ((continuous_apply j).comp hf)
  obtain ⟨C, hC⟩ := (isCompact_univ.image hcont.norm).bddAbove
  exact Integrable.of_bound hcont.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ hC ⟨x, trivial, rfl⟩)

/-- Trace identity `trace (A * designInfoMatrix f ξ) = ∫ x, f x ⬝ᵥ (A *ᵥ f x) ∂ξ`. -/
theorem trace_mul_designInfoMatrix [MeasurableSpace X] (A : Matrix ι ι ℝ) {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X} (hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X)) :
    Matrix.trace (A * designInfoMatrix f ξ) = ∫ x, f x ⬝ᵥ (A *ᵥ f x) ∂(ξ : Measure X) := by
  rw [designInfoMatrix_def]
  change matrixTraceMulCLM A (∫ x, elemInfoMatrix (f x) ∂(ξ : Measure X)) = _
  rw [← (matrixTraceMulCLM A).integral_comp_comm hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ trace_mul_elemInfoMatrix A (f x))

/-- Integrated Kiefer–Wolfowitz trace identity: `∫ x, f x ⬝ᵥ ((designInfoMatrix f ξ)⁻¹ *ᵥ f x) ∂ξ
= |ι|` when `designInfoMatrix f ξ` is positive definite. -/
theorem sum_quadForm_inv_designInfoMatrix_eq_card [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X} (hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X))
    (hpos : (designInfoMatrix f ξ).PosDef) :
    ∫ x, f x ⬝ᵥ ((designInfoMatrix f ξ)⁻¹ *ᵥ f x) ∂(ξ : Measure X) = Fintype.card ι := by
  rw [← trace_mul_designInfoMatrix _ hint,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.trace_one]

/-- A probability measure `ξ_star : ProbabilityMeasure X` is $D$-optimal for `f : X → ι → ℝ`. -/
def IsDOptimalMeasure [MeasurableSpace X] (f : X → ι → ℝ)
    (ξ_star : ProbabilityMeasure X) : Prop :=
  Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ_star : Measure X) ∧
    (designInfoMatrix f ξ_star).PosDef ∧ ∀ ξ : ProbabilityMeasure X,
      Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X) →
      (designInfoMatrix f ξ).det ≤ (designInfoMatrix f ξ_star).det

theorem isDOptimalMeasure_def [MeasurableSpace X] (f : X → ι → ℝ) (ξ_star : ProbabilityMeasure X) :
    IsDOptimalMeasure f ξ_star = (Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ_star : Measure X)
      ∧ (designInfoMatrix f ξ_star).PosDef ∧ ∀ ξ : ProbabilityMeasure X,
        Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X) →
        (designInfoMatrix f ξ).det ≤ (designInfoMatrix f ξ_star).det) := by rfl

@[simp, grind =] theorem isDOptimalMeasure_iff [MeasurableSpace X] (f : X → ι → ℝ)
    (ξ_star : ProbabilityMeasure X) : IsDOptimalMeasure f ξ_star ↔
      Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ_star : Measure X) ∧
      (designInfoMatrix f ξ_star).PosDef ∧ ∀ ξ : ProbabilityMeasure X,
        Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X) →
        (designInfoMatrix f ξ).det ≤ (designInfoMatrix f ξ_star).det := by rfl

/-- A probability measure `ξ_star : ProbabilityMeasure X` is $G$-optimal for `f : X → ι → ℝ`. -/
def IsGOptimalMeasure [MeasurableSpace X] (f : X → ι → ℝ)
    (ξ_star : ProbabilityMeasure X) : Prop :=
  Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ_star : Measure X) ∧
    (designInfoMatrix f ξ_star).PosDef ∧ BddAbove (Set.range fun x : X ↦
      f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x)) ∧ ∀ ξ : ProbabilityMeasure X,
      Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X) →
      (designInfoMatrix f ξ).PosDef → BddAbove (Set.range fun y : X ↦
        f y ⬝ᵥ ((designInfoMatrix f ξ)⁻¹ *ᵥ f y)) → (⨆ x : X,
          f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x)) ≤
        ⨆ y : X, f y ⬝ᵥ ((designInfoMatrix f ξ)⁻¹ *ᵥ f y)

theorem isGOptimalMeasure_def [MeasurableSpace X] (f : X → ι → ℝ) (ξ_star : ProbabilityMeasure X) :
    IsGOptimalMeasure f ξ_star = (Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ_star : Measure X)
      ∧ (designInfoMatrix f ξ_star).PosDef ∧ BddAbove (Set.range fun x : X ↦
        f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x)) ∧ ∀ ξ : ProbabilityMeasure X,
        Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X) →
        (designInfoMatrix f ξ).PosDef → BddAbove (Set.range fun y : X ↦
          f y ⬝ᵥ ((designInfoMatrix f ξ)⁻¹ *ᵥ f y)) → (⨆ x : X,
            f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x)) ≤
          ⨆ y : X, f y ⬝ᵥ ((designInfoMatrix f ξ)⁻¹ *ᵥ f y)) := by rfl

@[simp, grind =] theorem isGOptimalMeasure_iff [MeasurableSpace X] (f : X → ι → ℝ)
    (ξ_star : ProbabilityMeasure X) : IsGOptimalMeasure f ξ_star ↔
      Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ_star : Measure X) ∧
      (designInfoMatrix f ξ_star).PosDef ∧ BddAbove (Set.range fun x : X ↦
        f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x)) ∧ ∀ ξ : ProbabilityMeasure X,
        Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X) →
        (designInfoMatrix f ξ).PosDef → BddAbove (Set.range fun y : X ↦
          f y ⬝ᵥ ((designInfoMatrix f ξ)⁻¹ *ᵥ f y)) → (⨆ x : X,
            f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x)) ≤
          ⨆ y : X, f y ⬝ᵥ ((designInfoMatrix f ξ)⁻¹ *ᵥ f y) := by rfl

private noncomputable def mixProbMeasure [MeasurableSpace X]
    (ξ₁ ξ₂ : ProbabilityMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (1 - t) • (ξ₁ : Measure X) + ENNReal.ofReal t • (ξ₂ : Measure X), ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]⟩⟩

private lemma designInfoMatrix_mixProbMeasure [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ₁ ξ₂ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ₂ : Measure X))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : designInfoMatrix f (mixProbMeasure ξ₁ ξ₂ ht0 ht1) =
      (1 - t) • designInfoMatrix f ξ₁ + t • designInfoMatrix f ξ₂ := by
  rw [designInfoMatrix_def, mixProbMeasure, ProbabilityMeasure.coe_mk,
    integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
      (h₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
    designInfoMatrix_def, designInfoMatrix_def]

private lemma det_le_of_trace_mul_sub_gt_zero [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ_star ξ₁ : ProbabilityMeasure X}
    (h₁_int : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ₁ : Measure X))
    (hopt : IsDOptimalMeasure f ξ_star) (hpos₁ : (designInfoMatrix f ξ₁).PosSemidef)
    (hgt : 0 < Matrix.trace ((designInfoMatrix f ξ_star)⁻¹ *
      (designInfoMatrix f ξ₁ - designInfoMatrix f ξ_star))) : False := by
  set M := designInfoMatrix f ξ_star; set B := designInfoMatrix f ξ₁; have hpos := hopt.2.1
  have hev := ((Matrix.hasDerivAt_log_det_segment hpos B).tendsto_slope_zero_right).eventually
    (Ioi_mem_nhds hgt)
  obtain ⟨t, ht_quot, ht_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hgt_log : Real.log M.det < Real.log (((1 - t) • M + t • B).det) := by
    have hmul := mul_pos ht_Ioo.1 ht_quot; rw [smul_eq_mul, mul_inv_cancel_left₀ ht_Ioo.1.ne',
      zero_add] at hmul; simpa only [M, sub_zero, one_smul, zero_smul, add_zero, sub_pos] using hmul
  have hdet_lt : M.det < ((1 - t) • M + t • B).det := (Real.log_lt_log_iff hpos.det_pos
    ((hpos.smul (sub_pos.mpr ht_Ioo.2)).add_posSemidef (hpos₁.smul ht_Ioo.1.le)).det_pos).mp hgt_log
  have hle := hopt.2.2 (mixProbMeasure ξ_star ξ₁ ht_Ioo.1.le ht_Ioo.2.le)
    ((hopt.1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (h₁_int.smul_measure ENNReal.ofReal_ne_top))
  rw [designInfoMatrix_mixProbMeasure hopt.1 h₁_int ht_Ioo.1.le ht_Ioo.2.le] at hle; linarith

private lemma quadForm_integral_le_of_le [MeasurableSpace X] {M : Matrix ι ι ℝ} {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X} (hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X))
    {C : ℝ} (hbound : ∀ x : X, f x ⬝ᵥ (M *ᵥ f x) ≤ C) :
    ∫ x, f x ⬝ᵥ (M *ᵥ f x) ∂(ξ : Measure X) ≤ C := by
  have hquad_int := ((matrixTraceMulCLM M).integrable_comp hint).congr
    (Filter.Eventually.of_forall fun x ↦ trace_mul_elemInfoMatrix M (f x))
  simpa only [integral_const, smul_eq_mul, measureReal_def, IsProbabilityMeasure.measure_univ,
    ENNReal.toReal_one, one_mul] using integral_mono hquad_int (integrable_const _) hbound

/-- Sufficient half of the measure-valued Kiefer–Wolfowitz theorem. -/
theorem isDOptimalMeasure_of_quadForm_le_card [MeasurableSpace X] (f : X → ι → ℝ)
    {ξ_star : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ_star : Measure X))
    (hpos : (designInfoMatrix f ξ_star).PosDef)
    (hbound : ∀ x : X, f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x) ≤ Fintype.card ι) :
    IsDOptimalMeasure f ξ_star := by
  set M := designInfoMatrix f ξ_star
  refine (isDOptimalMeasure_iff f ξ_star).mpr ⟨hint, hpos, fun ξ hint_ξ ↦ ?_⟩
  by_cases hξ_pos : (designInfoMatrix f ξ).PosDef
  · have htr_le : Matrix.trace (M⁻¹ * (designInfoMatrix f ξ - M)) ≤ 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_designInfoMatrix M⁻¹ hint_ξ,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.trace_one]
      linarith [quadForm_integral_le_of_le hint_ξ hbound]
    exact (Real.log_le_log_iff hξ_pos.det_pos hpos.det_pos).mp
      (by linarith [Matrix.log_det_le_add_trace_mul_sub hpos hξ_pos])
  · exact (not_not.mp fun hne ↦
      hξ_pos ((designInfoMatrix_posSemidef hint_ξ).posDef_iff_det_ne_zero.mpr hne)) ▸
      hpos.det_pos.le

private lemma quadForm_le_card_of_dirac [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ_star : ProbabilityMeasure X} (hopt : IsDOptimalMeasure f ξ_star) (x : X)
    (hdir_int : Integrable (fun y ↦ elemInfoMatrix (f y)) (Measure.dirac x))
    (hdir_eq : ∫ y, elemInfoMatrix (f y) ∂Measure.dirac x = elemInfoMatrix (f x)) :
    f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x) ≤ Fintype.card ι := by
  by_contra hlt; push Not at hlt; let ξx := (Measure.dirac x).toProbabilityMeasure
  have hξx_mat : designInfoMatrix f ξx = elemInfoMatrix (f x) := by
    rw [designInfoMatrix_def, Measure.coe_toProbabilityMeasure, hdir_eq]
  have htr : Matrix.trace ((designInfoMatrix f ξ_star)⁻¹ *
      (designInfoMatrix f ξx - designInfoMatrix f ξ_star)) =
      f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x) - (Fintype.card ι : ℝ) := by
    rw [hξx_mat, Matrix.mul_sub, Matrix.trace_sub, trace_mul_elemInfoMatrix,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hopt.2.1.det_pos.ne'), Matrix.trace_one]
  exact det_le_of_trace_mul_sub_gt_zero hdir_int hopt (hξx_mat ▸ elemInfoMatrix_posSemidef (f x))
    (htr ▸ sub_pos.mpr hlt)

/-- **Measure-valued Kiefer–Wolfowitz equivalence theorem** (`[MeasurableSingletonClass X]`). -/
theorem isDOptimalMeasure_iff_quadForm_le_card [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ι → ℝ) {ξ_star : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ_star : Measure X))
    (hpos : (designInfoMatrix f ξ_star).PosDef) : IsDOptimalMeasure f ξ_star ↔
      ∀ x : X, f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x) ≤ Fintype.card ι :=
  ⟨fun hopt x ↦ quadForm_le_card_of_dirac hopt x (integrable_dirac (by simp))
    (integral_dirac _ _), isDOptimalMeasure_of_quadForm_le_card f hint hpos⟩

/-- **Measure-valued Kiefer–Wolfowitz equivalence theorem** for measurable regression maps. -/
theorem isDOptimalMeasure_iff_quadForm_le_card_of_measurable [MeasurableSpace X] {f : X → ι → ℝ}
    (hf : Measurable f) {ξ_star : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ_star : Measure X))
    (hpos : (designInfoMatrix f ξ_star).PosDef) : IsDOptimalMeasure f ξ_star ↔
      ∀ x : X, f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x) ≤ Fintype.card ι :=
  have hsm : StronglyMeasurable (fun y ↦ elemInfoMatrix (f y)) :=
    (Matrix.measurable_iff.mpr fun i j ↦ ((measurable_pi_apply i).comp hf).mul
      ((measurable_pi_apply j).comp hf)).stronglyMeasurable
  ⟨fun hopt x ↦ quadForm_le_card_of_dirac hopt x (integrable_dirac' hsm (by simp))
    (integral_dirac' _ _ hsm), isDOptimalMeasure_of_quadForm_le_card f hint hpos⟩

/-- Almost-everywhere support equality for $D$-optimal probability measures. -/
theorem isDOptimalMeasure_ae_support_quadForm_eq_card [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ_star : ProbabilityMeasure X} (hopt : IsDOptimalMeasure f ξ_star) :
    ∀ᵐ x ∂(ξ_star : Measure X),
      f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x) = Fintype.card ι := by
  set M := designInfoMatrix f ξ_star; set d : X → ℝ := fun x ↦ f x ⬝ᵥ (M⁻¹ *ᵥ f x)
  have hd_int : Integrable d (ξ_star : Measure X) := ((matrixTraceMulCLM M⁻¹).integrable_comp
    hopt.1).congr (Filter.Eventually.of_forall fun x ↦ trace_mul_elemInfoMatrix M⁻¹ (f x))
  let d₀ := hd_int.aestronglyMeasurable.mk d
  have hd_ae : d =ᵐ[(ξ_star : Measure X)] d₀ := hd_int.aestronglyMeasurable.ae_eq_mk
  have hd_le_ae : ∀ᵐ x ∂(ξ_star : Measure X), d x ≤ Fintype.card ι := by
    by_contra hnot; let B : Set X := {x | (Fintype.card ι : ℝ) < d₀ x}
    have hB_meas : MeasurableSet B :=
      hd_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurableSet_Ioi
    have hB_ne : (ξ_star : Measure X) B ≠ 0 := fun h0 ↦ hnot <| by
      filter_upwards [hd_ae, ae_iff.mpr (by convert h0 using 2; ext x; simp [B] :
        (ξ_star : Measure X) {x | ¬d₀ x ≤ Fintype.card ι} = 0)] with x h1 h2; rwa [h1]
    let μB : Measure X := ((ξ_star : Measure X) B)⁻¹ • (ξ_star : Measure X).restrict B
    have hμB_prob : IsProbabilityMeasure μB := ⟨by
      simp [μB, ENNReal.inv_mul_cancel hB_ne (measure_lt_top (ξ_star : Measure X) B).ne]⟩
    have hξB_int : Integrable (fun x ↦ elemInfoMatrix (f x))
        (μB.toProbabilityMeasure : Measure X) :=
      hopt.1.restrict.smul_measure (ENNReal.inv_ne_top.mpr hB_ne)
    have hd_int_B : Integrable d μB := hd_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hB_ne)
    have hg_pos_ae : ∀ᵐ x ∂μB, 0 < d x - Fintype.card ι := ae_iff.mpr <| by
      rw [smul_apply, smul_eq_mul, mul_eq_zero]; exact Or.inr <| ae_iff.mp <|
        ((ae_restrict_of_ae hd_ae).and (ae_restrict_mem hB_meas)).mono fun x ⟨hdx, hxB⟩ ↦
          hdx ▸ sub_pos.mpr hxB
    have hdiff_pos : 0 < ∫ x, (d x - Fintype.card ι) ∂μB := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae (hg_pos_ae.mono fun _ h ↦ h.le)) fun h0 ↦ ?_
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hg_pos_ae.mono fun _ h ↦ h.le)
        (hd_int_B.sub (integrable_const _))).mp h0.symm
      have huniv : μB Set.univ = 0 := by
        simpa using ae_iff.mp (hg_pos_ae.mp (hae0.mono fun x hx2 hx1 ↦ hx1.ne' hx2))
      exact one_ne_zero (hμB_prob.measure_univ ▸ huniv)
    have htr_eq : Matrix.trace (M⁻¹ * (designInfoMatrix f μB.toProbabilityMeasure - M)) =
        ∫ x, (d x - Fintype.card ι) ∂μB := by
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_designInfoMatrix M⁻¹ hξB_int,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hopt.2.1.det_pos.ne'), Matrix.trace_one,
        Measure.coe_toProbabilityMeasure]
      change ∫ x, d x ∂μB - (Fintype.card ι : ℝ) = _
      rw [integral_sub hd_int_B (integrable_const _)]
      simp [measureReal_def, hμB_prob.measure_univ]
    exact det_le_of_trace_mul_sub_gt_zero hξB_int hopt (designInfoMatrix_posSemidef hξB_int)
      (htr_eq ▸ hdiff_pos)
  have hdiff_zero : ∫ x, ((Fintype.card ι : ℝ) - d x) ∂(ξ_star : Measure X) = 0 := by
    rw [integral_sub (integrable_const _) hd_int,
      sum_quadForm_inv_designInfoMatrix_eq_card hopt.1 hopt.2.1]; simp [measureReal_def]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (hd_le_ae.mono fun _ hx ↦ sub_nonneg.mpr hx) ((integrable_const _).sub hd_int)).mp
      hdiff_zero] with x hx
  simp only [Pi.zero_apply] at hx; linarith

/-- Topological support equality for continuous $D$-optimal probability measures. -/
theorem isDOptimalMeasure_support_quadForm_eq_card [TopologicalSpace X] [MeasurableSpace X]
    {f : X → ι → ℝ} (hf : Continuous f) {ξ_star : ProbabilityMeasure X}
    (hopt : IsDOptimalMeasure f ξ_star) : ∀ x ∈ (ξ_star : Measure X).support,
      f x ⬝ᵥ ((designInfoMatrix f ξ_star)⁻¹ *ᵥ f x) = Fintype.card ι :=
  Measure.support_subset_of_isClosed (isClosed_eq (by
    simp only [dotProduct, Matrix.mulVec]; fun_prop) continuous_const)
    (isDOptimalMeasure_ae_support_quadForm_eq_card hopt)

/-- Uniqueness of the $D$-optimal information matrix across all Borel probability measures. -/
theorem IsDOptimalMeasure.designInfoMatrix_eq [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ₁ ξ₂ : ProbabilityMeasure X} (h₁ : IsDOptimalMeasure f ξ₁) (h₂ : IsDOptimalMeasure f ξ₂) :
    designInfoMatrix f ξ₁ = designInfoMatrix f ξ₂ := by
  by_contra hne; have hdet_eq := le_antisymm (h₂.2.2 ξ₁ h₁.1) (h₁.2.2 ξ₂ h₂.1)
  let ξm := mixProbMeasure ξ₁ ξ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hMm : designInfoMatrix f ξm =
      (1 / 2 : ℝ) • designInfoMatrix f ξ₁ + (1 / 2 : ℝ) • designInfoMatrix f ξ₂ := by
    rw [designInfoMatrix_mixProbMeasure h₁.1 h₂.1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hMm_pos : (designInfoMatrix f ξm).PosDef := hMm ▸ (h₁.2.1.smul
    (by norm_num : (0 : ℝ) < 1 / 2)).add (h₂.2.1.smul (by norm_num : (0 : ℝ) < 1 / 2))
  have hstrict := Matrix.strictConcaveOn_log_det_posDef.2 h₁.2.1 h₂.2.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict; rw [← hMm, hdet_eq] at hstrict
  have hdet_lt := (Real.log_lt_log_iff h₂.2.1.det_pos hMm_pos.det_pos).mp (by linarith)
  linarith [h₂.2.2 ξm ((h₁.1.smul_measure ENNReal.ofReal_ne_top).add_measure
    (h₂.1.smul_measure ENNReal.ofReal_ne_top))]

private lemma span_range_eq_top_of_designInfoMatrix_posDef [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X} (hint : Integrable (fun x ↦ elemInfoMatrix (f x)) (ξ : Measure X))
    (hpos : (designInfoMatrix f ξ).PosDef) : Submodule.span ℝ (Set.range f) = ⊤ := by
  let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let S := Submodule.map e.symm.toLinearMap (Submodule.span ℝ (Set.range f))
  have hS_top : S = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro w hw
    have hquad0 : (WithLp.ofLp w) ⬝ᵥ (designInfoMatrix f ξ *ᵥ WithLp.ofLp w) = 0 := by
      rw [designInfoMatrix_def]
      change matrixQuadFormCLM (WithLp.ofLp w) (∫ x, elemInfoMatrix (f x) ∂(ξ : Measure X)) = 0
      rw [← (matrixQuadFormCLM (WithLp.ofLp w)).integral_comp_comm hint]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have horth : (WithLp.ofLp w) ⬝ᵥ f x = 0 := by
        simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
          hw (e.symm (f x)) (Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩))
      change (WithLp.ofLp w) ⬝ᵥ (elemInfoMatrix (f x) *ᵥ WithLp.ofLp w) = 0
      rw [dotProduct_elemInfoMatrix_mulVec, horth, sq, mul_zero]
    by_contra hne; exact absurd (hpos.dotProduct_mulVec_pos fun h0 ↦
      hne ((WithLp.ofLp_injective 2) h0)).ne' (by simpa [star_trivial] using hquad0)
  rw [eq_top_iff]; intro v _; obtain ⟨u, hu, huv⟩ := (hS_top ▸ Submodule.mem_top : e.symm v ∈ S)
  exact (e.symm.injective huv) ▸ hu

private lemma isDOptimalMeasure_of_isLocallyDOptimal [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ι → ℝ} (hf : Continuous f)
    {ξ_D : DiscreteDesign X} (hD : IsLocallyDOptimal f ξ_D) :
    IsDOptimalMeasure f ξ_D.toMeasure.toProbabilityMeasure := by
  have hf_meas : Measurable f :=
    measurable_pi_iff.mpr fun i ↦ ((continuous_apply i).comp hf).measurable
  have hDm_eq := designInfoMatrix_toMeasure_of_measurable hf_meas ξ_D
  have hD_pos := (isLocallyDOptimal_iff f ξ_D).mp hD |>.1
  exact isDOptimalMeasure_of_quadForm_le_card f
    (integrable_elemInfoMatrix_of_continuous hf _) (hDm_eq ▸ hD_pos) fun y ↦
      hDm_eq ▸ (isLocallyDOptimal_iff_quadForm_le_card f hD_pos).mp hD y

/-- **Measure-valued Kiefer–Wolfowitz $D$- and $G$-equivalence** on nonempty compact spaces. -/
theorem isDOptimalMeasure_iff_isGOptimalMeasure [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X → ι → ℝ) (hf : Continuous f)
    (ξ_star : ProbabilityMeasure X) :
    IsDOptimalMeasure f ξ_star ↔ IsGOptimalMeasure f ξ_star := by
  have hf_meas : Measurable f :=
    measurable_pi_iff.mpr fun i ↦ ((continuous_apply i).comp hf).measurable
  refine ⟨fun hopt ↦ ?_, fun hg ↦ ?_⟩
  · have hle :=
      (isDOptimalMeasure_iff_quadForm_le_card_of_measurable hf_meas hopt.1 hopt.2.1).mp hopt
    refine ⟨hopt.1, hopt.2.1, ⟨Fintype.card ι, Set.forall_mem_range.mpr hle⟩,
      fun ξ hξ_int hξ_pos hbdd_ξ ↦ ?_⟩
    have hint_le := quadForm_integral_le_of_le hξ_int fun y ↦ le_ciSup hbdd_ξ y
    rw [sum_quadForm_inv_designInfoMatrix_eq_card hξ_int hξ_pos] at hint_le
    exact (ciSup_le hle).trans hint_le
  · obtain ⟨h_int, h_pos, hbdd, hmin⟩ := (isGOptimalMeasure_iff f ξ_star).mp hg
    obtain ⟨ξ_D, hD⟩ := exists_isLocallyDOptimal_of_compact f hf
      (span_range_eq_top_of_designInfoMatrix_posDef h_int h_pos)
    have hD_m := isDOptimalMeasure_of_isLocallyDOptimal hf hD
    have hD_le :=
      (isDOptimalMeasure_iff_quadForm_le_card_of_measurable hf_meas hD_m.1 hD_m.2.1).mp hD_m
    exact isDOptimalMeasure_of_quadForm_le_card f h_int h_pos fun x ↦ (le_ciSup hbdd x).trans <|
      (hmin ξ_D.toMeasure.toProbabilityMeasure hD_m.1 hD_m.2.1
        ⟨Fintype.card ι, Set.forall_mem_range.mpr hD_le⟩).trans (ciSup_le hD_le)

/-- **Existence of a discrete $D$-optimal probability measure on compact spaces**. -/
theorem exists_isDOptimalMeasure_of_compact [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X → ι → ℝ) (hf : Continuous f)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    ∃ ξ_star : DiscreteDesign X, IsDOptimalMeasure f ξ_star.toMeasure.toProbabilityMeasure :=
  ⟨_, isDOptimalMeasure_of_isLocallyDOptimal hf
    (exists_isLocallyDOptimal_of_compact f hf hspan).choose_spec⟩

end MeasureKieferWolfowitz

/-! ### 3. Concrete Two-Dimensional Non-Vacuity Witnesses -/

section Witnesses

private def finTwoId : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0

private noncomputable def finTwoOpt := DiscreteDesign.empiricalFin (by norm_num : 0 < 2) id

private noncomputable def finTwoBad := DiscreteDesign.mix (DiscreteDesign.dirac (0 : Fin 2))
  (DiscreteDesign.dirac (1 : Fin 2)) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)

private lemma finTwo_diag_opt : (infoMatrix finTwoId finTwoOpt).PosDef ∧
    (infoMatrix finTwoId finTwoOpt)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hM : infoMatrix finTwoId finTwoOpt = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp only [finTwoOpt]; rw [infoMatrix_empiricalFin]; ext i j
    fin_cases i <;> fin_cases j <;> simp [finTwoId, Fin.sum_univ_two, elemInfoMatrix_apply]
  refine ⟨hM ▸ Matrix.PosDef.one.smul (by norm_num), Matrix.inv_eq_right_inv <|
    by rw [hM, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num⟩

private lemma finTwo_diag_bad : (infoMatrix finTwoId finTwoBad).PosDef ∧
    (infoMatrix finTwoId finTwoBad)⁻¹ = Matrix.diagonal ![(4 / 3 : ℝ), 4] := by
  have hM : infoMatrix finTwoId finTwoBad = Matrix.diagonal ![(3 / 4 : ℝ), 1 / 4] := by
    dsimp only [finTwoBad]; rw [infoMatrix_mix, infoMatrix_dirac, infoMatrix_dirac]
    ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoId, elemInfoMatrix_apply]; norm_num
  refine ⟨by rw [hM, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num,
    Matrix.inv_eq_right_inv <| by rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private lemma finTwo_opt_isLocallyDOptimal : IsLocallyDOptimal finTwoId finTwoOpt := by
  rw [isLocallyDOptimal_iff_quadForm_le_card finTwoId finTwo_diag_opt.1]
  intro x; rw [finTwo_diag_opt.2]; fin_cases x <;> simp [finTwoId, dotProduct, Matrix.mulVec]

/-- Positive and negative witnesses for `IsDOptimalMeasure` on `Fin 2`. -/
theorem exists_isDOptimalMeasure_witnesses :
    ∃ (f : Fin 2 → Fin 2 → ℝ) (ξ_opt ξ_bad : ProbabilityMeasure (Fin 2)),
      IsDOptimalMeasure f ξ_opt ∧ ¬ IsDOptimalMeasure f ξ_bad := by
  let ξ_bad := (DiscreteDesign.dirac (0 : Fin 2)).toMeasure.toProbabilityMeasure
  refine ⟨finTwoId, finTwoOpt.toMeasure.toProbabilityMeasure, ξ_bad, ?_, fun h ↦ ?_⟩
  · rw [isDOptimalMeasure_iff_quadForm_le_card finTwoId Integrable.of_finite
      (designInfoMatrix_toMeasure finTwoId finTwoOpt ▸ finTwo_diag_opt.1)]
    exact fun x ↦ (designInfoMatrix_toMeasure finTwoId finTwoOpt).symm ▸
      (isLocallyDOptimal_iff_quadForm_le_card finTwoId finTwo_diag_opt.1).mp
        finTwo_opt_isLocallyDOptimal x
  · have hdet : (designInfoMatrix finTwoId ξ_bad).det = 0 := by
      rw [designInfoMatrix_toMeasure, infoMatrix_dirac]
      simp [finTwoId, Matrix.det_fin_two, elemInfoMatrix_apply]
    linarith [h.2.1.det_pos]

/-- Positive and negative witnesses for `IsLocallyCOptimal` on `Fin 2` with `c = ![1, 1]`. -/
theorem exists_isLocallyCOptimal_witness :
    ∃ (c : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → ℝ) (ξ_opt ξ_bad : DiscreteDesign (Fin 2)),
      IsLocallyCOptimal c f ξ_opt ∧ (infoMatrix f ξ_bad).PosDef ∧
        ¬ IsLocallyCOptimal c f ξ_bad := by
  let c : Fin 2 → ℝ := fun _ ↦ 1
  have hval_opt : c ⬝ᵥ ((infoMatrix finTwoId finTwoOpt)⁻¹ *ᵥ c) = 4 := by
    rw [finTwo_diag_opt.2]; norm_num [c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  refine ⟨c, finTwoId, finTwoOpt, finTwoBad, ⟨finTwo_diag_opt.1, fun ξ hξ ↦ ?_⟩,
    finTwo_diag_bad.1, fun h ↦ ?_⟩
  · have hMξ : infoMatrix finTwoId ξ = Matrix.diagonal (fun i ↦ ξ i) := by
      rw [infoMatrix_eq_sum_of_support_subset finTwoId ξ (Finset.subset_univ _)]; ext i j
      fin_cases i <;> fin_cases j <;> simp [finTwoId, elemInfoMatrix_apply]
    have hdiag := hMξ ▸ hξ; rw [Matrix.posDef_diagonal_iff] at hdiag
    have hsum1 : ξ 0 + ξ 1 = 1 := by simpa [Fin.sum_univ_two, ξ.sum_support_eq_one] using
      (Finset.sum_subset (Finset.subset_univ ξ.support) fun i _ hi ↦ not_not.mp fun h0 ↦
        hi (ξ.mem_support_iff.mpr h0)).symm
    have hinv_ξ : (infoMatrix finTwoId ξ)⁻¹ = Matrix.diagonal (fun i ↦ (ξ i)⁻¹) :=
      Matrix.inv_eq_right_inv <| by rw [hMξ]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [(hdiag 0).ne', (hdiag 1).ne']
    rw [hval_opt, hinv_ξ]; simp only [c, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.diagonal_apply, ite_true, ite_false, zero_ne_one, one_ne_zero, mul_one, one_mul,
      add_zero, zero_add, show (ξ 0)⁻¹ + (ξ 1)⁻¹ = 1 / (ξ 0 * ξ 1) by
        field_simp [(hdiag 0).ne', (hdiag 1).ne']; linarith]
    exact (le_div_iff₀ (mul_pos (hdiag 0) (hdiag 1))).mpr (by nlinarith [sq_nonneg (ξ 0 - ξ 1)])
  · have hle := h.2 finTwoOpt finTwo_diag_opt.1; rw [hval_opt, finTwo_diag_bad.2] at hle
    norm_num [c, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hle

/-- Positive and negative witnesses for `IsLocallyGOptimal` on `Fin 2`. -/
theorem exists_isLocallyGOptimal_witness :
    ∃ (f : Fin 2 → Fin 2 → ℝ) (ξ_opt ξ_bad : DiscreteDesign (Fin 2)),
      IsLocallyGOptimal f ξ_opt ∧ (infoMatrix f ξ_bad).PosDef ∧ ¬ IsLocallyGOptimal f ξ_bad := by
  refine ⟨finTwoId, finTwoOpt, finTwoBad,
    IsLocallyDOptimal.isLocallyGOptimal finTwo_opt_isLocallyDOptimal,
    finTwo_diag_bad.1, fun h ↦ ?_⟩
  have h4 : (4 : ℝ) ≤ ⨆ x, finTwoId x ⬝ᵥ ((infoMatrix finTwoId finTwoBad)⁻¹ *ᵥ finTwoId x) :=
    (show finTwoId 1 ⬝ᵥ ((infoMatrix finTwoId finTwoBad)⁻¹ *ᵥ finTwoId 1) = 4 by
      rw [finTwo_diag_bad.2]; simp [finTwoId, dotProduct, Matrix.mulVec]) ▸ le_ciSup h.2.1 1
  have h2 : (⨆ y, finTwoId y ⬝ᵥ ((infoMatrix finTwoId finTwoOpt)⁻¹ *ᵥ finTwoId y)) ≤ 2 :=
    ciSup_le fun y ↦ by rw [finTwo_diag_opt.2]; fin_cases y <;> simp [finTwoId, dotProduct,
      Matrix.mulVec]
  linarith [h.2.2 finTwoOpt finTwo_diag_opt.1 (Set.finite_range _).bddAbove]

end Witnesses

end ProbabilityTheory
