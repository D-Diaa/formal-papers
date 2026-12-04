module

public import PaperLib.Probability.Copula.Multivariate.Measure
public import PaperLib.Probability.Copula.Multivariate.Survival
public import PaperLib.Probability.Exchangeability.Randomization
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Density

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Cdf

/-!
# Multivariate Copula Densities and Sklar's Density Factorization Theorem

This module develops multivariate copula densities on `[0, 1]ᵈ` (`Fin d → ℝ`), the induced
absolutely continuous copula probability measure and bundled `MultivariateCopula d`, Fubini
product factorization on `unitCubeMeasure`, canonical examples (`indep` and the multivariate
Farlie–Gumbel–Morgenstern density `fgm`), non-tautology and unboundedness witnesses, and Sklar's
density factorization theorem for multivariate distributions with absolutely continuous marginals.

## Main declarations

* `ProbabilityTheory.copulaUnitCube`, `ProbabilityTheory.copulaOpenCube`,
  `ProbabilityTheory.splitInsert`: unit hypercube `[0, 1]^ι`, open unit hypercube `(0, 1)^ι`, and
  single-coordinate insertion into complement coordinates `{j : ι // j ≠ ℓ} → α`.
* `ProbabilityTheory.map_cdf_eq_unitUniformMeasure`: for every atomless real probability measure
  `ν`, pushing `ν` forward along `cdf ν` produces `unitUniformMeasure`.
* `ProbabilityTheory.integral_prod_unitCubeMeasure`,
  `ProbabilityTheory.setIntegral_univ_pi_prod_unitCubeMeasure`: Fubini product factorization on
  `unitCubeMeasure`.
* `ProbabilityTheory.IsMultivariateCopulaDensity`, `ProbabilityTheory.MultivariateCopulaDensity`,
  `ProbabilityTheory.MultivariateCopulaDensity.indep`,
  `ProbabilityTheory.MultivariateCopulaDensity.fgm`,
  `ProbabilityTheory.MultivariateCopulaDensity.copula_fgm`,
  `ProbabilityTheory.ae_eq_one_of_isMultivariateCopulaDensity_of_ae_le_one`,
  `ProbabilityTheory.exists_not_isMultivariateCopulaDensity`,
  `ProbabilityTheory.exists_copulaDensity_gt_one`: copula density predicate, bundled structure,
  independence and FGM copula densities, `[0, 1]` collapse lemma, and sharpness/non-tautology
  witnesses.
* `ProbabilityTheory.IsMultivariateCopulaDensity.measure`,
  `ProbabilityTheory.IsMultivariateCopulaDensity.copula`: canonical Borel probability measure and
  induced `MultivariateCopula d` from any multivariate copula density.
* `ProbabilityTheory.sklarJointPDF`, `ProbabilityTheory.sklarJointMeasure`,
  `ProbabilityTheory.sklar_density_factorization`, `ProbabilityTheory.log_sklarJointPDF_eq`:
  Sklar joint probability density, induced measure with prescribed marginals and Sklar copula, and
  additive log-density factorization.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. Unit Hypercubes, Coordinate Splitting, and Probability Integral Transform -/

section CubesAndTransform

variable {ι α : Type*}

/-- The closed unit hypercube `[0, 1]^ι ⊆ ι → ℝ`. -/
def copulaUnitCube (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `ProbabilityTheory.copulaUnitCube`. -/
theorem copulaUnitCube_def (ι : Type*) :
    copulaUnitCube ι = Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := (rfl)

/-- Membership characterization for `ProbabilityTheory.copulaUnitCube`. -/
@[simp, grind =]
theorem mem_copulaUnitCube_iff {u : ι → ℝ} :
    u ∈ copulaUnitCube ι ↔ ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [copulaUnitCube_def, Set.mem_univ_pi]

/-- The closed unit hypercube `copulaUnitCube ι` is compact. -/
theorem isCompact_copulaUnitCube (ι : Type*) : IsCompact (copulaUnitCube ι) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The closed unit hypercube `copulaUnitCube ι` is measurable. -/
theorem measurableSet_copulaUnitCube [Countable ι] : MeasurableSet (copulaUnitCube ι) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The open unit hypercube `(0, 1)^ι ⊆ ι → ℝ`. -/
def copulaOpenCube (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1

/-- Definitional unfolding of `ProbabilityTheory.copulaOpenCube`. -/
theorem copulaOpenCube_def (ι : Type*) :
    copulaOpenCube ι = Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1 := (rfl)

/-- Membership characterization for `ProbabilityTheory.copulaOpenCube`. -/
@[simp, grind =]
theorem mem_copulaOpenCube_iff {u : ι → ℝ} :
    u ∈ copulaOpenCube ι ↔ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [copulaOpenCube_def, Set.mem_univ_pi]

/-- The open unit hypercube `copulaOpenCube ι` is open when `ι` is finite. -/
theorem isOpen_copulaOpenCube [Finite ι] : IsOpen (copulaOpenCube ι) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- Every point of `copulaOpenCube ι` belongs to `copulaUnitCube ι`. -/
theorem copulaOpenCube_subset_copulaUnitCube (ι : Type*) :
    copulaOpenCube ι ⊆ copulaUnitCube ι :=
  fun _ hu ↦ mem_copulaUnitCube_iff.mpr fun i ↦ Set.Ioo_subset_Icc_self
    (mem_copulaOpenCube_iff.mp hu i)

/-- Rewriting `ProbabilityTheory.unitCubeMeasure ι` in terms of `unitUniformMeasure`. -/
theorem unitCubeMeasure_eq_pi_unitUniformMeasure (ι : Type*) [Fintype ι] :
    unitCubeMeasure ι = Measure.pi fun _ ↦ unitUniformMeasure := by
  simp_rw [unitCubeMeasure_def, unitUniformMeasure_def]

/-- Restriction characterization of `ProbabilityTheory.unitCubeMeasure ι`. -/
theorem unitCubeMeasure_eq_restrict_copulaUnitCube (ι : Type*) [Fintype ι] :
    unitCubeMeasure ι = (volume : Measure (ι → ℝ)).restrict (copulaUnitCube ι) := by
  rw [unitCubeMeasure_def, copulaUnitCube_def, volume_pi]
  exact (Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ))
    (fun _ : ι ↦ Set.Icc (0 : ℝ) 1)).symm

/-- Almost every point under `unitCubeMeasure ι` lies in `copulaUnitCube ι`. -/
theorem ae_mem_copulaUnitCube (ι : Type*) [Fintype ι] :
    ∀ᵐ u ∂unitCubeMeasure ι, u ∈ copulaUnitCube ι := by
  rw [unitCubeMeasure_eq_restrict_copulaUnitCube]
  exact ae_restrict_mem measurableSet_copulaUnitCube

/-- Almost every point under `unitCubeMeasure ι` lies in `copulaOpenCube ι`. -/
theorem ae_mem_copulaOpenCube (ι : Type*) [Fintype ι] :
    ∀ᵐ u ∂unitCubeMeasure ι, u ∈ copulaOpenCube ι := by
  rw [unitCubeMeasure_eq_pi_unitUniformMeasure]
  have h1 : ∀ i : ι, ∀ᵐ u ∂Measure.pi fun _ : ι ↦ unitUniformMeasure,
      u i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
      ae_mem_Ioo_unitUniformMeasure
  filter_upwards [ae_all_iff.mpr h1] with u hu
  exact mem_copulaOpenCube_iff.mpr hu

/-- Integration against `unitCubeMeasure ι` equals set integration over `copulaUnitCube ι`. -/
theorem integral_unitCubeMeasure_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ι : Type*) [Fintype ι] (g : (ι → ℝ) → E) :
    ∫ u, g u ∂unitCubeMeasure ι = ∫ u in copulaUnitCube ι, g u := by
  rw [unitCubeMeasure_eq_restrict_copulaUnitCube]

/-- Insert coordinate `t : α` at index `ℓ : ι` into a tuple `w : {j : ι // j ≠ ℓ} → α`. -/
def splitInsert [DecidableEq ι] (ℓ : ι) (t : α) (w : {j : ι // j ≠ ℓ} → α) : ι → α :=
  fun j ↦ if h : j = ℓ then t else w ⟨j, h⟩

/-- Definitional unfolding of `ProbabilityTheory.splitInsert`. -/
theorem splitInsert_def [DecidableEq ι] (ℓ : ι) (t : α) (w : {j : ι // j ≠ ℓ} → α) :
    splitInsert ℓ t w = fun j ↦ if h : j = ℓ then t else w ⟨j, h⟩ := (rfl)

/-- Evaluation of `splitInsert` at the inserted index `ℓ`. -/
@[simp, grind =]
theorem splitInsert_self [DecidableEq ι] (ℓ : ι) (t : α) (w : {j : ι // j ≠ ℓ} → α) :
    splitInsert ℓ t w ℓ = t := by
  simp [splitInsert_def]

/-- Evaluation of `splitInsert` at an index `j ≠ ℓ`. -/
@[simp, grind =]
theorem splitInsert_of_ne [DecidableEq ι] (ℓ : ι) (t : α) (w : {j : ι // j ≠ ℓ} → α) {j : ι}
    (hj : j ≠ ℓ) : splitInsert ℓ t w j = w ⟨j, hj⟩ := by
  simp [splitInsert_def, hj]

/-- Connection between `splitInsert` and `(Equiv.piSplitAt ℓ _).symm`. -/
theorem splitInsert_eq_piSplitAt_symm [DecidableEq ι] (ℓ : ι) (t : α)
    (w : {j : ι // j ≠ ℓ} → α) :
    splitInsert ℓ t w = (Equiv.piSplitAt ℓ (fun _ : ι ↦ α)).symm (t, w) := by
  ext j
  rcases eq_or_ne j ℓ with rfl | hj
  · simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hj]

/-- Measurability of `(t, w) ↦ splitInsert ℓ t w`. -/
theorem measurable_splitInsert [DecidableEq ι] [MeasurableSpace α] (ℓ : ι) :
    Measurable (fun p : α × ({j : ι // j ≠ ℓ} → α) ↦ splitInsert ℓ p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  rcases eq_or_ne j ℓ with rfl | hj
  · simpa using measurable_fst
  · simp only [splitInsert_of_ne _ _ _ hj]
    exact (measurable_pi_apply (⟨j, hj⟩ : {k : ι // k ≠ ℓ})).comp measurable_snd

/-- Applying `splitInsert ℓ` preserves membership in `copulaUnitCube`. -/
theorem splitInsert_mem_copulaUnitCube_iff [DecidableEq ι] {ℓ : ι} {t : ℝ}
    {w : {j : ι // j ≠ ℓ} → ℝ} :
    splitInsert ℓ t w ∈ copulaUnitCube ι ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ w ∈ copulaUnitCube {j : ι // j ≠ ℓ} := by
  simp only [mem_copulaUnitCube_iff]
  refine ⟨fun h ↦ ⟨by simpa using h ℓ, fun ⟨j, hj⟩ ↦ by simpa [hj] using h j⟩, ?_⟩
  rintro ⟨ht, hw⟩ j
  rcases eq_or_ne j ℓ with rfl | hj
  · simpa using ht
  · simpa [hj] using hw ⟨j, hj⟩

/-- **Probability integral transform**: pushing any atomless probability measure `ν` on `ℝ`
forward along its cumulative distribution function `cdf ν` gives `unitUniformMeasure`. -/
theorem map_cdf_eq_unitUniformMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : ν.map (cdf ν) = unitUniformMeasure := by
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [Measure.map_apply (monotone_cdf ν).measurable measurableSet_Iic]
  have hpre : cdf ν ⁻¹' Set.Iic y = {x : ℝ | cdf ν x ≤ y} := rfl
  rw [hpre]
  rcases lt_or_ge y 0 with hy0 | hy0
  · have hemp : {x : ℝ | cdf ν x ≤ y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hy0.not_ge ((cdf_nonneg ν x).trans hx)
    have h0 : unitUniformMeasure (Set.Iic y) = ENNReal.ofReal (max 0 (min y 1)) := by
      rw [← ofReal_measureReal, measureReal_Iic_unitUniformMeasure]
    rw [hemp, measure_empty, h0, min_eq_left (hy0.le.trans zero_le_one), max_eq_left hy0.le,
      ENNReal.ofReal_zero]
  · rcases lt_or_ge y 1 with hy1 | hy1
    · rw [ν.cdf_sublevel_measure y hy1, ← ofReal_measureReal,
        measureReal_Iic_unitUniformMeasure, min_eq_left hy1.le, max_eq_right hy0]
    · have huniv : {x : ℝ | cdf ν x ≤ y} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ (cdf_le_one ν x).trans hy1
      rw [huniv, measure_univ, ← ofReal_measureReal, measureReal_Iic_unitUniformMeasure,
        min_eq_right hy1, max_eq_right zero_le_one, ENNReal.ofReal_one]

private def measurableEquivSplitInsert (ι α : Type*) [DecidableEq ι] [MeasurableSpace α]
    (ℓ : ι) : α × ({j : ι // j ≠ ℓ} → α) ≃ᵐ (ι → α) where
  toFun p := splitInsert ℓ p.1 p.2
  invFun f := (f ℓ, fun j ↦ f j.1)
  left_inv p := Prod.ext (splitInsert_self ℓ p.1 p.2)
    (funext fun j ↦ splitInsert_of_ne ℓ p.1 p.2 j.2)
  right_inv f := funext fun j ↦ by
    rcases eq_or_ne j ℓ with rfl | hj
    · simp
    · simp [splitInsert_of_ne ℓ _ _ hj]
  measurable_toFun := measurable_splitInsert ℓ
  measurable_invFun :=
    (measurable_pi_apply ℓ).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)

private lemma measurePreserving_splitInsert [Fintype ι] [DecidableEq ι] (ℓ : ι) :
    MeasurePreserving (measurableEquivSplitInsert ι ℝ ℓ)
      (unitUniformMeasure.prod (unitCubeMeasure {j : ι // j ≠ ℓ})) (unitCubeMeasure ι) := by
  have hmp0 := TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ unitUniformMeasure) ℓ
  let e := measurableEquivSplitInsert ι ℝ ℓ
  have hmp1 : MeasurePreserving e.symm (unitCubeMeasure ι)
      (unitUniformMeasure.prod (unitCubeMeasure {j : ι // j ≠ ℓ})) := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [unitCubeMeasure_eq_pi_unitUniformMeasure ι,
      unitCubeMeasure_eq_pi_unitUniformMeasure {j : ι // j ≠ ℓ}]
    exact hmp0.map_eq
  exact hmp1.symm

private lemma measurePreserving_splitInsert_pi [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (ℓ : ι) :
    MeasurePreserving (measurableEquivSplitInsert ι ℝ ℓ)
      ((μ ℓ).prod (Measure.pi fun j : {j : ι // j ≠ ℓ} ↦ μ j.1)) (Measure.pi μ) := by
  have hmp0 := TauCeti.measurePreserving_piSplitAt μ ℓ
  let e := measurableEquivSplitInsert ι ℝ ℓ
  have hmp1 : MeasurePreserving e.symm (Measure.pi μ)
      ((μ ℓ).prod (Measure.pi fun j : {j : ι // j ≠ ℓ} ↦ μ j.1)) :=
    ⟨e.symm.measurable, hmp0.map_eq⟩
  exact hmp1.symm

end CubesAndTransform

/-! ### 2. Multivariate Copula Densities and Induced Copulas -/

section CopulaDensity

/-- Predicate asserting that `c : (Fin d → ℝ) → ℝ` is a **`d`-dimensional copula density**:
integrable on `[0, 1]ᵈ`, nonnegative a.e. on `[0, 1]ᵈ`, integrating to `1` over `[0, 1]ᵈ`, and
having unit marginal integrals along every `(d - 1)`-dimensional coordinate slice for a.e.
`t ∈ [0, 1]`. -/
def IsMultivariateCopulaDensity (d : ℕ) (c : (Fin d → ℝ) → ℝ) : Prop :=
  Integrable c (unitCubeMeasure (Fin d)) ∧
    (0 ≤ᵐ[unitCubeMeasure (Fin d)] c) ∧
    (∫ u, c u ∂unitCubeMeasure (Fin d) = 1) ∧
    ∀ ℓ : Fin d, ∀ᵐ t ∂unitUniformMeasure,
      ∫ w, c (splitInsert ℓ t w) ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} = 1

/-- Definitional unfolding of `ProbabilityTheory.IsMultivariateCopulaDensity`. -/
theorem isMultivariateCopulaDensity_def (d : ℕ) (c : (Fin d → ℝ) → ℝ) :
    IsMultivariateCopulaDensity d c =
      (Integrable c (unitCubeMeasure (Fin d)) ∧
        (0 ≤ᵐ[unitCubeMeasure (Fin d)] c) ∧
        (∫ u, c u ∂unitCubeMeasure (Fin d) = 1) ∧
        ∀ ℓ : Fin d, ∀ᵐ t ∂unitUniformMeasure,
          ∫ w, c (splitInsert ℓ t w) ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} = 1) := (rfl)

/-- Characterization equivalence for `IsMultivariateCopulaDensity`. -/
@[simp, grind =]
theorem isMultivariateCopulaDensity_iff (d : ℕ) (c : (Fin d → ℝ) → ℝ) :
    IsMultivariateCopulaDensity d c ↔
      Integrable c (unitCubeMeasure (Fin d)) ∧
        (0 ≤ᵐ[unitCubeMeasure (Fin d)] c) ∧
        (∫ u, c u ∂unitCubeMeasure (Fin d) = 1) ∧
        ∀ ℓ : Fin d, ∀ᵐ t ∂unitUniformMeasure,
          ∫ w, c (splitInsert ℓ t w) ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} = 1 := Iff.rfl

/-- Constructor for `IsMultivariateCopulaDensity` (`d ≥ 1`) from integrability, nonnegativity on
`[0, 1]ᵈ`, and pointwise marginal integral identity `∫ w, c (splitInsert ℓ t w) = 1` for all
`t ∈ [0, 1]`. -/
theorem IsMultivariateCopulaDensity.of_forall_mem_Icc {d : ℕ} [NeZero d]
    {c : (Fin d → ℝ) → ℝ} (hint : Integrable c (unitCubeMeasure (Fin d)))
    (hnn : ∀ u ∈ copulaUnitCube (Fin d), 0 ≤ c u)
    (hmarg : ∀ (ℓ : Fin d) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∫ w, c (splitInsert ℓ t w) ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} = 1) :
    IsMultivariateCopulaDensity d c := by
  have hae_nn : 0 ≤ᵐ[unitCubeMeasure (Fin d)] c := by
    filter_upwards [ae_mem_copulaUnitCube (Fin d)] with u hu
    exact hnn u hu
  let ℓ₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hmp := measurePreserving_splitInsert ℓ₀
  have hint_prod : Integrable (fun p : ℝ × ({j : Fin d // j ≠ ℓ₀} → ℝ) ↦
      c (splitInsert ℓ₀ p.1 p.2))
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin d // j ≠ ℓ₀})) :=
    hmp.integrable_comp_of_integrable hint
  have htot : ∫ u, c u ∂unitCubeMeasure (Fin d) = 1 := by
    rw [← hmp.integral_comp' c]
    change ∫ p : ℝ × ({j : Fin d // j ≠ ℓ₀} → ℝ), c (splitInsert ℓ₀ p.1 p.2)
      ∂(unitUniformMeasure.prod (unitCubeMeasure {j : Fin d // j ≠ ℓ₀})) = 1
    rw [integral_prod _ hint_prod]
    calc ∫ t, ∫ w, c (splitInsert ℓ₀ t w) ∂unitCubeMeasure {j : Fin d // j ≠ ℓ₀}
          ∂unitUniformMeasure
        = ∫ _, (1 : ℝ) ∂unitUniformMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [ae_mem_Icc_unitUniformMeasure] with t ht
          exact hmarg ℓ₀ t ht
      _ = 1 := by simp
  refine ⟨hint, hae_nn, htot, fun ℓ ↦ ?_⟩
  filter_upwards [ae_mem_Icc_unitUniformMeasure] with t ht
  exact hmarg ℓ t ht

namespace IsMultivariateCopulaDensity

/-- Integrability of a copula density against `unitCubeMeasure (Fin d)`. -/
theorem integrable {d : ℕ} {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c) :
    Integrable c (unitCubeMeasure (Fin d)) := hc.1

/-- Almost-everywhere nonnegativity of a copula density on `unitCubeMeasure (Fin d)`. -/
theorem ae_nonneg {d : ℕ} {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c) :
    0 ≤ᵐ[unitCubeMeasure (Fin d)] c := hc.2.1

/-- Normalization integral `∫ u, c u ∂unitCubeMeasure (Fin d) = 1`. -/
theorem integral_eq_one {d : ℕ} {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c) :
    ∫ u, c u ∂unitCubeMeasure (Fin d) = 1 := hc.2.2.1

/-- Marginal slice integral `∫ w, c (splitInsert ℓ t w) = 1` for a.e. `t ∈ [0, 1]`. -/
theorem ae_marginal_integral_eq_one {d : ℕ} {c : (Fin d → ℝ) → ℝ}
    (hc : IsMultivariateCopulaDensity d c) (ℓ : Fin d) :
    ∀ᵐ t ∂unitUniformMeasure,
      ∫ w, c (splitInsert ℓ t w) ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} = 1 := hc.2.2.2 ℓ

/-- Canonical Borel probability measure on `Fin d → ℝ` induced by a copula density `c`. -/
def measure {d : ℕ} {c : (Fin d → ℝ) → ℝ} (_hc : IsMultivariateCopulaDensity d c) :
    Measure (Fin d → ℝ) :=
  (unitCubeMeasure (Fin d)).withDensity (fun u ↦ ENNReal.ofReal (c u))

/-- Definitional unfolding of `IsMultivariateCopulaDensity.measure`. -/
theorem measure_def {d : ℕ} {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c) :
    hc.measure = (unitCubeMeasure (Fin d)).withDensity (fun u ↦ ENNReal.ofReal (c u)) := (rfl)

/-- The measure `hc.measure` induced by any copula density is a probability measure. -/
theorem isProbabilityMeasure_measure {d : ℕ} {c : (Fin d → ℝ) → ℝ}
    (hc : IsMultivariateCopulaDensity d c) : IsProbabilityMeasure hc.measure := by
  refine ⟨?_⟩
  rw [measure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hc.integrable hc.ae_nonneg, hc.integral_eq_one,
    ENNReal.ofReal_one]

/-- Expectation against `hc.measure` equals the `c`-weighted integral over
`unitCubeMeasure (Fin d)`. -/
theorem integral_measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c) (g : (Fin d → ℝ) → E) :
    ∫ u, g u ∂hc.measure = ∫ u, c u • g u ∂unitCubeMeasure (Fin d) :=
  TauCeti.Probability.integral_withDensity_ofReal hc.integrable.aemeasurable hc.ae_nonneg g

/-- Almost every point under `hc.measure` lies in `copulaOpenCube (Fin d)`. -/
theorem ae_mem_copulaOpenCube {d : ℕ} {c : (Fin d → ℝ) → ℝ}
    (hc : IsMultivariateCopulaDensity d c) :
    ∀ᵐ u ∂hc.measure, u ∈ copulaOpenCube (Fin d) := by
  rw [measure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ProbabilityTheory.ae_mem_copulaOpenCube (Fin d))

/-- Every one-dimensional coordinate marginal of `hc.measure` equals `unitUniformMeasure`. -/
theorem map_eval_measure {d : ℕ} {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c)
    (ℓ : Fin d) : hc.measure.map (fun u ↦ u ℓ) = unitUniformMeasure := by
  refine Measure.ext fun s hs ↦ ?_
  have hpre_meas : MeasurableSet ((fun u : Fin d → ℝ ↦ u ℓ) ⁻¹' s) :=
    (measurable_pi_apply ℓ) hs
  have hae_s : 0 ≤ᵐ[(unitCubeMeasure (Fin d)).restrict ((fun u : Fin d → ℝ ↦ u ℓ) ⁻¹' s)] c :=
    ae_restrict_of_ae hc.ae_nonneg
  rw [Measure.map_apply (measurable_pi_apply ℓ) hs, measure_def, withDensity_apply _ hpre_meas,
    ← ofReal_integral_eq_lintegral_ofReal hc.integrable.integrableOn hae_s]
  let e := measurableEquivSplitInsert (Fin d) ℝ ℓ
  have hmp := measurePreserving_splitInsert ℓ
  have hcomp_int : Integrable (fun p : ℝ × ({j : Fin d // j ≠ ℓ} → ℝ) ↦
      c (splitInsert ℓ p.1 p.2))
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin d // j ≠ ℓ})) :=
    hmp.integrable_comp_of_integrable hc.integrable
  have hpre_eq : e ⁻¹' ((fun u : Fin d → ℝ ↦ u ℓ) ⁻¹' s) = s ×ˢ Set.univ := by
    ext ⟨t, w⟩; simp [e, measurableEquivSplitInsert]
  have hint_eq :
      (∫ u in (fun u : Fin d → ℝ ↦ u ℓ) ⁻¹' s, c u ∂unitCubeMeasure (Fin d)) =
        unitUniformMeasure.real s := by
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding c ((fun u : Fin d → ℝ ↦ u ℓ) ⁻¹' s),
      hpre_eq]
    change ∫ p in s ×ˢ Set.univ, c (splitInsert ℓ p.1 p.2)
      ∂(unitUniformMeasure.prod (unitCubeMeasure {j : Fin d // j ≠ ℓ})) =
        unitUniformMeasure.real s
    rw [setIntegral_prod _ (hcomp_int.integrableOn (s := s ×ˢ Set.univ))]
    calc ∫ t in s, ∫ w in Set.univ, c (splitInsert ℓ t w)
          ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} ∂unitUniformMeasure
        = ∫ t in s, ∫ w, c (splitInsert ℓ t w)
          ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} ∂unitUniformMeasure := by
            simp [Measure.restrict_univ]
      _ = ∫ _t in s, (1 : ℝ) ∂unitUniformMeasure :=
          setIntegral_congr_ae hs (by
            filter_upwards [hc.ae_marginal_integral_eq_one ℓ] with t ht _
            exact ht)
      _ = unitUniformMeasure.real s := by simp
  rw [hint_eq, ofReal_measureReal]

/-- Every one-dimensional marginal of `hc.measure` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_map_eval {d : ℕ} {c : (Fin d → ℝ) → ℝ}
    (hc : IsMultivariateCopulaDensity d c) (ℓ : Fin d) :
    NullSingletonClass (hc.measure.map (fun u ↦ u ℓ)) := by
  rw [hc.map_eval_measure ℓ]; infer_instance

/-- The bundled `MultivariateCopula d` induced by a multivariate copula density `c` via Sklar's
theorem applied to `hc.measure`. -/
def copula {d : ℕ} {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c) :
    MultivariateCopula d :=
  @multivariateSklarCopula d hc.measure hc.isProbabilityMeasure_measure
    hc.nullSingletonClass_map_eval

/-- Definitional unfolding of `IsMultivariateCopulaDensity.copula`. -/
theorem copula_def {d : ℕ} {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c) :
    hc.copula = @multivariateSklarCopula d hc.measure hc.isProbabilityMeasure_measure
      hc.nullSingletonClass_map_eval := (rfl)

/-- Evaluation of `hc.copula u` as the integral of `c` over the lower box `∏ i, [0, u i]` (or
`Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ))`). -/
@[simp, grind =]
theorem copula_apply {d : ℕ} {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c)
    (u : Fin d → unitInterval) :
    hc.copula u =
      ∫ x in Set.univ.pi (fun i ↦ Set.Iic (u i : ℝ)), c x ∂unitCubeMeasure (Fin d) := by
  let _ := hc.isProbabilityMeasure_measure
  let _ := hc.nullSingletonClass_map_eval
  rw [copula_def, multivariateSklarCopula_apply]
  have hae : ({x : Fin d → ℝ | ∀ i, cdfUnit (hc.measure.map (fun y ↦ y i)) (x i) ≤ u i} :
      Set (Fin d → ℝ)) =ᵐ[hc.measure] Set.univ.pi (fun i ↦ Set.Iic (u i : ℝ)) := by
    have hmem : ∀ᵐ x ∂hc.measure, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
      rw [measure_def]
      exact (withDensity_absolutelyContinuous _ _).ae_le
        (by
          filter_upwards [ae_mem_copulaUnitCube (Fin d)] with x hx i
          exact (mem_copulaUnitCube_iff.mp hx i))
    filter_upwards [hmem] with x hx
    simp only [Set.mem_univ_pi, Set.mem_Iic]
    refine forall_congr' fun i ↦ ?_
    rw [hc.map_eval_measure i, cdfUnit_unitUniformMeasure, Set.projIcc_of_mem zero_le_one (hx i)]
    exact Subtype.coe_le_coe.symm
  rw [measureReal_congr hae, measure_def]
  have hmeas_box : MeasurableSet (Set.univ.pi (fun i : Fin d ↦ Set.Iic (u i : ℝ))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_restrict_of_ae hc.ae_nonneg) hmeas_box hc.integrable.aemeasurable.restrict

/-- For `d ≥ 1` (`[NeZero d]`), the canonical copula measure `(hc.copula).measure` coincides with
`hc.measure`. -/
theorem measure_copula_eq {d : ℕ} [NeZero d] {c : (Fin d → ℝ) → ℝ}
    (hc : IsMultivariateCopulaDensity d c) : hc.copula.measure = hc.measure := by
  let _ := hc.isProbabilityMeasure_measure
  let _ := hc.nullSingletonClass_map_eval
  symm
  rw [MultivariateCopula.eq_measure_iff_forall_Iic]
  intro x
  have hIic : hc.measure.real (Set.Iic x) =
      hc.copula (fun i ↦ cdfUnit (hc.measure.map (fun y ↦ y i)) (x i)) :=
    measureReal_Iic_eq_multivariateSklarCopula hc.measure x
  rw [hIic]
  congr 1; ext i
  rw [hc.map_eval_measure i, cdfUnit_unitUniformMeasure]

end IsMultivariateCopulaDensity

/-- A bundled **multivariate `d`-copula density** on `Fin d → ℝ`. -/
@[ext]
structure MultivariateCopulaDensity (d : ℕ) where
  /-- The underlying density function `(Fin d → ℝ) → ℝ`. -/
  toFun : (Fin d → ℝ) → ℝ
  /-- Certificate that `toFun` satisfies `IsMultivariateCopulaDensity d`. -/
  isMultivariateCopulaDensity' : IsMultivariateCopulaDensity d toFun

namespace MultivariateCopulaDensity

/-- Underlying function projection of a bundled copula density. -/
@[coe]
def coeFn {d : ℕ} (c : MultivariateCopulaDensity d) : (Fin d → ℝ) → ℝ := c.toFun

/-- Coercion of `MultivariateCopulaDensity d` to `(Fin d → ℝ) → ℝ`. -/
instance instCoeFun {d : ℕ} : CoeFun (MultivariateCopulaDensity d) (fun _ ↦ (Fin d → ℝ) → ℝ) :=
  ⟨coeFn⟩

/-- Coercion of `toFun` agrees with function application. -/
@[simp, grind =]
theorem toFun_eq_coe {d : ℕ} (c : MultivariateCopulaDensity d) : c.toFun = c := (rfl)

/-- Construct a bundled `MultivariateCopulaDensity d` from a proof of
`IsMultivariateCopulaDensity`. -/
def ofIsMultivariateCopulaDensity {d : ℕ} (c : (Fin d → ℝ) → ℝ)
    (hc : IsMultivariateCopulaDensity d c) : MultivariateCopulaDensity d :=
  ⟨c, hc⟩

/-- Pointwise evaluation of `MultivariateCopulaDensity.ofIsMultivariateCopulaDensity`. -/
@[simp, grind =]
theorem ofIsMultivariateCopulaDensity_apply {d : ℕ} (c : (Fin d → ℝ) → ℝ)
    (hc : IsMultivariateCopulaDensity d c) (u : Fin d → ℝ) :
    ofIsMultivariateCopulaDensity c hc u = c u := (rfl)

/-- Every bundled `MultivariateCopulaDensity d` satisfies `IsMultivariateCopulaDensity d`. -/
theorem isMultivariateCopulaDensity {d : ℕ} (c : MultivariateCopulaDensity d) :
    IsMultivariateCopulaDensity d c := c.isMultivariateCopulaDensity'

/-- Canonical Borel probability measure associated to `c : MultivariateCopulaDensity d`. -/
def measure {d : ℕ} (c : MultivariateCopulaDensity d) : Measure (Fin d → ℝ) :=
  c.isMultivariateCopulaDensity.measure

/-- Definitional unfolding of `MultivariateCopulaDensity.measure`. -/
theorem measure_def {d : ℕ} (c : MultivariateCopulaDensity d) :
    c.measure = (unitCubeMeasure (Fin d)).withDensity (fun u ↦ ENNReal.ofReal (c u)) := (rfl)

/-- Canonical `IsProbabilityMeasure` instance for `c.measure`. -/
instance instIsProbabilityMeasure {d : ℕ} (c : MultivariateCopulaDensity d) :
    IsProbabilityMeasure c.measure :=
  c.isMultivariateCopulaDensity.isProbabilityMeasure_measure

/-- The bundled `MultivariateCopula d` induced by `c : MultivariateCopulaDensity d`. -/
def copula {d : ℕ} (c : MultivariateCopulaDensity d) : MultivariateCopula d :=
  c.isMultivariateCopulaDensity.copula

/-- The constant-one **independence copula density** on `[0, 1]ᵈ`. -/
def indep (d : ℕ) : MultivariateCopulaDensity d where
  toFun _ := 1
  isMultivariateCopulaDensity' :=
    ⟨integrable_const 1, ae_of_all _ fun _ ↦ zero_le_one, by simp, fun _ ↦
      ae_of_all _ fun _ ↦ by simp⟩

/-- Pointwise evaluation of `MultivariateCopulaDensity.indep`. -/
@[simp, grind =]
theorem indep_apply (d : ℕ) (u : Fin d → ℝ) : indep d u = 1 := (rfl)

/-- The induced copula of `MultivariateCopulaDensity.indep d` is `MultivariateCopula.indep d`. -/
@[simp]
theorem copula_indep (d : ℕ) : (indep d).copula = MultivariateCopula.indep d := by
  ext u
  rw [copula, IsMultivariateCopulaDensity.copula_apply]
  have hsub : Set.univ.pi (fun i : Fin d ↦ Set.Iic (u i : ℝ)) ∩ copulaUnitCube (Fin d) =
      Set.univ.pi (fun i : Fin d ↦ Set.Icc (0 : ℝ) (u i : ℝ)) := by
    ext x
    simp only [mem_inter_iff, mem_univ_pi, mem_Iic, mem_copulaUnitCube_iff, mem_Icc]
    exact ⟨fun ⟨hx1, hx2⟩ i ↦ ⟨(hx2 i).1, hx1 i⟩,
      fun hx ↦ ⟨fun i ↦ (hx i).2, fun i ↦ ⟨(hx i).1, (hx i).2.trans (unitInterval.le_one (u i))⟩⟩⟩
  simp_rw [indep_apply]
  simp only [setIntegral_const, smul_eq_mul, mul_one, MultivariateCopula.indep_apply]
  rw [unitCubeMeasure_eq_restrict_copulaUnitCube, Measure.real_def,
    Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic), hsub, volume_pi,
    Measure.pi_pi]
  simp_rw [Real.volume_Icc, sub_zero, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (unitInterval.nonneg _)]

/-- Convex mixture `(1 - t) c₁ + t c₂` of two copula densities (`t ∈ unitInterval`). -/
def mix {d : ℕ} (t : unitInterval) (c₁ c₂ : MultivariateCopulaDensity d) :
    MultivariateCopulaDensity d where
  toFun u := (1 - (t : ℝ)) * c₁ u + (t : ℝ) * c₂ u
  isMultivariateCopulaDensity' := by
    have h1 := c₁.isMultivariateCopulaDensity
    have h2 := c₂.isMultivariateCopulaDensity
    have hint : Integrable (fun u ↦ (1 - (t : ℝ)) * c₁ u + (t : ℝ) * c₂ u)
        (unitCubeMeasure (Fin d)) :=
      (h1.integrable.const_mul _).add (h2.integrable.const_mul _)
    have hnn : 0 ≤ᵐ[unitCubeMeasure (Fin d)] fun u ↦ (1 - (t : ℝ)) * c₁ u + (t : ℝ) * c₂ u := by
      filter_upwards [h1.ae_nonneg, h2.ae_nonneg] with u hu1 hu2
      exact add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg t) hu1)
        (mul_nonneg (unitInterval.nonneg t) hu2)
    have htot : ∫ u, ((1 - (t : ℝ)) * c₁ u + (t : ℝ) * c₂ u) ∂unitCubeMeasure (Fin d) = 1 := by
      rw [integral_add (h1.integrable.const_mul _) (h2.integrable.const_mul _),
        integral_const_mul, integral_const_mul, h1.integral_eq_one, h2.integral_eq_one]
      ring
    refine ⟨hint, hnn, htot, fun ℓ ↦ ?_⟩
    have hmp := measurePreserving_splitInsert ℓ
    have hcomp1 : Integrable (fun p : ℝ × ({j : Fin d // j ≠ ℓ} → ℝ) ↦
        c₁ (splitInsert ℓ p.1 p.2))
        (unitUniformMeasure.prod (unitCubeMeasure {j : Fin d // j ≠ ℓ})) :=
      hmp.integrable_comp_of_integrable h1.integrable
    have hcomp2 : Integrable (fun p : ℝ × ({j : Fin d // j ≠ ℓ} → ℝ) ↦
        c₂ (splitInsert ℓ p.1 p.2))
        (unitUniformMeasure.prod (unitCubeMeasure {j : Fin d // j ≠ ℓ})) :=
      hmp.integrable_comp_of_integrable h2.integrable
    filter_upwards [h1.ae_marginal_integral_eq_one ℓ, h2.ae_marginal_integral_eq_one ℓ,
      hcomp1.prod_right_ae, hcomp2.prod_right_ae] with s hs1 hs2 hint1 hint2
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul, hs1, hs2]
    ring

/-- Pointwise evaluation of `MultivariateCopulaDensity.mix`. -/
@[simp, grind =]
theorem mix_apply {d : ℕ} (t : unitInterval) (c₁ c₂ : MultivariateCopulaDensity d)
    (u : Fin d → ℝ) :
    mix t c₁ c₂ u = (1 - (t : ℝ)) * c₁ u + (t : ℝ) * c₂ u := (rfl)

end MultivariateCopulaDensity

/-! ### 3. Fubini Product Factorization on `unitCubeMeasure` and Multivariate FGM Density -/

section FubiniUnitCube

/-- Fubini product factorization on `unitCubeMeasure κ`: the integral of a coordinatewise product
`∏ i, g i (u i)` against `unitCubeMeasure κ` equals the product of the 1D interval integrals
`∫ t in (0 : ℝ)..1, g i t`. -/
theorem integral_prod_unitCubeMeasure {κ : Type*} [Fintype κ] (g : κ → ℝ → ℝ) :
    ∫ u : κ → ℝ, (∏ i : κ, g i (u i)) ∂unitCubeMeasure κ =
      ∏ i : κ, ∫ t in (0 : ℝ)..1, g i t := by
  rw [unitCubeMeasure_eq_pi_unitUniformMeasure, integral_fintype_prod_eq_prod]
  simp_rw [integral_unitUniformMeasure]

/-- Integrability of a coordinatewise product `∏ i, g i (u i)` against `unitCubeMeasure κ` when
each `g i` is integrable on `[0, 1]`. -/
theorem integrable_prod_unitCubeMeasure {κ : Type*} [Fintype κ] {g : κ → ℝ → ℝ}
    (hg : ∀ i, IntegrableOn (g i) (Set.Icc (0 : ℝ) 1)) :
    Integrable (fun u : κ → ℝ ↦ ∏ i : κ, g i (u i)) (unitCubeMeasure κ) := by
  rw [unitCubeMeasure_eq_pi_unitUniformMeasure]
  exact Integrable.fintype_prod fun i ↦ unitUniformMeasure_def ▸ hg i

/-- Set integral over a box `Set.univ.pi s` of a coordinatewise product against
`unitCubeMeasure κ` factors as the product of 1D set integrals over `s i` against
`unitUniformMeasure`. -/
theorem setIntegral_univ_pi_prod_unitCubeMeasure {κ : Type*} [Fintype κ] (s : κ → Set ℝ)
    (g : κ → ℝ → ℝ) :
    ∫ u in Set.univ.pi s, (∏ i : κ, g i (u i)) ∂unitCubeMeasure κ =
      ∏ i : κ, ∫ t in s i, g i t ∂unitUniformMeasure := by
  rw [unitCubeMeasure_eq_pi_unitUniformMeasure,
    Measure.restrict_pi_pi (fun _ : κ ↦ unitUniformMeasure) s]
  exact integral_fintype_prod_eq_prod (μ := fun i ↦ unitUniformMeasure.restrict (s i)) g

end FubiniUnitCube

namespace MultivariateCopulaDensity

private lemma prod_splitInsert_eq {d : ℕ} (ℓ : Fin d) (t : ℝ)
    (w : {j : Fin d // j ≠ ℓ} → ℝ) (φ : ℝ → ℝ) :
    (∏ i : Fin d, φ (splitInsert ℓ t w i)) =
      φ t * ∏ j : {j : Fin d // j ≠ ℓ}, φ (w j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ φ (splitInsert ℓ t w i))
    (Finset.mem_univ ℓ), splitInsert_self]
  congr 1
  refine Finset.prod_bij
    (fun (i : Fin d) hi ↦ (⟨i, (Finset.mem_erase.mp hi).1⟩ : {j : Fin d // j ≠ ℓ}))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ h; simpa [Subtype.ext_iff] using h
  · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
  · intro i hi; simp [splitInsert_of_ne ℓ t w (Finset.mem_erase.mp hi).1]

private lemma intervalIntegral_one_sub_two_mul :
    ∫ t in (0 : ℝ)..1, (1 - 2 * t) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * t) t :=
    fun t _ ↦ ((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x).intervalIntegrable 0 1)]
  ring

private lemma intervalIntegral_one_sub_two_mul_Iic (u : unitInterval) :
    ∫ t in Set.Iic (u : ℝ), (1 - 2 * t) ∂unitUniformMeasure = (u : ℝ) * (1 - (u : ℝ)) := by
  rw [unitUniformMeasure_def, Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic (u : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (u : ℝ) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨htu, ht0, _⟩ ↦ ⟨ht0, htu⟩,
      fun ⟨ht0, htu⟩ ↦ ⟨htu, ht0, htu.trans (unitInterval.le_one u)⟩⟩
  rw [hinter, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (unitInterval.nonneg u)]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (u : ℝ),
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * t) t :=
    fun t _ ↦ ((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x).intervalIntegrable 0 (u : ℝ))]
  ring

/-- The **multivariate Farlie–Gumbel–Morgenstern (FGM) `d`-copula density**
`c^{FGM}_θ(u) = 1 + θ * ∏ i, (1 - 2 * u i)` for `d ≥ 2` (`[d.AtLeastTwo]`) and
`θ ∈ [-1, 1]`. -/
def fgm {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    MultivariateCopulaDensity d where
  toFun u := 1 + θ * ∏ i : Fin d, (1 - 2 * u i)
  isMultivariateCopulaDensity' := by
    let _ : NeZero d := ⟨by have := Nat.AtLeastTwo.prop (n := d); omega⟩
    have hint : Integrable (fun u : Fin d → ℝ ↦ 1 + θ * ∏ i : Fin d, (1 - 2 * u i))
        (unitCubeMeasure (Fin d)) :=
      (integrable_const 1).add ((integrable_prod_unitCubeMeasure fun _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t).continuousOn.integrableOn_Icc).const_mul
        θ)
    have hnn : ∀ u ∈ copulaUnitCube (Fin d), 0 ≤ 1 + θ * ∏ i : Fin d, (1 - 2 * u i) := by
      intro u hu
      have hu' := mem_copulaUnitCube_iff.mp hu
      have hfactor : ∀ i : Fin d, |1 - 2 * u i| ≤ 1 := fun i ↦
        abs_le.mpr ⟨by linarith [(hu' i).2], by linarith [(hu' i).1]⟩
      have hprod : |∏ i : Fin d, (1 - 2 * u i)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hfactor i
      have hmul : |θ * ∏ i : Fin d, (1 - 2 * u i)| ≤ 1 := by
        rw [abs_mul]
        calc |θ| * |∏ i : Fin d, (1 - 2 * u i)| ≤ 1 * 1 :=
              mul_le_mul (abs_le.mpr hθ) hprod (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith [(abs_le.mp hmul).1]
    refine IsMultivariateCopulaDensity.of_forall_mem_Icc hint hnn fun ℓ t _ ↦ ?_
    have hrewrite :
        (fun w : {j : Fin d // j ≠ ℓ} → ℝ ↦
            1 + θ * ∏ i : Fin d, (1 - 2 * splitInsert ℓ t w i)) =
          fun w ↦ 1 + (θ * (1 - 2 * t)) * ∏ j : {j : Fin d // j ≠ ℓ}, (1 - 2 * w j) := by
      ext w
      rw [prod_splitInsert_eq ℓ t w (fun s ↦ 1 - 2 * s)]
      ring
    have hint_w : Integrable
        (fun w : {j : Fin d // j ≠ ℓ} → ℝ ↦ ∏ j : {j : Fin d // j ≠ ℓ}, (1 - 2 * w j))
        (unitCubeMeasure {j : Fin d // j ≠ ℓ}) :=
      integrable_prod_unitCubeMeasure fun _ ↦
        (by fun_prop : Continuous fun s : ℝ ↦ 1 - 2 * s).continuousOn.integrableOn_Icc
    have hnonempty : Nonempty {j : Fin d // j ≠ ℓ} := by
      have hd2 : 2 ≤ d := Nat.AtLeastTwo.prop
      rcases eq_or_ne ℓ ⟨0, by omega⟩ with rfl | hℓ0
      · exact ⟨⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
      · exact ⟨⟨⟨0, by omega⟩, hℓ0.symm⟩⟩
    obtain ⟨j₀⟩ := hnonempty
    have hprod0 : ∫ w : {j : Fin d // j ≠ ℓ} → ℝ,
        (∏ j : {j : Fin d // j ≠ ℓ}, (1 - 2 * w j))
        ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} = 0 := by
      rw [integral_prod_unitCubeMeasure (g := fun _ s ↦ 1 - 2 * s)]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) intervalIntegral_one_sub_two_mul
    rw [hrewrite, integral_add (integrable_const 1) (hint_w.const_mul _),
      integral_const_mul, hprod0, mul_zero, add_zero, integral_const, smul_eq_mul, mul_one,
      probReal_univ]

/-- Pointwise evaluation of `MultivariateCopulaDensity.fgm`. -/
@[simp, grind =]
theorem fgm_apply {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (u : Fin d → ℝ) :
    fgm (d := d) θ hθ u = 1 + θ * ∏ i : Fin d, (1 - 2 * u i) := (rfl)

/-- The multivariate FGM copula density is continuous everywhere on `Fin d → ℝ`. -/
theorem continuous_fgm {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    Continuous (fgm (d := d) θ hθ) := by
  change Continuous fun u : Fin d → ℝ ↦ 1 + θ * ∏ i : Fin d, (1 - 2 * u i)
  fun_prop

/-- At `θ = 0`, the multivariate FGM copula density reduces to
`MultivariateCopulaDensity.indep d`. -/
@[simp]
theorem fgm_zero {d : ℕ} [d.AtLeastTwo]
    (hθ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩) :
    fgm (d := d) 0 hθ = indep d := by
  ext u; simp

/-- Strict positivity of `MultivariateCopulaDensity.fgm θ hθ` on the closed hypercube `[0, 1]ᵈ`
when `θ ∈ (-1, 1)`. -/
theorem fgm_pos_of_mem_copulaUnitCube {d : ℕ} [d.AtLeastTwo] {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1) {u : Fin d → ℝ} (hu : u ∈ copulaUnitCube (Fin d)) :
    0 < fgm (d := d) θ ⟨hθ.1.le, hθ.2.le⟩ u := by
  have hθ' : θ ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ
  change 0 < fgm (d := d) θ hθ' u
  rw [fgm_apply]
  have hu' := mem_copulaUnitCube_iff.mp hu
  have hprod : |∏ i : Fin d, (1 - 2 * u i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦
      abs_le.mpr ⟨by linarith [(hu' i).2], by linarith [(hu' i).1]⟩
  have hmul : |θ * ∏ i : Fin d, (1 - 2 * u i)| < 1 := by
    rw [abs_mul]
    calc |θ| * |∏ i : Fin d, (1 - 2 * u i)| ≤ |θ| * 1 :=
          mul_le_mul_of_nonneg_left hprod (abs_nonneg θ)
      _ = |θ| := mul_one _
      _ < 1 := abs_lt.mpr hθ
  linarith [(abs_lt.mp hmul).1]

/-- Strict positivity of `MultivariateCopulaDensity.fgm θ hθ` on the open hypercube `(0, 1)ᵈ`
for every `θ ∈ [-1, 1]`. -/
theorem fgm_pos_of_mem_copulaOpenCube {d : ℕ} [d.AtLeastTwo] {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {u : Fin d → ℝ} (hu : u ∈ copulaOpenCube (Fin d)) :
    0 < fgm (d := d) θ hθ u := by
  rw [fgm_apply]
  have hu' := mem_copulaOpenCube_iff.mp hu
  have hfactor : ∀ i : Fin d, |1 - 2 * u i| < 1 := fun i ↦
    abs_lt.mpr ⟨by linarith [(hu' i).2], by linarith [(hu' i).1]⟩
  let i₀ : Fin d := ⟨0, by have := Nat.AtLeastTwo.prop (n := d); omega⟩
  have hprod : |∏ i : Fin d, (1 - 2 * u i)| < 1 := by
    rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ (fun i ↦ |1 - 2 * u i|)
      (Finset.mem_univ i₀)]
    calc |1 - 2 * u i₀| * ∏ i ∈ Finset.univ.erase i₀, |1 - 2 * u i|
        ≤ |1 - 2 * u i₀| * 1 := mul_le_mul_of_nonneg_left
            (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ (hfactor i).le)
            (abs_nonneg _)
      _ = |1 - 2 * u i₀| := mul_one _
      _ < 1 := hfactor i₀
  have hmul : |θ * ∏ i : Fin d, (1 - 2 * u i)| < 1 := by
    rw [abs_mul]
    by_cases hθ0 : θ = 0
    · simp [hθ0]
    · calc |θ| * |∏ i : Fin d, (1 - 2 * u i)| < |θ| * 1 :=
            mul_lt_mul_of_pos_left hprod (abs_pos.mpr hθ0)
        _ = |θ| := mul_one _
        _ ≤ 1 := abs_le.mpr hθ
  linarith [(abs_lt.mp hmul).1]

/-- The bundled `MultivariateCopula d` induced by `MultivariateCopulaDensity.fgm θ hθ` equals
`MultivariateCopula.fgm θ hθ`. -/
@[simp]
theorem copula_fgm {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm (d := d) θ hθ).copula = MultivariateCopula.fgm θ hθ := by
  ext u
  rw [copula, IsMultivariateCopulaDensity.copula_apply]
  simp_rw [fgm_apply]
  let s : Fin d → Set ℝ := fun i ↦ Set.Iic (u i : ℝ)
  have hint_prod : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, (1 - 2 * x i))
      ((unitCubeMeasure (Fin d)).restrict (Set.univ.pi s)) :=
    (integrable_prod_unitCubeMeasure fun _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t).continuousOn.integrableOn_Icc).restrict
  rw [integral_add (integrable_const (1 : ℝ)) (hint_prod.const_mul θ), integral_const_mul,
    setIntegral_univ_pi_prod_unitCubeMeasure s (fun _ t ↦ 1 - 2 * t)]
  have hconst : ∫ _x in Set.univ.pi s, (1 : ℝ) ∂unitCubeMeasure (Fin d) =
      ∏ i : Fin d, (u i : ℝ) := by
    have h1 := setIntegral_univ_pi_prod_unitCubeMeasure s (fun _ _ ↦ (1 : ℝ))
    simp only [Finset.prod_const_one] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [s, measureReal_Iic_unitUniformMeasure_of_mem_Icc
      (Set.mem_Icc.mpr ⟨(u i).2.1, (u i).2.2⟩)]
  have hfgm_prod :
      ∏ i : Fin d, ∫ t in s i, (1 - 2 * t) ∂unitUniformMeasure =
        ∏ i : Fin d, (u i : ℝ) * (1 - (u i : ℝ)) :=
    Finset.prod_congr rfl fun i _ ↦ intervalIntegral_one_sub_two_mul_Iic (u i)
  rw [hconst, hfgm_prod, MultivariateCopula.fgm_apply]
  rw [Finset.prod_mul_distrib]
  ring

end MultivariateCopulaDensity

/-! ### 4. `[0, 1]`-Boundedness Collapse and Non-Tautology / Unboundedness Witnesses -/

/-- Any multivariate copula density satisfying `c ≤ 1` a.e. on `[0, 1]ᵈ` equals `1` a.e. on
`[0, 1]ᵈ`. -/
theorem ae_eq_one_of_isMultivariateCopulaDensity_of_ae_le_one {d : ℕ} {c : (Fin d → ℝ) → ℝ}
    (hc : IsMultivariateCopulaDensity d c) (hle : c ≤ᵐ[unitCubeMeasure (Fin d)] 1) :
    c =ᵐ[unitCubeMeasure (Fin d)] 1 := by
  have hint_sub : Integrable (fun u ↦ 1 - c u) (unitCubeMeasure (Fin d)) :=
    (integrable_const 1).sub hc.integrable
  have hnn_sub : 0 ≤ᵐ[unitCubeMeasure (Fin d)] fun u ↦ 1 - c u :=
    hle.mono fun u hu ↦ sub_nonneg.mpr hu
  have hint_zero : ∫ u, (1 - c u) ∂unitCubeMeasure (Fin d) = 0 := by
    rw [integral_sub (integrable_const 1) hc.integrable, hc.integral_eq_one, integral_const,
      smul_eq_mul, mul_one, probReal_univ, sub_self]
  have hae0 : (fun u ↦ 1 - c u) =ᵐ[unitCubeMeasure (Fin d)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn_sub hint_sub).mp hint_zero
  exact hae0.mono fun u hu ↦ by
    simp only [Pi.zero_apply] at hu
    exact (sub_eq_zero.mp hu).symm

/-- Non-tautology witness: for every `d ≥ 1` (`[NeZero d]`), there exists a continuous
nonnegative function on `[0, 1]ᵈ` integrating to `1` that is not a copula density. -/
theorem exists_not_isMultivariateCopulaDensity (d : ℕ) [NeZero d] :
    ∃ c : (Fin d → ℝ) → ℝ, Continuous c ∧ (∀ u ∈ copulaUnitCube (Fin d), 0 ≤ c u) ∧
      ∫ u, c u ∂unitCubeMeasure (Fin d) = 1 ∧ ¬ IsMultivariateCopulaDensity d c := by
  let ℓ₀ : Fin d := ⟨0, NeZero.pos d⟩
  refine ⟨fun u ↦ 2 * u ℓ₀, by fun_prop, fun u hu ↦ ?_, ?_, fun hc ↦ ?_⟩
  · have := (mem_copulaUnitCube_iff.mp hu ℓ₀).1
    linarith
  · have hprod : (fun u : Fin d → ℝ ↦ 2 * u ℓ₀) =
        fun u ↦ ∏ i : Fin d, if i = ℓ₀ then 2 * u i else 1 := by
      ext u
      rw [Finset.prod_ite_eq' Finset.univ ℓ₀ (fun i ↦ 2 * u i)]
      simp
    rw [hprod, integral_prod_unitCubeMeasure (g := fun i t ↦ if i = ℓ₀ then 2 * t else 1)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    split_ifs with hi
    · rw [intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := fun t _ ↦
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable 0 1)]
      norm_num
    · simp
  · have hae := hc.ae_marginal_integral_eq_one ℓ₀
    have hae_eval : ∀ᵐ t ∂unitUniformMeasure, 2 * t = 1 := by
      filter_upwards [hae] with t ht
      simpa using ht
    have hnull : unitUniformMeasure {t : ℝ | 2 * t ≠ 1} = 0 := ae_iff.mp hae_eval
    have hset : {t : ℝ | 2 * t ≠ 1} = ({(1 / 2 : ℝ)} : Set ℝ)ᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun h ht ↦ h (by linarith), fun h ht ↦ h (by linarith)⟩
    rw [hset, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_singleton, measure_univ, tsub_zero] at hnull
    exact one_ne_zero hnull

/-- For every `d ≥ 2` (`[d.AtLeastTwo]`), there exists a multivariate copula density strictly
exceeding `1` on `copulaOpenCube (Fin d)`, demonstrating that copula densities need not map into
`[0, 1]`. -/
theorem exists_copulaDensity_gt_one (d : ℕ) [d.AtLeastTwo] :
    ∃ (c : MultivariateCopulaDensity d) (u : Fin d → ℝ),
      u ∈ copulaOpenCube (Fin d) ∧ 1 < c u := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨MultivariateCopulaDensity.fgm (d := d) (1 / 2) hhalf, fun _ ↦ 1 / 4,
    mem_copulaOpenCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [MultivariateCopulaDensity.fgm_apply (hθ := hhalf)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

end CopulaDensity

/-! ### 5. Sklar's Density Factorization Theorem -/

section SklarDensity

/-- The **Sklar joint probability density** on `Fin d → ℝ` induced by univariate marginal
densities `f : Fin d → ℝ → ℝ` (with marginal CDFs
`F_i(x) = cdf (volume.withDensity (ENNReal.ofReal ∘ f i)) x`) and copula density
`c : (Fin d → ℝ) → ℝ`. -/
def sklarJointPDF {d : ℕ} (f : Fin d → ℝ → ℝ) (c : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  (∏ i : Fin d, f i (y i)) *
    c (fun i ↦ cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) (y i))

/-- Definitional unfolding of `ProbabilityTheory.sklarJointPDF`. -/
theorem sklarJointPDF_def {d : ℕ} (f : Fin d → ℝ → ℝ) (c : (Fin d → ℝ) → ℝ) :
    sklarJointPDF f c = fun y : Fin d → ℝ ↦
      (∏ i : Fin d, f i (y i)) *
        c (fun i ↦ cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) (y i)) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.sklarJointPDF`. -/
@[simp, grind =]
theorem sklarJointPDF_apply {d : ℕ} (f : Fin d → ℝ → ℝ) (c : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) :
    sklarJointPDF f c y = (∏ i : Fin d, f i (y i)) *
      c (fun i ↦ cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) (y i)) := (rfl)

/-- The Borel measure on `Fin d → ℝ` with density `sklarJointPDF f c` with respect to Lebesgue
measure. -/
def sklarJointMeasure {d : ℕ} (f : Fin d → ℝ → ℝ) (c : (Fin d → ℝ) → ℝ) : Measure (Fin d → ℝ) :=
  (volume : Measure (Fin d → ℝ)).withDensity (fun y ↦ ENNReal.ofReal (sklarJointPDF f c y))

/-- Definitional unfolding of `ProbabilityTheory.sklarJointMeasure`. -/
theorem sklarJointMeasure_def {d : ℕ} (f : Fin d → ℝ → ℝ) (c : (Fin d → ℝ) → ℝ) :
    sklarJointMeasure f c =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (sklarJointPDF f c y)) := (rfl)

private lemma isProbabilityMeasure_withDensity_ofReal {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ x, g x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hg_one, ENNReal.ofReal_one]

private lemma nullSingletonClass_withDensity_volume (ρ : ℝ → ℝ≥0∞) :
    NullSingletonClass (volume.withDensity ρ) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume ρ (measure_singleton x)⟩

private lemma ae_all_nonneg_eval {d : ℕ} {f : Fin d → ℝ → ℝ} (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) :
    ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)), ∀ i : Fin d, 0 ≤ f i (y i) := by
  rw [ae_all_iff]
  intro i
  rw [volume_pi]
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure ℝ)) i).ae
    (hf_nn i)

private lemma ae_nonneg_prod_eval {d : ℕ} {f : Fin d → ℝ → ℝ} (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) :
    0 ≤ᵐ[volume] fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i) :=
  (ae_all_nonneg_eval hf_nn).mono fun _ hy ↦ Finset.prod_nonneg fun i _ ↦ hy i

private lemma aemeasurable_prod_eval {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf_int : ∀ i, Integrable (f i) volume) :
    AEMeasurable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i)) volume :=
  Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦ by
    rw [volume_pi]
    exact (hf_int i).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure ℝ)) i)

private lemma pi_withDensity_eq_withDensity_prod {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf_int : ∀ i, Integrable (f i) volume) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_one : ∀ i, ∫ x, f i x = 1) :
    Measure.pi (fun i ↦ (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f i x))) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (∏ i : Fin d, f i (y i))) := by
  have _ : ∀ i, IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) :=
    fun i ↦ isProbabilityMeasure_withDensity_ofReal (hf_int i) (hf_nn i) (hf_one i)
  have hae_ofReal : (fun y : Fin d → ℝ ↦ ENNReal.ofReal (∏ i : Fin d, f i (y i))) =ᵐ[volume]
      fun y ↦ ∏ i : Fin d, ENNReal.ofReal (f i (y i)) :=
    (ae_all_nonneg_eval hf_nn).mono fun _ hy ↦ ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hy i
  rw [withDensity_congr_ae hae_ofReal]
  refine Measure.ext_pi fun s hs ↦ ?_
  rw [Measure.pi_pi, withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi,
    Measure.restrict_pi_pi]
  rw [TauCeti.lintegral_fintype_prod_eq_prod₀
    (μ := fun i ↦ (volume : Measure ℝ).restrict (s i))
    (f := fun i x ↦ ENNReal.ofReal (f i x))
    (fun i ↦ (hf_int i).aemeasurable.ennreal_ofReal.restrict)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i)]

private def sklarMarginal {d : ℕ} (f : Fin d → ℝ → ℝ) (i : Fin d) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (f i x)

private def sklarTransform {d : ℕ} (f : Fin d → ℝ → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ cdf (sklarMarginal f i) (y i)

private lemma measurable_sklarTransform {d : ℕ} (f : Fin d → ℝ → ℝ) :
    Measurable (sklarTransform f) :=
  measurable_pi_iff.mpr fun i ↦
    (monotone_cdf (sklarMarginal f i)).measurable.comp (measurable_pi_apply i)

private lemma map_cdf_pi_withDensity {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf_int : ∀ i, Integrable (f i) volume) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_one : ∀ i, ∫ x, f i x = 1) :
    (Measure.pi (sklarMarginal f)).map (sklarTransform f) = unitCubeMeasure (Fin d) := by
  have _ : ∀ i, IsProbabilityMeasure (sklarMarginal f i) :=
    fun i ↦ isProbabilityMeasure_withDensity_ofReal (hf_int i) (hf_nn i) (hf_one i)
  have _ : ∀ i, NullSingletonClass (sklarMarginal f i) :=
    fun i ↦ nullSingletonClass_withDensity_volume _
  have hmap := Measure.pi_map_pi (μ := sklarMarginal f)
    (f := fun i x ↦ cdf (sklarMarginal f i) x)
    (fun i ↦ (monotone_cdf (sklarMarginal f i)).measurable.aemeasurable)
  change (Measure.pi (sklarMarginal f)).map (fun y i ↦ cdf (sklarMarginal f i) (y i)) =
    unitCubeMeasure (Fin d)
  rw [hmap, unitCubeMeasure_eq_pi_unitUniformMeasure]
  congr 1; ext1 i
  exact map_cdf_eq_unitUniformMeasure (sklarMarginal f i)

private lemma integrable_comp_sklarTransform {d : ℕ} {f : Fin d → ℝ → ℝ}
    {c c' : (Fin d → ℝ) → ℝ} (hf_int : ∀ i, Integrable (f i) volume)
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_one : ∀ i, ∫ x, f i x = 1)
    (hc_int : Integrable c (unitCubeMeasure (Fin d)))
    (hc'_meas : Measurable c') (hc_ae : c =ᵐ[unitCubeMeasure (Fin d)] c') :
    Integrable (fun y ↦ c' (sklarTransform f y)) (Measure.pi (sklarMarginal f)) := by
  have hc'_int : Integrable c' (unitCubeMeasure (Fin d)) := hc_int.congr hc_ae
  rw [← map_cdf_pi_withDensity hf_int hf_nn hf_one] at hc'_int
  exact (integrable_map_measure hc'_meas.aestronglyMeasurable
    (measurable_sklarTransform f).aemeasurable).mp hc'_int

private lemma ae_sklarJointPDF_eq_mk {d : ℕ} {f : Fin d → ℝ → ℝ} {c : (Fin d → ℝ) → ℝ}
    (hf_int : ∀ i, Integrable (f i) volume) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_one : ∀ i, ∫ x, f i x = 1) (hc : IsMultivariateCopulaDensity d c) :
    let c' := hc.integrable.aemeasurable.mk c
    (sklarJointPDF f c =ᵐ[volume] fun y ↦ (∏ i : Fin d, f i (y i)) * c' (sklarTransform f y)) ∧
      (0 ≤ᵐ[volume] sklarJointPDF f c) := by
  intro c'
  have _ : ∀ i, IsProbabilityMeasure (sklarMarginal f i) :=
    fun i ↦ isProbabilityMeasure_withDensity_ofReal (hf_int i) (hf_nn i) (hf_one i)
  let Pi_marg : Measure (Fin d → ℝ) := Measure.pi (sklarMarginal f)
  have hPi_eq : Pi_marg = (volume : Measure (Fin d → ℝ)).withDensity
      (fun y ↦ ENNReal.ofReal (∏ i : Fin d, f i (y i))) :=
    pi_withDensity_eq_withDensity_prod hf_int hf_nn hf_one
  have hmap_Φ : Pi_marg.map (sklarTransform f) = unitCubeMeasure (Fin d) :=
    map_cdf_pi_withDensity hf_int hf_nn hf_one
  have hΦ_meas : Measurable (sklarTransform f) := measurable_sklarTransform f
  have hbad_null : unitCubeMeasure (Fin d) {u | c u ≠ c' u ∨ c u < 0} = 0 := by
    rw [show {u | c u ≠ c' u ∨ c u < 0} = {u | ¬ (c u = c' u ∧ 0 ≤ c u)} by
      ext u; simp only [Set.mem_ofPred_eq, ne_eq, not_and, not_le]; tauto, ← ae_iff]
    filter_upwards [hc.integrable.aemeasurable.ae_eq_mk, hc.ae_nonneg] with u hu1 hu2
    exact ⟨hu1, hu2⟩
  obtain ⟨T, hsubT, hT_meas, hT_null⟩ := exists_measurable_superset_of_null hbad_null
  have hpre_null : Pi_marg (sklarTransform f ⁻¹' T) = 0 := by
    rw [← hmap_Φ, Measure.map_apply hΦ_meas hT_meas] at hT_null
    exact hT_null
  rw [hPi_eq, withDensity_apply _ (hΦ_meas hT_meas)] at hpre_null
  have hprod_ae_meas : AEMeasurable (fun y : Fin d → ℝ ↦ ENNReal.ofReal (∏ i : Fin d, f i (y i)))
      volume :=
    (aemeasurable_prod_eval hf_int).ennreal_ofReal
  have hae_outside_or_zero : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)),
      y ∈ sklarTransform f ⁻¹' T → ENNReal.ofReal (∏ i : Fin d, f i (y i)) = 0 :=
    (setLIntegral_eq_zero_iff' (hΦ_meas hT_meas) hprod_ae_meas.restrict).mp hpre_null
  have hae_nn_prod := ae_nonneg_prod_eval hf_nn
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_outside_or_zero, hae_nn_prod] with y hyT hyn
    by_cases hmem : y ∈ sklarTransform f ⁻¹' T
    · have hof := hyT hmem
      rw [ENNReal.ofReal_eq_zero] at hof
      have hp0 : ∏ i : Fin d, f i (y i) = 0 := le_antisymm hof hyn
      simp [sklarJointPDF_apply, hp0]
    · have hnot : sklarTransform f y ∉ {u | c u ≠ c' u ∨ c u < 0} := fun hm ↦ hmem (hsubT hm)
      simp only [Set.mem_ofPred_eq, not_or, not_ne_iff, not_lt] at hnot
      rw [sklarJointPDF_apply]
      exact congrArg ((∏ i : Fin d, f i (y i)) * ·) hnot.1
  · filter_upwards [hae_outside_or_zero, hae_nn_prod] with y hyT hyn
    by_cases hmem : y ∈ sklarTransform f ⁻¹' T
    · have hof := hyT hmem
      rw [ENNReal.ofReal_eq_zero] at hof
      have hp0 : ∏ i : Fin d, f i (y i) = 0 := le_antisymm hof hyn
      simp [sklarJointPDF_apply, hp0]
    · have hnot : sklarTransform f y ∉ {u | c u ≠ c' u ∨ c u < 0} := fun hm ↦ hmem (hsubT hm)
      simp only [Set.mem_ofPred_eq, not_or, not_ne_iff, not_lt] at hnot
      exact mul_nonneg hyn hnot.2

/-- Integrability of `sklarJointPDF f c` with respect to Lebesgue measure on `Fin d → ℝ`. -/
theorem integrable_sklarJointPDF {d : ℕ} {f : Fin d → ℝ → ℝ} {c : (Fin d → ℝ) → ℝ}
    (hf_int : ∀ i, Integrable (f i) volume) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_one : ∀ i, ∫ x, f i x = 1) (hc : IsMultivariateCopulaDensity d c) :
    Integrable (sklarJointPDF f c) volume := by
  let c' := hc.integrable.aemeasurable.mk c
  have hint_comp := integrable_comp_sklarTransform hf_int hf_nn hf_one hc.integrable
    hc.integrable.aemeasurable.measurable_mk hc.integrable.aemeasurable.ae_eq_mk
  have hPi_eq : Measure.pi (sklarMarginal f) = (volume : Measure (Fin d → ℝ)).withDensity
      (fun y ↦ ENNReal.ofReal (∏ i : Fin d, f i (y i))) :=
    pi_withDensity_eq_withDensity_prod hf_int hf_nn hf_one
  rw [hPi_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (aemeasurable_prod_eval hf_int) (ae_nonneg_prod_eval hf_nn)] at hint_comp
  exact hint_comp.congr (ae_sklarJointPDF_eq_mk hf_int hf_nn hf_one hc).1.symm

/-- Almost-everywhere nonnegativity of `sklarJointPDF f c` with respect to Lebesgue measure. -/
theorem ae_nonneg_sklarJointPDF {d : ℕ} {f : Fin d → ℝ → ℝ} {c : (Fin d → ℝ) → ℝ}
    (hf_int : ∀ i, Integrable (f i) volume) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_one : ∀ i, ∫ x, f i x = 1) (hc : IsMultivariateCopulaDensity d c) :
    0 ≤ᵐ[volume] sklarJointPDF f c :=
  (ae_sklarJointPDF_eq_mk hf_int hf_nn hf_one hc).2

/-- Integral normalization `∫ y, sklarJointPDF f c y = 1` over `Fin d → ℝ`. -/
theorem integral_sklarJointPDF_eq_one {d : ℕ} {f : Fin d → ℝ → ℝ} {c : (Fin d → ℝ) → ℝ}
    (hf_int : ∀ i, Integrable (f i) volume) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_one : ∀ i, ∫ x, f i x = 1) (hc : IsMultivariateCopulaDensity d c) :
    ∫ y, sklarJointPDF f c y = 1 := by
  let c' := hc.integrable.aemeasurable.mk c
  have hPi_eq : Measure.pi (sklarMarginal f) = (volume : Measure (Fin d → ℝ)).withDensity
      (fun y ↦ ENNReal.ofReal (∏ i : Fin d, f i (y i))) :=
    pi_withDensity_eq_withDensity_prod hf_int hf_nn hf_one
  calc ∫ y, sklarJointPDF f c y
      = ∫ y, (∏ i : Fin d, f i (y i)) • c' (sklarTransform f y) ∂volume :=
        integral_congr_ae (ae_sklarJointPDF_eq_mk hf_int hf_nn hf_one hc).1
    _ = ∫ y, c' (sklarTransform f y) ∂(Measure.pi (sklarMarginal f)) := by
        rw [hPi_eq]
        exact (TauCeti.Probability.integral_withDensity_ofReal (aemeasurable_prod_eval hf_int)
          (ae_nonneg_prod_eval hf_nn) (fun y ↦ c' (sklarTransform f y))).symm
    _ = ∫ u, c' u ∂unitCubeMeasure (Fin d) := by
        rw [← map_cdf_pi_withDensity hf_int hf_nn hf_one,
          integral_map (measurable_sklarTransform f).aemeasurable
            hc.integrable.aemeasurable.measurable_mk.aestronglyMeasurable]
    _ = ∫ u, c u ∂unitCubeMeasure (Fin d) :=
        integral_congr_ae hc.integrable.aemeasurable.ae_eq_mk.symm
    _ = 1 := hc.integral_eq_one

/-- `sklarJointMeasure f c` is a probability measure on `Fin d → ℝ`. -/
theorem isProbabilityMeasure_sklarJointMeasure {d : ℕ} {f : Fin d → ℝ → ℝ}
    {c : (Fin d → ℝ) → ℝ} (hf_int : ∀ i, Integrable (f i) volume) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_one : ∀ i, ∫ x, f i x = 1) (hc : IsMultivariateCopulaDensity d c) :
    IsProbabilityMeasure (sklarJointMeasure f c) := by
  refine ⟨?_⟩
  rw [sklarJointMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_sklarJointPDF hf_int hf_nn hf_one hc)
      (ae_nonneg_sklarJointPDF hf_int hf_nn hf_one hc),
    integral_sklarJointPDF_eq_one hf_int hf_nn hf_one hc, ENNReal.ofReal_one]

/-- Pushing `sklarJointMeasure f c` forward along the probability integral transform `Φ` yields
`hc.measure`. -/
theorem map_cdf_sklarJointMeasure {d : ℕ} {f : Fin d → ℝ → ℝ} {c : (Fin d → ℝ) → ℝ}
    (hf_int : ∀ i, Integrable (f i) volume) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_one : ∀ i, ∫ x, f i x = 1) (hc : IsMultivariateCopulaDensity d c) :
    (sklarJointMeasure f c).map
        (fun y i ↦ cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) (y i)) =
      hc.measure := by
  classical
  let _ := isProbabilityMeasure_sklarJointMeasure hf_int hf_nn hf_one hc
  let _ := hc.isProbabilityMeasure_measure
  let c' := hc.integrable.aemeasurable.mk c
  have hΦ_meas : Measurable (sklarTransform f) := measurable_sklarTransform f
  have hc'_meas : Measurable c' := hc.integrable.aemeasurable.measurable_mk
  have hmap_Φ : (Measure.pi (sklarMarginal f)).map (sklarTransform f) = unitCubeMeasure (Fin d) :=
    map_cdf_pi_withDensity hf_int hf_nn hf_one
  have hPi_eq : Measure.pi (sklarMarginal f) = (volume : Measure (Fin d → ℝ)).withDensity
      (fun y ↦ ENNReal.ofReal (∏ i : Fin d, f i (y i))) :=
    pi_withDensity_eq_withDensity_prod hf_int hf_nn hf_one
  change (sklarJointMeasure f c).map (sklarTransform f) = hc.measure
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hΦ_meas hA, ← ofReal_measureReal (s := sklarTransform f ⁻¹' A),
    ← ofReal_measureReal (s := A), sklarJointMeasure_def,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_restrict_of_ae (ae_nonneg_sklarJointPDF hf_int hf_nn hf_one hc)) (hΦ_meas hA)
      (integrable_sklarJointPDF hf_int hf_nn hf_one hc).aemeasurable.restrict,
    IsMultivariateCopulaDensity.measure_def, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_restrict_of_ae hc.ae_nonneg) hA hc.integrable.aemeasurable.restrict]
  congr 1
  have hind :
      ∫ y in sklarTransform f ⁻¹' A, sklarJointPDF f c y =
        ∫ y, (sklarTransform f ⁻¹' A).indicator
          (fun z ↦ (∏ i : Fin d, f i (z i)) * c' (sklarTransform f z)) y := by
    rw [← integral_indicator (hΦ_meas hA)]
    exact integral_congr_ae
      ((ae_sklarJointPDF_eq_mk hf_int hf_nn hf_one hc).1.mono fun y hy ↦ by
        rw [Set.indicator_apply, Set.indicator_apply]
        split_ifs
        · exact hy
        · rfl)
  have hind_pi :
      ∫ y, (sklarTransform f ⁻¹' A).indicator
          (fun z ↦ (∏ i : Fin d, f i (z i)) * c' (sklarTransform f z)) y =
        ∫ y, (A.indicator c') (sklarTransform f y) ∂(Measure.pi (sklarMarginal f)) := by
    have hsplit : (fun y : Fin d → ℝ ↦
          (sklarTransform f ⁻¹' A).indicator
            (fun z ↦ (∏ i : Fin d, f i (z i)) * c' (sklarTransform f z)) y) =
        fun y ↦ (∏ i : Fin d, f i (y i)) • ((A.indicator c') (sklarTransform f y)) := by
      ext y; by_cases hy : sklarTransform f y ∈ A <;> simp [hy]
    rw [hsplit, hPi_eq]
    exact (TauCeti.Probability.integral_withDensity_ofReal (aemeasurable_prod_eval hf_int)
      (ae_nonneg_prod_eval hf_nn) (fun y ↦ (A.indicator c') (sklarTransform f y))).symm
  have hrhs : ∫ u in A, c u ∂unitCubeMeasure (Fin d) =
      ∫ u, A.indicator c' u ∂(Measure.pi (sklarMarginal f)).map (sklarTransform f) := by
    rw [hmap_Φ, ← integral_indicator hA]
    exact integral_congr_ae (hc.integrable.aemeasurable.ae_eq_mk.mono fun u hu ↦ by
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs
      · exact hu
      · rfl)
  rw [hind, hind_pi, hrhs, integral_map hΦ_meas.aemeasurable
    ((hc'_meas.indicator hA).aestronglyMeasurable)]

/-- Each 1D coordinate marginal of `sklarJointMeasure f c` coincides with the prescribed marginal
density measure `volume.withDensity (ENNReal.ofReal ∘ f ℓ)`. -/
theorem map_eval_sklarJointMeasure {d : ℕ} {f : Fin d → ℝ → ℝ} {c : (Fin d → ℝ) → ℝ}
    (hf_int : ∀ i, Integrable (f i) volume) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_one : ∀ i, ∫ x, f i x = 1) (hc : IsMultivariateCopulaDensity d c) (ℓ : Fin d) :
    (sklarJointMeasure f c).map (fun y ↦ y ℓ) =
      (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f ℓ x)) := by
  classical
  let _ := isProbabilityMeasure_sklarJointMeasure hf_int hf_nn hf_one hc
  have hprob : ∀ i, IsProbabilityMeasure (sklarMarginal f i) :=
    fun i ↦ isProbabilityMeasure_withDensity_ofReal (hf_int i) (hf_nn i) (hf_one i)
  have _ : ∀ i, NullSingletonClass (sklarMarginal f i) :=
    fun i ↦ nullSingletonClass_withDensity_volume _
  let Pi_rest : Measure ({j : Fin d // j ≠ ℓ} → ℝ) := Measure.pi fun j ↦ sklarMarginal f j.1
  let Φ_rest : ({j : Fin d // j ≠ ℓ} → ℝ) → ({j : Fin d // j ≠ ℓ} → ℝ) :=
    fun w j ↦ cdf (sklarMarginal f j.1) (w j)
  let c' := hc.integrable.aemeasurable.mk c
  have hc'_meas : Measurable c' := hc.integrable.aemeasurable.measurable_mk
  have hΦ_meas : Measurable (sklarTransform f) := measurable_sklarTransform f
  have hΦ_rest_meas : Measurable Φ_rest :=
    measurable_pi_iff.mpr fun j ↦
      (monotone_cdf (sklarMarginal f j.1)).measurable.comp (measurable_pi_apply j)
  have hmap_rest : Pi_rest.map Φ_rest = unitCubeMeasure {j : Fin d // j ≠ ℓ} := by
    have hm := Measure.pi_map_pi (μ := fun j : {j : Fin d // j ≠ ℓ} ↦ sklarMarginal f j.1)
      (f := fun j x ↦ cdf (sklarMarginal f j.1) x)
      (fun j ↦ (monotone_cdf (sklarMarginal f j.1)).measurable.aemeasurable)
    rw [hm, unitCubeMeasure_eq_pi_unitUniformMeasure]
    congr 1; ext1 j
    exact map_cdf_eq_unitUniformMeasure (sklarMarginal f j.1)
  have hmap_ℓ : (sklarMarginal f ℓ).map (cdf (sklarMarginal f ℓ)) = unitUniformMeasure :=
    map_cdf_eq_unitUniformMeasure (sklarMarginal f ℓ)
  have hPi_eq : Measure.pi (sklarMarginal f) = (volume : Measure (Fin d → ℝ)).withDensity
      (fun y ↦ ENNReal.ofReal (∏ i : Fin d, f i (y i))) :=
    pi_withDensity_eq_withDensity_prod hf_int hf_nn hf_one
  have hae_slice : ∀ᵐ u ∂unitUniformMeasure,
      ∫ w', c' (splitInsert ℓ u w') ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} = 1 := by
    have hmp_s := measurePreserving_splitInsert ℓ
    have hae_pair : ∀ᵐ p ∂(unitUniformMeasure.prod (unitCubeMeasure {j : Fin d // j ≠ ℓ})),
        c (splitInsert ℓ p.1 p.2) = c' (splitInsert ℓ p.1 p.2) :=
      hmp_s.quasiMeasurePreserving.ae hc.integrable.aemeasurable.ae_eq_mk
    have hae_nested : ∀ᵐ u ∂unitUniformMeasure, ∀ᵐ w' ∂unitCubeMeasure {j : Fin d // j ≠ ℓ},
        c (splitInsert ℓ u w') = c' (splitInsert ℓ u w') :=
      Measure.ae_ae_of_ae_prod hae_pair
    filter_upwards [hc.ae_marginal_integral_eq_one ℓ, hae_nested] with u hu huw
    rw [← hu]
    exact integral_congr_ae (huw.mono fun _ h ↦ h.symm)
  have hae_t : ∀ᵐ t ∂(sklarMarginal f ℓ),
      ∫ w', c' (splitInsert ℓ (cdf (sklarMarginal f ℓ) t) w')
        ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} = 1 := by
    have hqmp : QuasiMeasurePreserving (cdf (sklarMarginal f ℓ))
        (sklarMarginal f ℓ) unitUniformMeasure := by
      rw [← hmap_ℓ]
      exact (monotone_cdf (sklarMarginal f ℓ)).measurable.quasiMeasurePreserving (μ := _)
    exact hqmp.ae hae_slice
  refine Measure.ext fun s hs ↦ ?_
  have hpre_meas : MeasurableSet ((fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s) :=
    (measurable_pi_apply ℓ) hs
  change (sklarJointMeasure f c).map (fun y ↦ y ℓ) s = sklarMarginal f ℓ s
  rw [Measure.map_apply (measurable_pi_apply ℓ) hs,
    ← ofReal_measureReal (s := (fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s),
    ← ofReal_measureReal (s := s), sklarJointMeasure_def,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_restrict_of_ae (ae_nonneg_sklarJointPDF hf_int hf_nn hf_one hc)) hpre_meas
      (integrable_sklarJointPDF hf_int hf_nn hf_one hc).aemeasurable.restrict,
    sklarMarginal, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_restrict_of_ae (hf_nn ℓ)) hs (hf_int ℓ).aemeasurable.restrict]
  congr 1
  have hc'_pi : Integrable (fun y ↦ c' (sklarTransform f y)) (Measure.pi (sklarMarginal f)) :=
    integrable_comp_sklarTransform hf_int hf_nn hf_one hc.integrable hc'_meas
      hc.integrable.aemeasurable.ae_eq_mk
  let e_split := measurableEquivSplitInsert (Fin d) ℝ ℓ
  have hmp_split := measurePreserving_splitInsert_pi (sklarMarginal f) ℓ
  have hsplit_int : Integrable (fun p : ℝ × ({j : Fin d // j ≠ ℓ} → ℝ) ↦
      c' (sklarTransform f (splitInsert ℓ p.1 p.2))) ((sklarMarginal f ℓ).prod Pi_rest) :=
    hmp_split.integrable_comp_of_integrable hc'_pi
  have hpre_split : e_split ⁻¹' ((fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s) = s ×ˢ Set.univ := by
    ext ⟨t, w⟩; simp [e_split, measurableEquivSplitInsert]
  have hΦ_split (t : ℝ) (w : {j : Fin d // j ≠ ℓ} → ℝ) :
      sklarTransform f (splitInsert ℓ t w) =
        splitInsert ℓ (cdf (sklarMarginal f ℓ) t) (Φ_rest w) := by
    ext j
    rcases eq_or_ne j ℓ with rfl | hj <;> simp [sklarTransform, Φ_rest, *]
  have hind :
      ∫ y in (fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s, sklarJointPDF f c y =
        ∫ y in (fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s,
          c' (sklarTransform f y) ∂(Measure.pi (sklarMarginal f)) := by
    have h1 : ∫ y in (fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s, sklarJointPDF f c y =
        ∫ y, ((fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s).indicator
          (fun z ↦ (∏ i : Fin d, f i (z i)) * c' (sklarTransform f z)) y := by
      rw [← integral_indicator hpre_meas]
      exact integral_congr_ae
        ((ae_sklarJointPDF_eq_mk hf_int hf_nn hf_one hc).1.mono fun y hy ↦ by
          rw [Set.indicator_apply, Set.indicator_apply]
          split_ifs
          · exact hy
          · rfl)
    have h2 : ∫ y, ((fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s).indicator
          (fun z ↦ (∏ i : Fin d, f i (z i)) * c' (sklarTransform f z)) y =
        ∫ y, (((fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s).indicator
          (fun z ↦ c' (sklarTransform f z))) y ∂(Measure.pi (sklarMarginal f)) := by
      have hsp : (fun y : Fin d → ℝ ↦
            ((fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s).indicator
              (fun z ↦ (∏ i : Fin d, f i (z i)) * c' (sklarTransform f z)) y) =
          fun y ↦ (∏ i : Fin d, f i (y i)) •
            (((fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s).indicator
              (fun z ↦ c' (sklarTransform f z)) y) := by
        ext y; by_cases hy : y ℓ ∈ s <;> simp [hy]
      rw [hsp, hPi_eq]
      exact (TauCeti.Probability.integral_withDensity_ofReal (aemeasurable_prod_eval hf_int)
        (ae_nonneg_prod_eval hf_nn)
        (fun y ↦ ((fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s).indicator
          (fun z ↦ c' (sklarTransform f z)) y)).symm
    rw [h1, h2, integral_indicator hpre_meas]
  rw [hind, ← hmp_split.setIntegral_preimage_emb e_split.measurableEmbedding
    (fun y ↦ c' (sklarTransform f y)) ((fun y : Fin d → ℝ ↦ y ℓ) ⁻¹' s), hpre_split]
  change ∫ p in s ×ˢ Set.univ, c' (sklarTransform f (splitInsert ℓ p.1 p.2))
      ∂((sklarMarginal f ℓ).prod Pi_rest) =
    ∫ x in s, f ℓ x
  rw [setIntegral_prod _ (hsplit_int.integrableOn (s := s ×ˢ Set.univ))]
  calc ∫ t in s, ∫ w in Set.univ, c' (sklarTransform f (splitInsert ℓ t w)) ∂Pi_rest
        ∂(sklarMarginal f ℓ)
      = ∫ t in s, ∫ w, c' (splitInsert ℓ (cdf (sklarMarginal f ℓ) t) (Φ_rest w)) ∂Pi_rest
          ∂(sklarMarginal f ℓ) := by
          simp_rw [Measure.restrict_univ, hΦ_split]
    _ = ∫ t in s, ∫ w', c' (splitInsert ℓ (cdf (sklarMarginal f ℓ) t) w')
          ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} ∂(sklarMarginal f ℓ) := by
          refine setIntegral_congr_fun hs fun t _ ↦ ?_
          rw [← hmap_rest, integral_map hΦ_rest_meas.aemeasurable]
          exact (hc'_meas.comp ((measurable_splitInsert ℓ).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    _ = ∫ _t in s, (1 : ℝ) ∂(sklarMarginal f ℓ) :=
          setIntegral_congr_ae hs (hae_t.mono fun t ht _ ↦ ht)
    _ = (sklarMarginal f ℓ).real s := by simp
    _ = ∫ x in s, f ℓ x :=
          TauCeti.Probability.measureReal_withDensity_ofReal
            (ae_restrict_of_ae (hf_nn ℓ)) hs (hf_int ℓ).aemeasurable.restrict

/-- **Sklar's density factorization theorem**: given univariate probability densities
`f : Fin d → ℝ → ℝ` and a multivariate copula density `c` (`IsMultivariateCopulaDensity d c`),
`sklarJointPDF f c` is an integrable nonnegative probability density on `Fin d → ℝ`, its induced
measure `sklarJointMeasure f c` has marginals `volume.withDensity (ENNReal.ofReal ∘ f ℓ)`, pushes
forward under the coordinatewise marginal CDF map to `hc.measure`, and has Sklar copula equal to
`hc.copula`. -/
theorem sklar_density_factorization {d : ℕ} {f : Fin d → ℝ → ℝ}
    {c : (Fin d → ℝ) → ℝ} (hf_int : ∀ i, Integrable (f i) volume)
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_one : ∀ i, ∫ x, f i x = 1)
    (hc : IsMultivariateCopulaDensity d c) :
    Integrable (sklarJointPDF f c) volume ∧
      (0 ≤ᵐ[volume] sklarJointPDF f c) ∧
      (∫ y, sklarJointPDF f c y = 1) ∧
      IsProbabilityMeasure (sklarJointMeasure f c) ∧
      (∀ ℓ : Fin d, (sklarJointMeasure f c).map (fun y ↦ y ℓ) =
        (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (f ℓ x)) ∧
      ((sklarJointMeasure f c).map
          (fun y i ↦ cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) (y i)) =
        hc.measure) ∧
      ∀ (hprob : IsProbabilityMeasure (sklarJointMeasure f c))
        (hatom : ∀ i, NullSingletonClass ((sklarJointMeasure f c).map (fun y ↦ y i))),
        @multivariateSklarCopula d (sklarJointMeasure f c) hprob hatom = hc.copula := by
  have hint := integrable_sklarJointPDF hf_int hf_nn hf_one hc
  have hnn := ae_nonneg_sklarJointPDF hf_int hf_nn hf_one hc
  have hone := integral_sklarJointPDF_eq_one hf_int hf_nn hf_one hc
  have hprob := isProbabilityMeasure_sklarJointMeasure hf_int hf_nn hf_one hc
  have hmarg := map_eval_sklarJointMeasure hf_int hf_nn hf_one hc
  have hmap := map_cdf_sklarJointMeasure hf_int hf_nn hf_one hc
  refine ⟨hint, hnn, hone, hprob, hmarg, hmap, fun hprob' hatom' ↦ ?_⟩
  ext u
  let _ := hprob'
  let _ := hatom'
  let _ := hc.isProbabilityMeasure_measure
  let _ := hc.nullSingletonClass_map_eval
  rw [multivariateSklarCopula_apply, IsMultivariateCopulaDensity.copula_apply]
  have hset_eq :
      {y : Fin d → ℝ | ∀ i, cdfUnit ((sklarJointMeasure f c).map (fun z ↦ z i)) (y i) ≤ u i} =
        sklarTransform f ⁻¹' (Set.univ.pi fun i : Fin d ↦ Set.Iic (u i : ℝ)) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Iic, ← Subtype.coe_le_coe,
      coe_cdfUnit, sklarTransform, sklarMarginal]
    refine forall_congr' fun i ↦ ?_
    rw [hmarg i]
  have hmeas_box : MeasurableSet (Set.univ.pi fun i : Fin d ↦ Set.Iic (u i : ℝ)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hmap' : (sklarJointMeasure f c).map (sklarTransform f) = hc.measure := hmap
  rw [hset_eq, measureReal_def,
    ← Measure.map_apply (measurable_sklarTransform f) hmeas_box, hmap',
    IsMultivariateCopulaDensity.measure_def, ← measureReal_def,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_restrict_of_ae hc.ae_nonneg) hmeas_box hc.integrable.aemeasurable.restrict]

/-- **Additive log-density factorization**: whenever all marginal densities and the copula density
are strictly positive at `y`, `Real.log (sklarJointPDF f c y)` decomposes additively as the sum
of marginal log-densities plus the log copula density at the marginal CDFs. -/
theorem log_sklarJointPDF_eq {d : ℕ} (f : Fin d → ℝ → ℝ) (c : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) (hf_pos : ∀ i, 0 < f i (y i))
    (hc_pos : 0 < c (fun i ↦ cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) (y i))) :
    Real.log (sklarJointPDF f c y) =
      (∑ i : Fin d, Real.log (f i (y i))) +
        Real.log (c (fun i ↦ cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) (y i))) := by
  rw [sklarJointPDF_apply, Real.log_mul (Finset.prod_pos fun i _ ↦ hf_pos i).ne' hc_pos.ne',
    Real.log_prod fun i _ ↦ (hf_pos i).ne']

end SklarDensity

end ProbabilityTheory

end
