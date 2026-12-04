module

public import PaperLib.Probability.Independence.MaxIdentifiability.MaxIndependence

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Min-Independence, Quasi-Independence, and 3-Variable Parity Gaussian Witnesses

This module develops upper-ray min-independence with multiplicative generator functions `β` taking
values in `(0, 1]` (negative upper-orthant dependence) and measurable-rectangle quasi-independence
with generator functionals `η` normalized to `1` on rectangles having a `Set.univ` factor
(equivalent for nonempty finite `ι` to mutual independence of all proper subfamilies, e.g.
pairwise independence for `Fin 3`), derives the associated bivariate survival and mixed min/max
rectangle formulas for three random variables, and constructs explicit full-support
non-independent standard Gaussian 3-tuples on `Fin 3 → ℝ` via signed parity perturbations
`parity3Weight ε`.

## Main definitions

* `PaperLib.ProbabilityTheory.IsMinIndepGenerator`: multiplicative min-independence generator
  predicate on `(ι → ℝ) → ℝ`.
* `PaperLib.ProbabilityTheory.IsMinIndepWith`: min-independence of a finite family with explicit
  generator `β`.
* `PaperLib.ProbabilityTheory.IsMinIndep`: existential min-independence predicate.
* `PaperLib.ProbabilityTheory.IsQuasiIndepGenerator`: quasi-independence generator predicate
  normalizing measurable rectangles with a `Set.univ` factor.
* `PaperLib.ProbabilityTheory.IsQuasiIndepWith`: quasi-independence of a finite family with
  explicit generator `η`.
* `PaperLib.ProbabilityTheory.IsQuasiIndep`: existential quasi-independence predicate.
* `PaperLib.ProbabilityTheory.parity3Weight`, `PaperLib.ProbabilityTheory.parity3Measure`,
  `PaperLib.ProbabilityTheory.parity3MaxMeasure`, `PaperLib.ProbabilityTheory.parity3MinMeasure`,
  `PaperLib.ProbabilityTheory.parity3MaxBeta`, `PaperLib.ProbabilityTheory.parity3MinBeta`,
  `PaperLib.ProbabilityTheory.parity3QuasiEta`: parameterized 3-variable parity-perturbed standard
  Gaussian measures and their generators.

## Main results

* `PaperLib.ProbabilityTheory.isMinIndepGenerator_def`,
  `PaperLib.ProbabilityTheory.isMinIndepGenerator_iff`,
  `PaperLib.ProbabilityTheory.isMinIndepGenerator_one`,
  `PaperLib.ProbabilityTheory.IsMinIndepGenerator.pos`,
  `PaperLib.ProbabilityTheory.IsMinIndepGenerator.le_one`,
  `PaperLib.ProbabilityTheory.IsMinIndepGenerator.tendsto`: basic bounds and `-∞` asymptotic limits
  for min-independence generators.
* `PaperLib.ProbabilityTheory.isMinIndepWith_def`,
  `PaperLib.ProbabilityTheory.isMinIndepWith_iff`,
  `PaperLib.ProbabilityTheory.IsMinIndepWith.isProbabilityMeasure`,
  `PaperLib.ProbabilityTheory.IsMinIndepWith.aemeasurable`,
  `PaperLib.ProbabilityTheory.IsMinIndepWith.generator`,
  `PaperLib.ProbabilityTheory.IsMinIndepWith.beta_pos`,
  `PaperLib.ProbabilityTheory.IsMinIndepWith.beta_le_one`,
  `PaperLib.ProbabilityTheory.IsMinIndepWith.tendsto_beta`,
  `PaperLib.ProbabilityTheory.IsMinIndepWith.measureReal_iInter_Ioi_eq`,
  `PaperLib.ProbabilityTheory.isMinIndep_def`, `PaperLib.ProbabilityTheory.isMinIndep_iff`,
  `PaperLib.ProbabilityTheory.IsMinIndepWith.isMinIndep`: min-independence projection API.
* `PaperLib.ProbabilityTheory.iIndepFun.isMinIndepWith_one`,
  `PaperLib.ProbabilityTheory.iIndepFun.isMinIndep`,
  `PaperLib.ProbabilityTheory.IsMinIndepWith.measureReal_min_gt_triple`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_min_gt_triple`: mutual independence implies
  min-independence with unit generator, and bivariate joint survival of pairwise minima.
* `PaperLib.ProbabilityTheory.isQuasiIndepGenerator_def`,
  `PaperLib.ProbabilityTheory.isQuasiIndepGenerator_iff`,
  `PaperLib.ProbabilityTheory.isQuasiIndepGenerator_one`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepGenerator.ne_zero`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepGenerator.eq_one_of_mem_univ`,
  `PaperLib.ProbabilityTheory.isQuasiIndepWith_def`,
  `PaperLib.ProbabilityTheory.isQuasiIndepWith_iff`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepWith.isProbabilityMeasure`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepWith.aemeasurable`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepWith.generator`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepWith.measureReal_iInter_eq`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepWith.measureReal_iInter_eq_of_univ`,
  `PaperLib.ProbabilityTheory.isQuasiIndep_def`, `PaperLib.ProbabilityTheory.isQuasiIndep_iff`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepWith.isQuasiIndep`,
  `PaperLib.ProbabilityTheory.iIndepFun.isQuasiIndepWith_one`,
  `PaperLib.ProbabilityTheory.iIndepFun.isQuasiIndep`: quasi-independence API and inclusion of
  mutually independent families.
* `PaperLib.ProbabilityTheory.IsQuasiIndepWith.measureReal_min_gt_and_max_le`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepWith.measureReal_min_gt_eq`,
  `PaperLib.ProbabilityTheory.IsQuasiIndepWith.measureReal_max_le_eq`: mixed min/max joint
  rectangle and marginal pairwise extremum formulas under quasi-independence.
* `PaperLib.ProbabilityTheory.parity3Weight_def`, `PaperLib.ProbabilityTheory.parity3Measure_def`,
  `PaperLib.ProbabilityTheory.parity3MaxMeasure_def`,
  `PaperLib.ProbabilityTheory.parity3MinMeasure_def`,
  `PaperLib.ProbabilityTheory.parity3MaxBeta_def`,
  `PaperLib.ProbabilityTheory.parity3MinBeta_def`,
  `PaperLib.ProbabilityTheory.parity3QuasiEta_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_parity3Measure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_parity3MaxMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_parity3MinMeasure`,
  `PaperLib.ProbabilityTheory.map_eval_parity3Measure`,
  `PaperLib.ProbabilityTheory.map_eval_parity3MaxMeasure`,
  `PaperLib.ProbabilityTheory.map_eval_parity3MinMeasure`,
  `PaperLib.ProbabilityTheory.support_parity3Measure`,
  `PaperLib.ProbabilityTheory.support_parity3MaxMeasure`,
  `PaperLib.ProbabilityTheory.support_parity3MinMeasure`,
  `PaperLib.ProbabilityTheory.support_map_eval_parity3Measure`,
  `PaperLib.ProbabilityTheory.support_map_eval_parity3MaxMeasure`,
  `PaperLib.ProbabilityTheory.support_map_eval_parity3MinMeasure`,
  `PaperLib.ProbabilityTheory.not_iIndepFun_parity3Measure`,
  `PaperLib.ProbabilityTheory.not_iIndepFun_parity3MaxMeasure`,
  `PaperLib.ProbabilityTheory.not_iIndepFun_parity3MinMeasure`,
  `PaperLib.ProbabilityTheory.isMaxIndepWith_parity3MaxMeasure`,
  `PaperLib.ProbabilityTheory.isMinIndepWith_parity3MinMeasure`,
  `PaperLib.ProbabilityTheory.isQuasiIndepWith_parity3MaxMeasure`: 3-variable parity-perturbed
  full-support standard Gaussian witnesses separating max-independence, min-independence, and
  quasi-independence from mutual independence.

## References

* A. P. Basu and J. K. Ghosh, *Identifiability of the multinormal and other distributions under
  competing risks model*, J. Multivariate Anal. **8** (1978), no. 3, 413–429,
  doi:10.1016/0047-259x(78)90064-7.
* A. A. Tsiatis, *A nonidentifiability aspect of the problem of competing risks*, Proc. Natl. Acad.
  Sci. USA **72** (1975), no. 1, 20–22, doi:10.1073/pnas.72.1.20.
* T. W. Anderson and S. G. Ghurye, *Identification of parameters by the distribution of a maximum
  random variable*, J. R. Stat. Soc. Ser. B **39** (1977), no. 3, 337–342,
  doi:10.1111/j.2517-6161.1977.tb01632.x.
* B. L. S. Prakasa Rao, *Identifiability in Stochastic Models*, Academic Press (1992),
  doi:10.1016/c2009-0-29097-0.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

private lemma measureReal_preimage_Ioi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (y : ℝ) :
    P.real (X ⁻¹' Set.Ioi y) = 1 - cdf (P.map X) y := by
  have hPX : IsProbabilityMeasure (P.map X) := inferInstance
  rw [← map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi,
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-! ### 1. Min-Independence Generators, Predicates, and Triple Minima -/

/-- A function `β : (ι → ℝ) → ℝ` is a **min-independence generator** if it takes values in
`(0, 1]` everywhere (enforcing negative upper-orthant dependence) and approaches `1` along every
coordinate ray as that coordinate tends to `-∞`. -/
def IsMinIndepGenerator {ι : Type*} (β : (ι → ℝ) → ℝ) : Prop :=
  (∀ x, β x ∈ Set.Ioc 0 1) ∧
    ∀ i x, Tendsto (fun t ↦ β (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) x i t))
      atBot (𝓝 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMinIndepGenerator`. -/
theorem isMinIndepGenerator_def {ι : Type*} (β : (ι → ℝ) → ℝ) :
    IsMinIndepGenerator β =
      ((∀ x, β x ∈ Set.Ioc 0 1) ∧
        ∀ i x, Tendsto (fun t ↦ β (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) x i t))
          atBot (𝓝 1)) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMinIndepGenerator`. -/
theorem isMinIndepGenerator_iff {ι : Type*} {β : (ι → ℝ) → ℝ} :
    IsMinIndepGenerator β ↔
      (∀ x, β x ∈ Set.Ioc 0 1) ∧
        ∀ i x, Tendsto (fun t ↦ β (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) x i t))
          atBot (𝓝 1) := by
  exact Iff.rfl

/-- The constant unit function `fun _ ↦ 1` is a min-independence generator. -/
theorem isMinIndepGenerator_one {ι : Type*} :
    IsMinIndepGenerator (fun _ : ι → ℝ ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ tendsto_const_nhds⟩

/-- A min-independence generator is strictly positive everywhere. -/
theorem IsMinIndepGenerator.pos {ι : Type*} {β : (ι → ℝ) → ℝ}
    (hβ : IsMinIndepGenerator β) (x : ι → ℝ) : 0 < β x :=
  (hβ.1 x).1

/-- A min-independence generator is bounded above by `1` everywhere. -/
theorem IsMinIndepGenerator.le_one {ι : Type*} {β : (ι → ℝ) → ℝ}
    (hβ : IsMinIndepGenerator β) (x : ι → ℝ) : β x ≤ 1 :=
  (hβ.1 x).2

/-- A min-independence generator tends to `1` along every coordinate as that coordinate goes to
`-∞`. -/
theorem IsMinIndepGenerator.tendsto {ι : Type*} [DecidableEq ι] {β : (ι → ℝ) → ℝ}
    (hβ : IsMinIndepGenerator β) (i : ι) (x : ι → ℝ) :
    Tendsto (fun t ↦ β (Function.update x i t)) atBot (𝓝 1) :=
  (hβ.2 i x).congr fun t ↦
    congrArg β (congrArg (fun d ↦ @Function.update ι (fun _ ↦ ℝ) d x i t) (Subsingleton.elim _ _))

/-- A finite family `X : ι → Ω → ℝ` is **min-independent with generator `β`** under `P` if `P` is
a probability measure, each `X i` is `P`-a.e. measurable, `β` is a min-independence generator, and
every strict upper orthant probability `P.real {ω | ∀ i, x i < X i ω}` factors as
`(∏ i, (1 - cdf (P.map (X i)) (x i))) * β x`. -/
def IsMinIndepWith {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) (β : (ι → ℝ) → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧ IsMinIndepGenerator β ∧
    ∀ x : ι → ℝ, P.real {ω | ∀ i, x i < X i ω} = (∏ i, (1 - cdf (P.map (X i)) (x i))) * β x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMinIndepWith`. -/
theorem isMinIndepWith_def {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) (β : (ι → ℝ) → ℝ) :
    IsMinIndepWith X P β =
      (IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧ IsMinIndepGenerator β ∧
        ∀ x : ι → ℝ,
          P.real {ω | ∀ i, x i < X i ω} = (∏ i, (1 - cdf (P.map (X i)) (x i))) * β x) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMinIndepWith`. -/
theorem isMinIndepWith_iff {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} :
    IsMinIndepWith X P β ↔
      IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧ IsMinIndepGenerator β ∧
        ∀ x : ι → ℝ,
          P.real {ω | ∀ i, x i < X i ω} = (∏ i, (1 - cdf (P.map (X i)) (x i))) * β x := by
  exact Iff.rfl

/-- A min-independent family lives on a probability space. -/
theorem IsMinIndepWith.isProbabilityMeasure {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMinIndepWith X P β) :
    IsProbabilityMeasure P :=
  h.1

/-- Every coordinate of a min-independent family is `P`-a.e. measurable. -/
theorem IsMinIndepWith.aemeasurable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMinIndepWith X P β) (i : ι) :
    AEMeasurable (X i) P :=
  h.2.1 i

/-- The generator witnessing `PaperLib.ProbabilityTheory.IsMinIndepWith` satisfies
`PaperLib.ProbabilityTheory.IsMinIndepGenerator`. -/
theorem IsMinIndepWith.generator {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMinIndepWith X P β) :
    IsMinIndepGenerator β :=
  h.2.2.1

/-- The generator of a min-independent family is strictly positive everywhere. -/
theorem IsMinIndepWith.beta_pos {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMinIndepWith X P β)
    (x : ι → ℝ) : 0 < β x :=
  h.generator.pos x

/-- The generator of a min-independent family is bounded above by `1` everywhere. -/
theorem IsMinIndepWith.beta_le_one {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMinIndepWith X P β)
    (x : ι → ℝ) : β x ≤ 1 :=
  h.generator.le_one x

/-- The generator of a min-independent family tends to `1` along every coordinate ray at `-∞`. -/
theorem IsMinIndepWith.tendsto_beta {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [DecidableEq ι]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMinIndepWith X P β)
    (i : ι) (x : ι → ℝ) : Tendsto (fun t ↦ β (Function.update x i t)) atBot (𝓝 1) :=
  h.generator.tendsto i x

/-- Upper orthant intersection formula for a min-independent family. -/
theorem IsMinIndepWith.measureReal_iInter_Ioi_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMinIndepWith X P β)
    (x : ι → ℝ) :
    P.real (⋂ i, X i ⁻¹' Set.Ioi (x i)) = (∏ i, (1 - cdf (P.map (X i)) (x i))) * β x := by
  have hset : (⋂ i, X i ⁻¹' Set.Ioi (x i)) = {ω | ∀ i, x i < X i ω} := by
    ext ω
    simp
  rw [hset]
  exact h.2.2.2 x

/-- A finite family `X : ι → Ω → ℝ` is **min-independent** under `P` if there exists a generator
`β` witnessing `PaperLib.ProbabilityTheory.IsMinIndepWith X P β`. -/
def IsMinIndep {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ β, IsMinIndepWith X P β

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMinIndep`. -/
theorem isMinIndep_def {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) :
    IsMinIndep X P = ∃ β, IsMinIndepWith X P β := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMinIndep`. -/
theorem isMinIndep_iff {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsMinIndep X P ↔ ∃ β, IsMinIndepWith X P β := by
  exact Iff.rfl

/-- Any family satisfying `PaperLib.ProbabilityTheory.IsMinIndepWith` is min-independent. -/
theorem IsMinIndepWith.isMinIndep {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMinIndepWith X P β) :
    IsMinIndep X P :=
  ⟨β, h⟩

/-- A finite mutually independent family of `P`-a.e. measurable real random variables is
min-independent with unit generator `fun _ ↦ 1`. -/
theorem iIndepFun.isMinIndepWith_one {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsMinIndepWith X P (fun _ ↦ 1) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine ⟨hP, hX, isMinIndepGenerator_one, fun x ↦ ?_⟩
  have hset : {ω | ∀ i, x i < X i ω} = ⋂ i, X i ⁻¹' Set.Ioi (x i) := by
    ext ω
    simp
  have hmeas := hindep.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i ↦ Set.Ioi (x i)) fun _ _ ↦ measurableSet_Ioi
  simp only [Finset.mem_univ, iInter_true] at hmeas
  rw [hset, measureReal_def, hmeas, ENNReal.toReal_prod, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, measureReal_preimage_Ioi_eq (hX i)]

/-- A finite mutually independent family of `P`-a.e. measurable real random variables is
min-independent. -/
theorem iIndepFun.isMinIndep {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsMinIndep X P :=
  (iIndepFun.isMinIndepWith_one hindep hX).isMinIndep

/-- Bivariate joint survival of `(min X₀ X₁, min X₀ X₂)` under min-independence with generator
`β`. -/
theorem IsMinIndepWith.measureReal_min_gt_triple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ X₁ X₂ : Ω → ℝ} {β : (Fin 3 → ℝ) → ℝ} (h : IsMinIndepWith ![X₀, X₁, X₂] P β)
    (y₁ y₂ : ℝ) :
    P.real {ω | y₁ < min (X₀ ω) (X₁ ω) ∧ y₂ < min (X₀ ω) (X₂ ω)} =
      (1 - cdf (P.map X₀) (max y₁ y₂)) * (1 - cdf (P.map X₁) y₁) *
        (1 - cdf (P.map X₂) y₂) * β ![max y₁ y₂, y₁, y₂] := by
  let u : Fin 3 → ℝ := ![max y₁ y₂, y₁, y₂]
  have hset : {ω | y₁ < min (X₀ ω) (X₁ ω) ∧ y₂ < min (X₀ ω) (X₂ ω)} =
      {ω | ∀ i : Fin 3, u i < ![X₀, X₁, X₂] i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_min_iff, Fin.forall_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, max_lt_iff, IsEmpty.forall_iff, and_true, u]
    tauto
  rw [hset, h.2.2.2 u, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, u]

/-- Bivariate joint survival of `(min X₀ X₁, min X₀ X₂)` for three mutually independent real
random variables. -/
theorem iIndepFun.measureReal_min_gt_triple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ X₁ X₂ : Ω → ℝ} (hindep : iIndepFun ![X₀, X₁, X₂] P)
    (hX₀ : AEMeasurable X₀ P) (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (y₁ y₂ : ℝ) :
    P.real {ω | y₁ < min (X₀ ω) (X₁ ω) ∧ y₂ < min (X₀ ω) (X₂ ω)} =
      (1 - cdf (P.map X₀) (max y₁ y₂)) * (1 - cdf (P.map X₁) y₁) *
        (1 - cdf (P.map X₂) y₂) := by
  have hX : ∀ i : Fin 3, AEMeasurable (![X₀, X₁, X₂] i) P := fun i ↦ by
    fin_cases i <;> assumption
  simpa using (iIndepFun.isMinIndepWith_one hindep hX).measureReal_min_gt_triple y₁ y₂

/-! ### 2. Quasi-Independence Generators, Predicates, and Mixed Min/Max Rectangles -/

/-- A functional `η : (ι → Set ℝ) → ℝ` is a **quasi-independence generator** if it is not
identically zero and equals `1` on every measurable rectangle containing `Set.univ` in at least one
coordinate.

Note that `η` is unconstrained on measurable rectangles without a `Set.univ` factor; consequently,
`PaperLib.ProbabilityTheory.IsQuasiIndep` for nonempty finite `ι` is equivalent to mutual
independence of every proper subfamily (i.e. `(Fintype.card ι - 1)`-wise independence), and is
distinct from Goodman's contingency-table notion of quasi-independence. -/
def IsQuasiIndepGenerator {ι : Type*} (η : (ι → Set ℝ) → ℝ) : Prop :=
  η ≠ 0 ∧ ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) → (∃ i, B i = Set.univ) → η B = 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsQuasiIndepGenerator`. -/
theorem isQuasiIndepGenerator_def {ι : Type*} (η : (ι → Set ℝ) → ℝ) :
    IsQuasiIndepGenerator η =
      (η ≠ 0 ∧ ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) → (∃ i, B i = Set.univ) → η B = 1) :=
  by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsQuasiIndepGenerator`. -/
theorem isQuasiIndepGenerator_iff {ι : Type*} {η : (ι → Set ℝ) → ℝ} :
    IsQuasiIndepGenerator η ↔
      η ≠ 0 ∧ ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) → (∃ i, B i = Set.univ) → η B = 1 := by
  exact Iff.rfl

/-- The constant unit functional `fun _ ↦ 1` is a quasi-independence generator. -/
theorem isQuasiIndepGenerator_one {ι : Type*} :
    IsQuasiIndepGenerator (fun _ : ι → Set ℝ ↦ (1 : ℝ)) := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h (fun _ ↦ Set.univ)), fun _ _ _ ↦ rfl⟩

/-- A quasi-independence generator is not identically zero. -/
theorem IsQuasiIndepGenerator.ne_zero {ι : Type*} {η : (ι → Set ℝ) → ℝ}
    (hη : IsQuasiIndepGenerator η) : η ≠ 0 :=
  hη.1

/-- A quasi-independence generator evaluates to `1` on any measurable rectangle having at least
one `Set.univ` factor. -/
theorem IsQuasiIndepGenerator.eq_one_of_mem_univ {ι : Type*} {η : (ι → Set ℝ) → ℝ}
    (hη : IsQuasiIndepGenerator η) {B : ι → Set ℝ} (hB : ∀ i, MeasurableSet (B i))
    (huniv : ∃ i, B i = Set.univ) : η B = 1 :=
  hη.2 B hB huniv

/-- A finite family `X : ι → Ω → ℝ` is **quasi-independent with generator `η`** under `P` if `P`
is a probability measure, each `X i` is `P`-a.e. measurable, `η` is a quasi-independence generator,
and every measurable cylinder intersection factors as `(∏ i, P.real (X i ⁻¹' B i)) * η B`. -/
def IsQuasiIndepWith {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) (η : (ι → Set ℝ) → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧ IsQuasiIndepGenerator η ∧
    ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) →
      P.real (⋂ i, X i ⁻¹' B i) = (∏ i, P.real (X i ⁻¹' B i)) * η B

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsQuasiIndepWith`. -/
theorem isQuasiIndepWith_def {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) (η : (ι → Set ℝ) → ℝ) :
    IsQuasiIndepWith X P η =
      (IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧ IsQuasiIndepGenerator η ∧
        ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) →
          P.real (⋂ i, X i ⁻¹' B i) = (∏ i, P.real (X i ⁻¹' B i)) * η B) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsQuasiIndepWith`. -/
theorem isQuasiIndepWith_iff {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {η : (ι → Set ℝ) → ℝ} :
    IsQuasiIndepWith X P η ↔
      IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧ IsQuasiIndepGenerator η ∧
        ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) →
          P.real (⋂ i, X i ⁻¹' B i) = (∏ i, P.real (X i ⁻¹' B i)) * η B := by
  exact Iff.rfl

/-- A quasi-independent family lives on a probability space. -/
theorem IsQuasiIndepWith.isProbabilityMeasure {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {η : (ι → Set ℝ) → ℝ} (h : IsQuasiIndepWith X P η) :
    IsProbabilityMeasure P :=
  h.1

/-- Every coordinate of a quasi-independent family is `P`-a.e. measurable. -/
theorem IsQuasiIndepWith.aemeasurable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {η : (ι → Set ℝ) → ℝ} (h : IsQuasiIndepWith X P η)
    (i : ι) : AEMeasurable (X i) P :=
  h.2.1 i

/-- The generator witnessing `PaperLib.ProbabilityTheory.IsQuasiIndepWith` satisfies
`PaperLib.ProbabilityTheory.IsQuasiIndepGenerator`. -/
theorem IsQuasiIndepWith.generator {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {η : (ι → Set ℝ) → ℝ} (h : IsQuasiIndepWith X P η) :
    IsQuasiIndepGenerator η :=
  h.2.2.1

/-- Cylinder intersection formula for a quasi-independent family. -/
theorem IsQuasiIndepWith.measureReal_iInter_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {η : (ι → Set ℝ) → ℝ} (h : IsQuasiIndepWith X P η)
    {B : ι → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) :
    P.real (⋂ i, X i ⁻¹' B i) = (∏ i, P.real (X i ⁻¹' B i)) * η B :=
  h.2.2.2 B hB

/-- Under quasi-independence, any measurable rectangle containing at least one `Set.univ`
coordinate factors cleanly without generator distortion. -/
theorem IsQuasiIndepWith.measureReal_iInter_eq_of_univ {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {X : ι → Ω → ℝ} {P : Measure Ω} {η : (ι → Set ℝ) → ℝ}
    (h : IsQuasiIndepWith X P η) {B : ι → Set ℝ} (hB : ∀ i, MeasurableSet (B i))
    (huniv : ∃ i, B i = Set.univ) :
    P.real (⋂ i, X i ⁻¹' B i) = ∏ i, P.real (X i ⁻¹' B i) := by
  rw [h.measureReal_iInter_eq hB, h.generator.eq_one_of_mem_univ hB huniv, mul_one]

/-- A finite family `X : ι → Ω → ℝ` is **quasi-independent** under `P` if there exists a generator
`η` witnessing `PaperLib.ProbabilityTheory.IsQuasiIndepWith X P η`. For nonempty finite `ι`, since
`η` is unconstrained on rectangles without a `Set.univ` factor, this is equivalent to mutual
independence of every proper subfamily of `X` (pairwise independence when `ι = Fin 3`). -/
def IsQuasiIndep {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ η, IsQuasiIndepWith X P η

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsQuasiIndep`. -/
theorem isQuasiIndep_def {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) :
    IsQuasiIndep X P = ∃ η, IsQuasiIndepWith X P η := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsQuasiIndep`. -/
theorem isQuasiIndep_iff {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsQuasiIndep X P ↔ ∃ η, IsQuasiIndepWith X P η := by
  exact Iff.rfl

/-- Any family satisfying `PaperLib.ProbabilityTheory.IsQuasiIndepWith` is quasi-independent. -/
theorem IsQuasiIndepWith.isQuasiIndep {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {η : (ι → Set ℝ) → ℝ} (h : IsQuasiIndepWith X P η) :
    IsQuasiIndep X P :=
  ⟨η, h⟩

/-- A finite mutually independent family of `P`-a.e. measurable real random variables is
quasi-independent with unit generator `fun _ ↦ 1`. -/
theorem iIndepFun.isQuasiIndepWith_one {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsQuasiIndepWith X P (fun _ ↦ 1) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine ⟨hP, hX, isQuasiIndepGenerator_one, fun B hB ↦ ?_⟩
  have hmeas := hindep.measure_inter_preimage_eq_mul Finset.univ (sets := B) fun i _ ↦ hB i
  simp only [Finset.mem_univ, iInter_true] at hmeas
  rw [measureReal_def, hmeas, ENNReal.toReal_prod, mul_one]
  simp only [measureReal_def]

/-- A finite mutually independent family of `P`-a.e. measurable real random variables is
quasi-independent. -/
theorem iIndepFun.isQuasiIndep {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsQuasiIndep X P :=
  (iIndepFun.isQuasiIndepWith_one hindep hX).isQuasiIndep

/-- Joint rectangle probability for `(y₁ < min X₀ X₁ ∧ max X₀ X₂ ≤ y₂)` when `y₁ < y₂` under
quasi-independence. -/
theorem IsQuasiIndepWith.measureReal_min_gt_and_max_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ X₁ X₂ : Ω → ℝ} {η : (Fin 3 → Set ℝ) → ℝ}
    (h : IsQuasiIndepWith ![X₀, X₁, X₂] P η) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    P.real {ω | y₁ < min (X₀ ω) (X₁ ω) ∧ max (X₀ ω) (X₂ ω) ≤ y₂} =
      (cdf (P.map X₀) y₂ - cdf (P.map X₀) y₁) * (1 - cdf (P.map X₁) y₁) *
        cdf (P.map X₂) y₂ * η ![Set.Ioc y₁ y₂, Set.Ioi y₁, Set.Iic y₂] := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hX₀ : AEMeasurable X₀ P := by simpa using h.aemeasurable 0
  have hX₁ : AEMeasurable X₁ P := by simpa using h.aemeasurable 1
  have hX₂ : AEMeasurable X₂ P := by simpa using h.aemeasurable 2
  have hP₀ : IsProbabilityMeasure (P.map X₀) := inferInstance
  let B : Fin 3 → Set ℝ := ![Set.Ioc y₁ y₂, Set.Ioi y₁, Set.Iic y₂]
  have hB : ∀ i : Fin 3, MeasurableSet (B i) := fun i ↦ by
    fin_cases i
    · exact measurableSet_Ioc
    · exact measurableSet_Ioi
    · exact measurableSet_Iic
  have hset : {ω | y₁ < min (X₀ ω) (X₁ ω) ∧ max (X₀ ω) (X₂ ω) ≤ y₂} =
      ⋂ i : Fin 3, ![X₀, X₁, X₂] i ⁻¹' B i := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_min_iff, max_le_iff, Set.mem_iInter, Fin.forall_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_preimage, Set.mem_Ioc,
      Set.mem_Ioi, Set.mem_Iic, IsEmpty.forall_iff, and_true, B]
    tauto
  rw [hset, h.measureReal_iInter_eq hB, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, B]
  rw [← map_measureReal_apply_of_aemeasurable hX₀ measurableSet_Ioc,
    Measure.measureReal_Ioc_eq_cdf_sub _ hy.le,
    measureReal_preimage_Ioi_eq hX₁ y₁, ← Measure.cdf_map P X₂ hX₂ y₂]

/-- Marginal survival of `min X₀ X₁` under quasi-independence of `(X₀, X₁, X₂)`. -/
theorem IsQuasiIndepWith.measureReal_min_gt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ X₁ X₂ : Ω → ℝ} {η : (Fin 3 → Set ℝ) → ℝ} (h : IsQuasiIndepWith ![X₀, X₁, X₂] P η)
    (y₁ : ℝ) :
    P.real {ω | y₁ < min (X₀ ω) (X₁ ω)} =
      (1 - cdf (P.map X₀) y₁) * (1 - cdf (P.map X₁) y₁) := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hX₀ : AEMeasurable X₀ P := by simpa using h.aemeasurable 0
  have hX₁ : AEMeasurable X₁ P := by simpa using h.aemeasurable 1
  let B : Fin 3 → Set ℝ := ![Set.Ioi y₁, Set.Ioi y₁, Set.univ]
  have hB : ∀ i : Fin 3, MeasurableSet (B i) := fun i ↦ by
    fin_cases i <;> first | exact measurableSet_Ioi | exact MeasurableSet.univ
  have hset : {ω | y₁ < min (X₀ ω) (X₁ ω)} = ⋂ i : Fin 3, ![X₀, X₁, X₂] i ⁻¹' B i := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_min_iff, Set.mem_iInter, Fin.forall_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_preimage, Set.mem_Ioi, Set.mem_univ,
      IsEmpty.forall_iff, and_true, B]
  rw [hset, h.measureReal_iInter_eq_of_univ hB ⟨2, rfl⟩, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Set.preimage_univ, probReal_univ, mul_one, B]
  rw [measureReal_preimage_Ioi_eq hX₀ y₁, measureReal_preimage_Ioi_eq hX₁ y₁]

/-- Marginal cumulative distribution of `max X₀ X₂` under quasi-independence of `(X₀, X₁, X₂)`. -/
theorem IsQuasiIndepWith.measureReal_max_le_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ X₁ X₂ : Ω → ℝ} {η : (Fin 3 → Set ℝ) → ℝ} (h : IsQuasiIndepWith ![X₀, X₁, X₂] P η)
    (y₂ : ℝ) :
    P.real {ω | max (X₀ ω) (X₂ ω) ≤ y₂} = cdf (P.map X₀) y₂ * cdf (P.map X₂) y₂ := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hX₀ : AEMeasurable X₀ P := by simpa using h.aemeasurable 0
  have hX₂ : AEMeasurable X₂ P := by simpa using h.aemeasurable 2
  let B : Fin 3 → Set ℝ := ![Set.Iic y₂, Set.univ, Set.Iic y₂]
  have hB : ∀ i : Fin 3, MeasurableSet (B i) := fun i ↦ by
    fin_cases i <;> first | exact measurableSet_Iic | exact MeasurableSet.univ
  have hset : {ω | max (X₀ ω) (X₂ ω) ≤ y₂} = ⋂ i : Fin 3, ![X₀, X₁, X₂] i ⁻¹' B i := by
    ext ω
    simp only [Set.mem_ofPred_eq, max_le_iff, Set.mem_iInter, Fin.forall_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_preimage, Set.mem_Iic, Set.mem_univ,
      IsEmpty.forall_iff, and_true, true_and, B]
  rw [hset, h.measureReal_iInter_eq_of_univ hB ⟨1, rfl⟩, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Set.preimage_univ, probReal_univ, mul_one, B]
  rw [← Measure.cdf_map P X₀ hX₀ y₂, ← Measure.cdf_map P X₂ hX₂ y₂]

/-! ### 3. Three-Variable Parity-Perturbed Full-Support Gaussian Witnesses -/

/-- Parity weight on `Fin 3 → ℝ` taking values `1 + ε` and `1 - ε` according to the sign parity
of the three coordinates. -/
noncomputable def parity3Weight (ε : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  1 + ε * ∏ i : Fin 3, (if x i ≤ 0 then 1 else -1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.parity3Weight`. -/
theorem parity3Weight_def (ε : ℝ) (x : Fin 3 → ℝ) :
    parity3Weight ε x = 1 + ε * ∏ i : Fin 3, (if x i ≤ 0 then 1 else -1) := by
  rfl

/-- Parity-perturbed three-dimensional standard Gaussian joint measure on `Fin 3 → ℝ` with
perturbation amplitude `ε`. -/
noncomputable def parity3Measure (ε : ℝ) : Measure (Fin 3 → ℝ) :=
  (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).withDensity
    fun x ↦ ENNReal.ofReal (parity3Weight ε x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.parity3Measure`. -/
theorem parity3Measure_def (ε : ℝ) :
    parity3Measure ε =
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).withDensity
        fun x ↦ ENNReal.ofReal (parity3Weight ε x) := by
  rfl

/-- Parity-perturbed three-dimensional standard Gaussian probability measure on `Fin 3 → ℝ` with
amplitude `-1 / 2`, witnessing max-independence and quasi-independence without mutual
independence. -/
noncomputable def parity3MaxMeasure : Measure (Fin 3 → ℝ) :=
  parity3Measure (-1 / 2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.parity3MaxMeasure`. -/
theorem parity3MaxMeasure_def : parity3MaxMeasure = parity3Measure (-1 / 2) := by
  rfl

/-- Parity-perturbed three-dimensional standard Gaussian probability measure on `Fin 3 → ℝ` with
amplitude `1 / 2`, witnessing min-independence without mutual independence. -/
noncomputable def parity3MinMeasure : Measure (Fin 3 → ℝ) :=
  parity3Measure (1 / 2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.parity3MinMeasure`. -/
theorem parity3MinMeasure_def : parity3MinMeasure = parity3Measure (1 / 2) := by
  rfl

/-- Max-independence generator `β` associated with
`PaperLib.ProbabilityTheory.parity3MaxMeasure`. -/
noncomputable def parity3MaxBeta (x : Fin 3 → ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * ∏ i : Fin 3,
    min 1 ((1 - cdf (gaussianReal 0 1) (x i)) / cdf (gaussianReal 0 1) (x i))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.parity3MaxBeta`. -/
theorem parity3MaxBeta_def (x : Fin 3 → ℝ) :
    parity3MaxBeta x =
      1 - (1 / 2 : ℝ) * ∏ i : Fin 3,
        min 1 ((1 - cdf (gaussianReal 0 1) (x i)) / cdf (gaussianReal 0 1) (x i)) := by
  rfl

/-- Min-independence generator `β` associated with
`PaperLib.ProbabilityTheory.parity3MinMeasure`. -/
noncomputable def parity3MinBeta (x : Fin 3 → ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * ∏ i : Fin 3,
    min 1 (cdf (gaussianReal 0 1) (x i) / (1 - cdf (gaussianReal 0 1) (x i)))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.parity3MinBeta`. -/
theorem parity3MinBeta_def (x : Fin 3 → ℝ) :
    parity3MinBeta x =
      1 - (1 / 2 : ℝ) * ∏ i : Fin 3,
        min 1 (cdf (gaussianReal 0 1) (x i) / (1 - cdf (gaussianReal 0 1) (x i))) := by
  rfl

/-- Quasi-independence generator `η` associated with
`PaperLib.ProbabilityTheory.parity3MaxMeasure`. -/
noncomputable def parity3QuasiEta (B : Fin 3 → Set ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * ∏ i : Fin 3,
    ((gaussianReal 0 1).real (B i ∩ Set.Iic 0) -
      (gaussianReal 0 1).real (B i ∩ Set.Ioi 0)) /
      (gaussianReal 0 1).real (B i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.parity3QuasiEta`. -/
theorem parity3QuasiEta_def (B : Fin 3 → Set ℝ) :
    parity3QuasiEta B =
      1 - (1 / 2 : ℝ) * ∏ i : Fin 3,
        ((gaussianReal 0 1).real (B i ∩ Set.Iic 0) -
          (gaussianReal 0 1).real (B i ∩ Set.Ioi 0)) /
          (gaussianReal 0 1).real (B i) := by
  rfl

private lemma measurable_paritySign3 :
    Measurable (fun t : ℝ ↦ if t ≤ 0 then (1 : ℝ) else -1) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma abs_paritySign3 (t : ℝ) :
    |if t ≤ 0 then (1 : ℝ) else -1| = 1 := by
  split_ifs <;> norm_num

private lemma parity3Weight_mem_Icc {ε : ℝ} (hε : |ε| ≤ 1 / 2) (x : Fin 3 → ℝ) :
    parity3Weight ε x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  have habs_prod : |∏ i : Fin 3, (if x i ≤ 0 then (1 : ℝ) else -1)| = 1 := by
    rw [Finset.abs_prod]
    simp [abs_paritySign3]
  have habs_mul : |ε * ∏ i : Fin 3, (if x i ≤ 0 then (1 : ℝ) else -1)| ≤ 1 / 2 := by
    rw [abs_mul, habs_prod, mul_one]
    exact hε
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs_mul
  rw [parity3Weight_def]
  constructor <;> linarith

private lemma measurable_parity3Weight (ε : ℝ) : Measurable (parity3Weight ε) := by
  have hfun : parity3Weight ε =
      fun x : Fin 3 → ℝ ↦ 1 + ε * ∏ i : Fin 3, (if x i ≤ 0 then 1 else -1) :=
    funext (parity3Weight_def ε)
  rw [hfun]
  exact measurable_const.add (measurable_const.mul
    (Finset.measurable_prod _ fun i _ ↦ measurable_paritySign3.comp (measurable_pi_apply i)))

private lemma integrable_indicator_paritySign3 (A : Set ℝ) (hA : MeasurableSet A) :
    Integrable (A.indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1)) (gaussianReal 0 1) := by
  refine Integrable.of_bound
    ((measurable_paritySign3.indicator hA).aestronglyMeasurable) 1
    (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ A
  · simp [ht, abs_paritySign3]
  · simp [ht]

private lemma integral_indicator_paritySign3_eq (A : Set ℝ) (hA : MeasurableSet A) :
    ∫ t, A.indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t ∂gaussianReal 0 1 =
      (gaussianReal 0 1).real (A ∩ Set.Iic 0) -
        (gaussianReal 0 1).real (A ∩ Set.Ioi 0) := by
  have heq : ∀ t : ℝ,
      A.indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t =
        (A ∩ Set.Iic 0).indicator (1 : ℝ → ℝ) t -
          (A ∩ Set.Ioi 0).indicator (1 : ℝ → ℝ) t := by
    intro t
    by_cases htA : t ∈ A
    · by_cases ht0 : t ≤ 0
      · simp [htA, ht0]
      · have hpos : 0 < t := lt_of_not_ge ht0
        simp [htA, ht0, hpos]
    · simp [htA]
  have hi₁ : Integrable ((A ∩ Set.Iic 0).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator (hA.inter measurableSet_Iic)
  have hi₂ : Integrable ((A ∩ Set.Ioi 0).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator (hA.inter measurableSet_Ioi)
  rw [integral_congr_ae (ae_of_all _ heq), integral_sub hi₁ hi₂,
    integral_indicator_one (hA.inter measurableSet_Iic),
    integral_indicator_one (hA.inter measurableSet_Ioi)]

private lemma abs_sub_measureReal_Iic_Ioi_le (A : Set ℝ) (hA : MeasurableSet A) :
    |(gaussianReal 0 1).real (A ∩ Set.Iic 0) -
        (gaussianReal 0 1).real (A ∩ Set.Ioi 0)| ≤
      (gaussianReal 0 1).real A := by
  have hsum : (gaussianReal 0 1).real (A ∩ Set.Iic 0) +
      (gaussianReal 0 1).real (A ∩ Set.Ioi 0) = (gaussianReal 0 1).real A := by
    have hunion : (A ∩ Set.Iic 0) ∪ (A ∩ Set.Ioi 0) = A := by
      ext t
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun ht ↦ (le_or_gt t 0).elim (fun h0 ↦ Or.inl ⟨ht, h0⟩) (fun h0 ↦ Or.inr ⟨ht, h0⟩)⟩
    have hdisj : Disjoint (A ∩ Set.Iic 0) (A ∩ Set.Ioi 0) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h2.2.not_ge h1.2
    rw [← measureReal_union hdisj (hA.inter measurableSet_Ioi), hunion]
  have ha : 0 ≤ (gaussianReal 0 1).real (A ∩ Set.Iic 0) := measureReal_nonneg
  have hb : 0 ≤ (gaussianReal 0 1).real (A ∩ Set.Ioi 0) := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

private lemma integral_univ_paritySign3 :
    ∫ t, (Set.univ : Set ℝ).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t
      ∂gaussianReal 0 1 = 0 := by
  rw [integral_indicator_paritySign3_eq Set.univ MeasurableSet.univ,
    Set.univ_inter, Set.univ_inter, ← cdf_eq_real, Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  ring

private lemma integral_Iic_paritySign3 (u : ℝ) :
    ∫ t, (Set.Iic u).indicator (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else -1) t
      ∂gaussianReal 0 1 =
      min (cdf (gaussianReal 0 1) u) (1 - cdf (gaussianReal 0 1) u) := by
  rw [integral_indicator_paritySign3_eq (Set.Iic u) measurableSet_Iic]
  by_cases hu : u ≤ 0
  · have h1 : Set.Iic u ∩ Set.Iic (0 : ℝ) = Set.Iic u :=
      Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr hu)
    have h2 : Set.Iic u ∩ Set.Ioi (0 : ℝ) = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]
      intro htu
      exact htu.trans hu
    have hcdf_le : cdf (gaussianReal 0 1) u ≤ 1 / 2 :=
      (monotone_cdf (gaussianReal 0 1) hu).trans_eq
        (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero)
    rw [h1, h2, measureReal_empty, sub_zero, ← cdf_eq_real, min_eq_left (by linarith)]
  · have hu' : (0 : ℝ) ≤ u := (lt_of_not_ge hu).le
    have h1 : Set.Iic u ∩ Set.Iic (0 : ℝ) = Set.Iic 0 :=
      Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr hu')
    have h2 : Set.Iic u ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 u := by
      ext t
      simp [and_comm]
    have hcdf_ge : 1 / 2 ≤ cdf (gaussianReal 0 1) u :=
      (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm.trans_le
        (monotone_cdf (gaussianReal 0 1) hu')
    rw [h1, h2, ← cdf_eq_real, Measure.measureReal_Ioc_eq_cdf_sub _ hu',
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, min_eq_right (by linarith)]
    ring

private lemma integral_Ioi_paritySign3 (u : ℝ) :
    ∫ t, (Set.Ioi u).indicator (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else -1) t
      ∂gaussianReal 0 1 =
      -min (cdf (gaussianReal 0 1) u) (1 - cdf (gaussianReal 0 1) u) := by
  have hsum : ∀ t : ℝ,
      (Set.univ : Set ℝ).indicator (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else -1) t =
        (Set.Iic u).indicator (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else -1) t +
          (Set.Ioi u).indicator (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else -1) t := by
    intro t
    by_cases ht : t ≤ u
    · simp [ht]
    · simp [ht, lt_of_not_ge ht]
  have hint :
      ∫ t, (Set.univ : Set ℝ).indicator (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else -1) t
          ∂gaussianReal 0 1 =
        (∫ t, (Set.Iic u).indicator (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else -1) t
          ∂gaussianReal 0 1) +
        ∫ t, (Set.Ioi u).indicator (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else -1) t
          ∂gaussianReal 0 1 := by
    rw [integral_congr_ae (ae_of_all _ hsum),
      integral_add (integrable_indicator_paritySign3 _ measurableSet_Iic)
        (integrable_indicator_paritySign3 _ measurableSet_Ioi)]
  linarith [integral_univ_paritySign3, integral_Iic_paritySign3 u]

private lemma parity3Measure_univ_pi {ε : ℝ} (hε : |ε| ≤ 1 / 2) (S : Fin 3 → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) :
    parity3Measure ε (Set.univ.pi S) =
      ENNReal.ofReal ((∏ i : Fin 3, (gaussianReal 0 1).real (S i)) +
        ε * ∏ i : Fin 3,
          ∫ t, (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t
            ∂gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let γ3 : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ γ
  have hR_meas : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
  let g : (Fin 3 → ℝ) → ℝ := (Set.univ.pi S).indicator (parity3Weight ε)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi S
    · simp only [g, Set.indicator_of_mem hx]
      linarith [(parity3Weight_mem_Icc hε x).1]
    · simp [g, hx]
  have hg_int : Integrable g γ3 := by
    refine Integrable.of_bound
      (((measurable_parity3Weight ε).indicator hR_meas).aestronglyMeasurable) (3 / 2)
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Set.univ.pi S
    · have hw_nonneg : 0 ≤ parity3Weight ε x := by linarith [(parity3Weight_mem_Icc hε x).1]
      simp only [g, Set.indicator_of_mem hx, Real.norm_of_nonneg hw_nonneg]
      exact (parity3Weight_mem_Icc hε x).2
    · simp only [g, Set.indicator_of_notMem hx, norm_zero]
      norm_num
  have hsplit : ∀ x : Fin 3 → ℝ,
      g x = (∏ i : Fin 3, (S i).indicator (1 : ℝ → ℝ) (x i)) +
        ε * ∏ i : Fin 3,
          (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi S
    · have hx' : ∀ i, x i ∈ S i := Set.mem_univ_pi.mp hx
      simp only [g, Set.indicator_of_mem hx, parity3Weight_def]
      have h1 : ∏ i : Fin 3, (S i).indicator (1 : ℝ → ℝ) (x i) = 1 := by simp [hx']
      have h2 : (∏ i : Fin 3,
          (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) (x i)) =
          ∏ i : Fin 3, (if x i ≤ 0 then (1 : ℝ) else -1) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [hx' i]
      rw [h1, h2]
    · obtain ⟨j, hj⟩ := not_forall.mp (mt Set.mem_univ_pi.mpr hx)
      have h1 : ∏ i : Fin 3, (S i).indicator (1 : ℝ → ℝ) (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      have h2 : ∏ i : Fin 3,
          (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      simp [g, hx, h1, h2]
  have hi_one : Integrable
      (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, (S i).indicator (1 : ℝ → ℝ) (x i)) γ3 :=
    Integrable.fintype_prod fun i ↦ (integrable_const (1 : ℝ)).indicator (hS i)
  have hi_par : Integrable
      (fun x : Fin 3 → ℝ ↦ ε * ∏ i : Fin 3,
        (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) (x i)) γ3 :=
    Integrable.const_mul (Integrable.fintype_prod fun i ↦
      integrable_indicator_paritySign3 (S i) (hS i)) ε
  have hint_eq : ∫ x, g x ∂γ3 =
      (∏ i : Fin 3, γ.real (S i)) +
        ε * ∏ i : Fin 3,
          ∫ t, (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t ∂γ := by
    rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hi_one hi_par, integral_const_mul,
      integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ integral_indicator_one (hS i)
  rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg),
    parity3Measure_def, withDensity_apply _ hR_meas, ← lintegral_indicator hR_meas]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.univ.pi S <;> simp [g, hx]

/-- For any `|ε| ≤ 1 / 2`, `PaperLib.ProbabilityTheory.parity3Measure ε` is a probability measure
on `Fin 3 → ℝ`. -/
theorem isProbabilityMeasure_parity3Measure {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    IsProbabilityMeasure (parity3Measure ε) := by
  refine ⟨?_⟩
  have h := parity3Measure_univ_pi hε (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
  have huniv : Set.univ.pi (fun _ : Fin 3 ↦ (Set.univ : Set ℝ)) = Set.univ := by
    ext x
    simp
  rw [huniv, integral_univ_paritySign3] at h
  simpa using h

/-- `PaperLib.ProbabilityTheory.parity3MaxMeasure` is a probability measure on `Fin 3 → ℝ`. -/
instance isProbabilityMeasure_parity3MaxMeasure : IsProbabilityMeasure parity3MaxMeasure :=
  isProbabilityMeasure_parity3Measure (by norm_num)

/-- `PaperLib.ProbabilityTheory.parity3MinMeasure` is a probability measure on `Fin 3 → ℝ`. -/
instance isProbabilityMeasure_parity3MinMeasure : IsProbabilityMeasure parity3MinMeasure :=
  isProbabilityMeasure_parity3Measure (by norm_num)

/-- Every one-dimensional marginal of `PaperLib.ProbabilityTheory.parity3Measure ε` (for
`|ε| ≤ 1 / 2`) is the standard Gaussian law `gaussianReal 0 1`. -/
theorem map_eval_parity3Measure {ε : ℝ} (hε : |ε| ≤ 1 / 2) (i : Fin 3) :
    (parity3Measure ε).map (fun ω : Fin 3 → ℝ ↦ ω i) = gaussianReal 0 1 := by
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA]
  let S : Fin 3 → Set ℝ := Function.update (fun _ : Fin 3 ↦ Set.univ) i A
  have hS : ∀ k, MeasurableSet (S k) := fun k ↦ by
    by_cases hk : k = i
    · subst hk
      simpa [S] using hA
    · simp [S, hk]
  have hpre : (fun ω : Fin 3 → ℝ ↦ ω i) ⁻¹' A = Set.univ.pi S := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, S]
    constructor
    · intro h k
      by_cases hk : k = i
      · subst hk
        simpa using h
      · simp [hk]
    · intro h
      simpa using h i
  let j : Fin 3 := if i = 0 then 1 else 0
  have hj_ne : j ≠ i := by
    by_cases hi : i = 0
    · simp [j, hi]
    · simp [j, hi, Ne.symm hi]
  have hSj : S j = Set.univ := by simp [S, hj_ne]
  have hprod_zero :
      ∏ k : Fin 3,
        ∫ t, (S k).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t
          ∂gaussianReal 0 1 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hSj, integral_univ_paritySign3])
  have hprod_real :
      ∏ k : Fin 3, (gaussianReal 0 1).real (S k) = (gaussianReal 0 1).real A := by
    rw [Finset.prod_eq_single i]
    · simp [S]
    · intro k _ hk
      simp [S, hk]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hpre, parity3Measure_univ_pi hε S hS, hprod_zero, hprod_real, mul_zero, add_zero,
    ofReal_measureReal]

/-- Every one-dimensional marginal of `PaperLib.ProbabilityTheory.parity3MaxMeasure` is
`gaussianReal 0 1`. -/
theorem map_eval_parity3MaxMeasure (i : Fin 3) :
    parity3MaxMeasure.map (fun ω : Fin 3 → ℝ ↦ ω i) = gaussianReal 0 1 :=
  map_eval_parity3Measure (by norm_num) i

/-- Every one-dimensional marginal of `PaperLib.ProbabilityTheory.parity3MinMeasure` is
`gaussianReal 0 1`. -/
theorem map_eval_parity3MinMeasure (i : Fin 3) :
    parity3MinMeasure.map (fun ω : Fin 3 → ℝ ↦ ω i) = gaussianReal 0 1 :=
  map_eval_parity3Measure (by norm_num) i

/-- For any `|ε| ≤ 1 / 2`, `PaperLib.ProbabilityTheory.parity3Measure ε` has full topological
support `Set.univ` on `Fin 3 → ℝ`. -/
theorem support_parity3Measure {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    (parity3Measure ε).support = Set.univ := by
  let γ : Measure ℝ := gaussianReal 0 1
  let γ3 : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ γ
  have hγ_pos : γ.IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hγ3_pos : γ3.IsOpenPosMeasure := inferInstance
  have hsmul_pos : ((1 / 2 : ℝ≥0∞) • γ3).IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul γ3 (by norm_num)
  have hle : (1 / 2 : ℝ≥0∞) • γ3 ≤ parity3Measure ε := by
    rw [← withDensity_const (μ := γ3) (1 / 2 : ℝ≥0∞), parity3Measure_def]
    refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
    have hof : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hof]
    exact ENNReal.ofReal_le_ofReal (parity3Weight_mem_Icc hε x).1
  have hpos : (parity3Measure ε).IsOpenPosMeasure := hle.isOpenPosMeasure
  exact Measure.support_eq_univ

/-- `PaperLib.ProbabilityTheory.parity3MaxMeasure` has full topological support `Set.univ` on
`Fin 3 → ℝ`. -/
theorem support_parity3MaxMeasure : parity3MaxMeasure.support = Set.univ :=
  support_parity3Measure (by norm_num)

/-- `PaperLib.ProbabilityTheory.parity3MinMeasure` has full topological support `Set.univ` on
`Fin 3 → ℝ`. -/
theorem support_parity3MinMeasure : parity3MinMeasure.support = Set.univ :=
  support_parity3Measure (by norm_num)

/-- Every marginal of `PaperLib.ProbabilityTheory.parity3Measure ε` (for `|ε| ≤ 1 / 2`) has full
topological support `Set.univ`. -/
theorem support_map_eval_parity3Measure {ε : ℝ} (hε : |ε| ≤ 1 / 2) (i : Fin 3) :
    ((parity3Measure ε).map (fun ω : Fin 3 → ℝ ↦ ω i)).support = Set.univ := by
  rw [map_eval_parity3Measure hε i, Measure.support_eq_univ_of_strictMono_cdf _
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero)]

/-- Every marginal of `PaperLib.ProbabilityTheory.parity3MaxMeasure` has full topological support
`Set.univ`. -/
theorem support_map_eval_parity3MaxMeasure (i : Fin 3) :
    (parity3MaxMeasure.map (fun ω : Fin 3 → ℝ ↦ ω i)).support = Set.univ :=
  support_map_eval_parity3Measure (by norm_num) i

/-- Every marginal of `PaperLib.ProbabilityTheory.parity3MinMeasure` has full topological support
`Set.univ`. -/
theorem support_map_eval_parity3MinMeasure (i : Fin 3) :
    (parity3MinMeasure.map (fun ω : Fin 3 → ℝ ↦ ω i)).support = Set.univ :=
  support_map_eval_parity3Measure (by norm_num) i

private lemma parity3_generator_bounds_and_tendsto {f : ℝ → ℝ} {l : Filter ℝ}
    (hf_pos : ∀ u, 0 < f u) (hf_le : ∀ u, f u ≤ 1) (hf_lim : Tendsto f l (𝓝 0)) :
    (∀ x : Fin 3 → ℝ, 1 - (1 / 2 : ℝ) * ∏ i : Fin 3, f (x i) ∈ Set.Ioc 0 1) ∧
      ∀ (i : Fin 3) (x : Fin 3 → ℝ),
        Tendsto (fun t ↦ 1 - (1 / 2 : ℝ) *
          ∏ j : Fin 3, f (@Function.update (Fin 3) (fun _ ↦ ℝ)
            (Classical.decEq (Fin 3)) x i t j)) l (𝓝 1) := by
  refine ⟨fun x ↦ ?_, fun i x ↦ ?_⟩
  · have hprod_pos : 0 < ∏ i : Fin 3, f (x i) := Finset.prod_pos fun i _ ↦ hf_pos (x i)
    have hprod_le : ∏ i : Fin 3, f (x i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (hf_pos (x i)).le) fun i _ ↦ hf_le (x i)
    refine ⟨?_, ?_⟩ <;> linarith
  · have hsplit (t : ℝ) :
        1 - (1 / 2 : ℝ) *
            ∏ j : Fin 3, f (@Function.update (Fin 3) (fun _ ↦ ℝ)
              (Classical.decEq (Fin 3)) x i t j) =
          1 - (1 / 2 : ℝ) * (f t * ∏ j ∈ Finset.univ.erase i, f (x j)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hupd :
          f (@Function.update (Fin 3) (fun _ ↦ ℝ) (Classical.decEq (Fin 3)) x i t i) = f t := by
        simp
      have hrest :
          ∏ j ∈ Finset.univ.erase i,
              f (@Function.update (Fin 3) (fun _ ↦ ℝ) (Classical.decEq (Fin 3)) x i t j) =
            ∏ j ∈ Finset.univ.erase i, f (x j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hupd, hrest]
    simp_rw [hsplit]
    have hlim :
        Tendsto (fun t : ℝ ↦ 1 - (1 / 2 : ℝ) * (f t * ∏ j ∈ Finset.univ.erase i, f (x j)))
          l (𝓝 (1 - (1 / 2 : ℝ) * (0 * ∏ j ∈ Finset.univ.erase i, f (x j)))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (hf_lim.mul tendsto_const_nhds))
    simpa using hlim

private lemma nonneg_prod_sub_half_prod_le {a b : Fin 3 → ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (hba : ∀ i, b i ≤ a i) :
    0 ≤ (∏ i : Fin 3, a i) - (1 / 2 : ℝ) * ∏ i : Fin 3, b i := by
  have hprod_le : ∏ i : Fin 3, b i ≤ ∏ i : Fin 3, a i :=
    Finset.prod_le_prod₀ (fun i _ ↦ hb0 i) (fun i _ ↦ hba i)
  have hprod_nonneg : 0 ≤ ∏ i : Fin 3, b i := Finset.prod_nonneg fun i _ ↦ hb0 i
  linarith

private lemma isMaxIndepGenerator_parity3MaxBeta : IsMaxIndepGenerator parity3MaxBeta := by
  let γ : Measure ℝ := gaussianReal 0 1
  let r : ℝ → ℝ := fun u ↦ min 1 ((1 - cdf γ u) / cdf γ u)
  have hr_pos : ∀ u : ℝ, 0 < r u := fun u ↦
    lt_min zero_lt_one (div_pos (sub_pos.mpr
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero u))
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u))
  have hr_le : ∀ u : ℝ, r u ≤ 1 := fun _ ↦ min_le_left _ _
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ (1 - cdf γ t) / cdf γ t) atTop (𝓝 ((1 - 1) / 1)) :=
      (tendsto_const_nhds.sub (tendsto_cdf_atTop γ)).div (tendsto_cdf_atTop γ) one_ne_zero
    rw [sub_self, zero_div] at hdiv
    simpa [r, min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hdiv
  rw [isMaxIndepGenerator_iff]
  simpa only [parity3MaxBeta, r, γ] using parity3_generator_bounds_and_tendsto hr_pos hr_le hr_tend

/-- The coordinate projections `(fun i ω ↦ ω i)` under
`PaperLib.ProbabilityTheory.parity3MaxMeasure` are max-independent with generator
`PaperLib.ProbabilityTheory.parity3MaxBeta`. -/
theorem isMaxIndepWith_parity3MaxMeasure :
    IsMaxIndepWith (fun i (ω : Fin 3 → ℝ) ↦ ω i) parity3MaxMeasure parity3MaxBeta := by
  let γ : Measure ℝ := gaussianReal 0 1
  rw [isMaxIndepWith_iff]
  refine ⟨isProbabilityMeasure_parity3MaxMeasure,
    fun i ↦ (measurable_pi_apply i).aemeasurable,
    isMaxIndepGenerator_parity3MaxBeta, fun x ↦ ?_⟩
  have hset : {ω : Fin 3 → ℝ | ∀ i, ω i ≤ x i} = Set.univ.pi (fun i ↦ Set.Iic (x i)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic]
  have hmeas : ∀ i : Fin 3, MeasurableSet (Set.Iic (x i)) := fun _ ↦ measurableSet_Iic
  have hfactor (i : Fin 3) :
      min (cdf γ (x i)) (1 - cdf γ (x i)) =
        cdf γ (x i) * min 1 ((1 - cdf γ (x i)) / cdf γ (x i)) := by
    have hpos : 0 < cdf γ (x i) := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (x i)
    rw [mul_min_of_nonneg _ _ hpos.le, mul_one, mul_div_cancel₀ _ hpos.ne']
  have hnonneg :
      0 ≤ (∏ i : Fin 3, cdf γ (x i)) -
        (1 / 2 : ℝ) * ∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) :=
    nonneg_prod_sub_half_prod_le
      (fun i ↦ le_min (cdf_nonneg γ (x i)) (sub_nonneg.mpr (cdf_le_one γ (x i))))
      (fun _ ↦ min_le_left _ _)
  rw [hset, measureReal_def, parity3MaxMeasure_def,
    parity3Measure_univ_pi (by norm_num) (fun i ↦ Set.Iic (x i)) hmeas]
  simp only [← cdf_eq_real, integral_Iic_paritySign3]
  have heq :
      (∏ i : Fin 3, cdf γ (x i)) +
          (-1 / 2 : ℝ) * ∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) =
        (∏ i : Fin 3, cdf γ (x i)) -
          (1 / 2 : ℝ) * ∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) := by
    ring
  rw [heq, ENNReal.toReal_ofReal hnonneg]
  have hprod_eq :
      ∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) =
        (∏ i : Fin 3, cdf γ (x i)) *
          ∏ i : Fin 3, min 1 ((1 - cdf γ (x i)) / cdf γ (x i)) := by
    simp_rw [hfactor]
    exact Finset.prod_mul_distrib
  rw [hprod_eq, parity3MaxBeta_def]
  simp only [map_eval_parity3Measure (ε := -1 / 2) (by norm_num)]
  ring

private lemma isMinIndepGenerator_parity3MinBeta : IsMinIndepGenerator parity3MinBeta := by
  let γ : Measure ℝ := gaussianReal 0 1
  let q : ℝ → ℝ := fun u ↦ min 1 (cdf γ u / (1 - cdf γ u))
  have hq_pos : ∀ u : ℝ, 0 < q u := fun u ↦
    lt_min zero_lt_one (div_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u)
      (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero u)))
  have hq_le : ∀ u : ℝ, q u ≤ 1 := fun _ ↦ min_le_left _ _
  have hq_tend : Tendsto q atBot (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ cdf γ t / (1 - cdf γ t)) atBot (𝓝 (0 / (1 - 0))) :=
      (tendsto_cdf_atBot γ).div (tendsto_const_nhds.sub (tendsto_cdf_atBot γ)) (by norm_num)
    rw [sub_zero, zero_div] at hdiv
    simpa [q, min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hdiv
  rw [isMinIndepGenerator_iff]
  simpa only [parity3MinBeta, q, γ] using parity3_generator_bounds_and_tendsto hq_pos hq_le hq_tend

/-- The coordinate projections `(fun i ω ↦ ω i)` under
`PaperLib.ProbabilityTheory.parity3MinMeasure` are min-independent with generator
`PaperLib.ProbabilityTheory.parity3MinBeta`. -/
theorem isMinIndepWith_parity3MinMeasure :
    IsMinIndepWith (fun i (ω : Fin 3 → ℝ) ↦ ω i) parity3MinMeasure parity3MinBeta := by
  let γ : Measure ℝ := gaussianReal 0 1
  refine ⟨isProbabilityMeasure_parity3MinMeasure,
    fun i ↦ (measurable_pi_apply i).aemeasurable,
    isMinIndepGenerator_parity3MinBeta, fun x ↦ ?_⟩
  have hset : {ω : Fin 3 → ℝ | ∀ i, x i < ω i} = Set.univ.pi (fun i ↦ Set.Ioi (x i)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioi]
  have hmeas : ∀ i : Fin 3, MeasurableSet (Set.Ioi (x i)) := fun _ ↦ measurableSet_Ioi
  have hfactor (i : Fin 3) :
      min (cdf γ (x i)) (1 - cdf γ (x i)) =
        (1 - cdf γ (x i)) * min 1 (cdf γ (x i) / (1 - cdf γ (x i))) := by
    have hpos : 0 < 1 - cdf γ (x i) :=
      sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (x i))
    rw [min_comm, mul_min_of_nonneg _ _ hpos.le, mul_one, mul_div_cancel₀ _ hpos.ne']
  have hnonneg :
      0 ≤ (∏ i : Fin 3, (1 - cdf γ (x i))) -
        (1 / 2 : ℝ) * ∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) :=
    nonneg_prod_sub_half_prod_le
      (fun i ↦ le_min (cdf_nonneg γ (x i)) (sub_nonneg.mpr (cdf_le_one γ (x i))))
      (fun _ ↦ min_le_right _ _)
  rw [hset, measureReal_def, parity3MinMeasure_def,
    parity3Measure_univ_pi (by norm_num) (fun i ↦ Set.Ioi (x i)) hmeas]
  simp only [Measure.measureReal_Ioi_eq_one_sub_cdf, integral_Ioi_paritySign3,
    Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hsign : (-1 : ℝ) ^ 3 * ∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) =
      -∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) := by norm_num
  rw [hsign]
  have heq :
      (∏ i : Fin 3, (1 - cdf γ (x i))) +
          (1 / 2 : ℝ) * -∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) =
        (∏ i : Fin 3, (1 - cdf γ (x i))) -
          (1 / 2 : ℝ) * ∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) := by
    ring
  rw [heq, ENNReal.toReal_ofReal hnonneg]
  have hprod_eq :
      ∏ i : Fin 3, min (cdf γ (x i)) (1 - cdf γ (x i)) =
        (∏ i : Fin 3, (1 - cdf γ (x i))) *
          ∏ i : Fin 3, min 1 (cdf γ (x i) / (1 - cdf γ (x i))) := by
    simp_rw [hfactor]
    exact Finset.prod_mul_distrib
  rw [hprod_eq, parity3MinBeta_def]
  simp only [map_eval_parity3Measure (ε := 1 / 2) (by norm_num)]
  ring

private lemma isQuasiIndepGenerator_parity3QuasiEta :
    IsQuasiIndepGenerator parity3QuasiEta := by
  have huniv : ∀ B : Fin 3 → Set ℝ, (∀ i, MeasurableSet (B i)) →
      (∃ i, B i = Set.univ) → parity3QuasiEta B = 1 := by
    intro B _ ⟨i₀, hi₀⟩
    have hzero :
        ((gaussianReal 0 1).real (B i₀ ∩ Set.Iic 0) -
            (gaussianReal 0 1).real (B i₀ ∩ Set.Ioi 0)) /
          (gaussianReal 0 1).real (B i₀) = 0 := by
      have hnum : (gaussianReal 0 1).real (B i₀ ∩ Set.Iic 0) -
          (gaussianReal 0 1).real (B i₀ ∩ Set.Ioi 0) = 0 := by
        rw [hi₀, ← integral_indicator_paritySign3_eq Set.univ MeasurableSet.univ,
          integral_univ_paritySign3]
      rw [hnum, zero_div]
    rw [parity3QuasiEta_def, Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero, sub_zero]
  refine ⟨fun h ↦ ?_, huniv⟩
  have h1 : parity3QuasiEta (fun _ ↦ Set.univ) = 1 :=
    huniv _ (fun _ ↦ MeasurableSet.univ) ⟨0, rfl⟩
  have h0 : parity3QuasiEta (fun _ ↦ Set.univ) = 0 := congrFun h _
  linarith

/-- The coordinate projections `(fun i ω ↦ ω i)` under
`PaperLib.ProbabilityTheory.parity3MaxMeasure` are quasi-independent with generator
`PaperLib.ProbabilityTheory.parity3QuasiEta`. -/
theorem isQuasiIndepWith_parity3MaxMeasure :
    IsQuasiIndepWith (fun i (ω : Fin 3 → ℝ) ↦ ω i) parity3MaxMeasure parity3QuasiEta := by
  let γ : Measure ℝ := gaussianReal 0 1
  refine ⟨isProbabilityMeasure_parity3MaxMeasure,
    fun i ↦ (measurable_pi_apply i).aemeasurable,
    isQuasiIndepGenerator_parity3QuasiEta, fun B hB ↦ ?_⟩
  let d : Fin 3 → ℝ := fun i ↦
    γ.real (B i ∩ Set.Iic 0) - γ.real (B i ∩ Set.Ioi 0)
  have hd_abs (i : Fin 3) : |d i| ≤ γ.real (B i) :=
    abs_sub_measureReal_Iic_Ioi_le (B i) (hB i)
  have hprod_abs : |∏ i : Fin 3, d i| ≤ ∏ i : Fin 3, γ.real (B i) := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg (d i)) (fun i _ ↦ hd_abs i)
  have hnonneg :
      0 ≤ (∏ i : Fin 3, γ.real (B i)) + (-1 / 2 : ℝ) * ∏ i : Fin 3, d i := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hprod_abs
    linarith
  have hset : (⋂ i : Fin 3, (fun ω : Fin 3 → ℝ ↦ ω i) ⁻¹' B i) = Set.univ.pi B := by
    ext ω
    simp
  have hfactor (i : Fin 3) : γ.real (B i) * (d i / γ.real (B i)) = d i := by
    by_cases h0 : γ.real (B i) = 0
    · have hd0 : d i = 0 := by
        have habs := hd_abs i
        rw [h0] at habs
        exact abs_nonpos_iff.mp habs
      rw [h0, zero_mul, hd0]
    · exact mul_div_cancel₀ _ h0
  have hm_pre (i : Fin 3) :
      (parity3Measure (-1 / 2)).real ((fun ω : Fin 3 → ℝ ↦ ω i) ⁻¹' B i) = γ.real (B i) := by
    rw [← map_measureReal_apply (measurable_pi_apply i) (hB i),
      map_eval_parity3Measure (by norm_num) i]
  rw [hset, measureReal_def, parity3MaxMeasure_def, parity3Measure_univ_pi (by norm_num) B hB]
  simp only [integral_indicator_paritySign3_eq _ (hB _)]
  change ENNReal.toReal (ENNReal.ofReal ((∏ i : Fin 3, γ.real (B i)) +
    (-1 / 2 : ℝ) * ∏ i : Fin 3, d i)) = _
  rw [ENNReal.toReal_ofReal hnonneg, parity3QuasiEta_def]
  simp only [hm_pre]
  have hprod_eq :
      (∏ i : Fin 3, γ.real (B i)) * ∏ i : Fin 3, (d i / γ.real (B i)) =
        ∏ i : Fin 3, d i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hfactor i
  calc
    (∏ i : Fin 3, γ.real (B i)) + (-1 / 2 : ℝ) * ∏ i : Fin 3, d i
      = (∏ i : Fin 3, γ.real (B i)) - (1 / 2 : ℝ) * ∏ i : Fin 3, d i := by ring
    _ = (∏ i : Fin 3, γ.real (B i)) *
        (1 - (1 / 2 : ℝ) * ∏ i : Fin 3, (d i / γ.real (B i))) := by
        rw [mul_sub, mul_one, ← mul_assoc, mul_comm (∏ i : Fin 3, γ.real (B i)) (1 / 2 : ℝ),
          mul_assoc, hprod_eq]

/-- The coordinate projections `(fun i ω ↦ ω i)` under
`PaperLib.ProbabilityTheory.parity3Measure ε` (for `0 < |ε| ≤ 1 / 2`) are not mutually
independent. -/
theorem not_iIndepFun_parity3Measure {ε : ℝ} (hε_le : |ε| ≤ 1 / 2) (hε_ne : ε ≠ 0) :
    ¬ iIndepFun (fun i (ω : Fin 3 → ℝ) ↦ ω i) (parity3Measure ε) := by
  intro hindep
  have : IsProbabilityMeasure (parity3Measure ε) := isProbabilityMeasure_parity3Measure hε_le
  have hmeas := hindep.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ : Fin 3 ↦ Set.Iic (0 : ℝ)) fun _ _ ↦ measurableSet_Iic
  have hset : (⋂ i ∈ (Finset.univ : Finset (Fin 3)),
      (fun ω : Fin 3 → ℝ ↦ ω i) ⁻¹' Set.Iic (0 : ℝ)) =
      Set.univ.pi (fun _ : Fin 3 ↦ Set.Iic (0 : ℝ)) := by
    ext ω
    simp [Pi.le_def]
  rw [hset] at hmeas
  have hlhs_enn :
      (parity3Measure ε) (Set.univ.pi fun _ : Fin 3 ↦ Set.Iic (0 : ℝ)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 3 + ε * (1 / 2 : ℝ) ^ 3) := by
    have hpi := parity3Measure_univ_pi hε_le (fun _ : Fin 3 ↦ Set.Iic (0 : ℝ))
      (fun _ ↦ measurableSet_Iic)
    simp only [← cdf_eq_real, integral_Iic_paritySign3,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hpi
    norm_num at hpi ⊢
    exact hpi
  have hrhs_enn :
      ∏ i : Fin 3, (parity3Measure ε) ((fun ω : Fin 3 → ℝ ↦ ω i) ⁻¹' Set.Iic (0 : ℝ)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 3) := by
    have hfac (i : Fin 3) :
        (parity3Measure ε) ((fun ω : Fin 3 → ℝ ↦ ω i) ⁻¹' Set.Iic (0 : ℝ)) =
          ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic,
        map_eval_parity3Measure hε_le i, ← ofReal_cdf,
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num)]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ 3 + ε * (1 / 2 : ℝ) ^ 3 := by
    have hle := (abs_le.mp hε_le).1
    nlinarith
  have heq_enn : ENNReal.ofReal ((1 / 2 : ℝ) ^ 3 + ε * (1 / 2 : ℝ) ^ 3) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 3) := hlhs_enn.symm.trans (hmeas.trans hrhs_enn)
  have heq : (1 / 2 : ℝ) ^ 3 + ε * (1 / 2 : ℝ) ^ 3 = (1 / 2 : ℝ) ^ 3 :=
    (ENNReal.ofReal_eq_ofReal_iff hnonneg (by positivity)).mp heq_enn
  have hzero : ε * (1 / 2 : ℝ) ^ 3 = 0 := by linarith
  exact hε_ne (mul_eq_zero.mp hzero |>.resolve_right (by norm_num))

/-- The coordinate projections `(fun i ω ↦ ω i)` under
`PaperLib.ProbabilityTheory.parity3MaxMeasure` are not mutually independent, separating
max-independence and quasi-independence from mutual independence. -/
theorem not_iIndepFun_parity3MaxMeasure :
    ¬ iIndepFun (fun i (ω : Fin 3 → ℝ) ↦ ω i) parity3MaxMeasure :=
  not_iIndepFun_parity3Measure (by norm_num) (by norm_num)

/-- The coordinate projections `(fun i ω ↦ ω i)` under
`PaperLib.ProbabilityTheory.parity3MinMeasure` are not mutually independent, separating
min-independence from mutual independence. -/
theorem not_iIndepFun_parity3MinMeasure :
    ¬ iIndepFun (fun i (ω : Fin 3 → ℝ) ↦ ω i) parity3MinMeasure :=
  not_iIndepFun_parity3Measure (by norm_num) (by norm_num)

end PaperLib.ProbabilityTheory
