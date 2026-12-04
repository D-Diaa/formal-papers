module

public import PaperLib.Probability.Independence.MaxIdentifiability.Basic

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Max-Independence, Generator Functions, and Parity-Perturbed Gaussian Witnesses

This module formalizes lower-ray max-independence with multiplicative generator functions `β`,
proves that finite mutually independent families are max-independent with unit generator, extends
the four-variable positive-coefficient maximum joint CDF formula to max-independent quadruples,
and constructs an explicit full-support non-independent 4-tuple on `Fin 4 → ℝ` with standard
Gaussian marginals that satisfies max-independence.

## Main definitions

* `PaperLib.ProbabilityTheory.IsMaxIndepGenerator`: multiplicative max-independence generator
  predicate on `(ι → ℝ) → ℝ`.
* `PaperLib.ProbabilityTheory.IsMaxIndepWith`: max-independence of a finite family with explicit
  generator `β`.
* `PaperLib.ProbabilityTheory.IsMaxIndep`: existential max-independence predicate.
* `PaperLib.ProbabilityTheory.maxIndepParityWeight`,
  `PaperLib.ProbabilityTheory.maxIndepParityMeasure`,
  `PaperLib.ProbabilityTheory.maxIndepParityBeta`: parity-perturbed standard Gaussian 4-tuple and
  its max-independence generator.

## Main results

* `PaperLib.ProbabilityTheory.isMaxIndepGenerator_def`,
  `PaperLib.ProbabilityTheory.isMaxIndepGenerator_iff`,
  `PaperLib.ProbabilityTheory.isMaxIndepGenerator_one`,
  `PaperLib.ProbabilityTheory.IsMaxIndepGenerator.pos`,
  `PaperLib.ProbabilityTheory.IsMaxIndepGenerator.le_one`,
  `PaperLib.ProbabilityTheory.IsMaxIndepGenerator.tendsto`: basic bounds and asymptotic limits for
  max-independence generators.
* `PaperLib.ProbabilityTheory.isMaxIndepWith_def`,
  `PaperLib.ProbabilityTheory.isMaxIndepWith_iff`,
  `PaperLib.ProbabilityTheory.IsMaxIndepWith.isProbabilityMeasure`,
  `PaperLib.ProbabilityTheory.IsMaxIndepWith.aemeasurable`,
  `PaperLib.ProbabilityTheory.IsMaxIndepWith.generator`,
  `PaperLib.ProbabilityTheory.IsMaxIndepWith.beta_pos`,
  `PaperLib.ProbabilityTheory.IsMaxIndepWith.beta_le_one`,
  `PaperLib.ProbabilityTheory.IsMaxIndepWith.tendsto_beta`,
  `PaperLib.ProbabilityTheory.IsMaxIndepWith.measureReal_iInter_Iic_eq`: projection API for
  `IsMaxIndepWith`.
* `PaperLib.ProbabilityTheory.isMaxIndep_def`, `PaperLib.ProbabilityTheory.isMaxIndep_iff`,
  `PaperLib.ProbabilityTheory.IsMaxIndepWith.isMaxIndep`: existential max-independence API.
* `PaperLib.ProbabilityTheory.iIndepFun.isMaxIndepWith_one`,
  `PaperLib.ProbabilityTheory.iIndepFun.isMaxIndep`: mutual independence implies max-independence
  with unit generator.
* `PaperLib.ProbabilityTheory.IsMaxIndepWith.jointCdf_max_quad_pos`: bivariate joint CDF of
  positively scaled four-variable maxima under max-independence.
* `PaperLib.ProbabilityTheory.maxIndepParityWeight_def`,
  `PaperLib.ProbabilityTheory.maxIndepParityMeasure_def`,
  `PaperLib.ProbabilityTheory.maxIndepParityBeta_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_maxIndepParityMeasure`,
  `PaperLib.ProbabilityTheory.map_eval_maxIndepParityMeasure`,
  `PaperLib.ProbabilityTheory.support_map_eval_maxIndepParityMeasure`,
  `PaperLib.ProbabilityTheory.isMaxIndepWith_maxIndepParityMeasure`,
  `PaperLib.ProbabilityTheory.not_iIndepFun_maxIndepParityMeasure`: parity-perturbed full-support
  standard Gaussian 4-tuple separating max-independence from mutual independence.

## References

* T. W. Anderson and S. G. Ghurye, *Identification of parameters by the distribution of a maximum
  random variable*, J. R. Stat. Soc. Ser. B **39** (1977), no. 3, 337–342,
  doi:10.1111/j.2517-6161.1977.tb01632.x.
* A. P. Basu and J. K. Ghosh, *Identifiability of the multinormal and other distributions under
  competing risks model*, J. Multivariate Anal. **8** (1978), no. 3, 413–429,
  doi:10.1016/0047-259x(78)90064-7.
* A. A. Tsiatis, *A nonidentifiability aspect of the problem of competing risks*, Proc. Natl. Acad.
  Sci. USA **72** (1975), no. 1, 20–22, doi:10.1073/pnas.72.1.20.
* B. L. S. Prakasa Rao, *Identifiability in Stochastic Models*, Academic Press (1992),
  doi:10.1016/c2009-0-29097-0.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Max-Independence Generators and Predicates -/

/-- A function `β : (ι → ℝ) → ℝ` is a **max-independence generator** if it takes values in
`(0, 1]` everywhere and approaches `1` along every coordinate ray as that coordinate tends to
`+∞`. -/
def IsMaxIndepGenerator {ι : Type*} (β : (ι → ℝ) → ℝ) : Prop :=
  (∀ x, β x ∈ Set.Ioc 0 1) ∧
    ∀ i x, Tendsto (fun t ↦ β (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) x i t))
      atTop (𝓝 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMaxIndepGenerator`. -/
theorem isMaxIndepGenerator_def {ι : Type*} (β : (ι → ℝ) → ℝ) :
    IsMaxIndepGenerator β =
      ((∀ x, β x ∈ Set.Ioc 0 1) ∧
        ∀ i x, Tendsto (fun t ↦ β (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) x i t))
          atTop (𝓝 1)) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMaxIndepGenerator`. -/
@[grind =]
theorem isMaxIndepGenerator_iff {ι : Type*} {β : (ι → ℝ) → ℝ} :
    IsMaxIndepGenerator β ↔
      (∀ x, β x ∈ Set.Ioc 0 1) ∧
        ∀ i x, Tendsto (fun t ↦ β (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) x i t))
          atTop (𝓝 1) := by
  exact Iff.rfl

/-- The constant unit function `fun _ ↦ 1` is a max-independence generator. -/
theorem isMaxIndepGenerator_one {ι : Type*} :
    IsMaxIndepGenerator (fun _ : ι → ℝ ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ tendsto_const_nhds⟩

/-- A max-independence generator is strictly positive everywhere. -/
theorem IsMaxIndepGenerator.pos {ι : Type*} {β : (ι → ℝ) → ℝ}
    (hβ : IsMaxIndepGenerator β) (x : ι → ℝ) : 0 < β x :=
  (hβ.1 x).1

/-- A max-independence generator is bounded above by `1` everywhere. -/
theorem IsMaxIndepGenerator.le_one {ι : Type*} {β : (ι → ℝ) → ℝ}
    (hβ : IsMaxIndepGenerator β) (x : ι → ℝ) : β x ≤ 1 :=
  (hβ.1 x).2

/-- A max-independence generator tends to `1` along every coordinate as that coordinate goes to
`+∞`. -/
theorem IsMaxIndepGenerator.tendsto {ι : Type*} [DecidableEq ι] {β : (ι → ℝ) → ℝ}
    (hβ : IsMaxIndepGenerator β) (i : ι) (x : ι → ℝ) :
    Tendsto (fun t ↦ β (Function.update x i t)) atTop (𝓝 1) :=
  (hβ.2 i x).congr fun t ↦
    congrArg β (congrArg (fun d ↦ @Function.update ι (fun _ ↦ ℝ) d x i t) (Subsingleton.elim _ _))

/-- A finite family `X : ι → Ω → ℝ` is **max-independent with generator `β`** under `P` if `P` is
a probability measure, each `X i` is `P`-a.e. measurable, `β` is a max-independence generator, and
every lower orthant probability `P.real {ω | ∀ i, X i ω ≤ x i}` factors as
`(∏ i, cdf (P.map (X i)) (x i)) * β x`. -/
def IsMaxIndepWith {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) (β : (ι → ℝ) → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧ IsMaxIndepGenerator β ∧
    ∀ x : ι → ℝ, P.real {ω | ∀ i, X i ω ≤ x i} = (∏ i, cdf (P.map (X i)) (x i)) * β x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMaxIndepWith`. -/
theorem isMaxIndepWith_def {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) (β : (ι → ℝ) → ℝ) :
    IsMaxIndepWith X P β =
      (IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧ IsMaxIndepGenerator β ∧
        ∀ x : ι → ℝ, P.real {ω | ∀ i, X i ω ≤ x i} = (∏ i, cdf (P.map (X i)) (x i)) * β x) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMaxIndepWith`. -/
@[grind =]
theorem isMaxIndepWith_iff {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} :
    IsMaxIndepWith X P β ↔
      IsProbabilityMeasure P ∧ (∀ i, AEMeasurable (X i) P) ∧ IsMaxIndepGenerator β ∧
        ∀ x : ι → ℝ, P.real {ω | ∀ i, X i ω ≤ x i} = (∏ i, cdf (P.map (X i)) (x i)) * β x := by
  exact Iff.rfl

/-- A max-independent family lives on a probability space. -/
theorem IsMaxIndepWith.isProbabilityMeasure {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMaxIndepWith X P β) :
    IsProbabilityMeasure P :=
  h.1

/-- Every coordinate of a max-independent family is `P`-a.e. measurable. -/
theorem IsMaxIndepWith.aemeasurable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMaxIndepWith X P β) (i : ι) :
    AEMeasurable (X i) P :=
  h.2.1 i

/-- The generator witnessing `PaperLib.ProbabilityTheory.IsMaxIndepWith` satisfies
`PaperLib.ProbabilityTheory.IsMaxIndepGenerator`. -/
theorem IsMaxIndepWith.generator {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMaxIndepWith X P β) :
    IsMaxIndepGenerator β :=
  h.2.2.1

/-- The generator of a max-independent family is strictly positive everywhere. -/
theorem IsMaxIndepWith.beta_pos {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMaxIndepWith X P β)
    (x : ι → ℝ) : 0 < β x :=
  h.generator.pos x

/-- The generator of a max-independent family is bounded above by `1` everywhere. -/
theorem IsMaxIndepWith.beta_le_one {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMaxIndepWith X P β)
    (x : ι → ℝ) : β x ≤ 1 :=
  h.generator.le_one x

/-- The generator of a max-independent family tends to `1` along every coordinate ray. -/
theorem IsMaxIndepWith.tendsto_beta {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [DecidableEq ι]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMaxIndepWith X P β)
    (i : ι) (x : ι → ℝ) : Tendsto (fun t ↦ β (Function.update x i t)) atTop (𝓝 1) :=
  h.generator.tendsto i x

/-- Orthant intersection formula for a max-independent family. -/
theorem IsMaxIndepWith.measureReal_iInter_Iic_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMaxIndepWith X P β)
    (x : ι → ℝ) :
    P.real (⋂ i, X i ⁻¹' Set.Iic (x i)) = (∏ i, cdf (P.map (X i)) (x i)) * β x := by
  have hset : (⋂ i, X i ⁻¹' Set.Iic (x i)) = {ω | ∀ i, X i ω ≤ x i} := by
    ext ω
    simp
  rw [hset]
  exact h.2.2.2 x

/-- A finite family `X : ι → Ω → ℝ` is **max-independent** under `P` if there exists a generator
`β` witnessing `PaperLib.ProbabilityTheory.IsMaxIndepWith X P β`. -/
def IsMaxIndep {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ β, IsMaxIndepWith X P β

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsMaxIndep`. -/
theorem isMaxIndep_def {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (P : Measure Ω) :
    IsMaxIndep X P = ∃ β, IsMaxIndepWith X P β := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsMaxIndep`. -/
@[grind =]
theorem isMaxIndep_iff {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsMaxIndep X P ↔ ∃ β, IsMaxIndepWith X P β := by
  exact Iff.rfl

/-- Any family satisfying `PaperLib.ProbabilityTheory.IsMaxIndepWith` is max-independent. -/
theorem IsMaxIndepWith.isMaxIndep {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} {β : (ι → ℝ) → ℝ} (h : IsMaxIndepWith X P β) :
    IsMaxIndep X P :=
  ⟨β, h⟩

/-! ### 2. Mutual Independence and Four-Variable Maxima -/

/-- A finite mutually independent family of `P`-a.e. measurable real random variables is
max-independent with unit generator `fun _ ↦ 1`. -/
theorem iIndepFun.isMaxIndepWith_one {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsMaxIndepWith X P (fun _ ↦ 1) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine ⟨hP, hX, isMaxIndepGenerator_one, fun x ↦ ?_⟩
  have hset : {ω | ∀ i, X i ω ≤ x i} = ⋂ i, X i ⁻¹' Set.Iic (x i) := by
    ext ω
    simp
  have hmeas := hindep.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i ↦ Set.Iic (x i)) fun _ _ ↦ measurableSet_Iic
  simp only [Finset.mem_univ, iInter_true] at hmeas
  rw [hset, measureReal_def, hmeas, ENNReal.toReal_prod, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, ← Measure.cdf_map P (X i) (hX i) (x i)]

/-- A finite mutually independent family of `P`-a.e. measurable real random variables is
max-independent. -/
theorem iIndepFun.isMaxIndep {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsMaxIndep X P :=
  (iIndepFun.isMaxIndepWith_one hindep hX).isMaxIndep

/-- Bivariate joint CDF of positively scaled four-variable maxima under max-independence with
generator `β`. -/
theorem IsMaxIndepWith.jointCdf_max_quad_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z₁ Z₂ : Ω → ℝ} {β : (Fin 4 → ℝ) → ℝ} (h : IsMaxIndepWith ![X, Y, Z₁, Z₂] P β)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (t₁ t₂ : ℝ) :
    jointCdf (P.map (fun ω ↦ (max (X ω) (max (a * Z₁ ω) (b * Z₂ ω)),
        max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω))))) t₁ t₂ =
      cdf (P.map X) t₁ * cdf (P.map Y) t₂ *
        cdf (P.map Z₁) (min (t₁ / a) (t₂ / c)) *
          cdf (P.map Z₂) (min (t₁ / b) (t₂ / d)) *
            β ![t₁, t₂, min (t₁ / a) (t₂ / c), min (t₁ / b) (t₂ / d)] := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hX : AEMeasurable X P := by simpa using h.aemeasurable 0
  have hY : AEMeasurable Y P := by simpa using h.aemeasurable 1
  have hZ₁ : AEMeasurable Z₁ P := by simpa using h.aemeasurable 2
  have hZ₂ : AEMeasurable Z₂ P := by simpa using h.aemeasurable 3
  have hM₁ : AEMeasurable (fun ω ↦ max (X ω) (max (a * Z₁ ω) (b * Z₂ ω))) P :=
    hX.sup ((hZ₁.const_mul a).sup (hZ₂.const_mul b))
  have hM₂ : AEMeasurable (fun ω ↦ max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω))) P :=
    hY.sup ((hZ₁.const_mul c).sup (hZ₂.const_mul d))
  rw [jointCdf_map_pair hM₁ hM₂ t₁ t₂]
  let u : Fin 4 → ℝ := ![t₁, t₂, min (t₁ / a) (t₂ / c), min (t₁ / b) (t₂ / d)]
  have hset : {ω | max (X ω) (max (a * Z₁ ω) (b * Z₂ ω)) ≤ t₁ ∧
      max (Y ω) (max (c * Z₁ ω) (d * Z₂ ω)) ≤ t₂} =
      {ω | ∀ i : Fin 4, ![X, Y, Z₁, Z₂] i ω ≤ u i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, max_le_iff, Fin.forall_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, le_min_iff, le_div_iff₀' ha,
      le_div_iff₀' hb, le_div_iff₀' hc, le_div_iff₀' hd, IsEmpty.forall_iff, and_true, u]
    tauto
  rw [hset, h.2.2.2 u, Fin.prod_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, u, mul_assoc]

/-! ### 3. Parity-Perturbed Full-Support Gaussian Witness -/

/-- Parity weight on `Fin 4 → ℝ` taking values `1 / 2` and `3 / 2` according to the sign parity of
the four coordinates. -/
noncomputable def maxIndepParityWeight (x : Fin 4 → ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * ∏ i : Fin 4, (if x i ≤ 0 then 1 else -1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.maxIndepParityWeight`. -/
theorem maxIndepParityWeight_def (x : Fin 4 → ℝ) :
    maxIndepParityWeight x =
      1 - (1 / 2 : ℝ) * ∏ i : Fin 4, (if x i ≤ 0 then 1 else -1) := by
  rfl

/-- Parity-perturbed four-dimensional standard Gaussian joint probability measure on `Fin 4 → ℝ`. -/
noncomputable def maxIndepParityMeasure : Measure (Fin 4 → ℝ) :=
  (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1).withDensity
    fun x ↦ ENNReal.ofReal (maxIndepParityWeight x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.maxIndepParityMeasure`. -/
theorem maxIndepParityMeasure_def :
    maxIndepParityMeasure =
      (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1).withDensity
        fun x ↦ ENNReal.ofReal (maxIndepParityWeight x) := by
  rfl

/-- Max-independence generator `β` associated with
`PaperLib.ProbabilityTheory.maxIndepParityMeasure`. -/
noncomputable def maxIndepParityBeta (x : Fin 4 → ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * ∏ i : Fin 4,
    min 1 ((1 - cdf (gaussianReal 0 1) (x i)) / cdf (gaussianReal 0 1) (x i))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.maxIndepParityBeta`. -/
theorem maxIndepParityBeta_def (x : Fin 4 → ℝ) :
    maxIndepParityBeta x =
      1 - (1 / 2 : ℝ) * ∏ i : Fin 4,
        min 1 ((1 - cdf (gaussianReal 0 1) (x i)) / cdf (gaussianReal 0 1) (x i)) := by
  rfl

private lemma measurable_paritySign :
    Measurable (fun t : ℝ ↦ if t ≤ 0 then (1 : ℝ) else -1) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma abs_paritySign (t : ℝ) :
    |if t ≤ 0 then (1 : ℝ) else -1| = 1 := by
  split_ifs <;> norm_num

private lemma maxIndepParityWeight_mem_Icc (x : Fin 4 → ℝ) :
    maxIndepParityWeight x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  have habs : |∏ i : Fin 4, (if x i ≤ 0 then (1 : ℝ) else -1)| = 1 := by
    rw [Finset.abs_prod]
    simp [abs_paritySign]
  have hle : -1 ≤ ∏ i : Fin 4, (if x i ≤ 0 then (1 : ℝ) else -1) ∧
      ∏ i : Fin 4, (if x i ≤ 0 then (1 : ℝ) else -1) ≤ 1 :=
    abs_le.mp habs.le
  rw [maxIndepParityWeight_def]
  constructor <;> linarith

private lemma measurable_maxIndepParityWeight : Measurable maxIndepParityWeight := by
  have hfun : maxIndepParityWeight =
      fun x : Fin 4 → ℝ ↦ 1 - (1 / 2 : ℝ) * ∏ i : Fin 4, (if x i ≤ 0 then 1 else -1) :=
    funext maxIndepParityWeight_def
  rw [hfun]
  exact measurable_const.sub (measurable_const.mul
    (Finset.measurable_prod _ fun i _ ↦ measurable_paritySign.comp (measurable_pi_apply i)))

private lemma integral_indicator_paritySign_eq (A : Set ℝ) (hA : MeasurableSet A) :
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

private lemma integral_univ_paritySign :
    ∫ t, (Set.univ : Set ℝ).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t
      ∂gaussianReal 0 1 = 0 := by
  rw [integral_indicator_paritySign_eq Set.univ MeasurableSet.univ,
    Set.univ_inter, Set.univ_inter, ← cdf_eq_real, Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  ring

private lemma integral_Iic_paritySign (u : ℝ) :
    ∫ t, (Set.Iic u).indicator (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else -1) t
      ∂gaussianReal 0 1 =
      min (cdf (gaussianReal 0 1) u) (1 - cdf (gaussianReal 0 1) u) := by
  rw [integral_indicator_paritySign_eq (Set.Iic u) measurableSet_Iic]
  by_cases hu : u ≤ 0
  · have h1 : Set.Iic u ∩ Set.Iic (0 : ℝ) = Set.Iic u :=
      Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr hu)
    have h2 : Set.Iic u ∩ Set.Ioi (0 : ℝ) = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]
      intro htu
      exact htu.trans hu
    have hcdf_le : cdf (gaussianReal 0 1) u ≤ 1 / 2 := by
      calc
        cdf (gaussianReal 0 1) u ≤ cdf (gaussianReal 0 1) 0 :=
          monotone_cdf (gaussianReal 0 1) hu
        _ = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    rw [h1, h2, measureReal_empty, sub_zero, ← cdf_eq_real, min_eq_left (by linarith)]
  · have hu' : (0 : ℝ) ≤ u := (lt_of_not_ge hu).le
    have h1 : Set.Iic u ∩ Set.Iic (0 : ℝ) = Set.Iic 0 :=
      Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr hu')
    have h2 : Set.Iic u ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 u := by
      ext t
      simp [and_comm]
    have hcdf_ge : 1 / 2 ≤ cdf (gaussianReal 0 1) u := by
      calc
        1 / 2 = cdf (gaussianReal 0 1) 0 :=
          (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm
        _ ≤ cdf (gaussianReal 0 1) u := monotone_cdf (gaussianReal 0 1) hu'
    rw [h1, h2, ← cdf_eq_real, Measure.measureReal_Ioc_eq_cdf_sub _ hu',
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, min_eq_right (by linarith)]
    ring

private lemma maxIndepParityMeasure_univ_pi (S : Fin 4 → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) :
    maxIndepParityMeasure (Set.univ.pi S) =
      ENNReal.ofReal ((∏ i : Fin 4, (gaussianReal 0 1).real (S i)) -
        (1 / 2 : ℝ) * ∏ i : Fin 4,
          ∫ t, (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t
            ∂gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let γ4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ γ
  have hR_meas : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
  let g : (Fin 4 → ℝ) → ℝ := (Set.univ.pi S).indicator maxIndepParityWeight
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi S
    · simp only [g, Set.indicator_of_mem hx]
      linarith [(maxIndepParityWeight_mem_Icc x).1]
    · simp [g, hx]
  have hg_int : Integrable g γ4 := by
    refine Integrable.of_bound
      ((measurable_maxIndepParityWeight.indicator hR_meas).aestronglyMeasurable) (3 / 2)
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Set.univ.pi S
    · simp only [g, Set.indicator_of_mem hx, Real.norm_of_nonneg
        (by linarith [(maxIndepParityWeight_mem_Icc x).1])]
      exact (maxIndepParityWeight_mem_Icc x).2
    · simp only [g, Set.indicator_of_notMem hx, norm_zero]
      norm_num
  have hsplit : ∀ x : Fin 4 → ℝ,
      g x = (∏ i : Fin 4, (S i).indicator (1 : ℝ → ℝ) (x i)) -
        (1 / 2 : ℝ) * ∏ i : Fin 4,
          (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi S
    · have hx' : ∀ i, x i ∈ S i := Set.mem_univ_pi.mp hx
      simp only [g, Set.indicator_of_mem hx, maxIndepParityWeight_def]
      have h1 : ∏ i : Fin 4, (S i).indicator (1 : ℝ → ℝ) (x i) = 1 := by
        simp [hx']
      have h2 : (∏ i : Fin 4,
          (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) (x i)) =
          ∏ i : Fin 4, (if x i ≤ 0 then (1 : ℝ) else -1) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [hx' i]
      rw [h1, h2]
    · obtain ⟨j, hj⟩ := not_forall.mp (mt Set.mem_univ_pi.mpr hx)
      have h1 : ∏ i : Fin 4, (S i).indicator (1 : ℝ → ℝ) (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      have h2 : ∏ i : Fin 4,
          (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      simp [g, hx, h1, h2]
  have hi_one : Integrable
      (fun x : Fin 4 → ℝ ↦ ∏ i : Fin 4, (S i).indicator (1 : ℝ → ℝ) (x i)) γ4 :=
    Integrable.fintype_prod fun i ↦ (integrable_const (1 : ℝ)).indicator (hS i)
  have hi_par : Integrable
      (fun x : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * ∏ i : Fin 4,
        (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) (x i)) γ4 := by
    refine Integrable.const_mul (Integrable.fintype_prod fun i ↦ ?_) (1 / 2)
    refine Integrable.of_bound
      ((measurable_paritySign.indicator (hS i)).aestronglyMeasurable) 1
      (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ S i
    · simp [ht, abs_paritySign]
    · simp [ht]
  have hint_eq : ∫ x, g x ∂γ4 =
      (∏ i : Fin 4, γ.real (S i)) -
        (1 / 2 : ℝ) * ∏ i : Fin 4,
          ∫ t, (S i).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t ∂γ := by
    rw [integral_congr_ae (ae_of_all _ hsplit), integral_sub hi_one hi_par, integral_const_mul,
      integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ integral_indicator_one (hS i)
  rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg),
    maxIndepParityMeasure_def, withDensity_apply _ hR_meas, ← lintegral_indicator hR_meas]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.univ.pi S <;> simp [g, hx]

/-- `PaperLib.ProbabilityTheory.maxIndepParityMeasure` is a probability measure on `Fin 4 → ℝ`. -/
instance isProbabilityMeasure_maxIndepParityMeasure :
    IsProbabilityMeasure maxIndepParityMeasure := by
  refine ⟨?_⟩
  have h := maxIndepParityMeasure_univ_pi (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
  have huniv : Set.univ.pi (fun _ : Fin 4 ↦ (Set.univ : Set ℝ)) = Set.univ := by
    ext x
    simp
  rw [huniv, integral_univ_paritySign] at h
  simpa using h

/-- Every one-dimensional marginal of `PaperLib.ProbabilityTheory.maxIndepParityMeasure` is the
standard Gaussian law `gaussianReal 0 1`. -/
theorem map_eval_maxIndepParityMeasure (i : Fin 4) :
    maxIndepParityMeasure.map (fun ω : Fin 4 → ℝ ↦ ω i) = gaussianReal 0 1 := by
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA]
  let S : Fin 4 → Set ℝ := Function.update (fun _ : Fin 4 ↦ Set.univ) i A
  have hS : ∀ k, MeasurableSet (S k) := fun k ↦ by
    by_cases hk : k = i
    · subst hk
      simpa [S] using hA
    · simp [S, hk]
  have hpre : (fun ω : Fin 4 → ℝ ↦ ω i) ⁻¹' A = Set.univ.pi S := by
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
  let j : Fin 4 := if i = 0 then 1 else 0
  have hj_ne : j ≠ i := by
    by_cases hi : i = 0
    · simp [j, hi]
    · simp [j, hi, Ne.symm hi]
  have hSj : S j = Set.univ := by simp [S, hj_ne]
  have hprod_zero :
      ∏ k : Fin 4,
        ∫ t, (S k).indicator (fun u : ℝ ↦ if u ≤ 0 then (1 : ℝ) else -1) t
          ∂gaussianReal 0 1 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hSj, integral_univ_paritySign])
  have hprod_real :
      ∏ k : Fin 4, (gaussianReal 0 1).real (S k) = (gaussianReal 0 1).real A := by
    rw [Finset.prod_eq_single i]
    · simp [S]
    · intro k _ hk
      simp [S, hk]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hpre, maxIndepParityMeasure_univ_pi S hS, hprod_zero, hprod_real, mul_zero, sub_zero,
    ofReal_measureReal]

/-- Every marginal of `PaperLib.ProbabilityTheory.maxIndepParityMeasure` has full topological
support `Set.univ`. -/
theorem support_map_eval_maxIndepParityMeasure (i : Fin 4) :
    (maxIndepParityMeasure.map (fun ω : Fin 4 → ℝ ↦ ω i)).support = Set.univ := by
  rw [map_eval_maxIndepParityMeasure i, Measure.support_eq_univ_of_strictMono_cdf _
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero)]

private lemma isMaxIndepGenerator_maxIndepParityBeta :
    IsMaxIndepGenerator maxIndepParityBeta := by
  let γ : Measure ℝ := gaussianReal 0 1
  let r : ℝ → ℝ := fun u ↦ min 1 ((1 - cdf γ u) / cdf γ u)
  have hr_pos : ∀ u : ℝ, 0 < r u := fun u ↦ by
    have hpos : 0 < cdf γ u := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u
    have hlt : cdf γ u < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero u
    exact lt_min zero_lt_one (div_pos (sub_pos.mpr hlt) hpos)
  have hr_le : ∀ u : ℝ, r u ≤ 1 := fun _ ↦ min_le_left _ _
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ (1 - cdf γ t) / cdf γ t) atTop (𝓝 ((1 - 1) / 1)) :=
      (tendsto_const_nhds.sub (tendsto_cdf_atTop γ)).div (tendsto_cdf_atTop γ) one_ne_zero
    rw [sub_self, zero_div] at hdiv
    simpa [r, min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hdiv
  refine ⟨fun x ↦ ?_, fun i x ↦ ?_⟩
  · rw [maxIndepParityBeta_def]
    have hprod_pos : 0 < ∏ i : Fin 4, r (x i) :=
      Finset.prod_pos fun i _ ↦ hr_pos (x i)
    have hprod_le : ∏ i : Fin 4, r (x i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (hr_pos (x i)).le) fun i _ ↦ hr_le (x i)
    refine ⟨?_, ?_⟩ <;> dsimp [r, γ] at hprod_pos hprod_le <;> linarith
  · have hsplit (t : ℝ) :
        maxIndepParityBeta (@Function.update (Fin 4) (fun _ ↦ ℝ) (Classical.decEq (Fin 4)) x i t) =
          1 - (1 / 2 : ℝ) * (r t * ∏ j ∈ Finset.univ.erase i, r (x j)) := by
      rw [maxIndepParityBeta_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hupd : r (@Function.update (Fin 4) (fun _ ↦ ℝ) (Classical.decEq (Fin 4)) x i t i) =
          r t := by simp
      have hrest :
          ∏ j ∈ Finset.univ.erase i,
              r (@Function.update (Fin 4) (fun _ ↦ ℝ) (Classical.decEq (Fin 4)) x i t j) =
            ∏ j ∈ Finset.univ.erase i, r (x j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [Finset.ne_of_mem_erase hj]
      dsimp only [r, γ] at hupd hrest ⊢
      rw [hupd, hrest]
    simp_rw [hsplit]
    have hlim :
        Tendsto (fun t : ℝ ↦ 1 - (1 / 2 : ℝ) * (r t * ∏ j ∈ Finset.univ.erase i, r (x j)))
          atTop (𝓝 (1 - (1 / 2 : ℝ) * (0 * ∏ j ∈ Finset.univ.erase i, r (x j)))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (hr_tend.mul tendsto_const_nhds))
    simpa using hlim

/-- The coordinate projections `(fun i ω ↦ ω i)` under
`PaperLib.ProbabilityTheory.maxIndepParityMeasure` are max-independent with generator
`PaperLib.ProbabilityTheory.maxIndepParityBeta`. -/
theorem isMaxIndepWith_maxIndepParityMeasure :
    IsMaxIndepWith (fun i (ω : Fin 4 → ℝ) ↦ ω i) maxIndepParityMeasure maxIndepParityBeta := by
  let γ : Measure ℝ := gaussianReal 0 1
  refine ⟨isProbabilityMeasure_maxIndepParityMeasure,
    fun i ↦ (measurable_pi_apply i).aemeasurable,
    isMaxIndepGenerator_maxIndepParityBeta, fun x ↦ ?_⟩
  have hset : {ω : Fin 4 → ℝ | ∀ i, ω i ≤ x i} = Set.univ.pi (fun i ↦ Set.Iic (x i)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic]
  have hmeas : ∀ i : Fin 4, MeasurableSet (Set.Iic (x i)) := fun _ ↦ measurableSet_Iic
  have hfactor (i : Fin 4) :
      min (cdf γ (x i)) (1 - cdf γ (x i)) =
        cdf γ (x i) * min 1 ((1 - cdf γ (x i)) / cdf γ (x i)) := by
    have hpos : 0 < cdf γ (x i) := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (x i)
    rw [mul_min_of_nonneg _ _ hpos.le, mul_one, mul_div_cancel₀ _ hpos.ne']
  have hnonneg :
      0 ≤ (∏ i : Fin 4, cdf γ (x i)) -
        (1 / 2 : ℝ) * ∏ i : Fin 4, min (cdf γ (x i)) (1 - cdf γ (x i)) := by
    have hmin_nonneg : ∀ i : Fin 4, 0 ≤ min (cdf γ (x i)) (1 - cdf γ (x i)) := fun i ↦
      le_min (cdf_nonneg γ (x i)) (sub_nonneg.mpr (cdf_le_one γ (x i)))
    have hprod_le :
        ∏ i : Fin 4, min (cdf γ (x i)) (1 - cdf γ (x i)) ≤ ∏ i : Fin 4, cdf γ (x i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ hmin_nonneg i) (fun i _ ↦ min_le_left _ _)
    have hprod_nonneg : 0 ≤ ∏ i : Fin 4, min (cdf γ (x i)) (1 - cdf γ (x i)) :=
      Finset.prod_nonneg fun i _ ↦ hmin_nonneg i
    linarith
  rw [hset, measureReal_def, maxIndepParityMeasure_univ_pi (fun i ↦ Set.Iic (x i)) hmeas]
  simp only [← cdf_eq_real, integral_Iic_paritySign]
  rw [ENNReal.toReal_ofReal hnonneg]
  have hprod_eq :
      ∏ i : Fin 4, min (cdf γ (x i)) (1 - cdf γ (x i)) =
        (∏ i : Fin 4, cdf γ (x i)) *
          ∏ i : Fin 4, min 1 ((1 - cdf γ (x i)) / cdf γ (x i)) := by
    simp_rw [hfactor]
    exact Finset.prod_mul_distrib
  rw [hprod_eq, maxIndepParityBeta_def]
  simp only [map_eval_maxIndepParityMeasure]
  ring

/-- The coordinate projections `(fun i ω ↦ ω i)` under
`PaperLib.ProbabilityTheory.maxIndepParityMeasure` are not mutually independent, separating
max-independence from mutual independence. -/
theorem not_iIndepFun_maxIndepParityMeasure :
    ¬ iIndepFun (fun i (ω : Fin 4 → ℝ) ↦ ω i) maxIndepParityMeasure := by
  intro hindep
  have h1 := (iIndepFun.isMaxIndepWith_one hindep fun i ↦
    (measurable_pi_apply i).aemeasurable).measureReal_iInter_Iic_eq 0
  have h2 := isMaxIndepWith_maxIndepParityMeasure.measureReal_iInter_Iic_eq 0
  have heq : (∏ i : Fin 4, cdf (maxIndepParityMeasure.map (fun ω : Fin 4 → ℝ ↦ ω i)) 0) * 1 =
      (∏ i : Fin 4, cdf (maxIndepParityMeasure.map (fun ω : Fin 4 → ℝ ↦ ω i)) 0) *
        maxIndepParityBeta 0 := h1.symm.trans h2
  simp only [map_eval_maxIndepParityMeasure, Pi.zero_apply,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, maxIndepParityBeta_def] at heq
  norm_num at heq

end PaperLib.ProbabilityTheory
