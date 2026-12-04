/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt
public import PaperLib.Probability.MarkovProcess.FellerHilleYosida
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Hunt Process Resolvent Bridges and One-Point Compactification Markov Kernels

Connects sub-probability transition kernels on `E`, Riesz–Markov resolvent measures for
`C₀`-Feller semigroups, `L²(m)`-Dirichlet resolvents, and `m`-symmetric Hunt processes on
`OnePoint E` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
(Fukushima–Oshima–Takeda, Chapters 1 and 4):

1. **One-point compactification Markov extension**
   (`PaperLib.ProbabilityTheory.onePointMarkovMeasure`,
   `PaperLib.ProbabilityTheory.onePointMarkovKernel`): extends any sub-probability kernel
   `κ : Kernel E E` to a Markov kernel on `(OnePoint E, borel (OnePoint E))` preserving integrals
   of `ProbabilityTheory.extendCompactSupport f`.
2. **Riesz–Markov Feller resolvent measures**
   (`PaperLib.ProbabilityTheory.fellerResolventFunctional`,
   `PaperLib.ProbabilityTheory.fellerResolventMeasure`): represents `T.resolvent α` (`α > 0`) of a
   `ProbabilityTheory.FellerSemigroup E` as a regular Borel measure with
   `ENNReal.ofReal α * fellerResolventMeasure T hα x Set.univ ≤ 1`.
3. **`L²(m)`-Dirichlet resolvent and Hunt process bridges**: exports `m`-a.e. positivity and
   monotonicity (`PaperLib.ProbabilityTheory.SymmetricDirichletForm.resolvent_nonneg_of_nonneg`,
   `PaperLib.ProbabilityTheory.SymmetricDirichletForm.resolvent_mono`), `L²(m)` symmetry
   (`PaperLib.ProbabilityTheory.SymmetricDirichletForm.integral_resolvent_mul_eq`), and Hunt
   Laplace-resolvent symmetry and positivity
   (`PaperLib.ProbabilityTheory.AssociatedHuntProcess.integral_resolvent_symm`,
   `PaperLib.ProbabilityTheory.AssociatedHuntProcess.resolvent_ae_nonneg_of_nonneg`).

## Main definitions

* `PaperLib.ProbabilityTheory.onePointMarkovMeasure`,
  `PaperLib.ProbabilityTheory.onePointMarkovKernel`: Markovian extension of a sub-probability
  kernel to `(OnePoint E, borel (OnePoint E))`.
* `PaperLib.ProbabilityTheory.fellerResolventFunctional`,
  `PaperLib.ProbabilityTheory.fellerResolventMeasure`: positive linear functional on `C_c(E, ℝ)`
  and representing Riesz–Markov–Kakutani Borel measure for a Feller resolvent.

## Main results

* `PaperLib.ProbabilityTheory.onePointMarkovMeasure_univ`,
  `PaperLib.ProbabilityTheory.onePointMarkovKernel_univ`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_onePointMarkovKernel`,
  `PaperLib.ProbabilityTheory.integral_onePointMarkovKernel_some`,
  `PaperLib.ProbabilityTheory.integral_onePointMarkovKernel_infty`:
  Markov property and integral compatibility on `OnePoint E`.
* `PaperLib.ProbabilityTheory.integral_fellerResolventMeasure`,
  `PaperLib.ProbabilityTheory.fellerResolventMeasure_regular`,
  `PaperLib.ProbabilityTheory.mul_fellerResolventMeasure_univ_le_one`,
  `PaperLib.ProbabilityTheory.fellerResolventMeasure_univ_le`,
  `PaperLib.ProbabilityTheory.isFiniteMeasure_fellerResolventMeasure`:
  integral representation, regularity, and sub-Markov total-mass bounds for Feller resolvents.
* `PaperLib.ProbabilityTheory.SymmetricDirichletForm.resolvent_nonneg_of_nonneg`,
  `PaperLib.ProbabilityTheory.SymmetricDirichletForm.resolvent_mono`,
  `PaperLib.ProbabilityTheory.SymmetricDirichletForm.integral_resolvent_mul_eq`,
  `PaperLib.ProbabilityTheory.AssociatedHuntProcess.integral_resolvent_symm`,
  `PaperLib.ProbabilityTheory.AssociatedHuntProcess.resolvent_ae_nonneg_of_nonneg`:
  `L²(m)` positivity, monotonicity, and symmetry bridges for Dirichlet and Hunt resolvents.

## References

* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd rev. and ext. ed., De Gruyter Studies in Mathematics 19, Walter de Gruyter, Berlin,
  2011, Chapters 1 and 4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Topology ZeroAtInfty

namespace PaperLib.ProbabilityTheory

universe u v

/-! ### 1. One-point compactification Markov extension of sub-probability kernels -/

section OnePointMarkovKernel

/-- One-point compactification Markov measure extending a sub-probability kernel `κ` on `E` to
`(OnePoint E, borel (OnePoint E))` by sending the cemetery mass `1 - κ y univ` to
`OnePoint.infty` and fixing `OnePoint.infty` as an absorbing Dirac mass. -/
noncomputable def onePointMarkovMeasure {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    (κ : Kernel E E) (x : OnePoint E) : @Measure (OnePoint E) (borel (OnePoint E)) :=
  match x with
  | OnePoint.infty => @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty
  | OnePoint.some y =>
      @Measure.map E (OnePoint E) _ (borel (OnePoint E)) OnePoint.some (κ y) +
        (1 - κ y Set.univ) • @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.onePointMarkovMeasure`. -/
theorem onePointMarkovMeasure_def {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    (κ : Kernel E E) (x : OnePoint E) :
    onePointMarkovMeasure κ x =
      match x with
      | OnePoint.infty => @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty
      | OnePoint.some y =>
          @Measure.map E (OnePoint E) _ (borel (OnePoint E)) OnePoint.some (κ y) +
            (1 - κ y Set.univ) •
              @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty := by
  rw [onePointMarkovMeasure.eq_def]; rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.onePointMarkovMeasure` at the cemetery
`OnePoint.infty`. -/
@[simp, grind =]
theorem onePointMarkovMeasure_infty {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    (κ : Kernel E E) :
    onePointMarkovMeasure κ OnePoint.infty =
      @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty := by
  rw [onePointMarkovMeasure.eq_def]

/-- Evaluation of `PaperLib.ProbabilityTheory.onePointMarkovMeasure` at an interior point
`OnePoint.some y`. -/
@[simp, grind =]
theorem onePointMarkovMeasure_some {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    (κ : Kernel E E) (y : E) :
    onePointMarkovMeasure κ (OnePoint.some y) =
      @Measure.map E (OnePoint E) _ (borel (OnePoint E)) OnePoint.some (κ y) +
        (1 - κ y Set.univ) •
          @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty := by
  rw [onePointMarkovMeasure.eq_def]

/-- Total mass of `PaperLib.ProbabilityTheory.onePointMarkovMeasure` is `1` whenever `κ` is
sub-probability. -/
theorem onePointMarkovMeasure_univ {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x))
    (x : OnePoint E) : onePointMarkovMeasure κ x Set.univ = 1 := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  induction x using OnePoint.rec with
  | infty =>
    change onePointMarkovMeasure κ OnePoint.infty Set.univ = 1
    rw [onePointMarkovMeasure_infty, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply]
  | coe y =>
    change onePointMarkovMeasure κ (OnePoint.some y) Set.univ = 1
    rw [onePointMarkovMeasure_some, add_apply,
      Measure.map_apply OnePoint.continuous_coe.measurable MeasurableSet.univ,
      Set.preimage_univ, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, mul_one]
    exact add_tsub_cancel_of_le (hκ y).measure_univ_le_one

private lemma measurableSet_borel_onePoint_image_coe {E : Type u} [TopologicalSpace E]
    {A : Set E} (hA : MeasurableSet[borel E] A) :
    MeasurableSet[borel (OnePoint E)] (OnePoint.some '' A) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let ℳ : MeasurableSpace E :=
    { MeasurableSet' := fun S ↦ MeasurableSet (OnePoint.some '' S)
      measurableSet_empty := by simp
      measurableSet_compl := fun S hS ↦ by
        have hcompl : OnePoint.some '' Sᶜ =
            Set.range (OnePoint.some : E → OnePoint E) \ (OnePoint.some '' S) := by
          ext z; induction z using OnePoint.rec <;> simp [OnePoint.coe_injective.mem_set_image]
        rw [hcompl]; exact OnePoint.isOpen_range_coe.measurableSet.diff hS
      measurableSet_iUnion := fun f hf ↦ by
        rw [Set.image_iUnion]; exact MeasurableSet.iUnion hf }
  exact (MeasurableSpace.generateFrom_le (m := ℳ) fun U (hU : IsOpen U) ↦
    (OnePoint.isOpen_image_coe.mpr hU).measurableSet) A hA

private lemma measurable_borel_onePoint_of_measurable_some {E : Type u} [TopologicalSpace E]
    {β : Type*} [MeasurableSpace β] {g : OnePoint E → β}
    (hg : @Measurable E β (borel E) _ (fun y : E ↦ g (OnePoint.some y))) :
    @Measurable (OnePoint E) β (borel (OnePoint E)) _ g := by
  classical
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  intro S hS
  have hpre : g ⁻¹' S =
      (OnePoint.some '' ((fun y : E ↦ g (OnePoint.some y)) ⁻¹' S)) ∪
        (if g OnePoint.infty ∈ S then ({OnePoint.infty} : Set (OnePoint E)) else ∅) := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      change (g OnePoint.infty ∈ S) ↔
        (OnePoint.infty ∈ (OnePoint.some '' _) ∪
          (if g OnePoint.infty ∈ S then ({OnePoint.infty} : Set (OnePoint E)) else ∅))
      simp only [Set.mem_union, OnePoint.infty_notMem_image_coe, false_or]
      split_ifs with h <;> simp [h]
    | coe y =>
      change (g (OnePoint.some y) ∈ S) ↔
        (OnePoint.some y ∈ (OnePoint.some '' _) ∪
          (if g OnePoint.infty ∈ S then ({OnePoint.infty} : Set (OnePoint E)) else ∅))
      simp only [Set.mem_union, OnePoint.coe_injective.mem_set_image, Set.mem_preimage]
      split_ifs with h <;> simp [OnePoint.coe_ne_infty y]
  rw [hpre]
  refine (measurableSet_borel_onePoint_image_coe (hg hS)).union ?_
  split_ifs
  · exact OnePoint.isClosed_infty.measurableSet
  · exact MeasurableSet.empty

private lemma measurable_onePointMarkovMeasure {E : Type u} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x)) :
    @Measurable (OnePoint E) (@Measure (OnePoint E) (borel (OnePoint E)))
      (borel (OnePoint E)) _ (onePointMarkovMeasure κ) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have hprob : ∀ x : OnePoint E, IsProbabilityMeasure (onePointMarkovMeasure κ x) :=
    fun x ↦ ⟨onePointMarkovMeasure_univ κ hκ x⟩
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := onePointMarkovMeasure κ) rfl
    (fun U (hU : IsOpen U) V (hV : IsOpen V) _ ↦ hU.inter hV) fun U (hU : IsOpen U) ↦ ?_
  refine measurable_borel_onePoint_of_measurable_some ?_
  rw [← ‹BorelSpace E›.measurable_eq]
  have hU_meas : MeasurableSet U := hU.measurableSet
  have hpre_meas : MeasurableSet (OnePoint.some ⁻¹' U) :=
    (hU.preimage OnePoint.continuous_coe).measurableSet
  let c : ℝ≥0∞ := @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty U
  have heq : (fun y : E ↦ onePointMarkovMeasure κ (OnePoint.some y) U) =
      fun y : E ↦ κ y (OnePoint.some ⁻¹' U) + (1 - κ y Set.univ) * c := by
    ext y
    rw [onePointMarkovMeasure_some, add_apply,
      Measure.map_apply OnePoint.continuous_coe.measurable hU_meas, smul_apply, smul_eq_mul]
  rw [heq]
  exact (κ.measurable_coe hpre_meas).add
    ((measurable_const.sub (κ.measurable_coe MeasurableSet.univ)).mul measurable_const)

/-- Markov kernel extension of a sub-probability kernel `κ : Kernel E E` to the Alexandroff
one-point compactification `(OnePoint E, borel (OnePoint E))`. -/
noncomputable def onePointMarkovKernel {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x)) :
    @Kernel (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E)) :=
  @Kernel.mk (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E))
    (onePointMarkovMeasure κ) (measurable_onePointMarkovMeasure κ hκ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.onePointMarkovKernel`. -/
theorem onePointMarkovKernel_def {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x)) :
    (onePointMarkovKernel κ hκ : OnePoint E → @Measure (OnePoint E) (borel (OnePoint E))) =
      onePointMarkovMeasure κ := by
  rw [onePointMarkovKernel]; rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.onePointMarkovKernel`. -/
@[simp, grind =]
theorem onePointMarkovKernel_apply {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x))
    (x : OnePoint E) :
    onePointMarkovKernel κ hκ x = onePointMarkovMeasure κ x := by
  rw [onePointMarkovKernel]; rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.onePointMarkovKernel` at `OnePoint.infty`. -/
theorem onePointMarkovKernel_infty {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x)) :
    onePointMarkovKernel κ hκ OnePoint.infty =
      @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty := by
  rw [onePointMarkovKernel_apply, onePointMarkovMeasure_infty]

/-- Evaluation of `PaperLib.ProbabilityTheory.onePointMarkovKernel` at `OnePoint.some y`. -/
theorem onePointMarkovKernel_some {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x)) (y : E) :
    onePointMarkovKernel κ hκ (OnePoint.some y) =
      @Measure.map E (OnePoint E) _ (borel (OnePoint E)) OnePoint.some (κ y) +
        (1 - κ y Set.univ) •
          @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty := by
  rw [onePointMarkovKernel_apply, onePointMarkovMeasure_some]

/-- Every `PaperLib.ProbabilityTheory.onePointMarkovKernel` assigns total mass `1` to
`Set.univ`. -/
theorem onePointMarkovKernel_univ {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x))
    (x : OnePoint E) :
    onePointMarkovKernel κ hκ x Set.univ = 1 := by
  rw [onePointMarkovKernel_apply]; exact onePointMarkovMeasure_univ κ hκ x

/-- `PaperLib.ProbabilityTheory.onePointMarkovKernel` is a Markov kernel on
`(OnePoint E, borel (OnePoint E))`. -/
theorem isMarkovKernel_onePointMarkovKernel {E : Type u} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x)) :
    @IsMarkovKernel (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E))
      (onePointMarkovKernel κ hκ) :=
  ⟨fun x ↦ ⟨onePointMarkovKernel_univ κ hκ x⟩⟩

instance instIsMarkovKernelOnePointMarkovKernel {E : Type u} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x)) :
    @IsMarkovKernel (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E))
      (onePointMarkovKernel κ hκ) :=
  isMarkovKernel_onePointMarkovKernel κ hκ

/-- Integration of `extendCompactSupport f` against `onePointMarkovKernel κ hκ (OnePoint.some x)`
recovers the integral of `f` against `κ x`. -/
theorem integral_onePointMarkovKernel_some {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x))
    (f : C_c(E, ℝ)) (x : E) :
    ∫ z : OnePoint E, extendCompactSupport f z ∂(onePointMarkovKernel κ hκ (OnePoint.some x)) =
      ∫ y : E, f y ∂(κ x) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  rw [onePointMarkovKernel_some]
  obtain ⟨C, _, hC⟩ := exists_bound_extendCompactSupport f
  have hbdd : ∀ z : OnePoint E, ‖extendCompactSupport f z‖ ≤ C := fun z ↦ by
    rw [Real.norm_eq_abs, extendCompactSupport_eq_option_elim]; exact hC z
  let μ₁ : Measure (OnePoint E) := Measure.map OnePoint.some (κ x)
  let μ₂ : Measure (OnePoint E) := (1 - κ x Set.univ) • Measure.dirac OnePoint.infty
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨by
    rw [Measure.map_apply OnePoint.continuous_coe.measurable MeasurableSet.univ, Set.preimage_univ]
    exact (hκ x).measure_lt_top Set.univ⟩
  have hfin₂ : IsFiniteMeasure μ₂ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
    exact tsub_le_self.trans_lt ENNReal.one_lt_top⟩
  have hcont : Continuous (extendCompactSupport f) := (extendCompactSupport f).continuous
  rw [integral_add_measure (Integrable.of_bound hcont.aestronglyMeasurable C (ae_of_all _ hbdd))
    (Integrable.of_bound hcont.aestronglyMeasurable C (ae_of_all _ hbdd))]
  have hI₁ : ∫ z : OnePoint E, extendCompactSupport f z ∂μ₁ = ∫ y : E, f y ∂(κ x) := by
    rw [integral_map OnePoint.continuous_coe.measurable.aemeasurable hcont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun y ↦ extendCompactSupport_some f y)
  have hI₂ : ∫ z : OnePoint E, extendCompactSupport f z ∂μ₂ = 0 := by
    rw [integral_smul_measure,
      integral_dirac' (extendCompactSupport f) OnePoint.infty hcont.stronglyMeasurable,
      extendCompactSupport_infty, smul_zero]
  rw [hI₁, hI₂, add_zero]

/-- Integration of `extendCompactSupport f` against `onePointMarkovKernel κ hκ OnePoint.infty`
vanishes. -/
theorem integral_onePointMarkovKernel_infty {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (κ : Kernel E E) (hκ : ∀ x : E, IsSubProbabilityMeasure (κ x))
    (f : C_c(E, ℝ)) :
    ∫ z : OnePoint E, extendCompactSupport f z ∂(onePointMarkovKernel κ hκ OnePoint.infty) = 0 := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  rw [onePointMarkovKernel_infty, integral_dirac' (extendCompactSupport f) OnePoint.infty
      (extendCompactSupport f).continuous.stronglyMeasurable, extendCompactSupport_infty]

end OnePointMarkovKernel

/-! ### 2. Riesz–Markov sub-Markov resolvent measures on `C₀(E, ℝ)` and `C_c(E, ℝ)` -/

section FellerResolventMeasure

variable {E : Type u} [TopologicalSpace E]

/-- Positive linear functional on `C_c(E, ℝ)` induced by evaluating `T.resolvent α` (`α > 0`) at
`x ∈ E`. -/
noncomputable def fellerResolventFunctional (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α)
    (x : E) : C_c(E, ℝ) →ₚ[ℝ] ℝ where
  toFun φ := T.resolvent α (φ : C₀(E, ℝ)) x
  map_add' φ ψ := by
    have h : ((φ + ψ : C_c(E, ℝ)) : C₀(E, ℝ)) = (φ : C₀(E, ℝ)) + (ψ : C₀(E, ℝ)) := by ext; rfl
    rw [h, map_add]
    rfl
  map_smul' c φ := by
    have h : ((c • φ : C_c(E, ℝ)) : C₀(E, ℝ)) = c • (φ : C₀(E, ℝ)) := by ext; rfl
    rw [h, map_smul]
    rfl
  monotone' φ ψ hle := by
    have hs : 0 ≤ T.resolvent α ((ψ - φ : C_c(E, ℝ)) : C₀(E, ℝ)) x :=
      T.resolvent_nonneg hα (fun y ↦ sub_nonneg.mpr (hle y)) x
    have h : ((ψ - φ : C_c(E, ℝ)) : C₀(E, ℝ)) = (ψ : C₀(E, ℝ)) - (φ : C₀(E, ℝ)) := by ext; rfl
    rw [h, map_sub] at hs
    exact sub_nonneg.mp hs

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.fellerResolventFunctional`. -/
@[simp, grind =]
theorem fellerResolventFunctional_apply (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α)
    (x : E) (φ : C_c(E, ℝ)) :
    fellerResolventFunctional T hα x φ = T.resolvent α (φ : C₀(E, ℝ)) x := by
  rfl

variable [T2Space E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Regular Borel resolvent measure representing `φ ↦ T.resolvent α (φ : C₀(E, ℝ)) x` via
Riesz–Markov–Kakutani for a `ProbabilityTheory.FellerSemigroup` and `α > 0`. -/
noncomputable def fellerResolventMeasure (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α)
    (x : E) : Measure E :=
  RealRMK.rieszMeasure (fellerResolventFunctional T hα x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fellerResolventMeasure`. -/
theorem fellerResolventMeasure_def (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α) (x : E) :
    fellerResolventMeasure T hα x = RealRMK.rieszMeasure (fellerResolventFunctional T hα x) := by
  rw [fellerResolventMeasure]

/-- Integral representation formula for `PaperLib.ProbabilityTheory.fellerResolventMeasure` on
`C_c(E, ℝ)`. -/
@[simp]
theorem integral_fellerResolventMeasure (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α)
    (x : E) (φ : C_c(E, ℝ)) :
    ∫ y, φ y ∂(fellerResolventMeasure T hα x) = T.resolvent α (φ : C₀(E, ℝ)) x :=
  RealRMK.integral_rieszMeasure (fellerResolventFunctional T hα x) φ

/-- Regularity of `PaperLib.ProbabilityTheory.fellerResolventMeasure`. -/
theorem fellerResolventMeasure_regular (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α) (x : E) :
    (fellerResolventMeasure T hα x).Regular :=
  RealRMK.regular_rieszMeasure (fellerResolventFunctional T hα x)

/-- Sub-Markovian total-mass bound `ENNReal.ofReal α * fellerResolventMeasure T hα x univ ≤ 1`. -/
theorem mul_fellerResolventMeasure_univ_le_one (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α)
    (x : E) :
    ENNReal.ofReal α * fellerResolventMeasure T hα x Set.univ ≤ 1 := by
  let μ := fellerResolventMeasure T hα x
  have : μ.Regular := fellerResolventMeasure_regular T hα x
  change ENNReal.ofReal α * μ Set.univ ≤ 1
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]
  simp_rw [ENNReal.mul_iSup]
  refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
  obtain ⟨f, hf1, hKcomp, _, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ K)
  let φ : C_c(E, ℝ) := ⟨f, hasCompactSupport_def.mpr hKcomp⟩
  let Λ := fellerResolventFunctional T hα x
  have hle : μ K ≤ ENNReal.ofReal (T.resolvent α (φ : C₀(E, ℝ)) x) := by
    rw [show μ = RealRMK.rieszMeasure Λ from fellerResolventMeasure_def T hα x]
    have hrmk := RealRMK.rieszMeasure_le_of_eq_one Λ (f := φ) (fun y ↦ (hf01 y).1) hK hf1
    rwa [fellerResolventFunctional_apply] at hrmk
  calc ENNReal.ofReal α * μ K
      ≤ ENNReal.ofReal α * ENNReal.ofReal (T.resolvent α (φ : C₀(E, ℝ)) x) :=
        mul_le_mul_of_nonneg_left hle zero_le
    _ = ENNReal.ofReal (α * T.resolvent α (φ : C₀(E, ℝ)) x) := (ENNReal.ofReal_mul hα.le).symm
    _ ≤ 1 := ENNReal.ofReal_le_one.mpr
        (T.smul_resolvent_le_one hα (fun y ↦ ⟨(hf01 y).1, (hf01 y).2⟩) x).2

/-- Upper bound `fellerResolventMeasure T hα x Set.univ ≤ (ENNReal.ofReal α)⁻¹` for `α > 0`. -/
theorem fellerResolventMeasure_univ_le (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α) (x : E) :
    fellerResolventMeasure T hα x Set.univ ≤ (ENNReal.ofReal α)⁻¹ :=
  ENNReal.le_inv_iff_mul_le.mpr
    ((mul_comm _ _).trans_le (mul_fellerResolventMeasure_univ_le_one T hα x))

/-- Every `PaperLib.ProbabilityTheory.fellerResolventMeasure` is a finite measure. -/
theorem isFiniteMeasure_fellerResolventMeasure (T : FellerSemigroup E) {α : ℝ} (hα : 0 < α)
    (x : E) : IsFiniteMeasure (fellerResolventMeasure T hα x) :=
  ⟨lt_of_le_of_lt (fellerResolventMeasure_univ_le T hα x)
    (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hα))⟩

end FellerResolventMeasure

/-! ### 3. `L²(m)`-Dirichlet resolvent positivity, monotonicity & Hunt process bridges -/

section DirichletHuntBridges

namespace SymmetricDirichletForm

/-- Almost-everywhere positivity preservation of `SymmetricDirichletForm.resolvent`:
if `0 ≤ᵐ[m] f`, then `0 ≤ᵐ[m] ℰ.resolvent hα f`. -/
theorem resolvent_nonneg_of_nonneg {E : Type*} [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) {f : Lp ℝ 2 m}
    (hf : (0 : E → ℝ) ≤ᵐ[m] (f : E → ℝ)) :
    (0 : E → ℝ) ≤ᵐ[m] ((ℰ.resolvent hα f : ℰ.domain) : E → ℝ) := by
  rw [Lp.coeFn_nonneg] at hf ⊢
  rw [ProbabilityTheory.SymmetricDirichletForm.resolvent_apply]
  exact Analysis.dirichletResolvent_nonneg_of_nonneg ℰ.isBeurlingDeny hα hf

/-- Almost-everywhere monotonicity of `SymmetricDirichletForm.resolvent`:
if `f ≤ᵐ[m] g`, then `ℰ.resolvent hα f ≤ᵐ[m] ℰ.resolvent hα g`. -/
theorem resolvent_mono {E : Type*} [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) {f g : Lp ℝ 2 m}
    (hfg : (f : E → ℝ) ≤ᵐ[m] (g : E → ℝ)) :
    ((ℰ.resolvent hα f : ℰ.domain) : E → ℝ) ≤ᵐ[m]
      ((ℰ.resolvent hα g : ℰ.domain) : E → ℝ) := by
  rw [Lp.coeFn_le] at hfg ⊢
  rw [ProbabilityTheory.SymmetricDirichletForm.resolvent_apply,
    ProbabilityTheory.SymmetricDirichletForm.resolvent_apply]
  exact Analysis.dirichletResolvent_mono ℰ.isBeurlingDeny hα hfg

/-- `L²(m)` integral symmetry of `SymmetricDirichletForm.resolvent`:
`∫ x, (ℰ.resolvent hα f) x * g x ∂m = ∫ x, f x * (ℰ.resolvent hα g) x ∂m`. -/
theorem integral_resolvent_mul_eq {E : Type*} [MeasurableSpace E]
    {m : Measure E} (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α)
    (f g : Lp ℝ 2 m) :
    ∫ x, (ℰ.resolvent hα f : Lp ℝ 2 m) x * g x ∂m =
      ∫ x, f x * (ℰ.resolvent hα g : Lp ℝ 2 m) x ∂m := by
  have hsymm := ℰ.resolvent_symm hα f g
  rw [L2.inner_def, L2.inner_def] at hsymm
  have hL : ∫ x, ⟪((ℰ.resolvent hα f : ℰ.domain) : Lp ℝ 2 m) x, g x⟫_ℝ ∂m =
      ∫ x, (ℰ.resolvent hα f : Lp ℝ 2 m) x * g x ∂m :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm])
  have hR : ∫ x, ⟪f x, ((ℰ.resolvent hα g : ℰ.domain) : Lp ℝ 2 m) x⟫_ℝ ∂m =
      ∫ x, f x * (ℰ.resolvent hα g : Lp ℝ 2 m) x ∂m :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [← hL, ← hR]
  exact hsymm

end SymmetricDirichletForm

private lemma hunt_laplace_resolvent_ae_eq {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {m : Measure E} {ℰ : SymmetricDirichletForm m} {mΔ : MeasurableSpace (OnePoint E)}
    {Ω : Type v} {mΩ : MeasurableSpace Ω} (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ)
    {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m) :
    (fun x : E ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint E, extendCompactSupport f y
          ∂H.transition t.toNNReal (OnePoint.some x)) =ᵐ[m]
      ((ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : ℰ.domain) : E → ℝ) := by
  have hcongr : ∀ x : E,
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint E, extendCompactSupport f y
          ∂H.transition t.toNNReal (OnePoint.some x)) =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint E, Option.elim y 0 (f : E → ℝ)
          ∂H.transition t.toNNReal (OnePoint.some x)) := fun x ↦
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg (Real.exp (-α * t) * ·)
      (integral_congr_ae (ae_of_all _ fun y ↦ extendCompactSupport_eq_option_elim f y))
  filter_upwards [H.resolvent_ae_eq hα f hf2] with x hx
  rw [hcongr x, hx]

namespace AssociatedHuntProcess

/-- `L²(m)` symmetry of the Laplace-transform resolvent of an `AssociatedHuntProcess` on
compactly supported continuous functions `f, g : C_c(E, ℝ)`. -/
theorem integral_resolvent_symm {E : Type u} [TopologicalSpace E]
    [MeasurableSpace E] {m : Measure E} {ℰ : SymmetricDirichletForm m}
    {mΔ : MeasurableSpace (OnePoint E)} {Ω : Type v} {mΩ : MeasurableSpace Ω}
    (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) {α : ℝ} (hα : 0 < α)
    (f g : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m) (hg2 : MemLp (g : E → ℝ) 2 m) :
    ∫ x, f x * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint E, extendCompactSupport g y
          ∂H.transition t.toNNReal (OnePoint.some x)) ∂m =
      ∫ x, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint E, extendCompactSupport f y
          ∂H.transition t.toNNReal (OnePoint.some x)) * g x ∂m := by
  let fLp : Lp ℝ 2 m := hf2.toLp (f : E → ℝ)
  let gLp : Lp ℝ 2 m := hg2.toLp (g : E → ℝ)
  have hLHS : ∫ x, f x * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
      ∫ y : OnePoint E, extendCompactSupport g y
        ∂H.transition t.toNNReal (OnePoint.some x)) ∂m =
      ∫ x, fLp x * (ℰ.resolvent hα gLp : Lp ℝ 2 m) x ∂m := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp, hunt_laplace_resolvent_ae_eq H hα g hg2] with x hfx hgx
    rw [hfx, hgx]
  have hRHS : ∫ x, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
      ∫ y : OnePoint E, extendCompactSupport f y
        ∂H.transition t.toNNReal (OnePoint.some x)) * g x ∂m =
      ∫ x, (ℰ.resolvent hα fLp : Lp ℝ 2 m) x * gLp x ∂m := by
    refine integral_congr_ae ?_
    filter_upwards [hunt_laplace_resolvent_ae_eq H hα f hf2, hg2.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]
  rw [hLHS, hRHS, SymmetricDirichletForm.integral_resolvent_mul_eq ℰ hα fLp gLp]

/-- Almost-everywhere nonnegativity of the Laplace-transform resolvent of an
`AssociatedHuntProcess` on nonnegative compactly supported continuous functions. -/
theorem resolvent_ae_nonneg_of_nonneg {E : Type u} [TopologicalSpace E]
    [MeasurableSpace E] {m : Measure E} {ℰ : SymmetricDirichletForm m}
    {mΔ : MeasurableSpace (OnePoint E)} {Ω : Type v} {mΩ : MeasurableSpace Ω}
    (H : AssociatedHuntProcess (mΔ := mΔ) ℰ mΩ) {α : ℝ} (hα : 0 < α)
    (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m) (hf : ∀ x : E, 0 ≤ f x) :
    (0 : E → ℝ) ≤ᵐ[m] fun x : E ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
      ∫ y : OnePoint E, extendCompactSupport f y
        ∂H.transition t.toNNReal (OnePoint.some x) := by
  have hf_nn : (0 : E → ℝ) ≤ᵐ[m] (hf2.toLp (f : E → ℝ) : E → ℝ) := by
    filter_upwards [hf2.coeFn_toLp] with x hx
    change (0 : ℝ) ≤ (hf2.toLp (f : E → ℝ) : E → ℝ) x
    rw [hx]; exact hf x
  filter_upwards [hunt_laplace_resolvent_ae_eq H hα f hf2,
    SymmetricDirichletForm.resolvent_nonneg_of_nonneg ℰ hα hf_nn] with x hres hnn
  exact hnn.trans_eq hres.symm

end AssociatedHuntProcess

end DirichletHuntBridges

end PaperLib.ProbabilityTheory
