module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Consistency of Global Relaxations over Probability Measure Families

This module formalizes the consistency of global probabilistic relaxations for minimizing a
real-valued objective `f : Ω → ℝ` over a metric space `Ω` with a unique global minimizer `xStar`,
following Müller–Glasmachers (2021, Corollary 3.1.1).

Given a parameterized family of probability measures `P : Θ → Measure Ω` that concentrates
arbitrarily well in tail-bounded integral around `xStar` (meaning that for every `ε > 0` and
`γ > 0`, there exists `θ : Θ` with `∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ) < ε`)
and an objective `f` continuous at `xStar` with unique global minimum `f xStar`, the infimum of
the relaxed objective `θ ↦ ∫ x, f x ∂(P θ)` equals `f xStar`. Moreover, every parameter `θStar`
attaining the minimum of the relaxed objective satisfies `∫ x, f x ∂(P θStar) = f xStar` and
collapses to the Dirac mass `P θStar = Measure.dirac xStar` (and `PMF.pure xStar` for probability
mass functions, including a direct specialization to finite discrete domains).

## Main declarations

- `Optimization.IsGlobalRelaxationFamily`, `Optimization.isGlobalRelaxationFamily_def`,
  `Optimization.isGlobalRelaxationFamily_iff`, `Optimization.IsGlobalRelaxationFamily.nonempty`,
  `Optimization.IsGlobalRelaxationFamily.le_integral`: predicate and basic API for global
  relaxation families.
- `Optimization.sInf_integral_eq_of_globalRelaxation`,
  `Optimization.IsGlobalRelaxationFamily.sInf_integral_eq`: equality between the relaxed infimum
  and `f xStar`.
- `Optimization.integral_eq_of_isMin_globalRelaxation`,
  `Optimization.IsGlobalRelaxationFamily.integral_eq_of_isMin`: attainment of `f xStar` at a
  minimizing parameter `θStar`.
- `Optimization.measure_eq_dirac_of_isMin_globalRelaxation`,
  `Optimization.IsGlobalRelaxationFamily.measure_eq_dirac_of_isMin`: collapse of a minimizing
  measure `P θStar` to `Measure.dirac xStar`.
- `Optimization.pmf_eq_pure_of_isMin_globalRelaxation`,
  `Optimization.IsGlobalRelaxationFamily.pmf_eq_pure_of_isMin`,
  `Optimization.pmf_eq_pure_of_isMin_fintype`: `PMF` specializations yielding
  `P θStar = PMF.pure xStar`.
- Concrete witnesses on `ℝ` and `Fin 2`: `Optimization.uniformIntervalMeasure`,
  `Optimization.uniformIntervalMeasure_def`, `Optimization.uniformIntervalMeasure_apply`,
  `Optimization.isProbabilityMeasure_uniformIntervalMeasure`,
  `Optimization.diracMixMeasure`, `Optimization.diracMixMeasure_def`,
  `Optimization.diracMixMeasure_apply`, `Optimization.isProbabilityMeasure_diracMixMeasure`,
  `Optimization.globalRelaxation_uniformInterval_isGlobalRelaxationFamily`,
  `Optimization.globalRelaxation_uniformInterval_sInf_eq`,
  `Optimization.globalRelaxation_diracMix_integral_sq`,
  `Optimization.globalRelaxation_diracMix_eq_dirac`,
  `Optimization.globalRelaxation_nonInjective_param_sharpness`, and
  `Optimization.globalRelaxation_nonUniqueMin_sharpness`.
-/

public section

universe u v

open Filter MeasureTheory Set
open scoped Topology

namespace Optimization

/-! ### 1. Global Relaxation Family Predicate -/

section Predicate

/-- A family `P : Θ → Measure Ω` forms a global relaxation around `xStar` for `f : Ω → ℝ` when
`f` is continuous at `xStar`, attains a unique global minimum at `xStar`, is `P θ`-integrable for
every `θ`, and allows arbitrarily small tail integrals of `max |f| 1` outside every open ball
`Metric.ball xStar γ`. -/
def IsGlobalRelaxationFamily {Ω : Type u} [MetricSpace Ω] [MeasurableSpace Ω] {Θ : Type v}
    (P : Θ → Measure Ω) (f : Ω → ℝ) (xStar : Ω) : Prop :=
  ContinuousAt f xStar ∧
    (∀ x : Ω, f xStar ≤ f x) ∧
    (∀ x : Ω, f x = f xStar → x = xStar) ∧
    (∀ θ : Θ, Integrable f (P θ)) ∧
    (∀ ε > 0, ∀ γ > 0, ∃ θ : Θ,
      (∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ)) < ε)

/-- Definitional equality for `Optimization.IsGlobalRelaxationFamily`. -/
theorem isGlobalRelaxationFamily_def {Ω : Type u} [MetricSpace Ω] [MeasurableSpace Ω]
    {Θ : Type v} (P : Θ → Measure Ω) (f : Ω → ℝ) (xStar : Ω) :
    IsGlobalRelaxationFamily P f xStar =
      (ContinuousAt f xStar ∧
        (∀ x : Ω, f xStar ≤ f x) ∧
        (∀ x : Ω, f x = f xStar → x = xStar) ∧
        (∀ θ : Θ, Integrable f (P θ)) ∧
        (∀ ε > 0, ∀ γ > 0, ∃ θ : Θ,
          (∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ)) < ε)) :=
  propext Iff.rfl

/-- Unfolding equivalence for `Optimization.IsGlobalRelaxationFamily`. -/
theorem isGlobalRelaxationFamily_iff {Ω : Type u} [MetricSpace Ω] [MeasurableSpace Ω]
    {Θ : Type v} {P : Θ → Measure Ω} {f : Ω → ℝ} {xStar : Ω} :
    IsGlobalRelaxationFamily P f xStar ↔
      ContinuousAt f xStar ∧
        (∀ x : Ω, f xStar ≤ f x) ∧
        (∀ x : Ω, f x = f xStar → x = xStar) ∧
        (∀ θ : Θ, Integrable f (P θ)) ∧
        (∀ ε > 0, ∀ γ > 0, ∃ θ : Θ,
          (∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ)) < ε) :=
  Iff.rfl

/-- Any global relaxation family has a nonempty parameter space `Θ`, witnessed by the tail
condition at `ε = 1` and `γ = 1`. -/
theorem IsGlobalRelaxationFamily.nonempty {Ω : Type u} [MetricSpace Ω] [MeasurableSpace Ω]
    {Θ : Type v} {P : Θ → Measure Ω} {f : Ω → ℝ} {xStar : Ω}
    (h : IsGlobalRelaxationFamily P f xStar) : Nonempty Θ := by
  obtain ⟨_, _, _, _, htail⟩ := h
  obtain ⟨θ, _⟩ := htail 1 zero_lt_one 1 zero_lt_one
  exact ⟨θ⟩

end Predicate

/-! ### 2. Internal Measure and Integration Helpers -/

section Helpers

private lemma le_integral_of_forall_le {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ} (hmin : ∀ x : Ω, c ≤ f x)
    (hint : Integrable f μ) : c ≤ ∫ x, f x ∂μ := by
  have hconst : ∫ _ : Ω, c ∂μ = c := by
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  calc
    c = ∫ _ : Ω, c ∂μ := hconst.symm
    _ ≤ ∫ x, f x ∂μ := integral_mono (integrable_const c) hint hmin

private lemma integrable_max_abs_one {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ max |f x| 1) μ :=
  hf.abs.sup (integrable_const (1 : ℝ))

private lemma sub_le_one_add_abs_mul_max_abs_one (y c : ℝ) :
    y - c ≤ (1 + |c|) * max |y| 1 := by
  have hy : y ≤ max |y| 1 := (le_abs_self y).trans (le_max_left _ _)
  have hc : -c ≤ |c| * max |y| 1 := by
    calc
      -c ≤ |c| := neg_le_abs c
      _ = |c| * 1 := (mul_one _).symm
      _ ≤ |c| * max |y| 1 := mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg c)
  linarith

private lemma measure_eq_dirac_of_compl_singleton_zero {Ω : Type u} [MetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {xStar : Ω} (hcompl : μ {xStar}ᶜ = 0) : μ = Measure.dirac xStar := by
  have hx_meas : MeasurableSet ({xStar} : Set Ω) := isClosed_singleton.measurableSet
  have hx_one : μ {xStar} = 1 := by
    have huniv : μ {xStar} + μ {xStar}ᶜ = μ Set.univ := by
      rw [← measure_union disjoint_compl_right hx_meas.compl, Set.union_compl_self]
    rw [measure_univ, hcompl, add_zero] at huniv
    exact huniv
  ext s hs
  have hsplit : μ (s ∩ {xStar}) + μ (s \ {xStar}) = μ s :=
    measure_inter_add_sdiff s hx_meas
  have hdiff : μ (s \ {xStar}) = 0 :=
    le_antisymm ((measure_mono (Set.sdiff_subset_compl s {xStar})).trans hcompl.le) bot_le
  rw [hdiff, add_zero] at hsplit
  rw [← hsplit]
  by_cases hx : xStar ∈ s
  · have hinter : s ∩ {xStar} = {xStar} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)
    rw [hinter, hx_one, Measure.dirac_apply_of_mem hx]
  · have hinter : s ∩ {xStar} = ∅ := Set.inter_singleton_eq_empty.mpr hx
    rw [hinter, measure_empty, Measure.dirac_apply' xStar hs, Set.indicator_of_notMem hx]

end Helpers

/-! ### 3. Main Consistency Theorems (Müller–Glasmachers 2021, Corollary 3.1.1) -/

section CoreTheorems

/-- Lower bound on every relaxed objective value for a global relaxation family:
`f xStar ≤ ∫ x, f x ∂(P θ)` for every `θ : Θ`. -/
theorem IsGlobalRelaxationFamily.le_integral {Ω : Type u} [MetricSpace Ω] [MeasurableSpace Ω]
    {Θ : Type v} {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {f : Ω → ℝ} {xStar : Ω} (h : IsGlobalRelaxationFamily P f xStar) (θ : Θ) :
    f xStar ≤ ∫ x, f x ∂(P θ) := by
  obtain ⟨_, hmin, _, hint, _⟩ := h
  exact le_integral_of_forall_le (P θ) hmin (hint θ)

/-- Consistency of the relaxed infimum: if `f` is continuous at `xStar`, globally minimized at
`xStar`, integrable against every probability measure `P θ`, and `P` satisfies the tail-integral
concentration condition around `xStar`, then `sInf (Set.range fun θ ↦ ∫ x, f x ∂(P θ)) = f xStar`
(Müller–Glasmachers 2021, Corollary 3.1.1). -/
theorem sInf_integral_eq_of_globalRelaxation {Ω : Type u} [MetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Θ : Type v} (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (f : Ω → ℝ) (xStar : Ω)
    (hcont : ContinuousAt f xStar)
    (hmin : ∀ x : Ω, f xStar ≤ f x)
    (hint : ∀ θ : Θ, Integrable f (P θ))
    (htail : ∀ ε > 0, ∀ γ > 0, ∃ θ : Θ,
      (∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ)) < ε) :
    sInf (Set.range fun θ : Θ ↦ ∫ x, f x ∂(P θ)) = f xStar := by
  obtain ⟨θ₀, _⟩ := htail 1 zero_lt_one 1 zero_lt_one
  have hne : (Set.range fun θ : Θ ↦ ∫ x, f x ∂(P θ)).Nonempty :=
    ⟨∫ x, f x ∂(P θ₀), θ₀, rfl⟩
  have hlow : ∀ y ∈ Set.range fun θ : Θ ↦ ∫ x, f x ∂(P θ), f xStar ≤ y := by
    rintro y ⟨θ, rfl⟩
    exact le_integral_of_forall_le (P θ) hmin (hint θ)
  have hbdd : BddBelow (Set.range fun θ : Θ ↦ ∫ x, f x ∂(P θ)) := ⟨f xStar, hlow⟩
  refine le_antisymm ?_ (le_csInf hne hlow)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨γ, hγ, hball⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
  let C : ℝ := 1 + |f xStar|
  have hC : 0 < C := by positivity
  let ε : ℝ := η / (2 * C)
  have hε : 0 < ε := div_pos hη (mul_pos two_pos hC)
  obtain ⟨θ, htail_lt⟩ := htail ε hε γ hγ
  let B : Set Ω := Metric.ball xStar γ
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let g : Ω → ℝ := fun x ↦ f x - f xStar
  have hg_int : Integrable g (P θ) := (hint θ).sub (integrable_const (f xStar))
  have hconst_int : ∫ _ : Ω, f xStar ∂(P θ) = f xStar := by
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hsub_eq : ∫ x, g x ∂(P θ) = (∫ x, f x ∂(P θ)) - f xStar := by
    rw [integral_sub (hint θ) (integrable_const (f xStar)), hconst_int]
  have hsplit : ∫ x, g x ∂(P θ) = (∫ x in B, g x ∂(P θ)) + (∫ x in Bᶜ, g x ∂(P θ)) :=
    (integral_add_compl hB hg_int).symm
  have hin_le : ∫ x in B, g x ∂(P θ) ≤ η / 2 := by
    have hpt : ∀ x ∈ B, g x ≤ η / 2 := fun x hx ↦ by
      have hdist : dist (f x) (f xStar) < η / 2 := hball hx
      rw [Real.dist_eq] at hdist
      exact (le_abs_self _).trans hdist.le
    have hmono : ∫ x in B, g x ∂(P θ) ≤ ∫ _ in B, (η / 2) ∂(P θ) :=
      setIntegral_mono_on hg_int.integrableOn (integrable_const (η / 2)).integrableOn hB hpt
    have hconstB : ∫ _ in B, (η / 2) ∂(P θ) = (P θ).real B * (η / 2) := by
      rw [setIntegral_const, smul_eq_mul]
    have hmeas_le : (P θ).real B ≤ 1 := by
      calc
        (P θ).real B ≤ (P θ).real Set.univ := measureReal_mono (Set.subset_univ B)
        _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    calc
      ∫ x in B, g x ∂(P θ) ≤ (P θ).real B * (η / 2) := hmono.trans_eq hconstB
      _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right hmeas_le (half_pos hη).le
      _ = η / 2 := one_mul _
  have hout_lt : ∫ x in Bᶜ, g x ∂(P θ) < η / 2 := by
    have hpt : ∀ x ∈ Bᶜ, g x ≤ C * max |f x| 1 := fun x _ ↦
      sub_le_one_add_abs_mul_max_abs_one (f x) (f xStar)
    have hCint : Integrable (fun x ↦ C * max |f x| 1) (P θ) :=
      (integrable_max_abs_one (hint θ)).const_mul C
    have hmono : ∫ x in Bᶜ, g x ∂(P θ) ≤ ∫ x in Bᶜ, C * max |f x| 1 ∂(P θ) :=
      setIntegral_mono_on hg_int.integrableOn hCint.integrableOn hB.compl hpt
    have hmul : ∫ x in Bᶜ, C * max |f x| 1 ∂(P θ) = C * ∫ x in Bᶜ, max |f x| 1 ∂(P θ) :=
      integral_const_mul C _
    have hprod : C * ∫ x in Bᶜ, max |f x| 1 ∂(P θ) < C * ε :=
      mul_lt_mul_of_pos_left htail_lt hC
    have hCε : C * ε = η / 2 := by
      dsimp only [ε]
      field_simp [hC.ne']
    exact (hmono.trans_eq hmul).trans_lt (hprod.trans_eq hCε)
  have hθ_lt : ∫ x, f x ∂(P θ) < f xStar + η := by linarith
  exact (csInf_le hbdd ⟨θ, rfl⟩).trans hθ_lt.le

/-- Dot-notation infimum consistency for `Optimization.IsGlobalRelaxationFamily`. -/
theorem IsGlobalRelaxationFamily.sInf_integral_eq {Ω : Type u} [MetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Θ : Type v} {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {f : Ω → ℝ} {xStar : Ω} (h : IsGlobalRelaxationFamily P f xStar) :
    sInf (Set.range fun θ : Θ ↦ ∫ x, f x ∂(P θ)) = f xStar := by
  obtain ⟨hcont, hmin, _, hint, htail⟩ := h
  exact sInf_integral_eq_of_globalRelaxation P f xStar hcont hmin hint htail

/-- Value attainment at a global minimizer `θStar` of the relaxed objective:
`∫ x, f x ∂(P θStar) = f xStar`. -/
theorem integral_eq_of_isMin_globalRelaxation {Ω : Type u} [MetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Θ : Type v} (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (f : Ω → ℝ) (xStar : Ω) (θStar : Θ)
    (hcont : ContinuousAt f xStar)
    (hmin : ∀ x : Ω, f xStar ≤ f x)
    (hint : ∀ θ : Θ, Integrable f (P θ))
    (htail : ∀ ε > 0, ∀ γ > 0, ∃ θ : Θ,
      (∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ)) < ε)
    (hminθ : ∀ θ : Θ, ∫ x, f x ∂(P θStar) ≤ ∫ x, f x ∂(P θ)) :
    ∫ x, f x ∂(P θStar) = f xStar := by
  have hge : f xStar ≤ ∫ x, f x ∂(P θStar) :=
    le_integral_of_forall_le (P θStar) hmin (hint θStar)
  have hle_inf : ∫ x, f x ∂(P θStar) ≤ sInf (Set.range fun θ : Θ ↦ ∫ x, f x ∂(P θ)) := by
    refine le_csInf ⟨∫ x, f x ∂(P θStar), θStar, rfl⟩ ?_
    rintro y ⟨θ, rfl⟩
    exact hminθ θ
  have hinf : sInf (Set.range fun θ : Θ ↦ ∫ x, f x ∂(P θ)) = f xStar :=
    sInf_integral_eq_of_globalRelaxation P f xStar hcont hmin hint htail
  exact le_antisymm (hle_inf.trans_eq hinf) hge

/-- Dot-notation value attainment for `Optimization.IsGlobalRelaxationFamily`. -/
theorem IsGlobalRelaxationFamily.integral_eq_of_isMin {Ω : Type u} [MetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {Θ : Type v} {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {f : Ω → ℝ} {xStar : Ω}
    (h : IsGlobalRelaxationFamily P f xStar) {θStar : Θ}
    (hminθ : ∀ θ : Θ, ∫ x, f x ∂(P θStar) ≤ ∫ x, f x ∂(P θ)) :
    ∫ x, f x ∂(P θStar) = f xStar := by
  obtain ⟨hcont, hmin, _, hint, htail⟩ := h
  exact integral_eq_of_isMin_globalRelaxation P f xStar θStar hcont hmin hint htail hminθ

/-- Measure-collapse theorem (Müller–Glasmachers 2021, Corollary 3.1.1): if `θStar` minimizes
`θ ↦ ∫ x, f x ∂(P θ)` and `xStar` is the unique global minimizer of `f`, then
`P θStar = Measure.dirac xStar`. -/
theorem measure_eq_dirac_of_isMin_globalRelaxation {Ω : Type u} [MetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {Θ : Type v} (P : Θ → Measure Ω)
    [∀ θ, IsProbabilityMeasure (P θ)] (f : Ω → ℝ) (xStar : Ω) (θStar : Θ)
    (hcont : ContinuousAt f xStar)
    (hmin : ∀ x : Ω, f xStar ≤ f x)
    (huniq : ∀ x : Ω, f x = f xStar → x = xStar)
    (hint : ∀ θ : Θ, Integrable f (P θ))
    (htail : ∀ ε > 0, ∀ γ > 0, ∃ θ : Θ,
      (∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ)) < ε)
    (hminθ : ∀ θ : Θ, ∫ x, f x ∂(P θStar) ≤ ∫ x, f x ∂(P θ)) :
    P θStar = Measure.dirac xStar := by
  have hint_eq : ∫ x, f x ∂(P θStar) = f xStar :=
    integral_eq_of_isMin_globalRelaxation P f xStar θStar hcont hmin hint htail hminθ
  have hconst_int : ∫ _ : Ω, f xStar ∂(P θStar) = f xStar := by
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hsub_zero : ∫ x, (f x - f xStar) ∂(P θStar) = 0 := by
    rw [integral_sub (hint θStar) (integrable_const (f xStar)), hint_eq, hconst_int, sub_self]
  have hae_zero : (fun x ↦ f x - f xStar) =ᵐ[P θStar] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hmin x))
      ((hint θStar).sub (integrable_const (f xStar)))).mp hsub_zero
  have hae_eq : ∀ᵐ x ∂(P θStar), x = xStar :=
    hae_zero.mono fun x hx ↦ huniq x (sub_eq_zero.mp hx)
  have hcompl : (P θStar) {xStar}ᶜ = 0 := by
    rw [ae_iff] at hae_eq
    exact hae_eq
  exact measure_eq_dirac_of_compl_singleton_zero hcompl

/-- Dot-notation measure collapse for `Optimization.IsGlobalRelaxationFamily`. -/
theorem IsGlobalRelaxationFamily.measure_eq_dirac_of_isMin {Ω : Type u} [MetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {Θ : Type v} {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {f : Ω → ℝ} {xStar : Ω}
    (h : IsGlobalRelaxationFamily P f xStar) {θStar : Θ}
    (hminθ : ∀ θ : Θ, ∫ x, f x ∂(P θStar) ≤ ∫ x, f x ∂(P θ)) :
    P θStar = Measure.dirac xStar := by
  obtain ⟨hcont, hmin, huniq, hint, htail⟩ := h
  exact measure_eq_dirac_of_isMin_globalRelaxation P f xStar θStar hcont hmin huniq hint htail hminθ

end CoreTheorems

/-! ### 4. Probability Mass Function Specializations -/

section PMFSpecializations

/-- Metric-space `PMF` specialization of `Optimization.measure_eq_dirac_of_isMin_globalRelaxation`:
every minimizing parameter `θStar` satisfies `P θStar = PMF.pure xStar`. -/
theorem pmf_eq_pure_of_isMin_globalRelaxation {Ω : Type u} [MetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {Θ : Type v} (P : Θ → PMF Ω) (f : Ω → ℝ) (xStar : Ω) (θStar : Θ)
    (hcont : ContinuousAt f xStar)
    (hmin : ∀ x : Ω, f xStar ≤ f x)
    (huniq : ∀ x : Ω, f x = f xStar → x = xStar)
    (hint : ∀ θ : Θ, Integrable f (P θ).toMeasure)
    (htail : ∀ ε > 0, ∀ γ > 0, ∃ θ : Θ,
      (∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ).toMeasure) < ε)
    (hminθ : ∀ θ : Θ, ∫ x, f x ∂(P θStar).toMeasure ≤ ∫ x, f x ∂(P θ).toMeasure) :
    P θStar = PMF.pure xStar := by
  have hmeas : (P θStar).toMeasure = Measure.dirac xStar :=
    measure_eq_dirac_of_isMin_globalRelaxation (fun θ ↦ (P θ).toMeasure) f xStar θStar
      hcont hmin huniq hint htail hminθ
  have hpure : (P θStar).toMeasure = (PMF.pure xStar).toMeasure := by
    rw [hmeas, PMF.toMeasure_pure]
  exact PMF.toMeasure_injective hpure

/-- Dot-notation `PMF` specialization for `Optimization.IsGlobalRelaxationFamily`. -/
theorem IsGlobalRelaxationFamily.pmf_eq_pure_of_isMin {Ω : Type u} [MetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {Θ : Type v} {P : Θ → PMF Ω}
    {f : Ω → ℝ} {xStar : Ω}
    (h : IsGlobalRelaxationFamily (fun θ ↦ (P θ).toMeasure) f xStar) {θStar : Θ}
    (hminθ : ∀ θ : Θ, ∫ x, f x ∂(P θStar).toMeasure ≤ ∫ x, f x ∂(P θ).toMeasure) :
    P θStar = PMF.pure xStar := by
  obtain ⟨hcont, hmin, huniq, hint, htail⟩ := h
  exact pmf_eq_pure_of_isMin_globalRelaxation P f xStar θStar hcont hmin huniq hint htail hminθ

@[instance_reducible]
private noncomputable def discreteUnitMetric {Ω : Type u} : MetricSpace Ω := by
  classical
  let _ : TopologicalSpace Ω := ⊥
  have _ : DiscreteTopology Ω := ⟨rfl⟩
  exact MetricSpace.ofDistTopology (fun x y : Ω ↦ if x = y then (0 : ℝ) else 1)
    (fun _ ↦ by simp) (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, one_pos, fun y hy ↦ by
        have hxy : x = y := by by_contra hne; simp [hne] at hy
        rwa [← hxy]⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun x y h ↦ by by_contra hne; simp [hne] at h)

private lemma discreteUnitMetric_dist_of_ne {Ω : Type u} {x y : Ω} (h : x ≠ y) :
    @dist Ω (@discreteUnitMetric Ω).toDist x y = 1 := by
  classical
  change (if x = y then (0 : ℝ) else 1) = 1
  simp [h]

/-- Finite-domain `PMF` specialization of Müller–Glasmachers (2021, Corollary 3.1.1): on any
finite type `Ω`, if `xStar` is the unique global minimizer of `f : Ω → ℝ`, the family `P : Θ →
PMF Ω` can place arbitrarily close to unit probability mass on `xStar`, and `θStar` minimizes the
expected objective `θ ↦ ∑ x, (P θ x).toReal * f x`, then `P θStar = PMF.pure xStar`. -/
theorem pmf_eq_pure_of_isMin_fintype {Ω : Type u} [Fintype Ω] {Θ : Type v}
    (P : Θ → PMF Ω) (f : Ω → ℝ) (xStar : Ω) (θStar : Θ)
    (hmin : ∀ x : Ω, f xStar ≤ f x)
    (huniq : ∀ x : Ω, f x = f xStar → x = xStar)
    (htail : ∀ ε > 0, ∃ θ : Θ, 1 - ε < (P θ xStar).toReal)
    (hminθ : ∀ θ : Θ,
      (∑ x : Ω, (P θStar x).toReal * f x) ≤ ∑ x : Ω, (P θ x).toReal * f x) :
    P θStar = PMF.pure xStar := by
  classical
  let _ : MetricSpace Ω := discreteUnitMetric
  let _ : MeasurableSpace Ω := ⊤
  have hOpens : OpensMeasurableSpace Ω := ⟨le_top⟩
  have hSing : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hdisc : DiscreteTopology Ω := by
    rw [discreteTopology_iff_singleton_mem_nhds]
    intro x
    rw [Metric.mem_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    by_contra hne
    have h1 : dist y x = 1 := discreteUnitMetric_dist_of_ne hne
    have h2 : dist y x < 1 / 2 := hy
    linarith
  have hcont : ContinuousAt f xStar := continuous_of_discreteTopology.continuousAt
  have hint : ∀ θ : Θ, Integrable f (P θ).toMeasure := fun θ ↦ Integrable.of_finite
  have hint_eq : ∀ θ : Θ, ∫ x, f x ∂(P θ).toMeasure = ∑ x : Ω, (P θ x).toReal * f x := by
    intro θ
    rw [integral_fintype (hint θ)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_def, PMF.toMeasure_apply_singleton (P θ) x trivial, smul_eq_mul]
  have hminθ' : ∀ θ : Θ,
      ∫ x, f x ∂(P θStar).toMeasure ≤ ∫ x, f x ∂(P θ).toMeasure := by
    intro θ
    rw [hint_eq θStar, hint_eq θ]
    exact hminθ θ
  have htail' : ∀ ε > 0, ∀ γ > 0, ∃ θ : Θ,
      (∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ).toMeasure) < ε := by
    intro ε hε γ hγ
    let M : ℝ := 1 + ∑ x : Ω, max |f x| 1
    have hM_pos : 0 < M := by
      have hsum_nn : 0 ≤ ∑ x : Ω, max |f x| 1 :=
        Finset.sum_nonneg fun x _ ↦ le_trans zero_le_one (le_max_right _ _)
      linarith
    obtain ⟨θ, hθ⟩ := htail (ε / M) (div_pos hε hM_pos)
    refine ⟨θ, ?_⟩
    have hsub : (Metric.ball xStar γ)ᶜ ⊆ ({xStar} : Set Ω)ᶜ := by
      intro x hx hmem
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      exact hx (Metric.mem_ball_self hγ)
    have hmax_int : Integrable (fun x ↦ max |f x| 1) (P θ).toMeasure := Integrable.of_finite
    have hmono1 :
        ∫ x in (Metric.ball xStar γ)ᶜ, max |f x| 1 ∂(P θ).toMeasure ≤
          ∫ x in ({xStar} : Set Ω)ᶜ, max |f x| 1 ∂(P θ).toMeasure :=
      setIntegral_mono_set hmax_int.integrableOn
        (Filter.Eventually.of_forall fun x ↦ le_trans zero_le_one (le_max_right _ _))
        (Filter.Eventually.of_forall hsub)
    have hpt_le : ∀ x ∈ ({xStar} : Set Ω)ᶜ, max |f x| 1 ≤ M := fun x _ ↦ by
      have hle_sum : max |f x| 1 ≤ ∑ y : Ω, max |f y| 1 :=
        Finset.single_le_sum (f := fun y : Ω ↦ max |f y| 1)
          (fun y _ ↦ le_trans zero_le_one (le_max_right _ _)) (Finset.mem_univ x)
      dsimp only [M]
      linarith
    have hmono2 :
        ∫ x in ({xStar} : Set Ω)ᶜ, max |f x| 1 ∂(P θ).toMeasure ≤
          ∫ _ in ({xStar} : Set Ω)ᶜ, M ∂(P θ).toMeasure :=
      setIntegral_mono_on hmax_int.integrableOn (integrable_const M).integrableOn trivial hpt_le
    have hconstC :
        ∫ _ in ({xStar} : Set Ω)ᶜ, M ∂(P θ).toMeasure =
          (P θ).toMeasure.real ({xStar} : Set Ω)ᶜ * M := by
      rw [setIntegral_const, smul_eq_mul]
    have hcompl_real : (P θ).toMeasure.real ({xStar} : Set Ω)ᶜ = 1 - (P θ xStar).toReal := by
      have hsum :
          (P θ).toMeasure.real ({xStar} : Set Ω) + (P θ).toMeasure.real ({xStar} : Set Ω)ᶜ = 1 := by
        rw [measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ← measure_union disjoint_compl_right (MeasurableSet.singleton xStar).compl,
          Set.union_compl_self, measure_univ, ENNReal.toReal_one]
      rw [measureReal_def, PMF.toMeasure_apply_singleton (P θ) xStar trivial] at hsum
      linarith
    have hlt_real : (P θ).toMeasure.real ({xStar} : Set Ω)ᶜ < ε / M := by
      rw [hcompl_real]
      linarith
    have hprod_lt : (P θ).toMeasure.real ({xStar} : Set Ω)ᶜ * M < ε :=
      (mul_lt_mul_of_pos_right hlt_real hM_pos).trans_eq (div_mul_cancel₀ ε hM_pos.ne')
    exact (hmono1.trans hmono2).trans_lt (hconstC ▸ hprod_lt)
  exact pmf_eq_pure_of_isMin_globalRelaxation P f xStar θStar
    hcont hmin huniq hint htail' hminθ'

end PMFSpecializations

/-! ### 5. Concrete Witnesses and Sharpness Results -/

section Witnesses

private lemma isGlobalRelaxationFamily_sq_zero {Θ : Type v} (P : Θ → Measure ℝ)
    (hint : ∀ θ : Θ, Integrable (fun x : ℝ ↦ x ^ 2) (P θ))
    (htail : ∀ ε > 0, ∀ γ > 0, ∃ θ : Θ,
      (∫ x in (Metric.ball (0 : ℝ) γ)ᶜ, max |(fun x : ℝ ↦ x ^ 2) x| 1 ∂(P θ)) < ε) :
    IsGlobalRelaxationFamily P (fun x : ℝ ↦ x ^ 2) 0 := by
  refine ⟨(continuous_pow 2).continuousAt, fun x ↦ ?_, fun x hx ↦ ?_, hint, htail⟩
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg x
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hx
    exact sq_eq_zero_iff.mp hx

private lemma setIntegral_compl_ball_dirac_self {Ω : Type u} [MetricSpace Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {xStar : Ω} {γ : ℝ} (hγ : 0 < γ)
    (g : Ω → ℝ) :
    ∫ x in (Metric.ball xStar γ)ᶜ, g x ∂(Measure.dirac xStar) = 0 := by
  classical
  have hnot : xStar ∉ (Metric.ball xStar γ)ᶜ :=
    notMem_compl_iff.mpr (Metric.mem_ball_self hγ)
  rw [restrict_dirac, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), integral_zero_measure]

/-- Uniform probability measure on `[-θ, θ]` for `θ ∈ Set.Ioi (0 : ℝ)`. -/
noncomputable def uniformIntervalMeasure (θ : Set.Ioi (0 : ℝ)) : Measure ℝ :=
  ENNReal.ofReal (2 * θ.1)⁻¹ • volume.restrict (Set.Icc (-θ.1) θ.1)

/-- Definitional formula for `Optimization.uniformIntervalMeasure`. -/
theorem uniformIntervalMeasure_def (θ : Set.Ioi (0 : ℝ)) :
    uniformIntervalMeasure θ =
      ENNReal.ofReal (2 * θ.1)⁻¹ • volume.restrict (Set.Icc (-θ.1) θ.1) := by
  rfl

/-- Evaluation of `Optimization.uniformIntervalMeasure` on measurable sets. -/
theorem uniformIntervalMeasure_apply (θ : Set.Ioi (0 : ℝ)) {s : Set ℝ} (hs : MeasurableSet s) :
    uniformIntervalMeasure θ s = ENNReal.ofReal (2 * θ.1)⁻¹ * volume (s ∩ Set.Icc (-θ.1) θ.1) := by
  rw [uniformIntervalMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hs]

/-- Every `Optimization.uniformIntervalMeasure θ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformIntervalMeasure (θ : Set.Ioi (0 : ℝ)) :
    IsProbabilityMeasure (uniformIntervalMeasure θ) := by
  refine ⟨?_⟩
  rw [uniformIntervalMeasure_apply θ MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  have hpos : 0 < 2 * θ.1 := by linarith [show (0 : ℝ) < θ.1 from θ.2]
  have hsub : θ.1 - -θ.1 = 2 * θ.1 := by ring
  rw [hsub, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one]

local instance instIsProbabilityMeasureUniformIntervalMeasure (θ : Set.Ioi (0 : ℝ)) :
    IsProbabilityMeasure (uniformIntervalMeasure θ) :=
  isProbabilityMeasure_uniformIntervalMeasure θ

/-- The non-atomic uniform-interval relaxation family on `Θ = Set.Ioi (0 : ℝ)` satisfies
`Optimization.IsGlobalRelaxationFamily` for `f x = x ^ 2` around `xStar = 0`. -/
theorem globalRelaxation_uniformInterval_isGlobalRelaxationFamily :
    IsGlobalRelaxationFamily uniformIntervalMeasure (fun x : ℝ ↦ x ^ 2) 0 := by
  refine isGlobalRelaxationFamily_sq_zero uniformIntervalMeasure (fun θ ↦ ?_) (fun ε hε γ hγ ↦ ?_)
  · have hint_icc : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Set.Icc (-θ.1) θ.1) volume :=
      (continuous_pow 2).continuousOn.integrableOn_Icc
    rw [uniformIntervalMeasure_def]
    exact hint_icc.smul_measure ENNReal.ofReal_ne_top
  · let θ : Set.Ioi (0 : ℝ) := ⟨γ / 2, half_pos hγ⟩
    refine ⟨θ, ?_⟩
    have hdisj : Disjoint (Metric.ball (0 : ℝ) γ)ᶜ (Set.Icc (-θ.1) θ.1) := by
      rw [Set.disjoint_left]
      intro x hx_out hx_icc
      apply hx_out
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hx_icc).trans_lt (half_lt_self hγ)
    have hzero : (uniformIntervalMeasure θ).restrict (Metric.ball (0 : ℝ) γ)ᶜ = 0 := by
      rw [uniformIntervalMeasure_def, Measure.restrict_smul,
        Measure.restrict_restrict Metric.isOpen_ball.measurableSet.compl, hdisj.inter_eq,
        Measure.restrict_empty, smul_zero]
    rw [hzero, integral_zero_measure]
    exact hε

/-- For the non-atomic uniform-interval relaxation of `f x = x ^ 2` over `Θ = Set.Ioi (0 : ℝ)`,
the infimum of the relaxed objective equals `0`, even though every parameter gives a strictly
positive expectation. -/
theorem globalRelaxation_uniformInterval_sInf_eq :
    sInf (Set.range fun θ : Set.Ioi (0 : ℝ) ↦
        ∫ x : ℝ, x ^ 2 ∂(uniformIntervalMeasure θ)) = 0 ∧
      ∀ θ : Set.Ioi (0 : ℝ), 0 < ∫ x : ℝ, x ^ 2 ∂(uniformIntervalMeasure θ) := by
  refine ⟨?_, fun θ ↦ ?_⟩
  · simpa using globalRelaxation_uniformInterval_isGlobalRelaxationFamily.sInf_integral_eq
  · have hnonneg : 0 ≤ ∫ x : ℝ, x ^ 2 ∂(uniformIntervalMeasure θ) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnonneg ?_
    intro hzero
    obtain ⟨_, _, _, hint, _⟩ := globalRelaxation_uniformInterval_isGlobalRelaxationFamily
    have hae : (fun x : ℝ ↦ x ^ 2) =ᵐ[uniformIntervalMeasure θ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hint θ)).mp hzero.symm
    have hcompl : (uniformIntervalMeasure θ) ({0} : Set ℝ)ᶜ = 0 := by
      have hae0 : ∀ᵐ x ∂(uniformIntervalMeasure θ), x = 0 :=
        hae.mono fun x hx ↦ sq_eq_zero_iff.mp hx
      rwa [ae_iff] at hae0
    have hsub : Set.Ioo (0 : ℝ) θ.1 ⊆ ({0} : Set ℝ)ᶜ := fun x hx h0 ↦ by
      rw [Set.mem_singleton_iff] at h0
      linarith [hx.1]
    have hsub_icc : Set.Ioo (0 : ℝ) θ.1 ⊆ Set.Icc (-θ.1) θ.1 := fun x hx ↦
      ⟨by linarith [hx.1, show (0 : ℝ) < θ.1 from θ.2], hx.2.le⟩
    have hpos_meas : 0 < (uniformIntervalMeasure θ) (Set.Ioo (0 : ℝ) θ.1) := by
      rw [uniformIntervalMeasure_apply θ measurableSet_Ioo, Set.inter_eq_left.mpr hsub_icc,
        Real.volume_Ioo, sub_zero]
      have hpos : 0 < 2 * θ.1 := by linarith [show (0 : ℝ) < θ.1 from θ.2]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
      have hval : (2 * θ.1)⁻¹ * θ.1 = 1 / 2 := by
        field_simp [(show (0 : ℝ) < θ.1 from θ.2).ne']
      rw [hval]
      simp
    have hle : (uniformIntervalMeasure θ) (Set.Ioo (0 : ℝ) θ.1) ≤ 0 :=
      (measure_mono hsub).trans hcompl.le
    exact (not_le_of_gt hpos_meas) hle

/-- Convex-combination Dirac-mixing measure `(1 - θ/(1+θ)) δ_0 + (θ/(1+θ)) δ_1` on `ℝ`
indexed by `θ ∈ Set.Ici (0 : ℝ)`. -/
noncomputable def diracMixMeasure (θ : Set.Ici (0 : ℝ)) : Measure ℝ :=
  ENNReal.ofReal (1 - θ.1 / (1 + θ.1)) • Measure.dirac 0 +
    ENNReal.ofReal (θ.1 / (1 + θ.1)) • Measure.dirac 1

/-- Definitional formula for `Optimization.diracMixMeasure`. -/
theorem diracMixMeasure_def (θ : Set.Ici (0 : ℝ)) :
    diracMixMeasure θ =
      ENNReal.ofReal (1 - θ.1 / (1 + θ.1)) • Measure.dirac 0 +
        ENNReal.ofReal (θ.1 / (1 + θ.1)) • Measure.dirac 1 := by
  rfl

/-- Evaluation of `Optimization.diracMixMeasure` on sets. -/
theorem diracMixMeasure_apply (θ : Set.Ici (0 : ℝ)) (s : Set ℝ) :
    diracMixMeasure θ s =
      ENNReal.ofReal (1 - θ.1 / (1 + θ.1)) * Measure.dirac 0 s +
        ENNReal.ofReal (θ.1 / (1 + θ.1)) * Measure.dirac 1 s := by
  rw [diracMixMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

private lemma diracMixWeight_mem_Icc (θ : Set.Ici (0 : ℝ)) :
    θ.1 / (1 + θ.1) ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ θ.1 := θ.2
  have hden : 0 < 1 + θ.1 := by linarith
  refine ⟨div_nonneg h0 hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Every `Optimization.diracMixMeasure θ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_diracMixMeasure (θ : Set.Ici (0 : ℝ)) :
    IsProbabilityMeasure (diracMixMeasure θ) := by
  refine ⟨?_⟩
  rw [diracMixMeasure_apply, measure_univ, measure_univ, mul_one, mul_one]
  have hw := diracMixWeight_mem_Icc θ
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hw.2) hw.1]
  ring_nf
  exact ENNReal.ofReal_one

local instance instIsProbabilityMeasureDiracMixMeasure (θ : Set.Ici (0 : ℝ)) :
    IsProbabilityMeasure (diracMixMeasure θ) :=
  isProbabilityMeasure_diracMixMeasure θ

/-- Exact integral of `x ↦ x ^ 2` against `Optimization.diracMixMeasure θ`. -/
theorem globalRelaxation_diracMix_integral_sq (θ : Set.Ici (0 : ℝ)) :
    ∫ x : ℝ, x ^ 2 ∂(diracMixMeasure θ) = θ.1 / (1 + θ.1) := by
  have h0 : Integrable (fun x : ℝ ↦ x ^ 2)
      (ENNReal.ofReal (1 - θ.1 / (1 + θ.1)) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2)
      (ENNReal.ofReal (θ.1 / (1 + θ.1)) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [diracMixMeasure_def, integral_add_measure h0 h1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  have hw := diracMixWeight_mem_Icc θ
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2), ENNReal.toReal_ofReal hw.1]
  norm_num

/-- The Dirac-mixing family on `Θ = Set.Ici (0 : ℝ)` satisfies
`Optimization.IsGlobalRelaxationFamily` for `f x = x ^ 2` around `xStar = 0`, is minimized at
`θStar = ⟨0, le_rfl⟩`, and every minimizer `θStar` collapses to `Measure.dirac 0`. -/
theorem globalRelaxation_diracMix_eq_dirac :
    IsGlobalRelaxationFamily diracMixMeasure (fun x : ℝ ↦ x ^ 2) 0 ∧
      (∀ θ : Set.Ici (0 : ℝ),
        ∫ x : ℝ, x ^ 2 ∂(diracMixMeasure ⟨0, le_rfl⟩) ≤
          ∫ x : ℝ, x ^ 2 ∂(diracMixMeasure θ)) ∧
      (∀ θStar : Set.Ici (0 : ℝ),
        (∀ θ : Set.Ici (0 : ℝ),
          ∫ x : ℝ, x ^ 2 ∂(diracMixMeasure θStar) ≤
            ∫ x : ℝ, x ^ 2 ∂(diracMixMeasure θ)) →
        diracMixMeasure θStar = Measure.dirac 0) := by
  have hfam : IsGlobalRelaxationFamily diracMixMeasure (fun x : ℝ ↦ x ^ 2) 0 := by
    refine isGlobalRelaxationFamily_sq_zero diracMixMeasure (fun θ ↦ ?_) (fun ε hε γ hγ ↦ ?_)
    · have h0 : Integrable (fun x : ℝ ↦ x ^ 2)
          (ENNReal.ofReal (1 - θ.1 / (1 + θ.1)) • Measure.dirac (0 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have h1 : Integrable (fun x : ℝ ↦ x ^ 2)
          (ENNReal.ofReal (θ.1 / (1 + θ.1)) • Measure.dirac (1 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [diracMixMeasure_def]
      exact h0.add_measure h1
    · refine ⟨⟨0, le_rfl⟩, ?_⟩
      have hzero : diracMixMeasure ⟨0, le_rfl⟩ = Measure.dirac 0 := by
        rw [diracMixMeasure_def]
        simp
      rw [hzero, setIntegral_compl_ball_dirac_self hγ]
      exact hε
  refine ⟨hfam, fun θ ↦ ?_, fun θStar hminθ ↦ hfam.measure_eq_dirac_of_isMin hminθ⟩
  rw [globalRelaxation_diracMix_integral_sq, globalRelaxation_diracMix_integral_sq]
  simpa using (diracMixWeight_mem_Icc θ).1

/-- Parameter non-uniqueness sharpness witness: for the constant family `P : Fin 2 → Measure ℝ`
given by `P _ = Measure.dirac 0` and `f x = x ^ 2`, both `0` and `1` minimize the relaxed
objective and collapse to `Measure.dirac 0`, even though `(0 : Fin 2) ≠ 1`. Thus uniqueness of the
minimizing measure does not imply uniqueness of the parameter when `θ ↦ P θ` is non-injective. -/
theorem globalRelaxation_nonInjective_param_sharpness :
    let P : Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac 0
    IsGlobalRelaxationFamily P (fun x : ℝ ↦ x ^ 2) 0 ∧
      (∀ θ : Fin 2, ∫ x : ℝ, x ^ 2 ∂(P 0) ≤ ∫ x : ℝ, x ^ 2 ∂(P θ)) ∧
      (∀ θ : Fin 2, ∫ x : ℝ, x ^ 2 ∂(P 1) ≤ ∫ x : ℝ, x ^ 2 ∂(P θ)) ∧
      P 0 = Measure.dirac 0 ∧ P 1 = Measure.dirac 0 ∧ (0 : Fin 2) ≠ 1 := by
  intro P
  have hfam : IsGlobalRelaxationFamily P (fun x : ℝ ↦ x ^ 2) 0 :=
    isGlobalRelaxationFamily_sq_zero P (fun _ ↦ integrable_dirac (by simp)) fun ε hε γ hγ ↦
      ⟨0, (setIntegral_compl_ball_dirac_self hγ _).trans_lt hε⟩
  exact ⟨hfam, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    hfam.measure_eq_dirac_of_isMin (θStar := (0 : Fin 2)) fun _ ↦ le_rfl,
    hfam.measure_eq_dirac_of_isMin (θStar := (1 : Fin 2)) fun _ ↦ le_rfl, by decide⟩

/-- Sharpness witness for unique global minimality (`huniq`): for `f x = x ^ 2 * (x - 1) ^ 2`
and `P : Bool → Measure ℝ` with `P true = Measure.dirac 0` and `P false = Measure.dirac 1`, every
hypothesis except `∀ x, f x = f 0 → x = 0` holds around `xStar = 0`, and `θStar = false`
minimizes the relaxed objective, yet `P false ≠ Measure.dirac 0`. -/
theorem globalRelaxation_nonUniqueMin_sharpness :
    let P : Bool → Measure ℝ := fun b ↦ if b then Measure.dirac 0 else Measure.dirac 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2 * (x - 1) ^ 2
    ContinuousAt f 0 ∧ (∀ x : ℝ, f 0 ≤ f x) ∧ (∀ b : Bool, Integrable f (P b)) ∧
      (∀ ε > 0, ∀ γ > 0, ∃ b : Bool,
        (∫ x in (Metric.ball (0 : ℝ) γ)ᶜ, max |f x| 1 ∂(P b)) < ε) ∧
      (∀ b : Bool, ∫ x : ℝ, f x ∂(P false) ≤ ∫ x : ℝ, f x ∂(P b)) ∧
      P false ≠ Measure.dirac 0 := by
  intro P f
  have hcont : ContinuousAt f 0 :=
    ((continuous_pow 2).mul ((continuous_id.sub continuous_const).pow 2)).continuousAt
  have hmin : ∀ x : ℝ, f 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    have h0 : (0 : ℝ) ^ 2 * (0 - 1) ^ 2 = 0 := by norm_num
    rw [h0]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hint : ∀ b : Bool, Integrable f (P b) := fun b ↦ by
    cases b <;> simp only [P, ↓reduceIte, Bool.false_eq_true] <;> exact integrable_dirac (by simp)
  have htail : ∀ ε > 0, ∀ γ > 0, ∃ b : Bool,
      (∫ x in (Metric.ball (0 : ℝ) γ)ᶜ, max |f x| 1 ∂(P b)) < ε := by
    intro ε hε γ hγ
    refine ⟨true, ?_⟩
    have htrue : P true = Measure.dirac 0 := rfl
    rw [htrue, setIntegral_compl_ball_dirac_self hγ]
    exact hε
  have hminθ : ∀ b : Bool, ∫ x : ℝ, f x ∂(P false) ≤ ∫ x : ℝ, f x ∂(P b) := by
    intro b
    cases b <;> simp only [P, f, ↓reduceIte, Bool.false_eq_true, integral_dirac] <;> norm_num
  have hne : P false ≠ Measure.dirac 0 := by
    dsimp only [P]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact MeasureTheory.dirac_ne_dirac (by norm_num)
  exact ⟨hcont, hmin, hint, htail, hminθ, hne⟩

end Witnesses

end Optimization
