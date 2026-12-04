module

public import PaperLib.Probability.PointProcess.SecondOrderPoincare
public import PaperLib.Probability.StochasticGeometry.RggSubgraph

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Finite-Measure Random Geometric Subgraph Counts and Poisson Concentration Bridges

Finite-measure restriction `rggSubgraphCountFinite` of the random geometric subgraph count
`rggSubgraphCount`, its standardization `rggSubgraphNormalizedFinite`, Giry measurability on the
space of measures, exact law transfer from `poissonConfigMeasure` windows to `Λ.poissonLaw`,
and finite-intensity Poisson Sobolev and finite second-order Poincaré bounds under standard Lean
axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.rggSubgraphCountFinite`: finite-measure truncation of
  `rggSubgraphCount` vanishing off `{μ | μ Set.univ < ⊤}`.
* `PaperLib.ProbabilityTheory.rggSubgraphNormalizedFinite`: centered and variance-standardized
  finite-measure subgraph count on `Measure X`.

## Main results

* `PaperLib.ProbabilityTheory.rggSubgraphCountFinite_nonneg`,
  `PaperLib.ProbabilityTheory.rggSubgraphCountFinite_eq_rggSubgraphCount`,
  `PaperLib.ProbabilityTheory.rggSubgraphCountFinite_eq_of_isFiniteMeasure`,
  `PaperLib.ProbabilityTheory.rggSubgraphCountFinite_window_toMeasure`,
  `PaperLib.ProbabilityTheory.rggSubgraphCountFinite_le_measureReal_pow`,
  `PaperLib.ProbabilityTheory.measurable_rggSubgraphCountFinite`:
  mass bounds and Giry measurability on second-countable Borel metric spaces.
* `PaperLib.ProbabilityTheory.measurable_rggSubgraphNormalizedFinite`,
  `PaperLib.ProbabilityTheory.integral_rggSubgraphNormalizedFinite_eq_zero`,
  `PaperLib.ProbabilityTheory.variance_rggSubgraphNormalizedFinite_eq_one`,
  `PaperLib.ProbabilityTheory.hasLaw_window_toMeasure_poissonConfigMeasure`,
  `PaperLib.ProbabilityTheory.rggSubgraphNormalized_window_eq_comp_finite`:
  standardization and exact Poisson window law transfer.
* `PaperLib.ProbabilityTheory.integrable_add_two_pow_poissonMeasure`,
  `PaperLib.ProbabilityTheory.integrable_measureReal_univ_add_two_pow_poissonLaw`,
  `PaperLib.ProbabilityTheory.inPoissonSobolev_rggSubgraphCountFinite`,
  `PaperLib.ProbabilityTheory.inPoissonSobolev_rggSubgraphNormalizedFinite`,
  `PaperLib.ProbabilityTheory.poissonSecondOrderENN_rggSubgraphCountFinite_ne_top`,
  `PaperLib.ProbabilityTheory.poissonSecondOrderENN_rggSubgraphNormalizedFinite_ne_top`:
  polynomial Poisson moments, `InPoissonSobolev` membership, and finiteness of `A₁ENN..A₅ENN` for
  finite intensities under standard Lean axioms.

## References

* G. Last, G. Peccati, and M. Schulte, *Normal approximation on Poisson spaces: Mehler's formula,
  second order Poincaré inequalities and stabilization*, Probab. Theory Related Fields 165,
  667–723 (2016), Theorem 1.2.
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-Measure Subgraph Count and Giry Measurability -/

section FiniteSubgraphCount

variable {q : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Finite-measure restriction of `rggSubgraphCount G r μ`, matching `rggSubgraphCount G r μ`
when `μ Set.univ < ⊤` and vanishing on infinite measures. -/
def rggSubgraphCountFinite (G : SimpleGraph (Fin q)) (r : ℝ) (μ : Measure X) : ℝ :=
  if μ Set.univ < ⊤ then rggSubgraphCount G r μ else 0

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.rggSubgraphCountFinite`. -/
theorem rggSubgraphCountFinite_apply (G : SimpleGraph (Fin q)) (r : ℝ) (μ : Measure X) :
    rggSubgraphCountFinite G r μ =
      if μ Set.univ < ⊤ then rggSubgraphCount G r μ else 0 := by rfl

/-- `rggSubgraphCountFinite G r μ` is always nonnegative. -/
theorem rggSubgraphCountFinite_nonneg (G : SimpleGraph (Fin q)) (r : ℝ) (μ : Measure X) :
    0 ≤ rggSubgraphCountFinite G r μ := by
  rw [rggSubgraphCountFinite_apply]
  split_ifs
  · exact rggSubgraphCount_nonneg G r μ
  · exact le_rfl

/-- On any measure with finite total mass `μ Set.univ < ⊤`, `rggSubgraphCountFinite` agrees with
`rggSubgraphCount`. -/
theorem rggSubgraphCountFinite_eq_rggSubgraphCount (G : SimpleGraph (Fin q)) (r : ℝ)
    {μ : Measure X} (hμ : μ Set.univ < ⊤) :
    rggSubgraphCountFinite G r μ = rggSubgraphCount G r μ := by
  rw [rggSubgraphCountFinite_apply, ite_eq_left hμ]

/-- On any `[IsFiniteMeasure μ]`, `rggSubgraphCountFinite` agrees with `rggSubgraphCount`. -/
theorem rggSubgraphCountFinite_eq_of_isFiniteMeasure (G : SimpleGraph (Fin q)) (r : ℝ)
    (μ : Measure X) [IsFiniteMeasure μ] :
    rggSubgraphCountFinite G r μ = rggSubgraphCount G r μ :=
  rggSubgraphCountFinite_eq_rggSubgraphCount G r (measure_lt_top μ Set.univ)

/-- On any bounded window restriction `(ω.window W).toMeasure` of a locally finite configuration
`ω : PointConfig X`, `rggSubgraphCountFinite` equals `rggSubgraphCount` everywhere. -/
theorem rggSubgraphCountFinite_window_toMeasure (G : SimpleGraph (Fin q)) (r : ℝ)
    {W : Set X} (hWb : IsBounded W) (ω : PointConfig X) :
    rggSubgraphCountFinite G r (ω.window W).toMeasure =
      rggSubgraphCount G r (ω.window W).toMeasure := by
  refine rggSubgraphCountFinite_eq_rggSubgraphCount G r ?_
  rw [PointConfig.toMeasure_apply _ MeasurableSet.univ, Set.inter_univ, PointConfig.pts_window]
  exact ENat.toENNReal_lt_top.mpr (Set.encard_lt_top_iff.mpr (ω.finite_inter hWb))

/-- Total-mass power upper bound `rggSubgraphCountFinite G r μ ≤ (μ.real Set.univ) ^ q`. -/
theorem rggSubgraphCountFinite_le_measureReal_pow (G : SimpleGraph (Fin q)) (r : ℝ)
    (μ : Measure X) :
    rggSubgraphCountFinite G r μ ≤ (μ.real Set.univ) ^ q := by
  by_cases hμ : μ Set.univ < ⊤
  · rw [rggSubgraphCountFinite_eq_rggSubgraphCount G r hμ, rggSubgraphCount_apply]
    have : IsFiniteMeasure μ := ⟨hμ⟩
    let πμ : Measure (Fin q → X) := Measure.pi fun _ : Fin q ↦ μ
    let ν : Measure (Fin q → X) := πμ.restrict {x : Fin q → X | Function.Injective x}
    by_cases hint : Integrable (rggTupleSubgraphCount (X := X) G r) ν
    · have hle : ∫ x, rggTupleSubgraphCount (X := X) G r x ∂ν ≤ ∫ _ : Fin q → X, (1 : ℝ) ∂ν :=
        integral_mono hint (integrable_const 1) fun x ↦ rggTupleSubgraphCount_le_one G r x
      have h1 : ∫ _ : Fin q → X, (1 : ℝ) ∂ν = ν.real Set.univ := by simp [Measure.real]
      have h2 : ν.real Set.univ ≤ πμ.real Set.univ :=
        ENNReal.toReal_mono (measure_ne_top πμ Set.univ) (Measure.restrict_apply_le _ Set.univ)
      have h3 : πμ.real Set.univ = (μ.real Set.univ) ^ q := by
        rw [Measure.real, Measure.real, Measure.pi_univ, Finset.prod_const, Finset.card_fin,
          ENNReal.toReal_pow]
      exact hle.trans (h1.trans_le (h2.trans_eq h3))
    · change ∫ x, rggTupleSubgraphCount (X := X) G r x ∂ν ≤ (μ.real Set.univ) ^ q
      rw [integral_undef hint]
      exact pow_nonneg measureReal_nonneg q
  · rw [rggSubgraphCountFinite_apply, ite_eq_right hμ]
    exact pow_nonneg measureReal_nonneg q

end FiniteSubgraphCount

section Measurability

private lemma measurable_indicator_pi_set {q : ℕ} {X : Type*} [MeasurableSpace X]
    {s : Set (Fin q → X)} (hs : MeasurableSet s) :
    Measurable fun μ : Measure X ↦
      {μ : Measure X | μ Set.univ < ⊤}.indicator
        (fun μ ↦ (Measure.pi fun _ : Fin q ↦ μ) s) μ := by
  let E : Set (Measure X) := {μ | μ Set.univ < ⊤}
  have hE : MeasurableSet E :=
    measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const
  have hpi_eq : (MeasurableSpace.pi : MeasurableSpace (Fin q → X)) =
      MeasurableSpace.generateFrom
        (Set.univ.pi '' Set.univ.pi fun _ : Fin q ↦ {s : Set X | MeasurableSet s}) :=
    (generateFrom_pi (ι := Fin q) (α := fun _ ↦ X)).symm
  have hpi_sys : IsPiSystem
      (Set.univ.pi '' Set.univ.pi fun _ : Fin q ↦ {s : Set X | MeasurableSet s}) :=
    isPiSystem_pi (ι := Fin q) (α := fun _ ↦ X)
  induction s, hs using MeasurableSpace.induction_on_inter hpi_eq hpi_sys with
  | empty => simp
  | basic s hs =>
    rcases hs with ⟨S, hS, rfl⟩
    have heq : (fun μ : Measure X ↦
        E.indicator (fun μ ↦ (Measure.pi fun _ : Fin q ↦ μ) (Set.univ.pi S)) μ) =
        E.indicator fun μ ↦ ∏ i : Fin q, μ (S i) := by
      ext μ
      by_cases hμ : μ ∈ E
      · have : IsFiniteMeasure μ := ⟨hμ⟩
        rw [indicator_of_mem hμ, indicator_of_mem hμ, Measure.pi_pi]
      · rw [indicator_of_notMem hμ, indicator_of_notMem hμ]
    rw [heq]
    exact (Finset.measurable_prod Finset.univ fun i _ ↦
      Measure.measurable_coe (hS i (mem_univ i))).indicator hE
  | compl s hsm ih =>
    have heq : (fun μ : Measure X ↦
        E.indicator (fun μ ↦ (Measure.pi fun _ : Fin q ↦ μ) sᶜ) μ) =
        fun μ ↦ E.indicator (fun μ ↦ (μ Set.univ) ^ q) μ -
          E.indicator (fun μ ↦ (Measure.pi fun _ : Fin q ↦ μ) s) μ := by
      ext μ
      by_cases hμ : μ ∈ E
      · have : IsFiniteMeasure μ := ⟨hμ⟩
        rw [indicator_of_mem hμ, indicator_of_mem hμ, indicator_of_mem hμ,
          measure_compl hsm (measure_ne_top _ _), Measure.pi_univ, Finset.prod_const,
          Finset.card_fin]
      · simp [hμ]
    rw [heq]
    exact (((Measure.measurable_coe MeasurableSet.univ).pow_const q).indicator hE).sub ih
  | iUnion f hfd hfm ih =>
    have heq : (fun μ : Measure X ↦
        E.indicator (fun μ ↦ (Measure.pi fun _ : Fin q ↦ μ) (⋃ n, f n)) μ) =
        fun μ ↦ ∑' n, E.indicator (fun μ ↦ (Measure.pi fun _ : Fin q ↦ μ) (f n)) μ := by
      ext μ
      by_cases hμ : μ ∈ E
      · simp only [indicator_of_mem hμ, measure_iUnion hfd hfm]
      · simp [hμ]
    rw [heq]
    exact Measurable.tsum ih

private lemma measurable_indicator_pi_lintegral {q : ℕ} {X : Type*} [MeasurableSpace X]
    {h : (Fin q → X) → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun μ : Measure X ↦
      {μ : Measure X | μ Set.univ < ⊤}.indicator
        (fun μ ↦ ∫⁻ x, h x ∂(Measure.pi fun _ : Fin q ↦ μ)) μ := by
  let E : Set (Measure X) := {μ | μ Set.univ < ⊤}
  have hsimple (φ : SimpleFunc (Fin q → X) ℝ≥0∞) :
      Measurable fun μ : Measure X ↦
        E.indicator (fun μ ↦ ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin q ↦ μ)) μ := by
    classical
    have heq : (fun μ : Measure X ↦
        E.indicator (fun μ ↦ ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin q ↦ μ)) μ) =
        fun μ ↦ ∑ c ∈ φ.range, c *
          E.indicator (fun μ ↦ (Measure.pi fun _ : Fin q ↦ μ) (φ ⁻¹' {c})) μ := by
      ext μ
      by_cases hμ : μ ∈ E
      · simp only [indicator_of_mem hμ]
        have hφ (x : Fin q → X) :
            φ x = ∑ c ∈ φ.range, c * (φ ⁻¹' {c}).indicator (1 : (Fin q → X) → ℝ≥0∞) x := by
          rw [Finset.sum_eq_single (φ x)]
          · simp
          · intro c _ hc; simp [hc.symm]
          · intro hmem; exact False.elim (hmem (φ.mem_range_self _))
        simp_rw [hφ]
        have hm (c : ℝ≥0∞) : Measurable fun x : Fin q → X ↦
            c * (φ ⁻¹' {c}).indicator (1 : (Fin q → X) → ℝ≥0∞) x :=
          (measurable_one.indicator (φ.measurableSet_preimage {c})).const_mul c
        rw [lintegral_finsetSum φ.range (fun c _ ↦ hm c)]
        exact Finset.sum_congr rfl fun c _ ↦ by
          rw [lintegral_const_mul c (measurable_one.indicator (φ.measurableSet_preimage {c})),
            lintegral_indicator_one (φ.measurableSet_preimage {c})]
      · simp [hμ]
    rw [heq]
    exact Finset.measurable_sum _ fun c _ ↦
      (measurable_indicator_pi_set (φ.measurableSet_preimage {c})).const_mul c
  have hsup : (fun μ : Measure X ↦
      E.indicator (fun μ ↦ ∫⁻ x, h x ∂(Measure.pi fun _ : Fin q ↦ μ)) μ) =
      fun μ ↦ ⨆ n : ℕ,
        E.indicator (fun μ ↦ ∫⁻ x, SimpleFunc.eapprox h n x ∂(Measure.pi fun _ : Fin q ↦ μ)) μ := by
    ext μ
    by_cases hμ : μ ∈ E
    · simp only [indicator_of_mem hμ]
      have hpt (x : Fin q → X) : h x = ⨆ n : ℕ, SimpleFunc.eapprox h n x :=
        (SimpleFunc.iSup_eapprox_apply hh x).symm
      conv_lhs => arg 2; ext x; rw [hpt x]
      exact lintegral_iSup (fun n ↦ (SimpleFunc.eapprox h n).measurable)
        fun _ _ hij x ↦ SimpleFunc.monotone_eapprox h hij x
    · simp [hμ]
  rw [hsup]
  exact Measurable.iSup fun n ↦ hsimple (SimpleFunc.eapprox h n)

/-- Giry measurability of `μ ↦ rggSubgraphCountFinite G r μ` on `Measure X` whenever `X` is a
second-countable Borel metric space. -/
theorem measurable_rggSubgraphCountFinite {q : ℕ} {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (G : SimpleGraph (Fin q)) (r : ℝ) :
    Measurable (rggSubgraphCountFinite (X := X) G r) := by
  let E : Set (Measure X) := {μ | μ Set.univ < ⊤}
  let I : Set (Fin q → X) := {x | Function.Injective x}
  have hI : MeasurableSet I := by
    have heq : I = ⋂ i : Fin q, ⋂ j : Fin q,
        if i = j then Set.univ else {x : Fin q → X | 0 < dist (x i) (x j)} := by
      ext x
      simp only [I, mem_ofPred_eq, mem_iInter, Function.Injective]
      refine ⟨fun hinj i j ↦ ?_, fun h i j hij ↦ ?_⟩
      · split_ifs with hne
        · exact mem_univ x
        · exact dist_pos.mpr fun hEq ↦ hne (hinj hEq)
      · by_contra hne
        have hlt := h i j
        rw [ite_eq_right hne] at hlt
        exact (dist_pos.mp hlt) hij
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_lt measurable_const
        (by fun_prop : Measurable fun x : Fin q → X ↦ dist (x i) (x j))
  let h : (Fin q → X) → ℝ≥0∞ :=
    I.indicator fun x ↦ ENNReal.ofReal (rggTupleSubgraphCount (X := X) G r x)
  have hh : Measurable h := ((measurable_rggTupleSubgraphCount G r).ennreal_ofReal).indicator hI
  have hrw : rggSubgraphCountFinite (X := X) G r = fun μ ↦
      (E.indicator (fun μ ↦ ∫⁻ x, h x ∂(Measure.pi fun _ : Fin q ↦ μ)) μ).toReal := by
    ext μ
    by_cases hμ : μ ∈ E
    · have : IsFiniteMeasure μ := ⟨hμ⟩
      let πμ : Measure (Fin q → X) := Measure.pi fun _ : Fin q ↦ μ
      have hint : IntegrableOn (rggTupleSubgraphCount (X := X) G r) I πμ :=
        Integrable.of_bound (measurable_rggTupleSubgraphCount G r).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (rggTupleSubgraphCount_nonneg G r x)]
            exact rggTupleSubgraphCount_le_one G r x)
      rw [rggSubgraphCountFinite_eq_rggSubgraphCount G r hμ, rggSubgraphCount_apply,
        indicator_of_mem hμ, lintegral_indicator hI,
        ← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun x ↦ rggTupleSubgraphCount_nonneg G r x),
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ rggTupleSubgraphCount_nonneg G r x)]
    · rw [rggSubgraphCountFinite_apply, ite_eq_right (show ¬ μ Set.univ < ⊤ from hμ),
        indicator_of_notMem hμ, ENNReal.toReal_zero]
  rw [hrw]
  exact (measurable_indicator_pi_lintegral hh).ennreal_toReal

end Measurability

/-! ### 2. Standardized Finite-Measure Count and Poisson Window Law Transfer -/

section NormalizedFinite

variable {q : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Centered and variance-standardized finite-measure subgraph count on `Measure X`:
`(rggSubgraphCountFinite G r μ - E_P[rggSubgraphCountFinite G r]) / √(Var_P(...))`. -/
def rggSubgraphNormalizedFinite (P : Measure (Measure X)) (G : SimpleGraph (Fin q))
    (r : ℝ) (μ : Measure X) : ℝ :=
  (rggSubgraphCountFinite G r μ - ∫ ν, rggSubgraphCountFinite G r ν ∂P) /
    Real.sqrt (Var[fun ν ↦ rggSubgraphCountFinite G r ν; P])

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.rggSubgraphNormalizedFinite`. -/
theorem rggSubgraphNormalizedFinite_apply (P : Measure (Measure X)) (G : SimpleGraph (Fin q))
    (r : ℝ) (μ : Measure X) :
    rggSubgraphNormalizedFinite P G r μ =
      (rggSubgraphCountFinite G r μ - ∫ ν, rggSubgraphCountFinite G r ν ∂P) /
        Real.sqrt (Var[fun ν ↦ rggSubgraphCountFinite G r ν; P]) := by rfl

/-- Under a probability measure `P` making `rggSubgraphCountFinite G r` integrable,
`rggSubgraphNormalizedFinite P G r` has zero expectation. -/
theorem integral_rggSubgraphNormalizedFinite_eq_zero {P : Measure (Measure X)}
    [IsProbabilityMeasure P] {G : SimpleGraph (Fin q)} {r : ℝ}
    (hint : Integrable (rggSubgraphCountFinite (X := X) G r) P) :
    ∫ μ, rggSubgraphNormalizedFinite P G r μ ∂P = 0 := by
  simp_rw [rggSubgraphNormalizedFinite_apply]
  rw [integral_div, integral_sub hint (integrable_const _), integral_const, smul_eq_mul,
    probReal_univ, one_mul, sub_self, zero_div]

/-- Under a probability measure `P` making `rggSubgraphCountFinite G r` square-integrable with
strictly positive variance, `rggSubgraphNormalizedFinite P G r` has unit variance `1`. -/
theorem variance_rggSubgraphNormalizedFinite_eq_one {P : Measure (Measure X)}
    [IsProbabilityMeasure P] {G : SimpleGraph (Fin q)} {r : ℝ}
    (hmem : MemLp (rggSubgraphCountFinite (X := X) G r) 2 P)
    (hvar : 0 < Var[rggSubgraphCountFinite (X := X) G r; P]) :
    Var[rggSubgraphNormalizedFinite P G r; P] = 1 := by
  let S : Measure X → ℝ := rggSubgraphCountFinite G r
  let σ : ℝ := Real.sqrt (Var[S; P])
  have hfun : rggSubgraphNormalizedFinite P G r = fun μ ↦ σ⁻¹ * (S μ - ∫ ν, S ν ∂P) := by
    ext μ; rw [rggSubgraphNormalizedFinite_apply, div_eq_inv_mul]
  rw [hfun, variance_const_mul, variance_sub_const hmem.aestronglyMeasurable, inv_pow,
    Real.sq_sqrt hvar.le, inv_mul_cancel₀ hvar.ne']

end NormalizedFinite

section NormalizedFiniteMetric

/-- Giry measurability of `rggSubgraphNormalizedFinite P G r` on second-countable Borel metric
spaces. -/
theorem measurable_rggSubgraphNormalizedFinite {q : ℕ} {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (P : Measure (Measure X)) (G : SimpleGraph (Fin q)) (r : ℝ) :
    Measurable (rggSubgraphNormalizedFinite (X := X) P G r) :=
  ((measurable_rggSubgraphCountFinite G r).sub measurable_const).div_const _

/-- **Poisson configuration window law bridge**: under `poissonConfigMeasure t.toNNReal ν` for a
locally finite atomless reference measure `ν` on a proper Borel metric space and a measurable window
`W`, the counting measure `ω ↦ (ω.window W).toMeasure` has law `((t.toNNReal • ν).restrict
W).poissonLaw`. -/
theorem hasLaw_window_toMeasure_poissonConfigMeasure {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (t : ℝ) (ν : Measure X) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {W : Set X} (hWm : MeasurableSet W) :
    HasLaw (fun ω : PointConfig X ↦ (ω.window W).toMeasure)
      (((t.toNNReal • ν).restrict W).poissonLaw) (poissonConfigMeasure t.toNNReal ν) := by
  have hprm : IsPoissonRandomMeasure (poissonConfigMeasure t.toNNReal ν)
      (fun ω : PointConfig X ↦ (ω.window W).toMeasure) ((t.toNNReal • ν).restrict W) := by
    have hres := (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure t.toNNReal ν).restrict hWm
    simpa only [show (fun ω : PointConfig X ↦ ω.toMeasure.restrict W) =
        fun ω : PointConfig X ↦ (ω.window W).toMeasure from
      funext fun ω ↦ (ω.toMeasure_window hWm).symm] using hres
  exact hprm.hasLaw_poissonLaw

/-- **Exact transfer between `rggSubgraphNormalized` on `PointConfig X` and
`rggSubgraphNormalizedFinite` on `Λ.poissonLaw`**: for any measurable bounded window `W` and
locally finite atomless reference measure `ν`, expectations, variances, and standardized subgraph
counts agree identically along `ω ↦ (ω.window W).toMeasure`. -/
theorem rggSubgraphNormalized_window_eq_comp_finite {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (t : ℝ) (ν : Measure X) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {W : Set X} (hWm : MeasurableSet W) (hWb : IsBounded W) {q : ℕ}
    (G : SimpleGraph (Fin q)) (r : ℝ) :
    let P : Measure (PointConfig X) := poissonConfigMeasure t.toNNReal ν
    let Λ : Measure X := (t.toNNReal • ν).restrict W
    (∀ ω : PointConfig X,
      rggSubgraphNormalized P (fun ω ↦ (ω.window W).toMeasure) G r ω =
        rggSubgraphNormalizedFinite Λ.poissonLaw G r (ω.window W).toMeasure) ∧
      Var[fun ω : PointConfig X ↦ rggSubgraphCount G r (ω.window W).toMeasure; P] =
        Var[rggSubgraphCountFinite G r; Λ.poissonLaw] ∧
      ∫ ω : PointConfig X, rggSubgraphCount G r (ω.window W).toMeasure ∂P =
        ∫ μ, rggSubgraphCountFinite G r μ ∂Λ.poissonLaw := by
  intro P Λ
  let N : PointConfig X → Measure X := fun ω ↦ (ω.window W).toMeasure
  have hLaw : HasLaw N Λ.poissonLaw P := hasLaw_window_toMeasure_poissonConfigMeasure t ν hWm
  have hcongr : (fun ω : PointConfig X ↦ rggSubgraphCount G r (N ω)) =
      fun ω ↦ rggSubgraphCountFinite G r (N ω) :=
    funext fun ω ↦ (rggSubgraphCountFinite_window_toMeasure G r hWb ω).symm
  have hm : Measurable (rggSubgraphCountFinite (X := X) G r) :=
    measurable_rggSubgraphCountFinite G r
  have hint_eq : ∫ ω : PointConfig X, rggSubgraphCount G r (N ω) ∂P =
      ∫ μ, rggSubgraphCountFinite G r μ ∂Λ.poissonLaw := by
    rw [hcongr]
    exact hLaw.integral_comp hm.aestronglyMeasurable
  have hmap : Var[rggSubgraphCountFinite (X := X) G r; P.map N] =
      Var[rggSubgraphCountFinite (X := X) G r ∘ N; P] :=
    variance_map (hLaw.map_eq.symm ▸ hm.aemeasurable) hLaw.aemeasurable
  have hvar_eq : Var[fun ω : PointConfig X ↦ rggSubgraphCount G r (N ω); P] =
      Var[rggSubgraphCountFinite G r; Λ.poissonLaw] :=
    (congrArg (fun f ↦ Var[f; P]) hcongr).trans
      (hmap.symm.trans (congrArg (fun M ↦ Var[rggSubgraphCountFinite G r; M]) hLaw.map_eq))
  refine ⟨fun ω ↦ ?_, hvar_eq, hint_eq⟩
  rw [rggSubgraphNormalized_apply, rggSubgraphNormalizedFinite_apply,
    rggSubgraphCountFinite_window_toMeasure G r hWb ω, hint_eq, hvar_eq]

end NormalizedFiniteMetric

/-! ### 3. Finite-Intensity Poisson Moments, Sobolev Membership, and Finite `A₁..A₅` -/

section FiniteIntensityPoincare

/-- Polynomial moment finiteness `((k : ℝ) + 2) ^ m ∈ L¹(poissonMeasure r)` for every rate
`r : ℝ≥0` and exponent `m : ℕ`. -/
theorem integrable_add_two_pow_poissonMeasure (r : ℝ≥0) (m : ℕ) :
    Integrable (fun k : ℕ ↦ ((k : ℝ) + 2) ^ m) (poissonMeasure r) := by
  have hdom : Integrable (fun k : ℕ ↦ (2 : ℝ) ^ m * ((k : ℝ) ^ (m : ℝ) + (2 : ℝ) ^ m))
      (poissonMeasure r) :=
    ((integrable_natCast_rpow_poissonMeasure r (Nat.cast_nonneg m)).add
      (integrable_const _)).const_mul _
  refine hdom.mono' (Measurable.of_discrete.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hle1 : (k : ℝ) + 2 ≤ 2 * max (k : ℝ) 2 := by
    linarith [le_max_left (k : ℝ) 2, le_max_right (k : ℝ) 2]
  have hle2 : max (k : ℝ) 2 ^ m ≤ (k : ℝ) ^ m + (2 : ℝ) ^ m := by
    rcases le_total (k : ℝ) 2 with hk2 | h2k
    · rw [max_eq_right hk2]
      linarith [pow_nonneg hk_nn m]
    · rw [max_eq_left h2k]
      linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2) m]
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) m), Real.rpow_natCast]
  calc ((k : ℝ) + 2) ^ m
      ≤ (2 * max (k : ℝ) 2) ^ m := pow_le_pow_left₀ (by positivity) hle1 m
    _ = (2 : ℝ) ^ m * max (k : ℝ) 2 ^ m := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ m * ((k : ℝ) ^ m + (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hle2 (by positivity)

/-- For any finite intensity `[IsFiniteMeasure Λ]`, `(μ.real Set.univ + 2) ^ m` belongs to
`L¹(Λ.poissonLaw)` for every exponent `m : ℕ`. -/
theorem integrable_measureReal_univ_add_two_pow_poissonLaw {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [IsFiniteMeasure Λ] (m : ℕ) :
    Integrable (fun μ : Measure X ↦ (μ.real Set.univ + 2) ^ m) Λ.poissonLaw := by
  have hp := isPoissonRandomMeasure_poissonLaw Λ
  have hLaw := hp.hasLaw_natFloor MeasurableSet.univ (measure_lt_top Λ Set.univ)
  have hcomp := hLaw.integrable_comp
    (integrable_add_two_pow_poissonMeasure (Λ Set.univ).toNNReal m)
  refine hcomp.congr ?_
  filter_upwards [hp.ae_natCast_natFloor_eq MeasurableSet.univ (measure_lt_top Λ Set.univ)] with
    μ hμ
  dsimp only [Function.comp_apply, id_eq] at hμ ⊢
  rw [Measure.real, ← hμ, ENNReal.toReal_natCast, ENNReal.toNNReal_natCast, Nat.floor_natCast]

private lemma measure_add_dirac_univ {X : Type*} [MeasurableSpace X] (μ : Measure X) (x : X) :
    (μ + Measure.dirac x) Set.univ = μ Set.univ + 1 := by
  simp

private lemma measure_add_dirac_lt_top_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x : X) : (μ + Measure.dirac x) Set.univ < ⊤ ↔ μ Set.univ < ⊤ := by
  rw [measure_add_dirac_univ, ENNReal.add_lt_top]
  simp [ENNReal.one_lt_top]

private lemma measure_add_dirac_real_univ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hμ : μ Set.univ < ⊤) (x : X) :
    (μ + Measure.dirac x).real Set.univ = μ.real Set.univ + 1 := by
  rw [Measure.real, Measure.real, measure_add_dirac_univ,
    ENNReal.toReal_add hμ.ne ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma abs_sub_le_of_nonneg_le {a b M : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b)
    (hbM : b ≤ M) : |a - b| ≤ M :=
  abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma abs_addOneDiff_rggSubgraphCountFinite_le {q : ℕ} {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (G : SimpleGraph (Fin q)) (r : ℝ) (x : X) (μ : Measure X) :
    |addOneDiff (rggSubgraphCountFinite G r) x μ| ≤ (μ.real Set.univ + 2) ^ q := by
  by_cases hμ : μ Set.univ < ⊤
  · have ha0 : 0 ≤ rggSubgraphCountFinite G r (μ + Measure.dirac x) :=
      rggSubgraphCountFinite_nonneg G r _
    have hb0 : 0 ≤ rggSubgraphCountFinite G r μ := rggSubgraphCountFinite_nonneg G r _
    have hM1 : μ.real Set.univ ≤ μ.real Set.univ + 2 := by linarith
    have hM2 : (μ + Measure.dirac x).real Set.univ ≤ μ.real Set.univ + 2 := by
      rw [measure_add_dirac_real_univ hμ x]; linarith
    have haM : rggSubgraphCountFinite G r (μ + Measure.dirac x) ≤ (μ.real Set.univ + 2) ^ q :=
      (rggSubgraphCountFinite_le_measureReal_pow G r _).trans
        (pow_le_pow_left₀ measureReal_nonneg hM2 q)
    have hbM : rggSubgraphCountFinite G r μ ≤ (μ.real Set.univ + 2) ^ q :=
      (rggSubgraphCountFinite_le_measureReal_pow G r _).trans
        (pow_le_pow_left₀ measureReal_nonneg hM1 q)
    rw [addOneDiff_apply]
    exact abs_sub_le_of_nonneg_le ha0 haM hb0 hbM
  · have hμx : ¬ (μ + Measure.dirac x) Set.univ < ⊤ := by
      rwa [measure_add_dirac_lt_top_iff]
    rw [addOneDiff_apply, rggSubgraphCountFinite_apply, rggSubgraphCountFinite_apply,
      ite_eq_right hμx, ite_eq_right hμ, sub_zero, abs_zero]
    exact pow_nonneg (by linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]) q

private lemma abs_addTwoDiff_rggSubgraphCountFinite_le {q : ℕ} {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (G : SimpleGraph (Fin q)) (r : ℝ) (x y : X) (μ : Measure X) :
    |addTwoDiff (rggSubgraphCountFinite G r) x y μ| ≤ 2 * (μ.real Set.univ + 2) ^ q := by
  by_cases hμ : μ Set.univ < ⊤
  · have hμx : (μ + Measure.dirac x) Set.univ < ⊤ := (measure_add_dirac_lt_top_iff μ x).mpr hμ
    have hM0 : μ.real Set.univ ≤ μ.real Set.univ + 2 := by linarith
    have hMx : (μ + Measure.dirac x).real Set.univ ≤ μ.real Set.univ + 2 := by
      rw [measure_add_dirac_real_univ hμ x]; linarith
    have hMy : (μ + Measure.dirac y).real Set.univ ≤ μ.real Set.univ + 2 := by
      rw [measure_add_dirac_real_univ hμ y]; linarith
    have hMxy : (μ + Measure.dirac x + Measure.dirac y).real Set.univ ≤ μ.real Set.univ + 2 := by
      rw [measure_add_dirac_real_univ hμx y, measure_add_dirac_real_univ hμ x]; linarith
    have hb0 : 0 ≤ rggSubgraphCountFinite G r μ := rggSubgraphCountFinite_nonneg G r _
    have hbx : 0 ≤ rggSubgraphCountFinite G r (μ + Measure.dirac x) :=
      rggSubgraphCountFinite_nonneg G r _
    have hby : 0 ≤ rggSubgraphCountFinite G r (μ + Measure.dirac y) :=
      rggSubgraphCountFinite_nonneg G r _
    have hbxy : 0 ≤ rggSubgraphCountFinite G r (μ + Measure.dirac x + Measure.dirac y) :=
      rggSubgraphCountFinite_nonneg G r _
    have hM_0 : rggSubgraphCountFinite G r μ ≤ (μ.real Set.univ + 2) ^ q :=
      (rggSubgraphCountFinite_le_measureReal_pow G r _).trans
        (pow_le_pow_left₀ measureReal_nonneg hM0 q)
    have hM_x : rggSubgraphCountFinite G r (μ + Measure.dirac x) ≤ (μ.real Set.univ + 2) ^ q :=
      (rggSubgraphCountFinite_le_measureReal_pow G r _).trans
        (pow_le_pow_left₀ measureReal_nonneg hMx q)
    have hM_y : rggSubgraphCountFinite G r (μ + Measure.dirac y) ≤ (μ.real Set.univ + 2) ^ q :=
      (rggSubgraphCountFinite_le_measureReal_pow G r _).trans
        (pow_le_pow_left₀ measureReal_nonneg hMy q)
    have hM_xy : rggSubgraphCountFinite G r (μ + Measure.dirac x + Measure.dirac y) ≤
        (μ.real Set.univ + 2) ^ q :=
      (rggSubgraphCountFinite_le_measureReal_pow G r _).trans
        (pow_le_pow_left₀ measureReal_nonneg hMxy q)
    rw [addTwoDiff_eq,
      show rggSubgraphCountFinite G r (μ + Measure.dirac x + Measure.dirac y) -
          rggSubgraphCountFinite G r (μ + Measure.dirac x) -
          rggSubgraphCountFinite G r (μ + Measure.dirac y) +
          rggSubgraphCountFinite G r μ =
        (rggSubgraphCountFinite G r (μ + Measure.dirac x + Measure.dirac y) -
          rggSubgraphCountFinite G r (μ + Measure.dirac x)) -
        (rggSubgraphCountFinite G r (μ + Measure.dirac y) -
          rggSubgraphCountFinite G r μ) by ring]
    calc |(rggSubgraphCountFinite G r (μ + Measure.dirac x + Measure.dirac y) -
            rggSubgraphCountFinite G r (μ + Measure.dirac x)) -
          (rggSubgraphCountFinite G r (μ + Measure.dirac y) -
            rggSubgraphCountFinite G r μ)|
        ≤ |rggSubgraphCountFinite G r (μ + Measure.dirac x + Measure.dirac y) -
            rggSubgraphCountFinite G r (μ + Measure.dirac x)| +
          |rggSubgraphCountFinite G r (μ + Measure.dirac y) -
            rggSubgraphCountFinite G r μ| := abs_sub _ _
      _ ≤ (μ.real Set.univ + 2) ^ q + (μ.real Set.univ + 2) ^ q :=
          add_le_add (abs_sub_le_of_nonneg_le hbxy hM_xy hbx hM_x)
            (abs_sub_le_of_nonneg_le hby hM_y hb0 hM_0)
      _ = 2 * (μ.real Set.univ + 2) ^ q := by ring
  · have hμx : ¬ (μ + Measure.dirac x) Set.univ < ⊤ := by rwa [measure_add_dirac_lt_top_iff]
    have hμy : ¬ (μ + Measure.dirac y) Set.univ < ⊤ := by rwa [measure_add_dirac_lt_top_iff]
    have hμxy : ¬ (μ + Measure.dirac x + Measure.dirac y) Set.univ < ⊤ := by
      rwa [measure_add_dirac_lt_top_iff, measure_add_dirac_lt_top_iff]
    rw [addTwoDiff_eq, rggSubgraphCountFinite_apply, rggSubgraphCountFinite_apply,
      rggSubgraphCountFinite_apply, rggSubgraphCountFinite_apply,
      ite_eq_right hμxy, ite_eq_right hμx, ite_eq_right hμy, ite_eq_right hμ]
    simp only [sub_self, add_zero, abs_zero]
    exact mul_nonneg (by positivity)
      (pow_nonneg (by linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]) q)

/-- **Finite-intensity Poisson Sobolev membership of `rggSubgraphCountFinite`**: on any
second-countable Borel metric space with finite intensity measure `[IsFiniteMeasure Λ]`,
`rggSubgraphCountFinite G r` belongs to `InPoissonSobolev Λ`. -/
theorem inPoissonSobolev_rggSubgraphCountFinite {q : ℕ} {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (Λ : Measure X)
    [IsFiniteMeasure Λ] (G : SimpleGraph (Fin q)) (r : ℝ) :
    InPoissonSobolev Λ (rggSubgraphCountFinite G r) := by
  let F := rggSubgraphCountFinite (X := X) G r
  have hFm : Measurable F := measurable_rggSubgraphCountFinite G r
  let B : Measure X → ℝ := fun μ ↦ (μ.real Set.univ + 2) ^ q
  have hB2 : Integrable (fun μ ↦ B μ ^ 2) Λ.poissonLaw := by
    have hpow := integrable_measureReal_univ_add_two_pow_poissonLaw Λ (2 * q)
    simpa only [B, ← pow_mul, mul_comm q 2] using hpow
  have hF_sq : Integrable (fun μ ↦ F μ ^ 2) Λ.poissonLaw := by
    refine hB2.mono' (hFm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun μ ↦ ?_)
    have hle : F μ ≤ B μ := (rggSubgraphCountFinite_le_measureReal_pow G r μ).trans
      (pow_le_pow_left₀ measureReal_nonneg (by linarith) q)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (rggSubgraphCountFinite_nonneg G r μ) hle 2
  have hprod_B2 : Integrable (fun p : X × Measure X ↦ B p.2 ^ 2) (Λ.prod Λ.poissonLaw) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hB2
  have hDF_sq : Integrable (fun p : X × Measure X ↦ addOneDiff F p.1 p.2 ^ 2)
      (Λ.prod Λ.poissonLaw) := by
    refine hprod_B2.mono' ((Measurable.addOneDiff hFm).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_addOneDiff_rggSubgraphCountFinite_le G r p.1 p.2) 2
  exact inPoissonSobolev_iff.mpr
    ⟨hFm, (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).mpr hF_sq,
      (memLp_two_iff_integrable_sq (Measurable.addOneDiff hFm).aestronglyMeasurable).mpr hDF_sq⟩

/-- **Finite-intensity Poisson Sobolev membership of `rggSubgraphNormalizedFinite`**: on any
second-countable Borel metric space with finite intensity measure `[IsFiniteMeasure Λ]` and any
reference measure `P : Measure (Measure X)`, `rggSubgraphNormalizedFinite P G r` belongs to
`InPoissonSobolev Λ`. -/
theorem inPoissonSobolev_rggSubgraphNormalizedFinite {q : ℕ} {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (Λ : Measure X)
    [IsFiniteMeasure Λ] (P : Measure (Measure X)) (G : SimpleGraph (Fin q)) (r : ℝ) :
    InPoissonSobolev Λ (rggSubgraphNormalizedFinite P G r) := by
  have heq : rggSubgraphNormalizedFinite (X := X) P G r =
      fun μ ↦ (Real.sqrt (Var[rggSubgraphCountFinite G r; P]))⁻¹ *
        (rggSubgraphCountFinite G r μ - ∫ ν, rggSubgraphCountFinite G r ν ∂P) := by
    ext μ; rw [rggSubgraphNormalizedFinite_apply, div_eq_inv_mul]
  rw [heq]
  exact ((inPoissonSobolev_rggSubgraphCountFinite Λ G r).sub
    (InPoissonSobolev.const _)).const_mul _

/-- **Finiteness of all five second-order Poisson Poincaré integrals `A₁ENN..A₅ENN`** for
`rggSubgraphCountFinite G r` under any finite intensity `[IsFiniteMeasure Λ]`. -/
theorem poissonSecondOrderENN_rggSubgraphCountFinite_ne_top {q : ℕ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (Λ : Measure X) [IsFiniteMeasure Λ] (G : SimpleGraph (Fin q))
    (r : ℝ) :
    poissonSecondOrderA1ENN Λ (rggSubgraphCountFinite G r) ≠ ⊤ ∧
      poissonSecondOrderA2ENN Λ (rggSubgraphCountFinite G r) ≠ ⊤ ∧
      poissonSecondOrderA3ENN Λ (rggSubgraphCountFinite G r) ≠ ⊤ ∧
      poissonSecondOrderA4ENN Λ (rggSubgraphCountFinite G r) ≠ ⊤ ∧
      poissonSecondOrderA5ENN Λ (rggSubgraphCountFinite G r) ≠ ⊤ := by
  let F := rggSubgraphCountFinite (X := X) G r
  let B : Measure X → ℝ := fun μ ↦ (μ.real Set.univ + 2) ^ q
  have hB4 : Integrable (fun μ ↦ B μ ^ 4) Λ.poissonLaw := by
    have hpow := integrable_measureReal_univ_add_two_pow_poissonLaw Λ (4 * q)
    simpa only [B, ← pow_mul, mul_comm q 4] using hpow
  let C₄ : ℝ≥0∞ := ∫⁻ μ, ENNReal.ofReal (B μ ^ 4) ∂Λ.poissonLaw
  have hC₄_eq : C₄ = ENNReal.ofReal (∫ μ, B μ ^ 4 ∂Λ.poissonLaw) :=
    (ofReal_integral_eq_lintegral_ofReal hB4
      (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
  have hC₄_ne : C₄ ≠ ⊤ := by rw [hC₄_eq]; exact ENNReal.ofReal_ne_top
  have hD1_le (x : X) (μ : Measure X) : addOneDiff F x μ ^ 4 ≤ B μ ^ 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_addOneDiff_rggSubgraphCountFinite_le G r x μ) 4
  have hD2_le (x y : X) (μ : Measure X) : addTwoDiff F x y μ ^ 4 ≤ 16 * B μ ^ 4 := by
    have hpow : |addTwoDiff F x y μ| ^ 4 ≤ 16 * B μ ^ 4 :=
      (pow_le_pow_left₀ (abs_nonneg _)
        (abs_addTwoDiff_rggSubgraphCountFinite_le G r x y μ) 4).trans_eq (by ring)
    refine (le_abs_self _).trans ?_
    rwa [abs_pow]
  have hD1_prod_le (x₁ x₂ : X) (μ : Measure X) :
      addOneDiff F x₁ μ ^ 2 * addOneDiff F x₂ μ ^ 2 ≤ B μ ^ 4 := by
    have h1 : addOneDiff F x₁ μ ^ 2 ≤ B μ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_addOneDiff_rggSubgraphCountFinite_le G r x₁ μ) 2
    have h2 : addOneDiff F x₂ μ ^ 2 ≤ B μ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_addOneDiff_rggSubgraphCountFinite_le G r x₂ μ) 2
    calc addOneDiff F x₁ μ ^ 2 * addOneDiff F x₂ μ ^ 2
        ≤ B μ ^ 2 * B μ ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = B μ ^ 4 := by ring
  have hD2_prod_le (x₁ x₂ y : X) (μ : Measure X) :
      addTwoDiff F x₁ y μ ^ 2 * addTwoDiff F x₂ y μ ^ 2 ≤ 16 * B μ ^ 4 := by
    have h1 : addTwoDiff F x₁ y μ ^ 2 ≤ (2 * B μ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_addTwoDiff_rggSubgraphCountFinite_le G r x₁ y μ) 2
    have h2 : addTwoDiff F x₂ y μ ^ 2 ≤ (2 * B μ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_addTwoDiff_rggSubgraphCountFinite_le G r x₂ y μ) 2
    calc addTwoDiff F x₁ y μ ^ 2 * addTwoDiff F x₂ y μ ^ 2
        ≤ (2 * B μ) ^ 2 * (2 * B μ) ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = 16 * B μ ^ 4 := by ring
  have hI1 (x₁ x₂ : X) :
      ∫⁻ μ, ENNReal.ofReal (addOneDiff F x₁ μ ^ 2 * addOneDiff F x₂ μ ^ 2) ∂Λ.poissonLaw ≤ C₄ :=
    lintegral_mono fun μ ↦ ENNReal.ofReal_le_ofReal (hD1_prod_le x₁ x₂ μ)
  have hI2 (x₁ x₂ y : X) :
      ∫⁻ μ, ENNReal.ofReal (addTwoDiff F x₁ y μ ^ 2 * addTwoDiff F x₂ y μ ^ 2) ∂Λ.poissonLaw ≤
        16 * C₄ := by
    calc ∫⁻ μ, ENNReal.ofReal (addTwoDiff F x₁ y μ ^ 2 * addTwoDiff F x₂ y μ ^ 2) ∂Λ.poissonLaw
        ≤ ∫⁻ μ, ENNReal.ofReal (16 * B μ ^ 4) ∂Λ.poissonLaw :=
            lintegral_mono fun μ ↦ ENNReal.ofReal_le_ofReal (hD2_prod_le x₁ x₂ y μ)
      _ = 16 * C₄ := by
            simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
              show ENNReal.ofReal 16 = (16 : ℝ≥0∞) by norm_num]
            exact lintegral_const_mul' 16 _ (by simp)
  have hI3 (x : X) : ∫⁻ μ, ENNReal.ofReal (addOneDiff F x μ ^ 4) ∂Λ.poissonLaw ≤ C₄ :=
    lintegral_mono fun μ ↦ ENNReal.ofReal_le_ofReal (hD1_le x μ)
  have hI5 (x y : X) :
      ∫⁻ μ, ENNReal.ofReal (addTwoDiff F x y μ ^ 4) ∂Λ.poissonLaw ≤ 16 * C₄ := by
    calc ∫⁻ μ, ENNReal.ofReal (addTwoDiff F x y μ ^ 4) ∂Λ.poissonLaw
        ≤ ∫⁻ μ, ENNReal.ofReal (16 * B μ ^ 4) ∂Λ.poissonLaw :=
            lintegral_mono fun μ ↦ ENNReal.ofReal_le_ofReal (hD2_le x y μ)
      _ = 16 * C₄ := by
            simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
              show ENNReal.ofReal 16 = (16 : ℝ≥0∞) by norm_num]
            exact lintegral_const_mul' 16 _ (by simp)
  have h16C₄_ne : (16 : ℝ≥0∞) * C₄ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hC₄_ne
  have hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤ := by
    rw [poissonSecondOrderA1ENN_apply]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun p ↦ mul_le_mul'
      (ENNReal.rpow_le_rpow (hI1 p.1 p.2.1) (by positivity))
      (ENNReal.rpow_le_rpow (hI2 p.1 p.2.1 p.2.2) (by positivity)))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₄_ne)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) h16C₄_ne))
      (measure_ne_top (Λ.prod (Λ.prod Λ)) Set.univ)
  have hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤ := by
    rw [poissonSecondOrderA2ENN_apply]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun p ↦ hI2 p.1 p.2.1 p.2.2)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top h16C₄_ne (measure_ne_top (Λ.prod (Λ.prod Λ)) Set.univ)
  have hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤ := by
    rw [poissonSecondOrderA3ENN_apply]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hI3)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hC₄_ne (measure_ne_top Λ Set.univ)
  have hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤ := by
    rw [poissonSecondOrderA4ENN_apply]
    refine ne_top_of_le_ne_top ?_ (mul_le_mul' (le_refl (6 : ℝ≥0∞)) (lintegral_mono fun p ↦
      mul_le_mul' (ENNReal.rpow_le_rpow (hI3 p.1) (by positivity))
        (ENNReal.rpow_le_rpow (hI5 p.1 p.2) (by positivity))))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₄_ne)
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) h16C₄_ne))
        (measure_ne_top (Λ.prod Λ) Set.univ))
  have hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤ := by
    rw [poissonSecondOrderA5ENN_apply]
    refine ne_top_of_le_ne_top ?_
      (mul_le_mul' (le_refl (3 : ℝ≥0∞)) (lintegral_mono fun p ↦ hI5 p.1 p.2))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top h16C₄_ne (measure_ne_top (Λ.prod Λ) Set.univ))
  exact ⟨hA1, hA2, hA3, hA4, hA5⟩

private lemma poissonSecondOrderA1ENN_const_mul_ne_top {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤)
    (c : ℝ) : poissonSecondOrderA1ENN Λ (fun μ ↦ c * F μ) ≠ ⊤ := by
  let k : ℝ≥0∞ := ENNReal.ofReal (c ^ 4)
  have hk_ne : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc4_nn : 0 ≤ c ^ 4 := by positivity
  have hmul : poissonSecondOrderA1ENN Λ (fun μ ↦ c * F μ) = k * poissonSecondOrderA1ENN Λ F := by
    rw [poissonSecondOrderA1ENN_apply, poissonSecondOrderA1ENN_apply,
      ← lintegral_const_mul' k _ hk_ne]
    refine lintegral_congr fun q ↦ ?_
    have h1 : (fun μ ↦ ENNReal.ofReal
        (addOneDiff (fun ν ↦ c * F ν) q.1 μ ^ 2 *
          addOneDiff (fun ν ↦ c * F ν) q.2.1 μ ^ 2)) =
        fun μ ↦ k * ENNReal.ofReal (addOneDiff F q.1 μ ^ 2 * addOneDiff F q.2.1 μ ^ 2) := by
      ext μ
      rw [addOneDiff_const_mul, addOneDiff_const_mul,
        show (c * addOneDiff F q.1 μ) ^ 2 * (c * addOneDiff F q.2.1 μ) ^ 2 =
          c ^ 4 * (addOneDiff F q.1 μ ^ 2 * addOneDiff F q.2.1 μ ^ 2) by ring,
        ENNReal.ofReal_mul hc4_nn]
    have h2 : (fun μ ↦ ENNReal.ofReal
        (addTwoDiff (fun ν ↦ c * F ν) q.1 q.2.2 μ ^ 2 *
          addTwoDiff (fun ν ↦ c * F ν) q.2.1 q.2.2 μ ^ 2)) =
        fun μ ↦ k * ENNReal.ofReal
          (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2) := by
      ext μ
      rw [addTwoDiff_const_mul, addTwoDiff_const_mul,
        show (c * addTwoDiff F q.1 q.2.2 μ) ^ 2 * (c * addTwoDiff F q.2.1 q.2.2 μ) ^ 2 =
          c ^ 4 * (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2) by ring,
        ENNReal.ofReal_mul hc4_nn]
    rw [h1, h2, lintegral_const_mul' k _ hk_ne, lintegral_const_mul' k _ hk_ne,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      mul_mul_mul_comm,
      ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by positivity) (by positivity),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  rw [hmul]
  exact ENNReal.mul_ne_top hk_ne hA1

private lemma poissonSecondOrderA2ENN_const_mul_ne_top {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤)
    (c : ℝ) : poissonSecondOrderA2ENN Λ (fun μ ↦ c * F μ) ≠ ⊤ := by
  let k : ℝ≥0∞ := ENNReal.ofReal (c ^ 4)
  have hk_ne : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : poissonSecondOrderA2ENN Λ (fun μ ↦ c * F μ) = k * poissonSecondOrderA2ENN Λ F := by
    rw [poissonSecondOrderA2ENN_apply, poissonSecondOrderA2ENN_apply,
      ← lintegral_const_mul' k _ hk_ne]
    refine lintegral_congr fun q ↦ ?_
    rw [← lintegral_const_mul' k _ hk_ne]
    refine lintegral_congr fun μ ↦ ?_
    rw [addTwoDiff_const_mul, addTwoDiff_const_mul,
      show (c * addTwoDiff F q.1 q.2.2 μ) ^ 2 * (c * addTwoDiff F q.2.1 q.2.2 μ) ^ 2 =
        c ^ 4 * (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2) by ring,
      ENNReal.ofReal_mul (by positivity)]
  rw [hmul]
  exact ENNReal.mul_ne_top hk_ne hA2

private lemma poissonSecondOrderA3ENN_const_mul_ne_top {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤)
    (c : ℝ) : poissonSecondOrderA3ENN Λ (fun μ ↦ c * F μ) ≠ ⊤ := by
  let k : ℝ≥0∞ := ENNReal.ofReal (c ^ 4)
  have hk_ne : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : poissonSecondOrderA3ENN Λ (fun μ ↦ c * F μ) = k * poissonSecondOrderA3ENN Λ F := by
    rw [poissonSecondOrderA3ENN_apply, poissonSecondOrderA3ENN_apply,
      ← lintegral_const_mul' k _ hk_ne]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_const_mul' k _ hk_ne]
    refine lintegral_congr fun μ ↦ ?_
    rw [addOneDiff_const_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]
  rw [hmul]
  exact ENNReal.mul_ne_top hk_ne hA3

private lemma poissonSecondOrderA4ENN_const_mul_ne_top {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤)
    (c : ℝ) : poissonSecondOrderA4ENN Λ (fun μ ↦ c * F μ) ≠ ⊤ := by
  let k : ℝ≥0∞ := ENNReal.ofReal (c ^ 4)
  have hk_ne : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc4_nn : 0 ≤ c ^ 4 := by positivity
  have hmul : poissonSecondOrderA4ENN Λ (fun μ ↦ c * F μ) = k * poissonSecondOrderA4ENN Λ F := by
    rw [poissonSecondOrderA4ENN_apply, poissonSecondOrderA4ENN_apply]
    have hinter : ∫⁻ p : X × X,
        (∫⁻ μ, ENNReal.ofReal (addOneDiff (fun ν ↦ c * F ν) p.1 μ ^ 4) ∂Λ.poissonLaw) ^
          (1 / 2 : ℝ) *
        (∫⁻ μ, ENNReal.ofReal (addTwoDiff (fun ν ↦ c * F ν) p.1 p.2 μ ^ 4) ∂Λ.poissonLaw) ^
          (1 / 2 : ℝ) ∂(Λ.prod Λ) =
        k * ∫⁻ p : X × X,
          (∫⁻ μ, ENNReal.ofReal (addOneDiff F p.1 μ ^ 4) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
          (∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 p.2 μ ^ 4) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ)
          ∂(Λ.prod Λ) := by
      rw [← lintegral_const_mul' k _ hk_ne]
      refine lintegral_congr fun p ↦ ?_
      have h1 : (fun μ ↦ ENNReal.ofReal (addOneDiff (fun ν ↦ c * F ν) p.1 μ ^ 4)) =
          fun μ ↦ k * ENNReal.ofReal (addOneDiff F p.1 μ ^ 4) := by
        ext μ; rw [addOneDiff_const_mul, mul_pow, ENNReal.ofReal_mul hc4_nn]
      have h2 : (fun μ ↦ ENNReal.ofReal (addTwoDiff (fun ν ↦ c * F ν) p.1 p.2 μ ^ 4)) =
          fun μ ↦ k * ENNReal.ofReal (addTwoDiff F p.1 p.2 μ ^ 4) := by
        ext μ; rw [addTwoDiff_const_mul, mul_pow, ENNReal.ofReal_mul hc4_nn]
      rw [h1, h2, lintegral_const_mul' k _ hk_ne, lintegral_const_mul' k _ hk_ne,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        mul_mul_mul_comm,
        ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by positivity) (by positivity),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [hinter, mul_left_comm]
  rw [hmul]
  exact ENNReal.mul_ne_top hk_ne hA4

private lemma poissonSecondOrderA5ENN_const_mul_ne_top {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ} (hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤)
    (c : ℝ) : poissonSecondOrderA5ENN Λ (fun μ ↦ c * F μ) ≠ ⊤ := by
  let k : ℝ≥0∞ := ENNReal.ofReal (c ^ 4)
  have hk_ne : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : poissonSecondOrderA5ENN Λ (fun μ ↦ c * F μ) = k * poissonSecondOrderA5ENN Λ F := by
    rw [poissonSecondOrderA5ENN_apply, poissonSecondOrderA5ENN_apply]
    have hinter : ∫⁻ p : X × X,
        ∫⁻ μ, ENNReal.ofReal (addTwoDiff (fun ν ↦ c * F ν) p.1 p.2 μ ^ 4) ∂Λ.poissonLaw
          ∂(Λ.prod Λ) =
        k * ∫⁻ p : X × X,
          ∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 p.2 μ ^ 4) ∂Λ.poissonLaw ∂(Λ.prod Λ) := by
      rw [← lintegral_const_mul' k _ hk_ne]
      refine lintegral_congr fun p ↦ ?_
      rw [← lintegral_const_mul' k _ hk_ne]
      refine lintegral_congr fun μ ↦ ?_
      rw [addTwoDiff_const_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]
    rw [hinter, mul_left_comm]
  rw [hmul]
  exact ENNReal.mul_ne_top hk_ne hA5

/-- **Finiteness of all five second-order Poisson Poincaré integrals `A₁ENN..A₅ENN`** for
`rggSubgraphNormalizedFinite P G r` under any finite intensity `[IsFiniteMeasure Λ]` and any
measure `P : Measure (Measure X)`. -/
theorem poissonSecondOrderENN_rggSubgraphNormalizedFinite_ne_top {q : ℕ} {X : Type*}
    [MetricSpace X] [MeasurableSpace X] (Λ : Measure X) [IsFiniteMeasure Λ]
    (P : Measure (Measure X)) (G : SimpleGraph (Fin q)) (r : ℝ) :
    poissonSecondOrderA1ENN Λ (rggSubgraphNormalizedFinite P G r) ≠ ⊤ ∧
      poissonSecondOrderA2ENN Λ (rggSubgraphNormalizedFinite P G r) ≠ ⊤ ∧
      poissonSecondOrderA3ENN Λ (rggSubgraphNormalizedFinite P G r) ≠ ⊤ ∧
      poissonSecondOrderA4ENN Λ (rggSubgraphNormalizedFinite P G r) ≠ ⊤ ∧
      poissonSecondOrderA5ENN Λ (rggSubgraphNormalizedFinite P G r) ≠ ⊤ := by
  let c : ℝ := ∫ ν, rggSubgraphCountFinite (X := X) G r ν ∂P
  let a : ℝ := (Real.sqrt (Var[rggSubgraphCountFinite (X := X) G r; P]))⁻¹
  have heq : rggSubgraphNormalizedFinite (X := X) P G r =
      fun μ ↦ a * (rggSubgraphCountFinite G r μ - c) := by
    ext μ; rw [rggSubgraphNormalizedFinite_apply, div_eq_inv_mul]
  rw [heq]
  obtain ⟨h1, h2, h3, h4, h5⟩ := poissonSecondOrderENN_rggSubgraphCountFinite_ne_top Λ G r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact poissonSecondOrderA1ENN_const_mul_ne_top Λ
      (by rwa [poissonSecondOrderA1ENN_sub_const]) a
  · exact poissonSecondOrderA2ENN_const_mul_ne_top Λ
      (by rwa [poissonSecondOrderA2ENN_sub_const]) a
  · exact poissonSecondOrderA3ENN_const_mul_ne_top Λ
      (by rwa [poissonSecondOrderA3ENN_sub_const]) a
  · exact poissonSecondOrderA4ENN_const_mul_ne_top Λ
      (by rwa [poissonSecondOrderA4ENN_sub_const]) a
  · exact poissonSecondOrderA5ENN_const_mul_ne_top Λ
      (by rwa [poissonSecondOrderA5ENN_sub_const]) a

end FiniteIntensityPoincare

/-! ### 4. Unit-Interval `K_2` Witness on `EuclideanSpace ℝ (Fin 1)` -/

section UnitWitness

/-- **Concrete unit-interval `K_2` witness under standard Lean axioms**: on
`X = EuclideanSpace ℝ (Fin 1)` with bounded window `W = Metric.closedBall 0 (1 / 2)`, pattern
`G = ⊤ : SimpleGraph (Fin 2)`, threshold `r = 1`, `P = poissonConfigMeasure 1 volume`, and
`Λ = volume.restrict W`, the window count has strictly positive variance, `InPoissonSobolev Λ` and
all five `A₁ENN..A₅ENN ≠ ⊤` hold for both `rggSubgraphCountFinite G 1` and
`rggSubgraphNormalizedFinite Λ.poissonLaw G 1`, and the normalized statistic has mean `0`,
variance `1`, and exact law transfer along `ω ↦ (ω.window W).toMeasure`. -/
private theorem exists_rggSubgraphCountFinite_unit_witness :
    let X := EuclideanSpace ℝ (Fin 1)
    let W : Set X := Metric.closedBall 0 (1 / 2)
    let G : SimpleGraph (Fin 2) := ⊤
    let P : Measure (PointConfig X) := poissonConfigMeasure (1 : ℝ).toNNReal volume
    let Λ : Measure X := ((1 : ℝ).toNNReal • (volume : Measure X)).restrict W
    HasLaw (fun ω : PointConfig X ↦ (ω.window W).toMeasure) Λ.poissonLaw P ∧
      InPoissonSobolev Λ (rggSubgraphCountFinite G 1) ∧
      InPoissonSobolev Λ (rggSubgraphNormalizedFinite Λ.poissonLaw G 1) ∧
      (poissonSecondOrderA1ENN Λ (rggSubgraphCountFinite G 1) ≠ ⊤ ∧
        poissonSecondOrderA2ENN Λ (rggSubgraphCountFinite G 1) ≠ ⊤ ∧
        poissonSecondOrderA3ENN Λ (rggSubgraphCountFinite G 1) ≠ ⊤ ∧
        poissonSecondOrderA4ENN Λ (rggSubgraphCountFinite G 1) ≠ ⊤ ∧
        poissonSecondOrderA5ENN Λ (rggSubgraphCountFinite G 1) ≠ ⊤) ∧
      (poissonSecondOrderA1ENN Λ (rggSubgraphNormalizedFinite Λ.poissonLaw G 1) ≠ ⊤ ∧
        poissonSecondOrderA2ENN Λ (rggSubgraphNormalizedFinite Λ.poissonLaw G 1) ≠ ⊤ ∧
        poissonSecondOrderA3ENN Λ (rggSubgraphNormalizedFinite Λ.poissonLaw G 1) ≠ ⊤ ∧
        poissonSecondOrderA4ENN Λ (rggSubgraphNormalizedFinite Λ.poissonLaw G 1) ≠ ⊤ ∧
        poissonSecondOrderA5ENN Λ (rggSubgraphNormalizedFinite Λ.poissonLaw G 1) ≠ ⊤) ∧
      0 < Var[rggSubgraphCountFinite G 1; Λ.poissonLaw] ∧
      ∫ μ, rggSubgraphNormalizedFinite Λ.poissonLaw G 1 μ ∂Λ.poissonLaw = 0 ∧
      Var[rggSubgraphNormalizedFinite Λ.poissonLaw G 1; Λ.poissonLaw] = 1 ∧
      ∀ ω : PointConfig X,
        rggSubgraphNormalized P (fun ω ↦ (ω.window W).toMeasure) G 1 ω =
          rggSubgraphNormalizedFinite Λ.poissonLaw G 1 (ω.window W).toMeasure := by
  intro X W G P Λ
  have hWm : MeasurableSet W := measurableSet_closedBall
  have hWb : IsBounded W := Metric.isBounded_closedBall
  have hΛ_eq : Λ = (volume : Measure X).restrict W := by
    simp [Λ, Real.toNNReal_one, one_smul]
  have hΛ_lt : Λ Set.univ < ⊤ := by
    rw [hΛ_eq, Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top
  have hΛ_fin : IsFiniteMeasure Λ := ⟨hΛ_lt⟩
  have hΛ_pos : 0 < Λ Set.univ := by
    rw [hΛ_eq, Measure.restrict_apply_univ]
    exact (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr (by positivity : (0 : ℝ) < 1 / 2))).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have : NullSingletonClass (volume : Measure X) := inferInstance
  have : NullSingletonClass Λ := by rw [hΛ_eq]; infer_instance
  have hLaw := hasLaw_window_toMeasure_poissonConfigMeasure 1 (volume : Measure X) hWm
  have hSobF := inPoissonSobolev_rggSubgraphCountFinite Λ G 1
  have hSobN := inPoissonSobolev_rggSubgraphNormalizedFinite Λ Λ.poissonLaw G 1
  have hFinF := poissonSecondOrderENN_rggSubgraphCountFinite_ne_top Λ G 1
  have hFinN := poissonSecondOrderENN_rggSubgraphNormalizedFinite_ne_top Λ Λ.poissonLaw G 1
  have hvar_pos : 0 < Var[rggSubgraphCountFinite G 1; Λ.poissonLaw] := by
    by_contra hle
    have hvar0 : Var[rggSubgraphCountFinite G 1; Λ.poissonLaw] = 0 :=
      le_antisymm (not_lt.mp hle) (variance_nonneg _ _)
    have hae_c : ∀ᵐ μ ∂Λ.poissonLaw,
        rggSubgraphCountFinite G 1 μ = Λ.poissonLaw[rggSubgraphCountFinite G 1] :=
      ae_eq_integral_of_variance_eq_zero hSobF.memLp hvar0
    let c : ℝ := Λ.poissonLaw[rggSubgraphCountFinite G 1]
    have hp := isPoissonRandomMeasure_poissonLaw Λ
    have hS0_pos : 0 < Λ.poissonLaw {μ : Measure X | μ Set.univ = 0} := by
      have hv := hp.voidProb_eq MeasurableSet.univ
      rw [Measure.voidProb_def] at hv
      change Λ.poissonLaw {μ : Measure X | μ Set.univ = 0} = (ENNReal.expNeg (Λ Set.univ) : ℝ≥0∞)
        at hv
      rw [hv, pos_iff_ne_zero]
      exact ENNReal.coe_ne_zero.mpr ((ENNReal.expNeg_eq_zero_iff).not.mpr hΛ_lt.ne)
    have hc0 : c = 0 := by
      have hex0 : ∃ μ : Measure X, μ Set.univ = 0 ∧ rggSubgraphCountFinite G 1 μ = c := by
        by_contra hnone
        have hsub : {μ : Measure X | μ Set.univ = 0} ⊆
            {μ : Measure X | rggSubgraphCountFinite G 1 μ ≠ c} :=
          fun μ hμ heq ↦ hnone ⟨μ, hμ, heq⟩
        have hle0 : Λ.poissonLaw {μ : Measure X | μ Set.univ = 0} ≤ 0 :=
          (measure_mono hsub).trans_eq (ae_iff.mp hae_c)
        exact hS0_pos.not_ge hle0
      obtain ⟨μ₀, hμ₀_univ, hμ₀_eq⟩ := hex0
      have hμ₀_zero : μ₀ = 0 := Measure.measure_univ_eq_zero.mp hμ₀_univ
      rw [← hμ₀_eq, hμ₀_zero, rggSubgraphCountFinite_eq_rggSubgraphCount G 1 (by simp),
        rggSubgraphCount_zero G 1 (by decide)]
    have hr0_pos : 0 < (Λ Set.univ).toNNReal := ENNReal.toNNReal_pos hΛ_pos.ne' hΛ_lt.ne
    have hLawFloor := hp.hasLaw_natFloor MeasurableSet.univ hΛ_lt
    have hS2_ne : Λ.poissonLaw {μ : Measure X | ⌊(μ Set.univ).toNNReal⌋₊ = 2} ≠ 0 := by
      have hm2 : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton 2
      have hmeq : Λ.poissonLaw {μ : Measure X | ⌊(μ Set.univ).toNNReal⌋₊ = 2} =
          poissonMeasure (Λ Set.univ).toNNReal {2} := by
        simpa only [id_eq, Set.ofPred_eq_eq_singleton] using hLawFloor.measure_eq hm2
      rw [hmeq]
      exact (poissonMeasure_singleton_ne_zero_iff (Λ Set.univ).toNNReal 2).mpr
        (Or.inl hr0_pos.ne')
    have hΛWc : Λ Wᶜ = 0 := by
      rw [hΛ_eq, Measure.restrict_apply hWm.compl, compl_inter_self, measure_empty]
    have hae_good : ∀ᵐ μ ∂Λ.poissonLaw,
        rggSubgraphCountFinite G 1 μ = c ∧
        (⌊(μ Set.univ).toNNReal⌋₊ : ℝ≥0∞) = μ Set.univ ∧
        μ Wᶜ = 0 ∧
        IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ ∀ x, μ {x} ≤ 1 := by
      filter_upwards [hae_c, hp.ae_natCast_natFloor_eq MeasurableSet.univ hΛ_lt,
        hp.ae_eq_zero hΛWc, ae_isSimpleLocallyFiniteIntegerValued_poissonLaw Λ] with
        μ hc hfl hWc ⟨hlf, hint, hsimp⟩
      exact ⟨hc, hfl, hWc, hlf, hint, hsimp⟩
    have hex2 : ∃ μ : Measure X, ⌊(μ Set.univ).toNNReal⌋₊ = 2 ∧
        rggSubgraphCountFinite G 1 μ = c ∧
        (⌊(μ Set.univ).toNNReal⌋₊ : ℝ≥0∞) = μ Set.univ ∧
        μ Wᶜ = 0 ∧
        IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ ∀ x, μ {x} ≤ 1 := by
      by_contra hnone
      have hsub : {μ : Measure X | ⌊(μ Set.univ).toNNReal⌋₊ = 2} ⊆
          {μ : Measure X | ¬ (rggSubgraphCountFinite G 1 μ = c ∧
            (⌊(μ Set.univ).toNNReal⌋₊ : ℝ≥0∞) = μ Set.univ ∧
            μ Wᶜ = 0 ∧
            IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ ∀ x, μ {x} ≤ 1)} :=
        fun μ hμ hgood ↦ hnone ⟨μ, hμ, hgood⟩
      exact hS2_ne (le_bot_iff.mp ((measure_mono hsub).trans_eq (ae_iff.mp hae_good)))
    obtain ⟨μ₂, hfl2, hF2_eq, hnat2, hWc2, hlf2, hint2, hsimp2⟩ := hex2
    have hμ₂_univ : μ₂ Set.univ = 2 := by
      rw [← hnat2, hfl2]; simp
    have hμ₂_lt : μ₂ Set.univ < ⊤ := by rw [hμ₂_univ]; exact ENNReal.natCast_lt_top 2
    have : IsLocallyFiniteMeasure μ₂ := hlf2
    let ω : PointConfig X := PointConfig.ofMeasure μ₂
    have hto : ω.toMeasure = μ₂ := PointConfig.toMeasure_ofMeasure hint2 hsimp2
    have henc : ω.pts.encard = 2 := by
      have happ := congrArg (fun M : Measure X ↦ M Set.univ) hto
      rw [ω.toMeasure_apply MeasurableSet.univ, Set.inter_univ, hμ₂_univ] at happ
      exact ENat.toENNReal_inj.mp happ
    have hncard : ω.pts.ncard = 2 := by
      rw [Set.ncard_def, henc, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ENat.toNat_natCast]
    obtain ⟨p, q₀, hpq, hpts⟩ := Set.ncard_eq_two.mp hncard
    have hmem_W {x : X} (hx : x ∈ ω.pts) : x ∈ W := by
      by_contra hxW
      have hx1 : μ₂ {x} = 1 := by
        rw [← hto, ω.toMeasure_singleton_apply x, Set.indicator_of_mem hx, Pi.one_apply]
      have hx0 : μ₂ {x} = 0 :=
        le_bot_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr hxW)).trans_eq hWc2)
      exact one_ne_zero (hx1.symm.trans hx0)
    have hpW : p ∈ W := hmem_W (hpts ▸ Set.mem_insert p {q₀})
    have hqW : q₀ ∈ W := hmem_W (hpts ▸ Set.mem_insert_of_mem p (Set.mem_singleton q₀))
    have hdist : dist p q₀ ≤ 1 := by
      have hp_le : dist p 0 ≤ 1 / 2 := Metric.mem_closedBall.mp hpW
      have hq_le : dist q₀ 0 ≤ 1 / 2 := Metric.mem_closedBall.mp hqW
      linarith [dist_triangle p 0 q₀, dist_comm (0 : X) q₀]
    have hμ₂_pair : μ₂ = Measure.dirac p + Measure.dirac q₀ := by
      ext A hA
      rw [← hto, ω.toMeasure_apply hA, hpts, add_apply, Measure.dirac_apply' p hA,
        Measure.dirac_apply' q₀ hA]
      by_cases hpA : p ∈ A <;> by_cases hqA : q₀ ∈ A
      · have hinter : ({p, q₀} : Set X) ∩ A = {p, q₀} :=
          Set.inter_eq_left.mpr (Set.insert_subset hpA (Set.singleton_subset_iff.mpr hqA))
        rw [hinter, Set.encard_pair hpq, indicator_of_mem hpA, indicator_of_mem hqA,
          Pi.one_apply, Pi.one_apply,
          show ((2 : ℕ∞) : ℝ≥0∞) = (2 : ℝ≥0∞) from ENat.toENNReal_coe 2, one_add_one_eq_two]
      · have hinter : ({p, q₀} : Set X) ∩ A = {p} := by
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hzA⟩
            · rfl
            · exact absurd hzA hqA
          · rintro rfl; exact ⟨Or.inl rfl, hpA⟩
        rw [hinter, Set.encard_singleton, indicator_of_mem hpA, indicator_of_notMem hqA,
          Pi.one_apply, ENat.toENNReal_one, add_zero]
      · have hinter : ({p, q₀} : Set X) ∩ A = {q₀} := by
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hzA⟩
            · exact absurd hzA hpA
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hqA⟩
        rw [hinter, Set.encard_singleton, indicator_of_notMem hpA, indicator_of_mem hqA,
          Pi.one_apply, ENat.toENNReal_one, zero_add]
      · have hinter : ({p, q₀} : Set X) ∩ A = ∅ := by
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        rw [hinter, Set.encard_empty, indicator_of_notMem hpA, indicator_of_notMem hqA,
          ENat.toENNReal_zero, add_zero]
    have hF2_one : rggSubgraphCountFinite G 1 μ₂ = 1 := by
      rw [rggSubgraphCountFinite_eq_rggSubgraphCount G 1 hμ₂_lt, hμ₂_pair]
      exact rggSubgraphCount_top_fin_two_pair_of_le hpq hdist
    linarith [hF2_eq, hc0, hF2_one]
  refine ⟨hLaw, hSobF, hSobN, hFinF, hFinN, hvar_pos,
    integral_rggSubgraphNormalizedFinite_eq_zero hSobF.integrable,
    variance_rggSubgraphNormalizedFinite_eq_one hSobF.memLp hvar_pos,
    (rggSubgraphNormalized_window_eq_comp_finite 1 (volume : Measure X) hWm hWb G 1).1⟩

end UnitWitness

end PaperLib.ProbabilityTheory
