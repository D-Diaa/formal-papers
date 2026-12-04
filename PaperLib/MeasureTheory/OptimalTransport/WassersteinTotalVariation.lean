module

public import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Wasserstein–Total Variation Comparison and the Discrete Metric Bridge

Establishes the quantitative relationship between the `1`-Wasserstein extended distance
(`TauCeti.wassersteinEDist 1`), normalized probability total variation
(`ProbabilityTheory.probTvDist`), metric diameter, and the discrete metric
`d(x, y) = 1[x ≠ y]` on `Metric.WithDiscreteMetric`:

1. **Discrete metric type synonym (`Metric.WithDiscreteMetric`)**: endows an arbitrary type `X`
   with the `{0, 1}`-valued discrete metric without requiring `[DecidableEq X]`, inherits any
   existing `MeasurableSpace X` (without imposing a global `BorelSpace` instance), proves
   discreteness, completeness, boundedness, and joint measurability of `edist` under
   `[MeasurableEq X]`, and characterizes `L`-Lipschitz real functions as functions of oscillation
   at most `L` (equivalently, valued in a closed interval `[c, c + L]` when `X` is nonempty).
2. **Wasserstein–TV comparison and discrete-metric identity**: combines Dobrushin's maximal
   coupling bound with `Metric.ediam`/`Metric.diam` to obtain
   `2 * W₁(μ, ν) ≤ ediam(X) * etvDist μ ν` and `W₁(μ, ν) ≤ diam(X) * probTvDist μ ν`, and shows
   that on `Metric.WithDiscreteMetric X`, `2 * W₁(μ, ν) = etvDist μ ν` and
   `W₁(μ, ν).toReal = probTvDist μ ν`, while every probability measure has finite `p`-th moment.
3. **Real Kantorovich–Rubinstein, bounded-function TV, and exponent-monotonicity bounds**:
   derives the real-valued Kantorovich–Rubinstein inequality for arbitrary `L`-Lipschitz
   functions, the oscillation-sharp bounded-function total-variation bound
   `|∫ f dμ - ∫ f dν| ≤ (b - a) * probTvDist μ ν` without `[MeasurableEq X]`, and real-valued
   exponent monotonicity `W_p(μ, ν).toReal ≤ W_q(μ, ν).toReal`.
4. **Concrete sharpness witnesses**: explicit non-degenerate calculations on
   `Metric.WithDiscreteMetric Bool` and on the bounded real interval `Set.Icc (0 : ℝ) 2`.

## Main declarations

- `Metric.WithDiscreteMetric`, `Metric.WithDiscreteMetric.toDiscrete`,
  `Metric.WithDiscreteMetric.ofDiscrete`, `Metric.WithDiscreteMetric.equiv`,
  `Metric.WithDiscreteMetric.instMetricSpace`, `Metric.WithDiscreteMetric.instMeasurableSpace`,
  `Metric.WithDiscreteMetric.measurableEquiv`, `Metric.WithDiscreteMetric.instMeasurableEq`,
  `Metric.WithDiscreteMetric.measurable_edist`.
- `Metric.lipschitzWith_withDiscreteMetric_iff`,
  `Metric.lipschitzWith_withDiscreteMetric_of_mem_Icc`,
  `Metric.exists_mem_Icc_of_lipschitzWith_withDiscreteMetric`,
  `Metric.lipschitzWith_withDiscreteMetric_iff_exists_mem_Icc`.
- `MeasureTheory.wassersteinEDist_one_le_ediam_mul_etvDist`,
  `MeasureTheory.toReal_wassersteinEDist_one_le_diam_mul_probTvDist`,
  `MeasureTheory.two_mul_wassersteinEDist_one_withDiscreteMetric`,
  `MeasureTheory.wassersteinEDist_one_withDiscreteMetric_eq_half_etvDist`,
  `MeasureTheory.toReal_wassersteinEDist_one_withDiscreteMetric_eq_probTvDist`,
  `MeasureTheory.hasFiniteMoment_withDiscreteMetric`,
  `MeasureTheory.hasFiniteMoment_one_withDiscreteMetric`.
- `MeasureTheory.abs_integral_sub_integral_le_mul_wassersteinEDist_one`,
  `MeasureTheory.abs_integral_sub_integral_le_mul_probTvDist`,
  `MeasureTheory.toReal_wassersteinEDist_mono_exponent`.
- `MeasureTheory.wassersteinEDist_one_withDiscreteMetric_bool_witness`,
  `MeasureTheory.wassersteinEDist_one_Icc_sharpness_witness`.

## Axioms

All results rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### 1. The discrete metric type synonym `WithDiscreteMetric` -/

/-- Type synonym equipping any type `X` with the `{0, 1}`-valued discrete metric
`dist x y = if x = y then 0 else 1`, while preserving any existing `MeasurableSpace X`. -/
@[expose] def WithDiscreteMetric (X : Type*) : Type _ := X

namespace WithDiscreteMetric

variable {X : Type*}

/-- Canonical coercion from `X` to `WithDiscreteMetric X`. -/
@[expose] def toDiscrete (x : X) : WithDiscreteMetric X := x

/-- Canonical coercion from `WithDiscreteMetric X` back to `X`. -/
@[expose] def ofDiscrete (x : WithDiscreteMetric X) : X := x

/-- Applying `toDiscrete` after `ofDiscrete` is the identity. -/
@[simp, grind =]
theorem toDiscrete_ofDiscrete (x : WithDiscreteMetric X) : toDiscrete (ofDiscrete x) = x := rfl

/-- Applying `ofDiscrete` after `toDiscrete` is the identity. -/
@[simp, grind =]
theorem ofDiscrete_toDiscrete (x : X) : ofDiscrete (toDiscrete x) = x := rfl

/-- The canonical bijection between `WithDiscreteMetric X` and `X`. -/
def equiv (X : Type*) : WithDiscreteMetric X ≃ X where
  toFun := ofDiscrete
  invFun := toDiscrete
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `equiv X` applies `ofDiscrete`. -/
@[simp, grind =]
theorem equiv_apply (x : WithDiscreteMetric X) : equiv X x = ofDiscrete x := by rfl

/-- Evaluating `(equiv X).symm` applies `toDiscrete`. -/
@[simp, grind =]
theorem equiv_symm_apply (x : X) : (equiv X).symm x = toDiscrete x := by rfl

/-- The `{0, 1}`-valued discrete metric on `WithDiscreteMetric X` (no `[DecidableEq X]` needed). -/
noncomputable instance instMetricSpace (X : Type*) : MetricSpace (WithDiscreteMetric X) where
  dist x y := have := Classical.propDecidable (x = y); if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  edist x y := have := Classical.propDecidable (x = y); if x = y then 0 else 1
  edist_dist x y := by by_cases h : x = y <;> simp [h]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

/-- Explicit conditional formula for `dist` on `WithDiscreteMetric X`. -/
@[simp]
theorem dist_eq (x y : WithDiscreteMetric X) :
    dist x y = (have := Classical.propDecidable (x = y); if x = y then (0 : ℝ) else 1) := by
  rfl

/-- Explicit conditional formula for `edist` on `WithDiscreteMetric X`. -/
@[simp]
theorem edist_eq (x y : WithDiscreteMetric X) :
    edist x y = (have := Classical.propDecidable (x = y); if x = y then (0 : ℝ≥0∞) else 1) := by
  rfl

/-- Distinct points in `WithDiscreteMetric X` lie at distance `1`. -/
theorem dist_of_ne {x y : WithDiscreteMetric X} (h : x ≠ y) : dist x y = 1 := by
  simp [dist_eq, h]

/-- Distinct points in `WithDiscreteMetric X` lie at extended distance `1`. -/
theorem edist_of_ne {x y : WithDiscreteMetric X} (h : x ≠ y) : edist x y = 1 := by
  simp [edist_eq, h]

/-- The discrete distance between any two points is at most `1`. -/
theorem dist_le_one (x y : WithDiscreteMetric X) : dist x y ≤ 1 := by
  by_cases h : x = y <;> simp [dist_eq, h]

/-- The discrete extended distance between any two points is at most `1`. -/
theorem edist_le_one (x y : WithDiscreteMetric X) : edist x y ≤ 1 := by
  by_cases h : x = y <;> simp [edist_eq, h]

/-- The extended diameter of `WithDiscreteMetric X` is at most `1`. -/
theorem ediam_univ_le_one (X : Type*) :
    Metric.ediam (Set.univ : Set (WithDiscreteMetric X)) ≤ 1 :=
  Metric.ediam_le fun x _ y _ ↦ edist_le_one x y

/-- The metric topology on `WithDiscreteMetric X` is the discrete topology. -/
instance instDiscreteTopology (X : Type*) : DiscreteTopology (WithDiscreteMetric X) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hball : ({x} : Set (WithDiscreteMetric X)) = Metric.ball x (1 / 2) := by
    ext y
    by_cases h : y = x
    · subst h; simp
    · simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_of_ne h, h, false_iff, not_lt]
      norm_num
  rw [hball]
  exact Metric.isOpen_ball

/-- Every Cauchy sequence in `WithDiscreteMetric X` is eventually constant, so the space is
complete. -/
instance instCompleteSpace (X : Type*) : CompleteSpace (WithDiscreteMetric X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  by_contra hne
  have hlt := hN n hn N le_rfl
  rw [dist_of_ne hne] at hlt
  linarith

/-- `WithDiscreteMetric X` is a bounded metric space of diameter at most `1`. -/
instance instBoundedSpace (X : Type*) : BoundedSpace (WithDiscreteMetric X) :=
  Metric.boundedSpace_iff.mpr ⟨1, fun x y ↦ dist_le_one x y⟩

/-- `WithDiscreteMetric X` inherits the measurable space structure of `X` unchanged (no global
`BorelSpace` instance is installed, since `m` need not be the discrete σ-algebra). -/
instance instMeasurableSpace [m : MeasurableSpace X] :
    MeasurableSpace (WithDiscreteMetric X) := m

/-- Measurable equivalence between `WithDiscreteMetric X` and `X`. -/
def measurableEquiv (X : Type*) [MeasurableSpace X] : WithDiscreteMetric X ≃ᵐ X where
  toEquiv := equiv X
  measurable_toFun := measurable_id
  measurable_invFun := measurable_id

/-- Evaluating `measurableEquiv X` applies `ofDiscrete`. -/
@[simp, grind =]
theorem measurableEquiv_apply [MeasurableSpace X] (x : WithDiscreteMetric X) :
    measurableEquiv X x = ofDiscrete x := by rfl

/-- Evaluating `(measurableEquiv X).symm` applies `toDiscrete`. -/
@[simp, grind =]
theorem measurableEquiv_symm_apply [MeasurableSpace X] (x : X) :
    (measurableEquiv X).symm x = toDiscrete x := by rfl

/-- `WithDiscreteMetric X` inherits `[MeasurableEq X]`. -/
instance instMeasurableEq [MeasurableSpace X] [MeasurableEq X] :
    MeasurableEq (WithDiscreteMetric X) :=
  ⟨@measurableSet_diagonal X _ _⟩

/-- `WithDiscreteMetric X` inherits `[MeasurableSingletonClass X]`. -/
instance instMeasurableSingletonClass [MeasurableSpace X] [MeasurableSingletonClass X] :
    MeasurableSingletonClass (WithDiscreteMetric X) :=
  ⟨fun x ↦ measurableSet_singleton (ofDiscrete x)⟩

/-- On `WithDiscreteMetric X`, the extended distance coincides pointwise with
`MeasureTheory.hammingCost`. -/
theorem edist_eq_hammingCost (z : WithDiscreteMetric X × WithDiscreteMetric X) :
    edist z.1 z.2 = MeasureTheory.hammingCost z := by
  by_cases h : z.1 = z.2 <;> simp [edist_eq, MeasureTheory.hammingCost_def, h]

/-- Under `[MeasurableEq X]`, the discrete extended distance on `WithDiscreteMetric X` is jointly
measurable. -/
theorem measurable_edist [MeasurableSpace X] [MeasurableEq X] :
    Measurable (fun z : WithDiscreteMetric X × WithDiscreteMetric X ↦ edist z.1 z.2) := by
  have h : (fun z : WithDiscreteMetric X × WithDiscreteMetric X ↦ edist z.1 z.2) =
      MeasureTheory.hammingCost := funext edist_eq_hammingCost
  rw [h]
  exact MeasureTheory.measurable_hammingCost

end WithDiscreteMetric

/-! ### 2. Characterization of Lipschitz functions under the discrete metric -/

section DiscreteLipschitz

variable {X : Type*}

/-- A real function is `L`-Lipschitz for the discrete metric on `X` if and only if its pairwise
oscillation `|f x - f y|` is bounded by `L`. -/
theorem lipschitzWith_withDiscreteMetric_iff {f : X → ℝ} {L : ℝ≥0} :
    LipschitzWith L (f ∘ WithDiscreteMetric.ofDiscrete) ↔ ∀ x y : X, |f x - f y| ≤ L := by
  constructor
  · intro hf x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have h := hf.dist_le_mul (WithDiscreteMetric.toDiscrete x) (WithDiscreteMetric.toDiscrete y)
      have hne : WithDiscreteMetric.toDiscrete x ≠ WithDiscreteMetric.toDiscrete y := hxy
      simpa [Real.dist_eq, WithDiscreteMetric.dist_of_ne hne] using h
  · intro h
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simpa [Real.dist_eq, WithDiscreteMetric.dist_of_ne hxy] using
        h (WithDiscreteMetric.ofDiscrete x) (WithDiscreteMetric.ofDiscrete y)

/-- Any function taking values in `[a, b]` (with `a ≤ b`) is `(b - a)`-Lipschitz under the
discrete metric. -/
theorem lipschitzWith_withDiscreteMetric_of_mem_Icc {f : X → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, f x ∈ Set.Icc a b) :
    LipschitzWith ⟨b - a, sub_nonneg.mpr hab⟩ (f ∘ WithDiscreteMetric.ofDiscrete) := by
  refine lipschitzWith_withDiscreteMetric_iff.mpr fun x y ↦ ?_
  have hx := hf x
  have hy := hf y
  change |f x - f y| ≤ b - a
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- On a nonempty space, every `L`-Lipschitz real function under the discrete metric takes values
in a closed interval `[c, c + L]` of length `L`. -/
theorem exists_mem_Icc_of_lipschitzWith_withDiscreteMetric [Nonempty X] {f : X → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L (f ∘ WithDiscreteMetric.ofDiscrete)) :
    ∃ c : ℝ, ∀ x : X, f x ∈ Set.Icc c (c + L) := by
  have hosc := lipschitzWith_withDiscreteMetric_iff.mp hf
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : (Set.range f).Nonempty := ⟨f x₀, x₀, rfl⟩
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨f x₀ - L, ?_⟩
    rintro _ ⟨y, rfl⟩
    linarith [(abs_le.mp (hosc x₀ y)).2]
  refine ⟨sInf (Set.range f), fun x ↦ ⟨csInf_le hbdd ⟨x, rfl⟩, ?_⟩⟩
  have hlb : f x - L ≤ sInf (Set.range f) := by
    refine le_csInf hne ?_
    rintro _ ⟨y, rfl⟩
    linarith [(abs_le.mp (hosc x y)).2]
  linarith

/-- On a nonempty space, a real function is `L`-Lipschitz for the discrete metric if and only if
its range lies in some closed interval `[c, c + L]` of length `L`. -/
theorem lipschitzWith_withDiscreteMetric_iff_exists_mem_Icc [Nonempty X] {f : X → ℝ} {L : ℝ≥0} :
    LipschitzWith L (f ∘ WithDiscreteMetric.ofDiscrete) ↔
      ∃ c : ℝ, ∀ x : X, f x ∈ Set.Icc c (c + L) := by
  constructor
  · exact exists_mem_Icc_of_lipschitzWith_withDiscreteMetric
  · rintro ⟨c, hc⟩
    have hlip := lipschitzWith_withDiscreteMetric_of_mem_Icc (by linarith [L.coe_nonneg]) hc
    have hL : (⟨(c + (L : ℝ)) - c, sub_nonneg.mpr (by linarith [L.coe_nonneg])⟩ : ℝ≥0) = L := by
      ext; simp
    rwa [hL] at hlip

end DiscreteLipschitz

end Metric

namespace MeasureTheory

/-! ### 3. Wasserstein–total variation comparison and discrete-metric identity -/

section WassersteinTVComparison

/-- On a finite-diameter extended pseudometric space with measurable distance and measurable
diagonal, twice the `1`-Wasserstein distance between equal-mass finite measures is at most
`Metric.ediam univ * etvDist μ ν`. -/
theorem wassersteinEDist_one_le_ediam_mul_etvDist {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [MeasurableEq X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hdiam : Metric.ediam (Set.univ : Set X) ≠ ∞) {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ Set.univ = ν Set.univ) :
    2 * TauCeti.wassersteinEDist 1 μ ν ≤ Metric.ediam (Set.univ : Set X) * etvDist μ ν :=
  two_mul_wassersteinEDist_one_le_mul_etvDist hd
    (fun x y ↦ Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)) hdiam hmass

/-- On a bounded pseudometric space with measurable distance and measurable diagonal, the real
`1`-Wasserstein distance between probability measures is bounded by
`Metric.diam univ * ProbabilityTheory.probTvDist μ ν`. -/
theorem toReal_wassersteinEDist_one_le_diam_mul_probTvDist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableEq X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      Metric.diam (Set.univ : Set X) * ProbabilityTheory.probTvDist μ ν := by
  have hdiam : Metric.ediam (Set.univ : Set X) ≠ ∞ := hbdd.ediam_ne_top
  have hle := wassersteinEDist_one_le_ediam_mul_etvDist hd hdiam (μ := μ) (ν := ν) (by simp)
  have hrhs_top : Metric.ediam (Set.univ : Set X) * etvDist μ ν ≠ ∞ :=
    ENNReal.mul_ne_top hdiam (etvDist_ne_top μ ν)
  have hreal := ENNReal.toReal_mono hrhs_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  have htv : (etvDist μ ν).toReal = tvDist μ ν := rfl
  have hdm : (Metric.ediam (Set.univ : Set X)).toReal = Metric.diam (Set.univ : Set X) := rfl
  rw [htv, hdm] at hreal
  rw [ProbabilityTheory.probTvDist_def]
  linarith

/-- On `Metric.WithDiscreteMetric X`, twice the `1`-Wasserstein distance between equal-mass finite
measures equals `etvDist μ ν`. -/
theorem two_mul_wassersteinEDist_one_withDiscreteMetric {X : Type*} [MeasurableSpace X]
    [MeasurableEq X] {μ ν : Measure (Metric.WithDiscreteMetric X)} [IsFiniteMeasure μ]
    (hmass : μ Set.univ = ν Set.univ) :
    2 * TauCeti.wassersteinEDist 1 μ ν = etvDist μ ν := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost Metric.WithDiscreteMetric.measurable_edist]
  have hcost : (fun z : Metric.WithDiscreteMetric X × Metric.WithDiscreteMetric X ↦
      edist z.1 z.2) = hammingCost :=
    funext Metric.WithDiscreteMetric.edist_eq_hammingCost
  rw [hcost, two_mul_transportCost_hammingCost hmass]

/-- On `Metric.WithDiscreteMetric X`, the `1`-Wasserstein distance between equal-mass finite
measures equals `etvDist μ ν / 2`. -/
theorem wassersteinEDist_one_withDiscreteMetric_eq_half_etvDist {X : Type*} [MeasurableSpace X]
    [MeasurableEq X] {μ ν : Measure (Metric.WithDiscreteMetric X)} [IsFiniteMeasure μ]
    (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.wassersteinEDist 1 μ ν = etvDist μ ν / 2 := by
  refine (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).mpr ?_
  exact two_mul_wassersteinEDist_one_withDiscreteMetric hmass

/-- On `Metric.WithDiscreteMetric X`, the real `1`-Wasserstein distance between probability
measures coincides with normalized total variation `ProbabilityTheory.probTvDist`. -/
theorem toReal_wassersteinEDist_one_withDiscreteMetric_eq_probTvDist {X : Type*}
    [MeasurableSpace X] [MeasurableEq X] (μ ν : Measure (Metric.WithDiscreteMetric X))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.wassersteinEDist 1 μ ν).toReal = ProbabilityTheory.probTvDist μ ν := by
  have heq := congrArg ENNReal.toReal
    (two_mul_wassersteinEDist_one_withDiscreteMetric (μ := μ) (ν := ν) (by simp))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at heq
  have htv : (etvDist μ ν).toReal = tvDist μ ν := rfl
  rw [htv] at heq
  rw [ProbabilityTheory.probTvDist_def]
  linarith

/-- Every probability measure on `Metric.WithDiscreteMetric X` has finite `p`-th moment for all
`p : ℝ≥0∞` (under `[MeasurableSingletonClass X]`). -/
theorem hasFiniteMoment_withDiscreteMetric {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : ℝ≥0∞) (μ : Measure (Metric.WithDiscreteMetric X))
    [IsProbabilityMeasure μ] :
    TauCeti.HasFiniteMoment p μ := by
  have hne : Nonempty (Metric.WithDiscreteMetric X) := by
    by_contra h
    have hempty : IsEmpty (Metric.WithDiscreteMetric X) := not_nonempty_iff.mp h
    have hu : μ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty] at hu
    exact zero_ne_one hu
  obtain ⟨x₀⟩ := hne
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨x₀, ?_⟩
  have hmeas : AEStronglyMeasurable (fun y : Metric.WithDiscreteMetric X ↦ edist x₀ y) μ := by
    have hind : (fun y : Metric.WithDiscreteMetric X ↦ edist x₀ y) =
        ({x₀}ᶜ : Set (Metric.WithDiscreteMetric X)).indicator 1 := by
      ext y
      by_cases hy : y = x₀
      · subst hy; simp
      · have hne' : x₀ ≠ y := Ne.symm hy
        simp [Metric.WithDiscreteMetric.edist_of_ne hne', hy]
    rw [hind]
    exact (measurable_const.indicator (measurableSet_singleton x₀).compl).aestronglyMeasurable
  have hle : eLpNorm (fun y : Metric.WithDiscreteMetric X ↦ edist x₀ y) p μ ≤
      eLpNorm (fun _ : Metric.WithDiscreteMetric X ↦ (1 : ℝ)) p μ :=
    eLpNorm_mono_eNorm hmeas fun y ↦ by simpa using Metric.WithDiscreteMetric.edist_le_one x₀ y
  exact lt_of_le_of_lt hle (memLp_const (1 : ℝ)).eLpNorm_lt_top

/-- Every probability measure on `Metric.WithDiscreteMetric X` has finite first moment. -/
theorem hasFiniteMoment_one_withDiscreteMetric {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure (Metric.WithDiscreteMetric X))
    [IsProbabilityMeasure μ] :
    TauCeti.HasFiniteMoment 1 μ :=
  hasFiniteMoment_withDiscreteMetric 1 μ

end WassersteinTVComparison

/-! ### 4. Real Kantorovich–Rubinstein, bounded-function TV, and exponent monotonicity -/

section IntegralBounds

private theorem integral_sub_integral_le_mul_wassersteinEDist_one {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith L f) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ (L : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  by_cases hL : L = 0
  · subst hL
    have hne : Nonempty X := by
      by_contra h
      have hempty : IsEmpty X := not_nonempty_iff.mp h
      have hu : μ Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty] at hu
      exact zero_ne_one hu
    obtain ⟨x₀⟩ := hne
    have hconst : f = fun _ ↦ f x₀ := by
      ext x
      have hed := hf.edist_le_mul x x₀
      simpa only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] using hed
    rw [hconst, integral_const, integral_const, probReal_univ, probReal_univ]
    simp
  · have hLpos : (0 : ℝ) < L := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL)
    set g : X → ℝ := fun x ↦ (L : ℝ)⁻¹ * f x
    have hg_lip : LipschitzWith 1 g := by
      refine LipschitzWith.of_edist_le fun x y ↦ ?_
      have hed : edist (g x) (g y) = (L : ℝ≥0∞)⁻¹ * edist (f x) (f y) := by
        simp only [g, edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_inv,
          abs_of_pos hLpos, ENNReal.ofReal_mul (inv_nonneg.mpr hLpos.le),
          ENNReal.ofReal_inv_of_pos hLpos, ENNReal.ofReal_coe_nnreal]
      rw [hed]
      calc (L : ℝ≥0∞)⁻¹ * edist (f x) (f y)
        _ ≤ (L : ℝ≥0∞)⁻¹ * ((L : ℝ≥0∞) * edist x y) :=
            mul_le_mul_right (hf.edist_le_mul x y) _
        _ = ((L : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞)) * edist x y := (mul_assoc _ _ _).symm
        _ = edist x y := by
            rw [ENNReal.inv_mul_cancel (by exact_mod_cast hL) ENNReal.coe_ne_top, one_mul]
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
      (hμ.const_mul _) (hν.const_mul _)
    have hreal : ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp hkr
    have hmul : ∫ x, g x ∂μ - ∫ x, g x ∂ν = (L : ℝ)⁻¹ * (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
      simp only [g, integral_const_mul, mul_sub]
    rw [hmul] at hreal
    have h := mul_le_mul_of_nonneg_left hreal hLpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at h

/-- **Real Kantorovich–Rubinstein inequality**: for any `L`-Lipschitz function integrable under
probability measures `μ` and `ν` at finite `1`-Wasserstein distance,
`|∫ f dμ - ∫ f dν| ≤ L * (W₁(μ, ν)).toReal`. -/
theorem abs_integral_sub_integral_le_mul_wassersteinEDist_one {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith L f) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (L : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  refine abs_le.mpr ⟨?_, integral_sub_integral_le_mul_wassersteinEDist_one hf hμ hν hfin⟩
  have hneg := integral_sub_integral_le_mul_wassersteinEDist_one hf.neg hμ.neg hν.neg hfin
  simp only [Pi.neg_apply, integral_neg] at hneg
  linarith

/-- **Oscillation-sharp bounded-function total-variation inequality**: for any measurable space
`X` (no `[MeasurableEq X]` needed), probability measures `μ, ν`, and measurable `f : X → ℝ` with
values in `[a, b]` (`a ≤ b`), `|∫ f dμ - ∫ f dν| ≤ (b - a) * probTvDist μ ν`. -/
theorem abs_integral_sub_integral_le_mul_probTvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → ℝ}
    (hf : Measurable f) {a b : ℝ} (hab : a ≤ b) (hfb : ∀ x, f x ∈ Set.Icc a b) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (b - a) * ProbabilityTheory.probTvDist μ ν := by
  set c : ℝ := (a + b) / 2
  set h : X → ℝ := fun x ↦ f x - c
  have hh : Measurable h := hf.sub measurable_const
  have hhb : ∀ x, |h x| ≤ (b - a) / 2 := fun x ↦ by
    have hx := hfb x
    exact abs_le.mpr ⟨by simp only [h, c]; linarith [hx.1], by simp only [h, c]; linarith [hx.2]⟩
  have hM : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := ⟨max |a| |b|, fun x ↦ by
    rw [Real.norm_eq_abs]
    have hx := hfb x
    exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩⟩
  obtain ⟨M, hMb⟩ := hM
  have hint_μ : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hMb)
  have hint_ν : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hMb)
  have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, h x ∂μ - ∫ x, h x ∂ν := by
    simp only [h, integral_sub hint_μ (integrable_const c),
      integral_sub hint_ν (integrable_const c), integral_const, probReal_univ, one_smul]
    ring
  rw [hdiff]
  have htv := ProbabilityTheory.abs_integral_sub_integral_le_two_mul_probTvDist μ ν hh
    (by linarith) (Filter.Eventually.of_forall hhb) (Filter.Eventually.of_forall hhb)
  linarith

/-- Real-valued exponent monotonicity of Wasserstein distances: if `p ≤ q` and
`W_q(μ, ν) ≠ ∞`, then `W_p(μ, ν).toReal ≤ W_q(μ, ν).toReal`. -/
theorem toReal_wassersteinEDist_mono_exponent {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] {p q : ℝ≥0∞} (hpq : p ≤ q) (μ ν : Measure X)
    [IsProbabilityMeasure μ] (hq : TauCeti.wassersteinEDist q μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist p μ ν).toReal ≤ (TauCeti.wassersteinEDist q μ ν).toReal :=
  ENNReal.toReal_mono hq (TauCeti.wassersteinEDist_mono_exponent hpq μ ν)

end IntegralBounds

/-! ### 5. Concrete non-degenerate sharpness witnesses -/

section Witnesses

/-- Concrete witness on `Metric.WithDiscreteMetric Bool`: between `δ_false` and the uniform
measure `(1/2) δ_false + (1/2) δ_true`, both `W₁.toReal` and `probTvDist` equal `1 / 2`. -/
theorem wassersteinEDist_one_withDiscreteMetric_bool_witness :
    let b₀ : Metric.WithDiscreteMetric Bool := Metric.WithDiscreteMetric.toDiscrete false
    let b₁ : Metric.WithDiscreteMetric Bool := Metric.WithDiscreteMetric.toDiscrete true
    let μ : Measure (Metric.WithDiscreteMetric Bool) := Measure.dirac b₀
    let ν : Measure (Metric.WithDiscreteMetric Bool) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac b₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac b₁
    (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 / 2 ∧
      ProbabilityTheory.probTvDist μ ν = 1 / 2 := by
  intro b₀ b₁ μ ν
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hne : b₀ ≠ b₁ := fun h ↦
    Bool.false_ne_true (congrArg Metric.WithDiscreteMetric.ofDiscrete h)
  have hν_sing : ν.real {b₀} = 1 / 2 := by
    rw [measureReal_def]
    simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton b₀),
      Set.indicator_of_mem (Set.mem_singleton b₀),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne.symm), Pi.one_apply, mul_one,
      mul_zero, add_zero]
    norm_num
  have htv : ProbabilityTheory.probTvDist μ ν = 1 / 2 := by
    rw [ProbabilityTheory.probTvDist_dirac_left, hν_sing]
    norm_num
  refine ⟨?_, htv⟩
  rw [toReal_wassersteinEDist_one_withDiscreteMetric_eq_probTvDist, htv]

/-- Concrete sharpness witness on the bounded real interval `Set.Icc (0 : ℝ) 2`: for `μ = δ_0` and
`ν = (1/2) δ_0 + (1/2) δ_2`, the diameter is `2`, `probTvDist μ ν = 1 / 2`, and both
`W₁(μ, ν).toReal` and `|∫ x dμ - ∫ x dν|` attain the upper bound `1 = 2 * (1 / 2)`. -/
theorem wassersteinEDist_one_Icc_sharpness_witness :
    let x₀ : Set.Icc (0 : ℝ) 2 := ⟨0, by norm_num, by norm_num⟩
    let x₂ : Set.Icc (0 : ℝ) 2 := ⟨2, by norm_num, by norm_num⟩
    let μ : Measure (Set.Icc (0 : ℝ) 2) := Measure.dirac x₀
    let ν : Measure (Set.Icc (0 : ℝ) 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₂
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 2)) = 2 ∧
      ProbabilityTheory.probTvDist μ ν = 1 / 2 ∧
      (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 ∧
      |∫ x, (x : ℝ) ∂μ - ∫ x, (x : ℝ) ∂ν| = 1 := by
  intro x₀ x₂ μ ν
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hne : x₀ ≠ x₂ := by
    intro h
    have hval := congrArg Subtype.val h
    norm_num [x₀, x₂] at hval
  have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 2)) = 2 := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun a _ b _ ↦ ?_
      rw [Subtype.dist_eq, Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩
    · have hle := Metric.dist_le_diam_of_mem
        (isCompact_univ.isBounded) (Set.mem_univ x₀) (Set.mem_univ x₂)
      have hdist : dist x₀ x₂ = 2 := by
        rw [Subtype.dist_eq, Real.dist_eq]
        norm_num [x₀, x₂]
      linarith
  have hν_sing : ν.real {x₀} = 1 / 2 := by
    rw [measureReal_def]
    simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton x₀),
      Set.indicator_of_mem (Set.mem_singleton x₀),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne.symm), Pi.one_apply, mul_one,
      mul_zero, add_zero]
    norm_num
  have htv : ProbabilityTheory.probTvDist μ ν = 1 / 2 := by
    rw [ProbabilityTheory.probTvDist_dirac_left, hν_sing]
    norm_num
  have hhd : Measurable fun z : Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 2 ↦ edist z.1 z.2 :=
    continuous_edist.measurable
  have hed_meas : Measurable fun y : Set.Icc (0 : ℝ) 2 ↦ edist x₀ y :=
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable
  have hw1 : (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 := by
    have hdir := TauCeti.wassersteinEDist_dirac_left hhd 1 x₀ ν
    have hel : eLpNorm (fun y : Set.Icc (0 : ℝ) 2 ↦ edist x₀ y) 1 ν =
        ∫⁻ y, edist x₀ y ∂ν := by
      rw [eLpNorm_one_eq_lintegral_eNorm hed_meas.aestronglyMeasurable]
      simp
    have hed2 : edist x₀ x₂ = 2 := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      norm_num [x₀, x₂]
    have hlint : ∫⁻ y, edist x₀ y ∂ν = 1 := by
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' x₀ hed_meas, lintegral_dirac' x₂ hed_meas,
        edist_self, hed2, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, one_div]
      exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [hdir, hel, hlint, ENNReal.toReal_one]
  have hint : |∫ x, (x : ℝ) ∂μ - ∫ x, (x : ℝ) ∂ν| = 1 := by
    have hμ_int : ∫ x, (x : ℝ) ∂μ = 0 := by
      rw [integral_dirac' _ _ continuous_subtype_val.stronglyMeasurable]
    have h0_fin : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) := ⟨by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.div_lt_top ENNReal.one_ne_top two_ne_zero⟩
    have h2_fin : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac x₂) := ⟨by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.div_lt_top ENNReal.one_ne_top two_ne_zero⟩
    have hν_int : ∫ x, (x : ℝ) ∂ν = 1 := by
      have h0 : Integrable (fun x : Set.Icc (0 : ℝ) 2 ↦ (x : ℝ))
          ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) :=
        continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun x : Set.Icc (0 : ℝ) 2 ↦ (x : ℝ))
          ((1 / 2 : ℝ≥0∞) • Measure.dirac x₂) :=
        continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add_measure h0 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ continuous_subtype_val.stronglyMeasurable,
        integral_dirac' _ _ continuous_subtype_val.stronglyMeasurable]
      norm_num [x₀, x₂]
    rw [hμ_int, hν_int]
    norm_num
  exact ⟨hdiam, htv, hw1, hint⟩

end Witnesses

end MeasureTheory
