module

public import PaperLib.Probability.ConvexOrder.Basic
public import PaperLib.Probability.ConvexOrder.Coupling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Analysis.Convex.Topology

/-!
# Martingale Transport Qualification, Strict Convex Order, and $W_\infty$-Stability

This module develops geometric and measure-theoretic qualification conditions for pairs of
probability measures `(μ, ν)` in convex order on real normed and Euclidean spaces:

1. **Qualification predicates**:
   - `ProbabilityTheory.IsNonDegenerateMarginals`: compactness of `Measure.support μ` and
     `Measure.support ν` with `Measure.support μ` contained in the nonempty interior of the
     closed convex hull of `Measure.support ν`.
   - `ProbabilityTheory.IsIrreducibleMartingalePair`: existence of a martingale coupling `π` of
     `(μ, ν)` whose conditional law `condDistrib Prod.snd Prod.fst π x` is mutually absolutely
     continuous with `ν` for `μ`-almost every `x`.
   - `ProbabilityTheory.IsStrictConvexOrder`: `ConvexOrder μ ν` together with strict expectation
     inequality `∫ x, u x ∂μ < ∫ y, u y ∂ν` for every integrable convex function `u` that is not
     affine on the closed convex hull of `Measure.support ν`.
   - `ProbabilityTheory.IsWInftyStableMartingalePair`: preservation of `ConvexOrder μ' ν` under
     mean-preserving perturbations `μ'` within a small `TauCeti.wassersteinEDist ⊤` ball around `μ`.
   - `ProbabilityTheory.MomentConstraintQualificationHypothesis`: the moment-constraint
     qualification and bounded Kullback–Leibler divergence property for small zero-mean `L^∞(μ)`
     perturbations under non-degenerate marginals and irreducibility (Carlier, Malamut, and
     Sylvestre, 2026).
2. **Directional support lower bound and positive-definite covariance**:
   - `ProbabilityTheory.IsNonDegenerateMarginals.exists_directional_support_lower_bound`:
     uniform directional mass and inner-product lower bound on
     `Measure.support μ × Metric.sphere 0 1`.
   - `ProbabilityTheory.IsNonDegenerateMarginals.cov_quadForm_pos`,
     `ProbabilityTheory.IsNonDegenerateMarginals.sInf_cov_quadForm_le`: strict positivity and
     lower-bound property of the infimum of the covariance quadratic form of `ν` on the unit
     sphere.
3. **$W_\infty$-stability from strict convex order and counterexample without non-degeneracy**:
   - `ProbabilityTheory.isWInftyStable_of_strictConvexOrder`: under non-degenerate marginals on
     `EuclideanSpace ℝ (Fin d)`, strict convex order implies $W_\infty$-stability.
   - `ProbabilityTheory.exists_strictConvexOrder_not_isIrreducibleMartingalePair`: explicit
     two-point counterexample on `EuclideanSpace ℝ (Fin 1)` showing that strict convex order
     without non-degeneracy does not imply irreducibility.

## Main declarations

- `ProbabilityTheory.IsNonDegenerateMarginals`, `_def`, `_iff`
- `ProbabilityTheory.IsIrreducibleMartingalePair`, `_def`, `_iff`
- `ProbabilityTheory.IsStrictConvexOrder`, `_def`, `_iff`
- `ProbabilityTheory.IsWInftyStableMartingalePair`, `_def`, `_iff`
- `ProbabilityTheory.MomentConstraintQualificationHypothesis`, `_def`, `_iff`
- `ProbabilityTheory.IsNonDegenerateMarginals.exists_directional_support_lower_bound`,
  `.cov_quadForm_pos`, `.sInf_cov_quadForm_le`
- `ProbabilityTheory.isWInftyStable_of_strictConvexOrder`,
  `ProbabilityTheory.exists_strictConvexOrder_not_isIrreducibleMartingalePair`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### 1. Qualification predicates and basic API -/

section Definitions

/-- Non-degeneracy of marginals `(μ, ν)`: both supports are compact and `Measure.support μ` is
contained in the nonempty interior of the closed convex hull of `Measure.support ν`. -/
def IsNonDegenerateMarginals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) : Prop :=
  IsCompact (Measure.support μ) ∧ IsCompact (Measure.support ν) ∧
    Measure.support μ ⊆ interior (closure (convexHull ℝ (Measure.support ν))) ∧
    (interior (closure (convexHull ℝ (Measure.support ν)))).Nonempty

/-- Definitional unfolding of `ProbabilityTheory.IsNonDegenerateMarginals`. -/
theorem isNonDegenerateMarginals_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) :
    IsNonDegenerateMarginals μ ν =
      (IsCompact (Measure.support μ) ∧ IsCompact (Measure.support ν) ∧
        Measure.support μ ⊆ interior (closure (convexHull ℝ (Measure.support ν))) ∧
        (interior (closure (convexHull ℝ (Measure.support ν)))).Nonempty) := by
  rw [IsNonDegenerateMarginals]

/-- Characterization of `ProbabilityTheory.IsNonDegenerateMarginals`. -/
@[simp, grind =]
theorem isNonDegenerateMarginals_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ ν : Measure E} :
    IsNonDegenerateMarginals μ ν ↔
      IsCompact (Measure.support μ) ∧ IsCompact (Measure.support ν) ∧
        Measure.support μ ⊆ interior (closure (convexHull ℝ (Measure.support ν))) ∧
        (interior (closure (convexHull ℝ (Measure.support ν)))).Nonempty := by
  rw [isNonDegenerateMarginals_def]

theorem IsNonDegenerateMarginals.isCompact_support_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ ν : Measure E}
    (h : IsNonDegenerateMarginals μ ν) : IsCompact (Measure.support μ) :=
  (isNonDegenerateMarginals_iff.mp h).1

theorem IsNonDegenerateMarginals.isCompact_support_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ ν : Measure E}
    (h : IsNonDegenerateMarginals μ ν) : IsCompact (Measure.support ν) :=
  (isNonDegenerateMarginals_iff.mp h).2.1

theorem IsNonDegenerateMarginals.support_subset_interior_closure_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ ν : Measure E}
    (h : IsNonDegenerateMarginals μ ν) :
    Measure.support μ ⊆ interior (closure (convexHull ℝ (Measure.support ν))) :=
  (isNonDegenerateMarginals_iff.mp h).2.2.1

theorem IsNonDegenerateMarginals.nonempty_interior_closure_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ ν : Measure E}
    (h : IsNonDegenerateMarginals μ ν) :
    (interior (closure (convexHull ℝ (Measure.support ν)))).Nonempty :=
  (isNonDegenerateMarginals_iff.mp h).2.2.2

/-- Irreducibility of a martingale pair `(μ, ν)`: there exists a martingale coupling `π` whose
conditional law `condDistrib Prod.snd Prod.fst π x` is mutually absolutely continuous with `ν`
for `μ`-almost every `x`. -/
def IsIrreducibleMartingalePair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (μ ν : Measure E) : Prop :=
  ∃ (π : Measure (E × E)) (hπ : IsMartingaleCouplingMeasure π μ ν),
    have := hπ.isFiniteMeasure
    ∀ᵐ x ∂μ, condDistrib Prod.snd Prod.fst π x ≪ ν ∧ ν ≪ condDistrib Prod.snd Prod.fst π x

/-- Definitional unfolding of `ProbabilityTheory.IsIrreducibleMartingalePair`. -/
theorem isIrreducibleMartingalePair_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (μ ν : Measure E) :
    IsIrreducibleMartingalePair μ ν =
      ∃ (π : Measure (E × E)) (hπ : IsMartingaleCouplingMeasure π μ ν),
        have := hπ.isFiniteMeasure
        ∀ᵐ x ∂μ, condDistrib Prod.snd Prod.fst π x ≪ ν ∧
          ν ≪ condDistrib Prod.snd Prod.fst π x := by
  rw [IsIrreducibleMartingalePair]

/-- Characterization of `ProbabilityTheory.IsIrreducibleMartingalePair`. -/
@[simp, grind =]
theorem isIrreducibleMartingalePair_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {μ ν : Measure E} :
    IsIrreducibleMartingalePair μ ν ↔
      ∃ (π : Measure (E × E)) (hπ : IsMartingaleCouplingMeasure π μ ν),
        have := hπ.isFiniteMeasure
        ∀ᵐ x ∂μ, condDistrib Prod.snd Prod.fst π x ≪ ν ∧
          ν ≪ condDistrib Prod.snd Prod.fst π x := by
  rw [isIrreducibleMartingalePair_def]

theorem IsIrreducibleMartingalePair.isFiniteMeasure_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {μ ν : Measure E} (h : IsIrreducibleMartingalePair μ ν) : IsFiniteMeasure μ := by
  obtain ⟨_, hπ, _⟩ := isIrreducibleMartingalePair_iff.mp h
  exact hπ.isFiniteMeasure_left

theorem IsIrreducibleMartingalePair.convexOrder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [StandardBorelSpace E] [Nonempty E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    (h : IsIrreducibleMartingalePair μ ν) : ConvexOrder μ ν := by
  obtain ⟨_, hπ, _⟩ := isIrreducibleMartingalePair_iff.mp h
  exact hπ.convexOrder

/-- Strict convex order `μ <_c ν`: `ConvexOrder μ ν` holds, and `∫ x, u x ∂μ < ∫ y, u y ∂ν` for
every integrable convex function `u` that does not agree with a continuous affine functional on
the closed convex hull of `Measure.support ν`. -/
def IsStrictConvexOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) : Prop :=
  ConvexOrder μ ν ∧
    ∀ u : E → ℝ, ConvexOn ℝ (closure (convexHull ℝ (Measure.support ν))) u →
      (¬ ∃ (L : E →L[ℝ] ℝ) (b : ℝ),
        Set.EqOn u (fun x ↦ L x + b) (closure (convexHull ℝ (Measure.support ν)))) →
      Integrable u μ → Integrable u ν → ∫ x, u x ∂μ < ∫ y, u y ∂ν

/-- Definitional unfolding of `ProbabilityTheory.IsStrictConvexOrder`. -/
theorem isStrictConvexOrder_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) :
    IsStrictConvexOrder μ ν =
      (ConvexOrder μ ν ∧
        ∀ u : E → ℝ, ConvexOn ℝ (closure (convexHull ℝ (Measure.support ν))) u →
          (¬ ∃ (L : E →L[ℝ] ℝ) (b : ℝ),
            Set.EqOn u (fun x ↦ L x + b) (closure (convexHull ℝ (Measure.support ν)))) →
          Integrable u μ → Integrable u ν → ∫ x, u x ∂μ < ∫ y, u y ∂ν) := by
  rw [IsStrictConvexOrder]

/-- Characterization of `ProbabilityTheory.IsStrictConvexOrder`. -/
@[simp, grind =]
theorem isStrictConvexOrder_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ ν : Measure E} :
    IsStrictConvexOrder μ ν ↔
      ConvexOrder μ ν ∧
        ∀ u : E → ℝ, ConvexOn ℝ (closure (convexHull ℝ (Measure.support ν))) u →
          (¬ ∃ (L : E →L[ℝ] ℝ) (b : ℝ),
            Set.EqOn u (fun x ↦ L x + b) (closure (convexHull ℝ (Measure.support ν)))) →
          Integrable u μ → Integrable u ν → ∫ x, u x ∂μ < ∫ y, u y ∂ν := by
  rw [isStrictConvexOrder_def]

theorem IsStrictConvexOrder.convexOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ ν : Measure E} (h : IsStrictConvexOrder μ ν) : ConvexOrder μ ν :=
  (isStrictConvexOrder_iff.mp h).1

theorem IsStrictConvexOrder.integral_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ ν : Measure E} (h : IsStrictConvexOrder μ ν) {u : E → ℝ}
    (hu : ConvexOn ℝ (closure (convexHull ℝ (Measure.support ν))) u)
    (haff : ¬ ∃ (L : E →L[ℝ] ℝ) (b : ℝ),
      Set.EqOn u (fun x ↦ L x + b) (closure (convexHull ℝ (Measure.support ν))))
    (huμ : Integrable u μ) (huν : Integrable u ν) :
    ∫ x, u x ∂μ < ∫ y, u y ∂ν :=
  (isStrictConvexOrder_iff.mp h).2 u hu haff huμ huν

/-- Stability of the convex order under `W_∞`-small mean-preserving perturbations of the left
marginal `μ`: there exists `η > 0` such that every probability measure `μ'` with integrable
identity, `∫ x, x ∂μ' = ∫ x, x ∂μ`, and `TauCeti.wassersteinEDist ⊤ μ' μ ≤ ENNReal.ofReal η`
satisfies `ConvexOrder μ' ν`. -/
def IsWInftyStableMartingalePair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ μ' : Measure E, IsProbabilityMeasure μ' → Integrable id μ' →
    ∫ x, x ∂μ' = ∫ x, x ∂μ → TauCeti.wassersteinEDist ⊤ μ' μ ≤ ENNReal.ofReal η →
    ConvexOrder μ' ν

/-- Definitional unfolding of `ProbabilityTheory.IsWInftyStableMartingalePair`. -/
theorem isWInftyStableMartingalePair_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ ν : Measure E) :
    IsWInftyStableMartingalePair μ ν =
      (∃ η : ℝ, 0 < η ∧ ∀ μ' : Measure E, IsProbabilityMeasure μ' → Integrable id μ' →
        ∫ x, x ∂μ' = ∫ x, x ∂μ → TauCeti.wassersteinEDist ⊤ μ' μ ≤ ENNReal.ofReal η →
        ConvexOrder μ' ν) := by
  rw [IsWInftyStableMartingalePair]

/-- Characterization of `ProbabilityTheory.IsWInftyStableMartingalePair`. -/
@[simp, grind =]
theorem isWInftyStableMartingalePair_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ ν : Measure E} :
    IsWInftyStableMartingalePair μ ν ↔
      ∃ η : ℝ, 0 < η ∧ ∀ μ' : Measure E, IsProbabilityMeasure μ' → Integrable id μ' →
        ∫ x, x ∂μ' = ∫ x, x ∂μ → TauCeti.wassersteinEDist ⊤ μ' μ ≤ ENNReal.ofReal η →
        ConvexOrder μ' ν := by
  rw [isWInftyStableMartingalePair_def]

/-- Moment-constraint qualification hypothesis for entropic martingale optimal transport
(Carlier, Malamut, and Sylvestre, 2026, *Weak Optimal Transport with Moment Constraints: Constraint
Qualification, Dual Attainment and Entropic Regularization*, Proposition 2.8, Theorem 2.9, and
Lemma 2.14): under `IsNonDegenerateMarginals μ ν` and `IsIrreducibleMartingalePair μ ν`, there exist
`θ > 0` and `C₀ > 0` such that every zero-mean perturbation `r : E → E` with
`‖r‖_{L^∞(μ)} ≤ θ` admits a coupling `π` of `(μ, ν)` satisfying
`∫ y, y ∂(condDistrib Prod.snd Prod.fst π x) = x + r x` for `μ`-almost every `x` and
`InformationTheory.klDiv π (μ.prod ν) ≤ ENNReal.ofReal C₀`. -/
def MomentConstraintQualificationHypothesis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (μ ν : Measure E) : Prop :=
  IsNonDegenerateMarginals μ ν → ∀ hirr : IsIrreducibleMartingalePair μ ν,
    ∃ θ > 0, ∃ C₀ > 0, ∀ r : E → E, MemLp r ⊤ μ → ∫ x, r x ∂μ = 0 →
      eLpNormEssSup r μ ≤ ENNReal.ofReal θ →
      ∃ (π : Measure (E × E)) (hπ : TauCeti.IsCoupling π μ ν),
        have := @TauCeti.IsCoupling.isFiniteMeasure _ _ _ _ π μ ν
          hirr.isFiniteMeasure_left hπ
        (∀ᵐ x ∂μ, ∫ y, y ∂(condDistrib Prod.snd Prod.fst π x) = x + r x) ∧
          InformationTheory.klDiv π (μ.prod ν) ≤ ENNReal.ofReal C₀

/-- Definitional unfolding of `ProbabilityTheory.MomentConstraintQualificationHypothesis`. -/
theorem momentConstraintQualificationHypothesis_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (μ ν : Measure E) :
    MomentConstraintQualificationHypothesis μ ν =
      (IsNonDegenerateMarginals μ ν → ∀ hirr : IsIrreducibleMartingalePair μ ν,
        ∃ θ > 0, ∃ C₀ > 0, ∀ r : E → E, MemLp r ⊤ μ → ∫ x, r x ∂μ = 0 →
          eLpNormEssSup r μ ≤ ENNReal.ofReal θ →
          ∃ (π : Measure (E × E)) (hπ : TauCeti.IsCoupling π μ ν),
            have := @TauCeti.IsCoupling.isFiniteMeasure _ _ _ _ π μ ν
              hirr.isFiniteMeasure_left hπ
            (∀ᵐ x ∂μ, ∫ y, y ∂(condDistrib Prod.snd Prod.fst π x) = x + r x) ∧
              InformationTheory.klDiv π (μ.prod ν) ≤ ENNReal.ofReal C₀) := by
  rw [MomentConstraintQualificationHypothesis]

/-- Characterization of `ProbabilityTheory.MomentConstraintQualificationHypothesis`. -/
@[simp, grind =]
theorem momentConstraintQualificationHypothesis_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {μ ν : Measure E} :
    MomentConstraintQualificationHypothesis μ ν ↔
      (IsNonDegenerateMarginals μ ν → ∀ hirr : IsIrreducibleMartingalePair μ ν,
        ∃ θ > 0, ∃ C₀ > 0, ∀ r : E → E, MemLp r ⊤ μ → ∫ x, r x ∂μ = 0 →
          eLpNormEssSup r μ ≤ ENNReal.ofReal θ →
          ∃ (π : Measure (E × E)) (hπ : TauCeti.IsCoupling π μ ν),
            have := @TauCeti.IsCoupling.isFiniteMeasure _ _ _ _ π μ ν
              hirr.isFiniteMeasure_left hπ
            (∀ᵐ x ∂μ, ∫ y, y ∂(condDistrib Prod.snd Prod.fst π x) = x + r x) ∧
              InformationTheory.klDiv π (μ.prod ν) ≤ ENNReal.ofReal C₀) := by
  rw [momentConstraintQualificationHypothesis_def]

end Definitions

/-! ### 2. Directional support lower bound and positive-definite covariance -/

section NonDegenerateGeometry

private lemma exists_support_point_inner_pos {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν_comp : IsCompact (Measure.support ν))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (closure (convexHull ℝ (Measure.support ν))))
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    ∃ y₀ ∈ Measure.support ν, 0 < inner ℝ e (y₀ - x) := by
  rw [hν_comp.convexHull.isClosed.closure_eq] at hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : x + (ε / 2) • e ∈ convexHull ℝ (Measure.support ν) := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hε).le, he, mul_one]
    exact half_lt_self hε
  rw [convexHull_eq] at hmem
  obtain ⟨ι, t, w, z, hw_nonneg, hw_sum, hz_mem, hcomb⟩ := hmem
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hcomb
  have hsum_pos : 0 < ∑ i ∈ t, w i * inner ℝ e (z i - x) := by
    have hlin : ∑ i ∈ t, w i * inner ℝ e (z i - x) =
        inner ℝ e ((∑ i ∈ t, w i • z i) - (∑ i ∈ t, w i) • x) := by
      rw [inner_sub_right, inner_sum, Finset.sum_smul, inner_sum]
      simp_rw [inner_smul_right, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
    rw [hlin, hcomb, hw_sum, one_smul, add_sub_cancel_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    exact half_pos hε
  by_contra! hall
  have hle : ∑ i ∈ t, w i * inner ℝ e (z i - x) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦
      mul_nonpos_of_nonneg_of_nonpos (hw_nonneg i hi) (hall (z i) (hz_mem i hi))
  linarith

private lemma exists_local_directional_bound {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hnd : IsNonDegenerateMarginals μ ν)
    {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Measure.support μ) (he₀ : ‖e₀‖ = 1) :
    ∃ r₁ > 0, ∃ r₂ > 0, ∃ ρ₀ ∈ Set.Ioc (0 : ℝ) 1,
      ∃ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A ∧ ENNReal.ofReal ρ₀ ≤ ν A ∧
        ∀ x ∈ Metric.ball x₀ r₁, ∀ e ∈ Metric.ball e₀ r₂, ∀ y ∈ A,
          ρ₀ ≤ inner ℝ e (y - x) := by
  obtain ⟨y₀, hy₀_supp, hc_pos⟩ :=
    exists_support_point_inner_pos hnd.isCompact_support_right
      (hnd.support_subset_interior_closure_convexHull hx₀) he₀
  set c := inner ℝ e₀ (y₀ - x₀)
  set B := Metric.ball y₀ (c / 2)
  have hB_pos : 0 < ν B :=
    (Measure.mem_support_iff_forall y₀).mp hy₀_supp B (Metric.ball_mem_nhds y₀ (half_pos hc_pos))
  have hB_ne_top : ν B ≠ ⊤ := measure_ne_top ν B
  set η₀ := min (c / 2) (ν B).toReal
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hc_pos) (ENNReal.toReal_pos hB_pos.ne' hB_ne_top)
  set M₀ := ‖y₀‖ + c / 2 + ‖x₀‖ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  set r₁ := η₀ / 4
  set r₂ := min 1 (η₀ / (4 * M₀))
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₂_pos : 0 < r₂ := lt_min zero_lt_one (by positivity)
  set ρ₀ := min (η₀ / 4) 1
  refine ⟨r₁, hr₁_pos, r₂, hr₂_pos, ρ₀, ⟨lt_min (by positivity) zero_lt_one, min_le_right _ _⟩,
    B, Metric.isOpen_ball.measurableSet, ?_, ?_⟩
  · calc ENNReal.ofReal ρ₀ ≤ ENNReal.ofReal (η₀ / 4) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ ≤ ENNReal.ofReal η₀ := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (ν B).toReal := ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ν B := ENNReal.ofReal_toReal hB_ne_top
  · intro x hx e he y hy
    have hy_norm : ‖y - y₀‖ < c / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy
    have hx_norm : ‖x - x₀‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have he_norm : ‖e - e₀‖ < r₂ := by simpa [Metric.mem_ball, dist_eq_norm] using he
    have he_le_two : ‖e‖ ≤ 2 := by
      have h1 : ‖e - e₀‖ ≤ 1 := le_trans he_norm.le (min_le_left _ _)
      calc ‖e‖ = ‖(e - e₀) + e₀‖ := by congr 1; abel
        _ ≤ ‖e - e₀‖ + ‖e₀‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    have hyx₀_le : ‖y - x₀‖ ≤ M₀ := by
      have htri : ‖y - x₀‖ ≤ ‖y - y₀‖ + ‖y₀‖ + ‖x₀‖ := by
        calc ‖y - x₀‖ = ‖(y - y₀) + y₀ - x₀‖ := by congr 1; abel
          _ ≤ ‖(y - y₀) + y₀‖ + ‖x₀‖ := norm_sub_le _ _
          _ ≤ ‖y - y₀‖ + ‖y₀‖ + ‖x₀‖ := by linarith [norm_add_le (y - y₀) y₀]
      dsimp [M₀]; linarith
    have h1 : η₀ ≤ inner ℝ e₀ (y - x₀) := by
      rw [show y - x₀ = (y₀ - x₀) + (y - y₀) by abel, inner_add_right]
      have hcs : |inner ℝ e₀ (y - y₀)| ≤ c / 2 := by
        simpa [he₀] using (abs_real_inner_le_norm e₀ (y - y₀)).trans
          (mul_le_mul_of_nonneg_left hy_norm.le (norm_nonneg _))
      linarith [neg_abs_le (inner ℝ e₀ (y - y₀)), min_le_left (c / 2) (ν B).toReal]
    have h2 : |inner ℝ (e - e₀) (y - x₀)| ≤ η₀ / 4 := by
      calc |inner ℝ (e - e₀) (y - x₀)| ≤ ‖e - e₀‖ * ‖y - x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (η₀ / (4 * M₀)) * M₀ :=
          mul_le_mul (he_norm.le.trans (min_le_right _ _)) hyx₀_le (norm_nonneg _) (by positivity)
        _ = η₀ / 4 := by field_simp [hM₀_pos.ne']
    have h3 : |inner ℝ e (x₀ - x)| ≤ η₀ / 2 := by
      calc |inner ℝ e (x₀ - x)| ≤ ‖e‖ * ‖x₀ - x‖ := abs_real_inner_le_norm _ _
        _ = ‖e‖ * ‖x - x₀‖ := by rw [norm_sub_rev]
        _ ≤ 2 * r₁ := mul_le_mul he_le_two hx_norm.le (norm_nonneg _) zero_le_two
        _ = η₀ / 2 := by dsimp [r₁]; ring
    have hdecomp2 : inner ℝ e (y - x) =
        inner ℝ e₀ (y - x₀) + inner ℝ (e - e₀) (y - x₀) + inner ℝ e (x₀ - x) := by
      have h1' : inner ℝ e (y - x) = inner ℝ e (y - x₀) + inner ℝ e (x₀ - x) := by
        rw [show y - x = (y - x₀) + (x₀ - x) by abel, inner_add_right]
      have h2' : inner ℝ e (y - x₀) = inner ℝ e₀ (y - x₀) + inner ℝ (e - e₀) (y - x₀) := by
        calc inner ℝ e (y - x₀) = inner ℝ (e₀ + (e - e₀)) (y - x₀) := by congr 1; abel
          _ = inner ℝ e₀ (y - x₀) + inner ℝ (e - e₀) (y - x₀) := inner_add_left _ _ _
      linarith
    linarith [neg_abs_le (inner ℝ (e - e₀) (y - x₀)), neg_abs_le (inner ℝ e (x₀ - x)),
      min_le_left (η₀ / 4) 1]

/-- Under `IsNonDegenerateMarginals μ ν` on `EuclideanSpace ℝ (Fin d)`, there exists a uniform
constant `ρ ∈ (0, 1]` such that for every `x ∈ Measure.support μ` and every unit direction `e`,
some measurable set `A` has `ν A ≥ ENNReal.ofReal ρ` and `inner ℝ e (y - x) ≥ ρ` for all
`y ∈ A`. -/
theorem IsNonDegenerateMarginals.exists_directional_support_lower_bound {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hnd : IsNonDegenerateMarginals μ ν) :
    ∃ ρ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ x ∈ Measure.support μ, ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 →
        ∃ A : Set (EuclideanSpace ℝ (Fin d)),
          MeasurableSet A ∧ ENNReal.ofReal ρ ≤ ν A ∧ ∀ y ∈ A, ρ ≤ inner ℝ e (y - x) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set (E × E) := Measure.support μ ×ˢ Metric.sphere (0 : E) 1
  have hK_comp : IsCompact K := hnd.isCompact_support_left.prod (isCompact_sphere 0 1)
  have hloc : ∀ p ∈ K, ∃ U ρ₀ A,
      U ∈ 𝓝 p ∧ ρ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ MeasurableSet A ∧ ENNReal.ofReal ρ₀ ≤ ν A ∧
        ∀ q ∈ U, ∀ y ∈ A, ρ₀ ≤ inner ℝ q.2 (y - q.1) := by
    intro p hp
    have he : ‖p.2‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using hp.2
    obtain ⟨r₁, hr₁, r₂, hr₂, ρ₀, hρ₀, A, hA_meas, hνA, hinner⟩ :=
      exists_local_directional_bound hnd hp.1 he
    exact ⟨Metric.ball p.1 r₁ ×ˢ Metric.ball p.2 r₂, ρ₀, A,
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₂⟩,
      hρ₀, hA_meas, hνA, fun q hq y hy ↦ hinner q.1 hq.1 q.2 hq.2 y hy⟩
  choose U ρFun A_fun hU_nhds hρ_mem hA_meas hνA hinner using hloc
  obtain ⟨t, ht_cover⟩ := hK_comp.elim_nhds_subcover' U hU_nhds
  by_cases ht_ne : t.Nonempty
  · let ρ := t.inf' ht_ne fun p : K ↦ ρFun p.1 p.2
    refine ⟨ρ, ⟨(Finset.lt_inf'_iff _).mpr fun p _ ↦ (hρ_mem p.1 p.2).1, ?_⟩, fun x hx e he ↦ ?_⟩
    · obtain ⟨p₀, hp₀⟩ := ht_ne; exact (Finset.inf'_le _ hp₀).trans (hρ_mem p₀.1 p₀.2).2
    · have hmemK : (x, e) ∈ K := ⟨hx, by simpa [Metric.mem_sphere, dist_zero_right] using he⟩
      obtain ⟨p, hp_mem, hxp⟩ := Set.mem_iUnion₂.mp (ht_cover hmemK)
      have hρ_le : ρ ≤ ρFun p.1 p.2 := Finset.inf'_le _ hp_mem
      exact ⟨A_fun p.1 p.2, hA_meas p.1 p.2, (ENNReal.ofReal_le_ofReal hρ_le).trans (hνA p.1 p.2),
        fun y hy ↦ hρ_le.trans (hinner p.1 p.2 (x, e) hxp y hy)⟩
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, fun x hx e he ↦ ?_⟩
    have hmemK : (x, e) ∈ K := ⟨hx, by simpa [Metric.mem_sphere, dist_zero_right] using he⟩
    obtain ⟨p, hp_mem, _⟩ := Set.mem_iUnion₂.mp (ht_cover hmemK)
    exact False.elim (ht_ne ⟨p, hp_mem⟩)

private lemma integrable_norm_sub_sq_of_compact_support {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν_comp : IsCompact (Measure.support ν)) (m : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ ‖y - m‖ ^ 2) ν := by
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - m‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
  obtain ⟨R, hR⟩ := hν_comp.isBounded.subset_closedBall 0
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((R + ‖m‖) ^ 2) ?_
  filter_upwards [Measure.support_mem_ae] with y hy
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le y m).trans (by linarith)) 2

private lemma integrable_inner_sq_of_compact_support {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν_comp : IsCompact (Measure.support ν)) (e m : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ (inner ℝ e (y - m)) ^ 2) ν := by
  have hdom := (integrable_norm_sub_sq_of_compact_support hν_comp m).const_mul (‖e‖ ^ 2)
  have haes : AEStronglyMeasurable (fun y ↦ (inner ℝ e (y - m)) ^ 2) ν :=
    ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable
  refine hdom.mono' haes (ae_of_all ν fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc (inner ℝ e (y - m)) ^ 2 = |inner ℝ e (y - m)| ^ 2 := (sq_abs _).symm
    _ ≤ (‖e‖ * ‖y - m‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm e (y - m)) 2
    _ = ‖e‖ ^ 2 * ‖y - m‖ ^ 2 := by ring

private lemma continuous_cov_quadForm {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν_comp : IsCompact (Measure.support ν)) (m : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun e : EuclideanSpace ℝ (Fin d) ↦ ∫ y, (inner ℝ e (y - m)) ^ 2 ∂ν) := by
  rw [continuous_iff_continuousAt]
  intro e₀
  refine continuousAt_of_dominated (bound := fun y ↦ (‖e₀‖ + 1) ^ 2 * ‖y - m‖ ^ 2) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun e ↦
      ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds e₀ zero_lt_one] with e he
    refine ae_of_all ν fun y ↦ ?_
    have he_norm : ‖e‖ ≤ ‖e₀‖ + 1 := by
      have h1 : ‖e - e₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using he
      calc ‖e‖ = ‖(e - e₀) + e₀‖ := by abel_nf
        _ ≤ ‖e - e₀‖ + ‖e₀‖ := norm_add_le _ _
        _ ≤ ‖e₀‖ + 1 := by linarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc (inner ℝ e (y - m)) ^ 2 ≤ (‖e‖ * ‖y - m‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm e (y - m)) 2
      _ ≤ ((‖e₀‖ + 1) * ‖y - m‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he_norm (norm_nonneg _)) 2
      _ = (‖e₀‖ + 1) ^ 2 * ‖y - m‖ ^ 2 := by ring
  · exact (integrable_norm_sub_sq_of_compact_support hν_comp m).const_mul ((‖e₀‖ + 1) ^ 2)
  · exact ae_of_all ν fun y ↦ ((continuous_id.inner continuous_const).pow 2).continuousAt

private lemma cov_quadForm_pos_of_unit {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hnd : IsNonDegenerateMarginals μ ν) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    0 < ∫ y, (inner ℝ e (y - ∫ z, z ∂ν)) ^ 2 ∂ν := by
  set mν := ∫ z, z ∂ν
  obtain ⟨x₀, hx₀⟩ := hnd.nonempty_interior_closure_convexHull
  obtain ⟨y₁, hy₁_supp, hy₁_pos⟩ :=
    exists_support_point_inner_pos hnd.isCompact_support_right hx₀ he
  obtain ⟨y₂, hy₂_supp, hy₂_pos⟩ :=
    exists_support_point_inner_pos hnd.isCompact_support_right hx₀ (by simpa using he : ‖-e‖ = 1)
  have hdiff : 0 < inner ℝ e (y₁ - mν) - inner ℝ e (y₂ - mν) := by
    have h1 : inner ℝ e (y₁ - mν) - inner ℝ e (y₂ - mν) =
        inner ℝ e (y₁ - x₀) + inner ℝ (-e) (y₂ - x₀) := by
      rw [← inner_sub_right, show (y₁ - mν) - (y₂ - mν) = (y₁ - x₀) - (y₂ - x₀) by abel,
        inner_sub_right, inner_neg_left]
      ring
    linarith
  obtain ⟨y₀, hy₀_supp, hy₀_ne⟩ : ∃ y₀ ∈ Measure.support ν, inner ℝ e (y₀ - mν) ≠ 0 := by
    by_cases hzero : inner ℝ e (y₁ - mν) = 0
    · exact ⟨y₂, hy₂_supp, by linarith⟩
    · exact ⟨y₁, hy₁_supp, hzero⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (inner ℝ e (y - mν)) ^ 2
  have hf_cont : Continuous f :=
    (continuous_const.inner (continuous_id.sub continuous_const)).pow 2
  set c := f y₀ / 2
  have hc_pos : 0 < c := half_pos (sq_pos_of_ne_zero hy₀_ne)
  set U := {y | c < f y}
  have hopen : IsOpen U := isOpen_lt continuous_const hf_cont
  have hνU_pos : 0 < ν U :=
    (Measure.mem_support_iff_forall y₀).mp hy₀_supp U
      (hopen.mem_nhds (half_lt_self (sq_pos_of_ne_zero hy₀_ne)))
  have hνU_ne_top : ν U ≠ ⊤ := measure_ne_top ν U
  have hf_int : Integrable f ν :=
    integrable_inner_sq_of_compact_support hnd.isCompact_support_right e mν
  have hset : c * (ν U).toReal ≤ ∫ y in U, f y ∂ν := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := hνU_ne_top)) hf_int.integrableOn
      hopen.measurableSet fun y hy ↦ le_of_lt hy
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have hle_univ := setIntegral_le_integral (s := U) hf_int (ae_of_all ν fun y ↦ sq_nonneg _)
  have hpos_prod := mul_pos hc_pos (ENNReal.toReal_pos hνU_pos.ne' hνU_ne_top)
  linarith

/-- Under `IsNonDegenerateMarginals μ ν` on `EuclideanSpace ℝ (Fin d)` with `d ≠ 0`, the infimum
of the covariance quadratic form `∫ y, (inner ℝ e (y - ∫ z, z ∂ν)) ^ 2 ∂ν` over all unit
vectors `‖e‖ = 1` is strictly positive. -/
theorem IsNonDegenerateMarginals.cov_quadForm_pos {d : ℕ} [NeZero d]
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hnd : IsNonDegenerateMarginals μ ν) :
    0 < sInf {r : ℝ | ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      r = ∫ y, (inner ℝ e (y - ∫ z, z ∂ν)) ^ 2 ∂ν} := by
  let E := EuclideanSpace ℝ (Fin d)
  let mν := ∫ z, z ∂ν
  let Φ : E → ℝ := fun e ↦ ∫ y, (inner ℝ e (y - mν)) ^ 2 ∂ν
  let S : Set ℝ := Φ '' Metric.sphere (0 : E) 1
  have hSeq : {r : ℝ | ∃ e : E, ‖e‖ = 1 ∧ r = Φ e} = S := by
    ext r; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    exact ⟨fun ⟨e, he, hr⟩ ↦ ⟨e, he, hr.symm⟩, fun ⟨e, he, hr⟩ ↦ ⟨e, he, hr.symm⟩⟩
  rw [hSeq]
  have hS_comp : IsCompact S :=
    (isCompact_sphere (0 : E) 1).image (continuous_cov_quadForm hnd.isCompact_support_right mν)
  have he0 : EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈ Metric.sphere (0 : E) 1 := by
    simp [PiLp.norm_single]
  obtain ⟨e₀, he₀, hmem⟩ := hS_comp.sInf_mem ⟨Φ (EuclideanSpace.single 0 1), ⟨_, he0, rfl⟩⟩
  rw [← hmem]
  exact cov_quadForm_pos_of_unit hnd (by simpa [Metric.mem_sphere, dist_zero_right] using he₀)

/-- Every unit vector's covariance quadratic form is at least the unit-sphere infimum `λ_ν`. -/
theorem IsNonDegenerateMarginals.sInf_cov_quadForm_le {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (_hnd : IsNonDegenerateMarginals μ ν) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    sInf {r : ℝ | ∃ e' : EuclideanSpace ℝ (Fin d), ‖e'‖ = 1 ∧
        r = ∫ y, (inner ℝ e' (y - ∫ z, z ∂ν)) ^ 2 ∂ν} ≤
      ∫ y, (inner ℝ e (y - ∫ z, z ∂ν)) ^ 2 ∂ν :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ integral_nonneg fun _ ↦ sq_nonneg _⟩ ⟨e, he, rfl⟩

end NonDegenerateGeometry

/-! ### 3. $W_\infty$-stability from strict convex order and counterexample -/

section WInftyStability

private lemma ae_mem_cthickening_of_wassersteinEDist_top_lt {d : ℕ}
    {μ' μ : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hw : TauCeti.wassersteinEDist ⊤ μ' μ < ENNReal.ofReal r) :
    ∀ᵐ x ∂μ', x ∈ Metric.cthickening r (Measure.support μ) := by
  obtain ⟨π, hπ, hπ_norm⟩ := TauCeti.wassersteinEDist_lt_iff.mp hw
  have hess : eLpNormEssSup (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2) π < ENNReal.ofReal r :=
    (eLpNormEssSup_le_eLpNorm_top (μ := π)).trans_lt hπ_norm
  have hle_ess : ∀ᵐ z ∂π, edist z.1 z.2 ≤ ENNReal.ofReal r :=
    (ae_le_eLpNormEssSup (f := fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2) (μ := π)).mono fun _ hz ↦ hz.trans hess.le
  have hsupp : ∀ᵐ z ∂π, z.2 ∈ Measure.support μ :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (by exact Measure.support_mem_ae)
  have hmem_pi : ∀ᵐ z ∂π, z.1 ∈ Metric.cthickening r (Measure.support μ) := by
    filter_upwards [hle_ess, hsupp] with z hz1 hz2
    rw [Metric.mem_cthickening_iff]
    exact (Metric.infEDist_le_edist_of_mem hz2).trans hz1
  have hmeas_compl : MeasurableSet (Metric.cthickening r (Measure.support μ))ᶜ :=
    Metric.isClosed_cthickening.isOpen_compl.measurableSet
  rw [ae_iff]
  change μ' (Metric.cthickening r (Measure.support μ))ᶜ = 0
  rw [← hπ.fst_eq, Measure.fst_apply hmeas_compl]
  exact ae_iff.mp hmem_pi

private lemma integral_sub_integral_le_of_lipschitzWith_one {d : ℕ}
    {μ' μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ]
    (hμ' : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ')
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    {η : ℝ} (hη : 0 < η) (hw : TauCeti.wassersteinEDist ⊤ μ' μ ≤ ENNReal.ofReal η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hlip : LipschitzWith 1 f) :
    ∫ x, f x ∂μ' - ∫ y, f y ∂μ ≤ η := by
  have hfμ' := integrable_of_lipschitzWith_of_integrable_id hμ' hlip
  have hfμ := integrable_of_lipschitzWith_of_integrable_id hμ hlip
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : TauCeti.wassersteinEDist ⊤ μ' μ < ENNReal.ofReal (η + ε) :=
    hw.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨π, hπ, hπ_norm⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hess : eLpNormEssSup (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2) π < ENNReal.ofReal (η + ε) :=
    (eLpNormEssSup_le_eLpNorm_top (μ := π)).trans_lt hπ_norm
  have hae_dist : ∀ᵐ z ∂π, dist z.1 z.2 ≤ η + ε := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun z : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2) (μ := π)] with z hz
    have hle : edist z.1 z.2 ≤ ENNReal.ofReal (η + ε) := hz.trans hess.le
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle
  have hf1 := hπ.integrable_comp_fst hfμ'
  have hf2 := hπ.integrable_comp_snd hfμ
  have hsub : ∫ x, f x ∂μ' - ∫ y, f y ∂μ =
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (f z.1 - f z.2) ∂π := by
    rw [← hπ.integral_comp_fst hlip.continuous.aestronglyMeasurable,
      ← hπ.integral_comp_snd hlip.continuous.aestronglyMeasurable, ← integral_sub hf1 hf2]
  have hint_le : ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (f z.1 - f z.2) ∂π ≤
      ∫ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (η + ε) ∂π := by
    refine integral_mono_ae (hf1.sub hf2) (integrable_const _) ?_
    filter_upwards [hae_dist] with z hz
    calc f z.1 - f z.2 ≤ |f z.1 - f z.2| := le_abs_self _
      _ = dist (f z.1) (f z.2) := (Real.dist_eq _ _).symm
      _ ≤ dist z.1 z.2 := by simpa using hlip.dist_le_mul z.1 z.2
      _ ≤ η + ε := hz
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at hint_le
  rw [hsub]; exact hint_le

private lemma norm_le_of_subgradientOn_of_mem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {u : E → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hlip : ∀ x ∈ C, ∀ y ∈ C, dist (u x) (u y) ≤ K * dist x y)
    {x : E} (hx : x ∈ interior C) {p : E} (hp : ∀ z ∈ C, u x + inner ℝ p (z - x) ≤ u z) :
    ‖p‖ ≤ K := by
  by_cases hp0 : p = 0
  · simpa [hp0] using hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  set t := r / (2 * ‖p‖)
  have ht_pos : 0 < t := by positivity
  set z := x + t • p
  have hdz : dist z x = r / 2 := by
    rw [dist_eq_norm, show z - x = t • p by simp [z], norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]; field_simp [hnorm_pos.ne']
  have hz_ball : z ∈ Metric.ball x r := by rw [Metric.mem_ball, hdz]; exact half_lt_self hr
  have hzC : z ∈ C := interior_subset (hball hz_ball)
  have hsub := hp z hzC
  have hinner : inner ℝ p (z - x) = (r / 2) * ‖p‖ := by
    rw [show z - x = t • p by simp [z], inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [t]; field_simp [hnorm_pos.ne']
  have hdist : u z - u x ≤ K * (r / 2) := by
    calc u z - u x ≤ |u z - u x| := le_abs_self _
      _ = dist (u z) (u x) := (Real.dist_eq _ _).symm
      _ ≤ K * dist z x := hlip z hzC x (interior_subset hx)
      _ = K * (r / 2) := by rw [hdz]
  exact le_of_mul_le_mul_left (by linarith : (r / 2) * ‖p‖ ≤ (r / 2) * K) (half_pos hr)

private lemma convexOn_extension_of_convexOn_subtype {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} [DecidablePred (· ∈ C)]
    (hC : Convex ℝ C) (u : C → ℝ)
    (hu : ∀ x y : C, ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      u ⟨a • (x : E) + b • (y : E), hC x.2 y.2 ha hb hab⟩ ≤ a * u x + b * u y) :
    ConvexOn ℝ C (fun x ↦ if hx : x ∈ C then u ⟨x, hx⟩ else 0) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  change (if h : a • x + b • y ∈ C then u ⟨_, h⟩ else 0) ≤
    a • (if h : x ∈ C then u ⟨_, h⟩ else 0) + b • (if h : y ∈ C then u ⟨_, h⟩ else 0)
  rw [dite_eq_left (hC hx hy ha hb hab), dite_eq_left hx, dite_eq_left hy, smul_eq_mul, smul_eq_mul]
  exact hu ⟨x, hx⟩ ⟨y, hy⟩ a b ha hb hab

private lemma not_affine_of_two_subgradientsOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} [DecidablePred (· ∈ C)]
    (u : C → ℝ) {x y : E} (hx : x ∈ interior C) (hy : y ∈ interior C)
    {p q : E} (hp : ∀ z : C, u ⟨x, interior_subset hx⟩ + inner ℝ p ((z : E) - x) ≤ u z)
    (hq : ∀ z : C, u ⟨y, interior_subset hy⟩ + inner ℝ q ((z : E) - y) ≤ u z)
    (hpq : p ≠ q) :
    ¬ ∃ (L : E →L[ℝ] ℝ) (b : ℝ),
      Set.EqOn (fun z ↦ if hz : z ∈ C then u ⟨z, hz⟩ else 0) (fun z ↦ L z + b) C := by
  rintro ⟨L, b, haff⟩
  have hL_eq : ∀ {w : E} (hw : w ∈ interior C) {r : E},
      (∀ z : C, u ⟨w, interior_subset hw⟩ + inner ℝ r ((z : E) - w) ≤ u z) →
      ∀ v : E, inner ℝ r v = L v := by
    intro w hw r hr v
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    have hdir : ∀ {s : ℝ} (hs : 0 < s) (u' : E), s * ‖u'‖ < δ →
        s * inner ℝ r u' ≤ s * L u' := by
      intro s hs u' hsu'
      have hmem : w + s • u' ∈ C := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.le]; exact hsu'
      have h1 := hr ⟨w + s • u', hmem⟩
      have hw_eq : u ⟨w, interior_subset hw⟩ = L w + b := by
        simpa [interior_subset hw] using haff (interior_subset hw)
      have hmem_eq : u ⟨w + s • u', hmem⟩ = L (w + s • u') + b := by
        simpa [hmem] using haff hmem
      rw [hw_eq, hmem_eq, L.map_add, L.map_smul, smul_eq_mul,
        show (w + s • u') - w = s • u' by simp, inner_smul_right] at h1
      linarith
    set t := δ / (2 * (‖v‖ + 1))
    have ht : 0 < t := by positivity
    have htv : t * ‖v‖ < δ := calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by gcongr; linarith
      _ = δ / 2 := by dsimp [t]; field_simp
      _ < δ := half_lt_self hδ
    have hle1 := le_of_mul_le_mul_left (hdir ht v htv) ht
    have hle2 := le_of_mul_le_mul_left (hdir ht (-v) (by simpa [norm_neg] using htv)) ht
    rw [inner_neg_right, L.map_neg, neg_le_neg_iff] at hle2
    exact le_antisymm hle1 hle2
  exact hpq (ext_inner_left ℝ fun v ↦ by
    rw [real_inner_comm, hL_eq hx hp v, real_inner_comm, hL_eq hy hq v])

/-- Under `IsNonDegenerateMarginals μ ν` on `EuclideanSpace ℝ (Fin d)` with `d ≠ 0`,
`IsStrictConvexOrder μ ν` implies `IsWInftyStableMartingalePair μ ν`. -/
theorem isWInftyStable_of_strictConvexOrder {d : ℕ} [NeZero d]
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnd : IsNonDegenerateMarginals μ ν) (hstr : IsStrictConvexOrder μ ν) :
    IsWInftyStableMartingalePair μ ν := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := closure (convexHull ℝ (Measure.support ν))
  have hC_eq : C = convexHull ℝ (Measure.support ν) :=
    hnd.isCompact_support_right.convexHull.isClosed.closure_eq
  have hC_comp : IsCompact C := by rw [hC_eq]; exact hnd.isCompact_support_right.convexHull
  have hC_conv : Convex ℝ C := hC_eq ▸ convex_convexHull ℝ (Measure.support ν)
  have hC_ne : C.Nonempty := (hnd.nonempty_interior_closure_convexHull).mono interior_subset
  obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hx₀C : x₀ ∈ C := interior_subset (hnd.support_subset_interior_closure_convexHull hx₀)
  obtain ⟨η₁, hη₁, hK₁_sub⟩ :=
    hnd.isCompact_support_left.exists_cthickening_subset_open isOpen_interior
      hnd.support_subset_interior_closure_convexHull
  let K₁ : Set E := Metric.cthickening η₁ (Measure.support μ)
  have hK₁_comp : IsCompact K₁ := hnd.isCompact_support_left.cthickening
  have hK₁_sub_C : K₁ ⊆ C := hK₁_sub.trans interior_subset
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp
  let _ : Nonempty C := ⟨⟨x₀, hx₀C⟩⟩
  let S : Set (C →ᵇ ℝ) := {u : C →ᵇ ℝ |
    (∀ x y : C, ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      u ⟨a • (x : E) + b • (y : E), hC_conv x.2 y.2 ha hb hab⟩ ≤ a * u x + b * u y) ∧
    u ⟨x₀, hx₀C⟩ = 0 ∧
    (∀ x y : C, dist (u x) (u y) ≤ dist x y) ∧
    ∃ x ∈ K₁, ∃ y ∈ K₁, ∃ p q : E, ∃ (hx : x ∈ K₁) (hy : y ∈ K₁),
      (∀ z : C, u ⟨x, hK₁_sub_C hx⟩ + inner ℝ p ((z : E) - x) ≤ u z) ∧
      (∀ z : C, u ⟨y, hK₁_sub_C hy⟩ + inner ℝ q ((z : E) - y) ≤ u z) ∧
      (1 / 2 : ℝ) ≤ ‖p - q‖}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro un v hun hlim
    have hconv_v : ∀ x y : C, ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        v ⟨a • (x : E) + b • (y : E), hC_conv x.2 y.2 ha hb hab⟩ ≤ a * v x + b * v y := by
      intro x y a b ha hb hab
      have h1 := (continuous_eval_const (⟨a • (x : E) + b • (y : E),
        hC_conv x.2 y.2 ha hb hab⟩ : C)).continuousAt.tendsto.comp hlim
      have h2 := (((continuous_const (y := a)).mul (continuous_eval_const x)).add
        ((continuous_const (y := b)).mul (continuous_eval_const y))).continuousAt.tendsto.comp hlim
      exact le_of_tendsto_of_tendsto h1 h2
        (Eventually.of_forall fun n ↦ (hun n).1 x y a b ha hb hab)
    have hx₀_v : v ⟨x₀, hx₀C⟩ = 0 := by
      have h1 : Tendsto (fun n : ℕ ↦ (un n) ⟨x₀, hx₀C⟩) atTop (𝓝 (v ⟨x₀, hx₀C⟩)) :=
        (continuous_eval_const (⟨x₀, hx₀C⟩ : C)).continuousAt.tendsto.comp hlim
      rw [show (fun n : ℕ ↦ (un n) ⟨x₀, hx₀C⟩) = fun _ ↦ 0 from funext fun n ↦ (hun n).2.1] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hlip_v : ∀ x y : C, dist (v x) (v y) ≤ dist x y := fun x y ↦ by
      have h1 :=
        ((continuous_eval_const x).dist (continuous_eval_const y)).continuousAt.tendsto.comp hlim
      exact le_of_tendsto' h1 fun n ↦ (hun n).2.2.1 x y
    choose xn _ yn _ pn qn hxn hyn hp_sub hq_sub hpq using fun n ↦ (hun n).2.2.2
    have hsub_bd : ∀ (n : ℕ) {w : E} (hwK : w ∈ K₁) {r : E},
        (∀ z : C, un n ⟨w, hK₁_sub_C hwK⟩ + inner ℝ r ((z : E) - w) ≤ un n z) → ‖r‖ ≤ 1 := by
      intro n w hwK r hr
      let U : E → ℝ := fun z ↦ if hz : z ∈ C then un n ⟨z, hz⟩ else 0
      refine norm_le_of_subgradientOn_of_mem_interior (C := C) (u := U) zero_le_one
        (fun a ha b hb ↦ ?_) (hK₁_sub hwK) fun z hz ↦ ?_
      · simp only [U, dite_eq_left ha, dite_eq_left hb, one_mul]
        exact (hun n).2.2.1 ⟨a, ha⟩ ⟨b, hb⟩
      · simp only [U, dite_eq_left (hK₁_sub_C hwK), dite_eq_left hz]; exact hr ⟨z, hz⟩
    let Q : Set (E × E × E × E) :=
      K₁ ×ˢ K₁ ×ˢ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
    have hQ_comp : IsCompact Q :=
      hK₁_comp.prod (hK₁_comp.prod ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)))
    have hseq_mem : ∀ n, (xn n, yn n, pn n, qn n) ∈ Q := fun n ↦
      ⟨hxn n, hyn n,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hsub_bd n (hxn n) (hp_sub n),
        by simpa [Metric.mem_closedBall, dist_zero_right] using hsub_bd n (hyn n) (hq_sub n)⟩
    obtain ⟨⟨x, y, p, q⟩, ⟨hxK, hyK, _, _⟩, φ, hφ_mono, hφ_lim⟩ := hQ_comp.isSeqCompact hseq_mem
    have hlim_φ : Tendsto (fun n ↦ un (φ n)) atTop (𝓝 v) := hlim.comp hφ_mono.tendsto_atTop
    have hx_tend : Tendsto (fun n ↦ xn (φ n)) atTop (𝓝 x) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hy_tend : Tendsto (fun n ↦ yn (φ n)) atTop (𝓝 y) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
    have hp_tend : Tendsto (fun n ↦ pn (φ n)) atTop (𝓝 p) :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hφ_lim
    have hq_tend : Tendsto (fun n ↦ qn (φ n)) atTop (𝓝 q) :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hφ_lim
    have heval_tend : ∀ {w : E} (hw : w ∈ C) {wn : ℕ → E} (hwn : ∀ n, wn n ∈ C)
        (ht : Tendsto wn atTop (𝓝 w)),
        Tendsto (fun n ↦ un (φ n) ⟨wn n, hwn n⟩) atTop (𝓝 (v ⟨w, hw⟩)) := by
      intro w hw wn hwn ht
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_φ) (ε / 2) (half_pos hε)
      have hwt : Tendsto (fun n ↦ (⟨wn n, hwn n⟩ : C)) atTop (𝓝 ⟨w, hw⟩) :=
        tendsto_subtype_rng.mpr ht
      obtain ⟨N₂, hN₂⟩ :=
        (Metric.tendsto_atTop.mp (v.continuous.continuousAt.tendsto.comp hwt)) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      calc dist (un (φ n) ⟨wn n, hwn n⟩) (v ⟨w, hw⟩)
          ≤ dist (un (φ n) ⟨wn n, hwn n⟩) (v ⟨wn n, hwn n⟩) +
              dist (v ⟨wn n, hwn n⟩) (v ⟨w, hw⟩) := dist_triangle _ _ _
        _ ≤ dist (un (φ n)) v + dist (v ⟨wn n, hwn n⟩) (v ⟨w, hw⟩) := by
            gcongr; exact BoundedContinuousFunction.dist_coe_le_dist _
        _ < ε / 2 + ε / 2 :=
            add_lt_add (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))
        _ = ε := add_halves ε
    refine ⟨hconv_v, hx₀_v, hlip_v, x, hxK, y, hyK, p, q, hxK, hyK, ?_, ?_, ?_⟩
    · intro z
      have hL := (heval_tend (hK₁_sub_C hxK) (fun n ↦ hK₁_sub_C (hxn (φ n))) hx_tend).add
        (hp_tend.inner ((tendsto_const_nhds (x := (z : E))).sub hx_tend))
      have hR := (continuous_eval_const z).continuousAt.tendsto.comp hlim_φ
      exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ hp_sub (φ n) z)
    · intro z
      have hL := (heval_tend (hK₁_sub_C hyK) (fun n ↦ hK₁_sub_C (hyn (φ n))) hy_tend).add
        (hq_tend.inner ((tendsto_const_nhds (x := (z : E))).sub hy_tend))
      have hR := (continuous_eval_const z).continuousAt.tendsto.comp hlim_φ
      exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ hq_sub (φ n) z)
    · exact ge_of_tendsto' (hp_tend.sub hq_tend).norm fun n ↦ hpq (φ n)
  have hS_comp : IsCompact S := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : ℝ) (Metric.diam C))
      (isCompact_closedBall 0 (Metric.diam C)) S hS_closed ?_ ?_
    · intro u z hu
      rw [Metric.mem_closedBall, ← hu.2.1]
      exact (hu.2.2.1 z ⟨x₀, hx₀C⟩).trans (Metric.dist_le_diam_of_mem hC_comp.isBounded z.2 hx₀C)
    · intro z
      rw [Metric.equicontinuousAt_iff]
      exact fun ε hε ↦ ⟨ε, hε, fun w hzw u ↦ (u.2.2.2.1 z w).trans_lt (by rwa [dist_comm])⟩
  have hS_ne : S.Nonempty := by
    let f₀ : C →ᵇ ℝ :=
      { toFun := fun z ↦ ‖(z : E) - x₀‖
        continuous_toFun := (continuous_subtype_val.sub continuous_const).norm
        map_bounded' := ⟨2 * Metric.diam C, fun a b ↦ by
          calc dist ‖(a : E) - x₀‖ ‖(b : E) - x₀‖ ≤ dist ((a : E) - x₀) ((b : E) - x₀) :=
                abs_norm_sub_norm_le _ _
            _ = dist (a : E) (b : E) := dist_sub_right _ _ _
            _ ≤ Metric.diam C := Metric.dist_le_diam_of_mem hC_comp.isBounded a.2 b.2
            _ ≤ 2 * Metric.diam C := by linarith [Metric.diam_nonneg (s := C)]⟩ }
    let e : E := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
    have he : ‖e‖ = 1 := by dsimp [e]; rw [PiLp.norm_single, norm_one]
    let x₁ := x₀ + (η₁ / 2) • e
    let x₂ := x₀ + (-(η₁ / 2)) • e
    have hxK : ∀ s : ℝ, |s| = η₁ / 2 → x₀ + s • e ∈ K₁ := fun s hs ↦ by
      rw [Metric.mem_cthickening_iff]
      refine (Metric.infEDist_le_edist_of_mem hx₀).trans ?_
      rw [edist_dist, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs, he,
        mul_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hx₁K : x₁ ∈ K₁ := hxK (η₁ / 2) (abs_of_pos (half_pos hη₁))
    have hx₂K : x₂ ∈ K₁ := hxK (-(η₁ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hη₁)])
    have hsub_pt : ∀ (s : ℝ) (v u' : E), s = η₁ / 2 → ‖v‖ = 1 → ‖u'‖ = 1 → inner ℝ u' v = 1 →
        ∀ z : C, ‖(x₀ + s • v) - x₀‖ + inner ℝ u' ((z : E) - (x₀ + s • v)) ≤ ‖(z : E) - x₀‖ := by
      intro s v u' hs hv hu' hue z
      have hnorm : ‖(x₀ + s • v) - x₀‖ = s := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith [half_pos hη₁]), hv,
          mul_one]
      have hinner1 : inner ℝ u' ((x₀ + s • v) - x₀) = s := by
        rw [add_sub_cancel_left, inner_smul_right, hue, mul_one]
      rw [show ‖(x₀ + s • v) - x₀‖ + inner ℝ u' ((z : E) - (x₀ + s • v)) =
          inner ℝ u' ((z : E) - x₀) by
        rw [show (z : E) - x₀ = ((x₀ + s • v) - x₀) + ((z : E) - (x₀ + s • v)) by abel,
          inner_add_right, hnorm, hinner1]]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by rw [hu', one_mul]))
    refine ⟨f₀, ?_, by simp [f₀], ?_, x₁, hx₁K, x₂, hx₂K, e, -e, hx₁K, hx₂K,
      hsub_pt (η₁ / 2) e e rfl he he (by rw [real_inner_self_eq_norm_sq, he, one_pow]), ?_, ?_⟩
    · intro x y a b ha hb hab
      change ‖(a • (x : E) + b • (y : E)) - x₀‖ ≤ a * ‖(x : E) - x₀‖ + b * ‖(y : E) - x₀‖
      rw [show (a • (x : E) + b • (y : E)) - x₀ = a • ((x : E) - x₀) + b • ((y : E) - x₀) by
        calc (a • (x : E) + b • (y : E)) - x₀
            = (a • (x : E) + b • (y : E)) - (a + b) • x₀ := by rw [hab, one_smul]
          _ = a • ((x : E) - x₀) + b • ((y : E) - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel]
      calc ‖a • ((x : E) - x₀) + b • ((y : E) - x₀)‖
          ≤ ‖a • ((x : E) - x₀)‖ + ‖b • ((y : E) - x₀)‖ := norm_add_le _ _
        _ = a * ‖(x : E) - x₀‖ + b * ‖(y : E) - x₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    · intro x y
      change dist ‖(x : E) - x₀‖ ‖(y : E) - x₀‖ ≤ dist (x : E) (y : E)
      exact (abs_norm_sub_norm_le ((x : E) - x₀) ((y : E) - x₀)).trans_eq
        (dist_sub_right (x : E) (y : E) x₀)
    · have h2eq : x₂ = x₀ + (η₁ / 2) • (-e) := by simp [x₂, smul_neg, neg_smul]
      have hnege : ‖-e‖ = 1 := by simp [he]
      intro z; change ‖x₂ - x₀‖ + inner ℝ (-e) ((z : E) - x₂) ≤ ‖(z : E) - x₀‖; rw [h2eq]
      exact hsub_pt (η₁ / 2) (-e) (-e) rfl hnege hnege
        (by rw [real_inner_self_eq_norm_sq, hnege, one_pow]) z
    · rw [sub_neg_eq_add, ← two_smul ℝ e, norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one]
      norm_num
  let ext : (C →ᵇ ℝ) → E → ℝ := fun u z ↦ if hz : z ∈ C then u ⟨z, hz⟩ else 0
  have hext_int : ∀ (u : C →ᵇ ℝ) (ξ : Measure E) [IsProbabilityMeasure ξ],
      Integrable (ext u) ξ := fun u ξ _ ↦ by
    refine (ContinuousOn.integrableOn_compact' hC_comp isClosed_closure.measurableSet
      ?_).integrable_of_forall_notMem_eq_zero fun z hz ↦ by simp [ext, hz]
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun z ↦ by simp [ext, z.2]
  let Φ : (C →ᵇ ℝ) → ℝ := fun u ↦ ∫ y, ext u y ∂ν - ∫ x, ext u x ∂μ
  have hΦ_cont : Continuous Φ := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε / 2, half_pos hε, fun v huv ↦ ?_⟩
    have hdiff_le : ∀ (ξ : Measure E) [IsProbabilityMeasure ξ],
        |∫ x, ext v x ∂ξ - ∫ x, ext u x ∂ξ| ≤ dist v u := fun ξ _ ↦ by
      rw [← integral_sub (hext_int v ξ) (hext_int u ξ)]
      have hbound : ∀ x, ‖ext v x - ext u x‖ ≤ dist v u := fun x ↦ by
        by_cases hx : x ∈ C
        · simp only [ext, dite_eq_left hx, Real.norm_eq_abs, ← Real.dist_eq]
          exact BoundedContinuousFunction.dist_coe_le_dist _
        · simp [ext, hx, dist_nonneg]
      calc |∫ x, (ext v x - ext u x) ∂ξ| = ‖∫ x, (ext v x - ext u x) ∂ξ‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖ext v x - ext u x‖ ∂ξ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, dist v u ∂ξ :=
            integral_mono ((hext_int v ξ).sub (hext_int u ξ)).norm (integrable_const _) hbound
        _ = dist v u := by simp
    have hΦ_eq_sub : Φ v - Φ u =
        (∫ y, ext v y ∂ν - ∫ y, ext u y ∂ν) - (∫ x, ext v x ∂μ - ∫ x, ext u x ∂μ) := by
      dsimp [Φ]; ring
    calc dist (Φ v) (Φ u) = |Φ v - Φ u| := Real.dist_eq _ _
      _ ≤ |∫ y, ext v y ∂ν - ∫ y, ext u y ∂ν| + |∫ x, ext v x ∂μ - ∫ x, ext u x ∂μ| := by
          rw [hΦ_eq_sub]; exact abs_sub _ _
      _ ≤ dist v u + dist v u := add_le_add (hdiff_le ν) (hdiff_le μ)
      _ < ε / 2 + ε / 2 := add_lt_add huv huv
      _ = ε := add_halves ε
  obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont.continuousOn
  have hη₂_pos : 0 < Φ u₀ := by
    obtain ⟨x₁, _, y₁, _, p₁, q₁, hx₁K, hy₁K, hp₁, hq₁, hpq₁⟩ := hu₀S.2.2.2
    have hne : p₁ ≠ q₁ := fun heq ↦ by rw [heq, sub_self, norm_zero] at hpq₁; linarith
    have hnot_aff := not_affine_of_two_subgradientsOn u₀ (hK₁_sub hx₁K) (hK₁_sub hy₁K) hp₁ hq₁ hne
    have hconv_u₀ : ConvexOn ℝ C (ext u₀) :=
      convexOn_extension_of_convexOn_subtype hC_conv u₀ hu₀S.1
    have hlt := hstr.integral_lt hconv_u₀ hnot_aff (hext_int u₀ μ) (hext_int u₀ ν)
    dsimp [Φ]; linarith
  set η₂ := Φ u₀
  set η := min (η₁ / 2) η₂
  have hη_pos : 0 < η := lt_min (half_pos hη₁) hη₂_pos
  refine ⟨η, hη_pos, fun μ' hμ'_prob hμ'_id hmean hw ↦ ?_⟩
  have hμ_ffm := hstr.convexOrder.hasFiniteFirstMoment_left
  have hν_ffm := hstr.convexOrder.hasFiniteFirstMoment_right
  rw [convexOrder_iff_forall_lipschitz]
  refine ⟨hasFiniteFirstMoment_iff.mpr ⟨hμ'_prob, hμ'_id⟩, hν_ffm, fun K f hf_conv hf_lip ↦ ?_⟩
  have hK₁_ae_μ' : ∀ᵐ x ∂μ', x ∈ K₁ := by
    have hw_lt : TauCeti.wassersteinEDist ⊤ μ' μ < ENNReal.ofReal η₁ :=
      hw.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη₁).mpr
        ((min_le_left _ _).trans_lt (half_lt_self hη₁)))
    exact ae_mem_cthickening_of_wassersteinEDist_top_lt hw_lt
  let P_f : Set E := {p : E | ∃ x ∈ K₁, ∀ z ∈ C, f x + inner ℝ p (z - x) ≤ f z}
  obtain ⟨p₀, hp₀_univ⟩ := hf_conv.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x₀)
  have hp₀_sub : ∀ z ∈ C, f x₀ + inner ℝ p₀ (z - x₀) ≤ f z := fun z _ ↦ by
    simpa [real_inner_comm] using hp₀_univ z (Set.mem_univ z)
  have hp₀_mem : p₀ ∈ P_f := ⟨x₀, Metric.self_subset_cthickening _ hx₀, hp₀_sub⟩
  have hP_bd : Bornology.IsBounded P_f := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(K : ℝ), fun p ⟨x, hxK, hp⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_subgradientOn_of_mem_interior (C := C) (u := f) K.coe_nonneg
      (fun a _ b _ ↦ hf_lip.dist_le_mul a b) (hK₁_sub hxK) hp
  set δ := Metric.diam P_f
  have hδ_nonneg : 0 ≤ δ := Metric.diam_nonneg
  by_cases hδ0 : δ = 0
  · have haff_K₁ : ∀ x ∈ K₁, f x = f x₀ + inner ℝ p₀ (x - x₀) := fun x hxK ↦ by
      obtain ⟨qx, hqx_univ⟩ := hf_conv.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
      have hqx_sub : ∀ z ∈ C, f x + inner ℝ qx (z - x) ≤ f z := fun z _ ↦ by
        simpa [real_inner_comm] using hqx_univ z (Set.mem_univ z)
      have hdist_zero : dist qx p₀ = 0 := by
        have hle := Metric.dist_le_diam_of_mem hP_bd ⟨x, hxK, hqx_sub⟩ hp₀_mem
        change dist qx p₀ ≤ δ at hle; rw [hδ0] at hle
        exact le_antisymm hle dist_nonneg
      have h1 := hp₀_sub x (hK₁_sub_C hxK)
      have h2 : f x + inner ℝ p₀ (x₀ - x) ≤ f x₀ := dist_eq_zero.mp hdist_zero ▸ hqx_sub x₀ hx₀C
      rw [show x₀ - x = -(x - x₀) by abel, inner_neg_right] at h2
      linarith
    have hK₁_ae_μ : ∀ᵐ x ∂μ, x ∈ K₁ := by
      filter_upwards [Measure.support_mem_ae] with x hx
      exact Metric.self_subset_cthickening _ hx
    let L : E →L[ℝ] ℝ := innerSL ℝ p₀
    have hf_ae_μ' : f =ᵐ[μ'] fun x ↦ f x₀ + L (x - x₀) :=
      hK₁_ae_μ'.mono fun x hx ↦ by simpa [L, innerSL_apply_apply] using haff_K₁ x hx
    have hf_ae_μ : f =ᵐ[μ] fun x ↦ f x₀ + L (x - x₀) :=
      hK₁_ae_μ.mono fun x hx ↦ by simpa [L, innerSL_apply_apply] using haff_K₁ x hx
    have hL_eq : ∫ x, (f x₀ + L (x - x₀)) ∂μ' = ∫ x, (f x₀ + L (x - x₀)) ∂μ := by
      have hint_L : ∀ (ξ : Measure E) [IsProbabilityMeasure ξ],
          Integrable (id : E → E) ξ →
          ∫ x, (f x₀ + L (x - x₀)) ∂ξ = f x₀ + L ((∫ x, x ∂ξ) - x₀) := fun ξ _ hξ ↦ by
        have hsub : ∫ x, (x - x₀) ∂ξ = (∫ x, x ∂ξ) - x₀ := by
          change ∫ x, (id x - (fun _ ↦ x₀) x) ∂ξ = _
          rw [integral_sub hξ (integrable_const x₀), integral_const, probReal_univ, one_smul]
          rfl
        have hLc : ∫ x, L (x - x₀) ∂ξ = L ((∫ x, x ∂ξ) - x₀) := by
          rw [← hsub]
          exact L.integral_comp_comm (hξ.sub (integrable_const x₀))
        have hadd : ∫ x, (f x₀ + L (x - x₀)) ∂ξ = (∫ _ : E, f x₀ ∂ξ) + ∫ x, L (x - x₀) ∂ξ :=
          integral_add (integrable_const _) (L.integrable_comp (hξ.sub (integrable_const x₀)))
        rw [hadd, integral_const, smul_eq_mul, probReal_univ, one_mul, hLc]
      rw [hint_L μ' hμ'_id, hint_L μ hμ_ffm.integrable_id, hmean]
    calc ∫ x, f x ∂μ' = ∫ x, (f x₀ + L (x - x₀)) ∂μ' := integral_congr_ae hf_ae_μ'
      _ = ∫ x, (f x₀ + L (x - x₀)) ∂μ := hL_eq
      _ = ∫ x, f x ∂μ := (integral_congr_ae hf_ae_μ).symm
      _ ≤ ∫ y, f y ∂ν := hstr.convexOrder.integral_le hf_conv hf_lip.continuous
          (integrable_of_lipschitzWith_of_integrable_id hμ_ffm.integrable_id hf_lip)
          (integrable_of_lipschitzWith_of_integrable_id hν_ffm.integrable_id hf_lip)
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ0)
    let w : E → ℝ := fun x ↦ (f x - f x₀ - inner ℝ p₀ (x - x₀)) / δ
    have hw_cont : Continuous w :=
      ((hf_lip.continuous.sub continuous_const).sub
        (continuous_const.inner (continuous_id.sub continuous_const))).div_const δ
    have hw_conv : ConvexOn ℝ Set.univ w := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hf_ab : f (a • x + b • y) ≤ a * f x + b * f y := by
        simpa [smul_eq_mul] using hf_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hlin : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
        calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
          _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
      have hinner : inner ℝ p₀ ((a • x + b • y) - x₀) =
          a * inner ℝ p₀ (x - x₀) + b * inner ℝ p₀ (y - x₀) := by
        rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
      have hnum : f (a • x + b • y) - f x₀ - inner ℝ p₀ ((a • x + b • y) - x₀) ≤
          a * (f x - f x₀ - inner ℝ p₀ (x - x₀)) + b * (f y - f x₀ - inner ℝ p₀ (y - x₀)) := by
        have : (a + b) * f x₀ = f x₀ := by rw [hab, one_mul]
        linarith
      change w (a • x + b • y) ≤ a * w x + b * w y
      dsimp [w]
      exact (div_le_div_of_nonneg_right hnum hδ_pos.le).trans_eq (by ring)
    let wBar : E → ℝ := fun x ↦ sInf {r : ℝ | ∃ z ∈ C, r = w z + ‖x - z‖}
    have hwBar_set : ∀ x : E,
        {r : ℝ | ∃ y ∈ C, r = w y + ‖x - y‖} = (fun y ↦ w y + ‖x - y‖) '' C := fun x ↦ by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, hr.symm⟩, fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, hr.symm⟩⟩
    have hwBar_att : ∀ x : E, ∃ z ∈ C, wBar x = w z + ‖x - z‖ := fun x ↦ by
      let g : E → ℝ := fun z ↦ w z + ‖x - z‖
      have hg_cont : ContinuousOn g C :=
        (hw_cont.add (continuous_const.sub continuous_id).norm).continuousOn
      obtain ⟨z, hzC, hz_min⟩ := hC_comp.exists_isMinOn hC_ne hg_cont
      have hle : g z ≤ wBar x := by
        change g z ≤ sInf _; rw [hwBar_set x]
        exact le_csInf (hC_ne.image g) fun r ⟨y, hyC, hr⟩ ↦ hr ▸ isMinOn_iff.mp hz_min y hyC
      have hge : wBar x ≤ g z := by
        change sInf _ ≤ g z; rw [hwBar_set x]
        exact csInf_le (hC_comp.image_of_continuousOn hg_cont).bddBelow ⟨z, hzC, rfl⟩
      exact ⟨z, hzC, le_antisymm hge hle⟩
    have hwBar_le_add : ∀ x : E, ∀ z ∈ C, wBar x ≤ w z + ‖x - z‖ := fun x z hzC ↦ by
      change sInf _ ≤ w z + ‖x - z‖; rw [hwBar_set x]
      have hg_cont : ContinuousOn (fun y ↦ w y + ‖x - y‖) C :=
        (hw_cont.add (continuous_const.sub continuous_id).norm).continuousOn
      exact csInf_le (hC_comp.image_of_continuousOn hg_cont).bddBelow ⟨z, hzC, rfl⟩
    have hwBar_le : ∀ z ∈ C, wBar z ≤ w z := fun z hzC ↦ by simpa using hwBar_le_add z z hzC
    have hw_sub : ∀ {x_p q : E}, (∀ z ∈ C, f x_p + inner ℝ q (z - x_p) ≤ f z) →
        ∀ z ∈ C, w x_p + inner ℝ ((1 / δ) • (q - p₀)) (z - x_p) ≤ w z := by
      intro x_p q hq_sub z hzC
      have hfz := hq_sub z hzC
      have hinner_diff : inner ℝ ((1 / δ) • (q - p₀)) (z - x_p) =
          (inner ℝ q (z - x_p) - inner ℝ p₀ (z - x_p)) / δ := by
        rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_left]; ring
      have hinner_p0 : inner ℝ p₀ (z - x₀) = inner ℝ p₀ (x_p - x₀) + inner ℝ p₀ (z - x_p) := by
        rw [show z - x₀ = (x_p - x₀) + (z - x_p) by abel, inner_add_right]
      dsimp [w]; rw [hinner_diff, hinner_p0, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hδ_pos.le
    have hq_unit : ∀ q ∈ P_f, ‖(1 / δ) • (q - p₀)‖ ≤ 1 := fun q hq_mem ↦ by
      rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hδ_pos).le, one_div,
        inv_mul_le_iff₀ hδ_pos, mul_one]
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hP_bd hq_mem hp₀_mem
    have hwBar_eq_K₁ : ∀ x ∈ K₁, wBar x = w x := fun x hxK ↦ by
      refine le_antisymm (hwBar_le x (hK₁_sub_C hxK)) ?_
      obtain ⟨qx, hqx_univ⟩ := hf_conv.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
      have hqx_sub : ∀ z ∈ C, f x + inner ℝ qx (z - x) ≤ f z := fun z _ ↦ by
        simpa [real_inner_comm] using hqx_univ z (Set.mem_univ z)
      have hq_norm := hq_unit qx ⟨x, hxK, hqx_sub⟩
      obtain ⟨z, hzC, hz_eq⟩ := hwBar_att x
      rw [hz_eq]
      have hlin_sub := hw_sub hqx_sub z hzC
      have h1 : |inner ℝ ((1 / δ) • (qx - p₀)) (z - x)| ≤ ‖x - z‖ := by
        calc |inner ℝ ((1 / δ) • (qx - p₀)) (z - x)|
            ≤ ‖(1 / δ) • (qx - p₀)‖ * ‖z - x‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖z - x‖ := mul_le_mul_of_nonneg_right hq_norm (norm_nonneg _)
          _ = ‖x - z‖ := by rw [one_mul, norm_sub_rev]
      linarith [neg_abs_le (inner ℝ ((1 / δ) • (qx - p₀)) (z - x))]
    have hwBar_lip : LipschitzWith 1 wBar := by
      refine LipschitzWith.of_le_add_mul 1 fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul]
      obtain ⟨z, hzC, hzy⟩ := hwBar_att y
      have htri : ‖x - z‖ ≤ ‖y - z‖ + dist x y := by
        rw [dist_eq_norm]
        have h1 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
        linarith
      linarith [hwBar_le_add x z hzC, hzy]
    have hwBar_conv : ∀ x y : C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        wBar (a • (x : E) + b • (y : E)) ≤ a * wBar x + b * wBar y := by
      intro x y a b ha hb hab
      obtain ⟨zx, hzxC, hzx⟩ := hwBar_att x
      obtain ⟨zy, hzyC, hzy⟩ := hwBar_att y
      have hwc' : w (a • zx + b • zy) ≤ a * w zx + b * w zy := by
        simpa [smul_eq_mul] using hw_conv.2 (Set.mem_univ zx) (Set.mem_univ zy) ha hb hab
      have hnorm : ‖(a • (x : E) + b • (y : E)) - (a • zx + b • zy)‖ ≤
          a * ‖(x : E) - zx‖ + b * ‖(y : E) - zy‖ := by
        rw [show (a • (x : E) + b • (y : E)) - (a • zx + b • zy) =
            a • ((x : E) - zx) + b • ((y : E) - zy) by rw [smul_sub, smul_sub]; abel]
        calc ‖a • ((x : E) - zx) + b • ((y : E) - zy)‖
            ≤ ‖a • ((x : E) - zx)‖ + ‖b • ((y : E) - zy)‖ := norm_add_le _ _
          _ = a * ‖(x : E) - zx‖ + b * ‖(y : E) - zy‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h1 := hwBar_le_add (a • (x : E) + b • (y : E)) (a • zx + b • zy)
        (hC_conv hzxC hzyC ha hb hab)
      rw [hzx, hzy]; linarith
    have hdiam_pair : ∃ q₁ q₂ : P_f, (1 / 2 : ℝ) * δ < dist (q₁ : E) q₂ := by
      by_contra! hle
      have hdiam_le : δ ≤ (1 / 2 : ℝ) * δ :=
        Metric.diam_le_of_forall_dist_le (mul_nonneg (by norm_num) hδ_pos.le)
          fun a ha b hb ↦ hle ⟨a, ha⟩ ⟨b, hb⟩
      linarith
    obtain ⟨⟨q₁, x₁, hx₁K, hq₁_sub⟩, ⟨q₂, x₂, hx₂K, hq₂_sub⟩, hdist_q⟩ := hdiam_pair
    let wHat_fn : E → ℝ := fun x ↦ wBar x - wBar x₀
    let wHat : C →ᵇ ℝ :=
      { toFun := fun z ↦ wHat_fn z
        continuous_toFun := (hwBar_lip.continuous.sub continuous_const).comp continuous_subtype_val
        map_bounded' := ⟨Metric.diam C, fun a b ↦ by
          calc dist (wHat_fn a) (wHat_fn b) = dist (wBar a) (wBar b) := dist_sub_right _ _ _
            _ ≤ dist (a : E) (b : E) := by simpa using hwBar_lip.dist_le_mul (a : E) (b : E)
            _ ≤ Metric.diam C := Metric.dist_le_diam_of_mem hC_comp.isBounded a.2 b.2⟩ }
    have hwHat_mem_S : wHat ∈ S := by
      have hsub_wHat : ∀ {x_p : E} (hx_p : x_p ∈ K₁) {q : E},
          q ∈ P_f → (∀ z ∈ C, f x_p + inner ℝ q (z - x_p) ≤ f z) →
          ∀ z : C, wHat ⟨x_p, hK₁_sub_C hx_p⟩ +
            inner ℝ ((1 / δ) • (q - p₀)) ((z : E) - x_p) ≤ wHat z := by
        intro x_p hx_p q hq_mem hq_sub z
        have hq_norm := hq_unit q hq_mem
        obtain ⟨u_z, hu_zC, hu_zeq⟩ := hwBar_att z
        have hlin_w := hw_sub hq_sub u_z hu_zC
        have hsplit : inner ℝ ((1 / δ) • (q - p₀)) ((z : E) - x_p) =
            inner ℝ ((1 / δ) • (q - p₀)) (u_z - x_p) +
              inner ℝ ((1 / δ) • (q - p₀)) ((z : E) - u_z) := by
          rw [show (z : E) - x_p = (u_z - x_p) + ((z : E) - u_z) by abel, inner_add_right]
        have hcs : inner ℝ ((1 / δ) • (q - p₀)) ((z : E) - u_z) ≤ ‖(z : E) - u_z‖ :=
          (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_right hq_norm (norm_nonneg _)).trans_eq (one_mul _)))
        change wBar x_p - wBar x₀ + inner ℝ ((1 / δ) • (q - p₀)) ((z : E) - x_p) ≤
          wBar z - wBar x₀
        rw [hwBar_eq_K₁ x_p hx_p, hu_zeq, hsplit]; linarith
      refine ⟨fun x y a b ha hb hab ↦ ?_, by simp [wHat, wHat_fn], fun x y ↦ ?_,
        x₁, hx₁K, x₂, hx₂K, (1 / δ) • (q₁ - p₀), (1 / δ) • (q₂ - p₀), hx₁K, hx₂K,
        hsub_wHat hx₁K ⟨x₁, hx₁K, hq₁_sub⟩ hq₁_sub,
        hsub_wHat hx₂K ⟨x₂, hx₂K, hq₂_sub⟩ hq₂_sub, ?_⟩
      · change wBar (a • (x : E) + b • (y : E)) - wBar x₀ ≤
          a * (wBar x - wBar x₀) + b * (wBar y - wBar x₀)
        have h := hwBar_conv x y a b ha hb hab
        have hconst : (a + b) * wBar x₀ = wBar x₀ := by rw [hab, one_mul]
        linarith
      · change dist (wBar x - wBar x₀) (wBar y - wBar x₀) ≤ dist (x : E) (y : E)
        rw [dist_sub_right]
        simpa using hwBar_lip.dist_le_mul (x : E) (y : E)
      · rw [show (1 / δ) • (q₁ - p₀) - (1 / δ) • (q₂ - p₀) = (1 / δ) • (q₁ - q₂) by
            rw [← smul_sub]; congr 1; abel,
          norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hδ_pos).le, one_div_mul_eq_div,
          le_div_iff₀ hδ_pos]
        rw [dist_eq_norm] at hdist_q; exact hdist_q.le
    have hη₂_le : η₂ ≤ Φ wHat := isMinOn_iff.mp hu₀_min wHat hwHat_mem_S
    have hC_ae_μ : ∀ᵐ x ∂μ, x ∈ C := by
      filter_upwards [Measure.support_mem_ae] with x hx
      exact interior_subset (hnd.support_subset_interior_closure_convexHull hx)
    have hC_ae_ν : ∀ᵐ y ∂ν, y ∈ C := by
      filter_upwards [Measure.support_mem_ae] with y hy
      exact subset_closure (subset_convexHull ℝ (Measure.support ν) hy)
    have hw_int : ∀ (ξ : Measure E) [IsProbabilityMeasure ξ],
        Integrable (id : E → E) ξ → Integrable w ξ := fun ξ _ hξ ↦
      (((integrable_of_lipschitzWith_of_integrable_id hξ hf_lip).sub (integrable_const _)).sub
        ((innerSL ℝ p₀).integrable_comp (hξ.sub (integrable_const x₀)))).div_const δ
    have hwBar_int : ∀ (ξ : Measure E) [IsProbabilityMeasure ξ],
        Integrable (id : E → E) ξ → Integrable wBar ξ :=
      fun ξ _ hξ ↦ integrable_of_lipschitzWith_of_integrable_id hξ hwBar_lip
    have hΦ_eq : Φ wHat = ∫ y, wBar y ∂ν - ∫ x, wBar x ∂μ := by
      have h_ext_ae : ∀ (ξ : Measure E) [IsProbabilityMeasure ξ],
          Integrable (id : E → E) ξ → (∀ᵐ z ∂ξ, z ∈ C) →
          ∫ z, ext wHat z ∂ξ = ∫ z, wBar z ∂ξ - wBar x₀ := fun ξ _ hξ hC_ae ↦ by
        have hae : ext wHat =ᵐ[ξ] fun z ↦ wBar z - wBar x₀ :=
          hC_ae.mono fun z hz ↦ by simp [ext, hz, wHat, wHat_fn]
        rw [integral_congr_ae hae, integral_sub (hwBar_int ξ hξ) (integrable_const _),
          integral_const, smul_eq_mul, probReal_univ, one_mul]
      dsimp [Φ]
      rw [h_ext_ae ν hν_ffm.integrable_id hC_ae_ν, h_ext_ae μ hμ_ffm.integrable_id hC_ae_μ]
      ring
    have h1 : ∫ x, w x ∂μ' = ∫ x, wBar x ∂μ' :=
      integral_congr_ae (hK₁_ae_μ'.mono fun x hx ↦ (hwBar_eq_K₁ x hx).symm)
    have h2 : ∫ x, wBar x ∂μ' ≤ ∫ x, wBar x ∂μ + η := by
      have := integral_sub_integral_le_of_lipschitzWith_one hμ'_id hμ_ffm.integrable_id
        hη_pos hw hwBar_lip
      linarith
    have h3 : ∫ x, wBar x ∂μ + η ≤ ∫ y, wBar y ∂ν := by
      have := min_le_right (η₁ / 2) η₂; linarith [hη₂_le, hΦ_eq]
    have h4 : ∫ y, wBar y ∂ν ≤ ∫ y, w y ∂ν :=
      integral_mono_ae (hwBar_int ν hν_ffm.integrable_id) (hw_int ν hν_ffm.integrable_id)
        (hC_ae_ν.mono fun y hy ↦ hwBar_le y hy)
    have hw_le : ∫ x, w x ∂μ' ≤ ∫ y, w y ∂ν := h1.trans_le (h2.trans (h3.trans h4))
    have hint_w : ∀ (ξ : Measure E) [IsProbabilityMeasure ξ],
        Integrable (id : E → E) ξ →
        ∫ x, w x ∂ξ = (∫ x, f x ∂ξ - f x₀ - inner ℝ p₀ ((∫ x, x ∂ξ) - x₀)) / δ :=
      fun ξ _ hξ ↦ by
        have hfξ := integrable_of_lipschitzWith_of_integrable_id hξ hf_lip
        have hsub_int : Integrable (fun x : E ↦ x - x₀) ξ := hξ.sub (integrable_const x₀)
        have hin := (innerSL ℝ p₀).integrable_comp hsub_int
        have hsub : ∫ x, (x - x₀) ∂ξ = (∫ x, x ∂ξ) - x₀ := by
          change ∫ x, (id x - (fun _ ↦ x₀) x) ∂ξ = _
          rw [integral_sub hξ (integrable_const x₀), integral_const, probReal_univ, one_smul]
          rfl
        have hlin : ∫ x, inner ℝ p₀ (x - x₀) ∂ξ = inner ℝ p₀ ((∫ x, x ∂ξ) - x₀) := by
          rw [← hsub]; exact (innerSL ℝ p₀).integral_comp_comm hsub_int
        have hsub1 : ∫ x, (f x - f x₀) ∂ξ = ∫ x, f x ∂ξ - f x₀ := by
          simpa [integral_const, probReal_univ] using integral_sub hfξ (integrable_const (f x₀))
        have hsub2 : ∫ x, (f x - f x₀ - inner ℝ p₀ (x - x₀)) ∂ξ =
            (∫ x, (f x - f x₀) ∂ξ) - ∫ x, inner ℝ p₀ (x - x₀) ∂ξ :=
          integral_sub (hfξ.sub (integrable_const _)) hin
        change (∫ x, (f x - f x₀ - inner ℝ p₀ (x - x₀)) / δ ∂ξ) = _
        rw [integral_div, hsub2, hsub1, hlin]
    rw [hint_w μ' hμ'_id, hint_w ν hν_ffm.integrable_id,
      hmean.trans hstr.convexOrder.integral_id_eq, div_le_div_iff_of_pos_right hδ_pos] at hw_le
    linarith

private lemma support_add_smul_dirac_pair {E : Type*} [TopologicalSpace E] [T1Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {x y : E} {a b : ℝ≥0∞}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (a • Measure.dirac x + b • Measure.dirac y).support = {x, y} := by
  ext z
  rw [Measure.support_add, Set.mem_union, Measure.mem_support_iff_forall,
    Measure.mem_support_iff_forall]
  have hdir : ∀ (c : ℝ≥0∞) (w : E), c ≠ 0 →
      ((∀ U ∈ 𝓝 z, 0 < (c • Measure.dirac w) U) ↔ z = w) := by
    intro c w hc0
    refine ⟨fun h ↦ by_contra fun hne ↦ ?_, ?_⟩
    · have hopen : IsOpen ({w}ᶜ : Set E) := isClosed_singleton.isOpen_compl
      have h0 := h {w}ᶜ (hopen.mem_nhds hne)
      simp [Measure.dirac_apply' _ hopen.measurableSet] at h0
    · rintro rfl U hU
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_of_mem_nhds hU), mul_one]
      exact pos_iff_ne_zero.mpr hc0
  rw [hdir a x ha0, hdir b y hb0]
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Counterexample showing that without `IsNonDegenerateMarginals`, strict convex order does not
imply irreducibility: on `EuclideanSpace ℝ (Fin 1)`, `μ = 1/2 • δ₀ + 1/2 • δ₁` and
`ν = 3/4 • δ₀ + 1/4 • δ₂` satisfy `IsStrictConvexOrder μ ν`, yet `¬ IsIrreducibleMartingalePair μ ν`
and `¬ IsNonDegenerateMarginals μ ν`. -/
theorem exists_strictConvexOrder_not_isIrreducibleMartingalePair :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        IsStrictConvexOrder μ ν ∧ ¬ IsIrreducibleMartingalePair μ ν ∧
        ¬ IsNonDegenerateMarginals μ ν := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let v₀ : E := 0
  let v₁ : E := e₀
  let v₂ : E := (2 : ℝ) • e₀
  let μ : Measure E := ENNReal.ofReal (1 / 2) • Measure.dirac v₀ +
    ENNReal.ofReal (1 / 2) • Measure.dirac v₁
  let ν : Measure E := ENNReal.ofReal (3 / 4) • Measure.dirac v₀ +
    ENNReal.ofReal (1 / 4) • Measure.dirac v₂
  have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [PiLp.norm_single, norm_one]
  have he₀_v₁ : inner ℝ e₀ v₁ = 1 := by
    dsimp [v₁]; rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₀_v₂ : inner ℝ e₀ v₂ = 2 := by
    dsimp [v₂]; rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
  have hv01 : v₀ ≠ v₁ := fun h ↦ by
    have := congrArg (inner ℝ e₀) h; rw [inner_zero_right, he₀_v₁] at this; norm_num at this
  have hv02 : v₀ ≠ v₂ := fun h ↦ by
    have := congrArg (inner ℝ e₀) h; rw [inner_zero_right, he₀_v₂] at this; norm_num at this
  have hprob_pair : ∀ (a b : ℝ) (x y : E), 0 ≤ a → 0 ≤ b → a + b = 1 →
      IsProbabilityMeasure (ENNReal.ofReal a • Measure.dirac x +
        ENNReal.ofReal b • Measure.dirac y) := fun a b x y ha hb hab ↦ ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  have hμ_prob : IsProbabilityMeasure μ := hprob_pair (1 / 2) (1 / 2) v₀ v₁ (by norm_num)
    (by norm_num) (by norm_num)
  have hν_prob : IsProbabilityMeasure ν := hprob_pair (3 / 4) (1 / 4) v₀ v₂ (by norm_num)
    (by norm_num) (by norm_num)
  have hint_id_pair : ∀ (a b : ℝ) (x y : E), Integrable (id : E → E)
      (ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) := fun a b x y ↦
    ((integrable_dirac (f := id) (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (f := id) (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hint_pair : ∀ (a b : ℝ) (x y : E) (f : E → ℝ), 0 ≤ a → 0 ≤ b →
      ∫ z, f z ∂(ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) =
        a * f x + b * f y := fun a b x y f ha hb ↦ by
    rw [integral_add_measure
        ((integrable_dirac (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  have hint_eq_μ : ∀ (f : E → ℝ), ∫ x, f x ∂μ = (1 / 2 : ℝ) * f v₀ + (1 / 2 : ℝ) * f v₁ :=
    fun f ↦ hint_pair (1 / 2) (1 / 2) v₀ v₁ f (by norm_num) (by norm_num)
  have hint_eq_ν : ∀ (f : E → ℝ), ∫ y, f y ∂ν = (3 / 4 : ℝ) * f v₀ + (1 / 4 : ℝ) * f v₂ :=
    fun f ↦ hint_pair (3 / 4) (1 / 4) v₀ v₂ f (by norm_num) (by norm_num)
  have hv₁_mid : v₁ = (1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₂ := by
    dsimp [v₀, v₁, v₂]; rw [smul_zero, zero_add, smul_smul]; norm_num
  have hsupp_ν : Measure.support ν = {v₀, v₂} :=
    support_add_smul_dirac_pair (by simp) (by simp)
  have hsupp_μ : Measure.support μ = {v₀, v₁} :=
    support_add_smul_dirac_pair (by simp) (by simp)
  have hC_eq : closure (convexHull ℝ (Measure.support ν)) = segment ℝ v₀ v₂ := by
    rw [hsupp_ν, convexHull_pair, (TauCeti.isCompact_segment ℝ v₀ v₂).isClosed.closure_eq]
  have hco : ConvexOrder μ ν := by
    rw [convexOrder_iff]
    refine ⟨hasFiniteFirstMoment_iff.mpr ⟨hμ_prob, hint_id_pair _ _ _ _⟩,
      hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hint_id_pair _ _ _ _⟩, fun f hf _ _ _ ↦ ?_⟩
    rw [hint_eq_μ, hint_eq_ν]
    have hmid := hf.2 (Set.mem_univ v₀) (Set.mem_univ v₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hv₁_mid, smul_eq_mul, smul_eq_mul] at hmid
    linarith
  have hstr : IsStrictConvexOrder μ ν := by
    rw [isStrictConvexOrder_iff]
    refine ⟨hco, fun u hu hnot_aff _ _ ↦ ?_⟩
    rw [hC_eq] at hu hnot_aff
    have hu_le : ∫ x, u x ∂μ ≤ ∫ y, u y ∂ν := by
      rw [hint_eq_μ, hint_eq_ν]
      have hmid := hu.2 (left_mem_segment ℝ v₀ v₂) (right_mem_segment ℝ v₀ v₂)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [← hv₁_mid, smul_eq_mul, smul_eq_mul] at hmid
      linarith
    refine lt_of_le_of_ne hu_le fun heq ↦ hnot_aff ?_
    rw [hint_eq_μ, hint_eq_ν] at heq
    have hmid_eq : u v₁ = (1 / 2 : ℝ) * u v₀ + (1 / 2 : ℝ) * u v₂ := by linarith
    let L : E →L[ℝ] ℝ := ((u v₂ - u v₀) / 2) • innerSL ℝ e₀
    refine ⟨L, u v₀, fun z hz ↦ ?_⟩
    rw [segment_eq_image] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • v₀ + s • v₂ ∈ segment ℝ v₀ v₂ :=
      fun s hs ↦ by rw [segment_eq_image]; exact ⟨s, hs, rfl⟩
    let g : ℝ → ℝ := fun s ↦ u ((1 - s) • v₀ + s • v₂) - u v₀ - s * (u v₂ - u v₀)
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = 0 := by simp [g]
    have hg_half : g (1 / 2) = 0 := by
      have hv : (1 - (1 / 2 : ℝ)) • v₀ + (1 / 2 : ℝ) • v₂ = v₁ := by rw [hv₁_mid]; norm_num
      dsimp [g]; rw [hv, hmid_eq]; ring
    have hg_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s ≤ 0 := fun s hs ↦ by
      have hconv := hu.2 (left_mem_segment ℝ v₀ v₂) (right_mem_segment ℝ v₀ v₂)
        (sub_nonneg.mpr hs.2) hs.1 (by ring)
      rw [smul_eq_mul, smul_eq_mul] at hconv
      dsimp [g]; linarith
    have hg_comb : ∀ {s₁ s₂ α β : ℝ}, s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 →
        0 ≤ α → 0 ≤ β → α + β = 1 → α * s₁ + β * s₂ = 1 / 2 → 0 ≤ α * g s₁ + β * g s₂ := by
      intro s₁ s₂ α β hs₁ hs₂ hα hβ hαβ hcomb_t
      have hcomb_pt : α • ((1 - s₁) • v₀ + s₁ • v₂) + β • ((1 - s₂) • v₀ + s₂ • v₂) =
          (1 - (1 / 2 : ℝ)) • v₀ + (1 / 2 : ℝ) • v₂ := by
        have h0 : v₀ = 0 := rfl
        simp only [h0, smul_zero, zero_add, smul_smul, ← add_smul]; rw [hcomb_t]
      have hconv := hu.2 (hpt s₁ hs₁) (hpt s₂ hs₂) hα hβ hαβ
      rw [hcomb_pt, smul_eq_mul, smul_eq_mul] at hconv
      dsimp [g] at hg_half ⊢
      have hid : α * (u ((1 - s₁) • v₀ + s₁ • v₂) - u v₀ - s₁ * (u v₂ - u v₀)) +
          β * (u ((1 - s₂) • v₀ + s₂ • v₂) - u v₀ - s₂ * (u v₂ - u v₀)) =
          (α * u ((1 - s₁) • v₀ + s₁ • v₂) + β * u ((1 - s₂) • v₀ + s₂ • v₂)) -
            (α + β) * u v₀ - (α * s₁ + β * s₂) * (u v₂ - u v₀) := by ring
      rw [hid, hαβ, one_mul, hcomb_t]; linarith
    have hg_eq : g t = 0 := by
      rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
      · have hpos : 0 < 1 - t := by linarith
        have hle0 := hg_comb ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩
          (by positivity : 0 ≤ (1 / 2 : ℝ) / (1 - t)) (div_nonneg (sub_nonneg.mpr hlt.le) hpos.le)
          (by rw [← add_div, show (1 / 2 : ℝ) + (1 / 2 - t) = 1 - t by ring, div_self hpos.ne'])
          (by rw [div_mul_eq_mul_div, mul_one, ← add_div,
            show (1 / 2 : ℝ) * t + (1 / 2 - t) = (1 - t) * (1 / 2) by ring,
            mul_div_cancel_left₀ _ hpos.ne'])
        rw [hg1, mul_zero, add_zero] at hle0
        exact le_antisymm (hg_le t ⟨ht0, ht1⟩)
          (nonneg_of_mul_nonneg_right hle0 (by positivity : 0 < (1 / 2 : ℝ) / (1 - t)))
      · exact hg_half
      · have ht_pos : 0 < t := by linarith
        have hle0 := hg_comb ⟨ht0, ht1⟩ ⟨le_rfl, zero_le_one⟩ (by positivity : 0 ≤ 1 / (2 * t))
          (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) (add_sub_cancel _ _)
          (by rw [mul_zero, add_zero]; calc 1 / (2 * t) * t = (1 / 2) * (t / t) := by ring
            _ = 1 / 2 := by rw [div_self ht_pos.ne', mul_one])
        rw [hg0, mul_zero, add_zero] at hle0
        exact le_antisymm (hg_le t ⟨ht0, ht1⟩)
          (nonneg_of_mul_nonneg_right hle0 (by positivity : 0 < 1 / (2 * t)))
    have hLz : L ((1 - t) • v₀ + t • v₂) = t * (u v₂ - u v₀) := by
      have h0 : v₀ = 0 := rfl
      simp only [L, h0, smul_zero, zero_add, smul_apply, innerSL_apply_apply,
        inner_smul_right, smul_eq_mul, he₀_v₂]
      ring
    dsimp [g] at hg_eq
    change u ((1 - t) • v₀ + t • v₂) = L ((1 - t) • v₀ + t • v₂) + u v₀
    rw [hLz]; linarith
  have hnot_irr : ¬ IsIrreducibleMartingalePair μ ν := by
    intro ⟨π, hπ, hae⟩
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    have hv₀_pos : μ {v₀} ≠ 0 := by
      simp [μ, Measure.dirac_apply' _ (measurableSet_singleton v₀), hv01]
    have hae_v₀ : ∀ {P : E → Prop}, (∀ᵐ x ∂μ, P x) → P v₀ := fun hP ↦ by
      by_contra hnot
      exact hv₀_pos (measure_mono_null (fun x hx ↦ by rwa [Set.mem_singleton_iff.mp hx])
        (ae_iff.mp hP))
    have hcond_v₀ := hae_v₀ hae
    have hint_v₀ : ∫ y, y ∂(condDistrib Prod.snd Prod.fst π v₀) = v₀ :=
      @hae_v₀ (fun x ↦ ∫ y, y ∂(condDistrib Prod.snd Prod.fst π x) = x) <| by
        filter_upwards [hπ.ae_integral_condKernel_eq, hπ.isCoupling.condDistrib_ae_eq_condKernel]
          with x hx1 hx2
        rw [hx2, hx1]
    let κ₀ := condDistrib Prod.snd Prod.fst π v₀
    have hν_compl : ν {v₀, v₂}ᶜ = 0 := by simp [ν]
    have hκ₀_eq : ∀ᵐ y ∂κ₀, y = v₀ ∨ y = v₂ := by
      rw [ae_iff]; convert hcond_v₀.1 hν_compl using 2; ext y; simp
    have hv₂_zero : κ₀ {v₂} = 0 := by
      have hint_pair : ∫ y, y ∂κ₀ = (κ₀ {v₀}).toReal • v₀ + (κ₀ {v₂}).toReal • v₂ := by
        have hae_ind : (fun y : E ↦ y) =ᵐ[κ₀]
            fun y ↦ Set.indicator {v₀} (fun _ ↦ v₀) y + Set.indicator {v₂} (fun _ ↦ v₂) y :=
          hκ₀_eq.mono fun y hy ↦ by
            rcases hy with rfl | rfl <;> simp [hv02, hv02.symm]
        rw [integral_congr_ae hae_ind, integral_add
          ((integrable_const v₀).indicator (measurableSet_singleton v₀))
          ((integrable_const v₂).indicator (measurableSet_singleton v₂)),
          integral_indicator (measurableSet_singleton v₀),
          integral_indicator (measurableSet_singleton v₂),
          setIntegral_const, setIntegral_const, measureReal_def, measureReal_def]
      rw [hint_pair, show v₀ = 0 from rfl, smul_zero, zero_add] at hint_v₀
      have hcoord := congrArg (inner ℝ e₀) hint_v₀
      rw [inner_smul_right, inner_zero_right, he₀_v₂] at hcoord
      exact (ENNReal.toReal_eq_zero_iff (κ₀ {v₂})).mp (by linarith) |>.resolve_right
        (measure_ne_top κ₀ {v₂})
    exact (by simp [ν, Measure.dirac_apply' _ (measurableSet_singleton v₂), hv02.symm] :
      ν {v₂} ≠ 0) (hcond_v₀.2 hv₂_zero)
  have hnot_nd : ¬ IsNonDegenerateMarginals μ ν := by
    intro hnd
    have hv₀_int : v₀ ∈ interior (segment ℝ v₀ v₂) := by
      rw [← hC_eq]
      exact hnd.support_subset_interior_closure_convexHull
        (by rw [hsupp_μ]; exact Set.mem_insert v₀ {v₁})
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v₀ hv₀_int
    let x_neg : E := (-(ε / 2)) • e₀
    have hx_ball : x_neg ∈ Metric.ball v₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm, show v₀ = 0 from rfl, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε), he₀_norm, mul_one]
      exact half_lt_self hε
    have hx_seg : x_neg ∈ (fun θ : ℝ ↦ (1 - θ) • v₀ + θ • v₂) '' Set.Icc 0 1 := by
      rw [← segment_eq_image]; exact interior_subset (hball hx_ball)
    obtain ⟨t, ⟨ht0, _⟩, ht_eq⟩ := hx_seg
    have hcoord := congrArg (inner ℝ e₀) ht_eq
    dsimp only [x_neg] at hcoord
    rw [show v₀ = 0 from rfl, smul_zero, zero_add] at hcoord
    simp_rw [inner_smul_right, he₀_v₂, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
      at hcoord
    linarith
  exact ⟨μ, ν, hμ_prob, hν_prob, hstr, hnot_irr, hnot_nd⟩

end WInftyStability

end ProbabilityTheory
