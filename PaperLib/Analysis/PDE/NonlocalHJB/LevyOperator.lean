module

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pure-Jump Lévy Integro-Differential Operators and Confining Drifts

This module develops foundational analytical objects for nonlocal elliptic and parabolic
Hamilton–Jacobi–Bellman equations driven by pure-jump Lévy operators and confining drifts on real
inner product spaces and Euclidean spaces:

1. **Pure-jump Lévy operators**: the compensated jump integrand `levyIntegrand`, the $r$-splitting
   `levyOperatorSmall` + `levyOperatorLarge` = `levyOperatorAt`, `levyOperator`, linearity, and
   maximum-principle monotonicity.
2. **Fractional Lévy measures**: `IsFractionalLevyMeasure`, `IsSubcriticalFractionalLevyMeasure`,
   the canonical witness `fractionalLaplacianMeasure`, positivity `1 ≤ c`, zero mass at `0`, and
   the Lévy integrability theorem `IsFractionalLevyMeasure.isLevyMeasure`.
3. **Confining and dissipative drifts**: `IsConfiningDrift`, `IsLocallyLipschitzDrift`,
   `IsOutwardConfiningDrift`, `IsOneSidedRegularDrift`, continuity, radial coercivity, outward
   confinement, one-sided regularity, and the Ornstein–Uhlenbeck witness `x ↦ α • x`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace NonlocalPDE

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Pure-Jump Lévy Integro-Differential Operators -/

/-- The compensated pure-jump Lévy integrand
`φ (x + z) - φ x - ⟨p, z⟩ · 1_{‖z‖ ≤ 1}` at point `x`, slope `p`, and jump `z`. -/
noncomputable def levyIntegrand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x p z : E) : ℝ :=
  φ (x + z) - φ x - if ‖z‖ ≤ 1 then inner ℝ p z else 0

/-- Unfolding definition of `levyIntegrand` as a function of the jump variable. -/
theorem levyIntegrand_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x p : E) :
    levyIntegrand φ x p = fun z ↦ φ (x + z) - φ x - if ‖z‖ ≤ 1 then inner ℝ p z else 0 := by
  rfl

/-- Pointwise evaluation of `levyIntegrand`. -/
@[simp]
theorem levyIntegrand_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x p z : E) :
    levyIntegrand φ x p z = φ (x + z) - φ x - if ‖z‖ ≤ 1 then inner ℝ p z else 0 := by
  rfl

/-- The Lévy integrand of the zero function with zero slope vanishes identically. -/
theorem levyIntegrand_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : E) : levyIntegrand (0 : E → ℝ) x 0 z = 0 := by
  simp [levyIntegrand_apply]

/-- The Lévy integrand of a constant function with zero slope vanishes identically. -/
theorem levyIntegrand_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (x z : E) : levyIntegrand (fun _ ↦ c) x 0 z = 0 := by
  simp [levyIntegrand_apply]

/-- Additivity of `levyIntegrand` in the function and slope arguments. -/
theorem levyIntegrand_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ ψ : E → ℝ) (x p q z : E) :
    levyIntegrand (φ + ψ) x (p + q) z = levyIntegrand φ x p z + levyIntegrand ψ x q z := by
  simp only [levyIntegrand_apply, Pi.add_apply, inner_add_left]
  split_ifs <;> ring

/-- Scalar homogeneity of `levyIntegrand` in the function and slope arguments. -/
theorem levyIntegrand_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (φ : E → ℝ) (x p z : E) :
    levyIntegrand (a • φ) x (a • p) z = a * levyIntegrand φ x p z := by
  simp only [levyIntegrand_apply, Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
  split_ifs <;> ring

/-- Negation of `levyIntegrand` in the function and slope arguments. -/
theorem levyIntegrand_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x p z : E) :
    levyIntegrand (-φ) x (-p) z = -levyIntegrand φ x p z := by
  simp only [levyIntegrand_apply, Pi.neg_apply, inner_neg_left]
  split_ifs <;> ring

/-- The small-jump part `∫ z ∈ closedBall 0 r, levyIntegrand φ x p z ∂ν` of the Lévy operator. -/
noncomputable def levyOperatorSmall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (r : ℝ) (x : E) (φ : E → ℝ) (p : E) : ℝ :=
  ∫ z in Metric.closedBall 0 r, levyIntegrand φ x p z ∂ν

/-- Unfolding definition of `levyOperatorSmall`. -/
theorem levyOperatorSmall_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (r : ℝ) (x : E) (φ : E → ℝ) (p : E) :
    levyOperatorSmall ν r x φ p = ∫ z in Metric.closedBall 0 r, levyIntegrand φ x p z ∂ν := by
  rfl

/-- The large-jump part `∫ z ∈ (closedBall 0 r)ᶜ, levyIntegrand φ x p z ∂ν` of the Lévy
operator. -/
noncomputable def levyOperatorLarge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (r : ℝ) (x : E) (φ : E → ℝ) (p : E) : ℝ :=
  ∫ z in (Metric.closedBall 0 r)ᶜ, levyIntegrand φ x p z ∂ν

/-- Unfolding definition of `levyOperatorLarge`. -/
theorem levyOperatorLarge_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (r : ℝ) (x : E) (φ : E → ℝ) (p : E) :
    levyOperatorLarge ν r x φ p = ∫ z in (Metric.closedBall 0 r)ᶜ, levyIntegrand φ x p z ∂ν := by
  rfl

/-- The full pure-jump Lévy operator evaluated at point `x` with prescribed compensation slope
`p`. -/
noncomputable def levyOperatorAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (x : E) (φ : E → ℝ) (p : E) : ℝ :=
  ∫ z, levyIntegrand φ x p z ∂ν

/-- Unfolding definition of `levyOperatorAt`. -/
theorem levyOperatorAt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (x : E) (φ : E → ℝ) (p : E) :
    levyOperatorAt ν x φ p = ∫ z, levyIntegrand φ x p z ∂ν := by
  rfl

/-- The pure-jump Lévy integro-differential operator evaluated on `φ` at `x`, using the Hilbert
space gradient `gradient φ x` as compensation slope. -/
noncomputable def levyOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (φ : E → ℝ) (x : E) : ℝ :=
  levyOperatorAt ν x φ (gradient φ x)

/-- Unfolding definition of `levyOperator`. -/
theorem levyOperator_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (φ : E → ℝ) (x : E) :
    levyOperator ν φ x = levyOperatorAt ν x φ (gradient φ x) := by
  rfl

/-- The `r`-splitting identity `ℒ φ = ℒ_r φ + ℒ^r φ` for an integrable Lévy integrand. -/
theorem levyOperatorAt_eq_small_add_large {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} {r : ℝ} {x : E} {φ : E → ℝ} {p : E}
    (h : Integrable (levyIntegrand φ x p) ν) :
    levyOperatorAt ν x φ p = levyOperatorSmall ν r x φ p + levyOperatorLarge ν r x φ p := by
  rw [levyOperatorAt_def, levyOperatorSmall_def, levyOperatorLarge_def]
  exact (integral_add_compl Metric.isClosed_closedBall.measurableSet h).symm

/-- The Lévy operator vanishes on the zero function with zero slope. -/
theorem levyOperatorAt_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (x : E) :
    levyOperatorAt ν x (0 : E → ℝ) 0 = 0 := by
  simp [levyOperatorAt_def]

/-- The Lévy operator vanishes on constant functions with zero slope. -/
theorem levyOperatorAt_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (c : ℝ) (x : E) :
    levyOperatorAt ν x (fun _ ↦ c) 0 = 0 := by
  simp [levyOperatorAt_def]

/-- Additivity of `levyOperatorAt` for integrable Lévy integrands. -/
theorem levyOperatorAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {ν : Measure E} {x : E} {φ ψ : E → ℝ} {p q : E}
    (hφ : Integrable (levyIntegrand φ x p) ν) (hψ : Integrable (levyIntegrand ψ x q) ν) :
    levyOperatorAt ν x (φ + ψ) (p + q) = levyOperatorAt ν x φ p + levyOperatorAt ν x ψ q := by
  rw [levyOperatorAt_def, levyOperatorAt_def, levyOperatorAt_def]
  have h_eq : levyIntegrand (φ + ψ) x (p + q) =
      fun z ↦ levyIntegrand φ x p z + levyIntegrand ψ x q z := by
    funext z
    exact levyIntegrand_add φ ψ x p q z
  rw [h_eq, integral_add hφ hψ]

/-- Scalar homogeneity of `levyOperatorAt`. -/
theorem levyOperatorAt_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (x : E) (a : ℝ) (φ : E → ℝ) (p : E) :
    levyOperatorAt ν x (a • φ) (a • p) = a * levyOperatorAt ν x φ p := by
  rw [levyOperatorAt_def, levyOperatorAt_def]
  have h_eq : levyIntegrand (a • φ) x (a • p) = fun z ↦ a * levyIntegrand φ x p z := by
    funext z
    exact levyIntegrand_smul a φ x p z
  rw [h_eq, integral_const_mul]

/-- The small-jump Lévy operator vanishes on constant functions with zero slope. -/
theorem levyOperatorSmall_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (r c : ℝ) (x : E) :
    levyOperatorSmall ν r x (fun _ ↦ c) 0 = 0 := by
  simp [levyOperatorSmall_def]

/-- The large-jump Lévy operator vanishes on constant functions with zero slope. -/
theorem levyOperatorLarge_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (r c : ℝ) (x : E) :
    levyOperatorLarge ν r x (fun _ ↦ c) 0 = 0 := by
  simp [levyOperatorLarge_def]

/-- Additivity of `levyOperatorSmall` for integrands integrable on `closedBall 0 r`. -/
theorem levyOperatorSmall_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {ν : Measure E} {r : ℝ} {x : E} {φ ψ : E → ℝ} {p q : E}
    (hφ : IntegrableOn (levyIntegrand φ x p) (Metric.closedBall 0 r) ν)
    (hψ : IntegrableOn (levyIntegrand ψ x q) (Metric.closedBall 0 r) ν) :
    levyOperatorSmall ν r x (φ + ψ) (p + q) =
      levyOperatorSmall ν r x φ p + levyOperatorSmall ν r x ψ q := by
  rw [levyOperatorSmall_def, levyOperatorSmall_def, levyOperatorSmall_def]
  have h_eq : levyIntegrand (φ + ψ) x (p + q) =
      fun z ↦ levyIntegrand φ x p z + levyIntegrand ψ x q z := by
    funext z
    exact levyIntegrand_add φ ψ x p q z
  rw [h_eq, integral_add hφ hψ]

/-- Additivity of `levyOperatorLarge` for integrands integrable on `(closedBall 0 r)ᶜ`. -/
theorem levyOperatorLarge_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {ν : Measure E} {r : ℝ} {x : E} {φ ψ : E → ℝ} {p q : E}
    (hφ : IntegrableOn (levyIntegrand φ x p) (Metric.closedBall 0 r)ᶜ ν)
    (hψ : IntegrableOn (levyIntegrand ψ x q) (Metric.closedBall 0 r)ᶜ ν) :
    levyOperatorLarge ν r x (φ + ψ) (p + q) =
      levyOperatorLarge ν r x φ p + levyOperatorLarge ν r x ψ q := by
  rw [levyOperatorLarge_def, levyOperatorLarge_def, levyOperatorLarge_def]
  have h_eq : levyIntegrand (φ + ψ) x (p + q) =
      fun z ↦ levyIntegrand φ x p z + levyIntegrand ψ x q z := by
    funext z
    exact levyIntegrand_add φ ψ x p q z
  rw [h_eq, integral_add hφ hψ]

/-- Maximum-principle monotonicity for the exterior truncation `levyOperatorLarge`: if
`u (x + z) - u x ≤ φ (x + z) - φ x` outside `closedBall 0 r`, then `ℒ^r u ≤ ℒ^r φ`. -/
theorem levyOperatorLarge_mono_of_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} {r : ℝ} {x : E} {u φ : E → ℝ} {p : E}
    (hu : IntegrableOn (levyIntegrand u x p) (Metric.closedBall 0 r)ᶜ ν)
    (hφ : IntegrableOn (levyIntegrand φ x p) (Metric.closedBall 0 r)ᶜ ν)
    (hle : ∀ z ∈ (Metric.closedBall (0 : E) r)ᶜ, u (x + z) - u x ≤ φ (x + z) - φ x) :
    levyOperatorLarge ν r x u p ≤ levyOperatorLarge ν r x φ p := by
  rw [levyOperatorLarge_def, levyOperatorLarge_def]
  refine setIntegral_mono_on hu hφ Metric.isClosed_closedBall.measurableSet.compl fun z hz ↦ ?_
  simp only [levyIntegrand_apply]
  linarith [hle z hz]

/-- Global maximum-principle monotonicity for `levyOperatorAt`: if
`u (x + z) - u x ≤ φ (x + z) - φ x` for all `z`, then `ℒ u ≤ ℒ φ`. -/
theorem levyOperatorAt_mono_of_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E]
    {ν : Measure E} {x : E} {u φ : E → ℝ} {p : E}
    (hu : Integrable (levyIntegrand u x p) ν)
    (hφ : Integrable (levyIntegrand φ x p) ν)
    (hle : ∀ z : E, u (x + z) - u x ≤ φ (x + z) - φ x) :
    levyOperatorAt ν x u p ≤ levyOperatorAt ν x φ p := by
  rw [levyOperatorAt_def, levyOperatorAt_def]
  refine integral_mono hu hφ fun z ↦ ?_
  simp only [levyIntegrand_apply]
  linarith [hle z]

/-! ### Fractional / $\alpha$-Stable-Comparable Lévy Measures -/

/-- A measure `ν` on `ℝ^d` is a fractional (`σ`-stable-comparable) Lévy measure with order
`σ ∈ (0, 2)` and comparability constant `c > 0` if it has a measurable Lebesgue density `ρ`
satisfying `c⁻¹ · ‖z‖^(-d - σ) ≤ ρ z ≤ c · ‖z‖^(-d - σ)` for all `z ≠ 0`. -/
def IsFractionalLevyMeasure (d : ℕ) (σ c : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < σ ∧ σ < 2 ∧ 0 < c ∧
    ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
      Measurable ρ ∧ ν = Measure.withDensity volume ρ ∧
      ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 →
        ENNReal.ofReal (c⁻¹ * ‖z‖ ^ (-(d : ℝ) - σ)) ≤ ρ z ∧
        ρ z ≤ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - σ))

/-- Unfolding equality for `IsFractionalLevyMeasure`. -/
theorem isFractionalLevyMeasure_def (d : ℕ) (σ c : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFractionalLevyMeasure d σ c ν =
      (0 < σ ∧ σ < 2 ∧ 0 < c ∧
        ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
          Measurable ρ ∧ ν = Measure.withDensity volume ρ ∧
          ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 →
            ENNReal.ofReal (c⁻¹ * ‖z‖ ^ (-(d : ℝ) - σ)) ≤ ρ z ∧
            ρ z ≤ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - σ))) := by
  rfl

/-- Characterization of `IsFractionalLevyMeasure`. -/
@[simp]
theorem isFractionalLevyMeasure_iff (d : ℕ) (σ c : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFractionalLevyMeasure d σ c ν ↔
      0 < σ ∧ σ < 2 ∧ 0 < c ∧
        ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
          Measurable ρ ∧ ν = Measure.withDensity volume ρ ∧
          ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 →
            ENNReal.ofReal (c⁻¹ * ‖z‖ ^ (-(d : ℝ) - σ)) ≤ ρ z ∧
            ρ z ≤ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - σ)) :=
  Iff.rfl

/-- A fractional Lévy measure is subcritical when its fractional order satisfies `1 < σ < 2`. -/
def IsSubcriticalFractionalLevyMeasure (d : ℕ) (σ c : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  1 < σ ∧ IsFractionalLevyMeasure d σ c ν

/-- Unfolding equality for `IsSubcriticalFractionalLevyMeasure`. -/
theorem isSubcriticalFractionalLevyMeasure_def (d : ℕ) (σ c : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    IsSubcriticalFractionalLevyMeasure d σ c ν = (1 < σ ∧ IsFractionalLevyMeasure d σ c ν) := by
  rfl

/-- Characterization of `IsSubcriticalFractionalLevyMeasure`. -/
@[simp]
theorem isSubcriticalFractionalLevyMeasure_iff (d : ℕ) (σ c : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    IsSubcriticalFractionalLevyMeasure d σ c ν ↔ 1 < σ ∧ IsFractionalLevyMeasure d σ c ν :=
  Iff.rfl

private theorem nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp⟩⟩

/-- In positive dimension `d ≥ 1`, the comparability constant of a fractional Lévy measure
satisfies `1 ≤ c`. -/
theorem IsFractionalLevyMeasure.one_le_const {d : ℕ} {σ c : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (h : IsFractionalLevyMeasure d σ c ν) : 1 ≤ c := by
  rcases h with ⟨_, _, hc, ρ, _, _, hρ⟩
  let z : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hz : z ≠ 0 := by simp [z]
  have hznorm : ‖z‖ = 1 := by simp [z]
  have hle : ENNReal.ofReal (c⁻¹ * ‖z‖ ^ (-(d : ℝ) - σ)) ≤
      ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - σ)) :=
    (hρ z hz).1.trans (hρ z hz).2
  rw [hznorm, Real.one_rpow, mul_one, mul_one] at hle
  have hcinv : c⁻¹ ≤ c := (ENNReal.ofReal_le_ofReal_iff hc.le).mp hle
  have hsq : 1 ≤ c * c := by
    have := mul_le_mul_of_nonneg_left hcinv hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at this
  nlinarith

/-- In positive dimension `d ≥ 1`, a fractional Lévy measure assigns zero mass to `{0}`. -/
theorem IsFractionalLevyMeasure.measure_singleton_zero {d : ℕ} {σ c : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (h : IsFractionalLevyMeasure d σ c ν) : ν {0} = 0 := by
  rcases h with ⟨_, _, _, ρ, _, rfl, _⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  rw [withDensity_apply _ (measurableSet_singleton 0),
    setLIntegral_measure_zero _ _ (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))]

/-- The canonical fractional Laplacian jump measure `‖z‖^(-d - σ) dz` on `ℝ^d`. -/
noncomputable def fractionalLaplacianMeasure (d : ℕ) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.withDensity volume (fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(d : ℝ) - σ)))

/-- Unfolding definition of `fractionalLaplacianMeasure`. -/
theorem fractionalLaplacianMeasure_def (d : ℕ) (σ : ℝ) :
    fractionalLaplacianMeasure d σ =
      Measure.withDensity volume (fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(d : ℝ) - σ))) := by
  rfl

/-- For `0 < σ < 2`, `fractionalLaplacianMeasure d σ` is a fractional Lévy measure with
comparability constant `c = 1`. -/
theorem isFractionalLevyMeasure_fractionalLaplacianMeasure {d : ℕ} {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₂ : σ < 2) :
    IsFractionalLevyMeasure d σ 1 (fractionalLaplacianMeasure d σ) := by
  refine ⟨hσ₀, hσ₂, one_pos, fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(d : ℝ) - σ)), ?_, rfl, ?_⟩
  · exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const (-(d : ℝ) - σ))
  · intro z _
    simp

/-- For `1 < σ < 2`, `fractionalLaplacianMeasure d σ` is a subcritical fractional Lévy measure
with comparability constant `c = 1`. -/
theorem isSubcriticalFractionalLevyMeasure_fractionalLaplacianMeasure {d : ℕ} {σ : ℝ}
    (hσ₁ : 1 < σ) (hσ₂ : σ < 2) :
    IsSubcriticalFractionalLevyMeasure d σ 1 (fractionalLaplacianMeasure d σ) :=
  ⟨hσ₁, isFractionalLevyMeasure_fractionalLaplacianMeasure (by linarith) hσ₂⟩

/-- Every fractional Lévy measure on `ℝ^d` (`d ≥ 1`) satisfies the canonical Lévy measure
integrability condition `ProbabilityTheory.IsLevyMeasure ν`. -/
theorem IsFractionalLevyMeasure.isLevyMeasure {d : ℕ} {σ c : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (h : IsFractionalLevyMeasure d σ c ν) : ProbabilityTheory.IsLevyMeasure ν := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  rw [ProbabilityTheory.isLevyMeasure_iff]
  refine ⟨h.measure_singleton_zero hd, ?_⟩
  rcases h with ⟨hσ₀, hσ₂, hc, ρ, hρ_meas, rfl, hρ_bound⟩
  have hf_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (min (‖z‖ ^ 2) 1)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_norm.measurable.pow_const 2).min measurable_const)
  rw [lintegral_withDensity_eq_lintegral_mul volume hρ_meas hf_meas]
  have hB_meas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have h_ae_ne : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp [Set.ofPred_eq_eq_singleton]
  rw [← lintegral_add_compl _ hB_meas]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · -- Small-jump region: `‖z‖ ≤ 1`, bounded by `c * ‖z‖^(2 - d - σ)` on `ball 0 2`.
    have h_le : ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        ρ z * ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂volume ≤
        ENNReal.ofReal c *
          ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
            ‖‖z‖ ^ (2 - (d : ℝ) - σ)‖ₑ ∂volume := by
      rw [← lintegral_const_mul _ (continuous_norm.measurable.pow_const _).eNorm]
      calc ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            ρ z * ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂volume
          ≤ ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            ENNReal.ofReal c * ‖‖z‖ ^ (2 - (d : ℝ) - σ)‖ₑ ∂volume := by
            refine setLIntegral_mono_ae' hB_meas ?_
            filter_upwards [h_ae_ne] with z hz _
            have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
            have hmin : min (‖z‖ ^ 2) 1 ≤ ‖z‖ ^ 2 := min_le_left _ _
            have h1 : ρ z ≤ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - σ)) := (hρ_bound z hz).2
            have h2 : ENNReal.ofReal (min (‖z‖ ^ 2) 1) ≤ ENNReal.ofReal (‖z‖ ^ 2) :=
              ENNReal.ofReal_le_ofReal hmin
            calc ρ z * ENNReal.ofReal (min (‖z‖ ^ 2) 1)
                ≤ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - σ)) * ENNReal.ofReal (‖z‖ ^ 2) :=
                  mul_le_mul' h1 h2
              _ = ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - σ) * ‖z‖ ^ 2) :=
                  (ENNReal.ofReal_mul (by positivity)).symm
              _ = ENNReal.ofReal (c * ‖z‖ ^ (2 - (d : ℝ) - σ)) := by
                  congr 1
                  rw [mul_assoc, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hzn]
                  ring_nf
              _ = ENNReal.ofReal c * ENNReal.ofReal (‖z‖ ^ (2 - (d : ℝ) - σ)) :=
                  ENNReal.ofReal_mul hc.le
              _ = ENNReal.ofReal c * ‖‖z‖ ^ (2 - (d : ℝ) - σ)‖ₑ := by
                  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg z) _)]
        _ ≤ ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
            ENNReal.ofReal c * ‖‖z‖ ^ (2 - (d : ℝ) - σ)‖ₑ ∂volume :=
            lintegral_mono_set (Metric.closedBall_subset_ball (by norm_num))
    have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 - (d : ℝ) - σ := by
      rw [finrank_euclideanSpace_fin]
      linarith
    have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 - (d : ℝ) - σ))
        (Metric.ball 0 2) volume :=
      TauCeti.integrableOn_norm_rpow_ball hs
    exact h_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint.2)
  · -- Large-jump region: `‖z‖ > 1`, bounded by `c * ‖z‖^(-d - σ)` on `(closedBall 0 1)ᶜ`.
    have h_le : ∫⁻ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
        ρ z * ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂volume ≤
        ENNReal.ofReal c *
          ∫⁻ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
            ‖‖z‖ ^ (-(d : ℝ) - σ)‖ₑ ∂volume := by
      rw [← lintegral_const_mul _ (continuous_norm.measurable.pow_const _).eNorm]
      refine setLIntegral_mono_ae' hB_meas.compl ?_
      filter_upwards [h_ae_ne] with z hz _
      have h1 : ρ z ≤ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - σ)) := (hρ_bound z hz).2
      have h2 : ENNReal.ofReal (min (‖z‖ ^ 2) 1) ≤ 1 := by simp
      calc ρ z * ENNReal.ofReal (min (‖z‖ ^ 2) 1)
          ≤ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - σ)) * 1 := mul_le_mul' h1 h2
        _ = ENNReal.ofReal c * ENNReal.ofReal (‖z‖ ^ (-(d : ℝ) - σ)) := by
            rw [mul_one, ENNReal.ofReal_mul hc.le]
        _ = ENNReal.ofReal c * ‖‖z‖ ^ (-(d : ℝ) - σ)‖ₑ := by
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg z) _)]
    have hs : -(d : ℝ) - σ < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      linarith
    have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - σ))
        (Metric.closedBall 0 1)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff one_pos).mpr hs
    exact h_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint.2)

/-- Negative sharpness witness: in positive dimension `d ≥ 1`, the zero measure is never a
fractional Lévy measure for any order `σ` and constant `c`. -/
theorem not_isFractionalLevyMeasure_zero {d : ℕ} {σ c : ℝ} (hd : 1 ≤ d) :
    ¬ IsFractionalLevyMeasure d σ c 0 := by
  rintro ⟨_, _, hc, ρ, hρ_meas, h0, hρ_bound⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hint_zero : ∫⁻ z : EuclideanSpace ℝ (Fin d), ρ z ∂volume = 0 := by
    have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Set.univ) h0
    simpa [withDensity_apply _ MeasurableSet.univ] using h.symm
  have hρ_ae : ρ =ᵐ[volume] 0 := (lintegral_eq_zero_iff hρ_meas).mp hint_zero
  have hρ_null : volume {z : EuclideanSpace ℝ (Fin d) | ρ z ≠ 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hρ_ae
  have hzero_null : volume ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := measure_singleton 0
  have huniv_ne : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    intro hv
    have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      Metric.measure_ball_pos volume 0 one_pos
    have hle : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ volume Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [hv, nonpos_iff_eq_zero] at hle
    exact hpos.ne' hle
  have hex : ∃ z : EuclideanSpace ℝ (Fin d), ρ z = 0 ∧ z ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsub : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ {z | ρ z ≠ 0} ∪ {0} := by
      intro z _
      by_cases hρz : ρ z = 0
      · exact Or.inr (Set.mem_singleton_iff.mpr (hnone z hρz))
      · exact Or.inl hρz
    exact huniv_ne (measure_mono_null hsub (measure_union_null hρ_null hzero_null))
  obtain ⟨z, hρz, hzne⟩ := hex
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  have hpos : 0 < c⁻¹ * ‖z‖ ^ (-(d : ℝ) - σ) := by positivity
  have hle : ENNReal.ofReal (c⁻¹ * ‖z‖ ^ (-(d : ℝ) - σ)) ≤ 0 := by
    simpa [hρz] using (hρ_bound z hzne).1
  exact (ENNReal.ofReal_pos.mpr hpos).not_ge hle

/-! ### Confining and Dissipative Drift Vector Fields -/

/-- A vector field `b : E → E` is confining with parameters `α, β > 0` if
`α · ‖x - y‖^2 - β · ‖x - y‖ ≤ ⟨b x - b y, x - y⟩` for all `x, y ∈ E`. -/
def IsConfiningDrift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α β : ℝ) (b : E → E) : Prop :=
  0 < α ∧ 0 < β ∧ ∀ x y : E, α * ‖x - y‖ ^ 2 - β * ‖x - y‖ ≤ inner ℝ (b x - b y) (x - y)

/-- Unfolding equality for `IsConfiningDrift`. -/
theorem isConfiningDrift_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α β : ℝ) (b : E → E) :
    IsConfiningDrift α β b =
      (0 < α ∧ 0 < β ∧
        ∀ x y : E, α * ‖x - y‖ ^ 2 - β * ‖x - y‖ ≤ inner ℝ (b x - b y) (x - y)) := by
  rfl

/-- Characterization of `IsConfiningDrift`. -/
@[simp]
theorem isConfiningDrift_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α β : ℝ) (b : E → E) :
    IsConfiningDrift α β b ↔
      0 < α ∧ 0 < β ∧
        ∀ x y : E, α * ‖x - y‖ ^ 2 - β * ‖x - y‖ ≤ inner ℝ (b x - b y) (x - y) :=
  Iff.rfl

/-- A vector field `b : E → E` is locally Lipschitz if it is Lipschitz on every closed ball
`closedBall 0 r` of positive radius `r > 0`. -/
def IsLocallyLipschitzDrift {E : Type*} [NormedAddCommGroup E] (b : E → E) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ L : ℝ≥0, LipschitzOnWith L b (Metric.closedBall 0 r)

/-- Unfolding equality for `IsLocallyLipschitzDrift`. -/
theorem isLocallyLipschitzDrift_def {E : Type*} [NormedAddCommGroup E] (b : E → E) :
    IsLocallyLipschitzDrift b =
      (∀ r : ℝ, 0 < r → ∃ L : ℝ≥0, LipschitzOnWith L b (Metric.closedBall 0 r)) := by
  rfl

/-- Characterization of `IsLocallyLipschitzDrift`. -/
@[simp]
theorem isLocallyLipschitzDrift_iff {E : Type*} [NormedAddCommGroup E] (b : E → E) :
    IsLocallyLipschitzDrift b ↔
      ∀ r : ℝ, 0 < r → ∃ L : ℝ≥0, LipschitzOnWith L b (Metric.closedBall 0 r) :=
  Iff.rfl

/-- A vector field `b : E → E` is outwardly confining with coercivity `α₀ > 0` beyond radius
`R > 0` if `α₀ · ‖x‖^2 ≤ ⟨b x, x⟩` whenever `R ≤ ‖x‖`. -/
def IsOutwardConfiningDrift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α₀ R : ℝ) (b : E → E) : Prop :=
  0 < α₀ ∧ 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → α₀ * ‖x‖ ^ 2 ≤ inner ℝ (b x) x

/-- Unfolding equality for `IsOutwardConfiningDrift`. -/
theorem isOutwardConfiningDrift_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α₀ R : ℝ) (b : E → E) :
    IsOutwardConfiningDrift α₀ R b =
      (0 < α₀ ∧ 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → α₀ * ‖x‖ ^ 2 ≤ inner ℝ (b x) x) := by
  rfl

/-- Characterization of `IsOutwardConfiningDrift`. -/
@[simp]
theorem isOutwardConfiningDrift_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α₀ R : ℝ) (b : E → E) :
    IsOutwardConfiningDrift α₀ R b ↔
      0 < α₀ ∧ 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → α₀ * ‖x‖ ^ 2 ≤ inner ℝ (b x) x :=
  Iff.rfl

/-- A vector field `b : E → E` is one-sided regular with constant `β₀ > 0` if
`-β₀ · ‖x - y‖ ≤ ⟨b x - b y, x - y⟩` for all `x, y ∈ E`. -/
def IsOneSidedRegularDrift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β₀ : ℝ) (b : E → E) : Prop :=
  0 < β₀ ∧ ∀ x y : E, -β₀ * ‖x - y‖ ≤ inner ℝ (b x - b y) (x - y)

/-- Unfolding equality for `IsOneSidedRegularDrift`. -/
theorem isOneSidedRegularDrift_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β₀ : ℝ) (b : E → E) :
    IsOneSidedRegularDrift β₀ b =
      (0 < β₀ ∧ ∀ x y : E, -β₀ * ‖x - y‖ ≤ inner ℝ (b x - b y) (x - y)) := by
  rfl

/-- Characterization of `IsOneSidedRegularDrift`. -/
@[simp]
theorem isOneSidedRegularDrift_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β₀ : ℝ) (b : E → E) :
    IsOneSidedRegularDrift β₀ b ↔
      0 < β₀ ∧ ∀ x y : E, -β₀ * ‖x - y‖ ≤ inner ℝ (b x - b y) (x - y) :=
  Iff.rfl

/-- Every locally Lipschitz drift vector field is continuous on `E`. -/
theorem IsLocallyLipschitzDrift.continuous {E : Type*} [NormedAddCommGroup E] {b : E → E}
    (hb : IsLocallyLipschitzDrift b) : Continuous b := by
  rw [continuous_iff_continuousAt]
  intro x
  have hr : 0 < ‖x‖ + 1 := by positivity
  obtain ⟨L, hL⟩ := hb (‖x‖ + 1) hr
  have hx_mem : x ∈ Metric.ball (0 : E) (‖x‖ + 1) := by
    simp [Metric.mem_ball, dist_zero_right]
  have hnbhd : Metric.closedBall (0 : E) (‖x‖ + 1) ∈ nhds x :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_mem) Metric.ball_subset_closedBall
  exact hL.continuousOn.continuousAt hnbhd

/-- Radial lower bound for a confining drift:
`α · ‖x‖^2 - (β + ‖b 0‖) · ‖x‖ ≤ ⟨b x, x⟩`. -/
theorem IsConfiningDrift.inner_self_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ} {b : E → E} (hb : IsConfiningDrift α β b) (x : E) :
    α * ‖x‖ ^ 2 - (β + ‖b 0‖) * ‖x‖ ≤ inner ℝ (b x) x := by
  rcases hb with ⟨_, _, hconf⟩
  have h0 := hconf x 0
  rw [sub_zero, inner_sub_left] at h0
  have hcs : -inner ℝ (b 0) x ≤ ‖b 0‖ * ‖x‖ := by
    have := real_inner_le_norm (-b 0) x
    simpa [inner_neg_left, norm_neg] using this
  linarith

/-- Every confining drift with parameters `(α, β)` is outwardly confining with parameter `α / 2`
beyond an explicit radius `R > 0`. -/
theorem IsConfiningDrift.isOutwardConfiningDrift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α β : ℝ} {b : E → E} (hb : IsConfiningDrift α β b) :
    ∃ R > 0, IsOutwardConfiningDrift (α / 2) R b := by
  have hα : 0 < α := hb.1
  have hβ : 0 < β := hb.2.1
  refine ⟨2 * (β + ‖b 0‖) / α, by positivity, by positivity, by positivity, ?_⟩
  intro x hx
  have hself := hb.inner_self_ge x
  have hmul : 2 * (β + ‖b 0‖) ≤ α * ‖x‖ := (div_le_iff₀ hα).mp hx |> fun h ↦ by linarith
  have hquad : (β + ‖b 0‖) * ‖x‖ ≤ (α / 2) * ‖x‖ ^ 2 := by
    have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  linarith

/-- Every confining drift with parameters `(α, β)` is one-sided regular with constant `β`. -/
theorem IsConfiningDrift.isOneSidedRegularDrift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α β : ℝ} {b : E → E} (hb : IsConfiningDrift α β b) :
    IsOneSidedRegularDrift β b := by
  rcases hb with ⟨hα, hβ, hconf⟩
  refine ⟨hβ, fun x y ↦ ?_⟩
  have hsq : 0 ≤ α * ‖x - y‖ ^ 2 := by positivity
  linarith [hconf x y]

/-- The linear Ornstein–Uhlenbeck vector field `x ↦ α • x` is confining for every `α > 0` and
`β > 0`. -/
theorem isConfiningDrift_smul_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsConfiningDrift α β (fun x : E ↦ α • x) := by
  refine ⟨hα, hβ, fun x y ↦ ?_⟩
  rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnonneg : 0 ≤ β * ‖x - y‖ := by positivity
  linarith

/-- The linear scaling vector field `x ↦ α • x` is locally Lipschitz for every `α : ℝ`. -/
theorem isLocallyLipschitzDrift_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) : IsLocallyLipschitzDrift (fun x : E ↦ α • x) := by
  intro r _
  refine ⟨‖α‖₊, ?_⟩
  have hlip : LipschitzWith ‖α‖₊ (fun x : E ↦ α • x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [dist_eq_norm, ← smul_sub, norm_smul]
  exact hlip.lipschitzOnWith

/-- Negative sharpness witness: on a nontrivial real inner product space, the zero vector field is
never a confining drift for any parameters `α, β`. -/
theorem not_isConfiningDrift_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {α β : ℝ} :
    ¬ IsConfiningDrift α β (fun _ : E ↦ (0 : E)) := by
  rintro ⟨hα, hβ, hconf⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (β + 1) / (α * ‖v‖)
  have ht : 0 < t := by positivity
  let x : E := t • v
  have hx_norm : ‖x‖ = (β + 1) / α := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos ht, t]
    field_simp [hα.ne', hvn.ne']
  have h0 := hconf x 0
  simp only [sub_zero, sub_self, inner_zero_left] at h0
  have hax : α * ‖x‖ = β + 1 := by
    rw [hx_norm]
    field_simp [hα.ne']
  have hx_pos : 0 < ‖x‖ := by
    rw [hx_norm]
    positivity
  have hpos : 0 < α * ‖x‖ ^ 2 - β * ‖x‖ := by
    have hfac : α * ‖x‖ ^ 2 - β * ‖x‖ = ‖x‖ * (α * ‖x‖ - β) := by ring
    rw [hfac, hax]
    nlinarith
  linarith

end NonlocalPDE
