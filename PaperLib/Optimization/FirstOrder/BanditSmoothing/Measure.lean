/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Uniform Ball and Sphere Measures for Randomized Bandit Smoothing

Reusable probability-measure infrastructure on `EuclideanSpace ℝ (Fin d)` and its
`h`-fold product `Fin h → EuclideanSpace ℝ (Fin d)` for zeroth-order and bandit optimization,
built directly on the canonical uniform ball and sphere laws
`TauCeti.Probability.uniformBallMeasure` and `TauCeti.Probability.uniformSphereMeasure`:

- `Optimization.unitBallMeasure`: uniform probability measure on the open unit Euclidean ball
  `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin d)`, defined as
  `TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1`.
- `Optimization.unitSphereMeasure`: uniform probability measure on the unit Euclidean sphere
  `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin d)`, defined as
  `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`.
- `Optimization.unitBallPiMeasure` and `Optimization.unitSpherePiMeasure`: `h`-fold independent
  product measures of `unitBallMeasure d` and `unitSphereMeasure d`.
- Almost-everywhere norm bounds (`Optimization.ae_mem_ball_unitBallMeasure`,
  `Optimization.ae_norm_le_one_unitBallMeasure`, `Optimization.norm_coe_unitSphereMeasure`,
  `Optimization.ae_norm_eval_le_one_unitBallPiMeasure`,
  `Optimization.ae_norm_coord_le_one_unitBallPiMeasure`) and zero-mean symmetry identities
  (`Optimization.integral_id_unitBallMeasure`, `Optimization.integral_coe_unitSphereMeasure`,
  `Optimization.integral_coord_unitBallPiMeasure`,
  `Optimization.integral_coord_unitSpherePiMeasure`).

## Main declarations

- `Optimization.unitBallMeasure`, `Optimization.unitBallMeasure_def`,
  `Optimization.unitBallMeasure_eq_uniformBallMeasure`, `Optimization.unitSphereMeasure`,
  `Optimization.unitSphereMeasure_def`, `Optimization.unitSphereMeasure_eq_uniformSphereMeasure`,
  `Optimization.unitBallPiMeasure`, `Optimization.unitBallPiMeasure_def`,
  `Optimization.unitSpherePiMeasure`, `Optimization.unitSpherePiMeasure_def`.
- `Optimization.instIsProbabilityMeasureUnitBallMeasure`,
  `Optimization.instIsProbabilityMeasureUnitSphereMeasure`,
  `Optimization.instIsFiniteMeasureUnitSphereMeasure`,
  `Optimization.instIsProbabilityMeasureUnitBallPiMeasure`,
  `Optimization.instIsProbabilityMeasureUnitSpherePiMeasure`.
- `Optimization.ae_mem_ball_unitBallMeasure`, `Optimization.ae_norm_le_one_unitBallMeasure`,
  `Optimization.norm_coe_unitSphereMeasure`, `Optimization.ae_norm_eval_le_one_unitBallPiMeasure`,
  `Optimization.ae_norm_coord_le_one_unitBallPiMeasure`.
- `Optimization.measurePreserving_neg_unitBallMeasure`,
  `Optimization.measurePreserving_neg_unitSphereMeasure`,
  `Optimization.measurePreserving_neg_unitBallPiMeasure`,
  `Optimization.measurePreserving_neg_unitSpherePiMeasure`,
  `Optimization.integral_id_unitBallMeasure`, `Optimization.integral_coe_unitSphereMeasure`,
  `Optimization.integral_coord_unitBallPiMeasure`,
  `Optimization.integral_coord_unitSpherePiMeasure`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Optimization

section Definitions

/-- Uniform probability measure on the open unit Euclidean ball `Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin d)`, defined via `TauCeti.Probability.uniformBallMeasure`. -/
def unitBallMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Definitional unfolding of `Optimization.unitBallMeasure`. -/
theorem unitBallMeasure_def (d : ℕ) :
    unitBallMeasure d =
      TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  rfl

/-- `Optimization.unitBallMeasure d` equals
`TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
@[simp]
theorem unitBallMeasure_eq_uniformBallMeasure (d : ℕ) :
    unitBallMeasure d =
      TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  rfl

/-- Uniform probability measure on the unit Euclidean sphere `Metric.sphere 0 1` in
`EuclideanSpace ℝ (Fin d)`, defined via `TauCeti.Probability.uniformSphereMeasure`. -/
def unitSphereMeasure (d : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `Optimization.unitSphereMeasure`. -/
theorem unitSphereMeasure_def (d : ℕ) :
    unitSphereMeasure d =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  rfl

/-- `Optimization.unitSphereMeasure d` equals
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`. -/
@[simp]
theorem unitSphereMeasure_eq_uniformSphereMeasure (d : ℕ) :
    unitSphereMeasure d =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  rfl

/-- Product of `h` independent copies of the uniform probability measure on the unit Euclidean
ball in `EuclideanSpace ℝ (Fin d)`. -/
def unitBallPiMeasure (h d : ℕ) : Measure (Fin h → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ ↦ unitBallMeasure d

/-- Definitional unfolding of `Optimization.unitBallPiMeasure`. -/
@[simp]
theorem unitBallPiMeasure_def (h d : ℕ) :
    unitBallPiMeasure h d = Measure.pi fun _ ↦ unitBallMeasure d :=
  rfl

/-- Product of `h` independent copies of the uniform probability measure on the unit Euclidean
sphere in `EuclideanSpace ℝ (Fin d)`. -/
def unitSpherePiMeasure (h d : ℕ) :
    Measure (Fin h → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  Measure.pi fun _ ↦ unitSphereMeasure d

/-- Definitional unfolding of `Optimization.unitSpherePiMeasure`. -/
@[simp]
theorem unitSpherePiMeasure_def (h d : ℕ) :
    unitSpherePiMeasure h d = Measure.pi fun _ ↦ unitSphereMeasure d :=
  rfl

end Definitions

section ProbabilityInstances

private lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have hpos : 0 < d := NeZero.pos d
  refine ⟨⟨EuclideanSpace.single ⟨0, hpos⟩ 1, 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hpos⟩) h
  simp at h0

instance instIsProbabilityMeasureUnitBallMeasure (d : ℕ) :
    IsProbabilityMeasure (unitBallMeasure d) :=
  TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one

instance instIsProbabilityMeasureUnitSphereMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (unitSphereMeasure d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  exact TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure

instance instIsFiniteMeasureUnitSphereMeasure (d : ℕ) :
    IsFiniteMeasure (unitSphereMeasure d) :=
  TauCeti.Probability.isFiniteMeasure_uniformSphereMeasure

instance instIsProbabilityMeasureUnitBallPiMeasure (h d : ℕ) :
    IsProbabilityMeasure (unitBallPiMeasure h d) := by
  rw [unitBallPiMeasure_def]
  infer_instance

instance instIsProbabilityMeasureUnitSpherePiMeasure (h d : ℕ) [NeZero d] :
    IsProbabilityMeasure (unitSpherePiMeasure h d) := by
  rw [unitSpherePiMeasure_def]
  infer_instance

end ProbabilityInstances

section SupportAndSymmetry

/-- A point drawn from `unitBallMeasure d` lies in the open unit ball `Metric.ball 0 1` almost
everywhere. -/
theorem ae_mem_ball_unitBallMeasure (d : ℕ) :
    ∀ᵐ z ∂unitBallMeasure d, z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  TauCeti.Probability.ae_mem_ball_uniformBallMeasure zero_lt_one

/-- A point drawn from `unitBallMeasure d` has Euclidean norm at most `1` almost everywhere. -/
theorem ae_norm_le_one_unitBallMeasure (d : ℕ) :
    ∀ᵐ z ∂unitBallMeasure d, ‖z‖ ≤ 1 := by
  filter_upwards [ae_mem_ball_unitBallMeasure d] with z hz
  exact (mem_ball_zero_iff.mp hz).le

/-- Every point on the unit sphere has Euclidean norm `1` almost everywhere under
`unitSphereMeasure d`. -/
theorem norm_coe_unitSphereMeasure (d : ℕ) :
    ∀ᵐ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∂unitSphereMeasure d,
      ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 :=
  ae_of_all (unitSphereMeasure d) fun v ↦ norm_eq_of_mem_sphere v

/-- Each coordinate of a point drawn from `unitBallPiMeasure h d` has norm at most `1` almost
everywhere. -/
theorem ae_norm_eval_le_one_unitBallPiMeasure (h d : ℕ) (i : Fin h) :
    ∀ᵐ z ∂unitBallPiMeasure h d, ‖z i‖ ≤ 1 := by
  rw [unitBallPiMeasure_def]
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin h ↦ unitBallMeasure d) (i := i)).eventually
    (ae_norm_le_one_unitBallMeasure d)

/-- All coordinates of a point drawn from `unitBallPiMeasure h d` have norm at most `1` almost
everywhere. -/
theorem ae_norm_coord_le_one_unitBallPiMeasure (h d : ℕ) :
    ∀ᵐ z ∂unitBallPiMeasure h d, ∀ i : Fin h, ‖z i‖ ≤ 1 :=
  ae_all_iff.mpr fun i ↦ ae_norm_eval_le_one_unitBallPiMeasure h d i

/-- Negation preserves `unitBallMeasure d`. -/
theorem measurePreserving_neg_unitBallMeasure (d : ℕ) :
    MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (unitBallMeasure d) (unitBallMeasure d) :=
  Measure.measurePreserving_neg
    (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Negation preserves `unitSphereMeasure d`. -/
theorem measurePreserving_neg_unitSphereMeasure (d : ℕ) :
    MeasurePreserving
      (Neg.neg : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (unitSphereMeasure d) (unitSphereMeasure d) :=
  ⟨continuous_neg.measurable,
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).map_uniformSphereMeasure⟩

/-- Pointwise negation preserves `unitBallPiMeasure h d`. -/
theorem measurePreserving_neg_unitBallPiMeasure (h d : ℕ) :
    MeasurePreserving
      (Neg.neg : (Fin h → EuclideanSpace ℝ (Fin d)) → Fin h → EuclideanSpace ℝ (Fin d))
      (unitBallPiMeasure h d) (unitBallPiMeasure h d) := by
  rw [unitBallPiMeasure_def]
  exact measurePreserving_pi (fun _ ↦ unitBallMeasure d) (fun _ ↦ unitBallMeasure d)
    fun _ ↦ measurePreserving_neg_unitBallMeasure d

/-- Pointwise negation preserves `unitSpherePiMeasure h d`. -/
theorem measurePreserving_neg_unitSpherePiMeasure (h d : ℕ) :
    MeasurePreserving
      (Neg.neg : (Fin h → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) →
        Fin h → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (unitSpherePiMeasure h d) (unitSpherePiMeasure h d) := by
  rw [unitSpherePiMeasure_def]
  exact measurePreserving_pi (fun _ ↦ unitSphereMeasure d) (fun _ ↦ unitSphereMeasure d)
    fun _ ↦ measurePreserving_neg_unitSphereMeasure d

private lemma integral_eq_zero_of_measurePreserving_neg
    {α F : Type*} [MeasurableSpace α] [InvolutiveNeg α] [MeasurableNeg α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α}
    (hμ : MeasurePreserving (MeasurableEquiv.neg α) μ μ)
    {g : α → F} (hg : ∀ x, g (-x) = -g x) :
    ∫ x, g x ∂μ = 0 := by
  have h1 : ∫ x, g x ∂μ = -∫ x, g x ∂μ := by
    calc ∫ x, g x ∂μ = ∫ x, g ((MeasurableEquiv.neg α) x) ∂μ := (hμ.integral_comp' g).symm
      _ = ∫ x, -g x ∂μ := by
          refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
          exact hg x
      _ = -∫ x, g x ∂μ := integral_neg g
  calc ∫ x, g x ∂μ = ((2 : ℝ)⁻¹ * 2) • ∫ x, g x ∂μ := by norm_num
    _ = (2 : ℝ)⁻¹ • (∫ x, g x ∂μ + ∫ x, g x ∂μ) := by rw [mul_smul, two_smul]
    _ = (2 : ℝ)⁻¹ • (∫ x, g x ∂μ + -∫ x, g x ∂μ) := by nth_rw 2 [h1]
    _ = 0 := by simp

/-- The uniform distribution on the open unit ball in `EuclideanSpace ℝ (Fin d)` has mean `0`. -/
theorem integral_id_unitBallMeasure (d : ℕ) :
    ∫ z, z ∂unitBallMeasure d = 0 :=
  TauCeti.Probability.integral_id_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) zero_le_one

/-- The uniform distribution on the unit sphere in `EuclideanSpace ℝ (Fin d)` has mean `0`. -/
theorem integral_coe_unitSphereMeasure (d : ℕ) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (v : EuclideanSpace ℝ (Fin d)) ∂unitSphereMeasure d = 0 :=
  TauCeti.Probability.integral_coe_uniformSphereMeasure

/-- Each coordinate of a vector drawn from `unitBallPiMeasure h d` has mean `0`. -/
theorem integral_coord_unitBallPiMeasure (h d : ℕ) (i : Fin h) :
    ∫ z, z i ∂unitBallPiMeasure h d = 0 :=
  integral_eq_zero_of_measurePreserving_neg (measurePreserving_neg_unitBallPiMeasure h d)
    fun _ ↦ rfl

/-- Each coordinate of a vector drawn from `unitSpherePiMeasure h d` has mean `0`. -/
theorem integral_coord_unitSpherePiMeasure (h d : ℕ) (i : Fin h) :
    ∫ v : Fin h → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (v i : EuclideanSpace ℝ (Fin d)) ∂unitSpherePiMeasure h d = 0 :=
  integral_eq_zero_of_measurePreserving_neg (measurePreserving_neg_unitSpherePiMeasure h d)
    fun _ ↦ rfl

end SupportAndSymmetry

end Optimization
