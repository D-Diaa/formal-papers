module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.Spectral.HolomorphicProjection
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Neumann Series, Differentiability of the Resolvent, and Riesz Projections

This module develops the Banach-space and Hilbert-space theory of the resolvent operator
`R(λ, T) = (λ I - T)⁻¹` for bounded linear operators `T : E →L[ℂ] E`, together with
circular-contour Dunford–Riesz spectral projections and perturbation stability, verified
under standard Lean axioms.

## Main declarations

* `NumericalAnalysis.DiffResolvent.resolventOperator`: the resolvent operator `(z I - T)⁻¹` on
  `E →L[ℂ] E`, with inverse and commutation identities.
* `NumericalAnalysis.DiffResolvent.mem_resolventSet_of_norm_sub_mul_lt`,
  `NumericalAnalysis.DiffResolvent.ball_inv_norm_subset_resolventSet`,
  `NumericalAnalysis.DiffResolvent.hasSum_resolventOperator_neumann`,
  `NumericalAnalysis.DiffResolvent.norm_resolventOperator_le_of_norm_sub_mul_lt`,
  `NumericalAnalysis.DiffResolvent.mem_resolventSet_of_op_norm_sub_mul_lt`,
  `NumericalAnalysis.DiffResolvent.hasSum_resolventOperator_perturb_neumann`,
  `NumericalAnalysis.DiffResolvent.norm_resolventOperator_perturb_sub_le`,
  `NumericalAnalysis.DiffResolvent.isOpen_resolventSet_clm`: Neumann-series openness,
  analytic expansion with local convergence radius `‖R(μ, T)‖⁻¹`, and operator-perturbation
  Neumann bounds.
* `NumericalAnalysis.DiffResolvent.firstResolvent_identity`,
  `NumericalAnalysis.DiffResolvent.secondResolvent_identity`,
  `NumericalAnalysis.DiffResolvent.firstSecondResolvent_identity`: the first and second Hilbert
  resolvent identities.
* `NumericalAnalysis.DiffResolvent.hasDerivAt_resolventOperator`,
  `NumericalAnalysis.DiffResolvent.differentiableOn_resolventOperator`,
  `NumericalAnalysis.DiffResolvent.analyticAt_resolventOperator`,
  `NumericalAnalysis.DiffResolvent.iteratedDeriv_resolventOperator`: complex differentiability,
  analyticity, and the higher-derivative formula `d^k/dλ^k R(λ, T) = (-1)^k k! R(λ, T)^{k+1}`.
* `NumericalAnalysis.DiffResolvent.resolvent_distToSpectrum_lowerBound`,
  `NumericalAnalysis.DiffResolvent.norm_resolventOperator_eq_inv_infDist_of_isStarNormal`:
  the general distance-to-spectrum lower bound `dist(λ, σ(T))⁻¹ ≤ ‖R(λ, T)‖` and exact
  equality for normal operators on complex Hilbert spaces.
* `NumericalAnalysis.DiffResolvent.rieszSpectralProjection`,
  `NumericalAnalysis.DiffResolvent.rieszSpectralProjection_idempotent`,
  `NumericalAnalysis.DiffResolvent.rieszSpectralProjection_comm`,
  `NumericalAnalysis.DiffResolvent.isCompl_range_ker_rieszSpectralProjection`,
  `NumericalAnalysis.DiffResolvent.spectrum_upperSemicontinuous`,
  `NumericalAnalysis.DiffResolvent.norm_rieszSpectralProjection_sub_le`,
  `NumericalAnalysis.DiffResolvent.continuousAt_rieszSpectralProjection`,
  `NumericalAnalysis.DiffResolvent.isUnit_intertwiner_of_norm_sub_lt_one`: Dunford–Riesz
  contour projections, invariant direct-sum splitting, spectral upper semicontinuity, and
  Kato intertwiners for small operator perturbations.
* `NumericalAnalysis.DiffResolvent.diagZeroTwo`,
  `NumericalAnalysis.DiffResolvent.diagZeroTwo_witness`,
  `NumericalAnalysis.DiffResolvent.nilpotentJordan`,
  `NumericalAnalysis.DiffResolvent.nilpotentJordan_sharpness_witness`: non-vacuity and sharpness
  witnesses on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

noncomputable section

namespace NumericalAnalysis.DiffResolvent

open Complex Metric
open scoped Topology

section ResolventBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **resolvent operator** `R(z, T) = (z I - T)⁻¹` of a bounded linear operator `T` at
`z : ℂ`, taking the totalized value `0` when `z ∈ spectrum ℂ T`. -/
def resolventOperator (T : E →L[ℂ] E) (z : ℂ) : E →L[ℂ] E :=
  _root_.resolvent T z

/-- Unfolding lemma for `resolventOperator`. -/
theorem resolventOperator_def (T : E →L[ℂ] E) (z : ℂ) :
    resolventOperator T z = _root_.resolvent T z := by
  rw [resolventOperator]

/-- On the spectrum, `resolventOperator` vanishes by convention. -/
@[simp]
theorem resolventOperator_zero_of_mem_spectrum {T : E →L[ℂ] E} {z : ℂ}
    (hz : z ∈ spectrum ℂ T) : resolventOperator T z = 0 := by
  rw [resolventOperator_def]
  exact spectrum.resolvent_zero_of_mem_spectrum hz

private lemma algebraMap_clm_eq_smul_one (z : ℂ) :
    algebraMap ℂ (E →L[ℂ] E) z = z • (1 : E →L[ℂ] E) :=
  Algebra.algebraMap_eq_smul_one z

/-- Left inverse identity `(z • 1 - T) * R(z, T) = 1` on the resolvent set. -/
theorem mul_resolventOperator_eq_one {T : E →L[ℂ] E} {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) :
    (z • (1 : E →L[ℂ] E) - T) * resolventOperator T z = 1 := by
  have hu := spectrum.mem_resolventSet_iff.mp hz
  rw [resolventOperator_def, spectrum.resolvent_eq hu, ← algebraMap_clm_eq_smul_one]
  have h : (hu.unit : E →L[ℂ] E) * ((hu.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = 1 := by
    exact_mod_cast hu.unit.mul_inv
  rwa [hu.unit_spec] at h

/-- Right inverse identity `R(z, T) * (z • 1 - T) = 1` on the resolvent set. -/
theorem resolventOperator_mul_eq_one {T : E →L[ℂ] E} {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) :
    resolventOperator T z * (z • (1 : E →L[ℂ] E) - T) = 1 := by
  have hu := spectrum.mem_resolventSet_iff.mp hz
  rw [resolventOperator_def, spectrum.resolvent_eq hu, ← algebraMap_clm_eq_smul_one]
  have h : ((hu.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (hu.unit : E →L[ℂ] E) = 1 := by
    exact_mod_cast hu.unit.inv_mul
  rwa [hu.unit_spec] at h

/-- Every resolvent commutes with `T`: `R(z, T) * T = T * R(z, T)`. -/
theorem resolventOperator_comm_operator {T : E →L[ℂ] E} {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) :
    resolventOperator T z * T = T * resolventOperator T z := by
  have hL := mul_resolventOperator_eq_one hz
  have hR := resolventOperator_mul_eq_one hz
  have hsub :
      resolventOperator T z * (z • (1 : E →L[ℂ] E) - T) =
        (z • (1 : E →L[ℂ] E) - T) * resolventOperator T z := hR.trans hL.symm
  simp only [mul_sub, sub_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one] at hsub
  exact sub_right_inj.mp hsub

/-- Two resolvents of the same operator commute: `R(λ, T) * R(μ, T) = R(μ, T) * R(λ, T)`. -/
theorem resolventOperator_comm {T : E →L[ℂ] E} {lam mu : ℂ}
    (hlam : lam ∈ resolventSet ℂ T) (hmu : mu ∈ resolventSet ℂ T) :
    resolventOperator T lam * resolventOperator T mu =
      resolventOperator T mu * resolventOperator T lam := by
  have hcomm :
      (lam • (1 : E →L[ℂ] E) - T) * (mu • (1 : E →L[ℂ] E) - T) =
        (mu • (1 : E →L[ℂ] E) - T) * (lam • (1 : E →L[ℂ] E) - T) := by
    simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, smul_sub, smul_smul]
    rw [mul_comm lam mu]
    abel
  have hulam := spectrum.mem_resolventSet_iff.mp hlam
  have humu := spectrum.mem_resolventSet_iff.mp hmu
  have hu : hulam.unit * humu.unit = humu.unit * hulam.unit := by
    apply Units.ext
    simpa only [Units.val_mul, IsUnit.unit_spec, algebraMap_clm_eq_smul_one] using hcomm
  have hinv := congrArg (fun u : (E →L[ℂ] E)ˣ ↦ ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) hu
  simp only [mul_inv_rev, Units.val_mul] at hinv
  rw [resolventOperator_def, resolventOperator_def, spectrum.resolvent_eq hlam,
    spectrum.resolvent_eq hmu]
  exact hinv.symm

end ResolventBasic

section NeumannSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma norm_smul_resolvent_lt_one {T : E →L[ℂ] E} {lam mu : ℂ}
    (hlt : ‖lam - mu‖ * ‖resolventOperator T mu‖ < 1) :
    ‖(mu - lam) • resolventOperator T mu‖ < 1 := by
  rwa [norm_smul, norm_sub_rev]

omit [CompleteSpace E] in
private lemma sub_op_eq_mul_oneSub {T : E →L[ℂ] E} {lam mu : ℂ}
    (hmu : mu ∈ resolventSet ℂ T) :
    algebraMap ℂ (E →L[ℂ] E) lam - T =
      (algebraMap ℂ (E →L[ℂ] E) mu - T) *
        (1 - (mu - lam) • resolventOperator T mu) := by
  rw [mul_sub, mul_one, algebraMap_clm_eq_smul_one, algebraMap_clm_eq_smul_one,
    Algebra.mul_smul_comm, mul_resolventOperator_eq_one hmu, sub_smul]
  abel

private lemma hasSum_pow_clm_inv_one_sub {x : E →L[ℂ] E} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ x ^ n) (Ring.inverse (1 - x)) := by
  have hsum : Summable (fun n : ℕ ↦ x ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖x‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg x) hx) fun n ↦ ?_
    rcases n with _ | n
    · simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' x (Nat.succ_pos n)
  have hu : IsUnit (1 - x) := (Units.oneSub x hx).isUnit
  have h1 : (∑' n : ℕ, x ^ n) * (1 - x) = 1 := hsum.tsum_pow_mul_one_sub
  have hinv : Ring.inverse (1 - x) = ∑' n : ℕ, x ^ n := by
    rw [← hu.unit_spec, Ring.inverse_unit]
    rw [← hu.unit_spec] at h1
    exact (hu.unit.eq_inv_of_mul_eq_one_right h1).symm
  rw [hinv]
  exact hsum.hasSum

private lemma ring_inverse_mul_unit {A : Type*} [Ring A] {a b : A}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  rw [← ha.unit_spec, ← hb.unit_spec, ← Units.val_mul, Ring.inverse_unit,
    Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul]

/-- **Neumann openness in the spectral parameter**: if `μ ∈ ρ(T)` and
`‖λ - μ‖ * ‖R(μ, T)‖ < 1`, then `λ ∈ ρ(T)`. -/
theorem mem_resolventSet_of_norm_sub_mul_lt {T : E →L[ℂ] E} {lam mu : ℂ}
    (hmu : mu ∈ resolventSet ℂ T)
    (hlt : ‖lam - mu‖ * ‖resolventOperator T mu‖ < 1) :
    lam ∈ resolventSet ℂ T := by
  rw [spectrum.mem_resolventSet_iff, sub_op_eq_mul_oneSub hmu]
  exact hmu.mul (Units.oneSub ((mu - lam) • resolventOperator T mu)
    (norm_smul_resolvent_lt_one hlt)).isUnit

/-- Local open ball containment inside the resolvent set:
`Metric.ball μ ‖R(μ, T)‖⁻¹ ⊆ ρ(T)`. -/
theorem ball_inv_norm_subset_resolventSet {T : E →L[ℂ] E} {mu : ℂ}
    (hmu : mu ∈ resolventSet ℂ T) :
    Metric.ball mu ‖resolventOperator T mu‖⁻¹ ⊆ resolventSet ℂ T := by
  intro lam hlam
  rw [Metric.mem_ball, dist_eq_norm] at hlam
  have hnorm_pos : 0 < ‖resolventOperator T mu‖ := by
    by_contra hle
    have h0 : ‖resolventOperator T mu‖ = 0 :=
      le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, inv_zero] at hlam
    exact (norm_nonneg (lam - mu)).not_gt hlam
  rw [inv_eq_one_div, lt_div_iff₀ hnorm_pos] at hlam
  exact mem_resolventSet_of_norm_sub_mul_lt hmu hlam

/-- **Neumann series for the resolvent in the spectral parameter**:
`R(λ, T) = ∑' n, (μ - λ)^n • R(μ, T)^{n+1}` whenever `‖λ - μ‖ * ‖R(μ, T)‖ < 1`. -/
theorem hasSum_resolventOperator_neumann {T : E →L[ℂ] E} {lam mu : ℂ}
    (hmu : mu ∈ resolventSet ℂ T)
    (hlt : ‖lam - mu‖ * ‖resolventOperator T mu‖ < 1) :
    HasSum (fun n : ℕ ↦ ((mu - lam) ^ n) • (resolventOperator T mu) ^ (n + 1))
      (resolventOperator T lam) := by
  have hx : ‖(mu - lam) • resolventOperator T mu‖ < 1 := norm_smul_resolvent_lt_one hlt
  have hsum_geom := hasSum_pow_clm_inv_one_sub hx
  have hmul : HasSum
      (fun n : ℕ ↦ ((mu - lam) • resolventOperator T mu) ^ n * resolventOperator T mu)
      (Ring.inverse (1 - (mu - lam) • resolventOperator T mu) * resolventOperator T mu) :=
    hsum_geom.mul_right (resolventOperator T mu)
  have hterm : (fun n : ℕ ↦ ((mu - lam) • resolventOperator T mu) ^ n * resolventOperator T mu) =
      (fun n : ℕ ↦ ((mu - lam) ^ n) • (resolventOperator T mu) ^ (n + 1)) := by
    ext n
    rw [smul_pow, Algebra.smul_mul_assoc, ← pow_succ]
  have hlim : Ring.inverse (1 - (mu - lam) • resolventOperator T mu) * resolventOperator T mu =
      resolventOperator T lam := by
    rw [resolventOperator_def, resolventOperator_def]
    change Ring.inverse (1 - (mu - lam) • resolventOperator T mu) *
        Ring.inverse (algebraMap ℂ (E →L[ℂ] E) mu - T) =
      Ring.inverse (algebraMap ℂ (E →L[ℂ] E) lam - T)
    conv_rhs => rw [sub_op_eq_mul_oneSub hmu]
    exact (ring_inverse_mul_unit hmu
      (Units.oneSub ((mu - lam) • resolventOperator T mu) hx).isUnit).symm
  rwa [hterm, hlim] at hmul

/-- Quantitative local norm bound on the resolvent from the Neumann series:
`‖R(λ, T)‖ ≤ ‖R(μ, T)‖ / (1 - ‖λ - μ‖ * ‖R(μ, T)‖)`. -/
theorem norm_resolventOperator_le_of_norm_sub_mul_lt {T : E →L[ℂ] E} {lam mu : ℂ}
    (hmu : mu ∈ resolventSet ℂ T)
    (hlt : ‖lam - mu‖ * ‖resolventOperator T mu‖ < 1) :
    ‖resolventOperator T lam‖ ≤
      ‖resolventOperator T mu‖ / (1 - ‖lam - mu‖ * ‖resolventOperator T mu‖) := by
  have hsum := hasSum_resolventOperator_neumann hmu hlt
  set r : ℝ := ‖lam - mu‖ * ‖resolventOperator T mu‖
  have hr0 : 0 ≤ r := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n * ‖resolventOperator T mu‖)
      (‖resolventOperator T mu‖ / (1 - r)) := by
    have hg := (hasSum_geometric_of_lt_one hr0 hlt).mul_right ‖resolventOperator T mu‖
    rwa [inv_mul_eq_div] at hg
  refine hsum.norm_le_of_bounded hgeom fun n ↦ ?_
  rw [norm_smul, norm_pow, norm_sub_rev]
  rcases n with _ | n
  · simp only [pow_zero, one_mul, zero_add, pow_one, le_rfl]
  · calc
      ‖lam - mu‖ ^ (n + 1) * ‖(resolventOperator T mu) ^ (n + 2)‖
        = ‖lam - mu‖ ^ (n + 1) *
            ‖(resolventOperator T mu) ^ (n + 1) * resolventOperator T mu‖ := by
            congr 2
      _ ≤ ‖lam - mu‖ ^ (n + 1) * (‖(resolventOperator T mu) ^ (n + 1)‖ *
            ‖resolventOperator T mu‖) := by
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ‖lam - mu‖ ^ (n + 1) * (‖resolventOperator T mu‖ ^ (n + 1) *
            ‖resolventOperator T mu‖) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_pow_le' _ (Nat.succ_pos n)) (norm_nonneg _))
            (pow_nonneg (norm_nonneg _) _)
      _ = r ^ (n + 1) * ‖resolventOperator T mu‖ := by
          rw [mul_pow, ← mul_assoc]

omit [CompleteSpace E] in
private lemma sub_perturb_eq_mul_oneSub {S T : E →L[ℂ] E} {mu : ℂ}
    (hmu : mu ∈ resolventSet ℂ T) :
    algebraMap ℂ (E →L[ℂ] E) mu - S =
      (algebraMap ℂ (E →L[ℂ] E) mu - T) *
        (1 - resolventOperator T mu * (S - T)) := by
  rw [mul_sub, mul_one, ← mul_assoc, algebraMap_clm_eq_smul_one,
    mul_resolventOperator_eq_one hmu, one_mul]
  abel

omit [CompleteSpace E] in
private lemma norm_resolvent_mul_diff_lt_one {S T : E →L[ℂ] E} {mu : ℂ}
    (hlt : ‖S - T‖ * ‖resolventOperator T mu‖ < 1) :
    ‖resolventOperator T mu * (S - T)‖ < 1 :=
  (norm_mul_le _ _).trans_lt (by rwa [mul_comm])

/-- **Operator-perturbation Neumann openness**: if `μ ∈ ρ(T)` and `‖S - T‖ * ‖R(μ, T)‖ < 1`,
then `μ ∈ ρ(S)`. -/
theorem mem_resolventSet_of_op_norm_sub_mul_lt {S T : E →L[ℂ] E} {mu : ℂ}
    (hmu : mu ∈ resolventSet ℂ T)
    (hlt : ‖S - T‖ * ‖resolventOperator T mu‖ < 1) :
    mu ∈ resolventSet ℂ S := by
  rw [spectrum.mem_resolventSet_iff, sub_perturb_eq_mul_oneSub hmu]
  exact hmu.mul (Units.oneSub (resolventOperator T mu * (S - T))
    (norm_resolvent_mul_diff_lt_one hlt)).isUnit

/-- **Operator-perturbation Neumann series**:
`R(μ, S) = ∑' n, (R(μ, T) * (S - T))^n * R(μ, T)` whenever `‖S - T‖ * ‖R(μ, T)‖ < 1`. -/
theorem hasSum_resolventOperator_perturb_neumann {S T : E →L[ℂ] E} {mu : ℂ}
    (hmu : mu ∈ resolventSet ℂ T)
    (hlt : ‖S - T‖ * ‖resolventOperator T mu‖ < 1) :
    HasSum (fun n : ℕ ↦ (resolventOperator T mu * (S - T)) ^ n * resolventOperator T mu)
      (resolventOperator S mu) := by
  have hx : ‖resolventOperator T mu * (S - T)‖ < 1 := norm_resolvent_mul_diff_lt_one hlt
  have hmul : HasSum
      (fun n : ℕ ↦ (resolventOperator T mu * (S - T)) ^ n * resolventOperator T mu)
      (Ring.inverse (1 - resolventOperator T mu * (S - T)) * resolventOperator T mu) :=
    (hasSum_pow_clm_inv_one_sub hx).mul_right (resolventOperator T mu)
  have hlim : Ring.inverse (1 - resolventOperator T mu * (S - T)) * resolventOperator T mu =
      resolventOperator S mu := by
    rw [resolventOperator_def, resolventOperator_def]
    change Ring.inverse (1 - resolventOperator T mu * (S - T)) *
        Ring.inverse (algebraMap ℂ (E →L[ℂ] E) mu - T) =
      Ring.inverse (algebraMap ℂ (E →L[ℂ] E) mu - S)
    conv_rhs => rw [sub_perturb_eq_mul_oneSub hmu]
    exact (ring_inverse_mul_unit hmu
      (Units.oneSub (resolventOperator T mu * (S - T)) hx).isUnit).symm
  rwa [hlim] at hmul

/-- Quantitative operator-perturbation resolvent bound:
`‖R(μ, S) - R(μ, T)‖ ≤ ‖S - T‖ * ‖R(μ, T)‖^2 / (1 - ‖S - T‖ * ‖R(μ, T)‖)`. -/
theorem norm_resolventOperator_perturb_sub_le {S T : E →L[ℂ] E} {mu : ℂ}
    (hmu : mu ∈ resolventSet ℂ T)
    (hlt : ‖S - T‖ * ‖resolventOperator T mu‖ < 1) :
    ‖resolventOperator S mu - resolventOperator T mu‖ ≤
      ‖S - T‖ * ‖resolventOperator T mu‖ ^ 2 /
        (1 - ‖S - T‖ * ‖resolventOperator T mu‖) := by
  have hsum := hasSum_resolventOperator_perturb_neumann hmu hlt
  have hsum_tail : HasSum
      (fun n : ℕ ↦ (resolventOperator T mu * (S - T)) ^ (n + 1) * resolventOperator T mu)
      (resolventOperator S mu - resolventOperator T mu) := by
    have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
      (resolventOperator T mu * (S - T)) ^ n * resolventOperator T mu)).mpr hsum
    simpa only [Finset.sum_range_one, pow_zero, one_mul] using hshift
  set r : ℝ := ‖S - T‖ * ‖resolventOperator T mu‖
  have hr0 : 0 ≤ r := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n * (‖S - T‖ * ‖resolventOperator T mu‖ ^ 2))
      (‖S - T‖ * ‖resolventOperator T mu‖ ^ 2 / (1 - r)) := by
    have hg := (hasSum_geometric_of_lt_one hr0 hlt).mul_right
      (‖S - T‖ * ‖resolventOperator T mu‖ ^ 2)
    rwa [inv_mul_eq_div] at hg
  refine hsum_tail.norm_le_of_bounded hgeom fun n ↦ ?_
  calc
    ‖(resolventOperator T mu * (S - T)) ^ (n + 1) * resolventOperator T mu‖
      ≤ ‖(resolventOperator T mu * (S - T)) ^ (n + 1)‖ * ‖resolventOperator T mu‖ :=
          norm_mul_le _ _
    _ ≤ ‖resolventOperator T mu * (S - T)‖ ^ (n + 1) * ‖resolventOperator T mu‖ :=
          mul_le_mul_of_nonneg_right (norm_pow_le' _ (Nat.succ_pos n)) (norm_nonneg _)
    _ ≤ (‖resolventOperator T mu‖ * ‖S - T‖) ^ (n + 1) * ‖resolventOperator T mu‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) (n + 1)) (norm_nonneg _)
    _ = r ^ n * (‖S - T‖ * ‖resolventOperator T mu‖ ^ 2) := by
          rw [mul_comm ‖resolventOperator T mu‖ ‖S - T‖, pow_succ]
          ring

/-- The resolvent set `resolventSet ℂ T` of a bounded operator on a complex Banach space is
open. -/
theorem isOpen_resolventSet_clm (T : E →L[ℂ] E) : IsOpen (resolventSet ℂ T) :=
  spectrum.isOpen_resolventSet T

end NeumannSeries

section ResolventIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **First Hilbert resolvent identity**:
`R(λ, T) - R(μ, T) = (μ - λ) • (R(λ, T) * R(μ, T))`. -/
theorem firstResolvent_identity {T : E →L[ℂ] E} {lam mu : ℂ}
    (hlam : lam ∈ resolventSet ℂ T) (hmu : mu ∈ resolventSet ℂ T) :
    resolventOperator T lam - resolventOperator T mu =
      (mu - lam) • (resolventOperator T lam * resolventOperator T mu) := by
  have hdiff :
      (mu • (1 : E →L[ℂ] E) - T) - (lam • (1 : E →L[ℂ] E) - T) =
        (mu - lam) • (1 : E →L[ℂ] E) := by
    rw [sub_smul]
    abel
  calc
    resolventOperator T lam - resolventOperator T mu
      = resolventOperator T lam * 1 - 1 * resolventOperator T mu := by rw [mul_one, one_mul]
    _ = resolventOperator T lam * ((mu • (1 : E →L[ℂ] E) - T) * resolventOperator T mu) -
          (resolventOperator T lam * (lam • (1 : E →L[ℂ] E) - T)) * resolventOperator T mu := by
          rw [mul_resolventOperator_eq_one hmu, resolventOperator_mul_eq_one hlam]
    _ = resolventOperator T lam *
          ((mu • (1 : E →L[ℂ] E) - T) - (lam • (1 : E →L[ℂ] E) - T)) *
            resolventOperator T mu := by noncomm_ring
    _ = (mu - lam) • (resolventOperator T lam * resolventOperator T mu) := by
          rw [hdiff, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]

/-- **Second Hilbert resolvent identity**:
`R(λ, S) - R(λ, T) = R(λ, S) * (S - T) * R(λ, T)`. -/
theorem secondResolvent_identity {S T : E →L[ℂ] E} {lam : ℂ}
    (hS : lam ∈ resolventSet ℂ S) (hT : lam ∈ resolventSet ℂ T) :
    resolventOperator S lam - resolventOperator T lam =
      resolventOperator S lam * (S - T) * resolventOperator T lam := by
  rw [resolventOperator_def, resolventOperator_def]
  exact spectrum.resolvent_sub_resolvent hS hT

/-- **Combined first and second Hilbert resolvent identities**. -/
theorem firstSecondResolvent_identity {S T : E →L[ℂ] E} {lam mu : ℂ}
    (hT_lam : lam ∈ resolventSet ℂ T) (hT_mu : mu ∈ resolventSet ℂ T)
    (hS_lam : lam ∈ resolventSet ℂ S) :
    (resolventOperator T lam - resolventOperator T mu =
      (mu - lam) • (resolventOperator T lam * resolventOperator T mu)) ∧
    (resolventOperator S lam - resolventOperator T lam =
      resolventOperator S lam * (S - T) * resolventOperator T lam) :=
  ⟨firstResolvent_identity hT_lam hT_mu, secondResolvent_identity hS_lam hT_lam⟩

end ResolventIdentities

section HolomorphicResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma continuousOn_resolventOperator (T : E →L[ℂ] E) :
    ContinuousOn (resolventOperator T) (resolventSet ℂ T) := by
  intro z hz
  have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - T) := hz
  have hca : ContinuousAt Ring.inverse (algebraMap ℂ (E →L[ℂ] E) z - T) := by
    simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hu.unit
  have hcomp : ContinuousWithinAt
      (Ring.inverse ∘ fun w : ℂ ↦ algebraMap ℂ (E →L[ℂ] E) w - T)
      (resolventSet ℂ T) z :=
    ContinuousAt.comp_continuousWithinAt
      (f := fun w : ℂ ↦ algebraMap ℂ (E →L[ℂ] E) w - T) (g := Ring.inverse) hca
      (((algebraMapCLM ℂ (E →L[ℂ] E)).continuous.sub continuous_const).continuousWithinAt)
  rwa [show Ring.inverse ∘ (fun w : ℂ ↦ algebraMap ℂ (E →L[ℂ] E) w - T) = resolventOperator T by
    funext w; rw [resolventOperator_def]; rfl] at hcomp

/-- Complex derivative of the resolvent: `d/dλ R(λ, T) = -R(λ, T)^2` on `ρ(T)`. -/
theorem hasDerivAt_resolventOperator {T : E →L[ℂ] E} {lam : ℂ}
    (hlam : lam ∈ resolventSet ℂ T) :
    HasDerivAt (resolventOperator T) (-(resolventOperator T lam ^ 2)) lam := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : ContinuousAt (resolventOperator T) lam :=
    (continuousOn_resolventOperator T).continuousAt
      ((isOpen_resolventSet_clm T).mem_nhds hlam)
  have htend : Filter.Tendsto
      (fun z : ℂ ↦ -(resolventOperator T z * resolventOperator T lam))
      (𝓝[≠] lam) (𝓝 (-(resolventOperator T lam ^ 2))) := by
    rw [sq]
    exact (hcont.mul continuousAt_const).neg.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hmem : ∀ᶠ z in 𝓝[≠] lam, z ∈ resolventSet ℂ T :=
    nhdsWithin_le_nhds ((isOpen_resolventSet_clm T).mem_nhds hlam)
  filter_upwards [hmem, self_mem_nhdsWithin] with z hz hzne
  have hne : z - lam ≠ 0 := sub_ne_zero.mpr hzne
  rw [slope_def_module, firstResolvent_identity hz hlam, ← neg_sub z lam, neg_smul,
    smul_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The resolvent `λ ↦ R(λ, T)` is complex differentiable on `resolventSet ℂ T`. -/
theorem differentiableOn_resolventOperator (T : E →L[ℂ] E) :
    DifferentiableOn ℂ (resolventOperator T) (resolventSet ℂ T) :=
  fun _ hz ↦ (hasDerivAt_resolventOperator hz).differentiableAt.differentiableWithinAt

/-- The resolvent `λ ↦ R(λ, T)` is analytic at every `λ ∈ resolventSet ℂ T`. -/
theorem analyticAt_resolventOperator {T : E →L[ℂ] E} {lam : ℂ}
    (hlam : lam ∈ resolventSet ℂ T) :
    AnalyticAt ℂ (resolventOperator T) lam :=
  (differentiableOn_resolventOperator T).analyticAt
    ((isOpen_resolventSet_clm T).mem_nhds hlam)

private lemma hasDerivAt_resolventOperator_pow {T : E →L[ℂ] E} (m : ℕ) {lam : ℂ}
    (hlam : lam ∈ resolventSet ℂ T) :
    HasDerivAt (fun w ↦ resolventOperator T w ^ (m + 1))
      (-(((m + 1 : ℕ) : ℂ) • resolventOperator T lam ^ (m + 2))) lam := by
  induction m with
  | zero =>
    simpa only [zero_add, pow_one, Nat.cast_one, one_smul] using
      hasDerivAt_resolventOperator hlam
  | succ m ih =>
    have hmul : HasDerivAt
        (fun w ↦ resolventOperator T w ^ (m + 1) * resolventOperator T w)
        ((-(((m + 1 : ℕ) : ℂ) • resolventOperator T lam ^ (m + 2))) *
            resolventOperator T lam +
          resolventOperator T lam ^ (m + 1) * (-(resolventOperator T lam ^ 2))) lam :=
      ih.mul (hasDerivAt_resolventOperator hlam)
    have hfn : (fun w ↦ resolventOperator T w ^ (m + 1) * resolventOperator T w) =
        (fun w ↦ resolventOperator T w ^ (m + 2)) := by
      funext w
      exact (pow_succ (resolventOperator T w) (m + 1)).symm
    have hder : (-(((m + 1 : ℕ) : ℂ) • resolventOperator T lam ^ (m + 2))) *
          resolventOperator T lam +
        resolventOperator T lam ^ (m + 1) * (-(resolventOperator T lam ^ 2)) =
        -(((m + 2 : ℕ) : ℂ) • resolventOperator T lam ^ (m + 3)) := by
      rw [neg_mul, mul_neg, Algebra.smul_mul_assoc, ← pow_succ, ← pow_add,
        show m + 1 + 2 = m + 3 by omega, ← neg_add,
        ← one_smul ℂ (resolventOperator T lam ^ (m + 3)),
        smul_smul, mul_one, ← add_smul, one_smul]
      congr 2
      push_cast
      ring
    rwa [hfn, hder] at hmul

/-- **Higher-order Cauchy derivatives of the resolvent**:
`d^k/dλ^k R(λ, T) = (-1)^k k! R(λ, T)^{k+1}` for all `λ ∈ ρ(T)` and `k : ℕ`. -/
theorem iteratedDeriv_resolventOperator {T : E →L[ℂ] E} {lam : ℂ}
    (hlam : lam ∈ resolventSet ℂ T) (k : ℕ) :
    iteratedDeriv k (resolventOperator T) lam =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ)) • (resolventOperator T lam) ^ (k + 1) := by
  induction k generalizing lam with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      one_smul, zero_add, pow_one]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv k (resolventOperator T)) =ᶠ[𝓝 lam]
        (fun z ↦ ((-1 : ℂ) ^ k * (k.factorial : ℂ)) • (resolventOperator T z) ^ (k + 1)) := by
      filter_upwards [(isOpen_resolventSet_clm T).mem_nhds hlam] with z hz
      exact ih hz
    rw [hev.deriv_eq]
    have hder := (hasDerivAt_resolventOperator_pow k hlam).const_smul
      ((-1 : ℂ) ^ k * (k.factorial : ℂ))
    change deriv (fun z ↦ ((-1 : ℂ) ^ k * (k.factorial : ℂ)) •
        (resolventOperator T z) ^ (k + 1)) lam = _
    rw [show (fun z ↦ ((-1 : ℂ) ^ k * (k.factorial : ℂ)) •
        (resolventOperator T z) ^ (k + 1)) =
        (((-1 : ℂ) ^ k * (k.factorial : ℂ)) • fun w ↦ resolventOperator T w ^ (k + 1)) from rfl]
    rw [hder.deriv, smul_neg, smul_smul, ← neg_smul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

end HolomorphicResolvent

section DistanceToSpectrum

/-- For any nonzero Banach space and `λ ∈ ρ(T)`, the distance `Metric.infDist λ (σ(T))`
is strictly positive. -/
theorem pos_infDist_spectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E} {lam : ℂ}
    (hlam : lam ∈ resolventSet ℂ T) :
    0 < Metric.infDist lam (spectrum ℂ T) := by
  have hne : (spectrum ℂ T).Nonempty := spectrum.nonempty T
  rw [← Metric.infDist_pos_iff_notMem_closure hne, (spectrum.isClosed T).closure_eq]
  exact spectrum.notMem_iff.mpr hlam

/-- **General distance-to-spectrum resolvent lower bound**:
`dist(λ, σ(T))⁻¹ ≤ ‖R(λ, T)‖` for `λ ∈ ρ(T)` on any nontrivial complex Banach space. -/
theorem resolvent_distToSpectrum_lowerBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E} {lam : ℂ}
    (hlam : lam ∈ resolventSet ℂ T) :
    (Metric.infDist lam (spectrum ℂ T))⁻¹ ≤ ‖resolventOperator T lam‖ := by
  have hne : (spectrum ℂ T).Nonempty := spectrum.nonempty T
  have hR_ne : resolventOperator T lam ≠ 0 := by
    intro h0
    have h1 := mul_resolventOperator_eq_one hlam
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hR_pos : 0 < ‖resolventOperator T lam‖ := norm_pos_iff.mpr hR_ne
  have hball := ball_inv_norm_subset_resolventSet hlam
  have hdist : ‖resolventOperator T lam‖⁻¹ ≤ Metric.infDist lam (spectrum ℂ T) := by
    rw [Metric.le_infDist hne]
    intro μ hμ
    by_contra hlt
    have hlt' : dist μ lam < ‖resolventOperator T lam‖⁻¹ := by
      rw [dist_comm]
      exact not_le.mp hlt
    exact hμ (hball (Metric.mem_ball.mpr hlt'))
  exact inv_le_of_inv_le₀ hR_pos hdist

/-- Equivalent multiplicative form of the lower bound: `1 ≤ dist(λ, σ(T)) * ‖R(λ, T)‖`. -/
theorem one_le_infDist_mul_norm_resolventOperator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] {T : E →L[ℂ] E} {lam : ℂ}
    (hlam : lam ∈ resolventSet ℂ T) :
    1 ≤ Metric.infDist lam (spectrum ℂ T) * ‖resolventOperator T lam‖ := by
  have hpos := pos_infDist_spectrum hlam
  have hle := resolvent_distToSpectrum_lowerBound hlam
  calc
    1 = Metric.infDist lam (spectrum ℂ T) * (Metric.infDist lam (spectrum ℂ T))⁻¹ :=
        (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ Metric.infDist lam (spectrum ℂ T) * ‖resolventOperator T lam‖ :=
        mul_le_mul_of_nonneg_left hle hpos.le

private lemma isStarNormal_unit_inv {A : Type*} [Ring A] [StarRing A] (u : Aˣ)
    (hu : IsStarNormal (u : A)) :
    IsStarNormal ((u⁻¹ : Aˣ) : A) := by
  refine ⟨?_⟩
  let v : A := star ((u⁻¹ : Aˣ) : A)
  have hv1 : v * star (u : A) = 1 := by
    simp only [v, ← star_mul, Units.mul_inv, star_one]
  have hv2 : star (u : A) * v = 1 := by
    simp only [v, ← star_mul, Units.inv_mul, star_one]
  have hcomm : star (u : A) * (u : A) = (u : A) * star (u : A) := hu.star_comm_self
  have hstep : star (u : A) * ((u⁻¹ : Aˣ) : A) = ((u⁻¹ : Aˣ) : A) * star (u : A) := by
    calc
      star (u : A) * ((u⁻¹ : Aˣ) : A)
        = ((u⁻¹ : Aˣ) : A) * ((u : A) * star (u : A)) * ((u⁻¹ : Aˣ) : A) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : Aˣ) : A) * (star (u : A) * (u : A)) * ((u⁻¹ : Aˣ) : A) := by rw [← hcomm]
      _ = ((u⁻¹ : Aˣ) : A) * star (u : A) * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
            simp only [mul_assoc]
      _ = ((u⁻¹ : Aˣ) : A) * star (u : A) := by rw [Units.mul_inv, mul_one]
  change v * ((u⁻¹ : Aˣ) : A) = ((u⁻¹ : Aˣ) : A) * v
  calc
    v * ((u⁻¹ : Aˣ) : A)
      = (v * ((u⁻¹ : Aˣ) : A)) * (star (u : A) * v) := by rw [hv2, mul_one]
    _ = v * (((u⁻¹ : Aˣ) : A) * star (u : A)) * v := by simp only [mul_assoc]
    _ = v * (star (u : A) * ((u⁻¹ : Aˣ) : A)) * v := by rw [← hstep]
    _ = (v * star (u : A)) * (((u⁻¹ : Aˣ) : A) * v) := by simp only [mul_assoc]
    _ = ((u⁻¹ : Aˣ) : A) * v := by rw [hv1, one_mul]

private lemma isStarNormal_algebraMap_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) [IsStarNormal T] (lam : ℂ) :
    IsStarNormal (algebraMap ℂ (H →L[ℂ] H) lam - T) := by
  have hscalar : IsStarNormal (algebraMap ℂ (H →L[ℂ] H) lam) := by
    refine ⟨?_⟩
    rw [algebraMap_clm_eq_smul_one, star_smul, star_one]
    exact ((Commute.one_left (1 : H →L[ℂ] H)).smul_left (star lam)).smul_right lam
  have hcomm : Commute (algebraMap ℂ (H →L[ℂ] H) lam) (star T) := by
    rw [algebraMap_clm_eq_smul_one]
    exact (Commute.one_left (star T)).smul_left lam
  exact hcomm.isStarNormal_sub

private lemma isStarNormal_resolventOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} [IsStarNormal T]
    {lam : ℂ} (hlam : lam ∈ resolventSet ℂ T) :
    IsStarNormal (resolventOperator T lam) := by
  have hu := spectrum.mem_resolventSet_iff.mp hlam
  have hnorm_u : IsStarNormal (hu.unit : H →L[ℂ] H) := by
    rw [hu.unit_spec]
    exact isStarNormal_algebraMap_sub T lam
  rw [resolventOperator_def, spectrum.resolvent_eq hu]
  exact isStarNormal_unit_inv hu.unit hnorm_u

section

open scoped Pointwise

private lemma spectrum_resolventOperator_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : E →L[ℂ] E} {lam : ℂ} (hlam : lam ∈ resolventSet ℂ T) :
    spectrum ℂ (resolventOperator T lam) = (({lam} : Set ℂ) - spectrum ℂ T)⁻¹ := by
  have hu := spectrum.mem_resolventSet_iff.mp hlam
  rw [resolventOperator_def, spectrum.resolvent_eq hu, ← spectrum.map_inv hu.unit,
    hu.unit_spec, ← spectrum.singleton_sub_eq T lam]

/-- **Normal Hilbert-space resolvent norm equality**: for a normal bounded operator `T` on a
nontrivial complex Hilbert space `H` and `λ ∈ ρ(T)`,
`‖R(λ, T)‖ = dist(λ, σ(T))⁻¹`. -/
theorem norm_resolventOperator_eq_inv_infDist_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {T : H →L[ℂ] H} [IsStarNormal T] {lam : ℂ} (hlam : lam ∈ resolventSet ℂ T) :
    ‖resolventOperator T lam‖ = (Metric.infDist lam (spectrum ℂ T))⁻¹ := by
  have hR_normal : IsStarNormal (resolventOperator T lam) :=
    isStarNormal_resolventOperator hlam
  have hsr : spectralRadius ℂ (resolventOperator T lam) = ‖resolventOperator T lam‖₊ :=
    @IsStarNormal.spectralRadius_eq_nnNorm (H →L[ℂ] H) _ (resolventOperator T lam) hR_normal
  obtain ⟨w, hw_mem, hw_sr⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (spectrum.nonempty (resolventOperator T lam))
  rw [spectrum_resolventOperator_eq hlam] at hw_mem
  have hw_inv : w⁻¹ ∈ ({lam} : Set ℂ) - spectrum ℂ T := Set.mem_inv.mp hw_mem
  obtain ⟨a, ha_mem, μ, hμ_mem, haz⟩ := Set.mem_sub.mp hw_inv
  have ha_eq : a = lam := Set.mem_singleton_iff.mp ha_mem
  have hw_eq : w = (lam - μ)⁻¹ := by rw [← inv_inv w, ← haz, ha_eq]
  have hnorm_w : ‖resolventOperator T lam‖ = ‖w‖ := by
    have htoReal := congrArg ENNReal.toReal (hw_sr.trans hsr)
    simpa only [ENNReal.coe_toReal, coe_nnNorm] using htoReal.symm
  have hupper : ‖resolventOperator T lam‖ ≤ (Metric.infDist lam (spectrum ℂ T))⁻¹ := by
    rw [hnorm_w, hw_eq, norm_inv, ← dist_eq_norm]
    exact inv_anti₀ (pos_infDist_spectrum hlam) (Metric.infDist_le_dist_of_mem hμ_mem)
  exact le_antisymm hupper (resolvent_distToSpectrum_lowerBound hlam)

end

end DistanceToSpectrum

section RieszProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **circular-contour Dunford–Riesz spectral projection**
`P = (2πi)⁻¹ ∮_{C(c, R)} R(z, T) dz`. -/
def rieszSpectralProjection (T : E →L[ℂ] E) (c : ℂ) (R : ℝ) : E →L[ℂ] E :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, R), resolventOperator T z

/-- Unfolding lemma for `rieszSpectralProjection`. -/
theorem rieszSpectralProjection_def (T : E →L[ℂ] E) (c : ℂ) (R : ℝ) :
    rieszSpectralProjection T c R =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, R), resolventOperator T z := by
  rw [rieszSpectralProjection]

private lemma rieszSpectralProjection_eq_circleRiesz (T : E →L[ℂ] E) (c : ℂ) (R : ℝ) :
    rieszSpectralProjection T c R = ContinuousLinearMap.circleRieszProjection T c R := by
  rw [rieszSpectralProjection_def, ContinuousLinearMap.circleRieszProjection_def]
  simp only [resolventOperator_def]

variable [CompleteSpace E]

/-- Idempotence of the Dunford–Riesz spectral projection `P * P = P` when `0 < R` and
`sphere c R ⊆ ρ(T)`. -/
theorem rieszSpectralProjection_idempotent {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) :
    rieszSpectralProjection T c R * rieszSpectralProjection T c R =
      rieszSpectralProjection T c R := by
  rw [rieszSpectralProjection_eq_circleRiesz]
  exact ContinuousLinearMap.circleRieszProjection_mul_self hR hres

/-- Pointwise idempotence `P (P x) = P x`. -/
theorem rieszSpectralProjection_apply_idem {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) (x : E) :
    rieszSpectralProjection T c R (rieszSpectralProjection T c R x) =
      rieszSpectralProjection T c R x := by
  change (rieszSpectralProjection T c R * rieszSpectralProjection T c R) x =
    rieszSpectralProjection T c R x
  rw [rieszSpectralProjection_idempotent hR hres]

/-- Commutation of the Dunford–Riesz spectral projection with `T`: `P * T = T * P`. -/
theorem rieszSpectralProjection_comm {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) :
    rieszSpectralProjection T c R * T = T * rieszSpectralProjection T c R := by
  rw [rieszSpectralProjection_eq_circleRiesz]
  exact ContinuousLinearMap.circleRieszProjection_mul_comm hR hres

/-- `T`-invariance of the spectral subspace `range P`. -/
theorem map_range_rieszSpectralProjection_le {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) :
    (LinearMap.range (rieszSpectralProjection T c R).toLinearMap).map T.toLinearMap ≤
      LinearMap.range (rieszSpectralProjection T c R).toLinearMap := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨T x, ?_⟩
  have hcomm := congrArg (fun f : E →L[ℂ] E ↦ f x) (rieszSpectralProjection_comm hR hres)
  exact hcomm

/-- `T`-invariance of the complementary spectral subspace `ker P`. -/
theorem map_ker_rieszSpectralProjection_le {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) :
    (LinearMap.ker (rieszSpectralProjection T c R).toLinearMap).map T.toLinearMap ≤
      LinearMap.ker (rieszSpectralProjection T c R).toLinearMap := by
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ LinearMap.ker (rieszSpectralProjection T c R).toLinearMap at hx
  rw [LinearMap.mem_ker] at hx ⊢
  change rieszSpectralProjection T c R x = 0 at hx
  change rieszSpectralProjection T c R (T x) = 0
  have hcomm := congrArg (fun f : E →L[ℂ] E ↦ f x) (rieszSpectralProjection_comm hR hres)
  change (rieszSpectralProjection T c R * T) x = 0
  rw [hcomm]
  change T (rieszSpectralProjection T c R x) = 0
  rw [hx, map_zero]

/-- Direct-sum splitting `E = range P ⊕ ker P` for the Dunford–Riesz projection. -/
theorem isCompl_range_ker_rieszSpectralProjection {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) :
    IsCompl (LinearMap.range (rieszSpectralProjection T c R).toLinearMap)
      (LinearMap.ker (rieszSpectralProjection T c R).toLinearMap) := by
  constructor
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨fun ⟨⟨y, hy⟩, hx⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨⟨0, map_zero _⟩, map_zero _⟩⟩
    rw [← hy, ← rieszSpectralProjection_apply_idem hR hres y, hy, hx]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsplit : x = rieszSpectralProjection T c R x + (x - rieszSpectralProjection T c R x) := by
      abel
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
    rw [LinearMap.mem_ker]
    change rieszSpectralProjection T c R (x - rieszSpectralProjection T c R x) = 0
    rw [map_sub, rieszSpectralProjection_apply_idem hR hres, sub_self]

/-- Explicit decomposition `x = P x + (x - P x)` with `P x ∈ range P` and `x - P x ∈ ker P`. -/
theorem rieszSpectralProjection_decomp {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) (x : E) :
    x = rieszSpectralProjection T c R x + (x - rieszSpectralProjection T c R x) ∧
      rieszSpectralProjection T c R x ∈
        LinearMap.range (rieszSpectralProjection T c R).toLinearMap ∧
      x - rieszSpectralProjection T c R x ∈
        LinearMap.ker (rieszSpectralProjection T c R).toLinearMap := by
  refine ⟨by abel, ⟨x, rfl⟩, ?_⟩
  rw [LinearMap.mem_ker]
  change rieszSpectralProjection T c R (x - rieszSpectralProjection T c R x) = 0
  rw [map_sub, rieszSpectralProjection_apply_idem hR hres, sub_self]

/-- **Upper semicontinuity of the spectrum** `T ↦ σ(T)` on `E →L[ℂ] E`. -/
theorem spectrum_upperSemicontinuous :
    UpperHemicontinuous (spectrum ℂ : (E →L[ℂ] E) → Set ℂ) :=
  upperHemicontinuous_spectrum (𝕜 := ℂ) (A := E →L[ℂ] E)

/-- Persistence of spectral separation along a circle under small operator perturbations:
if `sphere c R ⊆ ρ(T)`, `‖R(z, T)‖ ≤ M` on `sphere c R`, and `M * ‖S - T‖ < 1`, then
`sphere c R ⊆ ρ(S)`. -/
theorem sphere_subset_resolventSet_of_norm_sub_lt {S T : E →L[ℂ] E} {c : ℂ} {R M : ℝ}
    (hres : Metric.sphere c R ⊆ resolventSet ℂ T)
    (hM : ∀ z ∈ Metric.sphere c R, ‖resolventOperator T z‖ ≤ M)
    (hST : M * ‖S - T‖ < 1) :
    Metric.sphere c R ⊆ resolventSet ℂ S := by
  intro z hz
  have hTz : ‖resolventOperator T z‖ ≤ M := hM z hz
  have hlt : ‖S - T‖ * ‖resolventOperator T z‖ < 1 :=
    (mul_le_mul_of_nonneg_left hTz (norm_nonneg _)).trans_lt (by rwa [mul_comm])
  exact mem_resolventSet_of_op_norm_sub_mul_lt (hres hz) hlt

/-- Existence of a uniform perturbation radius preserving `sphere c R ⊆ ρ(S)`. -/
theorem exists_pos_sphere_subset_resolventSet {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : E →L[ℂ] E}, ‖S - T‖ < δ → Metric.sphere c R ⊆ resolventSet ℂ S := by
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn
    ((continuousOn_resolventOperator T).mono hres)
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (hM (c + R) (by simp [abs_of_nonneg hR]))
  refine ⟨(M + 1)⁻¹, by positivity, fun {S} hS ↦ ?_⟩
  refine sphere_subset_resolventSet_of_norm_sub_lt hres hM ?_
  calc
    M * ‖S - T‖ < (M + 1) * (M + 1)⁻¹ :=
      mul_lt_mul' (by linarith) hS (norm_nonneg _) (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- **Quantitative perturbation bound for the Riesz spectral projection**:
`‖P_S - P_T‖ ≤ R * M^2 * ‖S - T‖ / (1 - M * ‖S - T‖)`. -/
theorem norm_rieszSpectralProjection_sub_le {S T : E →L[ℂ] E} {c : ℂ} {R M : ℝ}
    (hR : 0 ≤ R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T)
    (hM : ∀ z ∈ Metric.sphere c R, ‖resolventOperator T z‖ ≤ M)
    (hST : M * ‖S - T‖ < 1) :
    ‖rieszSpectralProjection S c R - rieszSpectralProjection T c R‖ ≤
      R * M ^ 2 * ‖S - T‖ / (1 - M * ‖S - T‖) := by
  have hresS := sphere_subset_resolventSet_of_norm_sub_lt hres hM hST
  have hcontT : ContinuousOn (resolventOperator T) (Metric.sphere c R) :=
    (continuousOn_resolventOperator T).mono hres
  have hcontS : ContinuousOn (resolventOperator S) (Metric.sphere c R) :=
    (continuousOn_resolventOperator S).mono hresS
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (hM (c + R) (by simp [abs_of_nonneg hR]))
  have hden_pos : 0 < 1 - M * ‖S - T‖ := sub_pos.mpr hST
  rw [rieszSpectralProjection_def, rieszSpectralProjection_def, ← smul_sub,
    ← circleIntegral.integral_sub (hcontS.circleIntegrable hR) (hcontT.circleIntegrable hR)]
  have hpt : ∀ z ∈ Metric.sphere c R,
      ‖resolventOperator S z - resolventOperator T z‖ ≤
        M ^ 2 * ‖S - T‖ / (1 - M * ‖S - T‖) := by
    intro z hz
    have hRz : ‖resolventOperator T z‖ ≤ M := hM z hz
    have hltz : ‖S - T‖ * ‖resolventOperator T z‖ < 1 :=
      (mul_le_mul_of_nonneg_left hRz (norm_nonneg _)).trans_lt (by rwa [mul_comm])
    have hbd := norm_resolventOperator_perturb_sub_le (hres hz) hltz
    have hnum : ‖S - T‖ * ‖resolventOperator T z‖ ^ 2 ≤ M ^ 2 * ‖S - T‖ := by
      rw [mul_comm (M ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hRz 2) (norm_nonneg _)
    have hden : 1 - M * ‖S - T‖ ≤ 1 - ‖S - T‖ * ‖resolventOperator T z‖ := by
      linarith [mul_le_mul_of_nonneg_left hRz (norm_nonneg (S - T))]
    exact hbd.trans (div_le_div₀ (by positivity) hnum hden_pos hden)
  have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hpt
  calc
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(c, R), (resolventOperator S z - resolventOperator T z)‖
      ≤ R * (M ^ 2 * ‖S - T‖ / (1 - M * ‖S - T‖)) := hci
    _ = R * M ^ 2 * ‖S - T‖ / (1 - M * ‖S - T‖) := by ring

/-- **Continuity of the Riesz projection in the operator** at `T` when `sphere c R ⊆ ρ(T)`. -/
theorem continuousAt_rieszSpectralProjection {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) :
    ContinuousAt (fun S ↦ rieszSpectralProjection S c R) T := by
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn
    ((continuousOn_resolventOperator T).mono hres)
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (hM (c + R) (by simp [abs_of_nonneg hR]))
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := 2 * R * M ^ 2 + 1
  have hC : 0 < C := by positivity
  refine ⟨min (1 / (2 * (M + 1))) (ε / (2 * C)), by positivity, fun {S} hS ↦ ?_⟩
  rw [dist_eq_norm] at hS ⊢
  have hS1 : ‖S - T‖ < 1 / (2 * (M + 1)) := hS.trans_le (min_le_left _ _)
  have hS2 : ‖S - T‖ < ε / (2 * C) := hS.trans_le (min_le_right _ _)
  have hST_half : M * ‖S - T‖ < 1 / 2 := by
    calc
      M * ‖S - T‖ ≤ (M + 1) * ‖S - T‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M + 1) * (1 / (2 * (M + 1))) := mul_lt_mul_of_pos_left hS1 (by positivity)
      _ = 1 / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
  have hbound := norm_rieszSpectralProjection_sub_le hR hres hM (hST_half.trans (by norm_num))
  have hden : 1 / 2 ≤ 1 - M * ‖S - T‖ := by linarith
  calc
    ‖rieszSpectralProjection S c R - rieszSpectralProjection T c R‖
      ≤ R * M ^ 2 * ‖S - T‖ / (1 - M * ‖S - T‖) := hbound
    _ ≤ R * M ^ 2 * ‖S - T‖ / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = (2 * R * M ^ 2) * ‖S - T‖ := by ring
    _ ≤ C * ‖S - T‖ := mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (norm_nonneg _)
    _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hS2 hC
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε

private lemma idempotent_intertwiner_prod {A : Type*} [Ring A] {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (P * Q + (1 - P) * (1 - Q)) * (Q * P + (1 - Q) * (1 - P)) = 1 - (P - Q) ^ 2 := by
  have h1Q : (1 - Q) * (1 - Q) = 1 - Q := by
    calc
      (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = 1 - Q := by rw [hQ]; abel
  have hmid : (P * Q + (1 - P) * (1 - Q)) * (Q * P + (1 - Q) * (1 - P)) =
      P * Q * P + (1 - P) * (1 - Q) * (1 - P) := by
    calc
      (P * Q + (1 - P) * (1 - Q)) * (Q * P + (1 - Q) * (1 - P))
        = P * (Q * Q) * P + P * (Q - Q * Q) * (1 - P) +
            (1 - P) * (Q - Q * Q) * P + (1 - P) * ((1 - Q) * (1 - Q)) * (1 - P) := by
              noncomm_ring
      _ = P * Q * P + (1 - P) * (1 - Q) * (1 - P) := by
          simp only [hQ, h1Q, sub_self, mul_zero, zero_mul, add_zero]
  have h1P : (1 - P) * (1 - Q) * (1 - P) =
      1 - P - Q + P * Q + Q * P - P * Q * P := by
    calc
      (1 - P) * (1 - Q) * (1 - P)
        = (1 - P - Q + P * Q) * (1 - P) := by noncomm_ring
      _ = 1 - P - Q + P * Q - P + P * P + Q * P - P * Q * P := by noncomm_ring
      _ = 1 - P - Q + P * Q + Q * P - P * Q * P := by rw [hP]; abel
  have hsq : (P - Q) ^ 2 = P - P * Q - Q * P + Q := by
    rw [sq]
    calc
      (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
      _ = P - P * Q - Q * P + Q := by rw [hP, hQ]
  rw [hmid, h1P, hsq]
  abel

/-- **Kato intertwiner for close idempotents**: whenever `P * P = P`, `Q * Q = Q`, and
`‖Q - P‖ < 1`, the operator `U = P * Q + (1 - P) * (1 - Q)` is a unit satisfying
`U * Q = P * U`. -/
theorem isUnit_intertwiner_of_norm_sub_lt_one {P Q : E →L[ℂ] E}
    (hP : P * P = P) (hQ : Q * Q = Q) (hlt : ‖Q - P‖ < 1) :
    IsUnit (P * Q + (1 - P) * (1 - Q)) ∧
      (P * Q + (1 - P) * (1 - Q)) * Q = P * (P * Q + (1 - P) * (1 - Q)) := by
  let U : E →L[ℂ] E := P * Q + (1 - P) * (1 - Q)
  let V : E →L[ℂ] E := Q * P + (1 - Q) * (1 - P)
  have hUV : U * V = 1 - (P - Q) ^ 2 := idempotent_intertwiner_prod hP hQ
  have hVU : V * U = 1 - (P - Q) ^ 2 := by
    have h := idempotent_intertwiner_prod hQ hP
    rwa [show (Q - P) ^ 2 = (P - Q) ^ 2 by rw [← neg_sub P Q, neg_sq]] at h
  have hnorm_sq : ‖(P - Q) ^ 2‖ < 1 := by
    have hPQ : ‖P - Q‖ < 1 := by rwa [norm_sub_rev]
    calc
      ‖(P - Q) ^ 2‖ ≤ ‖P - Q‖ ^ 2 := norm_pow_le' (P - Q) (by norm_num)
      _ < 1 ^ 2 := pow_lt_pow_left₀ hPQ (norm_nonneg _) (by norm_num)
      _ = 1 := one_pow 2
  have hw : IsUnit (1 - (P - Q) ^ 2) := (Units.oneSub ((P - Q) ^ 2) hnorm_sq).isUnit
  let w : (E →L[ℂ] E)ˣ := hw.unit
  have hw_spec : (w : E →L[ℂ] E) = 1 - (P - Q) ^ 2 := hw.unit_spec
  have hw_mul : (w : E →L[ℂ] E) * ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = 1 := by
    exact_mod_cast w.mul_inv
  have hw_inv : ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (w : E →L[ℂ] E) = 1 := by
    exact_mod_cast w.inv_mul
  have hcomm_w : (w : E →L[ℂ] E) * V = V * (w : E →L[ℂ] E) := by
    calc
      (w : E →L[ℂ] E) * V = (U * V) * V := by rw [hw_spec, ← hUV]
      _ = (V * U) * V := by rw [hUV, ← hVU]
      _ = V * (U * V) := mul_assoc _ _ _
      _ = V * (w : E →L[ℂ] E) := by rw [hUV, hw_spec]
  have hcomm_winv : ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * V =
      V * ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by
    calc
      ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * V
        = ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) *
            (V * ((w : E →L[ℂ] E) * ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E))) := by
            rw [hw_mul, mul_one]
      _ = (((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * ((w : E →L[ℂ] E) * V)) *
            ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by rw [hcomm_w]; simp only [mul_assoc]
      _ = V * ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by rw [← mul_assoc, hw_inv, one_mul]
  have hu : IsUnit U := by
    refine ⟨⟨U, V * ((w⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E), ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, hUV, ← hw_spec, hw_mul]
    · rw [← hcomm_winv, mul_assoc, hVU, ← hw_spec, hw_inv]
  refine ⟨hu, ?_⟩
  calc
    (P * Q + (1 - P) * (1 - Q)) * Q = P * (Q * Q) + (1 - P) * (Q - Q * Q) := by noncomm_ring
    _ = P * Q := by rw [hQ, sub_self, mul_zero, add_zero]
    _ = (P * P) * Q + (P - P * P) * (1 - Q) := by rw [hP, sub_self, zero_mul, add_zero]
    _ = P * (P * Q + (1 - P) * (1 - Q)) := by noncomm_ring

/-- Corollary: close Riesz projections have isomorphic spectral subspaces
`range P_S ≃ₗ[ℂ] range P_T`. -/
theorem rieszSpectralProjection_intertwiner_of_norm_sub_lt_one {S T : E →L[ℂ] E} {c : ℂ}
    {R : ℝ} (hR : 0 < R) (hresT : Metric.sphere c R ⊆ resolventSet ℂ T)
    (hresS : Metric.sphere c R ⊆ resolventSet ℂ S)
    (hlt : ‖rieszSpectralProjection S c R - rieszSpectralProjection T c R‖ < 1) :
    Nonempty (LinearMap.range (rieszSpectralProjection S c R).toLinearMap ≃ₗ[ℂ]
      LinearMap.range (rieszSpectralProjection T c R).toLinearMap) := by
  set P := rieszSpectralProjection T c R
  set Q := rieszSpectralProjection S c R
  have hP := rieszSpectralProjection_idempotent hR hresT
  have hQ := rieszSpectralProjection_idempotent hR hresS
  obtain ⟨⟨u, hu⟩, hinter⟩ := isUnit_intertwiner_of_norm_sub_lt_one hP hQ hlt
  have hU_eq : (u : E →L[ℂ] E) = P * Q + (1 - P) * (1 - Q) := hu
  have hu_inv : ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (u : E →L[ℂ] E) = 1 := by
    exact_mod_cast u.inv_mul
  have hu_mul : (u : E →L[ℂ] E) * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = 1 := by
    exact_mod_cast u.mul_inv
  have hinv_inter : Q * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) =
      ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * P := by
    calc
      Q * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
        = (((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (u : E →L[ℂ] E)) *
            (Q * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) := by rw [hu_inv, one_mul]
      _ = ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * ((u : E →L[ℂ] E) * Q) *
            ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by simp only [mul_assoc]
      _ = ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (P * (u : E →L[ℂ] E)) *
            ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := by rw [hU_eq, hinter]
      _ = ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * P *
            ((u : E →L[ℂ] E) * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) := by simp only [mul_assoc]
      _ = ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * P := by rw [hu_mul, mul_one]
  refine ⟨{
    toFun := fun x ↦ ⟨(u : E →L[ℂ] E) x.1, by
      rcases x with ⟨_, y, rfl⟩
      refine ⟨(u : E →L[ℂ] E) y, ?_⟩
      change (P * (u : E →L[ℂ] E)) y = ((u : E →L[ℂ] E) * Q) y
      rw [hU_eq, hinter]⟩
    map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
    map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1)
    invFun := fun x ↦ ⟨((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) x.1, by
      rcases x with ⟨_, y, rfl⟩
      refine ⟨((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y, ?_⟩
      change (Q * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) y =
        (((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * P) y
      rw [hinv_inter]⟩
    left_inv := fun x ↦ Subtype.ext (by
      change (((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (u : E →L[ℂ] E)) x.1 = x.1
      rw [hu_inv]; rfl)
    right_inv := fun x ↦ Subtype.ext (by
      change ((u : E →L[ℂ] E) * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) x.1 = x.1
      rw [hu_mul]; rfl) }⟩

end RieszProjection

section Witnesses

/-- Concrete normal `2 × 2` diagonal operator `diag(0, 2)` on `EuclideanSpace ℂ (Fin 2)`. -/
def diagZeroTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![(0 : ℂ), 0; 0, 2]

/-- Unfolding lemma for `diagZeroTwo`. -/
theorem diagZeroTwo_def :
    diagZeroTwo = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![(0 : ℂ), 0; 0, 2] := by
  rw [diagZeroTwo]

private lemma diagZeroTwo_apply_e0 :
    diagZeroTwo (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 := by
  ext i
  rw [diagZeroTwo_def, Matrix.toEuclideanCLM_toLp]
  fin_cases i <;> simp [Matrix.mulVec]

private lemma diagZeroTwo_apply_e1 :
    diagZeroTwo (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
      (2 : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
  ext i
  rw [diagZeroTwo_def, Matrix.toEuclideanCLM_toLp]
  fin_cases i <;> simp [Matrix.mulVec]

/-- Normality of `diagZeroTwo` (in fact it is self-adjoint). -/
theorem diagZeroTwo_isStarNormal : IsStarNormal diagZeroTwo := by
  have hsa : IsSelfAdjoint diagZeroTwo := by
    rw [diagZeroTwo_def, IsSelfAdjoint, ← map_star]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact hsa.isStarNormal

private lemma diagZeroTwo_resolvent_eq {z : ℂ} (hz0 : z ≠ 0) (hz2 : z ≠ 2) :
    z ∈ resolventSet ℂ diagZeroTwo ∧
      resolventOperator diagZeroTwo z =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![z⁻¹, 0; 0, (z - 2)⁻¹] := by
  let Rz := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![z⁻¹, 0; 0, (z - 2)⁻¹]
  have hsub : z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - diagZeroTwo =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![z, 0; 0, z - 2] := by
    rw [diagZeroTwo_def, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)),
      ← map_smul, ← map_sub]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hL : (z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - diagZeroTwo) *
      Rz = 1 := by
    rw [hsub, ← map_mul, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, mul_inv_cancel₀ hz0, mul_inv_cancel₀ (sub_ne_zero.mpr hz2)]
  have hR : Rz *
      (z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - diagZeroTwo) = 1 := by
    rw [hsub, ← map_mul, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, inv_mul_cancel₀ hz0, inv_mul_cancel₀ (sub_ne_zero.mpr hz2)]
  have hres : z ∈ resolventSet ℂ diagZeroTwo :=
    spectrum.mem_resolventSet_of_left_right_inverse
      (by simpa [algebraMap_clm_eq_smul_one] using hL)
      (by simpa [algebraMap_clm_eq_smul_one] using hR)
  refine ⟨hres, ?_⟩
  rw [← mul_one (resolventOperator diagZeroTwo z), ← hL, ← mul_assoc,
    resolventOperator_mul_eq_one hres, one_mul]

/-- Spectrum of `diagZeroTwo` is `{0, 2}`. -/
theorem spectrum_diagZeroTwo : spectrum ℂ diagZeroTwo = {(0 : ℂ), 2} := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra hne
    push Not at hne
    exact hz (diagZeroTwo_resolvent_eq hne.1 hne.2).1
  · rintro (rfl | rfl)
    · intro hunit
      have h0 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        f (EuclideanSpace.basisFun (Fin 2) ℂ 0))
        ((spectrum.mem_resolventSet_iff.mp hunit).unit.inv_mul)
      change (↑(spectrum.mem_resolventSet_iff.mp hunit).unit⁻¹ :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 0 -
            diagZeroTwo) (EuclideanSpace.basisFun (Fin 2) ℂ 0)) =
        EuclideanSpace.basisFun (Fin 2) ℂ 0 at h0
      have hzero0 : (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 0 -
          diagZeroTwo) (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 := by
        rw [map_zero, zero_sub]
        change -diagZeroTwo (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0
        rw [diagZeroTwo_apply_e0, neg_zero]
      rw [hzero0, map_zero] at h0
      exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0 h0.symm
    · intro hunit
      have h2 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        f (EuclideanSpace.basisFun (Fin 2) ℂ 1))
        ((spectrum.mem_resolventSet_iff.mp hunit).unit.inv_mul)
      change (↑(spectrum.mem_resolventSet_iff.mp hunit).unit⁻¹ :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 2 -
            diagZeroTwo) (EuclideanSpace.basisFun (Fin 2) ℂ 1)) =
        EuclideanSpace.basisFun (Fin 2) ℂ 1 at h2
      have hzero : (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 2 -
          diagZeroTwo) (EuclideanSpace.basisFun (Fin 2) ℂ 1) = 0 := by
        rw [algebraMap_clm_eq_smul_one]
        change (2 : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ 1 -
          diagZeroTwo (EuclideanSpace.basisFun (Fin 2) ℂ 1) = 0
        rw [diagZeroTwo_apply_e1, sub_self]
      rw [hzero, map_zero] at h2
      exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 1 h2.symm

/-- Non-vacuity and normal-equality witness on `diagZeroTwo`: the Riesz projection on `C(0, 1)`
separates `0` from `2` (`P ≠ 0`, `P ≠ 1`, `P^2 = P`), and `‖R(1, diagZeroTwo)‖ =
  dist(1, σ(diagZeroTwo))⁻¹`. -/
theorem diagZeroTwo_witness :
    Metric.sphere (0 : ℂ) 1 ⊆ resolventSet ℂ diagZeroTwo ∧
      rieszSpectralProjection diagZeroTwo 0 1 ≠ 0 ∧
      rieszSpectralProjection diagZeroTwo 0 1 ≠ 1 ∧
      rieszSpectralProjection diagZeroTwo 0 1 * rieszSpectralProjection diagZeroTwo 0 1 =
        rieszSpectralProjection diagZeroTwo 0 1 ∧
      ‖resolventOperator diagZeroTwo 1‖ =
        (Metric.infDist (1 : ℂ) (spectrum ℂ diagZeroTwo))⁻¹ := by
  have hsphere : Metric.sphere (0 : ℂ) 1 ⊆ resolventSet ℂ diagZeroTwo := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hz2 : z ≠ 2 := fun h ↦ by simp [h] at hz
    exact (diagZeroTwo_resolvent_eq hz0 hz2).1
  have h1res : (1 : ℂ) ∈ resolventSet ℂ diagZeroTwo :=
    (diagZeroTwo_resolvent_eq one_ne_zero (by norm_num)).1
  have hidem := rieszSpectralProjection_idempotent (zero_lt_one) hsphere
  have heval : ∀ (x : EuclideanSpace ℂ (Fin 2)),
      rieszSpectralProjection diagZeroTwo 0 1 x =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ z in C(0, 1), resolventOperator diagZeroTwo z x := by
    intro x
    rw [rieszSpectralProjection_def]
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∮ z in C(0, 1), resolventOperator diagZeroTwo z) x = _
    congr 1
    exact ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) x).circleIntegral_comp_comm
      ((continuousOn_resolventOperator diagZeroTwo).mono hsphere |>.circleIntegrable
        zero_le_one)).symm
  have hPe0 : rieszSpectralProjection diagZeroTwo 0 1
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
    rw [heval]
    have hcongr : ∮ z in C(0, 1), resolventOperator diagZeroTwo z
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
        ∮ z in C(0, 1), (z - 0)⁻¹ • (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
      have hz2 : z ≠ 2 := fun h ↦ by simp [h] at hz
      rw [(diagZeroTwo_resolvent_eq hz0 hz2).2]
      ext i
      rw [Matrix.toEuclideanCLM_toLp]
      fin_cases i <;> simp [Matrix.mulVec]
    rw [hcongr,
      (differentiableOn_const (EuclideanSpace.basisFun (Fin 2) ℂ 0)).circleIntegral_sub_inv_smul
        (by simp)]
    rw [smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  have hPe1 : rieszSpectralProjection diagZeroTwo 0 1
      (EuclideanSpace.basisFun (Fin 2) ℂ 1) = 0 := by
    rw [heval]
    have hcongr : ∮ z in C(0, 1), resolventOperator diagZeroTwo z
        (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
        ∮ z in C(0, 1), (z - 2)⁻¹ • (EuclideanSpace.basisFun (Fin 2) ℂ 1) := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
      have hz2 : z ≠ 2 := fun h ↦ by simp [h] at hz
      rw [(diagZeroTwo_resolvent_eq hz0 hz2).2]
      ext i
      rw [Matrix.toEuclideanCLM_toLp]
      fin_cases i <;> simp [Matrix.mulVec]
    have hdiff : DifferentiableOn ℂ
        (fun z : ℂ ↦ (z - 2)⁻¹ • (EuclideanSpace.basisFun (Fin 2) ℂ 1))
        (Metric.closedBall 0 1) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hne : z - 2 ≠ 0 := by
        intro h
        have : z = 2 := sub_eq_zero.mp h
        rw [this] at hz
        norm_num at hz
      exact (((differentiableAt_id.sub_const (2 : ℂ)).inv hne).smul_const _).differentiableWithinAt
    have hdiff_cl : DifferentiableOn ℂ
        (fun z : ℂ ↦ (z - 2)⁻¹ • (EuclideanSpace.basisFun (Fin 2) ℂ 1))
        (closure (Metric.ball 0 1)) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    rw [hcongr, hdiff_cl.diffContOnCl.circleIntegral_eq_zero zero_le_one, smul_zero]
  have hne0 : rieszSpectralProjection diagZeroTwo 0 1 ≠ 0 := by
    intro h0
    have heq := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      f (EuclideanSpace.basisFun (Fin 2) ℂ 0)) h0
    change rieszSpectralProjection diagZeroTwo 0 1 (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 at heq
    rw [hPe0] at heq
    exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0 heq
  have hne1 : rieszSpectralProjection diagZeroTwo 0 1 ≠ 1 := by
    intro h1
    have heq := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      f (EuclideanSpace.basisFun (Fin 2) ℂ 1)) h1
    change rieszSpectralProjection diagZeroTwo 0 1 (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
      EuclideanSpace.basisFun (Fin 2) ℂ 1 at heq
    rw [hPe1] at heq
    exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 1 heq.symm
  have : IsStarNormal diagZeroTwo := diagZeroTwo_isStarNormal
  exact ⟨hsphere, hne0, hne1, hidem,
    norm_resolventOperator_eq_inv_infDist_of_isStarNormal h1res⟩

/-- Concrete non-normal `2 × 2` nilpotent Jordan block `J` (`J e₀ = 0`, `J e₁ = e₀`). -/
def nilpotentJordan : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![(0 : ℂ), 1; 0, 0]

/-- Unfolding lemma for `nilpotentJordan`. -/
theorem nilpotentJordan_def :
    nilpotentJordan = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![(0 : ℂ), 1; 0, 0] := by
  rw [nilpotentJordan]

private lemma nilpotentJordan_sq : nilpotentJordan * nilpotentJordan = 0 := by
  rw [nilpotentJordan_def, ← map_mul, ← map_zero (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma nilpotentJordan_apply_e0 :
    nilpotentJordan (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 := by
  ext i
  rw [nilpotentJordan_def, Matrix.toEuclideanCLM_toLp]
  fin_cases i <;> simp [Matrix.mulVec]

private lemma nilpotentJordan_apply_e1 :
    nilpotentJordan (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
      EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  ext i
  rw [nilpotentJordan_def, Matrix.toEuclideanCLM_toLp]
  fin_cases i <;> simp [Matrix.mulVec]

/-- **Sharpness witness for normality**: for the non-normal nilpotent Jordan block `J`,
`σ(J) = {0}` and `dist(1, σ(J))⁻¹ = 1 < √2 ≤ ‖R(1, J)‖`. -/
theorem nilpotentJordan_sharpness_witness :
    spectrum ℂ nilpotentJordan = {(0 : ℂ)} ∧
      (1 : ℂ) ∈ resolventSet ℂ nilpotentJordan ∧
      (Metric.infDist (1 : ℂ) (spectrum ℂ nilpotentJordan))⁻¹ <
        ‖resolventOperator nilpotentJordan 1‖ := by
  have hres_nz : ∀ {z : ℂ}, z ≠ 0 → z ∈ resolventSet ℂ nilpotentJordan ∧
      resolventOperator nilpotentJordan z = z⁻¹ • 1 + (z ^ 2)⁻¹ • nilpotentJordan := by
    intro z hz
    let Rz : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      z⁻¹ • 1 + (z ^ 2)⁻¹ • nilpotentJordan
    have hcoeff : z * (z ^ 2)⁻¹ = z⁻¹ := by field_simp [hz]
    have hcoeff' : (z ^ 2)⁻¹ * z = z⁻¹ := by rw [mul_comm, hcoeff]
    have hL : (z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
        nilpotentJordan) * Rz = 1 := by
      dsimp only [Rz]
      rw [mul_add, sub_mul, sub_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
        smul_smul, mul_inv_cancel₀ hz, one_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        one_mul, mul_one, smul_smul, Algebra.mul_smul_comm, nilpotentJordan_sq, smul_zero,
        sub_zero, hcoeff]
      abel
    have hR : Rz * (z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
        nilpotentJordan) = 1 := by
      dsimp only [Rz]
      rw [add_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
        smul_smul, inv_mul_cancel₀ hz, one_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        mul_one, one_mul, smul_smul, Algebra.smul_mul_assoc, nilpotentJordan_sq, smul_zero,
        sub_zero, hcoeff]
      abel
    have hres : z ∈ resolventSet ℂ nilpotentJordan :=
      spectrum.mem_resolventSet_of_left_right_inverse
        (by simpa [algebraMap_clm_eq_smul_one] using hL)
        (by simpa [algebraMap_clm_eq_smul_one] using hR)
    refine ⟨hres, ?_⟩
    conv_lhs =>
      rw [← mul_one (resolventOperator nilpotentJordan z), ← hL, ← mul_assoc,
        resolventOperator_mul_eq_one hres, one_mul]
  have hspec : spectrum ℂ nilpotentJordan = {(0 : ℂ)} := by
    ext z
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hz
      by_contra hne
      exact hz (hres_nz hne).1
    · rintro rfl hunit
      have h0 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        f (EuclideanSpace.basisFun (Fin 2) ℂ 0))
        ((spectrum.mem_resolventSet_iff.mp hunit).unit.inv_mul)
      change (↑(spectrum.mem_resolventSet_iff.mp hunit).unit⁻¹ :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 0 -
            nilpotentJordan) (EuclideanSpace.basisFun (Fin 2) ℂ 0)) =
        EuclideanSpace.basisFun (Fin 2) ℂ 0 at h0
      have hzero0 : (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 0 -
          nilpotentJordan) (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 := by
        rw [map_zero, zero_sub]
        change -nilpotentJordan (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0
        rw [nilpotentJordan_apply_e0, neg_zero]
      rw [hzero0, map_zero] at h0
      exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0 h0.symm
  obtain ⟨h1res, hR1⟩ := hres_nz one_ne_zero
  simp only [inv_one, one_pow, one_smul] at hR1
  have hinf : (Metric.infDist (1 : ℂ) (spectrum ℂ nilpotentJordan))⁻¹ = 1 := by
    rw [hspec, Metric.infDist_singleton]
    norm_num
  have hnorm_lt : 1 < ‖resolventOperator nilpotentJordan 1‖ := by
    let e1 := EuclideanSpace.basisFun (Fin 2) ℂ 1
    have he1_norm : ‖e1‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 1
    have hJe1 : resolventOperator nilpotentJordan 1 e1 =
        EuclideanSpace.basisFun (Fin 2) ℂ 1 + EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
      rw [hR1]
      change EuclideanSpace.basisFun (Fin 2) ℂ 1 +
        nilpotentJordan (EuclideanSpace.basisFun (Fin 2) ℂ 1) = _
      rw [nilpotentJordan_apply_e1]
    have hsq : ‖resolventOperator nilpotentJordan 1 e1‖ ^ 2 = 2 := by
      rw [hJe1, PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
      norm_num
    have hgt1 : 1 < ‖resolventOperator nilpotentJordan 1 e1‖ := by
      nlinarith [norm_nonneg (resolventOperator nilpotentJordan 1 e1)]
    calc
      1 < ‖resolventOperator nilpotentJordan 1 e1‖ := hgt1
      _ ≤ ‖resolventOperator nilpotentJordan 1‖ * ‖e1‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖resolventOperator nilpotentJordan 1‖ := by rw [he1_norm, mul_one]
  exact ⟨hspec, h1res, hinf ▸ hnorm_lt⟩

end Witnesses

end NumericalAnalysis.DiffResolvent

end
