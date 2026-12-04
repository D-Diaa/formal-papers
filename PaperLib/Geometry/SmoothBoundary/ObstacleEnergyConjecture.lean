module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Obstacle Energy Minimizer Non-Uniqueness Locus and Hausdorff Dimension Conjecture

This module defines the canonical obstacle-avoiding `H¹` Dirichlet energy problem for curves in
`EuclideanSpace ℝ (Fin n)` outside a domain `O`, states the open Hausdorff-dimension conjecture
of Lee and Lee (2023) for the non-uniqueness endpoint locus `S₂`, and establishes unconditional
base cases under standard Lean axioms when connecting line segments avoid the obstacle `O`:

1. `EuclideanGeometry.obstacleCurveEnergy`, `EuclideanGeometry.obstacleAdmissibleSet`,
   `EuclideanGeometry.IsObstacleEnergyMinimizer`, `EuclideanGeometry.obstacleNonUniqueMinimizerSet`:
   Dirichlet energy functional, `H¹(I, ℝⁿ)` exterior-admissible curves, energy minimizers, and
   non-uniqueness endpoint locus.
2. `EuclideanGeometry.NonUniqueMinimizerHausdorffDimConjecture`: for `2 ≤ n`, a smooth connected
   convex bounded domain `O ⊆ ℝⁿ`, and `p ∈ (closure O)ᶜ`, the non-uniqueness locus satisfies
   `dimH (obstacleNonUniqueMinimizerSet O p) ≤ n - 1`.
3. `EuclideanGeometry.not_mem_obstacleNonUniqueMinimizerSet_of_disjoint_segment`,
   `EuclideanGeometry.obstacleNonUniqueMinimizerSet_eq_empty_of_forall_disjoint`,
   `EuclideanGeometry.dimH_obstacleNonUniqueMinimizerSet_le_of_forall_disjoint`,
   `EuclideanGeometry.dimH_obstacleNonUniqueMinimizerSet_empty_le`: unconditional proofs when
   joining segments are disjoint from `O` (in particular for `O = ∅`).

## Main declarations

* `EuclideanGeometry.obstacleCurveEnergy`
* `EuclideanGeometry.obstacleAdmissibleSet`
* `EuclideanGeometry.IsObstacleEnergyMinimizer`
* `EuclideanGeometry.obstacleNonUniqueMinimizerSet`
* `EuclideanGeometry.NonUniqueMinimizerHausdorffDimConjecture`
* `EuclideanGeometry.not_mem_obstacleNonUniqueMinimizerSet_of_disjoint_segment`
* `EuclideanGeometry.obstacleNonUniqueMinimizerSet_eq_empty_of_forall_disjoint`
* `EuclideanGeometry.dimH_obstacleNonUniqueMinimizerSet_le_of_forall_disjoint`
* `EuclideanGeometry.dimH_obstacleNonUniqueMinimizerSet_empty_le`

## References

* K.-A. Lee and T. Lee, *On the uniqueness of energy-minimizing curves in constrained spaces*,
  2023 (Section 6, Conjecture).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace unitInterval

namespace EuclideanGeometry

section VariationalSetup

variable {n : ℕ}

/-- Dirichlet energy `∫ t in 0..1, ‖(IccExtend u)'(t)‖^2` of a curve `u : I → ℝⁿ`. -/
def obstacleCurveEnergy (u : unitInterval → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖deriv (Set.IccExtend (zero_le_one' ℝ) u) t‖ ^ 2

/-- Definitional unfolding of `obstacleCurveEnergy`. -/
theorem obstacleCurveEnergy_def (u : unitInterval → EuclideanSpace ℝ (Fin n)) :
    obstacleCurveEnergy u =
      ∫ t in (0 : ℝ)..1, ‖deriv (Set.IccExtend (zero_le_one' ℝ) u) t‖ ^ 2 := by
  rfl

/-- The Dirichlet energy `obstacleCurveEnergy u` is always nonnegative. -/
theorem obstacleCurveEnergy_nonneg (u : unitInterval → EuclideanSpace ℝ (Fin n)) :
    0 ≤ obstacleCurveEnergy u := by
  rw [obstacleCurveEnergy_def]
  exact intervalIntegral.integral_nonneg (zero_le_one' ℝ) fun _ _ ↦ sq_nonneg _

/-- Admissible `H¹(I, ℝⁿ)` curves joining `p` to `q` outside the obstacle `O ⊆ ℝⁿ`. -/
def obstacleAdmissibleSet (O : Set (EuclideanSpace ℝ (Fin n)))
    (p q : EuclideanSpace ℝ (Fin n)) :
    Set (unitInterval → EuclideanSpace ℝ (Fin n)) :=
  {u |
    AbsolutelyContinuousOnInterval (Set.IccExtend (zero_le_one' ℝ) u) 0 1 ∧
      MeasureTheory.MemLp (deriv (Set.IccExtend (zero_le_one' ℝ) u)) 2
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      u 0 = p ∧ u 1 = q ∧ ∀ t : unitInterval, u t ∈ Oᶜ}

/-- Definitional unfolding of `obstacleAdmissibleSet`. -/
theorem obstacleAdmissibleSet_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (p q : EuclideanSpace ℝ (Fin n)) :
    obstacleAdmissibleSet O p q =
      {u |
        AbsolutelyContinuousOnInterval (Set.IccExtend (zero_le_one' ℝ) u) 0 1 ∧
          MeasureTheory.MemLp (deriv (Set.IccExtend (zero_le_one' ℝ) u)) 2
            (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
          u 0 = p ∧ u 1 = q ∧ ∀ t : unitInterval, u t ∈ Oᶜ} := by
  rfl

/-- Membership characterization for `obstacleAdmissibleSet`. -/
@[simp, grind =]
theorem mem_obstacleAdmissibleSet_iff {O : Set (EuclideanSpace ℝ (Fin n))}
    {p q : EuclideanSpace ℝ (Fin n)} {u : unitInterval → EuclideanSpace ℝ (Fin n)} :
    u ∈ obstacleAdmissibleSet O p q ↔
      AbsolutelyContinuousOnInterval (Set.IccExtend (zero_le_one' ℝ) u) 0 1 ∧
        MeasureTheory.MemLp (deriv (Set.IccExtend (zero_le_one' ℝ) u)) 2
          (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
        u 0 = p ∧ u 1 = q ∧ ∀ t : unitInterval, u t ∈ Oᶜ := by
  rfl

/-- `IsObstacleEnergyMinimizer O p q u` states that `u` belongs to `obstacleAdmissibleSet O p q` and
minimizes `obstacleCurveEnergy` over `obstacleAdmissibleSet O p q`. -/
def IsObstacleEnergyMinimizer (O : Set (EuclideanSpace ℝ (Fin n)))
    (p q : EuclideanSpace ℝ (Fin n)) (u : unitInterval → EuclideanSpace ℝ (Fin n)) : Prop :=
  u ∈ obstacleAdmissibleSet O p q ∧
    ∀ v ∈ obstacleAdmissibleSet O p q, obstacleCurveEnergy u ≤ obstacleCurveEnergy v

/-- Definitional unfolding of `IsObstacleEnergyMinimizer`. -/
theorem isObstacleEnergyMinimizer_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (p q : EuclideanSpace ℝ (Fin n)) (u : unitInterval → EuclideanSpace ℝ (Fin n)) :
    IsObstacleEnergyMinimizer O p q u ↔
      u ∈ obstacleAdmissibleSet O p q ∧
        ∀ v ∈ obstacleAdmissibleSet O p q, obstacleCurveEnergy u ≤ obstacleCurveEnergy v := by
  rfl

/-- Equivalence characterization for `IsObstacleEnergyMinimizer`. -/
@[simp, grind =]
theorem isObstacleEnergyMinimizer_iff {O : Set (EuclideanSpace ℝ (Fin n))}
    {p q : EuclideanSpace ℝ (Fin n)} {u : unitInterval → EuclideanSpace ℝ (Fin n)} :
    IsObstacleEnergyMinimizer O p q u ↔
      u ∈ obstacleAdmissibleSet O p q ∧
        ∀ v ∈ obstacleAdmissibleSet O p q, obstacleCurveEnergy u ≤ obstacleCurveEnergy v := by
  rfl

/-- Non-uniqueness locus `S₂` for fixed basepoint `p`: endpoints `q ∈ (closure O)ᶜ` admitting at
least two distinct obstacle energy minimizers from `p` to `q`. -/
def obstacleNonUniqueMinimizerSet (O : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {q ∈ (closure O)ᶜ |
    ∃ u₁ u₂, IsObstacleEnergyMinimizer O p q u₁ ∧ IsObstacleEnergyMinimizer O p q u₂ ∧ u₁ ≠ u₂}

/-- Definitional unfolding of `obstacleNonUniqueMinimizerSet`. -/
theorem obstacleNonUniqueMinimizerSet_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    obstacleNonUniqueMinimizerSet O p =
      {q ∈ (closure O)ᶜ |
        ∃ u₁ u₂,
          IsObstacleEnergyMinimizer O p q u₁ ∧ IsObstacleEnergyMinimizer O p q u₂ ∧ u₁ ≠ u₂} := by
  rfl

/-- Membership characterization for `obstacleNonUniqueMinimizerSet`. -/
@[simp, grind =]
theorem mem_obstacleNonUniqueMinimizerSet_iff {O : Set (EuclideanSpace ℝ (Fin n))}
    {p q : EuclideanSpace ℝ (Fin n)} :
    q ∈ obstacleNonUniqueMinimizerSet O p ↔
      q ∈ (closure O)ᶜ ∧
        ∃ u₁ u₂,
          IsObstacleEnergyMinimizer O p q u₁ ∧ IsObstacleEnergyMinimizer O p q u₂ ∧ u₁ ≠ u₂ := by
  rfl

end VariationalSetup

section OpenConjecture

/-- **Lee–Lee Hausdorff Dimension Conjecture** (2023): for every `2 ≤ n`, every smooth bounded
connected convex domain `O ⊆ ℝⁿ`, and every basepoint `p ∈ (closure O)ᶜ`, the set of endpoints
`q ∈ (closure O)ᶜ` with non-unique energy minimizers in `Oᶜ` has Hausdorff dimension at most
`n - 1`. -/
def NonUniqueMinimizerHausdorffDimConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃O : Set (EuclideanSpace ℝ (Fin n))⦄,
    TauCeti.PDE.IsSmoothConnectedDomain O → Convex ℝ O →
    ∀ p ∈ (closure O)ᶜ, dimH (obstacleNonUniqueMinimizerSet O p) ≤ ((n - 1 : ℕ) : ℝ≥0∞)

/-- Definitional unfolding of `NonUniqueMinimizerHausdorffDimConjecture`. -/
theorem nonUniqueMinimizerHausdorffDimConjecture_def :
    NonUniqueMinimizerHausdorffDimConjecture ↔
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃O : Set (EuclideanSpace ℝ (Fin n))⦄,
        TauCeti.PDE.IsSmoothConnectedDomain O → Convex ℝ O →
        ∀ p ∈ (closure O)ᶜ, dimH (obstacleNonUniqueMinimizerSet O p) ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
  rfl

end OpenConjecture

section BaseCases

variable {n : ℕ}

private def linearSegCurve (p q : EuclideanSpace ℝ (Fin n)) :
    unitInterval → EuclideanSpace ℝ (Fin n) :=
  fun t ↦ (1 - (t : ℝ)) • p + (t : ℝ) • q

private lemma eqOn_ext_linearSegCurve (p q : EuclideanSpace ℝ (Fin n)) :
    Set.EqOn (Set.IccExtend (zero_le_one' ℝ) (linearSegCurve p q))
      (fun t : ℝ ↦ p + t • (q - p)) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
  rw [Set.IccExtend_of_mem (zero_le_one' ℝ) _ ht]
  change (1 - t) • p + t • q = p + t • (q - p)
  rw [sub_smul, one_smul, smul_sub]
  abel

private lemma hasDerivAt_linearSeg (p q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • (q - p)) ((1 : ℝ) • (q - p)) t :=
    (hasDerivAt_id' t).smul_const (q - p)
  rw [one_smul] at h1
  exact h1.const_add p

private lemma linearSegCurve_mem_admissible {O : Set (EuclideanSpace ℝ (Fin n))}
    {p q : EuclideanSpace ℝ (Fin n)} (hdisj : Disjoint (segment ℝ p q) O) :
    linearSegCurve p q ∈ obstacleAdmissibleSet O p q := by
  have hLip : LipschitzWith ⟨‖q - p‖, norm_nonneg _⟩ (fun t : ℝ ↦ p + t • (q - p)) :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        mul_comm]
      exact le_rfl
  have hAC : AbsolutelyContinuousOnInterval
      (Set.IccExtend (zero_le_one' ℝ) (linearSegCurve p q)) 0 1 :=
    hLip.lipschitzOnWith.absolutelyContinuousOnInterval.congr
      (by simpa only [Set.uIcc_of_le (zero_le_one' ℝ)] using
        (eqOn_ext_linearSegCurve p q).symm)
  have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hderiv : (deriv (Set.IccExtend (zero_le_one' ℝ) (linearSegCurve p q))) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ q - p := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    refine ((hasDerivAt_linearSeg p q t).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact eqOn_ext_linearSegCurve p q hs
  refine mem_obstacleAdmissibleSet_iff.mpr ⟨hAC, (memLp_const (q - p)).ae_eq hderiv.symm,
    by simp [linearSegCurve], by simp [linearSegCurve], fun t ↦ ?_⟩
  refine Set.disjoint_left.mp hdisj ?_
  rw [segment_eq_image']
  exact ⟨(t : ℝ), t.2, by
    change p + (t : ℝ) • (q - p) = (1 - (t : ℝ)) • p + (t : ℝ) • q
    rw [sub_smul, one_smul, smul_sub]
    abel⟩

private lemma linearSegCurve_energy (p q : EuclideanSpace ℝ (Fin n)) :
    obstacleCurveEnergy (linearSegCurve p q) = ‖q - p‖ ^ 2 := by
  rw [obstacleCurveEnergy_def, intervalIntegral.integral_of_le (zero_le_one' ℝ),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      have hd : deriv (Set.IccExtend (zero_le_one' ℝ) (linearSegCurve p q)) t = q - p := by
        refine ((hasDerivAt_linearSeg p q t).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        exact eqOn_ext_linearSegCurve p q hs
      rw [hd],
    setIntegral_const]
  simp

private lemma integral_deriv_sub_sq_eq {u : unitInterval → EuclideanSpace ℝ (Fin n)}
    (hAC : AbsolutelyContinuousOnInterval (Set.IccExtend (zero_le_one' ℝ) u) 0 1)
    (hL2 : MeasureTheory.MemLp (deriv (Set.IccExtend (zero_le_one' ℝ) u)) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ t in (0 : ℝ)..1, ‖deriv (Set.IccExtend (zero_le_one' ℝ) u) t - (u 1 - u 0)‖ ^ 2 =
      obstacleCurveEnergy u - ‖u 1 - u 0‖ ^ 2 := by
  let extU := Set.IccExtend (zero_le_one' ℝ) u
  let d : EuclideanSpace ℝ (Fin n) := u 1 - u 0
  have hftc : ∫ t in (0 : ℝ)..1, deriv extU t = d := by
    rw [hAC.integral_deriv_eq_sub_of_finiteDimensional, Set.IccExtend_left (zero_le_one' ℝ) u,
      Set.IccExtend_right (zero_le_one' ℝ) u]
    rfl
  have hL2_Ioc : MeasureTheory.MemLp (deriv extU) 2
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact hL2
  have hint_deriv : IntervalIntegrable (deriv extU) MeasureTheory.volume 0 1 :=
    hAC.intervalIntegrable_deriv_of_finiteDimensional
  have hint_sq : IntervalIntegrable (fun t : ℝ ↦ ‖deriv extU t‖ ^ 2)
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mpr
      hL2_Ioc.norm.integrable_sq
  have hfun : (fun t : ℝ ↦ ⟪deriv extU t, d⟫_ℝ) = (innerSL ℝ d) ∘ deriv extU := by
    ext t
    simp [real_inner_comm]
  have hint_inner : IntervalIntegrable (fun t : ℝ ↦ ⟪deriv extU t, d⟫_ℝ)
      MeasureTheory.volume 0 1 := by
    rw [hfun, intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)]
    exact (innerSL ℝ d).integrableOn_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mp hint_deriv)
  have hpoint : ∀ t : ℝ,
      ‖deriv extU t - d‖ ^ 2 = ‖deriv extU t‖ ^ 2 - 2 * ⟪deriv extU t, d⟫_ℝ + ‖d‖ ^ 2 :=
    fun t ↦ norm_sub_sq_real (deriv extU t) d
  change ∫ t in (0 : ℝ)..1, ‖deriv extU t - d‖ ^ 2 = obstacleCurveEnergy u - ‖d‖ ^ 2
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add (hint_sq.sub (hint_inner.const_mul 2)) intervalIntegrable_const,
    intervalIntegral.integral_sub hint_sq (hint_inner.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
  have hinner_int : ∫ t in (0 : ℝ)..1, ⟪deriv extU t, d⟫_ℝ = ‖d‖ ^ 2 := by
    have hcomm : (∫ t in (0 : ℝ)..1, (innerSL ℝ d) (deriv extU t)) =
        (innerSL ℝ d) (∫ t in (0 : ℝ)..1, deriv extU t) :=
      (innerSL ℝ d).intervalIntegral_comp_comm hint_deriv
    change ∫ t in (0 : ℝ)..1, ⟪deriv extU t, d⟫_ℝ = ‖d‖ ^ 2
    rw [hfun]
    dsimp only [Function.comp_def]
    rw [hcomm, innerSL_apply_apply, hftc, real_inner_self_eq_norm_sq]
  rw [← obstacleCurveEnergy_def, hinner_int]
  ring

/-- Whenever the joining segment `segment ℝ p q` is disjoint from `O`, the obstacle energy
minimizer from `p` to `q` is uniquely the affine line segment, so `q` does not lie in
`obstacleNonUniqueMinimizerSet O p`. -/
theorem not_mem_obstacleNonUniqueMinimizerSet_of_disjoint_segment
    {O : Set (EuclideanSpace ℝ (Fin n))} {p q : EuclideanSpace ℝ (Fin n)}
    (hdisj : Disjoint (segment ℝ p q) O) :
    q ∉ obstacleNonUniqueMinimizerSet O p := by
  intro hmem
  obtain ⟨_, u₁, u₂, h1, h2, hne⟩ := mem_obstacleNonUniqueMinimizerSet_iff.mp hmem
  have hseg_adm := linearSegCurve_mem_admissible hdisj
  have huniq : ∀ u, IsObstacleEnergyMinimizer O p q u → u = linearSegCurve p q := by
    intro u hu
    obtain ⟨⟨hAC, hL2, hu0, hu1, _⟩, hmin⟩ := isObstacleEnergyMinimizer_iff.mp hu
    have hle := hmin _ hseg_adm
    rw [linearSegCurve_energy] at hle
    have hdiff := integral_deriv_sub_sq_eq hAC hL2
    rw [hu0, hu1] at hdiff
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1,
        ‖deriv (Set.IccExtend (zero_le_one' ℝ) u) t - (q - p)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (zero_le_one' ℝ) fun _ _ ↦ sq_nonneg _
    have hzero : ∫ t in (0 : ℝ)..1,
        ‖deriv (Set.IccExtend (zero_le_one' ℝ) u) t - (q - p)‖ ^ 2 = 0 := by linarith
    have hL2_Ioc : MeasureTheory.MemLp (deriv (Set.IccExtend (zero_le_one' ℝ) u)) 2
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      exact hL2
    have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    have hint_diff : IntervalIntegrable (fun t : ℝ ↦
        ‖deriv (Set.IccExtend (zero_le_one' ℝ) u) t - (q - p)‖ ^ 2) MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)]
      exact (hL2_Ioc.sub (memLp_const (q - p))).norm.integrable_sq
    have hae : (fun t : ℝ ↦ ‖deriv (Set.IccExtend (zero_le_one' ℝ) u) t - (q - p)‖ ^ 2) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 := by
      rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)] at hzero
      exact (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ sq_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mp hint_diff)).mp hzero
    have hae_deriv : (deriv (Set.IccExtend (zero_le_one' ℝ) u)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ q - p := by
      rw [Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      filter_upwards [hae] with t ht
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
    funext t
    have hAC_t := hAC.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (zero_le_one' ℝ)]; exact t.2))
    have hftc_t : ∫ s in (0 : ℝ)..(t : ℝ),
        deriv (Set.IccExtend (zero_le_one' ℝ) u) s = u t - p := by
      rw [hAC_t.integral_deriv_eq_sub_of_finiteDimensional,
        Set.IccExtend_of_mem (zero_le_one' ℝ) u t.2,
        Set.IccExtend_left (zero_le_one' ℝ) u]
      change u t - u 0 = u t - p
      rw [hu0]
    have hint_t : (fun s : ℝ ↦ deriv (Set.IccExtend (zero_le_one' ℝ) u) s) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))] fun _ ↦ q - p := by
      rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo le_rfl t.2.2) hae_deriv
    have hlin : ∫ s in (0 : ℝ)..(t : ℝ),
        deriv (Set.IccExtend (zero_le_one' ℝ) u) s = (t : ℝ) • (q - p) := by
      rw [intervalIntegral.integral_of_le t.2.1,
        MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
          ((ae_restrict_iff' measurableSet_Ioc).mp hint_t),
        MeasureTheory.setIntegral_const]
      simp [t.2.1]
    have hsub : u t - p = (t : ℝ) • (q - p) := hftc_t.symm.trans hlin
    have hu_t : u t = p + (t : ℝ) • (q - p) := by rw [← hsub]; abel
    rw [hu_t, linearSegCurve, sub_smul, one_smul, smul_sub]
    abel
  exact hne ((huniq u₁ h1).trans (huniq u₂ h2).symm)

/-- If every `q ∈ (closure O)ᶜ` has its connecting segment `segment ℝ p q` disjoint from `O`,
then `obstacleNonUniqueMinimizerSet O p = ∅`. -/
theorem obstacleNonUniqueMinimizerSet_eq_empty_of_forall_disjoint
    {O : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)}
    (hdisj : ∀ q ∈ (closure O)ᶜ, Disjoint (segment ℝ p q) O) :
    obstacleNonUniqueMinimizerSet O p = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq
  exact not_mem_obstacleNonUniqueMinimizerSet_of_disjoint_segment
    (hdisj q (mem_obstacleNonUniqueMinimizerSet_iff.mp hq).1) hq

/-- Unconditional Hausdorff-dimension bound `dimH (obstacleNonUniqueMinimizerSet O p) ≤ n - 1`
whenever every connecting segment from `p` to `q ∈ (closure O)ᶜ` avoids `O`. -/
theorem dimH_obstacleNonUniqueMinimizerSet_le_of_forall_disjoint
    {O : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)}
    (hdisj : ∀ q ∈ (closure O)ᶜ, Disjoint (segment ℝ p q) O) :
    dimH (obstacleNonUniqueMinimizerSet O p) ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
  rw [obstacleNonUniqueMinimizerSet_eq_empty_of_forall_disjoint hdisj, dimH_empty]
  exact bot_le

/-- Base-case witness: when there is no obstacle (`O = ∅`), `obstacleNonUniqueMinimizerSet ∅ p` is
empty and has Hausdorff dimension `0 ≤ n - 1`. -/
theorem dimH_obstacleNonUniqueMinimizerSet_empty_le (p : EuclideanSpace ℝ (Fin n)) :
    dimH (obstacleNonUniqueMinimizerSet (∅ : Set (EuclideanSpace ℝ (Fin n))) p) ≤
      ((n - 1 : ℕ) : ℝ≥0∞) :=
  dimH_obstacleNonUniqueMinimizerSet_le_of_forall_disjoint fun _ _ ↦ disjoint_empty _

end BaseCases

end EuclideanGeometry
