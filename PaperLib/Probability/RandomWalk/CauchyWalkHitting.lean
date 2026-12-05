module

public import PaperLib.Analysis.Convolution.RadialMonotoneConvolution
public import PaperLib.Geometry.Convex.OrientedBoundingBox
public import PaperLib.Geometry.Convex.ThickeningProjectionPacking
public import PaperLib.Geometry.Euclidean.PeriodicTorus
public import PaperLib.Probability.RandomWalk.CauchyWalkEstimates
public import PaperLib.Probability.RandomWalk.IntermittentSearch
public import PaperLib.Probability.RandomWalk.LevyWalk
public import PaperLib.Probability.RandomWalk.TorusHittingBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Geometry.Convex.OrthogonalShadow
import PaperLib.Probability.RandomWalk.LevyCoordProjection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Hitting-Step Upper Bounds for Truncated 3D Cauchy Walks on the Periodic Torus

This module combines the spatial Cauchy-walk density and ball-return estimates from
`CauchyWalkEstimates` with the geometric thickening projection packing from
`ThickeningProjectionPacking` and the periodic-torus hitting framework from `TorusHittingBound` to
prove universal logarithmic-overhead upper bounds on the expected hitting step of compact
thickenings on `PeriodicTorus (Fin 3) L` (`4 ≤ L`), under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.cauchy_torus_return_sum_le`: uniform $O((\log L)^2)$ upper bound on the
  expected number of returns to a projected unit-ball union during steps `0 ≤ r ≤ m₀` from any
  torus starting point.
* `ProbabilityTheory.cauchy_torus_visit_sum_ge`: uniform $\Omega(|S^*| / L^2)$ lower bound on the
  expected number of visits during steps `m₀ ≤ m ≤ 2 * m₀` from any torus starting point.
* `ProbabilityTheory.meanDetectionStep_cauchy_torus_le_of_thickening`: main upper bound
  `meanDetectionStep ≤ ENNReal.ofReal (C * L ^ 3 * (Real.log L) ^ 2 / B.maxFaceProjArea ...)` for
  compact thickenings `Metric.cthickening d S'` (`1 ≤ d`) enclosed in an oriented box `B` with
  `B.maxSideLength ≤ L` and `0 < B.maxFaceProjArea (Metric.cthickening d S')`.
* `ProbabilityTheory.exists_cauchyWalkHitting_witness`: concrete non-vacuity witness on
  `PeriodicTorus (Fin 3) 4` with i.i.d. Cauchy increments and `S' = {0}`.
-/

public section

noncomputable section

open Convex EuclideanGeometry MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace Pointwise

namespace ProbabilityTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Torus Lifting, Lattice Shifts, and Geometric Helper Bounds -/

section Helpers

private lemma isProbabilityMeasure_cauchyVecHalf (L : ℝ) :
    IsProbabilityMeasure (levyStepVectorMeasure E3 2 (ENNReal.ofReal (L / 2))) :=
  isProbabilityMeasure_levyStepVectorMeasure (by norm_num : (1 : ℝ) < 2) (ENNReal.ofReal (L / 2))

private lemma hasLaw_additivePath_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → E3} {L : ℝ} (hV_indep : iIndepFun V P)
    (hV_law : ∀ k, HasLaw (V k) (levyStepVectorMeasure E3 2 (ENNReal.ofReal (L / 2))) P)
    {m : ℕ} (hm : 1 ≤ m) :
    HasLaw (fun ω ↦ additivePath 0 (fun j ↦ V j ω) m)
      (volume.withDensity (iterLConvolution volume
        (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (m - 1))) P := by
  have _ := isProbabilityMeasure_cauchyVecHalf L
  have hdens := levyStepVectorMeasure_eq_withDensity_3D 2 (ENNReal.ofReal (L / 2))
  have _ : IsProbabilityMeasure
      (volume.withDensity (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))) := by
    rwa [← hdens]
  simpa only [additivePath_def, zero_add] using hasLaw_sum_withDensity_iterLConvolution
    (measurable_levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) hV_indep
    (fun k ↦ by rw [← hdens]; exact hV_law k) hm

private lemma isRadiallyDecreasing_cauchyIterHalf (L : ℝ) (n : ℕ) :
    IsRadiallyDecreasingENNReal
      (iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) n) :=
  isRadiallyDecreasingENNReal_iterLConvolution volume (isRadiallyDecreasingENNReal_iff.mpr
    (levyStepVectorDensity3D_antitone (by norm_num : (0 : ℝ) ≤ 2) (ENNReal.ofReal (L / 2)))) n

private lemma lintegral_cauchyIterHalf_eq_one (L : ℝ) (n : ℕ) :
    ∫⁻ x : E3,
      iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) n x = 1 := by
  have _ := isProbabilityMeasure_cauchyVecHalf L
  have h1 : ∫⁻ x : E3, levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)) x = 1 := by
    have hu := measure_univ (μ := levyStepVectorMeasure E3 2 (ENNReal.ofReal (L / 2)))
    rwa [levyStepVectorMeasure_eq_withDensity_3D, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
  rw [lintegral_iterLConvolution (measurable_levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) n,
    h1, one_pow]

private def latticeVec (L : ℝ) (k : Fin 3 → ℤ) : E3 :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ) * L

private lemma periodicTorusMk_latticeVec (L : ℝ) (k : Fin 3 → ℤ) :
    periodicTorusMk L (latticeVec L k) = 0 := by
  ext i
  rw [periodicTorusMk_apply, PiLp.zero_apply, latticeVec, PiLp.toLp_apply,
    AddCircle.coe_eq_zero_iff]
  exact ⟨k i, by simp [zsmul_eq_mul]⟩

private lemma periodicTorusLift_shifted {L : ℝ} [Fact (0 < L)] (x₀ : E3)
    (z : PeriodicTorus (Fin 3) L) :
    let z' := x₀ + periodicTorusLift L (z - periodicTorusMk L x₀)
    periodicTorusMk L z' = z ∧ dist z' x₀ ≤ Real.sqrt 3 / 2 * L := by
  intro z'
  have hL : 0 < L := Fact.out
  refine ⟨?_, ?_⟩
  · dsimp only [z']
    rw [periodicTorusMk_add, periodicTorusMk_periodicTorusLift, add_sub_cancel]
  · rw [dist_eq_norm, show z' - x₀ = periodicTorusLift L (z - periodicTorusMk L x₀) by
        dsimp only [z']; abel]
    have hsq : ‖periodicTorusLift L (z - periodicTorusMk L x₀)‖ ^ 2 ≤ 3 * (L / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 3, ‖periodicTorusLift L (z - periodicTorusMk L x₀) i‖ ^ 2
          ≤ ∑ _i : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := periodicTorusLift_mem_Ioc L (z - periodicTorusMk L x₀) i
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq' (by linarith [hi.1]) hi.2
        _ = 3 * (L / 2) ^ 2 := by simp
    refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    ring

private lemma preimage_periodicTorusMk_add_eq_iUnion {L : ℝ} {z' : E3} {U : Set E3} :
    {u : E3 | periodicTorusMk L z' + periodicTorusMk L u ∈ periodicTorusMk L '' U} =
      ⋃ k : Fin 3 → ℤ, (latticeVec L k - z') +ᵥ U := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨w, hw, hmk⟩
    have hzero : periodicTorusMk L (z' + u - w) = 0 := by
      rw [periodicTorusMk_sub, periodicTorusMk_add, hmk, sub_self]
    have hcoord : ∀ i : Fin 3, ∃ m : ℤ, m • L = z' i + u i - w i := fun i ↦ by
      have hi : ((z' i + u i - w i : ℝ) : AddCircle L) = 0 := by
        simpa [periodicTorusMk_apply] using congrArg (fun p : PeriodicTorus (Fin 3) L ↦ p i) hzero
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff L).mp hi
      exact ⟨m, hm⟩
    choose k hk using hcoord
    refine ⟨k, w, hw, ?_⟩
    ext i
    have hki := hk i
    simp only [PiLp.add_apply, PiLp.sub_apply, latticeVec]
    simp only [zsmul_eq_mul] at hki
    linarith
  · rintro ⟨k, w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [periodicTorusMk_add, periodicTorusMk_sub, periodicTorusMk_latticeVec,
      zero_sub, ← add_assoc, add_neg_cancel, zero_add]

private lemma sqrt_three_lt_seven_fourths : Real.sqrt 3 < 7 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma one_lt_log_of_four_le {L : ℝ} (hL : 4 ≤ L) : 1 < Real.log L := by
  have h1 : Real.exp 1 < L := Real.exp_one_lt_three.trans (by linarith)
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1

private lemma dist_mem_box_le {B : OrientedBox E3} {L : ℝ}
    (hB : B.maxSideLength ≤ L) {x : E3} (hx : x ∈ B.toSet) :
    dist x B.center ≤ Real.sqrt 3 / 2 * L := by
  rw [B.mem_toSet_iff] at hx
  have hL0 : 0 ≤ L := B.maxSideLength_nonneg.trans hB
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hsq : dist x B.center ^ 2 ≤ 3 * (L / 2) ^ 2 := by
    calc dist x B.center ^ 2
        = ‖B.frame.repr (x - B.center)‖ ^ 2 := by rw [dist_eq_norm, B.frame.repr.norm_map]
      _ = ∑ i, ‖(B.frame.repr (x - B.center)) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ _i, (L / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [B.frame.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
          have hxi := (hx i).trans (div_le_div_of_nonneg_right
            ((B.sideLength_le_maxSideLength i).trans hB) (by norm_num))
          exact sq_le_sq' (abs_le.mp hxi).1 (abs_le.mp hxi).2
      _ = 3 * (L / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
          norm_num
  refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
  ring

private lemma ae_norm_le_of_cauchyLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → E3} {L : ℝ} (hL : 2 < L)
    (hV_law : ∀ s, HasLaw (V s) (levyStepVectorMeasure E3 2 (ENNReal.ofReal (L / 2))) P) :
    ∀ᵐ ω ∂P, ∀ s : ℕ, ‖V s ω‖ ≤ L / 2 := by
  rw [ae_all_iff]
  intro s
  have hlen : ∀ᵐ ℓ ∂(levyStepLenMeasure 2 (ENNReal.ofReal (L / 2))),
      ENNReal.ofReal ℓ < ENNReal.ofReal (L / 2) :=
    ae_ofReal_lt_levyStepLenMeasure 2 (ENNReal.one_lt_ofReal.mpr (by linarith))
  have hvec : ∀ᵐ v ∂(levyStepVectorMeasure E3 2 (ENNReal.ofReal (L / 2))), ‖v‖ ≤ L / 2 := by
    rw [← map_norm_levyStepVectorMeasure (E := E3) 2 (ENNReal.ofReal (L / 2))] at hlen
    have hae := (ae_map_iff continuous_norm.aemeasurable
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)).mp hlen
    filter_upwards [hae] with v hv
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hv).le
  rw [← (hV_law s).map_eq] at hvec
  exact (ae_map_iff (hV_law s).aemeasurable
    (measurableSet_le continuous_norm.measurable measurable_const)).mp hvec

private lemma norm_additivePath_le_of_all {V : ℕ → E3} {r : ℕ} {B : ℝ}
    (hV : ∀ s, ‖V s‖ ≤ B) : ‖additivePath 0 V r‖ ≤ (r : ℝ) * B := by
  rw [additivePath_def, zero_add]
  calc ‖∑ s ∈ Finset.range r, V s‖
      ≤ ∑ s ∈ Finset.range r, ‖V s‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.range r, B := Finset.sum_le_sum fun s _ ↦ hV s
    _ = (r : ℝ) * B := by simp

private def maxAbsCoord (k : Fin 3 → ℤ) : ℕ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i ↦ (k i).natAbs)

private lemma natAbs_le_maxAbsCoord (k : Fin 3 → ℤ) (i : Fin 3) :
    (k i).natAbs ≤ maxAbsCoord k :=
  Finset.le_sup' (fun i ↦ (k i).natAbs) (Finset.mem_univ i)

private lemma exists_natAbs_eq_maxAbsCoord (k : Fin 3 → ℤ) :
    ∃ i : Fin 3, (k i).natAbs = maxAbsCoord k := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ (fun i ↦ (k i).natAbs)
  exact ⟨i, hi.symm⟩

private lemma maxAbsCoord_mul_le_norm_latticeVec {L : ℝ} (hL : 0 ≤ L) (k : Fin 3 → ℤ) :
    (maxAbsCoord k : ℝ) * L ≤ ‖latticeVec L k‖ := by
  obtain ⟨i, hi⟩ := exists_natAbs_eq_maxAbsCoord k
  calc (maxAbsCoord k : ℝ) * L
      = ((k i).natAbs : ℝ) * L := by rw [hi]
    _ = |(k i : ℝ)| * |L| := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hL]
    _ = |(latticeVec L k) i| := by rw [← abs_mul, latticeVec, PiLp.toLp_apply]
    _ ≤ ‖latticeVec L k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (latticeVec L k) i

private def latticeShell (j : ℕ) : Finset (Fin 3 → ℤ) :=
  (Finset.univ.biUnion fun i₀ : Fin 3 ↦
    Fintype.piFinset fun i : Fin 3 ↦
      if i = i₀ then ({(j : ℤ), -(j : ℤ)} : Finset ℤ)
      else Finset.Icc (-(j : ℤ)) (j : ℤ)).filter fun k ↦ maxAbsCoord k = j

private lemma mem_latticeShell_iff {j : ℕ} {k : Fin 3 → ℤ} :
    k ∈ latticeShell j ↔ maxAbsCoord k = j := by
  simp only [latticeShell, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    Fintype.mem_piFinset, true_and, and_iff_right_iff_imp]
  intro hj
  obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_maxAbsCoord k
  refine ⟨i₀, fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi
    simp only [ite_true, Finset.mem_insert, Finset.mem_singleton]
    have hnat : (k i).natAbs = j := hi₀.trans hj
    rcases Int.natAbs_eq (k i) with hpos | hneg
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · simp only [hi, ite_false, Finset.mem_Icc]
    have hnat : (k i).natAbs ≤ j := hj ▸ natAbs_le_maxAbsCoord k i
    omega

private lemma card_latticeShell_le (j : ℕ) :
    (latticeShell j).card ≤ 6 * (2 * j + 1) ^ 2 := by
  have hsub : latticeShell j ⊆ Finset.univ.biUnion fun i₀ : Fin 3 ↦
      Fintype.piFinset fun i : Fin 3 ↦
        if i = i₀ then ({(j : ℤ), -(j : ℤ)} : Finset ℤ)
        else Finset.Icc (-(j : ℤ)) (j : ℤ) := Finset.filter_subset _ _
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hterm : ∀ i₀ : Fin 3,
      (Fintype.piFinset fun i : Fin 3 ↦
        if i = i₀ then ({(j : ℤ), -(j : ℤ)} : Finset ℤ)
        else Finset.Icc (-(j : ℤ)) (j : ℤ)).card ≤ 2 * (2 * j + 1) ^ 2 := fun i₀ ↦ by
    rw [Fintype.card_piFinset]
    have hfac : (∏ i : Fin 3, (if i = i₀ then ({(j : ℤ), -(j : ℤ)} : Finset ℤ)
        else Finset.Icc (-(j : ℤ)) (j : ℤ)).card) ≤
        ∏ i : Fin 3, if i = i₀ then 2 else 2 * j + 1 := by
      refine Finset.prod_le_prod fun i _ ↦ ?_
      by_cases hi : i = i₀
      · simp only [hi, ite_true]; exact Finset.card_le_two
      · simp only [hi, ite_false, Int.card_Icc]; omega
    refine hfac.trans_eq ?_
    fin_cases i₀ <;> simp [Fin.prod_univ_three] <;> ring
  calc ∑ i₀ : Fin 3, (Fintype.piFinset fun i : Fin 3 ↦
          if i = i₀ then ({(j : ℤ), -(j : ℤ)} : Finset ℤ)
          else Finset.Icc (-(j : ℤ)) (j : ℤ)).card
      ≤ ∑ _i₀ : Fin 3, 2 * (2 * j + 1) ^ 2 := Finset.sum_le_sum fun i₀ _ ↦ hterm i₀
    _ = 6 * (2 * j + 1) ^ 2 := by simp; ring

private lemma setLIntegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (⋃ i ∈ insert a s, t i) = t a ∪ ⋃ i ∈ s, t i by ext x; simp,
      Finset.sum_insert ha]
    exact (lintegral_union_le f (t a) (⋃ i ∈ s, t i)).trans (add_le_add le_rfl ih)

private lemma biUnion_closedBall_volume_le (Sstar : Finset E3) :
    volume (⋃ x ∈ Sstar, Metric.closedBall x 1) ≤
      (Sstar.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * 4 / 3) := by
  calc volume (⋃ x ∈ Sstar, Metric.closedBall x 1)
      ≤ ∑ x ∈ Sstar, volume (Metric.closedBall x 1) := measure_biUnion_finset_le Sstar _
    _ = (Sstar.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * 4 / 3) := by
        simp [EuclideanSpace.volume_closedBall_fin_three, Finset.sum_const, nsmul_eq_mul]

private lemma biUnion_closedBall_volume_eq_of_separated (Sstar : Finset E3)
    (hsep : ∀ x ∈ Sstar, ∀ y ∈ Sstar, x ≠ y → 3 ≤ dist x y) :
    volume (⋃ x ∈ Sstar, Metric.closedBall x 1) =
      (Sstar.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * 4 / 3) := by
  have hdisj : (Sstar : Set E3).PairwiseDisjoint (fun x ↦ Metric.closedBall x 1) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_closedBall] at hzx hzy
    linarith [hsep x hx y hy hxy, dist_triangle_left x y z]
  rw [measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall]
  simp [EuclideanSpace.volume_closedBall_fin_three, Finset.sum_const, nsmul_eq_mul]

private lemma measurableSet_biUnion_closedBall (Sstar : Finset E3) :
    MeasurableSet (⋃ x ∈ Sstar, Metric.closedBall x 1) :=
  Finset.measurableSet_biUnion Sstar fun _ _ ↦ measurableSet_closedBall

private lemma measurableSet_periodicTorusMk_biUnion_closedBall {L : ℝ}
    (Sstar : Finset E3) :
    MeasurableSet (periodicTorusMk L '' (⋃ x ∈ Sstar, Metric.closedBall x 1)) := by
  have hcomp : IsCompact (⋃ x ∈ Sstar, Metric.closedBall x 1) :=
    Sstar.isCompact_biUnion fun x _ ↦ isCompact_closedBall x 1
  exact (hcomp.image (continuous_periodicTorusMk L)).isClosed.measurableSet

private lemma measurableSet_periodicTorusMk_cthickening {L : ℝ}
    {S' : Set E3} (hS' : IsCompact S') (d : ℝ) :
    MeasurableSet (periodicTorusMk L '' Metric.cthickening d S') := by
  have hclosed : IsClosed (Metric.cthickening d S') := Metric.isClosed_cthickening
  obtain ⟨R, hR⟩ := hS'.isBounded.subset_closedBall 0
  have hsub : Metric.cthickening d S' ⊆ Metric.closedBall (0 : E3) (R + max d 0 + 1) := by
    rcases S'.eq_empty_or_nonempty with rfl | hne
    · simp [Metric.cthickening_empty]
    · intro x hx
      obtain ⟨s, hs, hdist⟩ := hS'.exists_infDist_eq_dist hne x
      rw [Metric.mem_cthickening_iff] at hx
      have hxs : dist x s ≤ max d 0 := by
        rw [← hdist]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq ENNReal.toReal_ofReal'
      have hs0 : dist s 0 ≤ R := hR hs
      rw [Metric.mem_closedBall]
      linarith [dist_triangle x s 0]
  have hcpt : IsCompact (Metric.cthickening d S') :=
    (isCompact_closedBall (0 : E3) (R + max d 0 + 1)).of_isClosed_subset hclosed hsub
  exact (hcpt.image (continuous_periodicTorusMk L)).isClosed.measurableSet

private lemma near_lattice_shift_sum_le {L : ℝ} {r : ℕ} (hr2 : 2 ≤ r)
    (π : E3 →L[ℝ] E2) (hπ : ‖π‖ ≤ 1) (Sstar : Finset E3)
    (hsep : ∀ x ∈ Sstar, ∀ y ∈ Sstar, x ≠ y → 3 ≤ dist (π x) (π y))
    {c' : ℝ} (hc'_pos : 0 < c')
    (hball_ub : ∀ x : E3,
      ∫⁻ y in Metric.closedBall x 1,
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤
        ENNReal.ofReal (c' * (Real.log (r : ℝ)) ^ 3 / (r : ℝ) ^ 3))
    (z' : E3) (k : Fin 3 → ℤ) :
    ∫⁻ y in (latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1),
        iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤
      ENNReal.ofReal ((16 * c' + 168) * Real.log (r : ℝ) / (r : ℝ)) := by
  classical
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog_ge2 : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) (by exact_mod_cast hr2)
  have hlog_pos : 0 < Real.log r := (Real.log_pos (by norm_num)).trans_le hlog_ge2
  have hlog_le_r : Real.log r ≤ r := Real.log_le_self hr_pos.le
  let g : E3 → E3 := fun x ↦ x + (latticeVec L k - z')
  let F : Finset E3 := Sstar.image g
  have hF_sep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 3 ≤ dist (π a) (π b) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ hab (congrArg g h)
    have hdist : dist (π (g x)) (π (g y)) = dist (π x) (π y) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      have hsub : g x - g y = x - y := by dsimp [g]; abel
      rw [hsub, map_sub]
    rw [hdist]
    exact hsep x hx y hy hxy
  have hset_eq : (latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1) =
      ⋃ a ∈ F, Metric.closedBall a 1 := by
    ext u
    simp only [Set.mem_vadd_set, Set.mem_iUnion, vadd_eq_add, Metric.mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨_, ⟨x, hx, hux⟩, rfl⟩
      refine ⟨g x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      simpa [g, add_sub_add_right_eq_sub, add_comm] using hux
    · rintro ⟨_, haF, hux⟩
      rcases Finset.mem_image.mp haF with ⟨x, hx, rfl⟩
      refine ⟨u - (latticeVec L k - z'), ⟨x, hx, ?_⟩, add_sub_cancel _ u⟩
      simpa [g, sub_sub, add_comm] using hux
  let ρ : ℝ := max 3 ((r : ℝ) / Real.log r)
  have hρ3 : 3 ≤ ρ := le_max_left _ _
  have hρ_div : (r : ℝ) / Real.log r ≤ ρ := le_max_right _ _
  have hρ_pos : 0 < ρ := by linarith
  let F_in := F.filter fun a ↦ dist (π a) (π 0) ≤ ρ
  let F_out := F.filter fun a ↦ ρ < dist (π a) (π 0)
  have hF_split : F = F_in ∪ F_out := by
    ext a
    simp only [F_in, F_out, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ha ↦ (le_or_gt (dist (π a) (π 0)) ρ).imp (⟨ha, ·⟩) (⟨ha, ·⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hF_disj : Disjoint F_in F_out := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact not_lt.mpr (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp ha2).2
  have hφ_rd := isRadiallyDecreasing_cauchyIterHalf L (r - 1)
  have hφ_int : ∫⁻ y : E3,
      iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤ 1 :=
    (lintegral_cauchyIterHalf_eq_one L (r - 1)).le
  have hcard_in : (F_in.card : ℝ) ≤ (ρ + 1) ^ 2 :=
    Convex.card_filter_dist_le_of_separated_fin2 π F hF_sep 0 (by linarith)
  have hcard_mul : (F_in.card : ℝ) * (c' * (Real.log r) ^ 3 / (r : ℝ) ^ 3) ≤
      16 * c' * Real.log r / (r : ℝ) := by
    have hsq_le : (ρ + 1) ^ 2 * ((Real.log r) ^ 3 / (r : ℝ) ^ 3) ≤ 16 * Real.log r / (r : ℝ) := by
      by_cases hcase : (r : ℝ) / Real.log r ≤ 3
      · have hρ_eq : ρ = 3 := max_eq_left hcase
        rw [hρ_eq]
        have h1 : (Real.log r / (r : ℝ)) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg hlog_pos.le hr_pos.le),
            div_le_one hr_pos]
          exact hlog_le_r
        calc (3 + 1 : ℝ) ^ 2 * ((Real.log r) ^ 3 / (r : ℝ) ^ 3)
            = 16 * (Real.log r / (r : ℝ)) ^ 2 * (Real.log r / (r : ℝ)) := by ring
          _ ≤ 16 * 1 * (Real.log r / (r : ℝ)) := by gcongr
          _ = 16 * Real.log r / (r : ℝ) := by ring
      · push Not at hcase
        have hρ_eq : ρ = (r : ℝ) / Real.log r := max_eq_right hcase.le
        rw [hρ_eq]
        have hρ1 : (r : ℝ) / Real.log r + 1 ≤ (4 / 3) * ((r : ℝ) / Real.log r) := by linarith
        have hratio_nn : 0 ≤ Real.log r / (r : ℝ) := div_nonneg hlog_pos.le hr_pos.le
        calc ((r : ℝ) / Real.log r + 1) ^ 2 * ((Real.log r) ^ 3 / (r : ℝ) ^ 3)
            ≤ ((4 / 3) * ((r : ℝ) / Real.log r)) ^ 2 * ((Real.log r) ^ 3 / (r : ℝ) ^ 3) := by
              gcongr
          _ = (16 / 9) * (Real.log r / (r : ℝ)) := by
              field_simp [hr_pos.ne', hlog_pos.ne']; norm_num
          _ ≤ 16 * (Real.log r / (r : ℝ)) := by nlinarith
          _ = 16 * Real.log r / (r : ℝ) := by ring
    calc (F_in.card : ℝ) * (c' * (Real.log r) ^ 3 / (r : ℝ) ^ 3)
        = c' * ((F_in.card : ℝ) * ((Real.log r) ^ 3 / (r : ℝ) ^ 3)) := by ring
      _ ≤ c' * ((ρ + 1) ^ 2 * ((Real.log r) ^ 3 / (r : ℝ) ^ 3)) := by gcongr
      _ ≤ c' * (16 * Real.log r / (r : ℝ)) := by gcongr
      _ = 16 * c' * Real.log r / (r : ℝ) := by ring
  have hsum_in : ∑ a ∈ F_in,
      ∫⁻ y in Metric.closedBall a 1,
        iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤
      ENNReal.ofReal (16 * c' * Real.log r / (r : ℝ)) := by
    calc ∑ a ∈ F_in, ∫⁻ y in Metric.closedBall a 1,
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y
        ≤ ∑ _a ∈ F_in, ENNReal.ofReal (c' * (Real.log r) ^ 3 / (r : ℝ) ^ 3) :=
          Finset.sum_le_sum fun a _ ↦ hball_ub a
      _ = ENNReal.ofReal ((F_in.card : ℝ) * (c' * (Real.log r) ^ 3 / (r : ℝ) ^ 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (16 * c' * Real.log r / (r : ℝ)) := ENNReal.ofReal_le_ofReal hcard_mul
  have hsum_out_real : ∑ a ∈ F_out, (1 : ℝ) / (dist (π a) (π 0) - 2) ^ 3 ≤
      168 * Real.log r / (r : ℝ) := by
    have h1 := Convex.sum_inv_sub_two_pow_three_le_of_separated_fin2 π F hF_sep 0 hρ3
    have h2 : 168 / ρ ≤ 168 * Real.log r / (r : ℝ) := by
      calc 168 / ρ ≤ 168 / ((r : ℝ) / Real.log r) :=
            div_le_div_of_nonneg_left (by norm_num) (div_pos hr_pos hlog_pos) hρ_div
        _ = 168 * Real.log r / (r : ℝ) := by rw [div_div_eq_mul_div]
    exact h1.trans h2
  have hsum_out : ∑ a ∈ F_out,
      ∫⁻ y in Metric.closedBall a 1,
        iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤
      ENNReal.ofReal (168 * Real.log r / (r : ℝ)) := by
    have hterm_out : ∀ a ∈ F_out,
        ∫⁻ y in Metric.closedBall a 1,
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤
          ENNReal.ofReal ((1 : ℝ) / (dist (π a) (π 0) - 2) ^ 3) := fun a ha ↦ by
      have ha_gt : ρ < dist (π a) (π 0) := (Finset.mem_filter.mp ha).2
      have hπ_le : dist (π a) (π 0) ≤ ‖a‖ := by
        rw [dist_eq_norm, map_zero, sub_zero]
        exact (π.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg _) hπ)
      have ha_norm : 1 < ‖a‖ := by linarith
      have hball := hφ_rd.lintegral_closedBall_one_le_inv_cube hφ_int ha_norm
      refine hball.trans (ENNReal.ofReal_le_ofReal ?_)
      have hd_pos : 0 < dist (π a) (π 0) - 2 := by linarith
      exact one_div_le_one_div_of_le (pow_pos hd_pos 3)
        (pow_le_pow_left₀ hd_pos.le (by linarith) 3)
    calc ∑ a ∈ F_out, ∫⁻ y in Metric.closedBall a 1,
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y
        ≤ ∑ a ∈ F_out, ENNReal.ofReal ((1 : ℝ) / (dist (π a) (π 0) - 2) ^ 3) :=
          Finset.sum_le_sum hterm_out
      _ = ENNReal.ofReal (∑ a ∈ F_out, (1 : ℝ) / (dist (π a) (π 0) - 2) ^ 3) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro a ha
          have ha_gt : ρ < dist (π a) (π 0) := (Finset.mem_filter.mp ha).2
          have : 0 < dist (π a) (π 0) - 2 := by linarith
          positivity
      _ ≤ ENNReal.ofReal (168 * Real.log r / (r : ℝ)) := ENNReal.ofReal_le_ofReal hsum_out_real
  calc ∫⁻ y in (latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1),
        iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y
      = ∫⁻ y in ⋃ a ∈ F, Metric.closedBall a 1,
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r -
            1) y := by
          rw [hset_eq]
    _ ≤ ∑ a ∈ F, ∫⁻ y in Metric.closedBall a 1,
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y :=
          setLIntegral_biUnion_finset_le F _ _
    _ = (∑ a ∈ F_in, ∫⁻ y in Metric.closedBall a 1,
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y) +
          ∑ a ∈ F_out, ∫⁻ y in Metric.closedBall a 1,
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y := by
          rw [hF_split, Finset.sum_union hF_disj]
    _ ≤ ENNReal.ofReal (16 * c' * Real.log r / (r : ℝ)) +
          ENNReal.ofReal (168 * Real.log r / (r : ℝ)) := add_le_add hsum_in hsum_out
    _ = ENNReal.ofReal ((16 * c' + 168) * Real.log r / (r : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

private lemma far_lattice_shift_sum_le {L : ℝ} (hL : 4 ≤ L) {r m₀ : ℕ}
    (hm₀_le : (m₀ : ℝ) ≤ 4 * L)
    (π : E3 →L[ℝ] E2) (hπ : ‖π‖ ≤ 1)
    {x₀ : E3} (Sstar : Finset E3)
    (hSstar_ball : ∀ x ∈ Sstar, dist x x₀ ≤ Real.sqrt 3 / 2 * L)
    (hsep : ∀ x ∈ Sstar, ∀ y ∈ Sstar, x ≠ y → 3 ≤ dist (π x) (π y))
    {z' : E3} (hz' : dist z' x₀ ≤ Real.sqrt 3 / 2 * L) :
    ∑ k ∈ (Finset.Icc 3 (m₀ / 2 + 3)).biUnion latticeShell,
        ∫⁻ y in ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
            Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤
      ENNReal.ofReal (3528 * Real.log L / L) := by
  classical
  have hL_pos : 0 < L := by linarith
  have hlogL_gt1 : 1 < Real.log L := one_lt_log_of_four_le hL
  have hsqrt3 : Real.sqrt 3 < 7 / 4 := sqrt_three_lt_seven_fourths
  have hSstar_card : (Sstar.card : ℝ) ≤ 4 * L ^ 2 := by
    have hflt : Sstar.filter (fun x ↦ dist (π x) (π x₀) ≤ Real.sqrt 3 / 2 * L) = Sstar := by
      rw [Finset.filter_eq_self]
      intro x hx
      rw [dist_eq_norm, ← map_sub]
      refine (π.le_opNorm _).trans ?_
      calc ‖π‖ * ‖x - x₀‖ ≤ 1 * dist x x₀ := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right hπ (norm_nonneg _)
        _ ≤ Real.sqrt 3 / 2 * L := by rw [one_mul]; exact hSstar_ball x hx
    have hcard := Convex.card_filter_dist_le_of_separated_fin2 π Sstar hsep x₀
      (by positivity : 0 ≤ Real.sqrt 3 / 2 * L)
    rw [hflt] at hcard
    have hlin : Real.sqrt 3 / 2 * L + 1 ≤ 2 * L := by nlinarith
    calc (Sstar.card : ℝ) ≤ (Real.sqrt 3 / 2 * L + 1) ^ 2 := hcard
      _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
      _ = 4 * L ^ 2 := by ring
  have hvolU : volume (⋃ x ∈ Sstar, Metric.closedBall x 1) ≤
      ENNReal.ofReal (4 * L ^ 2 * (Real.pi * 4 / 3)) := by
    refine (biUnion_closedBall_volume_le Sstar).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hSstar_card (by positivity))
  have hφ_rd := isRadiallyDecreasing_cauchyIterHalf L (r - 1)
  have hφ_int : ∫⁻ y : E3,
      iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤ 1 :=
    (lintegral_cauchyIterHalf_eq_one L (r - 1)).le
  have hshift_le : ∀ {j : ℕ} (hj : 3 ≤ j) {k : Fin 3 → ℤ}, k ∈ latticeShell j →
      ∫⁻ y in ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
          Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
        iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤
      ENNReal.ofReal (4 / (((j : ℝ) - 2) ^ 3 * L)) := by
    intro j hj k hk
    have hk_max : maxAbsCoord k = j := mem_latticeShell_iff.mp hk
    have hj_r : (3 : ℝ) ≤ j := by exact_mod_cast hj
    have hj2_pos : 0 < (j : ℝ) - 2 := by linarith
    have hnorm_ge : ∀ y ∈ (latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1),
        ((j : ℝ) - 2) * L ≤ ‖y‖ := by
      intro y hy
      rcases Set.mem_vadd_set.mp hy with ⟨w, hw, rfl⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨x, hx, hwx⟩
      rw [Metric.mem_closedBall] at hwx
      have hdiff_le : dist w z' ≤ 2 * L := by
        have h1 := dist_triangle4 w x x₀ z'
        rw [dist_comm x₀ z'] at h1
        have hx0 := hSstar_ball x hx
        nlinarith
      have htri : ‖latticeVec L k‖ ≤ ‖(latticeVec L k - z') +ᵥ w‖ + ‖w - z'‖ := by
        have heq : latticeVec L k = ((latticeVec L k - z') +ᵥ w) - (w - z') := by
          simp only [vadd_eq_add]; abel
        calc ‖latticeVec L k‖ = ‖((latticeVec L k - z') +ᵥ w) - (w - z')‖ := by
              conv_lhs => rw [heq]
          _ ≤ ‖(latticeVec L k - z') +ᵥ w‖ + ‖w - z'‖ := norm_sub_le _ _
      have hkL : (j : ℝ) * L ≤ ‖latticeVec L k‖ := by
        rw [← hk_max]; exact maxAbsCoord_mul_le_norm_latticeVec hL_pos.le k
      rw [← dist_eq_norm] at htri
      linarith
    have hpt : ∀ y ∈ ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
        Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
        iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤
          ENNReal.ofReal (3 / (4 * Real.pi * (((j : ℝ) - 2) * L) ^ 3)) := fun y hy ↦ by
      have hy_norm : ((j : ℝ) - 2) * L ≤ ‖y‖ := hnorm_ge y hy.1
      have hy_ne : y ≠ 0 := norm_pos_iff.mp (by nlinarith)
      refine (hφ_rd.le_three_div_four_pi_norm_cube hφ_int hy_ne).trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy_norm 3) (by positivity))
    have hmeas : MeasurableSet
        (((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
          Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2))) :=
      ((measurableSet_biUnion_closedBall Sstar).const_vadd _).inter measurableSet_closedBall
    calc ∫⁻ y in ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
            Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y
        ≤ ∫⁻ _ in ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
            Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
            ENNReal.ofReal (3 / (4 * Real.pi * (((j : ℝ) - 2) * L) ^ 3)) :=
          setLIntegral_mono' hmeas hpt
      _ = ENNReal.ofReal (3 / (4 * Real.pi * (((j : ℝ) - 2) * L) ^ 3)) *
            volume (((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
              Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2))) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (3 / (4 * Real.pi * (((j : ℝ) - 2) * L) ^ 3)) *
            volume ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) := by
          gcongr; exact Set.inter_subset_left
      _ = ENNReal.ofReal (3 / (4 * Real.pi * (((j : ℝ) - 2) * L) ^ 3)) *
            volume (⋃ x ∈ Sstar, Metric.closedBall x 1) := by rw [measure_vadd]
      _ ≤ ENNReal.ofReal (3 / (4 * Real.pi * (((j : ℝ) - 2) * L) ^ 3)) *
            ENNReal.ofReal (4 * L ^ 2 * (Real.pi * 4 / 3)) := by gcongr
      _ = ENNReal.ofReal (4 / (((j : ℝ) - 2) ^ 3 * L)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [Real.pi_ne_zero, hL_pos.ne', hj2_pos.ne']
  have hshell_le : ∀ j ∈ Finset.Icc 3 (m₀ / 2 + 3),
      ∑ k ∈ latticeShell j,
        ∫⁻ y in ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
            Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y ≤
      ENNReal.ofReal (1176 / (((j : ℝ) - 2) * L)) := fun j hj ↦ by
    have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_r : (3 : ℝ) ≤ j := by exact_mod_cast hj3
    have hj2_pos : 0 < (j : ℝ) - 2 := by linarith
    have hcard_j : ((latticeShell j).card : ℝ) ≤ 294 * ((j : ℝ) - 2) ^ 2 := by
      have hc : ((latticeShell j).card : ℝ) ≤ 6 * (2 * (j : ℝ) + 1) ^ 2 := by
        exact_mod_cast card_latticeShell_le j
      have hlin : 2 * (j : ℝ) + 1 ≤ 7 * ((j : ℝ) - 2) := by linarith
      calc ((latticeShell j).card : ℝ) ≤ 6 * (2 * (j : ℝ) + 1) ^ 2 := hc
        _ ≤ 6 * (7 * ((j : ℝ) - 2)) ^ 2 := by gcongr
        _ = 294 * ((j : ℝ) - 2) ^ 2 := by ring
    calc ∑ k ∈ latticeShell j,
          ∫⁻ y in ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
              Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y
        ≤ ∑ _k ∈ latticeShell j, ENNReal.ofReal (4 / (((j : ℝ) - 2) ^ 3 * L)) :=
          Finset.sum_le_sum fun k hk ↦ hshift_le hj3 hk
      _ = ENNReal.ofReal (((latticeShell j).card : ℝ) * (4 / (((j : ℝ) - 2) ^ 3 * L))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (294 * ((j : ℝ) - 2) ^ 2 * (4 / (((j : ℝ) - 2) ^ 3 * L))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_j (by positivity))
      _ = ENNReal.ofReal (1176 / (((j : ℝ) - 2) * L)) := by
          congr 1; field_simp [hj2_pos.ne', hL_pos.ne']; ring
  have hdisj_shell :
      ((Finset.Icc 3 (m₀ / 2 + 3) : Finset ℕ) : Set ℕ).PairwiseDisjoint latticeShell := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    exact hne ((mem_latticeShell_iff.mp hk₁).symm.trans (mem_latticeShell_iff.mp hk₂))
  have hharm : ∑ j ∈ Finset.Icc 3 (m₀ / 2 + 3), (1176 : ℝ) / (((j : ℝ) - 2) * L) ≤
      3528 * Real.log L / L := by
    have hbij : ∑ j ∈ Finset.Icc 3 (m₀ / 2 + 3), (1176 : ℝ) / (((j : ℝ) - 2) * L) =
        ∑ t ∈ Finset.Icc 1 (m₀ / 2 + 1), (1176 : ℝ) / ((t : ℝ) * L) := by
      refine Finset.sum_nbij' (fun j ↦ j - 2) (fun t ↦ t + 2)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
        (fun t _ ↦ by omega)
        (fun j hj ↦ by
          have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [Nat.cast_sub (by omega : 2 ≤ j)]; norm_num)
    have hsum_eq : ∑ t ∈ Finset.Icc 1 (m₀ / 2 + 1), (1176 : ℝ) / ((t : ℝ) * L) =
        (1176 / L) * (harmonic (m₀ / 2 + 1) : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Rat.cast_inv, Rat.cast_natCast]
      ring
    have hm_le_L2 : ((m₀ / 2 + 1 : ℕ) : ℝ) ≤ L ^ 2 := by
      have hm2_le : ((m₀ / 2 : ℕ) : ℝ) ≤ (m₀ : ℝ) / 2 := (le_div_iff₀ (by norm_num)).mpr (by
        exact_mod_cast (Nat.div_mul_le_self m₀ 2))
      have : ((m₀ / 2 + 1 : ℕ) : ℝ) ≤ 2 * L + 1 := by push_cast; linarith
      nlinarith
    have hlog_m : Real.log ((m₀ / 2 + 1 : ℕ) : ℝ) ≤ 2 * Real.log L := by
      calc Real.log ((m₀ / 2 + 1 : ℕ) : ℝ)
          ≤ Real.log (L ^ 2) := Real.log_le_log (by positivity) hm_le_L2
        _ = 2 * Real.log L := by rw [Real.log_pow]; norm_num
    have hharm_le : (harmonic (m₀ / 2 + 1) : ℝ) ≤ 3 * Real.log L := by
      have h1 := harmonic_le_one_add_log (m₀ / 2 + 1)
      linarith
    calc ∑ j ∈ Finset.Icc 3 (m₀ / 2 + 3), (1176 : ℝ) / (((j : ℝ) - 2) * L)
        = (1176 / L) * (harmonic (m₀ / 2 + 1) : ℝ) := hbij.trans hsum_eq
      _ ≤ (1176 / L) * (3 * Real.log L) := by gcongr
      _ = 3528 * Real.log L / L := by ring
  calc ∑ k ∈ (Finset.Icc 3 (m₀ / 2 + 3)).biUnion latticeShell,
        ∫⁻ y in ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
            Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2))) (r - 1) y
      = ∑ j ∈ Finset.Icc 3 (m₀ / 2 + 3), ∑ k ∈ latticeShell j,
          ∫⁻ y in ((latticeVec L k - z') +ᵥ (⋃ x ∈ Sstar, Metric.closedBall x 1)) ∩
              Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y := Finset.sum_biUnion hdisj_shell
    _ ≤ ∑ j ∈ Finset.Icc 3 (m₀ / 2 + 3), ENNReal.ofReal (1176 / (((j : ℝ) - 2) * L)) :=
        Finset.sum_le_sum hshell_le
    _ = ENNReal.ofReal (∑ j ∈ Finset.Icc 3 (m₀ / 2 + 3), (1176 : ℝ) / (((j : ℝ) - 2) * L)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        intro j hj
        have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have : 0 < (j : ℝ) - 2 := by linarith
        positivity
    _ ≤ ENNReal.ofReal (3528 * Real.log L / L) := ENNReal.ofReal_le_ofReal hharm

end Helpers

/-! ### 2. Torus Return-Sum Upper Bound and Visit-Sum Lower Bound -/

section TorusBounds

/-- **Torus return-sum upper bound.** For `L ≥ 4`, `m₀ : ℕ` with `2 * Real.sqrt 3 * L ≤ m₀` and
`(m₀ : ℝ) ≤ 4 * L`, a `1`-Lipschitz linear map `π : ℝ³ →L[ℝ] ℝ²`, and a finite set `Sstar`
contained in `Metric.closedBall x₀ (Real.sqrt 3 / 2 * L)` whose `π`-images are pairwise
`3`-separated, the expected number of visits to
`periodicTorusMk L '' (⋃ x ∈ Sstar, closedBall x 1)` during steps `0 ≤ r ≤ m₀` is bounded
uniformly across all starting points `z : PeriodicTorus (Fin 3) L` by
`ENNReal.ofReal (C_num * (Real.log L) ^ 2)`. -/
theorem cauchy_torus_return_sum_le :
    ∃ C_num : ℝ, 0 < C_num ∧
      ∀ {L : ℝ} [Fact (0 < L)], 4 ≤ L →
        ∀ {m₀ : ℕ}, 2 * Real.sqrt 3 * L ≤ m₀ → (m₀ : ℝ) ≤ 4 * L →
        ∀ (π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)), ‖π‖ ≤ 1 →
        ∀ (x₀ : EuclideanSpace ℝ (Fin 3)) (Sstar : Finset (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ Sstar, dist x x₀ ≤ Real.sqrt 3 / 2 * L) →
        (∀ x ∈ Sstar, ∀ y ∈ Sstar, x ≠ y → 3 ≤ dist (π x) (π y)) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)},
          (∀ s, Measurable (V s)) → iIndepFun V P →
          (∀ s, HasLaw (V s)
            (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal (L / 2))) P) →
          ∀ z : PeriodicTorus (Fin 3) L,
            ∑ r ∈ Finset.range (m₀ + 1),
              P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
                periodicTorusMk L '' (⋃ x ∈ Sstar, Metric.closedBall x 1)} ≤
              ENNReal.ofReal (C_num * (Real.log L) ^ 2) := by
  obtain ⟨c', hc'_pos, hball_c'⟩ := cauchy_prob_closedBall_le_log_cube (α := 8) (by norm_num)
  let C_num : ℝ := 2 + 750 * (16 * c' + 168) + 14112
  have hC_pos : 0 < C_num := by positivity
  refine ⟨C_num, hC_pos, fun {L} _ hL {m₀} hm₀_ge hm₀_le π hπ x₀ Sstar hSstar_ball hsep
      {Ω} _ {P} _ {V} hV_meas hV_ind hV_law z ↦ ?_⟩
  have hL_pos : 0 < L := by linarith
  have hL_half : 1 < L / 2 := by linarith
  have hlogL_gt1 : 1 < Real.log L := one_lt_log_of_four_le hL
  have hsqrt3 : Real.sqrt 3 < 7 / 4 := sqrt_three_lt_seven_fourths
  obtain ⟨hz'_mk, hz'_dist⟩ := periodicTorusLift_shifted x₀ z
  let z' := x₀ + periodicTorusLift L (z - periodicTorusMk L x₀)
  let U : Set E3 := ⋃ x ∈ Sstar, Metric.closedBall x 1
  have hU_meas : MeasurableSet U := measurableSet_biUnion_closedBall Sstar
  have hmkU_meas : MeasurableSet (periodicTorusMk L '' U) :=
    measurableSet_periodicTorusMk_biUnion_closedBall Sstar
  let nearFin : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-2 : ℤ) 2
  have hnear_card : nearFin.card = 125 := by
    rw [Fintype.card_piFinset]; simp [Int.card_Icc]
  let farFin : Finset (Fin 3 → ℤ) := (Finset.Icc 3 (m₀ / 2 + 3)).biUnion latticeShell
  have hae_path : ∀ r : ℕ, r ≤ m₀ →
      ∀ᵐ ω ∂P, ‖additivePath 0 (fun s ↦ V s ω) r‖ ≤ (m₀ : ℝ) * (L / 2) := fun r hr ↦ by
    filter_upwards [ae_norm_le_of_cauchyLaw (by linarith) hV_law] with ω hω
    exact (norm_additivePath_le_of_all hω).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by linarith))
  have hr_term : ∀ r ∈ Finset.Icc 2 m₀,
      P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
          periodicTorusMk L '' U} ≤
        ENNReal.ofReal
          (125 * (16 * c' + 168) * (Real.log (r : ℝ) / (r : ℝ)) +
            3528 * Real.log L / L) := fun r hr ↦ by
    obtain ⟨hr2, hrm₀⟩ := Finset.mem_Icc.mp hr
    have hlaw_r := hasLaw_additivePath_half hV_ind hV_law (by omega : 1 ≤ r)
    have hrL : (r : ℝ) ≤ 8 * (L / 2) := by
      have : (r : ℝ) ≤ m₀ := by exact_mod_cast hrm₀
      linarith
    have hball_ub : ∀ x : E3,
        ∫⁻ y in Metric.closedBall x 1,
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y ≤
          ENNReal.ofReal (c' * (Real.log (r : ℝ)) ^ 3 / (r : ℝ) ^ 3) := fun x ↦ by
      have hprob := hball_c' hL_half hV_ind hV_law hr2 hrL x
      rwa [show {ω | additivePath 0 (fun j ↦ V j ω) r ∈ Metric.closedBall x 1} =
          (fun ω ↦ additivePath 0 (fun j ↦ V j ω) r) ⁻¹' Metric.closedBall x 1 from rfl,
        ← Measure.map_apply_of_aemeasurable hlaw_r.aemeasurable measurableSet_closedBall,
        hlaw_r.map_eq, withDensity_apply _ measurableSet_closedBall] at hprob
    have hpre_eq : {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
          periodicTorusMk L '' U} =
        (fun ω ↦ additivePath 0 (fun s ↦ V s ω) r) ⁻¹'
          (⋃ k : Fin 3 → ℤ, (latticeVec L k - z') +ᵥ U) := by
      nth_rw 1 [← hz'_mk]
      rw [show {ω | periodicTorusMk L z' + periodicTorusMk L
              (additivePath 0 (fun s ↦ V s ω) r) ∈ periodicTorusMk L '' U} =
            (fun ω ↦ additivePath 0 (fun s ↦ V s ω) r) ⁻¹'
              {u | periodicTorusMk L z' + periodicTorusMk L u ∈ periodicTorusMk L '' U} from rfl,
        preimage_periodicTorusMk_add_eq_iUnion]
    have hcov_ae :
        P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
            periodicTorusMk L '' U} ≤
          P ((fun ω ↦ additivePath 0 (fun s ↦ V s ω) r) ⁻¹'
            ((⋃ k ∈ nearFin, (latticeVec L k - z') +ᵥ U) ∪
              (⋃ k ∈ farFin, ((latticeVec L k - z') +ᵥ U) ∩
                Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2))))) := by
      refine measure_mono_ae ?_
      filter_upwards [hae_path r hrm₀] with ω hω hmem
      have hmem' : ω ∈ {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
          periodicTorusMk L '' U} := hmem
      rw [hpre_eq] at hmem'
      rcases Set.mem_preimage.mp hmem' with ⟨_, ⟨k, rfl⟩, hk_mem⟩
      by_cases hnear : maxAbsCoord k ≤ 2
      · refine Or.inl (Set.mem_biUnion ?_ hk_mem)
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hi : (k i).natAbs ≤ 2 := (natAbs_le_maxAbsCoord k i).trans hnear
        omega
      · push Not at hnear
        have hk3 : 3 ≤ maxAbsCoord k := by omega
        have hk_ub : maxAbsCoord k ≤ m₀ / 2 + 3 := by
          rcases Set.mem_vadd_set.mp hk_mem with ⟨w, hw, hwk⟩
          rcases Set.mem_iUnion₂.mp hw with ⟨x, hx, hwx⟩
          rw [Metric.mem_closedBall] at hwx
          have hdiff_le : dist w z' ≤ 2 * L := by
            have h1 := dist_triangle4 w x x₀ z'
            rw [dist_comm x₀ z'] at h1
            have hx0 := hSstar_ball x hx
            have hsqrt_L : Real.sqrt 3 * L ≤ (7 / 4) * L :=
              mul_le_mul_of_nonneg_right hsqrt3.le hL_pos.le
            linarith
          have htri : ‖latticeVec L k‖ ≤ ‖additivePath 0 (fun s ↦ V s ω) r‖ + ‖w - z'‖ := by
            have heq : latticeVec L k = additivePath 0 (fun s ↦ V s ω) r - (w - z') := by
              rw [← hwk]; simp only [vadd_eq_add]; abel
            calc ‖latticeVec L k‖ = ‖additivePath 0 (fun s ↦ V s ω) r - (w - z')‖ := by
                  conv_lhs => rw [heq]
              _ ≤ ‖additivePath 0 (fun s ↦ V s ω) r‖ + ‖w - z'‖ := norm_sub_le _ _
          have hkL := maxAbsCoord_mul_le_norm_latticeVec hL_pos.le k
          rw [← dist_eq_norm] at htri
          have hmul : (maxAbsCoord k : ℝ) * L ≤ ((m₀ : ℝ) / 2 + 2) * L := by linarith
          have hle_real : (maxAbsCoord k : ℝ) ≤ (m₀ : ℝ) / 2 + 2 :=
            (mul_le_mul_iff_left₀ hL_pos).mp hmul
          have hle_div : (maxAbsCoord k : ℝ) < (m₀ / 2 + 3 : ℕ) := by
            have hmod : (m₀ : ℝ) ≤ 2 * ((m₀ / 2 : ℕ) : ℝ) + 1 := by
              exact_mod_cast show m₀ ≤ 2 * (m₀ / 2) + 1 by omega
            push_cast; linarith
          have hlt_nat : maxAbsCoord k < m₀ / 2 + 3 := by exact_mod_cast hle_div
          omega
        refine Or.inr (Set.mem_biUnion ?_ ⟨hk_mem, mem_closedBall_zero_iff.mpr hω⟩)
        exact Finset.mem_biUnion.mpr ⟨maxAbsCoord k, Finset.mem_Icc.mpr ⟨hk3, hk_ub⟩,
          mem_latticeShell_iff.mpr rfl⟩
    let E_near := ⋃ k ∈ nearFin, (latticeVec L k - z') +ᵥ U
    let E_far := ⋃ k ∈ farFin, ((latticeVec L k - z') +ᵥ U) ∩
      Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2))
    have hE_near_meas : MeasurableSet E_near :=
      Finset.measurableSet_biUnion nearFin fun k _ ↦ hU_meas.const_vadd _
    have hE_far_meas : MeasurableSet E_far :=
      Finset.measurableSet_biUnion farFin fun k _ ↦
        (hU_meas.const_vadd _).inter measurableSet_closedBall
    have hmap_near :
        P ((fun ω ↦ additivePath 0 (fun s ↦ V s ω) r) ⁻¹' E_near) =
          ∫⁻ y in E_near,
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y := by
      rw [← Measure.map_apply_of_aemeasurable hlaw_r.aemeasurable hE_near_meas,
        hlaw_r.map_eq, withDensity_apply _ hE_near_meas]
    have hmap_far :
        P ((fun ω ↦ additivePath 0 (fun s ↦ V s ω) r) ⁻¹' E_far) =
          ∫⁻ y in E_far,
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y := by
      rw [← Measure.map_apply_of_aemeasurable hlaw_r.aemeasurable hE_far_meas,
        hlaw_r.map_eq, withDensity_apply _ hE_far_meas]
    have hnear_sum :
        ∫⁻ y in E_near,
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y ≤
          ENNReal.ofReal (125 * (16 * c' + 168) * (Real.log (r : ℝ) / (r : ℝ))) := by
      calc ∫⁻ y in E_near,
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y
          ≤ ∑ k ∈ nearFin, ∫⁻ y in (latticeVec L k - z') +ᵥ U,
              iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
                (r - 1) y := setLIntegral_biUnion_finset_le nearFin _ _
        _ ≤ ∑ _k ∈ nearFin,
              ENNReal.ofReal ((16 * c' + 168) * Real.log (r : ℝ) / (r : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦
              near_lattice_shift_sum_le hr2 π hπ Sstar hsep hc'_pos hball_ub z' k
        _ = ENNReal.ofReal (125 * (16 * c' + 168) * (Real.log (r : ℝ) / (r : ℝ))) := by
            rw [Finset.sum_const, hnear_card, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; push_cast; ring
    have hfar_sum :
        ∫⁻ y in E_far,
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y ≤
          ENNReal.ofReal (3528 * Real.log L / L) := by
      calc ∫⁻ y in E_far,
            iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
              (r - 1) y
          ≤ ∑ k ∈ farFin,
              ∫⁻ y in ((latticeVec L k - z') +ᵥ U) ∩
                  Metric.closedBall (0 : E3) ((m₀ : ℝ) * (L / 2)),
                iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal (L / 2)))
                  (r - 1) y := setLIntegral_biUnion_finset_le farFin _ _
        _ ≤ ENNReal.ofReal (3528 * Real.log L / L) :=
            far_lattice_shift_sum_le hL hm₀_le π hπ Sstar hSstar_ball hsep hz'_dist
    calc P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
            periodicTorusMk L '' U}
        ≤ P ((fun ω ↦ additivePath 0 (fun s ↦ V s ω) r) ⁻¹' (E_near ∪ E_far)) := hcov_ae
      _ ≤ P ((fun ω ↦ additivePath 0 (fun s ↦ V s ω) r) ⁻¹' E_near) +
            P ((fun ω ↦ additivePath 0 (fun s ↦ V s ω) r) ⁻¹' E_far) := by
          rw [Set.preimage_union]; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (125 * (16 * c' + 168) * (Real.log (r : ℝ) / (r : ℝ))) +
            ENNReal.ofReal (3528 * Real.log L / L) := by
          rw [hmap_near, hmap_far]; exact add_le_add hnear_sum hfar_sum
      _ = ENNReal.ofReal (125 * (16 * c' + 168) * (Real.log (r : ℝ) / (r : ℝ)) +
            3528 * Real.log L / L) := by
          have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
          have hlog_nn : 0 ≤ Real.log (r : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hm₀_ge2 : 2 ≤ m₀ := by
    have hsqrt1 : 1 ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : (2 : ℝ) ≤ m₀ := by
      have hmul : 2 * L ≤ 2 * Real.sqrt 3 * L :=
        mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
      linarith
    exact_mod_cast h2
  have hlogL_le_sq : Real.log L ≤ (Real.log L) ^ 2 := by
    calc Real.log L = 1 * Real.log L := (one_mul _).symm
      _ ≤ Real.log L * Real.log L := mul_le_mul_of_nonneg_right hlogL_gt1.le (by linarith)
      _ = (Real.log L) ^ 2 := (sq _).symm
  have hone_le_logL_sq : 1 ≤ (Real.log L) ^ 2 := hlogL_gt1.le.trans hlogL_le_sq
  have hsplit_range : Finset.range (m₀ + 1) = Finset.range 2 ∪ Finset.Icc 2 m₀ := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj_range : Disjoint (Finset.range 2) (Finset.Icc 2 m₀) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_Icc] at hr1 hr2; omega
  have hsmall_sum :
      ∑ r ∈ Finset.range 2,
          P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
            periodicTorusMk L '' U} ≤
        ENNReal.ofReal (2 * (Real.log L) ^ 2) := by
    calc ∑ r ∈ Finset.range 2,
          P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
            periodicTorusMk L '' U}
        ≤ ∑ _r ∈ Finset.range 2, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun _ _ ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      _ = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal (2 * (Real.log L) ^ 2) :=
          ENNReal.ofReal_le_ofReal (by linarith)
  have hsum_log_div :
      ∑ r ∈ Finset.Icc 2 m₀, Real.log (r : ℝ) / (r : ℝ) ≤ 6 * (Real.log L) ^ 2 := by
    have hm₀_le_L2 : (m₀ : ℝ) ≤ L ^ 2 := by
      have h4L : 4 * L ≤ L * L := mul_le_mul_of_nonneg_right hL hL_pos.le
      linarith [show L * L = L ^ 2 from (sq L).symm]
    have hlog_m₀ : Real.log (m₀ : ℝ) ≤ 2 * Real.log L := by
      calc Real.log (m₀ : ℝ) ≤ Real.log (L ^ 2) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) hm₀_le_L2
        _ = 2 * Real.log L := by rw [Real.log_pow]; norm_num
    have hharm_m₀ : (harmonic m₀ : ℝ) ≤ 3 * Real.log L := by
      have h1 := harmonic_le_one_add_log m₀
      linarith
    calc ∑ r ∈ Finset.Icc 2 m₀, Real.log (r : ℝ) / (r : ℝ)
        ≤ ∑ r ∈ Finset.Icc 2 m₀, Real.log (m₀ : ℝ) * (r : ℝ)⁻¹ :=
          Finset.sum_le_sum fun r hr ↦ by
            have hr2 := (Finset.mem_Icc.mp hr).1
            have hrm := (Finset.mem_Icc.mp hr).2
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right
              (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hrm))
              (by positivity)
      _ = Real.log (m₀ : ℝ) * ∑ r ∈ Finset.Icc 2 m₀, (r : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ Real.log (m₀ : ℝ) * ∑ r ∈ Finset.Icc 1 m₀, (r : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by
            have : (1 : ℕ) ≤ m₀ := by omega
            exact_mod_cast this))
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
              (Finset.mem_Icc.mp hr).2⟩) fun _ _ _ ↦ by positivity
      _ = Real.log (m₀ : ℝ) * (harmonic m₀ : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp [Rat.cast_inv, Rat.cast_natCast]
      _ ≤ (2 * Real.log L) * (3 * Real.log L) := by
          have hlog_m₀_nn : 0 ≤ Real.log (m₀ : ℝ) := by
            refine Real.log_nonneg ?_
            have : (1 : ℕ) ≤ m₀ := by omega
            exact_mod_cast this
          have hharm_nn : 0 ≤ (harmonic m₀ : ℝ) := by
            rw [harmonic_eq_sum_Icc, Rat.cast_sum]
            exact Finset.sum_nonneg fun i _ ↦ by simp
          exact mul_le_mul hlog_m₀ hharm_m₀ hharm_nn (by linarith)
      _ = 6 * (Real.log L) ^ 2 := by ring
  have hsum_far_Icc :
      ∑ _r ∈ Finset.Icc 2 m₀, (3528 * Real.log L / L) ≤ 14112 * (Real.log L) ^ 2 := by
    have hcard_le : ((Finset.Icc 2 m₀).card : ℝ) ≤ 4 * L := by
      rw [Nat.card_Icc]
      have : (m₀ + 1 - 2 : ℕ) ≤ m₀ := by omega
      exact (by exact_mod_cast this : ((m₀ + 1 - 2 : ℕ) : ℝ) ≤ m₀).trans hm₀_le
    calc ∑ _r ∈ Finset.Icc 2 m₀, (3528 * Real.log L / L)
        = ((Finset.Icc 2 m₀).card : ℝ) * (3528 * Real.log L / L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * L) * (3528 * Real.log L / L) := by gcongr
      _ = 14112 * Real.log L := by field_simp [hL_pos.ne']; ring
      _ ≤ 14112 * (Real.log L) ^ 2 := by linarith
  have hbig_sum :
      ∑ r ∈ Finset.Icc 2 m₀,
          P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
            periodicTorusMk L '' U} ≤
        ENNReal.ofReal ((750 * (16 * c' + 168) + 14112) * (Real.log L) ^ 2) := by
    calc ∑ r ∈ Finset.Icc 2 m₀,
          P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
            periodicTorusMk L '' U}
        ≤ ∑ r ∈ Finset.Icc 2 m₀,
            ENNReal.ofReal (125 * (16 * c' + 168) * (Real.log (r : ℝ) / (r : ℝ)) +
              3528 * Real.log L / L) := Finset.sum_le_sum hr_term
      _ = ENNReal.ofReal (∑ r ∈ Finset.Icc 2 m₀,
            (125 * (16 * c' + 168) * (Real.log (r : ℝ) / (r : ℝ)) +
              3528 * Real.log L / L)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro r hr
          have hr2 := (Finset.mem_Icc.mp hr).1
          have hlog_nn : 0 ≤ Real.log (r : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
          positivity
      _ = ENNReal.ofReal
            (125 * (16 * c' + 168) * (∑ r ∈ Finset.Icc 2 m₀, Real.log (r : ℝ) / (r : ℝ)) +
              ∑ _r ∈ Finset.Icc 2 m₀, (3528 * Real.log L / L)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ENNReal.ofReal (125 * (16 * c' + 168) * (6 * (Real.log L) ^ 2) +
            14112 * (Real.log L) ^ 2) :=
          ENNReal.ofReal_le_ofReal (add_le_add
            (mul_le_mul_of_nonneg_left hsum_log_div (by positivity)) hsum_far_Icc)
      _ = ENNReal.ofReal ((750 * (16 * c' + 168) + 14112) * (Real.log L) ^ 2) := by
          congr 1; ring
  calc ∑ r ∈ Finset.range (m₀ + 1),
        P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
          periodicTorusMk L '' U}
      = ∑ r ∈ Finset.range 2,
          P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
            periodicTorusMk L '' U} +
        ∑ r ∈ Finset.Icc 2 m₀,
          P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
            periodicTorusMk L '' U} := by rw [hsplit_range, Finset.sum_union hdisj_range]
    _ ≤ ENNReal.ofReal (2 * (Real.log L) ^ 2) +
          ENNReal.ofReal ((750 * (16 * c' + 168) + 14112) * (Real.log L) ^ 2) :=
        add_le_add hsmall_sum hbig_sum
    _ = ENNReal.ofReal (C_num * (Real.log L) ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [C_num]; ring

/-- **Torus visit-sum lower bound.** For `L ≥ 4`, `m₀ : ℕ` with `2 * Real.sqrt 3 * L ≤ m₀` and
`(m₀ : ℝ) ≤ 4 * L`, and a finite pairwise `3`-separated set `Sstar` contained in
`Metric.closedBall x₀ (Real.sqrt 3 / 2 * L)`, the expected number of visits to
`periodicTorusMk L '' (⋃ x ∈ Sstar, closedBall x 1)` during steps `m₀ ≤ m ≤ 2 * m₀` is bounded
below uniformly across all starting points `z : PeriodicTorus (Fin 3) L` by
`ENNReal.ofReal (C_den * (Sstar.card : ℝ) / L ^ 2)`. -/
theorem cauchy_torus_visit_sum_ge :
    ∃ C_den : ℝ, 0 < C_den ∧
      ∀ {L : ℝ} [Fact (0 < L)], 4 ≤ L →
        ∀ {m₀ : ℕ}, 2 * Real.sqrt 3 * L ≤ m₀ → (m₀ : ℝ) ≤ 4 * L →
        ∀ (x₀ : EuclideanSpace ℝ (Fin 3)) (Sstar : Finset (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ Sstar, dist x x₀ ≤ Real.sqrt 3 / 2 * L) →
        (∀ x ∈ Sstar, ∀ y ∈ Sstar, x ≠ y → 3 ≤ dist x y) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)},
          (∀ s, Measurable (V s)) → iIndepFun V P →
          (∀ s, HasLaw (V s)
            (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal (L / 2))) P) →
          ∀ z : PeriodicTorus (Fin 3) L,
            ENNReal.ofReal (C_den * (Sstar.card : ℝ) / L ^ 2) ≤
              ∑ m ∈ Finset.Icc m₀ (2 * m₀),
                P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈
                  periodicTorusMk L '' (⋃ x ∈ Sstar, Metric.closedBall x 1)} := by
  obtain ⟨c_low, hc_low_pos, hsub_low⟩ :=
    cauchy_prob_subset_ge_of_norm_le (α := 16) (ℓ₀ := 2) (by norm_num) (by norm_num)
  let C_den : ℝ := c_low * Real.pi / 192
  have hC_pos : 0 < C_den := by positivity
  refine ⟨C_den, hC_pos, fun {L} _ hL {m₀} hm₀_ge hm₀_le x₀ Sstar hSstar_ball hsep
      {Ω} _ {P} _ {V} _ hV_ind hV_law z ↦ ?_⟩
  have hL_pos : 0 < L := by linarith
  have hL_half : 2 ≤ L / 2 := by linarith
  obtain ⟨hz'_mk, hz'_dist⟩ := periodicTorusLift_shifted x₀ z
  let z' := x₀ + periodicTorusLift L (z - periodicTorusMk L x₀)
  let U : Set E3 := ⋃ x ∈ Sstar, Metric.closedBall x 1
  let S_shift : Set E3 := (-z') +ᵥ U
  have hS_shift_meas : MeasurableSet S_shift :=
    (measurableSet_biUnion_closedBall Sstar).const_vadd _
  have hvol_shift : volume S_shift = (Sstar.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [measure_vadd, biUnion_closedBall_volume_eq_of_separated Sstar hsep]
  have hS_shift_sub : S_shift ⊆ Metric.closedBall (0 : E3) (m₀ : ℝ) := fun u hu ↦ by
    rcases Set.mem_vadd_set.mp hu with ⟨w, hw, rfl⟩
    rcases Set.mem_iUnion₂.mp hw with ⟨x, hx, hwx⟩
    rw [Metric.mem_closedBall] at hwx ⊢
    rw [vadd_eq_add, neg_add_eq_sub, dist_zero_right, ← dist_eq_norm]
    have h1 : 1 ≤ Real.sqrt 3 * L := by
      have hsq : 1 ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    have htri := dist_triangle4 w x x₀ z'
    rw [dist_comm x₀ z'] at htri
    linarith [hSstar_ball x hx]
  have hpre_sub : ∀ m : ℕ,
      {ω | additivePath 0 (fun s ↦ V s ω) m ∈ S_shift} ⊆
        {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈
          periodicTorusMk L '' U} := fun m ω hω ↦ by
    rcases Set.mem_vadd_set.mp hω with ⟨w, hw, hwm⟩
    refine ⟨w, hw, ?_⟩
    have heq : additivePath 0 (fun s ↦ V s ω) m = w - z' := by
      rw [← hwm, vadd_eq_add]; abel
    rw [heq, periodicTorusMk_sub, hz'_mk, add_sub_cancel]
  have hterm_ge : ∀ m ∈ Finset.Icc m₀ (2 * m₀),
      ENNReal.ofReal (c_low / (512 * L ^ 3) * (Sstar.card : ℝ) * (Real.pi * 4 / 3)) ≤
        P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈
          periodicTorusMk L '' U} := fun m hm ↦ by
    obtain ⟨hm_ge, hm_le⟩ := Finset.mem_Icc.mp hm
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ m₀ := by
        have hsq : 1 ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith
      exact_mod_cast (by linarith [show (m₀ : ℝ) ≤ m from by exact_mod_cast hm_ge] : (1 : ℝ) ≤ m)
    have hm_alpha : (m : ℝ) ≤ 16 * (L / 2) := by
      have : (m : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hm_le
      linarith
    have hprob := hsub_low hL_half hV_ind hV_law hm1 hm_alpha hS_shift_meas
      (hS_shift_sub.trans (Metric.closedBall_subset_closedBall (by exact_mod_cast hm_ge)))
    have hm_8L : (m : ℝ) ≤ 8 * L := by linarith
    have hm3_le : (m : ℝ) ^ 3 ≤ 512 * L ^ 3 := by
      calc (m : ℝ) ^ 3 ≤ (8 * L) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_8L 3
        _ = 512 * L ^ 3 := by ring
    calc ENNReal.ofReal (c_low / (512 * L ^ 3) * (Sstar.card : ℝ) * (Real.pi * 4 / 3))
        = ENNReal.ofReal (c_low / (512 * L ^ 3)) *
            ((Sstar.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * 4 / 3)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, mul_assoc]
      _ ≤ ENNReal.ofReal (c_low / (m : ℝ) ^ 3) * volume S_shift := by
          rw [hvol_shift]
          gcongr
      _ ≤ P {ω | additivePath 0 (fun s ↦ V s ω) m ∈ S_shift} := hprob
      _ ≤ P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈
            periodicTorusMk L '' U} := measure_mono (hpre_sub m)
  have hcard_ge : 2 * L ≤ ((Finset.Icc m₀ (2 * m₀)).card : ℝ) := by
    rw [Nat.card_Icc]
    have hsq : 1 ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hm_sub : 2 * m₀ + 1 - m₀ = m₀ + 1 := by omega
    rw [hm_sub]
    push_cast
    nlinarith
  calc ENNReal.ofReal (C_den * (Sstar.card : ℝ) / L ^ 2)
      = ENNReal.ofReal
          ((2 * L) * (c_low / (512 * L ^ 3) * (Sstar.card : ℝ) * (Real.pi * 4 / 3))) := by
        congr 1; dsimp only [C_den]; field_simp [hL_pos.ne']; ring
    _ ≤ ENNReal.ofReal (((Finset.Icc m₀ (2 * m₀)).card : ℝ) *
          (c_low / (512 * L ^ 3) * (Sstar.card : ℝ) * (Real.pi * 4 / 3))) := by
        gcongr
    _ = ∑ _m ∈ Finset.Icc m₀ (2 * m₀),
          ENNReal.ofReal (c_low / (512 * L ^ 3) * (Sstar.card : ℝ) * (Real.pi * 4 / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ∑ m ∈ Finset.Icc m₀ (2 * m₀),
          P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈
            periodicTorusMk L '' U} := Finset.sum_le_sum hterm_ge

end TorusBounds

/-! ### 3. Main Torus Hitting-Step Upper Bound and Non-Vacuity Witness -/

section MainHittingBound

private lemma exists_contractive_proj_realizing_maxFaceProjArea
    (B : OrientedBox E3) (S : Set E3) :
    ∃ π : E3 →L[ℝ] E2, ‖π‖ ≤ 1 ∧
      volume.real (π '' S) = B.maxFaceProjArea S := by
  have hpos : 0 < Module.finrank ℝ E3 := Module.finrank_pos
  rw [B.maxFaceProjArea_eq_sup']
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (B.faceProjArea S)
  have hbi_ne : B.frame i ≠ 0 := by
    intro h0
    have h1 := B.frame.norm_eq_one i
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hfin : Module.finrank ℝ (ℝ ∙ B.frame i)ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ B.frame i)
    have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    rw [finrank_span_singleton hbi_ne] at hsum
    omega
  let bOrth : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ B.frame i)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ B.frame i)ᗮ).reindex (finCongr hfin)
  let ψ : (ℝ ∙ B.frame i)ᗮ ≃ₗᵢ[ℝ] E2 := bOrth.repr
  let projOrth : E3 →L[ℝ] (ℝ ∙ B.frame i)ᗮ :=
    ((ℝ ∙ B.frame i)ᗮ.starProjection).codRestrict (ℝ ∙ B.frame i)ᗮ
      (Submodule.starProjection_apply_mem _)
  let π : E3 →L[ℝ] E2 := ψ.toContinuousLinearMap.comp projOrth
  refine ⟨π, ContinuousLinearMap.opNorm_le_bound π zero_le_one fun x ↦ ?_, ?_⟩
  · rw [one_mul]
    change ‖ψ (projOrth x)‖ ≤ ‖x‖
    rw [ψ.norm_map]
    exact (ℝ ∙ B.frame i)ᗮ.norm_starProjection_apply_le x
  · have horth_img : projOrth '' S = Convex.orthShadow (B.frame i) S := by
      ext y
      simp only [Set.mem_image, Convex.mem_orthShadow_iff, projOrth]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩⟩
    have hπ_img : π '' S = ψ '' Convex.orthShadow (B.frame i) S := by
      rw [← horth_img, Set.image_image]; rfl
    rw [hπ_img, measureReal_def, Convex.volume_image_linearIsometryEquiv ψ _,
      ← measureReal_def, ← B.faceProjArea_def S i, hi]

/-- **Main Cauchy torus hitting-step upper bound.**
For an i.i.d. 3D truncated Cauchy walk `X m ω = x₀ ω + periodicTorusMk L (additivePath 0 V m)` on
`PeriodicTorus (Fin 3) L` (`L ≥ 4`) with cutoff `L / 2`, independent of the initial position `x₀`,
the mean detection step of any compact thickening `Metric.cthickening d S'` (`d ≥ 1`) enclosed in
an oriented box `B` with `B.maxSideLength ≤ L` and positive maximum face projection area satisfies
`meanDetectionStep ≤ ENNReal.ofReal (C * L ^ 3 * (Real.log L) ^ 2 / B.maxFaceProjArea ...)`. -/
theorem meanDetectionStep_cauchy_torus_le_of_thickening :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ} [Fact (0 < L)], 4 ≤ L →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {x₀ : Ω → PeriodicTorus (Fin 3) L} {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)},
          Measurable x₀ → (∀ s, Measurable (V s)) → iIndepFun V P →
          IndepFun x₀ (fun ω s ↦ V s ω) P →
          (∀ s, HasLaw (V s)
            (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal (L / 2))) P) →
          ∀ {S' : Set (EuclideanSpace ℝ (Fin 3))} {B : OrientedBox (EuclideanSpace ℝ (Fin 3))}
            {d : ℝ},
            IsCompact S' → 1 ≤ d → Metric.cthickening d S' ⊆ B.toSet →
            B.maxSideLength ≤ L → 0 < B.maxFaceProjArea (Metric.cthickening d S') →
            meanDetectionStep P
              (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m))
              (periodicTorusMk L '' Metric.cthickening d S') ≤
              ENNReal.ofReal (C * L ^ 3 * (Real.log L) ^ 2 /
                B.maxFaceProjArea (Metric.cthickening d S')) := by
  obtain ⟨C_num, hC_num_pos, hret⟩ := cauchy_torus_return_sum_le
  obtain ⟨C_den, hC_den_pos, hvis⟩ := cauchy_torus_visit_sum_ge
  let C : ℝ := 200 * Real.pi * C_num / C_den
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {L} _ hL {Ω} _ {P} _ {x₀} {V} hx₀ hV_meas hV_ind hx₀V hV_law
      {S'} {B} {d} hS' hd hSB hBL harea_pos ↦ ?_⟩
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := (by norm_num : (0 : ℝ) < 1).trans (one_lt_log_of_four_le hL)
  obtain ⟨π, hπ, hπ_vol⟩ :=
    exists_contractive_proj_realizing_maxFaceProjArea B (Metric.cthickening d S')
  obtain ⟨Sstar, hSstar_sub, hSstar_sep_proj, hSstar_sep, hSstar_card⟩ :=
    Convex.exists_thickening_unitBall_packing π hπ hS' hd
  rw [hπ_vol] at hSstar_card
  have hSstar_box : ∀ x ∈ Sstar, dist x B.center ≤ Real.sqrt 3 / 2 * L := fun x hx ↦
    dist_mem_box_le hBL (hSB (hSstar_sub x hx (Metric.mem_closedBall_self zero_le_one)))
  let U : Set E3 := ⋃ x ∈ Sstar, Metric.closedBall x 1
  have hU_sub : U ⊆ Metric.cthickening d S' := Set.iUnion₂_subset hSstar_sub
  have hmkU_sub : periodicTorusMk L '' U ⊆ periodicTorusMk L '' Metric.cthickening d S' :=
    Set.image_mono hU_sub
  have hanti : meanDetectionStep P
      (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m))
      (periodicTorusMk L '' Metric.cthickening d S') ≤
    meanDetectionStep P
      (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m))
      (periodicTorusMk L '' U) := meanDetectionStep_anti P _ hmkU_sub
  let m₀ : ℕ := Nat.ceil (2 * Real.sqrt 3 * L)
  have hm₀_ge : 2 * Real.sqrt 3 * L ≤ m₀ := Nat.le_ceil _
  have hm₀_le : (m₀ : ℝ) ≤ 4 * L := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.sqrt 3 * L)
    have hsqrt3 := sqrt_three_lt_seven_fourths
    nlinarith
  have hm₀_pos : 0 < m₀ := by
    have : (1 : ℝ) < m₀ := by
      have hsq : 1 ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    exact_mod_cast (by linarith : (0 : ℝ) < m₀)
  have hSstar_pos : (0 : ℝ) < Sstar.card :=
    lt_of_lt_of_le (by positivity) hSstar_card
  have hq_ge : ENNReal.ofReal (C_den * (Sstar.card : ℝ) / L ^ 2) ≤
      ⨅ z : PeriodicTorus (Fin 3) L, ∑ m ∈ Finset.Icc m₀ (2 * m₀),
        P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈
          periodicTorusMk L '' U} :=
    le_iInf fun z ↦ hvis hL hm₀_ge hm₀_le B.center Sstar hSstar_box hSstar_sep hV_meas hV_ind
      hV_law z
  have hq_pos : 0 < ⨅ z : PeriodicTorus (Fin 3) L, ∑ m ∈ Finset.Icc m₀ (2 * m₀),
      P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈
        periodicTorusMk L '' U} :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hq_ge
  have hR_le : (⨆ z ∈ periodicTorusMk L '' U, ∑ r ∈ Finset.range (m₀ + 1),
      P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
        periodicTorusMk L '' U}) ≤ ENNReal.ofReal (C_num * (Real.log L) ^ 2) :=
    iSup₂_le fun z _ ↦ hret hL hm₀_ge hm₀_le π hπ B.center Sstar hSstar_box hSstar_sep_proj
      hV_meas hV_ind hV_law z
  have hhit := meanDetectionStep_periodicTorus_le_mul_div hx₀ hV_meas hV_law hV_ind hx₀V
    (measurableSet_periodicTorusMk_biUnion_closedBall Sstar) hm₀_pos hq_pos
  have hdiv_le :
      (⨆ z ∈ periodicTorusMk L '' U, ∑ r ∈ Finset.range (m₀ + 1),
          P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
            periodicTorusMk L '' U}) /
        (⨅ z : PeriodicTorus (Fin 3) L, ∑ m ∈ Finset.Icc m₀ (2 * m₀),
          P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈
            periodicTorusMk L '' U}) ≤
        ENNReal.ofReal (C_num * (Real.log L) ^ 2) /
          ENNReal.ofReal (C_den * (Sstar.card : ℝ) / L ^ 2) :=
    ENNReal.div_le_div hR_le hq_ge
  have hdiv_eq :
      ENNReal.ofReal (C_num * (Real.log L) ^ 2) /
          ENNReal.ofReal (C_den * (Sstar.card : ℝ) / L ^ 2) =
        ENNReal.ofReal ((C_num / C_den) * L ^ 2 * (Real.log L) ^ 2 / (Sstar.card : ℝ)) := by
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1; field_simp [hC_den_pos.ne', hSstar_pos.ne', hL_pos.ne']
  have hmul_le : (2 * (m₀ : ℝ≥0∞)) *
      ENNReal.ofReal ((C_num / C_den) * L ^ 2 * (Real.log L) ^ 2 / (Sstar.card : ℝ)) ≤
      ENNReal.ofReal (C * L ^ 3 * (Real.log L) ^ 2 /
        B.maxFaceProjArea (Metric.cthickening d S')) := by
    have hm₀_enn : (2 * (m₀ : ℝ≥0∞)) ≤ ENNReal.ofReal (8 * L) := by
      rw [← ENNReal.ofReal_natCast, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (mul_le_mul_of_nonneg_right hm₀_enn bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinv_le : 1 / (Sstar.card : ℝ) ≤
        25 * Real.pi / B.maxFaceProjArea (Metric.cthickening d S') := by
      rw [div_le_div_iff₀ hSstar_pos harea_pos]
      rw [div_le_iff₀ (by positivity)] at hSstar_card
      nlinarith
    calc 8 * L * ((C_num / C_den) * L ^ 2 * (Real.log L) ^ 2 / (Sstar.card : ℝ))
        = (8 * (C_num / C_den) * L ^ 3 * (Real.log L) ^ 2) * (1 / (Sstar.card : ℝ)) := by ring
      _ ≤ (8 * (C_num / C_den) * L ^ 3 * (Real.log L) ^ 2) *
            (25 * Real.pi / B.maxFaceProjArea (Metric.cthickening d S')) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = C * L ^ 3 * (Real.log L) ^ 2 / B.maxFaceProjArea (Metric.cthickening d S') := by
          dsimp only [C]; ring
  calc meanDetectionStep P
        (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m))
        (periodicTorusMk L '' Metric.cthickening d S')
      ≤ meanDetectionStep P
          (fun m ω ↦ x₀ ω + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m))
          (periodicTorusMk L '' U) := hanti
    _ ≤ (2 * (m₀ : ℝ≥0∞)) *
          ((⨆ z ∈ periodicTorusMk L '' U, ∑ r ∈ Finset.range (m₀ + 1),
              P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) r) ∈
                periodicTorusMk L '' U}) /
            (⨅ z : PeriodicTorus (Fin 3) L, ∑ m ∈ Finset.Icc m₀ (2 * m₀),
              P {ω | z + periodicTorusMk L (additivePath 0 (fun s ↦ V s ω) m) ∈
                periodicTorusMk L '' U})) := by
        simpa [U, Nat.cast_mul, Nat.cast_ofNat] using hhit
    _ ≤ (2 * (m₀ : ℝ≥0∞)) *
          ENNReal.ofReal ((C_num / C_den) * L ^ 2 * (Real.log L) ^ 2 / (Sstar.card : ℝ)) := by
        gcongr; exact hdiv_le.trans_eq hdiv_eq
    _ ≤ ENNReal.ofReal (C * L ^ 3 * (Real.log L) ^ 2 /
          B.maxFaceProjArea (Metric.cthickening d S')) := hmul_le

end MainHittingBound

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Concrete non-vacuity witness under standard Lean axioms instantiating
`ProbabilityTheory.meanDetectionStep_cauchy_torus_le_of_thickening` on `PeriodicTorus (Fin 3) 4`
with `x₀ = 0`, i.i.d. Cauchy increments of cutoff `2`, target `S' = {0}`, `d = 1`, and bounding
box `[-1, 1]³`. -/
theorem exists_cauchyWalkHitting_witness :
    let _ : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → PeriodicTorus (Fin 3) 4) (V : ℕ → Ω → EuclideanSpace ℝ (Fin 3))
      (S' : Set (EuclideanSpace ℝ (Fin 3))) (B : OrientedBox (EuclideanSpace ℝ (Fin 3)))
      (C : ℝ),
      0 < C ∧ Measurable x₀ ∧ (∀ s, Measurable (V s)) ∧ iIndepFun V P ∧
      IndepFun x₀ (fun ω s ↦ V s ω) P ∧
      (∀ s, HasLaw (V s)
        (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal (4 / 2))) P) ∧
      IsCompact S' ∧ Metric.cthickening 1 S' ⊆ B.toSet ∧ B.maxSideLength ≤ 4 ∧
      0 < B.maxFaceProjArea (Metric.cthickening 1 S') ∧
      meanDetectionStep P
        (fun m ω ↦ x₀ ω + periodicTorusMk 4 (additivePath 0 (fun s ↦ V s ω) m))
        (periodicTorusMk 4 '' Metric.cthickening 1 S') ≤
        ENNReal.ofReal (C * 4 ^ 3 * (Real.log 4) ^ 2 /
          B.maxFaceProjArea (Metric.cthickening 1 S')) := by
  let _ : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal (4 / 2))
  have _ := isProbabilityMeasure_cauchyVecHalf 4
  let Ω : Type := ℕ → E3
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ ν
  have hP : IsProbabilityMeasure P := inferInstance
  let x₀ : Ω → PeriodicTorus (Fin 3) 4 := fun _ ↦ 0
  let V : ℕ → Ω → E3 := fun s ω ↦ ω s
  have hx₀_meas : Measurable x₀ := measurable_const
  have hV_meas : ∀ s, Measurable (V s) := fun s ↦ measurable_pi_apply s
  have hV_ind : iIndepFun V P :=
    iIndepFun_infinitePi (X := fun _ (x : E3) ↦ x) fun _ ↦ measurable_id
  have hx₀V : IndepFun x₀ (fun ω s ↦ V s ω) P :=
    indepFun_const_left 0 (fun ω s ↦ V s ω)
  have hV_law : ∀ s, HasLaw (V s) ν P :=
    fun s ↦ ⟨(hV_meas s).aemeasurable, Measure.infinitePi_map_eval _ s⟩
  let B : OrientedBox E3 :=
    { center := 0
      frame := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex
        (finCongr finrank_euclideanSpace_fin).symm
      sideLength := fun _ ↦ 2
      sideLength_nonneg := fun _ ↦ by norm_num }
  let S' : Set E3 := {(0 : E3)}
  have hS'_cpt : IsCompact S' := isCompact_singleton
  have hSB : Metric.cthickening 1 S' ⊆ B.toSet := by
    intro x hx
    rw [B.mem_toSet_iff]
    intro i
    rw [Metric.mem_cthickening_iff, Metric.infEDist_singleton, edist_dist] at hx
    have hx_norm : ‖x‖ ≤ 1 := by
      simpa [S', dist_zero_right] using (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hx
    have hsub0 : x - B.center = x := by simp [B]
    have hside : B.sideLength i / 2 = 1 := by change (2 : ℝ) / 2 = 1; norm_num
    rw [hsub0, hside]
    calc |inner ℝ x (B.frame i)| ≤ ‖x‖ * ‖B.frame i‖ := abs_real_inner_le_norm x (B.frame i)
      _ ≤ 1 * 1 := by
          rw [B.frame.norm_eq_one i]; exact mul_le_mul_of_nonneg_right hx_norm zero_le_one
      _ = 1 := by norm_num
  have hBL : B.maxSideLength ≤ 4 := by
    rw [B.maxSideLength_eq_sup']
    refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
    change (2 : ℝ) ≤ 4; norm_num
  have harea_pos : 0 < B.maxFaceProjArea (Metric.cthickening 1 S') := by
    have hfin : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    let i₀ : Fin (Module.finrank ℝ E3) := Fin.cast hfin.symm 0
    have hball_sub : Metric.closedBall (0 : E3) 1 ⊆ Metric.cthickening 1 S' := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_cthickening_iff, Metric.infEDist_singleton, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_le_ofReal hx
    have hsub_orth : Metric.closedBall (0 : (ℝ ∙ B.frame i₀)ᗮ) 1 ⊆
        Convex.orthShadow (B.frame i₀) (Metric.cthickening 1 S') := fun y hy ↦ by
      rw [Convex.mem_orthShadow_iff]
      refine ⟨(y : E3), hball_sub ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using hy
      · exact Submodule.starProjection_eq_self_iff.mpr y.2
    have hpos_ball : 0 < volume (Metric.closedBall (0 : (ℝ ∙ B.frame i₀)ᗮ) 1) :=
      Metric.measure_closedBall_pos volume 0 zero_lt_one
    have hfin_orth : volume (Convex.orthShadow (B.frame i₀) (Metric.cthickening 1 S')) < ⊤ := by
      have hcpt : IsCompact (Metric.cthickening 1 S') := by
        refine (isCompact_closedBall (0 : E3) 1).of_isClosed_subset Metric.isClosed_cthickening
          fun x hx ↦ ?_
        rw [Metric.mem_cthickening_iff, Metric.infEDist_singleton, edist_dist] at hx
        simpa [S', dist_zero_right] using (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hx
      exact (Convex.isCompact_orthShadow (B.frame i₀) hcpt).measure_lt_top
    have hface_pos : 0 < B.faceProjArea (Metric.cthickening 1 S') i₀ := by
      rw [B.faceProjArea_def, measureReal_def]
      exact ENNReal.toReal_pos ((hpos_ball.trans_le (measure_mono hsub_orth)).ne') hfin_orth.ne
    exact hface_pos.trans_le (B.faceProjArea_le_maxFaceProjArea (Metric.cthickening 1 S') i₀)
  obtain ⟨C, hC_pos, hmain⟩ := meanDetectionStep_cauchy_torus_le_of_thickening
  exact ⟨Ω, inferInstance, P, hP, x₀, V, S', B, C, hC_pos, hx₀_meas, hV_meas, hV_ind, hx₀V,
    hV_law, hS'_cpt, hSB, hBL, harea_pos,
    hmain (by norm_num) hx₀_meas hV_meas hV_ind hx₀V hV_law hS'_cpt le_rfl hSB hBL harea_pos⟩

end Witnesses

end ProbabilityTheory

end
