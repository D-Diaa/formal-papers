module

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import PaperLib.Probability.MarkovProcess.PathStopping
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Probability.BrownianMotion.BridgeMaxTail
import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Canonical Euclidean Wiener Path Law, Strong Markov Exit, and Quantitative Tails

This module constructs the canonical `d`-dimensional Euclidean Wiener path law family
`ProbabilityTheory.euclideanWienerPathLaw` on `C(ℝ≥0, EuclideanSpace ℝ (Fin d))`, defines the
`ℝ≥0∞`-valued path first-exit time `ProbabilityTheory.pathFirstExitTime`, establishes its Markov,
strong Feller, clamped-exit strong Markov, and heat-kernel / Dynkin generator identities, and
proves quantitative Gaussian norm, running-maximum reflection, and ballistic Brownian-bridge tube
estimates.

## Main declarations

* `ProbabilityTheory.euclideanPathOfCoords`, `ProbabilityTheory.canonicalEuclideanWienerMeasure`,
  `ProbabilityTheory.euclideanWienerPathLaw`,
  `ProbabilityTheory.map_add_const_euclideanWienerPathLaw`,
  `ProbabilityTheory.euclideanPathCoord`, `ProbabilityTheory.isIndepBrownian_euclideanPathCoord`.
* `ProbabilityTheory.pathFirstExitTime`, `ProbabilityTheory.measurable_pathFirstExitTime`,
  `ProbabilityTheory.pathFirstExitTime_le_coe_iff_of_isOpen`,
  `ProbabilityTheory.mem_of_lt_clampedStopTime_pathFirstExitTime`,
  `ProbabilityTheory.notMem_of_pathFirstExitTime_le_coe`,
  `ProbabilityTheory.mem_frontier_of_pathFirstExitTime_le_coe`.
* `ProbabilityTheory.hasStrongMarkovAt_clampedStopTime_pathFirstExitTime_euclideanWienerPathLaw`,
  `ProbabilityTheory.isMarkovPathLawFamily_euclideanWienerPathLaw`,
  `ProbabilityTheory.integral_eval_euclideanWienerPathLaw_eq_heatKernel_convolution`,
  `ProbabilityTheory.isStrongFellerPathFamily_euclideanWienerPathLaw`,
  `ProbabilityTheory.integral_eval_sub_eq_intervalIntegral_half_laplacian_euclideanWienerPathLaw`.
* `ProbabilityTheory.euclideanNormTailConst`, `ProbabilityTheory.euclideanNormTailConst_pos`,
  `ProbabilityTheory.probReal_norm_ge_eq_unit_time`,
  `ProbabilityTheory.norm_tail_bound_unit_time`,
  `ProbabilityTheory.norm_tail_bound_at_time`,
  `ProbabilityTheory.exists_norm_tail_bound_euclideanWienerPathLaw`,
  `ProbabilityTheory.measurableSet_exists_norm_ge`,
  `ProbabilityTheory.probReal_exists_norm_ge_le_two_pow_mul`,
  `ProbabilityTheory.exists_ballistic_tube_lower_bound_euclideanWienerPathLaw`.
-/

@[expose] public section

noncomputable section

open Convolution Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Canonical Euclidean Wiener path law and path first-exit time -/

section CanonicalEuclideanWiener

/-- Bundled `d`-dimensional Euclidean continuous trajectory `t ↦ WithLp.toLp 2 (fun i ↦ f i t)`
assembled coordinatewise from `f : Fin d → C(ℝ≥0, ℝ)`. -/
def euclideanPathOfCoords {d : ℕ} (f : Fin d → C(ℝ≥0, ℝ)) :
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ WithLp.toLp 2 (fun i ↦ f i t),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (f i).continuous)⟩

/-- Definitional unfolding of `euclideanPathOfCoords`. -/
theorem euclideanPathOfCoords_def {d : ℕ} (f : Fin d → C(ℝ≥0, ℝ)) :
    euclideanPathOfCoords f =
      ⟨fun t ↦ WithLp.toLp 2 (fun i ↦ f i t),
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (f i).continuous)⟩ := rfl

/-- Coordinatewise evaluation of `euclideanPathOfCoords f t i`. -/
@[simp, grind =]
theorem euclideanPathOfCoords_apply {d : ℕ} (f : Fin d → C(ℝ≥0, ℝ)) (t : ℝ≥0) (i : Fin d) :
    euclideanPathOfCoords f t i = f i t := rfl

/-- Time-`t` evaluation of `euclideanPathOfCoords f`. -/
@[simp, grind =]
theorem euclideanPathOfCoords_eval {d : ℕ} (f : Fin d → C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    euclideanPathOfCoords f t = WithLp.toLp 2 (fun i ↦ f i t) := rfl

/-- Coordinatewise trajectory assembly `euclideanPathOfCoords` is Borel measurable. -/
@[fun_prop]
theorem measurable_euclideanPathOfCoords (d : ℕ) :
    Measurable (euclideanPathOfCoords (d := d)) := by
  refine (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ ?_
  have heq : (fun f : Fin d → C(ℝ≥0, ℝ) ↦ euclideanPathOfCoords f t) =
      WithLp.toLp 2 ∘ fun (f : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) ↦ f i t := rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun i ↦ (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

private def coordsOfEuclideanPath {d : ℕ}
    (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (i : Fin d) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ ω t i, (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp ω.continuous⟩

private lemma measurable_coordsOfEuclideanPath (d : ℕ) :
    Measurable (coordsOfEuclideanPath (d := d)) :=
  measurable_pi_iff.mpr fun i ↦ (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr
    fun t _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      (ContinuousMap.measurable_eval t)

private lemma coordsOfEuclideanPath_euclideanPathOfCoords {d : ℕ} (f : Fin d → C(ℝ≥0, ℝ)) :
    coordsOfEuclideanPath (euclideanPathOfCoords f) = f := by ext i t; rfl

/-- Canonical `d`-dimensional standard Wiener measure on `C(ℝ≥0, EuclideanSpace ℝ (Fin d))`,
defined by pushing forward the `Fin d`-fold product of `canonicalWienerMeasure` along
`euclideanPathOfCoords`. -/
def canonicalEuclideanWienerMeasure (d : ℕ) :
    Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ canonicalWienerMeasure).map euclideanPathOfCoords

/-- Definitional unfolding of `canonicalEuclideanWienerMeasure`. -/
theorem canonicalEuclideanWienerMeasure_def (d : ℕ) :
    canonicalEuclideanWienerMeasure d =
      (Measure.pi fun _ : Fin d ↦ canonicalWienerMeasure).map euclideanPathOfCoords := rfl

/-- `canonicalEuclideanWienerMeasure d` is a probability measure for every `d : ℕ`. -/
instance instIsProbabilityMeasureCanonicalEuclideanWienerMeasure (d : ℕ) :
    IsProbabilityMeasure (canonicalEuclideanWienerMeasure d) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_euclideanPathOfCoords d).aemeasurable).mpr inferInstance

private lemma measurePreserving_coordsOfEuclideanPath (d : ℕ) :
    MeasurePreserving (coordsOfEuclideanPath (d := d))
      (canonicalEuclideanWienerMeasure d) (Measure.pi fun _ : Fin d ↦ canonicalWienerMeasure) where
  measurable := measurable_coordsOfEuclideanPath d
  map_eq := by
    rw [canonicalEuclideanWienerMeasure_def,
      Measure.map_map (measurable_coordsOfEuclideanPath d) (measurable_euclideanPathOfCoords d),
      show coordsOfEuclideanPath (d := d) ∘ euclideanPathOfCoords = id from
        funext coordsOfEuclideanPath_euclideanPathOfCoords, Measure.map_id]

private lemma iIndepFun_coordsOfEuclideanPath (d : ℕ) :
    iIndepFun (fun (i : Fin d) ω ↦ coordsOfEuclideanPath ω i)
      (canonicalEuclideanWienerMeasure d) := by
  have hmp := measurePreserving_coordsOfEuclideanPath d
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦
    ((measurable_pi_apply i).comp (measurable_coordsOfEuclideanPath d)).aemeasurable).mpr ?_
  change (canonicalEuclideanWienerMeasure d).map coordsOfEuclideanPath = _
  rw [hmp.map_eq]; congr 1; funext i
  exact (((measurePreserving_eval (fun _ : Fin d ↦ canonicalWienerMeasure) i).comp
    hmp).map_eq).symm

private lemma continuous_const_add_euclideanPath {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ContinuousMap.const ℝ≥0 x + ω) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_const.add continuous_eval)

private lemma continuous_add_const_euclideanPath {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ω + ContinuousMap.const ℝ≥0 y) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_eval.add continuous_const)

/-- Translated `d`-dimensional Euclidean Wiener path law family starting at
`x : EuclideanSpace ℝ (Fin d)`, pushing forward `canonicalEuclideanWienerMeasure d` by constant-path
addition `ω ↦ ContinuousMap.const ℝ≥0 x + ω`. -/
def euclideanWienerPathLaw (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  (canonicalEuclideanWienerMeasure d).map (fun ω ↦ ContinuousMap.const ℝ≥0 x + ω)

/-- Definitional unfolding of `euclideanWienerPathLaw`. -/
theorem euclideanWienerPathLaw_def (d : ℕ) :
    euclideanWienerPathLaw d =
      fun x ↦ (canonicalEuclideanWienerMeasure d).map (fun ω ↦ ContinuousMap.const ℝ≥0 x + ω) := rfl

/-- Pointwise evaluation of `euclideanWienerPathLaw d x`. -/
theorem euclideanWienerPathLaw_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanWienerPathLaw d x =
      (canonicalEuclideanWienerMeasure d).map (fun ω ↦ ContinuousMap.const ℝ≥0 x + ω) := rfl

/-- At the origin `x = 0`, `euclideanWienerPathLaw d 0` coincides with
`canonicalEuclideanWienerMeasure d`. -/
theorem euclideanWienerPathLaw_zero (d : ℕ) :
    euclideanWienerPathLaw d 0 = canonicalEuclideanWienerMeasure d := by
  rw [euclideanWienerPathLaw_apply]
  have hid : (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ContinuousMap.const ℝ≥0 0 + ω) = id := by
    ext ω t; simp
  rw [hid, Measure.map_id]

/-- `euclideanWienerPathLaw d x` is a probability measure for every `d : ℕ` and
`x : EuclideanSpace ℝ (Fin d)`. -/
instance instIsProbabilityMeasureEuclideanWienerPathLaw (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (euclideanWienerPathLaw d x) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_const_add_euclideanPath x).measurable.aemeasurable).mpr inferInstance

/-- Translation invariance of `euclideanWienerPathLaw`: translating trajectories by a constant path
`y` maps `euclideanWienerPathLaw d x` to `euclideanWienerPathLaw d (x + y)`. -/
theorem map_add_const_euclideanWienerPathLaw (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    (euclideanWienerPathLaw d x).map (fun ω ↦ ω + ContinuousMap.const ℝ≥0 y) =
      euclideanWienerPathLaw d (x + y) := by
  rw [euclideanWienerPathLaw_apply, euclideanWienerPathLaw_apply,
    Measure.map_map (continuous_add_const_euclideanPath y).measurable
      (continuous_const_add_euclideanPath x).measurable]
  congr 1; ext ω t; simp [add_assoc, add_comm, add_left_comm]

/-- Left-translation invariance of `euclideanWienerPathLaw`: adding `ContinuousMap.const ℝ≥0 y` on
the left maps `euclideanWienerPathLaw d x` to `euclideanWienerPathLaw d (y + x)`. -/
theorem map_const_add_euclideanWienerPathLaw (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    (euclideanWienerPathLaw d x).map (fun ω ↦ ContinuousMap.const ℝ≥0 y + ω) =
      euclideanWienerPathLaw d (y + x) := by
  rw [euclideanWienerPathLaw_apply, euclideanWienerPathLaw_apply,
    Measure.map_map (continuous_const_add_euclideanPath y).measurable
      (continuous_const_add_euclideanPath x).measurable]
  congr 1; ext ω t; simp [add_assoc]

/-- Coordinate evaluation process `euclideanPathCoord i t ω = ω t i` on
`C(ℝ≥0, EuclideanSpace ℝ (Fin d))`. -/
def euclideanPathCoord {d : ℕ} (i : Fin d) (t : ℝ≥0)
    (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : ℝ := ω t i

/-- Definitional unfolding of `euclideanPathCoord`. -/
theorem euclideanPathCoord_def {d : ℕ} :
    euclideanPathCoord (d := d) = fun i t ω ↦ ω t i := rfl

/-- Pointwise evaluation of `euclideanPathCoord i t ω`. -/
@[simp, grind =]
theorem euclideanPathCoord_apply {d : ℕ} (i : Fin d) (t : ℝ≥0)
    (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    euclideanPathCoord i t ω = ω t i := rfl

/-- Coordinate evaluation `euclideanPathCoord i t` is Borel measurable. -/
@[fun_prop]
theorem measurable_euclideanPathCoord {d : ℕ} (i : Fin d) (t : ℝ≥0) :
    Measurable (euclideanPathCoord i t) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)

/-- Under `euclideanWienerPathLaw d 0`, the coordinate process `euclideanPathCoord` is a
`d`-dimensional independent Brownian motion (`IsIndepBrownian`). -/
theorem isIndepBrownian_euclideanPathCoord (d : ℕ) :
    IsIndepBrownian (euclideanPathCoord (d := d)) (euclideanWienerPathLaw d 0) := by
  rw [euclideanWienerPathLaw_zero]
  have hmp_coords := measurePreserving_coordsOfEuclideanPath d
  refine ⟨⟨inferInstance, fun i ↦ ?_, ?_⟩,
    fun i ↦ Eventually.of_forall fun ω ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp ω.continuous⟩
  · have hmp_i := (measurePreserving_eval (fun _ : Fin d ↦ canonicalWienerMeasure) i).comp
      hmp_coords
    exact ⟨fun I ↦ (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).comp hmp_i.hasLaw⟩
  · exact (iIndepFun_coordsOfEuclideanPath d).comp (fun _ (γ : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ γ t)
      (fun _ ↦ Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval t)

end CanonicalEuclideanWiener

section PathFirstExitTime

/-- Pathwise first-exit time `pathFirstExitTime U ω ∈ ℝ≥0∞` of a continuous trajectory
`ω : C(ℝ≥0, S)` from `U : Set S`, mapping `MeasureTheory.firstExitTime` from `WithTop ℝ≥0` into
`ℝ≥0∞`. -/
def pathFirstExitTime {S : Type*} [TopologicalSpace S] (U : Set S) (ω : C(ℝ≥0, S)) : ℝ≥0∞ :=
  WithTop.recTopCoe ⊤ (fun r : ℝ≥0 ↦ (r : ℝ≥0∞))
    (MeasureTheory.firstExitTime (fun r (γ : C(ℝ≥0, S)) ↦ γ r) U ω)

/-- Definitional unfolding of `pathFirstExitTime`. -/
theorem pathFirstExitTime_def {S : Type*} [TopologicalSpace S] (U : Set S) (ω : C(ℝ≥0, S)) :
    pathFirstExitTime U ω =
      WithTop.recTopCoe ⊤ (fun r : ℝ≥0 ↦ (r : ℝ≥0∞))
        (MeasureTheory.firstExitTime (fun r (γ : C(ℝ≥0, S)) ↦ γ r) U ω) := rfl

private lemma measurable_withTopNNReal_toENNReal :
    Measurable (WithTop.recTopCoe (⊤ : ℝ≥0∞) (fun r : ℝ≥0 ↦ (r : ℝ≥0∞))) := by
  refine measurable_of_Iic fun a ↦ ?_
  cases a with
  | top =>
    have huniv : WithTop.recTopCoe (⊤ : ℝ≥0∞) (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) ⁻¹' Iic ⊤ = univ := by
      ext z; simp
    exact huniv ▸ MeasurableSet.univ
  | coe t =>
    have hset : WithTop.recTopCoe (⊤ : ℝ≥0∞) (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) ⁻¹' Iic (t : ℝ≥0∞) =
        Iic (t : WithTop ℝ≥0) := by
      ext z
      cases z using WithTop.recTopCoe with
      | top => simp only [mem_preimage, mem_Iic, WithTop.recTopCoe_top, top_le_iff,
          ENNReal.coe_ne_top, WithTop.coe_ne_top]
      | coe r => simp only [mem_preimage, mem_Iic, WithTop.recTopCoe_coe, ENNReal.coe_le_coe,
          WithTop.coe_le_coe]
    rw [hset]; exact measurableSet_Iic

/-- For any open set `U : Set S` in a Borel pseudo-emetric space `S`, `pathFirstExitTime U` is Borel
measurable on `C(ℝ≥0, S)`. -/
@[fun_prop]
theorem measurable_pathFirstExitTime {S : Type*} [PseudoEMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {U : Set S} (hU : IsOpen U) : Measurable (pathFirstExitTime U) :=
  measurable_withTopNNReal_toENNReal.comp (MeasureTheory.measurable_firstExitTime
    (fun r ↦ ContinuousMap.measurable_eval r) (fun γ ↦ γ.continuous) hU)

private lemma pathFirstExitTime_le_coe_iff_firstExitTime_le {S : Type*} [TopologicalSpace S]
    (U : Set S) (ω : C(ℝ≥0, S)) (t : ℝ≥0) :
    pathFirstExitTime U ω ≤ (t : ℝ≥0∞) ↔
      MeasureTheory.firstExitTime (fun r (γ : C(ℝ≥0, S)) ↦ γ r) U ω ≤ (t : WithTop ℝ≥0) := by
  rw [pathFirstExitTime_def]
  cases MeasureTheory.firstExitTime (fun r (γ : C(ℝ≥0, S)) ↦ γ r) U ω using WithTop.recTopCoe with
  | top => simp only [WithTop.recTopCoe_top, top_le_iff, ENNReal.coe_ne_top, WithTop.coe_ne_top]
  | coe r => simp only [WithTop.recTopCoe_coe, ENNReal.coe_le_coe, WithTop.coe_le_coe]

/-- For open `U : Set S`, `pathFirstExitTime U ω ≤ (t : ℝ≥0∞)` holds if and only if `ω` exits `U` at
some time `s ≤ t`. -/
theorem pathFirstExitTime_le_coe_iff_of_isOpen {S : Type*} [TopologicalSpace S] {U : Set S}
    (hU : IsOpen U) (ω : C(ℝ≥0, S)) (t : ℝ≥0) :
    pathFirstExitTime U ω ≤ (t : ℝ≥0∞) ↔ ∃ s ≤ t, ω s ∉ U :=
  (pathFirstExitTime_le_coe_iff_firstExitTime_le U ω t).trans
    (MeasureTheory.firstExitTime_le_iff_of_isOpen hU ω.continuous t)

/-- Before the clamped exit time `clampedStopTime t (pathFirstExitTime U) ω`, the trajectory `ω`
remains inside `U`. -/
theorem mem_of_lt_clampedStopTime_pathFirstExitTime {S : Type*} [TopologicalSpace S]
    {U : Set S} {t s : ℝ≥0} {ω : C(ℝ≥0, S)}
    (hs : s < clampedStopTime t (pathFirstExitTime U) ω) : ω s ∈ U := by
  rw [clampedStopTime_apply, pathFirstExitTime_def] at hs
  refine MeasureTheory.mem_of_lt_firstExitTime (X := fun r (γ : C(ℝ≥0, S)) ↦ γ r) ?_
  cases hval : MeasureTheory.firstExitTime (fun r (γ : C(ℝ≥0, S)) ↦ γ r) U ω
    using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top s
  | coe r =>
    rw [hval, WithTop.recTopCoe_coe, ← ENNReal.coe_min, ENNReal.toNNReal_coe] at hs
    exact WithTop.coe_lt_coe.mpr (hs.trans_le (min_le_right t r))

private lemma firstExitTime_lt_top_and_clamped_eq {S : Type*} [TopologicalSpace S]
    {U : Set S} {t : ℝ≥0} {ω : C(ℝ≥0, S)} (hle : pathFirstExitTime U ω ≤ (t : ℝ≥0∞)) :
    MeasureTheory.firstExitTime (fun s (γ : C(ℝ≥0, S)) ↦ γ s) U ω < ⊤ ∧
      clampedStopTime t (pathFirstExitTime U) ω =
        (MeasureTheory.firstExitTime (fun s (γ : C(ℝ≥0, S)) ↦ γ s) U ω).untopD 0 := by
  have hle' := (pathFirstExitTime_le_coe_iff_firstExitTime_le U ω t).mp hle
  cases hval : MeasureTheory.firstExitTime (fun r (γ : C(ℝ≥0, S)) ↦ γ r) U ω
    using WithTop.recTopCoe with
  | top => exact absurd (hval ▸ hle') (WithTop.not_top_le_coe t)
  | coe r =>
    refine ⟨WithTop.coe_lt_top r, ?_⟩
    rw [clampedStopTime_apply, pathFirstExitTime_def, hval, WithTop.recTopCoe_coe,
      ← ENNReal.coe_min, ENNReal.toNNReal_coe, min_eq_right (WithTop.coe_le_coe.mp (hval ▸ hle')),
      WithTop.untopD_coe]

/-- If `U` is open and `pathFirstExitTime U ω ≤ (t : ℝ≥0∞)`, then `ω` lies outside `U` at the
clamped exit time `clampedStopTime t (pathFirstExitTime U) ω`. -/
theorem notMem_of_pathFirstExitTime_le_coe {S : Type*} [TopologicalSpace S] {U : Set S}
    (hU : IsOpen U) {t : ℝ≥0} {ω : C(ℝ≥0, S)}
    (hle : pathFirstExitTime U ω ≤ (t : ℝ≥0∞)) :
    ω (clampedStopTime t (pathFirstExitTime U) ω) ∉ U := by
  obtain ⟨hlt, heq⟩ := firstExitTime_lt_top_and_clamped_eq hle
  exact heq ▸ MeasureTheory.notMem_of_firstExitTime_lt_top hU ω.continuous hlt

/-- If `U` is open, `ω 0 ∈ U`, and `pathFirstExitTime U ω ≤ (t : ℝ≥0∞)`, then `ω` lies on
`frontier U` at the clamped exit time `clampedStopTime t (pathFirstExitTime U) ω`. -/
theorem mem_frontier_of_pathFirstExitTime_le_coe {S : Type*} [TopologicalSpace S] {U : Set S}
    (hU : IsOpen U) {t : ℝ≥0} {ω : C(ℝ≥0, S)} (h0 : ω 0 ∈ U)
    (hle : pathFirstExitTime U ω ≤ (t : ℝ≥0∞)) :
    ω (clampedStopTime t (pathFirstExitTime U) ω) ∈ frontier U := by
  obtain ⟨hlt, heq⟩ := firstExitTime_lt_top_and_clamped_eq hle
  exact heq ▸ MeasureTheory.mem_frontier_of_firstExitTime_lt_top hU ω.continuous h0 hlt

end PathFirstExitTime

/-! ### 2. Strong Markov exit, Markov property, strong Feller heat-kernel bridge, and Dynkin -/

section MarkovAndHeatKernel

private lemma measurable_continuousMap_of_eval {α : Type*} (mα : MeasurableSpace α) {d : ℕ}
    {f : α → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hf : ∀ r : ℝ≥0, Measurable[mα] (fun a ↦ f a r)) : Measurable[mα] f := by
  let _ : MeasurableSpace α := mα
  exact (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun r _ ↦ hf r

private lemma measurable_continuousMap_of_coord {α : Type*} (mα : MeasurableSpace α) {d : ℕ}
    {f : α → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hf : ∀ (r : ℝ≥0) (i : Fin d), Measurable[mα] (fun a ↦ f a r i)) : Measurable[mα] f := by
  let _ : MeasurableSpace α := mα
  refine (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun r _ ↦ ?_
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ hf r i)

private lemma ae_eval_zero_canonicalEuclideanWienerMeasure (d : ℕ) :
    ∀ᵐ ω ∂canonicalEuclideanWienerMeasure d, ω 0 = 0 := by
  have hae_coord : ∀ i : Fin d, ∀ᵐ ω ∂canonicalEuclideanWienerMeasure d, ω 0 i = 0 := fun i ↦ by
    have hlaw := ((isIndepBrownian_euclideanPathCoord d).toIsIndepPreBrownian.coord
      i).eval_zero_ae_eq_zero
    rwa [euclideanWienerPathLaw_zero] at hlaw
  filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
  ext i; exact hω i

private lemma measurable_euclideanWienerPathLaw (d : ℕ) :
    Measurable (euclideanWienerPathLaw d) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let E : Set (EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
    (fun p ↦ ContinuousMap.const ℝ≥0 p.1 + p.2) ⁻¹' s
  have htr : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
        ContinuousMap.const ℝ≥0 p.1 + p.2) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((continuous_fst.comp continuous_fst).add
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hE : MeasurableSet E := htr.measurable hs
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ euclideanWienerPathLaw d x s) =
      fun x ↦ ∫⁻ ω, E.indicator 1 (x, ω) ∂canonicalEuclideanWienerMeasure d := by
    ext x
    rw [euclideanWienerPathLaw_apply,
      Measure.map_apply (continuous_const_add_euclideanPath x).measurable hs]
    have hind : (fun ω ↦ E.indicator
        (1 : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (x, ω)) =
        (Prod.mk x ⁻¹' E).indicator 1 := by
      ext ω; by_cases h : (x, ω) ∈ E <;> simp [h]
    rw [show (fun ω ↦ ContinuousMap.const ℝ≥0 x + ω) ⁻¹' s = Prod.mk x ⁻¹' E from rfl,
      hind, lintegral_indicator_one (hE.preimage measurable_prodMk_left)]
  exact heq ▸ (measurable_const.indicator hE).lintegral_prod_right'

private lemma map_eq_canonicalEuclideanWienerMeasure_of_isIndepPreBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {Ψ : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hΨ_meas : Measurable Ψ)
    (hW : IsIndepPreBrownian (fun (i : Fin d) t ξ ↦ Ψ ξ t i) P) :
    P.map Ψ = canonicalEuclideanWienerMeasure d := by
  have := hW.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ_meas.aemeasurable).mpr this
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hΨ_meas]
  let L_I : (Fin d → I → ℝ) → (I → EuclideanSpace ℝ (Fin d)) :=
    fun g r ↦ WithLp.toLp 2 (fun i ↦ g i r)
  have hL_meas : Measurable L_I := measurable_pi_iff.mpr fun r ↦
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply r).comp (measurable_pi_apply i))
  have hcomp₁ : ContinuousMap.evalFinset I ∘ Ψ =
      L_I ∘ (fun ξ (i : Fin d) (r : I) ↦ Ψ ξ r.1 i) := by
    ext ξ r i; simp [ContinuousMap.evalFinset_apply, L_I]
  have hcomp₂ : (ContinuousMap.evalFinset I :
        C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → (I → EuclideanSpace ℝ (Fin d))) =
      L_I ∘ (fun ω (i : Fin d) (r : I) ↦ euclideanPathCoord i r.1 ω) := by
    ext ω r i; simp [ContinuousMap.evalFinset_apply, L_I]
  let μ_I : Measure (I → ℝ) := canonicalWienerMeasure.map (fun γ : C(ℝ≥0, ℝ) ↦ I.restrict (γ ·))
  have hind₁ : iIndepFun (fun (i : Fin d) ξ (r : I) ↦ Ψ ξ r.1 i) P :=
    hW.iIndepFun.comp (fun _ f (r : I) ↦ f r.1)
      (fun _ ↦ Measurable.of_eval fun r ↦ measurable_pi_apply r.1)
  have hlaw₁ : HasLaw (fun ξ (i : Fin d) (r : I) ↦ Ψ ξ r.1 i) (Measure.pi fun _ : Fin d ↦ μ_I) P :=
    hind₁.hasLaw_pi fun i ↦ ⟨((hW.coord i).hasLaw I).aemeasurable,
      ((hW.coord i).hasLaw I).map_eq.trans
        (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq.symm⟩
  have hW₂ := (isIndepBrownian_euclideanPathCoord d).toIsIndepPreBrownian
  rw [euclideanWienerPathLaw_zero] at hW₂
  have hind₂ : iIndepFun (fun (i : Fin d) ω (r : I) ↦ euclideanPathCoord i r.1 ω)
      (canonicalEuclideanWienerMeasure d) :=
    hW₂.iIndepFun.comp (fun _ f (r : I) ↦ f r.1)
      (fun _ ↦ Measurable.of_eval fun r ↦ measurable_pi_apply r.1)
  have hlaw₂ : HasLaw (fun ω (i : Fin d) (r : I) ↦ euclideanPathCoord i r.1 ω)
      (Measure.pi fun _ : Fin d ↦ μ_I) (canonicalEuclideanWienerMeasure d) :=
    hind₂.hasLaw_pi fun i ↦ ⟨((hW₂.coord i).hasLaw I).aemeasurable,
      ((hW₂.coord i).hasLaw I).map_eq.trans
        (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq.symm⟩
  rw [hcomp₁, hcomp₂,
    ← AEMeasurable.map_map_of_aemeasurable hL_meas.aemeasurable hlaw₁.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hL_meas.aemeasurable hlaw₂.aemeasurable,
    hlaw₁.map_eq, hlaw₂.map_eq]

/-- **Strong Markov property at clamped first-exit times**: for every `d : ℕ`, deterministic horizon
`t : ℝ≥0`, and open domain `U : Set (EuclideanSpace ℝ (Fin d))`, `euclideanWienerPathLaw d`
satisfies `HasStrongMarkovAt` at `clampedStopTime t (pathFirstExitTime U)`. -/
theorem hasStrongMarkovAt_clampedStopTime_pathFirstExitTime_euclideanWienerPathLaw
    (d : ℕ) (t : ℝ≥0) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    HasStrongMarkovAt (euclideanWienerPathLaw d) (clampedStopTime t (pathFirstExitTime U)) := by
  have hσ_meas : Measurable (clampedStopTime t (pathFirstExitTime U)) :=
    measurable_clampedStopTime (measurable_pathFirstExitTime hU) t
  refine HasStrongMarkovAt.mk hσ_meas fun x G H MG MH hG_meas hH_meas hG_bdd hH_bdd ↦ ?_
  let Ω := Fin d → ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω := piGluedWienerMeasure (Fin d)
  let W : Fin d → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin d)
  let ℱ := Filtration.natural (fun u (ξ : Ω) (i : Fin d) ↦ W i u ξ) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hW_filt := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
  have hW_cont (i : Fin d) (ξ : Ω) : Continuous (W i · ξ) := continuous_gluedWienerProcess (ξ i)
  let Φ₀ : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
    fun ξ ↦ euclideanPathOfCoords (fun i ↦ gluedWienerPath (ξ i))
  have hΦ₀_meas : Measurable Φ₀ := (measurable_euclideanPathOfCoords d).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_gluedWienerPath.comp (measurable_pi_apply i))
  have hΦ₀_map : P₀.map Φ₀ = canonicalEuclideanWienerMeasure d :=
    map_eq_canonicalEuclideanWienerMeasure_of_isIndepPreBrownian hΦ₀_meas
      (isIndepPreBrownian_piGluedWienerProcess (Fin d))
  let Φ_x : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun ξ ↦ ContinuousMap.const ℝ≥0 x + Φ₀ ξ
  have hΦ_x_meas : Measurable Φ_x := (continuous_const_add_euclideanPath x).measurable.comp hΦ₀_meas
  have hΦ_x_map : P₀.map Φ_x = euclideanWienerPathLaw d x := by
    rw [euclideanWienerPathLaw_apply, ← hΦ₀_map,
      Measure.map_map (continuous_const_add_euclideanPath x).measurable hΦ₀_meas]; rfl
  let X_disp := euclideanDisplacedProcess x W
  have hX_eq (r : ℝ≥0) (ξ : Ω) : X_disp r ξ = Φ_x ξ r := by
    ext i; simp [X_disp, Φ_x, Φ₀, euclideanDisplacedProcess_apply, W, piGluedWienerProcess_apply]
  have hX_cont (ξ : Ω) : Continuous (X_disp · ξ) :=
    continuous_euclideanDisplacedProcess x (fun i ↦ hW_cont i ξ)
  let τ : Ω → WithTop ℝ≥0 := fun ξ ↦ min (MeasureTheory.firstExitTime X_disp U ξ) (t : WithTop ℝ≥0)
  have hτ : IsStoppingTime ℱ τ :=
    ((adapted_euclideanDisplacedProcess x hW_filt.2.2.1).isStoppingTime_firstExitTime
      hX_cont hU).min_const t
  have hτ_le (ξ : Ω) : τ ξ ≤ (t : WithTop ℝ≥0) := min_le_right _ _
  have hτ_fin : ∀ᵐ ξ ∂P₀, τ ξ ≠ ⊤ :=
    Eventually.of_forall fun ξ ↦ ((hτ_le ξ).trans_lt (WithTop.coe_lt_top t)).ne
  let σ := clampedStopTime t (pathFirstExitTime U)
  have hσ_eq (ξ : Ω) : σ (Φ_x ξ) = (τ ξ).untopD 0 := by
    dsimp only [σ, τ]
    rw [clampedStopTime_apply, pathFirstExitTime_def,
      show MeasureTheory.firstExitTime
          (fun r (γ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ γ r) U (Φ_x ξ) =
        MeasureTheory.firstExitTime X_disp U ξ by
        simp only [MeasureTheory.firstExitTime_def, hX_eq]]
    cases MeasureTheory.firstExitTime X_disp U ξ using WithTop.recTopCoe with
    | top => rw [WithTop.recTopCoe_top, min_top_right, ENNReal.toNNReal_coe, top_inf_eq,
        WithTop.untopD_coe]
    | coe r =>
      rw [WithTop.recTopCoe_coe, ← ENNReal.coe_min, ENNReal.toNNReal_coe, ← WithTop.coe_min,
        WithTop.untopD_coe, min_comm]
  let Ψ_sh : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun ξ ↦
    ⟨fun r ↦ WithLp.toLp 2 (fun i ↦ shiftedBrownian (W i) τ r ξ),
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        simp only [shiftedBrownian_apply]
        exact ((hW_cont i ξ).comp (continuous_id.add continuous_const)).sub continuous_const)⟩
  have hΨ_sh_meas : Measurable Ψ_sh :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun r _ ↦
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
        measurable_shiftedBrownian
          (fun s ↦ (hW_filt.2.2.1 i s).mono (ℱ.le s) le_rfl) (hW_cont i) hτ r)
  have hΨ_sh_msh : Measurable[MeasurableSpace.comap
      (fun ξ (i : Fin d) (r : ℝ≥0) ↦ shiftedBrownian (W i) τ r ξ) inferInstance] Ψ_sh :=
    measurable_continuousMap_of_coord _ fun r i s hs ↦
      ⟨(fun g : Fin d → ℝ≥0 → ℝ ↦ g i r) ⁻¹' s,
        ((measurable_pi_apply r).comp (measurable_pi_apply i)) hs, rfl⟩
  have hΨ_sh_map : P₀.map Ψ_sh = canonicalEuclideanWienerMeasure d :=
    map_eq_canonicalEuclideanWienerMeasure_of_isIndepPreBrownian hΨ_sh_meas
      (hW_filt.isIndepPreBrownian_shiftedBrownian
        (fun i ↦ Eventually.of_forall (hW_cont i)) hτ hτ_fin)
  have hX_prog : IsStronglyProgressive ℱ X_disp :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun s ↦ (adapted_euclideanDisplacedProcess x hW_filt.2.2.1 s).stronglyMeasurable) hX_cont
  have huntop_meas : Measurable[hτ.measurableSpace] (fun ξ : Ω ↦ (τ ξ).untopD 0) := by
    have htime_prog : IsStronglyProgressive ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ s) :=
      StronglyAdapted.isStronglyProgressive_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_id)
    have hsv := measurable_stoppedValue htime_prog hτ
    rwa [show stoppedValue (fun (s : ℝ≥0) (_ : Ω) ↦ s) τ = fun ξ : Ω ↦ (τ ξ).untopD 0 by
      ext ξ; lift τ ξ to ℝ≥0 using ((hτ_le ξ).trans_lt (WithTop.coe_lt_top t)).ne with r hr
      rw [stoppedValue, ← hr]; rfl] at hsv
  have hstop_meas : Measurable[hτ.measurableSpace]
      (fun ξ : Ω ↦ pathStop ((τ ξ).untopD 0) (Φ_x ξ)) := by
    refine measurable_continuousMap_of_eval hτ.measurableSpace fun r ↦ ?_
    have hsv_mono := (measurable_stoppedValue hX_prog (hτ.min_const r)).mono
      ((hτ.min_const r).measurableSpace_mono hτ fun _ ↦ min_le_left _ _) le_rfl
    rwa [show stoppedValue X_disp (fun ξ ↦ min (τ ξ) (r : WithTop ℝ≥0)) =
        fun ξ : Ω ↦ (pathStop ((τ ξ).untopD 0) (Φ_x ξ)) r by
      ext ξ; lift τ ξ to ℝ≥0 using ((hτ_le ξ).trans_lt (WithTop.coe_lt_top t)).ne with u hu
      rw [pathStop_apply, ← hX_eq, stoppedValue, ← hu, ← WithTop.coe_min, WithTop.untopD_coe]
      change (X_disp (min u r) ξ) _ = (X_disp (min r u) ξ) _; rw [min_comm]] at hsv_mono
  let Ψ_pre : Ω → ℝ≥0 × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
    fun ξ ↦ ((τ ξ).untopD 0, pathStop ((τ ξ).untopD 0) (Φ_x ξ))
  have hΨ_pre_mτ : Measurable[hτ.measurableSpace] Ψ_pre := huntop_meas.prodMk hstop_meas
  have hΨ_pre_meas : Measurable Ψ_pre := hΨ_pre_mτ.mono hτ.measurableSpace_le le_rfl
  have hind_fun : IndepFun Ψ_pre Ψ_sh P₀ := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (hW_filt.indep_shiftedBrownian_stoppedMeasurableSpace hW_cont hτ hτ_fin)
      hΨ_pre_mτ.comap_le) hΨ_sh_msh.comap_le).symm
  have hprod_map : P₀.map (fun ξ ↦ (Ψ_pre ξ, Ψ_sh ξ)) =
      (P₀.map Ψ_pre).prod (canonicalEuclideanWienerMeasure d) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hΨ_pre_meas.aemeasurable
      hΨ_sh_meas.aemeasurable).mp hind_fun, hΨ_sh_map]
  have hpt (ξ : Ω) : (Ψ_pre ξ).2 t = Φ_x ξ (σ (Φ_x ξ)) := by
    have hle := hτ_le ξ
    lift τ ξ to ℝ≥0 using ((hτ_le ξ).trans_lt (WithTop.coe_lt_top t)).ne with u hu
    dsimp only [Ψ_pre]
    rw [pathStop_apply, ← hu, WithTop.untopD_coe, min_eq_right (WithTop.coe_le_coe.mp hle),
      hσ_eq, ← hu, WithTop.untopD_coe]
  have hshift_eq (ξ : Ω) :
      pathShift (σ (Φ_x ξ)) (Φ_x ξ) = ContinuousMap.const ℝ≥0 ((Ψ_pre ξ).2 t) + Ψ_sh ξ := by
    rw [hpt ξ, hσ_eq]; ext r i
    simp [pathShift_apply, Ψ_sh, Φ_x, Φ₀, shiftedBrownian_apply, W, piGluedWienerProcess_apply]
  let K_prod : (ℝ≥0 × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ G p.1 * H (p.1.1, ContinuousMap.const ℝ≥0 (p.1.2 t) + p.2)
  have hK_meas : Measurable K_prod := by
    have hadd_cont : Continuous
        (fun q : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
          ContinuousMap.const ℝ≥0 q.1 + q.2) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        ((continuous_fst.comp continuous_fst).add
          (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    exact (hG_meas.comp measurable_fst).mul
      (hH_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        (hadd_cont.measurable.comp
          (((ContinuousMap.measurable_eval t).comp (measurable_snd.comp measurable_fst)).prodMk
            measurable_snd))))
  have hMG : 0 ≤ MG := (abs_nonneg _).trans (hG_bdd (0, 0))
  have : IsProbabilityMeasure (P₀.map Ψ_pre) :=
    (Measure.isProbabilityMeasure_map_iff hΨ_pre_meas.aemeasurable).mpr inferInstance
  have hK_int : Integrable K_prod ((P₀.map Ψ_pre).prod (canonicalEuclideanWienerMeasure d)) :=
    Integrable.of_bound hK_meas.aestronglyMeasurable (MG * MH) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hG_bdd _) (hH_bdd _) (abs_nonneg _) hMG)
  let κ : Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun r ↦ euclideanWienerPathLaw d r.2,
      (measurable_euclideanWienerPathLaw d).comp measurable_snd⟩
  have : IsMarkovKernel κ :=
    ⟨fun r ↦ show IsProbabilityMeasure (euclideanWienerPathLaw d r.2) from inferInstance⟩
  have hcond_meas : Measurable
      (fun r : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ ∫ ω', H (r.1, ω') ∂euclideanWienerPathLaw d r.2) :=
    (StronglyMeasurable.integral_kernel_prod_left (κ := κ)
      (f := fun (ω' : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (r : ℝ≥0 × EuclideanSpace ℝ (Fin d)) ↦
        H (r.1, ω'))
      (hH_meas.comp ((measurable_fst.comp measurable_snd).prodMk
        measurable_fst)).stronglyMeasurable).measurable
  have hstop_σ := measurable_uncurry_pathStop.comp (hσ_meas.prodMk measurable_id)
  have hshift_σ := measurable_uncurry_pathShift.comp (hσ_meas.prodMk measurable_id)
  have heval_σ := continuous_eval.measurable.comp (measurable_id.prodMk hσ_meas)
  rw [← hΦ_x_map,
    integral_map (f := fun ω ↦ G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω))
      hΦ_x_meas.aemeasurable
      ((hG_meas.comp (hσ_meas.prodMk hstop_σ)).mul
        (hH_meas.comp (hσ_meas.prodMk hshift_σ))).aestronglyMeasurable,
    integral_map
      (f := fun ω ↦
        G (σ ω, pathStop (σ ω) ω) * ∫ ω', H (σ ω, ω') ∂euclideanWienerPathLaw d (ω (σ ω)))
      hΦ_x_meas.aemeasurable
      ((hG_meas.comp (hσ_meas.prodMk hstop_σ)).mul
        (hcond_meas.comp (hσ_meas.prodMk heval_σ))).aestronglyMeasurable]
  have hinner_pre (q : ℝ≥0 × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
      ∫ ω₂, K_prod (q, ω₂) ∂canonicalEuclideanWienerMeasure d =
        G q * ∫ ω', H (q.1, ω') ∂euclideanWienerPathLaw d (q.2 t) := by
    dsimp only [K_prod]
    rw [integral_const_mul, euclideanWienerPathLaw_apply,
      integral_map (f := fun ω' ↦ H (q.1, ω'))
        (continuous_const_add_euclideanPath (q.2 t)).measurable.aemeasurable
        (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  have hq_meas : Measurable (fun q : ℝ≥0 × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      G q * ∫ ω', H (q.1, ω') ∂euclideanWienerPathLaw d (q.2 t)) :=
    hG_meas.mul (hcond_meas.comp
      (measurable_fst.prodMk ((ContinuousMap.measurable_eval t).comp measurable_snd)))
  calc ∫ ξ, G (σ (Φ_x ξ), pathStop (σ (Φ_x ξ)) (Φ_x ξ)) *
        H (σ (Φ_x ξ), pathShift (σ (Φ_x ξ)) (Φ_x ξ)) ∂P₀
      = ∫ ξ, K_prod (Ψ_pre ξ, Ψ_sh ξ) ∂P₀ :=
        integral_congr_ae (Eventually.of_forall fun ξ ↦ by
          dsimp only [K_prod, Ψ_pre]; rw [hshift_eq ξ, hσ_eq ξ])
    _ = ∫ p, K_prod p ∂(P₀.map (fun ξ ↦ (Ψ_pre ξ, Ψ_sh ξ))) :=
        (integral_map (f := K_prod) (hΨ_pre_meas.prodMk hΨ_sh_meas).aemeasurable
          hK_meas.aestronglyMeasurable).symm
    _ = ∫ q, G q * (∫ ω', H (q.1, ω') ∂euclideanWienerPathLaw d (q.2 t)) ∂(P₀.map Ψ_pre) := by
        rw [hprod_map, integral_prod K_prod hK_int]; simp_rw [hinner_pre]
    _ = ∫ ξ, G (Ψ_pre ξ) *
          (∫ ω', H ((Ψ_pre ξ).1, ω') ∂euclideanWienerPathLaw d ((Ψ_pre ξ).2 t)) ∂P₀ :=
        integral_map
          (f := fun q : ℝ≥0 × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
            G q * ∫ ω', H (q.1, ω') ∂euclideanWienerPathLaw d (q.2 t))
          hΨ_pre_meas.aemeasurable hq_meas.aestronglyMeasurable
    _ = ∫ ξ, G (σ (Φ_x ξ), pathStop (σ (Φ_x ξ)) (Φ_x ξ)) *
          (∫ ω', H (σ (Φ_x ξ), ω') ∂euclideanWienerPathLaw d (Φ_x ξ (σ (Φ_x ξ)))) ∂P₀ :=
        integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; rw [hpt ξ, hσ_eq ξ])

/-- The `d`-dimensional Euclidean Wiener path law family `euclideanWienerPathLaw d` is a Markov path
law family on `C(ℝ≥0, EuclideanSpace ℝ (Fin d))` for every `d : ℕ`. -/
theorem isMarkovPathLawFamily_euclideanWienerPathLaw (d : ℕ) :
    IsMarkovPathLawFamily (euclideanWienerPathLaw d) := by
  rw [isMarkovPathLawFamily_iff]
  refine ⟨fun _ ↦ inferInstance, fun x ↦ ?_, measurable_euclideanWienerPathLaw d,
    fun s x G H MG MH hG_meas hH_meas hG_bdd hH_bdd ↦ ?_⟩
  · rw [euclideanWienerPathLaw_apply,
      ae_map_iff (continuous_const_add_euclideanPath x).measurable.aemeasurable
        (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    filter_upwards [ae_eval_zero_canonicalEuclideanWienerMeasure d] with ω hω
    simp [hω]
  · have hσ_univ : clampedStopTime s
        (pathFirstExitTime (univ : Set (EuclideanSpace ℝ (Fin d)))) = fun _ ↦ s := by
      ext ω
      have hexit_top : MeasureTheory.firstExitTime
          (fun r (γ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ γ r) univ ω = ⊤ := by simp
      rw [clampedStopTime_apply, pathFirstExitTime_def, hexit_top, WithTop.recTopCoe_top,
        min_top_right, ENNReal.toNNReal_coe]
    simpa only [hσ_univ] using
      (hasStrongMarkovAt_clampedStopTime_pathFirstExitTime_euclideanWienerPathLaw
        d s isOpen_univ).markov_integral x (G := fun p ↦ G p.2) (H := fun p ↦ H p.2)
        (hG_meas.comp measurable_snd) (hH_meas.comp measurable_snd)
        (fun p ↦ hG_bdd p.2) (fun p ↦ hH_bdd p.2)

private lemma lintegral_fin_prod_eq_prod {α : Type*} [MeasurableSpace α] :
    ∀ {n : ℕ} (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)]
      {f : Fin n → α → ℝ≥0∞} (_hf : ∀ i, Measurable (f i)),
      ∫⁻ x : (Fin n → α), ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i
  | 0, _, _, _, _ => by simp [Measure.pi_empty_univ]
  | n + 1, μ, _, f, hf => by
    rw [← (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    have hfn : (fun p : α × (Fin n → α) ↦
        ∏ i : Fin (n + 1), f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm
          p i)) = fun p : α × (Fin n → α) ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      ext p; rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hmeas_rest : Measurable (fun y : (Fin n → α) ↦ ∏ j, f j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    rw [hfn, show (fun j : Fin n ↦ μ (Fin.succAbove 0 j)) = fun j : Fin n ↦ μ j.succ by ext j; simp,
      lintegral_prod_mul (hf 0).aemeasurable hmeas_rest.aemeasurable,
      lintegral_fin_prod_eq_prod (fun j ↦ μ j.succ) (fun j ↦ hf j.succ), Fin.prod_univ_succ]

private lemma measurable_ofReal_heatKernel (d : ℕ) (s : ℝ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (TauCeti.heatKernel s y)) := by
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (TauCeti.heatKernel s y)) =
      fun y ↦ ENNReal.ofReal ((4 * Real.pi * s) ^
        (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
        Real.exp (-‖y‖ ^ 2 / (4 * s))) by ext y; rw [TauCeti.heatKernel_apply]]
  fun_prop

private lemma map_eval_canonicalEuclideanWienerMeasure_eq_withDensity (d : ℕ) {t : ℝ≥0}
    (ht : 0 < t) :
    (canonicalEuclideanWienerMeasure d).map (fun ω ↦ ω t) =
      volume.withDensity (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (TauCeti.heatKernel ((t : ℝ) / 2) y)) := by
  have ht_ne : t ≠ 0 := ht.ne'
  have hpi_eval : (Measure.pi fun _ : Fin d ↦ canonicalWienerMeasure).map
      (fun (f : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) ↦ f i t) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 t := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin d ↦ canonicalWienerMeasure)
      (f := fun _ (γ : C(ℝ≥0, ℝ)) ↦ γ t)
      (fun _ ↦ (ContinuousMap.measurable_eval t).aemeasurable)
    simpa only [Pi.map,
      (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval t).map_eq] using h1
  have hpi_dens : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 t) =
      volume.withDensity (fun z : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 t (z i)) := by
    refine Measure.pi_eq fun E hE ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hE),
      ← lintegral_indicator (MeasurableSet.univ_pi hE)]
    have hind_eq (z : Fin d → ℝ) :
        (univ.pi E).indicator (fun w : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 t (w i)) z =
          ∏ i : Fin d, (E i).indicator (gaussianPDF 0 t) (z i) := by
      by_cases hz : z ∈ univ.pi E
      · rw [indicator_of_mem hz]
        exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hz i trivial) _).symm
      · rw [indicator_of_notMem hz]; simp only [mem_univ_pi] at hz; push Not at hz
        obtain ⟨i₀, hi₀⟩ := hz
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _)).symm
    simp_rw [hind_eq]
    change ∫⁻ z : Fin d → ℝ, ∏ i : Fin d, (E i).indicator (gaussianPDF 0 t) (z i)
      ∂Measure.pi (fun _ : Fin d ↦ volume) = _
    rw [lintegral_fin_prod_eq_prod (fun _ ↦ volume)
      (fun i ↦ (measurable_gaussianPDF 0 t).indicator (hE i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (hE i), ← withDensity_apply _ (hE i),
      ← gaussianReal_of_var_ne_zero 0 ht_ne]
  have hev_meas : Measurable (fun (f : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) ↦ f i t) :=
    measurable_pi_iff.mpr fun i ↦ (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  rw [canonicalEuclideanWienerMeasure_def,
    Measure.map_map (ContinuousMap.measurable_eval t) (measurable_euclideanPathOfCoords d),
    show (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ω t) ∘ euclideanPathOfCoords =
      WithLp.toLp 2 ∘ (fun (f : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) ↦ f i t) from rfl,
    ← Measure.map_map (f := fun (f : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) ↦ f i t)
      (WithLp.measurable_toLp 2 _) hev_meas, hpi_eval, hpi_dens]
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply (WithLp.measurable_toLp 2 _) hS,
    withDensity_apply _ ((WithLp.measurable_toLp 2 _) hS), withDensity_apply _ hS]
  have hprod_eq (y : EuclideanSpace ℝ (Fin d)) :
      (∏ i : Fin d, gaussianPDF 0 t (y i)) =
        ENNReal.ofReal (TauCeti.heatKernel ((t : ℝ) / 2) y) := by
    simp_rw [gaussianPDF_def]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 t (y i))]
    congr 1; simp_rw [gaussianPDFReal_def, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
    have hpos : 0 < 2 * Real.pi * (t : ℝ) := by positivity
    have hpref : ((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹) ^ d =
        (4 * Real.pi * ((t : ℝ) / 2)) ^
          (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) := by
      rw [finrank_euclideanSpace_fin, show 4 * Real.pi * ((t : ℝ) / 2) = 2 * Real.pi * (t : ℝ) by
        ring, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hpos.le]; congr 1; ring
    rw [TauCeti.heatKernel_apply, hpref, show (∑ i : Fin d, -(y i) ^ 2 / (2 * (t : ℝ))) =
        -‖y‖ ^ 2 / (4 * ((t : ℝ) / 2)) by
      simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]; ring]
  have hmap_lintegral := setLIntegral_map (μ := (volume : Measure (Fin d → ℝ)))
    hS (measurable_ofReal_heatKernel d ((t : ℝ) / 2)) (WithLp.measurable_toLp 2 _)
  rw [(PiLp.volume_preserving_toLp (Fin d)).map_eq] at hmap_lintegral
  exact (setLIntegral_congr_fun ((WithLp.measurable_toLp 2 _) hS) fun z _ ↦
    hprod_eq (WithLp.toLp 2 z)).trans hmap_lintegral.symm

/-- **Heat-kernel expectation bridge**: for every `d : ℕ`, `0 < t`, measurable
`f : EuclideanSpace ℝ (Fin d) → ℝ`, and starting point `x : EuclideanSpace ℝ (Fin d)`,
`∫ ω, f (ω t) ∂euclideanWienerPathLaw d x = (TauCeti.heatKernel ((t : ℝ) / 2) ⋆ f) x`. -/
theorem integral_eval_euclideanWienerPathLaw_eq_heatKernel_convolution {d : ℕ} {t : ℝ≥0}
    (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, f (ω t) ∂euclideanWienerPathLaw d x =
      (TauCeti.heatKernel ((t : ℝ) / 2) ⋆ f) x := by
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  calc ∫ ω, f (ω t) ∂euclideanWienerPathLaw d x
      = ∫ ω, f (x + ω t) ∂canonicalEuclideanWienerMeasure d := by
        rw [euclideanWienerPathLaw_apply, integral_map (f := fun ω ↦ f (ω t))
          (continuous_const_add_euclideanPath x).measurable.aemeasurable
          (hf.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable]; rfl
    _ = ∫ y, f (x + y) ∂((canonicalEuclideanWienerMeasure d).map (fun ω ↦ ω t)) :=
        (integral_map (f := fun y : EuclideanSpace ℝ (Fin d) ↦ f (x + y))
          (ContinuousMap.measurable_eval t).aemeasurable
          (hf.comp (measurable_const_add x)).aestronglyMeasurable).symm
    _ = (TauCeti.heatKernel ((t : ℝ) / 2) ⋆ f) x := by
        rw [map_eval_canonicalEuclideanWienerMeasure_eq_withDensity d ht,
          integral_withDensity_eq_integral_toReal_smul
            (measurable_ofReal_heatKernel d ((t : ℝ) / 2))
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        simp_rw [ENNReal.toReal_ofReal (TauCeti.heatKernel_pos (half_pos htR) _).le, smul_eq_mul]
        rw [← MeasureTheory.integral_neg_eq_self
          (fun y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel ((t : ℝ) / 2) y * f (x + y))
          volume]
        simp_rw [TauCeti.heatKernel_neg, ← sub_eq_add_neg]
        rw [convolution_def]; simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- The `d`-dimensional Euclidean Wiener path law family `euclideanWienerPathLaw d` is a strong
Feller path family on `C(ℝ≥0, EuclideanSpace ℝ (Fin d))` for every `d : ℕ`. -/
theorem isStrongFellerPathFamily_euclideanWienerPathLaw (d : ℕ) :
    IsStrongFellerPathFamily (euclideanWienerPathLaw d) := by
  rw [isStrongFellerPathFamily_iff]; intro t ht f M hf hf_bdd
  rw [funext (integral_eval_euclideanWienerPathLaw_eq_heatKernel_convolution ht hf)]
  exact (TauCeti.contDiff_heatKernel_convolution (half_pos (NNReal.coe_pos.mpr ht))
    (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hf_bdd y)).continuous

/-- **Dynkin generator formula for `euclideanWienerPathLaw`**: for every compactly supported `C²`
test function `φ : EuclideanSpace ℝ (Fin d) → ℝ`, horizon `t : ℝ≥0`, and starting point `x`,
`∫ ω, φ (ω t) ∂euclideanWienerPathLaw d x - φ x` equals the time integral of
`(1 / 2) * Δ φ` along `euclideanWienerPathLaw d x` over `0..t`. -/
theorem integral_eval_sub_eq_intervalIntegral_half_laplacian_euclideanWienerPathLaw
    {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, φ (ω t) ∂euclideanWienerPathLaw d x - φ x =
      ∫ s in (0 : ℝ)..(t : ℝ),
        ∫ ω, (1 / 2 : ℝ) * Δ φ (ω (Real.toNNReal s)) ∂euclideanWienerPathLaw d x := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · rw [NNReal.coe_zero, intervalIntegral.integral_same,
      integral_congr_ae (((isMarkovPathLawFamily_euclideanWienerPathLaw d).ae_eval_zero_eq x).mono
        fun ω hω ↦ congrArg φ hω), integral_const, probReal_univ, one_smul, sub_self]
  · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
    rw [integral_eval_euclideanWienerPathLaw_eq_heatKernel_convolution ht
        hφ.continuous.measurable x,
      TauCeti.heatKernel_convolution_sub_eq_integral hφ hc (half_pos htR) x]
    have hcov := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ (TauCeti.heatKernel u ⋆ Δ φ) x) (a := (0 : ℝ)) (b := (t : ℝ))
      (c := (1 / 2 : ℝ)) (by norm_num)
    simp only [mul_zero, one_div, inv_inv, smul_eq_mul] at hcov
    rw [show (2 : ℝ)⁻¹ * (t : ℝ) = (t : ℝ) / 2 by ring] at hcov
    rw [show ∫ u in (0 : ℝ)..((t : ℝ) / 2), (TauCeti.heatKernel u ⋆ Δ φ) x =
        ∫ s in (0 : ℝ)..(t : ℝ), (1 / 2 : ℝ) * (TauCeti.heatKernel (s / 2) ⋆ Δ φ) x by
      rw [intervalIntegral.integral_const_mul, one_div,
        show (fun s : ℝ ↦ (TauCeti.heatKernel (s / 2) ⋆ Δ φ) x) =
          fun s : ℝ ↦ (TauCeti.heatKernel ((2 : ℝ)⁻¹ * s) ⋆ Δ φ) x by ext s; ring_nf]; linarith]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le htR.le]; refine Eventually.of_forall fun s hs ↦ ?_
    rw [show s / 2 = ((Real.toNNReal s : ℝ≥0) : ℝ) / 2 by rw [Real.coe_toNNReal s hs.1.le],
      ← integral_eval_euclideanWienerPathLaw_eq_heatKernel_convolution
        (Real.toNNReal_pos.mpr hs.1) hφ.continuous_laplacian.measurable x, ← integral_const_mul]

end MarkovAndHeatKernel

/-! ### 3. Quantitative norm tail, reflection exit tail, and ballistic tube lower bound -/

section QuantitativeTails

/-- Explicit positive prefactor constant for the `d`-dimensional Euclidean Wiener norm tail bound
on `(1, ∞)`. -/
def euclideanNormTailConst (d : ℕ) : ℝ :=
  max (2 * ((2 : ℝ) ^ (1 - (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)))
    (Real.exp (d : ℝ) * Real.sqrt (2 * (d : ℝ)))

/-- Definitional unfolding of `euclideanNormTailConst`. -/
theorem euclideanNormTailConst_def (d : ℕ) :
    euclideanNormTailConst d =
      max (2 * ((2 : ℝ) ^ (1 - (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)))
        (Real.exp (d : ℝ) * Real.sqrt (2 * (d : ℝ))) := rfl

/-- For `1 ≤ d`, `euclideanNormTailConst d` is strictly positive. -/
theorem euclideanNormTailConst_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < euclideanNormTailConst d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact lt_max_of_lt_right (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))

private lemma hasLaw_norm_eval_euclideanWienerPathLaw_zero (d : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ‖ω t‖)
      (chiMeasure (d : ℝ) (Real.sqrt (t : ℝ))) (euclideanWienerPathLaw d 0) := by
  have hlaw :=
    (isIndepBrownian_euclideanPathCoord d).toIsIndepPreBrownian.hasLaw_besselProcess_zero ht
  rw [Fintype.card_fin] at hlaw
  have heq : besselProcess 0 (euclideanPathCoord (d := d)) t =
      fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ‖ω t‖ := by
    ext ω
    rw [besselProcess_apply, squaredBesselProcess_apply, ← Real.sqrt_sq (norm_nonneg (ω t))]
    congr 1; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rwa [heq] at hlaw

/-- Diffusive scaling identity for the Euclidean norm tail of `euclideanWienerPathLaw d 0`:
for every `0 < t` and threshold `M : ℝ`,
`P.real {ω | M ≤ ‖ω t‖} = P.real {ω | M / √t ≤ ‖ω 1‖}`. -/
theorem probReal_norm_ge_eq_unit_time (d : ℕ) {t : ℝ≥0} (ht : 0 < t) (M : ℝ) :
    (euclideanWienerPathLaw d 0).real {ω | M ≤ ‖ω t‖} =
      (euclideanWienerPathLaw d 0).real {ω | M / Real.sqrt (t : ℝ) ≤ ‖ω 1‖} := by
  have hst_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht)
  have hlaw_t := hasLaw_norm_eval_euclideanWienerPathLaw_zero d ht
  have hlaw_1 := hasLaw_norm_eval_euclideanWienerPathLaw_zero d (zero_lt_one' ℝ≥0)
  rw [NNReal.coe_one, Real.sqrt_one] at hlaw_1
  have hscale : (chiMeasure (d : ℝ) 1).map (fun x : ℝ ↦ Real.sqrt (t : ℝ) * x) =
      chiMeasure (d : ℝ) (Real.sqrt (t : ℝ)) := by
    simpa only [mul_one] using chiMeasure_map_const_mul (k := (d : ℝ)) (s := 1) hst_pos
  have hm_t : MeasurableSet {x : ℝ | M ≤ x} := measurableSet_Ici
  have hm_1 : MeasurableSet {x : ℝ | M / Real.sqrt (t : ℝ) ≤ x} := measurableSet_Ici
  rw [measureReal_def, measureReal_def, hlaw_t.measure_eq hm_t, hlaw_1.measure_eq hm_1,
    ← hscale, Measure.map_apply (measurable_const_mul _) hm_t]
  congr 2; ext x; simp only [mem_preimage, mem_ofPred_eq]; exact (div_le_iff₀' hst_pos).symm

private lemma tendsto_rpow_mul_exp_neg_half_sq_atTop (d : ℕ) :
    Tendsto (fun u : ℝ ↦ -u ^ ((d : ℝ) - 2) * Real.exp (-u ^ 2 / 2)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  have hu_pos : 0 < u := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hu_pos _),
    abs_of_pos (Real.exp_pos _)]
  have hrpow : u ^ ((d : ℝ) - 2) ≤ u ^ d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact mul_le_mul hrpow (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)

/-- **Unit-time Gaussian Euclidean norm tail bound**: for `1 ≤ d` and `1 < z`,
`(euclideanWienerPathLaw d 0).real {ω | z ≤ ‖ω 1‖} ≤
  euclideanNormTailConst d * exp (-z ^ 2 / 2) * z ^ (d - 2)`. -/
theorem norm_tail_bound_unit_time {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : 1 < z) :
    (euclideanWienerPathLaw d 0).real {ω | z ≤ ‖ω 1‖} ≤
      euclideanNormTailConst d * Real.exp (-z ^ 2 / 2) * z ^ ((d : ℝ) - 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hz_pos : 0 < z := zero_lt_one.trans hz
  rcases le_or_gt (Real.sqrt (2 * (d : ℝ))) z with hz_hi | hz_lo
  · have hlaw_1 := hasLaw_norm_eval_euclideanWienerPathLaw_zero d (zero_lt_one' ℝ≥0)
    rw [NNReal.coe_one, Real.sqrt_one] at hlaw_1
    have hprob_eq : (euclideanWienerPathLaw d 0).real {ω | z ≤ ‖ω 1‖} =
        ∫ u in Ioi z, chiPDFReal (d : ℝ) 1 u := by
      have hm_z : MeasurableSet {x : ℝ | z ≤ x} := measurableSet_Ici
      rw [measureReal_def, hlaw_1.measure_eq hm_z,
        chiMeasure_eq_withDensity hd_pos, withDensity_apply _ hm_z]
      have hmeas_pdf : Measurable (chiPDF (d : ℝ) 1) := by
        rw [funext (chiPDF_eq_ofReal (d : ℝ) 1)]; refine ENNReal.measurable_ofReal.comp ?_
        rw [show chiPDFReal (d : ℝ) 1 = fun x : ℝ ↦ if 0 < x then
            (2 : ℝ) ^ (1 - (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
              x ^ ((d : ℝ) - 1) * Real.exp (-x ^ 2 / 2) else 0 by
          ext x; by_cases hx : 0 < x
          · rw [ite_eq_left hx, chiPDFReal_of_pos hd_pos zero_lt_one hx]; simp
          · rw [ite_eq_right hx, chiPDFReal_of_nonpos (not_lt.mp hx)]]
        exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
      rw [← integral_toReal hmeas_pdf.aemeasurable
        (Eventually.of_forall fun x ↦ by rw [chiPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
      simp_rw [chiPDF_eq_ofReal, ENNReal.toReal_ofReal (chiPDFReal_nonneg _ _ _)]
      exact integral_Ici_eq_integral_Ioi
    rw [hprob_eq]
    let g : ℝ → ℝ := fun u ↦ -u ^ ((d : ℝ) - 2) * Real.exp (-u ^ 2 / 2)
    let g' : ℝ → ℝ := fun u ↦
      (u ^ ((d : ℝ) - 1) - ((d : ℝ) - 2) * u ^ ((d : ℝ) - 3)) * Real.exp (-u ^ 2 / 2)
    have hderiv : ∀ u ∈ Ici z, HasDerivAt g (g' u) u := fun u hu ↦ by
      have hu_pos : 0 < u := hz_pos.trans_le hu
      have hd1 : HasDerivAt (fun x : ℝ ↦ -x ^ ((d : ℝ) - 2))
          (-(((d : ℝ) - 2) * u ^ (((d : ℝ) - 2) - 1))) u :=
        (Real.hasDerivAt_rpow_const (x := u) (p := (d : ℝ) - 2) (Or.inl hu_pos.ne')).neg
      have hq : HasDerivAt (fun v : ℝ ↦ -v ^ 2 / 2) (-u) u := by
        convert ((hasDerivAt_pow 2 u).neg).div_const 2 using 1; ring
      refine (hd1.mul hq.exp).congr_deriv ?_
      have hr1 : u ^ ((d : ℝ) - 2) * u = u ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_add_one hu_pos.ne' ((d : ℝ) - 2)]; congr 1; ring
      dsimp only [g']; rw [show ((d : ℝ) - 2) - 1 = (d : ℝ) - 3 by ring]
      linear_combination (Real.exp (-u ^ 2 / 2)) * hr1
    have hg'_dom : ∀ u ∈ Ioi z,
        u ^ ((d : ℝ) - 1) * Real.exp (-u ^ 2 / 2) ≤ 2 * g' u := fun u hu ↦ by
      have hu_pos : 0 < u := hz_pos.trans hu
      have hu_sq : 2 * (d : ℝ) ≤ u ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hz_hi.trans hu.le) 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      dsimp only [g']
      rw [show u ^ ((d : ℝ) - 1) = u ^ ((d : ℝ) - 3) * u ^ 2 by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; congr 1; push_cast; ring]
      linarith [mul_nonneg (mul_nonneg (show 0 ≤ u ^ 2 - 2 * ((d : ℝ) - 2) by linarith)
        (Real.rpow_nonneg hu_pos.le ((d : ℝ) - 3))) (Real.exp_pos (-u ^ 2 / 2)).le]
    have hg'_nonneg : ∀ u ∈ Ioi z, 0 ≤ g' u := fun u hu ↦ by
      have hu_pos : 0 < u := hz_pos.trans hu
      linarith [hg'_dom u hu, show 0 ≤ u ^ ((d : ℝ) - 1) * Real.exp (-u ^ 2 / 2) by positivity]
    have hg_tendsto := tendsto_rpow_mul_exp_neg_half_sq_atTop d
    have hg'_int := integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg hg_tendsto
    let pref : ℝ := (2 : ℝ) ^ (1 - (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)
    have hpref_pos : 0 < pref :=
      div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (half_pos hd_pos))
    have hpdf_le : ∀ u ∈ Ioi z, chiPDFReal (d : ℝ) 1 u ≤ (2 * pref) * g' u := fun u hu ↦ by
      rw [chiPDFReal_of_pos hd_pos zero_lt_one (hz_pos.trans hu)]; simp only [div_one]
      linarith [mul_le_mul_of_nonneg_left (hg'_dom u hu) hpref_pos.le]
    have hchi_int : IntegrableOn (chiPDFReal (d : ℝ) 1) (Ioi z) := by
      refine (hg'_int.const_mul (2 * pref)).mono' ?_ ?_
      · refine (ContinuousOn.congr (f := fun u : ℝ ↦
            pref * u ^ ((d : ℝ) - 1) * Real.exp (-u ^ 2 / 2)) ?_
            fun u hu ↦ ?_).aestronglyMeasurable measurableSet_Ioi
        · exact (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun u hu ↦ Or.inl (hz_pos.trans hu).ne')).mul
            (Real.continuous_exp.comp (by fun_prop)).continuousOn
        · rw [chiPDFReal_of_pos hd_pos zero_lt_one (hz_pos.trans hu)]; simp [pref]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (chiPDFReal_nonneg _ _ _)]; exact hpdf_le u hu
    refine (setIntegral_mono_on hchi_int (hg'_int.const_mul _) measurableSet_Ioi hpdf_le).trans ?_
    rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg hg_tendsto]
    simp only [g, sub_neg_eq_add, zero_add, neg_mul]
    rw [show 2 * pref * (z ^ ((d : ℝ) - 2) * Real.exp (-z ^ 2 / 2)) =
        (2 * pref) * Real.exp (-z ^ 2 / 2) * z ^ ((d : ℝ) - 2) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      (Real.rpow_nonneg hz_pos.le _)
  · have hprob_le_one : (euclideanWienerPathLaw d 0).real {ω | z ≤ ‖ω 1‖} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hsq := pow_le_pow_left₀ hz_pos.le hz_lo.le 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hexp_ge : Real.exp (-(d : ℝ)) ≤ Real.exp (-z ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (2 * (d : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hrpow_ge : (Real.sqrt (2 * (d : ℝ)))⁻¹ ≤ z ^ ((d : ℝ) - 2) := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · push_cast at hz_lo ⊢; norm_num; rw [Real.rpow_neg_one]
        exact inv_anti₀ hz_pos (by simpa using hz_lo.le)
      · have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        exact (inv_le_one_of_one_le₀ ((Real.le_sqrt zero_le_one (by positivity)).mpr
          (by linarith))).trans (Real.one_le_rpow hz.le (by linarith))
    have h1_eq : (1 : ℝ) = (Real.exp (d : ℝ) * Real.sqrt (2 * (d : ℝ))) *
        Real.exp (-(d : ℝ)) * (Real.sqrt (2 * (d : ℝ)))⁻¹ := by
      rw [show (Real.exp (d : ℝ) * Real.sqrt (2 * (d : ℝ))) * Real.exp (-(d : ℝ)) *
          (Real.sqrt (2 * (d : ℝ)))⁻¹ = (Real.exp (d : ℝ) * Real.exp (-(d : ℝ))) *
          (Real.sqrt (2 * (d : ℝ)) * (Real.sqrt (2 * (d : ℝ)))⁻¹) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
    refine hprob_le_one.trans (h1_eq.trans_le ?_)
    exact mul_le_mul
      (mul_le_mul (le_max_right _ _) hexp_ge (Real.exp_pos _).le (euclideanNormTailConst_pos hd).le)
      hrpow_ge (inv_nonneg.mpr hsqrt_pos.le)
      (mul_nonneg (euclideanNormTailConst_pos hd).le (Real.exp_pos _).le)

/-- **Scaled Gaussian Euclidean norm tail bound at time `t > 0`**: for `1 ≤ d`, `0 < t`, and
`√t < M`,
`(euclideanWienerPathLaw d 0).real {ω | M ≤ ‖ω t‖} ≤
  euclideanNormTailConst d * exp (-M ^ 2 / (2 * t)) * (M / √t) ^ (d - 2)`. -/
theorem norm_tail_bound_at_time {d : ℕ} (hd : 1 ≤ d) {t : ℝ≥0} (ht : 0 < t)
    {M : ℝ} (hM : Real.sqrt (t : ℝ) < M) :
    (euclideanWienerPathLaw d 0).real {ω | M ≤ ‖ω t‖} ≤
      euclideanNormTailConst d * Real.exp (-M ^ 2 / (2 * (t : ℝ))) *
        (M / Real.sqrt (t : ℝ)) ^ ((d : ℝ) - 2) := by
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  rw [probReal_norm_ge_eq_unit_time d ht M]
  refine (norm_tail_bound_unit_time hd ((one_lt_div (Real.sqrt_pos.mpr htR)).mpr hM)).trans_eq ?_
  rw [show -(M / Real.sqrt (t : ℝ)) ^ 2 / 2 = -M ^ 2 / (2 * (t : ℝ)) by
    rw [div_pow, Real.sq_sqrt htR.le]; ring]

/-- **Existential Gaussian Euclidean norm tail bound** at unit time and arbitrary positive time
`t > 0` for `euclideanWienerPathLaw d 0` (`1 ≤ d`). -/
theorem exists_norm_tail_bound_euclideanWienerPathLaw {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0,
      (∀ z : ℝ, 1 < z →
        (euclideanWienerPathLaw d 0).real {ω | z ≤ ‖ω 1‖} ≤
          C * Real.exp (-z ^ 2 / 2) * z ^ ((d : ℝ) - 2)) ∧
      (∀ t : ℝ≥0, 0 < t → ∀ M : ℝ, Real.sqrt (t : ℝ) < M →
        (euclideanWienerPathLaw d 0).real {ω | M ≤ ‖ω t‖} ≤
          C * Real.exp (-M ^ 2 / (2 * (t : ℝ))) * (M / Real.sqrt (t : ℝ)) ^ ((d : ℝ) - 2)) :=
  ⟨euclideanNormTailConst d, euclideanNormTailConst_pos hd,
    fun _ hz ↦ norm_tail_bound_unit_time hd hz,
    fun _ ht _ hM ↦ norm_tail_bound_at_time hd ht hM⟩

/-- The running-maximum norm event `{ω | ∃ s ≤ t, M ≤ ‖ω s‖}` is Borel measurable on
`C(ℝ≥0, EuclideanSpace ℝ (Fin d))` for every `d : ℕ`, `t : ℝ≥0`, and `M : ℝ`. -/
theorem measurableSet_exists_norm_ge (d : ℕ) (t : ℝ≥0) (M : ℝ) :
    MeasurableSet {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ∃ s ≤ t, M ≤ ‖ω s‖} := by
  rcases le_or_gt M 0 with hM0 | hM_pos
  · rw [show {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ∃ s ≤ t, M ≤ ‖ω s‖} = univ from
      eq_univ_of_forall fun ω ↦ ⟨0, zero_le (a := t), hM0.trans (norm_nonneg _)⟩]
    exact MeasurableSet.univ
  · rw [show {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ∃ s ≤ t, M ≤ ‖ω s‖} =
        pathFirstExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M) ⁻¹' Iic (t : ℝ≥0∞) by
      ext ω; rw [mem_preimage, mem_Iic, pathFirstExitTime_le_coe_iff_of_isOpen Metric.isOpen_ball]
      simp [Metric.mem_ball, dist_zero_right]]
    exact (measurable_pathFirstExitTime Metric.isOpen_ball) measurableSet_Iic

/-- **Multidimensional running-maximum reflection bound**: for every `d : ℕ`, `t : ℝ≥0`, and
`0 ≤ M`,
`(euclideanWienerPathLaw d 0).real {ω | ∃ s ≤ t, M ≤ ‖ω s‖} ≤
  2 ^ d * (euclideanWienerPathLaw d 0).real {ω | M ≤ ‖ω t‖}`. -/
theorem probReal_exists_norm_ge_le_two_pow_mul (d : ℕ) (t : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    (euclideanWienerPathLaw d 0).real {ω | ∃ s ≤ t, M ≤ ‖ω s‖} ≤
      (2 : ℝ) ^ d * (euclideanWienerPathLaw d 0).real {ω | M ≤ ‖ω t‖} := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · rw [show {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ∃ s ≤ (0 : ℝ≥0), M ≤ ‖ω s‖} =
        {ω | M ≤ ‖ω 0‖} by ext ω; simp]
    exact (one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) measureReal_nonneg)
  · rw [euclideanWienerPathLaw_zero]
    let P := canonicalEuclideanWienerMeasure d
    let W_inc : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun r γ ↦ γ r - γ 0
    have hW_inc : IsPreBrownianReal W_inc canonicalWienerMeasure := by
      simpa only [W_inc, zero_add] using isPreBrownianReal_eval_canonicalWienerMeasure.shift 0
    have hW_inc_sm : ∀ r, StronglyMeasurable (W_inc r) := fun r ↦
      ((ContinuousMap.measurable_eval r).sub (ContinuousMap.measurable_eval 0)).stronglyMeasurable
    have hW_inc_cont : ∀ γ : C(ℝ≥0, ℝ), Continuous (W_inc · γ) :=
      fun γ ↦ γ.continuous.sub continuous_const
    let g_max (b : Bool) : C(ℝ≥0, ℝ) → ℝ :=
      if b then processRunningMax W_inc t else processRunningMax (-W_inc) t
    have hg_meas (b : Bool) : Measurable (g_max b) := by
      cases b
      · exact measurable_processRunningMax
          (fun r ↦ (hW_inc_sm r).neg.measurable) (fun γ ↦ (hW_inc_cont γ).neg) t
      · exact measurable_processRunningMax (fun r ↦ (hW_inc_sm r).measurable) hW_inc_cont t
    have hg_law (b : Bool) :
        HasLaw (g_max b) (foldedNormalMeasure 0 (Real.sqrt (t : ℝ))) canonicalWienerMeasure := by
      cases b
      · exact (hW_inc.neg.isFilteredPreBrownianReal_natural
          fun r ↦ (hW_inc_sm r).neg).hasLaw_processRunningMax_foldedNormalMeasure
          (fun γ ↦ (hW_inc_cont γ).neg) (fun γ ↦ by simp [W_inc]) ht
      · exact (hW_inc.isFilteredPreBrownianReal_natural
          hW_inc_sm).hasLaw_processRunningMax_foldedNormalMeasure hW_inc_cont
          (fun γ ↦ sub_self (γ 0)) ht
    let Y (σ : Fin d → Bool) (i : Fin d) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : ℝ :=
      g_max (σ i) (coordsOfEuclideanPath ω i)
    have hae0 : {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ∃ s ≤ t, M ≤ ‖ω s‖} =ᵐ[P]
        {ω | ω 0 = 0 ∧ ∃ s ≤ t, M ≤ ‖ω s‖} := by
      filter_upwards [ae_eval_zero_canonicalEuclideanWienerMeasure d] with ω h0
      exact ⟨fun h ↦ ⟨h0, h⟩, fun h ↦ h.2⟩
    have hcover : {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ω 0 = 0 ∧ ∃ s ≤ t, M ≤ ‖ω s‖} ⊆
        ⋃ σ : Fin d → Bool, {ω | M ^ 2 ≤ ∑ i : Fin d, (Y σ i ω) ^ 2} := by
      rintro ω ⟨h0, s, hs, hMs⟩
      refine mem_iUnion.mpr ⟨fun i ↦ decide (0 ≤ ω s i), ?_⟩
      rw [mem_ofPred_eq]
      have hM_sq : M ^ 2 ≤ ∑ i : Fin d, (ω s i) ^ 2 := by
        simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ hM hMs 2
      refine hM_sq.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hs_mem : s ∈ Icc (0 : ℝ≥0) t := ⟨zero_le (a := s), hs⟩
      have h0i : ω 0 i = 0 := by rw [h0]; rfl
      by_cases hi : 0 ≤ ω s i
      · simp only [Y, g_max, decide_eq_true hi, ↓reduceIte]
        have hle := le_processRunningMax_of_mem_Icc (hW_inc_cont (coordsOfEuclideanPath ω i)) hs_mem
        exact pow_le_pow_left₀ hi (by simpa [W_inc, coordsOfEuclideanPath, h0i] using hle) 2
      · simp only [Y, g_max, decide_eq_false hi, Bool.false_eq_true, ↓reduceIte]
        have hle := le_processRunningMax_of_mem_Icc (X := -W_inc)
          (show Continuous ((-W_inc) · (coordsOfEuclideanPath ω i)) from
            (hW_inc_cont (coordsOfEuclideanPath ω i)).neg) hs_mem
        rw [← neg_sq]
        exact pow_le_pow_left₀ (by linarith)
          (by simpa [W_inc, coordsOfEuclideanPath, h0i] using hle) 2
    have hσ_eq (σ : Fin d → Bool) :
        P.real {ω | M ^ 2 ≤ ∑ i : Fin d, (Y σ i ω) ^ 2} = P.real {ω | M ≤ ‖ω t‖} := by
      have hmp := measurePreserving_coordsOfEuclideanPath d
      have hlaw_Y : HasLaw (fun ω (i : Fin d) ↦ Y σ i ω)
          (Measure.pi fun _ : Fin d ↦ foldedNormalMeasure 0 (Real.sqrt (t : ℝ))) P :=
        ((iIndepFun_coordsOfEuclideanPath d).comp (fun i ↦ g_max (σ i))
          (fun i ↦ hg_meas (σ i))).hasLaw_pi fun i ↦ (hg_law (σ i)).comp
            ((measurePreserving_eval (fun _ : Fin d ↦ canonicalWienerMeasure) i).comp hmp).hasLaw
      have hlaw_abs_1 : HasLaw (fun γ : C(ℝ≥0, ℝ) ↦ |γ t|)
          (foldedNormalMeasure 0 (Real.sqrt (t : ℝ))) canonicalWienerMeasure :=
        (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval
          t).abs_gaussianReal_foldedNormalMeasure ht.ne'
      have hlaw_abs : HasLaw (fun (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (i : Fin d) ↦ |ω t i|)
          (Measure.pi fun _ : Fin d ↦ foldedNormalMeasure 0 (Real.sqrt (t : ℝ))) P :=
        ((iIndepFun_coordsOfEuclideanPath d).comp (fun _ (γ : C(ℝ≥0, ℝ)) ↦ |γ t|)
          (fun _ ↦ continuous_abs.measurable.comp (ContinuousMap.measurable_eval t))).hasLaw_pi
          fun i ↦ hlaw_abs_1.comp
            ((measurePreserving_eval (fun _ : Fin d ↦ canonicalWienerMeasure) i).comp hmp).hasLaw
      let sq_sum : (Fin d → ℝ) → ℝ := fun v ↦ ∑ i : Fin d, (v i) ^ 2
      have hsq_meas : Measurable sq_sum :=
        Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
      have hset_norm : {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | M ≤ ‖ω t‖} =
          (fun ω i ↦ |ω t i|) ⁻¹' (sq_sum ⁻¹' Ici (M ^ 2)) := by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_Ici, sq_sum, sq_abs]
        have hnsq := EuclideanSpace.norm_sq_eq (ω t)
        simp only [Real.norm_eq_abs, sq_abs] at hnsq
        exact hnsq ▸ (sq_le_sq₀ hM (norm_nonneg _)).symm
      change P.real ((fun ω i ↦ Y σ i ω) ⁻¹' (sq_sum ⁻¹' Ici (M ^ 2))) = _
      rw [hset_norm, measureReal_def, measureReal_def,
        ← Measure.map_apply_of_aemeasurable hlaw_Y.aemeasurable (hsq_meas measurableSet_Ici),
        ← Measure.map_apply_of_aemeasurable hlaw_abs.aemeasurable (hsq_meas measurableSet_Ici),
        hlaw_Y.map_eq, hlaw_abs.map_eq]
    calc P.real {ω | ∃ s ≤ t, M ≤ ‖ω s‖}
        = P.real {ω | ω 0 = 0 ∧ ∃ s ≤ t, M ≤ ‖ω s‖} := measureReal_congr hae0
      _ ≤ ∑ σ : Fin d → Bool, P.real {ω | M ^ 2 ≤ ∑ i : Fin d, (Y σ i ω) ^ 2} :=
          (measureReal_mono hcover).trans (measureReal_iUnion_fintype_le _)
      _ = (2 : ℝ) ^ d * P.real {ω | M ≤ ‖ω t‖} := by
          simp_rw [hσ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma canonicalWienerMeasure_bridgeRunningMaxAbs_inter_eval_eq {t : ℝ≥0} (ht : 0 < t)
    (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    canonicalWienerMeasure
        ({γ : C(ℝ≥0, ℝ) | bridgeRunningMaxAbs t (fun r (η : C(ℝ≥0, ℝ)) ↦ η r) γ ≤ c} ∩
          {γ : C(ℝ≥0, ℝ) | γ t ∈ S}) =
      canonicalWienerMeasure
          {γ : C(ℝ≥0, ℝ) | bridgeRunningMaxAbs t (fun r (η : C(ℝ≥0, ℝ)) ↦ η r) γ ≤ c} *
        canonicalWienerMeasure {γ : C(ℝ≥0, ℝ) | γ t ∈ S} := by
  let W_ev : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun r η ↦ η r
  let E_rat : Set (ℝ≥0 → ℝ) :=
    {b | |b 0| ≤ c} ∩ ⋂ (q : ℚ), ⋂ (_ : (q : ℝ).toNNReal ≤ t), {b | |b (q : ℝ).toNNReal| ≤ c}
  have hE_meas : MeasurableSet E_rat :=
    (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply 0))
      measurable_const).inter (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le
          (continuous_abs.measurable.comp (measurable_pi_apply (q : ℝ).toNNReal)) measurable_const)
  have hpre_eq : {γ : C(ℝ≥0, ℝ) | bridgeRunningMaxAbs t W_ev γ ≤ c} =
      (fun γ r ↦ brownianBridge t W_ev r γ) ⁻¹' E_rat := by
    ext γ
    simp only [mem_ofPred_eq, mem_preimage, E_rat, mem_inter_iff, mem_iInter]
    rw [bridgeRunningMaxAbs_le_iff γ.continuous t c]
    refine ⟨fun h ↦ ⟨h 0 ⟨le_rfl, zero_le (a := t)⟩,
      fun q hqt ↦ h _ ⟨zero_le (a := (q : ℝ).toNNReal), hqt⟩⟩, ?_⟩
    rintro ⟨h0, hq⟩ r ⟨_, hrt⟩
    rcases eq_or_lt_of_le (zero_le (a := r)) with rfl | hr_pos
    · exact h0
    rcases hrt.eq_or_lt with rfl | hr_lt
    · simpa [brownianBridge_self] using (abs_nonneg _).trans h0
    by_contra hgt
    have hcont_b : Continuous (fun u : ℝ≥0 ↦ |brownianBridge t W_ev u γ|) := by
      refine Continuous.abs ?_
      rw [funext fun u ↦ brownianBridge_eq_min ht W_ev u γ]
      exact (γ.continuous.comp (continuous_id.min continuous_const)).sub
        (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).mul
          continuous_const)
    have hopen : IsOpen (Ioo (0 : ℝ≥0) t ∩ {u : ℝ≥0 | c < |brownianBridge t W_ev u γ|}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hcont_b)
    obtain ⟨δ', hδ'_pos, hball⟩ := Metric.isOpen_iff.mp hopen r ⟨⟨hr_pos, hr_lt⟩, not_le.mp hgt⟩
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (r : ℝ) hδ'_pos)
    have hdist : dist (q : ℝ).toNNReal r < δ' := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (r.coe_nonneg.trans hq_lo.le),
        abs_of_pos (sub_pos.mpr hq_lo)]
      linarith
    obtain ⟨hq_mem, hq_gt⟩ := hball (Metric.mem_ball.mpr hdist)
    exact not_lt_of_ge (hq q hq_mem.2.le) hq_gt
  rw [hpre_eq]
  exact (indepFun_brownianBridge_eval isPreBrownianReal_eval_canonicalWienerMeasure
    ht).measure_inter_preimage_eq_mul E_rat S hE_meas hS

/-- **Ballistic Brownian-bridge tube lower bound**: for every `1 ≤ d`, `0 < v`, `0 < δ`, and
`0 < ε`, there exists `T₀ > 0` such that for all `t : ℝ≥0` with `T₀ ≤ t`,
`exp (-(v ^ 2 / 2 + ε) * t) ≤
  (euclideanWienerPathLaw d 0).real {ω | ∀ r ≤ t, ‖ω r - (v * r) • e₀‖ ≤ δ * t}`. -/
theorem exists_ballistic_tube_lower_bound_euclideanWienerPathLaw {d : ℕ} (hd : 1 ≤ d)
    {v : ℝ} (hv : 0 < v) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ≥0, T₀ ≤ (t : ℝ) →
      Real.exp (-(v ^ 2 / 2 + ε) * (t : ℝ)) ≤
        (euclideanWienerPathLaw d 0).real
          {ω | ∀ r ≤ t,
            ‖ω r - (v * (r : ℝ)) • EuclideanSpace.single ⟨0, hd⟩ 1‖ ≤ δ * (t : ℝ)} := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let η : ℝ := δ / (2 * Real.sqrt (d : ℝ))
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  let K : ℝ := (2 : ℝ) ^ d * (2 * Real.pi) * Real.exp (v + 1 / 2)
  have hK_pos : 0 < K := by positivity
  let T₀ : ℝ := max 1 (max (1 / η) (max ((8 / η ^ 2) * Real.log 8) (4 * K / ε ^ 2)))
  refine ⟨T₀, zero_lt_one.trans_le (le_max_left _ _), fun t ht_ge ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := (le_max_left _ _).trans ht_ge
  have htR : (0 : ℝ) < (t : ℝ) := zero_lt_one.trans_le ht1
  have ht : 0 < t := NNReal.coe_pos.mp htR
  have h1_le_ηt : 1 ≤ η * (t : ℝ) :=
    (div_le_iff₀' hη_pos).mp ((le_max_left _ _).trans ((le_max_right _ _).trans ht_ge))
  have ht_log : (8 / η ^ 2) * Real.log 8 ≤ (t : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht_ge))
  have ht_K : 4 * K / ε ^ 2 ≤ (t : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht_ge))
  rw [euclideanWienerPathLaw_zero]
  let P := canonicalEuclideanWienerMeasure d
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let W_ev : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun r γ ↦ γ r
  let S₀ : Set C(ℝ≥0, ℝ) :=
    {γ | bridgeRunningMaxAbs t W_ev γ ≤ η * (t : ℝ)} ∩
      {γ | γ t ∈ Ioc (v * (t : ℝ)) (v * (t : ℝ) + 1)}
  let S_tr : Set C(ℝ≥0, ℝ) :=
    {γ | γ 0 = 0} ∩ {γ | incrementRunningMaxAbs W_ev 0 t γ ≤ 2 * η * (t : ℝ)}
  let S_coord (i : Fin d) : Set C(ℝ≥0, ℝ) := if i = i₀ then S₀ else S_tr
  have hSc_meas (i : Fin d) : MeasurableSet (S_coord i) := by
    dsimp only [S_coord]; split_ifs
    · exact (measurableSet_le
        (measurable_bridgeRunningMaxAbs (fun r ↦ ContinuousMap.measurable_eval r)
          (fun γ ↦ γ.continuous) t) measurable_const).inter
        ((ContinuousMap.measurable_eval t) measurableSet_Ioc)
    · exact (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
        (measurableSet_le (measurable_incrementRunningMaxAbs
          (fun r ↦ ContinuousMap.measurable_eval r) (fun γ ↦ γ.continuous) 0 t) measurable_const)
  let A (i : Fin d) : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
    (fun ω ↦ coordsOfEuclideanPath ω i) ⁻¹' S_coord i
  have htube_sub : (⋂ i : Fin d, A i) ⊆
      {ω | ∀ r ≤ t, ‖ω r - (v * (r : ℝ)) • e₀‖ ≤ δ * (t : ℝ)} := by
    intro ω hω r hr
    have hω_i : ∀ i : Fin d, coordsOfEuclideanPath ω i ∈ S_coord i := mem_iInter.mp hω
    have hcoord_le (i : Fin d) : |(ω r - (v * (r : ℝ)) • e₀) i| ≤ 2 * η * (t : ℝ) := by
      by_cases hi : i = i₀
      · subst hi
        obtain ⟨hbr, hlo, hhi⟩ : coordsOfEuclideanPath ω i₀ ∈ S₀ := by
          simpa [S_coord] using hω_i i₀
        have hsec := eq_brownianBridge_add_secant_of_le ht hr W_ev (coordsOfEuclideanPath ω i₀)
        have hbr_r : |brownianBridge t W_ev r (coordsOfEuclideanPath ω i₀)| ≤ η * (t : ℝ) :=
          (bridgeRunningMaxAbs_le_iff (coordsOfEuclideanPath ω i₀).continuous t _).mp hbr r
            ⟨zero_le (a := r), hr⟩
        have hend_abs : |ω t i₀ - v * (t : ℝ)| ≤ η * (t : ℝ) := by
          change v * (t : ℝ) < ω t i₀ at hlo; change ω t i₀ ≤ v * (t : ℝ) + 1 at hhi
          rw [abs_of_pos (sub_pos.mpr hlo)]; linarith
        have hdiff_eq : (ω r - (v * (r : ℝ)) • e₀) i₀ =
            brownianBridge t W_ev r (coordsOfEuclideanPath ω i₀) +
              ((r : ℝ) / (t : ℝ)) * (ω t i₀ - v * (t : ℝ)) := by
          have he₀ : ((v * (r : ℝ)) • e₀) i₀ = v * (r : ℝ) := by simp [e₀]
          change ω r i₀ - ((v * (r : ℝ)) • e₀) i₀ = _
          rw [he₀]; change W_ev r (coordsOfEuclideanPath ω i₀) - v * (r : ℝ) = _; rw [hsec]
          change brownianBridge t W_ev r (coordsOfEuclideanPath ω i₀) +
              (r : ℝ) / (t : ℝ) * ω t i₀ - v * (r : ℝ) = _
          have hrt_eq : (r : ℝ) / (t : ℝ) * (v * (t : ℝ)) = v * (r : ℝ) := by field_simp [htR.ne']
          linarith
        rw [hdiff_eq]
        calc |brownianBridge t W_ev r (coordsOfEuclideanPath ω i₀) +
              ((r : ℝ) / (t : ℝ)) * (ω t i₀ - v * (t : ℝ))|
            ≤ |brownianBridge t W_ev r (coordsOfEuclideanPath ω i₀)| +
                ((r : ℝ) / (t : ℝ)) * |ω t i₀ - v * (t : ℝ)| := by
                refine (abs_add_le _ _).trans_eq ?_
                rw [abs_mul, abs_of_nonneg (div_nonneg r.coe_nonneg htR.le)]
          _ ≤ η * (t : ℝ) + 1 * (η * (t : ℝ)) := add_le_add hbr_r
                (mul_le_mul ((div_le_one htR).mpr (NNReal.coe_le_coe.mpr hr)) hend_abs
                  (abs_nonneg _) zero_le_one)
          _ = 2 * η * (t : ℝ) := by ring
      · obtain ⟨h0i, hinc⟩ : coordsOfEuclideanPath ω i ∈ S_tr := by
          simpa [S_coord, hi] using hω_i i
        have he₀_i : ((v * (r : ℝ)) • e₀) i = 0 := by simp [e₀, EuclideanSpace.single, hi]
        change |ω r i - ((v * (r : ℝ)) • e₀) i| ≤ _; rw [he₀_i, sub_zero]
        have hr_le := (incrementRunningMaxAbs_le_iff (coordsOfEuclideanPath ω i).continuous
          (zero_le (a := t)) _).mp hinc r ⟨zero_le (a := r), hr⟩
        simpa [W_ev, coordsOfEuclideanPath, show ω 0 i = 0 from h0i] using hr_le
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(ω r - (v * (r : ℝ)) • e₀) i‖ ^ 2
        ≤ ∑ _i : Fin d, (2 * η * (t : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_le i) 2
      _ = (δ * (t : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [η]; rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
          field_simp [hd_pos.ne']
  have hP_prod : P.real (⋂ i : Fin d, A i) =
      ∏ i : Fin d, canonicalWienerMeasure.real (S_coord i) := by
    have hmp := measurePreserving_coordsOfEuclideanPath d
    have hm_eq := (iIndepFun_coordsOfEuclideanPath d).meas_iInter fun i ↦
      ⟨S_coord i, hSc_meas i, rfl⟩
    rw [measureReal_def, hm_eq, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg ENNReal.toReal ?_
    exact ((measurePreserving_eval (fun _ : Fin d ↦ canonicalWienerMeasure) i).comp
      hmp).measure_preimage (hSc_meas i).nullMeasurableSet
  have hexp_half : 4 * Real.exp (-(η ^ 2 / 8) * (t : ℝ)) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht_log (show 0 ≤ η ^ 2 / 8 by positivity)
    have h2 : (η ^ 2 / 8) * ((8 / η ^ 2) * Real.log 8) = Real.log 8 := by field_simp [hη_pos.ne']
    have hle : -(η ^ 2 / 8) * (t : ℝ) ≤ -Real.log 8 := by linarith
    calc 4 * Real.exp (-(η ^ 2 / 8) * (t : ℝ))
        ≤ 4 * Real.exp (-Real.log 8) := by gcongr
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hbr_ge : (1 / 2 : ℝ) ≤
      canonicalWienerMeasure.real {γ : C(ℝ≥0, ℝ) | bridgeRunningMaxAbs t W_ev γ ≤ η * (t : ℝ)} := by
    have hW_b : IsBrownianReal W_ev canonicalWienerMeasure :=
      ⟨isPreBrownianReal_eval_canonicalWienerMeasure, Eventually.of_forall fun γ ↦ γ.continuous⟩
    have htail := hW_b.measureReal_lt_bridgeRunningMaxAbs_le
      (fun r ↦ ContinuousMap.measurable_eval r) ht (r := η * (t : ℝ)) (by positivity)
    rw [show -(η * (t : ℝ)) ^ 2 / (8 * (t : ℝ)) = -(η ^ 2 / 8) * (t : ℝ) by field_simp [htR.ne'],
      show {γ : C(ℝ≥0, ℝ) | η * (t : ℝ) < bridgeRunningMaxAbs t W_ev γ} =
        {γ | bridgeRunningMaxAbs t W_ev γ ≤ η * (t : ℝ)}ᶜ by ext γ; simp [not_le],
      probReal_compl_eq_one_sub (measurableSet_le
        (measurable_bridgeRunningMaxAbs (fun r ↦ ContinuousMap.measurable_eval r)
          (fun γ ↦ γ.continuous) t) measurable_const)] at htail
    linarith
  have htr_ge : (1 / 2 : ℝ) ≤ canonicalWienerMeasure.real S_tr := by
    have hae_tr : S_tr =ᵐ[canonicalWienerMeasure]
        {γ : C(ℝ≥0, ℝ) | incrementRunningMaxAbs W_ev 0 t γ ≤ 2 * η * (t : ℝ)} := by
      filter_upwards [isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero] with γ h0
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h0, h⟩⟩
    rw [measureReal_congr hae_tr]
    have htail :=
      isPreBrownianReal_eval_canonicalWienerMeasure.measureReal_lt_incrementRunningMaxAbs_le
        (fun r ↦ (ContinuousMap.measurable_eval r).stronglyMeasurable)
        (fun γ ↦ γ.continuous) ht (r := 2 * η * (t : ℝ)) (by positivity)
    rw [show -(2 * η * (t : ℝ)) ^ 2 / (2 * ((t : ℝ) - ((0 : ℝ≥0) : ℝ))) = -2 * η ^ 2 * (t : ℝ) by
        simp only [NNReal.coe_zero, sub_zero]; field_simp [htR.ne'],
      show {γ : C(ℝ≥0, ℝ) | 2 * η * (t : ℝ) < incrementRunningMaxAbs W_ev 0 t γ} =
        {γ | incrementRunningMaxAbs W_ev 0 t γ ≤ 2 * η * (t : ℝ)}ᶜ by ext γ; simp [not_le],
      probReal_compl_eq_one_sub (measurableSet_le
        (measurable_incrementRunningMaxAbs (fun r ↦ ContinuousMap.measurable_eval r)
          (fun γ ↦ γ.continuous) 0 t) measurable_const)] at htail
    have hexp_tr : 4 * Real.exp (-2 * η ^ 2 * (t : ℝ)) ≤ 4 * Real.exp (-(η ^ 2 / 8) * (t : ℝ)) := by
      gcongr; nlinarith [sq_nonneg η]
    linarith
  have hend_ge : (2 * Real.pi * (t : ℝ))⁻¹ *
      Real.exp (-(v ^ 2 / 2) * (t : ℝ) - (v + 1 / 2)) ≤
      canonicalWienerMeasure.real {γ : C(ℝ≥0, ℝ) | γ t ∈ Ioc (v * (t : ℝ)) (v * (t : ℝ) + 1)} := by
    have hlaw_t := isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval t
    change _ ≤ canonicalWienerMeasure.real ((fun γ : C(ℝ≥0, ℝ) ↦ γ t) ⁻¹' Ioc _ _)
    rw [measureReal_def, ← Measure.map_apply (ContinuousMap.measurable_eval t) measurableSet_Ioc,
      hlaw_t.map_eq, gaussianReal_of_var_ne_zero 0 ht.ne', withDensity_apply _ measurableSet_Ioc,
      ← integral_toReal (measurable_gaussianPDF 0 t).aemeasurable
        (Eventually.of_forall fun y ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top)]
    simp_rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 t _)]
    let c_low : ℝ := (2 * Real.pi * (t : ℝ))⁻¹ * Real.exp (-(v ^ 2 / 2) * (t : ℝ) - (v + 1 / 2))
    have hpdf_ge : ∀ y ∈ Ioc (v * (t : ℝ)) (v * (t : ℝ) + 1), c_low ≤ gaussianPDFReal 0 t y := by
      rintro y ⟨hlo, hhi⟩
      rw [gaussianPDFReal_def]; dsimp only; rw [sub_zero]
      have h2pi_t : 1 ≤ 2 * Real.pi * (t : ℝ) := by
        nlinarith [mul_le_mul Real.two_le_pi ht1 zero_le_one Real.pi_nonneg]
      have hsqrt_le : Real.sqrt (2 * Real.pi * (t : ℝ)) ≤ 2 * Real.pi * (t : ℝ) :=
        (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
      have hy_sq : y ^ 2 ≤ (v * (t : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ ((mul_pos hv htR).trans hlo).le hhi 2
      have hexp_ge : Real.exp (-(v ^ 2 / 2) * (t : ℝ) - (v + 1 / 2)) ≤
          Real.exp (-y ^ 2 / (2 * (t : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have h1t : 1 / (2 * (t : ℝ)) ≤ 1 / 2 :=
          (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
        have hdiv : -(v * (t : ℝ) + 1) ^ 2 / (2 * (t : ℝ)) ≤ -y ^ 2 / (2 * (t : ℝ)) :=
          (div_le_div_iff_of_pos_right (by positivity)).mpr (by linarith)
        have hexpand : -(v * (t : ℝ) + 1) ^ 2 / (2 * (t : ℝ)) =
            -(v ^ 2 / 2) * (t : ℝ) - v - 1 / (2 * (t : ℝ)) := by field_simp [htR.ne']; ring
        linarith
      exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le) hexp_ge
        (Real.exp_pos _).le (by positivity)
    have hpdf_int : IntegrableOn (gaussianPDFReal 0 t) (Ioc (v * (t : ℝ)) (v * (t : ℝ) + 1)) :=
      (show Continuous (gaussianPDFReal 0 t) by rw [gaussianPDFReal_def]; fun_prop).integrableOn_Ioc
    have hmono := setIntegral_mono_on (integrableOn_const (by simp)) hpdf_int
      measurableSet_Ioc hpdf_ge
    rwa [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
      one_smul] at hmono
  have hS₀_ge : (1 / 2 : ℝ) *
      ((2 * Real.pi * (t : ℝ))⁻¹ * Real.exp (-(v ^ 2 / 2) * (t : ℝ) - (v + 1 / 2))) ≤
      canonicalWienerMeasure.real S₀ := by
    have hprod_S₀ := canonicalWienerMeasure_bridgeRunningMaxAbs_inter_eval_eq ht (η * (t : ℝ))
      (S := Ioc (v * (t : ℝ)) (v * (t : ℝ) + 1)) measurableSet_Ioc
    have hreal_S₀ : canonicalWienerMeasure.real S₀ =
        canonicalWienerMeasure.real {γ | bridgeRunningMaxAbs t W_ev γ ≤ η * (t : ℝ)} *
          canonicalWienerMeasure.real {γ | γ t ∈ Ioc (v * (t : ℝ)) (v * (t : ℝ) + 1)} := by
      simp only [Measure.real, S₀, W_ev] at hprod_S₀ ⊢; rw [hprod_S₀, ENNReal.toReal_mul]
    exact hreal_S₀ ▸ mul_le_mul hbr_ge hend_ge (by positivity) (by positivity)
  have hKt_le_exp : K * (t : ℝ) ≤ Real.exp (ε * (t : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hε)).mp ht_K) htR.le
    exact (show K * (t : ℝ) ≤ (ε * (t : ℝ) / 2) ^ 2 by nlinarith).trans
      ((pow_le_pow_left₀ (by positivity) (by linarith) 2).trans
        ((pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (ε * (t : ℝ) / 2)) 2).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)))
  have hprod_ge : Real.exp (-(v ^ 2 / 2 + ε) * (t : ℝ)) ≤
      ∏ i : Fin d, canonicalWienerMeasure.real (S_coord i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have herase_ge : (1 / 2 : ℝ) ^ (d - 1) ≤
        ∏ i ∈ Finset.univ.erase i₀, canonicalWienerMeasure.real (S_coord i) := by
      rw [show (1 / 2 : ℝ) ^ (d - 1) = ∏ _i ∈ Finset.univ.erase i₀, (1 / 2 : ℝ) by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]]
      gcongr with i hi
      simpa only [S_coord, ite_eq_right (Finset.ne_of_mem_erase hi)] using htr_ge
    rw [show S_coord i₀ = S₀ from ite_eq_left rfl]
    have hpow_combine : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d - 1) = ((2 : ℝ) ^ d)⁻¹ := by
      rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d - 1) = (1 / 2 : ℝ) ^ (1 + (d - 1)) by
        rw [pow_add, pow_one], show 1 + (d - 1) = d by omega, one_div, inv_pow]
    have hK_inv : ((1 / 2 : ℝ) *
        ((2 * Real.pi * (t : ℝ))⁻¹ * Real.exp (-(v ^ 2 / 2) * (t : ℝ) - (v + 1 / 2)))) *
        (1 / 2 : ℝ) ^ (d - 1) = (K * (t : ℝ))⁻¹ * Real.exp (-(v ^ 2 / 2) * (t : ℝ)) := by
      rw [show ((1 / 2 : ℝ) *
          ((2 * Real.pi * (t : ℝ))⁻¹ * Real.exp (-(v ^ 2 / 2) * (t : ℝ) - (v + 1 / 2)))) *
          (1 / 2 : ℝ) ^ (d - 1) =
          (((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d - 1)) * (2 * Real.pi * (t : ℝ))⁻¹ *
            Real.exp (-(v + 1 / 2))) * Real.exp (-(v ^ 2 / 2) * (t : ℝ)) by
        rw [sub_eq_add_neg, Real.exp_add]; ring, hpow_combine]
      congr 1; dsimp only [K]; rw [Real.exp_neg]
      field_simp [htR.ne', (Real.exp_pos (v + 1 / 2)).ne', Real.pi_pos.ne']
    have hexp_inv : Real.exp (-(v ^ 2 / 2 + ε) * (t : ℝ)) ≤
        (K * (t : ℝ))⁻¹ * Real.exp (-(v ^ 2 / 2) * (t : ℝ)) := by
      rw [show -(v ^ 2 / 2 + ε) * (t : ℝ) = -ε * (t : ℝ) + -(v ^ 2 / 2) * (t : ℝ) by ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by rw [neg_mul, Real.exp_neg]; exact inv_anti₀ (mul_pos hK_pos htR) hKt_le_exp)
        (Real.exp_pos _).le
    exact hexp_inv.trans (hK_inv.symm.le.trans
      (mul_le_mul hS₀_ge herase_ge (by positivity) measureReal_nonneg))
  exact (hprod_ge.trans_eq hP_prod.symm).trans (measureReal_mono htube_sub)

end QuantitativeTails

end ProbabilityTheory

end
