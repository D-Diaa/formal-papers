module

public import PaperLib.Analysis.VariableLebesgue.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.JohnNirenberg
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Cube BMO Space, Completeness Modulo Constants, and the John–Nirenberg Inequality

This module develops the theory of functions of bounded mean oscillation (`BMO`) on
`EuclideanSpace ℝ (Fin d)` via axis-parallel cubes `MeasureTheory.VariableLebesgue.AxisCube`,
proves its equivalence with ball-based BMO (`TauCeti.MemBMO`), establishes the Banach-space
structure of `BMO` modulo almost-everywhere constant functions (`BMOQuotient`), and derives the
exponential-decay and reverse-Hölder `L^p` forms of the John–Nirenberg inequality on cubes.
All results are proved under standard Lean axioms.

## Main declarations

- `DomainHolder.cubeAverage`, `DomainHolder.meanOscillation`, `DomainHolder.bestOscillation`,
  `DomainHolder.bmoSeminorm`, `DomainHolder.MemBMOSpace`: cube averages, mean oscillation,
  best-constant oscillation, cube BMO seminorm, and BMO membership on `EuclideanSpace ℝ (Fin d)`.
- `DomainHolder.meanOscillation_le_two_mul_bestOscillation`,
  `DomainHolder.bmoSeminorm_le_two_mul_iSup_bestOscillation`: factor-`2` equivalence between mean
  oscillation and best-constant oscillation.
- `DomainHolder.memBMOSpace_iff_tauCeti_memBMO`, `DomainHolder.bmoSeminorm_eq_zero_iff`:
  equivalence of cube BMO and Euclidean-ball BMO, and characterization of vanishing BMO seminorm.
- `DomainHolder.bmoSeminorm_le_two_mul_essSup`, `DomainHolder.memBMO_log_norm`,
  `DomainHolder.log_norm_memBMOSpace_and_not_memLp_top`, `DomainHolder.bmoSeminorm_log_norm_pos`:
  the embedding `L^∞ ↪ BMO` and the strict inclusion witness `x ↦ log ‖x‖`.
- `DomainHolder.bmoSubmodule`, `DomainHolder.constAeSubmodule`, `DomainHolder.BMOQuotient`,
  `DomainHolder.BMOQuotient.instNormedAddCommGroupBMOQuotient`,
  `DomainHolder.BMOQuotient.instNormedSpaceBMOQuotient`,
  `DomainHolder.BMOQuotient.instCompleteSpaceBMOQuotient`,
  `DomainHolder.bmoQuotient_log_norm_ne_zero`: the Banach space `BMO(ℝ^d, E) / constants` and a
  non-vacuity witness.
- `DomainHolder.john_nirenberg_cube`, `DomainHolder.john_nirenberg_cube_of_le`,
  `DomainHolder.john_nirenberg_cube_exp_integral`: the John–Nirenberg exponential-decay inequality
  and exponential integrability on axis-parallel cubes.
- `DomainHolder.lpMeanOscillation`, `DomainHolder.meanOscillation_le_lpMeanOscillation`,
  `DomainHolder.exists_lpMeanOscillation_le_mul_bmoSeminorm`: reverse-Hölder `L^p` oscillation
  equivalence on cubes for `1 ≤ p < ∞`.
-/

public section

namespace DomainHolder

open Filter MeasureTheory Metric Set
open MeasureTheory.VariableLebesgue
open scoped ENNReal NNReal Topology

section CubeOscillation

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Private geometric and analytic helpers -/

private lemma two_mul_ofReal (x : ℝ) :
    (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private lemma setAverage_cube_nonneg (Q : AxisCube d) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ ⨍ x in Q.toSet, g x ∂volume := by
  rw [MeasureTheory.setAverage_eq, Measure.real_def, Q.measureReal_toSet, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr Q.volume_nonneg) (MeasureTheory.integral_nonneg hg)

private lemma isCompact_toSet (Q : AxisCube d) : IsCompact Q.toSet := by
  refine Metric.isCompact_of_isClosed_isBounded Q.isClosed_toSet ?_
  rw [Metric.isBounded_iff_subset_closedBall Q.center]
  exact ⟨Real.sqrt d * (Q.sideLength / 2), fun _ hx ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using Q.norm_sub_center_le hx⟩

private lemma toSet_eq_preimage_closedBall (Q : AxisCube d) :
    Q.toSet = WithLp.ofLp ⁻¹' Metric.closedBall (WithLp.ofLp Q.center) (Q.sideLength / 2) := by
  ext x
  simp only [AxisCube.mem_toSet, mem_preimage, Metric.mem_closedBall,
    dist_pi_le_iff Q.half_sideLength_pos.le, Real.dist_eq]

private lemma preimage_closedBall_eq_toSet (y : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    WithLp.ofLp ⁻¹' Metric.closedBall y ρ =
      (⟨WithLp.toLp 2 y, 2 * ρ, by positivity⟩ : AxisCube d).toSet := by
  ext x
  simp only [mem_preimage, Metric.mem_closedBall, AxisCube.mem_toSet,
    dist_pi_le_iff hρ.le, Real.dist_eq]
  have h2 : 2 * ρ / 2 = ρ := by ring
  simp [h2]

private lemma toSet_subset_ball [NeZero d] (Q : AxisCube d) :
    Q.toSet ⊆ Metric.ball Q.center (Real.sqrt d * Q.sideLength) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  calc ‖x - Q.center‖ ≤ Real.sqrt d * (Q.sideLength / 2) := Q.norm_sub_center_le hx
    _ < Real.sqrt d * Q.sideLength := by nlinarith [Q.sideLength_pos]

private lemma ball_subset_dilate_toSet [NeZero d] (Q : AxisCube d) :
    Metric.ball Q.center (Real.sqrt d * Q.sideLength) ⊆
      (Q.dilate (2 * Real.sqrt d) (by
        have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
        positivity)).toSet := by
  intro x hx i
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hi : |x i - Q.center i| ≤ ‖x - Q.center‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - Q.center) i
  have hside : (2 * Real.sqrt d * Q.sideLength) / 2 = Real.sqrt d * Q.sideLength := by ring
  simpa [AxisCube.dilate_center, AxisCube.dilate_sideLength, hside] using hi.trans hx.le

private lemma ball_subset_cube_toSet (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    Metric.ball c r ⊆ (⟨c, 2 * r, by positivity⟩ : AxisCube d).toSet := by
  intro x hx i
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hi : |x i - c i| ≤ ‖x - c‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) i
  have hside : 2 * r / 2 = r := by ring
  simpa [hside] using hi.trans hx.le

/-! ### Cube averages -/

/-- The Lebesgue integral average of `f` over an axis-parallel cube `Q`. -/
noncomputable def cubeAverage (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) : E :=
  ⨍ x in Q.toSet, f x ∂volume

/-- Definitional unfolding of `cubeAverage`. -/
theorem cubeAverage_def (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    cubeAverage Q f = ⨍ x in Q.toSet, f x ∂volume := by rfl

/-- Expression of `cubeAverage` as inverse cube volume times the set Bochner integral. -/
theorem cubeAverage_eq_smul_integral (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    cubeAverage Q f = Q.volume⁻¹ • ∫ x in Q.toSet, f x := by
  rw [cubeAverage_def, MeasureTheory.setAverage_eq, Measure.real_def, Q.measureReal_toSet]

/-- The cube average of the zero function is zero. -/
@[simp, grind =]
theorem cubeAverage_zero (Q : AxisCube d) :
    cubeAverage Q (0 : EuclideanSpace ℝ (Fin d) → E) = 0 := by simp [cubeAverage_def]

/-- The cube average of a constant function equals that constant. -/
@[simp]
theorem cubeAverage_const [CompleteSpace E] (Q : AxisCube d) (c : E) :
    cubeAverage Q (fun _ ↦ c) = c := by
  rw [cubeAverage_def,
    MeasureTheory.setAverage_const Q.measure_toSet_pos.ne' Q.measure_toSet_ne_top]

/-- Additivity of `cubeAverage` for functions integrable on `Q.toSet`. -/
theorem cubeAverage_add {Q : AxisCube d} {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : IntegrableOn f Q.toSet volume) (hg : IntegrableOn g Q.toSet volume) :
    cubeAverage Q (f + g) = cubeAverage Q f + cubeAverage Q g := by
  simp only [cubeAverage_eq_smul_integral, Pi.add_apply]
  rw [MeasureTheory.integral_add hf hg, smul_add]

/-- Scalar homogeneity of `cubeAverage`. -/
@[simp]
theorem cubeAverage_smul (Q : AxisCube d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) :
    cubeAverage Q (c • f) = c • cubeAverage Q f := by
  rw [cubeAverage_eq_smul_integral, cubeAverage_eq_smul_integral]
  simp only [Pi.smul_apply, MeasureTheory.integral_smul]; exact smul_comm _ _ _

/-- Negation commutes with `cubeAverage`. -/
@[simp]
theorem cubeAverage_neg (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    cubeAverage Q (-f) = -cubeAverage Q f := by
  simp only [cubeAverage_eq_smul_integral, Pi.neg_apply, MeasureTheory.integral_neg, smul_neg]

/-- Almost-everywhere equal functions on `Q.toSet` have the same cube average. -/
theorem cubeAverage_congr_ae {Q : AxisCube d} {f g : EuclideanSpace ℝ (Fin d) → E}
    (h : f =ᵐ[volume.restrict Q.toSet] g) : cubeAverage Q f = cubeAverage Q g := by
  simp only [cubeAverage_eq_smul_integral]; rw [MeasureTheory.integral_congr_ae h]

/-! ### Mean oscillation and best-constant oscillation -/

/-- The mean oscillation of `f` over an axis-parallel cube `Q`. -/
noncomputable def meanOscillation (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  ⨍ x in Q.toSet, ‖f x - cubeAverage Q f‖ ∂volume

/-- Definitional unfolding of `meanOscillation`. -/
theorem meanOscillation_def (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    meanOscillation Q f = ⨍ x in Q.toSet, ‖f x - cubeAverage Q f‖ ∂volume := by rfl

/-- Expression of `meanOscillation` via inverse cube volume and the set Bochner integral. -/
theorem meanOscillation_eq_inv_mul_integral (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    meanOscillation Q f = Q.volume⁻¹ * ∫ x in Q.toSet, ‖f x - cubeAverage Q f‖ := by
  rw [meanOscillation_def, MeasureTheory.setAverage_eq, Measure.real_def, Q.measureReal_toSet,
    smul_eq_mul]

/-- The mean oscillation is nonnegative. -/
theorem meanOscillation_nonneg (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    0 ≤ meanOscillation Q f := setAverage_cube_nonneg Q fun _ ↦ norm_nonneg _

/-- The mean oscillation of the zero function vanishes. -/
@[simp, grind =]
theorem meanOscillation_zero (Q : AxisCube d) :
    meanOscillation Q (0 : EuclideanSpace ℝ (Fin d) → E) = 0 := by simp [meanOscillation_def]

/-- The mean oscillation of a constant function vanishes. -/
@[simp]
theorem meanOscillation_const [CompleteSpace E] (Q : AxisCube d) (c : E) :
    meanOscillation Q (fun _ ↦ c) = 0 := by simp [meanOscillation_def]

/-- Negation preserves `meanOscillation`. -/
@[simp]
theorem meanOscillation_neg (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    meanOscillation Q (-f) = meanOscillation Q f := by
  simp only [meanOscillation_def, Pi.neg_apply, cubeAverage_neg, sub_neg_eq_add]
  congr 1; ext x; rw [← norm_neg, neg_add, neg_neg, sub_eq_add_neg, add_comm]

/-- Positive homogeneity of `meanOscillation` under real scalar multiplication. -/
@[simp]
theorem meanOscillation_smul (Q : AxisCube d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) :
    meanOscillation Q (c • f) = |c| * meanOscillation Q f := by
  simp only [meanOscillation_eq_inv_mul_integral, Pi.smul_apply, cubeAverage_smul, ← smul_sub,
    norm_smul, Real.norm_eq_abs, MeasureTheory.integral_const_mul]; ring

/-- Adding a constant leaves `meanOscillation` unchanged for integrable functions. -/
theorem meanOscillation_add_const [CompleteSpace E] {Q : AxisCube d}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IntegrableOn f Q.toSet volume) (c : E) :
    meanOscillation Q (fun x ↦ f x + c) = meanOscillation Q f := by
  have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) Q.toSet volume :=
    integrableOn_const Q.measure_toSet_ne_top
  have havg : cubeAverage Q (fun x ↦ f x + c) = cubeAverage Q f + c := by
    simpa [Pi.add_def] using cubeAverage_add hf hc
  simp only [meanOscillation_def, havg, add_sub_add_right_eq_sub]

/-- Subadditivity of `meanOscillation` on integrable functions. -/
theorem meanOscillation_add_le {Q : AxisCube d} {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : IntegrableOn f Q.toSet volume) (hg : IntegrableOn g Q.toSet volume) :
    meanOscillation Q (f + g) ≤ meanOscillation Q f + meanOscillation Q g := by
  have hf' : IntegrableOn (fun x ↦ ‖f x - cubeAverage Q f‖) Q.toSet volume :=
    (hf.sub (integrableOn_const Q.measure_toSet_ne_top)).norm
  have hg' : IntegrableOn (fun x ↦ ‖g x - cubeAverage Q g‖) Q.toSet volume :=
    (hg.sub (integrableOn_const Q.measure_toSet_ne_top)).norm
  rw [meanOscillation_eq_inv_mul_integral, meanOscillation_eq_inv_mul_integral,
    meanOscillation_eq_inv_mul_integral, ← mul_add, ← MeasureTheory.integral_add hf' hg']
  refine mul_le_mul_of_nonneg_left
    (MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hf'.add hg')
      (ae_of_all _ fun x ↦ ?_))
    (inv_nonneg.mpr Q.volume_nonneg)
  dsimp only
  rw [cubeAverage_add hf hg, Pi.add_apply,
    show f x + g x - (cubeAverage Q f + cubeAverage Q g) =
      (f x - cubeAverage Q f) + (g x - cubeAverage Q g) by abel]
  exact norm_add_le _ _

/-- Almost-everywhere equal functions on `Q.toSet` have the same mean oscillation. -/
theorem meanOscillation_congr_ae {Q : AxisCube d} {f g : EuclideanSpace ℝ (Fin d) → E}
    (h : f =ᵐ[volume.restrict Q.toSet] g) :
    meanOscillation Q f = meanOscillation Q g := by
  rw [meanOscillation_eq_inv_mul_integral, meanOscillation_eq_inv_mul_integral,
    cubeAverage_congr_ae h]
  congr 1
  exact MeasureTheory.integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

/-- Bridge between real-valued `meanOscillation` and the `ℝ≥0∞`-valued Lebesgue average
used in `TauCeti`. -/
theorem ofReal_meanOscillation_eq_setLAverage {Q : AxisCube d} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IntegrableOn f Q.toSet volume) :
    ENNReal.ofReal (meanOscillation Q f) =
      ⨍⁻ x in Q.toSet, ‖f x - cubeAverage Q f‖ₑ ∂volume :=
  (TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm
    (hf.sub (integrableOn_const Q.measure_toSet_ne_top))).symm

/-- The best-constant `L¹` oscillation of `f` over an axis-parallel cube `Q`. -/
noncomputable def bestOscillation (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  ⨅ c : E, ⨍ x in Q.toSet, ‖f x - c‖ ∂volume

omit [NormedSpace ℝ E] in
/-- Definitional unfolding of `bestOscillation`. -/
theorem bestOscillation_def (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    bestOscillation Q f = ⨅ c : E, ⨍ x in Q.toSet, ‖f x - c‖ ∂volume := by rfl

omit [NormedSpace ℝ E] in
/-- The best-constant oscillation is nonnegative. -/
theorem bestOscillation_nonneg (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    0 ≤ bestOscillation Q f := by
  rw [bestOscillation_def]
  exact Real.iInf_nonneg fun c ↦ setAverage_cube_nonneg Q fun _ ↦ norm_nonneg _

/-- Best-constant oscillation is bounded above by mean oscillation. -/
theorem bestOscillation_le_meanOscillation (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    bestOscillation Q f ≤ meanOscillation Q f := by
  rw [bestOscillation_def, meanOscillation_def]
  exact ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact setAverage_cube_nonneg Q fun _ ↦ norm_nonneg _⟩
    (cubeAverage Q f)

/-- Mean oscillation is bounded by twice the best-constant oscillation on integrable functions. -/
theorem meanOscillation_le_two_mul_bestOscillation [CompleteSpace E] {Q : AxisCube d}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IntegrableOn f Q.toSet volume) :
    meanOscillation Q f ≤ 2 * bestOscillation Q f := by
  have hle : ∀ c : E, meanOscillation Q f ≤ 2 * ⨍ x in Q.toSet, ‖f x - c‖ ∂volume := fun c ↦ by
    have h1 := TauCeti.setLAverage_enorm_sub_setAverage_le hf c
    have h2 : IntegrableOn (fun x ↦ f x - c) Q.toSet volume :=
      hf.sub (integrableOn_const Q.measure_toSet_ne_top)
    rw [← cubeAverage_def, ← ofReal_meanOscillation_eq_setLAverage hf,
      TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm h2, two_mul_ofReal] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (setAverage_cube_nonneg Q fun _ ↦ norm_nonneg _))).mp h1
  have hdiv : meanOscillation Q f / 2 ≤ bestOscillation Q f := by
    rw [bestOscillation_def]; exact le_ciInf fun c ↦ by linarith [hle c]
  linarith

/-! ### Cube BMO seminorm and space membership -/

/-- The cube BMO seminorm `sup_Q ⨍_Q ‖f - f_Q‖` over all axis-parallel cubes in `ℝ^d`. -/
noncomputable def bmoSeminorm (f : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  ⨆ Q : AxisCube d, meanOscillation Q f

/-- Definitional unfolding of `bmoSeminorm`. -/
theorem bmoSeminorm_def (f : EuclideanSpace ℝ (Fin d) → E) :
    bmoSeminorm f = ⨆ Q : AxisCube d, meanOscillation Q f := by rfl

/-- Membership in the cube BMO space `BMO(ℝ^d, E)`: locally integrable with uniformly bounded
cube mean oscillations. -/
def MemBMOSpace (f : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  LocallyIntegrable f volume ∧ BddAbove (Set.range fun Q : AxisCube d ↦ meanOscillation Q f)

/-- Definitional unfolding of `MemBMOSpace`. -/
theorem memBMOSpace_def (f : EuclideanSpace ℝ (Fin d) → E) :
    MemBMOSpace f =
      (LocallyIntegrable f volume ∧
        BddAbove (Set.range fun Q : AxisCube d ↦ meanOscillation Q f)) := by rfl

/-- Characterization of `MemBMOSpace`. -/
@[simp, grind =]
theorem memBMOSpace_iff {f : EuclideanSpace ℝ (Fin d) → E} :
    MemBMOSpace f ↔
      LocallyIntegrable f volume ∧
        BddAbove (Set.range fun Q : AxisCube d ↦ meanOscillation Q f) := Iff.rfl

/-- A `MemBMOSpace` function is locally integrable. -/
theorem MemBMOSpace.locallyIntegrable {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) :
    LocallyIntegrable f volume := hf.1

/-- The cube mean oscillations of a `MemBMOSpace` function are bounded above. -/
theorem MemBMOSpace.bddAbove {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) :
    BddAbove (Set.range fun Q : AxisCube d ↦ meanOscillation Q f) := hf.2

/-- Every `MemBMOSpace` function is integrable on every axis-parallel cube. -/
theorem MemBMOSpace.integrableOn_cube {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f)
    (Q : AxisCube d) : IntegrableOn f Q.toSet volume :=
  hf.locallyIntegrable.integrableOn_isCompact (isCompact_toSet Q)

/-- The cube BMO seminorm is nonnegative. -/
theorem bmoSeminorm_nonneg (f : EuclideanSpace ℝ (Fin d) → E) : 0 ≤ bmoSeminorm f :=
  Real.iSup_nonneg fun Q ↦ meanOscillation_nonneg Q f

/-- The cube BMO seminorm of the zero function is zero. -/
@[simp, grind =]
theorem bmoSeminorm_zero : bmoSeminorm (0 : EuclideanSpace ℝ (Fin d) → E) = 0 := by
  simp [bmoSeminorm_def]

/-- The cube BMO seminorm of a constant function is zero. -/
@[simp]
theorem bmoSeminorm_const [CompleteSpace E] (c : E) :
    bmoSeminorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by simp [bmoSeminorm_def]

/-- Negation preserves `bmoSeminorm`. -/
@[simp]
theorem bmoSeminorm_neg (f : EuclideanSpace ℝ (Fin d) → E) : bmoSeminorm (-f) = bmoSeminorm f := by
  simp [bmoSeminorm_def]

/-- Positive homogeneity of `bmoSeminorm`. -/
@[simp]
theorem bmoSeminorm_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) :
    bmoSeminorm (c • f) = |c| * bmoSeminorm f := by
  simp only [bmoSeminorm_def, meanOscillation_smul]; rw [Real.mul_iSup_of_nonneg (abs_nonneg c)]

/-- Adding a constant leaves `bmoSeminorm` unchanged for locally integrable functions. -/
theorem bmoSeminorm_add_const [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : LocallyIntegrable f volume) (c : E) :
    bmoSeminorm (fun x ↦ f x + c) = bmoSeminorm f := by
  simp only [bmoSeminorm_def]; congr 1; ext Q
  exact meanOscillation_add_const (hf.integrableOn_isCompact (isCompact_toSet Q)) c

/-- Almost-everywhere equal functions have the same cube BMO seminorm. -/
theorem bmoSeminorm_congr_ae {f g : EuclideanSpace ℝ (Fin d) → E} (h : f =ᵐ[volume] g) :
    bmoSeminorm f = bmoSeminorm g := by
  simp only [bmoSeminorm_def]; congr 1; ext Q; exact meanOscillation_congr_ae h.restrict

/-- Each cube's mean oscillation is bounded by `bmoSeminorm f` when `MemBMOSpace f`. -/
theorem meanOscillation_le_bmoSeminorm {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f)
    (Q : AxisCube d) : meanOscillation Q f ≤ bmoSeminorm f := le_ciSup hf.bddAbove Q

/-- Upper bound criterion for `bmoSeminorm`. -/
theorem bmoSeminorm_le {f : EuclideanSpace ℝ (Fin d) → E} {M : ℝ}
    (h : ∀ Q : AxisCube d, meanOscillation Q f ≤ M) : bmoSeminorm f ≤ M :=
  have : Nonempty (AxisCube d) := ⟨AxisCube.unit d⟩; ciSup_le h

/-- Characterization of `bmoSeminorm f ≤ M` for `MemBMOSpace` functions. -/
theorem bmoSeminorm_le_iff {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) {M : ℝ} :
    bmoSeminorm f ≤ M ↔ ∀ Q : AxisCube d, meanOscillation Q f ≤ M :=
  ⟨fun h Q ↦ (meanOscillation_le_bmoSeminorm hf Q).trans h, bmoSeminorm_le⟩

/-- Subadditivity of `bmoSeminorm` on `MemBMOSpace`. -/
theorem bmoSeminorm_add_le {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) (hg : MemBMOSpace g) :
    bmoSeminorm (f + g) ≤ bmoSeminorm f + bmoSeminorm g :=
  bmoSeminorm_le fun Q ↦
    (meanOscillation_add_le (hf.integrableOn_cube Q) (hg.integrableOn_cube Q)).trans
      (add_le_add (meanOscillation_le_bmoSeminorm hf Q) (meanOscillation_le_bmoSeminorm hg Q))

/-- The zero function belongs to `MemBMOSpace`. -/
theorem memBMOSpace_zero : MemBMOSpace (0 : EuclideanSpace ℝ (Fin d) → E) :=
  ⟨locallyIntegrable_zero, ⟨0, by rintro _ ⟨Q, rfl⟩; simp⟩⟩

/-- Constant functions belong to `MemBMOSpace`. -/
theorem memBMOSpace_const [CompleteSpace E] (c : E) :
    MemBMOSpace (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  ⟨locallyIntegrable_const c, ⟨0, by rintro _ ⟨Q, rfl⟩; simp⟩⟩

/-- `MemBMOSpace` is closed under addition. -/
theorem MemBMOSpace.add {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) (hg : MemBMOSpace g) : MemBMOSpace (f + g) :=
  ⟨hf.locallyIntegrable.add hg.locallyIntegrable, ⟨bmoSeminorm f + bmoSeminorm g, by
    rintro _ ⟨Q, rfl⟩
    exact (meanOscillation_add_le (hf.integrableOn_cube Q) (hg.integrableOn_cube Q)).trans
      (add_le_add (meanOscillation_le_bmoSeminorm hf Q) (meanOscillation_le_bmoSeminorm hg Q))⟩⟩

/-- `MemBMOSpace` is closed under negation. -/
theorem MemBMOSpace.neg {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) :
    MemBMOSpace (-f) :=
  ⟨hf.locallyIntegrable.neg, ⟨bmoSeminorm f, by
    rintro _ ⟨Q, rfl⟩; dsimp only; rw [meanOscillation_neg]
    exact meanOscillation_le_bmoSeminorm hf Q⟩⟩

/-- `MemBMOSpace` is closed under subtraction. -/
theorem MemBMOSpace.sub {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) (hg : MemBMOSpace g) : MemBMOSpace (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- `MemBMOSpace` is closed under real scalar multiplication. -/
theorem MemBMOSpace.smul {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) (c : ℝ) :
    MemBMOSpace (c • f) :=
  ⟨hf.locallyIntegrable.smul c, ⟨|c| * bmoSeminorm f, by
    rintro _ ⟨Q, rfl⟩; dsimp only; rw [meanOscillation_smul]
    exact mul_le_mul_of_nonneg_left (meanOscillation_le_bmoSeminorm hf Q) (abs_nonneg c)⟩⟩

/-- Subadditivity of `bmoSeminorm` for differences of `MemBMOSpace` functions. -/
theorem bmoSeminorm_sub_le {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) (hg : MemBMOSpace g) :
    bmoSeminorm (f - g) ≤ bmoSeminorm f + bmoSeminorm g := by
  simpa [sub_eq_add_neg] using bmoSeminorm_add_le hf hg.neg

/-- `MemBMOSpace` is invariant under a.e. equality. -/
theorem MemBMOSpace.congr_ae {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) (h : f =ᵐ[volume] g) : MemBMOSpace g :=
  ⟨hf.locallyIntegrable.congr h, ⟨bmoSeminorm f, by
    rintro _ ⟨Q, rfl⟩; dsimp only; rw [← meanOscillation_congr_ae h.restrict]
    exact meanOscillation_le_bmoSeminorm hf Q⟩⟩

/-- The supremum of best-constant oscillations is bounded above by `bmoSeminorm`. -/
theorem iSup_bestOscillation_le_bmoSeminorm {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) :
    (⨆ Q : AxisCube d, bestOscillation Q f) ≤ bmoSeminorm f := by
  have : Nonempty (AxisCube d) := ⟨AxisCube.unit d⟩
  exact ciSup_le fun Q ↦
    (bestOscillation_le_meanOscillation Q f).trans (meanOscillation_le_bmoSeminorm hf Q)

/-- Factor-`2` equivalence: `bmoSeminorm f` is bounded by twice the supremum of best-constant
oscillations over cubes. -/
theorem bmoSeminorm_le_two_mul_iSup_bestOscillation [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) :
    bmoSeminorm f ≤ 2 * ⨆ Q : AxisCube d, bestOscillation Q f := by
  have hbdd : BddAbove (Set.range fun Q : AxisCube d ↦ bestOscillation Q f) :=
    ⟨bmoSeminorm f, by
      rintro _ ⟨Q, rfl⟩
      exact (bestOscillation_le_meanOscillation Q f).trans (meanOscillation_le_bmoSeminorm hf Q)⟩
  refine bmoSeminorm_le fun Q ↦
    (meanOscillation_le_two_mul_bestOscillation (hf.integrableOn_cube Q)).trans
      (mul_le_mul_of_nonneg_left (le_ciSup hbdd Q) (by norm_num))

/-! ### Equivalence with Euclidean-ball BMO (`TauCeti.MemBMO`) -/

/-- Quantitative upper bound for Euclidean-ball BMO seminorm in terms of cube `bmoSeminorm` in
positive dimension `d ≥ 1`. -/
theorem tauCeti_bmoSeminorm_le_of_memBMOSpace [NeZero d] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) :
    TauCeti.bmoSeminorm f volume ≤
      ENNReal.ofReal (2 * Real.sqrt d ^ d * bmoSeminorm f) := by
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr]; simp
  · let Q : AxisCube d := ⟨c, 2 * r, by positivity⟩
    have hBQ : Metric.ball c r ⊆ Q.toSet := ball_subset_cube_toSet c hr
    have hvol : volume Q.toSet ≤ ENNReal.ofReal (Real.sqrt d ^ d) * volume (Metric.ball c r) := by
      have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
      have hpre : Q.toSet = WithLp.ofLp ⁻¹' Metric.closedBall (WithLp.ofLp c) r := by
        simpa [Q] using toSet_eq_preimage_closedBall Q
      rw [hpre]
      simpa [Fintype.card_fin] using
        EuclideanSpace.measure_preimage_ofLp_closedBall_le (volume : Measure _) c r
    have hdiv := ENNReal.div_le_of_le_mul hvol
    have h1 := TauCeti.setLAverage_enorm_sub_setAverage_le
      ((hf.integrableOn_cube Q).mono_set hBQ) (cubeAverage Q f)
    have h2 := TauCeti.setLAverage_le_div_mul_setLAverage_of_subset
      (μ := volume) (g := fun x ↦ ‖f x - cubeAverage Q f‖ₑ) hBQ Q.measure_toSet_ne_top
    calc ⨍⁻ y in Metric.ball c r, ‖f y - ⨍ z in Metric.ball c r, f z ∂volume‖ₑ ∂volume
        ≤ 2 * ⨍⁻ y in Metric.ball c r, ‖f y - cubeAverage Q f‖ₑ ∂volume := h1
      _ ≤ 2 * (volume Q.toSet / volume (Metric.ball c r) *
            ⨍⁻ y in Q.toSet, ‖f y - cubeAverage Q f‖ₑ ∂volume) := by gcongr
      _ ≤ 2 * (ENNReal.ofReal (Real.sqrt d ^ d) * ENNReal.ofReal (bmoSeminorm f)) := by
          rw [← ofReal_meanOscillation_eq_setLAverage (hf.integrableOn_cube Q)]
          gcongr; exact meanOscillation_le_bmoSeminorm hf Q
      _ = ENNReal.ofReal (2 * Real.sqrt d ^ d * bmoSeminorm f) := by
          rw [← ENNReal.ofReal_mul (by positivity), two_mul_ofReal, mul_assoc]

private theorem meanOscillation_le_of_tauCeti_memBMO [NeZero d] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : TauCeti.MemBMO f volume) (Q : AxisCube d) :
    meanOscillation Q f ≤
      2 * (2 * Real.sqrt d) ^ d * (TauCeti.bmoSeminorm f volume).toReal := by
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  let R := Real.sqrt d * Q.sideLength
  let Q' := Q.dilate (2 * Real.sqrt d) (by positivity)
  have hvol : volume (Metric.ball Q.center R) ≤
      ENNReal.ofReal ((2 * Real.sqrt d) ^ d) * volume Q.toSet := by
    calc volume (Metric.ball Q.center R) ≤ volume Q'.toSet :=
          measure_mono (ball_subset_dilate_toSet Q)
      _ = ENNReal.ofReal ((2 * Real.sqrt d) ^ d * Q.volume) := by
          rw [Q'.measure_toSet, AxisCube.dilate_volume]
      _ = ENNReal.ofReal ((2 * Real.sqrt d) ^ d) * volume Q.toSet := by
          rw [ENNReal.ofReal_mul (by positivity), Q.measure_toSet]
  have hdiv := ENNReal.div_le_of_le_mul hvol
  have hQ_int : IntegrableOn f Q.toSet volume :=
    hf.locallyIntegrable.integrableOn_isCompact (isCompact_toSet Q)
  set cB := ⨍ z in Metric.ball Q.center R, f z ∂volume
  have h1 := TauCeti.setLAverage_enorm_sub_setAverage_le hQ_int cB
  have h2 := TauCeti.setLAverage_le_div_mul_setLAverage_of_subset
    (μ := volume) (g := fun x ↦ ‖f x - cB‖ₑ) (toSet_subset_ball Q) measure_ball_lt_top.ne
  have h3 := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f volume Q.center R
  have hchain : ENNReal.ofReal (meanOscillation Q f) ≤
      ENNReal.ofReal (2 * (2 * Real.sqrt d) ^ d * (TauCeti.bmoSeminorm f volume).toReal) := by
    rw [ofReal_meanOscillation_eq_setLAverage hQ_int, cubeAverage_def]
    calc ⨍⁻ x in Q.toSet, ‖f x - ⨍ y in Q.toSet, f y ∂volume‖ₑ ∂volume
        ≤ 2 * ⨍⁻ x in Q.toSet, ‖f x - cB‖ₑ ∂volume := h1
      _ ≤ 2 * (volume (Metric.ball Q.center R) / volume Q.toSet *
            ⨍⁻ x in Metric.ball Q.center R, ‖f x - cB‖ₑ ∂volume) := by gcongr
      _ ≤ 2 * (ENNReal.ofReal ((2 * Real.sqrt d) ^ d) * TauCeti.bmoSeminorm f volume) := by gcongr
      _ = ENNReal.ofReal (2 * (2 * Real.sqrt d) ^ d * (TauCeti.bmoSeminorm f volume).toReal) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hf.bmoSeminorm_ne_top]
          rw [← ENNReal.ofReal_mul (by positivity), two_mul_ofReal, mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain

/-- Quantitative upper bound for cube `bmoSeminorm` in terms of Euclidean-ball BMO seminorm in
positive dimension `d ≥ 1`. -/
theorem bmoSeminorm_le_of_tauCeti_memBMO [NeZero d] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : TauCeti.MemBMO f volume) :
    bmoSeminorm f ≤ 2 * (2 * Real.sqrt d) ^ d * (TauCeti.bmoSeminorm f volume).toReal :=
  bmoSeminorm_le (meanOscillation_le_of_tauCeti_memBMO hf)

/-- Cube BMO membership coincides with `TauCeti.MemBMO` for every dimension `d : ℕ`. -/
theorem memBMOSpace_iff_tauCeti_memBMO [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E} :
    MemBMOSpace f ↔ TauCeti.MemBMO f volume := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hconst : f = fun _ ↦ f 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
    have hloc : LocallyIntegrable f volume := by rw [hconst]; exact locallyIntegrable_const (f 0)
    have hcube : MemBMOSpace f := by rw [hconst]; exact memBMOSpace_const (f 0)
    have htau : TauCeti.MemBMO f volume := by
      rw [TauCeti.memBMO_iff]
      refine ⟨hloc, lt_of_le_of_lt ?_ ENNReal.zero_lt_top⟩
      refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
      rcases le_or_gt r 0 with hr | hr
      · rw [Metric.ball_eq_empty.mpr hr]; simp
      · have hball : Metric.ball c r = Set.univ := by
          ext x; simp [Metric.mem_ball, Subsingleton.elim x c, hr]
        have hpos : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) ≠ 0 := by
          simpa using (AxisCube.unit 0).measure_toSet_pos.ne'
        have hzero : ∀ x : EuclideanSpace ℝ (Fin 0),
            ‖f x - ⨍ y in Set.univ, f y ∂volume‖ₑ = 0 := fun x ↦
          TauCeti.enorm_sub_setAverage_eq_zero_of_subsingleton x hpos (by simp)
        rw [hball]; simp_rw [hzero]; simp
    exact ⟨fun _ ↦ htau, fun _ ↦ hcube⟩
  · have : NeZero d := ⟨hd⟩
    exact ⟨fun hf ↦ TauCeti.memBMO_iff.mpr ⟨hf.locallyIntegrable,
        (tauCeti_bmoSeminorm_le_of_memBMOSpace hf).trans_lt ENNReal.ofReal_lt_top⟩,
      fun hf ↦ ⟨hf.locallyIntegrable,
        ⟨2 * (2 * Real.sqrt d) ^ d * (TauCeti.bmoSeminorm f volume).toReal, by
          rintro _ ⟨Q, rfl⟩; exact meanOscillation_le_of_tauCeti_memBMO hf Q⟩⟩⟩

/-- A `MemBMOSpace` function has vanishing BMO seminorm if and only if it is almost everywhere
constant. -/
theorem bmoSeminorm_eq_zero_iff [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) : bmoSeminorm f = 0 ↔ ∃ c : E, f =ᵐ[volume] fun _ ↦ c := by
  constructor
  · intro h0
    rcases eq_or_ne d 0 with rfl | hd
    · exact ⟨f 0, ae_of_all _ fun x ↦ by rw [Subsingleton.elim x 0]⟩
    · have : NeZero d := ⟨hd⟩
      have htau0 : TauCeti.bmoSeminorm f volume = 0 := by
        have hle := tauCeti_bmoSeminorm_le_of_memBMOSpace hf
        rw [h0, mul_zero, ENNReal.ofReal_zero] at hle; exact le_antisymm hle bot_le
      exact (TauCeti.bmoSeminorm_eq_zero_iff hf.locallyIntegrable).mp htau0
  · rintro ⟨c, hc⟩; rw [bmoSeminorm_congr_ae hc, bmoSeminorm_const]

/-! ### Embedding `L^∞ ↪ BMO` and the unbounded witness `log ‖x‖ ∈ BMO` -/

private theorem meanOscillation_le_two_mul_essSup [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemLp f ∞ volume) (Q : AxisCube d) :
    meanOscillation Q f ≤ 2 * (eLpNorm f ∞ volume).toReal := by
  have hQ_int : IntegrableOn f Q.toSet volume :=
    hf.memBMO.locallyIntegrable.integrableOn_isCompact (isCompact_toSet Q)
  have h1 := TauCeti.setLAverage_enorm_sub_setAverage_le hQ_int 0
  have hae : ∀ᵐ x ∂volume.restrict Q.toSet, ‖f x‖ₑ ≤ eLpNorm f ∞ volume := by
    filter_upwards [ae_restrict_of_ae (ae_le_eLpNormEssSup (f := f) (μ := volume))] with x hx
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable]
  have h2 : ⨍⁻ x in Q.toSet, ‖f x - 0‖ₑ ∂volume ≤ eLpNorm f ∞ volume := by
    simp only [sub_zero, setLAverage_eq]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ x in Q.toSet, ‖f x‖ₑ ∂volume
        ≤ ∫⁻ _ in Q.toSet, eLpNorm f ∞ volume ∂volume := lintegral_mono_ae hae
      _ = eLpNorm f ∞ volume * volume Q.toSet := setLIntegral_const _ _
  have h3 : ENNReal.ofReal (meanOscillation Q f) ≤
      ENNReal.ofReal (2 * (eLpNorm f ∞ volume).toReal) := by
    rw [ofReal_meanOscillation_eq_setLAverage hQ_int, cubeAverage_def]
    calc ⨍⁻ x in Q.toSet, ‖f x - ⨍ y in Q.toSet, f y ∂volume‖ₑ ∂volume
        ≤ 2 * ⨍⁻ x in Q.toSet, ‖f x - 0‖ₑ ∂volume := h1
      _ ≤ 2 * eLpNorm f ∞ volume := by gcongr
      _ = ENNReal.ofReal (2 * (eLpNorm f ∞ volume).toReal) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
          rw [two_mul_ofReal]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3

/-- Every essentially bounded function belongs to `BMO(ℝ^d, E)`. -/
theorem memBMOSpace_of_memLp_top [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemLp f ∞ volume) : MemBMOSpace f :=
  ⟨hf.memBMO.locallyIntegrable, ⟨2 * (eLpNorm f ∞ volume).toReal, by
    rintro _ ⟨Q, rfl⟩; exact meanOscillation_le_two_mul_essSup hf Q⟩⟩

/-- Quantitative embedding `L^∞ ↪ BMO`: `‖f‖_{BMO} ≤ 2 ‖f‖_{L^∞}`. -/
theorem bmoSeminorm_le_two_mul_essSup [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemLp f ∞ volume) : bmoSeminorm f ≤ 2 * (eLpNorm f ∞ volume).toReal :=
  bmoSeminorm_le fun Q ↦ meanOscillation_le_two_mul_essSup hf Q

/-- The radial logarithm `x ↦ log ‖x‖` belongs to `BMO(ℝ^d, ℝ)` for every `d : ℕ`. -/
theorem memBMO_log_norm (d : ℕ) :
    MemBMOSpace (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) :=
  memBMOSpace_iff_tauCeti_memBMO.mpr TauCeti.memBMO_log_norm

/-- Strict inclusion `L^∞ ⊊ BMO` in positive dimension: `x ↦ log ‖x‖` lies in `BMO` but not
`L^∞`. -/
theorem log_norm_memBMOSpace_and_not_memLp_top [NeZero d] :
    MemBMOSpace (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) ∧
      ¬ MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) ∞ volume := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  exact ⟨memBMO_log_norm d, TauCeti.not_memLp_top_log_norm⟩

/-- In positive dimension, `x ↦ log ‖x‖` has strictly positive cube BMO seminorm. -/
theorem bmoSeminorm_log_norm_pos [NeZero d] :
    0 < bmoSeminorm (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) := by
  refine lt_of_le_of_ne (bmoSeminorm_nonneg _) fun h0 ↦ ?_
  have ⟨hmem, hnot⟩ := log_norm_memBMOSpace_and_not_memLp_top (d := d)
  obtain ⟨c, hc⟩ := (bmoSeminorm_eq_zero_iff hmem).mp h0.symm
  exact hnot ((memLp_top_const c).ae_eq hc.symm)

end CubeOscillation

/-! ### Completeness of `BMO` modulo a.e.-constant functions -/

section QuotientDefs

/-- The real vector space of `BMO(ℝ^d, E)` functions as a submodule of all functions. -/
def bmoSubmodule (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → E) where
  carrier := {f | MemBMOSpace f}
  add_mem' hf hg := hf.add hg
  zero_mem' := memBMOSpace_zero
  smul_mem' c _ hf := hf.smul c

/-- Characterization of membership in `bmoSubmodule`. -/
@[simp, grind =]
theorem mem_bmoSubmodule_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} :
    f ∈ bmoSubmodule d E ↔ MemBMOSpace f := Iff.rfl

/-- The submodule of almost-everywhere constant functions inside `bmoSubmodule d E`. -/
def constAeSubmodule (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (bmoSubmodule d E) where
  carrier := {f | ∃ c : E, (f : EuclideanSpace ℝ (Fin d) → E) =ᵐ[volume] fun _ ↦ c}
  add_mem' := by
    rintro f g ⟨cf, hcf⟩ ⟨cg, hcg⟩
    exact ⟨cf + cg, by filter_upwards [hcf, hcg] with x hfx hgx; simp [hfx, hgx]⟩
  zero_mem' := ⟨0, ae_of_all _ fun _ ↦ rfl⟩
  smul_mem' := by
    rintro r f ⟨c, hc⟩
    exact ⟨r • c, by filter_upwards [hc] with x hfx; simp [hfx]⟩

/-- Characterization of membership in `constAeSubmodule`. -/
@[simp, grind =]
theorem mem_constAeSubmodule_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : bmoSubmodule d E} :
    f ∈ constAeSubmodule d E ↔
      ∃ c : E, (f : EuclideanSpace ℝ (Fin d) → E) =ᵐ[volume] fun _ ↦ c := Iff.rfl

/-- The quotient space `BMO(ℝ^d, E)` modulo almost-everywhere constant functions. -/
@[expose] def BMOQuotient (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  bmoSubmodule d E ⧸ constAeSubmodule d E

end QuotientDefs

section QuotientBanachSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace BMOQuotient

/-- Canonical `AddCommGroup` structure on `BMOQuotient d E`. -/
instance instAddCommGroupBMOQuotient : AddCommGroup (BMOQuotient d E) :=
  inferInstanceAs (AddCommGroup (bmoSubmodule d E ⧸ constAeSubmodule d E))

/-- Canonical `ℝ`-module structure on `BMOQuotient d E`. -/
instance instModuleBMOQuotient : Module ℝ (BMOQuotient d E) :=
  inferInstanceAs (Module ℝ (bmoSubmodule d E ⧸ constAeSubmodule d E))

/-- The canonical linear quotient map from `bmoSubmodule d E` to `BMOQuotient d E`. -/
def mk : bmoSubmodule d E →ₗ[ℝ] BMOQuotient d E :=
  Submodule.mkQ (constAeSubmodule d E)

/-- Convenience constructor from a function and a proof of `MemBMOSpace`. -/
def mkOfMem (f : EuclideanSpace ℝ (Fin d) → E) (hf : MemBMOSpace f) : BMOQuotient d E :=
  mk ⟨f, hf⟩

/-- Surjectivity of `BMOQuotient.mk`. -/
theorem mk_surjective : Function.Surjective (mk (d := d) (E := E)) :=
  Submodule.mkQ_surjective _

/-- Equality of classes in `BMOQuotient` holds iff their difference is a.e. constant. -/
theorem mk_eq_iff {f g : bmoSubmodule d E} :
    mk f = mk g ↔
      ∃ c : E, ((f : EuclideanSpace ℝ (Fin d) → E) - (g : EuclideanSpace ℝ (Fin d) → E)) =ᵐ[volume]
        fun _ ↦ c := by
  change (constAeSubmodule d E).mkQ f = (constAeSubmodule d E).mkQ g ↔ _
  simp only [Submodule.mkQ_apply, Submodule.Quotient.eq, mem_constAeSubmodule_iff]
  rfl

/-- Equality with zero in `BMOQuotient` holds iff the representative is a.e. constant. -/
theorem mk_eq_zero_iff {f : bmoSubmodule d E} :
    mk f = 0 ↔ ∃ c : E, (f : EuclideanSpace ℝ (Fin d) → E) =ᵐ[volume] fun _ ↦ c := by
  change (constAeSubmodule d E).mkQ f = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_constAeSubmodule_iff]

/-- Induction principle for `BMOQuotient`. -/
theorem ind {p : BMOQuotient d E → Prop} (h : ∀ f : bmoSubmodule d E, p (mk f))
    (q : BMOQuotient d E) : p q := by
  obtain ⟨f, rfl⟩ := mk_surjective q
  exact h f

variable [CompleteSpace E]

/-- The quotient norm on `BMOQuotient d E` induced by `bmoSeminorm`. -/
noncomputable instance instNormBMOQuotient : Norm (BMOQuotient d E) where
  norm q := Quotient.liftOn' q
    (fun f : bmoSubmodule d E ↦ bmoSeminorm (f : EuclideanSpace ℝ (Fin d) → E))
    (fun f g h ↦ by
      rw [Submodule.quotientRel_def, mem_constAeSubmodule_iff] at h
      obtain ⟨c, hc⟩ := h
      have hfg : (f : EuclideanSpace ℝ (Fin d) → E) =ᵐ[volume]
          fun x ↦ (g : EuclideanSpace ℝ (Fin d) → E) x + c := by
        filter_upwards [hc] with x hx
        change (f : EuclideanSpace ℝ (Fin d) → E) x - (g : EuclideanSpace ℝ (Fin d) → E) x = c at hx
        rw [add_comm]
        exact eq_add_of_sub_eq hx
      rw [bmoSeminorm_congr_ae hfg, bmoSeminorm_add_const g.2.locallyIntegrable c])

/-- The norm of `BMOQuotient.mk f` equals `bmoSeminorm f`. -/
@[simp, grind =]
theorem norm_mk (f : bmoSubmodule d E) :
    ‖mk f‖ = bmoSeminorm (f : EuclideanSpace ℝ (Fin d) → E) := by rfl

/-- The norm of `BMOQuotient.mkOfMem f hf` equals `bmoSeminorm f`. -/
@[simp, grind =]
theorem norm_mkOfMem (f : EuclideanSpace ℝ (Fin d) → E) (hf : MemBMOSpace f) :
    ‖mkOfMem f hf‖ = bmoSeminorm f := by rfl

/-- The `NormedSpace.Core` axioms for the quotient norm on `BMOQuotient d E`. -/
theorem normCore : NormedSpace.Core ℝ (BMOQuotient d E) where
  norm_nonneg q := by
    obtain ⟨f, rfl⟩ := mk_surjective q
    rw [norm_mk]; exact bmoSeminorm_nonneg _
  norm_smul c q := by
    obtain ⟨f, rfl⟩ := mk_surjective q
    rw [← map_smul, norm_mk, norm_mk, Real.norm_eq_abs]; exact bmoSeminorm_smul c _
  norm_triangle q₁ q₂ := by
    obtain ⟨f, rfl⟩ := mk_surjective q₁
    obtain ⟨g, rfl⟩ := mk_surjective q₂
    rw [← map_add, norm_mk, norm_mk, norm_mk]; exact bmoSeminorm_add_le f.2 g.2
  norm_eq_zero_iff q := by
    obtain ⟨f, rfl⟩ := mk_surjective q
    rw [norm_mk, bmoSeminorm_eq_zero_iff f.2, mk_eq_zero_iff]

/-- The `NormedAddCommGroup` structure on `BMOQuotient d E`. -/
noncomputable instance instNormedAddCommGroupBMOQuotient :
    NormedAddCommGroup (BMOQuotient d E) :=
  NormedAddCommGroup.ofCore normCore

/-- The `NormedSpace ℝ` structure on `BMOQuotient d E`. -/
noncomputable instance instNormedSpaceBMOQuotient : NormedSpace ℝ (BMOQuotient d E) :=
  NormedSpace.ofCore normCore

/-! #### Dyadic-cube telescoping estimates for completeness -/

private def dyadicCube (d k : ℕ) : AxisCube d :=
  (AxisCube.unit d).dilate ((2 : ℝ) ^ k) (by positivity)

private lemma dyadicCube_zero (d : ℕ) : dyadicCube d 0 = AxisCube.unit d := by
  simp [dyadicCube]

private lemma dyadicCube_subset_of_le (d : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (dyadicCube d j).toSet ⊆ (dyadicCube d k).toSet :=
  (AxisCube.unit d).dilate_toSet_subset (by positivity) (pow_le_pow_right₀ (by norm_num) hjk)

private lemma dyadicCube_volume (d k : ℕ) : (dyadicCube d k).volume = ((2 : ℝ) ^ k) ^ d := by
  simp [dyadicCube]

private lemma exists_mem_dyadicCube (x : EuclideanSpace ℝ (Fin d)) :
    ∃ k : ℕ, x ∈ (dyadicCube d k).toSet := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ‖x‖)
  refine ⟨k, fun i ↦ ?_⟩
  have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  simp only [dyadicCube, AxisCube.dilate_center, AxisCube.dilate_sideLength,
    AxisCube.unit_center, AxisCube.unit_sideLength, WithLp.ofLp_zero, Pi.zero_apply, sub_zero,
    mul_one]
  linarith

private lemma cube_subset_dyadicCube (Q : AxisCube d) :
    ∃ m : ℕ, Q.toSet ⊆ (dyadicCube d m).toSet := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (‖Q.center‖ + Q.sideLength / 2))
  refine ⟨m, fun x hx i ↦ ?_⟩
  have hci : |Q.center i| ≤ ‖Q.center‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Q.center i
  have hxi : |x i| ≤ |x i - Q.center i| + |Q.center i| := by
    simpa using abs_add_le (x i - Q.center i) (Q.center i)
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  simp only [dyadicCube, AxisCube.dilate_center, AxisCube.dilate_sideLength,
    AxisCube.unit_center, AxisCube.unit_sideLength, WithLp.ofLp_zero, Pi.zero_apply, sub_zero,
    mul_one]
  linarith [hx i]

private lemma ball_subset_dyadicCube (x : EuclideanSpace ℝ (Fin d)) :
    ∃ m : ℕ, Metric.ball x 1 ⊆ (dyadicCube d m).toSet := by
  obtain ⟨m, hm⟩ := cube_subset_dyadicCube ⟨x, 2 * 1, by positivity⟩
  exact ⟨m, (ball_subset_cube_toSet x zero_lt_one).trans hm⟩

private lemma norm_cubeAverage_dyadicCube_sub_succ_le {h : EuclideanSpace ℝ (Fin d) → E}
    (hh : MemBMOSpace h) (k : ℕ) :
    ‖cubeAverage (dyadicCube d k) h - cubeAverage (dyadicCube d (k + 1)) h‖ ≤
      (2 : ℝ) ^ d * bmoSeminorm h := by
  have hbound := TauCeti.norm_setAverage_sub_le_of_subset
    (dyadicCube_subset_of_le d (Nat.le_succ k))
    (dyadicCube d k).measure_toSet_pos.ne' (dyadicCube d (k + 1)).measure_toSet_ne_top
    (hh.integrableOn_cube (dyadicCube d (k + 1))) (cubeAverage (dyadicCube d (k + 1)) h)
  have hratio : volume.real (dyadicCube d (k + 1)).toSet /
      volume.real (dyadicCube d k).toSet = (2 : ℝ) ^ d := by
    simp only [Measure.real_def, AxisCube.measureReal_toSet, dyadicCube_volume]
    rw [pow_succ, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
  rw [← cubeAverage_def, ← meanOscillation_def, hratio] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (meanOscillation_le_bmoSeminorm hh _) (by positivity))

private lemma norm_cubeAverage_dyadicCube_sub_unit_le {h : EuclideanSpace ℝ (Fin d) → E}
    (hh : MemBMOSpace h) (k : ℕ) :
    ‖cubeAverage (dyadicCube d k) h - cubeAverage (AxisCube.unit d) h‖ ≤
      (k : ℝ) * (2 : ℝ) ^ d * bmoSeminorm h := by
  induction k with
  | zero => simp [dyadicCube_zero]
  | succ k ih =>
    have hstep := norm_cubeAverage_dyadicCube_sub_succ_le hh k
    rw [norm_sub_rev] at hstep
    calc ‖cubeAverage (dyadicCube d (k + 1)) h - cubeAverage (AxisCube.unit d) h‖
        = ‖(cubeAverage (dyadicCube d (k + 1)) h - cubeAverage (dyadicCube d k) h) +
            (cubeAverage (dyadicCube d k) h - cubeAverage (AxisCube.unit d) h)‖ := by
          congr 1; abel
      _ ≤ ‖cubeAverage (dyadicCube d (k + 1)) h - cubeAverage (dyadicCube d k) h‖ +
            ‖cubeAverage (dyadicCube d k) h - cubeAverage (AxisCube.unit d) h‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ d * bmoSeminorm h + (k : ℝ) * (2 : ℝ) ^ d * bmoSeminorm h :=
          add_le_add hstep ih
      _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * bmoSeminorm h := by push_cast; ring

private lemma setIntegral_norm_dyadicCube_le {h : EuclideanSpace ℝ (Fin d) → E}
    (hh : MemBMOSpace h) (h0 : cubeAverage (AxisCube.unit d) h = 0) (k : ℕ) :
    ∫ x in (dyadicCube d k).toSet, ‖h x‖ ≤
      (dyadicCube d k).volume * (1 + (k : ℝ) * (2 : ℝ) ^ d) * bmoSeminorm h := by
  let Qk := dyadicCube d k
  have hint : IntegrableOn h Qk.toSet volume := hh.integrableOn_cube Qk
  have hsub_int : IntegrableOn (fun x ↦ ‖h x - cubeAverage Qk h‖) Qk.toSet volume :=
    (hint.sub (integrableOn_const Qk.measure_toSet_ne_top)).norm
  have h1 : ∫ x in Qk.toSet, ‖h x‖ ≤
      ∫ x in Qk.toSet, (‖h x - cubeAverage Qk h‖ + ‖cubeAverage Qk h‖) :=
    MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hsub_int.add (integrableOn_const Qk.measure_toSet_ne_top))
      (ae_of_all _ fun x ↦ by
        simpa [sub_add_cancel] using norm_add_le (h x - cubeAverage Qk h) (cubeAverage Qk h))
  rw [MeasureTheory.integral_add hsub_int (integrableOn_const Qk.measure_toSet_ne_top),
    MeasureTheory.setIntegral_const, Measure.real_def, Qk.measureReal_toSet, smul_eq_mul] at h1
  have hosc : ∫ x in Qk.toSet, ‖h x - cubeAverage Qk h‖ = Qk.volume * meanOscillation Qk h := by
    rw [meanOscillation_eq_inv_mul_integral, ← mul_assoc,
      mul_inv_cancel₀ Qk.volume_ne_zero, one_mul]
  have havg : ‖cubeAverage Qk h‖ ≤ (k : ℝ) * (2 : ℝ) ^ d * bmoSeminorm h := by
    simpa [h0] using norm_cubeAverage_dyadicCube_sub_unit_le hh k
  calc ∫ x in Qk.toSet, ‖h x‖
      ≤ Qk.volume * meanOscillation Qk h + Qk.volume * ‖cubeAverage Qk h‖ := by
        simpa [hosc] using h1
    _ ≤ Qk.volume * bmoSeminorm h + Qk.volume * ((k : ℝ) * (2 : ℝ) ^ d * bmoSeminorm h) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (meanOscillation_le_bmoSeminorm hh Qk) Qk.volume_nonneg)
          (mul_le_mul_of_nonneg_left havg Qk.volume_nonneg)
    _ = Qk.volume * (1 + (k : ℝ) * (2 : ℝ) ^ d) * bmoSeminorm h := by ring

private lemma meanOscillation_le_two_mul_inv_volume_integral {Q : AxisCube d}
    {h : EuclideanSpace ℝ (Fin d) → E} (hh : IntegrableOn h Q.toSet volume) :
    meanOscillation Q h ≤ 2 * Q.volume⁻¹ * ∫ x in Q.toSet, ‖h x‖ := by
  calc meanOscillation Q h ≤ 2 * bestOscillation Q h :=
        meanOscillation_le_two_mul_bestOscillation hh
    _ ≤ 2 * ⨍ x in Q.toSet, ‖h x - 0‖ ∂volume := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [bestOscillation_def]
        exact ciInf_le
          ⟨0, by rintro _ ⟨c, rfl⟩; exact setAverage_cube_nonneg Q fun _ ↦ norm_nonneg _⟩ 0
    _ = 2 * Q.volume⁻¹ * ∫ x in Q.toSet, ‖h x‖ := by
        simp only [sub_zero, MeasureTheory.setAverage_eq, Measure.real_def, Q.measureReal_toSet,
          smul_eq_mul]; ring

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma eLpNorm_one_toReal_eq_integral_norm {s : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → E} (hh : IntegrableOn h s volume) :
    (eLpNorm h 1 (volume.restrict s)).toReal = ∫ x in s, ‖h x‖ := by
  rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
  exact (MeasureTheory.integral_norm_eq_lintegral_eNorm hh.aestronglyMeasurable).symm

/-- Completeness of the quotient Banach space `BMOQuotient d E`. -/
instance instCompleteSpaceBMOQuotient : CompleteSpace (BMOQuotient d E) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  choose rep hrep using fun n ↦ mk_surjective (u n)
  let g : ℕ → EuclideanSpace ℝ (Fin d) → E :=
    fun n x ↦ (rep n : _ → E) x - cubeAverage (AxisCube.unit d) (rep n : _ → E)
  have hg_bmo : ∀ n, MemBMOSpace (g n) := fun n ↦ (rep n).2.sub (memBMOSpace_const _)
  have hg_mk : ∀ n, mk ⟨g n, mem_bmoSubmodule_iff.mpr (hg_bmo n)⟩ = u n := fun n ↦ by
    rw [← hrep n, mk_eq_iff]
    exact ⟨-cubeAverage (AxisCube.unit d) (rep n : _ → E), ae_of_all _ fun x ↦ by simp [g]⟩
  have hg_avg0 : ∀ n, cubeAverage (AxisCube.unit d) (g n) = 0 := fun n ↦ by
    have hsub : g n = (rep n : _ → E) +
        (fun _ ↦ -cubeAverage (AxisCube.unit d) (rep n : _ → E)) :=
      funext fun x ↦ sub_eq_add_neg _ _
    rw [hsub, cubeAverage_add ((rep n).2.integrableOn_cube _)
      (integrableOn_const (AxisCube.unit d).measure_toSet_ne_top),
      cubeAverage_const, add_neg_cancel]
  have hg_dist : ∀ m n, bmoSeminorm (g m - g n) = dist (u m) (u n) := fun m n ↦ by
    rw [dist_eq_norm, ← hg_mk m, ← hg_mk n, ← map_sub, norm_mk]; rfl
  have hg_memLp : ∀ k n, MemLp (g n) 1 (volume.restrict (dyadicCube d k).toSet) := fun k n ↦
    memLp_one_iff_integrable.mpr ((hg_bmo n).integrableOn_cube (dyadicCube d k))
  let G : ∀ k, ℕ → Lp E 1 (volume.restrict (dyadicCube d k).toSet) :=
    fun k n ↦ (hg_memLp k n).toLp (g n)
  have hG_dist : ∀ k m n, dist (G k m) (G k n) ≤
      (dyadicCube d k).volume * (1 + (k : ℝ) * (2 : ℝ) ^ d) * dist (u m) (u n) := fun k m n ↦ by
    have hdiff_int : IntegrableOn (g m - g n) (dyadicCube d k).toSet volume :=
      ((hg_bmo m).sub (hg_bmo n)).integrableOn_cube (dyadicCube d k)
    have hsub_ae : ((G k m - G k n : Lp E 1 _) : EuclideanSpace ℝ (Fin d) → E) =ᵐ[
        volume.restrict (dyadicCube d k).toSet] g m - g n := by
      filter_upwards [Lp.coeFn_sub (G k m) (G k n), (hg_memLp k m).coeFn_toLp,
        (hg_memLp k n).coeFn_toLp] with x h1 h2 h3
      change ((G k m - G k n : Lp E 1 _) : _ → E) x = g m x - g n x
      rw [h1, Pi.sub_apply, show (G k m : _ → E) x = g m x from h2,
        show (G k n : _ → E) x = g n x from h3]
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hsub_ae,
      eLpNorm_one_toReal_eq_integral_norm hdiff_int, ← hg_dist m n]
    have havg0 : cubeAverage (AxisCube.unit d) (g m - g n) = 0 := by
      rw [sub_eq_add_neg, cubeAverage_add ((hg_bmo m).integrableOn_cube _)
        ((hg_bmo n).neg.integrableOn_cube _), cubeAverage_neg, hg_avg0 m, hg_avg0 n, neg_zero,
        add_zero]
    exact setIntegral_norm_dyadicCube_le ((hg_bmo m).sub (hg_bmo n)) havg0 k
  have hG_cauchy : ∀ k, CauchySeq (G k) := fun k ↦ by
    let C := (dyadicCube d k).volume * (1 + (k : ℝ) * (2 : ℝ) ^ d)
    have hCpos : 0 < C := mul_pos (dyadicCube d k).volume_pos (by positivity)
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hCpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist (G k m) (G k n) ≤ C * dist (u m) (u n) := hG_dist k m n
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  choose L hL using fun k ↦ cauchySeq_tendsto_of_complete (hG_cauchy k)
  have hLint : ∀ k, IntegrableOn (L k) (dyadicCube d k).toSet volume := fun k ↦
    memLp_one_iff_integrable.mp (Lp.memLp (L k))
  have hL_int_tendsto : ∀ k,
      Tendsto (fun n ↦ ∫ x in (dyadicCube d k).toSet, ‖g n x - L k x‖) atTop (𝓝 0) := fun k ↦ by
    have hrew : ∀ n, ∫ x in (dyadicCube d k).toSet, ‖g n x - L k x‖ =
        dist (G k n) (L k) := fun n ↦ by
      have hdiff_int : IntegrableOn (fun x ↦ g n x - L k x) (dyadicCube d k).toSet volume :=
        ((hg_bmo n).integrableOn_cube _).sub (hLint k)
      have hae : ((G k n - L k : Lp E 1 _) : EuclideanSpace ℝ (Fin d) → E) =ᵐ[
          volume.restrict (dyadicCube d k).toSet] fun x ↦ g n x - L k x := by
        filter_upwards [Lp.coeFn_sub (G k n) (L k), (hg_memLp k n).coeFn_toLp] with x h1 h2
        rw [h1, Pi.sub_apply, show (G k n : _ → E) x = g n x from h2]
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae,
        eLpNorm_one_toReal_eq_integral_norm hdiff_int]
    simp_rw [hrew]
    exact tendsto_iff_dist_tendsto_zero.mp (hL k)
  have hL_compat : ∀ {j k : ℕ}, j ≤ k →
      (L j : EuclideanSpace ℝ (Fin d) → E) =ᵐ[volume.restrict (dyadicCube d j).toSet] L k := by
    intro j k hjk
    have hsub := dyadicCube_subset_of_le d hjk
    have hLj : IntegrableOn (L j) (dyadicCube d j).toSet volume := hLint j
    have hLk : IntegrableOn (L k) (dyadicCube d j).toSet volume := (hLint k).mono_set hsub
    have hzero : ∫ x in (dyadicCube d j).toSet, ‖L j x - L k x‖ = 0 := by
      refine le_antisymm ?_ (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      have hle : ∀ n, ∫ x in (dyadicCube d j).toSet, ‖L j x - L k x‖ ≤
          (∫ x in (dyadicCube d j).toSet, ‖g n x - L j x‖) +
            (∫ x in (dyadicCube d k).toSet, ‖g n x - L k x‖) := fun n ↦ by
        have hgn : IntegrableOn (g n) (dyadicCube d j).toSet volume :=
          (hg_bmo n).integrableOn_cube _
        have hgnk : IntegrableOn (fun x ↦ ‖g n x - L k x‖) (dyadicCube d k).toSet volume :=
          (((hg_bmo n).integrableOn_cube _).sub (hLint k)).norm
        calc ∫ x in (dyadicCube d j).toSet, ‖L j x - L k x‖
            ≤ ∫ x in (dyadicCube d j).toSet, (‖g n x - L j x‖ + ‖g n x - L k x‖) :=
              MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                ((hgn.sub hLj).norm.add (hgn.sub hLk).norm) (ae_of_all _ fun x ↦ by
                  have htri := norm_add_le (L j x - g n x) (g n x - L k x)
                  rw [norm_sub_rev] at htri; simpa [sub_add_sub_cancel] using htri)
          _ = (∫ x in (dyadicCube d j).toSet, ‖g n x - L j x‖) +
                (∫ x in (dyadicCube d j).toSet, ‖g n x - L k x‖) :=
              MeasureTheory.integral_add (hgn.sub hLj).norm (hgn.sub hLk).norm
          _ ≤ (∫ x in (dyadicCube d j).toSet, ‖g n x - L j x‖) +
                (∫ x in (dyadicCube d k).toSet, ‖g n x - L k x‖) :=
              add_le_add le_rfl (MeasureTheory.setIntegral_mono_set hgnk
                (ae_of_all _ fun _ ↦ norm_nonneg _) hsub.eventuallySubset)
      have htend := (hL_int_tendsto j).add (hL_int_tendsto k)
      rw [add_zero] at htend
      exact ge_of_tendsto htend (Eventually.of_forall hle)
    have hnorm0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _)
      (hLj.sub hLk).norm).mp hzero
    filter_upwards [hnorm0] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp hx)
  let kOf : EuclideanSpace ℝ (Fin d) → ℕ := fun x ↦ Nat.find (exists_mem_dyadicCube x)
  let gLim : EuclideanSpace ℝ (Fin d) → E := fun x ↦ (L (kOf x) : _ → E) x
  have hgLim_ae : ∀ m, gLim =ᵐ[volume.restrict (dyadicCube d m).toSet] L m := fun m ↦ by
    change ∀ᵐ x ∂volume.restrict (dyadicCube d m).toSet, gLim x = L m x
    rw [MeasureTheory.ae_iff, Measure.restrict_apply' (dyadicCube d m).measurableSet_toSet]
    have hsub : {x | ¬ gLim x = L m x} ∩ (dyadicCube d m).toSet ⊆
        ⋃ j ∈ Finset.range (m + 1), {x | L j x ≠ L m x} ∩ (dyadicCube d j).toSet :=
      fun x ⟨hxne, hxm⟩ ↦ mem_biUnion (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.find_min' (exists_mem_dyadicCube x) hxm)))
        ⟨hxne, Nat.find_spec (exists_mem_dyadicCube x)⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
      fun j hj ↦ ?_)
    have hcomp : ∀ᵐ x ∂volume.restrict (dyadicCube d j).toSet, (L j : _ → E) x = L m x :=
      hL_compat (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rwa [MeasureTheory.ae_iff,
      Measure.restrict_apply' (dyadicCube d j).measurableSet_toSet] at hcomp
  have hgLim_loc : LocallyIntegrable gLim volume := fun x ↦ by
    obtain ⟨m, hm⟩ := ball_subset_dyadicCube x
    exact ⟨(dyadicCube d m).toSet,
      Filter.mem_of_superset (Metric.ball_mem_nhds x zero_lt_one) hm,
      (hLint m).congr_fun_ae (hgLim_ae m).symm⟩
  have hosc_bound : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ Q : AxisCube d,
      meanOscillation Q (g n - gLim) ≤ ε := fun ε hε ↦ by
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn Q ↦ ?_⟩
    obtain ⟨m, hm⟩ := cube_subset_dyadicCube Q
    have hgLim_Q : IntegrableOn gLim Q.toSet volume :=
      hgLim_loc.integrableOn_isCompact (isCompact_toSet Q)
    have hle : ∀ l ≥ N, meanOscillation Q (g n - gLim) ≤
        ε + 2 * Q.volume⁻¹ * ∫ x in (dyadicCube d m).toSet, ‖g l x - L m x‖ := fun l hl ↦ by
      have h1 : meanOscillation Q (g n - gLim) ≤
          meanOscillation Q (g n - g l) + meanOscillation Q (g l - gLim) := by
        rw [show g n - gLim = (g n - g l) + (g l - gLim) by ext x; simp]
        exact meanOscillation_add_le (((hg_bmo n).sub (hg_bmo l)).integrableOn_cube Q)
          (((hg_bmo l).integrableOn_cube Q).sub hgLim_Q)
      have h2 : meanOscillation Q (g n - g l) ≤ ε :=
        (meanOscillation_le_bmoSeminorm ((hg_bmo n).sub (hg_bmo l)) Q).trans
          (by rw [hg_dist n l]; exact (hN n hn l hl).le)
      have hglk : IntegrableOn (fun x ↦ ‖g l x - L m x‖) (dyadicCube d m).toSet volume :=
        (((hg_bmo l).integrableOn_cube _).sub (hLint m)).norm
      have h3 : meanOscillation Q (g l - gLim) ≤
          2 * Q.volume⁻¹ * ∫ x in (dyadicCube d m).toSet, ‖g l x - L m x‖ :=
        calc meanOscillation Q (g l - gLim)
            ≤ 2 * Q.volume⁻¹ * ∫ x in Q.toSet, ‖g l x - gLim x‖ :=
              meanOscillation_le_two_mul_inv_volume_integral
                (((hg_bmo l).integrableOn_cube Q).sub hgLim_Q)
          _ = 2 * Q.volume⁻¹ * ∫ x in Q.toSet, ‖g l x - L m x‖ := by
              congr 1; refine MeasureTheory.integral_congr_ae ?_
              filter_upwards [ae_restrict_of_ae_restrict_of_subset hm (hgLim_ae m)] with x hx
              rw [hx]
          _ ≤ 2 * Q.volume⁻¹ * ∫ x in (dyadicCube d m).toSet, ‖g l x - L m x‖ :=
              mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set hglk
                (ae_of_all _ fun _ ↦ norm_nonneg _) hm.eventuallySubset)
                (mul_nonneg (by norm_num) (inv_nonneg.mpr Q.volume_nonneg))
      linarith
    have htend : Tendsto
        (fun l ↦ ε + 2 * Q.volume⁻¹ * ∫ x in (dyadicCube d m).toSet, ‖g l x - L m x‖)
        atTop (𝓝 (ε + 2 * Q.volume⁻¹ * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hL_int_tendsto m))
    simp only [mul_zero, add_zero] at htend
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨N, hle⟩)
  have hgLim_bmo : MemBMOSpace gLim := by
    obtain ⟨N, hN⟩ := hosc_bound 1 zero_lt_one
    refine ⟨hgLim_loc, ⟨bmoSeminorm (g N) + 1, ?_⟩⟩
    rintro _ ⟨Q, rfl⟩
    rw [show gLim = g N + -(g N - gLim) by ext x; simp]
    have h1 := meanOscillation_add_le ((hg_bmo N).integrableOn_cube Q)
      ((((hg_bmo N).integrableOn_cube Q).sub
        (hgLim_loc.integrableOn_isCompact (isCompact_toSet Q))).neg)
    rw [meanOscillation_neg] at h1
    exact h1.trans (add_le_add (meanOscillation_le_bmoSeminorm (hg_bmo N) Q) (hN N le_rfl Q))
  refine ⟨mk ⟨gLim, mem_bmoSubmodule_iff.mpr hgLim_bmo⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hosc_bound (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← hg_mk n, ← map_sub, norm_mk]
  change bmoSeminorm (g n - gLim) < ε
  exact (bmoSeminorm_le (hN n hn)).trans_lt (half_lt_self hε)

end BMOQuotient

/-- Non-vacuity witness: the class of `x ↦ log ‖x‖` in `BMOQuotient 1 ℝ` has strictly positive
norm and is therefore nonzero. -/
theorem norm_bmoQuotient_log_norm_pos :
    0 < ‖BMOQuotient.mkOfMem (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.log ‖x‖)
      (memBMO_log_norm 1)‖ := by
  rw [BMOQuotient.norm_mkOfMem]
  exact bmoSeminorm_log_norm_pos

/-- Non-vacuity witness: the quotient space `BMOQuotient 1 ℝ` contains a nonzero element. -/
theorem bmoQuotient_log_norm_ne_zero :
    BMOQuotient.mkOfMem (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.log ‖x‖)
      (memBMO_log_norm 1) ≠ 0 :=
  norm_pos_iff.mp norm_bmoQuotient_log_norm_pos

end QuotientBanachSpace

/-! ### John–Nirenberg exponential-decay inequality and reverse-Hölder `L^p` corollary -/

section JohnNirenberg

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma cube_to_closedBall_data [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) {M : ℝ≥0} (hM : bmoSeminorm f ≤ M) (Q : AxisCube d) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ⊤ ∧
      (volume : Measure (EuclideanSpace ℝ (Fin d))).map
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm = a • volume ∧
      cubeAverage Q f =
        ⨍ y in Metric.closedBall (WithLp.ofLp Q.center : Fin d → ℝ) (Q.sideLength / 2),
          (f ∘ MeasurableEquiv.toLp 2 (Fin d → ℝ)) y ∂volume ∧
      IntegrableOn (f ∘ MeasurableEquiv.toLp 2 (Fin d → ℝ))
        (Metric.closedBall (WithLp.ofLp Q.center : Fin d → ℝ) (Q.sideLength / 2)) volume ∧
      (∀ (y : Fin d → ℝ) (ρ : ℝ),
        Metric.closedBall y ρ ⊆
          Metric.closedBall (WithLp.ofLp Q.center : Fin d → ℝ) (Q.sideLength / 2) →
        ⨍⁻ x in Metric.closedBall y ρ,
          ‖(f ∘ MeasurableEquiv.toLp 2 (Fin d → ℝ)) x -
            ⨍ z in Metric.closedBall y ρ,
              (f ∘ MeasurableEquiv.toLp 2 (Fin d → ℝ)) z ∂volume‖ₑ ∂volume ≤ (M : ℝ≥0∞)) := by
  set e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  set g : (Fin d → ℝ) → E := f ∘ MeasurableEquiv.toLp 2 (Fin d → ℝ)
  set cB : Fin d → ℝ := WithLp.ofLp Q.center
  set B : Set (Fin d → ℝ) := Metric.closedBall cB (Q.sideLength / 2)
  obtain ⟨a, ha0, hatop, hmap⟩ :=
    EuclideanSpace.exists_map_toLp_symm_eq_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hQeq : e ⁻¹' B = Q.toSet := (toSet_eq_preimage_closedBall Q).symm
  have hge : g ∘ e = f := by ext x; rfl
  have hge_pt : ∀ x, g (e x) = f x := fun x ↦ congrArg f (MeasurableEquiv.apply_symm_apply _ x)
  have havg : cubeAverage Q f = ⨍ y in B, g y ∂volume := by
    have h := TauCeti.setAverage_comp_preimage_of_map_eq_smul (e := e) hmap ha0 hatop g B
    rw [hQeq] at h
    simp_rw [hge_pt] at h
    exact (cubeAverage_def Q f).trans h
  have hg_int : IntegrableOn g B volume := by
    have hmap_int : IntegrableOn g B ((volume : Measure _).map e) := by
      rw [integrableOn_map_equiv, hQeq, hge]; exact hf.integrableOn_cube Q
    rw [hmap, IntegrableOn, Measure.restrict_smul] at hmap_int
    exact (integrable_smul_measure ha0 hatop).mp hmap_int
  refine ⟨a, ha0, hatop, hmap, havg, hg_int, fun y ρ _ ↦ ?_⟩
  rcases le_or_gt ρ 0 with hρ | hρ
  · rcases eq_or_ne d 0 with rfl | hd
    · rcases lt_or_eq_of_le hρ with hlt | rfl
      · rw [Metric.closedBall_eq_empty.mpr hlt]; simp
      · have huniv : Metric.closedBall y 0 = Set.univ := by
          ext z; simp [Subsingleton.elim z y]
        have hvol1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
          rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]; simp
        have hzero : ∀ x : Fin 0 → ℝ, ‖g x - ⨍ z in Set.univ, g z ∂volume‖ₑ = 0 := fun x ↦
          TauCeti.enorm_sub_setAverage_eq_zero_of_subsingleton x (by simp [hvol1]) (by simp [hvol1])
        rw [huniv]; simp_rw [hzero]; simp
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      have hsub : (Metric.closedBall y ρ).Subsingleton := fun u hu v hv ↦
        (dist_eq_zero.mp (le_antisymm ((Metric.mem_closedBall.mp hu).trans hρ) dist_nonneg)).trans
          (dist_eq_zero.mp (le_antisymm ((Metric.mem_closedBall.mp hv).trans hρ) dist_nonneg)).symm
      rw [setLAverage_eq, Measure.restrict_eq_zero.mpr (hsub.measure_zero volume),
        hsub.measure_zero volume]; simp
  · let Q' : AxisCube d := ⟨WithLp.toLp 2 y, 2 * ρ, by positivity⟩
    have hpre : e ⁻¹' Metric.closedBall y ρ = Q'.toSet := preimage_closedBall_eq_toSet y hρ
    have htr := TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul
      (e := e) hmap ha0 hatop g (Metric.closedBall y ρ)
    have htr' : ⨍⁻ x in Metric.closedBall y ρ,
        ‖g x - ⨍ z in Metric.closedBall y ρ, g z ∂volume‖ₑ ∂volume =
        ⨍⁻ x in Q'.toSet, ‖f x - cubeAverage Q' f‖ₑ ∂volume := by
      rw [← htr, hpre]
      simp_rw [hge_pt]
      rfl
    rw [htr', ← ofReal_meanOscillation_eq_setLAverage (hf.integrableOn_cube Q'),
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((meanOscillation_le_bmoSeminorm hf Q').trans hM)

/-- **The John–Nirenberg exponential-decay inequality** on an axis-parallel cube for any upper
bound `M > 0` on `bmoSeminorm f`. -/
theorem john_nirenberg_cube_of_le [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) {M : ℝ} (hM0 : 0 < M) (hM : bmoSeminorm f ≤ M)
    (Q : AxisCube d) (lam : ℝ) :
    volume {x ∈ Q.toSet | lam < ‖f x - cubeAverage Q f‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * lam / (2 ^ (d + 1) * M)))) *
        volume Q.toSet := by
  set g : (Fin d → ℝ) → E := f ∘ MeasurableEquiv.toLp 2 (Fin d → ℝ)
  set cB : Fin d → ℝ := WithLp.ofLp Q.center
  set B : Set (Fin d → ℝ) := Metric.closedBall cB (Q.sideLength / 2)
  obtain ⟨a, _, _, hmap, havg, hg_int, hg_osc⟩ :=
    cube_to_closedBall_data hf (M := ⟨M, hM0.le⟩) hM Q
  have hQeq : WithLp.ofLp ⁻¹' B = Q.toSet := (toSet_eq_preimage_closedBall Q).symm
  have hset : {x ∈ Q.toSet | lam < ‖f x - cubeAverage Q f‖} =
      WithLp.ofLp ⁻¹' {y ∈ B | lam < ‖g y - ⨍ z in B, g z ∂volume‖} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, ← hQeq, havg]
    have hgx : g (WithLp.ofLp x) = f x := rfl
    rw [hgx]
  have hJN := TauCeti.measure_lt_norm_sub_setAverage_closedBall_le
    (μ := (volume : Measure (Fin d → ℝ))) (M := ⟨M, hM0.le⟩) hg_int hg_osc lam
  simp only [Fintype.card_fin] at hJN
  rw [hset, EuclideanSpace.measure_preimage_ofLp hmap, ← hQeq,
    EuclideanSpace.measure_preimage_ofLp hmap, mul_left_comm]
  exact mul_le_mul_right hJN a

/-- **The John–Nirenberg exponential-decay inequality** on an axis-parallel cube with sharp
cube constants `C₁ = 2` and `c₂ = log 2 / 2 ^ (d + 1)`. -/
theorem john_nirenberg_cube [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) (hpos : 0 < bmoSeminorm f) (Q : AxisCube d) (lam : ℝ) :
    volume {x ∈ Q.toSet | lam < ‖f x - cubeAverage Q f‖} ≤
      ENNReal.ofReal
          (2 * Real.exp (-(Real.log 2 * lam / (2 ^ (d + 1) * bmoSeminorm f)))) *
        volume Q.toSet :=
  john_nirenberg_cube_of_le hf hpos le_rfl Q lam

/-- **Exponential integrability** on an axis-parallel cube from the John–Nirenberg inequality. -/
theorem john_nirenberg_cube_exp_integral [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemBMOSpace f) {M : ℝ} (hM0 : 0 ≤ M) (hM : bmoSeminorm f ≤ M) (Q : AxisCube d)
    {σ : ℝ} (hρ : Real.exp (σ * (2 ^ (d + 1) * M)) < 2) :
    ∫⁻ x in Q.toSet,
        ENNReal.ofReal (Real.exp (σ * ‖f x - cubeAverage Q f‖)) ∂volume ≤
      ENNReal.ofReal (1 + 2 * Real.exp (σ * (2 ^ (d + 1) * M)) /
        (2 - Real.exp (σ * (2 ^ (d + 1) * M)))) * volume Q.toSet := by
  set g : (Fin d → ℝ) → E := f ∘ MeasurableEquiv.toLp 2 (Fin d → ℝ)
  set cB : Fin d → ℝ := WithLp.ofLp Q.center
  set B : Set (Fin d → ℝ) := Metric.closedBall cB (Q.sideLength / 2)
  obtain ⟨a, _, _, hmap, havg, hg_int, hg_osc⟩ :=
    cube_to_closedBall_data hf (M := ⟨M, hM0⟩) hM Q
  have hQeq : WithLp.ofLp ⁻¹' B = Q.toSet := (toSet_eq_preimage_closedBall Q).symm
  have hρ' : Real.exp (σ * (2 ^ (Fintype.card (Fin d) + 1) * ((⟨M, hM0⟩ : ℝ≥0) : ℝ))) < 2 := by
    simpa [Fintype.card_fin] using hρ
  have hJN := TauCeti.setLIntegral_exp_mul_norm_sub_setAverage_closedBall_le
    (μ := (volume : Measure (Fin d → ℝ))) (M := ⟨M, hM0⟩) hg_int hg_osc hρ'
  simp only [Fintype.card_fin] at hJN
  have hrew : ∫⁻ x in Q.toSet,
      ENNReal.ofReal (Real.exp (σ * ‖f x - cubeAverage Q f‖)) ∂volume =
      a * ∫⁻ y in B, ENNReal.ofReal (Real.exp (σ * ‖g y - ⨍ z in B, g z ∂volume‖)) ∂volume := by
    have h := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap
      (fun y ↦ ENNReal.ofReal (Real.exp (σ * ‖g y - ⨍ z in B, g z ∂volume‖))) B
    have heQ : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' B = Q.toSet := hQeq
    have hge : ∀ x, g ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) = f x :=
      fun x ↦ congrArg f (MeasurableEquiv.apply_symm_apply _ x)
    have havg' : cubeAverage Q f = ⨍ z in B, g z ∂volume := havg
    rw [heQ] at h
    simp_rw [hge] at h
    simpa only [← havg'] using h
  rw [hrew, ← hQeq, EuclideanSpace.measure_preimage_ofLp hmap, mul_left_comm]
  exact mul_le_mul_right hJN a

/-! ### Reverse-Hölder `L^p` mean oscillation equivalence -/

/-- The `L^p` mean oscillation `(⨍_Q ‖f - f_Q‖ ^ p) ^ (1 / p)` over an axis-parallel cube `Q`. -/
noncomputable def lpMeanOscillation (p : ℝ) (Q : AxisCube d)
    (f : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  (⨍ x in Q.toSet, ‖f x - cubeAverage Q f‖ ^ p ∂volume) ^ p⁻¹

/-- Definitional unfolding of `lpMeanOscillation`. -/
theorem lpMeanOscillation_def (p : ℝ) (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    lpMeanOscillation p Q f =
      (⨍ x in Q.toSet, ‖f x - cubeAverage Q f‖ ^ p ∂volume) ^ p⁻¹ := by rfl

/-- The `L^p` mean oscillation is nonnegative. -/
theorem lpMeanOscillation_nonneg (p : ℝ) (Q : AxisCube d) (f : EuclideanSpace ℝ (Fin d) → E) :
    0 ≤ lpMeanOscillation p Q f := by
  rw [lpMeanOscillation_def]
  exact Real.rpow_nonneg (setAverage_cube_nonneg Q fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _

private lemma setLAverage_enorm_sub_cubeAverage_rpow_le [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) {p : ℝ} (hp : 0 < p)
    {M : ℝ} (hM0 : 0 < M) (hM : bmoSeminorm f ≤ M) (Q : AxisCube d) :
    ⨍⁻ x in Q.toSet, ‖f x - cubeAverage Q f‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (7 * (p * (2 : ℝ) ^ (d + 1) / Real.log (3 / 2)) ^ p * M ^ p) := by
  let A : ℝ := Real.log (3 / 2) / (2 : ℝ) ^ (d + 1)
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  let σ : ℝ := A / M
  have hσ : 0 < σ := div_pos (div_pos hlog (by positivity)) hM0
  have hexp : Real.exp (σ * ((2 : ℝ) ^ (d + 1) * M)) = 3 / 2 := by
    have hprod : σ * ((2 : ℝ) ^ (d + 1) * M) = Real.log (3 / 2) := by
      simp only [σ, A]; field_simp [hM0.ne']
    rw [hprod, Real.exp_log (by norm_num)]
  have hJN := john_nirenberg_cube_exp_integral hf hM0.le hM Q (by rw [hexp]; norm_num)
  rw [show 1 + 2 * Real.exp (σ * ((2 : ℝ) ^ (d + 1) * M)) /
      (2 - Real.exp (σ * ((2 : ℝ) ^ (d + 1) * M))) = 7 by rw [hexp]; norm_num] at hJN
  have hpt : ∀ x, ‖f x - cubeAverage Q f‖ₑ ^ p ≤
      ENNReal.ofReal ((p * (2 : ℝ) ^ (d + 1) / Real.log (3 / 2)) ^ p * M ^ p) *
        ENNReal.ofReal (Real.exp (σ * ‖f x - cubeAverage Q f‖)) := fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := ProbabilityTheory.rpow_abs_le_mul_exp_abs ‖f x - cubeAverage Q f‖ hp.le hσ.ne'
    rw [abs_norm, abs_of_pos hσ] at h
    have hpσ : p / σ = (p * (2 : ℝ) ^ (d + 1) / Real.log (3 / 2)) * M := by
      simp only [σ, A]; field_simp [hM0.ne', hlog.ne']
    rwa [hpσ, Real.mul_rpow (by positivity) hM0.le] at h
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ x in Q.toSet, ‖f x - cubeAverage Q f‖ₑ ^ p ∂volume
      ≤ ∫⁻ x in Q.toSet,
          ENNReal.ofReal ((p * (2 : ℝ) ^ (d + 1) / Real.log (3 / 2)) ^ p * M ^ p) *
            ENNReal.ofReal (Real.exp (σ * ‖f x - cubeAverage Q f‖)) ∂volume := lintegral_mono hpt
    _ = ENNReal.ofReal ((p * (2 : ℝ) ^ (d + 1) / Real.log (3 / 2)) ^ p * M ^ p) *
          ∫⁻ x in Q.toSet,
            ENNReal.ofReal (Real.exp (σ * ‖f x - cubeAverage Q f‖)) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((p * (2 : ℝ) ^ (d + 1) / Real.log (3 / 2)) ^ p * M ^ p) *
          (ENNReal.ofReal 7 * volume Q.toSet) := by gcongr
    _ = ENNReal.ofReal (7 * (p * (2 : ℝ) ^ (d + 1) / Real.log (3 / 2)) ^ p * M ^ p) *
          volume Q.toSet := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring

/-- Every `MemBMOSpace` function has `‖f - f_Q‖ ^ p` integrable on every cube `Q` for `0 < p`. -/
theorem integrableOn_norm_sub_cubeAverage_rpow [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) {p : ℝ} (hp : 0 < p)
    (Q : AxisCube d) :
    IntegrableOn (fun x ↦ ‖f x - cubeAverage Q f‖ ^ p) Q.toSet volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖f x - cubeAverage Q f‖ ^ p)
      (volume.restrict Q.toSet) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
      ((hf.integrableOn_cube Q).sub (integrableOn_const (C := cubeAverage Q f)
        Q.measure_toSet_ne_top)).aestronglyMeasurable.norm
  refine ⟨hmeas, ?_⟩
  have hle := setLAverage_enorm_sub_cubeAverage_rpow_le hf hp
    (add_pos_of_nonneg_of_pos (bmoSeminorm_nonneg f) zero_lt_one)
    (le_add_of_nonneg_right zero_le_one) Q
  have heq : ∫⁻ x in Q.toSet, ‖‖f x - cubeAverage Q f‖ ^ p‖ₑ ∂volume =
      ∫⁻ x in Q.toSet, ‖f x - cubeAverage Q f‖ₑ ^ p ∂volume :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p),
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [HasFiniteIntegral, heq, ← MeasureTheory.measure_mul_setLAverage _ Q.measure_toSet_ne_top]
  exact ENNReal.mul_lt_top Q.measure_toSet_ne_top.lt_top (hle.trans_lt ENNReal.ofReal_lt_top)

/-- Bridge between real-valued `lpMeanOscillation` and the `ℝ≥0∞`-valued `L^p` average. -/
theorem ofReal_lpMeanOscillation_eq_rpow_setLAverage [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) {p : ℝ} (hp : 0 < p)
    (Q : AxisCube d) :
    ENNReal.ofReal (lpMeanOscillation p Q f) =
      (⨍⁻ x in Q.toSet, ‖f x - cubeAverage Q f‖ₑ ^ p ∂volume) ^ p⁻¹ := by
  have hint := integrableOn_norm_sub_cubeAverage_rpow hf hp Q
  have hnonneg : 0 ≤ ⨍ x in Q.toSet, ‖f x - cubeAverage Q f‖ ^ p ∂volume :=
    setAverage_cube_nonneg Q fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [lpMeanOscillation_def, ← ENNReal.ofReal_rpow_of_nonneg hnonneg (inv_nonneg.mpr hp.le)]
  congr 1
  have h1 := TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hint
  have hnorm : ∀ x, ‖‖f x - cubeAverage Q f‖ ^ p‖ = ‖f x - cubeAverage Q f‖ ^ p := fun x ↦
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
  have hen : ∀ x, ‖‖f x - cubeAverage Q f‖ ^ p‖ₑ = ‖f x - cubeAverage Q f‖ₑ ^ p := fun x ↦ by
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp_rw [hnorm, hen] at h1
  exact h1.symm

/-- Jensen lower bound: `meanOscillation Q f ≤ lpMeanOscillation p Q f` for `1 ≤ p`. -/
theorem meanOscillation_le_lpMeanOscillation [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemBMOSpace f) {p : ℝ} (hp : 1 ≤ p)
    (Q : AxisCube d) :
    meanOscillation Q f ≤ lpMeanOscillation p Q f := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hJ := TauCeti.rpow_laverage_le_laverage_rpow (μ := volume.restrict Q.toSet)
    (u := fun x ↦ ‖f x - cubeAverage Q f‖ₑ) hp
  have hpow := ENNReal.rpow_le_rpow hJ (inv_nonneg.mpr hp0.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one,
    ← ofReal_meanOscillation_eq_setLAverage (hf.integrableOn_cube Q),
    ← ofReal_lpMeanOscillation_eq_rpow_setLAverage hf hp0 Q] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (lpMeanOscillation_nonneg p Q f)).mp hpow

/-- **Reverse-Hölder `L^p` equivalence on cubes** (John–Nirenberg corollary): for every `0 < p`,
there is a dimension-and-exponent constant `C > 0` such that every `MemBMOSpace` function satisfies
`lpMeanOscillation p Q f ≤ C * bmoSeminorm f` on every axis-parallel cube `Q`. -/
theorem exists_lpMeanOscillation_le_mul_bmoSeminorm (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : EuclideanSpace ℝ (Fin d) → E}, MemBMOSpace f → ∀ Q : AxisCube d,
        lpMeanOscillation p Q f ≤ C * bmoSeminorm f := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  let C : ℝ := (7 : ℝ) ^ p⁻¹ * (p * (2 : ℝ) ^ (d + 1) / Real.log (3 / 2))
  have hCpos : 0 < C := mul_pos (Real.rpow_pos_of_pos (by norm_num) p⁻¹) (by positivity)
  refine ⟨C, hCpos, fun {E} _ _ _ f hf Q ↦ ?_⟩
  rcases eq_or_lt_of_le (bmoSeminorm_nonneg f) with h0 | hpos
  · obtain ⟨c, hc⟩ := (bmoSeminorm_eq_zero_iff hf).mp h0.symm
    have havg : cubeAverage Q f = c := by rw [cubeAverage_congr_ae hc.restrict, cubeAverage_const]
    have hlp0 : lpMeanOscillation p Q f = 0 := by
      rw [lpMeanOscillation_def]
      have hzero : ⨍ x in Q.toSet, ‖f x - cubeAverage Q f‖ ^ p ∂volume = 0 := by
        rw [havg, MeasureTheory.setAverage_eq, Measure.real_def, Q.measureReal_toSet, smul_eq_mul]
        have hae : (fun x ↦ ‖f x - c‖ ^ p) =ᵐ[volume.restrict Q.toSet] fun _ ↦ 0 := by
          filter_upwards [hc.restrict] with x hx; simp [hx, Real.zero_rpow hp.ne']
        rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero, mul_zero]
      rw [hzero, Real.zero_rpow (inv_ne_zero hp.ne')]
    rw [hlp0, ← h0, mul_zero]
  · have hle := setLAverage_enorm_sub_cubeAverage_rpow_le hf hp hpos le_rfl Q
    have hpow := ENNReal.rpow_le_rpow hle (inv_nonneg.mpr hp.le)
    rw [← ofReal_lpMeanOscillation_eq_rpow_setLAverage hf hp Q,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hp.le)] at hpow
    have hrhs : (7 * (p * (2 : ℝ) ^ (d + 1) / Real.log (3 / 2)) ^ p * bmoSeminorm f ^ p) ^ p⁻¹ =
        C * bmoSeminorm f := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hpos.le p),
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) p),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hpos.le,
        mul_inv_cancel₀ hp.ne', Real.rpow_one, Real.rpow_one]
    rw [hrhs] at hpow
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCpos.le hpos.le)).mp hpow

end JohnNirenberg

end DomainHolder
