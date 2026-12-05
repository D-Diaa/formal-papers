/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.StiefelCanonical

import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.Analysis.Matrix.MetricProjection
import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Resolution of the Stiefel Small-Variance Conjecture

Resolves `ProbabilityTheory.SmallVarianceForStiefelConjectureAt` and
`ProbabilityTheory.SmallVarianceForStiefelConjecture` across dimensions:

* For `k = 1` and `n ≥ 2` (`ProbabilityTheory.smallVarianceForStiefelConjectureAt_one`),
  `St_{n,1}(ℝ)` is isometric to `S^{n-1}`, and the normalized expected squared distance
  satisfies `v² + O(v⁴)`.
* For `(n, k) = (2, 2)` (`ProbabilityTheory.not_smallVarianceForStiefelConjectureAt_two_two`),
  `St_{2,2}(ℝ) = O(2)` is disconnected while the Gaussian perturbation hits `{det < 0}` with
  positive probability, making the expected squared distance `⊤`.
* For `(n, k) = (3, 2)` (`ProbabilityTheory.not_smallVarianceForStiefelConjectureAt_three_two`),
  `St_{3,2}(ℝ) ≃ SO(3)` is compact and connected of dimension `d = 3`, yet the leading coefficient
  of the expected squared distance under `g_c` is `5 / 2` rather than `3`.
* Consequently `ProbabilityTheory.not_smallVarianceForStiefelConjecture` refutes the conjecture.

## Main declarations

* `ProbabilityTheory.smallVarianceForStiefelConjectureAt_one`
* `ProbabilityTheory.not_smallVarianceForStiefelConjectureAt_two_two`
* `ProbabilityTheory.not_smallVarianceForStiefelConjectureAt_three_two`
* `ProbabilityTheory.not_smallVarianceForStiefelConjecture`
-/

public section

open Bundle Manifold MeasureTheory Metric Module Real Set Filter Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace

noncomputable section

namespace ProbabilityTheory

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Shared Gaussian and Norm Helpers -/

private lemma stdGaussian_singleton_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (x : E) : stdGaussian E {x} = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  exact (withDensity_absolutelyContinuous _ _) (MeasureTheory.measure_singleton x)

private lemma stdGaussian_pos_of_isOpen_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS_open : IsOpen S) (hS_ne : S.Nonempty) : 0 < stdGaussian E S := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ hS_open.measurableSet]
  refine lt_of_le_of_ne bot_le fun h0 ↦ ?_
  have hm : Measurable fun x : E ↦ ENNReal.ofReal ((2 * π) ^ (-(finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / 2)) := (ENNReal.continuous_ofReal.comp (continuous_const.mul
    (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)))).measurable
  have hae := (setLIntegral_eq_zero_iff hS_open.measurableSet hm).mp h0.symm
  have hsub : S ⊆ {x : E | ¬ (x ∈ S → ENNReal.ofReal ((2 * π) ^ (-(finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / 2)) = 0)} := fun x hx h ↦
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' (h hx)
  exact (hS_open.measure_pos volume hS_ne).ne' (measure_mono_null hsub (ae_iff.mp hae))

private lemma integrable_norm_pow_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℕ) : Integrable (fun x : E ↦ ‖x‖ ^ p) (stdGaussian E) :=
  (IsGaussian.memLp_id (stdGaussian E) p (ENNReal.natCast_ne_top p)).integrable_norm_pow'

private lemma norm_pow_le_one_add_pow_six {E : Type*} [NormedAddCommGroup E] (x : E)
    {k : ℕ} (hk : k ≤ 6) : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ 6 := by
  rcases le_or_gt ‖x‖ 1 with hle | hgt
  · linarith [pow_le_one₀ (n := k) (norm_nonneg x) hle, pow_nonneg (norm_nonneg x) 6]
  · linarith [pow_le_pow_right₀ hgt.le hk]

private lemma stiefelPolarFactor_eq_polarFactor {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix n p ℝ) :
    Matrix.stiefelPolarFactor A = PaperLib.Matrix.polarFactor A := by
  rw [Matrix.stiefelPolarFactor_def, PaperLib.Matrix.polarFactor_def]

/-! ### Section 1: Exact Small-Variance Asymptotics for `k = 1` and `n ≥ 2` -/

section RankOne

open scoped MatrixOrder

private lemma stiefelPolarOfMatrix_one_col_eq {n : ℕ}
    (μ : stiefel (EuclideanSpace ℝ (Fin n)) 1) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0)
    {A : Matrix (Fin n) (Fin 1) ℝ} (hA : ∀ i, A i 0 = w.ofLp i) :
    ((stiefelProj (EuclideanSpace ℝ (Fin n)) 1 0
        (stiefelPolarOfMatrix μ A) : EuclideanSpace ℝ (Fin n))) = ‖w‖⁻¹ • w := by
  let Q : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ ‖w‖⁻¹ * w.ofLp i
  have hw_sq : ∑ i : Fin n, w.ofLp i ^ 2 = ‖w‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq w).symm
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hQ_mem : Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    simp_rw [show ∀ k, ‖w‖⁻¹ * w.ofLp k * (‖w‖⁻¹ * w.ofLp k) =
      (‖w‖⁻¹) ^ 2 * w.ofLp k ^ 2 by intro k; ring]
    rw [← Finset.mul_sum, hw_sq]; field_simp [hwn]
  have hATA : Aᵀ * A = (‖w‖ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, hA, ← sq, hw_sq]
  have hsqrt : CFC.sqrt (Aᴴ * A) = ‖w‖ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hATA]
    refine CFC.sqrt_unique ?_ (smul_nonneg (norm_nonneg w) Matrix.PosSemidef.one.nonneg)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]
  have hpf_eq : Matrix.stiefelPolarFactor A = Q := by
    rw [stiefelPolarFactor_eq_polarFactor]
    symm; refine PaperLib.Matrix.eq_polarFactor ?_ fun x hx ↦ ?_
    · rw [hsqrt, Matrix.mul_smul, Matrix.mul_one]
      ext i j; rw [Subsingleton.elim j 0]; simp [Q, hA]; field_simp [hwn]
    · have hx0 : x 0 = 0 := (smul_eq_zero.mp (by
        ext i; simpa [Matrix.mulVec, dotProduct, hA, mul_comm] using congrFun hx i)).resolve_right
        hw
      ext i; simp [Q, Matrix.mulVec, dotProduct, hx0]
  rw [stiefelPolarOfMatrix_eq_matrixToStiefel μ (hpf_eq ▸ hQ_mem), coe_stiefelProj]
  ext i; rw [← stiefelToMatrix_apply, stiefelToMatrix_matrixToStiefel, hpf_eq]; simp [Q]

private lemma sq_sub_arctan_sq_le {t : ℝ} (ht : 0 ≤ t) :
    |t ^ 2 - (Real.arctan t) ^ 2| ≤ t ^ 4 := by
  have hm : ∀ (g g' : ℝ → ℝ), ContinuousOn g (Set.Ici 0) → DifferentiableOn ℝ g (Set.Ici 0) →
      (∀ x, HasDerivAt g (g' x) x) → (∀ x, 0 ≤ g' x) → g 0 = 0 → 0 ≤ g t :=
    fun g g' hc hd hdrv hg' hg0 ↦ by
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hc (hd.mono interior_subset)
        fun x _ ↦ (hdrv x).deriv.symm ▸ hg' x
      simpa [hg0] using hmono (mem_Ici.mpr le_rfl) ht ht
  have hlo : 0 ≤ t - Real.arctan t := hm (fun x ↦ x - Real.arctan x)
    (fun x ↦ x ^ 2 / (1 + x ^ 2)) (continuous_id.sub Real.continuous_arctan).continuousOn
    (differentiable_id.sub Real.differentiable_arctan).differentiableOn
    (fun x ↦ ((hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)).congr_deriv (by
      field_simp [show (1 : ℝ) + x ^ 2 ≠ 0 by positivity]; ring))
    (fun x ↦ by positivity) (by simp)
  have hhi : 0 ≤ t ^ 3 / 3 - (t - Real.arctan t) := hm
    (fun x ↦ x ^ 3 / 3 - (x - Real.arctan x)) (fun x ↦ x ^ 4 / (1 + x ^ 2))
    (((continuous_pow 3).div_const 3).sub (continuous_id.sub Real.continuous_arctan)).continuousOn
    (((differentiable_pow 3).div_const 3).sub
      (differentiable_id.sub Real.differentiable_arctan)).differentiableOn
    (fun x ↦ (((by simpa using (hasDerivAt_pow 3 x).div_const 3 :
        HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x)).sub
      ((hasDerivAt_id x).sub (Real.hasDerivAt_arctan x))).congr_deriv (by
      field_simp [show (1 : ℝ) + x ^ 2 ≠ 0 by positivity]; ring))
    (fun x ↦ by positivity) (by simp)
  have hdiff : 0 ≤ t ^ 2 - (Real.arctan t) ^ 2 := by
    have hmul := mul_nonneg hlo (add_nonneg ht (Real.arctan_nonneg.mpr ht))
    linarith [show (t - Real.arctan t) * (t + Real.arctan t) = t ^ 2 - (Real.arctan t) ^ 2 by ring]
  rw [abs_of_nonneg hdiff]
  calc t ^ 2 - (Real.arctan t) ^ 2 = (t - Real.arctan t) * (t + Real.arctan t) := by ring
    _ ≤ (t ^ 3 / 3) * (t + t) := by gcongr <;> linarith
    _ = (2 / 3 : ℝ) * t ^ 4 := by ring
    _ ≤ t ^ 4 := by linarith [pow_nonneg ht 4]

private lemma arccos_div_sqrt_eq_arctan {a r2 : ℝ} (ha : 0 < a) (hr2 : 0 ≤ r2) :
    Real.arccos (a / √(a ^ 2 + r2)) = Real.arctan (√r2 / a) := by
  have hsq : 1 + (√r2 / a) ^ 2 = (a ^ 2 + r2) / a ^ 2 := by
    rw [div_pow, Real.sq_sqrt hr2]; field_simp [ha.ne']
  have hcos : Real.cos (Real.arctan (√r2 / a)) = a / √(a ^ 2 + r2) := by
    rw [Real.cos_arctan, hsq, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le, one_div_div]
  rw [← hcos]
  exact Real.arccos_cos (Real.arctan_nonneg.mpr (by positivity))
    ((Real.arctan_lt_pi_div_two _).le.trans (half_le_self Real.pi_pos.le))

private lemma integral_sq_gaussianReal_zero_one : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar : Var[id; gaussianReal 0 1] = ((1 : ℝ≥0) : ℝ) := variance_id_gaussianReal
  rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hvar
  simp only [id_eq, integral_id_gaussianReal] at hvar; simpa using hvar

private def splitLift (m : ℕ) (p : ℝ × (Fin m → ℝ)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons p.1 p.2)

private lemma measurePreserving_splitLift (m : ℕ) :
    MeasurePreserving (splitLift m)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) := by
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hEq : splitLift m = (fun x ↦ WithLp.toLp 2 x) ∘ eSplit.symm := funext fun p ↦
    congrArg (WithLp.toLp 2)
      (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2).symm
  rw [hEq]
  exact MeasurePreserving.comp ⟨(PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
    (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0).symm

private lemma norm_sq_splitLift (m : ℕ) (p : ℝ × (Fin m → ℝ)) :
    ‖splitLift m p‖ ^ 2 = p.1 ^ 2 + ∑ i : Fin m, p.2 i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [splitLift, Fin.sum_univ_succ]

private def sphereArcSq (m : ℕ) (v : ℝ) (z : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  (Real.arccos ((1 + v * z.ofLp 0) / √((1 + v * z.ofLp 0) ^ 2 +
    v ^ 2 * ∑ i : Fin m, z.ofLp i.succ ^ 2))) ^ 2

private lemma measurable_sphereArcSq (m : ℕ) (v : ℝ) : Measurable (sphereArcSq m v) := by
  have hsum : Measurable fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ∑ i : Fin m, z.ofLp i.succ ^ 2 := Finset.measurable_sum Finset.univ fun i _ ↦
    ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)).measurable.pow_const 2
  have h0 : Measurable fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z.ofLp 0 :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
  exact (Real.measurable_arccos.comp ((measurable_const.add (measurable_const.mul h0)).div
    (Real.continuous_sqrt.measurable.comp (((measurable_const.add
      (measurable_const.mul h0)).pow_const 2).add (measurable_const.mul hsum))))).pow_const 2

private lemma integrable_sphereArcSq (m : ℕ) (v : ℝ) :
    Integrable (sphereArcSq m v) (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) :=
  Integrable.of_bound (measurable_sphereArcSq m v).aestronglyMeasurable (Real.pi ^ 2)
    (.of_forall fun z ↦ by
      rw [sphereArcSq, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.arccos_nonneg _) (Real.arccos_le_pi _) 2)

private lemma sphere_dist_sq_asymptotic (m : ℕ) :
    ∃ C : ℝ, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      |∫ z, sphereArcSq m v z ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) -
          (m : ℝ) * v ^ 2| ≤ C * v ^ 4 := by
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let P : Measure (ℝ × (Fin m → ℝ)) := (gaussianReal 0 1).prod ν
  let R₂ : (Fin m → ℝ) → ℝ := fun y ↦ ∑ i : Fin m, y i ^ 2
  let M : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    16 * (R₂ p.2) ^ 2 + 16 * p.1 ^ 2 * R₂ p.2 +
      16 * (Real.pi ^ 2 + R₂ p.2) * (p.1 ^ 4 + (R₂ p.2) ^ 2)
  have hmp_lift := measurePreserving_splitLift m
  have hlift6_base := integrable_norm_pow_stdGaussian (E := EuclideanSpace ℝ (Fin (m + 1))) 6
  have hlift6 : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ ‖splitLift m p‖ ^ 6) P :=
    (hmp_lift.integrable_comp hlift6_base.aestronglyMeasurable).mpr hlift6_base
  have hR_meas : Measurable R₂ :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  have hM_int : Integrable M P := by
    refine (((integrable_const (1 : ℝ)).add hlift6).const_mul (64 + 64 * Real.pi ^ 2)).mono'
      (by fun_prop : Measurable M).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hR_nn : 0 ≤ R₂ p.2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (by positivity)]
    have hu2 : p.1 ^ 2 ≤ ‖splitLift m p‖ ^ 2 := by linarith [norm_sq_splitLift m p, hR_nn]
    have hR2 : R₂ p.2 ≤ ‖splitLift m p‖ ^ 2 := by linarith [norm_sq_splitLift m p, sq_nonneg p.1]
    have h4 := norm_pow_le_one_add_pow_six (splitLift m p) (by norm_num : 4 ≤ 6)
    have hRsq : R₂ p.2 ^ 2 ≤ ‖splitLift m p‖ ^ 4 := by
      simpa [← pow_mul] using pow_le_pow_left₀ hR_nn hR2 2
    have hp4 : p.1 ^ 4 ≤ ‖splitLift m p‖ ^ 4 := by
      simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg p.1) hu2 2
    have hcross : p.1 ^ 2 * R₂ p.2 ≤ ‖splitLift m p‖ ^ 4 :=
      (mul_le_mul hu2 hR2 hR_nn (sq_nonneg _)).trans_eq (by ring)
    have hmid : 16 * (Real.pi ^ 2 + R₂ p.2) * (p.1 ^ 4 + R₂ p.2 ^ 2) ≤
        16 * (Real.pi ^ 2 + ‖splitLift m p‖ ^ 2) * (2 * ‖splitLift m p‖ ^ 4) := by gcongr; linarith
    have h32 : (32 + 32 * Real.pi ^ 2) * ‖splitLift m p‖ ^ 4 ≤
        (32 + 32 * Real.pi ^ 2) * (1 + ‖splitLift m p‖ ^ 6) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have hpos : 0 ≤ 32 + 32 * Real.pi ^ 2 * ‖splitLift m p‖ ^ 6 + 32 * Real.pi ^ 2 := by positivity
    calc M p ≤ 16 * ‖splitLift m p‖ ^ 4 + 16 * ‖splitLift m p‖ ^ 4 +
          16 * (Real.pi ^ 2 + ‖splitLift m p‖ ^ 2) * (2 * ‖splitLift m p‖ ^ 4) := by
          dsimp only [M]; linarith [hRsq, hcross, hmid]
      _ = (32 + 32 * Real.pi ^ 2) * ‖splitLift m p‖ ^ 4 + 32 * ‖splitLift m p‖ ^ 6 := by ring
      _ ≤ (64 + 64 * Real.pi ^ 2) * (1 + ‖splitLift m p‖ ^ 6) := by linarith
  refine ⟨∫ p, M p ∂P, fun v hv ↦ ?_⟩
  let f : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ sphereArcSq m v (splitLift m p)
  have hf_eq : ∀ p, f p =
      (Real.arccos ((1 + v * p.1) / √((1 + v * p.1) ^ 2 + v ^ 2 * R₂ p.2))) ^ 2 := fun p ↦ by
    simp [f, sphereArcSq, R₂, splitLift]
  let G : Set (ℝ × (Fin m → ℝ)) := {p | |v * p.1| ≤ 1 / 2 ∧ v ^ 2 * R₂ p.2 ≤ 1 / 4}
  let g_lin : ℝ × (Fin m → ℝ) → ℝ := G.indicator fun p ↦ -2 * v ^ 3 * p.1 * R₂ p.2
  have hf_int : Integrable f P := (hmp_lift.integrable_comp
    (integrable_sphereArcSq m v).aestronglyMeasurable).mpr (integrable_sphereArcSq m v)
  have hR_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ R₂ p.2) P :=
    ((integrable_const (1 : ℝ)).add hlift6).mono' (hR_meas.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p ↦ by
        have hR_nn : 0 ≤ R₂ p.2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [Real.norm_of_nonneg hR_nn]
        exact (show R₂ p.2 ≤ ‖splitLift m p‖ ^ 2 by
          linarith [norm_sq_splitLift m p, sq_nonneg p.1]).trans
          (norm_pow_le_one_add_pow_six (splitLift m p) (by norm_num)))
  have hR_eval : ∫ p : ℝ × (Fin m → ℝ), R₂ p.2 ∂P = (m : ℝ) := by
    have hprod : ∫ p : ℝ × (Fin m → ℝ), R₂ p.2 ∂P = ∫ y : Fin m → ℝ, R₂ y ∂ν := by
      simpa using integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) R₂ (μ := gaussianReal 0 1) (ν := ν)
    have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 2).integrable_norm_pow (by norm_num)).congr
        (.of_forall fun t ↦ by simp)
    have hi_int : ∀ i : Fin m, Integrable (fun y : Fin m → ℝ ↦ y i ^ 2) ν := fun i ↦
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i).integrable_comp
        hsq.aestronglyMeasurable).mpr hsq
    rw [hprod, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    have hi_val : ∀ i : Fin m, ∫ y : Fin m → ℝ, y i ^ 2 ∂ν = 1 := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
      have heq := integral_map (measurable_pi_apply i).aemeasurable
        (continuous_pow 2).measurable.aestronglyMeasurable (μ := ν)
      rw [hmp.map_eq, integral_sq_gaussianReal_zero_one] at heq; exact heq.symm
    simp [hi_val]
  have hG_meas : MeasurableSet G :=
    (measurableSet_le (continuous_abs.measurable.comp (measurable_const.mul measurable_fst))
      measurable_const).inter
      (measurableSet_le (measurable_const.mul (hR_meas.comp measurable_snd)) measurable_const)
  have hlin_int : Integrable g_lin P := by
    have hlin_meas : Measurable g_lin :=
      (measurable_const.mul measurable_fst |>.mul (hR_meas.comp measurable_snd)).indicator hG_meas
    refine (((integrable_const (1 : ℝ)).add hlift6).const_mul 4).mono'
      hlin_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    change ‖g_lin p‖ ≤ 4 * (1 + ‖splitLift m p‖ ^ 6)
    by_cases hp : p ∈ G
    · simp only [g_lin, Set.indicator_of_mem hp, Real.norm_eq_abs]
      have hR_nn : 0 ≤ R₂ p.2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hv_le := mul_le_mul_of_nonneg_right (pow_le_one₀ hv.1.le hv.2.le : v ^ 3 ≤ 1)
        (by positivity : 0 ≤ 2 * |p.1| * R₂ p.2)
      have h1 : |-2 * v ^ 3 * p.1 * R₂ p.2| ≤ 2 * |p.1| * R₂ p.2 := by
        rw [show -2 * v ^ 3 * p.1 * R₂ p.2 = -(2 * v ^ 3 * p.1 * R₂ p.2) by ring, abs_neg,
          abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (pow_nonneg hv.1.le 3), abs_of_nonneg hR_nn]; linarith
      have h2 : 2 * |p.1| * R₂ p.2 ≤ (1 + p.1 ^ 2) * R₂ p.2 :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (|p.1| - 1), sq_abs p.1]) hR_nn
      have hR2 : R₂ p.2 ≤ ‖splitLift m p‖ ^ 2 := by linarith [norm_sq_splitLift m p, sq_nonneg p.1]
      have hu2 : p.1 ^ 2 ≤ ‖splitLift m p‖ ^ 2 := by linarith [norm_sq_splitLift m p, hR_nn]
      have hn2 := norm_pow_le_one_add_pow_six (splitLift m p) (by norm_num : 2 ≤ 6)
      have hn4 := norm_pow_le_one_add_pow_six (splitLift m p) (by norm_num : 4 ≤ 6)
      calc |-2 * v ^ 3 * p.1 * R₂ p.2| ≤ (1 + p.1 ^ 2) * R₂ p.2 := h1.trans h2
        _ ≤ (1 + ‖splitLift m p‖ ^ 2) * ‖splitLift m p‖ ^ 2 :=
            mul_le_mul (by linarith) hR2 hR_nn (by positivity)
        _ = ‖splitLift m p‖ ^ 2 + ‖splitLift m p‖ ^ 4 := by ring
        _ ≤ 4 * (1 + ‖splitLift m p‖ ^ 6) := by
            linarith [pow_nonneg (norm_nonneg (splitLift m p)) 6]
    · simp only [g_lin, Set.indicator_of_notMem hp, norm_zero]; positivity
  have hlin_zero : ∫ p, g_lin p ∂P = 0 := by
    let refl : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ) := fun p ↦ (-p.1, p.2)
    have hrefl_cont : Continuous refl := (continuous_neg.comp continuous_fst).prodMk continuous_snd
    have hmp_refl : MeasurePreserving refl P P :=
      (⟨measurable_neg, by simp [gaussianReal_map_neg]⟩ :
        MeasurePreserving (fun u : ℝ ↦ -u) (gaussianReal 0 1) (gaussianReal 0 1)).prod (.id ν)
    have hG_refl : ∀ p, refl p ∈ G ↔ p ∈ G := fun p ↦ by simp [G, refl, abs_neg]
    have hg_refl : ∀ p, g_lin (refl p) = -g_lin p := fun p ↦ by
      by_cases hp : p ∈ G
      · simp only [g_lin, Set.indicator_of_mem hp, Set.indicator_of_mem ((hG_refl p).mpr hp),
          refl]; ring
      · simp [g_lin, Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt (hG_refl p).mp hp)]
    have hint_eq : ∫ p, g_lin (refl p) ∂P = ∫ p, g_lin p ∂P := by
      calc ∫ p, g_lin (refl p) ∂P = ∫ p, g_lin p ∂(Measure.map refl P) :=
            (integral_map hrefl_cont.aemeasurable (hmp_refl.map_eq.symm ▸
              hlin_int.aestronglyMeasurable)).symm
        _ = ∫ p, g_lin p ∂P := by rw [hmp_refl.map_eq]
    simp_rw [hg_refl, integral_neg] at hint_eq; linarith
  have herr_bound : ∀ p : ℝ × (Fin m → ℝ), |(f p - v ^ 2 * R₂ p.2) - g_lin p| ≤ v ^ 4 * M p := by
    intro p
    have hR_nn : 0 ≤ R₂ p.2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hv4 : 0 ≤ v ^ 4 := pow_nonneg hv.1.le 4
    by_cases hp : p ∈ G
    · have hvu_b := abs_le.mp hp.1
      let a : ℝ := 1 + v * p.1
      have ha_lo : 1 / 2 ≤ a := by linarith
      have ha_pos : 0 < a := by linarith
      let t : ℝ := √(v ^ 2 * R₂ p.2) / a
      have hf_t : f p = (Real.arctan t) ^ 2 := by
        rw [hf_eq p]; exact congrArg (· ^ 2)
          (arccos_div_sqrt_eq_arctan ha_pos (mul_nonneg (sq_nonneg v) hR_nn))
      have h_arc : |f p - t ^ 2| ≤ 16 * v ^ 4 * (R₂ p.2) ^ 2 := by
        rw [hf_t, abs_sub_comm]
        refine (sq_sub_arctan_sq_le (div_nonneg (Real.sqrt_nonneg _) ha_pos.le)).trans ?_
        have hsq : (√(v ^ 2 * R₂ p.2)) ^ 2 = v ^ 2 * R₂ p.2 :=
          Real.sq_sqrt (mul_nonneg (sq_nonneg v) hR_nn)
        have ha4 : (a ^ 4)⁻¹ ≤ 16 := (inv_le_iff_one_le_mul₀ (pow_pos ha_pos 4)).mpr
          (by linarith [pow_le_pow_left₀ (by positivity) ha_lo 4])
        have ht4 : t ^ 4 = v ^ 4 * (R₂ p.2) ^ 2 * (a ^ 4)⁻¹ := by
          rw [div_pow, show (√(v ^ 2 * R₂ p.2)) ^ 4 = ((√(v ^ 2 * R₂ p.2)) ^ 2) ^ 2 by ring,
            hsq, div_eq_mul_inv]; ring
        rw [ht4]; exact (mul_le_mul_of_nonneg_left ha4 (mul_nonneg hv4 (sq_nonneg _))).trans_eq
          (by ring)
      have ht_sq : t ^ 2 = v ^ 2 * R₂ p.2 / a ^ 2 := by
        rw [div_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg v) hR_nn)]
      have h_alg : t ^ 2 - v ^ 2 * R₂ p.2 - (-2 * v ^ 3 * p.1 * R₂ p.2) =
          v ^ 2 * R₂ p.2 * ((v * p.1) ^ 2 * (3 + 2 * (v * p.1))) / a ^ 2 := by
        rw [ht_sq]; field_simp [ha_pos.ne']; simp only [a]; ring
      have h_rem : |t ^ 2 - v ^ 2 * R₂ p.2 - (-2 * v ^ 3 * p.1 * R₂ p.2)| ≤
          16 * v ^ 4 * p.1 ^ 2 * R₂ p.2 := by
        rw [h_alg, abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v),
          abs_of_nonneg hR_nn, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg a),
          div_eq_mul_inv]
        have h32 : |3 + 2 * (v * p.1)| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        have ha2 : (a ^ 2)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ (sq_pos_of_pos ha_pos)).mpr
          (by linarith [pow_le_pow_left₀ (by positivity) ha_lo 2])
        calc v ^ 2 * R₂ p.2 * ((v * p.1) ^ 2 * |3 + 2 * (v * p.1)|) * (a ^ 2)⁻¹
            ≤ v ^ 2 * R₂ p.2 * ((v * p.1) ^ 2 * 4) * 4 := by gcongr
          _ = 16 * v ^ 4 * p.1 ^ 2 * R₂ p.2 := by ring
      have hsplit : (f p - v ^ 2 * R₂ p.2) - g_lin p =
          (f p - t ^ 2) + (t ^ 2 - v ^ 2 * R₂ p.2 - (-2 * v ^ 3 * p.1 * R₂ p.2)) := by
        simp only [g_lin, Set.indicator_of_mem hp]; ring
      rw [hsplit]
      have htail : 0 ≤ 16 * v ^ 4 * (Real.pi ^ 2 + R₂ p.2) * (p.1 ^ 4 + (R₂ p.2) ^ 2) := by
        positivity
      have hM_exp : v ^ 4 * M p = 16 * v ^ 4 * (R₂ p.2) ^ 2 + 16 * v ^ 4 * p.1 ^ 2 * R₂ p.2 +
          16 * v ^ 4 * (Real.pi ^ 2 + R₂ p.2) * (p.1 ^ 4 + (R₂ p.2) ^ 2) := by dsimp only [M]; ring
      rw [hM_exp]; exact (abs_add_le _ _).trans (by linarith)
    · have hnotin : 1 / 2 < |v * p.1| ∨ 1 / 4 < v ^ 2 * R₂ p.2 := by
        by_contra hnot; rw [not_or, not_lt, not_lt] at hnot; exact hp hnot
      have hbig : 1 ≤ 16 * v ^ 4 * (p.1 ^ 4 + (R₂ p.2) ^ 2) := by
        rcases hnotin with h1 | h2
        · have hp4 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 4 ≠ 0)
          have hsq : |v * p.1| ^ 4 = v ^ 4 * p.1 ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring
          linarith [hsq, mul_nonneg hv4 (sq_nonneg (R₂ p.2))]
        · have hp2 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num : 2 ≠ 0)
          have hsq : (v ^ 2 * R₂ p.2) ^ 2 = v ^ 4 * (R₂ p.2) ^ 2 := by ring
          linarith [hsq, mul_nonneg hv4 (pow_nonneg (sq_nonneg p.1) 2)]
      have hf_le : f p ≤ Real.pi ^ 2 := by
        rw [hf_eq p]; exact pow_le_pow_left₀ (Real.arccos_nonneg _) (Real.arccos_le_pi _) 2
      have hv_le1 : v ^ 2 * R₂ p.2 ≤ R₂ p.2 :=
        mul_le_of_le_one_left hR_nn (pow_le_one₀ hv.1.le hv.2.le)
      have h_abs : |(f p - v ^ 2 * R₂ p.2) - g_lin p| ≤ Real.pi ^ 2 + R₂ p.2 := by
        simp only [g_lin, Set.indicator_of_notMem hp, sub_zero]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by rw [hf_eq p]; exact sq_nonneg _),
          abs_of_nonneg (mul_nonneg (sq_nonneg v) hR_nn)]; linarith)
      have hhead : 0 ≤ v ^ 4 * (16 * (R₂ p.2) ^ 2 + 16 * p.1 ^ 2 * R₂ p.2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ Real.pi ^ 2 + R₂ p.2)
      have hM_exp : v ^ 4 * M p = v ^ 4 * (16 * (R₂ p.2) ^ 2 + 16 * p.1 ^ 2 * R₂ p.2) +
          (Real.pi ^ 2 + R₂ p.2) * (16 * v ^ 4 * (p.1 ^ 4 + (R₂ p.2) ^ 2)) := by
        dsimp only [M]; ring
      rw [hM_exp]; linarith
  have hdiff_int : Integrable (fun p ↦ (f p - v ^ 2 * R₂ p.2) - g_lin p) P :=
    (hf_int.sub (hR_int.const_mul (v ^ 2))).sub hlin_int
  have hsplit_cont : Continuous (splitLift m) := (PiLp.continuous_toLp 2 _).comp (continuous_pi
    fun i ↦ Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i)
  have h_eq_std : ∫ z, sphereArcSq m v z ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
      ∫ p, f p ∂P := by
    have hae : AEStronglyMeasurable (sphereArcSq m v) (Measure.map (splitLift m) P) :=
      hmp_lift.map_eq.symm ▸ (integrable_sphereArcSq m v).aestronglyMeasurable
    calc ∫ z, sphereArcSq m v z ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
        = ∫ z, sphereArcSq m v z ∂(Measure.map (splitLift m) P) := by rw [hmp_lift.map_eq]
      _ = ∫ p, f p ∂P := integral_map hsplit_cont.aemeasurable hae
  have h_eq_int : ∫ p, f p ∂P - (m : ℝ) * v ^ 2 = ∫ p, ((f p - v ^ 2 * R₂ p.2) - g_lin p) ∂P := by
    have h1 := integral_sub (hf_int.sub (hR_int.const_mul (v ^ 2))) hlin_int
    have h2 := integral_sub hf_int (hR_int.const_mul (v ^ 2))
    dsimp only [Pi.sub_apply] at h1 h2
    rw [h1, hlin_zero, sub_zero, h2, integral_const_mul, hR_eval]; ring
  rw [h_eq_std, h_eq_int]
  calc |∫ p, ((f p - v ^ 2 * R₂ p.2) - g_lin p) ∂P|
      ≤ ∫ p, |(f p - v ^ 2 * R₂ p.2) - g_lin p| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ p, v ^ 4 * M p ∂P := integral_mono hdiff_int.abs (hM_int.const_mul (v ^ 4)) herr_bound
    _ = (∫ p, M p ∂P) * v ^ 4 := by rw [integral_const_mul, mul_comm]

private lemma stiefel1_sphereDist_sq_ae_eq {m : ℕ}
    (μ : stiefel (EuclideanSpace ℝ (Fin (m + 1))) 1)
    {e₀ : EuclideanSpace ℝ (Fin (m + 1))} {L : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1))} (he₀ : e₀ = EuclideanSpace.single 0 (1 : ℝ))
    (hLμ : L (μ.1 0) = e₀) {v : ℝ} (hv : 0 < v)
    (J : EuclideanSpace ℝ (Fin (m + 1) × Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hJ : ∀ Z (i : Fin (m + 1)), (J Z).ofLp i = Z.ofLp (i, 0)) :
    (fun Z : EuclideanSpace ℝ (Fin (m + 1) × Fin 1) ↦
      ENNReal.ofReal (TauCeti.sphereDist
        (stiefelProj (EuclideanSpace ℝ (Fin (m + 1))) 1 0 μ)
        (stiefelProj (EuclideanSpace ℝ (Fin (m + 1))) 1 0
          (stiefelPolarOfMatrix μ (stiefelToMatrix μ + v • euclToMatrix (m + 1) 1 Z)))) ^ 2)
      =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin (m + 1) × Fin 1))]
      fun Z ↦ ENNReal.ofReal (sphereArcSq m v (L (J Z))) := by
  let Φ := J.trans L
  let Z₀ := Φ.symm ((-v⁻¹) • e₀)
  have hae_ne : ∀ᵐ Z ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1) × Fin 1)), Z ≠ Z₀ := by
    rw [ae_iff]; simpa [Set.compl_ofPred] using stdGaussian_singleton_eq_zero Z₀
  filter_upwards [hae_ne] with Z hZ
  have hΦZ : e₀ + v • Φ Z ≠ 0 := fun heq ↦ hZ (Φ.injective (by
    rw [show Φ Z = (-v⁻¹) • e₀ by rw [← one_smul ℝ (Φ Z), ← inv_mul_cancel₀ hv.ne', mul_smul,
      eq_neg_of_add_eq_zero_right heq, smul_neg, neg_smul], Φ.apply_symm_apply]))
  let w : EuclideanSpace ℝ (Fin (m + 1)) := μ.1 0 + v • J Z
  have hLw : L w = e₀ + v • Φ Z := by
    simp only [w, map_add, map_smul, hLμ, Φ, LinearIsometryEquiv.trans_apply]
  have hw_ne : w ≠ 0 := fun hw0 ↦ hΦZ (by rw [← hLw, hw0, map_zero])
  have hpol := stiefelPolarOfMatrix_one_col_eq μ hw_ne (A := stiefelToMatrix μ +
    v • euclToMatrix (m + 1) 1 Z) fun i ↦ by simp [w, hJ Z i]
  rw [TauCeti.sphereDist_def, hpol, coe_stiefelProj]
  have hdot : ⟪e₀, L w⟫ = 1 + v * (Φ Z).ofLp 0 := by
    rw [hLw, inner_add_right, real_inner_smul_right, he₀,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; simp
  have hnorm_sq : ‖L w‖ ^ 2 = (1 + v * (Φ Z).ofLp 0) ^ 2 +
      v ^ 2 * ∑ i : Fin m, (Φ Z).ofLp i.succ ^ 2 := by
    rw [hLw, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have h0 : ((e₀ + v • Φ Z).ofLp 0) ^ 2 = (1 + v * (Φ Z).ofLp 0) ^ 2 := by simp [he₀]
    have hs : ∑ i : Fin m, ((e₀ + v • Φ Z).ofLp i.succ) ^ 2 =
        v ^ 2 * ∑ i : Fin m, (Φ Z).ofLp i.succ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [he₀, PiLp.add_apply, PiLp.smul_apply, Fin.succ_ne_zero i]; ring
    rw [h0, hs]
  have hinner : ⟪μ.1 0, ‖w‖⁻¹ • w⟫ = (1 + v * (Φ Z).ofLp 0) / √((1 + v * (Φ Z).ofLp 0) ^ 2 +
      v ^ 2 * ∑ i : Fin m, (Φ Z).ofLp i.succ ^ 2) := by
    rw [← L.inner_map_map (μ.1 0) (‖w‖⁻¹ • w), hLμ, map_smul, ← L.norm_map w,
      real_inner_smul_right, hdot, inv_mul_eq_div, ← Real.sqrt_sq (norm_nonneg (L w)), hnorm_sq]
  rw [hinner, ← ENNReal.ofReal_pow (Real.arccos_nonneg _) 2]; rfl

/-- Validity of the small-variance intrinsic scalar variance conjecture for `k = 1` and every
`n ≥ 2`. Under the canonical metric, `St_{n,1}(ℝ)` is isometric to the round unit sphere
`S^{n-1}`, and the normalized expected squared distance satisfies `val(v) = v² + O(v⁴)`. -/
theorem smallVarianceForStiefelConjectureAt_one {n : ℕ} (hn : 2 ≤ n) :
    SmallVarianceForStiefelConjectureAt n 1 := by
  rw [smallVarianceForStiefelConjectureAt_def]
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    intro μ
    obtain ⟨C₀, hC₀⟩ := sphere_dist_sq_asymptotic m
    refine ⟨|C₀| / (m : ℝ), 1, zero_lt_one, fun v hv ↦ ?_⟩
    dsimp only
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hd_eq : ((1 * (m + 1) - (1 + 1).choose 2 : ℕ) : ℝ) = (m : ℝ) := by
      have hchoose : (1 + 1).choose 2 = 1 := by decide
      rw [hchoose, one_mul, Nat.add_sub_cancel]
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    have heStiefel_mem : (fun _ : Fin 1 ↦ e₀) ∈ stiefel (EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      rw [mem_stiefel_iff, orthonormal_iff_ite]
      intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [e₀, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (m + 1))).1 0]
    obtain ⟨L, hL⟩ := MulAction.exists_smul_eq
      (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
      μ ⟨fun _ ↦ e₀, heStiefel_mem⟩
    have hLμ : L (μ.1 0) = e₀ := by
      simpa using congrArg (fun x : stiefel (EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ x.1 0) hL
    let J : EuclideanSpace ℝ (Fin (m + 1) × Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodUnique (Fin (m + 1)) (Fin 1))
    let Φ := J.trans L
    let val : ℝ := (∫ z, sphereArcSq m v z ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) / (m : ℝ)
    refine ⟨val, ?_, ?_⟩
    · simp_rw [Manifold.riemannianEDist_stiefelCanonicalOne_eq_sphereDist
        (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) hm]
      have hae := stiefel1_sphereDist_sq_ae_eq μ rfl hLμ hv.1 J (fun _ _ ↦ rfl)
      have hlint : ∫⁻ Z, (ENNReal.ofReal ∘ sphereArcSq m v) (Φ Z)
            ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1) × Fin 1)) =
          ∫⁻ z, (ENNReal.ofReal ∘ sphereArcSq m v) z
            ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) := by
        rw [← stdGaussian_map Φ]
        exact (lintegral_map (ENNReal.continuous_ofReal.measurable.comp
          (measurable_sphereArcSq m v)) Φ.continuous.measurable).symm
      rw [lintegral_congr_ae hae]
      change ∫⁻ Z, (ENNReal.ofReal ∘ sphereArcSq m v) (Φ Z) ∂_ = _
      rw [hlint]
      change ∫⁻ z, ENNReal.ofReal (sphereArcSq m v z) ∂_ = _
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sphereArcSq m v)
        (.of_forall fun _ ↦ sq_nonneg _), hd_eq]
      congr 1; dsimp only [val]; field_simp [hm_pos.ne']
    · have hbound := hC₀ v hv
      rw [show val - v ^ 2 = (∫ z, sphereArcSq m v z ∂stdGaussian
          (EuclideanSpace ℝ (Fin (m + 1))) - (m : ℝ) * v ^ 2) / (m : ℝ) by
          dsimp only [val]; field_simp [hm_pos.ne'], abs_div, abs_of_pos hm_pos]
      calc |∫ z, sphereArcSq m v z ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) -
              (m : ℝ) * v ^ 2| / (m : ℝ)
          ≤ (C₀ * v ^ 4) / (m : ℝ) := div_le_div_of_nonneg_right hbound hm_pos.le
        _ ≤ (|C₀| * v ^ 4) / (m : ℝ) := by gcongr; exact le_abs_self C₀
        _ ≤ (|C₀| / (m : ℝ)) * (1 * v ^ 3) := by
            rw [show (|C₀| * v ^ 4) / (m : ℝ) = (|C₀| / (m : ℝ)) * (v * v ^ 3) by ring]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv.2.le
              (pow_nonneg hv.1.le 3)) (div_nonneg (abs_nonneg C₀) hm_pos.le)
        _ = (|C₀| / (m : ℝ)) * v ^ 3 := by ring

end RankOne

/-! ### Section 2: Disconnectedness Counterexample at `(n, k) = (2, 2)` -/

section CounterexampleTwoTwo

open scoped MatrixOrder

private lemma continuous_stiefelToMatrix {n k : ℕ} :
    Continuous (stiefelToMatrix (n := n) (k := k)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [stiefelToMatrix_apply]
  exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
    ((continuous_apply j).comp continuous_subtype_val)

private lemma det_stiefelToMatrix_sq_eq_one {n : ℕ} (x : stiefel (EuclideanSpace ℝ (Fin n)) n) :
    (stiefelToMatrix x).det ^ 2 = 1 := by
  have hmul : (stiefelToMatrix x)ᵀ * stiefelToMatrix x = 1 := Matrix.isOrthonormalCols_iff.mp
    (Matrix.mem_stiefelMatrixSet_iff.mp (stiefelToMatrix_mem_stiefelMatrixSet x))
  calc (stiefelToMatrix x).det ^ 2 = (stiefelToMatrix x)ᵀ.det * (stiefelToMatrix x).det := by
        rw [Matrix.det_transpose, sq]
    _ = ((stiefelToMatrix x)ᵀ * stiefelToMatrix x).det := (Matrix.det_mul _ _).symm
    _ = 1 := by rw [hmul, Matrix.det_one]

private lemma det_stiefelToMatrix_eq_of_riemannianEDist_lt_top {n : ℕ}
    {x y : WithMetric (Manifold.stiefelCanonicalMetric (EuclideanSpace ℝ (Fin n)) n)}
    (h : Manifold.riemannianEDist
        𝓘(ℝ, Fin (n * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n + 1).choose 2) → ℝ) x y < ⊤) :
    (stiefelToMatrix x.ofWithMetric).det = (stiefelToMatrix y.ofWithMetric).det := by
  obtain ⟨γ⟩ := TauCeti.Manifold.joined_of_riemannianEDist_lt_top h
  let f : unitInterval → ℝ := fun t ↦ (stiefelToMatrix (γ t).ofWithMetric).det
  have hf : Continuous f := (continuous_stiefelToMatrix.comp
    (TauCeti.WithMetric.continuous_ofWithMetric.comp γ.continuous)).matrix_det
  have hne : ∀ t : unitInterval, f t ≠ 0 := fun t ht ↦ by
    have hsq := det_stiefelToMatrix_sq_eq_one (γ t).ofWithMetric
    change (f t) ^ 2 = 1 at hsq; rw [ht, zero_pow two_ne_zero] at hsq; exact zero_ne_one hsq
  have hf0 : f 0 = (stiefelToMatrix x.ofWithMetric).det := by simp [f, γ.source]
  have hf1 : f 1 = (stiefelToMatrix y.ofWithMetric).det := by simp [f, γ.target]
  have h01 := sq_eq_one_iff.mp (hf0 ▸ det_stiefelToMatrix_sq_eq_one x.ofWithMetric)
  have h11 := sq_eq_one_iff.mp (hf1 ▸ det_stiefelToMatrix_sq_eq_one y.ofWithMetric)
  rw [← hf0, ← hf1]
  rcases h01 with h0 | h0 <;> rcases h11 with h1 | h1
  · exact h0.trans h1.symm
  · exfalso; obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) (0 : unitInterval) hf
      (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) by rw [h0, h1]; norm_num); exact hne t ht
  · exfalso; obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) (1 : unitInterval) hf
      (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) by rw [h0, h1]; norm_num); exact hne t ht
  · exact h0.trans h1.symm

private lemma riemannianEDist_two_two_eq_top_of_det_neg
    (μ : stiefel (EuclideanSpace ℝ (Fin 2)) 2) (hμdet : (stiefelToMatrix μ).det = 1)
    {v : ℝ} {Z : EuclideanSpace ℝ (Fin 2 × Fin 2)}
    (hZ : (stiefelToMatrix μ + v • euclToMatrix 2 2 Z).det < 0) :
    Manifold.riemannianEDist
        𝓘(ℝ, Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin 2)) - (2 + 1).choose 2) → ℝ)
        (TauCeti.WithMetric.toWithMetric
          (Manifold.stiefelCanonicalMetric (EuclideanSpace ℝ (Fin 2)) 2) μ)
        (TauCeti.WithMetric.toWithMetric
          (Manifold.stiefelCanonicalMetric (EuclideanSpace ℝ (Fin 2)) 2)
          (stiefelPolarOfMatrix μ (stiefelToMatrix μ + v • euclToMatrix 2 2 Z))) = ⊤ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := stiefelToMatrix μ + v • euclToMatrix 2 2 Z
  have hAunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hZ.ne.isUnit
  have hP_stiefel : Matrix.stiefelPolarFactor A ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
    rw [stiefelPolarFactor_eq_polarFactor, Matrix.mem_stiefelMatrixSet_iff,
      Matrix.isOrthonormalCols_iff]
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using
      PaperLib.Matrix.polarFactor_mem_unitaryGroup_of_isUnit hAunit
  have hsqrt_nn : 0 ≤ (CFC.sqrt (Aᵀ * A)).det := by
    have hpsd : (Aᵀ * A).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A
    rw [hpsd.det_sqrt, RCLike.sqrt_real]; exact Real.sqrt_nonneg _
  have hmul_det : (PaperLib.Matrix.polarFactor A).det * (CFC.sqrt (Aᵀ * A)).det = A.det := by
    rw [← Matrix.det_mul, PaperLib.Matrix.polarFactor_mul_sqrt_transpose_mul_self A]
  have hPdet_neg : (PaperLib.Matrix.polarFactor A).det < 0 := by
    by_contra hge; exact absurd (hmul_det ▸ mul_nonneg (not_lt.mp hge) hsqrt_nn) (not_le_of_gt hZ)
  have hdet_ne : (stiefelToMatrix μ).det ≠ (stiefelToMatrix (stiefelPolarOfMatrix μ A)).det := by
    rw [stiefelPolarOfMatrix_eq_matrixToStiefel μ hP_stiefel, stiefelToMatrix_matrixToStiefel,
      stiefelPolarFactor_eq_polarFactor, hμdet]
    exact ne_of_gt (lt_trans hPdet_neg zero_lt_one)
  by_contra hne_top
  have hdet_eq := det_stiefelToMatrix_eq_of_riemannianEDist_lt_top (lt_top_iff_ne_top.mpr hne_top)
  rw [TauCeti.WithMetric.ofWithMetric_toWithMetric,
    TauCeti.WithMetric.ofWithMetric_toWithMetric] at hdet_eq
  exact hdet_ne hdet_eq

/-- Failure of the small-variance intrinsic scalar variance conjecture at `(n, k) = (2, 2)`.
Because `St_{2,2}(ℝ) = O(2)` has two connected components separated by `det = ±1` while the
Gaussian matrix perturbation `I₂ + v Z` enters `{det < 0}` with positive probability, the
canonical Riemannian distance equals `⊤` on a set of positive measure. -/
theorem not_smallVarianceForStiefelConjectureAt_two_two :
    ¬ SmallVarianceForStiefelConjectureAt 2 2 := by
  intro hconj
  rw [smallVarianceForStiefelConjectureAt_def] at hconj
  let μ : stiefel (EuclideanSpace ℝ (Fin 2)) 2 := matrixToStiefel
    (Matrix.mem_stiefelMatrixSet_iff.mpr (Matrix.isOrthonormalCols_one (n := Fin 2) (R := ℝ)))
  have hμdet : (stiefelToMatrix μ).det = 1 := by
    dsimp only [μ]; rw [stiefelToMatrix_matrixToStiefel, Matrix.det_one]
  obtain ⟨C, δ, hδ, hspec⟩ := hconj μ
  let v : ℝ := δ / 2
  have hv_pos : 0 < v := half_pos hδ
  obtain ⟨val, hval, -⟩ := hspec v ⟨hv_pos, half_lt_self hδ⟩
  let S : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
    {Z | (stiefelToMatrix μ + v • euclToMatrix 2 2 Z).det < 0}
  have hS_open : IsOpen S := by
    have hcont : Continuous fun Z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
        stiefelToMatrix μ + v • euclToMatrix 2 2 Z := by
      refine continuous_matrix fun i j ↦ continuous_const.add (continuous_const.mul ?_)
      simp_rw [euclToMatrix_apply]; exact (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)
    exact isOpen_lt hcont.matrix_det continuous_const
  have hS_ne : S.Nonempty := by
    let Z₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p = (0, 0) then -2 / v else 0
    refine ⟨Z₀, ?_⟩
    change (stiefelToMatrix μ + v • euclToMatrix 2 2 Z₀).det < 0
    have hmat : stiefelToMatrix μ + v • euclToMatrix 2 2 Z₀ =
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 1 := by
      rw [show stiefelToMatrix μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) from
        stiefelToMatrix_matrixToStiefel _]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀]; field_simp [hv_pos.ne']; ring
    rw [hmat, Matrix.det_diagonal]; norm_num [Fin.prod_univ_two]
  have hS_pos : 0 < stdGaussian (EuclideanSpace ℝ (Fin 2 × Fin 2)) S :=
    stdGaussian_pos_of_isOpen_nonempty hS_open hS_ne
  have h_top_le : ⊤ ≤
      ∫⁻ Z : EuclideanSpace ℝ (Fin 2 × Fin 2),
        Manifold.riemannianEDist
            𝓘(ℝ, Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin 2)) - (2 + 1).choose 2) → ℝ)
            (TauCeti.WithMetric.toWithMetric
              (Manifold.stiefelCanonicalMetric (EuclideanSpace ℝ (Fin 2)) 2) μ)
            (TauCeti.WithMetric.toWithMetric
              (Manifold.stiefelCanonicalMetric (EuclideanSpace ℝ (Fin 2)) 2)
              (stiefelPolarOfMatrix μ (stiefelToMatrix μ + v • euclToMatrix 2 2 Z))) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2 × Fin 2)) := by
    refine le_trans ?_ (setLIntegral_le_lintegral S _)
    calc (⊤ : ℝ≥0∞) = ⊤ * stdGaussian (EuclideanSpace ℝ (Fin 2 × Fin 2)) S :=
          (ENNReal.top_mul hS_pos.ne').symm
      _ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂stdGaussian (EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
          (setLIntegral_const S ⊤).symm
      _ ≤ _ := setLIntegral_mono' hS_open.measurableSet fun Z hZ ↦ by
          rw [riemannianEDist_two_two_eq_top_of_det_neg μ hμdet hZ, ENNReal.top_pow (by norm_num)]
  rw [hval] at h_top_le
  exact not_lt_of_ge h_top_le ENNReal.ofReal_lt_top

end CounterexampleTwoTwo

/-! ### Section 3: Compactness & Canonical-Metric Counterexample at `(n, k) = (3, 2)` -/

section CounterexampleThreeTwo

open scoped MatrixOrder

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

private abbrev E₃₂ := EuclideanSpace ℝ (Fin 3 × Fin 2)

private def refMat32 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private lemma refMat32_mem : refMat32 ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [refMat32, Matrix.mul_apply, Fin.sum_univ_three]

private def μ₀32 : stiefel E₃ 2 := matrixToStiefel refMat32_mem

private def pertMat32 (H : E₃₂) : Matrix (Fin 3) (Fin 2) ℝ := refMat32 + euclToMatrix 3 2 H

private def gramMat32 (H : E₃₂) : Matrix (Fin 2) (Fin 2) ℝ := (pertMat32 H)ᵀ * pertMat32 H

private def gramInvSqrt32 (H : E₃₂) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.posSemidefRpow (-1 / 2) (gramMat32 H)

private def polarMat32 (H : E₃₂) : Matrix (Fin 3) (Fin 2) ℝ := pertMat32 H * gramInvSqrt32 H

private def polarFrame32 (H : E₃₂) : Fin 2 → E₃ := fun j ↦ WithLp.toLp 2 ((polarMat32 H).col j)

private lemma exists_stiefel32_diam : ∃ D : ℝ, 0 ≤ D ∧
    ∀ x y : stiefel E₃ 2,
      Manifold.riemannianEDist 𝓘(ℝ, Fin (2 * finrank ℝ E₃ - (2 + 1).choose 2) → ℝ)
        (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2) x)
        (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2) y) ≤
        ENNReal.ofReal D := by
  let WM := WithMetric (Manifold.stiefelCanonicalMetric E₃ 2)
  let : T3Space WM := (TauCeti.WithMetric.homeomorph _).symm.t3Space
  let e := TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup.symm.trans
    (TauCeti.WithMetric.homeomorph (Manifold.stiefelCanonicalMetric E₃ 2)).symm
  have : PreconnectedSpace WM :=
    ⟨by rw [← e.range_eq_univ]; exact isPreconnected_range e.continuous⟩
  let : MetricSpace WM :=
    TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin (2 * finrank ℝ E₃ - (2 + 1).choose 2) → ℝ) WM
  have : IsRiemannianManifold 𝓘(ℝ, Fin (2 * finrank ℝ E₃ - (2 + 1).choose 2) → ℝ) WM :=
    ⟨fun _ _ ↦ rfl⟩
  obtain ⟨D, hD⟩ :=
    Metric.isBounded_iff.mp (isCompact_univ : IsCompact (Set.univ : Set WM)).isBounded
  refine ⟨max D 0, le_max_right _ _, fun x y ↦ ?_⟩
  let x' := TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2) x
  let y' := TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2) y
  rw [← ENNReal.ofReal_toReal (Manifold.riemannianEDist_ne_top _ x' y'),
    ← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist _ x' y']
  exact ENNReal.ofReal_le_ofReal ((hD (mem_univ x') (mem_univ y')).trans (le_max_left _ _))

private lemma gramMat32_posDef {H : E₃₂} (hH : H ∈ Metric.ball (0 : E₃₂) (1 / 2)) :
    (gramMat32 H).PosDef := by
  have hherm : (gramMat32 H).IsHermitian := by
    simpa [gramMat32, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (pertMat32 H)).isHermitian
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x hx ↦ ?_⟩
  rw [star_trivial]
  have hquad : x ⬝ᵥ (gramMat32 H *ᵥ x) = ∑ i : Fin 3, (pertMat32 H *ᵥ x) i ^ 2 := by
    dsimp only [gramMat32]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  rw [hquad]
  have hnorm_lt : ‖H‖ ^ 2 < 1 / 4 := by
    rw [mem_ball_zero_iff] at hH
    calc ‖H‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := pow_lt_pow_left₀ hH (norm_nonneg H) two_ne_zero
      _ = 1 / 4 := by norm_num
  have hHx : ∑ i : Fin 3, ((euclToMatrix 3 2 H) *ᵥ x) i ^ 2 ≤ ‖H‖ ^ 2 * ∑ j : Fin 2, x j ^ 2 := by
    have hcs : ∀ i : Fin 3, ((euclToMatrix 3 2 H) *ᵥ x) i ^ 2 ≤
        (∑ j : Fin 2, H.ofLp (i, j) ^ 2) * ∑ j : Fin 2, x j ^ 2 := fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ H.ofLp (i, j)) x
    calc ∑ i : Fin 3, ((euclToMatrix 3 2 H) *ᵥ x) i ^ 2
        ≤ ∑ i : Fin 3, (∑ j : Fin 2, H.ofLp (i, j) ^ 2) * ∑ j : Fin 2, x j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcs i
      _ = (∑ i : Fin 3, ∑ j : Fin 2, H.ofLp (i, j) ^ 2) * ∑ j : Fin 2, x j ^ 2 :=
          (Finset.sum_mul _ _ _).symm
      _ = ‖H‖ ^ 2 * ∑ j : Fin 2, x j ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  have hx_pos : 0 < ∑ j : Fin 2, x j ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg (x k)) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  by_contra hle
  have h0 : ∀ i : Fin 3, (pertMat32 H *ᵥ x) i = 0 := fun i ↦ sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (not_lt.mp hle))
    (sq_nonneg _))
  have href : ∑ i : Fin 3, (refMat32 *ᵥ x) i ^ 2 = ∑ j : Fin 2, x j ^ 2 := by
    simp [refMat32, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  have heq : ∑ i : Fin 3, (refMat32 *ᵥ x) i ^ 2 =
      ∑ i : Fin 3, ((euclToMatrix 3 2 H) *ᵥ x) i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := h0 i; simp only [pertMat32, Matrix.add_mulVec, Pi.add_apply] at hi
    rw [eq_neg_of_add_eq_zero_left hi, neg_sq]
  have hlt : ‖H‖ ^ 2 * ∑ j : Fin 2, x j ^ 2 < ∑ j : Fin 2, x j ^ 2 :=
    (mul_lt_iff_lt_one_left hx_pos).mpr (by linarith)
  linarith

private lemma polarMat32_mem {H : E₃₂} (hH : H ∈ Metric.ball (0 : E₃₂) (1 / 2)) :
    polarMat32 H ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
  have hG_pd := gramMat32_posDef hH
  have hG_psd := hG_pd.posSemidef
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  calc (polarMat32 H)ᵀ * polarMat32 H
      = (gramInvSqrt32 H)ᵀ * ((pertMat32 H)ᵀ * pertMat32 H) * gramInvSqrt32 H := by
        simp only [polarMat32, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = gramInvSqrt32 H * gramMat32 H * gramInvSqrt32 H := by
        dsimp only [gramInvSqrt32, gramMat32]
        rw [(Matrix.isSymm_posSemidefRpow (-1 / 2) _).eq]
    _ = Matrix.posSemidefRpow (-1 / 2) (gramMat32 H) * Matrix.posSemidefRpow 1 (gramMat32 H) *
        Matrix.posSemidefRpow (-1 / 2) (gramMat32 H) := by
        rw [Matrix.posSemidefRpow_one hG_psd.isHermitian]; rfl
    _ = Matrix.posSemidefRpow 0 (gramMat32 H) := by
        rw [Matrix.posSemidefRpow_mul_posSemidefRpow hG_psd,
          Matrix.posSemidefRpow_mul_posSemidefRpow hG_psd]; norm_num
    _ = 1 := Matrix.posSemidefRpow_zero_of_posDef hG_pd

private lemma stiefelPolarOfMatrix_pertMat32 {H : E₃₂} (hH : H ∈ Metric.ball (0 : E₃₂) (1 / 2)) :
    stiefelPolarOfMatrix μ₀32 (pertMat32 H) = matrixToStiefel (polarMat32_mem hH) := by
  have hG_pd := gramMat32_posDef hH
  have hG_psd := hG_pd.posSemidef
  have hsqrt : CFC.sqrt ((pertMat32 H)ᴴ * pertMat32 H) =
      Matrix.posSemidefRpow (1 / 2) (gramMat32 H) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    refine CFC.sqrt_unique ?_ (Matrix.posSemidefRpow_posSemidef hG_psd (1 / 2)).nonneg
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hG_psd, add_halves,
      Matrix.posSemidefRpow_one hG_psd.isHermitian]; rfl
  have hpf : polarMat32 H = PaperLib.Matrix.polarFactor (pertMat32 H) := by
    refine PaperLib.Matrix.eq_polarFactor ?_ fun x hx ↦ ?_
    · rw [hsqrt, polarMat32, Matrix.mul_assoc, gramInvSqrt32,
        Matrix.posSemidefRpow_mul_posSemidefRpow hG_psd,
        show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        Matrix.posSemidefRpow_zero_of_posDef hG_pd, Matrix.mul_one]
    · have hGx : gramMat32 H *ᵥ x = 0 := by
        simp only [gramMat32, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
      have hx0 : x = 0 := by
        by_contra hne
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hG_pd).2 hne
        rw [star_trivial, hGx, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
      simp [hx0]
  have hmem : Matrix.stiefelPolarFactor (pertMat32 H) ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) :=
    by rw [stiefelPolarFactor_eq_polarFactor, ← hpf]; exact polarMat32_mem hH
  rw [stiefelPolarOfMatrix_eq_matrixToStiefel μ₀32 hmem]
  ext1; funext j; ext i
  rw [← stiefelToMatrix_apply, stiefelToMatrix_matrixToStiefel, ← stiefelToMatrix_apply,
    stiefelToMatrix_matrixToStiefel, stiefelPolarFactor_eq_polarFactor, hpf]

private lemma contDiff_pertMat32 (i : Fin 3) (j : Fin 2) :
    ContDiff ℝ ∞ (fun H : E₃₂ ↦ pertMat32 H i j) := by
  have heq : (fun H : E₃₂ ↦ pertMat32 H i j) =
      fun H ↦ refMat32 i j + (innerSL ℝ (EuclideanSpace.single (i, j) (1 : ℝ))) H := by
    ext H; simp [pertMat32, euclToMatrix_apply]
  rw [heq]
  exact contDiff_const.add (innerSL ℝ _).contDiff

private lemma contDiffOn_gramInvSqrt32 :
    ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun H : E₃₂ ↦ gramInvSqrt32 H i j)
      (Metric.ball (0 : E₃₂) (1 / 2)) := by
  have hG : ∀ i j, ContDiffOn ℝ ∞ (fun H : E₃₂ ↦ gramMat32 H i j) (Metric.ball 0 (1 / 2)) :=
    fun i j ↦ by
      simp only [gramMat32, Matrix.mul_apply, Matrix.transpose_apply]
      exact ContDiffOn.sum fun k _ ↦
        (contDiff_pertMat32 k i).contDiffOn.mul (contDiff_pertMat32 k j).contDiffOn
  exact fun i j ↦ Matrix.contDiffOn_posSemidefRpow_apply_of_posDef (-1 / 2) hG
    (fun H hH ↦ gramMat32_posDef hH) i j

private lemma contDiffOn_polarFrame32 :
    ContDiffOn ℝ ∞ polarFrame32 (Metric.ball (0 : E₃₂) (1 / 2)) := by
  have hpmat : ∀ i j, ContDiffOn ℝ ∞ (fun H : E₃₂ ↦ polarMat32 H i j) (Metric.ball 0 (1 / 2)) :=
    fun i j ↦ by
      simp only [polarMat32, Matrix.mul_apply]
      exact ContDiffOn.sum fun k _ ↦
        (contDiff_pertMat32 i k).contDiffOn.mul (contDiffOn_gramInvSqrt32 k j)
  refine contDiffOn_pi.mpr fun j ↦ ?_
  have heq : (fun H : E₃₂ ↦ polarFrame32 H j) =
      fun H ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ polarMat32 H i j := rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ hpmat i j)

private lemma pertMat32_zero : pertMat32 0 = refMat32 := by
  ext a b; simp [pertMat32]

private lemma gramMat32_zero : gramMat32 0 = 1 := by
  rw [gramMat32, pertMat32_zero]
  exact Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp refMat32_mem)

private lemma gramInvSqrt32_zero : gramInvSqrt32 0 = 1 := by
  simp [gramInvSqrt32, gramMat32_zero]

private lemma fderiv_polarFrame32_zero (Z : E₃₂) (i : Fin 3) (j : Fin 2) :
    ((fderiv ℝ polarFrame32 0 Z j).ofLp i) = euclToMatrix 3 2 Z i j - (1 / 2 : ℝ) *
      (refMat32 * (refMat32ᵀ * euclToMatrix 3 2 Z + (euclToMatrix 3 2 Z)ᵀ * refMat32)) i j := by
  let Δ := euclToMatrix 3 2 Z
  let dG : Matrix (Fin 2) (Fin 2) ℝ := refMat32ᵀ * Δ + Δᵀ * refMat32
  have hS_diff : ∀ a b : Fin 2, DifferentiableAt ℝ (fun t : ℝ ↦ gramInvSqrt32 (t • Z) a b) 0 :=
    fun a b ↦ by
      have hf : DifferentiableAt ℝ (fun H ↦ gramInvSqrt32 H a b) ((0 : ℝ) • Z) := by
        rw [zero_smul]
        exact ((contDiffOn_gramInvSqrt32 a b).contDiffAt
          (Metric.isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).differentiableAt
          (by simp)
      have hg : DifferentiableAt ℝ (fun t : ℝ ↦ t • Z) 0 :=
        ((differentiable_id : Differentiable ℝ (fun t : ℝ ↦ t)).smul_const Z).differentiableAt
      exact DifferentiableAt.comp (0 : ℝ) hf hg
  let dS : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun a b ↦ deriv (fun t : ℝ ↦ gramInvSqrt32 (t • Z) a b) 0
  have hdS_eq : ∀ a b, dS a b = -(1 / 2 : ℝ) * dG a b := fun a b ↦ by
    have hprod_ev : (fun t : ℝ ↦ (gramInvSqrt32 (t • Z) * gramInvSqrt32 (t • Z) *
        gramMat32 (t • Z)) a b) =ᶠ[𝓝 0] fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < 1 / (2 * (‖Z‖ + 1)) by positivity)]
        with t ht
      have htZ : t • Z ∈ Metric.ball (0 : E₃₂) (1 / 2) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        have hlt : |t| < 1 / (2 * (‖Z‖ + 1)) := by simpa [Real.dist_eq] using ht
        calc |t| * ‖Z‖ ≤ |t| * (‖Z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
          _ < (1 / (2 * (‖Z‖ + 1))) * (‖Z‖ + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
          _ = 1 / 2 := by field_simp
      have hGpd := gramMat32_posDef htZ
      have hGpsd := hGpd.posSemidef
      have hSSG : gramInvSqrt32 (t • Z) * gramInvSqrt32 (t • Z) * gramMat32 (t • Z) = 1 := by
        calc gramInvSqrt32 (t • Z) * gramInvSqrt32 (t • Z) * gramMat32 (t • Z)
            = Matrix.posSemidefRpow (-1 / 2) (gramMat32 (t • Z)) *
              Matrix.posSemidefRpow (-1 / 2) (gramMat32 (t • Z)) *
              Matrix.posSemidefRpow 1 (gramMat32 (t • Z)) := by
              rw [Matrix.posSemidefRpow_one hGpsd.isHermitian]; rfl
          _ = Matrix.posSemidefRpow 0 (gramMat32 (t • Z)) := by
              rw [Matrix.posSemidefRpow_mul_posSemidefRpow hGpsd,
                Matrix.posSemidefRpow_mul_posSemidefRpow hGpsd]; norm_num
          _ = 1 := Matrix.posSemidefRpow_zero_of_posDef hGpd
      rw [hSSG]
    have hG_deriv : ∀ c d, HasDerivAt (fun t : ℝ ↦ gramMat32 (t • Z) c d) (dG c d) 0 := fun c d ↦ by
      have h1 : (refMat32ᵀ * refMat32) c d = (1 : Matrix (Fin 2) (Fin 2) ℝ) c d := by
        rw [← gramMat32_zero, gramMat32, pertMat32_zero]
      have hpoly : (fun t : ℝ ↦ gramMat32 (t • Z) c d) = fun t : ℝ ↦
          (1 : Matrix (Fin 2) (Fin 2) ℝ) c d + t * dG c d + t ^ 2 * (Δᵀ * Δ) c d := by
        funext t
        have heucl_smul : euclToMatrix 3 2 (t • Z) = t • Δ := by ext r c; simp [Δ]
        simp only [gramMat32, pertMat32, heucl_smul, Matrix.transpose_add, Matrix.add_mul,
          Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dG]
        rw [h1]; ring
      rw [hpoly]
      have hd1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (dG c d)).const_add
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) c d)
      have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((Δᵀ * Δ) c d)
      exact (hd1.fun_add hd2).congr_deriv (by ring)
    have hsum_deriv : HasDerivAt (fun t : ℝ ↦ (gramInvSqrt32 (t • Z) * gramInvSqrt32 (t • Z) *
        gramMat32 (t • Z)) a b) (dS a b + dS a b + dG a b) 0 := by
      have hterm : ∀ k l : Fin 2, HasDerivAt (fun t : ℝ ↦
          gramInvSqrt32 (t • Z) a k * gramInvSqrt32 (t • Z) k l * gramMat32 (t • Z) l b)
          ((dS a k * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l +
            (1 : Matrix (Fin 2) (Fin 2) ℝ) a k * dS k l) * (1 : Matrix (Fin 2) (Fin 2) ℝ) l b +
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) a k * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l) * dG l b) 0 :=
        fun k l ↦ by
          have hk1 := (hS_diff a k).hasDerivAt
          have hk2 := (hS_diff k l).hasDerivAt
          simpa [dS, zero_smul, gramInvSqrt32_zero, gramMat32_zero] using
            (hk1.fun_mul hk2).fun_mul (hG_deriv l b)
      have hk_deriv : ∀ k : Fin 2, HasDerivAt (fun t : ℝ ↦ ∑ l : Fin 2,
          gramInvSqrt32 (t • Z) a k * gramInvSqrt32 (t • Z) k l * gramMat32 (t • Z) l b)
          (∑ l : Fin 2, ((dS a k * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l +
            (1 : Matrix (Fin 2) (Fin 2) ℝ) a k * dS k l) * (1 : Matrix (Fin 2) (Fin 2) ℝ) l b +
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) a k * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l) * dG l b))
          0 :=
        fun k ↦ HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm k l
      have hs : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin 2, ∑ l : Fin 2,
          gramInvSqrt32 (t • Z) a k * gramInvSqrt32 (t • Z) k l * gramMat32 (t • Z) l b)
          (∑ k : Fin 2, ∑ l : Fin 2, ((dS a k * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l +
            (1 : Matrix (Fin 2) (Fin 2) ℝ) a k * dS k l) * (1 : Matrix (Fin 2) (Fin 2) ℝ) l b +
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) a k * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l) * dG l b))
          0 :=
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hk_deriv k
      have hsimp : (∑ k : Fin 2, ∑ l : Fin 2, ((dS a k * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) a k * dS k l) * (1 : Matrix (Fin 2) (Fin 2) ℝ) l b +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) a k * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l * dG l b)) =
          dS a b + dS a b + dG a b := by
        fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, Matrix.one_apply] <;> ring
      exact (hs.congr_of_eventuallyEq (.of_forall fun t ↦ by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring)).congr_deriv hsimp
    have h_const_d : HasDerivAt (fun t : ℝ ↦ (gramInvSqrt32 (t • Z) * gramInvSqrt32 (t • Z) *
        gramMat32 (t • Z)) a b) 0 0 :=
      (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b)).congr_of_eventuallyEq
        hprod_ev
    have h0 := h_const_d.unique hsum_deriv
    linarith
  have hpol_deriv : HasDerivAt (fun t : ℝ ↦ polarMat32 (t • Z) i j)
      (Δ i j + ∑ k : Fin 2, refMat32 i k * dS k j) 0 := by
    have hpert_d : ∀ k, HasDerivAt (fun t : ℝ ↦ pertMat32 (t • Z) i k) (Δ i k) 0 := fun k ↦ by
      have hlin : (fun t : ℝ ↦ pertMat32 (t • Z) i k) = fun t : ℝ ↦ refMat32 i k + t * Δ i k :=
        funext fun t ↦ by simp [pertMat32, Δ]
      rw [hlin]
      exact (((hasDerivAt_id' (0 : ℝ)).mul_const (Δ i k)).const_add
        (refMat32 i k)).congr_deriv (one_mul _)
    have hterm : ∀ k : Fin 2, HasDerivAt (fun t : ℝ ↦ pertMat32 (t • Z) i k *
        gramInvSqrt32 (t • Z) k j) (Δ i k * (1 : Matrix (Fin 2) (Fin 2) ℝ) k j +
        refMat32 i k * dS k j) 0 := fun k ↦ by
      simpa [dS, zero_smul, pertMat32_zero, gramInvSqrt32_zero] using
        (hpert_d k).fun_mul (hS_diff k j).hasDerivAt
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
    refine hs.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · simp [polarMat32, Matrix.mul_apply]
    · simp [Matrix.one_apply, Finset.sum_add_distrib]
  have hfderiv_0 : HasFDerivAt polarFrame32 (fderiv ℝ polarFrame32 0) 0 :=
    ((contDiffOn_polarFrame32.contDiffAt (Metric.isOpen_ball.mem_nhds
      (mem_ball_self (by norm_num)))).differentiableAt (by simp)).hasFDerivAt
  have hfderiv_0' : HasFDerivAt polarFrame32 (fderiv ℝ polarFrame32 0) ((0 : ℝ) • Z) := by
    rwa [zero_smul]
  have hcomp_d := hfderiv_0'.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const Z)
  have hproj_d : HasDerivAt (fun t : ℝ ↦ polarMat32 (t • Z) i j)
      ((fderiv ℝ polarFrame32 0 Z j).ofLp i) 0 := by
    let proj : (Fin 2 → E₃) →L[ℝ] ℝ := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ E₃) j)
    have hp := proj.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp_d
    refine hp.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · simp [proj, polarFrame32]
    · simp [proj, one_smul]
  have hsum_d : (∑ k : Fin 2, refMat32 i k * (-(1 / 2 : ℝ) * dG k j)) =
      -(1 / 2 : ℝ) * (refMat32 * dG) i j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hproj_d.unique hpol_deriv]
  change Δ i j + ∑ k : Fin 2, refMat32 i k * dS k j = Δ i j - (1 / 2 : ℝ) * (refMat32 * dG) i j
  simp_rw [hdS_eq]
  rw [hsum_d, sub_eq_add_neg, neg_mul]

private def realInnerBilin3 : E₃ →L[ℝ] E₃ →L[ℝ] ℝ where
  toFun v := innerSL ℝ v
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  cont := (innerSL ℝ (E := E₃)).continuous

private def stiefelPairLin32 (i j : Fin 2) : (Fin 2 → E₃) →L[ℝ] ((Fin 2 → E₃) →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (Fin 2 → E₃) E₃ ℝ).flip (ContinuousLinearMap.proj j)).comp
    (realInnerBilin3.comp (ContinuousLinearMap.proj i))

private def stiefelAmbientBilin32 (x : Fin 2 → E₃) : (Fin 2 → E₃) →L[ℝ] (Fin 2 → E₃) →L[ℝ] ℝ :=
  (∑ j : Fin 2, realInnerBilin3.bilinearComp (ContinuousLinearMap.proj j)
    (ContinuousLinearMap.proj j)) - (1 / 2 : ℝ) • ∑ i : Fin 2, ∑ j : Fin 2,
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (stiefelPairLin32 i j x) (stiefelPairLin32 i j x)

private lemma stiefelAmbientBilin32_apply (x u w : Fin 2 → E₃) :
    stiefelAmbientBilin32 x u w = (∑ j : Fin 2, ⟪u j, w j⟫) -
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, ⟪x i, u j⟫ * ⟪x i, w j⟫ := by
  simp [stiefelAmbientBilin32, stiefelPairLin32, realInnerBilin3]; ring

private def pullbackMetricBilin32 (H : E₃₂) : E₃₂ →L[ℝ] E₃₂ →L[ℝ] ℝ :=
  (stiefelAmbientBilin32 (polarFrame32 H)).bilinearComp
    (fderiv ℝ polarFrame32 H) (fderiv ℝ polarFrame32 H)

private def Q32 (Z : E₃₂) : ℝ :=
  (1 / 4 : ℝ) * (Z.ofLp (0, 1) - Z.ofLp (1, 0)) ^ 2 + Z.ofLp (2, 0) ^ 2 + Z.ofLp (2, 1) ^ 2

private lemma pullbackMetricBilin32_zero (Z : E₃₂) : pullbackMetricBilin32 0 Z Z = Q32 Z := by
  rw [pullbackMetricBilin32, ContinuousLinearMap.bilinearComp_apply, stiefelAmbientBilin32_apply]
  have hμ0 : ∀ i : Fin 2, μ₀32.1 i = WithLp.toLp 2 (refMat32.col i) := fun i ↦ by
    ext r
    rw [← stiefelToMatrix_apply]
    dsimp only [μ₀32]
    rw [stiefelToMatrix_matrixToStiefel]
    rfl
  have hp0 : ∀ i : Fin 2, polarFrame32 0 i = μ₀32.1 i := fun i ↦ by
    rw [hμ0 i]; ext r
    simp [polarFrame32, polarMat32, pertMat32_zero, gramInvSqrt32_zero]
  simp only [hp0, hμ0, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    fderiv_polarFrame32_zero, Matrix.col_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, refMat32, Matrix.of_apply, euclToMatrix_apply]
  norm_num [Q32]; ring

private lemma contDiffOn_pullbackMetricBilin32 :
    ContDiffOn ℝ 1 pullbackMetricBilin32 (Metric.ball (0 : E₃₂) (1 / 2)) := by
  have hstief_cont : ContDiff ℝ ∞ stiefelAmbientBilin32 :=
    contDiff_const.sub ((contDiff_const (c := (1 / 2 : ℝ))).smul (ContDiff.sum fun i _ ↦
      ContDiff.sum fun j _ ↦ by
        rw [← contDiffOn_univ]
        exact ContDiffOn.clm_bilinearComp contDiffOn_const
          (stiefelPairLin32 i j).contDiff.contDiffOn (stiefelPairLin32 i j).contDiff.contDiffOn))
  have h1 : ContDiffOn ℝ 1 (fun H ↦ stiefelAmbientBilin32 (polarFrame32 H))
      (Metric.ball (0 : E₃₂) (1 / 2)) :=
    (hstief_cont.comp_contDiffOn contDiffOn_polarFrame32).of_le (by simp)
  have h2 : ContDiffOn ℝ 1 (fderiv ℝ polarFrame32) (Metric.ball (0 : E₃₂) (1 / 2)) :=
    contDiffOn_polarFrame32.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  exact ContDiffOn.clm_bilinearComp h1 h2 h2

private lemma exists_lipschitz_pullbackMetricBilin32 :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ H ∈ Metric.closedBall (0 : E₃₂) (1 / 4), ∀ Z : E₃₂,
      pullbackMetricBilin32 H Z Z ≤ Q32 Z + L * ‖H‖ * ‖Z‖ ^ 2 := by
  have hsub : Metric.closedBall (0 : E₃₂) (1 / 4) ⊆ Metric.ball (0 : E₃₂) (1 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hfdrv_cont : ContinuousOn (fun H ↦ ‖fderiv ℝ pullbackMetricBilin32 H‖)
      (Metric.closedBall (0 : E₃₂) (1 / 4)) :=
    (contDiffOn_pullbackMetricBilin32.fderiv_of_isOpen Metric.isOpen_ball
      (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn.mono hsub |>.norm
  obtain ⟨H₀, _, hH₀⟩ := (isCompact_closedBall (0 : E₃₂) (1 / 4)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hfdrv_cont
  refine ⟨‖fderiv ℝ pullbackMetricBilin32 H₀‖, norm_nonneg _, fun H hH Z ↦ ?_⟩
  have hdiff : ∀ x ∈ Metric.closedBall (0 : E₃₂) (1 / 4),
      DifferentiableAt ℝ pullbackMetricBilin32 x := fun x hx ↦
    ContDiffAt.differentiableAt_one
      (contDiffOn_pullbackMetricBilin32.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hx)))
  have hbound : ∀ x ∈ Metric.closedBall (0 : E₃₂) (1 / 4),
      ‖fderiv ℝ pullbackMetricBilin32 x‖ ≤ ‖fderiv ℝ pullbackMetricBilin32 H₀‖ :=
    fun x hx ↦ hH₀ hx
  have hlip := (convex_closedBall (0 : E₃₂) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (mem_closedBall_self (by norm_num)) hH
  rw [sub_zero] at hlip
  have hbil := (pullbackMetricBilin32 H - pullbackMetricBilin32 0).le_opNorm₂ Z Z
  simp only [sub_apply, Real.norm_eq_abs, pullbackMetricBilin32_zero] at hbil
  have hle := (le_abs_self _).trans hbil
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlip (norm_nonneg Z))
    (norm_nonneg Z)]

private lemma polarCurve32_mem {H : E₃₂} (hH : ‖H‖ ≤ 1 / 4) (t : ℝ) :
    Real.sin (Real.pi / 2 * t) • H ∈ Metric.ball (0 : E₃₂) (1 / 2) := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
  linarith [mul_le_of_le_one_left (norm_nonneg H) (Real.abs_sin_le_one (Real.pi / 2 * t))]

private lemma polarCurve32_stiefel_mem {H : E₃₂} (hH : ‖H‖ ≤ 1 / 4) (t : ℝ) :
    polarFrame32 (Real.sin (Real.pi / 2 * t) • H) ∈ (stiefel E₃ 2 : Set (Fin 2 → E₃)) :=
  mem_stiefel_iff.mpr <| orthonormal_iff_ite.mpr fun i j ↦ by
    have hmem := polarMat32_mem (polarCurve32_mem hH t)
    have h := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp
      (Matrix.mem_stiefelMatrixSet_iff.mp hmem)) i) j
    simpa [polarFrame32, PiLp.inner_apply, Matrix.mul_apply, mul_comm, Matrix.one_apply] using h

private def polarCurve32 {H : E₃₂} (hH : ‖H‖ ≤ 1 / 4) (t : ℝ) :
    TauCeti.WithMetric (Manifold.stiefelCanonicalMetric E₃ 2) :=
  TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2)
    ⟨polarFrame32 (Real.sin (Real.pi / 2 * t) • H), polarCurve32_stiefel_mem hH t⟩

private lemma polarCurve32_contMDiff {H : E₃₂} (hH : ‖H‖ ≤ 1 / 4) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (2 * finrank ℝ E₃ - (2 + 1).choose 2) → ℝ) ∞
      (polarCurve32 hH) := by
  have h_amb : ContDiff ℝ ∞ (fun t ↦ polarFrame32 (Real.sin (Real.pi / 2 * t) • H)) :=
    contDiffOn_polarFrame32.comp_contDiff
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)
      (polarCurve32_mem hH)
  exact TauCeti.WithMetric.contMDiff_toWithMetric.comp (h_amb.contMDiff.codRestrict_stiefel _)

private lemma polarCurve32_speed_le {L : ℝ} (hL_nn : 0 ≤ L)
    (hLip : ∀ H ∈ Metric.closedBall (0 : E₃₂) (1 / 4), ∀ Z : E₃₂,
      pullbackMetricBilin32 H Z Z ≤ Q32 Z + L * ‖H‖ * ‖Z‖ ^ 2)
    {v : ℝ} (hv : 0 < v) {Z : E₃₂} (hvZ : ‖v • Z‖ ≤ 1 / 4) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖curveVelocity 𝓘(ℝ, Fin (2 * finrank ℝ E₃ - (2 + 1).choose 2) → ℝ)
          (polarCurve32 hvZ) t‖ ≤
        (Real.pi / 2 * Real.cos (Real.pi / 2 * t)) *
          √(v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3) := by
  intro t ht
  let H := v • Z
  let γ := polarCurve32 hvZ
  let φ : ℝ → ℝ := fun s ↦ Real.sin (Real.pi / 2 * s)
  let I₃₂ := 𝓘(ℝ, Fin (2 * finrank ℝ E₃ - (2 + 1).choose 2) → ℝ)
  have hcos_nn : 0 ≤ Real.pi / 2 * Real.cos (Real.pi / 2 * t) := mul_nonneg (by positivity)
    (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, mul_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) ht.1],
        mul_le_of_le_one_right (by positivity) ht.2⟩)
  have hγ_cont : ContMDiff 𝓘(ℝ, ℝ) I₃₂ ∞ γ := polarCurve32_contMDiff hvZ
  have h_inner_sq : ‖curveVelocity I₃₂ γ t‖ ^ 2 =
      inner ℝ (curveVelocity I₃₂ γ t) (curveVelocity I₃₂ γ t) :=
    (real_inner_self_eq_norm_sq _).symm
  have h_stief : inner ℝ (curveVelocity I₃₂ γ t) (curveVelocity I₃₂ γ t) =
      stiefelAmbientBilin32 (polarFrame32 (φ t • H))
        (mvfderiv I₃₂ ((↑) : stiefel E₃ 2 → Fin 2 → E₃) (γ t).ofWithMetric
          (curveVelocity I₃₂ γ t))
        (mvfderiv I₃₂ ((↑) : stiefel E₃ 2 → Fin 2 → E₃) (γ t).ofWithMetric
          (curveVelocity I₃₂ γ t)) := by
    have hγ_coe : ((γ t).ofWithMetric : Fin 2 → E₃) = polarFrame32 (φ t • H) := rfl
    rw [Manifold.stiefelCanonicalMetric_inner, hγ_coe, stiefelAmbientBilin32_apply]
  have h_dγ : mvfderiv I₃₂ ((↑) : stiefel E₃ 2 → Fin 2 → E₃) (γ t).ofWithMetric
        (curveVelocity I₃₂ γ t) =
      (Real.pi / 2 * Real.cos (Real.pi / 2 * t)) • fderiv ℝ polarFrame32 (φ t • H) H := by
    have hd_of : MDifferentiableAt I₃₂ I₃₂ WithMetric.ofWithMetric (γ t) :=
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiableAt (by simp)
    have hd_coe : MDifferentiableAt I₃₂ 𝓘(ℝ, Fin 2 → E₃)
        ((↑) : stiefel E₃ 2 → Fin 2 → E₃) (γ t).ofWithMetric :=
      (contMDiff_coe_stiefel (r := ∞) E₃ 2).mdifferentiableAt (by simp)
    have hd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) I₃₂ γ t := hγ_cont.mdifferentiableAt (by simp)
    have h1 : mvfderiv I₃₂ ((↑) : stiefel E₃ 2 → Fin 2 → E₃) (γ t).ofWithMetric
          (curveVelocity I₃₂ γ t) =
        mvfderiv I₃₂ (((↑) : stiefel E₃ 2 → Fin 2 → E₃) ∘ WithMetric.ofWithMetric) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I₃₂ γ t 1) := by
      rw [TauCeti.Manifold.curveVelocity_apply,
        TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
        TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
      rfl
    rw [h1, ← mvfderiv_comp_apply t (hd_coe.comp (γ t) hd_of) hd_γ 1]
    have hcomp_eq : (((↑) : stiefel E₃ 2 → Fin 2 → E₃) ∘ WithMetric.ofWithMetric) ∘ γ =
        fun s ↦ polarFrame32 (φ s • H) := rfl
    rw [hcomp_eq, TauCeti.mvfderiv_eq_fderiv_apply]
    have hfderiv_p : HasFDerivAt polarFrame32 (fderiv ℝ polarFrame32 (φ t • H)) (φ t • H) :=
      ((contDiffOn_polarFrame32.contDiffAt (Metric.isOpen_ball.mem_nhds
        (polarCurve32_mem hvZ t))).differentiableAt (by simp)).hasFDerivAt
    have hφ_d : HasDerivAt φ (Real.pi / 2 * Real.cos (Real.pi / 2 * t)) t := by
      have hcomp := (Real.hasDerivAt_sin (Real.pi / 2 * t)).comp t
        ((hasDerivAt_id' t).const_mul (Real.pi / 2))
      exact hcomp.congr_deriv (by ring)
    have hcomp_d := hfderiv_p.comp_hasDerivAt t (hφ_d.smul_const H)
    have hfd := congrArg (fun L : ℝ →L[ℝ] (Fin 2 → E₃) ↦ L 1) hcomp_d.hasFDerivAt.fderiv
    simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hfd
    exact hfd.trans (map_smul _ _ _)
  have h_vel_sq : ‖curveVelocity I₃₂ γ t‖ ^ 2 =
      (Real.pi / 2 * Real.cos (Real.pi / 2 * t)) ^ 2 * pullbackMetricBilin32 (φ t • H) H H := by
    rw [h_inner_sq, h_stief, h_dγ, ContinuousLinearMap.map_smul₂, map_smul, smul_eq_mul,
      smul_eq_mul, pullbackMetricBilin32, ContinuousLinearMap.bilinearComp_apply]; ring
  have hφ_mem : φ t • H ∈ Metric.closedBall (0 : E₃₂) (1 / 4) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg H) (Real.abs_sin_le_one _)).trans hvZ
  have hLip_t : pullbackMetricBilin32 (φ t • H) H H ≤ v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3 := by
    have hQ_hom : Q32 H = v ^ 2 * Q32 Z := by simp [Q32, H]; ring
    have hnorm_H : ‖φ t • H‖ ≤ ‖H‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    have hH_norm : ‖H‖ = v * ‖Z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hv]
    have h_mono : L * ‖φ t • H‖ * ‖H‖ ^ 2 ≤ L * ‖H‖ * ‖H‖ ^ 2 := by gcongr
    calc pullbackMetricBilin32 (φ t • H) H H ≤ Q32 H + L * ‖φ t • H‖ * ‖H‖ ^ 2 :=
          hLip (φ t • H) hφ_mem H
      _ ≤ Q32 H + L * ‖H‖ * ‖H‖ ^ 2 := add_le_add le_rfl h_mono
      _ = v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3 := by rw [hQ_hom, hH_norm]; ring
  have h_rhs_nn : 0 ≤ v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3 := by
    have : 0 ≤ Q32 Z := by unfold Q32; positivity
    positivity
  have hsq_le : ‖curveVelocity I₃₂ γ t‖ ^ 2 ≤
      ((Real.pi / 2 * Real.cos (Real.pi / 2 * t)) *
        √(v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3)) ^ 2 := by
    rw [h_vel_sq]; nth_rw 2 [mul_pow]; rw [Real.sq_sqrt h_rhs_nn]
    exact mul_le_mul_of_nonneg_left hLip_t (sq_nonneg _)
  exact le_of_sq_le_sq hsq_le (mul_nonneg hcos_nn (Real.sqrt_nonneg _))

private lemma polarCurve32_zero {v : ℝ} {Z : E₃₂} (hvZ : ‖v • Z‖ ≤ 1 / 4) :
    polarCurve32 hvZ 0 =
      TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2) μ₀32 := by
  dsimp only [polarCurve32]
  refine congrArg (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2)) ?_
  refine Subtype.ext (funext fun j ↦ WithLp.ofLp_injective (p := 2) (funext fun i ↦ ?_))
  change (polarFrame32 (Real.sin (Real.pi / 2 * 0) • (v • Z)) j).ofLp i = (μ₀32.1 j).ofLp i
  rw [← stiefelToMatrix_apply]; dsimp only [μ₀32]; rw [stiefelToMatrix_matrixToStiefel]
  simp [polarFrame32, polarMat32, pertMat32_zero, gramInvSqrt32_zero]

private lemma polarCurve32_one {v : ℝ} {Z : E₃₂} (hvZ : ‖v • Z‖ ≤ 1 / 4) :
    polarCurve32 hvZ 1 = TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2)
      (stiefelPolarOfMatrix μ₀32 (pertMat32 (v • Z))) := by
  have hH_ball : v • Z ∈ Metric.ball (0 : E₃₂) (1 / 2) := by rw [mem_ball_zero_iff]; linarith
  dsimp only [polarCurve32]
  refine congrArg (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2)) ?_
  rw [stiefelPolarOfMatrix_pertMat32 hH_ball]
  refine Subtype.ext (funext fun j ↦ WithLp.ofLp_injective (p := 2) (funext fun i ↦ ?_))
  change (polarFrame32 (Real.sin (Real.pi / 2 * 1) • (v • Z)) j).ofLp i =
    ((matrixToStiefel (polarMat32_mem hH_ball)).1 j).ofLp i
  rw [← stiefelToMatrix_apply, stiefelToMatrix_matrixToStiefel]
  simp [Real.sin_pi_div_two, one_smul, polarFrame32]

private lemma riemannianEDist_three_two_sq_le_of_norm_le {L : ℝ} (hL_nn : 0 ≤ L)
    (hLip : ∀ H ∈ Metric.closedBall (0 : E₃₂) (1 / 4), ∀ Z : E₃₂,
      pullbackMetricBilin32 H Z Z ≤ Q32 Z + L * ‖H‖ * ‖Z‖ ^ 2)
    {v : ℝ} (hv : 0 < v) {Z : E₃₂} (hvZ : ‖v • Z‖ ≤ 1 / 4) :
    Manifold.riemannianEDist 𝓘(ℝ, Fin (2 * finrank ℝ E₃ - (2 + 1).choose 2) → ℝ)
        (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2) μ₀32)
        (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2)
          (stiefelPolarOfMatrix μ₀32 (pertMat32 (v • Z)))) ^ 2 ≤
      ENNReal.ofReal (v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3) := by
  let I₃₂ := 𝓘(ℝ, Fin (2 * finrank ℝ E₃ - (2 + 1).choose 2) → ℝ)
  let γ := polarCurve32 hvZ
  have hγ_cont : ContMDiff 𝓘(ℝ, ℝ) I₃₂ ∞ γ := polarCurve32_contMDiff hvZ
  have hγ_cont₁ : ContMDiff 𝓘(ℝ, ℝ) I₃₂ 1 γ := hγ_cont.of_le (by simp)
  have hlen : Manifold.pathELength I₃₂ γ 0 1 ≤
      ENNReal.ofReal √(v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3) := by
    rw [hγ_cont₁.contMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocityWithin
      (subset_univ _)]
    simp_rw [TauCeti.Manifold.curveVelocityWithin_univ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint1 : IntervalIntegrable (fun t ↦ ‖curveVelocity I₃₂ γ t‖) volume 0 1 :=
      (((hγ_cont₁.contMDiffOn.continuousOn_norm_curveVelocityWithin uniqueMDiffOn_univ).congr
        fun t _ ↦ by rw [TauCeti.Manifold.curveVelocityWithin_univ]).mono
        (Set.subset_univ (Set.uIcc 0 1))).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t ↦ (Real.pi / 2 * Real.cos (Real.pi / 2 * t)) *
        √(v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3)) volume 0 1 :=
      (Continuous.mul (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
        continuous_id))) continuous_const).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2
      (polarCurve32_speed_le hL_nn hLip hv hvZ)
    have hcos_int : ∫ t in (0 : ℝ)..1, (Real.pi / 2 * Real.cos (Real.pi / 2 * t)) = 1 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ Real.sin (Real.pi / 2 * s))
          (Real.pi / 2 * Real.cos (Real.pi / 2 * t)) t := fun t _ ↦
        ((Real.hasDerivAt_sin (Real.pi / 2 * t)).comp t
          ((hasDerivAt_id' t).const_mul (Real.pi / 2))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      simp [Real.sin_pi_div_two]
    rw [intervalIntegral.integral_mul_const, hcos_int, one_mul] at hmono
    exact hmono
  have hed : Manifold.riemannianEDist I₃₂ (γ 0) (γ 1) ≤
      ENNReal.ofReal √(v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3) :=
    (Manifold.riemannianEDist_le_pathELength hγ_cont₁.contMDiffOn rfl rfl zero_le_one).trans hlen
  dsimp only [γ] at hed
  rw [polarCurve32_zero hvZ, polarCurve32_one hvZ] at hed
  have h_rhs_nn : 0 ≤ v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3 := by
    have : 0 ≤ Q32 Z := by unfold Q32; positivity
    positivity
  calc Manifold.riemannianEDist I₃₂
        (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2) μ₀32)
        (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2)
          (stiefelPolarOfMatrix μ₀32 (pertMat32 (v • Z)))) ^ 2
      ≤ ENNReal.ofReal √(v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3) ^ 2 := by gcongr
    _ = ENNReal.ofReal (v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3) := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt h_rhs_nn]

private lemma integral_Q32_stdGaussian : ∫ Z : E₃₂, Q32 Z ∂stdGaussian E₃₂ = 5 / 2 := by
  let ℓ : Fin 3 × Fin 2 → StrongDual ℝ E₃₂ := fun r ↦ innerSL ℝ (EuclideanSpace.single r (1 : ℝ))
  have hℓ : ∀ r (x : E₃₂), ℓ r x = x.ofLp r := fun r x ↦ by
    simp [ℓ]
  have hid := IsGaussian.memLp_id (stdGaussian E₃₂) 2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hmem : ∀ r, MemLp (fun x : E₃₂ ↦ x.ofLp r) 2 (stdGaussian E₃₂) := fun r ↦
    (hid.norm.const_mul ‖ℓ r‖).mono'
      ((ℓ r).continuous.measurable.aestronglyMeasurable.congr (.of_forall fun x ↦ hℓ r x))
      (.of_forall fun x ↦ by rw [← hℓ r x]; exact (ℓ r).le_opNorm x)
  have hcov : ∀ p q : Fin 3 × Fin 2,
      ∫ Z : E₃₂, Z.ofLp p * Z.ofLp q ∂stdGaussian E₃₂ = if p = q then 1 else 0 := fun p q ↦ by
    have hmean : ∀ r, ∫ x : E₃₂, x.ofLp r ∂stdGaussian E₃₂ = 0 := fun r ↦ by
      simpa [hℓ] using integral_strongDual_stdGaussian (ℓ r)
    have hc := ProbabilityTheory.covariance_eq_sub (hmem p) (hmem q)
    rw [← multivariateGaussian_zero_one,
      covariance_eval_multivariateGaussian Matrix.PosDef.one.posSemidef p q] at hc
    simp only [Pi.mul_apply, multivariateGaussian_zero_one] at hc
    rw [hmean p, hmean q, mul_zero, sub_zero, Matrix.one_apply] at hc
    exact hc.symm
  have hint : ∀ p q : Fin 3 × Fin 2,
      Integrable (fun Z : E₃₂ ↦ Z.ofLp p * Z.ofLp q) (stdGaussian E₃₂) := fun p q ↦
    (hmem p).integrable_mul (hmem q)
  have hQ_eq : (fun Z : E₃₂ ↦ Q32 Z) = fun Z : E₃₂ ↦
      (1 / 4 : ℝ) * (Z.ofLp (0, 1) * Z.ofLp (0, 1)) -
        (1 / 2 : ℝ) * (Z.ofLp (0, 1) * Z.ofLp (1, 0)) +
        (1 / 4 : ℝ) * (Z.ofLp (1, 0) * Z.ofLp (1, 0)) +
        Z.ofLp (2, 0) * Z.ofLp (2, 0) + Z.ofLp (2, 1) * Z.ofLp (2, 1) := by
    funext Z; simp only [Q32]; ring
  rw [hQ_eq, integral_add, integral_add, integral_add, integral_sub,
    integral_const_mul, integral_const_mul, integral_const_mul, hcov (0, 1) (0, 1),
    hcov (0, 1) (1, 0), hcov (1, 0) (1, 0), hcov (2, 0) (2, 0), hcov (2, 1) (2, 1)]
  · norm_num
  all_goals first
    | exact hint _ _
    | exact (hint _ _).const_mul _
    | exact ((hint _ _).const_mul _).sub ((hint _ _).const_mul _)
    | exact (((hint _ _).const_mul _).sub ((hint _ _).const_mul _)).add ((hint _ _).const_mul _)
    | exact ((((hint _ _).const_mul _).sub ((hint _ _).const_mul _)).add
        ((hint _ _).const_mul _)).add (hint _ _)

/-- Failure of the small-variance intrinsic scalar variance conjecture at `(n, k) = (3, 2)`.
Although `St_{3,2}(ℝ) ≃ SO(3)` is compact and connected of dimension `d = 3`, the leading
quadratic coefficient of `𝔼[d_{g_c}(μ, pr(μ + v Z))²]` at the canonical frame is `5 / 2` rather
than `3`, violating `val(v) = v² + O(v³)`. -/
theorem not_smallVarianceForStiefelConjectureAt_three_two :
    ¬ SmallVarianceForStiefelConjectureAt 3 2 := by
  intro hconj
  rw [smallVarianceForStiefelConjectureAt_def] at hconj
  obtain ⟨D, hD_nn, hD⟩ := exists_stiefel32_diam
  obtain ⟨L, hL_nn, hLip⟩ := exists_lipschitz_pullbackMetricBilin32
  obtain ⟨C, δ, hδ, hspec⟩ := hconj μ₀32
  let K : ℝ := L + 64 * D ^ 2
  let I₃ : ℝ := ∫ Z : E₃₂, ‖Z‖ ^ 3 ∂stdGaussian E₃₂
  have hI₃_int : Integrable (fun Z : E₃₂ ↦ ‖Z‖ ^ 3) (stdGaussian E₃₂) :=
    integrable_norm_pow_stdGaussian 3
  have hI₃_nn : 0 ≤ I₃ := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  let M₃ : ℝ := K * I₃
  have hM₃_nn : 0 ≤ M₃ := mul_nonneg (by positivity) hI₃_nn
  let v : ℝ := min (δ / 2) (1 / (2 * (M₃ + 3 * max C 0 + 1)))
  have hv_pos : 0 < v := lt_min (half_pos hδ) (by positivity)
  have hv_lt : v < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨val, hval, hC⟩ := hspec v ⟨hv_pos, hv_lt⟩
  have hpoint : ∀ Z : E₃₂,
      Manifold.riemannianEDist 𝓘(ℝ, Fin (2 * finrank ℝ E₃ - (2 + 1).choose 2) → ℝ)
          (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2) μ₀32)
          (TauCeti.WithMetric.toWithMetric (Manifold.stiefelCanonicalMetric E₃ 2)
            (stiefelPolarOfMatrix μ₀32 (stiefelToMatrix μ₀32 + v • euclToMatrix 3 2 Z))) ^ 2 ≤
        ENNReal.ofReal (v ^ 2 * Q32 Z + K * v ^ 3 * ‖Z‖ ^ 3) := fun Z ↦ by
    have hQ_nn : 0 ≤ Q32 Z := by unfold Q32; positivity
    have hpert : stiefelToMatrix μ₀32 + v • euclToMatrix 3 2 Z = pertMat32 (v • Z) := by
      ext i j; simp [pertMat32, μ₀32, stiefelToMatrix_matrixToStiefel]
    rw [hpert]
    by_cases hle : ‖v • Z‖ ≤ 1 / 4
    · refine (riemannianEDist_three_two_sq_le_of_norm_le hL_nn hLip hv_pos hle).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h64 : 0 ≤ 64 * D ^ 2 * v ^ 3 * ‖Z‖ ^ 3 := by positivity
      linarith [show K * v ^ 3 * ‖Z‖ ^ 3 = L * v ^ 3 * ‖Z‖ ^ 3 + 64 * D ^ 2 * v ^ 3 * ‖Z‖ ^ 3
        by dsimp only [K]; ring]
    · have hgt : 1 / 4 < v * ‖Z‖ := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos] using lt_of_not_ge hle
      have h1 : 1 ≤ 64 * v ^ 3 * ‖Z‖ ^ 3 := by
        have h3 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
        linarith [show (v * ‖Z‖) ^ 3 = v ^ 3 * ‖Z‖ ^ 3 by ring]
      have hd2 : D ^ 2 ≤ 64 * D ^ 2 * v ^ 3 * ‖Z‖ ^ 3 := by
        calc D ^ 2 = D ^ 2 * 1 := (mul_one _).symm
          _ ≤ D ^ 2 * (64 * v ^ 3 * ‖Z‖ ^ 3) := mul_le_mul_of_nonneg_left h1 (sq_nonneg D)
          _ = 64 * D ^ 2 * v ^ 3 * ‖Z‖ ^ 3 := by ring
      have hLv : 0 ≤ v ^ 2 * Q32 Z + L * v ^ 3 * ‖Z‖ ^ 3 := by positivity
      calc Manifold.riemannianEDist _ _ _ ^ 2 ≤ ENNReal.ofReal D ^ 2 := by
            gcongr; exact hD μ₀32 _
        _ = ENNReal.ofReal (D ^ 2) := (ENNReal.ofReal_pow hD_nn 2).symm
        _ ≤ ENNReal.ofReal (v ^ 2 * Q32 Z + K * v ^ 3 * ‖Z‖ ^ 3) := ENNReal.ofReal_le_ofReal (by
            linarith [show K * v ^ 3 * ‖Z‖ ^ 3 =
              L * v ^ 3 * ‖Z‖ ^ 3 + 64 * D ^ 2 * v ^ 3 * ‖Z‖ ^ 3 by dsimp only [K]; ring])
  have hQ_int : Integrable (fun Z : E₃₂ ↦ Q32 Z) (stdGaussian E₃₂) := by
    have hQ_meas : Measurable (fun Z : E₃₂ ↦ Q32 Z) := by
      have hm : ∀ p, Measurable fun Z : E₃₂ ↦ Z.ofLp p := fun p ↦
        ((continuous_apply p).comp (PiLp.continuous_ofLp 2 _)).measurable
      exact ((measurable_const.mul (((hm (0, 1)).sub (hm (1, 0))).pow_const 2)).add
        ((hm (2, 0)).pow_const 2)).add ((hm (2, 1)).pow_const 2)
    refine ((integrable_norm_pow_stdGaussian (E := E₃₂) 2).const_mul 3).mono'
      hQ_meas.aestronglyMeasurable (.of_forall fun Z ↦ ?_)
    have hn : ∀ p, Z.ofLp p ^ 2 ≤ ‖Z‖ ^ 2 := fun p ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
    have hQ_nn : 0 ≤ Q32 Z := by unfold Q32; positivity
    rw [Real.norm_of_nonneg hQ_nn]
    have hsq : (Z.ofLp (0, 1) - Z.ofLp (1, 0)) ^ 2 ≤
        2 * (Z.ofLp (0, 1) ^ 2 + Z.ofLp (1, 0) ^ 2) := by
      linarith [sq_nonneg (Z.ofLp (0, 1) + Z.ofLp (1, 0)),
        show (Z.ofLp (0, 1) - Z.ofLp (1, 0)) ^ 2 + (Z.ofLp (0, 1) + Z.ofLp (1, 0)) ^ 2 =
          2 * (Z.ofLp (0, 1) ^ 2 + Z.ofLp (1, 0) ^ 2) by ring]
    dsimp only [Q32]; linarith [hn (0, 1), hn (1, 0), hn (2, 0), hn (2, 1)]
  have hrhs_int : Integrable (fun Z : E₃₂ ↦ v ^ 2 * Q32 Z + K * v ^ 3 * ‖Z‖ ^ 3)
      (stdGaussian E₃₂) :=
    (hQ_int.const_mul (v ^ 2)).add (hI₃_int.const_mul (K * v ^ 3))
  have hlint : ENNReal.ofReal (((2 * 3 - (2 + 1).choose 2 : ℕ) : ℝ) * val) ≤
      ENNReal.ofReal ((5 / 2 : ℝ) * v ^ 2 + M₃ * v ^ 3) := by
    rw [← hval]
    calc ∫⁻ Z : E₃₂, _ ∂stdGaussian E₃₂
        ≤ ∫⁻ Z : E₃₂, ENNReal.ofReal (v ^ 2 * Q32 Z + K * v ^ 3 * ‖Z‖ ^ 3) ∂stdGaussian E₃₂ :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal (∫ Z : E₃₂, (v ^ 2 * Q32 Z + K * v ^ 3 * ‖Z‖ ^ 3) ∂stdGaussian E₃₂) :=
          (ofReal_integral_eq_lintegral_ofReal hrhs_int (.of_forall fun Z ↦ by
            have : 0 ≤ Q32 Z := by unfold Q32; positivity
            positivity)).symm
      _ = ENNReal.ofReal ((5 / 2 : ℝ) * v ^ 2 + M₃ * v ^ 3) := by
          rw [integral_add (hQ_int.const_mul _) (hI₃_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_Q32_stdGaussian]
          congr 1; dsimp only [M₃, I₃]; ring
  have hd3 : ((2 * 3 - (2 + 1).choose 2 : ℕ) : ℝ) = 3 := by norm_num
  rw [hd3, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlint
  have hval_lo : v ^ 2 - max C 0 * v ^ 3 ≤ val := by
    have h1 := (abs_le.mp hC).1
    have hcm := mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hv_pos.le 3)
    linarith
  have hv_small : v * (M₃ + 3 * max C 0 + 1) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have h_gap : (M₃ + 3 * max C 0 + 1) * v ^ 3 ≤ (1 / 2 : ℝ) * v ^ 2 := by
    calc (M₃ + 3 * max C 0 + 1) * v ^ 3 = (v * (M₃ + 3 * max C 0 + 1)) * v ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * v ^ 2 := mul_le_mul_of_nonneg_right hv_small (sq_nonneg v)
  linarith [pow_pos hv_pos 3]

end CounterexampleThreeTwo

/-- Disproof of `ProbabilityTheory.SmallVarianceForStiefelConjecture`, witnessed by `(2, 2)`
(and also by `(3, 2)`). -/
theorem not_smallVarianceForStiefelConjecture : ¬ SmallVarianceForStiefelConjecture := by
  rw [smallVarianceForStiefelConjecture_iff]
  intro h
  exact not_smallVarianceForStiefelConjectureAt_two_two (h 2 2 (by decide) (by decide))

end ProbabilityTheory

end
