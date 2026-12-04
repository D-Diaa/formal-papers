module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.ConvexDistanceMollifier
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianHermiteCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Ornstein–Uhlenbeck and Stein Interpolation for Independent Vector Sums

Develops the Ornstein–Uhlenbeck / Stein interpolation method in `EuclideanSpace ℝ (Fin d)` for
sums `S = ∑ i : Fin n, X i` of independent centered `L^3` random vectors with identity total
covariance.

## Main definitions & results

* `ouSmooth`, `ouExpectation`, `leaveOneOutSum`, `steinTerm`.
* `ouExpectation_zero`, `ouExpectation_one`, `continuousOn_ouExpectation`,
  `hasDerivAt_ouSmooth`, `hasDerivAt_ouExpectation_stein`.
* `integral_norm_mul_integral_norm_sq_le`, `abs_steinTerm_le_small`, `abs_steinTerm_le_large`,
  `abs_sub_le_of_deriv_le_split`, `abs_integral_convexMollifier_sub_stdGaussian_le`.

## References

* V. Bentkus (2003), *On the dependence of the Berry–Esseen bound on dimension*,
  J. Statist. Plann. Inference 113(2), 385–402, DOI `10.1016/s0378-3758(02)00094-0`.
* M. Raič (2019), *A multivariate Berry–Esseen theorem with explicit constants*,
  Bernoulli 25(4A), 2824–2853, DOI `10.3150/18-bej1072`.
* R. N. Bhattacharya and R. Ranga Rao (2010), *Normal Approximation and Asymptotic Expansions*,
  SIAM, DOI `10.1137/1.9780898719895`.
-/

public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.SteinInterpolation

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix MatrixOrder
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.ConvexDistanceMollifier
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianHermiteCalculus

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable abbrev stdG (d : ℕ) := stdGaussian (EuclideanSpace ℝ (Fin d))
private noncomputable abbrev eVec {d : ℕ} (j : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single j (1 : ℝ)

/-! ### Section 1: Definitions -/

/-- Ornstein–Uhlenbeck smoothing of `φ` at interpolation time `t` evaluated at `x`. -/
@[expose] noncomputable def ouSmooth {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, φ (√t • x + √(1 - t) • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Ornstein–Uhlenbeck interpolating expectation `t ↦ E[ouSmooth φ t (S ω)]`. -/
@[expose] noncomputable def ouExpectation {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (S : Ω → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, ouSmooth φ t (S ω) ∂P

/-- Leave-one-out partial sum `∑_{j ≠ i} X_j(ω)`. -/
@[expose] def leaveOneOutSum {Ω : Type*} {d n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin n) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.erase i, X j ω

/-- The `i`-th leave-one-out Stein remainder term at interpolation time `t`. -/
@[expose] noncomputable def steinTerm {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (P : Measure Ω) (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin n) : ℝ :=
  (∫ ω, (∫ θ in (0 : ℝ)..1,
      (gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω)
          (X i ω) (X i ω) -
        gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω) (X i ω))) ∂P) -
  (∫ ω', (∫ ω,
      (gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω + √t • X i ω)
          (X i ω') (X i ω') -
        gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω') (X i ω')) ∂P) ∂P)

/-! ### Section 2: Endpoints and Continuity of `ouExpectation` -/

/-- At `t = 0`, `ouExpectation` equals the standard Gaussian expectation of `φ`. -/
@[simp] theorem ouExpectation_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Ω → EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ouExpectation P S φ 0 = ∫ z, φ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simp [ouExpectation, ouSmooth]

/-- At `t = 1`, `ouExpectation` equals the `P`-expectation of `φ ∘ S`. -/
@[simp] theorem ouExpectation_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (S : Ω → EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ouExpectation P S φ 1 = ∫ ω, φ (S ω) ∂P := by
  simp [ouExpectation, ouSmooth]

private lemma continuous_ouSmooth_left {d : ℕ} {φ : Vec d → ℝ} {B : ℝ}
    (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ B) (x : Vec d) : Continuous (fun t => ouSmooth φ t x) :=
  continuous_of_dominated (bound := fun _ => B)
    (fun _ => (hφ.comp (continuous_const.add (continuous_const_smul _))).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using hb _) (integrable_const B)
    (ae_of_all _ fun _ => by fun_prop)

private lemma continuous_ouSmooth_right {d : ℕ} {φ : Vec d → ℝ} {B : ℝ}
    (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ B) (t : ℝ) : Continuous (fun x => ouSmooth φ t x) :=
  continuous_of_dominated (bound := fun _ => B)
    (fun _ => (hφ.comp (continuous_const.add (continuous_const_smul _))).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using hb _) (integrable_const B)
    (ae_of_all _ fun _ => hφ.comp ((continuous_const_smul _).add continuous_const))

private lemma abs_ouSmooth_le {d : ℕ} {φ : Vec d → ℝ} {B : ℝ}
    (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ B) (t : ℝ) (x : Vec d) : |ouSmooth φ t x| ≤ B :=
  abs_integral_le_integral_abs.trans ((integral_mono (((integrable_const B).mono'
    (hφ.comp (continuous_const.add (continuous_const_smul _))).aestronglyMeasurable
    (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using hb _)).abs)
    (integrable_const B) fun _ => hb _).trans_eq (by simp))

/-- For bounded continuous `φ` and measurable `S` on a probability space, `ouExpectation P S φ`
is continuous on `[0, 1]`. -/
theorem continuousOn_ouExpectation {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Ω → EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∀ x, |φ x| ≤ B) (hS_meas : Measurable S) :
    ContinuousOn (ouExpectation P S φ) (Set.Icc (0 : ℝ) 1) :=
  (continuous_of_dominated (bound := fun _ => B)
    (fun t => ((continuous_ouSmooth_right hφ_cont hφ_bdd t).measurable.comp
      hS_meas).aestronglyMeasurable)
    (fun t => ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using abs_ouSmooth_le hφ_cont hφ_bdd t (S ω))
    (integrable_const B)
    (ae_of_all _ fun ω => continuous_ouSmooth_left hφ_cont hφ_bdd (S ω))).continuousOn

/-! ### Section 3: Private Calculus, Moment, and Hessian Helpers -/

private lemma hasDerivAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * √x)) x :=
  ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (x := x) (Or.inl hx.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun y => Real.sqrt_eq_rpow y)).congr_deriv (by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
      ring)

private lemma ball_Ioo_bounds {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hs : s ∈ Metric.ball t (min t (1 - t) / 2)) :
    s ∈ Set.Ioo (0 : ℝ) 1 ∧ t / 2 < s ∧ (1 - t) / 2 < 1 - s := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have h1 : min t (1 - t) / 2 ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have h2 : min t (1 - t) / 2 ≤ (1 - t) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma euclidean_eq_sum_single {d : ℕ} (v : Vec d) : v = ∑ j : Fin d, v j • eVec j := by
  ext m; simp [eVec, Finset.sum_apply, Pi.single_apply]

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (by simp))
      (integrable_sum_finset s fun i hi => hf i (by simp [hi])), ih fun i hi => hf i (by simp [hi])]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))

private lemma isProb_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

section Helpers
variable {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_norm_of_pow_three {Y : Ω → Vec d}
    (hY : Measurable Y) (h3 : Integrable (fun ω => ‖Y ω‖ ^ 3) P) : Integrable (fun ω => ‖Y ω‖) P :=
  ((integrable_const (1 : ℝ)).add h3).mono'
    (continuous_norm.measurable.comp hY).aestronglyMeasurable (ae_of_all _ fun ω => by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h0 := norm_nonneg (Y ω); rcases le_total (1 : ℝ) ‖Y ω‖ with h | h
      · linarith [mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ ‖Y ω‖ ^ 2) h0,
          show ‖Y ω‖ * ‖Y ω‖ ^ 2 = ‖Y ω‖ ^ 3 by ring]
      · linarith [pow_nonneg h0 3])

private lemma integrable_norm_sq_of_pow_three {Y : Ω → Vec d}
    (hY : Measurable Y) (h3 : Integrable (fun ω => ‖Y ω‖ ^ 3) P) :
    Integrable (fun ω => ‖Y ω‖ ^ 2) P :=
  ((integrable_const (1 : ℝ)).add h3).mono'
    ((continuous_norm.pow 2).measurable.comp hY).aestronglyMeasurable (ae_of_all _ fun ω => by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h0 := norm_nonneg (Y ω); rcases le_total (1 : ℝ) ‖Y ω‖ with h | h
      · linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖Y ω‖),
          show ‖Y ω‖ * ‖Y ω‖ ^ 2 = ‖Y ω‖ ^ 3 by ring]
      · nlinarith [pow_nonneg h0 3])

private lemma stdGaussian_map_inner (v : Vec d) :
    (stdG d).map (fun z => ⟪z, v⟫_ℝ) = gaussianReal 0 (⟨‖v‖ ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
  set var : ℝ≥0 := ⟨‖v‖ ^ 2, sq_nonneg _⟩
  have hm : Measurable (fun z : Vec d => ⟪z, v⟫_ℝ) := by fun_prop
  have : IsProbabilityMeasure ((stdG d).map (fun z => ⟪z, v⟫_ℝ)) := isProb_map hm
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  have hc := charFun_stdGaussian (E := Vec d) (t • v); rw [charFun_apply] at hc
  rw [show (fun x : Vec d => Complex.exp (↑⟪⟪x, v⟫_ℝ, t⟫_ℝ * Complex.I)) =
      fun x => Complex.exp (↑⟪x, t • v⟫_ℝ * Complex.I) from
    funext fun x => by simp [real_inner_smul_right, mul_comm], hc]
  simp only [Complex.ofReal_zero, norm_smul, Real.norm_eq_abs, Complex.ofReal_mul]; congr 1
  rw [show (var : ℝ) = ‖v‖ ^ 2 from rfl, mul_pow, ← Complex.ofReal_pow, sq_abs]; push_cast; ring

private lemma memLp_inner_stdGaussian (v : Vec d) (p : ℝ≥0) :
    MemLp (fun z => ⟪z, v⟫_ℝ) (p : ℝ≥0∞) (stdG d) := by
  have h := memLp_id_gaussianReal (μ := 0) (v := (⟨‖v‖ ^ 2, sq_nonneg _⟩ : ℝ≥0)) p
  rw [← stdGaussian_map_inner v] at h
  exact (memLp_map_measure_iff h.aestronglyMeasurable
    (by fun_prop : Measurable fun z : Vec d => ⟪z, v⟫_ℝ).aemeasurable).mp h

private lemma integrable_inner_stdGaussian (v : Vec d) :
    Integrable (fun z => ⟪z, v⟫_ℝ) (stdG d) := (memLp_inner_stdGaussian v 1).integrable le_rfl

private lemma integrable_norm_stdGaussian : Integrable (fun z : Vec d => ‖z‖) (stdG d) := by
  refine (integrable_sum_finset Finset.univ fun (j : Fin d) _ =>
    (integrable_inner_stdGaussian (eVec j)).abs).mono' continuous_norm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]; conv_lhs => rw [euclidean_eq_sum_single z]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  simp [eVec, norm_smul, PiLp.norm_single, EuclideanSpace.inner_single_right]

private lemma abs_inner_grad_le {g : Vec d → Vec d} {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) (x v : Vec d) :
    |⟪g x, v⟫_ℝ| ≤ M * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg v))

private lemma integrable_inner_grad_mul_inner {g : Vec d → Vec d} {M : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (σ : ℝ) (y v w : Vec d) :
    Integrable (fun z => ⟪g (y + σ • z), v⟫_ℝ * ⟪z, w⟫_ℝ) (stdG d) :=
  ((integrable_inner_stdGaussian w).abs.const_mul (M * ‖v‖)).mono'
    (((hc.comp (continuous_const.add (continuous_const_smul σ))).inner continuous_const).mul
      (continuous_id.inner continuous_const)).aestronglyMeasurable (ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_inner_grad_le hb _ _) (abs_nonneg _))

private lemma abs_gaussSmoothGrad_le {g : Vec d → Vec d} {M : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (σ : ℝ) (y v : Vec d) :
    |∫ z, ⟪g (y + σ • z), v⟫_ℝ ∂(stdG d)| ≤ M * ‖v‖ :=
  abs_integral_le_integral_abs.trans ((integral_mono
    (((integrable_const (M * ‖v‖)).mono' ((hc.comp (continuous_const.add
      (continuous_const_smul σ))).inner continuous_const).aestronglyMeasurable (ae_of_all _ fun _ =>
      by rw [Real.norm_eq_abs]; exact abs_inner_grad_le hb _ _)).abs)
    (integrable_const _) fun _ => abs_inner_grad_le hb _ _).trans_eq (by simp))

private lemma gaussSmoothGrad_eq_sum_basis {g : Vec d → Vec d} {M : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (σ : ℝ) (y v : Vec d) :
    ∫ z, ⟪g (y + σ • z), v⟫_ℝ ∂(stdG d) =
      ∑ j : Fin d, v j * ∫ z, ⟪g (y + σ • z), eVec j⟫_ℝ ∂(stdG d) := by
  have hj : ∀ j : Fin d, Integrable (fun z => ⟪g (y + σ • z), eVec j⟫_ℝ) (stdG d) := fun j =>
    (integrable_const M).mono' ((hc.comp (continuous_const.add (continuous_const_smul σ))).inner
      continuous_const).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        simpa [eVec, PiLp.norm_single] using abs_inner_grad_le hb (y + σ • z) (eVec j))
  conv_lhs => arg 2; ext z; rw [euclidean_eq_sum_single v, inner_sum]; simp only [inner_smul_right]
  rw [integral_sum_finset Finset.univ fun j _ => (hj j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

private lemma continuous_gaussSmoothGrad {g : Vec d → Vec d} {M : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (σ : ℝ) :
    Continuous (fun p : Vec d × Vec d => ∫ z, ⟪g (p.1 + σ • z), p.2⟫_ℝ ∂(stdG d)) := by
  rw [show (fun p : Vec d × Vec d => ∫ z, ⟪g (p.1 + σ • z), p.2⟫_ℝ ∂(stdG d)) =
      fun p => ∑ j : Fin d, p.2 j * ∫ z, ⟪g (p.1 + σ • z), eVec j⟫_ℝ ∂(stdG d) from
    funext fun p => gaussSmoothGrad_eq_sum_basis hc hb σ p.1 p.2]
  exact continuous_sum_finset Finset.univ fun j _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd).mul
      ((continuous_of_dominated (bound := fun _ => M)
        (fun _ => ((hc.comp (continuous_const.add (continuous_const_smul σ))).inner
          continuous_const).aestronglyMeasurable)
        (fun y => ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; simpa [eVec, PiLp.norm_single] using
            abs_inner_grad_le hb (y + σ • z) (eVec j)) (integrable_const M)
        (ae_of_all _ fun _ => (hc.comp (continuous_id.add continuous_const)).inner
          continuous_const)).comp continuous_fst)

private lemma abs_gaussSmoothHess_le {g : Vec d → Vec d} {M : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) {σ : ℝ} (hσ : 0 < σ) (y v w : Vec d) :
    |gaussSmoothHess g σ y v w| ≤ σ⁻¹ * M * (4 / 5 : ℝ) * ‖v‖ * ‖w‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  change |σ⁻¹ * ∫ z, ⟪g (y + σ • z), v⟫_ℝ * ⟪z, w⟫_ℝ ∂(stdG d)| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hσ)]
  have h1 : |∫ z, ⟪g (y + σ • z), v⟫_ℝ * ⟪z, w⟫_ℝ ∂(stdG d)| ≤ (M * ‖v‖) * ((4 / 5 : ℝ) * ‖w‖) :=
    abs_integral_le_integral_abs.trans ((integral_mono
      (integrable_inner_grad_mul_inner hc hb σ y v w).abs
      ((integrable_inner_stdGaussian w).abs.const_mul _) fun _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_inner_grad_le hb _ _) (abs_nonneg _)).trans
      (by rw [integral_const_mul]; gcongr; exact integral_abs_inner_stdGaussian_le w))
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hσ.le)).trans_eq (by ring)

private lemma continuous_gaussSmoothHess_left {g : Vec d → Vec d} {M : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (σ : ℝ) (v w : Vec d) :
    Continuous (fun y => gaussSmoothHess g σ y v w) :=
  continuous_const.mul (continuous_of_dominated (bound := fun z => (M * ‖v‖) * |⟪z, w⟫_ℝ|)
    (fun y => (integrable_inner_grad_mul_inner hc hb σ y v w).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_inner_grad_le hb _ _) (abs_nonneg _))
    ((integrable_inner_stdGaussian w).abs.const_mul _)
    (ae_of_all _ fun _ => ((hc.comp (continuous_id.add continuous_const)).inner
      continuous_const).mul continuous_const))

private lemma gaussSmoothHess_eq_sum_basis {g : Vec d → Vec d} {M : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (σ : ℝ) (y v : Vec d) :
    gaussSmoothHess g σ y v v =
      ∑ j : Fin d, ∑ k : Fin d, v j * v k * gaussSmoothHess g σ y (eVec j) (eVec k) := by
  change σ⁻¹ * ∫ z, ⟪g (y + σ • z), v⟫_ℝ * ⟪z, v⟫_ℝ ∂(stdG d) = _
  simp_rw [show ∀ z, ⟪g (y + σ • z), v⟫_ℝ * ⟪z, v⟫_ℝ = ∑ j : Fin d, ∑ k : Fin d,
      (v j * v k) * (⟪g (y + σ • z), eVec j⟫_ℝ * ⟪z, eVec k⟫_ℝ) from fun z => by
    conv_lhs => rw [euclidean_eq_sum_single v]
    simp only [inner_sum, inner_smul_right]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
  rw [integral_sum_finset Finset.univ fun j _ => integrable_sum_finset Finset.univ fun k _ =>
    (integrable_inner_grad_mul_inner hc hb σ y _ _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sum_finset Finset.univ fun k _ =>
    (integrable_inner_grad_mul_inner hc hb σ y _ _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = v j * v k * (σ⁻¹ * _); rw [integral_const_mul]; ring

private lemma continuous_gaussSmoothHess_triple {g : Vec d → Vec d} {M : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (σ : ℝ) :
    Continuous (fun p : Vec d × Vec d => gaussSmoothHess g σ p.1 p.2 p.2) := by
  rw [show (fun p : Vec d × Vec d => gaussSmoothHess g σ p.1 p.2 p.2) = fun p => ∑ j : Fin d,
      ∑ k : Fin d, p.2 j * p.2 k * gaussSmoothHess g σ p.1 (eVec j) (eVec k) from
    funext fun p => gaussSmoothHess_eq_sum_basis hc hb σ p.1 p.2]
  exact continuous_sum_finset Finset.univ fun j _ => continuous_sum_finset Finset.univ fun k _ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd)).mul
      ((continuous_gaussSmoothHess_left hc hb σ _ _).comp continuous_fst)

private lemma continuous_gaussSmoothHess_comp {α : Type*} [TopologicalSpace α]
    {g : Vec d → Vec d} {M : ℝ} (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (σ : ℝ)
    {y v : α → Vec d} (hy : Continuous y) (hv : Continuous v) :
    Continuous (fun a => gaussSmoothHess g σ (y a) (v a) (v a)) :=
  (continuous_gaussSmoothHess_triple hc hb σ).comp (hy.prodMk hv)

private lemma gaussSmoothHess_smul_right (g : Vec d → Vec d) (σ : ℝ) (y v w : Vec d) (c : ℝ) :
    gaussSmoothHess g σ y v (c • w) = c * gaussSmoothHess g σ y v w := by
  change σ⁻¹ * ∫ z, ⟪g (y + σ • z), v⟫_ℝ * ⟪z, c • w⟫_ℝ ∂(stdG d) =
    c * (σ⁻¹ * ∫ z, ⟪g (y + σ • z), v⟫_ℝ * ⟪z, w⟫_ℝ ∂(stdG d))
  simp_rw [inner_smul_right, show ∀ z, ⟪g (y + σ • z), v⟫_ℝ * (c * ⟪z, w⟫_ℝ) =
    c * (⟪g (y + σ • z), v⟫_ℝ * ⟪z, w⟫_ℝ) from fun _ => by ring, integral_const_mul]; ring

omit [IsProbabilityMeasure P] in
private lemma indepFun_leaveOneOutSum {X : Fin n → Ω → Vec d}
    (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X P) (i : Fin n) :
    IndepFun (leaveOneOutSum X i) (X i) P := by
  rw [show leaveOneOutSum X i = ∑ j ∈ Finset.univ.erase i, X j from
    funext fun ω => by simp [leaveOneOutSum, Finset.sum_apply]]
  exact hi.indepFun_finsetSum_of_notMem hX (Finset.notMem_erase i Finset.univ)

private lemma integrable_gaussSmoothHess_of_meas {g : Vec d → Vec d} {M σ : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (hσ : 0 < σ)
    {Y : Ω → Vec d} (hY : Measurable Y) (v w : Vec d) :
    Integrable (fun ω => gaussSmoothHess g σ (Y ω) v w) P :=
  (integrable_const (σ⁻¹ * M * (4 / 5 : ℝ) * ‖v‖ * ‖w‖)).mono'
    ((continuous_gaussSmoothHess_left hc hb σ v w).measurable.comp hY).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_gaussSmoothHess_le hc hb hσ _ v w)

omit [IsProbabilityMeasure P] in
private lemma integrable_coord_mul {Y : Ω → Vec d} (hY : Measurable Y)
    (h2 : Integrable (fun ω => ‖Y ω‖ ^ 2) P) (j k : Fin d) :
    Integrable (fun ω => Y ω j * Y ω k) P :=
  h2.mono' (by fun_prop : Measurable fun ω => Y ω j * Y ω k).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y ω) j)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y ω) k)
        (abs_nonneg _) (norm_nonneg _))

private lemma integral_gaussSmoothHess_eq_sum_basis {g : Vec d → Vec d} {M σ : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (hσ : 0 < σ)
    {Y : Ω → Vec d} (hY : Measurable Y) (v : Vec d) :
    ∫ ω, gaussSmoothHess g σ (Y ω) v v ∂P =
      ∑ j : Fin d, ∑ k : Fin d, (v j * v k) *
        ∫ ω, gaussSmoothHess g σ (Y ω) (eVec j) (eVec k) ∂P := by
  rw [show (fun ω => gaussSmoothHess g σ (Y ω) v v) = fun ω => ∑ j : Fin d, ∑ k : Fin d,
      (v j * v k) * gaussSmoothHess g σ (Y ω) (eVec j) (eVec k) from
    funext fun ω => gaussSmoothHess_eq_sum_basis hc hb σ _ v]
  have hi : ∀ j k : Fin d, Integrable (fun ω => gaussSmoothHess g σ (Y ω) (eVec j) (eVec k)) P :=
    fun j k => integrable_gaussSmoothHess_of_meas hc hb hσ hY _ _
  rw [integral_sum_finset Finset.univ fun j _ =>
    integrable_sum_finset Finset.univ fun k _ => (hi j k).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sum_finset Finset.univ fun k _ => (hi j k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

private lemma double_integral_gaussSmoothHess_eq {g : Vec d → Vec d} {M σ : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (hσ : 0 < σ)
    {Y Z : Ω → Vec d} (hY : Measurable Y) (hZ : Measurable Z)
    (hZ2 : Integrable (fun ω => ‖Z ω‖ ^ 2) P) :
    ∫ ω', (∫ ω, gaussSmoothHess g σ (Y ω) (Z ω') (Z ω') ∂P) ∂P =
      ∑ j : Fin d, ∑ k : Fin d, (∫ ω', Z ω' j * Z ω' k ∂P) *
        ∫ ω, gaussSmoothHess g σ (Y ω) (eVec j) (eVec k) ∂P := by
  rw [show (fun ω' => ∫ ω, gaussSmoothHess g σ (Y ω) (Z ω') (Z ω') ∂P) = fun ω' => ∑ j : Fin d,
      ∑ k : Fin d, (Z ω' j * Z ω' k) * ∫ ω, gaussSmoothHess g σ (Y ω) (eVec j) (eVec k) ∂P from
    funext fun ω' => integral_gaussSmoothHess_eq_sum_basis hc hb hσ hY (Z ω')]
  rw [integral_sum_finset Finset.univ fun j _ => integrable_sum_finset Finset.univ fun k _ =>
    (integrable_coord_mul hZ hZ2 j k).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sum_finset Finset.univ fun k _ => (integrable_coord_mul hZ hZ2 j k).mul_const _]
  exact Finset.sum_congr rfl fun k _ => integral_mul_const _ _

end Helpers

/-! ### Section 4: Exact Stein–Leave-One-Out Derivative on `(0, 1)` -/

/-- Exact time derivative of Ornstein–Uhlenbeck smoothing on `(0, 1)`. -/
theorem hasDerivAt_ouSmooth {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B M : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ B) (hφ_deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => ouSmooth φ s x)
      ((1 / (2 * √t)) *
          (∫ z, ⟪g (√t • x + √(1 - t) • z), x⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) -
        (1 / 2 : ℝ) * ∑ j : Fin d,
          gaussSmoothHess g √(1 - t) (√t • x)
            (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) t := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun y => (hφ_deriv y).continuousAt
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg_bdd 0)
  have ht0 : 0 < t := ht.1; have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  let F' : ℝ → Vec d → ℝ := fun s z => (1 / (2 * √s)) * ⟪g (√s • x + √(1 - s) • z), x⟫_ℝ -
    (1 / (2 * √(1 - s))) * ⟪g (√s • x + √(1 - s) • z), z⟫_ℝ
  let bound : Vec d → ℝ := fun z =>
    (1 / (2 * √(t / 2))) * (M * ‖x‖) + (1 / (2 * √((1 - t) / 2))) * (M * ‖z‖)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (half_pos (lt_min ht0 ht1)))
    (F := fun s z => φ (√s • x + √(1 - s) • z)) (F' := F') (bound := bound)
    (Filter.Eventually.of_forall fun _ =>
      (hφ_cont.comp (continuous_const.add (continuous_const_smul _))).aestronglyMeasurable)
    ((integrable_const B).mono'
      (hφ_cont.comp (continuous_const.add (continuous_const_smul _))).aestronglyMeasurable
      (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using hφ_bdd _))
    ((continuous_const.mul ((hg_cont.comp (continuous_const.add (continuous_const_smul _))).inner
      continuous_const)).sub (continuous_const.mul ((hg_cont.comp (continuous_const.add
      (continuous_const_smul _))).inner continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun z s hs => by
      obtain ⟨_, hs0, hs1⟩ := ball_Ioo_bounds ht.1 ht.2 hs
      have h1 : 1 / (2 * √s) ≤ 1 / (2 * √(t / 2)) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs0.le) (by norm_num))
      have h2 : 1 / (2 * √(1 - s)) ≤ 1 / (2 * √((1 - t) / 2)) := one_div_le_one_div_of_le
        (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs1.le) (by norm_num))
      have hc1 : 0 ≤ 1 / (2 * √s) := by positivity
      have hc2 : 0 ≤ 1 / (2 * √(1 - s)) := by positivity
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2]
      dsimp only [bound]; gcongr
      · exact abs_inner_grad_le hg_bdd _ _
      · exact abs_inner_grad_le hg_bdd _ _)
    ((integrable_const _).add ((integrable_norm_stdGaussian.const_mul M).const_mul _))
    (ae_of_all _ fun z s hs => by
      obtain ⟨hsI, _, _⟩ := ball_Ioo_bounds ht.1 ht.2 hs
      have hd1 := (hasDerivAt_sqrt_of_pos hsI.1).smul_const x
      have hsq : HasDerivAt (fun r => √(1 - r)) (-(1 / (2 * √(1 - s)))) s :=
        ((hasDerivAt_sqrt_of_pos (sub_pos.mpr hsI.2)).comp s
          ((hasDerivAt_id s).const_sub 1)).congr_deriv (by ring)
      exact ((hφ_deriv _).comp_hasDerivAt s (hd1.add (hsq.smul_const z))).congr_deriv (by
        simp only [F', Pi.add_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
          neg_mul]; ring))
  have hint1 : Integrable (fun z => (1 / (2 * √t)) * ⟪g (√t • x + √(1 - t) • z), x⟫_ℝ) (stdG d) :=
    (integrable_const ((1 / (2 * √t)) * (M * ‖x‖))).mono'
      (continuous_const.mul ((hg_cont.comp (continuous_const.add (continuous_const_smul _))).inner
        continuous_const)).aestronglyMeasurable (ae_of_all _ fun _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (abs_inner_grad_le hg_bdd _ _) (by positivity))
  have hint2 : Integrable (fun z => (1 / (2 * √(1 - t))) * ⟪g (√t • x + √(1 - t) • z), z⟫_ℝ)
      (stdG d) := ((integrable_norm_stdGaussian.const_mul M).const_mul _).mono'
    (continuous_const.mul ((hg_cont.comp (continuous_const.add (continuous_const_smul _))).inner
      continuous_id)).aestronglyMeasurable (ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_inner_grad_le hg_bdd _ _) (by positivity))
  refine hmain.2.congr_deriv ?_
  change ∫ z, ((1 / (2 * √t)) * ⟪g (√t • x + √(1 - t) • z), x⟫_ℝ -
    (1 / (2 * √(1 - t))) * ⟪g (√t • x + √(1 - t) • z), z⟫_ℝ) ∂(stdG d) = _
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul]; congr 1
  simp_rw [show ∀ z : Vec d, ⟪g (√t • x + √(1 - t) • z), z⟫_ℝ =
      ∑ j : Fin d, ⟪g (√t • x + √(1 - t) • z), eVec j⟫_ℝ * ⟪z, eVec j⟫_ℝ from fun z => by
    conv_lhs => arg 3; rw [euclidean_eq_sum_single z]
    simp [eVec, inner_sum, inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]]
  rw [integral_sum_finset Finset.univ fun j _ =>
    integrable_inner_grad_mul_inner hg_cont hg_bdd √(1 - t) (√t • x) _ _,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = (1 / 2 : ℝ) * ((√(1 - t))⁻¹ * _); ring

section SteinDerivHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma hasDerivAt_ouExpectation_raw {S : Ω → Vec d}
    (hS : Measurable S) (hS_norm : Integrable (fun ω => ‖S ω‖) P)
    {φ : Vec d → ℝ} {g : Vec d → Vec d} {B M : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ B) (hφ_deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (ouExpectation P S φ)
      ((1 / (2 * √t)) * (∫ ω, (∫ z, ⟪g (√t • S ω + √(1 - t) • z), S ω⟫_ℝ ∂(stdG d)) ∂P) -
        (1 / 2 : ℝ) * ∑ j : Fin d,
          ∫ ω, gaussSmoothHess g √(1 - t) (√t • S ω) (eVec j) (eVec j) ∂P) t := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun y => (hφ_deriv y).continuousAt
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg_bdd 0)
  have ht0 : 0 < t := ht.1; have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hσ : 0 < √(1 - t) := Real.sqrt_pos.mpr ht1
  have hSm : Measurable (fun ω => √t • S ω) := (continuous_const_smul √t).measurable.comp hS
  let D : ℝ → Ω → ℝ := fun s ω => (1 / (2 * √s)) * (∫ z, ⟪g (√s • S ω + √(1 - s) • z), S ω⟫_ℝ
    ∂(stdG d)) - (1 / 2 : ℝ) * ∑ j : Fin d, gaussSmoothHess g √(1 - s) (√s • S ω) (eVec j) (eVec j)
  let bound : Ω → ℝ := fun ω => (1 / (2 * √(t / 2))) * (M * ‖S ω‖) +
    (1 / 2 : ℝ) * (d : ℝ) * ((√((1 - t) / 2))⁻¹ * M * (4 / 5 : ℝ))
  have hD_meas : Measurable (D t) :=
    (measurable_const.mul ((continuous_gaussSmoothGrad hg_cont hg_bdd √(1 - t)).measurable.comp
      (hSm.prodMk hS))).sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ =>
      (continuous_gaussSmoothHess_left hg_cont hg_bdd √(1 - t) _ _).measurable.comp hSm))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (half_pos (lt_min ht0 ht1)))
    (F := fun s ω => ouSmooth φ s (S ω)) (F' := D) (bound := bound)
    (Filter.Eventually.of_forall fun s =>
      ((continuous_ouSmooth_right hφ_cont hφ_bdd s).measurable.comp hS).aestronglyMeasurable)
    ((integrable_const B).mono'
      ((continuous_ouSmooth_right hφ_cont hφ_bdd t).measurable.comp hS).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simpa [Real.norm_eq_abs] using abs_ouSmooth_le hφ_cont hφ_bdd t (S ω)))
    hD_meas.aestronglyMeasurable
    (ae_of_all _ fun ω s hs => by
      obtain ⟨hsI, hs0, hs1⟩ := ball_Ioo_bounds ht.1 ht.2 hs
      rw [Real.norm_eq_abs]
      have h1 := abs_gaussSmoothGrad_le hg_cont hg_bdd √(1 - s) (√s • S ω) (S ω)
      have h2 : |∑ j : Fin d, gaussSmoothHess g √(1 - s) (√s • S ω) (eVec j) (eVec j)| ≤
          (d : ℝ) * ((√((1 - t) / 2))⁻¹ * M * (4 / 5 : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin d =>
          (√((1 - t) / 2))⁻¹ * M * (4 / 5 : ℝ)) fun j _ => ?_).trans_eq (by simp))
        have hb := abs_gaussSmoothHess_le hg_cont hg_bdd (Real.sqrt_pos.mpr (sub_pos.mpr hsI.2))
          (√s • S ω) (eVec j) (eVec j)
        rw [PiLp.norm_single, norm_one, mul_one, mul_one] at hb
        have hinv : (√(1 - s))⁻¹ ≤ (√((1 - t) / 2))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (half_pos ht1)) (Real.sqrt_le_sqrt hs1.le)
        exact hb.trans (by gcongr)
      have hcoef1 : 1 / (2 * √s) ≤ 1 / (2 * √(t / 2)) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs0.le) (by norm_num))
      have hc1 : 0 ≤ 1 / (2 * √s) := by positivity
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      dsimp only [bound]
      have := mul_le_mul hcoef1 h1 (abs_nonneg _) (by positivity); linarith)
    (((hS_norm.const_mul M).const_mul _).add (integrable_const _))
    (ae_of_all _ fun ω s hs =>
      hasDerivAt_ouSmooth hφ_bdd hφ_deriv hg_cont hg_bdd (ball_Ioo_bounds ht.1 ht.2 hs).1 (S ω))
  have hH_jk : ∀ j : Fin d, Integrable (fun ω => gaussSmoothHess g √(1 - t) (√t • S ω)
      (eVec j) (eVec j)) P := fun j => integrable_gaussSmoothHess_of_meas hg_cont hg_bdd hσ hSm _ _
  have hD1 : Integrable (fun ω => (1 / (2 * √t)) * ∫ z, ⟪g (√t • S ω + √(1 - t) • z), S ω⟫_ℝ
      ∂(stdG d)) P := ((hS_norm.const_mul M).const_mul (1 / (2 * √t))).mono'
    (measurable_const.mul ((continuous_gaussSmoothGrad hg_cont hg_bdd √(1 - t)).measurable.comp
      (hSm.prodMk hS))).aestronglyMeasurable (ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (abs_gaussSmoothGrad_le hg_cont hg_bdd √(1 - t) _ _) (by positivity))
  have hD2 : Integrable (fun ω => (1 / 2 : ℝ) * ∑ j : Fin d, gaussSmoothHess g √(1 - t)
      (√t • S ω) (eVec j) (eVec j)) P :=
    (integrable_sum_finset Finset.univ fun j _ => hH_jk j).const_mul _
  refine hmain.2.congr_deriv ?_
  change ∫ ω, ((1 / (2 * √t)) * ∫ z, ⟪g (√t • S ω + √(1 - t) • z), S ω⟫_ℝ ∂(stdG d) -
    (1 / 2 : ℝ) * ∑ j : Fin d, gaussSmoothHess g √(1 - t) (√t • S ω) (eVec j) (eVec j)) ∂P = _
  rw [integral_sub hD1 hD2, integral_const_mul, integral_const_mul,
    integral_sum_finset Finset.univ fun j _ => hH_jk j]

omit [IsProbabilityMeasure P] in
private lemma integral_gaussSmoothGrad_loo_eq_zero {X : Fin n → Ω → Vec d}
    (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X P) {i : Fin n}
    (hX1 : Integrable (fun ω => ‖X i ω‖) P) (hm : ∫ ω, X i ω ∂P = 0)
    {g : Vec d → Vec d} {M : ℝ} (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (t : ℝ) :
    ∫ ω, (∫ z, ⟪g (√t • leaveOneOutSum X i ω + √(1 - t) • z), X i ω⟫_ℝ ∂(stdG d)) ∂P = 0 := by
  have hlm : Measurable (fun ω => √t • leaveOneOutSum X i ω) :=
    (continuous_const_smul √t).measurable.comp (Finset.measurable_sum _ fun j _ => hX j)
  rw [show (fun ω => ∫ z, ⟪g (√t • leaveOneOutSum X i ω + √(1 - t) • z), X i ω⟫_ℝ ∂(stdG d)) =
      fun ω => ∑ j : Fin d, X i ω j * ∫ z, ⟪g (√t • leaveOneOutSum X i ω + √(1 - t) • z), eVec j⟫_ℝ
        ∂(stdG d) from funext fun ω => gaussSmoothGrad_eq_sum_basis hc hb √(1 - t) _ _]
  have hterm : ∀ j : Fin d, Integrable (fun ω => X i ω j * ∫ z,
      ⟪g (√t • leaveOneOutSum X i ω + √(1 - t) • z), eVec j⟫_ℝ ∂(stdG d)) P := fun j =>
    (hX1.const_mul M).mono' (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      (hX i)).mul ((continuous_gaussSmoothGrad hc hb √(1 - t)).measurable.comp
      (hlm.prodMk measurable_const))).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |∫ z, ⟪g (√t • leaveOneOutSum X i ω + √(1 - t) • z), eVec j⟫_ℝ ∂(stdG d)| ≤ M := by
        simpa [eVec, PiLp.norm_single] using abs_gaussSmoothGrad_le hc hb √(1 - t) _ (eVec j)
      have h2 : |X i ω j| ≤ ‖X i ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X i ω) j
      exact (mul_le_mul h2 h1 (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [integral_sum_finset Finset.univ fun j _ => hterm j]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hmul := ((indepFun_leaveOneOutSum hX hi i).symm.comp
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    ((continuous_gaussSmoothGrad hc hb √(1 - t)).measurable.comp
      ((continuous_const_smul √t).measurable.prodMk
        (measurable_const (a := eVec j))))).integral_mul_eq_mul_integral
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hX i)).aestronglyMeasurable
    ((continuous_gaussSmoothGrad hc hb √(1 - t)).measurable.comp
      (hlm.prodMk measurable_const)).aestronglyMeasurable
  change ∫ ω, X i ω j * ∫ z, ⟪g (√t • leaveOneOutSum X i ω + √(1 - t) • z), eVec j⟫_ℝ ∂(stdG d) ∂P
    = (∫ ω, X i ω j ∂P) * ∫ ω, ∫ z, ⟪g (√t • leaveOneOutSum X i ω + √(1 - t) • z), eVec j⟫_ℝ
      ∂(stdG d) ∂P at hmul
  rw [hmul, show ∫ ω, X i ω j ∂P = 0 from by
    simpa [hm] using (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
      (hX1.mono' (hX i).aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)), zero_mul]

private lemma stein_anchor_eq {X : Fin n → Ω → Vec d}
    (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X P) {i : Fin n}
    (hX2 : Integrable (fun ω => ‖X i ω‖ ^ 2) P) {g : Vec d → Vec d} {M : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) {t : ℝ} (hσ : 0 < √(1 - t)) :
    ∫ ω, gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω) (X i ω) ∂P =
    ∫ ω', (∫ ω, gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω)
      (X i ω') (X i ω') ∂P) ∂P := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hlm : Measurable (fun ω => √t • leaveOneOutSum X i ω) :=
    (continuous_const_smul √t).measurable.comp (Finset.measurable_sum _ fun j _ => hX j)
  have hH : ∀ j k : Fin d, Integrable (fun ω => gaussSmoothHess g √(1 - t)
      (√t • leaveOneOutSum X i ω) (eVec j) (eVec k)) P := fun j k =>
    integrable_gaussSmoothHess_of_meas hc hb hσ hlm _ _
  have hprod : ∀ j k : Fin d, Integrable (fun ω => (X i ω j * X i ω k) * gaussSmoothHess g √(1 - t)
      (√t • leaveOneOutSum X i ω) (eVec j) (eVec k)) P := fun j k =>
    (hX2.const_mul ((√(1 - t))⁻¹ * M * (4 / 5 : ℝ))).mono'
      ((integrable_coord_mul (hX i) hX2 j k).aestronglyMeasurable.mul
        (hH j k).aestronglyMeasurable) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
      have h1 : |gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (eVec j) (eVec k)| ≤
          (√(1 - t))⁻¹ * M * (4 / 5 : ℝ) := by
        simpa [eVec, PiLp.norm_single] using abs_gaussSmoothHess_le hc hb hσ _ (eVec j) (eVec k)
      have h2 := mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X i ω) j)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X i ω) k)
        (abs_nonneg _) (norm_nonneg _)
      exact (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans_eq (by ring))
  rw [double_integral_gaussSmoothHess_eq hc hb hσ hlm (hX i) hX2,
    show (fun ω => gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω) (X i ω)) =
      fun ω => ∑ j : Fin d, ∑ k : Fin d, (X i ω j * X i ω k) * gaussSmoothHess g √(1 - t)
        (√t • leaveOneOutSum X i ω) (eVec j) (eVec k) from
      funext fun ω => gaussSmoothHess_eq_sum_basis hc hb _ _ _,
    integral_sum_finset Finset.univ fun j _ =>
      integrable_sum_finset Finset.univ fun k _ => hprod j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sum_finset Finset.univ fun k _ => hprod j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact ((indepFun_leaveOneOutSum hX hi i).symm.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable)
    ((continuous_gaussSmoothHess_left hc hb √(1 - t) (eVec j) (eVec k)).measurable.comp
      (continuous_const_smul √t).measurable)).integral_mul_eq_mul_integral
    (integrable_coord_mul (hX i) hX2 j k).aestronglyMeasurable (hH j k).aestronglyMeasurable

private lemma stein_cov_sum_eq {X : Fin n → Ω → Vec d}
    (hX : ∀ i, Measurable (X i)) (hX2 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) P)
    (hcov : ∀ j k : Fin d,
      (∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) j k)
    {g : Vec d → Vec d} {M : ℝ} (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) {t : ℝ}
    (hσ : 0 < √(1 - t)) :
    ∑ i : Fin n, ∫ ω', (∫ ω, gaussSmoothHess g √(1 - t) (√t • ∑ m, X m ω) (X i ω') (X i ω') ∂P) ∂P
      = ∑ j : Fin d, ∫ ω, gaussSmoothHess g √(1 - t) (√t • ∑ m, X m ω) (eVec j) (eVec j) ∂P := by
  have hSm : Measurable (fun ω => √t • ∑ m : Fin n, X m ω) :=
    (continuous_const_smul √t).measurable.comp (Finset.measurable_sum Finset.univ fun m _ => hX m)
  simp_rw [fun i => double_integral_gaussSmoothHess_eq hc hb hσ hSm (hX i) (hX2 i)]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
  rw [show ∑ k : Fin d, ∑ i : Fin n, (∫ ω', X i ω' j * X i ω' k ∂P) *
        ∫ ω, gaussSmoothHess g √(1 - t) (√t • ∑ m, X m ω) (eVec j) (eVec k) ∂P =
      ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) j k *
        ∫ ω, gaussSmoothHess g √(1 - t) (√t • ∑ m, X m ω) (eVec j) (eVec k) ∂P from
    Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, hcov j k]]
  simp [Matrix.one_apply, ite_mul]

end SteinDerivHelpers

/-- Exact Stein–leave-one-out derivative identity for `ouExpectation` on `(0, 1)`. -/
theorem hasDerivAt_ouExpectation_stein {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X P)
    (hX_int : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_cov : ∀ j k : Fin d,
      (∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) j k)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B M : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ B) (hφ_deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (ouExpectation P (fun ω => ∑ i : Fin n, X i ω) φ)
      ((1 / 2 : ℝ) * ∑ i : Fin n, steinTerm P X g t i) t := by
  have hσ : 0 < √(1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  let S : Ω → Vec d := fun ω => ∑ i : Fin n, X i ω
  have hS : Measurable S := Finset.measurable_sum Finset.univ fun i _ => hX_meas i
  have hSm : Measurable (fun ω => √t • S ω) := (continuous_const_smul √t).measurable.comp hS
  have hlm : ∀ i, Measurable (fun ω => √t • leaveOneOutSum X i ω) := fun i =>
    (continuous_const_smul √t).measurable.comp (Finset.measurable_sum _ fun j _ => hX_meas j)
  have hX1 : ∀ i, Integrable (fun ω => ‖X i ω‖) P := fun i =>
    integrable_norm_of_pow_three (hX_meas i) (hX_int i)
  have hX2 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) P := fun i =>
    integrable_norm_sq_of_pow_three (hX_meas i) (hX_int i)
  have hS_norm : Integrable (fun ω => ‖S ω‖) P :=
    (integrable_sum_finset Finset.univ fun i _ => hX1 i).mono'
      (continuous_norm.measurable.comp hS).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_sum_le _ _)
  have hraw := hasDerivAt_ouExpectation_raw hS hS_norm hφ_bdd hφ_deriv hg_cont hg_bdd ht
  let G : Vec d → Vec d → ℝ := fun y v => ∫ z, ⟪g (y + √(1 - t) • z), v⟫_ℝ ∂(stdG d)
  have hG_int : ∀ (Y : Ω → Vec d), Measurable Y → ∀ i, Integrable (fun ω => G (Y ω) (X i ω)) P :=
    fun Y hY i => ((hX1 i).const_mul M).mono'
      ((continuous_gaussSmoothGrad hg_cont hg_bdd √(1 - t)).measurable.comp
        (hY.prodMk (hX_meas i))).aestronglyMeasurable (ae_of_all _ fun _ => by
        rw [Real.norm_eq_abs]; exact abs_gaussSmoothGrad_le hg_cont hg_bdd _ _ _)
  have hFTC : ∀ i ω, G (√t • S ω) (X i ω) - G (√t • leaveOneOutSum X i ω) (X i ω) =
      √t * ∫ θ in (0 : ℝ)..1, gaussSmoothHess g √(1 - t)
        (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω) (X i ω) (X i ω) := fun i ω => by
    have hsum : S ω = leaveOneOutSum X i ω + X i ω :=
      (Finset.sum_erase_add Finset.univ (fun j => X j ω) (Finset.mem_univ i)).symm
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r => G (√t • leaveOneOutSum X i ω + r • (√t • X i ω)) (X i ω))
          (√t * gaussSmoothHess g √(1 - t)
            (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω) (X i ω) (X i ω)) θ := fun θ _ => by
      have hd := hasDerivAt_gaussSmooth_grad hg_cont hg_bdd hσ
        (√t • leaveOneOutSum X i ω) (X i ω) (√t • X i ω) θ
      rwa [smul_smul, gaussSmoothHess_smul_right] at hd
    have hcθ : Continuous (fun θ : ℝ => √t * gaussSmoothHess g √(1 - t)
        (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω) (X i ω) (X i ω)) :=
      continuous_const.mul ((continuous_gaussSmoothHess_left hg_cont hg_bdd √(1 - t) _ _).comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcθ.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hint
    rw [hsum, smul_add]; simpa [one_smul, zero_smul] using hint.symm
  have hH_outer : ∀ (Y : Ω → Vec d), Measurable Y → ∀ i,
      Integrable (fun ω' => ∫ ω, gaussSmoothHess g √(1 - t) (Y ω) (X i ω') (X i ω') ∂P) P :=
    fun Y hY i => by
      rw [show (fun ω' => ∫ ω, gaussSmoothHess g √(1 - t) (Y ω) (X i ω') (X i ω') ∂P) = fun ω' =>
          ∑ j : Fin d, ∑ k : Fin d, (X i ω' j * X i ω' k) * ∫ ω, gaussSmoothHess g √(1 - t) (Y ω)
            (eVec j) (eVec k) ∂P from
        funext fun ω' => integral_gaussSmoothHess_eq_sum_basis hg_cont hg_bdd hσ hY (X i ω')]
      exact integrable_sum_finset Finset.univ fun j _ =>
        integrable_sum_finset Finset.univ fun k _ =>
          (integrable_coord_mul (hX_meas i) (hX2 i) j k).mul_const _
  have hT1 : (1 / (2 * √t)) * (∫ ω, G (√t • S ω) (S ω) ∂P) = (1 / 2 : ℝ) * ∑ i : Fin n, ∫ ω,
      (∫ θ in (0 : ℝ)..1, gaussSmoothHess g √(1 - t)
        (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω) (X i ω) (X i ω)) ∂P := by
    rw [show (fun ω => G (√t • S ω) (S ω)) = fun ω => ∑ i : Fin n, G (√t • S ω) (X i ω) from
      funext fun ω => by
        dsimp only [G, S]; simp_rw [inner_sum]
        exact integral_sum_finset Finset.univ fun i _ =>
          (integrable_const (M * ‖X i ω‖)).mono' ((hg_cont.comp (continuous_const.add
            (continuous_const_smul _))).inner continuous_const).aestronglyMeasurable
            (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_inner_grad_le hg_bdd _ _),
      integral_sum_finset Finset.univ fun i _ => hG_int _ hSm i, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ∫ ω, G (√t • S ω) (X i ω) ∂P =
        ∫ ω, (G (√t • S ω) (X i ω) - G (√t • leaveOneOutSum X i ω) (X i ω)) ∂P from by
      rw [integral_sub (hG_int _ hSm i) (hG_int _ (hlm i) i),
        integral_gaussSmoothGrad_loo_eq_zero hX_meas h_indep (hX1 i) (h_mean i) hg_cont hg_bdd t,
        sub_zero]]
    simp_rw [hFTC i]; rw [integral_const_mul]
    have hrt : √t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'; field_simp
  refine hraw.congr_deriv ?_
  rw [show (1 / (2 * √t)) * (∫ ω, ∫ z, ⟪g (√t • S ω + √(1 - t) • z), S ω⟫_ℝ ∂(stdG d) ∂P) =
      (1 / (2 * √t)) * ∫ ω, G (√t • S ω) (S ω) ∂P from rfl, hT1,
    ← stein_cov_sum_eq hX_meas hX2 h_cov hg_cont hg_bdd hσ, ← mul_sub]
  congr 1; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hH_self : Integrable (fun ω => gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω)
      (X i ω) (X i ω)) P := ((hX2 i).const_mul ((√(1 - t))⁻¹ * M * (4 / 5 : ℝ))).mono'
    ((continuous_gaussSmoothHess_triple hg_cont hg_bdd √(1 - t)).measurable.comp
      ((hlm i).prodMk (hX_meas i))).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      linarith [abs_gaussSmoothHess_le hg_cont hg_bdd hσ (√t • leaveOneOutSum X i ω)
        (X i ω) (X i ω), show (√(1 - t))⁻¹ * M * (4 / 5 : ℝ) * ‖X i ω‖ * ‖X i ω‖ =
          (√(1 - t))⁻¹ * M * (4 / 5 : ℝ) * ‖X i ω‖ ^ 2 by ring])
  have hH_theta : Integrable (fun ω => ∫ θ in (0 : ℝ)..1, gaussSmoothHess g √(1 - t)
      (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω) (X i ω) (X i ω)) P := by
    rw [show (fun ω => ∫ θ in (0 : ℝ)..1, gaussSmoothHess g √(1 - t)
        (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω) (X i ω) (X i ω)) =
        fun ω => (√t)⁻¹ * (G (√t • S ω) (X i ω) - G (√t • leaveOneOutSum X i ω) (X i ω)) from
      funext fun ω => by rw [hFTC i ω, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr ht.1).ne']]
    exact ((hG_int _ hSm i).sub (hG_int _ (hlm i) i)).const_mul _
  have hpart1 : ∫ ω, (∫ θ in (0 : ℝ)..1, (gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω +
        (θ * √t) • X i ω) (X i ω) (X i ω) -
        gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω) (X i ω))) ∂P =
      (∫ ω, (∫ θ in (0 : ℝ)..1, gaussSmoothHess g √(1 - t)
        (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω) (X i ω) (X i ω)) ∂P) -
      ∫ ω, gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω) (X i ω) ∂P := by
    rw [show (fun ω => ∫ θ in (0 : ℝ)..1, (gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω +
        (θ * √t) • X i ω) (X i ω) (X i ω) -
        gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω) (X i ω))) = fun ω =>
        (∫ θ in (0 : ℝ)..1, gaussSmoothHess g √(1 - t)
          (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω) (X i ω) (X i ω)) -
        gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω) (X i ω) from
      funext fun ω => by
        have hcθ : Continuous (fun θ : ℝ => gaussSmoothHess g √(1 - t)
            (√t • leaveOneOutSum X i ω + (θ * √t) • X i ω) (X i ω) (X i ω)) :=
          (continuous_gaussSmoothHess_left hg_cont hg_bdd √(1 - t) (X i ω) (X i ω)).comp
            (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
        rw [intervalIntegral.integral_sub (hcθ.intervalIntegrable 0 1) intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, one_smul]]
    exact integral_sub hH_theta hH_self
  have hpart2 : ∫ ω', (∫ ω, (gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω + √t • X i ω)
        (X i ω') (X i ω') -
        gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω') (X i ω')) ∂P) ∂P =
      (∫ ω', (∫ ω, gaussSmoothHess g √(1 - t) (√t • S ω) (X i ω') (X i ω') ∂P) ∂P) -
      ∫ ω', (∫ ω, gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω)
        (X i ω') (X i ω') ∂P) ∂P := by
    simp_rw [show ∀ ω, √t • leaveOneOutSum X i ω + √t • X i ω = √t • S ω from fun ω => by
      dsimp only [leaveOneOutSum, S]
      rw [← smul_add, Finset.sum_erase_add Finset.univ (fun j => X j ω) (Finset.mem_univ i)]]
    rw [show (fun ω' => ∫ ω, (gaussSmoothHess g √(1 - t) (√t • S ω) (X i ω') (X i ω') -
        gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω') (X i ω')) ∂P) = fun ω' =>
        (∫ ω, gaussSmoothHess g √(1 - t) (√t • S ω) (X i ω') (X i ω') ∂P) -
        ∫ ω, gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω') (X i ω') ∂P from
      funext fun ω' => integral_sub
        (integrable_gaussSmoothHess_of_meas hg_cont hg_bdd hσ hSm (X i ω') (X i ω'))
        (integrable_gaussSmoothHess_of_meas hg_cont hg_bdd hσ (hlm i) (X i ω') (X i ω'))]
    exact integral_sub (hH_outer _ hSm i) (hH_outer _ (hlm i) i)
  unfold steinTerm
  rw [hpart1, hpart2, stein_anchor_eq hX_meas h_indep (hX2 i) hg_cont hg_bdd hσ]; ring

/-! ### Section 5: Moment Product Inequality and Stein Term Bounds -/

/-- Elementary moment product inequality `(E ‖Y‖) * (E ‖Y‖^2) ≤ E ‖Y‖^3` on a probability space. -/
theorem integral_norm_mul_integral_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_int : Integrable (fun ω => ‖Y ω‖ ^ 3) P) :
    (∫ ω, ‖Y ω‖ ∂P) * (∫ ω, ‖Y ω‖ ^ 2 ∂P) ≤ ∫ ω, ‖Y ω‖ ^ 3 ∂P := by
  have h1 := integrable_norm_of_pow_three hY_meas hY_int
  have h2 := integrable_norm_sq_of_pow_three hY_meas hY_int
  have hstep1 : ∀ ω', (∫ ω, ‖Y ω‖ ∂P) * ‖Y ω'‖ ^ 2 + ‖Y ω'‖ * (∫ ω, ‖Y ω‖ ^ 2 ∂P) ≤
      (∫ ω, ‖Y ω‖ ^ 3 ∂P) + ‖Y ω'‖ ^ 3 := fun ω' => by
    have hm := integral_mono ((h1.mul_const (‖Y ω'‖ ^ 2)).add (h2.const_mul ‖Y ω'‖))
      (hY_int.add (integrable_const (‖Y ω'‖ ^ 3))) fun ω => by
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖Y ω‖ - ‖Y ω'‖), norm_nonneg (Y ω), norm_nonneg (Y ω')]
    dsimp only [Pi.add_apply] at hm
    rwa [integral_add (h1.mul_const _) (h2.const_mul _), integral_mul_const, integral_const_mul,
      integral_add hY_int (integrable_const _), integral_const, probReal_univ, one_smul] at hm
  have hm2 := integral_mono ((h2.const_mul (∫ ω, ‖Y ω‖ ∂P)).add (h1.mul_const (∫ ω, ‖Y ω‖ ^ 2 ∂P)))
    ((integrable_const (∫ ω, ‖Y ω‖ ^ 3 ∂P)).add hY_int) hstep1
  dsimp only [Pi.add_apply] at hm2
  rw [integral_add (h2.const_mul _) (h1.mul_const _), integral_const_mul, integral_mul_const,
    integral_add (integrable_const _) hY_int, integral_const, probReal_univ, one_smul] at hm2
  linarith

section SteinHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma abs_steinTerm_partA_le {X : Fin n → Ω → Vec d}
    (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X P) {i : Fin n}
    (hX3 : Integrable (fun ω => ‖X i ω‖ ^ 3) P) {g : Vec d → Vec d} {M t C : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ (c : ℝ), 0 ≤ c → ∀ (u v : Vec d),
      |∫ x, (gaussSmoothHess g √(1 - t) (√t • x + (c * √t) • u) v v -
          gaussSmoothHess g √(1 - t) (√t • x) v v) ∂(P.map (leaveOneOutSum X i))| ≤
        C * c * ‖u‖ * ‖v‖ ^ 2) :
    |∫ ω, (∫ θ in (0 : ℝ)..1, (gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω +
        (θ * √t) • X i ω) (X i ω) (X i ω) -
        gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω) (X i ω))) ∂P| ≤
      (1 / 2 : ℝ) * C * (∫ ω, ‖X i ω‖ ^ 3 ∂P) := by
  have hσ : 0 < √(1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hloo : Measurable (leaveOneOutSum X i) := Finset.measurable_sum _ fun j _ => hX j
  let W_law := P.map (leaveOneOutSum X i); let μ_i := P.map (X i)
  have : IsProbabilityMeasure W_law := isProb_map hloo
  have : IsProbabilityMeasure μ_i := isProb_map (hX i)
  have hpm : P.map (fun ω => (leaveOneOutSum X i ω, X i ω)) = W_law.prod μ_i :=
    (indepFun_iff_map_prod_eq_prod_map_map hloo.aemeasurable (hX i).aemeasurable).mp
      (indepFun_leaveOneOutSum hX hi i)
  let K0 : ℝ := 2 * ((√(1 - t))⁻¹ * M * (4 / 5 : ℝ)); have hK0 : 0 ≤ K0 := by positivity
  let Hdiff : ℝ → Vec d → Vec d → ℝ := fun c x v =>
    gaussSmoothHess g √(1 - t) (√t • x + (c * √t) • v) v v - gaussSmoothHess g √(1 - t) (√t • x) v v
  have hH_abs : ∀ c x v, |Hdiff c x v| ≤ K0 * ‖v‖ ^ 2 := fun c x v => (abs_sub _ _).trans (by
    have := abs_gaussSmoothHess_le hc hb hσ (√t • x + (c * √t) • v) v v
    have := abs_gaussSmoothHess_le hc hb hσ (√t • x) v v; dsimp only [K0]; nlinarith)
  have hH_cont : Continuous (fun q : ℝ × Vec d × Vec d => Hdiff q.1 q.2.1 q.2.2) := by
    have hq1 : Continuous (fun q : ℝ × Vec d × Vec d => √t • q.2.1) :=
      (continuous_const_smul √t).comp (continuous_fst.comp continuous_snd)
    have hq2 : Continuous (fun q : ℝ × Vec d × Vec d => (q.1 * √t) • q.2.2) :=
      (continuous_fst.mul continuous_const).smul (continuous_snd.comp continuous_snd)
    have hq3 : Continuous (fun q : ℝ × Vec d × Vec d => q.2.2) := continuous_snd.comp continuous_snd
    exact (continuous_gaussSmoothHess_comp hc hb √(1 - t) (hq1.add hq2) hq3).sub
      (continuous_gaussSmoothHess_comp hc hb √(1 - t) hq1 hq3)
  let FA : Vec d × Vec d → ℝ := fun p => ∫ θ in (0 : ℝ)..1, Hdiff θ p.1 p.2
  have hFA_cont : Continuous FA := by
    rw [show FA = fun p => ∫ θ in Set.Ioc (0 : ℝ) 1, Hdiff θ p.1 p.2 ∂volume from
      funext fun p => by simp [FA, intervalIntegral.integral_of_le zero_le_one]]
    refine continuous_iff_continuousAt.mpr fun p₀ => continuousAt_of_dominated
      (bound := fun _ => K0 * (‖p₀.2‖ + 1) ^ 2)
      (Filter.Eventually.of_forall fun _ =>
        (hH_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.mono (Metric.ball_mem_nhds p₀ one_pos) fun p hp => ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs]
        have hp2 : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
          have hd : dist p.2 p₀.2 < 1 :=
            (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using Metric.mem_ball.mp hp)
          rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le p.2 p₀.2]
        exact (hH_abs θ p.1 p.2).trans (by gcongr)) (integrable_const _)
      (ae_of_all _ fun _ => (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousAt)
  have hFA_int : Integrable FA (W_law.prod μ_i) :=
    (((integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      (hX i).aemeasurable).mpr (integrable_norm_sq_of_pow_three (hX i) hX3)).comp_snd
      (μ := W_law) |>.const_mul K0).mono' hFA_cont.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
          ((intervalIntegral.integral_mono_on zero_le_one
            ((hH_cont.comp (continuous_id.prodMk continuous_const)).abs.intervalIntegrable 0 1)
            intervalIntegrable_const fun θ _ => hH_abs θ p.1 p.2).trans_eq (by simp)))
  change |∫ ω, FA (leaveOneOutSum X i ω, X i ω) ∂P| ≤ _
  rw [show ∫ ω, FA (leaveOneOutSum X i ω, X i ω) ∂P = ∫ p, FA p ∂(W_law.prod μ_i) from by
    rw [← hpm, integral_map (hloo.prodMk (hX i)).aemeasurable hFA_cont.aestronglyMeasurable],
    integral_prod_symm _ hFA_int]
  have hinner : ∀ v : Vec d, |∫ x, FA (x, v) ∂W_law| ≤ (1 / 2 : ℝ) * C * ‖v‖ ^ 3 := fun v => by
    rw [show ∫ x, FA (x, v) ∂W_law = ∫ θ in (0 : ℝ)..1, (∫ x, Hdiff θ x v ∂W_law) from by
      simp_rw [FA, intervalIntegral.integral_of_le zero_le_one]
      exact integral_integral_swap ((integrable_const (K0 * ‖v‖ ^ 2)).mono'
        (hH_cont.comp (continuous_snd.prodMk (continuous_fst.prodMk
          continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun q => by
          simpa [Real.norm_eq_abs, Function.uncurry] using hH_abs q.2 q.1 v))]
    have hcont_θ : Continuous (fun θ => ∫ x, Hdiff θ x v ∂W_law) :=
      continuous_of_dominated (bound := fun _ => K0 * ‖v‖ ^ 2)
        (fun _ => ((continuous_gaussSmoothHess_comp hc hb √(1 - t)
          ((continuous_const_smul √t).add continuous_const) continuous_const).sub
          (continuous_gaussSmoothHess_comp hc hb √(1 - t)
            (continuous_const_smul √t) continuous_const)).aestronglyMeasurable)
        (fun θ => ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hH_abs θ x v)
        (integrable_const _) (ae_of_all _ fun _ => (continuous_gaussSmoothHess_comp hc hb √(1 - t)
          (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
          continuous_const).sub continuous_const)
    exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one (hcont_θ.abs.intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun θ : ℝ => C * θ * ‖v‖ * ‖v‖ ^ 2).intervalIntegrable 0 1)
        fun θ hθ => hbound θ hθ.1 v v).trans_eq (by
          rw [show (fun θ : ℝ => C * θ * ‖v‖ * ‖v‖ ^ 2) = fun θ => (C * ‖v‖ ^ 3) * θ from
            funext fun θ => by ring, intervalIntegral.integral_const_mul, integral_id]
          norm_num; ring))
  exact abs_integral_le_integral_abs.trans ((integral_mono hFA_int.integral_prod_right.abs
    (((integrable_map_measure (continuous_norm.pow 3).aestronglyMeasurable
      (hX i).aemeasurable).mpr hX3).const_mul _) hinner).trans_eq (by
    rw [integral_const_mul]; simp only [Pi.pow_apply]
    rw [integral_map (hX i).aemeasurable
      (f := fun v : Vec d => ‖v‖ ^ 3) (continuous_norm.pow 3).aestronglyMeasurable]))

private lemma abs_steinTerm_partB_le {X : Fin n → Ω → Vec d}
    (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X P) {i : Fin n}
    (hX3 : Integrable (fun ω => ‖X i ω‖ ^ 3) P) {g : Vec d → Vec d} {M t C : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 ≤ C)
    (hbound : ∀ (u v : Vec d),
      |∫ x, (gaussSmoothHess g √(1 - t) (√t • x + √t • u) v v -
          gaussSmoothHess g √(1 - t) (√t • x) v v) ∂(P.map (leaveOneOutSum X i))| ≤
        C * ‖u‖ * ‖v‖ ^ 2) :
    |∫ ω', (∫ ω, (gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω + √t • X i ω)
        (X i ω') (X i ω') -
      gaussSmoothHess g √(1 - t) (√t • leaveOneOutSum X i ω) (X i ω') (X i ω')) ∂P) ∂P| ≤
      C * (∫ ω, ‖X i ω‖ ^ 3 ∂P) := by
  have hσ : 0 < √(1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hloo : Measurable (leaveOneOutSum X i) := Finset.measurable_sum _ fun j _ => hX j
  have hX1 := integrable_norm_of_pow_three (hX i) hX3
  have hX2 := integrable_norm_sq_of_pow_three (hX i) hX3
  let W_law := P.map (leaveOneOutSum X i); let μ_i := P.map (X i)
  have : IsProbabilityMeasure W_law := isProb_map hloo
  have : IsProbabilityMeasure μ_i := isProb_map (hX i)
  have hpm : P.map (fun ω => (leaveOneOutSum X i ω, X i ω)) = W_law.prod μ_i :=
    (indepFun_iff_map_prod_eq_prod_map_map hloo.aemeasurable (hX i).aemeasurable).mp
      (indepFun_leaveOneOutSum hX hi i)
  let K0 : ℝ := 2 * ((√(1 - t))⁻¹ * M * (4 / 5 : ℝ)); have hK0 : 0 ≤ K0 := by positivity
  let H1 : Vec d → Vec d → Vec d → ℝ := fun x u v =>
    gaussSmoothHess g √(1 - t) (√t • x + √t • u) v v - gaussSmoothHess g √(1 - t) (√t • x) v v
  have hH_abs : ∀ x u v, |H1 x u v| ≤ K0 * ‖v‖ ^ 2 := fun x u v => (abs_sub _ _).trans (by
    have := abs_gaussSmoothHess_le hc hb hσ (√t • x + √t • u) v v
    have := abs_gaussSmoothHess_le hc hb hσ (√t • x) v v; dsimp only [K0]; nlinarith)
  have hH_cont : Continuous (fun q : Vec d × Vec d × Vec d => H1 q.1 q.2.1 q.2.2) := by
    have hq1 : Continuous (fun q : Vec d × Vec d × Vec d => √t • q.1) :=
      (continuous_const_smul √t).comp continuous_fst
    have hq2 : Continuous (fun q : Vec d × Vec d × Vec d => √t • q.2.1) :=
      (continuous_const_smul √t).comp (continuous_fst.comp continuous_snd)
    have hq3 : Continuous (fun q : Vec d × Vec d × Vec d => q.2.2) :=
      continuous_snd.comp continuous_snd
    exact (continuous_gaussSmoothHess_comp hc hb √(1 - t) (hq1.add hq2) hq3).sub
      (continuous_gaussSmoothHess_comp hc hb √(1 - t) hq1 hq3)
  have hinner : ∀ v : Vec d, |∫ ω, H1 (leaveOneOutSum X i ω) (X i ω) v ∂P| ≤
      C * (∫ ω, ‖X i ω‖ ∂P) * ‖v‖ ^ 2 := fun v => by
    have hFBc : Continuous (fun p : Vec d × Vec d => H1 p.1 p.2 v) :=
      (continuous_gaussSmoothHess_comp hc hb √(1 - t)
        (((continuous_const_smul √t).comp continuous_fst).add
          ((continuous_const_smul √t).comp continuous_snd)) continuous_const).sub
      (continuous_gaussSmoothHess_comp hc hb √(1 - t)
        ((continuous_const_smul √t).comp continuous_fst) continuous_const)
    have hFBi : Integrable (fun p => H1 p.1 p.2 v) (W_law.prod μ_i) :=
      (integrable_const (K0 * ‖v‖ ^ 2)).mono' hFBc.aestronglyMeasurable
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hH_abs p.1 p.2 v)
    rw [show ∫ ω, H1 (leaveOneOutSum X i ω) (X i ω) v ∂P =
        ∫ p, H1 p.1 p.2 v ∂(W_law.prod μ_i) from by
      rw [← hpm, integral_map (hloo.prodMk (hX i)).aemeasurable hFBc.aestronglyMeasurable],
      integral_prod_symm _ hFBi]
    exact abs_integral_le_integral_abs.trans ((integral_mono hFBi.integral_prod_right.abs
      (by
        simpa only [mul_assoc] using (((integrable_map_measure continuous_norm.aestronglyMeasurable
          (hX i).aemeasurable).mpr hX1).mul_const (‖v‖ ^ 2)).const_mul C)
      fun u => hbound u v).trans_eq (by
        rw [show (fun u : Vec d => C * ‖u‖ * ‖v‖ ^ 2) = fun u => (C * ‖v‖ ^ 2) * ‖u‖ from
          funext fun u => by ring, integral_const_mul,
          integral_map (hX i).aemeasurable continuous_norm.aestronglyMeasurable]; ring))
  have hB_cont : Continuous (fun v : Vec d => ∫ ω, H1 (leaveOneOutSum X i ω) (X i ω) v ∂P) :=
    continuous_iff_continuousAt.mpr fun v₀ => continuousAt_of_dominated
      (bound := fun _ => K0 * (‖v₀‖ + 1) ^ 2)
      (Filter.Eventually.of_forall fun _ => (hH_cont.measurable.comp
        (hloo.prodMk ((hX i).prodMk measurable_const))).aestronglyMeasurable)
      (Filter.Eventually.mono (Metric.ball_mem_nhds v₀ one_pos) fun v hv => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        have hvR : ‖v‖ ≤ ‖v₀‖ + 1 := by
          have := Metric.mem_ball.mp hv; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le v v₀]
        exact (hH_abs (leaveOneOutSum X i ω) (X i ω) v).trans (by gcongr)) (integrable_const _)
      (ae_of_all _ fun _ => (hH_cont.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).continuousAt)
  change |∫ ω', (∫ ω, H1 (leaveOneOutSum X i ω) (X i ω) (X i ω') ∂P) ∂P| ≤ _
  refine (abs_integral_le_integral_abs.trans (integral_mono
    ((hX2.const_mul (C * ∫ ω, ‖X i ω‖ ∂P)).mono'
      (hB_cont.abs.measurable.comp (hX i)).aestronglyMeasurable
      (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs, abs_abs]; exact hinner (X i ω')))
    (hX2.const_mul _) fun ω' => hinner (X i ω'))).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_norm_mul_integral_norm_sq_le (hX i) hX3) hC

private lemma abs_steinTerm_le_of_hess_sub_bound {X : Fin n → Ω → Vec d}
    (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X P) {i : Fin n}
    (hX3 : Integrable (fun ω => ‖X i ω‖ ^ 3) P) {g : Vec d → Vec d} {M t C : ℝ}
    (hc : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 ≤ C)
    (hbound : ∀ (c : ℝ), 0 ≤ c → ∀ (u v : Vec d),
      |∫ x, (gaussSmoothHess g √(1 - t) (√t • x + (c * √t) • u) v v -
          gaussSmoothHess g √(1 - t) (√t • x) v v) ∂(P.map (leaveOneOutSum X i))| ≤
        C * c * ‖u‖ * ‖v‖ ^ 2) :
    |steinTerm P X g t i| ≤ (3 / 2 : ℝ) * C * (∫ ω, ‖X i ω‖ ^ 3 ∂P) := by
  have hA := abs_steinTerm_partA_le hX hi hX3 hc hb ht hbound
  have hB := abs_steinTerm_partB_le hX hi hX3 hc hb ht hC fun u v => by
    simpa only [one_mul, mul_one] using hbound 1 zero_le_one u v
  unfold steinTerm; exact (abs_sub _ _).trans ((add_le_add hA hB).trans_eq (by ring))

end SteinHelpers

/-- Small-scale bound on `|steinTerm P X g t i|` via Lipschitz regularity and convex outer
Gaussian shells. -/
theorem abs_steinTerm_le_small {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ j, Measurable (X j)) (h_indep : iIndepFun X P) {i : Fin n}
    (hX_int : Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L M ε : ℝ}
    (hL : 0 ≤ L) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_meas : MeasurableSet K)
    (hε : 0 < ε) (hg_supp : ∀ x, x ∉ Metric.thickening ε K \ K → g x = 0)
    {S_i : Matrix (Fin d) (Fin d) ℝ} (hS_i : S_i.PosDef) {α₀ D_i : ℝ}
    (hα_bound : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S_i)⁻¹‖ ≤ α₀) (hD_i : 0 ≤ D_i)
    (hΔ : ∀ C : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ C → MeasurableSet C →
      |(P.map (leaveOneOutSum X i)).real C - (multivariateGaussian 0 S_i).real C| ≤ D_i)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |steinTerm P X g t i| ≤
      (12 / 5 : ℝ) * (√(1 - t))⁻¹ * L *
        (5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε + 2 * D_i) * (∫ ω, ‖X i ω‖ ^ 3 ∂P) := by
  have hg_cont : Continuous g := (LipschitzWith.of_dist_le_mul (K := (⟨L, hL⟩ : ℝ≥0)) fun x y => by
    change dist (g x) (g y) ≤ L * dist x y; simpa [dist_eq_norm] using hg_lip x y).continuous
  have : IsProbabilityMeasure (P.map (leaveOneOutSum X i)) :=
    isProb_map (Finset.measurable_sum _ fun j _ => hX_meas j)
  have hσ : 0 < √(1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hα₀ : 0 ≤ α₀ := (norm_nonneg _).trans hα_bound
  have hrt_pos : 0 < √t := Real.sqrt_pos.mpr ht.1
  have hrt_le : √t ≤ 1 := by rw [Real.sqrt_le_one]; exact ht.2.le
  let C : ℝ := (8 / 5 : ℝ) * (√(1 - t))⁻¹ * L * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε + 2 * D_i)
  have hmain := abs_steinTerm_le_of_hess_sub_bound hX_meas h_indep hX_int hg_cont hg_bdd ht
    (by positivity : 0 ≤ C) fun c hc u v => by
      have hb := abs_integral_gaussSmoothHess_sub_le_of_lip_shell hL hg_lip hg_bdd hK_conv hK_meas
        hε hg_supp hS_i (P.map (leaveOneOutSum X i)) hΔ ht.1 hσ 0 ((c * √t) • u) v
      simp only [add_zero] at hb; refine hb.trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hrt_pos.le)]
      set αS := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S_i)⁻¹‖
      have hf : √t * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * (αS * ε / √t) + 2 * D_i) ≤
          5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε + 2 * D_i := by
        rw [show √t * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * (αS * ε / √t) + 2 * D_i) =
            5 * (d : ℝ) ^ (1 / 4 : ℝ) * αS * ε + 2 * √t * D_i from by field_simp [hrt_pos.ne']]
        have : 5 * (d : ℝ) ^ (1 / 4 : ℝ) * αS * ε ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε := by gcongr
        nlinarith
      refine (le_of_eq (by ring : (√(1 - t))⁻¹ * L * (c * √t * ‖u‖) * (4 / 5 : ℝ) * ‖v‖ ^ 2 * 2 *
          (5 * (d : ℝ) ^ (1 / 4 : ℝ) * (αS * ε / √t) + 2 * D_i) = (8 / 5 : ℝ) * (√(1 - t))⁻¹ * L *
          c * ‖u‖ * ‖v‖ ^ 2 *
            (√t * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * (αS * ε / √t) + 2 * D_i)))).trans ?_
      exact (by gcongr : (8 / 5 : ℝ) * (√(1 - t))⁻¹ * L * c * ‖u‖ * ‖v‖ ^ 2 *
          (√t * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * (αS * ε / √t) + 2 * D_i)) ≤
        (8 / 5 : ℝ) * (√(1 - t))⁻¹ * L * c * ‖u‖ * ‖v‖ ^ 2 *
          (5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε + 2 * D_i)).trans_eq (by dsimp only [C]; ring)
  exact hmain.trans_eq (by dsimp only [C]; ring)

section ThirdDerivHelpers
variable {d : ℕ}

private lemma continuous_hermite3Mixed (u v : Vec d) :
    Continuous (fun z => hermite3Mixed z u v) := by
  change Continuous fun z => ⟪z, u⟫_ℝ * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2) - 2 * ⟪u, v⟫_ℝ * ⟪z, v⟫_ℝ
  fun_prop

private lemma integrable_abs_hermite3Mixed (u v : Vec d) :
    Integrable (fun z => |hermite3Mixed z u v|) (stdG d) := by
  refine ((((memLp_inner_stdGaussian u 3).integrable_norm_pow (by norm_num)).add
      ((memLp_inner_stdGaussian v 3).integrable_norm_pow (by norm_num))).add
      ((integrable_inner_stdGaussian u).norm.const_mul (‖v‖ ^ 2)) |>.add
      ((integrable_inner_stdGaussian v).norm.const_mul (2 * |⟪u, v⟫_ℝ|))).mono'
    (continuous_hermite3Mixed u v).abs.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  change |⟪z, u⟫_ℝ * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2) - 2 * ⟪u, v⟫_ℝ * ⟪z, v⟫_ℝ| ≤ _
  have ha := abs_nonneg ⟪z, u⟫_ℝ; have hb := abs_nonneg ⟪z, v⟫_ℝ
  have hprod : |⟪z, u⟫_ℝ| * |⟪z, v⟫_ℝ| ^ 2 ≤ |⟪z, u⟫_ℝ| ^ 3 + |⟪z, v⟫_ℝ| ^ 3 := by
    rcases le_total |⟪z, u⟫_ℝ| |⟪z, v⟫_ℝ| with h | h
    · linarith [mul_le_mul_of_nonneg_right h (sq_nonneg |⟪z, v⟫_ℝ|), pow_nonneg ha 3,
        show |⟪z, v⟫_ℝ| * |⟪z, v⟫_ℝ| ^ 2 = |⟪z, v⟫_ℝ| ^ 3 by ring]
    · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h 2) ha, pow_nonneg hb 3,
        show |⟪z, u⟫_ℝ| * |⟪z, u⟫_ℝ| ^ 2 = |⟪z, u⟫_ℝ| ^ 3 by ring]
  have htri := abs_sub (⟪z, u⟫_ℝ * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2)) (2 * ⟪u, v⟫_ℝ * ⟪z, v⟫_ℝ)
  have h1 : |⟪z, u⟫_ℝ * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2)| ≤
      |⟪z, u⟫_ℝ| * |⟪z, v⟫_ℝ| ^ 2 + ‖v‖ ^ 2 * |⟪z, u⟫_ℝ| := by
    rw [abs_mul]; refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ha).trans_eq ?_
    rw [abs_pow, abs_of_nonneg (sq_nonneg ‖v‖)]; ring
  have h2 : |2 * ⟪u, v⟫_ℝ * ⟪z, v⟫_ℝ| = 2 * |⟪u, v⟫_ℝ| * |⟪z, v⟫_ℝ| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
  simp only [Pi.add_apply, Real.norm_eq_abs]; linarith

private lemma continuous_gaussSmoothThird_left {φ : Vec d → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∀ x, |φ x| ≤ 1) (σ : ℝ) (u v : Vec d) :
    Continuous (fun y => gaussSmoothThird φ σ y u v) :=
  continuous_const.mul (continuous_of_dominated (bound := fun z => |hermite3Mixed z u v|)
    (fun _ => ((hφ_cont.comp (continuous_const.add (continuous_const_smul σ))).mul
      (continuous_hermite3Mixed u v)).aestronglyMeasurable)
    (fun y => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hφ_bdd (y + σ • z), abs_nonneg (hermite3Mixed z u v)])
    (integrable_abs_hermite3Mixed u v)
    (ae_of_all _ fun _ => (hφ_cont.comp (continuous_id.add continuous_const)).mul continuous_const))

private lemma abs_gaussSmoothThird_le {φ : Vec d → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∀ x, |φ x| ≤ 1) {σ : ℝ} (hσ : 0 < σ) (y u v : Vec d) :
    |gaussSmoothThird φ σ y u v| ≤ σ⁻¹ ^ 3 * (√6 * ‖u‖ * ‖v‖ ^ 2) := by
  change |σ⁻¹ ^ 3 * ∫ z, φ (y + σ • z) * hermite3Mixed z u v ∂(stdG d)| ≤ _
  rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hσ) 3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint : Integrable (fun z => φ (y + σ • z) * hermite3Mixed z u v) (stdG d) :=
    (integrable_abs_hermite3Mixed u v).mono'
      ((hφ_cont.comp (continuous_const.add (continuous_const_smul σ))).mul
        (continuous_hermite3Mixed u v)).aestronglyMeasurable (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [hφ_bdd (y + σ • z), abs_nonneg (hermite3Mixed z u v)])
  exact abs_integral_le_integral_abs.trans ((integral_mono hint.abs
    (integrable_abs_hermite3Mixed u v) fun z => by
      rw [abs_mul]; nlinarith [hφ_bdd (y + σ • z), abs_nonneg (hermite3Mixed z u v)]).trans
    (integral_abs_hermite3Mixed_le u v))

private lemma continuous_gaussSmoothThird_comp {α : Type*} [TopologicalSpace α]
    {φ : Vec d → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∀ x, |φ x| ≤ 1)
    (σ : ℝ) (u v : Vec d) {y : α → Vec d} (hy : Continuous y) :
    Continuous (fun a => gaussSmoothThird φ σ (y a) u v) :=
  (continuous_gaussSmoothThird_left hφ_cont hφ_bdd σ u v).comp hy

private lemma abs_integral_gaussSmoothThird_W_le (W_law : Measure (Vec d))
    [IsProbabilityMeasure W_law] {φ : Vec d → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∀ x, |φ x| ≤ 1)
    {S_i : Matrix (Fin d) (Fin d) ℝ} (hS_i : S_i.PosSemidef) {α₀ D_i t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hα_bound : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (CFC.sqrt (t • S_i + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)))⁻¹‖ ≤ α₀) (hD_i : 0 ≤ D_i)
    (hφ_layer : ∀ (a : ℝ) (c : Vec d),
      |∫ x, φ (a • x + c) ∂W_law - ∫ x, φ (a • x + c) ∂(multivariateGaussian 0 S_i)| ≤ D_i)
    {c : ℝ} (hc : 0 ≤ c) (w u v : Vec d) :
    |∫ x, gaussSmoothThird φ √(1 - t) (√t • x + w) ((c * √t) • u) v ∂W_law| ≤
      √6 * (α₀ ^ 3 * √t + (√(1 - t))⁻¹ ^ 3 * D_i) * c * ‖u‖ * ‖v‖ ^ 2 := by
  have hσ : 0 < √(1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hrt_pos : 0 < √t := Real.sqrt_pos.mpr ht.1
  have hrt_le : √t ≤ 1 := by rw [Real.sqrt_le_one]; exact ht.2.le
  let U : Vec d := (c * √t) • u
  have hα3 := pow_le_pow_left₀ (norm_nonneg _) hα_bound 3
  have hG' : |∫ x, gaussSmoothThird φ √(1 - t) (√t • x + w) U v ∂(multivariateGaussian 0 S_i)| ≤
      √6 * α₀ ^ 3 * ‖U‖ * ‖v‖ ^ 2 :=
    (integral_multivariateGaussian_gaussSmoothThird_le
      hφ_meas hφ_bdd hS_i ht.1.le ht.2 w U v).trans (by gcongr)
  have hD := abs_integral_gaussSmoothThird_sub_le W_law S_i hφ_meas hφ_bdd hφ_layer hσ t w U v
  have htri : |∫ x, gaussSmoothThird φ √(1 - t) (√t • x + w) U v ∂W_law| ≤
      √6 * (√(1 - t))⁻¹ ^ 3 * D_i * ‖U‖ * ‖v‖ ^ 2 + √6 * α₀ ^ 3 * ‖U‖ * ‖v‖ ^ 2 := by
    have h := abs_add_le
      (∫ x, gaussSmoothThird φ √(1 - t) (√t • x + w) U v ∂W_law -
        ∫ x, gaussSmoothThird φ √(1 - t) (√t • x + w) U v ∂(multivariateGaussian 0 S_i))
      (∫ x, gaussSmoothThird φ √(1 - t) (√t • x + w) U v ∂(multivariateGaussian 0 S_i))
    rw [sub_add_cancel] at h; exact h.trans (add_le_add hD hG')
  have hU : ‖U‖ = c * √t * ‖u‖ := by
    simp only [U, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hrt_pos.le)]
  have h1 : √6 * (√(1 - t))⁻¹ ^ 3 * D_i * ‖U‖ * ‖v‖ ^ 2 + √6 * α₀ ^ 3 * ‖U‖ * ‖v‖ ^ 2 =
      √6 * (α₀ ^ 3 * √t + (√(1 - t))⁻¹ ^ 3 * D_i * √t) * c * ‖u‖ * ‖v‖ ^ 2 := by rw [hU]; ring
  refine (htri.trans_eq h1).trans ?_
  have : (√(1 - t))⁻¹ ^ 3 * D_i * √t ≤ (√(1 - t))⁻¹ ^ 3 * D_i := by
    nlinarith [show 0 ≤ (√(1 - t))⁻¹ ^ 3 * D_i by positivity]
  gcongr

private lemma abs_integral_hess_sub_le_large (W_law : Measure (Vec d))
    [IsProbabilityMeasure W_law] {φ : Vec d → ℝ} {g : Vec d → Vec d} {M : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ 1) (hφ_deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {S_i : Matrix (Fin d) (Fin d) ℝ} (hS_i : S_i.PosSemidef) {α₀ D_i t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hα_bound : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (CFC.sqrt (t • S_i + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)))⁻¹‖ ≤ α₀) (hD_i : 0 ≤ D_i)
    (hφ_layer : ∀ (a : ℝ) (c : Vec d),
      |∫ x, φ (a • x + c) ∂W_law - ∫ x, φ (a • x + c) ∂(multivariateGaussian 0 S_i)| ≤ D_i)
    {c : ℝ} (hc : 0 ≤ c) (u v : Vec d) :
    |∫ x, (gaussSmoothHess g √(1 - t) (√t • x + (c * √t) • u) v v -
        gaussSmoothHess g √(1 - t) (√t • x) v v) ∂W_law| ≤
      √6 * (α₀ ^ 3 * √t + (√(1 - t))⁻¹ ^ 3 * D_i) * c * ‖u‖ * ‖v‖ ^ 2 := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun y => (hφ_deriv y).continuousAt
  have hσ : 0 < √(1 - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  let U : Vec d := (c * √t) • u
  rw [show (fun x => gaussSmoothHess g √(1 - t) (√t • x + (c * √t) • u) v v -
      gaussSmoothHess g √(1 - t) (√t • x) v v) = fun x =>
      ∫ s in (0 : ℝ)..1, gaussSmoothThird φ √(1 - t) (√t • x + s • U) U v from funext fun x => by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r => gaussSmoothHess g √(1 - t) (√t • x + r • U) v v)
          (gaussSmoothThird φ √(1 - t) (√t • x + s • U) U v) s := fun s _ =>
      hasDerivAt_gaussSmoothHess_diag hφ_bdd hφ_deriv hg_cont hg_bdd hσ (√t • x) U v s
    have hy : Continuous (fun s : ℝ => √t • x + s • U) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcs := continuous_gaussSmoothThird_comp hφ_cont hφ_bdd √(1 - t) U v hy
    simpa [one_smul, zero_smul] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcs.intervalIntegrable 0 1)).symm]
  rw [show ∫ x, (∫ s in (0 : ℝ)..1, gaussSmoothThird φ √(1 - t) (√t • x + s • U) U v) ∂W_law =
      ∫ s in (0 : ℝ)..1, (∫ x, gaussSmoothThird φ √(1 - t) (√t • x + s • U) U v ∂W_law) from by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hy : Continuous (fun q : Vec d × ℝ => √t • q.1 + q.2 • U) :=
      ((continuous_const_smul √t).comp continuous_fst).add (continuous_snd.smul continuous_const)
    have hcm : AEStronglyMeasurable (Function.uncurry fun (x : Vec d) (s : ℝ) =>
        gaussSmoothThird φ √(1 - t) (√t • x + s • U) U v)
        (W_law.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
      (continuous_gaussSmoothThird_comp hφ_cont hφ_bdd √(1 - t) U v hy).aestronglyMeasurable.congr
        (ae_of_all _ fun ⟨_, _⟩ => rfl)
    exact integral_integral_swap (f := fun x s => gaussSmoothThird φ √(1 - t) (√t • x + s • U) U v)
      ((integrable_const ((√(1 - t))⁻¹ ^ 3 * (√6 * ‖U‖ * ‖v‖ ^ 2))).mono' hcm
        (ae_of_all _ fun ⟨x, s⟩ => by
          simpa [Real.norm_eq_abs, Function.uncurry] using
            abs_gaussSmoothThird_le hφ_cont hφ_bdd hσ (√t • x + s • U) U v))]
  have hcont_s : Continuous (fun s =>
      ∫ x, gaussSmoothThird φ √(1 - t) (√t • x + s • U) U v ∂W_law) :=
    continuous_of_dominated (bound := fun _ => (√(1 - t))⁻¹ ^ 3 * (√6 * ‖U‖ * ‖v‖ ^ 2))
      (fun s => by
        have hy : Continuous (fun x : Vec d => √t • x + s • U) :=
          (continuous_const_smul √t).add (continuous_const (y := (s : ℝ) • U))
        exact (continuous_gaussSmoothThird_comp hφ_cont hφ_bdd √(1 - t) U v
          hy).aestronglyMeasurable)
      (fun _ => ae_of_all _ fun _ => by
        simpa [Real.norm_eq_abs] using abs_gaussSmoothThird_le hφ_cont hφ_bdd hσ _ U v)
      (integrable_const _) (ae_of_all _ fun x => by
        have hy : Continuous (fun s : ℝ => √t • x + s • U) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact continuous_gaussSmoothThird_comp hφ_cont hφ_bdd √(1 - t) U v hy)
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one (hcont_s.abs.intervalIntegrable 0 1)
      intervalIntegrable_const fun s _ => abs_integral_gaussSmoothThird_W_le W_law
        hφ_cont.measurable hφ_bdd hS_i ht hα_bound hD_i hφ_layer hc (s • U) u v).trans_eq (by simp))

end ThirdDerivHelpers

/-- Large-scale bound on `|steinTerm P X g t i|` via variance-one cancellation and affine
layer-cake discrepancy for `gaussSmoothThird`. -/
theorem abs_steinTerm_le_large {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ j, Measurable (X j)) (h_indep : iIndepFun X P) {i : Fin n}
    (hX_int : Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ 1) (hφ_deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {S_i : Matrix (Fin d) (Fin d) ℝ} (hS_i : S_i.PosSemidef)
    {α₀ D_i : ℝ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hα_bound : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (CFC.sqrt (t • S_i + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)))⁻¹‖ ≤ α₀)
    (hD_i : 0 ≤ D_i)
    (hφ_layer : ∀ (a : ℝ) (c : EuclideanSpace ℝ (Fin d)),
      |∫ x, φ (a • x + c) ∂(P.map (leaveOneOutSum X i)) -
        ∫ x, φ (a • x + c) ∂(multivariateGaussian 0 S_i)| ≤ D_i) :
    |steinTerm P X g t i| ≤
      (3 / 2 : ℝ) * √6 * (α₀ ^ 3 * √t + (√(1 - t))⁻¹ ^ 3 * D_i) * (∫ ω, ‖X i ω‖ ^ 3 ∂P) := by
  have : IsProbabilityMeasure (P.map (leaveOneOutSum X i)) :=
    isProb_map (Finset.measurable_sum _ fun j _ => hX_meas j)
  have hα₀ : 0 ≤ α₀ := (norm_nonneg _).trans hα_bound
  let C : ℝ := √6 * (α₀ ^ 3 * √t + (√(1 - t))⁻¹ ^ 3 * D_i)
  have hmain := abs_steinTerm_le_of_hess_sub_bound hX_meas h_indep hX_int hg_cont hg_bdd ht
    (by positivity : 0 ≤ C) fun c hc u v => abs_integral_hess_sub_le_large
      (P.map (leaveOneOutSum X i)) hφ_bdd hφ_deriv hg_cont hg_bdd hS_i ht hα_bound hD_i hφ_layer
      hc u v
  exact hmain.trans_eq (by dsimp only [C]; ring)

/-! ### Section 6: Antiderivative Comparison and Convex Mollifier Bound -/

private lemma abs_sub_le_of_monotone_antideriv {H F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hH_cont : ContinuousOn H (Set.Icc a b)) (hF_cont : ContinuousOn F (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, ∃ H' F' : ℝ, HasDerivAt H H' t ∧ HasDerivAt F F' t ∧ |H'| ≤ F') :
    |H b - H a| ≤ F b - F a := by
  have hsub := (monotoneOn_of_deriv_nonneg (convex_Icc a b) (hF_cont.sub hH_cont)
    (fun t ht => by
      rw [interior_Icc] at ht; obtain ⟨_, _, hH', hF', _⟩ := hderiv t ht
      exact (hF'.sub hH').differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht; obtain ⟨_, _, hH', hF', hle⟩ := hderiv t ht
      rw [(hF'.sub hH').deriv]; linarith [(abs_le.mp hle).2]))
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hadd := (monotoneOn_of_deriv_nonneg (convex_Icc a b) (hF_cont.add hH_cont)
    (fun t ht => by
      rw [interior_Icc] at ht; obtain ⟨_, _, hH', hF', _⟩ := hderiv t ht
      exact (hF'.add hH').differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht; obtain ⟨_, _, hH', hF', hle⟩ := hderiv t ht
      rw [(hF'.add hH').deriv]; linarith [(abs_le.mp hle).1]))
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Split antiderivative comparison on `[0, 1]` across `t₀ = 1 - σ₀ ^ 2`. -/
theorem abs_sub_le_of_deriv_le_split {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1))
    {σ₀ c₁ c₂ c₃ : ℝ} (hσ₀ : σ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ H' : ℝ, HasDerivAt H H' t ∧
      (t ≤ 1 - σ₀ ^ 2 → |H'| ≤ c₁ * √t + c₂ * (1 - t) ^ (-(3 / 2 : ℝ))) ∧
      (1 - σ₀ ^ 2 ≤ t → |H'| ≤ c₃ * (1 - t) ^ (-(1 / 2 : ℝ)))) :
    |H 1 - H 0| ≤ (2 / 3 : ℝ) * c₁ + 2 * c₂ * σ₀⁻¹ + 2 * c₃ * σ₀ := by
  let t₀ : ℝ := 1 - σ₀ ^ 2; have hσ₀_sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀.1
  have ht₀_pos : 0 < t₀ := sub_pos.mpr (by nlinarith [hσ₀.1, hσ₀.2])
  have ht₀_lt : t₀ < 1 := by dsimp only [t₀]; linarith
  let F₁ : ℝ → ℝ := fun t => (2 / 3 : ℝ) * c₁ * t ^ (3 / 2 : ℝ) + 2 * c₂ * (1 - t) ^ (-(1 / 2 : ℝ))
  have hsub_le_1 : |H t₀ - H 0| ≤ F₁ t₀ - F₁ 0 :=
    abs_sub_le_of_monotone_antideriv ht₀_pos.le
      (hH_cont.mono (Set.Icc_subset_Icc_right ht₀_lt.le))
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))).add
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht =>
          Or.inl (by dsimp only [Pi.sub_apply, id_eq, t₀] at ht ⊢; linarith [ht.2]))))
      fun t ht => by
        obtain ⟨H', hH', hle, _⟩ := hderiv t ⟨ht.1, ht.2.trans ht₀_lt⟩
        have h1t : 0 < 1 - t := by dsimp only [t₀] at ht; linarith [ht.2]
        have hd1 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * c₁ * s ^ (3 / 2 : ℝ)) (c₁ * √t) t :=
          ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl ht.1.ne')).const_mul
            ((2 / 3 : ℝ) * c₁)).congr_deriv (by
              rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]; ring)
        have hd2 : HasDerivAt (fun s : ℝ => 2 * c₂ * (1 - s) ^ (-(1 / 2 : ℝ)))
            (c₂ * (1 - t) ^ (-(3 / 2 : ℝ))) t :=
          (((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1t.ne')).comp t
            ((hasDerivAt_id t).const_sub 1)).const_mul (2 * c₂)).congr_deriv (by
              rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
        exact ⟨H', _, hH', hd1.add hd2, hle ht.2.le⟩
  have hF₁_eval : F₁ t₀ - F₁ 0 ≤ (2 / 3 : ℝ) * c₁ + 2 * c₂ * σ₀⁻¹ := by
    have h0 : F₁ 0 = 2 * c₂ := by simp [F₁, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    have h1t₀ : (1 - t₀) ^ (-(1 / 2 : ℝ)) = σ₀⁻¹ := by
      rw [show 1 - t₀ = σ₀ ^ 2 by dsimp only [t₀]; ring, Real.rpow_neg hσ₀_sq.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hσ₀.1.le]
    have ht₀_pow : t₀ ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht₀_pos.le ht₀_lt.le (by norm_num)
    dsimp only [F₁] at h0 ⊢; rw [h0, h1t₀]; nlinarith
  let F₂ : ℝ → ℝ := fun t => -(2 * c₃ * √(1 - t))
  have hsub_le_2 : |H 1 - H t₀| ≤ F₂ 1 - F₂ t₀ :=
    abs_sub_le_of_monotone_antideriv ht₀_lt.le (hH_cont.mono (Set.Icc_subset_Icc_left ht₀_pos.le))
      (by fun_prop : Continuous F₂).continuousOn fun t ht => by
        obtain ⟨H', hH', _, hle⟩ := hderiv t ⟨ht₀_pos.trans ht.1, ht.2⟩
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hd : HasDerivAt F₂ (c₃ * (1 - t) ^ (-(1 / 2 : ℝ))) t :=
          ((((hasDerivAt_sqrt_of_pos h1t).comp t ((hasDerivAt_id t).const_sub 1)).const_mul
            (2 * c₃)).neg).congr_deriv (by
            rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
            have hrt : √(1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'; field_simp)
        exact ⟨H', _, hH', hd, hle ht.1.le⟩
  have hF₂_eval : F₂ 1 - F₂ t₀ = |2 * c₃ * σ₀| := by
    dsimp only [F₂]
    rw [sub_self, Real.sqrt_zero, mul_zero, neg_zero, zero_sub, neg_neg,
      show 1 - t₀ = σ₀ ^ 2 by dsimp only [t₀]; ring, Real.sqrt_sq hσ₀.1.le,
      abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hc₃) hσ₀.1.le)]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hc₃) hσ₀.1.le)] at hF₂_eval
  have htri : |H 1 - H 0| ≤ |H 1 - H t₀| + |H t₀ - H 0| := by
    simpa [sub_add_sub_cancel] using abs_add_le (H 1 - H t₀) (H t₀ - H 0)
  linarith [htri, hsub_le_2, hF₂_eval, hsub_le_1, hF₁_eval]

/-- **Headline Stein Interpolation Convex Mollifier Comparison**: bounds the difference in
expectation of `convexMollifier K ε` between an independent centered `L^3` sum `∑ i, X i` with
identity total covariance and `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem abs_integral_convexMollifier_sub_stdGaussian_le
    {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {ε σ₀ : ℝ} (hε : 0 < ε) (hσ₀ : σ₀ ∈ Set.Ioo (0 : ℝ) 1)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (h_indep : iIndepFun X P)
    (hX_int : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P) (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h_cov : ∀ j k : Fin d,
      (∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) j k)
    {S : Fin n → Matrix (Fin d) (Fin d) ℝ} (hS_pos : ∀ i, (S i).PosDef)
    {α₀ D_max : ℝ} (hα₀ : 0 ≤ α₀) (hD_max : 0 ≤ D_max)
    (hα_S : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S i))⁻¹‖ ≤ α₀)
    (hα_interp : ∀ i, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (t • S i + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)))⁻¹‖ ≤ α₀)
    (hΔ : ∀ i, ∀ C : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ C → MeasurableSet C →
      |(P.map (leaveOneOutSum X i)).real C - (multivariateGaussian 0 (S i)).real C| ≤ D_max) :
    |∫ ω, convexMollifier K ε (∑ i : Fin n, X i ω) ∂P -
        ∫ z, convexMollifier K ε z ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤
      ((1 / 2 : ℝ) * √6 * α₀ ^ 3 +
        (48 / 5 : ℝ) * (σ₀ / ε ^ 2) * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε + 2 * D_max) +
        (3 / 2 : ℝ) * √6 * σ₀⁻¹ * D_max) *
      (∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ 3 ∂P) := by
  let φ := convexMollifier K ε; let g := convexMollifierGrad K ε
  have hφ_bdd : ∀ x, |φ x| ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := convexMollifier_mem_Icc K ε x; rw [abs_of_nonneg h0]; exact h1
  have hφ_deriv := hasFDerivAt_convexMollifier hK_ne hK_closed hK_conv hε
  have hg_cont := continuous_convexMollifierGrad hK_ne hK_closed hK_conv hε
  have hg_bdd := norm_convexMollifierGrad_le hK_ne hK_closed hK_conv hε
  have hg_lip := norm_convexMollifierGrad_sub_le hK_ne hK_closed hK_conv hε
  let β₃ : ℝ := ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ 3 ∂P
  have hβ₃ : 0 ≤ β₃ := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => by positivity
  let c₁ : ℝ := (3 / 4 : ℝ) * √6 * α₀ ^ 3 * β₃; let c₂ : ℝ := (3 / 4 : ℝ) * √6 * D_max * β₃
  let c₃ : ℝ := (24 / 5 : ℝ) * (1 / ε ^ 2) * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * α₀ * ε + 2 * D_max) * β₃
  have hsplit := abs_sub_le_of_deriv_le_split
    (continuousOn_ouExpectation P (fun ω => ∑ i : Fin n, X i ω) (continuous_convexMollifier K ε)
      hφ_bdd (Finset.measurable_sum Finset.univ fun i _ => hX_meas i)) hσ₀
    (by positivity : 0 ≤ c₁) (by positivity : 0 ≤ c₂) (by positivity : 0 ≤ c₃) fun t ht => by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hsum : |(1 / 2 : ℝ) * ∑ i : Fin n, steinTerm P X g t i| ≤
          (1 / 2 : ℝ) * ∑ i : Fin n, |steinTerm P X g t i| := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      refine ⟨(1 / 2 : ℝ) * ∑ i : Fin n, steinTerm P X g t i,
        hasDerivAt_ouExpectation_stein hX_meas h_indep hX_int h_mean h_cov hφ_bdd hφ_deriv
          hg_cont hg_bdd ht, fun _ => hsum.trans ?_, fun _ => hsum.trans ?_⟩
      · have hr3 : (√(1 - t))⁻¹ ^ 3 = (1 - t) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg h1t.le, inv_pow]; congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1t.le]; norm_num
        have hle := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ => by
          have : IsProbabilityMeasure (P.map (leaveOneOutSum X i)) :=
            isProb_map (Finset.measurable_sum _ fun j _ => hX_meas j)
          exact abs_steinTerm_le_large hX_meas h_indep (hX_int i) hφ_bdd hφ_deriv hg_cont hg_bdd
            (hS_pos i).posSemidef ht (hα_interp i t ht) hD_max
            (abs_integral_convexMollifier_sub_le hK_ne hK_conv hε (hΔ i))
        exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq
          (by rw [← Finset.mul_sum, hr3]; dsimp only [c₁, c₂, β₃]; ring)
      · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          abs_steinTerm_le_small hX_meas h_indep (hX_int i) (by positivity) hg_lip hg_bdd hK_conv
            hK_closed.measurableSet hε (fun x hx => convexMollifierGrad_eq_zero_of_notMem_shell
            hK_ne ε hx) (hS_pos i) (hα_S i) hD_max (hΔ i) ht) (by norm_num)).trans_eq ?_
        rw [← Finset.mul_sum, show (√(1 - t))⁻¹ = (1 - t) ^ (-(1 / 2 : ℝ)) from by
          rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]]; dsimp only [c₃, β₃]; ring
  rw [ouExpectation_one, ouExpectation_zero] at hsplit
  exact hsplit.trans_eq (by dsimp only [c₁, c₂, c₃, β₃]; ring)

private example : ∃ (H : ℝ → ℝ) (σ₀ c₁ c₂ c₃ : ℝ),
    ContinuousOn H (Set.Icc (0 : ℝ) 1) ∧ σ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ H' : ℝ, HasDerivAt H H' t ∧
      (t ≤ 1 - σ₀ ^ 2 → |H'| ≤ c₁ * √t + c₂ * (1 - t) ^ (-(3 / 2 : ℝ))) ∧
      (1 - σ₀ ^ 2 ≤ t → |H'| ≤ c₃ * (1 - t) ^ (-(1 / 2 : ℝ)))) ∧
    H 1 - H 0 = 1 ∧ |H 1 - H 0| ≤ (2 / 3 : ℝ) * c₁ + 2 * c₂ * σ₀⁻¹ + 2 * c₃ * σ₀ := by
  refine ⟨id, 1 / 2, 0, 1, 1, continuousOn_id, ⟨by norm_num, by norm_num⟩, le_rfl, zero_le_one,
    zero_le_one, fun t ht => ?_, by norm_num, by norm_num⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hle : ∀ p : ℝ, 0 ≤ p → 1 ≤ (1 - t) ^ (-p) := fun p hp => by
    rw [Real.rpow_neg h1t.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos h1t p)).mpr
      (Real.rpow_le_one h1t.le (by linarith [ht.1]) hp)
  exact ⟨1, hasDerivAt_id t, fun _ => by simpa using hle (3 / 2) (by norm_num),
    fun _ => by simpa using hle (1 / 2) (by norm_num)⟩

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.SteinInterpolation
