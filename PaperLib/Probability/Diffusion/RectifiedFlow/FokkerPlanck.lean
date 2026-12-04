module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.TiltMoments
public import PaperLib.Probability.Diffusion.RectifiedFlow.TiltCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Stochastic Localization Law, Disintegration, and Fokker–Planck Generator

This module constructs the Gaussian-smoothed stochastic localization density (`slDensity`),
marginal law (`slLaw`), and time-dependent expectation (`slExpectation`) on `EuclideanSpace ℝ ι`,
proves the posterior disintegration identity `integral_tiltRatio_slLaw`, and establishes the
Fokker–Planck generator derivative `hasDerivAt_slExpectation` for bounded-support measures under
standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.slDensity`, `PaperLib.ProbabilityTheory.slLaw`,
  `PaperLib.ProbabilityTheory.slExpectation`: stochastic localization density, marginal
  probability law, and expectation functional.
- `PaperLib.ProbabilityTheory.slDensity_eq_integral`, `PaperLib.ProbabilityTheory.slDensity_pos`,
  `PaperLib.ProbabilityTheory.slLaw_eq_withDensity`,
  `PaperLib.ProbabilityTheory.integrable_slDensity`,
  `PaperLib.ProbabilityTheory.integral_tiltRatio_slLaw`: Gaussian convolution density and
  disintegration.
- `PaperLib.ProbabilityTheory.hasDerivAt_slExpectation`: Fokker–Planck generator differentiation
  formula.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Real Topology

namespace PaperLib.ProbabilityTheory

private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm (hb.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])

private lemma abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma abs_sum_le_card_mul {ι : Type*} [Fintype ι] {f : ι → ℝ} {C : ℝ}
    (h : ∀ k, |f k| ≤ C) : |∑ k : ι, f k| ≤ (Fintype.card ι : ℝ) * C :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ : ι ↦ C) fun k _ ↦ h k).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

private lemma cont_coord {ι : Type*} (i : ι) : Continuous (fun x : EuclideanSpace ℝ ι ↦ x i) :=
  PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i

private lemma cont_slMap {ι : Type*} [Finite ι] (r : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ r • p.1 + √r • p.2) := by
  have := Fintype.ofFinite ι; fun_prop

private lemma eucCoordPartial_comp_affine {ι : Type*} [Finite ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℝ ι → ℝ} {a z : EuclideanSpace ℝ ι} {c : ℝ} (i : ι)
    (hψ : DifferentiableAt ℝ ψ (a + c • z)) :
    eucCoordPartial i (fun w ↦ ψ (a + c • w)) z = c * eucCoordPartial i ψ (a + c • z) := by
  have := Fintype.ofFinite ι
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ a + c • w)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) z := by
    simpa only [Pi.smul_def, id_eq] using ((hasFDerivAt_id z).const_smul c).const_add a
  rw [eucCoordPartial_def, show (fun w ↦ ψ (a + c • w)) = ψ ∘ fun w ↦ a + c • w from rfl,
    (hψ.hasFDerivAt.comp z hlin).fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, eucCoordPartial_def]

private lemma measurable_eucCoordPartial {ι : Type*} [Finite ι] [DecidableEq ι]
    (i : ι) (ψ : EuclideanSpace ℝ ι → ℝ) :
    Measurable (eucCoordPartial i ψ) := by
  have := Fintype.ofFinite ι
  rw [show eucCoordPartial i ψ = fun u ↦
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) (fderiv ℝ ψ u) from
    funext (eucCoordPartial_def i ψ)]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.measurable.comp
    (measurable_fderiv ℝ ψ)

/-! ### Section 1: Stochastic Localization Density and Gaussian Expectation Representation -/

section SLDensityAndExpectation

variable {ι : Type*} [Fintype ι]

private lemma nonneg_of_ae_norm_le {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) : 0 ≤ R :=
  let ⟨x, hx⟩ := hsupp.exists; (norm_nonneg x).trans hx

private lemma exp_neg_norm_sub_smul_sq {s : ℝ} (hs : 0 < s) (u x : EuclideanSpace ℝ ι) :
    Real.exp (-‖u - s • x‖ ^ 2 / (2 * s)) =
      Real.exp (-‖u‖ ^ 2 / (2 * s)) * Real.exp (expQuadLinearWeight u s x) := by
  rw [show ‖u - s • x‖ ^ 2 = ‖u‖ ^ 2 - 2 * s * ⟪u, x⟫_ℝ + s ^ 2 * ‖x‖ ^ 2 by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, real_inner_smul_right]
      ring, expQuadLinearWeight_def, ← Real.exp_add]
  congr 1; field_simp [hs.ne']; ring

private lemma slLaw_eq_withDensity_aux {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ s • x + √s • z) =
      volume.withDensity fun u ↦ ENNReal.ofReal
        ((2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖u - s • x‖ ^ 2 / (2 * s))) := by
  simpa only [finrank_euclideanSpace, Real.sq_sqrt hs.le] using
    map_add_smul_stdGaussian (E := EuclideanSpace ℝ ι) (Real.sqrt_pos.mpr hs) (s • x)

private lemma integrable_slKernel (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) (u : EuclideanSpace ℝ ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖u - s • x‖ ^ 2 / (2 * s))) P :=
  integrable_of_bounded (C := (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2))
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ _).aestronglyMeasurable
    (ae_of_all P fun _ ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) <| Real.exp_le_one_iff.mpr <|
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

/-- Gaussian-smoothed stochastic localization density at `(u, s)` for `s > 0`, `0` for `s ≤ 0`. -/
def slDensity (P : Measure (EuclideanSpace ℝ ι)) (s : ℝ) (u : EuclideanSpace ℝ ι) : ℝ :=
  if 0 < s then (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp (-‖u‖ ^ 2 / (2 * s)) * expQuadPartition P u s else 0

/-- Defining formula for `PaperLib.ProbabilityTheory.slDensity`. -/
theorem slDensity_def (P : Measure (EuclideanSpace ℝ ι)) (s : ℝ) (u : EuclideanSpace ℝ ι) :
    slDensity P s u = if 0 < s then (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-‖u‖ ^ 2 / (2 * s)) * expQuadPartition P u s else 0 := by rfl

/-- Explicit formula for `slDensity P s u` when `0 < s`. -/
theorem slDensity_of_pos (P : Measure (EuclideanSpace ℝ ι)) {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ ι) : slDensity P s u = (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-‖u‖ ^ 2 / (2 * s)) * expQuadPartition P u s := by simp [slDensity_def, hs]

/-- Integral formula `slDensity P s u = ∫ x, gaussianDensity (s • x, s) u ∂P` for `s > 0`. -/
theorem slDensity_eq_integral (P : Measure (EuclideanSpace ℝ ι)) {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ ι) : slDensity P s u = ∫ x, (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-‖u - s • x‖ ^ 2 / (2 * s)) ∂P := by
  rw [slDensity_of_pos P hs u, expQuadPartition_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all P fun x ↦ by
    dsimp only; rw [exp_neg_norm_sub_smul_sq hs u x, mul_assoc])

/-- Strict positivity of `slDensity P s u` for `s > 0` when `P` is finite and nonzero. -/
theorem slDensity_pos (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P] [NeZero P]
    {s : ℝ} (hs : 0 < s) (u : EuclideanSpace ℝ ι) : 0 < slDensity P s u := by
  rw [slDensity_of_pos P hs u]
  exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (expQuadPartition_pos P u hs)

private lemma continuous_slDensity (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P]
    {s : ℝ} (hs : 0 < s) : Continuous (slDensity P s) := by
  rw [show slDensity P s = fun u ↦ (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-‖u‖ ^ 2 / (2 * s)) * expQuadPartition P u s from funext (slDensity_of_pos P hs)]
  have hZ : Continuous (fun u : EuclideanSpace ℝ ι ↦ expQuadPartition P u s) :=
    Differentiable.continuous fun u ↦ by
      have h1 : ∀ x : EuclideanSpace ℝ ι, |(1 : ℝ)| ≤ 1 * (1 + ‖x‖) ^ 0 := fun _ ↦ by norm_num
      simpa only [tiltUnnorm_one] using differentiableAt_tiltUnnorm P u hs
        aestronglyMeasurable_const zero_le_one h1
  fun_prop

/-- Law of `U_s = s X_1 + √s Z` under `(X_1, Z) ∼ P ⊗ stdGaussian`. -/
def slLaw (P : Measure (EuclideanSpace ℝ ι)) (s : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (P.prod (stdGaussian (EuclideanSpace ℝ ι))).map (fun p ↦ s • p.1 + √s • p.2)

/-- Defining formula for `PaperLib.ProbabilityTheory.slLaw`. -/
theorem slLaw_def (P : Measure (EuclideanSpace ℝ ι)) (s : ℝ) :
    slLaw P s = (P.prod (stdGaussian (EuclideanSpace ℝ ι))).map (fun p ↦ s • p.1 + √s • p.2) := by
  rfl

/-- `slLaw P s` is a probability measure whenever `P` is a probability measure. -/
instance isProbabilityMeasure_slLaw (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (s : ℝ) : IsProbabilityMeasure (slLaw P s) :=
  ⟨by rw [slLaw_def, Measure.map_apply (cont_slMap s).measurable MeasurableSet.univ]; simp⟩

/-- At `s = 0`, `slLaw P 0 = Measure.dirac 0` whenever `P` is a probability measure. -/
@[simp]
theorem slLaw_zero (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] :
    slLaw P 0 = Measure.dirac 0 := by
  rw [slLaw_def, show (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (0 : ℝ) • p.1 + √0 • p.2) = fun _ ↦ 0 by ext p i; simp,
    Measure.map_const, measure_univ, one_smul]

/-- For `s > 0`, `slLaw P s` has Lebesgue density `slDensity P s`. -/
theorem slLaw_eq_withDensity (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) :
    slLaw P s = volume.withDensity fun u ↦ ENNReal.ofReal (slDensity P s u) := by
  let E := EuclideanSpace ℝ ι; let k : E → E → ℝ := fun u x ↦
    (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖u - s • x‖ ^ 2 / (2 * s))
  refine Measure.ext fun S hS ↦ ?_
  rw [slLaw_def, Measure.map_apply (cont_slMap s).measurable hS,
    Measure.prod_apply ((cont_slMap s).measurable hS), withDensity_apply _ hS,
    ← lintegral_indicator hS, show (fun x : E ↦ (stdGaussian E)
      (Prod.mk x ⁻¹' ((fun p : E × E ↦ s • p.1 + √s • p.2) ⁻¹' S))) =
      fun x : E ↦ ∫⁻ u, S.indicator (fun u ↦ ENNReal.ofReal (k u x)) u ∂volume from
      funext fun x ↦ by
        rw [show Prod.mk x ⁻¹' ((fun p : E × E ↦ s • p.1 + √s • p.2) ⁻¹' S) =
            (fun z : E ↦ s • x + √s • z) ⁻¹' S by ext z; simp,
          ← Measure.map_apply (by fun_prop) hS, slLaw_eq_withDensity_aux hs x,
          withDensity_apply _ hS, ← lintegral_indicator hS],
    lintegral_lintegral_swap (by
      rw [show (Function.uncurry fun x u ↦ S.indicator (fun u ↦ ENNReal.ofReal (k u x)) u) =
          (Set.univ ×ˢ S).indicator (fun q : E × E ↦ ENNReal.ofReal (k q.2 q.1)) by
        ext ⟨x, u⟩; by_cases hu : u ∈ S <;> simp [hu]]
      exact ((by dsimp only [k]; fun_prop : Continuous fun q : E × E ↦ k q.2 q.1
        ).measurable.ennreal_ofReal.indicator (MeasurableSet.univ.prod hS)).aemeasurable)]
  refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ S
  · simp only [Set.indicator_of_mem hu]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_slKernel P hs u)
      (ae_of_all P fun _ ↦ by dsimp only [k]; positivity), slDensity_eq_integral P hs u]
  · simp [Set.indicator_of_notMem hu]

/-- Expectation under `slLaw P s` at `(u, s) ↦ g u s`: `∫ u, g u s ∂(slLaw P s)`. -/
def slExpectation (P : Measure (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι → ℝ → ℝ)
    (s : ℝ) : ℝ := ∫ u, g u s ∂(slLaw P s)

/-- Defining formula for `PaperLib.ProbabilityTheory.slExpectation`. -/
theorem slExpectation_def (P : Measure (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι → ℝ → ℝ)
    (s : ℝ) : slExpectation P g s = ∫ u, g u s ∂(slLaw P s) := by rfl

/-- Evaluation of `slExpectation` at `s = 0` for a probability measure `P`. -/
@[simp]
theorem slExpectation_zero (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (g : EuclideanSpace ℝ ι → ℝ → ℝ) : slExpectation P g 0 = g 0 0 := by
  rw [slExpectation_def, slLaw_zero, integral_dirac]

/-- Product-measure formula `slExpectation P g s = ∫ p, g (s • p.1 + √s • p.2) s ∂(P ⊗ γ)`. -/
theorem slExpectation_eq_integral_prod (P : Measure (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → ℝ → ℝ) (s : ℝ)
    (hg : AEStronglyMeasurable (fun u ↦ g u s) (slLaw P s)) :
    slExpectation P g s = ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, g (s • p.1 + √s • p.2) s
      ∂(P.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  rw [slExpectation_def, slLaw_def, integral_map (cont_slMap s).aemeasurable hg]

/-- Density-weighted formula `slExpectation P g s = ∫ u, g u s * slDensity P s u` for `s > 0`. -/
theorem slExpectation_eq_integral_mul_slDensity (P : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P] (g : EuclideanSpace ℝ ι → ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    slExpectation P g s = ∫ u, g u s * slDensity P s u := by
  rw [slExpectation_def, slLaw_eq_withDensity P hs]
  simpa only [smul_eq_mul, mul_comm] using TauCeti.Probability.integral_withDensity_ofReal
    (continuous_slDensity P hs).measurable.aemeasurable
    (ae_of_all _ fun u ↦ (slDensity_pos P hs u).le) (fun u ↦ g u s)

/-- `slDensity P s u` is Lebesgue-integrable with integral `1` for `s > 0`. -/
theorem integrable_slDensity (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) : Integrable (slDensity P s) volume :=
  TauCeti.Probability.integrable_of_eq_withDensity (slLaw_eq_withDensity P hs)
    (continuous_slDensity P hs).measurable.aemeasurable
    (ae_of_all _ fun u ↦ (slDensity_pos P hs u).le)

private lemma integral_mul_slPerturb (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) {h : EuclideanSpace ℝ ι → ℝ} (hh_int : Integrable h P)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ_meas : Measurable ψ) {M : ℝ} (hψ_bound : ∀ u, |ψ u| ≤ M) :
    ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        h p.1 * ψ (s • p.1 + √s • p.2) ∂(P.prod (stdGaussian (EuclideanSpace ℝ ι))) =
      ∫ u, tiltRatio P h u s * ψ u ∂(slLaw P s) := by
  let E := EuclideanSpace ℝ ι; let c : ℝ := (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2)
  let k : E → E → ℝ := fun u x ↦ c * Real.exp (-‖u - s • x‖ ^ 2 / (2 * s))
  have hk_cl (x : E) : Continuous (fun u : E ↦ k u x) := by dsimp only [k]; fun_prop
  have hk_nn (u x : E) : 0 ≤ k u x := by dsimp only [k, c]; positivity
  have hk_int (x : E) : Integrable (fun u : E ↦ k u x) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (slLaw_eq_withDensity_aux hs x)
      (hk_cl x).measurable.aemeasurable (ae_of_all _ fun u ↦ hk_nn u x)
  have hk_one (x : E) : ∫ u : E, k u x = 1 := by
    have h1 := TauCeti.Probability.integral_withDensity_ofReal
      (hk_cl x).measurable.aemeasurable (ae_of_all volume fun u ↦ hk_nn u x) (fun _ : E ↦ (1 : ℝ))
    rw [← slLaw_eq_withDensity_aux hs x, integral_const, probReal_univ] at h1
    simpa only [smul_eq_mul, mul_one, one_smul] using h1.symm
  have hpt (x u : E) : ‖h x * (ψ u * k u x)‖ ≤ (M * ‖h x‖) * k u x := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hk_nn u x)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hψ_bound u) (hk_nn u x)) (abs_nonneg _)).trans_eq (by ring)
  have hslice (x : E) : Integrable (fun u : E ↦ h x * (ψ u * k u x)) volume :=
    ((hk_int x).const_mul (M * ‖h x‖)).mono' (aestronglyMeasurable_const.mul
      (hψ_meas.aestronglyMeasurable.mul (hk_cl x).aestronglyMeasurable)) (ae_of_all _ (hpt x))
  have hprod_int : Integrable (fun p : E × E ↦ h p.1 * (ψ p.2 * k p.2 p.1)) (P.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : E × E ↦ h p.1 * (ψ p.2 * k p.2 p.1)) (P.prod volume) :=
      hh_int.aestronglyMeasurable.comp_fst.mul
        ((hψ_meas.comp measurable_snd).aestronglyMeasurable.mul
        (by dsimp only [k]; fun_prop : Continuous fun q : E × E ↦ k q.2 q.1).aestronglyMeasurable)
    rw [integrable_prod_iff hm]
    refine ⟨ae_of_all P hslice, (hh_int.norm.const_mul M).mono' hm.norm.integral_prod_right'
      (ae_of_all P fun x ↦ ?_)⟩
    dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (integral_mono_ae (hslice x).norm ((hk_int x).const_mul _)
      (ae_of_all _ (hpt x))).trans_eq (by rw [integral_const_mul, hk_one, mul_one])
  have hint_lhs : Integrable (fun p : E × E ↦ h p.1 * ψ (s • p.1 + √s • p.2))
      (P.prod (stdGaussian E)) := ((hh_int.norm.const_mul M).comp_fst (ν := stdGaussian E)).mono'
    (hh_int.aestronglyMeasurable.comp_fst.mul
      (hψ_meas.comp (cont_slMap s).measurable).aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hψ_bound _) (abs_nonneg _))
  rw [integral_prod _ hint_lhs, show (∫ x : E, ∫ z : E, h x * ψ (s • x + √s • z)
      ∂(stdGaussian E) ∂P) = ∫ x : E, ∫ u : E, h x * (ψ u * k u x) ∂volume ∂P from
    integral_congr_ae (ae_of_all P fun x ↦ by
      dsimp only; rw [integral_const_mul, integral_const_mul]; congr 1
      rw [← integral_map (by fun_prop) hψ_meas.aestronglyMeasurable,
        slLaw_eq_withDensity_aux hs x, TauCeti.Probability.integral_withDensity_ofReal
          (hk_cl x).measurable.aemeasurable (ae_of_all _ fun u ↦ hk_nn u x)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; simp [smul_eq_mul, mul_comm])),
    integral_integral_swap hprod_int,
    show (∫ u : E, ∫ x : E, h x * (ψ u * k u x) ∂P) =
        ∫ u : E, (tiltRatio P h u s * ψ u) * slDensity P s u from
      (integral_congr_ae (ae_of_all _ fun u ↦ by
        rw [tiltRatio_def, slDensity_of_pos P hs u]
        have hZ : expQuadPartition P u s ≠ 0 := (expQuadPartition_pos P u hs).ne'
        rw [show tiltUnnorm P h u s / expQuadPartition P u s * ψ u *
            (c * Real.exp (-‖u‖ ^ 2 / (2 * s)) * expQuadPartition P u s) =
            (c * Real.exp (-‖u‖ ^ 2 / (2 * s)) * ψ u) * tiltUnnorm P h u s by field_simp [hZ],
          tiltUnnorm_def, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all P fun x ↦ by
          dsimp only [k]; rw [exp_neg_norm_sub_smul_sq hs u x]; ring))).symm]
  exact (slExpectation_eq_integral_mul_slDensity P (fun u _ ↦ tiltRatio P h u s * ψ u) hs).symm

/-- Disintegration: `∫ u, tiltRatio P h u s ∂(slLaw P s) = ∫ x, h x ∂P` for `s > 0`, `h ∈ L¹(P)`. -/
theorem integral_tiltRatio_slLaw (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 < s) {h : EuclideanSpace ℝ ι → ℝ} (hh_int : Integrable h P) :
    ∫ u, tiltRatio P h u s ∂(slLaw P s) = ∫ x, h x ∂P := by
  have h1 := integral_mul_slPerturb P hs hh_int (ψ := fun _ ↦ (1 : ℝ)) measurable_const
    (fun _ ↦ by norm_num : ∀ _, |(1 : ℝ)| ≤ 1)
  simp only [mul_one] at h1
  rw [← h1, integral_prod _ (hh_int.comp_fst (ν := stdGaussian (EuclideanSpace ℝ ι)))]; simp

end SLDensityAndExpectation

/-! ### Section 2: Fokker–Planck Generator -/

section FokkerPlanckGenerator

variable {ι : Type*} [Fintype ι]


private lemma ae_expQuadLinearTilt_of_ae {P : Measure (EuclideanSpace ℝ ι)}
    {p : EuclideanSpace ℝ ι → Prop} (hp : ∀ᵐ x ∂P, p x) (u : EuclideanSpace ℝ ι) (s : ℝ) :
    ∀ᵐ x ∂(expQuadLinearTilt P u s), p x := by
  rw [expQuadLinearTilt_def]
  exact (Measure.ae_le_iff_absolutelyContinuous.mpr (tilted_absolutelyContinuous P _)) hp

private lemma norm_tiltMean_le {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) (u : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    ‖tiltMean P u s‖ ≤ R := by
  have := isProbabilityMeasure_expQuadLinearTilt P u hs; rw [tiltMean_def]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono_ae (integrable_id_expQuadLinearTilt P u hs).norm (integrable_const R)
      (ae_expQuadLinearTilt_of_ae hsupp u s)).trans_eq (by simp)


private lemma integrable_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-c * ‖u‖ ^ 2)) volume := by
  let E := EuclideanSpace ℝ ι; let σ : ℝ := √(1 / (2 * c))
  let K : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hK : 0 < K := by dsimp only [K, σ]; positivity
  have hmap : (stdGaussian E).map (fun z : E ↦ (0 : E) + σ • z) =
      volume.withDensity fun u ↦ ENNReal.ofReal (K * Real.exp (-c * ‖u‖ ^ 2)) := by
    rw [map_add_smul_stdGaussian (E := E) (Real.sqrt_pos.mpr (by positivity)) 0]
    congr 1; funext u; congr 1; dsimp only [K]; congr 2
    rw [sub_zero, Real.sq_sqrt (by positivity : 0 ≤ 1 / (2 * c))]; field_simp [hc.ne']
  exact ((TauCeti.Probability.integrable_of_eq_withDensity hmap
    (by fun_prop : Continuous fun u : E ↦ K * Real.exp (-c * ‖u‖ ^ 2)).aemeasurable
    (ae_of_all _ fun _ ↦ by positivity)).const_mul K⁻¹).congr
    (ae_of_all _ fun _ ↦ by dsimp only; field_simp [hK.ne'])

private lemma slDensity_le_gaussian {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {s r : ℝ} (hs : 0 < s)
    (hr : r ∈ Ioo (s / 2) (s + 1)) (u : EuclideanSpace ℝ ι) :
    slDensity P r u ≤ (π * s) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp ((s + 1) ^ 2 * R ^ 2 / s) *
      Real.exp (-(1 / (4 * (s + 1))) * ‖u‖ ^ 2) := by
  have hrp : 0 < r := lt_trans (by linarith) hr.1; rw [slDensity_eq_integral P hrp u]
  have hpref : (2 * π * r) ^ (-(Fintype.card ι : ℝ) / 2) ≤ (π * s) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, hr.1])
      (by have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _; linarith)
  refine (integral_mono_ae (integrable_slKernel P hrp u) (integrable_const _) <|
    hsupp.mono fun x hx ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have htri : ‖u‖ ^ 2 ≤ 2 * ‖u - r • x‖ ^ 2 + 2 * ‖r • x‖ ^ 2 := by
    nlinarith [show ‖u‖ ≤ ‖u - r • x‖ + ‖r • x‖ by simpa using norm_add_le (u - r • x) (r • x),
      sq_nonneg (‖u - r • x‖ - ‖r • x‖), norm_nonneg u, norm_nonneg (u - r • x),
      norm_nonneg (r • x)]
  have hrx : ‖r • x‖ ^ 2 ≤ (s + 1) ^ 2 * R ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hrp.le, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ hrp.le hr.2.le 2)
      (pow_le_pow_left₀ (norm_nonneg x) hx 2) (sq_nonneg _) (by positivity)
  have hexp : Real.exp (-‖u - r • x‖ ^ 2 / (2 * r)) ≤
      Real.exp ((s + 1) ^ 2 * R ^ 2 / s) * Real.exp (-(1 / (4 * (s + 1))) * ‖u‖ ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h2 := div_le_div_of_nonneg_right (by linarith : -‖u - r • x‖ ^ 2 ≤
      (s + 1) ^ 2 * R ^ 2 - (1 / 2) * ‖u‖ ^ 2) (by positivity : 0 ≤ 2 * r)
    have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (s + 1) ^ 2 * R ^ 2) hs
      (by linarith [hr.1] : s ≤ 2 * r)
    have h4 := div_le_div_of_nonneg_left (sq_nonneg ‖u‖) (by positivity : 0 < 4 * r)
      (by linarith [hr.2] : 4 * r ≤ 4 * (s + 1))
    linarith [show ((s + 1) ^ 2 * R ^ 2 - 1 / 2 * ‖u‖ ^ 2) / (2 * r) =
      (s + 1) ^ 2 * R ^ 2 / (2 * r) - ‖u‖ ^ 2 / (4 * r) by field_simp [hrp.ne']; ring,
      show -(1 / (4 * (s + 1))) * ‖u‖ ^ 2 = -(‖u‖ ^ 2 / (4 * (s + 1))) by ring]
  exact (mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

private lemma integrable_slProd_of_linear_growth {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {r : ℝ} (hr : 0 < r)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : Continuous ψ) {A B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ u, |ψ u| ≤ A + B * ‖u‖) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ψ (r • p.1 + √r • p.2))
      (P.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  refine ((integrable_const (A + B * (r * R))).add
    (((IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ι))).norm.comp_snd
      (μ := P)).const_mul (B * √r))).mono' (hψ.comp (cont_slMap r)).aestronglyMeasurable
    ((Measure.quasiMeasurePreserving_fst.ae hsupp).mono fun p hp ↦ ?_)
  simp only [Pi.add_apply, id_eq, Real.norm_eq_abs]
  have h3 : ‖r • p.1 + √r • p.2‖ ≤ r * R + √r * ‖p.2‖ := (norm_add_le _ _).trans <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_left hp hr.le) le_rfl
  linarith [hb (r • p.1 + √r • p.2), mul_le_mul_of_nonneg_left h3 hB]

private lemma integrable_mul_slDensity_of_linear_growth {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) {r : ℝ} (hr : 0 < r)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : Continuous ψ) {A B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ u, |ψ u| ≤ A + B * ‖u‖) : Integrable (fun u ↦ ψ u * slDensity P r u) volume := by
  have hint : Integrable ψ (slLaw P r) := by
    rw [slLaw_def, integrable_map_measure hψ.aestronglyMeasurable (cont_slMap r).aemeasurable]
    exact integrable_slProd_of_linear_growth hsupp hr hψ hB hb
  rw [slLaw_eq_withDensity P hr, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (continuous_slDensity P hr).measurable.aemeasurable
    (ae_of_all _ fun u ↦ (slDensity_pos P hr u).le)] at hint
  exact hint.congr (ae_of_all _ fun _ ↦ by simp [smul_eq_mul, mul_comm])


section DecidablePartials

variable [DecidableEq ι]

private lemma fderiv_eq_sum_eucCoordPartial {φ : EuclideanSpace ℝ ι → ℝ}
    (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ φ x v = ∑ i : ι, v i * eucCoordPartial i φ x := by
  conv_lhs => rw [show v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, eucCoordPartial_def]

/-- Self-contained multivariate Gaussian integration by parts in coordinate `i`. -/
private lemma integral_coord_mul_stdGaussian_gen {φ : EuclideanSpace ℝ ι → ℝ} (i : ι)
    (hφ : Differentiable ℝ φ)
    (hint₁ : Integrable (fun z : EuclideanSpace ℝ ι ↦ z i * φ z)
      (stdGaussian (EuclideanSpace ℝ ι)))
    (hint₂ : Integrable (fun z : EuclideanSpace ℝ ι ↦ eucCoordPartial i φ z)
      (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ z : EuclideanSpace ℝ ι, z i * φ z ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ z : EuclideanSpace ℝ ι, eucCoordPartial i φ z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  let E := EuclideanSpace ℝ ι; let γ₁ : Measure ℝ := gaussianReal 0 1
  let ν : Measure ({j : ι // j ≠ i} → ℝ) := Measure.pi (fun _ ↦ γ₁)
  let _ : Unique {j : ι // j = i} := { default := ⟨i, rfl⟩, uniq := fun ⟨_, hj⟩ ↦ Subtype.ext hj }
  let e₁ := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· = i)).symm
  let e₂ := (MeasurableEquiv.funUnique {j : ι // j = i} ℝ).symm
  let Φ : ℝ × ({j : ι // j ≠ i} → ℝ) → E := fun p ↦ WithLp.toLp 2 (e₁ (e₂ p.1, p.2))
  have hmp : MeasurePreserving Φ (γ₁.prod ν) (stdGaussian E) :=
    (⟨by fun_prop, map_pi_eq_stdGaussian⟩ :
      MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → E) _ _).comp <|
      (by convert (measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ γ₁) (· = i)).symm :
        MeasurePreserving e₁ ((@Measure.pi {j : ι // j = i} _ (Fintype.subtypeEq i) _
          fun _ ↦ γ₁).prod ν) (Measure.pi fun _ : ι ↦ γ₁)).comp <|
        (by convert (measurePreserving_funUnique γ₁ {j : ι // j = i}).symm :
          MeasurePreserving e₂ γ₁ (@Measure.pi {j : ι // j = i} _ (Fintype.subtypeEq i) _
            fun _ ↦ γ₁)).prod (MeasurePreserving.id ν)
  have hΦ_apply (t : ℝ) (rest : {j : ι // j ≠ i} → ℝ) (j : ι) :
      Φ (t, rest) j = if h : j = i then t else rest ⟨j, h⟩ := by
    dsimp only [Φ, e₁, e₂]; by_cases h : j = i <;> simp [h]
  have hderiv_φ (rest : {j : ι // j ≠ i} → ℝ) (t : ℝ) :
      HasDerivAt (fun r ↦ φ (Φ (r, rest))) (eucCoordPartial i φ (Φ (t, rest))) t := by
    have hline : HasDerivAt (fun r : ℝ ↦ Φ (r, rest)) (EuclideanSpace.single i 1) t := by
      rw [show (fun r : ℝ ↦ Φ (r, rest)) = fun r ↦ Φ (0, rest) + r • EuclideanSpace.single i 1 from
        funext fun r ↦ by
          ext j; simp only [hΦ_apply]
          change (if h : j = i then r else rest ⟨j, h⟩) =
            (if h : j = i then 0 else rest ⟨j, h⟩) + r * Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) j
          by_cases h : j = i <;> simp [h]]
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (Φ (0, rest))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, eucCoordPartial_def] using
      ((hφ (Φ (t, rest))).hasFDerivAt.comp t hline.hasFDerivAt).hasDerivAt
  have hint₁' : Integrable (fun p : ℝ × ({j : ι // j ≠ i} → ℝ) ↦ Φ p i * φ (Φ p)) (γ₁.prod ν) :=
    hmp.integrable_comp_of_integrable hint₁
  have hint₂' : Integrable (fun p : ℝ × ({j : ι // j ≠ i} → ℝ) ↦ eucCoordPartial i φ (Φ p))
      (γ₁.prod ν) := hmp.integrable_comp_of_integrable hint₂
  rw [← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hint₁.aestronglyMeasurable),
    integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hint₂.aestronglyMeasurable),
    integral_prod_symm _ hint₁', integral_prod_symm _ hint₂']
  refine integral_congr_ae ?_
  filter_upwards [hint₁'.prod_left_ae, hint₂'.prod_left_ae] with rest h1 h2
  have hΦ_i (t : ℝ) : Φ (t, rest) i = t := by rw [hΦ_apply]; simp
  rw [integral_congr_ae (ae_of_all _ fun t ↦
    show Φ (t, rest) i * φ (Φ (t, rest)) = t * φ (Φ (t, rest)) by rw [hΦ_i]),
    show (fun t : ℝ ↦ eucCoordPartial i φ (Φ (t, rest))) = deriv (fun r ↦ φ (Φ (r, rest))) from
      funext fun t ↦ (hderiv_φ rest t).deriv.symm]
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal (fun r ↦ φ (Φ (r, rest)))
    (fun t ↦ (hderiv_φ rest t).differentiableAt)
    (h1.congr (ae_of_all _ fun t ↦ by dsimp only; rw [hΦ_i]))
    (h2.congr (ae_of_all _ fun t ↦ (hderiv_φ rest t).deriv.symm))

private lemma abs_le_of_eucCoordPartial_le {φ : EuclideanSpace ℝ ι → ℝ} (hφ : Differentiable ℝ φ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ u i, |eucCoordPartial i φ u| ≤ M) (u : EuclideanSpace ℝ ι) :
    |φ u| ≤ |φ 0| + (Fintype.card ι : ℝ) * M * ‖u‖ := by
  have hsub : |φ u - φ 0| ≤ (Fintype.card ι : ℝ) * M * ‖u‖ := by
    simpa only [sub_zero, Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hφ x) (fun x _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        rw [fderiv_eq_sum_eucCoordPartial, Real.norm_eq_abs]
        exact (abs_sum_le_card_mul (C := ‖v‖ * M) fun i ↦
          abs_mul_le_mul (PiLp.norm_apply_le v i) (hM x i)).trans_eq (by ring))
      (mem_univ (0 : EuclideanSpace ℝ ι)) (mem_univ u)
  linarith [show |φ u| ≤ |φ u - φ 0| + |φ 0| by simpa using abs_add_le (φ u - φ 0) (φ 0)]

private lemma hasDerivAt_slExpectation_timeIndep {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (φ : EuclideanSpace ℝ ι → ℝ) {s : ℝ} (hs : 0 < s) (hφ_diff : Differentiable ℝ φ)
    (hφ_cp : ∀ i : ι, Differentiable ℝ (fun u ↦ eucCoordPartial i φ u))
    {M : ℝ} (hM_nn : 0 ≤ M) (hM_u : ∀ u i, |eucCoordPartial i φ u| ≤ M)
    (hM_uu : ∀ u i, |eucCoordPartial i (eucCoordPartial i φ) u| ≤ M) :
    HasDerivAt (fun r ↦ slExpectation P (fun u _ ↦ φ u) r)
      (∫ u, (⟪tiltMean P u s, ∇ φ u⟫_ℝ + (1 / 2) * laplacian φ u) ∂(slLaw P s)) s ∧
    Integrable (fun u ↦ ⟪tiltMean P u s, ∇ φ u⟫_ℝ + (1 / 2) * laplacian φ u) (slLaw P s) := by
  let E := EuclideanSpace ℝ ι; let γ := stdGaussian E; let μ := P.prod γ
  have hsupp_p : ∀ᵐ p : E × E ∂μ, ‖p.1‖ ≤ R := Measure.quasiMeasurePreserving_fst.ae hsupp
  have hnz : Integrable (fun z : E ↦ ‖z‖) γ := (IsGaussian.integrable_id (μ := γ)).norm
  have hm_sl (i : ι) : Continuous fun p : E × E ↦ eucCoordPartial i φ (s • p.1 + √s • p.2) :=
    (hφ_cp i).continuous.comp (cont_slMap s)
  let F : ℝ → E × E → ℝ := fun r p ↦ φ (r • p.1 + √r • p.2)
  let F' : ℝ → E × E → ℝ := fun r p ↦
    (∑ i : ι, p.1 i * eucCoordPartial i φ (r • p.1 + √r • p.2)) +
      (1 / (2 * √r)) * ∑ i : ι, p.2 i * eucCoordPartial i φ (r • p.1 + √r • p.2)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun p : E × E ↦ (Fintype.card ι : ℝ) * R * M +
      ((1 / (2 * √(s / 2))) * (Fintype.card ι : ℝ) * M) * ‖p.2‖)
    (Ioo_mem_nhds (by linarith : s / 2 < s) (by linarith : s < s + 1))
    (Eventually.of_forall fun r ↦ (hφ_diff.continuous.comp (cont_slMap r)).aestronglyMeasurable)
    (integrable_slProd_of_linear_growth hsupp hs hφ_diff.continuous (by positivity)
      (abs_le_of_eucCoordPartial_le hφ_diff hM_nn hM_u))
    (((continuous_finsetSum Finset.univ fun i _ ↦ ((cont_coord i).comp continuous_fst).mul
        (hm_sl i)).add (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        ((cont_coord i).comp continuous_snd).mul (hm_sl i)))).aestronglyMeasurable)
    (hsupp_p.mono fun p hp r hr ↦ by
      have hrp : 0 < r := lt_trans (by linarith) hr.1; dsimp only [F']; rw [Real.norm_eq_abs]
      have h1 := abs_sum_le_card_mul (f := fun i ↦ p.1 i * eucCoordPartial i φ (r • p.1 + √r • p.2))
        (C := R * M) fun i ↦ abs_mul_le_mul ((PiLp.norm_apply_le p.1 i).trans hp) (hM_u _ i)
      have h2 := abs_sum_le_card_mul (f := fun i ↦ p.2 i * eucCoordPartial i φ (r • p.1 + √r • p.2))
        (C := ‖p.2‖ * M) fun i ↦ abs_mul_le_mul (PiLp.norm_apply_le p.2 i) (hM_u _ i)
      have h3 : 1 / (2 * √r) ≤ 1 / (2 * √(s / 2)) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.1.le) zero_le_two)
      have hab := abs_add_le (∑ i : ι, p.1 i * eucCoordPartial i φ (r • p.1 + √r • p.2))
        ((1 / (2 * √r)) * ∑ i : ι, p.2 i * eucCoordPartial i φ (r • p.1 + √r • p.2))
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * √r))] at hab
      exact (hab.trans (add_le_add h1 (mul_le_mul h3 h2 (abs_nonneg _) (by positivity)))).trans_eq
        (by ring))
    ((integrable_const _).add ((hnz.comp_snd (μ := P)).const_mul _))
    (ae_of_all _ fun p r hr ↦ by
      have hpath : HasDerivAt (fun t : ℝ ↦ t • p.1 + √t • p.2) (p.1 + (1 / (2 * √r)) • p.2) r :=
        (by simpa using (hasDerivAt_id r).smul_const p.1 : HasDerivAt (fun t : ℝ ↦ t • p.1) p.1 r
          ).add ((Real.hasDerivAt_sqrt (lt_trans (by linarith) hr.1).ne').smul_const p.2)
      have hval : fderiv ℝ φ (r • p.1 + √r • p.2) (p.1 + (1 / (2 * √r)) • p.2) = F' r p := by
        rw [map_add, map_smul, smul_eq_mul, fderiv_eq_sum_eucCoordPartial,
          fderiv_eq_sum_eucCoordPartial]
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, hval] using
        ((hφ_diff (r • p.1 + √r • p.2)).hasFDerivAt.comp r hpath.hasFDerivAt).hasDerivAt)).2
  have hu1 (i : ι) :
      Integrable (fun u : E ↦ tiltMean P u s i * eucCoordPartial i φ u) (slLaw P s) :=
    integrable_of_bounded (C := R * M)
      ((Differentiable.continuous fun u ↦ differentiableAt_tiltMean_apply P u hs i).mul
        (hφ_cp i).continuous).aestronglyMeasurable
      (ae_of_all _ fun u ↦ abs_mul_le_mul
        ((PiLp.norm_apply_le _ i).trans (norm_tiltMean_le hsupp u hs)) (hM_u u i))
  have hu2 (i : ι) :
      Integrable (fun u : E ↦ eucCoordPartial i (eucCoordPartial i φ) u) (slLaw P s) :=
    integrable_of_bounded (measurable_eucCoordPartial i (eucCoordPartial i φ)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ hM_uu u i)
  refine ⟨?_, ((integrable_finsetSum Finset.univ fun i _ ↦ hu1 i).add
    ((integrable_finsetSum Finset.univ fun i _ ↦ hu2 i).const_mul (1 / 2))).congr
      (ae_of_all _ fun _ ↦ by
        simp only [Pi.add_apply, inner_gradient_eq_sum_eucCoordPartial, laplacian_def])⟩
  rw [show (fun r ↦ slExpectation P (fun u _ ↦ φ u) r) = fun r ↦ ∫ p, F r p ∂μ from funext fun r ↦
    slExpectation_eq_integral_prod P (fun u _ ↦ φ u) r hφ_diff.continuous.aestronglyMeasurable]
  have ht1 (i : ι) :
      Integrable (fun p : E × E ↦ p.1 i * eucCoordPartial i φ (s • p.1 + √s • p.2)) μ :=
    integrable_of_bounded (C := R * M)
      (((cont_coord i).comp continuous_fst).mul (hm_sl i)).aestronglyMeasurable
      (hsupp_p.mono fun p hp ↦ abs_mul_le_mul ((PiLp.norm_apply_le p.1 i).trans hp) (hM_u _ i))
  have ht2 (i : ι) :
      Integrable (fun p : E × E ↦ p.2 i * eucCoordPartial i φ (s • p.1 + √s • p.2)) μ :=
    ((hnz.comp_snd (μ := P)).const_mul M).mono'
      (((cont_coord i).comp continuous_snd).mul (hm_sl i)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, mul_comm M]
        exact abs_mul_le_mul (PiLp.norm_apply_le p.2 i) (hM_u _ i))
  have hdrift (i : ι) : ∫ p : E × E, p.1 i * eucCoordPartial i φ (s • p.1 + √s • p.2) ∂μ =
      ∫ u, tiltMean P u s i * eucCoordPartial i φ u ∂(slLaw P s) := by
    rw [integral_mul_slPerturb P hs (integrable_of_bounded (cont_coord i).aestronglyMeasurable
      (hsupp.mono fun x hx ↦ (PiLp.norm_apply_le x i).trans hx))
      (hφ_cp i).continuous.measurable (fun u ↦ hM_u u i)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [tiltMean_apply_eq_tiltRatio P u hs i])
  have hdiff_ibp (i : ι) :
      (1 / (2 * √s)) * ∫ p : E × E, p.2 i * eucCoordPartial i φ (s • p.1 + √s • p.2) ∂μ =
        (1 / 2) * ∫ u, eucCoordPartial i (eucCoordPartial i φ) u ∂(slLaw P s) := by
    rw [integral_prod _ (ht2 i)]
    have hinner (x : E) : ∫ z : E, z i * eucCoordPartial i φ (s • x + √s • z) ∂γ =
        √s * ∫ z : E, eucCoordPartial i (eucCoordPartial i φ) (s • x + √s • z) ∂γ := by
      let ψ : E → ℝ := fun z ↦ eucCoordPartial i φ (s • x + √s • z)
      have hψ_d : Differentiable ℝ ψ :=
        (hφ_cp i).comp ((differentiable_const (s • x)).add (differentiable_id.const_smul √s))
      have hψ_cp (z : E) : eucCoordPartial i ψ z =
          √s * eucCoordPartial i (eucCoordPartial i φ) (s • x + √s • z) :=
        eucCoordPartial_comp_affine i ((hφ_cp i) (s • x + √s • z))
      rw [integral_coord_mul_stdGaussian_gen i hψ_d
        ((hnz.const_mul M).mono' ((cont_coord i).mul hψ_d.continuous).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, mul_comm M]
            exact abs_mul_le_mul (PiLp.norm_apply_le z i) (hM_u _ i)))
        (integrable_of_bounded (measurable_eucCoordPartial i ψ).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [hψ_cp z, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hM_uu _ i) (Real.sqrt_nonneg _)))]
      simp_rw [hψ_cp]; exact integral_const_mul _ _
    simp_rw [hinner, integral_const_mul]
    rw [show (1 / (2 * √s)) * (√s * ∫ x : E, ∫ z : E,
        eucCoordPartial i (eucCoordPartial i φ) (s • x + √s • z) ∂γ ∂P) =
        (1 / 2) *
          ∫ x : E, ∫ z : E, eucCoordPartial i (eucCoordPartial i φ) (s • x + √s • z) ∂γ ∂P by
      have hsq : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'; field_simp [hsq]]
    congr 1; have hcp2_m := measurable_eucCoordPartial i (eucCoordPartial i φ)
    rw [← integral_prod _ (integrable_of_bounded
      (f := fun p : E × E ↦ eucCoordPartial i (eucCoordPartial i φ) (s • p.1 + √s • p.2))
      (hcp2_m.comp (cont_slMap s).measurable).aestronglyMeasurable (ae_of_all _ fun _ ↦ hM_uu _ i))]
    exact (slExpectation_eq_integral_prod P (fun u _ ↦ eucCoordPartial i (eucCoordPartial i φ) u) s
      hcp2_m.aestronglyMeasurable).symm
  refine hmain.congr_deriv ?_; dsimp only [F']
  rw [integral_add (integrable_finsetSum _ fun i _ ↦ ht1 i)
      ((integrable_finsetSum _ fun i _ ↦ ht2 i).const_mul _),
    integral_finsetSum _ fun i _ ↦ ht1 i, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ ht2 i, Finset.mul_sum]
  simp_rw [hdrift, hdiff_ibp]
  rw [← integral_finsetSum _ fun i _ ↦ hu1 i, ← Finset.mul_sum,
    ← integral_finsetSum _ fun i _ ↦ hu2 i, ← integral_const_mul,
    ← integral_add (integrable_finsetSum _ fun i _ ↦ hu1 i)
      ((integrable_finsetSum _ fun i _ ↦ hu2 i).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [inner_gradient_eq_sum_eucCoordPartial, laplacian_def])

/-- **Fokker–Planck generator derivative for `slExpectation`**: for bounded-support `P`, `s > 0`,
and `g : E → ℝ → ℝ` with uniform bounds on `∂_r g` near `s` and `∂_{u_i} g`, `∂²_{u_i} g` at `s`,
`d/ds slExpectation P g s = ∫ u, (∂_s g + ⟪tiltMean, ∇g⟫ + (1 / 2) Δg) ∂(slLaw P s)`. -/
theorem hasDerivAt_slExpectation {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : ∀ᵐ x ∂P, ‖x‖ ≤ R) (g : EuclideanSpace ℝ ι → ℝ → ℝ) {s : ℝ} (hs : 0 < s)
    (hg_diff_u : ∀ r ∈ Ioo (s / 2) (s + 1), Differentiable ℝ (fun u ↦ g u r))
    (hg_diff_cp : ∀ i : ι, Differentiable ℝ (fun u ↦ eucCoordPartial i (fun y ↦ g y s) u))
    (hg_diff_t : ∀ u r, r ∈ Ioo (s / 2) (s + 1) → HasDerivAt (g u) (deriv (g u) r) r)
    {M : ℝ} (hM_t : ∀ u r, r ∈ Ioo (s / 2) (s + 1) → |deriv (g u) r| ≤ M)
    (hM_u : ∀ u i, |eucCoordPartial i (fun y ↦ g y s) u| ≤ M)
    (hM_uu : ∀ u i, |eucCoordPartial i (eucCoordPartial i (fun y ↦ g y s)) u| ≤ M) :
    HasDerivAt (slExpectation P g)
      (∫ u, (deriv (g u) s + ⟪tiltMean P u s, ∇ (fun y ↦ g y s) u⟫_ℝ +
        (1 / 2) * laplacian (fun y ↦ g y s) u) ∂(slLaw P s)) s := by
  let E := EuclideanSpace ℝ ι; let φ : E → ℝ := fun u ↦ g u s
  have hs_mem : s ∈ Ioo (s / 2) (s + 1) := ⟨by linarith, by linarith⟩
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM_t 0 s hs_mem)
  obtain ⟨hterm2, hint_spatial⟩ := hasDerivAt_slExpectation_timeIndep hsupp φ hs
    (hg_diff_u s hs_mem) hg_diff_cp hM_nn hM_u hM_uu
  have hdq (u : E) {r : ℝ} (hr : r ∈ Ioo (s / 2) (s + 1)) : |g u r - g u s| ≤ M * |r - s| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Ioo (s / 2) (s + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hg_diff_t u t ht).hasDerivWithinAt)
        (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hM_t u t ht) hs_mem hr
  have hmem : Ioo (s / 2) (s + 1) \ {s} ∈ 𝓝[≠] s := by
    rw [Set.sdiff_eq, Set.inter_comm]
    exact inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith) (by linarith))
  have hslope (u : E) :
      Tendsto (fun r ↦ (g u r - g u s) / (r - s)) (𝓝[≠] s) (𝓝 (deriv (g u) s)) := by
    convert hasDerivAt_iff_tendsto_slope.mp (hg_diff_t u s hs_mem) using 1
    ext r; exact (slope_def_field (g u) s r).symm
  have hterm1 : Tendsto
      (fun r : ℝ ↦ (slExpectation P g r - slExpectation P (fun u _ ↦ φ u) r) / (r - s))
      (𝓝[≠] s) (𝓝 (∫ u, deriv (g u) s ∂(slLaw P s))) := by
    rw [tendsto_congr' (by
      filter_upwards [hmem] with r ⟨hr, _⟩
      have hrp : 0 < r := lt_trans (by linarith) hr.1
      have hφ_b := abs_le_of_eucCoordPartial_le (hg_diff_u s hs_mem) hM_nn hM_u
      have hg_d := integrable_mul_slDensity_of_linear_growth hsupp hrp (hg_diff_u r hr).continuous
        (A := |g 0 s| + M * (s + 1)) (B := (Fintype.card ι : ℝ) * M) (by positivity) fun u ↦ by
          have h1 := (hdq u hr).trans <| mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩ : |r - s| ≤ s + 1) hM_nn
          linarith [show |g u r| ≤ |g u r - g u s| + |g u s| by
            simpa using abs_add_le (g u r - g u s) (g u s), hφ_b u]
      have hφ_d := integrable_mul_slDensity_of_linear_growth hsupp hrp
        (hg_diff_u s hs_mem).continuous (by positivity) hφ_b
      rw [slExpectation_eq_integral_mul_slDensity P g hrp,
        slExpectation_eq_integral_mul_slDensity P (fun u _ ↦ φ u) hrp,
        ← integral_sub hg_d hφ_d, ← integral_div]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [φ]; ring) :
      (fun r : ℝ ↦ (slExpectation P g r - slExpectation P (fun u _ ↦ φ u) r) / (r - s))
        =ᶠ[𝓝[≠] s] fun r ↦ ∫ u : E, ((g u r - g u s) / (r - s)) * slDensity P r u)]
    have hlim_dens (u : E) : Tendsto (fun r ↦ slDensity P r u) (𝓝[≠] s) (𝓝 (slDensity P s u)) := by
      refine (ContinuousAt.congr ?_ (EventuallyEq.symm <| Filter.eventually_of_mem (Ioi_mem_nhds hs)
        fun r hr ↦ slDensity_of_pos P hr u)).tendsto.mono_left nhdsWithin_le_nhds
      exact ((ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity))).mul
        (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (by fun_prop) (by positivity)))).mul
        (hasDerivAt_expQuadPartition P u hs).continuousAt
    let C_s : ℝ := (π * s) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp ((s + 1) ^ 2 * R ^ 2 / s)
    let c_s : ℝ := 1 / (4 * (s + 1))
    have hconv : Tendsto (fun r : ℝ ↦ ∫ u : E, ((g u r - g u s) / (r - s)) * slDensity P r u)
        (𝓝[≠] s) (𝓝 (∫ u : E, deriv (g u) s * slDensity P s u)) :=
      tendsto_integral_filter_of_dominated_convergence
        (fun u : E ↦ (M * C_s) * Real.exp (-c_s * ‖u‖ ^ 2))
        (by filter_upwards [hmem] with r ⟨hr, _⟩
            exact ((((hg_diff_u r hr).continuous.sub (hg_diff_u s hs_mem).continuous).div_const
              _).mul (continuous_slDensity P (lt_trans (by linarith) hr.1))).aestronglyMeasurable)
        (by filter_upwards [hmem] with r ⟨hr, hne⟩
            have hrp : 0 < r := lt_trans (by linarith) hr.1
            refine ae_of_all _ fun u ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (slDensity_pos P hrp u).le]
            exact (mul_le_mul ((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr (hdq u hr))
              (slDensity_le_gaussian hsupp hs hr u) (slDensity_pos P hrp u).le hM_nn).trans_eq
              (by ring))
        ((integrable_exp_neg_sq (ι := ι) (by positivity : 0 < c_s)).const_mul (M * C_s))
        (ae_of_all _ fun u ↦ (hslope u).mul (hlim_dens u))
    rwa [← slExpectation_eq_integral_mul_slDensity P (fun u _ ↦ deriv (g u) s) hs] at hconv
  have hint_dt : Integrable (fun u : E ↦ deriv (g u) s) (slLaw P s) := integrable_of_bounded
    (aestronglyMeasurable_of_tendsto_ae (𝓝[≠] s)
      (f := fun r u ↦ if r ∈ Ioo (s / 2) (s + 1) then (g u r - g u s) / (r - s) else 0)
      (fun r ↦ by
        by_cases hr : r ∈ Ioo (s / 2) (s + 1)
        · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
          exact (((hg_diff_u r hr).continuous.sub
            (hg_diff_u s hs_mem).continuous).div_const _).aestronglyMeasurable
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hr]; exact aestronglyMeasurable_const)
      (ae_of_all _ fun u ↦ (hslope u).congr' (by filter_upwards [hmem] with r ⟨hr, _⟩; simp [hr])))
    (ae_of_all _ fun u ↦ hM_t u s hs_mem)
  have hsum := hterm1.add (hasDerivAt_iff_tendsto_slope.mp hterm2)
  rw [show (∫ u, deriv (g u) s ∂(slLaw P s)) +
      ∫ u, (⟪tiltMean P u s, ∇ φ u⟫_ℝ + (1 / 2) * laplacian φ u) ∂(slLaw P s) =
      ∫ u, (deriv (g u) s + ⟪tiltMean P u s, ∇ φ u⟫_ℝ +
        (1 / 2) * laplacian φ u) ∂(slLaw P s) from by
    rw [← integral_add hint_dt hint_spatial]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)] at hsum
  rw [hasDerivAt_iff_tendsto_slope]
  refine hsum.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r _ ↦ ?_)
  simp only [slope_def_field]
  change (slExpectation P g r - slExpectation P (fun u _ ↦ φ u) r) / (r - s) +
    (slExpectation P (fun u _ ↦ φ u) r - slExpectation P (fun u _ ↦ φ u) s) / (r - s) =
    (slExpectation P g r - slExpectation P g s) / (r - s)
  change _ + (_ - slExpectation P g s) / _ = _; ring

end DecidablePartials

end FokkerPlanckGenerator

end PaperLib.ProbabilityTheory
