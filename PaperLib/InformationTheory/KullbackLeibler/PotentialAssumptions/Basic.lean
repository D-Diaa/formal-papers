/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev

import PaperLib.InformationTheory.KullbackLeibler.PotentialAssumptions.QuadraticLogSobolev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Potential Regularity, Gibbs Tempering, and Relative Fisher Information

Standalone analytical foundations on real Hilbert spaces and measurable spaces for:
1. Lipschitz Fréchet-derivative and uniform second-derivative operator-norm bounds deduced from
   differentiable or `C²` regularity together with a Lipschitz gradient, plus first-order
   optimality and finite global minimizer predicates (`HasFiniteGlobalMinimizers`).
2. Monotonicity of Gibbs exponential integrability and probability normalization in inverse
   temperature (`integrable_exp_neg_mul_of_le`, `isProbabilityMeasure_gibbsMeasure_of_le`), and
   integrability and logarithmic Sobolev inequalities for the normalized quadratic Gaussian Gibbs
   measure `MeasureTheory.gibbsMeasure volume b (fun y ↦ ‖y‖ ^ 2 / 2)`.
3. Extended (`ℝ≥0∞`-valued) relative Fisher information `relativeFisherInfo`, density logarithmic
   Sobolev inequalities `DensitySatisfiesLSI`, and temperature-indexed (pointwise-in-temperature)
   Gibbs logarithmic Sobolev inequalities `AssumesGibbsLSI`.

All results are proved under standard Lean axioms. Related components live in dedicated modules:
- Coordinate-free Lipschitz-gradient smoothness (`TauCeti.HasLipschitzGrad`) and Lipschitz-Hessian
  second-order theory (`PaperLib.Optimization.HasLipschitzHessian`):
  `PaperLib.Optimization.FirstOrder.Smoothness` and
  `PaperLib.Optimization.SecondOrder.SecondOrderStationarity`.
- Pinsker's inequalities: `PaperLib.InformationTheory.KullbackLeibler.Pinsker`.
- Single-variable bounded-oscillation concentration:
  `PaperLib.Probability.Concentration.FiniteSample.Hoeffding`.
- Holley–Stroock bounded-perturbation stability
  (`MeasureTheory.Measure.LogSobolevInequality.tilted`):
  `PaperLib.Probability.LogSobolev.HolleyStroock`.
- Quadratic Gaussian Gibbs logarithmic Sobolev inequality for `x ↦ ‖x‖ ^ 2`:
  `PaperLib.InformationTheory.KullbackLeibler.PotentialAssumptions.QuadraticLogSobolev`.

## Main definitions

- `PaperLib.InformationTheory.HasFiniteGlobalMinimizers`: predicate asserting a global lower bound
  `U_star`, nonemptiness, and finiteness of the global minimizer set `{x | U x = U_star}`.
- `PaperLib.InformationTheory.relativeFisherInfo`: extended (`ℝ≥0∞`) relative Fisher information
  `∫⁻ z, ENNReal.ofReal (‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z) ∂μ`.
- `PaperLib.InformationTheory.DensitySatisfiesLSI`: logarithmic Sobolev inequality predicate for a
  strictly positive probability density `q` against a reference measure `μ`, formulated in `ℝ≥0∞`.
- `PaperLib.InformationTheory.AssumesGibbsLSI`: temperature-indexed (pointwise-in-temperature)
  Gibbs logarithmic Sobolev inequality predicate requiring `0 < ρ a`,
  `IsProbabilityMeasure (MeasureTheory.gibbsMeasure volume a U)`, and
  `LogSobolevInequality (1 / ρ a)` for `a ≥ a₀` (where `ρ a` may vary with `a` and is not
  uniform unless bounded away from zero).

## Main results

- `PaperLib.InformationTheory.lipschitzWith_fderiv_of_lipschitzWith_gradient` and
  `PaperLib.InformationTheory.norm_fderiv_fderiv_le_of_lipschitzWith_gradient`: `L`-Lipschitzness of
  `fderiv ℝ U` for differentiable `U` with `L`-Lipschitz gradient, and the uniform operator-norm
  bound `‖fderiv ℝ (fderiv ℝ U) x‖ ≤ L` when `U ∈ C²`.
- `PaperLib.InformationTheory.gradient_eq_zero_of_isMinOn`,
  `PaperLib.InformationTheory.HasFiniteGlobalMinimizers.isMinOn_of_eq`, and
  `PaperLib.InformationTheory.HasFiniteGlobalMinimizers.gradient_eq_zero_of_eq`: first-order
  optimality at differentiable global minimizers.
- `PaperLib.InformationTheory.integrable_exp_neg_mul_of_le` and
  `PaperLib.InformationTheory.isProbabilityMeasure_gibbsMeasure_of_le`: Gibbs tempering
  integrability and probability normalization for `a ≥ a₀ > 0` under a `ν`-a.e. lower bound.
- `PaperLib.InformationTheory.integrable_exp_neg_mul_half_norm_sq` and
  `PaperLib.InformationTheory.logSobolevInequality_gibbsMeasure_half_norm_sq`: integrability and
  logarithmic Sobolev inequality with constant `1 / b` for the Gaussian Gibbs measure with
  potential `y ↦ ‖y‖ ^ 2 / 2`.
- `PaperLib.InformationTheory.relativeFisherInfo_def`,
  `PaperLib.InformationTheory.relativeFisherInfo_eq_ofReal_integral`,
  `PaperLib.InformationTheory.relativeFisherInfo_eq_top_of_not_integrable`, and
  `PaperLib.InformationTheory.relativeFisherInfo_self`: representation, divergence when
  non-integrable, and vanishing on strictly positive identical densities.
- `PaperLib.InformationTheory.DensitySatisfiesLSI_def`,
  `PaperLib.InformationTheory.DensitySatisfiesLSI.pos`,
  `PaperLib.InformationTheory.DensitySatisfiesLSI.density_pos`,
  `PaperLib.InformationTheory.DensitySatisfiesLSI.isProbabilityMeasure`,
  `PaperLib.InformationTheory.DensitySatisfiesLSI.klDiv_le`,
  `PaperLib.InformationTheory.DensitySatisfiesLSI.mono`, and
  `PaperLib.InformationTheory.not_densitySatisfiesLSI_zero`: projections, monotonicity in `ρ`,
  and exclusion of the zero density.
- `PaperLib.InformationTheory.AssumesGibbsLSI_def`,
  `PaperLib.InformationTheory.AssumesGibbsLSI.rate_pos`,
  `PaperLib.InformationTheory.AssumesGibbsLSI.isProbabilityMeasure`, and
  `PaperLib.InformationTheory.AssumesGibbsLSI.logSobolevInequality`: API lemmas for the
  temperature-indexed Gibbs logarithmic Sobolev inequality.

## References

- D. Bakry, M. Émery, "Diffusions hypercontractives", *Séminaire de Probabilités XIX*, Lecture
  Notes in Math. 1123, Springer (1985), 177–206, DOI:10.1007/bfb0075847.
- D. Bakry, I. Gentil, M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*, Springer
  (2014), DOI:10.1007/978-3-319-00227-9.
- S. G. Bobkov, M. Ledoux, "From Brunn-Minkowski to Brascamp-Lieb and to logarithmic Sobolev
  inequalities", *Geom. Funct. Anal.* 10 (2000), 1028–1052, DOI:10.1007/pl00001645.
- L. Gross, "Logarithmic Sobolev inequalities", *Amer. J. Math.* 97 (1975), 1061–1083,
  DOI:10.2307/2373688.
- M. Ledoux, *The Concentration of Measure Phenomenon*, Math. Surveys Monogr. 89, AMS (2001/2005),
  DOI:10.1090/surv/089.
- C. Villani, *Optimal Transport: Old and New*, Grundlehren Math. Wiss. 338, Springer (2009),
  DOI:10.1007/978-3-540-71050-9.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Potential Regularity and Finite Global Minimizers -/

/-- If `U : E → ℝ` is differentiable everywhere on a real Hilbert space `E` and `gradient U` is
`L`-Lipschitz, then `fderiv ℝ U` is `L`-Lipschitz via Riesz duality. -/
theorem lipschitzWith_fderiv_of_lipschitzWith_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hL : LipschitzWith L (gradient U)) :
    LipschitzWith L (fderiv ℝ U) := by
  intro x y
  have hx : fderiv ℝ U x = InnerProductSpace.toDual ℝ E (gradient U x) :=
    (hU x).hasGradientAt.hasFDerivAt.fderiv
  have hy : fderiv ℝ U y = InnerProductSpace.toDual ℝ E (gradient U y) :=
    (hU y).hasGradientAt.hasFDerivAt.fderiv
  rw [hx, hy, (InnerProductSpace.toDual ℝ E).isometry.edist_eq]
  exact hL x y

/-- If `U : E → ℝ` is `C²` on a real Hilbert space `E` and `gradient U` is `L`-Lipschitz, then
its second Fréchet derivative satisfies the uniform operator-norm bound
`‖fderiv ℝ (fderiv ℝ U) x‖ ≤ L` for every `x : E`. -/
theorem norm_fderiv_fderiv_le_of_lipschitzWith_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ} {L : ℝ≥0}
    (hU : ContDiff ℝ 2 U) (hL : LipschitzWith L (gradient U)) (x : E) :
    ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ L := by
  have hlip :=
    lipschitzWith_fderiv_of_lipschitzWith_gradient (hU.differentiable (by norm_num)) hL
  exact norm_fderiv_le_of_lip' ℝ L.coe_nonneg
    (.of_forall fun y ↦ by simpa only [dist_eq_norm] using hlip.dist_le_mul y x)

/-- At any global minimizer `x_star` of `U : E → ℝ` where `U` is Fréchet differentiable, the
gradient `gradient U x_star` vanishes. -/
theorem gradient_eq_zero_of_isMinOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : E → ℝ} {x_star : E} (hU_diff : DifferentiableAt ℝ U x_star)
    (hmin : IsMinOn U univ x_star) :
    gradient U x_star = 0 := by
  have hf : fderiv ℝ U x_star = 0 :=
    hU_diff.hasFDerivAt.fderiv.trans
      ((hmin.isLocalMin univ_mem).hasFDerivAt_eq_zero hU_diff.hasFDerivAt)
  simp only [gradient, hf, map_zero]

/-- Predicate asserting that `U : E → ℝ` is bounded below by `U_star` and attains `U_star` on a
nonempty finite set of global minimizers. -/
structure HasFiniteGlobalMinimizers {E : Type*} (U : E → ℝ) (U_star : ℝ) : Prop where
  /-- Global lower bound `U_star ≤ U x`. -/
  is_lower_bound : ∀ x : E, U_star ≤ U x
  /-- Existence of at least one global minimizer attaining `U_star`. -/
  minimizers_nonempty : {x : E | U x = U_star}.Nonempty
  /-- Finiteness of the set of global minimizers attaining `U_star`. -/
  minimizers_finite : {x : E | U x = U_star}.Finite

/-- Under `HasFiniteGlobalMinimizers U U_star`, any point attaining `U_star` is a global
minimizer of `U`. -/
theorem HasFiniteGlobalMinimizers.isMinOn_of_eq {E : Type*} {U : E → ℝ} {U_star : ℝ}
    (hU : HasFiniteGlobalMinimizers U U_star) {x_star : E} (hx : U x_star = U_star) :
    IsMinOn U univ x_star := by
  intro x _
  rw [hx]
  exact hU.is_lower_bound x

/-- Under `HasFiniteGlobalMinimizers U U_star` on a real Hilbert space, the gradient of `U`
vanishes at every point attaining `U_star` where `U` is Fréchet differentiable. -/
theorem HasFiniteGlobalMinimizers.gradient_eq_zero_of_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ} {U_star : ℝ}
    (hU : HasFiniteGlobalMinimizers U U_star) {x_star : E}
    (hU_diff : DifferentiableAt ℝ U x_star) (hx : U x_star = U_star) :
    gradient U x_star = 0 :=
  gradient_eq_zero_of_isMinOn hU_diff (hU.isMinOn_of_eq hx)

/-! ### Gibbs Tempering Integrability and Normalized Quadratic Gaussian Gibbs LSI -/

/-- If `exp (-a₀ * U)` is `ν`-integrable for some `0 < a₀` and `U` is bounded below `ν`-a.e. by
`U_star`, then `exp (-a * U)` remains `ν`-integrable for every `a ≥ a₀`. -/
theorem integrable_exp_neg_mul_of_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U : α → ℝ} {a₀ a U_star : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (h_int : Integrable (fun x ↦ Real.exp (-a₀ * U x)) ν) (hlow : ∀ᵐ x ∂ν, U_star ≤ U x) :
    Integrable (fun x ↦ Real.exp (-a * U x)) ν := by
  have hm0 : AEStronglyMeasurable (fun x ↦ Real.exp (-a₀ * U x)) ν :=
    h_int.aestronglyMeasurable
  have ha₀_ne : (-a₀) ≠ 0 := neg_ne_zero.mpr ha₀.ne'
  have hmU : AEMeasurable U ν := by
    have hlog : AEMeasurable (fun x ↦ (-a₀)⁻¹ * Real.log (Real.exp (-a₀ * U x))) ν :=
      (Real.measurable_log.comp_aemeasurable hm0.aemeasurable).const_mul (-a₀)⁻¹
    refine hlog.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.log_exp, inv_mul_cancel_left₀ ha₀_ne]
  have hm : AEStronglyMeasurable (fun x ↦ Real.exp (-a * U x)) ν :=
    (hmU.const_mul (-a)).exp.aestronglyMeasurable
  have hdom : Integrable (fun x ↦ Real.exp (-(a - a₀) * U_star) * Real.exp (-a₀ * U x)) ν :=
    h_int.const_mul _
  refine hdom.mono' hm ?_
  filter_upwards [hlow] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (a - a₀) * U_star ≤ (a - a₀) * U x :=
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha)
  linarith

/-- Against a nonzero reference measure `ν`, if `exp (-a₀ * U)` is `ν`-integrable for some
`0 < a₀` and `U_star ≤ U` `ν`-a.e., then `MeasureTheory.gibbsMeasure ν a U` is a probability
measure for every `a ≥ a₀`. -/
theorem isProbabilityMeasure_gibbsMeasure_of_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [NeZero ν] {U : α → ℝ} {a₀ a U_star : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (h_int : Integrable (fun x ↦ Real.exp (-a₀ * U x)) ν) (hlow : ∀ᵐ x ∂ν, U_star ≤ U x) :
    IsProbabilityMeasure (MeasureTheory.gibbsMeasure ν a U) :=
  MeasureTheory.isProbabilityMeasure_gibbsMeasure
    (by simpa only [neg_mul] using integrable_exp_neg_mul_of_le ha₀ ha h_int hlow)

/-- On a finite-dimensional real inner product space `E`, `y ↦ Real.exp (-b * (‖y‖ ^ 2 / 2))`
is integrable against `volume` for every `b > 0`. -/
theorem integrable_exp_neg_mul_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : E ↦ Real.exp (-b * (‖y‖ ^ 2 / 2))) volume := by
  have h_eq : (fun y : E ↦ Real.exp (-b * (‖y‖ ^ 2 / 2))) =
      fun y : E ↦ Real.exp (-(b / 2) * ‖y‖ ^ 2) := by
    ext y
    congr 1
    ring
  rw [h_eq]
  exact integrable_exp_neg_mul_norm_sq (E := E) (half_pos hb)

/-- **Normalized quadratic Gaussian Gibbs logarithmic Sobolev inequality**: on any
finite-dimensional real inner product space `E`, for every `b > 0`, the Gibbs measure
`MeasureTheory.gibbsMeasure volume b (fun y ↦ ‖y‖ ^ 2 / 2)` satisfies the logarithmic Sobolev
inequality with constant `1 / b`. -/
theorem logSobolevInequality_gibbsMeasure_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : ℝ} (hb : 0 < b) :
    (MeasureTheory.gibbsMeasure volume b (fun y : E ↦ ‖y‖ ^ 2 / 2)).LogSobolevInequality
      (1 / b) := by
  have h_pot : (fun y : E ↦ ‖y‖ ^ 2 / 2) = (fun y : E ↦ (2 : ℝ)⁻¹ * ‖y‖ ^ 2) := by
    ext y
    ring
  have h_gibbs : MeasureTheory.gibbsMeasure volume b (fun y : E ↦ ‖y‖ ^ 2 / 2) =
      MeasureTheory.gibbsMeasure volume (b / 2) (fun y : E ↦ ‖y‖ ^ 2) := by
    rw [h_pot, ← MeasureTheory.gibbsMeasure_smul_temp, mul_comm, ← div_eq_mul_inv]
  have h_const : 1 / (2 * (b / 2)) = 1 / b := by
    rw [mul_div_cancel₀ _ two_ne_zero]
  rw [h_gibbs, ← h_const]
  exact logSobolevInequality_gibbsMeasure_norm_sq (E := E) (half_pos hb)

/-! ### Extended Relative Fisher Information and Logarithmic Sobolev Inequalities -/

/-- Extended (`ℝ≥0∞`-valued) relative Fisher information
`Fi(p ‖ q) = ∫⁻ z, ENNReal.ofReal (‖∇ log (p(z) / q(z))‖^2 * p(z)) dμ(z)` of densities
`p, q : E → ℝ` with respect to a reference measure `μ`. -/
@[expose] def relativeFisherInfo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (p q : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z) ∂μ

/-- Definitional unfolding of `relativeFisherInfo`. -/
theorem relativeFisherInfo_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (p q : E → ℝ) :
    relativeFisherInfo μ p q =
      ∫⁻ z, ENNReal.ofReal (‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z) ∂μ :=
  rfl

/-- When `p` is nonnegative everywhere and `z ↦ ‖gradient (fun w ↦ log (p w / q w)) z‖ ^ 2 * p z`
is `μ`-integrable, `relativeFisherInfo μ p q` equals `ENNReal.ofReal` of its Bochner integral. -/
theorem relativeFisherInfo_eq_ofReal_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (μ : Measure E)
    {p q : E → ℝ} (hp : ∀ z, 0 ≤ p z)
    (hint : Integrable (fun z ↦ ‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z) μ) :
    relativeFisherInfo μ p q =
      ENNReal.ofReal (∫ z, ‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z ∂μ) := by
  rw [relativeFisherInfo_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (hp z))]

/-- When `p` is nonnegative everywhere and the Fisher integrand is `μ`-a.e. strongly measurable
but not `μ`-integrable, `relativeFisherInfo μ p q` equals `∞`. -/
theorem relativeFisherInfo_eq_top_of_not_integrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (μ : Measure E)
    {p q : E → ℝ} (hp : ∀ z, 0 ≤ p z)
    (hm : AEStronglyMeasurable
      (fun z ↦ ‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z) μ)
    (hni : ¬ Integrable (fun z ↦ ‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z) μ) :
    relativeFisherInfo μ p q = (∞ : ℝ≥0∞) := by
  by_contra hne
  have hlt : relativeFisherInfo μ p q < ⊤ := lt_top_iff_ne_top.mpr hne
  have hfin : HasFiniteIntegral
      (fun z ↦ ‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z) μ := by
    rw [HasFiniteIntegral]
    have h_enorm : (fun z ↦ ‖‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z‖ₑ) =
        fun z ↦ ENNReal.ofReal (‖gradient (fun w ↦ Real.log (p w / q w)) z‖ ^ 2 * p z) := by
      ext z
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hp z))]
    rw [h_enorm]
    exact hlt
  exact hni ⟨hm, hfin⟩

/-- The extended relative Fisher information of a strictly positive density `p` with respect to
itself vanishes. -/
@[simp]
theorem relativeFisherInfo_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) {p : E → ℝ}
    (hp : ∀ z, 0 < p z) :
    relativeFisherInfo μ p p = 0 := by
  have hlog : (fun w ↦ Real.log (p w / p w)) = fun _ ↦ (0 : ℝ) := by
    ext w
    rw [div_self (hp w).ne', Real.log_one]
  rw [relativeFisherInfo_def, hlog]
  simp only [gradient_fun_const, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, ENNReal.ofReal_zero, lintegral_zero]

/-- Logarithmic Sobolev inequality in `ℝ≥0∞` for a strictly positive probability density `q`
under `μ` with constant `ρ > 0`: `klDiv (p dμ) (q dμ) ≤ ENNReal.ofReal (1 / (2 * ρ)) * Fi(p ‖ q)`
for every `C²` strictly positive density `p` such that `p dμ` is a probability measure. -/
def DensitySatisfiesLSI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (q : E → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (∀ z, 0 < q z) ∧
    IsProbabilityMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (q z))) ∧
    ∀ p : E → ℝ, ContDiff ℝ 2 p → (∀ z, 0 < p z) →
      IsProbabilityMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (p z))) →
      klDiv (μ.withDensity (fun z ↦ ENNReal.ofReal (p z)))
        (μ.withDensity (fun z ↦ ENNReal.ofReal (q z))) ≤
        ENNReal.ofReal (1 / (2 * ρ)) * relativeFisherInfo μ p q

/-- Definitional characterization of `DensitySatisfiesLSI`. -/
theorem DensitySatisfiesLSI_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (q : E → ℝ) (ρ : ℝ) :
    DensitySatisfiesLSI μ q ρ ↔
      0 < ρ ∧ (∀ z, 0 < q z) ∧
        IsProbabilityMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (q z))) ∧
        ∀ p : E → ℝ, ContDiff ℝ 2 p → (∀ z, 0 < p z) →
          IsProbabilityMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (p z))) →
          klDiv (μ.withDensity (fun z ↦ ENNReal.ofReal (p z)))
            (μ.withDensity (fun z ↦ ENNReal.ofReal (q z))) ≤
            ENNReal.ofReal (1 / (2 * ρ)) * relativeFisherInfo μ p q :=
  Iff.rfl

/-- Positivity of the logarithmic Sobolev constant in `DensitySatisfiesLSI`. -/
theorem DensitySatisfiesLSI.pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} {q : E → ℝ} {ρ : ℝ}
    (h : DensitySatisfiesLSI μ q ρ) :
    0 < ρ := by
  obtain ⟨hρ, _, _, _⟩ := h
  exact hρ

/-- Strict positivity of the density `q` in `DensitySatisfiesLSI`. -/
theorem DensitySatisfiesLSI.density_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} {q : E → ℝ} {ρ : ℝ}
    (h : DensitySatisfiesLSI μ q ρ) (z : E) :
    0 < q z := by
  obtain ⟨_, hq, _, _⟩ := h
  exact hq z

/-- Probability normalization of `μ.withDensity (fun z ↦ ENNReal.ofReal (q z))` in
`DensitySatisfiesLSI`. -/
theorem DensitySatisfiesLSI.isProbabilityMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {μ : Measure E} {q : E → ℝ} {ρ : ℝ} (h : DensitySatisfiesLSI μ q ρ) :
    IsProbabilityMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (q z))) := by
  obtain ⟨_, _, hprob, _⟩ := h
  exact hprob

/-- Kullback–Leibler versus extended relative Fisher information bound from
`DensitySatisfiesLSI`. -/
theorem DensitySatisfiesLSI.klDiv_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} {q : E → ℝ} {ρ : ℝ}
    (h : DensitySatisfiesLSI μ q ρ) {p : E → ℝ} (hp_cd : ContDiff ℝ 2 p)
    (hp_pos : ∀ z, 0 < p z)
    (hp_prob : IsProbabilityMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (p z)))) :
    klDiv (μ.withDensity (fun z ↦ ENNReal.ofReal (p z)))
      (μ.withDensity (fun z ↦ ENNReal.ofReal (q z))) ≤
      ENNReal.ofReal (1 / (2 * ρ)) * relativeFisherInfo μ p q := by
  obtain ⟨_, _, _, hkl⟩ := h
  exact hkl p hp_cd hp_pos hp_prob

/-- Monotonicity of `DensitySatisfiesLSI` in the logarithmic Sobolev constant for `0 < ρ' ≤ ρ`. -/
theorem DensitySatisfiesLSI.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} {q : E → ℝ} {ρ ρ' : ℝ}
    (h : DensitySatisfiesLSI μ q ρ) (hρ' : 0 < ρ') (hρ : ρ' ≤ ρ) :
    DensitySatisfiesLSI μ q ρ' := by
  refine ⟨hρ', h.density_pos, h.isProbabilityMeasure, fun p hp_cd hp_pos hp_prob ↦ ?_⟩
  refine (h.klDiv_le hp_cd hp_pos hp_prob).trans ?_
  gcongr

/-- The identically zero function never satisfies `DensitySatisfiesLSI`. -/
theorem not_densitySatisfiesLSI_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (ρ : ℝ) :
    ¬ DensitySatisfiesLSI μ (fun _ ↦ 0) ρ :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.density_pos 0)

/-- Temperature-indexed (pointwise-in-temperature) Gibbs logarithmic Sobolev inequality above
`a₀`: for every `a ≥ a₀`, `ρ a > 0`, `MeasureTheory.gibbsMeasure volume a U` is a probability
measure, and `MeasureTheory.gibbsMeasure volume a U` satisfies `LogSobolevInequality (1 / ρ a)`.
Note that `ρ a` may vary with `a ≥ a₀` and does not assert a uniform logarithmic Sobolev constant
unless `ρ` is bounded away from zero on `Set.Ici a₀`. -/
def AssumesGibbsLSI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    (U : E → ℝ) (a₀ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, a₀ ≤ a →
    0 < ρ a ∧
      IsProbabilityMeasure (MeasureTheory.gibbsMeasure volume a U) ∧
      (MeasureTheory.gibbsMeasure volume a U).LogSobolevInequality (1 / ρ a)

/-- Definitional characterization of `AssumesGibbsLSI`. -/
theorem AssumesGibbsLSI_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (U : E → ℝ) (a₀ : ℝ) (ρ : ℝ → ℝ) :
    AssumesGibbsLSI U a₀ ρ ↔
      ∀ a : ℝ, a₀ ≤ a →
        0 < ρ a ∧
          IsProbabilityMeasure (MeasureTheory.gibbsMeasure volume a U) ∧
          (MeasureTheory.gibbsMeasure volume a U).LogSobolevInequality (1 / ρ a) :=
  Iff.rfl

/-- Positivity of the pointwise rate `ρ a` at any inverse temperature `a ≥ a₀` under
`AssumesGibbsLSI`. -/
theorem AssumesGibbsLSI.rate_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] {U : E → ℝ} {a₀ : ℝ} {ρ : ℝ → ℝ}
    (h : AssumesGibbsLSI U a₀ ρ) {a : ℝ} (ha : a₀ ≤ a) :
    0 < ρ a := by
  obtain ⟨hρ, _, _⟩ := h a ha
  exact hρ

/-- Probability normalization of the Gibbs measure `MeasureTheory.gibbsMeasure volume a U` at any
inverse temperature `a ≥ a₀` under `AssumesGibbsLSI`. -/
theorem AssumesGibbsLSI.isProbabilityMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] {U : E → ℝ} {a₀ : ℝ} {ρ : ℝ → ℝ}
    (h : AssumesGibbsLSI U a₀ ρ) {a : ℝ} (ha : a₀ ≤ a) :
    IsProbabilityMeasure (MeasureTheory.gibbsMeasure volume a U) := by
  obtain ⟨_, hprob, _⟩ := h a ha
  exact hprob

/-- Gibbs logarithmic Sobolev inequality at inverse temperature `a ≥ a₀` under
`AssumesGibbsLSI`. -/
theorem AssumesGibbsLSI.logSobolevInequality {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] {U : E → ℝ} {a₀ : ℝ} {ρ : ℝ → ℝ}
    (h : AssumesGibbsLSI U a₀ ρ) {a : ℝ} (ha : a₀ ≤ a) :
    (MeasureTheory.gibbsMeasure volume a U).LogSobolevInequality (1 / ρ a) := by
  obtain ⟨_, _, hlsi⟩ := h a ha
  exact hlsi

/-! ### Boundary Checks, Non-Degenerate Examples, and Counterexamples on `ℝ` -/

example :
    let U : ℝ → ℝ := fun x ↦ x ^ 2
    ContDiff ℝ 2 U ∧ LipschitzWith 2 (gradient U) ∧
      LipschitzWith 2 (fderiv ℝ U) ∧
      (∀ x : ℝ, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ 2) ∧
      HasFiniteGlobalMinimizers U 0 ∧ gradient U 0 = 0 ∧
      Integrable (fun x ↦ Real.exp (-1 * U x)) volume ∧
      (∀ a : ℝ, 1 ≤ a → Integrable (fun x ↦ Real.exp (-a * U x)) volume) ∧
      (∀ a : ℝ, 1 ≤ a → IsProbabilityMeasure (MeasureTheory.gibbsMeasure volume a U)) ∧
      AssumesGibbsLSI U 1 (fun a ↦ 2 * a) := by
  intro U
  have hcd : ContDiff ℝ 2 U := contDiff_id.pow 2
  have hgrad (x : ℝ) : gradient U x = 2 * x := by
    rw [gradient_eq_deriv']
    simp [U]
  have hlip : LipschitzWith 2 (gradient U) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [hgrad x, hgrad y, Real.dist_eq, Real.dist_eq]
    have h_abs : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos two_pos]
    rw [h_abs, NNReal.coe_ofNat]
  have hfd_lip : LipschitzWith 2 (fderiv ℝ U) :=
    lipschitzWith_fderiv_of_lipschitzWith_gradient (hcd.differentiable (by norm_num)) hlip
  have hhess : ∀ x : ℝ, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ 2 := fun x ↦ by
    simpa only [NNReal.coe_ofNat] using norm_fderiv_fderiv_le_of_lipschitzWith_gradient hcd hlip x
  have hmin : HasFiniteGlobalMinimizers U 0 :=
    { is_lower_bound := fun x ↦ sq_nonneg x
      minimizers_nonempty := ⟨0, by norm_num [U]⟩
      minimizers_finite := by
        have h_set : {x : ℝ | U x = 0} = {0} := by ext x; simp [U]
        rw [h_set]
        exact finite_singleton 0 }
  have hgrad0 : gradient U 0 = 0 :=
    hmin.gradient_eq_zero_of_eq (hcd.differentiable (by norm_num) 0) (by norm_num [U])
  have hint1 : Integrable (fun x ↦ Real.exp (-1 * U x)) volume := by
    simpa only [neg_mul, one_mul, Real.norm_eq_abs, sq_abs, U] using
      integrable_exp_neg_mul_norm_sq (E := ℝ) one_pos
  have hint_all : ∀ a : ℝ, 1 ≤ a → Integrable (fun x ↦ Real.exp (-a * U x)) volume :=
    fun a ha ↦ integrable_exp_neg_mul_of_le one_pos ha hint1 (.of_forall hmin.is_lower_bound)
  have hprob : ∀ a : ℝ, 1 ≤ a → IsProbabilityMeasure (MeasureTheory.gibbsMeasure volume a U) :=
    fun a ha ↦ isProbabilityMeasure_gibbsMeasure_of_le one_pos ha hint1
      (.of_forall hmin.is_lower_bound)
  have hlsi : AssumesGibbsLSI U 1 (fun a ↦ 2 * a) := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le one_pos ha
    refine ⟨by positivity, hprob a ha, ?_⟩
    have h_eq : U = fun x : ℝ ↦ ‖x‖ ^ 2 := by
      ext x
      simp only [U, Real.norm_eq_abs, sq_abs]
    simpa only [h_eq] using logSobolevInequality_gibbsMeasure_norm_sq (E := ℝ) ha_pos
  exact ⟨hcd, hlip, hfd_lip, hhess, hmin, hgrad0, hint1, hint_all, hprob, hlsi⟩

-- Degenerate boundary sanity check on `δ_0`: every normalized positive test density collapses to
-- `δ_0`, forcing `klDiv = 0` identically.
example : DensitySatisfiesLSI (Measure.dirac (0 : ℝ)) (fun _ ↦ 1) 1 := by
  refine ⟨one_pos, fun _ ↦ one_pos, ?_, ?_⟩
  · have h_one : (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = 1 := by
      ext _
      exact ENNReal.ofReal_one
    rw [h_one, withDensity_one]
    infer_instance
  · intro p hp_cd _ hp_prob
    have h_one : (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = 1 := by
      ext _
      exact ENNReal.ofReal_one
    have h_univ : ENNReal.ofReal (p 0) = 1 := by
      have h1 : ((Measure.dirac (0 : ℝ)).withDensity (fun z ↦ ENNReal.ofReal (p z))) univ = 1 :=
        measure_univ
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_dirac' _ (hp_cd.continuous.measurable.ennreal_ofReal)] at h1
      exact h1
    have h_ae : (fun z ↦ ENNReal.ofReal (p z)) =ᵐ[Measure.dirac (0 : ℝ)] 1 := by
      rw [Filter.EventuallyEq, ae_dirac_iff]
      · exact h_univ
      · exact measurableSet_eq_fun (hp_cd.continuous.measurable.ennreal_ofReal) measurable_const
    rw [withDensity_congr_ae h_ae, withDensity_one, h_one, withDensity_one,
      InformationTheory.klDiv_self]
    exact _root_.zero_le

-- Nonzero finite relative Fisher information check.
example : relativeFisherInfo (Measure.dirac (0 : ℝ)) Real.exp (fun _ ↦ 1) = 1 := by
  have hlog : (fun w : ℝ ↦ Real.log (Real.exp w / 1)) = id := by
    ext w
    simp only [div_one, Real.log_exp, id_eq]
  rw [relativeFisherInfo_def, hlog, lintegral_dirac]
  have hgrad : gradient id (0 : ℝ) = 1 := by
    rw [gradient_eq_deriv', deriv_id]
  simp only [hgrad, norm_one, one_pow, one_mul, Real.exp_zero, ENNReal.ofReal_one]

-- Infinite relative Fisher information check against Lebesgue measure on `ℝ`.
example : relativeFisherInfo (volume : Measure ℝ) (fun _ ↦ 1) Real.exp = (∞ : ℝ≥0∞) := by
  have hlog : (fun w : ℝ ↦ Real.log (1 / Real.exp w)) = fun w ↦ -w := by
    ext w
    rw [one_div, Real.log_inv, Real.log_exp]
  have hgrad (z : ℝ) : gradient (fun w : ℝ ↦ Real.log (1 / Real.exp w)) z = -1 := by
    rw [hlog, gradient_eq_deriv']
    simp only [deriv_neg']
  have hf_eq : (fun z : ℝ ↦
      ‖gradient (fun w : ℝ ↦ Real.log ((fun _ : ℝ ↦ (1 : ℝ)) w / Real.exp w)) z‖ ^ 2 *
        (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext z
    simp only [hgrad z, norm_neg, norm_one, one_pow, mul_one]
  refine relativeFisherInfo_eq_top_of_not_integrable _ (fun _ ↦ zero_le_one) ?_ ?_
  · rw [hf_eq]
    exact aestronglyMeasurable_const
  · rw [hf_eq, integrable_const_iff]
    rintro (h0 | hfin)
    · exact one_ne_zero h0
    · exact hfin.measure_univ_lt_top.ne Real.volume_univ

-- Non-Dirac `DensitySatisfiesLSI` counterexample on a symmetric two-point measure.
example (ρ : ℝ) :
    ¬ DensitySatisfiesLSI
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      (fun _ ↦ 1) ρ := by
  let μ₂ : Measure ℝ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  intro h
  let p : ℝ → ℝ := fun x ↦ 1 + (1 / 2 : ℝ) * Real.cos (Real.pi * x)
  have hp_cd : ContDiff ℝ 2 p :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hp_pos : ∀ z : ℝ, 0 < p z := fun z ↦ by
    have hc := Real.neg_one_le_cos (Real.pi * z)
    dsimp only [p]
    linarith
  have hp0 : p 0 = 3 / 2 := by
    simp only [p, mul_zero, Real.cos_zero]
    norm_num
  have hp1 : p 1 = 1 / 2 := by
    simp only [p, mul_one, Real.cos_pi]
    norm_num
  have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hp_univ : (μ₂.withDensity (fun z ↦ ENNReal.ofReal (p z))) univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      hp0, hp1, hhalf, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hp_prob : IsProbabilityMeasure (μ₂.withDensity (fun z ↦ ENNReal.ofReal (p z))) :=
    ⟨hp_univ⟩
  have hp_deriv (x : ℝ) :
      HasDerivAt p ((1 / 2 : ℝ) * (-Real.sin (Real.pi * x) * Real.pi)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul Real.pi
    exact (((Real.hasDerivAt_cos (Real.pi * x)).comp x hlin).const_mul (1 / 2 : ℝ)).const_add 1
  have hlog_deriv {z : ℝ} (hs : Real.sin (Real.pi * z) = 0) :
      gradient (fun w : ℝ ↦ Real.log (p w / (fun _ : ℝ ↦ (1 : ℝ)) w)) z = 0 := by
    have hpz : HasDerivAt p 0 z := by
      simpa only [hs, neg_zero, zero_mul, mul_zero] using hp_deriv z
    have hlog : HasDerivAt (fun w : ℝ ↦ Real.log (p w / (fun _ : ℝ ↦ (1 : ℝ)) w)) 0 z := by
      simpa only [div_one, zero_div] using hpz.log (hp_pos z).ne'
    rw [gradient_eq_deriv', hlog.deriv]
  have hfi : relativeFisherInfo μ₂ p (fun _ ↦ 1) = 0 := by
    rw [relativeFisherInfo_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      hlog_deriv (by simp only [mul_zero, Real.sin_zero]),
      hlog_deriv (by simp only [mul_one, Real.sin_pi])]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      ENNReal.ofReal_zero, smul_zero, add_zero]
  have hkl_le :
      klDiv (μ₂.withDensity (fun z ↦ ENNReal.ofReal (p z)))
        (μ₂.withDensity (fun z ↦ ENNReal.ofReal ((fun _ : ℝ ↦ (1 : ℝ)) z))) ≤ 0 := by
    have h1 := h.klDiv_le hp_cd hp_pos hp_prob
    rwa [hfi, mul_zero] at h1
  have hkl_eq :
      klDiv (μ₂.withDensity (fun z ↦ ENNReal.ofReal (p z)))
        (μ₂.withDensity (fun z ↦ ENNReal.ofReal ((fun _ : ℝ ↦ (1 : ℝ)) z))) = 0 :=
    le_zero_iff.mp hkl_le
  have _ :
      IsProbabilityMeasure (μ₂.withDensity (fun z ↦ ENNReal.ofReal ((fun _ : ℝ ↦ (1 : ℝ)) z))) :=
    h.isProbabilityMeasure
  have hmeas_eq :
      μ₂.withDensity (fun z ↦ ENNReal.ofReal (p z)) =
        μ₂.withDensity (fun z ↦ ENNReal.ofReal ((fun _ : ℝ ↦ (1 : ℝ)) z)) :=
    (klDiv_eq_zero_iff).mp hkl_eq
  have h0_eq := congr_arg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) hmeas_eq
  rw [withDensity_apply _ (MeasurableSet.singleton 0),
    withDensity_apply _ (MeasurableSet.singleton 0),
    ← lintegral_indicator (MeasurableSet.singleton 0),
    ← lintegral_indicator (MeasurableSet.singleton 0),
    lintegral_add_measure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, lintegral_dirac, lintegral_dirac] at h0_eq
  simp only [indicator_of_mem (mem_singleton (0 : ℝ)),
    indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ)),
    hp0, smul_zero, add_zero] at h0_eq
  rw [hhalf, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h0_eq
  norm_num at h0_eq

-- Negative witness for `AssumesGibbsLSI` on the inverted quadratic `x ↦ -x ^ 2`.
example : ¬ AssumesGibbsLSI (fun x : ℝ ↦ -x ^ 2) 1 (fun _ ↦ 1) := by
  intro h
  have hprob : IsProbabilityMeasure (MeasureTheory.gibbsMeasure volume 1 (fun x : ℝ ↦ -x ^ 2)) :=
    h.isProbabilityMeasure (le_refl 1)
  have hnot :
      ¬ Integrable (fun x : ℝ ↦ Real.exp (-((1 : ℝ) * -x ^ 2))) (volume : Measure ℝ) := by
    intro hint
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) := by
      refine hint.mono' aestronglyMeasurable_const (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_one]
      exact Real.one_le_exp (by nlinarith [sq_nonneg x])
    rw [integrable_const_iff] at h1
    rcases h1 with h0 | hfin
    · exact one_ne_zero h0
    · exact hfin.measure_univ_lt_top.ne Real.volume_univ
  have hzero : MeasureTheory.gibbsMeasure (volume : Measure ℝ) 1 (fun x : ℝ ↦ -x ^ 2) = 0 :=
    MeasureTheory.gibbsMeasure_of_not_integrable hnot
  have huniv :
      (MeasureTheory.gibbsMeasure (volume : Measure ℝ) 1 (fun x : ℝ ↦ -x ^ 2)) univ = 1 :=
    measure_univ
  rw [hzero, FunLike.coe_zero, Pi.zero_apply] at huniv
  exact zero_ne_one huniv

end PaperLib.InformationTheory
