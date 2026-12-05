module

public import PaperLib.Analysis.Holder.Periodic
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.Holder.Normed

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.MetricSpace.Holder

/-!
# Circle Hölder Spaces and `C^{1+β}` Banach Spaces

Banach spaces of complex-valued `C^{0,β}` and `C^{1,β}` functions on `Circle`, contour line means,
circle Fourier coefficients, and continuous linear equivalences with `2π`-periodic Hölder spaces
`TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ`. All results use only standard Lean axioms.

## Main declarations

* `CircleAnalysis.CircleHolder`, `CircleAnalysis.circleLineMean`,
  `CircleAnalysis.circleFourierCoeff`, `CircleAnalysis.circleFourierCoeffCLM`: complex-valued
  `β`-Hölder functions on `Circle`, contour line means, and Fourier coefficients.
* `CircleAnalysis.toPeriodicHolderCLM`, `CircleAnalysis.fromPeriodicHolderCLM`,
  `CircleAnalysis.CircleHolder.equivPeriodicCLE`: topological isomorphism
  `CircleHolder β ≃L[ℝ] TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ`.
* `CircleAnalysis.CircleC1Holder`, `CircleAnalysis.CircleC1Holder.valueL`,
  `CircleAnalysis.CircleC1Holder.evalL`, `CircleAnalysis.CircleC1Holder.circleDerivL`,
  `CircleAnalysis.CircleC1Holder.evalCLM`, `CircleAnalysis.CircleC1Holder.const`,
  `CircleAnalysis.CircleC1Holder.fourierCoeff_circleDeriv`: `C^{1,β}(Circle, ℂ)` Banach space,
  angular derivative `circleDeriv`, evaluation/differentiation CLMs, and shift-by-one Fourier
  formula.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction ComplexConjugate

namespace CircleAnalysis

local instance instFactTwoPiPosCircleAnalysis : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private noncomputable abbrev halfPiNN : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩

private theorem coe_halfPiNN : (halfPiNN : ℝ) = Real.pi / 2 := rfl

/-! ### 1. Circle Hölder Space, Line Mean, and Circle Fourier Coefficients -/

/-- Complex-valued global `β`-Hölder space `C^{0,β}(𝕋, ℂ)` on `Circle`, equipped with the exact
supremum-plus-Hölder norm `‖f‖ = ‖f.toBoundedContinuousFunction‖ + nnHolderNorm β f`. -/
abbrev CircleHolder (β : ℝ≥0) : Type := TauCeti.HolderSpace β Circle ℂ

section ComplexCircleHolder
variable {β : ℝ≥0}

/-- Scoped complex scalar multiplication on `CircleHolder β`. -/
scoped instance instSMulComplexCircleHolder : SMul ℂ (CircleHolder β) where
  smul c f := TauCeti.HolderSpace.ofBoundedContinuousFunction
    (c • f.toBoundedContinuousFunction) (by simpa using f.memHolder.smul (c := c))

@[scoped simp]
theorem toBoundedContinuousFunction_smul_complex (c : ℂ) (f : CircleHolder β) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction :=
  TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _

@[scoped simp, grind =]
theorem smul_complex_apply (c : ℂ) (f : CircleHolder β) (w : Circle) : (c • f) w = c * f w := by
  rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
    toBoundedContinuousFunction_smul_complex]
  simp [smul_eq_mul]

/-- Scoped `ℂ`-module structure on `CircleHolder β`. -/
scoped instance instModuleComplexCircleHolder : Module ℂ (CircleHolder β) :=
  Function.Injective.module ℂ
    ({ toFun := TauCeti.HolderSpace.toBoundedContinuousFunction
       map_zero' := TauCeti.HolderSpace.toBoundedContinuousFunction_zero
       map_add' := TauCeti.HolderSpace.toBoundedContinuousFunction_add } :
      CircleHolder β →+ (Circle →ᵇ ℂ))
    TauCeti.HolderSpace.toBoundedContinuousFunction_injective
    toBoundedContinuousFunction_smul_complex

/-- Scoped complex normed-space structure on `CircleHolder β`. -/
scoped instance instNormedSpaceComplexCircleHolder : NormedSpace ℂ (CircleHolder β) where
  norm_smul_le c f := by
    rw [TauCeti.HolderSpace.norm_eq_holderNorm, TauCeti.HolderSpace.norm_eq_holderNorm,
      toBoundedContinuousFunction_smul_complex]
    exact (TauCeti.holderNorm_smul c f.toBoundedContinuousFunction).le

/-- Scoped `ℝ`-`ℂ` scalar tower on `CircleHolder β`. -/
scoped instance instIsScalarTowerComplexCircleHolder : IsScalarTower ℝ ℂ (CircleHolder β) where
  smul_assoc r c f := TauCeti.HolderSpace.ext fun w ↦ by
    simp only [smul_complex_apply, TauCeti.HolderSpace.smul_apply, Complex.real_smul, mul_assoc]

/-- Exact norm decomposition on `CircleHolder β`. -/
theorem CircleHolder.norm_def (f : CircleHolder β) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ +
      (nnHolderNorm β (f.toBoundedContinuousFunction : Circle → ℂ) : ℝ) :=
  TauCeti.HolderSpace.norm_def f

end ComplexCircleHolder

section LineMeanAndFourier

private theorem norm_cexp_mul_I (k : ℤ) (θ : ℝ) :
    ‖Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
  rw [show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private theorem norm_cexp_neg_mul_I (k : ℤ) (θ : ℝ) :
    ‖Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
  simpa only [Int.cast_neg, neg_mul] using norm_cexp_mul_I (-k) θ

private theorem periodic_cexp_mul (k : ℤ) :
    Function.Periodic (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
      (2 * Real.pi) := fun θ ↦ by
  dsimp only
  rw [show (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (θ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem hasDerivAt_cexp_int_mul (m : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I))
      ((m : ℂ) * Complex.I * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
  have h0 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * (t : ℂ) * Complex.I)
      ((m : ℂ) * Complex.I) θ := by
    simpa [mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m : ℂ)).mul_const Complex.I
  simpa [mul_comm] using h0.cexp

/-- Normalized contour line mean `(2π i)⁻¹ ∮ f(τ) dτ = (2π)⁻¹ ∫₀^{2π} f(e^{iθ}) e^{iθ} dθ`. -/
def circleLineMean (f : Circle → ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Circle.exp θ) * (Circle.exp θ : ℂ)

/-- Defining formula for `circleLineMean`. -/
theorem circleLineMean_def (f : Circle → ℂ) :
    circleLineMean f =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Circle.exp θ) * (Circle.exp θ : ℂ) := by
  rfl

/-- The `k`-th Fourier coefficient on the unit circle `Circle`:
`(2π)⁻¹ ∫₀^{2π} f(e^{iθ}) e^{-i k θ} dθ`. -/
def circleFourierCoeff (f : Circle → ℂ) (k : ℤ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
    f (Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))

/-- Defining formula for `circleFourierCoeff`. -/
theorem circleFourierCoeff_def (f : Circle → ℂ) (k : ℤ) :
    circleFourierCoeff f k =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) := by rfl

/-- The line mean equals the `(-1)`-st Fourier coefficient on `Circle`. -/
theorem circleLineMean_eq_circleFourierCoeff_neg_one (f : Circle → ℂ) :
    circleLineMean f = circleFourierCoeff f (-1) := by
  rw [circleLineMean_def, circleFourierCoeff_def]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by simp [Circle.coe_exp]

@[simp]
theorem circleFourierCoeff_zero (k : ℤ) : circleFourierCoeff (0 : Circle → ℂ) k = 0 := by
  simp [circleFourierCoeff_def]

/-- Additivity of `circleFourierCoeff` on continuous functions. -/
theorem circleFourierCoeff_add {f g : Circle → ℂ} (hf : Continuous f) (hg : Continuous g)
    (k : ℤ) : circleFourierCoeff (f + g) k = circleFourierCoeff f k + circleFourierCoeff g k := by
  have hce : Continuous (fun θ : ℝ ↦ Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))) :=
    Continuous.cexp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg
  have hint : ∀ h : Circle → ℂ, Continuous h →
      IntervalIntegrable
        (fun θ : ℝ ↦ h (Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)))
        volume 0 (2 * Real.pi) := fun h hh ↦
    ((hh.comp Circle.exp.continuous).mul hce).intervalIntegrable _ _
  simp only [circleFourierCoeff_def, Pi.add_apply, add_mul]
  rw [intervalIntegral.integral_add (hint f hf) (hint g hg), smul_add]

/-- Complex scalar homogeneity of `circleFourierCoeff`. -/
theorem circleFourierCoeff_smul (c : ℂ) (f : Circle → ℂ) (k : ℤ) :
    circleFourierCoeff (c • f) k = c * circleFourierCoeff f k := by
  simp only [circleFourierCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul, Complex.real_smul]
  ring

@[simp]
theorem circleFourierCoeff_neg_fun (f : Circle → ℂ) (k : ℤ) :
    circleFourierCoeff (-f) k = -circleFourierCoeff f k := by
  simpa [neg_one_smul] using circleFourierCoeff_smul (-1) f k

/-- Uniform bound on `‖circleFourierCoeff f k‖`. -/
theorem norm_circleFourierCoeff_le {f : Circle → ℂ} {C : ℝ}
    (hf : ∀ w, ‖f w‖ ≤ C) (k : ℤ) : ‖circleFourierCoeff f k‖ ≤ C := by
  rw [circleFourierCoeff_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun θ : ℝ ↦ f (Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)))
    (C := C) fun θ _ ↦ by
      rw [norm_mul, norm_cexp_neg_mul_I, mul_one]; exact hf (Circle.exp θ)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * (C * (2 * Real.pi)) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C := by field_simp [Real.two_pi_pos.ne']

private theorem fourier_two_pi_coe (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-- Bridge between `circleFourierCoeff` on `Circle` and Mathlib's `fourierCoeff` on
`AddCircle (2 * Real.pi)`. -/
theorem circleFourierCoeff_eq_fourierCoeff (f : Circle → ℂ) (k : ℤ) :
    circleFourierCoeff f k =
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ f (AddCircle.toCircle x)) k := by
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add, one_div, circleFourierCoeff_def]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [fourier_two_pi_coe, AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul, smul_eq_mul, mul_comm (f (Circle.exp θ))]
  congr 1; push_cast; ring_nf

@[simp]
theorem circleFourierCoeff_zpow (m k : ℤ) :
    circleFourierCoeff (fun w : Circle ↦ (w : ℂ) ^ m) k = if k = m then 1 else 0 := by
  rw [circleFourierCoeff_eq_fourierCoeff]
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle x : ℂ) ^ m) =
      fun x : AddCircle (2 * Real.pi) ↦ fourier m x := by
    funext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    have htc : AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) = Circle.exp θ := by
      rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
    change (AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) : ℂ) ^ m =
      fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi))
    rw [htc, fourier_two_pi_coe, Circle.coe_exp, ← Complex.exp_int_mul,
      show (m : ℂ) * ((θ : ℂ) * Complex.I) = (m : ℂ) * (θ : ℂ) * Complex.I by ring]
  rw [hfun, fourierCoeff_fourier]
  by_cases hkm : k = m <;> simp [hkm]

@[simp]
theorem circleFourierCoeff_const (c : ℂ) (k : ℤ) :
    circleFourierCoeff (fun _ : Circle ↦ c) k = if k = 0 then c else 0 := by
  rw [show (fun _ : Circle ↦ c) = c • (fun w : Circle ↦ (w : ℂ) ^ (0 : ℤ)) from by
    funext w; simp, circleFourierCoeff_smul, circleFourierCoeff_zpow]
  split_ifs <;> simp

@[simp]
theorem circleLineMean_zero : circleLineMean (0 : Circle → ℂ) = 0 := by
  rw [circleLineMean_eq_circleFourierCoeff_neg_one, circleFourierCoeff_zero]

/-- Additivity of `circleLineMean` on continuous functions. -/
theorem circleLineMean_add {f g : Circle → ℂ} (hf : Continuous f) (hg : Continuous g) :
    circleLineMean (f + g) = circleLineMean f + circleLineMean g := by
  simp only [circleLineMean_eq_circleFourierCoeff_neg_one]
  exact circleFourierCoeff_add hf hg (-1)

/-- Complex scalar homogeneity of `circleLineMean`. -/
theorem circleLineMean_smul (c : ℂ) (f : Circle → ℂ) :
    circleLineMean (c • f) = c * circleLineMean f := by
  simp only [circleLineMean_eq_circleFourierCoeff_neg_one]
  exact circleFourierCoeff_smul c f (-1)

@[simp]
theorem circleLineMean_const (c : ℂ) : circleLineMean (fun _ : Circle ↦ c) = 0 := by
  rw [circleLineMean_eq_circleFourierCoeff_neg_one, circleFourierCoeff_const]; simp

@[simp]
theorem circleLineMean_inv : circleLineMean (fun w : Circle ↦ (w : ℂ)⁻¹) = 1 := by
  rw [circleLineMean_eq_circleFourierCoeff_neg_one,
    show (fun w : Circle ↦ (w : ℂ)⁻¹) = (fun w : Circle ↦ (w : ℂ) ^ (-1 : ℤ)) from by
      funext w; simp,
    circleFourierCoeff_zpow]
  simp

/-- Pointwise bound on `‖circleLineMean f‖`. -/
theorem norm_circleLineMean_le {f : Circle → ℂ} {C : ℝ} (hf : ∀ w, ‖f w‖ ≤ C) :
    ‖circleLineMean f‖ ≤ C := by
  rw [circleLineMean_eq_circleFourierCoeff_neg_one]
  exact norm_circleFourierCoeff_le hf (-1)

/-- Supremum bound on `‖circleLineMean f‖` for continuous `f : Circle → ℂ`. -/
theorem norm_circleLineMean_le_iSup {f : Circle → ℂ} (hf : Continuous f) :
    ‖circleLineMean f‖ ≤ ⨆ w : Circle, ‖f w‖ :=
  norm_circleLineMean_le fun w ↦ le_ciSup (isCompact_range hf.norm).bddAbove w

/-- Norm bound `‖circleLineMean f‖ ≤ ‖f‖` for `f : CircleHolder β`. -/
theorem norm_circleLineMean_le_norm {β : ℝ≥0} (f : CircleHolder β) :
    ‖circleLineMean f‖ ≤ ‖f‖ :=
  norm_circleLineMean_le fun w ↦ f.norm_apply_le w

/-- **Fejér uniqueness on `Circle`**: a continuous function on `Circle` whose Fourier
coefficients all vanish is identically zero. -/
theorem eq_zero_of_forall_circleFourierCoeff_eq_zero {f : Circle → ℂ} (hf : Continuous f)
    (h : ∀ k : ℤ, circleFourierCoeff f k = 0) : f = 0 := by
  let g : C(AddCircle (2 * Real.pi), ℂ) := ⟨fun x ↦ f (AddCircle.toCircle x),
    hf.comp AddCircle.continuous_toCircle⟩
  have hces : ∀ (N : ℕ) (x : AddCircle (2 * Real.pi)),
      AddCircle.circleCesaroMean N (g : AddCircle (2 * Real.pi) → ℂ) x = 0 := fun N x ↦ by
    rw [AddCircle.circleCesaroMean_eq_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hk : fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) k = 0 := by
        simpa [g, circleFourierCoeff_eq_fourierCoeff] using h k
      rw [hk, smul_zero, smul_zero]
  have hlim := AddCircle.tendstoUniformly_circleCesaroMean g
  funext w; obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  have ht := hlim.tendsto_at (θ : AddCircle (2 * Real.pi))
  simp_rw [hces] at ht
  have hgθ : g (θ : AddCircle (2 * Real.pi)) = f (Circle.exp θ) := by
    change f (AddCircle.toCircle (θ : AddCircle (2 * Real.pi))) = f (Circle.exp θ)
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
  rw [hgθ] at ht
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm

/-- Rotational equivariance of `circleFourierCoeff`. -/
theorem circleFourierCoeff_rotate (f : Circle → ℂ) (α : ℝ) (k : ℤ) :
    circleFourierCoeff (fun w ↦ f (Circle.exp α * w)) k =
      Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I) * circleFourierCoeff f k := by
  let hfun : ℝ → ℂ := fun θ ↦
    f (Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))
  have hper : Function.Periodic hfun (2 * Real.pi) := fun θ ↦ by
    dsimp only [hfun]
    have hp := periodic_cexp_mul (-k) θ
    dsimp only at hp; simp only [Int.cast_neg, neg_mul] at hp
    rw [Circle.exp_add_two_pi, hp]
  rw [circleFourierCoeff_def, circleFourierCoeff_def]
  have hpt : ∀ θ : ℝ,
      f (Circle.exp α * Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) =
        Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I) * hfun (θ + α) := fun θ ↦ by
    dsimp only [hfun]; rw [← Circle.exp_add, add_comm α θ, mul_left_comm]
    congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), hfun (θ + α) =
      ∫ s in α..(α + 2 * Real.pi), hfun s by simp [zero_add, add_comm (2 * Real.pi) α],
    hper.intervalIntegral_add_eq α 0, zero_add, Complex.real_smul, Complex.real_smul,
    mul_left_comm]

/-- Reflection identity `circleFourierCoeff (fun w ↦ f w⁻¹) k = circleFourierCoeff f (-k)`. -/
theorem circleFourierCoeff_inv (f : Circle → ℂ) (k : ℤ) :
    circleFourierCoeff (fun w ↦ f w⁻¹) k = circleFourierCoeff f (-k) := by
  let hfun : ℝ → ℂ := fun θ ↦
    f (Circle.exp θ) * Complex.exp (-(((-k : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
  have hper : Function.Periodic hfun (2 * Real.pi) := fun θ ↦ by
    dsimp only [hfun]
    have hp := periodic_cexp_mul k θ
    dsimp only at hp; simp only [Int.cast_neg, neg_mul, neg_neg]
    rw [Circle.exp_add_two_pi, hp]
  rw [circleFourierCoeff_def, circleFourierCoeff_def]; congr 1
  simp_rw [show ∀ θ : ℝ, f (Circle.exp θ)⁻¹ * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) =
      hfun (-θ) from fun θ ↦ by dsimp only [hfun]; rw [← Circle.exp_neg]; congr 2; push_cast; ring]
  rw [intervalIntegral.integral_comp_neg hfun, neg_zero]
  have hp := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rwa [neg_add_cancel, zero_add] at hp

/-- Conjugation identity:
`circleFourierCoeff (fun w ↦ star (f w)) k = star (circleFourierCoeff f (-k))`. -/
theorem circleFourierCoeff_star (f : Circle → ℂ) (k : ℤ) :
    circleFourierCoeff (fun w ↦ star (f w)) k = star (circleFourierCoeff f (-k)) := by
  rw [circleFourierCoeff_def, circleFourierCoeff_def, Complex.real_smul, Complex.real_smul,
    star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm ((starRingEnd ℂ) _)]
  congr 1
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [← Complex.star_def, star_mul, mul_comm, Complex.star_def, ← Complex.exp_conj]
  congr 2
  rw [show -(((-k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The `k`-th circle Fourier coefficient as a continuous `ℂ`-linear functional on
`CircleHolder β`. -/
def circleFourierCoeffCLM {β : ℝ≥0} (k : ℤ) : CircleHolder β →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ circleFourierCoeff f k
      map_add' := fun f g ↦ by
        have hfun : (⇑(f + g : CircleHolder β) : Circle → ℂ) = (f : Circle → ℂ) + g :=
          funext fun w ↦ TauCeti.HolderSpace.add_apply f g w
        change circleFourierCoeff (f + g : CircleHolder β) k = _
        rw [hfun]; exact circleFourierCoeff_add f.continuous g.continuous k
      map_smul' := fun c f ↦ by
        have hfun : (⇑(c • f : CircleHolder β) : Circle → ℂ) = c • (f : Circle → ℂ) :=
          funext fun w ↦ smul_complex_apply c f w
        change circleFourierCoeff (c • f : CircleHolder β) k = c * circleFourierCoeff f k
        rw [hfun, circleFourierCoeff_smul] }
    1 fun f ↦ by rw [one_mul]; exact norm_circleFourierCoeff_le (fun w ↦ f.norm_apply_le w) k

@[simp, grind =]
theorem circleFourierCoeffCLM_apply {β : ℝ≥0} (k : ℤ) (f : CircleHolder β) :
    circleFourierCoeffCLM k f = circleFourierCoeff f k :=
  LinearMap.mkContinuous_apply _ 1 _ f

theorem norm_circleFourierCoeffCLM_le_one {β : ℝ≥0} (k : ℤ) :
    ‖circleFourierCoeffCLM (β := β) k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end LineMeanAndFourier

section PeriodicEquivalence

/-- `Circle.exp : ℝ → Circle` is `1`-Lipschitz. -/
theorem lipschitzWith_circleExp : LipschitzWith 1 (Circle.exp : ℝ → Circle) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Circle.exp s : ℂ))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t ↦ by
    simpa [Circle.coe_exp, mul_comm] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have hC : LipschitzWith 1 (fun s : ℝ ↦ (Circle.exp s : ℂ)) :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
      rw [(hderiv t).deriv]; apply NNReal.coe_le_coe.mp; simp
  exact LipschitzWith.of_dist_le_mul fun t s ↦ by
    change dist (Circle.exp t : ℂ) (Circle.exp s : ℂ) ≤ (1 : ℝ≥0) * dist t s
    exact hC.dist_le_mul t s

/-- Jordan chord-to-arc inequality on `Circle`:
`|δ| ≤ (π / 2) * ‖exp (i δ) - 1‖` for `|δ| ≤ π`. -/
theorem abs_le_pi_div_two_norm_exp_sub_one {δ : ℝ} (hδ : |δ| ≤ Real.pi) :
    |δ| ≤ (Real.pi / 2) * ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ := by
  have hnorm : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (δ / 2)| := by
    have hsq : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (δ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (Complex.exp ((δ : ℂ) * Complex.I) - 1).re = Real.cos δ - 1 := by
        simp [Complex.exp_ofReal_mul_I_re]
      have him : (Complex.exp ((δ : ℂ) * Complex.I) - 1).im = Real.sin δ := by
        simp [Complex.exp_ofReal_mul_I_im]
      have hcos : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
        have h1 := Real.cos_two_mul' (δ / 2)
        have h2 := Real.sin_sq_add_cos_sq (δ / 2)
        rw [show 2 * (δ / 2) = δ by ring] at h1; linarith
      have hsin : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
        simpa [two_mul] using Real.sin_two_mul (δ / 2)
      rw [hre, him, mul_pow, sq_abs, hcos, hsin]
      linear_combination 4 * Real.sin (δ / 2) ^ 2 * Real.sin_sq_add_cos_sq (δ / 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hhalf : |δ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hδ (by positivity)
  have hjordan := Real.mul_abs_le_abs_sin hhalf
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hjordan
  rw [hnorm]
  calc |δ| = (Real.pi / 2) * (2 * (2 / Real.pi * (|δ| / 2))) := by field_simp [Real.pi_pos.ne']
    _ ≤ (Real.pi / 2) * (2 * |Real.sin (δ / 2)|) := by gcongr

private theorem circle_arg_chord_dist (z w : Circle) :
    ∃ s t : ℝ, Circle.exp s = w ∧ Circle.exp t = z ∧ dist t s ≤ (Real.pi / 2) * dist z w := by
  let δ : ℝ := Complex.arg ((z * w⁻¹ : Circle) : ℂ)
  let s : ℝ := Complex.arg (w : ℂ)
  let t : ℝ := s + δ
  have hδ_le : |δ| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hws : Circle.exp s = w := Circle.exp_arg w
  have hzt : Circle.exp t = z := by
    dsimp only [t, δ]
    rw [Circle.exp_add, hws, Circle.exp_arg, mul_comm w (z * w⁻¹), mul_assoc, inv_mul_cancel,
      mul_one]
  have hdist_zw : dist z w = ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ := by
    have hmul : (z : ℂ) - w = (w : ℂ) * (Complex.exp ((δ : ℂ) * Complex.I) - 1) := by
      have he : Complex.exp ((δ : ℂ) * Complex.I) = ((z * w⁻¹ : Circle) : ℂ) := by
        rw [← Circle.coe_exp]; exact congrArg Subtype.val (Circle.exp_arg (z * w⁻¹))
      rw [he, Circle.coe_mul, Circle.coe_inv]; field_simp [Circle.coe_ne_zero w]
    change dist (z : ℂ) (w : ℂ) = _
    rw [Complex.dist_eq, hmul, norm_mul, Circle.norm_coe, one_mul]
  refine ⟨s, t, hws, hzt, ?_⟩
  rw [Real.dist_eq, show t - s = δ by dsimp only [t]; ring, hdist_zw]
  exact abs_le_pi_div_two_norm_exp_sub_one hδ_le

private theorem periodic_compLipschitz_circleExp {β : ℝ≥0} (f : CircleHolder β) :
    Function.Periodic
      ((TauCeti.HolderSpace.compLipschitzL Circle.exp lipschitzWith_circleExp f :
        TauCeti.HolderSpace β ℝ ℂ) : ℝ → ℂ)
      (2 * Real.pi) := fun t ↦ by
  simp only [TauCeti.HolderSpace.compLipschitzL_apply, Circle.exp_add_two_pi]

private def toPeriodicHolderFun (β : ℝ≥0) (f : CircleHolder β) :
    TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ :=
  TauCeti.PeriodicHolderSpace.ofHolderSpace
    (TauCeti.HolderSpace.compLipschitzL Circle.exp lipschitzWith_circleExp f)
    (periodic_compLipschitz_circleExp f)

private theorem toPeriodicHolderFun_apply (β : ℝ≥0) (f : CircleHolder β) (θ : ℝ) :
    toPeriodicHolderFun β f θ = f (Circle.exp θ) := by
  change TauCeti.PeriodicHolderSpace.ofHolderSpace
      (TauCeti.HolderSpace.compLipschitzL Circle.exp lipschitzWith_circleExp f)
      (periodic_compLipschitz_circleExp f) θ = f (Circle.exp θ)
  rw [TauCeti.PeriodicHolderSpace.ofHolderSpace_apply, TauCeti.HolderSpace.compLipschitzL_apply]

/-- Continuous `ℝ`-linear pullback `CircleHolder β →L[ℝ] PeriodicHolderSpace (2π) β ℂ`
along `θ ↦ Circle.exp θ`. -/
def toPeriodicHolderCLM (β : ℝ≥0) :
    CircleHolder β →L[ℝ] TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ :=
  LinearMap.mkContinuous
    { toFun := toPeriodicHolderFun β
      map_add' := fun f g ↦ TauCeti.PeriodicHolderSpace.ext fun θ ↦ by
        simp [toPeriodicHolderFun_apply]
      map_smul' := fun r f ↦ TauCeti.PeriodicHolderSpace.ext fun θ ↦ by
        simp [toPeriodicHolderFun_apply] }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      change ‖(TauCeti.PeriodicHolderSpace.ofHolderSpace
        (TauCeti.HolderSpace.compLipschitzL Circle.exp lipschitzWith_circleExp f)
        (periodic_compLipschitz_circleExp f)).toHolderSpace‖ ≤ ‖f‖
      rw [TauCeti.PeriodicHolderSpace.toHolderSpace_ofHolderSpace]
      exact ((TauCeti.HolderSpace.compLipschitzL (α := β) (Y := ℂ) Circle.exp
        lipschitzWith_circleExp).le_opNorm f).trans
        (mul_le_of_le_one_left (norm_nonneg _)
          (TauCeti.HolderSpace.norm_compLipschitzL_le_one _))

@[simp, grind =]
theorem toPeriodicHolderCLM_apply (β : ℝ≥0) (f : CircleHolder β) (θ : ℝ) :
    toPeriodicHolderCLM β f θ = f (Circle.exp θ) :=
  toPeriodicHolderFun_apply β f θ

theorem norm_toPeriodicHolderCLM_le_one (β : ℝ≥0) : ‖toPeriodicHolderCLM β‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def fromPeriodicHolderBCF (β : ℝ≥0)
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ) : Circle →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    (u.toAddCircleContinuousMap.comp
      ((AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm :
        C(Circle, AddCircle (2 * Real.pi))))

private theorem fromPeriodicHolderBCF_exp (β : ℝ≥0)
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ) (θ : ℝ) :
    fromPeriodicHolderBCF β u (Circle.exp θ) = u θ := by
  have h : (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm (Circle.exp θ) =
      (θ : AddCircle (2 * Real.pi)) := by
    simpa [div_self Real.two_pi_pos.ne'] using
      AddCircle.homeomorphCircle_symm_exp Real.two_pi_pos.ne' θ
  change u.toAddCircleContinuousMap
    ((AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm (Circle.exp θ)) = u θ
  rw [h, TauCeti.PeriodicHolderSpace.toAddCircleContinuousMap_coe]

private theorem holderWith_fromPeriodicHolderBCF (β : ℝ≥0)
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ) :
    HolderWith (nnHolderNorm β (u : ℝ → ℂ) * halfPiNN ^ (β : ℝ))
      β (fromPeriodicHolderBCF β u : Circle → ℂ) := by
  refine (holderOnWith_univ (C := _) (r := β)
    (f := (fromPeriodicHolderBCF β u : Circle → ℂ))).mp
    (HolderOnWith.of_dist_le fun z _ w _ ↦ ?_)
  obtain ⟨s, t, rfl, rfl, hdist_ts⟩ := circle_arg_chord_dist z w
  rw [fromPeriodicHolderBCF_exp, fromPeriodicHolderBCF_exp]
  calc dist (u t) (u s) ≤ (nnHolderNorm β (u : ℝ → ℂ) : ℝ) * dist t s ^ (β : ℝ) :=
        u.holderWith.dist_le t s
    _ ≤ (nnHolderNorm β (u : ℝ → ℂ) : ℝ) * ((Real.pi / 2) * dist (Circle.exp t)
          (Circle.exp s)) ^ (β : ℝ) := by gcongr
    _ = ((nnHolderNorm β (u : ℝ → ℂ) * halfPiNN ^ (β : ℝ) : ℝ≥0) : ℝ) *
          dist (Circle.exp t) (Circle.exp s) ^ (β : ℝ) := by
        rw [Real.mul_rpow (by positivity) dist_nonneg, NNReal.coe_mul, NNReal.coe_rpow,
          coe_halfPiNN]
        ring

private def fromPeriodicHolderFun (β : ℝ≥0)
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ) : CircleHolder β :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction (fromPeriodicHolderBCF β u)
    (holderWith_fromPeriodicHolderBCF β u).memHolder

private theorem fromPeriodicHolderFun_exp (β : ℝ≥0)
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ) (θ : ℝ) :
    fromPeriodicHolderFun β u (Circle.exp θ) = u θ := by
  change TauCeti.HolderSpace.ofBoundedContinuousFunction (fromPeriodicHolderBCF β u) _
    (Circle.exp θ) = u θ
  rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]
  exact fromPeriodicHolderBCF_exp β u θ

/-- Continuous `ℝ`-linear pushforward `PeriodicHolderSpace (2π) β ℂ →L[ℝ] CircleHolder β`. -/
def fromPeriodicHolderCLM (β : ℝ≥0) :
    TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ →L[ℝ] CircleHolder β :=
  LinearMap.mkContinuous
    { toFun := fromPeriodicHolderFun β
      map_add' := fun u v ↦ TauCeti.HolderSpace.ext fun w ↦ by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective w; simp [fromPeriodicHolderFun_exp]
      map_smul' := fun r u ↦ TauCeti.HolderSpace.ext fun w ↦ by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective w; simp [fromPeriodicHolderFun_exp] }
    (max 1 ((Real.pi / 2) ^ (β : ℝ))) fun u ↦ by
      have hsup : ‖(fromPeriodicHolderFun β u).toBoundedContinuousFunction‖ ≤
          ‖u.toBoundedContinuousFunction‖ := by
        refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun w ↦ ?_
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
        rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, fromPeriodicHolderFun_exp,
          ← u.toBoundedContinuousFunction_apply]
        exact u.toBoundedContinuousFunction.norm_coe_le_norm θ
      have hsemi : (nnHolderNorm β
            ((fromPeriodicHolderFun β u).toBoundedContinuousFunction : Circle → ℂ) : ℝ) ≤
          (Real.pi / 2) ^ (β : ℝ) * (nnHolderNorm β (u : ℝ → ℂ) : ℝ) := by
        have htb : (fromPeriodicHolderFun β u).toBoundedContinuousFunction =
            fromPeriodicHolderBCF β u := by
          change (TauCeti.HolderSpace.ofBoundedContinuousFunction (fromPeriodicHolderBCF β u)
            _).toBoundedContinuousFunction = fromPeriodicHolderBCF β u
          exact TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _
        rw [htb]
        calc (nnHolderNorm β (fromPeriodicHolderBCF β u : Circle → ℂ) : ℝ)
            ≤ ((nnHolderNorm β (u : ℝ → ℂ) * halfPiNN ^ (β : ℝ) : ℝ≥0) : ℝ) :=
              NNReal.coe_le_coe.mpr (holderWith_fromPeriodicHolderBCF β u).nnholderNorm_le
          _ = (Real.pi / 2) ^ (β : ℝ) * (nnHolderNorm β (u : ℝ → ℂ) : ℝ) := by
              rw [NNReal.coe_mul, NNReal.coe_rpow, coe_halfPiNN]; ring
      rw [LinearMap.coe_mk, AddHom.coe_mk, TauCeti.HolderSpace.norm_def]
      calc ‖(fromPeriodicHolderFun β u).toBoundedContinuousFunction‖ +
            (nnHolderNorm β ((fromPeriodicHolderFun β u).toBoundedContinuousFunction :
              Circle → ℂ) : ℝ)
          ≤ max 1 ((Real.pi / 2) ^ (β : ℝ)) * ‖u.toBoundedContinuousFunction‖ +
              max 1 ((Real.pi / 2) ^ (β : ℝ)) * (nnHolderNorm β (u : ℝ → ℂ) : ℝ) :=
            add_le_add (hsup.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
              (hsemi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (NNReal.coe_nonneg _)))
        _ = max 1 ((Real.pi / 2) ^ (β : ℝ)) * ‖u‖ := by rw [← mul_add, ← u.norm_def]

@[simp, grind =]
theorem fromPeriodicHolderCLM_apply (β : ℝ≥0)
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ) (θ : ℝ) :
    fromPeriodicHolderCLM β u (Circle.exp θ) = u θ :=
  fromPeriodicHolderFun_exp β u θ

theorem norm_fromPeriodicHolderCLM_le (β : ℝ≥0) :
    ‖fromPeriodicHolderCLM β‖ ≤ max 1 ((Real.pi / 2) ^ (β : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left zero_le_one) _

/-- Continuous `ℝ`-linear equivalence `CircleHolder β ≃L[ℝ] PeriodicHolderSpace (2π) β ℂ`. -/
def CircleHolder.equivPeriodicCLE (β : ℝ≥0) :
    CircleHolder β ≃L[ℝ] TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := toPeriodicHolderCLM β
      invFun := fromPeriodicHolderCLM β
      map_add' := (toPeriodicHolderCLM β).map_add
      map_smul' := (toPeriodicHolderCLM β).map_smul
      left_inv := fun f ↦ TauCeti.HolderSpace.ext fun w ↦ by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective w; simp
      right_inv := fun u ↦ TauCeti.PeriodicHolderSpace.ext fun θ ↦ by simp }
    1 (max 1 ((Real.pi / 2) ^ (β : ℝ)))
    (fun f ↦ by
      rw [one_mul]; exact ((toPeriodicHolderCLM β).le_opNorm f).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_toPeriodicHolderCLM_le_one β)))
    (fun u ↦ ((fromPeriodicHolderCLM β).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_fromPeriodicHolderCLM_le β) (norm_nonneg _)))

@[simp]
theorem CircleHolder.equivPeriodicCLE_apply (β : ℝ≥0) (f : CircleHolder β) (θ : ℝ) :
    CircleHolder.equivPeriodicCLE β f θ = f (Circle.exp θ) :=
  toPeriodicHolderCLM_apply β f θ

@[simp]
theorem CircleHolder.equivPeriodicCLE_symm_apply (β : ℝ≥0)
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℂ) (θ : ℝ) :
    (CircleHolder.equivPeriodicCLE β).symm u (Circle.exp θ) = u θ :=
  fromPeriodicHolderCLM_apply β u θ

/-- `circleFourierCoeff` agrees with `PeriodicHolderSpace.fourierCoeffL` under pullback. -/
theorem circleFourierCoeff_eq_periodicFourierCoeffL (β : ℝ≥0) (f : CircleHolder β) (k : ℤ) :
    circleFourierCoeff f k =
      TauCeti.PeriodicHolderSpace.fourierCoeffL k (toPeriodicHolderCLM β f) := by
  rw [circleFourierCoeff_def, TauCeti.PeriodicHolderSpace.fourierCoeffL_def]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [toPeriodicHolderCLM_apply, smul_eq_mul, mul_comm (f (Circle.exp θ))]

end PeriodicEquivalence

/-! ### 2. The `C^{1+β}(𝕋)` Banach Space `CircleC1Holder` -/

/-- The Banach space `C^{1+β}(Circle, ℂ)` of continuously differentiable functions on `Circle`
whose angular lift `t ↦ f (Circle.exp t)` has derivative `I * exp (i t) * circleDeriv (exp (i t))`,
equipped with the norm `‖f‖ = ‖f.toHolder.toBoundedContinuousFunction‖ + ‖f.circleDeriv‖`. -/
structure CircleC1Holder (β : ℝ≥0) where
  /-- The underlying `β`-Hölder function on `Circle`. -/
  toHolder : CircleHolder β
  /-- Circle derivative `w ↦ circleDeriv w`, `(f ∘ exp)' = I * exp * (circleDeriv ∘ exp)`. -/
  circleDeriv : CircleHolder β
  /-- Pointwise differentiability of the lift along `Circle.exp`. -/
  hasDerivAt_lift : ∀ θ : ℝ,
    HasDerivAt (fun t : ℝ ↦ toHolder (Circle.exp t))
      (Complex.I * (Circle.exp θ : ℂ) * circleDeriv (Circle.exp θ)) θ

namespace CircleC1Holder

section Basic

variable {β : ℝ≥0}

instance instFunLike : FunLike (CircleC1Holder β) Circle ℂ where
  coe f := f.toHolder
  coe_injective f g h := by
    cases f with | mk f f' hf =>
    cases g with | mk g g' hg =>
    have hfg : f = g := TauCeti.HolderSpace.ext fun w ↦ congrFun h w
    subst hfg
    have hfg' : f' = g' := TauCeti.HolderSpace.ext fun w ↦ by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      exact mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _))
        ((hf θ).unique (hg θ))
    subst hfg'; rfl

/-- Extensionality by pointwise equality on `Circle`. -/
@[ext]
theorem ext {f g : CircleC1Holder β} (h : ∀ w : Circle, f w = g w) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem toHolder_apply (f : CircleC1Holder β) (w : Circle) : f.toHolder w = f w := by rfl

theorem toHolder_injective :
    Function.Injective (toHolder : CircleC1Holder β → CircleHolder β) :=
  fun _ _ h ↦ ext fun w ↦ by rw [← toHolder_apply, ← toHolder_apply, h]

/-- Differentiability of `t ↦ f (Circle.exp t)` with derivative
`I * exp t * f.circleDeriv (exp t)`. -/
theorem hasDerivAt_circleExp (f : CircleC1Holder β) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (Circle.exp t))
      (Complex.I * (Circle.exp θ : ℂ) * f.circleDeriv (Circle.exp θ)) θ :=
  f.hasDerivAt_lift θ

theorem continuous (f : CircleC1Holder β) : Continuous (f : Circle → ℂ) := f.toHolder.continuous

theorem continuous_circleDeriv (f : CircleC1Holder β) :
    Continuous (f.circleDeriv : Circle → ℂ) := f.circleDeriv.continuous

private theorem holder_coe_nsmul (n : ℕ) (h : CircleHolder β) (w : Circle) :
    (n • h) w = (n : ℂ) * h w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, TauCeti.HolderSpace.add_apply, ih, Nat.cast_succ, add_mul, one_mul]

private theorem holder_coe_zsmul (n : ℤ) (h : CircleHolder β) (w : Circle) :
    (n • h) w = (n : ℂ) * h w := by
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, Int.cast_natCast]
    exact holder_coe_nsmul n h w
  | negSucc n =>
    rw [negSucc_zsmul, TauCeti.HolderSpace.neg_apply, holder_coe_nsmul, Int.cast_negSucc,
      Nat.cast_add, Nat.cast_one, neg_mul]

instance instZero : Zero (CircleC1Holder β) :=
  ⟨⟨0, 0, fun θ ↦ by
    have hz : (fun t : ℝ ↦ (0 : CircleHolder β) (Circle.exp t)) = fun _ ↦ (0 : ℂ) := by
      funext t; simp
    rw [hz, TauCeti.HolderSpace.zero_apply, mul_zero]; exact hasDerivAt_const θ (0 : ℂ)⟩⟩

instance instAdd : Add (CircleC1Holder β) :=
  ⟨fun f g ↦ ⟨f.toHolder + g.toHolder, f.circleDeriv + g.circleDeriv, fun θ ↦ by
    have hd := (f.hasDerivAt_lift θ).add (g.hasDerivAt_lift θ)
    rw [show (fun t : ℝ ↦ (f.toHolder + g.toHolder) (Circle.exp t)) =
        fun t ↦ f.toHolder (Circle.exp t) + g.toHolder (Circle.exp t) from
          funext fun t ↦ TauCeti.HolderSpace.add_apply _ _ _,
      TauCeti.HolderSpace.add_apply, mul_add]; exact hd⟩⟩

instance instNeg : Neg (CircleC1Holder β) :=
  ⟨fun f ↦ ⟨-f.toHolder, -f.circleDeriv, fun θ ↦ by
    have hd := (f.hasDerivAt_lift θ).neg
    rw [show (fun t : ℝ ↦ (-f.toHolder) (Circle.exp t)) =
        fun t ↦ -f.toHolder (Circle.exp t) from
          funext fun t ↦ TauCeti.HolderSpace.neg_apply _ _,
      TauCeti.HolderSpace.neg_apply, mul_neg]; exact hd⟩⟩

instance instSub : Sub (CircleC1Holder β) :=
  ⟨fun f g ↦ ⟨f.toHolder - g.toHolder, f.circleDeriv - g.circleDeriv, fun θ ↦ by
    have hd := (f.hasDerivAt_lift θ).sub (g.hasDerivAt_lift θ)
    rw [show (fun t : ℝ ↦ (f.toHolder - g.toHolder) (Circle.exp t)) =
        fun t ↦ f.toHolder (Circle.exp t) - g.toHolder (Circle.exp t) from
          funext fun t ↦ TauCeti.HolderSpace.sub_apply _ _ _,
      TauCeti.HolderSpace.sub_apply, mul_sub]; exact hd⟩⟩

instance instSMulReal : SMul ℝ (CircleC1Holder β) :=
  ⟨fun r f ↦ ⟨r • f.toHolder, r • f.circleDeriv, fun θ ↦ by
    have hd := (f.hasDerivAt_lift θ).const_smul r
    rw [show (fun t : ℝ ↦ (r • f.toHolder) (Circle.exp t)) =
        r • fun t ↦ f.toHolder (Circle.exp t) from
          funext fun t ↦ TauCeti.HolderSpace.smul_apply _ _ _,
      TauCeti.HolderSpace.smul_apply,
      show Complex.I * (Circle.exp θ : ℂ) * (r • f.circleDeriv (Circle.exp θ)) =
        r • (Complex.I * (Circle.exp θ : ℂ) * f.circleDeriv (Circle.exp θ)) by
          simp only [Complex.real_smul]; ring]
    exact hd⟩⟩

instance instSMulNat : SMul ℕ (CircleC1Holder β) :=
  ⟨fun n f ↦ ⟨n • f.toHolder, n • f.circleDeriv, fun θ ↦ by
    have hd := (f.hasDerivAt_lift θ).const_mul (n : ℂ)
    rw [show (fun t : ℝ ↦ (n • f.toHolder) (Circle.exp t)) =
        fun t ↦ (n : ℂ) * f.toHolder (Circle.exp t) from
          funext fun t ↦ holder_coe_nsmul n f.toHolder (Circle.exp t),
      holder_coe_nsmul, mul_left_comm]; exact hd⟩⟩

instance instSMulInt : SMul ℤ (CircleC1Holder β) :=
  ⟨fun n f ↦ ⟨n • f.toHolder, n • f.circleDeriv, fun θ ↦ by
    have hd := (f.hasDerivAt_lift θ).const_mul (n : ℂ)
    rw [show (fun t : ℝ ↦ (n • f.toHolder) (Circle.exp t)) =
        fun t ↦ (n : ℂ) * f.toHolder (Circle.exp t) from
          funext fun t ↦ holder_coe_zsmul n f.toHolder (Circle.exp t),
      holder_coe_zsmul, mul_left_comm]; exact hd⟩⟩

instance instSMulComplex : SMul ℂ (CircleC1Holder β) :=
  ⟨fun c f ↦ ⟨c • f.toHolder, c • f.circleDeriv, fun θ ↦ by
    have hd := (f.hasDerivAt_lift θ).const_mul c
    rw [show (fun t : ℝ ↦ (c • f.toHolder) (Circle.exp t)) =
        fun t ↦ c * f.toHolder (Circle.exp t) from
          funext fun t ↦ smul_complex_apply c f.toHolder (Circle.exp t),
      smul_complex_apply, mul_left_comm]; exact hd⟩⟩

section AlgSimp

variable (r : ℝ) (c : ℂ) (n : ℕ) (m : ℤ) (f g : CircleC1Holder β) (w : Circle)

@[simp] theorem toHolder_zero : (0 : CircleC1Holder β).toHolder = 0 := by rfl

@[simp] theorem toHolder_add : (f + g).toHolder = f.toHolder + g.toHolder := by rfl

@[simp] theorem toHolder_neg : (-f).toHolder = -f.toHolder := by rfl

@[simp] theorem toHolder_sub : (f - g).toHolder = f.toHolder - g.toHolder := by rfl

@[simp] theorem toHolder_smul : (r • f).toHolder = r • f.toHolder := by rfl

@[simp] theorem toHolder_nsmul : (n • f).toHolder = n • f.toHolder := by rfl

@[simp] theorem toHolder_zsmul : (m • f).toHolder = m • f.toHolder := by rfl

@[simp] theorem toHolder_smul_complex : (c • f).toHolder = c • f.toHolder := by rfl

@[simp] theorem circleDeriv_zero : (0 : CircleC1Holder β).circleDeriv = 0 := by rfl

@[simp] theorem circleDeriv_add : (f + g).circleDeriv = f.circleDeriv + g.circleDeriv := by rfl

@[simp] theorem circleDeriv_neg : (-f).circleDeriv = -f.circleDeriv := by rfl

@[simp] theorem circleDeriv_sub : (f - g).circleDeriv = f.circleDeriv - g.circleDeriv := by rfl

@[simp] theorem circleDeriv_smul : (r • f).circleDeriv = r • f.circleDeriv := by rfl

@[simp] theorem circleDeriv_nsmul : (n • f).circleDeriv = n • f.circleDeriv := by rfl

@[simp] theorem circleDeriv_zsmul : (m • f).circleDeriv = m • f.circleDeriv := by rfl

@[simp] theorem circleDeriv_smul_complex : (c • f).circleDeriv = c • f.circleDeriv := by rfl

@[simp, grind =] theorem zero_apply : (0 : CircleC1Holder β) w = 0 :=
  TauCeti.HolderSpace.zero_apply w

@[simp, grind =] theorem add_apply : (f + g) w = f w + g w := by rw [← toHolder_apply]; simp

@[simp, grind =] theorem neg_apply : (-f) w = -f w := TauCeti.HolderSpace.neg_apply f.toHolder w

@[simp, grind =] theorem sub_apply : (f - g) w = f w - g w := by rw [← toHolder_apply]; simp

@[simp, grind =] theorem smul_apply : (r • f) w = r • f w := by rw [← toHolder_apply]; simp

@[simp, grind =] theorem smul_complex_apply : (c • f) w = c * f w := by
  rw [← toHolder_apply, toHolder_smul_complex, CircleAnalysis.smul_complex_apply]; rfl

end AlgSimp

instance instAddCommGroup : AddCommGroup (CircleC1Holder β) :=
  Function.Injective.addCommGroup toHolder toHolder_injective toHolder_zero toHolder_add
    toHolder_neg toHolder_sub (fun f n ↦ toHolder_nsmul n f) (fun f m ↦ toHolder_zsmul m f)

instance instModuleReal : Module ℝ (CircleC1Holder β) :=
  Function.Injective.module ℝ
    ({ toFun := toHolder, map_zero' := toHolder_zero, map_add' := toHolder_add } :
      CircleC1Holder β →+ CircleHolder β)
    toHolder_injective toHolder_smul

instance instModuleComplex : Module ℂ (CircleC1Holder β) :=
  Function.Injective.module ℂ
    ({ toFun := toHolder, map_zero' := toHolder_zero, map_add' := toHolder_add } :
      CircleC1Holder β →+ CircleHolder β)
    toHolder_injective toHolder_smul_complex

instance instIsScalarTowerComplex : IsScalarTower ℝ ℂ (CircleC1Holder β) where
  smul_assoc r c f := ext fun w ↦ by
    simp only [smul_complex_apply, smul_apply, Complex.real_smul, mul_assoc]

/-- Exact `C^{1+β}` norm `‖f‖ = ‖f.toHolder.toBoundedContinuousFunction‖ + ‖f.circleDeriv‖`. -/
instance instNorm : Norm (CircleC1Holder β) :=
  ⟨fun f ↦ ‖f.toHolder.toBoundedContinuousFunction‖ + ‖f.circleDeriv‖⟩

/-- Exact norm decomposition on `CircleC1Holder β`. -/
theorem norm_def (f : CircleC1Holder β) :
    ‖f‖ = ‖f.toHolder.toBoundedContinuousFunction‖ + ‖f.circleDeriv‖ := by rfl

instance instNormedAddCommGroup : NormedAddCommGroup (CircleC1Holder β) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun f ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
      norm_smul := fun (r : ℝ) f ↦ by
        rw [norm_def, norm_def, toHolder_smul, circleDeriv_smul,
          TauCeti.HolderSpace.toBoundedContinuousFunction_smul, norm_smul, norm_smul, mul_add]
      norm_triangle := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, toHolder_add, circleDeriv_add,
          TauCeti.HolderSpace.toBoundedContinuousFunction_add]
        linarith [norm_add_le f.toHolder.toBoundedContinuousFunction
          g.toHolder.toBoundedContinuousFunction, norm_add_le f.circleDeriv g.circleDeriv]
      norm_eq_zero_iff := fun f ↦ by
        rw [norm_def]
        refine ⟨fun h ↦ ext fun w ↦ ?_, fun h ↦ by subst h; simp⟩
        have hbcf : ‖f.toHolder.toBoundedContinuousFunction‖ = 0 :=
          le_antisymm (by linarith [norm_nonneg f.circleDeriv]) (norm_nonneg _)
        rw [norm_eq_zero] at hbcf
        rw [← toHolder_apply, ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, hbcf]
        rfl }

instance instNormedSpaceReal : NormedSpace ℝ (CircleC1Holder β) where
  norm_smul_le r f := by
    rw [norm_def, toHolder_smul, circleDeriv_smul,
      TauCeti.HolderSpace.toBoundedContinuousFunction_smul, norm_smul, norm_smul,
      ← mul_add, norm_def]

instance instNormedSpaceComplex : NormedSpace ℂ (CircleC1Holder β) where
  norm_smul_le c f := by
    rw [norm_def, toHolder_smul_complex, circleDeriv_smul_complex,
      toBoundedContinuousFunction_smul_complex, norm_smul, norm_smul, ← mul_add, norm_def]

theorem norm_apply_le (f : CircleC1Holder β) (w : Circle) : ‖f w‖ ≤ ‖f‖ := by
  have h1 : ‖f w‖ ≤ ‖f.toHolder.toBoundedContinuousFunction‖ := by
    rw [← toHolder_apply, ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    exact f.toHolder.toBoundedContinuousFunction.norm_coe_le_norm w
  exact h1.trans (by rw [norm_def]; exact le_add_of_nonneg_right (norm_nonneg _))

private theorem is_const_of_holder_one_lt {β : ℝ≥0} (hβ : 1 < (β : ℝ)) (h : CircleHolder β) :
    ∀ w : Circle, h w = h 1 := by
  let u : ℝ → ℂ := fun t ↦ h (Circle.exp t)
  have huH : HolderWith (nnHolderNorm β (h : Circle → ℂ)) β u := by
    have hcomp := h.holderWith.comp (holderWith_one.mpr lipschitzWith_circleExp)
    simpa only [u, Function.comp_def, NNReal.one_rpow, mul_one] using hcomp
  have hderiv : ∀ t : ℝ, HasDerivAt u 0 t := fun t ↦ by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h0 : 0 < (β : ℝ) - 1 := sub_pos.mpr hβ
    have hlim : Tendsto (fun s : ℝ ↦ (nnHolderNorm β (h : Circle → ℂ) : ℝ) * |s| ^ ((β : ℝ) - 1))
        (𝓝[≠] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 ((β : ℝ) - 1) (Or.inr h0.le)).tendsto
      rw [Real.zero_rpow h0.ne'] at hc
      have habs : Tendsto (fun s : ℝ ↦ |s|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.mul (hc.comp habs)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    have hbd := huH.dist_le (t + s) t
    rw [Real.dist_eq, add_sub_cancel_left, dist_eq_norm] at hbd
    calc |s|⁻¹ * ‖u (t + s) - u t‖
        ≤ |s|⁻¹ * ((nnHolderNorm β (h : Circle → ℂ) : ℝ) * |s| ^ (β : ℝ)) := by gcongr
      _ = (nnHolderNorm β (h : Circle → ℂ) : ℝ) * |s| ^ ((β : ℝ) - 1) := by
          rw [Real.rpow_sub (abs_pos.mpr hs), Real.rpow_one, div_eq_mul_inv]; ring
  have hconst := fun t : ℝ ↦ is_const_of_deriv_eq_zero (fun x ↦ (hderiv x).differentiableAt)
    (fun x ↦ (hderiv x).deriv) t 0
  intro w; obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  simpa [u, Circle.exp_zero] using hconst t

private theorem lipschitzWith_of_circle_hasDerivAt {F : Circle → ℂ} {g : ℝ → ℂ} {B : ℝ≥0}
    (hB : ∀ θ : ℝ, ‖g θ‖ ≤ B)
    (hD : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ F (Circle.exp t))
      (Complex.I * (Circle.exp θ : ℂ) * g θ) θ) :
    LipschitzWith (halfPiNN * B) F := by
  have hLipR : LipschitzWith B (fun t : ℝ ↦ F (Circle.exp t)) :=
    lipschitzWith_of_nnNorm_deriv_le (fun θ ↦ (hD θ).differentiableAt) fun θ ↦ by
      rw [(hD θ).deriv]; apply NNReal.coe_le_coe.mp
      rw [coe_nnNorm, norm_mul, norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, one_mul]
      exact hB θ
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  obtain ⟨s, t, rfl, rfl, hdist_ts⟩ := circle_arg_chord_dist z w
  calc dist (F (Circle.exp t)) (F (Circle.exp s)) ≤ (B : ℝ) * dist t s := hLipR.dist_le_mul t s
    _ ≤ (B : ℝ) * ((Real.pi / 2) * dist (Circle.exp t) (Circle.exp s)) := by gcongr
    _ = ((halfPiNN * B : ℝ≥0) : ℝ) * dist (Circle.exp t) (Circle.exp s) := by
        rw [NNReal.coe_mul, coe_halfPiNN]; ring

private theorem rpow_interp_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {β : ℝ≥0} (hβ : β ≤ 1) :
    (2 * A) ^ (1 - (β : ℝ)) * ((Real.pi / 2) * B) ^ (β : ℝ) ≤ 2 * (A + B) := by
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  rcases eq_or_lt_of_le (NNReal.coe_nonneg β) with h0 | hpos
  · rw [← h0, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]; linarith
  · rcases eq_or_lt_of_le (NNReal.coe_le_one.mpr hβ) with h1 | hlt
    · rw [h1, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right hpi hB).trans (by linarith)
    · rcases eq_or_lt_of_le (add_nonneg hA hB) with hsum0 | hsum_pos
      · have hA0 : A = 0 := by linarith
        have hB0 : B = 0 := by linarith
        rw [hA0, hB0, mul_zero, mul_zero, add_zero, Real.zero_rpow (sub_pos.mpr hlt).ne', zero_mul]
        norm_num
      · have hA_le : 2 * A ≤ 2 * (A + B) := by linarith
        have hB_le : (Real.pi / 2) * B ≤ 2 * (A + B) :=
          (mul_le_mul_of_nonneg_right hpi hB).trans (by linarith)
        calc (2 * A) ^ (1 - (β : ℝ)) * ((Real.pi / 2) * B) ^ (β : ℝ)
            ≤ (2 * (A + B)) ^ (1 - (β : ℝ)) * (2 * (A + B)) ^ (β : ℝ) := by gcongr
          _ = 2 * (A + B) := by
              rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]

/-- In `CircleC1Holder β`, the underlying `CircleHolder β` norm is controlled by `3 * ‖f‖`. -/
theorem norm_toHolder_le (f : CircleC1Holder β) : ‖f.toHolder‖ ≤ 3 * ‖f‖ := by
  rw [TauCeti.HolderSpace.norm_def, norm_def]
  rcases le_or_gt (β : ℝ) 1 with hβ | hβ
  · have hβnn : β ≤ 1 := NNReal.coe_le_one.mp hβ
    have hA : ∀ w : Circle, ‖f.toHolder w‖ ≤ ‖f.toHolder.toBoundedContinuousFunction‖ := fun w ↦ by
      rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
      exact f.toHolder.toBoundedContinuousFunction.norm_coe_le_norm w
    have hB : ∀ θ : ℝ, ‖f.circleDeriv (Circle.exp θ)‖ ≤
        (‖f.circleDeriv.toBoundedContinuousFunction‖₊ : ℝ) := fun θ ↦ by
      rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
      exact f.circleDeriv.toBoundedContinuousFunction.norm_coe_le_norm (Circle.exp θ)
    have hH := TauCeti.nnHolderNorm_le_of_lipschitzWith hβnn (norm_nonneg _) hA
      (lipschitzWith_of_circle_hasDerivAt hB f.hasDerivAt_lift)
    have hBle : ‖f.circleDeriv.toBoundedContinuousFunction‖ ≤ ‖f.circleDeriv‖ :=
      f.circleDeriv.norm_toBoundedContinuousFunction_le
    have hsemi : (nnHolderNorm β (f.toHolder.toBoundedContinuousFunction : Circle → ℂ) : ℝ) ≤
        2 * (‖f.toHolder.toBoundedContinuousFunction‖ + ‖f.circleDeriv‖) := by
      rw [TauCeti.HolderSpace.coe_toBoundedContinuousFunction]
      refine hH.trans ?_
      rw [NNReal.coe_mul, coe_halfPiNN, coe_nnNorm]
      exact (rpow_interp_le (norm_nonneg _) (norm_nonneg _) hβnn).trans (by linarith)
    linarith [norm_nonneg f.circleDeriv]
  · have hconst := is_const_of_holder_one_lt hβ f.toHolder
    have hnn0 : nnHolderNorm β (f.toHolder.toBoundedContinuousFunction : Circle → ℂ) = 0 := by
      rw [show (f.toHolder.toBoundedContinuousFunction : Circle → ℂ) =
          Function.const Circle (f.toHolder 1) from funext fun w ↦ by
            rw [TauCeti.HolderSpace.coe_toBoundedContinuousFunction, hconst w]; rfl]
      exact nnHolderNorm_const Circle β (f.toHolder 1)
    rw [hnn0, NNReal.coe_zero, add_zero]
    linarith [norm_nonneg f.toHolder.toBoundedContinuousFunction, norm_nonneg f.circleDeriv]

/-- `CircleC1Holder β` is a Banach space for every `β : ℝ≥0`. -/
instance instCompleteSpace : CompleteSpace (CircleC1Holder β) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have hlip₀ : LipschitzWith 1
        (fun x : CircleC1Holder β ↦ x.toHolder.toBoundedContinuousFunction) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
          ← TauCeti.HolderSpace.toBoundedContinuousFunction_sub, ← toHolder_sub, norm_def]
        exact le_add_of_nonneg_right (norm_nonneg _)
    have hlip₁ : LipschitzWith 1 (fun x : CircleC1Holder β ↦ x.circleDeriv) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_def, circleDeriv_sub]
        exact le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete (hlip₀.uniformContinuous.comp_cauchySeq hf)
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (hlip₁.uniformContinuous.comp_cauchySeq hf)
    have hF_unif : TendstoUniformly (fun n t ↦ (f n) (Circle.exp t))
        (fun t ↦ F (Circle.exp t)) atTop := by
      have h0 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hF
      rw [Metric.tendstoUniformly_iff] at h0 ⊢
      intro ε hε; filter_upwards [h0 ε hε] with n hn t
      simpa only [Function.comp_apply, TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
        toHolder_apply] using hn (Circle.exp t)
    have hg_unif : TendstoUniformly
        (fun n t ↦ Complex.I * (Circle.exp t : ℂ) * (f n).circleDeriv (Circle.exp t))
        (fun t ↦ Complex.I * (Circle.exp t : ℂ) * g (Circle.exp t)) atTop := by
      have hg' : Tendsto (fun n ↦ (f n).circleDeriv.toBoundedContinuousFunction) atTop
          (𝓝 g.toBoundedContinuousFunction) := by
        simpa only [Function.comp_def, TauCeti.HolderSpace.toBoundedContinuousFunctionCLM_apply]
          using (TauCeti.HolderSpace.toBoundedContinuousFunctionCLM.continuous.tendsto g).comp hg
      have h0 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg'
      rw [Metric.tendstoUniformly_iff] at h0 ⊢
      intro ε hε; filter_upwards [h0 ε hε] with n hn t
      rw [dist_eq_norm, show Complex.I * (Circle.exp t : ℂ) * g (Circle.exp t) -
          Complex.I * (Circle.exp t : ℂ) * (f n).circleDeriv (Circle.exp t) =
          (Complex.I * (Circle.exp t : ℂ)) *
            (g (Circle.exp t) - (f n).circleDeriv (Circle.exp t)) by ring,
        norm_mul, norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, one_mul]
      simpa only [dist_eq_norm, TauCeti.HolderSpace.toBoundedContinuousFunction_apply] using
        hn (Circle.exp t)
    have hDeriv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ F (Circle.exp t))
        (Complex.I * (Circle.exp θ : ℂ) * g (Circle.exp θ)) θ := fun θ ↦
      hasDerivAt_of_tendstoUniformly hg_unif
        (Eventually.of_forall fun n t ↦ (f n).hasDerivAt_lift t)
        (fun t ↦ hF_unif.tendsto_at t) θ
    have hMemH : MemHolder β (F : Circle → ℂ) := by
      rcases le_or_gt (β : ℝ) 1 with hβ | hβ
      · have hB : ∀ θ : ℝ, ‖g (Circle.exp θ)‖ ≤ (‖g.toBoundedContinuousFunction‖₊ : ℝ) :=
          fun θ ↦ by
            rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
            exact g.toBoundedContinuousFunction.norm_coe_le_norm (Circle.exp θ)
        exact (TauCeti.holderWith_of_lipschitzWith (NNReal.coe_le_one.mp hβ) (norm_nonneg _)
          (fun w ↦ F.norm_coe_le_norm w) (lipschitzWith_of_circle_hasDerivAt hB hDeriv)).memHolder
      · have hconst : ∀ w : Circle, F w = F 1 := fun w ↦ by
          obtain ⟨t, rfl⟩ := Circle.exp_surjective w
          have hFw := hF_unif.tendsto_at t
          have hF1 : Tendsto (fun n ↦ (f n) 1) atTop (𝓝 (F 1)) := by
            simpa only [Circle.exp_zero] using hF_unif.tendsto_at 0
          rw [show (fun n ↦ (f n) (Circle.exp t)) = (fun n ↦ (f n) 1) from
            funext fun n ↦ is_const_of_holder_one_lt hβ (f n).toHolder (Circle.exp t)] at hFw
          exact tendsto_nhds_unique hFw hF1
        rw [show (F : Circle → ℂ) = Function.const Circle (F 1) from funext hconst]
        exact memHolder_const
    let Fh : CircleHolder β := TauCeti.HolderSpace.ofBoundedContinuousFunction F hMemH
    let lim : CircleC1Holder β := ⟨Fh, g, fun θ ↦ by
      simpa [Fh, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply] using hDeriv θ⟩
    refine ⟨lim, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have heq : (fun n ↦ ‖f n - lim‖) =
        (fun n ↦ ‖(f n).toHolder.toBoundedContinuousFunction - F‖ + ‖(f n).circleDeriv - g‖) :=
      funext fun n ↦ by
        rw [norm_def, toHolder_sub, circleDeriv_sub,
          TauCeti.HolderSpace.toBoundedContinuousFunction_sub]
        change ‖(f n).toHolder.toBoundedContinuousFunction - Fh.toBoundedContinuousFunction‖ +
          ‖(f n).circleDeriv - g‖ = _
        rw [TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    rw [heq]
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hF).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hg)

/-- Inclusion `CircleC1Holder β →L[ℂ] CircleHolder β`. -/
def valueL : CircleC1Holder β →L[ℂ] CircleHolder β :=
  LinearMap.mkContinuous
    { toFun := toHolder, map_add' := toHolder_add, map_smul' := toHolder_smul_complex }
    3 fun f ↦ norm_toHolder_le f

@[simp]
theorem valueL_apply (f : CircleC1Holder β) : valueL f = f.toHolder := by rfl

theorem norm_valueL_le : ‖valueL (β := β)‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Bounded-continuous inclusion `CircleC1Holder β →L[ℝ] (Circle →ᵇ ℂ)`. -/
def evalL : CircleC1Holder β →L[ℝ] (Circle →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.toHolder.toBoundedContinuousFunction
      map_add' := fun f g ↦ by simp
      map_smul' := fun r f ↦ by simp }
    1 fun f ↦ by rw [one_mul, norm_def]; exact le_add_of_nonneg_right (norm_nonneg _)

@[simp]
theorem evalL_apply (f : CircleC1Holder β) :
    evalL f = f.toHolder.toBoundedContinuousFunction := by rfl

theorem norm_evalL_le_one : ‖evalL (β := β)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Circle differentiation operator `CircleC1Holder β →L[ℂ] CircleHolder β`. -/
def circleDerivL : CircleC1Holder β →L[ℂ] CircleHolder β :=
  LinearMap.mkContinuous
    { toFun := circleDeriv, map_add' := circleDeriv_add,
      map_smul' := circleDeriv_smul_complex }
    1 fun f ↦ by rw [one_mul, norm_def]; exact le_add_of_nonneg_left (norm_nonneg _)

@[simp]
theorem circleDerivL_apply (f : CircleC1Holder β) : circleDerivL f = f.circleDeriv := by rfl

theorem norm_circleDerivL_le_one : ‖circleDerivL (β := β)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise evaluation `f ↦ f w` as a continuous `ℂ`-linear map `CircleC1Holder β →L[ℂ] ℂ`. -/
def evalCLM (w : Circle) : CircleC1Holder β →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f w, map_add' := fun f g ↦ add_apply f g w,
      map_smul' := fun c f ↦ smul_complex_apply c f w }
    1 fun f ↦ by rw [one_mul]; exact norm_apply_le f w

@[simp, grind =]
theorem evalCLM_apply (w : Circle) (f : CircleC1Holder β) : evalCLM w f = f w := by rfl

theorem norm_evalCLM_le_one (w : Circle) : ‖evalCLM (β := β) w‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Constant function in `CircleC1Holder β`. -/
def const (c : ℂ) : CircleC1Holder β :=
  ⟨TauCeti.HolderSpace.const c, 0, fun θ ↦ by
    have hc : (fun t : ℝ ↦ TauCeti.HolderSpace.const (α := β) c (Circle.exp t)) = fun _ ↦ c := by
      funext t; simp
    rw [hc, TauCeti.HolderSpace.zero_apply, mul_zero]; exact hasDerivAt_const θ c⟩

@[simp, grind =]
theorem const_apply (c : ℂ) (w : Circle) : const (β := β) c w = c :=
  TauCeti.HolderSpace.const_apply c w

@[simp]
theorem circleDeriv_const (c : ℂ) : (const (β := β) c).circleDeriv = 0 := by rfl

/-- Integration by parts for circle Fourier coefficients:
`circleFourierCoeff f.circleDeriv k = ((k + 1 : ℤ) : ℂ) * circleFourierCoeff f (k + 1)`. -/
theorem fourierCoeff_circleDeriv (f : CircleC1Holder β) (k : ℤ) :
    circleFourierCoeff f.circleDeriv k = ((k + 1 : ℤ) : ℂ) * circleFourierCoeff f (k + 1) := by
  let e : ℝ → ℂ := fun θ ↦ Complex.exp ((-(k + 1) : ℤ) * (θ : ℂ) * Complex.I)
  let e' : ℝ → ℂ := fun θ ↦ ((-(k + 1) : ℤ) : ℂ) * Complex.I * e θ
  have he : ∀ θ : ℝ, HasDerivAt e (e' θ) θ := fun θ ↦ hasDerivAt_cexp_int_mul (-(k + 1)) θ
  have he_eq : ∀ θ : ℝ, e θ = Complex.exp (-(((k + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) :=
    fun θ ↦ by dsimp only [e]; push_cast; ring_nf
  have hprod : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ f (Circle.exp t) * e t)
      (Complex.I * f.circleDeriv (Circle.exp θ) *
          Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) +
        f (Circle.exp θ) * e' θ) θ := fun θ ↦ by
    have hd := (f.hasDerivAt_lift θ).mul (he θ)
    have hterm : Complex.I * (Circle.exp θ : ℂ) * f.circleDeriv (Circle.exp θ) * e θ =
        Complex.I * f.circleDeriv (Circle.exp θ) *
          Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) := by
      calc Complex.I * (Circle.exp θ : ℂ) * f.circleDeriv (Circle.exp θ) * e θ
          = Complex.I * f.circleDeriv (Circle.exp θ) * ((Circle.exp θ : ℂ) * e θ) := by ring
        _ = Complex.I * f.circleDeriv (Circle.exp θ) *
              Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) := by
            congr 1; dsimp only [e]
            rw [Circle.coe_exp, ← Complex.exp_add]
            congr 1; push_cast; ring
    rwa [hterm] at hd
  have hce : Continuous (fun θ : ℝ ↦ Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))) :=
    Continuous.cexp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦
      Complex.I * f.circleDeriv (Circle.exp θ) *
        Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul (f.continuous_circleDeriv.comp Circle.exp.continuous)).mul
      hce).intervalIntegrable _ _
  have he'_cont : Continuous e' := continuous_const.mul
    (Continuous.cexp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ f (Circle.exp θ) * e' θ) volume 0 (2 * Real.pi) :=
    ((f.continuous.comp Circle.exp.continuous).mul he'_cont).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hprod θ) (hint1.add hint2)
  have he2pi : e (2 * Real.pi) = 1 := by
    dsimp only [e]
    rw [show ((-(k + 1) : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ((-(k + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [Circle.exp_two_pi, Circle.exp_zero, he2pi, show e 0 = 1 by simp [e], sub_self,
    intervalIntegral.integral_add hint1 hint2] at hftc
  have heq1 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.I * f.circleDeriv (Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f.circleDeriv (Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  have heq2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Circle.exp θ) * e' θ =
      (-(((k + 1 : ℤ) : ℂ) * Complex.I)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Circle.exp θ) * e θ := by
    simp_rw [show ∀ θ : ℝ, f (Circle.exp θ) * e' θ =
        (-(((k + 1 : ℤ) : ℂ) * Complex.I)) * (f (Circle.exp θ) * e θ) from fun θ ↦ by
          dsimp only [e']; push_cast; ring,
      intervalIntegral.integral_const_mul]
  rw [heq1, heq2] at hftc
  have hI := eq_neg_of_add_eq_zero_left hftc
  have hcancel : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f.circleDeriv (Circle.exp θ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) =
      ((k + 1 : ℤ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Circle.exp θ) * e θ :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hI)
  rw [circleFourierCoeff_def, circleFourierCoeff_def, hcancel]
  simp_rw [← he_eq, Complex.real_smul]; ring

end Basic

end CircleC1Holder

end CircleAnalysis
