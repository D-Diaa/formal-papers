module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.NumericalAnalysis.CircularConvolution
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Optimization.CrossEntropy.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth Activation Functions and Classification Losses

This module develops compatibility bridges, smooth scalar neural-network activations (`softsign`,
parametric `Swish`, `Mish`), closed-form error-function representations of the standard normal CDF
and `GELU`, and scalar classification losses (`scalarLogisticLoss`, `binaryCrossEntropy`), together
with regularity, derivative, Lipschitz, convexity, and non-vacuity theorems.

## Main declarations

- **ReLU and ELU bridges (`Real`)**: `Real.relu_eq_neuralNetwork_relu`,
  `Real.elu_one_eq_piecewise`.
- **Softsign (`Real`)**: `Real.softsign`, `Real.softsign_def`, `Real.softsign_zero`,
  `Real.softsign_neg`, `Real.abs_softsign_lt_one`, `Real.softsign_nonneg_iff`,
  `Real.continuous_softsign`, `Real.hasDerivAt_softsign`, `Real.deriv_softsign`,
  `Real.differentiable_softsign`, `Real.lipschitzWith_one_softsign`, `Real.softsign_one_eq_half`.
- **Parametric Swish (`Real`)**: `Real.parametricSwish`, `Real.parametricSwish_def`,
  `Real.parametricSwish_zero_right`, `Real.parametricSwish_zero_left`,
  `Real.parametricSwish_eq_mul_sigmoid`, `Real.parametricSwish_one_eq_swish`,
  `Real.abs_parametricSwish_le`, `Real.hasDerivAt_parametricSwish`,
  `Real.contDiff_parametricSwish`, `Real.parametricSwish_neg_one_lt_zero`.
- **Mish (`Real`)**: `Real.mish`, `Real.mish_def`, `Real.mish_zero`, `Real.abs_mish_le`,
  `Real.contDiff_softplus`, `Real.hasDerivAt_mish`, `Real.contDiff_mish`,
  `Real.mish_neg_one_lt_zero`.
- **Error-function bridges (`Real`)**: `Real.standardNormalCDF_eq_half_mul_one_add_erf`,
  `Real.gelu_eq_half_mul_one_add_erf`.
- **Classification losses (`Optimization`)**: `Optimization.scalarLogisticLoss`,
  `Optimization.scalarLogisticLoss_def`, `Optimization.scalarLogisticLoss_zero_right`,
  `Optimization.scalarLogisticLoss_zero_left`, `Optimization.scalarLogisticLoss_pos`,
  `Optimization.scalarLogisticLoss_nonneg`, `Optimization.hasDerivAt_scalarLogisticLoss_right`,
  `Optimization.convexOn_scalarLogisticLoss_right`, `Optimization.binaryCrossEntropy`,
  `Optimization.binaryCrossEntropy_def`, `Optimization.binaryCrossEntropy_eq_neg_add`,
  `Optimization.binaryCrossEntropy_zero_left`, `Optimization.binaryCrossEntropy_one_left`,
  `Optimization.binaryCrossEntropy_nonneg_of_mem`, `Optimization.binaryCrossEntropy_self_le`,
  `Optimization.binaryCrossEntropy_half_half`.
-/

public section

noncomputable section

open Filter

namespace Real

/-! ### ReLU and ELU Compatibility Bridges -/

/-- Compatibility bridge equating `Real.relu` and `NeuralNetwork.relu`. -/
theorem relu_eq_neuralNetwork_relu (t : ℝ) : Real.relu t = NeuralNetwork.relu t := by
  rw [Real.relu_def, NeuralNetwork.relu_def, max_comm]

/-- Closed-form piecewise representation of the unit-scale exponential linear unit `Real.elu 1`. -/
theorem elu_one_eq_piecewise (t : ℝ) :
    Real.elu 1 t = if t ≤ 0 then Real.exp t - 1 else t := by
  split_ifs with ht
  · rcases ht.eq_or_lt with rfl | hlt
    · simp
    · rw [Real.elu_of_neg hlt, one_mul]
  · rw [Real.elu_of_nonneg (not_le.mp ht).le]

/-! ### Softsign Activation -/

/-- The smooth bounded rational activation function `softsign t = t / (|t| + 1)`. -/
def softsign (t : ℝ) : ℝ := t / (|t| + 1)

/-- Definitional unfolding of `Real.softsign`. -/
theorem softsign_def (t : ℝ) : softsign t = t / (|t| + 1) := by rfl

/-- Evaluation of `Real.softsign` at zero. -/
@[simp, grind =]
theorem softsign_zero : softsign 0 = 0 := by
  simp [softsign_def]

/-- Odd symmetry of `Real.softsign`. -/
theorem softsign_neg (t : ℝ) : softsign (-t) = -softsign t := by
  simp [softsign_def, abs_neg, neg_div]

/-- Strict unit bound `|softsign t| < 1` for all `t : ℝ`. -/
theorem abs_softsign_lt_one (t : ℝ) : |softsign t| < 1 := by
  rw [softsign_def, abs_div, abs_of_pos (by positivity : 0 < |t| + 1),
    div_lt_one (by positivity)]
  linarith

/-- Sign characterization for `Real.softsign`: `0 ≤ softsign t ↔ 0 ≤ t`. -/
theorem softsign_nonneg_iff {t : ℝ} : 0 ≤ softsign t ↔ 0 ≤ t := by
  rw [softsign_def, div_nonneg_iff]
  have hpos : 0 < |t| + 1 := by positivity
  constructor
  · rintro (⟨ht, _⟩ | ⟨ht, hle⟩)
    · exact ht
    · linarith
  · intro ht
    exact Or.inl ⟨ht, hpos.le⟩

/-- `Real.softsign` is continuous on `ℝ`. -/
theorem continuous_softsign : Continuous softsign := by
  rw [show softsign = fun t : ℝ ↦ t / (|t| + 1) from funext softsign_def]
  refine continuous_id.div (continuous_abs.add continuous_const) fun t ↦ ?_
  positivity

/-- Explicit derivative `HasDerivAt softsign (1 / (|t| + 1) ^ 2) t` for every `t : ℝ`. -/
theorem hasDerivAt_softsign (t : ℝ) : HasDerivAt softsign (1 / (|t| + 1) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : softsign =ᶠ[nhds t] fun x : ℝ ↦ x / (-x + 1) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      rw [softsign_def, abs_of_neg hx]
    have hPos : -t + 1 ≠ 0 := by linarith
    have hD : HasDerivAt (fun x : ℝ ↦ x / (-x + 1))
        ((1 * (-t + 1) - t * (-1)) / (-t + 1) ^ 2) t :=
      (hasDerivAt_id' t).div (((hasDerivAt_id' t).neg).add_const 1) hPos
    have hVal : (1 * (-t + 1) - t * (-1)) / (-t + 1) ^ 2 = 1 / (|t| + 1) ^ 2 := by
      rw [abs_of_neg ht]
      ring
    exact (hVal ▸ hD).congr_of_eventuallyEq hEq
  · rw [abs_zero, zero_add, one_pow, div_one, hasDerivAt_iff_tendsto_slope]
    have hSlope : slope softsign 0 =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ] fun x : ℝ ↦ 1 / (|x| + 1) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hne : x ≠ 0 := hx
      rw [slope_def_field, softsign_zero, sub_zero, sub_zero, softsign_def, div_div,
        mul_comm (|x| + 1) x, ← div_div, div_self hne]
    have hCont : Continuous (fun x : ℝ ↦ 1 / (|x| + 1)) :=
      continuous_const.div (continuous_abs.add continuous_const) fun x ↦ by positivity
    have hLim : Tendsto (fun x : ℝ ↦ 1 / (|x| + 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have hT : Tendsto (fun x : ℝ ↦ 1 / (|x| + 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhds (1 / (|(0 : ℝ)| + 1))) :=
        hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : (1 / (|(0 : ℝ)| + 1) : ℝ) = 1 := by simp
      rwa [h0] at hT
    exact hLim.congr' hSlope.symm
  · have hEq : softsign =ᶠ[nhds t] fun x : ℝ ↦ x / (x + 1) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      rw [softsign_def, abs_of_pos hx]
    have hPos : t + 1 ≠ 0 := by linarith
    have hD : HasDerivAt (fun x : ℝ ↦ x / (x + 1))
        ((1 * (t + 1) - t * 1) / (t + 1) ^ 2) t :=
      (hasDerivAt_id' t).div ((hasDerivAt_id' t).add_const 1) hPos
    have hVal : (1 * (t + 1) - t * 1) / (t + 1) ^ 2 = 1 / (|t| + 1) ^ 2 := by
      rw [abs_of_pos ht]
      ring
    exact (hVal ▸ hD).congr_of_eventuallyEq hEq

/-- Derivative formula `deriv softsign t = 1 / (|t| + 1) ^ 2`. -/
@[simp, grind =]
theorem deriv_softsign (t : ℝ) : deriv softsign t = 1 / (|t| + 1) ^ 2 :=
  (hasDerivAt_softsign t).deriv

/-- `Real.softsign` is differentiable everywhere on `ℝ`. -/
theorem differentiable_softsign : Differentiable ℝ softsign :=
  fun t ↦ (hasDerivAt_softsign t).differentiableAt

/-- `Real.softsign` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_softsign : LipschitzWith 1 softsign := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_softsign fun t ↦ ?_
  rw [deriv_softsign, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_of_nonneg
    (by positivity : 0 ≤ 1 / (|t| + 1) ^ 2)]
  refine div_le_one_of_le₀ ?_ (by positivity)
  nlinarith [abs_nonneg t]

/-! ### Parametric Swish Activation -/

/-- The parametric Swish / SiLU activation `parametricSwish β t = t / (1 + exp (-(β * t)))`. -/
def parametricSwish (β t : ℝ) : ℝ := t / (1 + Real.exp (-(β * t)))

/-- Definitional unfolding of `Real.parametricSwish`. -/
theorem parametricSwish_def (β t : ℝ) :
    parametricSwish β t = t / (1 + Real.exp (-(β * t))) := by rfl

/-- Evaluation of `Real.parametricSwish` at `t = 0`. -/
@[simp, grind =]
theorem parametricSwish_zero_right (β : ℝ) : parametricSwish β 0 = 0 := by
  simp [parametricSwish_def]

/-- Evaluation of `Real.parametricSwish` at parameter `β = 0`. -/
theorem parametricSwish_zero_left (t : ℝ) : parametricSwish 0 t = t / 2 := by
  simp [parametricSwish_def]
  norm_num

/-- Factorized expression `parametricSwish β t = t * Real.sigmoid (β * t)`. -/
theorem parametricSwish_eq_mul_sigmoid (β t : ℝ) :
    parametricSwish β t = t * Real.sigmoid (β * t) := by
  rw [parametricSwish_def, Real.sigmoid_def, div_eq_mul_inv]

/-- At `β = 1`, `Real.parametricSwish 1` agrees with `NeuralNetwork.swish`. -/
theorem parametricSwish_one_eq_swish (t : ℝ) :
    parametricSwish 1 t = NeuralNetwork.swish t := by
  rw [parametricSwish_eq_mul_sigmoid, one_mul, NeuralNetwork.swish_def]

/-- Magnitude bound `|parametricSwish β t| ≤ |t|` for all `β t : ℝ`. -/
theorem abs_parametricSwish_le (β t : ℝ) : |parametricSwish β t| ≤ |t| := by
  rw [parametricSwish_eq_mul_sigmoid, abs_mul, abs_of_nonneg (Real.sigmoid_nonneg (β * t))]
  exact mul_le_of_le_one_right (abs_nonneg t) (Real.sigmoid_le_one (β * t))

/-- Explicit derivative of `Real.parametricSwish β` at `t : ℝ`. -/
theorem hasDerivAt_parametricSwish (β t : ℝ) :
    HasDerivAt (parametricSwish β)
      (Real.sigmoid (β * t) + β * t * Real.sigmoid (β * t) * (1 - Real.sigmoid (β * t))) t := by
  have hFun : parametricSwish β = fun x : ℝ ↦ x * Real.sigmoid (β * x) :=
    funext (parametricSwish_eq_mul_sigmoid β)
  rw [hFun]
  have hMul : HasDerivAt (fun x : ℝ ↦ β * x) β t := by
    have h := (hasDerivAt_id' t).const_mul β
    rwa [mul_one] at h
  have hSig : HasDerivAt (fun x : ℝ ↦ Real.sigmoid (β * x))
      ((Real.sigmoid (β * t) * (1 - Real.sigmoid (β * t))) * β) t :=
    (Real.hasDerivAt_sigmoid (β * t)).comp t hMul
  have hProd := (hasDerivAt_id' t).mul hSig
  exact hProd.congr_deriv (by ring)

/-- `Real.parametricSwish β` is `C^k` smooth for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_parametricSwish {β : ℝ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (parametricSwish β) := by
  have hFun : parametricSwish β = fun x : ℝ ↦ x * Real.sigmoid (β * x) :=
    funext (parametricSwish_eq_mul_sigmoid β)
  rw [hFun]
  exact contDiff_id.mul
    ((ContDiff.of_le _root_.contDiff_sigmoid le_top).comp (contDiff_const.mul contDiff_id))

/-! ### Mish Activation -/

/-- The Mish scalar activation function `mish t = t * Real.tanh (Real.softplus t)`. -/
def mish (t : ℝ) : ℝ := t * Real.tanh (Real.softplus t)

/-- Definitional unfolding of `Real.mish`. -/
theorem mish_def (t : ℝ) : mish t = t * Real.tanh (Real.softplus t) := by rfl

/-- Evaluation of `Real.mish` at zero. -/
@[simp, grind =]
theorem mish_zero : mish 0 = 0 := by
  simp [mish_def]

/-- Magnitude bound `|mish t| ≤ |t|` for all `t : ℝ`. -/
theorem abs_mish_le (t : ℝ) : |mish t| ≤ |t| := by
  have hSq : Real.tanh (Real.softplus t) ^ 2 ≤ 1 := by
    have h := Real.one_sub_tanh_sq (Real.softplus t)
    have hPos : 0 ≤ 1 / Real.cosh (Real.softplus t) ^ 2 := by positivity
    linarith
  have hAbs : |Real.tanh (Real.softplus t)| ≤ 1 := by
    rw [← sq_abs] at hSq
    nlinarith [abs_nonneg (Real.tanh (Real.softplus t))]
  rw [mish_def, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg t) hAbs

/-- `Real.softplus` is `C^k` smooth for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_softplus {k : WithTop ℕ∞} : ContDiff ℝ k Real.softplus := by
  have hFun : Real.softplus = fun x : ℝ ↦ Real.log (1 + Real.exp x) :=
    funext Real.softplus_def
  rw [hFun]
  exact (contDiff_const.add contDiff_exp).log fun x ↦ by positivity

/-- Explicit derivative of `Real.mish` at `t : ℝ`. -/
theorem hasDerivAt_mish (t : ℝ) :
    HasDerivAt mish
      (Real.tanh (Real.softplus t) +
        t * (1 - Real.tanh (Real.softplus t) ^ 2) * (Real.exp t / (1 + Real.exp t))) t := by
  have hFun : mish = fun x : ℝ ↦ x * Real.tanh (Real.softplus x) := funext mish_def
  rw [hFun]
  have hTanh : HasDerivAt (fun x : ℝ ↦ Real.tanh (Real.softplus x))
      ((1 - Real.tanh (Real.softplus t) ^ 2) * (Real.exp t / (1 + Real.exp t))) t := by
    have hComp := (Real.hasDerivAt_tanh (Real.softplus t)).comp t (Real.hasDerivAt_softplus t)
    rwa [← Real.one_sub_tanh_sq (Real.softplus t)] at hComp
  have hProd := (hasDerivAt_id' t).mul hTanh
  exact hProd.congr_deriv (by ring)

/-- `Real.mish` is `C^k` smooth for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_mish {k : WithTop ℕ∞} : ContDiff ℝ k mish := by
  have hFun : mish = fun x : ℝ ↦ x * Real.tanh (Real.softplus x) := funext mish_def
  rw [hFun]
  exact contDiff_id.mul (Real.contDiff_tanh.comp contDiff_softplus)

/-! ### Error-Function Representations of Standard Normal CDF and GELU -/

/-- Closed-form identity expressing `Real.standardNormalCDF` via `TauCeti.Real.erf`. -/
theorem standardNormalCDF_eq_half_mul_one_add_erf (x : ℝ) :
    Real.standardNormalCDF x = (1 / 2 : ℝ) * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) := by
  let g : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (1 + TauCeti.Real.erf (y / Real.sqrt 2))
  have hDiffDeriv : ∀ y : ℝ,
      HasDerivAt (fun z ↦ Real.standardNormalCDF z - g z) 0 y := by
    intro y
    have h1 := Real.hasDerivAt_standardNormalCDF y
    have hDiv : HasDerivAt (fun z : ℝ ↦ z / Real.sqrt 2) (Real.sqrt 2)⁻¹ y := by
      have h := (hasDerivAt_id' y).div_const (Real.sqrt 2)
      rwa [one_div] at h
    have hErf : HasDerivAt (fun z ↦ TauCeti.Real.erf (z / Real.sqrt 2))
        ((2 / Real.sqrt Real.pi * Real.exp (-(y / Real.sqrt 2) ^ 2)) * (Real.sqrt 2)⁻¹) y :=
      (TauCeti.Real.hasDerivAt_erf (y / Real.sqrt 2)).comp y hDiv
    have h2 : HasDerivAt g
        ((1 / 2 : ℝ) *
          ((2 / Real.sqrt Real.pi * Real.exp (-(y / Real.sqrt 2) ^ 2)) * (Real.sqrt 2)⁻¹)) y :=
      (hErf.const_add 1).const_mul (1 / 2 : ℝ)
    have hVal : (1 / 2 : ℝ) *
          ((2 / Real.sqrt Real.pi * Real.exp (-(y / Real.sqrt 2) ^ 2)) * (Real.sqrt 2)⁻¹) =
        ProbabilityTheory.gaussianPDFReal 0 1 y := by
      simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have hSq : (y / Real.sqrt 2) ^ 2 = y ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [hSq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), mul_inv, mul_comm (Real.sqrt 2)⁻¹]
      ring_nf
    exact (h1.sub h2).congr_deriv (by rw [hVal, sub_self])
  have hConst := is_const_of_deriv_eq_zero
    (fun y ↦ (hDiffDeriv y).differentiableAt) (fun y ↦ (hDiffDeriv y).deriv) x 0
  have h0 : Real.standardNormalCDF 0 - g 0 = 0 := by
    simp [g, Real.standardNormalCDF_zero, TauCeti.Real.erf_zero]
  rw [h0] at hConst
  dsimp only [g] at hConst
  linarith

/-- Closed-form identity expressing `Real.gelu` via `TauCeti.Real.erf`. -/
theorem gelu_eq_half_mul_one_add_erf (x : ℝ) :
    Real.gelu x = (x / 2 : ℝ) * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) := by
  rw [Real.gelu_def, standardNormalCDF_eq_half_mul_one_add_erf]
  ring

end Real

namespace Optimization

/-! ### Scalar Logistic and Binary Cross-Entropy Losses -/

/-- Scalar logistic loss `softplus (-(y * z)) = log (1 + exp (-(y * z)))`. -/
def scalarLogisticLoss (y z : ℝ) : ℝ := Real.softplus (-(y * z))

/-- Definitional unfolding of `Optimization.scalarLogisticLoss`. -/
theorem scalarLogisticLoss_def (y z : ℝ) :
    scalarLogisticLoss y z = Real.softplus (-(y * z)) := by rfl

/-- Evaluation of `Optimization.scalarLogisticLoss` at logit `z = 0`. -/
@[simp, grind =]
theorem scalarLogisticLoss_zero_right (y : ℝ) : scalarLogisticLoss y 0 = Real.log 2 := by
  simp [scalarLogisticLoss_def]

/-- Evaluation of `Optimization.scalarLogisticLoss` at label `y = 0`. -/
@[simp, grind =]
theorem scalarLogisticLoss_zero_left (z : ℝ) : scalarLogisticLoss 0 z = Real.log 2 := by
  simp [scalarLogisticLoss_def]

/-- Strict positivity of `Optimization.scalarLogisticLoss`. -/
theorem scalarLogisticLoss_pos (y z : ℝ) : 0 < scalarLogisticLoss y z :=
  Real.softplus_pos (-(y * z))

/-- Nonnegativity of `Optimization.scalarLogisticLoss`. -/
theorem scalarLogisticLoss_nonneg (y z : ℝ) : 0 ≤ scalarLogisticLoss y z :=
  (scalarLogisticLoss_pos y z).le

/-- Explicit derivative of `Optimization.scalarLogisticLoss y` with respect to the logit `z`. -/
theorem hasDerivAt_scalarLogisticLoss_right (y z : ℝ) :
    HasDerivAt (scalarLogisticLoss y)
      (-y * Real.exp (-(y * z)) / (1 + Real.exp (-(y * z)))) z := by
  have hFun : scalarLogisticLoss y = fun w : ℝ ↦ Real.softplus (-(y * w)) :=
    funext (scalarLogisticLoss_def y)
  rw [hFun]
  have hMul : HasDerivAt (fun w : ℝ ↦ y * w) y z := by
    have h := (hasDerivAt_id' z).const_mul y
    rwa [mul_one] at h
  have hArg : HasDerivAt (fun w : ℝ ↦ -(y * w)) (-y) z := hMul.neg
  have hComp : HasDerivAt (fun w : ℝ ↦ Real.softplus (-(y * w)))
      ((Real.exp (-(y * z)) / (1 + Real.exp (-(y * z)))) * (-y)) z :=
    (Real.hasDerivAt_softplus (-(y * z))).comp z hArg
  exact hComp.congr_deriv (by ring)

/-- Convexity of `Optimization.scalarLogisticLoss y` in the logit variable `z`. -/
theorem convexOn_scalarLogisticLoss_right (y : ℝ) :
    ConvexOn ℝ Set.univ (scalarLogisticLoss y) := by
  refine ⟨convex_univ, fun a _ b _ t₁ t₂ ht₁ ht₂ hSum ↦ ?_⟩
  simp only [scalarLogisticLoss_def, smul_eq_mul]
  have hLin : -(y * (t₁ * a + t₂ * b)) = t₁ * (-(y * a)) + t₂ * (-(y * b)) := by ring
  rw [hLin]
  simpa [smul_eq_mul] using
    Real.convexOn_softplus.2 (Set.mem_univ (-(y * a))) (Set.mem_univ (-(y * b))) ht₁ ht₂ hSum

/-- Scalar binary cross-entropy loss `-(y * log z + (1 - y) * log (1 - z))`. -/
def binaryCrossEntropy (y z : ℝ) : ℝ :=
  -(Optimization.CrossEntropy.bernoulliCoordLogLik y z)

/-- Definitional unfolding of `Optimization.binaryCrossEntropy`. -/
theorem binaryCrossEntropy_def (y z : ℝ) :
    binaryCrossEntropy y z = -(Optimization.CrossEntropy.bernoulliCoordLogLik y z) := by rfl

/-- Explicit logarithmic expansion of `Optimization.binaryCrossEntropy`. -/
theorem binaryCrossEntropy_eq_neg_add (y z : ℝ) :
    binaryCrossEntropy y z = -(y * Real.log z + (1 - y) * Real.log (1 - z)) := by
  rw [binaryCrossEntropy_def, Optimization.CrossEntropy.bernoulliCoordLogLik_def]

/-- Evaluation of `Optimization.binaryCrossEntropy` at `y = 0`. -/
@[simp, grind =]
theorem binaryCrossEntropy_zero_left (z : ℝ) :
    binaryCrossEntropy 0 z = -Real.log (1 - z) := by
  simp [binaryCrossEntropy_def]

/-- Evaluation of `Optimization.binaryCrossEntropy` at `y = 1`. -/
@[simp, grind =]
theorem binaryCrossEntropy_one_left (z : ℝ) :
    binaryCrossEntropy 1 z = -Real.log z := by
  simp [binaryCrossEntropy_def]

/-- Nonnegativity of `Optimization.binaryCrossEntropy` for `y ∈ [0, 1]` and `z ∈ (0, 1)`. -/
theorem binaryCrossEntropy_nonneg_of_mem {y z : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ binaryCrossEntropy y z := by
  rw [binaryCrossEntropy_eq_neg_add, neg_nonneg]
  have hLogZ : Real.log z ≤ 0 := Real.log_nonpos hz.1.le hz.2.le
  have hLog1Z : Real.log (1 - z) ≤ 0 := Real.log_nonpos (by linarith [hz.2]) (by linarith [hz.1])
  have h1 : y * Real.log z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.1 hLogZ
  have h2 : (1 - y) * Real.log (1 - z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2) hLog1Z
  linarith

/-- Gibbs / information inequality for `Optimization.binaryCrossEntropy`: for `y ∈ [0, 1]` and
`z ∈ (0, 1)`, `binaryCrossEntropy y y ≤ binaryCrossEntropy y z`. -/
theorem binaryCrossEntropy_self_le {y z : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    binaryCrossEntropy y y ≤ binaryCrossEntropy y z := by
  rw [binaryCrossEntropy_def, binaryCrossEntropy_def]
  exact neg_le_neg (Optimization.CrossEntropy.bernoulliCoordLogLik_le_self hy
    (Set.Ioo_subset_Icc_self hz) (Optimization.CrossEntropy.isSupportedProb_of_mem_Ioo y hz))

end Optimization

/-! ### Non-Vacuity and Explicit Evaluation Witnesses -/

namespace Real

/-- Concrete evaluation witness for `Real.softsign` at `t = 1`. -/
theorem softsign_one_eq_half : softsign 1 = 1 / 2 := by
  rw [softsign_def]
  norm_num

/-- Non-monotonicity witness for parametric Swish: `parametricSwish 1 (-1) < 0`. -/
theorem parametricSwish_neg_one_lt_zero : parametricSwish 1 (-1) < 0 := by
  rw [parametricSwish_eq_mul_sigmoid, one_mul, neg_one_mul]
  exact neg_lt_zero.mpr (Real.sigmoid_pos (-1))

/-- Negative-lobe witness for Mish: `mish (-1) < 0`. -/
theorem mish_neg_one_lt_zero : mish (-1) < 0 := by
  rw [mish_def]
  have hPos : 0 < Real.tanh (Real.softplus (-1)) := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono (Real.softplus_pos (-1))
  nlinarith

end Real

namespace Optimization

/-- Concrete evaluation witness for `Optimization.binaryCrossEntropy` at `(1 / 2, 1 / 2)`. -/
theorem binaryCrossEntropy_half_half :
    binaryCrossEntropy (1 / 2 : ℝ) (1 / 2 : ℝ) = Real.log 2 := by
  rw [binaryCrossEntropy_eq_neg_add, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul, one_div, Real.log_inv, neg_neg]

end Optimization
