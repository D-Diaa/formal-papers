module

public import PaperLib.InformationTheory.Renyi.MatrixEntropy
public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef

/-!
# Gaussian Kernel Positivity, Parzen Density Estimation, and Rényi Gradient Calculus

This module develops seminormed Gaussian kernel positivity, Parzen-window $L^2$ density
estimation on top of `PaperLib.ProbabilityTheory.squaredExpKernel` and
`ProbabilityTheory.parzenRosenblattKDE`, and $C^\infty$ Fréchet / Frobenius gradient calculus for
matrix-based Rényi entropy, Hadamard joint entropy, and mutual information, proved under standard
Lean axioms:

1. **Squared-exponential kernel & Parzen density $2$-entropy bridge**: positive semidefiniteness
   `PaperLib.ProbabilityTheory.posSemidef_squaredExpKernel_of_seminormed` on arbitrary real
   seminormed inner-product spaces and all bandwidths `σ : ℝ`, trace-normalized Gram PD and
   density-matrix preservation `PaperLib.ProbabilityTheory.posDef_traceNormalize_squaredExpGram`
   and `PaperLib.ProbabilityTheory.isDensityMatrix_traceNormalize_squaredExpGram`, standard-normal
   Parzen--Rosenblatt density kernel membership
   `PaperLib.ProbabilityTheory.isDensityKernel_gaussianPDFReal_std`, exact 1D Gaussian convolution
   `PaperLib.ProbabilityTheory.integral_squaredExpKernel_mul`, $L^2$ norm identity
   `PaperLib.ProbabilityTheory.integral_parzenKDE_gaussianPDFReal_sq_eq`, and the collision-entropy
   bridge `PaperLib.InformationTheory.neg_logb_integral_parzenKDE_sq_eq_renyiEntropy_two`.
2. **Gradient matrix operators and symmetry**: `PaperLib.Matrix.renyiEntropyGrad`,
   `PaperLib.Matrix.renyiJointEntropyGrad`, `PaperLib.Matrix.renyiMutualInfoGrad`, and
   `PaperLib.Matrix.renyiEntropyTraceNormGrad`, together with `selfAdjoint` symmetry closure.
3. **$C^\infty$ smoothness, Fréchet derivatives, and Frobenius gradients**: smoothness
   (`ContDiffOn`), Fréchet derivatives (`HasFDerivAt`), and Frobenius gradients
   (`HasGradientAt`, `gradient`) on the open positive definite symmetric cone for matrix Rényi
   entropy, trace-normalized Gram Rényi entropy, Hadamard joint entropy, and matrix mutual
   information.

## Main declarations

- **Squared-exponential kernel & Parzen $L^2$ bridge**:
  `PaperLib.ProbabilityTheory.posSemidef_squaredExpKernel_of_seminormed`,
  `PaperLib.ProbabilityTheory.posDef_traceNormalize_squaredExpGram`,
  `PaperLib.ProbabilityTheory.isDensityMatrix_traceNormalize_squaredExpGram`,
  `PaperLib.ProbabilityTheory.isDensityKernel_gaussianPDFReal_std`,
  `PaperLib.ProbabilityTheory.parzenRosenblattKDE_gaussianPDFReal_apply`,
  `PaperLib.ProbabilityTheory.integral_squaredExpKernel_mul`,
  `PaperLib.ProbabilityTheory.integral_parzenKDE_gaussianPDFReal_sq_eq`,
  `PaperLib.InformationTheory.neg_logb_integral_parzenKDE_sq_eq_renyiEntropy_two`.
- **Gradient operators & symmetry**: `PaperLib.Matrix.renyiEntropyGrad`,
  `PaperLib.Matrix.renyiJointEntropyGrad`, `PaperLib.Matrix.renyiMutualInfoGrad`,
  `PaperLib.Matrix.renyiEntropyTraceNormGrad`, `PaperLib.Matrix.renyiEntropyGrad_mem_selfAdjoint`,
  `PaperLib.Matrix.renyiJointEntropyGrad_mem_selfAdjoint`,
  `PaperLib.Matrix.renyiMutualInfoGrad_mem_selfAdjoint`,
  `PaperLib.Matrix.renyiEntropyTraceNormGrad_mem_selfAdjoint`.
- **Smoothness, Fréchet derivatives & Frobenius gradients**:
  `PaperLib.Matrix.frobeniusSelfAdjointDualCLM`, `PaperLib.Matrix.contDiffOn_renyiEntropy`,
  `PaperLib.Matrix.hasFDerivAt_renyiEntropy`, `PaperLib.Matrix.hasGradientAt_renyiEntropy`,
  `PaperLib.Matrix.gradient_renyiEntropy`,
  `PaperLib.Matrix.frobenius_inner_renyiEntropyTraceNormGrad_self`,
  `PaperLib.Matrix.contDiffOn_renyiEntropy_traceNormalize`,
  `PaperLib.Matrix.hasFDerivAt_renyiEntropy_traceNormalize`,
  `PaperLib.Matrix.hasGradientAt_renyiEntropy_traceNormalize`,
  `PaperLib.Matrix.gradient_renyiEntropy_traceNormalize`,
  `PaperLib.Matrix.contDiffOn_renyiJointEntropy`, `PaperLib.Matrix.hasFDerivAt_renyiJointEntropy`,
  `PaperLib.Matrix.hasGradientAt_renyiJointEntropy`, `PaperLib.Matrix.gradient_renyiJointEntropy`,
  `PaperLib.Matrix.contDiffOn_renyiMutualInfo`, `PaperLib.Matrix.hasFDerivAt_renyiMutualInfo`,
  `PaperLib.Matrix.hasGradientAt_renyiMutualInfo`, `PaperLib.Matrix.gradient_renyiMutualInfo`.

## References

- E. Parzen, *On Estimation of a Probability Density Function and Mode*, Ann. Math. Statist.
  (1962), `doi:10.1214/aoms/1177704472`.
- S. Yu, L. G. Sanchez Giraldo, R. Jenssen, and J. C. Principe, *Multivariate Extension of
  Matrix-based Renyi's $\alpha$-order Entropy Functional*, IEEE Trans. Pattern Anal. Mach. Intell.
  (2020), `doi:10.1109/tpami.2019.2932976`.
- J. C. Principe, *Information Theoretic Learning: Renyi's Entropy and Kernel Perspectives*,
  Springer, New York, 2010, `doi:10.1007/978-1-4419-1570-2`, ISBN `978-1-4419-1570-2`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder Topology

/-! ### Section 1: Gaussian Kernel Positivity and Parzen Density $2$-Entropy Bridge -/

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section GaussianParzen

/-- For every nonnegative amplitude `lam ≥ 0` and every bandwidth `σ : ℝ` (including `σ = 0`),
the squared-exponential kernel `squaredExpKernel lam σ` is positive semidefinite on any real
seminormed inner-product space `E`. -/
theorem posSemidef_squaredExpKernel_of_seminormed {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam : ℝ} (hlam : 0 ≤ lam) (σ : ℝ) :
    _root_.Matrix.PosSemidef (squaredExpKernel lam σ : E → E → ℝ) := by
  let c : ℝ := (2 * σ ^ 2)⁻¹
  have hc : 0 ≤ c := by positivity
  have hC : _root_.Matrix.PosSemidef
      (fun a b : SeparationQuotient E ↦ Complex.exp (-(c * ‖a - b‖ ^ 2 : ℝ))) :=
    TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := SeparationQuotient E) hc
  have hR : _root_.Matrix.PosSemidef
      (_root_.Matrix.of fun a b : SeparationQuotient E ↦ Real.exp (-(c * ‖a - b‖ ^ 2))) := by
    refine (_root_.Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)
      (M := _root_.Matrix.of fun a b : SeparationQuotient E ↦
        Real.exp (-(c * ‖a - b‖ ^ 2)))).mp ?_
    have heqC :
        (_root_.Matrix.of fun a b : SeparationQuotient E ↦ Real.exp (-(c * ‖a - b‖ ^ 2))).map
          Complex.ofReal =
        (fun a b : SeparationQuotient E ↦ Complex.exp (-(c * ‖a - b‖ ^ 2 : ℝ))) := by
      ext a b
      simp only [_root_.Matrix.map_apply, _root_.Matrix.of_apply, Complex.ofReal_exp,
        Complex.ofReal_neg]
    simpa [heqC] using hC
  have hsub : (_root_.Matrix.of fun a b : SeparationQuotient E ↦
      Real.exp (-(c * ‖a - b‖ ^ 2))).submatrix SeparationQuotient.mk SeparationQuotient.mk =
      fun x y : E ↦ Real.exp (-(‖x - y‖ ^ 2) / (2 * σ ^ 2)) := by
    ext x y
    rw [_root_.Matrix.submatrix_apply, _root_.Matrix.of_apply, ← SeparationQuotient.mk_sub,
      SeparationQuotient.norm_mk, neg_div, div_eq_inv_mul]
  have hscaled : (lam • fun x y : E ↦ Real.exp (-(‖x - y‖ ^ 2) / (2 * σ ^ 2))) =
      (squaredExpKernel lam σ : E → E → ℝ) := by
    ext x y
    simp only [Pi.smul_apply, smul_eq_mul, squaredExpKernel_apply, neg_div]
  rw [← hscaled, ← hsub]
  exact (hR.submatrix SeparationQuotient.mk).smul hlam

/-- For any nonempty finite injective family `xs : ι → E` (`0 < lam`, `beta ≠ 0`), the
trace-normalized squared-exponential Gram matrix is positive definite. -/
theorem posDef_traceNormalize_squaredExpGram {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {xs : ι → E}
    (hxs : Function.Injective xs) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : beta ≠ 0) :
    (PaperLib.Matrix.traceNormalize (squaredExpGramMatrix lam beta xs)).PosDef :=
  PaperLib.Matrix.PosDef.traceNormalize (posDef_squaredExpGramMatrix hxs hlam hbeta)

/-- For any nonempty finite family `xs : ι → E` on a seminormed real inner-product space
(`0 < lam`), the trace-normalized squared-exponential Gram matrix is a density matrix. -/
theorem isDensityMatrix_traceNormalize_squaredExpGram {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (xs : ι → E)
    {lam : ℝ} (hlam : 0 < lam) (beta : ℝ) :
    (PaperLib.Matrix.traceNormalize (squaredExpGramMatrix lam beta xs)).IsDensityMatrix := by
  have hG_psd : (squaredExpGramMatrix lam beta xs).PosSemidef := by
    have heq : squaredExpGramMatrix lam beta xs =
        (_root_.Matrix.of (squaredExpKernel lam beta : E → E → ℝ)).submatrix xs xs := by
      ext i j
      rfl
    rw [heq]
    exact (posSemidef_squaredExpKernel_of_seminormed hlam.le beta).submatrix xs
  have hG_tr : (squaredExpGramMatrix lam beta xs).trace ≠ 0 := by
    have htr : (squaredExpGramMatrix lam beta xs).trace = (Fintype.card ι : ℝ) * lam := by
      simp [_root_.Matrix.trace, squaredExpGramMatrix_apply, squaredExpKernel_self,
        Finset.sum_const, nsmul_eq_mul]
    rw [htr]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hlam.ne'
  exact PaperLib.Matrix.PosSemidef.isDensityMatrix_traceNormalize hG_psd hG_tr

/-- The standard normal probability density `gaussianPDFReal 0 1` is a
`ProbabilityTheory.IsDensityKernel`. -/
theorem isDensityKernel_gaussianPDFReal_std :
    IsDensityKernel (gaussianPDFReal 0 1) :=
  ⟨integrable_gaussianPDFReal 0 1, gaussianPDFReal_nonneg 0 1,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

/-- Explicit kernel sum expansion of the 1D Gaussian Parzen--Rosenblatt KDE
`parzenRosenblattKDE (gaussianPDFReal 0 1) |σ| x y` in terms of `squaredExpKernel 1 σ`. -/
theorem parzenRosenblattKDE_gaussianPDFReal_apply {κ : Type*} [Fintype κ] (σ : ℝ)
    (x : κ → ℝ) (y : ℝ) :
    parzenRosenblattKDE (gaussianPDFReal 0 1) |σ| x y =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ i : κ, (Real.sqrt (2 * Real.pi) * |σ|)⁻¹ * squaredExpKernel 1 σ y (x i) := by
  rw [parzenRosenblattKDE_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne σ 0 with rfl | _
  · simp [scaledKernel_apply]
  · simp only [scaledKernel_apply, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
      squaredExpKernel_apply, one_mul, Real.norm_eq_abs, sq_abs]
    have hdiv : -((y - x i) / |σ|) ^ 2 / 2 = -(y - x i) ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, sq_abs]
      ring
    rw [hdiv, mul_inv, mul_comm (Real.sqrt (2 * Real.pi))⁻¹ (|σ|)⁻¹, mul_assoc]

private lemma integrable_squaredExpKernel_left {σ : ℝ} (hσ : σ ≠ 0) (a : ℝ) :
    MeasureTheory.Integrable fun y : ℝ ↦ squaredExpKernel 1 σ y a := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  refine (integrable_exp_neg_mul_sq hb).comp_sub_right a |>.congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [squaredExpKernel_apply, div_eq_inv_mul]

/-- **Exact 1D Gaussian $L^2$ convolution identity**:
`∫ x : ℝ, squaredExpKernel 1 σ x a * squaredExpKernel 1 σ x b` equals
`Real.sqrt Real.pi * |σ| * squaredExpKernel 1 (Real.sqrt 2 * σ) a b`. -/
theorem integral_squaredExpKernel_mul (σ a b : ℝ) :
    ∫ x : ℝ, squaredExpKernel 1 σ x a * squaredExpKernel 1 σ x b =
      Real.sqrt Real.pi * |σ| * squaredExpKernel 1 (Real.sqrt 2 * σ) a b := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · have hnot : ¬MeasureTheory.Integrable (fun _ : ℝ ↦ (1 : ℝ)) := fun h ↦ by
      rw [MeasureTheory.integrable_const_iff, MeasureTheory.isFiniteMeasure_iff] at h
      simp at h
    simp [squaredExpKernel_apply, MeasureTheory.integral_undef hnot]
  · have hpow : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hexp : ∀ x : ℝ, squaredExpKernel 1 σ x a * squaredExpKernel 1 σ x b =
        Real.exp (-(σ ^ 2)⁻¹ * (x - (a + b) / 2) ^ 2) *
          squaredExpKernel 1 (Real.sqrt 2 * σ) a b := fun x ↦ by
      simp only [squaredExpKernel_apply, one_mul, Real.norm_eq_abs, sq_abs, hpow]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    simp_rw [hexp, MeasureTheory.integral_mul_const,
      MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(σ ^ 2)⁻¹ * u ^ 2))
        ((a + b) / 2),
      integral_gaussian ((σ ^ 2)⁻¹)]
    rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq_eq_abs]

/-- **Gaussian Parzen-window $L^2$ norm identity**: for any finite index type `κ`, bandwidth
`σ : ℝ`, and sample family `x : κ → ℝ`,
`∫ y : ℝ, (parzenRosenblattKDE (gaussianPDFReal 0 1) |σ| x y) ^ 2` equals
`((Fintype.card κ : ℝ) ^ 2 * 2 * Real.sqrt Real.pi * |σ|)⁻¹` multiplied by
`∑ i, ∑ j, squaredExpKernel 1 (Real.sqrt 2 * σ) (x i) (x j)`. -/
theorem integral_parzenKDE_gaussianPDFReal_sq_eq {κ : Type*} [Fintype κ] (σ : ℝ)
    (x : κ → ℝ) :
    ∫ y : ℝ, (parzenRosenblattKDE (gaussianPDFReal 0 1) |σ| x y) ^ 2 =
      ((Fintype.card κ : ℝ) ^ 2 * 2 * Real.sqrt Real.pi * |σ|)⁻¹ *
        ∑ i : κ, ∑ j : κ, squaredExpKernel 1 (Real.sqrt 2 * σ) (x i) (x j) := by
  rcases isEmpty_or_nonempty κ with hemp | hne
  · simp [parzenRosenblattKDE_apply]
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [parzenRosenblattKDE_apply]
  let c : ℝ := (Real.sqrt (2 * Real.pi) * |σ|)⁻¹
  have hsq : ∀ y : ℝ, (parzenRosenblattKDE (gaussianPDFReal 0 1) |σ| x y) ^ 2 =
      ((Fintype.card κ : ℝ) ^ 2)⁻¹ * c ^ 2 *
        ∑ i : κ, ∑ j : κ, squaredExpKernel 1 σ y (x i) * squaredExpKernel 1 σ y (x j) := by
    intro y
    rw [parzenRosenblattKDE_gaussianPDFReal_apply, mul_pow, inv_pow,
      sq (∑ i : κ, c * squaredExpKernel 1 σ y (x i)), Finset.sum_mul_sum, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint : ∀ i j : κ,
      MeasureTheory.Integrable fun y : ℝ ↦
        squaredExpKernel 1 σ y (x i) * squaredExpKernel 1 σ y (x j) :=
    fun i j ↦ (integrable_squaredExpKernel_left hσ (x i)).mul_bdd
      (by
        refine Continuous.aestronglyMeasurable ?_
        simp_rw [squaredExpKernel_apply]
        fun_prop)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (squaredExpKernel_pos one_pos σ y (x j)).le,
          squaredExpKernel_apply, one_mul]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  simp_rw [hsq, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  have hinner : ∀ i : κ,
      (∫ y : ℝ, ∑ j : κ, squaredExpKernel 1 σ y (x i) * squaredExpKernel 1 σ y (x j)) =
        ∑ j : κ, Real.sqrt Real.pi * |σ| *
          squaredExpKernel 1 (Real.sqrt 2 * σ) (x i) (x j) :=
    fun i ↦ (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint i j).trans
      (Finset.sum_congr rfl fun j _ ↦ integral_squaredExpKernel_mul σ (x i) (x j))
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have habs : |σ| ≠ 0 := abs_ne_zero.mpr hσ
  have h2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  dsimp only [c]
  rw [inv_pow, mul_pow, h2pi, show 2 * Real.pi = 2 * Real.sqrt Real.pi ^ 2 by rw [hpi_sq]]
  field_simp

end GaussianParzen

end PaperLib.ProbabilityTheory

namespace PaperLib.InformationTheory

/-- **Parzen-window $2$-entropy bridge**: for any nonempty finite index type `κ` and nonzero
bandwidth `σ ≠ 0`, letting
`A := PaperLib.Matrix.traceNormalize (PaperLib.ProbabilityTheory.squaredExpGramMatrix 1 (2 * σ) x)`,
`-Real.logb 2 (∫ y : ℝ, (parzenRosenblattKDE (gaussianPDFReal 0 1) |σ| x y) ^ 2)` equals
`PaperLib.Matrix.renyiEntropy 2 A + Real.logb 2 (2 * Real.sqrt Real.pi * |σ|)`. -/
theorem neg_logb_integral_parzenKDE_sq_eq_renyiEntropy_two
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {σ : ℝ} (hσ : σ ≠ 0) (x : κ → ℝ) :
    -Real.logb 2
        (∫ y : ℝ, (_root_.ProbabilityTheory.parzenRosenblattKDE
          (_root_.ProbabilityTheory.gaussianPDFReal 0 1) |σ| x y) ^ 2) =
      PaperLib.Matrix.renyiEntropy 2
          (PaperLib.Matrix.traceNormalize
            (PaperLib.ProbabilityTheory.squaredExpGramMatrix 1 (2 * σ) x)) +
        Real.logb 2 (2 * Real.sqrt Real.pi * |σ|) := by
  let G : _root_.Matrix κ κ ℝ := PaperLib.ProbabilityTheory.squaredExpGramMatrix 1 (2 * σ) x
  let A : _root_.Matrix κ κ ℝ := PaperLib.Matrix.traceNormalize G
  have hG_psd : G.PosSemidef := by
    have heq : G = (_root_.Matrix.of (PaperLib.ProbabilityTheory.squaredExpKernel 1 (2 * σ) :
        ℝ → ℝ → ℝ)).submatrix x x := by
      ext i j
      rfl
    rw [heq]
    exact (PaperLib.ProbabilityTheory.posSemidef_squaredExpKernel_of_seminormed zero_le_one
      (2 * σ)).submatrix x
  have hA_psd : A.PosSemidef := PaperLib.Matrix.PosSemidef.traceNormalize hG_psd
  have hG_tr : G.trace = (Fintype.card κ : ℝ) := by
    simp [G, _root_.Matrix.trace, PaperLib.ProbabilityTheory.squaredExpGramMatrix_apply,
      PaperLib.ProbabilityTheory.squaredExpKernel_self, Finset.sum_const, nsmul_eq_mul]
  have hker_eq : ∀ i j : κ,
      PaperLib.ProbabilityTheory.squaredExpKernel 1 (Real.sqrt 2 * σ) (x i) (x j) =
        G i j * G i j :=
    fun i j ↦ by
      simp only [G, PaperLib.ProbabilityTheory.squaredExpGramMatrix_apply,
        PaperLib.ProbabilityTheory.squaredExpKernel_apply, one_mul, Real.norm_eq_abs, sq_abs]
      rw [← Real.exp_add]
      congr 1
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp
      rw [h2]
      ring
  have htrA2 : (A ^ 2).trace =
      ((Fintype.card κ : ℝ) ^ 2)⁻¹ *
        ∑ i : κ, ∑ j : κ,
          PaperLib.ProbabilityTheory.squaredExpKernel 1 (Real.sqrt 2 * σ) (x i) (x j) := by
    dsimp only [A]
    rw [sq, PaperLib.Matrix.traceNormalize_def, hG_tr, smul_mul_smul_comm, ← sq, inv_pow,
      _root_.Matrix.trace_smul, smul_eq_mul]
    congr 1
    change ∑ i : κ, (G * G) i i = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show G j i = G i j from
      PaperLib.ProbabilityTheory.squaredExpKernel_comm 1 (2 * σ) (x j) (x i), hker_eq]
  have hint_eq :
      ∫ y : ℝ, (_root_.ProbabilityTheory.parzenRosenblattKDE
          (_root_.ProbabilityTheory.gaussianPDFReal 0 1) |σ| x y) ^ 2 =
        (2 * Real.sqrt Real.pi * |σ|)⁻¹ * (A ^ 2).trace := by
    rw [PaperLib.ProbabilityTheory.integral_parzenKDE_gaussianPDFReal_sq_eq, htrA2]
    ring
  have htrA2_pos : 0 < (A ^ 2).trace := by
    rw [htrA2]
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    have hsum_pos : 0 < ∑ i : κ, ∑ j : κ,
        PaperLib.ProbabilityTheory.squaredExpKernel 1 (Real.sqrt 2 * σ) (x i) (x j) :=
      Finset.sum_pos (fun i _ ↦ Finset.sum_pos
        (fun j _ ↦ PaperLib.ProbabilityTheory.squaredExpKernel_pos one_pos _ _ _)
        ⟨k₀, Finset.mem_univ _⟩) ⟨k₀, Finset.mem_univ _⟩
    positivity
  have hc_pos : 0 < (2 * Real.sqrt Real.pi * |σ|)⁻¹ := by positivity
  rw [hint_eq, Real.logb_mul hc_pos.ne' htrA2_pos.ne', Real.logb_inv,
    PaperLib.Matrix.PosSemidef.renyiEntropy_two_eq hA_psd]
  ring

end PaperLib.InformationTheory

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Section 2: Gradient Matrix Operators and Self-Adjoint Symmetry -/

section GradientDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Frobenius gradient operator for matrix Rényi $\alpha$-order entropy. -/
def renyiEntropyGrad (α : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (α / ((1 - α) * Real.log 2)) •
    ((posSemidefRpow α A).trace⁻¹ • posSemidefRpow (α - 1) A)

/-- Definitional unfolding of `PaperLib.Matrix.renyiEntropyGrad`. -/
theorem renyiEntropyGrad_def (α : ℝ) (A : Matrix ι ι ℝ) :
    renyiEntropyGrad α A =
      (α / ((1 - α) * Real.log 2)) •
        ((posSemidefRpow α A).trace⁻¹ • posSemidefRpow (α - 1) A) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.renyiEntropyGrad`. -/
@[grind =]
theorem renyiEntropyGrad_apply (α : ℝ) (A : Matrix ι ι ℝ) (i j : ι) :
    renyiEntropyGrad α A i j =
      (α / ((1 - α) * Real.log 2)) *
        ((posSemidefRpow α A).trace⁻¹ * posSemidefRpow (α - 1) A i j) := by rfl

/-- Frobenius gradient operator for Hadamard joint Rényi $\alpha$-order entropy with respect to
`A`. -/
def renyiJointEntropyGrad (α : ℝ) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (α / ((1 - α) * Real.log 2)) •
    ((posSemidefRpow α (A ⊙ B)).trace⁻¹ • (posSemidefRpow (α - 1) (A ⊙ B) ⊙ B) -
      (A ⊙ B).trace⁻¹ • ((1 : Matrix ι ι ℝ) ⊙ B))

/-- Definitional unfolding of `PaperLib.Matrix.renyiJointEntropyGrad`. -/
theorem renyiJointEntropyGrad_def (α : ℝ) (A B : Matrix ι ι ℝ) :
    renyiJointEntropyGrad α A B =
      (α / ((1 - α) * Real.log 2)) •
        ((posSemidefRpow α (A ⊙ B)).trace⁻¹ • (posSemidefRpow (α - 1) (A ⊙ B) ⊙ B) -
          (A ⊙ B).trace⁻¹ • ((1 : Matrix ι ι ℝ) ⊙ B)) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.renyiJointEntropyGrad`. -/
@[grind =]
theorem renyiJointEntropyGrad_apply (α : ℝ) (A B : Matrix ι ι ℝ) (i j : ι) :
    renyiJointEntropyGrad α A B i j =
      (α / ((1 - α) * Real.log 2)) *
        ((posSemidefRpow α (A ⊙ B)).trace⁻¹ * (posSemidefRpow (α - 1) (A ⊙ B) i j * B i j) -
          (A ⊙ B).trace⁻¹ * ((1 : Matrix ι ι ℝ) i j * B i j)) := by rfl

/-- Frobenius gradient operator for matrix Rényi $\alpha$-order mutual information with respect to
`A`: `renyiMutualInfoGrad α A B = renyiEntropyGrad α A - renyiJointEntropyGrad α A B`. -/
def renyiMutualInfoGrad (α : ℝ) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  renyiEntropyGrad α A - renyiJointEntropyGrad α A B

/-- Definitional unfolding of `PaperLib.Matrix.renyiMutualInfoGrad`. -/
theorem renyiMutualInfoGrad_def (α : ℝ) (A B : Matrix ι ι ℝ) :
    renyiMutualInfoGrad α A B = renyiEntropyGrad α A - renyiJointEntropyGrad α A B := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.renyiMutualInfoGrad`. -/
@[grind =]
theorem renyiMutualInfoGrad_apply (α : ℝ) (A B : Matrix ι ι ℝ) (i j : ι) :
    renyiMutualInfoGrad α A B i j =
      renyiEntropyGrad α A i j - renyiJointEntropyGrad α A B i j := by rfl

/-- Frobenius gradient operator for trace-normalized matrix Rényi $\alpha$-order entropy
`G ↦ renyiEntropy α (traceNormalize G)`. -/
def renyiEntropyTraceNormGrad (α : ℝ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (α / ((1 - α) * Real.log 2)) •
    ((posSemidefRpow α G).trace⁻¹ • posSemidefRpow (α - 1) G - G.trace⁻¹ • (1 : Matrix ι ι ℝ))

/-- Definitional unfolding of `PaperLib.Matrix.renyiEntropyTraceNormGrad`. -/
theorem renyiEntropyTraceNormGrad_def (α : ℝ) (G : Matrix ι ι ℝ) :
    renyiEntropyTraceNormGrad α G =
      (α / ((1 - α) * Real.log 2)) •
        ((posSemidefRpow α G).trace⁻¹ • posSemidefRpow (α - 1) G -
          G.trace⁻¹ • (1 : Matrix ι ι ℝ)) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.renyiEntropyTraceNormGrad`. -/
@[grind =]
theorem renyiEntropyTraceNormGrad_apply (α : ℝ) (G : Matrix ι ι ℝ) (i j : ι) :
    renyiEntropyTraceNormGrad α G i j =
      (α / ((1 - α) * Real.log 2)) *
        ((posSemidefRpow α G).trace⁻¹ * posSemidefRpow (α - 1) G i j -
          G.trace⁻¹ * (1 : Matrix ι ι ℝ) i j) := by rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma hadamard_mem_selfAdjoint {X Y : Matrix ι ι ℝ}
    (hX : X ∈ selfAdjoint (Matrix ι ι ℝ)) (hY : Y ∈ selfAdjoint (Matrix ι ι ℝ)) :
    X ⊙ Y ∈ selfAdjoint (Matrix ι ι ℝ) := by
  rw [selfAdjoint.mem_iff] at hX hY ⊢
  ext i j
  simp only [star_eq_conjTranspose, conjTranspose_apply, star_trivial, hadamard_apply]
  have hXi := congrFun (congrFun hX j) i
  have hYi := congrFun (congrFun hY j) i
  simp only [star_eq_conjTranspose, conjTranspose_apply, star_trivial] at hXi hYi
  rw [hXi, hYi]

/-- The Rényi entropy gradient matrix `renyiEntropyGrad α A` is symmetric (`∈ selfAdjoint`). -/
theorem renyiEntropyGrad_mem_selfAdjoint (α : ℝ) (A : Matrix ι ι ℝ) :
    renyiEntropyGrad α A ∈ selfAdjoint (Matrix ι ι ℝ) := by
  rw [renyiEntropyGrad_def]
  exact IsSelfAdjoint.smul (IsSelfAdjoint.all _)
    (IsSelfAdjoint.smul (IsSelfAdjoint.all _)
      (isHermitian_iff_isSelfAdjoint.mp (isHermitian_posSemidefRpow (α - 1) A)))

/-- For symmetric `B ∈ selfAdjoint (Matrix ι ι ℝ)`, the Hadamard joint Rényi entropy gradient
matrix `renyiJointEntropyGrad α A B` is symmetric (`∈ selfAdjoint`). -/
theorem renyiJointEntropyGrad_mem_selfAdjoint (α : ℝ) (A : Matrix ι ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B ∈ selfAdjoint (Matrix ι ι ℝ)) :
    renyiJointEntropyGrad α A B ∈ selfAdjoint (Matrix ι ι ℝ) := by
  rw [renyiJointEntropyGrad_def]
  refine IsSelfAdjoint.smul (IsSelfAdjoint.all _) (IsSelfAdjoint.sub ?_ ?_)
  · exact IsSelfAdjoint.smul (IsSelfAdjoint.all _)
      (hadamard_mem_selfAdjoint
        (isHermitian_iff_isSelfAdjoint.mp (isHermitian_posSemidefRpow (α - 1) (A ⊙ B))) hB)
  · exact IsSelfAdjoint.smul (IsSelfAdjoint.all _)
      (hadamard_mem_selfAdjoint (IsSelfAdjoint.one _) hB)

/-- For symmetric `B ∈ selfAdjoint (Matrix ι ι ℝ)`, the Rényi mutual information gradient matrix
`renyiMutualInfoGrad α A B` is symmetric (`∈ selfAdjoint`). -/
theorem renyiMutualInfoGrad_mem_selfAdjoint (α : ℝ) (A : Matrix ι ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B ∈ selfAdjoint (Matrix ι ι ℝ)) :
    renyiMutualInfoGrad α A B ∈ selfAdjoint (Matrix ι ι ℝ) :=
  IsSelfAdjoint.sub (renyiEntropyGrad_mem_selfAdjoint α A)
    (renyiJointEntropyGrad_mem_selfAdjoint α A hB)

/-- The trace-normalized Rényi entropy gradient matrix `renyiEntropyTraceNormGrad α G` is
symmetric (`∈ selfAdjoint`). -/
theorem renyiEntropyTraceNormGrad_mem_selfAdjoint (α : ℝ) (G : Matrix ι ι ℝ) :
    renyiEntropyTraceNormGrad α G ∈ selfAdjoint (Matrix ι ι ℝ) := by
  rw [renyiEntropyTraceNormGrad_def]
  exact IsSelfAdjoint.smul (IsSelfAdjoint.all _)
    (IsSelfAdjoint.sub
      (IsSelfAdjoint.smul (IsSelfAdjoint.all _)
        (isHermitian_iff_isSelfAdjoint.mp (isHermitian_posSemidefRpow (α - 1) G)))
      (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (IsSelfAdjoint.one _)))

end GradientDefs

/-! ### Section 3: $C^\infty$ Smoothness, Fréchet Derivatives, and Frobenius Gradients -/

section FrechetCalculus

section DualCLM

variable {ι : Type*} [Fintype ι]

private lemma frobenius_real_inner_smul_left (c : ℝ) (A B : Matrix ι ι ℝ) :
    open scoped _root_.Matrix.Norms.Frobenius in
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  open scoped _root_.Matrix.Norms.Frobenius in
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [_root_.Matrix.smul_apply, smul_eq_mul]
  ring

private lemma frobenius_real_inner_smul_right (c : ℝ) (A B : Matrix ι ι ℝ) :
    open scoped _root_.Matrix.Norms.Frobenius in
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  open scoped _root_.Matrix.Norms.Frobenius in
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [_root_.Matrix.smul_apply, smul_eq_mul]
  ring

private lemma frobenius_real_inner_sub_left (A₁ A₂ B : Matrix ι ι ℝ) :
    open scoped _root_.Matrix.Norms.Frobenius in
    ⟪A₁ - A₂, B⟫_ℝ = ⟪A₁, B⟫_ℝ - ⟪A₂, B⟫_ℝ := by
  open scoped _root_.Matrix.Norms.Frobenius in
  simp only [frobenius_real_inner_eq_sum_mul, _root_.Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

private lemma frobenius_real_inner_sub_right (A B₁ B₂ : Matrix ι ι ℝ) :
    open scoped _root_.Matrix.Norms.Frobenius in
    ⟪A, B₁ - B₂⟫_ℝ = ⟪A, B₁⟫_ℝ - ⟪A, B₂⟫_ℝ := by
  open scoped _root_.Matrix.Norms.Frobenius in
  simp only [frobenius_real_inner_eq_sum_mul, _root_.Matrix.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

omit [Fintype ι] in
private lemma continuous_finset_sum_real {X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuous `ℝ`-linear Frobenius trace-pairing functional
`H ↦ ∑ i, ∑ j, G i j * (H : Matrix ι ι ℝ) i j` on symmetric matrices
`selfAdjoint (Matrix ι ι ℝ)` (topology-only, independent of matrix norm choice). -/
def frobeniusSelfAdjointDualCLM (G : Matrix ι ι ℝ) :
    selfAdjoint (Matrix ι ι ℝ) →L[ℝ] ℝ where
  toFun := fun H ↦ ∑ i : ι, ∑ j : ι, G i j * (H : Matrix ι ι ℝ) i j
  map_add' := fun H₁ H₂ ↦ by
    simp only [AddSubgroup.coe_add, _root_.Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := fun r H ↦ by
    simp only [selfAdjoint.val_smul, _root_.Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  cont := by
    classical
    have hrow : ∀ i : ι,
        Continuous fun H : selfAdjoint (Matrix ι ι ℝ) ↦ ∑ j : ι, G i j * (H : Matrix ι ι ℝ) i j :=
      fun i ↦ by
        refine Finset.induction_on (motive := fun s : Finset ι ↦
          Continuous fun H : selfAdjoint (Matrix ι ι ℝ) ↦
            ∑ j ∈ s, G i j * (H : Matrix ι ι ℝ) i j)
          Finset.univ (by simpa using continuous_const) fun j s hj ih ↦ ?_
        simp_rw [Finset.sum_insert hj]
        exact (continuous_const.mul (continuous_subtype_val.matrix_elem i j)).add ih
    refine Finset.induction_on (motive := fun s : Finset ι ↦
      Continuous fun H : selfAdjoint (Matrix ι ι ℝ) ↦
        ∑ i ∈ s, ∑ j : ι, G i j * (H : Matrix ι ι ℝ) i j)
      Finset.univ (by simpa using continuous_const) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact (hrow i).add ih

/-- Definitional unfolding of `PaperLib.Matrix.frobeniusSelfAdjointDualCLM`. -/
theorem frobeniusSelfAdjointDualCLM_def (G : Matrix ι ι ℝ)
    (H : selfAdjoint (Matrix ι ι ℝ)) :
    frobeniusSelfAdjointDualCLM G H =
      ∑ i : ι, ∑ j : ι, G i j * (H : Matrix ι ι ℝ) i j := by rfl

/-- Evaluation of `PaperLib.Matrix.frobeniusSelfAdjointDualCLM` as a Frobenius inner product. -/
@[simp, grind =]
theorem frobeniusSelfAdjointDualCLM_apply (G : Matrix ι ι ℝ)
    (H : selfAdjoint (Matrix ι ι ℝ)) :
    open scoped _root_.Matrix.Norms.Frobenius in
    frobeniusSelfAdjointDualCLM G H = ⟪G, (H : Matrix ι ι ℝ)⟫_ℝ := by
  open scoped _root_.Matrix.Norms.Frobenius in
  rw [frobeniusSelfAdjointDualCLM_def, frobenius_real_inner_eq_sum_mul]

/-- For symmetric `G`, `frobeniusSelfAdjointDualCLM G H = (G * (H : Matrix ι ι ℝ)).trace`. -/
theorem frobeniusSelfAdjointDualCLM_eq_trace {G : Matrix ι ι ℝ} (hG : G.IsHermitian)
    (H : selfAdjoint (Matrix ι ι ℝ)) :
    frobeniusSelfAdjointDualCLM G H = (G * (H : Matrix ι ι ℝ)).trace := by
  open scoped _root_.Matrix.Norms.Frobenius in
  rw [frobeniusSelfAdjointDualCLM_apply, frobenius_inner_eq_trace_conjTranspose_mul, hG.eq]

private lemma frobeniusSelfAdjointDualCLM_sub (G₁ G₂ : Matrix ι ι ℝ) :
    frobeniusSelfAdjointDualCLM (G₁ - G₂) =
      frobeniusSelfAdjointDualCLM G₁ - frobeniusSelfAdjointDualCLM G₂ := by
  open scoped _root_.Matrix.Norms.Frobenius in
  ext H
  simp only [sub_apply, frobeniusSelfAdjointDualCLM_apply]
  exact frobenius_real_inner_sub_left G₁ G₂ H

private lemma frobeniusSelfAdjointDualCLM_smul (c : ℝ) (G : Matrix ι ι ℝ) :
    frobeniusSelfAdjointDualCLM (c • G) = c • frobeniusSelfAdjointDualCLM G := by
  open scoped _root_.Matrix.Norms.Frobenius in
  ext H
  simp only [smul_apply, smul_eq_mul, frobeniusSelfAdjointDualCLM_apply]
  exact frobenius_real_inner_smul_left c G H

end DualCLM

section GeneralIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma contDiffOn_trace_posSemidefRpow (s : ℝ) :
    open scoped _root_.Matrix.Norms.L2Operator in
    ContDiffOn ℝ ⊤
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ (posSemidefRpow s (X : Matrix ι ι ℝ)).trace)
      {X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef} := by
  open scoped _root_.Matrix.Norms.L2Operator in
  have hentry : ∀ i j : ι,
      ContDiffOn ℝ ⊤ (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ (X : Matrix ι ι ℝ) i j)
        {X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef} := fun i j ↦ by
    let ev : selfAdjoint (Matrix ι ι ℝ) →L[ℝ] ℝ :=
      { toFun := fun X ↦ (X : Matrix ι ι ℝ) i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_subtype_val.matrix_elem i j }
    exact ev.contDiff.contDiffOn
  have hdiag : ∀ i : ι,
      ContDiffOn ℝ ⊤
        (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ posSemidefRpow s (X : Matrix ι ι ℝ) i i)
        {X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef} := fun i ↦
    contDiffOn_posSemidefRpow_apply_of_posDef (k := ⊤) s hentry (fun _ hX ↦ hX) i i
  exact ContDiffOn.sum fun i _ ↦ hdiag i

private lemma hasFDerivAt_trace_posSemidefRpow (s : ℝ)
    {A : selfAdjoint (Matrix ι ι ℝ)} (hA : (A : Matrix ι ι ℝ).PosDef) :
    HasFDerivAt
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ (posSemidefRpow s (X : Matrix ι ι ℝ)).trace)
      (frobeniusSelfAdjointDualCLM (s • posSemidefRpow (s - 1) (A : Matrix ι ι ℝ))) A := by
  open scoped _root_.Matrix.Norms.L2Operator in
  have hdiff : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ s) (Set.Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx).of_le le_top
  have hspec : spectrum ℝ (A : Matrix ι ι ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦
    (isStrictlyPositive_iff_posDef.mpr hA).spectrum_pos hx
  have htr : HasFDerivAt (traceSpectralFun (fun x : ℝ ↦ x ^ s))
      (traceSpectralGradCLM (fun x : ℝ ↦ x ^ s) A) A :=
    hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hdiff hspec
  have heq : (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ (posSemidefRpow s (X : Matrix ι ι ℝ)).trace)
      =ᶠ[𝓝 A] traceSpectralFun (fun x : ℝ ↦ x ^ s) := by
    filter_upwards [isOpen_setOfPred_posDef_selfAdjoint.mem_nhds hA] with X hX
    rw [posSemidefRpow_eq_rpow_of_posDef hX s, CFC.rpow_eq_cfc_real hX.posSemidef.nonneg,
      traceSpectralFun_def]
  have hcfc_deriv : cfc (deriv (fun x : ℝ ↦ x ^ s)) (A : Matrix ι ι ℝ) =
      s • posSemidefRpow (s - 1) (A : Matrix ι ι ℝ) := by
    rw [posSemidefRpow_eq_rpow_of_posDef hA (s - 1), CFC.rpow_eq_cfc_real hA.posSemidef.nonneg,
      ← cfc_const_mul s (fun x : ℝ ↦ x ^ (s - 1)) (A : Matrix ι ι ℝ)
        ((A : Matrix ι ι ℝ).finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x hx ↦ ?_
    exact (Real.hasDerivAt_rpow_const (Or.inl (hspec hx).ne')).deriv
  have hf' : traceSpectralGradCLM (fun x : ℝ ↦ x ^ s) A =
      frobeniusSelfAdjointDualCLM (s • posSemidefRpow (s - 1) (A : Matrix ι ι ℝ)) := by
    ext H
    rw [traceSpectralGradCLM_apply, hcfc_deriv,
      frobeniusSelfAdjointDualCLM_eq_trace
        ((isHermitian_posSemidefRpow (s - 1) (A : Matrix ι ι ℝ)).smul (IsSelfAdjoint.all s))]
  exact (hf' ▸ htr).congr_of_eventuallyEq heq

/-- **Smoothness of matrix Rényi entropy**: for nonempty `ι` and any `α : ℝ`, `X ↦ renyiEntropy α X`
is $C^\infty$ on `{X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef}`. -/
theorem contDiffOn_renyiEntropy [Nonempty ι] (α : ℝ) :
    open scoped _root_.Matrix.Norms.L2Operator in
    ContDiffOn ℝ ⊤
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiEntropy α (X : Matrix ι ι ℝ))
      {X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef} := by
  open scoped _root_.Matrix.Norms.L2Operator in
  have hfun : (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiEntropy α (X : Matrix ι ι ℝ)) =
      fun X : selfAdjoint (Matrix ι ι ℝ) ↦ ((1 - α) * Real.log 2)⁻¹ *
        Real.log ((posSemidefRpow α (X : Matrix ι ι ℝ)).trace) := by
    ext X
    rw [renyiEntropy_def, Real.logb, div_eq_mul_inv, mul_inv]
    ring
  rw [hfun]
  refine ContDiffOn.const_smul ((1 - α) * Real.log 2)⁻¹ ?_
  exact ContDiffOn.log (contDiffOn_trace_posSemidefRpow α)
    fun X hX ↦ (posSemidefRpow_posDef hX α).trace_pos.ne'

/-- **Fréchet derivative of matrix Rényi entropy** on
`{X : selfAdjoint (Matrix ι ι ℝ) | X.PosDef}`. -/
theorem hasFDerivAt_renyiEntropy [Nonempty ι] (α : ℝ)
    {A : selfAdjoint (Matrix ι ι ℝ)} (hA : (A : Matrix ι ι ℝ).PosDef) :
    HasFDerivAt
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiEntropy α (X : Matrix ι ι ℝ))
      (frobeniusSelfAdjointDualCLM (renyiEntropyGrad α (A : Matrix ι ι ℝ))) A := by
  open scoped _root_.Matrix.Norms.L2Operator in
  have hfun : (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiEntropy α (X : Matrix ι ι ℝ)) =
      fun X : selfAdjoint (Matrix ι ι ℝ) ↦ ((1 - α) * Real.log 2)⁻¹ *
        Real.log ((posSemidefRpow α (X : Matrix ι ι ℝ)).trace) := by
    ext X
    rw [renyiEntropy_def, Real.logb, div_eq_mul_inv, mul_inv]
    ring
  rw [hfun]
  have htr_pos : 0 < (posSemidefRpow α (A : Matrix ι ι ℝ)).trace :=
    (posSemidefRpow_posDef hA α).trace_pos
  have hlog := (Real.hasDerivAt_log htr_pos.ne').comp_hasFDerivAt A
    (hasFDerivAt_trace_posSemidefRpow α hA)
  have hmul := hlog.const_mul ((1 - α) * Real.log 2)⁻¹
  have hclm :
      ((1 - α) * Real.log 2)⁻¹ •
        ((posSemidefRpow α (A : Matrix ι ι ℝ)).trace⁻¹ •
          frobeniusSelfAdjointDualCLM (α • posSemidefRpow (α - 1) (A : Matrix ι ι ℝ))) =
      frobeniusSelfAdjointDualCLM (renyiEntropyGrad α (A : Matrix ι ι ℝ)) := by
    rw [renyiEntropyGrad_def, frobeniusSelfAdjointDualCLM_smul, frobeniusSelfAdjointDualCLM_smul,
      frobeniusSelfAdjointDualCLM_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  exact hclm ▸ hmul

private lemma posSemidefRpow_smul_of_posDef {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {c : ℝ} (hc : 0 < c) (s : ℝ) :
    posSemidefRpow s (c • G) = (c ^ s) • posSemidefRpow s G := by
  have hGc : (c • G).PosDef := hG.smul hc
  let b := hG.isHermitian.eigenvectorBasis
  refine toEuclideanLin.injective (b.toBasis.ext fun i ↦ ?_)
  have hG_ev : toEuclideanLin G (b i) = hG.isHermitian.eigenvalues i • b i := by
    ext j
    have hmv := congrFun (hG.isHermitian.mulVec_eigenvectorBasis i) j
    simpa [b] using hmv
  have hcG_ev : toEuclideanLin (c • G) (b i) = (c * hG.isHermitian.eigenvalues i) • b i := by
    rw [map_smul, LinearMap.smul_apply, hG_ev, smul_smul]
  change toEuclideanLin (posSemidefRpow s (c • G)) (b i) =
    toEuclideanLin ((c ^ s) • posSemidefRpow s G) (b i)
  rw [posSemidefRpow_def, posSemidefRpow_def,
    hGc.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hcG_ev,
    map_smul, LinearMap.smul_apply,
    hG.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hG_ev, smul_smul]
  have hlam : 0 < hG.isHermitian.eigenvalues i := hG.eigenvalues_pos i
  have hmul_ne : c * hG.isHermitian.eigenvalues i ≠ 0 := mul_ne_zero hc.ne' hlam.ne'
  have hite : (if c * hG.isHermitian.eigenvalues i = 0 then (0 : ℝ) else
        (c * hG.isHermitian.eigenvalues i) ^ s) =
      c ^ s * (if hG.isHermitian.eigenvalues i = 0 then (0 : ℝ) else
        hG.isHermitian.eigenvalues i ^ s) := by
    rw [ite_eq_right_iff.mpr fun h ↦ (hmul_ne h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hlam.ne' h).elim, Real.mul_rpow hc.le hlam.le]
  exact congrArg (· • b i) hite

/-- **Euler trace-orthogonality for the trace-normalized gradient**: for nonempty `ι` and positive
definite `G`, `⟪renyiEntropyTraceNormGrad α G, G⟫_ℝ = 0`. -/
theorem frobenius_inner_renyiEntropyTraceNormGrad_self [Nonempty ι] (α : ℝ)
    {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    open scoped _root_.Matrix.Norms.Frobenius in
    ⟪renyiEntropyTraceNormGrad α G, G⟫_ℝ = 0 := by
  open scoped _root_.Matrix.Norms.Frobenius in
  rw [renyiEntropyTraceNormGrad_def, frobenius_real_inner_smul_left, frobenius_real_inner_sub_left,
    frobenius_real_inner_smul_left, frobenius_real_inner_smul_left]
  have htr_G : 0 < G.trace := hG.trace_pos
  have htr_Ga : 0 < (posSemidefRpow α G).trace := (posSemidefRpow_posDef hG α).trace_pos
  have hinner1 : ⟪posSemidefRpow (α - 1) G, G⟫_ℝ = (posSemidefRpow α G).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, (isHermitian_posSemidefRpow (α - 1) G).eq]
    nth_rw 2 [← posSemidefRpow_one hG.isHermitian]
    rw [posSemidefRpow_mul_posSemidefRpow hG.posSemidef (α - 1) 1, sub_add_cancel]
  have hinner2 : ⟪(1 : Matrix ι ι ℝ), G⟫_ℝ = G.trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, one_mul]
  rw [hinner1, hinner2, inv_mul_cancel₀ htr_Ga.ne', inv_mul_cancel₀ htr_G.ne', sub_self, mul_zero]

omit [DecidableEq ι] in
private noncomputable def traceSelfAdjointCLM : selfAdjoint (Matrix ι ι ℝ) →L[ℝ] ℝ where
  toFun := fun X ↦ (X : Matrix ι ι ℝ).trace
  map_add' := fun X Y ↦ trace_add (X : Matrix ι ι ℝ) (Y : Matrix ι ι ℝ)
  map_smul' := fun r X ↦ by
    simp [selfAdjoint.val_smul, trace_smul]
  cont := continuous_finset_sum_real Finset.univ fun i _ ↦ continuous_subtype_val.matrix_elem i i

omit [DecidableEq ι] in
@[simp]
private lemma traceSelfAdjointCLM_apply (X : selfAdjoint (Matrix ι ι ℝ)) :
    traceSelfAdjointCLM X = (X : Matrix ι ι ℝ).trace := rfl

omit [DecidableEq ι] in
private noncomputable def traceNormalizeSA (X : selfAdjoint (Matrix ι ι ℝ)) :
    selfAdjoint (Matrix ι ι ℝ) :=
  ⟨traceNormalize (X : Matrix ι ι ℝ),
    isHermitian_iff_isSelfAdjoint.mp
      (IsHermitian.traceNormalize (isHermitian_iff_isSelfAdjoint.mpr X.2))⟩

omit [DecidableEq ι] in
private noncomputable def traceNormalizeDerCLM (G : selfAdjoint (Matrix ι ι ℝ)) :
    selfAdjoint (Matrix ι ι ℝ) →L[ℝ] selfAdjoint (Matrix ι ι ℝ) where
  toFun := fun V ↦
    (G : Matrix ι ι ℝ).trace⁻¹ • V -
      ((G : Matrix ι ι ℝ).trace ^ 2)⁻¹ • ((V : Matrix ι ι ℝ).trace • G)
  map_add' := fun V W ↦ by
    ext i j
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, selfAdjoint.val_smul, trace_add,
      _root_.Matrix.add_apply, _root_.Matrix.sub_apply, _root_.Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' := fun r V ↦ by
    ext i j
    simp only [AddSubgroup.coe_sub, selfAdjoint.val_smul, trace_smul, _root_.Matrix.sub_apply,
      _root_.Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  cont := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j ↦ ?_
    exact (continuous_const.mul (continuous_subtype_val.matrix_elem i j)).sub
      (continuous_const.mul ((traceSelfAdjointCLM (ι := ι)).continuous.mul continuous_const))

private lemma contDiffOn_traceNormalizeSA [Nonempty ι] :
    open scoped _root_.Matrix.Norms.L2Operator in
    ContDiffOn ℝ ⊤ (traceNormalizeSA (ι := ι))
      {X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef} := by
  open scoped _root_.Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := _root_.Matrix.l2OpNormedAlgebraReal
  have hfun : (traceNormalizeSA (ι := ι)) =
      fun X : selfAdjoint (Matrix ι ι ℝ) ↦ (traceSelfAdjointCLM X)⁻¹ • X := by
    ext X i j
    simp [traceNormalizeSA, traceNormalize_def]
  rw [hfun]
  have hinv : ContDiffOn ℝ ⊤
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ (traceSelfAdjointCLM X)⁻¹)
      {X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef} :=
    (contDiffOn_inv (𝕜 := ℝ)).comp (traceSelfAdjointCLM (ι := ι)).contDiff.contDiffOn
      fun X hX ↦ hX.trace_pos.ne'
  exact hinv.smul contDiffOn_id

omit [DecidableEq ι] in
private lemma hasFDerivAt_traceNormalizeSA [Nonempty ι]
    {G : selfAdjoint (Matrix ι ι ℝ)} (hG : (G : Matrix ι ι ℝ).PosDef) :
    HasFDerivAt (traceNormalizeSA (ι := ι)) (traceNormalizeDerCLM G) G := by
  classical
  open scoped _root_.Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := _root_.Matrix.l2OpNormedAlgebraReal
  have hfun : (traceNormalizeSA (ι := ι)) =
      fun X : selfAdjoint (Matrix ι ι ℝ) ↦ (traceSelfAdjointCLM X)⁻¹ • X := by
    ext X i j
    simp [traceNormalizeSA, traceNormalize_def]
  rw [hfun]
  have htr : (traceSelfAdjointCLM G : ℝ) ≠ 0 := hG.trace_pos.ne'
  have hinv : HasFDerivAt (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ (traceSelfAdjointCLM X)⁻¹)
      (-((traceSelfAdjointCLM G) ^ 2)⁻¹ • traceSelfAdjointCLM) G :=
    (hasDerivAt_inv htr).comp_hasFDerivAt G (traceSelfAdjointCLM (ι := ι)).hasFDerivAt
  have hsmul := hinv.smul (hasFDerivAt_id G)
  have hclm :
      (traceSelfAdjointCLM G)⁻¹ • ContinuousLinearMap.id ℝ (selfAdjoint (Matrix ι ι ℝ)) +
        (-((traceSelfAdjointCLM G) ^ 2)⁻¹ • traceSelfAdjointCLM).smulRight (id G) =
      traceNormalizeDerCLM G := by
    ext V i j
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id_eq, AddSubgroup.coe_add,
      AddSubgroup.coe_sub, selfAdjoint.val_smul, _root_.Matrix.add_apply, _root_.Matrix.sub_apply,
      _root_.Matrix.smul_apply, smul_eq_mul, traceSelfAdjointCLM_apply, traceNormalizeDerCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    ring
  exact hclm ▸ hsmul

/-- **Smoothness of trace-normalized matrix Rényi entropy**: for nonempty `ι` and any `α : ℝ`,
`G ↦ renyiEntropy α (traceNormalize G)` is $C^\infty$ on
`{G : selfAdjoint (Matrix ι ι ℝ) | (G : Matrix ι ι ℝ).PosDef}`. -/
theorem contDiffOn_renyiEntropy_traceNormalize [Nonempty ι] (α : ℝ) :
    open scoped _root_.Matrix.Norms.L2Operator in
    ContDiffOn ℝ ⊤
      (fun G : selfAdjoint (Matrix ι ι ℝ) ↦ renyiEntropy α (traceNormalize (G : Matrix ι ι ℝ)))
      {G : selfAdjoint (Matrix ι ι ℝ) | (G : Matrix ι ι ℝ).PosDef} := by
  open scoped _root_.Matrix.Norms.L2Operator in
  exact (contDiffOn_renyiEntropy α).comp contDiffOn_traceNormalizeSA
    fun _ hG ↦ PosDef.traceNormalize hG

/-- **Fréchet derivative of trace-normalized matrix Rényi entropy** (chain rule for unnormalized
positive definite symmetric Gram matrices `G`). -/
theorem hasFDerivAt_renyiEntropy_traceNormalize [Nonempty ι] (α : ℝ)
    {G : selfAdjoint (Matrix ι ι ℝ)} (hG : (G : Matrix ι ι ℝ).PosDef) :
    HasFDerivAt
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiEntropy α (traceNormalize (X : Matrix ι ι ℝ)))
      (frobeniusSelfAdjointDualCLM (renyiEntropyTraceNormGrad α (G : Matrix ι ι ℝ))) G := by
  have hcomp : HasFDerivAt
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiEntropy α (traceNormalize (X : Matrix ι ι ℝ)))
      ((frobeniusSelfAdjointDualCLM (renyiEntropyGrad α (traceNormalize (G : Matrix ι ι ℝ)))).comp
        (traceNormalizeDerCLM G)) G := by
    open scoped _root_.Matrix.Norms.L2Operator in
    exact (hasFDerivAt_renyiEntropy α (A := traceNormalizeSA G)
      (PosDef.traceNormalize hG)).comp G (hasFDerivAt_traceNormalizeSA hG)
  have hclm :
      (frobeniusSelfAdjointDualCLM (renyiEntropyGrad α (traceNormalize (G : Matrix ι ι ℝ)))).comp
        (traceNormalizeDerCLM G) =
      frobeniusSelfAdjointDualCLM (renyiEntropyTraceNormGrad α (G : Matrix ι ι ℝ)) := by
    refine ContinuousLinearMap.ext fun V ↦ ?_
    open scoped _root_.Matrix.Norms.Frobenius in
    have hg0 : 0 < (G : Matrix ι ι ℝ).trace := hG.trace_pos
    have hc0 : 0 < (G : Matrix ι ι ℝ).trace⁻¹ := inv_pos.mpr hg0
    have hgrad_scale : renyiEntropyGrad α (traceNormalize (G : Matrix ι ι ℝ)) =
        (G : Matrix ι ι ℝ).trace • renyiEntropyGrad α (G : Matrix ι ι ℝ) := by
      rw [renyiEntropyGrad_def, renyiEntropyGrad_def, traceNormalize_def,
        posSemidefRpow_smul_of_posDef hG hc0 α,
        posSemidefRpow_smul_of_posDef hG hc0 (α - 1),
        trace_smul, smul_eq_mul, mul_inv, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      rw [Real.rpow_sub_one hc0.ne' α]
      field_simp
    have hself : ⟪renyiEntropyGrad α (G : Matrix ι ι ℝ), (G : Matrix ι ι ℝ)⟫_ℝ =
        α / ((1 - α) * Real.log 2) := by
      rw [renyiEntropyGrad_def, frobenius_real_inner_smul_left, frobenius_real_inner_smul_left,
        frobenius_inner_eq_trace_conjTranspose_mul,
        (isHermitian_posSemidefRpow (α - 1) (G : Matrix ι ι ℝ)).eq]
      have hprod : posSemidefRpow (α - 1) (G : Matrix ι ι ℝ) * (G : Matrix ι ι ℝ) =
          posSemidefRpow α (G : Matrix ι ι ℝ) := by
        calc posSemidefRpow (α - 1) (G : Matrix ι ι ℝ) * (G : Matrix ι ι ℝ)
            = posSemidefRpow (α - 1) (G : Matrix ι ι ℝ) *
                posSemidefRpow 1 (G : Matrix ι ι ℝ) := by
              rw [posSemidefRpow_one hG.isHermitian]
          _ = posSemidefRpow α (G : Matrix ι ι ℝ) := by
              rw [posSemidefRpow_mul_posSemidefRpow hG.posSemidef (α - 1) 1, sub_add_cancel]
      rw [hprod, inv_mul_cancel₀ (posSemidefRpow_posDef hG α).trace_pos.ne', mul_one]
    have htrV : (V : Matrix ι ι ℝ).trace = ⟪(1 : Matrix ι ι ℝ), (V : Matrix ι ι ℝ)⟫_ℝ := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, one_mul]
    rw [ContinuousLinearMap.comp_apply, frobeniusSelfAdjointDualCLM_apply,
      frobeniusSelfAdjointDualCLM_apply]
    change ⟪renyiEntropyGrad α (traceNormalize (G : Matrix ι ι ℝ)),
      (G : Matrix ι ι ℝ).trace⁻¹ • (V : Matrix ι ι ℝ) -
        ((G : Matrix ι ι ℝ).trace ^ 2)⁻¹ • ((V : Matrix ι ι ℝ).trace • (G : Matrix ι ι ℝ))⟫_ℝ =
      ⟪renyiEntropyTraceNormGrad α (G : Matrix ι ι ℝ), (V : Matrix ι ι ℝ)⟫_ℝ
    rw [hgrad_scale, frobenius_real_inner_smul_left, frobenius_real_inner_sub_right,
      frobenius_real_inner_smul_right, frobenius_real_inner_smul_right,
      frobenius_real_inner_smul_right, hself, htrV, renyiEntropyTraceNormGrad_def,
      frobenius_real_inner_smul_left, frobenius_real_inner_sub_left,
      frobenius_real_inner_smul_left, frobenius_real_inner_smul_left, renyiEntropyGrad_def,
      frobenius_real_inner_smul_left, frobenius_real_inner_smul_left]
    field_simp
  exact hclm ▸ hcomp

omit [Fintype ι] [DecidableEq ι] in
private noncomputable def hadamardRightSACLM {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    selfAdjoint (Matrix ι ι ℝ) →L[ℝ] selfAdjoint (Matrix ι ι ℝ) where
  toFun := fun X ↦ ⟨(X : Matrix ι ι ℝ) ⊙ B,
    hadamard_mem_selfAdjoint X.2 (isHermitian_iff_isSelfAdjoint.mp hB.isHermitian)⟩
  map_add' := fun X Y ↦ by
    ext i j
    simp only [AddSubgroup.coe_add, _root_.Matrix.add_apply, hadamard_apply]
    ring
  map_smul' := fun r X ↦ by
    ext i j
    simp only [selfAdjoint.val_smul, _root_.Matrix.smul_apply, hadamard_apply, smul_eq_mul,
      RingHom.id_apply]
    ring
  cont := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j ↦ ?_
    exact (continuous_subtype_val.matrix_elem i j).mul continuous_const

/-- **Smoothness of Hadamard joint Rényi entropy**: for nonempty `ι`, any `α : ℝ`, and positive
semidefinite `B` with strictly positive diagonal entries, `A ↦ renyiJointEntropy α A B` is
$C^\infty$ on `{X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef}`. -/
theorem contDiffOn_renyiJointEntropy [Nonempty ι] (α : ℝ)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hB_diag : ∀ i, 0 < B i i) :
    open scoped _root_.Matrix.Norms.L2Operator in
    ContDiffOn ℝ ⊤
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiJointEntropy α (X : Matrix ι ι ℝ) B)
      {X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef} := by
  open scoped _root_.Matrix.Norms.L2Operator in
  have hfun : (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiJointEntropy α (X : Matrix ι ι ℝ) B) =
      (fun G : selfAdjoint (Matrix ι ι ℝ) ↦ renyiEntropy α (traceNormalize (G : Matrix ι ι ℝ))) ∘
        hadamardRightSACLM hB := by
    ext X
    exact renyiJointEntropy_def α (X : Matrix ι ι ℝ) B
  rw [hfun]
  exact (contDiffOn_renyiEntropy_traceNormalize α).comp
    (hadamardRightSACLM hB).contDiff.contDiffOn
    fun X hX ↦ hX.hadamard_posSemidef hB fun i ↦ by simpa using hB_diag i

/-- **Fréchet derivative of Hadamard joint Rényi entropy** with respect to `A`. -/
theorem hasFDerivAt_renyiJointEntropy [Nonempty ι] (α : ℝ)
    {A : selfAdjoint (Matrix ι ι ℝ)} (hA : (A : Matrix ι ι ℝ).PosDef)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hB_diag : ∀ i, 0 < B i i) :
    HasFDerivAt
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiJointEntropy α (X : Matrix ι ι ℝ) B)
      (frobeniusSelfAdjointDualCLM (renyiJointEntropyGrad α (A : Matrix ι ι ℝ) B)) A := by
  have hfun : (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiJointEntropy α (X : Matrix ι ι ℝ) B) =
      (fun G : selfAdjoint (Matrix ι ι ℝ) ↦ renyiEntropy α (traceNormalize (G : Matrix ι ι ℝ))) ∘
        hadamardRightSACLM hB := by
    ext X
    exact renyiJointEntropy_def α (X : Matrix ι ι ℝ) B
  have hAB : ((hadamardRightSACLM hB A : selfAdjoint (Matrix ι ι ℝ)) : Matrix ι ι ℝ).PosDef :=
    hA.hadamard_posSemidef hB fun i ↦ by simpa using hB_diag i
  have hcomp : HasFDerivAt
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiJointEntropy α (X : Matrix ι ι ℝ) B)
      ((frobeniusSelfAdjointDualCLM
        (renyiEntropyTraceNormGrad α ((A : Matrix ι ι ℝ) ⊙ B))).comp
          (hadamardRightSACLM hB)) A := by
    open scoped _root_.Matrix.Norms.L2Operator in
    rw [hfun]
    exact (hasFDerivAt_renyiEntropy_traceNormalize α hAB).comp A
      (hadamardRightSACLM hB).hasFDerivAt
  have hclm :
      (frobeniusSelfAdjointDualCLM
        (renyiEntropyTraceNormGrad α ((A : Matrix ι ι ℝ) ⊙ B))).comp (hadamardRightSACLM hB) =
      frobeniusSelfAdjointDualCLM (renyiJointEntropyGrad α (A : Matrix ι ι ℝ) B) := by
    refine ContinuousLinearMap.ext fun V ↦ ?_
    open scoped _root_.Matrix.Norms.Frobenius in
    rw [ContinuousLinearMap.comp_apply, frobeniusSelfAdjointDualCLM_apply,
      frobeniusSelfAdjointDualCLM_apply]
    change ⟪renyiEntropyTraceNormGrad α ((A : Matrix ι ι ℝ) ⊙ B), (V : Matrix ι ι ℝ) ⊙ B⟫_ℝ =
      ⟪renyiJointEntropyGrad α (A : Matrix ι ι ℝ) B, (V : Matrix ι ι ℝ)⟫_ℝ
    simp only [frobenius_real_inner_eq_sum_mul, renyiJointEntropyGrad_apply,
      renyiEntropyTraceNormGrad_apply, hadamard_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact hclm ▸ hcomp

/-- **Smoothness of matrix Rényi mutual information**: for nonempty `ι`, any `α : ℝ`, and positive
semidefinite `B` with strictly positive diagonal entries, `A ↦ renyiMutualInfo α A B` is
$C^\infty$ on `{X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef}`. -/
theorem contDiffOn_renyiMutualInfo [Nonempty ι] (α : ℝ)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hB_diag : ∀ i, 0 < B i i) :
    open scoped _root_.Matrix.Norms.L2Operator in
    ContDiffOn ℝ ⊤
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiMutualInfo α (X : Matrix ι ι ℝ) B)
      {X : selfAdjoint (Matrix ι ι ℝ) | (X : Matrix ι ι ℝ).PosDef} := by
  open scoped _root_.Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := _root_.Matrix.l2OpNormedAlgebraReal
  have hfun : (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiMutualInfo α (X : Matrix ι ι ℝ) B) =
      fun X : selfAdjoint (Matrix ι ι ℝ) ↦
        renyiEntropy α (X : Matrix ι ι ℝ) + renyiEntropy α B -
          renyiJointEntropy α (X : Matrix ι ι ℝ) B := by
    ext X
    exact renyiMutualInfo_def α (X : Matrix ι ι ℝ) B
  rw [hfun]
  exact ((contDiffOn_renyiEntropy (ι := ι) α).add (contDiffOn_const (c := renyiEntropy α B))).sub
    (contDiffOn_renyiJointEntropy (ι := ι) α hB hB_diag)

/-- **Fréchet derivative of matrix Rényi mutual information** with respect to `A`. -/
theorem hasFDerivAt_renyiMutualInfo [Nonempty ι] (α : ℝ)
    {A : selfAdjoint (Matrix ι ι ℝ)} (hA : (A : Matrix ι ι ℝ).PosDef)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hB_diag : ∀ i, 0 < B i i) :
    HasFDerivAt
      (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiMutualInfo α (X : Matrix ι ι ℝ) B)
      (frobeniusSelfAdjointDualCLM (renyiMutualInfoGrad α (A : Matrix ι ι ℝ) B)) A := by
  open scoped _root_.Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := _root_.Matrix.l2OpNormedAlgebraReal
  have hfun : (fun X : selfAdjoint (Matrix ι ι ℝ) ↦ renyiMutualInfo α (X : Matrix ι ι ℝ) B) =
      fun X : selfAdjoint (Matrix ι ι ℝ) ↦
        renyiEntropy α (X : Matrix ι ι ℝ) + renyiEntropy α B -
          renyiJointEntropy α (X : Matrix ι ι ℝ) B := by
    ext X
    exact renyiMutualInfo_def α (X : Matrix ι ι ℝ) B
  rw [hfun]
  have hsub :=
    ((hasFDerivAt_renyiEntropy α hA).add
      (hasFDerivAt_const (E := selfAdjoint (Matrix ι ι ℝ)) (renyiEntropy α B) A)).sub
      (hasFDerivAt_renyiJointEntropy α hA hB hB_diag)
  have hclm :
      frobeniusSelfAdjointDualCLM (renyiEntropyGrad α (A : Matrix ι ι ℝ)) + 0 -
        frobeniusSelfAdjointDualCLM (renyiJointEntropyGrad α (A : Matrix ι ι ℝ) B) =
      frobeniusSelfAdjointDualCLM (renyiMutualInfoGrad α (A : Matrix ι ι ℝ) B) := by
    rw [add_zero, ← frobeniusSelfAdjointDualCLM_sub, ← renyiMutualInfoGrad_def]
  exact hclm ▸ hsub

end GeneralIndex

section FrobeniusGradient

variable {n : ℕ}

private lemma hasGradientAt_of_frobeniusSelfAdjointDualCLM
    {f : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → ℝ}
    {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G ∈ selfAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (hf : HasFDerivAt f (frobeniusSelfAdjointDualCLM G) ⟨A.1, A.2⟩) :
    HasGradientAt (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦ f ⟨X.1, X.2⟩)
      ⟨G, hG⟩ A := by
  open scoped _root_.Matrix.Norms.L2Operator in
  let e : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) →L[ℝ]
      selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
    { toFun := fun X ↦ ⟨X.1, X.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_subtype_val.subtype_mk _ }
  have hc := hf.comp (f := e) (g := f) A (e.hasFDerivAt (x := A))
  have hclm : (frobeniusSelfAdjointDualCLM G).comp e =
      InnerProductSpace.toDual ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) ⟨G, hG⟩ := by
    ext H
    rw [ContinuousLinearMap.comp_apply,
      frobeniusSelfAdjointDualCLM_eq_trace (isHermitian_iff_isSelfAdjoint.mpr hG),
      InnerProductSpace.toDual_apply_apply, selfAdjoint.inner_eq_trace_mul, trace_mul_comm]
    rfl
  exact hasGradientAt_iff_hasFDerivAt.mpr (hclm ▸ hc)

/-- **Frobenius gradient of matrix Rényi entropy** (`HasGradientAt` form on
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`). -/
theorem hasGradientAt_renyiEntropy [NeZero n] (α : ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).PosDef) :
    HasGradientAt
      (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        renyiEntropy α (X : Matrix (Fin n) (Fin n) ℝ))
      ⟨renyiEntropyGrad α (A : Matrix (Fin n) (Fin n) ℝ),
        renyiEntropyGrad_mem_selfAdjoint α (A : Matrix (Fin n) (Fin n) ℝ)⟩ A :=
  hasGradientAt_of_frobeniusSelfAdjointDualCLM
    (f := fun X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      renyiEntropy α (X : Matrix (Fin n) (Fin n) ℝ))
    (renyiEntropyGrad_mem_selfAdjoint α (A : Matrix (Fin n) (Fin n) ℝ))
    (hasFDerivAt_renyiEntropy α (A := ⟨A.1, A.2⟩) hA)

/-- **Frobenius gradient of matrix Rényi entropy** (`gradient` form). -/
theorem gradient_renyiEntropy [NeZero n] (α : ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).PosDef) :
    gradient
      (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        renyiEntropy α (X : Matrix (Fin n) (Fin n) ℝ)) A =
      ⟨renyiEntropyGrad α (A : Matrix (Fin n) (Fin n) ℝ),
        renyiEntropyGrad_mem_selfAdjoint α (A : Matrix (Fin n) (Fin n) ℝ)⟩ :=
  (hasGradientAt_renyiEntropy α hA).gradient

/-- **Frobenius gradient of trace-normalized matrix Rényi entropy** (`HasGradientAt` form). -/
theorem hasGradientAt_renyiEntropy_traceNormalize [NeZero n] (α : ℝ)
    {G : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hG : (G : Matrix (Fin n) (Fin n) ℝ).PosDef) :
    HasGradientAt
      (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        renyiEntropy α (traceNormalize (X : Matrix (Fin n) (Fin n) ℝ)))
      ⟨renyiEntropyTraceNormGrad α (G : Matrix (Fin n) (Fin n) ℝ),
        renyiEntropyTraceNormGrad_mem_selfAdjoint α (G : Matrix (Fin n) (Fin n) ℝ)⟩ G :=
  hasGradientAt_of_frobeniusSelfAdjointDualCLM
    (f := fun X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      renyiEntropy α (traceNormalize (X : Matrix (Fin n) (Fin n) ℝ)))
    (renyiEntropyTraceNormGrad_mem_selfAdjoint α (G : Matrix (Fin n) (Fin n) ℝ))
    (hasFDerivAt_renyiEntropy_traceNormalize α (G := ⟨G.1, G.2⟩) hG)

/-- **Frobenius gradient of trace-normalized matrix Rényi entropy** (`gradient` form). -/
theorem gradient_renyiEntropy_traceNormalize [NeZero n] (α : ℝ)
    {G : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hG : (G : Matrix (Fin n) (Fin n) ℝ).PosDef) :
    gradient
      (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        renyiEntropy α (traceNormalize (X : Matrix (Fin n) (Fin n) ℝ))) G =
      ⟨renyiEntropyTraceNormGrad α (G : Matrix (Fin n) (Fin n) ℝ),
        renyiEntropyTraceNormGrad_mem_selfAdjoint α (G : Matrix (Fin n) (Fin n) ℝ)⟩ :=
  (hasGradientAt_renyiEntropy_traceNormalize α hG).gradient

/-- **Frobenius gradient of Hadamard joint Rényi entropy** (`HasGradientAt` form). -/
theorem hasGradientAt_renyiJointEntropy [NeZero n] (α : ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) (hB_diag : ∀ i, 0 < B i i) :
    HasGradientAt
      (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        renyiJointEntropy α (X : Matrix (Fin n) (Fin n) ℝ) B)
      ⟨renyiJointEntropyGrad α (A : Matrix (Fin n) (Fin n) ℝ) B,
        renyiJointEntropyGrad_mem_selfAdjoint α (A : Matrix (Fin n) (Fin n) ℝ)
          (isHermitian_iff_isSelfAdjoint.mp hB.isHermitian)⟩ A :=
  hasGradientAt_of_frobeniusSelfAdjointDualCLM
    (f := fun X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      renyiJointEntropy α (X : Matrix (Fin n) (Fin n) ℝ) B)
    (renyiJointEntropyGrad_mem_selfAdjoint α (A : Matrix (Fin n) (Fin n) ℝ)
      (isHermitian_iff_isSelfAdjoint.mp hB.isHermitian))
    (hasFDerivAt_renyiJointEntropy α (A := ⟨A.1, A.2⟩) hA hB hB_diag)

/-- **Frobenius gradient of Hadamard joint Rényi entropy** (`gradient` form). -/
theorem gradient_renyiJointEntropy [NeZero n] (α : ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) (hB_diag : ∀ i, 0 < B i i) :
    gradient
      (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        renyiJointEntropy α (X : Matrix (Fin n) (Fin n) ℝ) B) A =
      ⟨renyiJointEntropyGrad α (A : Matrix (Fin n) (Fin n) ℝ) B,
        renyiJointEntropyGrad_mem_selfAdjoint α (A : Matrix (Fin n) (Fin n) ℝ)
          (isHermitian_iff_isSelfAdjoint.mp hB.isHermitian)⟩ :=
  (hasGradientAt_renyiJointEntropy α hA hB hB_diag).gradient

/-- **Frobenius gradient of matrix Rényi mutual information** (`HasGradientAt` form). -/
theorem hasGradientAt_renyiMutualInfo [NeZero n] (α : ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) (hB_diag : ∀ i, 0 < B i i) :
    HasGradientAt
      (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        renyiMutualInfo α (X : Matrix (Fin n) (Fin n) ℝ) B)
      ⟨renyiMutualInfoGrad α (A : Matrix (Fin n) (Fin n) ℝ) B,
        renyiMutualInfoGrad_mem_selfAdjoint α (A : Matrix (Fin n) (Fin n) ℝ)
          (isHermitian_iff_isSelfAdjoint.mp hB.isHermitian)⟩ A :=
  hasGradientAt_of_frobeniusSelfAdjointDualCLM
    (f := fun X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
      renyiMutualInfo α (X : Matrix (Fin n) (Fin n) ℝ) B)
    (renyiMutualInfoGrad_mem_selfAdjoint α (A : Matrix (Fin n) (Fin n) ℝ)
      (isHermitian_iff_isSelfAdjoint.mp hB.isHermitian))
    (hasFDerivAt_renyiMutualInfo α (A := ⟨A.1, A.2⟩) hA hB hB_diag)

/-- **Frobenius gradient of matrix Rényi mutual information** (`gradient` form). -/
theorem gradient_renyiMutualInfo [NeZero n] (α : ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) (hB_diag : ∀ i, 0 < B i i) :
    gradient
      (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        renyiMutualInfo α (X : Matrix (Fin n) (Fin n) ℝ) B) A =
      ⟨renyiMutualInfoGrad α (A : Matrix (Fin n) (Fin n) ℝ) B,
        renyiMutualInfoGrad_mem_selfAdjoint α (A : Matrix (Fin n) (Fin n) ℝ)
          (isHermitian_iff_isSelfAdjoint.mp hB.isHermitian)⟩ :=
  (hasGradientAt_renyiMutualInfo α hA hB hB_diag).gradient

end FrobeniusGradient

end FrechetCalculus

/-! ### Section 4: Concrete `Fin 2` Positive-Definite Gradient Witness -/

section Witnesses

open scoped _root_.Matrix.Norms.Frobenius

private theorem exists_posDef_renyi_gradient_witness :
    ∃ A B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
      (A : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (B : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ) ≠
        (B : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) ∧
      renyiEntropyGrad 2 (A : Matrix (Fin 2) (Fin 2) ℝ) =
        (-4 / (5 * Real.log 2)) • _root_.Matrix.of (fun i j : Fin 2 ↦ if i = j then 2 else 1) ∧
      renyiJointEntropyGrad 2 (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) =
        (-4 / (123 * Real.log 2)) •
          _root_.Matrix.of (fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then 14 else 3) else (if j = 0 then 3 else -17)) ∧
      ⟪renyiJointEntropyGrad 2 (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
        (A : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ = 0 ∧
      renyiMutualInfoGrad 2 (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) =
        (-4 / (615 * Real.log 2)) •
          _root_.Matrix.of (fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then 176 else 108) else (if j = 0 then 108 else 331)) ∧
      ⟪renyiMutualInfoGrad 2 (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
        (A : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ = -2 / Real.log 2 ∧
      ((gradient (fun X : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          renyiEntropy 2 (X : Matrix (Fin 2) (Fin 2) ℝ)) A :
        selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        renyiEntropyGrad 2 (A : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ((gradient (fun X : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          renyiMutualInfo 2 (X : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)) A :
        selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        renyiMutualInfoGrad 2 (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 / 3 else 1 / 6) else (if j = 0 then 1 / 6 else 1 / 3)
  have hA_herm : A₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀]
  have hB_herm : B₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B₀]
  have hA_pd : A₀.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hA_herm, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hquad : x ⬝ᵥ (A₀ *ᵥ x) = (x 0 + x 1) ^ 2 / 4 + (x 0 ^ 2 + x 1 ^ 2) / 4 := by
      simp [A₀, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    fin_cases i₀
    · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
    · have hsq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
  have hB_pd : B₀.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hB_herm, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hquad : x ⬝ᵥ (B₀ *ᵥ x) = (x 0 + x 1) ^ 2 / 6 + x 0 ^ 2 / 2 + x 1 ^ 2 / 6 := by
      simp [B₀, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    fin_cases i₀
    · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
    · have hsq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi₀
      positivity
  have hnc : A₀ * B₀ ≠ B₀ * A₀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A₀, B₀, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hAB_pd : (A₀ ⊙ B₀).PosDef :=
    hA_pd.hadamard_posSemidef hB_pd.posSemidef fun i ↦ by simpa using hB_pd.diag_pos
  have hrpow1_A : posSemidefRpow (2 - 1) A₀ = A₀ := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num]
    exact posSemidefRpow_one hA_herm
  have hrpow2_A : posSemidefRpow 2 A₀ = A₀ * A₀ := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, ← posSemidefRpow_mul_posSemidefRpow hA_pd.posSemidef 1 1,
      posSemidefRpow_one hA_herm]
  have hrpow1_AB : posSemidefRpow (2 - 1) (A₀ ⊙ B₀) = A₀ ⊙ B₀ := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num]
    exact posSemidefRpow_one hAB_pd.isHermitian
  have hrpow2_AB : posSemidefRpow 2 (A₀ ⊙ B₀) = (A₀ ⊙ B₀) * (A₀ ⊙ B₀) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num,
      ← posSemidefRpow_mul_posSemidefRpow hAB_pd.posSemidef 1 1,
      posSemidefRpow_one hAB_pd.isHermitian]
  have hgradA : renyiEntropyGrad 2 A₀ =
      (-4 / (5 * Real.log 2)) • _root_.Matrix.of (fun i j : Fin 2 ↦ if i = j then 2 else 1) := by
    have htr2 : (A₀ * A₀).trace = 5 / 8 := by
      simp [A₀, _root_.Matrix.trace, _root_.Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    ext i j
    rw [renyiEntropyGrad_apply, hrpow2_A, htr2, hrpow1_A]
    fin_cases i <;> fin_cases j <;> simp [A₀] <;> ring
  have hgradAB : renyiJointEntropyGrad 2 A₀ B₀ =
      (-4 / (123 * Real.log 2)) •
        _root_.Matrix.of (fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 14 else 3) else (if j = 0 then 3 else -17)) := by
    have htr1 : (A₀ ⊙ B₀).trace = 1 / 2 := by
      simp [A₀, B₀, _root_.Matrix.trace]
      norm_num
    have htr2 : ((A₀ ⊙ B₀) * (A₀ ⊙ B₀)).trace = 41 / 288 := by
      simp [A₀, B₀, _root_.Matrix.trace, _root_.Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    ext i j
    rw [renyiJointEntropyGrad_apply, hrpow2_AB, htr2, hrpow1_AB, htr1]
    fin_cases i <;> fin_cases j <;> simp [A₀, B₀] <;> ring
  have hinnerAB : ⟪renyiJointEntropyGrad 2 A₀ B₀, A₀⟫_ℝ = 0 := by
    rw [hgradAB, frobenius_real_inner_eq_sum_mul]
    simp [A₀, Fin.sum_univ_two]
    ring
  have hgradI : renyiMutualInfoGrad 2 A₀ B₀ =
      (-4 / (615 * Real.log 2)) •
        _root_.Matrix.of (fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 176 else 108) else (if j = 0 then 108 else 331)) := by
    ext i j
    rw [renyiMutualInfoGrad_apply, hgradA, hgradAB]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hinnerI : ⟪renyiMutualInfoGrad 2 A₀ B₀, A₀⟫_ℝ = -2 / Real.log 2 := by
    rw [hgradI, frobenius_real_inner_eq_sum_mul]
    simp [A₀, Fin.sum_univ_two]
    ring
  let A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨A₀, isHermitian_iff_isSelfAdjoint.mp hA_herm⟩
  let B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨B₀, isHermitian_iff_isSelfAdjoint.mp hB_herm⟩
  have hgrad_ent := congrArg (fun X : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
    (X : Matrix (Fin 2) (Fin 2) ℝ)) (gradient_renyiEntropy 2 (A := A) hA_pd)
  have hgrad_mi := congrArg (fun X : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
    (X : Matrix (Fin 2) (Fin 2) ℝ))
    (gradient_renyiMutualInfo 2 (A := A) hA_pd hB_pd.posSemidef fun i ↦ hB_pd.diag_pos)
  exact ⟨A, B, hA_pd, hB_pd, hnc, hgradA, hgradAB, hinnerAB, hgradI, hinnerI, hgrad_ent, hgrad_mi⟩

end Witnesses

end PaperLib.Matrix

end
