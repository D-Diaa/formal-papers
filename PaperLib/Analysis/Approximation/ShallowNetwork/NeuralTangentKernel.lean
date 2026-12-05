module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Smooth Gradient Truncations, Shallow Neural Tangent Kernels, and Kernel Integral Operators

Reusable Layer 3 analysis for shallow neural networks on `EuclideanSpace ℝ (Fin d)` extending
`PaperLib.Analysis.Approximation.ShallowNetwork.Basic`: smooth truncation / gradient-clipping
families with sharp symmetric tail inequalities, rescaled Gaussian-tail existence and unscaled
non-uniform Lipschitz counterexample; single-neuron, empirical, population, and weighted shallow
Neural Tangent Kernels with exact parameter-gradient identity, positive semidefiniteness, uniform
boundedness, and `C^2` regularity; and `L^2(Ω, μ)` kernel integral operators with symmetry,
weighted strict positive definiteness, nullspace vanishing, and nontrivial witnesses.

## Main declarations

* `ShallowNetwork.truncProduct`, `ShallowNetwork.IsSmoothTruncationFamily`,
  `ShallowNetwork.isSmoothTruncationFamily_iff`,
  `ShallowNetwork.IsSmoothTruncationFamily.lipschitzWith`,
  `ShallowNetwork.IsSmoothTruncationFamily.abs_sub_le_indicator`,
  `ShallowNetwork.IsSmoothTruncationFamily.abs_truncProduct_le`,
  `ShallowNetwork.IsSmoothTruncationFamily.abs_truncProduct_sub_le_indicator`,
  `ShallowNetwork.IsSmoothTruncationFamily.abs_truncProduct_sub_le_two_indicator`:
  smooth truncation family predicate and sharp tail bounds.
* `ShallowNetwork.unitGaussianTailWeight`, `ShallowNetwork.unitGaussianTailTruncation`,
  `ShallowNetwork.scaledTruncation`,
  `ShallowNetwork.isSmoothTruncationFamily_scaledUnitGaussianTail`,
  `ShallowNetwork.gaussianTailTruncation`, `ShallowNetwork.not_isSmoothTruncationFamily_id`,
  `ShallowNetwork.not_uniform_lipschitzWith_truncProduct_gaussianTail`:
  concrete rescaled Gaussian-tail construction and counterexamples.
* `ShallowNetwork.ntkAtom`, `ShallowNetwork.ntkAtom_eq_param_grad_inner`,
  `ShallowNetwork.empiricalNTK`, `ShallowNetwork.populationNTK`, `ShallowNetwork.weightedKernel`:
  single-neuron, empirical, population, and boundary-weighted shallow NTKs, symmetry, and PSD.
* `ShallowNetwork.abs_populationNTK_le_of_bdd`, `ShallowNetwork.contDiff_populationNTK_right`,
  `ShallowNetwork.contDiff_weightedKernel_populationNTK`,
  `ShallowNetwork.exists_bound_iteratedFDeriv_weightedKernel_populationNTK`:
  uniform boundedness and `C^2` regularity of population and weighted population NTKs.
* `ShallowNetwork.kernelIntegralOp`, `ShallowNetwork.integral_mul_kernelIntegralOp_comm`,
  `ShallowNetwork.IsStrictlyPosDefKernelOp`,
  `ShallowNetwork.IsStrictlyPosDefKernelOp.weightedKernel`,
  `ShallowNetwork.IsStrictlyPosDefKernelOp.ae_eq_zero_of_kernelIntegralOp_eq_zero`,
  `ShallowNetwork.IsStrictlyPosDefKernelOp.eq_zero_on_of_kernelIntegralOp_eq_zero`,
  `ShallowNetwork.witness_isStrictlyPosDefKernelOp_dirac`,
  `ShallowNetwork.witness_not_isStrictlyPosDefKernelOp_zero`:
  kernel integral operators, symmetry, weighted strict positive definiteness, and witnesses.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace NNReal ENNReal Topology

namespace ShallowNetwork

/-! ### Smooth truncation / gradient-clipping families -/

section SmoothTruncation

/-- The gradient-clipping product `F_N(x) = ψ_N(x) * ψ_N'(x)` for a truncation family `ψ`. -/
def truncProduct (ψ : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ := ψ N x * deriv (ψ N) x

/-- Definitional equation for `ShallowNetwork.truncProduct`. -/
theorem truncProduct_def (ψ : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) :
    truncProduct ψ N x = ψ N x * deriv (ψ N) x := by rfl

/-- A family `ψ : ℕ → ℝ → ℝ` is a **smooth truncation family** with exponent `δ` if `0 < δ`,
every `ψ N` (`N ≥ 1`) is `C^2_b(ℝ)`, monotone, agrees with `id` on `[-N^δ, N^δ]`, satisfies
`|ψ N x| ≤ 2 * N^δ` and `|deriv (ψ N) x| ≤ 1`, and `truncProduct ψ N` is uniformly Lipschitz. -/
def IsSmoothTruncationFamily (δ : ℝ) (ψ : ℕ → ℝ → ℝ) : Prop :=
  0 < δ ∧
    (∀ N : ℕ, 1 ≤ N →
      ContDiff ℝ 2 (ψ N) ∧ Monotone (ψ N) ∧
      (∃ M₂ : ℝ, ∀ x : ℝ, |deriv (deriv (ψ N)) x| ≤ M₂) ∧
      (∀ x : ℝ, |ψ N x| ≤ 2 * (N : ℝ) ^ δ) ∧
      (∀ x : ℝ, |x| ≤ (N : ℝ) ^ δ → ψ N x = x) ∧
      (∀ x : ℝ, |deriv (ψ N) x| ≤ 1)) ∧
    (∃ L : ℝ≥0, ∀ N : ℕ, 1 ≤ N → LipschitzWith L (truncProduct ψ N))

@[simp, grind =]
theorem isSmoothTruncationFamily_iff {δ : ℝ} {ψ : ℕ → ℝ → ℝ} :
    IsSmoothTruncationFamily δ ψ ↔
      0 < δ ∧
        (∀ N : ℕ, 1 ≤ N →
          ContDiff ℝ 2 (ψ N) ∧ Monotone (ψ N) ∧
          (∃ M₂ : ℝ, ∀ x : ℝ, |deriv (deriv (ψ N)) x| ≤ M₂) ∧
          (∀ x : ℝ, |ψ N x| ≤ 2 * (N : ℝ) ^ δ) ∧
          (∀ x : ℝ, |x| ≤ (N : ℝ) ^ δ → ψ N x = x) ∧
          (∀ x : ℝ, |deriv (ψ N) x| ≤ 1)) ∧
        (∃ L : ℝ≥0, ∀ N : ℕ, 1 ≤ N → LipschitzWith L (truncProduct ψ N)) := Iff.rfl

namespace IsSmoothTruncationFamily
variable {δ : ℝ} {ψ : ℕ → ℝ → ℝ}

/-- Every `ψ N` (`N ≥ 1`) in a smooth truncation family is `C^2`. -/
theorem contDiff (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ 2 (ψ N) := (hψ.2.1 N hN).1

/-- Every `ψ N` (`N ≥ 1`) in a smooth truncation family is monotone. -/
theorem monotone (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) :
    Monotone (ψ N) := (hψ.2.1 N hN).2.1

/-- Every `ψ N` (`N ≥ 1`) in a smooth truncation family has bounded second derivative. -/
theorem exists_bound_second_deriv (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ M₂ : ℝ, ∀ x : ℝ, |deriv (deriv (ψ N)) x| ≤ M₂ := (hψ.2.1 N hN).2.2.1

/-- Every `ψ N` (`N ≥ 1`) satisfies `|ψ N x| ≤ 2 * N ^ δ`. -/
theorem abs_le (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |ψ N x| ≤ 2 * (N : ℝ) ^ δ := (hψ.2.1 N hN).2.2.2.1 x

/-- Every `ψ N` (`N ≥ 1`) agrees with the identity on `[-N^δ, N^δ]`. -/
theorem eq_self_of_abs_le (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : |x| ≤ (N : ℝ) ^ δ) : ψ N x = x := (hψ.2.1 N hN).2.2.2.2.1 x hx

/-- Every `ψ N` (`N ≥ 1`) satisfies `|deriv (ψ N) x| ≤ 1`. -/
theorem abs_deriv_le_one (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |deriv (ψ N) x| ≤ 1 := (hψ.2.1 N hN).2.2.2.2.2 x

/-- Every `ψ N` (`N ≥ 1`) has nonnegative derivative everywhere. -/
theorem deriv_nonneg (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    0 ≤ deriv (ψ N) x := (hψ.monotone hN).deriv_nonneg

/-- Every `ψ N` (`N ≥ 1`) fixes `0`. -/
theorem map_zero (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) : ψ N 0 = 0 :=
  hψ.eq_self_of_abs_le hN (by rw [abs_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg N) δ)

/-- Every `ψ N` (`N ≥ 1`) is `1`-Lipschitz. -/
theorem lipschitzWith (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) :
    LipschitzWith 1 (ψ N) := by
  refine lipschitzWith_of_nnNorm_deriv_le ((hψ.contDiff hN).differentiable (by norm_num)) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
  exact hψ.abs_deriv_le_one hN x

/-- Every `ψ N` (`N ≥ 1`) satisfies `|ψ N x| ≤ |x|` for all `x : ℝ`. -/
theorem abs_le_abs (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |ψ N x| ≤ |x| := by
  simpa only [hψ.map_zero hN, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero] using
    (hψ.lipschitzWith hN).dist_le_mul x 0

/-- For `N ≥ 1` and `x ≥ 0`, `0 ≤ ψ N x ≤ x`. -/
theorem nonneg_and_le_of_nonneg (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ψ N x ∧ ψ N x ≤ x := by
  have h0 : 0 ≤ ψ N x := by rw [← hψ.map_zero hN]; exact hψ.monotone hN hx
  have ha := hψ.abs_le_abs hN x; rw [abs_of_nonneg h0, abs_of_nonneg hx] at ha; exact ⟨h0, ha⟩

/-- For `N ≥ 1` and `x ≤ 0`, `x ≤ ψ N x ≤ 0`. -/
theorem le_and_nonpos_of_nonpos (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : x ≤ 0) : x ≤ ψ N x ∧ ψ N x ≤ 0 := by
  have h0 : ψ N x ≤ 0 := by rw [← hψ.map_zero hN]; exact hψ.monotone hN hx
  have ha := hψ.abs_le_abs hN x; rw [abs_of_nonpos h0, abs_of_nonpos hx] at ha
  exact ⟨by linarith, h0⟩

/-- Every `ψ N` (`N ≥ 1`) satisfies `|ψ N x - x| ≤ |x|` everywhere. -/
theorem abs_sub_le_abs (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |ψ N x - x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨_, hle⟩ := hψ.nonneg_and_le_of_nonneg hN hx
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg hx]; linarith
  · obtain ⟨hge, _⟩ := hψ.le_and_nonpos_of_nonpos hN hx
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonpos hx]; linarith

/-- Sharp symmetric tail inequality: `|ψ N x - x| ≤ |x| * 1_{|y| ≥ N^δ}(x)`. -/
theorem abs_sub_le_indicator (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |ψ N x - x| ≤ |x| * Set.indicator {y : ℝ | (N : ℝ) ^ δ ≤ |y|} 1 x := by
  by_cases hx : (N : ℝ) ^ δ ≤ |x|
  · have hmem : x ∈ {y : ℝ | (N : ℝ) ^ δ ≤ |y|} := hx
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]; exact hψ.abs_sub_le_abs hN x
  · have hnot : x ∉ {y : ℝ | (N : ℝ) ^ δ ≤ |y|} := hx
    rw [Set.indicator_of_notMem hnot, mul_zero, hψ.eq_self_of_abs_le hN (not_le.mp hx).le,
      sub_self, abs_zero]

/-- Pointwise bound on the clipping product: `|truncProduct ψ N x| ≤ 2 * N^δ`. -/
theorem abs_truncProduct_le (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |truncProduct ψ N x| ≤ 2 * (N : ℝ) ^ δ := by
  rw [truncProduct_def, abs_mul]
  exact ((mul_le_mul_of_nonneg_left (hψ.abs_deriv_le_one hN x) (abs_nonneg _)).trans_eq
    (mul_one _)).trans (hψ.abs_le hN x)

/-- On the interior `|x| < N^δ`, `deriv (ψ N) x = 1`. -/
theorem deriv_eq_one_of_abs_lt (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : |x| < (N : ℝ) ^ δ) : deriv (ψ N) x = 1 := by
  have hev : ψ N =ᶠ[𝓝 x] (fun y : ℝ ↦ y) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact hψ.eq_self_of_abs_le hN hy.le
  rw [hev.deriv_eq, deriv_id'']

/-- On `[-N^δ, N^δ]`, `deriv (ψ N) x = 1` (by continuity of `deriv (ψ N)`). -/
theorem deriv_eq_one_of_abs_le (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : |x| ≤ (N : ℝ) ^ δ) : deriv (ψ N) x = 1 := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact hψ.deriv_eq_one_of_abs_lt hN hlt
  · have hcont : Continuous (deriv (ψ N)) := (hψ.contDiff hN).continuous_deriv (by norm_num)
    have hseq : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * x) atTop (𝓝 x) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using h1.mul_const x
    have hval : (deriv (ψ N) ∘ fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * x) = fun _ ↦ (1 : ℝ) := by
      funext n; refine hψ.deriv_eq_one_of_abs_lt hN ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ((n : ℝ) + 2)⁻¹), heq]
      nlinarith [inv_pos.mpr hpos, Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) δ]
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hseq) (hval ▸ tendsto_const_nhds)

/-- On `[-N^δ, N^δ]`, `truncProduct ψ N x = x`. -/
theorem truncProduct_eq_self_of_abs_le (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : |x| ≤ (N : ℝ) ^ δ) : truncProduct ψ N x = x := by
  rw [truncProduct_def, hψ.eq_self_of_abs_le hN hx, hψ.deriv_eq_one_of_abs_le hN hx, mul_one]

/-- Sharp symmetric tail inequality: `|truncProduct ψ N x - x| ≤ |x| * 1_{|y| ≥ N^δ}(x)`. -/
theorem abs_truncProduct_sub_le_indicator (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ} (hN : 1 ≤ N)
    (x : ℝ) :
    |truncProduct ψ N x - x| ≤ |x| * Set.indicator {y : ℝ | (N : ℝ) ^ δ ≤ |y|} 1 x := by
  by_cases hx : (N : ℝ) ^ δ ≤ |x|
  · have hmem : x ∈ {y : ℝ | (N : ℝ) ^ δ ≤ |y|} := hx
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, truncProduct_def]
    have hd0 : 0 ≤ deriv (ψ N) x := hψ.deriv_nonneg hN x
    have hd1 : deriv (ψ N) x ≤ 1 := (_root_.abs_le.mp (hψ.abs_deriv_le_one hN x)).2
    rcases le_total 0 x with hx0 | hx0
    · obtain ⟨h0, hle⟩ := hψ.nonneg_and_le_of_nonneg hN hx0
      have hprod0 : 0 ≤ ψ N x * deriv (ψ N) x := mul_nonneg h0 hd0
      have hprod_le : ψ N x * deriv (ψ N) x ≤ x := (mul_le_of_le_one_right h0 hd1).trans hle
      rw [abs_of_nonpos (sub_nonpos.mpr hprod_le), abs_of_nonneg hx0]; linarith
    · obtain ⟨hge, h0⟩ := hψ.le_and_nonpos_of_nonpos hN hx0
      have hprod0 : ψ N x * deriv (ψ N) x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hd0
      have hprod_ge : x ≤ ψ N x * deriv (ψ N) x := by nlinarith
      rw [abs_of_nonneg (sub_nonneg.mpr hprod_ge), abs_of_nonpos hx0]; linarith
  · have hnot : x ∉ {y : ℝ | (N : ℝ) ^ δ ≤ |y|} := hx
    rw [Set.indicator_of_notMem hnot, mul_zero,
      hψ.truncProduct_eq_self_of_abs_le hN (not_le.mp hx).le, sub_self, abs_zero]

/-- Factor-`2` symmetric tail inequality:
`|truncProduct ψ N x - x| ≤ 2 * |x| * 1_{|y| ≥ N^δ}(x)`. -/
theorem abs_truncProduct_sub_le_two_indicator (hψ : IsSmoothTruncationFamily δ ψ) {N : ℕ}
    (hN : 1 ≤ N) (x : ℝ) :
    |truncProduct ψ N x - x| ≤ 2 * |x| * Set.indicator {y : ℝ | (N : ℝ) ^ δ ≤ |y|} 1 x := by
  have h1 := hψ.abs_truncProduct_sub_le_indicator hN x
  have hnn : 0 ≤ |x| * Set.indicator {y : ℝ | (N : ℝ) ^ δ ≤ |y|} 1 x :=
    mul_nonneg (abs_nonneg x) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  linarith

end IsSmoothTruncationFamily

/-! ### Concrete rescaled Gaussian-tail truncation and counterexamples -/

/-- Unit-scale Gaussian-tail weight: `1` for `|y| < 1` and `exp (-(|y| - 1)^2)` for `|y| ≥ 1`. -/
def unitGaussianTailWeight (y : ℝ) : ℝ :=
  if |y| < 1 then 1 else Real.exp (-(|y| - 1) ^ 2)

/-- Definitional equation for `ShallowNetwork.unitGaussianTailWeight`. -/
theorem unitGaussianTailWeight_def (y : ℝ) :
    unitGaussianTailWeight y = if |y| < 1 then 1 else Real.exp (-(|y| - 1) ^ 2) := by rfl

/-- Unit-scale Gaussian-tail truncation `ψ₁(x) = ∫_0^x unitGaussianTailWeight y dy`. -/
def unitGaussianTailTruncation (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, unitGaussianTailWeight y

/-- Definitional equation for `ShallowNetwork.unitGaussianTailTruncation`. -/
theorem unitGaussianTailTruncation_def (x : ℝ) :
    unitGaussianTailTruncation x = ∫ y in (0 : ℝ)..x, unitGaussianTailWeight y := by rfl

/-- Scale-invariant rescaling `x ↦ R * ψ₁ (x / R)` of a unit truncation `ψ₁`. -/
def scaledTruncation (R : ℝ) (ψ₁ : ℝ → ℝ) (x : ℝ) : ℝ := R * ψ₁ (x / R)

/-- Definitional equation for `ShallowNetwork.scaledTruncation`. -/
theorem scaledTruncation_def (R : ℝ) (ψ₁ : ℝ → ℝ) (x : ℝ) :
    scaledTruncation R ψ₁ x = R * ψ₁ (x / R) := by rfl

/-- Unscaled Gaussian-tail truncation family with cutoff `N^δ`. -/
def gaussianTailTruncation (N : ℕ) (δ : ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, if |y| < (N : ℝ) ^ δ then 1 else Real.exp (-(|y| - (N : ℝ) ^ δ) ^ 2)

/-- Definitional equation for `ShallowNetwork.gaussianTailTruncation`. -/
theorem gaussianTailTruncation_def (N : ℕ) (δ : ℝ) (x : ℝ) :
    gaussianTailTruncation N δ x =
      ∫ y in (0 : ℝ)..x,
        if |y| < (N : ℝ) ^ δ then 1 else Real.exp (-(|y| - (N : ℝ) ^ δ) ^ 2) := by rfl

private def tailDecayDeriv (R y : ℝ) : ℝ :=
  -2 * max 0 (|y| - R) * (if y < 0 then (-1 : ℝ) else 1) * Real.exp (-(max 0 (|y| - R)) ^ 2)

private lemma tailDecayWeight_eq_max (R y : ℝ) :
    (if |y| < R then (1 : ℝ) else Real.exp (-(|y| - R) ^ 2)) =
      Real.exp (-(max 0 (|y| - R)) ^ 2) := by
  split_ifs with h
  · rw [max_eq_left (by linarith : |y| - R ≤ 0)]; norm_num
  · rw [max_eq_right (by linarith : 0 ≤ |y| - R)]

private lemma continuous_tailDecayWeight (R : ℝ) :
    Continuous (fun y : ℝ ↦ if |y| < R then (1 : ℝ) else Real.exp (-(|y| - R) ^ 2)) := by
  simp_rw [tailDecayWeight_eq_max]
  exact Real.continuous_exp.comp
    (((continuous_const.max (continuous_abs.sub continuous_const)).pow 2).neg)

private lemma tailDecayWeight_pos (R y : ℝ) :
    0 < (if |y| < R then (1 : ℝ) else Real.exp (-(|y| - R) ^ 2)) := by split_ifs <;> positivity

private lemma tailDecayWeight_le_one (R y : ℝ) :
    (if |y| < R then (1 : ℝ) else Real.exp (-(|y| - R) ^ 2)) ≤ 1 := by
  split_ifs
  · exact le_rfl
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

private lemma hasDerivAt_tailDecayWeight {R : ℝ} (hR : 0 < R) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ if |t| < R then (1 : ℝ) else Real.exp (-(|t| - R) ^ 2))
      (tailDecayDeriv R y) y := by
  simp_rw [tailDecayWeight_eq_max R]
  by_cases hy_lt : |y| < R
  · have hev : (fun t : ℝ ↦ Real.exp (-(max 0 (|t| - R)) ^ 2)) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy_lt] with t ht
      rw [max_eq_left (by linarith : |t| - R ≤ 0)]; norm_num
    rw [show tailDecayDeriv R y = 0 by
      simp [tailDecayDeriv, max_eq_left (by linarith : |y| - R ≤ 0)]]
    exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hy_gt : R < |y|
    · rcases lt_or_gt_of_ne (show y ≠ 0 by rintro rfl; rw [abs_zero] at hy_gt; linarith) with
        hy_neg | hy_pos
      · have hev : (fun t : ℝ ↦ Real.exp (-(max 0 (|t| - R)) ^ 2)) =ᶠ[𝓝 y]
            fun t : ℝ ↦ Real.exp (-((-t) - R) ^ 2) := by
          filter_upwards [((isOpen_lt continuous_id continuous_const).inter
            (isOpen_lt continuous_const continuous_abs)).mem_nhds ⟨hy_neg, hy_gt⟩] with t ht
          have ht0 : t < 0 := ht.1; have htR : R < |t| := ht.2
          rw [abs_of_neg ht0] at htR ⊢; rw [max_eq_right (by linarith)]
        have hhd : HasDerivAt (fun t : ℝ ↦ Real.exp (-((-t) - R) ^ 2))
            (Real.exp (-((-y) - R) ^ 2) * (2 * ((-y) - R))) y :=
          ((((hasDerivAt_id y).neg.sub_const R).pow 2).neg.congr_deriv
            (by simp only [Pi.neg_apply, id_eq]; ring)).exp
        refine (hhd.congr_of_eventuallyEq hev).congr_deriv ?_
        simp only [tailDecayDeriv, abs_of_neg hy_neg,
          max_eq_right (by linarith [abs_of_neg hy_neg] : 0 ≤ -y - R), hy_neg, ↓reduceIte]; ring
      · have hev : (fun t : ℝ ↦ Real.exp (-(max 0 (|t| - R)) ^ 2)) =ᶠ[𝓝 y]
            fun t : ℝ ↦ Real.exp (-(t - R) ^ 2) := by
          filter_upwards [((isOpen_lt continuous_const continuous_id).inter
            (isOpen_lt continuous_const continuous_abs)).mem_nhds ⟨hy_pos, hy_gt⟩] with t ht
          have ht0 : 0 < t := ht.1; have htR : R < |t| := ht.2
          rw [abs_of_pos ht0] at htR ⊢; rw [max_eq_right (by linarith)]
        have hhd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - R) ^ 2))
            (Real.exp (-(y - R) ^ 2) * (-2 * (y - R))) y :=
          ((((hasDerivAt_id y).sub_const R).pow 2).neg.congr_deriv
            (by simp only [id_eq]; ring)).exp
        refine (hhd.congr_of_eventuallyEq hev).congr_deriv ?_
        simp only [tailDecayDeriv, abs_of_pos hy_pos,
          max_eq_right (by linarith [abs_of_pos hy_pos] : 0 ≤ y - R),
          not_lt.mpr hy_pos.le, ↓reduceIte]; ring
    · have hy_eq : |y| = R := le_antisymm (not_lt.mp hy_gt) (not_lt.mp hy_lt)
      rw [show tailDecayDeriv R y = 0 by simp [tailDecayDeriv, hy_eq],
        hasDerivAt_iff_tendsto_slope_zero]
      simp_rw [show Real.exp (-(max 0 (|y| - R)) ^ 2) = 1 by rw [hy_eq]; norm_num]
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t|) ?_ (by
        simpa [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hmax_le : max 0 (|y + t| - R) ≤ |t| :=
        max_le (abs_nonneg t) (by linarith [abs_add_le y t])
      have hexp_le : Real.exp (-(max 0 (|y + t| - R)) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      have hdiff : |Real.exp (-(max 0 (|y + t| - R)) ^ 2) - 1| ≤ |t| ^ 2 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), neg_sub]
        nlinarith [Real.add_one_le_exp (-(max 0 (|y + t| - R)) ^ 2),
          le_max_left (0 : ℝ) (|y + t| - R), hmax_le]
      calc |t|⁻¹ * |Real.exp (-(max 0 (|y + t| - R)) ^ 2) - 1|
          ≤ |t|⁻¹ * |t| ^ 2 := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (abs_nonneg t))
        _ = |t| := by field_simp [abs_ne_zero.mpr ht]

private lemma continuous_tailDecayDeriv {R : ℝ} (hR : 0 < R) : Continuous (tailDecayDeriv R) := by
  have hcbase : Continuous (fun t : ℝ ↦ max 0 (|t| - R) * Real.exp (-(max 0 (|t| - R)) ^ 2)) :=
    (continuous_const.max (continuous_abs.sub continuous_const)).mul
      (Real.continuous_exp.comp (((continuous_const.max (continuous_abs.sub continuous_const)).pow
        2).neg))
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  by_cases hy0 : y = 0
  · subst hy0
    have hev : tailDecayDeriv R =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hR)] with
        t ht
      simp [tailDecayDeriv, max_eq_left (by linarith : |t| - R ≤ 0)]
    exact continuousAt_const.congr hev.symm
  · rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
    · have hev : tailDecayDeriv R =ᶠ[𝓝 y]
          fun t : ℝ ↦ 2 * (max 0 (|t| - R) * Real.exp (-(max 0 (|t| - R)) ^ 2)) := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hy_neg] with t ht
        have ht' : t < 0 := ht; simp only [tailDecayDeriv, ht', ↓reduceIte]; ring
      exact (continuous_const.mul hcbase).continuousAt.congr hev.symm
    · have hev : tailDecayDeriv R =ᶠ[𝓝 y]
          fun t : ℝ ↦ -2 * (max 0 (|t| - R) * Real.exp (-(max 0 (|t| - R)) ^ 2)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hy_pos] with t ht
        have ht' : ¬ t < 0 := not_lt.mpr (le_of_lt ht)
        simp only [tailDecayDeriv, ht', ↓reduceIte]; ring
      exact (continuous_const.mul hcbase).continuousAt.congr hev.symm

private lemma abs_tailDecayDeriv_le (R y : ℝ) : |tailDecayDeriv R y| ≤ 2 := by
  unfold tailDecayDeriv
  set u : ℝ := max 0 (|y| - R)
  have hu : 0 ≤ u := le_max_left 0 _
  have hsgn : |if y < 0 then (-1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
  have hexp : u * Real.exp (-u ^ 2) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (u ^ 2)]
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hu, hsgn, mul_one, abs_of_pos (Real.exp_pos _)]
  nlinarith

private lemma hasDerivAt_unitGaussianTailTruncation (x : ℝ) :
    HasDerivAt unitGaussianTailTruncation (unitGaussianTailWeight x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_tailDecayWeight 1).intervalIntegrable 0 x)
    ((continuous_tailDecayWeight 1).stronglyMeasurableAtFilter volume (𝓝 x))
    (continuous_tailDecayWeight 1).continuousAt

private lemma contDiff_unitGaussianTailTruncation : ContDiff ℝ 2 unitGaussianTailTruncation := by
  change ContDiff ℝ ((1 : ℕ) + 1) unitGaussianTailTruncation
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_unitGaussianTailTruncation x).differentiableAt, by simp, ?_⟩
  rw [show deriv unitGaussianTailTruncation = unitGaussianTailWeight from
    funext fun x ↦ (hasDerivAt_unitGaussianTailTruncation x).deriv]
  change ContDiff ℝ ((0 : ℕ) + 1) unitGaussianTailWeight
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_tailDecayWeight zero_lt_one x).differentiableAt, by simp, ?_⟩
  rw [show deriv unitGaussianTailWeight = tailDecayDeriv 1 from
    funext fun x ↦ (hasDerivAt_tailDecayWeight zero_lt_one x).deriv]
  exact contDiff_zero.mpr (continuous_tailDecayDeriv zero_lt_one)

private lemma abs_unitGaussianTailTruncation_le_two (x : ℝ) :
    |unitGaussianTailTruncation x| ≤ 2 := by
  have hcont : Continuous unitGaussianTailWeight := continuous_tailDecayWeight 1
  have hpos : ∀ y, 0 ≤ unitGaussianTailWeight y := fun y ↦ (tailDecayWeight_pos 1 y).le
  have hbound : ∀ u : ℝ, 0 ≤ u → ∫ y in (0 : ℝ)..u, unitGaussianTailWeight y ≤ 2 := fun u hu ↦ by
    rcases le_or_gt u 1 with hu1 | hu1
    · calc ∫ y in (0 : ℝ)..u, unitGaussianTailWeight y
          ≤ ∫ _ in (0 : ℝ)..u, (1 : ℝ) := intervalIntegral.integral_mono_on hu
            (hcont.intervalIntegrable 0 u) intervalIntegrable_const
            (fun y _ ↦ tailDecayWeight_le_one 1 y)
        _ = u := by simp
        _ ≤ 2 := by linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 u)]
      have hfirst : ∫ y in (0 : ℝ)..1, unitGaussianTailWeight y ≤ 1 := by
        calc ∫ y in (0 : ℝ)..1, unitGaussianTailWeight y
            ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on zero_le_one
              (hcont.intervalIntegrable 0 1) intervalIntegrable_const
              (fun y _ ↦ tailDecayWeight_le_one 1 y)
          _ = 1 := by simp
      have htail : ∫ y in (1 : ℝ)..u, unitGaussianTailWeight y ≤ 1 := by
        have heq : ∫ y in (1 : ℝ)..u, unitGaussianTailWeight y =
            ∫ y in (1 : ℝ)..u, Real.exp (-(y - 1) ^ 2) :=
          intervalIntegral.integral_congr fun y hy ↦ by
            rw [Set.uIcc_of_le hu1.le] at hy
            simp [unitGaussianTailWeight, abs_of_nonneg (by linarith [hy.1] : 0 ≤ y),
              not_lt.mpr hy.1]
        rw [heq, intervalIntegral.integral_comp_sub_right (fun t ↦ Real.exp (-t ^ 2)) 1,
          sub_self, intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ u - 1)]
        have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
          simpa using (integrable_exp_neg_mul_sq zero_lt_one).integrableOn (s := Set.Ioi (0 : ℝ))
        have hle_Ioi : ∫ t in Set.Ioc (0 : ℝ) (u - 1), Real.exp (-t ^ 2) ≤
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) :=
          setIntegral_mono_set hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            (Eventually.of_forall Set.Ioc_subset_Ioi_self)
        have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = √Real.pi / 2 := by
          simpa using integral_gaussian_Ioi (1 : ℝ)
        have hsqrt : √Real.pi ≤ 2 := by
          simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using Real.sqrt_le_sqrt Real.pi_le_four
        exact hle_Ioi.trans (hgauss ▸ by linarith)
      linarith
  rcases le_total 0 x with hx | hx
  · rw [unitGaussianTailTruncation_def,
      abs_of_nonneg (intervalIntegral.integral_nonneg hx fun y _ ↦ hpos y)]
    exact hbound x hx
  · have hodd : unitGaussianTailTruncation x = -unitGaussianTailTruncation (-x) := by
      rw [unitGaussianTailTruncation_def, unitGaussianTailTruncation_def]
      have hsub :=
        intervalIntegral.integral_comp_neg (f := unitGaussianTailWeight) (a := 0) (b := x)
      rw [neg_zero] at hsub
      have hcongr : ∫ y in (0 : ℝ)..x, unitGaussianTailWeight (-y) =
          ∫ y in (0 : ℝ)..x, unitGaussianTailWeight y :=
        intervalIntegral.integral_congr fun y _ ↦ by simp [unitGaussianTailWeight]
      rw [← hcongr, hsub, intervalIntegral.integral_symm]
    rw [hodd, abs_neg, unitGaussianTailTruncation_def,
      abs_of_nonneg (intervalIntegral.integral_nonneg (neg_nonneg.mpr hx) fun y _ ↦ hpos y)]
    exact hbound (-x) (neg_nonneg.mpr hx)

/-- **Existence of smooth truncation families for every `δ > 0`.** The rescaled Gaussian-tail
family `ψ_N(x) = N^δ * unitGaussianTailTruncation (x / N^δ)` satisfies `IsSmoothTruncationFamily δ`
for every `δ > 0`, with uniform Lipschitz constant `5` for `truncProduct ψ N`. -/
theorem isSmoothTruncationFamily_scaledUnitGaussianTail {δ : ℝ} (hδ : 0 < δ) :
    IsSmoothTruncationFamily δ
      (fun N ↦ scaledTruncation ((N : ℝ) ^ δ) unitGaussianTailTruncation) := by
  have hderiv1 : ∀ {R : ℝ}, 0 < R → ∀ x : ℝ,
      HasDerivAt (scaledTruncation R unitGaussianTailTruncation)
        (unitGaussianTailWeight (x / R)) x := fun {R} hR x ↦ by
    have hcomp := (hasDerivAt_unitGaussianTailTruncation (x / R)).comp x
      ((hasDerivAt_id x).div_const R)
    exact (hcomp.const_mul R).congr_deriv (by field_simp [hR.ne'])
  have hderivw : ∀ {R : ℝ}, 0 < R → ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ unitGaussianTailWeight (t / R))
        (R⁻¹ * tailDecayDeriv 1 (x / R)) x := fun {R} hR x ↦ by
    have hcomp := (hasDerivAt_tailDecayWeight zero_lt_one (x / R)).comp x
      ((hasDerivAt_id x).div_const R)
    exact hcomp.congr_deriv (by ring)
  refine ⟨hδ, fun N hN ↦ ?_, 5, fun N hN ↦ ?_⟩
  · have hR : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) δ
    have hderiv1_eq : deriv (scaledTruncation ((N : ℝ) ^ δ) unitGaussianTailTruncation) =
        fun x ↦ unitGaussianTailWeight (x / (N : ℝ) ^ δ) := funext fun x ↦ (hderiv1 hR x).deriv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact contDiff_const.mul
        (contDiff_unitGaussianTailTruncation.comp (contDiff_id.div_const _))
    · refine monotone_of_deriv_nonneg (fun x ↦ (hderiv1 hR x).differentiableAt) fun x ↦ ?_
      rw [hderiv1_eq]; exact (tailDecayWeight_pos 1 _).le
    · refine ⟨2 / (N : ℝ) ^ δ, fun x ↦ ?_⟩
      change |deriv (deriv (scaledTruncation ((N : ℝ) ^ δ) unitGaussianTailTruncation)) x| ≤ _
      rw [hderiv1_eq, (hderivw hR x).deriv, abs_mul, abs_inv, abs_of_pos hR, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_tailDecayDeriv_le 1 _) hR.le
    · intro x
      change |(N : ℝ) ^ δ * unitGaussianTailTruncation (x / (N : ℝ) ^ δ)| ≤ 2 * (N : ℝ) ^ δ
      rw [abs_mul, abs_of_pos hR, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_unitGaussianTailTruncation_le_two _) hR.le
    · intro x hx
      change (N : ℝ) ^ δ * unitGaussianTailTruncation (x / (N : ℝ) ^ δ) = x
      rw [unitGaussianTailTruncation_def]
      have hx' : |x / (N : ℝ) ^ δ| ≤ 1 := by
        rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hx
      have hne_ae : ∀ᵐ y : ℝ ∂volume, y ≠ 1 ∧ y ≠ -1 := by
        rw [ae_iff]
        refine measure_mono_null (fun y hy ↦ ?_)
          ((Set.toFinite ({1, -1} : Set ℝ)).measure_zero volume)
        by_contra hnot; exact hy ⟨fun h ↦ hnot (by simp [h]), fun h ↦ hnot (by simp [h])⟩
      have hint : ∫ y in (0 : ℝ)..(x / (N : ℝ) ^ δ), unitGaussianTailWeight y =
          ∫ _ in (0 : ℝ)..(x / (N : ℝ) ^ δ), (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne_ae] with y ⟨hy1, hym1⟩ hmem
        have hyle : |y| ≤ 1 := by
          rcases le_total 0 (x / (N : ℝ) ^ δ) with h0 | h0
          · rw [Set.uIoc_of_le h0] at hmem; rw [abs_of_pos hmem.1]
            exact hmem.2.trans (by rwa [abs_of_nonneg h0] at hx')
          · rw [Set.uIoc_of_ge h0] at hmem; rw [abs_of_nonpos hmem.2]
            linarith [(_root_.abs_le.mp hx').1, hmem.1]
        have hylt : |y| < 1 := lt_of_le_of_ne hyle fun heq ↦ by
          rcases (abs_eq (zero_le_one' ℝ)).mp heq with rfl | rfl <;> contradiction
        simp [unitGaussianTailWeight, hylt]
      rw [hint]; simp [mul_div_cancel₀ _ hR.ne']
    · intro x
      change |deriv (scaledTruncation ((N : ℝ) ^ δ) unitGaussianTailTruncation) x| ≤ 1
      rw [hderiv1_eq]; dsimp only
      rw [unitGaussianTailWeight_def, abs_of_pos (tailDecayWeight_pos 1 _)]
      exact tailDecayWeight_le_one 1 _
  · have hR : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) δ
    have hderiv1_eq : deriv (scaledTruncation ((N : ℝ) ^ δ) unitGaussianTailTruncation) =
        fun x ↦ unitGaussianTailWeight (x / (N : ℝ) ^ δ) := funext fun x ↦ (hderiv1 hR x).deriv
    have hF_deriv : ∀ x : ℝ,
        HasDerivAt (truncProduct (fun M ↦ scaledTruncation ((M : ℝ) ^ δ)
            unitGaussianTailTruncation) N)
          ((unitGaussianTailWeight (x / (N : ℝ) ^ δ)) ^ 2 +
            unitGaussianTailTruncation (x / (N : ℝ) ^ δ) *
              tailDecayDeriv 1 (x / (N : ℝ) ^ δ)) x := fun x ↦ by
      have hprod_eq : truncProduct (fun M ↦ scaledTruncation ((M : ℝ) ^ δ)
            unitGaussianTailTruncation) N =
          fun t ↦ scaledTruncation ((N : ℝ) ^ δ) unitGaussianTailTruncation t *
            unitGaussianTailWeight (t / (N : ℝ) ^ δ) := funext fun t ↦ by
        rw [truncProduct_def, hderiv1_eq]
      rw [hprod_eq]
      exact ((hderiv1 hR x).mul (hderivw hR x)).congr_deriv (by
        rw [scaledTruncation_def]; field_simp [hR.ne'])
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hF_deriv x).differentiableAt) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hF_deriv x).deriv]
    have hw1 : |unitGaussianTailWeight (x / (N : ℝ) ^ δ)| ≤ 1 := by
      rw [unitGaussianTailWeight_def, abs_of_pos (tailDecayWeight_pos 1 _)]
      exact tailDecayWeight_le_one 1 _
    have hsq : |(unitGaussianTailWeight (x / (N : ℝ) ^ δ)) ^ 2| ≤ 1 := by
      rw [abs_pow]; nlinarith [abs_nonneg (unitGaussianTailWeight (x / (N : ℝ) ^ δ))]
    have h2 : |unitGaussianTailTruncation (x / (N : ℝ) ^ δ) *
        tailDecayDeriv 1 (x / (N : ℝ) ^ δ)| ≤ 4 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_unitGaussianTailTruncation_le_two _) (abs_tailDecayDeriv_le 1 _)
        (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (abs_add_le _ _).trans (by push_cast; linarith)

/-- Negative witness: the constant identity family `fun _ x ↦ x` is not a smooth truncation family
for any `δ : ℝ`. -/
theorem not_isSmoothTruncationFamily_id (δ : ℝ) :
    ¬ IsSmoothTruncationFamily δ (fun _ x ↦ x) := by
  intro h
  have hb := h.abs_le (N := 1) le_rfl 3
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hb; norm_num at hb

/-- **Counterexample to uniform Lipschitzness of the unscaled Gaussian-tail clipping product.**
For every `δ > 0`, `truncProduct (fun N ↦ gaussianTailTruncation N δ)` admits NO uniform
Lipschitz constant across `N ≥ 1`: at `x = N^δ + 1`, its derivative satisfies
`F_N'(N^δ + 1) ≤ 1 - 2 e^{-1} N^δ → -∞` as `N → ∞`. -/
theorem not_uniform_lipschitzWith_truncProduct_gaussianTail {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ L : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      LipschitzWith L (truncProduct (fun M ↦ gaussianTailTruncation M δ) N) := by
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((((L : ℝ) + 2) * Real.exp 1) ^ (1 / δ))
  have hbase : 0 < ((L : ℝ) + 2) * Real.exp 1 := mul_pos (by positivity) (Real.exp_pos 1)
  have hN1 : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    subst hN0; linarith [Real.rpow_pos_of_pos hbase (1 / δ), Nat.cast_zero (R := ℝ)]
  have hR_large : ((L : ℝ) + 2) * Real.exp 1 < (N : ℝ) ^ δ := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase.le _) hN hδ
    rwa [← Real.rpow_mul hbase.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  set R : ℝ := (N : ℝ) ^ δ
  have hR : 0 < R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) δ
  let ξ : ℝ → ℝ := fun y ↦ if |y| < R then 1 else Real.exp (-(|y| - R) ^ 2)
  have hderiv1 : ∀ x : ℝ, HasDerivAt (gaussianTailTruncation N δ) (ξ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_tailDecayWeight R).intervalIntegrable 0 x)
      ((continuous_tailDecayWeight R).stronglyMeasurableAtFilter volume (𝓝 x))
      (continuous_tailDecayWeight R).continuousAt
  have hF_deriv : HasDerivAt (truncProduct (fun M ↦ gaussianTailTruncation M δ) N)
      (ξ (R + 1) ^ 2 + gaussianTailTruncation N δ (R + 1) * tailDecayDeriv R (R + 1)) (R + 1) := by
    have heq : truncProduct (fun M ↦ gaussianTailTruncation M δ) N =
        fun t ↦ gaussianTailTruncation N δ t * ξ t := funext fun t ↦ by
      rw [truncProduct_def, (hderiv1 t).deriv]
    rw [heq]; exact ((hderiv1 _).mul (hasDerivAt_tailDecayWeight hR _)).congr_deriv (by ring)
  have hnorm_le : ‖deriv (truncProduct (fun M ↦ gaussianTailTruncation M δ) N) (R + 1)‖ ≤ L :=
    norm_deriv_le_of_lipschitz (hL N hN1)
  rw [hF_deriv.deriv, Real.norm_eq_abs] at hnorm_le
  have hpsi_ge : R ≤ gaussianTailTruncation N δ (R + 1) := by
    rw [gaussianTailTruncation_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_tailDecayWeight R).intervalIntegrable 0 R)
        ((continuous_tailDecayWeight R).intervalIntegrable R (R + 1))]
    have h0R : ∫ y in (0 : ℝ)..R, ξ y = R := by
      have hint : ∫ y in (0 : ℝ)..R, ξ y = ∫ _ in (0 : ℝ)..R, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ y ≠ R} = 0)] with y hy hmem
        rw [Set.uIoc_of_le hR.le] at hmem
        simp [ξ, abs_of_pos hmem.1, lt_of_le_of_ne hmem.2 hy]
      rw [hint]; simp
    have hR1 : 0 ≤ ∫ y in R..(R + 1), ξ y :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ (tailDecayWeight_pos R y).le
    linarith
  have hR1_pos : 0 < R + 1 := by linarith
  have hξ_val : ξ (R + 1) = Real.exp (-1) := by simp [ξ, abs_of_pos hR1_pos]
  have htd_val : tailDecayDeriv R (R + 1) = -2 * Real.exp (-1) := by
    simp [tailDecayDeriv, abs_of_pos hR1_pos, not_lt.mpr hR1_pos.le]
  have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hval_neg : ξ (R + 1) ^ 2 + gaussianTailTruncation N δ (R + 1) * tailDecayDeriv R (R + 1) ≤
      1 - 2 * R * Real.exp (-1) := by
    rw [hξ_val, htd_val]; nlinarith [Real.exp_pos (-1)]
  have hlarge : (L : ℝ) + 2 < R * Real.exp (-1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos 1)]; exact hR_large
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := NNReal.coe_nonneg L
  rw [abs_of_neg (by linarith : ξ (R + 1) ^ 2 +
    gaussianTailTruncation N δ (R + 1) * tailDecayDeriv R (R + 1) < 0)] at hnorm_le
  linarith

end SmoothTruncation

/-! ### Shallow Neural Tangent Kernels: definitions, gradient identity, and PSD -/

section NTKKernels

variable {d N : ℕ}

/-- Single-neuron Neural Tangent Kernel atom on `EuclideanSpace ℝ (Fin d)`. -/
def ntkAtom (σ : ℝ → ℝ) (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ (⟪w, x⟫_ℝ + b) * σ (⟪w, y⟫_ℝ + b) +
    c ^ 2 * deriv σ (⟪w, x⟫_ℝ + b) * deriv σ (⟪w, y⟫_ℝ + b) * (⟪x, y⟫_ℝ + 1)

/-- Definitional equation for `ShallowNetwork.ntkAtom`. -/
theorem ntkAtom_def (σ : ℝ → ℝ) (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ntkAtom σ c w b x y =
      σ (⟪w, x⟫_ℝ + b) * σ (⟪w, y⟫_ℝ + b) +
        c ^ 2 * deriv σ (⟪w, x⟫_ℝ + b) * deriv σ (⟪w, y⟫_ℝ + b) * (⟪x, y⟫_ℝ + 1) := by rfl

/-- Symmetry of the single-neuron NTK atom in `(x, y)`. -/
theorem ntkAtom_symm (σ : ℝ → ℝ) (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ntkAtom σ c w b x y = ntkAtom σ c w b y x := by
  rw [ntkAtom_def, ntkAtom_def, real_inner_comm x y]; ring

/-- **Exact parameter-gradient inner-product identity.** For differentiable `σ`, the inner product
of `(c, w, b)`-gradients of `c * σ (⟪w, x⟫_ℝ + b)` at `x, y` equals `ntkAtom σ c w b x y`. -/
theorem ntkAtom_eq_param_grad_inner {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    deriv (fun c' ↦ c' * σ (⟪w, x⟫_ℝ + b)) c * deriv (fun c' ↦ c' * σ (⟪w, y⟫_ℝ + b)) c +
      ⟪gradient (fun w' ↦ c * σ (⟪w', x⟫_ℝ + b)) w,
        gradient (fun w' ↦ c * σ (⟪w', y⟫_ℝ + b)) w⟫_ℝ +
      deriv (fun b' ↦ c * σ (⟪w, x⟫_ℝ + b')) b * deriv (fun b' ↦ c * σ (⟪w, y⟫_ℝ + b')) b =
      ntkAtom σ c w b x y := by
  have hc (z : EuclideanSpace ℝ (Fin d)) :
      deriv (fun c' ↦ c' * σ (⟪w, z⟫_ℝ + b)) c = σ (⟪w, z⟫_ℝ + b) := by simp
  have hb (z : EuclideanSpace ℝ (Fin d)) :
      deriv (fun b' ↦ c * σ (⟪w, z⟫_ℝ + b')) b = c * deriv σ (⟪w, z⟫_ℝ + b) := by
    have h1 : HasDerivAt (fun b' ↦ ⟪w, z⟫_ℝ + b') 1 b := (hasDerivAt_id b).const_add _
    simpa using (((hσ (⟪w, z⟫_ℝ + b)).hasDerivAt.comp b h1).const_mul c).deriv
  have hw (z : EuclideanSpace ℝ (Fin d)) :
      gradient (fun w' ↦ c * σ (⟪w', z⟫_ℝ + b)) w = (c * deriv σ (⟪w, z⟫_ℝ + b)) • z := by
    have hlin : HasFDerivAt (fun w' ↦ ⟪w', z⟫_ℝ + b) (innerSL ℝ z) w := by
      have heq : (fun w' : EuclideanSpace ℝ (Fin d) ↦ ⟪w', z⟫_ℝ + b) =
          fun w' ↦ innerSL ℝ z w' + b := funext fun w' ↦ by
        rw [innerSL_apply_apply, real_inner_comm]
      rw [heq]; exact (innerSL ℝ z).hasFDerivAt.add_const b
    have hcomp : HasFDerivAt (fun w' ↦ c * σ (⟪w', z⟫_ℝ + b))
        ((c * deriv σ (⟪w, z⟫_ℝ + b)) • innerSL ℝ z) w := by
      simpa [smul_smul] using ((hσ (⟪w, z⟫_ℝ + b)).hasDerivAt.comp_hasFDerivAt w hlin).const_mul c
    have hgrad : HasGradientAt (fun w' ↦ c * σ (⟪w', z⟫_ℝ + b))
        ((c * deriv σ (⟪w, z⟫_ℝ + b)) • z) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hcomp using 1
      ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    exact hgrad.gradient
  rw [hc x, hc y, hb x, hb y, hw x, hw y, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ntkAtom_def]; ring

/-- Quadratic-form nonnegativity for `ntkAtom`. -/
theorem quadForm_ntkAtom_nonneg (σ : ℝ → ℝ) (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) (α : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, α i * α j * ntkAtom σ c w b (xs i) (xs j) := by
  let a : Fin n → ℝ := fun i ↦ α i * σ (⟪w, xs i⟫_ℝ + b)
  let g : Fin n → ℝ := fun i ↦ α i * (c * deriv σ (⟪w, xs i⟫_ℝ + b))
  have hnorm : ‖∑ i : Fin n, g i • xs i‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, g i * g j * ⟪xs i, xs j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have h1 : (∑ i : Fin n, ∑ j : Fin n, α i * α j * ntkAtom σ c w b (xs i) (xs j)) =
      (∑ i : Fin n, a i) ^ 2 + ‖∑ i : Fin n, g i • xs i‖ ^ 2 + (∑ i : Fin n, g i) ^ 2 := by
    rw [hnorm, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [ntkAtom_def, a, g]; ring
  rw [h1]; positivity

private lemma posSemidef_of_symm_and_fin_quadForm {K : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} (hsymm : ∀ x y, K x y = K y x)
    (hquad : ∀ {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) (α : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, α i * α j * K (xs i) (xs j)) :
    Matrix.PosSemidef K := by
  refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr
    ⟨fun x y ↦ by simpa using hsymm x y, fun {ι} _ v α ↦ ?_⟩
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine (hquad (v ∘ e) (α ∘ e)).trans_eq ?_
  rw [← e.sum_comp (fun i ↦ ∑ j : ι, star (α i) * K (v i) (v j) * α j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e.sum_comp (fun j ↦ star (α (e i)) * K (v (e i)) (v j) * α j)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Function.comp_apply, star_trivial]; ring

/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `ntkAtom σ c w b`. -/
theorem posSemidef_ntkAtom (σ : ℝ → ℝ) (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Matrix.PosSemidef (ntkAtom σ c w b) :=
  posSemidef_of_symm_and_fin_quadForm (ntkAtom_symm σ c w b) (quadForm_ntkAtom_nonneg σ c w b)

/-- Empirical width-`N` shallow Neural Tangent Kernel. -/
def empiricalNTK (σ : ℝ → ℝ) (P : Params d N) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ntkAtom σ (P.weights i) (P.dirs i) (P.biases i) x y

/-- Definitional equation for `ShallowNetwork.empiricalNTK`. -/
theorem empiricalNTK_def (σ : ℝ → ℝ) (P : Params d N) (x y : EuclideanSpace ℝ (Fin d)) :
    empiricalNTK σ P x y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ntkAtom σ (P.weights i) (P.dirs i) (P.biases i) x y := by rfl

@[simp, grind =] theorem empiricalNTK_zero_width (σ : ℝ → ℝ) (P : Params d 0)
    (x y : EuclideanSpace ℝ (Fin d)) : empiricalNTK σ P x y = 0 := by simp [empiricalNTK_def]

/-- Symmetry of `empiricalNTK` in `(x, y)`. -/
theorem empiricalNTK_symm (σ : ℝ → ℝ) (P : Params d N) (x y : EuclideanSpace ℝ (Fin d)) :
    empiricalNTK σ P x y = empiricalNTK σ P y x := by
  rw [empiricalNTK_def, empiricalNTK_def]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ ntkAtom_symm σ _ _ _ x y)

/-- Quadratic-form nonnegativity for `empiricalNTK`. -/
theorem quadForm_empiricalNTK_nonneg (σ : ℝ → ℝ) (P : Params d N)
    {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) (α : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, α i * α j * empiricalNTK σ P (xs i) (xs j) := by
  have heq : (∑ i : Fin n, ∑ j : Fin n, α i * α j * empiricalNTK σ P (xs i) (xs j)) =
      (N : ℝ)⁻¹ * ∑ k : Fin N, ∑ i : Fin n, ∑ j : Fin n,
        α i * α j * ntkAtom σ (P.weights k) (P.dirs k) (P.biases k) (xs i) (xs j) := by
    calc (∑ i : Fin n, ∑ j : Fin n, α i * α j * empiricalNTK σ P (xs i) (xs j))
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin N,
            (N : ℝ)⁻¹ * (α i * α j *
              ntkAtom σ (P.weights k) (P.dirs k) (P.biases k) (xs i) (xs j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [empiricalNTK_def, ← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : Fin n, ∑ k : Fin N, ∑ j : Fin n,
            (N : ℝ)⁻¹ * (α i * α j *
              ntkAtom σ (P.weights k) (P.dirs k) (P.biases k) (xs i) (xs j)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin N, ∑ i : Fin n, ∑ j : Fin n,
            (N : ℝ)⁻¹ * (α i * α j *
              ntkAtom σ (P.weights k) (P.dirs k) (P.biases k) (xs i) (xs j)) := Finset.sum_comm
      _ = _ := by simp_rw [← Finset.mul_sum]
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun k _ ↦ quadForm_ntkAtom_nonneg σ _ _ _ xs α)

/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `empiricalNTK σ P`. -/
theorem posSemidef_empiricalNTK (σ : ℝ → ℝ) (P : Params d N) :
    Matrix.PosSemidef (empiricalNTK σ P) :=
  posSemidef_of_symm_and_fin_quadForm (empiricalNTK_symm σ P) (quadForm_empiricalNTK_nonneg σ P)

/-- Population (infinite-width) shallow Neural Tangent Kernel under parameter law `ν`. -/
def populationNTK (σ : ℝ → ℝ) (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p, ntkAtom σ p.1 p.2.1 p.2.2 x y ∂ν

/-- Definitional equation for `ShallowNetwork.populationNTK`. -/
theorem populationNTK_def (σ : ℝ → ℝ) (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (x y : EuclideanSpace ℝ (Fin d)) :
    populationNTK σ ν x y = ∫ p, ntkAtom σ p.1 p.2.1 p.2.2 x y ∂ν := by rfl

/-- Symmetry of `populationNTK` in `(x, y)`. -/
theorem populationNTK_symm (σ : ℝ → ℝ) (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (x y : EuclideanSpace ℝ (Fin d)) :
    populationNTK σ ν x y = populationNTK σ ν y x := by
  rw [populationNTK_def, populationNTK_def]
  exact integral_congr_ae (.of_forall fun p ↦ ntkAtom_symm σ p.1 p.2.1 p.2.2 x y)

/-- Quadratic-form nonnegativity for `populationNTK` assuming integrability of the pointwise
NTK atoms at the evaluation nodes. -/
theorem quadForm_populationNTK_nonneg (σ : ℝ → ℝ) (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    {n : ℕ} (xs : Fin n → EuclideanSpace ℝ (Fin d)) (α : Fin n → ℝ)
    (hint : ∀ i j : Fin n, Integrable (fun p ↦ ntkAtom σ p.1 p.2.1 p.2.2 (xs i) (xs j)) ν) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, α i * α j * populationNTK σ ν (xs i) (xs j) := by
  have heq : (∑ i : Fin n, ∑ j : Fin n, α i * α j * populationNTK σ ν (xs i) (xs j)) =
      ∫ p, (∑ i : Fin n, ∑ j : Fin n,
        α i * α j * ntkAtom σ p.1 p.2.1 p.2.2 (xs i) (xs j)) ∂ν := by
    simp_rw [populationNTK_def, ← integral_const_mul]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _).symm
  rw [heq]; exact integral_nonneg fun p ↦ quadForm_ntkAtom_nonneg σ p.1 p.2.1 p.2.2 xs α

/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `populationNTK σ ν`. -/
theorem posSemidef_populationNTK (σ : ℝ → ℝ) (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (hint : ∀ x y : EuclideanSpace ℝ (Fin d),
      Integrable (fun p ↦ ntkAtom σ p.1 p.2.1 p.2.2 x y) ν) :
    Matrix.PosSemidef (populationNTK σ ν) :=
  posSemidef_of_symm_and_fin_quadForm (populationNTK_symm σ ν)
    fun xs α ↦ quadForm_populationNTK_nonneg σ ν xs α fun i j ↦ hint (xs i) (xs j)

/-- Boundary-weighted (congruence-weighted) kernel `weightedKernel η K x y = η x * η y * K x y`. -/
def weightedKernel {E : Type*} (η : E → ℝ) (K : E → E → ℝ) (x y : E) : ℝ :=
  η x * η y * K x y

/-- Definitional equation for `ShallowNetwork.weightedKernel`. -/
theorem weightedKernel_def {E : Type*} (η : E → ℝ) (K : E → E → ℝ) (x y : E) :
    weightedKernel η K x y = η x * η y * K x y := by rfl

/-- Symmetry of `weightedKernel η K` whenever `K` is symmetric. -/
theorem weightedKernel_symm {E : Type*} (η : E → ℝ) {K : E → E → ℝ}
    (hK : ∀ x y, K x y = K y x) (x y : E) :
    weightedKernel η K x y = weightedKernel η K y x := by
  rw [weightedKernel_def, weightedKernel_def, hK x y]; ring

/-- Quadratic-form nonnegativity for `weightedKernel η K`. -/
theorem quadForm_weightedKernel_nonneg {E : Type*} (η : E → ℝ) {K : E → E → ℝ}
    {n : ℕ} (xs : Fin n → E) (α : Fin n → ℝ)
    (hK : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (α i * η (xs i)) * (α j * η (xs j)) * K (xs i) (xs j)) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, α i * α j * weightedKernel η K (xs i) (xs j) :=
  hK.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [weightedKernel_def]; ring)

universe u

/-- Congruence weighting preserves `Matrix.PosSemidef`. -/
theorem posSemidef_weightedKernel {E : Type u} (η : E → ℝ) {K : E → E → ℝ}
    (hK : Matrix.PosSemidef K) : Matrix.PosSemidef (weightedKernel η K) := by
  have h1 := TauCeti.posSemidef_iff_finite_sum.{0, u, 0}.mp hK
  refine TauCeti.posSemidef_iff_finite_sum.{0, u, 0}.mpr
    ⟨fun x y ↦ by simpa [weightedKernel_def, star_trivial] using
        (congrArg (fun t ↦ η x * η y * t) (by simpa using h1.1 x y)).trans (by ring),
      fun {ι} _ v α ↦ ?_⟩
  refine (h1.2 v (fun i ↦ η (v i) * α i)).trans_eq ?_
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [weightedKernel_def, star_trivial]; ring

end NTKKernels

/-! ### Uniform boundedness and `C^2` regularity of population and weighted NTKs -/

section NTKRegularity

variable {d : ℕ}

private lemma abs_ntkAtom_le {σ : ℝ → ℝ} {M₀ M₁ C R : ℝ}
    (hσ0 : ∀ t, |σ t| ≤ M₀) (hσ1 : ∀ t, |deriv σ t| ≤ M₁)
    {c : ℝ} (hc : |c| ≤ C) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |ntkAtom σ c w b x y| ≤ M₀ ^ 2 + C ^ 2 * M₁ ^ 2 * (R ^ 2 + 1) := by
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hσ0 0)
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans (hσ1 0)
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  rw [ntkAtom_def]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, sq]; exact mul_le_mul (hσ0 _) (hσ0 _) (abs_nonneg _) hM0
  · rw [abs_mul, abs_mul, abs_mul, abs_pow]
    have hcs : |⟪x, y⟫_ℝ + 1| ≤ R ^ 2 + 1 :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_real_inner_le_norm x y).trans ((mul_le_mul hx hy (norm_nonneg y) hR).trans_eq
          (sq R).symm)) (by norm_num))
    have h1 : |c| ^ 2 * |deriv σ (⟪w, x⟫_ℝ + b)| * |deriv σ (⟪w, y⟫_ℝ + b)| ≤
        C ^ 2 * M₁ ^ 2 := by
      have h1a : |c| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc 2
      have h1b : |deriv σ (⟪w, x⟫_ℝ + b)| * |deriv σ (⟪w, y⟫_ℝ + b)| ≤ M₁ ^ 2 := by
        rw [sq]; exact mul_le_mul (hσ1 _) (hσ1 _) (abs_nonneg _) hM1
      calc |c| ^ 2 * |deriv σ (⟪w, x⟫_ℝ + b)| * |deriv σ (⟪w, y⟫_ℝ + b)|
          = |c| ^ 2 * (|deriv σ (⟪w, x⟫_ℝ + b)| * |deriv σ (⟪w, y⟫_ℝ + b)|) := by ring
        _ ≤ C ^ 2 * M₁ ^ 2 := mul_le_mul h1a h1b (by positivity) (sq_nonneg C)
    exact mul_le_mul h1 hcs (abs_nonneg _) (by positivity)

/-- **Uniform boundedness of `populationNTK` on bounded sets.** Under a probability measure `ν`
with `|c| ≤ C` a.e., bounded `σ` and `σ'`, `populationNTK σ ν` is uniformly bounded on `s ×ˢ s`
for every bounded set `s ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem abs_populationNTK_le_of_bdd {σ : ℝ → ℝ} {M₀ M₁ C : ℝ}
    (hσ0 : ∀ t, |σ t| ≤ M₀) (hσ1 : ∀ t, |deriv σ t| ≤ M₁)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ν]
    (hc : ∀ᵐ p ∂ν, |p.1| ≤ C)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ s, ∀ y ∈ s, |populationNTK σ ν x y| ≤ B := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R' : ℝ := max R 0
  have hR' : ∀ z ∈ s, ‖z‖ ≤ R' := fun z hz ↦ by
    have h := Metric.mem_closedBall.mp (hR hz); rw [dist_zero_right] at h
    exact h.trans (le_max_left R 0)
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hσ0 0)
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans (hσ1 0)
  let B : ℝ := M₀ ^ 2 + (max C 0) ^ 2 * M₁ ^ 2 * (R' ^ 2 + 1)
  refine ⟨B, by positivity, fun x hx y hy ↦ ?_⟩
  rw [populationNTK_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖ntkAtom σ p.1 p.2.1 p.2.2 x y‖) ≤ᵐ[ν]
      fun _ ↦ B := hc.mono fun p hp ↦ by
    dsimp only; rw [Real.norm_eq_abs]
    exact abs_ntkAtom_le hσ0 hσ1 (hp.trans (le_max_left C 0)) p.2.1 p.2.2 (hR' x hx) (hR' y hy)
  by_cases hint : Integrable (fun p ↦ ‖ntkAtom σ p.1 p.2.1 p.2.2 x y‖) ν
  · calc ∫ p, ‖ntkAtom σ p.1 p.2.1 p.2.2 x y‖ ∂ν
        ≤ ∫ _ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ, B ∂ν :=
          integral_mono_ae hint (integrable_const B) hle
      _ = B := by simp
  · rw [integral_undef hint]; positivity

private lemma norm_iteratedFDeriv_ridge_le {g : ℝ → ℝ} {k : ℕ} {M : ℝ}
    (hg : ContDiff ℝ (k : WithTop ℕ∞) g) (hM : ∀ t, ‖iteratedDeriv k g t‖ ≤ M)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin d) ↦ g (⟪w, z⟫_ℝ + b)) y‖ ≤
      M * ‖w‖ ^ k := by
  have hcomp : (fun z : EuclideanSpace ℝ (Fin d) ↦ g (⟪w, z⟫_ℝ + b)) =
      (fun t : ℝ ↦ g (t + b)) ∘ (innerSL ℝ w) := by funext z; simp
  have hgb : ContDiff ℝ (k : WithTop ℕ∞) (fun t : ℝ ↦ g (t + b)) :=
    hg.comp (contDiff_id.add contDiff_const)
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (innerSL ℝ w) hgb y le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, innerSL_apply_norm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg w) k)
  rw [iteratedFDeriv_comp_add_right, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hM (⟪w, y⟫_ℝ + b)

private lemma norm_iteratedFDeriv_inner_add_one_le (x y : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪x, z⟫_ℝ + 1) y‖ ≤
      if k = 0 then ‖x‖ * ‖y‖ + 1 else if k = 1 then ‖x‖ else 0 := by
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪x, z⟫_ℝ + 1) =
      fun z ↦ innerSL ℝ x z + (1 : ℝ) := funext fun z ↦ by simp
  rw [hfn]
  rcases k with _ | _ | k
  · simp only [↓reduceIte, norm_iteratedFDeriv_zero, innerSL_apply_apply, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm x y) (by norm_num))
  · simp only [one_ne_zero, ↓reduceIte, zero_add]
    rw [norm_iteratedFDeriv_one, ((innerSL ℝ x).hasFDerivAt.add_const (1 : ℝ)).fderiv,
      innerSL_apply_norm]
  · have hne0 : k + 2 ≠ 0 := by omega
    have hne1 : k + 2 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceIte]
    have h1 : fderiv ℝ (fun z ↦ innerSL ℝ x z + (1 : ℝ)) = fun _ ↦ innerSL ℝ x :=
      funext fun z ↦ ((innerSL ℝ x).hasFDerivAt.add_const (1 : ℝ)).fderiv
    rw [iteratedFDeriv_succ_eq_comp_right, h1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp

private lemma sum_range_choose_le_four {i : ℕ} (hi : i ≤ 2) :
    (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) ≤ 4 := by
  have hcast : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = (2 : ℝ) ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [hcast]; interval_cases i <;> norm_num

private lemma norm_iteratedFDeriv_ntkAtom_le {σ : ℝ → ℝ} {M C R : ℝ}
    (hσ : ContDiff ℝ 4 σ)
    (hσb : ∀ k ≤ 3, ∀ t : ℝ, ‖iteratedDeriv k σ t‖ ≤ M)
    {c : ℝ} (hc : |c| ≤ C) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    {i : ℕ} (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin d) ↦ ntkAtom σ c w b x z) y‖ ≤
      4 * (M ^ 2 + C ^ 2 * M ^ 2 * (R ^ 2 + R + 1)) * (1 + ‖w‖ ^ 2) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hσb 0 (by omega) 0)
  have hC : 0 ≤ C := (abs_nonneg _).trans hc
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hσ_le : ∀ t, |σ t| ≤ M := fun t ↦ by simpa using hσb 0 (by omega) t
  have hσ1_le : ∀ t, |deriv σ t| ≤ M := fun t ↦ by
    simpa [iteratedDeriv_one] using hσb 1 (by omega) t
  have hσ_c2 : ContDiff ℝ 2 σ := hσ.of_le (by norm_num)
  have hσ'_c2 : ContDiff ℝ 2 (deriv σ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1 : ℕ) σ from
      hσ.of_le (by norm_num))).2.2
  have hσ'_b : ∀ k ≤ 2, ∀ t : ℝ, ‖iteratedDeriv k (deriv σ) t‖ ≤ M := fun k hk t ↦ by
    rw [← iteratedDeriv_succ']; exact hσb (k + 1) (by omega) t
  let g₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ σ (⟪w, z⟫_ℝ + b)
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ deriv σ (⟪w, z⟫_ℝ + b)
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ⟪x, z⟫_ℝ + 1
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ σ (⟪w, x⟫_ℝ + b) • g₀ z
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (c ^ 2 * deriv σ (⟪w, x⟫_ℝ + b)) • (g₁ z * g₂ z)
  have hsplit : (fun z ↦ ntkAtom σ c w b x z) = f₁ + f₂ := funext fun z ↦ by
    simp only [Pi.add_apply, smul_eq_mul, f₁, f₂, g₀, g₁, g₂, ntkAtom_def]; ring
  have hg0_c : ContDiff ℝ 2 g₀ :=
    hσ_c2.comp ((contDiff_const.inner ℝ contDiff_id).add contDiff_const)
  have hg1_c : ContDiff ℝ 2 g₁ :=
    hσ'_c2.comp ((contDiff_const.inner ℝ contDiff_id).add contDiff_const)
  have hg2_c : ContDiff ℝ 2 g₂ := (contDiff_const.inner ℝ contDiff_id).add contDiff_const
  have hi_le2 : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  have hf1_c : ContDiff ℝ 2 f₁ := contDiff_const.mul hg0_c
  have hf2_c : ContDiff ℝ 2 f₂ := contDiff_const.mul (hg1_c.mul hg2_c)
  rw [hsplit, iteratedFDeriv_add_apply (hf1_c.contDiffAt.of_le hi_le2)
    (hf2_c.contDiffAt.of_le hi_le2)]
  have hwpow : ∀ k ≤ 2, ‖w‖ ^ k ≤ 1 + ‖w‖ ^ 2 := fun k hk ↦ by
    interval_cases k <;> nlinarith [norm_nonneg w]
  have hb1 : ‖iteratedFDeriv ℝ i f₁ y‖ ≤ M ^ 2 * (1 + ‖w‖ ^ 2) := by
    dsimp only [f₁]
    rw [iteratedFDeriv_const_smul_apply' (hg0_c.contDiffAt.of_le hi_le2), norm_smul,
      Real.norm_eq_abs]
    calc |σ (⟪w, x⟫_ℝ + b)| * ‖iteratedFDeriv ℝ i g₀ y‖
        ≤ M * (M * ‖w‖ ^ i) := mul_le_mul (hσ_le _)
          (norm_iteratedFDeriv_ridge_le (hσ_c2.of_le hi_le2) (hσb i (by omega)) w b y)
          (norm_nonneg _) hM
      _ = M ^ 2 * ‖w‖ ^ i := by ring
      _ ≤ M ^ 2 * (1 + ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left (hwpow i hi) (sq_nonneg M)
  have hb2_prod : ‖iteratedFDeriv ℝ i (fun z ↦ g₁ z * g₂ z) y‖ ≤
      4 * M * (R ^ 2 + R + 1) * (1 + ‖w‖ ^ 2) := by
    refine (norm_iteratedFDeriv_mul_le hg1_c hg2_c y hi_le2).trans ?_
    have hsum : ∀ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j g₁ y‖ * ‖iteratedFDeriv ℝ (i - j) g₂ y‖ ≤
        (i.choose j : ℝ) * (M * (1 + ‖w‖ ^ 2)) * (R ^ 2 + R + 1) := fun j hj ↦ by
      have hj_le : j ≤ 2 := by rw [Finset.mem_range] at hj; omega
      have h1 : ‖iteratedFDeriv ℝ j g₁ y‖ ≤ M * (1 + ‖w‖ ^ 2) :=
        (norm_iteratedFDeriv_ridge_le (hσ'_c2.of_le (by exact_mod_cast hj_le))
          (hσ'_b j hj_le) w b y).trans (mul_le_mul_of_nonneg_left (hwpow j hj_le) hM)
      have h2 : ‖iteratedFDeriv ℝ (i - j) g₂ y‖ ≤ R ^ 2 + R + 1 := by
        refine (norm_iteratedFDeriv_inner_add_one_le x y (i - j)).trans ?_
        split_ifs <;> nlinarith [norm_nonneg x, norm_nonneg y]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
        (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum hsum).trans ?_
    rw [show (∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℝ) * (M * (1 + ‖w‖ ^ 2)) * (R ^ 2 + R + 1)) =
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * (M * (1 + ‖w‖ ^ 2) * (R ^ 2 + R + 1))
        from by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (mul_le_mul_of_nonneg_right (sum_range_choose_le_four hi) (by positivity)).trans_eq
      (by ring)
  have hb2 : ‖iteratedFDeriv ℝ i f₂ y‖ ≤
      4 * C ^ 2 * M ^ 2 * (R ^ 2 + R + 1) * (1 + ‖w‖ ^ 2) := by
    dsimp only [f₂]
    rw [iteratedFDeriv_const_smul_apply' ((hg1_c.mul hg2_c).contDiffAt.of_le hi_le2),
      norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    have hcoeff : |c| ^ 2 * |deriv σ (⟪w, x⟫_ℝ + b)| ≤ C ^ 2 * M :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg c) hc 2) (hσ1_le _) (abs_nonneg _) (sq_nonneg C)
    exact (mul_le_mul hcoeff hb2_prod (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans ?_)
  nlinarith [sq_nonneg M, sq_nonneg C, sq_nonneg R, sq_nonneg ‖w‖]

private lemma hasFTaylorSeriesUpToOn_populationNTK_right {σ : ℝ → ℝ} {M C R : ℝ}
    (hσ : ContDiff ℝ 4 σ)
    (hσb : ∀ k ≤ 3, ∀ t : ℝ, ‖iteratedDeriv k σ t‖ ≤ M)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ν]
    (hc : ∀ᵐ p ∂ν, |p.1| ≤ C)
    (hw2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.2.1‖ ^ 2) ν)
    {x : EuclideanSpace ℝ (Fin d)} (hxR : ‖x‖ ≤ R)
    {u : Set (EuclideanSpace ℝ (Fin d))} (hu_open : IsOpen u) (huR : ∀ y ∈ u, ‖y‖ ≤ R) :
    HasFTaylorSeriesUpToOn (2 : ℕ∞)
      (fun y ↦ populationNTK σ ν x y)
      (fun y i ↦ ∫ p, ftaylorSeries ℝ (fun z ↦ ntkAtom σ p.1 p.2.1 p.2.2 x z) y i ∂ν) u := by
  let Kconst : ℝ := 4 * (M ^ 2 + (max C 0) ^ 2 * M ^ 2 * (R ^ 2 + R + 1))
  have hσ2 : ContDiff ℝ 2 σ := hσ.of_le (by norm_num)
  have hσ'2 : ContDiff ℝ 2 (deriv σ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1 : ℕ) σ from
      hσ.of_le (by norm_num))).2.2
  have hntk_c2 : ∀ p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ,
      ContDiff ℝ 2 (fun y ↦ ntkAtom σ p.1 p.2.1 p.2.2 x y) := fun p ↦ by
    unfold ntkAtom
    exact (contDiff_const.mul
      (hσ2.comp ((contDiff_const.inner ℝ contDiff_id).add contDiff_const))).add
      ((contDiff_const.mul
        (hσ'2.comp ((contDiff_const.inner ℝ contDiff_id).add contDiff_const))).mul
        ((contDiff_const.inner ℝ contDiff_id).add contDiff_const))
  let G : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ntkAtom σ q.1.1 q.1.2.1 q.1.2.2 x q.2
  have hG_c2 : ContDiff ℝ 2 G := by
    dsimp only [G]; unfold ntkAtom
    have hwx : ContDiff ℝ 2
        (fun q : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          ⟪q.1.2.1, x⟫_ℝ + q.1.2.2) :=
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).inner ℝ contDiff_const).add
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    have hwy : ContDiff ℝ 2
        (fun q : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          ⟪q.1.2.1, q.2⟫_ℝ + q.1.2.2) :=
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).inner ℝ contDiff_snd).add
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    exact ((hσ2.comp hwx).mul (hσ2.comp hwy)).add
      ((((((contDiff_fst.comp contDiff_fst).pow 2).mul (hσ'2.comp hwx)).mul (hσ'2.comp hwy))).mul
        ((contDiff_const.inner ℝ contDiff_snd).add contDiff_const))
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound
    (bound := fun _ p ↦ Kconst * (1 + ‖p.2.1‖ ^ 2)) hu_open ?_ ?_ ?_ ?_
  · intro y _ i hi
    have hi2 : (i : WithTop ℕ∞) ≤ 2 := by simpa using hi
    have hcomp_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
          iteratedFDeriv ℝ i (fun z ↦ ntkAtom σ p.1 p.2.1 p.2.2 x z) y) =
        fun p ↦ (iteratedFDeriv ℝ i G (p, y)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inr ℝ (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)
            (EuclideanSpace ℝ (Fin d))) := funext fun p ↦ by
      have hGp : ContDiff ℝ 2 (fun q ↦ G ((p, (0 : EuclideanSpace ℝ (Fin d))) + q)) :=
        hG_c2.comp (contDiff_const.add contDiff_id)
      have h1 : (fun z ↦ ntkAtom σ p.1 p.2.1 p.2.2 x z) =
          (fun q ↦ G ((p, (0 : EuclideanSpace ℝ (Fin d))) + q)) ∘
          (ContinuousLinearMap.inr ℝ (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)
            (EuclideanSpace ℝ (Fin d))) := funext fun z ↦ by simp [G]
      rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right
        (ContinuousLinearMap.inr ℝ _ _) hGp y hi2,
        show iteratedFDeriv ℝ i (fun q ↦ G ((p, (0 : EuclideanSpace ℝ (Fin d))) + q))
          (ContinuousLinearMap.inr ℝ _ _ y) = iteratedFDeriv ℝ i G (p, y) by
          simpa using iteratedFDeriv_comp_add_left (f := G) i (p, (0 : EuclideanSpace ℝ (Fin d)))
            (ContinuousLinearMap.inr ℝ _ _ y)]
    have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
          iteratedFDeriv ℝ i (fun z ↦ ntkAtom σ p.1 p.2.1 p.2.2 x z) y) := by
      rw [hcomp_eq]
      exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
        ((hG_c2.continuous_iteratedFDeriv hi2).comp (continuous_id.prodMk continuous_const))
    exact hcont.aestronglyMeasurable
  · filter_upwards [hc] with p hp y hy i hi
    exact norm_iteratedFDeriv_ntkAtom_le hσ hσb (hp.trans (le_max_left C 0))
      p.2.1 p.2.2 hxR (huR y hy) (by exact_mod_cast hi)
  · intro _ _; exact ((integrable_const (1 : ℝ)).add hw2).const_mul Kconst
  · exact ae_of_all _ fun p ↦ (hntk_c2 p).ftaylorSeries.hasFTaylorSeriesUpToOn u

/-- **Higher regularity (`C^2`) of `y ↦ populationNTK σ ν x y` on `EuclideanSpace ℝ (Fin d)`.** -/
theorem contDiff_populationNTK_right {σ : ℝ → ℝ} {M C : ℝ}
    (hσ : ContDiff ℝ 4 σ)
    (hσb : ∀ k ≤ 3, ∀ t : ℝ, ‖iteratedDeriv k σ t‖ ≤ M)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ν]
    (hc : ∀ᵐ p ∂ν, |p.1| ≤ C)
    (hw2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.2.1‖ ^ 2) ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (fun y ↦ populationNTK σ ν x y) := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  have hft := hasFTaylorSeriesUpToOn_populationNTK_right hσ hσb ν hc hw2
    (R := max ‖x‖ (‖y₀‖ + 1)) (le_max_left _ _) Metric.isOpen_ball (u := Metric.ball y₀ 1)
    fun y hy ↦ by
      have h1 : ‖y - y₀‖ < 1 := by rwa [← dist_eq_norm]
      have h2 : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (y - y₀) y₀
      exact (by linarith : ‖y‖ ≤ ‖y₀‖ + 1).trans (le_max_right _ _)
  exact hft.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

/-- **Higher regularity (`C^2`) of `y ↦ weightedKernel η (populationNTK σ ν) x y`.** -/
theorem contDiff_weightedKernel_populationNTK {σ : ℝ → ℝ} {M C : ℝ}
    (hσ : ContDiff ℝ 4 σ)
    (hσb : ∀ k ≤ 3, ∀ t : ℝ, ‖iteratedDeriv k σ t‖ ≤ M)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ 3 η)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ν]
    (hc : ∀ᵐ p ∂ν, |p.1| ≤ C)
    (hw2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.2.1‖ ^ 2) ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (fun y ↦ weightedKernel η (populationNTK σ ν) x y) := by
  rw [show (fun y ↦ weightedKernel η (populationNTK σ ν) x y) =
      fun y ↦ η x * (η y * populationNTK σ ν x y) from funext fun y ↦ by
        rw [weightedKernel_def]; ring]
  exact contDiff_const.mul ((hη.of_le (by norm_num)).mul
    (contDiff_populationNTK_right hσ hσb ν hc hw2 x))

/-- **Uniform `C^2` bound for the boundary-weighted population NTK on bounded sets.** -/
theorem exists_bound_iteratedFDeriv_weightedKernel_populationNTK {σ : ℝ → ℝ} {M Mη C : ℝ}
    (hσ : ContDiff ℝ 4 σ)
    (hσb : ∀ k ≤ 3, ∀ t : ℝ, ‖iteratedDeriv k σ t‖ ≤ M)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ 3 η)
    (hηb : ∀ k ≤ 2, ∀ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ k η z‖ ≤ Mη)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ν]
    (hc : ∀ᵐ p ∂ν, |p.1| ≤ C)
    (hw2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.2.1‖ ^ 2) ν)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (fun z ↦ weightedKernel η (populationNTK σ ν) x z) y‖ ≤ B := by
  obtain ⟨R₀, hR₀⟩ := hs.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0 + 1
  have hs_lt : ∀ z ∈ s, ‖z‖ < R := fun z hz ↦ by
    have h := Metric.mem_closedBall.mp (hR₀ hz)
    rw [dist_zero_right] at h; dsimp [R]; linarith [le_max_left R₀ 0]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hσb 0 (by omega) 0)
  have hMη : 0 ≤ Mη := (norm_nonneg _).trans (hηb 0 (by omega) 0)
  let Kconst : ℝ := 4 * (M ^ 2 + (max C 0) ^ 2 * M ^ 2 * (R ^ 2 + R + 1))
  let BA : ℝ := Kconst * ∫ p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ, (1 + ‖p.2.1‖ ^ 2) ∂ν
  have hBA_nn : 0 ≤ BA := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hpop_bound : ∀ x ∈ s, ∀ y ∈ s, ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (fun z ↦ populationNTK σ ν x z) y‖ ≤ BA := fun x hx y hy i hi ↦ by
    have hft := hasFTaylorSeriesUpToOn_populationNTK_right hσ hσb ν hc hw2 (R := R)
      (hs_lt x hx).le Metric.isOpen_ball (u := Metric.ball 0 R)
      fun z hz ↦ by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
    have hy_u : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact hs_lt y hy
    have heq_fderiv : iteratedFDeriv ℝ i (fun z ↦ populationNTK σ ν x z) y =
        ∫ p, iteratedFDeriv ℝ i (fun z' ↦ ntkAtom σ p.1 p.2.1 p.2.2 x z') y ∂ν := by
      have h1 := hft.eq_iteratedFDerivWithin_of_uniqueDiffOn
        (show (i : WithTop ℕ∞) ≤ ((2 : ℕ∞) : WithTop ℕ∞) by exact_mod_cast hi)
        Metric.isOpen_ball.uniqueDiffOn hy_u
      rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hy_u] at h1; exact h1.symm
    rw [heq_fderiv]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_bd : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
        Kconst * (1 + ‖p.2.1‖ ^ 2)) ν := ((integrable_const (1 : ℝ)).add hw2).const_mul Kconst
    by_cases hint : Integrable
        (fun p ↦ ‖iteratedFDeriv ℝ i (fun z' ↦ ntkAtom σ p.1 p.2.1 p.2.2 x z') y‖) ν
    · refine (integral_mono_ae hint hint_bd ?_).trans_eq (integral_const_mul Kconst _)
      filter_upwards [hc] with p hp
      exact norm_iteratedFDeriv_ntkAtom_le hσ hσb (hp.trans (le_max_left C 0))
        p.2.1 p.2.2 (hs_lt x hx).le (hs_lt y hy).le hi
    · rw [integral_undef hint]; exact hBA_nn
  refine ⟨4 * Mη ^ 2 * BA, by positivity, fun x hx y hy i hi ↦ ?_⟩
  let fA : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ populationNTK σ ν x z
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hA2 : ContDiff ℝ 2 fA := contDiff_populationNTK_right hσ hσb ν hc hw2 x
  have hi_le2 : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  rw [show (fun z ↦ weightedKernel η (populationNTK σ ν) x z) = fun z ↦ η x • (η z * fA z) from
      funext fun z ↦ by simp only [smul_eq_mul, fA, weightedKernel_def]; ring,
    iteratedFDeriv_const_smul_apply' ((hη2.mul hA2).contDiffAt.of_le hi_le2),
    norm_smul, Real.norm_eq_abs]
  have hηx : |η x| ≤ Mη := by simpa [norm_iteratedFDeriv_zero] using hηb 0 (by omega) x
  have hprod : ‖iteratedFDeriv ℝ i (fun z ↦ η z * fA z) y‖ ≤ 4 * Mη * BA := by
    refine (norm_iteratedFDeriv_mul_le hη2 hA2 y hi_le2).trans ?_
    have hsum : ∀ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j η y‖ * ‖iteratedFDeriv ℝ (i - j) fA y‖ ≤
        (i.choose j : ℝ) * Mη * BA := fun j hj ↦ by
      have hj2 : j ≤ 2 := by rw [Finset.mem_range] at hj; omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hηb j hj2 y) (Nat.cast_nonneg _))
        (hpop_bound x hx y hy (i - j) (by omega)) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum hsum).trans ?_
    rw [show (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Mη * BA) =
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * (Mη * BA) from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (mul_le_mul_of_nonneg_right (sum_range_choose_le_four hi) (by positivity)).trans_eq
      (by ring)
  exact (mul_le_mul hηx hprod (norm_nonneg _) hMη).trans_eq (by ring)

end NTKRegularity

/-! ### Kernel integral operators on `L²(Ω, μ)` and weighted strict positive definiteness -/

section KernelIntegralOp

variable {E : Type*} [MeasurableSpace E]

/-- Kernel integral operator `(T_K f)(y) = ∫ x in Ω, f x * K x y ∂μ`. -/
def kernelIntegralOp (μ : Measure E) (Ω : Set E) (K : E → E → ℝ) (f : E → ℝ) (y : E) : ℝ :=
  ∫ x in Ω, f x * K x y ∂μ

/-- Definitional equation for `ShallowNetwork.kernelIntegralOp`. -/
theorem kernelIntegralOp_def (μ : Measure E) (Ω : Set E) (K : E → E → ℝ) (f : E → ℝ) (y : E) :
    kernelIntegralOp μ Ω K f y = ∫ x in Ω, f x * K x y ∂μ := by rfl

@[simp, grind =] theorem kernelIntegralOp_zero (μ : Measure E) (Ω : Set E) (K : E → E → ℝ)
    (y : E) : kernelIntegralOp μ Ω K 0 y = 0 := by simp [kernelIntegralOp_def]

/-- **Symmetry / self-adjointness of `kernelIntegralOp` on `Ω`.** -/
theorem integral_mul_kernelIntegralOp_comm {μ : Measure E} {Ω : Set E} [SFinite (μ.restrict Ω)]
    {K : E → E → ℝ} (hK : ∀ x y, K x y = K y x) {f g : E → ℝ}
    (hint : Integrable (fun p : E × E ↦ f p.1 * g p.2 * K p.1 p.2)
      ((μ.restrict Ω).prod (μ.restrict Ω))) :
    ∫ y in Ω, g y * kernelIntegralOp μ Ω K f y ∂μ =
      ∫ x in Ω, f x * kernelIntegralOp μ Ω K g x ∂μ := by
  have hL : ∀ y : E, g y * kernelIntegralOp μ Ω K f y =
      ∫ x in Ω, f x * g y * K x y ∂μ := fun y ↦ by
    rw [kernelIntegralOp_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hR : ∀ x : E, f x * kernelIntegralOp μ Ω K g x =
      ∫ y in Ω, f x * g y * K x y ∂μ := fun x ↦ by
    rw [kernelIntegralOp_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hK y x]; ring)
  simp_rw [hL, hR]
  exact (integral_integral_swap hint).symm

/-- A kernel `K : E → E → ℝ` defines a **strictly positive-definite kernel integral operator** on
`L²(Ω, μ)` if for every `f ∈ L²(μ.restrict Ω)`, the quadratic form
`∫ y in Ω, f y * kernelIntegralOp μ Ω K f y ∂μ` is nonnegative and vanishes only when
`f =ᵐ[μ.restrict Ω] 0`. -/
def IsStrictlyPosDefKernelOp (μ : Measure E) (Ω : Set E) (K : E → E → ℝ) : Prop :=
  ∀ f : E → ℝ, MemLp f 2 (μ.restrict Ω) →
    0 ≤ ∫ y in Ω, f y * kernelIntegralOp μ Ω K f y ∂μ ∧
    (∫ y in Ω, f y * kernelIntegralOp μ Ω K f y ∂μ = 0 → f =ᵐ[μ.restrict Ω] 0)

@[simp, grind =]
theorem isStrictlyPosDefKernelOp_iff {μ : Measure E} {Ω : Set E} {K : E → E → ℝ} :
    IsStrictlyPosDefKernelOp μ Ω K ↔
      ∀ f : E → ℝ, MemLp f 2 (μ.restrict Ω) →
        0 ≤ ∫ y in Ω, f y * kernelIntegralOp μ Ω K f y ∂μ ∧
        (∫ y in Ω, f y * kernelIntegralOp μ Ω K f y ∂μ = 0 → f =ᵐ[μ.restrict Ω] 0) := Iff.rfl

namespace IsStrictlyPosDefKernelOp

/-- Quadratic-form nonnegativity for `f ∈ L²(Ω, μ)`. -/
theorem quadForm_nonneg {μ : Measure E} {Ω : Set E} {K : E → E → ℝ}
    (hK : IsStrictlyPosDefKernelOp μ Ω K) {f : E → ℝ} (hf : MemLp f 2 (μ.restrict Ω)) :
    0 ≤ ∫ y in Ω, f y * kernelIntegralOp μ Ω K f y ∂μ := (hK f hf).1

/-- Vanishing of the quadratic form implies `f = 0` almost everywhere on `Ω`. -/
theorem ae_eq_zero_of_quadForm_eq_zero {μ : Measure E} {Ω : Set E} {K : E → E → ℝ}
    (hK : IsStrictlyPosDefKernelOp μ Ω K) {f : E → ℝ} (hf : MemLp f 2 (μ.restrict Ω))
    (h0 : ∫ y in Ω, f y * kernelIntegralOp μ Ω K f y ∂μ = 0) :
    f =ᵐ[μ.restrict Ω] 0 := (hK f hf).2 h0

/-- **Weighted kernel strict positive definiteness.** If `K` defines a strictly
positive-definite integral operator on `L²(Ω, μ)`, and `η : E → ℝ` is a.e. strongly measurable,
a.e. bounded (`|η x| ≤ M`), and a.e. strictly positive on `Ω`, then `weightedKernel η K` also
defines a strictly positive-definite integral operator on `L²(Ω, μ)`. -/
theorem weightedKernel {μ : Measure E} {Ω : Set E} {K : E → E → ℝ}
    (hK : IsStrictlyPosDefKernelOp μ Ω K) {η : E → ℝ}
    (hη_meas : AEStronglyMeasurable η (μ.restrict Ω))
    {M : ℝ} (hη_bdd : ∀ᵐ x ∂μ.restrict Ω, |η x| ≤ M)
    (hη_pos : ∀ᵐ x ∂μ.restrict Ω, 0 < η x) :
    IsStrictlyPosDefKernelOp μ Ω (ShallowNetwork.weightedKernel η K) := by
  intro f hf
  have hηf : MemLp (fun x ↦ η x * f x) 2 (μ.restrict Ω) := by
    refine (hf.norm.const_mul (max M 0)).mono' (hη_meas.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hη_bdd] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 0)) (abs_nonneg (f x))
  have hquad : ∫ y in Ω, f y * kernelIntegralOp μ Ω (ShallowNetwork.weightedKernel η K) f y ∂μ =
      ∫ y in Ω, (η y * f y) * kernelIntegralOp μ Ω K (fun x ↦ η x * f x) y ∂μ := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [kernelIntegralOp_def, kernelIntegralOp_def, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [weightedKernel_def]; ring)
  rw [hquad]
  refine ⟨(hK _ hηf).1, fun h0 ↦ ?_⟩
  filter_upwards [(hK _ hηf).2 h0, hη_pos] with x hx hpos
  simp only [Pi.zero_apply, mul_eq_zero] at hx ⊢
  exact hx.resolve_left hpos.ne'

/-- Corollary: `kernelIntegralOp μ Ω K f = 0` a.e. on `Ω` for `f ∈ L²(Ω, μ)` implies
`f =ᵐ[μ.restrict Ω] 0`. -/
theorem ae_eq_zero_of_kernelIntegralOp_eq_zero {μ : Measure E} {Ω : Set E} {K : E → E → ℝ}
    (hK : IsStrictlyPosDefKernelOp μ Ω K) {f : E → ℝ} (hf : MemLp f 2 (μ.restrict Ω))
    (h0 : ∀ᵐ y ∂μ.restrict Ω, kernelIntegralOp μ Ω K f y = 0) :
    f =ᵐ[μ.restrict Ω] 0 := by
  refine hK.ae_eq_zero_of_quadForm_eq_zero hf ?_
  have hzero : (fun y ↦ f y * kernelIntegralOp μ Ω K f y) =ᵐ[μ.restrict Ω] fun _ ↦ (0 : ℝ) :=
    h0.mono fun y hy ↦ by simp [hy]
  rw [integral_congr_ae hzero, integral_zero]

/-- Pointwise vanishing on open `Ω`: if `kernelIntegralOp μ Ω K` is strictly positive definite,
`Ω` is open, `μ` charges every nonempty open subset of `Ω`, `f ∈ L²(Ω, μ)` is continuous on `Ω`,
and `kernelIntegralOp μ Ω K f y = 0` for all `y ∈ Ω`, then `f x = 0` for every `x ∈ Ω`. -/
theorem eq_zero_on_of_kernelIntegralOp_eq_zero [TopologicalSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Set E} {K : E → E → ℝ}
    (hK : IsStrictlyPosDefKernelOp μ Ω K) (hΩ_open : IsOpen Ω)
    (hμ_open : ∀ U : Set E, IsOpen U → U.Nonempty → U ⊆ Ω → μ U ≠ 0)
    {f : E → ℝ} (hf_lp : MemLp f 2 (μ.restrict Ω)) (hf_cont : ContinuousOn f Ω)
    (h0 : ∀ y ∈ Ω, kernelIntegralOp μ Ω K f y = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  have h0_ae : ∀ᵐ y ∂μ.restrict Ω, kernelIntegralOp μ Ω K f y = 0 :=
    (ae_restrict_mem hΩ_open.measurableSet).mono fun y hy ↦ h0 y hy
  have hae : f =ᵐ[μ.restrict Ω] 0 := hK.ae_eq_zero_of_kernelIntegralOp_eq_zero hf_lp h0_ae
  intro x hx
  by_contra hfx
  have hopen : IsOpen (Ω ∩ {y : E | f y ≠ 0}) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzΩ, hfz⟩
    have hnhds : {y : E | f y ≠ 0} ∈ 𝓝[Ω] z :=
      (hf_cont z hzΩ).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hfz)
    rw [nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hzΩ)] at hnhds
    exact Filter.inter_mem (hΩ_open.mem_nhds hzΩ) hnhds
  have hpos : μ (Ω ∩ {y : E | f y ≠ 0}) ≠ 0 :=
    hμ_open _ hopen ⟨x, hx, hfx⟩ Set.inter_subset_left
  have hzero : μ (Ω ∩ {y : E | f y ≠ 0}) = 0 := by
    have h1 : (μ.restrict Ω) {y : E | f y ≠ 0} = 0 := by
      have hae' : ∀ᵐ y ∂μ.restrict Ω, f y = 0 := hae; rwa [ae_iff] at hae'
    have hsub : Ω ∩ {y : E | f y ≠ 0} ⊆ {y : E | f y ≠ 0} ∩ Ω := fun _ hy ↦ ⟨hy.2, hy.1⟩
    rw [Measure.restrict_apply' hΩ_open.measurableSet] at h1
    exact measure_mono_null hsub h1
  exact hpos hzero

end IsStrictlyPosDefKernelOp

end KernelIntegralOp

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive witness for `IsStrictlyPosDefKernelOp` on `ℝ`: under `dirac 0 + dirac 1` on `univ`,
the Kronecker kernel `fun x y ↦ if x = y then 1 else 0` is strictly positive definite. -/
theorem witness_isStrictlyPosDefKernelOp_dirac :
    IsStrictlyPosDefKernelOp (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)) Set.univ
      (fun x y : ℝ ↦ if x = y then (1 : ℝ) else 0) := by
  let μ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)
  have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
  intro f _
  have hquad : (∫ y in Set.univ, f y *
      kernelIntegralOp μ Set.univ (fun x y : ℝ ↦ if x = y then (1 : ℝ) else 0) f y ∂μ) =
      f 0 ^ 2 + f 1 ^ 2 := by
    have hop : ∀ y : ℝ, kernelIntegralOp μ Set.univ
        (fun x y : ℝ ↦ if x = y then (1 : ℝ) else 0) f y =
        (if (0 : ℝ) = y then f 0 else 0) + (if (1 : ℝ) = y then f 1 else 0) := fun y ↦ by
      rw [kernelIntegralOp_def, Measure.restrict_univ]
      change ∫ x, f x * (if x = y then 1 else 0) ∂(Measure.dirac 0 + Measure.dirac 1) = _
      rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
      split_ifs <;> simp
    rw [Measure.restrict_univ]; simp_rw [hop]
    change ∫ y, f y * ((if (0 : ℝ) = y then f 0 else 0) + (if (1 : ℝ) = y then f 1 else 0))
      ∂(Measure.dirac 0 + Measure.dirac 1) = _
    rw [integral_add_measure (integrable_dirac (by simp [ENNReal.mul_lt_top]))
      (integrable_dirac (by simp [ENNReal.mul_lt_top])), integral_dirac, integral_dirac]
    simp only [↓reduceIte, h10, h10.symm, add_zero, zero_add, sq]
  rw [hquad]
  refine ⟨by positivity, fun h0 ↦ ?_⟩
  have hf0 : f 0 = 0 := by nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have hf1 : f 1 = 0 := by nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  rw [Measure.restrict_univ]
  change f =ᵐ[Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)] 0
  rw [Filter.EventuallyEq, ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq]
  exact ⟨hf0, hf1⟩

/-- Negative witness for `IsStrictlyPosDefKernelOp` on `ℝ`: under `dirac 0 + dirac 1`,
the zero kernel is not strictly positive definite. -/
theorem witness_not_isStrictlyPosDefKernelOp_zero :
    ¬ IsStrictlyPosDefKernelOp (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)) Set.univ
      (fun _ _ : ℝ ↦ (0 : ℝ)) := by
  intro h
  have hmem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2
      ((Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).restrict Set.univ) := memLp_const 1
  have hzero : ∫ y in Set.univ, (1 : ℝ) *
      kernelIntegralOp (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)) Set.univ
        (fun _ _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ 1) y
        ∂(Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)) = 0 := by
    simp [kernelIntegralOp_def]
  have hae := h.ae_eq_zero_of_quadForm_eq_zero hmem hzero
  rw [Measure.restrict_univ, Filter.EventuallyEq, ae_add_measure_iff,
    ae_dirac_eq, ae_dirac_eq] at hae
  exact one_ne_zero hae.1

end Witnesses

end ShallowNetwork
