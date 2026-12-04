module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Periodic Helmholtz Green Kernel on `AddCircle T`

This module constructs and analyzes the periodic Helmholtz Green kernel
`PaperLib.AddCircle.helmholtzGreenKernel T : C(AddCircle T, ℝ)` for the resolvent operator
$(1 - \partial_x^2)^{-1}$ on the additive circle `AddCircle T` of period $T > 0$, defined on the
symmetric fundamental domain $[-T / 2, T / 2]$ by
$$G_T(x) = \frac{\cosh(T / 2 - |x|)}{2 \sinh(T / 2)},$$
together with the associated periodic Green convolution
`PaperLib.AddCircle.helmholtzGreenConv T`.

## Main declarations

* `PaperLib.AddCircle.helmholtzGreenKernel`, `PaperLib.AddCircle.helmholtzGreenKernel_def`,
  `PaperLib.AddCircle.helmholtzGreenKernel_coe_of_abs_le`,
  `PaperLib.AddCircle.helmholtzGreenKernel_coe_of_mem_Icc_zero`,
  `PaperLib.AddCircle.helmholtzGreenKernel_two_pi_coe_of_abs_le`: continuous periodic Helmholtz
  Green kernel on `AddCircle T` and its closed-form expressions on $[-T / 2, T / 2]$, $[0, T]$,
  and $[-\pi, \pi]$.
* `PaperLib.AddCircle.helmholtzGreenKernel_zero`, `PaperLib.AddCircle.helmholtzGreenKernel_neg`,
  `PaperLib.AddCircle.one_div_two_sinh_le_helmholtzGreenKernel`,
  `PaperLib.AddCircle.helmholtzGreenKernel_pos`, `PaperLib.AddCircle.helmholtzGreenKernel_le`,
  `PaperLib.AddCircle.hasDerivAt_helmholtzGreenKernel_coe`,
  `PaperLib.AddCircle.helmholtzGreenKernel_sub_second_deriv_eq_zero`,
  `PaperLib.AddCircle.integral_helmholtzGreenKernel`: even symmetry, sharp lower and upper bounds,
  strict positivity, smooth Helmholtz ODE $G_T - G_T'' = 0$ on $(0, T)$, and unit mass with
  respect to `volume`.
* `PaperLib.AddCircle.fourierCoeff_helmholtzGreenKernel`,
  `PaperLib.AddCircle.fourierCoeff_helmholtzGreenKernel_two_pi`: exact Fourier coefficients
  $\widehat{G_T}(n) = \bigl(T (1 + (2 \pi n / T)^2)\bigr)^{-1}$ for all $n \in \mathbb{Z}$.
* `PaperLib.AddCircle.helmholtzGreenConv`, `PaperLib.AddCircle.helmholtzGreenConv_const`,
  `PaperLib.AddCircle.continuous_helmholtzGreenConv`,
  `PaperLib.AddCircle.integral_helmholtzGreenConv`,
  `PaperLib.AddCircle.integral_abs_helmholtzGreenConv_le`,
  `PaperLib.AddCircle.fourierCoeff_helmholtzGreenConv`: periodic Green convolution, constant
  preservation, continuity, $L^1$ mass preservation and contraction, and exact Fourier multiplier
  identity $\widehat{G_T * q}(n) = (1 + (2 \pi n / T)^2)^{-1} \widehat{q}(n)$.
* `PaperLib.AddCircle.ae_eq_zero_of_helmholtzGreenConv_eq_zero`,
  `PaperLib.AddCircle.eq_zero_of_helmholtzGreenConv_eq_zero`,
  `PaperLib.AddCircle.helmholtzGreenConv_two_pi_cos`,
  `PaperLib.AddCircle.exists_continuous_nonzero_helmholtzGreenConv_eq_zero`: strict positivity
  rigidity for nonnegative data, explicit trigonometric eigenmode evaluation, and sharpness of the
  nonnegativity hypothesis.
-/

public section

noncomputable section

open AddCircle Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal Interval Real Topology

namespace PaperLib.AddCircle

/-- Positivity of the standard period $2\pi$ for `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPosHelmholtz : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-! ### 1. Kernel Construction and Closed-Form Evaluations -/

section KernelConstruction

private lemma half_period_pos (T : ℝ) [hT : Fact (0 < T)] : 0 < T / 2 :=
  half_pos hT.out

private lemma sinh_half_pos (T : ℝ) [Fact (0 < T)] : 0 < Real.sinh (T / 2) :=
  Real.sinh_pos_iff.mpr (half_period_pos T)

private lemma two_sinh_half_pos (T : ℝ) [Fact (0 < T)] : 0 < 2 * Real.sinh (T / 2) :=
  mul_pos zero_lt_two (sinh_half_pos T)

private lemma two_sinh_half_ne_zero (T : ℝ) [Fact (0 < T)] : 2 * Real.sinh (T / 2) ≠ 0 :=
  (two_sinh_half_pos T).ne'

private def helmholtzProfile (T : ℝ) (x : ℝ) : ℝ :=
  Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2))

private lemma continuous_helmholtzProfile (T : ℝ) : Continuous (helmholtzProfile T) := by
  unfold helmholtzProfile
  fun_prop

private lemma helmholtzProfile_endpoints (T : ℝ) :
    helmholtzProfile T (-T / 2) = helmholtzProfile T (-T / 2 + T) := by
  simp only [helmholtzProfile]
  have h1 : |-T / 2| = |T / 2| := by
    rw [neg_div, abs_neg]
  have h2 : -T / 2 + T = T / 2 := by ring
  rw [h1, h2]

/-- The periodic Helmholtz Green kernel $G_T \in C(\mathbb{R} / T\mathbb{Z}, \mathbb{R})$ of
$(1 - \partial_x^2)^{-1}$ on `AddCircle T`, given by
$G_T(x) = \frac{\cosh(T / 2 - |x|)}{2 \sinh(T / 2)}$ for $|x| \le T / 2$. -/
def helmholtzGreenKernel (T : ℝ) [Fact (0 < T)] : C(AddCircle T, ℝ) where
  toFun := liftIco T (-T / 2) (fun x ↦ Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2)))
  continuous_toFun := by
    exact liftIco_continuous (helmholtzProfile_endpoints T)
      (continuous_helmholtzProfile T).continuousOn

/-- Definitional unfolding of `helmholtzGreenKernel` via `AddCircle.liftIco` on
$[-T / 2, T / 2)$. -/
theorem helmholtzGreenKernel_def (T : ℝ) [Fact (0 < T)] :
    (helmholtzGreenKernel T : AddCircle T → ℝ) =
      liftIco T (-T / 2) (fun x ↦ Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2))) := by
  rfl

/-- Pointwise evaluation of `helmholtzGreenKernel` via `AddCircle.liftIco`. -/
theorem helmholtzGreenKernel_apply (T : ℝ) [Fact (0 < T)] (z : AddCircle T) :
    helmholtzGreenKernel T z =
      liftIco T (-T / 2) (fun x ↦ Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2))) z := by
  rfl

/-- Closed-form expression for `helmholtzGreenKernel T` on the symmetric fundamental domain
$|x| \le T / 2$. -/
theorem helmholtzGreenKernel_coe_of_abs_le {T : ℝ} [hT : Fact (0 < T)] {x : ℝ}
    (hx : |x| ≤ T / 2) :
    helmholtzGreenKernel T (x : AddCircle T) =
      Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2)) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have hlo' : -T / 2 ≤ x := by linarith
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · have hmem : x ∈ Ico (-T / 2) (-T / 2 + T) := ⟨hlo', by linarith⟩
    rw [helmholtzGreenKernel_apply]
    exact liftIco_coe_apply hmem
  · have hper : ((T / 2 : ℝ) : AddCircle T) = ((-T / 2 : ℝ) : AddCircle T) := by
      have hadd : -T / 2 + T = T / 2 := by ring
      rw [← hadd, coe_add_period]
    have hmem : -T / 2 ∈ Ico (-T / 2) (-T / 2 + T) := ⟨le_rfl, by linarith [hT.out]⟩
    rw [hper, helmholtzGreenKernel_apply, liftIco_coe_apply hmem]
    have habs : |-T / 2| = |T / 2| := by rw [neg_div, abs_neg]
    rw [habs]

/-- Specialization of `helmholtzGreenKernel` to period $T = 2\pi$ on $[-\pi, \pi]$. -/
theorem helmholtzGreenKernel_two_pi_coe_of_abs_le {x : ℝ} (hx : |x| ≤ Real.pi) :
    helmholtzGreenKernel (2 * Real.pi) (x : AddCircle (2 * Real.pi)) =
      Real.cosh (Real.pi - |x|) / (2 * Real.sinh Real.pi) := by
  have hhalf : 2 * Real.pi / 2 = Real.pi := by ring
  have hx' : |x| ≤ 2 * Real.pi / 2 := by linarith
  rw [helmholtzGreenKernel_coe_of_abs_le hx', hhalf]

/-- Closed-form expression for `helmholtzGreenKernel T` on the closed interval $[0, T]$, without
any absolute value or midpoint case split. -/
theorem helmholtzGreenKernel_coe_of_mem_Icc_zero {T : ℝ} [Fact (0 < T)] {x : ℝ}
    (hx : x ∈ Icc 0 T) :
    helmholtzGreenKernel T (x : AddCircle T) =
      Real.cosh (T / 2 - x) / (2 * Real.sinh (T / 2)) := by
  rcases le_or_gt x (T / 2) with hle | hgt
  · have habs : |x| ≤ T / 2 := abs_le.mpr ⟨by linarith [hx.1], hle⟩
    rw [helmholtzGreenKernel_coe_of_abs_le habs, abs_of_nonneg hx.1]
  · have hper : (x : AddCircle T) = ((x - T : ℝ) : AddCircle T) := by
      conv_lhs => rw [← sub_add_cancel x T]
      rw [coe_add_period]
    have hx_sub_neg : x - T ≤ 0 := by linarith [hx.2]
    have habs : |x - T| ≤ T / 2 := abs_le.mpr ⟨by linarith [hgt], by linarith [hx.2]⟩
    rw [hper, helmholtzGreenKernel_coe_of_abs_le habs, abs_of_nonpos hx_sub_neg]
    have harg : T / 2 - -(x - T) = -(T / 2 - x) := by ring
    rw [harg, Real.cosh_neg]

private lemma exists_coe_abs_le_half (T : ℝ) [Fact (0 < T)] (z : AddCircle T) :
    ∃ x : ℝ, |x| ≤ T / 2 ∧ (x : AddCircle T) = z := by
  let y := equivIco T (-T / 2) z
  refine ⟨y.1, abs_le.mpr ⟨?_, ?_⟩, coe_equivIco (p := T) (a := -T / 2)⟩
  · linarith [y.2.1]
  · linarith [y.2.2]

end KernelConstruction

/-! ### 2. Symmetry, Strict Positivity, Pointwise Bounds, Smoothness Away from `0`, and Unit Mass -/

section KernelProperties

/-- Value of `helmholtzGreenKernel T` at the origin $0 \in \mathrm{AddCircle}(T)$. -/
@[simp, grind =]
theorem helmholtzGreenKernel_zero (T : ℝ) [Fact (0 < T)] :
    helmholtzGreenKernel T 0 = Real.cosh (T / 2) / (2 * Real.sinh (T / 2)) := by
  have h0 : |(0 : ℝ)| ≤ T / 2 := by
    rw [abs_zero]
    exact (half_period_pos T).le
  simpa using helmholtzGreenKernel_coe_of_abs_le (T := T) h0

/-- Value of `helmholtzGreenKernel T` at the antipodal point $T / 2 \in \mathrm{AddCircle}(T)$. -/
theorem helmholtzGreenKernel_coe_half (T : ℝ) [Fact (0 < T)] :
    helmholtzGreenKernel T ((T / 2 : ℝ) : AddCircle T) = 1 / (2 * Real.sinh (T / 2)) := by
  have hhalf : |T / 2| ≤ T / 2 := by
    rw [abs_of_pos (half_period_pos T)]
  rw [helmholtzGreenKernel_coe_of_abs_le hhalf, abs_of_pos (half_period_pos T), sub_self,
    Real.cosh_zero]

/-- Even symmetry $G_T(-z) = G_T(z)$ of the periodic Helmholtz Green kernel. -/
@[simp, grind =]
theorem helmholtzGreenKernel_neg (T : ℝ) [Fact (0 < T)] (z : AddCircle T) :
    helmholtzGreenKernel T (-z) = helmholtzGreenKernel T z := by
  obtain ⟨x, hx, rfl⟩ := exists_coe_abs_le_half T z
  have hneg : |-x| ≤ T / 2 := by rwa [abs_neg]
  rw [← coe_neg, helmholtzGreenKernel_coe_of_abs_le hneg, helmholtzGreenKernel_coe_of_abs_le hx,
    abs_neg]

/-- Symmetric difference invariance $G_T(x - y) = G_T(y - x)$. -/
theorem helmholtzGreenKernel_sub_comm (T : ℝ) [Fact (0 < T)] (x y : AddCircle T) :
    helmholtzGreenKernel T (x - y) = helmholtzGreenKernel T (y - x) := by
  rw [← neg_sub y x, helmholtzGreenKernel_neg]

/-- Sharp global positive lower bound $(2 \sinh(T / 2))^{-1} \le G_T(z)$ on `AddCircle T`. -/
theorem one_div_two_sinh_le_helmholtzGreenKernel (T : ℝ) [Fact (0 < T)] (z : AddCircle T) :
    1 / (2 * Real.sinh (T / 2)) ≤ helmholtzGreenKernel T z := by
  obtain ⟨x, hx, rfl⟩ := exists_coe_abs_le_half T z
  rw [helmholtzGreenKernel_coe_of_abs_le hx]
  exact div_le_div_of_nonneg_right (Real.one_le_cosh (T / 2 - |x|)) (two_sinh_half_pos T).le

/-- Strict pointwise positivity $0 < G_T(z)$ everywhere on `AddCircle T`. -/
theorem helmholtzGreenKernel_pos (T : ℝ) [Fact (0 < T)] (z : AddCircle T) :
    0 < helmholtzGreenKernel T z :=
  lt_of_lt_of_le (div_pos one_pos (two_sinh_half_pos T))
    (one_div_two_sinh_le_helmholtzGreenKernel T z)

/-- Pointwise nonnegativity $0 \le G_T(z)$ on `AddCircle T`. -/
theorem helmholtzGreenKernel_nonneg (T : ℝ) [Fact (0 < T)] (z : AddCircle T) :
    0 ≤ helmholtzGreenKernel T z :=
  (helmholtzGreenKernel_pos T z).le

/-- Sharp global upper bound $G_T(z) \le \frac{\cosh(T / 2)}{2 \sinh(T / 2)} = G_T(0)$ on
`AddCircle T`. -/
theorem helmholtzGreenKernel_le (T : ℝ) [Fact (0 < T)] (z : AddCircle T) :
    helmholtzGreenKernel T z ≤ Real.cosh (T / 2) / (2 * Real.sinh (T / 2)) := by
  obtain ⟨x, hx, rfl⟩ := exists_coe_abs_le_half T z
  rw [helmholtzGreenKernel_coe_of_abs_le hx]
  refine div_le_div_of_nonneg_right (Real.cosh_le_cosh.mpr ?_) (two_sinh_half_pos T).le
  have hnonneg : 0 ≤ T / 2 - |x| := sub_nonneg.mpr hx
  rw [abs_of_nonneg hnonneg, abs_of_pos (half_period_pos T)]
  exact sub_le_self (T / 2) (abs_nonneg x)

/-- Classical first derivative of $x \mapsto G_T(x)$ on the open fundamental interval $(0, T)$. -/
theorem hasDerivAt_helmholtzGreenKernel_coe {T : ℝ} [Fact (0 < T)] {x : ℝ} (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fun t : ℝ ↦ helmholtzGreenKernel T (t : AddCircle T))
      (-Real.sinh (T / 2 - x) / (2 * Real.sinh (T / 2))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ T / 2 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (T / 2)
  have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (T / 2 - t) / (2 * Real.sinh (T / 2)))
      (-Real.sinh (T / 2 - x) / (2 * Real.sinh (T / 2))) x := by
    convert hlin.cosh.div_const (2 * Real.sinh (T / 2)) using 1
    ring
  refine hcosh.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact helmholtzGreenKernel_coe_of_mem_Icc_zero (Ioo_subset_Icc_self ht)

/-- Classical second derivative of $x \mapsto G_T(x)$ on $(0, T)$, showing $G_T'' = G_T$. -/
theorem hasDerivAt_helmholtzGreenKernel_deriv_coe {T : ℝ} [Fact (0 < T)] {x : ℝ}
    (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fun t : ℝ ↦ -Real.sinh (T / 2 - t) / (2 * Real.sinh (T / 2)))
      (helmholtzGreenKernel T (x : AddCircle T)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ T / 2 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (T / 2)
  rw [helmholtzGreenKernel_coe_of_mem_Icc_zero (Ioo_subset_Icc_self hx)]
  convert hlin.sinh.neg.div_const (2 * Real.sinh (T / 2)) using 1
  ring

/-- Pointwise homogeneous Helmholtz equation $(1 - \partial_x^2) G_T(x) = 0$ away from the source
at $0 \in \mathrm{AddCircle}(T)$. -/
theorem helmholtzGreenKernel_sub_second_deriv_eq_zero {T : ℝ} [Fact (0 < T)] {x : ℝ}
    (hx : x ∈ Ioo 0 T) :
    helmholtzGreenKernel T (x : AddCircle T) -
      deriv (deriv (fun t : ℝ ↦ helmholtzGreenKernel T (t : AddCircle T))) x = 0 := by
  have hderiv_eq :
      deriv (fun t : ℝ ↦ helmholtzGreenKernel T (t : AddCircle T)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ -Real.sinh (T / 2 - t) / (2 * Real.sinh (T / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hasDerivAt_helmholtzGreenKernel_coe ht).deriv
  have hsecond :
      HasDerivAt (deriv (fun t : ℝ ↦ helmholtzGreenKernel T (t : AddCircle T)))
        (helmholtzGreenKernel T (x : AddCircle T)) x :=
    (hasDerivAt_helmholtzGreenKernel_deriv_coe hx).congr_of_eventuallyEq hderiv_eq
  rw [hsecond.deriv, sub_self]

/-- Unit total mass $\int_{\mathrm{AddCircle}(T)} G_T(z)\,dz = 1$ with respect to `volume`. -/
@[simp, grind =]
theorem integral_helmholtzGreenKernel (T : ℝ) [hT : Fact (0 < T)] :
    ∫ z : AddCircle T, helmholtzGreenKernel T z = 1 := by
  rw [← AddCircle.intervalIntegral_preimage T (-T / 2) (helmholtzGreenKernel T)]
  have hright : -T / 2 + T = T / 2 := by ring
  rw [hright]
  have hcongr :
      (∫ x in (-T / 2)..(T / 2), helmholtzGreenKernel T (x : AddCircle T)) =
        ∫ x in (-T / 2)..(T / 2), Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith [hT.out])] at hx
    exact helmholtzGreenKernel_coe_of_abs_le
      (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  rw [hcongr]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2))) volume (-T / 2) 0 :=
    (continuous_helmholtzProfile T).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2))) volume 0 (T / 2) :=
    (continuous_helmholtzProfile T).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hsh0 : Real.sinh (T / 2) ≠ 0 := (sinh_half_pos T).ne'
  have hleft_int :
      (∫ x in (-T / 2)..0, Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2))) = 1 / 2 := by
    have hcongr_l :
        (∫ x in (-T / 2)..0, Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2))) =
          ∫ x in (-T / 2)..0, Real.cosh (T / 2 + x) / (2 * Real.sinh (T / 2)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by linarith [hT.out])] at hx
      rw [abs_of_nonpos hx.2, sub_neg_eq_add]
    rw [hcongr_l]
    have hderiv_l : ∀ x ∈ uIcc (-T / 2) 0,
        HasDerivAt (fun t : ℝ ↦ Real.sinh (T / 2 + t) / (2 * Real.sinh (T / 2)))
          (Real.cosh (T / 2 + x) / (2 * Real.sinh (T / 2))) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ ↦ T / 2 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (T / 2)
      convert hlin.sinh.div_const (2 * Real.sinh (T / 2)) using 1
      ring
    have hint_l : IntervalIntegrable
        (fun x : ℝ ↦ Real.cosh (T / 2 + x) / (2 * Real.sinh (T / 2))) volume (-T / 2) 0 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Real.cosh (T / 2 + x) / (2 * Real.sinh (T / 2))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_l hint_l]
    have hsum : T / 2 + -T / 2 = 0 := by ring
    rw [add_zero, hsum, Real.sinh_zero, zero_div, sub_zero]
    field_simp [hsh0]
  have hright_int :
      (∫ x in (0 : ℝ)..(T / 2), Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2))) = 1 / 2 := by
    have hcongr_r :
        (∫ x in (0 : ℝ)..(T / 2), Real.cosh (T / 2 - |x|) / (2 * Real.sinh (T / 2))) =
          ∫ x in (0 : ℝ)..(T / 2), Real.cosh (T / 2 - x) / (2 * Real.sinh (T / 2)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (half_period_pos T).le] at hx
      rw [abs_of_nonneg hx.1]
    rw [hcongr_r]
    have hderiv_r : ∀ x ∈ uIcc (0 : ℝ) (T / 2),
        HasDerivAt (fun t : ℝ ↦ -Real.sinh (T / 2 - t) / (2 * Real.sinh (T / 2)))
          (Real.cosh (T / 2 - x) / (2 * Real.sinh (T / 2))) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ ↦ T / 2 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (T / 2)
      convert hlin.sinh.neg.div_const (2 * Real.sinh (T / 2)) using 1
      ring
    have hint_r : IntervalIntegrable
        (fun x : ℝ ↦ Real.cosh (T / 2 - x) / (2 * Real.sinh (T / 2))) volume 0 (T / 2) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Real.cosh (T / 2 - x) / (2 * Real.sinh (T / 2))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r hint_r]
    rw [sub_self, Real.sinh_zero, neg_zero, zero_div, zero_sub, sub_zero, neg_div, neg_neg]
    field_simp [hsh0]
  rw [hleft_int, hright_int]
  norm_num

/-- Normalized Haar integral
$\int_{\mathrm{AddCircle}(T)} G_T(z)\,d\mu_{\mathrm{Haar}}(z) = T^{-1}$. -/
@[simp, grind =]
theorem integral_haarAddCircle_helmholtzGreenKernel (T : ℝ) [Fact (0 < T)] :
    ∫ z : AddCircle T, helmholtzGreenKernel T z ∂haarAddCircle = T⁻¹ := by
  rw [integral_haarAddCircle, integral_helmholtzGreenKernel, smul_eq_mul, mul_one]

end KernelProperties

/-! ### 3. Exact Fourier Coefficients of `helmholtzGreenKernel` -/

section FourierCoefficients

private lemma intervalIntegral_cos_mul_cosh_sub (L ω : ℝ) :
    ∫ x in (0 : ℝ)..L, Real.cos (ω * x) * Real.cosh (L - x) =
      (ω * Real.sin (ω * L) + Real.sinh L) / (1 + ω ^ 2) := by
  have hden : 0 < 1 + ω ^ 2 := by positivity
  let F : ℝ → ℝ := fun x ↦
    (ω * Real.sin (ω * x) * Real.cosh (L - x) - Real.cos (ω * x) * Real.sinh (L - x)) /
      (1 + ω ^ 2)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt F (Real.cos (ω * x) * Real.cosh (L - x)) x := by
    intro x _
    have hωx : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have hLx : HasDerivAt (fun t : ℝ ↦ L - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub L
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (Real.cos (ω * x) * ω) x :=
      hωx.sin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x :=
      hωx.cos
    have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (L - t)) (Real.sinh (L - x) * (-1)) x :=
      hLx.cosh
    have hsinh : HasDerivAt (fun t : ℝ ↦ Real.sinh (L - t)) (Real.cosh (L - x) * (-1)) x :=
      hLx.sinh
    have hnum : HasDerivAt
        (fun t : ℝ ↦ ω * Real.sin (ω * t) * Real.cosh (L - t) -
          Real.cos (ω * t) * Real.sinh (L - t))
        ((1 + ω ^ 2) * (Real.cos (ω * x) * Real.cosh (L - x))) x := by
      convert ((hsin.const_mul ω).mul hcosh).sub (hcos.mul hsinh) using 1
      ring
    convert hnum.div_const (1 + ω ^ 2) using 1
    field_simp [hden.ne']
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (ω * x) * Real.cosh (L - x)) volume 0 L :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (ω * x) * Real.cosh (L - x)).intervalIntegrable
      0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, Real.cosh_zero, Real.sinh_zero, mul_zero, Real.sin_zero, Real.cos_zero,
    sub_zero]
  ring

private lemma fourier_neg_coe_add_neg_coe {T : ℝ} (n : ℤ) (x : ℝ) :
    @fourier T (-n) (x : AddCircle T) + @fourier T (-n) ((-x : ℝ) : AddCircle T) =
      2 * (Real.cos (2 * Real.pi * (n : ℝ) / T * x) : ℂ) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  set θ : ℝ := 2 * Real.pi * (n : ℝ) / T * x
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / (T : ℂ) =
      ((-θ : ℝ) : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * ((-x : ℝ) : ℂ) / (T : ℂ) =
      (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Exact Fourier coefficients of `helmholtzGreenKernel T` on `AddCircle T` (with respect to
`haarAddCircle`):
$$\widehat{G_T}(n) = \frac{1}{T \bigl(1 + (2 \pi n / T)^2\bigr)} \qquad (n \in \mathbb{Z}).$$ -/
theorem fourierCoeff_helmholtzGreenKernel (T : ℝ) [hT : Fact (0 < T)] (n : ℤ) :
    fourierCoeff (fun z : AddCircle T ↦ (helmholtzGreenKernel T z : ℂ)) n =
      (((T * (1 + (2 * Real.pi * (n : ℝ) / T) ^ 2))⁻¹ : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ n (-T / 2)]
  have hright : -T / 2 + T = T / 2 := by ring
  rw [hright]
  let g : ℝ → ℂ := fun x ↦
    @fourier T (-n) (x : AddCircle T) * (helmholtzGreenKernel T (x : AddCircle T) : ℂ)
  change (1 / T) • (∫ x in (-T / 2)..(T / 2), g x) = _
  have hg_cont : Continuous g := by
    refine Continuous.mul ?_ ?_
    · exact (fourier (-n)).continuous.comp (AddCircle.continuous_mk' T)
    · exact Complex.continuous_ofReal.comp
        ((helmholtzGreenKernel T).continuous.comp (AddCircle.continuous_mk' T))
  have hg_neg_cont : Continuous (fun x : ℝ ↦ g (-x)) := hg_cont.comp continuous_neg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (-T / 2) 0) (hg_cont.intervalIntegrable 0 (T / 2))]
  have hcomp_neg : (∫ x in (-T / 2)..0, g x) = ∫ x in (0 : ℝ)..(T / 2), g (-x) := by
    have h := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := T / 2)
    have hneg_half : -(T / 2) = -T / 2 := by ring
    rwa [neg_zero, hneg_half, eq_comm] at h
  rw [hcomp_neg, ← intervalIntegral.integral_add
    (hg_neg_cont.intervalIntegrable 0 (T / 2)) (hg_cont.intervalIntegrable 0 (T / 2))]
  set ω : ℝ := 2 * Real.pi * (n : ℝ) / T
  have hcongr :
      (∫ x in (0 : ℝ)..(T / 2), (g (-x) + g x)) =
        ∫ x in (0 : ℝ)..(T / 2),
          (((Real.sinh (T / 2))⁻¹ *
              (Real.cos (ω * x) * Real.cosh (T / 2 - x)) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (half_period_pos T).le] at hx
    have habs : |x| ≤ T / 2 := abs_le.mpr ⟨by linarith [hx.1, hT.out], hx.2⟩
    have heven : helmholtzGreenKernel T ((-x : ℝ) : AddCircle T) =
        helmholtzGreenKernel T (x : AddCircle T) := by
      rw [coe_neg, helmholtzGreenKernel_neg]
    dsimp only [g]
    rw [heven, ← add_mul, add_comm (@fourier T (-n) ((-x : ℝ) : AddCircle T)),
      fourier_neg_coe_add_neg_coe, helmholtzGreenKernel_coe_of_abs_le habs, abs_of_nonneg hx.1]
    have hfreq : 2 * Real.pi * (n : ℝ) / T * x = ω * x := rfl
    rw [hfreq]
    have hsh := (sinh_half_pos T).ne'
    push_cast
    field_simp [hsh]
  rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_mul_cosh_sub (T / 2) ω]
  have hω_half : ω * (T / 2) = (n : ℝ) * Real.pi := by
    simp only [ω]
    have hT0 := hT.out.ne'
    field_simp [hT0]
  rw [hω_half, Real.sin_int_mul_pi, mul_zero, zero_add, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have hT0 := hT.out.ne'
  have hsh := (sinh_half_pos T).ne'
  have hden : (1 : ℝ) + ω ^ 2 ≠ 0 := by positivity
  field_simp [hT0, hsh, hden]

/-- Specialization of `fourierCoeff_helmholtzGreenKernel` to period $T = 2\pi$:
$$\widehat{G_{2\pi}}(n) = \frac{1}{2 \pi (1 + n^2)} \qquad (n \in \mathbb{Z}).$$ -/
theorem fourierCoeff_helmholtzGreenKernel_two_pi (n : ℤ) :
    fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦ (helmholtzGreenKernel (2 * Real.pi) z : ℂ))
      n = (((2 * Real.pi * (1 + (n : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) := by
  rw [fourierCoeff_helmholtzGreenKernel (2 * Real.pi) n]
  have hfreq : 2 * Real.pi * (n : ℝ) / (2 * Real.pi) = (n : ℝ) := by
    field_simp [Real.two_pi_pos.ne']
  rw [hfreq]

end FourierCoefficients

/-! ### 4. Periodic Green Convolution, Multiplier Identity, and Positivity Rigidity -/

section GreenConvolution

/-- Periodic Helmholtz Green convolution on `AddCircle T` with respect to `volume`:
$$(G_T * q)(x) = \int_{\mathrm{AddCircle}(T)} G_T(x - y)\,q(y)\,dy.$$ -/
def helmholtzGreenConv (T : ℝ) [Fact (0 < T)] (q : AddCircle T → ℝ) (x : AddCircle T) : ℝ :=
  ∫ y : AddCircle T, helmholtzGreenKernel T (x - y) * q y

/-- Definitional unfolding of `helmholtzGreenConv`. -/
theorem helmholtzGreenConv_def (T : ℝ) [Fact (0 < T)] (q : AddCircle T → ℝ) (x : AddCircle T) :
    helmholtzGreenConv T q x = ∫ y : AddCircle T, helmholtzGreenKernel T (x - y) * q y := by
  rfl

/-- For any integrable $q : \mathrm{AddCircle}(T) \to \mathbb{R}$, the convolution integrand
$y \mapsto G_T(x - y) q(y)$ is integrable with respect to `volume`. -/
theorem integrable_helmholtzGreenKernel_mul {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hq : Integrable q volume) (x : AddCircle T) :
    Integrable (fun y : AddCircle T ↦ helmholtzGreenKernel T (x - y) * q y) volume := by
  refine hq.bdd_mul (c := Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) ?_
    (ae_of_all volume fun y ↦ ?_)
  · exact ((helmholtzGreenKernel T).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (helmholtzGreenKernel_pos T (x - y))]
    exact helmholtzGreenKernel_le T (x - y)

private lemma integral_helmholtzGreenKernel_sub_left (T : ℝ) [Fact (0 < T)] (x : AddCircle T) :
    ∫ y : AddCircle T, helmholtzGreenKernel T (x - y) = 1 := by
  have heq : (fun y : AddCircle T ↦ helmholtzGreenKernel T (x - y)) =
      fun y : AddCircle T ↦ helmholtzGreenKernel T (y - x) :=
    funext fun y ↦ helmholtzGreenKernel_sub_comm T x y
  rw [heq, integral_sub_right_eq_self (helmholtzGreenKernel T) x, integral_helmholtzGreenKernel]

/-- Convolution with the zero function is identically zero. -/
@[simp, grind =]
theorem helmholtzGreenConv_zero (T : ℝ) [Fact (0 < T)] (x : AddCircle T) :
    helmholtzGreenConv T 0 x = 0 := by
  simp [helmholtzGreenConv_def]

/-- Constant preservation $(G_T * c)(x) = c$ on `AddCircle T`. -/
@[simp]
theorem helmholtzGreenConv_const (T : ℝ) [Fact (0 < T)] (c : ℝ) (x : AddCircle T) :
    helmholtzGreenConv T (fun _ ↦ c) x = c := by
  rw [helmholtzGreenConv_def, integral_mul_const, integral_helmholtzGreenKernel_sub_left, one_mul]

/-- Scalar homogeneity of `helmholtzGreenConv`. -/
theorem helmholtzGreenConv_smul (T : ℝ) [Fact (0 < T)] (c : ℝ) (q : AddCircle T → ℝ)
    (x : AddCircle T) :
    helmholtzGreenConv T (c • q) x = c * helmholtzGreenConv T q x := by
  simp only [helmholtzGreenConv_def, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all volume fun y ↦ by ring)

/-- Negation equivariance of `helmholtzGreenConv`. -/
theorem helmholtzGreenConv_neg (T : ℝ) [Fact (0 < T)] (q : AddCircle T → ℝ) (x : AddCircle T) :
    helmholtzGreenConv T (-q) x = -helmholtzGreenConv T q x := by
  simpa using helmholtzGreenConv_smul T (-1) q x

/-- Additivity of `helmholtzGreenConv` on integrable inputs. -/
theorem helmholtzGreenConv_add {T : ℝ} [Fact (0 < T)] {q₁ q₂ : AddCircle T → ℝ}
    (hq₁ : Integrable q₁ volume) (hq₂ : Integrable q₂ volume) (x : AddCircle T) :
    helmholtzGreenConv T (q₁ + q₂) x =
      helmholtzGreenConv T q₁ x + helmholtzGreenConv T q₂ x := by
  simp only [helmholtzGreenConv_def, Pi.add_apply, mul_add]
  exact integral_add (integrable_helmholtzGreenKernel_mul hq₁ x)
    (integrable_helmholtzGreenKernel_mul hq₂ x)

/-- Subtractivity of `helmholtzGreenConv` on integrable inputs. -/
theorem helmholtzGreenConv_sub {T : ℝ} [Fact (0 < T)] {q₁ q₂ : AddCircle T → ℝ}
    (hq₁ : Integrable q₁ volume) (hq₂ : Integrable q₂ volume) (x : AddCircle T) :
    helmholtzGreenConv T (q₁ - q₂) x =
      helmholtzGreenConv T q₁ x - helmholtzGreenConv T q₂ x := by
  simp only [helmholtzGreenConv_def, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_helmholtzGreenKernel_mul hq₁ x)
    (integrable_helmholtzGreenKernel_mul hq₂ x)

/-- Order-preservation: almost-everywhere nonnegative data produce nonnegative Green
convolutions. -/
theorem helmholtzGreenConv_nonneg {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hnonneg : 0 ≤ᵐ[volume] q) (x : AddCircle T) :
    0 ≤ helmholtzGreenConv T q x := by
  rw [helmholtzGreenConv_def]
  exact integral_nonneg_of_ae
    (hnonneg.mono fun y hy ↦ mul_nonneg (helmholtzGreenKernel_nonneg T (x - y)) hy)

/-- Monotonicity of `helmholtzGreenConv` under almost-everywhere pointwise inequality. -/
theorem helmholtzGreenConv_mono {T : ℝ} [Fact (0 < T)] {q₁ q₂ : AddCircle T → ℝ}
    (hq₁ : Integrable q₁ volume) (hq₂ : Integrable q₂ volume) (hle : q₁ ≤ᵐ[volume] q₂)
    (x : AddCircle T) :
    helmholtzGreenConv T q₁ x ≤ helmholtzGreenConv T q₂ x := by
  rw [helmholtzGreenConv_def, helmholtzGreenConv_def]
  exact integral_mono_ae (integrable_helmholtzGreenKernel_mul hq₁ x)
    (integrable_helmholtzGreenKernel_mul hq₂ x)
    (hle.mono fun y hy ↦ mul_le_mul_of_nonneg_left hy (helmholtzGreenKernel_nonneg T (x - y)))

/-- Uniform $L^1 \to L^\infty$ bound
$|(G_T * q)(x)| \le \frac{\cosh(T / 2)}{2 \sinh(T / 2)} \int |q|$. -/
theorem abs_helmholtzGreenConv_le {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hq : Integrable q volume) (x : AddCircle T) :
    |helmholtzGreenConv T q x| ≤
      (Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) * ∫ y : AddCircle T, |q y| := by
  rw [helmholtzGreenConv_def, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (integrable_helmholtzGreenKernel_mul hq x).norm
    (hq.norm.const_mul _) fun y ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (helmholtzGreenKernel_pos T (x - y))]
  exact mul_le_mul_of_nonneg_right (helmholtzGreenKernel_le T (x - y)) (abs_nonneg (q y))

/-- Continuity of `helmholtzGreenConv T q` on `AddCircle T` for any integrable $q$. -/
theorem continuous_helmholtzGreenConv {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hq : Integrable q volume) :
    Continuous (helmholtzGreenConv T q) := by
  let M : ℝ := Real.cosh (T / 2) / (2 * Real.sinh (T / 2))
  refine continuous_of_dominated
    (fun x ↦ (integrable_helmholtzGreenKernel_mul hq x).aestronglyMeasurable)
    (fun x ↦ ae_of_all volume fun y ↦ ?_) (hq.norm.const_mul M)
    (ae_of_all volume fun y ↦ ?_)
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (helmholtzGreenKernel_pos T (x - y))]
    exact mul_le_mul_of_nonneg_right (helmholtzGreenKernel_le T (x - y)) (norm_nonneg (q y))
  · exact ((helmholtzGreenKernel T).continuous.comp
      (continuous_id.sub continuous_const)).mul continuous_const

private lemma integrable_prod_helmholtzGreenKernel_mul {T : ℝ} [Fact (0 < T)]
    {q : AddCircle T → ℝ} (hq : Integrable q volume) :
    Integrable (uncurry fun x y : AddCircle T ↦ helmholtzGreenKernel T (x - y) * q y)
      (volume.prod volume) := by
  refine (hq.comp_snd volume).bdd_mul (c := Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) ?_
    (ae_of_all (volume.prod volume) fun p ↦ ?_)
  · exact ((helmholtzGreenKernel T).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (helmholtzGreenKernel_pos T (p.1 - p.2))]
    exact helmholtzGreenKernel_le T (p.1 - p.2)

/-- Integrability of `helmholtzGreenConv T q` with respect to `volume` for integrable $q$. -/
theorem integrable_helmholtzGreenConv {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hq : Integrable q volume) :
    Integrable (helmholtzGreenConv T q) volume :=
  (integrable_prod_helmholtzGreenKernel_mul hq).integral_prod_left

/-- Conservation of integral $\int (G_T * q) = \int q$ on `AddCircle T`. -/
theorem integral_helmholtzGreenConv {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hq : Integrable q volume) :
    ∫ x : AddCircle T, helmholtzGreenConv T q x = ∫ y : AddCircle T, q y := by
  simp only [helmholtzGreenConv_def]
  rw [integral_integral_swap (integrable_prod_helmholtzGreenKernel_mul hq)]
  refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
  dsimp only
  rw [integral_mul_const, integral_sub_right_eq_self (helmholtzGreenKernel T) y,
    integral_helmholtzGreenKernel, one_mul]

/-- Young's $L^1$ contraction inequality $\int |G_T * q| \le \int |q|$ on `AddCircle T`. -/
theorem integral_abs_helmholtzGreenConv_le {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hq : Integrable q volume) :
    ∫ x : AddCircle T, |helmholtzGreenConv T q x| ≤ ∫ y : AddCircle T, |q y| := by
  rw [← integral_helmholtzGreenConv hq.abs]
  refine integral_mono (integrable_helmholtzGreenConv hq).abs
    (integrable_helmholtzGreenConv hq.abs) fun x ↦ ?_
  rw [helmholtzGreenConv_def, helmholtzGreenConv_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (integrable_helmholtzGreenKernel_mul hq x).norm
    (integrable_helmholtzGreenKernel_mul hq.abs x) fun y ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (helmholtzGreenKernel_pos T (x - y))]

private lemma fourier_map_add {T : ℝ} (m : ℤ) (x y : AddCircle T) :
    @fourier T m (x + y) = @fourier T m x * @fourier T m y := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

private lemma integral_fourier_mul_helmholtzGreenKernel_sub (T : ℝ) [hT : Fact (0 < T)]
    (n : ℤ) (y : AddCircle T) :
    (∫ x : AddCircle T, @fourier T (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)) =
      (((1 + (2 * Real.pi * (n : ℝ) / T) ^ 2)⁻¹ : ℝ) : ℂ) * @fourier T (-n) y := by
  rw [← integral_add_right_eq_self
    (fun x : AddCircle T ↦ @fourier T (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)) y]
  have hshift :
      (fun x : AddCircle T ↦ @fourier T (-n) (x + y) *
          (helmholtzGreenKernel T (x + y - y) : ℂ)) =
        fun x : AddCircle T ↦
          @fourier T (-n) y * (@fourier T (-n) x * (helmholtzGreenKernel T x : ℂ)) := by
    ext x
    rw [add_sub_cancel_right, fourier_map_add]
    ring
  rw [hshift, integral_const_mul]
  have hcoeff :
      (∫ x : AddCircle T, @fourier T (-n) x * (helmholtzGreenKernel T x : ℂ)) =
        (T : ℂ) * fourierCoeff (fun x : AddCircle T ↦ (helmholtzGreenKernel T x : ℂ)) n := by
    rw [fourierCoeff, integral_haarAddCircle, Complex.real_smul]
    have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
    simp only [smul_eq_mul, Complex.ofReal_inv]
    field_simp [hT0]
  rw [hcoeff, fourierCoeff_helmholtzGreenKernel T n]
  have hT0 := hT.out.ne'
  have hden : (1 : ℝ) + (2 * Real.pi * (n : ℝ) / T) ^ 2 ≠ 0 := by positivity
  rw [mul_comm (@fourier T (-n) y)]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp [hT0, hden]

/-- Exact Fourier multiplier identity for `helmholtzGreenConv T`: for every integrable
$q : \mathrm{AddCircle}(T) \to \mathbb{R}$ and $n \in \mathbb{Z}$,
$$\widehat{G_T * q}(n) = \bigl(1 + (2 \pi n / T)^2\bigr)^{-1} \widehat{q}(n).$$ -/
theorem fourierCoeff_helmholtzGreenConv {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hq : Integrable q volume) (n : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ (helmholtzGreenConv T q x : ℂ)) n =
      (((1 + (2 * Real.pi * (n : ℝ) / T) ^ 2)⁻¹ : ℝ) : ℂ) *
        fourierCoeff (fun x : AddCircle T ↦ (q x : ℂ)) n := by
  rw [fourierCoeff, fourierCoeff, integral_haarAddCircle, integral_haarAddCircle,
    Complex.real_smul, Complex.real_smul]
  have hqC : Integrable (fun y : AddCircle T ↦ (q y : ℂ)) volume := hq.ofReal
  have hF_int :
      Integrable
        (uncurry fun x y : AddCircle T ↦
          (@fourier T (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)) * (q y : ℂ))
        (volume.prod volume) := by
    refine (hqC.comp_snd volume).bdd_mul (c := Real.cosh (T / 2) / (2 * Real.sinh (T / 2))) ?_
      (ae_of_all (volume.prod volume) fun p ↦ ?_)
    · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ ?_)
      · exact (fourier (-n)).continuous.comp continuous_fst
      · exact Complex.continuous_ofReal.comp
          ((helmholtzGreenKernel T).continuous.comp (continuous_fst.sub continuous_snd))
    · rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (helmholtzGreenKernel_pos T (p.1 - p.2))]
      exact helmholtzGreenKernel_le T (p.1 - p.2)
  have hinner :
      (∫ x : AddCircle T, @fourier T (-n) x • (helmholtzGreenConv T q x : ℂ)) =
        ∫ x : AddCircle T, ∫ y : AddCircle T,
          (@fourier T (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)) * (q y : ℂ) := by
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, helmholtzGreenConv_def, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
    dsimp only
    push_cast
    ring
  rw [hinner, integral_integral_swap hF_int]
  have houter :
      (∫ y : AddCircle T, ∫ x : AddCircle T,
          (@fourier T (-n) x * (helmholtzGreenKernel T (x - y) : ℂ)) * (q y : ℂ)) =
        (((1 + (2 * Real.pi * (n : ℝ) / T) ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ y : AddCircle T, @fourier T (-n) y • (q y : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
    dsimp only
    rw [integral_mul_const, integral_fourier_mul_helmholtzGreenKernel_sub T n y]
    simp only [smul_eq_mul]
    ring
  rw [houter]
  ring

private lemma integral_helmholtzGreenKernel_mul_fourier (T : ℝ) [Fact (0 < T)] (n : ℤ)
    (x : AddCircle T) :
    (∫ y : AddCircle T, (helmholtzGreenKernel T (x - y) : ℂ) * @fourier T n y) =
      (((1 + (2 * Real.pi * (n : ℝ) / T) ^ 2)⁻¹ : ℝ) : ℂ) * @fourier T n x := by
  have heq :
      (fun y : AddCircle T ↦ (helmholtzGreenKernel T (x - y) : ℂ) * @fourier T n y) =
        fun y : AddCircle T ↦ @fourier T (-(-n)) y * (helmholtzGreenKernel T (y - x) : ℂ) := by
    ext y
    rw [neg_neg, helmholtzGreenKernel_sub_comm T x y, mul_comm]
  rw [heq, integral_fourier_mul_helmholtzGreenKernel_sub T (-n) x]
  have hsq : (2 * Real.pi * ((-n : ℤ) : ℝ) / T) ^ 2 = (2 * Real.pi * (n : ℝ) / T) ^ 2 := by
    push_cast
    ring
  rw [neg_neg, hsq]

/-- Eigenmode action of `helmholtzGreenConv T` on the real part of the $n$-th Fourier character. -/
theorem helmholtzGreenConv_fourier_re (T : ℝ) [Fact (0 < T)] (n : ℤ) (x : AddCircle T) :
    helmholtzGreenConv T (fun y : AddCircle T ↦ (@fourier T n y).re) x =
      (1 + (2 * Real.pi * (n : ℝ) / T) ^ 2)⁻¹ * (@fourier T n x).re := by
  have hint : Integrable (fun y : AddCircle T ↦
      (helmholtzGreenKernel T (x - y) : ℂ) * @fourier T n y) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (Complex.continuous_ofReal.comp ((helmholtzGreenKernel T).continuous.comp
      (continuous_const.sub continuous_id))).mul (fourier n).continuous
  have hre :
      (∫ y : AddCircle T, ((helmholtzGreenKernel T (x - y) : ℂ) * @fourier T n y).re) =
        ((((1 + (2 * Real.pi * (n : ℝ) / T) ^ 2)⁻¹ : ℝ) : ℂ) * @fourier T n x).re := by
    have hclm := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hclm
    rw [hclm, integral_helmholtzGreenKernel_mul_fourier T n x]
  simp_rw [Complex.re_ofReal_mul] at hre
  exact hre

/-- Eigenmode action of `helmholtzGreenConv T` on the imaginary part of the $n$-th Fourier
character. -/
theorem helmholtzGreenConv_fourier_im (T : ℝ) [Fact (0 < T)] (n : ℤ) (x : AddCircle T) :
    helmholtzGreenConv T (fun y : AddCircle T ↦ (@fourier T n y).im) x =
      (1 + (2 * Real.pi * (n : ℝ) / T) ^ 2)⁻¹ * (@fourier T n x).im := by
  have hint : Integrable (fun y : AddCircle T ↦
      (helmholtzGreenKernel T (x - y) : ℂ) * @fourier T n y) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (Complex.continuous_ofReal.comp ((helmholtzGreenKernel T).continuous.comp
      (continuous_const.sub continuous_id))).mul (fourier n).continuous
  have him :
      (∫ y : AddCircle T, ((helmholtzGreenKernel T (x - y) : ℂ) * @fourier T n y).im) =
        ((((1 + (2 * Real.pi * (n : ℝ) / T) ^ 2)⁻¹ : ℝ) : ℂ) * @fourier T n x).im := by
    have hclm := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply] at hclm
    rw [hclm, integral_helmholtzGreenKernel_mul_fourier T n x]
  simp_rw [Complex.im_ofReal_mul] at him
  exact him

/-- Concrete mode evaluation on `AddCircle (2 * Real.pi)`: applying `helmholtzGreenConv (2 * π)`
to the fundamental cosine mode $y \mapsto \mathrm{Re}(e^{iy}) = \cos y$ yields
$\frac{1}{2} \cos \theta$ at every $\theta \in \mathbb{R}$. -/
theorem helmholtzGreenConv_two_pi_cos (θ : ℝ) :
    helmholtzGreenConv (2 * Real.pi)
      (fun y : AddCircle (2 * Real.pi) ↦ (@fourier (2 * Real.pi) 1 y).re)
      (θ : AddCircle (2 * Real.pi)) = (1 / 2) * Real.cos θ := by
  rw [helmholtzGreenConv_fourier_re]
  have hfreq : 2 * Real.pi * ((1 : ℤ) : ℝ) / (2 * Real.pi) = 1 := by
    push_cast
    field_simp [Real.two_pi_pos.ne']
  have hre : (@fourier (2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi))).re = Real.cos θ := by
    rw [fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
      push_cast at h2pi ⊢
      field_simp [h2pi]
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im]
    ring
  rw [hfreq, hre]
  norm_num

/-- Concrete mode evaluation on `AddCircle (2 * Real.pi)`: applying `helmholtzGreenConv (2 * π)`
to the fundamental sine mode $y \mapsto \mathrm{Im}(e^{iy}) = \sin y$ yields
$\frac{1}{2} \sin \theta$ at every $\theta \in \mathbb{R}$. -/
theorem helmholtzGreenConv_two_pi_sin (θ : ℝ) :
    helmholtzGreenConv (2 * Real.pi)
      (fun y : AddCircle (2 * Real.pi) ↦ (@fourier (2 * Real.pi) 1 y).im)
      (θ : AddCircle (2 * Real.pi)) = (1 / 2) * Real.sin θ := by
  rw [helmholtzGreenConv_fourier_im]
  have hfreq : 2 * Real.pi * ((1 : ℤ) : ℝ) / (2 * Real.pi) = 1 := by
    push_cast
    field_simp [Real.two_pi_pos.ne']
  have him : (@fourier (2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi))).im = Real.sin θ := by
    rw [fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
      push_cast at h2pi ⊢
      field_simp [h2pi]
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re]
    ring
  rw [hfreq, him]
  norm_num

/-- Strict positivity rigidity: if an integrable almost-everywhere nonnegative function $q$ on
`AddCircle T` has $(G_T * q)(x_0) = 0$ at even a single point $x_0$, then $q = 0$ almost
everywhere with respect to `volume`. -/
theorem ae_eq_zero_of_helmholtzGreenConv_eq_zero {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hq : Integrable q volume) (hnonneg : 0 ≤ᵐ[volume] q) {x₀ : AddCircle T}
    (hx₀ : helmholtzGreenConv T q x₀ = 0) :
    q =ᵐ[volume] 0 := by
  have hf_int : Integrable (fun y : AddCircle T ↦ helmholtzGreenKernel T (x₀ - y) * q y) volume :=
    integrable_helmholtzGreenKernel_mul hq x₀
  have hf_nonneg :
      0 ≤ᵐ[volume] fun y : AddCircle T ↦ helmholtzGreenKernel T (x₀ - y) * q y :=
    hnonneg.mono fun y hy ↦ mul_nonneg (helmholtzGreenKernel_nonneg T (x₀ - y)) hy
  have hf_zero :
      (fun y : AddCircle T ↦ helmholtzGreenKernel T (x₀ - y) * q y) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hf_nonneg hf_int).mp hx₀
  exact hf_zero.mono fun y hy ↦
    (mul_eq_zero.mp hy).resolve_left (helmholtzGreenKernel_pos T (x₀ - y)).ne'

/-- Pointwise strict positivity rigidity for continuous nonnegative functions: if $q \ge 0$ is
continuous on `AddCircle T` and $(G_T * q)(x_0) = 0$ at a single point $x_0$, then $q(x) = 0$ for
all $x \in \mathrm{AddCircle}(T)$. -/
theorem eq_zero_of_helmholtzGreenConv_eq_zero {T : ℝ} [Fact (0 < T)] {q : AddCircle T → ℝ}
    (hq : Continuous q) (hnonneg : ∀ x, 0 ≤ q x) {x₀ : AddCircle T}
    (hx₀ : helmholtzGreenConv T q x₀ = 0) :
    ∀ x, q x = 0 := by
  have hq_int : Integrable q volume :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace q)
  have hae : q =ᵐ[volume] 0 :=
    ae_eq_zero_of_helmholtzGreenConv_eq_zero hq_int (ae_of_all volume hnonneg) hx₀
  have heq : q = 0 := (hq.ae_eq_iff_eq volume continuous_zero).mp hae
  exact fun x ↦ congrFun heq x

/-- Sharpness of the nonnegativity hypothesis in `eq_zero_of_helmholtzGreenConv_eq_zero`: there
exists a continuous sign-changing function $q \not\equiv 0$ on `AddCircle (2 * Real.pi)` whose
Helmholtz Green convolution vanishes at $\pi / 2$. -/
theorem exists_continuous_nonzero_helmholtzGreenConv_eq_zero :
    ∃ (q : AddCircle (2 * Real.pi) → ℝ) (x₀ : AddCircle (2 * Real.pi)),
      Continuous q ∧ q 0 ≠ 0 ∧ helmholtzGreenConv (2 * Real.pi) q x₀ = 0 := by
  refine ⟨fun y ↦ (@fourier (2 * Real.pi) 1 y).re,
    ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)), ?_, ?_, ?_⟩
  · exact Complex.continuous_re.comp (fourier 1).continuous
  · dsimp only
    rw [fourier_eval_zero, Complex.one_re]
    exact one_ne_zero
  · rw [helmholtzGreenConv_two_pi_cos, Real.cos_pi_div_two, mul_zero]

end GreenConvolution

end PaperLib.AddCircle
