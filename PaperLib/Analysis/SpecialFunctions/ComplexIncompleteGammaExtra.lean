module

public import PaperLib.Analysis.SpecialFunctions.SectorialStirling
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.SectorBounds
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral

/-!
# Complex Upper Incomplete Gamma Function, Tricomi Bridge, and Sectorial Asymptotics

This module develops the complex upper incomplete Gamma function `Complex.slitUpperIncompleteGamma`
($\Gamma(a, z)$) and its regularized form `Complex.regularizedUpperGamma`
($Q(a, z) = \Gamma(a, z) / \Gamma(a)$) on the cut plane `Complex.slitPlane`
($\mathbb{C} \setminus (-\infty, 0]$), together with arbitrary-order sectorial asymptotics for
$\Gamma(a)^{-1}$:

1. **Definition, slit-plane convergence, real bridge, and exact symmetries**: defines
   `Complex.slitUpperIncompleteGamma a z = ∫ t in Set.Ioi 0, (z + t) ^ (a - 1) * exp (-(z + t))`
   and `Complex.regularizedUpperGamma a z = slitUpperIncompleteGamma a z / Complex.Gamma a`,
   establishes integrability for all `a : ℂ` and `z ∈ slitPlane`, bridges to
   `Real.upperIncompleteGamma` and `Real.regularizedUpperGamma` on `(0, ∞)`, evaluates `a = 1`,
   and proves Schwarz reflection.
2. **IBP recurrence, holomorphy, entirety in `a`, and Tricomi complement identity**: proves
   $\Gamma(a + 1, z) = a\,\Gamma(a, z) + z^a e^{-z}$ by integration by parts on `(0, ∞)`, computes
   the $z$-derivative `-z ^ (a - 1) * exp (-z)` on `slitPlane` (`AnalyticOnNhd`), proves entirety
   in the parameter `a` for fixed `z ∈ slitPlane`, and derives the global complement identity
   `regularizedUpperGamma a z = 1 - z ^ a * Complex.tricomiIncompleteGamma a z` for all `a : ℂ`
   and `z ∈ slitPlane`.
3. **Multi-step integration by parts and uniform right-half-plane tail bounds**: iterates the
   parameter recurrence $k$ times and proves the compact-parameter right-half-plane bound
   $\|\Gamma(a, z)\| \le C \|z\|^{\mathrm{Re}\,a - 1}$ for `0 ≤ z.re` and `r₀ ≤ ‖z‖`.
4. **Reciprocal-Gamma Stirling coefficients and sectorial expansion**: defines the rational
   Stirling–Bell coefficients `Complex.recipGammaStirlingCoeff` with exact evaluations
   `1, -1/12, 1/288, 139/51840`, and lifts `Complex.norm_logGamma_sub_stirlingApprox_le` to an
   arbitrary-order sectorial expansion of `(Complex.Gamma a)⁻¹` on `|a.arg| ≤ π - δ`.
5. **Non-tautology and sharpness witnesses**: concrete evaluations at `(1, 1)` and `(2, 1)`,
   non-integrability at `(0, 0)`, totalized pole vanishing of `regularizedUpperGamma` at `-n`, and
   failure of uniform sectorial reciprocal-Gamma asymptotics without angular margin `δ > 0`.

## Main declarations

* `Complex.slitUpperIncompleteGamma`, `Complex.slitUpperIncompleteGamma_def`,
  `Complex.regularizedUpperGamma`, `Complex.regularizedUpperGamma_def`: core definitions.
* `Complex.integrableOn_add_ofReal_cpow_mul_exp_neg`, `Complex.slitUpperIncompleteGamma_ofReal`,
  `Complex.regularizedUpperGamma_ofReal`, `Complex.slitUpperIncompleteGamma_one_left`,
  `Complex.regularizedUpperGamma_one_left`, `Complex.slitUpperIncompleteGamma_conj`,
  `Complex.regularizedUpperGamma_conj`: integrability, real compatibility, `a = 1`, and Schwarz
  reflection.
* `Complex.slitUpperIncompleteGamma_add_one`, `Complex.hasDerivAt_slitUpperIncompleteGamma`,
  `Complex.differentiableOn_slitUpperIncompleteGamma`,
  `Complex.analyticOnNhd_slitUpperIncompleteGamma`,
  `Complex.differentiable_slitUpperIncompleteGamma_left`,
  `Complex.regularizedUpperGamma_eq_one_sub`:
  recurrence, holomorphy, parameter entirety, and Tricomi complement identity.
* `Complex.slitUpperIncompleteGamma_eq_sum_add_remainder`,
  `Complex.exists_norm_slitUpperIncompleteGamma_le_of_re_nonneg`,
  `Complex.exists_norm_slitUpperIncompleteGamma_le_of_re_nonneg_single`: $k$-step IBP and uniform
  right-half-plane bounds.
* `Complex.recipGammaStirlingCoeff`, `Complex.recipGammaStirlingCoeff_def`,
  `Complex.recipGammaStirlingCoeff_zero`, `Complex.recipGammaStirlingCoeff_one`,
  `Complex.recipGammaStirlingCoeff_two`, `Complex.recipGammaStirlingCoeff_three`,
  `Complex.exists_norm_one_div_Gamma_sub_stirling_le`: reciprocal-Gamma Stirling coefficients and
  all-orders sectorial expansion.
* `Complex.slitUpperIncompleteGamma_one_one`, `Complex.regularizedUpperGamma_one_one`,
  `Complex.regularizedUpperGamma_zero_left`, `Complex.regularizedUpperGamma_neg_natCast`,
  `Complex.not_integrableOn_add_ofReal_cpow_mul_exp_neg_zero`,
  `Complex.not_exists_uniform_bound_one_div_Gamma_sub_stirling_all_arg`: concrete and sharpness
  witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace Complex

/-! ### 1. Definitions, integrability, real compatibility, exact values, and Schwarz reflection -/

/-- The complex upper incomplete Gamma function on `Complex.slitPlane`, defined by the shifted
half-line Laplace integral
`Γ(a, z) = ∫ t in Set.Ioi 0, (z + t) ^ (a - 1) * Complex.exp (-(z + t))`. -/
def slitUpperIncompleteGamma (a z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (z + (t : ℂ)) ^ (a - 1) * Complex.exp (-(z + (t : ℂ)))

/-- Unfolding formula for `Complex.slitUpperIncompleteGamma`. -/
theorem slitUpperIncompleteGamma_def (a z : ℂ) :
    slitUpperIncompleteGamma a z =
      ∫ t in Ioi (0 : ℝ), (z + (t : ℂ)) ^ (a - 1) * Complex.exp (-(z + (t : ℂ))) := by
  rfl

/-- The regularized complex upper incomplete Gamma function `Q(a, z) = Γ(a, z) / Γ(a)`.
At the poles `a = -n` (`n : ℕ`), Mathlib's convention `Complex.Gamma (-n) = 0` yields `0`. -/
def regularizedUpperGamma (a z : ℂ) : ℂ :=
  slitUpperIncompleteGamma a z / Complex.Gamma a

/-- Unfolding formula for `Complex.regularizedUpperGamma`. -/
theorem regularizedUpperGamma_def (a z : ℂ) :
    regularizedUpperGamma a z = slitUpperIncompleteGamma a z / Complex.Gamma a := by
  rfl

private lemma add_ofReal_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    z + (t : ℂ) ∈ slitPlane := by
  simpa only [add_comm] using TauCeti.ofReal_add_mem_slitPlane hz ht

private lemma add_ofReal_ne_zero {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    z + (t : ℂ) ≠ 0 :=
  slitPlane_ne_zero (add_ofReal_mem_slitPlane hz ht)

private lemma mem_slitPlane_of_re_nonneg_of_ne_zero {z : ℂ} (hre : 0 ≤ z.re) (hz : z ≠ 0) :
    z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hre.eq_or_lt with h0 | hpos
  · exact Or.inr fun him ↦ hz (Complex.ext h0.symm him)
  · exact Or.inl hpos

private lemma norm_cpow_le_mul_exp_pi (z w : ℂ) :
    ‖z ^ w‖ ≤ ‖z‖ ^ w.re * Real.exp (Real.pi * |w.im|) := by
  refine (Complex.norm_cpow_le z w).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg z) _)
  calc -(z.arg * w.im) ≤ |z.arg * w.im| := neg_le_abs _
    _ = |z.arg| * |w.im| := abs_mul _ _
    _ ≤ Real.pi * |w.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)

private lemma indicator_Ioi_zero_comp_add {E : Type*} [Zero E] (x : ℝ) (g : ℝ → E) :
    (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ g (t + x)) =
      fun t : ℝ ↦ (Ioi x).indicator g (t + x) := by
  ext t
  by_cases ht : (0 : ℝ) < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (mem_Ioi.mpr (by linarith))]
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
      indicator_of_notMem (mem_Ioi.not.mpr (by linarith [not_lt.mp ht]))]

private lemma integrableOn_Ioi_zero_comp_add_iff {E : Type*} [NormedAddCommGroup E]
    (x : ℝ) (g : ℝ → E) :
    IntegrableOn (fun t : ℝ ↦ g (t + x)) (Ioi 0) ↔ IntegrableOn g (Ioi x) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    indicator_Ioi_zero_comp_add]
  exact (measurePreserving_add_right volume x).integrable_comp_emb
    (MeasurableEquiv.addRight x).measurableEmbedding (g := (Ioi x).indicator g)

private lemma integral_Ioi_zero_comp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ) (g : ℝ → E) :
    ∫ t in Ioi (0 : ℝ), g (t + x) = ∫ u in Ioi x, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_zero_comp_add]
  exact integral_add_right_eq_self ((Ioi x).indicator g) x

private lemma integrableOn_exp_neg_Ioi_zero :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := by
  simpa using Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos (s := 1) (x := 0) zero_lt_one le_rfl

private lemma integral_exp_neg_Ioi_zero : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
  have h := Real.upperIncompleteGamma_one_left (x := 0) le_rfl
  rw [Real.upperIncompleteGamma_eq_integral le_rfl, neg_zero, Real.exp_zero] at h
  simpa using h

private lemma integrableOn_one_add_rpow_mul_exp_neg_Ioi_zero (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * (1 + t) ^ r) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ r) (Ioi 1) := by
    simpa [mul_comm] using
      (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := r + 1) (x := 1) zero_lt_one)
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t + 1)) * (t + 1) ^ r) (Ioi 0) :=
    (integrableOn_Ioi_zero_comp_add_iff 1 fun u ↦ Real.exp (-u) * u ^ r).mpr h1
  refine IntegrableOn.congr_fun (h2.const_mul (Real.exp 1)) (fun t _ ↦ ?_) measurableSet_Ioi
  rw [add_comm 1 t, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- For every `a : ℂ` and every `z ∈ slitPlane`, the shifted Laplace integrand
`t ↦ (z + t) ^ (a - 1) * Complex.exp (-(z + t))` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_add_ofReal_cpow_mul_exp_neg (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (z + (t : ℂ)) ^ (a - 1) * Complex.exp (-(z + (t : ℂ))))
      (Ioi 0) := by
  have hmain : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * ((t : ℂ) + z) ^ (a - 1)) (Ioi 0) := by
    rw [TauCeti.integrableOn_mul_ofReal_add_cpow_iff_norm_mul_one_add_rpow hz (a - 1)]
    refine ⟨(by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ))).aestronglyMeasurable,
      (integrableOn_one_add_rpow_mul_exp_neg_Ioi_zero (a.re - 1)).congr_fun
        (fun t _ ↦ by simp [Complex.norm_exp]) measurableSet_Ioi⟩
  refine IntegrableOn.congr_fun (hmain.const_mul (Complex.exp (-z))) (fun t _ ↦ ?_)
    measurableSet_Ioi
  rw [add_comm z (t : ℂ), neg_add, Complex.exp_add]
  ring

/-- Real-axis compatibility for `0 < x` (`a : ℝ`):
`Complex.slitUpperIncompleteGamma a x = (Real.upperIncompleteGamma a x : ℂ)`. -/
@[simp, grind =]
theorem slitUpperIncompleteGamma_ofReal (a : ℝ) {x : ℝ} (hx : 0 < x) :
    slitUpperIncompleteGamma (a : ℂ) (x : ℂ) = (Real.upperIncompleteGamma a x : ℂ) := by
  rw [slitUpperIncompleteGamma_def, Real.upperIncompleteGamma_eq_integral hx.le]
  have hcongr :
      ∫ t in Ioi (0 : ℝ), ((x : ℂ) + (t : ℂ)) ^ ((a : ℂ) - 1) *
          Complex.exp (-((x : ℂ) + (t : ℂ))) =
        ∫ t in Ioi (0 : ℝ),
          ((((t + x) ^ (a - 1) * Real.exp (-(t + x)) : ℝ)) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have htx : 0 ≤ t + x := by linarith
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, add_comm (x : ℂ) (t : ℂ),
      ← Complex.ofReal_add, ← Complex.ofReal_cpow htx, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [hcongr, integral_complex_ofReal, integral_Ioi_zero_comp_add x
    fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)]

/-- Real-axis compatibility for the regularized upper incomplete Gamma function when `0 < a` and
`0 < x`: `Complex.regularizedUpperGamma a x = (Real.regularizedUpperGamma a x : ℂ)`. -/
@[simp, grind =]
theorem regularizedUpperGamma_ofReal {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    regularizedUpperGamma (a : ℂ) (x : ℂ) = (Real.regularizedUpperGamma a x : ℂ) := by
  rw [regularizedUpperGamma_def, slitUpperIncompleteGamma_ofReal a hx, Complex.Gamma_ofReal,
    Real.regularizedUpperGamma_of_pos_left ha, Complex.ofReal_div]

/-- Exact evaluation at `a = 1`: `Complex.slitUpperIncompleteGamma 1 z = Complex.exp (-z)` on
`Complex.slitPlane`. -/
@[simp, grind =]
theorem slitUpperIncompleteGamma_one_left {z : ℂ} (hz : z ∈ slitPlane) :
    slitUpperIncompleteGamma 1 z = Complex.exp (-z) := by
  rw [slitUpperIncompleteGamma_def]
  have hcongr :
      ∫ t in Ioi (0 : ℝ), (z + (t : ℂ)) ^ ((1 : ℂ) - 1) * Complex.exp (-(z + (t : ℂ))) =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-z) * (Real.exp (-t) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [sub_self, Complex.cpow_def_of_ne_zero (add_ofReal_ne_zero hz ht.le), mul_zero,
      Complex.exp_zero, one_mul, neg_add, Complex.exp_add, Complex.ofReal_exp,
      Complex.ofReal_neg]
  rw [hcongr, integral_const_mul, integral_complex_ofReal, integral_exp_neg_Ioi_zero,
    Complex.ofReal_one, mul_one]

/-- Exact evaluation at `a = 1`: `Complex.regularizedUpperGamma 1 z = Complex.exp (-z)` on
`Complex.slitPlane`. -/
@[simp, grind =]
theorem regularizedUpperGamma_one_left {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedUpperGamma 1 z = Complex.exp (-z) := by
  rw [regularizedUpperGamma_def, slitUpperIncompleteGamma_one_left hz, Complex.Gamma_one, div_one]

/-- Schwarz reflection for `Complex.slitUpperIncompleteGamma` on `Complex.slitPlane`:
`slitUpperIncompleteGamma (conj a) (conj z) = conj (slitUpperIncompleteGamma a z)`. -/
@[simp]
theorem slitUpperIncompleteGamma_conj (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    slitUpperIncompleteGamma (conj a) (conj z) = conj (slitUpperIncompleteGamma a z) := by
  rw [slitUpperIncompleteGamma_def, slitUpperIncompleteGamma_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have harg : (z + (t : ℂ)).arg ≠ Real.pi :=
    (mem_slitPlane_iff_arg.mp (add_ofReal_mem_slitPlane hz ht.le)).1
  have hbase : conj z + (t : ℂ) = conj (z + (t : ℂ)) := by rw [map_add, Complex.conj_ofReal]
  have hexp : conj a - 1 = conj (a - 1) := by rw [map_sub, map_one]
  rw [map_mul, hbase, hexp, Complex.conj_cpow _ _ harg, Complex.conj_conj,
    ← Complex.exp_conj, map_neg]

/-- Schwarz reflection for `Complex.regularizedUpperGamma` on `Complex.slitPlane`:
`regularizedUpperGamma (conj a) (conj z) = conj (regularizedUpperGamma a z)`. -/
@[simp]
theorem regularizedUpperGamma_conj (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedUpperGamma (conj a) (conj z) = conj (regularizedUpperGamma a z) := by
  rw [regularizedUpperGamma_def, regularizedUpperGamma_def, slitUpperIncompleteGamma_conj a hz,
    Complex.Gamma_conj, map_div₀]

/-! ### 2. Recurrence, holomorphy, entirety in `a`, and Tricomi complement identity -/

private lemma tendsto_add_ofReal_cpow_mul_exp_neg_atTop (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun t : ℝ ↦ (z + (t : ℂ)) ^ a * Complex.exp (-(z + (t : ℂ)))) atTop (𝓝 0) := by
  obtain ⟨U, hU, -, C, hC, hbd⟩ :=
    TauCeti.exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow hz a
  have hzU : z ∈ U := mem_of_mem_nhds hU
  have hzero :
      Tendsto (fun t : ℝ ↦ (C * Real.exp (-z.re) * Real.exp 1) *
        ((1 + t) ^ a.re * Real.exp (-1 * (1 + t)))) atTop (𝓝 0) := by
    have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re 1 zero_lt_one).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [Function.comp_def] using hbase.const_mul (C * Real.exp (-z.re) * Real.exp 1)
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
  rw [norm_mul, Complex.norm_exp, neg_add, add_re, neg_re, neg_re, Complex.ofReal_re,
    Real.exp_add]
  have h1 : ‖(z + (t : ℂ)) ^ a‖ ≤ C * (1 + t) ^ a.re := by
    simpa only [add_comm] using hbd z hzU t ht
  calc ‖(z + (t : ℂ)) ^ a‖ * (Real.exp (-z.re) * Real.exp (-t))
      ≤ C * (1 + t) ^ a.re * (Real.exp (-z.re) * Real.exp (-t)) := by gcongr
    _ = C * Real.exp (-z.re) * Real.exp 1 * ((1 + t) ^ a.re * Real.exp (-1 * (1 + t))) := by
        rw [show -1 * (1 + t) = -t + (-1) by ring, Real.exp_add]
        have h1e : Real.exp 1 * Real.exp (-1) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination (C * Real.exp (-z.re) * (1 + t) ^ a.re * Real.exp (-t)) * h1e.symm

/-- Parameter recurrence for `Complex.slitUpperIncompleteGamma` on `Complex.slitPlane`:
`slitUpperIncompleteGamma (a + 1) z =`
`  a * slitUpperIncompleteGamma a z + z ^ a * Complex.exp (-z)`. -/
theorem slitUpperIncompleteGamma_add_one (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    slitUpperIncompleteGamma (a + 1) z =
      a * slitUpperIncompleteGamma a z + z ^ a * Complex.exp (-z) := by
  let F : ℝ → ℂ := fun t ↦ -((z + (t : ℂ)) ^ a * Complex.exp (-(z + (t : ℂ))))
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F
        ((z + (t : ℂ)) ^ a * Complex.exp (-(z + (t : ℂ))) -
          a * ((z + (t : ℂ)) ^ (a - 1) * Complex.exp (-(z + (t : ℂ))))) t := by
    intro t (ht : 0 ≤ t)
    have hzt : z + (t : ℂ) ∈ slitPlane := add_ofReal_mem_slitPlane hz ht
    have hpow : HasDerivAt (fun u : ℝ ↦ (z + (u : ℂ)) ^ a) (a * (z + (t : ℂ)) ^ (a - 1)) t := by
      simpa using (((hasDerivAt_id (t : ℂ)).const_add z).cpow_const (c := a) hzt).comp_ofReal
    have hexp :
        HasDerivAt (fun u : ℝ ↦ Complex.exp (-(z + (u : ℂ))))
          (-Complex.exp (-(z + (t : ℂ)))) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_add z).neg.cexp.comp_ofReal
    refine (hpow.mul hexp).neg.congr_deriv ?_
    ring
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ (z + (t : ℂ)) ^ a * Complex.exp (-(z + (t : ℂ)))) (Ioi 0) := by
    simpa [add_sub_cancel_right] using integrableOn_add_ofReal_cpow_mul_exp_neg (a + 1) hz
  have hint0 : IntegrableOn
      (fun t : ℝ ↦ (z + (t : ℂ)) ^ (a - 1) * Complex.exp (-(z + (t : ℂ)))) (Ioi 0) :=
    integrableOn_add_ofReal_cpow_mul_exp_neg a hz
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_add_ofReal_cpow_mul_exp_neg_atTop a hz).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub (hint0.const_mul a)) htend
  rw [integral_sub hint1 (hint0.const_mul a), integral_const_mul, zero_sub] at hftc
  have hF0 : -F 0 = z ^ a * Complex.exp (-z) := by simp [F]
  have hshift :
      ∫ t in Ioi (0 : ℝ), (z + (t : ℂ)) ^ a * Complex.exp (-(z + (t : ℂ))) =
        slitUpperIncompleteGamma (a + 1) z := by
    simp [slitUpperIncompleteGamma_def]
  rw [hF0, hshift, ← slitUpperIncompleteGamma_def a z] at hftc
  linear_combination hftc

private lemma slitUpperIncompleteGamma_eq_exp_mul_integral (a z : ℂ) :
    slitUpperIncompleteGamma a z =
      Complex.exp (-z) *
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * ((t : ℂ) + z) ^ (a - 1) := by
  rw [slitUpperIncompleteGamma_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [add_comm z (t : ℂ), neg_add, Complex.exp_add]
  ring

/-- Complex derivative of `Complex.slitUpperIncompleteGamma a` on `Complex.slitPlane`:
`HasDerivAt (slitUpperIncompleteGamma a) (-z ^ (a - 1) * Complex.exp (-z)) z`. -/
theorem hasDerivAt_slitUpperIncompleteGamma (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (slitUpperIncompleteGamma a) (-z ^ (a - 1) * Complex.exp (-z)) z := by
  have hint : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * ((t : ℂ) + z) ^ (a - 1)) (Ioi 0) := by
    have h0 := (integrableOn_add_ofReal_cpow_mul_exp_neg a hz).const_mul (Complex.exp z)
    refine IntegrableOn.congr_fun h0 (fun t _ ↦ ?_) measurableSet_Ioi
    rw [add_comm z (t : ℂ), neg_add, Complex.exp_add]
    have hexp : Complex.exp z * Complex.exp (-z) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination (((t : ℂ) + z) ^ (a - 1) * Complex.exp (-(t : ℂ))) * hexp
  have hd_int := TauCeti.hasDerivAt_integral_mul_ofReal_add_cpow hz hint
  have hd_exp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).cexp
  have hprod := (hd_exp.mul hd_int).congr_of_eventuallyEq
    (Eventually.of_forall (slitUpperIncompleteGamma_eq_exp_mul_integral a))
  refine hprod.congr_deriv ?_
  have hrec := slitUpperIncompleteGamma_add_one (a - 1) hz
  rw [sub_add_cancel] at hrec
  have h1 : Complex.exp (-z) *
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * ((t : ℂ) + z) ^ (a - 1) =
      slitUpperIncompleteGamma a z := (slitUpperIncompleteGamma_eq_exp_mul_integral a z).symm
  have h2 : Complex.exp (-z) *
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * ((t : ℂ) + z) ^ (a - 1 - 1) =
      slitUpperIncompleteGamma (a - 1) z :=
    (slitUpperIncompleteGamma_eq_exp_mul_integral (a - 1) z).symm
  calc
    -Complex.exp (-z) *
          (∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * ((t : ℂ) + z) ^ (a - 1)) +
        Complex.exp (-z) *
          ((a - 1) *
            ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * ((t : ℂ) + z) ^ (a - 1 - 1))
        = -slitUpperIncompleteGamma a z + (a - 1) * slitUpperIncompleteGamma (a - 1) z := by
          linear_combination -h1 + (a - 1) * h2
    _ = -z ^ (a - 1) * Complex.exp (-z) := by linear_combination -hrec

/-- `Complex.slitUpperIncompleteGamma a` is complex differentiable on `Complex.slitPlane`. -/
theorem differentiableOn_slitUpperIncompleteGamma (a : ℂ) :
    DifferentiableOn ℂ (slitUpperIncompleteGamma a) slitPlane :=
  fun _ hz ↦ (hasDerivAt_slitUpperIncompleteGamma a hz).differentiableAt.differentiableWithinAt

/-- `Complex.slitUpperIncompleteGamma a` is complex analytic on `Complex.slitPlane`. -/
theorem analyticOnNhd_slitUpperIncompleteGamma (a : ℂ) :
    AnalyticOnNhd ℂ (slitUpperIncompleteGamma a) slitPlane :=
  (differentiableOn_slitUpperIncompleteGamma a).analyticOnNhd isOpen_slitPlane

/-- Derivative formula for `Complex.regularizedUpperGamma a` on `Complex.slitPlane`. -/
theorem hasDerivAt_regularizedUpperGamma (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (regularizedUpperGamma a)
      (-z ^ (a - 1) * Complex.exp (-z) / Complex.Gamma a) z := by
  rw [show regularizedUpperGamma a = fun w ↦ slitUpperIncompleteGamma a w / Complex.Gamma a from
    funext (regularizedUpperGamma_def a)]
  exact (hasDerivAt_slitUpperIncompleteGamma a hz).div_const (Complex.Gamma a)

/-- `Complex.regularizedUpperGamma a` is complex differentiable on `Complex.slitPlane`. -/
theorem differentiableOn_regularizedUpperGamma (a : ℂ) :
    DifferentiableOn ℂ (regularizedUpperGamma a) slitPlane :=
  fun _ hz ↦ (hasDerivAt_regularizedUpperGamma a hz).differentiableAt.differentiableWithinAt

/-- `Complex.regularizedUpperGamma a` is complex analytic on `Complex.slitPlane`. -/
theorem analyticOnNhd_regularizedUpperGamma (a : ℂ) :
    AnalyticOnNhd ℂ (regularizedUpperGamma a) slitPlane :=
  (differentiableOn_regularizedUpperGamma a).analyticOnNhd isOpen_slitPlane

private lemma norm_cpow_add_ofReal_le_of_mem_ball {a₀ a z : ℂ} (ha : a ∈ Metric.ball a₀ 1)
    {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hlow : c * (1 + t) ≤ ‖z + (t : ℂ)‖) :
    ‖(z + (t : ℂ)) ^ (a - 1)‖ ≤
      (c ^ min 0 (a₀.re - 2) + (1 + ‖z‖) ^ max 0 a₀.re * (1 + t) ^ max 0 a₀.re) *
        Real.exp (Real.pi * (|a₀.im| + 1)) := by
  have had : ‖a - a₀‖ < 1 := by simpa [dist_eq_norm] using ha
  have hare_le : a.re - 1 ≤ max 0 a₀.re := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (a - a₀)).trans had.le)).2
    rw [sub_re] at h1
    exact le_trans (by linarith) (le_max_right 0 a₀.re)
  have hlo_le : min 0 (a₀.re - 2) ≤ a.re - 1 := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (a - a₀)).trans had.le)).1
    rw [sub_re] at h1
    exact le_trans (min_le_right 0 (a₀.re - 2)) (by linarith)
  have him_le : |(a - 1).im| ≤ |a₀.im| + 1 := by
    have h1 := (Complex.abs_im_le_norm (a - a₀)).trans had.le
    have h2 : |a.im| - |a₀.im| ≤ |a.im - a₀.im| := abs_sub_abs_le_abs_sub _ _
    rw [sub_im] at h1
    rw [sub_im, one_im, sub_zero]
    linarith
  have hupper : ‖z + (t : ℂ)‖ ≤ (1 + ‖z‖) * (1 + t) := by
    calc ‖z + (t : ℂ)‖ ≤ ‖z‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + t := by rw [Complex.norm_real, Real.norm_of_nonneg ht]
      _ ≤ (1 + ‖z‖) * (1 + t) := by nlinarith [norm_nonneg z]
  have hzt_pos : 0 < ‖z + (t : ℂ)‖ := lt_of_lt_of_le (by positivity) hlow
  have hrpow_le :
      ‖z + (t : ℂ)‖ ^ (a.re - 1) ≤
        c ^ min 0 (a₀.re - 2) + (1 + ‖z‖) ^ max 0 a₀.re * (1 + t) ^ max 0 a₀.re := by
    rcases le_or_gt 1 ‖z + (t : ℂ)‖ with hge1 | hlt1
    · have h1 := Real.rpow_le_rpow_of_exponent_le hge1 hare_le
      have h2 := Real.rpow_le_rpow hzt_pos.le hupper (le_max_left 0 a₀.re)
      rw [Real.mul_rpow (by positivity) (by positivity)] at h2
      linarith [Real.rpow_pos_of_pos hc (min 0 (a₀.re - 2)), h1.trans h2]
    · have h1 := Real.rpow_le_rpow_of_exponent_ge hzt_pos hlt1.le hlo_le
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hlow (min_le_left 0 (a₀.re - 2))
      have h3 : (1 + t) ^ min 0 (a₀.re - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (min_le_left 0 (a₀.re - 2))
      rw [Real.mul_rpow hc.le (by positivity)] at h2
      have h4 := mul_le_of_le_one_right (Real.rpow_nonneg hc.le (min 0 (a₀.re - 2))) h3
      have hnn : 0 ≤ (1 + ‖z‖) ^ max 0 a₀.re * (1 + t) ^ max 0 a₀.re := by positivity
      linarith [h1.trans (h2.trans h4)]
  have hexp : Real.exp (Real.pi * |(a - 1).im|) ≤ Real.exp (Real.pi * (|a₀.im| + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him_le Real.pi_pos.le)
  have hcp := (norm_cpow_le_mul_exp_pi (z + (t : ℂ)) (a - 1)).trans
    (mul_le_mul_of_nonneg_right (by simpa only [sub_re, one_re] using hrpow_le) (Real.exp_pos _).le)
  exact hcp.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- For every fixed `z ∈ slitPlane`, `a ↦ Complex.slitUpperIncompleteGamma a z` is entire on `ℂ`. -/
theorem differentiable_slitUpperIncompleteGamma_left {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ (fun a ↦ slitUpperIncompleteGamma a z) := by
  intro a₀
  obtain ⟨c, hc, hlow0⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add hz
  have hlow : ∀ t : ℝ, 0 ≤ t → c * (1 + t) ≤ ‖z + (t : ℂ)‖ := fun t ht ↦ by
    simpa only [add_comm] using hlow0 t ht
  let C_exp : ℝ := Real.exp (-z.re) * Real.exp (Real.pi * (|a₀.im| + 1))
  let C_log : ℝ := |Real.log c| + Real.log (1 + ‖z‖) + 1 + Real.pi
  let M_hi : ℝ := max 0 a₀.re
  let C₀ : ℝ := c ^ min 0 (a₀.re - 2)
  let C₁ : ℝ := (1 + ‖z‖) ^ M_hi
  let F : ℂ → ℝ → ℂ := fun a t ↦ (z + (t : ℂ)) ^ (a - 1) * Complex.exp (-(z + (t : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun a t ↦
    (z + (t : ℂ)) ^ (a - 1) * Complex.log (z + (t : ℂ)) * Complex.exp (-(z + (t : ℂ)))
  let bound : ℝ → ℝ := fun t ↦
    C_exp * C_log * (C₀ * (Real.exp (-t) * (1 + t) ^ (1 : ℝ)) +
      C₁ * (Real.exp (-t) * (1 + t) ^ (M_hi + 1)))
  have hF_meas : ∀ᶠ a in 𝓝 a₀, AEStronglyMeasurable (F a) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun a ↦
      (((TauCeti.continuousOn_ofReal_add_cpow (Or.inl hz) (a - 1)).congr fun t _ ↦ by
        rw [add_comm]).mul (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-(z + (t : ℂ)))).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' a₀) (volume.restrict (Ioi 0)) := by
    have hlog : ContinuousOn (fun t : ℝ ↦ Complex.log (z + (t : ℂ))) (Ioi 0) :=
      fun t ht ↦ ((continuous_const.add Complex.continuous_ofReal).continuousAt.clog
        (add_ofReal_mem_slitPlane hz ht.le)).continuousWithinAt
    have hpow : ContinuousOn (fun t : ℝ ↦ (z + (t : ℂ)) ^ (a₀ - 1)) (Ioi 0) :=
      (TauCeti.continuousOn_ofReal_add_cpow (Or.inl hz) (a₀ - 1)).congr fun t _ ↦ by
        rw [add_comm]
    exact ((hpow.mul hlog).mul (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(z + (t : ℂ)))).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (((integrableOn_one_add_rpow_mul_exp_neg_Ioi_zero 1).const_mul C₀).add
      ((integrableOn_one_add_rpow_mul_exp_neg_Ioi_zero (M_hi + 1)).const_mul C₁)).const_mul
      (C_exp * C_log)
  have hbound_le : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ a ∈ Metric.ball a₀ 1, ‖F' a t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) a ha
    have hzt_low : c * (1 + t) ≤ ‖z + (t : ℂ)‖ := hlow t ht.le
    have hzt_pos : 0 < ‖z + (t : ℂ)‖ := lt_of_lt_of_le (by positivity) hzt_low
    have hzt_up : ‖z + (t : ℂ)‖ ≤ (1 + ‖z‖) * (1 + t) := by
      calc ‖z + (t : ℂ)‖ ≤ ‖z‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
        _ ≤ (1 + ‖z‖) * (1 + t) := by nlinarith [norm_nonneg z]
    have hlog_re :
        |Real.log ‖z + (t : ℂ)‖| ≤ (|Real.log c| + Real.log (1 + ‖z‖) + 1) * (1 + t) := by
      have hlow_log : Real.log c ≤ Real.log ‖z + (t : ℂ)‖ :=
        Real.log_le_log hc (le_trans (le_mul_of_one_le_right hc.le (by linarith)) hzt_low)
      have hup_log : Real.log ‖z + (t : ℂ)‖ ≤ Real.log ((1 + ‖z‖) * (1 + t)) :=
        Real.log_le_log hzt_pos hzt_up
      rw [Real.log_mul (by positivity) (by positivity)] at hup_log
      have hlog1t : Real.log (1 + t) ≤ t := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
      have hM_nn : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
      have hlower :
          -((|Real.log c| + Real.log (1 + ‖z‖) + 1) * (1 + t)) ≤ Real.log ‖z + (t : ℂ)‖ := by
        have h1 : Real.log c ≤ |Real.log c| := le_abs_self _
        nlinarith [neg_abs_le (Real.log c), abs_nonneg (Real.log c)]
      have hupper : Real.log ‖z + (t : ℂ)‖ ≤ (|Real.log c| + Real.log (1 + ‖z‖) + 1) * (1 + t) := by
        nlinarith [abs_nonneg (Real.log c)]
      exact abs_le.mpr ⟨hlower, hupper⟩
    have hlog_bd : ‖Complex.log (z + (t : ℂ))‖ ≤ C_log * (1 + t) := by
      have hreim := Complex.norm_le_abs_re_add_abs_im (Complex.log (z + (t : ℂ)))
      rw [Complex.log_re, Complex.log_im] at hreim
      have harg := Complex.abs_arg_le_pi (z + (t : ℂ))
      have hpi : Real.pi ≤ Real.pi * (1 + t) := le_mul_of_one_le_right Real.pi_pos.le (by linarith)
      dsimp only [C_log]
      linarith
    have hpow_bd := norm_cpow_add_ofReal_le_of_mem_ball ha hc ht.le hzt_low
    have hexp_bd : ‖Complex.exp (-(z + (t : ℂ)))‖ = Real.exp (-z.re) * Real.exp (-t) := by
      rw [Complex.norm_exp, neg_add, add_re, neg_re, neg_re, Complex.ofReal_re, Real.exp_add]
    have h1t_pos : 0 < 1 + t := by linarith
    have hrpow_mul : (1 + t) ^ M_hi * (1 + t) = (1 + t) ^ (M_hi + 1) :=
      (Real.rpow_add_one h1t_pos.ne' M_hi).symm
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, hexp_bd]
    calc ‖(z + (t : ℂ)) ^ (a - 1)‖ * ‖Complex.log (z + (t : ℂ))‖ *
            (Real.exp (-z.re) * Real.exp (-t))
        ≤ ((C₀ + C₁ * (1 + t) ^ M_hi) * Real.exp (Real.pi * (|a₀.im| + 1))) *
            (C_log * (1 + t)) * (Real.exp (-z.re) * Real.exp (-t)) := by gcongr
      _ = C_exp * C_log * (C₀ * (Real.exp (-t) * (1 + t) ^ (1 : ℝ)) +
            C₁ * (Real.exp (-t) * ((1 + t) ^ M_hi * (1 + t)))) := by
          dsimp only [C_exp]; rw [Real.rpow_one]; ring
      _ = C_exp * C_log * (C₀ * (Real.exp (-t) * (1 + t) ^ (1 : ℝ)) +
            C₁ * (Real.exp (-t) * (1 + t) ^ (M_hi + 1))) := by rw [hrpow_mul]
  have hderiv_at : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ a ∈ Metric.ball a₀ 1,
      HasDerivAt (fun w ↦ F w t) (F' a t) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) a _
    have hne : z + (t : ℂ) ≠ 0 := add_ofReal_ne_zero hz ht.le
    exact (((hasDerivAt_id a).sub_const 1).const_cpow (Or.inl hne)).mul_const
      (Complex.exp (-(z + (t : ℂ)))) |>.congr_deriv (by simp [F'])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a₀ zero_lt_one)
    hF_meas (integrableOn_add_ofReal_cpow_mul_exp_neg a₀ hz) hF'_meas hbound_le hbound_int
    hderiv_at).2.differentiableAt

/-- For every fixed `z ∈ slitPlane`, `a ↦ Complex.regularizedUpperGamma a z` is entire on `ℂ`. -/
theorem differentiable_regularizedUpperGamma_left {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ (fun a ↦ regularizedUpperGamma a z) := by
  rw [show (fun a ↦ regularizedUpperGamma a z) =
      fun a ↦ slitUpperIncompleteGamma a z * (Complex.Gamma a)⁻¹ from
    funext fun a ↦ by rw [regularizedUpperGamma_def, div_eq_mul_inv]]
  exact (differentiable_slitUpperIncompleteGamma_left hz).mul Complex.differentiable_one_div_Gamma

private lemma regularizedUpperGamma_eq_one_sub_of_re_pos {a : ℂ} (ha : 0 < a.re) {z : ℂ}
    (hz : z ∈ slitPlane) :
    regularizedUpperGamma a z = 1 - z ^ a * tricomiIncompleteGamma a z := by
  let D : ℂ → ℂ := fun w ↦ regularizedUpperGamma a w - (1 - w ^ a * tricomiIncompleteGamma a w)
  have hD_deriv : ∀ w ∈ slitPlane, HasDerivAt D 0 w := by
    intro w hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw
    have h1 := hasDerivAt_regularizedUpperGamma a hw
    have h2 : HasDerivAt (fun u : ℂ ↦ u ^ a) (a * w ^ (a - 1)) w := by
      simpa using (hasDerivAt_id w).cpow_const (c := a) hw
    have h3 := hasDerivAt_tricomiIncompleteGamma a w
    refine (h1.sub ((h2.mul h3).const_sub 1)).congr_deriv ?_
    have hpow : w ^ a = w ^ (a - 1) * w := by
      calc w ^ a = w ^ ((a - 1) + 1) := by rw [sub_add_cancel]
        _ = w ^ (a - 1) * w ^ (1 : ℂ) := Complex.cpow_add _ _ hw0
        _ = w ^ (a - 1) * w := by rw [Complex.cpow_one]
    have htri : tricomiIncompleteGamma a w - w * tricomiIncompleteGamma (a + 1) w =
        Complex.exp (-w) / Complex.Gamma (a + 1) := by
      linear_combination tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one a w
    have hGam := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a
    calc -w ^ (a - 1) * Complex.exp (-w) / Complex.Gamma a -
          -(a * w ^ (a - 1) * tricomiIncompleteGamma a w +
            w ^ a * (-a * tricomiIncompleteGamma (a + 1) w))
        = -w ^ (a - 1) * Complex.exp (-w) * (Complex.Gamma a)⁻¹ +
            a * w ^ (a - 1) *
              (tricomiIncompleteGamma a w - w * tricomiIncompleteGamma (a + 1) w) := by
          rw [hpow, div_eq_mul_inv]; ring
      _ = -w ^ (a - 1) * Complex.exp (-w) * (a * (Complex.Gamma (a + 1))⁻¹) +
            a * w ^ (a - 1) * (Complex.exp (-w) / Complex.Gamma (a + 1)) := by rw [hGam, htri]
      _ = 0 := by rw [div_eq_mul_inv]; ring
  have hpre : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
  have hconst := isOpen_slitPlane.is_const_of_deriv_eq_zero hpre
    (fun w hw ↦ (hD_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hD_deriv w hw).deriv) hz one_mem_slitPlane
  have hD1 : D 1 = 0 := by
    have hGam_ne : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
      have hre := congr_arg Complex.re hn
      rw [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have htri1 := tricomiIncompleteGamma_eq_integral ha (1 : ℂ)
    have hGam_int : Complex.Gamma a =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-(t : ℂ)) := by
      rw [Complex.Gamma_eq_integral ha]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
    have hint_all : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-(t : ℂ))) (Ioi 0) :=
      (Complex.GammaIntegral_convergent ha).congr_fun
        (fun t _ ↦ by simp [Complex.ofReal_exp, mul_comm]) measurableSet_Ioi
    have hcongr1 :
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * Complex.exp (-(1 * (t : ℂ))) =
          ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (a - 1) * Complex.exp (-(t : ℂ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      simp
    have hcongr2 :
        slitUpperIncompleteGamma a 1 =
          ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (a - 1) * Complex.exp (-(u : ℂ)) := by
      rw [slitUpperIncompleteGamma_def, ← integral_Ioi_zero_comp_add (1 : ℝ)
        fun u : ℝ ↦ (u : ℂ) ^ (a - 1) * Complex.exp (-(u : ℂ))]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [add_comm]
    have hsplit :
        (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * Complex.exp (-(1 * (t : ℂ)))) +
          slitUpperIncompleteGamma a 1 = Complex.Gamma a := by
      rw [hcongr1, hcongr2, hGam_int, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact (setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self)
        (hint_all.mono_set (Ioi_subset_Ioi zero_le_one))).symm
    dsimp only [D]
    rw [regularizedUpperGamma_def, htri1, Complex.one_cpow, one_mul,
      show 1 - (Complex.Gamma a)⁻¹ *
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * Complex.exp (-(1 * (t : ℂ))) =
        1 - (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * Complex.exp (-(1 * (t : ℂ)))) /
          Complex.Gamma a by rw [div_eq_mul_inv, mul_comm]]
    simp only [one_mul] at hsplit ⊢
    field_simp [hGam_ne]
    linear_combination hsplit
  exact sub_eq_zero.mp (hconst.trans hD1)

/-- **Tricomi complement identity** on the entire cut plane: for every `a : ℂ` and every
`z ∈ slitPlane`, `regularizedUpperGamma a z = 1 - z ^ a * Complex.tricomiIncompleteGamma a z`. -/
theorem regularizedUpperGamma_eq_one_sub (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedUpperGamma a z = 1 - z ^ a * tricomiIncompleteGamma a z := by
  by_cases hneg : ∃ n : ℕ, a = -(n : ℂ)
  · obtain ⟨n, rfl⟩ := hneg
    rw [regularizedUpperGamma_def, Complex.Gamma_neg_nat_eq_zero, div_zero,
      tricomiIncompleteGamma_neg_natCast, Complex.cpow_neg, Complex.cpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero n (slitPlane_ne_zero hz)), sub_self]
  · push Not at hneg
    obtain ⟨N, hN⟩ := exists_nat_gt (-a.re)
    induction N generalizing a with
    | zero => exact regularizedUpperGamma_eq_one_sub_of_re_pos (by simpa using hN) hz
    | succ N ih =>
      have hne_zero : a ≠ 0 := by simpa using hneg 0
      have ha1_neg : ∀ n : ℕ, a + 1 ≠ -(n : ℂ) := fun n hn ↦
        hneg (n + 1) (by push_cast; linear_combination hn)
      have hre1 : -((a + 1).re) < (N : ℝ) := by
        rw [add_re, one_re]; push_cast at hN; linarith
      have hih := ih (a + 1) ha1_neg hre1
      have hGam_ne : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero hneg
      have hreg_rec : regularizedUpperGamma (a + 1) z =
          regularizedUpperGamma a z + z ^ a * Complex.exp (-z) / Complex.Gamma (a + 1) := by
        rw [regularizedUpperGamma_def, regularizedUpperGamma_def,
          slitUpperIncompleteGamma_add_one a hz, Complex.Gamma_add_one a hne_zero]
        field_simp [hne_zero, hGam_ne]
      have htri_rec := tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one a z
      have hpow : z ^ (a + 1) = z ^ a * z :=
        (Complex.cpow_add _ _ (slitPlane_ne_zero hz)).trans (by rw [Complex.cpow_one])
      rw [hpow] at hih
      linear_combination hih - hreg_rec + z ^ a * htri_rec

/-! ### 3. Multi-step integration by parts and uniform right-half-plane bounds -/

/-- **$k$-step integration by parts** for `Complex.slitUpperIncompleteGamma a z` on
`Complex.slitPlane`. -/
theorem slitUpperIncompleteGamma_eq_sum_add_remainder (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (k : ℕ) :
    slitUpperIncompleteGamma a z =
      Complex.exp (-z) * ∑ j ∈ Finset.range k,
        (∏ i ∈ Finset.range j, (a - 1 - (i : ℂ))) * z ^ (a - 1 - (j : ℂ)) +
      (∏ i ∈ Finset.range k, (a - 1 - (i : ℂ))) * slitUpperIncompleteGamma (a - (k : ℂ)) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := slitUpperIncompleteGamma_add_one (a - 1 - (k : ℂ)) hz
    have hshift : a - 1 - (k : ℂ) + 1 = a - (k : ℂ) := by ring
    have hexp : a - ((k + 1 : ℕ) : ℂ) = a - 1 - (k : ℂ) := by push_cast; ring
    rw [hshift] at hstep
    rw [Finset.sum_range_succ, mul_add, ih, hstep, Finset.prod_range_succ, hexp]
    ring

/-- **Uniform compact-parameter right-half-plane bound**: for every compact `K : Set ℂ` and
`r₀ > 0`, there exists `C > 0` such that `‖slitUpperIncompleteGamma a z‖ ≤ C * ‖z‖ ^ (a.re - 1)` for
all `a ∈ K` and all `z : ℂ` with `0 ≤ z.re` and `r₀ ≤ ‖z‖`. -/
theorem exists_norm_slitUpperIncompleteGamma_le_of_re_nonneg {K : Set ℂ} (hK : IsCompact K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C > 0, ∀ a ∈ K, ∀ z : ℂ, 0 ≤ z.re → r₀ ≤ ‖z‖ →
      ‖slitUpperIncompleteGamma a z‖ ≤ C * ‖z‖ ^ (a.re - 1) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set M : ℝ := max R 0
  have hM : 0 ≤ M := le_max_right R 0
  set k : ℕ := Nat.ceil M
  set P_bd : ℕ → ℝ := fun j ↦ ∏ i ∈ Finset.range j, (M + 1 + (i : ℝ))
  have hP_bd_nn (j : ℕ) : 0 ≤ P_bd j := Finset.prod_nonneg fun _ _ ↦ by positivity
  set C_sum : ℝ := Real.exp (Real.pi * M) * ∑ j ∈ Finset.range k, P_bd j * r₀ ^ (-(j : ℝ))
  set C_rem : ℝ := P_bd k * Real.exp (Real.pi * M) * r₀ ^ (-(k : ℝ))
  refine ⟨C_sum + C_rem + 1, by positivity, fun a ha z hre hzn ↦ ?_⟩
  have haM : ‖a‖ ≤ M := (hR a ha).trans (le_max_left R 0)
  have hare : a.re ≤ (k : ℝ) := (Complex.re_le_norm a).trans (haM.trans (Nat.le_ceil M))
  have haim : |a.im| ≤ M := (Complex.abs_im_le_norm a).trans haM
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₀ hzn)
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_slit : z ∈ slitPlane := mem_slitPlane_of_re_nonneg_of_ne_zero hre hz0
  have hP_le (j : ℕ) : ‖∏ i ∈ Finset.range j, (a - 1 - (i : ℂ))‖ ≤ P_bd j := by
    rw [norm_prod]
    dsimp only [P_bd]
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      refine mul_le_mul ihj ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      calc ‖a - 1 - (j : ℂ)‖ ≤ ‖a - 1‖ + ‖(j : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + 1 + (j : ℝ) := by
            have h1 := norm_sub_le a 1
            rw [norm_one] at h1
            rw [Complex.norm_natCast]
            linarith
        _ ≤ M + 1 + (j : ℝ) := by gcongr
  have hcpow_bd (w : ℂ) (hwim : |w.im| ≤ M) : ‖z ^ w‖ ≤ ‖z‖ ^ w.re * Real.exp (Real.pi * M) :=
    (norm_cpow_le_mul_exp_pi z w).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwim Real.pi_pos.le))
      (Real.rpow_nonneg (norm_nonneg z) _))
  have hexp_z : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [Complex.norm_exp, neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hsum_bd :
      ‖Complex.exp (-z) * ∑ j ∈ Finset.range k,
          (∏ i ∈ Finset.range j, (a - 1 - (i : ℂ))) * z ^ (a - 1 - (j : ℂ))‖ ≤
        C_sum * ‖z‖ ^ (a.re - 1) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hexp_z).trans ?_
    calc ‖∑ j ∈ Finset.range k, (∏ i ∈ Finset.range j, (a - 1 - (i : ℂ))) * z ^ (a - 1 - (j : ℂ))‖
        ≤ ∑ j ∈ Finset.range k,
            ‖(∏ i ∈ Finset.range j, (a - 1 - (i : ℂ))) * z ^ (a - 1 - (j : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k,
            P_bd j * (‖z‖ ^ (a.re - 1) * r₀ ^ (-(j : ℝ)) * Real.exp (Real.pi * M)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          have hwim : |(a - 1 - (j : ℂ)).im| ≤ M := by
            simpa only [sub_im, one_im, natCast_im, sub_zero] using haim
          have hpow := hcpow_bd (a - 1 - (j : ℂ)) hwim
          have hre_w : (a - 1 - (j : ℂ)).re = a.re - 1 - (j : ℝ) := by simp
          rw [hre_w, sub_eq_add_neg (a.re - 1) (j : ℝ), Real.rpow_add hzn_pos] at hpow
          have hr_j : ‖z‖ ^ (-(j : ℝ)) ≤ r₀ ^ (-(j : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hr₀ hzn (neg_nonpos.mpr (Nat.cast_nonneg j))
          have hpow2 : ‖z ^ (a - 1 - (j : ℂ))‖ ≤
              ‖z‖ ^ (a.re - 1) * r₀ ^ (-(j : ℝ)) * Real.exp (Real.pi * M) :=
            hpow.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_j (Real.rpow_nonneg (norm_nonneg z) _))
              (Real.exp_pos _).le)
          exact mul_le_mul (hP_le j) hpow2 (norm_nonneg _) (hP_bd_nn j)
      _ = C_sum * ‖z‖ ^ (a.re - 1) := by
          dsimp only [C_sum]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hrem_int_bd :
      ‖slitUpperIncompleteGamma (a - (k : ℂ)) z‖ ≤
        Real.exp (Real.pi * M) * ‖z‖ ^ (a.re - 1 - (k : ℝ)) := by
    rw [slitUpperIncompleteGamma_def]
    have hint_norm : IntegrableOn
        (fun t : ℝ ↦ ‖(z + (t : ℂ)) ^ (a - (k : ℂ) - 1) * Complex.exp (-(z + (t : ℂ)))‖)
        (Ioi 0) :=
      (integrableOn_add_ofReal_cpow_mul_exp_neg (a - (k : ℂ)) hz_slit).norm
    have hmono :
        ∫ t in Ioi (0 : ℝ), ‖(z + (t : ℂ)) ^ (a - (k : ℂ) - 1) * Complex.exp (-(z + (t : ℂ)))‖ ≤
          ∫ t in Ioi (0 : ℝ),
            (Real.exp (Real.pi * M) * ‖z‖ ^ (a.re - 1 - (k : ℝ))) * Real.exp (-t) := by
      refine setIntegral_mono_on hint_norm
        (integrableOn_exp_neg_Ioi_zero.const_mul _) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hzt_norm : ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
        have hsq : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
          simp only [Complex.sq_norm, normSq_apply, add_re, ofReal_re, add_im, ofReal_im, add_zero]
          nlinarith
        nlinarith [norm_nonneg z, norm_nonneg (z + (t : ℂ))]
      have hrpow_t : ‖z + (t : ℂ)‖ ^ (a.re - 1 - (k : ℝ)) ≤ ‖z‖ ^ (a.re - 1 - (k : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hzn_pos hzt_norm (by linarith : a.re - 1 - (k : ℝ) ≤ 0)
      have hcpow_t :
          ‖(z + (t : ℂ)) ^ (a - (k : ℂ) - 1)‖ ≤
            Real.exp (Real.pi * M) * ‖z‖ ^ (a.re - 1 - (k : ℝ)) := by
        have h1 := norm_cpow_le_mul_exp_pi (z + (t : ℂ)) (a - (k : ℂ) - 1)
        have h3 : Real.exp (Real.pi * |(a - (k : ℂ) - 1).im|) ≤ Real.exp (Real.pi * M) := by
          rw [sub_im, sub_im, natCast_im, one_im, sub_zero, sub_zero]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left haim Real.pi_pos.le)
        have h4 : (a - (k : ℂ) - 1).re = a.re - 1 - (k : ℝ) := by simp; ring
        rw [h4] at h1
        calc ‖(z + (t : ℂ)) ^ (a - (k : ℂ) - 1)‖
            ≤ ‖z + (t : ℂ)‖ ^ (a.re - 1 - (k : ℝ)) *
                Real.exp (Real.pi * |(a - (k : ℂ) - 1).im|) := h1
          _ ≤ ‖z‖ ^ (a.re - 1 - (k : ℝ)) * Real.exp (Real.pi * M) :=
              mul_le_mul hrpow_t h3 (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
          _ = Real.exp (Real.pi * M) * ‖z‖ ^ (a.re - 1 - (k : ℝ)) := mul_comm _ _
      have hexp_t : ‖Complex.exp (-(z + (t : ℂ)))‖ ≤ Real.exp (-t) := by
        rw [Complex.norm_exp, neg_add, add_re, neg_re, neg_re, Complex.ofReal_re, Real.exp_add]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      rw [norm_mul]
      exact mul_le_mul hcpow_t hexp_t (norm_nonneg _) (by positivity)
    refine (norm_integral_le_integral_norm _).trans (hmono.trans_eq ?_)
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hrem_bd :
      ‖(∏ i ∈ Finset.range k, (a - 1 - (i : ℂ))) * slitUpperIncompleteGamma (a - (k : ℂ)) z‖ ≤
        C_rem * ‖z‖ ^ (a.re - 1) := by
    rw [norm_mul]
    have hsplit : ‖z‖ ^ (a.re - 1 - (k : ℝ)) = ‖z‖ ^ (a.re - 1) * ‖z‖ ^ (-(k : ℝ)) := by
      rw [sub_eq_add_neg (a.re - 1) (k : ℝ), Real.rpow_add hzn_pos]
    have hr_k : ‖z‖ ^ (-(k : ℝ)) ≤ r₀ ^ (-(k : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr₀ hzn (neg_nonpos.mpr (Nat.cast_nonneg k))
    calc ‖∏ i ∈ Finset.range k, (a - 1 - (i : ℂ))‖ * ‖slitUpperIncompleteGamma (a - (k : ℂ)) z‖
        ≤ P_bd k * (Real.exp (Real.pi * M) * (‖z‖ ^ (a.re - 1) * ‖z‖ ^ (-(k : ℝ)))) := by
          gcongr
          · exact hP_le k
          · exact hrem_int_bd.trans_eq (by rw [hsplit])
      _ ≤ P_bd k * (Real.exp (Real.pi * M) * (‖z‖ ^ (a.re - 1) * r₀ ^ (-(k : ℝ)))) := by gcongr
      _ = C_rem * ‖z‖ ^ (a.re - 1) := by dsimp only [C_rem]; ring
  rw [slitUpperIncompleteGamma_eq_sum_add_remainder a hz_slit k]
  calc ‖Complex.exp (-z) * ∑ j ∈ Finset.range k,
          (∏ i ∈ Finset.range j, (a - 1 - (i : ℂ))) * z ^ (a - 1 - (j : ℂ)) +
        (∏ i ∈ Finset.range k, (a - 1 - (i : ℂ))) * slitUpperIncompleteGamma (a - (k : ℂ)) z‖
      ≤ ‖Complex.exp (-z) * ∑ j ∈ Finset.range k,
            (∏ i ∈ Finset.range j, (a - 1 - (i : ℂ))) * z ^ (a - 1 - (j : ℂ))‖ +
          ‖(∏ i ∈ Finset.range k, (a - 1 - (i : ℂ))) * slitUpperIncompleteGamma (a - (k : ℂ)) z‖ :=
        norm_add_le _ _
    _ ≤ C_sum * ‖z‖ ^ (a.re - 1) + C_rem * ‖z‖ ^ (a.re - 1) := add_le_add hsum_bd hrem_bd
    _ ≤ (C_sum + C_rem + 1) * ‖z‖ ^ (a.re - 1) := by
        nlinarith [Real.rpow_nonneg (norm_nonneg z) (a.re - 1)]

/-- Fixed-parameter specialization of `exists_norm_slitUpperIncompleteGamma_le_of_re_nonneg`:
for every `a : ℂ` and `r₀ > 0`, there exists `C > 0` such that
`‖slitUpperIncompleteGamma a z‖ ≤ C * ‖z‖ ^ (a.re - 1)` for all `z : ℂ` with `0 ≤ z.re` and
`r₀ ≤ ‖z‖`. -/
theorem exists_norm_slitUpperIncompleteGamma_le_of_re_nonneg_single (a : ℂ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C > 0, ∀ z : ℂ, 0 ≤ z.re → r₀ ≤ ‖z‖ →
      ‖slitUpperIncompleteGamma a z‖ ≤ C * ‖z‖ ^ (a.re - 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_slitUpperIncompleteGamma_le_of_re_nonneg
    (K := ({a} : Set ℂ)) isCompact_singleton hr₀
  exact ⟨C, hC, fun z hre hzn ↦ hbd a rfl z hre hzn⟩

/-! ### 4. Reciprocal-Gamma Stirling coefficients and sectorial expansion -/

/-- Rational Taylor coefficients `c_r` at `x = 0` of
`exp (- ∑_{j ≥ 1} B_{2j} / (2j (2j - 1)) x ^ (2j - 1))`, defined by the exponential Bell
recurrence `c_0 = 1` and `c_{r + 1} = -(∑_{j = 0}^r (B_{j + 2} / (j + 2)) c_{r - j}) / (r + 1)`.
-/
def recipGammaStirlingCoeff : ℕ → ℚ
  | 0 => 1
  | r + 1 =>
    -(∑ j ∈ Finset.range (r + 1),
      _root_.bernoulli (j + 2) / ((j : ℚ) + 2) * recipGammaStirlingCoeff (r - j)) /
      ((r : ℚ) + 1)

/-- Zeroth reciprocal-Gamma Stirling coefficient: `recipGammaStirlingCoeff 0 = 1`. -/
@[simp, grind =]
theorem recipGammaStirlingCoeff_zero : recipGammaStirlingCoeff 0 = 1 := by
  rw [recipGammaStirlingCoeff]

/-- Successor recurrence for `Complex.recipGammaStirlingCoeff`. -/
theorem recipGammaStirlingCoeff_succ (r : ℕ) :
    recipGammaStirlingCoeff (r + 1) =
      -(∑ j ∈ Finset.range (r + 1),
        _root_.bernoulli (j + 2) / ((j : ℚ) + 2) * recipGammaStirlingCoeff (r - j)) /
        ((r : ℚ) + 1) := by
  rw [recipGammaStirlingCoeff]

/-- Definitional unfolding of `Complex.recipGammaStirlingCoeff`. -/
theorem recipGammaStirlingCoeff_def (r : ℕ) :
    recipGammaStirlingCoeff r =
      Nat.casesOn r 1 (fun m ↦
        -(∑ j ∈ Finset.range (m + 1),
          _root_.bernoulli (j + 2) / ((j : ℚ) + 2) * recipGammaStirlingCoeff (m - j)) /
          ((m : ℚ) + 1)) := by
  cases r with
  | zero => exact recipGammaStirlingCoeff_zero
  | succ m => exact recipGammaStirlingCoeff_succ m

private lemma bernoulli_three_eq : _root_.bernoulli 3 = 0 :=
  _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)

private lemma bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

/-- First reciprocal-Gamma Stirling coefficient: `recipGammaStirlingCoeff 1 = -1 / 12`. -/
@[simp]
theorem recipGammaStirlingCoeff_one : recipGammaStirlingCoeff 1 = -1 / 12 := by
  rw [recipGammaStirlingCoeff_succ, Finset.sum_range_one]
  norm_num [_root_.bernoulli_two]

/-- Second reciprocal-Gamma Stirling coefficient: `recipGammaStirlingCoeff 2 = 1 / 288`. -/
@[simp]
theorem recipGammaStirlingCoeff_two : recipGammaStirlingCoeff 2 = 1 / 288 := by
  rw [recipGammaStirlingCoeff_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [_root_.bernoulli_two, bernoulli_three_eq]

/-- Third reciprocal-Gamma Stirling coefficient: `recipGammaStirlingCoeff 3 = 139 / 51840`. -/
@[simp]
theorem recipGammaStirlingCoeff_three : recipGammaStirlingCoeff 3 = 139 / 51840 := by
  rw [recipGammaStirlingCoeff_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [_root_.bernoulli_two, bernoulli_three_eq, bernoulli_four_eq]

open Polynomial in
private noncomputable def recipGammaLogPoly (N : ℕ) : ℚ[X] :=
  -∑ j ∈ Finset.Icc 1 ((N + 1) / 2),
    Polynomial.C (_root_.bernoulli (2 * j) / ((2 * (j : ℚ)) * (2 * (j : ℚ) - 1))) *
      Polynomial.X ^ (2 * j - 1)

open Polynomial in
private noncomputable def recipGammaExpPoly (N : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C ((k.factorial : ℚ)⁻¹) * (recipGammaLogPoly N) ^ k

open Polynomial in
private lemma recipGammaLogPoly_coeff_zero (N : ℕ) :
    (recipGammaLogPoly N).coeff 0 = 0 := by
  simp only [recipGammaLogPoly, coeff_neg, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_zero, neg_zero]
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [ite_eq_right (by omega : 0 ≠ 2 * j - 1), mul_zero]

open Polynomial in
private lemma recipGammaLogPoly_coeff_succ {N k : ℕ} (hk : k + 1 ≤ N) :
    (recipGammaLogPoly N).coeff (k + 1) =
      -_root_.bernoulli (k + 2) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
  simp only [recipGammaLogPoly, coeff_neg, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hB : _root_.bernoulli (k + 2) = 0 :=
      _root_.bernoulli_eq_zero_of_odd ⟨m, by omega⟩ (by omega)
    rw [hB, neg_zero, zero_div, Finset.sum_eq_zero, neg_zero]
    intro j _
    rw [ite_eq_right (by omega : k + 1 ≠ 2 * j - 1), mul_zero]
  · have hj_mem : m + 1 ∈ Finset.Icc 1 ((N + 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (m + 1)]
    · have hk1 : k + 1 = 2 * (m + 1) - 1 := by omega
      have hk2 : 2 * (m + 1) = k + 2 := by omega
      have hkq : (k : ℚ) = 2 * (m : ℚ) := by exact_mod_cast (by omega : k = 2 * m)
      rw [ite_eq_left hk1, mul_one, hk2, hkq]
      push_cast
      ring
    · intro j _ hne
      rw [ite_eq_right (by omega : k + 1 ≠ 2 * j - 1), mul_zero]
    · exact fun habs ↦ absurd hj_mem habs

open Polynomial in
private lemma coeff_pow_eq_zero_of_coeff_zero {p : ℚ[X]} (hp0 : p.coeff 0 = 0) :
    ∀ k n : ℕ, n < k → (p ^ k).coeff n = 0 := by
  intro k
  induction k with
  | zero => intro _ hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.2 with hx2 | hx2
    · rw [hx2, hp0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

open Polynomial in
private lemma recipGammaExpPoly_coeff_eq (N : ℕ) :
    ∀ n ≤ N, (recipGammaExpPoly N).coeff n = recipGammaStirlingCoeff n := by
  let A : ℚ[X] := recipGammaLogPoly N
  let E : ℚ[X] := recipGammaExpPoly N
  have hA0 : A.coeff 0 = 0 := recipGammaLogPoly_coeff_zero N
  have hderiv :
      Polynomial.derivative E =
        (E - Polynomial.C ((N.factorial : ℚ)⁻¹) * A ^ N) * Polynomial.derivative A := by
    rw [show E - Polynomial.C ((N.factorial : ℚ)⁻¹) * A ^ N =
        ∑ k ∈ Finset.range N, Polynomial.C ((k.factorial : ℚ)⁻¹) * A ^ k by
      dsimp only [E, recipGammaExpPoly]; rw [Finset.sum_range_succ, add_sub_cancel_right]]
    dsimp only [E, recipGammaExpPoly]
    rw [map_sum, Finset.sum_range_succ', Finset.sum_mul,
      show Polynomial.derivative (Polynomial.C (((0 : ℕ).factorial : ℚ)⁻¹) * A ^ 0) = 0 by simp,
      add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    have hfac : (((k + 1).factorial : ℚ))⁻¹ * ((k : ℚ) + 1) = ((k.factorial : ℚ))⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [(by positivity : ((k : ℚ) + 1) ≠ 0),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, Nat.cast_add, Nat.cast_one, hfac,
      Nat.add_sub_cancel]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | m
    · rw [recipGammaStirlingCoeff_zero]
      dsimp only [E, recipGammaExpPoly]
      rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ',
        Finset.sum_eq_zero fun k _ ↦ by
          rw [Polynomial.coeff_C_mul, coeff_pow_eq_zero_of_coeff_zero hA0 (k + 1) 0 (by omega),
            mul_zero], zero_add]
      simp
    · have hcd := congrArg (fun p : ℚ[X] ↦ p.coeff m) hderiv
      rw [Polynomial.coeff_derivative, sub_mul, Polynomial.coeff_sub] at hcd
      have hvan :
          (Polynomial.C ((N.factorial : ℚ)⁻¹) * A ^ N * Polynomial.derivative A).coeff m = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
          Finset.sum_eq_zero fun p hp ↦ by
            rw [Finset.mem_antidiagonal] at hp
            rw [coeff_pow_eq_zero_of_coeff_zero hA0 N p.1 (by omega), zero_mul], mul_zero]
      rw [hvan, sub_zero, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        at hcd
      have hrev :
          ∑ k ∈ Finset.range (m + 1), E.coeff k * (Polynomial.derivative A).coeff (m - k) =
            ∑ k ∈ Finset.range (m + 1), E.coeff (m - k) * (Polynomial.derivative A).coeff k :=
        Finset.sum_bij (fun k _ ↦ m - k)
          (fun _ hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
          (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
          (fun k hk ↦ ⟨m - k, Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega),
            by rw [Finset.mem_range] at hk; omega⟩)
          (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [show m - (m - k) = k by omega])
      have hsum_eq :
          ∑ k ∈ Finset.range (m + 1), E.coeff (m - k) * (Polynomial.derivative A).coeff k =
            ∑ k ∈ Finset.range (m + 1),
              -(_root_.bernoulli (k + 2) / ((k : ℚ) + 2) * recipGammaStirlingCoeff (m - k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_derivative, recipGammaLogPoly_coeff_succ (by omega : k + 1 ≤ N),
          ih (m - k) (by omega) (by omega)]
        field_simp [(by positivity : ((k : ℚ) + 1) ≠ 0)]
      rw [hrev, hsum_eq, Finset.sum_neg_distrib] at hcd
      dsimp only [E] at hcd
      rw [recipGammaStirlingCoeff_succ, ← hcd]
      field_simp [(by positivity : ((m : ℚ) + 1) ≠ 0)]

private lemma stirlingLeading_eq_exp (a : ℂ) (ha0 : a ≠ 0) :
    (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a =
      Complex.exp (-((a - 1 / 2) * Complex.log a - a + (Real.log (2 * Real.pi) / 2 : ℝ))) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  rw [Complex.cpow_def_of_ne_zero h2pi_ne, Complex.cpow_def_of_ne_zero ha0,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log h2pi_pos.le, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma recipGammaLogPoly_eval_inv (m : ℕ) {a : ℂ} (ha0 : a ≠ 0) :
    ((recipGammaLogPoly m).map (algebraMap ℚ ℂ)).eval a⁻¹ =
      -∑ k ∈ Finset.Icc 1 m,
        ((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1) * a ^ k) := by
  have hmap :
      ((recipGammaLogPoly m).map (algebraMap ℚ ℂ)).eval a⁻¹ =
        -∑ j ∈ Finset.Icc 1 ((m + 1) / 2),
          ((_root_.bernoulli (2 * j) : ℝ) : ℂ) /
            ((2 * (j : ℂ)) * (2 * (j : ℂ) - 1) * a ^ (2 * j - 1)) := by
    simp only [recipGammaLogPoly, Polynomial.map_neg, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_neg,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, eq_ratCast]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((2 * j - 1 : ℕ) : ℂ) = 2 * (j : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul]; norm_num
    have h2j1 : (2 * (j : ℂ) - 1) ≠ 0 := by
      rw [← hcast]; exact Nat.cast_ne_zero.mpr (by omega)
    have hap : a ^ (2 * j - 1) ≠ 0 := pow_ne_zero _ ha0
    push_cast
    rw [inv_pow]
    field_simp [hj0, h2j1, hap]
  rw [hmap]
  congr 1
  have hsum_even :
      ∑ k ∈ Finset.Icc 1 m,
          ((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1) * a ^ k) =
        ∑ k ∈ (Finset.Icc 1 m).filter Odd,
          ((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1) * a ^ k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) Odd]
    suffices h0 : ∑ k ∈ (Finset.Icc 1 m).filter (fun k ↦ ¬ Odd k),
        ((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1) * a ^ k) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [_root_.bernoulli_eq_zero_of_odd (Nat.not_odd_iff_even.mp hk.2).add_one (by omega)]
    simp
  rw [hsum_even]
  refine Finset.sum_bij (fun j _ ↦ 2 * j - 1)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j - 1, by omega⟩⟩)
    (fun _ hj₁ _ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨r, rfl⟩ := hk.2
      exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hj1 : 2 * j - 1 + 1 = 2 * j := by omega
      have hcast : ((2 * j - 1 : ℕ) : ℂ) = 2 * (j : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul]; norm_num
      rw [hj1, hcast]
      congr 1
      ring)

/-- **Arbitrary-order sectorial asymptotic expansion of `(Complex.Gamma a)⁻¹`**: for every
order `m : ℕ` and angular margin `0 < δ < π`, there exist `C > 0` and `R ≥ 1` such that for all
`a : ℂ` with `|a.arg| ≤ π - δ` and `R ≤ ‖a‖`,
`‖(Complex.Gamma a)⁻¹ - (2π)^(-1/2) a^(1/2 - a) e^a ∑_{r < m} c_r a^{-r}‖ ≤
  C ‖(2π)^(-1/2) a^(1/2 - a) e^a‖ / ‖a‖^m`. -/
theorem exists_norm_one_div_Gamma_sub_stirling_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi) :
    ∃ C > 0, ∃ R ≥ (1 : ℝ), ∀ a : ℂ, |a.arg| ≤ Real.pi - δ → R ≤ ‖a‖ →
      ‖(Complex.Gamma a)⁻¹ -
          (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a *
            ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖ ≤
        C * ‖(2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a‖ /
          ‖a‖ ^ m := by
  let B_log : ℝ := ∑ k ∈ Finset.Icc 1 m,
    |(_root_.bernoulli (k + 1) : ℝ)| / ((k : ℝ) * ((k : ℝ) + 1))
  let K_rem : ℝ := Complex.stirlingSectorConst m δ
  have hK_rem_nn : 0 ≤ K_rem := Complex.stirlingSectorConst_nonneg m hδ hδπ
  have hB_log_nn : 0 ≤ B_log := Finset.sum_nonneg fun _ _ ↦ by positivity
  let E : Polynomial ℚ := recipGammaExpPoly m
  let N_deg : ℕ := max (m + 1) (E.natDegree + 1)
  let C_poly : ℝ := ∑ n ∈ Finset.range N_deg, |(E.coeff n : ℝ)|
  let C_exp : ℝ := B_log ^ (m + 1) * (((m + 1).succ : ℝ) * (((m + 1).factorial * (m + 1) : ℝ)⁻¹))
  let C : ℝ := 2 * Real.exp 1 * K_rem + C_exp + C_poly + 1
  let R : ℝ := max 1 (max B_log K_rem + 1)
  refine ⟨C, by positivity, R, le_max_left _ _, fun a harg hR ↦ ?_⟩
  have ha1 : 1 ≤ ‖a‖ := (le_max_left _ _).trans hR
  have ha0 : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ha1)
  have ha_slit : a ∈ slitPlane := Complex.mem_slitPlane_of_abs_arg_le hδ harg ha0
  have hG_inv : (Complex.Gamma a)⁻¹ = Complex.exp (-TauCeti.logGamma a) := by
    rw [← TauCeti.exp_logGamma ha_slit, Complex.exp_neg]
  let L : ℂ := (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a
  let S : ℂ := ((recipGammaLogPoly m).map (algebraMap ℚ ℂ)).eval a⁻¹
  let rem : ℂ := -(TauCeti.logGamma a - Complex.stirlingApprox m a)
  have hS_eq : S = -∑ k ∈ Finset.Icc 1 m,
      ((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1) * a ^ k) :=
    recipGammaLogPoly_eval_inv m ha0
  have hlog_eq : -TauCeti.logGamma a =
      -((a - 1 / 2) * Complex.log a - a + (Real.log (2 * Real.pi) / 2 : ℝ)) + S + rem := by
    rw [hS_eq]; dsimp only [rem]; rw [Complex.stirlingApprox_def]; ring
  have hG_fac : (Complex.Gamma a)⁻¹ = L * Complex.exp (S + rem) := by
    rw [hG_inv, hlog_eq, add_assoc, Complex.exp_add]
    rw [show Complex.exp (-((a - 1 / 2) * Complex.log a - a + (Real.log (2 * Real.pi) / 2 : ℝ))) =
      L from (stirlingLeading_eq_exp a ha0).symm]
  have hS_norm : ‖S‖ ≤ B_log / ‖a‖ := by
    rw [hS_eq, norm_neg]
    calc ‖∑ k ∈ Finset.Icc 1 m,
            ((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1) * a ^ k)‖
        ≤ ∑ k ∈ Finset.Icc 1 m,
            ‖((_root_.bernoulli (k + 1) : ℝ) : ℂ) / ((k : ℂ) * ((k : ℂ) + 1) * a ^ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 m,
            |(_root_.bernoulli (k + 1) : ℝ)| / ((k : ℝ) * ((k : ℝ) + 1)) / ‖a‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hB_abs :
              ‖((_root_.bernoulli (k + 1) : ℝ) : ℂ)‖ = |(_root_.bernoulli (k + 1) : ℝ)| := by
            simp
          have hk1_norm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [norm_div, norm_mul, norm_mul, hB_abs, Complex.norm_natCast,
            Complex.norm_pow, hk1_norm]
          have hpow : ‖a‖ ≤ ‖a‖ ^ k := le_self_pow₀ ha1 (by omega : k ≠ 0)
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
          have hpos : 0 < (k : ℝ) * ((k : ℝ) + 1) * ‖a‖ := by positivity
          have hden := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) + 1))
          refine (div_le_div_of_nonneg_left (abs_nonneg _) hpos hden).trans_eq ?_
          field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : ‖a‖ ≠ 0)]
      _ = B_log / ‖a‖ := by rw [← Finset.sum_div]
  have ha_ge_max : max B_log K_rem + 1 ≤ ‖a‖ := (le_max_right _ _).trans hR
  have hS_one : ‖S‖ ≤ 1 := hS_norm.trans ((div_le_one (by linarith)).mpr
    (by linarith [le_max_left B_log K_rem]))
  have hrem_bd_max : ‖rem‖ ≤ K_rem / ‖a‖ ^ max m 1 := by
    dsimp only [rem, K_rem]
    rw [norm_neg]
    exact Complex.norm_logGamma_sub_stirlingApprox_le m hδ hδπ harg ha0
  have hrem_bd : ‖rem‖ ≤ K_rem / ‖a‖ ^ m := by
    have hpow : ‖a‖ ^ m ≤ ‖a‖ ^ max m 1 := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [ha1]
      · rw [max_eq_left (Nat.pos_of_ne_zero hm)]
    exact hrem_bd_max.trans (div_le_div_of_nonneg_left hK_rem_nn (pow_pos (by linarith) m) hpow)
  have hrem_one : ‖rem‖ ≤ 1 := by
    have ha_le_pow : ‖a‖ ≤ ‖a‖ ^ max m 1 :=
      le_self_pow₀ ha1 (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)))
    exact hrem_bd_max.trans ((div_le_one (pow_pos (by linarith) (max m 1))).mpr
      (le_trans (by linarith [le_max_right B_log K_rem]) ha_le_pow))
  have hterm1 : ‖Complex.exp (S + rem) - Complex.exp S‖ ≤ 2 * Real.exp 1 * K_rem / ‖a‖ ^ m := by
    rw [Complex.exp_add, show Complex.exp S * Complex.exp rem - Complex.exp S =
        Complex.exp S * (Complex.exp rem - 1) by ring, norm_mul]
    have h1 : ‖Complex.exp S‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm S).trans hS_one)
    have h2 : ‖Complex.exp rem - 1‖ ≤ 2 * (K_rem / ‖a‖ ^ m) :=
      (Complex.norm_exp_sub_one_le hrem_one).trans (mul_le_mul_of_nonneg_left hrem_bd zero_le_two)
    exact (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos 1).le).trans_eq (by ring)
  let E_val : ℂ := ∑ k ∈ Finset.range (m + 1), S ^ k / (k.factorial : ℂ)
  have hE_eval : ((E.map (algebraMap ℚ ℂ)).eval a⁻¹) = E_val := by
    dsimp only [E, recipGammaExpPoly, E_val, S]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      eq_ratCast, Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul, mul_comm]
  have hterm2 : ‖Complex.exp S - E_val‖ ≤ C_exp / ‖a‖ ^ m := by
    have hbd := Complex.exp_bound hS_one (Nat.succ_pos m)
    have hpow_le : ‖S‖ ^ (m + 1) ≤ B_log ^ (m + 1) / ‖a‖ ^ m := by
      calc ‖S‖ ^ (m + 1) ≤ (B_log / ‖a‖) ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg S) hS_norm _
        _ = B_log ^ (m + 1) / ‖a‖ ^ (m + 1) := div_pow _ _ _
        _ ≤ B_log ^ (m + 1) / ‖a‖ ^ m :=
            div_le_div_of_nonneg_left (pow_nonneg hB_log_nn _) (pow_pos (by linarith) m)
              (by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) m) ha1)
    have hcoeff_nn : 0 ≤ (((m + 1).succ : ℝ) * (((m + 1).factorial * (m + 1) : ℝ)⁻¹)) := by
      positivity
    calc ‖Complex.exp S - E_val‖
        ≤ ‖S‖ ^ (m + 1) * (((m + 1).succ : ℝ) * (((m + 1).factorial * (m + 1) : ℝ)⁻¹)) := by
          simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hbd
      _ ≤ (B_log ^ (m + 1) / ‖a‖ ^ m) *
            (((m + 1).succ : ℝ) * (((m + 1).factorial * (m + 1) : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_right hpow_le hcoeff_nn
      _ = C_exp / ‖a‖ ^ m := by dsimp only [C_exp]; ring
  have hterm3 :
      ‖E_val - ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖ ≤
        C_poly / ‖a‖ ^ m := by
    have hE_sum :
        E_val = ∑ n ∈ Finset.range N_deg, ((E.coeff n : ℚ) : ℂ) * a⁻¹ ^ n := by
      rw [← hE_eval]
      have hdeg_lt : (E.map (algebraMap ℚ ℂ)).natDegree < N_deg := by
        have h1 : (E.map (algebraMap ℚ ℂ)).natDegree ≤ E.natDegree := Polynomial.natDegree_map_le
        dsimp only [N_deg]; omega
      rw [Polynomial.eval_eq_sum_range' hdeg_lt a⁻¹]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [Polynomial.coeff_map, eq_ratCast]
    have hlow_sum :
        ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r =
          ∑ r ∈ (Finset.range N_deg).filter (fun n ↦ n < m),
            ((E.coeff r : ℚ) : ℂ) * a⁻¹ ^ r := by
      have hfil : (Finset.range N_deg).filter (fun n ↦ n < m) = Finset.range m := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range, N_deg]; omega
      rw [hfil]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [recipGammaExpPoly_coeff_eq m r hr.le, inv_pow, div_eq_mul_inv]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range N_deg) (fun n ↦ n < m)
      (fun n ↦ ((E.coeff n : ℚ) : ℂ) * a⁻¹ ^ n)).symm
    rw [hE_sum, hlow_sum, hsplit, add_sub_cancel_left]
    calc ‖∑ n ∈ (Finset.range N_deg).filter (fun n ↦ ¬ n < m), ((E.coeff n : ℚ) : ℂ) * a⁻¹ ^ n‖
        ≤ ∑ n ∈ (Finset.range N_deg).filter (fun n ↦ ¬ n < m),
            ‖((E.coeff n : ℚ) : ℂ) * a⁻¹ ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.range N_deg).filter (fun n ↦ ¬ n < m),
            |(E.coeff n : ℝ)| / ‖a‖ ^ m := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_filter] at hn
          have hnm : m ≤ n := Nat.le_of_not_lt hn.2
          rw [norm_mul, norm_pow, norm_inv, show ‖((E.coeff n : ℚ) : ℂ)‖ = |(E.coeff n : ℝ)| by
            rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]]
          have hinv_le : (‖a‖⁻¹) ^ n ≤ (‖a‖⁻¹) ^ m :=
            pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ha1) hnm
          calc |(E.coeff n : ℝ)| * (‖a‖⁻¹) ^ n ≤ |(E.coeff n : ℝ)| * (‖a‖⁻¹) ^ m :=
                mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)
            _ = |(E.coeff n : ℝ)| / ‖a‖ ^ m := by rw [inv_pow, div_eq_mul_inv]
      _ ≤ ∑ n ∈ Finset.range N_deg, |(E.coeff n : ℝ)| / ‖a‖ ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = C_poly / ‖a‖ ^ m := by rw [← Finset.sum_div]
  have hdiff :
      ‖Complex.exp (S + rem) - ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖ ≤
        C / ‖a‖ ^ m := by
    rw [show Complex.exp (S + rem) - ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r =
        (Complex.exp (S + rem) - Complex.exp S) + (Complex.exp S - E_val) +
          (E_val - ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r) by ring]
    have hone : (0 : ℝ) ≤ 1 / ‖a‖ ^ m := by positivity
    calc ‖Complex.exp (S + rem) - Complex.exp S + (Complex.exp S - E_val) +
            (E_val - ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r)‖
        ≤ ‖Complex.exp (S + rem) - Complex.exp S + (Complex.exp S - E_val)‖ +
            ‖E_val - ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖ :=
          norm_add_le _ _
      _ ≤ ‖Complex.exp (S + rem) - Complex.exp S‖ + ‖Complex.exp S - E_val‖ +
            ‖E_val - ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 2 * Real.exp 1 * K_rem / ‖a‖ ^ m + C_exp / ‖a‖ ^ m + C_poly / ‖a‖ ^ m :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ 2 * Real.exp 1 * K_rem / ‖a‖ ^ m + C_exp / ‖a‖ ^ m + C_poly / ‖a‖ ^ m + 1 / ‖a‖ ^ m :=
          le_add_of_nonneg_right hone
      _ = C / ‖a‖ ^ m := by dsimp only [C]; ring
  rw [hG_fac, ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_left hdiff (norm_nonneg L)).trans_eq (by ring)

/-! ### 5. Concrete evaluations, boundary non-integrability, and pole sharpness witnesses -/

/-- Concrete evaluation `Complex.slitUpperIncompleteGamma 1 1 = Complex.exp (-1)`. -/
theorem slitUpperIncompleteGamma_one_one : slitUpperIncompleteGamma 1 1 = Complex.exp (-1) :=
  slitUpperIncompleteGamma_one_left one_mem_slitPlane

/-- Concrete evaluation `Complex.regularizedUpperGamma 1 1 = Complex.exp (-1)`. -/
theorem regularizedUpperGamma_one_one : regularizedUpperGamma 1 1 = Complex.exp (-1) :=
  regularizedUpperGamma_one_left one_mem_slitPlane

/-- Concrete evaluation `Complex.slitUpperIncompleteGamma 2 1 = 2 * Complex.exp (-1)`. -/
theorem slitUpperIncompleteGamma_two_one : slitUpperIncompleteGamma 2 1 = 2 * Complex.exp (-1) := by
  have h := slitUpperIncompleteGamma_add_one 1 one_mem_slitPlane
  norm_num [slitUpperIncompleteGamma_one_one] at h
  linear_combination h

/-- At parameter `0`, `Complex.regularizedUpperGamma 0 z = 0` by Mathlib's totalization
`Complex.Gamma 0 = 0`. -/
@[simp]
theorem regularizedUpperGamma_zero_left (z : ℂ) :
    regularizedUpperGamma 0 z = 0 := by
  rw [regularizedUpperGamma_def, Complex.Gamma_zero, div_zero]

/-- At nonpositive integer parameters `-n`, `Complex.regularizedUpperGamma (-n) z = 0` by
Mathlib's totalization `Complex.Gamma (-n) = 0`. -/
theorem regularizedUpperGamma_neg_natCast (n : ℕ) (z : ℂ) :
    regularizedUpperGamma (-(n : ℂ)) z = 0 := by
  rw [regularizedUpperGamma_def, Complex.Gamma_neg_nat_eq_zero, div_zero]

/-- Boundary non-integrability witness: at `a = 0` and `z = 0 ∉ slitPlane`, the defining
integrand `t ↦ (0 + t) ^ (0 - 1) * Complex.exp (-(0 + t))` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_add_ofReal_cpow_mul_exp_neg_zero :
    ¬ IntegrableOn (fun t : ℝ ↦ ((0 : ℂ) + (t : ℂ)) ^ ((0 : ℂ) - 1) *
      Complex.exp (-((0 : ℂ) + (t : ℂ)))) (Ioi 0) := by
  intro hint
  have hre : IntegrableOn (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-t)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hint)
      (fun t (_ : 0 < t) ↦ ?_) measurableSet_Ioi
    change (((0 : ℂ) + (t : ℂ)) ^ ((0 : ℂ) - 1) *
      Complex.exp (-((0 : ℂ) + (t : ℂ)))).re = t ^ ((0 : ℝ) - 1) * Real.exp (-t)
    rw [zero_add, zero_sub, zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.rpow_neg_one]
  exact Real.not_integrableOn_rpow_mul_exp_neg_Ioi_zero le_rfl hre

/-- Negative-real-axis pole sharpness for `exists_norm_one_div_Gamma_sub_stirling_le`:
when `1 ≤ m`, the angular margin `0 < δ` cannot be omitted (`δ = 0`), since at every negative
integer `a = -(n + 1)` (`n : ℕ`) of arbitrarily large norm, `(Complex.Gamma a)⁻¹ = 0` while the
truncated series `∑_{r < m} c_r / a^r` tends to `c_0 = 1`. -/
theorem not_exists_uniform_bound_one_div_Gamma_sub_stirling_all_arg {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ C > (0 : ℝ), ∃ R ≥ (1 : ℝ), ∀ a : ℂ, R ≤ ‖a‖ →
      ‖(Complex.Gamma a)⁻¹ -
          (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a *
            ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖ ≤
        C * ‖(2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a‖ /
          ‖a‖ ^ m := by
  rintro ⟨C, hC, R, hR, hbound⟩
  let B : ℝ := ∑ r ∈ Finset.Ico 1 m, |(recipGammaStirlingCoeff r : ℝ)|
  let n : ℕ := Nat.ceil (max R (2 * (B + C))) + 2
  let a : ℂ := -((n : ℕ) : ℂ)
  have han_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have han_ge_R : R ≤ ‖a‖ := by
    have h1 : R ≤ max R (2 * (B + C)) := le_max_left _ _
    have h2 : max R (2 * (B + C)) ≤ Nat.ceil (max R (2 * (B + C))) := Nat.le_ceil _
    rw [show ‖a‖ = (n : ℝ) by simp [a]]; dsimp only [n]; push_cast; linarith
  have han_gt : 2 * (B + C) < (n : ℝ) := by
    have h1 : 2 * (B + C) ≤ max R (2 * (B + C)) := le_max_right _ _
    have h2 : max R (2 * (B + C)) ≤ Nat.ceil (max R (2 * (B + C))) := Nat.le_ceil _
    dsimp only [n]; push_cast; linarith
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at han_ge_R; linarith
  let L : ℂ := (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a
  have hL_ne : L ≠ 0 := by
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl ha0))) (Complex.exp_ne_zero a)
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  have hbd := hbound a han_ge_R
  rw [Complex.Gamma_neg_nat_eq_zero n, inv_zero, zero_sub, norm_neg, norm_mul] at hbd
  have hsum_low :
      (1 / 2 : ℝ) ≤ ‖∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖ := by
    have hsplit :
        ∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r =
          1 + ∑ r ∈ Finset.Ico 1 m, (recipGammaStirlingCoeff r : ℂ) / a ^ r := by
      have h1 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]
      simp
    have htail :
        ‖∑ r ∈ Finset.Ico 1 m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖ ≤ 1 / 2 := by
      calc ‖∑ r ∈ Finset.Ico 1 m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖
          ≤ ∑ r ∈ Finset.Ico 1 m, ‖(recipGammaStirlingCoeff r : ℂ) / a ^ r‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.Ico 1 m, |(recipGammaStirlingCoeff r : ℝ)| / (n : ℝ) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            rw [Finset.mem_Ico] at hr
            rw [norm_div, norm_pow, show ‖(recipGammaStirlingCoeff r : ℂ)‖ =
              |(recipGammaStirlingCoeff r : ℝ)| by
                rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs],
              show ‖a‖ = (n : ℝ) by simp [a]]
            exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
              (le_self_pow₀ han_ge_one (by omega : r ≠ 0))
        _ = B / (n : ℝ) := by rw [← Finset.sum_div]
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [hC]
    have hrev := norm_sub_norm_le (1 : ℂ)
      (-(∑ r ∈ Finset.Ico 1 m, (recipGammaStirlingCoeff r : ℂ) / a ^ r))
    rw [sub_neg_eq_add, norm_neg, norm_one] at hrev
    rw [hsplit]
    linarith [hrev, htail]
  have han_m : (n : ℝ) ≤ (n : ℝ) ^ m := le_self_pow₀ han_ge_one (by omega : m ≠ 0)
  have h1 : ‖L‖ * (1 / 2 : ℝ) ≤ C * ‖L‖ / (n : ℝ) ^ m := by
    calc ‖L‖ * (1 / 2 : ℝ) ≤
          ‖L‖ * ‖∑ r ∈ Finset.range m, (recipGammaStirlingCoeff r : ℂ) / a ^ r‖ :=
          mul_le_mul_of_nonneg_left hsum_low hL_pos.le
      _ ≤ C * ‖L‖ / (n : ℝ) ^ m := by simpa only [L, show ‖a‖ = (n : ℝ) by simp [a]] using hbd
  have h2 : (1 / 2 : ℝ) ≤ C / (n : ℝ) ^ m :=
    (mul_le_mul_iff_right₀ hL_pos).mp (by linear_combination h1)
  have h3 : (n : ℝ) ≤ 2 * C := by
    rw [le_div_iff₀ (pow_pos (by positivity) m)] at h2
    linarith
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

end Complex

end
