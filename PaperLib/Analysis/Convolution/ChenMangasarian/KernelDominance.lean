module

public import PaperLib.Analysis.Convolution.ChenMangasarian.CanonicalKernels

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dominance Ordering of Canonical Chen–Mangasarian Smoothing Kernels

This module proves the canonical half-line cumulative distribution dominance chain, pointwise
absolute-value smoothing dominance chain, and first-moment dominance chain across the six canonical
symmetric Chen–Mangasarian smoothing densities from `CanonicalKernels`:

1. **Half-line CDF dominance chain** for all $S \ge 0$:
   $$1 - \frac{4}{4 + S^2} \le \sqrt{1 - \frac{4}{4 + S^2}}
     = 2 \int_{[0, S]} \rho_6(s)\,\mathrm{d}s
     \le 2 \int_{[0, S]} \rho_5(s)\,\mathrm{d}s
     \le 2 \int_{[0, S]} \rho_4(s)\,\mathrm{d}s
     \le 2 \int_{[0, S]} \rho_3(s)\,\mathrm{d}s
     \le 2 \int_{[0, S]} \rho_2(s)\,\mathrm{d}s
     \le 2 \int_{[0, S]} \rho_1(s)\,\mathrm{d}s.$$
2. **Induced smoothing order** for all $\mu > 0$ and $x \in \mathbb{R}$:
   $$|x| \le \phi_{\rho_1}(\mu, x) \le \phi_{\rho_2}(\mu, x) \le \phi_{\rho_3}(\mu, x)
     \le \phi_{\rho_4}(\mu, x) \le \phi_{\rho_5}(\mu, x) \le \phi_{\rho_6}(\mu, x).$$
3. **First-moment dominance chain**:
   $$\kappa(\rho_1) \le \kappa(\rho_2) \le \kappa(\rho_3) \le \kappa(\rho_4)
     \le \kappa(\rho_5) \le \kappa(\rho_6).$$

## Main declarations

- `MeasureTheory.one_sub_four_div_le_two_mul_setIntegral_Icc_algebraicKernel`,
  `MeasureTheory.two_mul_setIntegral_Icc_algebraicKernel_le_logisticPDFReal`,
  `MeasureTheory.two_mul_setIntegral_Icc_logisticPDFReal_le_gaussianPDFReal`,
  `MeasureTheory.two_mul_setIntegral_Icc_gaussianPDFReal_le_epanechnikovKernel`,
  `MeasureTheory.two_mul_setIntegral_Icc_epanechnikovKernel_le_biweightKernel`,
  `MeasureTheory.two_mul_setIntegral_Icc_biweightKernel_le_triweightKernel`,
  `MeasureTheory.two_mul_setIntegral_Icc_canonical_chain`.
- `MeasureTheory.cmAbsSmooth_triweightKernel_le_biweightKernel`,
  `MeasureTheory.cmAbsSmooth_biweightKernel_le_epanechnikovKernel`,
  `MeasureTheory.cmAbsSmooth_epanechnikovKernel_le_gaussianPDFReal`,
  `MeasureTheory.cmAbsSmooth_gaussianPDFReal_le_logisticPDFReal`,
  `MeasureTheory.cmAbsSmooth_logisticPDFReal_le_algebraicKernel`,
  `MeasureTheory.cmAbsSmooth_canonical_chain`.
- `MeasureTheory.cmFirstMoment_canonical_chain`.
-/

public section

noncomputable section

namespace MeasureTheory

open Set

/-! ### Section 1: Pairwise Half-Line CDF Inequalities and Chain -/

section CumulativeDominance

private lemma two_mul_setIntegral_Icc_le_of_singleCrossing {ρA ρB : ℝ → ℝ}
    (hA : IsSymmetricSmoothingDensity ρA) (hB : IsSymmetricSmoothingDensity ρB)
    {s₀ : ℝ} (hle : ∀ s ∈ Icc (0 : ℝ) s₀, ρB s ≤ ρA s)
    (hge : ∀ s ∈ Ici s₀, ρA s ≤ ρB s) {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, ρB s ≤ 2 * ∫ s in Icc (0 : ℝ) S, ρA s :=
  mul_le_mul_of_nonneg_left (hA.setIntegral_Icc_le_of_singleCrossing hB hle hge hS) zero_le_two

private lemma one_sub_four_div_le_sqrt (S : ℝ) :
    1 - 4 / (4 + S ^ 2) ≤ √(1 - 4 / (4 + S ^ 2)) := by
  have hpos : 0 < 4 + S ^ 2 := by positivity
  have hle : 4 / (4 + S ^ 2) ≤ 1 := (div_le_one hpos).mpr (by linarith [sq_nonneg S])
  have hnn : 0 ≤ 1 - 4 / (4 + S ^ 2) := sub_nonneg.mpr hle
  have h1 : 1 - 4 / (4 + S ^ 2) ≤ 1 := sub_le_self 1 (by positivity)
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- Elementary rational lower bound
$1 - \frac{4}{4 + S^2} \le 2\int_{[0, S]} \rho_6(s)\,\mathrm{d}s$ for $S \ge 0$. -/
theorem one_sub_four_div_le_two_mul_setIntegral_Icc_algebraicKernel {S : ℝ} (hS : 0 ≤ S) :
    1 - 4 / (4 + S ^ 2) ≤ 2 * ∫ s in Icc (0 : ℝ) S, algebraicKernel s := by
  rw [two_mul_setIntegral_Icc_algebraicKernel_eq_sqrt hS]
  exact one_sub_four_div_le_sqrt S

/-- Half-line CDF dominance of the logistic kernel over the algebraic kernel for $S \ge 0$:
$2\int_{[0, S]} \rho_6(s)\,\mathrm{d}s \le 2\int_{[0, S]} \rho_5(s)\,\mathrm{d}s$. -/
theorem two_mul_setIntegral_Icc_algebraicKernel_le_logisticPDFReal {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, algebraicKernel s ≤
      2 * ∫ s in Icc (0 : ℝ) S, TauCeti.Probability.logisticPDFReal 0 1 s := by
  rw [two_mul_setIntegral_Icc_algebraicKernel hS, two_mul_setIntegral_Icc_logisticPDFReal hS]
  set u : ℝ := S / 2
  have hu : 0 ≤ u := div_nonneg hS zero_le_two
  have hS_eq : S = 2 * u := by dsimp only [u]; ring
  have hsqrt_eq : √(S ^ 2 + 4) = 2 * √(u ^ 2 + 1) := by
    rw [hS_eq, show (2 * u) ^ 2 + 4 = 2 ^ 2 * (u ^ 2 + 1) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hdiv_eq : S / √(S ^ 2 + 4) = u / √(u ^ 2 + 1) := by
    rw [hsqrt_eq, hS_eq]
    field_simp
  rw [hdiv_eq, Real.tanh_eq_sinh_div_cosh]
  have hden1 : 0 < √(u ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hden2 : 0 < Real.cosh u := Real.cosh_pos u
  rw [div_le_div_iff₀ hden1 hden2]
  have hsinh : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu
  have hsq : (u * Real.cosh u) ^ 2 ≤ (Real.sinh u * √(u ^ 2 + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.cosh_sq, Real.sq_sqrt (by positivity)]
    have hu_sq : u ^ 2 ≤ Real.sinh u ^ 2 := by nlinarith
    nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sinh_nonneg_iff.mpr hu) hden1.le) hsq

private lemma logisticPDFReal_zero_one_eq_inv_four_mul_cosh_sq (s : ℝ) :
    TauCeti.Probability.logisticPDFReal 0 1 s = (4 * Real.cosh (s / 2) ^ 2)⁻¹ := by
  rw [logisticPDFReal_zero_one_apply, Real.cosh_eq]
  have hexp_pos : 0 < Real.exp (-(s / 2)) := Real.exp_pos _
  have h1 : Real.exp (s / 2) = (Real.exp (-(s / 2)))⁻¹ := by
    rw [← Real.exp_neg, neg_neg]
  have h2 : Real.exp (-s) = Real.exp (-(s / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  field_simp [hexp_pos.ne']
  ring

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := fun t ↦ by
    have hd := ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
      (Real.hasDerivAt_sinh t)
    convert hd using 1
    ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici, mem_Ioi] at ht
        rw [(hderiv t).deriv]
        exact mul_nonneg ht.le (Real.sinh_nonneg_iff.mpr ht.le)
  have h0 : f 0 ≤ f u := hmono self_mem_Ici hu hu
  dsimp only [f] at h0
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

/-- Half-line CDF dominance of the standard Gaussian kernel over the logistic kernel for
$S \ge 0$:
$2\int_{[0, S]} \rho_5(s)\,\mathrm{d}s \le 2\int_{[0, S]} \rho_4(s)\,\mathrm{d}s$. -/
theorem two_mul_setIntegral_Icc_logisticPDFReal_le_gaussianPDFReal {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, TauCeti.Probability.logisticPDFReal 0 1 s ≤
      2 * ∫ s in Icc (0 : ℝ) S, ProbabilityTheory.gaussianPDFReal 0 1 s := by
  let h : ℝ → ℝ := fun s ↦ Real.cosh (s / 2) * Real.exp (-s ^ 2 / 4)
  let c : ℝ := √(√(2 * Real.pi) / 4)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = √(2 * Real.pi) / 4 := Real.sq_sqrt (by positivity)
  have hderiv : ∀ s : ℝ,
      HasDerivAt h ((1 / 2 : ℝ) * (Real.sinh (s / 2) - s * Real.cosh (s / 2)) *
        Real.exp (-s ^ 2 / 4)) s := fun s ↦ by
    have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (t / 2)) (Real.sinh (s / 2) * (1 / 2)) s := by
      simpa using ((hasDerivAt_id' s).div_const 2).cosh
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4))
        (Real.exp (-s ^ 2 / 4) * (-(2 * s) / 4)) s := by
      convert (((hasDerivAt_pow 2 s).fun_neg).div_const 4).exp using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    convert hcosh.fun_mul hexp using 1
    ring
  have hanti : AntitoneOn h (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [interior_Ici, mem_Ioi] at hs
        rw [(hderiv s).deriv]
        have hs2 : 0 ≤ s / 2 := div_nonneg hs.le zero_le_two
        have hsinh : Real.sinh (s / 2) ≤ s * Real.cosh (s / 2) :=
          (sinh_le_mul_cosh hs2).trans
            (mul_le_mul_of_nonneg_right (by linarith [hs]) (Real.cosh_pos _).le)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hsinh))
          (Real.exp_pos _).le
  have hh0 : h 0 = 1 := by
    dsimp only [h]
    simp [Real.cosh_zero]
  have hc_lt_one : c < 1 := by
    have hpi4 : √(2 * Real.pi) < 4 :=
      Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4) |>.mpr
        (by rw [show (4 : ℝ) ^ 2 = 16 by norm_num]; linarith [Real.pi_lt_four])
    exact Real.sqrt_lt' zero_lt_one |>.mpr (by rw [one_pow]; linarith)
  have hh4_le : h 4 ≤ 1 / 3 := by
    dsimp only [h]
    rw [show (4 : ℝ) / 2 = 2 by norm_num, show -(4 : ℝ) ^ 2 / 4 = -4 by norm_num, Real.cosh_eq,
      div_mul_eq_mul_div, add_mul, ← Real.exp_add, ← Real.exp_add,
      show (2 : ℝ) + -4 = -2 by norm_num, show (-2 : ℝ) + -4 = -6 by norm_num]
    have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
    have hexp6 : Real.exp (-6 : ℝ) ≤ 1 / 3 :=
      (Real.exp_le_exp.mpr (by norm_num : (-6 : ℝ) ≤ -2)).trans hexp2
    linarith
  have hthird_le_c : 1 / 3 ≤ c := by
    have h2pi : (2 : ℝ) < √(2 * Real.pi) :=
      Real.lt_sqrt_of_sq_lt
        (by rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; linarith [Real.pi_gt_three])
    exact Real.le_sqrt_of_sq_le (by rw [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]; linarith)
  have hmem_ivt : c ∈ Icc (h 4) (h 0) := ⟨hh4_le.trans hthird_le_c, hc_lt_one.le.trans_eq hh0.symm⟩
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 4)
    (by fun_prop : Continuous h).continuousOn hmem_ivt
  have hh_sq : ∀ s : ℝ, h s ^ 2 = Real.cosh (s / 2) ^ 2 * Real.exp (-s ^ 2 / 2) := fun s ↦ by
    dsimp only [h]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hle_of : ∀ s : ℝ, c ≤ h s →
      TauCeti.Probability.logisticPDFReal 0 1 s ≤ ProbabilityTheory.gaussianPDFReal 0 1 s :=
    fun s hcs ↦ by
      have hsq : √(2 * Real.pi) / 4 ≤ Real.cosh (s / 2) ^ 2 * Real.exp (-s ^ 2 / 2) := by
        rw [← hc_sq, ← hh_sq s]
        exact sq_le_sq' (by linarith [hc_pos]) hcs
      rw [logisticPDFReal_zero_one_eq_inv_four_mul_cosh_sq, gaussianPDFReal_zero_one_apply]
      have hden1 : 0 < 4 * Real.cosh (s / 2) ^ 2 := by positivity
      have hden2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      simp only [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
      rw [div_le_div_iff₀ hden1 hden2,
        show Real.exp (-s ^ 2 / 2) * (4 * Real.cosh (s / 2) ^ 2) =
          4 * (Real.cosh (s / 2) ^ 2 * Real.exp (-s ^ 2 / 2)) by ring]
      linarith
  have hge_of : ∀ s : ℝ, h s ≤ c →
      ProbabilityTheory.gaussianPDFReal 0 1 s ≤ TauCeti.Probability.logisticPDFReal 0 1 s :=
    fun s hsc ↦ by
      have hh_nn : 0 ≤ h s := by dsimp only [h]; positivity
      have hsq : Real.cosh (s / 2) ^ 2 * Real.exp (-s ^ 2 / 2) ≤ √(2 * Real.pi) / 4 := by
        rw [← hc_sq, ← hh_sq s]
        exact sq_le_sq' (by linarith) hsc
      rw [logisticPDFReal_zero_one_eq_inv_four_mul_cosh_sq, gaussianPDFReal_zero_one_apply]
      have hden1 : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hden2 : 0 < 4 * Real.cosh (s / 2) ^ 2 := by positivity
      simp only [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
      rw [div_le_div_iff₀ hden1 hden2,
        show Real.exp (-s ^ 2 / 2) * (4 * Real.cosh (s / 2) ^ 2) =
          4 * (Real.cosh (s / 2) ^ 2 * Real.exp (-s ^ 2 / 2)) by ring]
      linarith
  refine two_mul_setIntegral_Icc_le_of_singleCrossing
    isSymmetricSmoothingDensity_gaussianPDFReal_zero_one
    isSymmetricSmoothingDensity_logisticPDFReal_zero_one
    (s₀ := s₀) (fun s hs ↦ hle_of s (hs₀_eq ▸ hanti hs.1 hs₀_mem.1 hs.2))
    (fun s hs ↦ hge_of s (hs₀_eq ▸ hanti hs₀_mem.1 (hs₀_mem.1.trans (mem_Ici.mp hs)) hs)) hS

/-- Half-line CDF dominance of the Epanechnikov kernel over the standard Gaussian kernel for
$S \ge 0$:
$2\int_{[0, S]} \rho_4(s)\,\mathrm{d}s \le 2\int_{[0, S]} \rho_3(s)\,\mathrm{d}s$. -/
theorem two_mul_setIntegral_Icc_gaussianPDFReal_le_epanechnikovKernel {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, ProbabilityTheory.gaussianPDFReal 0 1 s ≤
      2 * ∫ s in Icc (0 : ℝ) S, epanechnikovKernel s := by
  let q : ℝ → ℝ := fun s ↦ (1 - s ^ 2) * Real.exp (s ^ 2 / 2)
  let c : ℝ := 4 / (3 * √(2 * Real.pi))
  have hderiv : ∀ s : ℝ, HasDerivAt q (-s * (1 + s ^ 2) * Real.exp (s ^ 2 / 2)) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * s)) s := by
      convert (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) (Real.exp (s ^ 2 / 2) * s) s := by
      convert ((hasDerivAt_pow 2 s).div_const 2).exp using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    convert h1.fun_mul h2 using 1
    ring
  have hanti : AntitoneOn q (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [interior_Ici, mem_Ioi] at hs
        rw [(hderiv s).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (by positivity))
          (Real.exp_pos _).le
  have hq0 : q 0 = 1 := by dsimp only [q]; norm_num
  have hq1 : q 1 = 0 := by dsimp only [q]; norm_num
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_lt : c < 1 := by
    have h43 : 4 / 3 < √(2 * Real.pi) :=
      Real.lt_sqrt_of_sq_lt
        (by rw [show (4 / 3 : ℝ) ^ 2 = 16 / 9 by norm_num]; linarith [Real.pi_gt_three])
    dsimp only [c]
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc' zero_le_one
    (by fun_prop : Continuous q).continuousOn ⟨hq1.symm ▸ hc_pos.le, hc_lt.le.trans_eq hq0.symm⟩
  have hle_of : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ q s →
      ProbabilityTheory.gaussianPDFReal 0 1 s ≤ epanechnikovKernel s := fun s hs hcs ↦ by
    rw [gaussianPDFReal_zero_one_apply, epanechnikovKernel_apply,
      ite_eq_left (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩), neg_div, Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_right hcs
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (inv_nonneg.mpr (Real.exp_pos (s ^ 2 / 2)).le))
    have hpi_ne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp_ne : Real.exp (s ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
    calc (√(2 * Real.pi))⁻¹ * (Real.exp (s ^ 2 / 2))⁻¹
        = c * ((3 / 4) * (Real.exp (s ^ 2 / 2))⁻¹) := by
          dsimp only [c]; field_simp [hpi_ne, hexp_ne]
      _ ≤ q s * ((3 / 4) * (Real.exp (s ^ 2 / 2))⁻¹) := hmul
      _ = 3 / 4 * (1 - s ^ 2) := by dsimp only [q]; field_simp [hexp_ne]
  have hge_of : ∀ s ∈ Icc (0 : ℝ) 1, q s ≤ c →
      epanechnikovKernel s ≤ ProbabilityTheory.gaussianPDFReal 0 1 s := fun s hs hsc ↦ by
    rw [gaussianPDFReal_zero_one_apply, epanechnikovKernel_apply,
      ite_eq_left (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩), neg_div, Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_right hsc
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (inv_nonneg.mpr (Real.exp_pos (s ^ 2 / 2)).le))
    have hpi_ne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp_ne : Real.exp (s ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
    calc 3 / 4 * (1 - s ^ 2)
        = q s * ((3 / 4) * (Real.exp (s ^ 2 / 2))⁻¹) := by
          dsimp only [q]; field_simp [hexp_ne]
      _ ≤ c * ((3 / 4) * (Real.exp (s ^ 2 / 2))⁻¹) := hmul
      _ = (√(2 * Real.pi))⁻¹ * (Real.exp (s ^ 2 / 2))⁻¹ := by
          dsimp only [c]; field_simp [hpi_ne, hexp_ne]
  refine two_mul_setIntegral_Icc_le_of_singleCrossing
    isSymmetricSmoothingDensity_epanechnikovKernel
    isSymmetricSmoothingDensity_gaussianPDFReal_zero_one (s₀ := s₀)
    (fun s hs ↦ hle_of s ⟨hs.1, hs.2.trans hs₀_mem.2⟩ (hs₀_eq ▸ hanti hs.1 hs₀_mem.1 hs.2))
    (fun s hs ↦ ?_) hS
  rcases le_or_gt s 1 with hs1 | hs1
  · exact hge_of s ⟨hs₀_mem.1.trans (mem_Ici.mp hs), hs1⟩
      (hs₀_eq ▸ hanti hs₀_mem.1 (hs₀_mem.1.trans (mem_Ici.mp hs)) hs)
  · rw [epanechnikovKernel_apply, ite_eq_right (not_le.mpr (hs1.trans_le (le_abs_self s)))]
    exact ProbabilityTheory.gaussianPDFReal_nonneg 0 1 s

/-- Half-line CDF dominance of the biweight kernel over the Epanechnikov kernel for $S \ge 0$:
$2\int_{[0, S]} \rho_3(s)\,\mathrm{d}s \le 2\int_{[0, S]} \rho_2(s)\,\mathrm{d}s$. -/
theorem two_mul_setIntegral_Icc_epanechnikovKernel_le_biweightKernel {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, epanechnikovKernel s ≤
      2 * ∫ s in Icc (0 : ℝ) S, biweightKernel s := by
  let s₀ : ℝ := 1 / √5
  have hs₀_nn : 0 ≤ s₀ := by dsimp only [s₀]; positivity
  have hs₀_le : s₀ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.mpr (by norm_num)
    dsimp only [s₀]
    exact div_le_one_of_le₀ h1 (by positivity)
  have hs₀_sq : s₀ ^ 2 = 1 / 5 := by
    dsimp only [s₀]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine two_mul_setIntegral_Icc_le_of_singleCrossing
    isSymmetricSmoothingDensity_biweightKernel isSymmetricSmoothingDensity_epanechnikovKernel
    (s₀ := s₀) (fun s hs ↦ ?_) (fun s hs ↦ ?_) hS
  · have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.trans hs₀_le⟩
    have hsq : s ^ 2 ≤ 1 / 5 := (sq_le_sq' (by linarith [hs.1]) hs.2).trans_eq hs₀_sq
    rw [epanechnikovKernel_apply, biweightKernel_apply, ite_eq_left hs1, ite_eq_left hs1]
    have hmul : 0 ≤ (3 / 16 : ℝ) * (1 - s ^ 2) * (1 - 5 * s ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith [show (15 / 16 : ℝ) * (1 - s ^ 2) ^ 2 - (3 / 4 : ℝ) * (1 - s ^ 2) =
      (3 / 16 : ℝ) * (1 - s ^ 2) * (1 - 5 * s ^ 2) by ring]
  · rcases le_or_gt s 1 with hs1 | hs1
    · have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs₀_nn.trans (mem_Ici.mp hs)], hs1⟩
      have hsq : 1 / 5 ≤ s ^ 2 :=
        hs₀_sq.symm.trans_le (sq_le_sq' (by linarith [hs₀_nn, mem_Ici.mp hs]) hs)
      have hs_sq1 : s ^ 2 ≤ 1 := by nlinarith [hs₀_nn.trans (mem_Ici.mp hs)]
      rw [biweightKernel_apply, epanechnikovKernel_apply, ite_eq_left hs_abs, ite_eq_left hs_abs]
      have hmul : (3 / 16 : ℝ) * (1 - s ^ 2) * (1 - 5 * s ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith [show (15 / 16 : ℝ) * (1 - s ^ 2) ^ 2 - (3 / 4 : ℝ) * (1 - s ^ 2) =
        (3 / 16 : ℝ) * (1 - s ^ 2) * (1 - 5 * s ^ 2) by ring]
    · have hs_abs : ¬ |s| ≤ 1 := not_le.mpr (hs1.trans_le (le_abs_self s))
      rw [biweightKernel_apply, epanechnikovKernel_apply, ite_eq_right hs_abs, ite_eq_right hs_abs]

/-- Half-line CDF dominance of the triweight kernel over the biweight kernel for $S \ge 0$:
$2\int_{[0, S]} \rho_2(s)\,\mathrm{d}s \le 2\int_{[0, S]} \rho_1(s)\,\mathrm{d}s$. -/
theorem two_mul_setIntegral_Icc_biweightKernel_le_triweightKernel {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, biweightKernel s ≤
      2 * ∫ s in Icc (0 : ℝ) S, triweightKernel s := by
  let s₀ : ℝ := 1 / √7
  have hs₀_nn : 0 ≤ s₀ := by dsimp only [s₀]; positivity
  have hs₀_le : s₀ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ √7 := Real.one_le_sqrt.mpr (by norm_num)
    dsimp only [s₀]
    exact div_le_one_of_le₀ h1 (by positivity)
  have hs₀_sq : s₀ ^ 2 = 1 / 7 := by
    dsimp only [s₀]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine two_mul_setIntegral_Icc_le_of_singleCrossing
    isSymmetricSmoothingDensity_triweightKernel isSymmetricSmoothingDensity_biweightKernel
    (s₀ := s₀) (fun s hs ↦ ?_) (fun s hs ↦ ?_) hS
  · have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.trans hs₀_le⟩
    have hsq : s ^ 2 ≤ 1 / 7 := (sq_le_sq' (by linarith [hs.1]) hs.2).trans_eq hs₀_sq
    rw [biweightKernel_apply, triweightKernel_apply, ite_eq_left hs1, ite_eq_left hs1]
    have hmul : 0 ≤ (5 / 32 : ℝ) * (1 - s ^ 2) ^ 2 * (1 - 7 * s ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    linarith [show (35 / 32 : ℝ) * (1 - s ^ 2) ^ 3 - (15 / 16 : ℝ) * (1 - s ^ 2) ^ 2 =
      (5 / 32 : ℝ) * (1 - s ^ 2) ^ 2 * (1 - 7 * s ^ 2) by ring]
  · rcases le_or_gt s 1 with hs1 | hs1
    · have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs₀_nn.trans (mem_Ici.mp hs)], hs1⟩
      have hsq : 1 / 7 ≤ s ^ 2 :=
        hs₀_sq.symm.trans_le (sq_le_sq' (by linarith [hs₀_nn, mem_Ici.mp hs]) hs)
      rw [triweightKernel_apply, biweightKernel_apply, ite_eq_left hs_abs, ite_eq_left hs_abs]
      have hmul : (5 / 32 : ℝ) * (1 - s ^ 2) ^ 2 * (1 - 7 * s ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
      linarith [show (35 / 32 : ℝ) * (1 - s ^ 2) ^ 3 - (15 / 16 : ℝ) * (1 - s ^ 2) ^ 2 =
        (5 / 32 : ℝ) * (1 - s ^ 2) ^ 2 * (1 - 7 * s ^ 2) by ring]
    · have hs_abs : ¬ |s| ≤ 1 := not_le.mpr (hs1.trans_le (le_abs_self s))
      rw [triweightKernel_apply, biweightKernel_apply, ite_eq_right hs_abs, ite_eq_right hs_abs]

/-- Full half-line cumulative dominance chain across the six canonical smoothing kernels for
$S \ge 0$. -/
theorem two_mul_setIntegral_Icc_canonical_chain {S : ℝ} (hS : 0 ≤ S) :
    1 - 4 / (4 + S ^ 2) ≤ √(1 - 4 / (4 + S ^ 2)) ∧
      √(1 - 4 / (4 + S ^ 2)) = 2 * ∫ s in Icc (0 : ℝ) S, algebraicKernel s ∧
      2 * ∫ s in Icc (0 : ℝ) S, algebraicKernel s ≤
        2 * ∫ s in Icc (0 : ℝ) S, TauCeti.Probability.logisticPDFReal 0 1 s ∧
      2 * ∫ s in Icc (0 : ℝ) S, TauCeti.Probability.logisticPDFReal 0 1 s ≤
        2 * ∫ s in Icc (0 : ℝ) S, ProbabilityTheory.gaussianPDFReal 0 1 s ∧
      2 * ∫ s in Icc (0 : ℝ) S, ProbabilityTheory.gaussianPDFReal 0 1 s ≤
        2 * ∫ s in Icc (0 : ℝ) S, epanechnikovKernel s ∧
      2 * ∫ s in Icc (0 : ℝ) S, epanechnikovKernel s ≤
        2 * ∫ s in Icc (0 : ℝ) S, biweightKernel s ∧
      2 * ∫ s in Icc (0 : ℝ) S, biweightKernel s ≤
        2 * ∫ s in Icc (0 : ℝ) S, triweightKernel s :=
  ⟨one_sub_four_div_le_sqrt S,
    (two_mul_setIntegral_Icc_algebraicKernel_eq_sqrt hS).symm,
    two_mul_setIntegral_Icc_algebraicKernel_le_logisticPDFReal hS,
    two_mul_setIntegral_Icc_logisticPDFReal_le_gaussianPDFReal hS,
    two_mul_setIntegral_Icc_gaussianPDFReal_le_epanechnikovKernel hS,
    two_mul_setIntegral_Icc_epanechnikovKernel_le_biweightKernel hS,
    two_mul_setIntegral_Icc_biweightKernel_le_triweightKernel hS⟩

end CumulativeDominance

/-! ### Section 2: Induced Smoothing and First-Moment Dominance -/

section SmoothingDominance

private lemma cmAbsSmooth_le_of_two_mul_setIntegral {ρA ρB : ℝ → ℝ}
    (hA : IsSymmetricSmoothingDensity ρA) (hB : IsSymmetricSmoothingDensity ρB)
    (hdom : ∀ ⦃S : ℝ⦄, 0 ≤ S →
      2 * ∫ s in Icc (0 : ℝ) S, ρB s ≤ 2 * ∫ s in Icc (0 : ℝ) S, ρA s)
    {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth ρA μ x ≤ cmAbsSmooth ρB μ x :=
  (hA.cmAbsSmooth_le_of_setIntegral_Icc_le hB (fun _ hS ↦ by linarith [hdom hS]) hμ x).2

private lemma cmFirstMoment_le_of_two_mul_setIntegral {ρA ρB : ℝ → ℝ}
    (hA : IsSymmetricSmoothingDensity ρA) (hB : IsSymmetricSmoothingDensity ρB)
    (hdom : ∀ ⦃S : ℝ⦄, 0 ≤ S →
      2 * ∫ s in Icc (0 : ℝ) S, ρB s ≤ 2 * ∫ s in Icc (0 : ℝ) S, ρA s) :
    cmFirstMoment ρA ≤ cmFirstMoment ρB :=
  hA.cmFirstMoment_le_of_setIntegral_Icc_le hB fun _ hS ↦ by linarith [hdom hS]

/-- Pointwise dominance $\phi_{\rho_1}(\mu, x) \le \phi_{\rho_2}(\mu, x)$ for $\mu > 0$ and
$x \in \mathbb{R}$. -/
theorem cmAbsSmooth_triweightKernel_le_biweightKernel {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth triweightKernel μ x ≤ cmAbsSmooth biweightKernel μ x :=
  cmAbsSmooth_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_triweightKernel
    isSymmetricSmoothingDensity_biweightKernel
    (fun _ hS ↦ two_mul_setIntegral_Icc_biweightKernel_le_triweightKernel hS) hμ x

/-- Pointwise dominance $\phi_{\rho_2}(\mu, x) \le \phi_{\rho_3}(\mu, x)$ for $\mu > 0$ and
$x \in \mathbb{R}$. -/
theorem cmAbsSmooth_biweightKernel_le_epanechnikovKernel {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth biweightKernel μ x ≤ cmAbsSmooth epanechnikovKernel μ x :=
  cmAbsSmooth_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_biweightKernel
    isSymmetricSmoothingDensity_epanechnikovKernel
    (fun _ hS ↦ two_mul_setIntegral_Icc_epanechnikovKernel_le_biweightKernel hS) hμ x

/-- Pointwise dominance $\phi_{\rho_3}(\mu, x) \le \phi_{\rho_4}(\mu, x)$ for $\mu > 0$ and
$x \in \mathbb{R}$. -/
theorem cmAbsSmooth_epanechnikovKernel_le_gaussianPDFReal {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth epanechnikovKernel μ x ≤
      cmAbsSmooth (ProbabilityTheory.gaussianPDFReal 0 1) μ x :=
  cmAbsSmooth_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_epanechnikovKernel
    isSymmetricSmoothingDensity_gaussianPDFReal_zero_one
    (fun _ hS ↦ two_mul_setIntegral_Icc_gaussianPDFReal_le_epanechnikovKernel hS) hμ x

/-- Pointwise dominance $\phi_{\rho_4}(\mu, x) \le \phi_{\rho_5}(\mu, x)$ for $\mu > 0$ and
$x \in \mathbb{R}$. -/
theorem cmAbsSmooth_gaussianPDFReal_le_logisticPDFReal {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth (ProbabilityTheory.gaussianPDFReal 0 1) μ x ≤
      cmAbsSmooth (TauCeti.Probability.logisticPDFReal 0 1) μ x :=
  cmAbsSmooth_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_gaussianPDFReal_zero_one
    isSymmetricSmoothingDensity_logisticPDFReal_zero_one
    (fun _ hS ↦ two_mul_setIntegral_Icc_logisticPDFReal_le_gaussianPDFReal hS) hμ x

/-- Pointwise dominance $\phi_{\rho_5}(\mu, x) \le \phi_{\rho_6}(\mu, x)$ for $\mu > 0$ and
$x \in \mathbb{R}$. -/
theorem cmAbsSmooth_logisticPDFReal_le_algebraicKernel {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth (TauCeti.Probability.logisticPDFReal 0 1) μ x ≤
      cmAbsSmooth algebraicKernel μ x :=
  cmAbsSmooth_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_logisticPDFReal_zero_one
    isSymmetricSmoothingDensity_algebraicKernel
    (fun _ hS ↦ two_mul_setIntegral_Icc_algebraicKernel_le_logisticPDFReal hS) hμ x

/-- Full pointwise absolute-value smoothing dominance chain across the six canonical kernels for
$\mu > 0$ and $x \in \mathbb{R}$. -/
theorem cmAbsSmooth_canonical_chain {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    |x| ≤ cmAbsSmooth triweightKernel μ x ∧
      cmAbsSmooth triweightKernel μ x ≤ cmAbsSmooth biweightKernel μ x ∧
      cmAbsSmooth biweightKernel μ x ≤ cmAbsSmooth epanechnikovKernel μ x ∧
      cmAbsSmooth epanechnikovKernel μ x ≤
        cmAbsSmooth (ProbabilityTheory.gaussianPDFReal 0 1) μ x ∧
      cmAbsSmooth (ProbabilityTheory.gaussianPDFReal 0 1) μ x ≤
        cmAbsSmooth (TauCeti.Probability.logisticPDFReal 0 1) μ x ∧
      cmAbsSmooth (TauCeti.Probability.logisticPDFReal 0 1) μ x ≤
        cmAbsSmooth algebraicKernel μ x :=
  ⟨sub_nonneg.mp (isSymmetricSmoothingDensity_triweightKernel.cmAbsSmooth_sub_abs_mem_Icc hμ x).1,
    cmAbsSmooth_triweightKernel_le_biweightKernel hμ x,
    cmAbsSmooth_biweightKernel_le_epanechnikovKernel hμ x,
    cmAbsSmooth_epanechnikovKernel_le_gaussianPDFReal hμ x,
    cmAbsSmooth_gaussianPDFReal_le_logisticPDFReal hμ x,
    cmAbsSmooth_logisticPDFReal_le_algebraicKernel hμ x⟩

/-- First-moment dominance chain across the six canonical Chen–Mangasarian smoothing kernels. -/
theorem cmFirstMoment_canonical_chain :
    cmFirstMoment triweightKernel ≤ cmFirstMoment biweightKernel ∧
      cmFirstMoment biweightKernel ≤ cmFirstMoment epanechnikovKernel ∧
      cmFirstMoment epanechnikovKernel ≤ cmFirstMoment (ProbabilityTheory.gaussianPDFReal 0 1) ∧
      cmFirstMoment (ProbabilityTheory.gaussianPDFReal 0 1) ≤
        cmFirstMoment (TauCeti.Probability.logisticPDFReal 0 1) ∧
      cmFirstMoment (TauCeti.Probability.logisticPDFReal 0 1) ≤
        cmFirstMoment algebraicKernel :=
  ⟨cmFirstMoment_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_triweightKernel
      isSymmetricSmoothingDensity_biweightKernel
      (fun _ hS ↦ two_mul_setIntegral_Icc_biweightKernel_le_triweightKernel hS),
    cmFirstMoment_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_biweightKernel
      isSymmetricSmoothingDensity_epanechnikovKernel
      (fun _ hS ↦ two_mul_setIntegral_Icc_epanechnikovKernel_le_biweightKernel hS),
    cmFirstMoment_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_epanechnikovKernel
      isSymmetricSmoothingDensity_gaussianPDFReal_zero_one
      (fun _ hS ↦ two_mul_setIntegral_Icc_gaussianPDFReal_le_epanechnikovKernel hS),
    cmFirstMoment_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_gaussianPDFReal_zero_one
      isSymmetricSmoothingDensity_logisticPDFReal_zero_one
      (fun _ hS ↦ two_mul_setIntegral_Icc_logisticPDFReal_le_gaussianPDFReal hS),
    cmFirstMoment_le_of_two_mul_setIntegral isSymmetricSmoothingDensity_logisticPDFReal_zero_one
      isSymmetricSmoothingDensity_algebraicKernel
      (fun _ hS ↦ two_mul_setIntegral_Icc_algebraicKernel_le_logisticPDFReal hS)⟩

end SmoothingDominance

end MeasureTheory
