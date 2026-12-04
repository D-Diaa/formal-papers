module

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Universal Sinc Growth Estimate and $L^p([a, b])$ Exponential/Gaussian Modes

This module provides the universal complex sinc growth inequality, the $L^p([a, b], \mathbb{C})$
carriers for complex exponential modes `MeasureTheory.expModeLp` and shifted Gaussians
`MeasureTheory.gaussianShiftLp`, and the weighted $L^p$ equivalence reducing shifted-Gaussian
completeness to complex exponential completeness.

## Main declarations

* `Complex.one_add_norm_sq_div_nine_mul_norm_sinc_sq_le_exp`: universal entire growth inequality
  $(1 + \lVert z \rVert^2 / 9) \lVert \mathrm{sinc}(z) \rVert^2 \le
  \mathrm{e}^{3 |\mathrm{Im}\, z|}$ for all $z \in \mathbb{C}$.
* `MeasureTheory.memLp_cexp_const_mul_restrict_Icc`, `MeasureTheory.expModeLp`,
  `MeasureTheory.expModeLp_def`, `MeasureTheory.coeFn_expModeLp`,
  `MeasureTheory.expModeLp_zero_exp`: complex exponential modes in $L^p([a, b], \mathbb{C})$.
* `MeasureTheory.memLp_gaussianShift_restrict_Icc`, `MeasureTheory.gaussianShiftLp`,
  `MeasureTheory.gaussianShiftLp_def`, `MeasureTheory.coeFn_gaussianShiftLp`,
  `MeasureTheory.gaussianShiftLp_zero_radius`, `MeasureTheory.gaussianShiftLp_neg_radius`:
  complex-shifted Gaussian functions in $L^p([a, b], \mathbb{C})$.
* `MeasureTheory.topologicalClosure_span_gaussianShiftLp_eq_top_iff_expModeLp`: reduction of
  shifted-Gaussian completeness to complex-exponential completeness in $L^p([a, b], \mathbb{C})$.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal

/-! ### Section 1: Universal Quadratic-Exponential Bound for `PaperLib.Complex.sinc` -/

namespace Complex

private lemma nonneg_on_Icc_of_hasDerivAt {b : ℝ} {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc 0 b, 0 ≤ f' x)
    {x : ℝ} (hx : x ∈ Icc 0 b) : 0 ≤ f x :=
  hf0.trans ((monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy ↦ hf' y (interior_subset hy))) ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1)

private lemma norm_sin_sq_eq_sin_re_sq_add_sinh_im_sq (z : ℂ) :
    ‖sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.sin_eq, Complex.normSq_apply]
  have hre : (sin (z.re : ℂ) * cosh (z.im : ℂ) +
      cos (z.re : ℂ) * sinh (z.im : ℂ) * I).re = Real.sin z.re * Real.cosh z.im := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  have him : (sin (z.re : ℂ) * cosh (z.im : ℂ) +
      cos (z.re : ℂ) * sinh (z.im : ℂ) * I).im = Real.cos z.re * Real.sinh z.im := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  rw [hre, him]; nlinarith [Real.sin_sq_add_cos_sq z.re, Real.cosh_sq_sub_sinh_sq z.im]

private lemma real_sin_sq_le_sub_pow_four_div_five {x : ℝ} (hx : |x| ≤ 3 / 2) :
    Real.sin x ^ 2 ≤ x ^ 2 - x ^ 4 / 5 := by
  let u : ℝ := |x|; have hu0 : 0 ≤ u := abs_nonneg x
  have h1 : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ t - Real.sin t := fun t ht ↦
    nonneg_on_Icc_of_hasDerivAt (by simp)
      (fun s _ ↦ (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
      (fun s _ ↦ sub_nonneg.mpr (Real.cos_le_one s)) ht
  have h2 : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht ↦
    nonneg_on_Icc_of_hasDerivAt (by norm_num) (fun s _ ↦ (Real.hasDerivAt_cos s).sub
      ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)))
      (fun s hs ↦ by have := h1 s hs; norm_num; linarith) ht
  have h3 : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht ↦
    nonneg_on_Icc_of_hasDerivAt (by norm_num) (fun s _ ↦ (Real.hasDerivAt_sin s).sub
      ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)))
      (fun s hs ↦ by have := h2 s hs; norm_num; linarith) ht
  have h4 : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := fun t ht ↦
    nonneg_on_Icc_of_hasDerivAt (by norm_num)
      (fun s _ ↦ (((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s))
      (fun s hs ↦ by have := h3 s hs; norm_num; linarith) ht
  have h5 : 0 ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u :=
    nonneg_on_Icc_of_hasDerivAt (by norm_num)
      (fun s _ ↦ (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s))
      (fun s hs ↦ by have := h4 s hs; norm_num; linarith) ⟨hu0, hx⟩
  have hsin_nonneg : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.two_le_pi])
  have hsin_ub : Real.sin u ≤ u * (1 - u ^ 2 / 8) := by
    have : u ^ 5 / 120 - u ^ 3 / 6 ≤ -(u ^ 3 / 8) := by
      nlinarith [pow_nonneg hu0 3, show u ^ 2 ≤ 9 / 4 by nlinarith]
    linarith
  have hsin_sq_eq : Real.sin x ^ 2 = Real.sin u ^ 2 := by
    dsimp [u]; rcases le_total 0 x with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
  have hsq_u : u ^ 2 = x ^ 2 := sq_abs x
  have hpow4 : u ^ 4 = x ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hsq_u]; ring
  calc Real.sin x ^ 2 = Real.sin u ^ 2 := hsin_sq_eq
    _ ≤ (u * (1 - u ^ 2 / 8)) ^ 2 := pow_le_pow_left₀ hsin_nonneg hsin_ub 2
    _ = u ^ 2 - u ^ 4 / 4 + u ^ 6 / 64 := by ring
    _ ≤ u ^ 2 - u ^ 4 / 5 := by nlinarith [pow_nonneg hu0 4, show u ^ 2 ≤ 9 / 4 by nlinarith]
    _ = x ^ 2 - x ^ 4 / 5 := by rw [hsq_u, hpow4]

private lemma real_sinh_sq_le_sq_add_two_abs_pow_three {y : ℝ} (hy : |y| ≤ 3 / 2) :
    Real.sinh y ^ 2 ≤ y ^ 2 + 2 * |y| ^ 3 := by
  let v : ℝ := |y|; have hv0 : 0 ≤ v := abs_nonneg y
  have hcosh6 : ∀ t ∈ Icc (0 : ℝ) (3 / 2), Real.cosh t ≤ 6 := fun t ht ↦ by
    rw [Real.cosh_eq]
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp t ≤ 9 := by
      calc Real.exp t ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [ht.2])
        _ = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul he1.le he1.le (Real.exp_nonneg _) (by norm_num)
        _ = 9 := by norm_num
    linarith [Real.exp_le_one_iff.mpr (by linarith [ht.1] : -t ≤ 0)]
  have h1 : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ 6 * t - Real.sinh t := fun t ht ↦
    nonneg_on_Icc_of_hasDerivAt (by simp)
      (fun s _ ↦ ((hasDerivAt_id s).const_mul 6).sub (Real.hasDerivAt_sinh s))
      (fun s hs ↦ by have := hcosh6 s hs; norm_num; linarith) ht
  have h2 : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ 1 + 3 * t ^ 2 - Real.cosh t := fun t ht ↦
    nonneg_on_Icc_of_hasDerivAt (by simp) (fun s _ ↦ ((hasDerivAt_const s 1).add
      ((hasDerivAt_pow 2 s).const_mul 3)).sub (Real.hasDerivAt_cosh s))
      (fun s hs ↦ by have := h1 s hs; norm_num; linarith) ht
  have h3 : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ t + t ^ 3 - Real.sinh t := fun t ht ↦
    nonneg_on_Icc_of_hasDerivAt (by simp)
      (fun s _ ↦ ((hasDerivAt_id s).add (hasDerivAt_pow 3 s)).sub (Real.hasDerivAt_sinh s))
      (fun s hs ↦ by have := h2 s hs; norm_num; linarith) ht
  have h4 : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ 1 + t ^ 2 / 2 + t ^ 4 / 4 - Real.cosh t := fun t ht ↦
    nonneg_on_Icc_of_hasDerivAt (by norm_num)
      (fun s _ ↦ (((hasDerivAt_const s 1).add ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 4)).sub (Real.hasDerivAt_cosh s))
      (fun s hs ↦ by have := h3 s hs; norm_num; linarith) ht
  have h5 : 0 ≤ v + v ^ 3 / 6 + v ^ 5 / 20 - Real.sinh v :=
    nonneg_on_Icc_of_hasDerivAt (by norm_num)
      (fun s _ ↦ (((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 20)).sub (Real.hasDerivAt_sinh s))
      (fun s hs ↦ by have := h4 s hs; norm_num; linarith) ⟨hv0, hy⟩
  have hsinh_ub : Real.sinh v ≤ v + v ^ 3 / 3 := by
    have : v ^ 5 / 20 ≤ v ^ 3 / 6 := by
      nlinarith [pow_nonneg hv0 3, show v ^ 2 ≤ 9 / 4 by nlinarith]
    linarith
  have hsinh_sq_eq : Real.sinh y ^ 2 = Real.sinh v ^ 2 := by
    dsimp [v]; rcases le_total 0 y with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
  have hv_sq : v ^ 2 ≤ 9 / 4 := by nlinarith
  calc Real.sinh y ^ 2 = Real.sinh v ^ 2 := hsinh_sq_eq
    _ ≤ (v + v ^ 3 / 3) ^ 2 := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hv0) hsinh_ub 2
    _ = v ^ 2 + v ^ 3 * (2 / 3 * v + v ^ 3 / 9) := by ring
    _ ≤ v ^ 2 + v ^ 3 * 2 := by nlinarith [pow_nonneg hv0 3, show v ^ 3 ≤ 27 / 8 by nlinarith]
    _ = y ^ 2 + 2 * |y| ^ 3 := by rw [sq_abs]; ring

/-- Universal complex sinc growth bound: for every $z \in \mathbb{C}$,
$(1 + \lVert z \rVert^2 / 9) \lVert \mathrm{sinc}(z) \rVert^2 \le
\mathrm{e}^{3 |\mathrm{Im}\, z|}$. -/
theorem one_add_norm_sq_div_nine_mul_norm_sinc_sq_le_exp (z : ℂ) :
    (1 + ‖z‖ ^ 2 / 9) * ‖PaperLib.Complex.sinc z‖ ^ 2 ≤ Real.exp (3 * |z.im|) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    rw [PaperLib.Complex.sinc_of_ne_zero hz, norm_div, div_pow, mul_div_assoc',
      div_le_iff₀ hnorm_pos, mul_comm (Real.exp (3 * |z.im|)),
      norm_sin_sq_eq_sin_re_sq_add_sinh_im_sq]
    have hnorm_eq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rcases le_or_gt (9 / 4 : ℝ) (‖z‖ ^ 2) with hlarge | hsmall
    · have hcosh_le : Real.cosh z.im ≤ Real.exp |z.im| := by
        rw [← Real.cosh_abs, Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg z.im] : -|z.im| ≤ |z.im|)]
      have hfac2 : Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 ≤ Real.exp (3 * |z.im|) := by
        calc Real.sin z.re ^ 2 + Real.sinh z.im ^ 2
            ≤ 1 + Real.sinh z.im ^ 2 := by linarith [Real.sin_sq_le_one z.re]
          _ = Real.cosh z.im ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq z.im]
          _ ≤ Real.exp |z.im| ^ 2 := pow_le_pow_left₀ (Real.cosh_pos z.im).le hcosh_le 2
          _ = Real.exp (2 * |z.im|) := by rw [← Real.exp_nat_mul]; push_cast; ring
          _ ≤ Real.exp (3 * |z.im|) := Real.exp_le_exp.mpr (by linarith [abs_nonneg z.im])
      exact mul_le_mul (by linarith) hfac2 (by positivity) hnorm_pos.le
    · have hx_abs : |z.re| ≤ 3 / 2 := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; linarith [sq_nonneg z.im]
      have hy_abs : |z.im| ≤ 3 / 2 := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; linarith [sq_nonneg z.re]
      have hsum_trig : Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 ≤
          z.re ^ 2 - z.re ^ 4 / 5 + z.im ^ 2 + 2 * |z.im| ^ 3 := by
        linarith [real_sin_sq_le_sub_pow_four_div_five hx_abs,
          real_sinh_sq_le_sq_add_two_abs_pow_three hy_abs]
      let s : ℝ := z.re ^ 2; let v : ℝ := |z.im|
      have hs0 : 0 ≤ s := sq_nonneg z.re; have hv0 : 0 ≤ v := abs_nonneg z.im
      have hv_sq : v ^ 2 = z.im ^ 2 := sq_abs z.im
      have hpoly : (1 + (s + v ^ 2) / 9) * (s - s ^ 2 / 5 + v ^ 2 + 2 * v ^ 3) ≤
          (s + v ^ 2) * (1 + 3 * v) := by
        have hdiff : (s + v ^ 2) * (1 + 3 * v) -
            (1 + (s + v ^ 2) / 9) * (s - s ^ 2 / 5 + v ^ 2 + 2 * v ^ 3) =
            4 / 45 * s ^ 2 + (s + v ^ 2) * s ^ 2 / 45 +
              s * v * (3 - 2 / 9 * v - 2 / 9 * v ^ 2) +
              v ^ 3 * (1 - v / 9 - 2 / 9 * v ^ 2) := by ring
        have hv2_le : v ^ 2 ≤ 9 / 4 := by nlinarith
        have h3 : 0 ≤ s * v * (3 - 2 / 9 * v - 2 / 9 * v ^ 2) :=
          mul_nonneg (mul_nonneg hs0 hv0) (by linarith)
        have h4 : 0 ≤ v ^ 3 * (1 - v / 9 - 2 / 9 * v ^ 2) :=
          mul_nonneg (pow_nonneg hv0 3) (by linarith)
        linarith [sq_nonneg s, show 0 ≤ (s + v ^ 2) * s ^ 2 / 45 by positivity]
      calc (1 + ‖z‖ ^ 2 / 9) * (Real.sin z.re ^ 2 + Real.sinh z.im ^ 2)
          ≤ (1 + ‖z‖ ^ 2 / 9) * (z.re ^ 2 - z.re ^ 4 / 5 + z.im ^ 2 + 2 * |z.im| ^ 3) :=
            mul_le_mul_of_nonneg_left hsum_trig (by positivity)
        _ = (1 + (s + v ^ 2) / 9) * (s - s ^ 2 / 5 + v ^ 2 + 2 * v ^ 3) := by
            rw [hnorm_eq, ← hv_sq]; dsimp [s, v]; ring
        _ ≤ (s + v ^ 2) * (1 + 3 * v) := hpoly
        _ = ‖z‖ ^ 2 * (1 + 3 * |z.im|) := by rw [hnorm_eq, ← hv_sq]
        _ ≤ ‖z‖ ^ 2 * Real.exp (3 * |z.im|) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (3 * |z.im|)])
              hnorm_pos.le

end Complex

namespace MeasureTheory

/-! ### Section 2: Complex Exponentials and Shifted Gaussians in $L^p([a, b])$ -/

/-- Any continuous function $f : \mathbb{R} \to \mathbb{C}$ belongs to $L^p([a, b], \mathbb{C})$. -/
lemma memLp_of_continuous_restrict_Icc {f : ℝ → ℂ} (hf : Continuous f)
    (p : ℝ≥0∞) (a b : ℝ) : MemLp f p (volume.restrict (Icc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hC t ht

/-- Every complex exponential mode $t \mapsto \mathrm{e}^{c t}$ belongs to $L^p([a, b], \mathbb{C})$
for all $p \in [0, \infty]$, $a, b \in \mathbb{R}$, and $c \in \mathbb{C}$. -/
theorem memLp_cexp_const_mul_restrict_Icc (p : ℝ≥0∞) (a b : ℝ) (c : ℂ) :
    MemLp (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) p (volume.restrict (Icc a b)) :=
  memLp_of_continuous_restrict_Icc (by fun_prop) p a b

/-- The complex exponential mode $t \mapsto \mathrm{e}^{c t}$ as an element of
$L^p([a, b], \mathbb{C})$. -/
noncomputable def expModeLp (p : ℝ≥0∞) (a b : ℝ) (c : ℂ) :
    Lp ℂ p (volume.restrict (Icc a b)) :=
  (memLp_cexp_const_mul_restrict_Icc p a b c).toLp (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))

/-- Definitional unfolding of `MeasureTheory.expModeLp`. -/
theorem expModeLp_def (p : ℝ≥0∞) (a b : ℝ) (c : ℂ) :
    expModeLp p a b c =
      (memLp_cexp_const_mul_restrict_Icc p a b c).toLp
        (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) := rfl

/-- Almost-everywhere representative formula for `MeasureTheory.expModeLp` on $[a, b]$. -/
theorem coeFn_expModeLp (p : ℝ≥0∞) (a b : ℝ) (c : ℂ) :
    (expModeLp p a b c : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)]
      fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) :=
  MemLp.coeFn_toLp (memLp_cexp_const_mul_restrict_Icc p a b c)

/-- At exponent $c = 0$, `expModeLp p a b 0` equals the constant function $1$ in
$L^p([a, b], \mathbb{C})$. -/
@[simp, grind =]
theorem expModeLp_zero_exp (p : ℝ≥0∞) (a b : ℝ) :
    expModeLp p a b 0 = Lp.const p (volume.restrict (Icc a b)) 1 := by
  ext1
  filter_upwards [coeFn_expModeLp p a b 0, Lp.coeFn_const p (volume.restrict (Icc a b)) (1 : ℂ)]
    with t h1 h2
  rw [h1, h2]; simp

/-- Every complex-shifted Gaussian $t \mapsto \mathrm{e}^{-r^2 (t - c)^2}$ belongs to
$L^p([a, b], \mathbb{C})$ for all $p \in [0, \infty]$, $a, b, r \in \mathbb{R}$, and
$c \in \mathbb{C}$. -/
theorem memLp_gaussianShift_restrict_Icc (p : ℝ≥0∞) (a b r : ℝ) (c : ℂ) :
    MemLp (fun t : ℝ ↦ Complex.exp (-((r : ℂ) ^ 2 * ((t : ℂ) - c) ^ 2)))
      p (volume.restrict (Icc a b)) :=
  memLp_of_continuous_restrict_Icc (by fun_prop) p a b

/-- The complex-shifted Gaussian $t \mapsto \mathrm{e}^{-r^2 (t - c)^2}$ as an element of
$L^p([a, b], \mathbb{C})$. -/
noncomputable def gaussianShiftLp (p : ℝ≥0∞) (a b : ℝ) (r : ℝ) (c : ℂ) :
    Lp ℂ p (volume.restrict (Icc a b)) :=
  (memLp_gaussianShift_restrict_Icc p a b r c).toLp
    (fun t : ℝ ↦ Complex.exp (-((r : ℂ) ^ 2 * ((t : ℂ) - c) ^ 2)))

/-- Definitional unfolding of `MeasureTheory.gaussianShiftLp`. -/
theorem gaussianShiftLp_def (p : ℝ≥0∞) (a b : ℝ) (r : ℝ) (c : ℂ) :
    gaussianShiftLp p a b r c =
      (memLp_gaussianShift_restrict_Icc p a b r c).toLp
        (fun t : ℝ ↦ Complex.exp (-((r : ℂ) ^ 2 * ((t : ℂ) - c) ^ 2))) := rfl

/-- Almost-everywhere representative formula for `MeasureTheory.gaussianShiftLp` on $[a, b]$. -/
theorem coeFn_gaussianShiftLp (p : ℝ≥0∞) (a b : ℝ) (r : ℝ) (c : ℂ) :
    (gaussianShiftLp p a b r c : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)]
      fun t : ℝ ↦ Complex.exp (-((r : ℂ) ^ 2 * ((t : ℂ) - c) ^ 2)) :=
  MemLp.coeFn_toLp (memLp_gaussianShift_restrict_Icc p a b r c)

/-- At radius $r = 0$, `gaussianShiftLp p a b 0 c` equals the constant function $1$ in
$L^p([a, b], \mathbb{C})$. -/
@[simp, grind =]
theorem gaussianShiftLp_zero_radius (p : ℝ≥0∞) (a b : ℝ) (c : ℂ) :
    gaussianShiftLp p a b 0 c = Lp.const p (volume.restrict (Icc a b)) 1 := by
  ext1
  filter_upwards [coeFn_gaussianShiftLp p a b 0 c,
    Lp.coeFn_const p (volume.restrict (Icc a b)) (1 : ℂ)] with t h1 h2
  rw [h1, h2]; simp

/-- Symmetry of `gaussianShiftLp` under negating the Gaussian scale parameter $r \mapsto -r$. -/
@[simp, grind =]
theorem gaussianShiftLp_neg_radius (p : ℝ≥0∞) (a b r : ℝ) (c : ℂ) :
    gaussianShiftLp p a b (-r) c = gaussianShiftLp p a b r c := by
  ext1
  filter_upwards [coeFn_gaussianShiftLp p a b (-r) c, coeFn_gaussianShiftLp p a b r c]
    with t h1 h2
  rw [h1, h2]; push_cast; ring_nf

/-! ### Section 3: Gaussian-to-Exponential Completeness Reduction -/

private lemma memLp_continuous_mul_lp {p : ℝ≥0∞} {ψ : ℝ → ℂ} (hψ : Continuous ψ) (a b : ℝ)
    (f : Lp ℂ p (volume.restrict (Icc a b))) :
    MemLp (fun t : ℝ ↦ ψ t * f t) p (volume.restrict (Icc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hψ.continuousOn
  refine MemLp.of_le_mul (Lp.memLp f)
    (hψ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (c := max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC t ht).trans (le_max_left C 0)) (norm_nonneg _)

section GaussianReduction

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private noncomputable def mulContinuousCLM (a b : ℝ) (ψ : ℝ → ℂ) (hψ : Continuous ψ) :
    Lp ℂ p (volume.restrict (Icc a b)) →L[ℂ] Lp ℂ p (volume.restrict (Icc a b)) := by
  classical
  let C₀ : ℝ := max (Classical.choose
    (isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hψ.continuousOn)) 0
  have hC₀ : ∀ t ∈ Icc a b, ‖ψ t‖ ≤ C₀ := fun t ht ↦
    (Classical.choose_spec
      (isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hψ.continuousOn) t ht).trans
      (le_max_left _ _)
  let L : Lp ℂ p (volume.restrict (Icc a b)) →ₗ[ℂ] Lp ℂ p (volume.restrict (Icc a b)) :=
    { toFun := fun f ↦ (memLp_continuous_mul_lp hψ a b f).toLp (fun t ↦ ψ t * f t)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with t ht
        change ψ t * (f + g) t = ψ t * f t + ψ t * g t; rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun α f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul α f] with t ht
        change ψ t * (α • f) t = α • (ψ t * f t)
        rw [ht, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  exact LinearMap.mkContinuous L C₀ fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_continuous_mul_lp hψ a b f),
      ae_restrict_mem measurableSet_Icc] with t hcoe ht
    change ‖((memLp_continuous_mul_lp hψ a b f).toLp (fun t ↦ ψ t * f t)) t‖ ≤ C₀ * ‖f t‖
    rw [hcoe, norm_mul]; exact mul_le_mul_of_nonneg_right (hC₀ t ht) (norm_nonneg _)

private lemma coeFn_mulContinuousCLM (a b : ℝ) (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    (f : Lp ℂ p (volume.restrict (Icc a b))) :
    (mulContinuousCLM (p := p) a b ψ hψ f : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)]
      fun t : ℝ ↦ ψ t * f t :=
  MemLp.coeFn_toLp (memLp_continuous_mul_lp hψ a b f)

private noncomputable def gaussianWeightCLE (a b r : ℝ) :
    Lp ℂ p (volume.restrict (Icc a b)) ≃L[ℂ] Lp ℂ p (volume.restrict (Icc a b)) := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (-((r : ℂ) ^ 2 * (t : ℂ) ^ 2))
  let winv : ℝ → ℂ := fun t ↦ Complex.exp ((r : ℂ) ^ 2 * (t : ℂ) ^ 2)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hwinv : Continuous winv := by dsimp [winv]; fun_prop
  refine ContinuousLinearEquiv.equivOfInverse
    (mulContinuousCLM (p := p) a b w hw) (mulContinuousCLM (p := p) a b winv hwinv)
    (fun f ↦ ?_) (fun f ↦ ?_)
  · ext1
    filter_upwards [coeFn_mulContinuousCLM (p := p) a b winv hwinv
        (mulContinuousCLM (p := p) a b w hw f),
      coeFn_mulContinuousCLM (p := p) a b w hw f] with t h1 h2
    rw [h1, h2, ← mul_assoc]; dsimp [w, winv]; rw [← Complex.exp_add]; simp
  · ext1
    filter_upwards [coeFn_mulContinuousCLM (p := p) a b w hw
        (mulContinuousCLM (p := p) a b winv hwinv f),
      coeFn_mulContinuousCLM (p := p) a b winv hwinv f] with t h1 h2
    rw [h1, h2, ← mul_assoc]; dsimp [w, winv]; rw [← Complex.exp_add]; simp

private lemma gaussianShiftLp_eq_smul_gaussianWeightCLE (a b r : ℝ) (c : ℂ) :
    gaussianShiftLp p a b r c =
      Complex.exp (-((r : ℂ) ^ 2 * c ^ 2)) •
        gaussianWeightCLE (p := p) a b r (expModeLp p a b (2 * (r : ℂ) ^ 2 * c)) := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (-((r : ℂ) ^ 2 * (t : ℂ) ^ 2))
  have hw : Continuous w := by dsimp [w]; fun_prop
  ext1
  filter_upwards [coeFn_gaussianShiftLp p a b r c,
    Lp.coeFn_smul (Complex.exp (-((r : ℂ) ^ 2 * c ^ 2)))
      (gaussianWeightCLE (p := p) a b r (expModeLp p a b (2 * (r : ℂ) ^ 2 * c))),
    coeFn_mulContinuousCLM (p := p) a b w hw (expModeLp p a b (2 * (r : ℂ) ^ 2 * c)),
    coeFn_expModeLp p a b (2 * (r : ℂ) ^ 2 * c)] with t h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul]
  change _ = Complex.exp (-((r : ℂ) ^ 2 * c ^ 2)) *
    mulContinuousCLM (p := p) a b w hw (expModeLp p a b (2 * (r : ℂ) ^ 2 * c)) t
  rw [h3, h4]; dsimp [w]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

/-- Completeness of shifted Gaussians $t \mapsto \mathrm{e}^{-r^2 (t - c_n)^2}$ in
$L^p([a, b], \mathbb{C})$ is equivalent to completeness of the complex exponential modes
$t \mapsto \mathrm{e}^{2 r^2 c_n t}$. -/
theorem topologicalClosure_span_gaussianShiftLp_eq_top_iff_expModeLp
    {a b r : ℝ} {c : ℕ → ℂ} :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦
      gaussianShiftLp p a b r (c n))).topologicalClosure = ⊤ ↔
    (Submodule.span ℂ (Set.range fun n : ℕ ↦
      expModeLp p a b (2 * (r : ℂ) ^ 2 * c n))).topologicalClosure = ⊤ := by
  let e := gaussianWeightCLE (p := p) a b r
  let W₁ := Submodule.span ℂ (Set.range fun n : ℕ ↦ gaussianShiftLp p a b r (c n))
  let W₂ := Submodule.span ℂ (Set.range fun n : ℕ ↦ expModeLp p a b (2 * (r : ℂ) ^ 2 * c n))
  have hmap : W₁ = W₂.map (e : Lp ℂ p (volume.restrict (Icc a b)) →ₗ[ℂ] _) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; dsimp only
      rw [gaussianShiftLp_eq_smul_gaussianWeightCLE]
      exact Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨n, rfl⟩, rfl⟩
    · rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; dsimp only
      have h := gaussianShiftLp_eq_smul_gaussianWeightCLE (p := p) a b r (c n)
      have he : e (expModeLp p a b (2 * (r : ℂ) ^ 2 * c n)) =
          (Complex.exp (-((r : ℂ) ^ 2 * (c n) ^ 2)))⁻¹ • gaussianShiftLp p a b r (c n) := by
        rw [h, inv_smul_smul₀ (Complex.exp_ne_zero _)]
      change e (expModeLp p a b (2 * (r : ℂ) ^ 2 * c n)) ∈ W₁; rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  constructor <;> intro htop <;> rw [Submodule.eq_top_iff'] at htop ⊢ <;> intro f
  · have hf : e f ∈ W₁.topologicalClosure := htop (e f)
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf ⊢
    have himg : e.symm '' (W₁ : Set _) = (W₂ : Set _) := by ext x; simp [hmap]
    rw [← himg]
    simpa using image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm hf)
  · have hf : e.symm f ∈ W₂.topologicalClosure := htop (e.symm f)
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf ⊢
    have himg : e '' (W₂ : Set _) = (W₁ : Set _) := by ext x; simp [hmap]
    rw [← himg]
    simpa using image_closure_subset_closure_image e.continuous (mem_image_of_mem e hf)

end GaussianReduction

end MeasureTheory
