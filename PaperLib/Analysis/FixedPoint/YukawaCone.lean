module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Positive Yukawa Convolution Cones, Sobolev Bootstrap, and Solitary-Wave Profiles

This module develops scaled one-dimensional Yukawa/Bessel exponential kernels, the even
nonincreasing function cone $K_0$ and product cone $\mathbb{K} = K_0 \times K_0$,
Benjamin–Bona–Bose / Bona–Chen cone invariance and zero-coupling properties for positive quadratic
Yukawa convolution operators, a priori quadratic integral bounds, weighted $L^p$ Bessel–Sobolev
$H^{s, p} \to H^{s + 2, p}$ bootstrap regularity via `MeasureTheory.MemLp`, and hyperbolic secant
solitary-wave differential identities.

## Main declarations

- `scaledYukawaKernel`, `yukawaKernel1D`, `strictConvexOn_Ici_add_scaledYukawaKernel`,
  `integrable_scaledYukawaKernel`, `integral_scaledYukawaKernel`,
  `intervalIntegral_scaledYukawaKernel_zero_two`: Yukawa/Bessel exponential kernels and their
  full-line and interval integrals.
- `IsEvenNonincreasingConeFun`, `evenNonincreasingCone`, `evenNonincreasingProdCone`, `yukawaConv`,
  `quadYukawaConv`, `IsPositiveQuadYukawa`, `coupledYukawaOp`, `s3QuadUpperBound`,
  `le_of_s3_quad_ineq`, `s3_sq_sum_le_of_quad_ineq`: even nonincreasing cone $\mathbb{K}$, Yukawa
  convolution invariance, positive quadratic Yukawa operators, zero-coupling and quadratic integral
  bounds, and constant fixed-point reduction.
- `yukawaFourierSymbol`, `one_add_norm_sq_mul_yukawaFourierSymbol_le`,
  `memLp_one_add_norm_sq_rpow_mono`, `memLp_add_two_yukawaFourierSymbol`,
  `memLp_two_mul_nat_of_coupled_yukawa`, `memLp_fst_of_coupled_yukawa`,
  `memLp_snd_of_coupled_yukawa`: frequency-space Yukawa multipliers and weighted $L^p$
  Bessel–Sobolev $H^{s, p}(\mu; F) \to H^{s + 2, p}(\mu; F)$ regularity bootstrap.
- `sechProfile`, `sechSqProfile`, `deriv_deriv_sechProfile`, `deriv_deriv_sechSqProfile`,
  `sechSq_sech_solitary_wave_ode_fst`, `sechSq_sech_solitary_wave_ode_snd`: hyperbolic secant
  profiles and travelling-wave ordinary differential equation balance identities.
-/

@[expose] public section

section YukawaKernelsAndPropertyS1

open MeasureTheory Set

/-- Scaled one-dimensional Yukawa/Bessel exponential kernel $K_{c, s}(x) = c e^{-s |x|}$. -/
noncomputable def scaledYukawaKernel (c s x : ℝ) : ℝ := c * Real.exp (-s * |x|)

/-- Evaluation formula `scaledYukawaKernel c s x = c * Real.exp (-s * |x|)`. -/
@[simp, grind =] lemma scaledYukawaKernel_apply (c s x : ℝ) :
    scaledYukawaKernel c s x = c * Real.exp (-s * |x|) := rfl

/-- Definitional equality for `scaledYukawaKernel c s` as a function on $\mathbb{R}$. -/
lemma scaledYukawaKernel_def (c s : ℝ) :
    scaledYukawaKernel c s = fun x ↦ c * Real.exp (-s * |x|) := rfl

/-- Normalized one-dimensional Yukawa/Bessel kernel $k_s(x) = (2s)^{-1} e^{-s |x|}$. -/
noncomputable def yukawaKernel1D (s x : ℝ) : ℝ := scaledYukawaKernel (2 * s)⁻¹ s x

/-- Evaluation formula `yukawaKernel1D s x = (2 * s)⁻¹ * Real.exp (-s * |x|)`. -/
@[simp, grind =] lemma yukawaKernel1D_apply (s x : ℝ) :
    yukawaKernel1D s x = (2 * s)⁻¹ * Real.exp (-s * |x|) := rfl

/-- Definitional equality expressing `yukawaKernel1D s` as `scaledYukawaKernel (2 * s)⁻¹ s`. -/
lemma yukawaKernel1D_def (s : ℝ) : yukawaKernel1D s = scaledYukawaKernel (2 * s)⁻¹ s := rfl

/-- Value of `scaledYukawaKernel c s` at the origin: $K_{c, s}(0) = c$. -/
lemma scaledYukawaKernel_zero (c s : ℝ) : scaledYukawaKernel c s 0 = c := by simp

/-- Evenness of `scaledYukawaKernel`: $K_{c, s}(-x) = K_{c, s}(x)$. -/
theorem scaledYukawaKernel_neg (c s x : ℝ) :
    scaledYukawaKernel c s (-x) = scaledYukawaKernel c s x := by simp [abs_neg]

/-- Evenness of `yukawaKernel1D`: $k_s(-x) = k_s(x)$. -/
theorem yukawaKernel1D_neg (s x : ℝ) : yukawaKernel1D s (-x) = yukawaKernel1D s x :=
  scaledYukawaKernel_neg (2 * s)⁻¹ s x

/-- Continuity of `scaledYukawaKernel c s` on $\mathbb{R}$. -/
theorem continuous_scaledYukawaKernel (c s : ℝ) : Continuous (scaledYukawaKernel c s) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))

/-- Nonnegativity of `scaledYukawaKernel c s` when $c \ge 0$. -/
theorem scaledYukawaKernel_nonneg {c : ℝ} (hc : 0 ≤ c) (s x : ℝ) :
    0 ≤ scaledYukawaKernel c s x := mul_nonneg hc (Real.exp_pos _).le

/-- Strict positivity of `scaledYukawaKernel c s` when $c > 0$. -/
theorem scaledYukawaKernel_pos {c : ℝ} (hc : 0 < c) (s x : ℝ) : 0 < scaledYukawaKernel c s x :=
  mul_pos hc (Real.exp_pos _)

/-- Strict positivity of `yukawaKernel1D s` when $s > 0$. -/
theorem yukawaKernel1D_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < yukawaKernel1D s x :=
  scaledYukawaKernel_pos (by positivity) s x

/-- Upper bound `scaledYukawaKernel c s x ≤ c` when $c \ge 0$ and $s \ge 0$. -/
theorem scaledYukawaKernel_le_self {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (x : ℝ) :
    scaledYukawaKernel c s x ≤ c := by
  rw [scaledYukawaKernel_apply]
  have hexp : Real.exp (-s * |x|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (abs_nonneg x))
  nlinarith

/-- Nonincreasing property of `scaledYukawaKernel c s` on $[0, \infty)$ for $c, s \ge 0$. -/
theorem antitoneOn_Ici_scaledYukawaKernel {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    AntitoneOn (scaledYukawaKernel c s) (Set.Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
  rw [scaledYukawaKernel_apply, scaledYukawaKernel_apply, abs_of_nonneg hx, abs_of_nonneg hy]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc

/-- Strict decreasing property of `scaledYukawaKernel c s` on $[0, \infty)$ for $c, s > 0$. -/
theorem strictAntiOn_Ici_scaledYukawaKernel {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    StrictAntiOn (scaledYukawaKernel c s) (Set.Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
  rw [scaledYukawaKernel_apply, scaledYukawaKernel_apply, abs_of_nonneg hx, abs_of_nonneg hy]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hc

/-- Strict convexity of `scaledYukawaKernel c s` on $[0, \infty)$ when $c > 0$ and $s > 0$. -/
theorem strictConvexOn_Ici_scaledYukawaKernel {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (scaledYukawaKernel c s) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hne : -s * x ≠ -s * y := (mul_right_injective₀ (neg_ne_zero.mpr hs.ne')).ne hxy
  have h1 := strictConvexOn_exp.2 (Set.mem_univ (-s * x)) (Set.mem_univ (-s * y)) hne ha hb hab
  have hxy0 : |a * x + b * y| = a * x + b * y :=
    abs_of_nonneg (add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy))
  have h2 : Real.exp (-s * (a * x + b * y)) < a * Real.exp (-s * x) + b * Real.exp (-s * y) := by
    rw [show -s * (a * x + b * y) = a • (-s * x) + b • (-s * y) by simp only [smul_eq_mul]; ring]
    simpa only [smul_eq_mul] using h1
  simp only [scaledYukawaKernel_apply, hxy0, abs_of_nonneg hx, abs_of_nonneg hy, smul_eq_mul]
  nlinarith

/-- Convexity of `scaledYukawaKernel c s` on $[0, \infty)$ when $c \ge 0$ and $s \ge 0$. -/
theorem convexOn_Ici_scaledYukawaKernel {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (scaledYukawaKernel c s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [show scaledYukawaKernel 0 s = fun _ ↦ 0 by ext x; simp [scaledYukawaKernel]]
    exact convexOn_const 0 (convex_Ici 0)
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [show scaledYukawaKernel c 0 = fun _ ↦ c by ext x; simp [scaledYukawaKernel]]
      exact convexOn_const c (convex_Ici 0)
    · exact (strictConvexOn_Ici_scaledYukawaKernel hc_pos hs_pos).convexOn

/-- Sum of two scaled Yukawa kernels on $[0, \infty)$ is strictly convex for $c_1, c_2 \ge 0$,
$s, r > 0$, and $(c_1, c_2) \neq (0, 0)$. -/
theorem strictConvexOn_Ici_add_scaledYukawaKernel {c₁ c₂ s r : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hs : 0 < s) (hr : 0 < r) (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) : StrictConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun x ↦ scaledYukawaKernel c₁ s x + scaledYukawaKernel c₂ r x) := by
  rcases hne with hc₁_ne | hc₂_ne
  · exact (strictConvexOn_Ici_scaledYukawaKernel (lt_of_le_of_ne hc₁ hc₁_ne.symm) hs).add_convexOn
      (convexOn_Ici_scaledYukawaKernel hc₂ hr.le)
  · convert (strictConvexOn_Ici_scaledYukawaKernel (lt_of_le_of_ne hc₂ hc₂_ne.symm) hr).add_convexOn
      (convexOn_Ici_scaledYukawaKernel hc₁ hs.le) using 1
    ext x; exact add_comm _ _

/-- Full-line Lebesgue integrability of `scaledYukawaKernel c s` for $s > 0$. -/
theorem integrable_scaledYukawaKernel (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (scaledYukawaKernel c s) := by
  simpa only [scaledYukawaKernel_def, neg_mul] using
    (TauCeti.integrable_exp_neg_mul_abs hs).const_mul c

/-- Full-line integral of `scaledYukawaKernel c s` for $s > 0$:
$\int_{\mathbb{R}} c e^{-s |x|}\,dx = 2 c / s$. -/
theorem integral_scaledYukawaKernel (c : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x : ℝ, scaledYukawaKernel c s x) = 2 * c / s := by
  simp only [scaledYukawaKernel_apply, neg_mul, integral_const_mul,
    TauCeti.integral_exp_neg_mul_abs hs]; ring

/-- Full-line integral of `yukawaKernel1D s` for $s > 0$:
$\int_{\mathbb{R}} k_s(x)\,dx = 1 / s^2$. -/
theorem integral_yukawaKernel1D {s : ℝ} (hs : 0 < s) :
    (∫ x : ℝ, yukawaKernel1D s x) = 1 / s ^ 2 := by
  rw [yukawaKernel1D_def, integral_scaledYukawaKernel (2 * s)⁻¹ hs]; field_simp [hs.ne']

/-- Closed-form interval integral of `scaledYukawaKernel c s` on $[0, L]$ for $L \ge 0$ and
$s \neq 0$: $\int_0^L c e^{-s |x|}\,dx = c (1 - e^{-s L}) / s$. -/
theorem intervalIntegral_scaledYukawaKernel_zero_right (c : ℝ) {s L : ℝ} (hs : s ≠ 0)
    (hL : 0 ≤ L) :
    (∫ x in (0 : ℝ)..L, scaledYukawaKernel c s x) = c * ((1 - Real.exp (-s * L)) / s) := by
  have hcongr : Set.EqOn (scaledYukawaKernel c s) (fun x ↦ c * Real.exp (-s * x))
      (Set.uIcc 0 L) := fun x hx ↦ by
    rw [Set.uIcc_of_le hL] at hx; simp [scaledYukawaKernel, abs_of_nonneg hx.1]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr hs), integral_exp]
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, inv_neg]; ring

/-- Closed-form interval integral of `scaledYukawaKernel c s` on $[0, 2]$ for $s \neq 0$:
$\int_0^2 c e^{-s |x|}\,dx = c (1 - e^{-2 s}) / s$. -/
theorem intervalIntegral_scaledYukawaKernel_zero_two (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (∫ x in (0 : ℝ)..2, scaledYukawaKernel c s x) = c * ((1 - Real.exp (-2 * s)) / s) := by
  simpa [mul_comm] using
    intervalIntegral_scaledYukawaKernel_zero_right c hs (by norm_num : (0 : ℝ) ≤ 2)

/-- Nonnegativity of $\int_0^2 K_{c, s}(x)\,dx$ when $c \ge 0$ and $s > 0$. -/
theorem intervalIntegral_scaledYukawaKernel_zero_two_nonneg {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    0 ≤ ∫ x in (0 : ℝ)..2, scaledYukawaKernel c s x := by
  rw [intervalIntegral_scaledYukawaKernel_zero_two c hs.ne']
  have hexp : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_nonneg hc (div_nonneg (by linarith) hs.le)

/-- Strict positivity of $\int_0^2 K_{c, s}(x)\,dx$ when $c > 0$ and $s > 0$. -/
theorem intervalIntegral_scaledYukawaKernel_zero_two_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    0 < ∫ x in (0 : ℝ)..2, scaledYukawaKernel c s x := by
  rw [intervalIntegral_scaledYukawaKernel_zero_two c hs.ne']
  have hexp : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos hc (div_pos (by linarith) hs)

end YukawaKernelsAndPropertyS1

section EvenNonincreasingConeAndPropertyS2S3

open Filter MeasureTheory

/-- A function $w : \mathbb{R} \to \mathbb{R}$ belongs to the even nonincreasing function cone
$K_0$ if $w$ is continuous, nonnegative on $\mathbb{R}$, even ($w(-x) = w(x)$), and
nonincreasing (`AntitoneOn`) on $[0, \infty)$. -/
def IsEvenNonincreasingConeFun (w : ℝ → ℝ) : Prop :=
  Continuous w ∧ (∀ x : ℝ, 0 ≤ w x) ∧ (∀ x : ℝ, w (-x) = w x) ∧ AntitoneOn w (Set.Ici (0 : ℝ))

/-- Equivalence characterizing `IsEvenNonincreasingConeFun w` on $\mathbb{R}$. -/
@[simp, grind =] lemma isEvenNonincreasingConeFun_iff {w : ℝ → ℝ} : IsEvenNonincreasingConeFun w ↔
    Continuous w ∧ (∀ x : ℝ, 0 ≤ w x) ∧ (∀ x : ℝ, w (-x) = w x) ∧
      AntitoneOn w (Set.Ici (0 : ℝ)) := Iff.rfl

/-- The even nonincreasing function cone $K_0 \subseteq (\mathbb{R} \to \mathbb{R})$. -/
def evenNonincreasingCone : Set (ℝ → ℝ) := {w : ℝ → ℝ | IsEvenNonincreasingConeFun w}

/-- Definitional equality expanding `evenNonincreasingCone`. -/
lemma evenNonincreasingCone_def :
    evenNonincreasingCone = {w : ℝ → ℝ | IsEvenNonincreasingConeFun w} := rfl

/-- Membership characterization for `evenNonincreasingCone`. -/
@[simp, grind =] lemma mem_evenNonincreasingCone_iff {w : ℝ → ℝ} :
    w ∈ evenNonincreasingCone ↔ IsEvenNonincreasingConeFun w := Iff.rfl

/-- The product cone $\mathbb{K} = K_0 \times K_0$ of pairs of even nonincreasing nonnegative
continuous functions on $\mathbb{R}$. -/
def evenNonincreasingProdCone : Set ((ℝ → ℝ) × (ℝ → ℝ)) :=
  evenNonincreasingCone ×ˢ evenNonincreasingCone

/-- Definitional equality expanding `evenNonincreasingProdCone` as a Cartesian product. -/
lemma evenNonincreasingProdCone_def :
    evenNonincreasingProdCone = evenNonincreasingCone ×ˢ evenNonincreasingCone := rfl

/-- Membership characterization for the product cone `evenNonincreasingProdCone`. -/
@[simp, grind =] lemma mem_evenNonincreasingProdCone_iff {p : (ℝ → ℝ) × (ℝ → ℝ)} :
    p ∈ evenNonincreasingProdCone ↔
      IsEvenNonincreasingConeFun p.1 ∧ IsEvenNonincreasingConeFun p.2 := Iff.rfl

namespace IsEvenNonincreasingConeFun

/-- Every function $w \in K_0$ is continuous on $\mathbb{R}$. -/
lemma continuous {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) : Continuous w := hw.1

/-- Every function $w \in K_0$ is nonnegative pointwise on $\mathbb{R}$. -/
lemma nonneg {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) (x : ℝ) : 0 ≤ w x := hw.2.1 x

/-- Every function $w \in K_0$ is even: $w(-x) = w(x)$ for all $x \in \mathbb{R}$. -/
lemma even {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) (x : ℝ) : w (-x) = w x := hw.2.2.1 x

/-- Every function $w \in K_0$ is nonincreasing (`AntitoneOn`) on $[0, \infty)$. -/
lemma antitoneOn_Ici {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) :
    AntitoneOn w (Set.Ici (0 : ℝ)) := hw.2.2.2

/-- Evenness yields $w(|x|) = w(x)$ for every $w \in K_0$ and $x \in \mathbb{R}$. -/
lemma apply_abs {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) (x : ℝ) : w |x| = w x := by
  rcases le_or_gt 0 x with hx | hx; · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, hw.even]

/-- Every $w \in K_0$ is radially nonincreasing: $|x| \le |y|$ implies $w(y) \le w(x)$. -/
lemma antitone_abs {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) {x y : ℝ} (h : |x| ≤ |y|) :
    w y ≤ w x := by
  rw [← hw.apply_abs x, ← hw.apply_abs y]; exact hw.antitoneOn_Ici (abs_nonneg x) (abs_nonneg y) h

/-- Every $w \in K_0$ attains its global maximum at the origin: $w(x) \le w(0)$. -/
lemma le_apply_zero {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) (x : ℝ) : w x ≤ w 0 :=
  hw.antitone_abs (by simp : |(0 : ℝ)| ≤ |x|)

/-- Every $w \in K_0$ satisfies the pointwise bound $|w(x)| \le w(0)$. -/
lemma abs_le_apply_zero {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) (x : ℝ) :
    |w x| ≤ w 0 := by rw [abs_of_nonneg (hw.nonneg x)]; exact hw.le_apply_zero x

/-- Every function $w \in K_0$ has a bounded range on $\mathbb{R}$. -/
lemma bddAbove_range {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) : BddAbove (Set.range w) :=
  ⟨w 0, by rintro _ ⟨x, rfl⟩; exact hw.le_apply_zero x⟩

/-- A function $w \in K_0$ vanishes identically on $\mathbb{R}$ if and only if $w(0) = 0$. -/
lemma eq_zero_iff_apply_zero_eq_zero {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) :
    (∀ x : ℝ, w x = 0) ↔ w 0 = 0 :=
  ⟨fun h ↦ h 0, fun h0 x ↦ le_antisymm (h0 ▸ hw.le_apply_zero x) (hw.nonneg x)⟩

/-- Pointedness of the cone $K_0$: if $w \in K_0$ and $-w \in K_0$, then $w = 0$. -/
lemma eq_zero_of_neg {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w)
    (hnw : IsEvenNonincreasingConeFun (-w)) : w = 0 := by
  ext x; exact le_antisymm (neg_nonneg.mp (hnw.nonneg x)) (hw.nonneg x)

/-- Every nonnegative constant function $x \mapsto c$ ($c \ge 0$) belongs to $K_0$. -/
lemma const {c : ℝ} (hc : 0 ≤ c) : IsEvenNonincreasingConeFun (fun _ : ℝ ↦ c) :=
  ⟨continuous_const, fun _ ↦ hc, fun _ ↦ rfl, fun _ _ _ _ _ ↦ le_rfl⟩

/-- The zero function belongs to $K_0$. -/
lemma zero : IsEvenNonincreasingConeFun (0 : ℝ → ℝ) := const le_rfl

/-- The cone $K_0$ is closed under pointwise addition. -/
lemma add {u v : ℝ → ℝ} (hu : IsEvenNonincreasingConeFun u)
    (hv : IsEvenNonincreasingConeFun v) : IsEvenNonincreasingConeFun (fun x ↦ u x + v x) :=
  ⟨hu.continuous.add hv.continuous, fun x ↦ add_nonneg (hu.nonneg x) (hv.nonneg x),
    fun x ↦ by dsimp only; rw [hu.even x, hv.even x],
    fun _ hx _ hy hxy ↦ add_le_add (hu.antitoneOn_Ici hx hy hxy) (hv.antitoneOn_Ici hx hy hxy)⟩

/-- The cone $K_0$ is closed under multiplication by nonnegative scalars $c \ge 0$. -/
lemma smul {c : ℝ} (hc : 0 ≤ c) {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) :
    IsEvenNonincreasingConeFun (fun x ↦ c * w x) :=
  ⟨continuous_const.mul hw.continuous, fun x ↦ mul_nonneg hc (hw.nonneg x),
    fun x ↦ by dsimp only; rw [hw.even x],
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hw.antitoneOn_Ici hx hy hxy) hc⟩

/-- The cone $K_0$ is closed under pointwise multiplication. -/
lemma mul {u v : ℝ → ℝ} (hu : IsEvenNonincreasingConeFun u)
    (hv : IsEvenNonincreasingConeFun v) : IsEvenNonincreasingConeFun (fun x ↦ u x * v x) :=
  ⟨hu.continuous.mul hv.continuous, fun x ↦ mul_nonneg (hu.nonneg x) (hv.nonneg x),
    fun x ↦ by dsimp only; rw [hu.even x, hv.even x],
    fun x hx y hy hxy ↦ mul_le_mul (hu.antitoneOn_Ici hx hy hxy)
      (hv.antitoneOn_Ici hx hy hxy) (hv.nonneg y) (hu.nonneg x)⟩

/-- The cone $K_0$ is closed under pointwise squaring. -/
lemma sq {u : ℝ → ℝ} (hu : IsEvenNonincreasingConeFun u) :
    IsEvenNonincreasingConeFun (fun x ↦ u x ^ 2) := by simpa [pow_two] using hu.mul hu

/-- For $a_{uu}, a_{uv}, a_{vv} \ge 0$ and $u, v \in K_0$, the quadratic combination
$x \mapsto a_{uu} u(x)^2 + 2 a_{uv} u(x) v(x) + a_{vv} v(x)^2$ belongs to $K_0$. -/
lemma quadForm {auu auv avv : ℝ} (hauu : 0 ≤ auu) (hauv : 0 ≤ auv) (havv : 0 ≤ avv)
    {u v : ℝ → ℝ} (hu : IsEvenNonincreasingConeFun u) (hv : IsEvenNonincreasingConeFun v) :
    IsEvenNonincreasingConeFun (fun x ↦ auu * u x ^ 2 + 2 * auv * (u x * v x) + avv * v x ^ 2) :=
  ((hu.sq.smul hauu).add ((hu.mul hv).smul (by positivity))).add (hv.sq.smul havv)

end IsEvenNonincreasingConeFun

/-- Non-vacuity witness: `scaledYukawaKernel c s` belongs to $K_0$ for $c \ge 0$ and $s \ge 0$. -/
theorem isEvenNonincreasingConeFun_scaledYukawaKernel {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    IsEvenNonincreasingConeFun (scaledYukawaKernel c s) :=
  ⟨continuous_scaledYukawaKernel c s, scaledYukawaKernel_nonneg hc s,
    scaledYukawaKernel_neg c s, antitoneOn_Ici_scaledYukawaKernel hc hs⟩

/-- Non-tautology witness: the identity function $x \mapsto x$ does not belong to $K_0$. -/
lemma not_isEvenNonincreasingConeFun_id : ¬ IsEvenNonincreasingConeFun (fun x : ℝ ↦ x) :=
  fun h ↦ by linarith [h.nonneg (-1)]

/-- One-dimensional Yukawa convolution operator
$(K_{c, s} * w)(x) = \int_{\mathbb{R}} c e^{-s |x - y|} w(y)\,dy$. -/
noncomputable def yukawaConv (c s : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, scaledYukawaKernel c s (x - y) * w y

/-- Evaluation formula for the Yukawa convolution `yukawaConv c s w x`. -/
@[simp, grind =] lemma yukawaConv_apply (c s : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    yukawaConv c s w x = ∫ y : ℝ, scaledYukawaKernel c s (x - y) * w y := rfl

/-- Definitional equality for `yukawaConv c s w` as a function on $\mathbb{R}$. -/
lemma yukawaConv_def (c s : ℝ) (w : ℝ → ℝ) :
    yukawaConv c s w = fun x ↦ ∫ y : ℝ, scaledYukawaKernel c s (x - y) * w y := rfl

/-- Change-of-variables identity writing `yukawaConv c s w x` as
$\int_{\mathbb{R}} K_{c, s}(z) w(x - z)\,dz$. -/
lemma yukawaConv_eq_integral_sub (c s : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    yukawaConv c s w x = ∫ z : ℝ, scaledYukawaKernel c s z * w (x - z) := by
  rw [yukawaConv_apply]
  simpa [sub_sub_cancel] using integral_sub_left_eq_self
    (fun z : ℝ ↦ scaledYukawaKernel c s z * w (x - z)) volume x

/-- `yukawaConv` of a constant function $y \mapsto u_0$ equals $(2 c / s) u_0$ for $s > 0$. -/
theorem yukawaConv_const (c : ℝ) {s : ℝ} (hs : 0 < s) (u₀ x : ℝ) :
    yukawaConv c s (fun _ ↦ u₀) x = (2 * c / s) * u₀ := by
  rw [yukawaConv_eq_integral_sub]; simp only [integral_mul_const, integral_scaledYukawaKernel c hs]

/-- Lebesgue integrability of $y \mapsto K_{c, s}(x - y) w(y)$ for $s > 0$ and every bounded
continuous function $w : \mathbb{R} \to \mathbb{R}$. -/
lemma integrable_scaledYukawaKernel_mul_of_bdd (c : ℝ) {s : ℝ} (hs : 0 < s) {w : ℝ → ℝ}
    (hw_cont : Continuous w) {M : ℝ} (hM : ∀ y, |w y| ≤ M) (x : ℝ) :
    Integrable (fun y : ℝ ↦ scaledYukawaKernel c s (x - y) * w y) := by
  refine ((integrable_scaledYukawaKernel (|c| * M) hs).comp_sub_left x).mono'
    (((continuous_scaledYukawaKernel c s).comp
      (continuous_const.sub continuous_id)).mul hw_cont).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, scaledYukawaKernel_apply, abs_mul,
    abs_of_pos (Real.exp_pos _), scaledYukawaKernel_apply]
  have hle : |c| * Real.exp (-s * |x - y|) * |w y| ≤ |c| * Real.exp (-s * |x - y|) * M :=
    mul_le_mul_of_nonneg_left (hM y) (mul_nonneg (abs_nonneg c) (Real.exp_pos _).le)
  linarith

namespace IsEvenNonincreasingConeFun

/-- Lebesgue integrability of $y \mapsto K_{c, s}(x - y) w(y)$ for $s > 0$ and $w \in K_0$. -/
lemma integrable_scaledYukawaKernel_mul {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w)
    (c : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Integrable (fun y : ℝ ↦ scaledYukawaKernel c s (x - y) * w y) :=
  integrable_scaledYukawaKernel_mul_of_bdd c hs hw.continuous hw.abs_le_apply_zero x

/-- Reflection-symmetrized monotonicity inequality
$(k(x_1 - y) - k(x_2 - y))(w(y) - w(x_1 + x_2 - y)) \ge 0$ for $k, w \in K_0$ and
$0 \le x_1 \le x_2$. -/
lemma sub_mul_sub_reflect_nonneg {k w : ℝ → ℝ} (hk : IsEvenNonincreasingConeFun k)
    (hw : IsEvenNonincreasingConeFun w) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (y : ℝ) :
    0 ≤ (k (x₁ - y) - k (x₂ - y)) * (w y - w (x₁ + x₂ - y)) := by
  rcases le_total (x₁ + x₂) (2 * y) with hy | hy
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hk.antitone_abs (by rw [← sq_le_sq]; nlinarith)))
      (sub_nonpos.mpr (hw.antitone_abs (by rw [← sq_le_sq]; nlinarith)))
  · exact mul_nonneg (sub_nonneg.mpr (hk.antitone_abs (by rw [← sq_le_sq]; nlinarith)))
      (sub_nonneg.mpr (hw.antitone_abs (by rw [← sq_le_sq]; nlinarith)))

/-- Yukawa convolution with $c \ge 0$ and $s > 0$ preserves the even nonincreasing function cone
$K_0$ (Benjamin–Bona–Bose / Bona–Chen cone invariance). -/
theorem yukawaConv {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w) {c s : ℝ} (hc : 0 ≤ c)
    (hs : 0 < s) : IsEvenNonincreasingConeFun (_root_.yukawaConv c s w) := by
  refine ⟨?_, fun x ↦ integral_nonneg fun y ↦
    mul_nonneg (scaledYukawaKernel_nonneg hc s (x - y)) (hw.nonneg y), ?_, ?_⟩
  · rw [show _root_.yukawaConv c s w = fun x ↦ ∫ z : ℝ, scaledYukawaKernel c s z * w (x - z) from
      funext (yukawaConv_eq_integral_sub c s w)]
    refine continuous_of_dominated (bound := fun z ↦ scaledYukawaKernel (c * w 0) s z)
      (fun x ↦ ((continuous_scaledYukawaKernel c s).mul
        (hw.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable) ?_
      (integrable_scaledYukawaKernel (c * w 0) hs)
      (Eventually.of_forall fun z ↦
        continuous_const.mul (hw.continuous.comp (continuous_id.sub continuous_const)))
    intro x; filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (scaledYukawaKernel_nonneg hc s z)
      (hw.nonneg (x - z))), scaledYukawaKernel_apply, scaledYukawaKernel_apply]
    have hmul : c * Real.exp (-s * |z|) * w (x - z) ≤ c * Real.exp (-s * |z|) * w 0 :=
      mul_le_mul_of_nonneg_left (hw.le_apply_zero (x - z)) (mul_nonneg hc (Real.exp_pos _).le)
    linarith
  · intro x
    rw [yukawaConv_apply, yukawaConv_apply,
      ← integral_neg_eq_self (fun y : ℝ ↦ scaledYukawaKernel c s (-x - y) * w y) volume]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show -x - -y = -(x - y) by ring, scaledYukawaKernel_neg, hw.even y]
  · intro x₁ hx₁ x₂ _ hx₁₂
    let k := scaledYukawaKernel c s
    have hk : IsEvenNonincreasingConeFun k := isEvenNonincreasingConeFun_scaledYukawaKernel hc hs.le
    have hint1 := hw.integrable_scaledYukawaKernel_mul c hs x₁
    have hint2 := hw.integrable_scaledYukawaKernel_mul c hs x₂
    have hrefl : (∫ y : ℝ, (k (x₁ - y) - k (x₂ - y)) * w (x₁ + x₂ - y)) =
        ∫ y : ℝ, (k (x₂ - y) - k (x₁ - y)) * w y := by
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
        (integral_sub_left_eq_self (fun z : ℝ ↦ (k (x₂ - z) - k (x₁ - z)) * w z) volume (x₁ + x₂))
      dsimp only [k]
      rw [show x₂ - (x₁ + x₂ - y) = -(x₁ - y) by ring,
        show x₁ - (x₁ + x₂ - y) = -(x₂ - y) by ring,
        scaledYukawaKernel_neg, scaledYukawaKernel_neg]
    have hdiff_int : Integrable (fun y : ℝ ↦ (k (x₁ - y) - k (x₂ - y)) * w y) :=
      (hint1.sub hint2).congr (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
    have hdiff_refl_int : Integrable (fun y : ℝ ↦ (k (x₁ - y) - k (x₂ - y)) * w (x₁ + x₂ - y)) := by
      refine ((hint2.sub hint1).comp_sub_left (x₁ + x₂)).congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.sub_apply, k]
      rw [show x₂ - (x₁ + x₂ - y) = -(x₁ - y) by ring,
        show x₁ - (x₁ + x₂ - y) = -(x₂ - y) by ring,
        scaledYukawaKernel_neg, scaledYukawaKernel_neg, sub_mul]
    have hnonneg : 0 ≤ ∫ y : ℝ, (k (x₁ - y) - k (x₂ - y)) * (w y - w (x₁ + x₂ - y)) :=
      integral_nonneg fun y ↦ sub_mul_sub_reflect_nonneg hk hw hx₁ hx₁₂ y
    have hsplit : (∫ y : ℝ, (k (x₁ - y) - k (x₂ - y)) * (w y - w (x₁ + x₂ - y))) =
        2 * (_root_.yukawaConv c s w x₁ - _root_.yukawaConv c s w x₂) := by
      rw [show (fun y : ℝ ↦ (k (x₁ - y) - k (x₂ - y)) * (w y - w (x₁ + x₂ - y))) =
          fun y ↦ (k (x₁ - y) - k (x₂ - y)) * w y - (k (x₁ - y) - k (x₂ - y)) * w (x₁ + x₂ - y) from
        funext fun _ ↦ by ring, integral_sub hdiff_int hdiff_refl_int, hrefl]
      have hsub (a b : ℝ) : (∫ y : ℝ, (k (a - y) - k (b - y)) * w y) =
          _root_.yukawaConv c s w a - _root_.yukawaConv c s w b := by
        rw [yukawaConv_apply, yukawaConv_apply,
          ← integral_sub (hw.integrable_scaledYukawaKernel_mul c hs a)
            (hw.integrable_scaledYukawaKernel_mul c hs b)]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [k]; ring)
      rw [hsub x₁ x₂, hsub x₂ x₁]; ring
    linarith

/-- Strict positivity of $K_{c, s}$ ($c, s > 0$) implies $(K_{c, s} * w)(0) = 0 \implies w = 0$
for $w \in K_0$. -/
lemma eq_zero_of_yukawaConv_zero_eq_zero {w : ℝ → ℝ} (hw : IsEvenNonincreasingConeFun w)
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (h0 : _root_.yukawaConv c s w 0 = 0) :
    ∀ y : ℝ, w y = 0 := by
  have hint := hw.integrable_scaledYukawaKernel_mul c hs 0
  have hnonneg : 0 ≤ᵐ[volume] fun y : ℝ ↦ scaledYukawaKernel c s (0 - y) * w y :=
    Eventually.of_forall fun y ↦
      mul_nonneg (scaledYukawaKernel_nonneg hc.le s (0 - y)) (hw.nonneg y)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp h0
  have hcont : Continuous (fun y : ℝ ↦ scaledYukawaKernel c s (0 - y) * w y) :=
    ((continuous_scaledYukawaKernel c s).comp
      (continuous_const.sub continuous_id)).mul hw.continuous
  have hfun_eq := (hcont.ae_eq_iff_eq volume continuous_zero).mp hae
  intro y
  have hpt : scaledYukawaKernel c s (0 - y) * w y = 0 := congr_fun hfun_eq y
  exact (mul_eq_zero.mp hpt).resolve_left (scaledYukawaKernel_pos hc s (0 - y)).ne'

end IsEvenNonincreasingConeFun
/-- One-dimensional quadratic Yukawa convolution operator
$(K_{c, s} * (a_{uu} u^2 + 2 a_{uv} u v + a_{vv} v^2))(x)$ on pairs of real profiles. -/
noncomputable def quadYukawaConv (c s auu auv avv : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  yukawaConv c s (fun y ↦ auu * u y ^ 2 + 2 * auv * (u y * v y) + avv * v y ^ 2) x

/-- Evaluation formula for the quadratic Yukawa convolution `quadYukawaConv`. -/
@[simp, grind =] lemma quadYukawaConv_apply (c s auu auv avv : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    quadYukawaConv c s auu auv avv u v x =
      yukawaConv c s (fun y ↦ auu * u y ^ 2 + 2 * auv * (u y * v y) + avv * v y ^ 2) x := rfl

/-- Definitional equality for `quadYukawaConv` as a function on $\mathbb{R}$. -/
lemma quadYukawaConv_def (c s auu auv avv : ℝ) (u v : ℝ → ℝ) :
    quadYukawaConv c s auu auv avv u v =
      yukawaConv c s (fun y ↦ auu * u y ^ 2 + 2 * auv * (u y * v y) + avv * v y ^ 2) := rfl

/-- Positivity condition for a quadratic Yukawa convolution component: $c > 0$, $s > 0$, and
$a_{uu}, a_{uv}, a_{vv} \ge 0$. -/
class IsPositiveQuadYukawa (c s auu auv avv : ℝ) : Prop where
  /-- Positivity of the Yukawa kernel amplitude $c > 0$. -/
  scale_pos : 0 < c
  /-- Positivity of the Yukawa exponential decay rate $s > 0$. -/
  rate_pos : 0 < s
  /-- Nonnegativity of the first self-interaction coefficient $a_{uu} \ge 0$. -/
  auu_nonneg : 0 ≤ auu
  /-- Nonnegativity of the cross-interaction coefficient $a_{uv} \ge 0$. -/
  auv_nonneg : 0 ≤ auv
  /-- Nonnegativity of the second self-interaction coefficient $a_{vv} \ge 0$. -/
  avv_nonneg : 0 ≤ avv

/-- Equivalence characterizing `IsPositiveQuadYukawa c s auu auv avv` by component inequalities. -/
@[simp, grind =] lemma isPositiveQuadYukawa_iff {c s auu auv avv : ℝ} :
    IsPositiveQuadYukawa c s auu auv avv ↔ 0 < c ∧ 0 < s ∧ 0 ≤ auu ∧ 0 ≤ auv ∧ 0 ≤ avv :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Non-vacuity witness: unit Yukawa parameters satisfy `IsPositiveQuadYukawa`. -/
lemma isPositiveQuadYukawa_unit : IsPositiveQuadYukawa 1 1 1 1 1 := by
  rw [isPositiveQuadYukawa_iff]; norm_num

/-- Non-tautology witness: vanishing Yukawa amplitude $c = 0$ fails `IsPositiveQuadYukawa`. -/
lemma not_isPositiveQuadYukawa_zero_scale : ¬ IsPositiveQuadYukawa 0 1 1 1 1 := by simp

/-- Positive `quadYukawaConv` maps pairs in $K_0 \times K_0$ into $K_0$. -/
theorem quadYukawaConv_mem_evenNonincreasingCone {c s auu auv avv : ℝ}
    [h : IsPositiveQuadYukawa c s auu auv avv] {u v : ℝ → ℝ}
    (hu : IsEvenNonincreasingConeFun u) (hv : IsEvenNonincreasingConeFun v) :
    quadYukawaConv c s auu auv avv u v ∈ evenNonincreasingCone :=
  (hu.quadForm h.auu_nonneg h.auv_nonneg h.avv_nonneg hv).yukawaConv h.scale_pos.le h.rate_pos

/-- Action of `quadYukawaConv` on constant functions $(x \mapsto X, x \mapsto Y)$ for $s > 0$. -/
theorem quadYukawaConv_const (c : ℝ) {s : ℝ} (auu auv avv : ℝ) (hs : 0 < s) (X Y x : ℝ) :
    quadYukawaConv c s auu auv avv (fun _ ↦ X) (fun _ ↦ Y) x =
      (2 * c / s) * (auu * X ^ 2 + 2 * auv * (X * Y) + avv * Y ^ 2) :=
  yukawaConv_const c hs _ x

/-- Coupled two-component quadratic Yukawa convolution operator
$\mathcal{A}(u, v) = (K_{c_1, s} * (a_{uu} u^2 + 2 a_{uv} u v + a_{vv} v^2),\;
K_{c_2, r} * (b_{uu} u^2 + 2 b_{uv} u v + b_{vv} v^2))$ on pairs of real functions. -/
noncomputable def coupledYukawaOp (c₁ s auu auv avv c₂ r buu buv bvv : ℝ)
    (p : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (quadYukawaConv c₁ s auu auv avv p.1 p.2, quadYukawaConv c₂ r buu buv bvv p.1 p.2)

/-- Definitional equality for `coupledYukawaOp` as a map on pairs of real functions. -/
lemma coupledYukawaOp_def (c₁ s auu auv avv c₂ r buu buv bvv : ℝ) :
    coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv = fun p ↦
      (quadYukawaConv c₁ s auu auv avv p.1 p.2, quadYukawaConv c₂ r buu buv bvv p.1 p.2) := rfl

/-- Evaluation formula for `coupledYukawaOp` on a pair of real functions $p = (u, v)$. -/
lemma coupledYukawaOp_apply (c₁ s auu auv avv c₂ r buu buv bvv : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv p =
      (quadYukawaConv c₁ s auu auv avv p.1 p.2, quadYukawaConv c₂ r buu buv bvv p.1 p.2) := rfl

/-- First component of `coupledYukawaOp` applied to a pair of real functions $p$. -/
@[simp, grind =] lemma coupledYukawaOp_fst (c₁ s auu auv avv c₂ r buu buv bvv : ℝ)
    (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    (coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv p).1 =
      quadYukawaConv c₁ s auu auv avv p.1 p.2 := rfl

/-- Second component of `coupledYukawaOp` applied to a pair of real functions $p$. -/
@[simp, grind =] lemma coupledYukawaOp_snd (c₁ s auu auv avv c₂ r buu buv bvv : ℝ)
    (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    (coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv p).2 =
      quadYukawaConv c₂ r buu buv bvv p.1 p.2 := rfl

/-- Under `IsPositiveQuadYukawa` on both components, `coupledYukawaOp` preserves the product cone
$\mathbb{K} = K_0 \times K_0$. -/
theorem coupledYukawaOp_mem_evenNonincreasingProdCone {c₁ s auu auv avv c₂ r buu buv bvv : ℝ}
    [IsPositiveQuadYukawa c₁ s auu auv avv] [IsPositiveQuadYukawa c₂ r buu buv bvv]
    {p : (ℝ → ℝ) × (ℝ → ℝ)} (hp : p ∈ evenNonincreasingProdCone) :
    coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv p ∈ evenNonincreasingProdCone :=
  ⟨quadYukawaConv_mem_evenNonincreasingCone hp.1 hp.2,
    quadYukawaConv_mem_evenNonincreasingCone hp.1 hp.2⟩

/-- Zero-coupling for `coupledYukawaOp`: if $(u, v)$ is a fixed point with `IsPositiveQuadYukawa`
on the first component, $v \in K_0$, and $a_{vv} > 0$, then $u = 0 \implies v = 0$. -/
theorem coupledYukawaOp_snd_eq_zero_of_fst_eq_zero {c₁ s auu auv avv c₂ r buu buv bvv : ℝ}
    [h₁ : IsPositiveQuadYukawa c₁ s auu auv avv] (havv : 0 < avv) {u v : ℝ → ℝ}
    (hv : IsEvenNonincreasingConeFun v)
    (hfp : coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv (u, v) = (u, v))
    (hu0 : u = 0) : v = 0 := by
  have h1 : quadYukawaConv c₁ s auu auv avv u v 0 = u 0 := congr_fun (congr_arg Prod.fst hfp) 0
  have hsimpl : (fun y : ℝ ↦ auu * (0 : ℝ → ℝ) y ^ 2 + 2 * auv * ((0 : ℝ → ℝ) y * v y) +
      avv * v y ^ 2) = fun y ↦ avv * v y ^ 2 := by ext y; simp
  rw [hu0, quadYukawaConv_apply, Pi.zero_apply, hsimpl] at h1
  have hzero := (hv.sq.smul havv.le).eq_zero_of_yukawaConv_zero_eq_zero h₁.scale_pos h₁.rate_pos h1
  ext y; exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero y)).resolve_left havv.ne')

/-- Zero-coupling for `coupledYukawaOp`: if $(u, v)$ is a fixed point with `IsPositiveQuadYukawa`
on the second component, $u \in K_0$, and $b_{uu} > 0$, then $v = 0 \implies u = 0$. -/
theorem coupledYukawaOp_fst_eq_zero_of_snd_eq_zero {c₁ s auu auv avv c₂ r buu buv bvv : ℝ}
    [h₂ : IsPositiveQuadYukawa c₂ r buu buv bvv] (hbuu : 0 < buu) {u v : ℝ → ℝ}
    (hu : IsEvenNonincreasingConeFun u)
    (hfp : coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv (u, v) = (u, v))
    (hv0 : v = 0) : u = 0 := by
  have h2 : quadYukawaConv c₂ r buu buv bvv u v 0 = v 0 := congr_fun (congr_arg Prod.snd hfp) 0
  have hsimpl : (fun y : ℝ ↦ buu * u y ^ 2 + 2 * buv * (u y * (0 : ℝ → ℝ) y) +
      bvv * (0 : ℝ → ℝ) y ^ 2) = fun y ↦ buu * u y ^ 2 := by ext y; simp
  rw [hv0, quadYukawaConv_apply, Pi.zero_apply, hsimpl] at h2
  have hzero := (hu.sq.smul hbuu.le).eq_zero_of_yukawaConv_zero_eq_zero h₂.scale_pos h₂.rate_pos h2
  ext y; exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero y)).resolve_left hbuu.ne')

/-- Action of `coupledYukawaOp` on constant pairs $(x \mapsto X, x \mapsto Y)$ for $s, r > 0$. -/
theorem coupledYukawaOp_const (c₁ : ℝ) {s : ℝ} (auu auv avv c₂ : ℝ) {r : ℝ} (buu buv bvv : ℝ)
    (hs : 0 < s) (hr : 0 < r) (X Y : ℝ) :
    coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv (fun _ ↦ X, fun _ ↦ Y) =
      (fun _ ↦ (2 * c₁ / s) * (auu * X ^ 2 + 2 * auv * (X * Y) + avv * Y ^ 2),
       fun _ ↦ (2 * c₂ / r) * (buu * X ^ 2 + 2 * buv * (X * Y) + bvv * Y ^ 2)) :=
  Prod.ext (funext (quadYukawaConv_const c₁ auu auv avv hs X Y))
    (funext (quadYukawaConv_const c₂ buu buv bvv hr X Y))

/-- Constant functions $(x \mapsto X, x \mapsto Y)$ form a fixed point of `coupledYukawaOp` when
$s, r > 0$ if and only if $(X, Y)$ solves the algebraic quadratic system. -/
theorem coupledYukawaOp_const_eq_self_iff (c₁ : ℝ) {s : ℝ} (auu auv avv c₂ : ℝ) {r : ℝ}
    (buu buv bvv : ℝ) (hs : 0 < s) (hr : 0 < r) (X Y : ℝ) :
    coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv (fun _ ↦ X, fun _ ↦ Y) =
        (fun _ ↦ X, fun _ ↦ Y) ↔
      (2 * c₁ / s) * (auu * X ^ 2 + 2 * auv * (X * Y) + avv * Y ^ 2) = X ∧
        (2 * c₂ / r) * (buu * X ^ 2 + 2 * buv * (X * Y) + bvv * Y ^ 2) = Y := by
  rw [coupledYukawaOp_const c₁ auu auv avv c₂ buu buv bvv hs hr X Y, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨congr_fun h1 0, congr_fun h2 0⟩,
    fun ⟨h1, h2⟩ ↦ ⟨funext fun _ ↦ h1, funext fun _ ↦ h2⟩⟩

/-- If the algebraic quadratic system has finitely many solutions $(X, Y) \in [0, \infty)^2$,
then `coupledYukawaOp` has finitely many constant fixed points in $\mathbb{K}$. -/
theorem finite_const_fixedPoints_of_finite_algebraic {c₁ s auu auv avv c₂ r buu buv bvv : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hfin : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
      (2 * c₁ / s) * (auu * q.1 ^ 2 + 2 * auv * (q.1 * q.2) + avv * q.2 ^ 2) = q.1 ∧
      (2 * c₂ / r) * (buu * q.1 ^ 2 + 2 * buv * (q.1 * q.2) + bvv * q.2 ^ 2) = q.2}.Finite) :
    {p : (ℝ → ℝ) × (ℝ → ℝ) | p ∈ evenNonincreasingProdCone ∧
      (∃ X Y : ℝ, p = (fun _ ↦ X, fun _ ↦ Y)) ∧
      coupledYukawaOp c₁ s auu auv avv c₂ r buu buv bvv p = p}.Finite := by
  refine (hfin.image (fun q : ℝ × ℝ ↦ ((fun _ : ℝ ↦ q.1), (fun _ : ℝ ↦ q.2)))).subset ?_
  rintro p ⟨hp_cone, ⟨X, Y, rfl⟩, hfp⟩
  rw [coupledYukawaOp_const_eq_self_iff c₁ auu auv avv c₂ buu buv bvv hs hr X Y] at hfp
  exact ⟨(X, Y), ⟨hp_cone.1.nonneg 0, hp_cone.2.nonneg 0, hfp.1, hfp.2⟩, rfl⟩

/-- Kernel combination nonvanishing: $2 K_{c_1 a_{uv}, s} + K_{c_1 a_{vv}, s} \neq 0$ whenever
$c_1 \neq 0$ and $2 a_{uv} + a_{vv} \neq 0$. -/
theorem s3KernelSum_ne_zero {c₁ s auv avv : ℝ} (hc₁ : c₁ ≠ 0) (hab : 2 * auv + avv ≠ 0) :
    (fun x ↦ 2 * scaledYukawaKernel (c₁ * auv) s x + scaledYukawaKernel (c₁ * avv) s x) ≠ 0 := by
  intro h0
  have hval : 2 * scaledYukawaKernel (c₁ * auv) s 0 + scaledYukawaKernel (c₁ * avv) s 0 = 0 :=
    congr_fun h0 0
  simp only [scaledYukawaKernel_zero] at hval
  exact (mul_eq_zero.mp (by linarith : c₁ * (2 * auv + avv) = 0)).elim hc₁ hab

/-- Explicit quadratic upper bound constant $(\kappa_{uu} + \mu_{uu})^{-1} + (\kappa_{vv} +
\mu_{vv})^{-1}$ for coupled quadratic inequalities. -/
noncomputable def s3QuadUpperBound (κuu κvv μuu μvv : ℝ) : ℝ := (κuu + μuu)⁻¹ + (κvv + μvv)⁻¹

/-- Evaluation formula for the coupled quadratic upper bound `s3QuadUpperBound`. -/
@[simp, grind =] lemma s3QuadUpperBound_apply (κuu κvv μuu μvv : ℝ) :
    s3QuadUpperBound κuu κvv μuu μvv = (κuu + μuu)⁻¹ + (κvv + μvv)⁻¹ := rfl

/-- A priori lower bound $a \le U$ from $a + \kappa_{uu} U^2 + 2 \kappa_{uv} I_{uv} +
\kappa_{vv} V^2 \le U$ with nonnegative coefficients. -/
theorem le_of_s3_quad_ineq {a U V Iuv κuu κuv κvv : ℝ}
    (hIuv : 0 ≤ Iuv) (hκuu : 0 ≤ κuu) (hκuv : 0 ≤ κuv) (hκvv : 0 ≤ κvv)
    (hineq : a + κuu * U ^ 2 + 2 * κuv * Iuv + κvv * V ^ 2 ≤ U) : a ≤ U := by
  have hnonneg : 0 ≤ κuu * U ^ 2 + 2 * κuv * Iuv + κvv * V ^ 2 := by positivity
  linarith

/-- A priori quadratic sum bound: if $a, I_{uv}, \kappa_{uv}, \mu_{uv} \ge 0$,
$\kappa_{uu} + \mu_{uu} > 0$, and $\kappa_{vv} + \mu_{vv} > 0$ satisfy
$a + \kappa_{uu} U^2 + 2 \kappa_{uv} I_{uv} + \kappa_{vv} V^2 \le U$ and
$a + \mu_{uu} U^2 + 2 \mu_{uv} I_{uv} + \mu_{vv} V^2 \le V$, then
$(\kappa_{uu} + \mu_{uu}) U^2 + (\kappa_{vv} + \mu_{vv}) V^2 \le
\mathrm{s3QuadUpperBound}\;\kappa_{uu}\;\kappa_{vv}\;\mu_{uu}\;\mu_{vv}$. -/
theorem s3_sq_sum_le_of_quad_ineq {a U V Iuv κuu κuv κvv μuu μuv μvv : ℝ}
    (ha : 0 ≤ a) (hIuv : 0 ≤ Iuv) (hκuv : 0 ≤ κuv) (hμuv : 0 ≤ μuv)
    (hsum_u : 0 < κuu + μuu) (hsum_v : 0 < κvv + μvv)
    (hineq1 : a + κuu * U ^ 2 + 2 * κuv * Iuv + κvv * V ^ 2 ≤ U)
    (hineq2 : a + μuu * U ^ 2 + 2 * μuv * Iuv + μvv * V ^ 2 ≤ V) :
    (κuu + μuu) * U ^ 2 + (κvv + μvv) * V ^ 2 ≤ s3QuadUpperBound κuu κvv μuu μvv := by
  rw [s3QuadUpperBound_apply]
  have hadd : (κuu + μuu) * U ^ 2 + (κvv + μvv) * V ^ 2 ≤ U + V := by
    have hcross : 0 ≤ 2 * (κuv + μuv) * Iuv := by positivity
    linarith
  have h_young {c x : ℝ} (hc : 0 < c) : x ≤ 2⁻¹ * c * x ^ 2 + 2⁻¹ * c⁻¹ := by
    have hdiv := div_nonneg (sq_nonneg (c * x - 1)) (mul_pos two_pos hc).le
    have heq : (c * x - 1) ^ 2 / (2 * c) = 2⁻¹ * c * x ^ 2 - x + 2⁻¹ * c⁻¹ := by
      field_simp [hc.ne']; ring
    linarith
  linarith [h_young (x := U) hsum_u, h_young (x := V) hsum_v]

/-- Individual $U^2$ upper bound from the coupled quadratic inequalities depending only on
$\kappa_{uu}, \kappa_{vv}, \mu_{uu}, \mu_{vv}$. -/
theorem s3_fst_sq_le_of_quad_ineq {a U V Iuv κuu κuv κvv μuu μuv μvv : ℝ}
    (ha : 0 ≤ a) (hIuv : 0 ≤ Iuv) (hκuv : 0 ≤ κuv) (hμuv : 0 ≤ μuv)
    (hsum_u : 0 < κuu + μuu) (hsum_v : 0 < κvv + μvv)
    (hineq1 : a + κuu * U ^ 2 + 2 * κuv * Iuv + κvv * V ^ 2 ≤ U)
    (hineq2 : a + μuu * U ^ 2 + 2 * μuv * Iuv + μvv * V ^ 2 ≤ V) :
    U ^ 2 ≤ (κuu + μuu)⁻¹ * s3QuadUpperBound κuu κvv μuu μvv := by
  have hmain := s3_sq_sum_le_of_quad_ineq ha hIuv hκuv hμuv hsum_u hsum_v hineq1 hineq2
  have hv_nonneg : 0 ≤ (κvv + μvv) * V ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith : (κuu + μuu) * U ^ 2 ≤ s3QuadUpperBound κuu κvv μuu μvv)
    (inv_nonneg.mpr hsum_u.le)
  rwa [inv_mul_cancel_left₀ hsum_u.ne'] at h2

/-- Individual $V^2$ upper bound from the coupled quadratic inequalities depending only on
$\kappa_{uu}, \kappa_{vv}, \mu_{uu}, \mu_{vv}$. -/
theorem s3_snd_sq_le_of_quad_ineq {a U V Iuv κuu κuv κvv μuu μuv μvv : ℝ}
    (ha : 0 ≤ a) (hIuv : 0 ≤ Iuv) (hκuv : 0 ≤ κuv) (hμuv : 0 ≤ μuv)
    (hsum_u : 0 < κuu + μuu) (hsum_v : 0 < κvv + μvv)
    (hineq1 : a + κuu * U ^ 2 + 2 * κuv * Iuv + κvv * V ^ 2 ≤ U)
    (hineq2 : a + μuu * U ^ 2 + 2 * μuv * Iuv + μvv * V ^ 2 ≤ V) :
    V ^ 2 ≤ (κvv + μvv)⁻¹ * s3QuadUpperBound κuu κvv μuu μvv := by
  have hmain := s3_sq_sum_le_of_quad_ineq ha hIuv hκuv hμuv hsum_u hsum_v hineq1 hineq2
  have hu_nonneg : 0 ≤ (κuu + μuu) * U ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith : (κvv + μvv) * V ^ 2 ≤ s3QuadUpperBound κuu κvv μuu μvv)
    (inv_nonneg.mpr hsum_v.le)
  rwa [inv_mul_cancel_left₀ hsum_v.ne'] at h2

end EvenNonincreasingConeAndPropertyS2S3

section YukawaFourierSymbol

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Frequency-space Yukawa/Bessel multiplier symbol
$p(\xi)^{-1} = (\alpha_0 + \beta_0 \|\xi\|^2)^{-1}$. -/
noncomputable def yukawaFourierSymbol (α₀ β₀ : ℝ) (ξ : E) : ℝ := (α₀ + β₀ * ‖ξ‖ ^ 2)⁻¹

/-- Evaluation formula `yukawaFourierSymbol α₀ β₀ ξ = (α₀ + β₀ * ‖ξ‖ ^ 2)⁻¹`. -/
@[simp, grind =] lemma yukawaFourierSymbol_apply (α₀ β₀ : ℝ) (ξ : E) :
    yukawaFourierSymbol α₀ β₀ ξ = (α₀ + β₀ * ‖ξ‖ ^ 2)⁻¹ := rfl

/-- Definitional equality for `yukawaFourierSymbol α₀ β₀` as a function on $E$. -/
lemma yukawaFourierSymbol_def (α₀ β₀ : ℝ) :
    (yukawaFourierSymbol α₀ β₀ : E → ℝ) = fun ξ ↦ (α₀ + β₀ * ‖ξ‖ ^ 2)⁻¹ := rfl

/-- Strict positivity of `yukawaFourierSymbol α₀ β₀ ξ` when $\alpha_0 > 0$ and $\beta_0 \ge 0$. -/
theorem yukawaFourierSymbol_pos {α₀ β₀ : ℝ} (hα : 0 < α₀) (hβ : 0 ≤ β₀) (ξ : E) :
    0 < yukawaFourierSymbol α₀ β₀ ξ := by rw [yukawaFourierSymbol_apply]; positivity

/-- Nonnegativity of `yukawaFourierSymbol α₀ β₀ ξ` when $\alpha_0 \ge 0$ and $\beta_0 \ge 0$. -/
theorem yukawaFourierSymbol_nonneg {α₀ β₀ : ℝ} (hα : 0 ≤ α₀) (hβ : 0 ≤ β₀) (ξ : E) :
    0 ≤ yukawaFourierSymbol α₀ β₀ ξ := by rw [yukawaFourierSymbol_apply]; positivity

/-- Evenness of `yukawaFourierSymbol`: $p(-\xi)^{-1} = p(\xi)^{-1}$. -/
theorem yukawaFourierSymbol_neg (α₀ β₀ : ℝ) (ξ : E) :
    yukawaFourierSymbol α₀ β₀ (-ξ) = yukawaFourierSymbol α₀ β₀ ξ := by simp [yukawaFourierSymbol]

/-- Continuity of `yukawaFourierSymbol α₀ β₀` on $E$ when $\alpha_0 > 0$ and $\beta_0 \ge 0$. -/
theorem continuous_yukawaFourierSymbol {α₀ β₀ : ℝ} (hα : 0 < α₀) (hβ : 0 ≤ β₀) :
    Continuous (yukawaFourierSymbol α₀ β₀ : E → ℝ) :=
  (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).inv₀ fun ξ ↦
    (by positivity : 0 < α₀ + β₀ * ‖ξ‖ ^ 2).ne'

/-- Quadratic Bessel-weight control for `yukawaFourierSymbol`: for $\alpha_0 > 0$ and
$\beta_0 > 0$, $(1 + \|\xi\|^2) (\alpha_0 + \beta_0 \|\xi\|^2)^{-1} \le
\max(\alpha_0^{-1}, \beta_0^{-1})$. -/
theorem one_add_norm_sq_mul_yukawaFourierSymbol_le {α₀ β₀ : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀)
    (ξ : E) : (1 + ‖ξ‖ ^ 2) * yukawaFourierSymbol α₀ β₀ ξ ≤ max α₀⁻¹ β₀⁻¹ := by
  rw [yukawaFourierSymbol_apply]
  have hden : 0 < α₀ + β₀ * ‖ξ‖ ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hden]
  have h1 : 1 ≤ max α₀⁻¹ β₀⁻¹ * α₀ := by
    have hmul := mul_le_mul_of_nonneg_right (le_max_left α₀⁻¹ β₀⁻¹) hα.le
    rwa [inv_mul_cancel₀ hα.ne'] at hmul
  have h2 : ‖ξ‖ ^ 2 ≤ max α₀⁻¹ β₀⁻¹ * (β₀ * ‖ξ‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right (le_max_right α₀⁻¹ β₀⁻¹)
      (by positivity : 0 ≤ β₀ * ‖ξ‖ ^ 2)
    rwa [inv_mul_cancel_left₀ hβ.ne'] at hmul
  linarith

private lemma continuous_one_add_norm_sq_rpow (a : ℝ) :
    Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ a) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
    Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2))

end YukawaFourierSymbol

section SobolevBootstrap

open Filter MeasureTheory
open scoped ENNReal

variable {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma aestronglyMeasurable_of_one_add_norm_sq_rpow_smul {a : ℝ} {u : E → F}
    (hu : AEStronglyMeasurable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ a • u ξ) μ) :
    AEStronglyMeasurable u μ := by
  have hmul : AEStronglyMeasurable
      (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-a) • ((1 + ‖ξ‖ ^ 2) ^ a • u ξ)) μ :=
    (continuous_one_add_norm_sq_rpow (-a)).measurable.aestronglyMeasurable.smul hu
  have heq : (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-a) • ((1 + ‖ξ‖ ^ 2) ^ a • u ξ)) = u := by
    ext ξ; have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [smul_smul, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_smul]
  rwa [heq] at hmul

/-- Monotone frequency-space Bessel–Sobolev embedding: for $r \le s$ and any exponent
$p \in [0, \infty]$, if $\xi \mapsto (1 + \|\xi\|^2)^{s / 2} u(\xi)$ belongs to $L^p(\mu; F)$,
then $\xi \mapsto (1 + \|\xi\|^2)^{r / 2} u(\xi)$ belongs to $L^p(\mu; F)$. -/
theorem memLp_one_add_norm_sq_rpow_mono {r s : ℝ} (hrs : r ≤ s) {p : ℝ≥0∞} {u : E → F}
    (hu : MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ) p μ) :
    MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (r / 2) • u ξ) p μ := by
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) • ((1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ)) μ :=
    (continuous_one_add_norm_sq_rpow ((r - s) / 2)).measurable.aestronglyMeasurable.smul
      hu.aestronglyMeasurable
  have heq : (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) • ((1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ)) =
      fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (r / 2) • u ξ := by
    ext ξ; have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [smul_smul, ← Real.rpow_add hpos, show (r - s) / 2 + s / 2 = r / 2 by ring]
  rw [heq] at hmeas
  refine hu.of_le hmeas (Eventually.of_forall fun ξ ↦ ?_)
  have hbase : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hbase (by linarith)) (norm_nonneg (u ξ))

/-- Two-derivative frequency-space Bessel–Sobolev regularity gain for `yukawaFourierSymbol`: if
$\alpha_0 > 0$, $\beta_0 > 0$, and $\xi \mapsto (1 + \|\xi\|^2)^{s / 2} u(\xi)$ belongs to
$L^p(\mu; F)$, then $\xi \mapsto (1 + \|\xi\|^2)^{(s + 2) / 2} (\alpha_0 + \beta_0
\|\xi\|^2)^{-1} u(\xi)$ belongs to $L^p(\mu; F)$. -/
theorem memLp_add_two_yukawaFourierSymbol {α₀ β₀ : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀)
    {s : ℝ} {p : ℝ≥0∞} {u : E → F}
    (hu : MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ) p μ) :
    MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((s + 2) / 2) • (yukawaFourierSymbol α₀ β₀ ξ • u ξ)) p μ := by
  have hu_meas := aestronglyMeasurable_of_one_add_norm_sq_rpow_smul hu.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((s + 2) / 2) • (yukawaFourierSymbol α₀ β₀ ξ • u ξ)) μ :=
    (continuous_one_add_norm_sq_rpow ((s + 2) / 2)).measurable.aestronglyMeasurable.smul
      ((continuous_yukawaFourierSymbol hα hβ.le).measurable.aestronglyMeasurable.smul hu_meas)
  refine (hu.norm.const_mul (max α₀⁻¹ β₀⁻¹)).mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hr_split : (1 + ‖ξ‖ ^ 2) ^ ((s + 2) / 2) = (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
    rw [show (s + 2) / 2 = 1 + s / 2 by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (yukawaFourierSymbol_nonneg hα.le hβ.le ξ),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), hr_split]
  calc ((1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2)) * (yukawaFourierSymbol α₀ β₀ ξ * ‖u ξ‖)
      = ((1 + ‖ξ‖ ^ 2) * yukawaFourierSymbol α₀ β₀ ξ) *
          ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖u ξ‖) := by ring
    _ ≤ max α₀⁻¹ β₀⁻¹ * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖u ξ‖) :=
        mul_le_mul_of_nonneg_right (one_add_norm_sq_mul_yukawaFourierSymbol_le hα hβ ξ)
          (mul_nonneg (Real.rpow_nonneg hpos.le (s / 2)) (norm_nonneg (u ξ)))

/-- Inductive even-order $H^{2n, p}(\mu; F)$ Bessel–Sobolev bootstrap for a coupled Yukawa
fixed-point solution $(u, v)$. -/
theorem memLp_two_mul_nat_of_coupled_yukawa {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) {p : ℝ≥0∞}
    {u v : E → F} {N₁ N₂ : (E → F) → (E → F) → E → F}
    (hfp₁ : u = fun ξ ↦ yukawaFourierSymbol α₁ β₁ ξ • N₁ u v ξ)
    (hfp₂ : v = fun ξ ↦ yukawaFourierSymbol α₂ β₂ ξ • N₂ u v ξ)
    (hN₁ : ∀ s : ℝ, 0 ≤ s → MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • N₁ u v ξ) p μ)
    (hN₂ : ∀ s : ℝ, 0 ≤ s → MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • N₂ u v ξ) p μ)
    (hu₀ : MemLp u p μ) (hv₀ : MemLp v p μ) (n : ℕ) :
    MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((2 * (n : ℝ)) / 2) • u ξ) p μ ∧
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((2 * (n : ℝ)) / 2) • v ξ) p μ := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, one_smul] using ⟨hu₀, hv₀⟩
  | succ n ih =>
    have hs : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    have hstep1 := memLp_add_two_yukawaFourierSymbol (s := 2 * (n : ℝ)) (u := N₁ u v)
      hα₁ hβ₁ (hN₁ (2 * (n : ℝ)) hs ih.1 ih.2)
    have hstep2 := memLp_add_two_yukawaFourierSymbol (s := 2 * (n : ℝ)) (u := N₂ u v)
      hα₂ hβ₂ (hN₂ (2 * (n : ℝ)) hs ih.1 ih.2)
    have hexp : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
    have hu_eq : (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((2 * ((n + 1 : ℕ) : ℝ)) / 2) • u ξ) =
        fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((2 * (n : ℝ) + 2) / 2) •
          (yukawaFourierSymbol α₁ β₁ ξ • N₁ u v ξ) := by ext ξ; rw [hexp, congr_fun hfp₁ ξ]
    have hv_eq : (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((2 * ((n + 1 : ℕ) : ℝ)) / 2) • v ξ) =
        fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((2 * (n : ℝ) + 2) / 2) •
          (yukawaFourierSymbol α₂ β₂ ξ • N₂ u v ξ) := by ext ξ; rw [hexp, congr_fun hfp₂ ξ]
    rw [hu_eq, hv_eq]; exact ⟨hstep1, hstep2⟩

/-- Full $H^{\infty, p}(\mu; F)$ Bessel–Sobolev regularity bootstrap for the first component $u$
of a coupled Yukawa fixed-point solution $(u, v)$. -/
theorem memLp_fst_of_coupled_yukawa {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) {p : ℝ≥0∞}
    {u v : E → F} {N₁ N₂ : (E → F) → (E → F) → E → F}
    (hfp₁ : u = fun ξ ↦ yukawaFourierSymbol α₁ β₁ ξ • N₁ u v ξ)
    (hfp₂ : v = fun ξ ↦ yukawaFourierSymbol α₂ β₂ ξ • N₂ u v ξ)
    (hN₁ : ∀ s : ℝ, 0 ≤ s → MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • N₁ u v ξ) p μ)
    (hN₂ : ∀ s : ℝ, 0 ≤ s → MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • N₂ u v ξ) p μ)
    (hu₀ : MemLp u p μ) (hv₀ : MemLp v p μ) (s : ℝ) :
    MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ) p μ := by
  obtain ⟨n, hn⟩ := exists_nat_ge s
  exact memLp_one_add_norm_sq_rpow_mono (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (memLp_two_mul_nat_of_coupled_yukawa hα₁ hβ₁ hα₂ hβ₂ hfp₁ hfp₂ hN₁ hN₂ hu₀ hv₀ n).1

/-- Full $H^{\infty, p}(\mu; F)$ Bessel–Sobolev regularity bootstrap for the second component $v$
of a coupled Yukawa fixed-point solution $(u, v)$. -/
theorem memLp_snd_of_coupled_yukawa {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) {p : ℝ≥0∞}
    {u v : E → F} {N₁ N₂ : (E → F) → (E → F) → E → F}
    (hfp₁ : u = fun ξ ↦ yukawaFourierSymbol α₁ β₁ ξ • N₁ u v ξ)
    (hfp₂ : v = fun ξ ↦ yukawaFourierSymbol α₂ β₂ ξ • N₂ u v ξ)
    (hN₁ : ∀ s : ℝ, 0 ≤ s → MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • N₁ u v ξ) p μ)
    (hN₂ : ∀ s : ℝ, 0 ≤ s → MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • u ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ) p μ →
      MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • N₂ u v ξ) p μ)
    (hu₀ : MemLp u p μ) (hv₀ : MemLp v p μ) (s : ℝ) :
    MemLp (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ) p μ := by
  obtain ⟨n, hn⟩ := exists_nat_ge s
  exact memLp_one_add_norm_sq_rpow_mono (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (memLp_two_mul_nat_of_coupled_yukawa hα₁ hβ₁ hα₂ hβ₂ hfp₁ hfp₂ hN₁ hN₂ hu₀ hv₀ n).2

end SobolevBootstrap

section SechSolitaryWaveProfiles

/-- Hyperbolic secant profile $\mathrm{sech}(b x) = (\cosh(b x))^{-1}$. -/
noncomputable def sechProfile (b x : ℝ) : ℝ := (Real.cosh (b * x))⁻¹

/-- Evaluation formula `sechProfile b x = (Real.cosh (b * x))⁻¹`. -/
@[simp, grind =] lemma sechProfile_apply (b x : ℝ) : sechProfile b x = (Real.cosh (b * x))⁻¹ := rfl

/-- Definitional equality for `sechProfile b` as a function on $\mathbb{R}$. -/
lemma sechProfile_def (b : ℝ) : sechProfile b = fun x ↦ (Real.cosh (b * x))⁻¹ := rfl

/-- Squared hyperbolic secant profile $\mathrm{sech}^2(b x) = (\cosh(b x))^{-2}$. -/
noncomputable def sechSqProfile (b x : ℝ) : ℝ := (Real.cosh (b * x))⁻¹ ^ 2

/-- Evaluation formula `sechSqProfile b x = (Real.cosh (b * x))⁻¹ ^ 2`. -/
@[simp, grind =] lemma sechSqProfile_apply (b x : ℝ) :
    sechSqProfile b x = (Real.cosh (b * x))⁻¹ ^ 2 := rfl

/-- Definitional equality for `sechSqProfile b` as a function on $\mathbb{R}$. -/
lemma sechSqProfile_def (b : ℝ) : sechSqProfile b = fun x ↦ (Real.cosh (b * x))⁻¹ ^ 2 := rfl

/-- Strict positivity of `sechProfile b x` for all $b, x \in \mathbb{R}$. -/
lemma sechProfile_pos (b x : ℝ) : 0 < sechProfile b x := inv_pos.mpr (Real.cosh_pos (b * x))

/-- `sechProfile b` belongs to the even nonincreasing cone $K_0$ for any $b \ge 0$. -/
theorem isEvenNonincreasingConeFun_sechProfile {b : ℝ} (hb : 0 ≤ b) :
    IsEvenNonincreasingConeFun (sechProfile b) := by
  refine ⟨(Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
    fun x ↦ (Real.cosh_pos (b * x)).ne', fun x ↦ (sechProfile_pos b x).le,
    fun x ↦ by simp [sechProfile, mul_neg, Real.cosh_neg], fun x hx y _ hxy ↦ ?_⟩
  simp only [sechProfile_apply]
  refine inv_anti₀ (Real.cosh_pos (b * x)) ?_
  rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hb hx),
    abs_of_nonneg (mul_nonneg hb (le_trans hx hxy))]
  exact mul_le_mul_of_nonneg_left hxy hb

/-- `sechSqProfile b` belongs to the even nonincreasing cone $K_0$ for $b \ge 0$. -/
theorem isEvenNonincreasingConeFun_sechSqProfile {b : ℝ} (hb : 0 ≤ b) :
    IsEvenNonincreasingConeFun (sechSqProfile b) := (isEvenNonincreasingConeFun_sechProfile hb).sq

/-- First derivative of `sechProfile b` at $x$:
$\frac{d}{dx} \mathrm{sech}(b x) = -b \sinh(b x) \mathrm{sech}^2(b x)$. -/
lemma hasDerivAt_sechProfile (b x : ℝ) :
    HasDerivAt (sechProfile b) (-b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 2) x := by
  have h1 : HasDerivAt (fun t ↦ b * t) b x := by simpa using (hasDerivAt_id x).const_mul b
  have h3 := h1.cosh.inv (Real.cosh_pos (b * x)).ne'
  rwa [show -(Real.sinh (b * x) * b) / Real.cosh (b * x) ^ 2 =
    -b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 2 by rw [div_eq_mul_inv, inv_pow]; ring] at h3

/-- Closed-form derivative `deriv (sechProfile b) x = -b * sinh(b x) * (cosh(b x))⁻¹ ^ 2`. -/
lemma deriv_sechProfile (b x : ℝ) :
    deriv (sechProfile b) x = -b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 2 :=
  (hasDerivAt_sechProfile b x).deriv

/-- First derivative of `sechSqProfile b` at $x$:
$\frac{d}{dx} \mathrm{sech}^2(b x) = -2 b \sinh(b x) \mathrm{sech}^3(b x)$. -/
lemma hasDerivAt_sechSqProfile (b x : ℝ) :
    HasDerivAt (sechSqProfile b) (-2 * b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 3) x := by
  have h : HasDerivAt (sechSqProfile b) ((2 : ℕ) * sechProfile b x ^ (2 - 1) *
      (-b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 2)) x := (hasDerivAt_sechProfile b x).pow 2
  rwa [show (2 : ℕ) * sechProfile b x ^ (2 - 1) *
        (-b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 2) =
      -2 * b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 3 by dsimp [sechProfile]; ring] at h

/-- Closed-form derivative `deriv (sechSqProfile b) x = -2 * b * sinh(b x) * (cosh(b x))⁻¹ ^ 3`. -/
lemma deriv_sechSqProfile (b x : ℝ) :
    deriv (sechSqProfile b) x = -2 * b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 3 :=
  (hasDerivAt_sechSqProfile b x).deriv

private lemma hasDerivAt_deriv_sechProfile (b x : ℝ) :
    HasDerivAt (fun t ↦ -b * Real.sinh (b * t) * (Real.cosh (b * t))⁻¹ ^ 2)
      (b ^ 2 * sechProfile b x - 2 * b ^ 2 * sechProfile b x ^ 3) x := by
  have hsinh : HasDerivAt (fun t ↦ -b * Real.sinh (b * t)) (-b * (Real.cosh (b * x) * b)) x :=
    (((hasDerivAt_id x).const_mul b).congr_deriv (mul_one b)).sinh.const_mul (-b)
  have hsech2 : HasDerivAt (fun t ↦ (Real.cosh (b * t))⁻¹ ^ 2)
      ((2 : ℕ) * (Real.cosh (b * x))⁻¹ ^ (2 - 1) *
        (-b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 2)) x :=
    (hasDerivAt_sechProfile b x).pow 2
  have hmul := hsinh.mul hsech2
  have hc : Real.cosh (b * x) ≠ 0 := (Real.cosh_pos (b * x)).ne'
  have hid := Real.cosh_sq_sub_sinh_sq (b * x)
  have heq : -b * (Real.cosh (b * x) * b) * (Real.cosh (b * x))⁻¹ ^ 2 +
      -b * Real.sinh (b * x) * ((2 : ℕ) * (Real.cosh (b * x))⁻¹ ^ (2 - 1) *
          (-b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 2)) =
      b ^ 2 * sechProfile b x - 2 * b ^ 2 * sechProfile b x ^ 3 := by
    dsimp [sechProfile]; field_simp [hc]; linear_combination -2 * b ^ 2 * hid
  rwa [heq] at hmul

/-- Second derivative identity for `sechProfile b`:
$\frac{d^2}{dx^2} \mathrm{sech}(b x) = b^2 \mathrm{sech}(b x) - 2 b^2 \mathrm{sech}^3(b x)$. -/
theorem deriv_deriv_sechProfile (b x : ℝ) : deriv (deriv (sechProfile b)) x =
      b ^ 2 * sechProfile b x - 2 * b ^ 2 * sechProfile b x ^ 3 := by
  rw [funext (deriv_sechProfile b)]; exact (hasDerivAt_deriv_sechProfile b x).deriv

private lemma hasDerivAt_deriv_sechSqProfile (b x : ℝ) :
    HasDerivAt (fun t ↦ -2 * b * Real.sinh (b * t) * (Real.cosh (b * t))⁻¹ ^ 3)
      (4 * b ^ 2 * sechSqProfile b x - 6 * b ^ 2 * sechSqProfile b x ^ 2) x := by
  rw [show (fun t ↦ -2 * b * Real.sinh (b * t) * (Real.cosh (b * t))⁻¹ ^ 3) =
      fun t ↦ (2 * sechProfile b t) * (-b * Real.sinh (b * t) * (Real.cosh (b * t))⁻¹ ^ 2) by
    ext t; dsimp [sechProfile]; ring]
  have hmul := ((hasDerivAt_sechProfile b x).const_mul 2).mul (hasDerivAt_deriv_sechProfile b x)
  have hc : Real.cosh (b * x) ≠ 0 := (Real.cosh_pos (b * x)).ne'
  have hid := Real.cosh_sq_sub_sinh_sq (b * x)
  have heq : 2 * (-b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 2) *
        (-b * Real.sinh (b * x) * (Real.cosh (b * x))⁻¹ ^ 2) +
      2 * sechProfile b x * (b ^ 2 * sechProfile b x - 2 * b ^ 2 * sechProfile b x ^ 3) =
      4 * b ^ 2 * sechSqProfile b x - 6 * b ^ 2 * sechSqProfile b x ^ 2 := by
    dsimp [sechProfile, sechSqProfile]; field_simp [hc]; linear_combination -2 * b ^ 2 * hid
  rwa [heq] at hmul

/-- Second derivative identity for `sechSqProfile b`:
$\frac{d^2}{dx^2} \mathrm{sech}^2(b x) = 4 b^2 \mathrm{sech}^2(b x) -
6 b^2 (\mathrm{sech}^2(b x))^2$. -/
theorem deriv_deriv_sechSqProfile (b x : ℝ) : deriv (deriv (sechSqProfile b)) x =
      4 * b ^ 2 * sechSqProfile b x - 6 * b ^ 2 * sechSqProfile b x ^ 2 := by
  rw [funext (deriv_sechSqProfile b)]; exact (hasDerivAt_deriv_sechSqProfile b x).deriv

/-- First travelling-wave ordinary differential equation for the coupled
$\mathrm{sech}^2 / \mathrm{sech}$ ansatz $u(\xi) = A_1 \mathrm{sech}^2(b \xi)$,
$v(\xi) = A_2 \mathrm{sech}(b \xi)$. -/
theorem sechSq_sech_solitary_wave_ode_fst {α cs auu avv b A₁ A₂ : ℝ}
    (hc1 : 4 * A₁ * b ^ 2 * cs ^ 2 + (α ^ 2 - cs ^ 2) * A₁ + avv * A₂ ^ 2 = 0)
    (hc2 : A₁ * auu - 6 * b ^ 2 * cs ^ 2 = 0) (ξ : ℝ) :
    (cs ^ 2 - α ^ 2) * (A₁ * sechSqProfile b ξ) -
        cs ^ 2 * deriv (deriv (fun x ↦ A₁ * sechSqProfile b x)) ξ =
      auu * (A₁ * sechSqProfile b ξ) ^ 2 + avv * (A₂ * sechProfile b ξ) ^ 2 := by
  have hd1 : deriv (fun x ↦ A₁ * sechSqProfile b x) = fun x ↦ A₁ * deriv (sechSqProfile b) x :=
    funext fun _ ↦ deriv_const_mul_field A₁
  rw [hd1, deriv_const_mul_field A₁, deriv_deriv_sechSqProfile b ξ]
  have hrel : sechProfile b ξ ^ 2 = sechSqProfile b ξ := rfl
  exact sub_eq_zero.mp <| by
    rw [← hrel]; linear_combination -sechProfile b ξ ^ 2 * hc1 - A₁ * sechProfile b ξ ^ 4 * hc2

/-- Second travelling-wave ordinary differential equation for the coupled
$\mathrm{sech}^2 / \mathrm{sech}$ ansatz $u(\xi) = A_1 \mathrm{sech}^2(b \xi)$,
$v(\xi) = A_2 \mathrm{sech}(b \xi)$. -/
theorem sechSq_sech_solitary_wave_ode_snd {cs buv b A₁ A₂ : ℝ}
    (hc3 : (1 - cs ^ 2) * b ^ 2 - 1 = 0)
    (hc4 : buv * A₁ - (1 - cs ^ 2) * b ^ 2 = 0) (ξ : ℝ) :
    A₂ * sechProfile b ξ - (1 - cs ^ 2) * deriv (deriv (fun x ↦ A₂ * sechProfile b x)) ξ =
      2 * buv * (A₁ * sechSqProfile b ξ) * (A₂ * sechProfile b ξ) := by
  have hd1 : deriv (fun x ↦ A₂ * sechProfile b x) = fun x ↦ A₂ * deriv (sechProfile b) x :=
    funext fun _ ↦ deriv_const_mul_field A₂
  rw [hd1, deriv_const_mul_field A₂, deriv_deriv_sechProfile b ξ]
  have hrel : sechProfile b ξ ^ 2 = sechSqProfile b ξ := rfl
  exact sub_eq_zero.mp <| by
    rw [← hrel]
    linear_combination -A₂ * sechProfile b ξ * hc3 - 2 * A₂ * sechProfile b ξ ^ 3 * hc4

end SechSolitaryWaveProfiles
