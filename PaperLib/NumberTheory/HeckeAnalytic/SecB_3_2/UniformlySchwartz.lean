module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Complex.VerticalStrip.Basic

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Uniformly Schwartz Holomorphic Functions on Vertical Strips

This module defines and develops the space of holomorphic functions on an open vertical strip
`Complex.HadamardThreeLines.verticalStrip a b = {s : ℂ | a < s.re ∧ s.re < b}` whose complex
iterated derivatives decay faster than any power of `1 + |s.im|`, uniformly on every compactly
contained closed substrip `Complex.HadamardThreeLines.verticalClosedStrip c d` (`a < c`, `d < b`).

Using Cauchy's integral formula for derivatives on discs of uniform radius inside a slightly wider
closed substrip, uniform rapid decay of `Φ` alone implies uniform rapid decay of all complex
iterated derivatives `iteratedDeriv m Φ` (`Complex.isUniformlySchwartzOnStrip_of_decay`). This
yields closure under algebraic operations, polynomial multiplication, and complex differentiation,
together with an equivalence with uniform `SchwartzMap` seminorm bounds along vertical lines
`x ↦ Φ (σ + x I)` and concrete Gaussian witnesses `s ↦ exp (α * s ^ 2)` (`0 < α`).

## Main declarations

* `Complex.IsUniformlySchwartzOnStrip`: holomorphic rapid decay of all complex iterated derivatives
  on compactly contained closed vertical substrips.
* `Complex.isUniformlySchwartzOnStrip_iff`: unfolding characterization of
  `Complex.IsUniformlySchwartzOnStrip`.
* `Complex.IsUniformlySchwartzOnStrip.differentiableOn`,
  `Complex.IsUniformlySchwartzOnStrip.analyticOnNhd`,
  `Complex.IsUniformlySchwartzOnStrip.analyticAt`,
  `Complex.IsUniformlySchwartzOnStrip.exists_bound_deriv`,
  `Complex.IsUniformlySchwartzOnStrip.exists_bound`,
  `Complex.IsUniformlySchwartzOnStrip.exists_bound_of_rpow`,
  `Complex.IsUniformlySchwartzOnStrip.mono`,
  `Complex.IsUniformlySchwartzOnStrip.congr`: projection, real-power decay, monotonicity, and
  congruence lemmas.
* `Complex.isUniformlySchwartzOnStrip_of_decay`: Cauchy-estimate criterion upgrading `m = 0`
  vertical rapid decay of a holomorphic function to all derivatives.
* `Complex.isUniformlySchwartzOnStrip_zero`, `Complex.IsUniformlySchwartzOnStrip.neg`,
  `Complex.IsUniformlySchwartzOnStrip.add`, `Complex.IsUniformlySchwartzOnStrip.sub`,
  `Complex.IsUniformlySchwartzOnStrip.const_mul`, `Complex.IsUniformlySchwartzOnStrip.mul`,
  `Complex.IsUniformlySchwartzOnStrip.id_mul`,
  `Complex.IsUniformlySchwartzOnStrip.polynomial_mul`,
  `Complex.IsUniformlySchwartzOnStrip.deriv`,
  `Complex.IsUniformlySchwartzOnStrip.iteratedDeriv`: algebraic and differential closure.
* `Complex.IsUniformlySchwartzOnStrip.schwartzSlice`,
  `Complex.IsUniformlySchwartzOnStrip.schwartzSlice_apply`,
  `Complex.IsUniformlySchwartzOnStrip.seminorm_schwartzSlice_le`,
  `Complex.isUniformlySchwartzOnStrip_iff_schwartzSlice`: vertical-line `𝓢(ℝ, ℂ)` slices and
  characterization via uniform Schwartz seminorm bounds.
* `Complex.isUniformlySchwartzOnStrip_cexp_mul_sq`,
  `Complex.isUniformlySchwartzOnStrip_cexp_sq`,
  `Complex.isUniformlySchwartzOnStrip_polynomial_mul_cexp_sq`,
  `Complex.not_isUniformlySchwartzOnStrip_const_one`: concrete Gaussian and polynomial-Gaussian
  families on vertical strips and non-membership of nonzero constants on nonempty strips.
-/

public section

open scoped ContDiff Nat SchwartzMap

namespace Complex

/-! ### Core definition and projections -/

/-- A function `Φ : ℂ → ℂ` is *uniformly Schwartz* on the open vertical strip
`verticalStrip a b = {s : ℂ | a < s.re ∧ s.re < b}` if it is complex differentiable on
`verticalStrip a b` and every complex iterated derivative `iteratedDeriv m Φ` decays faster than
any power of `1 + |s.im|`, uniformly on every compactly contained closed substrip
`verticalClosedStrip c d` (`a < c`, `d < b`). -/
def IsUniformlySchwartzOnStrip (Φ : ℂ → ℂ) (a b : ℝ) : Prop :=
  DifferentiableOn ℂ Φ (HadamardThreeLines.verticalStrip a b) ∧
    ∀ c d : ℝ, a < c → d < b → ∀ N m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d,
        (1 + |s.im|) ^ N * ‖iteratedDeriv m Φ s‖ ≤ C

theorem isUniformlySchwartzOnStrip_iff {Φ : ℂ → ℂ} {a b : ℝ} :
    IsUniformlySchwartzOnStrip Φ a b ↔
      DifferentiableOn ℂ Φ (HadamardThreeLines.verticalStrip a b) ∧
        ∀ c d : ℝ, a < c → d < b → ∀ N m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d,
            (1 + |s.im|) ^ N * ‖iteratedDeriv m Φ s‖ ≤ C :=
  Iff.rfl

private lemma mem_verticalStrip_of_mem_verticalClosedStrip {a b c d : ℝ}
    (hc : a < c) (hd : d < b) {s : ℂ} (hs : s ∈ HadamardThreeLines.verticalClosedStrip c d) :
    s ∈ HadamardThreeLines.verticalStrip a b :=
  ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩

/-- A function that is uniformly Schwartz on `verticalStrip a b` is complex differentiable on
`verticalStrip a b`. -/
theorem IsUniformlySchwartzOnStrip.differentiableOn {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) :
    DifferentiableOn ℂ Φ (HadamardThreeLines.verticalStrip a b) :=
  hΦ.1

/-- A function that is uniformly Schwartz on `verticalStrip a b` is complex analytic on a
neighborhood of every point of `verticalStrip a b`. -/
theorem IsUniformlySchwartzOnStrip.analyticOnNhd {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) :
    AnalyticOnNhd ℂ Φ (HadamardThreeLines.verticalStrip a b) :=
  hΦ.differentiableOn.analyticOnNhd (TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b)

/-- A function that is uniformly Schwartz on `verticalStrip a b` is complex analytic at every
point of `verticalStrip a b`. -/
theorem IsUniformlySchwartzOnStrip.analyticAt {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) {s : ℂ}
    (hs : s ∈ HadamardThreeLines.verticalStrip a b) :
    AnalyticAt ℂ Φ s :=
  hΦ.analyticOnNhd s hs

/-- Uniform rapid-decay estimate for the `m`-th complex derivative on any compactly contained
closed substrip `verticalClosedStrip c d` (`a < c`, `d < b`). -/
theorem IsUniformlySchwartzOnStrip.exists_bound_deriv {Φ : ℂ → ℂ} {a b c d : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (hc : a < c) (hd : d < b) (N m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d,
      (1 + |s.im|) ^ N * ‖iteratedDeriv m Φ s‖ ≤ C :=
  hΦ.2 c d hc hd N m

/-- Uniform rapid-decay estimate (`m = 0`) for `Φ` on any compactly contained closed substrip
`verticalClosedStrip c d` (`a < c`, `d < b`). -/
theorem IsUniformlySchwartzOnStrip.exists_bound {Φ : ℂ → ℂ} {a b c d : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (hc : a < c) (hd : d < b) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d,
      (1 + |s.im|) ^ N * ‖Φ s‖ ≤ C := by
  simpa only [iteratedDeriv_zero] using hΦ.exists_bound_deriv hc hd N 0

/-- Uniform rapid-decay estimate with an arbitrary real exponent `A : ℝ` on any compactly
contained closed substrip `verticalClosedStrip c d` (`a < c`, `d < b`). -/
theorem IsUniformlySchwartzOnStrip.exists_bound_of_rpow {Φ : ℂ → ℂ} {a b c d : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (hc : a < c) (hd : d < b) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d,
      (1 + |s.im|) ^ A * ‖Φ s‖ ≤ C := by
  obtain ⟨C, hC₀, hC⟩ := hΦ.exists_bound hc hd ⌈A⌉₊
  refine ⟨C, hC₀, fun s hs ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hrpow : (1 + |s.im|) ^ A ≤ (1 + |s.im|) ^ (⌈A⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil A)
  exact (mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)).trans (hC s hs)

/-- Restricting a uniformly Schwartz function to a narrower vertical strip preserves the
uniformly Schwartz property. -/
theorem IsUniformlySchwartzOnStrip.mono {Φ : ℂ → ℂ} {a b a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (hΦ : IsUniformlySchwartzOnStrip Φ a b) :
    IsUniformlySchwartzOnStrip Φ a' b' := by
  refine ⟨hΦ.differentiableOn.mono fun s hs ↦
      ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩, ?_⟩
  intro c d hc hd N m
  exact hΦ.exists_bound_deriv (lt_of_le_of_lt ha hc) (lt_of_lt_of_le hd hb) N m

/-- If `Φ` and `Ψ` agree on the open strip `verticalStrip a b`, then `IsUniformlySchwartzOnStrip`
transfers from `Φ` to `Ψ`. -/
theorem IsUniformlySchwartzOnStrip.congr {Φ Ψ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b)
    (h : Set.EqOn Φ Ψ (HadamardThreeLines.verticalStrip a b)) :
    IsUniformlySchwartzOnStrip Ψ a b := by
  have hopen := TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b
  refine ⟨hΦ.differentiableOn.congr fun s hs ↦ (h hs).symm, ?_⟩
  intro c d hc hd N m
  obtain ⟨C, hC₀, hC⟩ := hΦ.exists_bound_deriv hc hd N m
  have hderiv := h.iteratedDeriv_of_isOpen hopen m
  refine ⟨C, hC₀, fun s hs ↦ ?_⟩
  rw [← hderiv (mem_verticalStrip_of_mem_verticalClosedStrip hc hd hs)]
  exact hC s hs

/-! ### Cauchy estimate characterization -/

/-- **Cauchy derivative-decay criterion on vertical strips**: if `Φ` is holomorphic on
`verticalStrip a b` and `Φ` itself decays faster than every polynomial in `1 + |s.im|` uniformly
on compactly contained closed substrips, then all complex iterated derivatives of `Φ` satisfy the
same uniform rapid-decay bounds. -/
theorem isUniformlySchwartzOnStrip_of_decay {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (HadamardThreeLines.verticalStrip a b))
    (hdec : ∀ c d : ℝ, a < c → d < b → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ HadamardThreeLines.verticalClosedStrip c d, (1 + |s.im|) ^ N * ‖Φ s‖ ≤ C) :
    IsUniformlySchwartzOnStrip Φ a b := by
  refine ⟨hΦ, fun c d hc hd N m ↦ ?_⟩
  by_cases hcd : d < c
  · exact ⟨0, le_rfl, fun s hs ↦ False.elim (by linarith [hs.1, hs.2])⟩
  set δ : ℝ := min (c - a) (b - d) / 2
  have hδ : 0 < δ := by
    have hmin : 0 < min (c - a) (b - d) := lt_min (sub_pos.mpr hc) (sub_pos.mpr hd)
    positivity
  have hc' : a < c - δ := by
    have h1 : δ ≤ (c - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith
  have hd' : d + δ < b := by
    have h1 : δ ≤ (b - d) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := hdec (c - δ) (d + δ) hc' hd' N
  refine ⟨(m ! : ℝ) / δ ^ m * C₀ * (1 + δ) ^ N, by positivity, fun s hs ↦ ?_⟩
  have hball_sub_closed :
      Metric.closedBall s δ ⊆ HadamardThreeLines.verticalClosedStrip (c - δ) (d + δ) := by
    intro z hz
    have hnorm : ‖z - s‖ ≤ δ := by simpa only [Complex.dist_eq] using Metric.mem_closedBall.mp hz
    have hre : |z.re - s.re| ≤ δ := (abs_re_le_norm (z - s)).trans hnorm
    rw [abs_le] at hre
    exact ⟨by linarith [hs.1, hre.1], by linarith [hs.2, hre.2]⟩
  have hΦ_ball : DifferentiableOn ℂ Φ (Metric.closedBall s δ) :=
    hΦ.mono fun z hz ↦
      mem_verticalStrip_of_mem_verticalClosedStrip hc' hd' (hball_sub_closed hz)
  have hcauchy := hΦ_ball.circleIntegral_one_div_sub_center_pow_smul hδ m
  have h1s_pos : 0 < (1 + |s.im|) ^ N := by positivity
  have hsphere : ∀ z ∈ Metric.sphere s δ,
      ‖(1 / (z - s) ^ (m + 1)) • Φ z‖ ≤
        1 / δ ^ (m + 1) * ((1 + δ) ^ N * C₀ / (1 + |s.im|) ^ N) := by
    intro z hz
    have hznorm : ‖z - s‖ = δ := mem_sphere_iff_norm.mp hz
    have hz_strip : z ∈ HadamardThreeLines.verticalClosedStrip (c - δ) (d + δ) :=
      hball_sub_closed (Metric.sphere_subset_closedBall hz)
    have him : |z.im - s.im| ≤ δ := by
      simpa only [sub_im, hznorm] using abs_im_le_norm (z - s)
    rw [abs_le] at him
    have hsim_le : 1 + |s.im| ≤ (1 + δ) * (1 + |z.im|) := by
      have hzim_le : |s.im| ≤ |z.im| + δ := by
        rcases le_total 0 s.im with hs0 | hs0 <;> rcases le_total 0 z.im with hz0 | hz0 <;>
          simp only [abs_of_nonneg, abs_of_nonpos, *] <;> linarith [him.1, him.2]
      nlinarith [abs_nonneg z.im]
    have hpow_le : (1 + |s.im|) ^ N ≤ (1 + δ) ^ N * (1 + |z.im|) ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hsim_le N
    have hΦz : (1 + |s.im|) ^ N * ‖Φ z‖ ≤ (1 + δ) ^ N * C₀ :=
      calc (1 + |s.im|) ^ N * ‖Φ z‖
          ≤ (1 + δ) ^ N * (1 + |z.im|) ^ N * ‖Φ z‖ :=
            mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ = (1 + δ) ^ N * ((1 + |z.im|) ^ N * ‖Φ z‖) := by ring
        _ ≤ (1 + δ) ^ N * C₀ :=
            mul_le_mul_of_nonneg_left (hC₀ z hz_strip) (by positivity)
    have hΦz_div : ‖Φ z‖ ≤ (1 + δ) ^ N * C₀ / (1 + |s.im|) ^ N := by
      rwa [le_div_iff₀ h1s_pos, mul_comm]
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hznorm]
    exact mul_le_mul_of_nonneg_left hΦz_div (by positivity)
  have hint_bound := circleIntegral.norm_integral_le_of_norm_le_const hδ.le hsphere
  rw [hcauchy, smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_I, mul_one,
    Complex.norm_natCast] at hint_bound
  have hpi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hm_pos : (0 : ℝ) < m ! := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [← le_div_iff₀' h1s_pos]
  have hcancel :
      2 * Real.pi * δ * (1 / δ ^ (m + 1) * ((1 + δ) ^ N * C₀ / (1 + |s.im|) ^ N)) =
        2 * Real.pi / m ! * ((m ! : ℝ) / δ ^ m * C₀ * (1 + δ) ^ N / (1 + |s.im|) ^ N) := by
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hm_ne : (m ! : ℝ) ≠ 0 := hm_pos.ne'
    rw [pow_succ]
    field_simp
  rw [hcancel] at hint_bound
  exact le_of_mul_le_mul_left hint_bound (by positivity)

/-! ### Algebraic and differential closure -/

@[simp]
theorem isUniformlySchwartzOnStrip_zero (a b : ℝ) :
    IsUniformlySchwartzOnStrip 0 a b := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ _ _ ↦ ⟨0, le_rfl, fun s _ ↦ ?_⟩⟩
  have h0 : (0 : ℂ → ℂ) = fun _ ↦ 0 := rfl
  rw [h0, iteratedDeriv_const]
  simp

/-- Negation preserves `IsUniformlySchwartzOnStrip`. -/
theorem IsUniformlySchwartzOnStrip.neg {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) :
    IsUniformlySchwartzOnStrip (-Φ) a b := by
  refine isUniformlySchwartzOnStrip_of_decay hΦ.differentiableOn.neg fun c d hc hd N ↦ ?_
  obtain ⟨C, hC₀, hC⟩ := hΦ.exists_bound hc hd N
  exact ⟨C, hC₀, fun s hs ↦ by simpa only [Pi.neg_apply, norm_neg] using hC s hs⟩

/-- Pointwise addition preserves `IsUniformlySchwartzOnStrip`. -/
theorem IsUniformlySchwartzOnStrip.add {Φ Ψ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (hΨ : IsUniformlySchwartzOnStrip Ψ a b) :
    IsUniformlySchwartzOnStrip (Φ + Ψ) a b := by
  refine isUniformlySchwartzOnStrip_of_decay
    (hΦ.differentiableOn.add hΨ.differentiableOn) fun c d hc hd N ↦ ?_
  obtain ⟨C₁, hC₁₀, hC₁⟩ := hΦ.exists_bound hc hd N
  obtain ⟨C₂, hC₂₀, hC₂⟩ := hΨ.exists_bound hc hd N
  refine ⟨C₁ + C₂, add_nonneg hC₁₀ hC₂₀, fun s hs ↦ ?_⟩
  calc (1 + |s.im|) ^ N * ‖(Φ + Ψ) s‖
      ≤ (1 + |s.im|) ^ N * (‖Φ s‖ + ‖Ψ s‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1 + |s.im|) ^ N * ‖Φ s‖ + (1 + |s.im|) ^ N * ‖Ψ s‖ := mul_add _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ s hs) (hC₂ s hs)

/-- Pointwise subtraction preserves `IsUniformlySchwartzOnStrip`. -/
theorem IsUniformlySchwartzOnStrip.sub {Φ Ψ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (hΨ : IsUniformlySchwartzOnStrip Ψ a b) :
    IsUniformlySchwartzOnStrip (Φ - Ψ) a b := by
  simpa only [sub_eq_add_neg] using hΦ.add hΨ.neg

/-- Multiplication by a complex constant preserves `IsUniformlySchwartzOnStrip`. -/
theorem IsUniformlySchwartzOnStrip.const_mul {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (z : ℂ) :
    IsUniformlySchwartzOnStrip (fun s ↦ z * Φ s) a b := by
  refine isUniformlySchwartzOnStrip_of_decay
    (hΦ.differentiableOn.const_mul z) fun c d hc hd N ↦ ?_
  obtain ⟨C, hC₀, hC⟩ := hΦ.exists_bound hc hd N
  refine ⟨‖z‖ * C, mul_nonneg (norm_nonneg z) hC₀, fun s hs ↦ ?_⟩
  calc (1 + |s.im|) ^ N * ‖z * Φ s‖
      = ‖z‖ * ((1 + |s.im|) ^ N * ‖Φ s‖) := by rw [norm_mul]; ring
    _ ≤ ‖z‖ * C := mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg z)

/-- Pointwise multiplication preserves `IsUniformlySchwartzOnStrip`. -/
theorem IsUniformlySchwartzOnStrip.mul {Φ Ψ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (hΨ : IsUniformlySchwartzOnStrip Ψ a b) :
    IsUniformlySchwartzOnStrip (Φ * Ψ) a b := by
  refine isUniformlySchwartzOnStrip_of_decay
    (hΦ.differentiableOn.mul hΨ.differentiableOn) fun c d hc hd N ↦ ?_
  obtain ⟨C₁, hC₁₀, hC₁⟩ := hΦ.exists_bound hc hd N
  obtain ⟨C₂, hC₂₀, hC₂⟩ := hΨ.exists_bound hc hd 0
  refine ⟨C₁ * C₂, mul_nonneg hC₁₀ hC₂₀, fun s hs ↦ ?_⟩
  have hΨs : ‖Ψ s‖ ≤ C₂ := by simpa only [pow_zero, one_mul] using hC₂ s hs
  calc (1 + |s.im|) ^ N * ‖(Φ * Ψ) s‖
      = ((1 + |s.im|) ^ N * ‖Φ s‖) * ‖Ψ s‖ := by rw [Pi.mul_apply, norm_mul, mul_assoc]
    _ ≤ C₁ * C₂ := mul_le_mul (hC₁ s hs) hΨs (norm_nonneg _) hC₁₀

private lemma abs_re_le_max_of_mem_verticalClosedStrip {c d : ℝ} {s : ℂ}
    (hs : s ∈ HadamardThreeLines.verticalClosedStrip c d) :
    |s.re| ≤ max |c| |d| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hc : -max |c| |d| ≤ c := by
      linarith [le_max_left |c| |d|, neg_abs_le c]
    exact hc.trans hs.1
  · exact hs.2.trans ((le_abs_self d).trans (le_max_right |c| |d|))

/-- Multiplication by the coordinate function `s ↦ s` preserves `IsUniformlySchwartzOnStrip`. -/
theorem IsUniformlySchwartzOnStrip.id_mul {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) :
    IsUniformlySchwartzOnStrip (fun s ↦ s * Φ s) a b := by
  refine isUniformlySchwartzOnStrip_of_decay
    (differentiableOn_id.mul hΦ.differentiableOn) fun c d hc hd N ↦ ?_
  obtain ⟨C, hC₀, hC⟩ := hΦ.exists_bound hc hd (N + 1)
  set M : ℝ := max |c| |d| + 1
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨M * C, mul_nonneg hM_nonneg hC₀, fun s hs ↦ ?_⟩
  have hre : |s.re| ≤ max |c| |d| := abs_re_le_max_of_mem_verticalClosedStrip hs
  have hsnorm : ‖s‖ ≤ M * (1 + |s.im|) := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
    have h2 : |s.re| + |s.im| ≤ (max |c| |d| + 1) * (1 + |s.im|) := by
      have hmax : 0 ≤ max |c| |d| := le_trans (abs_nonneg c) (le_max_left _ _)
      nlinarith [abs_nonneg s.im]
    exact h1.trans h2
  calc (1 + |s.im|) ^ N * ‖s * Φ s‖
      = (1 + |s.im|) ^ N * (‖s‖ * ‖Φ s‖) := by rw [norm_mul]
    _ ≤ (1 + |s.im|) ^ N * (M * (1 + |s.im|) * ‖Φ s‖) := by
        gcongr
    _ = M * ((1 + |s.im|) ^ (N + 1) * ‖Φ s‖) := by rw [pow_succ]; ring
    _ ≤ M * C := mul_le_mul_of_nonneg_left (hC s hs) hM_nonneg

/-- Multiplication by any complex polynomial `s ↦ p.eval s` preserves
`IsUniformlySchwartzOnStrip`. -/
theorem IsUniformlySchwartzOnStrip.polynomial_mul {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (p : Polynomial ℂ) :
    IsUniformlySchwartzOnStrip (fun s ↦ p.eval s * Φ s) a b := by
  induction p using Polynomial.induction_on with
  | C z =>
    simpa only [Polynomial.eval_C] using hΦ.const_mul z
  | add p q hp hq =>
    have hadd := hp.add hq
    refine hadd.congr fun s _ ↦ ?_
    simp [Polynomial.eval_add, add_mul]
  | monomial n z ih =>
    have hmul := ih.id_mul
    refine hmul.congr fun s _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pow_succ]
    ring

/-- Complex differentiation preserves `IsUniformlySchwartzOnStrip`. -/
theorem IsUniformlySchwartzOnStrip.deriv {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) :
    IsUniformlySchwartzOnStrip (_root_.deriv Φ) a b := by
  refine isUniformlySchwartzOnStrip_of_decay
    (hΦ.differentiableOn.deriv (TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b))
    fun c d hc hd N ↦ ?_
  simpa only [iteratedDeriv_one] using hΦ.exists_bound_deriv hc hd N 1

/-- Every complex iterated derivative of a uniformly Schwartz function on `verticalStrip a b` is
again uniformly Schwartz on `verticalStrip a b`. -/
theorem IsUniformlySchwartzOnStrip.iteratedDeriv {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (k : ℕ) :
    IsUniformlySchwartzOnStrip (_root_.iteratedDeriv k Φ) a b := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hΦ
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-! ### Connection to `SchwartzMap ℝ ℂ` (`𝓢(ℝ, ℂ)`) -/

private lemma ofReal_add_mul_I_mem_verticalStrip {a b σ : ℝ} (hσ : σ ∈ Set.Ioo a b) (x : ℝ) :
    (σ : ℂ) + (x : ℂ) * I ∈ HadamardThreeLines.verticalStrip a b := by
  simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] using hσ

private lemma ofReal_add_mul_I_mem_verticalClosedStrip {c d σ : ℝ} (hσ : σ ∈ Set.Icc c d)
    (x : ℝ) :
    (σ : ℂ) + (x : ℂ) * I ∈ HadamardThreeLines.verticalClosedStrip c d := by
  simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] using hσ

private lemma deriv_slice_eq {g : ℂ → ℂ} {a b σ : ℝ}
    (hg : DifferentiableOn ℂ g (HadamardThreeLines.verticalStrip a b))
    (hσ : σ ∈ Set.Ioo a b) (x : ℝ) :
    _root_.deriv (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) x =
      I * _root_.deriv g ((σ : ℂ) + (x : ℂ) * I) := by
  have hz : (σ : ℂ) + (x : ℂ) * I ∈ HadamardThreeLines.verticalStrip a b :=
    ofReal_add_mul_I_mem_verticalStrip hσ x
  have hopen := TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b
  have hg_diff : DifferentiableAt ℂ g ((σ : ℂ) + (x : ℂ) * I) :=
    hg.differentiableAt (hopen.mem_nhds hz)
  have hlin : HasDerivAt (fun w : ℂ ↦ (σ : ℂ) + w * I) I (x : ℂ) := by
    have hid : HasDerivAt (fun w : ℂ ↦ w * I) (1 * I) (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).mul_const I
    rw [one_mul] at hid
    exact hid.const_add (σ : ℂ)
  have hcomp_complex :
      HasDerivAt (fun w : ℂ ↦ g ((σ : ℂ) + w * I))
        (_root_.deriv g ((σ : ℂ) + (x : ℂ) * I) * I) (x : ℂ) :=
    hg_diff.hasDerivAt.comp (x : ℂ) hlin
  rw [mul_comm]
  exact hcomp_complex.comp_ofReal.deriv

private lemma iteratedDeriv_slice_eq {g : ℂ → ℂ} {a b σ : ℝ}
    (hg : DifferentiableOn ℂ g (HadamardThreeLines.verticalStrip a b))
    (hσ : σ ∈ Set.Ioo a b) (m : ℕ) (x : ℝ) :
    _root_.iteratedDeriv m (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) x =
      I ^ m * _root_.iteratedDeriv m g ((σ : ℂ) + (x : ℂ) * I) := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have hfun : _root_.deriv (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ I * _root_.deriv g ((σ : ℂ) + (y : ℂ) * I) :=
      funext (deriv_slice_eq hg hσ)
    have hg' : DifferentiableOn ℂ (_root_.deriv g) (HadamardThreeLines.verticalStrip a b) :=
      hg.deriv (TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip a b)
    rw [iteratedDeriv_succ', hfun, iteratedDeriv_const_mul_field, ih hg', ← iteratedDeriv_succ',
      pow_succ', mul_assoc]

private lemma norm_iteratedDeriv_slice_eq {g : ℂ → ℂ} {a b σ : ℝ}
    (hg : DifferentiableOn ℂ g (HadamardThreeLines.verticalStrip a b))
    (hσ : σ ∈ Set.Ioo a b) (m : ℕ) (x : ℝ) :
    ‖_root_.iteratedDeriv m (fun y : ℝ ↦ g ((σ : ℂ) + (y : ℂ) * I)) x‖ =
      ‖_root_.iteratedDeriv m g ((σ : ℂ) + (x : ℂ) * I)‖ := by
  rw [iteratedDeriv_slice_eq hg hσ m x, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]

/-- The vertical-line slice `x ↦ Φ (σ + x I)` of a uniformly Schwartz function `Φ` on
`verticalStrip a b` at any abscissa `σ ∈ Ioo a b`, bundled as an element of `𝓢(ℝ, ℂ)`. -/
@[expose] noncomputable def IsUniformlySchwartzOnStrip.schwartzSlice {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (σ : ℝ) (hσ : σ ∈ Set.Ioo a b) : 𝓢(ℝ, ℂ) where
  toFun x := Φ ((σ : ℂ) + (x : ℂ) * I)
  smooth' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hz := ofReal_add_mul_I_mem_verticalStrip hσ x
    have hΦ_smooth : ContDiffAt ℝ ∞ Φ ((σ : ℂ) + (x : ℂ) * I) :=
      ((hΦ.analyticAt hz).contDiffAt (n := ∞)).restrict_scalars ℝ
    have hγ_smooth : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) x :=
      (ContDiff.add contDiff_const (ofRealCLM.contDiff.mul contDiff_const)).contDiffAt
    exact hΦ_smooth.comp x hγ_smooth
  decay' k n := by
    obtain ⟨C, _, hC⟩ := hΦ.exists_bound_deriv hσ.1 hσ.2 k n
    refine ⟨C, fun x ↦ ?_⟩
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      norm_iteratedDeriv_slice_eq hΦ.differentiableOn hσ n x]
    have hpow : |x| ^ k ≤ (1 + |x|) ^ k :=
      pow_le_pow_left₀ (abs_nonneg x) (by linarith) k
    have hz : (σ : ℂ) + (x : ℂ) * I ∈ HadamardThreeLines.verticalClosedStrip σ σ :=
      ofReal_add_mul_I_mem_verticalClosedStrip ⟨le_rfl, le_rfl⟩ x
    have him : ((σ : ℂ) + (x : ℂ) * I).im = x := by simp
    calc |x| ^ k * ‖_root_.iteratedDeriv n Φ ((σ : ℂ) + (x : ℂ) * I)‖
        ≤ (1 + |((σ : ℂ) + (x : ℂ) * I).im|) ^ k *
            ‖_root_.iteratedDeriv n Φ ((σ : ℂ) + (x : ℂ) * I)‖ := by
          rw [him]
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ C := hC _ hz

@[simp]
theorem IsUniformlySchwartzOnStrip.schwartzSlice_apply {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (σ : ℝ) (hσ : σ ∈ Set.Ioo a b) (x : ℝ) :
    hΦ.schwartzSlice σ hσ x = Φ ((σ : ℂ) + (x : ℂ) * I) :=
  rfl

/-- On any compact subinterval `Icc c d ⊂ Ioo a b`, the `(N, m)`-th Schwartz seminorm of the
vertical slice `hΦ.schwartzSlice σ` is uniformly bounded. -/
theorem IsUniformlySchwartzOnStrip.seminorm_schwartzSlice_le {Φ : ℂ → ℂ} {a b c d : ℝ}
    (hΦ : IsUniformlySchwartzOnStrip Φ a b) (hc : a < c) (hd : d < b) (N m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (hσ : σ ∈ Set.Icc c d),
      SchwartzMap.seminorm ℂ N m
        (hΦ.schwartzSlice σ ⟨lt_of_lt_of_le hc hσ.1, lt_of_le_of_lt hσ.2 hd⟩) ≤ C := by
  obtain ⟨C, hC₀, hC⟩ := hΦ.exists_bound_deriv hc hd N m
  refine ⟨C, hC₀, fun σ hσ ↦ ?_⟩
  set hσ' : σ ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hc hσ.1, lt_of_le_of_lt hσ.2 hd⟩
  refine SchwartzMap.seminorm_le_bound' ℂ N m (hΦ.schwartzSlice σ hσ') hC₀ fun x ↦ ?_
  have hcoe : (hΦ.schwartzSlice σ hσ' : ℝ → ℂ) = fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) := rfl
  rw [hcoe, norm_iteratedDeriv_slice_eq hΦ.differentiableOn hσ' m x]
  have hpow : |x| ^ N ≤ (1 + |x|) ^ N :=
    pow_le_pow_left₀ (abs_nonneg x) (by linarith) N
  have hz : (σ : ℂ) + (x : ℂ) * I ∈ HadamardThreeLines.verticalClosedStrip c d :=
    ofReal_add_mul_I_mem_verticalClosedStrip hσ x
  have him : ((σ : ℂ) + (x : ℂ) * I).im = x := by simp
  calc |x| ^ N * ‖_root_.iteratedDeriv m Φ ((σ : ℂ) + (x : ℂ) * I)‖
      ≤ (1 + |((σ : ℂ) + (x : ℂ) * I).im|) ^ N *
          ‖_root_.iteratedDeriv m Φ ((σ : ℂ) + (x : ℂ) * I)‖ := by
        rw [him]
        exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ C := hC _ hz

/-- A function `Φ : ℂ → ℂ` is uniformly Schwartz on `verticalStrip a b` if and only if it is
complex differentiable on `verticalStrip a b` and its vertical slices `x ↦ Φ (σ + x I)` for
`σ ∈ Ioo a b` lift to `𝓢(ℝ, ℂ)` with Schwartz seminorms uniformly bounded on every compact
subinterval `Icc c d ⊂ Ioo a b`. -/
theorem isUniformlySchwartzOnStrip_iff_schwartzSlice {Φ : ℂ → ℂ} {a b : ℝ} :
    IsUniformlySchwartzOnStrip Φ a b ↔
      DifferentiableOn ℂ Φ (HadamardThreeLines.verticalStrip a b) ∧
        ∃ F : ∀ σ ∈ Set.Ioo a b, 𝓢(ℝ, ℂ),
          (∀ (σ : ℝ) (hσ : σ ∈ Set.Ioo a b) (x : ℝ),
            F σ hσ x = Φ ((σ : ℂ) + (x : ℂ) * I)) ∧
          ∀ (c d : ℝ) (hc : a < c) (hd : d < b) (N m : ℕ), ∃ C : ℝ, 0 ≤ C ∧
            ∀ (σ : ℝ) (hσ : σ ∈ Set.Icc c d),
              SchwartzMap.seminorm ℂ N m
                (F σ ⟨lt_of_lt_of_le hc hσ.1, lt_of_le_of_lt hσ.2 hd⟩) ≤ C := by
  refine ⟨fun hΦ ↦ ⟨hΦ.differentiableOn, hΦ.schwartzSlice, hΦ.schwartzSlice_apply,
      fun _ _ hc hd N m ↦ hΦ.seminorm_schwartzSlice_le hc hd N m⟩, ?_⟩
  rintro ⟨hdiff, F, hF_eq, hF_bound⟩
  refine isUniformlySchwartzOnStrip_of_decay hdiff fun c d hc hd N ↦ ?_
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := hF_bound c d hc hd 0 0
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := hF_bound c d hc hd N 0
  refine ⟨2 ^ N * (C₀ + C₁), by positivity, fun s hs ↦ ?_⟩
  have hσ_Icc : s.re ∈ Set.Icc c d := hs
  have hσ_Ioo : s.re ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩
  have hs_eq : Φ s = F s.re hσ_Ioo s.im := by
    rw [hF_eq, re_add_im]
  have hpow : (1 + |s.im|) ^ N ≤ 2 ^ N * (1 + |s.im| ^ N) := by
    rcases le_total |s.im| 1 with him | him
    · have h1 : (1 + |s.im|) ^ N ≤ 2 ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith) N
      have h2 : (1 : ℝ) ≤ 1 + |s.im| ^ N := by linarith [pow_nonneg (abs_nonneg s.im) N]
      exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
    · have h1 : (1 + |s.im|) ^ N ≤ (2 * |s.im|) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith) N
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hnorm0 : ‖F s.re hσ_Ioo s.im‖ ≤ C₀ :=
    (SchwartzMap.norm_le_seminorm ℂ (F s.re hσ_Ioo) s.im).trans (hC₀ s.re hσ_Icc)
  have hnormN : |s.im| ^ N * ‖F s.re hσ_Ioo s.im‖ ≤ C₁ := by
    have h := SchwartzMap.norm_pow_mul_le_seminorm ℂ (F s.re hσ_Ioo) N s.im
    rw [Real.norm_eq_abs] at h
    exact h.trans (hC₁ s.re hσ_Icc)
  rw [hs_eq]
  calc (1 + |s.im|) ^ N * ‖F s.re hσ_Ioo s.im‖
      ≤ 2 ^ N * (1 + |s.im| ^ N) * ‖F s.re hσ_Ioo s.im‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ N * (‖F s.re hσ_Ioo s.im‖ + |s.im| ^ N * ‖F s.re hσ_Ioo s.im‖) := by ring
    _ ≤ 2 ^ N * (C₀ + C₁) :=
        mul_le_mul_of_nonneg_left (add_le_add hnorm0 hnormN) (by positivity)

/-! ### Concrete Gaussian and polynomial-Gaussian families -/

/-- For any `0 < α` and `a, b : ℝ`, the holomorphic Gaussian `s ↦ Complex.exp (α * s ^ 2)` is
uniformly Schwartz on `verticalStrip a b`. -/
theorem isUniformlySchwartzOnStrip_cexp_mul_sq {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    IsUniformlySchwartzOnStrip (fun s : ℂ ↦ Complex.exp (α * s ^ 2)) a b := by
  have hdiff : Differentiable ℂ (fun s : ℂ ↦ Complex.exp (α * s ^ 2)) := by fun_prop
  refine isUniformlySchwartzOnStrip_of_decay hdiff.differentiableOn fun c d _ _ N ↦ ?_
  set M : ℝ := max |c| |d|
  refine ⟨Real.exp (α * M ^ 2) * ((N ! : ℝ) / (α / 2) ^ N * Real.exp α), by positivity,
      fun s hs ↦ ?_⟩
  have hre_abs : |s.re| ≤ M := abs_re_le_max_of_mem_verticalClosedStrip hs
  have hre_sq : s.re ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs s.re]
    exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
  have hexp_re : Real.exp (α * s.re ^ 2) ≤ Real.exp (α * M ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre_sq hα.le)
  have hnorm_exp :
      ‖Complex.exp ((α : ℂ) * s ^ 2)‖ =
        Real.exp (α * s.re ^ 2) * Real.exp (-α * |s.im| ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [sq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [abs_mul_abs_self]
    ring
  have hgauss := TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hα N (r := |s.im|)
  calc (1 + |s.im|) ^ N * ‖Complex.exp ((α : ℂ) * s ^ 2)‖
      = Real.exp (α * s.re ^ 2) * ((1 + |s.im|) ^ N * Real.exp (-α * |s.im| ^ 2)) := by
        rw [hnorm_exp]; ring
    _ ≤ Real.exp (α * M ^ 2) * ((N ! : ℝ) / (α / 2) ^ N * Real.exp α) :=
        mul_le_mul hexp_re hgauss (by positivity) (by positivity)

/-- The holomorphic Gaussian `s ↦ Complex.exp (s ^ 2)` is uniformly Schwartz on every vertical
strip `verticalStrip a b`. -/
theorem isUniformlySchwartzOnStrip_cexp_sq (a b : ℝ) :
    IsUniformlySchwartzOnStrip (fun s : ℂ ↦ Complex.exp (s ^ 2)) a b := by
  simpa only [ofReal_one, one_mul] using isUniformlySchwartzOnStrip_cexp_mul_sq one_pos a b

/-- Multiplying `s ↦ Complex.exp (s ^ 2)` by any complex polynomial `p` yields a uniformly
Schwartz function on every vertical strip `verticalStrip a b`. -/
theorem isUniformlySchwartzOnStrip_polynomial_mul_cexp_sq (p : Polynomial ℂ) (a b : ℝ) :
    IsUniformlySchwartzOnStrip (fun s : ℂ ↦ p.eval s * Complex.exp (s ^ 2)) a b :=
  (isUniformlySchwartzOnStrip_cexp_sq a b).polynomial_mul p

/-- On any nonempty vertical strip (`a < b`), the constant function `1` is not uniformly Schwartz,
witnessing the nontriviality of the vertical rapid-decay condition. -/
theorem not_isUniformlySchwartzOnStrip_const_one {a b : ℝ} (hab : a < b) :
    ¬ IsUniformlySchwartzOnStrip (fun _ ↦ 1) a b := by
  intro h1
  set σ : ℝ := (a + b) / 2
  have haσ : a < σ := by simp [σ]; linarith
  have hσb : σ < b := by simp [σ]; linarith
  obtain ⟨C, _, hC⟩ := h1.exists_bound haσ hσb 1
  have hz : (σ : ℂ) + ((|C| + 1 : ℝ) : ℂ) * I ∈ HadamardThreeLines.verticalClosedStrip σ σ :=
    ofReal_add_mul_I_mem_verticalClosedStrip ⟨le_rfl, le_rfl⟩ (|C| + 1)
  have hbound := hC _ hz
  have him : ((σ : ℂ) + ((|C| + 1 : ℝ) : ℂ) * I).im = |C| + 1 := by simp
  rw [him, pow_one, norm_one, mul_one, abs_of_nonneg (by positivity)] at hbound
  linarith [le_abs_self C]

end Complex
