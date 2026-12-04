/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.HarmonicMapping.Elliptic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PaperLib.Analysis.Quasiconformal.PartykaSakan.BoundaryDistortion
import PaperLib.Analysis.Quasiconformal.PartykaSakan.PoissonGradient

/-!
# Sharp Partyka--Sakan upper derivative bound for quasiconformal harmonic disk mappings

This file proves the qualitative Lipschitz regularity and the exact sharp Partyka--Sakan (2007)
upper derivative bound
$$\|Df(z)\| \le K^{3K} 2^{5(K - K^{-1})/2} \qquad (z \in \mathbb{D})$$
for every $K$-quasiconformal harmonic self-mapping $f$ of the unit disk fixing $0$.

The proof combines:
1. **Doubling Hölder bootstrap**: starting from the $K^{-1}$-Hölder boundary modulus given by the
   Mori--Hersch--Pfluger chord distortion theorem, the Partyka--Sakan Poisson--Harnack gradient
   estimate doubles the Hölder exponent $\alpha \mapsto 2\min(\alpha, 2/5)$ until $\alpha > 1/2$,
   at which point the Poisson chord-square integral converges uniformly up to the boundary,
   yielding a finite uniform derivative bound $M = \sup_{z \in \mathbb{D}} \|Df(z)\| < \infty$.
2. **Exact self-improving interpolation**: interpolating the boundary chord ratio
   $Q(s) = \|F(e^{i(\theta + s)}) - F(e^{i\theta})\| / (2|\sin(s/2)|)$ between the Lipschitz bound
   $Q(s) \le M$ and the Mori--Hersch--Pfluger upper bound via $Q(s)^2 = Q(s)^{1 - K^{-1}}
   Q(s)^{1 + K^{-1}}$ yields $M \le K^3 2^{5(1 - K^{-2})/2} M^{1 - K^{-1}}$, hence
   $M \le K^{3K} 2^{5(K - K^{-1})/2}$.

## References

- D. Partyka and K.-i. Sakan, *On bi-Lipschitz type inequalities for quasiconformal harmonic
  mappings*, Ann. Acad. Sci. Fenn. Math. **32** (2007), 579--594.
- D. Kalaj, *Quasiconformal harmonic mappings between Jordan domains*, Math. Z. **260** (2008),
  237--252.
-/

public section

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real

namespace PaperLib

/-! ### Elementary trigonometric and power-integral inequalities -/

/-- Exact chord length between two points on the unit circle:
`‖exp (i t₂) - exp (i t₁)‖ = 2 * |sin ((t₂ - t₁) / 2)|`. -/
theorem norm_exp_sub_exp_eq_two_mul_abs_sin (t₁ t₂ : ℝ) :
    ‖Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I)‖ =
      2 * |Real.sin ((t₂ - t₁) / 2)| := by
  have hfac : Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I) =
      Complex.exp ((((t₁ + t₂) / 2 : ℝ) : ℂ) * I) *
        (2 * I * ((Real.sin ((t₂ - t₁) / 2) : ℝ) : ℂ)) := by
    have hsin : 2 * I * ((Real.sin ((t₂ - t₁) / 2) : ℝ) : ℂ) =
        Complex.exp ((((t₂ - t₁) / 2 : ℝ) : ℂ) * I) -
          Complex.exp (-((((t₂ - t₁) / 2 : ℝ) : ℂ) * I)) := by
      rw [Complex.ofReal_sin, Complex.sin]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Jordan lower bound on `[-π, π]`: `|s| / π ≤ |sin (s / 2)|`. -/
theorem abs_div_pi_le_abs_sin_half {s : ℝ} (hs : |s| ≤ π) :
    |s| / π ≤ |Real.sin (s / 2)| := by
  have h1 : 0 ≤ |s| / 2 := by positivity
  have h2 : |s| / 2 ≤ π / 2 := by linarith
  have hj := Real.mul_le_sin h1 h2
  have hsin_abs : Real.sin (|s| / 2) = |Real.sin (s / 2)| := by
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg hs0]))]
    · rw [abs_of_neg hs0, neg_div, Real.sin_neg]
      have hneg : Real.sin (s / 2) ≤ 0 := by
        have hpos : 0 ≤ Real.sin (-s / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg hs0])
        rw [neg_div, Real.sin_neg] at hpos
        linarith
      rw [abs_of_nonpos hneg]
  calc |s| / π = 2 / π * (|s| / 2) := by ring
    _ ≤ Real.sin (|s| / 2) := hj
    _ = |Real.sin (s / 2)| := hsin_abs

/-- Integrability of `(|s| / π) ^ p` on `[-π, π]` for `p > -1`. -/
theorem intervalIntegrable_abs_div_pi_rpow {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ ↦ (|s| / π) ^ p) volume (-π) π := by
  have hpi : 0 < π := Real.pi_pos
  have hint_pos : IntervalIntegrable (fun s : ℝ ↦ (|s| / π) ^ p) volume 0 π := by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ p) volume 0 π :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have h2 : IntervalIntegrable (fun s : ℝ ↦ π ^ (-p) * s ^ p) volume 0 π :=
      h1.const_mul (π ^ (-p))
    refine h2.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hpi.le] at hs
    rw [abs_of_pos hs.1, Real.div_rpow hs.1.le hpi.le, div_eq_mul_inv, ← Real.rpow_neg hpi.le,
      mul_comm]
  have hint_neg : IntervalIntegrable (fun s : ℝ ↦ (|s| / π) ^ p) volume (-π) 0 := by
    have h1 := (hint_pos.comp_sub_left 0).symm
    simpa only [zero_sub, sub_zero, abs_neg] using h1
  exact hint_neg.trans hint_pos

/-- Symmetric power integral: for `p > -1`, `∫_{-π}^{π} (|s| / π) ^ p ds = 2 * π / (p + 1)`. -/
theorem integral_abs_div_pi_rpow {p : ℝ} (hp : -1 < p) :
    ∫ s in (-π)..π, (|s| / π) ^ p = 2 * π / (p + 1) := by
  have hpi : 0 < π := Real.pi_pos
  have hp1 : 0 < p + 1 := by linarith
  have hpos_int : ∫ s in (0 : ℝ)..π, (s / π) ^ p = π / (p + 1) := by
    have hcomp := intervalIntegral.integral_comp_div (fun u : ℝ ↦ u ^ p)
      (a := (0 : ℝ)) (b := π) hpi.ne'
    rw [zero_div, div_self hpi.ne', integral_rpow (Or.inl hp), Real.one_rpow,
      Real.zero_rpow hp1.ne', sub_zero] at hcomp
    simpa [smul_eq_mul, div_eq_mul_inv] using hcomp
  have hright : ∫ s in (0 : ℝ)..π, (|s| / π) ^ p = π / (p + 1) := by
    rw [← hpos_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hpi.le] at hs
    rw [abs_of_nonneg hs.1]
  have hleft : ∫ s in (-π)..(0 : ℝ), (|s| / π) ^ p = π / (p + 1) := by
    have hneg := intervalIntegral.integral_comp_neg (fun s : ℝ ↦ (|s| / π) ^ p) (a := -π) (b := 0)
    rw [neg_zero, neg_neg] at hneg
    have hcongr : ∫ s in (-π)..(0 : ℝ), (|(-s)| / π) ^ p =
        ∫ s in (-π)..(0 : ℝ), (|s| / π) ^ p :=
      intervalIntegral.integral_congr fun s _ ↦ by simp only [abs_neg]
    rw [hcongr] at hneg
    rw [hneg, hright]
  have hint_pos : IntervalIntegrable (fun s : ℝ ↦ (|s| / π) ^ p) volume 0 π := by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ p) volume 0 π :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have h2 : IntervalIntegrable (fun s : ℝ ↦ π ^ (-p) * s ^ p) volume 0 π :=
      h1.const_mul (π ^ (-p))
    refine h2.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hpi.le] at hs
    rw [abs_of_pos hs.1, Real.div_rpow hs.1.le hpi.le, div_eq_mul_inv, ← Real.rpow_neg hpi.le,
      mul_comm]
  have hint_neg : IntervalIntegrable (fun s : ℝ ↦ (|s| / π) ^ p) volume (-π) 0 := by
    have h1 := (hint_pos.comp_sub_left 0).symm
    simpa only [zero_sub, sub_zero, abs_neg] using h1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos, hleft, hright]
  ring

/-! ### Qualitative Lipschitz regularity via doubling Hölder bootstrap -/

/-- Boundary Hölder continuity on the unit circle with exponent `α` and constant `C`. -/
private def IsBoundaryHolder (F : ℂ → ℂ) (α C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ t₁ t₂ : ℝ, |t₂ - t₁| ≤ π →
    ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ ≤ C * |t₂ - t₁| ^ α

/-- Continuity of the Poisson chord-square integrand on `[-π, π]` for `r ∈ (0, 1)`. -/
private lemma intervalIntegrable_chord_sq_div_denom {F : ℂ → ℂ}
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦
        ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
          ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2))
      volume (-π) π := by
  have hden_pos : ∀ s : ℝ, 0 < (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := fun s ↦ by
    have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
    have h2 : 0 ≤ 4 * r * Real.sin (s / 2) ^ 2 := by positivity
    linarith
  have hnum_cont : Continuous
      (fun s : ℝ ↦ ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) -
        F (Complex.exp ((θ : ℂ) * I))‖ ^ 2) := by
    have hexp : Continuous (fun s : ℝ ↦ Complex.exp (((θ + s : ℝ) : ℂ) * I)) := by fun_prop
    have hF_comp : Continuous (fun s : ℝ ↦ F (Complex.exp (((θ + s : ℝ) : ℂ) * I))) :=
      hF_cont.comp_continuous hexp fun s ↦ by
        rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
    exact ((hF_comp.sub continuous_const).norm).pow 2
  have hden_cont : Continuous (fun s : ℝ ↦ (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) := by
    fun_prop
  exact (hnum_cont.div hden_cont fun s ↦ (hden_pos s).ne').intervalIntegrable _ _

/-- If `F` is `α`-Hölder on `sphere 0 1` with `α > 1 / 2`, then `‖fderiv ℝ f z‖` is uniformly
bounded on `ball 0 1`. -/
private lemma exists_norm_fderiv_le_of_boundaryHolder_gt_half {K : ℝ} {f F : ℂ → ℂ} {α C : ℝ}
    (hf : Complex.IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ = 1)
    (hα : 1 / 2 < α) (hH : IsBoundaryHolder F α C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ≤ M := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hf.1.1
  have hpi : 0 < π := Real.pi_pos
  have hp : -1 < 2 * α - 2 := by linarith
  set M : ℝ := K * C ^ 2 * π ^ (2 * α) / (2 * (2 * α - 1))
  have hM0 : 0 ≤ M := by
    have hden : 0 < 2 * (2 * α - 1) := by linarith
    have hnum : 0 ≤ K * C ^ 2 * π ^ (2 * α) := by positivity
    exact div_nonneg hnum hden.le
  -- Uniform bound on every circle `sphere 0 r` with `1 / 2 ≤ r < 1`.
  have hrad : ∀ {r : ℝ}, 1 / 2 ≤ r → r < 1 → ∀ θ : ℝ,
      ‖fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤ M := by
    intro r hr_half hr1 θ
    have hr0 : 0 < r := by linarith
    have hpg := norm_fderiv_le_K_div_two_pi_integral_chord_sq hf hF_cont hF_eq hF_sph hr0 hr1 θ
    have hint_lhs := intervalIntegrable_chord_sq_div_denom hF_cont hr0 hr1 θ
    have hint_rhs : IntervalIntegrable
        (fun s : ℝ ↦ (C ^ 2 * π ^ (2 * α) / 2) * (|s| / π) ^ (2 * α - 2)) volume (-π) π :=
      (intervalIntegrable_abs_div_pi_rpow hp).const_mul _
    have hmono :
        ∫ s in (-π)..π,
          ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
            ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2) ≤
        ∫ s in (-π)..π, (C ^ 2 * π ^ (2 * α) / 2) * (|s| / π) ^ (2 * α - 2) := by
      refine intervalIntegral.integral_mono_ae_restrict (by linarith) hint_lhs hint_rhs ?_
      have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem measurableSet_Icc] with s hs0 hs_mem
      have hs_abs_le : |s| ≤ π := abs_le.mpr hs_mem
      have hs_abs_pos : 0 < |s| := abs_pos.mpr hs0
      have hdiff : |(θ + s) - θ| = |s| := by simp
      have hch : ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ≤
          C * |s| ^ α := by
        simpa only [hdiff] using hH.2 θ (θ + s) (by rwa [hdiff])
      have hch2 : ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 ≤
          C ^ 2 * |s| ^ (2 * α) := by
        have h1 : ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 ≤
            (C * |s| ^ α) ^ 2 := by
          gcongr
        calc ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2
            ≤ (C * |s| ^ α) ^ 2 := h1
          _ = C ^ 2 * (|s| ^ α) ^ 2 := mul_pow _ _ _
          _ = C ^ 2 * |s| ^ (2 * α) := by
              congr 1
              rw [← Real.rpow_natCast (|s| ^ α) 2, ← Real.rpow_mul hs_abs_pos.le]
              norm_num [mul_comm]
      have hsin_lb : |s| / π ≤ |Real.sin (s / 2)| := abs_div_pi_le_abs_sin_half hs_abs_le
      have hden_lb : 2 * (|s| / π) ^ 2 ≤ (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := by
        have hsq : (|s| / π) ^ 2 ≤ Real.sin (s / 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (div_pos hs_abs_pos hpi)]; exact hsin_lb)
        have h4r : 2 ≤ 4 * r := by linarith
        nlinarith [sq_nonneg (1 - r), sq_nonneg (|s| / π)]
      have hden_lb_pos : 0 < 2 * (|s| / π) ^ 2 := by positivity
      calc ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
              ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2)
          ≤ (C ^ 2 * |s| ^ (2 * α)) / (2 * (|s| / π) ^ 2) :=
            div_le_div₀ (by positivity) hch2 hden_lb_pos hden_lb
        _ = (C ^ 2 * π ^ (2 * α) / 2) * (|s| / π) ^ (2 * α - 2) := by
            have hpow : |s| ^ (2 * α) = π ^ (2 * α) * (|s| / π) ^ (2 * α) := by
              rw [Real.div_rpow hs_abs_pos.le hpi.le]
              have hne : π ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
              field_simp [hne]
            have hsub : (|s| / π) ^ (2 * α - 2) = (|s| / π) ^ (2 * α) / (|s| / π) ^ 2 := by
              rw [Real.rpow_sub (div_pos hs_abs_pos hpi), Real.rpow_two]
            rw [hpow, hsub]
            ring
    have heval : ∫ s in (-π)..π, (C ^ 2 * π ^ (2 * α) / 2) * (|s| / π) ^ (2 * α - 2) =
        (C ^ 2 * π ^ (2 * α) / 2) * (2 * π / (2 * α - 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_abs_div_pi_rpow hp]
      have h21 : 2 * α - 2 + 1 = 2 * α - 1 := by ring
      rw [h21]
    calc ‖fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖
        ≤ K / (2 * π) * ((C ^ 2 * π ^ (2 * α) / 2) * (2 * π / (2 * α - 1))) := by
          rw [← heval]
          exact hpg.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
      _ = M := by
          dsimp only [M]
          have hpi_ne : (2 * π : ℝ) ≠ 0 := by positivity
          have ha_ne : (2 * α - 1 : ℝ) ≠ 0 := by linarith
          field_simp [hpi_ne, ha_ne]
  -- Extend from spheres `r ∈ [1/2, 1)` to all of `ball 0 1` via the maximum principle.
  refine ⟨M, hM0, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set R : ℝ := max (1 / 2) ((‖z‖ + 1) / 2)
  have hR_half : 1 / 2 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hR1 : R < 1 := max_lt (by norm_num) (by linarith)
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine norm_fderiv_le_of_sphere_le hf.1.2.2.1 hR0 hR1 (fun ζ hζ ↦ ?_) hzR
  have hζR : ‖ζ‖ = R := by simpa [mem_sphere] using hζ
  have hpol : ζ = (R : ℂ) * Complex.exp ((Complex.arg ζ : ℂ) * I) := by
    rw [← hζR]
    exact (Complex.norm_mul_exp_arg_mul_I ζ).symm
  rw [hpol]
  exact hrad hR_half hR1 (Complex.arg ζ)

/-- Doubling Hölder step: if `0 < α ≤ 2 / 5` and `F` is `α`-Hölder on `sphere 0 1`, then `F` is
`(2 * α)`-Hölder on `sphere 0 1`. -/
private lemma boundaryHolder_double_step {K : ℝ} {f F : ℂ → ℂ} {α C : ℝ}
    (hf : Complex.IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ = 1)
    (hα0 : 0 < α) (hα_le : α ≤ 2 / 5) (hH : IsBoundaryHolder F α C) :
    ∃ C' : ℝ, IsBoundaryHolder F (2 * α) C' := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hf.1.1
  have hpi : 0 < π := Real.pi_pos
  have h1m2a : 0 < 1 - 2 * α := by linarith
  -- Step 1: radial derivative growth `‖Df(r e^{iθ})‖ ≤ A * (1 - r)^(2α - 1)` for `r ∈ [1/2, 1)`.
  set A : ℝ := K * C ^ 2 / π * (1 + π ^ 2 / (2 * (1 - 2 * α)))
  have hA0 : 0 ≤ A := by positivity
  have hgrad : ∀ {r : ℝ}, 1 / 2 ≤ r → r < 1 → ∀ θ : ℝ,
      ‖fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤ A * (1 - r) ^ (2 * α - 1) := by
    intro r hr_half hr1 θ
    have hr0 : 0 < r := by linarith
    set d : ℝ := 1 - r
    have hd0 : 0 < d := sub_pos.mpr hr1
    have hd_half : d ≤ 1 / 2 := by dsimp only [d]; linarith
    have hd_lt_pi : d < π := lt_of_le_of_lt hd_half (by linarith [Real.two_le_pi])
    have hpg := norm_fderiv_le_K_div_two_pi_integral_chord_sq hf hF_cont hF_eq hF_sph hr0 hr1 θ
    let g : ℝ → ℝ := fun s ↦
      ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
        ((1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2)
    have hg_int : IntervalIntegrable g volume (-π) π :=
      intervalIntegrable_chord_sq_div_denom hF_cont hr0 hr1 θ
    have hg_cont : Continuous g := by
      have hden_pos : ∀ s : ℝ, 0 < (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := fun s ↦ by
        have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
        have h2 : 0 ≤ 4 * r * Real.sin (s / 2) ^ 2 := by positivity
        linarith
      have hexp : Continuous (fun s : ℝ ↦ Complex.exp (((θ + s : ℝ) : ℂ) * I)) := by fun_prop
      have hF_comp : Continuous (fun s : ℝ ↦ F (Complex.exp (((θ + s : ℝ) : ℂ) * I))) :=
        hF_cont.comp_continuous hexp fun s ↦ by
          rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
      exact (((hF_comp.sub continuous_const).norm).pow 2).div (by fun_prop) fun s ↦
        (hden_pos s).ne'
    have hsplit : ∫ s in (-π)..π, g s =
        (∫ s in (-π)..(-d), g s) + (∫ s in (-d)..d, g s) + (∫ s in d..π, g s) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-π) (-d))
        (hg_cont.intervalIntegrable (μ := volume) (-d) d)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-π) d)
        (hg_cont.intervalIntegrable (μ := volume) d π)
      linarith
    -- Pointwise Hölder bound on numerator.
    have hnum_le : ∀ s : ℝ, |s| ≤ π →
        ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 ≤
          C ^ 2 * |s| ^ (2 * α) := fun s hs ↦ by
      have hdiff : |(θ + s) - θ| = |s| := by simp
      have hch : ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ≤
          C * |s| ^ α := by
        simpa only [hdiff] using hH.2 θ (θ + s) (by rwa [hdiff])
      calc ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2
          ≤ (C * |s| ^ α) ^ 2 := by gcongr
        _ = C ^ 2 * (|s| ^ α) ^ 2 := mul_pow _ _ _
        _ = C ^ 2 * |s| ^ (2 * α) := by
            congr 1
            rw [← Real.rpow_natCast (|s| ^ α) 2, ← Real.rpow_mul (abs_nonneg s)]
            norm_num [mul_comm]
    -- Middle piece `[-d, d]`: denominator `≥ d²`.
    have hmid : ∫ s in (-d)..d, g s ≤ 2 * C ^ 2 * d ^ (2 * α - 1) := by
      have hle : ∫ s in (-d)..d, g s ≤ ∫ _s in (-d)..d, C ^ 2 * d ^ (2 * α - 2) := by
        refine intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
          intervalIntegrable_const fun s hs ↦ ?_
        have hs_abs : |s| ≤ d := abs_le.mpr hs
        have hden : d ^ 2 ≤ (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := by
          have : 0 ≤ 4 * r * Real.sin (s / 2) ^ 2 := by positivity
          dsimp only [d]; linarith
        have hpow : |s| ^ (2 * α) ≤ d ^ (2 * α) :=
          Real.rpow_le_rpow (abs_nonneg s) hs_abs (by linarith)
        calc g s
            ≤ (C ^ 2 * |s| ^ (2 * α)) / d ^ 2 :=
              div_le_div₀ (by positivity) (hnum_le s (hs_abs.trans hd_lt_pi.le))
                (sq_pos_of_pos hd0) hden
          _ ≤ (C ^ 2 * d ^ (2 * α)) / d ^ 2 := by gcongr
          _ = C ^ 2 * d ^ (2 * α - 2) := by
              rw [Real.rpow_sub hd0, Real.rpow_two]; ring
      refine hle.trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have heq : (d - -d) * (C ^ 2 * d ^ (2 * α - 2)) = 2 * C ^ 2 * (d * d ^ (2 * α - 2)) := by
        ring
      rw [heq]
      have hpow : d * d ^ (2 * α - 2) = d ^ (2 * α - 1) := by
        calc d * d ^ (2 * α - 2) = d ^ (1 : ℝ) * d ^ (2 * α - 2) := by rw [Real.rpow_one]
          _ = d ^ (1 + (2 * α - 2)) := (Real.rpow_add hd0 1 _).symm
          _ = d ^ (2 * α - 1) := by congr 1; ring
      rw [hpow]
    -- Outer piece `[d, π]`: denominator `≥ (2 / π²) s²`.
    have houter_eval : ∫ s in d..π, s ^ (2 * α - 2) ≤ d ^ (2 * α - 1) / (1 - 2 * α) := by
      have h0not : (0 : ℝ) ∉ uIcc d π := by
        rw [uIcc_of_le hd_lt_pi.le]
        intro h0
        linarith [h0.1]
      rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
      have h21' : 2 * α - 2 + 1 = 2 * α - 1 := by ring
      rw [h21', show 2 * α - 1 = -(1 - 2 * α) by ring]
      have hpi_nonneg : 0 ≤ π ^ (-(1 - 2 * α)) := Real.rpow_nonneg hpi.le _
      rw [div_neg, neg_div', sub_eq_add_neg]
      have : (d ^ (-(1 - 2 * α)) - π ^ (-(1 - 2 * α))) / (1 - 2 * α) ≤
          d ^ (-(1 - 2 * α)) / (1 - 2 * α) := by
        gcongr; linarith
      simpa [sub_eq_add_neg] using this
    have hright : ∫ s in d..π, g s ≤
        (C ^ 2 * π ^ 2 / 2) * (d ^ (2 * α - 1) / (1 - 2 * α)) := by
      have h0not : (0 : ℝ) ∉ uIcc d π := by
        rw [uIcc_of_le hd_lt_pi.le]; intro h0; linarith [h0.1]
      have hint_p : IntervalIntegrable (fun s : ℝ ↦ (C ^ 2 * π ^ 2 / 2) * s ^ (2 * α - 2))
          volume d π :=
        (intervalIntegral.intervalIntegrable_rpow (Or.inr h0not)).const_mul _
      have hle : ∫ s in d..π, g s ≤
          ∫ s in d..π, (C ^ 2 * π ^ 2 / 2) * s ^ (2 * α - 2) := by
        refine intervalIntegral.integral_mono_on hd_lt_pi.le (hg_cont.intervalIntegrable _ _)
          hint_p fun s hs ↦ ?_
        have hs_pos : 0 < s := lt_of_lt_of_le hd0 hs.1
        have hs_abs : |s| = s := abs_of_pos hs_pos
        have hsin_lb : s / π ≤ |Real.sin (s / 2)| := by
          have h := abs_div_pi_le_abs_sin_half (s := s) (by rw [hs_abs]; exact hs.2)
          rwa [hs_abs] at h
        have hden : 2 * (s / π) ^ 2 ≤ (1 - r) ^ 2 + 4 * r * Real.sin (s / 2) ^ 2 := by
          have hsq : (s / π) ^ 2 ≤ Real.sin (s / 2) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos (div_pos hs_pos hpi)]; exact hsin_lb)
          nlinarith [sq_nonneg (1 - r), sq_nonneg (s / π)]
        have hnum_s :
            ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 ≤
              C ^ 2 * s ^ (2 * α) := by
          have h := hnum_le s (by rw [hs_abs]; exact hs.2)
          rwa [hs_abs] at h
        calc g s
            ≤ (C ^ 2 * s ^ (2 * α)) / (2 * (s / π) ^ 2) :=
              div_le_div₀ (by positivity) hnum_s (by positivity) hden
          _ = (C ^ 2 * π ^ 2 / 2) * s ^ (2 * α - 2) := by
              rw [Real.rpow_sub hs_pos, Real.rpow_two]
              field_simp [hpi.ne', hs_pos.ne']
      calc ∫ s in d..π, g s
          ≤ ∫ s in d..π, (C ^ 2 * π ^ 2 / 2) * s ^ (2 * α - 2) := hle
        _ = (C ^ 2 * π ^ 2 / 2) * ∫ s in d..π, s ^ (2 * α - 2) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (C ^ 2 * π ^ 2 / 2) * (d ^ (2 * α - 1) / (1 - 2 * α)) :=
            mul_le_mul_of_nonneg_left houter_eval (by positivity)
    -- Outer piece `[-π, -d]` by substituting `s ↦ -s`.
    have hleft : ∫ s in (-π)..(-d), g s ≤
        (C ^ 2 * π ^ 2 / 2) * (d ^ (2 * α - 1) / (1 - 2 * α)) := by
      have hneg := intervalIntegral.integral_comp_neg (fun s ↦ g (-s)) (a := -π) (b := -d)
      simp only [neg_neg] at hneg
      rw [hneg]
      have h0not : (0 : ℝ) ∉ uIcc d π := by
        rw [uIcc_of_le hd_lt_pi.le]; intro h0; linarith [h0.1]
      have hint_p : IntervalIntegrable (fun s : ℝ ↦ (C ^ 2 * π ^ 2 / 2) * s ^ (2 * α - 2))
          volume d π :=
        (intervalIntegral.intervalIntegrable_rpow (Or.inr h0not)).const_mul _
      have hle : ∫ s in d..π, g (-s) ≤
          ∫ s in d..π, (C ^ 2 * π ^ 2 / 2) * s ^ (2 * α - 2) := by
        refine intervalIntegral.integral_mono_on hd_lt_pi.le
          ((hg_cont.comp continuous_neg).intervalIntegrable _ _) hint_p fun s hs ↦ ?_
        have hs_pos : 0 < s := lt_of_lt_of_le hd0 hs.1
        have hns_abs : |-s| = s := by rw [abs_neg, abs_of_pos hs_pos]
        have hsin_lb : s / π ≤ |Real.sin ((-s) / 2)| := by
          have h := abs_div_pi_le_abs_sin_half (s := -s) (by rw [hns_abs]; exact hs.2)
          rwa [hns_abs] at h
        have hden : 2 * (s / π) ^ 2 ≤ (1 - r) ^ 2 + 4 * r * Real.sin ((-s) / 2) ^ 2 := by
          have hsq : (s / π) ^ 2 ≤ Real.sin ((-s) / 2) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos (div_pos hs_pos hpi)]; exact hsin_lb)
          nlinarith [sq_nonneg (1 - r), sq_nonneg (s / π)]
        have hnum_ns :
            ‖F (Complex.exp (((θ + -s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 ≤
              C ^ 2 * s ^ (2 * α) := by
          have h := hnum_le (-s) (by rw [hns_abs]; exact hs.2)
          rwa [hns_abs] at h
        calc g (-s)
            ≤ (C ^ 2 * s ^ (2 * α)) / (2 * (s / π) ^ 2) :=
              div_le_div₀ (by positivity) hnum_ns (by positivity) hden
          _ = (C ^ 2 * π ^ 2 / 2) * s ^ (2 * α - 2) := by
              rw [Real.rpow_sub hs_pos, Real.rpow_two]
              field_simp [hpi.ne', hs_pos.ne']
      calc ∫ s in d..π, g (-s)
          ≤ ∫ s in d..π, (C ^ 2 * π ^ 2 / 2) * s ^ (2 * α - 2) := hle
        _ = (C ^ 2 * π ^ 2 / 2) * ∫ s in d..π, s ^ (2 * α - 2) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (C ^ 2 * π ^ 2 / 2) * (d ^ (2 * α - 1) / (1 - 2 * α)) :=
            mul_le_mul_of_nonneg_left houter_eval (by positivity)
    have hsum : ∫ s in (-π)..π, g s ≤
        (2 * C ^ 2 + C ^ 2 * π ^ 2 / (1 - 2 * α)) * d ^ (2 * α - 1) := by
      have hcomb : (C ^ 2 * π ^ 2 / 2) * (d ^ (2 * α - 1) / (1 - 2 * α)) +
          2 * C ^ 2 * d ^ (2 * α - 1) +
          (C ^ 2 * π ^ 2 / 2) * (d ^ (2 * α - 1) / (1 - 2 * α)) =
          (2 * C ^ 2 + C ^ 2 * π ^ 2 / (1 - 2 * α)) * d ^ (2 * α - 1) := by ring
      rw [hsplit]; linarith
    calc ‖fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖
        ≤ K / (2 * π) * ((2 * C ^ 2 + C ^ 2 * π ^ 2 / (1 - 2 * α)) * d ^ (2 * α - 1)) :=
          hpg.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = A * d ^ (2 * α - 1) := by
          dsimp only [A]
          have hpi_ne : π ≠ 0 := hpi.ne'
          have h12_ne : (1 - 2 * α : ℝ) ≠ 0 := h1m2a.ne'
          field_simp [hpi_ne, h12_ne]
  -- Step 2: integrate radially and along the arc of radius `1 - τ` to get `(2 * α)`-Hölder.
  set C' : ℝ := max (2 * (2 : ℝ) ^ (2 * α)) (A / α + A)
  refine ⟨C', ⟨le_trans (by positivity) (le_max_left _ _), fun t₁ t₂ ht ↦ ?_⟩⟩
  set τ : ℝ := |t₂ - t₁|
  rcases eq_or_lt_of_le (abs_nonneg (t₂ - t₁)) with hτ0 | hτ_pos
  · have heq : t₂ = t₁ := sub_eq_zero.mp (abs_eq_zero.mp hτ0.symm)
    rw [heq, sub_self, norm_zero]
    exact mul_nonneg (le_trans (by positivity) (le_max_left _ _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  by_cases hτ_half : 1 / 2 ≤ τ
  · have h1 : ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ ≤ 2 := by
      have hm1 : Complex.exp ((t₁ : ℂ) * I) ∈ sphere (0 : ℂ) 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      have hm2 : Complex.exp ((t₂ : ℂ) * I) ∈ sphere (0 : ℂ) 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      calc ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖
          ≤ ‖F (Complex.exp ((t₂ : ℂ) * I))‖ + ‖F (Complex.exp ((t₁ : ℂ) * I))‖ := norm_sub_le _ _
        _ = 2 := by rw [hF_sph _ hm1, hF_sph _ hm2]; norm_num
    have hpow : (1 / 2 : ℝ) ^ (2 * α) ≤ τ ^ (2 * α) :=
      Real.rpow_le_rpow (by positivity) hτ_half (by linarith)
    have hinv : (2 : ℝ) ^ (2 * α) * (1 / 2 : ℝ) ^ (2 * α) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      norm_num
    calc ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖
        ≤ 2 := h1
      _ = 2 * ((2 : ℝ) ^ (2 * α) * (1 / 2 : ℝ) ^ (2 * α)) := by rw [hinv, mul_one]
      _ = (2 * (2 : ℝ) ^ (2 * α)) * (1 / 2 : ℝ) ^ (2 * α) := by ring
      _ ≤ (2 * (2 : ℝ) ^ (2 * α)) * τ ^ (2 * α) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ C' * τ ^ (2 * α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hτ_pos.le _)
  · push Not at hτ_half
    set r₀ : ℝ := 1 - τ
    have hr₀_half : 1 / 2 < r₀ := by dsimp only [r₀]; linarith
    have hr₀_pos : 0 < r₀ := by linarith
    have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
    -- Radial oscillation from `r₀` to `1` at any angle `θ`.
    have hrad_osc : ∀ θ : ℝ,
        ‖F (Complex.exp ((θ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
          (A / (2 * α)) * τ ^ (2 * α) := by
      intro θ
      have hseg : ∀ {ρ : ℝ}, r₀ ≤ ρ → ρ < 1 →
          ‖f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
            (A / (2 * α)) * τ ^ (2 * α) := by
        intro ρ hρ0 hρ1
        let γ : ℝ → ℂ := fun r ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))
        let γ' : ℝ → ℂ := fun r ↦
          fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) (Complex.exp ((θ : ℂ) * I))
        have hderiv : ∀ r ∈ uIcc r₀ ρ, HasDerivAt γ (γ' r) r := fun r hr ↦ by
          rw [uIcc_of_le hρ0] at hr
          have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr.1
          have hr_lt1 : r < 1 := lt_of_le_of_lt hr.2 hρ1
          have hmem : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hr_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hr_lt1
          have hfd : HasFDerivAt f (fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))
              ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) :=
            ((hf.1.2.2.1 _ hmem).1.differentiableAt (by simp)).hasFDerivAt
          have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.exp ((θ : ℂ) * I))
              (Complex.exp ((θ : ℂ) * I)) r := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
              (Complex.exp ((θ : ℂ) * I))
          exact hfd.comp_hasDerivAt r hlin
        have hγ'_cont : ContinuousOn γ' (uIcc r₀ ρ) := by
          rw [uIcc_of_le hρ0]
          have hmaps : MapsTo (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * I))
              (Icc r₀ ρ) (ball (0 : ℂ) 1) := fun r hr ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (lt_of_lt_of_le hr₀_pos hr.1), Complex.norm_exp_ofReal_mul_I, mul_one]
            exact lt_of_le_of_lt hr.2 hρ1
          have hfd_cont : ContinuousOn (fderiv ℝ f) (ball (0 : ℂ) 1) :=
            fun x hx ↦ ((hf.1.2.2.1 x hx).1.continuousAt_fderiv (by simp)).continuousWithinAt
          have hcomp := hfd_cont.comp (by fun_prop : ContinuousOn
            (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * I)) (Icc r₀ ρ)) hmaps
          exact (ContinuousLinearMap.apply ℝ ℂ
            (Complex.exp ((θ : ℂ) * I))).continuous.comp_continuousOn hcomp
        have hftc : ∫ r in r₀..ρ, γ' r = γ ρ - γ r₀ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hγ'_cont.intervalIntegrable
        have hbound_int : ∫ r in r₀..ρ, ‖γ' r‖ ≤
            ∫ r in r₀..ρ, A * (1 - r) ^ (2 * α - 1) := by
          have hcont_rhs : ContinuousOn (fun r : ℝ ↦ A * (1 - r) ^ (2 * α - 1)) (uIcc r₀ ρ) := by
            rw [uIcc_of_le hρ0]
            refine continuousOn_const.mul ?_
            exact (continuousOn_const.sub continuousOn_id).rpow_const fun r hr ↦
              Or.inl (sub_pos.mpr (lt_of_le_of_lt hr.2 hρ1)).ne'
          refine intervalIntegral.integral_mono_on hρ0 hγ'_cont.norm.intervalIntegrable
            hcont_rhs.intervalIntegrable fun r hr ↦ ?_
          have hr_half : 1 / 2 ≤ r := le_trans hr₀_half.le hr.1
          have hr_lt1 : r < 1 := lt_of_le_of_lt hr.2 hρ1
          calc ‖γ' r‖
              ≤ ‖fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ *
                  ‖Complex.exp ((θ : ℂ) * I)‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
                rw [Complex.norm_exp_ofReal_mul_I, mul_one]
            _ ≤ A * (1 - r) ^ (2 * α - 1) := hgrad hr_half hr_lt1 θ
        have heval_rhs : ∫ r in r₀..ρ, A * (1 - r) ^ (2 * α - 1) ≤ (A / (2 * α)) * τ ^ (2 * α) := by
          rw [intervalIntegral.integral_const_mul]
          have hsub := intervalIntegral.integral_comp_sub_left
            (fun u : ℝ ↦ u ^ (2 * α - 1)) (1 : ℝ) (a := r₀) (b := ρ)
          have h1r₀ : 1 - r₀ = τ := by dsimp only [r₀]; ring
          rw [h1r₀, integral_rpow (Or.inl (by linarith))] at hsub
          have h2a : 2 * α - 1 + 1 = 2 * α := by ring
          rw [h2a] at hsub
          rw [hsub]
          have hρ_nn : 0 ≤ (1 - ρ) ^ (2 * α) := Real.rpow_nonneg (sub_pos.mpr hρ1).le _
          have hfrac : (τ ^ (2 * α) - (1 - ρ) ^ (2 * α)) / (2 * α) ≤ τ ^ (2 * α) / (2 * α) := by
            gcongr; linarith
          calc A * ((τ ^ (2 * α) - (1 - ρ) ^ (2 * α)) / (2 * α))
              ≤ A * (τ ^ (2 * α) / (2 * α)) := mul_le_mul_of_nonneg_left hfrac hA0
            _ = (A / (2 * α)) * τ ^ (2 * α) := by ring
        calc ‖γ ρ - γ r₀‖
            = ‖∫ r in r₀..ρ, γ' r‖ := by rw [hftc]
          _ ≤ ∫ r in r₀..ρ, ‖γ' r‖ := intervalIntegral.norm_integral_le_integral_norm hρ0
          _ ≤ ∫ r in r₀..ρ, A * (1 - r) ^ (2 * α - 1) := hbound_int
          _ ≤ (A / (2 * α)) * τ ^ (2 * α) := heval_rhs
      -- Send `ρ → 1⁻` using continuity of `F` on `closedBall 0 1`.
      have ht_seq : Tendsto (fun n : ℕ ↦ 1 - (1 - r₀) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 - r₀) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (tendsto_add_atTop_nat 1)).const_mul (1 - r₀)
          rw [mul_zero] at h1
          exact h1.congr fun n ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring_nf
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      have hρ_mem : ∀ n : ℕ, r₀ ≤ 1 - (1 - r₀) / ((n : ℝ) + 2) ∧
          1 - (1 - r₀) / ((n : ℝ) + 2) < 1 := fun n ↦ by
        have h1 : (1 - r₀) / ((n : ℝ) + 2) ≤ 1 - r₀ :=
          div_le_self (sub_pos.mpr hr₀_lt1).le (by linarith)
        have h2 : 0 < (1 - r₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hr₀_lt1) (by positivity)
        exact ⟨by linarith, by linarith⟩
      have ht_pt : Tendsto
          (fun n : ℕ ↦ ((1 - (1 - r₀) / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I))
          atTop (𝓝 (Complex.exp ((θ : ℂ) * I))) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_seq).mul
          (tendsto_const_nhds (x := Complex.exp ((θ : ℂ) * I)))
      have ht_F : Tendsto
          (fun n : ℕ ↦ F (((1 - (1 - r₀) / ((n : ℝ) + 2) : ℝ) : ℂ) *
            Complex.exp ((θ : ℂ) * I)))
          atTop (𝓝 (F (Complex.exp ((θ : ℂ) * I)))) := by
        have hmem_cl : Complex.exp ((θ : ℂ) * I) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
        refine (hF_cont.continuousWithinAt hmem_cl).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_pt
            (Eventually.of_forall fun n ↦ ?_))
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le hr₀_pos (hρ_mem n).1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hρ_mem n).2.le
      have ht_norm : Tendsto
          (fun n : ℕ ↦ ‖F (((1 - (1 - r₀) / ((n : ℝ) + 2) : ℝ) : ℂ) *
            Complex.exp ((θ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * I))‖)
          atTop (𝓝 ‖F (Complex.exp ((θ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * I))‖) :=
        (ht_F.sub tendsto_const_nhds).norm
      refine le_of_tendsto ht_norm (Eventually.of_forall fun n ↦ ?_)
      have hmem_b : ((1 - (1 - r₀) / ((n : ℝ) + 2) : ℝ) : ℂ) *
          Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le hr₀_pos (hρ_mem n).1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hρ_mem n).2
      rw [hF_eq hmem_b]
      exact hseg (hρ_mem n).1 (hρ_mem n).2
    -- Circular arc oscillation at radius `r₀` between `t₁` and `t₂`.
    have harc : ‖f ((r₀ : ℂ) * Complex.exp ((t₂ : ℂ) * I)) -
        f ((r₀ : ℂ) * Complex.exp ((t₁ : ℂ) * I))‖ ≤ A * τ ^ (2 * α) := by
      let ψ : ℝ → ℂ := fun t ↦ f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I))
      have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
          (fderiv ℝ f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I))
            ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I) * I)) t := fun t ↦ by
        have hmem : (r₀ : ℂ) * Complex.exp ((t : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr₀_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr₀_lt1
        have hfd : HasFDerivAt f (fderiv ℝ f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I)))
            ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I)) :=
          ((hf.1.2.2.1 _ hmem).1.differentiableAt (by simp)).hasFDerivAt
        have hexp : HasDerivAt (fun s : ℝ ↦ (r₀ : ℂ) * Complex.exp ((s : ℂ) * I))
            ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I) * I) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
          simpa [mul_assoc] using (h1.cexp.const_mul (r₀ : ℂ))
        exact hfd.comp_hasDerivAt t hexp
      have hbound_ψ : ∀ t : ℝ, ‖deriv ψ t‖ ≤ A * τ ^ (2 * α - 1) := fun t ↦ by
        rw [(hψ_deriv t).deriv]
        have hvec : ‖(r₀ : ℂ) * Complex.exp ((t : ℂ) * I) * I‖ = r₀ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
        calc ‖fderiv ℝ f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I))
                ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I) * I)‖
            ≤ ‖fderiv ℝ f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I))‖ *
                ‖(r₀ : ℂ) * Complex.exp ((t : ℂ) * I) * I‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I))‖ * r₀ := by rw [hvec]
          _ ≤ ‖fderiv ℝ f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I))‖ * 1 :=
              mul_le_mul_of_nonneg_left hr₀_lt1.le (norm_nonneg _)
          _ = ‖fderiv ℝ f ((r₀ : ℂ) * Complex.exp ((t : ℂ) * I))‖ := mul_one _
          _ ≤ A * (1 - r₀) ^ (2 * α - 1) := hgrad hr₀_half.le hr₀_lt1 t
          _ = A * τ ^ (2 * α - 1) := by congr 2; dsimp only [r₀]; ring
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
        (fun t _ ↦ (hψ_deriv t).differentiableAt) (fun t _ ↦ hbound_ψ t) convex_univ
        (mem_univ t₁) (mem_univ t₂)
      have hpow : τ ^ (2 * α - 1) * τ = τ ^ (2 * α) := by
        calc τ ^ (2 * α - 1) * τ = τ ^ (2 * α - 1) * τ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = τ ^ ((2 * α - 1) + 1) := (Real.rpow_add hτ_pos _ 1).symm
          _ = τ ^ (2 * α) := by congr 1; ring
      calc ‖ψ t₂ - ψ t₁‖
          ≤ A * τ ^ (2 * α - 1) * ‖t₂ - t₁‖ := hmvt
        _ = A * (τ ^ (2 * α - 1) * τ) := by rw [Real.norm_eq_abs]; ring
        _ = A * τ ^ (2 * α) := by rw [hpow]
    -- Combine the two radial steps and the circular arc step.
    calc ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖
        = ‖(F (Complex.exp ((t₂ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((t₂ : ℂ) * I))) +
            (f ((r₀ : ℂ) * Complex.exp ((t₂ : ℂ) * I)) -
              f ((r₀ : ℂ) * Complex.exp ((t₁ : ℂ) * I))) -
            (F (Complex.exp ((t₁ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((t₁ : ℂ) * I)))‖ := by
          congr 1; ring
      _ ≤ ‖(F (Complex.exp ((t₂ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((t₂ : ℂ) * I))) +
            (f ((r₀ : ℂ) * Complex.exp ((t₂ : ℂ) * I)) -
              f ((r₀ : ℂ) * Complex.exp ((t₁ : ℂ) * I)))‖ +
          ‖F (Complex.exp ((t₁ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((t₁ : ℂ) * I))‖ :=
          norm_sub_le _ _
      _ ≤ ‖F (Complex.exp ((t₂ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((t₂ : ℂ) * I))‖ +
          ‖f ((r₀ : ℂ) * Complex.exp ((t₂ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((t₁ : ℂ) * I))‖ +
          ‖F (Complex.exp ((t₁ : ℂ) * I)) - f ((r₀ : ℂ) * Complex.exp ((t₁ : ℂ) * I))‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (A / (2 * α)) * τ ^ (2 * α) + A * τ ^ (2 * α) + (A / (2 * α)) * τ ^ (2 * α) := by
          linarith [hrad_osc t₂, harc, hrad_osc t₁]
      _ = (A / α + A) * τ ^ (2 * α) := by ring
      _ ≤ C' * τ ^ (2 * α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ_pos.le _)

/-- Qualitative Lipschitz regularity: `‖fderiv ℝ f z‖` is uniformly bounded on `Metric.ball 0 1`. -/
private lemma exists_norm_fderiv_le_on_ball {K : ℝ} {f F : ℂ → ℂ}
    (hf : Complex.IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_bij : Set.BijOn F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hF_sph : Set.BijOn F (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ≤ M := by
  have hK1 : 1 ≤ K := hf.1.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hKinv_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
  have hpi : 0 < π := Real.pi_pos
  have hF_sph_norm : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ = 1 := fun ζ hζ ↦ by
    simpa [mem_sphere] using hF_sph.mapsTo hζ
  -- Initial `K⁻¹`-Hölder bound from the Mori--Hersch--Pfluger chord distortion theorem.
  have hinit : ∃ C : ℝ, IsBoundaryHolder F K⁻¹ C := by
    refine ⟨(2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * π ^ (1 - K⁻¹), by positivity, fun t₁ t₂ ht ↦ ?_⟩
    rcases eq_or_lt_of_le (abs_nonneg (t₂ - t₁)) with h0 | hpos
    · have heq : t₂ = t₁ := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
      rw [heq, sub_self, norm_zero]
      positivity
    · have hdist := (boundary_chord_distortion_of_isQuasiconformalHarmonicOn_unitBall
        hf hf0 hF_cont hF_eq hF_bij hF_sph hpos ht).2
      have hchord_le : ‖Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I)‖ ≤ |t₂ - t₁| := by
        rw [norm_exp_sub_exp_eq_two_mul_abs_sin]
        have hsin : |Real.sin ((t₂ - t₁) / 2)| ≤ |(t₂ - t₁) / 2| := Real.abs_sin_le_abs
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
        linarith
      have hpow : (|t₂ - t₁| / π) ^ (K⁻¹ - 1) * |t₂ - t₁| =
          π ^ (1 - K⁻¹) * |t₂ - t₁| ^ K⁻¹ := by
        rw [Real.div_rpow hpos.le hpi.le]
        have h1 : |t₂ - t₁| ^ (K⁻¹ - 1) * |t₂ - t₁| = |t₂ - t₁| ^ K⁻¹ := by
          calc |t₂ - t₁| ^ (K⁻¹ - 1) * |t₂ - t₁|
              = |t₂ - t₁| ^ (K⁻¹ - 1) * |t₂ - t₁| ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = |t₂ - t₁| ^ ((K⁻¹ - 1) + 1) := (Real.rpow_add hpos _ 1).symm
            _ = |t₂ - t₁| ^ K⁻¹ := by congr 1; ring
        have h2 : (π ^ (K⁻¹ - 1))⁻¹ = π ^ (1 - K⁻¹) := by
          rw [← Real.rpow_neg hpi.le]; congr 1; ring
        rw [div_eq_mul_inv, mul_assoc, mul_comm (π ^ (K⁻¹ - 1))⁻¹, ← mul_assoc, h1, h2, mul_comm]
      calc ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖
          ≤ (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (|t₂ - t₁| / π) ^ (K⁻¹ - 1) * |t₂ - t₁| :=
            hdist.trans (mul_le_mul_of_nonneg_left hchord_le (by positivity))
        _ = (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * π ^ (1 - K⁻¹) * |t₂ - t₁| ^ K⁻¹ := by
            rw [mul_assoc, hpow, ← mul_assoc]
  -- Helper: lowering the Hölder exponent preserves `IsBoundaryHolder` on `|t₂ - t₁| ≤ π`.
  have hmono_exp : ∀ {α β C : ℝ}, 0 < β → β ≤ α → IsBoundaryHolder F α C →
      ∃ C' : ℝ, IsBoundaryHolder F β C' := fun {α β C} _ hβα hH ↦ by
    refine ⟨C * π ^ (α - β), mul_nonneg hH.1 (Real.rpow_nonneg hpi.le _), fun t₁ t₂ ht ↦ ?_⟩
    rcases eq_or_lt_of_le (abs_nonneg (t₂ - t₁)) with h0 | hpos
    · have heq : t₂ = t₁ := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
      rw [heq, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hH.1 (Real.rpow_nonneg hpi.le _))
        (Real.rpow_nonneg (abs_nonneg _) _)
    · have hpow : |t₂ - t₁| ^ α ≤ π ^ (α - β) * |t₂ - t₁| ^ β := by
        have h1 : |t₂ - t₁| ^ (α - β) ≤ π ^ (α - β) :=
          Real.rpow_le_rpow hpos.le ht (sub_nonneg.mpr hβα)
        have h2 : |t₂ - t₁| ^ α = |t₂ - t₁| ^ (α - β) * |t₂ - t₁| ^ β := by
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
      calc ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖
          ≤ C * |t₂ - t₁| ^ α := hH.2 t₁ t₂ ht
        _ ≤ C * (π ^ (α - β) * |t₂ - t₁| ^ β) := mul_le_mul_of_nonneg_left hpow hH.1
        _ = C * π ^ (α - β) * |t₂ - t₁| ^ β := by ring
  -- Iterate the doubling step `n` times to reach exponent `min (2^n * K⁻¹) (4 / 5)`.
  have hiter : ∀ n : ℕ, ∃ C : ℝ, IsBoundaryHolder F (min ((2 : ℝ) ^ n * K⁻¹) (4 / 5)) C := by
    intro n
    induction n with
    | zero =>
      obtain ⟨C, hC⟩ := hinit
      simpa using hmono_exp (lt_min hKinv_pos (by norm_num)) (min_le_left _ _) hC
    | succ n ih =>
      obtain ⟨C, hC⟩ := ih
      set α := min ((2 : ℝ) ^ n * K⁻¹) (4 / 5)
      set β := min α (2 / 5)
      have hβ_pos : 0 < β := lt_min (lt_min (by positivity) (by norm_num)) (by norm_num)
      obtain ⟨C₁, hC₁⟩ := hmono_exp hβ_pos (min_le_left _ _) hC
      obtain ⟨C₂, hC₂⟩ := boundaryHolder_double_step hf hF_cont hF_eq hF_sph_norm
        hβ_pos (min_le_right _ _) hC₁
      have htarget_le : min ((2 : ℝ) ^ (n + 1) * K⁻¹) (4 / 5) ≤ 2 * β := by
        dsimp only [β, α]
        rw [pow_succ]
        rcases le_total ((2 : ℝ) ^ n * K⁻¹) (2 / 5) with hle | hge
        · have hm1 : min ((2 : ℝ) ^ n * K⁻¹) (4 / 5) = (2 : ℝ) ^ n * K⁻¹ :=
            min_eq_left (by linarith)
          rw [hm1, min_eq_left hle]
          exact le_trans (min_le_left _ _) (by ring_nf; rfl)
        · have hm2 : min (min ((2 : ℝ) ^ n * K⁻¹) (4 / 5)) (2 / 5) = 2 / 5 :=
            min_eq_right (le_min hge (by norm_num))
          rw [hm2]
          exact le_trans (min_le_right _ _) (by norm_num)
      exact hmono_exp (lt_min (by positivity) (by norm_num)) htarget_le hC₂
  -- Pick `n` large enough that `2^n * K⁻¹ > 1 / 2`.
  obtain ⟨n, hn⟩ := exists_nat_gt K
  have h2n : (K : ℝ) < (2 : ℝ) ^ n :=
    lt_of_lt_of_le hn (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self))
  have hgt_half : 1 / 2 < min ((2 : ℝ) ^ n * K⁻¹) (4 / 5) := by
    refine lt_min ?_ (by norm_num)
    have h1 : 1 < (2 : ℝ) ^ n * K⁻¹ := by
      rw [lt_mul_inv_iff₀ hK_pos]; linarith
    linarith
  obtain ⟨C, hC⟩ := hiter n
  exact exists_norm_fderiv_le_of_boundaryHolder_gt_half hf hF_cont hF_eq hF_sph_norm hgt_half hC

/-! ### Exact sharp Partyka--Sakan upper derivative bound -/

/-- **Exact Partyka--Sakan (2007) upper derivative bound**: if `f` is a $K$-quasiconformal harmonic
self-mapping of `Metric.ball 0 1` fixing `0` with continuous boundary homeomorphism extension `F`,
then for every `z ∈ Metric.ball 0 1`,
$$\|Df(z)\| \le K^{3K} 2^{5(K - K^{-1})/2}.$$ -/
theorem norm_fderiv_le_partykaSakanUpperBound {K : ℝ} {f F : ℂ → ℂ}
    (hf : Complex.IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_bij : Set.BijOn F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hF_sph : Set.BijOn F (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ f z‖ ≤ K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - K⁻¹) / 2) := by
  have hK1 : 1 ≤ K := hf.1.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hKinv_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
  have hKinv_le1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have hpi : 0 < π := Real.pi_pos
  have hF_sph_norm : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ = 1 := fun ζ hζ ↦ by
    simpa [mem_sphere] using hF_sph.mapsTo hζ
  obtain ⟨M₀, _, hM₀⟩ := exists_norm_fderiv_le_on_ball hf hf0 hF_cont hF_eq hF_bij hF_sph
  set S : Set ℝ := (fun w ↦ ‖fderiv ℝ f w‖) '' ball (0 : ℂ) 1
  have hS_ne : S.Nonempty := ⟨‖fderiv ℝ f 0‖, 0, mem_ball_self zero_lt_one, rfl⟩
  have hS_bdd : BddAbove S := ⟨M₀, by rintro _ ⟨w, hw, rfl⟩; exact hM₀ w hw⟩
  set M : ℝ := sSup S
  have hM_ge : ∀ w ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f w‖ ≤ M := fun w hw ↦
    le_csSup hS_bdd ⟨w, hw, rfl⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM_ge 0 (mem_ball_self zero_lt_one))
  -- Self-improving bound on `M`: `M ≤ K^3 * 2^(5(1 - K⁻²)/2) * M^(1 - K⁻¹)`.
  set B : ℝ := K ^ 3 * (2 : ℝ) ^ (5 * (1 - K⁻¹ ^ 2) / 2) * M ^ (1 - K⁻¹)
  have hB0 : 0 ≤ B := by positivity
  have hM_self : M ≤ B := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    -- For every `R ∈ (max ‖w‖ 0, 1)`, bound `‖Df(ζ)‖ ≤ R⁻¹ * B` on `sphere 0 R`.
    have hrad : ∀ {R : ℝ}, 0 < R → R < 1 → ∀ θ : ℝ,
        ‖fderiv ℝ f ((R : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤ R⁻¹ * B := by
      intro R hR0 hR1 θ
      have hpg := norm_fderiv_le_K_div_two_pi_integral_chord_sq hf hF_cont hF_eq
        hF_sph_norm hR0 hR1 θ
      have hint_lhs := intervalIntegrable_chord_sq_div_denom hF_cont hR0 hR1 θ
      have hp : -1 < K⁻¹ ^ 2 - 1 := by
        have : 0 < K⁻¹ ^ 2 := sq_pos_of_pos hKinv_pos
        linarith
      set c₀ : ℝ := R⁻¹ * (M ^ (1 - K⁻¹) * (2 : ℝ) ^ (5 * (1 - K⁻¹ ^ 2) / 2))
      have hint_rhs : IntervalIntegrable
          (fun s : ℝ ↦ c₀ * (|s| / π) ^ (K⁻¹ ^ 2 - 1)) volume (-π) π :=
        (intervalIntegrable_abs_div_pi_rpow hp).const_mul c₀
      have hmono :
          ∫ s in (-π)..π,
            ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
              ((1 - R) ^ 2 + 4 * R * Real.sin (s / 2) ^ 2) ≤
          ∫ s in (-π)..π, c₀ * (|s| / π) ^ (K⁻¹ ^ 2 - 1) := by
        refine intervalIntegral.integral_mono_ae_restrict (by linarith) hint_lhs hint_rhs ?_
        have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem measurableSet_Icc] with s hs0 hs_mem
        have hs_abs_le : |s| ≤ π := abs_le.mpr hs_mem
        have hs_abs_pos : 0 < |s| := abs_pos.mpr hs0
        have hsin_pos : 0 < |Real.sin (s / 2)| :=
          lt_of_lt_of_le (div_pos hs_abs_pos hpi) (abs_div_pi_le_abs_sin_half hs_abs_le)
        set chord : ℝ := 2 * |Real.sin (s / 2)|
        have hchord_pos : 0 < chord := by positivity
        have hchord_eq : ‖Complex.exp (((θ + s : ℝ) : ℂ) * I) -
            Complex.exp ((θ : ℂ) * I)‖ = chord := by
          rw [norm_exp_sub_exp_eq_two_mul_abs_sin]; simp [chord]
        set Q : ℝ :=
          ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ / chord
        have hQ0 : 0 ≤ Q := div_nonneg (norm_nonneg _) hchord_pos.le
        -- Upper bound 1: `Q ≤ M` from global Lipschitzness of `F`.
        have hQ_lip : Q ≤ M := by
          rw [div_le_iff₀ hchord_pos, ← hchord_eq]
          exact norm_sub_le_mul_of_norm_fderiv_le_on_ball hf.1.2.2.1 hF_cont hF_eq hM_ge
            (by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I])
            (by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I])
        -- Upper bound 2: `Q ≤ 2^(5(1 - K⁻¹)/2) * (|s|/π)^(K⁻¹ - 1)` from Mori--Hersch--Pfluger.
        have hQ_mhp : Q ≤ (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (|s| / π) ^ (K⁻¹ - 1) := by
          rw [div_le_iff₀ hchord_pos, ← hchord_eq]
          have hdiff : |(θ + s) - θ| = |s| := by simp
          have hd := (boundary_chord_distortion_of_isQuasiconformalHarmonicOn_unitBall
            hf hf0 hF_cont hF_eq hF_bij hF_sph (by rwa [hdiff]) (by rwa [hdiff])).2
          simpa only [hdiff] using hd
        -- Interpolate `Q² = Q^(1 - K⁻¹) * Q^(1 + K⁻¹)`.
        have hQ2 : Q ^ 2 ≤
            M ^ (1 - K⁻¹) * (2 : ℝ) ^ (5 * (1 - K⁻¹ ^ 2) / 2) * (|s| / π) ^ (K⁻¹ ^ 2 - 1) := by
          rcases eq_or_lt_of_le hQ0 with hQzero | hQpos
          · rw [← hQzero, zero_pow two_ne_zero]; positivity
          · have hsplit : Q ^ 2 = Q ^ (1 - K⁻¹) * Q ^ (1 + K⁻¹) := by
              rw [← Real.rpow_add hQpos]
              have h2 : (1 - K⁻¹) + (1 + K⁻¹) = (2 : ℝ) := by ring
              rw [h2, Real.rpow_two]
            have h1 : Q ^ (1 - K⁻¹) ≤ M ^ (1 - K⁻¹) :=
              Real.rpow_le_rpow hQ0 hQ_lip (sub_nonneg.mpr hKinv_le1)
            have h2 : Q ^ (1 + K⁻¹) ≤
                ((2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (|s| / π) ^ (K⁻¹ - 1)) ^ (1 + K⁻¹) :=
              Real.rpow_le_rpow hQ0 hQ_mhp (by positivity)
            have h2_simp :
                ((2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (|s| / π) ^ (K⁻¹ - 1)) ^ (1 + K⁻¹) =
                (2 : ℝ) ^ (5 * (1 - K⁻¹ ^ 2) / 2) * (|s| / π) ^ (K⁻¹ ^ 2 - 1) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_mul (div_pos hs_abs_pos hpi).le]
              congr 1 <;> congr 1 <;> ring
            rw [hsplit, mul_assoc]
            exact mul_le_mul h1 (h2_simp ▸ h2) (by positivity) (by positivity)
        -- Drop `(1 - R)²` from the denominator to pull out `R⁻¹ * Q²`.
        have hden : R * chord ^ 2 ≤ (1 - R) ^ 2 + 4 * R * Real.sin (s / 2) ^ 2 := by
          have hcsq : chord ^ 2 = 4 * Real.sin (s / 2) ^ 2 := by
            dsimp only [chord]; rw [mul_pow, sq_abs]; ring
          rw [hcsq]
          nlinarith [sq_nonneg (1 - R)]
        have hstep1 :
            ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
              ((1 - R) ^ 2 + 4 * R * Real.sin (s / 2) ^ 2) ≤ R⁻¹ * Q ^ 2 := by
          have hnum : ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) -
              F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 = chord ^ 2 * Q ^ 2 := by
            dsimp only [Q]; field_simp [hchord_pos.ne']
          rw [hnum]
          calc chord ^ 2 * Q ^ 2 / ((1 - R) ^ 2 + 4 * R * Real.sin (s / 2) ^ 2)
              ≤ chord ^ 2 * Q ^ 2 / (R * chord ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = R⁻¹ * Q ^ 2 := by field_simp [hR0.ne', hchord_pos.ne']
        calc ‖F (Complex.exp (((θ + s : ℝ) : ℂ) * I)) - F (Complex.exp ((θ : ℂ) * I))‖ ^ 2 /
                ((1 - R) ^ 2 + 4 * R * Real.sin (s / 2) ^ 2)
            ≤ R⁻¹ * Q ^ 2 := hstep1
          _ ≤ R⁻¹ * (M ^ (1 - K⁻¹) * (2 : ℝ) ^ (5 * (1 - K⁻¹ ^ 2) / 2) *
                (|s| / π) ^ (K⁻¹ ^ 2 - 1)) :=
              mul_le_mul_of_nonneg_left hQ2 (inv_nonneg.mpr hR0.le)
          _ = c₀ * (|s| / π) ^ (K⁻¹ ^ 2 - 1) := by dsimp only [c₀]; ring
      have heval : ∫ s in (-π)..π, c₀ * (|s| / π) ^ (K⁻¹ ^ 2 - 1) = c₀ * (2 * π * K ^ 2) := by
        rw [intervalIntegral.integral_const_mul, integral_abs_div_pi_rpow hp]
        congr 1
        have h1 : K⁻¹ ^ 2 - 1 + 1 = K⁻¹ ^ 2 := by ring
        rw [h1, inv_pow, div_inv_eq_mul]
      calc ‖fderiv ℝ f ((R : ℂ) * Complex.exp ((θ : ℂ) * I))‖
          ≤ K / (2 * π) * (c₀ * (2 * π * K ^ 2)) := by
            rw [← heval]
            exact hpg.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
        _ = R⁻¹ * B := by
            dsimp only [c₀, B]
            have hpi_ne : (2 * π : ℝ) ≠ 0 := by positivity
            field_simp [hpi_ne]
    -- Apply maximum principle on `sphere 0 R` and let `R → 1⁻`.
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hR_bound : ∀ {R : ℝ}, ‖w‖ < R → R < 1 → ‖fderiv ℝ f w‖ ≤ R⁻¹ * B := by
      intro R hwR hR1
      have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg w) hwR
      refine norm_fderiv_le_of_sphere_le hf.1.2.2.1 hR0 hR1 (fun ζ hζ ↦ ?_)
        (mem_ball_zero_iff.mpr hwR)
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere] using hζ
      have hpol : ζ = (R : ℂ) * Complex.exp ((Complex.arg ζ : ℂ) * I) := by
        rw [← hζR]; exact (Complex.norm_mul_exp_arg_mul_I ζ).symm
      rw [hpol]
      exact hrad hR0 hR1 (Complex.arg ζ)
    let rseq : ℕ → ℝ := fun n ↦ 1 - (1 - ‖w‖) / ((n : ℝ) + 2)
    have hr_tend : Tendsto rseq atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - ‖w‖) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (tendsto_add_atTop_nat 1)).const_mul (1 - ‖w‖)
        rw [mul_zero] at h1
        exact h1.congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hrhs_tend : Tendsto (fun n : ℕ ↦ (rseq n)⁻¹ * B) atTop (𝓝 B) := by
      simpa using (hr_tend.inv₀ one_ne_zero).mul_const B
    refine ge_of_tendsto hrhs_tend (Eventually.of_forall fun n ↦ ?_)
    have hlt1 : rseq n < 1 := by
      dsimp only [rseq]
      have : 0 < (1 - ‖w‖) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hw1) (by positivity)
      linarith
    have hwR : ‖w‖ < rseq n := by
      dsimp only [rseq]
      have : (1 - ‖w‖) / ((n : ℝ) + 2) < 1 - ‖w‖ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [sub_pos.mpr hw1]
      linarith
    exact hR_bound hwR hlt1
  -- Solve `M ≤ K^3 * 2^(5(1 - K⁻²)/2) * M^(1 - K⁻¹)` for `M`.
  have hM_le_U : M ≤ K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - K⁻¹) / 2) := by
    rcases eq_or_lt_of_le hM0 with hMzero | hMpos
    · rw [← hMzero]; positivity
    · have hMpow : M ^ K⁻¹ ≤ K ^ 3 * (2 : ℝ) ^ (5 * (1 - K⁻¹ ^ 2) / 2) := by
        have hfac : M = M ^ K⁻¹ * M ^ (1 - K⁻¹) := by
          rw [← Real.rpow_add hMpos]; simp
        have hpos2 : 0 < M ^ (1 - K⁻¹) := Real.rpow_pos_of_pos hMpos _
        have hle' : M ^ K⁻¹ * M ^ (1 - K⁻¹) ≤
            (K ^ 3 * (2 : ℝ) ^ (5 * (1 - K⁻¹ ^ 2) / 2)) * M ^ (1 - K⁻¹) := by
          simpa only [← hfac, B] using hM_self
        exact le_of_mul_le_mul_right hle' hpos2
      have hpowK := Real.rpow_le_rpow (by positivity) hMpow hK_pos.le
      have hlhs : (M ^ K⁻¹) ^ K = M := by
        rw [← Real.rpow_mul hM0, inv_mul_cancel₀ hK_pos.ne', Real.rpow_one]
      have hrhs : (K ^ 3 * (2 : ℝ) ^ (5 * (1 - K⁻¹ ^ 2) / 2)) ^ K =
          K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - K⁻¹) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast K 3, ← Real.rpow_mul hK_pos.le,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp1 : ((3 : ℕ) : ℝ) * K = 3 * K := by norm_num
        have hexp2 : 5 * (1 - K⁻¹ ^ 2) / 2 * K = 5 * (K - K⁻¹) / 2 := by
          field_simp [hK_pos.ne']
        rw [hexp1, hexp2]
      rwa [hlhs, hrhs] at hpowK
  exact (hM_ge z hz).trans hM_le_U

end PaperLib

end
