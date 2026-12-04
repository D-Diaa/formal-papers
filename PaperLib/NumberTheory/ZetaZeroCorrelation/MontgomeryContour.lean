/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Montgomery's Contour Shift, Horizontal-Strip `ζ'/ζ` Bounds, and Vertical-Line Integrals

This module defines Montgomery's zero sum, prime-power Dirichlet series, and rational kernel,
proves horizontal-strip partial-fraction, zero-avoidance, and digamma estimates for `ζ'/ζ`,
establishes the rectangular residue identity across `[-3/4, 5/4] × [-Y, Y]` under
`RiemannHypothesis`, and evaluates or bounds the improper vertical-line integrals on `Re s = 5/4`
and `Re s = -3/4`.

## Main declarations

* `RiemannZeta.PairCorrelation.montgomeryZeroSum`,
  `RiemannZeta.PairCorrelation.montgomeryDirichletSum`,
  `RiemannZeta.PairCorrelation.montgomeryDirichletSum_eq_sum_add_tsum`.
* `RiemannZeta.PairCorrelation.exists_norm_logDeriv_riemannZeta_sub_sum_zetaZerosIoc_sdiff_le`,
  `RiemannZeta.PairCorrelation.exists_good_height_and_logDeriv_strip_bound`,
  `RiemannZeta.PairCorrelation.exists_norm_logDeriv_riemannZeta_add_log_div_two_pi_le`,
  `RiemannZeta.PairCorrelation.exists_norm_neg_logDeriv_riemannZeta_neg_half_sub_two_pi_logScale_le`
* `RiemannZeta.PairCorrelation.montgomeryKernel`,
  `RiemannZeta.PairCorrelation.montgomery_contour_identity`
* `RiemannZeta.PairCorrelation.integral_right_line_montgomeryIntegrand`,
  `RiemannZeta.PairCorrelation.integral_right_line_montgomeryIntegrand_eq_sum_add_tsum`,
  `RiemannZeta.PairCorrelation.integral_montgomeryKernel_neg_three_fourths`,
  `RiemannZeta.PairCorrelation.exists_norm_integral_left_line_montgomeryIntegrand_le`
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction ComplexOrder

namespace RiemannZeta.PairCorrelation

/-! ## Section 1: Montgomery Zero Sum and Prime-Power Dirichlet Series -/

/-- Montgomery's explicit-formula zero sum at scale `x` and height `t` truncated at `T`,
`∑_{ρ ∈ zetaZerosIoc T} m_ρ x^{i (Im ρ - t)} * 2 / (1 + (t - Im ρ)^2)`. -/
noncomputable def montgomeryZeroSum (T x t : ℝ) : ℂ :=
  ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) *
    (x : ℂ) ^ (((ρ.im - t : ℝ) : ℂ) * I) * (2 / (1 + ((t - ρ.im : ℝ) : ℂ) ^ 2))

/-- Definitional unfolding of `montgomeryZeroSum`. -/
theorem montgomeryZeroSum_def (T x t : ℝ) :
    montgomeryZeroSum T x t = ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) *
      (x : ℂ) ^ (((ρ.im - t : ℝ) : ℂ) * I) * (2 / (1 + ((t - ρ.im : ℝ) : ℂ) ^ 2)) := by rfl

/-- `montgomeryZeroSum T x t` vanishes when `T ≤ 0`. -/
@[simp, grind =]
theorem montgomeryZeroSum_of_nonpos {T : ℝ} (hT : T ≤ 0) (x t : ℝ) :
    montgomeryZeroSum T x t = 0 := by
  rw [montgomeryZeroSum_def, zetaZerosIoc_eq_empty_of_nonpos hT, sum_empty]

/-- Evaluation of `montgomeryZeroSum T 1 t` at scale `x = 1`. -/
@[simp, grind =]
theorem montgomeryZeroSum_one (T t : ℝ) :
    montgomeryZeroSum T 1 t =
      ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (2 / (1 + ((t - ρ.im : ℝ) : ℂ) ^ 2)) := by
  rw [montgomeryZeroSum_def]
  exact sum_congr rfl fun ρ _ ↦ by rw [Complex.ofReal_one, Complex.one_cpow, mul_one]

/-- Continuity of `t ↦ montgomeryZeroSum T x t` for `0 < x`. -/
theorem continuous_montgomeryZeroSum (T : ℝ) {x : ℝ} (hx : 0 < x) :
    Continuous (montgomeryZeroSum T x) := by
  unfold montgomeryZeroSum; refine continuous_finsetSum _ fun ρ _ ↦ ?_
  have hexp : Continuous fun t : ℝ ↦ (((ρ.im - t : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
  have hcpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ (((ρ.im - t : ℝ) : ℂ) * I) :=
    hexp.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hden : Continuous fun t : ℝ ↦ (1 : ℂ) + ((t - ρ.im : ℝ) : ℂ) ^ 2 := continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).pow 2)
  refine (continuous_const.mul hcpow).mul (continuous_const.div hden fun t ↦ ?_)
  rw [show (1 : ℂ) + ((t - ρ.im : ℝ) : ℂ) ^ 2 = ((1 + (t - ρ.im) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Montgomery's two-sided prime-power Dirichlet series
`∑' n, (Λ(n) * min(n / x, x / n)) * n^{-1/2 - i t}`. -/
noncomputable def montgomeryDirichletSum (x t : ℝ) : ℂ :=
  ∑' n : ℕ, ((Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) : ℂ) *
    (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)

/-- Definitional unfolding of `montgomeryDirichletSum`. -/
theorem montgomeryDirichletSum_def (x t : ℝ) : montgomeryDirichletSum x t =
    ∑' n : ℕ, ((Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) : ℂ) *
      (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) := by rfl

/-- `montgomeryDirichletSum 0 t` vanishes by totalized division. -/
@[simp, grind =]
theorem montgomeryDirichletSum_zero_left (t : ℝ) : montgomeryDirichletSum 0 t = 0 := by
  simp [montgomeryDirichletSum_def, div_zero, zero_div]

private lemma summable_vonMangoldt_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ σ := by
  have hL : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (σ : ℂ) := by
    simpa only [LSeriesSummable, LSeries.term] using
      ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  refine hL.norm.congr fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn <;>
    simp [*, ArithmeticFunction.map_zero, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private lemma norm_montgomeryDirichletTerm_le {x : ℝ} (hx : 0 < x) (t : ℝ) (n : ℕ) :
    ‖((Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)‖ ≤
      x * ((Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hmin_nn : 0 ≤ min ((n : ℝ) / x) (x / (n : ℝ)) := le_min (by positivity) (by positivity)
  have hmin_le : min ((n : ℝ) / x) (x / (n : ℝ)) ≤ x / (n : ℝ) := min_le_right _ _
  have hpow : ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  have hcoef : ‖((Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) : ℂ)‖ =
      (Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) := by
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hmin_nn)]
  have hpow_eq : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
    congr 1; norm_num
  rw [norm_mul, hcoef, hpow]
  calc (Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (Λ n : ℝ) * (x / (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = x * ((Λ n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by ring
    _ = x * ((Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by rw [hpow_eq, ← div_eq_mul_inv]

/-- Absolute summability of the summands in `montgomeryDirichletSum x t` for `0 < x`. -/
theorem summable_montgomeryDirichletTerm {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Summable fun n : ℕ ↦ ((Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) : ℂ) *
      (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) := by
  have hmaj := (summable_vonMangoldt_div_rpow (σ := 3 / 2) (by norm_num)).mul_left x
  exact Summable.of_norm_bounded hmaj (norm_montgomeryDirichletTerm_le hx t)

/-- Continuity of `t ↦ montgomeryDirichletSum x t` for `0 < x`. -/
theorem continuous_montgomeryDirichletSum {x : ℝ} (hx : 0 < x) :
    Continuous (montgomeryDirichletSum x) := by
  unfold montgomeryDirichletSum
  refine continuous_tsum (fun n ↦ ?_)
    ((summable_vonMangoldt_div_rpow (σ := 3 / 2) (by norm_num)).mul_left x)
    (fun n t ↦ norm_montgomeryDirichletTerm_le hx t n)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [ArithmeticFunction.map_zero, zero_mul, Complex.ofReal_zero]; exact continuous_const
  · have hexp : Continuous fun t : ℝ ↦ -(1 / 2 : ℂ) - (t : ℂ) * I :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_const.mul (hexp.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))

/-- Summability of the tail `n > x` in `montgomeryDirichletSum_eq_sum_add_tsum`. -/
theorem summable_montgomeryDirichletTail (x t : ℝ) :
    Summable fun n : ℕ ↦
      if x < (n : ℝ) then (Λ n : ℂ) * (n : ℂ) ^ (-(3 / 2 : ℂ) - (t : ℂ) * I) else 0 := by
  refine Summable.of_norm_bounded (summable_vonMangoldt_div_rpow (σ := 3 / 2) (by norm_num))
    fun n ↦ ?_
  split_ifs with hlt
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      show (-(3 / 2 : ℂ) - (t : ℂ) * I).re = -(3 / 2 : ℝ) by simp,
      Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
  · rw [norm_zero]; exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

/-- Decomposition of `montgomeryDirichletSum x t` for `0 < x` into the finite sum over
`1 ≤ n ≤ ⌊x⌋₊` and the convergent tail over `x < n`. -/
theorem montgomeryDirichletSum_eq_sum_add_tsum {x : ℝ} (hx : 0 < x) (t : ℝ) :
    montgomeryDirichletSum x t =
      (x⁻¹ : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I)) +
        (x : ℂ) * ∑' n : ℕ,
          if x < (n : ℝ) then (Λ n : ℂ) * (n : ℂ) ^ (-(3 / 2 : ℂ) - (t : ℂ) * I) else 0 := by
  have hx_pos : 0 < x := hx
  let f : ℕ → ℂ := fun n ↦
    ((Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)
  have hf_sum : Summable f := summable_montgomeryDirichletTerm hx_pos t
  let S : Finset ℕ := Finset.Icc 1 ⌊x⌋₊
  have hfin : Summable fun n : ℕ ↦ if n ∈ S then f n else 0 :=
    summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [hn]
  have hcomp : Summable fun n : ℕ ↦ if n ∈ S then 0 else f n :=
    (hf_sum.sub hfin).congr fun n ↦ by by_cases hn : n ∈ S <;> simp [hn]
  have hsplit : ∑' n : ℕ, f n = (∑ n ∈ S, f n) + ∑' n : ℕ, if n ∈ S then 0 else f n := by
    rw [show ∑ n ∈ S, f n = ∑' n : ℕ, if n ∈ S then f n else 0 from
      (tsum_eq_sum (s := S) fun n hn ↦ by simp [hn]).trans
        (sum_congr rfl fun n hn ↦ by simp [hn]) |>.symm, ← hfin.tsum_add hcomp]
    exact tsum_congr fun n ↦ by by_cases hn : n ∈ S <;> simp [hn]
  rw [montgomeryDirichletSum_def]; change ∑' n : ℕ, f n = _; rw [hsplit]; congr 1
  · rw [mul_sum]; refine sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn1, hn_fl⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hn_fl
    have hmin : min ((n : ℝ) / x) (x / (n : ℝ)) = (n : ℝ) / x :=
      min_eq_left ((div_le_div_iff₀ hx_pos hn_pos).mpr (by nlinarith))
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1)
    have hpow : (n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) =
        (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) := by
      have h1 := (Complex.cpow_add (1 : ℂ) (-(1 / 2 : ℂ) - (t : ℂ) * I) hn_ne).symm
      rw [Complex.cpow_one] at h1; rw [h1]; congr 1; ring
    dsimp only [f]; rw [hmin, div_eq_mul_inv]; push_cast
    linear_combination (x : ℂ)⁻¹ * (Λ n : ℂ) * hpow
  · rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    by_cases hnS : n ∈ S
    · simp [hnS, not_lt.mpr ((Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hnS).2)]
    · simp only [hnS, ↓reduceIte]
      rcases eq_or_ne n 0 with rfl | hn0
      · have hnot : ¬ x < ((0 : ℕ) : ℝ) := by norm_num; linarith
        simp only [hnot, ↓reduceIte]; simp [f, ArithmeticFunction.map_zero]
      · have hgt : x < (n : ℝ) := by
          by_contra hle; push Not at hle
          exact hnS (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0,
            (Nat.le_floor_iff hx_pos.le).mpr hle⟩)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hmin : min ((n : ℝ) / x) (x / (n : ℝ)) = x / (n : ℝ) :=
          min_eq_right ((div_le_div_iff₀ hn_pos hx_pos).mpr (by nlinarith))
        have hpow : (n : ℂ)⁻¹ * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) =
            (n : ℂ) ^ (-(3 / 2 : ℂ) - (t : ℂ) * I) := by
          rw [← Complex.cpow_neg_one (n : ℂ), ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn0)]
          congr 1; ring
        simp only [hgt, ↓reduceIte]; dsimp only [f]; rw [hmin, div_eq_mul_inv]; push_cast
        linear_combination (x : ℂ) * (Λ n : ℂ) * hpow

/-! ## Section 2: Horizontal-Strip Bounds for `ζ'/ζ` and Digamma Asymptotics -/

private lemma abs_arg_le_two_pi_div_three_of_re_ge {z : ℂ} (hz : z ≠ 0)
    (hre : -(1 / 2 : ℝ) * ‖z‖ ≤ z.re) : |z.arg| ≤ Real.pi - Real.pi / 3 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcos_eq : z.re = ‖z‖ * Real.cos |z.arg| := by rw [Real.cos_abs, Complex.norm_mul_cos_arg]
  have hcos_val : Real.cos (Real.pi - Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos_le : Real.cos (Real.pi - Real.pi / 3) ≤ Real.cos |z.arg| :=
    le_of_mul_le_mul_left (by rw [← hcos_eq, hcos_val]; linarith) hpos
  by_contra! hlt
  linarith [Real.strictAntiOn_cos
    (show Real.pi - Real.pi / 3 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hlt]

private lemma logDeriv_completedRiemannZeta_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) = -logDeriv completedRiemannZeta s := by
  have hd : HasDerivAt completedRiemannZeta (deriv completedRiemannZeta (1 - s)) (1 - s) :=
    (differentiableAt_completedZeta (sub_ne_zero.mpr hs1.symm)
      (fun h ↦ hs0 (sub_eq_self.mp h))).hasDerivAt
  have hcomp : HasDerivAt (fun z : ℂ ↦ completedRiemannZeta (1 - z))
      (deriv completedRiemannZeta (1 - s) * (-1)) s := hd.comp s ((hasDerivAt_id s).const_sub 1)
  rw [show (fun z : ℂ ↦ completedRiemannZeta (1 - z)) = completedRiemannZeta from
    funext completedRiemannZeta_one_sub] at hcomp
  rw [logDeriv_apply, logDeriv_apply, hcomp.deriv, completedRiemannZeta_one_sub]; ring

private lemma logDeriv_completedRiemannZeta_eq_add {s : ℂ}
    (hs1 : s ≠ 1) (hs2 : s / 2 ∈ Complex.slitPlane) (hζ : riemannZeta s ≠ 0) :
    logDeriv completedRiemannZeta s =
      ((1 / 2 : ℂ) * Complex.digamma (s / 2) - ((Real.log Real.pi : ℝ) : ℂ) / 2) +
        logDeriv riemannZeta s := by
  let g : ℂ → ℂ := fun z ↦ TauCeti.logGamma (z / 2) - (z / 2) * ((Real.log Real.pi : ℝ) : ℂ)
  have hU : IsOpen {z : ℂ | z / 2 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_id.div_const 2)
  have heq : completedRiemannZeta =ᶠ[𝓝 s] fun z ↦ Complex.exp (g z) * riemannZeta z := by
    filter_upwards [hU.mem_nhds hs2] with z (hz2 : z / 2 ∈ Complex.slitPlane)
    have hz0 : z ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hz2 (by simp [h])
    have hexp_G : Complex.exp (g z) = Complex.Gammaℝ z := by
      dsimp only [g]
      rw [Complex.Gammaℝ_def, Complex.exp_sub, TauCeti.exp_logGamma hz2,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        Complex.ofReal_log Real.pi_pos.le, div_eq_mul_inv, ← Complex.exp_neg,
        show -(z / 2 * Complex.log (Real.pi : ℂ)) = Complex.log (Real.pi : ℂ) * (-z / 2) by ring,
        mul_comm]
    have hGz : Complex.Gammaℝ z ≠ 0 := hexp_G ▸ Complex.exp_ne_zero _
    rw [hexp_G, riemannZeta_def_of_ne_zero hz0]; field_simp [hGz]
  have hlg : HasDerivAt TauCeti.logGamma (Complex.digamma (s / 2)) (s / 2) := by
    rw [← TauCeti.deriv_logGamma hs2]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds hs2)).hasDerivAt
  have hdiv : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2 : ℂ) s := by
    simpa using (hasDerivAt_id' s).div_const (2 : ℂ)
  have hdg : HasDerivAt g
      ((1 / 2 : ℂ) * Complex.digamma (s / 2) - ((Real.log Real.pi : ℝ) : ℂ) / 2) s :=
    ((hlg.comp s hdiv).congr_deriv (mul_comm _ _)).sub
      ((hdiv.mul_const ((Real.log Real.pi : ℝ) : ℂ)).congr_deriv (by ring))
  have hd_exp := hdg.cexp
  have hld_eq : logDeriv completedRiemannZeta s =
      logDeriv (fun z : ℂ ↦ Complex.exp (g z) * riemannZeta z) s := by
    simp only [logDeriv_apply, heq.self_of_nhds, heq.deriv_eq]
  rw [hld_eq, logDeriv_fun_mul (f := fun z : ℂ ↦ Complex.exp (g z)) (g := riemannZeta) s
    (Complex.exp_ne_zero _) hζ hd_exp.differentiableAt (differentiableAt_riemannZeta hs1)]
  simp only [logDeriv_apply, hd_exp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Uniform bound on `‖logDeriv riemannZeta w‖` on the half-plane `5/4 ≤ w.re` by the convergent
Dirichlet series `∑' n, Λ(n) / n^{5/4}`. -/
theorem norm_logDeriv_riemannZeta_le_of_re_ge_five_fourths {w : ℂ} (hw : (5 / 4 : ℝ) ≤ w.re) :
    ‖logDeriv riemannZeta w‖ ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ) := by
  have hLw : LSeries (fun n ↦ (Λ n : ℂ)) w = -logDeriv riemannZeta w := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by linarith)
    rw [logDeriv_apply, ← neg_div]; simpa only [LSeries] using h
  have hsum54 := summable_vonMangoldt_div_rpow (σ := 5 / 4) (by norm_num)
  have hterm : ∀ n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) w n‖ ≤
      (Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ) := fun n ↦ by
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      gcongr
  have hLw_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum54
  rw [← norm_neg, ← hLw, LSeries]
  exact (norm_tsum_le_tsum_norm hLw_sum).trans (hLw_sum.tsum_le_tsum hterm hsum54)

private lemma norm_log_sub_ofReal_log_abs_le {y : ℝ} (hy : 2 < |y|) {w : ℂ}
    (hw_re : |w.re| ≤ 1) (hw_im : |w.im| = |y| / 2) :
    ‖Complex.log w - (Real.log |y| : ℂ)‖ ≤ Real.log 2 + Real.pi := by
  have hw_lo : |y| / 2 ≤ ‖w‖ := hw_im ▸ Complex.abs_im_le_norm w
  have hw_hi : ‖w‖ ≤ |y| := by linarith [Complex.norm_le_abs_re_add_abs_im w]
  have hlog_lo : Real.log |y| - Real.log 2 ≤ Real.log ‖w‖ := by
    rw [← Real.log_div (by linarith) (by norm_num)]; exact Real.log_le_log (by linarith) hw_lo
  have hlog_hi : Real.log ‖w‖ ≤ Real.log |y| := Real.log_le_log (by linarith) hw_hi
  rw [show Complex.log w - (Real.log |y| : ℂ) =
      ((Real.log ‖w‖ - Real.log (|y|) : ℝ) : ℂ) + (w.arg : ℂ) * I by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) (Complex.abs_arg_le_pi w)

/-- Uniform functional-equation and digamma estimate on the vertical strip `-1 ≤ σ ≤ -1/4`: there
exists an absolute constant `C > 0` such that
`‖-logDeriv riemannZeta (σ + y * I) - log (max |y| 2)‖ ≤ C` for all `σ ∈ [-1, -1/4]` and `y : ℝ`. -/
theorem exists_norm_neg_logDeriv_riemannZeta_sub_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (-1 : ℝ) (-1 / 4), ∀ y : ℝ,
      ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) - (Real.log (max |y| 2) : ℂ)‖ ≤ C := by
  let K : Set ℂ := Set.Icc (-1 : ℝ) (-1 / 4) ×ℂ Set.Icc (-2 : ℝ) 2
  have hK_cont : ContinuousOn (fun s : ℂ ↦ -logDeriv riemannZeta s) K := by
    refine ContinuousOn.neg fun s hs ↦ ?_
    have hs1 : s ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [hs.1.2]
    have hζ := RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
      (by linarith [hs.1.1]) (by linarith [hs.1.2])
    exact (((analyticOn_riemannZeta s hs1).deriv.continuousAt).div
      (analyticOn_riemannZeta s hs1).continuousAt hζ).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hK_cont
  let C_L : ℝ := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)
  have hC_L_nn : 0 ≤ C_L := tsum_nonneg fun n ↦
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  let C_dig : ℝ := 1 + 4 / (1 - Real.cos (Real.pi / 3)) ^ 2
  have hC_dig_nn : 0 ≤ C_dig := by positivity
  let B : ℝ := max (max 1 (M₀ + Real.log 2))
    (C_L + C_dig + |Real.log Real.pi| + Real.log 2 + Real.pi + 1)
  refine ⟨B, by positivity, fun σ hσ y ↦ ?_⟩
  by_cases hy2 : |y| ≤ 2
  · rw [max_eq_right hy2]
    have hb1 := hM₀ ((σ : ℂ) + (y : ℂ) * I) ⟨by simpa using hσ, by simpa [abs_le] using hy2⟩
    have hb2 : ‖(Real.log 2 : ℂ)‖ = Real.log 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos one_lt_two)]
    have hB_lo : M₀ + Real.log 2 ≤ B :=
      le_trans (le_max_right 1 (M₀ + Real.log 2)) (le_max_left _ _)
    linarith [norm_sub_le (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) (Real.log 2 : ℂ)]
  · push Not at hy2
    set s : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = y := by simp [s]
    have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy2; linarith
    have hs0 : s ≠ 0 := fun h ↦ hy_ne (by simpa [hs_im] using congrArg Complex.im h)
    have hs1 : s ≠ 1 := fun h ↦ hy_ne (by simpa [hs_im] using congrArg Complex.im h)
    have hs2_slit : s / 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hs_im, hy_ne]))
    have h1s2_slit : (1 - s) / 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hs_im, hy_ne]))
    have h1s_re : (5 / 4 : ℝ) ≤ (1 - s).re := by simp [hs_re]; linarith [hσ.2]
    have hfe := logDeriv_completedRiemannZeta_one_sub hs0 hs1
    rw [logDeriv_completedRiemannZeta_eq_add hs1 hs2_slit
        (RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
          (by rw [hs_re]; linarith [hσ.1]) (by rw [hs_re]; linarith [hσ.2])),
      logDeriv_completedRiemannZeta_eq_add (fun h ↦ hs0 (sub_eq_self.mp h)) h1s2_slit
        (riemannZeta_ne_zero_of_one_le_re (by linarith))] at hfe
    set d₁ : ℂ := Complex.digamma (s / 2) - Complex.log (s / 2)
    set d₂ : ℂ := Complex.digamma ((1 - s) / 2) - Complex.log ((1 - s) / 2)
    set l₁ : ℂ := Complex.log (s / 2) - (Real.log |y| : ℂ)
    set l₂ : ℂ := Complex.log ((1 - s) / 2) - (Real.log |y| : ℂ)
    have hident : -logDeriv riemannZeta s - (Real.log (max |y| 2) : ℂ) =
        logDeriv riemannZeta (1 - s) + (1 / 2 : ℂ) * ((d₁ + d₂) + (l₁ + l₂)) -
          (Real.log Real.pi : ℂ) := by
      dsimp only [d₁, d₂, l₁, l₂]; rw [max_eq_left hy2.le]; linear_combination -hfe
    have hs2_norm : 1 ≤ ‖s / 2‖ := by
      have him : |(s / 2).im| = |y| / 2 := by simp [hs_im, abs_div]
      linarith [him ▸ Complex.abs_im_le_norm (s / 2)]
    have h1s2_norm : 1 ≤ ‖(1 - s) / 2‖ := by
      have him : |((1 - s) / 2).im| = |y| / 2 := by simp [hs_im, abs_div]
      linarith [him ▸ Complex.abs_im_le_norm ((1 - s) / 2)]
    have hs2_arg : |(s / 2).arg| ≤ Real.pi - Real.pi / 3 :=
      abs_arg_le_two_pi_div_three_of_re_ge (Complex.slitPlane_ne_zero hs2_slit)
        (by rw [show (s / 2).re = σ / 2 by simp [hs_re]]; linarith [hσ.1])
    have h1s2_arg : |((1 - s) / 2).arg| ≤ Real.pi - Real.pi / 3 :=
      abs_arg_le_two_pi_div_three_of_re_ge (Complex.slitPlane_ne_zero h1s2_slit)
        (by have : 0 < ((1 - s) / 2).re := by simp [hs_re]; linarith [hσ.2]
            linarith [norm_nonneg ((1 - s) / 2)])
    have hdig1 : ‖d₁‖ ≤ C_dig := (Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 3)
      (by positivity) (by linarith [Real.pi_pos]) hs2_arg).trans (div_le_self hC_dig_nn hs2_norm)
    have hdig2 : ‖d₂‖ ≤ C_dig := (Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 3)
      (by positivity) (by linarith [Real.pi_pos]) h1s2_arg).trans (div_le_self hC_dig_nn h1s2_norm)
    have hlog1 : ‖l₁‖ ≤ Real.log 2 + Real.pi := by
      refine norm_log_sub_ofReal_log_abs_le hy2 ?_ (by simp [hs_im, abs_div])
      simp only [div_ofNat_re, hs_re, abs_div, Nat.abs_ofNat]
      rw [div_le_one zero_lt_two, abs_le]; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hlog2 : ‖l₂‖ ≤ Real.log 2 + Real.pi := by
      refine norm_log_sub_ofReal_log_abs_le hy2 ?_ (by simp [hs_im, abs_div])
      simp only [div_ofNat_re, sub_re, one_re, hs_re, abs_div, Nat.abs_ofNat]
      rw [div_le_one zero_lt_two, abs_le]; exact ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hL1s := norm_logDeriv_riemannZeta_le_of_re_ge_five_fourths h1s_re
    have t1 := norm_sub_le (logDeriv riemannZeta (1 - s) + (1 / 2 : ℂ) * ((d₁ + d₂) + (l₁ + l₂)))
      (Real.log Real.pi : ℂ)
    have t2 := norm_add_le (logDeriv riemannZeta (1 - s)) ((1 / 2 : ℂ) * ((d₁ + d₂) + (l₁ + l₂)))
    have t3 := norm_add_le (d₁ + d₂) (l₁ + l₂)
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] at t1 t2
    rw [hident]
    linarith [norm_add_le d₁ d₂, norm_add_le l₁ l₂,
      (le_max_right _ _ : C_L + C_dig + |Real.log Real.pi| + Real.log 2 + Real.pi + 1 ≤ B)]

/-- Uniform functional-equation asymptotic `logDeriv ζ (σ + τ * I) = -log ((|τ| + 2) / (2π)) + O(1)`
on the vertical strip `-1 ≤ σ ≤ -1/4`. -/
theorem exists_norm_logDeriv_riemannZeta_add_log_div_two_pi_le :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (-1 : ℝ) (-1 / 4), ∀ τ : ℝ,
      ‖logDeriv riemannZeta ((σ : ℂ) + (τ : ℂ) * I) +
          (Real.log ((|τ| + 2) / (2 * Real.pi)) : ℂ)‖ ≤ C := by
  obtain ⟨C₀, hC₀, hfe⟩ := exists_norm_neg_logDeriv_riemannZeta_sub_log_le
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C₀ + Real.log 2 + |Real.log (2 * Real.pi)|, by positivity, fun σ hσ τ ↦ ?_⟩
  have h1 := hfe σ hσ τ
  have hlog_lo : Real.log (max |τ| 2) ≤ Real.log (|τ| + 2) :=
    Real.log_le_log (by positivity)
      (max_le (by linarith [abs_nonneg τ]) (by linarith [abs_nonneg τ]))
  have hlog_hi : Real.log (|τ| + 2) ≤ Real.log (max |τ| 2) + Real.log 2 := by
    calc Real.log (|τ| + 2) ≤ Real.log (2 * max |τ| 2) :=
          Real.log_le_log (by positivity) (by linarith [le_max_left |τ| 2, le_max_right |τ| 2])
      _ = Real.log (max |τ| 2) + Real.log 2 := by
          rw [Real.log_mul two_ne_zero (by positivity), add_comm]
  have hdiff_log : |Real.log (max |τ| 2) - Real.log ((|τ| + 2) / (2 * Real.pi))| ≤
      Real.log 2 + |Real.log (2 * Real.pi)| := by
    rw [Real.log_div (by positivity) (by positivity),
      show Real.log (max |τ| 2) - (Real.log (|τ| + 2) - Real.log (2 * Real.pi)) =
        (Real.log (max |τ| 2) - Real.log (|τ| + 2)) + Real.log (2 * Real.pi) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl)
  rw [show ‖logDeriv riemannZeta ((σ : ℂ) + (τ : ℂ) * I) +
        (Real.log ((|τ| + 2) / (2 * Real.pi)) : ℂ)‖ =
      ‖(-logDeriv riemannZeta ((σ : ℂ) + (τ : ℂ) * I) - (Real.log (max |τ| 2) : ℂ)) +
        ((Real.log (max |τ| 2) - Real.log ((|τ| + 2) / (2 * Real.pi)) : ℝ) : ℂ)‖ by
    rw [← norm_neg]; congr 1; push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]; linarith

/-- Digamma asymptotic on the line `Re s = -1/2`:
there exists an absolute constant `C > 0` such that for all `t ≥ 2`,
`‖-logDeriv riemannZeta (-1/2 + t * I) - 2 * π * logScale t‖ ≤ C`. -/
theorem exists_norm_neg_logDeriv_riemannZeta_neg_half_sub_two_pi_logScale_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      ‖-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I) -
          ((2 * Real.pi * logScale t : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, hfe⟩ := exists_norm_neg_logDeriv_riemannZeta_sub_log_le
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have h1 := hfe (-1 / 2) (by constructor <;> norm_num) t
  rwa [show ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I = (-1 / 2 : ℂ) + (t : ℂ) * I by push_cast; ring,
    show Real.log (max |t| 2) = 2 * Real.pi * logScale t by
      rw [abs_of_nonneg (by linarith), max_eq_left ht, logScale_def,
        mul_div_cancel₀ _ (by positivity)]] at h1

private lemma meromorphicOrderAt_riemannZeta_of_ne_one {s : ℂ} (hs1 : s ≠ 1) :
    meromorphicOrderAt riemannZeta s = ((zeroMultiplicity s : ℤ) : WithTop ℤ) := by
  rw [(analyticOn_riemannZeta s hs1).meromorphicOrderAt_eq, zeroMultiplicity_def,
    ← ENat.natCast_toNat (analyticOrderAt_riemannZeta_ne_top hs1)]; rfl

private lemma zetaZeroOrder_eq_zeroMultiplicity_of_ne_one {s : ℂ} (hs1 : s ≠ 1) :
    RiemannZeta.zetaZeroOrder s = zeroMultiplicity s := by
  have han_inv : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) s :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hs1)
  have hord_inv : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) s = 0 := by
    rw [han_inv.meromorphicOrderAt_eq,
      han_inv.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hs1))]; rfl
  have heq : riemannZeta =ᶠ[𝓝[≠] s] fun z : ℂ ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs1)] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have hord := meromorphicOrderAt_riemannZeta_of_ne_one hs1
  rw [meromorphicOrderAt_congr heq,
    show (fun z : ℂ ↦ (z - 1)⁻¹ * riemannZeta₁ z) = (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ from rfl,
    meromorphicOrderAt_mul han_inv.meromorphicAt
      (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt,
    hord_inv, zero_add, RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq] at hord
  exact Int.ofNat.inj (WithTop.coe_inj.mp hord)

/-- Local partial-fraction expansion of `logDeriv riemannZeta` on `-3/4 ≤ σ ≤ 5/4` for `10 ≤ u`:
subtracting the nearby zeros in
`zetaZerosIoc (u + 1) \ zetaZerosIoc (u - 1)` leaves an `O(log u)` remainder. -/
theorem exists_norm_logDeriv_riemannZeta_sub_sum_zetaZerosIoc_sdiff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 10 ≤ u → ∀ σ ∈ Set.Icc (-3 / 4 : ℝ) (5 / 4),
      riemannZeta ((σ : ℂ) + (u : ℂ) * I) ≠ 0 → ‖logDeriv riemannZeta ((σ : ℂ) + (u : ℂ) * I) -
        ∑ ρ ∈ zetaZerosIoc (u + 1) \ zetaZerosIoc (u - 1),
          (zeroMultiplicity ρ : ℂ) / (((σ : ℂ) + (u : ℂ) * I) - ρ)‖ ≤ C * Real.log u := by
  obtain ⟨C₁, hC₁, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * C₁ + 2 * C₂ + 1 / Real.log 2, by positivity, fun u hu σ hσ hζ ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (u : ℂ) * I; set c : ℂ := (2 : ℂ) + (u : ℂ) * I
  set S : Finset ℂ := RiemannZeta.zetaZerosInClosedBall c 4
  set Z : Finset ℂ := zetaZerosIoc (u + 1) \ zetaZerosIoc (u - 1)
  have hs_ball : s ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm, show s - c = ((σ - 2 : ℝ) : ℂ) by
      dsimp only [s, c]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith
  have hZ_sub : Z ⊆ S := fun ρ hρ ↦ by
    rw [Finset.mem_sdiff] at hρ; have hρ_up := mem_zetaZerosIoc.mp hρ.1
    have hρ_lo : u - 1 < ρ.im := by
      by_contra hle; push Not at hle; exact hρ.2 (mem_zetaZerosIoc.mpr ⟨hρ_up.1, hρ_up.2.1, hle⟩)
    have hre0 := re_pos_of_mem_zetaZerosIoc hρ.1; have hre1 := re_lt_one_of_mem_zetaZerosIoc hρ.1
    rw [RiemannZeta.mem_zetaZerosInClosedBall, mem_closedBall, dist_eq_norm]
    refine ⟨(Complex.norm_le_abs_re_add_abs_im (ρ - c)).trans ?_,
      (RiemannZeta.riemannZeta₁_eq_zero_iff (ne_one_of_mem_zetaZerosIoc hρ.1)).mpr hρ_up.1⟩
    rw [show (ρ - c).re = ρ.re - 2 by simp [c], show (ρ - c).im = ρ.im - u by simp [c]]
    linarith [abs_le.mpr (⟨by linarith, by linarith⟩ : -2 ≤ ρ.re - 2 ∧ ρ.re - 2 ≤ 2),
      abs_le.mpr (⟨by linarith, by linarith [hρ_up.2.2]⟩ : -1 ≤ ρ.im - u ∧ ρ.im - u ≤ 1)]
  have hsum_split : (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) =
      (∑ ρ ∈ S \ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) +
        ∑ ρ ∈ Z, (zeroMultiplicity ρ : ℂ) / (s - ρ) := by
    rw [← sum_sdiff hZ_sub]; congr 1; exact sum_congr rfl fun ρ hρ ↦ by
      rw [zetaZeroOrder_eq_zeroMultiplicity_of_ne_one
        (ne_one_of_mem_zetaZerosIoc (Finset.mem_sdiff.mp hρ).1)]
  have htail : ‖∑ ρ ∈ S \ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤
      C₂ * Real.log (|u| + 2) := by
    refine ((norm_sum_le _ _).trans (sum_le_sum fun ρ hρ ↦ ?_)).trans
      ((show (∑ ρ ∈ S \ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ)) ≤
          ((∑ ρ ∈ S, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) by
        rw [Nat.cast_sum]
        exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _).trans
          (hcnt u))
    rw [Finset.mem_sdiff] at hρ; have hρS := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ.1
    have him_c : |ρ.im - u| ≤ 4 := (show ρ.im - u = (ρ - c).im by simp [c]) ▸
      (Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using hρS.1)
    have hρ_im_pos : 0 < ρ.im := by linarith [(abs_le.mp him_c).1]
    have hζρ : riemannZeta ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff fun h ↦ by
      have := congrArg Complex.im h; rw [one_im] at this; linarith).mp hρS.2
    have hgap : 1 ≤ |u - ρ.im| := by
      by_contra hlt; push Not at hlt; have hlt' := abs_lt.mp hlt
      exact hρ.2 (Finset.mem_sdiff.mpr ⟨mem_zetaZerosIoc.mpr ⟨hζρ, hρ_im_pos, by linarith⟩,
        fun hmem ↦ by linarith [(mem_zetaZerosIoc.mp hmem).2.2]⟩)
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (Nat.cast_nonneg _)
      (hgap.trans ((show (s - ρ).im = u - ρ.im by simp [s]) ▸ Complex.abs_im_le_norm _))
  have him_s1 : (s - 1).im = u := by simp [s]
  have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := norm_inv (s - 1) ▸ inv_le_one_of_one_le₀
    ((show (1 : ℝ) ≤ |(s - 1).im| by rw [him_s1, abs_of_nonneg (by linarith)]; linarith).trans
      (Complex.abs_im_le_norm _))
  set rem : ℂ := logDeriv riemannZeta s + (s - 1)⁻¹ -
    ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)
  have hpf_s : ‖rem‖ ≤ C₁ * Real.log (|u| + 2) := hpf u s hs_ball hs1 hζ
  have hlog_u2 : Real.log (|u| + 2) ≤ 2 * Real.log u := by
    rw [abs_of_nonneg (by linarith)]
    exact (Real.log_le_log (by linarith) (by nlinarith : u + 2 ≤ u ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have h1_le_log : 1 ≤ (1 / Real.log 2) * Real.log u := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact Real.log_le_log (by norm_num) (by linarith)
  rw [show logDeriv riemannZeta s - ∑ ρ ∈ Z, (zeroMultiplicity ρ : ℂ) / (s - ρ) =
    (rem - (s - 1)⁻¹) + ∑ ρ ∈ S \ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ) by
      dsimp only [rem]; rw [hsum_split]; ring]
  nlinarith [norm_add_le (rem - (s - 1)⁻¹)
    (∑ ρ ∈ S \ Z, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)), norm_sub_le rem (s - 1)⁻¹]

/-- Good-height horizontal-line avoidance and `O((log T)^2)` bound across `[-3/4, 5/4]`: for every
`T ≥ 2`, there exists `Y ∈ [2T + 10, 2T + 11]`
avoiding all zero ordinates such that `‖logDeriv riemannZeta (σ ± Y * I)‖ ≤ C * (log T)^2`
uniformly for `σ ∈ [-3/4, 5/4]`. -/
theorem exists_good_height_and_logDeriv_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ Y ∈ Set.Icc (2 * T + 10) (2 * T + 11),
        (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ Y) ∧
        ∀ σ ∈ Set.Icc (-3 / 4 : ℝ) (5 / 4),
          ‖logDeriv riemannZeta ((σ : ℂ) + (Y : ℂ) * I)‖ ≤ C * (Real.log T) ^ 2 ∧
          ‖logDeriv riemannZeta ((σ : ℂ) - (Y : ℂ) * I)‖ ≤ C * (Real.log T) ^ 2 := by
  obtain ⟨C₁, hC₁, hgood⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨C₂, hC₂, hfe⟩ := exists_norm_neg_logDeriv_riemannZeta_sub_log_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := max (16 * C₁) ((C₂ / Real.log 2 + 4) / Real.log 2)
  refine ⟨C, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨Y, hY_lo, hY_hi, hno_zero, hbd⟩ := hgood (2 * T + 10) (by linarith)
  have hY_hi' : Y ≤ 2 * T + 11 := by linarith
  refine ⟨Y, ⟨hY_lo, hY_hi'⟩, hno_zero, fun σ hσ ↦ ?_⟩
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT
  have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT_ge
  have h1_le : 1 ≤ (1 / Real.log 2) * Real.log T := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogT_ge
  have hT4 : 2 * T + 11 ≤ T ^ 4 := by
    have h0 : 0 ≤ T - 2 := by linarith
    have hprod : 0 ≤ (T - 2) * (T ^ 3 + 2 * T ^ 2 + 4 * T + 6) := by positivity
    linarith [show (T - 2) * (T ^ 3 + 2 * T ^ 2 + 4 * T + 6) = T ^ 4 - 2 * T - 12 by ring]
  have hlog_Y : Real.log Y ≤ 4 * Real.log T :=
    (Real.log_le_log (by linarith) (hY_hi'.trans hT4)).trans_eq (by rw [Real.log_pow]; norm_num)
  by_cases hσ_half : (-1 / 2 : ℝ) ≤ σ
  · obtain ⟨hpos_bd, hneg_bd⟩ := hbd σ hσ_half (by linarith [hσ.2])
    have hlog_2T10 := (Real.log_le_log (by linarith) hY_lo).trans hlog_Y
    have hsq : C₁ * (Real.log (2 * T + 10)) ^ 2 ≤ C * (Real.log T) ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_2T10 2)
        hC₁.le).trans (by rw [show C₁ * (4 * Real.log T) ^ 2 = 16 * C₁ * (Real.log T) ^ 2 by ring]
                          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    exact ⟨hpos_bd.trans hsq, hneg_bd.trans hsq⟩
  · push Not at hσ_half
    have hside : ∀ y : ℝ, |y| = Y →
        ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * (Real.log T) ^ 2 := by
      intro y hy
      have hfey := hfe σ ⟨by linarith [hσ.1], by linarith⟩ y
      rw [hy, max_eq_left (by linarith : (2 : ℝ) ≤ Y)] at hfey
      have hsub := norm_add_le
        (-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) - (Real.log Y : ℂ)) (Real.log Y : ℂ)
      rw [sub_add_cancel, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by linarith))] at hsub
      have hc2 : C₂ ≤ (C₂ / Real.log 2) * Real.log T := by
        linarith [mul_le_mul_of_nonneg_left h1_le hC₂.le,
          show C₂ * (1 / Real.log 2 * Real.log T) = C₂ / Real.log 2 * Real.log T by ring]
      calc ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖
          ≤ (C₂ / Real.log 2 + 4) * Real.log T := by linarith
        _ ≤ ((C₂ / Real.log 2 + 4) / Real.log 2) * (Real.log T) ^ 2 := by
            rw [show ((C₂ / Real.log 2 + 4) / Real.log 2) * (Real.log T) ^ 2 =
              (C₂ / Real.log 2 + 4) * ((1 / Real.log 2) * (Real.log T) ^ 2) by ring]
            exact mul_le_mul_of_nonneg_left
              (by linarith [mul_le_mul_of_nonneg_right h1_le hlogT_pos.le, sq (Real.log T)])
              (by positivity)
        _ ≤ C * (Real.log T) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    refine ⟨hside Y (abs_of_nonneg (by linarith)), ?_⟩
    rw [show (σ : ℂ) - (Y : ℂ) * I = (σ : ℂ) + ((-Y : ℝ) : ℂ) * I by push_cast; ring]
    exact hside (-Y) (by rw [abs_neg, abs_of_nonneg (by linarith)])

/-! ## Section 3: Montgomery Kernel and Rectangular Contour Identity -/

/-- Montgomery's shifted rational kernel
`x^{s - 1/2 - i t} * ((s - i t - 3/2)⁻¹ - (s - i t + 1/2)⁻¹)`. -/
noncomputable def montgomeryKernel (x t : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ (s - 1 / 2 - (t : ℂ) * I) * ((s - (t : ℂ) * I - 3 / 2)⁻¹ - (s - (t : ℂ) * I + 1 / 2)⁻¹)

/-- Definitional unfolding of `montgomeryKernel`. -/
theorem montgomeryKernel_def (x t : ℝ) (s : ℂ) :
    montgomeryKernel x t s = (x : ℂ) ^ (s - 1 / 2 - (t : ℂ) * I) *
      ((s - (t : ℂ) * I - 3 / 2)⁻¹ - (s - (t : ℂ) * I + 1 / 2)⁻¹) := by rfl

/-- Evaluation of `montgomeryKernel x t` at the shifted critical-line point `1/2 + t * I`. -/
@[simp, grind =]
theorem montgomeryKernel_half_add_mul_I (x t : ℝ) :
    montgomeryKernel x t ((2⁻¹ : ℂ) + (t : ℂ) * I) = -2 := by
  rw [montgomeryKernel_def,
    show (2⁻¹ : ℂ) + (t : ℂ) * I - 1 / 2 - (t : ℂ) * I = 0 by ring,
    show (2⁻¹ : ℂ) + (t : ℂ) * I - (t : ℂ) * I - 3 / 2 = -1 by ring,
    show (2⁻¹ : ℂ) + (t : ℂ) * I - (t : ℂ) * I + 1 / 2 = 1 by ring, Complex.cpow_zero]
  norm_num

private lemma analyticAt_cpow_shift {x t : ℝ} (hx : 0 < x) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z - 1 / 2 - (t : ℂ) * I)) s := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [show (fun z : ℂ ↦ (x : ℂ) ^ (z - 1 / 2 - (t : ℂ) * I)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (x : ℂ) * (z - 1 / 2 - (t : ℂ) * I)) from
    funext fun _ ↦ Complex.cpow_def_of_ne_zero hx_ne _]
  exact (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).sub analyticAt_const)).cexp

private lemma analyticAt_montgomeryKernel {x t : ℝ} (hx : 0 < x) {s : ℂ}
    (hs1 : s - (t : ℂ) * I - 3 / 2 ≠ 0) (hs0 : s - (t : ℂ) * I + 1 / 2 ≠ 0) :
    AnalyticAt ℂ (montgomeryKernel x t) s :=
  (analyticAt_cpow_shift hx s).mul
    ((((analyticAt_id.sub analyticAt_const).sub analyticAt_const).inv hs1).sub
      (((analyticAt_id.sub analyticAt_const).add analyticAt_const).inv hs0))

private lemma residue_neg_logDeriv_mul_of_meromorphicOrderAt {f G : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (hn : meromorphicOrderAt f z₀ = (n : WithTop ℤ))
    (hG : AnalyticAt ℂ G z₀) :
    TauCeti.Contour.residue (fun z ↦ -logDeriv f z * G z) z₀ = -(n : ℂ) * G z₀ := by
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart hf hn
  have hlg := AnalyticAt.logDeriv hg_an hg_ne
  have hmero : MeromorphicAt (fun z ↦ -logDeriv f z) z₀ :=
    (((analyticAt_const.meromorphicAt.mul (TauCeti.Contour.meromorphicAt_sub_inv z₀)).add
      hlg.meromorphicAt).neg).congr
        (hgerm.mono fun z hz ↦ by dsimp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply]; rw [hz])
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hmero.mul hG.meromorphicAt) ?_
  have hc : ContinuousAt (fun z ↦ -(n : ℂ) - (z - z₀) * logDeriv g z) z₀ :=
    continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul hlg.continuousAt)
  have hlim1 : Tendsto (fun z ↦ (z - z₀) * (-logDeriv f z)) (𝓝[≠] z₀) (𝓝 (-(n : ℂ))) := by
    refine (show Tendsto _ (𝓝[≠] z₀) (𝓝 (-(n : ℂ))) by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz hne
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hne; rw [hz]; field_simp [hsub]; ring
  exact (hlim1.mul (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr fun z ↦ by ring

private lemma meromorphicAt_riemannZeta_all (s : ℂ) : MeromorphicAt riemannZeta s := by
  rcases eq_or_ne s 1 with rfl | hs1
  · refine ((TauCeti.Contour.meromorphicAt_sub_inv 1).mul
      (RiemannZeta.analyticAt_riemannZeta₁ 1).meromorphicAt).congr ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (riemannZeta_eq_inv_sub_mul hz).symm
  · exact (analyticOn_riemannZeta s hs1).meromorphicAt

private lemma meromorphicOrderAt_riemannZeta_one :
    meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have han1 := RiemannZeta.analyticAt_riemannZeta₁ 1
  have hord1 : meromorphicOrderAt riemannZeta₁ 1 = 0 := by
    rw [RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq 1,
      RiemannZeta.zetaZeroOrder_eq_zero_iff.mpr (by rw [riemannZeta₁_one]; exact one_ne_zero)]; rfl
  have heq : riemannZeta =ᶠ[𝓝[≠] 1] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    filter_upwards [self_mem_nhdsWithin] with z hz using riemannZeta_eq_inv_sub_mul hz
  have hinv_ord : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) 1 = (-1 : WithTop ℤ) := by
    rw [show (fun z : ℂ ↦ (z - 1)⁻¹) = (fun z : ℂ ↦ z - 1)⁻¹ from rfl,
      meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
  rw [meromorphicOrderAt_congr heq,
    show (fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z) = (fun z ↦ (z - 1)⁻¹) * riemannZeta₁ from rfl,
    meromorphicOrderAt_mul (TauCeti.Contour.meromorphicAt_sub_inv 1) han1.meromorphicAt,
    hinv_ord, hord1, add_zero]; rfl

private lemma zeroMultiplicity_conj_of_mem_zetaZerosIoc {Y : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc Y) :
    zeroMultiplicity (starRingEnd ℂ ρ) = zeroMultiplicity ρ := by
  have h1 := one_sub_conj_mem_zetaZerosIoc hρ
  have hderiv : deriv (fun z : ℂ ↦ (1 : ℂ) - z) (starRingEnd ℂ ρ) ≠ 0 := by
    rw [((hasDerivAt_id' (starRingEnd ℂ ρ)).const_sub (1 : ℂ)).deriv]; norm_num
  have hstep := analyticOrderAt_comp_of_deriv_ne_zero
    (f := TauCeti.LFunctions.zetaEntireCompletion) (g := fun z : ℂ ↦ 1 - z)
    (z₀ := starRingEnd ℂ ρ) (by fun_prop) hderiv
  rw [show TauCeti.LFunctions.zetaEntireCompletion ∘ (fun z : ℂ ↦ 1 - z) =
      TauCeti.LFunctions.zetaEntireCompletion from
    funext TauCeti.LFunctions.zetaEntireCompletion_one_sub] at hstep
  rw [← analyticOrderNatAt_zetaEntireCompletion_eq_zeroMultiplicity
      (by simpa using re_pos_of_mem_zetaZerosIoc hρ)
      (by simpa using re_lt_one_of_mem_zetaZerosIoc hρ),
    ← zeroMultiplicity_one_sub_conj hρ,
    ← analyticOrderNatAt_zetaEntireCompletion_eq_zeroMultiplicity
      (re_pos_of_mem_zetaZerosIoc h1) (re_lt_one_of_mem_zetaZerosIoc h1)]
  simp only [analyticOrderNatAt, hstep]

private lemma residue_montgomeryIntegrand_pole {x t : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun s ↦ -logDeriv riemannZeta s * montgomeryKernel x t s)
      ((-1 / 2 : ℂ) + (t : ℂ) * I) =
      -(x⁻¹ : ℂ) * (-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
  set s₀ : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I
  have hs₀_re : s₀.re = -1 / 2 := by simp [s₀]
  have hs₀1 : s₀ ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; rw [hs₀_re, one_re] at this; norm_num at this
  have han_ld : AnalyticAt ℂ (fun s ↦ -logDeriv riemannZeta s) s₀ :=
    (AnalyticAt.logDeriv (analyticOn_riemannZeta s₀ hs₀1)
      (RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
        (by rw [hs₀_re]; norm_num) (by rw [hs₀_re]; norm_num))).neg
  have han_pow := analyticAt_cpow_shift hx (t := t) s₀
  have hs₀_ne32 : s₀ - (t : ℂ) * I - 3 / 2 ≠ 0 := by
    rw [show s₀ - (t : ℂ) * I - 3 / 2 = -2 by dsimp [s₀]; ring]; norm_num
  have han_inv1 : AnalyticAt ℂ (fun z : ℂ ↦ (z - (t : ℂ) * I - 3 / 2)⁻¹) s₀ :=
    ((analyticAt_id.sub analyticAt_const).sub analyticAt_const).inv hs₀_ne32
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (han_ld.meromorphicAt.mul (han_pow.meromorphicAt.mul (han_inv1.meromorphicAt.sub
      (((analyticAt_id.sub analyticAt_const).add analyticAt_const).meromorphicAt.inv)))) ?_
  let H : ℂ → ℂ := fun z ↦ (-logDeriv riemannZeta z) * (x : ℂ) ^ (z - 1 / 2 - (t : ℂ) * I) *
    ((z - s₀) * (z - (t : ℂ) * I - 3 / 2)⁻¹ - 1)
  have hH_cont : ContinuousAt H s₀ := (han_ld.continuousAt.mul han_pow.continuousAt).mul
    (((continuousAt_id.sub continuousAt_const).mul han_inv1.continuousAt).sub continuousAt_const)
  have hH_val : H s₀ = -(x⁻¹ : ℂ) * (-logDeriv riemannZeta s₀) := by
    dsimp only [H]
    rw [sub_self, zero_mul, zero_sub, show s₀ - 1 / 2 - (t : ℂ) * I = -1 by dsimp [s₀]; ring,
      Complex.cpow_neg_one, ← Complex.ofReal_inv]; ring
  refine (hH_val ▸ hH_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z - s₀ ≠ 0 := sub_ne_zero.mpr hz
  dsimp only [H, montgomeryKernel]
  rw [show z - (t : ℂ) * I + 1 / 2 = z - s₀ by dsimp [s₀]; ring]; field_simp [hne]

private lemma sum_zetaZerosInBox_residue_eq (hRH : RiemannHypothesis) {x t Y : ℝ} (hx : 0 < x) :
    (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 Y,
      TauCeti.Contour.residue (fun s ↦ -logDeriv riemannZeta s * montgomeryKernel x t s) ρ) =
      montgomeryZeroSum Y x t + ∑ ρ ∈ zetaZerosIoc Y, (zeroMultiplicity ρ : ℂ) *
        (x : ℂ) ^ (((-ρ.im - t : ℝ) : ℂ) * I) * (2 / (1 + ((t + ρ.im : ℝ) : ℂ) ^ 2)) := by
  let term : ℂ → ℂ := fun ρ ↦ (zeroMultiplicity ρ : ℂ) *
    (x : ℂ) ^ (((ρ.im - t : ℝ) : ℂ) * I) * (2 / (1 + ((t - ρ.im : ℝ) : ℂ) ^ 2))
  have hhalf_of_box : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 Y, ρ.re = 1 / 2 := fun ρ hρ ↦ by
    have hre := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
    refine hRH ρ (RiemannZeta.mem_zetaZerosInBox.mp hρ).1 (fun ⟨n, h⟩ ↦ ?_)
      (fun h ↦ by simp [h] at hre)
    have hneg : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [h ▸ hre.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hres_eq : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 Y,
      TauCeti.Contour.residue (fun s ↦ -logDeriv riemannZeta s * montgomeryKernel x t s) ρ =
        term ρ := fun ρ hρ ↦ by
    have hre := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
    have hs1 : ρ - (t : ℂ) * I - 3 / 2 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [hre.2]
    have hs0 : ρ - (t : ℂ) * I + 1 / 2 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [hre.1]
    rw [residue_neg_logDeriv_mul_of_meromorphicOrderAt (meromorphicAt_riemannZeta_all ρ)
      (meromorphicOrderAt_riemannZeta_of_ne_one fun h ↦ by simp [h] at hre)
      (analyticAt_montgomeryKernel hx hs1 hs0)]
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * I := by
      apply Complex.ext <;> simp [hhalf_of_box ρ hρ]
    have hexp : ρ - 1 / 2 - (t : ℂ) * I = ((ρ.im - t : ℝ) : ℂ) * I := by
      nth_rw 1 [hρ_eq]; push_cast; ring
    have hd1 : ρ - (t : ℂ) * I - 3 / 2 = -1 + ((ρ.im - t : ℝ) : ℂ) * I := by
      nth_rw 1 [hρ_eq]; push_cast; ring
    have hd2 : ρ - (t : ℂ) * I + 1 / 2 = 1 + ((ρ.im - t : ℝ) : ℂ) * I := by
      nth_rw 1 [hρ_eq]; push_cast; ring
    have hden_ne : (1 : ℂ) + ((t - ρ.im : ℝ) : ℂ) ^ 2 ≠ 0 :=
      (show (1 : ℂ) + ((t - ρ.im : ℝ) : ℂ) ^ 2 = ((1 + (t - ρ.im) ^ 2 : ℝ) : ℂ) by push_cast; ring)
        ▸ Complex.ofReal_ne_zero.mpr (by positivity)
    have hrat : (ρ - (t : ℂ) * I - 3 / 2)⁻¹ - (ρ - (t : ℂ) * I + 1 / 2)⁻¹ =
        -(2 / (1 + ((t - ρ.im : ℝ) : ℂ) ^ 2)) := by
      have hn1 : (-1 : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I ≠ 0 := hd1 ▸ hs1
      have hn2 : (1 : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I ≠ 0 := hd2 ▸ hs0
      rw [hd1, hd2]; field_simp [hn1, hn2, hden_ne]; push_cast
      linear_combination (2 * ((ρ.im : ℂ) - (t : ℂ)) ^ 2) * Complex.I_sq
    simp only [Int.cast_natCast, term, montgomeryKernel, hexp, hrat]; ring
  have hpart : RiemannZeta.zetaZerosInBox 0 Y =
      zetaZerosIoc Y ∪ (zetaZerosIoc Y).image (starRingEnd ℂ) := by
    ext ρ; simp only [Finset.mem_union, Finset.mem_image, RiemannZeta.mem_zetaZerosInBox,
      mem_zetaZerosIoc]; constructor
    · rintro ⟨hζ, hlo, hhi, him⟩
      have hhalf := hhalf_of_box ρ (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him⟩)
      have him_ne : ρ.im ≠ 0 := fun him0 ↦ by
        rw [show ρ = (1 / 2 : ℂ) from Complex.ext (by simp [hhalf]) (by simp [him0])] at hζ
        have hdef := riemannZeta_def_of_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0); rw [hζ] at hdef
        have hΛ0 := (div_eq_zero_iff.mp hdef.symm).resolve_right
          (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
        exact ExplicitPrimeAbundancy.zetaEntireCompletion_half_ne_zero
          (by rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul (by norm_num) (by norm_num),
            hΛ0, mul_zero])
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · exact Or.inr ⟨starRingEnd ℂ ρ, ⟨by rw [_root_.riemannZeta_conj, hζ, map_zero],
          by simpa using hneg, by simpa using (neg_le_abs ρ.im).trans him⟩, Complex.conj_conj ρ⟩
      · exact Or.inl ⟨hζ, hpos, (le_abs_self _).trans him⟩
    · rintro (⟨hζ, hpos, hle⟩ | ⟨r, ⟨hζr, hpos, hle⟩, rfl⟩)
      · have hm := mem_zetaZerosIoc.mpr ⟨hζ, hpos, hle⟩
        exact ⟨hζ, (re_pos_of_mem_zetaZerosIoc hm).le, (re_lt_one_of_mem_zetaZerosIoc hm).le,
          by rw [abs_of_pos hpos]; exact hle⟩
      · have hm := mem_zetaZerosIoc.mpr ⟨hζr, hpos, hle⟩
        exact ⟨by rw [_root_.riemannZeta_conj, hζr, map_zero],
          by simpa using (re_pos_of_mem_zetaZerosIoc hm).le,
          by simpa using (re_lt_one_of_mem_zetaZerosIoc hm).le, by simp [abs_of_pos hpos, hle]⟩
  have hdisj : Disjoint (zetaZerosIoc Y) ((zetaZerosIoc Y).image (starRingEnd ℂ)) := by
    rw [Finset.disjoint_left]; rintro ρ h1 h2; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
    have hp1 := (mem_zetaZerosIoc.mp h1).2.1; simp only [Complex.conj_im] at hp1
    linarith [(mem_zetaZerosIoc.mp hr).2.1]
  rw [sum_congr rfl hres_eq, hpart, sum_union hdisj,
    sum_image (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective h), montgomeryZeroSum_def]
  congr 1; refine sum_congr rfl fun ρ hρ ↦ ?_
  rw [zeroMultiplicity_conj_of_mem_zetaZerosIoc hρ, Complex.conj_im, sub_neg_eq_add]

private lemma differentiableOn_montgomeryIntegrand_sdiff {x t Y : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (fun s ↦ -logDeriv riemannZeta s * montgomeryKernel x t s)
      ((Set.Ioo (-1 : ℝ) (11 / 8) ×ℂ Set.Ioo (-(Y + 1)) (Y + 1)) \
        ((insert (1 : ℂ) (insert ((-1 / 2 : ℂ) + (t : ℂ) * I)
          (RiemannZeta.zetaZerosInBox (-1) (Y + 1))) : Finset ℂ) : Set ℂ)) := by
  intro w ⟨hwU, hwS⟩
  rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hwU
  have hw1 : w ≠ 1 := fun h ↦ hwS (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))
  have hws₀ : w ≠ (-1 / 2 : ℂ) + (t : ℂ) * I := fun h ↦
    hwS (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hζw : riemannZeta w ≠ 0 := fun h0 ↦ hwS (Finset.mem_coe.mpr
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (RiemannZeta.mem_zetaZerosInBox.mpr
      ⟨h0, hwU.1.1.le, by
        by_contra hgt; push Not at hgt; exact riemannZeta_ne_zero_of_one_le_re hgt.le h0,
        abs_le.mpr ⟨hwU.2.1.le, hwU.2.2.le⟩⟩))))
  have hw_ne32 : w - (t : ℂ) * I - 3 / 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [hwU.1.2]
  exact ((AnalyticAt.logDeriv (analyticOn_riemannZeta w hw1)
    hζw).neg.mul (analyticAt_montgomeryKernel hx hw_ne32
      fun h ↦ hws₀ (by linear_combination h))).differentiableAt.differentiableWithinAt

private lemma sum_windingNumber_zetaZerosInBox_eq {Y : ℝ} (hY_pos : 0 < Y)
    (hY : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ Y) (g : ℂ → ℂ) :
    (∑ ρ ∈ RiemannZeta.zetaZerosInBox (-1) (Y + 1),
      TauCeti.Contour.windingNumber
        (Complex.rectBoundary ((-3 / 4 : ℂ) - (Y : ℂ) * I) ((5 / 4 : ℂ) + (Y : ℂ) * I)) 0 4 ρ *
        g ρ) = ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 Y, g ρ := by
  set z_bl : ℂ := (-3 / 4 : ℂ) - (Y : ℂ) * I; set w_tr : ℂ := (5 / 4 : ℂ) + (Y : ℂ) * I
  have hz_re : z_bl.re = -3 / 4 := by simp [z_bl]
  have hw_re : w_tr.re = 5 / 4 := by simp [w_tr]
  have hz_im : z_bl.im = -Y := by simp [z_bl]
  have hw_im : w_tr.im = Y := by simp [w_tr]
  have hsub_box : RiemannZeta.zetaZerosInBox 0 Y ⊆ RiemannZeta.zetaZerosInBox (-1) (Y + 1) := by
    intro ρ hρ; obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, by linarith, hhi, by linarith⟩
  rw [← sum_subset hsub_box]
  · refine sum_congr rfl fun ρ hρ ↦ ?_
    obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
    have hmem : ρ ∈ Set.Ioo z_bl.re w_tr.re ×ℂ Set.Ioo z_bl.im w_tr.im := by
      rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, Set.mem_Ioo, Set.mem_Ioo]
      exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp (lt_of_le_of_ne him (hY ρ hζ))⟩
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hmem, one_mul]
  · intro ρ hρ hnot
    obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    have hgt0 : 0 < ρ.re := by
      by_contra h; push Not at h
      exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
    have him_gt : Y < |ρ.im| := by
      by_contra hle; push Not at hle
      exact hnot (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hgt0.le, hhi, hle⟩)
    have hnotRect : ρ ∉ Complex.Rectangle z_bl w_tr := fun hmem ↦ by
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
        Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hmem
      linarith [abs_le.mpr hmem.2]
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]

/-- Rectangular contour and residue identity for Montgomery's kernel across `[-3/4, 5/4] × [-Y, Y]`
under `RiemannHypothesis`, expressing `(2πi)⁻¹ ∮ F(s) ds` as the sum over zeros in `(0, Y]` and
their conjugates, the simple pole at `s = 1`, and the kernel pole at `s = -1/2 + i t`. -/
theorem montgomery_contour_identity (hRH : RiemannHypothesis) {x T Y t : ℝ}
    (hx : 0 < x) (hT : 0 ≤ T) (ht : t ∈ Set.Icc (-T) T) (hTY : T < Y)
    (hY : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ Y) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ y in (-Y)..Y,
        -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
          montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)) -
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ y in (-Y)..Y,
        -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) *
          montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ σ in (-3 / 4 : ℝ)..(5 / 4 : ℝ),
            -logDeriv riemannZeta ((σ : ℂ) - (Y : ℂ) * I) *
              montgomeryKernel x t ((σ : ℂ) - (Y : ℂ) * I)) -
          (∫ σ in (-3 / 4 : ℝ)..(5 / 4 : ℝ),
            -logDeriv riemannZeta ((σ : ℂ) + (Y : ℂ) * I) *
              montgomeryKernel x t ((σ : ℂ) + (Y : ℂ) * I))) =
      montgomeryZeroSum Y x t +
        (∑ ρ ∈ zetaZerosIoc Y, (zeroMultiplicity ρ : ℂ) *
          (x : ℂ) ^ (((-ρ.im - t : ℝ) : ℂ) * I) * (2 / (1 + ((t + ρ.im : ℝ) : ℂ) ^ 2))) +
        montgomeryKernel x t 1 -
        (x⁻¹ : ℂ) * (-logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hY_pos : 0 < Y := lt_of_le_of_lt hT hTY
  set z_bl : ℂ := (-3 / 4 : ℂ) - (Y : ℂ) * I; set w_tr : ℂ := (5 / 4 : ℂ) + (Y : ℂ) * I
  set s₀ : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * montgomeryKernel x t s
  have hz_re : z_bl.re = -3 / 4 := by simp [z_bl]
  have hz_im : z_bl.im = -Y := by simp [z_bl]
  have hw_re : w_tr.re = 5 / 4 := by simp [w_tr]
  have hw_im : w_tr.im = Y := by simp [w_tr]
  have hs₀_re : s₀.re = -1 / 2 := by simp [s₀]
  have hs₀_im : s₀.im = t := by simp [s₀]
  set U : Set ℂ := Set.Ioo (-1 : ℝ) (11 / 8) ×ℂ Set.Ioo (-(Y + 1)) (Y + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le (by rw [hz_re, hw_re]; norm_num),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    exact ⟨⟨by linarith [hs.1.1, hz_re], by linarith [hs.1.2, hw_re]⟩,
      ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_all : Finset ℂ := insert (1 : ℂ) (insert s₀ (RiemannZeta.zetaZerosInBox (-1) (Y + 1)))
  have hmero : ∀ s, MeromorphicAt F s := fun s ↦
    ((((meromorphicAt_riemannZeta_all s).deriv.div (meromorphicAt_riemannZeta_all s)).neg).congr
      (Eventually.of_forall fun z ↦ by simp [logDeriv_apply])).mul
      ((analyticAt_cpow_shift hx s).meromorphicAt.mul
        ((((analyticAt_id.sub analyticAt_const).sub analyticAt_const).meromorphicAt.inv).sub
          (((analyticAt_id.sub analyticAt_const).add analyticAt_const).meromorphicAt.inv)))
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) :=
    differentiableOn_montgomeryIntegrand_sdiff hx
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hs
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert,
      RiemannZeta.mem_zetaZerosInBox] at hmem
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hs
    rcases hmem with rfl | rfl | ⟨hζ, hlo, _, _⟩
    · simp only [one_re, one_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · rw [hs₀_re, hs₀_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith [ht.1, ht.2]
    · have hlt1 : s.re < 1 := by
        by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζ
      have hgt0 : 0 < s.re := by
        by_contra h; push Not at h
        exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hY s hζ (by rw [him, abs_neg, abs_of_pos hY_pos])
      · exact hY s hζ (by rw [him, abs_of_pos hY_pos])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff (fun s _ _ ↦ hmero s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun u _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle u)) (by simp)
    (fun u _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier u))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have h1_not_s0 : (1 : ℂ) ≠ s₀ := fun h ↦ by
    have := congrArg Complex.re h; rw [one_re, hs₀_re] at this; norm_num at this
  have h1_not_Z : (1 : ℂ) ∉ RiemannZeta.zetaZerosInBox (-1) (Y + 1) := fun h ↦
    riemannZeta_ne_zero_of_one_le_re (by norm_num) (RiemannZeta.mem_zetaZerosInBox.mp h).1
  have hs0_not_Z : s₀ ∉ RiemannZeta.zetaZerosInBox (-1) (Y + 1) := fun h ↦
    RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
      (by rw [hs₀_re]; norm_num) (by rw [hs₀_re]; norm_num) (RiemannZeta.mem_zetaZerosInBox.mp h).1
  rw [sum_insert (by simp [h1_not_s0, h1_not_Z]), sum_insert hs0_not_Z] at hres
  have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 1 = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
      rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
      simp only [one_re, one_im, Set.mem_Ioo]; exact ⟨by norm_num, ⟨by linarith, by linarith⟩⟩)
  have hws0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s₀ = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
      rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, hs₀_re, hs₀_im, Set.mem_Ioo]
      exact ⟨by norm_num, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
  have hres1 : TauCeti.Contour.residue F 1 = montgomeryKernel x t 1 := by
    simpa [F] using residue_neg_logDeriv_mul_of_meromorphicOrderAt
      (meromorphicAt_riemannZeta_all 1) meromorphicOrderAt_riemannZeta_one
      (analyticAt_montgomeryKernel hx
        (fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this)
        (fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this))
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int, hw1, hws0, one_mul, one_mul, hres1, residue_montgomeryIntegrand_pole hx,
    sum_windingNumber_zetaZerosInBox_eq hY_pos hY (TauCeti.Contour.residue F),
    sum_zetaZerosInBox_residue_eq hRH hx,
    intervalIntegral.integral_congr (fun σ _ ↦ show F ((σ : ℂ) + ((-Y : ℝ) : ℂ) * I) =
      F ((σ : ℂ) - (Y : ℂ) * I) by push_cast; ring_nf),
    intervalIntegral.integral_congr (fun y _ ↦ show F (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I) =
      F ((5 / 4 : ℂ) + (y : ℂ) * I) by push_cast; rfl),
    intervalIntegral.integral_congr (fun y _ ↦ show F (((-3 / 4 : ℝ) : ℂ) + (y : ℂ) * I) =
      F ((-3 / 4 : ℂ) + (y : ℂ) * I) by push_cast; ring_nf)] at hres
  simp only [smul_eq_mul] at hres
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hinv_I : (2 * (Real.pi : ℂ) * I)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [hpi_ne, Complex.I_ne_zero]
  have hmul := congrArg (fun w : ℂ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * w) hres
  rw [inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero)] at hmul
  dsimp only [F] at hmul ⊢
  linear_combination (norm := skip) hmul +
    ((∫ y in (-Y)..Y, -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)) -
      (∫ y in (-Y)..Y, -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I))) * hinv_I.symm
  ring

/-! ## Section 4: Perron–Mellin Kernel Evaluation and Improper Vertical-Line Integrals -/

/-- Pointwise upper bound on `montgomeryKernel x t (σ + y * I)` away from its poles
`3/2 + t * I` and `-1/2 + t * I`. -/
theorem norm_montgomeryKernel_le {x : ℝ} (hx : 0 < x) (σ t y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ (σ - 3 / 2) ^ 2 + (y - t) ^ 2)
    (h2 : δ ≤ (σ + 1 / 2) ^ 2 + (y - t) ^ 2) :
    ‖montgomeryKernel x t ((σ : ℂ) + (y : ℂ) * I)‖ ≤ 2 * x ^ (σ - 1 / 2) / δ := by
  set z₁ : ℂ := ((σ - 3 / 2 : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * I
  set z₂ : ℂ := ((σ + 1 / 2 : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * I
  have hn1 : Real.sqrt δ ≤ ‖z₁‖ := by rw [Complex.norm_add_mul_I]; exact Real.sqrt_le_sqrt h1
  have hn2 : Real.sqrt δ ≤ ‖z₂‖ := by rw [Complex.norm_add_mul_I]; exact Real.sqrt_le_sqrt h2
  have hsd_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hrat : z₁⁻¹ - z₂⁻¹ = (2 : ℂ) / (z₁ * z₂) := by
    rw [inv_sub_inv (norm_ne_zero_iff.mp (hsd_pos.trans_le hn1).ne')
      (norm_ne_zero_iff.mp (hsd_pos.trans_le hn2).ne')]
    congr 1; dsimp only [z₁, z₂]; push_cast; ring
  have hpow : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I - 1 / 2 - (t : ℂ) * I)‖ = x ^ (σ - 1 / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; congr 1; simp
  rw [montgomeryKernel_def,
    show (σ : ℂ) + (y : ℂ) * I - (t : ℂ) * I - 3 / 2 = z₁ by dsimp [z₁]; push_cast; ring,
    show (σ : ℂ) + (y : ℂ) * I - (t : ℂ) * I + 1 / 2 = z₂ by dsimp [z₂]; push_cast; ring,
    hrat, norm_mul, hpow, norm_div, Complex.norm_ofNat, norm_mul, mul_div_assoc',
    mul_comm (x ^ (σ - 1 / 2)) 2]
  refine div_le_div_of_nonneg_left (by positivity) hδ ?_
  calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
    _ ≤ ‖z₁‖ * ‖z₂‖ := mul_le_mul hn1 hn2 hsd_pos.le (norm_nonneg _)

private lemma norm_montgomeryKernel_vertical_le {α : ℝ} (hα : 0 < α) (σ t y : ℝ)
    (hσ : σ = 5 / 4 ∨ σ = -3 / 4) :
    ‖montgomeryKernel α t ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      32 * α ^ (σ - 1 / 2) * (1 + (y - t) ^ 2)⁻¹ := by
  have h1 : 1 / 16 + (y - t) ^ 2 ≤ (σ - 3 / 2) ^ 2 + (y - t) ^ 2 := by
    rcases hσ with rfl | rfl <;> linarith
  have h2 : 1 / 16 + (y - t) ^ 2 ≤ (σ + 1 / 2) ^ 2 + (y - t) ^ 2 := by
    rcases hσ with rfl | rfl <;> linarith
  have hinv : (1 / 16 + (y - t) ^ 2)⁻¹ ≤ 16 * (1 + (y - t) ^ 2)⁻¹ :=
    (inv_anti₀ (by positivity) (show (1 + (y - t) ^ 2) / 16 ≤ 1 / 16 + (y - t) ^ 2 by
      linarith [sq_nonneg (y - t)])).trans_eq (by field_simp)
  have hk := norm_montgomeryKernel_le hα σ t y (by positivity) h1 h2; rw [div_eq_mul_inv] at hk
  exact (hk.trans (mul_le_mul_of_nonneg_left hinv (by positivity))).trans_eq (by ring)

private lemma neg_cpow_mul_perronIntegrand_inv_neg {α : ℝ} (hα : 0 < α) (b : ℂ) (c u : ℝ) :
    -(α : ℂ) ^ b * TauCeti.perronIntegrand α⁻¹ c (-u) =
      (α : ℂ) ^ (b - (c : ℂ) + (u : ℂ) * I) * ((-(c : ℂ)) + (u : ℂ) * I)⁻¹ := by
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hαi_ne : ((α⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hα).ne'
  have hlog_inv : Complex.log ((α⁻¹ : ℝ) : ℂ) = -Complex.log (α : ℂ) := by
    rw [← Complex.ofReal_log (inv_nonneg.mpr hα.le), Real.log_inv, Complex.ofReal_neg,
      Complex.ofReal_log hα.le]
  rw [TauCeti.perronIntegrand_def, Complex.cpow_def_of_ne_zero hα_ne,
    Complex.cpow_def_of_ne_zero hαi_ne, Complex.cpow_def_of_ne_zero hα_ne, hlog_inv,
    div_eq_mul_inv,
    show ((c : ℂ) + ((-u : ℝ) : ℂ) * I)⁻¹ = -((-(c : ℂ)) + (u : ℂ) * I)⁻¹ by
      rw [show (c : ℂ) + ((-u : ℝ) : ℂ) * I = -((-(c : ℂ)) + (u : ℂ) * I) by
        push_cast; ring, inv_neg]]
  have hexp : Complex.exp (Complex.log (α : ℂ) * b) *
      Complex.exp (-Complex.log (α : ℂ) * ((c : ℂ) + ((-u : ℝ) : ℂ) * I)) =
      Complex.exp (Complex.log (α : ℂ) * (b - (c : ℂ) + (u : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination ((-(c : ℂ)) + (u : ℂ) * I)⁻¹ * hexp

private lemma cpow_mul_perronIntegrand {α : ℝ} (hα : 0 < α) (b : ℂ) (c u : ℝ) :
    (α : ℂ) ^ b * TauCeti.perronIntegrand α c u =
      (α : ℂ) ^ (b + (c : ℂ) + (u : ℂ) * I) * ((c : ℂ) + (u : ℂ) * I)⁻¹ := by
  rw [TauCeti.perronIntegrand_def, div_eq_mul_inv, ← mul_assoc,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hα.ne')]
  congr 2; ring

private lemma continuous_montgomeryKernel_vertical {α : ℝ} (hα : 0 < α) (σ t : ℝ)
    (hσ : σ = 5 / 4 ∨ σ = -3 / 4) :
    Continuous fun y : ℝ ↦ montgomeryKernel α t ((σ : ℂ) + (y : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  have hg : ContinuousAt (fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) y :=
    continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  refine (analyticAt_montgomeryKernel hα ?_ ?_).continuousAt.comp hg
  · intro h; have := congrArg Complex.re h; simp at this
    rcases hσ with rfl | rfl <;> norm_num at this
  · intro h; have := congrArg Complex.re h; simp at this
    rcases hσ with rfl | rfl <;> norm_num at this

private lemma continuous_neg_logDeriv_vertical (σ : ℝ) (hσ : σ = 5 / 4 ∨ σ = -3 / 4) :
    Continuous fun y : ℝ ↦ -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) := by
  refine Continuous.neg (continuous_iff_continuousAt.mpr fun y ↦ ?_)
  have hg : ContinuousAt (fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) y :=
    continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  have hs1 : (σ : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; rcases hσ with rfl | rfl <;> norm_num at this
  have hζ : riemannZeta ((σ : ℂ) + (y : ℂ) * I) ≠ 0 := by
    rcases hσ with rfl | rfl
    · exact riemannZeta_ne_zero_of_one_le_re (by simp; norm_num)
    · exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
        (by simp; norm_num) (by simp; norm_num)
  have hf : ContinuousAt (logDeriv riemannZeta) ((σ : ℂ) + (y : ℂ) * I) :=
    (AnalyticAt.logDeriv
      (analyticOn_riemannZeta _ hs1) hζ).continuousAt
  exact ContinuousAt.comp (g := logDeriv riemannZeta)
    (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) hf hg

private lemma integrable_montgomeryKernel_shift {α : ℝ} (hα : 0 < α) (σ t : ℝ)
    (hσ : σ = 5 / 4 ∨ σ = -3 / 4) :
    Integrable (fun y : ℝ ↦ montgomeryKernel α t ((σ : ℂ) + (y : ℂ) * I)) volume :=
  (((integrable_inv_one_add_sq.comp_sub_right t).const_mul (32 * α ^ (σ - 1 / 2)))).mono'
    (continuous_montgomeryKernel_vertical hα σ t hσ).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ norm_montgomeryKernel_vertical_le hα σ t y hσ)

private lemma integrable_montgomeryKernel_five_fourths {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Integrable (fun y : ℝ ↦ montgomeryKernel α t ((5 / 4 : ℂ) + (y : ℂ) * I)) volume :=
  (integrable_montgomeryKernel_shift hα (5 / 4) t (Or.inl rfl)).congr
    (Eventually.of_forall fun y ↦ by push_cast; rfl)

private lemma integrable_montgomeryKernel_neg_three_fourths {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Integrable (fun y : ℝ ↦ montgomeryKernel α t ((-3 / 4 : ℂ) + (y : ℂ) * I)) volume :=
  (integrable_montgomeryKernel_shift hα (-3 / 4) t (Or.inr rfl)).congr
    (Eventually.of_forall fun y ↦ by push_cast; ring_nf)

private lemma integral_montgomeryKernel_five_fourths {α : ℝ} (hα : 0 < α) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      (∫ u : ℝ, montgomeryKernel α 0 ((5 / 4 : ℂ) + (u : ℂ) * I)) = -((min α⁻¹ α : ℝ) : ℂ) := by
  have hαi : 0 < α⁻¹ := inv_pos.mpr hα
  have htrunc : ∀ R : ℝ, ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      (∫ u in (-R)..R, montgomeryKernel α 0 ((5 / 4 : ℂ) + (u : ℂ) * I)) =
      -(α : ℂ) * TauCeti.truncatedPerronKernel α⁻¹ (1 / 4) R -
        (α⁻¹ : ℂ) * TauCeti.truncatedPerronKernel α (7 / 4) R := fun R ↦ by
    have hpt : ∀ u : ℝ, montgomeryKernel α 0 ((5 / 4 : ℂ) + (u : ℂ) * I) =
        (-(α : ℂ) * TauCeti.perronIntegrand α⁻¹ (1 / 4) (-u)) -
          ((α⁻¹ : ℂ) * TauCeti.perronIntegrand α (7 / 4) u) := fun u ↦ by
      have h1 := neg_cpow_mul_perronIntegrand_inv_neg hα 1 (1 / 4) u
      have h2 := cpow_mul_perronIntegrand hα (-1) (7 / 4) u
      rw [Complex.cpow_one] at h1; rw [Complex.cpow_neg_one] at h2
      rw [h1, h2, montgomeryKernel_def]; push_cast; rw [mul_sub]; congr 1 <;> congr 1 <;> ring_nf
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ -(α : ℂ) * TauCeti.perronIntegrand α⁻¹ (1 / 4) (-u))
        volume (-R) R := ((TauCeti.continuous_perronIntegrand hαi.ne' (by norm_num)).comp
          continuous_neg).const_mul _ |>.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (α⁻¹ : ℂ) * TauCeti.perronIntegrand α (7 / 4) u)
        volume (-R) R :=
      ((TauCeti.continuous_perronIntegrand hα.ne' (by norm_num)).const_mul _).intervalIntegrable _ _
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, neg_neg,
      TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def]; ring
  have hlim1 := (intervalIntegral_tendsto_integral (integrable_montgomeryKernel_five_fourths hα 0)
    tendsto_neg_atTop_atBot tendsto_id).const_mul (((2 * Real.pi : ℝ)⁻¹ : ℂ))
  have hlim2 := ((TauCeti.tendsto_truncatedPerronKernel hαi (c := 1 / 4) (by norm_num)).const_mul
    (-(α : ℂ))).sub
      ((TauCeti.tendsto_truncatedPerronKernel hα (c := 7 / 4) (by norm_num)).const_mul (α⁻¹ : ℂ))
  rw [tendsto_nhds_unique hlim1 (hlim2.congr fun R ↦ (htrunc R).symm)]
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have hgt' : 1 < α⁻¹ := (one_lt_inv₀ hα).mpr hlt
    rw [TauCeti.perronStep_of_lt_one hlt, TauCeti.perronStep_of_one_lt hgt',
      min_eq_right (hlt.le.trans hgt'.le)]; ring
  · simp only [inv_one, TauCeti.perronStep_one, min_self, Complex.ofReal_one]; norm_num
  · have hlt' : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    rw [TauCeti.perronStep_of_one_lt hgt, TauCeti.perronStep_of_lt_one hlt',
      min_eq_left (hlt'.le.trans hgt.le), Complex.ofReal_inv]; ring

/-- Vanishing of the improper vertical-line integral of `montgomeryKernel x t` on `Re s = -3/4`
for `1 ≤ x` and `t : ℝ`. -/
theorem integral_montgomeryKernel_neg_three_fourths {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    ∫ y : ℝ, montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I) = 0 := by
  have hx_pos : 0 < x := by linarith
  have hxi : 0 < x⁻¹ := inv_pos.mpr hx_pos
  have hshift : (∫ y : ℝ, montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)) =
      ∫ u : ℝ, montgomeryKernel x 0 ((-3 / 4 : ℂ) + (u : ℂ) * I) := by
    rw [← integral_sub_right_eq_self
      (fun u : ℝ ↦ montgomeryKernel x 0 ((-3 / 4 : ℂ) + (u : ℂ) * I)) t]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [montgomeryKernel_def, Complex.ofReal_sub, Complex.ofReal_zero, zero_mul, sub_zero]
    congr 2 <;> ring
  rw [hshift]
  have htrunc : ∀ R : ℝ, ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      (∫ u in (-R)..R, montgomeryKernel x 0 ((-3 / 4 : ℂ) + (u : ℂ) * I)) =
      -(x : ℂ) * TauCeti.truncatedPerronKernel x⁻¹ (9 / 4) R +
        (x⁻¹ : ℂ) * TauCeti.truncatedPerronKernel x⁻¹ (1 / 4) R := fun R ↦ by
    have hpt : ∀ u : ℝ, montgomeryKernel x 0 ((-3 / 4 : ℂ) + (u : ℂ) * I) =
        (-(x : ℂ) * TauCeti.perronIntegrand x⁻¹ (9 / 4) (-u)) -
          (-(x⁻¹ : ℂ) * TauCeti.perronIntegrand x⁻¹ (1 / 4) (-u)) := fun u ↦ by
      have h1 := neg_cpow_mul_perronIntegrand_inv_neg hx_pos 1 (9 / 4) u
      have h2 := neg_cpow_mul_perronIntegrand_inv_neg hx_pos (-1) (1 / 4) u
      rw [Complex.cpow_one] at h1; rw [Complex.cpow_neg_one] at h2
      rw [h1, h2, montgomeryKernel_def]; push_cast; rw [mul_sub]; congr 1 <;> congr 1 <;> ring_nf
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ -(x : ℂ) * TauCeti.perronIntegrand x⁻¹ (9 / 4) (-u))
        volume (-R) R := ((TauCeti.continuous_perronIntegrand hxi.ne' (by norm_num)).comp
          continuous_neg).const_mul _ |>.intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun u : ℝ ↦ -(x⁻¹ : ℂ) * TauCeti.perronIntegrand x⁻¹ (1 / 4) (-u)) volume (-R) R :=
      ((TauCeti.continuous_perronIntegrand hxi.ne' (by norm_num)).comp
        continuous_neg).const_mul _ |>.intervalIntegrable _ _
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp_rw [intervalIntegral.integral_comp_neg, neg_neg]
    rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def]; ring
  have hlim1 := (intervalIntegral_tendsto_integral
    (integrable_montgomeryKernel_neg_three_fourths hx_pos 0)
    tendsto_neg_atTop_atBot tendsto_id).const_mul (((2 * Real.pi : ℝ)⁻¹ : ℂ))
  have hlim2 := ((TauCeti.tendsto_truncatedPerronKernel hxi (c := 9 / 4) (by norm_num)).const_mul
    (-(x : ℂ))).add
      ((TauCeti.tendsto_truncatedPerronKernel hxi (c := 1 / 4) (by norm_num)).const_mul (x⁻¹ : ℂ))
  have heq := tendsto_nhds_unique hlim1 (hlim2.congr fun R ↦ (htrunc R).symm)
  have hrhs0 : -(x : ℂ) * TauCeti.perronStep x⁻¹ + (x⁻¹ : ℂ) * TauCeti.perronStep x⁻¹ = 0 := by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · simp only [inv_one, TauCeti.perronStep_one, Complex.ofReal_one]; ring
    · rw [TauCeti.perronStep_of_lt_one (inv_lt_one_of_one_lt₀ hgt)]; ring
  rw [hrhs0] at heq
  exact (mul_eq_zero.mp heq).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))

/-- Integrability of Montgomery's integrand along the right vertical line `Re s = 5/4` for
`0 < x` and `t : ℝ`. -/
theorem integrable_right_line_montgomeryIntegrand {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Integrable (fun y : ℝ ↦
      -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)) volume := by
  have hker := integrable_montgomeryKernel_five_fourths hx t
  have hcont : Continuous fun y : ℝ ↦ -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) :=
    (continuous_neg_logDeriv_vertical (5 / 4) (Or.inl rfl)).congr fun y ↦ by push_cast; rfl
  refine (hker.norm.const_mul (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ))).mono'
    (hcont.aestronglyMeasurable.mul hker.1) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_neg]
  exact mul_le_mul_of_nonneg_right
    (norm_logDeriv_riemannZeta_le_of_re_ge_five_fourths (by simp)) (norm_nonneg _)

/-- Improper integral of Montgomery's integrand along the right vertical line `Re s = 5/4`: for all
`0 < x` and
`t : ℝ`, `(2π)⁻¹ ∫ y, -logDeriv ζ (5/4 + y * I) * montgomeryKernel x t (5/4 + y * I)` equals
`-montgomeryDirichletSum x t`. -/
theorem integral_right_line_montgomeryIntegrand {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      (∫ y : ℝ, -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)) = -montgomeryDirichletSum x t := by
  let f : ℕ → ℝ → ℂ := fun n y ↦
    LSeries.term (fun k ↦ (Λ k : ℂ)) ((5 / 4 : ℂ) + (y : ℂ) * I) n *
      montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)
  have hker_int := integrable_montgomeryKernel_five_fourths hx t
  have hnorm_f : ∀ n : ℕ, ∀ y : ℝ, ‖f n y‖ =
      ((Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) *
        ‖montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)‖ := fun n y ↦ by
    dsimp only [f]; rw [norm_mul, LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn <;>
      simp [*, ArithmeticFunction.map_zero, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hf_int : ∀ n : ℕ, Integrable (f n) volume := fun n ↦ by
    have hc1 : Continuous fun y : ℝ ↦
        LSeries.term (fun k ↦ (Λ k : ℂ)) ((5 / 4 : ℂ) + (y : ℂ) * I) n := by
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using continuous_const
      · simp only [LSeries.term_of_ne_zero hn]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        exact continuous_const.div ((continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)).const_cpow (Or.inl hn0))
          fun y h ↦ hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
    exact (hker_int.norm.const_mul ((Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ))).mono'
      (hc1.aestronglyMeasurable.mul hker_int.1) (Eventually.of_forall fun y ↦ (hnorm_f n y).le)
  have hf_sum : Summable fun n : ℕ ↦ ∫ y : ℝ, ‖f n y‖ := by
    simp_rw [hnorm_f, integral_const_mul]
    exact (summable_vonMangoldt_div_rpow (σ := 5 / 4) (by norm_num)).mul_right _
  have hpoint : ∀ y : ℝ, -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
      montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I) = ∑' n : ℕ, f n y := fun y ↦ by
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (5 / 4 : ℂ) + (y : ℂ) * I) (by simp; norm_num)
    rw [logDeriv_apply, ← neg_div, ← hL, LSeries, ← tsum_mul_right]
  simp_rw [hpoint]; rw [← integral_tsum_of_summable_integral_norm hf_int hf_sum, ← tsum_mul_left,
    montgomeryDirichletSum_def, ← tsum_neg]; refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [f, LSeries.term_zero, ArithmeticFunction.map_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hα : 0 < x / (n : ℝ) := div_pos hx hn_pos
  set c_n : ℂ := (Λ n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)
  have hf_eq : ∀ y : ℝ, f n y = c_n *
      montgomeryKernel (x / (n : ℝ)) 0 ((5 / 4 : ℂ) + ((y - t : ℝ) : ℂ) * I) := fun y ↦ by
    dsimp only [f, c_n]; rw [LSeries.term_of_ne_zero hn, montgomeryKernel_def, montgomeryKernel_def]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hlog_div : Complex.log ((x / (n : ℝ) : ℝ) : ℂ) =
        Complex.log (x : ℂ) - Complex.log (n : ℂ) := by
      rw [← Complex.ofReal_log hα.le, Real.log_div hx.ne' hn_pos.ne', Complex.ofReal_sub,
        Complex.ofReal_log hx.le, ← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
    have hpow_eq : ((n : ℂ) ^ ((5 / 4 : ℂ) + (y : ℂ) * I))⁻¹ *
        (x : ℂ) ^ ((5 / 4 : ℂ) + (y : ℂ) * I - 1 / 2 - (t : ℂ) * I) =
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) * ((x / (n : ℝ) : ℝ) : ℂ) ^
          ((5 / 4 : ℂ) + ((y - t : ℝ) : ℂ) * I - 1 / 2 - (0 : ℝ) * I) := by
      rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_neg,
        Complex.cpow_def_of_ne_zero hx_ne, Complex.cpow_def_of_ne_zero hn_ne,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne'),
        ← Complex.exp_add, ← Complex.exp_add, hlog_div]; congr 1; push_cast; ring
    rw [div_eq_mul_inv,
      show (5 / 4 : ℂ) + (y : ℂ) * I - (t : ℂ) * I - 3 / 2 =
        (5 / 4 : ℂ) + ((y - t : ℝ) : ℂ) * I - (0 : ℝ) * I - 3 / 2 by push_cast; ring,
      show (5 / 4 : ℂ) + (y : ℂ) * I - (t : ℂ) * I + 1 / 2 =
        (5 / 4 : ℂ) + ((y - t : ℝ) : ℂ) * I - (0 : ℝ) * I + 1 / 2 by push_cast; ring]
    linear_combination (Λ n : ℂ) *
      (((5 / 4 : ℂ) + ((y - t : ℝ) : ℂ) * I - (0 : ℝ) * I - 3 / 2)⁻¹ -
        ((5 / 4 : ℂ) + ((y - t : ℝ) : ℂ) * I - (0 : ℝ) * I + 1 / 2)⁻¹) * hpow_eq
  simp_rw [hf_eq, integral_const_mul, integral_sub_right_eq_self
    (fun u : ℝ ↦ montgomeryKernel (x / (n : ℝ)) 0 ((5 / 4 : ℂ) + (u : ℂ) * I)) t]
  have hval := integral_montgomeryKernel_five_fourths hα; rw [inv_div x (n : ℝ)] at hval
  linear_combination (c_n : ℂ) * hval + (by dsimp [c_n]; push_cast; ring :
    c_n * (-((min ((n : ℝ) / x) (x / (n : ℝ)) : ℝ) : ℂ)) =
      -(((Λ n : ℝ) * min ((n : ℝ) / x) (x / (n : ℝ)) : ℂ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)))

/-- Explicit finite-sum plus tail form of the right-line Dirichlet series identity for `0 < x` and
`t : ℝ`. -/
theorem integral_right_line_montgomeryIntegrand_eq_sum_add_tsum {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (∫ y : ℝ, -logDeriv riemannZeta ((5 / 4 : ℂ) + (y : ℂ) * I) *
          montgomeryKernel x t ((5 / 4 : ℂ) + (y : ℂ) * I)) =
      -(x⁻¹ : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I)) -
        (x : ℂ) * ∑' n : ℕ,
          if x < (n : ℝ) then (Λ n : ℂ) * (n : ℂ) ^ (-(3 / 2 : ℂ) - (t : ℂ) * I) else 0 := by
  rw [integral_right_line_montgomeryIntegrand hx t,
    montgomeryDirichletSum_eq_sum_add_tsum hx t]; ring

private lemma abs_log_max_sub_log_max_le (y t : ℝ) :
    |Real.log (max |y| 2) - Real.log (max |t| 2)| ≤ 4 * (1 + (y - t) ^ 2) ^ (1 / 4 : ℝ) := by
  have hstep : ∀ a b : ℝ, Real.log (max |a| 2) - Real.log (max |b| 2) ≤ Real.log (1 + |a - b|) := by
    intro a b
    have hb_ge1 : (1 : ℝ) ≤ max |b| 2 := le_trans (by norm_num) (le_max_right _ _)
    have hmax_le : max |a| 2 ≤ max |b| 2 * (1 + |a - b|) := by
      have h1 : max |a| 2 ≤ max |b| 2 + |a - b| :=
        max_le (by linarith [abs_sub_abs_le_abs_sub a b, le_max_left |b| 2])
          (le_trans (le_max_right _ _) (by linarith [abs_nonneg (a - b)]))
      nlinarith [abs_nonneg (a - b)]
    calc Real.log (max |a| 2) - Real.log (max |b| 2)
        ≤ Real.log (max |b| 2 * (1 + |a - b|)) - Real.log (max |b| 2) := by gcongr
      _ = Real.log (1 + |a - b|) := by rw [Real.log_mul (by positivity) (by positivity)]; ring
  have habs : |Real.log (max |y| 2) - Real.log (max |t| 2)| ≤ Real.log (1 + |y - t|) :=
    abs_le.mpr ⟨by have h2 := hstep t y; rw [abs_sub_comm] at h2; linarith, hstep y t⟩
  set u : ℝ := y - t
  have hrpow_pos : 0 < (1 + u ^ 2) ^ (1 / 4 : ℝ) := by positivity
  calc |Real.log (max |y| 2) - Real.log (max |t| 2)|
      ≤ Real.log (2 * (1 + u ^ 2)) := habs.trans
          (Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (|u| - 1), sq_abs u]))
    _ = Real.log 2 + 4 * Real.log ((1 + u ^ 2) ^ (1 / 4 : ℝ)) := by
          rw [Real.log_mul two_ne_zero (by positivity), Real.log_rpow (by positivity)]; ring
    _ ≤ 4 + 4 * ((1 + u ^ 2) ^ (1 / 4 : ℝ) - 1) :=
          add_le_add ((Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num))
            (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hrpow_pos) (by norm_num))
    _ = 4 * (1 + u ^ 2) ^ (1 / 4 : ℝ) := by ring

private lemma integrable_one_add_sq_rpow_neg_three_fourths :
    Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2)
    (by simp [Module.finrank_self]; norm_num)
  exact h.congr (Eventually.of_forall fun u ↦ by
    simp only [Real.norm_eq_abs, sq_abs]; congr 1; norm_num)

private lemma norm_shifted_left_line_montgomeryIntegrand_le {C_fe x : ℝ} (hC_fe : 0 ≤ C_fe)
    (hfe : ∀ σ ∈ Set.Icc (-1 : ℝ) (-1 / 4), ∀ y : ℝ,
      ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) - (Real.log (max |y| 2) : ℂ)‖ ≤ C_fe)
    (hx : 0 < x) (t y : ℝ) :
    ‖(-logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) - (Real.log (max |t| 2) : ℂ)) *
        montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      32 * (C_fe + 4) * x ^ (-(5 / 4 : ℝ)) * (1 + (y - t) ^ 2) ^ (-(3 / 4 : ℝ)) := by
  have h1 := hfe (-3 / 4) (by constructor <;> norm_num) y
  have heq : ((-3 / 4 : ℝ) : ℂ) + (y : ℂ) * I = (-3 / 4 : ℂ) + (y : ℂ) * I := by push_cast; ring
  rw [heq] at h1
  have hdiff_ld : ‖-logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) -
      (Real.log (max |t| 2) : ℂ)‖ ≤ C_fe + 4 * (1 + (y - t) ^ 2) ^ (1 / 4 : ℝ) := by
    rw [show -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) - (Real.log (max |t| 2) : ℂ) =
        (-logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) - (Real.log (max |y| 2) : ℂ)) +
          ((Real.log (max |y| 2) - Real.log (max |t| 2) : ℝ) : ℂ) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; exact add_le_add h1 (abs_log_max_sub_log_max_le y t)
  have hker : ‖montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      32 * x ^ (-(5 / 4 : ℝ)) * (1 + (y - t) ^ 2)⁻¹ := by
    have hk := norm_montgomeryKernel_vertical_le hx (-3 / 4) t y (Or.inr rfl)
    rwa [heq, show (-3 / 4 : ℝ) - 1 / 2 = -(5 / 4) by norm_num] at hk
  set w : ℝ := 1 + (y - t) ^ 2
  have hw_ge1 : 1 ≤ w := by dsimp only [w]; linarith [sq_nonneg (y - t)]
  have hinv_le : w⁻¹ ≤ w ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hw_ge1 (by norm_num)
  have hmul_w : w ^ (1 / 4 : ℝ) * w⁻¹ = w ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]; congr 1; norm_num
  rw [norm_mul]
  calc ‖-logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) - (Real.log (max |t| 2) : ℂ)‖ *
        ‖montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)‖
      ≤ (C_fe + 4 * w ^ (1 / 4 : ℝ)) * (32 * x ^ (-(5 / 4 : ℝ)) * w⁻¹) :=
          mul_le_mul hdiff_ld hker (norm_nonneg _) (by positivity)
    _ = 32 * x ^ (-(5 / 4 : ℝ)) * (C_fe * w⁻¹ + 4 * (w ^ (1 / 4 : ℝ) * w⁻¹)) := by ring
    _ ≤ 32 * x ^ (-(5 / 4 : ℝ)) * (C_fe * w ^ (-(3 / 4 : ℝ)) + 4 * w ^ (-(3 / 4 : ℝ))) := by
          rw [hmul_w]; gcongr
    _ = 32 * (C_fe + 4) * x ^ (-(5 / 4 : ℝ)) * w ^ (-(3 / 4 : ℝ)) := by ring

private lemma integrable_shifted_left_line_montgomeryIntegrand {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Integrable (fun y : ℝ ↦
      (-logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) - (Real.log (max |t| 2) : ℂ)) *
        montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)) volume := by
  obtain ⟨C_fe, hC_fe, hfe⟩ := exists_norm_neg_logDeriv_riemannZeta_sub_log_le
  have hcont_ld : Continuous fun y : ℝ ↦ -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) :=
    (continuous_neg_logDeriv_vertical (-3 / 4) (Or.inr rfl)).congr fun y ↦ by push_cast; ring_nf
  have hcont_ker : Continuous fun y : ℝ ↦ montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I) :=
    (continuous_montgomeryKernel_vertical hx (-3 / 4) t (Or.inr rfl)).congr fun y ↦ by
      push_cast; ring_nf
  exact ((integrable_one_add_sq_rpow_neg_three_fourths.comp_sub_right t).const_mul
    (32 * (C_fe + 4) * x ^ (-(5 / 4 : ℝ)))).mono'
      ((hcont_ld.sub continuous_const).mul hcont_ker).aestronglyMeasurable
      (Eventually.of_forall fun y ↦
        norm_shifted_left_line_montgomeryIntegrand_le hC_fe.le hfe hx t y)

/-- Integrability of Montgomery's integrand along the left vertical line `Re s = -3/4` for
`0 < x` and `t : ℝ`. -/
theorem integrable_left_line_montgomeryIntegrand {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Integrable (fun y : ℝ ↦
      -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)) volume :=
  ((integrable_shifted_left_line_montgomeryIntegrand hx t).add
    ((integrable_montgomeryKernel_neg_three_fourths hx t).const_mul
      (Real.log (max |t| 2) : ℂ))).congr
    (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)

/-- Uniform `O(x^{-5/4})` bound on the improper integral of Montgomery's integrand along the left
vertical line `Re s = -3/4` for `1 ≤ x` and `t : ℝ`. -/
theorem exists_norm_integral_left_line_montgomeryIntegrand_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
      ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ y : ℝ, -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) *
        montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ C * x ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨C_fe, hC_fe, hfe⟩ := exists_norm_neg_logDeriv_riemannZeta_sub_log_le
  set I₀ : ℝ := ∫ u : ℝ, (1 + u ^ 2) ^ (-(3 / 4 : ℝ))
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun u ↦ by positivity
  set C : ℝ := (2 * Real.pi)⁻¹ * (32 * (C_fe + 4) * I₀) + 1
  refine ⟨C, by positivity, fun x hx t ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  set g : ℝ → ℂ := fun y ↦ (-logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) -
    (Real.log (max |t| 2) : ℂ)) * montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)
  have hint_sub : Integrable g volume := integrable_shifted_left_line_montgomeryIntegrand hx_pos t
  have hint_ker := (integrable_montgomeryKernel_neg_three_fourths hx_pos t).const_mul
    (Real.log (max |t| 2) : ℂ)
  have hint_eq : (∫ y : ℝ, -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) *
      montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, g y := by
    rw [show (fun y : ℝ ↦ -logDeriv riemannZeta ((-3 / 4 : ℂ) + (y : ℂ) * I) *
          montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ g y + (Real.log (max |t| 2) : ℂ) *
          montgomeryKernel x t ((-3 / 4 : ℂ) + (y : ℂ) * I) from funext fun _ ↦ by dsimp [g]; ring,
      integral_add hint_sub hint_ker, integral_const_mul,
      integral_montgomeryKernel_neg_three_fourths hx t, mul_zero, add_zero]
  have hmaj_int : Integrable (fun y : ℝ ↦
      32 * (C_fe + 4) * x ^ (-(5 / 4 : ℝ)) * (1 + (y - t) ^ 2) ^ (-(3 / 4 : ℝ))) volume :=
    (integrable_one_add_sq_rpow_neg_three_fourths.comp_sub_right t).const_mul _
  have hint_norm : ‖∫ y : ℝ, g y‖ ≤ 32 * (C_fe + 4) * I₀ * x ^ (-(5 / 4 : ℝ)) :=
    ((norm_integral_le_integral_norm _).trans (integral_mono hint_sub.norm hmaj_int
      (norm_shifted_left_line_montgomeryIntegrand_le hC_fe.le hfe hx_pos t))).trans_eq
        (by rw [integral_const_mul,
              integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) t]; ring)
  rw [hint_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  exact (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans
    (by dsimp only [C]; linarith [show (0 : ℝ) ≤ x ^ (-(5 / 4 : ℝ)) by positivity])

end RiemannZeta.PairCorrelation
