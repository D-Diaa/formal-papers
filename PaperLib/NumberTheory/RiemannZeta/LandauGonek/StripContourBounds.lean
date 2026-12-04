/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.Dirichlet
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Rectangular Contour Identity and Strip Estimates for Gonek's Explicit Formula

This module establishes the rectangular contour identity for `(-logDeriv riemannZeta s) * x^s` on
`[1 - c, c] × [t₀, T']` (`c = 1 + 1 / log (3 * x)`, `t₀ ∈ [2, 3]` zero-free) and proves uniform
upper bounds for the bottom horizontal edge, top horizontal edge (at any zero-free height
`T' ≥ 20`), and left vertical edge (via the functional equation, digamma Cauchy derivative
estimates, and integration by parts).

## Main results

* `PaperLib.RiemannZeta.LandauGonek.gonek_contour_identity`: exact residue formula expressing
  `∑_{t₀ < γ ≤ T'} m_ρ x^ρ` in terms of the four boundary integrals on `[1 - c, c] × [t₀, T']`.
* `PaperLib.RiemannZeta.LandauGonek.exists_bottom_horiz_gonek_integral_le`: `O(x)` bound on a
  zero-free bottom horizontal segment `Im s = t₀ ∈ [2, 3]`.
* `PaperLib.RiemannZeta.LandauGonek.exists_top_horiz_gonek_integral_le`:
  `O(x * log (2 * T') * log (log (3 * x)))` bound on the top horizontal segment `Im s = T'`.
* `PaperLib.RiemannZeta.LandauGonek.exists_left_line_gonek_integral_le`:
  `O(x * log (2 * x * T') * log (log (3 * x)) + log (2 * T') * min T' (1 / log x))` bound on the
  left vertical segment `Re s = 1 - c`.

## References

* S. M. Gonek, *An explicit formula of Landau and its applications to the theory of the
  zeta-function*, Contemp. Math. **143**, Amer. Math. Soc., Providence, RI, 1993, pp. 395–413.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  Oxford, 1986.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace PaperLib.RiemannZeta.LandauGonek

/-! ## Section 1: Elementary Abscissa and Logarithm Inequalities -/

private lemma twelve_div_eleven_lt_log_three_mul {x : ℝ} (hx : 1 < x) :
    (12 / 11 : ℝ) < Real.log (3 * x) := by
  have hexp_neg : (10 / 11 : ℝ) ≤ Real.exp (-1 / 11) := by
    have := Real.add_one_le_exp (-1 / 11 : ℝ); linarith
  have hexp_pos : Real.exp (1 / 11 : ℝ) ≤ 11 / 10 := by
    rw [show (1 / 11 : ℝ) = -(-1 / 11) by norm_num, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hexp1 : Real.exp (1 : ℝ) < 2.7182818286 := Real.exp_one_lt_d9
  have hexp12 : Real.exp (12 / 11 : ℝ) < 3 * x := by
    rw [show (12 / 11 : ℝ) = 1 + 1 / 11 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 11 : ℝ)]
  calc (12 / 11 : ℝ) = Real.log (Real.exp (12 / 11)) := (Real.log_exp _).symm
    _ < Real.log (3 * x) := Real.log_lt_log (Real.exp_pos _) hexp12

private lemma one_lt_log_three_mul {x : ℝ} (hx : 1 < x) : 1 < Real.log (3 * x) := by
  linarith [twelve_div_eleven_lt_log_three_mul hx]

private lemma one_div_twelve_le_log_log_three_mul {x : ℝ} (hx : 1 < x) :
    (1 / 12 : ℝ) ≤ Real.log (Real.log (3 * x)) := by
  have h12 : (12 / 11 : ℝ) < Real.log (3 * x) := twelve_div_eleven_lt_log_three_mul hx
  have h1 : (1 / 12 : ℝ) ≤ Real.log (12 / 11 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 12 / 11)
    linarith [show (1 : ℝ) - (12 / 11 : ℝ)⁻¹ = 1 / 12 by norm_num]
  exact h1.trans (Real.log_le_log (by norm_num) h12.le)

private lemma one_le_log_two_mul {T' : ℝ} (hT' : 20 ≤ T') : 1 ≤ Real.log (2 * T') := by
  have h : Real.exp 1 < 2 * T' := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 * T') := Real.log_le_log (Real.exp_pos 1) h.le

private lemma gonek_abscissa_bounds {x : ℝ} (hx : 1 < x) :
    let c : ℝ := 1 + 1 / Real.log (3 * x)
    let a : ℝ := 1 - c
    (-1 < a ∧ a < 0 ∧ 1 < c ∧ c < 2 ∧ a < c ∧ c - a ≤ 3 ∧
      x ^ c ≤ Real.exp 1 * x ∧ x ^ a ≤ 1) := by
  have hlog : 1 < Real.log (3 * x) := one_lt_log_three_mul hx
  have hδ_pos : 0 < 1 / Real.log (3 * x) := by positivity
  have hδ_lt : 1 / Real.log (3 * x) < 1 := (div_lt_one (by linarith)).mpr hlog
  have hxc : x ^ (1 + 1 / Real.log (3 * x)) ≤ Real.exp 1 * x := by
    rw [Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_def_of_pos (by linarith)]
    have hdiv : Real.log x * (1 / Real.log (3 * x)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    nlinarith [Real.exp_le_exp.mpr hdiv]
  have hxa : x ^ (1 - (1 + 1 / Real.log (3 * x))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hxc, hxa⟩

private lemma norm_cpow_add_mul_I {x σ t : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = x ^ σ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

private lemma analyticAt_cpow_const {x : ℝ} (hx : 0 < x) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s := by
  have hfun : (fun z : ℂ ↦ (x : ℂ) ^ z) = fun z ↦ Complex.exp (Complex.log (x : ℂ) * z) :=
    funext fun z ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') z
  rw [hfun]; exact (analyticAt_const.mul analyticAt_id).cexp

/-! ## Section 2: Rectangular Contour Identity -/

private lemma meromorphicAt_riemannZeta_all (s : ℂ) : MeromorphicAt riemannZeta s := by
  rcases eq_or_ne s 1 with rfl | hs1
  · refine ((TauCeti.Contour.meromorphicAt_sub_inv 1).mul
      (RiemannZeta.analyticAt_riemannZeta₁ 1).meromorphicAt).congr ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (riemannZeta_eq_inv_sub_mul hz).symm
  · exact (analyticOn_riemannZeta s hs1).meromorphicAt

private lemma meromorphicOrderAt_riemannZeta_of_ne_one {s : ℂ} (hs1 : s ≠ 1) :
    meromorphicOrderAt riemannZeta s =
      ((_root_.RiemannZeta.PairCorrelation.zeroMultiplicity s : ℤ) : WithTop ℤ) := by
  rw [(analyticOn_riemannZeta s hs1).meromorphicOrderAt_eq,
    _root_.RiemannZeta.PairCorrelation.zeroMultiplicity_def, analyticOrderNatAt]
  rw [← ENat.natCast_toNat
    (_root_.RiemannZeta.PairCorrelation.analyticOrderAt_riemannZeta_ne_top hs1)]
  simp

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

/-- Rectangular contour identity for `(-logDeriv riemannZeta s) * x^s` on
`[1 - c, c] × [t₀, T']` with `c = 1 + 1 / log (3 * x)`, `x > 1`, zero-free `t₀ ∈ [2, 3]`, and
zero-free `T' ≥ 20`. -/
theorem gonek_contour_identity {x t₀ T' : ℝ} (hx : 1 < x) (ht₀_lo : 2 ≤ t₀) (ht₀_hi : t₀ ≤ 3)
    (hT' : 20 ≤ T') (hno₀ : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ t₀)
    (hno : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') :
    let c : ℝ := 1 + 1 / Real.log (3 * x)
    let a : ℝ := 1 - c
    (∑ ρ ∈ _root_.RiemannZeta.PairCorrelation.zetaZerosIoc T' \
        _root_.RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
        (_root_.RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) =
      -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in t₀..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)) *
            (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in t₀..T', (-logDeriv riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I)) *
            (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ σ in a..c, (-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)) *
            (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * Complex.I)) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ σ in a..c, (-logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I)) *
            (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I)) := by
  intro c a
  obtain ⟨ha_gt, ha_neg, _, _, hac, _, _, _⟩ := gonek_abscissa_bounds hx
  have hx_pos : 0 < x := by linarith
  set z_bl : ℂ := (a : ℂ) + (t₀ : ℂ) * I; set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  have hz_re : z_bl.re = a := by simp [z_bl]
  have hz_im : z_bl.im = t₀ := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = T' := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (-1 : ℝ) 3 ×ℂ Set.Ioo (t₀ - 1) (T' + 1)
  set S_all : Finset ℂ := _root_.RiemannZeta.PairCorrelation.zetaZerosIoc (T' + 1)
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le hac.le, Set.uIcc_of_le (by linarith)] at hs
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := fun w ⟨hwU, hwS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hwU
    have hw1 : w ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h; simp only [one_im] at him; linarith [hwU.2.1]
    have hζw : riemannZeta w ≠ 0 := fun h0 ↦ hwS (Finset.mem_coe.mpr
      (_root_.RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr
        ⟨h0, by linarith [hwU.2.1], hwU.2.2.le⟩))
    exact ((AnalyticAt.logDeriv (analyticOn_riemannZeta w hw1) hζw).neg.mul
      (analyticAt_cpow_const hx_pos w)).differentiableAt.differentiableWithinAt
  have hmero : ∀ s, MeromorphicAt F s := fun s ↦
    ((((meromorphicAt_riemannZeta_all s).deriv.div (meromorphicAt_riemannZeta_all s)).neg).congr
      (Eventually.of_forall fun z ↦ by simp [logDeriv_apply])).mul
      (analyticAt_cpow_const hx_pos s).meromorphicAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) :=
    fun s hs hmem ↦ by
      rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
        Set.uIcc_of_le hac.le, Set.uIcc_of_le (by linarith)] at hs
      have hm := Finset.mem_coe.mp hmem
      obtain ⟨hζ, him_pos, _⟩ := _root_.RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hm
      have hre0 := _root_.RiemannZeta.PairCorrelation.re_pos_of_mem_zetaZerosIoc hm
      have hre1 := _root_.RiemannZeta.PairCorrelation.re_lt_one_of_mem_zetaZerosIoc hm
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hno₀ s hζ (by rw [abs_of_pos him_pos, him])
      · exact hno s hζ (by rw [abs_of_pos him_pos, him])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff (fun s _ _ ↦ hmero s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun u _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle u)) (by simp)
    (fun u _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier u))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hsub_sdiff : _root_.RiemannZeta.PairCorrelation.zetaZerosIoc T' \
      _root_.RiemannZeta.PairCorrelation.zetaZerosIoc t₀ ⊆ S_all := by
    intro ρ hρ
    exact _root_.RiemannZeta.PairCorrelation.zetaZerosIoc_mono (by linarith)
      (Finset.mem_sdiff.mp hρ).1
  have hsum_eq : (∑ ρ ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
        TauCeti.Contour.residue F ρ) =
      -(∑ ρ ∈ _root_.RiemannZeta.PairCorrelation.zetaZerosIoc T' \
        _root_.RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
        (_root_.RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_subset hsub_sdiff]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have hρ_in := hsub_sdiff hρ
      obtain ⟨hρT, hρnot0⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨hζ, him_pos, him_leT⟩ := _root_.RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρT
      have him_gt0 : t₀ < ρ.im := by
        by_contra hle; push Not at hle
        exact hρnot0 (_root_.RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr ⟨hζ, him_pos, hle⟩)
      have him_ltT : ρ.im < T' :=
        lt_of_le_of_ne him_leT fun heq ↦ hno ρ hζ (by rw [abs_of_pos him_pos, heq])
      have hre0 := _root_.RiemannZeta.PairCorrelation.re_pos_of_mem_zetaZerosIoc hρ_in
      have hre1 := _root_.RiemannZeta.PairCorrelation.re_lt_one_of_mem_zetaZerosIoc hρ_in
      have hmem : ρ ∈ Set.Ioo z_bl.re w_tr.re ×ℂ Set.Ioo z_bl.im w_tr.im := by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, Set.mem_Ioo, Set.mem_Ioo]
        exact ⟨⟨by linarith, by linarith⟩, ⟨him_gt0, him_ltT⟩⟩
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hmem, one_mul]
      have hρ1 := _root_.RiemannZeta.PairCorrelation.ne_one_of_mem_zetaZerosIoc hρ_in
      have hres_ρ := residue_neg_logDeriv_mul_of_meromorphicOrderAt
        (meromorphicAt_riemannZeta_all ρ) (meromorphicOrderAt_riemannZeta_of_ne_one hρ1)
        (analyticAt_cpow_const hx_pos ρ)
      simpa [F] using hres_ρ
    · intro ρ hρ hnot
      obtain ⟨hζ, him_pos, _⟩ := _root_.RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ
      have hnotRect : ρ ∉ Complex.Rectangle z_bl w_tr := fun hmem ↦ by
        rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
          Set.uIcc_of_le hac.le, Set.uIcc_of_le (by linarith)] at hmem
        have him_gt : t₀ < ρ.im :=
          lt_of_le_of_ne hmem.2.1 fun heq ↦ hno₀ ρ hζ (by rw [abs_of_pos him_pos, ← heq])
        exact hnot (Finset.mem_sdiff.mpr
          ⟨_root_.RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mpr ⟨hζ, him_pos, hmem.2.2⟩,
            fun h0 ↦ by linarith [(_root_.RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp h0).2.2]⟩)
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int, hsum_eq] at hres; simp only [smul_eq_mul] at hres
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hinv_I : (2 * (Real.pi : ℂ) * I)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [hpi_ne, Complex.I_ne_zero]
  have hmul := congrArg (fun w : ℂ ↦ -(2 * (Real.pi : ℂ) * I)⁻¹ * w) hres
  have hcancel : -(2 * (Real.pi : ℂ) * I)⁻¹ * (2 * (Real.pi : ℂ) * I *
      -(∑ ρ ∈ _root_.RiemannZeta.PairCorrelation.zetaZerosIoc T' \
          _root_.RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
          (_root_.RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ)) =
      ∑ ρ ∈ _root_.RiemannZeta.PairCorrelation.zetaZerosIoc T' \
        _root_.RiemannZeta.PairCorrelation.zetaZerosIoc t₀,
        (_root_.RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ := by
    field_simp [hpi_ne, Complex.I_ne_zero]
  rw [hcancel] at hmul; dsimp only [F] at hmul
  linear_combination (norm := skip) -hmul +
    ((∫ t in t₀..T', -logDeriv riemannZeta ((a : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)) -
      (∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I))) * hinv_I
  ring

/-! ## Section 3: Bottom Horizontal Segment Bound -/

/-- Uniform `O(x)` bound for a zero-free bottom horizontal contour integral along `Im s = t₀`
(`2 ≤ t₀`). -/
theorem exists_bottom_horiz_gonek_integral_le {t₀ : ℝ} (ht₀_lo : 2 ≤ t₀)
    (hno₀ : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ t₀) :
    ∃ C > 0, ∀ x : ℝ, 1 < x →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      let a : ℝ := 1 - c
      ‖∫ σ in a..c, (-logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ≤ C * x := by
  have hcont : ContinuousOn (fun σ : ℝ ↦ -logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I))
      (Set.Icc (-1 : ℝ) 2) := by
    intro σ _
    set s : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
    have hs1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp [s] at this; linarith
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦
      hno₀ s h0 (by simp [s, abs_of_pos (by linarith : (0 : ℝ) < t₀)])
    have han : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z) s :=
      (AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hζs).neg.continuousAt
    have hline : ContinuousAt (fun u : ℝ ↦ (u : ℂ) + (t₀ : ℂ) * I) σ :=
      (Complex.continuous_ofReal.add continuous_const).continuousAt
    exact (han.comp (f := fun u : ℝ ↦ (u : ℂ) + (t₀ : ℂ) * I) hline).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  refine ⟨3 * Real.exp 1 * M, by positivity, fun x hx ↦ ?_⟩
  intro c a
  obtain ⟨ha_gt, _, _, _, hac, hca, hxc, _⟩ := gonek_abscissa_bounds hx
  have hbd : ∀ σ ∈ Set.uIoc a c,
      ‖(-logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I)) *
          (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ M * (Real.exp 1 * x) := by
    intro σ hσ; rw [Set.uIoc_of_le hac.le, Set.mem_Ioc] at hσ
    have h1 : ‖-logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ M :=
      (hM₀ σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).trans (le_max_left M₀ 1)
    have h2 : ‖(x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ Real.exp 1 * x := by
      rw [norm_cpow_add_mul_I (by linarith)]
      exact (Real.rpow_le_rpow_of_exponent_le hx.le hσ.2).trans hxc
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) hM_pos.le
  calc ‖∫ σ in a..c, (-logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I)) *
          (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * I)‖
      ≤ (M * (Real.exp 1 * x)) * |c - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ ≤ (M * (Real.exp 1 * x)) * 3 := by rw [abs_of_pos (by linarith)]; gcongr
    _ = 3 * Real.exp 1 * M * x := by ring

/-! ## Section 4: Top Horizontal Segment Bound -/

private lemma continuous_cpow_affine {x : ℝ} (hx : 0 < x) {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous fun t : ℝ ↦ (x : ℂ) ^ g t := by
  have hfun : (fun t : ℝ ↦ (x : ℂ) ^ g t) = fun t ↦ Complex.exp (Complex.log (x : ℂ) * g t) := by
    funext t; exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') _
  rw [hfun]; exact Complex.continuous_exp.comp (continuous_const.mul hg)

private lemma norm_integral_cpow_sub_rpow_div_le {x β u : ℝ} (hx : 1 < x) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hu : u ≠ 0) :
    let c : ℝ := 1 + 1 / Real.log (3 * x)
    let a : ℝ := 1 - c
    ‖∫ σ in a..c, (((x ^ σ - x ^ β : ℝ) : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I))‖ ≤
      (24 * Real.exp 1 + (1 + Real.exp 1) * (12 * Real.log 2 + 1)) * x *
        Real.log (Real.log (3 * x)) := by
  intro c a
  set δ : ℝ := 1 / Real.log (3 * x)
  have hlog3x : 1 < Real.log (3 * x) := one_lt_log_three_mul hx
  have hll : (1 / 12 : ℝ) ≤ Real.log (Real.log (3 * x)) := one_div_twelve_le_log_log_three_mul hx
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := (div_lt_one (by linarith)).mpr hlog3x
  obtain ⟨_, _, _, _, _, _, hxc, _⟩ := gonek_abscissa_bounds hx
  have hx_pos : 0 < x := by linarith
  have : a = -δ := by dsimp only [a, c, δ]; ring
  have : c = 1 + δ := rfl
  have h_le1 : a ≤ β - δ := by linarith
  have h_le2 : β - δ ≤ β + δ := by linarith
  have h_le3 : β + δ ≤ c := by linarith
  have hden_ne : ∀ σ : ℝ, (((σ - β : ℝ) : ℂ) + (u : ℂ) * I) ≠ 0 := fun σ h ↦
    hu (by simpa using congrArg Complex.im h)
  let f : ℝ → ℂ := fun σ ↦ ((x ^ σ - x ^ β : ℝ) : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp ((continuous_const.rpow continuous_id fun _ ↦
      Or.inl hx_pos.ne').sub continuous_const)).div
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).add continuous_const)
      hden_ne
  have hsplit : (∫ σ in a..c, f σ) =
      (∫ σ in a..(β - δ), f σ) + (∫ σ in (β - δ)..(β + δ), f σ) + (∫ σ in (β + δ)..c, f σ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
  have hlog2δ : Real.log (2 * Real.log (3 * x)) ≤
      (12 * Real.log 2 + 1) * Real.log (Real.log (3 * x)) := by
    rw [Real.log_mul two_ne_zero (by linarith)]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); nlinarith
  have hpiece1 : ‖∫ σ in a..(β - δ), f σ‖ ≤ x * Real.log (2 * Real.log (3 * x)) := by
    have hle : ∀ᵐ σ ∂volume, σ ∈ Set.Ioc a (β - δ) → ‖f σ‖ ≤ x / (β - σ) :=
      Filter.Eventually.of_forall fun σ hσ ↦ by
        have hpos : 0 < β - σ := by linarith [hσ.2]
        have hnum : |x ^ σ - x ^ β| ≤ x := by
          have h1 : x ^ σ ≤ x ^ β := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [hσ.2])
          have h2 : x ^ β ≤ x :=
            (Real.rpow_le_rpow_of_exponent_le hx.le hβ1.le).trans_eq (Real.rpow_one x)
          rw [abs_of_nonpos (by linarith)]; linarith [Real.rpow_pos_of_pos hx_pos σ]
        have hden : β - σ ≤ ‖(((σ - β : ℝ) : ℂ) + (u : ℂ) * I)‖ := by
          have := Complex.abs_re_le_norm (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)
          simpa [abs_of_neg (show σ - β < 0 by linarith)] using this
        dsimp only [f]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) hpos hden).trans
          (div_le_div_of_nonneg_right hnum hpos.le)
    have hint_g : IntervalIntegrable (fun σ ↦ x / (β - σ)) volume a (β - δ) :=
      ContinuousOn.intervalIntegrable fun σ hσ ↦ by
        rw [Set.uIcc_of_le h_le1] at hσ
        exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
          (by dsimp; linarith [hσ.2, hδ_pos])).continuousWithinAt
    have hftc : (∫ σ in a..(β - δ), x / (β - σ)) = x * Real.log ((β - a) / δ) := by
      have hd : ∀ σ ∈ Set.uIcc a (β - δ),
          HasDerivAt (fun t ↦ -x * Real.log (β - t)) (x / (β - σ)) σ := fun σ hσ ↦ by
        rw [Set.uIcc_of_le h_le1] at hσ
        have hne : β - σ ≠ 0 := by linarith [hσ.2, hδ_pos]
        have h2 := (Real.hasDerivAt_log hne).comp σ ((hasDerivAt_id' σ).const_sub β)
        exact (h2.const_mul (-x)).congr_deriv (by field_simp [hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_g,
        show β - (β - δ) = δ by ring,
        show -x * Real.log δ - -x * Real.log (β - a) =
          x * (Real.log (β - a) - Real.log δ) by ring,
        ← Real.log_div (by linarith) hδ_pos.ne']
    refine (intervalIntegral.norm_integral_le_of_norm_le h_le1 hle hint_g).trans ?_
    rw [hftc]
    have hrat : (β - a) / δ ≤ 2 * Real.log (3 * x) := by
      rw [div_le_iff₀ hδ_pos]
      have h2 : 2 * Real.log (3 * x) * δ = 2 := by
        dsimp only [δ]; field_simp [(by linarith : Real.log (3 * x) ≠ 0)]
      linarith
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (by linarith) hδ_pos) hrat) hx_pos.le
  have hpiece2 : ‖∫ σ in (β - δ)..(β + δ), f σ‖ ≤ 2 * Real.exp 1 * x := by
    have hbd : ∀ σ ∈ Set.uIoc (β - δ) (β + δ), ‖f σ‖ ≤ x ^ c * Real.log x := by
      intro σ hσ; rw [Set.uIoc_of_le h_le2] at hσ
      have hdiff : |x ^ σ - x ^ β| ≤ (x ^ c * Real.log x) * |σ - β| := by
        have hd : ∀ t ∈ Set.uIcc β σ,
            HasDerivAt (fun y : ℝ ↦ x ^ y) (x ^ t * Real.log x) t := fun t _ ↦ by
          have hfun : (fun y : ℝ ↦ x ^ y) = fun y ↦ Real.exp (Real.log x * y) := by
            funext y; exact Real.rpow_def_of_pos hx_pos y
          rw [hfun]
          have h1 : HasDerivAt (fun y : ℝ ↦ Real.log x * y) (Real.log x) t := by
            simpa using (hasDerivAt_id t).const_mul (Real.log x)
          simpa [hfun, mul_comm] using h1.exp
        have hint : IntervalIntegrable (fun t : ℝ ↦ x ^ t * Real.log x) volume β σ :=
          ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hx_pos.ne').mul
            continuous_const).intervalIntegrable _ _
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        have htle : t ≤ c := (Set.uIoc_subset_uIcc ht).2.trans
          (max_le (by linarith) (by linarith [hσ.2]))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le t)
          (Real.log_nonneg hx.le))]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx.le htle)
          (Real.log_nonneg hx.le)
      dsimp only [f]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      by_cases hσβ : σ = β
      · subst hσβ; simp only [sub_self, abs_zero, zero_div]
        exact mul_nonneg (Real.rpow_nonneg hx_pos.le c) (Real.log_nonneg hx.le)
      · have hpos : 0 < |σ - β| := abs_pos.mpr (sub_ne_zero.mpr hσβ)
        have hden : |σ - β| ≤ ‖(((σ - β : ℝ) : ℂ) + (u : ℂ) * I)‖ := by
          simpa using Complex.abs_re_le_norm (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)
        calc |x ^ σ - x ^ β| / ‖(((σ - β : ℝ) : ℂ) + (u : ℂ) * I)‖
            ≤ |x ^ σ - x ^ β| / |σ - β| := div_le_div_of_nonneg_left (abs_nonneg _) hpos hden
          _ ≤ ((x ^ c * Real.log x) * |σ - β|) / |σ - β| :=
                div_le_div_of_nonneg_right hdiff hpos.le
          _ = x ^ c * Real.log x := mul_div_cancel_right₀ _ hpos.ne'
    calc ‖∫ σ in (β - δ)..(β + δ), f σ‖
        ≤ (x ^ c * Real.log x) * |(β + δ) - (β - δ)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = 2 * x ^ c * (Real.log x / Real.log (3 * x)) := by
            rw [show (β + δ) - (β - δ) = 2 * δ by ring, abs_of_pos (by linarith)]
            dsimp only [δ]; ring
      _ ≤ 2 * (Real.exp 1 * x) * 1 := by
            have h1 : Real.log x / Real.log (3 * x) ≤ 1 :=
              (div_le_one (by linarith)).mpr (Real.log_le_log hx_pos (by linarith))
            have : 0 ≤ Real.log x / Real.log (3 * x) :=
              div_nonneg (Real.log_nonneg hx.le) (by linarith)
            nlinarith [Real.rpow_pos_of_pos hx_pos c]
      _ = 2 * Real.exp 1 * x := by ring
  have hpiece3 : ‖∫ σ in (β + δ)..c, f σ‖ ≤ Real.exp 1 * x * Real.log (2 * Real.log (3 * x)) := by
    have hle : ∀ᵐ σ ∂volume, σ ∈ Set.Ioc (β + δ) c → ‖f σ‖ ≤ (Real.exp 1 * x) / (σ - β) :=
      Filter.Eventually.of_forall fun σ hσ ↦ by
        have hpos : 0 < σ - β := by linarith [hσ.1]
        have hnum : |x ^ σ - x ^ β| ≤ Real.exp 1 * x := by
          have h1 : x ^ β ≤ x ^ σ := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [hσ.1])
          have h2 : x ^ σ ≤ Real.exp 1 * x :=
            (Real.rpow_le_rpow_of_exponent_le hx.le hσ.2).trans hxc
          rw [abs_of_nonneg (by linarith)]; linarith [Real.rpow_pos_of_pos hx_pos β]
        have hden : σ - β ≤ ‖(((σ - β : ℝ) : ℂ) + (u : ℂ) * I)‖ := by
          have := Complex.abs_re_le_norm (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)
          simpa [abs_of_pos hpos] using this
        dsimp only [f]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) hpos hden).trans
          (div_le_div_of_nonneg_right hnum hpos.le)
    have hint_g : IntervalIntegrable (fun σ ↦ (Real.exp 1 * x) / (σ - β)) volume (β + δ) c :=
      ContinuousOn.intervalIntegrable fun σ hσ ↦ by
        rw [Set.uIcc_of_le h_le3] at hσ
        exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
          (by dsimp; linarith [hσ.1, hδ_pos])).continuousWithinAt
    have hftc : (∫ σ in (β + δ)..c, (Real.exp 1 * x) / (σ - β)) =
        Real.exp 1 * x * Real.log ((c - β) / δ) := by
      have hd : ∀ σ ∈ Set.uIcc (β + δ) c,
          HasDerivAt (fun t ↦ Real.exp 1 * x * Real.log (t - β)) ((Real.exp 1 * x) / (σ - β)) σ :=
        fun σ hσ ↦ by
          rw [Set.uIcc_of_le h_le3] at hσ
          have hne : σ - β ≠ 0 := by linarith [hσ.1, hδ_pos]
          have h2 := (Real.hasDerivAt_log hne).comp σ ((hasDerivAt_id' σ).sub_const β)
          exact (h2.const_mul (Real.exp 1 * x)).congr_deriv (by field_simp [hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_g,
        show β + δ - β = δ by ring, ← mul_sub, ← Real.log_div (by linarith) hδ_pos.ne']
    refine (intervalIntegral.norm_integral_le_of_norm_le h_le3 hle hint_g).trans ?_
    rw [hftc]
    have hrat : (c - β) / δ ≤ 2 * Real.log (3 * x) := by
      rw [div_le_iff₀ hδ_pos]
      have h2 : 2 * Real.log (3 * x) * δ = 2 := by
        dsimp only [δ]; field_simp [(by linarith : Real.log (3 * x) ≠ 0)]
      linarith
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (by linarith) hδ_pos) hrat)
      (by positivity)
  have htri : ‖∫ σ in a..c, f σ‖ ≤
      ‖∫ σ in a..(β - δ), f σ‖ + ‖∫ σ in (β - δ)..(β + δ), f σ‖ + ‖∫ σ in (β + δ)..c, f σ‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have h2e_le : 2 * Real.exp 1 * x ≤ 24 * Real.exp 1 * x * Real.log (Real.log (3 * x)) := by
    have : 0 ≤ 2 * Real.exp 1 * x := by positivity
    nlinarith
  have h1 : (1 + Real.exp 1) * x * Real.log (2 * Real.log (3 * x)) ≤
      (1 + Real.exp 1) * x * ((12 * Real.log 2 + 1) * Real.log (Real.log (3 * x))) :=
    mul_le_mul_of_nonneg_left hlog2δ (by positivity)
  linarith

private lemma norm_integral_inv_sub_add_I_le {x β u : ℝ} (hx : 1 < x) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hu : u ≠ 0) :
    let c : ℝ := 1 + 1 / Real.log (3 * x)
    let a : ℝ := 1 - c
    ‖∫ σ in a..c, (1 : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
      Real.log (2 * Real.log (3 * x)) + Real.pi := by
  intro c a
  set δ : ℝ := 1 / Real.log (3 * x)
  have hlog3x : 1 < Real.log (3 * x) := one_lt_log_three_mul hx
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := (div_lt_one (by linarith)).mpr hlog3x
  have : a = -δ := by dsimp only [a, c, δ]; ring
  have : c = 1 + δ := rfl
  have hden_ne : ∀ σ : ℝ, (((σ - β : ℝ) : ℂ) + (u : ℂ) * I) ≠ 0 := fun σ h ↦
    hu (by simpa using congrArg Complex.im h)
  let f : ℝ → ℂ := fun σ ↦ (1 : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)
  have hf_int : IntervalIntegrable f volume a c :=
    (continuous_const.div
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).add continuous_const)
      hden_ne).intervalIntegrable _ _
  have : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hden_pos : ∀ σ : ℝ, 0 < (σ - β) ^ 2 + u ^ 2 := fun σ ↦ by positivity
  have hre_pt : ∀ σ : ℝ, Complex.reCLM (f σ) = (σ - β) / ((σ - β) ^ 2 + u ^ 2) := fun σ ↦ by
    dsimp only [f, Complex.reCLM_apply]; rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]; ring
  have him_pt : ∀ σ : ℝ, Complex.imCLM (f σ) = -u / ((σ - β) ^ 2 + u ^ 2) := fun σ ↦ by
    dsimp only [f, Complex.imCLM_apply]; rw [one_div, Complex.inv_im, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]; ring
  have hre_int : (∫ σ in a..c, f σ).re =
      (1 / 2 : ℝ) * Real.log (((c - β) ^ 2 + u ^ 2) / ((a - β) ^ 2 + u ^ 2)) := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hf_int
    change (∫ σ in a..c, Complex.reCLM (f σ)) = (∫ σ in a..c, f σ).re at hcomm
    rw [← hcomm]; simp_rw [hre_pt]
    have hd : ∀ σ ∈ Set.uIcc a c,
        HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log ((t - β) ^ 2 + u ^ 2))
          ((σ - β) / ((σ - β) ^ 2 + u ^ 2)) σ := fun σ _ ↦ by
      have hpos : (σ - β) ^ 2 + u ^ 2 ≠ 0 := (hden_pos σ).ne'
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - β) ^ 2 + u ^ 2) (2 * (σ - β)) σ := by
        have hsq := ((hasDerivAt_id' σ).sub_const β).pow 2
        simpa using hsq.add_const (u ^ 2)
      exact (((Real.hasDerivAt_log hpos).comp σ h1).const_mul (1 / 2 : ℝ)).congr_deriv
        (by field_simp [hpos])
    have hint : IntervalIntegrable (fun σ ↦ (σ - β) / ((σ - β) ^ 2 + u ^ 2)) volume a c :=
      ((continuous_id.sub continuous_const).div
        (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun σ ↦ (hden_pos σ).ne').intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, ← mul_sub,
      ← Real.log_div (hden_pos c).ne' (hden_pos a).ne']
  have him_int : (∫ σ in a..c, f σ).im =
      Real.arctan ((a - β) / u) - Real.arctan ((c - β) / u) := by
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hf_int
    change (∫ σ in a..c, Complex.imCLM (f σ)) = (∫ σ in a..c, f σ).im at hcomm
    rw [← hcomm]; simp_rw [him_pt]
    have hd : ∀ σ ∈ Set.uIcc a c,
        HasDerivAt (fun t ↦ -Real.arctan ((t - β) / u)) (-u / ((σ - β) ^ 2 + u ^ 2)) σ :=
      fun σ _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t - β) / u) (1 / u) σ :=
          ((hasDerivAt_id' σ).sub_const β).div_const u
        refine (((Real.hasDerivAt_arctan ((σ - β) / u)).comp σ h1).neg).congr_deriv ?_
        have hpos1 : 1 + ((σ - β) / u) ^ 2 ≠ 0 := by positivity
        have hpos2 : (σ - β) ^ 2 + u ^ 2 ≠ 0 := (hden_pos σ).ne'
        field_simp [hu, hpos1, hpos2]; ring
    have hint : IntervalIntegrable (fun σ ↦ -u / ((σ - β) ^ 2 + u ^ 2)) volume a c :=
      (continuous_const.div
        (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun σ ↦ (hden_pos σ).ne').intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring
  have hre_bd : |(∫ σ in a..c, f σ).re| ≤ Real.log (2 * Real.log (3 * x)) := by
    rw [hre_int, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    set A : ℝ := (a - β) ^ 2 + u ^ 2; set B : ℝ := (c - β) ^ 2 + u ^ 2
    have hA_pos : 0 < A := hden_pos a; have hB_pos : 0 < B := hden_pos c
    have : δ ≤ c - β := by linarith
    have : c - β ≤ 2 := by linarith
    have : δ ≤ β - a := by linarith
    have : β - a ≤ 2 := by linarith
    have hA_lo : δ ^ 2 + u ^ 2 ≤ A := by
      dsimp only [A]; rw [show (a - β) ^ 2 = (β - a) ^ 2 by ring]; nlinarith
    have hA_hi : A ≤ 4 + u ^ 2 := by
      dsimp only [A]; rw [show (a - β) ^ 2 = (β - a) ^ 2 by ring]; nlinarith
    have hB_lo : δ ^ 2 + u ^ 2 ≤ B := by dsimp only [B]; nlinarith
    have hB_hi : B ≤ 4 + u ^ 2 := by dsimp only [B]; nlinarith
    have hK_ge1 : (1 : ℝ) ≤ (2 / δ) ^ 2 := by
      have : 1 ≤ 2 / δ := by rw [one_le_div hδ_pos]; linarith
      nlinarith
    have hsq : (2 / δ) ^ 2 * δ ^ 2 = 4 := by field_simp [hδ_pos.ne']; ring
    have hBA_le : B / A ≤ (2 / δ) ^ 2 := by rw [div_le_iff₀ hA_pos]; nlinarith
    have hAB_le : A / B ≤ (2 / δ) ^ 2 := by rw [div_le_iff₀ hB_pos]; nlinarith
    have h2δ : 2 / δ = 2 * Real.log (3 * x) := by dsimp only [δ]; rw [div_div_eq_mul_div, div_one]
    have hlog_bd : |Real.log (B / A)| ≤ 2 * Real.log (2 * Real.log (3 * x)) := by
      rw [abs_le]; constructor
      · have h1 := Real.log_le_log (div_pos hA_pos hB_pos) hAB_le
        rw [Real.log_div hA_pos.ne' hB_pos.ne', Real.log_pow, h2δ] at h1
        rw [Real.log_div hB_pos.ne' hA_pos.ne']; push_cast at h1; linarith
      · have h1 := Real.log_le_log (div_pos hB_pos hA_pos) hBA_le
        rw [Real.log_pow, h2δ] at h1; push_cast at h1; linarith
    linarith
  have him_bd : |(∫ σ in a..c, f σ).im| ≤ Real.pi := by
    rw [him_int, abs_le]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((a - β) / u),
        Real.arctan_lt_pi_div_two ((c - β) / u)],
      by linarith [Real.arctan_lt_pi_div_two ((a - β) / u),
        Real.neg_pi_div_two_lt_arctan ((c - β) / u)]⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre_bd him_bd)

/-- Uniform `O(x * log (2 * T') * log (log (3 * x)))` bound for the top horizontal contour integral
along `Im s = T'` at any zero-free height `T' ≥ 20`. -/
theorem exists_top_horiz_gonek_integral_le :
    ∃ C > 0, ∀ x : ℝ, 1 < x → ∀ T' : ℝ, 20 ≤ T' →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') →
        let c : ℝ := 1 + 1 / Real.log (3 * x)
        let a : ℝ := 1 - c
        ‖∫ σ in a..c, (-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)) *
            (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
          C * x * Real.log (2 * T') * Real.log (Real.log (3 * x)) := by
  obtain ⟨C₁, hC₁, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  set K_zero : ℝ := 24 * Real.exp 1 + (2 + Real.exp 1) * (12 * Real.log 2 + 1) + 12 * Real.pi
  set C_top : ℝ := 36 * Real.exp 1 * (C₁ + 1) + C₂ * K_zero
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C_top, by positivity, fun x hx T' hT' hno ↦ ?_⟩
  intro c a
  obtain ⟨ha_gt, _, _, _, hac, hca, hxc, _⟩ := gonek_abscissa_bounds hx
  have hx_pos : 0 < x := by linarith
  have hll : (1 / 12 : ℝ) ≤ Real.log (Real.log (3 * x)) := one_div_twelve_le_log_log_three_mul hx
  have hlogT : 1 ≤ Real.log (2 * T') := one_le_log_two_mul hT'
  have hlog_T2 : Real.log (|T'| + 2) ≤ Real.log (2 * T') := by
    rw [abs_of_pos (by linarith)]; exact Real.log_le_log (by linarith) (by linarith)
  set S : Finset ℂ := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (T' : ℂ) * I) 4
  let E : ℝ → ℂ := fun σ ↦
    -((logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I) +
        (((σ : ℂ) + (T' : ℂ) * I) - 1)⁻¹ -
        ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)) -
      (((σ : ℂ) + (T' : ℂ) * I) - 1)⁻¹)
  have hpoint : ∀ σ : ℝ,
      (-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)) *
          (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) =
        E σ * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) -
          ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)) := fun σ ↦ by
    have hsum : (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)) *
          (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) =
        ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ρ _ ↦ by ring
    dsimp only [E]; linear_combination -hsum
  have hs_props : ∀ σ ∈ Set.uIcc a c,
      ((σ : ℂ) + (T' : ℂ) * I) ∈ closedBall ((2 : ℂ) + (T' : ℂ) * I) 3 ∧
      ((σ : ℂ) + (T' : ℂ) * I) ≠ 1 ∧ riemannZeta ((σ : ℂ) + (T' : ℂ) * I) ≠ 0 := by
    intro σ hσ; rw [Set.uIcc_of_le hac.le] at hσ
    refine ⟨?_, fun h ↦ by have := congrArg Complex.im h; simp at this; linarith,
      fun h0 ↦ hno _ h0 (by simp [abs_of_pos (by linarith : (0 : ℝ) < T')])⟩
    rw [mem_closedBall, dist_eq_norm,
      show ((σ : ℂ) + (T' : ℂ) * I) - ((2 : ℂ) + (T' : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hρ_props : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ T' - ρ.im ≠ 0 := fun ρ hρ ↦ by
    obtain ⟨hball, hζ₁⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
    have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, riemannZeta₁_one] at hζ₁; exact one_ne_zero hζ₁
    have hζρ : riemannZeta ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁
    have him_ge : 16 ≤ ρ.im := by
      rw [mem_closedBall, dist_eq_norm] at hball
      have := (Complex.abs_im_le_norm (ρ - ((2 : ℂ) + (T' : ℂ) * I))).trans hball
      simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero] at this
      linarith [(abs_le.mp this).1]
    have hre0 : 0 < ρ.re := by
      by_contra hle; push Not at hle
      obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hζρ
      have := congrArg Complex.im hn; simp at this; linarith
    have hre1 : ρ.re < 1 := by
      by_contra hge; push Not at hge; exact riemannZeta_ne_zero_of_one_le_re hge hζρ
    exact ⟨hre0, hre1, fun h ↦
      hno ρ hζρ (by rw [abs_of_pos (by linarith : (0 : ℝ) < ρ.im)]; linarith)⟩
  have hcpow_cont : Continuous fun σ : ℝ ↦ (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) :=
    continuous_cpow_affine hx_pos (Complex.continuous_ofReal.add continuous_const)
  have hterm_int : ∀ ρ ∈ S, IntervalIntegrable (fun σ : ℝ ↦
      (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ))) volume a c := by
    intro ρ hρ; obtain ⟨_, _, hu⟩ := hρ_props ρ hρ
    exact (continuous_const.mul (hcpow_cont.div
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
      fun σ h ↦ hu (by simpa using congrArg Complex.im h))).intervalIntegrable _ _
  have hsum_ii : ∀ s : Finset ℂ,
      (∀ r ∈ s, IntervalIntegrable (fun σ : ℝ ↦ (RiemannZeta.zetaZeroOrder r : ℂ) *
        ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - r))) volume a c) →
      IntervalIntegrable (fun σ : ℝ ↦ ∑ r ∈ s, (RiemannZeta.zetaZeroOrder r : ℂ) *
        ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - r))) volume a c := by
    intro s hs; have h := IntervalIntegrable.sum s hs
    rwa [show (∑ r ∈ s, fun σ : ℝ ↦ (RiemannZeta.zetaZeroOrder r : ℂ) *
          ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - r))) =
        fun σ : ℝ ↦ ∑ r ∈ s, (RiemannZeta.zetaZeroOrder r : ℂ) *
          ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - r)) by
      funext σ; exact Finset.sum_apply σ s _] at h
  have hE_int : IntervalIntegrable (fun σ : ℝ ↦
      E σ * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)) volume a c := by
    have h1 : IntervalIntegrable (fun σ : ℝ ↦
        (-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)) *
          (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)) volume a c :=
      ContinuousOn.intervalIntegrable fun σ hσ ↦ by
        obtain ⟨_, hs1, hζs⟩ := hs_props σ hσ
        have hline : ContinuousAt (fun u : ℝ ↦ (u : ℂ) + (T' : ℂ) * I) σ :=
          (Complex.continuous_ofReal.add continuous_const).continuousAt
        have hld : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z) ((σ : ℂ) + (T' : ℂ) * I) :=
          (AnalyticAt.logDeriv (analyticOn_riemannZeta _ hs1) hζs).neg.continuousAt
        exact ((hld.comp (f := fun u : ℝ ↦ (u : ℂ) + (T' : ℂ) * I) hline).mul
          hcpow_cont.continuousAt).continuousWithinAt
    refine (h1.add (hsum_ii S hterm_int)).congr fun σ _ ↦ ?_
    have := hpoint σ; linear_combination this
  have hsplit_int :
      (∫ σ in a..c, (-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)) *
          (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)) =
        (∫ σ in a..c, E σ * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)) -
          ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ∫ σ in a..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) /
              (((σ : ℂ) + (T' : ℂ) * I) - ρ) := by
    have hsum_eq : (∫ σ in a..c, ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ))) =
        ∑ ρ ∈ S, ∫ σ in a..c, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          ((x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)) := by
      classical
      revert hterm_int
      refine Finset.induction_on S (fun _ ↦ by simp) fun ρ s hρs ih hti ↦ ?_
      have hti_s := fun r hr ↦ hti r (Finset.mem_insert_of_mem hr)
      simp_rw [Finset.sum_insert hρs]
      rw [intervalIntegral.integral_add (hti ρ (Finset.mem_insert_self ρ s)) (hsum_ii s hti_s),
        ih hti_s]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_sub hE_int (hsum_ii S hterm_int), hsum_eq]
    congr 1; exact Finset.sum_congr rfl fun ρ _ ↦ intervalIntegral.integral_const_mul _ _
  have hE_bd : ‖∫ σ in a..c, E σ * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
      36 * Real.exp 1 * (C₁ + 1) * x * Real.log (2 * T') * Real.log (Real.log (3 * x)) := by
    have hbd : ∀ σ ∈ Set.uIoc a c,
        ‖E σ * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
          (C₁ + 1) * Real.log (2 * T') * (Real.exp 1 * x) := by
      intro σ hσ; obtain ⟨hball, hs1, hζs⟩ := hs_props σ (Set.uIoc_subset_uIcc hσ)
      have h1 := hpf T' ((σ : ℂ) + (T' : ℂ) * I) hball hs1 hζs
      have hinv : ‖(((σ : ℂ) + (T' : ℂ) * I) - 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv]; refine inv_le_one_of_one_le₀ ?_
        have him := Complex.abs_im_le_norm (((σ : ℂ) + (T' : ℂ) * I) - 1)
        simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero, one_im, sub_zero] at him
        linarith [abs_of_pos (by linarith : (0 : ℝ) < T')]
      have hE_le : ‖E σ‖ ≤ (C₁ + 1) * Real.log (2 * T') := by
        dsimp only [E]; rw [norm_neg]; refine (norm_sub_le _ _).trans ?_; nlinarith
      have h2 : ‖(x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ Real.exp 1 * x := by
        rw [norm_cpow_add_mul_I hx_pos]; rw [Set.uIoc_of_le hac.le] at hσ
        exact (Real.rpow_le_rpow_of_exponent_le hx.le hσ.2).trans hxc
      rw [norm_mul]; exact mul_le_mul hE_le h2 (norm_nonneg _) (by positivity)
    have hstep := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [abs_of_pos (by linarith)] at hstep
    have hstep2 : ‖∫ σ in a..c, E σ * (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        3 * Real.exp 1 * (C₁ + 1) * x * Real.log (2 * T') := by
      have : (C₁ + 1) * Real.log (2 * T') * (Real.exp 1 * x) * (c - a) ≤
          (C₁ + 1) * Real.log (2 * T') * (Real.exp 1 * x) * 3 := by gcongr
      linarith
    have hpos : 0 ≤ 3 * Real.exp 1 * (C₁ + 1) * x * Real.log (2 * T') := by positivity
    nlinarith
  have hzero_bd : ∀ ρ ∈ S,
      ‖∫ σ in a..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)‖ ≤
        K_zero * x * Real.log (Real.log (3 * x)) := by
    intro ρ hρ; obtain ⟨hβ0, hβ1, hu⟩ := hρ_props ρ hρ
    set β : ℝ := ρ.re; set u : ℝ := T' - ρ.im
    have hden_eq : ∀ σ : ℝ, ((σ : ℂ) + (T' : ℂ) * I) - ρ = ((σ - β : ℝ) : ℂ) + (u : ℂ) * I :=
      fun σ ↦ by apply Complex.ext <;> simp [β, u]
    have hcpow_split : ∀ σ : ℝ,
        (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) =
          (x : ℂ) ^ ((T' : ℂ) * I) * (((x ^ σ - x ^ β : ℝ) : ℂ) + ((x ^ β : ℝ) : ℂ)) := fun σ ↦ by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
        ← Complex.ofReal_cpow hx_pos.le]
      push_cast; ring
    have hden_ne : ∀ σ : ℝ, (((σ - β : ℝ) : ℂ) + (u : ℂ) * I) ≠ 0 := fun σ h ↦
      hu (by simpa using congrArg Complex.im h)
    have hf1_int : IntervalIntegrable (fun σ : ℝ ↦
        ((x ^ σ - x ^ β : ℝ) : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)) volume a c :=
      ((Complex.continuous_ofReal.comp ((continuous_const.rpow continuous_id fun _ ↦
          Or.inl hx_pos.ne').sub continuous_const)).div
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).add continuous_const)
        hden_ne).intervalIntegrable _ _
    have hf2_int : IntervalIntegrable (fun σ : ℝ ↦
        (1 : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)) volume a c :=
      (continuous_const.div
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).add continuous_const)
        hden_ne).intervalIntegrable _ _
    have hrew : (∫ σ in a..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) /
          (((σ : ℂ) + (T' : ℂ) * I) - ρ)) =
        (x : ℂ) ^ ((T' : ℂ) * I) *
          ((∫ σ in a..c, ((x ^ σ - x ^ β : ℝ) : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)) +
            ((x ^ β : ℝ) : ℂ) *
              ∫ σ in a..c, (1 : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)) := by
      have hpt : ∀ σ : ℝ, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ) =
          (x : ℂ) ^ ((T' : ℂ) * I) *
            (((x ^ σ - x ^ β : ℝ) : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I) +
              ((x ^ β : ℝ) : ℂ) * ((1 : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I))) := fun σ ↦ by
        rw [hden_eq, hcpow_split]; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hf1_int (hf2_int.const_mul _),
        intervalIntegral.integral_const_mul]
    rw [hrew, norm_mul, show ‖(x : ℂ) ^ ((T' : ℂ) * I)‖ = 1 by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp, one_mul]
    have h1 := norm_integral_cpow_sub_rpow_div_le hx hβ0 hβ1 hu
    have h2 := norm_integral_inv_sub_add_I_le hx hβ0 hβ1 hu
    have hxb : ‖((x ^ β : ℝ) : ℂ)‖ ≤ x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos β)]
      exact (Real.rpow_le_rpow_of_exponent_le hx.le hβ1.le).trans_eq (Real.rpow_one x)
    have hlog2δ : Real.log (2 * Real.log (3 * x)) ≤
        (12 * Real.log 2 + 1) * Real.log (Real.log (3 * x)) := by
      rw [Real.log_mul two_ne_zero (by linarith [one_lt_log_three_mul hx])]; nlinarith
    have h2' : ‖((x ^ β : ℝ) : ℂ) *
        ∫ σ in a..c, (1 : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
        ((12 * Real.log 2 + 1) + 12 * Real.pi) * x * Real.log (Real.log (3 * x)) := by
      rw [norm_mul]
      calc ‖((x ^ β : ℝ) : ℂ)‖ * ‖∫ σ in a..c, (1 : ℂ) / (((σ - β : ℝ) : ℂ) + (u : ℂ) * I)‖
          ≤ x * (Real.log (2 * Real.log (3 * x)) + Real.pi) :=
              mul_le_mul hxb h2 (norm_nonneg _) hx_pos.le
        _ ≤ x * ((12 * Real.log 2 + 1) * Real.log (Real.log (3 * x)) +
              12 * Real.pi * Real.log (Real.log (3 * x))) := by gcongr; nlinarith [Real.pi_pos]
        _ = ((12 * Real.log 2 + 1) + 12 * Real.pi) * x * Real.log (Real.log (3 * x)) := by ring
    refine (norm_add_le _ _).trans ?_; dsimp only [K_zero]; nlinarith [Real.exp_pos 1]
  have hsum_bd : ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        ∫ σ in a..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)‖ ≤
      C₂ * K_zero * x * Real.log (2 * T') * Real.log (Real.log (3 * x)) := by
    calc ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ∫ σ in a..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)‖
        ≤ ∑ ρ ∈ S, ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) *
            ∫ σ in a..c, (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I) / (((σ : ℂ) + (T' : ℂ) * I) - ρ)‖ :=
              norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            (K_zero * x * Real.log (Real.log (3 * x))) :=
            Finset.sum_le_sum fun ρ hρ ↦ by
              rw [norm_mul, Complex.norm_natCast]
              exact mul_le_mul_of_nonneg_left (hzero_bd ρ hρ) (Nat.cast_nonneg _)
      _ = ((∑ ρ ∈ S, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) *
            (K_zero * x * Real.log (Real.log (3 * x))) := by rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ (C₂ * Real.log (|T'| + 2)) * (K_zero * x * Real.log (Real.log (3 * x))) := by
            gcongr; exact hcnt T'
      _ ≤ (C₂ * Real.log (2 * T')) * (K_zero * x * Real.log (Real.log (3 * x))) := by gcongr
      _ = C₂ * K_zero * x * Real.log (2 * T') * Real.log (Real.log (3 * x)) := by ring
  rw [hsplit_int]; refine (norm_sub_le _ _).trans ?_; dsimp only [C_top]; linarith

/-! ## Section 5: Left Vertical Line Bound via Functional Equation and Digamma Estimates -/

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

private noncomputable def digammaComb (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (Complex.digamma (w / 2) + Complex.digamma ((1 - w) / 2)) - (Real.log Real.pi : ℂ)

private noncomputable def M_dig : ℝ :=
  (1 + 4 / (1 - Real.cos (Real.pi / 6)) ^ 2) / (7 / 8) + Real.log (16 / 7) + Real.pi +
    |Real.log Real.pi|

private lemma M_dig_pos : 0 < M_dig := by
  dsimp only [M_dig]
  have h1 : 0 ≤ (1 + 4 / (1 - Real.cos (Real.pi / 6)) ^ 2) / (7 / 8) := by positivity
  have h2 : 0 ≤ Real.log (16 / 7) := Real.log_nonneg (by norm_num)
  linarith [Real.pi_pos, abs_nonneg (Real.log Real.pi)]

private lemma analyticOnNhd_digammaComb : AnalyticOnNhd ℂ digammaComb {w : ℂ | 0 < w.im} := by
  have hdig : AnalyticOnNhd ℂ Complex.digamma Complex.slitPlane := by
    have hlg : AnalyticOnNhd ℂ TauCeti.logGamma Complex.slitPlane :=
      TauCeti.differentiableOn_logGamma.analyticOnNhd Complex.isOpen_slitPlane
    intro z hz
    have heq : Complex.digamma =ᶠ[𝓝 z] deriv TauCeti.logGamma := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with u hu
      exact (TauCeti.deriv_logGamma hu).symm
    exact (hlg.deriv z hz).congr heq.symm
  intro w (hw : 0 < w.im)
  have h1 : w / 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  have h2 : (1 - w) / 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  have ha1 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.digamma (z / 2)) w :=
    (hdig (w / 2) h1).comp (f := fun z : ℂ ↦ z / 2) (analyticAt_id.div_const (c := (2 : ℂ)))
  have ha2 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.digamma ((1 - z) / 2)) w :=
    (hdig ((1 - w) / 2) h2).comp (f := fun z : ℂ ↦ (1 - z) / 2)
      ((analyticAt_const.sub analyticAt_id).div_const (c := (2 : ℂ)))
  exact (analyticAt_const.mul (ha1.add ha2)).sub analyticAt_const

private lemma abs_arg_le_five_pi_div_six_of_re_ge {z : ℂ} (hz : z ≠ 0)
    (hre : -(3 / 4 : ℝ) * ‖z‖ ≤ z.re) : |z.arg| ≤ Real.pi - Real.pi / 6 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcos_eq : z.re = ‖z‖ * Real.cos |z.arg| := by rw [Real.cos_abs, Complex.norm_mul_cos_arg]
  have hsqrt : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hcos_val : Real.cos (Real.pi - Real.pi / 6) ≤ -(3 / 4 : ℝ) := by
    rw [Real.cos_pi_sub, Real.cos_pi_div_six]; linarith
  have hcos_le : Real.cos (Real.pi - Real.pi / 6) ≤ Real.cos |z.arg| :=
    le_of_mul_le_mul_left (by rw [← hcos_eq]; nlinarith) hpos
  by_contra! hlt
  linarith [Real.strictAntiOn_cos
    (show Real.pi - Real.pi / 6 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hlt]

private lemma norm_digamma_sub_ofReal_log_le {z : ℂ} {t : ℝ} (ht : 2 ≤ t)
    (hlo : (7 / 16 : ℝ) * t ≤ ‖z‖) (hhi : ‖z‖ ≤ (16 / 7 : ℝ) * t)
    (hre : -(3 / 4 : ℝ) * ‖z‖ ≤ z.re) :
    ‖Complex.digamma z - (Real.log t : ℂ)‖ ≤
      (1 + 4 / (1 - Real.cos (Real.pi / 6)) ^ 2) / (7 / 8) + Real.log (16 / 7) + Real.pi := by
  have hz_pos : (7 / 8 : ℝ) ≤ ‖z‖ := by linarith
  have harg : |z.arg| ≤ Real.pi - Real.pi / 6 :=
    abs_arg_le_five_pi_div_six_of_re_ge (norm_pos_iff.mp (by linarith)) hre
  have hdig : ‖Complex.digamma z - Complex.log z‖ ≤
      (1 + 4 / (1 - Real.cos (Real.pi / 6)) ^ 2) / (7 / 8) :=
    (Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 6)
      (by positivity) (by linarith [Real.pi_pos]) harg).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hz_pos)
  have hlog : ‖Complex.log z - (Real.log t : ℂ)‖ ≤ Real.log (16 / 7) + Real.pi := by
    have hlog_lo : Real.log t - Real.log (16 / 7) ≤ Real.log ‖z‖ := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith [show t / (16 / 7) = 7 / 16 * t by ring])
    have hlog_hi : Real.log ‖z‖ ≤ Real.log t + Real.log (16 / 7) := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      exact Real.log_le_log (by linarith) (by linarith)
    rw [show Complex.log z - (Real.log t : ℂ) =
        ((Real.log ‖z‖ - Real.log t : ℝ) : ℂ) + (z.arg : ℂ) * I by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) (Complex.abs_arg_le_pi z)
  rw [show Complex.digamma z - (Real.log t : ℂ) =
      (Complex.digamma z - Complex.log z) + (Complex.log z - (Real.log t : ℂ)) by ring]
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_digammaComb_sub_log_le {a t : ℝ} (ha_gt : -1 < a) (ha_neg : a < 0)
    (ht : 2 ≤ t) {w : ℂ} (hw : w ∈ closedBall ((a : ℂ) + (t : ℂ) * I) (t / 8)) :
    ‖digammaComb w - (Real.log t : ℂ)‖ ≤ M_dig := by
  rw [mem_closedBall, dist_eq_norm] at hw
  obtain ⟨hre_lo, hre_hi⟩ := abs_le.mp (by
    simpa using (Complex.abs_re_le_norm (w - ((a : ℂ) + (t : ℂ) * I))).trans hw)
  obtain ⟨him_lo, him_hi⟩ := abs_le.mp (by
    simpa using (Complex.abs_im_le_norm (w - ((a : ℂ) + (t : ℂ) * I))).trans hw)
  set z₁ : ℂ := w / 2; set z₂ : ℂ := (1 - w) / 2
  have hz₁_im : (7 / 16 : ℝ) * t ≤ z₁.im ∧ z₁.im ≤ (9 / 16 : ℝ) * t := by
    simp only [z₁, div_ofNat_im]; constructor <;> linarith
  have hz₁_re : -(5 / 16 : ℝ) * t ≤ z₁.re ∧ z₁.re ≤ (1 / 16 : ℝ) * t := by
    simp only [z₁, div_ofNat_re]; constructor <;> linarith
  have hz₁_lo : (7 / 16 : ℝ) * t ≤ ‖z₁‖ := by
    have := Complex.abs_im_le_norm z₁; rw [abs_of_pos (by linarith)] at this; linarith
  have hz₁_hi : ‖z₁‖ ≤ (16 / 7 : ℝ) * t := by
    have h1 : |z₁.re| ≤ (5 / 16 : ℝ) * t := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |z₁.im| ≤ (9 / 16 : ℝ) * t := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z₁]
  have hz₂_im : -(9 / 16 : ℝ) * t ≤ z₂.im ∧ z₂.im ≤ -(7 / 16 : ℝ) * t := by
    simp only [z₂, div_ofNat_im, sub_im, one_im, zero_sub]; constructor <;> linarith
  have hz₂_re : -(1 / 16 : ℝ) * t ≤ z₂.re ∧ z₂.re ≤ (9 / 16 : ℝ) * t := by
    simp only [z₂, div_ofNat_re, sub_re, one_re]; constructor <;> linarith
  have hz₂_lo : (7 / 16 : ℝ) * t ≤ ‖z₂‖ := by
    have := Complex.abs_im_le_norm z₂; rw [abs_of_neg (by linarith)] at this; linarith
  have hz₂_hi : ‖z₂‖ ≤ (16 / 7 : ℝ) * t := by
    have h1 : |z₂.re| ≤ (9 / 16 : ℝ) * t := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |z₂.im| ≤ (9 / 16 : ℝ) * t := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z₂]
  have h1 := norm_digamma_sub_ofReal_log_le ht hz₁_lo hz₁_hi (by linarith)
  have h2 := norm_digamma_sub_ofReal_log_le ht hz₂_lo hz₂_hi (by linarith)
  rw [show digammaComb w - (Real.log t : ℂ) =
      (1 / 2 : ℂ) * ((Complex.digamma z₁ - (Real.log t : ℂ)) +
        (Complex.digamma z₂ - (Real.log t : ℂ))) - (Real.log Real.pi : ℂ) by
    dsimp only [digammaComb, z₁, z₂]; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  dsimp only [M_dig]
  linarith [norm_add_le (Complex.digamma z₁ - (Real.log t : ℂ))
    (Complex.digamma z₂ - (Real.log t : ℂ))]

private lemma norm_deriv_digammaComb_le {a t : ℝ} (ha_gt : -1 < a) (ha_neg : a < 0) (ht : 2 ≤ t) :
    ‖deriv digammaComb ((a : ℂ) + (t : ℂ) * I)‖ ≤ 8 * M_dig / t := by
  set c₀ : ℂ := (a : ℂ) + (t : ℂ) * I; set R : ℝ := t / 8
  let f : ℂ → ℂ := fun w ↦ digammaComb w - (Real.log t : ℂ)
  have hsub : closedBall c₀ R ⊆ {w : ℂ | 0 < w.im} := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    have := (Complex.abs_im_le_norm (w - c₀)).trans hw
    simp only [c₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
      zero_add, add_zero] at this
    dsimp only [R] at this; change 0 < w.im; linarith [(abs_le.mp this).1, ht]
  have hf_diff : DiffContOnCl ℂ f (ball c₀ R) := by
    have han : AnalyticOnNhd ℂ f (closedBall c₀ R) := fun w hw ↦
      (analyticOnNhd_digammaComb w (hsub hw)).sub analyticAt_const
    exact ⟨fun w hw ↦ (han w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt,
      han.continuousOn.mono closure_ball_subset_closedBall⟩
  have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hf_diff fun w hw ↦
    norm_digammaComb_sub_log_le ha_gt ha_neg ht (sphere_subset_closedBall hw)
  rw [show deriv f c₀ = deriv digammaComb c₀ from deriv_sub_const _] at hbd
  simpa only [R, div_div_eq_mul_div, mul_comm M_dig 8] using hbd

private lemma norm_left_line_dirichlet_integral_le :
    ∃ C > 0, ∀ x : ℝ, 1 < x → ∀ t₀ T' : ℝ, 2 ≤ t₀ → t₀ ≤ 3 → 20 ≤ T' →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      let a : ℝ := 1 - c
      ‖∫ t in t₀..T', logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
          (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.log (3 * x) := by
  obtain ⟨C_pole, hC_pole⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(2 / Real.log 2) * (1 + |C_pole|), by positivity, fun x hx t₀ T' _ _ hT' ↦ ?_⟩
  intro c a
  obtain ⟨_, _, hc_gt, _, _, _, _, hxa⟩ := gonek_abscissa_bounds hx
  have hx_pos : 0 < x := by linarith
  have hlog3x : 1 < Real.log (3 * x) := one_lt_log_three_mul hx
  have hle : t₀ ≤ T' := by linarith
  let f : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term (fun k ↦ (Λ k : ℂ)) ((c : ℂ) - (t : ℂ) * I) n *
      (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)
  have hpt : ∀ t : ℝ, logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
      (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) = -(∑' n : ℕ, f n t) := fun t ↦ by
    have hre : 1 < ((c : ℂ) - (t : ℂ) * I).re := by
      rw [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, sub_zero]
      exact hc_gt
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    have hld : logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) =
        -LSeries (fun k ↦ (Λ k : ℂ)) ((c : ℂ) - (t : ℂ) * I) := by rw [hL, logDeriv_apply]; ring
    rw [hld, neg_mul, LSeries, ← tsum_mul_right]
  have hsumm_c : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := by
    have hLs := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ))
      (by rw [Complex.ofReal_re]; exact hc_gt)
    refine hLs.norm.congr fun n ↦ ?_; rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp [hn, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hf_norm : ∀ n : ℕ, ∀ t : ℝ, ‖f n t‖ = x ^ a * ((Λ n : ℝ) / (n : ℝ) ^ c) := fun n t ↦ by
    dsimp only [f]; rw [norm_mul, LSeries.norm_term_eq, norm_cpow_add_mul_I hx_pos]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, sub_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_self, sub_zero]; ring
  have hf_cont : ∀ n : ℕ, Continuous (f n) := fun n ↦ by
    have hcpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) :=
      continuous_cpow_affine hx_pos (g := fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * I)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    dsimp only [f, LSeries.term]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte, zero_mul]; exact continuous_const
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hncpow : Continuous fun t : ℝ ↦ (n : ℂ) ^ ((c : ℂ) - (t : ℂ) * I) := by
        simpa only [Complex.ofReal_natCast] using
          continuous_cpow_affine hn_pos (g := fun t : ℝ ↦ (c : ℂ) - (t : ℂ) * I)
            (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))
      exact (continuous_const.div hncpow fun t ↦ by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
        exact Complex.exp_ne_zero _).mul hcpow
  have htsum_enorm : (∑' n : ℕ, ∫⁻ t in Set.Ioc t₀ T', ‖f n t‖ₑ) ≠ ⊤ := by
    have hterm_lint : ∀ n : ℕ, ∫⁻ t in Set.Ioc t₀ T', ‖f n t‖ₑ =
        ENNReal.ofReal ((T' - t₀) * (x ^ a * ((Λ n : ℝ) / (n : ℝ) ^ c))) := fun n ↦ by
      have hconst : ∀ t : ℝ, ‖f n t‖ₑ = ENNReal.ofReal (x ^ a * ((Λ n : ℝ) / (n : ℝ) ^ c)) :=
        fun t ↦ by rw [← ofReal_norm, hf_norm]
      simp_rw [hconst, MeasureTheory.setLIntegral_const, Real.volume_Ioc]
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
      have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity)
      ((hsumm_c.mul_left _).mul_left _)]
    exact ENNReal.ofReal_ne_top
  have hcomm : (∫ t in t₀..T', ∑' n : ℕ, f n t) = ∑' n : ℕ, ∫ t in t₀..T', f n t := by
    simp_rw [intervalIntegral.integral_of_le hle]
    exact MeasureTheory.integral_tsum (fun n ↦ (hf_cont n).aestronglyMeasurable) htsum_enorm
  have hterm_bd : ∀ n : ℕ, ‖∫ t in t₀..T', f n t‖ ≤
      (2 / Real.log 2) * ((Λ n : ℝ) / (n : ℝ) ^ c) := fun n ↦ by
    rcases lt_or_ge n 2 with hn2 | hn2
    · have hzero : ∀ t : ℝ, f n t = 0 := fun t ↦ by
        dsimp only [f, LSeries.term]
        interval_cases n <;> simp [ArithmeticFunction.vonMangoldt_apply_one]
      simp_rw [hzero, intervalIntegral.integral_zero, norm_zero]
      have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hxn_gt2 : 2 < x * (n : ℝ) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
      set α : ℝ := Real.log (x * (n : ℝ))
      have hα_gt : Real.log 2 < α := Real.log_lt_log (by norm_num) hxn_gt2
      have hα_pos : 0 < α := hlog2.trans hα_gt
      have hf_eq : ∀ t : ℝ, f n t = ((x ^ a * ((Λ n : ℝ) / (n : ℝ) ^ c) : ℝ) : ℂ) *
            Complex.exp ((α : ℂ) * I * (t : ℂ)) := fun t ↦ by
        dsimp only [f, LSeries.term]; simp only [hn0, ↓reduceIte]
        have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
        have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
        have h1 : (n : ℂ) ^ ((c : ℂ) - (t : ℂ) * I) =
            (((n : ℝ) ^ c : ℝ) : ℂ) * Complex.exp (-((Real.log (n : ℝ) : ℂ) * I * (t : ℂ))) := by
          rw [← Complex.ofReal_natCast, sub_eq_add_neg, Complex.cpow_add _ _ hn_ne,
            ← Complex.ofReal_cpow hn_pos.le, Complex.cpow_def_of_ne_zero hn_ne,
            ← Complex.ofReal_log hn_pos.le]; congr 2; ring
        have h2 : (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) =
            ((x ^ a : ℝ) : ℂ) * Complex.exp ((Real.log x : ℂ) * I * (t : ℂ)) := by
          rw [Complex.cpow_add _ _ hx_ne, ← Complex.ofReal_cpow hx_pos.le,
            Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx_pos.le]; congr 2; ring
        have hα_eq : (α : ℂ) = (Real.log x : ℂ) + (Real.log (n : ℝ) : ℂ) := by
          dsimp only [α]; rw [Real.log_mul hx_pos.ne' hn_pos.ne']; push_cast; rfl
        have hmul_exp : Complex.exp ((α : ℂ) * I * (t : ℂ)) =
            Complex.exp ((Real.log (n : ℝ) : ℂ) * I * (t : ℂ)) *
              Complex.exp ((Real.log x : ℂ) * I * (t : ℂ)) := by
          rw [hα_eq, ← Complex.exp_add]; congr 1; ring
        rw [h1, h2, hmul_exp, div_mul_eq_div_div, div_eq_mul_inv, ← Complex.exp_neg, neg_neg]
        push_cast; ring
      simp_rw [hf_eq, intervalIntegral.integral_const_mul]
      have hαI_ne : (α : ℂ) * I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne') Complex.I_ne_zero
      have hosc : (∫ t in t₀..T', Complex.exp ((α : ℂ) * I * (t : ℂ))) =
          (Complex.exp ((α : ℂ) * I * (T' : ℂ)) - Complex.exp ((α : ℂ) * I * (t₀ : ℂ))) /
            ((α : ℂ) * I) := by
        have hd : ∀ t ∈ Set.uIcc t₀ T',
            HasDerivAt (fun y : ℝ ↦ Complex.exp ((α : ℂ) * I * (y : ℂ)) / ((α : ℂ) * I))
              (Complex.exp ((α : ℂ) * I * (t : ℂ))) t := fun t _ ↦ by
          have h1 : HasDerivAt (fun y : ℝ ↦ (α : ℂ) * I * (y : ℂ)) ((α : ℂ) * I) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((α : ℂ) * I)
          exact (h1.cexp.div_const ((α : ℂ) * I)).congr_deriv (mul_div_cancel_right₀ _ hαI_ne)
        have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((α : ℂ) * I * (t : ℂ)))
            volume t₀ T' := (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_div]
      have hosc_norm : ‖∫ t in t₀..T', Complex.exp ((α : ℂ) * I * (t : ℂ))‖ ≤ 2 / Real.log 2 := by
        rw [hosc, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos,
          Complex.norm_I, mul_one]
        have h1 : ‖Complex.exp ((α : ℂ) * I * (T' : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
        have h2 : ‖Complex.exp ((α : ℂ) * I * (t₀ : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
        calc ‖Complex.exp ((α : ℂ) * I * (T' : ℂ)) - Complex.exp ((α : ℂ) * I * (t₀ : ℂ))‖ / α
            ≤ (1 + 1) / α := div_le_div_of_nonneg_right
                ((norm_sub_le _ _).trans (by linarith)) hα_pos.le
          _ = 2 / α := by ring
          _ ≤ 2 / Real.log 2 := div_le_div_of_nonneg_left (by norm_num) hlog2 hα_gt.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le a)
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le c)))]
      calc x ^ a * ((Λ n : ℝ) / (n : ℝ) ^ c) *
            ‖∫ t in t₀..T', Complex.exp ((α : ℂ) * I * (t : ℂ))‖
          ≤ 1 * ((Λ n : ℝ) / (n : ℝ) ^ c) * (2 / Real.log 2) := by
            have := ArithmeticFunction.vonMangoldt_nonneg (n := n); gcongr
        _ = (2 / Real.log 2) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by ring
  have hsum_val : (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c) ≤ (1 + |C_pole|) * Real.log (3 * x) := by
    have hcast_eq : (((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c : ℝ) : ℂ)) =
        -logDeriv riemannZeta (c : ℂ) := by
      have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (s := (c : ℂ)) (by rw [Complex.ofReal_re]; exact hc_gt)
      rw [logDeriv_apply, ← neg_div, ← hL, LSeries, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_; dsimp only [LSeries.term]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ArithmeticFunction.map_zero]
      · simp only [hn, ↓reduceIte]
        rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hnn : 0 ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := tsum_nonneg fun n ↦
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) c)
    rw [show ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c = ‖-logDeriv riemannZeta (c : ℂ)‖ by
      rw [← hcast_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]]
    set η : ℝ := 1 / Real.log (3 * x)
    have hη_pos : 0 < η := by positivity
    have hp := hC_pole η hη_pos ((div_le_one (by linarith)).mpr hlog3x.le)
    rw [show (c : ℂ) = 1 + (η : ℂ) by dsimp only [c, η]; push_cast; rfl]
    have htri := norm_add_le (-logDeriv riemannZeta (1 + (η : ℂ)) - (η : ℂ)⁻¹) (η : ℂ)⁻¹
    rw [sub_add_cancel, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos] at htri
    have hinv_η : η⁻¹ = Real.log (3 * x) := by dsimp only [η]; rw [one_div, inv_inv]
    nlinarith [le_abs_self C_pole, abs_nonneg C_pole]
  have hsumm_rhs : Summable fun n : ℕ ↦ (2 / Real.log 2) * ((Λ n : ℝ) / (n : ℝ) ^ c) :=
    hsumm_c.mul_left _
  have hsumm_int : Summable fun n : ℕ ↦ ‖∫ t in t₀..T', f n t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hsumm_rhs
  simp_rw [hpt]; rw [intervalIntegral.integral_neg, norm_neg, hcomm]
  calc ‖∑' n : ℕ, ∫ t in t₀..T', f n t‖
      ≤ ∑' n : ℕ, ‖∫ t in t₀..T', f n t‖ := norm_tsum_le_tsum_norm hsumm_int
    _ ≤ ∑' n : ℕ, (2 / Real.log 2) * ((Λ n : ℝ) / (n : ℝ) ^ c) :=
          hsumm_int.tsum_le_tsum hterm_bd hsumm_rhs
    _ = (2 / Real.log 2) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := tsum_mul_left
    _ ≤ (2 / Real.log 2) * ((1 + |C_pole|) * Real.log (3 * x)) := by gcongr
    _ = (2 / Real.log 2) * (1 + |C_pole|) * Real.log (3 * x) := by ring

private lemma norm_left_line_digamma_integral_le {x t₀ T' : ℝ} (hx : 1 < x) (ht₀_lo : 2 ≤ t₀)
    (ht₀_hi : t₀ ≤ 3) (hT' : 20 ≤ T') :
    let c : ℝ := 1 + 1 / Real.log (3 * x)
    let a : ℝ := 1 - c
    ‖∫ t in t₀..T', digammaComb ((a : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)‖ ≤
      (2 + 10 * M_dig) * Real.log (2 * T') * min T' (1 / Real.log x) := by
  intro c a
  obtain ⟨ha_gt, ha_neg, _, _, _, _, _, hxa⟩ := gonek_abscissa_bounds hx
  have hx_pos : 0 < x := by linarith
  have hle : t₀ ≤ T' := by linarith
  have hlogT : 1 ≤ Real.log (2 * T') := one_le_log_two_mul hT'
  have hM_pos : 0 < M_dig := M_dig_pos
  have hrew : (∫ t in t₀..T', digammaComb ((a : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)) =
      ((x ^ a : ℝ) : ℂ) *
        ∫ t in t₀..T', digammaComb ((a : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((t : ℂ) * I) := by
    have hfun : (fun t : ℝ ↦ digammaComb ((a : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ ((x ^ a : ℝ) : ℂ) *
          (digammaComb ((a : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((t : ℂ) * I)) := by
      funext t; rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
        ← Complex.ofReal_cpow hx_pos.le]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos a)]
  have hdig_bd : ∀ t : ℝ, 2 ≤ t → t ≤ T' →
      ‖digammaComb ((a : ℂ) + (t : ℂ) * I)‖ ≤ (1 + M_dig) * Real.log (2 * T') := fun t ht htT ↦ by
    have h1 := norm_digammaComb_sub_log_le ha_gt ha_neg ht (mem_closedBall_self (by positivity))
    have hlogt : Real.log t ≤ Real.log (2 * T') := Real.log_le_log (by linarith) (by linarith)
    have htri := norm_add_le (digammaComb ((a : ℂ) + (t : ℂ) * I) - (Real.log t : ℂ))
      (Real.log t : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith))] at htri
    nlinarith
  have hunit : ∀ t : ℝ, ‖(x : ℂ) ^ ((t : ℂ) * I)‖ = 1 := fun t ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
  suffices hboth : ‖∫ t in t₀..T', digammaComb ((a : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((t : ℂ) * I)‖ ≤
      (2 + 10 * M_dig) * Real.log (2 * T') * min T' (1 / Real.log x) by
    calc x ^ a * ‖∫ t in t₀..T', digammaComb ((a : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((t : ℂ) * I)‖
        ≤ 1 * ((2 + 10 * M_dig) * Real.log (2 * T') * min T' (1 / Real.log x)) :=
          mul_le_mul hxa hboth (norm_nonneg _) zero_le_one
      _ = (2 + 10 * M_dig) * Real.log (2 * T') * min T' (1 / Real.log x) := one_mul _
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have hbd : ∀ t ∈ Set.uIoc t₀ T',
        ‖digammaComb ((a : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((t : ℂ) * I)‖ ≤
          (1 + M_dig) * Real.log (2 * T') := fun t ht ↦ by
      rw [Set.uIoc_of_le hle] at ht; rw [norm_mul, hunit, mul_one]
      exact hdig_bd t (by linarith [ht.1, ht₀_lo]) ht.2
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [abs_of_pos (by linarith)] at h1
    calc ‖∫ t in t₀..T', digammaComb ((a : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((t : ℂ) * I)‖
        ≤ (1 + M_dig) * Real.log (2 * T') * (T' - t₀) := h1
      _ ≤ (2 + 10 * M_dig) * Real.log (2 * T') * T' := by gcongr <;> linarith
  · have hlogx_pos : 0 < Real.log x := Real.log_pos hx
    set κ : ℂ := (Real.log x : ℂ) * I
    have hκ_ne : κ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hlogx_pos.ne') Complex.I_ne_zero
    let u : ℝ → ℂ := fun t ↦ digammaComb ((a : ℂ) + (t : ℂ) * I)
    let u' : ℝ → ℂ := fun t ↦ deriv digammaComb ((a : ℂ) + (t : ℂ) * I) * I
    let v : ℝ → ℂ := fun t ↦ (x : ℂ) ^ ((t : ℂ) * I) / κ
    let v' : ℝ → ℂ := fun t ↦ (x : ℂ) ^ ((t : ℂ) * I)
    have hline_deriv : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * I) I t := fun t ↦ by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I |>.const_add (a : ℂ)
    have hu_deriv : ∀ t ∈ Set.uIcc t₀ T', HasDerivAt u (u' t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hle] at ht
      have hda : DifferentiableAt ℂ digammaComb ((a : ℂ) + (t : ℂ) * I) :=
        (analyticOnNhd_digammaComb _ (by simp; linarith [ht.1, ht₀_lo])).differentiableAt
      exact hda.hasDerivAt.comp t (hline_deriv t)
    have hv_fun : (fun y : ℝ ↦ (x : ℂ) ^ ((y : ℂ) * I)) =
        fun y : ℝ ↦ Complex.exp (κ * (y : ℂ)) := by
      funext y; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
        ← Complex.ofReal_log hx_pos.le]; dsimp only [κ]; congr 1; ring
    have hv_deriv : ∀ t ∈ Set.uIcc t₀ T', HasDerivAt v (v' t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ κ * (y : ℂ)) κ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul κ
      have h2 : HasDerivAt (fun y : ℝ ↦ (x : ℂ) ^ ((y : ℂ) * I))
          ((x : ℂ) ^ ((t : ℂ) * I) * κ) t := by
        rw [hv_fun, congrFun hv_fun t]; exact h1.cexp
      exact (h2.div_const κ).congr_deriv (mul_div_cancel_right₀ _ hκ_ne)
    have hu'_int : IntervalIntegrable u' volume t₀ T' :=
      ContinuousOn.intervalIntegrable fun t ht ↦ by
        rw [Set.uIcc_of_le hle] at ht
        have hcont_d : ContinuousAt (deriv digammaComb) ((a : ℂ) + (t : ℂ) * I) :=
          (analyticOnNhd_digammaComb.deriv _ (by simp; linarith [ht.1, ht₀_lo])).continuousAt
        have hline : ContinuousAt (fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * I) t :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        exact ((hcont_d.comp (f := fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * I) hline).mul
          continuousAt_const).continuousWithinAt
    have hv'_int : IntervalIntegrable v' volume t₀ T' := by
      change IntervalIntegrable (fun y : ℝ ↦ (x : ℂ) ^ ((y : ℂ) * I)) volume t₀ T'
      rw [hv_fun]
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
    have hv_norm : ∀ t : ℝ, ‖v t‖ = 1 / Real.log x := fun t ↦ by
      dsimp only [v, κ]
      rw [norm_div, hunit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx_pos,
        Complex.norm_I, mul_one]
    have hrem : ‖∫ t in t₀..T', u' t * v t‖ ≤
        8 * M_dig * Real.log (2 * T') * (1 / Real.log x) := by
      have hle_pt : ∀ᵐ t ∂volume, t ∈ Set.Ioc t₀ T' →
          ‖u' t * v t‖ ≤ (8 * M_dig / Real.log x) * t⁻¹ :=
        Filter.Eventually.of_forall fun t ht ↦ by
          rw [norm_mul, hv_norm]; dsimp only [u']; rw [norm_mul, Complex.norm_I, mul_one]
          have hd := norm_deriv_digammaComb_le ha_gt ha_neg (t := t) (by linarith [ht.1, ht₀_lo])
          calc ‖deriv digammaComb ((a : ℂ) + (t : ℂ) * I)‖ * (1 / Real.log x)
              ≤ (8 * M_dig / t) * (1 / Real.log x) := by gcongr
            _ = (8 * M_dig / Real.log x) * t⁻¹ := by ring
      have hint_g : IntervalIntegrable (fun t : ℝ ↦ (8 * M_dig / Real.log x) * t⁻¹)
          volume t₀ T' :=
        ContinuousOn.intervalIntegrable fun t ht ↦ by
          rw [Set.uIcc_of_le hle] at ht
          exact (continuousAt_const.mul
            (continuousAt_id.inv₀ (by dsimp; linarith [ht.1, ht₀_lo]))).continuousWithinAt
      have hftc : (∫ t in t₀..T', (8 * M_dig / Real.log x) * t⁻¹) =
          (8 * M_dig / Real.log x) * (Real.log T' - Real.log t₀) := by
        have hd : ∀ t ∈ Set.uIcc t₀ T',
            HasDerivAt (fun y : ℝ ↦ (8 * M_dig / Real.log x) * Real.log y)
              ((8 * M_dig / Real.log x) * t⁻¹) t := fun t ht ↦ by
          rw [Set.uIcc_of_le hle] at ht
          exact (Real.hasDerivAt_log (by linarith [ht.1, ht₀_lo])).const_mul _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_g, ← mul_sub]
      refine (intervalIntegral.norm_integral_le_of_norm_le hle hle_pt hint_g).trans ?_
      rw [hftc]
      have hlog_diff : Real.log T' - Real.log t₀ ≤ Real.log (2 * T') := by
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ t₀),
          Real.log_le_log (by linarith : (0 : ℝ) < T') (by linarith : T' ≤ 2 * T')]
      calc (8 * M_dig / Real.log x) * (Real.log T' - Real.log t₀)
          ≤ (8 * M_dig / Real.log x) * Real.log (2 * T') :=
            mul_le_mul_of_nonneg_left hlog_diff (by positivity)
        _ = 8 * M_dig * Real.log (2 * T') * (1 / Real.log x) := by ring
    have hterm_T : ‖u T' * v T'‖ ≤ (1 + M_dig) * Real.log (2 * T') * (1 / Real.log x) := by
      rw [norm_mul, hv_norm]
      exact mul_le_mul_of_nonneg_right (hdig_bd T' (by linarith) le_rfl) (by positivity)
    have hterm_0 : ‖u t₀ * v t₀‖ ≤ (1 + M_dig) * Real.log (2 * T') * (1 / Real.log x) := by
      rw [norm_mul, hv_norm]
      exact mul_le_mul_of_nonneg_right (hdig_bd t₀ ht₀_lo hle) (by positivity)
    change ‖∫ t in t₀..T', u t * v' t‖ ≤ _; rw [hibp]
    have h1 := norm_sub_le (u T' * v T' - u t₀ * v t₀) (∫ t in t₀..T', u' t * v t)
    have h2 := norm_sub_le (u T' * v T') (u t₀ * v t₀)
    linarith

/-- Uniform bound for the left vertical contour integral along `Re s = 1 - c = -1 / log (3 * x)`
for `x > 1` and `2 ≤ t₀ ≤ 3` and `20 ≤ T'`. -/
theorem exists_left_line_gonek_integral_le :
    ∃ C > 0, ∀ x : ℝ, 1 < x → ∀ t₀ T' : ℝ, 2 ≤ t₀ → t₀ ≤ 3 → 20 ≤ T' →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      let a : ℝ := 1 - c
      ‖∫ t in t₀..T', (-logDeriv riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (x * Real.log (2 * x * T') * Real.log (Real.log (3 * x)) +
          Real.log (2 * T') * min T' (1 / Real.log x)) := by
  obtain ⟨C_A, hC_A, hdir⟩ := norm_left_line_dirichlet_integral_le
  have : 0 < M_dig := M_dig_pos
  set C : ℝ := max (12 * C_A) (2 + 10 * M_dig)
  refine ⟨C, by positivity, fun x hx t₀ T' ht₀_lo ht₀_hi hT' ↦ ?_⟩
  intro c a
  obtain ⟨ha_gt, ha_neg, _, _, _, _, _, _⟩ := gonek_abscissa_bounds hx
  have hx_pos : 0 < x := by linarith
  have hle : t₀ ≤ T' := by linarith
  have hfe_pt : ∀ t ∈ Set.uIcc t₀ T',
      (-logDeriv riemannZeta ((a : ℂ) + (t : ℂ) * I)) * (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) =
        logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) * (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) +
          digammaComb ((a : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) := by
    intro t ht; rw [Set.uIcc_of_le hle] at ht
    set s : ℂ := (a : ℂ) + (t : ℂ) * I
    have hs_im : 0 < s.im := by simp [s]; linarith [ht.1, ht₀_lo]
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_im
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_im
    have hs2 : s / 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    have h1s2 : (1 - s) / 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    have hζs : riemannZeta s ≠ 0 :=
      RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
        (by simp [s]; linarith) (by simp [s]; linarith)
    have h1s_eq : 1 - s = (c : ℂ) - (t : ℂ) * I := by apply Complex.ext <;> simp [s, a]
    have hζ1s : riemannZeta (1 - s) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by rw [h1s_eq]; simp; linarith)
    have hfe := logDeriv_completedRiemannZeta_one_sub hs0 hs1
    rw [logDeriv_completedRiemannZeta_eq_add hs1 hs2 hζs,
      logDeriv_completedRiemannZeta_eq_add (fun h ↦ hs0 (sub_eq_self.mp h)) h1s2 hζ1s] at hfe
    have hld : -logDeriv riemannZeta s = logDeriv riemannZeta (1 - s) + digammaComb s := by
      dsimp only [digammaComb]; linear_combination -hfe
    rw [hld, h1s_eq, add_mul]
  have hcpow_cont : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) :=
    continuous_cpow_affine hx_pos
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hint1 : IntervalIntegrable (fun t : ℝ ↦
      logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) * (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I))
      volume t₀ T' :=
    ContinuousOn.intervalIntegrable fun t _ ↦ by
      have hline : ContinuousAt (fun y : ℝ ↦ (c : ℂ) - (y : ℂ) * I) t :=
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have h1 : (c : ℂ) - (t : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hζ : riemannZeta ((c : ℂ) - (t : ℂ) * I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
      have hld : ContinuousAt (logDeriv riemannZeta) ((c : ℂ) - (t : ℂ) * I) :=
        (AnalyticAt.logDeriv (analyticOn_riemannZeta _ h1) hζ).continuousAt
      exact ((hld.comp (f := fun y : ℝ ↦ (c : ℂ) - (y : ℂ) * I) hline).mul
        hcpow_cont.continuousAt).continuousWithinAt
  have hint2 : IntervalIntegrable (fun t : ℝ ↦
      digammaComb ((a : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)) volume t₀ T' :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [Set.uIcc_of_le hle] at ht
      have hline : ContinuousAt (fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * I) t :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hd : ContinuousAt digammaComb ((a : ℂ) + (t : ℂ) * I) :=
        (analyticOnNhd_digammaComb _ (by simp; linarith [ht.1, ht₀_lo])).continuousAt
      exact ((hd.comp (f := fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * I) hline).mul
        hcpow_cont.continuousAt).continuousWithinAt
  have hsplit : (∫ t in t₀..T', (-logDeriv riemannZeta ((a : ℂ) + (t : ℂ) * I)) *
        (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)) =
      (∫ t in t₀..T', logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
        (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)) +
      (∫ t in t₀..T', digammaComb ((a : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)) := by
    rw [intervalIntegral.integral_congr hfe_pt, intervalIntegral.integral_add hint1 hint2]
  have hA := hdir x hx t₀ T' ht₀_lo ht₀_hi hT'
  have hB := norm_left_line_digamma_integral_le hx ht₀_lo ht₀_hi hT'
  have hll : (1 / 12 : ℝ) ≤ Real.log (Real.log (3 * x)) := one_div_twelve_le_log_log_three_mul hx
  have hlog3x_le : Real.log (3 * x) ≤ Real.log (2 * x * T') :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog_pos : 0 < Real.log (2 * x * T') :=
    lt_of_lt_of_le (by linarith [one_lt_log_three_mul hx]) hlog3x_le
  have hA' : C_A * Real.log (3 * x) ≤
      12 * C_A * (x * Real.log (2 * x * T') * Real.log (Real.log (3 * x))) := by
    have h1 : Real.log (3 * x) ≤ x * Real.log (2 * x * T') := by nlinarith
    have h2 : x * Real.log (2 * x * T') ≤
        12 * (x * Real.log (2 * x * T') * Real.log (Real.log (3 * x))) := by
      have : 0 ≤ x * Real.log (2 * x * T') := by positivity
      nlinarith
    calc C_A * Real.log (3 * x) ≤ C_A * (x * Real.log (2 * x * T')) := by gcongr
      _ ≤ C_A * (12 * (x * Real.log (2 * x * T') * Real.log (Real.log (3 * x)))) := by gcongr
      _ = 12 * C_A * (x * Real.log (2 * x * T') * Real.log (Real.log (3 * x))) := by ring
  have hterm1_nn : 0 ≤ x * Real.log (2 * x * T') * Real.log (Real.log (3 * x)) := by
    have : 0 ≤ Real.log (Real.log (3 * x)) := by linarith
    positivity
  have hterm2_nn : 0 ≤ Real.log (2 * T') * min T' (1 / Real.log x) :=
    mul_nonneg (by linarith [one_le_log_two_mul hT'])
      (le_min (by linarith) (div_nonneg zero_le_one (Real.log_pos hx).le))
  rw [hsplit]; refine (norm_add_le _ _).trans ?_
  have hC1 : 12 * C_A ≤ C := le_max_left _ _; have hC2 : 2 + 10 * M_dig ≤ C := le_max_right _ _
  nlinarith

end PaperLib.RiemannZeta.LandauGonek
