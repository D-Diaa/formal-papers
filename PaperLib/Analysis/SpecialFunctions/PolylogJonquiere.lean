/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.PolylogIntegral
public import PaperLib.NumberTheory.LSeries.ComplexHurwitz

import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Jonquière's Inversion Formula and Hurwitz Zeta Relation for the Polylogarithm

This module proves Jonquière's inversion formula expressing the complex polylogarithm and the
Bose--Einstein integral on the slit plane in terms of the complex-shift Hurwitz zeta function
`HurwitzZeta.complexHurwitzZeta`, together with the global Hurwitz zeta functional relation
for `0 < s.re` and concrete integer-weight specializations.

## Main declarations

* `Complex.polylog_eq_jonquiere`: Jonquière's inversion formula for `Complex.polylog s z` on
  `z ≠ 0`, `‖z‖ < 1`, `-z ∈ Complex.slitPlane`, and `∀ n : ℕ, s ≠ (n : ℂ)`.
* `Complex.boseEinsteinIntegral_jonquiere`: analytic continuation of Jonquière's formula to
  `Complex.boseEinsteinIntegral s z` for all `0 < s.re`, `∀ n : ℕ, s ≠ (n : ℂ)`, and
  `-z ∈ Complex.slitPlane`.
* `Complex.continuousAt_boseEinsteinIntegral_fst`: continuity of `s ↦ boseEinsteinIntegral s z`
  for `0 < s.re` and `z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)`.
* `Complex.boseEinsteinIntegral_inversion_hurwitzZeta`: Jonquière's Hurwitz zeta relation
  `(2πi)^(-s) Γ(s) ((-1)^s Li_s^{BE}(z⁻¹) + Li_s^{BE}(z)) = ζ(1 - s, (π - i log(-z)) / (2π))`
  for all `0 < s.re` (including `s = 1, 2, 3, ...`) and `-z ∈ Complex.slitPlane`.
* `Complex.boseEinsteinIntegral_one_sub_inv`, `Complex.boseEinsteinIntegral_one_eq_neg_log`,
  `Complex.boseEinsteinIntegral_two_add_inv`,
  `Complex.boseEinsteinIntegral_inversion_hurwitzZeta_two_neg_one`,
  `Complex.boseEinsteinIntegral_two_neg_one`, `Complex.polylog_two_neg_one`:
  specializations at `s = 1` and `s = 2` (Euler's dilogarithm inversion formula) and explicit
  witnesses at `z = -1`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Branch Cuts, Slit-Plane Geometry, and Shift Parameters -/

private noncomputable def jonquiereShiftMinus (z : ℂ) : ℂ :=
  1 / 2 - Complex.I * Complex.log (-z) / (2 * (Real.pi : ℂ))

private noncomputable def jonquiereShiftPlus (z : ℂ) : ℂ :=
  1 / 2 + Complex.I * Complex.log (-z) / (2 * (Real.pi : ℂ))

private noncomputable def jonquiereRHS (s z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
    ((Complex.I : ℂ) ^ (1 - s) * HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus z) +
      (Complex.I : ℂ) ^ (s - 1) * HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftPlus z))

private lemma inv_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) : w⁻¹ ∈ slitPlane := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  rw [Complex.mem_slitPlane_iff] at hw ⊢
  rcases hw with hre | him
  · left
    rw [Complex.inv_re]
    exact div_pos hre hns
  · right
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr him) hns.ne'

private lemma notMem_Ici_one_of_neg_mem_slitPlane {z : ℂ} (hz : -z ∈ slitPlane) :
    z ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
  rintro ⟨r, hr, rfl⟩
  rw [Set.mem_Ici] at hr
  have hrlt : r < 0 := Complex.neg_ofReal_mem_slitPlane.mp hz
  linarith

private lemma log_neg_inv_of_slit {z : ℂ} (hz : -z ∈ slitPlane) :
    Complex.log (-z⁻¹) = -Complex.log (-z) := by
  rw [neg_inv]
  exact Complex.log_inv (-z) (Complex.slitPlane_arg_ne_pi hz)

private lemma jonquiereShiftMinus_re_mem_Ioo {z : ℂ} (hz : -z ∈ slitPlane) :
    (jonquiereShiftMinus z).re ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg : (-z).arg ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg (-z),
      lt_of_le_of_ne (Complex.arg_le_pi (-z)) (Complex.slitPlane_arg_ne_pi hz)⟩
  have hre : (Complex.I * Complex.log (-z) / (2 * (Real.pi : ℂ))).re =
      -((-z).arg) / (2 * Real.pi) := by
    have h2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi, Complex.div_ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.log_im]
  rw [jonquiereShiftMinus, Complex.sub_re, show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num, hre]
  have hdiv1 : -(1 / 2 : ℝ) < (-z).arg / (2 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [harg.1]
  have hdiv2 : (-z).arg / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [harg.2]
  constructor
  · have : -((-z).arg) / (2 * Real.pi) = -((-z).arg / (2 * Real.pi)) := by ring
    linarith
  · have : -((-z).arg) / (2 * Real.pi) = -((-z).arg / (2 * Real.pi)) := by ring
    linarith

private lemma jonquiereShiftPlus_re_mem_Ioo {z : ℂ} (hz : -z ∈ slitPlane) :
    (jonquiereShiftPlus z).re ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := jonquiereShiftMinus_re_mem_Ioo hz
  have hsum : (jonquiereShiftPlus z).re = 1 - (jonquiereShiftMinus z).re := by
    have heq : jonquiereShiftPlus z = 1 - jonquiereShiftMinus z := by
      dsimp only [jonquiereShiftPlus, jonquiereShiftMinus]
      ring
    rw [heq, Complex.sub_re, Complex.one_re]
  rw [hsum]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma neg_I_cpow_neg (w : ℂ) : (-Complex.I) ^ (-w) = Complex.I ^ w := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_neg_I, Complex.log_I]
  congr 1
  ring

private lemma two_pi_mul_I_mul_cpow {u s : ℂ} (hu : 0 < u.re) :
    (2 * (Real.pi : ℂ) * Complex.I * u) ^ s =
      (2 * (Real.pi : ℂ)) ^ s * Complex.I ^ s * u ^ s := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I * u) =
      ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * u) := by
    push_cast; ring
  have harg_u : u.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have harg : Complex.I.arg + u.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]
    exact ⟨by linarith [harg_u.1, Real.pi_pos], by linarith [harg_u.2]⟩
  rw [h2pi, TauCeti.ofReal_mul_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    TauCeti.mul_cpow_of_arg_add_mem harg]
  push_cast
  ring

private lemma neg_two_pi_mul_I_mul_cpow {u s : ℂ} (hu : 0 < u.re) :
    (-2 * (Real.pi : ℂ) * Complex.I * u) ^ s =
      (2 * (Real.pi : ℂ)) ^ s * (-Complex.I) ^ s * u ^ s := by
  have h2pi : (-2 * (Real.pi : ℂ) * Complex.I * u) =
      ((2 * Real.pi : ℝ) : ℂ) * (-Complex.I * u) := by
    push_cast; ring
  have harg_u : u.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have harg : (-Complex.I).arg + u.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_neg_I]
    exact ⟨by linarith [harg_u.1], by linarith [harg_u.2, Real.pi_pos]⟩
  rw [h2pi, TauCeti.ofReal_mul_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    TauCeti.mul_cpow_of_arg_add_mem harg]
  push_cast
  ring

private lemma two_pi_mul_I_cpow (s : ℂ) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ s = (2 * (Real.pi : ℂ)) ^ s * Complex.I ^ s := by
  simpa using two_pi_mul_I_mul_cpow (u := 1) (s := s) (by norm_num)

/-! ### Jonquière's Formula for `Complex.polylog` -/

private lemma polylog_eq_jonquiere_one_sub_ofReal {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hz_slit : -z ∈ slitPlane) {α : ℝ} (hα : 1 < α) :
    polylog (1 - (α : ℂ)) z = jonquiereRHS (1 - (α : ℂ)) z := by
  let μ : ℂ := Complex.log (-z) - (Real.pi : ℂ) * Complex.I
  have hnz0 : -z ≠ 0 := neg_ne_zero.mpr hz0
  have hexp_μ : Complex.exp μ = z := by
    dsimp only [μ]
    rw [Complex.exp_sub, Complex.exp_log hnz0, Complex.exp_pi_mul_I, div_neg, div_one, neg_neg]
  have hμ_re : μ.re < 0 := by
    dsimp only [μ]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.log_re, norm_neg]
    exact Real.log_neg (norm_pos_iff.mpr hz0) hz1
  have hpoisson := polylog_one_sub_exp_eq_tsum_int hα hμ_re
  rw [hexp_μ] at hpoisson
  have hαC : 1 < (α : ℂ).re := by simpa using hα
  have haPlus_re : 0 < (jonquiereShiftPlus z).re := (jonquiereShiftPlus_re_mem_Ioo hz_slit).1
  have haMinus_re : 0 < (jonquiereShiftMinus z).re := (jonquiereShiftMinus_re_mem_Ioo hz_slit).1
  have hsum_pos : HasSum
      (fun n : ℕ ↦ Complex.Gamma (α : ℂ) *
        (-μ + 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ)) ^ (-(α : ℂ)))
      ((2 * (Real.pi : ℂ)) ^ (-(α : ℂ)) * Complex.Gamma (α : ℂ) * Complex.I ^ (-(α : ℂ)) *
        HurwitzZeta.complexHurwitzZeta (α : ℂ) (jonquiereShiftPlus z)) := by
    refine ((HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re hαC
      (jonquiereShiftPlus z)).mul_left _).congr_fun fun n ↦ ?_
    have hre : 0 < ((n : ℂ) + jonquiereShiftPlus z).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfac : -μ + 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + jonquiereShiftPlus z) := by
      dsimp only [μ, jonquiereShiftPlus]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hfac, two_pi_mul_I_mul_cpow hre]
    ring
  have hsum_neg : HasSum
      (fun n : ℕ ↦ Complex.Gamma (α : ℂ) *
        (-μ + 2 * (Real.pi : ℂ) * Complex.I * ((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ (-(α : ℂ)))
      ((2 * (Real.pi : ℂ)) ^ (-(α : ℂ)) * Complex.Gamma (α : ℂ) * Complex.I ^ (α : ℂ) *
        HurwitzZeta.complexHurwitzZeta (α : ℂ) (jonquiereShiftMinus z)) := by
    refine ((HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re hαC
      (jonquiereShiftMinus z)).mul_left _).congr_fun fun n ↦ ?_
    have hre : 0 < ((n : ℂ) + jonquiereShiftMinus z).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfac : -μ + 2 * (Real.pi : ℂ) * Complex.I * ((-((n : ℤ) + 1) : ℤ) : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + jonquiereShiftMinus z) := by
      dsimp only [μ, jonquiereShiftMinus]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hfac, neg_two_pi_mul_I_mul_cpow hre, neg_I_cpow_neg]
    ring
  rw [hpoisson, (HasSum.of_nat_of_neg_add_one hsum_pos hsum_neg).tsum_eq]
  dsimp only [jonquiereRHS]
  rw [show (1 - (α : ℂ)) - 1 = -(α : ℂ) by ring, show 1 - (1 - (α : ℂ)) = (α : ℂ) by ring]
  ring

private lemma isOpen_compl_natCast : IsOpen {s : ℂ | ∀ n : ℕ, s ≠ (n : ℂ)} := by
  rw [isOpen_iff_mem_nhds]
  intro s₀ hs₀
  set N : ℕ := Nat.ceil ‖s₀‖ + 1
  let V : Set ℂ := Metric.ball s₀ 1 ∩ ⋂ n ∈ Finset.range (N + 1), {(n : ℂ)}ᶜ
  have hV_open : IsOpen V :=
    Metric.isOpen_ball.inter
      (isOpen_biInter_finset fun _ _ ↦ isClosed_singleton.isOpen_compl)
  have hs₀V : s₀ ∈ V := by
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun n _ ↦ hs₀ n
  refine Filter.mem_of_superset (hV_open.mem_nhds hs₀V) fun s hs k hsk ↦ ?_
  subst hsk
  by_cases hk : k ≤ N
  · have hmem := (Set.mem_iInter.mp hs.2) k
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff] at hmem
    exact hmem (Nat.lt_succ_of_le hk) trivial
  · have hN1 : (N + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ k)
    have hball : ‖(k : ℂ) - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs.1
    have htri := norm_add_le ((k : ℂ) - s₀) s₀
    rw [sub_add_cancel, Complex.norm_natCast] at htri
    have hceil : ‖s₀‖ + 1 ≤ (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil ‖s₀‖]
    linarith

private lemma isPreconnected_compl_natCast :
    IsPreconnected {s : ℂ | ∀ n : ℕ, s ≠ (n : ℂ)} := by
  let U : Set ℂ := {s : ℂ | ∀ n : ℕ, s ≠ (n : ℂ)}
  let L : Set ℂ := {s : ℂ | s.re < 0}
  have hL_sub : L ⊆ U := fun s hs n hsn ↦ by
    have hre : s.re < 0 := hs
    rw [hsn, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL_conv : Convex ℝ L := by
    intro x hx y hy a b ha hb hab
    change (a • x + b • y).re < 0
    have hx' : x.re < 0 := hx
    have hy' : y.re < 0 := hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      subst hb'; simpa using hy'
    · exact add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg ha' hx')
        (mul_nonpos_of_nonneg_of_nonpos hb hy'.le)
  have hneg1 : (-1 : ℂ) ∈ L := by change (-1 : ℂ).re < 0; norm_num
  have hL_pc : IsPathConnected L := hL_conv.isPathConnected ⟨-1, hneg1⟩
  have h_join_im : ∀ s : ℂ, s.im ≠ 0 → JoinedIn U (-1) s := by
    intro s hs_im
    let q : ℂ := -1 + (s.im : ℂ) * Complex.I
    have hqL : q ∈ L := by simp [L, q]
    have h1 : JoinedIn U (-1) q := (hL_pc.joinedIn (-1) hneg1 q hqL).mono hL_sub
    let H : Set ℂ := {w : ℂ | w.im = s.im}
    have hH_sub : H ⊆ U := fun w hw n hwn ↦ by
      have hw' : w.im = s.im := hw
      rw [hwn, Complex.natCast_im] at hw'
      exact hs_im hw'.symm
    have hH_conv : Convex ℝ H := by
      intro x hx y hy a b _ _ hab
      change (a • x + b • y).im = s.im
      have hx' : x.im = s.im := hx
      have hy' : y.im = s.im := hy
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, hx', hy']
      linear_combination s.im * hab
    have hqH : q ∈ H := by simp [H, q]
    have hsH : s ∈ H := rfl
    exact h1.trans (((hH_conv.isPathConnected ⟨s, hsH⟩).joinedIn q hqH s hsH).mono hH_sub)
  refine (IsPathConnected.isConnected ⟨-1, hL_sub hneg1, fun s hs ↦ ?_⟩).isPreconnected
  by_cases him : s.im ≠ 0
  · exact h_join_im s him
  · push Not at him
    by_cases hre : s.re < 0
    · exact (hL_pc.joinedIn (-1) hneg1 s hre).mono hL_sub
    · have h1 := h_join_im (s + Complex.I) (by simp [him])
      have hseg : JoinedIn U (s + Complex.I) s := by
        refine ⟨⟨⟨fun t ↦ s + ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I, by fun_prop⟩,
          by simp, by simp⟩, fun t ↦ ?_⟩
        dsimp only [Path.coe_mk_mk]
        rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · have ht1' : (t : ℝ) = 1 := ht1
          simpa [ht1'] using hs
        · intro n hn
          have h := congrArg Complex.im hn
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.natCast_im,
            him, zero_add] at h
          linarith
      exact h1.trans hseg

private lemma differentiable_polylog_fst {z : ℂ} (hz : ‖z‖ < 1) :
    Differentiable ℂ (fun s ↦ polylog s z) := by
  intro s₀
  let R : ℝ := ‖s₀‖ + 1
  let K : ℕ := Nat.ceil R
  let U : Set ℂ := Metric.ball s₀ 1
  let F : ℕ → ℂ → ℂ := fun n s ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ s)
  let u : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ K * ‖z‖ ^ (n + 1)
  have hu : Summable u := by
    have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ K * ‖z‖ ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one K (by simpa using hz)
    simpa [u, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := by
    intro n
    have hn_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hfn : Differentiable ℂ (F n) := fun s ↦ by
      simp only [F, div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn_ne]
      exact (differentiableAt_const _).mul
        ((differentiableAt_const _).mul differentiableAt_id.neg).cexp
    exact hfn.differentiableOn
  have hF_le : ∀ (n : ℕ) (s : ℂ), s ∈ U → ‖F n s‖ ≤ u n := by
    intro n s hs
    have hs_norm : ‖s‖ ≤ R := by
      have h1 : ‖s - s₀‖ < 1 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hs
      have htri := norm_add_le (s - s₀) s₀
      rw [sub_add_cancel] at htri
      dsimp only [R]; linarith
    have hs_re : -s.re ≤ (K : ℝ) := by
      have h1 : -s.re ≤ ‖s‖ := (neg_le_abs s.re).trans (Complex.abs_re_le_norm s)
      exact h1.trans (hs_norm.trans (Nat.le_ceil R))
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [F, u]
    rw [norm_div, norm_pow, show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le h1n hs_re).trans_eq (Real.rpow_natCast _ K)
  have hdiff : DifferentiableOn ℂ (fun s ↦ ∑' n : ℕ, F n s) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le
  have hfun : (fun s ↦ ∑' n : ℕ, F n s) = fun s ↦ polylog s z :=
    funext fun s ↦ (polylog_def s z).symm
  rw [hfun] at hdiff
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

private lemma analyticOnNhd_jonquiereRHS_fst {z : ℂ} (hz : -z ∈ slitPlane) :
    AnalyticOnNhd ℂ (fun s ↦ jonquiereRHS s z) {s : ℂ | ∀ n : ℕ, s ≠ (n : ℂ)} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) isOpen_compl_natCast
  have h2pi_slit : 2 * (Real.pi : ℂ) ∈ slitPlane := by
    rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)
  have hI_slit : Complex.I ∈ slitPlane := by simp [Complex.mem_slitPlane_iff]
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (w - 1)) s :=
    DifferentiableAt.cpow (differentiableAt_const _) (differentiableAt_id.sub_const 1) h2pi_slit
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 - w)) s := by
    have hne : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m hm ↦
      hs (m + 1) (by push_cast; linear_combination -hm)
    exact (Complex.differentiableAt_Gamma (1 - s) hne).comp s (differentiableAt_const _ |>.sub
      differentiableAt_id)
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.I ^ (1 - w)) s :=
    DifferentiableAt.cpow (differentiableAt_const _) (differentiableAt_const _ |>.sub
      differentiableAt_id) hI_slit
  have h4 : DifferentiableAt ℂ
      (fun w : ℂ ↦ HurwitzZeta.complexHurwitzZeta (1 - w) (jonquiereShiftMinus z)) s := by
    have hs1 : 1 - s ≠ 1 := fun h ↦ hs 0 (by simpa using sub_eq_self.mp h)
    exact (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos
      (jonquiereShiftMinus_re_mem_Ioo hz).1 hs1).comp s
      (differentiableAt_const _ |>.sub differentiableAt_id)
  have h5 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.I ^ (w - 1)) s :=
    DifferentiableAt.cpow (differentiableAt_const _) (differentiableAt_id.sub_const 1) hI_slit
  have h6 : DifferentiableAt ℂ
      (fun w : ℂ ↦ HurwitzZeta.complexHurwitzZeta (1 - w) (jonquiereShiftPlus z)) s := by
    have hs1 : 1 - s ≠ 1 := fun h ↦ hs 0 (by simpa using sub_eq_self.mp h)
    exact (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos
      (jonquiereShiftPlus_re_mem_Ioo hz).1 hs1).comp s
      (differentiableAt_const _ |>.sub differentiableAt_id)
  exact ((h1.mul h2).mul ((h3.mul h4).add (h5.mul h6))).differentiableWithinAt

/-- Jonquière's inversion formula for `Complex.polylog` on the punctured slit unit disc:
for `z ≠ 0`, `‖z‖ < 1`, `-z ∈ Complex.slitPlane`, and `∀ n : ℕ, s ≠ (n : ℂ)`,
`Complex.polylog s z` equals `(2π)^(s-1) Γ(1 - s) (i^(1-s) ζ(1-s, 1/2 - i log(-z)/(2π)) +
i^(s-1) ζ(1-s, 1/2 + i log(-z)/(2π)))`. -/
theorem polylog_eq_jonquiere {s z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hz_slit : -z ∈ slitPlane) (hs : ∀ n : ℕ, s ≠ (n : ℂ)) :
    Complex.polylog s z =
      (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
        ((Complex.I : ℂ) ^ (1 - s) *
            HurwitzZeta.complexHurwitzZeta (1 - s)
              (1 / 2 - Complex.I * Complex.log (-z) / (2 * (Real.pi : ℂ))) +
          (Complex.I : ℂ) ^ (s - 1) *
            HurwitzZeta.complexHurwitzZeta (1 - s)
              (1 / 2 + Complex.I * Complex.log (-z) / (2 * (Real.pi : ℂ)))) := by
  let U : Set ℂ := {w : ℂ | ∀ n : ℕ, w ≠ (n : ℂ)}
  have hL : AnalyticOnNhd ℂ (fun w ↦ polylog w z) U :=
    fun w _ ↦ (differentiable_polylog_fst hz1).analyticAt w
  have hR : AnalyticOnNhd ℂ (fun w ↦ jonquiereRHS w z) U :=
    analyticOnNhd_jonquiereRHS_fst hz_slit
  have hneg1 : (-1 : ℂ) ∈ U := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [neg_re, one_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfreq : ∃ᶠ w in 𝓝[≠] (-1 : ℂ), polylog w z = jonquiereRHS w z := by
    have htend :
        Tendsto (fun k : ℕ ↦ -1 - ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (-1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_inv_atTop_zero.comp
              (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
          simpa only [Function.comp_def, Complex.ofReal_zero] using h
        simpa using tendsto_const_nhds.sub h0
      · filter_upwards with k
        intro h
        have h1 : ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) = 0 := sub_eq_self.mp h
        have h2 : ((k : ℝ) + 1)⁻¹ = 0 := Complex.ofReal_eq_zero.mp h1
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        exact hpos.ne' h2
    refine htend.frequently (Filter.Frequently.of_forall fun k ↦ ?_)
    have hα : (1 : ℝ) < 2 + ((k : ℝ) + 1)⁻¹ := by
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    have heq :
        -1 - ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) = 1 - ((2 + ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]
    exact polylog_eq_jonquiere_one_sub_ofReal hz0 hz1 hz_slit hα
  exact hL.eqOn_of_preconnected_of_frequently_eq hR isPreconnected_compl_natCast hneg1 hfreq hs

/-! ### Analyticity of `HurwitzZeta.complexHurwitzZeta` in the Shift and Bose--Einstein Form -/

private lemma ringChoose_eq_inv_factorial_mul_prod (r : ℂ) (n : ℕ) :
    Ring.choose r n = ((Nat.factorial n : ℂ)⁻¹) * ∏ i ∈ Finset.range n, (r - (i : ℂ)) := by
  rw [Ring.choose_eq_smul, smul_eq_mul]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_natCast]

private lemma prod_range_add_one_eq_factorial_mul_choose (N j : ℕ) :
    (∏ i ∈ Finset.range j, ((N : ℝ) + 1 + (i : ℝ))) =
      (Nat.factorial j : ℝ) * ((N + j).choose N : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have h1 : (N + j).choose N = (N + j).choose j := by
      simpa [add_comm] using (Nat.choose_symm_add (a := j) (b := N)).symm
    have h2 : (N + (j + 1)).choose N = (N + j + 1).choose (j + 1) := by
      simpa [add_comm, add_assoc] using (Nat.choose_symm_add (a := j + 1) (b := N)).symm
    have hchoose : (j + 1) * (N + (j + 1)).choose N = (N + j + 1) * (N + j).choose N := by
      rw [h1, h2, mul_comm (j + 1), ← Nat.add_one_mul_choose_eq (N + j) j]
    have hcast : ((j + 1 : ℕ) : ℝ) * ((N + (j + 1)).choose N : ℝ) =
        ((N + j + 1 : ℕ) : ℝ) * ((N + j).choose N : ℝ) := by exact_mod_cast hchoose
    calc (Nat.factorial j : ℝ) * ((N + j).choose N : ℝ) * ((N : ℝ) + 1 + (j : ℝ))
        = (Nat.factorial j : ℝ) * (((N + j + 1 : ℕ) : ℝ) * ((N + j).choose N : ℝ)) := by
            push_cast; ring
      _ = (Nat.factorial j : ℝ) * (((j + 1 : ℕ) : ℝ) * ((N + (j + 1)).choose N : ℝ)) := by
            rw [← hcast]
      _ = (((j + 1) * Nat.factorial j : ℕ) : ℝ) * ((N + (j + 1)).choose N : ℝ) := by
            push_cast; ring

private lemma norm_ringChoose_neg_le_choose {s : ℂ} {N : ℕ} (hs : ‖s‖ ≤ (N : ℝ)) (j : ℕ) :
    ‖Ring.choose (-s) j‖ ≤ ((N + j).choose N : ℝ) := by
  rw [ringChoose_eq_inv_factorial_mul_prod, norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
  have hprod : (∏ i ∈ Finset.range j, ‖-s - (i : ℂ)‖) ≤
      ∏ i ∈ Finset.range j, ((N : ℝ) + 1 + (i : ℝ)) := by
    gcongr with i
    calc ‖-s - (i : ℂ)‖ = ‖s + (i : ℂ)‖ := by rw [← norm_neg]; ring_nf
      _ ≤ ‖s‖ + ‖(i : ℂ)‖ := norm_add_le _ _
      _ = ‖s‖ + (i : ℝ) := by rw [Complex.norm_natCast]
      _ ≤ (N : ℝ) + 1 + (i : ℝ) := by linarith
  calc ((Nat.factorial j : ℝ)⁻¹) * ∏ i ∈ Finset.range j, ‖-s - (i : ℂ)‖
      ≤ ((Nat.factorial j : ℝ)⁻¹) * ∏ i ∈ Finset.range j, ((N : ℝ) + 1 + (i : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ((Nat.factorial j : ℝ)⁻¹) * ((Nat.factorial j : ℝ) * ((N + j).choose N : ℝ)) := by
        rw [prod_range_add_one_eq_factorial_mul_choose]
    _ = ((N + j).choose N : ℝ) := by
        have hne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp [hne]

private lemma hasSum_choose_mul_half_pow (N : ℕ) :
    HasSum (fun j : ℕ ↦ ((N + j).choose N : ℝ) * (1 / 2 : ℝ) ^ j) ((2 : ℝ) ^ (N + 1)) := by
  have heball : (1 / 2 : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simp only [Metric.mem_ball, dist_zero_right]
    norm_num
  have hfp := (Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero N).hasSum heball
  have hre := Complex.hasSum_re hfp
  have hval : (1 / (1 - (1 / 2 : ℂ)) ^ (N + 1)).re = (2 : ℝ) ^ (N + 1) := by
    have h1 : (1 : ℂ) / (1 - (1 / 2 : ℂ)) ^ (N + 1) = (2 : ℂ) ^ (N + 1) := by
      rw [show (1 : ℂ) - 1 / 2 = (2 : ℂ)⁻¹ by norm_num, inv_pow, one_div, inv_inv]
    rw [h1, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [zero_add, hval] at hre
  refine hre.congr_fun fun j ↦ ?_
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  have hcast : ((1 / 2 : ℂ) ^ j * ((N + j).choose N : ℂ)) =
      ((((N + j).choose N : ℝ) * (1 / 2 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]

private lemma norm_one_add_cpow_sub_sum_le (M N : ℕ) {s z : ℂ} (hs : ‖s‖ ≤ (N : ℝ))
    (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 + z) ^ (-s) - ∑ j ∈ Finset.range M, Ring.choose (-s) j * z ^ j‖ ≤
      (2 : ℝ) ^ (M + N + 1) * ‖z‖ ^ M := by
  have hz_eball : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    linarith
  have hbin : HasSum (fun j : ℕ ↦ Ring.choose (-s) j * z ^ j) ((1 + z) ^ (-s)) := by
    have h0 := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum hz_eball
    rw [zero_add] at h0
    refine h0.congr_fun fun j ↦ ?_
    simp [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm]
  have htail := (hasSum_nat_add_iff' M).mpr hbin
  have htail_dom := (hasSum_nat_add_iff' M).mpr (hasSum_choose_mul_half_pow N)
  have hdom : Summable (fun k : ℕ ↦
      ((2 : ℝ) ^ M * ‖z‖ ^ M) * (((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M))) :=
    htail_dom.summable.mul_left _
  have hpt : ∀ k : ℕ, ‖Ring.choose (-s) (k + M) * z ^ (k + M)‖ ≤
      ((2 : ℝ) ^ M * ‖z‖ ^ M) * (((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M)) := by
    intro k
    rw [norm_mul, norm_pow, pow_add ‖z‖ k M, pow_add (1 / 2 : ℝ) k M]
    have h1 := norm_ringChoose_neg_le_choose hs (k + M)
    have h2 : ‖z‖ ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
    have hhalf : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
    calc ‖Ring.choose (-s) (k + M)‖ * (‖z‖ ^ k * ‖z‖ ^ M)
        = (‖Ring.choose (-s) (k + M)‖ * ‖z‖ ^ k) * ‖z‖ ^ M := by ring
      _ ≤ (((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ k) * ‖z‖ ^ M :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
            le_rfl (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ M * ‖z‖ ^ M) *
            (((N + (k + M)).choose N : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ M)) := by
          linear_combination -(((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ k * ‖z‖ ^ M) * hhalf
  have htsum_le : (∑' k : ℕ, ((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M)) ≤
      (2 : ℝ) ^ (N + 1) := by
    rw [htail_dom.tsum_eq]
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range M, ((N + i).choose N : ℝ) * (1 / 2 : ℝ) ^ i :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖Ring.choose (-s) (k + M) * z ^ (k + M)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
  rw [← htail.tsum_eq]
  calc ‖∑' k : ℕ, Ring.choose (-s) (k + M) * z ^ (k + M)‖
      ≤ ∑' k : ℕ, ‖Ring.choose (-s) (k + M) * z ^ (k + M)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ((2 : ℝ) ^ M * ‖z‖ ^ M) *
          (((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M)) :=
        hnorm_sum.tsum_le_tsum hpt hdom
    _ = ((2 : ℝ) ^ M * ‖z‖ ^ M) *
          ∑' k : ℕ, ((N + (k + M)).choose N : ℝ) * (1 / 2 : ℝ) ^ (k + M) := tsum_mul_left
    _ ≤ ((2 : ℝ) ^ M * ‖z‖ ^ M) * (2 : ℝ) ^ (N + 1) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (2 : ℝ) ^ (M + N + 1) * ‖z‖ ^ M := by
        rw [show M + N + 1 = M + (N + 1) by omega, pow_add (2 : ℝ) M (N + 1)]; ring

private noncomputable def hurwitzRem (M : ℕ) (w a : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + a) ^ (-w) -
    ∑ j ∈ Finset.range M, Ring.choose (-w) j * a ^ j * (n : ℂ) ^ (-w - (j : ℂ))

private lemma norm_hurwitzRem_le (M N : ℕ) {w a : ℂ} (hw : ‖w‖ ≤ (N : ℝ))
    {n : ℕ} (hn : 0 < n) (hna : 2 * ‖a‖ ≤ (n : ℝ)) :
    ‖hurwitzRem M w a n‖ ≤
      ((2 : ℝ) ^ (M + N + 1) * ‖a‖ ^ M) * (n : ℝ) ^ (-(w.re + (M : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hadd : (n : ℂ) + a = ((n : ℝ) : ℂ) * (1 + a / (n : ℂ)) := by
    rw [Complex.ofReal_natCast, mul_add, mul_one, mul_div_cancel₀ _ hn_ne]
  have hcpow : ((n : ℂ) + a) ^ (-w) = (n : ℂ) ^ (-w) * (1 + a / (n : ℂ)) ^ (-w) := by
    rw [hadd, TauCeti.ofReal_mul_cpow hn_pos.le, Complex.ofReal_natCast]
  have hfac : hurwitzRem M w a n = (n : ℂ) ^ (-w) *
      ((1 + a / (n : ℂ)) ^ (-w) -
        ∑ j ∈ Finset.range M, Ring.choose (-w) j * (a / (n : ℂ)) ^ j) := by
    rw [hurwitzRem, hcpow, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cpow_sub _ _ hn_ne, cpow_natCast, div_pow]
    ring
  have hz : ‖a / (n : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn_pos]; linarith
  rw [hfac, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
  have hrem := norm_one_add_cpow_sub_sum_le M N hw hz
  rw [norm_div, Complex.norm_natCast, div_pow] at hrem
  calc (n : ℝ) ^ (-w.re) *
        ‖(1 + a / (n : ℂ)) ^ (-w) - ∑ j ∈ Finset.range M, Ring.choose (-w) j * (a / (n : ℂ)) ^ j‖
      ≤ (n : ℝ) ^ (-w.re) * ((2 : ℝ) ^ (M + N + 1) * (‖a‖ ^ M / (n : ℝ) ^ M)) :=
        mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg hn_pos.le _)
    _ = ((2 : ℝ) ^ (M + N + 1) * ‖a‖ ^ M) * ((n : ℝ) ^ (-w.re) * ((n : ℝ) ^ M)⁻¹) := by
        rw [div_eq_mul_inv]; ring
    _ = ((2 : ℝ) ^ (M + N + 1) * ‖a‖ ^ M) * (n : ℝ) ^ (-(w.re + (M : ℝ))) := by
        rw [← Real.rpow_natCast (n : ℝ) M, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
          neg_add]

private lemma analyticOnNhd_complexHurwitzZeta_snd (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ HurwitzZeta.complexHurwitzZeta w a) {a : ℂ | 0 < a.re} := by
  have hopen : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun a₀ ha₀ ↦ ?_) hopen
  have ha₀_re : 0 < a₀.re := ha₀
  set R : ℝ := a₀.re / 2
  have hR : 0 < R := half_pos ha₀_re
  let B : Set ℂ := Metric.ball a₀ R
  have hB_sub : B ⊆ {a : ℂ | 0 < a.re} := fun a ha ↦ by
    have hdist : ‖a - a₀‖ < R := by simpa [B, Metric.mem_ball, dist_eq_norm] using ha
    have hre : |a.re - a₀.re| < R := (Complex.abs_re_le_norm (a - a₀)).trans_lt hdist
    have hlo : -R < a.re - a₀.re := (abs_lt.mp hre).1
    change 0 < a.re
    dsimp only [R] at hlo
    linarith
  set M : ℕ := HurwitzZeta.complexHurwitzOrder w
  have hM : 1 < w.re + (M : ℝ) := by linarith [HurwitzZeta.four_le_re_add_complexHurwitzOrder w]
  set A : ℝ := ‖a₀‖ + R
  set L₀ : ℕ := Nat.ceil (2 * A)
  set N : ℕ := Nat.ceil ‖w‖
  have hcongr : Set.EqOn (fun a ↦ HurwitzZeta.complexHurwitzZeta w a)
      (fun a ↦ a ^ (-w) + (∑ j ∈ Finset.range M, HurwitzZeta.hurwitzBinomCoeff j w * a ^ j) +
        (∑ k ∈ Finset.range L₀, hurwitzRem M w a (k + 1)) +
        ∑' m : ℕ, hurwitzRem M w a (m + L₀ + 1)) B := by
    intro a _
    dsimp only
    rw [HurwitzZeta.complexHurwitzZeta_eq_of_one_lt_re_add hM a]
    have hbody : (∑' n : ℕ+, ((((n : ℕ) : ℂ) + a) ^ (-w) -
        ∑ j ∈ Finset.range M, Ring.choose (-w) j * a ^ j * ((n : ℕ) : ℂ) ^ (-w - (j : ℂ)))) =
        ∑' n : ℕ+, hurwitzRem M w a n := rfl
    have hsum : Summable fun k : ℕ ↦ hurwitzRem M w a (k + 1) :=
      summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ hurwitzRem M w a k).mp
        (HurwitzZeta.summable_complexHurwitzRem hM a)
    have hsplit := (hsum.sum_add_tsum_nat_add L₀).symm
    rw [hbody, tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ hurwitzRem M w a k), hsplit]
    change a ^ (-w) + (∑ j ∈ Finset.range M, HurwitzZeta.hurwitzBinomCoeff j w * a ^ j) +
        (∑ k ∈ Finset.range L₀, hurwitzRem M w a (k + 1) +
          ∑' k : ℕ, hurwitzRem M w a (k + L₀ + 1)) = _
    rw [← add_assoc]
  have hrem_diff : ∀ n : ℕ, 0 < n → DifferentiableOn ℂ (fun a ↦ hurwitzRem M w a n) B := by
    intro n _ a ha
    have ha_re : 0 < a.re := hB_sub ha
    have hslit : (n : ℂ) + a ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ ((n : ℂ) + u) ^ (-w)) a :=
      ((differentiableAt_const _).add differentiableAt_id).cpow (differentiableAt_const _) hslit
    have h2 : DifferentiableAt ℂ
        (fun u : ℂ ↦ ∑ j ∈ Finset.range M, Ring.choose (-w) j * u ^ j * (n : ℂ) ^ (-w - (j : ℂ)))
        a :=
      DifferentiableAt.fun_sum fun j _ ↦
        ((differentiableAt_id.pow j).const_mul _).mul_const _
    exact (h1.sub h2).differentiableWithinAt
  have hd1 : DifferentiableAt ℂ (fun a : ℂ ↦ a ^ (-w)) a₀ :=
    differentiableAt_id.cpow (differentiableAt_const _)
      (Complex.mem_slitPlane_iff.mpr (Or.inl ha₀_re))
  have hd2 : DifferentiableAt ℂ
      (fun a : ℂ ↦ ∑ j ∈ Finset.range M, HurwitzZeta.hurwitzBinomCoeff j w * a ^ j) a₀ :=
    DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_id.pow j).const_mul _
  have hd3 : DifferentiableAt ℂ
      (fun a : ℂ ↦ ∑ k ∈ Finset.range L₀, hurwitzRem M w a (k + 1)) a₀ :=
    DifferentiableAt.fun_sum fun k _ ↦
      (hrem_diff (k + 1) (Nat.succ_pos k) a₀ (Metric.mem_ball_self hR)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  let u : ℕ → ℝ := fun m ↦
    ((2 : ℝ) ^ (M + N + 1) * A ^ M) * ((m + L₀ + 1 : ℕ) : ℝ) ^ (-(w.re + (M : ℝ)))
  have hu : Summable u := by
    have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(w.re + (M : ℝ))) := by
      simpa only [one_div, Real.rpow_neg (Nat.cast_nonneg _)] using
        Real.summable_one_div_nat_rpow.mpr hM
    exact ((summable_nat_add_iff (L₀ + 1)).mpr hbase).mul_left _
  have htail_le : ∀ (m : ℕ) (a : ℂ), a ∈ B → ‖hurwitzRem M w a (m + L₀ + 1)‖ ≤ u m := by
    intro m a ha
    have ha_norm : ‖a‖ ≤ A := by
      have hdist : ‖a - a₀‖ < R := by simpa [B, Metric.mem_ball, dist_eq_norm] using ha
      have htri := norm_add_le (a - a₀) a₀
      rw [sub_add_cancel] at htri
      dsimp only [A]; linarith
    have hna : 2 * ‖a‖ ≤ ((m + L₀ + 1 : ℕ) : ℝ) := by
      have hL₀ : 2 * A ≤ (L₀ : ℝ) := Nat.le_ceil _
      have hL₀m : (L₀ : ℝ) ≤ ((m + L₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L₀ ≤ m + L₀ + 1)
      linarith
    have hbound := norm_hurwitzRem_le M N (Nat.le_ceil ‖w‖) (by omega : 0 < m + L₀ + 1) hna
    have hpow : ‖a‖ ^ M ≤ A ^ M := pow_le_pow_left₀ (norm_nonneg a) ha_norm M
    refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _))
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hd4 : DifferentiableAt ℂ (fun a ↦ ∑' m : ℕ, hurwitzRem M w a (m + L₀ + 1)) a₀ :=
    (Complex.differentiableOn_tsum_of_summable_norm hu
      (fun m ↦ hrem_diff (m + L₀ + 1) (by omega)) Metric.isOpen_ball htail_le).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  exact (((hd1.add hd2).add hd3).add hd4).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)) hcongr)
    |>.differentiableWithinAt

/-- Jonquière's inversion formula for `Complex.boseEinsteinIntegral` on `-z ∈ Complex.slitPlane`:
for `0 < s.re`, `∀ n : ℕ, s ≠ (n : ℂ)`, and `-z ∈ Complex.slitPlane`,
`Complex.boseEinsteinIntegral s z` equals `(2π)^(s-1) Γ(1 - s) (i^(1-s) ζ(1-s, 1/2 -
i log(-z)/(2π)) + i^(s-1) ζ(1-s, 1/2 + i log(-z)/(2π)))`. -/
theorem boseEinsteinIntegral_jonquiere {s z : ℂ} (hs : 0 < s.re) (hsn : ∀ n : ℕ, s ≠ (n : ℂ))
    (hz : -z ∈ slitPlane) :
    boseEinsteinIntegral s z =
      (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
        ((Complex.I : ℂ) ^ (1 - s) *
            HurwitzZeta.complexHurwitzZeta (1 - s)
              (1 / 2 - Complex.I * Complex.log (-z) / (2 * (Real.pi : ℂ))) +
          (Complex.I : ℂ) ^ (s - 1) *
            HurwitzZeta.complexHurwitzZeta (1 - s)
              (1 / 2 + Complex.I * Complex.log (-z) / (2 * (Real.pi : ℂ)))) := by
  let Ω : Set ℂ := {w : ℂ | -w ∈ slitPlane}
  have hΩ_pc : IsPreconnected Ω := by
    have heq : Ω = (fun w : ℂ ↦ -w) '' slitPlane := by ext w; simp [Ω]
    rw [heq]
    exact (starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected.image _ continuous_neg.continuousOn
  have hL : AnalyticOnNhd ℂ (boseEinsteinIntegral s) Ω :=
    (analyticOnNhd_boseEinsteinIntegral hs).mono fun _ hw ↦
      notMem_Ici_one_of_neg_mem_slitPlane hw
  have hR : AnalyticOnNhd ℂ (fun w ↦ jonquiereRHS s w) Ω := by
    have hlog : AnalyticOnNhd ℂ (fun w ↦ Complex.log (-w)) Ω :=
      analyticOnNhd_id.neg.clog fun _ hw ↦ hw
    have hMinus : AnalyticOnNhd ℂ jonquiereShiftMinus Ω :=
      analyticOnNhd_const.sub ((analyticOnNhd_const.mul hlog).div analyticOnNhd_const
        fun _ _ ↦ by simp [Real.pi_ne_zero])
    have hPlus : AnalyticOnNhd ℂ jonquiereShiftPlus Ω :=
      analyticOnNhd_const.add ((analyticOnNhd_const.mul hlog).div analyticOnNhd_const
        fun _ _ ↦ by simp [Real.pi_ne_zero])
    have hzMinus : AnalyticOnNhd ℂ
        (fun w ↦ HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus w)) Ω :=
      fun w hw ↦ (analyticOnNhd_complexHurwitzZeta_snd (1 - s) (jonquiereShiftMinus w)
        (jonquiereShiftMinus_re_mem_Ioo hw).1).comp (hMinus w hw)
    have hzPlus : AnalyticOnNhd ℂ
        (fun w ↦ HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftPlus w)) Ω :=
      fun w hw ↦ (analyticOnNhd_complexHurwitzZeta_snd (1 - s) (jonquiereShiftPlus w)
        (jonquiereShiftPlus_re_mem_Ioo hw).1).comp (hPlus w hw)
    exact (analyticOnNhd_const.mul
      ((analyticOnNhd_const.mul hzMinus).add (analyticOnNhd_const.mul hzPlus)))
  have hhalf : (-1 / 2 : ℂ) ∈ Ω := by
    change -(-1 / 2 : ℂ) ∈ slitPlane
    rw [Complex.mem_slitPlane_iff]
    left
    norm_num
  have hev : boseEinsteinIntegral s =ᶠ[𝓝 (-1 / 2 : ℂ)] fun w ↦ jonquiereRHS s w := by
    refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))) fun w hw ↦ ?_
    have hdist : ‖w - (-1 / 2 : ℂ)‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hwnorm : ‖w‖ < 1 := by
      have htri := norm_add_le (w - (-1 / 2 : ℂ)) (-1 / 2 : ℂ)
      rw [sub_add_cancel] at htri
      have hhalf_norm : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith
    have hw_re : w.re < 0 := by
      have hre := (Complex.abs_re_le_norm (w - (-1 / 2 : ℂ))).trans_lt hdist
      have hhi := (abs_lt.mp hre).2
      rw [Complex.sub_re, show (-1 / 2 : ℂ).re = -(1 / 2 : ℝ) by norm_num] at hhi
      linarith
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw_re; exact lt_irrefl _ hw_re
    have hw_slit : -w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hw_re]))
    rw [← polylog_eq_boseEinsteinIntegral hs hwnorm]
    exact polylog_eq_jonquiere hw0 hwnorm hw_slit hsn
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hΩ_pc hhalf hev hz

/-! ### Global Hurwitz Zeta Functional Relation and Continuity in Weight -/

private lemma exp_sub_norm_lower_bound {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    ∃ c > 0, ∀ t : ℝ, 0 ≤ t → c * Real.exp t ≤ ‖Complex.exp (t : ℂ) - z‖ := by
  let δ : ℝ := if z.im ≠ 0 then |z.im| else 1 - z.re
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with him
    · exact abs_pos.mpr him
    · have him0 : z.im = 0 := not_not.mp him
      have hlt : z.re < 1 := by
        by_contra hge
        exact hz ⟨z.re, not_lt.mp hge, Complex.ext rfl him0.symm⟩
      linarith
  let M : ℝ := ‖z‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let c : ℝ := min (1 / 2) (δ / (2 * M))
  have hc : 0 < c := lt_min (by norm_num) (div_pos hδ (by positivity))
  refine ⟨c, hc, fun t ht ↦ ?_⟩
  have hδ_le : δ ≤ ‖Complex.exp (t : ℂ) - z‖ := by
    by_cases him : z.im ≠ 0
    · have h1 : δ = |z.im| := by dsimp only [δ]; simp [him]
      have him_eq : |(Complex.exp (t : ℂ) - z).im| = |z.im| := by
        simp [Complex.sub_im, ← Complex.ofReal_exp]
      rw [h1, ← him_eq]
      exact Complex.abs_im_le_norm _
    · have h1 : δ = 1 - z.re := by dsimp only [δ]; simp [him]
      have hre_ge : δ ≤ (Complex.exp (t : ℂ) - z).re := by
        rw [h1, Complex.sub_re, ← Complex.ofReal_exp, Complex.ofReal_re]
        linarith [Real.one_le_exp ht]
      exact hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  by_cases hexp : 2 * M ≤ Real.exp t
  · have hc1 : c ≤ 1 / 2 := min_le_left _ _
    have htri := norm_sub_norm_le (Complex.exp (t : ℂ)) z
    rw [Complex.norm_exp, Complex.ofReal_re] at htri
    calc c * Real.exp t ≤ (1 / 2) * Real.exp t := by gcongr
      _ ≤ Real.exp t - M := by linarith
      _ ≤ Real.exp t - ‖z‖ := by dsimp only [M]; linarith
      _ ≤ ‖Complex.exp (t : ℂ) - z‖ := htri
  · push Not at hexp
    have hc2 : c ≤ δ / (2 * M) := min_le_right _ _
    calc c * Real.exp t ≤ (δ / (2 * M)) * (2 * M) :=
          mul_le_mul hc2 hexp.le (Real.exp_pos t).le (by positivity)
      _ = δ := by field_simp [hM.ne']
      _ ≤ ‖Complex.exp (t : ℂ) - z‖ := hδ_le

/-- For every `z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)`, the map
`s ↦ Complex.boseEinsteinIntegral s z` is continuous on the open right half-plane `0 < s.re`. -/
theorem continuousAt_boseEinsteinIntegral_fst {s₀ z : ℂ} (hs₀ : 0 < s₀.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    ContinuousAt (fun s : ℂ ↦ boseEinsteinIntegral s z) s₀ := by
  have hΓ_ne : ∀ m : ℕ, s₀ ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ_cont : ContinuousAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) s₀ :=
    (Complex.differentiableAt_Gamma s₀ hΓ_ne).continuousAt.inv₀
      (Complex.Gamma_ne_zero_of_re_pos hs₀)
  obtain ⟨c, hc, hlow⟩ := exp_sub_norm_lower_bound hz
  let σ₁ : ℝ := s₀.re / 2
  let σ₂ : ℝ := s₀.re + 1
  let δ : ℝ := min (s₀.re / 2) 1
  have hσ₁ : 0 < σ₁ := half_pos hs₀
  have hσ₂ : 0 < σ₂ := by dsimp only [σ₂]; linarith
  have hδ : 0 < δ := lt_min hσ₁ zero_lt_one
  let F : ℂ → ℝ → ℂ := fun s t ↦ (t : ℂ) ^ (s - 1) * z / (Complex.exp (t : ℂ) - z)
  let bound : ℝ → ℝ := fun t ↦
    (‖z‖ / c) * (t ^ (σ₁ - 1) * Real.exp (-(1 * t)) + t ^ (σ₂ - 1) * Real.exp (-(1 * t)))
  have hF_meas :
      ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    have hre : 0 < s.re := by
      have h1 := (Complex.abs_re_le_norm (s - s₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
      have h2 := (abs_lt.mp h1).1
      rw [Complex.sub_re] at h2
      have hδ_le : δ ≤ s₀.re / 2 := min_le_left _ _
      linarith
    exact (integrableOn_boseEinsteinKernel hre hz).1
  have h_bound : ∀ᶠ s in 𝓝 s₀, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖F s t‖ ≤ bound t := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hre_abs := abs_lt.mp ((Complex.abs_re_le_norm (s - s₀)).trans_lt hdist)
    rw [Complex.sub_re] at hre_abs
    have hre_lo : σ₁ ≤ s.re := by
      have hδ_le : δ ≤ s₀.re / 2 := min_le_left _ _
      dsimp only [σ₁]; linarith [hre_abs.1]
    have hre_hi : s.re ≤ σ₂ := by
      have hδ_le : δ ≤ 1 := min_le_right _ _
      dsimp only [σ₂]; linarith [hre_abs.2]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht
    have htpow : t ^ (s.re - 1) ≤ t ^ (σ₁ - 1) + t ^ (σ₂ - 1) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have hle := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith : σ₁ - 1 ≤ s.re - 1)
        exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
      · have hle := Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith : s.re - 1 ≤ σ₂ - 1)
        exact hle.trans (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))
    dsimp only [F, bound]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.one_re]
    calc t ^ (s.re - 1) * ‖z‖ / ‖Complex.exp (t : ℂ) - z‖
        ≤ t ^ (s.re - 1) * ‖z‖ / (c * Real.exp t) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc (Real.exp_pos t)) (hlow t ht.le)
      _ = (‖z‖ / c) * (t ^ (s.re - 1) * Real.exp (-(1 * t))) := by
          rw [one_mul, Real.exp_neg]; ring
      _ ≤ (‖z‖ / c) * ((t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * Real.exp (-(1 * t))) := by
          gcongr
      _ = (‖z‖ / c) * (t ^ (σ₁ - 1) * Real.exp (-(1 * t)) +
            t ^ (σ₂ - 1) * Real.exp (-(1 * t))) := by ring
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hσ₁ zero_lt_one).add
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hσ₂ zero_lt_one)).const_mul (‖z‖ / c)
  have h_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun s : ℂ ↦ F s t) (𝓝 s₀) (𝓝 (F s₀ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht
    have hcp : ContinuousAt (fun s : ℂ ↦ (t : ℂ) ^ (s - 1)) s₀ :=
      continuousAt_const.cpow (continuousAt_id.sub continuousAt_const)
        (Complex.ofReal_mem_slitPlane.mpr ht)
    exact ((hcp.mul continuousAt_const).div_const _).tendsto
  have hint_cont : ContinuousAt
      (fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), F s t) s₀ :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
      hbound_int h_lim
  have hfun : (fun s : ℂ ↦ boseEinsteinIntegral s z) =
      fun s ↦ (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F s t :=
    funext fun s ↦ boseEinsteinIntegral_def s z
  rw [hfun]
  exact hΓ_cont.mul hint_cont

private lemma neg_one_cpow_mul_I_cpow_add_eq_zero (s : ℂ) :
    (-1 : ℂ) ^ s * Complex.I ^ (1 - s) + Complex.I ^ (s - 1) = 0 := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
    Complex.log_neg_one, Complex.log_I, ← Complex.exp_add]
  have h1 : (Real.pi : ℂ) * Complex.I * s + (Real.pi : ℂ) / 2 * Complex.I * (1 - s) =
      (Real.pi : ℂ) / 2 * Complex.I + (Real.pi : ℂ) / 2 * Complex.I * s := by ring
  have h2 : (Real.pi : ℂ) / 2 * Complex.I * (s - 1) =
      -((Real.pi : ℂ) * Complex.I) +
        ((Real.pi : ℂ) / 2 * Complex.I + (Real.pi : ℂ) / 2 * Complex.I * s) := by ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  ring

private lemma I_cpow_neg_mul_bracket (s : ℂ) :
    Complex.I ^ (-s) * ((-1 : ℂ) ^ s * Complex.I ^ (s - 1) + Complex.I ^ (1 - s)) =
      2 * Complex.sin ((Real.pi : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
    Complex.log_neg_one, Complex.log_I, mul_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  have h1 : (Real.pi : ℂ) / 2 * Complex.I * -s +
      ((Real.pi : ℂ) * Complex.I * s + (Real.pi : ℂ) / 2 * Complex.I * (s - 1)) =
      -((Real.pi : ℂ) / 2 * Complex.I) + (Real.pi : ℂ) * s * Complex.I := by ring
  have h2 : (Real.pi : ℂ) / 2 * Complex.I * -s + (Real.pi : ℂ) / 2 * Complex.I * (1 - s) =
      (Real.pi : ℂ) / 2 * Complex.I + -((Real.pi : ℂ) * s) * Complex.I := by ring
  have hexp1 : Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rw [h1, h2, Complex.exp_add, Complex.exp_add, hexp1, Complex.exp_pi_div_two_mul_I,
    Complex.sin]
  ring

private lemma boseEinsteinIntegral_inversion_hurwitzZeta_of_ne_nat {s z : ℂ} (hs : 0 < s.re)
    (hsn : ∀ n : ℕ, s ≠ (n : ℂ)) (hz : -z ∈ slitPlane) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (-s) * Complex.Gamma s *
        ((-1 : ℂ) ^ s * boseEinsteinIntegral s z⁻¹ + boseEinsteinIntegral s z) =
      HurwitzZeta.complexHurwitzZeta (1 - s)
        (((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ))) := by
  have hz_inv : -z⁻¹ ∈ slitPlane := by
    rw [neg_inv]
    exact inv_mem_slitPlane hz
  have hlog_inv := log_neg_inv_of_slit hz
  have hshift_eq : (((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ))) =
      jonquiereShiftMinus z := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [jonquiereShiftMinus]
    field_simp [hpi_ne]
  have hshift_inv_minus :
      1 / 2 - Complex.I * Complex.log (-z⁻¹) / (2 * (Real.pi : ℂ)) = jonquiereShiftPlus z := by
    rw [hlog_inv]
    dsimp only [jonquiereShiftPlus]
    ring
  have hshift_inv_plus :
      1 / 2 + Complex.I * Complex.log (-z⁻¹) / (2 * (Real.pi : ℂ)) = jonquiereShiftMinus z := by
    rw [hlog_inv]
    dsimp only [jonquiereShiftMinus]
    ring
  have h1 := boseEinsteinIntegral_jonquiere hs hsn hz
  have h2 := boseEinsteinIntegral_jonquiere hs hsn hz_inv
  rw [hshift_inv_minus, hshift_inv_plus] at h2
  change boseEinsteinIntegral s z = (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
      ((Complex.I : ℂ) ^ (1 - s) *
          HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus z) +
        (Complex.I : ℂ) ^ (s - 1) *
          HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftPlus z))
    at h1
  rw [h1, h2, hshift_eq]
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro hsin
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsk : s = (k : ℂ) := mul_left_cancel₀ hpi_ne (by linear_combination hk)
    have hk_pos : 0 < k := by
      have hkre : (0 : ℝ) < (k : ℝ) := by simpa [hsk] using hs
      exact_mod_cast hkre
    exact hsn k.toNat (by rw [hsk]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm)
  have h2pi_ne : 2 * (Real.pi : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h2pi_pow : (2 * (Real.pi : ℂ)) ^ (-s) * (2 * (Real.pi : ℂ)) ^ (s - 1) =
      (2 * (Real.pi : ℂ))⁻¹ := by
    rw [← Complex.cpow_add _ _ h2pi_ne, show -s + (s - 1) = -1 by ring, Complex.cpow_neg_one]
  have hcomb : (-1 : ℂ) ^ s * ((2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
        (Complex.I ^ (1 - s) * HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftPlus z) +
          Complex.I ^ (s - 1) * HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus z))) +
      (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
        (Complex.I ^ (1 - s) * HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus z) +
          Complex.I ^ (s - 1) * HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftPlus z)) =
      (2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
        (((-1 : ℂ) ^ s * Complex.I ^ (s - 1) + Complex.I ^ (1 - s)) *
          HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus z) +
        ((-1 : ℂ) ^ s * Complex.I ^ (1 - s) + Complex.I ^ (s - 1)) *
          HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftPlus z)) := by
    ring
  rw [hcomb, neg_one_cpow_mul_I_cpow_add_eq_zero s, zero_mul, add_zero, two_pi_mul_I_cpow]
  calc (2 * (Real.pi : ℂ)) ^ (-s) * Complex.I ^ (-s) * Complex.Gamma s *
        ((2 * (Real.pi : ℂ)) ^ (s - 1) * Complex.Gamma (1 - s) *
          (((-1 : ℂ) ^ s * Complex.I ^ (s - 1) + Complex.I ^ (1 - s)) *
            HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus z)))
      = ((2 * (Real.pi : ℂ)) ^ (-s) * (2 * (Real.pi : ℂ)) ^ (s - 1)) *
          (Complex.Gamma s * Complex.Gamma (1 - s)) *
          (Complex.I ^ (-s) * ((-1 : ℂ) ^ s * Complex.I ^ (s - 1) + Complex.I ^ (1 - s))) *
          HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus z) := by ring
    _ = (2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) *
          (2 * Complex.sin ((Real.pi : ℂ) * s)) *
          HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus z) := by
        rw [h2pi_pow, Complex.Gamma_mul_Gamma_one_sub s, I_cpow_neg_mul_bracket s]
    _ = HurwitzZeta.complexHurwitzZeta (1 - s) (jonquiereShiftMinus z) := by
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi_ne, hsin_ne]

/-- Jonquière's Hurwitz zeta functional relation on the slit plane for all `0 < s.re`
(including positive integers `s = 1, 2, 3, ...`):
`(2πi)^(-s) Γ(s) ((-1)^s Li_s^{BE}(z⁻¹) + Li_s^{BE}(z)) = ζ(1 - s, (π - i log(-z)) / (2π))`
for `-z ∈ Complex.slitPlane`. -/
theorem boseEinsteinIntegral_inversion_hurwitzZeta {s z : ℂ} (hs : 0 < s.re)
    (hz : -z ∈ slitPlane) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (-s) * Complex.Gamma s *
        ((-1 : ℂ) ^ s * boseEinsteinIntegral s z⁻¹ + boseEinsteinIntegral s z) =
      HurwitzZeta.complexHurwitzZeta (1 - s)
        (((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ))) := by
  by_cases hsn : ∀ n : ℕ, s ≠ (n : ℂ)
  · exact boseEinsteinIntegral_inversion_hurwitzZeta_of_ne_nat hs hsn hz
  push Not at hsn
  obtain ⟨n, hn⟩ := hsn
  have hsim : s.im = 0 := by rw [hn, Complex.natCast_im]
  let u : ℕ → ℂ := fun k ↦ s + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
  have hu_tend : Tendsto u atTop (𝓝 s) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
      simpa using h.mul tendsto_const_nhds
    simpa [u] using tendsto_const_nhds.add h0
  have hu_eq : ∀ k : ℕ,
      (2 * (Real.pi : ℂ) * Complex.I) ^ (-u k) * Complex.Gamma (u k) *
          ((-1 : ℂ) ^ u k * boseEinsteinIntegral (u k) z⁻¹ + boseEinsteinIntegral (u k) z) =
        HurwitzZeta.complexHurwitzZeta (1 - u k)
          (((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ))) := by
    intro k
    have hre : 0 < (u k).re := by simpa [u] using hs
    have hne : ∀ m : ℕ, u k ≠ (m : ℂ) := fun m hm ↦ by
      have him := congrArg Complex.im hm
      simp only [u, Complex.add_im, hsim, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
        Complex.natCast_im] at him
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      exact hpos.ne' him
    exact boseEinsteinIntegral_inversion_hurwitzZeta_of_ne_nat hre hne hz
  have hz_inv : -z⁻¹ ∈ slitPlane := by
    rw [neg_inv]
    exact inv_mem_slitPlane hz
  have hLHS_cont : ContinuousAt
      (fun w : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I) ^ (-w) * Complex.Gamma w *
        ((-1 : ℂ) ^ w * boseEinsteinIntegral w z⁻¹ + boseEinsteinIntegral w z)) s := by
    have h2piI_slit : 2 * (Real.pi : ℂ) * Complex.I ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      simp [Real.pi_ne_zero]
    have h1 : ContinuousAt (fun w : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I) ^ (-w)) s :=
      (continuousAt_const.cpow continuousAt_id.neg h2piI_slit)
    have h2 : ContinuousAt Complex.Gamma s :=
      (Complex.differentiableAt_Gamma s fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have h3 : ContinuousAt (fun w : ℂ ↦ (-1 : ℂ) ^ w) s := by
      have hfun : (fun w : ℂ ↦ (-1 : ℂ) ^ w) = fun w ↦ Complex.exp (Complex.log (-1) * w) :=
        funext fun w ↦ Complex.cpow_def_of_ne_zero (by norm_num) w
      rw [hfun]
      exact (continuous_const.mul continuous_id).cexp.continuousAt
    have h4 :=
      continuousAt_boseEinsteinIntegral_fst hs (notMem_Ici_one_of_neg_mem_slitPlane hz_inv)
    have h5 := continuousAt_boseEinsteinIntegral_fst hs (notMem_Ici_one_of_neg_mem_slitPlane hz)
    exact (h1.mul h2).mul ((h3.mul h4).add h5)
  have hRHS_cont : ContinuousAt
      (fun w : ℂ ↦ HurwitzZeta.complexHurwitzZeta (1 - w)
        (((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ)))) s := by
    have ha_re : 0 < (((Real.pi : ℂ) - Complex.I * Complex.log (-z)) /
        (2 * (Real.pi : ℂ))).re := by
      have heq : ((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ)) =
          jonquiereShiftMinus z := by
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        dsimp only [jonquiereShiftMinus]
        field_simp [hpi_ne]
      rw [heq]
      exact (jonquiereShiftMinus_re_mem_Ioo hz).1
    have hs1 : 1 - s ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re] at hre
      linarith
    exact (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos ha_re hs1).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt
  exact tendsto_nhds_unique ((hLHS_cont.tendsto.comp hu_tend).congr fun k ↦ hu_eq k)
    (hRHS_cont.tendsto.comp hu_tend)

/-! ### Integer-Weight Specializations and Concrete Witnesses -/

/-- Specialization of `Complex.boseEinsteinIntegral_inversion_hurwitzZeta` at `s = 1`:
`boseEinsteinIntegral 1 z - boseEinsteinIntegral 1 z⁻¹ = -Complex.log (-z)` for every
`-z ∈ Complex.slitPlane`. -/
theorem boseEinsteinIntegral_one_sub_inv {z : ℂ} (hz : -z ∈ slitPlane) :
    boseEinsteinIntegral 1 z - boseEinsteinIntegral 1 z⁻¹ = -Complex.log (-z) := by
  have h := boseEinsteinIntegral_inversion_hurwitzZeta (s := 1) (by norm_num) hz
  rw [show (1 : ℂ) - 1 = 0 by ring, HurwitzZeta.complexHurwitzZeta_zero_left,
    Complex.Gamma_one, mul_one, Complex.cpow_one, Complex.cpow_neg_one] at h
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
  have h1 : -boseEinsteinIntegral 1 z⁻¹ + boseEinsteinIntegral 1 z =
      (2 * (Real.pi : ℂ) * Complex.I) *
        (1 / 2 - ((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ))) := by
    have hmul := congrArg (fun w : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I) * w) h
    rw [← mul_assoc, mul_inv_cancel₀ h2piI_ne, one_mul, neg_one_mul] at hmul
    exact hmul
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) *
      (1 / 2 - ((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ))) =
      -Complex.log (-z) := by
    field_simp [hpi_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h2] at h1
  linear_combination h1

/-- Complex weight-one closed form on the full slit plane `(Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ`:
`Complex.boseEinsteinIntegral 1 z = -Complex.log (1 - z)`. -/
theorem boseEinsteinIntegral_one_eq_neg_log {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    boseEinsteinIntegral 1 z = -Complex.log (1 - z) := by
  let Ω : Set ℂ := (Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ
  have hΩ_star : StarConvex ℝ (0 : ℂ) Ω := by
    intro w hw a b ha hb hab hmem
    rcases hmem with ⟨r, hr, hwr⟩
    rw [Set.mem_Ici] at hr
    rcases eq_or_lt_of_le hb with rfl | hb0
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp only [one_smul, zero_smul, add_zero] at hwr
      have h0 : (r : ℂ) = 0 := hwr
      have hr0 : r = 0 := Complex.ofReal_eq_zero.mp h0
      linarith
    · apply hw
      refine ⟨r / b, ?_, ?_⟩
      · rw [Set.mem_Ici, le_div_iff₀ hb0]
        have : b ≤ 1 := by linarith
        linarith
      · have hw_eq : (a • (0 : ℂ) + b • w) = ((b : ℂ) * w) := by
          rw [smul_zero, zero_add, Complex.real_smul]
        rw [hw_eq] at hwr
        have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
        rw [Complex.ofReal_div, hwr, mul_div_cancel_left₀ _ hbC]
  have h0_mem : (0 : ℂ) ∈ Ω := fun ⟨r, hr, h0⟩ ↦ by
    have hr0 : r = 0 := Complex.ofReal_eq_zero.mp h0
    linarith [Set.mem_Ici.mp hr]
  have hΩ_pc : IsPreconnected Ω :=
    (hΩ_star.isPathConnected h0_mem).isConnected.isPreconnected
  have h1z : ∀ w ∈ Ω, 1 - w ∈ slitPlane := by
    intro w hw
    rw [Complex.mem_slitPlane_iff]
    by_cases him : w.im = 0
    · left
      have hlt : w.re < 1 := by
        by_contra hge
        exact hw ⟨w.re, not_lt.mp hge, Complex.ext rfl him.symm⟩
      rw [Complex.sub_re, Complex.one_re]
      linarith
    · right
      simp [him]
  have hL : AnalyticOnNhd ℂ (boseEinsteinIntegral 1) Ω :=
    analyticOnNhd_boseEinsteinIntegral (by norm_num)
  have hR : AnalyticOnNhd ℂ (fun w : ℂ ↦ -Complex.log (1 - w)) Ω :=
    ((analyticOnNhd_const.sub analyticOnNhd_id).clog h1z).neg
  have hev : boseEinsteinIntegral 1 =ᶠ[𝓝 (0 : ℂ)] fun w ↦ -Complex.log (1 - w) := by
    refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self zero_lt_one)) fun w hw ↦ ?_
    have hwn : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [← polylog_eq_boseEinsteinIntegral (by norm_num) hwn, polylog_one_eq hwn]
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hΩ_pc h0_mem hev hz

private lemma eval_bernoulli_two_complex (a : ℂ) :
    ((Polynomial.bernoulli 2).map (algebraMap ℚ ℂ)).eval a = a ^ 2 - a + 1 / 6 := by
  rw [Polynomial.bernoulli_def 2, Polynomial.map_sum, Polynomial.eval_finsetSum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
    Rat.smul_one_eq_cast]
  have hb0 : _root_.bernoulli 0 = 1 := by simp
  have hb1 : _root_.bernoulli 1 = -1 / 2 := by rw [_root_.bernoulli_one]
  have hb2 : _root_.bernoulli 2 = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
  rw [Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by decide, hb0, hb1, hb2]
  norm_num
  ring

/-- Euler's weight-two inversion formula derived from Jonquière's Hurwitz zeta relation:
`boseEinsteinIntegral 2 z + boseEinsteinIntegral 2 z⁻¹ = -π^2 / 6 - (1 / 2) * (log (-z))^2`
for all `-z ∈ Complex.slitPlane`. -/
theorem boseEinsteinIntegral_two_add_inv {z : ℂ} (hz : -z ∈ slitPlane) :
    boseEinsteinIntegral 2 z + boseEinsteinIntegral 2 z⁻¹ =
      -(Real.pi : ℂ) ^ 2 / 6 - (1 / 2 : ℂ) * (Complex.log (-z)) ^ 2 := by
  have h := boseEinsteinIntegral_inversion_hurwitzZeta (s := 2) (by norm_num) hz
  have hΓ2 : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 1]
    norm_num
  rw [show (1 : ℂ) - 2 = -(1 : ℕ) by norm_num, HurwitzZeta.complexHurwitzZeta_neg_nat 1,
    Nat.cast_one, eval_bernoulli_two_complex, hΓ2, mul_one,
    show (-1 : ℂ) ^ (2 : ℂ) = 1 by norm_num, one_mul,
    show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast] at h
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
    rw [mul_pow, mul_pow, Complex.I_sq]; ring
  rw [hsq] at h
  have h4pi_ne : -4 * (Real.pi : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi_ne)
  have hmul := congrArg (fun w : ℂ ↦ (-4 * (Real.pi : ℂ) ^ 2) * w) h
  rw [← mul_assoc, mul_inv_cancel₀ h4pi_ne, one_mul] at hmul
  have hRHS : (-4 * (Real.pi : ℂ) ^ 2) * (-1 / ((1 : ℂ) + 1) *
      ((((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ))) ^ 2 -
        ((Real.pi : ℂ) - Complex.I * Complex.log (-z)) / (2 * (Real.pi : ℂ)) + 1 / 6)) =
      -(Real.pi : ℂ) ^ 2 / 6 - (1 / 2 : ℂ) * (Complex.log (-z)) ^ 2 := by
    field_simp [hpi_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hRHS] at hmul
  linear_combination hmul

/-- Concrete check of Jonquière's Hurwitz zeta inversion formula at `s = 2`, `z = -1`:
both sides equal `HurwitzZeta.complexHurwitzZeta (-1) (1 / 2) = 1 / 24`. -/
theorem boseEinsteinIntegral_inversion_hurwitzZeta_two_neg_one :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (-2 : ℂ) * Complex.Gamma 2 *
        ((-1 : ℂ) ^ (2 : ℂ) * boseEinsteinIntegral 2 (-1)⁻¹ + boseEinsteinIntegral 2 (-1)) =
      (1 / 24 : ℂ) := by
  have hz : -(-1 : ℂ) ∈ slitPlane := by simp
  have h := boseEinsteinIntegral_inversion_hurwitzZeta (s := 2) (by norm_num) hz
  rw [neg_neg, Complex.log_one, mul_zero, sub_zero] at h
  have harg : (Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = 1 / 2 := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi_ne]
  have hΓ2 : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 1]
    norm_num
  rw [harg, show (1 : ℂ) - 2 = -(1 : ℕ) by norm_num,
    HurwitzZeta.complexHurwitzZeta_neg_nat 1 (1 / 2), eval_bernoulli_two_complex] at h
  norm_num at h
  simpa [hΓ2] using h

/-- Explicit evaluation of `Complex.boseEinsteinIntegral 2 (-1) = -(Real.pi : ℂ) ^ 2 / 12`
obtained from Jonquière's inversion formula. -/
theorem boseEinsteinIntegral_two_neg_one :
    boseEinsteinIntegral 2 (-1) = -(Real.pi : ℂ) ^ 2 / 12 := by
  have hz : -(-1 : ℂ) ∈ slitPlane := by simp
  have h := boseEinsteinIntegral_two_add_inv hz
  rw [inv_neg, inv_one, neg_neg, Complex.log_one] at h
  linear_combination h / 2

/-- Alternating Basel evaluation of `Complex.polylog 2 (-1) = -(Real.pi : ℂ) ^ 2 / 12`,
obtained via continuity on the closed unit disc from `Complex.boseEinsteinIntegral 2 (-1)`. -/
theorem polylog_two_neg_one :
    Complex.polylog 2 (-1) = -(Real.pi : ℂ) ^ 2 / 12 := by
  have hcont_poly : ContinuousOn (polylog (2 : ℂ)) (Metric.closedBall (0 : ℂ) 1) := by
    have hfun : polylog (2 : ℂ) = fun w ↦ ∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℂ) ^ (2 : ℂ)) :=
      funext (polylog_def 2)
    rw [hfun]
    have hu : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ (-2 : ℝ) := by
      have hb : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 : ℝ) :=
        Real.summable_one_div_nat_rpow.mpr one_lt_two
      refine ((summable_nat_add_iff 1).2 hb).congr fun n ↦ ?_
      rw [one_div, Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
    refine continuousOn_tsum (fun n ↦ ((continuous_pow (n + 1)).div_const _).continuousOn)
      hu fun n w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [norm_div, norm_pow, show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn, show (2 : ℂ).re = (2 : ℝ) by norm_num,
      div_eq_mul_inv, ← Real.rpow_neg hn.le]
    calc ‖w‖ ^ (n + 1) * (n + 1 : ℝ) ^ (-2 : ℝ)
        ≤ 1 * (n + 1 : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg w) hw) (by positivity)
      _ = (n + 1 : ℝ) ^ (-2 : ℝ) := one_mul _
  have hcont_be : ContinuousAt (boseEinsteinIntegral 2) (-1) :=
    (analyticOnNhd_boseEinsteinIntegral (by norm_num) (-1)
      (notMem_Ici_one_of_neg_mem_slitPlane (by simp))).continuousAt
  let seq : ℕ → ℂ := fun k ↦ ((-(1 - ((k : ℝ) + 2)⁻¹) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝 (-1 : ℂ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun k : ℕ ↦ -(1 - ((k : ℝ) + 2)⁻¹)) atTop (𝓝 (-1 : ℝ)) := by
      simpa using (tendsto_const_nhds.sub h0).neg
    simpa only [seq, Function.comp_def, Complex.ofReal_neg, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hseq_ball : ∀ k : ℕ, ‖seq k‖ < 1 := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    have hle : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    dsimp only [seq]
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith)]
    linarith
  have hseq_within : Tendsto seq atTop (𝓝[Metric.closedBall (0 : ℂ) 1] (-1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
      (Eventually.of_forall fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hseq_ball k).le)
  have hlim_poly : Tendsto (fun k : ℕ ↦ polylog 2 (seq k)) atTop (𝓝 (polylog 2 (-1))) :=
    (hcont_poly.continuousWithinAt (by simp)).tendsto.comp hseq_within
  have hlim_be : Tendsto (fun k : ℕ ↦ boseEinsteinIntegral 2 (seq k)) atTop
      (𝓝 (boseEinsteinIntegral 2 (-1))) :=
    hcont_be.tendsto.comp hseq_tend
  have heq : ∀ k : ℕ, polylog 2 (seq k) = boseEinsteinIntegral 2 (seq k) :=
    fun k ↦ polylog_eq_boseEinsteinIntegral (by norm_num) (hseq_ball k)
  have heq_lim := tendsto_nhds_unique (hlim_poly.congr heq) hlim_be
  exact heq_lim.trans boseEinsteinIntegral_two_neg_one

end Complex
