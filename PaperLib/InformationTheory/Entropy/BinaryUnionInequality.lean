/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Boppana's Binary Entropy Inequality and Product-Union Coupling Bounds

This module establishes Boppana's sharp binary-entropy inequality for products and unions of
independent Bernoulli random variables, together with conditional chain-rule, fiber-support, and
product-coupling inequalities for discrete Shannon entropy:

1. **Boppana's binary entropy inequality** (`goldenHalf_mul_binEntropy_add_le_binEntropy_mul`,
   `goldenHalf_mul_binEntropy_union_le`): for all `x, y ∈ Set.Icc (0 : ℝ) 1`,
   `((Real.sqrt 5 + 1) / 4) * (x * Real.binEntropy y + y * Real.binEntropy x) ≤`
   `Real.binEntropy (x * y)` and its complementary union form for `x + y - x * y`.
2. **Conditional chain rule and fiber-support bounds** (`condEntropyRVReal_pi_fin`,
   `condEntropyRVReal_le_sum_mul_log_card`, `goldenHalf_mul_condEntropyRVReal_prod_and`): the
   `n`-variable conditional chain rule, fiber support-cardinality upper bound on conditional Shannon
   entropy, and product-measure Gilmer–Boppana coupling inequality.
3. **Threshold inequality for `m₀ + m₁ ≥ 28`** (`unionSplitEntropy_threshold`): sharp log-weight
   strict inequality driving the `k = 2` union-closed entropy contradiction for `28 ≤ #ℱ`.

## Main declarations

* `InformationTheory.goldenHalf_mul_binEntropy_add_le_binEntropy_mul`,
  `InformationTheory.goldenHalf_mul_binEntropy_union_le`: Boppana's binary-entropy inequalities.
* `InformationTheory.condEntropyRVReal_pi_fin`: `n`-variable conditional Shannon chain rule.
* `InformationTheory.condEntropyRVReal_le_sum_mul_log_card`: fiber support-cardinality upper bound.
* `InformationTheory.goldenHalf_mul_condEntropyRVReal_prod_and`: Gilmer–Boppana product-measure
  conditional entropy lower bound.
* `InformationTheory.unionSplitEntropy_threshold`: strict log-split inequality for `28 ≤ m₀ + m₁`.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace InformationTheory

section BoppanaHelpers

private noncomputable def phi : ℝ := (Real.sqrt 5 + 1) / 2

private noncomputable def uZero : ℝ := (Real.sqrt 5 - 1) / 2

private lemma sq_sqrt_five : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma sqrt_five_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_five_gt_two_two : (2.2 : ℝ) < Real.sqrt 5 := by
  refine Real.lt_sqrt_of_sq_lt ?_; norm_num

private lemma sqrt_five_gt_d3 : (2.236 : ℝ) < Real.sqrt 5 := by
  refine Real.lt_sqrt_of_sq_lt ?_; norm_num

private lemma sqrt_five_lt_d3 : Real.sqrt 5 < (2.237 : ℝ) := by
  refine Real.sqrt_lt' (by norm_num) |>.mpr ?_; norm_num

private lemma sqrt_five_gt_d7 : (2.2360679 : ℝ) < Real.sqrt 5 := by
  refine Real.lt_sqrt_of_sq_lt ?_; norm_num

private lemma sqrt_five_lt_d7 : Real.sqrt 5 < (2.2360680 : ℝ) := by
  refine Real.sqrt_lt' (by norm_num) |>.mpr ?_; norm_num

private lemma phi_mul_uZero : phi * uZero = 1 := by
  dsimp [phi, uZero]
  nlinarith [sq_sqrt_five]

private lemma phi_sq_eq : phi ^ 2 = phi + 1 := by
  dsimp [phi]
  nlinarith [sq_sqrt_five]

private lemma uZero_sq_eq : uZero ^ 2 = 1 - uZero := by
  dsimp [uZero]
  nlinarith [sq_sqrt_five]

private lemma uZero_pos : 0 < uZero := by
  dsimp [uZero]; linarith [sqrt_five_gt_two_two]

private lemma uZero_lt_one : uZero < 1 := by
  dsimp [uZero]; linarith [sqrt_five_lt_d3]

private lemma phi_pos : 0 < phi := by
  dsimp [phi]; linarith [sqrt_five_pos]

private lemma phi_gt_eight_fifths : (8 / 5 : ℝ) < phi := by
  dsimp [phi]; linarith [sqrt_five_gt_d3]

private lemma concaveOn_neg_of_root_left {f : ℝ → ℝ} {a r b : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (har : a < r) (hrb : r < b)
    (hr : f r = 0) (hb : 0 ≤ f b) :
    ∀ u ∈ Icc a r, f u ≤ 0 := by
  intro u hu
  rcases eq_or_lt_of_le hu.2 with rfl | hur
  · exact hr.le
  · have hbu : b - u ≠ 0 := by linarith
    have ht0 : 0 ≤ (b - r) / (b - u) := div_nonneg (by linarith) (by linarith)
    have h1t0 : 0 ≤ (r - u) / (b - u) := div_nonneg (by linarith) (by linarith)
    have hsum : (b - r) / (b - u) + (r - u) / (b - u) = 1 := by
      rw [← add_div, div_eq_iff hbu]; ring
    have hcomb : ((b - r) / (b - u)) • u + ((r - u) / (b - u)) • b = r := by
      simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div, div_eq_iff hbu]; ring
    have hc := hf.2 ⟨hu.1, hu.2.trans hrb.le⟩ ⟨har.le.trans hrb.le, le_rfl⟩ ht0 h1t0 hsum
    rw [hcomb, hr] at hc; simp only [smul_eq_mul] at hc
    have ht_pos : 0 < (b - r) / (b - u) := div_pos (by linarith) (by linarith)
    exact nonpos_of_mul_nonpos_right (by nlinarith [mul_nonneg h1t0 hb]) ht_pos

private lemma concaveOn_nonneg_of_root_right {f : ℝ → ℝ} {a r b : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (har : a < r) (hrb : r < b)
    (hr : f r = 0) (hb : 0 ≤ f b) :
    ∀ u ∈ Icc r b, 0 ≤ f u := by
  intro u hu
  have hbr : b - r ≠ 0 := by linarith
  have ht0 : 0 ≤ (b - u) / (b - r) := div_nonneg (by linarith [hu.2]) (by linarith)
  have h1t0 : 0 ≤ (u - r) / (b - r) := div_nonneg (by linarith [hu.1]) (by linarith)
  have hsum : (b - u) / (b - r) + (u - r) / (b - r) = 1 := by
    rw [← add_div, div_eq_iff hbr]; ring
  have hcomb : ((b - u) / (b - r)) • r + ((u - r) / (b - r)) • b = u := by
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div, div_eq_iff hbr]; ring
  have hc := hf.2 ⟨har.le, hrb.le⟩ ⟨har.le.trans hrb.le, le_rfl⟩ ht0 h1t0 hsum
  rw [hcomb, hr, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hc
  exact (mul_nonneg h1t0 hb).trans hc

private lemma concaveOn_nonneg_of_root_left {f : ℝ → ℝ} {a r b : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (har : a < r) (hrb : r < b)
    (ha : 0 ≤ f a) (hr : f r = 0) :
    ∀ u ∈ Icc a r, 0 ≤ f u := by
  intro u hu
  have hra : r - a ≠ 0 := by linarith
  have ht0 : 0 ≤ (r - u) / (r - a) := div_nonneg (by linarith [hu.2]) (by linarith)
  have h1t0 : 0 ≤ (u - a) / (r - a) := div_nonneg (by linarith [hu.1]) (by linarith)
  have hsum : (r - u) / (r - a) + (u - a) / (r - a) = 1 := by
    rw [← add_div, div_eq_iff hra]; ring
  have hcomb : ((r - u) / (r - a)) • a + ((u - a) / (r - a)) • r = u := by
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div, div_eq_iff hra]; ring
  have hc := hf.2 ⟨le_rfl, har.le.trans hrb.le⟩ ⟨har.le, hrb.le⟩ ht0 h1t0 hsum
  rw [hcomb, hr, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hc
  exact (mul_nonneg ht0 ha).trans hc

private lemma concaveOn_nonpos_of_root_right {f : ℝ → ℝ} {a r b : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (har : a < r) (hrb : r < b)
    (ha : 0 ≤ f a) (hr : f r = 0) :
    ∀ u ∈ Icc r b, f u ≤ 0 := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hru
  · exact hr.le
  · have hua : u - a ≠ 0 := by linarith
    have ht0 : 0 ≤ (u - r) / (u - a) := div_nonneg (by linarith) (by linarith)
    have h1t0 : 0 ≤ (r - a) / (u - a) := div_nonneg (by linarith) (by linarith)
    have hsum : (u - r) / (u - a) + (r - a) / (u - a) = 1 := by
      rw [← add_div, div_eq_iff hua]; ring
    have hcomb : ((u - r) / (u - a)) • a + ((r - a) / (u - a)) • u = r := by
      simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div, div_eq_iff hua]; ring
    have hc := hf.2 ⟨le_rfl, har.le.trans hrb.le⟩ ⟨har.le.trans hu.1, hu.2⟩ ht0 h1t0 hsum
    rw [hcomb, hr] at hc; simp only [smul_eq_mul] at hc
    have h1t_pos : 0 < (r - a) / (u - a) := div_pos (by linarith) (by linarith)
    exact nonpos_of_mul_nonpos_right (by nlinarith [mul_nonneg ht0 ha]) h1t_pos

private noncomputable def boppanaQ (u : ℝ) : ℝ :=
  -4 * (1 + u ^ 2) + phi * (2 - u) * (1 + u) ^ 2

private lemma boppanaQ_concaveOn : ConcaveOn ℝ (Icc 0 1) boppanaQ := by
  let Q' : ℝ → ℝ := fun u ↦ -8 * u + phi * (3 - 3 * u ^ 2)
  let Q'' : ℝ → ℝ := fun u ↦ -8 - 6 * phi * u
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) (f' := Q') (f'' := Q'')
    ?_ ?_ ?_ ?_
  · unfold boppanaQ; fun_prop
  · intro u _
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by simp)
    have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * u ^ 2) u :=
      (hasDerivAt_pow 3 u).congr_deriv (by simp)
    have hA := ((hasDerivAt_const u 1).add hp2).const_mul (-4)
    have hB := (((hasDerivAt_const u 2).add ((hasDerivAt_id' u).const_mul 3)).sub
      hp3).const_mul phi
    have h1 : HasDerivAt (fun x : ℝ ↦ -4 * (1 + x ^ 2) + phi * (2 + 3 * x - x ^ 3))
        (Q' u) u :=
      (hA.add hB).congr_deriv (by dsimp only [Q']; ring)
    have heq : boppanaQ = fun x : ℝ ↦ -4 * (1 + x ^ 2) + phi * (2 + 3 * x - x ^ 3) := by
      ext x; dsimp [boppanaQ]; ring
    rw [heq]
    exact h1.hasDerivWithinAt
  · intro u _
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by simp)
    have h1 := ((hasDerivAt_id' u).const_mul (-8)).add
      (((hasDerivAt_const u 3).sub (hp2.const_mul 3)).const_mul phi)
    change HasDerivWithinAt (fun x : ℝ ↦ -8 * x + phi * (3 - 3 * x ^ 2))
      (Q'' u) (interior (Icc 0 1)) u
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    dsimp only [Q'']; ring
  · intro u hu; rw [interior_Icc] at hu; dsimp [Q'']; nlinarith [hu.1, phi_pos]

private lemma boppanaQ_concaveOn_sub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ConcaveOn ℝ (Icc a b) boppanaQ :=
  ⟨convex_Icc a b, fun _ hx _ hy _ _ ht0 h1t0 hsum ↦
    boppanaQ_concaveOn.2 ⟨ha.trans hx.1, hx.2.trans hb⟩
      ⟨ha.trans hy.1, hy.2.trans hb⟩ ht0 h1t0 hsum⟩

private lemma boppanaQ_zero_neg : boppanaQ 0 < 0 := by
  dsimp [boppanaQ, phi]; nlinarith [sqrt_five_lt_d3]

private lemma boppanaQ_one_neg : boppanaQ 1 < 0 := by
  dsimp [boppanaQ, phi]; nlinarith [sqrt_five_lt_d3]

private lemma boppanaQ_nine_tenths_neg : boppanaQ (9 / 10) < 0 := by
  dsimp [boppanaQ, phi]; nlinarith [sqrt_five_lt_d3]

private lemma boppanaQ_uZero_pos : 0 < boppanaQ uZero := by
  have hu2 : uZero ^ 2 = 1 - uZero := uZero_sq_eq
  have hp2 : phi ^ 2 = phi + 1 := phi_sq_eq
  have hval : boppanaQ uZero = -11 + 7 * phi := by
    dsimp [boppanaQ]
    have h1 : (2 - uZero) * (1 + uZero) ^ 2 = 2 + phi := by
      have : (1 + uZero) ^ 2 = 2 + uZero := by linarith
      calc (2 - uZero) * (1 + uZero) ^ 2 = (2 - uZero) * (2 + uZero) := by rw [this]
        _ = 4 - uZero ^ 2 := by ring
        _ = 3 + uZero := by linarith [hu2]
        _ = 2 + phi := by dsimp [uZero, phi]; ring
    have hu_eq : uZero = phi - 1 := by dsimp [uZero, phi]; ring
    calc -4 * (1 + uZero ^ 2) + phi * (2 - uZero) * (1 + uZero) ^ 2
        = -4 * (2 - uZero) + phi * ((2 - uZero) * (1 + uZero) ^ 2) := by rw [hu2]; ring
      _ = -8 + 4 * (phi - 1) + (2 * phi + phi ^ 2) := by rw [h1, hu_eq]; ring
      _ = -11 + 7 * phi := by linarith [hp2]
  rw [hval]; dsimp [phi]; nlinarith [sqrt_five_gt_two_two]

private noncomputable def boppanaP (u : ℝ) : ℝ :=
  2 * Real.log (1 - u ^ 2) - phi * u * Real.log (1 - u)

private noncomputable def boppanaP' (u : ℝ) : ℝ :=
  -4 * u / (1 - u ^ 2) - phi * Real.log (1 - u) + phi * u / (1 - u)

private lemma hasDerivAt_boppanaP {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt boppanaP (boppanaP' u) u := by
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have h1u : 1 - u ≠ 0 := by linarith
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
    (hasDerivAt_pow 2 u).congr_deriv (by simp)
  change HasDerivAt (fun x : ℝ ↦ 2 * Real.log (1 - x ^ 2) - phi * x * Real.log (1 - x)) _ u
  have hA := (((hasDerivAt_const u 1).sub hp2).log h1u2).const_mul 2
  have hsub := ((hasDerivAt_id' u).const_sub 1).log h1u
  have hB := ((hasDerivAt_id' u).const_mul phi).mul hsub
  refine (hA.sub hB).congr_deriv ?_
  dsimp [boppanaP']; ring

private lemma hasDerivAt_boppanaP' {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt boppanaP' (boppanaQ u / (1 - u ^ 2) ^ 2) u := by
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have h1u : 1 - u ≠ 0 := by linarith
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
    (hasDerivAt_pow 2 u).congr_deriv (by simp)
  change HasDerivAt
    (fun x : ℝ ↦ -4 * x / (1 - x ^ 2) - phi * Real.log (1 - x) + phi * x / (1 - x)) _ u
  have hA := ((hasDerivAt_id' u).const_mul (-4)).div ((hasDerivAt_const u 1).sub hp2) h1u2
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
    ((hasDerivAt_id' u).const_sub 1).congr_deriv (by ring)
  have hB := (hsub.log h1u).const_mul phi
  have hC := ((hasDerivAt_id' u).const_mul phi).div hsub h1u
  refine ((hA.sub hB).add hC).congr_deriv ?_
  dsimp [boppanaQ]
  have hfac : (1 - u ^ 2) ^ 2 = (1 - u) ^ 2 * (1 + u) ^ 2 := by ring
  rw [hfac]; have h1pu : 1 + u ≠ 0 := by linarith
  field_simp; ring

private lemma boppanaP_zero : boppanaP 0 = 0 := by simp [boppanaP]

private lemma boppanaP'_zero : boppanaP' 0 = 0 := by simp [boppanaP']

private lemma boppanaP_uZero : boppanaP uZero = 0 := by
  have hu2 : 1 - uZero ^ 2 = uZero := by linarith [uZero_sq_eq]
  have hu1 : 1 - uZero = uZero ^ 2 := by linarith [uZero_sq_eq]
  rw [boppanaP, hu2, hu1, Real.log_pow, Nat.cast_ofNat]
  have : phi * uZero = 1 := phi_mul_uZero
  calc 2 * Real.log uZero - phi * uZero * (2 * Real.log uZero)
      = 2 * Real.log uZero - 1 * (2 * Real.log uZero) := by rw [this]
    _ = 0 := by ring

private lemma boppanaP'_uZero_pos : 0 < boppanaP' uZero := by
  have hu2 : 1 - uZero ^ 2 = uZero := by linarith [uZero_sq_eq]
  have hu1 : 1 - uZero = uZero ^ 2 := by linarith [uZero_sq_eq]
  have hpu : phi * uZero = 1 := phi_mul_uZero
  have hp2 : phi ^ 2 = phi + 1 := phi_sq_eq
  have hlog : -Real.log uZero = Real.log phi := by
    rw [← Real.log_inv, show uZero⁻¹ = phi by
      rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hpu]
  have hid : boppanaP' uZero = phi - 3 + 2 * phi * Real.log phi := by
    dsimp [boppanaP']; rw [hu2, hu1, Real.log_pow, Nat.cast_ofNat]
    have := uZero_pos.ne'
    have h4 : -4 * uZero / uZero = -4 := by field_simp
    have hinv : phi * uZero / uZero ^ 2 = phi ^ 2 := by
      calc phi * uZero / uZero ^ 2 = 1 / uZero ^ 2 := by rw [hpu]
        _ = (phi * uZero) ^ 2 / uZero ^ 2 := by rw [hpu, one_pow]
        _ = phi ^ 2 := by field_simp
    rw [h4, hinv]
    calc -4 - phi * (2 * Real.log uZero) + phi ^ 2
        = -4 + 2 * phi * (-Real.log uZero) + (phi + 1) := by rw [hp2]; ring
      _ = phi - 3 + 2 * phi * Real.log phi := by rw [hlog]; ring
  rw [hid]
  have hlog_lb : (0.47 : ℝ) < Real.log phi := by
    have hlog85 : (0.47 : ℝ) < Real.log (8 / 5) := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
    exact hlog85.trans (Real.log_lt_log (by norm_num) phi_gt_eight_fifths)
  have hphi_lb : (1.618 : ℝ) < phi := by dsimp [phi]; linarith [sqrt_five_gt_d3]
  nlinarith

private lemma boppanaP_ninetyNine_neg : boppanaP (99 / 100) < 0 := by
  dsimp [boppanaP]
  have h2 : Real.log (1 - (99 / 100 : ℝ) ^ 2) < Real.log (2 / 100) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h2' : Real.log (2 / 100 : ℝ) = Real.log 2 - 2 * (Real.log 2 + Real.log 5) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_ofNat, Real.log_ten_eq]
  have h3 : Real.log (1 - 99 / 100 : ℝ) = -2 * (Real.log 2 + Real.log 5) := by
    rw [show (1 - 99 / 100 : ℝ) = (10 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow,
      Int.cast_neg, Int.cast_ofNat, Real.log_ten_eq]
  have hphi_ub : phi < (1.619 : ℝ) := by dsimp [phi]; linarith [sqrt_five_lt_d3]
  have hlog2_ub : Real.log 2 < 0.694 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog2_lb : 0.693 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog5_lb : 1.609 < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have hpos_log : 0 < Real.log 2 + Real.log 5 := by linarith
  nlinarith [phi_pos]

private lemma boppanaP_nonpos_on_left :
    ∀ u ∈ Icc 0 uZero, boppanaP u ≤ 0 := by
  have hex_r1 : ∃ r₁ ∈ Ioo 0 uZero, boppanaQ r₁ = 0 := by
    have hcont : ContinuousOn boppanaQ (Icc 0 uZero) := by unfold boppanaQ; fun_prop
    have hmem : (0 : ℝ) ∈ Icc (boppanaQ 0) (boppanaQ uZero) :=
      ⟨boppanaQ_zero_neg.le, boppanaQ_uZero_pos.le⟩
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc uZero_pos.le hcont hmem
    refine ⟨r₁, ⟨lt_of_le_of_ne hr₁_mem.1 ?_, lt_of_le_of_ne hr₁_mem.2 ?_⟩, hr₁_eq⟩
    · rintro rfl; linarith [boppanaQ_zero_neg]
    · rintro rfl; linarith [boppanaQ_uZero_pos]
  obtain ⟨r₁, ⟨hr₁_pos, hr₁_lt⟩, hr₁_eq⟩ := hex_r1
  have hQ_sub := boppanaQ_concaveOn_sub le_rfl uZero_lt_one.le
  have hQ_neg : ∀ u ∈ Icc 0 r₁, boppanaQ u ≤ 0 :=
    concaveOn_neg_of_root_left hQ_sub hr₁_pos hr₁_lt hr₁_eq boppanaQ_uZero_pos.le
  have hQ_pos : ∀ u ∈ Icc r₁ uZero, 0 ≤ boppanaQ u :=
    concaveOn_nonneg_of_root_right hQ_sub hr₁_pos hr₁_lt hr₁_eq boppanaQ_uZero_pos.le
  have hp'_anti : AntitoneOn boppanaP' (Icc 0 r₁) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r₁)
    · intro u hu
      exact (hasDerivAt_boppanaP' (by linarith [hu.1])
        (hu.2.trans_lt (hr₁_lt.trans uZero_lt_one))).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_boppanaP' (by linarith [hu.1])
        (hu.2.trans (hr₁_lt.trans uZero_lt_one))).hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact div_nonpos_of_nonpos_of_nonneg (hQ_neg u ⟨hu.1.le, hu.2.le⟩) (sq_nonneg _)
  have hp'_nonpos : ∀ u ∈ Icc 0 r₁, boppanaP' u ≤ 0 := fun u hu ↦ by
    simpa [boppanaP'_zero] using hp'_anti ⟨le_rfl, hr₁_pos.le⟩ hu hu.1
  have hp_anti : AntitoneOn boppanaP (Icc 0 r₁) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r₁)
    · intro u hu
      exact (hasDerivAt_boppanaP (by linarith [hu.1])
        (hu.2.trans_lt (hr₁_lt.trans uZero_lt_one))).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_boppanaP (by linarith [hu.1])
        (hu.2.trans (hr₁_lt.trans uZero_lt_one))).hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu; exact hp'_nonpos u ⟨hu.1.le, hu.2.le⟩
  have hp_r₁ : boppanaP r₁ ≤ 0 := by
    simpa [boppanaP_zero] using hp_anti ⟨le_rfl, hr₁_pos.le⟩ ⟨hr₁_pos.le, le_rfl⟩ hr₁_pos.le
  have hp_conv : ConvexOn ℝ (Icc r₁ uZero) boppanaP := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc r₁ uZero) (f' := boppanaP')
      (f'' := fun u ↦ boppanaQ u / (1 - u ^ 2) ^ 2)
    · intro u hu
      exact (hasDerivAt_boppanaP (by linarith [hr₁_pos, hu.1])
        (hu.2.trans_lt uZero_lt_one)).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_boppanaP (by linarith [hr₁_pos, hu.1])
        (hu.2.trans uZero_lt_one)).hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_boppanaP' (by linarith [hr₁_pos, hu.1])
        (hu.2.trans uZero_lt_one)).hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact div_nonneg (hQ_pos u ⟨hu.1.le, hu.2.le⟩) (sq_nonneg _)
  intro u hu
  rcases le_total u r₁ with hur₁ | hr₁u
  · simpa [boppanaP_zero] using hp_anti ⟨le_rfl, hr₁_pos.le⟩ ⟨hu.1, hur₁⟩ hu.1
  · have hden : uZero - r₁ ≠ 0 := by linarith
    have ht0 : 0 ≤ (uZero - u) / (uZero - r₁) := div_nonneg (by linarith [hu.2]) (by linarith)
    have h1t0 : 0 ≤ (u - r₁) / (uZero - r₁) := div_nonneg (by linarith) (by linarith)
    have hsum : (uZero - u) / (uZero - r₁) + (u - r₁) / (uZero - r₁) = 1 := by
      rw [← add_div, div_eq_iff hden]; ring
    have hcomb : ((uZero - u) / (uZero - r₁)) • r₁ + ((u - r₁) / (uZero - r₁)) • uZero = u := by
      simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div, div_eq_iff hden]; ring
    have hc := hp_conv.2 ⟨le_rfl, hr₁_lt.le⟩ ⟨hr₁_lt.le, le_rfl⟩ ht0 h1t0 hsum
    rw [hcomb, boppanaP_uZero, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hc
    exact hc.trans (mul_nonpos_of_nonneg_of_nonpos ht0 hp_r₁)

private lemma boppanaP_sign_right :
    ∃ u₁ ∈ Ioo uZero (99 / 100),
      (∀ u ∈ Icc uZero u₁, 0 ≤ boppanaP u) ∧ (∀ u ∈ Ico u₁ 1, boppanaP u ≤ 0) := by
  have hex_r2 : ∃ r₂ ∈ Ioo uZero 1, boppanaQ r₂ = 0 := by
    have hcont : ContinuousOn boppanaQ (Icc uZero 1) := by unfold boppanaQ; fun_prop
    have hmem : (0 : ℝ) ∈ Icc (boppanaQ 1) (boppanaQ uZero) :=
      ⟨boppanaQ_one_neg.le, boppanaQ_uZero_pos.le⟩
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' uZero_lt_one.le hcont hmem
    refine ⟨r₂, ⟨lt_of_le_of_ne hr₂_mem.1 ?_, lt_of_le_of_ne hr₂_mem.2 ?_⟩, hr₂_eq⟩
    · rintro rfl; linarith [boppanaQ_uZero_pos]
    · rintro rfl; linarith [boppanaQ_one_neg]
  obtain ⟨r₂, ⟨huZero_r₂, hr₂_one⟩, hr₂_eq⟩ := hex_r2
  have hQ_sub := boppanaQ_concaveOn_sub uZero_pos.le le_rfl
  have hQ_pos : ∀ u ∈ Icc uZero r₂, 0 ≤ boppanaQ u :=
    concaveOn_nonneg_of_root_left hQ_sub huZero_r₂ hr₂_one boppanaQ_uZero_pos.le hr₂_eq
  have hQ_neg : ∀ u ∈ Icc r₂ 1, boppanaQ u ≤ 0 :=
    concaveOn_nonpos_of_root_right hQ_sub huZero_r₂ hr₂_one boppanaQ_uZero_pos.le hr₂_eq
  have hr₂_lt_99 : r₂ < 99 / 100 := by
    by_contra hnot
    have huZero_lt_910 : uZero < 9 / 10 := by dsimp [uZero]; linarith [sqrt_five_lt_d3]
    have := hQ_pos (9 / 10) ⟨huZero_lt_910.le, by linarith⟩
    linarith [boppanaQ_nine_tenths_neg]
  have hp'_mono : MonotoneOn boppanaP' (Icc uZero r₂) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc uZero r₂)
    · intro u hu
      exact (hasDerivAt_boppanaP' (by linarith [uZero_pos, hu.1])
        (hu.2.trans_lt hr₂_one)).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_boppanaP' (by linarith [uZero_pos, hu.1])
        (hu.2.trans hr₂_one)).hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact div_nonneg (hQ_pos u ⟨hu.1.le, hu.2.le⟩) (sq_nonneg _)
  have hp'_pos_1 : ∀ u ∈ Icc uZero r₂, 0 < boppanaP' u := fun u hu ↦
    boppanaP'_uZero_pos.trans_le (hp'_mono ⟨le_rfl, huZero_r₂.le⟩ hu hu.1)
  have hp_mono_1 : MonotoneOn boppanaP (Icc uZero r₂) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc uZero r₂)
    · intro u hu
      exact (hasDerivAt_boppanaP (by linarith [uZero_pos, hu.1])
        (hu.2.trans_lt hr₂_one)).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_boppanaP (by linarith [uZero_pos, hu.1])
        (hu.2.trans hr₂_one)).hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu; exact (hp'_pos_1 u ⟨hu.1.le, hu.2.le⟩).le
  have hp_r₂_pos : 0 < boppanaP r₂ := by
    have hstrict : StrictMonoOn boppanaP (Icc uZero r₂) := by
      apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc uZero r₂)
      · intro u hu
        exact (hasDerivAt_boppanaP (by linarith [uZero_pos, hu.1])
          (hu.2.trans_lt hr₂_one)).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (hasDerivAt_boppanaP (by linarith [uZero_pos, hu.1])
          (hu.2.trans hr₂_one)).hasDerivWithinAt
      · intro u hu; rw [interior_Icc] at hu; exact hp'_pos_1 u ⟨hu.1.le, hu.2.le⟩
    simpa [boppanaP_uZero] using hstrict ⟨le_rfl, huZero_r₂.le⟩ ⟨huZero_r₂.le, le_rfl⟩ huZero_r₂
  have hex_u₁ : ∃ u₁ ∈ Ioo r₂ (99 / 100), boppanaP u₁ = 0 := by
    have hcont : ContinuousOn boppanaP (Icc r₂ (99 / 100)) := fun u hu ↦
      (hasDerivAt_boppanaP (by linarith [uZero_pos, huZero_r₂, hu.1])
        (hu.2.trans_lt (by norm_num))).continuousAt.continuousWithinAt
    have hmem : (0 : ℝ) ∈ Icc (boppanaP (99 / 100)) (boppanaP r₂) :=
      ⟨boppanaP_ninetyNine_neg.le, hp_r₂_pos.le⟩
    obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := intermediate_value_Icc' hr₂_lt_99.le hcont hmem
    refine ⟨u₁, ⟨lt_of_le_of_ne hu₁_mem.1 ?_, lt_of_le_of_ne hu₁_mem.2 ?_⟩, hu₁_eq⟩
    · rintro rfl; linarith [hp_r₂_pos]
    · rintro rfl; linarith [boppanaP_ninetyNine_neg]
  obtain ⟨u₁, ⟨hr₂_u₁, hu₁_99⟩, hu₁_eq⟩ := hex_u₁
  have hu₁_one : u₁ < 1 := hu₁_99.trans (by norm_num)
  have hp'_anti_2 : AntitoneOn boppanaP' (Ico r₂ 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico r₂ 1)
    · intro u hu
      exact (hasDerivAt_boppanaP' (by linarith [uZero_pos, huZero_r₂, hu.1])
        hu.2).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Ico] at hu
      exact (hasDerivAt_boppanaP' (by linarith [uZero_pos, huZero_r₂, hu.1]) hu.2).hasDerivWithinAt
    · intro u hu; rw [interior_Ico] at hu
      exact div_nonpos_of_nonpos_of_nonneg (hQ_neg u ⟨hu.1.le, hu.2.le⟩) (sq_nonneg _)
  have hp_conc_2 : ConcaveOn ℝ (Icc r₂ u₁) boppanaP := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc r₂ u₁) (f' := boppanaP')
      (f'' := fun u ↦ boppanaQ u / (1 - u ^ 2) ^ 2)
    · intro u hu
      exact (hasDerivAt_boppanaP (by linarith [uZero_pos, huZero_r₂, hu.1])
        (hu.2.trans_lt hu₁_one)).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_boppanaP (by linarith [uZero_pos, huZero_r₂, hu.1])
        (hu.2.trans hu₁_one)).hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_boppanaP' (by linarith [uZero_pos, huZero_r₂, hu.1])
        (hu.2.trans hu₁_one)).hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact div_nonpos_of_nonpos_of_nonneg (hQ_neg u ⟨hu.1.le, hu.2.le.trans hu₁_one.le⟩)
        (sq_nonneg _)
  have hp'_u₁_nonpos : boppanaP' u₁ ≤ 0 := by
    by_contra hnot
    have hpos_on : ∀ u ∈ Icc r₂ u₁, 0 < boppanaP' u := fun u hu ↦
      (lt_of_not_ge hnot).trans_le
        (hp'_anti_2 ⟨hu.1, hu.2.trans_lt hu₁_one⟩ ⟨hr₂_u₁.le, hu₁_one⟩ hu.2)
    have hstrict2 : StrictMonoOn boppanaP (Icc r₂ u₁) := by
      apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc r₂ u₁)
      · intro u hu
        exact (hasDerivAt_boppanaP (by linarith [uZero_pos, huZero_r₂, hu.1])
          (hu.2.trans_lt hu₁_one)).continuousAt.continuousWithinAt
      · intro u hu; rw [interior_Icc] at hu
        exact (hasDerivAt_boppanaP (by linarith [uZero_pos, huZero_r₂, hu.1])
          (hu.2.trans hu₁_one)).hasDerivWithinAt
      · intro u hu; rw [interior_Icc] at hu; exact hpos_on u ⟨hu.1.le, hu.2.le⟩
    have hlt := hstrict2 ⟨le_rfl, hr₂_u₁.le⟩ ⟨hr₂_u₁.le, le_rfl⟩ hr₂_u₁
    linarith [hp_r₂_pos, hu₁_eq]
  have hp_anti_3 : AntitoneOn boppanaP (Ico u₁ 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico u₁ 1)
    · intro u hu
      exact (hasDerivAt_boppanaP (by linarith [uZero_pos, huZero_r₂, hr₂_u₁, hu.1])
        hu.2).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Ico] at hu
      exact (hasDerivAt_boppanaP (by linarith [uZero_pos, huZero_r₂, hr₂_u₁, hu.1])
        hu.2).hasDerivWithinAt
    · intro u hu; rw [interior_Ico] at hu
      exact (hp'_anti_2 ⟨hr₂_u₁.le, hu₁_one⟩ ⟨hr₂_u₁.le.trans hu.1.le, hu.2⟩ hu.1.le).trans
        hp'_u₁_nonpos
  refine ⟨u₁, ⟨huZero_r₂.trans hr₂_u₁, hu₁_99⟩, ?_, fun u hu ↦ ?_⟩
  · intro u hu
    rcases le_total u r₂ with hur₂ | hr₂u
    · simpa [boppanaP_uZero] using hp_mono_1 ⟨le_rfl, huZero_r₂.le⟩ ⟨hu.1, hur₂⟩ hu.1
    · have hden : u₁ - r₂ ≠ 0 := by linarith
      have ht0 : 0 ≤ (u₁ - u) / (u₁ - r₂) := div_nonneg (by linarith [hu.2]) (by linarith)
      have h1t0 : 0 ≤ (u - r₂) / (u₁ - r₂) := div_nonneg (by linarith) (by linarith)
      have hsum : (u₁ - u) / (u₁ - r₂) + (u - r₂) / (u₁ - r₂) = 1 := by
        rw [← add_div, div_eq_iff hden]; ring
      have hcomb : ((u₁ - u) / (u₁ - r₂)) • r₂ + ((u - r₂) / (u₁ - r₂)) • u₁ = u := by
        simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div, div_eq_iff hden]; ring
      have hc := hp_conc_2.2 ⟨le_rfl, hr₂_u₁.le⟩ ⟨hr₂_u₁.le, le_rfl⟩ ht0 h1t0 hsum
      rw [hcomb, hu₁_eq, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hc
      exact (mul_nonneg ht0 hp_r₂_pos.le).trans hc
  · simpa [hu₁_eq] using hp_anti_3 ⟨le_rfl, hu₁_one⟩ hu hu.1

private noncomputable def boppanaG (u : ℝ) : ℝ := Real.binEntropy u / u

private lemma hasDerivAt_boppanaG {u : ℝ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    HasDerivAt boppanaG (Real.log (1 - u) / u ^ 2) u := by
  change HasDerivAt (fun x : ℝ ↦ Real.binEntropy x / x) _ u
  refine ((Real.hasDerivAt_binEntropy hu0 hu1).div (hasDerivAt_id' u) hu0).congr_deriv ?_
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only; field_simp; ring

private noncomputable def boppanaD (u : ℝ) : ℝ := boppanaG (u ^ 2) - phi * boppanaG u

private lemma boppanaD_continuousOn : ContinuousOn boppanaD (Ioc 0 1) := by
  unfold boppanaD boppanaG
  refine ContinuousOn.sub ?_ ?_
  · exact (Real.binEntropy_continuous.comp (continuous_pow 2)).continuousOn.div
      (continuous_pow 2).continuousOn fun u hu ↦ pow_ne_zero 2 (mem_Ioc.mp hu).1.ne'
  · exact ContinuousOn.const_smul
      (Real.binEntropy_continuous.continuousOn.div continuousOn_id fun u hu ↦
        (mem_Ioc.mp hu).1.ne') phi

private lemma hasDerivAt_boppanaD {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt boppanaD (boppanaP u / u ^ 3) u := by
  have hu_ne : u ≠ 0 := hu0.ne'
  have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
  have hu2_ne1 : u ^ 2 ≠ 1 := by nlinarith
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
    (hasDerivAt_pow 2 u).congr_deriv (by simp)
  change HasDerivAt (fun x : ℝ ↦ boppanaG (x ^ 2) - phi * boppanaG x) _ u
  have hG2 := (hasDerivAt_boppanaG hu2_ne hu2_ne1).comp u (h := fun x : ℝ ↦ x ^ 2) hp2
  have hG1 := (hasDerivAt_boppanaG hu_ne hu1.ne).const_mul phi
  refine (hG2.sub hG1).congr_deriv ?_
  dsimp [boppanaP]; field_simp

private lemma boppanaD_uZero : boppanaD uZero = 0 := by
  have hsq : uZero ^ 2 = 1 - uZero := uZero_sq_eq
  have hpu : phi * uZero = 1 := phi_mul_uZero
  dsimp [boppanaD, boppanaG]
  rw [hsq, Real.binEntropy_one_sub]
  have := uZero_pos.ne'
  calc Real.binEntropy uZero / (1 - uZero) - phi * (Real.binEntropy uZero / uZero)
      = Real.binEntropy uZero / (uZero ^ 2) - phi * (Real.binEntropy uZero / uZero) := by
          rw [← hsq]
    _ = Real.binEntropy uZero * (1 - phi * uZero) / uZero ^ 2 := by field_simp
    _ = 0 := by rw [hpu]; simp

private lemma boppanaD_one : boppanaD 1 = 0 := by
  simp [boppanaD, boppanaG]

private lemma boppanaD_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 ≤ boppanaD u := by
  rcases eq_or_lt_of_le hu1 with rfl | hu1'
  · rw [boppanaD_one]
  · obtain ⟨u₁, ⟨huZero_u₁, hu₁_99⟩, hP_pos, hP_neg⟩ := boppanaP_sign_right
    have hu₁_one : u₁ < 1 := hu₁_99.trans (by norm_num)
    rcases le_total u uZero with hu_le | hu_ge
    · have hanti : AntitoneOn boppanaD (Ioc 0 uZero) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 uZero)
        · exact boppanaD_continuousOn.mono (Ioc_subset_Ioc_right uZero_lt_one.le)
        · intro x hx; rw [interior_Ioc] at hx
          exact (hasDerivAt_boppanaD hx.1 (hx.2.trans uZero_lt_one)).hasDerivWithinAt
        · intro x hx; rw [interior_Ioc] at hx
          exact div_nonpos_of_nonpos_of_nonneg
            (boppanaP_nonpos_on_left x ⟨hx.1.le, hx.2.le⟩) (pow_nonneg hx.1.le 3)
      simpa [boppanaD_uZero] using hanti ⟨hu0, hu_le⟩ ⟨uZero_pos, le_rfl⟩ hu_le
    · rcases le_total u u₁ with hu_u₁ | hu₁_u
      · have hmono : MonotoneOn boppanaD (Icc uZero u₁) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc uZero u₁)
          · exact boppanaD_continuousOn.mono
              fun _ hx ↦ ⟨lt_of_lt_of_le uZero_pos hx.1, hx.2.trans hu₁_one.le⟩
          · intro x hx; rw [interior_Icc] at hx
            exact (hasDerivAt_boppanaD (uZero_pos.trans hx.1)
              (hx.2.trans hu₁_one)).hasDerivWithinAt
          · intro x hx; rw [interior_Icc] at hx
            exact div_nonneg (hP_pos x ⟨hx.1.le, hx.2.le⟩)
              (pow_nonneg (uZero_pos.trans hx.1).le 3)
        simpa [boppanaD_uZero] using hmono ⟨le_rfl, huZero_u₁.le⟩ ⟨hu_ge, hu_u₁⟩ hu_ge
      · have hanti2 : AntitoneOn boppanaD (Icc u₁ 1) := by
          apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u₁ 1)
          · exact boppanaD_continuousOn.mono
              fun _ hx ↦ ⟨lt_of_lt_of_le (uZero_pos.trans huZero_u₁) hx.1, hx.2⟩
          · intro x hx; rw [interior_Icc] at hx
            exact (hasDerivAt_boppanaD ((uZero_pos.trans huZero_u₁).trans hx.1)
              hx.2).hasDerivWithinAt
          · intro x hx; rw [interior_Icc] at hx
            exact div_nonpos_of_nonpos_of_nonneg (hP_neg x ⟨hx.1.le, hx.2⟩)
              (pow_nonneg ((uZero_pos.trans huZero_u₁).trans hx.1).le 3)
        simpa [boppanaD_one] using hanti2 ⟨hu₁_u, hu1⟩ ⟨hu₁_one.le, le_rfl⟩ hu1

private noncomputable def boppanaF (r : ℝ) : ℝ := Real.exp r * Real.binEntropy (Real.exp (-r))

private noncomputable def boppanaF' (r : ℝ) : ℝ :=
  -Real.exp r * Real.log (1 - Real.exp (-r))

private lemma hasDerivAt_boppanaF {r : ℝ} (hr : 0 < r) :
    HasDerivAt boppanaF (boppanaF' r) r := by
  set u : ℝ := Real.exp (-r)
  have hu0 : u ≠ 0 := (Real.exp_pos (-r)).ne'
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  change HasDerivAt (fun x : ℝ ↦ Real.exp x * Real.binEntropy (Real.exp (-x))) _ r
  have h1 := ((hasDerivAt_id' r).neg).exp
  have h2 := (Real.hasDerivAt_binEntropy hu0 hu1.ne).comp r h1
  refine ((Real.hasDerivAt_exp r).mul h2).congr_deriv ?_
  dsimp only [Function.comp_def, Pi.neg_apply]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only [boppanaF', u]
  ring

private lemma boppanaF_concaveOn : ConcaveOn ℝ (Ioi 0) boppanaF := by
  let f'' : ℝ → ℝ := fun r ↦ -Real.exp r * Real.log (1 - Real.exp (-r)) - 1 / (1 - Real.exp (-r))
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0)
    (f' := boppanaF') (f'' := f'') ?_ ?_ ?_ ?_
  · exact (Real.continuous_exp.mul (Real.binEntropy_continuous.comp
      (Real.continuous_exp.comp continuous_neg))).continuousOn
  · intro r hr; rw [interior_Ioi] at hr; exact (hasDerivAt_boppanaF hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    set u : ℝ := Real.exp (-r)
    have h1u_pos : 0 < 1 - u := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
    have h1 := (((hasDerivAt_id' r).neg).exp).const_sub 1
    have h2 := h1.log h1u_pos.ne'
    have h3 := ((Real.hasDerivAt_exp r).neg).mul h2
    change HasDerivWithinAt (fun x : ℝ ↦ -Real.exp x * Real.log (1 - Real.exp (-x)))
      (f'' r) (interior (Ioi 0)) r
    refine h3.hasDerivWithinAt.congr_deriv ?_
    have heu : Real.exp r * u = 1 := by
      dsimp [u]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [f'', u] at heu ⊢
    calc -Real.exp r * Real.log (1 - Real.exp (-r)) +
          -Real.exp r * (-(Real.exp (-r) * -1) / (1 - Real.exp (-r)))
        = -Real.exp r * Real.log (1 - Real.exp (-r)) -
          (Real.exp r * Real.exp (-r)) / (1 - Real.exp (-r)) := by ring
      _ = -Real.exp r * Real.log (1 - Real.exp (-r)) - 1 / (1 - Real.exp (-r)) := by rw [heu]
  · intro r hr
    rw [interior_Ioi] at hr
    set u : ℝ := Real.exp (-r)
    have h1u_pos : 0 < 1 - u := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
    have heu : Real.exp r * u = 1 := by
      dsimp [u]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlog_le : -Real.log (1 - u) ≤ u / (1 - u) := by
      rw [← Real.log_inv]
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
      have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u_pos.ne']; ring
      rwa [hsub] at h
    have hmul : Real.exp r * (-Real.log (1 - u)) ≤ Real.exp r * (u / (1 - u)) :=
      mul_le_mul_of_nonneg_left hlog_le (Real.exp_pos r).le
    dsimp only [f'']
    calc -Real.exp r * Real.log (1 - u) - 1 / (1 - u)
        = Real.exp r * (-Real.log (1 - u)) - (Real.exp r * u) / (1 - u) := by rw [heu]; ring
      _ ≤ Real.exp r * (u / (1 - u)) - (Real.exp r * u) / (1 - u) := by linarith
      _ = 0 := by ring

end BoppanaHelpers

section BoppanaInequalities

/-- **Boppana's binary-entropy inequality**: for all `x, y ∈ Set.Icc (0 : ℝ) 1`,
`((Real.sqrt 5 + 1) / 4) * (x * Real.binEntropy y + y * Real.binEntropy x) ≤`
`Real.binEntropy (x * y)`. -/
theorem goldenHalf_mul_binEntropy_add_le_binEntropy_mul
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((Real.sqrt 5 + 1) / 4) * (x * Real.binEntropy y + y * Real.binEntropy x) ≤
      Real.binEntropy (x * y) := by
  have hc_le : (Real.sqrt 5 + 1) / 4 ≤ 1 := by linarith [sqrt_five_lt_d3]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp only [Real.binEntropy_one, mul_zero, add_zero, one_mul]
    exact mul_le_of_le_one_left (Real.binEntropy_nonneg hy.1 hy.2) hc_le
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp only [Real.binEntropy_one, mul_zero, zero_add, one_mul, mul_one]
    exact mul_le_of_le_one_left (Real.binEntropy_nonneg hx.1 hx.2) hc_le
  let t : ℝ := -Real.log x
  let s : ℝ := -Real.log y
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hx0 hx1)
  have hs : 0 < s := neg_pos.mpr (Real.log_neg hy0 hy1)
  have hw : 0 < (t + s) / 2 := by linarith
  let u : ℝ := Real.exp (-((t + s) / 2))
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hx_eq : x = Real.exp (-t) := by rw [neg_neg, Real.exp_log hx0]
  have hy_eq : y = Real.exp (-s) := by rw [neg_neg, Real.exp_log hy0]
  have hxy_eq : x * y = u ^ 2 := by
    rw [hx_eq, hy_eq, ← Real.exp_add]; dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hconc : (boppanaF t + boppanaF s) / 2 ≤ boppanaF ((t + s) / 2) := by
    have hmid := boppanaF_concaveOn.2 (mem_Ioi.mpr ht) (mem_Ioi.mpr hs)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hts : (t + s) / 2 = 1 / 2 * t + 1 / 2 * s := by ring
    rw [hts]; linarith
  have hD : 0 ≤ boppanaD u := boppanaD_nonneg hu0 hu1.le
  have hstep1 : boppanaF t + boppanaF s ≤ 2 * boppanaF ((t + s) / 2) := by linarith
  have hFu : boppanaF ((t + s) / 2) = boppanaG u := by
    have hexpu : Real.exp ((t + s) / 2) * u = 1 := by
      dsimp [u]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    change Real.exp ((t + s) / 2) * Real.binEntropy u = Real.binEntropy u / u
    rw [eq_inv_of_mul_eq_one_left hexpu, inv_mul_eq_div]
  have hFt : boppanaF t = Real.binEntropy x / x := by
    have hxt : Real.exp t * x = 1 := by
      rw [hx_eq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp [boppanaF]
    rw [div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left hxt, ← hx_eq, mul_comm]
  have hFs : boppanaF s = Real.binEntropy y / y := by
    have hys : Real.exp s * y = 1 := by
      rw [hy_eq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp [boppanaF]
    rw [div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left hys, ← hy_eq, mul_comm]
  have hcombine : phi / 2 * (Real.binEntropy x / x + Real.binEntropy y / y) ≤
      boppanaG (u ^ 2) := by
    have h1 : phi * boppanaG u ≤ boppanaG (u ^ 2) := by dsimp [boppanaD] at hD; linarith
    have h2 : boppanaF t + boppanaF s ≤ 2 * boppanaG u := hFu ▸ hstep1
    have hphi2 : 0 ≤ phi / 2 := by linarith [phi_pos]
    calc phi / 2 * (Real.binEntropy x / x + Real.binEntropy y / y)
        = phi / 2 * (boppanaF t + boppanaF s) := by rw [hFt, hFs]
      _ ≤ phi / 2 * (2 * boppanaG u) := mul_le_mul_of_nonneg_left h2 hphi2
      _ = phi * boppanaG u := by ring
      _ ≤ boppanaG (u ^ 2) := h1
  have hmul : (x * y) * (phi / 2 * (Real.binEntropy x / x + Real.binEntropy y / y)) ≤
      (x * y) * boppanaG (u ^ 2) :=
    mul_le_mul_of_nonneg_left hcombine (mul_pos hx0 hy0).le
  have hxy_ne : x * y ≠ 0 := (mul_pos hx0 hy0).ne'
  have hlhs : (x * y) * (phi / 2 * (Real.binEntropy x / x + Real.binEntropy y / y)) =
      ((Real.sqrt 5 + 1) / 4) * (x * Real.binEntropy y + y * Real.binEntropy x) := by
    dsimp [phi]; have hxne : x ≠ 0 := hx0.ne'; have hyne : y ≠ 0 := hy0.ne'
    field_simp; ring
  have hrhs : (x * y) * boppanaG (u ^ 2) = Real.binEntropy (x * y) := by
    dsimp [boppanaG]; rw [← hxy_eq, mul_div_cancel₀ _ hxy_ne]
  linarith [hmul, hlhs, hrhs]

/-- Complementary union form of Boppana's binary-entropy inequality: for all
`x, y ∈ Set.Icc (0 : ℝ) 1`,
`((Real.sqrt 5 + 1) / 4) * ((1 - x) * Real.binEntropy y + (1 - y) * Real.binEntropy x) ≤`
`Real.binEntropy (x + y - x * y)`. -/
theorem goldenHalf_mul_binEntropy_union_le
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((Real.sqrt 5 + 1) / 4) * ((1 - x) * Real.binEntropy y + (1 - y) * Real.binEntropy x) ≤
      Real.binEntropy (x + y - x * y) := by
  have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
  have h := goldenHalf_mul_binEntropy_add_le_binEntropy_mul hx' hy'
  rw [Real.binEntropy_one_sub x, Real.binEntropy_one_sub y] at h
  have hid : 1 - (1 - x) * (1 - y) = x + y - x * y := by ring
  rwa [← Real.binEntropy_one_sub ((1 - x) * (1 - y)), hid] at h

end BoppanaInequalities

section ConditionalCoupling

/-- **$n$-variable conditional chain rule** for discrete Shannon entropy conditioned on `W`. -/
theorem condEntropyRVReal_pi_fin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)]
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin n, Ω → α k} {W : Ω → Y}
    (hU : ∀ k, AEMeasurable (U k) P) (hW : AEMeasurable W P) :
    condEntropyRVReal (fun ω (k : Fin n) ↦ U k ω) W P = ∑ k : Fin n,
      condEntropyRVReal (U k)
        (fun ω ↦ (W ω, fun j : Fin k.val ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω)) P := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hconst : (fun ω (k : Fin 0) ↦ U k ω) = fun _ ↦ default := by
      ext ω k; exact absurd k.isLt (Nat.not_lt_zero _)
    rw [hconst]
    exact condEntropyRVReal_const_left default hW
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hUeval : AEMeasurable (fun ω (k : Fin (m + 1)) ↦ U k ω) P := AEMeasurable.of_eval hU
    have hUpair : (e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω) =
        fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω) := by
      funext ω; ext1 <;> [rfl; (funext j; rfl)]
    rw [← condEntropyRVReal_comp_equiv_left e hUeval hW, hUpair,
      condEntropyRVReal_prod_left (hU (Fin.last m))
        (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hW,
      ih (fun j ↦ hU j.castSucc), Fin.sum_univ_castSucc]
    congr 1
    let eCond : (∀ j : Fin m, α j.castSucc) × Y ≃ᵐ
        Y × (∀ j : Fin (Fin.last m).val, α ⟨j.val, j.isLt.trans (Fin.last m).isLt⟩) :=
      { toFun := fun p ↦ (p.2, fun j ↦ p.1 ⟨j.val, j.isLt⟩)
        invFun := fun p ↦ (fun j ↦ p.2 ⟨j.val, j.isLt⟩, p.1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    exact (condEntropyRVReal_comp_equiv_right eCond (hU (Fin.last m))
      ((AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc).prodMk hW)).symm

/-- **Fiber support-cardinality upper bound**: if for each `y : Y`, the conditional distribution
of `U` given `V = y` vanishes outside `S y : Finset X`, then
`condEntropyRVReal U V P ≤ ∑ y : Y, P.real (V ⁻¹' {y}) * Real.log ((S y).card : ℝ)`. -/
theorem condEntropyRVReal_le_sum_mul_log_card {Ω X Y : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {S : Y → Finset X}
    (hsupp : ∀ (y : Y) (x : X), x ∉ S y → P.real {ω | U ω = x ∧ V ω = y} = 0) :
    condEntropyRVReal U V P ≤ ∑ y : Y, P.real (V ⁻¹' {y}) * Real.log ((S y).card : ℝ) := by
  let ρ : Measure (X × Y) := P.map fun ω ↦ (U ω, V ω)
  have hρ_sing : ∀ (x : X) (y : Y), ρ.real {(x, y)} = P.real {ω | U ω = x ∧ V ω = y} :=
    fun x y ↦ by
      rw [Measure.real,
        Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton _), Measure.real]
      congr 2; ext ω; simp
  have hρ_snd : ∀ y : Y, ρ.snd.real {y} = P.real (V ⁻¹' {y}) := fun y ↦ by
    rw [Measure.snd_map_prodMk₀ hU hV, Measure.real,
      Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y), Measure.real]
  have hρ_sum_y : ∀ y : Y, ∑ x : X, ρ.real {(x, y)} = ρ.snd.real {y} := fun y ↦ by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
      show Prod.snd ⁻¹' ({y} : Set Y) =
        ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
        ext ⟨a, b⟩; simp [eq_comm],
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
      Finset.sum_product_right, Finset.sum_singleton]
    rfl
  rw [condEntropyRVReal_def, condEntropyReal_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  change ∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) ≤
    P.real (V ⁻¹' {y}) * Real.log ((S y).card : ℝ)
  rw [← hρ_snd y]
  by_cases hp0 : ρ.snd.real {y} = 0
  · simp [hp0]
  · have hp_pos : 0 < ρ.snd.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    have hS_sum : ∑ x ∈ S y, ρ.real {(x, y)} = ρ.snd.real {y} := by
      rw [← hρ_sum_y y]
      refine Finset.sum_subset (Finset.subset_univ (S y)) fun x _ hx ↦ ?_
      rw [hρ_sing, hsupp y x hx]
    have hS_ne : (S y).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hS_sum
      exact hp0 hS_sum.symm
    have hcard_pos : (0 : ℝ) < (S y).card := Nat.cast_pos.mpr hS_ne.card_pos
    have hterm_le : ∀ x ∈ S y,
        ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) -
          ρ.real {(x, y)} * Real.log ((S y).card : ℝ) ≤
        ρ.snd.real {y} / ((S y).card : ℝ) - ρ.real {(x, y)} := fun x _ ↦ by
      rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ ρ.real {(x, y)}) with hr0 | hr_pos
      · rw [← hr0]
        simp only [div_zero, Real.log_zero, mul_zero, zero_mul, sub_self, sub_zero]
        positivity
      · have hlog := Real.log_le_sub_one_of_pos
          (div_pos hp_pos (mul_pos hr_pos hcard_pos))
        have hmul := mul_le_mul_of_nonneg_left hlog hr_pos.le
        have hid1 : ρ.real {(x, y)} *
              Real.log (ρ.snd.real {y} / (ρ.real {(x, y)} * ((S y).card : ℝ))) =
            ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) -
              ρ.real {(x, y)} * Real.log ((S y).card : ℝ) := by
          rw [← mul_sub, ← Real.log_div (div_pos hp_pos hr_pos).ne' hcard_pos.ne', div_div]
        have hid2 : ρ.real {(x, y)} *
              (ρ.snd.real {y} / (ρ.real {(x, y)} * ((S y).card : ℝ)) - 1) =
            ρ.snd.real {y} / ((S y).card : ℝ) - ρ.real {(x, y)} := by
          have := hr_pos.ne'; have := hcard_pos.ne'; field_simp
        linarith
    have hsum_all : (∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) =
        ∑ x ∈ S y, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ (S y)) fun x _ hx ↦ ?_
      simp [hρ_sing, hsupp y x hx]
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hS_sum,
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne', sub_self] at hsum_le
    linarith

private lemma negMulLog_add_one_sub_eq_binEntropy (p : ℝ) :
    Real.negMulLog p + Real.negMulLog (1 - p) = Real.binEntropy p := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma condEntropyReal_bool_eq_sum_binEntropy {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (ρ : Measure (Bool × α))
    [IsFiniteMeasure ρ] :
    condEntropyReal ρ = ∑ w : α,
      ρ.snd.real {w} * Real.binEntropy
        (if ρ.snd.real {w} = 0 then 0 else ρ.real {(true, w)} / ρ.snd.real {w}) := by
  have hρ_sum : ∀ w : α, ρ.real {(true, w)} + ρ.real {(false, w)} = ρ.snd.real {w} := fun w ↦ by
    rw [Measure.real, Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton w),
      show Prod.snd ⁻¹' ({w} : Set α) =
        ((Finset.univ ×ˢ ({w} : Finset α) : Finset (Bool × α)) : Set (Bool × α)) by
        ext ⟨a, b⟩; cases a <;> simp [eq_comm],
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
      Finset.sum_product_right, Finset.sum_singleton, Fintype.sum_bool]
  rw [condEntropyReal_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.sum_bool]
  set m : ℝ := ρ.snd.real {w}
  set t : ℝ := ρ.real {(true, w)}
  set f : ℝ := ρ.real {(false, w)}
  have htf : t + f = m := hρ_sum w
  split_ifs with hm0
  · have ht0 : t = 0 :=
      le_antisymm (by linarith [measureReal_nonneg (μ := ρ) (s := {(false, w)})]) measureReal_nonneg
    have hf0 : f = 0 :=
      le_antisymm (by linarith [measureReal_nonneg (μ := ρ) (s := {(true, w)})]) measureReal_nonneg
    simp [hm0, ht0, hf0]
  · set p : ℝ := t / m
    have ht_eq : t = m * p := by dsimp [p]; rw [mul_div_cancel₀ _ hm0]
    have hf_eq : f = m * (1 - p) := by rw [show f = m - t by linarith, ht_eq]; ring
    have hlog_id : ∀ q : ℝ, (m * q) * Real.log (m / (m * q)) = m * Real.negMulLog q := fun q ↦ by
      rcases eq_or_ne q 0 with rfl | hq
      · simp
      · rw [Real.negMulLog, div_mul_cancel_left₀ hm0, Real.log_inv]; ring
    rw [ht_eq, hf_eq, hlog_id p, hlog_id (1 - p), ← mul_add, negMulLog_add_one_sub_eq_binEntropy]

private lemma bool_prod_snd_sum_real {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ρ : Measure (Bool × α)) [IsProbabilityMeasure ρ] :
    ∑ w : α, ρ.snd.real {w} = 1 := by
  have hmeas : ∀ w : α, MeasurableSet ({w} : Set α) := fun _ ↦ measurableSet_singleton _
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint (fun w ↦ ({w} : Set α)) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
  have hunion : (⋃ w ∈ (Finset.univ : Finset α), ({w} : Set α)) = Set.univ := by ext w; simp
  have hsum : ρ.snd Set.univ = ∑ w : α, ρ.snd {w} := by
    rw [← hunion, measure_biUnion_finset hdisj (fun w _ ↦ hmeas w)]
  rw [← probReal_univ (μ := ρ.snd), Measure.real, hsum,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ.snd _]
  rfl

private lemma bool_prod_fst_true_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ρ : Measure (Bool × α)) [IsFiniteMeasure ρ] :
    ρ.fst.real {true} = ∑ w : α, ρ.real {(true, w)} := by
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton true),
    show Prod.fst ⁻¹' ({true} : Set Bool) =
      ((({true} : Finset Bool) ×ˢ (Finset.univ : Finset α) : Finset (Bool × α)) : Set (Bool × α)) by
      ext ⟨b, w⟩; simp,
    ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
    Finset.sum_product, Finset.sum_singleton]
  rfl

private lemma bool_prod_real_le_snd {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ρ : Measure (Bool × α)) [IsFiniteMeasure ρ] (w : α) :
    ρ.real {(true, w)} ≤ ρ.snd.real {w} := by
  rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton w)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p hp ↦ by simp_all)

/-- **Gilmer–Boppana conditional entropy coupling inequality** on a product probability space
`(Ω₁ × Ω₂, P₁.prod P₂)`:
`((Real.sqrt 5 + 1) / 4) * (P₁.real (X₁ ⁻¹' {true}) * condEntropyRVReal X₂ W₂ P₂ +`
`P₂.real (X₂ ⁻¹' {true}) * condEntropyRVReal X₁ W₁ P₁) ≤`
`condEntropyRVReal (fun p ↦ X₁ p.1 && X₂ p.2) (fun p ↦ (W₁ p.1, W₂ p.2)) (P₁.prod P₂)`. -/
theorem goldenHalf_mul_condEntropyRVReal_prod_and {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → Bool} {X₂ : Ω₂ → Bool} {W₁ : Ω₁ → α} {W₂ : Ω₂ → β}
    (hX₁ : AEMeasurable X₁ P₁) (hX₂ : AEMeasurable X₂ P₂)
    (hW₁ : AEMeasurable W₁ P₁) (hW₂ : AEMeasurable W₂ P₂) :
    ((Real.sqrt 5 + 1) / 4) *
      (P₁.real (X₁ ⁻¹' {true}) * condEntropyRVReal X₂ W₂ P₂ +
       P₂.real (X₂ ⁻¹' {true}) * condEntropyRVReal X₁ W₁ P₁) ≤
      condEntropyRVReal (fun p : Ω₁ × Ω₂ ↦ X₁ p.1 && X₂ p.2)
        (fun p : Ω₁ × Ω₂ ↦ (W₁ p.1, W₂ p.2)) (P₁.prod P₂) := by
  let μ₁ : Measure (Bool × α) := P₁.map fun ω ↦ (X₁ ω, W₁ ω)
  let μ₂ : Measure (Bool × β) := P₂.map fun ω ↦ (X₂ ω, W₂ ω)
  let fProd : (Bool × α) × (Bool × β) → Bool × (α × β) :=
    fun q ↦ (q.1.1 && q.2.1, (q.1.2, q.2.2))
  let ρ : Measure (Bool × (α × β)) :=
    (P₁.prod P₂).map fun p ↦ (X₁ p.1 && X₂ p.2, (W₁ p.1, W₂ p.2))
  have hρ_eq : ρ = (μ₁.prod μ₂).map fProd := by
    have hmap := Measure.map_prod_map_of_aemeasurable P₁ P₂ (hX₁.prodMk hW₁) (hX₂.prodMk hW₂)
    have hcomp : fProd ∘ Prod.map (fun ω ↦ (X₁ ω, W₁ ω)) (fun ω ↦ (X₂ ω, W₂ ω)) =
        fun p : Ω₁ × Ω₂ ↦ (X₁ p.1 && X₂ p.2, (W₁ p.1, W₂ p.2)) := rfl
    dsimp [ρ, μ₁, μ₂]
    rw [hmap, AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
      ((hX₁.prodMk hW₁).prodMap (hX₂.prodMk hW₂)), hcomp]
  have hρ_snd : ∀ (a : α) (b : β), ρ.snd.real {(a, b)} = μ₁.snd.real {a} * μ₂.snd.real {b} := by
    intro a b
    have hX₁p : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ X₁ p.1) (P₁.prod P₂) :=
      hX₁.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hX₂p : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ X₂ p.2) (P₁.prod P₂) :=
      hX₂.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hW₁p : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ W₁ p.1) (P₁.prod P₂) :=
      hW₁.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hW₂p : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ W₂ p.2) (P₁.prod P₂) :=
      hW₂.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hs1 : ρ.snd = (P₁.map W₁).prod (P₂.map W₂) := by
      have hZ_meas : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ X₁ p.1 && X₂ p.2) (P₁.prod P₂) :=
        (Measurable.of_discrete (α := Bool × Bool) (f := fun q ↦ q.1 && q.2)).comp_aemeasurable
          (hX₁p.prodMk hX₂p)
      dsimp [ρ]
      rw [Measure.snd_map_prodMk₀ hZ_meas (hW₁p.prodMk hW₂p)]
      exact (Measure.map_prod_map_of_aemeasurable P₁ P₂ hW₁ hW₂).symm
    rw [hs1, Measure.snd_map_prodMk₀ hX₁ hW₁, Measure.snd_map_prodMk₀ hX₂ hW₂,
      ← Set.singleton_prod_singleton, MeasureTheory.measureReal_prod_prod]
  have hρ_true : ∀ (a : α) (b : β),
      ρ.real {(true, (a, b))} = μ₁.real {(true, a)} * μ₂.real {(true, b)} := by
    intro a b
    rw [hρ_eq, Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      show fProd ⁻¹' ({(true, (a, b))} : Set (Bool × (α × β))) =
        {(true, a)} ×ˢ {(true, b)} by
        ext ⟨⟨b₁, a'⟩, ⟨b₂, b'⟩⟩
        simp [fProd, Prod.ext_iff, Bool.and_eq_true]; tauto,
      ← Measure.real, MeasureTheory.measureReal_prod_prod]
  have hPX₁ : P₁.real (X₁ ⁻¹' {true}) = μ₁.fst.real {true} := by
    dsimp [μ₁]
    rw [Measure.fst_map_prodMk₀ hX₁ hW₁, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hX₁ (measurableSet_singleton true)]
  have hPX₂ : P₂.real (X₂ ⁻¹' {true}) = μ₂.fst.real {true} := by
    dsimp [μ₂]
    rw [Measure.fst_map_prodMk₀ hX₂ hW₂, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hX₂ (measurableSet_singleton true)]
  rw [condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def]
  change _ ≤ condEntropyReal ρ
  rw [condEntropyReal_bool_eq_sum_binEntropy μ₁, condEntropyReal_bool_eq_sum_binEntropy μ₂,
    condEntropyReal_bool_eq_sum_binEntropy ρ, Fintype.sum_prod_type]
  let p₁ : α → ℝ := fun a ↦ μ₁.snd.real {a}
  let p₂ : β → ℝ := fun b ↦ μ₂.snd.real {b}
  let x₁ : α → ℝ := fun a ↦ if p₁ a = 0 then 0 else μ₁.real {(true, a)} / p₁ a
  let x₂ : β → ℝ := fun b ↦ if p₂ b = 0 then 0 else μ₂.real {(true, b)} / p₂ b
  have hp₁_nn : ∀ a, 0 ≤ p₁ a := fun _ ↦ measureReal_nonneg
  have hp₂_nn : ∀ b, 0 ≤ p₂ b := fun _ ↦ measureReal_nonneg
  have hx₁_mem : ∀ a, x₁ a ∈ Set.Icc (0 : ℝ) 1 := fun a ↦ by
    dsimp [x₁]; split_ifs with ha
    · exact ⟨le_rfl, zero_le_one⟩
    · have ha_pos : 0 < p₁ a := lt_of_le_of_ne (hp₁_nn a) (Ne.symm ha)
      exact ⟨div_nonneg measureReal_nonneg ha_pos.le,
        (div_le_one ha_pos).2 (bool_prod_real_le_snd μ₁ a)⟩
  have hx₂_mem : ∀ b, x₂ b ∈ Set.Icc (0 : ℝ) 1 := fun b ↦ by
    dsimp [x₂]; split_ifs with hb
    · exact ⟨le_rfl, zero_le_one⟩
    · have hb_pos : 0 < p₂ b := lt_of_le_of_ne (hp₂_nn b) (Ne.symm hb)
      exact ⟨div_nonneg measureReal_nonneg hb_pos.le,
        (div_le_one hb_pos).2 (bool_prod_real_le_snd μ₂ b)⟩
  have hsum_px₁ : ∑ a : α, p₁ a * x₁ a = P₁.real (X₁ ⁻¹' {true}) := by
    rw [hPX₁, bool_prod_fst_true_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [x₁, p₁]; split_ifs with ha
    · have h0 : μ₁.real {(true, a)} = 0 :=
        le_antisymm ((bool_prod_real_le_snd μ₁ a).trans_eq ha) measureReal_nonneg
      simp [ha, h0]
    · exact mul_div_cancel₀ _ ha
  have hsum_px₂ : ∑ b : β, p₂ b * x₂ b = P₂.real (X₂ ⁻¹' {true}) := by
    rw [hPX₂, bool_prod_fst_true_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [x₂, p₂]; split_ifs with hb
    · have h0 : μ₂.real {(true, b)} = 0 :=
        le_antisymm ((bool_prod_real_le_snd μ₂ b).trans_eq hb) measureReal_nonneg
      simp [hb, h0]
    · exact mul_div_cancel₀ _ hb
  have hterm_rhs : ∀ (a : α) (b : β),
      ρ.snd.real {(a, b)} * Real.binEntropy
          (if ρ.snd.real {(a, b)} = 0 then 0 else ρ.real {(true, (a, b))} / ρ.snd.real {(a, b)}) =
        p₁ a * p₂ b * Real.binEntropy (x₁ a * x₂ b) := fun a b ↦ by
    rw [hρ_snd a b, hρ_true a b]
    dsimp [p₁, p₂, x₁, x₂]
    split_ifs with hab ha hb ha' hb' <;> simp_all [mul_eq_zero]
    congr 2; field_simp
  simp_rw [hterm_rhs]
  have hstep1 : ((Real.sqrt 5 + 1) / 4) *
      ((∑ a : α, p₁ a * x₁ a) * (∑ b : β, p₂ b * Real.binEntropy (x₂ b)) +
       (∑ b : β, p₂ b * x₂ b) * (∑ a : α, p₁ a * Real.binEntropy (x₁ a))) =
      ∑ a : α, ∑ b : β, p₁ a * p₂ b * (((Real.sqrt 5 + 1) / 4) *
        (x₁ a * Real.binEntropy (x₂ b) + x₂ b * Real.binEntropy (x₁ a))) := by
    have hA : (∑ a : α, p₁ a * x₁ a) * (∑ b : β, p₂ b * Real.binEntropy (x₂ b)) =
        ∑ a : α, ∑ b : β, p₁ a * p₂ b * (x₁ a * Real.binEntropy (x₂ b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hB : (∑ b : β, p₂ b * x₂ b) * (∑ a : α, p₁ a * Real.binEntropy (x₁ a)) =
        ∑ a : α, ∑ b : β, p₁ a * p₂ b * (x₂ b * Real.binEntropy (x₁ a)) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hA, hB, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [← hsum_px₁, ← hsum_px₂]
  change ((Real.sqrt 5 + 1) / 4) *
      ((∑ a : α, p₁ a * x₁ a) * (∑ b : β, p₂ b * Real.binEntropy (x₂ b)) +
       (∑ b : β, p₂ b * x₂ b) * (∑ a : α, p₁ a * Real.binEntropy (x₁ a))) ≤ _
  rw [hstep1]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (goldenHalf_mul_binEntropy_add_le_binEntropy_mul (hx₁_mem a) (hx₂_mem b))
    (mul_nonneg (hp₁_nn a) (hp₂_nn b))

end ConditionalCoupling

section UnionSplitThreshold

private noncomputable def splitK : ℝ := (Real.sqrt 5 + 1) / 3

private noncomputable def splitH (x : ℝ) : ℝ :=
  (1 - x) * (x - (splitK - 1)) * Real.log (1 - x) - x * (splitK - x) * Real.log x

private noncomputable def splitH' (x : ℝ) : ℝ :=
  (splitK - 2 * x) * (Real.log (1 - x) - Real.log x) - 1

private lemma splitK_gt_lb : (1.0786893 : ℝ) < splitK := by
  dsimp [splitK]; linarith [sqrt_five_gt_d7]

private lemma splitK_lt_ub : splitK < (1.0786894 : ℝ) := by
  dsimp [splitK]; linarith [sqrt_five_lt_d7]

private lemma log_one_add_ge_sub_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro u hu
      have hu1 : (0 : ℝ) < 1 + u := by linarith [mem_Ici.mp hu]
      exact (Real.continuousAt_log hu1.ne' |>.comp (continuous_const.add continuous_id).continuousAt
        |>.sub (by fun_prop)).continuousWithinAt
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      have hu1 : (0 : ℝ) < 1 + u := by linarith
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
        (((hasDerivAt_id' u).const_add 1).log hu1.ne').congr_deriv (by ring)
      have hp := (hasDerivAt_pow 2 u).div_const 2
      have h2 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - u) u :=
        ((hasDerivAt_id' u).sub hp).congr_deriv (by simp)
      exact (h1.sub h2).hasDerivWithinAt
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      have hu1 : (0 : ℝ) < 1 + u := by linarith
      have hid : 1 / (1 + u) - (1 - u) = u ^ 2 / (1 + u) := by
        field_simp [hu1.ne']; ring
      rw [hid]; positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [hg0] at hge; dsimp [g] at hge; linarith

private lemma hasDerivAt_splitH {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt splitH (splitH' x) x := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  change HasDerivAt (fun t : ℝ ↦
      (1 - t) * (t - (splitK - 1)) * Real.log (1 - t) - t * (splitK - t) * Real.log t)
    (splitH' x) x
  have hL1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
    ((hasDerivAt_id' x).const_sub 1).congr_deriv (by ring)
  have hR1 : HasDerivAt (fun t : ℝ ↦ t - (splitK - 1)) 1 x :=
    ((hasDerivAt_id' x).sub_const (splitK - 1)).congr_deriv (by ring)
  have hA1 := hL1.mul hR1
  have hA2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - x)) x := hL1.log h1x
  have hR2 : HasDerivAt (fun t : ℝ ↦ splitK - t) (-1) x :=
    ((hasDerivAt_id' x).const_sub splitK).congr_deriv (by ring)
  have hB1 := (hasDerivAt_id' x).mul hR2
  refine ((hA1.mul hA2).sub (hB1.mul (Real.hasDerivAt_log hx0.ne'))).congr_deriv ?_
  dsimp [splitH']; field_simp [hx0.ne', h1x]; ring

private lemma splitH_concaveOn_left : ConcaveOn ℝ (Ioc 0 (1 / 2)) splitH := by
  let h'' : ℝ → ℝ := fun x ↦ -2 * Real.log ((1 - x) / x) - (splitK - 2 * x) / (x * (1 - x))
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioc 0 (1 / 2))
    (f' := splitH') (f'' := h'') ?_ ?_ ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    refine (ContinuousAt.sub ?_ ?_).continuousWithinAt
    · exact ((continuous_const.sub continuous_id).mul
        (continuous_id.sub continuous_const)).continuousAt.mul
        ((Real.continuousAt_log hx1).comp (continuous_const.sub continuous_id).continuousAt)
    · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousAt.mul
        (Real.continuousAt_log hx0)
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_splitH hx.1 (hx.2.trans (by norm_num))).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hL : HasDerivAt (fun t : ℝ ↦ splitK - 2 * t) (-2) x :=
      (((hasDerivAt_id' x).const_mul 2).const_sub splitK).congr_deriv (by ring)
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_id' x).const_sub 1).congr_deriv (by ring)
    have hR := (hsub.log hx1).sub (Real.hasDerivAt_log hx0)
    have htot := (hL.mul hR).sub (hasDerivAt_const x 1)
    change HasDerivWithinAt (fun t ↦ (splitK - 2 * t) * (Real.log (1 - t) - Real.log t) - 1)
      (h'' x) (interior (Ioc 0 (1 / 2))) x
    refine htot.hasDerivWithinAt.congr_deriv ?_
    dsimp [h'']; rw [Real.log_div hx1 hx0]; field_simp [hx0, hx1]; ring
  · intro x hx
    rw [interior_Ioc] at hx
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have hdiv_gt : 1 < (1 - x) / x := (one_lt_div hx.1).mpr (by linarith [hx.2])
    have hlog_pos : 0 < Real.log ((1 - x) / x) := Real.log_pos hdiv_gt
    have hK_pos : 0 < splitK - 2 * x := by linarith [hx.2, splitK_gt_lb]
    have hfrac_pos : 0 < (splitK - 2 * x) / (x * (1 - x)) :=
      div_pos hK_pos (mul_pos hx.1 h1x_pos)
    dsimp [h'']; linarith

private lemma splitH_lt_target {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    splitH x < (splitK - 1) * Real.log 28 := by
  have hlog28_lb : (3.3321880 : ℝ) < Real.log 28 := by
    have h28 : (28 : ℝ) = 3 ^ 3 * (1 + 1 / 27) := by norm_num
    rw [h28, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
    have hsub := log_one_add_ge_sub_sq_div_two (by norm_num : (0 : ℝ) ≤ 1 / 27)
    linarith [Real.log_three_gt_d9]
  have htarget_lb : (0.262207 : ℝ) < (splitK - 1) * Real.log 28 := by
    have hk1 : (0.0786893 : ℝ) < splitK - 1 := by linarith [splitK_gt_lb]
    nlinarith
  have hk_gt1 : 0 < splitK - 1 := by linarith [splitK_gt_lb]
  rcases le_or_gt x (1 / 2) with hx_half | hx_half
  · have hx0_mem : (24 / 125 : ℝ) ∈ Ioc 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hx_mem : x ∈ Ioc 0 (1 / 2) := ⟨hx0, hx_half⟩
    have hderiv := hasDerivAt_splitH (by norm_num : (0 : ℝ) < 24 / 125) (by norm_num)
    have htan : splitH x ≤ splitH (24 / 125) + splitH' (24 / 125) * (x - 24 / 125) := by
      rcases lt_trichotomy x (24 / 125) with hlt | rfl | hgt
      · have hle := splitH_concaveOn_left.le_slope_of_hasDerivAt hx_mem hx0_mem hlt hderiv
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hle; linarith
      · simp
      · have hle := splitH_concaveOn_left.slope_le_of_hasDerivAt hx0_mem hx_mem hgt hderiv
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hle; linarith
    have hlx_eq : Real.log (24 / 125 : ℝ) = 3 * Real.log 2 + Real.log 3 - 3 * Real.log 5 := by
      rw [show (24 / 125 : ℝ) = (2 ^ 3 * 3) / 5 ^ 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have hl1mx_eq : Real.log (1 - 24 / 125 : ℝ) =
        2 * Real.log 2 - Real.log 5 + Real.log (1 + 1 / 100) := by
      rw [show (1 - 24 / 125 : ℝ) = (2 ^ 2 / 5) * (1 + 1 / 100) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_pow, Nat.cast_ofNat]
    have hl_add_lb : (0.00995 : ℝ) ≤ Real.log (1 + 1 / 100) := by
      have h := log_one_add_ge_sub_sq_div_two (by norm_num : (0 : ℝ) ≤ 1 / 100)
      linarith
    have hl_add_ub : Real.log (1 + 1 / 100) ≤ 1 / 100 := by
      simpa using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 100)
    have hlx_lb : (-1.65029 : ℝ) < Real.log (24 / 125) := by
      rw [hlx_eq]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
    have hlx_ub : Real.log (24 / 125 : ℝ) < (-1.65025 : ℝ) := by
      rw [hlx_eq]; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
    have hl1mx_lb : (-0.21325 : ℝ) < Real.log (1 - 24 / 125) := by
      rw [hl1mx_eq]; linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
    have hl1mx_ub : Real.log (1 - 24 / 125 : ℝ) < (-0.21314 : ℝ) := by
      rw [hl1mx_eq]; linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
    have hdiff_lb : (1.4370 : ℝ) < Real.log (1 - 24 / 125) - Real.log (24 / 125) := by linarith
    have hdiff_ub : Real.log (1 - 24 / 125) - Real.log (24 / 125 : ℝ) < (1.43716 : ℝ) := by
      linarith
    have hH0_ub : splitH (24 / 125) < (0.26148 : ℝ) := by
      dsimp [splitH]
      have ha1 : (0 : ℝ) < (1 - 24 / 125) * (24 / 125 - (splitK - 1)) :=
        mul_pos (by norm_num) (by linarith [splitK_lt_ub])
      have hterm1 : (1 - 24 / 125 : ℝ) * (24 / 125 - (splitK - 1)) * Real.log (1 - 24 / 125) ≤
          (101 / 125 : ℝ) * (24 / 125 - (1.0786894 - 1)) * (-0.21314) := by
        have ht1 := mul_le_mul_of_nonneg_left hl1mx_ub.le ha1.le
        have hcoeff : (101 / 125 : ℝ) * (24 / 125 - (1.0786894 - 1)) ≤
            (1 - 24 / 125 : ℝ) * (24 / 125 - (splitK - 1)) := by nlinarith [splitK_lt_ub]
        nlinarith
      have hterm2 : -((24 / 125 : ℝ) * (splitK - 24 / 125) * Real.log (24 / 125)) ≤
          (24 / 125 : ℝ) * (1.0786894 - 24 / 125) * 1.65029 := by
        nlinarith [splitK_lt_ub]
      linarith
    have hHp0_lb : (-0.0018 : ℝ) < splitH' (24 / 125) := by
      dsimp [splitH']; nlinarith [splitK_gt_lb]
    have hHp0_ub : splitH' (24 / 125) < (-0.0015 : ℝ) := by
      dsimp [splitH']; nlinarith [splitK_lt_ub]
    have hprod_le : splitH' (24 / 125) * (x - 24 / 125) ≤ 0.0018 * (24 / 125) := by
      nlinarith [hx0]
    linarith
  · rcases le_or_gt x (splitK / 2) with hx_mid | hx_mid
    · have hanti : AntitoneOn splitH (Icc (1 / 2) (splitK / 2)) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1 / 2) (splitK / 2))
        · intro t ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have ht1 : 1 - t ≠ 0 := by linarith [ht.2, splitK_lt_ub]
          refine (ContinuousAt.sub ?_ ?_).continuousWithinAt
          · exact ((continuous_const.sub continuous_id).mul
              (continuous_id.sub continuous_const)).continuousAt.mul
              ((Real.continuousAt_log ht1).comp (continuous_const.sub continuous_id).continuousAt)
          · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousAt.mul
              (Real.continuousAt_log ht0)
        · intro t ht
          rw [interior_Icc] at ht
          exact (hasDerivAt_splitH (by linarith [ht.1])
            (by linarith [ht.2, splitK_lt_ub])).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht; dsimp [splitH']
          have hlog_le : Real.log (1 - t) ≤ Real.log t :=
            Real.log_le_log (by linarith [ht.2, splitK_lt_ub]) (by linarith [ht.1])
          have hmul : (splitK - 2 * t) * (Real.log (1 - t) - Real.log t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (sub_nonpos.mpr hlog_le)
          linarith
      have hhalf_lt : (1 / 2 : ℝ) < splitK / 2 := by linarith [splitK_gt_lb]
      have hx_le := hanti ⟨le_rfl, hhalf_lt.le⟩ ⟨hx_half.le, hx_mid⟩ hx_half.le
      have hval_half : splitH (1 / 2) = (splitK - 1) * Real.log 2 := by
        dsimp [splitH]
        rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
        ring
      have hlog_lt : Real.log 2 < Real.log 28 := Real.log_lt_log (by norm_num) (by norm_num)
      calc splitH x ≤ splitH (1 / 2) := hx_le
        _ = (splitK - 1) * Real.log 2 := hval_half
        _ < (splitK - 1) * Real.log 28 := mul_lt_mul_of_pos_left hlog_lt hk_gt1
    · have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
      have hterm1_nonpos : (1 - x) * (x - (splitK - 1)) * Real.log (1 - x) ≤ 0 := by
        have h1 : 0 ≤ (1 - x) * (x - (splitK - 1)) := by nlinarith [splitK_lt_ub]
        exact mul_nonpos_of_nonneg_of_nonpos h1 (Real.log_nonpos h1x_pos.le (by linarith))
      have hxlog : -x * Real.log x ≤ 1 - x := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
        rw [Real.log_inv] at h
        have hmul := mul_le_mul_of_nonneg_left h hx0.le
        have hid : x * (x⁻¹ - 1) = 1 - x := by field_simp [hx0.ne']
        linarith
      have hterm2_le : -(x * (splitK - x) * Real.log x) ≤ (splitK - x) * (1 - x) := by
        have hk_x : 0 ≤ splitK - x := by linarith [splitK_gt_lb]
        calc -(x * (splitK - x) * Real.log x) = (splitK - x) * (-x * Real.log x) := by ring
          _ ≤ (splitK - x) * (1 - x) := mul_le_mul_of_nonneg_left hxlog hk_x
      have hprod_le : (splitK - x) * (1 - x) ≤ (splitK / 2) * (1 - splitK / 2) := by
        have h1' : 0 ≤ splitK - x := by linarith [splitK_gt_lb]
        nlinarith [splitK_gt_lb]
      have hnum : (splitK / 2) * (1 - splitK / 2) < 0.262207 := by
        nlinarith [splitK_gt_lb, splitK_lt_ub]
      have hsplit : splitH x = (1 - x) * (x - (splitK - 1)) * Real.log (1 - x) +
          (-(x * (splitK - x) * Real.log x)) := by dsimp [splitH]; ring
      linarith

/-- **Sharp logarithmic split inequality for `28 ≤ m₀ + m₁`**: for positive integers `m₀, m₁ ≥ 1`
with `m = m₀ + m₁ ≥ 28`, letting `p₁ = m₁ / m` and `p₀ = m₀ / m`,
`(1 - p₀ ^ 2) * Real.log m₁ + p₀ ^ 2 * Real.log m₀ <`
`((Real.sqrt 5 + 1) / 3) * (p₁ * Real.log m₁ + p₀ * Real.log m₀)`. -/
theorem unionSplitEntropy_threshold {m₀ m₁ : ℕ} (hm₀ : 1 ≤ m₀) (hm₁ : 1 ≤ m₁)
    (hm : 28 ≤ m₀ + m₁) :
    let m : ℝ := (m₀ : ℝ) + (m₁ : ℝ)
    let p₁ : ℝ := (m₁ : ℝ) / m
    let p₀ : ℝ := (m₀ : ℝ) / m
    (1 - p₀ ^ 2) * Real.log (m₁ : ℝ) + p₀ ^ 2 * Real.log (m₀ : ℝ) <
      ((Real.sqrt 5 + 1) / 3) * (p₁ * Real.log (m₁ : ℝ) + p₀ * Real.log (m₀ : ℝ)) := by
  intro m p₁ p₀
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
  have hm_ge : (28 : ℝ) ≤ m := by
    have hm' : (28 : ℝ) ≤ ((m₀ + m₁ : ℕ) : ℝ) := by exact_mod_cast hm
    push_cast at hm'; exact hm'
  have hm_pos : 0 < m := by linarith
  have hp₀_pos : 0 < p₀ := div_pos hm₀_pos hm_pos
  have hp₀_lt : p₀ < 1 := (div_lt_one hm_pos).mpr (by linarith)
  have hp₁_eq : p₁ = 1 - p₀ := by dsimp [p₁, p₀, m]; field_simp [hm_pos.ne']; ring
  have hm₁_eq : (m₁ : ℝ) = (1 - p₀) * m := by
    rw [← hp₁_eq]; dsimp [p₁]; rw [div_mul_cancel₀ _ hm_pos.ne']
  have hm₀_eq : (m₀ : ℝ) = p₀ * m := by dsimp [p₀]; rw [div_mul_cancel₀ _ hm_pos.ne']
  have hlog_m₁ : Real.log (m₁ : ℝ) = Real.log (1 - p₀) + Real.log m := by
    rw [hm₁_eq, Real.log_mul (sub_pos.mpr hp₀_lt).ne' hm_pos.ne']
  have hlog_m₀ : Real.log (m₀ : ℝ) = Real.log p₀ + Real.log m := by
    rw [hm₀_eq, Real.log_mul hp₀_pos.ne' hm_pos.ne']
  change _ < splitK * _
  rw [hp₁_eq, hlog_m₁, hlog_m₀]
  have hid : splitK * ((1 - p₀) * (Real.log (1 - p₀) + Real.log m) +
        p₀ * (Real.log p₀ + Real.log m)) -
      ((1 - p₀ ^ 2) * (Real.log (1 - p₀) + Real.log m) +
        p₀ ^ 2 * (Real.log p₀ + Real.log m)) =
      (splitK - 1) * Real.log m - splitH p₀ := by dsimp [splitH]; ring
  have hlog_m_ge : Real.log 28 ≤ Real.log m := Real.log_le_log (by norm_num) hm_ge
  have hk_pos : 0 < splitK - 1 := by linarith [splitK_gt_lb]
  have hlt := splitH_lt_target hp₀_pos hp₀_lt
  nlinarith

end UnionSplitThreshold

end InformationTheory
