/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Real

import PaperLib.Analysis.Calculus.MonotoneRatio.PowerSeriesQuotient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Unimodal Power Series Ratio Monotonicity Criteria

Strict monotonicity and strict antitonicity criteria for ratios of real power series
`x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)` with positive denominator coefficients `0 < b k`
and unimodal coefficient ratios `k ↦ a k / b k` (Ponnusamy–Vuorinen, 1997), complementing the
monotone Biernacki–Krzyż criteria in `PaperLib.Analysis.Calculus.MonotoneRatio.PowerSeriesQuotient`:

* `Real.powerSeriesRatioAux`: auxiliary function `(A'(x) / B'(x)) * B(x) - A(x)` whose left
  limit at `r` governs the global sign of `(A / B)'` on `(0, r)`.
* `Real.exists_tendsto_powerSeriesRatioAux_nhdsLT_of_increasing_decreasing`,
  `Real.exists_tendsto_powerSeriesRatioAux_nhdsLT_of_decreasing_increasing`: existence of the left
  limit of `Real.powerSeriesRatioAux` in `EReal` as `x → r⁻`.
* `Real.strictMonoOn_tsum_div_iff_of_unimodal`,
  `Real.strictMonoOn_tsum_div_iff_eventually_of_unimodal`,
  `Real.strictMonoOn_tsum_div_of_unimodal`,
  `Real.strictMonoOn_tsum_div_of_eventually_unimodal`: necessary and sufficient strictly increasing
  criteria for increasing-then-decreasing coefficient ratios.
* `Real.strictAntiOn_tsum_div_iff_of_unimodal`,
  `Real.strictAntiOn_tsum_div_iff_eventually_of_unimodal`,
  `Real.strictAntiOn_tsum_div_of_unimodal`,
  `Real.strictAntiOn_tsum_div_of_eventually_unimodal`: necessary and sufficient strictly decreasing
  criteria for decreasing-then-increasing coefficient ratios.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private power-series differentiation and Laguerre sign-pattern helpers -/

private lemma summable_mul_zpow_of_pos {γ : ℕ → ℝ} {r x : ℝ} (m : ℤ)
    (hγ : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ γ k * t ^ k) (hx : x ∈ Set.Ioo 0 r) :
    Summable fun k ↦ γ k * x ^ ((k : ℤ) + m) :=
  ((hγ x ⟨by linarith [hx.1, hx.2], hx.2⟩).mul_left (x ^ m)).congr fun k ↦ by
    rw [zpow_add₀ hx.1.ne', zpow_natCast]; ring

private lemma hasDerivAt_and_summable_deriv_coeffs {a : ℕ → ℝ} {r x : ℝ}
    (ha : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k) (hx : x ∈ Set.Ioo (-r) r) :
    HasDerivAt (fun t ↦ ∑' k, a k * t ^ k)
      (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) x ∧
    Summable fun k ↦ (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k := by
  have hr : 0 < r := by linarith [hx.1, hx.2]
  let R := (|x| + r) / 2
  have hxR : |x| < R := by dsimp [R]; linarith [abs_lt.mpr hx]
  have hRr : R < r := by dsimp [R]; linarith [abs_lt.mpr hx]
  have hR0 : 0 < R := (abs_nonneg x).trans_lt hxR
  let ρ := (R + r) / 2
  have hRρ : R < ρ := by dsimp [ρ]; linarith
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := hR0.trans hRρ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ha ρ ⟨by linarith, hρr⟩).tendsto_atTop_zero 1
    zero_lt_one
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖a k * ρ ^ k‖
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖a j * ρ ^ j‖ :=
    Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  have hC0 : 0 < C := by simp only [Real.norm_eq_abs] at hsum_nn; dsimp [C]; linarith
  have hC : ∀ k, ‖a k * ρ ^ k‖ ≤ C := fun k ↦ by
    by_cases hk : k < N
    · have hle := Finset.single_le_sum (f := fun j ↦ ‖a j * ρ ^ j‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)
      simp only [Real.norm_eq_abs] at hle; dsimp [C]; linarith
    · have hle : ‖a k * ρ ^ k‖ ≤ 1 := by simpa [Real.dist_eq] using (hN k (not_lt.mp hk)).le
      simp only [Real.norm_eq_abs] at hle hsum_nn; dsimp [C]; linarith
  let q := R / ρ
  have hq0 : 0 ≤ q := div_nonneg hR0.le hρ0.le
  have hq_pos : 0 < q := div_pos hR0 hρ0
  have hq1 : q < 1 := (div_lt_one hρ0).mpr hRρ
  let u : ℕ → ℝ := fun k ↦ (C / ρ) * ((k : ℝ) * q ^ (k - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have h1 : Summable fun k : ℕ ↦ (k : ℝ) * q ^ k := by
      simpa [pow_one, Real.norm_of_nonneg hq0] using summable_pow_mul_geometric_of_norm_lt_one 1
        (by simpa [Real.norm_of_nonneg hq0] using hq1)
    have hgeom' : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ k :=
      (((summable_nat_add_iff 1).mpr h1).mul_left q⁻¹).congr fun k ↦ by
        rw [pow_succ']; field_simp [hq_pos.ne']
    simpa [u] using hgeom'.mul_left (C / ρ)
  let g' : ℕ → ℝ → ℝ := fun k y ↦ a k * ((k : ℝ) * y ^ (k - 1))
  have hg' : ∀ k y, y ∈ Set.Ioo (-R) R → ‖g' k y‖ ≤ u k := by
    intro k y hy; rcases k with _ | n
    · simp [g', u]
    · have hρy : ρ ^ (n + 1) * q ^ n = ρ * R ^ n := by
        calc ρ ^ (n + 1) * q ^ n = ρ * (ρ * q) ^ n := by rw [pow_succ', mul_pow]; ring
          _ = ρ * R ^ n := by rw [mul_div_cancel₀ _ hρ0.ne']
      have hkC : ‖a (n + 1)‖ * ρ ^ (n + 1) ≤ C := by
        simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hρ0] using hC (n + 1)
      calc ‖g' (n + 1) y‖
          = ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * ‖y‖ ^ n := by
            simp only [g', norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast, Nat.add_sub_cancel]
            ring
        _ ≤ ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * R ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) (abs_lt.mpr hy).le n)
              (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
        _ = (‖a (n + 1)‖ * ρ ^ (n + 1)) * u (n + 1) / C := by
            have h1 : ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * R ^ n =
                (‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * (ρ ^ (n + 1) * q ^ n)) / ρ := by
              rw [hρy]; field_simp [hρ0.ne']
            rw [h1]; dsimp [u]; field_simp [hρ0.ne', hC0.ne']
        _ ≤ C * u (n + 1) / C := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hkC (by dsimp [u]; positivity)) hC0.le
        _ = u (n + 1) := by field_simp [hC0.ne']
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun k y _ ↦ (hasDerivAt_pow k y).const_mul (a k)) hg'
    ⟨by linarith, hR0⟩ (ha 0 ⟨by linarith, hr⟩) (abs_lt.mp hxR)
  have hsum_g' : Summable fun k ↦ g' k x :=
    Summable.of_norm_bounded hu fun k ↦ hg' k x (abs_lt.mp hxR)
  have hshift_fn : (fun k ↦ g' (k + 1) x) =
      fun k ↦ (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k := by
    ext k; simp only [g', Nat.add_sub_cancel]; ring
  have hshift : ∑' k, g' k x = ∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k := by
    rw [hsum_g'.tsum_eq_zero_add, hshift_fn]; simp [g']
  rw [hshift] at hd
  exact ⟨hd, hshift_fn ▸ (summable_nat_add_iff 1).mpr hsum_g'⟩

private lemma hasDerivAt_tsum_pow {a : ℕ → ℝ} {r x : ℝ}
    (ha : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k) (hx : x ∈ Set.Ioo (-r) r) :
    HasDerivAt (fun t ↦ ∑' k, a k * t ^ k)
      (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) x :=
  (hasDerivAt_and_summable_deriv_coeffs ha hx).1

private lemma summable_deriv_coeffs {a : ℕ → ℝ} {r x : ℝ}
    (ha : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k) (hx : x ∈ Set.Ioo (-r) r) :
    Summable fun k ↦ (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k :=
  (hasDerivAt_and_summable_deriv_coeffs ha hx).2

private lemma summable_nat_mul_zpow_of_pos {γ : ℕ → ℝ} {r x : ℝ} (m : ℤ)
    (hγ : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ γ k * t ^ k) (hx : x ∈ Set.Ioo 0 r) :
    Summable fun k ↦ γ k * (k : ℝ) * x ^ ((k : ℤ) + m) := by
  have h2 : Summable fun k ↦ γ k * (k : ℝ) * x ^ ((k : ℤ) - 1) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_deriv_coeffs hγ ⟨by linarith [hx.1, hx.2], hx.2⟩).congr fun k ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]; ring
  refine (h2.mul_left (x ^ (m + 1))).congr fun k ↦ ?_
  have hp : x ^ (m + 1) * x ^ ((k : ℤ) - 1) = x ^ ((k : ℤ) + m) := by
    rw [← zpow_add₀ hx.1.ne']; congr 1; omega
  rw [← hp]; ring

private lemma zpow_term_monotoneOn (c : ℝ) (m : ℤ)
    (h : (0 ≤ c ∧ 0 ≤ m) ∨ (c ≤ 0 ∧ m ≤ 0)) :
    MonotoneOn (fun x : ℝ ↦ c * x ^ m) (Set.Ioi 0) := by
  intro x hx _ _ hxy
  rcases h with ⟨hc, hm⟩ | ⟨hc, hm⟩
  · lift m to ℕ using hm
    exact mul_le_mul_of_nonneg_left
      (by simpa only [zpow_natCast] using pow_le_pow_left₀ hx.le hxy m) hc
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
    have hmn : m = -(n : ℤ) := by omega
    subst hmn
    simpa only [zpow_neg, zpow_natCast] using
      mul_le_mul_of_nonpos_left (inv_anti₀ (pow_pos hx n) (pow_le_pow_left₀ hx.le hxy n)) hc

private lemma zpow_term_strictMonoOn (c : ℝ) (m : ℤ)
    (h : (0 < c ∧ 0 < m) ∨ (c < 0 ∧ m < 0)) :
    StrictMonoOn (fun x : ℝ ↦ c * x ^ m) (Set.Ioi 0) := by
  intro x hx _ _ hxy
  rcases h with ⟨hc, hm⟩ | ⟨hc, hm⟩
  · lift m to ℕ using hm.le
    exact mul_lt_mul_of_pos_left
      (by simpa only [zpow_natCast] using pow_lt_pow_left₀ hxy hx.le (by omega : m ≠ 0)) hc
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm.le)
    have hmn : m = -(n : ℤ) := by omega
    subst hmn
    simpa only [zpow_neg, zpow_natCast] using mul_lt_mul_of_neg_left
      (inv_strictAnti₀ (pow_pos hx n) (pow_lt_pow_left₀ hxy hx.le (by omega : n ≠ 0))) hc

private lemma strictMonoOn_convex_pos {ψ : ℝ → ℝ} {r : ℝ} (hψ : StrictMonoOn ψ (Set.Ioo 0 r)) :
    Convex ℝ {x ∈ Set.Ioo 0 r | 0 < ψ x} := by
  intro x hx y hy a b ha hb hab
  have hmem : a * x + b * y ∈ Set.Ioo 0 r := convex_Ioo 0 r hx.1 hy.1 ha hb hab
  refine ⟨hmem, ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hx.2.trans_le (hψ.monotoneOn hx.1 hmem (by
      have : a * x + b * y - x = b * (y - x) := by linear_combination x * hab
      linarith [mul_nonneg hb (sub_nonneg.mpr hxy)]))
  · exact hy.2.trans_le (hψ.monotoneOn hy.1 hmem (by
      have : a * x + b * y - y = a * (x - y) := by linear_combination y * hab
      linarith [mul_nonneg ha (sub_nonneg.mpr hyx)]))

private lemma strictAntiOn_convex_pos {ψ₁ ψ₂ w : ℝ → ℝ} {r : ℝ}
    (hd : ∀ x ∈ Set.Ioo 0 r, HasDerivAt ψ₁ (w x * ψ₂ x) x)
    (hw : ∀ x ∈ Set.Ioo 0 r, 0 < w x)
    (hψ₂ : StrictAntiOn ψ₂ (Set.Ioo 0 r)) :
    Convex ℝ {x ∈ Set.Ioo 0 r | 0 < ψ₁ x} := by
  have hcont : ContinuousOn ψ₁ (Set.Ioo 0 r) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  intro x hx y hy a b ha hb hab
  have hmem : a * x + b * y ∈ Set.Ioo 0 r := convex_Ioo 0 r hx.1 hy.1 ha hb hab
  refine ⟨hmem, ?_⟩
  by_contra hm_le; push Not at hm_le
  simp only [smul_eq_mul] at hm_le hmem
  have ha0 : 0 < a := lt_of_le_of_ne ha fun h ↦ by
    subst h; simp only [zero_add] at hab; subst hab
    simp only [zero_mul, one_mul, zero_add] at hm_le; linarith [hy.2]
  have hb0 : 0 < b := lt_of_le_of_ne hb fun h ↦ by
    subst h; simp only [add_zero] at hab; subst hab
    simp only [one_mul, zero_mul, add_zero] at hm_le; linarith [hx.2]
  have hxy : x ≠ y := by
    rintro rfl
    have hxx : a * x + b * x = x := by linear_combination x * hab
    rw [hxx] at hm_le; linarith [hx.2]
  wlog hlt : x < y generalizing x y a b
  · exact this hy hx hb ha (by linarith) (by simpa [add_comm] using hmem)
      (by simpa [add_comm] using hm_le) hb0 ha0 hxy.symm
      (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
  have h1 : a * x + b * y - x = b * (y - x) := by linear_combination x * hab
  have hu_lt : x < a * x + b * y := by linarith [mul_pos hb0 (sub_pos.mpr hlt)]
  have h2 : y - (a * x + b * y) = a * (y - x) := by linear_combination (-y) * hab
  have hv_lt : a * x + b * y < y := by linarith [mul_pos ha0 (sub_pos.mpr hlt)]
  obtain ⟨z₁, hz₁, hs₁⟩ := exists_hasDerivAt_eq_slope ψ₁ (fun z ↦ w z * ψ₂ z) hu_lt
    (hcont.mono fun z hz ↦ ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hmem.2⟩)
    (fun z hz ↦ hd z ⟨hx.1.1.trans hz.1, hz.2.trans hmem.2⟩)
  obtain ⟨z₂, hz₂, hs₂⟩ := exists_hasDerivAt_eq_slope ψ₁ (fun z ↦ w z * ψ₂ z) hv_lt
    (hcont.mono fun z hz ↦ ⟨hmem.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩)
    (fun z hz ↦ hd z ⟨hmem.1.trans hz.1, hz.2.trans hy.1.2⟩)
  have hz₁_m : z₁ ∈ Set.Ioo 0 r := ⟨hx.1.1.trans hz₁.1, hz₁.2.trans hmem.2⟩
  have hz₂_m : z₂ ∈ Set.Ioo 0 r := ⟨hmem.1.trans hz₂.1, hz₂.2.trans hy.1.2⟩
  have hneg1 : ψ₂ z₁ < 0 := neg_of_mul_neg_right
    (by rw [hs₁]; exact div_neg_of_neg_of_pos (by linarith [hx.2]) (sub_pos.mpr hu_lt))
    (hw z₁ hz₁_m).le
  have hpos2 : 0 < ψ₂ z₂ := pos_of_mul_pos_right
    (by rw [hs₂]; exact div_pos (by linarith [hy.2]) (sub_pos.mpr hv_lt))
    (hw z₂ hz₂_m).le
  linarith [hψ₂ hz₁_m hz₂_m (hz₁.2.trans hz₂.1)]

private lemma laguerre_one_change {γ : ℕ → ℝ} {r : ℝ} (k₁ : ℕ)
    (hγ : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ γ k * t ^ k)
    (hle : ∀ k < k₁, γ k ≤ 0) (hge : ∀ k ≥ k₁, 0 ≤ γ k) (hne : ∃ k, γ k ≠ 0) :
    Convex ℝ {x ∈ Set.Ioo 0 r | 0 < ∑' k, γ k * x ^ k} ∧
    ¬ ∃ x₁ x₂ x₃, x₁ ∈ Set.Ioo 0 r ∧ x₂ ∈ Set.Ioo 0 r ∧ x₃ ∈ Set.Ioo 0 r ∧
      x₁ < x₂ ∧ x₂ < x₃ ∧
      (∑' k, γ k * x₁ ^ k) = 0 ∧ (∑' k, γ k * x₂ ^ k) = 0 ∧ (∑' k, γ k * x₃ ^ k) = 0 := by
  let ψ : ℝ → ℝ := fun x ↦ x ^ (-(k₁ : ℤ)) * ∑' k, γ k * x ^ k
  have hset : {x ∈ Set.Ioo 0 r | 0 < ∑' k, γ k * x ^ k} = {x ∈ Set.Ioo 0 r | 0 < ψ x} := by
    ext x; exact and_congr_right fun hx ↦ ⟨fun h ↦ mul_pos (zpow_pos hx.1 _) h,
      fun h ↦ pos_of_mul_pos_right h (zpow_nonneg hx.1.le _)⟩
  rw [hset]
  by_cases hother : ∃ k₀ ≠ k₁, γ k₀ ≠ 0
  · obtain ⟨k₀, hk₀_ne, hk₀_nz⟩ := hother
    have hsign : ∀ k, (0 ≤ γ k ∧ 0 ≤ (k : ℤ) - k₁) ∨ (γ k ≤ 0 ∧ (k : ℤ) - k₁ ≤ 0) := fun k ↦
      if hk : k < k₁ then Or.inr ⟨hle k hk, by omega⟩ else Or.inl ⟨hge k (not_lt.mp hk), by omega⟩
    have hψ_smono : StrictMonoOn ψ (Set.Ioo 0 r) := fun x hx y hy hxy ↦ by
      have heq : ∀ z ∈ Set.Ioo 0 r, ψ z = ∑' k, γ k * z ^ ((k : ℤ) - k₁) := fun z hz ↦ by
        dsimp [ψ]; rw [← (hγ z ⟨by linarith [hz.1, hz.2], hz.2⟩).tsum_mul_left]
        congr 1 with k; rw [sub_eq_add_neg, zpow_add₀ hz.1.ne', zpow_natCast]; ring
      rw [heq x hx, heq y hy]
      refine (summable_mul_zpow_of_pos (-(k₁ : ℤ)) hγ hx).tsum_lt_tsum
        (fun k ↦ zpow_term_monotoneOn _ _ (hsign k) hx.1 hy.1 hxy.le) (i := k₀) ?_
        (summable_mul_zpow_of_pos (-(k₁ : ℤ)) hγ hy)
      rcases hsign k₀ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact zpow_term_strictMonoOn _ _
          (Or.inl ⟨lt_of_le_of_ne h1 hk₀_nz.symm, by omega⟩) hx.1 hy.1 hxy
      · exact zpow_term_strictMonoOn _ _
          (Or.inr ⟨lt_of_le_of_ne h1 hk₀_nz, by omega⟩) hx.1 hy.1 hxy
    refine ⟨strictMonoOn_convex_pos hψ_smono, ?_⟩
    rintro ⟨x₁, x₂, _, hx₁, hx₂, _, h12, _, hz₁, hz₂, _⟩
    exact (hψ_smono hx₁ hx₂ h12).ne (by dsimp [ψ]; rw [hz₁, hz₂, mul_zero, mul_zero])
  · push Not at hother
    obtain ⟨k, hk_nz⟩ := hne
    have hkk₁ : k = k₁ := by by_contra hne'; exact hk_nz (hother k hne')
    subst hkk₁
    have hall : ∀ x ∈ Set.Ioo 0 r, 0 < ψ x := fun x hx ↦ by
      dsimp [ψ]; rw [tsum_eq_single k (fun j hj ↦ by simp [hother j hj])]
      exact mul_pos (zpow_pos hx.1 _)
        (mul_pos (lt_of_le_of_ne (hge k le_rfl) hk_nz.symm) (pow_pos hx.1 k))
    refine ⟨fun x hx y hy a b ha hb hab ↦ ⟨convex_Ioo 0 r hx.1 hy.1 ha hb hab,
      hall _ (convex_Ioo 0 r hx.1 hy.1 ha hb hab)⟩, ?_⟩
    rintro ⟨x₁, _, _, hx₁, _, _, _, _, hz₁, _, _⟩
    exact (hall x₁ hx₁).ne' (by dsimp [ψ]; rw [hz₁, mul_zero])

private lemma laguerre_two_change_deriv {γ : ℕ → ℝ} {r x : ℝ} (k₁ k₂ : ℕ)
    (hγ : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ γ k * t ^ k) (hx : x ∈ Set.Ioo 0 r) :
    HasDerivAt (fun t ↦ t ^ (-(k₁ : ℤ)) * ∑' k, γ k * t ^ k)
      (x ^ ((k₂ : ℤ) - k₁ - 1) * ∑' k, γ k * ((k : ℝ) - k₁) * x ^ ((k : ℤ) - k₂)) x := by
  have hxIoo : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hprod := (hasDerivAt_zpow (-(k₁ : ℤ)) x (Or.inl hx.1.ne')).mul (hasDerivAt_tsum_pow hγ hxIoo)
  have hs_nat : Summable fun k ↦ γ k * (k : ℝ) * x ^ ((k : ℤ) - 1) := by
    simpa [sub_eq_add_neg] using summable_nat_mul_zpow_of_pos (-1) hγ hx
  have hd2_eq : (∑' k, (((k + 1 : ℕ) : ℝ) * γ (k + 1)) * x ^ k) =
      ∑' k, γ k * (k : ℝ) * x ^ ((k : ℤ) - 1) := by
    rw [hs_nat.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, zpow_natCast]
    congr 1 with k; ring
  have hs3 : Summable fun k ↦ γ k * ((k : ℝ) - k₁) * x ^ ((k : ℤ) - k₂) := by
    refine ((summable_nat_mul_zpow_of_pos (-(k₂ : ℤ)) hγ hx).sub
      ((summable_mul_zpow_of_pos (-(k₂ : ℤ)) hγ hx).mul_left (k₁ : ℝ))).congr fun k ↦ ?_
    simp only [sub_eq_add_neg]; ring
  have hval : (((-(k₁ : ℤ) : ℤ) : ℝ) * x ^ (-(k₁ : ℤ) - 1)) * (∑' k, γ k * x ^ k) +
      x ^ (-(k₁ : ℤ)) * (∑' k, (((k + 1 : ℕ) : ℝ) * γ (k + 1)) * x ^ k) =
      x ^ ((k₂ : ℤ) - k₁ - 1) * ∑' k, γ k * ((k : ℝ) - k₁) * x ^ ((k : ℤ) - k₂) := by
    rw [hd2_eq, ← (hγ x hxIoo).tsum_mul_left, ← hs_nat.tsum_mul_left,
      ← ((hγ x hxIoo).mul_left _).tsum_add (hs_nat.mul_left _), ← hs3.tsum_mul_left]
    congr 1 with k
    have hp1 : x ^ (-(k₁ : ℤ) - 1) * x ^ k = x ^ ((k : ℤ) - k₁ - 1) := by
      rw [← zpow_natCast x k, ← zpow_add₀ hx.1.ne']; congr 1; omega
    have hp2 : x ^ (-(k₁ : ℤ)) * x ^ ((k : ℤ) - 1) = x ^ ((k : ℤ) - k₁ - 1) := by
      rw [← zpow_add₀ hx.1.ne']; congr 1; omega
    have hp3 : x ^ ((k₂ : ℤ) - k₁ - 1) * x ^ ((k : ℤ) - k₂) = x ^ ((k : ℤ) - k₁ - 1) := by
      rw [← zpow_add₀ hx.1.ne']; congr 1; omega
    calc (((-(k₁ : ℤ) : ℤ) : ℝ) * x ^ (-(k₁ : ℤ) - 1)) * (γ k * x ^ k) +
          x ^ (-(k₁ : ℤ)) * (γ k * (k : ℝ) * x ^ ((k : ℤ) - 1))
        = γ k * ((-(k₁ : ℝ)) * (x ^ (-(k₁ : ℤ) - 1) * x ^ k) +
            (k : ℝ) * (x ^ (-(k₁ : ℤ)) * x ^ ((k : ℤ) - 1))) := by
          simp only [Int.cast_neg, Int.cast_natCast]; ring
      _ = x ^ ((k₂ : ℤ) - k₁ - 1) * (γ k * ((k : ℝ) - k₁) * x ^ ((k : ℤ) - k₂)) := by
          rw [hp1, hp2, ← hp3]; ring
  rwa [hval] at hprod

private lemma laguerre_two_change {γ : ℕ → ℝ} {r : ℝ} (k₁ k₂ : ℕ) (hk12 : k₁ ≤ k₂)
    (hγ : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ γ k * t ^ k)
    (hleft : ∀ k < k₁, γ k ≤ 0) (hmid : ∀ k, k₁ ≤ k → k ≤ k₂ → 0 ≤ γ k)
    (hright : ∀ k > k₂, γ k ≤ 0) (hne : ∃ k, γ k ≠ 0) :
    Convex ℝ {x ∈ Set.Ioo 0 r | 0 < ∑' k, γ k * x ^ k} ∧
    ¬ ∃ x₁ x₂ x₃, x₁ ∈ Set.Ioo 0 r ∧ x₂ ∈ Set.Ioo 0 r ∧ x₃ ∈ Set.Ioo 0 r ∧
      x₁ < x₂ ∧ x₂ < x₃ ∧
      (∑' k, γ k * x₁ ^ k) = 0 ∧ (∑' k, γ k * x₂ ^ k) = 0 ∧ (∑' k, γ k * x₃ ^ k) = 0 := by
  by_cases hother : ∃ k₀, k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ γ k₀ ≠ 0
  · obtain ⟨k₀, hk₀1, hk₀2, hk₀_nz⟩ := hother
    let c : ℕ → ℝ := fun k ↦ -(γ k * ((k : ℝ) - k₁))
    have hc_sign : ∀ k, (0 ≤ c k ∧ 0 ≤ (k : ℤ) - k₂) ∨ (c k ≤ 0 ∧ (k : ℤ) - k₂ ≤ 0) := fun k ↦ by
      dsimp [c]
      by_cases hk1 : k < k₁
      · exact Or.inr ⟨neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos (hleft k hk1)
          (sub_nonpos.mpr (Nat.cast_le.mpr hk1.le))), by omega⟩
      · by_cases hk2 : k ≤ k₂
        · exact Or.inr ⟨neg_nonpos.mpr (mul_nonneg (hmid k (not_lt.mp hk1) hk2)
            (sub_nonneg.mpr (Nat.cast_le.mpr (not_lt.mp hk1)))), by omega⟩
        · exact Or.inl ⟨neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hright k (not_le.mp hk2))
            (sub_nonneg.mpr (Nat.cast_le.mpr (hk12.trans (not_le.mp hk2).le)))), by omega⟩
    let ψ₁ : ℝ → ℝ := fun x ↦ x ^ (-(k₁ : ℤ)) * ∑' k, γ k * x ^ k
    let ψ₂ : ℝ → ℝ := fun x ↦ ∑' k, γ k * ((k : ℝ) - k₁) * x ^ ((k : ℤ) - k₂)
    have hψ₂_santi : StrictAntiOn ψ₂ (Set.Ioo 0 r) := fun x hx y hy hxy ↦ by
      have hs : ∀ z ∈ Set.Ioo 0 r, Summable fun k ↦ c k * z ^ ((k : ℤ) - k₂) := fun z hz ↦
        (((summable_nat_mul_zpow_of_pos (-(k₂ : ℤ)) hγ hz).sub
          ((summable_mul_zpow_of_pos (-(k₂ : ℤ)) hγ hz).mul_left (k₁ : ℝ))).neg).congr
          fun k ↦ by dsimp [c]; simp only [sub_eq_add_neg]; ring
      have hc0_nz : c k₀ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hk₀_nz
        (sub_ne_zero.mpr (by exact_mod_cast hk₀1)))
      have hneg := (hs x hx).tsum_lt_tsum
        (fun k ↦ zpow_term_monotoneOn _ _ (hc_sign k) hx.1 hy.1 hxy.le) (i := k₀) ?_ (hs y hy)
      · have heq : ∀ z, (∑' k, c k * z ^ ((k : ℤ) - k₂)) = -ψ₂ z := fun z ↦ by
          rw [← tsum_neg]; congr 1 with k; dsimp [c]; ring
        rw [heq x, heq y] at hneg; linarith
      · rcases hc_sign k₀ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact zpow_term_strictMonoOn _ _
            (Or.inl ⟨lt_of_le_of_ne h1 hc0_nz.symm, by omega⟩) hx.1 hy.1 hxy
        · exact zpow_term_strictMonoOn _ _
            (Or.inr ⟨lt_of_le_of_ne h1 hc0_nz, by omega⟩) hx.1 hy.1 hxy
    have hset : {x ∈ Set.Ioo 0 r | 0 < ∑' k, γ k * x ^ k} = {x ∈ Set.Ioo 0 r | 0 < ψ₁ x} := by
      ext x; exact and_congr_right fun hx ↦ ⟨fun h ↦ mul_pos (zpow_pos hx.1 _) h,
        fun h ↦ pos_of_mul_pos_right h (zpow_nonneg hx.1.le _)⟩
    rw [hset]
    refine ⟨strictAntiOn_convex_pos (fun x hx ↦ laguerre_two_change_deriv k₁ k₂ hγ hx)
      (fun x hx ↦ zpow_pos hx.1 _) hψ₂_santi, ?_⟩
    rintro ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h23, hz₁, hz₂, hz₃⟩
    have hcont : ContinuousOn ψ₁ (Set.Ioo 0 r) := fun x hx ↦
      (laguerre_two_change_deriv k₁ k₂ hγ hx).continuousAt.continuousWithinAt
    obtain ⟨z₁, hz₁', hd₁⟩ := exists_deriv_eq_zero h12
      (hcont.mono fun z hz ↦ ⟨hx₁.1.trans_le hz.1, hz.2.trans_lt hx₂.2⟩)
      (by dsimp [ψ₁]; rw [hz₁, hz₂, mul_zero, mul_zero])
    obtain ⟨z₂, hz₂', hd₂⟩ := exists_deriv_eq_zero h23
      (hcont.mono fun z hz ↦ ⟨hx₂.1.trans_le hz.1, hz.2.trans_lt hx₃.2⟩)
      (by dsimp [ψ₁]; rw [hz₂, hz₃, mul_zero, mul_zero])
    have hz₁_m : z₁ ∈ Set.Ioo 0 r := ⟨hx₁.1.trans hz₁'.1, hz₁'.2.trans hx₂.2⟩
    have hz₂_m : z₂ ∈ Set.Ioo 0 r := ⟨hx₂.1.trans hz₂'.1, hz₂'.2.trans hx₃.2⟩
    rw [(laguerre_two_change_deriv k₁ k₂ hγ hz₁_m).deriv] at hd₁
    rw [(laguerre_two_change_deriv k₁ k₂ hγ hz₂_m).deriv] at hd₂
    have h1 : ψ₂ z₁ = 0 := (mul_eq_zero.mp hd₁).resolve_left (zpow_pos hz₁_m.1 _).ne'
    have h2 : ψ₂ z₂ = 0 := (mul_eq_zero.mp hd₂).resolve_left (zpow_pos hz₂_m.1 _).ne'
    exact (hψ₂_santi hz₁_m hz₂_m (hz₁'.2.trans hz₂'.1)).ne' (h1.trans h2.symm)
  · push Not at hother
    have hall : ∀ x ∈ Set.Ioo 0 r, 0 < ∑' k, γ k * x ^ k := fun x hx ↦ by
      rw [tsum_eq_sum (s := ({k₁, k₂} : Finset ℕ)) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hother j hj.1 hj.2]]
      obtain ⟨k, hk_nz⟩ := hne
      have hkn : k = k₁ ∨ k = k₂ := by by_contra h; push Not at h; exact hk_nz (hother k h.1 h.2)
      refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨k, by rcases hkn with rfl | rfl <;> simp, ?_⟩
      · rcases Finset.mem_insert.mp hj with h | hj'
        · rw [h]; exact mul_nonneg (hmid k₁ le_rfl hk12) (pow_nonneg hx.1.le _)
        · rw [Finset.mem_singleton.mp hj']
          exact mul_nonneg (hmid k₂ hk12 le_rfl) (pow_nonneg hx.1.le _)
      · rcases hkn with h | h <;> rw [h]
        · exact mul_pos (lt_of_le_of_ne (hmid k₁ le_rfl hk12) (h ▸ hk_nz).symm) (pow_pos hx.1 _)
        · exact mul_pos (lt_of_le_of_ne (hmid k₂ hk12 le_rfl) (h ▸ hk_nz).symm) (pow_pos hx.1 _)
    refine ⟨fun x hx y hy a b ha hb hab ↦ ⟨convex_Ioo 0 r hx.1 hy.1 ha hb hab,
      hall _ (convex_Ioo 0 r hx.1 hy.1 ha hb hab)⟩, ?_⟩
    rintro ⟨x₁, _, _, hx₁, _, _, _, _, hz₁, _, _⟩
    exact (hall x₁ hx₁).ne' hz₁

/-! ### Private unimodal ratio helpers and theorems -/

private lemma deriv_ratio_level_props {a b : ℕ → ℝ} {r : ℝ} {m' : ℕ}
    (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hmono : MonotoneOn (fun k ↦ a (k + 1) / b (k + 1)) (Set.Iic m'))
    (hanti : AntitoneOn (fun k ↦ a (k + 1) / b (k + 1)) (Set.Ici m'))
    (hne : ∃ k, a (k + 1) / b (k + 1) ≠ a 1 / b 1) (lam : ℝ) :
    let Q : ℝ → ℝ := fun x ↦
      (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) /
      (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k)
    Convex ℝ {x ∈ Set.Ioo 0 r | lam < Q x} ∧
    ¬ ∃ x₁ x₂ x₃, x₁ ∈ Set.Ioo 0 r ∧ x₂ ∈ Set.Ioo 0 r ∧ x₃ ∈ Set.Ioo 0 r ∧
      x₁ < x₂ ∧ x₂ < x₃ ∧ Q x₁ = lam ∧ Q x₂ = lam ∧ Q x₃ = lam := by
  intro Q
  let d : ℕ → ℝ := fun k ↦ a (k + 1) / b (k + 1)
  let γ : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * b (k + 1) * (d k - lam)
  have hγ_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ γ k * t ^ k := fun t ht ↦
    ((summable_deriv_coeffs ha_sum ht).sub
      ((summable_deriv_coeffs hb_sum ht).mul_left lam)).congr fun k ↦ by
      dsimp [γ, d]; field_simp [(hb (k + 1)).ne']
  have hγ_nz : ∃ k, γ k ≠ 0 := by
    by_cases h0 : d 0 = lam
    · obtain ⟨k, hk⟩ := hne
      exact ⟨k, mul_ne_zero (mul_ne_zero (by positivity) (hb (k + 1)).ne')
        (sub_ne_zero.mpr (h0 ▸ hk))⟩
    · exact ⟨0, mul_ne_zero (mul_ne_zero (by positivity) (hb 1).ne') (sub_ne_zero.mpr h0)⟩
  have hB1_pos : ∀ x ∈ Set.Ioo 0 r, 0 < ∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k := by
    intro x hx; have hxIoo : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1, hx.2], hx.2⟩
    exact (summable_deriv_coeffs hb_sum hxIoo).tsum_pos
      (fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb _).le) (pow_nonneg hx.1.le _)) 0
      (mul_pos (mul_pos (by positivity) (hb 1)) (by simp))
  have hsum_eq : ∀ x ∈ Set.Ioo 0 r, ∑' k, γ k * x ^ k =
      (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k) * (Q x - lam) := by
    intro x hx; have hxIoo : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1, hx.2], hx.2⟩
    have heq : ∑' k, γ k * x ^ k = (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) -
        lam * ∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k := by
      rw [← (summable_deriv_coeffs hb_sum hxIoo).tsum_mul_left,
        ← (summable_deriv_coeffs ha_sum hxIoo).tsum_sub
          ((summable_deriv_coeffs hb_sum hxIoo).mul_left lam)]
      congr 1 with k; dsimp [γ, d]; field_simp [(hb (k + 1)).ne']
    rw [heq]; dsimp [Q]; rw [mul_sub, mul_div_cancel₀ _ (hB1_pos x hx).ne']; ring
  have hset : {x ∈ Set.Ioo 0 r | lam < Q x} = {x ∈ Set.Ioo 0 r | 0 < ∑' k, γ k * x ^ k} := by
    ext x; refine and_congr_right fun hx ↦ ?_
    rw [hsum_eq x hx, mul_pos_iff_of_pos_left (hB1_pos x hx), sub_pos]
  rw [hset]
  have hzero : ∀ x ∈ Set.Ioo 0 r, Q x = lam ↔ ∑' k, γ k * x ^ k = 0 := fun x hx ↦ by
    rw [hsum_eq x hx, mul_eq_zero, or_iff_right (hB1_pos x hx).ne', sub_eq_zero]
  by_cases hex : ∃ k, lam < d k
  · classical
    let k₁ := Nat.find hex
    have hk₁_gt : lam < d k₁ := Nat.find_spec hex
    have hleft : ∀ k < k₁, γ k ≤ 0 := fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg _) (hb _).le) (sub_nonpos.mpr (not_lt.mp (Nat.find_min hex hk)))
    have hk₁_le : k₁ ≤ m' := by
      by_contra hgt; push Not at hgt
      have hdm : d m' ≤ lam := not_lt.mp (Nat.find_min hex hgt)
      linarith [hanti (le_rfl : m' ≤ m') hgt.le hgt.le]
    by_cases htail : ∀ k ≥ m', lam < d k
    · have hge : ∀ k ≥ k₁, 0 ≤ γ k := fun k hk ↦ mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hb _).le) (sub_nonneg.mpr (by
          rcases le_total k m' with hkm | hmk
          · exact hk₁_gt.le.trans (hmono (hk.trans hkm) hkm hk)
          · exact (htail k hmk).le))
      obtain ⟨hc, h3⟩ := laguerre_one_change k₁ hγ_sum hleft hge hγ_nz
      exact ⟨hc, fun ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h23, hz₁, hz₂, hz₃⟩ ↦ h3 ⟨x₁, x₂, x₃,
        hx₁, hx₂, hx₃, h12, h23, (hzero x₁ hx₁).mp hz₁, (hzero x₂ hx₂).mp hz₂,
        (hzero x₃ hx₃).mp hz₃⟩⟩
    · push Not at htail
      let ks := Nat.find (show ∃ k, m' ≤ k ∧ d k ≤ lam from htail)
      have hks_spec := Nat.find_spec (show ∃ k, m' ≤ k ∧ d k ≤ lam from htail)
      have hks_gt : m' < ks := lt_of_le_of_ne hks_spec.1 fun h ↦ by
        have h2 := hks_spec.2; dsimp [ks] at h; rw [← h] at h2
        linarith [hmono hk₁_le (le_rfl : m' ≤ m') hk₁_le]
      let k₂ := ks - 1
      have hmid : ∀ k, k₁ ≤ k → k ≤ k₂ → 0 ≤ γ k := fun k hk1 hk2 ↦ mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hb _).le) (sub_nonneg.mpr (by
          rcases le_total k m' with hkm | hmk
          · exact hk₁_gt.le.trans (hmono (hk1.trans hkm) hkm hk1)
          · by_contra hle; push Not at hle
            exact Nat.find_min (show ∃ k, m' ≤ k ∧ d k ≤ lam from htail) (by omega : k < ks)
              ⟨hmk, hle.le⟩))
      have hright : ∀ k > k₂, γ k ≤ 0 := fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Nat.cast_nonneg _) (hb _).le) (sub_nonpos.mpr
          ((hanti hks_spec.1 (by omega : m' ≤ k) (by omega : ks ≤ k)).trans hks_spec.2))
      obtain ⟨hc, h3⟩ := laguerre_two_change k₁ k₂ (by omega) hγ_sum hleft hmid hright hγ_nz
      exact ⟨hc, fun ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h23, hz₁, hz₂, hz₃⟩ ↦ h3 ⟨x₁, x₂, x₃,
        hx₁, hx₂, hx₃, h12, h23, (hzero x₁ hx₁).mp hz₁, (hzero x₂ hx₂).mp hz₂,
        (hzero x₃ hx₃).mp hz₃⟩⟩
  · push Not at hex
    have hall_le : ∀ k, γ k ≤ 0 := fun k ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg _) (hb _).le) (sub_nonpos.mpr (hex k))
    refine ⟨fun x hx _ _ _ _ _ _ _ ↦ ?_, ?_⟩
    · have hle : ∑' k, γ k * x ^ k ≤ 0 := tsum_nonpos fun k ↦
        mul_nonpos_of_nonpos_of_nonneg (hall_le k) (pow_nonneg hx.1.1.le _)
      linarith [hx.2]
    · rintro ⟨x₁, _, _, hx₁, _, _, _, _, hz₁, _, _⟩
      have hz := (hzero x₁ hx₁).mp hz₁
      have hxIoo : x₁ ∈ Set.Ioo (-r) r := ⟨by linarith [hx₁.1, hx₁.2], hx₁.2⟩
      obtain ⟨k, hk_nz⟩ := hγ_nz
      have hle := (hγ_sum x₁ hxIoo).neg.tsum_pos
        (fun j ↦ neg_nonneg.mpr
          (mul_nonpos_of_nonpos_of_nonneg (hall_le j) (pow_nonneg hx₁.1.le _)))
        k (neg_pos.mpr (mul_neg_of_neg_of_pos (lt_of_le_of_ne (hall_le k) hk_nz)
          (pow_pos hx₁.1 _)))
      rw [tsum_neg, neg_pos] at hle; linarith

/-! ### Auxiliary function `powerSeriesRatioAux` and public API -/

/-- Auxiliary function `H(x) = (A'(x) / B'(x)) * B(x) - A(x)` appearing in the Ponnusamy–Vuorinen
unimodal power series ratio monotonicity criterion. -/
noncomputable def powerSeriesRatioAux (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  (deriv (fun t ↦ ∑' k, a k * t ^ k) x / deriv (fun t ↦ ∑' k, b k * t ^ k) x) *
    (∑' k, b k * x ^ k) - ∑' k, a k * x ^ k

/-- Defining equation for `powerSeriesRatioAux`. -/
theorem powerSeriesRatioAux_def (a b : ℕ → ℝ) :
    powerSeriesRatioAux a b = fun x ↦
      (deriv (fun t ↦ ∑' k, a k * t ^ k) x / deriv (fun t ↦ ∑' k, b k * t ^ k) x) *
        (∑' k, b k * x ^ k) - ∑' k, a k * x ^ k := by
  rfl

/-- Pointwise evaluation formula for `powerSeriesRatioAux`. -/
@[simp]
theorem powerSeriesRatioAux_apply (a b : ℕ → ℝ) (x : ℝ) :
    powerSeriesRatioAux a b x =
      (deriv (fun t ↦ ∑' k, a k * t ^ k) x / deriv (fun t ↦ ∑' k, b k * t ^ k) x) *
        (∑' k, b k * x ^ k) - ∑' k, a k * x ^ k := by
  rfl

/-- Negating the numerator sequence negates `powerSeriesRatioAux`. -/
theorem powerSeriesRatioAux_neg_left (a b : ℕ → ℝ) (x : ℝ) :
    powerSeriesRatioAux (-a) b x = -powerSeriesRatioAux a b x := by
  simp only [powerSeriesRatioAux_apply, Pi.neg_apply, neg_mul, tsum_neg, deriv.fun_neg]
  ring

/-! ### Private analytic helpers for `powerSeriesRatioAux` -/

private lemma deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} {a b x d : ℝ}
    (hf : MonotoneOn f (Set.Ioo a b)) (hd : HasDerivAt f d x) (hx : x ∈ Set.Ioo a b) :
    0 ≤ d := by
  have hslope : Tendsto (fun t ↦ (f (x + t) - f x) / t) (𝓝[>] 0) (𝓝 d) := by
    have h1 := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
    simpa [smul_eq_mul, inv_mul_eq_div] using h1
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with t ht
  have hxt : x + t ∈ Set.Ioo a b :=
    ⟨hx.1.trans (lt_add_of_pos_right x ht.1), by linarith [ht.2]⟩
  exact div_nonneg (sub_nonneg.mpr (hf hx hxt (le_add_of_nonneg_right ht.1.le))) ht.1.le

private lemma deriv_nonpos_of_antitoneOn {f : ℝ → ℝ} {a b x d : ℝ}
    (hf : AntitoneOn f (Set.Ioo a b)) (hd : HasDerivAt f d x) (hx : x ∈ Set.Ioo a b) :
    d ≤ 0 := by
  have hneg : MonotoneOn (-f) (Set.Ioo a b) :=
    fun u hu v hv huv ↦ neg_le_neg (hf hu hv huv)
  linarith [deriv_nonneg_of_monotoneOn hneg hd.neg hx]

private lemma tsum_denom_pos_of_mem_Ioo {b : ℕ → ℝ} {r x : ℝ}
    (hb : ∀ k, 0 < b k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k)
    (hx : x ∈ Set.Ioo 0 r) :
    0 < ∑' k, b k * x ^ k :=
  PaperLib.Real.tsum_mul_pow_pos_of_pos hb (hb_sum x ⟨by linarith [hx.1, hx.2], hx.2⟩) hx.1.le

private lemma tsum_deriv_denom_pos_of_mem_Ico {b : ℕ → ℝ} {r x : ℝ}
    (hb : ∀ k, 0 < b k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k)
    (hx : x ∈ Set.Ico 0 r) :
    0 < ∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k :=
  (summable_deriv_coeffs hb_sum ⟨by linarith [hx.1, hx.2], hx.2⟩).tsum_pos
    (fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb _).le) (pow_nonneg hx.1 _))
    0 (by simp [hb 1])

private lemma powerSeriesRatioAux_eq_of_mem_Ico {a b : ℕ → ℝ} {r x : ℝ}
    (ha_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k)
    (hx : x ∈ Set.Ico 0 r) :
    powerSeriesRatioAux a b x =
      ((∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) /
        (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k)) *
        (∑' k, b k * x ^ k) - ∑' k, a k * x ^ k := by
  have hxIoo : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1, hx.2], hx.2⟩
  rw [powerSeriesRatioAux_apply, (hasDerivAt_tsum_pow ha_sum hxIoo).deriv,
    (hasDerivAt_tsum_pow hb_sum hxIoo).deriv]

private lemma hasDerivAt_tsum_div {a b : ℕ → ℝ} {r x : ℝ}
    (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k)
    (hx : x ∈ Set.Ioo 0 r) :
    HasDerivAt (fun t ↦ (∑' k, a k * t ^ k) / (∑' k, b k * t ^ k))
      (((∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k) /
        (∑' k, b k * x ^ k) ^ 2) * powerSeriesRatioAux a b x) x := by
  have hxIoo : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hB : 0 < ∑' k, b k * x ^ k := tsum_denom_pos_of_mem_Ioo hb hb_sum hx
  have hB1 : 0 < ∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k :=
    tsum_deriv_denom_pos_of_mem_Ico hb hb_sum ⟨hx.1.le, hx.2⟩
  have hd := (hasDerivAt_tsum_pow ha_sum hxIoo).div
    (hasDerivAt_tsum_pow hb_sum hxIoo) hB.ne'
  have hval :
      ((∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) * (∑' k, b k * x ^ k) -
        (∑' k, a k * x ^ k) * (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k)) /
        (∑' k, b k * x ^ k) ^ 2 =
      ((∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k) /
        (∑' k, b k * x ^ k) ^ 2) * powerSeriesRatioAux a b x := by
    rw [powerSeriesRatioAux_eq_of_mem_Ico ha_sum hb_sum ⟨hx.1.le, hx.2⟩]
    field_simp [hB.ne', hB1.ne']
  rwa [hval] at hd

private lemma continuousOn_deriv_ratio {a b : ℕ → ℝ} {r : ℝ}
    (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k) :
    ContinuousOn
      (fun x ↦ (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) /
        (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k)) (Set.Ico 0 r) := by
  have hcont : ∀ f : ℕ → ℝ, (∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ f k * t ^ k) →
      ContinuousOn (fun x ↦ ∑' k, f k * x ^ k) (Set.Ico 0 r) := fun f hf x hx ↦
    (hasDerivAt_tsum_pow hf ⟨by linarith [hx.1, hx.2], hx.2⟩).continuousAt.continuousWithinAt
  exact (hcont _ fun t ht ↦ summable_deriv_coeffs ha_sum ht).div
    (hcont _ fun t ht ↦ summable_deriv_coeffs hb_sum ht) fun x hx ↦
      (tsum_deriv_denom_pos_of_mem_Ico hb hb_sum hx).ne'

private lemma continuousOn_powerSeriesRatioAux {a b : ℕ → ℝ} {r : ℝ}
    (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k) :
    ContinuousOn (powerSeriesRatioAux a b) (Set.Ico 0 r) := by
  have hcont : ∀ f : ℕ → ℝ, (∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ f k * t ^ k) →
      ContinuousOn (fun x ↦ ∑' k, f k * x ^ k) (Set.Ico 0 r) := fun f hf x hx ↦
    (hasDerivAt_tsum_pow hf ⟨by linarith [hx.1, hx.2], hx.2⟩).continuousAt.continuousWithinAt
  have haux : ContinuousOn (fun x ↦
      ((∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) /
        (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k)) *
        (∑' k, b k * x ^ k) - ∑' k, a k * x ^ k) (Set.Ico 0 r) :=
    ((continuousOn_deriv_ratio hb ha_sum hb_sum).mul (hcont b hb_sum)).sub (hcont a ha_sum)
  exact haux.congr fun x hx ↦ powerSeriesRatioAux_eq_of_mem_Ico ha_sum hb_sum hx

private lemma hasDerivAt_deriv_ratio {a b : ℕ → ℝ} {r x : ℝ}
    (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k)
    (hx : x ∈ Set.Ioo 0 r) :
    HasDerivAt
      (fun t ↦ (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * t ^ k) /
        (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * t ^ k))
      (deriv (fun t ↦ (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * t ^ k) /
        (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * t ^ k)) x) x := by
  have hxIoo : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1, hx.2], hx.2⟩
  exact ((hasDerivAt_tsum_pow (fun t ht ↦ summable_deriv_coeffs ha_sum ht) hxIoo).div
    (hasDerivAt_tsum_pow (fun t ht ↦ summable_deriv_coeffs hb_sum ht) hxIoo)
    (tsum_deriv_denom_pos_of_mem_Ico hb hb_sum ⟨hx.1.le, hx.2⟩).ne').differentiableAt.hasDerivAt

private lemma hasDerivAt_powerSeriesRatioAux {a b : ℕ → ℝ} {r x : ℝ}
    (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k)
    (hx : x ∈ Set.Ioo 0 r) :
    HasDerivAt (powerSeriesRatioAux a b)
      (deriv (fun t ↦ (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * t ^ k) /
        (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * t ^ k)) x *
        (∑' k, b k * x ^ k)) x := by
  let A : ℝ → ℝ := fun t ↦ ∑' k, a k * t ^ k
  let B : ℝ → ℝ := fun t ↦ ∑' k, b k * t ^ k
  let A₁ : ℝ → ℝ := fun t ↦ ∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * t ^ k
  let B₁ : ℝ → ℝ := fun t ↦ ∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * t ^ k
  let Q : ℝ → ℝ := fun t ↦ A₁ t / B₁ t
  have hxIoo : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hB1 : B₁ x ≠ 0 := (tsum_deriv_denom_pos_of_mem_Ico hb hb_sum ⟨hx.1.le, hx.2⟩).ne'
  have hd := ((hasDerivAt_deriv_ratio hb ha_sum hb_sum hx).mul
    (hasDerivAt_tsum_pow hb_sum hxIoo)).sub (hasDerivAt_tsum_pow ha_sum hxIoo)
  have heq : deriv Q x * B x + Q x * B₁ x - A₁ x = deriv Q x * B x := by
    dsimp [Q]; field_simp [hB1]; ring
  rw [heq] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
    fun t ht ↦ powerSeriesRatioAux_eq_of_mem_Ico ha_sum hb_sum ⟨ht.1.le, ht.2⟩)

private lemma antitoneOn_powerSeriesRatioAux_of_antitone {a b : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k)
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Ici 0)) :
    AntitoneOn (powerSeriesRatioAux a b) (Set.Ioo 0 r) := by
  let a' : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * a (k + 1)
  let b' : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * b (k + 1)
  let Q : ℝ → ℝ := fun t ↦ (∑' k, a' k * t ^ k) / (∑' k, b' k * t ^ k)
  have hQ_anti : AntitoneOn Q (Set.Ioo 0 r) :=
    PaperLib.Real.antitoneOn_tsum_div_of_antitone
      (fun k ↦ mul_pos (by positivity) (hb (k + 1)))
      (fun t ht ↦ summable_deriv_coeffs ha_sum ⟨by linarith [ht.1, ht.2], ht.2⟩)
      (fun t ht ↦ summable_deriv_coeffs hb_sum ⟨by linarith [ht.1, ht.2], ht.2⟩)
      (fun i j hij ↦ by
        have hi0 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [a', b']
        rw [mul_div_mul_left _ _ hi0, mul_div_mul_left _ _ hj0]
        exact hanti (Nat.zero_le _) (Nat.zero_le _) (Nat.add_le_add_right hij 1))
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 r)
    ((continuousOn_powerSeriesRatioAux hb ha_sum hb_sum).mono Ioo_subset_Ico_self)
    (fun x hx ↦ (hasDerivAt_powerSeriesRatioAux hb ha_sum hb_sum
      (by simpa [interior_Ioo] using hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hdH := hasDerivAt_powerSeriesRatioAux hb ha_sum hb_sum hx
  have hdQ := hasDerivAt_deriv_ratio hb ha_sum hb_sum hx
  have hQ_np : deriv Q x ≤ 0 := deriv_nonpos_of_antitoneOn hQ_anti hdQ hx
  have hB_pos : 0 < ∑' k, b k * x ^ k := tsum_denom_pos_of_mem_Ioo hb hb_sum hx
  rw [hdH.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg hQ_np hB_pos.le

private lemma exists_mem_Ioo_powerSeriesRatioAux_neg_of_antitone {a b : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k)
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Ici 0))
    (hstrict : ∃ i j, i < j ∧ a j / b j < a i / b i) :
    ∃ x₀ ∈ Set.Ioo 0 r, powerSeriesRatioAux a b x₀ < 0 ∧
      ∀ x ∈ Set.Ioo x₀ r, powerSeriesRatioAux a b x ≤ powerSeriesRatioAux a b x₀ := by
  let f : ℝ → ℝ := fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)
  have hf_santi : StrictAntiOn f (Set.Ioo 0 r) :=
    PaperLib.Real.strictAntiOn_tsum_div_of_antitone_exists_gt hb
      (fun t ht ↦ ha_sum t ⟨by linarith [ht.1, ht.2], ht.2⟩)
      (fun t ht ↦ hb_sum t ⟨by linarith [ht.1, ht.2], ht.2⟩)
      (fun i j hij ↦ hanti (Nat.zero_le i) (Nat.zero_le j) hij) hstrict
  have hx1 : r / 4 ∈ Set.Ioo 0 r := ⟨by linarith, by linarith⟩
  have hx2 : 3 * r / 4 ∈ Set.Ioo 0 r := ⟨by linarith, by linarith⟩
  have hne_const : f (r / 4) ≠ f (3 * r / 4) := (hf_santi hx1 hx2 (by linarith)).ne'
  have hex_nz : ∃ x₀ ∈ Set.Ioo 0 r, deriv f x₀ ≠ 0 := by
    by_contra hall0; push Not at hall0
    exact hne_const (isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 r).isPreconnected
      (fun x hx ↦ (hasDerivAt_tsum_div hb ha_sum hb_sum hx).differentiableAt
        |>.differentiableWithinAt)
      hall0 hx1 hx2)
  obtain ⟨x₀, hx₀, hderiv_nz⟩ := hex_nz
  have hd := hasDerivAt_tsum_div hb ha_sum hb_sum hx₀
  have hle : deriv f x₀ ≤ 0 := by
    rw [hd.deriv]
    exact deriv_nonpos_of_antitoneOn hf_santi.antitoneOn hd hx₀
  have hlt : deriv f x₀ < 0 := lt_of_le_of_ne hle hderiv_nz
  rw [hd.deriv] at hlt
  have hfac : 0 < (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x₀ ^ k) /
      (∑' k, b k * x₀ ^ k) ^ 2 :=
    div_pos (tsum_deriv_denom_pos_of_mem_Ico hb hb_sum ⟨hx₀.1.le, hx₀.2⟩)
      (sq_pos_of_pos (tsum_denom_pos_of_mem_Ioo hb hb_sum hx₀))
  have hH_neg : powerSeriesRatioAux a b x₀ < 0 := neg_of_mul_neg_right hlt hfac.le
  have hH_anti := antitoneOn_powerSeriesRatioAux_of_antitone hr hb ha_sum hb_sum hanti
  exact ⟨x₀, hx₀, hH_neg, fun x hx ↦ hH_anti hx₀ ⟨hx₀.1.trans hx.1, hx.2⟩ hx.1.le⟩

private lemma unimodal_aux_props {a b : ℕ → ℝ} {r : ℝ} {m' : ℕ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Iic (m' + 1)))
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Ici (m' + 1)))
    (hne : ∃ k, a (k + 1) / b (k + 1) ≠ a 1 / b 1) :
    0 ≤ powerSeriesRatioAux a b 0 ∧
    (∀ u v w, u ∈ Set.Ioo 0 r → v ∈ Set.Ioo 0 r → w ∈ Set.Ioo 0 r →
      u < v → v < w → powerSeriesRatioAux a b v < powerSeriesRatioAux a b u →
      powerSeriesRatioAux a b v < powerSeriesRatioAux a b w → False) ∧
    (∀ u v (c : ℝ), 0 ≤ u → u < v → v ≤ r →
      (∀ t ∈ Set.Ioo u v, powerSeriesRatioAux a b t = c) → False) := by
  let H := powerSeriesRatioAux a b
  let B : ℝ → ℝ := fun x ↦ ∑' k, b k * x ^ k
  let Q : ℝ → ℝ := fun x ↦
    (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) /
    (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k)
  have hlev := deriv_ratio_level_props hb ha_sum hb_sum
    (fun i hi j hj hij ↦ hmono (Nat.add_le_add_right hi 1) (Nat.add_le_add_right hj 1)
      (Nat.add_le_add_right hij 1))
    (fun i hi j hj hij ↦ hanti (Nat.add_le_add_right hi 1) (Nat.add_le_add_right hj 1)
      (Nat.add_le_add_right hij 1))
    hne
  have hQ_cont : ContinuousOn Q (Set.Ico 0 r) := continuousOn_deriv_ratio hb ha_sum hb_sum
  have hH_cont : ContinuousOn H (Set.Ico 0 r) := continuousOn_powerSeriesRatioAux hb ha_sum hb_sum
  have hdQ_has : ∀ x ∈ Set.Ioo 0 r, HasDerivAt Q (deriv Q x) x :=
    fun x hx ↦ hasDerivAt_deriv_ratio hb ha_sum hb_sum hx
  have hdH : ∀ x ∈ Set.Ioo 0 r, HasDerivAt H (deriv Q x * B x) x :=
    fun x hx ↦ hasDerivAt_powerSeriesRatioAux hb ha_sum hb_sum hx
  have hB_pos : ∀ x ∈ Set.Ioo 0 r, 0 < B x :=
    fun x hx ↦ tsum_denom_pos_of_mem_Ioo hb hb_sum hx
  refine ⟨?_, ?_, ?_⟩
  · have hz : ∀ f : ℕ → ℝ, (∑' k, f k * (0 : ℝ) ^ k) = f 0 := fun f ↦ by
      rw [tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp
    have hdiv := (div_le_div_iff₀ (hb 0) (hb 1)).mp
      (hmono (Nat.zero_le (m' + 1)) (Nat.le_add_left 1 m') (Nat.zero_le 1))
    rw [powerSeriesRatioAux_eq_of_mem_Ico ha_sum hb_sum ⟨le_rfl, hr⟩]
    simp only [hz, zero_add, Nat.cast_one, one_mul]
    rw [div_mul_eq_mul_div, sub_nonneg, le_div_iff₀ (hb 1)]; linarith
  · intro u v w hu hv hw huv hvw hvu hvw'
    obtain ⟨z₁, hz₁, hs₁⟩ := exists_hasDerivAt_eq_slope H (fun t ↦ deriv Q t * B t) huv
      (hH_cont.mono fun t ht ↦ ⟨hu.1.le.trans ht.1, ht.2.trans_lt hv.2⟩)
      (fun t ht ↦ hdH t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)
    obtain ⟨z₂, hz₂, hs₂⟩ := exists_hasDerivAt_eq_slope H (fun t ↦ deriv Q t * B t) hvw
      (hH_cont.mono fun t ht ↦ ⟨hv.1.le.trans ht.1, ht.2.trans_lt hw.2⟩)
      (fun t ht ↦ hdH t ⟨hv.1.trans ht.1, ht.2.trans hw.2⟩)
    have hz₁_m : z₁ ∈ Set.Ioo 0 r := ⟨hu.1.trans hz₁.1, hz₁.2.trans hv.2⟩
    have hz₂_m : z₂ ∈ Set.Ioo 0 r := ⟨hv.1.trans hz₂.1, hz₂.2.trans hw.2⟩
    have hz₁2 : z₁ < z₂ := hz₁.2.trans hz₂.1
    have hdQ₁ : deriv Q z₁ < 0 := neg_of_mul_neg_left
      (by rw [hs₁]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr huv))
      (hB_pos z₁ hz₁_m).le
    have hdQ₂ : 0 < deriv Q z₂ := pos_of_mul_pos_left
      (by rw [hs₂]; exact div_pos (by linarith) (sub_pos.mpr hvw)) (hB_pos z₂ hz₂_m).le
    obtain ⟨x₂, hx₂_mem, hx₂_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨z₁, left_mem_Icc.mpr hz₁2.le⟩ (hQ_cont.mono fun t ht ↦
        ⟨(hz₁_m.1.trans_le ht.1).le, ht.2.trans_lt hz₂_m.2⟩)
    obtain ⟨d₁, hd₁p, hsp1⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hdQ_has z₁ hz₁_m).tendsto_slope_zero (-deriv Q z₁) (neg_pos.mpr hdQ₁)
    let δ₁ := min (d₁ / 2) ((z₂ - z₁) / 2)
    have hδ₁0 : 0 < δ₁ := lt_min (half_pos hd₁p) (half_pos (sub_pos.mpr hz₁2))
    have hδ₁_s := hsp1 hδ₁0.ne' (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₁0]
      exact (min_le_left _ _).trans_lt (half_lt_self hd₁p))
    rw [Real.dist_eq, abs_lt, smul_eq_mul, inv_mul_eq_div] at hδ₁_s
    have hQz₁ : Q (z₁ + δ₁) < Q z₁ := by
      by_contra hge; push Not at hge
      have : 0 ≤ (Q (z₁ + δ₁) - Q z₁) / δ₁ := div_nonneg (sub_nonneg.mpr hge) hδ₁0.le
      linarith
    have hQ1 : Q x₂ < Q z₁ := (hx₂_min ⟨by linarith,
      by linarith [min_le_right (d₁ / 2) ((z₂ - z₁) / 2)]⟩).trans_lt hQz₁
    obtain ⟨d₂, hd₂p, hsp2⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hdQ_has z₂ hz₂_m).tendsto_slope_zero (deriv Q z₂) hdQ₂
    let δ₂ := min (d₂ / 2) ((z₂ - z₁) / 2)
    have hδ₂0 : 0 < δ₂ := lt_min (half_pos hd₂p) (half_pos (sub_pos.mpr hz₁2))
    have hδ₂_s := hsp2 (neg_ne_zero.mpr hδ₂0.ne') (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ₂0]
      exact (min_le_left _ _).trans_lt (half_lt_self hd₂p))
    rw [Real.dist_eq, abs_lt, smul_eq_mul, inv_mul_eq_div] at hδ₂_s
    have hQz₂ : Q (z₂ - δ₂) < Q z₂ := by
      by_contra hge; push Not at hge
      have : (Q (z₂ + -δ₂) - Q z₂) / (-δ₂) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by simpa [sub_eq_add_neg] using hge))
          (neg_nonpos.mpr hδ₂0.le)
      linarith
    have hQ2 : Q x₂ < Q z₂ := (hx₂_min ⟨by linarith [min_le_right (d₂ / 2) ((z₂ - z₁) / 2)],
      by linarith⟩).trans_lt hQz₂
    have hx₂_lt1 : z₁ < x₂ := lt_of_le_of_ne hx₂_mem.1 (by rintro rfl; linarith)
    have hx₂_lt2 : x₂ < z₂ := lt_of_le_of_ne hx₂_mem.2 (by rintro rfl; linarith)
    let α := (z₂ - x₂) / (z₂ - z₁); let β := (x₂ - z₁) / (z₂ - z₁)
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [(sub_pos.mpr hz₁2).ne']; ring
    have hcomb : α * z₁ + β * z₂ = x₂ := by
      dsimp [α, β]; field_simp [(sub_pos.mpr hz₁2).ne']; ring
    have hmem := (hlev (Q x₂)).1 ⟨hz₁_m, hQ1⟩ ⟨hz₂_m, hQ2⟩
      (div_nonneg (sub_nonneg.mpr hx₂_lt2.le) (sub_pos.mpr hz₁2).le)
      (div_nonneg (sub_nonneg.mpr hx₂_lt1.le) (sub_pos.mpr hz₁2).le) hαβ
    simp only [smul_eq_mul, Set.mem_ofPred_eq] at hmem
    have hQcomb : Q (α * z₁ + β * z₂) = Q x₂ := by rw [hcomb]
    change _ ∧ Q x₂ < Q (α * z₁ + β * z₂) at hmem
    linarith [hmem.2, hQcomb]
  · intro u v c hu huv hvr hconst
    have hQ0 : ∀ t ∈ Set.Ioo u v, deriv Q t = 0 := fun t ht ↦ by
      have ht0 : t ∈ Set.Ioo 0 r := ⟨hu.trans_lt ht.1, ht.2.trans_le hvr⟩
      have hd0 : deriv H t = 0 := (Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hconst)).trans
        (congr_fun (deriv_const' c) t)
      rw [(hdH t ht0).deriv] at hd0
      exact (mul_eq_zero.mp hd0).resolve_right (hB_pos t ht0).ne'
    let m₀ := (u + v) / 2
    have hm₀ : m₀ ∈ Set.Ioo u v := ⟨by dsimp [m₀]; linarith, by dsimp [m₀]; linarith⟩
    have hQc : ∀ t ∈ Set.Ioo u v, Q t = Q m₀ := fun t ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo u v).isPreconnected
        (fun z hz ↦ (hdQ_has z ⟨hu.trans_lt hz.1, hz.2.trans_le hvr⟩).differentiableAt
          |>.differentiableWithinAt) (fun z hz ↦ hQ0 z hz) ht hm₀
    let x₁ := u + (v - u) / 4; let x₃ := u + 3 * (v - u) / 4
    exact (hlev (Q m₀)).2 ⟨x₁, m₀, x₃,
      ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩,
      ⟨hu.trans_lt hm₀.1, hm₀.2.trans_le hvr⟩,
      ⟨by dsimp [x₃]; linarith, by dsimp [x₃]; linarith⟩,
      by dsimp [x₁, m₀]; linarith, by dsimp [m₀, x₃]; linarith,
      hQc x₁ ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩, rfl,
      hQc x₃ ⟨by dsimp [x₃]; linarith, by dsimp [x₃]; linarith⟩⟩

private lemma monotoneOn_or_exists_antitoneOn_of_no_min_no_const {H : ℝ → ℝ} {r : ℝ}
    (hno_min : ∀ u v w, u ∈ Set.Ioo 0 r → v ∈ Set.Ioo 0 r → w ∈ Set.Ioo 0 r →
      u < v → v < w → H v < H u → H v < H w → False)
    (hnot_const : ∀ u v (c : ℝ), 0 ≤ u → u < v → v ≤ r →
      (∀ t ∈ Set.Ioo u v, H t = c) → False) :
    MonotoneOn H (Set.Ioo 0 r) ∨ ∃ v₀ ∈ Set.Ioo 0 r, AntitoneOn H (Set.Ioo v₀ r) := by
  by_cases hmono : MonotoneOn H (Set.Ioo 0 r)
  · exact Or.inl hmono
  · right
    simp only [MonotoneOn, not_forall, not_le] at hmono
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀, hlt₀⟩ := hmono
    have huv_lt : u₀ < v₀ := lt_of_le_of_ne huv₀ (by rintro rfl; exact lt_irrefl _ hlt₀)
    refine ⟨v₀, hv₀, ?_⟩
    by_contra hanti
    simp only [AntitoneOn, not_forall, not_le] at hanti
    obtain ⟨x, hx, y, hy, hxy, hlt_xy⟩ := hanti
    have hxy_lt : x < y := lt_of_le_of_ne hxy (by rintro rfl; exact lt_irrefl _ hlt_xy)
    have hx0 : x ∈ Set.Ioo 0 r := ⟨hv₀.1.trans hx.1, hx.2⟩
    have hy0 : y ∈ Set.Ioo 0 r := ⟨hv₀.1.trans hy.1, hy.2⟩
    refine hnot_const v₀ x (H x) hv₀.1.le hx.1 hx.2.le fun t ht ↦ ?_
    have ht0 : t ∈ Set.Ioo 0 r := ⟨hv₀.1.trans ht.1, ht.2.trans hx.2⟩
    rcases lt_trichotomy (H t) (H x) with htx | heq | hxt
    · rcases le_or_gt (H t) (H v₀) with htv | hvt
      · exact absurd (hno_min u₀ t x hu₀ ht0 hx0 (huv_lt.trans ht.1) ht.2 (htv.trans_lt hlt₀) htx)
          False.elim
      · exact absurd (hno_min u₀ v₀ t hu₀ hv₀ ht0 huv_lt ht.1 hlt₀ hvt) False.elim
    · exact heq
    · exact absurd (hno_min t x y ht0 hx0 hy0 ht.2 hxy_lt hxt hlt_xy) False.elim

private lemma powerSeriesRatioAux_eq_const_of_tail_const {a b : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * t ^ k)
    (hb_sum : ∀ t ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * t ^ k)
    (hconst : ∀ k, a (k + 1) / b (k + 1) = a 1 / b 1) :
    ∀ x ∈ Set.Ioo 0 r, powerSeriesRatioAux a b x = (a 1 * b 0 - a 0 * b 1) / b 1 := by
  have ha_eq : ∀ k, a (k + 1) = (a 1 / b 1) * b (k + 1) :=
    fun k ↦ (div_eq_iff (hb (k + 1)).ne').mp (hconst k)
  intro x hx
  have hxIoo : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hB1 : 0 < ∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k :=
    tsum_deriv_denom_pos_of_mem_Ico hb hb_sum ⟨hx.1.le, hx.2⟩
  have hA1_eq : (∑' k, (((k + 1 : ℕ) : ℝ) * a (k + 1)) * x ^ k) =
      (a 1 / b 1) * ∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k := by
    rw [← (summable_deriv_coeffs hb_sum hxIoo).tsum_mul_left]
    congr 1 with k; rw [ha_eq k]; ring
  have hA_eq : (∑' k, a k * x ^ k) =
      a 0 + (a 1 / b 1) * ((∑' k, b k * x ^ k) - b 0) := by
    rw [(ha_sum x hxIoo).tsum_eq_zero_add, (hb_sum x hxIoo).tsum_eq_zero_add]
    simp only [pow_zero, mul_one, add_sub_cancel_left]
    rw [← ((summable_nat_add_iff 1).mpr (hb_sum x hxIoo)).tsum_mul_left]
    congr 1; congr 1 with k; rw [ha_eq k]; ring
  rw [powerSeriesRatioAux_eq_of_mem_Ico ha_sum hb_sum ⟨hx.1.le, hx.2⟩,
    hA1_eq, mul_div_cancel_right₀ _ hB1.ne', hA_eq]
  field_simp [(hb 1).ne']; ring

private lemma exists_lt_of_neg_at_zero {H : ℝ → ℝ} {r v : ℝ}
    (hr : 0 < r) (hcont : ContinuousOn H (Set.Ico 0 r)) (hH0 : 0 ≤ H 0)
    (hv : v ∈ Set.Ioo 0 r) (hneg : H v < 0) :
    ∃ u ∈ Set.Ioo 0 r, u < v ∧ H v < H u := by
  obtain ⟨d₀, hd₀p, hsp0⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 ⟨le_rfl, hr⟩)
    (H 0 - H v) (sub_pos.mpr (hneg.trans_le hH0))
  let u := min (d₀ / 2) (v / 2)
  have hu0 : 0 < u := lt_min (half_pos hd₀p) (half_pos hv.1)
  have huv : u < v := (min_le_right _ _).trans_lt (half_lt_self hv.1)
  have hu_gt : H v < H u := by
    have h1 := hsp0 ⟨hu0.le, huv.trans hv.2⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
      exact (min_le_left _ _).trans_lt (half_lt_self hd₀p))
    rw [Real.dist_eq, abs_lt] at h1; linarith
  exact ⟨u, ⟨hu0, huv.trans hv.2⟩, huv, hu_gt⟩

private lemma mem_Ioo_nonneg_of_eventually {H : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hcont : ContinuousOn H (Set.Ico 0 r)) (hH0 : 0 ≤ H 0)
    (hno_min : ∀ u v w, u ∈ Set.Ioo 0 r → v ∈ Set.Ioo 0 r → w ∈ Set.Ioo 0 r →
      u < v → v < w → H v < H u → H v < H w → False)
    (hH : ∀ᶠ x in 𝓝[<] r, 0 ≤ H x) :
    ∀ x ∈ Set.Ioo 0 r, 0 ≤ H x := by
  obtain ⟨u₀, hu₀, hHu₀⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hH
  let c := (max 0 u₀ + r) / 2
  have hmax : max 0 u₀ < r := max_lt hr hu₀
  have hc : c ∈ Set.Ioo 0 r :=
    ⟨lt_of_le_of_lt (le_max_left 0 u₀) (by dsimp [c]; linarith), by dsimp [c]; linarith⟩
  have huc : u₀ < c := lt_of_le_of_lt (le_max_right 0 u₀) (by dsimp [c]; linarith)
  intro v hv
  by_contra hneg; push Not at hneg
  obtain ⟨u, hu, huv, hu_gt⟩ := exists_lt_of_neg_at_zero hr hcont hH0 hv hneg
  let w := (max v c + r) / 2
  have hmax_vc : max v c < r := max_lt hv.2 hc.2
  have hvw : v < w := (le_max_left v c).trans_lt (by dsimp [w]; linarith)
  have hcw : c < w := (le_max_right v c).trans_lt (by dsimp [w]; linarith)
  have hwr : w < r := by dsimp [w]; linarith
  have hHw : 0 ≤ H w := hHu₀ ⟨huc.trans hcw, hwr⟩
  exact hno_min u v w hu hv ⟨hc.1.trans hcw, hwr⟩ huv hvw hu_gt (hneg.trans_le hHw)

private lemma mem_Ioo_nonneg_of_tendsto_nhdsLT {H : ℝ → ℝ} {r : ℝ} {L : EReal}
    (hr : 0 < r) (hcont : ContinuousOn H (Set.Ico 0 r)) (hH0 : 0 ≤ H 0)
    (hno_min : ∀ u v w, u ∈ Set.Ioo 0 r → v ∈ Set.Ioo 0 r → w ∈ Set.Ioo 0 r →
      u < v → v < w → H v < H u → H v < H w → False)
    (hL : Tendsto (fun x ↦ (H x : EReal)) (𝓝[<] r) (𝓝 L)) (hL0 : 0 ≤ L) :
    ∀ x ∈ Set.Ioo 0 r, 0 ≤ H x := by
  intro v hv
  by_contra hneg; push Not at hneg
  obtain ⟨u, hu, huv, hu_gt⟩ := exists_lt_of_neg_at_zero hr hcont hH0 hv hneg
  have hvL : (H v : EReal) < L := (EReal.coe_lt_coe_iff.mpr hneg).trans_le hL0
  have hev : ∀ᶠ w in 𝓝[<] r, w ∈ Set.Ioo v r ∧ (H v : EReal) < (H w : EReal) :=
    Filter.inter_mem (Ioo_mem_nhdsLT hv.2) (hL (Ioi_mem_nhds hvL))
  obtain ⟨w, hw_mem, hw_gt⟩ := hev.exists
  exact hno_min u v w hu hv ⟨hv.1.trans hw_mem.1, hw_mem.2⟩ huv hw_mem.1 hu_gt
    (EReal.coe_lt_coe_iff.mp hw_gt)

private lemma mem_Ioo_pos_of_nonneg_no_min_no_zero {H : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hno_min : ∀ u v w, u ∈ Set.Ioo 0 r → v ∈ Set.Ioo 0 r → w ∈ Set.Ioo 0 r →
      u < v → v < w → H v < H u → H v < H w → False)
    (hnot_zero : ∀ u v, 0 ≤ u → u < v → v ≤ r → (∀ t ∈ Set.Ioo u v, H t = 0) → False)
    (hH_nn : ∀ x ∈ Set.Ioo 0 r, 0 ≤ H x) :
    ∀ x ∈ Set.Ioo 0 r, 0 < H x := by
  intro v hv
  refine lt_of_le_of_ne (hH_nn v hv) fun hv0 ↦ ?_
  by_cases hex1 : ∃ x₁ ∈ Set.Ioo 0 r, 0 < H x₁
  · obtain ⟨x₁, hx₁, hHx₁⟩ := hex1
    rcases lt_trichotomy v x₁ with hvx | rfl | hxv
    · refine hnot_zero 0 v le_rfl hv.1 hv.2.le fun u hu ↦
        le_antisymm (not_lt.mp fun hpos ↦ hno_min u v x₁ ⟨hu.1, hu.2.trans hv.2⟩ hv hx₁
          hu.2 hvx (hv0 ▸ hpos) (hv0 ▸ hHx₁)) (hH_nn u ⟨hu.1, hu.2.trans hv.2⟩)
    · linarith
    · refine hnot_zero v r hv.1.le hv.2 le_rfl fun w hw ↦
        le_antisymm (not_lt.mp fun hpos ↦ hno_min x₁ v w hx₁ hv ⟨hv.1.trans hw.1, hw.2⟩
          hxv hw.1 (hv0 ▸ hHx₁) (hv0 ▸ hpos)) (hH_nn w ⟨hv.1.trans hw.1, hw.2⟩)
  · push Not at hex1
    exact hnot_zero 0 r le_rfl hr le_rfl fun t ht ↦ le_antisymm (hex1 t ht) (hH_nn t ht)

private lemma strictMonoOn_of_powerSeriesRatioAux_pos {a b : ℕ → ℝ} {r : ℝ}
    (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hpos : ∀ x ∈ Set.Ioo 0 r, 0 < powerSeriesRatioAux a b x) :
    StrictMonoOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 r) ?_ ?_
  · intro x hx
    exact (hasDerivAt_tsum_div hb ha_sum hb_sum hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_tsum_div hb ha_sum hb_sum hx).deriv]
    exact mul_pos (div_pos (tsum_deriv_denom_pos_of_mem_Ico hb hb_sum ⟨hx.1.le, hx.2⟩)
      (sq_pos_of_pos (tsum_denom_pos_of_mem_Ioo hb hb_sum hx))) (hpos x hx)

/-! ### Left-limit existence and unimodal ratio criteria -/

/-- For a unimodal power series pair `(a, b)` whose coefficient ratios `k ↦ a k / b k` are
monotone on `Set.Iic m` and antitone on `Set.Ici m`, the auxiliary function
`powerSeriesRatioAux a b` has a left limit in `EReal` as `x → r⁻`. -/
theorem exists_tendsto_powerSeriesRatioAux_nhdsLT_of_increasing_decreasing
    {a b : ℕ → ℝ} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Ici m)) :
    ∃ L : EReal, Tendsto (fun x ↦ (powerSeriesRatioAux a b x : EReal)) (𝓝[<] r) (𝓝 L) := by
  rcases m with _ | m'
  · have hanti' : AntitoneOn (fun k ↦ a k / b k) (Set.Ici 0) := hanti
    have hH_anti := antitoneOn_powerSeriesRatioAux_of_antitone hr hb ha_sum hb_sum hanti'
    have hcoe_anti : AntitoneOn (fun x ↦ (powerSeriesRatioAux a b x : EReal)) (Set.Ioo 0 r) :=
      fun x hx y hy hxy ↦ EReal.coe_le_coe (hH_anti hx hy hxy)
    exact ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_left ⟨r / 2, by linarith, by linarith⟩
      hcoe_anti (OrderBot.bddBelow _)⟩
  · by_cases hne : ∃ k, a (k + 1) / b (k + 1) ≠ a 1 / b 1
    · obtain ⟨_, hno_min, hnot_const⟩ :=
        unimodal_aux_props hr hb ha_sum hb_sum hmono hanti hne
      rcases monotoneOn_or_exists_antitoneOn_of_no_min_no_const hno_min hnot_const with
          hH_mono | ⟨v₀, hv₀, hH_anti⟩
      · have hcoe_mono : MonotoneOn (fun x ↦ (powerSeriesRatioAux a b x : EReal)) (Set.Ioo 0 r) :=
          fun x hx y hy hxy ↦ EReal.coe_le_coe (hH_mono hx hy hxy)
        exact ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_left ⟨r / 2, by linarith, by linarith⟩
          hcoe_mono (OrderTop.bddAbove _)⟩
      · have hcoe_anti : AntitoneOn (fun x ↦ (powerSeriesRatioAux a b x : EReal)) (Set.Ioo v₀ r) :=
          fun x hx y hy hxy ↦ EReal.coe_le_coe (hH_anti hx hy hxy)
        exact ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_left
          ⟨(v₀ + r) / 2, by linarith [hv₀.2], by linarith [hv₀.2]⟩
          hcoe_anti (OrderBot.bddBelow _)⟩
    · push Not at hne
      have hconst := powerSeriesRatioAux_eq_const_of_tail_const hr hb ha_sum hb_sum hne
      refine ⟨(((a 1 * b 0 - a 0 * b 1) / b 1 : ℝ) : EReal),
        tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hr] with x hx
      rw [hconst x hx]

/-- For a unimodal power series pair `(a, b)` whose coefficient ratios `k ↦ a k / b k` are
antitone on `Set.Iic m` and monotone on `Set.Ici m`, the auxiliary function
`powerSeriesRatioAux a b` has a left limit in `EReal` as `x → r⁻`. -/
theorem exists_tendsto_powerSeriesRatioAux_nhdsLT_of_decreasing_increasing
    {a b : ℕ → ℝ} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Ici m)) :
    ∃ L : EReal, Tendsto (fun x ↦ (powerSeriesRatioAux a b x : EReal)) (𝓝[<] r) (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_powerSeriesRatioAux_nhdsLT_of_increasing_decreasing
    (a := -a) hr hb (fun x hx ↦ by simpa [neg_mul] using (ha_sum x hx).neg) hb_sum
    (fun i hi j hj hij ↦ by simpa [neg_div] using hanti hi hj hij)
    (fun i hi j hj hij ↦ by simpa [neg_div] using hmono hi hj hij)
  refine ⟨-L, ?_⟩
  have hneg := (continuous_neg.tendsto L).comp hL
  refine hneg.congr fun x ↦ ?_
  dsimp only [Function.comp_def]
  rw [← EReal.coe_neg, powerSeriesRatioAux_neg_left, neg_neg]

/-- **Unimodal power series ratio strict monotonicity criterion (eventual form)**: if `r > 0`,
`b k > 0` for all `k`, the power series converge on `Set.Ioo (-r) r`, the coefficient ratios
`k ↦ a k / b k` are monotone on `Set.Iic m` and antitone on `Set.Ici m` with at least one strict
step, and `powerSeriesRatioAux a b x ≥ 0` eventually as `x → r⁻`, then
`x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)` is strictly monotone on `Set.Ioo 0 r`. -/
theorem strictMonoOn_tsum_div_of_eventually_unimodal {a b : ℕ → ℝ} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Ici m))
    (hstrict : (∃ i j, i < j ∧ j ≤ m ∧ a i / b i < a j / b j) ∨
      (∃ i j, m ≤ i ∧ i < j ∧ a j / b j < a i / b i))
    (hH : ∀ᶠ x in 𝓝[<] r, 0 ≤ powerSeriesRatioAux a b x) :
    StrictMonoOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) := by
  refine strictMonoOn_of_powerSeriesRatioAux_pos hb ha_sum hb_sum ?_
  rcases m with _ | m'
  · exfalso
    have hstrict' : ∃ i j, i < j ∧ a j / b j < a i / b i := by
      rcases hstrict with ⟨_, _, _, hjm, _⟩ | ⟨i, j, _, hij, hlt⟩
      · omega
      · exact ⟨i, j, hij, hlt⟩
    obtain ⟨x₀, hx₀, hx₀_neg, hx₀_le⟩ :=
      exists_mem_Ioo_powerSeriesRatioAux_neg_of_antitone hr hb ha_sum hb_sum hanti hstrict'
    have hev : ∀ᶠ x in 𝓝[<] r, x ∈ Set.Ioo x₀ r ∧ 0 ≤ powerSeriesRatioAux a b x :=
      Filter.inter_mem (Ioo_mem_nhdsLT hx₀.2) hH
    obtain ⟨x, hx_mem, hx_nn⟩ := hev.exists
    linarith [hx₀_le x hx_mem]
  · by_cases hne : ∃ k, a (k + 1) / b (k + 1) ≠ a 1 / b 1
    · obtain ⟨hH0, hno_min, hnot_const⟩ :=
        unimodal_aux_props hr hb ha_sum hb_sum hmono hanti hne
      have hH_nn := mem_Ioo_nonneg_of_eventually hr
        (continuousOn_powerSeriesRatioAux hb ha_sum hb_sum) hH0 hno_min hH
      exact mem_Ioo_pos_of_nonneg_no_min_no_zero hr hno_min
        (fun u v hu huv hvr ↦ hnot_const u v 0 hu huv hvr) hH_nn
    · push Not at hne
      have h01 : a 0 / b 0 < a 1 / b 1 := by
        rcases hstrict with ⟨i, j, hij, _, hlt⟩ | ⟨i, j, him, hij, hlt⟩
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
          rcases i with _ | i'
          · rwa [hne k] at hlt
          · rw [hne i', hne k] at hlt; exact absurd hlt (lt_irrefl _)
        · obtain ⟨ki, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
          obtain ⟨kj, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
          rw [hne ki, hne kj] at hlt; exact absurd hlt (lt_irrefl _)
      have hdiv := (div_lt_div_iff₀ (hb 0) (hb 1)).mp h01
      intro x hx
      rw [powerSeriesRatioAux_eq_const_of_tail_const hr hb ha_sum hb_sum hne x hx]
      exact div_pos (by linarith) (hb 1)

/-- **Unimodal power series ratio strict monotonicity criterion (sufficient direction)**: if
`r > 0`, `b k > 0` for all `k`, the power series converge on `Set.Ioo (-r) r`, the coefficient
ratios `k ↦ a k / b k` are monotone on `Set.Iic m` and antitone on `Set.Ici m` with at least one
strict step, and `powerSeriesRatioAux a b` has left limit `L : EReal` as `x → r⁻` with `0 ≤ L`,
then `x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)` is strictly monotone on `Set.Ioo 0 r`. -/
theorem strictMonoOn_tsum_div_of_unimodal {a b : ℕ → ℝ} {r : ℝ} {m : ℕ} {L : EReal}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Ici m))
    (hstrict : (∃ i j, i < j ∧ j ≤ m ∧ a i / b i < a j / b j) ∨
      (∃ i j, m ≤ i ∧ i < j ∧ a j / b j < a i / b i))
    (hL : Tendsto (fun x ↦ (powerSeriesRatioAux a b x : EReal)) (𝓝[<] r) (𝓝 L))
    (hL0 : 0 ≤ L) :
    StrictMonoOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) := by
  refine strictMonoOn_of_powerSeriesRatioAux_pos hb ha_sum hb_sum ?_
  rcases m with _ | m'
  · exfalso
    have hstrict' : ∃ i j, i < j ∧ a j / b j < a i / b i := by
      rcases hstrict with ⟨_, _, _, hjm, _⟩ | ⟨i, j, _, hij, hlt⟩
      · omega
      · exact ⟨i, j, hij, hlt⟩
    obtain ⟨x₀, hx₀, hx₀_neg, hx₀_le⟩ :=
      exists_mem_Ioo_powerSeriesRatioAux_neg_of_antitone hr hb ha_sum hb_sum hanti hstrict'
    have hle : L ≤ (powerSeriesRatioAux a b x₀ : EReal) := by
      refine le_of_tendsto hL ?_
      filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
      exact EReal.coe_le_coe (hx₀_le x hx)
    have hlt0 : L < 0 := hle.trans_lt (EReal.coe_lt_coe_iff.mpr hx₀_neg)
    exact absurd hL0 (not_le.mpr hlt0)
  · by_cases hne : ∃ k, a (k + 1) / b (k + 1) ≠ a 1 / b 1
    · obtain ⟨hH0, hno_min, hnot_const⟩ :=
        unimodal_aux_props hr hb ha_sum hb_sum hmono hanti hne
      have hH_nn := mem_Ioo_nonneg_of_tendsto_nhdsLT hr
        (continuousOn_powerSeriesRatioAux hb ha_sum hb_sum) hH0 hno_min hL hL0
      exact mem_Ioo_pos_of_nonneg_no_min_no_zero hr hno_min
        (fun u v hu huv hvr ↦ hnot_const u v 0 hu huv hvr) hH_nn
    · push Not at hne
      have h01 : a 0 / b 0 < a 1 / b 1 := by
        rcases hstrict with ⟨i, j, hij, _, hlt⟩ | ⟨i, j, him, hij, hlt⟩
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
          rcases i with _ | i'
          · rwa [hne k] at hlt
          · rw [hne i', hne k] at hlt; exact absurd hlt (lt_irrefl _)
        · obtain ⟨ki, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
          obtain ⟨kj, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
          rw [hne ki, hne kj] at hlt; exact absurd hlt (lt_irrefl _)
      have hdiv := (div_lt_div_iff₀ (hb 0) (hb 1)).mp h01
      intro x hx
      rw [powerSeriesRatioAux_eq_const_of_tail_const hr hb ha_sum hb_sum hne x hx]
      exact div_pos (by linarith) (hb 1)

/-- **Unimodal power series ratio strict monotonicity characterization (eventual form)**: under
the increasing-then-decreasing unimodal hypotheses with a strict step on `(0, r)`, the quotient
`(∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)` is strictly monotone on `Set.Ioo 0 r` if and only if
`powerSeriesRatioAux a b x ≥ 0` eventually as `x → r⁻`. -/
theorem strictMonoOn_tsum_div_iff_eventually_of_unimodal {a b : ℕ → ℝ} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Ici m))
    (hstrict : (∃ i j, i < j ∧ j ≤ m ∧ a i / b i < a j / b j) ∨
      (∃ i j, m ≤ i ∧ i < j ∧ a j / b j < a i / b i)) :
    StrictMonoOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) ↔
      ∀ᶠ x in 𝓝[<] r, 0 ≤ powerSeriesRatioAux a b x := by
  refine ⟨fun hsm ↦ ?_, strictMonoOn_tsum_div_of_eventually_unimodal hr hb ha_sum hb_sum hmono
    hanti hstrict⟩
  filter_upwards [Ioo_mem_nhdsLT hr] with x hx
  have hd := hasDerivAt_tsum_div hb ha_sum hb_sum hx
  have hd_nn := deriv_nonneg_of_monotoneOn hsm.monotoneOn hd hx
  have hfac : 0 < (∑' k, (((k + 1 : ℕ) : ℝ) * b (k + 1)) * x ^ k) /
      (∑' k, b k * x ^ k) ^ 2 :=
    div_pos (tsum_deriv_denom_pos_of_mem_Ico hb hb_sum ⟨hx.1.le, hx.2⟩)
      (sq_pos_of_pos (tsum_denom_pos_of_mem_Ioo hb hb_sum hx))
  exact nonneg_of_mul_nonneg_right hd_nn hfac

/-- **Unimodal power series ratio strict monotonicity characterization**: under the
increasing-then-decreasing unimodal hypotheses with a strict step on `(0, r)`, the quotient
`(∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)` is strictly monotone on `Set.Ioo 0 r` if and only if
the left limit `L` of `powerSeriesRatioAux a b` in `EReal` as `x → r⁻` exists and satisfies
`0 ≤ L`. -/
theorem strictMonoOn_tsum_div_iff_of_unimodal {a b : ℕ → ℝ} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Ici m))
    (hstrict : (∃ i j, i < j ∧ j ≤ m ∧ a i / b i < a j / b j) ∨
      (∃ i j, m ≤ i ∧ i < j ∧ a j / b j < a i / b i)) :
    StrictMonoOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) ↔
      ∃ L : EReal, Tendsto (fun x ↦ (powerSeriesRatioAux a b x : EReal)) (𝓝[<] r) (𝓝 L) ∧
        0 ≤ L := by
  refine ⟨fun hsm ↦ ?_, ?_⟩
  · have hev := (strictMonoOn_tsum_div_iff_eventually_of_unimodal hr hb ha_sum hb_sum
      hmono hanti hstrict).mp hsm
    obtain ⟨L, hL⟩ := exists_tendsto_powerSeriesRatioAux_nhdsLT_of_increasing_decreasing
      hr hb ha_sum hb_sum hmono hanti
    refine ⟨L, hL, ge_of_tendsto hL ?_⟩
    filter_upwards [hev] with x hx
    exact EReal.coe_nonneg.mpr hx
  · rintro ⟨L, hL, hL0⟩
    exact strictMonoOn_tsum_div_of_unimodal hr hb ha_sum hb_sum hmono hanti hstrict hL hL0

/-- **Unimodal power series ratio strict antitonicity criterion (eventual form)**: if `r > 0`,
`b k > 0` for all `k`, the power series converge on `Set.Ioo (-r) r`, the coefficient ratios
`k ↦ a k / b k` are antitone on `Set.Iic m` and monotone on `Set.Ici m` with at least one strict
step, and `powerSeriesRatioAux a b x ≤ 0` eventually as `x → r⁻`, then
`x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)` is strictly antitone on `Set.Ioo 0 r`. -/
theorem strictAntiOn_tsum_div_of_eventually_unimodal {a b : ℕ → ℝ} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Ici m))
    (hstrict : (∃ i j, i < j ∧ j ≤ m ∧ a j / b j < a i / b i) ∨
      (∃ i j, m ≤ i ∧ i < j ∧ a i / b i < a j / b j))
    (hH : ∀ᶠ x in 𝓝[<] r, powerSeriesRatioAux a b x ≤ 0) :
    StrictAntiOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) := by
  have h := strictMonoOn_tsum_div_of_eventually_unimodal (a := -a) hr hb
    (fun x hx ↦ by simpa [neg_mul] using (ha_sum x hx).neg) hb_sum
    (fun i hi j hj hij ↦ by simpa [neg_div] using hanti hi hj hij)
    (fun i hi j hj hij ↦ by simpa [neg_div] using hmono hi hj hij)
    (by
      rcases hstrict with ⟨i, j, hij, hjm, hlt⟩ | ⟨i, j, him, hij, hlt⟩
      · exact Or.inl ⟨i, j, hij, hjm, by simpa [neg_div] using hlt⟩
      · exact Or.inr ⟨i, j, him, hij, by simpa [neg_div] using hlt⟩)
    (hH.mono fun x hx ↦ by rw [powerSeriesRatioAux_neg_left]; linarith)
  intro x hx y hy hxy
  have hlt := h hx hy hxy
  dsimp only at hlt ⊢
  simp only [Pi.neg_apply, neg_mul, tsum_neg, neg_div] at hlt
  linarith

/-- **Unimodal power series ratio strict antitonicity criterion (sufficient direction)**: if
`r > 0`, `b k > 0` for all `k`, the power series converge on `Set.Ioo (-r) r`, the coefficient
ratios `k ↦ a k / b k` are antitone on `Set.Iic m` and monotone on `Set.Ici m` with at least one
strict step, and `powerSeriesRatioAux a b` has left limit `L : EReal` as `x → r⁻` with `L ≤ 0`,
then `x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)` is strictly antitone on `Set.Ioo 0 r`. -/
theorem strictAntiOn_tsum_div_of_unimodal {a b : ℕ → ℝ} {r : ℝ} {m : ℕ} {L : EReal}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Ici m))
    (hstrict : (∃ i j, i < j ∧ j ≤ m ∧ a j / b j < a i / b i) ∨
      (∃ i j, m ≤ i ∧ i < j ∧ a i / b i < a j / b j))
    (hL : Tendsto (fun x ↦ (powerSeriesRatioAux a b x : EReal)) (𝓝[<] r) (𝓝 L))
    (hL0 : L ≤ 0) :
    StrictAntiOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) := by
  have hLneg : Tendsto (fun x ↦ (powerSeriesRatioAux (-a) b x : EReal)) (𝓝[<] r) (𝓝 (-L)) := by
    have h1 := (continuous_neg.tendsto L).comp hL
    refine h1.congr fun x ↦ ?_
    dsimp only [Function.comp_def]
    rw [← EReal.coe_neg, powerSeriesRatioAux_neg_left]
  have h := strictMonoOn_tsum_div_of_unimodal (a := -a) hr hb
    (fun x hx ↦ by simpa [neg_mul] using (ha_sum x hx).neg) hb_sum
    (fun i hi j hj hij ↦ by simpa [neg_div] using hanti hi hj hij)
    (fun i hi j hj hij ↦ by simpa [neg_div] using hmono hi hj hij)
    (by
      rcases hstrict with ⟨i, j, hij, hjm, hlt⟩ | ⟨i, j, him, hij, hlt⟩
      · exact Or.inl ⟨i, j, hij, hjm, by simpa [neg_div] using hlt⟩
      · exact Or.inr ⟨i, j, him, hij, by simpa [neg_div] using hlt⟩)
    hLneg (EReal.neg_nonneg.mpr hL0)
  intro x hx y hy hxy
  have hlt := h hx hy hxy
  dsimp only at hlt ⊢
  simp only [Pi.neg_apply, neg_mul, tsum_neg, neg_div] at hlt
  linarith

/-- **Unimodal power series ratio strict antitonicity characterization (eventual form)**: under
the decreasing-then-increasing unimodal hypotheses with a strict step on `(0, r)`, the quotient
`(∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)` is strictly antitone on `Set.Ioo 0 r` if and only if
`powerSeriesRatioAux a b x ≤ 0` eventually as `x → r⁻`. -/
theorem strictAntiOn_tsum_div_iff_eventually_of_unimodal {a b : ℕ → ℝ} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Ici m))
    (hstrict : (∃ i j, i < j ∧ j ≤ m ∧ a j / b j < a i / b i) ∨
      (∃ i j, m ≤ i ∧ i < j ∧ a i / b i < a j / b j)) :
    StrictAntiOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) ↔
      ∀ᶠ x in 𝓝[<] r, powerSeriesRatioAux a b x ≤ 0 := by
  have heq := strictMonoOn_tsum_div_iff_eventually_of_unimodal (a := -a) hr hb
    (fun x hx ↦ by simpa [neg_mul] using (ha_sum x hx).neg) hb_sum
    (fun i hi j hj hij ↦ by simpa [neg_div] using hanti hi hj hij)
    (fun i hi j hj hij ↦ by simpa [neg_div] using hmono hi hj hij)
    (by
      rcases hstrict with ⟨i, j, hij, hjm, hlt⟩ | ⟨i, j, him, hij, hlt⟩
      · exact Or.inl ⟨i, j, hij, hjm, by simpa [neg_div] using hlt⟩
      · exact Or.inr ⟨i, j, him, hij, by simpa [neg_div] using hlt⟩)
  have h1 : StrictAntiOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) ↔
      StrictMonoOn (fun x ↦ (∑' k, (-a) k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) := by
    constructor <;> intro h x hx y hy hxy <;> have hlt := h hx hy hxy <;>
      simp only [Pi.neg_apply, neg_mul, tsum_neg, neg_div] at hlt ⊢ <;> linarith
  have h2 : (∀ᶠ x in 𝓝[<] r, 0 ≤ powerSeriesRatioAux (-a) b x) ↔
      ∀ᶠ x in 𝓝[<] r, powerSeriesRatioAux a b x ≤ 0 := by
    refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
    rw [powerSeriesRatioAux_neg_left, neg_nonneg]
  exact h1.trans (heq.trans h2)

/-- **Unimodal power series ratio strict antitonicity characterization**: under the
decreasing-then-increasing unimodal hypotheses with a strict step on `(0, r)`, the quotient
`(∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)` is strictly antitone on `Set.Ioo 0 r` if and only if
the left limit `L` of `powerSeriesRatioAux a b` in `EReal` as `x → r⁻` exists and satisfies
`L ≤ 0`. -/
theorem strictAntiOn_tsum_div_iff_of_unimodal {a b : ℕ → ℝ} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hb : ∀ k, 0 < b k)
    (ha_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ a k * x ^ k)
    (hb_sum : ∀ x ∈ Set.Ioo (-r) r, Summable fun k ↦ b k * x ^ k)
    (hanti : AntitoneOn (fun k ↦ a k / b k) (Set.Iic m))
    (hmono : MonotoneOn (fun k ↦ a k / b k) (Set.Ici m))
    (hstrict : (∃ i j, i < j ∧ j ≤ m ∧ a j / b j < a i / b i) ∨
      (∃ i j, m ≤ i ∧ i < j ∧ a i / b i < a j / b j)) :
    StrictAntiOn (fun x ↦ (∑' k, a k * x ^ k) / (∑' k, b k * x ^ k)) (Set.Ioo 0 r) ↔
      ∃ L : EReal, Tendsto (fun x ↦ (powerSeriesRatioAux a b x : EReal)) (𝓝[<] r) (𝓝 L) ∧
        L ≤ 0 := by
  refine ⟨fun hsa ↦ ?_, ?_⟩
  · have hev := (strictAntiOn_tsum_div_iff_eventually_of_unimodal hr hb ha_sum hb_sum
      hanti hmono hstrict).mp hsa
    obtain ⟨L, hL⟩ := exists_tendsto_powerSeriesRatioAux_nhdsLT_of_decreasing_increasing
      hr hb ha_sum hb_sum hanti hmono
    refine ⟨L, hL, le_of_tendsto hL ?_⟩
    filter_upwards [hev] with x hx
    exact EReal.coe_nonpos.mpr hx
  · rintro ⟨L, hL, hL0⟩
    exact strictAntiOn_tsum_div_of_unimodal hr hb ha_sum hb_sum hanti hmono hstrict hL hL0

end Real
