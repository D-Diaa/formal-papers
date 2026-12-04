module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine

import PaperLib.Analysis.BanachLocalTheory.RademacherSmallBall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantitative Diagonal Stability of Scalar Rademacher Moments for `p ≥ 3`

This module establishes uniform quantitative diagonal stability for scalar Rademacher `p`-th
moments `R_p(a) = (𝔼_ε |∑ i, ε_i a_i|^p)^(1/p)` on the Euclidean unit sphere for every exponent
`p ≥ 3`, using the straight-line variance interpolation path `w_k(t) = (1 - t) a_k^2 + t / n`,
an exact pairwise kernel integral representation, and the shifted Fourier small-ball bounds of
`PaperLib.Analysis.BanachLocalTheory.RademacherSmallBall` at the boundary exponent `p = 3`.

## Main declarations

- `TauCeti.rademacher_diagonal_stability_pow`: for every `p ≥ 3`, there exists `c > 0` depending
  only on `p` such that `c * ∑ i, (a_i^2 - 1 / n)^2 ≤ R_p(a_diag)^p - R_p(a)^p` uniformly in
  `n ≥ 1` and unit vectors `a : Fin n → ℝ`.
- `TauCeti.rademacher_diagonal_stability_ratio`: ratio form
  `R_p(a) / R_p(a_diag) ≤ 1 - c' * ∑ i, (a_i^2 - 1 / n)^2` with `c' > 0` depending only on `p`.
-/

public section

noncomputable section

open Finset MeasureTheory Real
open scoped BigOperators

namespace TauCeti

/-! ### Elementary moment and concavity helpers -/

private lemma rademacherMoment_rpow_eq_expect_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (a : ι → ℝ) :
    rademacherMomentKhintchine p a ^ p = 𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i| ^ p := by
  rw [rademacherMoment_rpow_khintchine hp.ne']
  refine expect_congr rfl fun ε _ ↦ ?_
  simp only [Real.norm_eq_abs]; congr 2
  exact sum_congr rfl fun i _ ↦ by simp [Units.smul_def, zsmul_eq_mul]

private lemma rademacherMoment_four_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) :
    rademacherMomentKhintchine 4 b ^ (4 : ℝ) = 3 * (∑ i, b i ^ 2) ^ 2 - 2 * ∑ i, b i ^ 4 := by
  rw [rademacherMoment_rpow_eq_expect_abs (by norm_num)]
  have heq : (𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * b i| ^ (4 : ℝ)) =
      𝔼 ε : ι → ℤˣ, (∑ i, (ε i : ℝ) * b i) ^ 4 := expect_congr rfl fun ε _ ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show |∑ i, (ε i : ℝ) * b i| ^ 4 = (|∑ i, (ε i : ℝ) * b i| ^ 2) ^ 2 by ring, sq_abs]
    ring
  rw [heq, expect_sum_units_smul_pow_four]

private lemma rademacherMoment_two_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    rademacherMomentKhintchine 2 a = 1 := by
  rw [rademacherMoment_two_eq_rademacherSecondMoment, rademacherSecondMoment_def,
    expect_norm_sum_units_smul_sq ℝ a]
  have : ∑ i, ‖a i‖ ^ 2 = 1 := by simpa [Real.norm_eq_abs, sq_abs] using ha
  rw [this, sqrt_one]

private lemma sqrt_one_div_four : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num

private lemma rpow_le_one_sub_mul_of_mem_Ioc {m r : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : m ^ r ≤ 1 - r * (1 - m) := by
  let g : ℝ → ℝ := fun x ↦ 1 - r * (1 - x) - x ^ r
  have hg_deriv : ∀ x ∈ Set.Icc m 1, HasDerivAt g (r - r * x ^ (r - 1)) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - r * (1 - t)) r x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      exact ((hasDerivAt_const x (1 : ℝ)).sub (ha.const_mul r)).congr_deriv (by ring)
    exact (h1.sub (hasDerivAt_rpow_const (Or.inl (hm0.trans_le hx.1).ne'))).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Icc m 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc m 1)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx' := interior_subset hx
        rw [(hg_deriv x hx').deriv]
        have hx1 : (1 : ℝ) ≤ x ^ (r - 1) := by
          calc (1 : ℝ) = 1 ^ (r - 1) := (one_rpow _).symm
            _ ≤ x ^ (r - 1) :=
                rpow_le_rpow_of_nonpos (hm0.trans_le hx'.1) hx'.2 (sub_nonpos.2 hr1)
        nlinarith
  have hle := hanti ⟨le_rfl, hm1⟩ ⟨hm1, le_rfl⟩ hm1
  simp only [g, sub_self, mul_zero, sub_zero, one_rpow] at hle; linarith

private lemma holder_expect {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) {p q : ℝ} (hpq : p.HolderConjugate q) :
    (𝔼 a, f a * g a) ≤ (𝔼 a, f a ^ p) ^ p⁻¹ * (𝔼 a, g a ^ q) ^ q⁻¹ := by
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hsum := inner_le_Lp_mul_Lq univ f g hpq
  simp only [abs_of_nonneg (hf _), abs_of_nonneg (hg _)] at hsum
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [div_rpow (sum_nonneg fun a _ ↦ rpow_nonneg (hf a) _) hcard.le,
    div_rpow (sum_nonneg fun a _ ↦ rpow_nonneg (hg a) _) hcard.le,
    div_mul_div_comm, ← rpow_add hcard, hpq.inv_add_inv_eq_one, rpow_one]
  exact div_le_div_of_nonneg_right (by simpa [one_div] using hsum) hcard.le

private lemma mul_prob_le_expect_of_le {α : Type*} [Fintype α] {K : α → ℝ} {X : α → ℝ}
    {R C p : ℝ} (hK_nn : ∀ ε, 0 ≤ K ε) (hC : 0 ≤ C) (hK_lb : ∀ ε, |X ε| ≤ R → C ≤ K ε)
    (hp : p ≤ 𝔼 ε, if |X ε| ≤ R then (1 : ℝ) else 0) :
    C * p ≤ 𝔼 ε, K ε := by
  calc C * p ≤ C * 𝔼 ε, if |X ε| ≤ R then (1 : ℝ) else 0 := mul_le_mul_of_nonneg_left hp hC
    _ = 𝔼 ε, C * if |X ε| ≤ R then (1 : ℝ) else 0 := by rw [mul_expect]
    _ ≤ 𝔼 ε, K ε := expect_le_expect fun ε _ ↦ by
        split_ifs with hle
        · rw [mul_one]; exact hK_lb ε hle
        · rw [mul_zero]; exact hK_nn ε

/-! ### Diagonal Rademacher stability for `p ≥ 3` (`thm:rs-diagonal-stability`) -/

private def signedRpow (q x : ℝ) : ℝ :=
  |x| ^ q * if 0 ≤ x then 1 else -1

private lemma signedRpow_zero {q : ℝ} (hq : 0 < q) : signedRpow q 0 = 0 := by
  simp [signedRpow, zero_rpow hq.ne']

private lemma signedRpow_neg {q : ℝ} (hq : 0 < q) (x : ℝ) :
    signedRpow q (-x) = -signedRpow q x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [signedRpow, abs_neg, le_of_lt (neg_pos.2 hx), not_le.2 hx]
  · simp [signedRpow_zero hq]
  · simp [signedRpow, abs_neg, hx.le, not_le.2 (neg_lt_zero.2 hx)]

private lemma continuous_signedRpow {q : ℝ} (hq : 0 < q) : Continuous (signedRpow q) := by
  have hc : Continuous (fun x : ℝ ↦ |x| ^ q) := continuous_abs.rpow_const fun _ ↦ Or.inr hq.le
  have hif : Continuous (fun x : ℝ ↦ if (0 : ℝ) ≤ x then |x| ^ q else -(|x| ^ q)) :=
    Continuous.if_le hc hc.neg continuous_const continuous_id fun x hx ↦ by
      simp [← hx, zero_rpow hq.ne']
  exact hif.congr fun x ↦ by simp only [signedRpow]; split_ifs <;> ring

private lemma hasDerivAt_abs_rpow_of_ne {r x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ r) (r * signedRpow (r - 1) x) x := by
  rcases hx.lt_or_gt with hx | hx
  · have hev : (fun y : ℝ ↦ |y| ^ r) =ᶠ[nhds x] fun y : ℝ ↦ (-y) ^ r := by
      filter_upwards [Iio_mem_nhds hx] with y hy; simp [abs_of_neg hy]
    have hd := (hasDerivAt_rpow_const (p := r) (Or.inl (neg_pos.2 hx).ne')).comp x
      (hasDerivAt_id' x).neg
    exact (hd.congr_of_eventuallyEq hev).congr_deriv
      (by simp [signedRpow, abs_of_neg hx, not_le.2 hx])
  · have hev : (fun y : ℝ ↦ |y| ^ r) =ᶠ[nhds x] fun y : ℝ ↦ y ^ r := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; simp [abs_of_pos hy]
    exact ((hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).congr_of_eventuallyEq hev).congr_deriv
      (by simp [signedRpow, abs_of_pos hx, hx.le])

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * signedRpow (p - 1) x) x := by
  by_cases hx : x = 0
  · subst hx
    rw [signedRpow_zero (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero,
      Metric.tendsto_nhds]
    intro ε hε; rw [Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioo (-(ε ^ (p - 1)⁻¹)) (ε ^ (p - 1)⁻¹) \ {0},
      sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (neg_lt_zero.2 (rpow_pos_of_pos hε _))
        (rpow_pos_of_pos hε _)) _, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, smul_eq_mul, zero_add, abs_zero, zero_rpow (by linarith), sub_zero,
      abs_mul, abs_inv, abs_of_nonneg (rpow_nonneg (abs_nonneg t) _),
      show |t|⁻¹ * |t| ^ p = |t| ^ (p - 1) by
        rw [← rpow_neg_one, ← rpow_add (abs_pos.2 ht.2)]; congr 1; ring]
    calc |t| ^ (p - 1) < (ε ^ (p - 1)⁻¹) ^ (p - 1) :=
          rpow_lt_rpow (abs_nonneg t) (abs_lt.2 ht.1) (by linarith)
      _ = ε := by rw [← rpow_mul hε.le, inv_mul_cancel₀ (by linarith), rpow_one]
  · exact hasDerivAt_abs_rpow_of_ne hx

private lemma hasDerivAt_signedRpow_of_ne {r x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (signedRpow r) (r * |x| ^ (r - 1)) x := by
  rcases hx.lt_or_gt with hx | hx
  · have hev : signedRpow r =ᶠ[nhds x] fun y : ℝ ↦ -((-y) ^ r) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [signedRpow, abs_of_neg hy, not_le.2 hy]
    have hd := ((hasDerivAt_rpow_const (p := r) (Or.inl (neg_pos.2 hx).ne')).comp x
      (hasDerivAt_id' x).neg).neg
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by simp [abs_of_neg hx])
  · have hev : signedRpow r =ᶠ[nhds x] fun y : ℝ ↦ y ^ r := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; simp [signedRpow, abs_of_pos hy, hy.le]
    exact ((hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).congr_of_eventuallyEq hev).congr_deriv
      (by simp [abs_of_pos hx])

private def pairFlux (p R u v : ℝ) : ℝ :=
  (signedRpow (p - 1) (R + u + v) + signedRpow (p - 1) (R + u - v) -
    signedRpow (p - 1) (R - u + v) - signedRpow (p - 1) (R - u - v)) / 4

private def pairKernel (p R u v : ℝ) : ℝ :=
  (p / 2) * (pairFlux p R v u / v - pairFlux p R u v / u)

private lemma pairFlux_neg {p : ℝ} (hp : 1 < p) (R u v : ℝ) :
    pairFlux p (-R) u v = pairFlux p R u v := by
  have hq : 0 < p - 1 := by linarith
  simp only [pairFlux, show -R + u + v = -(R - u - v) by ring,
    show -R + u - v = -(R - u + v) by ring, show -R - u + v = -(R + u - v) by ring,
    show -R - u - v = -(R + u + v) by ring, signedRpow_neg hq]
  ring

private lemma pairKernel_abs {p : ℝ} (hp : 1 < p) (R u v : ℝ) :
    pairKernel p |R| u v = pairKernel p R u v := by
  rcases le_total 0 R with hR | hR
  · rw [abs_of_nonneg hR]
  · rw [abs_of_nonpos hR]; simp only [pairKernel, pairFlux_neg hp]

private lemma pairKernel_swap (p R u v : ℝ) : pairKernel p R v u = -pairKernel p R u v := by
  simp only [pairKernel]; ring

private def h3Kernel (R u v : ℝ) : ℝ :=
  if R ≤ u - v then (3 / 2 : ℝ) * (u ^ 2 - v ^ 2 - R ^ 2) / u
  else if R ≤ u + v then (3 / 4 : ℝ) * (u - v) * (u + v - R) ^ 2 / (u * v)
  else 0

private lemma pairKernel_three_eq_h3Kernel {R u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) (hR : 0 ≤ R) :
    pairKernel 3 R u v = h3Kernel R u v := by
  have hu : 0 < u := hv.trans_le hvu
  have hsr2 (x : ℝ) : signedRpow (3 - 1) x = if 0 ≤ x then x ^ 2 else -(x ^ 2) := by
    simp only [signedRpow, show (3 : ℝ) - 1 = 2 by norm_num, rpow_two, sq_abs]; split_ifs <;> ring
  simp only [pairKernel, pairFlux, hsr2, h3Kernel, show R + v - u = R - u + v by ring,
    show R - v + u = R + u - v by ring, show R - v - u = R - u - v by ring,
    ite_eq_left (by linarith : 0 ≤ R + u + v), ite_eq_left (by linarith : 0 ≤ R + u - v),
    ite_eq_left (by linarith : 0 ≤ R + v + u)]
  by_cases h1 : R ≤ u - v
  · rw [ite_eq_left h1, ite_eq_right (not_le.2 (by linarith : R - u - v < 0))]
    by_cases heq : R - u + v = 0
    · have : R = u - v := by linarith
      subst this; simp; field_simp [hu.ne', hv.ne']; ring
    · rw [ite_eq_right (not_le.2 (lt_of_le_of_ne (by linarith) heq))]
      field_simp [hu.ne', hv.ne']; ring
  · rw [ite_eq_right h1, ite_eq_left (by linarith : 0 ≤ R - u + v)]
    by_cases h2 : R ≤ u + v
    · rw [ite_eq_left h2]
      by_cases heq : R - u - v = 0
      · have : R = u + v := by linarith
        subst this; simp; field_simp [hu.ne', hv.ne']; ring
      · rw [ite_eq_right (not_le.2 (lt_of_le_of_ne (by linarith) heq))]
        field_simp [hu.ne', hv.ne']; ring
    · rw [ite_eq_right h2, ite_eq_left (by linarith : 0 ≤ R - u - v)]
      field_simp [hu.ne', hv.ne']; ring

private lemma h3Kernel_nonneg {R u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) (hR : 0 ≤ R) :
    0 ≤ h3Kernel R u v := by
  have hu : 0 < u := hv.trans_le hvu
  rw [h3Kernel]; split_ifs with h1 h2
  · have : R ^ 2 ≤ (u - v) ^ 2 := by nlinarith
    have : 0 ≤ u ^ 2 - v ^ 2 - R ^ 2 := by nlinarith
    positivity
  · have : 0 ≤ u - v := sub_nonneg.2 hvu; positivity
  · exact le_rfl

private lemma h3Kernel_ge_half_sum {R u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) (hR0 : 0 ≤ R)
    (hR : R ≤ (u + v) / 2) :
    (3 / 16 : ℝ) * (u ^ 2 - v ^ 2) / u ≤ h3Kernel R u v := by
  have hu : 0 < u := hv.trans_le hvu
  have huv_nn : 0 ≤ u - v := sub_nonneg.2 hvu
  rw [h3Kernel]; split_ifs with h1 h2
  · refine div_le_div_of_nonneg_right ?_ hu.le
    by_cases hvu2 : 2 * v ≤ u
    · have : R ^ 2 ≤ ((u + v) / 2) ^ 2 := by nlinarith
      nlinarith
    · have : R ^ 2 ≤ (u - v) ^ 2 := by nlinarith
      nlinarith
  · have hrem2 : ((u + v) / 2) ^ 2 ≤ (u + v - R) ^ 2 := by nlinarith
    have hnum1 : (3 / 16 : ℝ) * (u - v) * (u + v) ^ 2 ≤ (3 / 4 : ℝ) * (u - v) * (u + v - R) ^ 2 :=
      by nlinarith
    have hnum2 : (u ^ 2 - v ^ 2) * v ≤ (u - v) * (u + v) ^ 2 := by
      have hid : (u - v) * (u + v) ^ 2 - (u ^ 2 - v ^ 2) * v = (u - v) * (u + v) * u := by ring
      have hpos : 0 ≤ (u - v) * (u + v) * u := by positivity
      linarith
    rw [div_le_div_iff₀ hu (mul_pos hu hv)]
    have hmul : (3 / 16 : ℝ) * (u ^ 2 - v ^ 2) * v ≤
        (3 / 4 : ℝ) * (u - v) * (u + v - R) ^ 2 := by linarith
    nlinarith
  · exact absurd (by linarith) h2

private lemma h3Kernel_ge_u_add_half_v {R u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) (hR0 : 0 ≤ R)
    (hR : R ≤ u + v / 2) :
    (3 / 16 : ℝ) * (u - v) * v / u ≤ h3Kernel R u v := by
  have hu : 0 < u := hv.trans_le hvu
  have huv_nn : 0 ≤ u - v := sub_nonneg.2 hvu
  rw [h3Kernel]; split_ifs with h1 h2
  · refine div_le_div_of_nonneg_right ?_ hu.le
    have : R ^ 2 ≤ (u - v) ^ 2 := by nlinarith
    nlinarith
  · have hrem2 : (v / 2) ^ 2 ≤ (u + v - R) ^ 2 := by nlinarith
    have hnum : (3 / 16 : ℝ) * (u - v) * v ^ 2 ≤ (3 / 4 : ℝ) * (u - v) * (u + v - R) ^ 2 := by
      nlinarith
    rw [div_le_div_iff₀ hu (mul_pos hu hv)]; nlinarith
  · exact absurd (by linarith) h2

private lemma continuous_h3Kernel_abs (u v : ℝ) (hv : 0 < v) (hvu : v ≤ u) :
    Continuous (fun y : ℝ ↦ h3Kernel |y| u v) := by
  have hu : 0 < u := hv.trans_le hvu
  have hcont1 : Continuous (fun r : ℝ ↦ (3 / 2 : ℝ) * (u ^ 2 - v ^ 2 - r ^ 2) / u) := by
    fun_prop
  have hcont2 : Continuous (fun r : ℝ ↦ (3 / 4 : ℝ) * (u - v) * (u + v - r) ^ 2 / (u * v)) := by
    fun_prop
  have hinner : Continuous (fun r : ℝ ↦
      if r ≤ u + v then (3 / 4 : ℝ) * (u - v) * (u + v - r) ^ 2 / (u * v) else 0) :=
    Continuous.if_le hcont2 continuous_const continuous_id continuous_const fun r hr ↦ by simp [hr]
  have houter : Continuous (fun r : ℝ ↦ h3Kernel r u v) :=
    Continuous.if_le hcont1 hinner continuous_id continuous_const fun r hr ↦ by
      simp only [hr, ite_eq_left (by linarith : u - v ≤ u + v)]
      field_simp [hu.ne', hv.ne']; ring
  exact houter.comp continuous_abs

private lemma intervalIntegrable_abs_add_rpow {r R a b : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun y : ℝ ↦ |R + y| ^ r) volume a b := by
  have h0 (c : ℝ) : IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume 0 c := by
    rcases le_total 0 c with hc | hc
    · refine (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := c)).congr fun x hx ↦ ?_
      rw [Set.uIoc_of_le hc] at hx; rw [abs_of_pos hx.1]
    · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
      refine (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := -c)).congr fun x hx ↦ ?_
      rw [Set.uIoc_of_le (neg_nonneg.2 hc)] at hx; rw [abs_neg, abs_of_pos hx.1]
  simpa [add_comm] using ((h0 (a + R)).symm.trans (h0 (b + R))).comp_add_right R

private lemma ftc_avoiding_point {G g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn G (Set.Icc a b))
    (hderiv : ∀ y ∈ Set.Ioo a b, y ≠ c → HasDerivAt G (g y) y)
    (hint : IntervalIntegrable g volume a b) :
    ∫ y in a..b, g y = G b - G a := by
  by_cases hc : c ∈ Set.Ioo a b
  · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.1.le
      (hcont.mono (Set.Icc_subset_Icc_right hc.2.le))
      (fun y hy ↦ hderiv y ⟨hy.1, hy.2.trans hc.2⟩ hy.2.ne)
      (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hc.1.le hc.2.le)))
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2.le
      (hcont.mono (Set.Icc_subset_Icc_left hc.1.le))
      (fun y hy ↦ hderiv y ⟨hc.1.trans hy.1, hy.2⟩ hy.1.ne')
      (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hc.1.le hc.2.le)))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hc.1.le hc.2.le)))
      (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hc.1.le hc.2.le))), h1, h2]
    ring
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
      (fun y hy ↦ hderiv y hy fun heq ↦ hc (heq ▸ hy)) hint

private lemma four_factor_pos {p : ℝ} (hp : 3 < p) :
    0 < p * (p - 1) * (p - 2) * (p - 3) :=
  mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma pairKernel_eq_integral_h3 {p R u v : ℝ} (hp : 3 < p) (hv : 0 < v) (hvu : v ≤ u) :
    pairKernel p R u v =
      (p * (p - 1) * (p - 2) * (p - 3) / 12) *
        ∫ y in (-(u + v))..(u + v), h3Kernel |y| u v * |R + y| ^ (p - 4) := by
  have hu : 0 < u := hv.trans_le hvu
  have hint_all (a b : ℝ) :
      IntervalIntegrable (fun y : ℝ ↦ h3Kernel |y| u v * |R + y| ^ (p - 4)) volume a b :=
    (intervalIntegrable_abs_add_rpow (by linarith : -1 < p - 4)).continuousOn_mul
      (continuous_h3Kernel_abs u v hv hvu).continuousOn
  have htele (a b α β γ : ℝ) (hab : a ≤ b) :
      (p - 1) * (p - 2) * (p - 3) *
          ∫ y in a..b, (α + β * y + γ * y ^ 2) * |R + y| ^ (p - 4) =
        ((α + β * b + γ * b ^ 2) * ((p - 1) * (p - 2) * signedRpow (p - 3) (R + b)) -
          (β + 2 * γ * b) * ((p - 1) * |R + b| ^ (p - 2)) +
          (2 * γ) * signedRpow (p - 1) (R + b)) -
        ((α + β * a + γ * a ^ 2) * ((p - 1) * (p - 2) * signedRpow (p - 3) (R + a)) -
          (β + 2 * γ * a) * ((p - 1) * |R + a| ^ (p - 2)) +
          (2 * γ) * signedRpow (p - 1) (R + a)) := by
    let G : ℝ → ℝ := fun y ↦
      (α + β * y + γ * y ^ 2) * ((p - 1) * (p - 2) * signedRpow (p - 3) (R + y)) -
      (β + 2 * γ * y) * ((p - 1) * |R + y| ^ (p - 2)) + (2 * γ) * signedRpow (p - 1) (R + y)
    have hG_cont : Continuous G := by
      have hadd : Continuous (fun y : ℝ ↦ R + y) := continuous_const.add continuous_id
      have h1 := (continuous_signedRpow (by linarith : 0 < p - 3)).comp hadd
      have h2 := hadd.abs.rpow_const fun (_ : ℝ) ↦ Or.inr (by linarith : 0 ≤ p - 2)
      have h3 := (continuous_signedRpow (by linarith : 0 < p - 1)).comp hadd
      exact (((by fun_prop : Continuous fun y : ℝ ↦ α + β * y + γ * y ^ 2).mul
          (continuous_const.mul h1)).sub
        ((by fun_prop : Continuous fun y : ℝ ↦ β + 2 * γ * y).mul
          (continuous_const.mul h2))).add (continuous_const.mul h3)
    have hG_deriv : ∀ y ∈ Set.Ioo a b, y ≠ -R →
        HasDerivAt G ((p - 1) * (p - 2) * (p - 3) *
          ((α + β * y + γ * y ^ 2) * |R + y| ^ (p - 4))) y := fun y _ hy ↦ by
      have hne : R + y ≠ 0 := fun h ↦ hy (by linarith)
      have hRy : HasDerivAt (fun t : ℝ ↦ R + t) 1 y :=
        ((hasDerivAt_const y R).add (hasDerivAt_id' y)).congr_deriv (by ring)
      have hq : HasDerivAt (fun t : ℝ ↦ α + β * t + γ * t ^ 2) (β + 2 * γ * y) y := by
        refine (((hasDerivAt_const y α).add ((hasDerivAt_id' y).const_mul β)).add
          ((hasDerivAt_pow 2 y).const_mul γ)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      have hq' : HasDerivAt (fun t : ℝ ↦ β + 2 * γ * t) (2 * γ) y :=
        ((hasDerivAt_const y β).add ((hasDerivAt_id' y).const_mul (2 * γ))).congr_deriv (by ring)
      have hs1 : HasDerivAt (fun t : ℝ ↦ signedRpow (p - 3) (R + t))
          ((p - 3) * |R + y| ^ (p - 4)) y :=
        ((hasDerivAt_signedRpow_of_ne (r := p - 3) hne).comp y hRy).congr_deriv
          (by rw [show (p - 3) - 1 = p - 4 by ring]; ring)
      have hs2 : HasDerivAt (fun t : ℝ ↦ |R + t| ^ (p - 2))
          ((p - 2) * signedRpow (p - 3) (R + y)) y :=
        ((hasDerivAt_abs_rpow_of_ne (r := p - 2) hne).comp y hRy).congr_deriv
          (by rw [show (p - 2) - 1 = p - 3 by ring]; ring)
      have hs3 : HasDerivAt (fun t : ℝ ↦ signedRpow (p - 1) (R + t))
          ((p - 1) * |R + y| ^ (p - 2)) y :=
        ((hasDerivAt_signedRpow_of_ne (r := p - 1) hne).comp y hRy).congr_deriv
          (by rw [show (p - 1) - 1 = p - 2 by ring]; ring)
      exact (((hq.mul (hs1.const_mul ((p - 1) * (p - 2)))).sub
        (hq'.mul (hs2.const_mul (p - 1)))).add (hs3.const_mul (2 * γ))).congr_deriv (by ring)
    have hint_poly : IntervalIntegrable
        (fun y : ℝ ↦ (p - 1) * (p - 2) * (p - 3) * ((α + β * y + γ * y ^ 2) * |R + y| ^ (p - 4)))
        volume a b :=
      IntervalIntegrable.const_mul
        ((intervalIntegrable_abs_add_rpow (by linarith : -1 < p - 4)).continuousOn_mul
          (by fun_prop : Continuous fun y : ℝ ↦ α + β * y + γ * y ^ 2).continuousOn) _
    rw [← intervalIntegral.integral_const_mul]
    exact ftc_avoiding_point (c := -R) hab hG_cont.continuousOn hG_deriv hint_poly
  set I1 := ∫ y in (-(u + v))..(-(u - v)), h3Kernel |y| u v * |R + y| ^ (p - 4)
  set I2 := ∫ y in (-(u - v))..(u - v), h3Kernel |y| u v * |R + y| ^ (p - 4)
  set I3 := ∫ y in (u - v)..(u + v), h3Kernel |y| u v * |R + y| ^ (p - 4)
  have hsplit : ∫ y in (-(u + v))..(u + v), h3Kernel |y| u v * |R + y| ^ (p - 4) =
      I1 + I2 + I3 := by
    dsimp [I1, I2, I3]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_all (-(u + v)) (-(u - v))) (hint_all (-(u - v)) (u + v)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_all (-(u - v)) (u - v)) (hint_all (u - v) (u + v))]
    ring
  have hI1 : I1 = ∫ y in (-(u + v))..(-(u - v)),
      ((3 * (u - v) * (u + v) ^ 2 / (4 * u * v)) + (3 * (u - v) * (u + v) / (2 * u * v)) * y +
        (3 * (u - v) / (4 * u * v)) * y ^ 2) * |R + y| ^ (p - 4) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have habs : |y| = -y := abs_of_nonpos (by linarith [hy.2])
    have hle2 : -y ≤ u + v := by linarith [hy.1]
    simp only [h3Kernel, habs, ite_eq_left hle2]; congr 1
    split_ifs with hle1
    · have : y = -(u - v) := by linarith [le_antisymm hle1 (by linarith [hy.2])]
      subst this; field_simp [hu.ne', hv.ne']; ring
    · field_simp [hu.ne', hv.ne']; ring
  have hI2 : I2 = ∫ y in (-(u - v))..(u - v),
      ((3 * (u ^ 2 - v ^ 2) / (2 * u)) + 0 * y + (-(3 / (2 * u))) * y ^ 2) *
        |R + y| ^ (p - 4) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    simp only [h3Kernel, ite_eq_left (abs_le.2 ⟨hy.1, hy.2⟩), sq_abs]
    congr 1; field_simp [hu.ne']; ring
  have hI3 : I3 = ∫ y in (u - v)..(u + v),
      ((3 * (u - v) * (u + v) ^ 2 / (4 * u * v)) + (-(3 * (u - v) * (u + v) / (2 * u * v))) * y +
        (3 * (u - v) / (4 * u * v)) * y ^ 2) * |R + y| ^ (p - 4) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have habs : |y| = y := abs_of_nonneg (by linarith [hy.1])
    have hle2 : y ≤ u + v := hy.2
    simp only [h3Kernel, habs, ite_eq_left hle2]; congr 1
    split_ifs with hle1
    · have : y = u - v := le_antisymm hle1 hy.1
      subst this; field_simp [hu.ne', hv.ne']; ring
    · field_simp [hu.ne', hv.ne']; ring
  have hstep1 := htele (-(u + v)) (-(u - v)) (3 * (u - v) * (u + v) ^ 2 / (4 * u * v))
    (3 * (u - v) * (u + v) / (2 * u * v)) (3 * (u - v) / (4 * u * v)) (by linarith)
  have hstep2 := htele (-(u - v)) (u - v)
    (3 * (u ^ 2 - v ^ 2) / (2 * u)) 0 (-(3 / (2 * u))) (by linarith)
  have hstep3 := htele (u - v) (u + v) (3 * (u - v) * (u + v) ^ 2 / (4 * u * v))
    (-(3 * (u - v) * (u + v) / (2 * u * v))) (3 * (u - v) / (4 * u * v)) (by linarith)
  rw [hsplit, show (p * (p - 1) * (p - 2) * (p - 3) / 12) * (I1 + I2 + I3) =
    (p / 12) * (((p - 1) * (p - 2) * (p - 3) * I1) + ((p - 1) * (p - 2) * (p - 3) * I2) +
      ((p - 1) * (p - 2) * (p - 3) * I3)) by ring, hI1, hI2, hI3, hstep1, hstep2, hstep3]
  simp only [pairKernel, pairFlux, show R + (u + v) = R + u + v by ring,
    show R + (u - v) = R + u - v by ring, show R + -(u - v) = R - u + v by ring,
    show R + -(u + v) = R - u - v by ring, show R + v + u = R + u + v by ring,
    show R + v - u = R - u + v by ring, show R - v + u = R + u - v by ring,
    show R - v - u = R - u - v by ring]
  field_simp [hu.ne', hv.ne']; ring

private lemma pairKernel_nonneg {p R u v : ℝ} (hp : 3 ≤ p) (hv : 0 < v) (hvu : v ≤ u) :
    0 ≤ pairKernel p R u v := by
  rw [← pairKernel_abs (by linarith)]
  rcases eq_or_lt_of_le hp with rfl | hp3
  · rw [pairKernel_three_eq_h3Kernel hv hvu (abs_nonneg R)]
    exact h3Kernel_nonneg hv hvu (abs_nonneg R)
  · rw [pairKernel_eq_integral_h3 hp3 hv hvu]
    exact mul_nonneg (div_nonneg (four_factor_pos hp3).le (by norm_num))
      (intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
        mul_nonneg (h3Kernel_nonneg hv hvu (abs_nonneg y)) (rpow_nonneg (abs_nonneg _) _))

private lemma pairKernel_ge_const_mul_sub {p R u v a' b' M : ℝ} (hp : 3 < p) (hv : 0 < v)
    (hvu : v ≤ u) (ha' : 0 ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ u / 2)
    (hM : ∀ y ∈ Set.Icc a' b', M ≤ |R + y| ^ (p - 4)) (hM_nn : 0 ≤ M) :
    (p * (p - 1) * (p - 2) * (p - 3) / 12) *
        (((3 / 16 : ℝ) * (u ^ 2 - v ^ 2) / u * M) * (b' - a')) ≤
      pairKernel p R u v := by
  have hu : 0 < u := hv.trans_le hvu
  have hint (s t : ℝ) :
      IntervalIntegrable (fun y : ℝ ↦ h3Kernel |y| u v * |R + y| ^ (p - 4)) volume s t :=
    (intervalIntegrable_abs_add_rpow (by linarith : -1 < p - 4)).continuousOn_mul
      (continuous_h3Kernel_abs u v hv hvu).continuousOn
  have hsub : ∫ y in a'..b', h3Kernel |y| u v * |R + y| ^ (p - 4) ≤
      ∫ y in (-(u + v))..(u + v), h3Kernel |y| u v * |R + y| ^ (p - 4) := by
    have h1 : 0 ≤ ∫ y in (-(u + v))..a', h3Kernel |y| u v * |R + y| ^ (p - 4) :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
        mul_nonneg (h3Kernel_nonneg hv hvu (abs_nonneg y)) (rpow_nonneg (abs_nonneg _) _)
    have h2 : 0 ≤ ∫ y in b'..(u + v), h3Kernel |y| u v * |R + y| ^ (p - 4) :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
        mul_nonneg (h3Kernel_nonneg hv hvu (abs_nonneg y)) (rpow_nonneg (abs_nonneg _) _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-(u + v)) a') (hint a' (u + v)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint a' b') (hint b' (u + v))]
    linarith
  have hlo : ((3 / 16 : ℝ) * (u ^ 2 - v ^ 2) / u * M) * (b' - a') ≤
      ∫ y in a'..b', h3Kernel |y| u v * |R + y| ^ (p - 4) := by
    have hmono := intervalIntegral.integral_mono_on hab'
      (continuous_const.intervalIntegrable a' b') (hint a' b') fun y hy ↦ by
      have hy0 : 0 ≤ y := ha'.trans hy.1
      rw [abs_of_nonneg hy0]
      exact mul_le_mul (h3Kernel_ge_half_sum hv hvu hy0 (by linarith [hy.2]))
        (hM y hy) hM_nn (h3Kernel_nonneg hv hvu hy0)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  rw [pairKernel_eq_integral_h3 hp hv hvu]
  exact mul_le_mul_of_nonneg_left (hlo.trans hsub)
    (div_nonneg (four_factor_pos hp).le (by norm_num))

/-! #### Straight-line path helpers and derivative identity -/

private def pathWeight {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (k : Fin n) : ℝ :=
  (1 - t) * a k ^ 2 + t / n

private lemma pathWeight_pos {n : ℕ} [NeZero n] (a : Fin n → ℝ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) (k : Fin n) : 0 < pathWeight a t k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have : 0 ≤ (1 - t) * a k ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  dsimp [pathWeight]; positivity

private lemma pathWeight_sum {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) (t : ℝ) :
    ∑ k : Fin n, pathWeight a t k = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  simp only [pathWeight, sum_add_distrib, ← mul_sum, ha, mul_one, sum_const, card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']; ring

private lemma sum_sub_inv_sq_of_sum_eq_one {n : ℕ} [NeZero n] {f : Fin n → ℝ}
    (hf : ∑ i, f i = 1) :
    ∑ i : Fin n, (f i - (n : ℝ)⁻¹) ^ 2 = (∑ i, f i ^ 2) - (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hmid : ∑ i : Fin n, 2 * f i * (n : ℝ)⁻¹ = (2 * (n : ℝ)⁻¹) * ∑ i : Fin n, f i := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [sub_sq]
  rw [sum_add_distrib, sum_sub_distrib, hmid, hf, sum_const, card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']; ring

private lemma sum_rem_eq {n : ℕ} (f : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, f m.1 = (∑ k : Fin n, f k) - f i - f j := by
  have h1 := add_sum_erase univ f (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) f (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)
  have hbij : ∑ m ∈ (univ.erase i).erase j, f m =
      ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, f m.1 :=
    sum_bij (fun m hm ↦ ⟨m, (mem_erase.1 (mem_erase.1 hm).2).1, (mem_erase.1 hm).1⟩)
      (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨m, hm1, hm2⟩ _ ↦ ⟨m, mem_erase.2 ⟨hm2, mem_erase.2 ⟨hm1, mem_univ m⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  linarith

/-- Straight-line path derivative identity for `F(t) = 𝔼_ε |∑ k, √(pathWeight a t k) ε_k|^p`. -/
private lemma rademacher_path_deriv {n : ℕ} [NeZero n] {p : ℝ} (hp : 3 ≤ p) (a : Fin n → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let w := pathWeight a t
    let c : Fin n → ℝ := fun k ↦ √(w k)
    HasDerivAt (fun s : ℝ ↦ 𝔼 ε : Fin n → ℤˣ, |∑ k, (ε k : ℝ) * √(pathWeight a s k)| ^ p)
      ((1 - t)⁻¹ * ((2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        if i = j then (0 : ℝ) else
          (w i - w j) * 𝔼 ε : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
            pairKernel p |∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε m : ℝ) * c m.1| (c i) (c j)))
      t := by
  intro w c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hw_pos (k : Fin n) : 0 < w k := pathWeight_pos a ht0 ht1.le k
  have hw_sum : ∑ k : Fin n, w k = 1 := pathWeight_sum ha t
  have hc_deriv (k : Fin n) :
      HasDerivAt (fun s : ℝ ↦ √(pathWeight a s k)) (((n : ℝ)⁻¹ - a k ^ 2) / (2 * c k)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ pathWeight a s k) ((n : ℝ)⁻¹ - a k ^ 2) t := by
      have ha' : HasDerivAt (fun s : ℝ ↦ (1 - s) * a k ^ 2) (-(a k ^ 2)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const (a k ^ 2)).congr_deriv
          (by ring)
      have hb' : HasDerivAt (fun s : ℝ ↦ s / (n : ℝ)) ((n : ℝ)⁻¹) t :=
        ((hasDerivAt_id' t).div_const (n : ℝ)).congr_deriv (by ring)
      exact (ha'.add hb').congr_deriv (by ring)
    exact ((Real.hasDerivAt_sqrt (hw_pos k).ne').comp t h1).congr_deriv (by ring)
  have hterm_deriv (ε : Fin n → ℤˣ) :
      HasDerivAt (fun s : ℝ ↦ |∑ k, (ε k : ℝ) * √(pathWeight a s k)| ^ p)
        (p * signedRpow (p - 1) (∑ k, (ε k : ℝ) * c k) *
          ∑ k, (ε k : ℝ) * (((n : ℝ)⁻¹ - a k ^ 2) / (2 * c k))) t :=
    (hasDerivAt_abs_rpow (by linarith) _).comp t
      (HasDerivAt.fun_sum fun k _ ↦ (hc_deriv k).const_mul (ε k : ℝ))
  have hF_deriv :
      HasDerivAt (fun s : ℝ ↦ 𝔼 ε : Fin n → ℤˣ, |∑ k, (ε k : ℝ) * √(pathWeight a s k)| ^ p)
        (𝔼 ε : Fin n → ℤˣ, p * signedRpow (p - 1) (∑ k, (ε k : ℝ) * c k) *
          ∑ k, (ε k : ℝ) * (((n : ℝ)⁻¹ - a k ^ 2) / (2 * c k))) t := by
    have hfun : (fun s : ℝ ↦ 𝔼 ε : Fin n → ℤˣ, |∑ k, (ε k : ℝ) * √(pathWeight a s k)| ^ p) =
        fun s : ℝ ↦ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
          ∑ ε : Fin n → ℤˣ, |∑ k, (ε k : ℝ) * √(pathWeight a s k)| ^ p := by
      ext s; rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    rw [hfun, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (HasDerivAt.fun_sum fun ε _ ↦ hterm_deriv ε).const_mul _
  refine hF_deriv.congr_deriv ?_
  set g : Fin n → ℝ :=
    fun k ↦ 𝔼 ε : Fin n → ℤˣ, (ε k : ℝ) * signedRpow (p - 1) (∑ m, (ε m : ℝ) * c m)
  have hrew1 : (𝔼 ε : Fin n → ℤˣ, p * signedRpow (p - 1) (∑ k, (ε k : ℝ) * c k) *
        ∑ k, (ε k : ℝ) * (((n : ℝ)⁻¹ - a k ^ 2) / (2 * c k))) =
      (1 - t)⁻¹ * ((2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        (w i - w j) * ((p / 2) * (g j / c j - g i / c i))) := by
    have h1 : (𝔼 ε : Fin n → ℤˣ, p * signedRpow (p - 1) (∑ k, (ε k : ℝ) * c k) *
          ∑ k, (ε k : ℝ) * (((n : ℝ)⁻¹ - a k ^ 2) / (2 * c k))) =
        ∑ k : Fin n, (p / 2) * (((n : ℝ)⁻¹ - a k ^ 2) / c k) * g k := by
      have hpt (ε : Fin n → ℤˣ) :
          p * signedRpow (p - 1) (∑ m, (ε m : ℝ) * c m) *
            ∑ k, (ε k : ℝ) * (((n : ℝ)⁻¹ - a k ^ 2) / (2 * c k)) =
          ∑ k, (p / 2) * (((n : ℝ)⁻¹ - a k ^ 2) / c k) *
            ((ε k : ℝ) * signedRpow (p - 1) (∑ m, (ε m : ℝ) * c m)) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
      rw [expect_congr rfl fun ε _ ↦ hpt ε, expect_sum_comm]
      exact sum_congr rfl fun k _ ↦ (mul_expect _ _ _).symm
    have h1mt : 1 - t ≠ 0 := sub_ne_zero.2 ht1.ne'
    have hw_diff (k : Fin n) : (n : ℝ)⁻¹ - a k ^ 2 = (1 - t)⁻¹ * ((n : ℝ)⁻¹ - w k) := by
      dsimp [w, pathWeight]; field_simp [h1mt, hn_pos.ne']; ring
    have hw_avg (k : Fin n) : (n : ℝ)⁻¹ - w k = (n : ℝ)⁻¹ * ∑ j : Fin n, (w j - w k) := by
      rw [sum_sub_distrib, hw_sum, sum_const, card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hsym : ∑ i : Fin n, ∑ j : Fin n, (w i - w j) * ((p / 2) * (g j / c j - g i / c i)) =
        2 * ∑ k : Fin n, (∑ j : Fin n, (w j - w k)) * ((p / 2) * (g k / c k)) := by
      have hexp : ∑ i : Fin n, ∑ j : Fin n, (w i - w j) * ((p / 2) * (g j / c j - g i / c i)) =
          (∑ i : Fin n, ∑ j : Fin n, (w i - w j) * ((p / 2) * (g j / c j))) -
          (∑ i : Fin n, ∑ j : Fin n, (w i - w j) * ((p / 2) * (g i / c i))) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
      have hswap : ∑ i : Fin n, ∑ j : Fin n, (w i - w j) * ((p / 2) * (g j / c j)) =
          ∑ k : Fin n, (∑ j : Fin n, (w j - w k)) * ((p / 2) * (g k / c k)) := by
        rw [sum_comm]; exact sum_congr rfl fun k _ ↦ (sum_mul _ _ _).symm
      have hneg : ∑ i : Fin n, ∑ j : Fin n, (w i - w j) * ((p / 2) * (g i / c i)) =
          -(∑ k : Fin n, (∑ j : Fin n, (w j - w k)) * ((p / 2) * (g k / c k))) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun k _ ↦ ?_
        rw [← sum_mul, ← neg_mul, ← sum_neg_distrib]
        congr 1; exact sum_congr rfl fun j _ ↦ by ring
      rw [hexp, hswap, hneg]; ring
    rw [h1, hsym]
    simp_rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hw_diff k, hw_avg k]; field_simp [h1mt, hn_pos.ne']
  rw [hrew1]; congr 2
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij]; congr 1
    let e : (Fin n → ℤˣ) ≃ ((ℤˣ × ℤˣ) × ({m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ)) :=
      { toFun := fun ε ↦ ((ε i, ε j), fun m ↦ ε m.1)
        invFun := fun q m ↦
          if h1 : m = i then q.1.1 else if h2 : m = j then q.1.2 else q.2 ⟨m, h1, h2⟩
        left_inv := fun ε ↦ by
          ext m; by_cases h1 : m = i
          · subst h1; simp
          · by_cases h2 : m = j
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun q ↦ by
          refine Prod.ext (Prod.ext (by simp) (by simp [Ne.symm hij])) ?_
          ext ⟨m, hm1, hm2⟩; simp [hm1, hm2] }
    have hsplit (d₁ d₂ : ℤˣ) (ε' : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ) :
        ∑ m : Fin n, (e.symm ((d₁, d₂), ε') m : ℝ) * c m =
          (∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε' m : ℝ) * c m.1) +
            (d₁ : ℝ) * c i + (d₂ : ℝ) * c j := by
      have hrem := sum_rem_eq (fun m ↦ (e.symm ((d₁, d₂), ε') m : ℝ) * c m) hij
      have h1 : (e.symm ((d₁, d₂), ε') i : ℝ) * c i = (d₁ : ℝ) * c i := by simp [e]
      have h2 : (e.symm ((d₁, d₂), ε') j : ℝ) * c j = (d₂ : ℝ) * c j := by simp [e, Ne.symm hij]
      have h3 : ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (e.symm ((d₁, d₂), ε') m.1 : ℝ) * c m.1 =
          ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε' m : ℝ) * c m.1 :=
        sum_congr rfl fun ⟨m, hm1, hm2⟩ _ ↦ by simp [e, hm1, hm2]
      linarith
    have hexp_pair (f : ℤˣ × ℤˣ → ℝ) :
        (𝔼 q : ℤˣ × ℤˣ, f q) = (f (1, 1) + f (1, -1) + f (-1, 1) + f (-1, -1)) / 4 := by
      have hu (φ : ℤˣ → ℝ) : (𝔼 d : ℤˣ, φ d) = (φ 1 + φ (-1)) / 2 := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.card, univ_units_int,
          sum_pair (by decide), card_pair (by decide)]; norm_num
      rw [← univ_product_univ, expect_product]; simp_rw [hu]; ring
    have hgi : g i = 𝔼 ε' : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
        pairFlux p (∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε' m : ℝ) * c m.1) (c i) (c j) := by
      dsimp [g]
      rw [← Fintype.expect_equiv e.symm _ _ fun _ ↦ rfl, ← univ_product_univ, expect_product,
        expect_comm]
      refine expect_congr rfl fun ε' _ ↦ ?_
      rw [hexp_pair]; simp_rw [hsplit]
      simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, Units.val_one, Int.cast_one,
        Units.val_neg, Int.cast_neg, one_mul, neg_one_mul, pairFlux]
      set X := ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε' m : ℝ) * c m.1
      rw [show X + c i + -c j = X + c i - c j by ring,
        show X + -c i + c j = X - c i + c j by ring,
        show X + -c i + -c j = X - c i - c j by ring]
      ring
    have hgj : g j = 𝔼 ε' : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
        pairFlux p (∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε' m : ℝ) * c m.1) (c j) (c i) := by
      dsimp [g]
      rw [← Fintype.expect_equiv e.symm _ _ fun _ ↦ rfl, ← univ_product_univ, expect_product,
        expect_comm]
      refine expect_congr rfl fun ε' _ ↦ ?_
      rw [hexp_pair]; simp_rw [hsplit]
      simp only [e, Equiv.coe_fn_symm_mk, Ne.symm hij, ↓reduceDIte, Units.val_one,
        Int.cast_one, Units.val_neg, Int.cast_neg, one_mul, neg_one_mul, pairFlux]
      set X := ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε' m : ℝ) * c m.1
      rw [show X + c i + c j = X + c j + c i by ring, show X + c i + -c j = X - c j + c i by ring,
        show X + -c i + c j = X + c j - c i by ring, show X + -c i + -c j = X - c j - c i by ring]
      ring
    rw [hgi, hgj, expect_div, expect_div, ← expect_sub_distrib, mul_expect]
    exact expect_congr rfl fun ε' _ ↦ by rw [pairKernel_abs (by linarith), pairKernel]

/-- Reduction of diagonal stability on `Fin n` to a uniform pairwise lower bound on `(t₀, 1)`. -/
private lemma rademacher_diag_from_pairwise {n : ℕ} [NeZero n] {p t0 K : ℝ} (hp : 3 ≤ p)
    (ht0 : 0 ≤ t0) (ht01 : t0 < 1) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hpair : ∀ t ∈ Set.Ioo t0 1, ∀ i j : Fin n, i ≠ j →
      let w := pathWeight a t
      let c : Fin n → ℝ := fun k ↦ √(w k)
      w j ≤ w i →
      K * (w i - w j) ≤ 𝔼 ε : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
        pairKernel p |∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε m : ℝ) * c m.1| (c i) (c j)) :
    (K / 2) * (1 - t0) ^ 2 * ∑ i, (a i ^ 2 - (n : ℝ)⁻¹) ^ 2 ≤
      rademacherMomentKhintchine p (fun _ : Fin n ↦ √((n : ℝ)⁻¹)) ^ p -
        rademacherMomentKhintchine p a ^ p := by
  have hp0 : 0 < p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  let F : ℝ → ℝ := fun s ↦ 𝔼 ε : Fin n → ℤˣ, |∑ k, (ε k : ℝ) * √(pathWeight a s k)| ^ p
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    have hcont : Continuous F := by
      dsimp [F]
      rw [show (fun s : ℝ ↦ 𝔼 ε : Fin n → ℤˣ, |∑ k, (ε k : ℝ) * √(pathWeight a s k)| ^ p) =
          fun s : ℝ ↦ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
            ∑ ε : Fin n → ℤˣ, |∑ k, (ε k : ℝ) * √(pathWeight a s k)| ^ p by
        ext s; rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]]
      refine continuous_const.mul ?_
      have hterm (ε : Fin n → ℤˣ) :
          Continuous (fun s : ℝ ↦ |∑ k, (ε k : ℝ) * √(pathWeight a s k)| ^ p) := by
        have hsum : Continuous (fun s : ℝ ↦ ∑ k, (ε k : ℝ) * √(pathWeight a s k)) := by
          dsimp [pathWeight]; fun_prop
        exact hsum.abs.rpow_const fun _ ↦ Or.inr (by linarith)
      fun_prop
    exact hcont.continuousOn
  have hF0 : F 0 = rademacherMomentKhintchine p a ^ p := by
    rw [rademacherMoment_rpow_eq_expect_abs hp0]
    dsimp [F]
    have hsigns (s : Fin n → ℤˣ) :
        (𝔼 ε : Fin n → ℤˣ, |∑ k, (ε k : ℝ) * ((s k : ℝ) * a k)| ^ p) =
          𝔼 ε : Fin n → ℤˣ, |∑ k, (ε k : ℝ) * a k| ^ p := by
      let e : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
        { toFun := fun ε k ↦ ε k * s k
          invFun := fun ε k ↦ ε k * s k
          left_inv := fun ε ↦ by ext k; simp [mul_assoc]
          right_inv := fun ε ↦ by ext k; simp [mul_assoc] }
      refine Fintype.expect_equiv e _ _ fun ε ↦ ?_
      congr 2; exact sum_congr rfl fun k _ ↦ by simp [e, mul_assoc]
    simp_rw [show ∀ k, √(pathWeight a 0 k) = |a k| from fun k ↦ by
      simp [pathWeight, sqrt_sq_eq_abs]]
    let s : Fin n → ℤˣ := fun k ↦ if 0 ≤ a k then 1 else -1
    have hsk (k : Fin n) : |a k| = (s k : ℝ) * a k := by
      dsimp [s]; split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    simp_rw [hsk]; exact hsigns s
  have hF1 : F 1 = rademacherMomentKhintchine p (fun _ : Fin n ↦ √((n : ℝ)⁻¹)) ^ p := by
    rw [rademacherMoment_rpow_eq_expect_abs hp0]
    dsimp [F]; refine expect_congr rfl fun ε _ ↦ ?_
    simp [pathWeight, one_div]
  set V := ∑ i : Fin n, (a i ^ 2 - (n : ℝ)⁻¹) ^ 2
  have hmono {s0 L : ℝ} (hs0 : 0 ≤ s0)
      (hL : ∀ t ∈ Set.Ioo s0 1, ∀ i j : Fin n, i ≠ j →
        let w := pathWeight a t; let c : Fin n → ℝ := fun k ↦ √(w k)
        w j ≤ w i → L * (w i - w j) ≤ 𝔼 ε : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
          pairKernel p |∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε m : ℝ) * c m.1| (c i) (c j)) :
      MonotoneOn (fun s ↦ F s + (L / 2) * (1 - s) ^ 2 * V) (Set.Icc s0 1) := by
    have hqd (t : ℝ) :
        HasDerivAt (fun s : ℝ ↦ (L / 2) * (1 - s) ^ 2 * V) (-L * (1 - t) * V) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      refine (((hsub.pow 2).const_mul (L / 2)).mul_const V).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc s0 1)
      ((hF_cont.mono (Set.Icc_subset_Icc_left hs0)).add (by fun_prop : Continuous _).continuousOn)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact ((rademacher_path_deriv hp a ha (hs0.trans_lt ht.1) ht.2).add
          (hqd t)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hFd := rademacher_path_deriv hp a ha (hs0.trans_lt ht.1) ht.2
    have hGd : HasDerivAt (fun s ↦ F s + (L / 2) * (1 - s) ^ 2 * V) _ t := hFd.add (hqd t)
    rw [hGd.deriv]
    set w := pathWeight a t; set c : Fin n → ℝ := fun k ↦ √(w k)
    have hsum_ge : L * ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else
          (w i - w j) * 𝔼 ε : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
            pairKernel p |∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε m : ℝ) * c m.1| (c i) (c j) := by
      rw [mul_sum]; refine sum_le_sum fun i _ ↦ ?_
      rw [mul_sum]; refine sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij]
        rcases le_total (w j) (w i) with hji | hij'
        · calc L * (w i - w j) ^ 2 = (w i - w j) * (L * (w i - w j)) := by ring
            _ ≤ (w i - w j) * _ :=
                mul_le_mul_of_nonneg_left (hL t ht i j hij hji) (sub_nonneg.2 hji)
        · set Rem_ij := {m : Fin n // m ≠ i ∧ m ≠ j}
          set Rem_ji := {m : Fin n // m ≠ j ∧ m ≠ i}
          let eqS : Rem_ji ≃ Rem_ij :=
            { toFun := fun m ↦ ⟨m.1, m.2.2, m.2.1⟩, invFun := fun m ↦ ⟨m.1, m.2.2, m.2.1⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          have heq_exp :
              (𝔼 ε : Rem_ij → ℤˣ, pairKernel p |∑ m : Rem_ij, (ε m : ℝ) * c m.1| (c i) (c j)) =
              -(𝔼 ε : Rem_ji → ℤˣ, pairKernel p |∑ m : Rem_ji, (ε m : ℝ) * c m.1| (c j) (c i)) := by
            rw [← expect_neg_distrib]
            refine (Fintype.expect_equiv (eqS.arrowCongr (Equiv.refl ℤˣ)) _ _ fun ε ↦ ?_).symm
            rw [pairKernel_swap, neg_neg]
            have hsum_eq : ∑ m : Rem_ji, (ε m : ℝ) * c m.1 =
                ∑ m : Rem_ij, ((eqS.arrowCongr (Equiv.refl ℤˣ) ε) m : ℝ) * c m.1 := by
              simpa [eqS, Equiv.arrowCongr] using
                eqS.sum_comp (fun m : Rem_ij ↦ (ε (eqS.symm m) : ℝ) * c m.1)
            rw [hsum_eq]
          rw [heq_exp]
          calc L * (w i - w j) ^ 2 = (w j - w i) * (L * (w j - w i)) := by ring
            _ ≤ (w j - w i) * _ :=
                mul_le_mul_of_nonneg_left (hL t ht j i (Ne.symm hij) hij') (sub_nonneg.2 hij')
            _ = (w i - w j) * -_ := by ring
    have hvar_id : (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2 =
        (1 - t) ^ 2 * V := by
      have hw_sum : ∑ k : Fin n, w k = 1 := pathWeight_sum ha t
      have hexp1 : ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2 =
          2 * (n : ℝ) * (∑ i : Fin n, w i ^ 2) - 2 * (∑ i : Fin n, w i) ^ 2 := by
        have hpt (i : Fin n) : ∑ j : Fin n, (w i - w j) ^ 2 =
            (n : ℝ) * w i ^ 2 - (2 * ∑ j : Fin n, w j) * w i + ∑ j : Fin n, w j ^ 2 := by
          have hmid : ∑ j : Fin n, 2 * w i * w j = (2 * w i) * ∑ j : Fin n, w j := by rw [mul_sum]
          simp_rw [sub_sq]
          rw [sum_add_distrib, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, hmid]; ring
        simp_rw [hpt]
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_fin,
          nsmul_eq_mul]; ring
      have h1 : (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2 =
          ∑ i : Fin n, (w i - (n : ℝ)⁻¹) ^ 2 := by
        rw [hexp1, hw_sum, sum_sub_inv_sq_of_sum_eq_one hw_sum]; field_simp [hn_pos.ne']
      rw [h1, mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [show w i - (n : ℝ)⁻¹ = (1 - t) * (a i ^ 2 - (n : ℝ)⁻¹) by
        dsimp [w, pathWeight]; field_simp [hn_pos.ne']; ring]; ring
    have hpos : 0 < 1 - t := sub_pos.2 ht.2
    have hmul := mul_le_mul_of_nonneg_left hsum_ge
      (mul_nonneg (inv_nonneg.2 hpos.le) (by positivity : (0 : ℝ) ≤ (2 * (n : ℝ))⁻¹))
    have hlhs : (1 - t)⁻¹ * (2 * (n : ℝ))⁻¹ * (L * ∑ i, ∑ j, (w i - w j) ^ 2) =
        L * (1 - t) * V := by
      calc (1 - t)⁻¹ * (2 * (n : ℝ))⁻¹ * (L * ∑ i, ∑ j, (w i - w j) ^ 2)
          = (1 - t)⁻¹ * L * ((2 * (n : ℝ))⁻¹ * ∑ i, ∑ j, (w i - w j) ^ 2) := by ring
        _ = (1 - t)⁻¹ * L * ((1 - t) ^ 2 * V) := by rw [hvar_id]
        _ = L * (1 - t) * V := by field_simp [hpos.ne']
    linarith
  have hF_mono := hmono (s0 := 0) (L := 0) le_rfl fun t ht _ j _ hji ↦ by
    rw [zero_mul]
    exact expect_nonneg fun _ _ ↦
      pairKernel_nonneg hp (sqrt_pos.2 (pathWeight_pos a ht.1 ht.2.le j)) (sqrt_le_sqrt hji)
  have hFt0 : F 0 ≤ F t0 := by
    simpa using hF_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht01.le⟩ ht0
  have hG_le := (hmono ht0 hpair) ⟨le_rfl, ht01.le⟩ ⟨ht01.le, le_rfl⟩ ht01.le
  simp only [sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero] at hG_le
  rw [← hF1, ← hF0]; linarith

/-! #### Pairwise lower bounds in the three analytic regimes -/

private lemma pairwise_lower_bound_of_three_lt_lt_four {n : ℕ} [NeZero n] {p : ℝ}
    (hp3 : 3 < p) (hp4 : p < 4) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {i j : Fin n} (hij : i ≠ j)
    (hji : pathWeight a t j ≤ pathWeight a t i) :
    let w := pathWeight a t
    let c : Fin n → ℝ := fun k ↦ √(w k)
    ((3 / 4 : ℝ) * (p * (p - 1) * (p - 2) * (p - 3) / 256) * (3 : ℝ) ^ (p - 4)) * (w i - w j) ≤
      𝔼 ε : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
        pairKernel p |∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε m : ℝ) * c m.1| (c i) (c j) := by
  intro w c
  have hw_pos (k : Fin n) : 0 < w k := pathWeight_pos a ht0 ht1.le k
  have hw_sum : ∑ k : Fin n, w k = 1 := pathWeight_sum ha t
  set u := c i; set v := c j
  have hv : 0 < v := sqrt_pos.2 (hw_pos j)
  have hvu : v ≤ u := sqrt_le_sqrt hji
  have hu : 0 < u := hv.trans_le hvu
  have hu1 : u ≤ 1 := by
    have hwi1 : w i ≤ 1 := by
      have := single_le_sum (f := w) (fun k _ ↦ (hw_pos k).le) (mem_univ i); linarith
    exact (sqrt_le_sqrt hwi1).trans (by rw [sqrt_one])
  have hu2v2 : u ^ 2 - v ^ 2 = w i - w j := by
    dsimp [u, v, c]; rw [sq_sqrt (hw_pos i).le, sq_sqrt (hw_pos j).le]
  have hpt (R : ℝ) (hR : 0 ≤ R) :
      (p * (p - 1) * (p - 2) * (p - 3) / 256) * (w i - w j) * (R + 1) ^ (p - 4) ≤
        pairKernel p R u v := by
    have hsub := pairKernel_ge_const_mul_sub (R := R) (a' := u / 4) (b' := u / 2)
      (M := (R + 1) ^ (p - 4)) hp3 hv hvu (by linarith) (by linarith) le_rfl
      (fun y hy ↦ by
        rw [abs_of_pos (by linarith [hy.1])]
        exact rpow_le_rpow_of_nonpos (by linarith [hy.1]) (by linarith [hy.2, hu1]) (by linarith))
      (rpow_nonneg (by linarith) _)
    refine (le_of_eq ?_).trans hsub
    rw [hu2v2]; field_simp [hu.ne']; ring
  set X : ({m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ) → ℝ :=
    fun ε ↦ ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε m : ℝ) * c m.1
  have hvarX : (𝔼 ε, X ε ^ 2) ≤ 1 := by
    have h1 : (𝔼 ε, X ε ^ 2) = ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, w m.1 := by
      simpa [X, Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul, c,
        sq_sqrt (hw_pos _).le] using
        expect_norm_sum_units_smul_sq ℝ (fun m : {m : Fin n // m ≠ i ∧ m ≠ j} ↦ c m.1)
    rw [h1, sum_rem_eq w hij, hw_sum]; linarith [hw_pos i, hw_pos j]
  have hmarkov : (3 / 4 : ℝ) ≤ 𝔼 ε, if |X ε| ≤ 2 then (1 : ℝ) else 0 := by
    have hpt_m (ε : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ) :
        1 - X ε ^ 2 / 4 ≤ if |X ε| ≤ 2 then (1 : ℝ) else 0 := by
      split_ifs with h
      · have : 0 ≤ X ε ^ 2 / 4 := by positivity
        linarith
      · have : 4 < X ε ^ 2 := by nlinarith [not_le.1 h, sq_abs (X ε)]
        linarith
    have hle := expect_le_expect fun ε (_ : ε ∈ univ) ↦ hpt_m ε
    rw [expect_sub_distrib, expect_const univ_nonempty, ← expect_div] at hle; linarith
  have hconst_nn : 0 ≤ (p * (p - 1) * (p - 2) * (p - 3) / 256) * (w i - w j) :=
    mul_nonneg (div_nonneg (four_factor_pos hp3).le (by norm_num)) (sub_nonneg.2 hji)
  rw [show ((3 / 4 : ℝ) * (p * (p - 1) * (p - 2) * (p - 3) / 256) * (3 : ℝ) ^ (p - 4)) *
      (w i - w j) =
    ((p * (p - 1) * (p - 2) * (p - 3) / 256) * (w i - w j) * (3 : ℝ) ^ (p - 4)) * (3 / 4) by ring]
  exact mul_prob_le_expect_of_le (fun _ ↦ pairKernel_nonneg hp3.le hv hvu)
    (mul_nonneg hconst_nn (by positivity))
    (fun ε hle ↦ (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
      hconst_nn).trans (hpt |X ε| (abs_nonneg _))) hmarkov

private lemma expect_abs_rpow_ge_of_sum_sq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq0 : 0 < q) {c' : ι → ℝ} (hvar_ge : (1 / 4 : ℝ) ≤ ∑ m, c' m ^ 2) :
    (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ q ≤ 𝔼 ε : ι → ℤˣ, |∑ m, (ε m : ℝ) * c' m| ^ q := by
  set X : (ι → ℤˣ) → ℝ := fun ε ↦ ∑ m, (ε m : ℝ) * c' m
  set σ2 := ∑ m, c' m ^ 2
  have hS2 : (𝔼 ε, |X ε| ^ 2) = σ2 := by
    simpa [X, σ2, Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul] using
      expect_norm_sum_units_smul_sq ℝ c'
  have hR2 : rademacherMomentKhintchine 2 c' = √σ2 := by
    rw [rademacherMoment_two_eq_rademacherSecondMoment, rademacherSecondMoment_def,
      expect_norm_sum_units_smul_sq ℝ c']
    simp [σ2, Real.norm_eq_abs, sq_abs]
  by_cases hq2 : 2 ≤ q
  · have hσ_ge : (1 / 2 : ℝ) ≤ √σ2 := sqrt_one_div_four.symm.trans_le (sqrt_le_sqrt hvar_ge)
    have h1 := rpow_le_rpow (by norm_num)
      (hσ_ge.trans (hR2 ▸ rademacherMoment_mono zero_lt_two hq2 c')) hq0.le
    rw [rademacherMoment_rpow_eq_expect_abs hq0] at h1
    have : 0 ≤ (1 / 2 : ℝ) ^ q := by positivity
    linarith
  · have hq2' : q < 2 := not_le.1 hq2
    set θ : ℝ := 2 / (4 - q)
    have hθ0 : 0 < θ := div_pos (by norm_num) (by linarith)
    have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one (by linarith)]; linarith
    have hpq : θ⁻¹.HolderConjugate (1 - θ)⁻¹ :=
      { inv_add_inv_eq_inv := by simp only [inv_inv, inv_one]; ring
        left_pos := inv_pos.2 hθ0, right_pos := inv_pos.2 (sub_pos.2 hθ1) }
    have hmul (ε : ι → ℤˣ) : |X ε| ^ 2 = (|X ε| ^ q) ^ θ * (|X ε| ^ (4 : ℝ)) ^ (1 - θ) := by
      have hexp : q * θ + 4 * (1 - θ) = 2 := by
        dsimp [θ]; field_simp [show 4 - q ≠ 0 by linarith]; ring
      rw [← rpow_mul (abs_nonneg _), ← rpow_mul (abs_nonneg _),
        ← rpow_add' (abs_nonneg _) (by rw [hexp]; norm_num), hexp, rpow_two]
    have hhold := holder_expect (fun ε ↦ (|X ε| ^ q) ^ θ) (fun ε ↦ (|X ε| ^ (4 : ℝ)) ^ (1 - θ))
      (fun _ ↦ rpow_nonneg (rpow_nonneg (abs_nonneg _) _) _)
      (fun _ ↦ rpow_nonneg (rpow_nonneg (abs_nonneg _) _) _) hpq
    have hf : ∀ ε, ((|X ε| ^ q) ^ θ) ^ θ⁻¹ = |X ε| ^ q := fun ε ↦ by
      rw [← rpow_mul (rpow_nonneg (abs_nonneg _) _), mul_inv_cancel₀ hθ0.ne', rpow_one]
    have hg : ∀ ε, ((|X ε| ^ (4 : ℝ)) ^ (1 - θ)) ^ (1 - θ)⁻¹ = X ε ^ 4 := fun ε ↦ by
      rw [← rpow_mul (rpow_nonneg (abs_nonneg _) _), mul_inv_cancel₀ (sub_pos.2 hθ1).ne',
        rpow_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast,
        show |X ε| ^ 4 = (|X ε| ^ 2) ^ 2 by ring, sq_abs]; ring
    simp_rw [← hmul, hf, hg, inv_inv] at hhold
    have h4 : (𝔼 ε, X ε ^ 4) ≤ 3 * σ2 ^ 2 := by
      have := expect_sum_units_smul_pow_four c'
      have : 0 ≤ ∑ m, c' m ^ 4 := sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hσ2_pos : 0 < σ2 := by linarith
    have hhold2 : σ2 ≤ (𝔼 ε, |X ε| ^ q) ^ θ * (3 * σ2 ^ 2) ^ (1 - θ) := by
      rw [hS2] at hhold
      exact hhold.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (expect_nonneg fun _ _ ↦ by positivity) h4 (sub_nonneg.2 hθ1.le))
        (rpow_nonneg (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) _))
    have hpow_inv := rpow_le_rpow hσ2_pos.le hhold2 (inv_nonneg.2 hθ0.le)
    rw [mul_rpow (rpow_nonneg (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) _)
        (rpow_nonneg (by positivity) _),
      ← rpow_mul (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _),
      mul_inv_cancel₀ hθ0.ne', rpow_one, ← rpow_mul (by positivity),
      mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg σ2),
      show (1 - θ) * θ⁻¹ = (2 - q) / 2 by
        dsimp [θ]; field_simp [show 4 - q ≠ 0 by linarith]; ring,
      ← rpow_natCast σ2 2, ← rpow_mul hσ2_pos.le] at hpow_inv
    have h3le : (3 : ℝ) ^ ((2 - q) / 2) ≤ 3 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (rpow_one 3)
    have hmul_cancel : σ2 ^ (q / 2) ≤ 3 * 𝔼 ε, |X ε| ^ q := by
      refine le_of_mul_le_mul_left ?_ (rpow_pos_of_pos hσ2_pos (2 - q))
      have hpow_σ : σ2 ^ (2 - q) * σ2 ^ (q / 2) = σ2 ^ θ⁻¹ := by
        rw [← rpow_add hσ2_pos]; congr 1; dsimp [θ]; field_simp; ring
      rw [hpow_σ]
      calc σ2 ^ θ⁻¹ ≤ (𝔼 ε, |X ε| ^ q) * ((3 : ℝ) ^ ((2 - q) / 2) * σ2 ^ (2 - q)) := by
            have h2eq : σ2 ^ (2 * ((2 - q) / 2)) = σ2 ^ (2 - q) := by congr 1; ring
            simpa [h2eq] using hpow_inv
        _ ≤ (𝔼 ε, |X ε| ^ q) * (3 * σ2 ^ (2 - q)) := by
            have hexp_nn : 0 ≤ 𝔼 ε, |X ε| ^ q :=
              expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _
            gcongr
        _ = σ2 ^ (2 - q) * (3 * 𝔼 ε, |X ε| ^ q) := by ring
    have hhalf : (1 / 2 : ℝ) ^ q ≤ σ2 ^ (q / 2) := by
      rw [show (1 / 2 : ℝ) ^ q = ((1 / 4 : ℝ)) ^ (q / 2) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num,
          ← rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; ring]
      exact rpow_le_rpow (by norm_num) hvar_ge (by positivity)
    linarith

private lemma pairwise_lower_bound_of_four_lt {n : ℕ} [NeZero n] {p : ℝ}
    (hp4 : 4 < p) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    {t : ℝ} (ht0 : 3 / 4 < t) (ht1 : t < 1) {i j : Fin n} (hij : i ≠ j)
    (hji : pathWeight a t j ≤ pathWeight a t i) :
    let w := pathWeight a t
    let c : Fin n → ℝ := fun k ↦ √(w k)
    ((p * (p - 1) * (p - 2) * (p - 3) / 768) * (1 / 8 : ℝ) ^ (p - 4)) * (w i - w j) ≤
      𝔼 ε : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
        pairKernel p |∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε m : ℝ) * c m.1| (c i) (c j) := by
  intro w c
  have hp3 : 3 < p := by linarith
  have hw_pos (k : Fin n) : 0 < w k := pathWeight_pos a (by linarith) ht1.le k
  have hw_sum : ∑ k : Fin n, w k = 1 := pathWeight_sum ha t
  set u := c i; set v := c j
  have hv : 0 < v := sqrt_pos.2 (hw_pos j)
  have hvu : v ≤ u := sqrt_le_sqrt hji
  have hu : 0 < u := hv.trans_le hvu
  have hu2v2 : u ^ 2 - v ^ 2 = w i - w j := by
    dsimp [u, v, c]; rw [sq_sqrt (hw_pos i).le, sq_sqrt (hw_pos j).le]
  have hn2 : 2 ≤ n := by
    by_contra hlt; have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1; exact hij (Subsingleton.elim i j)
  by_cases hn_eq2 : n = 2
  · have hu_ge : (1 / 2 : ℝ) ≤ u := by
      have hsum2 : w i + w j = 1 := by
        have hpair_set : ({i, j} : Finset (Fin n)) = univ :=
          eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hij, card_fin]; omega)
        rw [← hw_sum, ← hpair_set, sum_pair hij]
      exact sqrt_one_div_four.symm.trans_le (sqrt_le_sqrt (by linarith))
    have hpt0 (R : ℝ) (hR : 0 ≤ R) :
        (p * (p - 1) * (p - 2) * (p - 3) / 768) * (1 / 8 : ℝ) ^ (p - 4) * (w i - w j) ≤
          pairKernel p R u v := by
      have hsub := pairKernel_ge_const_mul_sub (R := R) (a' := u / 4) (b' := u / 2)
        (M := (1 / 8 : ℝ) ^ (p - 4)) hp3 hv hvu (by linarith) (by linarith) le_rfl
        (fun y hy ↦ by
          rw [abs_of_nonneg (by linarith [hy.1])]
          exact rpow_le_rpow (by norm_num) (by linarith [hy.1, hu_ge]) (by linarith))
        (by positivity)
      have heq : (p * (p - 1) * (p - 2) * (p - 3) / 12) *
            (((3 / 16 : ℝ) * (u ^ 2 - v ^ 2) / u * (1 / 8 : ℝ) ^ (p - 4)) * (u / 2 - u / 4)) =
          (p * (p - 1) * (p - 2) * (p - 3) / 256) * (1 / 8 : ℝ) ^ (p - 4) * (w i - w j) := by
        rw [hu2v2]; field_simp [hu.ne']; ring
      rw [heq] at hsub
      have hnn : 0 ≤ p * (p - 1) * (p - 2) * (p - 3) * (1 / 8 : ℝ) ^ (p - 4) * (w i - w j) :=
        mul_nonneg (mul_nonneg (four_factor_pos hp3).le (by positivity)) (sub_nonneg.2 hji)
      linarith
    have hle := expect_le_expect
      (s := (univ : Finset ({m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ)))
      fun ε _ ↦ hpt0 |∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε m : ℝ) * c m.1| (abs_nonneg _)
    rwa [expect_const univ_nonempty] at hle
  · have hn3 : 3 ≤ n := by omega
    have hpt (R : ℝ) (hR : 0 ≤ R) :
        (p * (p - 1) * (p - 2) * (p - 3) / 128) * (w i - w j) * R ^ (p - 4) ≤
          pairKernel p R u v := by
      have hsub := pairKernel_ge_const_mul_sub (R := R) (a' := 0) (b' := u / 2)
        (M := R ^ (p - 4)) hp3 hv hvu le_rfl (by linarith) le_rfl
        (fun y hy ↦ by
          rw [abs_of_nonneg (by linarith [hy.1])]
          exact rpow_le_rpow hR (by linarith [hy.1]) (by linarith))
        (rpow_nonneg hR _)
      refine (le_of_eq ?_).trans hsub
      rw [hu2v2]; field_simp [hu.ne']; ring
    set c' : {m : Fin n // m ≠ i ∧ m ≠ j} → ℝ := fun m ↦ c m.1
    set X : ({m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ) → ℝ := fun ε ↦ ∑ m, (ε m : ℝ) * c' m
    have hvar_ge : (1 / 4 : ℝ) ≤ ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, c' m ^ 2 := by
      have hsum_rem : ∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, c' m ^ 2 = 1 - w i - w j := by
        rw [sum_congr rfl fun m _ ↦ sq_sqrt (hw_pos m.1).le, sum_rem_eq w hij, hw_sum]
      have haij : a i ^ 2 + a j ^ 2 ≤ 1 := by
        have hsub := sum_le_sum_of_subset_of_nonneg (f := fun k : Fin n ↦ a k ^ 2)
          (subset_univ ({i, j} : Finset (Fin n))) fun _ _ _ ↦ sq_nonneg _
        rwa [sum_pair hij, ha] at hsub
      have htn : t / (n : ℝ) ≤ t / 3 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by exact_mod_cast hn3)
      rw [hsum_rem]; dsimp [w, pathWeight]; nlinarith
    have hmom : (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (p - 4) ≤ 𝔼 ε, |X ε| ^ (p - 4) :=
      expect_abs_rpow_ge_of_sum_sq_ge (sub_pos.2 hp4) hvar_ge
    have hconst_nn : 0 ≤ (p * (p - 1) * (p - 2) * (p - 3) / 128) * (w i - w j) :=
      mul_nonneg (div_nonneg (four_factor_pos hp3).le (by norm_num)) (sub_nonneg.2 hji)
    have h8le2 : (1 / 8 : ℝ) ^ (p - 4) ≤ (1 / 2 : ℝ) ^ (p - 4) :=
      rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
    calc ((p * (p - 1) * (p - 2) * (p - 3) / 768) * (1 / 8 : ℝ) ^ (p - 4)) * (w i - w j)
        ≤ ((p * (p - 1) * (p - 2) * (p - 3) / 128) * (w i - w j)) *
            ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (p - 4)) := by
          have : 0 ≤ (1 / 2 : ℝ) ^ (p - 4) := by positivity
          nlinarith
      _ ≤ ((p * (p - 1) * (p - 2) * (p - 3) / 128) * (w i - w j)) * (𝔼 ε, |X ε| ^ (p - 4)) :=
          mul_le_mul_of_nonneg_left hmom hconst_nn
      _ = 𝔼 ε, (p * (p - 1) * (p - 2) * (p - 3) / 128) * (w i - w j) * |X ε| ^ (p - 4) := by
          rw [mul_expect]
      _ ≤ 𝔼 ε, pairKernel p |X ε| u v := expect_le_expect fun ε _ ↦ hpt |X ε| (abs_nonneg _)

private lemma pairwise_lower_bound_three {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) {t : ℝ} (ht0 : 255 / 256 < t) (ht1 : t < 1)
    {i j : Fin n} (hij : i ≠ j) (hji : pathWeight a t j ≤ pathWeight a t i) :
    let w := pathWeight a t
    let c : Fin n → ℝ := fun k ↦ √(w k)
    ((2 : ℝ) ^ (-70 : ℤ)) * (w i - w j) ≤
      𝔼 ε : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
        pairKernel 3 |∑ m : {m : Fin n // m ≠ i ∧ m ≠ j}, (ε m : ℝ) * c m.1| (c i) (c j) := by
  intro w c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hw_lo (k : Fin n) : 255 / (256 * (n : ℝ)) ≤ w k := by
    dsimp [w, pathWeight]
    have h1 : 0 ≤ (1 - t) * a k ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 255 / (256 * (n : ℝ)) ≤ t / n := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    linarith
  have hw_pos (k : Fin n) : 0 < w k := lt_of_lt_of_le (by positivity) (hw_lo k)
  set u := c i; set v := c j
  have hv : 0 < v := sqrt_pos.2 (hw_pos j)
  have hvu : v ≤ u := sqrt_le_sqrt hji
  have hu : 0 < u := hv.trans_le hvu
  have hu2v2 : u ^ 2 - v ^ 2 = w i - w j := by
    dsimp [u, v, c]; rw [sq_sqrt (hw_pos i).le, sq_sqrt (hw_pos j).le]
  set Rem := {m : Fin n // m ≠ i ∧ m ≠ j}
  set X : (Rem → ℤˣ) → ℝ := fun ε ↦ ∑ m : Rem, (ε m : ℝ) * c m.1
  rw [expect_congr rfl fun ε _ ↦ pairKernel_three_eq_h3Kernel hv hvu (abs_nonneg _)]
  by_cases hn_lt64 : n < 64
  · have hu1 : u ≤ 1 := by
      have hw_sum : ∑ k : Fin n, w k = 1 := pathWeight_sum ha t
      have hwi1 : w i ≤ 1 := by
        have := single_le_sum (f := w) (fun k _ ↦ (hw_pos k).le) (mem_univ i); linarith
      exact (sqrt_le_sqrt hwi1).trans (by rw [sqrt_one])
    have hcm_le (m : Rem) : c m.1 ≤ u + v / 2 := by
      have hwm : w m.1 ≤ 1 / 256 + 1 / (n : ℝ) := by
        have ham : a m.1 ^ 2 ≤ 1 := by
          have := single_le_sum (f := fun k ↦ a k ^ 2) (fun k _ ↦ sq_nonneg (a k)) (mem_univ m.1)
          linarith
        dsimp [w, pathWeight]
        have h1 : (1 - t) * a m.1 ^ 2 ≤ 1 / 256 := by nlinarith [sq_nonneg (a m.1)]
        have h2 : t / (n : ℝ) ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right ht1.le hn_pos.le
        linarith
      have hlow : (3 / 2 : ℝ) * √(255 / (256 * (n : ℝ))) ≤ u + v / 2 := by
        have := sqrt_le_sqrt (hw_lo i); have := sqrt_le_sqrt (hw_lo j); linarith
      have hcmp : √(1 / 256 + 1 / (n : ℝ)) ≤ (3 / 2 : ℝ) * √(255 / (256 * (n : ℝ))) := by
        have hsq : 1 / 256 + 1 / (n : ℝ) ≤ (9 / 4) * (255 / (256 * (n : ℝ))) := by
          have hn64 : (n : ℝ) ≤ 64 := by exact_mod_cast hn_lt64.le
          rw [show 1 / 256 + 1 / (n : ℝ) = ((n : ℝ) + 256) / (256 * n) by
            field_simp [hn_pos.ne'],
            show (9 / 4 : ℝ) * (255 / (256 * (n : ℝ))) = (9 * 255 / 4) / (256 * n) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        calc √(1 / 256 + 1 / (n : ℝ)) ≤ √((9 / 4) * (255 / (256 * (n : ℝ)))) := sqrt_le_sqrt hsq
          _ = (3 / 2) * √(255 / (256 * (n : ℝ))) := by
              rw [sqrt_mul (by norm_num), show √(9 / 4 : ℝ) = 3 / 2 by
                rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
      exact (sqrt_le_sqrt hwm).trans (hcmp.trans hlow)
    obtain ⟨ε₀, hε₀⟩ := exists_units_abs_sum_le_max (fun m : Rem ↦ c m.1) (by linarith)
      (fun _ ↦ sqrt_nonneg _) hcm_le
    have hcard_sgn : (Fintype.card (Rem → ℤˣ) : ℝ) ≤ (2 : ℝ) ^ (62 : ℕ) := by
      let eRem : Rem ≃ {x // x ∈ (univ.erase i).erase j} :=
        { toFun := fun m ↦ ⟨m.1, mem_erase.2 ⟨m.2.2, mem_erase.2 ⟨m.2.1, mem_univ m.1⟩⟩⟩
          invFun := fun x ↦ ⟨x.1, (mem_erase.1 (mem_erase.1 x.2).2).1, (mem_erase.1 x.2).1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hcard_rem : Fintype.card Rem = n - 2 := by
        rw [Fintype.card_congr eRem, Fintype.card_coe,
          card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩),
          card_erase_of_mem (mem_univ i), card_fin]; omega
      have h2 : Fintype.card ℤˣ = 2 := by rw [Fintype.card, univ_units_int, card_pair (by decide)]
      rw [Fintype.card_fun, h2, hcard_rem]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : n - 2 ≤ 62)
    have hsingle : ((2 : ℝ) ^ (62 : ℕ))⁻¹ * h3Kernel |X ε₀| u v ≤
        𝔼 ε : Rem → ℤˣ, h3Kernel |X ε| u v := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ (Nat.cast_pos.2 Fintype.card_pos) hcard_sgn)
        (single_le_sum (fun _ _ ↦ h3Kernel_nonneg hv hvu (abs_nonneg _)) (mem_univ ε₀))
        (h3Kernel_nonneg hv hvu (abs_nonneg _)) (by positivity)
    have hval : (3 / 320 : ℝ) * (w i - w j) ≤ h3Kernel |X ε₀| u v := by
      have hv_ge : (1 / 10 : ℝ) ≤ v := by
        have hn64 : (n : ℝ) ≤ 64 := by exact_mod_cast hn_lt64.le
        have hlo : (1 / 100 : ℝ) ≤ w j :=
          (by norm_num : (1 / 100 : ℝ) ≤ 255 / (256 * 64)).trans <|
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)).trans (hw_lo j)
        exact (show (1 / 10 : ℝ) = √(1 / 100) by
          rw [eq_comm, sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num).trans_le
          (sqrt_le_sqrt hlo)
      have hfrac : (1 / 20 : ℝ) * (u ^ 2 - v ^ 2) ≤ (u - v) * v / u := by
        rw [le_div_iff₀ hu, show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring]
        nlinarith [sub_nonneg.2 hvu]
      rw [hu2v2] at hfrac
      have h3ge := h3Kernel_ge_u_add_half_v hv hvu (abs_nonneg _) (show |X ε₀| ≤ u + v / 2 from hε₀)
      calc (3 / 320 : ℝ) * (w i - w j)
          = (3 / 16 : ℝ) * ((1 / 20 : ℝ) * (w i - w j)) := by ring
        _ ≤ (3 / 16 : ℝ) * ((u - v) * v / u) := by gcongr
        _ = (3 / 16 : ℝ) * (u - v) * v / u := by ring
        _ ≤ h3Kernel |X ε₀| u v := h3ge
    calc (2 : ℝ) ^ (-70 : ℤ) * (w i - w j)
        ≤ (((2 : ℝ) ^ (62 : ℕ))⁻¹ * (3 / 320 : ℝ)) * (w i - w j) :=
          mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.2 hji)
      _ = ((2 : ℝ) ^ (62 : ℕ))⁻¹ * ((3 / 320 : ℝ) * (w i - w j)) := by ring
      _ ≤ ((2 : ℝ) ^ (62 : ℕ))⁻¹ * h3Kernel |X ε₀| u v :=
          mul_le_mul_of_nonneg_left hval (by positivity)
      _ ≤ 𝔼 ε : Rem → ℤˣ, h3Kernel |X ε| u v := hsingle
  · have hprob := rademacher_near_diagonal_small_ball (not_lt.1 hn_lt64) a ha ht0 ht1 hij
    set Rstar : ℝ := if u ≤ 3 / √(n : ℝ) then u + v / 2 else (u + v) / 2
    have hfin : (1 / (64 * 200 * 200) : ℝ) * (w i - w j) ≤
        𝔼 ε : Rem → ℤˣ, h3Kernel |X ε| u v := by
      by_cases hu3 : u ≤ 3 / √(n : ℝ)
      · have h3_lb (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ Rstar) :
            (1 / 200 : ℝ) * √(n : ℝ) * (w i - w j) ≤ h3Kernel r u v := by
          have hr' : r ≤ u + v / 2 := by simpa [Rstar, hu3] using hr
          have hv_lb : (1 / 2 : ℝ) / √(n : ℝ) ≤ v := by
            have h1 : (1 / 4 : ℝ) / n ≤ w j := by
              calc (1 / 4 : ℝ) / n ≤ (255 / 256 : ℝ) / n :=
                    div_le_div_of_nonneg_right (by norm_num) hn_pos.le
                _ = 255 / (256 * (n : ℝ)) := by ring
                _ ≤ w j := hw_lo j
            exact (by rw [sqrt_div (by norm_num), sqrt_one_div_four] :
              (1 / 2 : ℝ) / √(n : ℝ) = √((1 / 4 : ℝ) / n)).trans_le (sqrt_le_sqrt h1)
          have hfrac : (1 / 200 : ℝ) * √(n : ℝ) * (u ^ 2 - v ^ 2) ≤
              (3 / 16 : ℝ) * (u - v) * v / u := by
            rw [le_div_iff₀ hu, show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring]
            have hsqn : 0 < √(n : ℝ) := sqrt_pos.2 hn_pos
            have huv_sum : u + v ≤ 6 / √(n : ℝ) := by
              calc u + v ≤ u + u := by linarith
                _ ≤ 3 / √(n : ℝ) + 3 / √(n : ℝ) := by linarith
                _ = 6 / √(n : ℝ) := by ring
            have huv : u * (u + v) ≤ 18 / (n : ℝ) := by
              calc u * (u + v) ≤ (3 / √(n : ℝ)) * (6 / √(n : ℝ)) :=
                    mul_le_mul hu3 huv_sum (by linarith) (by positivity)
                _ = 18 / (√(n : ℝ) ^ 2) := by ring
                _ = 18 / (n : ℝ) := by rw [sq_sqrt hn_pos.le]
            have hcoef : (1 / 200 : ℝ) * √(n : ℝ) * (u * (u + v)) ≤ (3 / 16 : ℝ) * v := by
              calc (1 / 200 : ℝ) * √(n : ℝ) * (u * (u + v))
                  ≤ (1 / 200 : ℝ) * √(n : ℝ) * (18 / (n : ℝ)) := by gcongr
                _ = (18 / 200 : ℝ) / √(n : ℝ) := by
                    rw [eq_div_iff hsqn.ne']
                    calc (1 / 200 : ℝ) * √(n : ℝ) * (18 / (n : ℝ)) * √(n : ℝ)
                        = (18 / 200 : ℝ) * (√(n : ℝ) ^ 2 / (n : ℝ)) := by ring
                      _ = (18 / 200 : ℝ) * ((n : ℝ) / (n : ℝ)) := by rw [sq_sqrt hn_pos.le]
                      _ = 18 / 200 := by field_simp [hn_pos.ne']
                _ ≤ (3 / 32 : ℝ) / √(n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hsqn.le
                _ = (3 / 16 : ℝ) * ((1 / 2 : ℝ) / √(n : ℝ)) := by ring
                _ ≤ (3 / 16 : ℝ) * v := by gcongr
            nlinarith [sub_nonneg.2 hvu]
          rw [hu2v2] at hfrac; exact hfrac.trans (h3Kernel_ge_u_add_half_v hv hvu hr0 hr')
        have hprob' : ((2 : ℝ) ^ (6 : ℕ))⁻¹ * ((1 / 200 : ℝ) * (1 / √(n : ℝ))) ≤
            𝔼 ε : Rem → ℤˣ, if |X ε| ≤ Rstar then (1 : ℝ) else 0 := by
          have hp0 : ((2 : ℝ) ^ (6 : ℕ))⁻¹ *
              ((1 / 200 : ℝ) * if u ≤ 3 / √(n : ℝ) then 1 / √(n : ℝ) else u / 2) ≤
              𝔼 ε : Rem → ℤˣ, if |X ε| ≤ Rstar then (1 : ℝ) else 0 := hprob
          rwa [ite_eq_left hu3] at hp0
        rw [show (1 / (64 * 200 * 200) : ℝ) * (w i - w j) =
          ((1 / 200 : ℝ) * √(n : ℝ) * (w i - w j)) *
            (((2 : ℝ) ^ (6 : ℕ))⁻¹ * ((1 / 200 : ℝ) * (1 / √(n : ℝ)))) by
          field_simp [(sqrt_pos.2 hn_pos).ne']; ring]
        exact mul_prob_le_expect_of_le (fun _ ↦ h3Kernel_nonneg hv hvu (abs_nonneg _))
          (mul_nonneg (by positivity) (sub_nonneg.2 hji)) (fun ε ↦ h3_lb |X ε| (abs_nonneg _))
          hprob'
      · have hprob' : ((2 : ℝ) ^ (6 : ℕ))⁻¹ * ((1 / 200 : ℝ) * (u / 2)) ≤
            𝔼 ε : Rem → ℤˣ, if |X ε| ≤ Rstar then (1 : ℝ) else 0 := by
          have hp0 : ((2 : ℝ) ^ (6 : ℕ))⁻¹ *
              ((1 / 200 : ℝ) * if u ≤ 3 / √(n : ℝ) then 1 / √(n : ℝ) else u / 2) ≤
              𝔼 ε : Rem → ℤˣ, if |X ε| ≤ Rstar then (1 : ℝ) else 0 := hprob
          rwa [ite_eq_right hu3] at hp0
        refine (le_trans ?_ (mul_prob_le_expect_of_le
          (fun _ ↦ h3Kernel_nonneg hv hvu (abs_nonneg _))
          (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hji)) hu.le)
          (fun ε hle ↦ hu2v2 ▸ h3Kernel_ge_half_sum hv hvu (abs_nonneg _)
            (by simpa [Rstar, hu3] using hle)) hprob'))
        rw [show ((3 / 16 : ℝ) * (w i - w j) / u) *
          (((2 : ℝ) ^ (6 : ℕ))⁻¹ * ((1 / 200 : ℝ) * (u / 2))) =
          (3 / (32 * 64 * 200) : ℝ) * (w i - w j) by field_simp [hu.ne']; ring]
        nlinarith [sub_nonneg.2 hji]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.2 hji)).trans hfin

/-- **Quantitative diagonal Rademacher stability for `p ≥ 3` (`p`-th moment form).**
For every `p ≥ 3`, there exists a universal constant `c > 0` depending only on `p` such that
for every `n ≥ 1` and every unit vector `a : Fin n → ℝ` (`∑ i, a i ^ 2 = 1`),
`c * ∑ i, (a i ^ 2 - 1 / n)^2 ≤ R_p(a_diag)^p - R_p(a)^p`. -/
theorem rademacher_diagonal_stability_pow {p : ℝ} (hp : 3 ≤ p) :
    ∃ c > 0, ∀ {n : ℕ} [NeZero n] (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 →
      c * ∑ i, (a i ^ 2 - (n : ℝ)⁻¹) ^ 2 ≤
        rademacherMomentKhintchine p (fun _ : Fin n ↦ √((n : ℝ)⁻¹)) ^ p -
          rademacherMomentKhintchine p a ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp3
  · have hK3 : (0 : ℝ) < (2 : ℝ) ^ (-70 : ℤ) := zpow_pos (by norm_num) _
    refine ⟨((2 : ℝ) ^ (-70 : ℤ) / 2) * (1 - 255 / 256) ^ 2, by positivity, fun {n} _ a ha ↦ ?_⟩
    exact rademacher_diag_from_pairwise (by norm_num) (by norm_num) (by norm_num) a ha
      fun t ht i j hij hji ↦ pairwise_lower_bound_three a ha ht.1 ht.2 hij hji
  · rcases lt_trichotomy p 4 with hp4 | rfl | hp4
    · set K := (3 / 4 : ℝ) * (p * (p - 1) * (p - 2) * (p - 3) / 256) * (3 : ℝ) ^ (p - 4)
      have hK : 0 < K := mul_pos
        (mul_pos (by norm_num) (div_pos (four_factor_pos hp3) (by norm_num))) (by positivity)
      refine ⟨(K / 2) * (1 - 0) ^ 2, by positivity, fun {n} _ a ha ↦ ?_⟩
      exact rademacher_diag_from_pairwise hp3.le le_rfl zero_lt_one a ha
        fun t ht i j hij hji ↦
          pairwise_lower_bound_of_three_lt_lt_four hp3 hp4 a ha ht.1 ht.2 hij hji
    · refine ⟨2, by norm_num, fun {n} _ a ha ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
      rw [rademacherMoment_four_pow, rademacherMoment_four_pow, ha]
      have hd2 : ∑ _i : Fin n, (√((n : ℝ)⁻¹)) ^ 2 = 1 := by
        simp [hn_pos.ne']
      have hd4 : ∑ _i : Fin n, (√((n : ℝ)⁻¹)) ^ 4 = (n : ℝ)⁻¹ := by
        have h4eq : (√((n : ℝ)⁻¹)) ^ 4 = ((n : ℝ)⁻¹) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt (inv_nonneg.2 hn_pos.le)]
        rw [sum_const, card_fin, nsmul_eq_mul, h4eq]; field_simp [hn_pos.ne']
      have hvar : ∑ i : Fin n, (a i ^ 2 - (n : ℝ)⁻¹) ^ 2 = (∑ i, a i ^ 4) - (n : ℝ)⁻¹ := by
        simpa [← pow_mul] using sum_sub_inv_sq_of_sum_eq_one ha
      rw [hd2, hd4, hvar]; ring_nf; exact le_rfl
    · set K := (p * (p - 1) * (p - 2) * (p - 3) / 768) * (1 / 8 : ℝ) ^ (p - 4)
      have hK : 0 < K :=
        mul_pos (div_pos (four_factor_pos hp3) (by norm_num)) (by positivity)
      refine ⟨(K / 2) * (1 - 3 / 4) ^ 2, by positivity, fun {n} _ a ha ↦ ?_⟩
      exact rademacher_diag_from_pairwise hp3.le (by norm_num) (by norm_num) a ha
        fun t ht i j hij hji ↦ pairwise_lower_bound_of_four_lt hp4 a ha ht.1 ht.2 hij hji

/-- **Quantitative diagonal Rademacher stability for `p ≥ 3` (ratio form).**
For every `p ≥ 3`, there exists a universal constant `c > 0` depending only on `p` such that
for every `n ≥ 1` and every unit vector `a : Fin n → ℝ` (`∑ i, a i ^ 2 = 1`),
`R_p(a) / R_p(a_diag) ≤ 1 - c * ∑ i, (a i ^ 2 - 1 / n)^2`. -/
theorem rademacher_diagonal_stability_ratio {p : ℝ} (hp : 3 ≤ p) :
    ∃ c > 0, ∀ {n : ℕ} [NeZero n] (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 →
      rademacherMomentKhintchine p a / rademacherMomentKhintchine p (fun _ : Fin n ↦ √((n : ℝ)⁻¹)) ≤
        1 - c * ∑ i, (a i ^ 2 - (n : ℝ)⁻¹) ^ 2 := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c0, hc0, hpow⟩ := rademacher_diagonal_stability_pow hp
  set m : ℕ := Nat.ceil (p / 2)
  have hm_ge : p ≤ 2 * (m : ℝ) := by have := Nat.le_ceil (p / 2); linarith
  have hm_pos : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  set M : ℝ := oddDoubleFactorial m ^ (p / (2 * (m : ℝ)))
  have hM_pos : 0 < M := rpow_pos_of_pos (oddDoubleFactorial_pos m) _
  refine ⟨c0 / (p * M), by positivity, fun {n} _ a ha ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set d : Fin n → ℝ := fun _ ↦ √((n : ℝ)⁻¹)
  have hd_unit : ∑ i : Fin n, d i ^ 2 = 1 := by
    simp [d, hn_pos.ne']
  have hRd_ge1 : 1 ≤ rademacherMomentKhintchine p d :=
    (rademacherMoment_two_eq_one hd_unit).symm.trans_le
      (rademacherMoment_mono zero_lt_two (by linarith) d)
  have hRd_pos : 0 < rademacherMomentKhintchine p d := lt_of_lt_of_le zero_lt_one hRd_ge1
  have hRd_le : rademacherMomentKhintchine p d ^ p ≤ M := by
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hkh := expect_abs_sum_units_smul_pow_two_mul_le m d
    have hnorm : ‖WithLp.toLp 2 d‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 d‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]; exact hd_unit
      nlinarith [norm_nonneg (WithLp.toLp 2 d)]
    rw [hnorm, one_pow, mul_one] at hkh
    have hR2m :
        rademacherMomentKhintchine (2 * (m : ℝ)) d ^ (2 * (m : ℝ)) ≤ oddDoubleFactorial m := by
      rw [rademacherMoment_rpow_khintchine h2m_pos.ne']
      have hcast : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
      have heq : (𝔼 ε : Fin n → ℤˣ, ‖∑ i, ε i • d i‖ ^ (2 * (m : ℝ))) =
          𝔼 ε : Fin n → ℤˣ, |∑ i, ε i • d i| ^ (2 * m) := by
        refine expect_congr rfl fun ε _ ↦ ?_
        rw [hcast, rpow_natCast, Real.norm_eq_abs]
      rw [heq]; exact hkh
    have hR2m_le :
        rademacherMomentKhintchine (2 * (m : ℝ)) d ≤ oddDoubleFactorial m ^ (2 * (m : ℝ))⁻¹ := by
      refine (rpow_le_rpow_iff (rademacherMoment_nonneg_khintchine _ d)
        (rpow_nonneg (oddDoubleFactorial_pos m).le _) h2m_pos).1 ?_
      rw [← rpow_mul (oddDoubleFactorial_pos m).le, inv_mul_cancel₀ h2m_pos.ne', rpow_one]
      exact hR2m
    calc rademacherMomentKhintchine p d ^ p ≤ (oddDoubleFactorial m ^ (2 * (m : ℝ))⁻¹) ^ p :=
          rpow_le_rpow (rademacherMoment_nonneg_khintchine p d)
            ((rademacherMoment_mono hp0 hm_ge d).trans hR2m_le) hp0.le
      _ = M := by rw [← rpow_mul (oddDoubleFactorial_pos m).le, inv_mul_eq_div]
  have hgap := hpow a ha
  set V := ∑ i : Fin n, (a i ^ 2 - (n : ℝ)⁻¹) ^ 2
  have hV_nn : 0 ≤ V := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hRa_nn : 0 ≤ rademacherMomentKhintchine p a := rademacherMoment_nonneg_khintchine p a
  set r := rademacherMomentKhintchine p a / rademacherMomentKhintchine p d
  have hr_nn : 0 ≤ r := div_nonneg hRa_nn hRd_pos.le
  have hratio_pow : r ^ p ≤ 1 - (c0 / M) * V := by
    dsimp [r]; rw [div_rpow hRa_nn hRd_pos.le, div_le_iff₀ (rpow_pos_of_pos hRd_pos p)]
    have h1 : (c0 / M) * V * rademacherMomentKhintchine p d ^ p ≤ c0 * V := by
      calc (c0 / M) * V * rademacherMomentKhintchine p d ^ p
          = (c0 * V) * (rademacherMomentKhintchine p d ^ p / M) := by ring
        _ ≤ (c0 * V) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM_pos).2 hRd_le) (by positivity)
        _ = c0 * V := mul_one _
    linarith
  have hr_le1 : r ≤ 1 := by
    have h1 : r ^ p ≤ 1 ^ p := by rw [one_rpow]; linarith [show 0 ≤ (c0 / M) * V by positivity]
    exact (rpow_le_rpow_iff hr_nn zero_le_one hp0).1 h1
  have hconc : r ≤ 1 - (1 - r ^ p) / p := by
    by_cases hr0 : r = 0
    · rw [hr0, zero_rpow hp0.ne']; linarith [(div_le_one hp0).2 (by linarith : (1 : ℝ) ≤ p)]
    · have h1 := rpow_le_one_sub_mul_of_mem_Ioc
        (rpow_pos_of_pos (lt_of_le_of_ne hr_nn (Ne.symm hr0)) p)
        (by rw [← one_rpow p]; exact rpow_le_rpow hr_nn hr_le1 hp0.le)
        (inv_pos.2 hp0) (inv_le_one_of_one_le₀ (by linarith))
      rw [← rpow_mul hr_nn, mul_inv_cancel₀ hp0.ne', rpow_one] at h1
      linarith [show p⁻¹ * (1 - r ^ p) = (1 - r ^ p) / p by rw [div_eq_inv_mul]]
  have hstep : (c0 / (p * M)) * V ≤ (1 - r ^ p) / p := by
    rw [show (c0 / (p * M)) * V = ((c0 / M) * V) / p by ring]
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  linarith

end TauCeti

end
