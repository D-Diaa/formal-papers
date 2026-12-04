module

public import PaperLib.Statistics.CoinBetting.BinaryInverse
public import PaperLib.Statistics.Sequential.InformationBound

/-!
# Tolstikhin–Seldin Multiplicative Quadratic Binary KL Bounds and Inverses

This module establishes the symmetric quadratic–binary-KL inequalities of Tolstikhin and Seldin
(2013, Lemma 1) on `unitInterval`, the resulting multiplicative-additive upper and lower inverse
bounds for `InformationTheory.binaryKL`, `InformationTheory.binaryKLUpperInv`, and
`InformationTheory.binaryKLLowerInv`, and endpoint-guarded versions for the real-valued
`InformationTheory.binaryKLDiv`.

Note on naming: `InformationTheory.sub_sqrt_le_binaryKLLowerInv` in
`PaperLib.Statistics.CoinBetting.BinaryInverse` already denotes the Pinsker lower inverse bound
`(p : ℝ) - Real.sqrt (C.toReal / 2) ≤ binaryKLLowerInv p C`; accordingly, the multiplicative
Tolstikhin–Seldin lower inverse bound is named
`InformationTheory.sub_sqrt_two_mul_le_binaryKLLowerInv`.

## Main declarations

* `InformationTheory.sq_sub_le_two_mul_mul_binaryKL`,
  `InformationTheory.sq_sub_le_two_mul_mul_binaryKL_left`,
  `InformationTheory.sq_sub_le_two_mul_mul_binaryKL_of_le`,
  `InformationTheory.sq_sub_le_two_mul_mul_binaryKL_left_of_le`,
  `InformationTheory.sq_sub_le_two_mul_one_sub_mul_binaryKL`,
  `InformationTheory.sq_sub_le_two_mul_one_sub_mul_binaryKL_left`,
  `InformationTheory.sq_sub_le_two_mul_one_sub_mul_binaryKL_of_le`,
  `InformationTheory.sq_sub_le_two_mul_one_sub_mul_binaryKL_left_of_le`:
  symmetric multiplicative quadratic–binary-KL inequalities on `unitInterval`.
* `InformationTheory.le_add_sqrt_add_two_mul_of_binaryKL_le`,
  `InformationTheory.le_add_sqrt_add_two_mul_of_binaryKL_symm_le`,
  `InformationTheory.sub_sqrt_le_of_binaryKL_le`,
  `InformationTheory.sub_sqrt_le_of_binaryKL_symm_le`,
  `InformationTheory.le_add_sqrt_one_sub_of_binaryKL_le`,
  `InformationTheory.le_add_sqrt_one_sub_of_binaryKL_symm_le`,
  `InformationTheory.sub_sqrt_sub_two_mul_le_of_binaryKL_le`,
  `InformationTheory.sub_sqrt_sub_two_mul_le_of_binaryKL_symm_le`:
  Tolstikhin–Seldin (2013) Lemma 1 upper and lower bounds for `binaryKL` sublevels.
* `InformationTheory.binaryKLUpperInv_le_add_sqrt_add_two_mul`,
  `InformationTheory.binaryKLUpperInv_le_add_sqrt_one_sub`,
  `InformationTheory.sub_sqrt_two_mul_le_binaryKLLowerInv`,
  `InformationTheory.sub_sqrt_sub_two_mul_le_binaryKLLowerInv`,
  `InformationTheory.binaryKLUpperInv_sub_binaryKLLowerInv_le_two_mul_sqrt_min`:
  Tolstikhin–Seldin upper, lower, and width bounds for `binaryKLUpperInv` and
  `binaryKLLowerInv` (plus `*_of_ne_top` forms for `C : ℝ≥0∞`).
* `InformationTheory.binaryKL_eq_ofReal_binaryKLDiv_of_mem_Icc`,
  `InformationTheory.binaryKLDiv_upper_le`, `InformationTheory.binaryKLDiv_lower_le`,
  `InformationTheory.binaryKLDiv_symm_upper_le`, `InformationTheory.binaryKLDiv_symm_lower_le`:
  guarded real `binaryKLDiv` variants respecting `Real.log (_ / 0) = 0`.
-/

public section

open Real Set
open scoped ENNReal unitInterval

namespace InformationTheory

/-! ### Calculus helpers for `binaryKLDiv` on `(0, 1)` -/

section CalculusHelpers

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [(hf x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx)

private lemma mul_log_div_eq_sub_aux {a b : ℝ} (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div ha hb]; ring

private lemma binaryKLDiv_eq_split_right {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    binaryKLDiv p q = (p * Real.log p + (1 - p) * Real.log (1 - p)) -
      p * Real.log q - (1 - p) * Real.log (1 - q) := by
  rw [binaryKLDiv_def, mul_log_div_eq_sub_aux hq0.ne',
    mul_log_div_eq_sub_aux (sub_pos.mpr hq1).ne']
  ring

private lemma hasDerivAt_binaryKLDiv_right (p : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (binaryKLDiv p) ((q - p) / (q * (1 - q))) q := by
  have hg := ((hasDerivAt_const q (p * Real.log p + (1 - p) * Real.log (1 - p))).fun_sub
    ((Real.hasDerivAt_log hq0.ne').const_mul p)).fun_sub
    (((Real.hasDerivAt_log (sub_pos.mpr hq1).ne').comp q
      ((hasDerivAt_id q).const_sub (1 : ℝ))).const_mul (1 - p))
  have hval : 0 - p * q⁻¹ - (1 - p) * ((1 - q)⁻¹ * (-1)) = (q - p) / (q * (1 - q)) := by
    have hq1' : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    field_simp [hq0.ne', hq1']; ring
  refine (hval ▸ hg).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hq0, hq1⟩] with r hr using
    binaryKLDiv_eq_split_right hr.1 hr.2

private lemma hasDerivAt_binaryKLDiv_left {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun r ↦ binaryKLDiv r q)
      (Real.log ((p * (1 - q)) / (q * (1 - p)))) p := by
  have hsub : HasDerivAt (fun r ↦ 1 - r) (-1) p := (hasDerivAt_id p).const_sub (1 : ℝ)
  have hg := ((((hasDerivAt_id p).fun_mul (Real.hasDerivAt_log hp0.ne')).fun_add
    (hsub.fun_mul ((Real.hasDerivAt_log (sub_pos.mpr hp1).ne').comp p hsub))).fun_sub
    ((hasDerivAt_id p).mul_const (Real.log q))).fun_sub (hsub.mul_const (Real.log (1 - q)))
  have hp1' : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hval : (1 * Real.log p + p * p⁻¹) +
      ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1))) -
      1 * Real.log q - (-1) * Real.log (1 - q) =
      Real.log ((p * (1 - q)) / (q * (1 - p))) := by
    rw [Real.log_div (mul_pos hp0 (sub_pos.mpr hq1)).ne' (mul_pos hq0 (sub_pos.mpr hp1)).ne',
      Real.log_mul hp0.ne' (sub_pos.mpr hq1).ne', Real.log_mul hq0.ne' hp1']
    field_simp [hp0.ne', hp1']; ring
  refine (hval ▸ hg).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩] with _ _ using
    binaryKLDiv_eq_split_right hq0 hq1

private lemma log_odds_eq_split {t p : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    Real.log ((t * (1 - p)) / (p * (1 - t))) =
      Real.log t - Real.log (1 - t) - Real.log p + Real.log (1 - p) := by
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  rw [Real.log_div (mul_pos ht0 hp1').ne' (mul_pos hp0 ht1').ne',
    Real.log_mul ht0.ne' hp1'.ne', Real.log_mul hp0.ne' ht1'.ne']
  ring

end CalculusHelpers

/-! ### Symmetric quadratic–binary-KL inequalities on `unitInterval` -/

section QuadraticBounds

private lemma sq_sub_le_two_mul_binaryKLDiv_right {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q)
    (hq1 : q < 1) : (q - p) ^ 2 ≤ 2 * q * binaryKLDiv p q := by
  have hq0 : 0 < q := hp0.trans_lt hpq
  rcases hp0.eq_or_lt with rfl | hp_pos
  · rw [binaryKLDiv_zero_left]
    have hlog : q ≤ -Real.log (1 - q) := by
      linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hq1)]
    nlinarith
  · have hsub : Icc p q ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨hp_pos.trans_le hx.1, hx.2.trans_lt hq1⟩
    let g : ℝ → ℝ := fun t ↦ 2 * t * binaryKLDiv p t - (t - p) ^ 2
    let g' : ℝ → ℝ := fun t ↦ 2 * binaryKLDiv p t + 2 * (t - p) * t / (1 - t)
    have hderiv : ∀ t ∈ Icc p q, HasDerivAt g (g' t) t := fun t ht ↦ by
      have ht01 := hsub ht
      have ht1' : 1 - t ≠ 0 := (sub_pos.mpr ht01.2).ne'
      have hmul : HasDerivAt (fun x ↦ 2 * x * binaryKLDiv p x)
          (2 * binaryKLDiv p t + 2 * t * ((t - p) / (t * (1 - t)))) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).fun_mul
          (hasDerivAt_binaryKLDiv_right p ht01.1 ht01.2)
      have hsq : HasDerivAt (fun x ↦ (x - p) ^ 2) (2 * (t - p)) t := by
        simpa using ((hasDerivAt_id t).sub_const p).fun_pow 2
      refine (hmul.fun_sub hsq).congr_deriv ?_
      dsimp only [g']
      field_simp [ht01.1.ne', ht1']; ring
    have hnn : ∀ t ∈ Icc p q, 0 ≤ g' t := fun t ht ↦ by
      have ht01 := hsub ht
      have hkl : 0 ≤ binaryKLDiv p t := binaryKLDiv_nonneg ⟨hp0, (hpq.trans hq1).le⟩ ht01
      have hnum : 0 ≤ 2 * (t - p) * t := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1))
        ht01.1.le
      have hden : 0 < 1 - t := sub_pos.mpr ht01.2
      exact add_nonneg (mul_nonneg (by norm_num) hkl) (div_nonneg hnum hden.le)
    have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg hderiv hnn
    have hle := hmono ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq.le
    have hgp : g p = 0 := by simp [g, binaryKLDiv_self]
    linarith [hgp]

private lemma sq_sub_le_two_mul_binaryKLDiv_left {p q : ℝ} (hp0 : 0 < p) (hpq : p < q)
    (hq1 : q < 1) : (q - p) ^ 2 ≤ 2 * q * binaryKLDiv q p := by
  have hp1 : p < 1 := hpq.trans hq1
  have hsub : Icc p q ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨hp0.trans_le hx.1, hx.2.trans_lt hq1⟩
  let L : ℝ → ℝ := fun t ↦ Real.log ((t * (1 - p)) / (p * (1 - t)))
  let h : ℝ → ℝ := fun t ↦ 2 * t * binaryKLDiv t p - (t - p) ^ 2
  let h' : ℝ → ℝ := fun t ↦ 2 * binaryKLDiv t p + 2 * t * L t - 2 * (t - p)
  let h'' : ℝ → ℝ := fun t ↦ 4 * L t + 2 * t / (1 - t)
  have hderivL : ∀ t ∈ Icc p q, HasDerivAt L (t⁻¹ + (1 - t)⁻¹) t := fun t ht ↦ by
    have ht01 := hsub ht
    have hL_raw := (((Real.hasDerivAt_log ht01.1.ne').fun_sub
      ((Real.hasDerivAt_log (sub_pos.mpr ht01.2).ne').comp t
        ((hasDerivAt_id t).const_sub 1))).fun_sub
      (hasDerivAt_const t (Real.log p))).fun_add (hasDerivAt_const t (Real.log (1 - p)))
    have hval : t⁻¹ - (1 - t)⁻¹ * (-1) - 0 + 0 = t⁻¹ + (1 - t)⁻¹ := by ring
    refine (hval ▸ hL_raw).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht01] with r hr
    simpa only [Function.comp_apply] using log_odds_eq_split hr.1 hr.2 hp0 hp1
  have hderiv' : ∀ t ∈ Icc p q, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have ht01 := hsub ht
    have ht1' : 1 - t ≠ 0 := (sub_pos.mpr ht01.2).ne'
    have h1 : HasDerivAt (fun x ↦ 2 * binaryKLDiv x p) (2 * L t) t :=
      (hasDerivAt_binaryKLDiv_left ht01.1 ht01.2 hp0 hp1).const_mul 2
    have h2 : HasDerivAt (fun x ↦ 2 * x * L x)
        (2 * L t + 2 * t * (t⁻¹ + (1 - t)⁻¹)) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).fun_mul (hderivL t ht)
    have h3 : HasDerivAt (fun x ↦ 2 * (x - p)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const p).const_mul 2
    refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
    dsimp only [h'']
    field_simp [ht01.1.ne', ht1']; ring
  have hnn'' : ∀ t ∈ Icc p q, 0 ≤ h'' t := fun t ht ↦ by
    have ht01 := hsub ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht01.2
    have hge1 : 1 ≤ (t * (1 - p)) / (p * (1 - t)) := by
      rw [one_le_div (mul_pos hp0 h1t)]; nlinarith [ht.1]
    exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hge1))
      (div_nonneg (mul_nonneg (by norm_num) ht01.1.le) h1t.le)
  have hmono' := monotoneOn_Icc_of_hasDerivAt_nonneg hderiv' hnn''
  have hderiv : ∀ t ∈ Icc p q, HasDerivAt h (h' t) t := fun t ht ↦ by
    have ht01 := hsub ht
    have hmul : HasDerivAt (fun x ↦ 2 * x * binaryKLDiv x p)
        (2 * binaryKLDiv t p + 2 * t * L t) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).fun_mul
        (hasDerivAt_binaryKLDiv_left ht01.1 ht01.2 hp0 hp1)
    have hsq : HasDerivAt (fun x ↦ (x - p) ^ 2) (2 * (t - p)) t := by
      simpa using ((hasDerivAt_id t).sub_const p).fun_pow 2
    exact hmul.fun_sub hsq
  have hnn' : ∀ t ∈ Icc p q, 0 ≤ h' t := fun t ht ↦ by
    have hp' : h' p = 0 := by
      have hp1' : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
      have hdiv1 : (p * (1 - p)) / (p * (1 - p)) = 1 := div_self (mul_pos hp0 (sub_pos.mpr hp1)).ne'
      simp [h', L, binaryKLDiv_self, hdiv1]
    exact hp' ▸ hmono' ⟨le_rfl, hpq.le⟩ ht ht.1
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg hderiv hnn'
  have hle := hmono ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq.le
  have hp0' : h p = 0 := by simp [h, binaryKLDiv_self]
  linarith [hp0']

/-- **Tolstikhin–Seldin quadratic–binary-KL inequality (right direction)**: whenever `p ≤ q` in
`unitInterval`, `(q - p) ^ 2 ≤ 2 * q * binaryKL p q`. -/
theorem sq_sub_le_two_mul_mul_binaryKL {p q : unitInterval} (hpq : (p : ℝ) ≤ q) :
    ENNReal.ofReal (((q : ℝ) - p) ^ 2) ≤ ENNReal.ofReal (2 * (q : ℝ)) * binaryKL p q := by
  rcases hpq.eq_or_lt with heq | hlt
  · simp [heq]
  have hq0 : 0 < (q : ℝ) := p.2.1.trans_lt hlt
  rcases q.2.2.eq_or_lt with hq1 | hq1
  · have hq_one : q = 1 := Subtype.ext hq1
    have hp_ne : p ≠ 1 := fun h ↦ by linarith [show (p : ℝ) = 1 from congrArg Subtype.val h]
    rw [hq_one, binaryKL_one_right, ite_eq_right_iff.mpr fun h ↦ (hp_ne h).elim]
    simp [ENNReal.mul_top]
  · rw [binaryKL_of_pos_of_lt_one p hq0 hq1, ← binaryKLDiv_def,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sq_sub_le_two_mul_binaryKLDiv_right p.2.1 hlt hq1)

/-- **Tolstikhin–Seldin quadratic–binary-KL inequality (left direction)**: whenever `p ≤ q` in
`unitInterval`, `(q - p) ^ 2 ≤ 2 * q * binaryKL q p`. -/
theorem sq_sub_le_two_mul_mul_binaryKL_left {p q : unitInterval} (hpq : (p : ℝ) ≤ q) :
    ENNReal.ofReal (((q : ℝ) - p) ^ 2) ≤ ENNReal.ofReal (2 * (q : ℝ)) * binaryKL q p := by
  rcases hpq.eq_or_lt with heq | hlt
  · simp [heq]
  have hq0 : 0 < (q : ℝ) := p.2.1.trans_lt hlt
  rcases p.2.1.eq_or_lt with hp0 | hp0
  · have hp_zero : p = 0 := Subtype.ext hp0.symm
    have hq_ne : q ≠ 0 := fun h ↦ by linarith [show (q : ℝ) = 0 from congrArg Subtype.val h]
    rw [hp_zero, binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ (hq_ne h).elim,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  · rcases q.2.2.eq_or_lt with hq1 | hq1
    · have h1 : ENNReal.ofReal (((q : ℝ) - p) ^ 2) ≤ ENNReal.ofReal (2 * ((q : ℝ) - p) ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((q : ℝ) - p)])
      have h2 : ENNReal.ofReal (2 * ((q : ℝ) - p) ^ 2) ≤ binaryKL q p :=
        ofReal_two_mul_sq_sub_le_binaryKL q p
      have h3 : binaryKL q p ≤ ENNReal.ofReal (2 * (q : ℝ)) * binaryKL q p := by
        rw [hq1, show (2 : ℝ) * 1 = 2 by norm_num, ENNReal.ofReal_ofNat]
        exact le_mul_of_one_le_left' (by norm_num)
      exact h1.trans (h2.trans h3)
    · rw [binaryKL_of_pos_of_lt_one q hp0 (hlt.trans hq1), ← binaryKLDiv_def,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (sq_sub_le_two_mul_binaryKLDiv_left hp0 hlt hq1)

/-- Lower-side quadratic–binary-KL inequality: whenever `q ≤ p` in `unitInterval`,
`(p - q) ^ 2 ≤ 2 * p * binaryKL p q`. -/
theorem sq_sub_le_two_mul_mul_binaryKL_of_le {p q : unitInterval} (hqp : (q : ℝ) ≤ p) :
    ENNReal.ofReal (((p : ℝ) - q) ^ 2) ≤ ENNReal.ofReal (2 * (p : ℝ)) * binaryKL p q :=
  sq_sub_le_two_mul_mul_binaryKL_left hqp

/-- Lower-side swapped quadratic–binary-KL inequality: whenever `q ≤ p` in `unitInterval`,
`(p - q) ^ 2 ≤ 2 * p * binaryKL q p`. -/
theorem sq_sub_le_two_mul_mul_binaryKL_left_of_le {p q : unitInterval} (hqp : (q : ℝ) ≤ p) :
    ENNReal.ofReal (((p : ℝ) - q) ^ 2) ≤ ENNReal.ofReal (2 * (p : ℝ)) * binaryKL q p :=
  sq_sub_le_two_mul_mul_binaryKL hqp

/-- Reflected quadratic–binary-KL inequality for `p ≤ q`:
`(q - p) ^ 2 ≤ 2 * (1 - p) * binaryKL p q`. -/
theorem sq_sub_le_two_mul_one_sub_mul_binaryKL {p q : unitInterval} (hpq : (p : ℝ) ≤ q) :
    ENNReal.ofReal (((q : ℝ) - p) ^ 2) ≤
      ENNReal.ofReal (2 * (1 - (p : ℝ))) * binaryKL p q := by
  have hsymm := sq_sub_le_two_mul_mul_binaryKL_left
    (show (unitInterval.symm q : ℝ) ≤ unitInterval.symm p by
      simp only [unitInterval.coe_symm_eq]; linarith)
  simpa only [unitInterval.coe_symm_eq, binaryKL_symm,
    show (1 - (p : ℝ)) - (1 - (q : ℝ)) = (q : ℝ) - p by ring] using hsymm

/-- Reflected swapped quadratic–binary-KL inequality for `p ≤ q`:
`(q - p) ^ 2 ≤ 2 * (1 - p) * binaryKL q p`. -/
theorem sq_sub_le_two_mul_one_sub_mul_binaryKL_left {p q : unitInterval} (hpq : (p : ℝ) ≤ q) :
    ENNReal.ofReal (((q : ℝ) - p) ^ 2) ≤
      ENNReal.ofReal (2 * (1 - (p : ℝ))) * binaryKL q p := by
  have hsymm := sq_sub_le_two_mul_mul_binaryKL
    (show (unitInterval.symm q : ℝ) ≤ unitInterval.symm p by
      simp only [unitInterval.coe_symm_eq]; linarith)
  simpa only [unitInterval.coe_symm_eq, binaryKL_symm,
    show (1 - (p : ℝ)) - (1 - (q : ℝ)) = (q : ℝ) - p by ring] using hsymm

/-- Reflected lower-side quadratic–binary-KL inequality for `q ≤ p`:
`(p - q) ^ 2 ≤ 2 * (1 - q) * binaryKL p q`. -/
theorem sq_sub_le_two_mul_one_sub_mul_binaryKL_of_le {p q : unitInterval} (hqp : (q : ℝ) ≤ p) :
    ENNReal.ofReal (((p : ℝ) - q) ^ 2) ≤
      ENNReal.ofReal (2 * (1 - (q : ℝ))) * binaryKL p q :=
  sq_sub_le_two_mul_one_sub_mul_binaryKL_left hqp

/-- Reflected lower-side swapped quadratic–binary-KL inequality for `q ≤ p`:
`(p - q) ^ 2 ≤ 2 * (1 - q) * binaryKL q p`. -/
theorem sq_sub_le_two_mul_one_sub_mul_binaryKL_left_of_le {p q : unitInterval} (hqp : (q : ℝ) ≤ p) :
    ENNReal.ofReal (((p : ℝ) - q) ^ 2) ≤
      ENNReal.ofReal (2 * (1 - (q : ℝ))) * binaryKL q p :=
  sq_sub_le_two_mul_one_sub_mul_binaryKL hqp

end QuadraticBounds

/-! ### Tolstikhin–Seldin (2013) Lemma 1 sublevel and inverse bounds -/

section TolstikhinSeldinBounds

private lemma sq_sub_le_of_ennreal_bound {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {K : ℝ≥0∞}
    (h1 : ENNReal.ofReal ((a - b) ^ 2) ≤ ENNReal.ofReal (2 * c) * K)
    (h2 : K ≤ ENNReal.ofReal d) : (a - b) ^ 2 ≤ 2 * c * d := by
  have hle : ENNReal.ofReal ((a - b) ^ 2) ≤ ENNReal.ofReal (2 * c * d) := by
    calc ENNReal.ofReal ((a - b) ^ 2)
        ≤ ENNReal.ofReal (2 * c) * K := h1
      _ ≤ ENNReal.ofReal (2 * c) * ENNReal.ofReal d := by gcongr
      _ = ENNReal.ofReal (2 * c * d) := (ENNReal.ofReal_mul (by positivity)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma le_add_sqrt_add_two_mul_of_sq_sub_le {p q b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hsq : (q - p) ^ 2 ≤ 2 * q * b) : q ≤ p + Real.sqrt (2 * p * b) + 2 * b := by
  have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 2 * p * b)
  have hsq2 : (q - p - b) ^ 2 ≤ (Real.sqrt (2 * p * b) + b) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (2 * p * b)]
  have hle := (abs_le_of_sq_le_sq' hsq2 (by positivity)).2
  linarith

private lemma sub_sqrt_le_of_sq_sub_le {p q b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hsq : (p - q) ^ 2 ≤ 2 * p * b) : p - Real.sqrt (2 * p * b) ≤ q := by
  have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 2 * p * b)
  have hle := (abs_le_of_sq_le_sq' (hsqrt.symm ▸ hsq) (Real.sqrt_nonneg _)).2
  linarith

/-- **Tolstikhin–Seldin (2013) Lemma 1 (upper bound)**: if `0 ≤ b` and
`binaryKL p q ≤ ENNReal.ofReal b`, then `q ≤ p + Real.sqrt (2 * p * b) + 2 * b`. -/
theorem le_add_sqrt_add_two_mul_of_binaryKL_le {p q : unitInterval} {b : ℝ} (hb : 0 ≤ b)
    (hkl : binaryKL p q ≤ ENNReal.ofReal b) :
    (q : ℝ) ≤ p + Real.sqrt (2 * (p : ℝ) * b) + 2 * b := by
  rcases le_total (q : ℝ) p with hqp | hpq
  · linarith [Real.sqrt_nonneg (2 * (p : ℝ) * b)]
  · exact le_add_sqrt_add_two_mul_of_sq_sub_le p.2.1 hb
      (sq_sub_le_of_ennreal_bound q.2.1 hb (sq_sub_le_two_mul_mul_binaryKL hpq) hkl)

/-- **Tolstikhin–Seldin (2013) Lemma 1 (upper bound, swapped KL)**: if `0 ≤ b` and
`binaryKL q p ≤ ENNReal.ofReal b`, then `q ≤ p + Real.sqrt (2 * p * b) + 2 * b`. -/
theorem le_add_sqrt_add_two_mul_of_binaryKL_symm_le {p q : unitInterval} {b : ℝ} (hb : 0 ≤ b)
    (hkl : binaryKL q p ≤ ENNReal.ofReal b) :
    (q : ℝ) ≤ p + Real.sqrt (2 * (p : ℝ) * b) + 2 * b := by
  rcases le_total (q : ℝ) p with hqp | hpq
  · linarith [Real.sqrt_nonneg (2 * (p : ℝ) * b)]
  · exact le_add_sqrt_add_two_mul_of_sq_sub_le p.2.1 hb
      (sq_sub_le_of_ennreal_bound q.2.1 hb (sq_sub_le_two_mul_mul_binaryKL_left hpq) hkl)

/-- **Tolstikhin–Seldin (2013) Lemma 1 (lower bound)**: if `0 ≤ b` and
`binaryKL p q ≤ ENNReal.ofReal b`, then `p - Real.sqrt (2 * p * b) ≤ q`. -/
theorem sub_sqrt_le_of_binaryKL_le {p q : unitInterval} {b : ℝ} (hb : 0 ≤ b)
    (hkl : binaryKL p q ≤ ENNReal.ofReal b) :
    (p : ℝ) - Real.sqrt (2 * (p : ℝ) * b) ≤ q := by
  rcases le_total (p : ℝ) q with hpq | hqp
  · linarith [Real.sqrt_nonneg (2 * (p : ℝ) * b)]
  · exact sub_sqrt_le_of_sq_sub_le p.2.1 hb
      (sq_sub_le_of_ennreal_bound p.2.1 hb (sq_sub_le_two_mul_mul_binaryKL_of_le hqp) hkl)

/-- **Tolstikhin–Seldin (2013) Lemma 1 (lower bound, swapped KL)**: if `0 ≤ b` and
`binaryKL q p ≤ ENNReal.ofReal b`, then `p - Real.sqrt (2 * p * b) ≤ q`. -/
theorem sub_sqrt_le_of_binaryKL_symm_le {p q : unitInterval} {b : ℝ} (hb : 0 ≤ b)
    (hkl : binaryKL q p ≤ ENNReal.ofReal b) :
    (p : ℝ) - Real.sqrt (2 * (p : ℝ) * b) ≤ q := by
  rcases le_total (p : ℝ) q with hpq | hqp
  · linarith [Real.sqrt_nonneg (2 * (p : ℝ) * b)]
  · exact sub_sqrt_le_of_sq_sub_le p.2.1 hb
      (sq_sub_le_of_ennreal_bound p.2.1 hb (sq_sub_le_two_mul_mul_binaryKL_left_of_le hqp) hkl)

/-- Symmetric `1 - p` upper bound: if `0 ≤ b` and `binaryKL p q ≤ ENNReal.ofReal b`, then
`q ≤ p + Real.sqrt (2 * (1 - p) * b)`. -/
theorem le_add_sqrt_one_sub_of_binaryKL_le {p q : unitInterval} {b : ℝ} (hb : 0 ≤ b)
    (hkl : binaryKL p q ≤ ENNReal.ofReal b) :
    (q : ℝ) ≤ p + Real.sqrt (2 * (1 - (p : ℝ)) * b) := by
  have h := sub_sqrt_le_of_binaryKL_le (p := unitInterval.symm p) (q := unitInterval.symm q) hb
    (by simpa only [binaryKL_symm] using hkl)
  simp only [unitInterval.coe_symm_eq] at h
  linarith

/-- Symmetric `1 - p` upper bound (swapped KL): if `0 ≤ b` and `binaryKL q p ≤ ENNReal.ofReal b`,
then `q ≤ p + Real.sqrt (2 * (1 - p) * b)`. -/
theorem le_add_sqrt_one_sub_of_binaryKL_symm_le {p q : unitInterval} {b : ℝ} (hb : 0 ≤ b)
    (hkl : binaryKL q p ≤ ENNReal.ofReal b) :
    (q : ℝ) ≤ p + Real.sqrt (2 * (1 - (p : ℝ)) * b) := by
  have h := sub_sqrt_le_of_binaryKL_symm_le (p := unitInterval.symm p) (q := unitInterval.symm q) hb
    (by simpa only [binaryKL_symm] using hkl)
  simp only [unitInterval.coe_symm_eq] at h
  linarith

/-- Symmetric `1 - p` lower bound: if `0 ≤ b` and `binaryKL p q ≤ ENNReal.ofReal b`, then
`p - Real.sqrt (2 * (1 - p) * b) - 2 * b ≤ q`. -/
theorem sub_sqrt_sub_two_mul_le_of_binaryKL_le {p q : unitInterval} {b : ℝ} (hb : 0 ≤ b)
    (hkl : binaryKL p q ≤ ENNReal.ofReal b) :
    (p : ℝ) - Real.sqrt (2 * (1 - (p : ℝ)) * b) - 2 * b ≤ q := by
  have h := le_add_sqrt_add_two_mul_of_binaryKL_le
    (p := unitInterval.symm p) (q := unitInterval.symm q) hb
    (by simpa only [binaryKL_symm] using hkl)
  simp only [unitInterval.coe_symm_eq] at h
  linarith

/-- Symmetric `1 - p` lower bound (swapped KL): if `0 ≤ b` and `binaryKL q p ≤ ENNReal.ofReal b`,
then `p - Real.sqrt (2 * (1 - p) * b) - 2 * b ≤ q`. -/
theorem sub_sqrt_sub_two_mul_le_of_binaryKL_symm_le {p q : unitInterval} {b : ℝ} (hb : 0 ≤ b)
    (hkl : binaryKL q p ≤ ENNReal.ofReal b) :
    (p : ℝ) - Real.sqrt (2 * (1 - (p : ℝ)) * b) - 2 * b ≤ q := by
  have h := le_add_sqrt_add_two_mul_of_binaryKL_symm_le
    (p := unitInterval.symm p) (q := unitInterval.symm q) hb
    (by simpa only [binaryKL_symm] using hkl)
  simp only [unitInterval.coe_symm_eq] at h
  linarith

/-- **Tolstikhin–Seldin upper inverse bound**: for `0 ≤ b`,
`binaryKLUpperInv p (ENNReal.ofReal b) ≤ p + Real.sqrt (2 * p * b) + 2 * b`. -/
theorem binaryKLUpperInv_le_add_sqrt_add_two_mul (p : unitInterval) {b : ℝ} (hb : 0 ≤ b) :
    binaryKLUpperInv p (ENNReal.ofReal b) ≤ (p : ℝ) + Real.sqrt (2 * (p : ℝ) * b) + 2 * b :=
  le_add_sqrt_add_two_mul_of_binaryKL_le hb (binaryKL_binaryKLUpperInv_le p (ENNReal.ofReal b))

/-- **Tolstikhin–Seldin reflected upper inverse bound**: for `0 ≤ b`,
`binaryKLUpperInv p (ENNReal.ofReal b) ≤ p + Real.sqrt (2 * (1 - p) * b)`. -/
theorem binaryKLUpperInv_le_add_sqrt_one_sub (p : unitInterval) {b : ℝ} (hb : 0 ≤ b) :
    binaryKLUpperInv p (ENNReal.ofReal b) ≤ (p : ℝ) + Real.sqrt (2 * (1 - (p : ℝ)) * b) :=
  le_add_sqrt_one_sub_of_binaryKL_le hb (binaryKL_binaryKLUpperInv_le p (ENNReal.ofReal b))

/-- **Tolstikhin–Seldin lower inverse bound**: for `0 ≤ b`,
`p - Real.sqrt (2 * p * b) ≤ binaryKLLowerInv p (ENNReal.ofReal b)`. -/
theorem sub_sqrt_two_mul_le_binaryKLLowerInv (p : unitInterval) {b : ℝ} (hb : 0 ≤ b) :
    (p : ℝ) - Real.sqrt (2 * (p : ℝ) * b) ≤ binaryKLLowerInv p (ENNReal.ofReal b) :=
  sub_sqrt_le_of_binaryKL_le hb (binaryKL_binaryKLLowerInv_le p (ENNReal.ofReal b))

/-- **Tolstikhin–Seldin reflected lower inverse bound**: for `0 ≤ b`,
`p - Real.sqrt (2 * (1 - p) * b) - 2 * b ≤ binaryKLLowerInv p (ENNReal.ofReal b)`. -/
theorem sub_sqrt_sub_two_mul_le_binaryKLLowerInv (p : unitInterval) {b : ℝ} (hb : 0 ≤ b) :
    (p : ℝ) - Real.sqrt (2 * (1 - (p : ℝ)) * b) - 2 * b ≤
      binaryKLLowerInv p (ENNReal.ofReal b) :=
  sub_sqrt_sub_two_mul_le_of_binaryKL_le hb (binaryKL_binaryKLLowerInv_le p (ENNReal.ofReal b))

/-- `C ≠ ⊤` form of `binaryKLUpperInv_le_add_sqrt_add_two_mul`. -/
theorem binaryKLUpperInv_le_add_sqrt_add_two_mul_of_ne_top (p : unitInterval) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) :
    binaryKLUpperInv p C ≤ (p : ℝ) + Real.sqrt (2 * (p : ℝ) * C.toReal) + 2 * C.toReal := by
  simpa only [ENNReal.ofReal_toReal hC] using
    binaryKLUpperInv_le_add_sqrt_add_two_mul p (ENNReal.toReal_nonneg (a := C))

/-- `C ≠ ⊤` form of `binaryKLUpperInv_le_add_sqrt_one_sub`. -/
theorem binaryKLUpperInv_le_add_sqrt_one_sub_of_ne_top (p : unitInterval) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) :
    binaryKLUpperInv p C ≤ (p : ℝ) + Real.sqrt (2 * (1 - (p : ℝ)) * C.toReal) := by
  simpa only [ENNReal.ofReal_toReal hC] using
    binaryKLUpperInv_le_add_sqrt_one_sub p (ENNReal.toReal_nonneg (a := C))

/-- `C ≠ ⊤` form of `sub_sqrt_two_mul_le_binaryKLLowerInv`. -/
theorem sub_sqrt_two_mul_le_binaryKLLowerInv_of_ne_top (p : unitInterval) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) :
    (p : ℝ) - Real.sqrt (2 * (p : ℝ) * C.toReal) ≤ binaryKLLowerInv p C := by
  simpa only [ENNReal.ofReal_toReal hC] using
    sub_sqrt_two_mul_le_binaryKLLowerInv p (ENNReal.toReal_nonneg (a := C))

/-- `C ≠ ⊤` form of `sub_sqrt_sub_two_mul_le_binaryKLLowerInv`. -/
theorem sub_sqrt_sub_two_mul_le_binaryKLLowerInv_of_ne_top (p : unitInterval) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) :
    (p : ℝ) - Real.sqrt (2 * (1 - (p : ℝ)) * C.toReal) - 2 * C.toReal ≤ binaryKLLowerInv p C := by
  simpa only [ENNReal.ofReal_toReal hC] using
    sub_sqrt_sub_two_mul_le_binaryKLLowerInv p (ENNReal.toReal_nonneg (a := C))

/-- **Tolstikhin–Seldin interval width bound**: for `0 ≤ b`,
`binaryKLUpperInv p (ENNReal.ofReal b) - binaryKLLowerInv p (ENNReal.ofReal b) ≤
2 * Real.sqrt (2 * min p (1 - p) * b) + 2 * b`. -/
theorem binaryKLUpperInv_sub_binaryKLLowerInv_le_two_mul_sqrt_min (p : unitInterval) {b : ℝ}
    (hb : 0 ≤ b) :
    binaryKLUpperInv p (ENNReal.ofReal b) - binaryKLLowerInv p (ENNReal.ofReal b) ≤
      2 * Real.sqrt (2 * min (p : ℝ) (1 - p) * b) + 2 * b := by
  rcases le_total (p : ℝ) (1 - p) with hp | hp
  · rw [min_eq_left hp]
    linarith [binaryKLUpperInv_le_add_sqrt_add_two_mul p hb,
      sub_sqrt_two_mul_le_binaryKLLowerInv p hb]
  · rw [min_eq_right hp]
    linarith [binaryKLUpperInv_le_add_sqrt_one_sub p hb,
      sub_sqrt_sub_two_mul_le_binaryKLLowerInv p hb]

/-- `C ≠ ⊤` form of `binaryKLUpperInv_sub_binaryKLLowerInv_le_two_mul_sqrt_min`. -/
theorem binaryKLUpperInv_sub_binaryKLLowerInv_le_two_mul_sqrt_min_of_ne_top (p : unitInterval)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    binaryKLUpperInv p C - binaryKLLowerInv p C ≤
      2 * Real.sqrt (2 * min (p : ℝ) (1 - p) * C.toReal) + 2 * C.toReal := by
  simpa only [ENNReal.ofReal_toReal hC] using
    binaryKLUpperInv_sub_binaryKLLowerInv_le_two_mul_sqrt_min p
      (ENNReal.toReal_nonneg (a := C))

end TolstikhinSeldinBounds

/-! ### Guarded real `binaryKLDiv` variants -/

section RealBinaryKLDiv

/-- Exact agreement between `binaryKL` and `ENNReal.ofReal ∘ binaryKLDiv` on `[0, 1]²` whenever
the endpoints `q = 0` and `q = 1` are guarded against `Real.log (_ / 0) = 0`. -/
theorem binaryKL_eq_ofReal_binaryKLDiv_of_mem_Icc {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hq0 : 0 < q ∨ p = 0) (hq1 : q < 1 ∨ p = 1) :
    binaryKL ⟨p, hp⟩ ⟨q, hq⟩ = ENNReal.ofReal (binaryKLDiv p q) := by
  rcases hq.1.eq_or_lt with hq_zero | hq_pos
  · have hp0 : p = 0 := hq0.resolve_left (by linarith)
    rw [show (⟨p, hp⟩ : unitInterval) = 0 from Subtype.ext hp0,
      show (⟨q, hq⟩ : unitInterval) = 0 from Subtype.ext hq_zero.symm,
      binaryKL_self, hp0, ← hq_zero, binaryKLDiv_self, ENNReal.ofReal_zero]
  · rcases hq.2.eq_or_lt with hq_one | hq_lt
    · have hp1 : p = 1 := hq1.resolve_left (by linarith)
      rw [show (⟨p, hp⟩ : unitInterval) = 1 from Subtype.ext hp1,
        show (⟨q, hq⟩ : unitInterval) = 1 from Subtype.ext hq_one,
        binaryKL_self, hp1, hq_one, binaryKLDiv_self, ENNReal.ofReal_zero]
    · rw [binaryKL_of_pos_of_lt_one ⟨p, hp⟩ hq_pos hq_lt, binaryKLDiv_def]

/-- Guarded real `binaryKLDiv` Tolstikhin–Seldin upper bound: if `0 ≤ b`, `p, q ∈ [0, 1]`,
`0 < q ∨ p = 0`, `q < 1 ∨ p = 1`, and `binaryKLDiv p q ≤ b`, then
`q ≤ p + Real.sqrt (2 * p * b) + 2 * b`. -/
theorem binaryKLDiv_upper_le {p q b : ℝ} (hb : 0 ≤ b) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hq0 : 0 < q ∨ p = 0) (hq1 : q < 1 ∨ p = 1)
    (hkl : binaryKLDiv p q ≤ b) :
    q ≤ p + Real.sqrt (2 * p * b) + 2 * b := by
  have hle : binaryKL ⟨p, hp⟩ ⟨q, hq⟩ ≤ ENNReal.ofReal b := by
    rw [binaryKL_eq_ofReal_binaryKLDiv_of_mem_Icc hp hq hq0 hq1]
    exact ENNReal.ofReal_le_ofReal hkl
  exact le_add_sqrt_add_two_mul_of_binaryKL_le hb hle

/-- Guarded real `binaryKLDiv` Tolstikhin–Seldin lower bound: if `0 ≤ b`, `p, q ∈ [0, 1]`,
`0 < q ∨ p = 0`, `q < 1 ∨ p = 1`, and `binaryKLDiv p q ≤ b`, then
`p - Real.sqrt (2 * p * b) ≤ q`. -/
theorem binaryKLDiv_lower_le {p q b : ℝ} (hb : 0 ≤ b) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hq0 : 0 < q ∨ p = 0) (hq1 : q < 1 ∨ p = 1)
    (hkl : binaryKLDiv p q ≤ b) :
    p - Real.sqrt (2 * p * b) ≤ q := by
  have hle : binaryKL ⟨p, hp⟩ ⟨q, hq⟩ ≤ ENNReal.ofReal b := by
    rw [binaryKL_eq_ofReal_binaryKLDiv_of_mem_Icc hp hq hq0 hq1]
    exact ENNReal.ofReal_le_ofReal hkl
  exact sub_sqrt_le_of_binaryKL_le hb hle

/-- Guarded real `binaryKLDiv` swapped upper bound: if `0 ≤ b`, `p, q ∈ [0, 1]`,
`0 < p ∨ q = 0`, `p < 1 ∨ q = 1`, and `binaryKLDiv q p ≤ b`, then
`q ≤ p + Real.sqrt (2 * p * b) + 2 * b`. -/
theorem binaryKLDiv_symm_upper_le {p q b : ℝ} (hb : 0 ≤ b) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hp0 : 0 < p ∨ q = 0) (hp1 : p < 1 ∨ q = 1)
    (hkl : binaryKLDiv q p ≤ b) :
    q ≤ p + Real.sqrt (2 * p * b) + 2 * b := by
  have hle : binaryKL ⟨q, hq⟩ ⟨p, hp⟩ ≤ ENNReal.ofReal b := by
    rw [binaryKL_eq_ofReal_binaryKLDiv_of_mem_Icc hq hp hp0 hp1]
    exact ENNReal.ofReal_le_ofReal hkl
  exact le_add_sqrt_add_two_mul_of_binaryKL_symm_le hb hle

/-- Guarded real `binaryKLDiv` swapped lower bound: if `0 ≤ b`, `p, q ∈ [0, 1]`,
`0 < p ∨ q = 0`, `p < 1 ∨ q = 1`, and `binaryKLDiv q p ≤ b`, then
`p - Real.sqrt (2 * p * b) ≤ q`. -/
theorem binaryKLDiv_symm_lower_le {p q b : ℝ} (hb : 0 ≤ b) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hp0 : 0 < p ∨ q = 0) (hp1 : p < 1 ∨ q = 1)
    (hkl : binaryKLDiv q p ≤ b) :
    p - Real.sqrt (2 * p * b) ≤ q := by
  have hle : binaryKL ⟨q, hq⟩ ⟨p, hp⟩ ≤ ENNReal.ofReal b := by
    rw [binaryKL_eq_ofReal_binaryKLDiv_of_mem_Icc hq hp hp0 hp1]
    exact ENNReal.ofReal_le_ofReal hkl
  exact sub_sqrt_le_of_binaryKL_symm_le hb hle

end RealBinaryKLDiv

end InformationTheory
