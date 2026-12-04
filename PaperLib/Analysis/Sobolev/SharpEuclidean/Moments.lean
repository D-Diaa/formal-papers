module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import TauCeti.MeasureTheory.Integral.NormRpow

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Second Moments, Critical Dimension Threshold, and Tail/Local Decay of Talenti Profiles

This module establishes the higher-moment identities, logarithmic threshold asymptotics at
`n = 3p - 2`, exterior gradient tail bounds, local subcritical `L^p`/mixed-gradient/second-moment
estimates, and weighted dual `L^s` integrability (`s = p / (p - 2)`) for `TauCeti.talentiProfile`
and `TauCeti.talentiBubble`.

## Main declarations

* `TauCeti.integrable_norm_sq_mul_talentiProfile_rpow_sobolevConjugate`,
  `TauCeti.integral_norm_sq_mul_talentiProfile_rpow_sobolevConjugate_pos`:
  finiteness and strict positivity of `∫ ‖y‖² U_{n,p}(y)^{p*}` when `2 (p - 1) < n`.
* `TauCeti.integrable_norm_sq_mul_norm_fderiv_talentiProfile_rpow`,
  `TauCeti.sharpSobolevConst_rpow_mul_integral_norm_sq_fderiv_eq`,
  `TauCeti.sharpSobolevConst_rpow_mul_secondMoment_sub_pos`:
  finiteness of `∫ ‖y‖² ‖D U_{n,p}(y)‖^p`, exact Beta-recurrence identity, and strict positivity of
  `S_{n,p}^p G₂ - ((n - p) / n) L₂` above `3 p - 2 < n`.
* `TauCeti.exists_abs_setIntegral_ball_norm_sq_fderiv_sub_log_le`,
  `TauCeti.exists_setIntegral_ball_norm_pow_four_fderiv_le`:
  logarithmic divergence of the truncated second gradient moment and quadratic growth of the
  truncated fourth gradient moment at `n = 3 p - 2`.
* `TauCeti.exists_setIntegral_compl_ball_norm_fderiv_talentiBubble_bounds`,
  `TauCeti.talentiBubble_le_norm_sub_rpow`,
  `TauCeti.exists_setIntegral_ball_talentiBubble_rpow_self_le`,
  `TauCeti.exists_setIntegral_ball_norm_fderiv_rpow_sub_two_mul_sq_le`,
  `TauCeti.exists_setIntegral_ball_talentiBubble_rpow_self_le_of_ge`,
  `TauCeti.exists_setIntegral_ball_talentiBubble_rpow_self_le_fixed_radius`,
  `TauCeti.exists_setIntegral_ball_norm_sub_sq_mul_talentiBubble_rpow_le`:
  two-sided exterior gradient tail bounds and local subcritical bounds across `n < 3 p - 2` and
  `n ≥ 3 p - 2`.
* `TauCeti.integrable_norm_rpow_two_mul_div_sub_two_mul_one_add_rpow_neg`:
  weighted `L^s` integrability (`s = p / (p - 2)`) for `2 < p < n`.
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set Topology

/-! ### 1. Second moments and Beta recurrence above `n > 3p - 2` -/

/-- Integrability of `‖y‖ ^ 2 * U_{n,p}(y) ^ p*` when `1 < p < n` and `2 * (p - 1) < n`. -/
theorem integrable_norm_sq_mul_talentiProfile_rpow_sobolevConjugate {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (h2p : 2 * (p - 1) < n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y‖ ^ 2 * talentiProfile p y ^ sobolevConjugate n p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  set q := p / (p - 1)
  have hτ : ((n : ℝ) + 2) / q < n := by
    have : (n : ℝ) - ((n : ℝ) + 2) / q = ((n : ℝ) - 2 * (p - 1)) / p := by
      dsimp [q]; field_simp; ring
    linarith [div_pos (sub_pos.mpr h2p) hp0]
  exact ((integrable_norm_rpow_mul_one_add_rpow_neg hn1 (div_pos hp0 (sub_pos.mpr hp))
    (by positivity) hτ).const_mul (talentiNormConst n p ^ sobolevConjugate n p)).congr
    (.of_forall fun y ↦ by
      dsimp only [q]
      rw [Real.rpow_two, talentiProfile_rpow_sobolevConjugate hp hpn y]; ring)

private theorem integral_norm_sq_mul_talentiProfile_rpow_sobolevConjugate_eq {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (h2p : 2 * (p - 1) < n) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ 2 * talentiProfile p y ^ sobolevConjugate n p =
      talentiNormConst n p ^ sobolevConjugate n p * roundSphereVolume (n - 1) * ((p - 1) / p) *
        beta (((n : ℝ) + 2) * (p - 1) / p) (((n : ℝ) - 2 * (p - 1)) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have hsq : ((n : ℝ) + 2) / q = ((n : ℝ) + 2) * (p - 1) / p := by dsimp [q]; field_simp
  have htq : (n : ℝ) - ((n : ℝ) + 2) * (p - 1) / p = ((n : ℝ) - 2 * (p - 1)) / p := by
    field_simp; ring
  have hτ : ((n : ℝ) + 2) / q < n := by rw [hsq]; linarith [htq, div_pos (sub_pos.mpr h2p) hp0]
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ^ 2 * talentiProfile p y ^ sobolevConjugate n p =
        talentiNormConst n p ^ sobolevConjugate n p *
          (‖y‖ ^ (2 : ℝ) * (1 + ‖y‖ ^ q) ^ (-(n : ℝ))) := fun y ↦ by
    rw [Real.rpow_two, talentiProfile_rpow_sobolevConjugate hp hpn y]; ring
  simp_rw [hpoint, integral_const_mul]
  rw [integral_norm_rpow_mul_one_add_rpow_neg hn1 hq (by positivity) hτ, hsq, htq]
  dsimp [q]; rw [inv_div]; ring

/-- Strict positivity of the second critical-mass moment when `1 < p < n` and `2 * (p - 1) < n`. -/
theorem integral_norm_sq_mul_talentiProfile_rpow_sobolevConjugate_pos {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (h2p : 2 * (p - 1) < n) :
    0 < ∫ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ^ 2 * talentiProfile p y ^ sobolevConjugate n p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hκ := talentiNormConst_pos hp hpn
  have hs := roundSphereVolume_pos (n - 1)
  have hb : 0 < beta (((n : ℝ) + 2) * (p - 1) / p) (((n : ℝ) - 2 * (p - 1)) / p) :=
    beta_pos (by positivity) (div_pos (sub_pos.mpr h2p) hp0)
  rw [integral_norm_sq_mul_talentiProfile_rpow_sobolevConjugate_eq hp hpn h2p]; positivity

/-- Integrability of `‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p` when `1 < p` and
`3 * p - 2 < n`. -/
theorem integrable_norm_sq_mul_norm_fderiv_talentiProfile_rpow {n : ℕ} {p : ℝ}
    (hp : 1 < p) (h3p : 3 * p - 2 < n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpn : p < n := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have hsq : ((n : ℝ) + (2 + q)) / q = ((n : ℝ) + 2) * (p - 1) / p + 1 := by
    dsimp [q]; field_simp; ring
  have htq : (n : ℝ) - (((n : ℝ) + 2) * (p - 1) / p + 1) = ((n : ℝ) - 3 * p + 2) / p := by
    field_simp; ring
  have hτ : ((n : ℝ) + (2 + q)) / q < n := by
    rw [hsq]; linarith [htq, div_pos (by linarith : 0 < (n : ℝ) - 3 * p + 2) hp0]
  exact ((integrable_norm_rpow_mul_one_add_rpow_neg hn1 hq (by positivity) hτ).const_mul
    ((talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p)).congr
    (.of_forall fun y ↦ by
      dsimp only [q]
      rw [Real.rpow_add_of_nonneg (norm_nonneg y) zero_le_two hq.le, Real.rpow_two,
        norm_fderiv_talentiProfile_rpow_self hp hpn y]; ring)

/-- Exact Beta-recurrence identity relating `G₂` and `L₂` when `1 < p` and `3 * p - 2 < n`:
`S_{n,p} ^ p * G₂ = (((n + 2) * (n - p)) / (n * (n - 3 * p + 2))) * L₂`. -/
theorem sharpSobolevConst_rpow_mul_integral_norm_sq_fderiv_eq {n : ℕ} {p : ℝ}
    (hp : 1 < p) (h3p : 3 * p - 2 < n) :
    sharpSobolevConst n p ^ p *
        (∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p) =
      ((n : ℝ) + 2) * ((n : ℝ) - p) / ((n : ℝ) * ((n : ℝ) - 3 * p + 2)) *
        (∫ y : EuclideanSpace ℝ (Fin n),
          ‖y‖ ^ 2 * talentiProfile p y ^ sobolevConjugate n p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h2p : 2 * (p - 1) < n := by linarith
  have hpn : p < n := by linarith
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have h3p' : 0 < (n : ℝ) - 3 * p + 2 := by linarith
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  have hsq : ((n : ℝ) + (2 + q)) / q = ((n : ℝ) + 2) * (p - 1) / p + 1 := by
    dsimp [q]; field_simp; ring
  have htq : (n : ℝ) - (((n : ℝ) + 2) * (p - 1) / p + 1) = ((n : ℝ) - 3 * p + 2) / p := by
    field_simp; ring
  have hτ : ((n : ℝ) + (2 + q)) / q < n := by rw [hsq]; linarith [htq, div_pos h3p' hp0]
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p =
        (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p *
          (‖y‖ ^ (2 + q) * (1 + ‖y‖ ^ q) ^ (-(n : ℝ))) := fun y ↦ by
    rw [Real.rpow_add_of_nonneg (norm_nonneg y) zero_le_two hq.le, Real.rpow_two,
      norm_fderiv_talentiProfile_rpow_self hp hpn y]; ring
  have hG2 : ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p =
      (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p * roundSphereVolume (n - 1) *
        ((p - 1) / p) * (((n : ℝ) + 2) * (p - 1) / ((n : ℝ) - 3 * p + 2)) *
        beta (((n : ℝ) + 2) * (p - 1) / p) (((n : ℝ) - 2 * (p - 1)) / p) := by
    simp_rw [hpoint, integral_const_mul]
    rw [integral_norm_rpow_mul_one_add_rpow_neg hn1 hq (by positivity) hτ, hsq, htq]
    set a := ((n : ℝ) + 2) * (p - 1) / p
    set b := ((n : ℝ) - 2 * (p - 1)) / p
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 1 < b := by dsimp [b]; rw [one_lt_div hp0]; linarith
    have hb1 : b - 1 = ((n : ℝ) - 3 * p + 2) / p := by dsimp [b]; field_simp; ring
    have hbeta := (div_eq_iff (beta_pos ha (zero_lt_one.trans hb)).ne').mp
      (beta_add_one_sub_one_div ha hb)
    have hshift : beta (a + 1) (((n : ℝ) - 3 * p + 2) / p) =
        (((n : ℝ) + 2) * (p - 1) / ((n : ℝ) - 3 * p + 2)) * beta a b := by
      rw [← hb1, hbeta]; congr 1; dsimp [a]; rw [hb1]; field_simp
    rw [hshift]; dsimp [q]; rw [inv_div]; ring
  rw [hG2, integral_norm_sq_mul_talentiProfile_rpow_sobolevConjugate_eq hp hpn h2p]
  set B := roundSphereVolume (n - 1) * ((p - 1) / p) *
    beta (((n : ℝ) + 2) * (p - 1) / p) (((n : ℝ) - 2 * (p - 1)) / p)
  calc
    sharpSobolevConst n p ^ p *
        ((talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p * roundSphereVolume (n - 1) *
          ((p - 1) / p) * (((n : ℝ) + 2) * (p - 1) / ((n : ℝ) - 3 * p + 2)) *
          beta (((n : ℝ) + 2) * (p - 1) / p) (((n : ℝ) - 2 * (p - 1)) / p))
        = (sharpSobolevConst n p ^ p *
            (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p) *
            (((n : ℝ) + 2) * (p - 1) / ((n : ℝ) - 3 * p + 2)) * B := by dsimp [B]; ring
    _ = (((n : ℝ) - p) / ((n : ℝ) * (p - 1)) *
          talentiNormConst n p ^ sobolevConjugate n p) *
          (((n : ℝ) + 2) * (p - 1) / ((n : ℝ) - 3 * p + 2)) * B := by
          rw [sharpSobolevConst_rpow_mul_normConst_rpow hp hpn]
    _ = _ := by dsimp [B]; field_simp

/-- Strict positivity `S_{n,p} ^ p * G₂ - ((n - p) / n) * L₂ > 0` above `3 * p - 2 < n`
(`1 < p`). -/
theorem sharpSobolevConst_rpow_mul_secondMoment_sub_pos {n : ℕ} {p : ℝ}
    (hp : 1 < p) (h3p : 3 * p - 2 < n) :
    0 < sharpSobolevConst n p ^ p *
          (∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p) -
        ((n : ℝ) - p) / (n : ℝ) *
          (∫ y : EuclideanSpace ℝ (Fin n),
            ‖y‖ ^ 2 * talentiProfile p y ^ sobolevConjugate n p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2p : 2 * (p - 1) < n := by linarith
  have hpn : p < n := by linarith
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have h3p' : 0 < (n : ℝ) - 3 * p + 2 := by linarith
  have hL2 := integral_norm_sq_mul_talentiProfile_rpow_sobolevConjugate_pos hp hpn h2p
  rw [sharpSobolevConst_rpow_mul_integral_norm_sq_fderiv_eq hp h3p, ← sub_mul]
  have hcoef : ((n : ℝ) + 2) * ((n : ℝ) - p) / ((n : ℝ) * ((n : ℝ) - 3 * p + 2)) -
      ((n : ℝ) - p) / (n : ℝ) =
      3 * p * ((n : ℝ) - p) / ((n : ℝ) * ((n : ℝ) - 3 * p + 2)) := by
    rw [sub_eq_iff_eq_add, div_add_div _ _ (mul_ne_zero hn0.ne' h3p'.ne') hn0.ne',
      div_eq_div_iff (mul_ne_zero hn0.ne' h3p'.ne')
        (mul_ne_zero (mul_ne_zero hn0.ne' h3p'.ne') hn0.ne')]
    ring
  rw [hcoef]; positivity

/-! ### 2. Critical dimension threshold `n = 3p - 2`: logarithmic and quartic asymptotics -/

private theorem one_sub_one_add_rpow_neg_natCast_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 - (1 + t) ^ (-(n : ℝ)) ≤ (n : ℝ) * t := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < 1 + t := by linarith
    have hk_le1 : (1 + t) ^ (-(k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg k))
    rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add hpos, Real.rpow_neg_one,
      show 1 - (1 + t) ^ (-(k : ℝ)) * (1 + t)⁻¹ =
        (1 + t - (1 + t) ^ (-(k : ℝ))) / (1 + t) by field_simp [hpos.ne'],
      div_le_iff₀ hpos]
    nlinarith [mul_le_of_le_one_right ht hk_le1, sq_nonneg t]

private theorem zero_le_one_sub_one_add_rpow_neg_natCast (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - (1 + t) ^ (-(n : ℝ)) := by
  linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 1 + t)
    (neg_nonpos.mpr (Nat.cast_nonneg n))]

/-- Logarithmic divergence of the truncated second gradient moment at `n = 3 * p - 2` (`1 < p`):
`|∫_{B(0, L)} ‖y‖ ^ 2 * ‖D U_{n,p}(y)‖ ^ p dy - c₀ * log L| ≤ C` for `2 ≤ L`. -/
theorem exists_abs_setIntegral_ball_norm_sq_fderiv_sub_log_le {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hn3p : (n : ℝ) = 3 * p - 2) :
    ∃ c₀ > 0, ∃ C > 0, ∀ L : ℝ, 2 ≤ L →
      |(∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) L,
          ‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p) - c₀ * Real.log L| ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpn : p < n := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  set c₀ := roundSphereVolume (n - 1) * (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p
  have hc₀ : 0 < c₀ := by
    have := roundSphereVolume_pos (n - 1); have := talentiNormConst_pos hp hpn
    dsimp [c₀]; positivity
  refine ⟨c₀, hc₀, c₀ * (1 + (n : ℝ) / q), by positivity, fun L hL ↦ ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  set g : ℝ → ℝ := fun r ↦ r ^ 2 * (r ^ q * (1 + r ^ q) ^ (-(n : ℝ)))
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p =
        (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p * g ‖y‖ := fun y ↦ by
    dsimp [g, q]; rw [norm_fderiv_talentiProfile_rpow_self hp hpn y]; ring
  simp_rw [hpoint, integral_const_mul]
  rw [setIntegral_ball_norm_comp hn1 g L,
    show (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p *
      (roundSphereVolume (n - 1) * ∫ r in Ioo (0 : ℝ) L, g r * r ^ (n - 1)) =
      c₀ * ∫ r in Ioo (0 : ℝ) L, g r * r ^ (n - 1) by dsimp [c₀]; ring,
    ← mul_sub, abs_mul, abs_of_pos hc₀]
  refine mul_le_mul_of_nonneg_left ?_ hc₀.le
  set f : ℝ → ℝ := fun r ↦ g r * r ^ (n - 1)
  have hf_cont : ContinuousOn f (Icc 0 L) := by
    dsimp [f, g]
    refine ContinuousOn.mul (ContinuousOn.mul (continuousOn_pow 2)
      (ContinuousOn.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le) ?_))
      (continuousOn_pow (n - 1))
    exact ContinuousOn.rpow_const
      (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le))
      fun r hr ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.1 _)).ne'
  rw [show ∫ r in Ioo (0 : ℝ) L, f r = (∫ r in (0)..1, f r) + ∫ r in (1)..L, f r from by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL0,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hL1)
          |>.intervalIntegrable)
        (hf_cont.mono (by rw [uIcc_of_le hL1]; exact Icc_subset_Icc_left zero_le_one)
          |>.intervalIntegrable)]]
  have hf01_nonneg : 0 ≤ ∫ r in (0)..1, f r :=
    intervalIntegral.integral_nonneg zero_le_one fun r hr ↦ by
      dsimp [f, g]; have := hr.1; positivity
  have hf01_le1 : ∫ r in (0)..1, f r ≤ 1 := by
    refine (intervalIntegral.integral_mono_on zero_le_one
      (hf_cont.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hL1)
        |>.intervalIntegrable)
      (intervalIntegrable_const (c := (1 : ℝ))) fun r hr ↦ ?_).trans_eq (by simp)
    have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1 hr.2
    have h2 : r ^ q ≤ 1 := Real.rpow_le_one hr.1 hr.2 hq.le
    have h3 : (1 + r ^ q) ^ (-(n : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (Real.rpow_nonneg hr.1 _)) (neg_nonpos.mpr (Nat.cast_nonneg n))
    have h4 : r ^ (n - 1) ≤ 1 := pow_le_one₀ hr.1 hr.2
    have h23 : r ^ q * (1 + r ^ q) ^ (-(n : ℝ)) ≤ 1 :=
      (mul_le_mul h2 h3 (Real.rpow_nonneg
        (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.1 _)).le _) zero_le_one).trans_eq
        (mul_one 1)
    have h123 : r ^ 2 * (r ^ q * (1 + r ^ q) ^ (-(n : ℝ))) ≤ 1 :=
      (mul_le_mul h1 h23 (mul_nonneg (Real.rpow_nonneg hr.1 _)
        (Real.rpow_nonneg (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.1 _)).le _))
        zero_le_one).trans_eq (mul_one 1)
    dsimp [f, g]
    exact (mul_le_mul h123 h4 (pow_nonneg hr.1 _) zero_le_one).trans_eq (mul_one 1)
  have hexp_crit : (n : ℝ) + 2 + q = (n : ℝ) * q := by
    rw [hn3p]; dsimp [q]
    rw [eq_comm, mul_div_assoc', add_div_eq_mul_add_div _ _ hp1.ne', div_eq_div_iff hp1.ne' hp1.ne']
    ring
  have hf_on_1L : ∀ r ∈ Icc (1 : ℝ) L, f r = r⁻¹ * (1 + r ^ (-q)) ^ (-(n : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr.1
    dsimp [f, g]
    have h1 : r ^ 2 * (r ^ q * (1 + r ^ q) ^ (-(n : ℝ))) * r ^ (n - 1) =
        r ^ ((n : ℝ) * q - 1) * (1 + r ^ q) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_two r, Nat.cast_sub hn1, Nat.cast_one]
      calc
        r ^ (2 : ℝ) * (r ^ q * (1 + r ^ q) ^ (-(n : ℝ))) * r ^ ((n : ℝ) - 1)
            = (r ^ (2 : ℝ) * r ^ q * r ^ ((n : ℝ) - 1)) * (1 + r ^ q) ^ (-(n : ℝ)) := by ring
        _ = r ^ ((n : ℝ) * q - 1) * (1 + r ^ q) ^ (-(n : ℝ)) := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 2; linarith [hexp_crit]
    have h2 : r ^ ((n : ℝ) * q - 1) = r⁻¹ * (r ^ q) ^ (n : ℝ) := by
      rw [← Real.rpow_mul hr0.le, ← Real.rpow_neg_one, ← Real.rpow_add hr0]; congr 1; ring
    have hrq : 0 < r ^ q := Real.rpow_pos_of_pos hr0 q
    have h3 : (r ^ q) ^ (n : ℝ) * (1 + r ^ q) ^ (-(n : ℝ)) = (1 + r ^ (-q)) ^ (-(n : ℝ)) := by
      have hprod : (r ^ q)⁻¹ * (1 + r ^ q) = 1 + r ^ (-q) := by
        rw [Real.rpow_neg hr0.le]; field_simp [hrq.ne']; ring
      have hinvn : (r ^ q) ^ (n : ℝ) = ((r ^ q)⁻¹) ^ (-(n : ℝ)) := by
        rw [Real.inv_rpow hrq.le, Real.rpow_neg hrq.le, inv_inv]
      rw [← hprod, Real.mul_rpow (inv_nonneg.mpr hrq.le) (by positivity), ← hinvn]
    rw [h1, h2, mul_assoc, h3]
  have hint_inv : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 1 L :=
    (continuousOn_id.inv₀ fun r hr ↦ by
      rw [uIcc_of_le hL1] at hr; exact (zero_lt_one.trans_le hr.1).ne').intervalIntegrable
  have hint_f1L : IntervalIntegrable f volume 1 L :=
    (hf_cont.mono (by rw [uIcc_of_le hL1]; exact Icc_subset_Icc_left zero_le_one)
      |>.intervalIntegrable)
  have hdiff_eq : Real.log L - ∫ r in (1)..L, f r = ∫ r in (1)..L, (r⁻¹ - f r) := by
    rw [← div_one L, ← integral_inv_of_pos one_pos hLpos, div_one,
      intervalIntegral.integral_sub hint_inv hint_f1L]
  have hdiff_nonneg : 0 ≤ ∫ r in (1)..L, (r⁻¹ - f r) := by
    refine intervalIntegral.integral_nonneg hL1 fun r hr ↦ ?_
    rw [hf_on_1L r hr]
    have hr0 : 0 < r := zero_lt_one.trans_le hr.1
    rw [show r⁻¹ - r⁻¹ * (1 + r ^ (-q)) ^ (-(n : ℝ)) =
      r⁻¹ * (1 - (1 + r ^ (-q)) ^ (-(n : ℝ))) by ring]
    exact mul_nonneg (inv_nonneg.mpr hr0.le)
      (zero_le_one_sub_one_add_rpow_neg_natCast n (Real.rpow_nonneg hr0.le _))
  have hdiff_le : ∫ r in (1)..L, (r⁻¹ - f r) ≤ (n : ℝ) / q := by
    have hint_maj : IntervalIntegrable (fun r : ℝ ↦ (n : ℝ) * r ^ (-1 - q)) volume 1 L :=
      ((continuousOn_id.rpow_const fun r hr ↦ Or.inl <| by
        rw [uIcc_of_le hL1] at hr; exact (zero_lt_one.trans_le hr.1).ne').const_mul
          (n : ℝ)).intervalIntegrable
    have h0not : (0 : ℝ) ∉ uIcc 1 L := by rw [uIcc_of_le hL1]; intro h0; linarith [h0.1]
    calc
      ∫ r in (1)..L, (r⁻¹ - f r) ≤ ∫ r in (1)..L, (n : ℝ) * r ^ (-1 - q) := by
        refine intervalIntegral.integral_mono_on hL1 (hint_inv.sub hint_f1L) hint_maj fun r hr ↦ ?_
        rw [hf_on_1L r hr]
        have hr0 : 0 < r := zero_lt_one.trans_le hr.1
        calc
          r⁻¹ - r⁻¹ * (1 + r ^ (-q)) ^ (-(n : ℝ))
              = r⁻¹ * (1 - (1 + r ^ (-q)) ^ (-(n : ℝ))) := by ring
          _ ≤ r⁻¹ * ((n : ℝ) * r ^ (-q)) :=
              mul_le_mul_of_nonneg_left
                (one_sub_one_add_rpow_neg_natCast_le n (Real.rpow_nonneg hr0.le (-q)))
                (inv_nonneg.mpr hr0.le)
          _ = (n : ℝ) * r ^ (-1 - q) := by
              rw [← Real.rpow_neg_one r, mul_left_comm, ← Real.rpow_add hr0,
                show -1 + -q = -1 - q by ring]
      _ = (n : ℝ) * ((L ^ (-q) - 1) / (-q)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
          congr 2
          · congr 1
            · congr 1; ring
            · rw [Real.one_rpow]
          · ring
      _ = (n : ℝ) / q * (1 - L ^ (-q)) := by field_simp [hq.ne']; ring
      _ ≤ (n : ℝ) / q :=
          (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hL0 (-q)])
            (by positivity)).trans_eq (mul_one _)
  rw [abs_le]; constructor <;> linarith

/-- Quartic gradient moment bound at `n = 3 * p - 2` (`1 < p`):
`∫_{B(0, L)} ‖y‖ ^ 4 * ‖D U_{n,p}(y)‖ ^ p dy ≤ C * (1 + L ^ 2)` for all `0 ≤ L`. -/
theorem exists_setIntegral_ball_norm_pow_four_fderiv_le {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hn3p : (n : ℝ) = 3 * p - 2) :
    ∃ C > 0, ∀ L : ℝ, 0 ≤ L →
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) L,
        ‖y‖ ^ 4 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p) ≤ C * (1 + L ^ 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpn : p < n := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  set c₀ := roundSphereVolume (n - 1) * (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p
  have hc₀ : 0 < c₀ := by
    have := roundSphereVolume_pos (n - 1); have := talentiNormConst_pos hp hpn
    dsimp [c₀]; positivity
  refine ⟨c₀ / 2, by positivity, fun L hL ↦ ?_⟩
  set g : ℝ → ℝ := fun r ↦ r ^ 4 * (r ^ q * (1 + r ^ q) ^ (-(n : ℝ)))
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ^ 4 * ‖fderiv ℝ (talentiProfile p) y‖ ^ p =
        (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p * g ‖y‖ := fun y ↦ by
    dsimp [g, q]; rw [norm_fderiv_talentiProfile_rpow_self hp hpn y]; ring
  simp_rw [hpoint, integral_const_mul]
  rw [setIntegral_ball_norm_comp hn1 g L,
    show (talentiNormConst n p * (((n : ℝ) - p) / (p - 1))) ^ p *
      (roundSphereVolume (n - 1) * ∫ r in Ioo (0 : ℝ) L, g r * r ^ (n - 1)) =
      c₀ * ∫ r in Ioo (0 : ℝ) L, g r * r ^ (n - 1) by dsimp [c₀]; ring]
  have hexp_crit : (n : ℝ) + 4 + q = (n : ℝ) * q + 2 := by
    rw [hn3p]; dsimp [q]
    rw [add_div_eq_mul_add_div _ _ hp1.ne', mul_div_assoc', add_comm _ (2 : ℝ),
      add_div_eq_mul_add_div _ _ hp1.ne', div_eq_div_iff hp1.ne' hp1.ne']
    ring
  set f : ℝ → ℝ := fun r ↦ g r * r ^ (n - 1)
  have hf_cont : ContinuousOn f (Icc 0 L) := by
    dsimp [f, g]
    refine ContinuousOn.mul (ContinuousOn.mul (continuousOn_pow 4)
      (ContinuousOn.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le) ?_))
      (continuousOn_pow (n - 1))
    exact ContinuousOn.rpow_const
      (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le))
      fun r hr ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.1 _)).ne'
  have hIoo_le : ∫ r in Ioo (0 : ℝ) L, f r ≤ L ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL]
    refine (intervalIntegral.integral_mono_on hL
      (hf_cont.mono (by rw [uIcc_of_le hL]) |>.intervalIntegrable)
      (continuous_id.intervalIntegrable 0 L) fun r hr ↦ ?_).trans_eq (by simp [integral_id])
    by_cases hr0 : r = 0
    · subst hr0; dsimp [f, g]; simp
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      dsimp [f, g]
      have h1 : r ^ 4 * (r ^ q * (1 + r ^ q) ^ (-(n : ℝ))) * r ^ (n - 1) =
          r ^ ((n : ℝ) * q + 1) * (1 + r ^ q) ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_natCast r 4, Nat.cast_sub hn1, Nat.cast_one]
        calc
          r ^ ((4 : ℕ) : ℝ) * (r ^ q * (1 + r ^ q) ^ (-(n : ℝ))) * r ^ ((n : ℝ) - 1)
              = (r ^ ((4 : ℕ) : ℝ) * r ^ q * r ^ ((n : ℝ) - 1)) *
                  (1 + r ^ q) ^ (-(n : ℝ)) := by ring
          _ = r ^ ((n : ℝ) * q + 1) * (1 + r ^ q) ^ (-(n : ℝ)) := by
              rw [← Real.rpow_add hrpos, ← Real.rpow_add hrpos]
              congr 2; push_cast; linarith [hexp_crit]
      have hdom : (1 + r ^ q) ^ (-(n : ℝ)) ≤ r ^ (-(n : ℝ) * q) := by
        rw [show -(n : ℝ) * q = q * -(n : ℝ) by ring, Real.rpow_mul hrpos.le]
        exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hrpos q) (by linarith)
          (neg_nonpos.mpr (Nat.cast_nonneg n))
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hdom (Real.rpow_nonneg hrpos.le _)).trans_eq
        (by rw [← Real.rpow_add hrpos, show (n : ℝ) * q + 1 + -(n : ℝ) * q = 1 by ring,
              Real.rpow_one])
  nlinarith

/-! ### 3. Exterior tail bounds, local subcritical bounds, and weighted `L^s` integrability -/

private theorem setIntegral_ball_comp_inv_smul_sub {n : ℕ} {lam R : ℝ} (hlam : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y in ball y₀ R, F (lam⁻¹ • (y - y₀)) =
      lam ^ (n : ℝ) * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) (R / lam), F z := by
  have hind : (ball y₀ R).indicator (fun y ↦ F (lam⁻¹ • (y - y₀))) =
      fun y ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) (R / lam)).indicator F (lam⁻¹ • (y - y₀)) := by
    ext y
    have hmem : y ∈ ball y₀ R ↔
        lam⁻¹ • (y - y₀) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / lam) := by
      rw [mem_ball_iff_norm, mem_ball_zero_iff, norm_smul, norm_inv,
        Real.norm_of_nonneg hlam.le, lt_div_iff₀ hlam]
      exact ⟨fun h ↦ by
        calc lam⁻¹ * ‖y - y₀‖ * lam = ‖y - y₀‖ := by field_simp [hlam.ne']
        _ < R := h,
        fun h ↦ by
          calc ‖y - y₀‖ = lam⁻¹ * ‖y - y₀‖ * lam := by field_simp [hlam.ne']
          _ < R := h⟩
    by_cases hy : y ∈ ball y₀ R
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mpr hy)]
  rw [← integral_indicator measurableSet_ball, hind, integral_comp_inv_smul_sub hlam y₀,
    integral_indicator measurableSet_ball]

/-- Two-sided exterior gradient tail estimate for `talentiBubble p 1 lam y₀` (`1 < p < n`):
for `0 < lam` and `2 * lam ≤ R`,
`c₁ * (lam / R) ^ α ≤ ∫_{‖y - y₀‖ ≥ R} ‖D U(y)‖ ^ p dy ≤ C₁ * (lam / R) ^ α`
with `α = (n - p) / (p - 1)`. -/
theorem exists_setIntegral_compl_ball_norm_fderiv_talentiBubble_bounds {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    ∃ c₁ > 0, ∃ C₁ > 0, ∀ (lam R : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)),
      0 < lam → 2 * lam ≤ R →
      c₁ * (lam / R) ^ (((n : ℝ) - p) / (p - 1)) ≤
        (∫ y in {y : EuclideanSpace ℝ (Fin n) | R ≤ ‖y - y₀‖},
          ‖fderiv ℝ (talentiBubble p 1 lam y₀) y‖ ^ p) ∧
      (∫ y in {y : EuclideanSpace ℝ (Fin n) | R ≤ ‖y - y₀‖},
        ‖fderiv ℝ (talentiBubble p 1 lam y₀) y‖ ^ p) ≤
        C₁ * (lam / R) ^ (((n : ℝ) - p) / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  set α := ((n : ℝ) - p) / (p - 1)
  have hα : 0 < α := div_pos hnp hp1
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  set K := roundSphereVolume (n - 1) * (talentiNormConst n p * α) ^ p
  have hK : 0 < K := by
    have := roundSphereVolume_pos (n - 1); have := talentiNormConst_pos hp hpn
    dsimp [K]; positivity
  refine ⟨K * (2 : ℝ) ^ (-(n : ℝ)) / α, by positivity, K / α, by positivity,
    fun lam R y₀ hlam hR ↦ ?_⟩
  set M := R / lam
  have hM2 : 2 ≤ M := (le_div_iff₀ hlam).mpr hR
  have hMpos : 0 < M := zero_lt_two.trans_le hM2
  have hmeas_ext : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | R ≤ ‖y - y₀‖} :=
    (isClosed_le continuous_const
      (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
  have hmeas_M : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | M ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      ({y' : EuclideanSpace ℝ (Fin n) | R ≤ ‖y' - y₀‖}).indicator
          (fun y' ↦ ‖fderiv ℝ (talentiBubble p 1 lam y₀) y'‖ ^ p) y =
        lam ^ (-(n : ℝ)) * ({z : EuclideanSpace ℝ (Fin n) | M ≤ ‖z‖}).indicator
          (fun z ↦ ‖fderiv ℝ (talentiProfile p) z‖ ^ p) (lam⁻¹ • (y - y₀)) := by
    intro y
    have hmem : R ≤ ‖y - y₀‖ ↔ M ≤ ‖lam⁻¹ • (y - y₀)‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam.le]
      dsimp [M]; rw [div_le_iff₀ hlam]
      exact ⟨fun h ↦ by
        calc R ≤ ‖y - y₀‖ := h
        _ = lam⁻¹ * ‖y - y₀‖ * lam := by field_simp [hlam.ne'],
        fun h ↦ by
          calc R ≤ lam⁻¹ * ‖y - y₀‖ * lam := h
          _ = ‖y - y₀‖ := by field_simp [hlam.ne']⟩
    by_cases hy : R ≤ ‖y - y₀‖
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy),
        norm_fderiv_talentiBubble hp 1 hlam y₀ y, abs_one, one_mul,
        Real.mul_rpow (Real.rpow_nonneg hlam.le _) (norm_nonneg _), ← Real.rpow_mul hlam.le,
        show -(n : ℝ) / p * p = -(n : ℝ) by field_simp [hp0.ne']]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mpr hy), mul_zero]
  have hscale_int :
      (∫ y in {y : EuclideanSpace ℝ (Fin n) | R ≤ ‖y - y₀‖},
        ‖fderiv ℝ (talentiBubble p 1 lam y₀) y‖ ^ p) =
      ∫ z in {z : EuclideanSpace ℝ (Fin n) | M ≤ ‖z‖},
        ‖fderiv ℝ (talentiProfile p) z‖ ^ p := by
    rw [← integral_indicator hmeas_ext]
    simp_rw [hpoint, integral_const_mul]
    rw [integral_comp_inv_smul_sub hlam y₀
      (fun z ↦ ({z : EuclideanSpace ℝ (Fin n) | M ≤ ‖z‖}).indicator
        (fun z ↦ ‖fderiv ℝ (talentiProfile p) z‖ ^ p) z),
      ← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul,
      integral_indicator hmeas_M]
  rw [hscale_int]
  set g : ℝ → ℝ := fun r ↦ r ^ q * (1 + r ^ q) ^ (-(n : ℝ))
  have hprof_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (talentiProfile p) z‖ ^ p = (talentiNormConst n p * α) ^ p * g ‖z‖ :=
    norm_fderiv_talentiProfile_rpow_self hp hpn
  simp_rw [hprof_eq, integral_const_mul]
  rw [setIntegral_compl_ball_norm_comp hn1 g hMpos,
    show (talentiNormConst n p * α) ^ p *
      (roundSphereVolume (n - 1) * ∫ r in Ioi M, g r * r ^ (n - 1)) =
      K * ∫ r in Ioi M, g r * r ^ (n - 1) by dsimp [K]; ring]
  have hexp_tail : q + -(n : ℝ) * q + ((n : ℝ) - 1) = -1 - α := by dsimp [q, α]; field_simp; ring
  have hint_g : IntegrableOn (fun r : ℝ ↦ g r * r ^ (n - 1)) (Ioi M) := by
    have hprof_int := integrable_norm_fderiv_talentiProfile_rpow (n := n) hp hpn
    simp_rw [hprof_eq] at hprof_int
    have hc0 : (talentiNormConst n p * α) ^ p ≠ 0 := by
      have := talentiNormConst_pos hp hpn; positivity
    exact ((integrable_norm_comp_iff hn1).mp
      ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc0) _).mp hprof_int)).mono_set
      (Ioi_subset_Ioi hMpos.le)
  have hint_maj : IntegrableOn (fun r : ℝ ↦ r ^ (-1 - α)) (Ioi M) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hMpos
  have hval_maj : ∫ r in Ioi M, r ^ (-1 - α) = (lam / R) ^ α / α := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hMpos, show -1 - α + 1 = -α by ring,
      Real.rpow_neg hMpos.le, ← Real.inv_rpow hMpos.le, show M⁻¹ = lam / R from inv_div R lam]
    field_simp [hα.ne']
  have hupper : ∫ r in Ioi M, g r * r ^ (n - 1) ≤ (lam / R) ^ α / α := by
    rw [← hval_maj]
    refine setIntegral_mono_on hint_g hint_maj measurableSet_Ioi fun r (hr : M < r) ↦ ?_
    have hr0 : 0 < r := hMpos.trans hr
    have hdom : (1 + r ^ q) ^ (-(n : ℝ)) ≤ r ^ (-(n : ℝ) * q) := by
      rw [show -(n : ℝ) * q = q * -(n : ℝ) by ring, Real.rpow_mul hr0.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 q) (by linarith)
        (neg_nonpos.mpr (Nat.cast_nonneg n))
    dsimp [g]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdom (Real.rpow_nonneg hr0.le _))
      (pow_nonneg hr0.le _)).trans_eq <| by
      rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn1, Nat.cast_one,
        ← Real.rpow_add hr0, ← Real.rpow_add hr0, hexp_tail]
  have hlower : (2 : ℝ) ^ (-(n : ℝ)) * ((lam / R) ^ α / α) ≤
      ∫ r in Ioi M, g r * r ^ (n - 1) := by
    rw [← hval_maj, ← integral_const_mul]
    refine setIntegral_mono_on (hint_maj.const_mul _) hint_g measurableSet_Ioi
      fun r (hr : M < r) ↦ ?_
    have hr1 : 1 ≤ r := (by linarith : 1 ≤ M).trans hr.le
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hrq1 : 1 ≤ r ^ q := Real.one_le_rpow hr1 hq.le
    have hdom : (2 : ℝ) ^ (-(n : ℝ)) * r ^ (-(n : ℝ) * q) ≤ (1 + r ^ q) ^ (-(n : ℝ)) := by
      have h1 : (2 * r ^ q) ^ (-(n : ℝ)) = (2 : ℝ) ^ (-(n : ℝ)) * r ^ (-(n : ℝ) * q) := by
        rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul hr0.le]; congr 2; ring
      rw [← h1]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
        (neg_nonpos.mpr (Nat.cast_nonneg n))
    dsimp [g]
    calc
      (2 : ℝ) ^ (-(n : ℝ)) * r ^ (-1 - α)
          = r ^ q * ((2 : ℝ) ^ (-(n : ℝ)) * r ^ (-(n : ℝ) * q)) * r ^ (n - 1) := by
            rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn1, Nat.cast_one,
              ← hexp_tail, Real.rpow_add hr0, Real.rpow_add hr0]; ring
      _ ≤ r ^ q * (1 + r ^ q) ^ (-(n : ℝ)) * r ^ (n - 1) := by gcongr
  exact ⟨(by ring : K * (2 : ℝ) ^ (-(n : ℝ)) / α * (lam / R) ^ α =
      K * ((2 : ℝ) ^ (-(n : ℝ)) * ((lam / R) ^ α / α))).trans_le
      (mul_le_mul_of_nonneg_left hlower hK.le),
    (mul_le_mul_of_nonneg_left hupper hK.le).trans_eq (by ring)⟩

/-- Pointwise radial decay majorant for `talentiBubble p 1 lam y₀` (`1 < p < n`, `0 < lam`,
`y ≠ y₀`):
`U(y) ≤ κ_{n,p} * lam ^ ((n - p) / (p * (p - 1))) * ‖y - y₀‖ ^ (-(n - p) / (p - 1))`. -/
theorem talentiBubble_le_norm_sub_rpow {n : ℕ} {p lam : ℝ} (hp : 1 < p) (hpn : p < n)
    (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ y₀) :
    talentiBubble p 1 lam y₀ y ≤
      talentiNormConst n p * lam ^ (((n : ℝ) - p) / (p * (p - 1))) *
        ‖y - y₀‖ ^ (-(((n : ℝ) - p) / (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
  have hy0 : 0 < ‖y - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  set z := lam⁻¹ • (y - y₀)
  have hzn : ‖z‖ = lam⁻¹ * ‖y - y₀‖ := by rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam.le]
  have hz0 : 0 < ‖z‖ := by rw [hzn]; positivity
  have hle_z : ‖z‖ ^ (p / (p - 1)) ≤ 1 + ‖z‖ ^ (p / (p - 1)) :=
    le_add_of_nonneg_left zero_le_one
  have hraw : talentiRaw n p ‖z‖ ≤ ‖z‖ ^ (-(((n : ℝ) - p) / (p - 1))) := by
    rw [talentiRaw_def]
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hz0 _) hle_z
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le)).trans_eq ?_
    rw [← Real.rpow_mul hz0.le]; congr 1; field_simp
  rw [talentiBubble_def, one_mul, talentiProfile_def]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hraw hκ.le)
    (Real.rpow_nonneg hlam.le _)).trans_eq ?_
  rw [hzn, Real.mul_rpow (inv_nonneg.mpr hlam.le) hy0.le,
    Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
  have hlam_exp : lam ^ (-((n : ℝ) - p) / p) * lam ^ (- -(((n : ℝ) - p) / (p - 1))) =
      lam ^ (((n : ℝ) - p) / (p * (p - 1))) := by
    rw [← Real.rpow_add hlam]; congr 1; field_simp; ring
  calc
    lam ^ (-((n : ℝ) - p) / p) *
        (talentiNormConst n p *
          (lam ^ (- -(((n : ℝ) - p) / (p - 1))) * ‖y - y₀‖ ^ (-(((n : ℝ) - p) / (p - 1)))))
        = talentiNormConst n p *
            (lam ^ (-((n : ℝ) - p) / p) * lam ^ (- -(((n : ℝ) - p) / (p - 1)))) *
            ‖y - y₀‖ ^ (-(((n : ℝ) - p) / (p - 1))) := by ring
    _ = _ := by rw [hlam_exp]

private theorem talentiBubble_rpow_self_le_norm_sub_rpow {n : ℕ} {p lam : ℝ} (hp : 1 < p)
    (hpn : p < n) (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ y₀) :
    talentiBubble p 1 lam y₀ y ^ p ≤
      talentiNormConst n p ^ p * lam ^ (((n : ℝ) - p) / (p - 1)) *
        ‖y - y₀‖ ^ (-(((n : ℝ) - p) / (p - 1) * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hκ : 0 ≤ talentiNormConst n p := (talentiNormConst_pos hp hpn).le
  refine (Real.rpow_le_rpow (talentiBubble_nonneg hp hpn zero_le_one hlam y₀ y)
    (talentiBubble_le_norm_sub_rpow hp hpn hlam y₀ hy) hp0.le).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg hκ (Real.rpow_nonneg hlam.le _))
    (Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow hκ (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le,
    ← Real.rpow_mul (norm_nonneg _),
    show ((n : ℝ) - p) / (p * (p - 1)) * p = ((n : ℝ) - p) / (p - 1) by field_simp,
    neg_mul]

/-- Local `L^p` bound for `talentiBubble p 1 lam y₀` on `ball y₀ R` in low dimensions
`2 < p < n < 3 * p - 2`: `∫_{B(y₀, R)} U(y) ^ p dy ≤ C * lam ^ α * R ^ (p - α)`. -/
theorem exists_setIntegral_ball_talentiBubble_rpow_self_le {n : ℕ} {p : ℝ}
    (hp : 2 < p) (hpn : p < n) (hn3p : (n : ℝ) < 3 * p - 2) :
    ∃ C > 0, ∀ (lam R : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)),
      0 < lam → 0 < R →
      (∫ y in ball y₀ R, talentiBubble p 1 lam y₀ y ^ p) ≤
        C * lam ^ (((n : ℝ) - p) / (p - 1)) * R ^ (p - ((n : ℝ) - p) / (p - 1)) := by
  have hp1_lt : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp1_lt.trans hpn))
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set α := ((n : ℝ) - p) / (p - 1)
  have hα_lt2 : α < 2 := by dsimp [α]; rw [div_lt_iff₀ hp1]; linarith
  have hpα : 0 < p - α := by linarith
  have hn_eq : (n : ℝ) + -(α * p) = p - α := by dsimp [α]; field_simp; ring
  have hs : -(finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < -(α * p) := by
    rw [finrank_euclideanSpace_fin]; linarith
  set C := talentiNormConst n p ^ p * roundSphereVolume (n - 1) / (p - α)
  have hC : 0 < C := by
    have := talentiNormConst_pos hp1_lt hpn; have := roundSphereVolume_pos (n - 1)
    dsimp [C]; positivity
  refine ⟨C, hC, fun lam R y₀ hlam hR ↦ ?_⟩
  have hU_int : IntegrableOn (fun y ↦ talentiBubble p 1 lam y₀ y ^ p) (ball y₀ R) :=
    ((((contDiff_talentiBubble hp1_lt 1 lam y₀).continuous).rpow_const
      fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
        (isCompact_closedBall y₀ R)).mono_set ball_subset_closedBall
  have hmaj_int := (integrableOn_norm_sub_rpow_ball (mu := volume) hs y₀ (R := R)).const_mul
    (talentiNormConst n p ^ p * lam ^ α)
  have hae : ∀ᵐ y ∂(volume.restrict (ball y₀ R)),
      talentiBubble p 1 lam y₀ y ^ p ≤
        (talentiNormConst n p ^ p * lam ^ α) * ‖y₀ - y‖ ^ (-(α * p)) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton y₀))] with y hy
    simpa [norm_sub_rev y₀ y] using talentiBubble_rpow_self_le_norm_sub_rpow hp1_lt hpn hlam y₀ hy
  calc
    (∫ y in ball y₀ R, talentiBubble p 1 lam y₀ y ^ p)
        ≤ ∫ y in ball y₀ R,
            (talentiNormConst n p ^ p * lam ^ α) * ‖y₀ - y‖ ^ (-(α * p)) :=
          integral_mono_ae hU_int hmaj_int hae
    _ = C * lam ^ α * R ^ (p - α) := by
          rw [integral_const_mul, integral_norm_sub_rpow_ball (mu := volume) hs hR.le y₀,
            finrank_euclideanSpace_fin,
            natCast_mul_volume_real_unitBall_eq_roundSphereVolume hn1, hn_eq]
          dsimp [C]; ring

/-- Local mixed-gradient bound `∫_{B(y₀, R)} ‖D U(y)‖ ^ (p - 2) * U(y) ^ 2 dy ≤ C * lam ^ α *
R ^ (2 - α)` in low dimensions `2 < p < n < 3 * p - 2`. -/
theorem exists_setIntegral_ball_norm_fderiv_rpow_sub_two_mul_sq_le {n : ℕ} {p : ℝ}
    (hp : 2 < p) (hpn : p < n) (hn3p : (n : ℝ) < 3 * p - 2) :
    ∃ C > 0, ∀ (lam R : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)),
      0 < lam → 0 < R →
      (∫ y in ball y₀ R,
        ‖fderiv ℝ (talentiBubble p 1 lam y₀) y‖ ^ (p - 2) *
          talentiBubble p 1 lam y₀ y ^ 2) ≤
        C * lam ^ (((n : ℝ) - p) / (p - 1)) * R ^ (2 - ((n : ℝ) - p) / (p - 1)) := by
  have hp1_lt : 1 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp1_lt.trans hpn))
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set α := ((n : ℝ) - p) / (p - 1)
  have hα : 0 < α := div_pos hnp hp1
  have hα_lt2 : α < 2 := by dsimp [α]; rw [div_lt_iff₀ hp1]; linarith
  have h2α : 0 < 2 - α := by linarith
  have hn_eq : (n : ℝ) + (2 - p - α * p) = 2 - α := by dsimp [α]; field_simp; ring
  have hs : -(finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 - p - α * p := by
    rw [finrank_euclideanSpace_fin]; linarith
  set C := α ^ (p - 2) * talentiNormConst n p ^ p * roundSphereVolume (n - 1) / (2 - α)
  have hC : 0 < C := by
    have := talentiNormConst_pos hp1_lt hpn; have := roundSphereVolume_pos (n - 1)
    dsimp [C]; positivity
  refine ⟨C, hC, fun lam R y₀ hlam hR ↦ ?_⟩
  have hcont : Continuous (fun y ↦
      ‖fderiv ℝ (talentiBubble p 1 lam y₀) y‖ ^ (p - 2) * talentiBubble p 1 lam y₀ y ^ 2) :=
    ((((contDiff_talentiBubble hp1_lt 1 lam y₀).continuous_fderiv one_ne_zero).norm).rpow_const
      fun _ ↦ Or.inr hp2.le).mul (((contDiff_talentiBubble hp1_lt 1 lam y₀).continuous).pow 2)
  have hU_int : IntegrableOn
      (fun y ↦ ‖fderiv ℝ (talentiBubble p 1 lam y₀) y‖ ^ (p - 2) *
        talentiBubble p 1 lam y₀ y ^ 2) (ball y₀ R) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall y₀ R)).mono_set
      ball_subset_closedBall
  have hmaj_int := (integrableOn_norm_sub_rpow_ball (mu := volume) hs y₀ (R := R)).const_mul
    (α ^ (p - 2) * talentiNormConst n p ^ p * lam ^ α)
  have hae : ∀ᵐ y ∂(volume.restrict (ball y₀ R)),
      ‖fderiv ℝ (talentiBubble p 1 lam y₀) y‖ ^ (p - 2) * talentiBubble p 1 lam y₀ y ^ 2 ≤
        (α ^ (p - 2) * talentiNormConst n p ^ p * lam ^ α) *
          ‖y₀ - y‖ ^ (2 - p - α * p) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton y₀))] with y hy
    have hy0 : 0 < ‖y - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have hUpos := talentiBubble_pos hp1_lt hpn one_pos hlam y₀ y
    have hgp := Real.rpow_le_rpow (norm_nonneg _)
      (norm_fderiv_talentiBubble_le hp1_lt hpn zero_le_one hlam y₀ hy) hp2.le
    calc
      ‖fderiv ℝ (talentiBubble p 1 lam y₀) y‖ ^ (p - 2) * talentiBubble p 1 lam y₀ y ^ 2
          ≤ (α * talentiBubble p 1 lam y₀ y / ‖y - y₀‖) ^ (p - 2) *
              talentiBubble p 1 lam y₀ y ^ 2 := mul_le_mul_of_nonneg_right hgp (sq_nonneg _)
      _ = α ^ (p - 2) * ‖y - y₀‖ ^ (-(p - 2)) * talentiBubble p 1 lam y₀ y ^ p := by
            rw [Real.div_rpow (by positivity) hy0.le, Real.mul_rpow hα.le hUpos.le,
              div_eq_mul_inv, ← Real.rpow_neg hy0.le, ← Real.rpow_two (talentiBubble p 1 lam y₀ y)]
            have hUp : talentiBubble p 1 lam y₀ y ^ (p - 2) *
                talentiBubble p 1 lam y₀ y ^ (2 : ℝ) = talentiBubble p 1 lam y₀ y ^ p := by
              rw [← Real.rpow_add hUpos]; congr 1; ring
            calc
              α ^ (p - 2) * talentiBubble p 1 lam y₀ y ^ (p - 2) *
                  ‖y - y₀‖ ^ (-(p - 2)) * talentiBubble p 1 lam y₀ y ^ (2 : ℝ)
                  = α ^ (p - 2) * ‖y - y₀‖ ^ (-(p - 2)) *
                      (talentiBubble p 1 lam y₀ y ^ (p - 2) *
                        talentiBubble p 1 lam y₀ y ^ (2 : ℝ)) := by ring
              _ = _ := by rw [hUp]
      _ ≤ α ^ (p - 2) * ‖y - y₀‖ ^ (-(p - 2)) *
            (talentiNormConst n p ^ p * lam ^ α * ‖y - y₀‖ ^ (-(α * p))) :=
          mul_le_mul_of_nonneg_left
            (talentiBubble_rpow_self_le_norm_sub_rpow hp1_lt hpn hlam y₀ hy) (by positivity)
      _ = (α ^ (p - 2) * talentiNormConst n p ^ p * lam ^ α) *
            ‖y₀ - y‖ ^ (2 - p - α * p) := by
          rw [norm_sub_rev y₀ y]
          have hnorm_add : ‖y - y₀‖ ^ (-(p - 2)) * ‖y - y₀‖ ^ (-(α * p)) =
              ‖y - y₀‖ ^ (2 - p - α * p) := by rw [← Real.rpow_add hy0]; congr 1; ring
          calc
            α ^ (p - 2) * ‖y - y₀‖ ^ (-(p - 2)) *
                (talentiNormConst n p ^ p * lam ^ α * ‖y - y₀‖ ^ (-(α * p)))
                = (α ^ (p - 2) * talentiNormConst n p ^ p * lam ^ α) *
                    (‖y - y₀‖ ^ (-(p - 2)) * ‖y - y₀‖ ^ (-(α * p))) := by ring
            _ = _ := by rw [hnorm_add]
  calc
    (∫ y in ball y₀ R,
        ‖fderiv ℝ (talentiBubble p 1 lam y₀) y‖ ^ (p - 2) * talentiBubble p 1 lam y₀ y ^ 2)
        ≤ ∫ y in ball y₀ R,
            (α ^ (p - 2) * talentiNormConst n p ^ p * lam ^ α) *
              ‖y₀ - y‖ ^ (2 - p - α * p) := integral_mono_ae hU_int hmaj_int hae
    _ = C * lam ^ α * R ^ (2 - α) := by
          rw [integral_const_mul, integral_norm_sub_rpow_ball (mu := volume) hs hR.le y₀,
            finrank_euclideanSpace_fin,
            natCast_mul_volume_real_unitBall_eq_roundSphereVolume hn1, hn_eq]
          dsimp [C]; ring

private theorem setIntegral_Ioo_pow_mul_one_add_rpow_neg_le (k : ℕ) {q τ M : ℝ}
    (hq : 0 < q) (hτ : 0 ≤ τ) (hM : 0 < M) :
    ∫ r in Ioo (0 : ℝ) M, r ^ k * (1 + r ^ q) ^ (-τ) ≤
      (1 + M ^ ((k : ℝ) + 1 - q * τ)) * (1 + |Real.log M|) := by
  set β := (k : ℝ) + 1 - q * τ
  set f : ℝ → ℝ := fun r ↦ r ^ k * (1 + r ^ q) ^ (-τ)
  have hf_cont : ContinuousOn f (Icc 0 M) :=
    (continuousOn_pow k).mul (ContinuousOn.rpow_const
      (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le))
      fun r hr ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.1 _)).ne')
  have hle1 : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → f r ≤ 1 := fun {r} hr0 hr1 ↦
    (mul_le_mul (pow_le_one₀ hr0 hr1)
      (Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (Real.rpow_nonneg hr0 _)) (neg_nonpos.mpr hτ))
      (Real.rpow_nonneg (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr0 _)).le _)
      zero_le_one).trans_eq (mul_one 1)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le]
  rcases le_or_gt M 1 with hM1 | hM1
  · refine (intervalIntegral.integral_mono_on hM.le
      (hf_cont.mono (by rw [uIcc_of_le hM.le]) |>.intervalIntegrable)
      (intervalIntegrable_const (c := (1 : ℝ))) fun r hr ↦ hle1 hr.1 (hr.2.trans hM1)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    nlinarith [Real.rpow_nonneg hM.le β, abs_nonneg (Real.log M)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hM1.le)
        |>.intervalIntegrable)
      (hf_cont.mono (by rw [uIcc_of_le hM1.le]; exact Icc_subset_Icc_left zero_le_one)
        |>.intervalIntegrable)]
    have h01 : ∫ r in (0)..1, f r ≤ 1 :=
      (intervalIntegral.integral_mono_on zero_le_one
        (hf_cont.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hM1.le)
          |>.intervalIntegrable)
        (intervalIntegrable_const (c := (1 : ℝ))) fun r hr ↦ hle1 hr.1 hr.2).trans_eq (by simp)
    have hint_inv : IntervalIntegrable (fun r : ℝ ↦ (1 + M ^ β) * r⁻¹) volume 1 M :=
      ((continuousOn_id.inv₀ fun r hr ↦ by
        rw [uIcc_of_le hM1.le] at hr; exact (zero_lt_one.trans_le hr.1).ne').const_mul
          _).intervalIntegrable
    have h1M : ∫ r in (1)..M, f r ≤ (1 + M ^ β) * Real.log M := by
      refine (intervalIntegral.integral_mono_on hM1.le
        (hf_cont.mono (by rw [uIcc_of_le hM1.le]; exact Icc_subset_Icc_left zero_le_one)
          |>.intervalIntegrable) hint_inv fun r hr ↦ ?_).trans_eq <| by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos hM, div_one]
      have hr0 : 0 < r := zero_lt_one.trans_le hr.1
      have hdom : (1 + r ^ q) ^ (-τ) ≤ r ^ (-(q * τ)) := by
        rw [show -(q * τ) = q * -τ by ring, Real.rpow_mul hr0.le]
        exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 q) (by linarith)
          (neg_nonpos.mpr hτ)
      have hrβ : r ^ β ≤ 1 + M ^ β := by
        rcases le_or_gt 0 β with hβ | hβ
        · exact (Real.rpow_le_rpow hr0.le hr.2 hβ).trans (by linarith)
        · linarith [Real.rpow_le_one_of_one_le_of_nonpos hr.1 hβ.le, Real.rpow_nonneg hM.le β]
      dsimp [f]
      calc
        r ^ k * (1 + r ^ q) ^ (-τ)
            ≤ r ^ k * r ^ (-(q * τ)) := mul_le_mul_of_nonneg_left hdom (pow_nonneg hr0.le _)
        _ = r ^ β * r⁻¹ := by
            rw [← Real.rpow_natCast r k, ← Real.rpow_neg_one r, ← Real.rpow_add hr0,
              ← Real.rpow_add hr0]
            congr 1; dsimp [β]; ring
        _ ≤ (1 + M ^ β) * r⁻¹ := mul_le_mul_of_nonneg_right hrβ (inv_nonneg.mpr hr0.le)
    rw [abs_of_pos (Real.log_pos hM1)]
    nlinarith [Real.rpow_nonneg hM.le β, Real.log_pos hM1]

private theorem one_add_abs_log_div_le {R lam : ℝ} (hR : 0 < R) (hlam : 0 < lam) :
    1 + |Real.log (R / lam)| ≤ (1 + |Real.log R|) * (1 + |Real.log lam|) := by
  rw [Real.log_div hR.ne' hlam.ne']
  nlinarith [abs_sub (Real.log R) (Real.log lam), abs_nonneg (Real.log R),
    abs_nonneg (Real.log lam)]

/-- Scale-covariant local `L^p` bound for `talentiBubble p 1 lam y₀` on `ball y₀ R` (`1 < p < n`):
`∫_{B(y₀, R)} U(y) ^ p dy ≤ C * (lam ^ p + lam ^ α * R ^ (p - α)) * (1 + |log (R / lam)|)`. -/
theorem exists_setIntegral_ball_talentiBubble_rpow_self_le_of_ge {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    ∃ C > 0, ∀ (lam R : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)),
      0 < lam → 0 < R →
      (∫ y in ball y₀ R, talentiBubble p 1 lam y₀ y ^ p) ≤
        C * (lam ^ p + lam ^ (((n : ℝ) - p) / (p - 1)) *
          R ^ (p - ((n : ℝ) - p) / (p - 1))) * (1 + |Real.log (R / lam)|) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  set α := ((n : ℝ) - p) / (p - 1)
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  set C := roundSphereVolume (n - 1) * talentiNormConst n p ^ p
  have hC : 0 < C := by
    have := roundSphereVolume_pos (n - 1); have := talentiNormConst_pos hp hpn
    dsimp [C]; positivity
  refine ⟨C, hC, fun lam R y₀ hlam hR ↦ ?_⟩
  set M := R / lam
  have hM : 0 < M := div_pos hR hlam
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      talentiBubble p 1 lam y₀ y ^ p =
        lam ^ (p - (n : ℝ)) * talentiProfile p (lam⁻¹ • (y - y₀)) ^ p := fun y ↦ by
    rw [talentiBubble_def, one_mul,
      Real.mul_rpow (Real.rpow_nonneg hlam.le _) (talentiProfile_nonneg hp hpn _),
      ← Real.rpow_mul hlam.le, show -((n : ℝ) - p) / p * p = p - (n : ℝ) by field_simp; ring]
  simp_rw [hpoint, integral_const_mul]
  rw [setIntegral_ball_comp_inv_smul_sub hlam y₀ (fun z ↦ talentiProfile p z ^ p),
    ← mul_assoc, ← Real.rpow_add hlam, show p - (n : ℝ) + (n : ℝ) = p by ring]
  have hprof : ∀ z : EuclideanSpace ℝ (Fin n),
      talentiProfile p z ^ p =
        talentiNormConst n p ^ p * (1 + ‖z‖ ^ q) ^ (-((n : ℝ) - p)) := fun z ↦ by
    rw [talentiProfile_def,
      Real.mul_rpow (talentiNormConst_pos hp hpn).le (talentiRaw_nonneg n p (norm_nonneg z)),
      talentiRaw_def, ← Real.rpow_mul (by positivity)]
    congr 2; field_simp [hp0.ne']
  simp_rw [hprof, integral_const_mul]
  rw [setIntegral_ball_norm_comp hn1 (fun r ↦ (1 + r ^ q) ^ (-((n : ℝ) - p))) M,
    setIntegral_congr_fun measurableSet_Ioo
      (fun r _ ↦ mul_comm ((1 + r ^ q) ^ (-((n : ℝ) - p))) (r ^ (n - 1)))]
  have hbound := setIntegral_Ioo_pow_mul_one_add_rpow_neg_le (n - 1) hq hnp.le hM
  rw [show ((n - 1 : ℕ) : ℝ) + 1 - q * ((n : ℝ) - p) = p - α by
    rw [Nat.cast_sub hn1, Nat.cast_one]; dsimp [q, α]; field_simp; ring] at hbound
  have hlam_M : lam ^ p * (1 + M ^ (p - α)) = lam ^ p + lam ^ α * R ^ (p - α) := by
    dsimp [M]
    rw [mul_add, mul_one, Real.div_rpow hR.le hlam.le, div_eq_mul_inv, ← Real.rpow_neg hlam.le]
    have : lam ^ p * lam ^ (-(p - α)) = lam ^ α := by rw [← Real.rpow_add hlam]; congr 1; ring
    calc
      lam ^ p + lam ^ p * (R ^ (p - α) * lam ^ (-(p - α)))
          = lam ^ p + (lam ^ p * lam ^ (-(p - α))) * R ^ (p - α) := by ring
      _ = _ := by rw [this]
  calc
    lam ^ p * (talentiNormConst n p ^ p *
        (roundSphereVolume (n - 1) *
          ∫ r in Ioo (0 : ℝ) M, r ^ (n - 1) * (1 + r ^ q) ^ (-((n : ℝ) - p))))
        = C * lam ^ p *
            ∫ r in Ioo (0 : ℝ) M, r ^ (n - 1) * (1 + r ^ q) ^ (-((n : ℝ) - p)) := by
          dsimp [C]; ring
    _ ≤ C * lam ^ p * ((1 + M ^ (p - α)) * (1 + |Real.log M|)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = C * (lam ^ p * (1 + M ^ (p - α))) * (1 + |Real.log M|) := by ring
    _ = _ := by rw [hlam_M]

/-- Fixed-radius local `L^p` bound for `talentiBubble p 1 lam y₀` (`1 < p < n`, covering
`n ≥ 3 * p - 2`):
`∫_{B(y₀, R)} U(y) ^ p dy ≤ C_R * (lam ^ p + lam ^ α) * (1 + |log lam|)`. -/
theorem exists_setIntegral_ball_talentiBubble_rpow_self_le_fixed_radius {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) {R : ℝ} (hR : 0 < R) :
    ∃ C_R > 0, ∀ (lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)),
      0 < lam →
      (∫ y in ball y₀ R, talentiBubble p 1 lam y₀ y ^ p) ≤
        C_R * (lam ^ p + lam ^ (((n : ℝ) - p) / (p - 1))) * (1 + |Real.log lam|) := by
  obtain ⟨C, hC, hbound⟩ := exists_setIntegral_ball_talentiBubble_rpow_self_le_of_ge
    (n := n) hp hpn
  set α := ((n : ℝ) - p) / (p - 1)
  set K_R := C * (1 + R ^ (p - α)) * (1 + |Real.log R|)
  have hKR : 0 < K_R := by
    have : 0 < 1 + R ^ (p - α) := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hR.le _)
    have : 0 < 1 + |Real.log R| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
    dsimp [K_R]; positivity
  refine ⟨K_R, hKR, fun lam y₀ hlam ↦ ?_⟩
  have hpow : lam ^ p + lam ^ α * R ^ (p - α) ≤ (1 + R ^ (p - α)) * (lam ^ p + lam ^ α) := by
    nlinarith [Real.rpow_nonneg hlam.le p, Real.rpow_nonneg hlam.le α,
      Real.rpow_nonneg hR.le (p - α)]
  calc
    (∫ y in ball y₀ R, talentiBubble p 1 lam y₀ y ^ p)
        ≤ C * (lam ^ p + lam ^ α * R ^ (p - α)) * (1 + |Real.log (R / lam)|) :=
          hbound lam R y₀ hlam hR
    _ ≤ C * ((1 + R ^ (p - α)) * (lam ^ p + lam ^ α)) *
          ((1 + |Real.log R|) * (1 + |Real.log lam|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) (one_add_abs_log_div_le hR hlam)
            (by positivity) (by positivity)
    _ = K_R * (lam ^ p + lam ^ α) * (1 + |Real.log lam|) := by dsimp [K_R]; ring

/-- Local second critical-mass moment bound on `ball y₀ R` (`1 < p < n`):
`∫_{B(y₀, R)} ‖y - y₀‖ ^ 2 * U(y) ^ p* dy ≤
  C_R * (lam ^ 2 + lam ^ (n / (p - 1))) * (1 + |log lam|)`. -/
theorem exists_setIntegral_ball_norm_sub_sq_mul_talentiBubble_rpow_le {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) {R : ℝ} (hR : 0 < R) :
    ∃ C_R > 0, ∀ (lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)),
      0 < lam →
      (∫ y in ball y₀ R,
        ‖y - y₀‖ ^ 2 * talentiBubble p 1 lam y₀ y ^ sobolevConjugate n p) ≤
        C_R * (lam ^ 2 + lam ^ ((n : ℝ) / (p - 1))) * (1 + |Real.log lam|) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp.trans hpn))
  set q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  set γ := 2 - (n : ℝ) / (p - 1)
  set C₀ := roundSphereVolume (n - 1) * talentiNormConst n p ^ sobolevConjugate n p
  have hC₀ : 0 < C₀ := by
    have := roundSphereVolume_pos (n - 1); have := talentiNormConst_pos hp hpn
    dsimp [C₀]; positivity
  set C_R := C₀ * (1 + R ^ γ) * (1 + |Real.log R|)
  have hCR : 0 < C_R := by
    have : 0 < 1 + R ^ γ := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hR.le _)
    have : 0 < 1 + |Real.log R| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
    dsimp [C_R]; positivity
  refine ⟨C_R, hCR, fun lam y₀ hlam ↦ ?_⟩
  set M := R / lam
  have hM : 0 < M := div_pos hR hlam
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y - y₀‖ ^ 2 * talentiBubble p 1 lam y₀ y ^ sobolevConjugate n p =
        lam ^ (2 - (n : ℝ)) *
          (‖lam⁻¹ • (y - y₀)‖ ^ 2 *
            talentiProfile p (lam⁻¹ • (y - y₀)) ^ sobolevConjugate n p) := fun y ↦ by
    rw [talentiBubble_def, one_mul,
      Real.mul_rpow (Real.rpow_nonneg hlam.le _) (talentiProfile_nonneg hp hpn _),
      ← Real.rpow_mul hlam.le, neg_div, neg_mul, sub_div_mul_sobolevConjugate hp0.ne' hpn,
      norm_smul, norm_inv, Real.norm_of_nonneg hlam.le, mul_pow, inv_pow,
      ← Real.rpow_natCast lam 2, ← Real.rpow_neg hlam.le,
      show -(n : ℝ) = 2 - (n : ℝ) + -((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hlam]
    ring
  simp_rw [hpoint, integral_const_mul]
  rw [setIntegral_ball_comp_inv_smul_sub hlam y₀
    (fun z ↦ ‖z‖ ^ 2 * talentiProfile p z ^ sobolevConjugate n p),
    ← mul_assoc, ← Real.rpow_add hlam, show 2 - (n : ℝ) + (n : ℝ) = (2 : ℕ) by push_cast; ring,
    Real.rpow_natCast]
  have hprof : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖z‖ ^ 2 * talentiProfile p z ^ sobolevConjugate n p =
        talentiNormConst n p ^ sobolevConjugate n p *
          (‖z‖ ^ 2 * (1 + ‖z‖ ^ q) ^ (-(n : ℝ))) := fun z ↦ by
    rw [talentiProfile_rpow_sobolevConjugate hp hpn z]; ring
  simp_rw [hprof, integral_const_mul]
  rw [setIntegral_ball_norm_comp hn1 (fun r ↦ r ^ 2 * (1 + r ^ q) ^ (-(n : ℝ))) M]
  have heq : EqOn (fun r : ℝ ↦ r ^ 2 * (1 + r ^ q) ^ (-(n : ℝ)) * r ^ (n - 1))
      (fun r : ℝ ↦ r ^ (n + 1) * (1 + r ^ q) ^ (-(n : ℝ))) (Ioo 0 M) := fun r _ ↦ by
    dsimp only
    rw [show r ^ 2 * (1 + r ^ q) ^ (-(n : ℝ)) * r ^ (n - 1) =
      (r ^ 2 * r ^ (n - 1)) * (1 + r ^ q) ^ (-(n : ℝ)) by ring, ← pow_add,
      show 2 + (n - 1) = n + 1 by omega]
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  have hbound := setIntegral_Ioo_pow_mul_one_add_rpow_neg_le (n + 1) hq (Nat.cast_nonneg n) hM
  rw [show ((n + 1 : ℕ) : ℝ) + 1 - q * (n : ℝ) = γ by
    push_cast; dsimp [q, γ]; field_simp; ring] at hbound
  have hlam_M : lam ^ 2 * (1 + M ^ γ) = lam ^ 2 + R ^ γ * lam ^ ((n : ℝ) / (p - 1)) := by
    dsimp [M]
    rw [mul_add, mul_one, Real.div_rpow hR.le hlam.le, div_eq_mul_inv, ← Real.rpow_neg hlam.le]
    have h1 : lam ^ 2 * lam ^ (-γ) = lam ^ ((n : ℝ) / (p - 1)) := by
      rw [← Real.rpow_two lam, ← Real.rpow_add hlam]; congr 1; dsimp [γ]; ring
    calc
      lam ^ 2 + lam ^ 2 * (R ^ γ * lam ^ (-γ))
          = lam ^ 2 + R ^ γ * (lam ^ 2 * lam ^ (-γ)) := by ring
      _ = _ := by rw [h1]
  have hpow : lam ^ 2 + R ^ γ * lam ^ ((n : ℝ) / (p - 1)) ≤
      (1 + R ^ γ) * (lam ^ 2 + lam ^ ((n : ℝ) / (p - 1))) := by
    nlinarith [sq_nonneg lam, Real.rpow_nonneg hlam.le ((n : ℝ) / (p - 1)),
      Real.rpow_nonneg hR.le γ]
  calc
    lam ^ 2 * (talentiNormConst n p ^ sobolevConjugate n p *
        (roundSphereVolume (n - 1) *
          ∫ r in Ioo (0 : ℝ) M, r ^ (n + 1) * (1 + r ^ q) ^ (-(n : ℝ))))
        = C₀ * lam ^ 2 *
            ∫ r in Ioo (0 : ℝ) M, r ^ (n + 1) * (1 + r ^ q) ^ (-(n : ℝ)) := by
          dsimp [C₀]; ring
    _ ≤ C₀ * lam ^ 2 * ((1 + M ^ γ) * (1 + |Real.log M|)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = C₀ * (lam ^ 2 + R ^ γ * lam ^ ((n : ℝ) / (p - 1))) * (1 + |Real.log (R / lam)|) := by
          rw [← hlam_M]; dsimp [M]; ring
    _ ≤ C₀ * ((1 + R ^ γ) * (lam ^ 2 + lam ^ ((n : ℝ) / (p - 1)))) *
          ((1 + |Real.log R|) * (1 + |Real.log lam|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₀.le) (one_add_abs_log_div_le hR hlam)
            (by positivity) (by positivity)
    _ = C_R * (lam ^ 2 + lam ^ ((n : ℝ) / (p - 1))) * (1 + |Real.log lam|) := by
          dsimp [C_R]; ring

/-- Weighted `L^s` integrability (`s = p / (p - 2)`) for `2 < p < n`:
`y ↦ ‖y‖ ^ (2 * s) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n + 2 * s))` is Lebesgue-integrable on
`EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_norm_rpow_two_mul_div_sub_two_mul_one_add_rpow_neg {n : ℕ} {p : ℝ}
    (hp : 2 < p) (hpn : p < n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y‖ ^ (2 * (p / (p - 2))) *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) + 2 * (p / (p - 2))))) := by
  have hp1_lt : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (zero_lt_one.trans (hp1_lt.trans hpn))
  have hs : 0 < p / (p - 2) := div_pos hp0 hp2
  have hq1 : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  have hσ : 0 < (n : ℝ) + 2 * (p / (p - 2)) := by positivity
  exact integrable_norm_rpow_mul_one_add_rpow_neg hn1 (zero_lt_one.trans hq1) hσ
    (div_lt_self hσ hq1)

/-! ### 4. Concrete `[Nontrivial]` non-vacuity witness -/

/-- Non-vacuity witness for the critical threshold `n = 3p - 2` on `EuclideanSpace ℝ (Fin 7)` at
`p = 3` and for the supercritical moment regime on `EuclideanSpace ℝ (Fin 8)` at `p = 3`. -/
theorem talentiProfile_threshold_and_supercritical_witness :
    (∃ c₀ > 0, ∃ C > 0, ∀ L : ℝ, 2 ≤ L →
      |(∫ y in ball (0 : EuclideanSpace ℝ (Fin 7)) L,
          ‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile 3) y‖ ^ (3 : ℝ)) - c₀ * Real.log L| ≤ C) ∧
    (0 < sharpSobolevConst 8 3 ^ (3 : ℝ) *
          (∫ y : EuclideanSpace ℝ (Fin 8), ‖y‖ ^ 2 * ‖fderiv ℝ (talentiProfile 3) y‖ ^ (3 : ℝ)) -
        ((8 : ℝ) - 3) / 8 *
          (∫ y : EuclideanSpace ℝ (Fin 8),
            ‖y‖ ^ 2 * talentiProfile 3 y ^ sobolevConjugate 8 3)) :=
  ⟨exists_abs_setIntegral_ball_norm_sq_fderiv_sub_log_le (by norm_num) (by norm_num),
   sharpSobolevConst_rpow_mul_secondMoment_sub_pos (by norm_num) (by norm_num)⟩

end TauCeti
