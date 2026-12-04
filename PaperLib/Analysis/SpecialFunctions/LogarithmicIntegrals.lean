module

public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Logarithmic Power Integrals and Change-of-Variables Formulas

This module develops monotonicity, integrability, closed-form evaluation, and divergence results
for improper integrals of real logarithmic power kernels on half-lines `(c, ∞)` (`c ≥ 1`):

1. **Monotonicity on `[c, ∞)` (`1 < c`)**: `Real.antitoneOn_rpow_log_div_self` and
   `Real.antitoneOn_rpow_log_div_self_mul_add` prove antitonicity of `x ↦ (log x) ^ r / x` and
   `x ↦ (log x) ^ r / (x * (a + (log x) ^ b) ^ d)` on `Set.Ici c` for `r ≤ 0` and `0 ≤ a, b, d`.
2. **Exponential-power substitution `x = exp ((a * t) ^ (1 / b))` and Beta evaluation**:
   `Real.integrableOn_Ioi_log_rpow_div_add` and `Real.integral_Ioi_log_rpow_div_add` establish
   integrability and the master change-of-variables formula for `0 < a`, `0 < b`, `0 ≤ t₀`, and
   `0 < (r + 1) / b < d`; `Real.integral_Ioi_one_log_rpow_div_add_eq_beta` specializes `t₀ = 0`
   to `ProbabilityTheory.beta`; `Real.integral_Ioi_log_rpow_div_add_of_one_lt` and
   `Real.lintegral_Ioi_log_rpow_div_add_of_one_lt` cover Bochner and `ℝ≥0∞` tails over `Ioi c`.
3. **Reciprocal logarithmic power integrals on `(c, ∞)` (`1 < c`)**:
   `Real.integrableOn_Ioi_inv_mul_log_rpow` and `Real.integral_Ioi_inv_mul_log_rpow` evaluate
   `∫ x in Ioi c, 1 / (x * log x ^ q)` as `(log c) ^ (1 - q) / (q - 1)` for `1 < q`, while
   `Real.lintegral_Ioi_inv_mul_log_rpow_eq_top` shows divergence (`= ⊤`) for `q ≤ 1`.

## Main declarations

* `Real.antitoneOn_rpow_log_div_self`, `Real.antitoneOn_rpow_log_div_self_mul_add`.
* `Real.integrableOn_Ioi_log_rpow_div_add`, `Real.integral_Ioi_log_rpow_div_add`,
  `Real.integral_Ioi_one_log_rpow_div_add_eq_beta`, `Real.integral_Ioi_log_rpow_div_add_of_one_lt`,
  `Real.lintegral_Ioi_log_rpow_div_add_of_one_lt`.
* `Real.integrableOn_Ioi_inv_mul_log_rpow`, `Real.integral_Ioi_inv_mul_log_rpow`,
  `Real.lintegral_Ioi_inv_mul_log_rpow_eq_top`.
-/

namespace Real

open MeasureTheory Filter Set
open scoped ENNReal Topology

public section

/-- Monotonicity of `Real.log x ^ r / x` on `Set.Ici c` for `1 < c` and `r ≤ 0`. -/
theorem antitoneOn_rpow_log_div_self {r : ℝ} (hr : r ≤ 0) {c : ℝ} (hc : 1 < c) :
    AntitoneOn (fun x : ℝ ↦ Real.log x ^ r / x) (Set.Ici c) := by
  intro x hx y hy hxy
  have hcx : c ≤ x := hx
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hlog_c : 0 < Real.log c := Real.log_pos hc
  have hlog_x : 0 < Real.log x := hlog_c.trans_le (Real.log_le_log (by linarith) hcx)
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have hrpow_le : Real.log y ^ r ≤ Real.log x ^ r :=
    Real.rpow_le_rpow_of_nonpos hlog_x hlog_le hr
  have hrpow_nn : 0 ≤ Real.log x ^ r := Real.rpow_nonneg hlog_x.le r
  exact (div_le_div_of_nonneg_right hrpow_le hy_pos.le).trans
    (div_le_div_of_nonneg_left hrpow_nn hx_pos hxy)

/-- Monotonicity of `Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d)` on `Set.Ici c` for
`1 < c`, `r ≤ 0`, and `0 ≤ a, b, d`. -/
theorem antitoneOn_rpow_log_div_self_mul_add {r a b d : ℝ} (hr : r ≤ 0) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hd : 0 ≤ d) {c : ℝ} (hc : 1 < c) :
    AntitoneOn (fun x : ℝ ↦ Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d)) (Set.Ici c) := by
  intro x hx y hy hxy
  have hcx : c ≤ x := hx
  have hx_pos : 0 < x := by linarith
  have hlog_c : 0 < Real.log c := Real.log_pos hc
  have hlog_x : 0 < Real.log x := hlog_c.trans_le (Real.log_le_log (by linarith) hcx)
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have h1 : Real.log y ^ r / y ≤ Real.log x ^ r / x :=
    antitoneOn_rpow_log_div_self hr hc hx hy hxy
  have h1_nn : 0 ≤ Real.log x ^ r / x := by positivity
  have hxb_le : Real.log x ^ b ≤ Real.log y ^ b := Real.rpow_le_rpow hlog_x.le hlog_le hb
  have hadd_pos : 0 < a + Real.log x ^ b :=
    add_pos_of_nonneg_of_pos ha (Real.rpow_pos_of_pos hlog_x b)
  have hpow_le : (a + Real.log x ^ b) ^ d ≤ (a + Real.log y ^ b) ^ d :=
    Real.rpow_le_rpow hadd_pos.le (add_le_add_right hxb_le a) hd
  have hpow_pos : 0 < (a + Real.log x ^ b) ^ d := Real.rpow_pos_of_pos hadd_pos d
  have hinv_le : ((a + Real.log y ^ b) ^ d)⁻¹ ≤ ((a + Real.log x ^ b) ^ d)⁻¹ :=
    inv_anti₀ hpow_pos hpow_le
  have hmul : (Real.log y ^ r / y) * ((a + Real.log y ^ b) ^ d)⁻¹ ≤
      (Real.log x ^ r / x) * ((a + Real.log x ^ b) ^ d)⁻¹ :=
    mul_le_mul h1 hinv_le (inv_nonneg.mpr (hpow_pos.le.trans hpow_le)) h1_nn
  simpa only [div_mul_eq_div_mul_one_div, one_div] using hmul

private lemma exp_rpow_log_div {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1 < c) :
    Real.exp ((a * ((Real.log c) ^ b / a)) ^ (1 / b)) = c := by
  have hlog_pos : 0 < Real.log c := Real.log_pos hc
  rw [mul_div_cancel₀ _ ha.ne', ← Real.rpow_mul hlog_pos.le, mul_one_div_cancel hb.ne',
    Real.rpow_one, Real.exp_log (by linarith)]

private lemma image_exp_rpow_Ioi {a b t₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht₀ : 0 ≤ t₀) :
    (fun t : ℝ ↦ Real.exp ((a * t) ^ (1 / b))) '' Set.Ioi t₀ =
      Set.Ioi (Real.exp ((a * t₀) ^ (1 / b))) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hat : a * t₀ < a * t := mul_lt_mul_of_pos_left ht ha
    have hrpow : (a * t₀) ^ (1 / b) < (a * t) ^ (1 / b) :=
      Real.rpow_lt_rpow (mul_nonneg ha.le ht₀) hat (one_div_pos.mpr hb)
    exact Real.exp_strictMono hrpow
  · intro hx
    have hx_pos : 0 < x := (Real.exp_pos _).trans hx
    have hlog_lt : (a * t₀) ^ (1 / b) < Real.log x := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
    have hlog_pos : 0 < Real.log x :=
      (Real.rpow_nonneg (mul_nonneg ha.le ht₀) _).trans_lt hlog_lt
    refine ⟨(Real.log x) ^ b / a, ?_, ?_⟩
    · have hpow_lt : ((a * t₀) ^ (1 / b)) ^ b < (Real.log x) ^ b :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (mul_nonneg ha.le ht₀) _) hlog_lt hb
      rw [← Real.rpow_mul (mul_nonneg ha.le ht₀), one_div_mul_cancel hb.ne', Real.rpow_one]
        at hpow_lt
      exact (lt_div_iff₀' ha).mpr hpow_lt
    · dsimp only
      rw [mul_div_cancel₀ _ ha.ne', ← Real.rpow_mul hlog_pos.le, mul_one_div_cancel hb.ne',
        Real.rpow_one, Real.exp_log hx_pos]

private lemma injOn_exp_rpow_Ioi {a b t₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht₀ : 0 ≤ t₀) :
    Set.InjOn (fun t : ℝ ↦ Real.exp ((a * t) ^ (1 / b))) (Set.Ioi t₀) := by
  have hmono : StrictMonoOn (fun t : ℝ ↦ Real.exp ((a * t) ^ (1 / b))) (Set.Ioi t₀) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have h1_nn : 0 ≤ a * t₁ := mul_nonneg ha.le (ht₀.trans ht₁.le)
    exact Real.exp_strictMono
      (Real.rpow_lt_rpow h1_nn (mul_lt_mul_of_pos_left h12 ha) (one_div_pos.mpr hb))
  exact hmono.injOn

private lemma hasDerivWithinAt_exp_rpow_Ioi {a b t₀ t : ℝ} (ha : 0 < a) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioi t₀) :
    HasDerivWithinAt (fun s : ℝ ↦ Real.exp ((a * s) ^ (1 / b)))
      (Real.exp ((a * t) ^ (1 / b)) * ((1 / b) * (a * t) ^ (1 / b - 1) * a))
      (Set.Ioi t₀) t := by
  have hat_pos : 0 < a * t := mul_pos ha (ht₀.trans_lt ht)
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hrpow : HasDerivAt (fun s : ℝ ↦ (a * s) ^ (1 / b))
      ((1 / b) * (a * t) ^ (1 / b - 1) * a) t :=
    (Real.hasDerivAt_rpow_const (Or.inl hat_pos.ne')).comp t hlin
  exact hrpow.exp.hasDerivWithinAt

private lemma abs_deriv_mul_log_rpow_div_add {a b r d t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    |Real.exp ((a * t) ^ (1 / b)) * ((1 / b) * (a * t) ^ (1 / b - 1) * a)| *
        (Real.log (Real.exp ((a * t) ^ (1 / b))) ^ r /
          (Real.exp ((a * t) ^ (1 / b)) *
            (a + Real.log (Real.exp ((a * t) ^ (1 / b))) ^ b) ^ d)) =
      (1 / b) * a ^ ((r + 1) / b - d) * (t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d)) := by
  have hat_pos : 0 < a * t := mul_pos ha ht
  have hderiv_pos :
      0 < Real.exp ((a * t) ^ (1 / b)) * ((1 / b) * (a * t) ^ (1 / b - 1) * a) := by
    positivity
  rw [abs_of_pos hderiv_pos, Real.log_exp]
  have hpow_r : ((a * t) ^ (1 / b)) ^ r = (a * t) ^ (r / b) := by
    rw [← Real.rpow_mul hat_pos.le, one_div_mul_eq_div]
  have hpow_b : ((a * t) ^ (1 / b)) ^ b = a * t := by
    rw [← Real.rpow_mul hat_pos.le, one_div_mul_cancel hb.ne', Real.rpow_one]
  have hadd_d : (a + a * t) ^ d = a ^ d * (1 + t) ^ d := by
    rw [show a + a * t = a * (1 + t) by ring, Real.mul_rpow ha.le (by positivity)]
  rw [hpow_r, hpow_b, hadd_d]
  have hexp_ne : Real.exp ((a * t) ^ (1 / b)) ≠ 0 := Real.exp_ne_zero _
  have had_ne : a ^ d ≠ 0 := (Real.rpow_pos_of_pos ha d).ne'
  have hat_comb : (a * t) ^ (1 / b - 1) * (a * t) ^ (r / b) =
      a ^ ((r + 1) / b - 1) * t ^ ((r + 1) / b - 1) := by
    rw [← Real.rpow_add hat_pos, show (1 / b - 1) + r / b = (r + 1) / b - 1 by ring,
      Real.mul_rpow ha.le ht.le]
  have ha_comb : a * a ^ ((r + 1) / b - 1) * (a ^ d)⁻¹ = a ^ ((r + 1) / b - d) := by
    conv_lhs =>
      lhs
      lhs
      rw [← Real.rpow_one a]
    rw [← Real.rpow_neg ha.le, ← Real.rpow_add ha, ← Real.rpow_add ha]
    congr 1
    ring
  have ht1_inv : ((1 + t) ^ d)⁻¹ = (1 + t) ^ (-d) := by
    rw [Real.rpow_neg (by positivity)]
  calc
    Real.exp ((a * t) ^ (1 / b)) * ((1 / b) * (a * t) ^ (1 / b - 1) * a) *
        ((a * t) ^ (r / b) / (Real.exp ((a * t) ^ (1 / b)) * (a ^ d * (1 + t) ^ d)))
      = (1 / b) * (a * ((a * t) ^ (1 / b - 1) * (a * t) ^ (r / b)) * (a ^ d)⁻¹) *
          ((1 + t) ^ d)⁻¹ := by
        field_simp [hexp_ne, had_ne]
    _ = (1 / b) * (a * a ^ ((r + 1) / b - 1) * (a ^ d)⁻¹) *
          (t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d)) := by
        rw [hat_comb, ht1_inv]
        ring
    _ = (1 / b) * a ^ ((r + 1) / b - d) * (t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d)) := by
        rw [ha_comb]

private lemma integrableOn_rpow_one_add_Ioi {u d t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hu : 0 < u)
    (hd : u < d) :
    IntegrableOn (fun t : ℝ ↦ t ^ (u - 1) * (1 + t) ^ (-d)) (Set.Ioi t₀) := by
  have h0 := TauCeti.integrableOn_rpow_mul_one_add_rpow hu (sub_pos.mpr hd)
  have h0' : IntegrableOn (fun t : ℝ ↦ t ^ (u - 1) * (1 + t) ^ (-d)) (Set.Ioi 0) := by
    simpa only [show -(u + (d - u)) = -d by ring] using h0
  exact h0'.mono_set (Set.Ioi_subset_Ioi ht₀)

private lemma lintegral_Ioi_exp_rpow_log_div_add {a b r d t₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₀ : 0 ≤ t₀) :
    ∫⁻ x in Set.Ioi (Real.exp ((a * t₀) ^ (1 / b))),
        ENNReal.ofReal (Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d)) =
      ENNReal.ofReal ((1 / b) * a ^ ((r + 1) / b - d)) *
        ∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d)) := by
  rw [← image_exp_rpow_Ioi ha hb ht₀,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun t ht ↦ hasDerivWithinAt_exp_rpow_Ioi ha ht₀ ht)
      (injOn_exp_rpow_Ioi ha hb ht₀)]
  have hcongr : ∀ᵐ t ∂(volume.restrict (Set.Ioi t₀)),
      ENNReal.ofReal (|Real.exp ((a * t) ^ (1 / b)) * ((1 / b) * (a * t) ^ (1 / b - 1) * a)|) *
        ENNReal.ofReal (Real.log (Real.exp ((a * t) ^ (1 / b))) ^ r /
          (Real.exp ((a * t) ^ (1 / b)) *
            (a + Real.log (Real.exp ((a * t) ^ (1 / b))) ^ b) ^ d)) =
      ENNReal.ofReal ((1 / b) * a ^ ((r + 1) / b - d)) *
        ENNReal.ofReal (t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht₀.trans_lt ht
    have hconst_nn : 0 ≤ (1 / b) * a ^ ((r + 1) / b - d) := by positivity
    rw [← ENNReal.ofReal_mul (abs_nonneg _),
      abs_deriv_mul_log_rpow_div_add ha hb ht_pos,
      ENNReal.ofReal_mul hconst_nn]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop)]

/-- Integrability of `Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d)` on
`Set.Ioi (Real.exp ((a * t₀) ^ (1 / b)))` when `0 < a`, `0 < b`, `0 ≤ t₀`, and
`0 < (r + 1) / b < d`. -/
theorem integrableOn_Ioi_log_rpow_div_add {a b r d t₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₀ : 0 ≤ t₀) (hu : 0 < (r + 1) / b) (hd : (r + 1) / b < d) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d))
      (Set.Ioi (Real.exp ((a * t₀) ^ (1 / b)))) := by
  rw [← image_exp_rpow_Ioi ha hb ht₀,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t ht ↦ hasDerivWithinAt_exp_rpow_Ioi ha ht₀ ht)
      (injOn_exp_rpow_Ioi ha hb ht₀)]
  have hbeta := integrableOn_rpow_one_add_Ioi ht₀ hu hd
  have hmul : IntegrableOn
      (fun t : ℝ ↦ ((1 / b) * a ^ ((r + 1) / b - d)) *
        (t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d))) (Set.Ioi t₀) :=
    hbeta.const_mul ((1 / b) * a ^ ((r + 1) / b - d))
  exact IntegrableOn.congr_fun hmul
    (fun t ht ↦ (abs_deriv_mul_log_rpow_div_add ha hb (ht₀.trans_lt ht)).symm)
    measurableSet_Ioi

/-- Master logarithmic change-of-variables formula `x = Real.exp ((a * t) ^ (1 / b))` on
`Set.Ioi t₀`. -/
theorem integral_Ioi_log_rpow_div_add {a b r d t₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₀ : 0 ≤ t₀) (hu : 0 < (r + 1) / b) (hd : (r + 1) / b < d) :
    ∫ x in Set.Ioi (Real.exp ((a * t₀) ^ (1 / b))),
        Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d) =
      (1 / b) * a ^ ((r + 1) / b - d) *
        ∫ t in Set.Ioi t₀, t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d) := by
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d))
      (Set.Ioi (Real.exp ((a * t₀) ^ (1 / b)))) :=
    integrableOn_Ioi_log_rpow_div_add ha hb ht₀ hu hd
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d)) (Set.Ioi t₀) :=
    integrableOn_rpow_one_add_Ioi ht₀ hu hd
  have hnn_lhs : ∀ᵐ x ∂(volume.restrict (Set.Ioi (Real.exp ((a * t₀) ^ (1 / b))))),
      0 ≤ Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := (Real.exp_pos _).trans hx
    have hlog_nn : 0 ≤ Real.log x := by
      have hlt := Real.log_lt_log (Real.exp_pos _) hx
      rw [Real.log_exp] at hlt
      exact (Real.rpow_nonneg (mul_nonneg ha.le ht₀) _).trans hlt.le
    positivity
  have hnn_rhs : ∀ᵐ t ∂(volume.restrict (Set.Ioi t₀)),
      0 ≤ t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht₀.trans_lt ht
    positivity
  have hconst_nn : 0 ≤ (1 / b) * a ^ ((r + 1) / b - d) := by positivity
  have hint_lhs_nn : 0 ≤ ∫ x in Set.Ioi (Real.exp ((a * t₀) ^ (1 / b))),
      Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d) :=
    integral_nonneg_of_ae hnn_lhs
  have hint_rhs_nn : 0 ≤ ∫ t in Set.Ioi t₀, t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d) :=
    integral_nonneg_of_ae hnn_rhs
  have hofReal :
      ENNReal.ofReal (∫ x in Set.Ioi (Real.exp ((a * t₀) ^ (1 / b))),
        Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d)) =
      ENNReal.ofReal ((1 / b) * a ^ ((r + 1) / b - d) *
        ∫ t in Set.Ioi t₀, t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs,
      lintegral_Ioi_exp_rpow_log_div_add ha hb ht₀,
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs,
      ← ENNReal.ofReal_mul hconst_nn]
  have htoReal := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal hint_lhs_nn,
    ENNReal.toReal_ofReal (mul_nonneg hconst_nn hint_rhs_nn)] at htoReal

/-- Evaluation of the full half-line logarithmic integral on `Set.Ioi (1 : ℝ)` in terms of Euler's
Beta function. -/
theorem integral_Ioi_one_log_rpow_div_add_eq_beta {a b r d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < (r + 1) / b) (hd : (r + 1) / b < d) :
    ∫ x in Set.Ioi (1 : ℝ), Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d) =
      (1 / b) * a ^ ((r + 1) / b - d) *
        ProbabilityTheory.beta ((r + 1) / b) (d - (r + 1) / b) := by
  have h0 := integral_Ioi_log_rpow_div_add (t₀ := 0) ha hb le_rfl hu hd
  have hexp0 : Real.exp ((a * (0 : ℝ)) ^ (1 / b)) = 1 := by
    rw [mul_zero, Real.zero_rpow (one_div_pos.mpr hb).ne', Real.exp_zero]
  have hbeta :
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d) =
        ProbabilityTheory.beta ((r + 1) / b) (d - (r + 1) / b) := by
    have hb_eq := TauCeti.integral_rpow_mul_one_add_rpow hu (sub_pos.mpr hd)
    simpa only [show -((r + 1) / b + (d - (r + 1) / b)) = -d by ring] using hb_eq
  rw [hexp0, hbeta] at h0
  exact h0

/-- Tail logarithmic change-of-variables formula on `Set.Ioi c` for `1 < c`. -/
theorem integral_Ioi_log_rpow_div_add_of_one_lt {a b r d c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 1 < c) (hu : 0 < (r + 1) / b) (hd : (r + 1) / b < d) :
    ∫ x in Set.Ioi c, Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d) =
      (1 / b) * a ^ ((r + 1) / b - d) *
        ∫ t in Set.Ioi ((Real.log c) ^ b / a),
          t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d) := by
  have ht₀ : 0 ≤ (Real.log c) ^ b / a :=
    div_nonneg (Real.rpow_nonneg (Real.log_pos hc).le b) ha.le
  have h := integral_Ioi_log_rpow_div_add ha hb ht₀ hu hd
  rwa [exp_rpow_log_div ha hb hc] at h

/-- Lebesgue (`ℝ≥0∞`) logarithmic change-of-variables formula on `Set.Ioi c` for `1 < c`,
valid without integrability assumptions. -/
theorem lintegral_Ioi_log_rpow_div_add_of_one_lt {a b r d c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 1 < c) :
    ∫⁻ x in Set.Ioi c,
        ENNReal.ofReal (Real.log x ^ r / (x * (a + Real.log x ^ b) ^ d)) =
      ENNReal.ofReal ((1 / b) * a ^ ((r + 1) / b - d)) *
        ∫⁻ t in Set.Ioi ((Real.log c) ^ b / a),
          ENNReal.ofReal (t ^ ((r + 1) / b - 1) * (1 + t) ^ (-d)) := by
  have ht₀ : 0 ≤ (Real.log c) ^ b / a :=
    div_nonneg (Real.rpow_nonneg (Real.log_pos hc).le b) ha.le
  have h := lintegral_Ioi_exp_rpow_log_div_add (r := r) (d := d) ha hb ht₀
  rwa [exp_rpow_log_div ha hb hc] at h

private lemma image_exp_Ioi_log {c : ℝ} (hc : 1 < c) :
    Real.exp '' Set.Ioi (Real.log c) = Set.Ioi c := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hlt := Real.exp_strictMono ht
    rwa [Real.exp_log (by linarith)] at hlt
  · intro hx
    have hcx : c < x := hx
    have hx_pos : 0 < x := by linarith
    exact ⟨Real.log x, Real.log_lt_log (by linarith) hcx, Real.exp_log hx_pos⟩

/-- Integrability of `1 / (x * Real.log x ^ q)` on `Set.Ioi c` for `1 < c` and `1 < q`. -/
theorem integrableOn_Ioi_inv_mul_log_rpow {c q : ℝ} (hc : 1 < c) (hq : 1 < q) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ 1 / (x * Real.log x ^ q)) (Set.Ioi c) := by
  rw [← image_exp_Ioi_log hc,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-q)) (Set.Ioi (Real.log c)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (Real.log_pos hc)
  refine hrpow.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht_pos : 0 < t := (Real.log_pos hc).trans ht
  dsimp only
  rw [smul_eq_mul, abs_of_pos (Real.exp_pos t), Real.log_exp, Real.rpow_neg ht_pos.le]
  field_simp [Real.exp_ne_zero t]

/-- Evaluation of `∫ x in Set.Ioi c, 1 / (x * Real.log x ^ q)` for `1 < c` and `1 < q`. -/
theorem integral_Ioi_inv_mul_log_rpow {c q : ℝ} (hc : 1 < c) (hq : 1 < q) :
    ∫ x in Set.Ioi c, 1 / (x * Real.log x ^ q) = (Real.log c) ^ (1 - q) / (q - 1) := by
  rw [← image_exp_Ioi_log hc,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  have hcongr :
      ∫ t in Set.Ioi (Real.log c),
        |Real.exp t| • (1 / (Real.exp t * Real.log (Real.exp t) ^ q)) =
      ∫ t in Set.Ioi (Real.log c), t ^ (-q) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := (Real.log_pos hc).trans ht
    rw [smul_eq_mul, abs_of_pos (Real.exp_pos t), Real.log_exp, Real.rpow_neg ht_pos.le]
    field_simp [Real.exp_ne_zero t]
  rw [hcongr, integral_Ioi_rpow_of_lt (by linarith) (Real.log_pos hc)]
  have hsub : -q + 1 = 1 - q := by ring
  rw [hsub, ← neg_div_neg_eq, neg_sub, neg_neg]

/-- Divergence of `∫⁻ x in Set.Ioi c, ENNReal.ofReal (1 / (x * Real.log x ^ q))` when
`1 < c` and `q ≤ 1`. -/
theorem lintegral_Ioi_inv_mul_log_rpow_eq_top {c q : ℝ} (hc : 1 < c) (hq : q ≤ 1) :
    ∫⁻ x in Set.Ioi c, ENNReal.ofReal (1 / (x * Real.log x ^ q)) = ⊤ := by
  rw [← image_exp_Ioi_log hc,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  have hcongr : ∀ᵐ t ∂(volume.restrict (Set.Ioi (Real.log c))),
      ENNReal.ofReal (|Real.exp t|) *
        ENNReal.ofReal (1 / (Real.exp t * Real.log (Real.exp t) ^ q)) =
      ENNReal.ofReal (t ^ (-q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := (Real.log_pos hc).trans ht
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (Real.exp_pos t), Real.log_exp,
      Real.rpow_neg ht_pos.le]
    congr 1
    field_simp [Real.exp_ne_zero t]
  rw [lintegral_congr_ae hcongr]
  let M : ℝ := max 1 (Real.log c)
  have hsub : Set.Ioi M ⊆ Set.Ioi (Real.log c) := Set.Ioi_subset_Ioi (le_max_right 1 _)
  have hmono_set :
      ∫⁻ t in Set.Ioi M, ENNReal.ofReal (t ^ (-q)) ≤
        ∫⁻ t in Set.Ioi (Real.log c), ENNReal.ofReal (t ^ (-q)) :=
    lintegral_mono_set hsub
  have hmono_fun :
      ∫⁻ t in Set.Ioi M, ENNReal.ofReal t⁻¹ ≤
        ∫⁻ t in Set.Ioi M, ENNReal.ofReal (t ^ (-q)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := (le_max_left 1 (Real.log c)).trans ht.le
    have hle : t⁻¹ ≤ t ^ (-q) := by
      rw [← Real.rpow_neg_one t]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    exact ENNReal.ofReal_le_ofReal hle
  have htop : ∫⁻ t in Set.Ioi M, ENNReal.ofReal t⁻¹ = ⊤ := by
    by_contra hne
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi M)] (fun t : ℝ ↦ t⁻¹) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (zero_lt_one.trans_le (le_max_left 1 _)) ht.le
      exact inv_nonneg.mpr ht_pos.le
    have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi M) :=
      (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
        measurable_inv.aestronglyMeasurable hnn).mp hne
    exact not_integrableOn_Ioi_inv hint
  exact top_le_iff.mp (htop.symm.le.trans (hmono_fun.trans hmono_set))

end

end Real
