module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Beukers' Triple Integrals and Shifted Legendre Representations

This module develops Frits Beukers' (1979) triple-integral machinery for $\zeta(3)$:
* `Real.beukersIntegral` ($I_n$ on $(0, 1)^3$) and `Real.beukersMonomialIntegral` ($J_{r, s}$ on
  $(0, 1)^2$);
* strict positivity $0 < I_n$, base value $I_0 = 2\,\mathrm{Re}\,\zeta(3)$, and exponential decay
  $I_n \le \frac{1}{4}(\sqrt{2} - 1)^{4(n - 1)}$ for $n \ge 1$;
* $n$-fold integration by parts and involution substitution establishing the shifted Legendre
  integral representation and monomial double-sum expansion of $I_n$;
* exact closed-form evaluations of the logarithmic monomial integrals $J_{r, s}$.

## Main declarations

- `Real.beukersIntegral`, `Real.beukersIntegral_def`, `Real.beukersIntegral_zero`,
  `Real.beukersIntegral_pos`: Beukers' triple integral $I_n$, value at $n = 0$, and positivity.
- `Real.beukersIntegrand_ratio_le`, `Real.beukersIntegrand_base_le`, `Real.beukersIntegral_le`:
  pointwise integrand inequalities on $(0, 1)^3$ and exponential decay for $n \ge 1$.
- `Real.beukersMonomialIntegral`, `Real.beukersMonomialIntegral_def`,
  `Real.beukersMonomialIntegral_symm`, `Real.beukersMonomialIntegral_self`,
  `Real.beukersMonomialIntegral_of_lt`, `Real.beukersMonomialIntegral_of_gt`: exact evaluation of
  the logarithmic monomial double integrals $J_{r, s}$.
- `Real.beukersIntegral_eq_integral_shiftedLegendre`,
  `Real.beukersIntegral_eq_sum_beukersMonomialIntegral`: shifted Legendre integral representation
  and polynomial-coefficient expansion of $I_n$.
-/

@[expose] public section

open Filter MeasureTheory Polynomial
open scoped Interval Topology

section BeukersDefinitions

namespace Real

/-- Beukers' triple integral
$I_n = \int_0^1 \int_0^1 \int_0^1 \frac{x^n(1-x)^n y^n(1-y)^n w^n(1-w)^n}{(1 - (1 - x y) w)^{n + 1}}
\,dw\,dy\,dx$
on $(0, 1)^3$. -/
noncomputable def beukersIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
      (1 - (1 - x * y) * w) ^ (n + 1)

/-- Definitional formula for `Real.beukersIntegral`. -/
lemma beukersIntegral_def (n : ℕ) :
    beukersIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
        x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
          (1 - (1 - x * y) * w) ^ (n + 1) :=
  rfl

/-- Beukers' logarithmic monomial double integral
$J_{r,s} = \iint_{(0,1)^2} \frac{-\log(x y)}{1 - x y} x^r y^s \,dx\,dy$. -/
noncomputable def beukersMonomialIntegral (r s : ℕ) : ℝ :=
  ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
    (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s

/-- Definitional formula for `Real.beukersMonomialIntegral`. -/
lemma beukersMonomialIntegral_def (r s : ℕ) :
    beukersMonomialIntegral r s =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s :=
  rfl

end Real

end BeukersDefinitions

section IntegrabilityAndMonomials

namespace Real

private lemma prod_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_right ha0 hb1).trans ha1

private lemma mul_mem_Ioo {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    x * y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hx.1 hy.1, (mul_lt_mul_of_pos_right hx.2 hy.1).trans_eq (one_mul y) |>.trans hy.2⟩

private lemma one_sub_one_sub_mul_pos {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - (1 - x * y) * w := by
  have hxy : 0 < x * y := mul_pos hx.1 hy.1
  have h1mw : 0 < 1 - w := sub_pos.mpr hw.2
  nlinarith [hw.1]

private lemma one_sub_one_sub_mul_pos_Icc {a z : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - (1 - a) * z := by
  linarith [mul_le_of_le_one_right (sub_pos.mpr ha.2).le hz.2, ha.1]

private lemma setIntegral_Ioo_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_Ioo_swap (f : ℝ × ℝ → ℝ)
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, f (x, y)) =
      ∫ y in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioo (0 : ℝ) 1, f (x, y) := by
  rw [Measure.volume_eq_prod] at hf
  have h1 := setIntegral_prod f hf
  have h2 := setIntegral_prod (f ∘ Prod.swap) hf.swap
  dsimp only [Function.comp_apply] at h2
  exact h1.symm.trans ((setIntegral_prod_swap _ _ f).symm.trans h2)

private lemma integrableOn_Ioo_neg_log_mul_pow (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (-Real.log x) * x ^ m) (Set.Ioo (0 : ℝ) 1) := by
  have hmul : IntervalIntegrable (fun x : ℝ ↦ -(Real.log x * x ^ m)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log'.mul_continuousOn
      (continuous_pow m).continuousOn).neg
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmul).congr_fun
    (fun x _ ↦ (neg_mul (Real.log x) (x ^ m)).symm) measurableSet_Ioo

private lemma integral_Ioo_neg_log_mul_pow (m : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (-Real.log x) * x ^ m = 1 / ((m : ℝ) + 1) ^ 2 := by
  rw [setIntegral_Ioo_eq_intervalIntegral]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦
    -(x ^ (m + 1) * Real.log x) / ((m : ℝ) + 1) + x ^ (m + 1) / ((m : ℝ) + 1) ^ 2
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F ((-Real.log x) * x ^ m) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 := (hasDerivAt_pow (m + 1) x).fun_mul (hasDerivAt_log hx0)
    have h2 := hasDerivAt_pow (m + 1) x
    refine ((h1.neg.div_const ((m : ℝ) + 1)).add (h2.div_const (((m : ℝ) + 1) ^ 2))).congr_deriv ?_
    have hpow : x ^ (m + 1) * x⁻¹ = x ^ m := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
    rw [Nat.add_sub_cancel]
    push_cast
    rw [hpow]
    field_simp [hm1]
    ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog0 : Tendsto (fun x : ℝ ↦ x ^ (m + 1) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      refine (_root_.tendsto_log_mul_rpow_nhdsGT_zero (r := (m : ℝ) + 1) (by positivity)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Set.mem_Ioi] at hx
      rw [Real.rpow_add hx, Real.rpow_natCast, Real.rpow_one, ← pow_succ]
      ring
    have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (m + 1)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow (m + 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp [pow_succ])
    simpa [F] using (hlog0.neg.div_const ((m : ℝ) + 1)).add (hpow0.div_const (((m : ℝ) + 1) ^ 2))
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 (1 / ((m : ℝ) + 1) ^ 2)) := by
    have hc : ContinuousAt F 1 := by dsimp only [F]; fun_prop (disch := norm_num)
    simpa [F] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_Ioo_neg_log_mul_pow m)) hlim0 hlim1, sub_zero]

private lemma integrableOn_Ioo_pow (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m) (Set.Ioo (0 : ℝ) 1) :=
  (continuous_pow m).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integral_Ioo_pow (m : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ m = 1 / ((m : ℝ) + 1) := by
  rw [setIntegral_Ioo_eq_intervalIntegral, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m),
    sub_zero]

private lemma integrableOn_Ioo_one_div_one_sub_mul {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun z : ℝ ↦ 1 / (1 - (1 - a) * z)) (Set.Ioo (0 : ℝ) 1) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦
    (one_sub_one_sub_mul_pos_Icc ha hz).ne'

private lemma integral_Ioo_one_div_one_sub_mul {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ z in Set.Ioo (0 : ℝ) 1, 1 / (1 - (1 - a) * z) = (-Real.log a) / (1 - a) := by
  rw [setIntegral_Ioo_eq_intervalIntegral]
  have h1ma_ne : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
  let F : ℝ → ℝ := fun z ↦ -Real.log (1 - (1 - a) * z) / (1 - a)
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 / (1 - (1 - a) * z)) z := fun z hz ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hz
    have hpos := (one_sub_one_sub_mul_pos_Icc ha hz).ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - (1 - a) * t) (-(1 - a)) z := by
      simpa using ((hasDerivAt_id z).const_mul (1 - a)).const_sub 1
    refine ((hlin.log hpos).neg.div_const (1 - a)).congr_deriv ?_
    field_simp [h1ma_ne, hpos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_Ioo_one_div_one_sub_mul ha))]
  simp only [F, mul_one, mul_zero, sub_zero, Real.log_one, neg_zero, zero_div]; ring_nf

private lemma lintegral_Ioo_one_div_one_sub_mul {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ w in Set.Ioo (0 : ℝ) 1, ‖1 / (1 - (1 - x * y) * w)‖ₑ =
      ENNReal.ofReal ((-Real.log (x * y)) / (1 - x * y)) := by
  have hxy := mul_mem_Ioo hx hy
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun w ↦ 1 / (1 - (1 - x * y) * w) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact div_nonneg zero_le_one (one_sub_one_sub_mul_pos hx hy hw).le
  have hcg : ∫⁻ w in Set.Ioo (0 : ℝ) 1, ‖1 / (1 - (1 - x * y) * w)‖ₑ =
      ∫⁻ w in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 - (1 - x * y) * w)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg zero_le_one (one_sub_one_sub_mul_pos hx hy hw).le)]
  rw [hcg, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_one_div_one_sub_mul hxy) hnn,
    integral_Ioo_one_div_one_sub_mul hxy]

private noncomputable def monomialTerm (r s k : ℕ) (p : ℝ × ℝ) : ℝ :=
  (-Real.log p.1) * p.1 ^ (r + k) * p.2 ^ (s + k) +
    p.1 ^ (r + k) * ((-Real.log p.2) * p.2 ^ (s + k))

private lemma integrableOn_monomialTerm (r s k : ℕ) :
    IntegrableOn (monomialTerm r s k) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact ((integrableOn_Ioo_neg_log_mul_pow (r + k)).mul_prod (integrableOn_Ioo_pow (s + k))).add
    ((integrableOn_Ioo_pow (r + k)).mul_prod (integrableOn_Ioo_neg_log_mul_pow (s + k)))

private lemma integral_monomialTerm (r s k : ℕ) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, monomialTerm r s k p =
      1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2) := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ (-Real.log p.1 * p.1 ^ (r + k)) * p.2 ^ (s + k))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_Ioo_neg_log_mul_pow (r + k)).mul_prod (integrableOn_Ioo_pow (s + k))
  have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ (r + k) * ((-Real.log p.2) * p.2 ^ (s + k)))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_Ioo_pow (r + k)).mul_prod (integrableOn_Ioo_neg_log_mul_pow (s + k))
  rw [show ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, monomialTerm r s k p =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        (-Real.log p.1 * p.1 ^ (r + k)) * p.2 ^ (s + k) +
          p.1 ^ (r + k) * ((-Real.log p.2) * p.2 ^ (s + k)) from rfl,
    integral_add h1 h2, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x ↦ -Real.log x * x ^ (r + k)) (fun y ↦ y ^ (s + k)),
    setIntegral_prod_mul (fun x ↦ x ^ (r + k)) (fun y ↦ -Real.log y * y ^ (s + k)),
    integral_Ioo_neg_log_mul_pow, integral_Ioo_pow, integral_Ioo_pow, integral_Ioo_neg_log_mul_pow]

private lemma summable_monomialTerm_integral (r s : ℕ) :
    Summable fun k : ℕ ↦
      1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((Harmonic.summable_one_div_nat_add_one_pow (by decide : 2 ≤ 3)).mul_left 2)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrk : (k : ℝ) + 1 ≤ ((r + k : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hsk : (k : ℝ) + 1 ≤ ((s + k : ℕ) : ℝ) + 1 := by push_cast; linarith
  have h1 : 1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) ≤
      1 / ((k : ℝ) + 1) ^ 3 := by
    rw [one_div, one_div, one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) <|
      (show ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) by ring).trans_le
        (mul_le_mul (pow_le_pow_left₀ hk1.le hrk 2) hsk hk1.le (by positivity))
  have h2 : 1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2) ≤
      1 / ((k : ℝ) + 1) ^ 3 := by
    rw [one_div, one_div, one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) <|
      (show ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 by ring).trans_le
        (mul_le_mul hrk (pow_le_pow_left₀ hk1.le hsk 2) (by positivity) (by positivity))
  linarith

private lemma lintegral_monomialKernel (r s : ℕ) :
    ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        ‖(-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s‖ₑ =
      ENNReal.ofReal (∑' k : ℕ,
        (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
          1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2))) := by
  let f : ℝ × ℝ → ℝ :=
    fun p ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s
  let μ : Measure (ℝ × ℝ) := volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hterm_nn : ∀ (k : ℕ) {p : ℝ × ℝ},
      p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → 0 ≤ monomialTerm r s k p := fun k p hp ↦ by
    have h1 : 0 ≤ -Real.log p.1 := neg_nonneg.mpr (Real.log_nonpos hp.1.1.le hp.1.2.le)
    have h2 : 0 ≤ -Real.log p.2 := neg_nonneg.mpr (Real.log_nonpos hp.2.1.le hp.2.2.le)
    dsimp only [monomialTerm]; positivity [hp.1.1.le, hp.2.1.le]
  have hcongr : ∫⁻ p, ‖f p‖ₑ ∂μ = ∫⁻ p, ∑' k : ℕ, ‖monomialTerm r s k p‖ₑ ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hm_set] with p hp
    have hxy := mul_mem_Ioo hp.1 hp.2
    have hnn : 0 ≤ f p := by
      have h1 : 0 ≤ -Real.log (p.1 * p.2) := neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le)
      have h2 : 0 < 1 - p.1 * p.2 := sub_pos.mpr hxy.2
      dsimp only [f]; positivity [hp.1.1.le, hp.2.1.le]
    have hgeom := (hasSum_geometric_of_lt_one hxy.1.le hxy.2).mul_left
      ((-Real.log (p.1 * p.2)) * p.1 ^ r * p.2 ^ s)
    rw [show (-Real.log (p.1 * p.2)) * p.1 ^ r * p.2 ^ s * (1 - p.1 * p.2)⁻¹ = f p by
      dsimp only [f]; rw [div_eq_mul_inv]; ring] at hgeom
    have hhas : HasSum (fun k ↦ monomialTerm r s k p) (f p) := hgeom.congr_fun fun k ↦ by
      dsimp only [monomialTerm]; rw [Real.log_mul hp.1.1.ne' hp.2.1.ne', mul_pow, pow_add, pow_add]
      ring
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, ← hhas.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hterm_nn k hp) hhas.summable]
    exact tsum_congr fun k ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hterm_nn k hp)]
  rw [show (∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖f p‖ₑ) = ∫⁻ p, ‖f p‖ₑ ∂μ from rfl,
    hcongr, lintegral_tsum (fun k ↦ (integrableOn_monomialTerm r s k).1.eNorm)]
  have hterm_lint : ∀ k : ℕ, ∫⁻ p, ‖monomialTerm r s k p‖ₑ ∂μ =
      ENNReal.ofReal (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2)) := fun k ↦ by
    have hnn_k : 0 ≤ᵐ[μ] monomialTerm r s k := by
      filter_upwards [ae_restrict_mem hm_set] with p hp; exact hterm_nn k hp
    have hcg : ∫⁻ p, ‖monomialTerm r s k p‖ₑ ∂μ =
        ∫⁻ p, ENNReal.ofReal (monomialTerm r s k p) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hm_set] with p hp
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hterm_nn k hp)]
    rw [hcg, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_monomialTerm r s k) hnn_k,
      integral_monomialTerm r s k]
  refine (tsum_congr hterm_lint).trans ?_
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (summable_monomialTerm_integral r s)).symm

private lemma integrableOn_monomialKernel (r s : ℕ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := fun p hp ↦ by
    have hxy := mul_mem_Ioo hp.1 hp.2
    exact ((((((continuousAt_id.fst.mul continuousAt_id.snd).log hxy.1.ne').neg.div
      (continuousAt_const.sub (continuousAt_id.fst.mul continuousAt_id.snd))
      (sub_pos.mpr hxy.2).ne').mul (continuousAt_id.fst.pow r)).mul
      (continuousAt_id.snd.pow s))).continuousWithinAt
  refine ⟨hcont.aestronglyMeasurable hm_set, ?_⟩
  change ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
    ‖(-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s‖ₑ < ⊤
  rw [lintegral_monomialKernel]
  exact ENNReal.ofReal_lt_top

private lemma beukersMonomialIntegral_eq_tsum (r s : ℕ) :
    beukersMonomialIntegral r s =
      ∑' k : ℕ,
        (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
          1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2)) := by
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)]
      fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s := by
    filter_upwards [ae_restrict_mem hm_set] with p hp
    have hxy := mul_mem_Ioo hp.1 hp.2
    have h1 : 0 ≤ -Real.log (p.1 * p.2) := neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le)
    have h2 : 0 < 1 - p.1 * p.2 := sub_pos.mpr hxy.2
    positivity [hp.1.1.le, hp.2.1.le]
  have heq_lint :
      ENNReal.ofReal (beukersMonomialIntegral r s) =
        ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          ‖(-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s‖ₑ := by
    rw [beukersMonomialIntegral_def,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_monomialKernel r s) hnn]
    refine lintegral_congr_ae ?_
    filter_upwards [hnn] with p hp
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hp]
  rw [lintegral_monomialKernel] at heq_lint
  have htsum_nn : 0 ≤ ∑' k : ℕ,
      (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2)) :=
    tsum_nonneg fun _ ↦ by positivity
  have hbm_nn : 0 ≤ beukersMonomialIntegral r s := by
    rw [beukersMonomialIntegral_def]
    exact setIntegral_nonneg hm_set fun p hp ↦ by
      have hxy := mul_mem_Ioo hp.1 hp.2
      have h1 : 0 ≤ -Real.log (p.1 * p.2) := neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le)
      have h2 : 0 < 1 - p.1 * p.2 := sub_pos.mpr hxy.2
      positivity [hp.1.1.le, hp.2.1.le]
  simpa only [ENNReal.toReal_ofReal hbm_nn, ENNReal.toReal_ofReal htsum_nn] using
    congrArg ENNReal.toReal heq_lint

/-- Symmetry of Beukers' logarithmic monomial integral: $J_{r, s} = J_{s, r}$. -/
theorem beukersMonomialIntegral_symm (r s : ℕ) :
    beukersMonomialIntegral r s = beukersMonomialIntegral s r := by
  rw [beukersMonomialIntegral_def, beukersMonomialIntegral_def, Measure.volume_eq_prod,
    ← setIntegral_prod_swap]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]; rw [mul_comm p.2 p.1]; ring

/-- Diagonal evaluation of Beukers' logarithmic monomial integral:
$J_{r, r} = 2\bigl(\mathrm{Re}\,\zeta(3) - \sum_{m=1}^r m^{-3}\bigr)$. -/
theorem beukersMonomialIntegral_self (r : ℕ) :
    beukersMonomialIntegral r r =
      2 * ((riemannZeta 3).re - ∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) ^ 3) := by
  rw [beukersMonomialIntegral_eq_tsum]
  have hterm : (fun k : ℕ ↦
      1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((r + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2)) =
      fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + (r : ℝ) + 1) ^ 3) := funext fun k ↦ by
    have hpos : (r : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hpos]; ring
  rw [hterm, tsum_mul_left, Harmonic.tsum_one_div_nat_add_pow (by decide : 2 ≤ 3) r,
    Harmonic.genHarmonic_natCast, Nat.cast_ofNat]

/-- Off-diagonal evaluation of Beukers' logarithmic monomial integral for $s < r$:
$J_{r, s} = \frac{1}{r - s} \sum_{m = s + 1}^r m^{-2}$. -/
theorem beukersMonomialIntegral_of_lt {r s : ℕ} (hsr : s < r) :
    beukersMonomialIntegral r s =
      (1 / ((r - s : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc (s + 1) r, 1 / (m : ℝ) ^ 2 := by
  rw [beukersMonomialIntegral_eq_tsum]
  have hcast : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub hsr.le
  have hdiff_ne : (r : ℝ) - (s : ℝ) ≠ 0 := by
    rw [← hcast]; exact Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hsr).ne'
  have hterm : (fun k : ℕ ↦
      1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2)) =
      fun k : ℕ ↦ (1 / ((r - s : ℕ) : ℝ)) *
        (1 / ((k : ℝ) + (s : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + (r : ℝ) + 1) ^ 2) := funext fun k ↦ by
    have h1 : (k : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
    push_cast; rw [hcast]; field_simp [hdiff_ne, h1, h2]; ring
  have hsub := ((Harmonic.hasSum_one_div_nat_add_pow (by decide : 2 ≤ 2) s).sub
    (Harmonic.hasSum_one_div_nat_add_pow (by decide : 2 ≤ 2) r)).mul_left (1 / ((r - s : ℕ) : ℝ))
  rw [hterm, hsub.tsum_eq]
  congr 1
  have hIcc : Finset.Icc 1 r = Finset.Icc 1 s ∪ Finset.Icc (s + 1) r := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) r) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by rw [Finset.mem_Icc] at hm1 hm2; omega
  rw [show ((riemannZeta ((2 : ℕ) : ℂ)).re - Harmonic.genHarmonic s ((2 : ℕ) : ℝ)) -
      ((riemannZeta ((2 : ℕ) : ℂ)).re - Harmonic.genHarmonic r ((2 : ℕ) : ℝ)) =
      Harmonic.genHarmonic r ((2 : ℕ) : ℝ) - Harmonic.genHarmonic s ((2 : ℕ) : ℝ) by ring,
    Harmonic.genHarmonic_natCast, Harmonic.genHarmonic_natCast, hIcc, Finset.sum_union hdisj,
    add_sub_cancel_left]

/-- Off-diagonal evaluation of Beukers' logarithmic monomial integral for $r < s$:
$J_{r, s} = \frac{1}{s - r} \sum_{m = r + 1}^s m^{-2}$. -/
theorem beukersMonomialIntegral_of_gt {r s : ℕ} (hrs : r < s) :
    beukersMonomialIntegral r s =
      (1 / ((s - r : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc (r + 1) s, 1 / (m : ℝ) ^ 2 := by
  rw [beukersMonomialIntegral_symm, beukersMonomialIntegral_of_lt hrs]

private lemma integrableOn_kernel_two_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun p : ℝ × ℝ ↦ 1 / (1 - (1 - x * p.1) * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ 1 / (1 - (1 - x * p.1) * p.2)
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hcont : ContinuousOn f (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
      (one_sub_one_sub_mul_pos hx hp.1 hp.2).ne'
  have hf_meas :
      AEStronglyMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
    hcont.aestronglyMeasurable hm_set
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx.2
  let bound : ℝ → ℝ := fun y ↦ (-Real.log x - Real.log y) / (1 - x)
  have hbound_int : IntegrableOn bound (Set.Ioo (0 : ℝ) 1) := by
    have hlog : IntervalIntegrable (fun y : ℝ ↦ (-Real.log x - Real.log y) * (1 - x)⁻¹)
        volume 0 1 :=
      (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log').mul_const (1 - x)⁻¹
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hlog).congr_fun
      (fun _ _ ↦ (div_eq_mul_inv _ _).symm) measurableSet_Ioo
  have hbound_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] bound := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact div_nonneg (add_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))
      (neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le))) h1mx_pos.le
  have hf_aem : AEMeasurable (fun p : ℝ × ℝ ↦ ‖f p‖ₑ)
      ((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    rw [← Measure.volume_eq_prod]; exact hf_meas.eNorm
  have hlint_le : ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖f p‖ₑ ≤
      ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (bound y) := by
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hf_aem]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [lintegral_Ioo_one_div_one_sub_mul hx hy]
    apply ENNReal.ofReal_le_ofReal
    have hxy := mul_mem_Ioo hx hy
    have hlog_eq : -Real.log (x * y) = -Real.log x - Real.log y := by
      rw [Real.log_mul hx.1.ne' hy.1.ne']; ring
    have hlog_nn : 0 ≤ -Real.log (x * y) := neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le)
    rw [hlog_eq]
    exact div_le_div_of_nonneg_left (by linarith) h1mx_pos
      (by linarith [mul_le_of_le_one_right hx.1.le hy.2.le])
  refine ⟨hf_meas, ?_⟩
  change ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖f p‖ₑ < ⊤
  refine lt_of_le_of_lt hlint_le ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hbound_int hbound_nn]
  exact ENNReal.ofReal_lt_top

private lemma integrableOn_of_le_kernel_two {x C : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hf_bd : ∀ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      |f q| ≤ C / (1 - (1 - x * q.1) * q.2)) :
    IntegrableOn f (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  refine ((integrableOn_kernel_two_of_mem_Ioo hx).const_mul C).mono'
    (hf_cont.aestronglyMeasurable hm_set) ?_
  filter_upwards [ae_restrict_mem hm_set] with q hq
  rw [Real.norm_eq_abs]; exact (hf_bd q hq).trans_eq (by ring)

private lemma integrableOn_beukersKernel_three_left :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ 1 / (1 - (1 - p.1.1 * p.1.2) * p.2))
      ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ 1 / (1 - (1 - p.1.1 * p.1.2) * p.2)
  let s₃ : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have hcont : ContinuousOn f s₃ := ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
    (one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2).ne'
  have hf_meas : AEStronglyMeasurable f (volume.restrict s₃) := hcont.aestronglyMeasurable hm_set
  have hf_aem :
      AEMeasurable (fun p : (ℝ × ℝ) × ℝ ↦ ‖f p‖ₑ) ((volume.prod volume).restrict s₃) := by
    rw [← Measure.volume_eq_prod]; exact hf_meas.eNorm
  have hk0 : IntegrableOn (fun q : ℝ × ℝ ↦ (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    simpa only [pow_zero, mul_one] using integrableOn_monomialKernel 0 0
  have hlint_eq : ∫⁻ p in s₃, ‖f p‖ₑ =
      ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        ‖(-Real.log (q.1 * q.2)) / (1 - q.1 * q.2)‖ₑ := by
    rw [show s₃ = (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1 from rfl,
      Measure.volume_eq_prod, setLIntegral_prod _ hf_aem]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    have hxy := mul_mem_Ioo hq.1 hq.2
    rw [lintegral_Ioo_one_div_one_sub_mul hq.1 hq.2, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le))
        (sub_pos.mpr hxy.2).le)]
  refine ⟨hf_meas, ?_⟩
  change ∫⁻ p in s₃, ‖f p‖ₑ < ⊤
  rw [hlint_eq]
  exact hk0.2

private lemma beukersIntegrand_le_kernel (n : ℕ) {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
        (1 - (1 - x * y) * w) ^ (n + 1) ≤
      1 / (1 - (1 - x * y) * w) := by
  have hden := one_sub_one_sub_mul_pos hx hy hw
  have hnum_nn : 0 ≤ x * (1 - x) * y * (1 - y) * w * (1 - w) := by
    positivity [hx.1.le, (sub_pos.mpr hx.2).le, hy.1.le, (sub_pos.mpr hy.2).le, hw.1.le,
      (sub_pos.mpr hw.2).le]
  have hratio_le : x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ≤ 1 := by
    rw [div_le_one hden]
    have hx1 : x * (1 - x) ≤ 1 := prod_le_one hx.1.le hx.2.le (by linarith [hx.1])
    have hy1 : y * (1 - y) ≤ 1 := prod_le_one hy.1.le hy.2.le (by linarith [hy.1])
    have hxy1 : x * (1 - x) * (y * (1 - y)) ≤ 1 :=
      prod_le_one (mul_nonneg hx.1.le (sub_pos.mpr hx.2).le) hx1 hy1
    have hprod_le : x * (1 - x) * y * (1 - y) * w ≤ 1 := by
      have hw1 := prod_le_one (by positivity [hx.1.le, (sub_pos.mpr hx.2).le, hy.1.le,
        (sub_pos.mpr hy.2).le]) hxy1 hw.2.le
      linarith
    calc x * (1 - x) * y * (1 - y) * w * (1 - w)
        ≤ 1 * (1 - w) := mul_le_mul_of_nonneg_right hprod_le (sub_pos.mpr hw.2).le
      _ ≤ 1 - (1 - x * y) * w := by nlinarith [mul_pos hx.1 hy.1, hw.1]
  have hde :
      x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
          (1 - (1 - x * y) * w) ^ (n + 1) =
        (x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w)) ^ n *
          (1 / (1 - (1 - x * y) * w)) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, pow_succ]
    field_simp [hden.ne']
  rw [hde]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_one₀ (div_nonneg hnum_nn hden.le) hratio_le)
    (div_nonneg zero_le_one hden.le)).trans_eq (one_mul _)

private lemma integrableOn_beukersIntegrand_three_left (n : ℕ) :
    IntegrableOn
      (fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1))
      ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let s₃ : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have hf_cont : ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) s₃ :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
      pow_ne_zero (n + 1) (one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2).ne'
  refine integrableOn_beukersKernel_three_left.mono' (hf_cont.aestronglyMeasurable hm_set) ?_
  filter_upwards [ae_restrict_mem hm_set] with p hp
  have hden := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
  have hnn : 0 ≤ p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n *
      (1 - p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
    positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le, (sub_pos.mpr hp.1.2.2).le,
      hp.2.1.le, (sub_pos.mpr hp.2.2).le]
  rw [Real.norm_of_nonneg hnn]
  exact beukersIntegrand_le_kernel n hp.1.1 hp.1.2 hp.2

private lemma beukersIntegral_eq_setIntegral_prod_left (n : ℕ) :
    beukersIntegral n =
      ∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1,
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
  have h3 : IntegrableOn
      (fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1))
      ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrableOn_beukersIntegrand_three_left n
  have h2 : IntegrableOn
      (fun q : ℝ × ℝ ↦ ∫ w in Set.Ioo (0 : ℝ) 1,
        q.1 ^ n * (1 - q.1) ^ n * q.2 ^ n * (1 - q.2) ^ n * w ^ n * (1 - w) ^ n /
          (1 - (1 - q.1 * q.2) * w) ^ (n + 1))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    have h3' := h3
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h3'
    have hl := h3'.integral_prod_left
    dsimp only at hl
    rwa [← Measure.volume_eq_prod]
  have h23 := setIntegral_prod
    (fun p : (ℝ × ℝ) × ℝ ↦
      p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
        (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) h3
  have h12 := setIntegral_prod
    (fun q : ℝ × ℝ ↦ ∫ w in Set.Ioo (0 : ℝ) 1,
      q.1 ^ n * (1 - q.1) ^ n * q.2 ^ n * (1 - q.2) ^ n * w ^ n * (1 - w) ^ n /
        (1 - (1 - q.1 * q.2) * w) ^ (n + 1)) h2
  dsimp only at h23 h12
  rw [beukersIntegral_def]
  exact h12.symm.trans h23.symm

/-- Base evaluation of Beukers' integral at $n = 0$: $I_0 = 2\,\mathrm{Re}\,\zeta(3)$. -/
theorem beukersIntegral_zero : beukersIntegral 0 = 2 * (riemannZeta 3).re := by
  rw [beukersIntegral_def]
  have houter :
      (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
        x ^ 0 * (1 - x) ^ 0 * y ^ 0 * (1 - y) ^ 0 * w ^ 0 * (1 - w) ^ 0 /
          (1 - (1 - x * y) * w) ^ (0 + 1)) =
        ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
          (-Real.log (x * y)) / (1 - x * y) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    simpa only [pow_zero, one_mul, zero_add, pow_one] using
      integral_Ioo_one_div_one_sub_mul (mul_mem_Ioo hx hy)
  have hk0 : IntegrableOn (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [pow_zero, mul_one] using integrableOn_monomialKernel 0 0
  rw [houter, ← setIntegral_prod _ hk0, ← Measure.volume_eq_prod]
  have h00 := beukersMonomialIntegral_self 0
  rw [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, sub_zero,
    beukersMonomialIntegral_def] at h00
  rw [← h00]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ by
    rw [pow_zero, pow_zero, mul_one, mul_one]

/-- Strict positivity of Beukers' triple integral: $0 < I_n$ for all $n \in \mathbb{N}$. -/
theorem beukersIntegral_pos (n : ℕ) : 0 < beukersIntegral n := by
  rw [beukersIntegral_eq_setIntegral_prod_left]
  let s₃ : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict s₃]
      fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
    filter_upwards [ae_restrict_mem hm_set] with p hp
    have hden := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
    positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le, (sub_pos.mpr hp.1.2.2).le,
      hp.2.1.le, (sub_pos.mpr hp.2.2).le]
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (integrableOn_beukersIntegrand_three_left n)]
  have hsub : s₃ ⊆ Function.support
      (fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) := fun p hp ↦ by
    have hden := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
    have hpos : 0 < p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n *
        (1 - p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
      positivity [hp.1.1.1, sub_pos.mpr hp.1.1.2, hp.1.2.1, sub_pos.mpr hp.1.2.2,
        hp.2.1, sub_pos.mpr hp.2.2]
    exact hpos.ne'
  rw [Set.inter_eq_self_of_subset_right hsub, show s₃ =
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1 from rfl,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]
  exact zero_lt_one

end Real

end IntegrabilityAndMonomials

section PointwiseAndUpperBound

namespace Real

/-- Elementary pointwise ratio bound on $(0, 1)^3$:
$\frac{x(1 - x) y(1 - y) w(1 - w)}{1 - (1 - x y) w} \le (\sqrt{2} - 1)^4$. -/
theorem beukersIntegrand_ratio_le {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ≤
      (Real.sqrt 2 - 1) ^ 4 := by
  let u : ℝ := Real.sqrt (x * y)
  have hxy_pos : 0 < x * y := mul_pos hx.1 hy.1
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hxy_pos
  have hu_sq : u ^ 2 = x * y := Real.sq_sqrt hxy_pos.le
  have h1pw_pos : 0 < 1 + u := by linarith
  have hden := one_sub_one_sub_mul_pos hx hy hw
  have hw_bound : w * (1 - w) / (1 - (1 - x * y) * w) ≤ (1 + u)⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ hden (pow_pos h1pw_pos 2), one_mul]
    have hid : (1 - (1 - x * y) * w) - w * (1 - w) * (1 + u) ^ 2 = ((1 - w) - u * w) ^ 2 := by
      rw [← hu_sq]; ring
    linarith [sq_nonneg ((1 - w) - u * w)]
  have hxy_bound : (1 - x) * (1 - y) ≤ (1 - u) ^ 2 := by
    have hdiff : (1 - u) ^ 2 - (1 - x) * (1 - y) = (Real.sqrt x - Real.sqrt y) ^ 2 := by
      calc (1 - u) ^ 2 - (1 - x) * (1 - y)
          = 1 - 2 * u + u ^ 2 - (1 - x - y + x * y) := by ring
        _ = x + y - 2 * u := by rw [hu_sq]; ring
        _ = Real.sqrt x ^ 2 + Real.sqrt y ^ 2 - 2 * (Real.sqrt x * Real.sqrt y) := by
            rw [Real.sq_sqrt hx.1.le, Real.sq_sqrt hy.1.le, ← Real.sqrt_mul hx.1.le y]
        _ = (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
    linarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
  have hu_le1 : u < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using (mul_mem_Ioo hx hy).2)
  have hu_rat : u * (1 - u) / (1 + u) ≤ (Real.sqrt 2 - 1) ^ 2 := by
    rw [div_le_iff₀ h1pw_pos]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hid : (Real.sqrt 2 - 1) ^ 2 * (1 + u) - u * (1 - u) = (u - (Real.sqrt 2 - 1)) ^ 2 := by
      calc (Real.sqrt 2 - 1) ^ 2 * (1 + u) - u * (1 - u)
          = (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1) * (1 + u) - u + u ^ 2 := by ring
        _ = (3 - 2 * Real.sqrt 2) * (1 + u) - u + u ^ 2 := by rw [hsq2]; ring
        _ = u ^ 2 - 2 * (Real.sqrt 2 - 1) * u + (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1) := by
            rw [hsq2]; ring
        _ = (u - (Real.sqrt 2 - 1)) ^ 2 := by ring
    linarith [sq_nonneg (u - (Real.sqrt 2 - 1))]
  have hu_rat_sq : (u * (1 - u) / (1 + u)) ^ 2 ≤ (Real.sqrt 2 - 1) ^ 4 := by
    have hnn : 0 ≤ u * (1 - u) / (1 + u) :=
      div_nonneg (mul_nonneg hu_pos.le (sub_pos.mpr hu_le1).le) h1pw_pos.le
    calc (u * (1 - u) / (1 + u)) ^ 2
        ≤ ((Real.sqrt 2 - 1) ^ 2) ^ 2 := pow_le_pow_left₀ hnn hu_rat 2
      _ = (Real.sqrt 2 - 1) ^ 4 := by ring
  have hmain : x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ≤
      (u * (1 - u) / (1 + u)) ^ 2 := by
    have h1 : u ^ 2 * ((1 - x) * (1 - y)) ≤ u ^ 2 * (1 - u) ^ 2 :=
      mul_le_mul_of_nonneg_left hxy_bound (sq_nonneg u)
    have h3 : 0 ≤ w * (1 - w) / (1 - (1 - x * y) * w) :=
      div_nonneg (mul_nonneg hw.1.le (sub_pos.mpr hw.2).le) hden.le
    calc x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w)
        = (u ^ 2 * ((1 - x) * (1 - y))) * (w * (1 - w) / (1 - (1 - x * y) * w)) := by
            rw [hu_sq]; ring
      _ ≤ (u ^ 2 * (1 - u) ^ 2) * (1 + u)⁻¹ ^ 2 :=
            mul_le_mul h1 hw_bound h3 (mul_nonneg (sq_nonneg u) (sq_nonneg (1 - u)))
      _ = (u * (1 - u) / (1 + u)) ^ 2 := by rw [div_pow, mul_pow, inv_pow, div_eq_mul_inv]
  exact hmain.trans hu_rat_sq

/-- Elementary base bound on $(0, 1)^3$:
$\frac{x(1 - x) y(1 - y) w(1 - w)}{(1 - (1 - x y) w)^2} \le \frac{1}{4}$. -/
theorem beukersIntegrand_base_le {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ^ 2 ≤ 1 / 4 := by
  have hden := one_sub_one_sub_mul_pos hx hy hw
  rw [div_le_div_iff₀ (pow_pos hden 2) (by norm_num : (0 : ℝ) < 4)]
  have hprod : (1 - x) * (1 - y) ≤ 1 :=
    prod_le_one (sub_pos.mpr hx.2).le (by linarith [hx.1]) (by linarith [hy.1])
  have h4ab : 4 * ((1 - w) * (x * y * w)) ≤ (1 - (1 - x * y) * w) ^ 2 := by
    have hid : (1 - (1 - x * y) * w) ^ 2 - 4 * ((1 - w) * (x * y * w)) =
        ((1 - w) - x * y * w) ^ 2 := by ring
    linarith [sq_nonneg ((1 - w) - x * y * w)]
  have hnn : 0 ≤ (1 - w) * (x * y * w) := by
    positivity [(sub_pos.mpr hw.2).le, hx.1.le, hy.1.le, hw.1.le]
  calc x * (1 - x) * y * (1 - y) * w * (1 - w) * 4
      = 4 * (((1 - x) * (1 - y)) * ((1 - w) * (x * y * w))) := by ring
    _ ≤ 4 * (1 * ((1 - w) * (x * y * w))) := by nlinarith [hprod, hnn]
    _ ≤ 1 * (1 - (1 - x * y) * w) ^ 2 := by linarith [h4ab]

private lemma beukersIntegrand_factor {n : ℕ} (hn : 1 ≤ n) (x y w d : ℝ) :
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n / d ^ (n + 1) =
      (x * (1 - x) * y * (1 - y) * w * (1 - w) / d) ^ (n - 1) *
        (x * (1 - x) * y * (1 - y) * w * (1 - w) / d ^ 2) := by
  cases n with
  | zero => omega
  | succ m =>
    have hnum :
        x ^ (m + 1) * (1 - x) ^ (m + 1) * y ^ (m + 1) * (1 - y) ^ (m + 1) *
            w ^ (m + 1) * (1 - w) ^ (m + 1) =
          (x * (1 - x) * y * (1 - y) * w * (1 - w)) ^ m *
            (x * (1 - x) * y * (1 - y) * w * (1 - w)) := by
      rw [← pow_succ]; repeat rw [mul_pow]
    rw [Nat.succ_sub_one, hnum, show m + 1 + 1 = m + 2 by rfl, pow_add d m 2,
      div_pow, div_mul_div_comm]

/-- Exponential decay upper bound on Beukers' integral for $n \ge 1$:
$I_n \le \frac{1}{4}(\sqrt{2} - 1)^{4(n - 1)}$. -/
theorem beukersIntegral_le {n : ℕ} (hn : 1 ≤ n) :
    beukersIntegral n ≤ 1 / 4 * (Real.sqrt 2 - 1) ^ (4 * (n - 1)) := by
  rw [beukersIntegral_eq_setIntegral_prod_left]
  let s₃ : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  let C : ℝ := 1 / 4 * (Real.sqrt 2 - 1) ^ (4 * (n - 1))
  have hvol : volume s₃ = 1 := by
    rw [show s₃ = (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1 from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]
  have hC_int : IntegrableOn (fun _ : (ℝ × ℝ) × ℝ ↦ C) s₃ := by
    rw [integrableOn_const_iff]; right; rw [hvol]; exact ENNReal.one_lt_top
  have hmono : ∫ p in s₃,
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) ≤ ∫ _ in s₃, C := by
    refine setIntegral_mono_on (integrableOn_beukersIntegrand_three_left n) hC_int hm_set
      fun p hp ↦ ?_
    have hden := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
    have hr_nn : 0 ≤ p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
        (1 - (1 - p.1.1 * p.1.2) * p.2) := by
      positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le, (sub_pos.mpr hp.1.2.2).le,
        hp.2.1.le, (sub_pos.mpr hp.2.2).le, hden.le]
    have hb_nn : 0 ≤ p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
        (1 - (1 - p.1.1 * p.1.2) * p.2) ^ 2 := by
      positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le, (sub_pos.mpr hp.1.2.2).le,
        hp.2.1.le, (sub_pos.mpr hp.2.2).le, hden.le]
    rw [beukersIntegrand_factor hn]
    calc (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
            (1 - (1 - p.1.1 * p.1.2) * p.2)) ^ (n - 1) *
          (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
            (1 - (1 - p.1.1 * p.1.2) * p.2) ^ 2)
        ≤ ((Real.sqrt 2 - 1) ^ 4) ^ (n - 1) * (1 / 4) :=
          mul_le_mul (pow_le_pow_left₀ hr_nn (beukersIntegrand_ratio_le hp.1.1 hp.1.2 hp.2) _)
            (beukersIntegrand_base_le hp.1.1 hp.1.2 hp.2) hb_nn (by positivity)
      _ = C := by rw [← pow_mul]; dsimp [C]; ring
  exact hmono.trans_eq <| by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, ENNReal.toReal_one, one_mul]

end Real

end PointwiseAndUpperBound

section PolynomialIntegralRepresentation

namespace Real

private lemma map_iterate_derivative_intCast (k : ℕ) (p : ℤ[X]) :
    (Polynomial.derivative^[k] p).map (Int.castRingHom ℝ) =
      Polynomial.derivative^[k] (p.map (Int.castRingHom ℝ)) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply]; rw [ih, Polynomial.derivative_map]

private lemma factorial_mul_aeval_shiftedLegendre (n : ℕ) (t : ℝ) :
    (n.factorial : ℝ) * Polynomial.aeval t (Polynomial.shiftedLegendre n) =
      (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval t := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, Polynomial.map_natCast, map_iterate_derivative_intCast,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X] at h
  have hev := congrArg (Polynomial.eval t) h
  rw [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_map,
    ← algebraMap_int_eq ℝ] at hev
  simpa only [Polynomial.aeval_def] using hev

private lemma exists_mul_eq_iterate_derivative_X_pow_one_sub_pow :
    ∀ (k n : ℕ), k ≤ n →
      ∃ r : ℝ[X], Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n) =
        Polynomial.X ^ (n - k) * (1 - Polynomial.X) ^ (n - k) * r
  | 0, _, _ => ⟨1, by simp⟩
  | k + 1, n, hk => by
    obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_X_pow_one_sub_pow k n (Nat.le_of_succ_le hk)
    set u : ℕ := n - (k + 1)
    refine ⟨((Polynomial.C ((u + 1 : ℕ) : ℝ) * (1 - Polynomial.X) -
        Polynomial.C ((u + 1 : ℕ) : ℝ) * Polynomial.X) * r +
        Polynomial.X * (1 - Polynomial.X) * r.derivative), ?_⟩
    rw [Function.iterate_succ_apply', hr, show n - k = u + 1 by omega]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, mul_one, mul_neg,
      Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    ring

private lemma eval_iterate_derivative_endpoints {n k : ℕ} (hk : k < n) :
    (Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval 0 = 0 ∧
      (Polynomial.derivative^[k] (Polynomial.X ^ n *
        (1 - Polynomial.X : ℝ[X]) ^ n)).eval 1 = 0 := by
  obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_X_pow_one_sub_pow k n hk.le
  constructor <;> simp [hr, zero_pow (by omega : n - k ≠ 0)]

private lemma hasDerivAt_neg_one_pow_factorial_inv {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun s : ℝ ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * a ^ m / (c + a * s) ^ (m + 1))
      ((-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) * a ^ (m + 1) / (c + a * t) ^ (m + 2)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c + a * s) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_add c
  have hinv := ((hlin.fun_pow (m + 1)).inv (pow_ne_zero (m + 1) (by positivity))).const_mul
    ((-1 : ℝ) ^ m * (m.factorial : ℝ) * a ^ m)
  refine hinv.congr_deriv ?_
  have hbase : c + a * t ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ) m, pow_succ a m]
  push_cast; field_simp [hbase]; ring

private lemma ibp_rodrigues_step {n : ℕ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ m ≤ n,
      ∫ t in (0 : ℝ)..1,
          (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n).eval t *
            ((-1 : ℝ) ^ n * (n.factorial : ℝ) * a ^ n / (c + a * t) ^ (n + 1)) =
        (-1 : ℝ) ^ m * ∫ t in (0 : ℝ)..1,
          (Polynomial.derivative^[m] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval t *
            ((-1 : ℝ) ^ (n - m) * ((n - m).factorial : ℝ) * a ^ (n - m) /
              (c + a * t) ^ (n - m + 1))
  | 0, _ => by simp
  | m + 1, hm => by
    rw [ibp_rodrigues_step ha hc m (Nat.le_of_succ_le hm)]
    let q : ℝ[X] := Polynomial.derivative^[m] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)
    let k : ℕ := n - (m + 1)
    let v : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) * a ^ k / (c + a * t) ^ (k + 1)
    let v' : ℝ → ℝ := fun t ↦
      (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * a ^ (k + 1) / (c + a * t) ^ (k + 2)
    have hv' : IntervalIntegrable v' volume 0 1 := ContinuousOn.intervalIntegrable <|
      ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact pow_ne_zero (k + 2) (by nlinarith [ht.1] : c + a * t ≠ 0)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ Polynomial.hasDerivAt q t)
      (fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact hasDerivAt_neg_one_pow_factorial_inv ha hc k ht.1)
      ((by fun_prop : Continuous fun t : ℝ ↦ q.derivative.eval t).intervalIntegrable 0 1) hv'
    have hend := eval_iterate_derivative_endpoints (by omega : m < n)
    rw [hend.1, hend.2, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hv'_eq : (fun t ↦ q.eval t * v' t) =
        fun t ↦ (Polynomial.derivative^[m]
            (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval t *
          ((-1 : ℝ) ^ (n - m) * ((n - m).factorial : ℝ) * a ^ (n - m) /
            (c + a * t) ^ (n - m + 1)) := by
      ext t; dsimp only [v', q, k]
      rw [show n - m = n - (m + 1) + 1 by omega,
        show n - (m + 1) + 2 = n - (m + 1) + 1 + 1 by omega]
    have hv_eq : (fun t ↦ q.derivative.eval t * v t) =
        fun t ↦ (Polynomial.derivative^[m + 1]
          (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval t *
            ((-1 : ℝ) ^ (n - (m + 1)) * ((n - (m + 1)).factorial : ℝ) * a ^ (n - (m + 1)) /
              (c + a * t) ^ (n - (m + 1) + 1)) := by
      ext t; simp only [v, k, q, Function.iterate_succ_apply']
    rw [← hv'_eq, hibp, hv_eq, pow_succ (-1 : ℝ) m]; ring

private lemma integral_pow_mul_one_sub_pow_div_add_mul {n : ℕ} {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    ∫ t in Set.Ioo (0 : ℝ) 1, a ^ n * t ^ n * (1 - t) ^ n / (c + a * t) ^ (n + 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval t (Polynomial.shiftedLegendre n) / (c + a * t) := by
  rw [setIntegral_Ioo_eq_intervalIntegral, setIntegral_Ioo_eq_intervalIntegral]
  have hibp := ibp_rodrigues_step (n := n) ha hc n le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add,
    pow_one] at hibp
  have hlhs :
      ∫ t in (0 : ℝ)..1,
          (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n).eval t *
            ((-1 : ℝ) ^ n * (n.factorial : ℝ) * a ^ n / (c + a * t) ^ (n + 1)) =
        ((-1 : ℝ) ^ n * (n.factorial : ℝ)) *
          ∫ t in (0 : ℝ)..1, a ^ n * t ^ n * (1 - t) ^ n / (c + a * t) ^ (n + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one]; ring
  have hrhs :
      (-1 : ℝ) ^ n *
          ∫ t in (0 : ℝ)..1,
            (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval t *
              (1 / (c + a * t)) =
        ((-1 : ℝ) ^ n * (n.factorial : ℝ)) *
          ∫ t in (0 : ℝ)..1, Polynomial.aeval t (Polynomial.shiftedLegendre n) / (c + a * t) := by
    rw [← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ n),
      ← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ n * (n.factorial : ℝ))]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← factorial_mul_aeval_shiftedLegendre]; ring
  rw [hlhs, hrhs] at hibp
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hibp

private lemma integral_one_sub_pow_div_eq_subst (n : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ w in Set.Ioo (0 : ℝ) 1, (1 - w) ^ n / (1 - (1 - a) * w) =
      ∫ z in Set.Ioo (0 : ℝ) 1, a ^ n * z ^ n / (1 - (1 - a) * z) ^ (n + 1) := by
  rw [setIntegral_Ioo_eq_intervalIntegral, setIntegral_Ioo_eq_intervalIntegral]
  let φ : ℝ → ℝ := fun z ↦ (1 - z) / (1 - (1 - a) * z)
  let φ' : ℝ → ℝ := fun z ↦ -a / (1 - (1 - a) * z) ^ 2
  let g : ℝ → ℝ := fun w ↦ (1 - w) ^ n / (1 - (1 - a) * w)
  have hderiv : ∀ z ∈ [[(0 : ℝ), 1]], HasDerivAt φ (φ' z) z := fun z hz ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hz
    have hpos := (one_sub_one_sub_mul_pos_Icc ha hz).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - (1 - a) * t) (-(1 - a)) z := by
      simpa using ((hasDerivAt_id z).const_mul (1 - a)).const_sub 1
    refine (hnum.div hden hpos).congr_deriv ?_; dsimp only [φ']; field_simp [hpos]; ring
  have hcont_φ' : ContinuousOn φ' [[(0 : ℝ), 1]] :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hz
      exact pow_ne_zero 2 (one_sub_one_sub_mul_pos_Icc ha hz).ne'
  have hcont_g : ContinuousOn g (φ '' [[(0 : ℝ), 1]]) := by
    refine ContinuousOn.mono (s := Set.Icc (0 : ℝ) 1)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦
        (one_sub_one_sub_mul_pos_Icc ha hw).ne') ?_
    rintro w ⟨z, hz, rfl⟩
    rw [Set.uIcc_of_le zero_le_one] at hz
    have hpos := one_sub_one_sub_mul_pos_Icc ha hz
    exact ⟨div_nonneg (sub_nonneg.mpr hz.2) hpos.le,
      (div_le_one hpos).mpr (by nlinarith [ha.1, hz.1])⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_φ' hcont_g
  rw [show φ 0 = 1 by simp [φ], show φ 1 = 0 by simp [φ],
    intervalIntegral.integral_symm 0 1] at hsub
  have heq : (∫ z in (0 : ℝ)..1, -(g (φ z) * φ' z)) =
      ∫ z in (0 : ℝ)..1, a ^ n * z ^ n / (1 - (1 - a) * z) ^ (n + 1) := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hz
    have hpos := (one_sub_one_sub_mul_pos_Icc ha hz).ne'
    have h1m : 1 - φ z = a * z / (1 - (1 - a) * z) := by
      dsimp only [φ]; rw [one_sub_div hpos]; ring
    have h1ma : 1 - (1 - a) * φ z = a / (1 - (1 - a) * z) := by
      dsimp only [φ]; rw [mul_div_assoc', one_sub_div hpos]; ring
    dsimp only [g, φ']
    rw [h1m, h1ma, div_pow, mul_pow, pow_succ]; field_simp [hpos, ha.1.ne']; ring
  rw [← heq, intervalIntegral.integral_neg]
  simp only [Function.comp_apply] at hsub
  dsimp only [g] at hsub ⊢
  linarith [hsub]

private lemma shiftedLegendre_bounded_on_Ioo (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Polynomial.aeval t (Polynomial.shiftedLegendre n)| ≤ C := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩)
    (Polynomial.continuous_aeval (Polynomial.shiftedLegendre n)).abs.continuousOn
  exact ⟨|Polynomial.aeval t₀ (Polynomial.shiftedLegendre n)|, abs_nonneg _,
    fun _ ht ↦ ht₀ (Set.Ioo_subset_Icc_self ht)⟩

private lemma abs_H_le_kernel (n : ℕ) {C x y z : ℝ}
    (hC : |Polynomial.aeval y (Polynomial.shiftedLegendre n)| ≤ C)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    |x ^ n * (1 - x) ^ n * y ^ n * z ^ n * Polynomial.aeval y (Polynomial.shiftedLegendre n) /
        (1 - (1 - x * y) * z) ^ (n + 1)| ≤
      C / (1 - (1 - x * y) * z) := by
  have hpos := one_sub_one_sub_mul_pos hx hy hz
  have hpow : (x * y * z / (1 - (1 - x * y) * z)) ^ n ≤ 1 :=
    pow_le_one₀ (div_nonneg (mul_nonneg (mul_pos hx.1 hy.1).le hz.1.le) hpos.le)
      ((div_le_one hpos).mpr (by linarith [hz.2]))
  have h1mx : |(1 - x) ^ n| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (sub_pos.mpr hx.2).le n)]
    exact pow_le_one₀ (sub_pos.mpr hx.2).le (by linarith [hx.1])
  have hde :
      |x ^ n * (1 - x) ^ n * y ^ n * z ^ n * Polynomial.aeval y (Polynomial.shiftedLegendre n) /
          (1 - (1 - x * y) * z) ^ (n + 1)| =
        (|(1 - x) ^ n| * |Polynomial.aeval y (Polynomial.shiftedLegendre n)| *
          (x * y * z / (1 - (1 - x * y) * z)) ^ n) / (1 - (1 - x * y) * z) := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hpos (n + 1)),
      abs_of_nonneg (pow_nonneg hx.1.le n), abs_of_nonneg (pow_nonneg hy.1.le n),
      abs_of_nonneg (pow_nonneg hz.1.le n), div_pow, mul_pow, mul_pow, pow_succ]
    field_simp [hpos.ne']
  rw [hde]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have h1C : |(1 - x) ^ n| * |Polynomial.aeval y (Polynomial.shiftedLegendre n)| ≤ 1 * C :=
    mul_le_mul h1mx hC (abs_nonneg _) zero_le_one
  have hpow_nn : 0 ≤ (x * y * z / (1 - (1 - x * y) * z)) ^ n :=
    pow_nonneg (div_nonneg (mul_nonneg (mul_pos hx.1 hy.1).le hz.1.le) hpos.le) n
  calc |(1 - x) ^ n| * |Polynomial.aeval y (Polynomial.shiftedLegendre n)| *
        (x * y * z / (1 - (1 - x * y) * z)) ^ n
      ≤ (1 * C) * 1 :=
        mul_le_mul h1C hpow hpow_nn
          ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h1C)
    _ = C := by ring

private lemma integrableOn_kernel_mul_shiftedLegendre (n : ℕ) :
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2) *
          Polynomial.aeval q.1 (Polynomial.shiftedLegendre n) *
          Polynomial.aeval q.2 (Polynomial.shiftedLegendre n))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨C, _, hC⟩ := shiftedLegendre_bounded_on_Ioo n
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hk0 : IntegrableOn (fun q : ℝ × ℝ ↦ (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    simpa only [pow_zero, mul_one] using integrableOn_monomialKernel 0 0
  have hcont : ContinuousOn
      (fun q : ℝ × ℝ ↦ (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2) *
        Polynomial.aeval q.1 (Polynomial.shiftedLegendre n) *
        Polynomial.aeval q.2 (Polynomial.shiftedLegendre n))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := fun q hq ↦ by
    have hxy := mul_mem_Ioo hq.1 hq.2
    exact ((((continuousAt_id.fst.mul continuousAt_id.snd).log hxy.1.ne').neg.div
      (continuousAt_const.sub (continuousAt_id.fst.mul continuousAt_id.snd))
      (sub_pos.mpr hxy.2).ne').mul
      ((Polynomial.continuous_aeval _).continuousAt.comp continuousAt_id.fst)).mul
      ((Polynomial.continuous_aeval _).continuousAt.comp continuousAt_id.snd) |>.continuousWithinAt
  refine (hk0.const_mul (C * C)).mono' (hcont.aestronglyMeasurable hm_set) ?_
  filter_upwards [ae_restrict_mem hm_set] with q hq
  have hxy := mul_mem_Ioo hq.1 hq.2
  have hlog_nn : 0 ≤ -Real.log (q.1 * q.2) := neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le)
  have hden_pos : 0 < 1 - q.1 * q.2 := sub_pos.mpr hxy.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlog_nn hden_pos.le)]
  calc (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2) *
        |Polynomial.aeval q.1 (Polynomial.shiftedLegendre n)| *
        |Polynomial.aeval q.2 (Polynomial.shiftedLegendre n)|
      ≤ (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2) * C * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hC q.1 hq.1) (div_nonneg hlog_nn hden_pos.le))
          (hC q.2 hq.2) (abs_nonneg _) (by positivity)
    _ = C * C * ((-Real.log (q.1 * q.2)) / (1 - q.1 * q.2)) := by ring

/-- Shifted Legendre polynomial-integral representation of Beukers' triple integral:
$I_n = \int_0^1 \int_0^1 \frac{-\log(x y)}{1 - x y}
\widetilde{P}_n(x)\widetilde{P}_n(y)\,dy\,dx$. -/
theorem beukersIntegral_eq_integral_shiftedLegendre (n : ℕ) :
    beukersIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
        (-Real.log (x * y)) / (1 - x * y) *
          Polynomial.aeval x (Polynomial.shiftedLegendre n) *
          Polynomial.aeval y (Polynomial.shiftedLegendre n) := by
  let P : ℝ → ℝ := fun t ↦ Polynomial.aeval t (Polynomial.shiftedLegendre n)
  let F : ℝ → ℝ → ℝ → ℝ := fun x y w ↦
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
      (1 - (1 - x * y) * w) ^ (n + 1)
  let H : ℝ → ℝ → ℝ → ℝ := fun x y z ↦
    x ^ n * (1 - x) ^ n * y ^ n * z ^ n * P y / (1 - (1 - x * y) * z) ^ (n + 1)
  obtain ⟨C, _, hC⟩ := shiftedLegendre_bounded_on_Ioo n
  have h1 : beukersIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ z in Set.Ioo (0 : ℝ) 1, H x y z := by
    rw [beukersIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hF_int : IntegrableOn (fun q : ℝ × ℝ ↦ F x q.1 q.2)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
      integrableOn_of_le_kernel_two hx (C := 1)
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦
          pow_ne_zero (n + 1) (one_sub_one_sub_mul_pos hx hq.1 hq.2).ne')
        fun q hq ↦ by
          have hden := one_sub_one_sub_mul_pos hx hq.1 hq.2
          have hnn : 0 ≤ F x q.1 q.2 := by
            positivity [hx.1.le, (sub_pos.mpr hx.2).le, hq.1.1.le, (sub_pos.mpr hq.1.2).le,
              hq.2.1.le, (sub_pos.mpr hq.2.2).le]
          rw [abs_of_nonneg hnn]
          simpa only [one_div] using beukersIntegrand_le_kernel n hx hq.1 hq.2
    have hswap1 := setIntegral_Ioo_swap (fun q ↦ F x q.1 q.2) hF_int
    have hibp_y :
        (∫ w in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, F x y w) =
          ∫ w in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
            (1 - x) ^ n * (1 - w) ^ n * P y / (1 - (1 - x * y) * w) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
      have hsub := integral_pow_mul_one_sub_pow_div_add_mul (n := n)
        (mul_pos hx.1 hw.1) (sub_pos.mpr hw.2)
      have hl : (∫ y in Set.Ioo (0 : ℝ) 1, F x y w) = ((1 - x) ^ n * (1 - w) ^ n) *
          ∫ y in Set.Ioo (0 : ℝ) 1, (x * w) ^ n * y ^ n * (1 - y) ^ n /
            ((1 - w) + (x * w) * y) ^ (n + 1) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
          dsimp only [F]
          rw [show (1 - w) + (x * w) * y = 1 - (1 - x * y) * w by ring, mul_pow]
          ring
      have hr : (∫ y in Set.Ioo (0 : ℝ) 1,
            (1 - x) ^ n * (1 - w) ^ n * P y / (1 - (1 - x * y) * w)) =
          ((1 - x) ^ n * (1 - w) ^ n) *
            ∫ y in Set.Ioo (0 : ℝ) 1, P y / ((1 - w) + (x * w) * y) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
          rw [show (1 - w) + (x * w) * y = 1 - (1 - x * y) * w by ring]; ring
      rw [hl, hr, hsub]
    have hL_int : IntegrableOn
        (fun q : ℝ × ℝ ↦ (1 - x) ^ n * (1 - q.1) ^ n * P q.2 / (1 - (1 - x * q.2) * q.1))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
      have h0 : IntegrableOn
          (fun q : ℝ × ℝ ↦ (1 - x) ^ n * (1 - q.2) ^ n * P q.1 / (1 - (1 - x * q.1) * q.2))
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        refine integrableOn_of_le_kernel_two hx (C := C)
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦
            (one_sub_one_sub_mul_pos hx hq.1 hq.2).ne')
          fun q hq ↦ ?_
        have hpos := one_sub_one_sub_mul_pos hx hq.1 hq.2
        have h1mx : |(1 - x) ^ n| ≤ 1 := by
          rw [abs_of_nonneg (pow_nonneg (sub_pos.mpr hx.2).le n)]
          exact pow_le_one₀ (sub_pos.mpr hx.2).le (by linarith [hx.1])
        have h1mw : |(1 - q.2) ^ n| ≤ 1 := by
          rw [abs_of_nonneg (pow_nonneg (sub_pos.mpr hq.2.2).le n)]
          exact pow_le_one₀ (sub_pos.mpr hq.2.2).le (by linarith [hq.2.1])
        have h1C : |(1 - x) ^ n| * |(1 - q.2) ^ n| * |P q.1| ≤ 1 * 1 * C :=
          mul_le_mul (mul_le_mul h1mx h1mw (abs_nonneg _) zero_le_one) (hC q.1 hq.1)
            (abs_nonneg _) (by positivity)
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hpos]
        exact div_le_div_of_nonneg_right (h1C.trans_eq (by ring)) hpos.le
      rw [Measure.volume_eq_prod]
      exact h0.swap.congr_fun (fun _ _ ↦ rfl) (measurableSet_Ioo.prod measurableSet_Ioo)
    have hswap2 := setIntegral_Ioo_swap
      (fun q ↦ (1 - x) ^ n * (1 - q.1) ^ n * P q.2 / (1 - (1 - x * q.2) * q.1)) hL_int
    have hsubst_w :
        (∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
            (1 - x) ^ n * (1 - w) ^ n * P y / (1 - (1 - x * y) * w)) =
          ∫ y in Set.Ioo (0 : ℝ) 1, ∫ z in Set.Ioo (0 : ℝ) 1, H x y z := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hsub := integral_one_sub_pow_div_eq_subst n (mul_mem_Ioo hx hy)
      have hl : (∫ w in Set.Ioo (0 : ℝ) 1,
            (1 - x) ^ n * (1 - w) ^ n * P y / (1 - (1 - x * y) * w)) =
          ((1 - x) ^ n * P y) *
            ∫ w in Set.Ioo (0 : ℝ) 1, (1 - w) ^ n / (1 - (1 - x * y) * w) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by ring
      have hr : (∫ z in Set.Ioo (0 : ℝ) 1, H x y z) = ((1 - x) ^ n * P y) *
          ∫ z in Set.Ioo (0 : ℝ) 1, (x * y) ^ n * z ^ n / (1 - (1 - x * y) * z) ^ (n + 1) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ by
          dsimp only [H]; rw [mul_pow]; ring
      rw [hl, hr, hsub]
    exact hswap1.trans (hibp_y.trans (hswap2.trans hsubst_w))
  have hK_int : IntegrableOn (fun q : ℝ × ℝ ↦ ∫ z in Set.Ioo (0 : ℝ) 1, H q.1 q.2 z)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    let s₃ : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
    have hm_set : MeasurableSet s₃ :=
      (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
    have hcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ H p.1.1 p.1.2 p.2) s₃ :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
        pow_ne_zero (n + 1) (one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2).ne'
    have h3 : IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ H p.1.1 p.1.2 p.2) s₃ := by
      refine (integrableOn_beukersKernel_three_left.const_mul C).mono'
        (hcont.aestronglyMeasurable hm_set) ?_
      filter_upwards [ae_restrict_mem hm_set] with p hp
      rw [Real.norm_eq_abs]
      exact (abs_H_le_kernel n (hC p.1.2 hp.1.2) hp.1.1 hp.1.2 hp.2).trans_eq (by ring)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h3
    have hl := h3.integral_prod_left
    dsimp only at hl
    exact hl
  have h2 := setIntegral_Ioo_swap (fun q ↦ ∫ z in Set.Ioo (0 : ℝ) 1, H q.1 q.2 z) hK_int
  have h3 :
      (∫ y in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioo (0 : ℝ) 1, ∫ z in Set.Ioo (0 : ℝ) 1, H x y z) =
        ∫ y in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioo (0 : ℝ) 1,
          (-Real.log (x * y)) / (1 - x * y) * P x * P y := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hHy_int : IntegrableOn (fun q : ℝ × ℝ ↦ H q.1 y q.2)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
      integrableOn_of_le_kernel_two hy (C := C)
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦
          pow_ne_zero (n + 1) (one_sub_one_sub_mul_pos hq.1 hy hq.2).ne')
        fun q hq ↦ by
          rw [mul_comm y q.1]
          exact abs_H_le_kernel n (hC y hy) hq.1 hy hq.2
    have hswap3 := setIntegral_Ioo_swap (fun q ↦ H q.1 y q.2) hHy_int
    have hibp_x :
        (∫ z in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioo (0 : ℝ) 1, H x y z) =
          ∫ z in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioo (0 : ℝ) 1,
            P x * P y / (1 - (1 - x * y) * z) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      have hsub := integral_pow_mul_one_sub_pow_div_add_mul (n := n)
        (mul_pos hy.1 hz.1) (sub_pos.mpr hz.2)
      have hl : (∫ x in Set.Ioo (0 : ℝ) 1, H x y z) = P y *
          ∫ x in Set.Ioo (0 : ℝ) 1, (y * z) ^ n * x ^ n * (1 - x) ^ n /
            ((1 - z) + (y * z) * x) ^ (n + 1) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
          dsimp only [H]
          rw [show (1 - z) + (y * z) * x = 1 - (1 - x * y) * z by ring, mul_pow]
          ring
      have hr : (∫ x in Set.Ioo (0 : ℝ) 1, P x * P y / (1 - (1 - x * y) * z)) =
          P y * ∫ x in Set.Ioo (0 : ℝ) 1, P x / ((1 - z) + (y * z) * x) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
          rw [show (1 - z) + (y * z) * x = 1 - (1 - x * y) * z by ring]; ring
      rw [hl, hr, hsub]
    have hPy_int : IntegrableOn
        (fun q : ℝ × ℝ ↦ P q.2 * P y / (1 - (1 - q.2 * y) * q.1))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
      have h0 : IntegrableOn (fun q : ℝ × ℝ ↦ P q.1 * P y / (1 - (1 - q.1 * y) * q.2))
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        refine integrableOn_of_le_kernel_two hy (C := C * C)
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦
            (one_sub_one_sub_mul_pos hq.1 hy hq.2).ne')
          fun q hq ↦ ?_
        rw [mul_comm y q.1, abs_div, abs_mul, abs_of_pos (one_sub_one_sub_mul_pos hq.1 hy hq.2)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hC q.1 hq.1) (hC y hy) (abs_nonneg _) (by positivity))
          (one_sub_one_sub_mul_pos hq.1 hy hq.2).le
      rw [Measure.volume_eq_prod]
      exact h0.swap.congr_fun (fun _ _ ↦ rfl) (measurableSet_Ioo.prod measurableSet_Ioo)
    have hswap4 := setIntegral_Ioo_swap (fun q ↦ P q.2 * P y / (1 - (1 - q.2 * y) * q.1)) hPy_int
    have heval_z :
        (∫ x in Set.Ioo (0 : ℝ) 1, ∫ z in Set.Ioo (0 : ℝ) 1,
            P x * P y / (1 - (1 - x * y) * z)) =
          ∫ x in Set.Ioo (0 : ℝ) 1, (-Real.log (x * y)) / (1 - x * y) * P x * P y := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hsub := integral_Ioo_one_div_one_sub_mul (mul_mem_Ioo hx hy)
      have hl : (∫ z in Set.Ioo (0 : ℝ) 1, P x * P y / (1 - (1 - x * y) * z)) =
          (P x * P y) * ∫ z in Set.Ioo (0 : ℝ) 1, 1 / (1 - (1 - x * y) * z) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ by ring
      rw [hl, hsub]; ring
    exact hswap3.trans (hibp_x.trans (hswap4.trans heval_z))
  have hfin_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2) * P q.2 * P q.1)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_kernel_mul_shiftedLegendre n).congr_fun (fun q _ ↦ by dsimp only [P]; ring)
      (measurableSet_Ioo.prod measurableSet_Ioo)
  calc beukersIntegral n
      = ∫ y in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioo (0 : ℝ) 1,
          (-Real.log (x * y)) / (1 - x * y) * P x * P y := h1.trans (h2.trans h3)
    _ = ∫ y in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioo (0 : ℝ) 1,
          (-Real.log (y * x)) / (1 - y * x) * P x * P y :=
          setIntegral_congr_fun measurableSet_Ioo fun y _ ↦
            setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [mul_comm x y]
    _ = ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
          (-Real.log (y * x)) / (1 - y * x) * P x * P y :=
          setIntegral_Ioo_swap (fun q ↦ (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2) * P q.2 * P q.1)
            hfin_int
    _ = ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
          (-Real.log (x * y)) / (1 - x * y) * P x * P y :=
          setIntegral_congr_fun measurableSet_Ioo fun x _ ↦
            setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by rw [mul_comm y x]

/-- Expansion of Beukers' triple integral $I_n$ in the monomial integrals $J_{r, s}$:
$I_n = \sum_{r=0}^n \sum_{s=0}^n c_{n, r} c_{n, s} J_{r, s}$, where $c_{n, k}$ is the $k$-th
coefficient of `Polynomial.shiftedLegendre n`. -/
theorem beukersIntegral_eq_sum_beukersMonomialIntegral (n : ℕ) :
    beukersIntegral n =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        (((Polynomial.shiftedLegendre n).coeff r *
          (Polynomial.shiftedLegendre n).coeff s : ℤ) : ℝ) *
          beukersMonomialIntegral r s := by
  let p : ℤ[X] := Polynomial.shiftedLegendre n
  have haeval_eq : ∀ t : ℝ,
      Polynomial.aeval t p = ∑ k ∈ Finset.range (n + 1), ((p.coeff k : ℤ) : ℝ) * t ^ k := by
    intro t
    rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_shiftedLegendre]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, eq_intCast]
  have hrep := beukersIntegral_eq_integral_shiftedLegendre n
  have hprod_int : IntegrableOn
      (fun q : ℝ × ℝ ↦
        (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2) *
          Polynomial.aeval q.1 p * Polynomial.aeval q.2 p)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrableOn_kernel_mul_shiftedLegendre n
  rw [← setIntegral_prod _ hprod_int, ← Measure.volume_eq_prod] at hrep
  have hfn :
      (fun q : ℝ × ℝ ↦
        (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2) *
          Polynomial.aeval q.1 p * Polynomial.aeval q.2 p) =
        fun q : ℝ × ℝ ↦
          ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
            ((p.coeff r * p.coeff s : ℤ) : ℝ) *
              ((-Real.log (q.1 * q.2)) / (1 - q.1 * q.2) * q.1 ^ r * q.2 ^ s) := by
    ext q
    rw [haeval_eq q.1, haeval_eq q.2, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Int.cast_mul]; ring
  rw [hrep, hfn, integral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ (integrableOn_monomialKernel r s).const_mul _]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul, beukersMonomialIntegral_def]
  · exact fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (integrableOn_monomialKernel r s).const_mul _

end Real

end PolynomialIntegralRepresentation
