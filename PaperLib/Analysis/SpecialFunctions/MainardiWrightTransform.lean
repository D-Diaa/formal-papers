module

public import PaperLib.Analysis.SpecialFunctions.MainardiWright
public import PaperLib.Analysis.SpecialFunctions.MainardiWrightMoments

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# M-Wright Reflection Value, Stable Scaling Bridge, Full Mellin Moments, and Mittag-Leffler MGF

Extends `PaperLib.Analysis.SpecialFunctions.MainardiWright` and
`PaperLib.Analysis.SpecialFunctions.MainardiWrightMoments` for Mainardi's $M$-Wright function
`Real.mWright` ($0 < \beta < 1$) with:

1. **Origin reflection identity and half-line positivity**:
   $M_\beta(0) = \Gamma(1 - \beta)^{-1}$ and $M_\beta(z) > 0$ for all $z \ge 0$.
2. **Time-scaled stable subordinator bridge**: for $t, u > 0$,
   $$t^{-\beta} M_\beta(u / t^\beta) = \frac{t}{\beta}\, u^{-1 - 1/\beta}\,
     \eta_{2\beta}(1, t u^{-1/\beta}).$$
3. **Full fractional Mellin moments**: for every $r > -1$ (including $-1 < r \le 0$),
   $$\int_0^\infty z^r M_\beta(z)\,dz = \frac{\Gamma(r + 1)}{\Gamma(\beta r + 1)}.$$
4. **Two-sided Mittag-Leffler generating function**: for every $w \in \mathbb{R}$,
   $z \mapsto e^{w z} M_\beta(z)$ is integrable on $(0, \infty)$ with
   $$\int_0^\infty e^{w z} M_\beta(z)\,dz = E_{\beta, 1}(w) = E_\beta(w).$$

All results are proved under standard Lean axioms.

## Main declarations

* `Real.mWright_zero_eq_inv_gamma`, `Real.mWright_pos_of_nonneg`: Euler-reflection evaluation at
  the origin and strict positivity on $[0, \infty)$.
* `Real.rpow_neg_mul_mWright_eq_stableSubDensity`: scaled bridge to
  `ProbabilityTheory.stableSubDensity (2 * β) 1`.
* `Real.integral_rpow_mul_mWright_Ioi_of_neg_one_lt`: fractional Mellin moments for all $r > -1$.
* `Real.integrableOn_exp_mul_mWright_Ioi`, `Real.integral_exp_mul_mWright_Ioi`,
  `Real.integral_exp_mul_mWright_Ioi_eq_mittagLefflerOne`: two-sided exponential integrability and
  Mittag-Leffler moment generating function.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

/-! ### Origin Reflection Identity, Strict Positivity, and Scaled Stable Bridge -/

/-- Euler-reflection identity at the origin: $M_\beta(0) = \Gamma(1 - \beta)^{-1}$ for
$0 < \beta < 1$. -/
theorem mWright_zero_eq_inv_gamma {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    mWright β 0 = (Real.Gamma (1 - β))⁻¹ := by
  have hsin : 0 < Real.sin (Real.pi * β) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have href := Real.Gamma_mul_Gamma_one_sub β
  rw [mWright_zero]
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  calc Real.Gamma (1 - β) * (Real.pi⁻¹ * (Real.Gamma β * Real.sin (Real.pi * β)))
      = (Real.Gamma β * Real.Gamma (1 - β)) * Real.sin (Real.pi * β) / Real.pi := by ring
    _ = (Real.pi / Real.sin (Real.pi * β)) * Real.sin (Real.pi * β) / Real.pi := by rw [href]
    _ = 1 := by field_simp [Real.pi_ne_zero, hsin.ne']

/-- Strict positivity $M_\beta(z) > 0$ on the closed half-line $[0, \infty)$ for
$0 < \beta < 1$. -/
theorem mWright_pos_of_nonneg {β z : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hz : 0 ≤ z) :
    0 < mWright β z := by
  rcases hz.eq_or_lt with rfl | hpos
  · rw [mWright_zero_eq_inv_gamma hβ0 hβ1]
    exact inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hβ1))
  · exact mWright_pos hβ0 hβ1 hpos

/-- Time-scaled bridge between `Real.mWright` and `ProbabilityTheory.stableSubDensity`:
for $0 < \beta < 1$, $t > 0$, and $u > 0$,
$$t^{-\beta} M_\beta(u / t^\beta) = \frac{t}{\beta}\, u^{-1 - 1/\beta}\,
  \eta_{2\beta}(1, t u^{-1/\beta}).$$ -/
theorem rpow_neg_mul_mWright_eq_stableSubDensity {β t u : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) (hu : 0 < u) :
    t ^ (-β) * mWright β (u / t ^ β) =
      (t / β) * u ^ (-1 - 1 / β) *
        ProbabilityTheory.stableSubDensity (2 * β) 1 (t * u ^ (-1 / β)) := by
  have htβ : 0 < t ^ β := Real.rpow_pos_of_pos ht β
  have hz : 0 < u / t ^ β := div_pos hu htβ
  rw [mWright_eq_rpow_mul_stableSubDensity hβ0 hβ1 hz]
  have harg : (u / t ^ β) ^ (-1 / β) = t * u ^ (-1 / β) := by
    rw [Real.div_rpow hu.le htβ.le, ← Real.rpow_mul ht.le,
      show β * (-1 / β) = -1 by field_simp [hβ0.ne'], Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  have hpref : t ^ (-β) * (β * (u / t ^ β) ^ (1 + 1 / β))⁻¹ = (t / β) * u ^ (-1 - 1 / β) := by
    rw [Real.div_rpow hu.le htβ.le, ← Real.rpow_mul ht.le,
      show β * (1 + 1 / β) = β + 1 by field_simp [hβ0.ne'], mul_inv, inv_div,
      div_eq_mul_inv (t ^ (β + 1)), ← Real.rpow_neg hu.le, show -(1 + 1 / β) = -1 - 1 / β by ring]
    have htp : t ^ (-β) * t ^ (β + 1) = t := by
      rw [← Real.rpow_add ht, show -β + (β + 1) = 1 by ring, Real.rpow_one]
    calc t ^ (-β) * (β⁻¹ * (t ^ (β + 1) * u ^ (-1 - 1 / β)))
        = (t ^ (-β) * t ^ (β + 1)) * β⁻¹ * u ^ (-1 - 1 / β) := by ring
      _ = (t / β) * u ^ (-1 - 1 / β) := by rw [htp, ← div_eq_mul_inv]
  rw [harg, ← mul_assoc, hpref]

/-! ### Full Fractional Mellin Moments (`r > -1`) -/

private lemma image_rpow_Ioi {p : ℝ} (hp : p ≠ 0) :
    (fun s : ℝ ↦ s ^ p) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ Real.rpow_pos_of_pos hs p, fun hx ↦ ⟨x ^ p⁻¹,
    Real.rpow_pos_of_pos hx _, by rw [← Real.rpow_mul hx.le, inv_mul_cancel₀ hp, Real.rpow_one]⟩⟩

private lemma injOn_rpow_Ioi {p : ℝ} (hp : p ≠ 0) : InjOn (fun s : ℝ ↦ s ^ p) (Ioi (0 : ℝ)) :=
  fun _ hs₁ _ hs₂ heq ↦ by
    simpa only [← Real.rpow_mul (mem_Ioi.mp hs₁).le, ← Real.rpow_mul (mem_Ioi.mp hs₂).le,
      mul_inv_cancel₀ hp, Real.rpow_one] using congrArg (fun x : ℝ ↦ x ^ p⁻¹) heq

private lemma integrableOn_Ioi_rpow_iff {p : ℝ} (hp : p ≠ 0) (f : ℝ → ℝ) :
    IntegrableOn f (Ioi (0 : ℝ)) ↔
      IntegrableOn (fun s : ℝ ↦ |p * s ^ (p - 1)| • f (s ^ p)) (Ioi (0 : ℝ)) := by
  conv_lhs => rw [← image_rpow_Ioi hp]
  exact integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun _ hs ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hs).ne')).hasDerivWithinAt)
    (injOn_rpow_Ioi hp) f

private lemma setIntegral_Ioi_rpow {p : ℝ} (hp : p ≠ 0) (f : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), f x = ∫ s in Ioi (0 : ℝ), |p * s ^ (p - 1)| • f (s ^ p) := by
  conv_lhs => rw [← image_rpow_Ioi hp]
  exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun _ hs ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hs).ne')).hasDerivWithinAt)
    (injOn_rpow_Ioi hp) f

private lemma cov_rpow_mul_mWright {β r s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) :
    |(-β) * s ^ (-β - 1)| • ((s ^ (-β)) ^ r * mWright β (s ^ (-β))) =
      s ^ (-(β * r)) * ProbabilityTheory.stableSubDensity (2 * β) 1 s := by
  have hsβ : 0 < s ^ (-β) := Real.rpow_pos_of_pos hs _
  rw [mWright_eq_rpow_mul_stableSubDensity hβ0 hβ1 hsβ, smul_eq_mul, abs_mul, abs_neg,
    abs_of_pos hβ0, abs_of_pos (Real.rpow_pos_of_pos hs _), mul_inv, ← Real.rpow_neg hsβ.le,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le,
    show -β * (-1 / β) = 1 by field_simp [hβ0.ne'], Real.rpow_one]
  have h1 : β * s ^ (-β - 1) * (s ^ (-β * r) * (β⁻¹ * s ^ (-β * -(1 + 1 / β)) *
        ProbabilityTheory.stableSubDensity (2 * β) 1 s)) =
      (β * β⁻¹) * (s ^ (-β - 1) * s ^ (-β * -(1 + 1 / β))) * s ^ (-β * r) *
        ProbabilityTheory.stableSubDensity (2 * β) 1 s := by ring
  rw [h1, mul_inv_cancel₀ hβ0.ne', one_mul, ← Real.rpow_add hs,
    show -β - 1 + -β * -(1 + 1 / β) = 0 by field_simp [hβ0.ne']; ring,
    Real.rpow_zero, one_mul, show -β * r = -(β * r) by ring]

private lemma integrable_prod_rpow_exp_uIoc {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    Integrable (Function.uncurry fun t u : ℝ ↦ u ^ (-q) * Real.exp (-(t * u)))
      ((volume.restrict (uIoc 0 a)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : Measurable (Function.uncurry fun t u : ℝ ↦ u ^ (-q) * Real.exp (-(t * u))) :=
    (measurable_snd.pow_const (-q)).mul
      (Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg)
  rw [uIoc_of_le ha.le, integrable_prod_iff hmeas.aestronglyMeasurable]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ IntegrableOn.congr_fun
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h1q ht.1)
    (fun _ _ ↦ by dsimp only [Function.uncurry]; rw [show (1 - q) - 1 = -q by ring])
    measurableSet_Ioi, ?_⟩
  have ht_base : IntegrableOn (fun t : ℝ ↦ Real.Gamma (1 - q) * t ^ (q - 1)) (Ioc 0 a) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
        (by linarith : -1 < q - 1))).const_mul (Real.Gamma (1 - q))
  refine IntegrableOn.congr_fun ht_base (fun t ht ↦ ?_) measurableSet_Ioc
  have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -q) (b := t)
    one_pos (by linarith) ht.1
  simp only [Real.rpow_one, div_one, neg_mul, show -q + 1 = 1 - q by ring, mul_one] at hval
  rw [show -(1 - q) = q - 1 by ring, mul_comm] at hval
  dsimp only [Function.uncurry]; rw [← hval]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
    (Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _)
      (Real.exp_pos _).le)).symm

private lemma integral_uIoc_exp_eq_one_sub {q u : ℝ} (a : ℝ) (hu : 0 < u) :
    (∫ t in (0 : ℝ)..a, u ^ (-q) * Real.exp (-(t * u))) =
      u ^ (-q - 1) * (1 - Real.exp (-(a * u))) := by
  have hpow : u ^ (-q - 1) * u = u ^ (-q) := by
    conv_rhs => rw [show -q = (-q - 1) + 1 by ring, Real.rpow_add hu, Real.rpow_one]
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -(u ^ (-q - 1)) * Real.exp (-(x * u)))
      (u ^ (-q) * Real.exp (-(t * u))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x * u)) (-u) t :=
      (((hasDerivAt_id t).mul_const u).neg).congr_deriv (by ring)
    exact (h1.exp.const_mul (-(u ^ (-q - 1)))).congr_deriv (by rw [← hpow]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t : ℝ ↦ u ^ (-q) * Real.exp (-(t * u))).intervalIntegrable 0 a)]
  simp only [zero_mul, neg_zero, Real.exp_zero]; ring

private lemma integrableOn_rpow_sub_one_mul_one_sub_exp {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) : IntegrableOn (fun u : ℝ ↦ u ^ (-q - 1) * (1 - Real.exp (-(a * u)))) (Ioi 0) := by
  have hprod := integrable_prod_rpow_exp_uIoc hq0 hq1 ha
  rw [uIoc_of_le ha.le] at hprod
  refine IntegrableOn.congr_fun (((integrable_prod_iff' hprod.aestronglyMeasurable).mp hprod).2)
    (fun u hu ↦ ?_) measurableSet_Ioi
  rw [← integral_uIoc_exp_eq_one_sub a (mem_Ioi.mp hu), intervalIntegral.integral_of_le ha.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _) (Real.exp_pos _).le)

private lemma integral_rpow_sub_one_mul_one_sub_exp {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) : ∫ u in Ioi (0 : ℝ), u ^ (-q - 1) * (1 - Real.exp (-(a * u))) =
      Real.Gamma (1 - q) / q * a ^ q := by
  have hswap := (intervalIntegral_integral_swap (integrable_prod_rpow_exp_uIoc hq0 hq1 ha)).symm
  have hinner : ∀ t ∈ Ioc (0 : ℝ) a, (∫ u in Ioi (0 : ℝ), u ^ (-q) * Real.exp (-(t * u))) =
      Real.Gamma (1 - q) * t ^ (q - 1) := fun t ht ↦ by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -q) (b := t)
      one_pos (by linarith) ht.1
    simp only [Real.rpow_one, div_one, neg_mul, show -q + 1 = 1 - q by ring, mul_one] at h
    rw [show -(1 - q) = q - 1 by ring, mul_comm] at h; exact h
  have hrhs : (∫ t in (0 : ℝ)..a, ∫ u in Ioi (0 : ℝ), u ^ (-q) * Real.exp (-(t * u))) =
      Real.Gamma (1 - q) / q * a ^ q := by
    rw [intervalIntegral.integral_of_le ha.le, setIntegral_congr_fun measurableSet_Ioc hinner,
      ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < q - 1)), sub_add_cancel, Real.zero_rpow hq0.ne',
      sub_zero]; ring
  rw [← hrhs, ← hswap]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
    (integral_uIoc_exp_eq_one_sub a (mem_Ioi.mp hu)).symm

private lemma integral_rpow_neg_mul_stableSubDensity_of_neg {β r : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr : -1 < r) (hr_neg : r < 0) :
    ∫ s in Ioi (0 : ℝ), s ^ (-(β * r)) * ProbabilityTheory.stableSubDensity (2 * β) 1 s =
      Real.Gamma (r + 1) / Real.Gamma (β * r + 1) := by
  set q : ℝ := -(β * r)
  have hq0 : 0 < q := by dsimp only [q]; nlinarith
  have hq1 : q < 1 := by dsimp only [q]; nlinarith
  have hG1q : 0 < Real.Gamma (1 - q) := Real.Gamma_pos_of_pos (sub_pos.mpr hq1)
  have hint_s : IntegrableOn
      (fun s : ℝ ↦ s ^ q * ProbabilityTheory.stableSubDensity (2 * β) 1 s) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_iff (neg_ne_zero.mpr hβ0.ne') _).mp
      (integrableOn_rpow_mul_mWright_Ioi hβ0 hβ1 hr))
      (fun s hs ↦ cov_rpow_mul_mWright hβ0 hβ1 (mem_Ioi.mp hs)) measurableSet_Ioi
  let K : ℝ → ℝ → ℝ := fun s u ↦ u ^ (-q - 1) * (1 - Real.exp (-(u * s))) *
    ProbabilityTheory.stableSubDensity (2 * β) 1 s
  have hK_meas : Measurable (Function.uncurry K) :=
    ((measurable_snd.pow_const (-q - 1)).mul (measurable_const.sub
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg))).mul
      ((ProbabilityTheory.measurable_stableSubDensity (2 * β) 1).comp measurable_fst)
  have hK_nn : ∀ s ∈ Ioi (0 : ℝ), ∀ u ∈ Ioi (0 : ℝ), 0 ≤ K s u := fun s hs u hu ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hs, mem_Ioi.mp hu]))))
      (ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s)
  have hu_val : ∀ s ∈ Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), K s u =
      Real.Gamma (1 - q) / q * (s ^ q * ProbabilityTheory.stableSubDensity (2 * β) 1 s) :=
    fun s hs ↦ by
      have h1 : (∫ u in Ioi (0 : ℝ), K s u) = (∫ u in Ioi (0 : ℝ),
          u ^ (-q - 1) * (1 - Real.exp (-(s * u)))) *
          ProbabilityTheory.stableSubDensity (2 * β) 1 s := by
        rw [← integral_mul_const]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [K]; rw [mul_comm u s]
      rw [h1, integral_rpow_sub_one_mul_one_sub_exp hq0 hq1 (mem_Ioi.mp hs)]; ring
  have hK_prod : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hK_meas.aestronglyMeasurable]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ IntegrableOn.congr_fun
      ((integrableOn_rpow_sub_one_mul_one_sub_exp hq0 hq1 (mem_Ioi.mp hs)).mul_const
        (ProbabilityTheory.stableSubDensity (2 * β) 1 s))
      (fun _ _ ↦ by dsimp only [Function.uncurry, K]; rw [mul_comm s]) measurableSet_Ioi, ?_⟩
    refine IntegrableOn.congr_fun (hint_s.const_mul (Real.Gamma (1 - q) / q))
      (fun s hs ↦ ?_) measurableSet_Ioi
    rw [← hu_val s hs]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      (Real.norm_of_nonneg (hK_nn s hs u hu)).symm
  have hs_val : ∀ u ∈ Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), K s u =
      u ^ (-q - 1) * (1 - Real.exp (-u ^ β)) := fun u hu ↦ by
    have h1_int := ProbabilityTheory.integrableOn_stableSubDensity (2 * β) 1
    have h2_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(u * s)) *
        ProbabilityTheory.stableSubDensity (2 * β) 1 s) (Ioi 0) := by
      refine h1_int.mono' ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul
        (ProbabilityTheory.measurable_stableSubDensity (2 * β) 1).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s))]
      exact mul_le_of_le_one_left (ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hu, mem_Ioi.mp hs]))
    have hlap := ProbabilityTheory.laplace_stableSubDensity (α := 2 * β) (t := 1) (u := u)
      (by linarith) (by linarith) one_pos (mem_Ioi.mp hu).le
    simp only [one_mul, show 2 * β / 2 = β by ring] at hlap
    rw [setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (by
          dsimp only [K]; ring : K s u = u ^ (-q - 1) *
            (ProbabilityTheory.stableSubDensity (2 * β) 1 s -
              Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * β) 1 s)),
      integral_const_mul, integral_sub h1_int h2_int,
      ProbabilityTheory.setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) one_pos, hlap]
  have hway2 : (∫ u in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), K s u) = Real.Gamma (r + 1) / q := by
    rw [setIntegral_congr_fun measurableSet_Ioi hs_val, setIntegral_Ioi_rpow (inv_ne_zero hβ0.ne')]
    have hcov_eq : ∀ v ∈ Ioi (0 : ℝ),
        |β⁻¹ * v ^ (β⁻¹ - 1)| • ((v ^ β⁻¹) ^ (-q - 1) * (1 - Real.exp (-(v ^ β⁻¹) ^ β))) =
          β⁻¹ * (v ^ (-(-r) - 1) * (1 - Real.exp (-(1 * v)))) := fun v hv ↦ by
      have hv0 : 0 < v := mem_Ioi.mp hv
      rw [smul_eq_mul, abs_of_pos (mul_pos (inv_pos.mpr hβ0) (Real.rpow_pos_of_pos hv0 _)),
        ← Real.rpow_mul hv0.le, ← Real.rpow_mul hv0.le, inv_mul_cancel₀ hβ0.ne', Real.rpow_one,
        one_mul, mul_assoc, ← mul_assoc (v ^ (β⁻¹ - 1)), ← Real.rpow_add hv0]
      congr 2; congr 1; dsimp only [q]; field_simp [hβ0.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcov_eq, integral_const_mul,
      integral_rpow_sub_one_mul_one_sub_exp (neg_pos.mpr hr_neg) (by linarith) one_pos,
      Real.one_rpow, mul_one, sub_neg_eq_add, add_comm 1 r]
    dsimp only [q]; field_simp [hβ0.ne', hr_neg.ne]
  have hswap := integral_integral_swap hK_prod
  rw [setIntegral_congr_fun measurableSet_Ioi hu_val, integral_const_mul, hway2,
    show 1 - q = β * r + 1 by dsimp only [q]; ring] at hswap
  have hG : 0 < Real.Gamma (β * r + 1) := by
    simpa only [show 1 - q = β * r + 1 by dsimp only [q]; ring] using hG1q
  have hmul := congrArg (fun z : ℝ ↦ (q / Real.Gamma (β * r + 1)) * z) hswap
  field_simp [hq0.ne', hG.ne'] at hmul ⊢; linarith

/-- Fractional Mellin moment formula for all $r > -1$ and $0 < \beta < 1$:
$$\int_0^\infty z^r M_\beta(z)\,dz = \frac{\Gamma(r + 1)}{\Gamma(\beta r + 1)}.$$ -/
theorem integral_rpow_mul_mWright_Ioi_of_neg_one_lt {β r : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr : -1 < r) :
    ∫ z in Ioi (0 : ℝ), z ^ r * mWright β z =
      Real.Gamma (r + 1) / Real.Gamma (β * r + 1) := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [setIntegral_Ioi_rpow (neg_ne_zero.mpr hβ0.ne'),
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
        cov_rpow_mul_mWright hβ0 hβ1 (mem_Ioi.mp hs)]
    exact integral_rpow_neg_mul_stableSubDensity_of_neg hβ0 hβ1 hr hr_neg
  · simpa only [Real.rpow_zero, one_mul, zero_add, mul_zero, Real.Gamma_one, div_one] using
      integral_mWright_Ioi hβ0 hβ1
  · exact integral_rpow_mul_mWright_Ioi hβ0 hβ1 hr_pos

/-! ### Two-Sided Exponential Integrability and Mittag-Leffler MGF -/

private lemma integrableOn_pow_div_factorial_mul_mWright {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℝ) (m : ℕ) :
    IntegrableOn (fun z : ℝ ↦ (w * z) ^ m / (m.factorial : ℝ) * mWright β z) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_rpow_mul_mWright_Ioi hβ0 hβ1
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < (m : ℝ))).const_mul
      (w ^ m / (m.factorial : ℝ)))
    (fun _ _ ↦ by rw [mul_pow, Real.rpow_natCast]; ring) measurableSet_Ioi

private lemma integral_pow_div_factorial_mul_mWright {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℝ) (m : ℕ) :
    ∫ z in Ioi (0 : ℝ), (w * z) ^ m / (m.factorial : ℝ) * mWright β z =
      w ^ m / Real.Gamma (β * (m : ℝ) + 1) := by
  have h1 : (∫ z in Ioi (0 : ℝ), (w * z) ^ m / (m.factorial : ℝ) * mWright β z) =
      (w ^ m / (m.factorial : ℝ)) * ∫ z in Ioi (0 : ℝ), z ^ m * mWright β z := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [mul_pow]; ring
  rw [h1, integral_pow_mul_mWright_Ioi hβ0 hβ1 m]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

/-- Two-sided exponential integrability of $e^{w z} M_\beta(z)$ on $(0, \infty)$ for
$0 < \beta < 1$ and every $w \in \mathbb{R}$. -/
theorem integrableOn_exp_mul_mWright_Ioi {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℝ) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (w * z) * mWright β z) (Ioi 0) := by
  refine ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_mWright hβ0 hβ1)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let g : ℕ → ℝ → ℝ := fun m z ↦ (|w| * z) ^ m / (m.factorial : ℝ) * mWright β z
  have hg_int : ∀ m : ℕ, IntegrableOn (g m) (Ioi 0) :=
    integrableOn_pow_div_factorial_mul_mWright hβ0 hβ1 |w|
  have hle : ∫⁻ z in Ioi (0 : ℝ), ‖Real.exp (w * z) * mWright β z‖ₑ ≤
      ∫⁻ z in Ioi (0 : ℝ), ∑' m : ℕ, ‖g m z‖ₑ := by
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ ?_)
    have hMnn : 0 ≤ mWright β z := mWright_nonneg hβ0 hβ1 (mem_Ioi.mp hz).le
    have hsum : HasSum (fun m : ℕ ↦ g m z) (Real.exp (|w| * z) * mWright β z) :=
      (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (|w| * z)).mul_right _
    have h1 : ‖Real.exp (w * z) * mWright β z‖ₑ ≤ ‖Real.exp (|w| * z) * mWright β z‖ₑ := by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le hMnn),
        Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le hMnn)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self w) (mem_Ioi.mp hz).le)) hMnn)
    exact h1.trans (hsum.tsum_eq ▸ eNorm_tsum_le_tsum_eNorm)
  refine lt_of_le_of_lt hle ?_; rw [lintegral_tsum fun m ↦ (hg_int m).aestronglyMeasurable.eNorm]
  have hterm_eq : ∀ m : ℕ, ∫⁻ z in Ioi (0 : ℝ), ‖g m z‖ₑ =
      ENNReal.ofReal (|w| ^ m / Real.Gamma (β * (m : ℝ) + 1)) := fun m ↦ by
    have hnn : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ g m z := fun z hz ↦ mul_nonneg
      (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg w) (mem_Ioi.mp hz).le) m) (Nat.cast_nonneg _))
      (mWright_nonneg hβ0 hβ1 (mem_Ioi.mp hz).le)
    rw [← integral_pow_div_factorial_mul_mWright hβ0 hβ1 |w| m,
      ofReal_integral_eq_lintegral_ofReal (hg_int m)
        (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
    exact lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
      Real.eNorm_eq_ofReal (hnn z hz))
  simp_rw [hterm_eq]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ div_nonneg
      (pow_nonneg (abs_nonneg w) m) (Real.Gamma_pos_of_pos (by positivity : 0 < β * ↑m + 1)).le)
    (hasSum_mittagLeffler hβ0 1 |w|).summable]
  exact ENNReal.ofReal_lt_top

/-- Two-sided Mittag-Leffler moment generating function of `Real.mWright`: for $0 < \beta < 1$
and every $w \in \mathbb{R}$,
$$\int_0^\infty e^{w z} M_\beta(z)\,dz = E_{\beta, 1}(w).$$ -/
theorem integral_exp_mul_mWright_Ioi {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℝ) :
    ∫ z in Ioi (0 : ℝ), Real.exp (w * z) * mWright β z = Real.mittagLeffler β 1 w := by
  let g : ℕ → ℝ → ℝ := fun m z ↦ (w * z) ^ m / (m.factorial : ℝ) * mWright β z
  have hg_int : ∀ m : ℕ, IntegrableOn (g m) (Ioi 0) :=
    integrableOn_pow_div_factorial_mul_mWright hβ0 hβ1 w
  have hsum_norm : Summable fun m : ℕ ↦ ∫ z in Ioi (0 : ℝ), ‖g m z‖ := by
    refine (hasSum_mittagLeffler hβ0 1 |w|).summable.congr fun m ↦ ?_
    rw [← integral_pow_div_factorial_mul_mWright hβ0 hβ1 |w| m]
    refine (setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_).symm
    dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul,
      abs_of_pos (mem_Ioi.mp hz), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial),
      abs_of_nonneg (mWright_nonneg hβ0 hβ1 (mem_Ioi.mp hz).le)]
  have hfub := MeasureTheory.hasSum_integral_of_summable_integral_norm hg_int hsum_norm
  have htsum_eq : ∀ z ∈ Ioi (0 : ℝ), (∑' m : ℕ, g m z) = Real.exp (w * z) * mWright β z :=
    fun z _ ↦ ((Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (w * z)).mul_right
      (mWright β z)).tsum_eq
  rw [← setIntegral_congr_fun measurableSet_Ioi htsum_eq]
  exact (hfub.congr_fun fun m ↦
    (integral_pow_div_factorial_mul_mWright hβ0 hβ1 w m).symm).unique
    (hasSum_mittagLeffler hβ0 1 w)

/-- One-parameter Mittag-Leffler form of `Real.integral_exp_mul_mWright_Ioi`:
$\int_0^\infty e^{w z} M_\beta(z)\,dz = E_\beta(w)$ for $0 < \beta < 1$ and $w \in \mathbb{R}$. -/
theorem integral_exp_mul_mWright_Ioi_eq_mittagLefflerOne {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℝ) :
    ∫ z in Ioi (0 : ℝ), Real.exp (w * z) * mWright β z = Real.mittagLefflerOne β w := by
  rw [Real.mittagLefflerOne_def, integral_exp_mul_mWright_Ioi hβ0 hβ1 w]

end Real
