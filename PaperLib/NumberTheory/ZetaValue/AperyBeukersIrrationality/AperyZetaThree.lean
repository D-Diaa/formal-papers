module

public import PaperLib.NumberTheory.ZetaValue.AperyNumbers.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import PaperLib.NumberTheory.Harmonic.Defs
import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.Divisor.ProgressionLcm.Basic
import PaperLib.NumberTheory.Divisor.ProgressionLcm.BatemanAsymptotic
import PaperLib.NumberTheory.Transcendental.LinearFormCriterion
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.NumberTheory.LcmUpto

/-!
# Beukers–Legendre Integrals and Apéry's Irrationality of $\zeta(3)$

Unconditional self-contained development under standard Lean axioms of the Beukers–Legendre
triple-integral framework for $\mathrm{Re}\,\zeta(3)$ built directly on canonical upstream carriers
`Nat.lcmUpto` (`Mathlib.NumberTheory.Chebyshev`), `PaperLib.Nat.aperyNumber`
(`PaperLib.NumberTheory.ZetaValue.AperyNumbers.Basic`), and `Polynomial.shiftedLegendre`
(`Mathlib.RingTheory.Polynomial.ShiftedLegendre`).

## Main definitions

* `PaperLib.NumberTheory.SelbergStieltjesApery.beukersTripleIntegral`: Beukers's triple integral
  $I_n = \int_0^1 \int_0^1 \int_0^1
  \frac{x^n(1-x)^n y^n(1-y)^n w^n(1-w)^n}{(1 - (1 - xy)w)^{n+1}} \,dw\,dy\,dx$.

## Main results

* `integral_unitSq_mul_div_one_sub`, `integral_shiftedLegendre_div_linear`,
  `eventually_lcmUpto_pow_le_exp`, `integral_unitSq_poly_mul`: reusable analytic integration helpers
  and prime-number-theorem asymptotic bound $d_n^k \le \exp((k + \delta) n)$.
* `beukersTripleIntegral_zero`, `beukersTripleIntegral_eq_shiftedLegendre_triple`,
  `beukersTripleIntegral_eq_shiftedLegendre_double`: base evaluation
  $I_0 = 2\,\mathrm{Re}\,\zeta(3)$ and shifted Legendre triple/double-integral representations of
  $I_n$.
* `aperyNumber_eq_sum_sq_coeff_shiftedLegendre`, `aperyNumber_le_mul_pow`,
  `beukersTripleIntegral_eq_aperyLinearForm`: shifted Legendre coefficient bridge, binomial growth
  bound, and factor-$2$ linear-form decomposition
  $I_n = 2(a_n\,\mathrm{Re}\,\zeta(3) - b_n / d_n^3)$.
* `beukersKernel_le`, `beukersKernel_attains_max`, `beukersTripleIntegral_pos_and_le`,
  `eventually_beukersTripleIntegral_ge_exp`: sharp kernel bound $(\sqrt{2} - 1)^4$ and two-sided
  exponential asymptotics for $I_n$.
* `exp_three_mul_sqrt_two_sub_one_pow_four_lt`, `tendsto_lcm_cube_mul_beukers_decay`,
  `apery_zetaThree_irrational`, `apery_zetaThree_tsum_irrational`: Apéry's irrationality theorem
  for $\mathrm{Re}\,\zeta(3) = \sum_{n=0}^{\infty} (n + 1)^{-3}$.
* `apery_irrationalityMeasure_bound_lt_fourteen`, `apery_zetaThree_irrationalityMeasure`,
  `apery_zetaThree_not_liouville`: explicit irrationality measure $< 14$ and non-Liouville property.

## References

* F. Beukers, *A Note on the Irrationality of $\zeta(2)$ and $\zeta(3)$*, Bull. London Math. Soc.
  11(3), 1979, pp. 268–272, `doi:10.1112/blms/11.3.268`.
* A. van der Poorten, *A proof that Euler missed... Apéry's proof of the irrationality of
  $\zeta(3)$*, Math. Intelligencer 1(4), 1979, pp. 195–203, `doi:10.1007/bf03028234`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University
  Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Graduate Studies in
  Mathematics, American Mathematical Society, 2015, `doi:10.1090/gsm/163`.
-/

public section

open Filter MeasureTheory Polynomial
open scoped Interval Topology

namespace PaperLib.NumberTheory.SelbergStieltjesApery

private abbrev I01 : Set ℝ := Set.Ioo (0 : ℝ) 1

private abbrev unitSq : Set (ℝ × ℝ) := I01 ×ˢ I01

private abbrev unitCube : Set ((ℝ × ℝ) × ℝ) := unitSq ×ˢ I01

private noncomputable abbrev Pn (n : ℕ) (t : ℝ) : ℝ := aeval t (shiftedLegendre n)

private lemma meas_unitSq : MeasurableSet unitSq := measurableSet_Ioo.prod measurableSet_Ioo

private lemma meas_unitCube : MeasurableSet unitCube := meas_unitSq.prod measurableSet_Ioo

private noncomputable def beukers3 (n : ℕ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
    (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)

private lemma mul_mem_I01 {x y : ℝ} (hx : x ∈ I01) (hy : y ∈ I01) : x * y ∈ I01 :=
  ⟨mul_pos hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩

private lemma den3_pos {x y w : ℝ} (hx : x ∈ I01) (hy : y ∈ I01) (hw : w ∈ I01) :
    0 < 1 - (1 - x * y) * w := by have := mul_pos hx.1 hy.1; nlinarith [hw.1, hw.2]

private lemma den3_pos_Icc {a z : ℝ} (ha : a ∈ I01) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - (1 - a) * z := by nlinarith [ha.1, ha.2, hz.1, hz.2]

private lemma one_sub_pow_le {t : ℝ} (ht : t ∈ I01) (n : ℕ) : (1 - t) ^ n ≤ 1 :=
  pow_le_one₀ (sub_pos.mpr ht.2).le (by linarith [ht.1])

private lemma one_sub_mul_le_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 - x) * (1 - y) ≤ (1 - Real.sqrt (x * y)) ^ 2 := by
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt (mul_nonneg hx hy),
    Real.sq_sqrt hx, Real.sq_sqrt hy, (Real.sqrt_mul hx y).symm]

private lemma mul_pow_div_den3_le (n : ℕ) {x y w : ℝ} (hx : x ∈ I01) (hy : y ∈ I01)
    (hw : w ∈ I01) :
    x ^ n * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1) ≤ 1 / (1 - (1 - x * y) * w) := by
  have hd := den3_pos hx hy hw
  rw [show x ^ n * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1) =
      (x * y * w / (1 - (1 - x * y) * w)) ^ n / (1 - (1 - x * y) * w) by
    rw [div_pow, mul_pow, mul_pow, pow_succ]; field_simp [hd.ne'] ]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (div_nonneg (mul_nonneg
    (mul_nonneg hx.1.le hy.1.le) hw.1.le) hd.le) ((div_le_one hd).mpr (by linarith [hw.2]))) hd.le

private lemma setIntegral_I01_eq (f : ℝ → ℝ) : ∫ x in I01, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integral_I01_mul_eq (c : ℝ) (g : ℝ → ℝ) {f : ℝ → ℝ}
    (h : ∀ t ∈ I01, f t = c * g t) : ∫ t in I01, f t = c * ∫ t in I01, g t := by
  rw [← MeasureTheory.integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo h

private lemma setIntegral_I01_swap (f : ℝ × ℝ → ℝ) (hf : IntegrableOn f unitSq) :
    (∫ x in I01, ∫ y in I01, f (x, y)) = ∫ y in I01, ∫ x in I01, f (x, y) := by
  rw [Measure.volume_eq_prod] at hf
  exact (setIntegral_prod f hf).symm.trans
    ((setIntegral_prod_swap _ _ f).symm.trans (setIntegral_prod (f ∘ Prod.swap) hf.swap))

private lemma int_unitSq_le {g f : ℝ × ℝ → ℝ} (hg : IntegrableOn g unitSq)
    (hc : ContinuousOn f unitSq) (h : ∀ p ∈ unitSq, |f p| ≤ g p) : IntegrableOn f unitSq :=
  hg.mono' (hc.aestronglyMeasurable meas_unitSq) <| by
    filter_upwards [ae_restrict_mem meas_unitSq] with p hp; rw [Real.norm_eq_abs]; exact h p hp

private lemma setIntegral_finset_sum_real {ι : Type*} (s : Finset ι) {S : Set (ℝ × ℝ)}
    {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun p ↦ ∑ i ∈ s, f i p) S ∧
      ∫ p in S, (∑ i ∈ s, f i p) = ∑ i ∈ s, ∫ p in S, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    obtain ⟨h2, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]; exact ⟨h1.add h2, by rw [integral_add h1 h2, heq]⟩

private lemma int_I01_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) I01 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp <|
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))

private lemma int_I01_pow (m : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ m) I01 :=
  (continuous_pow m).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integral_I01_pow (m : ℕ) : ∫ x in I01, x ^ m = 1 / ((m : ℝ) + 1) := by
  rw [setIntegral_I01_eq, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]

private lemma neg_log_div_one_sub_le {t : ℝ} (ht : t ∈ I01) :
    (-Real.log t) / (1 - t) ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
  have hst := Real.sqrt_pos.mpr ht.1; let u : ℝ := (Real.sqrt t)⁻¹
  have hu1 : 1 < u := (one_lt_inv₀ hst).mpr ((Real.sqrt_lt' one_pos).mpr (by simpa using ht.2))
  have hu : 0 < u := by linarith
  rw [show -Real.log t = 2 * Real.log u by
        dsimp only [u]; rw [Real.log_inv, Real.log_sqrt ht.1.le]; ring,
    show 1 - t = (u - 1) * (u + 1) / u ^ 2 by
      dsimp only [u]; rw [inv_pow, Real.sq_sqrt ht.1.le]; field_simp [ht.1.ne', hst.ne']
      nlinarith [Real.sq_sqrt ht.1.le],
    Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow,
    div_le_iff₀ (by positivity : 0 < (u - 1) * (u + 1) / u ^ 2)]
  have h2 : 2 * (u - 1) ≤ 2 * u * ((u - 1) * (u + 1) / u ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hu 2)]; nlinarith
  linarith [Real.log_le_sub_one_of_pos hu]

private lemma int_I01_pow_neg_log (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * (-Real.log x)) I01 := by
  refine (int_I01_rpow.const_mul 2).mono' ((ContinuousOn.mul (by fun_prop) (ContinuousOn.neg
    (ContinuousOn.log continuousOn_id fun (x : ℝ) (hx : x ∈ I01) ↦ hx.1.ne'))).aestronglyMeasurable
    measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hnl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1.le m) hnl)]
  refine (mul_le_of_le_one_left hnl (pow_le_one₀ hx.1.le hx.2.le)).trans ?_
  rw [show -Real.log x = 2 * Real.log (Real.sqrt x)⁻¹ by
        rw [Real.log_inv, Real.log_sqrt hx.1.le]; ring, Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
  linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hx.1))]

private lemma integral_I01_pow_neg_log (m : ℕ) :
    ∫ x in I01, x ^ m * (-Real.log x) = 1 / ((m : ℝ) + 1) ^ 2 := by
  rw [setIntegral_I01_eq]; have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x : ℝ ↦
      x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 - x ^ m * (x * Real.log x) / ((m : ℝ) + 1)) zero_le_one
    ((((continuous_pow (m + 1)).div_const _).sub
      (((continuous_pow m).mul Real.continuous_mul_log).div_const _)).continuousOn)
    (fun x hx ↦ (((hasDerivAt_pow (m + 1) x).div_const (((m : ℝ) + 1) ^ 2)).sub
      (((hasDerivAt_pow m x).mul ((hasDerivAt_id x).mul
        (Real.hasDerivAt_log hx.1.ne'))).div_const ((m : ℝ) + 1))).congr_deriv (by
      have hxm : (m : ℝ) * x ^ (m - 1) * x = (m : ℝ) * x ^ m := by
        rcases m with _ | k <;> [simp; (simp [pow_succ]; ring)]
      dsimp only [Pi.mul_apply, id_eq]; push_cast; field_simp [hm1, hx.1.ne']
      linear_combination -(Real.log x * hxm)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (int_I01_pow_neg_log m))]
  simp [zero_pow (Nat.succ_ne_zero m)]

private lemma int_neg_log_div :
    IntegrableOn (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2)) unitSq := by
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ)))
      unitSq := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact int_I01_rpow.mul_prod int_I01_rpow
  refine int_unitSq_le (hprod.const_mul 2)
    ((ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun (p : ℝ × ℝ) (hp : p ∈ unitSq) ↦
      (mul_pos hp.1.1 hp.2.1).ne')).div (by fun_prop) fun (p : ℝ × ℝ) (hp : p ∈ unitSq) ↦
      (sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2).ne') fun p hp ↦ ?_
  have hxy := mul_mem_I01 hp.1 hp.2
  rw [abs_of_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le))
    (sub_pos.mpr hxy.2).le)]
  exact (neg_log_div_one_sub_le hxy).trans_eq (by rw [Real.mul_rpow hp.1.1.le hp.2.1.le])

private lemma int_I01_one_div_den3 {a : ℝ} (ha : a ∈ I01) :
    IntegrableOn (fun z : ℝ ↦ 1 / (1 - (1 - a) * z)) I01 :=
  (ContinuousOn.integrableOn_Icc <| ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz ↦
    (den3_pos_Icc ha hz).ne').mono_set Set.Ioo_subset_Icc_self

private lemma integral_I01_one_div_den3 {a : ℝ} (ha : a ∈ I01) :
    ∫ z in I01, 1 / (1 - (1 - a) * z) = (-Real.log a) / (1 - a) := by
  rw [setIntegral_I01_eq]; have h1ma : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -Real.log (1 - (1 - a) * t) /
      (1 - a)) (fun z hz ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hz; have hp := (den3_pos_Icc ha hz).ne'
      exact (((by simpa using ((hasDerivAt_id z).const_mul (1 - a)).const_sub 1 :
        HasDerivAt (fun t : ℝ ↦ 1 - (1 - a) * t) (-(1 - a)) z).log hp).neg.div_const
          (1 - a)).congr_deriv (by field_simp [h1ma, hp]))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (int_I01_one_div_den3 ha))]
  simp only [mul_one, mul_zero, sub_zero, Real.log_one, neg_zero, zero_div]; ring_nf

private lemma lintegral_I01_one_div_den3 {a : ℝ} (ha : a ∈ I01) :
    (∫⁻ w in I01, ‖1 / (1 - (1 - a) * w)‖ₑ) = ‖(-Real.log a) / (1 - a)‖ₑ := by
  have hnn : 0 ≤ᵐ[volume.restrict I01] fun w ↦ 1 / (1 - (1 - a) * w) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact div_nonneg zero_le_one (den3_pos_Icc ha ⟨hw.1.le, hw.2.le⟩).le
  have heq : (fun w ↦ ‖1 / (1 - (1 - a) * w)‖ₑ) =ᵐ[volume.restrict I01]
      fun w ↦ ENNReal.ofReal (1 / (1 - (1 - a) * w)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg zero_le_one (den3_pos_Icc ha ⟨hw.1.le, hw.2.le⟩).le)]
  rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal (int_I01_one_div_den3 ha) hnn,
    integral_I01_one_div_den3 ha, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos ha.1.le ha.2.le))
      (sub_pos.mpr ha.2).le)]

private lemma int_beukersTriple_base :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ 1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) unitCube := by
  have hc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ 1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) unitCube :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ (den3_pos hp.1.1 hp.1.2 hp.2).ne'
  refine ⟨hc.aestronglyMeasurable meas_unitCube, ?_⟩
  have hae : AEMeasurable (fun p : (ℝ × ℝ) × ℝ ↦ ‖1 / (1 - (1 - p.1.1 * p.1.2) * p.2)‖ₑ)
      ((volume.restrict unitSq).prod (volume.restrict I01)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hc.aestronglyMeasurable meas_unitCube).eNorm
  rw [HasFiniteIntegral, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hae,
    lintegral_congr_ae (by filter_upwards [ae_restrict_mem meas_unitSq] with q hq
                           exact lintegral_I01_one_div_den3 (mul_mem_I01 hq.1 hq.2))]
  exact int_neg_log_div.2

private lemma int_inner_of_cube {C : ℝ} (f : (ℝ × ℝ) × ℝ → ℝ) (hc : ContinuousOn f unitCube)
    (h : ∀ p ∈ unitCube, |f p| ≤ C / (1 - (1 - p.1.1 * p.1.2) * p.2)) :
    IntegrableOn (fun q : ℝ × ℝ ↦ ∫ w in I01, f (q, w)) unitSq := by
  have hF : IntegrableOn f unitCube := (int_beukersTriple_base.const_mul C).mono'
    (hc.aestronglyMeasurable meas_unitCube) <| by
      filter_upwards [ae_restrict_mem meas_unitCube] with p hp
      rw [Real.norm_eq_abs]; exact (h p hp).trans_eq (by ring)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
  simpa [IntegrableOn] using hF.integral_prod_left

private lemma int_unitSq_of_den3 {a C : ℝ} (ha : a ∈ I01) {f : ℝ × ℝ → ℝ}
    (hc : ContinuousOn f unitSq) (h : ∀ q ∈ unitSq, |f q| ≤ C / (1 - (1 - a * q.1) * q.2)) :
    IntegrableOn f unitSq := by
  have hbase : IntegrableOn (fun q : ℝ × ℝ ↦ 1 / (1 - (1 - a * q.1) * q.2)) unitSq := by
    have hc0 : ContinuousOn (fun q : ℝ × ℝ ↦ 1 / (1 - (1 - a * q.1) * q.2)) unitSq :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ (den3_pos ha hq.1 hq.2).ne'
    refine ⟨hc0.aestronglyMeasurable meas_unitSq, ?_⟩
    have hae : AEMeasurable (fun q : ℝ × ℝ ↦ ‖1 / (1 - (1 - a * q.1) * q.2)‖ₑ)
        ((volume.restrict I01).prod (volume.restrict I01)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hc0.aestronglyMeasurable meas_unitSq).eNorm
    rw [HasFiniteIntegral, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hae,
      lintegral_congr_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
                             exact lintegral_I01_one_div_den3 (mul_mem_I01 ha hy))]
    have hc1 : ContinuousOn (fun y : ℝ ↦ (-Real.log (a * y)) / (1 - a * y)) I01 :=
      (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun y (hy : y ∈ I01) ↦
        (mul_pos ha.1 hy.1).ne')).div (by fun_prop) fun y (hy : y ∈ I01) ↦
        (sub_pos.mpr (mul_mem_I01 ha hy).2).ne'
    refine ((int_I01_rpow.const_mul (2 * a ^ (-(1 / 2 : ℝ)))).mono'
      (hc1.aestronglyMeasurable measurableSet_Ioo) ?_).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hay := mul_mem_I01 ha hy
    rw [Real.norm_of_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hay.1.le hay.2.le))
      (sub_pos.mpr hay.2).le)]
    exact (neg_log_div_one_sub_le hay).trans_eq (by rw [Real.mul_rpow ha.1.le hy.1.le]; ring)
  exact int_unitSq_le (hbase.const_mul C) hc fun q hq ↦ (h q hq).trans_eq (by ring)

/-- Term-by-term geometric-series integration of $f(x)g(y)/(1 - x y)$ over $(0, 1)^2$. -/
theorem integral_unitSq_mul_div_one_sub {f g : ℝ → ℝ}
    (hf_nn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f x) (hg_nn : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g y)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2 / (1 - p.1 * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hf_i : ∀ k : ℕ, IntegrableOn (fun x ↦ f x * x ^ k) (Set.Ioo (0 : ℝ) 1))
    (hg_i : ∀ k : ℕ, IntegrableOn (fun y ↦ g y * y ^ k) (Set.Ioo (0 : ℝ) 1))
    (hsum : Summable (fun k : ℕ ↦
      (∫ x in Set.Ioo (0 : ℝ) 1, f x * x ^ k) * (∫ y in Set.Ioo (0 : ℝ) 1, g y * y ^ k))) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f p.1 * g p.2 / (1 - p.1 * p.2) =
      ∑' k : ℕ,
        (∫ x in Set.Ioo (0 : ℝ) 1, f x * x ^ k) * (∫ y in Set.Ioo (0 : ℝ) 1, g y * y ^ k) := by
  have hk : ∀ k : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦ (f p.1 * p.1 ^ k) * (g p.2 * p.2 ^ k))
      unitSq := fun k ↦ by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hf_i k).mul_prod (hg_i k)
  have hnn : 0 ≤ᵐ[volume.restrict unitSq] fun p : ℝ × ℝ ↦ f p.1 * g p.2 / (1 - p.1 * p.2) := by
    filter_upwards [ae_restrict_mem meas_unitSq] with p hp
    exact div_nonneg (mul_nonneg (hf_nn _ hp.1) (hg_nn _ hp.2))
      (sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2).le
  have htn : ∀ k : ℕ, 0 ≤ (∫ x in I01, f x * x ^ k) * (∫ y in I01, g y * y ^ k) := fun k ↦
    mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ hx ↦
        mul_nonneg (hf_nn _ hx) (pow_nonneg hx.1.le k))
      (setIntegral_nonneg measurableSet_Ioo fun _ hy ↦
        mul_nonneg (hg_nn _ hy) (pow_nonneg hy.1.le k))
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (tsum_nonneg htn)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.ofReal_tsum_of_nonneg htn hsum,
    lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem meas_unitSq] with p hp
      have hxy := mul_mem_I01 hp.1 hp.2
      have hg := (hasSum_geometric_of_lt_one hxy.1.le hxy.2).mul_left (f p.1 * g p.2)
      rw [show f p.1 * g p.2 / (1 - p.1 * p.2) = ∑' k : ℕ, (f p.1 * p.1 ^ k) * (g p.2 * p.2 ^ k) by
          rw [div_eq_mul_inv, ← hg.tsum_eq]; exact tsum_congr fun k ↦ by rw [mul_pow]; ring,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (mul_nonneg (hf_nn _ hp.1)
          (pow_nonneg hp.1.1.le k)) (mul_nonneg (hg_nn _ hp.2) (pow_nonneg hp.2.1.le k)))
          (hg.summable.congr fun k ↦ by rw [mul_pow]; ring)]),
    lintegral_tsum fun k ↦ (hk k).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  refine tsum_congr fun k ↦ ?_
  have hknn : 0 ≤ᵐ[volume.restrict unitSq]
      fun p : ℝ × ℝ ↦ (f p.1 * p.1 ^ k) * (g p.2 * p.2 ^ k) := by
    filter_upwards [ae_restrict_mem meas_unitSq] with p hp
    exact mul_nonneg (mul_nonneg (hf_nn _ hp.1) (pow_nonneg hp.1.1.le k))
      (mul_nonneg (hg_nn _ hp.2) (pow_nonneg hp.2.1.le k))
  rw [← ofReal_integral_eq_lintegral_ofReal (hk k) hknn, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := fun x ↦ f x * x ^ k) (g := fun y ↦ g y * y ^ k)]

/-! #### Rodrigues integration by parts for shifted Legendre polynomials -/

private noncomputable abbrev rodriguesPoly (n : ℕ) : ℝ[X] := X ^ n * (1 - X) ^ n

private lemma exists_bound_Pn (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I01, |Pn n t| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := Pn n)
    (Polynomial.continuous_aeval (shiftedLegendre n)).continuousOn
  exact ⟨max C₀ 0, le_max_right _ _, fun t ht ↦
    (Real.norm_eq_abs _ ▸ hC₀ t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)⟩

private lemma abs_Pn_mul_one_sub_le {n : ℕ} {C a b c : ℝ} (hP : ∀ t ∈ I01, |Pn n t| ≤ C)
    (ha : a ∈ I01) (hb : b ∈ I01) (hc : c ∈ I01) :
    |Pn n a * (1 - b) ^ n * (1 - c) ^ n / (1 - (1 - a * b) * c)| ≤ C / (1 - (1 - a * b) * c) := by
  have hd := den3_pos ha hb hc
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sub_pos.mpr hb.2).le n),
    abs_of_nonneg (pow_nonneg (sub_pos.mpr hc.2).le n), abs_of_pos hd]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _)
    (pow_nonneg (sub_pos.mpr hb.2).le n)) (one_sub_pow_le hc n)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (one_sub_pow_le hb n)).trans (hP _ ha))) hd.le

private lemma factorial_mul_Pn (n : ℕ) (t : ℝ) :
    (n.factorial : ℝ) * Pn n t = (derivative^[n] (rodriguesPoly n)).eval t := by
  have hmap : ∀ (k : ℕ) (p : ℤ[X]), (derivative^[k] p).map (Int.castRingHom ℝ) =
      derivative^[k] (p.map (Int.castRingHom ℝ)) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro p; simp only [Function.iterate_succ_apply]; rw [ih, derivative_map]
  have h := congrArg (eval t ∘ Polynomial.map (Int.castRingHom ℝ))
    (factorial_mul_shiftedLegendre_eq n)
  dsimp only [Function.comp_apply] at h
  rw [Polynomial.map_mul, Polynomial.map_natCast, hmap, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, eval_mul,
    eval_natCast, eval_map, ← algebraMap_int_eq ℝ] at h
  simpa only [aeval_def] using h

private lemma exists_factor_deriv_rodrigues : ∀ (k n : ℕ), k ≤ n →
    ∃ r : ℝ[X], derivative^[k] (rodriguesPoly n) = X ^ (n - k) * (1 - X) ^ (n - k) * r
  | 0, _, _ => ⟨1, by simp [rodriguesPoly]⟩
  | k + 1, n, hk => by
    obtain ⟨r, hr⟩ := exists_factor_deriv_rodrigues k n (Nat.le_of_succ_le hk)
    set u : ℕ := n - (k + 1)
    refine ⟨((C ((u + 1 : ℕ) : ℝ) * (1 - X) - C ((u + 1 : ℕ) : ℝ) * X) * r +
      X * (1 - X) * r.derivative), ?_⟩
    rw [Function.iterate_succ_apply', hr, show n - k = u + 1 by omega]
    simp only [derivative_mul, derivative_pow, derivative_X, derivative_sub, derivative_one,
      zero_sub, mul_one, mul_neg, Nat.add_sub_cancel, C_eq_natCast]; ring

private lemma ibp_rodrigues_linear {n : ℕ} {a b : ℝ}
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a + b * t) : ∀ m ≤ n,
      ∫ t in (0 : ℝ)..1, (rodriguesPoly n).eval t *
          ((n.factorial : ℝ) * b ^ n / (a + b * t) ^ (n + 1)) =
        ∫ t in (0 : ℝ)..1, (derivative^[m] (rodriguesPoly n)).eval t *
          (((n - m).factorial : ℝ) * b ^ (n - m) / (a + b * t) ^ (n - m + 1))
  | 0, _ => by simp
  | m + 1, hm => by
    rw [ibp_rodrigues_linear hpos m (Nat.le_of_succ_le hm)]
    let q : ℝ[X] := derivative^[m] (rodriguesPoly n); let k : ℕ := n - (m + 1)
    let v : ℝ → ℝ := fun t ↦ (k.factorial : ℝ) * b ^ k / (a + b * t) ^ (k + 1)
    let v' : ℝ → ℝ := fun t ↦ -(((k + 1).factorial : ℝ) * b ^ (k + 1) / (a + b * t) ^ (k + 2))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (v := v) (v' := v')
      (fun t _ ↦ Polynomial.hasDerivAt q t) (fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; have hd := (hpos t ht).ne'
        refine ((((by simpa using ((hasDerivAt_id t).const_mul b).const_add a :
          HasDerivAt (fun s : ℝ ↦ a + b * s) b t).fun_pow (k + 1)).inv
            (pow_ne_zero (k + 1) hd)).const_mul ((k.factorial : ℝ) * b ^ k)).congr_deriv ?_
        dsimp only [v']; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ b k]
        push_cast; field_simp [hd]; ring)
      ((by fun_prop : Continuous fun t : ℝ ↦ q.derivative.eval t).intervalIntegrable 0 1)
      (ContinuousOn.intervalIntegrable <| ContinuousOn.neg <| ContinuousOn.div (by fun_prop)
        (by fun_prop) fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht; exact pow_ne_zero (k + 2) (hpos t ht).ne')
    obtain ⟨r, hr⟩ := exists_factor_deriv_rodrigues m n (by omega)
    rw [show q.eval 0 = 0 by simp [q, hr, zero_pow (by omega : n - m ≠ 0)],
      show q.eval 1 = 0 by simp [q, hr, zero_pow (by omega : n - m ≠ 0)],
      zero_mul, zero_mul, sub_self, zero_sub] at hibp
    rw [show ∫ t in (0 : ℝ)..1, (derivative^[m] (rodriguesPoly n)).eval t *
          (((n - m).factorial : ℝ) * b ^ (n - m) / (a + b * t) ^ (n - m + 1)) =
        -(∫ t in (0 : ℝ)..1, q.eval t * v' t) by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [v', q, k]; rw [show n - m = n - (m + 1) + 1 by omega]; ring, hibp, neg_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [v, k, q]; rw [Function.iterate_succ_apply']

/-- Rodrigues $n$-fold integration by parts for $\int_0^1 P_n(t)/(a + b t)\,dt$. -/
theorem integral_shiftedLegendre_div_linear {n : ℕ} {a b : ℝ}
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a + b * t) :
    ∫ t in Set.Ioo (0 : ℝ) 1, b ^ n * t ^ n * (1 - t) ^ n / (a + b * t) ^ (n + 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval t (Polynomial.shiftedLegendre n) / (a + b * t) := by
  rw [setIntegral_I01_eq, setIntegral_I01_eq]
  have hibp := ibp_rodrigues_linear (n := n) hpos n le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add,
    pow_one] at hibp
  rw [show ∫ t in (0 : ℝ)..1, (rodriguesPoly n).eval t *
          ((n.factorial : ℝ) * b ^ n / (a + b * t) ^ (n + 1)) =
        (n.factorial : ℝ) * ∫ t in (0 : ℝ)..1,
          b ^ n * t ^ n * (1 - t) ^ n / (a + b * t) ^ (n + 1) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp [rodriguesPoly]; ring,
    show ∫ t in (0 : ℝ)..1, (derivative^[n] (rodriguesPoly n)).eval t * (1 / (a + b * t)) =
        (n.factorial : ℝ) * ∫ t in (0 : ℝ)..1, Pn n t / (a + b * t) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [← factorial_mul_Pn]; ring] at hibp
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hibp

private lemma integral_I01_Pn_div_den3 (n : ℕ) {a w : ℝ} (ha : a ∈ I01) (hw : w ∈ I01) :
    ∫ t in I01, Pn n t / (1 - (1 - a * t) * w) =
      ∫ t in I01, (a * w) ^ n * t ^ n * (1 - t) ^ n / (1 - (1 - a * t) * w) ^ (n + 1) := by
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - w) + (a * w) * t := fun t ht ↦ by
    have := mul_pos ha.1 hw.1; nlinarith [hw.2, ht.1]
  simpa only [show ∀ t : ℝ, (1 - w) + a * w * t = 1 - (1 - a * t) * w from fun _ ↦ by ring] using
    (integral_shiftedLegendre_div_linear (n := n) hpos).symm

/-! ### Section 1: Asymptotic Bound and Bilinear Expansion for $d_n = \mathrm{lcm}(1, \dots, n)$ -/

/-- Asymptotic prime-number-theorem bound $d_n^k \le e^{(k + \delta) n}$ for large $n$. -/
theorem eventually_lcmUpto_pow_le_exp (k : ℕ) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((Nat.lcmUpto n ^ k : ℕ) : ℝ) ≤ Real.exp (((k : ℝ) + δ) * (n : ℝ)) := by
  have hlim := PaperLib.Nat.tendsto_log_progressionLcm_div (a := 1) (b := 1) zero_lt_one
    zero_lt_one (Nat.coprime_one_left 1)
  simp only [Nat.cast_one, PaperLib.Nat.coprimeRecipMean_one, mul_one] at hlim
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (Iio_mem_nhds (by linarith [div_pos hδ hk_pos] : (1 : ℝ) < 1 + δ / k))]
    with n hn hlt
  have hle : Nat.lcmUpto n ≤ PaperLib.Nat.progressionLcm 1 1 n := by
    rw [PaperLib.Nat.progressionLcm_one_one]
    exact Nat.le_of_dvd (Nat.lcmUpto_pos (n + 1)) (Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ n))
  have hpos : (0 : ℝ) < Nat.lcmUpto n := Nat.cast_pos.mpr (Nat.lcmUpto_pos n)
  have hexp : (Nat.lcmUpto n : ℝ) ≤ Real.exp ((1 + δ / k) * (n : ℝ)) :=
    (Real.log_le_iff_le_exp hpos).mp <| (Real.log_le_log hpos (Nat.cast_le.mpr hle)).trans
      ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hlt).le
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ hpos.le hexp k).trans_eq
    (by rw [← Real.exp_nat_mul]; congr 1; field_simp [hk_pos.ne'])

private lemma inv_mul_pow_eq_div_lcm {n x y k : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    ∃ u : ℤ, 1 / ((x : ℝ) * (y : ℝ) ^ k) = (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ (k + 1)) := by
  set d : ℕ := Nat.lcmUpto n; refine ⟨((d / x) * (d / y) ^ k : ℕ), ?_⟩
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos n).ne'
  rw [Int.cast_natCast, div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))) (pow_ne_zero (k + 1) hd0), one_mul]
  exact_mod_cast (calc d ^ (k + 1) = d * d ^ k := pow_succ' d k
    _ = (x * (d / x)) * (y * (d / y)) ^ k := by
        rw [Nat.mul_div_cancel' (Nat.dvd_lcmUpto hx1 hxn),
          Nat.mul_div_cancel' (Nat.dvd_lcmUpto hy1 hyn)]
    _ = (d / x) * (d / y) ^ k * (x * y ^ k) := by rw [mul_pow]; ring)

private lemma exists_sum_div_lcm {ι : Type*} (n k : ℕ) (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, ∃ u : ℤ, f i = (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ k)) :
    ∃ u : ℤ, ∑ i ∈ S, f i = (u : ℝ) / ((Nat.lcmUpto n : ℝ) ^ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨u₁, hu₁⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨u₂, hu₂⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨u₁ + u₂, by rw [Finset.sum_insert ha, hu₁, hu₂, Int.cast_add, add_div]⟩

/-- Bilinear expansion of $\iint_{(0,1)^2} K(x,y) P(x) Q(y)\,dx\,dy$ for integer polynomials. -/
theorem integral_unitSq_poly_mul {K : ℝ × ℝ → ℝ} (n : ℕ) (P Q : ℤ[X])
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (hint : ∀ r s, IntegrableOn (fun p : ℝ × ℝ ↦ K p * p.1 ^ r * p.2 ^ s)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
        K (x, y) * Polynomial.aeval x P * Polynomial.aeval y Q) =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        ((P.coeff r * Q.coeff s : ℤ) : ℝ) *
          ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, K p * p.1 ^ r * p.2 ^ s := by
  let I : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hae : ∀ (R : ℤ[X]), R.natDegree ≤ n → ∀ (t : ℝ),
      (aeval t R : ℝ) = ∑ r ∈ Finset.range (n + 1), (R.coeff r : ℝ) * t ^ r := fun R hR t ↦ by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hR)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.smul_def]
  have hpt : ∀ p ∈ unitSq, K p * aeval p.1 P * aeval p.2 Q =
      ∑ rs ∈ I, ((P.coeff rs.1 * Q.coeff rs.2 : ℤ) : ℝ) * (K p * p.1 ^ rs.1 * p.2 ^ rs.2) :=
    fun p _ ↦ by
      rw [hae P hP p.1, hae Q hQ p.2, Finset.sum_product]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  obtain ⟨hsum_int, hsum_eq⟩ := setIntegral_finset_sum_real I (S := unitSq)
    (f := fun rs p ↦ ((P.coeff rs.1 * Q.coeff rs.2 : ℤ) : ℝ) * (K p * p.1 ^ rs.1 * p.2 ^ rs.2))
    fun rs _ ↦ (hint rs.1 rs.2).const_mul _
  have hprod := setIntegral_prod (fun p : ℝ × ℝ ↦ K p * aeval p.1 P * aeval p.2 Q)
    (by rw [← Measure.volume_eq_prod]
        exact hsum_int.congr_fun (fun p hp ↦ (hpt p hp).symm) meas_unitSq)
  rw [← hprod, ← Measure.volume_eq_prod, setIntegral_congr_fun meas_unitSq hpt, hsum_eq,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [MeasureTheory.integral_const_mul]

/-! ### Section 2: Beukers Triple Integral, Shifted Legendre Representations, and Apéry Numbers -/

/-- Beukers's triple integral
$I_n = \int_0^1 \int_0^1 \int_0^1 \frac{x^n(1-x)^n y^n(1-y)^n w^n(1-w)^n}{(1 - (1 - x y) w)^{n+1}}
\,dw\,dy\,dx$. -/
noncomputable def beukersTripleIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
      (1 - (1 - x * y) * w) ^ (n + 1)

/-- Definitional triple-integral formula for `beukersTripleIntegral`. -/
theorem beukersTripleIntegral_def (n : ℕ) :
    beukersTripleIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
        x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
          (1 - (1 - x * y) * w) ^ (n + 1) := by rw [beukersTripleIntegral]

private noncomputable def beukersMonomialIntegral (r s : ℕ) : ℝ :=
  ∫ p in unitSq, (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s

private lemma beukersMonomialIntegral_symm (r s : ℕ) :
    beukersMonomialIntegral r s = beukersMonomialIntegral s r := by
  rw [beukersMonomialIntegral, Measure.volume_eq_prod, ← setIntegral_prod_swap,
    ← Measure.volume_eq_prod]
  exact setIntegral_congr_fun meas_unitSq fun _ _ ↦ by dsimp only [Prod.swap]; ring_nf

private lemma int_neg_log_fst_div (r s : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ r * (-Real.log p.1) * p.2 ^ s / (1 - p.1 * p.2)) unitSq :=
  int_unitSq_le int_neg_log_div
    ((((by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ r) unitSq).mul
      (ContinuousOn.neg (ContinuousOn.log continuous_fst.continuousOn
        fun (p : ℝ × ℝ) (hp : p ∈ unitSq) ↦ hp.1.1.ne'))).mul (by fun_prop)).div (by fun_prop)
      fun (p : ℝ × ℝ) (hp : p ∈ unitSq) ↦ (sub_pos.mpr (mul_mem_I01 hp.1 hp.2).2).ne')
    fun p hp ↦ by
      have hxy := mul_mem_I01 hp.1 hp.2
      have h1 : 0 ≤ -Real.log p.1 := neg_nonneg.mpr (Real.log_nonpos hp.1.1.le hp.1.2.le)
      have h2 : 0 ≤ -Real.log p.2 := neg_nonneg.mpr (Real.log_nonpos hp.2.1.le hp.2.2.le)
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp.1.1.le r) h1)
        (pow_nonneg hp.2.1.le s)) (sub_pos.mpr hxy.2).le)]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hxy.2).le
      rw [Real.log_mul hp.1.1.ne' hp.2.1.ne', neg_add]
      have hle := (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hp.1.1.le r) h1)
        (pow_le_one₀ (n := s) hp.2.1.le hp.2.2.le)).trans
        (mul_le_of_le_one_left h1 (pow_le_one₀ (n := r) hp.1.1.le hp.1.2.le))
      linarith

private lemma int_neg_log_snd_div (r s : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.2 ^ s * (-Real.log p.2) * p.1 ^ r / (1 - p.2 * p.1))
      unitSq := by
  have h := int_neg_log_fst_div s r
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h ⊢; exact h.swap

private lemma int_beukersMonomial (r s : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s)
      unitSq :=
  ((int_neg_log_fst_div r s).add (int_neg_log_snd_div r s)).congr_fun (fun p hp ↦ by
    rw [Pi.add_apply, Real.log_mul hp.1.1.ne' hp.2.1.ne', mul_comm p.2 p.1]; ring) meas_unitSq

private lemma summable_inv_sq_mul_inv (r s : ℕ) :
    Summable (fun k : ℕ ↦ 1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1))) :=
  (Harmonic.summable_one_div_nat_add_one_pow (by decide : 2 ≤ 3)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦
      (mul_le_mul (by gcongr; omega : 1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2)
        (by gcongr; omega : 1 / (((s + k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1)) (by positivity)
        (by positivity)).trans_eq (by rw [div_mul_div_comm, one_mul, ← pow_succ])

private lemma integral_neg_log_fst_div (r s : ℕ) :
    ∫ p in unitSq, p.1 ^ r * (-Real.log p.1) * p.2 ^ s / (1 - p.1 * p.2) =
      ∑' k : ℕ, 1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) := by
  have hf : ∀ k : ℕ, (∫ x in I01, x ^ r * (-Real.log x) * x ^ k) =
      1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 := fun k ↦ (setIntegral_congr_fun measurableSet_Ioo
        fun _ _ ↦ by rw [pow_add]; ring).trans (integral_I01_pow_neg_log (r + k))
  have hg : ∀ k : ℕ, (∫ y in I01, y ^ s * y ^ k) = 1 / (((s + k : ℕ) : ℝ) + 1) := fun k ↦
    (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [pow_add]).trans (integral_I01_pow _)
  simpa only [hf, hg] using integral_unitSq_mul_div_one_sub
    (f := fun x : ℝ ↦ x ^ r * (-Real.log x)) (g := fun y : ℝ ↦ y ^ s)
    (fun _ hx ↦ mul_nonneg (pow_nonneg hx.1.le r)
      (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)))
    (fun _ hy ↦ pow_nonneg hy.1.le s) (int_neg_log_fst_div r s)
    (fun k ↦ (int_I01_pow_neg_log (r + k)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [pow_add]; ring) measurableSet_Ioo)
    (fun k ↦ (int_I01_pow (s + k)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [pow_add]) measurableSet_Ioo)
    (by simpa only [hf, hg] using summable_inv_sq_mul_inv r s)

private lemma beukersMonomialIntegral_eq_tsum (r s : ℕ) :
    beukersMonomialIntegral r s =
      ∑' k : ℕ, (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2)) := by
  rw [beukersMonomialIntegral, show (∫ p in unitSq,
        (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s) =
      (∫ p in unitSq, p.1 ^ r * (-Real.log p.1) * p.2 ^ s / (1 - p.1 * p.2)) +
        (∫ p in unitSq, p.2 ^ s * (-Real.log p.2) * p.1 ^ r / (1 - p.2 * p.1)) by
      rw [← integral_add (int_neg_log_fst_div r s) (int_neg_log_snd_div r s)]
      exact setIntegral_congr_fun meas_unitSq fun p hp ↦ by
        rw [Real.log_mul hp.1.1.ne' hp.2.1.ne', mul_comm p.2 p.1]; ring,
    show (∫ p in unitSq, p.2 ^ s * (-Real.log p.2) * p.1 ^ r / (1 - p.2 * p.1)) =
      ∫ p in unitSq, p.1 ^ s * (-Real.log p.1) * p.2 ^ r / (1 - p.1 * p.2) by
      rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]; rfl,
    integral_neg_log_fst_div r s, integral_neg_log_fst_div s r,
    ← Summable.tsum_add (summable_inv_sq_mul_inv r s) (summable_inv_sq_mul_inv s r)]
  exact tsum_congr fun _ ↦ by ring

private lemma beukersMonomialIntegral_self (r : ℕ) :
    beukersMonomialIntegral r r =
      2 * ((riemannZeta 3).re - ∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) ^ 3) := by
  rw [beukersMonomialIntegral_eq_tsum,
    show (∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) ^ 3) = Harmonic.genHarmonic r 3 by
      simpa using (Harmonic.genHarmonic_natCast r 3).symm,
    ← (by simpa using Harmonic.tsum_one_div_nat_add_pow (by decide : 2 ≤ 3) r :
      (∑' k : ℕ, 1 / ((k : ℝ) + (r : ℝ) + 1) ^ 3) = (riemannZeta 3).re - Harmonic.genHarmonic r 3),
    ← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    have hne : ((r + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring

private lemma beukersMonomialIntegral_of_lt {r s : ℕ} (hsr : s < r) :
    beukersMonomialIntegral r s =
      (1 / ((r - s : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc (s + 1) r, 1 / (m : ℝ) ^ 2 := by
  rw [beukersMonomialIntegral_eq_tsum]
  have hterm : ∀ k : ℕ, 1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2) =
      (1 / ((r - s : ℕ) : ℝ)) *
        (1 / ((k : ℝ) + (s : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + (r : ℝ) + 1) ^ 2) := fun k ↦ by
    have ha : (k : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
    have hb : (k : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
    have hsub : (r : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hsr).ne'
    rw [Nat.cast_sub hsr.le]; push_cast
    rw [show (r : ℝ) + (k : ℝ) + 1 = (k : ℝ) + (r : ℝ) + 1 by ring,
      show (s : ℝ) + (k : ℝ) + 1 = (k : ℝ) + (s : ℝ) + 1 by ring]
    field_simp [hsub, ha, hb]; ring
  have hsum : ∀ m : ℕ, Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + (m : ℝ) + 1) ^ 2) := fun m ↦
    (Harmonic.summable_one_div_nat_add_one_pow (by decide : 2 ≤ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ by gcongr; linarith
  simp_rw [hterm, tsum_mul_left]; rw [Summable.tsum_sub (hsum s) (hsum r)]
  have hs := Harmonic.tsum_one_div_nat_add_pow (by decide : 2 ≤ 2) s
  have hr := Harmonic.tsum_one_div_nat_add_pow (by decide : 2 ≤ 2) r
  simp only [Nat.cast_ofNat] at hs hr; rw [hs, hr, sub_sub_sub_cancel_left]; congr 1
  have h1 : ∀ m, Harmonic.genHarmonic m 2 = ∑ i ∈ Finset.Icc 1 m, 1 / (i : ℝ) ^ 2 := fun m ↦ by
    simpa using Harmonic.genHarmonic_natCast m 2
  rw [h1 r, h1 s, show Finset.Icc 1 r = Finset.Icc 1 s ∪ Finset.Icc (s + 1) r by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega), add_sub_cancel_left]

/-- Base evaluation $I_0 = 2\,\mathrm{Re}\,\zeta(3)$. -/
theorem beukersTripleIntegral_zero : beukersTripleIntegral 0 = 2 * (riemannZeta 3).re := by
  rw [beukersTripleIntegral_def]
  have hprod := setIntegral_prod (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2))
    (by rw [← Measure.volume_eq_prod]; exact int_neg_log_div)
  rw [show (∫ x in I01, ∫ y in I01, ∫ w in I01, x ^ 0 * (1 - x) ^ 0 * y ^ 0 * (1 - y) ^ 0 *
        w ^ 0 * (1 - w) ^ 0 / (1 - (1 - x * y) * w) ^ (0 + 1)) =
      ∫ x in I01, ∫ y in I01, (-Real.log (x * y)) / (1 - x * y) from
      setIntegral_congr_fun measurableSet_Ioo fun _ hx ↦ setIntegral_congr_fun measurableSet_Ioo
        fun _ hy ↦ by simpa only [pow_zero, mul_one, zero_add, pow_one] using
          integral_I01_one_div_den3 (mul_mem_I01 hx hy),
    ← hprod, ← Measure.volume_eq_prod]
  simpa [beukersMonomialIntegral, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0)] using
    beukersMonomialIntegral_self 0

private lemma integral_I01_w_subst (n : ℕ) {a : ℝ} (ha : a ∈ I01) :
    ∫ w in I01, w ^ n / (1 - (1 - a) * w) ^ (n + 1) =
      ∫ v in I01, (1 - v) ^ n / (a ^ n * (1 - (1 - a) * v)) := by
  rw [setIntegral_I01_eq, setIntegral_I01_eq]
  let φ : ℝ → ℝ := fun v ↦ (1 - v) / (1 - (1 - a) * v)
  let φ' : ℝ → ℝ := fun v ↦ -a / (1 - (1 - a) * v) ^ 2
  let g : ℝ → ℝ := fun w ↦ w ^ n / (1 - (1 - a) * w) ^ (n + 1)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (f := φ) (f' := φ') (g := g)
    (fun v hv ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hv; have hd := (den3_pos_Icc ha hv).ne'
      exact ((by simpa using (hasDerivAt_id v).const_sub 1 :
          HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) v).div
        (by simpa using ((hasDerivAt_id v).const_mul (1 - a)).const_sub 1 :
          HasDerivAt (fun t : ℝ ↦ 1 - (1 - a) * t) (-(1 - a)) v) hd).congr_deriv
        (by dsimp only [φ']; field_simp [hd]; ring))
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hv; exact pow_ne_zero 2 (den3_pos_Icc ha hv).ne')
    ((ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦
      pow_ne_zero (n + 1) (den3_pos_Icc ha hw).ne').mono <| by
      rintro _ ⟨v, hv, rfl⟩; rw [Set.uIcc_of_le zero_le_one] at hv; have hd := den3_pos_Icc ha hv
      exact ⟨div_nonneg (by linarith [hv.2]) hd.le,
        (div_le_one hd).mpr (by nlinarith [ha.1, hv.1])⟩)
  rw [show φ 0 = 1 by simp [φ], show φ 1 = 0 by simp [φ],
    intervalIntegral.integral_symm 0 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  rw [show (fun w : ℝ ↦ w ^ n / (1 - (1 - a) * w) ^ (n + 1)) = g from rfl,
    show ∫ w in (0 : ℝ)..1, g w = ∫ v in (0 : ℝ)..1, -(g (φ v) * φ' v) by
      rw [intervalIntegral.integral_neg]; linarith]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hv; set d : ℝ := 1 - (1 - a) * v
  have hd : d ≠ 0 := (den3_pos_Icc ha hv).ne'
  have h1m : 1 - (1 - a) * φ v = a / d := by
    change 1 - (1 - a) * ((1 - v) / d) = a / d; field_simp [hd]; dsimp only [d]; ring
  dsimp only [g, φ']; rw [h1m]
  change -(((1 - v) / d) ^ n / (a / d) ^ (n + 1) * (-a / d ^ 2)) = _
  rw [div_pow, div_pow, pow_succ a n, pow_succ d n]; field_simp [ha.1.ne', hd]

private lemma beukers_triple_ibp_x (n : ℕ) {y : ℝ} (hy : y ∈ I01) :
    (∫ x in I01, ∫ w in I01, Pn n x * Pn n y / (1 - (1 - x * y) * w)) =
      ∫ x in I01, ∫ v in I01, Pn n y * (1 - x) ^ n * (1 - v) ^ n / (1 - (1 - x * y) * v) := by
  obtain ⟨C, hC, hP⟩ := exists_bound_Pn n
  have hintA : IntegrableOn (fun q : ℝ × ℝ ↦ Pn n q.1 * Pn n y / (1 - (1 - q.1 * y) * q.2))
      unitSq := int_unitSq_of_den3 (C := C * C) hy
    ((((Polynomial.continuous_aeval _).comp continuous_fst).continuousOn.mul continuousOn_const).div
      (by fun_prop) fun q (hq : q ∈ unitSq) ↦ (den3_pos hq.1 hy hq.2).ne') fun q hq ↦ by
    have hd := den3_pos hy hq.1 hq.2; rw [mul_comm q.1 y, abs_div, abs_mul, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (mul_le_mul (hP _ hq.1) (hP _ hy) (abs_nonneg _) hC) hd.le
  have hintB : IntegrableOn (fun q : ℝ × ℝ ↦ Pn n y * q.1 ^ n * (1 - q.1) ^ n * y ^ n * q.2 ^ n /
      (1 - (1 - q.1 * y) * q.2) ^ (n + 1)) unitSq := int_unitSq_of_den3 (C := C) hy
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun q (hq : q ∈ unitSq) ↦
      pow_ne_zero (n + 1) (den3_pos hq.1 hy hq.2).ne') fun q hq ↦ by
    have hd := den3_pos hy hq.1 hq.2
    have hnn : 0 ≤ y ^ n * q.1 ^ n * q.2 ^ n / (1 - (1 - y * q.1) * q.2) ^ (n + 1) := by
      have := hy.1.le; have := hq.1.1.le; have := hq.2.1.le; positivity
    rw [show Pn n y * q.1 ^ n * (1 - q.1) ^ n * y ^ n * q.2 ^ n /
          (1 - (1 - q.1 * y) * q.2) ^ (n + 1) = Pn n y * (1 - q.1) ^ n *
          (y ^ n * q.1 ^ n * q.2 ^ n / (1 - (1 - y * q.1) * q.2) ^ (n + 1)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sub_pos.mpr hq.1.2).le n), abs_of_nonneg hnn]
    exact (mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (one_sub_pow_le hq.1 n)).trans
      (hP _ hy)) (mul_pow_div_den3_le n hy hq.1 hq.2) hnn hC).trans_eq (by ring)
  rw [setIntegral_I01_swap _ hintA, show (∫ w in I01, ∫ x in I01,
        Pn n x * Pn n y / (1 - (1 - x * y) * w)) =
      ∫ w in I01, ∫ x in I01,
        Pn n y * x ^ n * (1 - x) ^ n * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1) from
      setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
        rw [integral_I01_mul_eq (Pn n y) (fun x ↦ Pn n x / (1 - (1 - y * x) * w))
            (fun _ _ ↦ by ring),
          integral_I01_Pn_div_den3 n hy hw, ← MeasureTheory.integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [mul_pow]; ring,
    ← setIntegral_I01_swap _ hintB]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hxy := mul_mem_I01 hx hy
  rw [integral_I01_mul_eq (Pn n y * (1 - x) ^ n * (x * y) ^ n)
      (fun w ↦ w ^ n / (1 - (1 - x * y) * w) ^ (n + 1)) (fun _ _ ↦ by rw [mul_pow]; ring),
    integral_I01_w_subst n hxy, ← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    field_simp [(pow_pos hxy.1 n).ne']

private lemma beukers_triple_ibp_y (n : ℕ) {x : ℝ} (hx : x ∈ I01) :
    (∫ y in I01, ∫ v in I01, Pn n y * (1 - x) ^ n * (1 - v) ^ n / (1 - (1 - x * y) * v)) =
      ∫ y in I01, ∫ w in I01, beukers3 n ((x, y), w) := by
  obtain ⟨C, _, hP⟩ := exists_bound_Pn n
  have hintC : IntegrableOn (fun q : ℝ × ℝ ↦
      Pn n q.1 * (1 - x) ^ n * (1 - q.2) ^ n / (1 - (1 - x * q.1) * q.2)) unitSq :=
    int_unitSq_of_den3 (C := C) hx
      (((((Polynomial.continuous_aeval _).comp continuous_fst).continuousOn.mul
        continuousOn_const).mul (by fun_prop)).div (by fun_prop)
        fun q (hq : q ∈ unitSq) ↦ (den3_pos hx hq.1 hq.2).ne') fun q hq ↦ by
    rw [mul_comm x q.1]; exact abs_Pn_mul_one_sub_le hP hq.1 hx hq.2
  have hintD : IntegrableOn (fun q : ℝ × ℝ ↦ beukers3 n ((x, q.1), q.2)) unitSq :=
    int_unitSq_of_den3 (C := 1) hx (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun q (hq : q ∈ unitSq) ↦ pow_ne_zero (n + 1) (den3_pos hx hq.1 hq.2).ne') fun q hq ↦ by
    have := den3_pos hx hq.1 hq.2; have := hx.1.le; have := hq.1.1.le; have := hq.2.1.le
    have := (sub_pos.mpr hx.2).le; have := (sub_pos.mpr hq.1.2).le; have := (sub_pos.mpr hq.2.2).le
    rw [show beukers3 n ((x, q.1), q.2) = ((1 - x) ^ n * (1 - q.1) ^ n * (1 - q.2) ^ n) *
        (x ^ n * q.1 ^ n * q.2 ^ n / (1 - (1 - x * q.1) * q.2) ^ (n + 1)) by
      dsimp only [beukers3]; ring, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) <|
      (mul_le_of_le_one_right (by positivity) (one_sub_pow_le hq.2 n)).trans
        ((mul_le_of_le_one_right (by positivity) (one_sub_pow_le hq.1 n)).trans
          (one_sub_pow_le hx n))).trans (mul_pow_div_den3_le n hx hq.1 hq.2)
  rw [setIntegral_I01_swap _ hintC, setIntegral_I01_swap _ hintD]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  rw [integral_I01_mul_eq ((1 - x) ^ n * (1 - v) ^ n) (fun y ↦ Pn n y / (1 - (1 - x * y) * v))
      (fun _ _ ↦ by ring), integral_I01_Pn_div_den3 n hx hv, ← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    dsimp only [beukers3]; rw [mul_pow]; ring

/-- Shifted Legendre triple-integral representation of Beukers's triple integral, obtained by
writing $\frac{-\log(x y)}{1 - x y} = \int_0^1 \frac{dw}{1 - (1 - x y) w}$. -/
theorem beukersTripleIntegral_eq_shiftedLegendre_triple (n : ℕ) :
    beukersTripleIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval x (Polynomial.shiftedLegendre n) *
          Polynomial.aeval y (Polynomial.shiftedLegendre n) / (1 - (1 - x * y) * w) := by
  obtain ⟨C, hC, hP⟩ := exists_bound_Pn n
  have hint1 := int_inner_of_cube (C := C * C)
    (fun p : (ℝ × ℝ) × ℝ ↦ Pn n p.1.1 * Pn n p.1.2 / (1 - (1 - p.1.1 * p.1.2) * p.2))
    (((((Polynomial.continuous_aeval _).comp (continuous_fst.comp continuous_fst)).mul
      ((Polynomial.continuous_aeval _).comp (continuous_snd.comp continuous_fst))).continuousOn).div
      (by fun_prop) fun p (hp : p ∈ unitCube) ↦ (den3_pos hp.1.1 hp.1.2 hp.2).ne') fun p hp ↦ by
    have hd := den3_pos hp.1.1 hp.1.2 hp.2; rw [abs_div, abs_mul, abs_of_pos hd]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hP _ hp.1.1) (hP _ hp.1.2) (abs_nonneg _) hC) hd.le
  have hint2 := int_inner_of_cube (C := C)
    (fun p : (ℝ × ℝ) × ℝ ↦
      Pn n p.1.1 * (1 - p.1.2) ^ n * (1 - p.2) ^ n / (1 - (1 - p.1.2 * p.1.1) * p.2))
    (((((Polynomial.continuous_aeval _).comp (continuous_fst.comp continuous_fst)).continuousOn.mul
      (by fun_prop)).mul (by fun_prop)).div (by fun_prop)
      fun p (hp : p ∈ unitCube) ↦ (den3_pos hp.1.2 hp.1.1 hp.2).ne') fun p hp ↦ by
    rw [mul_comm p.1.2 p.1.1]; exact abs_Pn_mul_one_sub_le hP hp.1.1 hp.1.2 hp.2
  symm; calc
    (∫ x in I01, ∫ y in I01, ∫ w in I01, Pn n x * Pn n y / (1 - (1 - x * y) * w))
      = ∫ y in I01, ∫ x in I01, ∫ w in I01, Pn n x * Pn n y / (1 - (1 - x * y) * w) :=
        setIntegral_I01_swap _ hint1
    _ = ∫ y in I01, ∫ x in I01, ∫ v in I01,
          Pn n y * (1 - x) ^ n * (1 - v) ^ n / (1 - (1 - x * y) * v) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ hy ↦ beukers_triple_ibp_x n hy
    _ = ∫ x in I01, ∫ y in I01, ∫ v in I01,
          Pn n y * (1 - x) ^ n * (1 - v) ^ n / (1 - (1 - x * y) * v) :=
        setIntegral_I01_swap _ hint2
    _ = beukersTripleIntegral n := by
        rw [beukersTripleIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ hx ↦ beukers_triple_ibp_y n hx

/-- Shifted Legendre double-integral representation of Beukers's triple integral. -/
theorem beukersTripleIntegral_eq_shiftedLegendre_double (n : ℕ) :
    beukersTripleIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
        (-Real.log (x * y)) / (1 - x * y) *
          Polynomial.aeval x (Polynomial.shiftedLegendre n) *
          Polynomial.aeval y (Polynomial.shiftedLegendre n) := by
  rw [beukersTripleIntegral_eq_shiftedLegendre_triple]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
    setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  rw [integral_I01_mul_eq (Pn n x * Pn n y) (fun w ↦ 1 / (1 - (1 - x * y) * w))
      (fun _ _ ↦ by ring), integral_I01_one_div_den3 (mul_mem_I01 hx hy)]; ring

/-- Bridge identifying Apéry's integer sequence `PaperLib.Nat.aperyNumber` with the sum of
squares of the shifted Legendre polynomial coefficients:
$a_n = \sum_{r=0}^n ([t^r] P_n(t))^2$. -/
theorem aperyNumber_eq_sum_sq_coeff_shiftedLegendre (n : ℕ) :
    (PaperLib.Nat.aperyNumber n : ℤ) =
      ∑ r ∈ Finset.range (n + 1), ((Polynomial.shiftedLegendre n).coeff r) ^ 2 := by
  rw [PaperLib.Nat.aperyNumber_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.coeff_shiftedLegendre, Nat.choose_symm_add]
  push_cast
  rw [mul_assoc, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow, one_mul, mul_pow]

private lemma choose_mul_choose_le_pow (n r : ℕ) (hr : r ≤ n) :
    ((n.choose r : ℝ) * ((n + r).choose n : ℝ)) ≤ (1 + Real.sqrt 2) ^ (2 * n) := by
  let y : ℝ := 1 / Real.sqrt 2; let x : ℝ := 1 + Real.sqrt 2
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hbin : ∀ (m k : ℕ) (t : ℝ), k ≤ m → 0 ≤ t → (m.choose k : ℝ) * t ^ k ≤ (1 + t) ^ m :=
    fun m k t hkm ht ↦ by
      have hle := Finset.single_le_sum (f := fun j ↦ t ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
      have hterm : t ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) = (m.choose k : ℝ) * t ^ k := by
        rw [one_pow, mul_one, mul_comm]
      linarith [add_pow t 1 m, show (t + 1) ^ m = (1 + t) ^ m by ring, hterm]
  have h2 : ((n + r).choose n : ℝ) * y ^ r ≤ (1 + y) ^ (n + r) := by
    rw [show (n + r).choose n = (n + r).choose r by
      simpa [Nat.add_sub_cancel] using Nat.choose_symm (by omega : r ≤ n + r)]
    exact hbin (n + r) r y (by omega) (by dsimp only [y]; positivity)
  refine le_of_mul_le_mul_right ?_ (pow_pos (by dsimp only [y]; positivity : 0 < 1 + y) r)
  calc ((n.choose r : ℝ) * ((n + r).choose n : ℝ)) * (1 + y) ^ r
      = ((n.choose r : ℝ) * x ^ r) * (((n + r).choose n : ℝ) * y ^ r) := by
          rw [show 1 + y = x * y by dsimp only [x, y]; field_simp [hs2.ne']; linarith [hsq2],
            mul_pow]; ring
    _ ≤ (1 + x) ^ n * (1 + y) ^ (n + r) :=
          mul_le_mul (hbin n r x hr (by dsimp only [x]; positivity))
            h2 (by dsimp only [y]; positivity) (by dsimp only [x]; positivity)
    _ = (1 + Real.sqrt 2) ^ (2 * n) * (1 + y) ^ r := by
          rw [pow_add, ← mul_assoc, ← mul_pow,
            show (1 + x) * (1 + y) = (1 + Real.sqrt 2) ^ 2 by
              dsimp only [x, y]; field_simp [hs2.ne']; nlinarith [hsq2], ← pow_mul]

/-- Elementary binomial exponential upper bound: $a_n \le (n + 1)(1 + \sqrt{2})^{4n}$. -/
theorem aperyNumber_le_mul_pow (n : ℕ) :
    (PaperLib.Nat.aperyNumber n : ℝ) ≤ (n + 1 : ℝ) * (1 + Real.sqrt 2) ^ (4 * n) := by
  have hcast : (PaperLib.Nat.aperyNumber n : ℝ) = ((PaperLib.Nat.aperyNumber n : ℤ) : ℝ) := by
    simp
  rw [hcast, aperyNumber_eq_sum_sq_coeff_shiftedLegendre, Int.cast_sum]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 + Real.sqrt 2) ^ (4 * n)) fun r hr ↦ ?_).trans_eq
    (by simp)
  rw [Polynomial.coeff_shiftedLegendre]; push_cast
  rw [show ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose n : ℝ)) ^ 2 =
      ((n.choose r : ℝ) * ((n + r).choose n : ℝ)) ^ 2 by
    rw [mul_assoc, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow, one_mul],
    show 4 * n = 2 * n * 2 by ring, pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (choose_mul_choose_le_pow n r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) 2

/-- Exact factor-of-$2$ linear-form decomposition of Beukers's triple integral:
$I_n = 2\left(a_n\,\mathrm{Re}\,\zeta(3) - \frac{b_n}{d_n^3}\right)$ for an integer $b_n$. -/
theorem beukersTripleIntegral_eq_aperyLinearForm (n : ℕ) :
    ∃ b : ℤ, beukersTripleIntegral n =
      2 * ((PaperLib.Nat.aperyNumber n : ℝ) * (riemannZeta 3).re -
        (b : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 3)) := by
  let c : ℕ → ℤ := fun r ↦ (shiftedLegendre n).coeff r
  let F : ℕ → ℕ → ℝ := fun r s ↦ ((c r * c s : ℤ) : ℝ) * beukersMonomialIntegral r s
  have hexpand : beukersTripleIntegral n =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), F r s := by
    rw [beukersTripleIntegral_eq_shiftedLegendre_double]
    exact integral_unitSq_poly_mul (K := fun p ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2)) n
      (shiftedLegendre n) (shiftedLegendre n) (by rw [natDegree_shiftedLegendre])
      (by rw [natDegree_shiftedLegendre]) int_beukersMonomial
  have hsplit : (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), F r s) =
      (∑ r ∈ Finset.range (n + 1), F r r) +
        2 * ∑ r ∈ Finset.range (n + 1), ∑ s ∈ (Finset.range (n + 1)).filter (· < r), F r s := by
    have h1 : ∀ r ∈ Finset.range (n + 1), (∑ s ∈ Finset.range (n + 1), F r s) = F r r +
        ((∑ s ∈ (Finset.range (n + 1)).filter (· < r), F r s) +
          ∑ s ∈ (Finset.range (n + 1)).filter (r < ·), F r s) := fun r hr ↦ by
      rw [← Finset.add_sum_erase _ _ hr, ← Finset.filter_ne',
        ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
      congr 2; ext s; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hs, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨hs, ·⟩) (⟨hs, ·⟩),
        fun h ↦ h.elim (fun ⟨hs, h⟩ ↦ ⟨hs, h.ne⟩) (fun ⟨hs, h⟩ ↦ ⟨hs, h.ne'⟩)⟩
    have hswap : (∑ r ∈ Finset.range (n + 1), ∑ s ∈ (Finset.range (n + 1)).filter (r < ·), F r s) =
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ (Finset.range (n + 1)).filter (· < r), F r s := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h
      · dsimp only [F]; rw [mul_comm (c r) (c s), beukersMonomialIntegral_symm]
      · rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hswap, two_mul]
  obtain ⟨b₁, hb₁⟩ := exists_sum_div_lcm n 3 (Finset.range (n + 1))
    (f := fun r ↦ ((c r : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) ^ 3) fun r hr ↦ by
      have hrn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      obtain ⟨u, hu⟩ := exists_sum_div_lcm n 3 (Finset.Icc 1 r)
        (f := fun m ↦ 1 / (m : ℝ) ^ 3) fun m hm ↦ by
          have hmm := Finset.mem_Icc.mp hm
          obtain ⟨v, hv⟩ := inv_mul_pow_eq_div_lcm (k := 2) hmm.1 (hmm.2.trans hrn)
            hmm.1 (hmm.2.trans hrn)
          exact ⟨v, by rw [show (m : ℝ) ^ 3 = (m : ℝ) * (m : ℝ) ^ 2 by ring, hv]⟩
      exact ⟨(c r) ^ 2 * u, by rw [hu]; push_cast; ring⟩
  obtain ⟨b₂, hb₂⟩ := exists_sum_div_lcm n 3 (Finset.range (n + 1))
    (f := fun r ↦ ∑ s ∈ (Finset.range (n + 1)).filter (· < r), F r s) fun r hr ↦ by
      have hrn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine exists_sum_div_lcm n 3 _ fun s hs ↦ ?_
      have hsr := (Finset.mem_filter.mp hs).2
      obtain ⟨u, hu⟩ := exists_sum_div_lcm n 3 (Finset.Icc (s + 1) r)
        (f := fun m ↦ (1 / ((r - s : ℕ) : ℝ)) * (1 / (m : ℝ) ^ 2)) fun m hm ↦ by
          have hmm := Finset.mem_Icc.mp hm
          obtain ⟨v, hv⟩ := inv_mul_pow_eq_div_lcm (k := 2) (Nat.sub_pos_of_lt hsr) (by omega)
            (by omega) (hmm.2.trans hrn)
          exact ⟨v, by rw [div_mul_div_comm, one_mul, hv]⟩
      refine ⟨c r * c s * u, ?_⟩
      dsimp only [F]; rw [beukersMonomialIntegral_of_lt hsr, Finset.mul_sum, hu]; push_cast; ring
  have hdiag : (∑ r ∈ Finset.range (n + 1), F r r) =
      2 * ((PaperLib.Nat.aperyNumber n : ℝ) * (riemannZeta 3).re -
        (b₁ : ℝ) / ((Nat.lcmUpto n : ℝ) ^ 3)) := by
    have hcast : (PaperLib.Nat.aperyNumber n : ℝ) = ((PaperLib.Nat.aperyNumber n : ℤ) : ℝ) := by
      simp
    rw [← hb₁, hcast, aperyNumber_eq_sum_sq_coeff_shiftedLegendre, Int.cast_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [F]; rw [beukersMonomialIntegral_self]
      simp only [Int.cast_mul, Int.cast_pow, c]; ring
  exact ⟨b₁ - b₂, by rw [hexpand, hsplit, hdiag, hb₂, Int.cast_sub, sub_div]; ring⟩

/-! ### Section 3: Sharp Maximum of Beukers's Kernel and Two-Sided Exponential Bounds -/

/-- Sharp pointwise upper bound for Beukers's triple-integral kernel on $(0, 1)^3$. -/
theorem beukersKernel_le {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ≤ (Real.sqrt 2 - 1) ^ 4 := by
  let u : ℝ := Real.sqrt (x * y); have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hx.1 hy.1)
  have hu_sq : u ^ 2 = x * y := Real.sq_sqrt (mul_pos hx.1 hy.1).le
  have hu1 : u < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using (mul_mem_I01 hx hy).2)
  have hden := den3_pos hx hy hw
  have hw_le : w * (1 - w) / (1 - (1 - x * y) * w) ≤ 1 / (1 + u) ^ 2 := by
    rw [div_le_div_iff₀ hden (pow_pos (by linarith) 2), ← hu_sq]
    nlinarith [sq_nonneg (1 - (1 + u) * w)]
  have h1 : x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ≤
      (u * (1 - u) / (1 + u)) ^ 2 :=
    (show x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) =
      (u ^ 2 * ((1 - x) * (1 - y))) * (w * (1 - w) / (1 - (1 - x * y) * w)) by
        rw [hu_sq]; ring).trans_le ((mul_le_mul (mul_le_mul_of_nonneg_left
          (one_sub_mul_le_sq hx.1.le hy.1.le) (sq_nonneg u)) hw_le
          (div_nonneg (mul_nonneg hw.1.le (sub_pos.mpr hw.2).le) hden.le) (by positivity)).trans_eq
        (by rw [div_pow, mul_pow, one_div]; ring))
  have h2 : u * (1 - u) / (1 + u) ≤ (Real.sqrt 2 - 1) ^ 2 :=
    (div_le_iff₀ (by linarith : 0 < 1 + u)).mpr
      (by nlinarith [sq_nonneg (u - (Real.sqrt 2 - 1)), Real.sq_sqrt zero_le_two])
  exact h1.trans ((pow_le_pow_left₀ (div_nonneg (mul_nonneg hu.le (sub_pos.mpr hu1).le)
    (by linarith)) h2 2).trans_eq (by ring))

/-- Exact attainment of the sharp kernel maximum $(\sqrt{2} - 1)^4$ at
$(\sqrt{2} - 1, \sqrt{2} - 1, 1/\sqrt{2}) \in (0, 1)^3$. -/
theorem beukersKernel_attains_max :
    Real.sqrt 2 - 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 / Real.sqrt 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      let x := Real.sqrt 2 - 1
      let w := 1 / Real.sqrt 2
      x * (1 - x) * x * (1 - x) * w * (1 - w) / (1 - (1 - x * x) * w) =
        (Real.sqrt 2 - 1) ^ 4 := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let x : ℝ := Real.sqrt 2 - 1; let w : ℝ := 1 / Real.sqrt 2
  have hx : x ∈ I01 := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
  refine ⟨hx, ⟨by positivity, (div_lt_one hs2).mpr hs2_gt1⟩, ?_⟩
  change x * (1 - x) * x * (1 - x) * w * (1 - w) / (1 - (1 - x * x) * w) = x ^ 4
  rw [show 1 - (1 - x * x) * w = x by dsimp only [x, w]; field_simp [hs2.ne']; nlinarith [hsq2],
    div_eq_iff hx.1.ne', show 1 - x = Real.sqrt 2 * x by dsimp only [x]; nlinarith [hsq2] ]
  have hw1m : w * (1 - w) = x / 2 := by dsimp only [x, w]; field_simp [hs2.ne']; nlinarith [hsq2]
  linear_combination (x ^ 4 * Real.sqrt 2 ^ 2) * hw1m + (x ^ 5 / 2) * hsq2

private lemma sqrt_two_sub_one_inv : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ := by
  have h : 0 < 1 + Real.sqrt 2 := by positivity
  field_simp [h.ne']; linarith [Real.sq_sqrt zero_le_two]

private lemma sqrt_two_sub_one_pow_four_eq_exp (n : ℕ) :
    (Real.sqrt 2 - 1) ^ (4 * n) = Real.exp (-(4 * Real.log (1 + Real.sqrt 2)) * (n : ℝ)) := by
  rw [sqrt_two_sub_one_inv, show (1 + Real.sqrt 2)⁻¹ = Real.exp (-Real.log (1 + Real.sqrt 2)) by
    rw [Real.exp_neg, Real.exp_log (by positivity)], ← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma one_add_sqrt_two_pow_four : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [show (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 by ring,
    show (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 by nlinarith [hsq2] ]; nlinarith [hsq2]

private lemma sqrt_two_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma exp_nat_lt_d2 (k : ℕ) (hk : k ≠ 0) : Real.exp k < (272 / 100 : ℝ) ^ k := by
  rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le hk

private lemma eventually_const_mul_exp_le (C c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (-c * (n : ℝ)) ≤ Real.exp (-(c - δ) * (n : ℝ)) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)).eventually_ge_atTop C] with n hn
  exact (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq
    (by dsimp only [Function.comp_apply]; rw [← Real.exp_add]; congr 1; ring)

private lemma beukers3_pos (n : ℕ) {p : (ℝ × ℝ) × ℝ} (hp : p ∈ unitCube) : 0 < beukers3 n p := by
  have := den3_pos hp.1.1 hp.1.2 hp.2; have := hp.1.1.1; have := sub_pos.mpr hp.1.1.2
  have := hp.1.2.1; have := sub_pos.mpr hp.1.2.2; have := hp.2.1; have := sub_pos.mpr hp.2.2
  dsimp only [beukers3]; positivity

private lemma beukers3_factor (n : ℕ) {p : (ℝ × ℝ) × ℝ} (_hp : p ∈ unitCube) :
    beukers3 n p = (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
      (1 - (1 - p.1.1 * p.1.2) * p.2)) ^ n * (1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) := by
  dsimp only [beukers3]
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_mul_div_comm, mul_one, pow_succ]

private lemma beukers3_le_mul_base (n : ℕ) {p : (ℝ × ℝ) × ℝ} (hp : p ∈ unitCube) :
    beukers3 n p ≤ (Real.sqrt 2 - 1) ^ (4 * n) * (1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) := by
  have hden := den3_pos hp.1.1 hp.1.2 hp.2; have := hp.1.1.1; have := sub_pos.mpr hp.1.1.2
  have := hp.1.2.1; have := sub_pos.mpr hp.1.2.2; have := hp.2.1; have := sub_pos.mpr hp.2.2
  rw [beukers3_factor n hp, pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (beukersKernel_le hp.1.1 hp.1.2 hp.2) n)
    (div_nonneg zero_le_one hden.le)

private lemma int_beukers3 (n : ℕ) : IntegrableOn (beukers3 n) unitCube :=
  (int_beukersTriple_base.const_mul ((Real.sqrt 2 - 1) ^ (4 * n))).mono'
    ((ContinuousOn.div (by fun_prop) (by fun_prop) fun (p : (ℝ × ℝ) × ℝ) (hp : p ∈ unitCube) ↦
      pow_ne_zero (n + 1) (den3_pos hp.1.1 hp.1.2 hp.2).ne').aestronglyMeasurable meas_unitCube) <|
    by filter_upwards [ae_restrict_mem meas_unitCube] with p hp
       rw [Real.norm_of_nonneg (beukers3_pos n hp).le]; exact beukers3_le_mul_base n hp

private lemma beukersTripleIntegral_eq_prod (n : ℕ) :
    beukersTripleIntegral n = ∫ p in unitCube, beukers3 n p := by
  have h3 : IntegrableOn (beukers3 n) unitCube (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact int_beukers3 n
  have h2 : IntegrableOn (fun q : ℝ × ℝ ↦ ∫ w in I01, beukers3 n (q, w))
      unitSq (volume.prod volume) := by
    have h3' := h3; rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h3'
    have hl := h3'.integral_prod_left; rwa [← Measure.volume_eq_prod]
  rw [beukersTripleIntegral_def]
  exact (setIntegral_prod (fun q : ℝ × ℝ ↦ ∫ w in I01, beukers3 n (q, w)) h2).symm.trans
    (setIntegral_prod (beukers3 n) h3).symm

/-- Global positivity and sharp exponential upper bound:
$0 < I_n \le 2\,\mathrm{Re}\,\zeta(3)(\sqrt{2} - 1)^{4n}$. -/
theorem beukersTripleIntegral_pos_and_le (n : ℕ) :
    0 < beukersTripleIntegral n ∧
      beukersTripleIntegral n ≤ 2 * (riemannZeta 3).re * (Real.sqrt 2 - 1) ^ (4 * n) := by
  rw [beukersTripleIntegral_eq_prod n]; refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ᵐ[volume.restrict unitCube] beukers3 n := by
      filter_upwards [ae_restrict_mem meas_unitCube] with p hp; exact (beukers3_pos n hp).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (int_beukers3 n),
      Set.inter_eq_self_of_subset_right (fun _ hp ↦ (beukers3_pos n hp).ne'),
      Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]; exact zero_lt_one
  · have h0 : ∫ p in unitCube, 1 / (1 - (1 - p.1.1 * p.1.2) * p.2) = 2 * (riemannZeta 3).re := by
      rw [beukersTripleIntegral_zero.symm.trans (beukersTripleIntegral_eq_prod 0)]
      exact setIntegral_congr_fun meas_unitCube fun _ _ ↦ by simp [beukers3]
    exact (setIntegral_mono_on (int_beukers3 n) (int_beukersTriple_base.const_mul _)
      meas_unitCube fun _ hp ↦ beukers3_le_mul_base n hp).trans_eq
      (by rw [MeasureTheory.integral_const_mul, h0]; ring)

/-- Asymptotic exponential lower bound for Beukers's triple integral. -/
theorem eventually_beukersTripleIntegral_ge_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(4 * Real.log (1 + Real.sqrt 2) + δ) * (n : ℝ)) ≤ beukersTripleIntegral n := by
  let x₀ : ℝ := Real.sqrt 2 - 1; let w₀ : ℝ := 1 / Real.sqrt 2
  let p₀ : (ℝ × ℝ) × ℝ := ((x₀, x₀), w₀); let M : ℝ := x₀ ^ 4 * Real.exp (-(δ / 2))
  let K : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
    p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) / (1 - (1 - p.1.1 * p.1.2) * p.2)
  obtain ⟨hx₀, hw₀, hK_max⟩ := beukersKernel_attains_max
  have hM_pos : 0 < M := mul_pos (pow_pos hx₀.1 4) (Real.exp_pos _)
  have hM_lt : M < K p₀ := (mul_lt_mul_of_pos_left
    (Real.exp_lt_one_iff.mpr (by linarith : -(δ / 2) < 0)) (pow_pos hx₀.1 4)).trans_eq
    ((mul_one _).trans hK_max.symm)
  have hK_cont : ContinuousAt K p₀ := by
    have hd : 1 - (1 - p₀.1.1 * p₀.1.2) * p₀.2 ≠ 0 := (den3_pos hx₀ hx₀ hw₀).ne'
    dsimp only [K]; fun_prop (disch := exact hd)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo).mem_nhds ⟨⟨hx₀, hx₀⟩, hw₀⟩)
    (hK_cont.preimage_mem_nhds (Ioi_mem_nhds hM_lt))
  let B : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Ioo (x₀ - r) (x₀ + r) ×ˢ Set.Ioo (x₀ - r) (x₀ + r)) ×ˢ Set.Ioo (w₀ - r) (w₀ + r)
  have hB : ∀ p ∈ B, p ∈ unitCube ∧ M < K p := fun p hp ↦ hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff,
      Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt, abs_lt]
    exact ⟨⟨⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩,
      ⟨by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hvol : volume B = ENNReal.ofReal (2 * r) ^ 3 := by
    rw [show B = (Set.Ioo (x₀ - r) (x₀ + r) ×ˢ Set.Ioo (x₀ - r) (x₀ + r)) ×ˢ
        Set.Ioo (w₀ - r) (w₀ + r) from rfl, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      show x₀ + r - (x₀ - r) = 2 * r by ring, show w₀ + r - (w₀ - r) = 2 * r by ring]; ring
  have hM_exp : M = Real.exp (-(4 * Real.log (1 + Real.sqrt 2) + δ / 2)) := by
    have h1 := sqrt_two_sub_one_pow_four_eq_exp 1; simp only [mul_one, Nat.cast_one] at h1
    dsimp only [M, x₀]; rw [h1, ← Real.exp_add]; congr 1; ring
  filter_upwards [(Real.tendsto_exp_atBot.comp <| tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
    (by linarith : -(δ / 2) < 0)).eventually (Iio_mem_nhds (by positivity : 0 < (2 * r) ^ 3))]
    with n hn
  have hsub : B ⊆ unitCube := fun p hp ↦ (hB p hp).1
  have hle_B : (2 * r) ^ 3 * M ^ n ≤ beukersTripleIntegral n := by
    rw [beukersTripleIntegral_eq_prod n]
    calc (2 * r) ^ 3 * M ^ n = ∫ _p in B, M ^ n := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, ENNReal.toReal_pow,
              ENNReal.toReal_ofReal (by linarith)]
      _ ≤ ∫ p in B, beukers3 n p := setIntegral_mono_on (integrableOn_const (hs := by
            rw [hvol]; exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne))
          ((int_beukers3 n).mono_set hsub)
          ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo) fun p hp ↦ by
            have hp₃ := (hB p hp).1; have hKp := (hB p hp).2
            rw [beukers3_factor n hp₃, ← mul_one (M ^ n)]
            exact mul_le_mul (pow_le_pow_left₀ hM_pos.le hKp.le n)
              ((one_le_div (den3_pos hp₃.1.1 hp₃.1.2 hp₃.2)).mpr <| by
                linarith [mul_pos (sub_pos.mpr (mul_mem_I01 hp₃.1.1 hp₃.1.2).2) hp₃.2.1])
              zero_le_one (pow_nonneg (hM_pos.le.trans hKp.le) n)
      _ ≤ ∫ p in unitCube, beukers3 n p := setIntegral_mono_set (int_beukers3 n)
          (by filter_upwards [ae_restrict_mem meas_unitCube] with p hp
              exact (beukers3_pos n hp).le)
          (Eventually.of_forall hsub)
  refine le_trans ?_ hle_B; rw [hM_exp, ← Real.exp_nat_mul]
  exact (show Real.exp (-(4 * Real.log (1 + Real.sqrt 2) + δ) * (n : ℝ)) =
      Real.exp (-(δ / 2) * (n : ℝ)) *
        Real.exp ((n : ℝ) * -(4 * Real.log (1 + Real.sqrt 2) + δ / 2)) by
      rw [← Real.exp_add]; congr 1; ring).trans_le
    (mul_le_mul_of_nonneg_right hn.le (Real.exp_pos _).le)

/-! ### Section 4: Apéry's Theorem and Explicit Irrationality Measure for $\zeta(3)$ -/

/-- Quantitative decay constant: $e^3 (\sqrt{2} - 1)^4 < 3/5$. -/
theorem exp_three_mul_sqrt_two_sub_one_pow_four_lt :
    Real.exp 3 * (Real.sqrt 2 - 1) ^ 4 < 3 / 5 := by
  rw [sqrt_two_sub_one_inv, inv_pow, ← div_eq_mul_inv,
    div_lt_iff₀ (pow_pos (by positivity : 0 < 1 + Real.sqrt 2) 4), one_add_sqrt_two_pow_four]
  linarith [exp_nat_lt_d2 3 (by decide), sqrt_two_gt]

private lemma three_lt_four_mul_log_one_add_sqrt_two :
    (3 : ℝ) < 4 * Real.log (1 + Real.sqrt 2) := by
  have hpos : 0 < (1 + Real.sqrt 2) ^ 4 := pow_pos (by positivity) 4
  have h := exp_three_mul_sqrt_two_sub_one_pow_four_lt
  rw [sqrt_two_sub_one_inv, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hpos] at h
  simpa [Real.log_pow] using (Real.lt_log_iff_exp_lt hpos).mpr (by linarith)

/-- Asymptotic vanishing $d_n^3 (\sqrt{2} - 1)^{4n} \to 0$ as $n \to \infty$. -/
theorem tendsto_lcm_cube_mul_beukers_decay :
    Filter.Tendsto (fun n : ℕ ↦ ((Nat.lcmUpto n : ℝ) ^ 3) * (Real.sqrt 2 - 1) ^ (4 * n))
      Filter.atTop (𝓝 0) := by
  let δ : ℝ := (4 * Real.log (1 + Real.sqrt 2) - 3) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [three_lt_four_mul_log_one_add_sqrt_two]
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
    (pow_nonneg (beukersKernel_attains_max.1).1.le _)) ?_
    (Real.tendsto_exp_atBot.comp <|
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith : -δ < 0))
  filter_upwards [eventually_lcmUpto_pow_le_exp 3 (by decide) hδ] with n hn
  rw [sqrt_two_sub_one_pow_four_eq_exp]
  exact (mul_le_mul_of_nonneg_right (by simpa [Nat.cast_pow] using hn) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring)

private lemma apery_zetaThree_irrational_and_bound :
    Irrational (riemannZeta 3).re ∧
      Real.HasIrrationalityExponentBound (riemannZeta 3).re
        (8 * Real.log (1 + Real.sqrt 2) / (4 * Real.log (1 + Real.sqrt 2) - 3)) := by
  classical
  let b : ℕ → ℤ := fun n ↦ (beukersTripleIntegral_eq_aperyLinearForm n).choose
  let u : ℕ → ℤ := fun n ↦ -(2 * b n)
  let v : ℕ → ℤ := fun n ↦ 2 * (PaperLib.Nat.aperyNumber n : ℤ)
  let D : ℕ → ℕ := fun n ↦ Nat.lcmUpto n ^ 3; let c₀ : ℝ := 4 * Real.log (1 + Real.sqrt 2)
  have hlin : ∀ n : ℕ, (u n : ℝ) / (D n : ℝ) + (v n : ℝ) * (riemannZeta 3).re =
      beukersTripleIntegral n := fun n ↦ by
    dsimp only [u, v, D]; push_cast
    rw [(beukersTripleIntegral_eq_aperyLinearForm n).choose_spec]; ring
  have hD1 : ∀ n : ℕ, 1 ≤ D n := fun n ↦ Nat.one_le_pow 3 (Nat.lcmUpto n) (Nat.lcmUpto_pos n)
  have hD_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≤ Real.exp ((3 + δ) * (n : ℝ)) :=
    fun _ hδ ↦ by simpa [D] using eventually_lcmUpto_pow_le_exp 3 (by decide) hδ
  have hI_up : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      |(u n : ℝ) / (D n : ℝ) + (v n : ℝ) * (riemannZeta 3).re| ≤
        Real.exp (-(c₀ - δ) * (n : ℝ)) := fun _ hδ ↦ by
    filter_upwards [eventually_const_mul_exp_le (2 * (riemannZeta 3).re) c₀ hδ] with n hn
    rw [hlin n, abs_of_pos (beukersTripleIntegral_pos_and_le n).1]
    exact (beukersTripleIntegral_pos_and_le n).2.trans
      (by rwa [sqrt_two_sub_one_pow_four_eq_exp])
  refine ⟨Real.irrational_of_linearForm_bounds three_lt_four_mul_log_one_add_sqrt_two hD1
      (Eventually.of_forall fun n ↦ by
        rw [hlin n]; exact (beukersTripleIntegral_pos_and_le n).1.ne') hI_up hD_up, ?_⟩
  have hbound := Real.hasIrrationalityExponentBound_of_linearForm_bounds
    (α := (riemannZeta 3).re) (c₀ := c₀) (c₁ := c₀) (c₂ := 3) (u := u) (v := v) (D := D)
    three_lt_four_mul_log_one_add_sqrt_two hD1
    (fun _ hδ ↦ by filter_upwards [eventually_beukersTripleIntegral_ge_exp hδ] with n hn
                   rw [hlin n, abs_of_pos (beukersTripleIntegral_pos_and_le n).1]; exact hn)
    hI_up
    (fun δ hδ ↦ by
      filter_upwards [eventually_ge_atTop (Nat.ceil (8 / δ ^ 2) + Nat.ceil (2 / δ) + 1)] with n hn
      have ha := (div_le_iff₀ (pow_pos hδ 2)).mp
        ((Nat.le_ceil (8 / δ ^ 2)).trans (Nat.cast_le.mpr (by omega : Nat.ceil (8 / δ ^ 2) ≤ n)))
      have hb := (div_le_iff₀ hδ).mp
        ((Nat.le_ceil (2 / δ)).trans (Nat.cast_le.mpr (by omega : Nat.ceil (2 / δ) ≤ n)))
      have hsq : (δ * (n : ℝ) / 2 + 1) ^ 2 ≤ Real.exp (δ * (n : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2).trans_eq
          (by rw [sq, ← Real.exp_add]; congr 1; ring)
      have hlin2 : 2 * ((n : ℝ) + 1) ≤ Real.exp (δ * (n : ℝ)) := by nlinarith [hsq]
      have hpow : (1 + Real.sqrt 2) ^ (4 * n) = Real.exp (c₀ * (n : ℝ)) := by
        rw [show 1 + Real.sqrt 2 = Real.exp (Real.log (1 + Real.sqrt 2)) from
          (Real.exp_log (by positivity)).symm, ← Real.exp_nat_mul]
        congr 1; dsimp only [c₀]; push_cast; ring
      rw [abs_of_pos (by
        dsimp only [v]; push_cast; have := PaperLib.Nat.aperyNumber_pos n; positivity)]
      exact ((show (v n : ℝ) ≤ (2 * ((n : ℝ) + 1)) * Real.exp (c₀ * (n : ℝ)) by
          dsimp only [v]; push_cast; rw [← hpow]
          linarith [mul_le_mul_of_nonneg_left (aperyNumber_le_mul_pow n) zero_le_two]).trans
        (mul_le_mul_of_nonneg_right hlin2 (Real.exp_pos _).le)).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring))
    hD_up
  rwa [show (c₀ + c₀) / (c₀ - 3) =
      8 * Real.log (1 + Real.sqrt 2) / (4 * Real.log (1 + Real.sqrt 2) - 3) by
    dsimp only [c₀]; ring] at hbound

/-- **Apéry's theorem**: $\mathrm{Re}\,\zeta(3)$ is irrational. -/
theorem apery_zetaThree_irrational : Irrational (riemannZeta 3).re :=
  apery_zetaThree_irrational_and_bound.1

/-- **Apéry's theorem in series form**: $\sum_{n=0}^\infty \frac{1}{(n + 1)^3}$ is irrational. -/
theorem apery_zetaThree_tsum_irrational :
    Irrational (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) := by
  simpa only [Nat.cast_add, Nat.cast_one,
    Harmonic.tsum_one_div_nat_add_one_pow (by decide : 2 ≤ 3), Nat.cast_ofNat] using
    apery_zetaThree_irrational

/-- Numerical upper bound on the Beukers–Apéry irrationality exponent:
$\frac{8\log(1 + \sqrt{2})}{4\log(1 + \sqrt{2}) - 3} < 14$. -/
theorem apery_irrationalityMeasure_bound_lt_fourteen :
    8 * Real.log (1 + Real.sqrt 2) / (4 * Real.log (1 + Real.sqrt 2) - 3) < 14 := by
  rw [div_lt_iff₀ (sub_pos.mpr three_lt_four_mul_log_one_add_sqrt_two)]
  have hpow8 : (1 + Real.sqrt 2) ^ 8 = 577 + 408 * Real.sqrt 2 := by
    rw [show (1 + Real.sqrt 2) ^ 8 = ((1 + Real.sqrt 2) ^ 4) ^ 2 by ring, one_add_sqrt_two_pow_four]
    nlinarith [Real.sq_sqrt zero_le_two]
  have hlog : (7 : ℝ) < 8 * Real.log (1 + Real.sqrt 2) := by
    simpa [Real.log_pow] using (Real.lt_log_iff_exp_lt (pow_pos (by positivity) 8)).mpr
      (by rw [hpow8]; linarith [exp_nat_lt_d2 7 (by decide), sqrt_two_gt] :
        Real.exp 7 < (1 + Real.sqrt 2) ^ 8)
  linarith

/-- Explicit Beukers–Apéry irrationality measure upper bound for $\zeta(3)$. -/
theorem apery_zetaThree_irrationalityMeasure :
    ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ (p q : ℤ), Q₀ ≤ (q : ℝ) →
      (p : ℝ) / (q : ℝ) ≠ (riemannZeta 3).re →
      (q : ℝ) ^ (-(8 * Real.log (1 + Real.sqrt 2) /
        (4 * Real.log (1 + Real.sqrt 2) - 3)) - ε) <
        |(riemannZeta 3).re - (p : ℝ) / (q : ℝ)| :=
  apery_zetaThree_irrational_and_bound.2

/-- $\mathrm{Re}\,\zeta(3)$ is not a Liouville number. -/
theorem apery_zetaThree_not_liouville : ¬ Liouville (riemannZeta 3).re :=
  apery_zetaThree_irrational_and_bound.2.not_liouville

end PaperLib.NumberTheory.SelbergStieltjesApery
