module

public import PaperLib.NumberTheory.MultipleZeta.NielsenIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall
import PaperLib.NumberTheory.MultipleZeta.Duality
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Borwein--Bradley--Broadhurst Generating Function for Repeated-Unit Multiple Zeta Values

This module establishes absolute summability and the Borwein--Bradley--Broadhurst bivariate
generating identity for repeated-unit multiple zeta values $\zeta(m + 2, \{1\}^n)$, both in its
logarithmic Riemann zeta exponential form and in its Gamma-function ratio form
$1 - \Gamma(1 - x)\,\Gamma(1 - y) / \Gamma(1 - (x + y))$ over the complex and real unit
domains.

## Main declarations

- `MultipleZeta.summable_norm_multipleZeta_cons_replicate_one_mul_pow`: absolute summability of the
  bivariate Borwein--Bradley--Broadhurst generating series for $\|x\| < 1$ and $\|y\| < 1$
- `MultipleZeta.hasSum_multipleZeta_cons_replicate_one_complex`,
  `MultipleZeta.hasSum_multipleZeta_cons_replicate_one_real`: complex and real generating identities
  in terms of the logarithmic Riemann zeta exponential series
- `MultipleZeta.hasSum_multipleZeta_cons_replicate_one_gamma`,
  `MultipleZeta.hasSum_multipleZeta_cons_replicate_one_gamma_real`: complex and real generating
  identities in terms of $\Gamma(1 - x)\,\Gamma(1 - y) / \Gamma(1 - (x + y))$
-/

public section

namespace MultipleZeta

open Filter MeasureTheory Set
open scoped ENNReal Topology

section BBBGenerating

private lemma multipleZeta_nonneg (s : List ℕ) : 0 ≤ multipleZeta s := by
  rw [multipleZeta_def]
  exact tsum_nonneg fun n ↦ Finset.prod_nonneg fun i _ ↦ by positivity

private lemma riemannZeta_nat_add_two_eq_ofReal (k : ℕ) :
    riemannZeta ((k : ℂ) + 2) = ((multipleZeta [k + 2] : ℝ) : ℂ) := by
  rw [show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; rfl]
  exact (multipleZeta_singleton_eq_riemannZeta (by omega : 2 ≤ k + 2)).symm

private lemma norm_riemannZeta_nat_add_two_le (k : ℕ) :
    ‖riemannZeta ((k : ℂ) + 2)‖ ≤ Real.pi ^ 2 / 6 := by
  rw [riemannZeta_nat_add_two_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (multipleZeta_nonneg _), multipleZeta_singleton]
  have hs2 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 2)) := by
    simpa [one_div] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hsk : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (k + 2))) := by
    simpa [one_div] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 2))
  have hle : (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (k + 2))) ≤ ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsk hs2
    gcongr
    · linarith
    · omega
  refine hle.trans_eq ?_
  rw [← multipleZeta_singleton]
  have h2 : (multipleZeta [2] : ℂ) = riemannZeta 2 := multipleZeta_singleton_eq_riemannZeta le_rfl
  rw [riemannZeta_two] at h2
  exact Complex.ofReal_injective (by rw [h2]; push_cast; rfl)

private lemma real_hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) x
    ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸
      Metric.mem_eball.mpr (edist_lt_top _ _))).congr_fun fun n ↦ ?_
  rw [smul_eq_mul, inv_mul_eq_div]

private lemma integrableOn_rpow_Ioo {r : ℝ} (hr : -1 < r) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioo a b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (intervalIntegral.intervalIntegrable_rpow' hr)

private lemma summable_of_integral_tsum_nonneg {F : ℕ × ℕ → ℝ → ℝ} {c : ℕ × ℕ → ℝ}
    {maj : ℝ → ℝ}
    (hF_int : ∀ p, IntegrableOn (F p) (Ioo (0 : ℝ) 1))
    (hF_nn : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ F p t)
    (hc_nn : ∀ p, 0 ≤ c p)
    (hF_eq : ∀ p, (∫ t in Ioo (0 : ℝ) 1, F p t) = c p)
    (hF_sum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun p ↦ F p t) (maj t))
    (hmaj_int : IntegrableOn maj (Ioo (0 : ℝ) 1))
    (hmaj_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ maj t) :
    Summable c := by
  have htsum_lin :
      (∑' p : ℕ × ℕ, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (F p t)) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (maj t) := by
    rw [← lintegral_tsum fun p ↦ (hF_int p).1.aemeasurable.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hs := hF_sum t ht
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun p ↦ hF_nn p t ht) hs.summable]
  have hmaj_lt : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (maj t)) < ⊤ := by
    have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ENNReal.ofReal (maj t) = ‖maj t‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hmaj_nn t ht)]
    rw [lintegral_congr_ae hae]
    exact hmaj_int.2
  have hfin : (∑' p : ℕ × ℕ, ENNReal.ofReal (c p)) < ⊤ := by
    have heq : (fun p : ℕ × ℕ ↦ ENNReal.ofReal (c p)) =
        fun p : ℕ × ℕ ↦ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (F p t) := by
      ext p
      rw [← hF_eq p, ofReal_integral_eq_lintegral_ofReal (hF_int p)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hF_nn p t ht)]
    rw [heq, htsum_lin]
    exact hmaj_lt
  have hcoe : Summable (fun p : ℕ × ℕ ↦ (c p).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hfin.ne
  exact (NNReal.summable_coe.mpr hcoe).congr fun p ↦ Real.coe_toNNReal _ (hc_nn p)

private lemma one_sub_rpow_neg_sub_one_le {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 ≤ (1 - t) ^ (-r) - 1 ∧ (1 - t) ^ (-r) - 1 ≤ 2 * t := by
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
  have hge1 : 1 ≤ (1 - t) ^ (-r) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact Real.one_le_rpow ((one_le_inv₀ h1t).mpr h1t_le) hr0
  have hle1 : (1 - t) ^ (-r) ≤ (1 - t)⁻¹ := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ h1t).mpr h1t_le) hr1).trans_eq
      (Real.rpow_one _)
  have hinv : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [inv_eq_one_div, div_sub_one h1t.ne', div_le_iff₀ h1t]
    nlinarith [ht.2]
  exact ⟨sub_nonneg.mpr hge1, (sub_le_sub_right hle1 1).trans hinv⟩

private lemma integrableOn_bbb_majorant {r₁ r₂ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) :
    IntegrableOn (fun t : ℝ ↦ r₁ * t ^ (-r₁ - 1) * ((1 - t) ^ (-r₂) - 1)) (Ioo (0 : ℝ) 1) := by
  rw [← Ioo_union_Ico_eq_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
    integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hpow : IntegrableOn (fun t : ℝ ↦ 2 * r₁ * t ^ (-r₁)) (Ioo (0 : ℝ) (1 / 2)) :=
      (integrableOn_rpow_Ioo (by linarith : -1 < -r₁) (by norm_num)).const_mul _
    have hcont : ContinuousOn (fun t : ℝ ↦ r₁ * t ^ (-r₁ - 1) * ((1 - t) ^ (-r₂) - 1))
        (Ioo (0 : ℝ) (1 / 2)) :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (by change t ≠ 0; exact ht.1.ne'))).mul
        (((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
          Or.inl (by change 1 - t ≠ 0; linarith [ht.2])).sub continuousOn_const)
    refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hnn, hle⟩ := one_sub_rpow_neg_sub_one_le hr₂0 hr₂1.le ht
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hr₁0 (Real.rpow_nonneg ht.1.le _)) hnn)]
    calc
      r₁ * t ^ (-r₁ - 1) * ((1 - t) ^ (-r₂) - 1)
          ≤ r₁ * t ^ (-r₁ - 1) * (2 * t) := by
        gcongr
        exact mul_nonneg hr₁0 (Real.rpow_nonneg ht.1.le _)
      _ = 2 * r₁ * (t ^ (-r₁ - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * r₁ * t ^ (-r₁) := by rw [← Real.rpow_add ht.1]; ring_nf
  · have hbeta : IntegrableOn (fun s : ℝ ↦ s ^ (-r₂)) (Ioo (0 : ℝ) (1 / 2)) :=
      integrableOn_rpow_Ioo (by linarith : -1 < -r₂) (by norm_num)
    have himg : (fun s : ℝ ↦ 1 - s) '' Ioo (0 : ℝ) (1 / 2) = Ioo (1 / 2 : ℝ) 1 := by
      ext t; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        fun ⟨h0, h1⟩ ↦ ⟨1 - t, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hcomp : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-r₂)) (Ioo (1 / 2 : ℝ) 1) := by
      rw [← himg]
      refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (f := fun s : ℝ ↦ 1 - s) (f' := fun _ ↦ -1)
        (fun s _ ↦ ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt)
        (fun s₁ _ s₂ _ h ↦ by linarith) (fun t : ℝ ↦ (1 - t) ^ (-r₂))).mpr ?_
      exact IntegrableOn.congr_fun hbeta (fun s _ ↦ by simp) measurableSet_Ioo
    have hcomp_ico : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-r₂)) (Ico (1 / 2 : ℝ) 1) := by
      rw [← Ioo_union_left (by norm_num : (1 / 2 : ℝ) < 1)]
      exact hcomp.union (integrableOn_singleton (x := (1 / 2 : ℝ)) (hx := by simp))
    have hcont : ContinuousOn (fun t : ℝ ↦ r₁ * t ^ (-r₁ - 1) * ((1 - t) ^ (-r₂) - 1))
        (Ico (1 / 2 : ℝ) 1) :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (by change t ≠ 0; linarith [ht.1]))).mul
        (((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
          Or.inl (by change 1 - t ≠ 0; linarith [ht.2])).sub continuousOn_const)
    refine (hcomp_ico.const_mul (r₁ * (1 / 2 : ℝ) ^ (-r₁ - 1))).mono'
      (hcont.aestronglyMeasurable measurableSet_Ico) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have hge1 : 1 ≤ (1 - t) ^ (-r₂) := by
      rw [Real.rpow_neg_eq_inv_rpow]
      exact Real.one_le_rpow ((one_le_inv₀ (by linarith [ht.2])).mpr (by linarith [ht.1])) hr₂0
    have hpow_le : t ^ (-r₁ - 1) ≤ (1 / 2 : ℝ) ^ (-r₁ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1 (by linarith)
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hr₁0 (Real.rpow_nonneg (by linarith [ht.1]) _))
      (sub_nonneg.mpr hge1))]
    calc
      r₁ * t ^ (-r₁ - 1) * ((1 - t) ^ (-r₂) - 1)
          ≤ r₁ * (1 / 2 : ℝ) ^ (-r₁ - 1) * ((1 - t) ^ (-r₂) - 1) := by gcongr
      _ ≤ r₁ * (1 / 2 : ℝ) ^ (-r₁ - 1) * (1 - t) ^ (-r₂) := by gcongr; linarith

private noncomputable def bbbIntegrandTerm (x y : ℝ) (p : ℕ × ℕ) (t : ℝ) : ℝ :=
  ((-Real.log t) ^ p.1 / (p.1.factorial : ℝ) * x ^ (p.1 + 1)) *
    ((-Real.log (1 - t)) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ) * y ^ (p.2 + 1)) / t

private lemma integrableOn_bbbIntegrandTerm (x y : ℝ) (p : ℕ × ℕ) :
    IntegrableOn (bbbIntegrandTerm x y p) (Ioo (0 : ℝ) 1) := by
  have hint := Complex.reCLM.integrable_comp
    (integrableOn_nielsenPolylog_integrand (m := p.1 + 1) (p := p.2 + 1)
      (by omega) (by omega) (z := 1) (by norm_num))
  have hre : IntegrableOn (fun t : ℝ ↦
      ((-1 : ℝ) ^ (p.1 + (p.2 + 1)) *
        (Real.log t ^ p.1 * Real.log (1 - t) ^ (p.2 + 1) / t))) (Ioo (0 : ℝ) 1) := by
    refine IntegrableOn.congr_fun hint (fun t ht ↦ ?_) measurableSet_Ioo
    have hlog : Complex.log (1 - (t : ℂ) * 1) = (Real.log (1 - t) : ℂ) := by
      rw [mul_one, show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by linarith [ht.2])]
    simp only [Complex.reCLM_apply, Nat.add_sub_cancel, hlog]
    have hc : (((-Real.log t : ℝ) : ℂ) ^ p.1 * (-((Real.log (1 - t) : ℝ) : ℂ)) ^ (p.2 + 1) /
        (t : ℂ)) = ((((-1 : ℝ) ^ (p.1 + (p.2 + 1)) *
          (Real.log t ^ p.1 * Real.log (1 - t) ^ (p.2 + 1) / t) : ℝ) : ℂ)) := by
      push_cast
      rw [show (-Real.log t : ℂ) = (-1 : ℂ) * (Real.log t : ℂ) by ring,
        show (-((Real.log (1 - t) : ℝ) : ℂ)) = (-1 : ℂ) * (Real.log (1 - t) : ℂ) by ring,
        mul_pow, mul_pow, pow_add]
      ring
    rw [hc, Complex.ofReal_re]
  refine IntegrableOn.congr_fun (hre.const_mul
    (x ^ (p.1 + 1) * y ^ (p.2 + 1) / ((p.1.factorial : ℝ) * ((p.2 + 1).factorial : ℝ))))
    (fun t _ ↦ ?_) measurableSet_Ioo
  dsimp only [bbbIntegrandTerm]
  rw [show (-Real.log t) = (-1 : ℝ) * Real.log t by ring,
    show (-Real.log (1 - t)) = (-1 : ℝ) * Real.log (1 - t) by ring,
    mul_pow, mul_pow, pow_add]
  ring

private lemma integral_bbbIntegrandTerm (x y : ℝ) (p : ℕ × ℕ) :
    (∫ t in Ioo (0 : ℝ) 1, bbbIntegrandTerm x y p t) =
      multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * x ^ (p.1 + 1) * y ^ (p.2 + 1) := by
  have hcongr : EqOn (bbbIntegrandTerm x y p)
      (fun t : ℝ ↦ (x ^ (p.1 + 1) * y ^ (p.2 + 1)) *
        ((-Real.log t) ^ p.1 / (p.1.factorial : ℝ) *
          ((-Real.log (1 - t)) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ)) / t))
      (Ioo (0 : ℝ) 1) := fun t _ ↦ by dsimp only [bbbIntegrandTerm]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, MeasureTheory.integral_const_mul,
    ← multipleZeta_cons_replicate_one_eq_integral p.1 p.2]
  ring

private lemma hasSum_bbbIntegrandTerm (x y : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun p : ℕ × ℕ ↦ bbbIntegrandTerm x y p t)
      (x * t ^ (-x - 1) * ((1 - t) ^ (-y) - 1)) := by
  have h1' : HasSum (fun m : ℕ ↦ (x / t) * ((-Real.log t) ^ m / (m.factorial : ℝ) * x ^ m))
      (x * t ^ (-x - 1)) := by
    have hm := (real_hasSum_pow_div_factorial (-Real.log t * x)).mul_left (x / t)
    convert hm using 1
    · ext m; rw [mul_pow]; ring
    · rw [show -Real.log t * x = Real.log t * (-x) by ring, ← Real.rpow_def_of_pos ht.1,
        show -x - 1 = (-x) + (-1 : ℝ) by ring, Real.rpow_add ht.1, Real.rpow_neg_one]
      ring
  have h2_full := real_hasSum_pow_div_factorial (-Real.log (1 - t) * y)
  rw [show -Real.log (1 - t) * y = Real.log (1 - t) * (-y) by ring,
    ← Real.rpow_def_of_pos (by linarith [ht.2] : 0 < 1 - t)] at h2_full
  have h2 : HasSum (fun n : ℕ ↦ (-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ) *
      y ^ (n + 1)) ((1 - t) ^ (-y) - 1) := by
    have hs := (hasSum_nat_add_iff' 1).mpr h2_full
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [add_comm n 1, mul_pow]; ring
  have h1_norm : Summable (fun m : ℕ ↦
      ‖(x / t) * ((-Real.log t) ^ m / (m.factorial : ℝ) * x ^ m)‖) := by
    refine ((real_hasSum_pow_div_factorial (|-Real.log t * x|)).summable.mul_left
      |x / t|).congr fun m ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]; ring
  have h2_norm : Summable (fun n : ℕ ↦
      ‖(-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ) * y ^ (n + 1)‖) := by
    have hs := (summable_nat_add_iff 1).mpr
      (real_hasSum_pow_div_factorial (|-Real.log (1 - t) * y|)).summable
    refine hs.congr fun n ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, add_comm n 1]; ring
  refine (h1'.mul h2 (summable_mul_of_summable_norm h1_norm h2_norm)).congr_fun fun p ↦ ?_
  dsimp only [bbbIntegrandTerm]; rw [pow_succ x p.1]; ring

private lemma summable_multipleZeta_cons_replicate_one_real_nonneg {r₁ r₂ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) :
    Summable fun p : ℕ × ℕ ↦
      multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * r₁ ^ (p.1 + 1) * r₂ ^ (p.2 + 1) := by
  refine summable_of_integral_tsum_nonneg (integrableOn_bbbIntegrandTerm r₁ r₂)
    (fun p t ht ↦ ?_) (fun _ ↦ mul_nonneg (mul_nonneg (multipleZeta_nonneg _)
      (pow_nonneg hr₁0 _)) (pow_nonneg hr₂0 _))
    (integral_bbbIntegrandTerm r₁ r₂) (fun _ ht ↦ hasSum_bbbIntegrandTerm r₁ r₂ ht)
    (integrableOn_bbb_majorant hr₁0 hr₁1 hr₂0 hr₂1) (fun t ht ↦ ?_)
  · have hlog1 : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    have hlog2 : 0 ≤ -Real.log (1 - t) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))
    dsimp only [bbbIntegrandTerm]
    exact div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hlog1 _) (by positivity))
      (pow_nonneg hr₁0 _)) (mul_nonneg (div_nonneg (pow_nonneg hlog2 _) (by positivity))
      (pow_nonneg hr₂0 _))) ht.1.le
  · have hge1 : 1 ≤ (1 - t) ^ (-r₂) := by
      rw [Real.rpow_neg_eq_inv_rpow]
      exact Real.one_le_rpow ((one_le_inv₀ (by linarith [ht.2])).mpr (by linarith [ht.1])) hr₂0
    exact mul_nonneg (mul_nonneg hr₁0 (Real.rpow_nonneg ht.1.le _)) (sub_nonneg.mpr hge1)

/-- Absolute summability of the Borwein--Bradley--Broadhurst generating series
$\sum_{m, n \ge 0} \zeta(m + 2, \{1\}^n)\, x^{m + 1} y^{n + 1}$ on the open unit bidisc
$\|x\| < 1, \|y\| < 1$. -/
theorem summable_norm_multipleZeta_cons_replicate_one_mul_pow
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      ‖(multipleZeta ((p.1 + 2) :: List.replicate p.2 1) : ℂ) *
        x ^ (p.1 + 1) * y ^ (p.2 + 1)‖ := by
  refine (summable_multipleZeta_cons_replicate_one_real_nonneg
    (norm_nonneg x) hx (norm_nonneg y) hy).congr fun p ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (multipleZeta_nonneg _),
    norm_pow, norm_pow]

private lemma bbb_real_neg_half_eq {x y : ℝ}
    (hx : x ∈ Ioo (-1 / 2 : ℝ) 0) (hy : y ∈ Ioo (-1 / 2 : ℝ) 0) :
    (∑' p : ℕ × ℕ,
        multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * x ^ (p.1 + 1) * y ^ (p.2 + 1)) =
      1 - Real.Gamma (1 - x) * Real.Gamma (1 - y) / Real.Gamma (1 - (x + y)) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦
      ∫ t in Ioo (0 : ℝ) 1, ‖bbbIntegrandTerm x y p t‖) := by
    refine (summable_multipleZeta_cons_replicate_one_real_nonneg
      (abs_nonneg x) hx_abs (abs_nonneg y) hy_abs).congr fun p ↦ ?_
    rw [← integral_bbbIntegrandTerm |x| |y| p]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [bbbIntegrandTerm]
    have hlog1 : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    have hlog2 : 0 ≤ -Real.log (1 - t) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (div_nonneg (pow_nonneg hlog1 _) (by positivity)),
      abs_of_nonneg (div_nonneg (pow_nonneg hlog2 _) (by positivity)), abs_of_pos ht.1]
  have hcomm := integral_tsum_of_summable_integral_norm
    (fun p ↦ integrableOn_bbbIntegrandTerm x y p) hsum_norm
  have htsum_eq : (∑' p : ℕ × ℕ,
      multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * x ^ (p.1 + 1) * y ^ (p.2 + 1)) =
      ∫ t in Ioo (0 : ℝ) 1, x * t ^ (-x - 1) * ((1 - t) ^ (-y) - 1) := by
    simp_rw [← integral_bbbIntegrandTerm x y]
    rw [hcomm]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      (hasSum_bbbIntegrandTerm x y ht).tsum_eq
  rw [htsum_eq]
  have hx_pos : 0 < -x := by linarith [hx.2]
  have h1y_pos : 0 < 1 - y := by linarith [hy.2]
  have hint_c : IntegrableOn (fun t : ℝ ↦
      (t : ℂ) ^ ((-x : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 - y : ℂ) - 1)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent (by simpa using hx_pos) (by simpa using h1y_pos))
  have hcongr_re : EqOn (fun t : ℝ ↦
      Complex.reCLM ((t : ℂ) ^ ((-x : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 - y : ℂ) - 1)))
      (fun t : ℝ ↦ t ^ (-x - 1) * (1 - t) ^ (-y)) (Ioo (0 : ℝ) 1) := fun t ht ↦ by
    have h1 : (((t ^ (-x - 1) : ℝ) : ℂ)) = (t : ℂ) ^ ((-x : ℂ) - 1) := by
      rw [Complex.ofReal_cpow ht.1.le]; push_cast; rfl
    have h2 : ((((1 - t) ^ (-y) : ℝ) : ℂ)) = (1 - (t : ℂ)) ^ ((1 - y : ℂ) - 1) := by
      rw [Complex.ofReal_cpow (by linarith [ht.2])]; push_cast; ring_nf
    dsimp only
    rw [Complex.reCLM_apply, ← h1, ← h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_beta : IntegrableOn (fun t : ℝ ↦ t ^ (-x - 1) * (1 - t) ^ (-y)) (Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hint_c) hcongr_re measurableSet_Ioo
  have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (-x - 1)) (Ioo (0 : ℝ) 1) :=
    integrableOn_rpow_Ioo (by linarith [hx.2]) zero_le_one
  rw [setIntegral_congr_fun measurableSet_Ioo
      (fun t _ ↦ by dsimp only; ring : EqOn _
        (fun t : ℝ ↦ x * (t ^ (-x - 1) * (1 - t) ^ (-y) - t ^ (-x - 1))) (Ioo 0 1)),
    MeasureTheory.integral_const_mul, integral_sub hint_beta hint_pow]
  have heval_beta : (∫ t in Ioo (0 : ℝ) 1, t ^ (-x - 1) * (1 - t) ^ (-y)) =
      Real.Gamma (-x) * Real.Gamma (1 - y) / Real.Gamma (1 - (x + y)) := by
    have hb := Complex.betaIntegral_eq_Gamma_mul_div (-x : ℂ) (1 - y : ℂ)
      (by simpa using hx_pos) (by simpa using h1y_pos)
    have hre_lhs : (Complex.betaIntegral (-x : ℂ) (1 - y : ℂ)).re =
        ∫ t in Ioo (0 : ℝ) 1, t ^ (-x - 1) * (1 - t) ^ (-y) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      exact setIntegral_congr_fun measurableSet_Ioo hcongr_re
    have hre_rhs : (Complex.Gamma (-x : ℂ) * Complex.Gamma (1 - y : ℂ) /
        Complex.Gamma ((-x : ℂ) + (1 - y : ℂ))).re =
        Real.Gamma (-x) * Real.Gamma (1 - y) / Real.Gamma (1 - (x + y)) := by
      rw [show (-x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl,
        show (1 : ℂ) - (y : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; rfl,
        show ((-x : ℝ) : ℂ) + ((1 - y : ℝ) : ℂ) = ((1 - (x + y) : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      norm_cast
    rw [← hre_lhs, ← hre_rhs, hb]
  have heval_pow : (∫ t in Ioo (0 : ℝ) 1, t ^ (-x - 1)) = -1 / x := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      _root_.integral_rpow (Or.inl (by linarith [hx.2])),
      show -x - 1 + 1 = -x by ring, Real.one_rpow, Real.zero_rpow hx_pos.ne']
    field_simp [hx.2.ne]; ring
  have hGx : x * Real.Gamma (-x) = -Real.Gamma (1 - x) := by
    have h := Real.Gamma_add_one hx_pos.ne'
    rw [show (-x) + 1 = 1 - x by ring] at h
    linarith
  rw [heval_beta, heval_pow, mul_sub]
  have hx_ne : x ≠ 0 := hx.2.ne
  calc
    x * (Real.Gamma (-x) * Real.Gamma (1 - y) / Real.Gamma (1 - (x + y))) - x * (-1 / x)
        = (x * Real.Gamma (-x)) * Real.Gamma (1 - y) / Real.Gamma (1 - (x + y)) + 1 := by
      field_simp [hx_ne]; ring
    _ = 1 - Real.Gamma (1 - x) * Real.Gamma (1 - y) / Real.Gamma (1 - (x + y)) := by
      rw [hGx]; ring

private lemma bbb_gamma_ratio_eq_exp {x y : ℂ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : ‖x + y‖ < 1) :
    Complex.Gamma (1 - x) * Complex.Gamma (1 - y) / Complex.Gamma (1 - (x + y)) =
      Complex.exp (∑' k : ℕ,
        (x ^ (k + 2) + y ^ (k + 2) - (x + y) ^ (k + 2)) /
          ((k + 2 : ℕ) : ℂ) * riemannZeta (k + 2)) := by
  let f : ℂ → ℕ → ℂ := fun z k ↦ riemannZeta ((k : ℂ) + 2) / ((k : ℂ) + 2) * z ^ (k + 2)
  have hf_sum : ∀ {z : ℂ}, ‖z‖ < 1 → Summable (f z) := fun {z} hz ↦ by
    refine Summable.of_norm ?_
    have hgeom : Summable (fun k : ℕ ↦ (Real.pi ^ 2 / 6) * ‖z‖ ^ (k + 2)) :=
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective
        (add_left_injective 2)).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp only [f, Function.comp_def]
    rw [norm_mul, norm_div, norm_pow,
      show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    calc
      ‖riemannZeta ((k + 2 : ℕ) : ℂ)‖ / ((k + 2 : ℕ) : ℝ) * ‖z‖ ^ (k + 2)
          ≤ (Real.pi ^ 2 / 6) / 1 * ‖z‖ ^ (k + 2) := by
        gcongr
        · push_cast; exact norm_riemannZeta_nat_add_two_le k
        · exact_mod_cast (by omega : 1 ≤ k + 2)
      _ = (Real.pi ^ 2 / 6) * ‖z‖ ^ (k + 2) := by ring
  rw [Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hx,
    Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hy,
    Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hxy, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  have h1 := (hf_sum hx).tsum_add (hf_sum hy)
  have h2 := ((hf_sum hx).add (hf_sum hy)).tsum_sub (hf_sum hxy)
  have hlin : (Real.eulerMascheroniConstant : ℂ) * x + ∑' k : ℕ, f x k +
      ((Real.eulerMascheroniConstant : ℂ) * y + ∑' k : ℕ, f y k) -
      ((Real.eulerMascheroniConstant : ℂ) * (x + y) + ∑' k : ℕ, f (x + y) k) =
      ∑' k : ℕ, (f x k + f y k - f (x + y) k) := by rw [h2, h1]; ring
  rw [hlin]
  refine tsum_congr fun k ↦ ?_
  dsimp only [f]
  rw [show ((k + 2 : ℕ) : ℂ) = (k : ℂ) + 2 by push_cast; rfl]; ring

private noncomputable def bbbLHS (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    (multipleZeta ((p.1 + 2) :: List.replicate p.2 1) : ℂ) * x ^ (p.1 + 1) * y ^ (p.2 + 1)

private noncomputable def bbbRHS (x y : ℂ) : ℂ :=
  1 - Complex.exp (∑' k : ℕ,
    (x ^ (k + 2) + y ^ (k + 2) - (x + y) ^ (k + 2)) /
      ((k + 2 : ℕ) : ℂ) * riemannZeta (k + 2))

private lemma analyticOnNhd_bbbLHS_affine (a b c d : ℂ) {R : ℝ} (hR : 0 < R)
    (h1 : ‖a‖ + R * ‖b‖ < 1) (h2 : ‖c‖ + R * ‖d‖ < 1) :
    AnalyticOnNhd ℂ (fun z ↦ bbbLHS (a + z * b) (c + z * d)) (Metric.ball 0 R) := by
  refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_) Metric.isOpen_ball
  rw [Metric.mem_ball, dist_zero_right] at hw₀
  set r : ℝ := (‖w₀‖ + R) / 2 with hr
  have hrR : r < R := by linarith [hr]
  have hw₀_mem : w₀ ∈ Metric.ball (0 : ℂ) r := by rw [Metric.mem_ball, dist_zero_right]; linarith
  let r₁ : ℝ := ‖a‖ + r * ‖b‖
  let r₂ : ℝ := ‖c‖ + r * ‖d‖
  have hr₁1 : r₁ < 1 := by dsimp only [r₁]; nlinarith [norm_nonneg b]
  have hr₂1 : r₂ < 1 := by dsimp only [r₂]; nlinarith [norm_nonneg d]
  have hu : Summable (fun p : ℕ × ℕ ↦
      multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * r₁ ^ (p.1 + 1) * r₂ ^ (p.2 + 1)) :=
    summable_multipleZeta_cons_replicate_one_real_nonneg (by positivity) hr₁1 (by positivity) hr₂1
  have hdiff : DifferentiableOn ℂ (fun z ↦ bbbLHS (a + z * b) (c + z * d)) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun p ↦ ?_) Metric.isOpen_ball
      (fun p w hw ↦ ?_)
    · exact (((((differentiableOn_const a).add (differentiableOn_id.mul_const b)).pow
        (p.1 + 1)).const_mul _).mul
        (((differentiableOn_const c).add (differentiableOn_id.mul_const d)).pow (p.2 + 1)))
    · rw [Metric.mem_ball, dist_zero_right] at hw
      have hw1 : ‖a + w * b‖ ≤ r₁ :=
        (norm_add_le _ _).trans (by dsimp only [r₁]; rw [norm_mul]; gcongr)
      have hw2 : ‖c + w * d‖ ≤ r₂ :=
        (norm_add_le _ _).trans (by dsimp only [r₂]; rw [norm_mul]; gcongr)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (multipleZeta_nonneg _),
        norm_pow, norm_pow]
      have hm_nn := multipleZeta_nonneg ((p.1 + 2) :: List.replicate p.2 1)
      change multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * ‖a + w * b‖ ^ (p.1 + 1) *
          ‖c + w * d‖ ^ (p.2 + 1) ≤
        multipleZeta ((p.1 + 2) :: List.replicate p.2 1) * r₁ ^ (p.1 + 1) * r₂ ^ (p.2 + 1)
      gcongr
  exact (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw₀_mem)).differentiableWithinAt

private lemma analyticOnNhd_bbbRHS_affine (a b c d : ℂ) {R : ℝ} (hR : 0 < R)
    (h1 : ‖a‖ + R * ‖b‖ < 1) (h2 : ‖c‖ + R * ‖d‖ < 1) (h12 : ‖a + c‖ + R * ‖b + d‖ < 1) :
    AnalyticOnNhd ℂ (fun z ↦ bbbRHS (a + z * b) (c + z * d)) (Metric.ball 0 R) := by
  refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_) Metric.isOpen_ball
  rw [Metric.mem_ball, dist_zero_right] at hw₀
  set r : ℝ := (‖w₀‖ + R) / 2 with hr
  have hrR : r < R := by linarith [hr]
  have hw₀_mem : w₀ ∈ Metric.ball (0 : ℂ) r := by rw [Metric.mem_ball, dist_zero_right]; linarith
  let r₁ : ℝ := ‖a‖ + r * ‖b‖
  let r₂ : ℝ := ‖c‖ + r * ‖d‖
  let r₁₂ : ℝ := ‖a + c‖ + r * ‖b + d‖
  have hr₁1 : r₁ < 1 := by dsimp only [r₁]; nlinarith [norm_nonneg b]
  have hr₂1 : r₂ < 1 := by dsimp only [r₂]; nlinarith [norm_nonneg d]
  have hr₁₂1 : r₁₂ < 1 := by dsimp only [r₁₂]; nlinarith [norm_nonneg (b + d)]
  have hu : Summable (fun k : ℕ ↦
      (r₁ ^ (k + 2) + r₂ ^ (k + 2) + r₁₂ ^ (k + 2)) * (Real.pi ^ 2 / 6)) :=
    (((summable_geometric_of_lt_one (by positivity) hr₁1).comp_injective
        (add_left_injective 2)).add
      ((summable_geometric_of_lt_one (by positivity) hr₂1).comp_injective
        (add_left_injective 2)) |>.add
      ((summable_geometric_of_lt_one (by positivity) hr₁₂1).comp_injective
        (add_left_injective 2))).mul_right _
  have hdiff_sum : DifferentiableOn ℂ (fun z ↦ ∑' k : ℕ,
      ((a + z * b) ^ (k + 2) + (c + z * d) ^ (k + 2) - (a + z * b + (c + z * d)) ^ (k + 2)) /
        ((k + 2 : ℕ) : ℂ) * riemannZeta (k + 2)) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun k ↦ ?_) Metric.isOpen_ball
      (fun k w hw ↦ ?_)
    · exact (((((((differentiableOn_const a).add (differentiableOn_id.mul_const b)).pow
          (k + 2)).add
          (((differentiableOn_const c).add (differentiableOn_id.mul_const d)).pow (k + 2))).sub
          ((((differentiableOn_const a).add (differentiableOn_id.mul_const b)).add
            ((differentiableOn_const c).add (differentiableOn_id.mul_const d))).pow
            (k + 2))).div_const _).mul_const _)
    · rw [Metric.mem_ball, dist_zero_right] at hw
      have hw1 : ‖a + w * b‖ ≤ r₁ :=
        (norm_add_le _ _).trans (by dsimp only [r₁]; rw [norm_mul]; gcongr)
      have hw2 : ‖c + w * d‖ ≤ r₂ :=
        (norm_add_le _ _).trans (by dsimp only [r₂]; rw [norm_mul]; gcongr)
      have hw12 : ‖a + w * b + (c + w * d)‖ ≤ r₁₂ := by
        rw [show a + w * b + (c + w * d) = (a + c) + w * (b + d) by ring]
        exact (norm_add_le _ _).trans (by dsimp only [r₁₂]; rw [norm_mul]; gcongr)
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have hzeta := norm_riemannZeta_nat_add_two_le k
      rw [show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; rfl] at hzeta ⊢
      have hnum : ‖(a + w * b) ^ (k + 2) + (c + w * d) ^ (k + 2) -
          (a + w * b + (c + w * d)) ^ (k + 2)‖ ≤
          r₁ ^ (k + 2) + r₂ ^ (k + 2) + r₁₂ ^ (k + 2) := by
        calc
          _ ≤ ‖(a + w * b) ^ (k + 2) + (c + w * d) ^ (k + 2)‖ +
              ‖(a + w * b + (c + w * d)) ^ (k + 2)‖ := norm_sub_le _ _
          _ ≤ ‖(a + w * b) ^ (k + 2)‖ + ‖(c + w * d) ^ (k + 2)‖ +
              ‖(a + w * b + (c + w * d)) ^ (k + 2)‖ := by gcongr; exact norm_add_le _ _
          _ = ‖a + w * b‖ ^ (k + 2) + ‖c + w * d‖ ^ (k + 2) +
              ‖a + w * b + (c + w * d)‖ ^ (k + 2) := by simp only [norm_pow]
          _ ≤ r₁ ^ (k + 2) + r₂ ^ (k + 2) + r₁₂ ^ (k + 2) := by gcongr
      have hdiv : ‖(a + w * b) ^ (k + 2) + (c + w * d) ^ (k + 2) -
          (a + w * b + (c + w * d)) ^ (k + 2)‖ / ((k + 2 : ℕ) : ℝ) ≤
          r₁ ^ (k + 2) + r₂ ^ (k + 2) + r₁₂ ^ (k + 2) :=
        (div_le_self (norm_nonneg _) (by exact_mod_cast (by omega : 1 ≤ k + 2))).trans hnum
      exact mul_le_mul hdiv hzeta (norm_nonneg _) (by positivity)
  exact (((differentiableOn_const 1).sub hdiff_sum.cexp).differentiableAt
    (Metric.isOpen_ball.mem_nhds hw₀_mem)).differentiableWithinAt

private lemma bbbLHS_symm (x y : ℂ) : bbbLHS x y = bbbLHS y x := by
  dsimp only [bbbLHS]
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  dsimp only [Equiv.prodComm_apply, Prod.swap]
  rw [multipleZeta_cons_replicate_one_duality p.2 p.1]; ring

private lemma bbbRHS_symm (x y : ℂ) : bbbRHS x y = bbbRHS y x := by
  dsimp only [bbbRHS]; congr 2; refine tsum_congr fun k ↦ ?_; rw [add_comm x y]; ring

private lemma frequently_eq_of_Ioo_neg_half {f g : ℂ → ℂ}
    (h : ∀ r ∈ Ioo (-1 / 2 : ℝ) 0, f (r : ℂ) = g (r : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (-1 / 4 : ℂ), f z = g z := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨V, hV_open, hV_mem, hVU⟩ := mem_nhdsWithin.mp hU
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open (-1 / 4 : ℂ) hV_mem
  set ε : ℝ := min (δ / 2) (1 / 8) with hε
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  set r : ℝ := -1 / 4 + ε with hr
  have hr_ne : (r : ℂ) ≠ (-1 / 4 : ℂ) := fun heq ↦ by
    have hre := congrArg Complex.re heq; simp [r] at hre; linarith
  have hr_ball : (r : ℂ) ∈ V := hball (by
    rw [Metric.mem_ball, Complex.dist_eq,
      show (r : ℂ) - (-1 / 4 : ℂ) = (ε : ℂ) by push_cast [r]; ring,
      Complex.norm_real, Real.norm_of_nonneg hε_pos.le, hε]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  exact ⟨(r : ℂ), hVU ⟨hr_ball, hr_ne⟩,
    h r ⟨by linarith [hr, hε, min_le_right (δ / 2) (1 / 8)],
         by linarith [hr, hε, min_le_right (δ / 2) (1 / 8)]⟩⟩

private lemma bbbLHS_eq_bbbRHS_half {x y : ℂ}
    (hx : ‖x‖ < 1 / 2) (hy : ‖y‖ < 1 / 2) :
    bbbLHS x y = bbbRHS x y := by
  have hstep1 : ∀ y0 : ℝ, y0 ∈ Ioo (-1 / 2 : ℝ) 0 →
      ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), bbbLHS z (y0 : ℂ) = bbbRHS z (y0 : ℂ) := by
    intro y0 hy0
    have hy0_norm : ‖(y0 : ℂ)‖ < 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
    have hanL : AnalyticOnNhd ℂ (fun z ↦ bbbLHS z (y0 : ℂ)) (Metric.ball 0 (1 / 2)) := by
      simpa only [zero_add, mul_one, mul_zero, add_zero] using
        analyticOnNhd_bbbLHS_affine 0 1 (y0 : ℂ) 0 (by norm_num : (0 : ℝ) < 1 / 2)
          (by rw [norm_zero, norm_one, mul_one, zero_add]; norm_num)
          (by rw [norm_zero, mul_zero, add_zero]; exact hy0_norm.trans (by norm_num))
    have hanR : AnalyticOnNhd ℂ (fun z ↦ bbbRHS z (y0 : ℂ)) (Metric.ball 0 (1 / 2)) := by
      simpa only [zero_add, mul_one, mul_zero, add_zero] using
        analyticOnNhd_bbbRHS_affine 0 1 (y0 : ℂ) 0 (by norm_num : (0 : ℝ) < 1 / 2)
          (by rw [norm_zero, norm_one, mul_one, zero_add]; norm_num)
          (by rw [norm_zero, mul_zero, add_zero]; exact hy0_norm.trans (by norm_num))
          (by rw [zero_add, add_zero, norm_one, mul_one]; exact hy0_norm.trans_le (by norm_num)
            |>.trans_le (by norm_num : (1 : ℝ) ≤ 1) |> fun h ↦ by linarith [hy0_norm])
    refine hanL.eqOn_of_preconnected_of_frequently_eq hanR
      (convex_ball (0 : ℂ) (1 / 2)).isPreconnected
      (by rw [Metric.mem_ball, dist_zero_right]; norm_num)
      (frequently_eq_of_Ioo_neg_half fun x0 hx0 ↦ ?_)
    have hx0_norm : ‖(x0 : ℂ)‖ < 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
    have hC : bbbLHS (x0 : ℂ) (y0 : ℂ) =
        ((∑' p : ℕ × ℕ, multipleZeta ((p.1 + 2) :: List.replicate p.2 1) *
          x0 ^ (p.1 + 1) * y0 ^ (p.2 + 1) : ℝ) : ℂ) := by
      rw [bbbLHS, Complex.ofReal_tsum]; refine tsum_congr fun p ↦ ?_; push_cast; ring
    have hR : bbbRHS (x0 : ℂ) (y0 : ℂ) =
        ((1 - Real.Gamma (1 - x0) * Real.Gamma (1 - y0) /
          Real.Gamma (1 - (x0 + y0)) : ℝ) : ℂ) := by
      rw [bbbRHS, ← bbb_gamma_ratio_eq_exp (by linarith) (by linarith)
          ((norm_add_le _ _).trans_lt (by linarith)),
        show (1 : ℂ) - (x0 : ℂ) = ((1 - x0 : ℝ) : ℂ) by push_cast; rfl,
        show (1 : ℂ) - (y0 : ℂ) = ((1 - y0 : ℝ) : ℂ) by push_cast; rfl,
        show (1 : ℂ) - ((x0 : ℂ) + (y0 : ℂ)) = ((1 - (x0 + y0) : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      push_cast; rfl
    rw [hC, hR, bbb_real_neg_half_eq hx0 hy0]
  have hanL2 : AnalyticOnNhd ℂ (fun z ↦ bbbLHS x z) (Metric.ball 0 (1 / 2)) := by
    rw [show (fun z ↦ bbbLHS x z) = fun z ↦ bbbLHS z x from funext fun z ↦ bbbLHS_symm x z]
    simpa only [zero_add, mul_one, mul_zero, add_zero] using
      analyticOnNhd_bbbLHS_affine 0 1 x 0 (by norm_num : (0 : ℝ) < 1 / 2)
        (by rw [norm_zero, norm_one, mul_one, zero_add]; norm_num)
        (by rw [norm_zero, mul_zero, add_zero]; linarith)
  have hanR2 : AnalyticOnNhd ℂ (fun z ↦ bbbRHS x z) (Metric.ball 0 (1 / 2)) := by
    rw [show (fun z ↦ bbbRHS x z) = fun z ↦ bbbRHS z x from funext fun z ↦ bbbRHS_symm x z]
    simpa only [zero_add, mul_one, mul_zero, add_zero] using
      analyticOnNhd_bbbRHS_affine 0 1 x 0 (by norm_num : (0 : ℝ) < 1 / 2)
        (by rw [norm_zero, norm_one, mul_one, zero_add]; norm_num)
        (by rw [norm_zero, mul_zero, add_zero]; linarith)
        (by rw [zero_add, add_zero, norm_one, mul_one]; linarith)
  refine hanL2.eqOn_of_preconnected_of_frequently_eq hanR2
    (convex_ball (0 : ℂ) (1 / 2)).isPreconnected
    (by rw [Metric.mem_ball, dist_zero_right]; norm_num)
    (frequently_eq_of_Ioo_neg_half fun y0 hy0 ↦
      hstep1 y0 hy0 x (by rw [Metric.mem_ball, dist_zero_right]; exact hx))
    (by rw [Metric.mem_ball, dist_zero_right]; exact hy)

private lemma bbbLHS_eq_bbbRHS {x y : ℂ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : ‖x + y‖ < 1) :
    bbbLHS x y = bbbRHS x y := by
  let M : ℝ := max (max ‖x‖ ‖y‖) ‖x + y‖
  have hxM : ‖x‖ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hyM : ‖y‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hxyM : ‖x + y‖ ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := (norm_nonneg x).trans hxM
  rcases hM0.eq_or_lt with hM_eq | hM_pos
  · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (hxM.trans hM_eq.symm.le) (norm_nonneg _))
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm (hyM.trans hM_eq.symm.le) (norm_nonneg _))
    subst hx0 hy0; simp [bbbLHS, bbbRHS]
  · set R : ℝ := (1 + M⁻¹) / 2 with hR
    have hMinv : 1 < M⁻¹ := (one_lt_inv₀ hM_pos).mpr (max_lt (max_lt hx hy) hxy)
    have hR1 : 1 < R := by linarith [hR]
    have hRM : R * M < 1 :=
      (mul_lt_mul_of_pos_right (by linarith [hR] : R < M⁻¹) hM_pos).trans_eq
        (inv_mul_cancel₀ hM_pos.ne')
    have hanL : AnalyticOnNhd ℂ (fun z ↦ bbbLHS (z * x) (z * y)) (Metric.ball 0 R) := by
      simpa only [zero_add] using
        analyticOnNhd_bbbLHS_affine 0 x 0 y (by linarith)
          (by rw [norm_zero, zero_add]; nlinarith)
          (by rw [norm_zero, zero_add]; nlinarith)
    have hanR : AnalyticOnNhd ℂ (fun z ↦ bbbRHS (z * x) (z * y)) (Metric.ball 0 R) := by
      simpa only [zero_add] using
        analyticOnNhd_bbbRHS_affine 0 x 0 y (by linarith)
          (by rw [norm_zero, zero_add]; nlinarith)
          (by rw [norm_zero, zero_add]; nlinarith)
          (by rw [add_zero, norm_zero, zero_add]; nlinarith)
    have hev : (fun z ↦ bbbLHS (z * x) (z * y)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ bbbRHS (z * x) (z * y) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < 1 / (2 * M))] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hzx : ‖z * x‖ < 1 / 2 := by
        rw [norm_mul]
        calc ‖z‖ * ‖x‖ ≤ ‖z‖ * M := mul_le_mul_of_nonneg_left hxM (norm_nonneg _)
          _ < (1 / (2 * M)) * M := mul_lt_mul_of_pos_right hz hM_pos
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      have hzy : ‖z * y‖ < 1 / 2 := by
        rw [norm_mul]
        calc ‖z‖ * ‖y‖ ≤ ‖z‖ * M := mul_le_mul_of_nonneg_left hyM (norm_nonneg _)
          _ < (1 / (2 * M)) * M := mul_lt_mul_of_pos_right hz hM_pos
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      exact bbbLHS_eq_bbbRHS_half hzx hzy
    have heq := hanL.eqOn_of_preconnected_of_eventuallyEq hanR
      (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self (by linarith)) hev
      (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hR1)
    simpa only [one_mul] using heq

/-- Borwein--Bradley--Broadhurst generating identity (complex version): for all
$x, y \in \mathbb{C}$ with $\|x\| < 1$, $\|y\| < 1$, and $\|x + y\| < 1$,
$$\sum_{m, n \ge 0} \zeta(m + 2, \{1\}^n)\, x^{m + 1} y^{n + 1}
  = 1 - \exp\!\left(\sum_{k=0}^\infty \frac{x^{k+2} + y^{k+2} - (x + y)^{k+2}}{k + 2}\,
    \zeta(k + 2)\right).$$ -/
theorem hasSum_multipleZeta_cons_replicate_one_complex {x y : ℂ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : ‖x + y‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦
        (multipleZeta ((p.1 + 2) :: List.replicate p.2 1) : ℂ) *
          x ^ (p.1 + 1) * y ^ (p.2 + 1))
      (1 - Complex.exp (∑' k : ℕ,
        (x ^ (k + 2) + y ^ (k + 2) - (x + y) ^ (k + 2)) /
          ((k + 2 : ℕ) : ℂ) * riemannZeta (k + 2))) := by
  have hsum := (summable_norm_multipleZeta_cons_replicate_one_mul_pow hx hy).of_norm.hasSum
  have heq := bbbLHS_eq_bbbRHS hx hy hxy
  dsimp only [bbbLHS, bbbRHS] at heq
  rwa [heq] at hsum

/-- Borwein--Bradley--Broadhurst generating identity (real version): for all $x, y \in \mathbb{R}$
with $|x| < 1$, $|y| < 1$, and $|x + y| < 1$,
$$\sum_{m, n \ge 0} \zeta(m + 2, \{1\}^n)\, x^{m + 1} y^{n + 1}
  = 1 - \exp\!\left(\sum_{k=0}^\infty \frac{x^{k+2} + y^{k+2} - (x + y)^{k+2}}{k + 2}\,
    \mathrm{Re}\,\zeta(k + 2)\right).$$ -/
theorem hasSum_multipleZeta_cons_replicate_one_real {x y : ℝ}
    (hx : |x| < 1) (hy : |y| < 1) (hxy : |x + y| < 1) :
    HasSum (fun p : ℕ × ℕ ↦
        multipleZeta ((p.1 + 2) :: List.replicate p.2 1) *
          x ^ (p.1 + 1) * y ^ (p.2 + 1))
      (1 - Real.exp (∑' k : ℕ,
        (x ^ (k + 2) + y ^ (k + 2) - (x + y) ^ (k + 2)) /
          ((k + 2 : ℕ) : ℝ) * (riemannZeta (k + 2)).re)) := by
  have hC := Complex.reCLM.hasSum (hasSum_multipleZeta_cons_replicate_one_complex
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hy)
    (by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact hxy))
  have hL : (fun p : ℕ × ℕ ↦ Complex.reCLM
      ((multipleZeta ((p.1 + 2) :: List.replicate p.2 1) : ℂ) *
        (x : ℂ) ^ (p.1 + 1) * (y : ℂ) ^ (p.2 + 1))) =
      fun p : ℕ × ℕ ↦ multipleZeta ((p.1 + 2) :: List.replicate p.2 1) *
        x ^ (p.1 + 1) * y ^ (p.2 + 1) := by
    ext p; simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have htsum_real :
      (∑' k : ℕ,
        ((x : ℂ) ^ (k + 2) + (y : ℂ) ^ (k + 2) - ((x : ℂ) + (y : ℂ)) ^ (k + 2)) /
          ((k + 2 : ℕ) : ℂ) * riemannZeta (k + 2)) =
        ((∑' k : ℕ,
          (x ^ (k + 2) + y ^ (k + 2) - (x + y) ^ (k + 2)) /
            ((k + 2 : ℕ) : ℝ) * (riemannZeta (k + 2)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [show riemannZeta ((k : ℂ) + 2) = ((riemannZeta ((k : ℂ) + 2)).re : ℂ) by
      rw [riemannZeta_nat_add_two_eq_ofReal, Complex.ofReal_re]]
    push_cast; rfl
  rw [hL, Complex.reCLM_apply, htsum_real, ← Complex.ofReal_exp, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.ofReal_re] at hC
  exact hC

/-- Borwein--Bradley--Broadhurst generating identity (complex Gamma-ratio form): for all
$x, y \in \mathbb{C}$ with $\|x\| < 1$, $\|y\| < 1$, and $\|x + y\| < 1$,
$$\sum_{m, n \ge 0} \zeta(m + 2, \{1\}^n)\, x^{m + 1} y^{n + 1}
  = 1 - \frac{\Gamma(1 - x)\,\Gamma(1 - y)}{\Gamma(1 - (x + y))}.$$ -/
theorem hasSum_multipleZeta_cons_replicate_one_gamma {x y : ℂ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : ‖x + y‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦
        (multipleZeta ((p.1 + 2) :: List.replicate p.2 1) : ℂ) *
          x ^ (p.1 + 1) * y ^ (p.2 + 1))
      (1 - Complex.Gamma (1 - x) * Complex.Gamma (1 - y) / Complex.Gamma (1 - (x + y))) := by
  simpa only [bbb_gamma_ratio_eq_exp hx hy hxy] using
    hasSum_multipleZeta_cons_replicate_one_complex hx hy hxy

/-- Borwein--Bradley--Broadhurst generating identity (real Gamma-ratio form): for all
$x, y \in \mathbb{R}$ with $|x| < 1$, $|y| < 1$, and $|x + y| < 1$,
$$\sum_{m, n \ge 0} \zeta(m + 2, \{1\}^n)\, x^{m + 1} y^{n + 1}
  = 1 - \frac{\Gamma(1 - x)\,\Gamma(1 - y)}{\Gamma(1 - (x + y))}.$$ -/
theorem hasSum_multipleZeta_cons_replicate_one_gamma_real {x y : ℝ}
    (hx : |x| < 1) (hy : |y| < 1) (hxy : |x + y| < 1) :
    HasSum (fun p : ℕ × ℕ ↦
        multipleZeta ((p.1 + 2) :: List.replicate p.2 1) *
          x ^ (p.1 + 1) * y ^ (p.2 + 1))
      (1 - Real.Gamma (1 - x) * Real.Gamma (1 - y) / Real.Gamma (1 - (x + y))) := by
  have hC := Complex.reCLM.hasSum (hasSum_multipleZeta_cons_replicate_one_gamma
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hy)
    (by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact hxy))
  have hL : (fun p : ℕ × ℕ ↦ Complex.reCLM
      ((multipleZeta ((p.1 + 2) :: List.replicate p.2 1) : ℂ) *
        (x : ℂ) ^ (p.1 + 1) * (y : ℂ) ^ (p.2 + 1))) =
      fun p : ℕ × ℕ ↦ multipleZeta ((p.1 + 2) :: List.replicate p.2 1) *
        x ^ (p.1 + 1) * y ^ (p.2 + 1) := by
    ext p; simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hgamma_real :
      ((1 : ℂ) - Complex.Gamma (1 - (x : ℂ)) * Complex.Gamma (1 - (y : ℂ)) /
          Complex.Gamma (1 - ((x : ℂ) + (y : ℂ)))) =
        ((1 - Real.Gamma (1 - x) * Real.Gamma (1 - y) /
          Real.Gamma (1 - (x + y)) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - (y : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - ((x : ℂ) + (y : ℂ)) = ((1 - (x + y) : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast; rfl
  rw [hL, Complex.reCLM_apply, hgamma_real, Complex.ofReal_re] at hC
  exact hC

end BBBGenerating

end MultipleZeta
