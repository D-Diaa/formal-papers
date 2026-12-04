/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.CentralLimitTheorem.WassersteinCLT.MehlerStein

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Second-Moment Frobenius Bounds for the Mehler--Ornstein--Uhlenbeck Stein Kernel

Proves under standard Lean axioms the Frobenius $L^2$ integrability and variance upper bound for
the Mehler--Ornstein--Uhlenbeck Stein kernel `mehlerSteinKernel F` on Gaussian space:
$$\int_{\mathbb{R}^n} \|\tau_F(w) - \mathrm{Cov}(F_\# \gamma_n)\|_{\mathrm{HS}}^2
  \,\mathrm{d}\gamma_n(w)
  \le \int_0^\infty e^{-t} \int_{\mathbb{R}^n \times \mathbb{R}^n}
    \bigl\|A_F\bigl(w, e^{-t} w + \sqrt{1 - e^{-2t}}\,w'\bigr)\bigr\|_{\mathrm{HS}}^2
    \,\mathrm{d}(\gamma_n \otimes \gamma_n)(w, w') \,\mathrm{d}t.$$

## Main results

- `PaperLib.Probability.integrable_frobenius_sq_mehlerSteinKernel_sub`
- `PaperLib.Probability.integral_frobenius_sq_mehlerSteinKernel_le`

## References

- M. Ledoux, I. Nourdin, and G. Peccati, *Stein's method, logarithmic Sobolev and transport
  inequalities*, Geom. Funct. Anal. **25** (2015), no. 1, 256–306, DOI:10.1007/s00039-015-0312-0.
- D. Mikulincer, *A CLT in Stein's distance for generalized Wishart matrices and higher-order
  tensors*, Int. Math. Res. Not. **2022**, no. 18, 14139–14169, DOI:10.1093/imrn/rnaa336.
- I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics **192**, Cambridge University Press, 2012,
  DOI:10.1017/CBO9781139084659.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

namespace PaperLib.Probability

section Helpers

private lemma frobenius_sq_eq_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp only [Nat.cast_ofNat, one_div,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma measurable_entry {Ω ι : Type*} [MeasurableSpace Ω] {T : Ω → Matrix ι ι ℝ}
    (hTm : Measurable T) (i j : ι) : Measurable (fun ω ↦ T ω i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hTm)

private lemma integrable_one_add_norm_pow_stdGaussian {n : ℕ} (m : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖w‖) ^ m)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hm : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖w‖) ^ m) γ := by
    fun_prop
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hq0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hq_top : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
    have hid : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (m : ℝ≥0∞) γ :=
      IsGaussian.memLp_id γ (m : ℝ≥0∞) hq_top
    have hrpow := (memLp_norm_rpow_iff (p := (m : ℝ≥0∞)) (q := (m : ℝ≥0∞))
      (f := (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) (μ := γ)
      aestronglyMeasurable_id hq0 hq_top).mpr hid
    rw [ENNReal.div_self hq0 hq_top, ENNReal.toReal_natCast, memLp_one_iff_integrable] at hrpow
    have hpow : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ m) γ := by
      simpa only [id_eq, Real.rpow_natCast] using hrpow
    refine (((integrable_const (1 : ℝ)).add hpow).const_mul ((2 : ℝ) ^ m)).mono' hm
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_total 1 ‖w‖ with h1 | h1
    · have hle : (1 + ‖w‖) ^ m ≤ (2 * ‖w‖) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      rw [mul_pow] at hle
      dsimp only [Pi.add_apply]
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
    · have hle : (1 + ‖w‖) ^ m ≤ (2 : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      dsimp only [Pi.add_apply]
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m, pow_nonneg (norm_nonneg w) m]

private lemma norm_mehler_interp_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (w w' : EuclideanSpace ℝ (Fin n)) :
    1 + ‖Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w'‖ ≤
      (1 + ‖w‖) * (1 + ‖w'‖) := by
  have ha1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb1 : Real.sqrt (1 - Real.exp (-2 * t)) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith [Real.exp_pos (-2 * t)])
  have h1 : ‖Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w'‖ ≤ ‖w‖ + ‖w'‖ := by
    calc
      ‖Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w'‖
        ≤ ‖Real.exp (-t) • w‖ + ‖Real.sqrt (1 - Real.exp (-2 * t)) • w'‖ := norm_add_le _ _
      _ = Real.exp (-t) * ‖w‖ + Real.sqrt (1 - Real.exp (-2 * t)) * ‖w'‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * ‖w‖ + 1 * ‖w'‖ := by gcongr
      _ = ‖w‖ + ‖w'‖ := by ring
  nlinarith [norm_nonneg w, norm_nonneg w']

private lemma continuous_mehlerKernel_comp {α : Type*} [TopologicalSpace α] {n : ℕ} {ι : Type*}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    (hDF : ∀ r : Fin n, Continuous (fun w ↦ fderiv ℝ F w (EuclideanSpace.single r 1)))
    {g₁ g₂ : α → EuclideanSpace ℝ (Fin n)} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (i j : ι) :
    Continuous (fun a : α ↦ mehlerKernel F (g₁ a) (g₂ a) i j) := by
  have h1 (r : Fin n) : Continuous (fun a : α ↦
      (fderiv ℝ F (g₂ a) (EuclideanSpace.single r 1)).ofLp i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp ((hDF r).comp hg₂)
  have h2 (r : Fin n) : Continuous (fun a : α ↦
      (fderiv ℝ F (g₁ a) (EuclideanSpace.single r 1)).ofLp j) :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp ((hDF r).comp hg₁)
  simp_rw [mehlerKernel_apply]
  fun_prop

private lemma sq_integral_le_integral_sq_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun a ↦ (f a) ^ 2) μ) :
    (∫ a, f a ∂μ) ^ 2 ≤ ∫ a, (f a) ^ 2 ∂μ := by
  set c := ∫ a, f a ∂μ
  have hnn : 0 ≤ ∫ a, (f a - c) ^ 2 ∂μ := integral_nonneg fun a ↦ sq_nonneg _
  have hexp : (fun a ↦ (f a - c) ^ 2) = fun a ↦ (f a) ^ 2 - (2 * c) * f a + c ^ 2 := by
    funext a; ring
  have hsub : Integrable (fun a ↦ (f a) ^ 2 - (2 * c) * f a) μ :=
    hf2.sub (hf1.const_mul (2 * c))
  rw [hexp, integral_add hsub (integrable_const _),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnn
  linarith

private lemma sq_integral_exp_neg_Ioi_le {g : ℝ → ℝ}
    (hg1 : IntegrableOn (fun t ↦ Real.exp (-t) * g t) (Ioi (0 : ℝ)))
    (hg2 : IntegrableOn (fun t ↦ Real.exp (-t) * (g t) ^ 2) (Ioi (0 : ℝ))) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * g t) ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (g t) ^ 2 := by
  set c := ∫ t in Ioi (0 : ℝ), Real.exp (-t) * g t
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (g t - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hexp : (fun t ↦ Real.exp (-t) * (g t - c) ^ 2) =
      fun t ↦ Real.exp (-t) * (g t) ^ 2 - (2 * c) * (Real.exp (-t) * g t) +
        c ^ 2 * Real.exp (-t) := by
    funext t; ring
  have h1 : IntegrableOn (fun t ↦ (2 * c) * (Real.exp (-t) * g t)) (Ioi (0 : ℝ)) :=
    hg1.const_mul (2 * c)
  have h2 : IntegrableOn (fun t ↦ c ^ 2 * Real.exp (-t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_Ioi 0).const_mul (c ^ 2)
  have hsub : IntegrableOn (fun t ↦
      Real.exp (-t) * (g t) ^ 2 - (2 * c) * (Real.exp (-t) * g t)) (Ioi (0 : ℝ)) :=
    hg2.sub h1
  rw [hexp, integral_add hsub h2, integral_sub hg2 h1, integral_const_mul,
    integral_const_mul, integral_exp_neg_Ioi_zero] at hnn
  linarith

end Helpers

section MehlerSteinVariance

/-- Squared Frobenius norm of `mehlerSteinKernel F w - S` is integrable under `γ_n` whenever
`F` is $C^2$ with polynomial growth of $\mathrm{D}F$. -/
theorem integrable_frobenius_sq_mehlerSteinKernel_sub {n : ℕ} {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} (hF2 : ContDiff ℝ 2 F)
    (hDF_poly : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ F w‖ ≤ C * (1 + ‖w‖) ^ m) (S : Matrix ι ι ℝ) :
    Integrable (fun w ↦ ‖mehlerSteinKernel F w - S‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨C, m, hC, hDFp⟩ := hDF_poly
  let E := EuclideanSpace ℝ (Fin n)
  set γ : Measure E := stdGaussian E
  have hTm := measurable_mehlerSteinKernel hF2
  have hDF_cont : Continuous (fderiv ℝ F) := hF2.continuous_fderiv (by norm_num)
  have hDF_r (r : Fin n) : Continuous (fun w : E ↦ fderiv ℝ F w (EuclideanSpace.single r 1)) :=
    hDF_cont.clm_apply continuous_const
  set I_m : ℝ := ∫ w' : E, (1 + ‖w'‖) ^ m ∂γ
  have hIm_nn : 0 ≤ I_m := integral_nonneg fun w' ↦ by positivity
  have hentry_bd (w : E) (i j : ι) :
      ‖mehlerSteinKernel F w i j‖ ≤ (n : ℝ) * C ^ 2 * I_m * (1 + ‖w‖) ^ (m + m) := by
    have hpt (t : ℝ) (ht : 0 ≤ t) (w' : E) :
        ‖mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j‖ ≤
          (n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m := by
      rw [mehlerKernel_apply]
      refine (norm_sum_le _ _).trans ?_
      set wt : E := Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w'
      have ht1 (r : Fin n) :
          ‖(fderiv ℝ F wt (EuclideanSpace.single r 1)).ofLp i *
            (fderiv ℝ F w (EuclideanSpace.single r 1)).ofLp j‖ ≤
            C ^ 2 * (1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m := by
        have h1 : ‖(fderiv ℝ F wt (EuclideanSpace.single r 1)).ofLp i‖ ≤
            C * ((1 + ‖w‖) ^ m * (1 + ‖w'‖) ^ m) := by
          calc
            ‖(fderiv ℝ F wt (EuclideanSpace.single r 1)).ofLp i‖
              ≤ ‖fderiv ℝ F wt (EuclideanSpace.single r 1)‖ := PiLp.norm_apply_le _ i
            _ ≤ ‖fderiv ℝ F wt‖ * ‖EuclideanSpace.single r (1 : ℝ)‖ :=
                  (fderiv ℝ F wt).le_opNorm _
            _ = ‖fderiv ℝ F wt‖ := by simp [EuclideanSpace.single, PiLp.norm_single]
            _ ≤ C * (1 + ‖wt‖) ^ m := hDFp wt
            _ ≤ C * ((1 + ‖w‖) * (1 + ‖w'‖)) ^ m :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                    (norm_mehler_interp_le ht w w') m) hC
            _ = C * ((1 + ‖w‖) ^ m * (1 + ‖w'‖) ^ m) := by rw [mul_pow]
        have h2 : ‖(fderiv ℝ F w (EuclideanSpace.single r 1)).ofLp j‖ ≤ C * (1 + ‖w‖) ^ m := by
          calc
            ‖_‖ ≤ ‖fderiv ℝ F w (EuclideanSpace.single r 1)‖ := PiLp.norm_apply_le _ j
            _ ≤ ‖fderiv ℝ F w‖ * ‖EuclideanSpace.single r (1 : ℝ)‖ := (fderiv ℝ F w).le_opNorm _
            _ = ‖fderiv ℝ F w‖ := by simp [EuclideanSpace.single, PiLp.norm_single]
            _ ≤ C * (1 + ‖w‖) ^ m := hDFp w
        rw [norm_mul]
        calc
          ‖_‖ * ‖_‖ ≤ (C * ((1 + ‖w‖) ^ m * (1 + ‖w'‖) ^ m)) * (C * (1 + ‖w‖) ^ m) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = C ^ 2 * (1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m := by rw [pow_add]; ring
      calc
        ∑ r : Fin n, ‖_‖ ≤ ∑ _r : Fin n, C ^ 2 * (1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m :=
            Finset.sum_le_sum fun r _ ↦ ht1 r
        _ = (n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hinner_bd (t : ℝ) (ht : 0 ≤ t) :
        ‖∫ w' : E, mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j ∂γ‖ ≤
          (n : ℝ) * C ^ 2 * I_m * (1 + ‖w‖) ^ (m + m) := by
      have hint_w' : Integrable (fun w' : E ↦
          (n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m) γ :=
        (integrable_one_add_norm_pow_stdGaussian m).const_mul _
      have h1 := norm_integral_le_integral_norm (f := fun w' : E ↦ mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) (μ := γ)
      have hcont_w' : Continuous (fun w' : E ↦ mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) :=
        continuous_mehlerKernel_comp hDF_r continuous_const (by fun_prop) i j
      have hmk_int : Integrable (fun w' : E ↦ mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) γ :=
        hint_w'.mono' hcont_w'.aestronglyMeasurable (.of_forall fun w' ↦ hpt t ht w')
      refine h1.trans ((integral_mono hmk_int.norm hint_w' fun w' ↦ hpt t ht w').trans ?_)
      rw [integral_const_mul]
      linarith
    have houter_bd : IntegrableOn (fun t : ℝ ↦
        Real.exp (-t) * ((n : ℝ) * C ^ 2 * I_m * (1 + ‖w‖) ^ (m + m))) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_neg_Ioi 0).mul_const _
    calc
      ‖mehlerSteinKernel F w i j‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-t) * ∫ w' : E, mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j ∂γ‖ := by
          rw [mehlerSteinKernel_apply]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ),
            Real.exp (-t) * ((n : ℝ) * C ^ 2 * I_m * (1 + ‖w‖) ^ (m + m)) := by
          refine setIntegral_mono_on ?_ houter_bd measurableSet_Ioi fun t ht ↦ ?_
          · have hmeas_t : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-t) *
                ∫ w' : E, mehlerKernel F w
                  (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j ∂γ)
                (volume.restrict (Ioi (0 : ℝ))) := by
              have hjoint : Continuous (fun q : ℝ × E ↦ Real.exp (-q.1) * mehlerKernel F w
                  (Real.exp (-q.1) • w + Real.sqrt (1 - Real.exp (-2 * q.1)) • q.2) i j) :=
                (Real.continuous_exp.comp continuous_fst.neg).mul
                  (continuous_mehlerKernel_comp hDF_r continuous_const (by fun_prop) i j)
              have hsm := hjoint.stronglyMeasurable.integral_prod_right' (ν := γ)
              refine hsm.aestronglyMeasurable.congr (.of_forall fun t ↦ ?_)
              dsimp only
              exact integral_const_mul _ _
            refine (houter_bd.mono' hmeas_t ?_).norm
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_left (hinner_bd t ht.le) (Real.exp_pos _).le
          · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_left (hinner_bd t ht.le) (Real.exp_pos _).le
      _ = (n : ℝ) * C ^ 2 * I_m * (1 + ‖w‖) ^ (m + m) := by
          rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  have heq : (fun w : E ↦ ‖mehlerSteinKernel F w - S‖ ^ 2) =
      fun w ↦ ∑ i : ι, ∑ j : ι, (mehlerSteinKernel F w i j - S i j) ^ 2 :=
    funext fun w ↦ frobenius_sq_eq_sum (mehlerSteinKernel F w - S)
  rw [heq]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have hm_ij : AEStronglyMeasurable (fun w : E ↦ (mehlerSteinKernel F w i j - S i j) ^ 2) γ :=
    ((measurable_entry hTm i j).sub measurable_const).pow_const 2 |>.aestronglyMeasurable
  set K := (n : ℝ) * C ^ 2 * I_m
  refine (((integrable_one_add_norm_pow_stdGaussian (m + m + (m + m))).const_mul (2 * K ^ 2)).add
    (integrable_const (2 * (S i j) ^ 2))).mono' hm_ij (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : (mehlerSteinKernel F w i j) ^ 2 ≤ K ^ 2 * (1 + ‖w‖) ^ (m + m + (m + m)) := by
    have hle := hentry_bd w i j
    rw [Real.norm_eq_abs] at hle
    calc
      (mehlerSteinKernel F w i j) ^ 2 = |mehlerSteinKernel F w i j| ^ 2 := (sq_abs _).symm
      _ ≤ (K * (1 + ‖w‖) ^ (m + m)) ^ 2 :=
          sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hle
      _ = K ^ 2 * (1 + ‖w‖) ^ (m + m + (m + m)) := by rw [mul_pow, ← pow_mul, mul_two]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (mehlerSteinKernel F w i j + S i j)]

/-- **Second-Moment Frobenius Upper Bound for the Mehler Stein Kernel**:
for a centered $C^2$ map $F \colon \mathbb{R}^n \to \mathbb{R}^\iota$ with polynomial growth of
$F, \mathrm{D}F, \mathrm{D}^2 F$, and $S = \mathrm{Cov}(F_\# \gamma_n)$,
$$\int_{\mathbb{R}^n} \|\tau_F(w) - S\|_{\mathrm{HS}}^2 \,\mathrm{d}\gamma_n(w)
  \le \int_0^\infty e^{-t} \int_{\mathbb{R}^n \times \mathbb{R}^n}
    \bigl\|A_F\bigl(w, e^{-t} w + \sqrt{1 - e^{-2t}}\,w'\bigr)\bigr\|_{\mathrm{HS}}^2
    \,\mathrm{d}(\gamma_n \otimes \gamma_n)(w, w') \,\mathrm{d}t.$$ -/
theorem integral_frobenius_sq_mehlerSteinKernel_le {n : ℕ} {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} (hF2 : ContDiff ℝ 2 F)
    (hF0 : ∫ w, F w ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0)
    (hF_poly : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n),
      ‖F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ F w‖ ≤ C * (1 + ‖w‖) ^ m ∧
      ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (1 + ‖w‖) ^ m) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let S := TauCeti.covMatrix (γ.map F)
    ∫ w, ‖mehlerSteinKernel F w - S‖ ^ 2 ∂γ ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
        ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ‖mehlerKernel F q.1
            (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2
          ∂(γ.prod γ) := by
  intro γ S
  obtain ⟨C, m, hC, hFp⟩ := hF_poly
  let E := EuclideanSpace ℝ (Fin n)
  have hDF_cont : Continuous (fderiv ℝ F) := hF2.continuous_fderiv (by norm_num)
  have hDF_r (r : Fin n) : Continuous (fun w : E ↦ fderiv ℝ F w (EuclideanSpace.single r 1)) :=
    hDF_cont.clm_apply continuous_const
  have hTm := measurable_mehlerSteinKernel hF2
  have hT2_0 := integrable_frobenius_sq_mehlerSteinKernel_sub hF2 ⟨C, m, hC, fun w ↦ (hFp w).2.1⟩ 0
  have hT2_S := integrable_frobenius_sq_mehlerSteinKernel_sub hF2 ⟨C, m, hC, fun w ↦ (hFp w).2.1⟩ S
  have hEntry2 (i j : ι) : Integrable (fun w : E ↦ (mehlerSteinKernel F w i j) ^ 2) γ := by
    refine hT2_0.mono' ((measurable_entry hTm i j).pow_const 2).aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sub_zero]
    have hle : |mehlerSteinKernel F w i j| ≤ ‖mehlerSteinKernel F w‖ := by
      simpa [Real.norm_eq_abs] using
        Matrix.norm_apply_le_frobenius_norm (mehlerSteinKernel F w) i j
    simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr hle
  have hEntry1 (i j : ι) : Integrable (fun w : E ↦ mehlerSteinKernel F w i j) γ := by
    refine ((hEntry2 i j).add (integrable_const 1)).mono'
      (measurable_entry hTm i j).aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [sq_abs (mehlerSteinKernel F w i j), sq_nonneg (|mehlerSteinKernel F w i j| - 1)]
  -- Step 1: Centering reduces the Frobenius square (`Var ≤ E[X^2]`).
  have hvar_le : ∫ w, ‖mehlerSteinKernel F w - S‖ ^ 2 ∂γ ≤
      ∫ w, ‖mehlerSteinKernel F w‖ ^ 2 ∂γ := by
    have h1 : (fun w : E ↦ ‖mehlerSteinKernel F w - S‖ ^ 2) =
        fun w ↦ ∑ i : ι, ∑ j : ι, (mehlerSteinKernel F w i j - S i j) ^ 2 :=
      funext fun w ↦ frobenius_sq_eq_sum _
    have h2 : (fun w : E ↦ ‖mehlerSteinKernel F w‖ ^ 2) =
        fun w ↦ ∑ i : ι, ∑ j : ι, (mehlerSteinKernel F w i j) ^ 2 :=
      funext fun w ↦ frobenius_sq_eq_sum _
    have hsub2 (i j : ι) : Integrable (fun w : E ↦ (mehlerSteinKernel F w i j - S i j) ^ 2) γ := by
      have hexp : (fun w : E ↦ (mehlerSteinKernel F w i j - S i j) ^ 2) =
          fun w ↦ (mehlerSteinKernel F w i j) ^ 2 - (2 * S i j) * mehlerSteinKernel F w i j +
            (S i j) ^ 2 := by funext w; ring
      rw [hexp]
      exact ((hEntry2 i j).sub ((hEntry1 i j).const_mul _)).add (integrable_const _)
    rw [h1, h2,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hsub2 i j,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hEntry2 i j]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hsub2 i j, integral_finsetSum _ fun j _ ↦ hEntry2 i j]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hexp : (fun w : E ↦ (mehlerSteinKernel F w i j - S i j) ^ 2) =
        fun w ↦ (mehlerSteinKernel F w i j) ^ 2 - (2 * S i j) * mehlerSteinKernel F w i j +
          (S i j) ^ 2 := by funext w; ring
    have hsub : Integrable (fun w : E ↦
        (mehlerSteinKernel F w i j) ^ 2 - (2 * S i j) * mehlerSteinKernel F w i j) γ :=
      (hEntry2 i j).sub ((hEntry1 i j).const_mul (2 * S i j))
    rw [hexp, integral_add hsub (integrable_const _),
      integral_sub (hEntry2 i j) ((hEntry1 i j).const_mul (2 * S i j)), integral_const_mul,
      integral_const, probReal_univ, one_smul,
      integral_mehlerSteinKernel_eq_covMatrix hF2 hF0 ⟨C, m, hC, hFp⟩ i j]
    nlinarith [sq_nonneg (S i j)]
  -- Step 2: Pointwise Cauchy--Schwarz on `e^{-t} dt` and `γ` for each `(i, j)`.
  set μ_t : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmk_bd (t : ℝ) (ht : 0 ≤ t) (q : E × E) (i j : ι) :
      ‖mehlerKernel F q.1
          (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2) i j‖ ≤
        (n : ℝ) * C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) := by
    rw [mehlerKernel_apply]
    refine (norm_sum_le _ _).trans ?_
    set qt : E := Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2
    have hterm (r : Fin n) :
        ‖(fderiv ℝ F qt (EuclideanSpace.single r 1)).ofLp i *
          (fderiv ℝ F q.1 (EuclideanSpace.single r 1)).ofLp j‖ ≤
          C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) := by
      have h1 : ‖(fderiv ℝ F qt (EuclideanSpace.single r 1)).ofLp i‖ ≤
          C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by
        calc
          ‖(fderiv ℝ F qt (EuclideanSpace.single r 1)).ofLp i‖
            ≤ ‖fderiv ℝ F qt (EuclideanSpace.single r 1)‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖fderiv ℝ F qt‖ * ‖EuclideanSpace.single r (1 : ℝ)‖ :=
                (fderiv ℝ F qt).le_opNorm _
          _ = ‖fderiv ℝ F qt‖ := by simp [EuclideanSpace.single, PiLp.norm_single]
          _ ≤ C * (1 + ‖qt‖) ^ m := (hFp qt).2.1
          _ ≤ C * ((1 + ‖q.1‖) * (1 + ‖q.2‖)) ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                  (norm_mehler_interp_le ht q.1 q.2) m) hC
          _ = C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m) := by rw [mul_pow]
      have h2 : ‖(fderiv ℝ F q.1 (EuclideanSpace.single r 1)).ofLp j‖ ≤ C * (1 + ‖q.1‖) ^ m := by
        calc
          ‖_‖ ≤ ‖fderiv ℝ F q.1 (EuclideanSpace.single r 1)‖ := PiLp.norm_apply_le _ j
          _ ≤ ‖fderiv ℝ F q.1‖ * ‖EuclideanSpace.single r (1 : ℝ)‖ := (fderiv ℝ F q.1).le_opNorm _
          _ = ‖fderiv ℝ F q.1‖ := by simp [EuclideanSpace.single, PiLp.norm_single]
          _ ≤ C * (1 + ‖q.1‖) ^ m := (hFp q.1).2.1
      rw [norm_mul]
      calc
        ‖_‖ * ‖_‖ ≤ (C * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ m)) * (C * (1 + ‖q.1‖) ^ m) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) := by rw [pow_add]; ring
    calc
      ∑ r : Fin n, ‖_‖ ≤ ∑ _r : Fin n, C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (n : ℝ) * C ^ 2 * ((1 + ‖q.1‖) ^ (m + m) * (1 + ‖q.2‖) ^ m) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hsq_joint : Integrable (fun z : ℝ × (E × E) ↦
      Real.exp (-z.1) *
        ‖mehlerKernel F z.2.1
          (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2)‖ ^ 2)
      (μ_t.prod (γ.prod γ)) := by
    have heq : (fun z : ℝ × (E × E) ↦ Real.exp (-z.1) *
        ‖mehlerKernel F z.2.1
          (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2)‖ ^ 2) =
        fun z ↦ ∑ i : ι, ∑ j : ι, Real.exp (-z.1) * (mehlerKernel F z.2.1
          (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j) ^ 2 := by
      funext z; rw [frobenius_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hcont : Continuous (fun z : ℝ × (E × E) ↦ Real.exp (-z.1) * (mehlerKernel F z.2.1
        (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j) ^ 2) := by
      have hwt : Continuous (fun z : ℝ × (E × E) ↦
          Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) := by fun_prop
      have hmk : Continuous (fun z : ℝ × (E × E) ↦ mehlerKernel F z.2.1
          (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2) i j) :=
        continuous_mehlerKernel_comp hDF_r (continuous_fst.comp continuous_snd) hwt i j
      exact (Real.continuous_exp.comp continuous_fst.neg).mul (hmk.pow 2)
    have hdom : Integrable (fun z : ℝ × (E × E) ↦
        Real.exp (-z.1) * (((n : ℝ) * C ^ 2) ^ 2 *
          ((1 + ‖z.2.1‖) ^ (m + m + (m + m)) * (1 + ‖z.2.2‖) ^ (m + m))))
        (μ_t.prod (γ.prod γ)) :=
      (integrableOn_exp_neg_Ioi 0).mul_prod
        (((integrable_one_add_norm_pow_stdGaussian (m + m + (m + m))).mul_prod
          (integrable_one_add_norm_pow_stdGaussian (m + m))).const_mul (((n : ℝ) * C ^ 2) ^ 2))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioi)] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hle := hmk_bd z.1 hz.le z.2 i j
    rw [Real.norm_eq_abs] at hle
    calc
      (mehlerKernel _ _ _ i j) ^ 2 = |mehlerKernel _ _ _ i j| ^ 2 := (sq_abs _).symm
      _ ≤ ((n : ℝ) * C ^ 2 * ((1 + ‖z.2.1‖) ^ (m + m) * (1 + ‖z.2.2‖) ^ m)) ^ 2 :=
          sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hle
      _ = ((n : ℝ) * C ^ 2) ^ 2 *
            ((1 + ‖z.2.1‖) ^ (m + m + (m + m)) * (1 + ‖z.2.2‖) ^ (m + m)) := by
          simp only [mul_pow, ← pow_mul, mul_two]
  have hpt_cs (w : E) : ‖mehlerSteinKernel F w‖ ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
        ∫ w' : E, ‖mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w')‖ ^ 2 ∂γ := by
    rw [frobenius_sq_eq_sum]
    have hent_cs (i j : ι) : (mehlerSteinKernel F w i j) ^ 2 ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          ∫ w' : E, (mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2 ∂γ := by
      have hmk_int_w' (t : ℝ) (ht : 0 ≤ t) :
          Integrable (fun w' : E ↦ mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) γ := by
        have hcont : Continuous (fun w' : E ↦ mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) :=
          continuous_mehlerKernel_comp hDF_r continuous_const (by fun_prop) i j
        refine ((integrable_one_add_norm_pow_stdGaussian m).const_mul
          ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m))).mono' hcont.aestronglyMeasurable
          (.of_forall fun w' ↦ by
            simpa [mul_assoc] using hmk_bd t ht (w, w') i j)
      have hmk_sq_w' (t : ℝ) (ht : 0 ≤ t) :
          Integrable (fun w' : E ↦ (mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2) γ := by
        have hcont : Continuous (fun w' : E ↦ (mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2) :=
          (continuous_mehlerKernel_comp hDF_r continuous_const (by fun_prop) i j).pow 2
        refine ((integrable_one_add_norm_pow_stdGaussian (m + m)).const_mul
          (((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2)).mono' hcont.aestronglyMeasurable
          (.of_forall fun w' ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle := hmk_bd t ht (w, w') i j
        rw [Real.norm_eq_abs] at hle
        calc
          (mehlerKernel _ _ _ i j) ^ 2 = |mehlerKernel _ _ _ i j| ^ 2 := (sq_abs _).symm
          _ ≤ ((n : ℝ) * C ^ 2 * ((1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m)) ^ 2 :=
              sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hle
          _ = ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2 * (1 + ‖w'‖) ^ (m + m) := by
              simp only [mul_pow, ← pow_mul, mul_two]; ring
      let g (t : ℝ) : ℝ := ∫ w' : E, mehlerKernel F w
        (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j ∂γ
      have hg_sq_le (t : ℝ) (ht : 0 ≤ t) : (g t) ^ 2 ≤
          ∫ w' : E, (mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2 ∂γ :=
        sq_integral_le_integral_sq_prob (hmk_int_w' t ht) (hmk_sq_w' t ht)
      have hgm : StronglyMeasurable g := by
        have hcont : Continuous (fun q : ℝ × E ↦ mehlerKernel F w
            (Real.exp (-q.1) • w + Real.sqrt (1 - Real.exp (-2 * q.1)) • q.2) i j) :=
          continuous_mehlerKernel_comp hDF_r continuous_const (by fun_prop) i j
        exact hcont.stronglyMeasurable.integral_prod_right' (ν := γ)
      have hg_bd (t : ℝ) (ht : 0 ≤ t) :
          ‖g t‖ ≤ (n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m) * ∫ w' : E, (1 + ‖w'‖) ^ m ∂γ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_w' : Integrable (fun w' : E ↦
            (n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m) γ :=
          (integrable_one_add_norm_pow_stdGaussian m).const_mul _
        refine (integral_mono (hmk_int_w' t ht).norm hdom_w' fun w' ↦ by
          simpa [mul_assoc] using hmk_bd t ht (w, w') i j).trans_eq ?_
        rw [integral_const_mul]
      set Kw : ℝ := (n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m) * ∫ w' : E, (1 + ‖w'‖) ^ m ∂γ
      have hKw_nn : 0 ≤ Kw := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
      have hg1 : IntegrableOn (fun t ↦ Real.exp (-t) * g t) (Ioi (0 : ℝ)) := by
        refine ((integrableOn_exp_neg_Ioi 0).mul_const Kw).mono'
          ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
            hgm.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hg_bd t ht.le) (Real.exp_pos _).le
      have hg2 : IntegrableOn (fun t ↦ Real.exp (-t) * (g t) ^ 2) (Ioi (0 : ℝ)) := by
        refine ((integrableOn_exp_neg_Ioi 0).mul_const (Kw ^ 2)).mono'
          ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
            (hgm.pow 2).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hle := hg_bd t ht.le; rw [Real.norm_eq_abs] at hle
        rw [← sq_abs]
        exact sq_le_sq₀ (abs_nonneg _) hKw_nn |>.mpr hle
      have hrhs_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) *
          ∫ w' : E, (mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2 ∂γ)
          (Ioi (0 : ℝ)) := by
        have hsm : StronglyMeasurable (fun t : ℝ ↦
            ∫ w' : E, (mehlerKernel F w
              (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2 ∂γ) := by
          have hcont : Continuous (fun q : ℝ × E ↦ (mehlerKernel F w
              (Real.exp (-q.1) • w + Real.sqrt (1 - Real.exp (-2 * q.1)) • q.2) i j) ^ 2) :=
            (continuous_mehlerKernel_comp hDF_r continuous_const (by fun_prop) i j).pow 2
          exact hcont.stronglyMeasurable.integral_prod_right' (ν := γ)
        set Kw2 : ℝ := ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2 *
          ∫ w' : E, (1 + ‖w'‖) ^ (m + m) ∂γ
        refine ((integrableOn_exp_neg_Ioi 0).mul_const Kw2).mono'
          ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
            hsm.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hdom_w' : Integrable (fun w' : E ↦
            ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2 * (1 + ‖w'‖) ^ (m + m)) γ :=
          (integrable_one_add_norm_pow_stdGaussian (m + m)).const_mul _
        refine (integral_mono (hmk_sq_w' t ht.le) hdom_w' fun w' ↦ ?_).trans_eq
          (integral_const_mul _ _)
        have hle := hmk_bd t ht.le (w, w') i j; rw [Real.norm_eq_abs] at hle
        rw [← sq_abs]
        calc
          |mehlerKernel _ _ _ i j| ^ 2
            ≤ ((n : ℝ) * C ^ 2 * ((1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m)) ^ 2 :=
              sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hle
          _ = ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2 * (1 + ‖w'‖) ^ (m + m) := by
              simp only [mul_pow, ← pow_mul, mul_two]; ring
      calc
        (mehlerSteinKernel F w i j) ^ 2
          = (∫ t in Ioi (0 : ℝ), Real.exp (-t) * g t) ^ 2 := by rw [mehlerSteinKernel_apply]
        _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (g t) ^ 2 :=
              sq_integral_exp_neg_Ioi_le hg1 hg2
        _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
              ∫ w' : E, (mehlerKernel F w
                (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2 ∂γ :=
              setIntegral_mono_on hg2 hrhs_int measurableSet_Ioi fun t ht ↦
                mul_le_mul_of_nonneg_left (hg_sq_le t ht.le) (Real.exp_pos _).le
    have hrhs_int_ij (i j : ι) : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) *
        ∫ w' : E, (mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2 ∂γ)
        (Ioi (0 : ℝ)) := by
      have hsm : StronglyMeasurable (fun t : ℝ ↦
          ∫ w' : E, (mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2 ∂γ) := by
        have hcont : Continuous (fun q : ℝ × E ↦ (mehlerKernel F w
            (Real.exp (-q.1) • w + Real.sqrt (1 - Real.exp (-2 * q.1)) • q.2) i j) ^ 2) :=
          (continuous_mehlerKernel_comp hDF_r continuous_const (by fun_prop) i j).pow 2
        exact hcont.stronglyMeasurable.integral_prod_right' (ν := γ)
      set Kw2 : ℝ := ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2 *
        ∫ w' : E, (1 + ‖w'‖) ^ (m + m) ∂γ
      refine ((integrableOn_exp_neg_Ioi 0).mul_const Kw2).mono'
        ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
          hsm.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hdom_w' : Integrable (fun w' : E ↦
          ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2 * (1 + ‖w'‖) ^ (m + m)) γ :=
        (integrable_one_add_norm_pow_stdGaussian (m + m)).const_mul _
      have hcont_w' : Continuous (fun w' : E ↦ (mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2) :=
        (continuous_mehlerKernel_comp hDF_r continuous_const (by fun_prop) i j).pow 2
      have hmk_sq : Integrable (fun w' : E ↦ (mehlerKernel F w
          (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2) γ :=
        hdom_w'.mono' hcont_w'.aestronglyMeasurable (.of_forall fun w' ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle := hmk_bd t ht.le (w, w') i j; rw [Real.norm_eq_abs] at hle
          rw [← sq_abs]
          calc
            |mehlerKernel _ _ _ i j| ^ 2
              ≤ ((n : ℝ) * C ^ 2 * ((1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m)) ^ 2 :=
                sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hle
            _ = ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2 * (1 + ‖w'‖) ^ (m + m) := by
                simp only [mul_pow, ← pow_mul, mul_two]; ring)
      refine (integral_mono hmk_sq hdom_w' fun w' ↦ ?_).trans_eq (integral_const_mul _ _)
      have hle := hmk_bd t ht.le (w, w') i j; rw [Real.norm_eq_abs] at hle
      rw [← sq_abs]
      calc
        |mehlerKernel _ _ _ i j| ^ 2
          ≤ ((n : ℝ) * C ^ 2 * ((1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m)) ^ 2 :=
            sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hle
        _ = ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2 * (1 + ‖w'‖) ^ (m + m) := by
            simp only [mul_pow, ← pow_mul, mul_two]; ring
    calc
      ∑ i : ι, ∑ j : ι, (mehlerSteinKernel F w i j) ^ 2
        ≤ ∑ i : ι, ∑ j : ι, ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
            ∫ w' : E, (mehlerKernel F w
              (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2 ∂γ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hent_cs i j
      _ = ∫ t in Ioi (0 : ℝ), ∑ i : ι, ∑ j : ι, Real.exp (-t) *
            ∫ w' : E, (mehlerKernel F w
              (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2 ∂γ := by
          simp_rw [← integral_finsetSum _ fun j _ ↦ hrhs_int_ij _ j]
          rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hrhs_int_ij i j]
      _ = ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
            ∫ w' : E, ‖mehlerKernel F w
              (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w')‖ ^ 2 ∂γ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          simp_rw [← Finset.mul_sum]
          congr 1
          have hmk_sq_w' (i j : ι) : Integrable (fun w' : E ↦ (mehlerKernel F w
              (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2) γ := by
            have hcont : Continuous (fun w' : E ↦ (mehlerKernel F w
                (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w') i j) ^ 2) :=
              (continuous_mehlerKernel_comp hDF_r continuous_const (by fun_prop) i j).pow 2
            refine ((integrable_one_add_norm_pow_stdGaussian (m + m)).const_mul
              (((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2)).mono' hcont.aestronglyMeasurable
              (.of_forall fun w' ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hle := hmk_bd t ht.le (w, w') i j; rw [Real.norm_eq_abs] at hle
            rw [← sq_abs]
            calc
              |mehlerKernel _ _ _ i j| ^ 2
                ≤ ((n : ℝ) * C ^ 2 * ((1 + ‖w‖) ^ (m + m) * (1 + ‖w'‖) ^ m)) ^ 2 :=
                  sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hle
              _ = ((n : ℝ) * C ^ 2 * (1 + ‖w‖) ^ (m + m)) ^ 2 * (1 + ‖w'‖) ^ (m + m) := by
                  simp only [mul_pow, ← pow_mul, mul_two]; ring
          simp_rw [← integral_finsetSum _ fun j _ ↦ hmk_sq_w' _ j]
          rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hmk_sq_w' i j]
          exact integral_congr_ae (.of_forall fun w' ↦ (frobenius_sq_eq_sum _).symm)
  -- Step 3: Integrate the pointwise bound over `w ~ γ` and apply Fubini.
  let eA : (ℝ × (E × E)) ≃ᵐ (E × (ℝ × E)) :=
    (MeasurableEquiv.prodAssoc).symm.trans
      ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl E)) |>.trans
      MeasurableEquiv.prodAssoc
  have hmpA : MeasurePreserving eA (μ_t.prod (γ.prod γ)) (γ.prod (μ_t.prod γ)) :=
    (MeasureTheory.measurePreserving_prodAssoc γ μ_t γ).comp
      (((Measure.measurePreserving_swap (μ := μ_t) (ν := γ)).prod (MeasurePreserving.id γ)).comp
        ((MeasureTheory.measurePreserving_prodAssoc μ_t γ γ).symm))
  have hpull : Integrable (fun u : E × (ℝ × E) ↦ Real.exp (-u.2.1) *
      ‖mehlerKernel F u.1
        (Real.exp (-u.2.1) • u.1 + Real.sqrt (1 - Real.exp (-2 * u.2.1)) • u.2.2)‖ ^ 2)
      (γ.prod (μ_t.prod γ)) :=
    ((hmpA.symm.integrable_comp_emb eA.symm.measurableEmbedding).mpr hsq_joint).congr
      (.of_forall fun ⟨w, t, w'⟩ ↦ rfl)
  have hT2_0' : Integrable (fun w : E ↦ ‖mehlerSteinKernel F w‖ ^ 2) γ := by
    simpa only [sub_zero] using hT2_0
  have hrhs_w_int : Integrable (fun w : E ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
      ∫ w' : E, ‖mehlerKernel F w
        (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w')‖ ^ 2 ∂γ) γ := by
    refine hpull.integral_prod_left.congr ?_
    filter_upwards [hpull.prod_right_ae] with w hw
    rw [integral_prod _ hw]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only
    exact integral_const_mul _ _
  calc
    ∫ w, ‖mehlerSteinKernel F w - S‖ ^ 2 ∂γ
      ≤ ∫ w, ‖mehlerSteinKernel F w‖ ^ 2 ∂γ := hvar_le
    _ ≤ ∫ w : E, (∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          ∫ w' : E, ‖mehlerKernel F w
            (Real.exp (-t) • w + Real.sqrt (1 - Real.exp (-2 * t)) • w')‖ ^ 2 ∂γ) ∂γ :=
        integral_mono hT2_0' hrhs_w_int hpt_cs
    _ = ∫ u : E × (ℝ × E), Real.exp (-u.2.1) *
          ‖mehlerKernel F u.1
            (Real.exp (-u.2.1) • u.1 + Real.sqrt (1 - Real.exp (-2 * u.2.1)) • u.2.2)‖ ^ 2
          ∂(γ.prod (μ_t.prod γ)) := by
        rw [integral_prod _ hpull]
        refine integral_congr_ae ?_
        filter_upwards [hpull.prod_right_ae] with w hw
        rw [integral_prod _ hw]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only
        exact (integral_const_mul _ _).symm
    _ = ∫ z : ℝ × (E × E), Real.exp (-z.1) *
          ‖mehlerKernel F z.2.1
            (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2)‖ ^ 2
          ∂(μ_t.prod (γ.prod γ)) :=
        hmpA.symm.integral_comp eA.symm.measurableEmbedding
          (fun z : ℝ × (E × E) ↦ Real.exp (-z.1) *
            ‖mehlerKernel F z.2.1
              (Real.exp (-z.1) • z.2.1 + Real.sqrt (1 - Real.exp (-2 * z.1)) • z.2.2)‖ ^ 2)
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          ∫ q : E × E, ‖mehlerKernel F q.1
            (Real.exp (-t) • q.1 + Real.sqrt (1 - Real.exp (-2 * t)) • q.2)‖ ^ 2 ∂(γ.prod γ) := by
        rw [integral_prod _ hsq_joint]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only
        exact integral_const_mul _ _

end MehlerSteinVariance

end PaperLib.Probability
