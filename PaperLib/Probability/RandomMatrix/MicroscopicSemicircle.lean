/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.MicroscopicMoments

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Microscopic Semicircle, Undercrowding, Inverse Moments, and Spectral Distortion

Top-level umbrella and spectral-distortion moment bound
(`\label{thm:rmt-microscopic-distortion}`(ii)) for real symmetric sub-Gaussian random matrices
$A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$).

This module publicly re-exports:

* `PaperLib.Probability.RandomMatrix.MicroscopicResolvent`: symmetric eigenvalue/singular-value
  counting, Cauchy interlacing, semicircle stability, and Hanson--Wright fiber concentration.
* `PaperLib.Probability.RandomMatrix.MicroscopicBootstrap`: all-rows vertical resolvent
  bootstrap down to $n \eta \gtrsim \delta^{-2} \max(1, \log n)$.
* `PaperLib.Probability.RandomMatrix.MicroscopicCounting`: `ProbabilityTheory.symmEigCount`,
  (under standard Lean axioms) `HasSymmEntryLaw.measureReal_esy_counting_gt_le` (`\label{lem:ESY}`),
  and
  `ProbabilityTheory.HasMicroESYCounting` with `[Nontrivial]` witnesses.
* `PaperLib.Probability.RandomMatrix.MicroscopicDistortionNorm`: `Matrix.spectralDistortionNorm`
  ($\|M\|_\ast$), Frobenius comparisons, measurability, and `Matrix.singularValues_inv_apply`.
* `PaperLib.Probability.RandomMatrix.MicroscopicMoments`: operator-norm moments,
  `\label{cl:ESY-consequence}` undercrowding tails, `\label{cl:ESY-other-direction}`,
  (under standard Lean axioms) bulk moments, and `\label{lem:upper-moments}` inverse singular-value
  moments.

In addition, this module proves:

* `ProbabilityTheory.HasMicroESYCounting.integral_spectralDistortionNorm_inv_div_rpow_le`
  (`\label{thm:rmt-microscopic-distortion}`(ii), `\label{cor:distortion}`): uniform
  $p$-th moment bound for $(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p$.
* `[Nontrivial]` Rademacher, Gaussian, and concrete `1 : Matrix (Fin 2) (Fin 2) ℝ` witnesses.

## Main declarations

* `ProbabilityTheory.HasMicroESYCounting.integral_spectralDistortionNorm_inv_div_rpow_le`.
* `ProbabilityTheory.rademacher_symm_esy_counting_witness`.
* `ProbabilityTheory.gaussian_symm_esy_counting_witness`.
* `ProbabilityTheory.spectralDistortionNorm_one_fin_two`.
-/

public section
noncomputable section

open PaperLib.ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

section SpectralDistortionMoments

open MeasureTheory TauCeti.Probability

private lemma toReal_eLpNorm_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_meas : Measurable f)
    {q : ℝ} (hq : 0 < q) (hf_mem : MemLp f (ENNReal.ofReal q) P) :
    (eLpNorm f (ENNReal.ofReal q) P).toReal = (∫ ω, f ω ^ q ∂P) ^ (1 / q) := by
  have hne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hnetop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hne0 hnetop hf_meas.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq.le]
  have hfin := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hne0 hnetop
    hf_meas.aestronglyMeasurable).mp hf_mem.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hq.le] at hfin
  have heq : (fun ω ↦ ‖f ω‖ₑ ^ q) = fun ω ↦ ENNReal.ofReal (f ω ^ q) := by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω),
      ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hq.le]
  have hf_int : Integrable (fun ω ↦ f ω ^ q) P := by
    refine ⟨(hf_meas.pow_const q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf_nn _) q), heq] using hfin
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all P fun ω ↦ Real.rpow_nonneg (hf_nn ω) q),
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nn ω) q)]

private lemma log_two_add_sq_div_sq_le (k : ℕ) :
    Real.log ((k + 2 : ℕ) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤
      32 * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcast : ((k + 2 : ℕ) : ℝ) = 2 + (k : ℝ) := by push_cast; ring
  rw [hcast]
  let u : ℝ := (2 + (k : ℝ)) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) _
  have hu4 : u ^ (4 : ℝ) = 2 + (k : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])]; norm_num
  have hlog : Real.log (2 + (k : ℝ)) ≤ 4 * u := by
    calc Real.log (2 + (k : ℝ)) = Real.log (u ^ (4 : ℝ)) := by rw [hu4]
      _ = 4 * Real.log u := by rw [Real.log_rpow hu_pos]
      _ ≤ 4 * (u - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu_pos) (by norm_num)
      _ ≤ 4 * u := by linarith
  have hlog_sq : Real.log (2 + (k : ℝ)) ^ 2 ≤ 16 * (2 + (k : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hlog_nn : 0 ≤ Real.log (2 + (k : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc Real.log (2 + (k : ℝ)) ^ 2 ≤ (4 * u) ^ 2 := pow_le_pow_left₀ hlog_nn hlog 2
      _ = 16 * u ^ 2 := by ring
      _ = 16 * (2 + (k : ℝ)) ^ ((1 : ℝ) / 2) := by
          dsimp only [u]
          rw [← Real.rpow_natCast (_ ^ _),
            ← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])]; norm_num
  have h2k : (2 + (k : ℝ)) ^ ((1 : ℝ) / 2) ≤ 2 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith : 2 + (k : ℝ) ≤ 2 * ((k : ℝ) + 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact h1.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (by linarith) _))
  have hdiv : Real.log (2 + (k : ℝ)) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤
      32 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) / ((k : ℝ) + 1) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_sub (by linarith)]; norm_num

private lemma integral_spectralDistortionNorm_inv_div_rpow_le_of_two_le {B p C₀ C_esy c₁ : ℝ}
    (hp : 2 ≤ p) (hC₀ : 0 < C₀) (hC_esy : 0 < C_esy) (hc₁ : 0 < c₁) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      HasMicroESYCounting A P C₀ C_esy c₁ →
      ∫ ω, ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p ∂P ≤ C_p := by
  obtain ⟨M_p, hM_pos, hM⟩ := HasMicroESYCounting.integral_inv_singularValues_rpow_le
    (B := B) (by linarith : 0 < p) hC₀ hC_esy hc₁
  let c' : ℝ := c₁ / Real.sqrt 2
  have hc'_pos : 0 < c' := by positivity
  let C₀' : ℝ := max C₀ 1 * Real.exp (c₁ * Real.sqrt C_esy)
  let m : ℕ := Nat.ceil (2 * p)
  let A_p : ℝ := 4 ^ p * M_p + C₀' * ((m.factorial : ℝ) / c' ^ m)
  have hA_p_pos : 0 < A_p := by positivity
  let S_inf : ℝ := ∑' r : ℕ, (r : ℝ) ^ (-(3 / 2 : ℝ))
  have hS_summ : Summable fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv (p := (3 / 2 : ℝ))).mpr (by norm_num)
  have hS_nn : 0 ≤ S_inf := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨(A_p ^ (2 / p) * (32 * S_inf)) ^ (p / 2) + 1, by positivity, ?_⟩
  intro Ω _ n A μ P hA hμ hESY
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 (ω : Ω) : ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p = 0 := by
      have : (A ω)⁻¹ = 0 := Matrix.ext fun i _ ↦ Fin.elim0 i
      simp [this, Real.zero_rpow (by linarith : p ≠ 0)]
    simp_rw [hA0, integral_zero]; positivity
  have hq : 1 ≤ p / 2 := by linarith
  have hq_pos : 0 < p / 2 := by linarith
  have hp_pos : 0 < p := by linarith
  let sv : ℕ → Ω → ℝ := fun k ω ↦ ((A ω)⁻¹).toEuclideanLin.singularValues k
  have hsv_meas (k : ℕ) : Measurable (sv k) :=
    (Matrix.measurable_singularValues_apply k).comp (Matrix.measurable_inv.comp hA.measurable)
  let ratioSq : Fin n → Ω → ℝ := fun k ω ↦
    (sv k.1 ω / sv 0 ω) ^ 2 * Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2
  have hratio_meas (k : Fin n) : Measurable (ratioSq k) :=
    (((hsv_meas k.1).div (hsv_meas 0)).pow_const 2).mul measurable_const
  have hratio_nn (k : Fin n) (ω : Ω) : 0 ≤ ratioSq k ω := by positivity
  have hratio_le (k : Fin n) (ω : Ω) : ratioSq k ω ≤ Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2 := by
    have h01 : sv k.1 ω / sv 0 ω ≤ 1 := by
      by_cases h0 : sv 0 ω = 0
      · simp [h0]
      · have hpos0 : 0 < sv 0 ω := lt_of_le_of_ne (LinearMap.singularValues_nonneg _ _) (Ne.symm h0)
        exact (div_le_one hpos0).mpr
          (((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _))
    have hsq1 : (sv k.1 ω / sv 0 ω) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ sv k.1 ω / sv 0 ω :=
        div_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
      nlinarith
    calc ratioSq k ω ≤ 1 * Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
      _ = _ := one_mul _
  have hratio_mem (k : Fin n) : MemLp (ratioSq k) (ENNReal.ofReal (p / 2)) P :=
    MemLp.of_bound (hratio_meas k).aestronglyMeasurable (Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hratio_nn k ω)]; exact hratio_le k ω)
  let sumRatio : Ω → ℝ := fun ω ↦ ∑ k : Fin n, ratioSq k ω
  have hsum_mem : MemLp sumRatio (ENNReal.ofReal (p / 2)) P :=
    memLp_finsetSum Finset.univ fun k _ ↦ hratio_mem k
  have hstar_eq (ω : Ω) : ((A ω)⁻¹.spectralDistortionNorm / sv 0 ω) ^ 2 = sumRatio ω := by
    dsimp only [sumRatio]
    by_cases h0 : sv 0 ω = 0
    · have hall (k : Fin n) : sv k.1 ω = 0 :=
        le_antisymm (h0 ▸ ((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _))
          (LinearMap.singularValues_nonneg _ _)
      have hstar0 : (A ω)⁻¹.spectralDistortionNorm = 0 := by
        rw [Matrix.spectralDistortionNorm_def]
        have : ∑ i : Fin n, (((A ω)⁻¹).toEuclideanLin.singularValues i) ^ 2 *
            Real.log ((i.val + 2 : ℕ) : ℝ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hk : ((A ω)⁻¹).toEuclideanLin.singularValues k = sv k.1 ω := rfl
            rw [hk, hall k, zero_pow two_ne_zero, zero_mul]
        rw [this, Real.sqrt_zero]
      simp [hstar0, h0, ratioSq]
    · rw [div_pow, Matrix.sq_spectralDistortionNorm, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ratioSq, sv]; ring
  have hsum_eq_lhs : (fun ω ↦ ((A ω)⁻¹.spectralDistortionNorm / sv 0 ω) ^ p) =
      fun ω ↦ sumRatio ω ^ (p / 2) := by
    ext ω
    have hnn : 0 ≤ (A ω)⁻¹.spectralDistortionNorm / sv 0 ω :=
      div_nonneg (Matrix.spectralDistortionNorm_nonneg _) (LinearMap.singularValues_nonneg _ _)
    rw [← hstar_eq ω, ← Real.rpow_natCast (_ / _) 2, ← Real.rpow_mul hnn]; ring_nf
  have htri : eLpNorm sumRatio (ENNReal.ofReal (p / 2)) P ≤
      ∑ k : Fin n, eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P := by
    rw [show sumRatio = ∑ k : Fin n, ratioSq k from by ext ω; simp [sumRatio]]
    exact eLpNorm_sum_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq)
  have htri_toReal : (eLpNorm sumRatio (ENNReal.ofReal (p / 2)) P).toReal ≤
      ∑ k : Fin n, (eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P).toReal := by
    have hfin : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P < ⊤ :=
      fun k _ ↦ (hratio_mem k).eLpNorm_lt_top
    exact ((ENNReal.toReal_le_toReal hsum_mem.eLpNorm_lt_top.ne
      (ENNReal.sum_lt_top.mpr hfin).ne).mpr htri).trans_eq
      (ENNReal.toReal_sum fun k hk ↦ (hfin k hk).ne)
  have hsum_meas : Measurable sumRatio := Finset.measurable_sum _ fun k _ ↦ hratio_meas k
  have hsum_nn (ω : Ω) : 0 ≤ sumRatio ω := Finset.sum_nonneg fun k _ ↦ hratio_nn k ω
  rw [toReal_eLpNorm_of_nonneg hsum_nn hsum_meas hq_pos hsum_mem] at htri_toReal
  have hk_term (k : Fin n) : (eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P).toReal ≤
      A_p ^ (2 / p) * (32 * ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    rw [toReal_eLpNorm_of_nonneg (hratio_nn k) (hratio_meas k) hq_pos (hratio_mem k)]
    have hk2_pos : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
    have hlog_nn : 0 ≤ Real.log ((k.val + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.val + 2))
    have hrpow_eq : (fun ω ↦ ratioSq k ω ^ (p / 2)) =
        fun ω ↦ (sv k.1 ω / sv 0 ω) ^ p * Real.log ((k.val + 2 : ℕ) : ℝ) ^ p := by
      ext ω; dsimp only [ratioSq]
      have hdiv_nn : 0 ≤ sv k.1 ω / sv 0 ω :=
        div_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
      rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast (_ / _) 2,
        ← Real.rpow_mul hdiv_nn, ← Real.rpow_natCast (Real.log _) 2, ← Real.rpow_mul hlog_nn]
      ring_nf
    rw [hrpow_eq, integral_mul_const, Real.mul_rpow (integral_nonneg fun _ ↦
      Real.rpow_nonneg (div_nonneg (LinearMap.singularValues_nonneg _ _)
        (LinearMap.singularValues_nonneg _ _)) _) (Real.rpow_nonneg hlog_nn _),
      ← Real.rpow_mul hlog_nn, show p * (1 / (p / 2)) = 2 by field_simp [hp_pos.ne'],
      Real.rpow_two]
    have hsplit_k (ω : Ω) : (sv k.1 ω / sv 0 ω) ^ p ≤
        (4 / ((k.1 : ℝ) + 1)) ^ p * (Real.sqrt n / (sv 0 ω * 1)) ^ p +
          {ω | 4 * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      have hdiv_nn : 0 ≤ sv k.1 ω / sv 0 ω :=
        div_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
      by_cases hlt : sv k.1 ω < 4 * Real.sqrt n / (k.1 + 1 : ℕ)
      · have h01 : 0 ≤ {ω | 4 * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω}.indicator
            (fun _ ↦ (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hle1 : sv k.1 ω / sv 0 ω ≤
            (4 / ((k.1 : ℝ) + 1)) * (Real.sqrt n / (sv 0 ω * 1)) := by
          have hcast : ((k.1 + 1 : ℕ) : ℝ) = (k.1 : ℝ) + 1 := by push_cast; ring
          rw [hcast] at hlt
          rw [mul_one, div_mul_div_comm, show 4 * Real.sqrt n / (((k.1 : ℝ) + 1) * sv 0 ω) =
            (4 * Real.sqrt n / ((k.1 : ℝ) + 1)) / sv 0 ω from (div_div _ _ _).symm]
          exact div_le_div_of_nonneg_right hlt.le (LinearMap.singularValues_nonneg _ _)
        calc (sv k.1 ω / sv 0 ω) ^ p
            ≤ ((4 / ((k.1 : ℝ) + 1)) * (Real.sqrt n / (sv 0 ω * 1))) ^ p :=
              Real.rpow_le_rpow hdiv_nn hle1 hp_pos.le
          _ = (4 / ((k.1 : ℝ) + 1)) ^ p * (Real.sqrt n / (sv 0 ω * 1)) ^ p :=
              Real.mul_rpow (by positivity) (div_nonneg (Real.sqrt_nonneg _)
                (mul_nonneg (LinearMap.singularValues_nonneg _ _) zero_le_one))
          _ ≤ _ := by linarith
      · push Not at hlt; rw [Set.indicator_of_mem hlt]
        have hle1 : sv k.1 ω / sv 0 ω ≤ 1 := by
          by_cases h0 : sv 0 ω = 0
          · simp [h0]
          · exact (div_le_one (lt_of_le_of_ne (LinearMap.singularValues_nonneg _ _)
              (Ne.symm h0))).mpr (((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _))
        have hpow1 : (sv k.1 ω / sv 0 ω) ^ p ≤ 1 := Real.rpow_le_one hdiv_nn hle1 hp_pos.le
        have hnn_first : 0 ≤ (4 / ((k.1 : ℝ) + 1)) ^ p * (Real.sqrt n / (sv 0 ω * 1)) ^ p :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (LinearMap.singularValues_nonneg _ _) zero_le_one)) p)
        linarith
    have hE_meas : MeasurableSet {ω | 4 * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω} :=
      measurableSet_le measurable_const (hsv_meas k.1)
    have hint_lhs : Integrable (fun ω ↦ (sv k.1 ω / sv 0 ω) ^ p) P := by
      refine (integrable_const (1 : ℝ)).mono'
        (((hsv_meas k.1).div (hsv_meas 0)).pow_const p).aestronglyMeasurable
        (ae_of_all P fun ω ↦ ?_)
      have hdiv_nn : 0 ≤ sv k.1 ω / sv 0 ω :=
        div_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hdiv_nn p)]
      by_cases h0 : sv 0 ω = 0
      · simp [h0, Real.zero_rpow hp_pos.ne']
      · exact Real.rpow_le_one hdiv_nn ((div_le_one (lt_of_le_of_ne
          (LinearMap.singularValues_nonneg _ _) (Ne.symm h0))).mpr
            (((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _))) hp_pos.le
    have hint_first : Integrable (fun ω ↦ (4 / ((k.1 : ℝ) + 1)) ^ p *
        (Real.sqrt n / (sv 0 ω * 1)) ^ p) P := by
      simpa only [Nat.cast_one, Nat.sub_self] using
        (HasSymmEntryLaw.integrable_inv_singularValues_rpow le_rfl hn hA hμ hp_pos).const_mul
          ((4 / ((k.1 : ℝ) + 1)) ^ p)
    have hint_ind : Integrable ({ω | 4 * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω}.indicator
        (fun _ ↦ (1 : ℝ))) P := (integrable_const (1 : ℝ)).indicator hE_meas
    have hint_k : ∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P ≤ A_p * ((k.1 : ℝ) + 1) ^ (-p) := by
      have h1 : ∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P ≤
          (4 / ((k.1 : ℝ) + 1)) ^ p * ∫ ω, (Real.sqrt n / (sv 0 ω * 1)) ^ p ∂P +
            P.real {ω | 4 * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω} := by
        have hm := integral_mono hint_lhs (hint_first.add hint_ind) hsplit_k
        have ha := integral_add hint_first hint_ind
        have hc := integral_const_mul (μ := P) ((4 / ((k.1 : ℝ) + 1)) ^ p)
          (fun ω ↦ (Real.sqrt n / (sv 0 ω * 1)) ^ p)
        have hi := integral_indicator_const (μ := P) (1 : ℝ) hE_meas
        simp only [Pi.add_apply, smul_eq_mul, mul_one] at hm ha hc hi ⊢
        linarith
      have hM_bd := hM (k := 1) le_rfl hn hA hμ hESY
      simp only [Nat.sub_self, Nat.cast_one] at hM_bd
      have hcl := hESY.measureReal_inv_singularValues_ge_four_sqrt_div_le (k := k.1 + 1)
        (by omega) k.isLt
      simp only [Nat.add_sub_cancel] at hcl
      have hexp_bound : Real.exp (-(c' * Real.sqrt ((k.1 + 1 : ℕ) : ℝ))) ≤
          ((m.factorial : ℝ) / c' ^ m) * ((k.1 : ℝ) + 1) ^ (-p) := by
        have hrm := rpow_mul_exp_neg_sqrt_le p c' hc'_pos
          (Nat.one_le_cast.mpr (by omega : 1 ≤ k.1 + 1))
        have hcast : ((k.1 + 1 : ℕ) : ℝ) = (k.1 : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hrm ⊢
        rw [Real.rpow_neg hk2_pos.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hk2_pos p)]
        linarith
      have hdiv_pow : (4 / ((k.1 : ℝ) + 1)) ^ p * M_p = 4 ^ p * M_p * ((k.1 : ℝ) + 1) ^ (-p) := by
        rw [Real.div_rpow (by norm_num) hk2_pos.le, Real.rpow_neg hk2_pos.le, div_eq_mul_inv]; ring
      calc ∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P
          ≤ (4 / ((k.1 : ℝ) + 1)) ^ p * ∫ ω, (Real.sqrt n / (sv 0 ω * 1)) ^ p ∂P +
              P.real {ω | 4 * Real.sqrt n / (k.1 + 1 : ℕ) ≤ sv k.1 ω} := h1
        _ ≤ (4 / ((k.1 : ℝ) + 1)) ^ p * M_p +
              C₀' * Real.exp (-(c' * Real.sqrt ((k.1 + 1 : ℕ) : ℝ))) := by gcongr
        _ ≤ 4 ^ p * M_p * ((k.1 : ℝ) + 1) ^ (-p) +
              C₀' * (((m.factorial : ℝ) / c' ^ m) * ((k.1 : ℝ) + 1) ^ (-p)) := by
            rw [hdiv_pow]; gcongr
        _ = A_p * ((k.1 : ℝ) + 1) ^ (-p) := by dsimp only [A_p]; ring
    have hrpow_k : (∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P) ^ (1 / (p / 2)) ≤
        A_p ^ (2 / p) * ((k.1 : ℝ) + 1) ^ (-2 : ℝ) := by
      have h1 : (∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P) ^ (1 / (p / 2)) ≤
          (A_p * ((k.1 : ℝ) + 1) ^ (-p)) ^ (2 / p) := by
        rw [show (1 : ℝ) / (p / 2) = 2 / p by ring]
        exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg
          (div_nonneg (LinearMap.singularValues_nonneg _ _)
            (LinearMap.singularValues_nonneg _ _)) _) hint_k (by positivity)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow hA_p_pos.le (Real.rpow_nonneg hk2_pos.le _),
        ← Real.rpow_mul hk2_pos.le, show -p * (2 / p) = (-2 : ℝ) by field_simp [hp_pos.ne']]
    calc (∫ ω, (sv k.1 ω / sv 0 ω) ^ p ∂P) ^ (1 / (p / 2)) *
          Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2
        ≤ (A_p ^ (2 / p) * ((k.1 : ℝ) + 1) ^ (-2 : ℝ)) *
            Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = A_p ^ (2 / p) * (Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2 / ((k.1 : ℝ) + 1) ^ 2) := by
          rw [Real.rpow_neg hk2_pos.le, Real.rpow_two, div_eq_mul_inv]; ring
      _ ≤ A_p ^ (2 / p) * (32 * ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
          gcongr; exact log_two_add_sq_div_sq_le k.1
  have hsum_bound :
      (∫ ω, sumRatio ω ^ (p / 2) ∂P) ^ (1 / (p / 2)) ≤ A_p ^ (2 / p) * (32 * S_inf) := by
    calc (∫ ω, sumRatio ω ^ (p / 2) ∂P) ^ (1 / (p / 2))
        ≤ ∑ k : Fin n, (eLpNorm (ratioSq k) (ENNReal.ofReal (p / 2)) P).toReal := htri_toReal
      _ ≤ ∑ k : Fin n, A_p ^ (2 / p) * (32 * ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ hk_term k
      _ = A_p ^ (2 / p) * (32 * ∑ k : Fin n, ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ A_p ^ (2 / p) * (32 * S_inf) := by
          gcongr
          have hinj : Function.Injective (fun k : Fin n ↦ k.1 + 1) :=
            fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
          calc ∑ k : Fin n, ((k.1 : ℝ) + 1) ^ (-(3 / 2 : ℝ))
              = ∑ r ∈ Finset.univ.image (fun k : Fin n ↦ k.1 + 1), (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
                rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]; simp
            _ ≤ S_inf := hS_summ.sum_le_tsum _ fun r _ ↦ Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hfinal := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hsum_nn ω) _) _)
    hsum_bound hq_pos.le
  rw [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hsum_nn ω) _),
    one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hfinal
  rw [hsum_eq_lhs]; exact hfinal.trans (by linarith)

/-- **Spectral distortion moment bound (`\label{thm:rmt-microscopic-distortion}`(ii),
`\label{cor:distortion}`)**: for $p > 0$ and $B, C_0, C_{\mathrm{esy}}, c_1 > 0$, there exists
$C_p > 0$ (independent of $n$) such that for every $A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$)
satisfying `HasMicroESYCounting`,
$\mathbb{E}[(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p] \le C_p$. -/
theorem HasMicroESYCounting.integral_spectralDistortionNorm_inv_div_rpow_le
    {B p C₀ C_esy c₁ : ℝ} (hp : 0 < p) (hC₀ : 0 < C₀) (hC_esy : 0 < C_esy) (hc₁ : 0 < c₁) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      HasMicroESYCounting A P C₀ C_esy c₁ →
      ∫ ω, ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p ∂P ≤ C_p := by
  by_cases hp2 : 2 ≤ p
  · exact integral_spectralDistortionNorm_inv_div_rpow_le_of_two_le hp2 hC₀ hC_esy hc₁
  · push Not at hp2
    obtain ⟨C2, hC2_pos, hC2⟩ := integral_spectralDistortionNorm_inv_div_rpow_le_of_two_le
      (B := B) (p := 2) le_rfl hC₀ hC_esy hc₁
    refine ⟨C2 ^ (p / 2) + 1, by positivity, fun {Ω} _ {n} {A} {μ} {P} hA hμ hESY ↦ ?_⟩
    have : IsProbabilityMeasure P := hA.isProbabilityMeasure
    let X : Ω → ℝ := fun ω ↦
      (A ω)⁻¹.spectralDistortionNorm / ((A ω)⁻¹).toEuclideanLin.singularValues 0
    have hX_meas : Measurable X :=
      (Matrix.measurable_spectralDistortionNorm.comp (Matrix.measurable_inv.comp hA.measurable)).div
        ((Matrix.measurable_singularValues_apply 0).comp (Matrix.measurable_inv.comp hA.measurable))
    have hX_nn (ω : Ω) : 0 ≤ X ω :=
      div_nonneg (Matrix.spectralDistortionNorm_nonneg _) (LinearMap.singularValues_nonneg _ _)
    let Bd : ℝ := Real.sqrt (∑ k : Fin n, Real.log ((k.val + 2 : ℕ) : ℝ) ^ 2)
    have hX_le (ω : Ω) : X ω ≤ Bd := by
      dsimp only [X]
      by_cases h0 : ((A ω)⁻¹).toEuclideanLin.singularValues 0 = 0
      · rw [h0, div_zero]; exact Real.sqrt_nonneg _
      · have hpos0 : 0 < ((A ω)⁻¹).toEuclideanLin.singularValues 0 :=
          lt_of_le_of_ne (LinearMap.singularValues_nonneg _ _) (Ne.symm h0)
        refine (sq_le_sq₀ (div_nonneg (Matrix.spectralDistortionNorm_nonneg _) hpos0.le)
          (Real.sqrt_nonneg _)).mp ?_
        rw [div_pow, Matrix.sq_spectralDistortionNorm,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_div]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [div_le_iff₀ (sq_pos_of_pos hpos0)]
        have hsq : (((A ω)⁻¹).toEuclideanLin.singularValues k) ^ 2 ≤
            (((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ 2 :=
          pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
            (((A ω)⁻¹).toEuclideanLin.singularValues_antitone (Nat.zero_le _)) 2
        nlinarith [sq_nonneg (Real.log ((k.val + 2 : ℕ) : ℝ))]
    have hX_memp : MemLp X (ENNReal.ofReal p) P := MemLp.of_bound hX_meas.aestronglyMeasurable Bd
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hX_nn ω)]; exact hX_le ω)
    have hX_mem2 : MemLp X (ENNReal.ofReal 2) P := MemLp.of_bound hX_meas.aestronglyMeasurable Bd
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hX_nn ω)]; exact hX_le ω)
    have hexp_r : (eLpNorm X (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm X (ENNReal.ofReal 2) P).toReal :=
      (ENNReal.toReal_le_toReal hX_memp.eLpNorm_lt_top.ne hX_mem2.eLpNorm_lt_top.ne).mpr
        (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2.le))
    rw [toReal_eLpNorm_of_nonneg hX_nn hX_meas hp hX_memp,
      toReal_eLpNorm_of_nonneg hX_nn hX_meas zero_lt_two hX_mem2] at hexp_r
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _) _) hexp_r hp.le
    rw [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _),
      one_div_mul_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _),
      show (1 / 2 : ℝ) * p = p / 2 by ring] at hpow
    have hC2_bd : ∫ ω, X ω ^ (2 : ℝ) ∂P ≤ C2 := hC2 hA hμ hESY
    have hC2_rpow : (∫ ω, X ω ^ (2 : ℝ) ∂P) ^ (p / 2) ≤ C2 ^ (p / 2) :=
      Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _)
        hC2_bd (by positivity)
    exact (hpow.trans hC2_rpow).trans (by linarith)

end SpectralDistortionMoments

/-! ### `[Nontrivial]` Rademacher, Gaussian, and concrete matrix witnesses -/

section Witnesses

open MeasureTheory TauCeti.Probability

/-- Positive witness: `symmMatrixOfUpperTri` on the Rademacher product space (`n ≥ 1`) satisfies
the (under standard Lean axioms) microscopic ESY counting bound (`B = 1`). -/
theorem rademacher_symm_esy_counting_witness {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht_lo : (80 * 480000000 * (300000 * 4 * 16416 * (32 * (1 : ℝ) ^ 2) ^ 2)) *
      max 1 (Real.log n) / Real.sqrt n ≤ t)
    (ht_hi : t ≤ Real.sqrt n) :
    let P := Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ rademacherMeasure
    P.real {u | Real.pi⁻¹ <
        |(symmEigCount ((hasSymmEntryLaw_symmMatrixOfUpperTri_pi
          (n := n) rademacherMeasure).isSymm u) (-t) t : ℝ) /
          (Real.sqrt n * t) - 2 * Real.pi⁻¹|} ≤
      2 * Real.exp (-((2 * 480000000 * (300000 * 4 * 16416 * (32 * (1 : ℝ) ^ 2) ^ 2))⁻¹ *
        t * Real.sqrt n)) :=
  HasSymmEntryLaw.measureReal_esy_counting_gt_le hn
    (hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := n) rademacherMeasure)
    isSubgaussianUnitVar_rademacherMeasure ht_lo ht_hi

/-- Positive witness: `symmMatrixOfUpperTri` on the standard Gaussian product space (`n ≥ 1`)
satisfies the (under standard Lean axioms) microscopic ESY counting bound (`B = 2`). -/
theorem gaussian_symm_esy_counting_witness {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht_lo : (80 * 480000000 * (300000 * 4 * 16416 * (32 * (2 : ℝ) ^ 2) ^ 2)) *
      max 1 (Real.log n) / Real.sqrt n ≤ t)
    (ht_hi : t ≤ Real.sqrt n) :
    let P := Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ gaussianReal 0 1
    P.real {u | Real.pi⁻¹ <
        |(symmEigCount ((hasSymmEntryLaw_symmMatrixOfUpperTri_pi
          (n := n) (gaussianReal 0 1)).isSymm u) (-t) t : ℝ) /
          (Real.sqrt n * t) - 2 * Real.pi⁻¹|} ≤
      2 * Real.exp (-((2 * 480000000 * (300000 * 4 * 16416 * (32 * (2 : ℝ) ^ 2) ^ 2))⁻¹ *
        t * Real.sqrt n)) :=
  HasSymmEntryLaw.measureReal_esy_counting_gt_le hn
    (hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := n) (gaussianReal 0 1))
    isSubgaussianUnitVar_gaussianReal_zero_one ht_lo ht_hi

/-- Concrete `[Nontrivial]` spectral-distortion norm witness on `Matrix (Fin 2) (Fin 2) ℝ`:
`‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖_* = √((log 2)² + (log 3)²)`. -/
theorem spectralDistortionNorm_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).spectralDistortionNorm =
      Real.sqrt (Real.log 2 ^ 2 + Real.log 3 ^ 2) := by
  have hsv (i : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.singularValues i = 1 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (fun _ _ _ ↦ le_rfl) 1 1 (by simp [Matrix.diagonal_one]) i
  rw [Matrix.spectralDistortionNorm_def]
  simp only [hsv, one_pow, one_mul, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  norm_num

end Witnesses

end ProbabilityTheory
