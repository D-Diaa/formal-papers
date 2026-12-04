module

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Statistics.Asymptotic.MartingaleArgmin.Basic
public import PaperLib.Statistics.Asymptotic.MartingaleArgmin.Chaining

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MEstimator
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# $\sqrt{n}$-Tightness, Bahadur Representation, and Asymptotic Normality

This module combines the deterministic quadratic minimizer perturbation lemmas from
`PaperLib.Statistics.Asymptotic.MartingaleArgmin.Basic` with the Freedman dyadic chaining bounds
from `PaperLib.Statistics.Asymptotic.MartingaleArgmin.Chaining` to prove:

1. $\sqrt{n}$-tightness of adaptive nonlinear least-squares / quadratic martingale $M$-estimators
   via dyadic shell peeling (`uniformTight_sqrt_smul_sub_of_nls_martingale`).
2. Bahadur asymptotic linearity in probability (`tendsto_measureReal_bahadur_nls_martingale`).
3. Unwhitened and empirically whitened multivariate Gaussian asymptotic normality
   (`tendstoInDistribution_nls_martingale_multivariateGaussian`,
   `tendstoInDistribution_whitened_nls_martingale_multivariateGaussian`).
4. An active `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`
   (`exists_martingale_nls_asymptotic_normality_witness`).

## Main declarations

* `ProbabilityTheory.uniformTight_sqrt_smul_sub_of_nls_martingale`,
  `ProbabilityTheory.tendsto_measureReal_bahadur_nls_martingale`,
  `ProbabilityTheory.tendstoInDistribution_nls_martingale_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_whitened_nls_martingale_multivariateGaussian`,
  `ProbabilityTheory.exists_martingale_nls_asymptotic_normality_witness`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Matrix L1-Norm, Empirical Gram Control, and Shell Peeling -/

section NonlinearLeastSquaresAsymptotics

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private def matL1Norm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, |A i j|

private lemma continuous_matL1Norm {ι : Type*} [Fintype ι] :
    Continuous (matL1Norm (ι := ι)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (Continuous.matrix_elem continuous_id i j).abs

private lemma abs_inner_toEuclideanLin_le_matL1Norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    |⟪v, A.toEuclideanLin v⟫| ≤ matL1Norm A * ‖v‖ ^ 2 := by
  have hinner : ⟪v, A.toEuclideanLin v⟫ = ∑ i : ι, ∑ j : ι, A i j * v.ofLp j * v.ofLp i := by
    simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
  rw [hinner, matL1Norm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hi : |v.ofLp i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hj : |v.ofLp j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  rw [abs_mul, abs_mul, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hj hi (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

private lemma sum_Icc_inner_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℕ → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, ⟪f i, h⟫ ^ 2 = (n : ℝ) *
      ⟪h, ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
        Matrix.vecMulVec (f i).ofLp (f i).ofLp).toEuclideanLin h⟫ := by
  have hterm : ∀ v : EuclideanSpace ℝ ι,
      ⟪v, h⟫ ^ 2 = ⟪h, (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin h⟫ := fun v ↦ by
    have h1 : ⟪v, h⟫ = ∑ a : ι, h.ofLp a * v.ofLp a := by simp [PiLp.inner_apply]
    rw [h1, sq]
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum, RCLike.inner_apply,
      conj_trivial]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [hterm, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right,
    inner_sum, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]

private lemma sum_Icc_mul_inner_eq {ι : Type*} [Fintype ι] (e : ℕ → ℝ)
    (f : ℕ → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, e i * ⟪f i, h⟫ =
      Real.sqrt (n : ℝ) * ⟪(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i • f i, h⟫ := by
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]

private lemma tendsto_measureReal_condVarSum_gt_zero_of_ae
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {e : ℕ → Ω → ℝ} {σ : ℝ}
    (hAH : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω)
      atTop (𝓝 (σ ^ 2))) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (σ ^ 2 + 1) * (n : ℝ) < condVarSum ℱ P e n ω})
      atTop (𝓝 0) := by
  have havg_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * condVarSum ℱ P e n ω)
      atTop (𝓝 (σ ^ 2)) := by
    filter_upwards [hAH] with ω hω
    have hd : Tendsto (fun i : ℕ ↦
        if i = 0 then 0 else P[fun ω' ↦ (e i ω') ^ 2 | ℱ (i - 1)] ω - σ ^ 2) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have h0 := hω.sub (tendsto_const_nhds (x := σ ^ 2))
      rw [sub_self] at h0; exact h0.congr fun k ↦ by simp
    have hces := Real.tendsto_inv_mul_sum_Icc_mul_zero_of_tendsto_zero_of_bdd hd
      (z := fun _ ↦ (1 : ℝ)) ⟨1, fun _ ↦ by norm_num⟩
    have hadd := (tendsto_const_nhds (x := σ ^ 2)).add hces; rw [add_zero] at hadd
    refine hadd.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ i ∈ Finset.Icc 1 n,
        (if i = 0 then 0 else P[fun ω' ↦ (e i ω') ^ 2 | ℱ (i - 1)] ω - σ ^ 2) * (1 : ℝ) =
        condVarSum ℱ P e n ω - (n : ℝ) * σ ^ 2 := by
      simp [sum_Icc_one_eq_sum_range_succ, Finset.sum_sub_distrib, condVarSum_def]
    rw [hsum, mul_sub, inv_mul_cancel_left₀ hn_ne]; ring
  have hprob := tendsto_measureReal_dist_ge_of_tendsto_ae
    (X := fun n ω ↦ (n : ℝ)⁻¹ * condVarSum ℱ P e n ω)
    (fun n ↦ (Finset.aemeasurable_fun_sum _ fun _ _ ↦ integrable_condExp.aemeasurable).const_mul _)
    havg_ae zero_lt_one
  refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hprob
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine measureReal_mono fun ω hω ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : σ ^ 2 + 1 < (n : ℝ)⁻¹ * condVarSum ℱ P e n ω := (lt_inv_mul_iff₀ hn_pos).mpr (by
    linarith [show (σ ^ 2 + 1) * (n : ℝ) < condVarSum ℱ P e n ω from hω])
  rw [Set.mem_ofPred_eq, Real.dist_eq]
  linarith [le_abs_self ((n : ℝ)⁻¹ * condVarSum ℱ P e n ω - σ ^ 2)]

private lemma half_coerc_of_matL1Norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} {c : ℝ}
    (hcoerc : ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫)
    (hmat : matL1Norm (A - M) ≤ c / 2) (v : EuclideanSpace ℝ ι) :
    (c / 2) * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  have hdiff := abs_inner_toEuclideanLin_le_matL1Norm (A - M) v
  have hlin : ⟪v, (A - M).toEuclideanLin v⟫ =
      ⟪v, A.toEuclideanLin v⟫ - ⟪v, M.toEuclideanLin v⟫ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
  linarith [(abs_le.mp hdiff).1, hcoerc v, mul_le_mul_of_nonneg_right hmat (sq_nonneg ‖v‖)]

private lemma tendsto_measureReal_matL1Norm_gram_sub_zero
    {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {f_0 : ℕ → Ω → EuclideanSpace ℝ ι} {M_star : Matrix ι ι ℝ}
    (hf0_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (f_0 (k + 1)))
    (hGram : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc (1 : ℕ) n,
      Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) atTop (𝓝 M_star))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ dist (matL1Norm (((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc (1 : ℕ) n,
      Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) - M_star)) 0}) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω ↦ matL1Norm (((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc (1 : ℕ) n,
      Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) - M_star)) P := fun n ↦ by
    have hentry : ∀ a b : ι, StronglyMeasurable (fun ω ↦ (((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc (1 : ℕ) n,
        Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) - M_star) a b) := fun a b ↦ by
      have heq : (fun ω ↦ (((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc (1 : ℕ) n,
            Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) - M_star) a b) =
          fun ω ↦ (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
            (fun ω' ↦ (f_0 (k + 1) ω').ofLp a * (f_0 (k + 1) ω').ofLp b)) ω - M_star a b := by
        ext ω
        simp [sum_Icc_one_eq_sum_range_succ, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Finset.sum_apply]
      rw [heq]
      have hsum_sm : StronglyMeasurable (∑ k ∈ Finset.range n,
          fun ω : Ω ↦ (f_0 (k + 1) ω).ofLp a * (f_0 (k + 1) ω).ofLp b) :=
        Finset.stronglyMeasurable_sum (Finset.range n) fun k _ ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) a).continuous.comp_stronglyMeasurable
              ((hf0_meas k).mono (ℱ.le k))).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) b).continuous.comp_stronglyMeasurable
              ((hf0_meas k).mono (ℱ.le k)))
      exact (hsum_sm.const_mul _).sub stronglyMeasurable_const
    have hsm : StronglyMeasurable (fun ω ↦ matL1Norm (((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc (1 : ℕ) n,
        Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) - M_star)) := by
      have heq : (fun ω ↦ matL1Norm (((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc (1 : ℕ) n,
            Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) - M_star)) =
          ∑ a : ι, ∑ b : ι, fun ω ↦ |(((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc (1 : ℕ) n,
            Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) - M_star) a b| := by
        ext ω; simp [matL1Norm, Finset.sum_apply]
      rw [heq]
      exact Finset.stronglyMeasurable_sum _ fun a _ ↦ Finset.stronglyMeasurable_sum _ fun b _ ↦
        (continuous_abs : Continuous (abs : ℝ → ℝ)).comp_stronglyMeasurable (hentry a b)
    exact hsm.aemeasurable
  have hzero : matL1Norm (M_star - M_star) = 0 := by simp [matL1Norm]
  exact tendsto_measureReal_dist_ge_of_tendsto_ae hmeas
    (hGram.mono fun ω hω ↦ hzero ▸
      (continuous_matL1Norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hω)
    hδ

private lemma shell_peeling_contradiction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f_0 : ℕ → EuclideanSpace ℝ ι} {e : ℕ → ℝ} {g : ℕ → EuclideanSpace ℝ ι → ℝ}
    {M_star : Matrix ι ι ℝ} {n m m₀ : ℕ} (hn : 1 ≤ n) (hm_ge : m₀ ≤ m)
    {c C_ch u₀ B_W B_Z r ω_mod_r : ℝ} (hc_pos : 0 < c) (hu₀_nn : 0 ≤ u₀)
    (hr_pos : 0 < r) (hω_nn : 0 ≤ ω_mod_r)
    (hωr_sq : 4 * ω_mod_r ^ 2 ≤ c / 16) (hωr_lin : 8 * (C_ch + 1) * ω_mod_r ≤ c / 16)
    (hCch_nn : 0 ≤ C_ch)
    (hm₀ : (8 / c) * (4 * B_W + (c / 16) * u₀ + 1) < (m₀ : ℝ))
    (hg0 : ∀ k, g (k + 1) 0 = 0)
    (hg_lip : ∀ k, ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      |g (k + 1) h₁ - g (k + 1) h₂| ≤ ω_mod_r * ‖h₁ - h₂‖)
    {h : EuclideanSpace ℝ ι} (hh_ball : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r)
    (hm_lo : (2 : ℝ) ^ m < Real.sqrt (n : ℝ) * ‖h‖)
    (hm_hi : Real.sqrt (n : ℝ) * ‖h‖ ≤ (2 : ℝ) ^ (m + 1))
    (hcoerc : ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, M_star.toEuclideanLin v⟫)
    (hmat : matL1Norm (((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (f_0 i).ofLp (f_0 i).ofLp) - M_star) ≤ c / 2)
    (hW_ok : ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i • f_0 i‖ ≤ B_W)
    (hZ_ch : |B_Z| ≤ ω_mod_r * (2 : ℝ) ^ (m + 1) * C_ch * (1 + (u₀ + (m : ℝ) + 1)))
    (hZ_bias : |∑ i ∈ Finset.Icc 1 n, e i * g i h - B_Z| ≤ ω_mod_r * (2 : ℝ) ^ (m + 1))
    (hmin_le : ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i, h⟫ + g i h) ^ 2 -
      2 * ∑ i ∈ Finset.Icc 1 n, e i * (⟪f_0 i, h⟫ + g i h) ≤ 1) : False := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hZ_le : 2 * |∑ i ∈ Finset.Icc 1 n, e i * g i h| ≤
      (c / 16) * ((2 : ℝ) ^ m) ^ 2 + (c / 16) * u₀ * (2 : ℝ) ^ m := by
    have htri := abs_add_le B_Z (∑ i ∈ Finset.Icc 1 n, e i * g i h - B_Z)
    rw [add_sub_cancel] at htri
    have hm2 : (m : ℝ) + 2 ≤ 2 * (2 : ℝ) ^ m := by
      clear * -; induction m with
      | zero => norm_num
      | succ m ih =>
        push_cast; rw [pow_succ]
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
    have hfac : C_ch * (1 + (u₀ + (m : ℝ) + 1)) + 1 ≤
        (C_ch + 1) * (2 * (2 : ℝ) ^ m) + (C_ch + 1) * u₀ := by nlinarith
    have hstep : 2 * |∑ i ∈ Finset.Icc 1 n, e i * g i h| ≤
        8 * (C_ch + 1) * ω_mod_r * ((2 : ℝ) ^ m) ^ 2 +
          4 * (C_ch + 1) * ω_mod_r * u₀ * (2 : ℝ) ^ m := by
      have h1 : 2 * |∑ i ∈ Finset.Icc 1 n, e i * g i h| ≤
          2 * (ω_mod_r * (2 : ℝ) ^ (m + 1) * (C_ch * (1 + (u₀ + (m : ℝ) + 1)) + 1)) := by linarith
      have h2 : 2 * (ω_mod_r * (2 : ℝ) ^ (m + 1) * (C_ch * (1 + (u₀ + (m : ℝ) + 1)) + 1)) ≤
          2 * (ω_mod_r * (2 : ℝ) ^ (m + 1) *
            ((C_ch + 1) * (2 * (2 : ℝ) ^ m) + (C_ch + 1) * u₀)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfac (mul_nonneg hω_nn (by positivity))) (by norm_num)
      refine (h1.trans h2).trans_eq ?_; rw [pow_succ]; ring
    have h1 : 8 * (C_ch + 1) * ω_mod_r * ((2 : ℝ) ^ m) ^ 2 ≤ (c / 16) * ((2 : ℝ) ^ m) ^ 2 :=
      mul_le_mul_of_nonneg_right hωr_lin (sq_nonneg _)
    have h4 : 4 * (C_ch + 1) * ω_mod_r ≤ c / 16 := by
      linarith [mul_nonneg (by positivity : 0 ≤ C_ch + 1) hω_nn]
    have h2 : 4 * (C_ch + 1) * ω_mod_r * u₀ * (2 : ℝ) ^ m ≤ (c / 16) * u₀ * (2 : ℝ) ^ m :=
      calc 4 * (C_ch + 1) * ω_mod_r * u₀ * (2 : ℝ) ^ m
          = (4 * (C_ch + 1) * ω_mod_r) * (u₀ * (2 : ℝ) ^ m) := by ring
        _ ≤ (c / 16) * (u₀ * (2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right h4 (mul_nonneg hu₀_nn (by positivity))
        _ = (c / 16) * u₀ * (2 : ℝ) ^ m := by ring
    linarith
  have hquad_lb : (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ ^ 2 -
      ∑ i ∈ Finset.Icc 1 n, g i h ^ 2 ≤ ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i, h⟫ + g i h) ^ 2 := by
    have hsq : ∀ a b : ℝ, (1 / 2 : ℝ) * a ^ 2 - b ^ 2 ≤ (a + b) ^ 2 := fun a b ↦ by
      clear * -; nlinarith [sq_nonneg (a + 2 * b)]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ ↦ hsq _ _
  have hG_coerc : (c / 2) * ‖h‖ ^ 2 ≤ ⟪h, (((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (f_0 i).ofLp (f_0 i).ofLp)).toEuclideanLin h⟫ :=
    half_coerc_of_matL1Norm_le hcoerc hmat h
  have hterm1 : (c / 4) * ((2 : ℝ) ^ m) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ ^ 2 := by
    rw [sum_Icc_inner_sq_eq f_0 h hn]
    have hsq_lo : ((2 : ℝ) ^ m) ^ 2 ≤ (n : ℝ) * ‖h‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hm_lo.le 2
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
    calc (c / 4) * ((2 : ℝ) ^ m) ^ 2 ≤ (c / 4) * ((n : ℝ) * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_lo (by positivity)
      _ = (1 / 2 : ℝ) * ((n : ℝ) * ((c / 2) * ‖h‖ ^ 2)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) * _) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hG_coerc (Nat.cast_nonneg n)) (by norm_num)
  have hg_sq : ∑ i ∈ Finset.Icc 1 n, g i h ^ 2 ≤ (c / 16) * ((2 : ℝ) ^ m) ^ 2 := by
    have hgi : ∀ i ∈ Finset.Icc 1 n, g i h ^ 2 ≤ ω_mod_r ^ 2 * ‖h‖ ^ 2 := fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have h1 := hg_lip k h hh_ball 0 (by simp [Metric.mem_closedBall, hr_pos.le])
      rw [hg0 k, sub_zero, sub_zero] at h1
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsum : ∑ i ∈ Finset.Icc 1 n, g i h ^ 2 ≤ (n : ℝ) * (ω_mod_r ^ 2 * ‖h‖ ^ 2) :=
      (Finset.sum_le_sum (g := fun _ ↦ ω_mod_r ^ 2 * ‖h‖ ^ 2) hgi).trans_eq
        (by simp [Nat.card_Icc, nsmul_eq_mul])
    have hnh2 : (n : ℝ) * ‖h‖ ^ 2 ≤ 4 * ((2 : ℝ) ^ m) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hm_hi 2
      have h2sq : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * ((2 : ℝ) ^ m) ^ 2 := by rw [pow_succ]; ring
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), h2sq] at h1; exact h1
    nlinarith [mul_nonneg (sq_nonneg ω_mod_r) (show 0 ≤ ((2 : ℝ) ^ m) ^ 2 by positivity)]
  have hW_lin : 2 * |∑ i ∈ Finset.Icc 1 n, e i * ⟪f_0 i, h⟫| ≤ 4 * B_W * (2 : ℝ) ^ m := by
    rw [sum_Icc_mul_inner_eq e f_0 h hn, abs_mul, abs_of_pos hsqrt_pos]
    have hBW_nn : 0 ≤ B_W := (norm_nonneg _).trans hW_ok
    have hcs : |⟪(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i • f_0 i, h⟫| ≤ B_W * ‖h‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hW_ok (norm_nonneg h))
    have hprod : Real.sqrt (n : ℝ) * ‖h‖ ≤ 2 * (2 : ℝ) ^ m := by
      rw [pow_succ'] at hm_hi; exact hm_hi
    calc 2 * (Real.sqrt (n : ℝ) *
            |⟪(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i • f_0 i, h⟫|)
        ≤ 2 * (Real.sqrt (n : ℝ) * (B_W * ‖h‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hsqrt_pos.le) (by norm_num)
      _ = 2 * B_W * (Real.sqrt (n : ℝ) * ‖h‖) := by ring
      _ ≤ 2 * B_W * (2 * (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * B_W * (2 : ℝ) ^ m := by ring
  have hsplit_e : ∑ i ∈ Finset.Icc 1 n, e i * (⟪f_0 i, h⟫ + g i h) =
      ∑ i ∈ Finset.Icc 1 n, e i * ⟪f_0 i, h⟫ + ∑ i ∈ Finset.Icc 1 n, e i * g i h := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpow_ge : (2 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge
  have h2m0_ge : (m₀ : ℝ) ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := m₀)).le
  have hbig_m : 4 * B_W + (c / 16) * u₀ + 1 < (c / 8) * (2 : ℝ) ^ m := by
    have hmul := mul_lt_mul_of_pos_left hm₀ (by positivity : 0 < c / 8)
    have hleft : (c / 8) * ((8 / c) * (4 * B_W + (c / 16) * u₀ + 1)) =
        4 * B_W + (c / 16) * u₀ + 1 := by field_simp [hc_pos.ne']
    rw [hleft] at hmul
    nlinarith
  have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith [le_abs_self (∑ i ∈ Finset.Icc 1 n, e i * ⟪f_0 i, h⟫),
    le_abs_self (∑ i ∈ Finset.Icc 1 n, e i * g i h)]

/-- **$\sqrt{n}$-tightness of adaptive quadratic martingale $M$-estimators via dyadic shell
peeling**: under first-order linear-plus-vanishing-Lipschitz decomposition
`⟪f_0 i ω, h⟫ + g i ω h` with zero second-derivative assumptions, consistency in probability,
asymptotic homoscedasticity, conditional Lindeberg, and empirical Gram convergence to a
positive-definite limit `M_star`, the rescaled estimation error `√n • (θ_hat n ω - θ_bar)` is
uniformly tight. -/
theorem uniformTight_sqrt_smul_sub_of_nls_martingale
    {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {f_0 : ℕ → Ω → EuclideanSpace ℝ ι}
    (hf0_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (f_0 (k + 1)))
    (hf0_bdd : ∃ B : ℝ, ∀ k : ℕ, ∀ ω : Ω, ‖f_0 (k + 1) ω‖ ≤ B)
    {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P) (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    {σ : ℝ}
    (hAH : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω) atTop (𝓝 (σ ^ 2)))
    {M_star : Matrix ι ι ℝ} (hM : M_star.PosDef)
    (hGram : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) atTop (𝓝 M_star))
    {g : ℕ → Ω → EuclideanSpace ℝ ι → ℝ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hg0 : ∀ k ω, g (k + 1) ω 0 = 0)
    (hg_meas : ∀ k, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀,
      StronglyMeasurable[ℱ k] (fun ω ↦ g (k + 1) ω h))
    {ω_mod : ℝ → ℝ} (hω_nn : ∀ r, 0 ≤ ω_mod r) (hω_lim : Tendsto ω_mod (𝓝[>] 0) (𝓝 0))
    (hg_lip : ∀ r ∈ Set.Ioc 0 ρ₀, ∀ k ω,
      ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      |g (k + 1) ω h₁ - g (k + 1) ω h₂| ≤ ω_mod r * ‖h₁ - h₂‖)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} {θ_bar : EuclideanSpace ℝ ι} {δ_opt : ℕ → Ω → ℝ}
    (hcons : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P.real {ω | r < ‖θ_hat n ω - θ_bar‖}) atTop (𝓝 0))
    (hδ_opt : Tendsto (fun n ↦ P.real {ω | 1 < δ_opt n ω}) atTop (𝓝 0))
    (hmin0 : ∀ n ω, θ_hat n ω ∈ Metric.closedBall θ_bar ρ₀ →
      ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ^ 2 -
        2 * ∑ i ∈ Finset.Icc 1 n,
          e i ω * (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ≤ δ_opt n ω) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, P.real {ω | K < ‖Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar)‖} < η := by
  classical
  intro η hη; have hη8 : 0 < η / 8 := by positivity
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_mul_sq_le_inner_toEuclideanLin hM
  let C_V : ℝ := σ ^ 2 + 1; have hCV : 0 < C_V := by dsimp only [C_V]; positivity
  let C_ch : ℝ := chainConst (Fintype.card ι) C_V
  have hCch : 0 < C_ch := chainConst_pos (Fintype.card ι) hCV
  let W_n : ℕ → Ω → EuclideanSpace ℝ ι :=
    fun n ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • f_0 i ω
  have hW_clt : TendstoInDistribution W_n atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) (multivariateGaussian 0 (σ ^ 2 • M_star)) :=
    tendstoInDistribution_inv_sqrt_smul_sum_Icc_multivariateGaussian hf0_meas hf0_bdd he_meas
      he_L2 he_cond hL hAH hM.posSemidef hGram HasLaw.id
  obtain ⟨B_W, hBW_pos, hBW_ev⟩ := hW_clt.exists_eventually_measureReal_norm_ge_lt hη8
  let u₀ : ℝ := max 0 (Real.log (16 / η) + 1)
  have hu₀_nn : 0 ≤ u₀ := le_max_left _ _
  have hu₀_exp : 2 * Real.exp (-u₀) < η / 8 := by
    have h1 := Real.exp_lt_exp.mpr (show -u₀ < -Real.log (16 / η) by
      linarith [le_max_right (0 : ℝ) (Real.log (16 / η) + 1)])
    rw [Real.exp_neg (Real.log (16 / η)), Real.exp_log (by positivity : 0 < 16 / η)] at h1
    linarith [show 2 * (16 / η)⁻¹ = η / 8 by field_simp [hη.ne']; ring]
  let α_r : ℝ := min (Real.sqrt (c / 64)) (c / (128 * (C_ch + 1)))
  have hα_pos : 0 < α_r := lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hr_ex : ∃ r ∈ Set.Ioc 0 ρ₀, ω_mod r < α_r := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω_lim α_r hα_pos
    refine ⟨min ρ₀ (δ / 2), ⟨lt_min hρ₀ (half_pos hδ_pos), min_le_left _ _⟩, ?_⟩
    have hr_pos : 0 < min ρ₀ (δ / 2) := lt_min hρ₀ (half_pos hδ_pos)
    have hlt := hδ hr_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nn _)] using hlt
  obtain ⟨r, ⟨hr_pos, hr_le⟩, hωr_lt⟩ := hr_ex
  have hωr_sq : 4 * ω_mod r ^ 2 ≤ c / 16 := by
    have h2 := pow_le_pow_left₀ (hω_nn r) (hωr_lt.le.trans (min_le_left _ _)) 2
    rw [Real.sq_sqrt (by positivity)] at h2; linarith
  have hωr_lin : 8 * (C_ch + 1) * ω_mod r ≤ c / 16 := by
    have h2 := mul_le_mul_of_nonneg_left (hωr_lt.le.trans (min_le_right _ _))
      (by positivity : 0 ≤ 8 * (C_ch + 1))
    have h3 : 8 * (C_ch + 1) * (c / (128 * (C_ch + 1))) = c / 16 := by
      have : C_ch + 1 ≠ 0 := by positivity
      field_simp [this]; ring
    linarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((8 / c) * (4 * B_W + (c / 16) * u₀ + 1))
  refine ⟨(2 : ℝ) ^ m₀, by positivity, ?_⟩
  let G_n : ℕ → Ω → Matrix ι ι ℝ := fun n ω ↦
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp
  have hG_prob := tendsto_measureReal_matL1Norm_gram_sub_zero hf0_meas hGram (half_pos hc_pos)
  have hV_prob := tendsto_measureReal_condVarSum_gt_zero_of_ae hAH
  have htr_prob := tendsto_measureReal_exists_abs_gt_sqrt_of_condLindeberg he_meas he_L2 hL
  have hL_prob := tendsto_measureReal_lindebergSum_gt_zero hL zero_lt_one
  filter_upwards [eventually_ge_atTop 1, (hcons (r / 2) (half_pos hr_pos)).eventually
    (gt_mem_nhds hη8), hG_prob.eventually (gt_mem_nhds hη8), hBW_ev,
    hδ_opt.eventually (gt_mem_nhds hη8), hV_prob.eventually (gt_mem_nhds hη8),
    htr_prob.eventually (gt_mem_nhds hη8), hL_prob.eventually (gt_mem_nhds hη8)] with
      n hn hcons_lt hG_lt hW_lt hδ_lt hV_lt htr_lt hLn_lt
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let R_m : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (m + 1) / Real.sqrt (n : ℝ)
  let B_shell : ℕ → Set Ω := fun m ↦
    if R_m m ≤ r then
      {ω | ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (R_m m),
        ω_mod r * R_m m * Real.sqrt (n : ℝ) * C_ch * (1 + (u₀ + (m : ℝ) + 1)) <
          |∑ k ∈ Finset.range n, g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω|} ∩
        {ω | condVarSum ℱ P e n ω ≤ C_V * (n : ℝ)}
    else ∅
  have hshell_le : P.real (⋃ m : ℕ, B_shell m) < η / 8 := by
    have hm_le : ∀ m : ℕ, P (B_shell m) ≤
        ENNReal.ofReal (2 * Real.exp (-u₀) * Real.exp (-((m : ℝ) + 1))) := fun m ↦ by
      dsimp only [B_shell]; split_ifs with hRm
      · rw [← ofReal_measureReal (h := measure_ne_top P _)]; refine ENNReal.ofReal_le_ofReal ?_
        have hch := freedman_chaining_truncated_ball_sup he_meas he_L2 hn
          (div_pos (by positivity) hsqrt_pos : 0 < R_m m) (hω_nn r) hCV
          (by positivity : 0 ≤ u₀ + (m : ℝ) + 1) hg0
          (fun k h hh ↦ hg_meas k h (Metric.closedBall_subset_closedBall (hRm.trans hr_le) hh))
          (fun k ω h₁ hh₁ h₂ hh₂ ↦ hg_lip r ⟨hr_pos, hr_le⟩ k ω h₁
            (Metric.closedBall_subset_closedBall hRm hh₁) h₂
            (Metric.closedBall_subset_closedBall hRm hh₂))
        refine hch.trans_eq ?_; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [measure_empty]; exact bot_le
    have hrew : (fun m : ℕ ↦ Real.exp (-((m : ℝ) + 1))) =
        fun m ↦ Real.exp (-1) * Real.exp (-1) ^ m :=
      funext fun m ↦ by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hr : Real.exp (-1) < (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg]; exact inv_strictAnti₀ (by norm_num)
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have hr1 : Real.exp (-1) < 1 := hr.trans (by norm_num)
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) <| (measure_iUnion_le _).trans <|
      (tsum_le_tsum hm_le).trans ?_).trans_lt hu₀_exp
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((hrew ▸ (summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left _).mul_left _)]
    refine ENNReal.ofReal_le_ofReal (by
      rw [tsum_mul_left]; refine mul_le_of_le_one_right (by positivity) ?_
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr1,
        ← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
  have hbias_all : ∀ᵐ ω ∂P, ∀ m : ℕ, R_m m ≤ r →
      (∀ i ∈ Finset.Icc 1 n, |e i ω| ≤ Real.sqrt (n : ℝ)) →
      ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (R_m m),
        |∑ i ∈ Finset.Icc 1 n, e i ω * g i ω h -
          ∑ k ∈ Finset.range n, g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω| ≤
          ω_mod r * R_m m * Real.sqrt (n : ℝ) * lindebergSum ℱ P e n ω := ae_all_iff.mpr fun m ↦ by
    by_cases hRm : R_m m ≤ r
    · exact (ae_abs_Z_sub_Z_bar_le he_meas he_L2 he_cond hn (div_pos (by positivity) hsqrt_pos)
        (hω_nn r) hg0 (fun k ω h₁ hh₁ h₂ hh₂ ↦ hg_lip r ⟨hr_pos, hr_le⟩ k ω h₁
          (Metric.closedBall_subset_closedBall hRm hh₁) h₂
          (Metric.closedBall_subset_closedBall hRm hh₂))).mono fun _ hω _ ↦ hω
    · exact ae_of_all _ fun _ h ↦ absurd h hRm
  have hae_sub : ({ω | (2 : ℝ) ^ m₀ < ‖Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar)‖} : Set Ω) ≤ᵐ[P]
      (({ω | r / 2 < ‖θ_hat n ω - θ_bar‖} ∪ {ω | c / 2 ≤ dist (matL1Norm (G_n n ω - M_star)) 0}) ∪
        ({ω | B_W ≤ ‖W_n n ω‖} ∪ {ω | 1 < δ_opt n ω})) ∪
      (({ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω} ∪
          {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|}) ∪
        ({ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0} ∪ ⋃ m : ℕ, B_shell m)) := by
    filter_upwards [hbias_all] with ω hbias hbig
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]
    by_contra! hgood
    obtain ⟨⟨⟨hhr, hG_ok⟩, ⟨hW_ok, hδ_ok⟩⟩, ⟨⟨hV_ok, htr_ok⟩, ⟨hL_ok, hsh_ok⟩⟩⟩ := hgood
    let h : EuclideanSpace ℝ ι := θ_hat n ω - θ_bar
    have hnorm_s : ‖Real.sqrt (n : ℝ) • h‖ = Real.sqrt (n : ℝ) * ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
    obtain ⟨N, hN⟩ := exists_nat_gt ‖Real.sqrt (n : ℝ) • h‖
    have hex_pow : ∃ k : ℕ, ‖Real.sqrt (n : ℝ) • h‖ ≤ (2 : ℝ) ^ k :=
      ⟨N, hN.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)⟩
    let k0 : ℕ := Nat.find hex_pow
    have hk0_spec : ‖Real.sqrt (n : ℝ) • h‖ ≤ (2 : ℝ) ^ k0 := Nat.find_spec hex_pow
    have hk0_gt : m₀ < k0 := by
      by_contra hle; push Not at hle
      have hpow_le : (2 : ℝ) ^ k0 ≤ (2 : ℝ) ^ m₀ := pow_le_pow_right₀ (by norm_num) hle; linarith
    let m : ℕ := k0 - 1; have hm_ge : m₀ ≤ m := by omega
    have hm_succ : m + 1 = k0 := by omega
    have hm_lo : (2 : ℝ) ^ m < ‖Real.sqrt (n : ℝ) • h‖ :=
      lt_of_not_ge (Nat.find_min hex_pow (by omega))
    have hm_hi : ‖Real.sqrt (n : ℝ) • h‖ ≤ (2 : ℝ) ^ (m + 1) := hm_succ ▸ hk0_spec
    have hRm_le : R_m m ≤ r := by
      dsimp only [R_m]; rw [div_le_iff₀ hsqrt_pos, pow_succ]
      have : (2 : ℝ) ^ m < Real.sqrt (n : ℝ) * ‖h‖ := hnorm_s ▸ hm_lo; nlinarith
    have hh_ball_Rm : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (R_m m) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [R_m]; rw [le_div_iff₀ hsqrt_pos, mul_comm]; exact hnorm_s ▸ hm_hi
    have hRm_sqrt : R_m m * Real.sqrt (n : ℝ) = (2 : ℝ) ^ (m + 1) := by
      dsimp only [R_m]; field_simp [hsqrt_pos.ne']
    have hZ_ch : |∑ k ∈ Finset.range n, g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω| ≤
        ω_mod r * (2 : ℝ) ^ (m + 1) * C_ch * (1 + (u₀ + (m : ℝ) + 1)) := by
      have hnot := hsh_ok m; dsimp only [B_shell] at hnot; rw [ite_eq_left hRm_le] at hnot
      rw [← hRm_sqrt, ← mul_assoc (ω_mod r)]
      exact not_lt.mp fun hgt ↦ hnot ⟨⟨h, hh_ball_Rm, hgt⟩, hV_ok⟩
    have hZ_bias : |∑ i ∈ Finset.Icc 1 n, e i ω * g i ω h -
        ∑ k ∈ Finset.range n, g (k + 1) ω h * centeredTruncDiff ℱ P e n k ω| ≤
        ω_mod r * (2 : ℝ) ^ (m + 1) := by
      have h1 := hbias m hRm_le htr_ok h hh_ball_Rm
      have hLn_le : lindebergSum ℱ P e n ω ≤ 1 := by
        rw [Real.dist_eq, sub_zero] at hL_ok; exact (le_abs_self _).trans hL_ok.le
      rw [mul_assoc (ω_mod r), hRm_sqrt] at h1
      exact h1.trans (mul_le_of_le_one_right (mul_nonneg (hω_nn r) (by positivity)) hLn_le)
    have hθ_ball : θ_hat n ω ∈ Metric.closedBall θ_bar ρ₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    exact shell_peeling_contradiction hn hm_ge hc_pos hu₀_nn hr_pos (hω_nn r) hωr_sq hωr_lin
      hCch.le hm₀ (fun k ↦ hg0 k ω)
      (fun k h₁ hh₁ h₂ hh₂ ↦ hg_lip r ⟨hr_pos, hr_le⟩ k ω h₁ hh₁ h₂ hh₂)
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith) (hnorm_s ▸ hm_lo) (hnorm_s ▸ hm_hi)
      hcoerc (by rw [Real.dist_eq, sub_zero] at hG_ok; exact (le_abs_self _).trans hG_ok.le)
      hW_ok.le hZ_ch hZ_bias ((hmin0 n ω hθ_ball).trans hδ_ok)
  have h1 : P.real {ω | r / 2 < ‖θ_hat n ω - θ_bar‖} < η / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hcons_lt
  have h2 : P.real {ω | c / 2 ≤ dist (matL1Norm (G_n n ω - M_star)) 0} < η / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hG_lt
  have h4 : P.real {ω | 1 < δ_opt n ω} < η / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hδ_lt
  have h5 : P.real {ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω} < η / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hV_lt
  have h6 : P.real {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|} < η / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using htr_lt
  have h7 : P.real {ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0} < η / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hLn_lt
  have hmono : P.real {ω | (2 : ℝ) ^ m₀ < ‖Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar)‖} ≤
      P.real (({ω | r / 2 < ‖θ_hat n ω - θ_bar‖} ∪
          {ω | c / 2 ≤ dist (matL1Norm (G_n n ω - M_star)) 0}) ∪
        ({ω | B_W ≤ ‖W_n n ω‖} ∪ {ω | 1 < δ_opt n ω}) ∪
        (({ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω} ∪
          {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|}) ∪
        ({ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0} ∪ ⋃ m : ℕ, B_shell m))) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
  have hunion : P.real (({ω | r / 2 < ‖θ_hat n ω - θ_bar‖} ∪
        {ω | c / 2 ≤ dist (matL1Norm (G_n n ω - M_star)) 0}) ∪
      ({ω | B_W ≤ ‖W_n n ω‖} ∪ {ω | 1 < δ_opt n ω}) ∪
      (({ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω} ∪
        {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|}) ∪
      ({ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0} ∪ ⋃ m : ℕ, B_shell m))) ≤
      P.real {ω | r / 2 < ‖θ_hat n ω - θ_bar‖} +
        P.real {ω | c / 2 ≤ dist (matL1Norm (G_n n ω - M_star)) 0} +
        P.real {ω | B_W ≤ ‖W_n n ω‖} + P.real {ω | 1 < δ_opt n ω} +
        P.real {ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω} +
        P.real {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|} +
        P.real {ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0} + P.real (⋃ m : ℕ, B_shell m) := by
    have huL := (measureReal_union_le (μ := P)
      ({ω | r / 2 < ‖θ_hat n ω - θ_bar‖} ∪ {ω | c / 2 ≤ dist (matL1Norm (G_n n ω - M_star)) 0})
      ({ω | B_W ≤ ‖W_n n ω‖} ∪ {ω | 1 < δ_opt n ω})).trans <|
      add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    have huR := (measureReal_union_le (μ := P)
      ({ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω} ∪
        {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|})
      ({ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0} ∪ ⋃ m : ℕ, B_shell m)).trans <|
      add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    have huAll := (measureReal_union_le (μ := P)
      (({ω | r / 2 < ‖θ_hat n ω - θ_bar‖} ∪ {ω | c / 2 ≤ dist (matL1Norm (G_n n ω - M_star)) 0}) ∪
        ({ω | B_W ≤ ‖W_n n ω‖} ∪ {ω | 1 < δ_opt n ω}))
      (({ω | C_V * (n : ℝ) < condVarSum ℱ P e n ω} ∪
        {ω | ∃ i ∈ Finset.Icc 1 n, Real.sqrt (n : ℝ) < |e i ω|}) ∪
        ({ω | 1 ≤ dist (lindebergSum ℱ P e n ω) 0} ∪ ⋃ m : ℕ, B_shell m))).trans
      (add_le_add huL huR)
    linarith
  linarith

private lemma local_quad_approx_on_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f_0 : ℕ → EuclideanSpace ℝ ι} {e : ℕ → ℝ} {g : ℕ → EuclideanSpace ℝ ι → ℝ}
    {M_star : Matrix ι ι ℝ} {n : ℕ} (hn : 1 ≤ n)
    {K B0 η_q ω_mod_Rn : ℝ} (hK_pos : 0 < K) (hB0_nn : 0 ≤ B0) (hηq_nn : 0 ≤ η_q)
    (hω_nn : 0 ≤ ω_mod_Rn)
    (hB0 : ∀ k, ‖f_0 (k + 1)‖ ≤ B0) (hg0 : ∀ k, g (k + 1) 0 = 0)
    (hg_lip : ∀ k, ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (K / Real.sqrt (n : ℝ)),
      ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (K / Real.sqrt (n : ℝ)),
      |g (k + 1) h₁ - g (k + 1) h₂| ≤ ω_mod_Rn * ‖h₁ - h₂‖)
    (hmat : matL1Norm (((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (f_0 i).ofLp (f_0 i).ofLp) - M_star) ≤ η_q / (4 * K ^ 2))
    (hω_lin : ω_mod_Rn ≤ η_q / (8 * (B0 + 1) * K ^ 2))
    (hω_sq : ω_mod_Rn ^ 2 ≤ η_q / (4 * K ^ 2))
    (hZ_ok : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) K,
      |∑ i ∈ Finset.Icc 1 n, e i * g i ((Real.sqrt (n : ℝ))⁻¹ • u)| ≤ η_q / 8)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) K) :
    |(∑ i ∈ Finset.Icc 1 n,
        (⟪f_0 i, (Real.sqrt (n : ℝ))⁻¹ • u⟫ + g i ((Real.sqrt (n : ℝ))⁻¹ • u)) ^ 2 -
        2 * ∑ i ∈ Finset.Icc 1 n,
          e i * (⟪f_0 i, (Real.sqrt (n : ℝ))⁻¹ • u⟫ + g i ((Real.sqrt (n : ℝ))⁻¹ • u))) -
      (⟪u, M_star.toEuclideanLin u⟫ -
        2 * ⟪(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i • f_0 i, u⟫)| ≤ η_q := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let R_n : ℝ := K / Real.sqrt (n : ℝ); have hRn_pos : 0 < R_n := div_pos hK_pos hsqrt_pos
  let h : EuclideanSpace ℝ ι := (Real.sqrt (n : ℝ))⁻¹ • u
  let W : EuclideanSpace ℝ ι := (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i • f_0 i
  let G : Matrix ι ι ℝ :=
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (f_0 i).ofLp (f_0 i).ofLp
  have hu_le : ‖u‖ ≤ K := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hh_ball : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R_n := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      show R_n = (Real.sqrt (n : ℝ))⁻¹ * K by dsimp only [R_n]; rw [div_eq_inv_mul]]
    exact mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hsqrt_pos.le)
  have hh_norm : ‖h‖ ≤ R_n := by simpa [Metric.mem_closedBall, dist_zero_right] using hh_ball
  have hG_scale : (n : ℝ) * ⟪h, G.toEuclideanLin h⟫ = ⟪u, G.toEuclideanLin u⟫ := by
    dsimp only [h]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_assoc]
    have hs2 : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = 1 := by
      rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    rw [hs2, one_mul]
  have hW_scale : Real.sqrt (n : ℝ) * ⟪W, h⟫ = ⟪W, u⟫ := by
    dsimp only [h]; rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  have hexp : (∑ i ∈ Finset.Icc 1 n, (⟪f_0 i, h⟫ + g i h) ^ 2 -
        2 * ∑ i ∈ Finset.Icc 1 n, e i * (⟪f_0 i, h⟫ + g i h)) -
      (⟪u, M_star.toEuclideanLin u⟫ - 2 * ⟪W, u⟫) =
      ⟪u, (G - M_star).toEuclideanLin u⟫ + 2 * ∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ * g i h +
        ∑ i ∈ Finset.Icc 1 n, g i h ^ 2 - 2 * ∑ i ∈ Finset.Icc 1 n, e i * g i h := by
    have hs1 : ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i, h⟫ + g i h) ^ 2 =
        ∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ ^ 2 +
        2 * ∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ * g i h + ∑ i ∈ Finset.Icc 1 n, g i h ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hs2 : ∑ i ∈ Finset.Icc 1 n, e i * (⟪f_0 i, h⟫ + g i h) =
        ∑ i ∈ Finset.Icc 1 n, e i * ⟪f_0 i, h⟫ + ∑ i ∈ Finset.Icc 1 n, e i * g i h := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs1, hs2, sum_Icc_inner_sq_eq f_0 h hn, hG_scale,
      sum_Icc_mul_inner_eq e f_0 h hn, hW_scale, map_sub, LinearMap.sub_apply, inner_sub_right]
    ring
  have hg_bd : ∀ i ∈ Finset.Icc 1 n, |g i h| ≤ ω_mod_Rn * R_n := fun i hi ↦ by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have h1 := hg_lip k h hh_ball 0
      (by simp only [Metric.mem_closedBall, dist_self]; exact hRn_pos.le)
    rw [hg0 k, sub_zero, sub_zero] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hh_norm hω_nn)
  have hR2 : (n : ℝ) * R_n ^ 2 = K ^ 2 := by
    dsimp only [R_n]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hT1 : |⟪u, (G - M_star).toEuclideanLin u⟫| ≤ η_q / 4 :=
    ((abs_inner_toEuclideanLin_le_matL1Norm (G - M_star) u).trans (mul_le_mul hmat
      (pow_le_pow_left₀ (norm_nonneg u) hu_le 2) (sq_nonneg ‖u‖) (by positivity))).trans_eq
      (by field_simp [hK_pos.ne'])
  have hT2 : |2 * ∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ * g i h| ≤ η_q / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : |∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ * g i h| ≤
        (n : ℝ) * (B0 * R_n * (ω_mod_Rn * R_n)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ B0 * R_n * (ω_mod_Rn * R_n)) fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          rw [abs_mul]
          exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hB0 k) hh_norm (norm_nonneg h) hB0_nn)) (hg_bd _ hi)
            (abs_nonneg _) (mul_nonneg hB0_nn hRn_pos.le)).trans_eq
          (by simp [Nat.card_Icc, nsmul_eq_mul])
    have hB1 : 0 < B0 + 1 := by linarith
    calc 2 * |∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ * g i h|
        ≤ 2 * ((n : ℝ) * (B0 * R_n * (ω_mod_Rn * R_n))) := by linarith
      _ = 2 * B0 * K ^ 2 * ω_mod_Rn := by rw [← hR2]; ring
      _ ≤ 2 * (B0 + 1) * K ^ 2 * ω_mod_Rn := by
          have hnn : 0 ≤ K ^ 2 * ω_mod_Rn := mul_nonneg (sq_nonneg K) hω_nn; linarith
      _ ≤ 2 * (B0 + 1) * K ^ 2 * (η_q / (8 * (B0 + 1) * K ^ 2)) :=
          mul_le_mul_of_nonneg_left hω_lin (by positivity)
      _ = η_q / 4 := by field_simp [hB1.ne', hK_pos.ne']; ring
  have hT3 : |∑ i ∈ Finset.Icc 1 n, g i h ^ 2| ≤ η_q / 4 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum : ∑ i ∈ Finset.Icc 1 n, g i h ^ 2 ≤ (n : ℝ) * (ω_mod_Rn * R_n) ^ 2 :=
      (Finset.sum_le_sum (g := fun _ ↦ (ω_mod_Rn * R_n) ^ 2) fun i hi ↦ by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg_bd i hi) 2).trans_eq
        (by simp [Nat.card_Icc, nsmul_eq_mul])
    have hrew : (n : ℝ) * (ω_mod_Rn * R_n) ^ 2 = K ^ 2 * ω_mod_Rn ^ 2 := by
      rw [mul_pow, ← hR2]; ring
    exact hsum.trans (hrew.symm ▸ (mul_le_mul_of_nonneg_left hω_sq (sq_nonneg K)).trans_eq
      (by field_simp [hK_pos.ne']))
  have hT4 : |2 * ∑ i ∈ Finset.Icc 1 n, e i * g i h| ≤ η_q / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hZ_ok u hu]
  rw [hexp]; linarith [abs_sub (⟪u, (G - M_star).toEuclideanLin u⟫ +
      2 * ∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ * g i h + ∑ i ∈ Finset.Icc 1 n, g i h ^ 2)
      (2 * ∑ i ∈ Finset.Icc 1 n, e i * g i h),
    abs_add_le (⟪u, (G - M_star).toEuclideanLin u⟫ +
      2 * ∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ * g i h) (∑ i ∈ Finset.Icc 1 n, g i h ^ 2),
    abs_add_le ⟪u, (G - M_star).toEuclideanLin u⟫ (2 * ∑ i ∈ Finset.Icc 1 n, ⟪f_0 i, h⟫ * g i h)]

/-- **Bahadur asymptotic linear representation in probability (zero second derivatives)**:
under the hypotheses of `uniformTight_sqrt_smul_sub_of_nls_martingale` with local approximate
minimization on `closedBall 0 ρ₀` (`δ_opt n → 0` in probability),
`√n • (θ_hat n ω - θ_bar) - M_star⁻¹.toEuclideanLin ((√n)⁻¹ • ∑ i ∈ Icc 1 n, e i ω • f_0 i ω) → 0`
in probability. -/
theorem tendsto_measureReal_bahadur_nls_martingale
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {f_0 : ℕ → Ω → EuclideanSpace ℝ ι}
    (hf0_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (f_0 (k + 1)))
    (hf0_bdd : ∃ B : ℝ, ∀ k : ℕ, ∀ ω : Ω, ‖f_0 (k + 1) ω‖ ≤ B)
    {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P) (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    {σ : ℝ}
    (hAH : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω) atTop (𝓝 (σ ^ 2)))
    {M_star : Matrix ι ι ℝ} (hM : M_star.PosDef)
    (hGram : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) atTop (𝓝 M_star))
    {g : ℕ → Ω → EuclideanSpace ℝ ι → ℝ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hg0 : ∀ k ω, g (k + 1) ω 0 = 0)
    (hg_meas : ∀ k, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀,
      StronglyMeasurable[ℱ k] (fun ω ↦ g (k + 1) ω h))
    {ω_mod : ℝ → ℝ} (hω_nn : ∀ r, 0 ≤ ω_mod r) (hω_lim : Tendsto ω_mod (𝓝[>] 0) (𝓝 0))
    (hg_lip : ∀ r ∈ Set.Ioc 0 ρ₀, ∀ k ω,
      ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      |g (k + 1) ω h₁ - g (k + 1) ω h₂| ≤ ω_mod r * ‖h₁ - h₂‖)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} {θ_bar : EuclideanSpace ℝ ι} {δ_opt : ℕ → Ω → ℝ}
    (hcons : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P.real {ω | r < ‖θ_hat n ω - θ_bar‖}) atTop (𝓝 0))
    (hδ_opt : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε < δ_opt n ω}) atTop (𝓝 0))
    (hmin : ∀ n ω, θ_hat n ω ∈ Metric.closedBall θ_bar ρ₀ →
      ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀,
        ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ^ 2 -
          2 * ∑ i ∈ Finset.Icc 1 n,
            e i ω * (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ≤
        ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, h⟫ + g i ω h) ^ 2 -
          2 * ∑ i ∈ Finset.Icc 1 n, e i ω * (⟪f_0 i ω, h⟫ + g i ω h) + δ_opt n ω)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar) -
      M_star⁻¹.toEuclideanLin ((Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.Icc 1 n, e i ω • f_0 i ω)‖}) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hf0_bdd; let B0 : ℝ := max B 0
  have hB0 : ∀ k ω, ‖f_0 (k + 1) ω‖ ≤ B0 := fun k ω ↦ (hB k ω).trans (le_max_left B 0)
  have hmin0 : ∀ n ω, θ_hat n ω ∈ Metric.closedBall θ_bar ρ₀ →
      ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ^ 2 -
        2 * ∑ i ∈ Finset.Icc 1 n,
          e i ω * (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ≤ δ_opt n ω :=
    fun n ω hθ ↦ by
      have h0 := hmin n ω hθ 0 (by simp [Metric.mem_closedBall, hρ₀.le])
      have hz : ∀ i ∈ Finset.Icc 1 n, g i ω 0 = 0 := fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0); exact hg0 k ω
      have hs1 : ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, 0⟫ + g i ω 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hz i hi]
      have hs2 : ∑ i ∈ Finset.Icc 1 n, e i ω * (⟪f_0 i ω, 0⟫ + g i ω 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hz i hi]
      simpa only [hs1, hs2, mul_zero, sub_zero, zero_add] using h0
  rw [Metric.tendsto_nhds]; intro η hη; have hη5 : 0 < η / 5 := by positivity
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_mul_sq_le_inner_toEuclideanLin hM
  obtain ⟨K₁, hK₁_pos, hK₁_ev⟩ := uniformTight_sqrt_smul_sub_of_nls_martingale hf0_meas ⟨B, hB⟩
    he_meas he_L2 he_cond hL hAH hM hGram hρ₀ hg0 hg_meas hω_nn hω_lim hg_lip hcons
    (hδ_opt 1 zero_lt_one) hmin0 (η / 5) hη5
  let W_n : ℕ → Ω → EuclideanSpace ℝ ι :=
    fun n ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • f_0 i ω
  have hW_clt : TendstoInDistribution W_n atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) (multivariateGaussian 0 (σ ^ 2 • M_star)) :=
    tendstoInDistribution_inv_sqrt_smul_sum_Icc_multivariateGaussian hf0_meas ⟨B, hB⟩ he_meas
      he_L2 he_cond hL hAH hM.posSemidef hGram HasLaw.id
  have hMW_clt := hW_clt.matrix_toEuclideanLin_of_tendsto_ae (A := fun _ _ ↦ M_star⁻¹)
    (fun _ ↦ aemeasurable_const) (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  obtain ⟨K₂, hK₂_pos, hK₂_ev⟩ := hMW_clt.exists_eventually_measureReal_norm_ge_lt hη5
  let K : ℝ := max K₁ K₂ + 1; have hK_pos : 0 < K := by dsimp only [K]; positivity
  let η_q : ℝ := c * ε ^ 2 / 4; have hηq_pos : 0 < η_q := by dsimp only [η_q]; positivity
  let G_n : ℕ → Ω → Matrix ι ι ℝ := fun n ω ↦
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp
  have hG_prob := tendsto_measureReal_matL1Norm_gram_sub_zero hf0_meas hGram
    (by positivity : 0 < η_q / (4 * K ^ 2))
  have hZ_prob := tendsto_measureReal_exists_ball_sup_martingale_lipschitz_zero he_meas he_L2
    he_cond hL (by positivity : 0 < σ ^ 2 + 1) (tendsto_measureReal_condVarSum_gt_zero_of_ae hAH)
    hρ₀ hg0 hg_meas hω_nn hω_lim hg_lip hK_pos (by positivity : 0 < η_q / 8)
  have hKdiv : Tendsto (fun n : ℕ ↦ K / Real.sqrt (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa only [div_eq_mul_inv,
      Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul K)
      ((eventually_ge_atTop 1).mono fun _ hn ↦
        div_pos hK_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
  let α_ω : ℝ := min (η_q / (8 * (B0 + 1) * K ^ 2)) (Real.sqrt (η_q / (4 * K ^ 2)))
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_nhdsWithin_iff.mp hKdiv).1.eventually (gt_mem_nhds hρ₀),
    (hω_lim.comp hKdiv).eventually (gt_mem_nhds (by dsimp only [α_ω]; positivity : 0 < α_ω)),
    hK₁_ev, hK₂_ev, hG_prob.eventually (gt_mem_nhds hη5), hZ_prob.eventually (gt_mem_nhds hη5),
    (hδ_opt η_q hηq_pos).eventually (gt_mem_nhds hη5)] with
      n hn hR_lt hω_lt hK₁_lt hK₂_lt hG_lt hZ_lt hδ_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let R_n : ℝ := K / Real.sqrt (n : ℝ)
  have hRn_pos : 0 < R_n := div_pos hK_pos hsqrt_pos
  have hRn_le : R_n ≤ ρ₀ :=
    (by simpa only [R_n, Real.dist_eq, sub_zero, abs_of_pos hRn_pos] using hR_lt : R_n < ρ₀).le
  have hω_lt' : ω_mod R_n < α_ω := by
    simpa only [Function.comp_apply, R_n, Real.dist_eq, sub_zero,
      abs_of_nonneg (hω_nn R_n)] using hω_lt
  have hsub : {ω | ε ≤ ‖Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar) -
        M_star⁻¹.toEuclideanLin (W_n n ω)‖} ⊆
      ({ω | K₁ < ‖Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar)‖} ∪
        {ω | K₂ ≤ ‖M_star⁻¹.toEuclideanLin (W_n n ω)‖}) ∪
      (({ω | η_q / (4 * K ^ 2) ≤ dist (matL1Norm (G_n n ω - M_star)) 0} ∪
        {ω | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) K,
          η_q / 8 ≤ |∑ i ∈ Finset.Icc 1 n, e i ω * g i ω ((Real.sqrt (n : ℝ))⁻¹ • u)|}) ∪
        {ω | η_q < δ_opt n ω}) := by
    intro ω hε_le; simp only [Set.mem_union, Set.mem_ofPred_eq]; by_contra! hgood
    obtain ⟨⟨hu1, hu2⟩, ⟨⟨hG_ok, hZ_ok⟩, hδ_ok⟩⟩ := hgood
    let Q_loc : EuclideanSpace ℝ ι → ℝ := fun u ↦
      let h := (Real.sqrt (n : ℝ))⁻¹ • u
      ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, h⟫ + g i ω h) ^ 2 -
        2 * ∑ i ∈ Finset.Icc 1 n, e i ω * (⟪f_0 i ω, h⟫ + g i ω h)
    have happrox : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) K,
        |Q_loc u - (⟪u, M_star.toEuclideanLin u⟫ - 2 * ⟪W_n n ω, u⟫)| ≤ η_q := fun u hu ↦
      local_quad_approx_on_ball (f_0 := fun i ↦ f_0 i ω) (e := fun i ↦ e i ω)
        (g := fun i ↦ g i ω) hn hK_pos (le_max_right B 0) hηq_pos.le (hω_nn R_n)
        (fun k ↦ hB0 k ω) (fun k ↦ hg0 k ω)
        (fun k h₁ hh₁ h₂ hh₂ ↦ hg_lip R_n ⟨hRn_pos, hRn_le⟩ k ω h₁ hh₁ h₂ hh₂)
        (by rw [Real.dist_eq, sub_zero] at hG_ok; exact (le_abs_self _).trans hG_ok.le)
        (hω_lt'.le.trans (min_le_left _ _))
        (by have h1 := pow_le_pow_left₀ (hω_nn R_n) (hω_lt'.le.trans (min_le_right _ _)) 2
            rwa [Real.sq_sqrt (by positivity)] at h1)
        (fun u' hu' ↦ (hZ_ok u' hu').le) hu
    let u_hat := Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar)
    let u_star := M_star⁻¹.toEuclideanLin (W_n n ω)
    have hu_hat_ball : u_hat ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) K := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [K]; linarith [le_max_left K₁ K₂]
    have hu_star_ball : u_star ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) K := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [K]; linarith [le_max_right K₁ K₂]
    have hθ_ball : θ_hat n ω ∈ Metric.closedBall θ_bar ρ₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : Real.sqrt (n : ℝ) * ‖θ_hat n ω - θ_bar‖ ≤ K := by
        rw [← Real.norm_of_nonneg hsqrt_pos.le, ← norm_smul]
        simpa [Metric.mem_closedBall, dist_zero_right] using hu_hat_ball
      exact ((le_div_iff₀ hsqrt_pos).mpr (by linarith)).trans hRn_le
    have hstar_ball :
        (Real.sqrt (n : ℝ))⁻¹ • u_star ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      have h1 : (Real.sqrt (n : ℝ))⁻¹ * ‖u_star‖ ≤ (Real.sqrt (n : ℝ))⁻¹ * K :=
        mul_le_mul_of_nonneg_left
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_star_ball)
          (inv_nonneg.mpr hsqrt_pos.le)
      exact (h1.trans_eq (by dsimp only [R_n]; rw [div_eq_inv_mul])).trans hRn_le
    have hQ_min : Q_loc u_hat ≤ Q_loc u_star + η_q := by
      have hrec : (Real.sqrt (n : ℝ))⁻¹ • u_hat = θ_hat n ω - θ_bar := by
        dsimp only [u_hat]; rw [smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul]
      have hm := hmin n ω hθ_ball ((Real.sqrt (n : ℝ))⁻¹ • u_star) hstar_ball
      dsimp only [Q_loc]; rw [hrec]; linarith
    have hpert := mul_sq_norm_sub_inv_toEuclideanLin_le_of_quad_approx hM hcoerc happrox
      hu_star_ball hu_hat_ball hQ_min
    have hε2 : c * ε ^ 2 ≤ c * ‖u_hat - u_star‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hε_le 2) hc_pos.le
    dsimp only [η_q] at hpert; nlinarith [sq_pos_of_pos hε]
  have h3 : P.real {ω | η_q / (4 * K ^ 2) ≤ dist (matL1Norm (G_n n ω - M_star)) 0} < η / 5 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hG_lt
  have h4 : P.real {ω | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) K,
      η_q / 8 ≤ |∑ i ∈ Finset.Icc 1 n, e i ω * g i ω ((Real.sqrt (n : ℝ))⁻¹ • u)|} < η / 5 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hZ_lt
  have h5 : P.real {ω | η_q < δ_opt n ω} < η / 5 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hδ_lt
  have hunion := ((measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)).trans <|
    add_le_add (measureReal_union_le _ _)
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  linarith

/-- **Asymptotic normality of adaptive quadratic martingale $M$-estimators (unwhitened covariance
`σ ^ 2 • M_star⁻¹` form, zero second derivatives)**: under the hypotheses of
`tendsto_measureReal_bahadur_nls_martingale` with `AEMeasurable (θ_hat n) P`,
`√n • (θ_hat n ω - θ_bar)` converges in distribution to
`multivariateGaussian 0 (σ ^ 2 • M_star⁻¹)`. -/
theorem tendstoInDistribution_nls_martingale_multivariateGaussian
    {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {f_0 : ℕ → Ω → EuclideanSpace ℝ ι}
    (hf0_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (f_0 (k + 1)))
    (hf0_bdd : ∃ B : ℝ, ∀ k : ℕ, ∀ ω : Ω, ‖f_0 (k + 1) ω‖ ≤ B)
    {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P) (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    {σ : ℝ}
    (hAH : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω) atTop (𝓝 (σ ^ 2)))
    {M_star : Matrix ι ι ℝ} (hM : M_star.PosDef)
    (hGram : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) atTop (𝓝 M_star))
    {g : ℕ → Ω → EuclideanSpace ℝ ι → ℝ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hg0 : ∀ k ω, g (k + 1) ω 0 = 0)
    (hg_meas : ∀ k, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀,
      StronglyMeasurable[ℱ k] (fun ω ↦ g (k + 1) ω h))
    {ω_mod : ℝ → ℝ} (hω_nn : ∀ r, 0 ≤ ω_mod r) (hω_lim : Tendsto ω_mod (𝓝[>] 0) (𝓝 0))
    (hg_lip : ∀ r ∈ Set.Ioc 0 ρ₀, ∀ k ω,
      ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      |g (k + 1) ω h₁ - g (k + 1) ω h₂| ≤ ω_mod r * ‖h₁ - h₂‖)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} {θ_bar : EuclideanSpace ℝ ι} {δ_opt : ℕ → Ω → ℝ}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hcons : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P.real {ω | r < ‖θ_hat n ω - θ_bar‖}) atTop (𝓝 0))
    (hδ_opt : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε < δ_opt n ω}) atTop (𝓝 0))
    (hmin : ∀ n ω, θ_hat n ω ∈ Metric.closedBall θ_bar ρ₀ →
      ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀,
        ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ^ 2 -
          2 * ∑ i ∈ Finset.Icc 1 n,
            e i ω * (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ≤
        ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, h⟫ + g i ω h) ^ 2 -
          2 * ∑ i ∈ Finset.Icc 1 n, e i ω * (⟪f_0 i ω, h⟫ + g i ω h) + δ_opt n ω)
    {Y : Ω' → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (multivariateGaussian 0 (σ ^ 2 • M_star⁻¹)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar))
      atTop Y (fun _ ↦ P) P' := by
  have hW_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • f_0 i ω)
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P)
      (multivariateGaussian 0 (σ ^ 2 • M_star)) :=
    tendstoInDistribution_inv_sqrt_smul_sum_Icc_multivariateGaussian hf0_meas hf0_bdd he_meas
      he_L2 he_cond hL hAH hM.posSemidef hGram HasLaw.id
  have hcov : M_star⁻¹ * (σ ^ 2 • M_star) * M_star⁻¹ᵀ = σ ^ 2 • M_star⁻¹ := by
    have htr : M_star⁻¹ᵀ = M_star⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
        hM.isHermitian.eq]
    rw [htr, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul M_star (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), Matrix.one_mul]
  have hlin_clt := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    (hM.posSemidef.smul (sq_nonneg σ)) hW_clt HasLaw.id (A := fun _ _ ↦ M_star⁻¹)
    (fun _ ↦ aemeasurable_const) (ae_of_all _ fun _ ↦ tendsto_const_nhds) (hcov.symm ▸ hY)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_clt
    (fun n ↦ (show AEMeasurable (fun ω ↦ Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar)) P from
      ((hθ_meas n).sub aemeasurable_const).const_smul (Real.sqrt (n : ℝ)))) fun ε hε ↦ ?_
  simpa only [dist_eq_norm] using tendsto_measureReal_bahadur_nls_martingale hf0_meas hf0_bdd
    he_meas he_L2 he_cond hL hAH hM hGram hρ₀ hg0 hg_meas hω_nn hω_lim hg_lip hcons hδ_opt hmin hε

/-- **Empirically whitened asymptotic normality (standard Gaussian `multivariateGaussian 0 1`
form, zero second derivatives)**: under the hypotheses of
`tendstoInDistribution_nls_martingale_multivariateGaussian` with `0 < σ` and empirical plug-in
Hermitian matrices `M_hat n → M_star` a.s.,
`σ⁻¹ • (CFC.sqrt (M_hat n ω)).toEuclideanLin (√n • (θ_hat n ω - θ_bar))` converges in distribution
to `multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_whitened_nls_martingale_multivariateGaussian
    {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {f_0 : ℕ → Ω → EuclideanSpace ℝ ι}
    (hf0_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (f_0 (k + 1)))
    (hf0_bdd : ∃ B : ℝ, ∀ k : ℕ, ∀ ω : Ω, ‖f_0 (k + 1) ω‖ ≤ B)
    {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P) (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    {σ : ℝ} (hσ : 0 < σ)
    (hAH : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω) atTop (𝓝 (σ ^ 2)))
    {M_star : Matrix ι ι ℝ} (hM : M_star.PosDef)
    (hGram : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (f_0 i ω).ofLp (f_0 i ω).ofLp) atTop (𝓝 M_star))
    {g : ℕ → Ω → EuclideanSpace ℝ ι → ℝ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hg0 : ∀ k ω, g (k + 1) ω 0 = 0)
    (hg_meas : ∀ k, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀,
      StronglyMeasurable[ℱ k] (fun ω ↦ g (k + 1) ω h))
    {ω_mod : ℝ → ℝ} (hω_nn : ∀ r, 0 ≤ ω_mod r) (hω_lim : Tendsto ω_mod (𝓝[>] 0) (𝓝 0))
    (hg_lip : ∀ r ∈ Set.Ioc 0 ρ₀, ∀ k ω,
      ∀ h₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      ∀ h₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r,
      |g (k + 1) ω h₁ - g (k + 1) ω h₂| ≤ ω_mod r * ‖h₁ - h₂‖)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} {θ_bar : EuclideanSpace ℝ ι} {δ_opt : ℕ → Ω → ℝ}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hcons : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P.real {ω | r < ‖θ_hat n ω - θ_bar‖}) atTop (𝓝 0))
    (hδ_opt : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε < δ_opt n ω}) atTop (𝓝 0))
    (hmin : ∀ n ω, θ_hat n ω ∈ Metric.closedBall θ_bar ρ₀ →
      ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ₀,
        ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ^ 2 -
          2 * ∑ i ∈ Finset.Icc 1 n,
            e i ω * (⟪f_0 i ω, θ_hat n ω - θ_bar⟫ + g i ω (θ_hat n ω - θ_bar)) ≤
        ∑ i ∈ Finset.Icc 1 n, (⟪f_0 i ω, h⟫ + g i ω h) ^ 2 -
          2 * ∑ i ∈ Finset.Icc 1 n, e i ω * (⟪f_0 i ω, h⟫ + g i ω h) + δ_opt n ω)
    {M_hat : ℕ → Ω → Matrix ι ι ℝ} (hM_hat : ∀ n, AEMeasurable (M_hat n) P)
    (hM_hat_herm : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (M_hat n ω).IsHermitian)
    (hM_hat_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M_hat n ω) atTop (𝓝 M_star))
    {Z : Ω' → EuclideanSpace ℝ ι} (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ σ⁻¹ • (CFC.sqrt (M_hat n ω)).toEuclideanLin
        (Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar))) atTop Z (fun _ ↦ P) P' := by
  have hV_clt := tendstoInDistribution_nls_martingale_multivariateGaussian hf0_meas hf0_bdd he_meas
    he_L2 he_cond hL hAH hM hGram hρ₀ hg0 hg_meas hω_nn hω_lim hg_lip hθ_meas hcons hδ_opt hmin
    (Y := id) (P' := multivariateGaussian 0 (σ ^ 2 • M_star⁻¹)) HasLaw.id
  let B : ℕ → Ω → Matrix ι ι ℝ := fun n ω ↦ σ⁻¹ • CFC.sqrt (M_hat n ω)
  let B₀ : Matrix ι ι ℝ := σ⁻¹ • CFC.sqrt M_star
  have hB_meas : ∀ n, AEMeasurable (B n) P := fun n ↦ by
    open scoped Matrix.Norms.L2Operator in
    exact ((continuous_const_smul σ⁻¹).measurable.comp CFC.measurable_sqrt).comp_aemeasurable
      (hM_hat n)
  have hB_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ B n ω) atTop (𝓝 B₀) := by
    filter_upwards [hM_hat_herm, hM_hat_lim] with ω hherm hlim
    exact (hM.tendsto_cfc_sqrt_of_isHermitian hlim hherm).const_smul σ⁻¹
  have hcov : B₀ * (σ ^ 2 • M_star⁻¹) * B₀ᵀ = 1 := by
    dsimp only [B₀]
    have htr : (CFC.sqrt M_star)ᵀ = CFC.sqrt M_star := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.posDef_cfc_sqrt.isHermitian.eq]
    rw [Matrix.transpose_smul, htr, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
      show σ⁻¹ * σ⁻¹ * σ ^ 2 = 1 by field_simp [hσ.ne'], one_smul, Matrix.mul_assoc,
      hM.inv_mul_cfc_sqrt, hM.cfc_sqrt_mul_inv_cfc_sqrt]
  have hB_clt := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    (hM.inv.posSemidef.smul (sq_nonneg σ)) hV_clt HasLaw.id hB_meas hB_lim (hcov.symm ▸ hZ)
  have heq : (fun (n : ℕ) ω ↦ (B n ω).toEuclideanLin (Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar))) =
      fun (n : ℕ) ω ↦ σ⁻¹ • (CFC.sqrt (M_hat n ω)).toEuclideanLin
        (Real.sqrt (n : ℝ) • (θ_hat n ω - θ_bar)) := by
    ext n ω i; simp [B, map_smul]; ring
  exact heq ▸ hB_clt

end NonlinearLeastSquaresAsymptotics

/-! ### 2. `[Nontrivial]` Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private def altBasisVec (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Pi.single (⟨i % 2, Nat.mod_lt i (by norm_num)⟩ : Fin 2) (1 : ℝ))

private lemma norm_altBasisVec (i : ℕ) : ‖altBasisVec i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; dsimp only [altBasisVec]
  by_cases hmod : i % 2 = 0
  · have hj : (⟨i % 2, Nat.mod_lt i (by norm_num)⟩ : Fin 2) = 0 := Fin.ext hmod
    rw [hj]; simp [Fin.sum_univ_two]
  · have hj : (⟨i % 2, Nat.mod_lt i (by norm_num)⟩ : Fin 2) = 1 :=
      Fin.ext (by change i % 2 = 1; omega)
    rw [hj]; simp [Fin.sum_univ_two]

private noncomputable def witnessGram (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (altBasisVec i).ofLp (altBasisVec i).ofLp

private lemma altGram_props :
    Tendsto witnessGram atTop (𝓝 ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      ∀ n : ℕ, 2 ≤ n → (witnessGram n).PosDef := by
  have hG_entry : ∀ n : ℕ, witnessGram n = Matrix.diagonal (fun j : Fin 2 ↦
      if j = 0 then (n : ℝ)⁻¹ * ((n / 2 : ℕ) : ℝ)
      else (n : ℝ)⁻¹ * (((n + 1) / 2 : ℕ) : ℝ)) := by
    intro n; ext a b
    have hsum : ∀ a b : Fin 2, ∑ i ∈ Finset.Icc 1 n,
        (altBasisVec i).ofLp a * (altBasisVec i).ofLp b =
        if a = b then (if a = 0 then ((n / 2 : ℕ) : ℝ) else (((n + 1) / 2 : ℕ) : ℝ)) else 0 := by
      intro a b; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        by_cases hmod : (k + 1) % 2 = 0
        · have hq1 : (k + 1) / 2 = k / 2 + 1 := by omega
          have hq2 : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
          fin_cases a <;> fin_cases b <;> simp [altBasisVec, hmod, hq1, hq2]
        · have hq1 : (k + 1) / 2 = k / 2 := by omega
          have hq2 : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
          have hmod1 : (k + 1) % 2 = 1 := by omega
          fin_cases a <;> fin_cases b <;> simp [altBasisVec, hmod1, hq1, hq2]
    simp only [witnessGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Matrix.diagonal_apply, hsum a b]; split_ifs <;> simp
  have hdiv_lim : ∀ m : ℕ → ℕ, (∀ n, 2 * m n ≤ n + 1 ∧ n ≤ 2 * m n + 1) →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (m n : ℝ)) atTop (𝓝 (2 : ℝ)⁻¹) := fun m hm ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnat : (2 * (m n : ℝ) ≤ (n : ℝ) + 1) ∧ ((n : ℝ) ≤ 2 * (m n : ℝ) + 1) := by
      exact_mod_cast hm n
    have hdiv : |(n : ℝ)⁻¹ * (m n : ℝ) - (2 : ℝ)⁻¹| ≤ (n : ℝ)⁻¹ :=
      abs_le.mpr ⟨by nlinarith [inv_mul_cancel₀ hn_pos.ne', inv_pos.mpr hn_pos],
        by nlinarith [inv_mul_cancel₀ hn_pos.ne', inv_pos.mpr hn_pos]⟩
    rw [Real.dist_eq]
    exact hdiv.trans_lt ((inv_lt_comm₀ hn_pos hε).mpr (by
      have := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn)); rwa [one_div] at this))
  have h0 := hdiv_lim (fun n ↦ n / 2) fun n ↦ by omega
  have h1 := hdiv_lim (fun n ↦ (n + 1) / 2) fun n ↦ by omega
  refine ⟨tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_, fun n hn ↦ ?_⟩
  · rw [show (fun n : ℕ ↦ witnessGram n a b) = fun n : ℕ ↦
        if a = b then (if a = 0 then (n : ℝ)⁻¹ * ((n / 2 : ℕ) : ℝ)
          else (n : ℝ)⁻¹ * (((n + 1) / 2 : ℕ) : ℝ)) else 0 by
      ext n; rw [hG_entry n, Matrix.diagonal_apply]]
    fin_cases a <;> fin_cases b
    · simpa using h0
    · simp
    · simp
    · simpa using h1
  · rw [hG_entry n, Matrix.posDef_diagonal_iff]; intro j
    fin_cases j <;>
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr (by omega))

private noncomputable def rademacherProbMeasure : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure, inferInstance⟩

private noncomputable def rademacherShiftedFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  let ℱnat : Filtration ℕ inferInstance :=
    Filtration.natural (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j)
      fun j ↦ (measurable_pi_apply j).stronglyMeasurable
  { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
    mono' := fun i j hij ↦ by
      cases i with
      | zero => exact bot_le
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
    le' := fun j ↦ by
      cases j with
      | zero => exact bot_le
      | succ j => exact ℱnat.le j }

private lemma witness_rademacher_martingale_props :
    let P : Measure (ℕ → ℝ) := (rademacherProbMeasure : Measure (ℕ → ℝ))
    let ℱ := rademacherShiftedFiltration
    let e : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i - 1)
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (e (k + 1))) ∧
    (∀ k, MemLp (e (k + 1)) 2 P) ∧
    (∀ k, P[e (k + 1) | ℱ k] =ᵐ[P] 0) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω) atTop (𝓝 ((1 : ℝ) ^ 2))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0)) := by
  dsimp only
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := (rademacherProbMeasure : Measure (ℕ → ℝ))
  let ℱ := rademacherShiftedFiltration
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let e : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ X (i - 1) ω
  have hX_sm (j : ℕ) : StronglyMeasurable (X j) := (measurable_pi_apply j).stronglyMeasurable
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hX_sq_ae (j : ℕ) : ∀ᵐ ω ∂P, X j ω ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp j).map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂P = 0 := by
    have hm := integral_map (μ := P) (φ := X j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm; exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have he_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)) := fun k ↦
    ((comap_measurable (X k)).mono (le_iSup₂ (f := fun i (_ : i ≤ k) ↦
      MeasurableSpace.comap (X i) inferInstance) k le_rfl) le_rfl).stronglyMeasurable
  have he_L2 : ∀ k, MemLp (e (k + 1)) 2 P := fun k ↦
    (memLp_two_iff_integrable_sq (hX_sm k).aestronglyMeasurable).mpr
      ((integrable_const (1 : ℝ)).congr ((hX_sq_ae k).mono fun _ h ↦ h.symm))
  have he_cond : ∀ k, P[e (k + 1) | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    cases k with
    | zero => change P[X 0 | ⊥] =ᵐ[P] 0; rw [condExp_bot, hX_mean 0]; rfl
    | succ k =>
      change P[X (k + 1) | Filtration.natural X hX_sm k] =ᵐ[P] 0
      exact (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self k)).trans
        (by simp only [hX_mean (k + 1)]; rfl)
  have hAH : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω)
      atTop (𝓝 ((1 : ℝ) ^ 2)) := by
    have hall : ∀ k, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2 := fun k ↦
      (condExp_congr_ae (m := ℱ k) ((hX_sq_ae k).mono fun _ h ↦ by
        simp only [e, Nat.add_sub_cancel]; exact h)).trans (by rw [condExp_const (ℱ.le k)]; simp)
    exact (ae_all_iff.mpr hall).mono fun _ hω ↦ tendsto_const_nhds.congr fun k ↦ (hω k).symm
  have hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0) := fun ε hε ↦ by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 / ε ^ 2 < (n : ℝ) → ∀ i ∈ Finset.Icc 1 n,
        P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
          ℱ (i - 1)] ω = 0 := by
      rw [ae_all_iff]; intro n
      by_cases hn : 1 / ε ^ 2 < (n : ℝ)
      · have hgt1 : 1 < ε * Real.sqrt (n : ℝ) := by
          have h1 : 1 < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn
          nlinarith [Real.sq_sqrt (by linarith [show 0 < 1 / ε ^ 2 by positivity] : (0 : ℝ) ≤ n),
            mul_nonneg hε.le (Real.sqrt_nonneg (n : ℝ))]
        have hstep : ∀ i : Fin (n + 1), ∀ᵐ ω ∂P, P[fun ω' ↦ (e i.1 ω') ^ 2 *
            Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i.1 ω''|} 1 ω' | ℱ (i.1 - 1)] ω = 0 :=
          fun i ↦ by
            have hzero : (fun ω' ↦ (e i.1 ω') ^ 2 *
                Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i.1 ω''|} 1 ω') =ᵐ[P] 0 :=
              (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
                (hmp (i.1 - 1)).map_eq).mono fun ω' hω' ↦ by
                have habs : |e i.1 ω'| = 1 := by rcases hω' with h | h <;> simp [e, X, h]
                simp [habs, not_lt.mpr hgt1.le]
            exact (condExp_congr_ae hzero).trans (by rw [condExp_zero]; rfl)
        exact (ae_all_iff.mpr hstep).mono fun ω hω _ i hi ↦
          hω ⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩
      · exact ae_of_all _ fun _ h ↦ absurd h hn
    filter_upwards [hall] with ω hω; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hgt : 1 / ε ^ 2 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    dsimp only; symm; rw [Finset.sum_eq_zero fun i hi ↦ hω n hgt i hi, mul_zero]
  exact ⟨he_meas, he_L2, he_cond, hAH, hL⟩

private lemma witness_ls_minimality
    (hG_pd : ∀ n : ℕ, 2 ≤ n → ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (altBasisVec i).ofLp (altBasisVec i).ofLp).PosDef)
    (e : ℕ → ℝ) (n : ℕ) (h : EuclideanSpace ℝ (Fin 2))
    (hh : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let G_n : Matrix (Fin 2) (Fin 2) ℝ :=
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (altBasisVec i).ofLp (altBasisVec i).ofLp
    let θ_hat : EuclideanSpace ℝ (Fin 2) :=
      if n < 2 then 0
      else G_n⁻¹.toEuclideanLin ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i • altBasisVec i)
    ∑ i ∈ Finset.Icc 1 n, (⟪altBasisVec i, θ_hat - 0⟫ + (0 : ℝ)) ^ 2 -
      2 * ∑ i ∈ Finset.Icc 1 n, e i * (⟪altBasisVec i, θ_hat - 0⟫ + 0) ≤
    ∑ i ∈ Finset.Icc 1 n, (⟪altBasisVec i, h⟫ + 0) ^ 2 -
      2 * ∑ i ∈ Finset.Icc 1 n, e i * (⟪altBasisVec i, h⟫ + 0) +
      (if n < 2 then 4 * (∑ i ∈ Finset.Icc 1 n, |e i| + 1) else 0) := by
  dsimp only
  set G_n : Matrix (Fin 2) (Fin 2) ℝ :=
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (altBasisVec i).ofLp (altBasisVec i).ofLp
  by_cases hn2 : n < 2
  · rw [ite_eq_left hn2, ite_eq_left hn2]
    simp only [inner_zero_right, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, sub_self]
    have hle : |∑ i ∈ Finset.Icc 1 n, e i * ⟪altBasisVec i, h⟫| ≤ ∑ i ∈ Finset.Icc 1 n, |e i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; refine mul_le_of_le_one_right (abs_nonneg _) ?_
        exact (abs_real_inner_le_norm _ _).trans (by
          rw [norm_altBasisVec i, one_mul]
          simpa [Metric.mem_closedBall, dist_zero_right] using hh))
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 n) fun i _ ↦ sq_nonneg ⟪altBasisVec i, h⟫,
      le_abs_self (∑ i ∈ Finset.Icc 1 n, e i * ⟪altBasisVec i, h⟫),
      Finset.sum_nonneg (s := Finset.Icc 1 n) fun i _ ↦ abs_nonneg (e i)]
  · rw [ite_eq_right hn2, ite_eq_right hn2, add_zero]; simp only [add_zero, sub_zero]
    have hn1 : 1 ≤ n := by omega
    let θ_hat := G_n⁻¹.toEuclideanLin ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i • altBasisVec i)
    let W := (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i • altBasisVec i
    rw [sum_Icc_inner_sq_eq altBasisVec θ_hat hn1,
      sum_Icc_inner_sq_eq altBasisVec h hn1,
      sum_Icc_mul_inner_eq e altBasisVec θ_hat hn1,
      sum_Icc_mul_inner_eq e altBasisVec h hn1]
    have hθ_eq : Real.sqrt (n : ℝ) • θ_hat = G_n⁻¹.toEuclideanLin W := by
      simp only [θ_hat, W, map_smul, smul_smul]; congr 2
      have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
      have := Real.mul_self_sqrt (Nat.cast_nonneg n)
      field_simp [hs, Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; linarith
    have hscale : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (w v : EuclideanSpace ℝ (Fin 2)),
        (n : ℝ) * ⟪v, A.toEuclideanLin v⟫ - 2 * (Real.sqrt (n : ℝ) * ⟪w, v⟫) =
          ⟪Real.sqrt (n : ℝ) • v, A.toEuclideanLin (Real.sqrt (n : ℝ) • v)⟫ -
            2 * ⟪w, Real.sqrt (n : ℝ) • v⟫ := fun A w v ↦ by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      calc (n : ℝ) * ⟪v, A.toEuclideanLin v⟫ - 2 * (Real.sqrt (n : ℝ) * ⟪w, v⟫)
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * ⟪v, A.toEuclideanLin v⟫ -
              2 * (Real.sqrt (n : ℝ) * ⟪w, v⟫) := by rw [hsq]
        _ = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * ⟪v, A.toEuclideanLin v⟫) -
              2 * (Real.sqrt (n : ℝ) * ⟪w, v⟫) := by ring
    rw [hscale G_n W θ_hat, hscale G_n W h, hθ_eq]
    have hdiff := quadObj_sub_min_eq (hG_pd n (by omega)) W (Real.sqrt (n : ℝ) • h)
    obtain ⟨c, hc, hco⟩ := exists_pos_mul_sq_le_inner_toEuclideanLin (hG_pd n (by omega))
    linarith [(mul_nonneg hc.le (sq_nonneg _)).trans
      (hco (Real.sqrt (n : ℝ) • h - G_n⁻¹.toEuclideanLin W))]

private lemma witness_nonlinear_mean_modulus :
    ∃ (μ_ext : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f_ext : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ω_mod : ℝ → ℝ),
      (∀ x θ, HasGradientAt (μ_ext x) (f_ext x θ) θ) ∧
      Tendsto ω_mod (𝓝[>] 0) (𝓝 0) ∧
      (∃ x h, μ_ext x h - μ_ext x 0 - ⟪f_ext x 0, h⟫ ≠ 0) := by
  let μ_ext : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x θ ↦ ⟪EuclideanSpace.single x 1, θ⟫ + ‖θ‖ ^ 2
  let f_ext : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x θ ↦ EuclideanSpace.single x 1 + (2 : ℝ) • θ
  have hgrad_nl : ∀ x θ, HasGradientAt (μ_ext x) (f_ext x θ) θ := fun x θ ↦ by
    have h1 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single x 1)).hasFDerivAt (x := θ)
    have h2 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖t‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • θ)) θ := by
      convert (hasFDerivAt_id θ).inner ℝ (hasFDerivAt_id θ) using 1
      · ext t; exact (real_inner_self_eq_norm_sq t).symm
      · ext v; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]; ring
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    convert h1.add h2 using 1 <;> ext v <;> simp [μ_ext, f_ext]
  have hf_cont : Continuous (Function.uncurry f_ext) := by
    have h1 : Continuous (fun p : Fin 2 × EuclideanSpace ℝ (Fin 2) ↦
        EuclideanSpace.single p.1 (1 : ℝ)) :=
      (continuous_of_discreteTopology (f := fun x : Fin 2 ↦
        EuclideanSpace.single x (1 : ℝ))).comp continuous_fst
    have h2 : Continuous (fun p : Fin 2 × EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • p.2) :=
      continuous_snd.const_smul (2 : ℝ)
    exact h1.add h2
  obtain ⟨ω_nl, _, hω_nl_lim, _⟩ := exists_vanishing_lipschitz_modulus_of_hasGradientAt
    (θ_bar := 0) zero_lt_one (fun x θ _ ↦ hgrad_nl x θ) hf_cont.continuousOn
  exact ⟨μ_ext, f_ext, ω_nl, hgrad_nl, hω_nl_lim,
    ⟨0, EuclideanSpace.single 0 1, by simp [μ_ext, f_ext]⟩⟩

private lemma continuous_toEuclideanLin_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin v) := by
  have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ A *ᵥ v.ofLp) := by
    refine continuous_pi fun i ↦ ?_
    have heq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ (A *ᵥ v.ofLp) i) =
        fun v ↦ A i 0 * (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 v) +
          A i 1 * (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 v) := by
      ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).add
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
  exact (PiLp.continuous_toLp (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)).comp h1

private noncomputable def witnessThetaHat (n : ℕ) (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if n < 2 then 0
  else (witnessGram n)⁻¹.toEuclideanLin
    ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, ω (i - 1) • altBasisVec i)

private lemma witness_ls_aemeasurable
    (he_meas : ∀ k, StronglyMeasurable[rademacherShiftedFiltration (k + 1)]
      (fun ω : ℕ → ℝ ↦ ω k))
    (n : ℕ) :
    AEMeasurable (witnessThetaHat n) (rademacherProbMeasure : Measure (ℕ → ℝ)) := by
  change AEMeasurable (fun ω : ℕ → ℝ ↦
    if n < 2 then (0 : EuclideanSpace ℝ (Fin 2))
    else (witnessGram n)⁻¹.toEuclideanLin
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, ω (i - 1) • altBasisVec i))
    (rademacherProbMeasure : Measure (ℕ → ℝ))
  split_ifs
  · exact aemeasurable_const
  · have hsum : StronglyMeasurable (fun ω : ℕ → ℝ ↦
        ∑ i ∈ Finset.Icc 1 n, ω (i - 1) • altBasisVec i) := by
      have heq : (fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.Icc 1 n, ω (i - 1) • altBasisVec i) =
          ∑ k ∈ Finset.range n, fun ω : ℕ → ℝ ↦ ω k • altBasisVec (k + 1) := by
        ext ω; simp [sum_Icc_one_eq_sum_range_succ, Finset.sum_apply]
      rw [heq]
      exact Finset.stronglyMeasurable_sum (Finset.range n) fun k _ ↦
        ((he_meas k).mono (rademacherShiftedFiltration.le (k + 1))).smul stronglyMeasurable_const
    exact ((continuous_toEuclideanLin_fin2 (witnessGram n)⁻¹).comp_stronglyMeasurable
      (hsum.const_smul (n : ℝ)⁻¹)).aemeasurable

private lemma tendsto_measureReal_inv_sqrt_smul_norm_gt_zero {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ n ≥ 2, ∀ ω, θ n ω = (Real.sqrt (n : ℝ))⁻¹ • X n ω)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ P.real {ω | r < ‖θ n ω - 0‖}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨K, _, hK_ev⟩ := hX.exists_eventually_measureReal_norm_ge_lt hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((K / r) ^ 2)
  filter_upwards [eventually_ge_atTop (max N 2), hK_ev] with n hn hK_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsqrt_gt : K / r < Real.sqrt (n : ℝ) := (Real.lt_sqrt (by positivity)).mpr
    (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 2).trans hn)))
  have hsub : {ω | r < ‖θ n ω - 0‖} ⊆ {ω | K ≤ ‖X n ω‖} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, sub_zero, hθ n ((le_max_right N 2).trans hn) ω, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)] at hω
    exact (((div_lt_iff₀ hr).mp hsqrt_gt).trans ((lt_inv_mul_iff₀ hsqrt_pos).mp hω)).le
  exact (measureReal_mono hsub (measure_ne_top P _)).trans_lt hK_lt

private lemma witness_ls_consistent_of_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ℝ}
    {M_star : Matrix (Fin 2) (Fin 2) ℝ} (hM : M_star.PosDef)
    (he_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k, MemLp (e (k + 1)) 2 P)
    (he_cond : ∀ k, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (hAH : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω)
      atTop (𝓝 ((1 : ℝ) ^ 2)))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    (hG_lim : Tendsto witnessGram atTop (𝓝 M_star))
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ n ≥ 2, ∀ ω, θ n ω = (witnessGram n)⁻¹.toEuclideanLin
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • altBasisVec i)) :
    ∀ r > 0, Tendsto (fun n ↦ P.real {ω | r < ‖θ n ω - 0‖}) atTop (𝓝 0) := by
  have hW_clt := tendstoInDistribution_inv_sqrt_smul_sum_Icc_multivariateGaussian
    (P := P) (ℱ := ℱ) (g := fun i _ ↦ altBasisVec i) (e := e)
    (fun _ ↦ stronglyMeasurable_const) ⟨1, fun k _ ↦ (norm_altBasisVec _).le⟩ he_meas he_L2
    he_cond hL hAH hM.posSemidef (ae_of_all _ fun _ ↦ hG_lim)
    (Y := id) (P' := multivariateGaussian 0 ((1 : ℝ) ^ 2 • M_star)) HasLaw.id
  have hGW_clt := hW_clt.matrix_toEuclideanLin_of_tendsto_ae (A := fun n _ ↦ (witnessGram n)⁻¹)
    (fun _ ↦ aemeasurable_const) (ae_of_all _ fun _ ↦ hM.tendsto_inv hG_lim)
  intro r hr
  refine tendsto_measureReal_inv_sqrt_smul_norm_gt_zero hGW_clt (fun n hn ω ↦ ?_) hr
  have hinv_eq : (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hθ n hn ω, hinv_eq, ← smul_smul, map_smul]

private lemma witness_ls_clt_of_data {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {e : ℕ → Ω → ℝ}
    {M_star : Matrix (Fin 2) (Fin 2) ℝ} (hM : M_star.PosDef)
    (he_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k, MemLp (e (k + 1)) 2 P)
    (he_cond : ∀ k, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (hAH : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω)
      atTop (𝓝 ((1 : ℝ) ^ 2)))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    (hG_lim : Tendsto witnessGram atTop (𝓝 M_star))
    (hG_pd : ∀ n : ℕ, 2 ≤ n → (witnessGram n).PosDef)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) P)
    (hθ_eq : ∀ n ω, θ_hat n ω = if n < 2 then 0 else (witnessGram n)⁻¹.toEuclideanLin
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • altBasisVec i)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • θ_hat n ω)
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ P) (multivariateGaussian 0 M_star⁻¹) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (CFC.sqrt M_star).toEuclideanLin (Real.sqrt (n : ℝ) • θ_hat n ω))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ P) (multivariateGaussian 0 1) := by
  have hcons := witness_ls_consistent_of_clt hM he_meas he_L2 he_cond hAH hL hG_lim
    (θ := θ_hat) fun n hn ω ↦ by rw [hθ_eq n ω, ite_eq_right (by omega : ¬ n < 2)]
  have hmin : ∀ n ω, θ_hat n ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∑ i ∈ Finset.Icc 1 n, (⟪altBasisVec i, θ_hat n ω - 0⟫ + (0 : ℝ)) ^ 2 -
          2 * ∑ i ∈ Finset.Icc 1 n, e i ω * (⟪altBasisVec i, θ_hat n ω - 0⟫ + 0) ≤
        ∑ i ∈ Finset.Icc 1 n, (⟪altBasisVec i, h⟫ + 0) ^ 2 -
          2 * ∑ i ∈ Finset.Icc 1 n, e i ω * (⟪altBasisVec i, h⟫ + 0) +
          (if n < 2 then 4 * (∑ i ∈ Finset.Icc 1 n, |e i ω| + 1) else 0) :=
    fun n ω _ h hh ↦ by
      rw [hθ_eq n ω]; exact witness_ls_minimality hG_pd (fun i ↦ e i ω) n h hh
  have hδ_opt : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε <
      if n < 2 then 4 * (∑ i ∈ Finset.Icc 1 n, |e i ω| + 1) else 0}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by
      simp [not_lt.mpr hn, not_lt.mpr hε.le])
  have hclt1 := tendstoInDistribution_nls_martingale_multivariateGaussian
    (P := P) (ℱ := ℱ) (f_0 := fun i _ ↦ altBasisVec i) (e := e) (M_star := M_star)
    (θ_hat := θ_hat) (θ_bar := 0)
    (fun _ ↦ stronglyMeasurable_const) ⟨1, fun k _ ↦ (norm_altBasisVec _).le⟩ he_meas he_L2 he_cond
    hL hAH hM (ae_of_all _ fun _ ↦ hG_lim) (g := fun _ _ _ ↦ 0) zero_lt_one (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ stronglyMeasurable_const) (ω_mod := fun _ ↦ 0) (fun _ ↦ le_rfl)
    tendsto_const_nhds (fun _ _ _ _ _ _ _ _ ↦ by simp) hθ_meas hcons hδ_opt hmin (Y := id)
    (P' := multivariateGaussian 0 ((1 : ℝ) ^ 2 • M_star⁻¹)) HasLaw.id
  have hclt2 := tendstoInDistribution_whitened_nls_martingale_multivariateGaussian
    (P := P) (ℱ := ℱ) (f_0 := fun i _ ↦ altBasisVec i) (e := e) (M_star := M_star)
    (θ_hat := θ_hat) (θ_bar := 0)
    (fun _ ↦ stronglyMeasurable_const) ⟨1, fun k _ ↦ (norm_altBasisVec _).le⟩ he_meas he_L2 he_cond
    hL zero_lt_one hAH hM (ae_of_all _ fun _ ↦ hG_lim) (g := fun _ _ _ ↦ 0) zero_lt_one
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ stronglyMeasurable_const) (ω_mod := fun _ ↦ 0) (fun _ ↦ le_rfl)
    tendsto_const_nhds (fun _ _ _ _ _ _ _ _ ↦ by simp) hθ_meas hcons hδ_opt hmin
    (M_hat := fun _ _ ↦ M_star) (fun _ ↦ aemeasurable_const)
    (ae_of_all _ fun _ ↦ Eventually.of_forall fun _ ↦ hM.isHermitian)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds) (Z := id) (P' := multivariateGaussian 0 1) HasLaw.id
  refine ⟨?_, ?_⟩
  · simpa only [sub_zero, one_pow, one_smul] using hclt1
  · simpa only [sub_zero, inv_one, one_smul] using hclt2

/-- **Active `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: under i.i.d.
Rademacher innovations on `(ℕ → ℝ)` with alternating orthonormal design vectors
`f_0 i = e_{i mod 2}` (`M_star = (1 / 2) • 1`, `σ = 1`) and exact least-squares estimators `θ_hat`,
every hypothesis of `tendstoInDistribution_nls_martingale_multivariateGaussian` and
`tendstoInDistribution_whitened_nls_martingale_multivariateGaussian` holds; simultaneously, the
nonlinear mean model `μ_ext x θ = ⟪e_x, θ⟫ + ‖θ‖ ^ 2` on compact `Fin 2` satisfies
`exists_vanishing_lipschitz_modulus_of_hasGradientAt` with nonzero remainder `‖h‖ ^ 2`. -/
theorem exists_martingale_nls_asymptotic_normality_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ))
        (M_star : Matrix (Fin 2) (Fin 2) ℝ)
        (θ_hat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2)),
        M_star.PosDef ∧
        (∀ n, AEMeasurable (θ_hat n) (P : Measure (ℕ → ℝ))) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • θ_hat n ω)
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ (P : Measure (ℕ → ℝ))) (multivariateGaussian 0 M_star⁻¹) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ (CFC.sqrt M_star).toEuclideanLin (Real.sqrt (n : ℝ) • θ_hat n ω))
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ (P : Measure (ℕ → ℝ))) (multivariateGaussian 0 1) ∧
      ∃ (μ_ext : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (f_ext : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (ω_mod : ℝ → ℝ),
        (∀ x θ, HasGradientAt (μ_ext x) (f_ext x θ) θ) ∧
        Tendsto ω_mod (𝓝[>] 0) (𝓝 0) ∧
        (∃ x h, μ_ext x h - μ_ext x 0 - ⟪f_ext x 0, h⟫ ≠ 0) := by
  have hM : ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  obtain ⟨he_meas, he_L2, he_cond, hAH, hL⟩ := witness_rademacher_martingale_props
  obtain ⟨hG_lim, hG_pd⟩ := altGram_props
  have hθ_meas : ∀ n, AEMeasurable (witnessThetaHat n) (rademacherProbMeasure : Measure (ℕ → ℝ)) :=
    witness_ls_aemeasurable he_meas
  obtain ⟨hclt1, hclt2⟩ := witness_ls_clt_of_data
    (P := (rademacherProbMeasure : Measure (ℕ → ℝ)))
    (ℱ := rademacherShiftedFiltration)
    (e := fun i ω ↦ ω (i - 1))
    (M_star := (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (θ_hat := witnessThetaHat)
    hM he_meas he_L2 he_cond hAH hL hG_lim hG_pd hθ_meas fun _ _ ↦ rfl
  obtain ⟨μ_ext, f_ext, ω_nl, hgrad_nl, hω_nl_lim, hnl_ne⟩ := witness_nonlinear_mean_modulus
  refine ⟨inferInstance, rademacherProbMeasure,
    (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ), witnessThetaHat,
    hM, hθ_meas, hclt1, hclt2, μ_ext, f_ext, ω_nl, hgrad_nl, hω_nl_lim, hnl_ne⟩

end Witnesses

end ProbabilityTheory
