module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.SubgaussianTail
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Non-Asymptotic Sub-Gaussian Sample Covariance Spectral-Norm Concentration

Non-asymptotic spectral-norm tail and high-probability bounds for the empirical sample covariance
matrix `Matrix.sampleCovariance` formed from independent centered $\sigma$-subgaussian random
vectors in `EuclideanSpace ℝ (Fin d)` (and arbitrary finite index types via `Fintype.equivFin`),
using $\psi_2$/$\psi_1$-Orlicz Luxemburg norms, sub-exponential Bernstein concentration, and a
unit-sphere $(1/4)$-net discretization.

## Main declarations

- `ProbabilityTheory.subgaussianVec_sampleCovariance_spectralNorm_tail`,
  `ProbabilityTheory.subgaussianVec_sampleCovariance_spectralNorm_prob_ge`: spectral-norm tail
  and high-probability concentration for independent zero-mean `σ`-subgaussian random vectors in
  `EuclideanSpace ℝ (Fin d)` with explicit constant `1920`.
- `ProbabilityTheory.subgaussianVec_sampleCovariance_spectralNorm_tail_fintype`,
  `ProbabilityTheory.subgaussianVec_sampleCovariance_spectralNorm_prob_ge_fintype`: finite-index
  wrappers over arbitrary `[Fintype d] [Nonempty d] [DecidableEq d] [Fintype n] [Nonempty n]`.
- `ProbabilityTheory.subgaussianVec_sampleCovariance_rademacher_witness`: constructive Rademacher
  non-vacuity witness on `Fin 2 → Bool` with `cov = 1`, `σ = 1`, strict positive definiteness,
  nonzero sample fluctuation, and verified tail and probability bounds.
-/

public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory
  (HasSubgaussianVectorMGF hasSubgaussianVectorMGF_iff_hasSubgaussianMGF)

/-! ### 1. Orlicz, Bilinear, and Sphere-Net Helpers -/

section Helpers

private lemma log_81_lt_five : Real.log 81 < 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 81)]
  have h5 : (2.71 : ℝ) ^ 5 < Real.exp 5 :=
    (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num)).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  linarith [show (81 : ℝ) < (2.71 : ℝ) ^ 5 by norm_num]

private lemma dotProduct_sampleCovariance_sub_eq {d n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    dotProduct u.ofLp
        ((Matrix.sampleCovariance (Matrix.of fun j i ↦ (y i).ofLp j) - cov) *ᵥ v.ofLp) =
      (n : ℝ)⁻¹ *
        ∑ i : Fin n, (inner ℝ u (y i) * inner ℝ v (y i) - dotProduct u.ofLp (cov *ᵥ v.ofLp)) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hS :
      dotProduct u.ofLp
          (Matrix.sampleCovariance (Matrix.of fun j i ↦ (y i).ofLp j) *ᵥ v.ofLp) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ u (y i) * inner ℝ v (y i) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sampleCovariance_apply, Matrix.of_apply,
      star_trivial, Fintype.card_fin, one_div, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    calc
      ∑ a : Fin d, u.ofLp a *
          ∑ b : Fin d, ((n : ℝ)⁻¹ * ∑ i : Fin n, (y i).ofLp a * (y i).ofLp b) * v.ofLp b
          = (n : ℝ)⁻¹ * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n,
              (u.ofLp a * (y i).ofLp a) * (v.ofLp b * (y i).ofLp b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
            (∑ a : Fin d, (y i).ofLp a * u.ofLp a) *
              (∑ b : Fin d, (y i).ofLp b * v.ofLp b) := by
            congr 1
            have hswap : ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n,
                (u.ofLp a * (y i).ofLp a) * (v.ofLp b * (y i).ofLp b) =
                ∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d,
                  (u.ofLp a * (y i).ofLp a) * (v.ofLp b * (y i).ofLp b) := by
              simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))
                (t := (Finset.univ : Finset (Fin n)))]
            rw [hswap]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hconst :
      (n : ℝ)⁻¹ * ∑ _i : Fin n, dotProduct u.ofLp (cov *ᵥ v.ofLp) =
        dotProduct u.ofLp (cov *ᵥ v.ofLp) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  rw [Matrix.sub_mulVec, dotProduct_sub, hS, Finset.sum_sub_distrib, mul_sub, hconst]

private lemma hasSubgaussianMGF_inner_of_norm_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {σ : ℝ} {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_subg : HasSubgaussianVectorMGF X 0 σ μ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    HasSubgaussianMGF (fun ω ↦ inner ℝ u (X ω)) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) μ := by
  have hu_le : (⟨‖u‖ ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ : ℝ≥0) ≤
      (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
    change ‖u‖ ^ 2 * σ ^ 2 ≤ σ ^ 2
    exact mul_le_of_le_one_left (sq_nonneg σ) (pow_le_one₀ (norm_nonneg u) hu)
  simpa only [sub_zero] using (hX_subg.hasSubgaussianMGF_inner u).mono hu_le

private lemma eLuxemburgNorm_inner_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {σ : ℝ}
    (hσ : 0 < σ) {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : Measurable X) (hX_subg : HasSubgaussianVectorMGF X 0 σ μ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ inner ℝ u (X ω)) μ ≤
      ENNReal.ofReal (Real.sqrt 6 * σ) := by
  have hZu_meas : AEStronglyMeasurable (fun ω ↦ inner ℝ u (X ω)) μ :=
    ((continuous_const.inner continuous_id).measurable.comp hX_meas).aestronglyMeasurable
  have hc := hasSubgaussianMGF_inner_of_norm_le_one hX_subg hu
  have hc_pos : (0 : ℝ≥0) < (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
    change (0 : ℝ) < σ ^ 2; exact sq_pos_of_pos hσ
  have htail : ∀ t : ℝ, 0 ≤ t →
      μ {ω | t ≤ ‖inner ℝ u (X ω)‖} ≤
        ENNReal.ofReal (2 * Real.exp (-((t / (Real.sqrt 2 * σ)) ^ 2))) := fun t ht ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← MeasureTheory.measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (hc.measure_abs_ge_le hc_pos ht).trans_eq ?_
    congr 2
    change -t ^ 2 / (2 * σ ^ 2) = -(t / (Real.sqrt 2 * σ)) ^ 2
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hnorm := eLuxemburgNorm_expPowerYoung_two_le_of_tail hZu_meas zero_lt_two
    (mul_pos (Real.sqrt_pos.2 zero_lt_two) hσ) htail
  have hconst : Real.sqrt (1 + 2) * (Real.sqrt 2 * σ) = Real.sqrt 6 * σ := by
    rw [← mul_assoc, show (1 + 2 : ℝ) = 3 by norm_num, ← Real.sqrt_mul (by norm_num),
      show (3 * 2 : ℝ) = 6 by norm_num]
  rwa [hconst] at hnorm

private lemma memLp_two_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {c : ℝ≥0} (hf : HasSubgaussianMGF f c μ) : MemLp f 2 μ := by
  simpa using hf.memLp 2

private lemma integrable_coord_mul {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {σ : ℝ}
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_subg : HasSubgaussianVectorMGF X 0 σ μ) (a b : Fin d) :
    Integrable (fun ω ↦ (X ω).ofLp a * (X ω).ofLp b) μ := by
  have hcoord : ∀ j : Fin d, MemLp (fun ω ↦ (X ω).ofLp j) 2 μ := fun j ↦ by
    have hj := memLp_two_hasSubgaussianMGF
      (hX_subg.hasSubgaussianMGF_inner (EuclideanSpace.single j (1 : ℝ)))
    simpa only [sub_zero, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
      one_mul] using hj
  exact (hcoord a).integrable_mul (hcoord b)

private lemma integral_inner_mul_eq_and_abs_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {σ : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_subg : HasSubgaussianVectorMGF X 0 σ μ) {cov : Matrix (Fin d) (Fin d) ℝ}
    (hcov : ∀ a b : Fin d, ∫ ω, (X ω).ofLp a * (X ω).ofLp b ∂μ = cov a b)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    (∫ ω, inner ℝ u (X ω) * inner ℝ v (X ω) ∂μ = dotProduct u.ofLp (cov *ᵥ v.ofLp)) ∧
      |dotProduct u.ofLp (cov *ᵥ v.ofLp)| ≤ σ ^ 2 := by
  have hint_term : ∀ a b : Fin d,
      Integrable (fun ω ↦ (u.ofLp a * v.ofLp b) * ((X ω).ofLp a * (X ω).ofLp b)) μ :=
    fun a b ↦ (integrable_coord_mul hX_subg a b).const_mul _
  have hexpand : (fun ω ↦ inner ℝ u (X ω) * inner ℝ v (X ω)) =
      fun ω ↦ ∑ a : Fin d, ∑ b : Fin d,
        (u.ofLp a * v.ofLp b) * ((X ω).ofLp a * (X ω).ofLp b) := by
    ext ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hint_eq : ∫ ω, inner ℝ u (X ω) * inner ℝ v (X ω) ∂μ =
      dotProduct u.ofLp (cov *ᵥ v.ofLp) := by
    rw [hexpand, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_term a b]
    simp_rw [integral_finsetSum _ fun b _ ↦ hint_term _ b, integral_const_mul, hcov]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  refine ⟨hint_eq, ?_⟩
  have hu_sub := hasSubgaussianMGF_inner_of_norm_le_one hX_subg hu
  have hv_sub := hasSubgaussianMGF_inner_of_norm_le_one hX_subg hv
  have hint_prod : Integrable (fun ω ↦ inner ℝ u (X ω) * inner ℝ v (X ω)) μ :=
    (memLp_two_hasSubgaussianMGF hu_sub).integrable_mul (memLp_two_hasSubgaussianMGF hv_sub)
  have hint_sq_u : Integrable (fun ω ↦ inner ℝ u (X ω) ^ 2) μ :=
    (memLp_two_hasSubgaussianMGF hu_sub).integrable_sq
  have hint_sq_v : Integrable (fun ω ↦ inner ℝ v (X ω) ^ 2) μ :=
    (memLp_two_hasSubgaussianMGF hv_sub).integrable_sq
  have hquad : ∫ ω, |inner ℝ u (X ω) * inner ℝ v (X ω)| ∂μ ≤
      ∫ ω, (1 / 2 : ℝ) * (inner ℝ u (X ω) ^ 2 + inner ℝ v (X ω) ^ 2) ∂μ :=
    integral_mono hint_prod.abs ((hint_sq_u.add hint_sq_v).const_mul _) fun ω ↦ by
      rw [abs_mul]
      nlinarith [sq_nonneg (|inner ℝ u (X ω)| - |inner ℝ v (X ω)|),
        sq_abs (inner ℝ u (X ω)), sq_abs (inner ℝ v (X ω))]
  have hrhs : ∫ ω, (1 / 2 : ℝ) * (inner ℝ u (X ω) ^ 2 + inner ℝ v (X ω) ^ 2) ∂μ ≤ σ ^ 2 := by
    rw [integral_const_mul, integral_add hint_sq_u hint_sq_v]
    have h1 := hu_sub.integral_sq_le
    have h2 := hv_sub.integral_sq_le
    change ∫ ω, inner ℝ u (X ω) ^ 2 ∂μ ≤ σ ^ 2 at h1
    change ∫ ω, inner ℝ v (X ω) ^ 2 ∂μ ≤ σ ^ 2 at h2
    linarith
  rw [← hint_eq, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (by simpa only [Real.norm_eq_abs] using hquad.trans hrhs)

private lemma sampleCovariance_net_event_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {σ δ₁ : ℝ} (hσ : 0 ≤ σ) (hδ0 : 0 < δ₁) (hδ1 : δ₁ ≤ 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y μ)
    (hY_subg : ∀ i, HasSubgaussianVectorMGF (Y i) 0 σ μ) (cov : Matrix (Fin d) (Fin d) ℝ)
    (hcov : ∀ i (a b : Fin d), ∫ ω, (Y i ω).ofLp a * (Y i ω).ofLp b ∂μ = cov a b) :
    ∃ G : Set Ω, MeasurableSet G ∧
      (G ⊆ {ω | Matrix.spectralNorm
          (Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) - cov) ≤
        1920 * σ ^ 2 *
          max (Real.sqrt (((d : ℝ) + Real.log (2 / δ₁)) / n))
            (((d : ℝ) + Real.log (2 / δ₁)) / n)}) ∧
      μ.real Gᶜ ≤ δ₁ := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · let i₀ : Fin n := ⟨0, hn⟩
    have hae_zero : ∀ i : Fin n, ∀ᵐ ω ∂μ, Y i ω = 0 := fun i ↦ (hY_subg i).ae_eq_of_zero
    have hcov_zero : cov = 0 := by
      ext a b
      have hae_prod : (fun ω ↦ (Y i₀ ω).ofLp a * (Y i₀ ω).ofLp b) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (hae_zero i₀).mono fun ω hω ↦ by simp [hω]
      rw [← hcov i₀ a b, integral_congr_ae hae_prod, integral_zero, Matrix.zero_apply]
    let G : Set Ω := ⋂ i : Fin n, {ω | Y i ω = 0}
    have hG_meas : MeasurableSet G :=
      MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (hY_meas i) measurable_const
    have hGc_zero : μ Gᶜ = 0 := ae_iff.1 (by
      simpa only [G, Set.mem_iInter, Set.mem_ofPred_eq] using ae_all_iff.2 hae_zero)
    refine ⟨G, hG_meas, fun ω hω ↦ ?_, ?_⟩
    · simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      have hS0 : Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) = 0 := by
        ext a b
        simp [Matrix.sampleCovariance_apply, hω]
      rw [hS0, hcov_zero, sub_zero, Matrix.spectralNorm_zero]
      simp
    · rw [Measure.real, hGc_zero, ENNReal.toReal_zero]; exact hδ0.le
  · set η : ℝ≥0 := (1 / 4 : ℝ≥0)
    have hη_ne : η ≠ 0 := by norm_num [η]
    have hη_lt : η < (1 / 2 : ℝ≥0) := by norm_num [η]
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_finset_isCover_sphere_euclideanSpace d hη_ne
    rw [show (1 + 2 / (η : ℝ)) = 9 by norm_num [η]] at hN_card
    set x : ℝ := (d : ℝ) * Real.log 81 + Real.log (2 / δ₁)
    have h2div : (2 : ℝ) ≤ 2 / δ₁ := (le_div_iff₀ hδ0).2 (by linarith)
    have hlog_del : 0 < Real.log (2 / δ₁) := Real.log_pos (by linarith)
    have hlog81_pos : 0 < Real.log 81 := Real.log_pos (by norm_num)
    have hx_pos : 0 < x := by positivity
    set K : ℝ := 8 * σ ^ 2
    have hK_pos : 0 < K := by positivity
    set M : ℝ := 12 * K * (Real.sqrt (x / n) + x / n)
    have hM0 : 0 ≤ M := by positivity
    have hM_bound :
        (1 - 2 * (η : ℝ))⁻¹ * M ≤
          1920 * σ ^ 2 *
            max (Real.sqrt (((d : ℝ) + Real.log (2 / δ₁)) / n))
              (((d : ℝ) + Real.log (2 / δ₁)) / n) := by
      set A : ℝ := ((d : ℝ) + Real.log (2 / δ₁)) / n
      have hA0 : 0 ≤ A := by positivity
      have hx_le : x ≤ 5 * ((d : ℝ) + Real.log (2 / δ₁)) := by
        have := mul_le_mul_of_nonneg_left log_81_lt_five.le hd_pos.le
        dsimp only [x]; linarith
      have hxn_le : x / (n : ℝ) ≤ 5 * A := by
        simpa only [A, mul_div_assoc] using div_le_div_of_nonneg_right hx_le hn_pos.le
      have hsqrt_le : Real.sqrt (x / n) ≤ 5 * Real.sqrt A := by
        have h1 := Real.sqrt_le_sqrt hxn_le
        rw [Real.sqrt_mul (by norm_num)] at h1
        have hs5 : Real.sqrt 5 ≤ 5 := by
          rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
        exact h1.trans (mul_le_mul_of_nonneg_right hs5 (Real.sqrt_nonneg _))
      have hsum_le : Real.sqrt (x / n) + x / (n : ℝ) ≤ 10 * max (Real.sqrt A) A := by
        linarith [le_max_left (Real.sqrt A) A, le_max_right (Real.sqrt A) A]
      have hη_eq : (1 - 2 * (η : ℝ))⁻¹ = 2 := by dsimp only [η]; norm_num
      rw [hη_eq]
      calc
        2 * M = 192 * σ ^ 2 * (Real.sqrt (x / n) + x / (n : ℝ)) := by dsimp only [M, K]; ring
        _ ≤ 192 * σ ^ 2 * (10 * max (Real.sqrt A) A) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1920 * σ ^ 2 * max (Real.sqrt A) A := by ring
    let S_emp (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j)
    let bad (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : Set Ω :=
      {ω | M < |dotProduct p.1.ofLp ((S_emp ω - cov) *ᵥ p.2.ofLp)|}
    let G : Set Ω := ⋂ p ∈ N ×ˢ N, {ω | |dotProduct p.1.ofLp ((S_emp ω - cov) *ᵥ p.2.ofLp)| ≤ M}
    have hY_coord : ∀ (i : Fin n) (a : Fin d), Measurable (fun ω ↦ (Y i ω).ofLp a) := fun i a ↦
      ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hY_meas i)
    have hG_meas : MeasurableSet G := Finset.measurableSet_biInter (N ×ˢ N) fun p _ ↦ by
      have hS_entry : ∀ a b : Fin d, Measurable (fun ω ↦ (S_emp ω - cov) a b) := fun a b ↦ by
        simp only [S_emp, Matrix.sub_apply, Matrix.sampleCovariance_apply, Matrix.of_apply,
          star_trivial, Fintype.card_fin, one_div, smul_eq_mul]
        exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          (hY_coord i a).mul (hY_coord i b))).sub measurable_const
      exact measurableSet_le (continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul
          (Finset.measurable_sum Finset.univ fun b _ ↦
            (hS_entry a b).mul measurable_const))) measurable_const
    have hG_sub : G ⊆ {ω | Matrix.spectralNorm (S_emp ω - cov) ≤
        1920 * σ ^ 2 *
          max (Real.sqrt (((d : ℝ) + Real.log (2 / δ₁)) / n))
            (((d : ℝ) + Real.log (2 / δ₁)) / n)} := fun ω hω ↦ by
      simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      exact (spectralNorm_le_of_isCover_sphere (S_emp ω - cov) hη_lt hM0
        (hN_sub.trans sphere_subset_closedBall) hN_cov hN_cov
        fun u hu v hv ↦ hω (u, v) (Finset.mem_product.2 ⟨hu, hv⟩)).trans hM_bound
    have hterm : ∀ p ∈ N ×ˢ N, μ.real (bad p) ≤ 2 * Real.exp (-x) := fun p hp ↦ by
      rcases Finset.mem_product.1 hp with ⟨hu, hv⟩
      have hu1 : ‖p.1‖ ≤ 1 := (mem_sphere_zero_iff_norm.1 (hN_sub hu)).le
      have hv1 : ‖p.2‖ ≤ 1 := (mem_sphere_zero_iff_norm.1 (hN_sub hv)).le
      let c : ℝ := dotProduct p.1.ofLp (cov *ᵥ p.2.ofLp)
      let X : Fin n → Ω → ℝ := fun i ω ↦ inner ℝ p.1 (Y i ω) * inner ℝ p.2 (Y i ω) - c
      have hinner_m : ∀ w : EuclideanSpace ℝ (Fin d),
          Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ w z) :=
        fun w ↦ (continuous_const.inner continuous_id).measurable
      have hX_meas : ∀ i, AEStronglyMeasurable (X i) μ := fun i ↦
        (((hinner_m p.1).comp (hY_meas i)).mul
          ((hinner_m p.2).comp (hY_meas i))).sub measurable_const |>.aestronglyMeasurable
      have hX_indep : iIndepFun X μ :=
        hY_indep.comp (fun _ z ↦ inner ℝ p.1 z * inner ℝ p.2 z - c)
          fun _ ↦ ((hinner_m p.1).mul (hinner_m p.2)).sub measurable_const
      have hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
        obtain ⟨hint_eq, _⟩ := integral_inner_mul_eq_and_abs_le (hY_subg i) (hcov i) hu1 hv1
        have hint_prod : Integrable (fun ω ↦ inner ℝ p.1 (Y i ω) * inner ℝ p.2 (Y i ω)) μ :=
          (memLp_two_hasSubgaussianMGF (hasSubgaussianMGF_inner_of_norm_le_one
            (hY_subg i) hu1)).integrable_mul
            (memLp_two_hasSubgaussianMGF (hasSubgaussianMGF_inner_of_norm_le_one (hY_subg i) hv1))
        dsimp only [X]
        rw [integral_sub hint_prod (integrable_const c), hint_eq, integral_const,
          probReal_univ, smul_eq_mul, one_mul, sub_self]
      have hX_norm : ∀ i, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (X i) μ ≤
          ENNReal.ofReal K := fun i ↦ by
        obtain ⟨_, hc_abs⟩ := integral_inner_mul_eq_and_abs_le (hY_subg i) (hcov i) hu1 hv1
        have hm1 : AEStronglyMeasurable (fun ω ↦ inner ℝ p.1 (Y i ω)) μ :=
          ((hinner_m p.1).comp (hY_meas i)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun ω ↦ inner ℝ p.2 (Y i ω)) μ :=
          ((hinner_m p.2).comp (hY_meas i)).aestronglyMeasurable
        have hprod_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
            (fun ω ↦ inner ℝ p.1 (Y i ω) * inner ℝ p.2 (Y i ω)) μ ≤
              ENNReal.ofReal (6 * σ ^ 2) := by
          have hn1 := eLuxemburgNorm_inner_le hσ_pos (hY_meas i) (hY_subg i) hu1
          have hn2 := eLuxemburgNorm_inner_le hσ_pos (hY_meas i) (hY_subg i) hv1
          refine (eLuxemburgNorm_expPowerYoung_one_mul_le hm1 hm2).trans
            ((mul_le_mul' hn1 hn2).trans_eq ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (Real.sqrt 6 * σ) * (Real.sqrt 6 * σ) = Real.sqrt 6 ^ 2 * σ ^ 2 by ring,
            Real.sq_sqrt (by norm_num)]
        have hconst_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
            (fun _ : Ω ↦ -c) μ ≤ ENNReal.ofReal (2 * σ ^ 2) := by
          refine (eLuxemburgNorm_expPowerYoung_one_const (-c)).trans
            (ENNReal.ofReal_le_ofReal ?_)
          rw [abs_neg, div_le_iff₀ (Real.log_pos one_lt_two)]
          have : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith [sq_nonneg σ]
        rw [show X i = (fun ω ↦ inner ℝ p.1 (Y i ω) * inner ℝ p.2 (Y i ω)) + (fun _ ↦ -c) from
          funext fun ω ↦ sub_eq_add_neg _ _]
        refine (MeasureTheory.eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl)
          (hm1.mul hm2) aestronglyMeasurable_const).trans
          ((add_le_add hprod_norm hconst_norm).trans_eq ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [K]; ring
      have hdot_eq : ∀ ω, dotProduct p.1.ofLp ((S_emp ω - cov) *ᵥ p.2.ofLp) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω := fun ω ↦
        dotProduct_sampleCovariance_sub_eq hn (fun i ↦ Y i ω) cov p.1 p.2
      exact (measureReal_mono (s₂ := {ω | M < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω|}) fun ω hω ↦ by
        simp only [bad, Set.mem_ofPred_eq] at hω ⊢
        rwa [← hdot_eq ω]).trans
        (bernstein_orliczPsi1_tail hn hK_pos hx_pos hX_indep hX_meas hX_mean hX_norm)
    refine ⟨G, hG_meas, hG_sub, ?_⟩
    rw [show Gᶜ = ⋃ p ∈ N ×ˢ N, bad p by ext ω; simp [G, bad]]
    calc
      μ.real (⋃ p ∈ N ×ˢ N, bad p) ≤ ∑ p ∈ N ×ˢ N, μ.real (bad p) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ N ×ˢ N, (2 * Real.exp (-x)) := Finset.sum_le_sum hterm
      _ = ((N ×ˢ N).card : ℝ) * (2 * Real.exp (-x)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (81 : ℝ) ^ d * (2 * Real.exp (-x)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Finset.card_product, Nat.cast_mul, show (81 : ℝ) ^ d = (9 : ℝ) ^ d * (9 : ℝ) ^ d by
              rw [← mul_pow]; norm_num]
            exact mul_le_mul hN_card hN_card (Nat.cast_nonneg _) (by positivity)
      _ = δ₁ := by
            rw [show (81 : ℝ) ^ d = Real.exp ((d : ℕ) * Real.log 81) by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 81)],
              mul_left_comm, ← Real.exp_add]
            dsimp only [x]
            rw [show (d : ℝ) * Real.log 81 + -((d : ℝ) * Real.log 81 + Real.log (2 / δ₁)) =
              -Real.log (2 / δ₁) by ring, Real.exp_neg,
              Real.exp_log (div_pos zero_lt_two hδ0), inv_div]
            field_simp

end Helpers

/-! ### 2. Spectral-Norm Concentration for Sub-Gaussian Sample Covariance -/

section MainTheorems

/-- **Sub-Gaussian sample covariance spectral-norm concentration (tail form)**: if
$Y_1, \dots, Y_n \in \mathbb{R}^d$ ($d, n \ge 1$) are independent measurable centered
$\sigma$-subgaussian random vectors with common second-moment matrix $\Sigma$, then for every
$\delta_1 \in (0, 1]$, the empirical sample covariance matrix `Matrix.sampleCovariance` deviates
from $\Sigma$ in spectral norm by more than
$1920\,\sigma^2 \max\bigl(\sqrt{(d + \log(2/\delta_1))/n},\, (d + \log(2/\delta_1))/n\bigr)$
with probability at most $\delta_1$. -/
theorem subgaussianVec_sampleCovariance_spectralNorm_tail {Ω : Type*} [MeasurableSpace Ω]
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {σ δ₁ : ℝ} (hσ : 0 ≤ σ)
    (hδ0 : 0 < δ₁) (hδ1 : δ₁ ≤ 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y μ) (hY_subg : ∀ i, HasSubgaussianVectorMGF (Y i) 0 σ μ)
    (cov : Matrix (Fin d) (Fin d) ℝ)
    (hcov : ∀ i (a b : Fin d), ∫ ω, (Y i ω).ofLp a * (Y i ω).ofLp b ∂μ = cov a b) :
    μ.real {ω | 1920 * σ ^ 2 *
        max (Real.sqrt (((d : ℝ) + Real.log (2 / δ₁)) / n))
          (((d : ℝ) + Real.log (2 / δ₁)) / n) <
        Matrix.spectralNorm
          (Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) - cov)} ≤ δ₁ := by
  obtain ⟨G, _, hG_sub, hGc⟩ := sampleCovariance_net_event_compl_le
    hd hn hσ hδ0 hδ1 hY_meas hY_indep hY_subg cov hcov
  refine (measureReal_mono (s₂ := Gᶜ) (fun ω hω hG ↦ ?_)).trans hGc
  exact not_le_of_gt (Set.mem_ofPred_eq.mp hω) (Set.mem_ofPred_eq.mp (hG_sub hG))

/-- **Sub-Gaussian sample covariance spectral-norm concentration (high-probability form)**: under
the hypotheses of `subgaussianVec_sampleCovariance_spectralNorm_tail`, the spectral-norm error
$\|\widehat{\Sigma}_n - \Sigma\|_2$ is at most
$1920\,\sigma^2 \max\bigl(\sqrt{(d + \log(2/\delta_1))/n},\, (d + \log(2/\delta_1))/n\bigr)$
with probability at least $1 - \delta_1$. -/
theorem subgaussianVec_sampleCovariance_spectralNorm_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {σ δ₁ : ℝ} (hσ : 0 ≤ σ)
    (hδ0 : 0 < δ₁) (hδ1 : δ₁ ≤ 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y μ) (hY_subg : ∀ i, HasSubgaussianVectorMGF (Y i) 0 σ μ)
    (cov : Matrix (Fin d) (Fin d) ℝ)
    (hcov : ∀ i (a b : Fin d), ∫ ω, (Y i ω).ofLp a * (Y i ω).ofLp b ∂μ = cov a b) :
    1 - δ₁ ≤
      μ.real {ω | Matrix.spectralNorm
          (Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) - cov) ≤
        1920 * σ ^ 2 *
          max (Real.sqrt (((d : ℝ) + Real.log (2 / δ₁)) / n))
            (((d : ℝ) + Real.log (2 / δ₁)) / n)} := by
  obtain ⟨G, hG_meas, hG_sub, hGc⟩ := sampleCovariance_net_event_compl_le
    hd hn hσ hδ0 hδ1 hY_meas hY_indep hY_subg cov hcov
  have hG_prob : μ.real G = 1 - μ.real Gᶜ := by rw [probReal_compl_eq_one_sub hG_meas]; ring
  exact (by linarith [hGc, hG_prob] : 1 - δ₁ ≤ μ.real G).trans (measureReal_mono hG_sub)

end MainTheorems

/-! ### 3. Finite-Index Equivalence Wrappers -/

section FintypeWrappers

private lemma spectralNorm_submatrix_equiv {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₂ ≃ d₁) (B : Matrix d₁ d₁ ℝ) :
    Matrix.spectralNorm (B.submatrix e e) = Matrix.spectralNorm B := by
  let T : EuclideanSpace ℝ d₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ d₂ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
  have hlin : ∀ x : EuclideanSpace ℝ d₂,
      (B.submatrix e e).toEuclideanLin x = T (B.toEuclideanLin (T.symm x)) := fun x ↦ by
    ext i
    simp only [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm, Matrix.toLpLin_apply,
      Matrix.submatrix_apply, Matrix.mulVec, dotProduct]
    exact Fintype.sum_equiv e (fun j ↦ B (e i) (e j) * x.ofLp j)
      (fun j ↦ B (e i) j * x.ofLp (e.symm j)) fun j ↦ by simp
  refine le_antisymm
    ((Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg B)).2 fun x ↦ ?_)
    ((Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg (B.submatrix e e))).2 fun y ↦ ?_)
  · rw [hlin x, T.norm_map]
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm B (T.symm x)).trans_eq
      (congrArg (Matrix.spectralNorm B * ·) (T.symm.norm_map x))
  · have hy : B.toEuclideanLin y = T.symm ((B.submatrix e e).toEuclideanLin (T y)) := by
      rw [hlin (T y), T.symm_apply_apply, T.symm_apply_apply]
    rw [hy, T.symm.norm_map]
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm (B.submatrix e e) (T y)).trans_eq
      (congrArg (Matrix.spectralNorm (B.submatrix e e) * ·) (T.norm_map y))

private lemma fintype_reduction {Ω d n : Type*} [MeasurableSpace Ω] [Fintype d] [Fintype n]
    {σ : ℝ} {μ : Measure Ω} {Y : n → Ω → EuclideanSpace ℝ d}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y μ)
    (hY_subg : ∀ i, HasSubgaussianVectorMGF (Y i) 0 σ μ) (cov : Matrix d d ℝ)
    (hcov : ∀ i (a b : d), ∫ ω, (Y i ω).ofLp a * (Y i ω).ofLp b ∂μ = cov a b) :
    let e_d := Fintype.equivFin d
    let e_n := Fintype.equivFin n
    let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e_d
    let Y' : Fin (Fintype.card n) → Ω → EuclideanSpace ℝ (Fin (Fintype.card d)) :=
      fun i ω ↦ T (Y (e_n.symm i) ω)
    (∀ i, Measurable (Y' i)) ∧ iIndepFun Y' μ ∧
      (∀ i, HasSubgaussianVectorMGF (Y' i) 0 σ μ) ∧
      (∀ i (a b : Fin (Fintype.card d)),
        ∫ ω, (Y' i ω).ofLp a * (Y' i ω).ofLp b ∂μ = cov.submatrix e_d.symm e_d.symm a b) ∧
      (∀ ω,
        Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y' i ω).ofLp j) -
            cov.submatrix e_d.symm e_d.symm =
          (Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) - cov).submatrix
            e_d.symm e_d.symm) := by
  intro e_d e_n T Y'
  have hcoord : ∀ i a ω, (Y' i ω).ofLp a = (Y (e_n.symm i) ω).ofLp (e_d.symm a) :=
    fun _ _ _ ↦ rfl
  refine ⟨fun i ↦ T.continuous.measurable.comp (hY_meas (e_n.symm i)),
    (hY_indep.precomp e_n.symm.injective).comp (fun _ z ↦ T z)
      (fun _ ↦ T.continuous.measurable),
    fun i ↦ ⟨(hY_subg (e_n.symm i)).1, fun α ↦ ?_⟩,
    fun i a b ↦ by
      simp only [Matrix.submatrix_apply, hcoord]
      exact hcov (e_n.symm i) (e_d.symm a) (e_d.symm b),
    fun ω ↦ by
      ext a b
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.sampleCovariance_apply,
        Matrix.of_apply, star_trivial, Fintype.card_fin, hcoord]
      congr 2
      exact Fintype.sum_equiv e_n.symm _ _ fun _ ↦ rfl⟩
  have hsub := (hY_subg (e_n.symm i)).2 (T.symm α)
  have hnorm : ‖T.symm α‖ = ‖α‖ := T.symm.norm_map α
  have hinner : ∀ ω, inner ℝ α (Y' i ω - 0) = inner ℝ (T.symm α) (Y (e_n.symm i) ω - 0) :=
    fun ω ↦ by
      simp only [Y', sub_zero]
      rw [← T.inner_map_map (T.symm α) (Y (e_n.symm i) ω), T.apply_symm_apply]
  simpa only [hnorm, hinner] using hsub

/-- **Sub-Gaussian sample covariance spectral-norm concentration (finite-index tail form)**:
finite-index wrapper of `subgaussianVec_sampleCovariance_spectralNorm_tail` for arbitrary
nonempty finite dimension `d` and sample index `n`. -/
theorem subgaussianVec_sampleCovariance_spectralNorm_tail_fintype {Ω d n : Type*}
    [MeasurableSpace Ω] [Fintype d] [Nonempty d] [DecidableEq d] [Fintype n] [Nonempty n]
    {σ δ₁ : ℝ} (hσ : 0 ≤ σ) (hδ0 : 0 < δ₁) (hδ1 : δ₁ ≤ 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : n → Ω → EuclideanSpace ℝ d}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y μ)
    (hY_subg : ∀ i, HasSubgaussianVectorMGF (Y i) 0 σ μ) (cov : Matrix d d ℝ)
    (hcov : ∀ i (a b : d), ∫ ω, (Y i ω).ofLp a * (Y i ω).ofLp b ∂μ = cov a b) :
    μ.real {ω | 1920 * σ ^ 2 *
        max (Real.sqrt (((Fintype.card d : ℝ) + Real.log (2 / δ₁)) / Fintype.card n))
          (((Fintype.card d : ℝ) + Real.log (2 / δ₁)) / Fintype.card n) <
        Matrix.spectralNorm
          (Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) - cov)} ≤ δ₁ := by
  obtain ⟨hY'_meas, hY'_indep, hY'_subg, hcov', hmat⟩ :=
    fintype_reduction hY_meas hY_indep hY_subg cov hcov
  have htail := subgaussianVec_sampleCovariance_spectralNorm_tail
    Fintype.card_pos Fintype.card_pos hσ hδ0 hδ1 hY'_meas hY'_indep hY'_subg
    (cov.submatrix (Fintype.equivFin d).symm (Fintype.equivFin d).symm) hcov'
  refine (le_of_eq ?_).trans htail
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, hmat ω, spectralNorm_submatrix_equiv]

/-- **Sub-Gaussian sample covariance spectral-norm concentration (finite-index high-prob form)**:
finite-index wrapper of `subgaussianVec_sampleCovariance_spectralNorm_prob_ge` for arbitrary
nonempty finite dimension `d` and sample index `n`. -/
theorem subgaussianVec_sampleCovariance_spectralNorm_prob_ge_fintype {Ω d n : Type*}
    [MeasurableSpace Ω] [Fintype d] [Nonempty d] [DecidableEq d] [Fintype n] [Nonempty n]
    {σ δ₁ : ℝ} (hσ : 0 ≤ σ) (hδ0 : 0 < δ₁) (hδ1 : δ₁ ≤ 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : n → Ω → EuclideanSpace ℝ d}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y μ)
    (hY_subg : ∀ i, HasSubgaussianVectorMGF (Y i) 0 σ μ) (cov : Matrix d d ℝ)
    (hcov : ∀ i (a b : d), ∫ ω, (Y i ω).ofLp a * (Y i ω).ofLp b ∂μ = cov a b) :
    1 - δ₁ ≤
      μ.real {ω | Matrix.spectralNorm
          (Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) - cov) ≤
        1920 * σ ^ 2 *
          max (Real.sqrt (((Fintype.card d : ℝ) + Real.log (2 / δ₁)) / Fintype.card n))
            (((Fintype.card d : ℝ) + Real.log (2 / δ₁)) / Fintype.card n)} := by
  obtain ⟨hY'_meas, hY'_indep, hY'_subg, hcov', hmat⟩ :=
    fintype_reduction hY_meas hY_indep hY_subg cov hcov
  have hprob := subgaussianVec_sampleCovariance_spectralNorm_prob_ge
    Fintype.card_pos Fintype.card_pos hσ hδ0 hδ1 hY'_meas hY'_indep hY'_subg
    (cov.submatrix (Fintype.equivFin d).symm (Fintype.equivFin d).symm) hcov'
  refine hprob.trans (le_of_eq ?_)
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, hmat ω, spectralNorm_submatrix_equiv]

end FintypeWrappers

/-! ### 4. Constructive Nontrivial Rademacher Witness -/

section Witness

/-- **Constructive Rademacher non-vacuity witness**: on `Fin 2 → Bool` under the uniform product
Rademacher measure (`d = 2`, `n = 1`, `σ = 1`, `cov = 1`, `δ₁ = 1 / 2`), all hypotheses of
`subgaussianVec_sampleCovariance_spectralNorm_tail` hold jointly, the identity covariance `1` is
strictly positive definite (`0 < (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0`), sample covariance deviates
from `1` at `fun _ ↦ true`, and both the tail bound `≤ 1 / 2` and event lower bound `1 / 2 ≤ ...`
hold. -/
theorem subgaussianVec_sampleCovariance_rademacher_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (Y : Fin 1 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      (∀ i, Measurable (Y i)) ∧
      iIndepFun Y μ ∧
      (∀ i, HasSubgaussianVectorMGF (Y i) 0 1 μ) ∧
      (∀ i (a b : Fin 2), ∫ ω, (Y i ω).ofLp a * (Y i ω).ofLp b ∂μ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) a b) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      0 < (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
      (∃ ω, Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) ≠ 1) ∧
      μ.real {ω | 1920 * (1 : ℝ) ^ 2 *
          max (Real.sqrt (((2 : ℝ) + Real.log (2 / (1 / 2 : ℝ))) / 1))
            (((2 : ℝ) + Real.log (2 / (1 / 2 : ℝ))) / 1) <
          Matrix.spectralNorm
            (Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) - 1)} ≤ 1 / 2 ∧
      1 - (1 / 2 : ℝ) ≤ μ.real {ω |
          Matrix.spectralNorm
            (Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) - 1) ≤
          1920 * (1 : ℝ) ^ 2 *
            max (Real.sqrt (((2 : ℝ) + Real.log (2 / (1 / 2 : ℝ))) / 1))
              (((2 : ℝ) + Real.log (2 / (1 / 2 : ℝ))) / 1)} := by
  let μ : Measure (Fin 2 → Bool) := rademacherProductMeasure (Fin 2)
  have hμ : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let Y : Fin 1 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ rademacherEuclideanVec (Fin 2)
  have hY_meas : ∀ i, Measurable (Y i) := fun _ ↦ by
    change Measurable (fun ω : Fin 2 → Bool ↦ WithLp.toLp 2 fun j ↦ if ω j then (1 : ℝ) else -1)
    exact Measurable.of_discrete
  have hY_indep : iIndepFun Y μ := by
    rw [iIndepFun_iff]
    intro s f' _
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have hs : s = {i} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩
      simp [hs]
  have hY_subg : ∀ i, HasSubgaussianVectorMGF (Y i) 0 1 μ := fun _ ↦ by
    have hvec := isSubgaussianVec_rademacherEuclideanVec (Fin 2)
    rw [hasSubgaussianVectorMGF_iff_hasSubgaussianMGF]
    refine ⟨zero_le_one, fun α ↦ ?_⟩
    have h1 : (‖α‖₊ ^ 2 * (1 : ℝ≥0) : ℝ≥0) =
        ⟨‖α‖ ^ 2 * (1 : ℝ) ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ :=
      Subtype.ext (by simp)
    simpa only [sub_zero, ← h1] using hvec.hasSubgaussianMGF_inner α
  have hcov : ∀ i (a b : Fin 2), ∫ ω, (Y i ω).ofLp a * (Y i ω).ofLp b ∂μ =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := fun _ a b ↦ by
    rcases eq_or_ne a b with rfl | hab
    · have h1 : (fun ω : Fin 2 → Bool ↦
          (Y 0 ω).ofLp a * (Y 0 ω).ofLp a) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp only [Y, rademacherEuclideanVec_apply]; cases ω a <;> norm_num
      rw [show (fun ω ↦ (Y 0 ω).ofLp a * (Y 0 ω).ofLp a) = fun _ ↦ (1 : ℝ) from h1]
      simp
    · let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
      let φ : Bool → ℝ := fun x ↦ if x then 1 else -1
      have hφ : Measurable φ := Measurable.of_discrete
      have hpi : iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Bool) ↦ φ (ω j)) μ := by
        dsimp only [μ]; rw [rademacherProductMeasure_def]
        exact iIndepFun_pi fun _ ↦ hφ.aemeasurable
      have hind := hpi.indepFun hab
      have hm : ∀ j : Fin 2, AEStronglyMeasurable (fun ω : Fin 2 → Bool ↦ φ (ω j)) μ :=
        fun j ↦ (hφ.comp (measurable_pi_apply j)).aestronglyMeasurable
      have hmean : ∀ j : Fin 2, ∫ ω, φ (ω j) ∂μ = 0 := fun j ↦ by
        dsimp only [μ]; rw [rademacherProductMeasure_def]
        have hint : ∫ ω : Fin 2 → Bool, φ (ω j) ∂Measure.pi (fun _ : Fin 2 ↦ μ₀) =
            ∫ x, φ x ∂μ₀ := by
          conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) j).map_eq]
          exact (integral_map (measurable_pi_apply j).aemeasurable hφ.aestronglyMeasurable).symm
        rw [hint]; dsimp only [μ₀, φ]; rw [integral_bernoulliMeasure]; norm_num
      have hprod : (fun ω : Fin 2 → Bool ↦ (Y 0 ω).ofLp a * (Y 0 ω).ofLp b) =
          fun ω ↦ φ (ω a) * φ (ω b) := by
        ext ω; simp [Y, rademacherEuclideanVec_apply, φ]
      rw [show (fun ω ↦ (Y 0 ω).ofLp a * (Y 0 ω).ofLp b) = fun ω ↦ φ (ω a) * φ (ω b) from hprod,
        hind.integral_fun_mul_eq_mul_integral (hm a) (hm b), hmean a, zero_mul,
        Matrix.one_apply_ne hab]
  have hdev : ∃ ω, Matrix.sampleCovariance (Matrix.of fun j i ↦ (Y i ω).ofLp j) ≠ 1 := by
    refine ⟨fun _ ↦ true, fun h ↦ ?_⟩
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [Matrix.sampleCovariance_apply, Y, rademacherEuclideanVec_apply] at h01
  have htail := subgaussianVec_sampleCovariance_spectralNorm_tail (hd := by decide)
    (hn := by decide) zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hY_meas hY_indep hY_subg (1 : Matrix (Fin 2) (Fin 2) ℝ) hcov
  have hprob := subgaussianVec_sampleCovariance_spectralNorm_prob_ge (hd := by decide)
    (hn := by decide) zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hY_meas hY_indep hY_subg (1 : Matrix (Fin 2) (Fin 2) ℝ) hcov
  exact ⟨μ, hμ, Y, hY_meas, hY_indep, hY_subg, hcov, Matrix.PosDef.one, by norm_num, hdev,
    by simpa using htail, by simpa using hprob⟩

end Witness

end ProbabilityTheory
