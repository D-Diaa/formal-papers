module

public import PaperLib.Probability.ParabolicSPDE.ShigaCross

/-!
# Pre-Limit Two-Sided Quadratic-Variation Pinch

This module proves the pre-limit two-sided finite-mode quadratic-variation pinch for
`shigaCanMart`:

1. `eventually_integral_mul_shigaCanMart_sq_sub_ge`: for every fixed mode cutoff `K` and
   nonnegative uniformly bounded past test functionals `F n`, the finite-mode bracket sum is
   asymptotically bounded above by `E[F_n * ((M_t)^2 - (M_s)^2)]`.
2. `eventually_integral_mul_shigaCanMart_sq_sub_le`: for every `ε > 0`, there exists a finite
   mode cutoff `K` such that asymptotically
   `E[F_n * ((M_t)^2 - (M_s)^2)] ≤ E[F_n * (∫ canQuad + ∑_{k < K} ∫ (modeH k)^2)] + ε`.

Both sides are finite sums of continuous functionals of the canonical field, ready for passage to
the weak limit and monotone convergence as `K → ∞`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

section BracketAux

private lemma sum_sq_shigaDiscA_le_one_add_mul_quad
    {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (n j : ℕ) (ω : ShigaCoin) :
    ∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 ≤
      (1 + 4 * (2 : ℝ)⁻¹ ^ (n / 2)) * shigaDiscQuad γ u₀ b h M_h n φ j ω := by
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  set d : ℝ → ℝ := shigaDiscU γ u₀ b h M_h n j ω
  have hd_cont : Continuous d := continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
  have hd_nn : ∀ y, 0 ≤ d y := shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  set Mj : ℝ := (3 / 2 : ℝ) ^ j * M₀
  have hd_le : ∀ y, d y ≤ Mj := fun y ↦
    shigaDiscU_le_pow hu₀_nn b hh_bdd n (fun x ↦ (le_abs_self _).trans (hM₀ x)) j ω y
  have hMj0 : 0 ≤ Mj := (hd_nn 0).trans (hd_le 0)
  obtain ⟨Cφ, _, hCφ⟩ := exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport hφ hsupp
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hsupp
  have hPφ_cont : Continuous (shigaHeatFlow δ φ) :=
    continuous_shigaHeatFlow_space_of_bounded hδpos hφ.aestronglyMeasurable
      (M := Mφ) fun y ↦ by simpa [Real.norm_eq_abs] using hMφ y
  have hexp1 : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
    simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  let f : ℝ → ℝ := fun y ↦ shigaSigma γ (n + 1 : ℝ) (d y) * shigaHeatFlow δ φ y
  have hf_meas : Measurable f :=
    ((measurable_shigaSigma γ _).comp hd_cont.measurable).mul hPφ_cont.measurable
  have hsig_nn : ∀ y, 0 ≤ shigaSigma γ (n + 1 : ℝ) (d y) :=
    fun _ ↦ shigaSigma_nonneg (by positivity)
  have hsig_le : ∀ y, shigaSigma γ (n + 1 : ℝ) (d y) ≤ (d y) ^ γ :=
    fun y ↦ shigaSigma_le_rpow (hd_nn y)
  have hf_sq_le : ∀ y, (f y) ^ 2 ≤ (d y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2 := by
    intro y
    dsimp only [f]
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hpow : ((d y) ^ γ) ^ 2 = (d y) ^ (2 * γ) := by
      rw [← rpow_natCast, ← rpow_mul (hd_nn y), Nat.cast_ofNat, mul_comm]
    rw [← hpow]
    exact pow_le_pow_left₀ (hsig_nn y) (hsig_le y) 2
  have hquad_int : Integrable (fun y : ℝ ↦ (d y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2)
      volume := by
    refine (hexp1.const_mul (Mj ^ (2 * γ) * Cφ ^ 2)).mono'
      ((hd_cont.measurable.pow_const _).mul (hPφ_cont.pow 2).measurable).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (hd_nn y) _) (sq_nonneg _))]
    have hP2 : (shigaHeatFlow δ φ y) ^ 2 ≤ Cφ ^ 2 * exp (-|y|) := by
      have h1 := hCφ δ ⟨hδpos.le, hδle1⟩ y
      have h2 : (shigaHeatFlow δ φ y) ^ 2 ≤ (Cφ * exp (-|y|)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have he : (exp (-|y|)) ^ 2 ≤ exp (-|y|) := by
        have := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg y)); nlinarith [exp_pos (-|y|)]
      calc (shigaHeatFlow δ φ y) ^ 2 ≤ Cφ ^ 2 * (exp (-|y|)) ^ 2 := by simpa [mul_pow] using h2
        _ ≤ Cφ ^ 2 * exp (-|y|) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    calc (d y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2
        ≤ Mj ^ (2 * γ) * (Cφ ^ 2 * exp (-|y|)) :=
          mul_le_mul (rpow_le_rpow (hd_nn y) (hd_le y) (by positivity)) hP2 (sq_nonneg _)
            (rpow_nonneg hMj0 _)
      _ = Mj ^ (2 * γ) * Cφ ^ 2 * exp (-|y|) := by ring
  have hf_sq_int : Integrable (fun y : ℝ ↦ (f y) ^ 2) volume :=
    hquad_int.mono' (hf_meas.pow_const 2).aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hf_sq_le y)
  have hf_lp : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 hf_sq_int
  have hA_eq : ∀ k, shigaDiscA γ u₀ b h M_h n φ j k ω =
      ∫ y : ℝ, f y * shigaBasisClamp b n k y := fun k ↦ by
    change ∫ y : ℝ, shigaSigma γ (n + 1 : ℝ) (d y) *
        shigaBasisClamp b n k y * shigaHeatFlow δ φ y = _
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [f]; ring)
  simp_rw [hA_eq]
  have herr := abs_sum_sq_shigaBasisClamp_sub_basis_le b hf_lp n
  have hbes := sum_sq_integral_mul_basis_le b hf_lp (n + 1)
  have hle_f : ∑ k ∈ range (n + 1), (∫ y : ℝ, f y * shigaBasisClamp b n k y) ^ 2 ≤
      (1 + 4 * (2 : ℝ)⁻¹ ^ (n / 2)) * ∫ y : ℝ, (f y) ^ 2 := by
    have h1 := (abs_sub_le_iff.1 herr).1
    linarith
  have hf_le_quad : ∫ y : ℝ, (f y) ^ 2 ≤ shigaDiscQuad γ u₀ b h M_h n φ j ω := by
    rw [shigaDiscQuad_def]
    exact integral_mono hf_sq_int hquad_int hf_sq_le
  exact hle_f.trans (mul_le_mul_of_nonneg_left hf_le_quad (by positivity))

private lemma tendsto_integral_tail_h_sq_exp {h : ℕ → ℝ → ℝ} {M_h : ℝ}
    (hh_meas : ∀ k, Measurable (h k)) (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) :
    Tendsto (fun K : ℕ ↦ ∫ y : ℝ,
        ((∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2) * exp (-|y|))
      atTop (𝓝 0) := by
  have htsum_meas : Measurable (fun y : ℝ ↦ ∑' k, (h k y) ^ 2) :=
    measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (range N)
      fun k _ ↦ (hh_meas k).pow_const 2)
      (tendsto_pi_nhds.2 fun y ↦ (hh_summ y).hasSum.tendsto_sum_nat)
  have hexp1 : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
    simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  have hzero : ∫ _y : ℝ, (0 : ℝ) = 0 := integral_zero ℝ ℝ
  rw [← hzero]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ max M_h 0 * exp (-|y|))
    (fun K ↦ ((htsum_meas.sub (Finset.measurable_sum (range K)
      fun k _ ↦ (hh_meas k).pow_const 2)).mul
      (continuous_exp.comp continuous_abs.neg).measurable).aestronglyMeasurable)
    (hexp1.const_mul (max M_h 0)) (fun K ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
  · have hnn : 0 ≤ (∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2 :=
      sub_nonneg.2 ((hh_summ y).sum_le_tsum (range K) fun _ _ ↦ sq_nonneg _)
    have hle : (∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2 ≤ max M_h 0 := by
      have h1 : 0 ≤ ∑ k ∈ range K, (h k y) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : ∑' k, (h k y) ^ 2 ≤ max M_h 0 := (hh_sum y).trans (le_max_left _ _)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hle (exp_pos _).le
  · have hlim : Tendsto (fun K ↦ (∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2)
        atTop (𝓝 0) := by
      have h1 :=
        (tendsto_const_nhds (x := ∑' k, (h k y) ^ 2)).sub (hh_summ y).hasSum.tendsto_sum_nat
      rwa [sub_self] at h1
    simpa only [zero_mul] using hlim.mul_const (exp (-|y|))

private lemma sum_Ico_sq_shigaDiscB_le
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {Cφ : ℝ} (hCφ0 : 0 ≤ Cφ)
    (hPφ_bd : ∀ n y, |shigaHeatFlow (shigaStepSize b M_h n) φ y| ≤ Cφ * exp (-|y|))
    {K n : ℕ} (hKn : K ≤ n + 1) (j : ℕ) (ω : ShigaCoin) :
    ∑ k ∈ Finset.Ico K (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 ≤
      Cφ ^ 2 * (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|)) *
        (∫ y : ℝ, ((∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2) * exp (-|y|)) := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  set d : ℝ → ℝ := shigaDiscU γ u₀ b h M_h n j ω
  have hd_cont : Continuous d := continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
  have hd_nn : ∀ y, 0 ≤ d y := shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  set Mj : ℝ := (3 / 2 : ℝ) ^ j * M₀
  have hd_le : ∀ y, d y ≤ Mj := fun y ↦
    shigaDiscU_le_pow hu₀_nn b hh_bdd n (fun x ↦ (le_abs_self _).trans (hM₀ x)) j ω y
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hsupp
  have hPφ_cont : Continuous (shigaHeatFlow δ φ) :=
    continuous_shigaHeatFlow_space_of_bounded hδpos hφ.aestronglyMeasurable
      (M := Mφ) fun y ↦ by simpa [Real.norm_eq_abs] using hMφ y
  have hexp1 : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
    simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  have hd2_int : Integrable (fun y : ℝ ↦ (d y) ^ 2 * exp (-|y|)) volume := by
    refine (hexp1.const_mul (Mj ^ 2)).mono'
      ((hd_cont.pow 2).mul (continuous_exp.comp continuous_abs.neg)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd_nn y) (hd_le y) 2) (exp_pos _).le
  have hhk_int : ∀ k, Integrable (fun y : ℝ ↦ (h k y) ^ 2 * exp (-|y|)) volume := fun k ↦ by
    refine (hexp1.const_mul (max M_h 0)).mono'
      (((hh_meas k).pow_const 2).mul
        (continuous_exp.comp continuous_abs.neg).measurable).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
    have hsq : (h k y) ^ 2 ≤ max M_h 0 := by
      have h1 := hh_bdd k y
      have h2 : (h k y) ^ 2 ≤ (√(max M_h 0)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_sqrt (le_max_right M_h 0)] at h2
    exact mul_le_mul_of_nonneg_right hsq (exp_pos _).le
  have hcs_k : ∀ k, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 ≤
      Cφ ^ 2 * (∫ y : ℝ, (d y) ^ 2 * exp (-|y|)) *
        (∫ y : ℝ, (h k y) ^ 2 * exp (-|y|)) := by
    intro k
    let Pφ : ℝ → ℝ := shigaHeatFlow δ φ
    let f₁ : ℝ → ℝ := fun y ↦ d y * √|Pφ y|
    let f₂ : ℝ → ℝ := fun y ↦
      h k y * (if 0 ≤ Pφ y then √|Pφ y| else -√|Pφ y|)
    have hf₁_meas : Measurable f₁ :=
      hd_cont.measurable.mul (continuous_sqrt.comp (continuous_abs.comp hPφ_cont)).measurable
    have hf₂_meas : Measurable f₂ :=
      (hh_meas k).mul (Measurable.ite (measurableSet_le measurable_const hPφ_cont.measurable)
        (continuous_sqrt.comp (continuous_abs.comp hPφ_cont)).measurable
        (continuous_sqrt.comp (continuous_abs.comp hPφ_cont)).measurable.neg)
    have hf₁_sq : ∀ y, (f₁ y) ^ 2 = (d y) ^ 2 * |Pφ y| := fun y ↦ by
      dsimp only [f₁]; rw [mul_pow, sq_sqrt (abs_nonneg _)]
    have hf₂_sq : ∀ y, (f₂ y) ^ 2 = (h k y) ^ 2 * |Pφ y| := fun y ↦ by
      dsimp only [f₂]; rw [mul_pow]; split_ifs <;> simp [sq_sqrt (abs_nonneg _)]
    have hf₁_sq_int : Integrable (fun y ↦ (f₁ y) ^ 2) volume := by
      refine (hd2_int.const_mul Cφ).mono' (hf₁_meas.pow_const 2).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hf₁_sq]
      calc (d y) ^ 2 * |Pφ y|
          ≤ (d y) ^ 2 * (Cφ * exp (-|y|)) :=
            mul_le_mul_of_nonneg_left (hPφ_bd n y) (sq_nonneg _)
        _ = Cφ * ((d y) ^ 2 * exp (-|y|)) := by ring
    have hf₂_sq_int : Integrable (fun y ↦ (f₂ y) ^ 2) volume := by
      refine ((hhk_int k).const_mul Cφ).mono' (hf₂_meas.pow_const 2).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hf₂_sq]
      calc (h k y) ^ 2 * |Pφ y|
          ≤ (h k y) ^ 2 * (Cφ * exp (-|y|)) :=
            mul_le_mul_of_nonneg_left (hPφ_bd n y) (sq_nonneg _)
        _ = Cφ * ((h k y) ^ 2 * exp (-|y|)) := by ring
    have hf₁_lp : MemLp f₁ 2 volume :=
      (memLp_two_iff_integrable_sq hf₁_meas.aestronglyMeasurable).2 hf₁_sq_int
    have hf₂_lp : MemLp f₂ 2 volume :=
      (memLp_two_iff_integrable_sq hf₂_meas.aestronglyMeasurable).2 hf₂_sq_int
    have hB_eq : shigaDiscB γ u₀ b h M_h n φ j k ω = ∫ y : ℝ, f₁ y * f₂ y := by
      change ∫ y : ℝ, d y * h k y * Pφ y = _
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f₁, f₂]
      split_ifs with hpos
      · have hmul : √|Pφ y| * √|Pφ y| = Pφ y := by
          rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg hpos]
        calc d y * h k y * Pφ y
            = d y * h k y * (√|Pφ y| * √|Pφ y|) := by rw [hmul]
          _ = d y * √|Pφ y| * (h k y * √|Pφ y|) := by ring
      · have hneg : Pφ y < 0 := lt_of_not_ge hpos
        have hmul : √|Pφ y| * (-√|Pφ y|) = Pφ y := by
          rw [mul_neg, Real.mul_self_sqrt (abs_nonneg _), abs_of_neg hneg, neg_neg]
        calc d y * h k y * Pφ y
            = d y * h k y * (√|Pφ y| * (-√|Pφ y|)) := by rw [hmul]
          _ = d y * √|Pφ y| * (h k y * -√|Pφ y|) := by ring
    have hI1 : ∫ y, (f₁ y) ^ 2 ≤ Cφ * ∫ y, (d y) ^ 2 * exp (-|y|) := by
      rw [← integral_const_mul]
      refine integral_mono hf₁_sq_int (hd2_int.const_mul Cφ) fun y ↦ ?_
      rw [hf₁_sq]
      calc (d y) ^ 2 * |Pφ y|
          ≤ (d y) ^ 2 * (Cφ * exp (-|y|)) :=
            mul_le_mul_of_nonneg_left (hPφ_bd n y) (sq_nonneg _)
        _ = Cφ * ((d y) ^ 2 * exp (-|y|)) := by ring
    have hI2 : ∫ y, (f₂ y) ^ 2 ≤ Cφ * ∫ y, (h k y) ^ 2 * exp (-|y|) := by
      rw [← integral_const_mul]
      refine integral_mono hf₂_sq_int ((hhk_int k).const_mul Cφ) fun y ↦ ?_
      rw [hf₂_sq]
      calc (h k y) ^ 2 * |Pφ y|
          ≤ (h k y) ^ 2 * (Cφ * exp (-|y|)) :=
            mul_le_mul_of_nonneg_left (hPφ_bd n y) (sq_nonneg _)
        _ = Cφ * ((h k y) ^ 2 * exp (-|y|)) := by ring
    calc (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2
        = (∫ y, f₁ y * f₂ y) ^ 2 := by rw [hB_eq]
      _ ≤ (∫ y, (f₁ y) ^ 2) * (∫ y, (f₂ y) ^ 2) := sq_integral_mul_le_sq hf₁_lp hf₂_lp
      _ ≤ (Cφ * ∫ y, (d y) ^ 2 * exp (-|y|)) * (Cφ * ∫ y, (h k y) ^ 2 * exp (-|y|)) :=
          mul_le_mul hI1 hI2 (integral_nonneg fun _ ↦ sq_nonneg _)
            (mul_nonneg hCφ0 (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le))
      _ = Cφ ^ 2 * (∫ y, (d y) ^ 2 * exp (-|y|)) * (∫ y, (h k y) ^ 2 * exp (-|y|)) := by ring
  have htsum_meas : Measurable (fun y : ℝ ↦ ∑' k, (h k y) ^ 2) :=
    measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (range N)
      fun k _ ↦ (hh_meas k).pow_const 2)
      (tendsto_pi_nhds.2 fun y ↦ (hh_summ y).hasSum.tendsto_sum_nat)
  have htail_int : Integrable (fun y : ℝ ↦
      ((∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2) * exp (-|y|)) volume := by
    refine (hexp1.const_mul (max M_h 0)).mono'
      (((htsum_meas.sub (Finset.measurable_sum (range K)
        fun k _ ↦ (hh_meas k).pow_const 2)).mul
        (continuous_exp.comp continuous_abs.neg).measurable).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ (∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2 :=
      sub_nonneg.2 ((hh_summ y).sum_le_tsum (range K) fun _ _ ↦ sq_nonneg _)
    have hle : (∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2 ≤ max M_h 0 := by
      have h1 : 0 ≤ ∑ k ∈ range K, (h k y) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [(hh_sum y).trans (le_max_left M_h 0)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hle (exp_pos _).le
  have hsum_tail : ∑ k ∈ Finset.Ico K (n + 1), ∫ y : ℝ, (h k y) ^ 2 * exp (-|y|) ≤
      ∫ y : ℝ, ((∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2) * exp (-|y|) := by
    rw [← integral_finsetSum _ fun k _ ↦ hhk_int k]
    refine integral_mono (integrable_finsetSum _ fun k _ ↦ hhk_int k) htail_int fun y ↦ ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have h1 := (hh_summ y).sum_le_tsum (range (n + 1)) fun _ _ ↦ sq_nonneg _
    rw [← Finset.sum_range_add_sum_Ico _ hKn] at h1
    linarith
  have hd2_nn : 0 ≤ ∫ y : ℝ, (d y) ^ 2 * exp (-|y|) :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le
  calc ∑ k ∈ Finset.Ico K (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2
      ≤ ∑ k ∈ Finset.Ico K (n + 1), Cφ ^ 2 * (∫ y : ℝ, (d y) ^ 2 * exp (-|y|)) *
          (∫ y : ℝ, (h k y) ^ 2 * exp (-|y|)) := Finset.sum_le_sum fun k _ ↦ hcs_k k
    _ = Cφ ^ 2 * (∫ y : ℝ, (d y) ^ 2 * exp (-|y|)) *
          ∑ k ∈ Finset.Ico K (n + 1), ∫ y : ℝ, (h k y) ^ 2 * exp (-|y|) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Cφ ^ 2 * (∫ y : ℝ, (d y) ^ 2 * exp (-|y|)) *
          ∫ y : ℝ, ((∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2) * exp (-|y|) :=
        mul_le_mul_of_nonneg_left hsum_tail (mul_nonneg (sq_nonneg _) hd2_nn)

private lemma shigaDiscU_sq_exp_L1_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h) (T : ℕ) :
    ∃ CU : ℝ, 0 ≤ CU ∧
      ∀ n : ℕ, ∀ j ≤ T * shigaStepsPerUnit b M_h n,
        ∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|))
          ∂shigaCoinMeasure ≤ CU := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C₀, hC₀⟩ := hu₀_tem (1 / 4) (by norm_num)
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp ((1 / 4 : ℝ) * |x|) := fun x ↦ by
    have h1 := hC₀ x
    have h2 : exp (-(1 / 4 : ℝ) * |x|) = (exp ((1 / 4 : ℝ) * |x|))⁻¹ := by
      rw [neg_mul, exp_neg]
    rw [h2, mul_inv_le_iff₀ (exp_pos _)] at h1; exact h1
  obtain ⟨C₁, hC₁0, hC₁⟩ := shigaDiscU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn
    (by norm_num : (0 : ℝ) < 1 / 4) hC₀0 hu₀_exp b hh_meas hh_summ hh_sum T (p := 1) le_rfl
  have hexp_half : Integrable (fun y : ℝ ↦ exp (-(1 / 2 : ℝ) * |y|)) volume :=
    integrable_exp_neg_mul_abs (by norm_num)
  refine ⟨C₁ * ∫ y : ℝ, exp (-(1 / 2 : ℝ) * |y|), by positivity, fun n j hj ↦ ?_⟩
  let r : ℕ := j * (2 * (n + 1))
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_family_factors_prefix γ u₀ b h M_h n j
  have hswap : ∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|))
        ∂shigaCoinMeasure =
      ∫ y : ℝ, (∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure) *
        exp (-|y|) := by
    obtain ⟨M₀, _, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
    set Mj : ℝ := (3 / 2 : ℝ) ^ j * M₀
    have hexp1 : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
      simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
    have hΦ_eq : ∀ ω y, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|) =
        (Φ (shigaCoinPrefix (n + 1) r ω) j y) ^ 2 * exp (-|y|) := fun ω y ↦ by
      rw [hΦ j le_rfl ω y]
    have hΦ_int : ∀ v : Fin r → Bool,
        Integrable (fun y : ℝ ↦ (Φ v j y) ^ 2 * exp (-|y|)) volume := fun v ↦ by
      obtain ⟨ω₀, hω₀⟩ := shigaCoinPrefix_surjective (n + 1) r v
      have heq : (fun y : ℝ ↦ (Φ v j y) ^ 2 * exp (-|y|)) =
          fun y : ℝ ↦ (shigaDiscU γ u₀ b h M_h n j ω₀ y) ^ 2 * exp (-|y|) := by
        ext y; rw [← hω₀, ← hΦ j le_rfl ω₀ y]
      rw [heq]
      have hd_cont :=
        continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω₀
      have hd_nn := shigaDiscU_nonneg (γ := γ) hu₀_nn b hh_bdd n j ω₀
      have hd_le : ∀ y, shigaDiscU γ u₀ b h M_h n j ω₀ y ≤ Mj := fun y ↦
        shigaDiscU_le_pow hu₀_nn b hh_bdd n (fun x ↦ (le_abs_self _).trans (hM₀ x)) j ω₀ y
      refine (hexp1.const_mul (Mj ^ 2)).mono'
        ((hd_cont.pow 2).mul (continuous_exp.comp continuous_abs.neg)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd_nn y) (hd_le y) 2) (exp_pos _).le
    have hsw := integral_shigaCoin_integral_swap_gen volume (n + 1) r
      (fun v y ↦ (Φ v j y) ^ 2 * exp (-|y|)) hΦ_int
    calc ∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|))
            ∂shigaCoinMeasure
        = ∫ ω, (∫ y : ℝ, (Φ (shigaCoinPrefix (n + 1) r ω) j y) ^ 2 * exp (-|y|))
            ∂shigaCoinMeasure :=
          integral_congr_ae
            (.of_forall fun ω ↦ integral_congr_ae (.of_forall fun y ↦ hΦ_eq ω y))
      _ = ∫ y : ℝ, ∫ ω, (Φ (shigaCoinPrefix (n + 1) r ω) j y) ^ 2 * exp (-|y|)
            ∂shigaCoinMeasure := hsw
      _ = ∫ y : ℝ, (∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure) *
            exp (-|y|) :=
          integral_congr_ae (.of_forall fun y ↦ by
            dsimp only
            rw [← integral_mul_const]
            exact integral_congr_ae (.of_forall fun ω ↦ (hΦ_eq ω y).symm))
  rw [hswap, ← integral_const_mul]
  have hpt_bd : ∀ y : ℝ,
      (∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure) * exp (-|y|) ≤
        C₁ * exp (-(1 / 2 : ℝ) * |y|) := fun y ↦ by
    have h1 : ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure ≤
        C₁ * exp ((1 / 2 : ℝ) * |y|) := by
      have h0 := hC₁ n j hj y
      have hpow : (2 * 1 : ℕ) = 2 := rfl
      have hmul : (2 : ℝ) * ((1 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
      rwa [hpow, hmul] at h0
    have h3 : exp ((1 / 2 : ℝ) * |y|) * exp (-|y|) = exp (-(1 / 2 : ℝ) * |y|) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure) * exp (-|y|)
        ≤ (C₁ * exp ((1 / 2 : ℝ) * |y|)) * exp (-|y|) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = C₁ * exp (-(1 / 2 : ℝ) * |y|) := by rw [mul_assoc, h3]
  have hint_lhs : Integrable (fun y : ℝ ↦
      (∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure) * exp (-|y|))
      volume := by
    refine (hexp_half.const_mul C₁).mono' ?_ (.of_forall fun y ↦ ?_)
    · have hfin_int : ∀ y : ℝ,
          ∫ ω, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 ∂shigaCoinMeasure =
            ∑ v : Fin r → Bool,
              (shigaCoinMeasure (shigaCoinPrefix (n + 1) r ⁻¹' {v})).toReal *
                (Φ v j y) ^ 2 := fun y ↦ by
        rw [show (fun ω ↦ (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2) =
            fun ω ↦ (Φ (shigaCoinPrefix (n + 1) r ω) j y) ^ 2 from
          funext fun ω ↦ by rw [hΦ j le_rfl ω y]]
        exact integral_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (Φ v j y) ^ 2)
      simp_rw [hfin_int]
      have hmeas_v : ∀ v : Fin r → Bool, Measurable (fun y : ℝ ↦ (Φ v j y) ^ 2) := by
        intro v
        obtain ⟨ω₀, hω₀⟩ := shigaCoinPrefix_surjective (n + 1) r v
        rw [show (fun y : ℝ ↦ (Φ v j y) ^ 2) =
            fun y : ℝ ↦ (shigaDiscU γ u₀ b h M_h n j ω₀ y) ^ 2 from
          funext fun y ↦ by rw [← hω₀, ← hΦ j le_rfl ω₀ y]]
        have hc := continuous_shigaDiscU (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω₀
        exact hc.measurable.pow_const 2
      exact ((Finset.measurable_sum Finset.univ fun v _ ↦ measurable_const.mul (hmeas_v v)).mul
        (continuous_exp.comp continuous_abs.neg).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _) (exp_pos _).le)]
      exact hpt_bd y
  exact integral_mono hint_lhs (hexp_half.const_mul C₁) hpt_bd

private lemma abs_integral_mul_canMart_sq_sub_discMart_sq_le
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) (φ : ℝ → ℝ) (s t : ℝ≥0) (ms mt : ℕ)
    {F : ShigaCoin → ℝ} {CF : ℝ} (hFm : Measurable F) (hCF : ∀ ω, |F ω| ≤ CF) :
    |(∫ ω, F ω * ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
          (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2) ∂shigaCoinMeasure) -
      ∫ ω, F ω * ((shigaDiscMart γ u₀ b h M_h n φ mt ω) ^ 2 -
          (shigaDiscMart γ u₀ b h M_h n φ ms ω) ^ 2) ∂shigaCoinMeasure| ≤
      CF * (∫ ω, |(shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
          (shigaDiscMart γ u₀ b h M_h n φ mt ω) ^ 2| ∂shigaCoinMeasure +
        ∫ ω, |(shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2 -
          (shigaDiscMart γ u₀ b h M_h n φ ms ω) ^ 2| ∂shigaCoinMeasure) := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF (fun _ ↦ false))
  obtain ⟨hmCt, CCt, hCCt⟩ :=
    measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n φ t
  obtain ⟨hmCs, CCs, hCCs⟩ :=
    measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n φ s
  have hmDt := (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ mt).measurable
  have hmDs := (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ ms).measurable
  obtain ⟨CDt, hCDt⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ mt
  obtain ⟨CDs, hCDs⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ ms
  have hCt2 := shiga_integrable_sq_of_bdd hmCt hCCt
  have hCs2 := shiga_integrable_sq_of_bdd hmCs hCCs
  have hDt2 := shiga_integrable_sq_of_bdd hmDt hCDt
  have hDs2 := shiga_integrable_sq_of_bdd hmDs hCDs
  have hdt_abs := (shiga_integrable_sub hCt2 hDt2).abs
  have hds_abs := (shiga_integrable_sub hCs2 hDs2).abs
  refine (shiga_abs_integral_mul_sub_le hFm hCF (shiga_integrable_sub hCt2 hCs2)
    (shiga_integrable_sub hDt2 hDs2)).trans (mul_le_mul_of_nonneg_left ?_ hCF0)
  rw [← integral_add hdt_abs hds_abs]
  refine integral_mono
    (shiga_integrable_sub (shiga_integrable_sub hCt2 hCs2)
      (shiga_integrable_sub hDt2 hDs2)).abs
    (shiga_integrable_add hdt_abs hds_abs) fun ω ↦ ?_
  have hrew : ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
        (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2) -
      ((shigaDiscMart γ u₀ b h M_h n φ mt ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ ms ω) ^ 2) =
      ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ mt ω) ^ 2) -
      ((shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ ms ω) ^ 2) := by ring
  rw [hrew]; exact abs_sub _ _

end BracketAux

section QuadraticVariationPinch

/-- Pre-limit lower quadratic-variation pinch: for every fixed cutoff `K` and nonnegative bounded
past test functionals `F n`, the finite-mode bracket sum is asymptotically bounded above by
`E[F_n * ((M_t)^2 - (M_s)^2)]`. -/
theorem eventually_integral_mul_shigaCanMart_sq_sub_ge
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t)
    {F : ℕ → ShigaCoin → ℝ} {CF : ℝ}
    (hF : ∀ n, FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) (F n))
    (hF_nn : ∀ n ω, 0 ≤ F n ω) (hCF : ∀ n ω, |F n ω| ≤ CF)
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∫ ω, F n ω *
        (∑ k ∈ range K,
            ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume +
         ∑ k ∈ range K,
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
        ∂shigaCoinMeasure ≤
      ∫ ω, F n ω *
        ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
          (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2)
        ∂shigaCoinMeasure + ε := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0 (fun _ ↦ false))
  set T : ℕ := ⌈(t : ℝ)⌉₊
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  have hmt_lim := tendsto_integral_abs_shigaCanMart_sq_sub_shigaDiscMart_sq hγ₁ hγ₂ hu₀_cont
    hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp t
  have hms_lim := tendsto_integral_abs_shigaCanMart_sq_sub_shigaDiscMart_sq hγ₁ hγ₂ hu₀_cont
    hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp s
  have hA_lim : Tendsto (fun n ↦ ∑ k ∈ range K,
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 -
          ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
        ∂shigaCoinMeasure) atTop (𝓝 0) :=
    shiga_tendsto_finset_sum_zero (range K) fun k _ ↦
      tendsto_riemannSum_shigaDiscA_sq_sub_modeB_sq hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
        b hh_meas hh_summ hh_sum hφ hsupp hst T htT k
  have hB_lim : Tendsto (fun n ↦ ∑ k ∈ range K,
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
          ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
        ∂shigaCoinMeasure) atTop (𝓝 0) :=
    shiga_tendsto_finset_sum_zero (range K) fun k _ ↦
      tendsto_riemannSum_shigaDiscB_sq_sub_modeH_sq hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
        b hh_meas hh_summ hh_sum hφ hsupp hst T htT k
  have herr_lim : Tendsto (fun n ↦ CF * ((∫ ω, |(shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ
          (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω) ^ 2|
          ∂shigaCoinMeasure +
      ∫ ω, |(shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ
          (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1) ω) ^ 2|
          ∂shigaCoinMeasure) +
      ((∑ k ∈ range K, ∫ ω,
          |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 -
          ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
        ∂shigaCoinMeasure) +
       ∑ k ∈ range K, ∫ ω,
          |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
          ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
        ∂shigaCoinMeasure))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((hmt_lim.add hms_lim).add (hA_lim.add hB_lim)).const_mul CF
  filter_upwards [eventually_ge_atTop K, herr_lim.eventually (gt_mem_nhds hε)] with n hKn herr_lt
  set ms : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1
  set mt : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1
  set δ : ℝ := shigaStepSize b M_h n
  have hms_le : ms ≤ mt := Nat.add_le_add_right (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) (Nat.cast_nonneg _))) 1
  have hKn1 : K ≤ n + 1 := hKn.trans (Nat.le_succ n)
  have hdisc_qv := integral_mul_shigaDiscMart_sq_sub γ u₀ b h M_h n φ hms_le (hF n) (hCF n)
  have hA2_int : ∀ j k, Integrable (fun ω ↦ (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2)
      shigaCoinMeasure := fun j k ↦ by
    obtain ⟨C, hC⟩ := exists_abs_le_shigaDiscA γ u₀ b h M_h n φ j k
    exact shiga_integrable_sq_of_bdd
      (factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ le_rfl k).measurable hC
  have hB2_int : ∀ j k, Integrable (fun ω ↦ (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
      shigaCoinMeasure := fun j k ↦ by
    obtain ⟨C, hC⟩ := exists_abs_le_shigaDiscB γ u₀ b h M_h n φ j k
    exact shiga_integrable_sq_of_bdd
      (factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ le_rfl k).measurable hC
  have hMB_int : ∀ k, Integrable (fun ω ↦
      ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
      shigaCoinMeasure := fun k ↦
    integrable_setIntegral_canMode_prefix hu₀_cont hu₀_nn b hh_meas hh_bdd T htT n
      fun u _ ω₁ ω₂ hU ↦ by
        rw [shigaCanModeB_def, shigaCanModeB_def]
        congr 1; exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hU y])
  have hMH_int : ∀ k, Integrable (fun ω ↦
      ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
      shigaCoinMeasure := fun k ↦
    integrable_setIntegral_canMode_prefix hu₀_cont hu₀_nn b hh_meas hh_bdd T htT n
      fun u _ ω₁ ω₂ hU ↦ by
        rw [shigaCanModeH_def, shigaCanModeH_def]
        congr 1; exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hU y])
  have hdisc_ge :
      ∫ ω, F n ω * (∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
          ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure ≤
      ∫ ω, F n ω * ((shigaDiscMart γ u₀ b h M_h n φ mt ω) ^ 2 -
          (shigaDiscMart γ u₀ b h M_h n φ ms ω) ^ 2) ∂shigaCoinMeasure := by
    rw [hdisc_qv]
    have hstep_int : ∀ j, Integrable (fun ω ↦ F n ω *
        (∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
         ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2))
        shigaCoinMeasure := fun j ↦
      shiga_integrable_mul_of_bdd (hF n).measurable (hCF n)
        (shiga_integrable_add (integrable_finsetSum _ fun k _ ↦ hA2_int j k)
          (integrable_finsetSum _ fun k _ ↦ hB2_int j k))
    have hstep_intK : ∀ j, Integrable (fun ω ↦ F n ω *
        (∑ k ∈ range K, (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
         ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2))
        shigaCoinMeasure := fun j ↦
      shiga_integrable_mul_of_bdd (hF n).measurable (hCF n)
        (shiga_integrable_add (integrable_finsetSum _ fun k _ ↦ hA2_int j k)
          (integrable_finsetSum _ fun k _ ↦ hB2_int j k))
    have hrew_lhs : ∫ ω, F n ω * (∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
          ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure =
        ∑ j ∈ Finset.Ico ms mt, δ * ∫ ω, F n ω *
          (∑ k ∈ range K, (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
           ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
          ∂shigaCoinMeasure := by
      have hswap : ∀ ω, F n ω * (∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
              δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
            ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
              δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) =
          ∑ j ∈ Finset.Ico ms mt, δ * (F n ω *
            (∑ k ∈ range K, (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
             ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)) := fun ω ↦ by
        rw [Finset.sum_comm (s := range K) (t := Finset.Ico ms mt),
          Finset.sum_comm (s := range K) (t := Finset.Ico ms mt),
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      simp_rw [hswap]
      rw [integral_finsetSum _ fun j _ ↦ (hstep_intK j).const_mul δ]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [hrew_lhs]
    refine Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (integral_mono (hstep_intK j) (hstep_int j) fun ω ↦
        mul_le_mul_of_nonneg_left (add_le_add
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKn1)
            fun _ _ _ ↦ sq_nonneg _)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKn1)
            fun _ _ _ ↦ sq_nonneg _))
          (hF_nn n ω)) (shigaStepSize_pos b M_h n).le
  have hM_err := abs_integral_mul_canMart_sq_sub_discMart_sq_le (γ := γ) hu₀_cont hu₀_nn b
    hh_meas hh_bdd n φ s t ms mt (hF n).measurable (hCF n)
  have hR_err : |∫ ω, F n ω * (∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
          ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure -
      ∫ ω, F n ω * (∑ k ∈ range K, ∫ r in Set.Ioc s t,
            (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume +
          ∑ k ∈ range K, ∫ r in Set.Ioc s t,
            (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) ∂shigaCoinMeasure| ≤
      CF * ((∑ k ∈ range K, ∫ ω, |∑ j ∈ Finset.Ico ms mt,
              δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 -
            ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
          ∂shigaCoinMeasure) +
        ∑ k ∈ range K, ∫ ω, |∑ j ∈ Finset.Ico ms mt,
              δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
          ∂shigaCoinMeasure) := by
    have hD1 : Integrable (fun ω ↦ ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
        δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2) shigaCoinMeasure :=
      integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun j _ ↦ (hA2_int j k).const_mul δ
    have hD2 : Integrable (fun ω ↦ ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
        δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) shigaCoinMeasure :=
      integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun j _ ↦ (hB2_int j k).const_mul δ
    have hC1 : Integrable (fun ω ↦ ∑ k ∈ range K,
        ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
        shigaCoinMeasure := integrable_finsetSum _ fun k _ ↦ hMB_int k
    have hC2 : Integrable (fun ω ↦ ∑ k ∈ range K,
        ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
        shigaCoinMeasure := integrable_finsetSum _ fun k _ ↦ hMH_int k
    have hsub := shiga_abs_integral_mul_sub_le (hF n).measurable (hCF n)
      (shiga_integrable_add hD1 hD2) (shiga_integrable_add hC1 hC2)
    refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hCF0)
    have hdiffA : ∀ k, Integrable (fun ω ↦ |∑ j ∈ Finset.Ico ms mt,
        δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 -
        ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|)
        shigaCoinMeasure := fun k ↦
      (shiga_integrable_sub
        (integrable_finsetSum _ fun j _ ↦ (hA2_int j k).const_mul δ) (hMB_int k)).abs
    have hdiffB : ∀ k, Integrable (fun ω ↦ |∑ j ∈ Finset.Ico ms mt,
        δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
        ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|)
        shigaCoinMeasure := fun k ↦
      (shiga_integrable_sub
        (integrable_finsetSum _ fun j _ ↦ (hB2_int j k).const_mul δ) (hMH_int k)).abs
    have hsumA : Integrable (fun ω ↦ ∑ k ∈ range K, |∑ j ∈ Finset.Ico ms mt,
        δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 -
        ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|)
        shigaCoinMeasure := integrable_finsetSum _ fun k _ ↦ hdiffA k
    have hsumB : Integrable (fun ω ↦ ∑ k ∈ range K, |∑ j ∈ Finset.Ico ms mt,
        δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
        ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|)
        shigaCoinMeasure := integrable_finsetSum _ fun k _ ↦ hdiffB k
    rw [← integral_finsetSum (range K) fun k _ ↦ hdiffA k,
      ← integral_finsetSum (range K) fun k _ ↦ hdiffB k, ← integral_add hsumA hsumB]
    refine integral_mono
      (shiga_integrable_sub (shiga_integrable_add hD1 hD2)
        (shiga_integrable_add hC1 hC2)).abs
      (shiga_integrable_add hsumA hsumB) fun ω ↦ ?_
    have hrew : ((∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2) +
          (∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)) -
        ((∑ k ∈ range K, ∫ r in Set.Ioc s t,
            (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) +
          (∑ k ∈ range K, ∫ r in Set.Ioc s t,
            (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)) =
        (∑ k ∈ range K, (∑ j ∈ Finset.Ico ms mt,
              δ * (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 -
            ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)) +
          ∑ k ∈ range K, (∑ j ∈ Finset.Ico ms mt,
              δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    rw [hrew]
    exact (abs_add_le _ _).trans
      (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  have h1 := (abs_sub_le_iff.1 hM_err).2
  have h2 := (abs_sub_le_iff.1 hR_err).2
  linarith

/-- Pre-limit upper quadratic-variation pinch: for every `ε > 0` and nonnegative bounded past test
functionals `F n`, there exists a finite mode cutoff `K` such that asymptotically
`E[F_n * ((M_t)^2 - (M_s)^2)] ≤ E[F_n * (∫ canQuad + ∑_{k < K} ∫ (modeH k)^2)] + ε`. -/
theorem eventually_integral_mul_shigaCanMart_sq_sub_le
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t)
    {F : ℕ → ShigaCoin → ℝ} {CF : ℝ}
    (hF : ∀ n, FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) (F n))
    (hF_nn : ∀ n ω, 0 ≤ F n ω) (hCF : ∀ n ω, |F n ω| ≤ CF)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n in atTop,
      ∫ ω, F n ω *
        ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
          (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2)
        ∂shigaCoinMeasure ≤
      ∫ ω, F n ω *
        (∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume +
         ∑ k ∈ range K,
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
        ∂shigaCoinMeasure + ε := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0 (fun _ ↦ false))
  have hγ0 : 0 < γ := by linarith
  set T : ℕ := ⌈(t : ℝ)⌉₊
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  obtain ⟨Cφ, hCφ0, hCφ⟩ :=
    exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport hφ.continuous hsupp
  have hPφ_bd : ∀ n y,
      |shigaHeatFlow (shigaStepSize b M_h n) φ y| ≤ Cφ * exp (-|y|) := fun n y ↦
    hCφ (shigaStepSize b M_h n)
      ⟨(shigaStepSize_pos b M_h n).le, shigaStepSize_le_one b M_h n⟩ y
  obtain ⟨CU, hCU0, hCU⟩ := shigaDiscU_sq_exp_L1_bound hγ₁ hγ₂ hu₀_cont hu₀_nn
    hu₀_tem b hh_meas hh_summ hh_sum (T + 1)
  obtain ⟨CDQ, hCDQ0, hCDQ⟩ := shigaDiscQuad_L1_bound hγ₁ hγ₂ hu₀_cont hu₀_nn
    hu₀_tem b hh_meas hh_summ hh_sum hφ.continuous hsupp (T + 1)
  set Ctail : ℝ := CF * (t : ℝ) * Cφ ^ 2 * CU
  have htail_lim := tendsto_integral_tail_h_sq_exp hh_meas hh_summ hh_sum
  have htail_ev : ∀ᶠ K in atTop,
      Ctail * (∫ y : ℝ, ((∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2) * exp (-|y|)) <
        ε / 2 := by
    have hmul : Tendsto (fun K ↦ Ctail *
        ∫ y : ℝ, ((∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2) * exp (-|y|))
        atTop (𝓝 0) := by simpa only [mul_zero] using htail_lim.const_mul Ctail
    exact hmul.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨K, hK_tail⟩ := htail_ev.exists
  refine ⟨K, ?_⟩
  have hmt_lim := tendsto_integral_abs_shigaCanMart_sq_sub_shigaDiscMart_sq hγ₁ hγ₂ hu₀_cont
    hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp t
  have hms_lim := tendsto_integral_abs_shigaCanMart_sq_sub_shigaDiscMart_sq hγ₁ hγ₂ hu₀_cont
    hu₀_nn hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp s
  have hQ_lim := tendsto_riemannSum_shigaDiscQuad_sub_canQuad hγ₁ hγ₂ hu₀_cont hu₀_nn
    hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp hst T htT
  have hB_lim : Tendsto (fun n ↦ ∑ k ∈ range K,
      ∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
              (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
            shigaStepSize b M_h n * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
          ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
        ∂shigaCoinMeasure) atTop (𝓝 0) :=
    shiga_tendsto_finset_sum_zero (range K) fun k _ ↦
      tendsto_riemannSum_shigaDiscB_sq_sub_modeH_sq hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
        b hh_meas hh_summ hh_sum hφ hsupp hst T htT k
  have hpow_lim : Tendsto (fun n : ℕ ↦
      CF * (t : ℝ) * CDQ * (4 * (2 : ℝ)⁻¹ ^ (n / 2))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.2 fun m ↦ ⟨2 * m, fun n hn ↦ by omega⟩
    have hgeom : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [Function.comp_def, mul_zero] using
      ((hgeom.comp hdiv).const_mul 4).const_mul (CF * (t : ℝ) * CDQ)
  have herr_lim : Tendsto (fun n ↦
      CF * ((∫ ω, |(shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
          (shigaDiscMart γ u₀ b h M_h n φ
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1) ω) ^ 2|
            ∂shigaCoinMeasure +
        ∫ ω, |(shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2 -
          (shigaDiscMart γ u₀ b h M_h n φ
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1) ω) ^ 2|
            ∂shigaCoinMeasure) +
        (∫ ω, |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
                (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
              shigaStepSize b M_h n * shigaDiscQuad γ u₀ b h M_h n φ j ω -
            ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume|
            ∂shigaCoinMeasure +
         ∑ k ∈ range K, ∫ ω,
            |∑ j ∈ Finset.Ico (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
                (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1),
              shigaStepSize b M_h n * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
          ∂shigaCoinMeasure)) +
      CF * (t : ℝ) * CDQ * (4 * (2 : ℝ)⁻¹ ^ (n / 2))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (((hmt_lim.add hms_lim).add (hQ_lim.add hB_lim)).const_mul CF).add hpow_lim
  filter_upwards [eventually_ge_atTop K, herr_lim.eventually (gt_mem_nhds (half_pos hε))] with
    n hKn herr_lt
  set N : ℕ := shigaStepsPerUnit b M_h n
  set ms : ℕ := ⌊(N : ℝ) * (s : ℝ)⌋₊ + 1
  set mt : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊ + 1
  set δ : ℝ := shigaStepSize b M_h n
  have hms_le : ms ≤ mt := Nat.add_le_add_right (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) (Nat.cast_nonneg _))) 1
  have hKn1 : K ≤ n + 1 := hKn.trans (Nat.le_succ n)
  have hcard_δ : ((mt - ms : ℕ) : ℝ) * δ ≤ (t : ℝ) := by
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)).ne'
    have hsub_le : mt - ms ≤ ⌊(N : ℝ) * (t : ℝ)⌋₊ := by dsimp only [mt, ms]; omega
    have hfl : (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) * (t : ℝ) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2)
    calc ((mt - ms : ℕ) : ℝ) * δ ≤ (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hsub_le) (shigaStepSize_pos b M_h n).le
      _ ≤ ((N : ℝ) * (t : ℝ)) * δ :=
          mul_le_mul_of_nonneg_right hfl (shigaStepSize_pos b M_h n).le
      _ = ((N : ℝ) * δ) * (t : ℝ) := by ring
      _ = (t : ℝ) := by
          dsimp only [δ]; rw [shigaStepSize_eq_inv, mul_inv_cancel₀ hNne, one_mul]
  have hdisc_qv := integral_mul_shigaDiscMart_sq_sub γ u₀ b h M_h n φ hms_le (hF n) (hCF n)
  have hA2_int : ∀ j k, Integrable (fun ω ↦ (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2)
      shigaCoinMeasure := fun j k ↦ by
    obtain ⟨C, hC⟩ := exists_abs_le_shigaDiscA γ u₀ b h M_h n φ j k
    exact shiga_integrable_sq_of_bdd
      (factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ le_rfl k).measurable hC
  have hB2_int : ∀ j k, Integrable (fun ω ↦ (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
      shigaCoinMeasure := fun j k ↦ by
    obtain ⟨C, hC⟩ := exists_abs_le_shigaDiscB γ u₀ b h M_h n φ j k
    exact shiga_integrable_sq_of_bdd
      (factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ le_rfl k).measurable hC
  have hDQ_int : ∀ j, Integrable (shigaDiscQuad γ u₀ b h M_h n φ j)
      shigaCoinMeasure := fun j ↦
    integrable_comp_shigaDiscU γ u₀ b h M_h n j fun f ↦
      ∫ y : ℝ, (f y) ^ (2 * γ) * (shigaHeatFlow δ φ y) ^ 2
  have hU2_int : ∀ j, Integrable (fun ω ↦
      ∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|))
      shigaCoinMeasure := fun j ↦
    integrable_comp_shigaDiscU γ u₀ b h M_h n j fun f ↦ ∫ y : ℝ, (f y) ^ 2 * exp (-|y|)
  have hCQ_int : Integrable (fun ω ↦
      ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) shigaCoinMeasure :=
    integrable_setIntegral_canMode_prefix hu₀_cont hu₀_nn b hh_meas hh_bdd T htT n
      fun u _ ω₁ ω₂ hU ↦ by
        rw [shigaCanQuad_def, shigaCanQuad_def]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hU y])
  have hMH_int : ∀ k, Integrable (fun ω ↦
      ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
      shigaCoinMeasure := fun k ↦
    integrable_setIntegral_canMode_prefix hu₀_cont hu₀_nn b hh_meas hh_bdd T htT n
      fun u _ ω₁ ω₂ hU ↦ by
        rw [shigaCanModeH_def, shigaCanModeH_def]
        congr 1; exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hU y])
  set thK : ℝ :=
    ∫ y : ℝ, ((∑' k, (h k y) ^ 2) - ∑ k ∈ range K, (h k y) ^ 2) * exp (-|y|)
  have hthK0 : 0 ≤ thK := integral_nonneg fun y ↦ mul_nonneg
    (sub_nonneg.2 ((hh_summ y).sum_le_tsum (range K) fun _ _ ↦ sq_nonneg _)) (exp_pos _).le
  have hdisc_le :
      ∫ ω, F n ω * ((shigaDiscMart γ u₀ b h M_h n φ mt ω) ^ 2 -
          (shigaDiscMart γ u₀ b h M_h n φ ms ω) ^ 2) ∂shigaCoinMeasure ≤
      ∫ ω, F n ω * (∑ j ∈ Finset.Ico ms mt, δ * shigaDiscQuad γ u₀ b h M_h n φ j ω +
          ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure +
      CF * (t : ℝ) * CDQ * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) + Ctail * thK := by
    rw [hdisc_qv]
    have hstep_le : ∀ j ∈ Finset.Ico ms mt,
        δ * ∫ ω, F n ω *
          (∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
            ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
          ∂shigaCoinMeasure ≤
        δ * ∫ ω, F n ω * (shigaDiscQuad γ u₀ b h M_h n φ j ω +
            ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure +
        δ * (CF * CDQ * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) + CF * Cφ ^ 2 * CU * thK) := by
      intro j hj
      have hjT : j ≤ (T + 1) * shigaStepsPerUnit b M_h n :=
        (Finset.mem_Ico.1 hj).2.le.trans (floor_succ_le_mul_stepsPerUnit b M_h htT n)
      have hL := shiga_integrable_mul_of_bdd (hF n).measurable (hCF n)
        (shiga_integrable_add (integrable_finsetSum (range (n + 1)) fun k _ ↦ hA2_int j k)
          (integrable_finsetSum (range (n + 1)) fun k _ ↦ hB2_int j k))
      have hR1 := shiga_integrable_mul_of_bdd (hF n).measurable (hCF n)
        (shiga_integrable_add (hDQ_int j) (integrable_finsetSum (range K) fun k _ ↦ hB2_int j k))
      have hR2 := (hDQ_int j).const_mul (CF * (4 * (2 : ℝ)⁻¹ ^ (n / 2)))
      have hR3 := (hU2_int j).const_mul (CF * Cφ ^ 2 * thK)
      have hpt : ∀ ω, F n ω *
            (∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
              ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ≤
          F n ω * (shigaDiscQuad γ u₀ b h M_h n φ j ω +
            ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) +
          (CF * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) * shigaDiscQuad γ u₀ b h M_h n φ j ω +
            CF * Cφ ^ 2 * thK *
              (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|))) :=
        fun ω ↦ by
        have hF_le : F n ω ≤ CF := (le_abs_self _).trans (hCF n ω)
        have hA := sum_sq_shigaDiscA_le_one_add_mul_quad hγ0 hu₀_cont hu₀_nn b hh_meas hh_bdd
          hφ.continuous hsupp n j ω
        have hB_split : ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 =
            ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 +
            ∑ k ∈ Finset.Ico K (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 :=
          (Finset.sum_range_add_sum_Ico _ hKn1).symm
        have hB_tail := sum_Ico_sq_shigaDiscB_le (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_summ
          hh_sum hφ.continuous hsupp hCφ0 hPφ_bd hKn1 j ω
        have hDQ_nn := shigaDiscQuad_nonneg (γ := γ) hu₀_nn b hh_bdd n φ j ω
        have hU2_nn : 0 ≤ ∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|) :=
          integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le
        have h1 : F n ω *
              ((4 * (2 : ℝ)⁻¹ ^ (n / 2)) * shigaDiscQuad γ u₀ b h M_h n φ j ω) ≤
            CF * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) * shigaDiscQuad γ u₀ b h M_h n φ j ω := by
          rw [mul_assoc CF]
          exact mul_le_mul_of_nonneg_right hF_le
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ)⁻¹ ^ (n / 2)) hDQ_nn)
        have h2 : F n ω * (Cφ ^ 2 *
              (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|)) * thK) ≤
            CF * Cφ ^ 2 * thK *
              (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|)) := by
          have hr : CF * Cφ ^ 2 * thK *
              (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|)) =
              CF * (Cφ ^ 2 *
                (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|)) * thK) := by
            ring
          rw [hr]
          exact mul_le_mul_of_nonneg_right hF_le
            (mul_nonneg (mul_nonneg (sq_nonneg _) hU2_nn) hthK0)
        have hsum := mul_le_mul_of_nonneg_left
          (add_le_add hA (hB_split ▸ add_le_add le_rfl hB_tail)) (hF_nn n ω)
        linarith
      have hint_le : ∫ ω, F n ω *
            (∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
              ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
            ∂shigaCoinMeasure ≤
          ∫ ω, F n ω * (shigaDiscQuad γ u₀ b h M_h n φ j ω +
            ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure +
          (CF * CDQ * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) + CF * Cφ ^ 2 * CU * thK) := by
        calc _ ≤ ∫ ω, (F n ω * (shigaDiscQuad γ u₀ b h M_h n φ j ω +
                ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) +
              (CF * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) * shigaDiscQuad γ u₀ b h M_h n φ j ω +
                CF * Cφ ^ 2 * thK *
                  (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|))))
              ∂shigaCoinMeasure :=
            integral_mono hL (shiga_integrable_add hR1 (shiga_integrable_add hR2 hR3)) hpt
          _ = (∫ ω, F n ω * (shigaDiscQuad γ u₀ b h M_h n φ j ω +
                ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
                ∂shigaCoinMeasure) +
              (CF * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) *
                ∫ ω, shigaDiscQuad γ u₀ b h M_h n φ j ω ∂shigaCoinMeasure +
               CF * Cφ ^ 2 * thK *
                ∫ ω, (∫ y : ℝ, (shigaDiscU γ u₀ b h M_h n j ω y) ^ 2 * exp (-|y|))
                  ∂shigaCoinMeasure) := by
              rw [integral_add hR1 (shiga_integrable_add hR2 hR3), integral_add hR2 hR3,
                integral_const_mul, integral_const_mul]
          _ ≤ _ := by
              refine add_le_add le_rfl (add_le_add ?_ ?_)
              · have h1 := mul_le_mul_of_nonneg_left (hCDQ n j hjT)
                  (mul_nonneg hCF0 (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ)⁻¹ ^ (n / 2)))
                linarith
              · have h2 := mul_le_mul_of_nonneg_left (hCU n j hjT)
                  (mul_nonneg (mul_nonneg hCF0 (sq_nonneg Cφ)) hthK0)
                linarith
      calc δ * ∫ ω, F n ω *
              (∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
                ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
              ∂shigaCoinMeasure
          ≤ δ * ((∫ ω, F n ω * (shigaDiscQuad γ u₀ b h M_h n φ j ω +
                ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
                ∂shigaCoinMeasure) +
              (CF * CDQ * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) + CF * Cφ ^ 2 * CU * thK)) :=
            mul_le_mul_of_nonneg_left hint_le (shigaStepSize_pos b M_h n).le
        _ = _ := by ring
    have hrew_rhs : ∑ j ∈ Finset.Ico ms mt, δ * ∫ ω, F n ω *
            (shigaDiscQuad γ u₀ b h M_h n φ j ω +
              ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
            ∂shigaCoinMeasure =
        ∫ ω, F n ω * (∑ j ∈ Finset.Ico ms mt, δ * shigaDiscQuad γ u₀ b h M_h n φ j ω +
            ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
              δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure := by
      have hterm : ∀ j ∈ Finset.Ico ms mt, Integrable (fun ω ↦ δ * (F n ω *
          (shigaDiscQuad γ u₀ b h M_h n φ j ω +
            ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2))) shigaCoinMeasure :=
        fun j _ ↦ (shiga_integrable_mul_of_bdd (hF n).measurable (hCF n)
          (shiga_integrable_add (hDQ_int j)
            (integrable_finsetSum _ fun k _ ↦ hB2_int j k))).const_mul δ
      have h1 : ∑ j ∈ Finset.Ico ms mt, δ * ∫ ω, F n ω *
              (shigaDiscQuad γ u₀ b h M_h n φ j ω +
                ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
              ∂shigaCoinMeasure =
          ∑ j ∈ Finset.Ico ms mt, ∫ ω, δ * (F n ω *
              (shigaDiscQuad γ u₀ b h M_h n φ j ω +
                ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2))
              ∂shigaCoinMeasure :=
        Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
      rw [h1, ← integral_finsetSum _ hterm]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Finset.sum_comm (s := range K) (t := Finset.Ico ms mt), ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]; ring
    calc ∑ j ∈ Finset.Ico ms mt, δ * ∫ ω, F n ω *
            (∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
             ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
            ∂shigaCoinMeasure
        ≤ ∑ j ∈ Finset.Ico ms mt, (δ * ∫ ω, F n ω *
              (shigaDiscQuad γ u₀ b h M_h n φ j ω +
                ∑ k ∈ range K, (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)
              ∂shigaCoinMeasure +
            δ * (CF * CDQ * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) + CF * Cφ ^ 2 * CU * thK)) :=
          Finset.sum_le_sum hstep_le
      _ = (∫ ω, F n ω *
              (∑ j ∈ Finset.Ico ms mt, δ * shigaDiscQuad γ u₀ b h M_h n φ j ω +
                ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
                  δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure) +
            (((mt - ms : ℕ) : ℝ) * δ) *
              (CF * CDQ * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) + CF * Cφ ^ 2 * CU * thK) := by
          rw [Finset.sum_add_distrib, hrew_rhs, ← Finset.sum_mul, Finset.sum_const,
            Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (∫ ω, F n ω *
              (∑ j ∈ Finset.Ico ms mt, δ * shigaDiscQuad γ u₀ b h M_h n φ j ω +
                ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
                  δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure) +
            (t : ℝ) * (CF * CDQ * (4 * (2 : ℝ)⁻¹ ^ (n / 2)) + CF * Cφ ^ 2 * CU * thK) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard_δ (by positivity))
      _ = _ := by dsimp only [Ctail]; ring
  have hM_err := abs_integral_mul_canMart_sq_sub_discMart_sq_le (γ := γ) hu₀_cont hu₀_nn b
    hh_meas hh_bdd n φ s t ms mt (hF n).measurable (hCF n)
  have hR_err : |∫ ω, F n ω *
          (∑ j ∈ Finset.Ico ms mt, δ * shigaDiscQuad γ u₀ b h M_h n φ j ω +
            ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
              δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure -
      ∫ ω, F n ω * (∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume +
          ∑ k ∈ range K, ∫ r in Set.Ioc s t,
            (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) ∂shigaCoinMeasure| ≤
      CF * (∫ ω, |∑ j ∈ Finset.Ico ms mt, δ * shigaDiscQuad γ u₀ b h M_h n φ j ω -
            ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume|
            ∂shigaCoinMeasure +
        ∑ k ∈ range K, ∫ ω, |∑ j ∈ Finset.Ico ms mt,
              δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|
          ∂shigaCoinMeasure) := by
    have hD1 : Integrable (fun ω ↦ ∑ j ∈ Finset.Ico ms mt,
        δ * shigaDiscQuad γ u₀ b h M_h n φ j ω) shigaCoinMeasure :=
      integrable_finsetSum _ fun j _ ↦ (hDQ_int j).const_mul δ
    have hD2 : Integrable (fun ω ↦ ∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
        δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) shigaCoinMeasure :=
      integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun j _ ↦ (hB2_int j k).const_mul δ
    have hC2 : Integrable (fun ω ↦ ∑ k ∈ range K,
        ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
        shigaCoinMeasure := integrable_finsetSum _ fun k _ ↦ hMH_int k
    have hsub := shiga_abs_integral_mul_sub_le (hF n).measurable (hCF n)
      (shiga_integrable_add hD1 hD2) (shiga_integrable_add hCQ_int hC2)
    refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hCF0)
    have hdiffQ : Integrable (fun ω ↦ |∑ j ∈ Finset.Ico ms mt,
        δ * shigaDiscQuad γ u₀ b h M_h n φ j ω -
        ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume|)
        shigaCoinMeasure := (shiga_integrable_sub hD1 hCQ_int).abs
    have hdiffB : ∀ k, Integrable (fun ω ↦ |∑ j ∈ Finset.Ico ms mt,
        δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
        ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|)
        shigaCoinMeasure := fun k ↦
      (shiga_integrable_sub
        (integrable_finsetSum _ fun j _ ↦ (hB2_int j k).const_mul δ) (hMH_int k)).abs
    have hsumB : Integrable (fun ω ↦ ∑ k ∈ range K, |∑ j ∈ Finset.Ico ms mt,
        δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
        ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume|)
        shigaCoinMeasure := integrable_finsetSum _ fun k _ ↦ hdiffB k
    rw [← integral_finsetSum (range K) fun k _ ↦ hdiffB k, ← integral_add hdiffQ hsumB]
    refine integral_mono
      (shiga_integrable_sub (shiga_integrable_add hD1 hD2)
        (shiga_integrable_add hCQ_int hC2)).abs
      (shiga_integrable_add hdiffQ hsumB) fun ω ↦ ?_
    have hrew : ((∑ j ∈ Finset.Ico ms mt, δ * shigaDiscQuad γ u₀ b h M_h n φ j ω) +
          (∑ k ∈ range K, ∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2)) -
        ((∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) +
          (∑ k ∈ range K, ∫ r in Set.Ioc s t,
            (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)) =
        (∑ j ∈ Finset.Ico ms mt, δ * shigaDiscQuad γ u₀ b h M_h n φ j ω -
          ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) +
        ∑ k ∈ range K, (∑ j ∈ Finset.Ico ms mt,
            δ * (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2 -
          ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  have h1 := (abs_sub_le_iff.1 hM_err).1
  have h2 := (abs_sub_le_iff.1 hR_err).1
  linarith

end QuadraticVariationPinch

end ProbabilityTheory.Shiga
