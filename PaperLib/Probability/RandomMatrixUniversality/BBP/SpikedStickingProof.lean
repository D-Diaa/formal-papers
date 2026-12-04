module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedEnsemble

import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceEdgeBound
import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceIsotropicLaw
import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceNormBound
import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeGreenComparison
import PaperLib.Probability.RandomMatrixUniversality.BBP.FredholmKernel
import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedSecularCore
import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedSticking

/-!
# Unspiked and Subcritical Tracy--Widom Edge Universality for Spiked Ensembles

This module proves Clause 1 of the Johnstone--Baik--Ben Arous--Péché spiked sample covariance
universality theorem: for any real (`β = 1`, GOE) or complex (`β = 2`, GUE) sample covariance data
ensemble with `pDim n / n → γ > 0`, eventually orthonormal spike directions `V n`, and either
`r = 0` or subcritical strictly decreasing spike strengths `-1 < θ j`, `θ 0 < bbpThreshold γ`,
the Airy-rescaled largest eigenvalue of `spikedSampleCov θ (V n) (X n)` converges in distribution
to `tracyWidomGOECdf` (real case) or `tracyWidomGUECdf` (complex case).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

section Helpers

private lemma mpUpperEdge_mono {a b : ℝ} (_ : 0 ≤ a) (hab : a ≤ b) :
    marchenkoPasturUpperEdge a ≤ marchenkoPasturUpperEdge b := by
  rw [marchenkoPasturUpperEdge_def, marchenkoPasturUpperEdge_def]
  have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hnn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  nlinarith

private lemma tendsto_natCast_rpow_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp tendsto_natCast_atTop_atTop |>.congr fun n ↦ by
    rw [Function.comp_apply, neg_neg]

private lemma tendsto_const_mul_rpow_neg (C : ℝ) {α : ℝ} (hα : α < 0) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ α) atTop (nhds 0) := by
  simpa only [mul_zero] using (tendsto_natCast_rpow_neg hα).const_mul C

private lemma rpow_le_of_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

private lemma rpow_mul_rpow {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) :=
  (Real.rpow_add (Nat.cast_pos.mpr hn) a b).symm

private lemma sqrt_mul_rpow {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) (a : ℝ) :
    Real.sqrt (C * (n : ℝ) ^ a) = Real.sqrt C * (n : ℝ) ^ (a / 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow ((n : ℝ) ^ a), ← Real.rpow_mul hn0.le,
    show a * (1 / 2) = a / 2 by ring]

private lemma eventually_const_mul_rpow_le {C : ℝ} {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h0 : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (a - b)) atTop (nhds 0) :=
    tendsto_const_mul_rpow_neg C (sub_neg.mpr hab)
  filter_upwards [eventually_ge_atTop 1, h0.eventually (ge_mem_nhds zero_lt_one)] with n hn1 hle
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn0.le b)
  rw [one_mul, mul_assoc, rpow_mul_rpow hn1, sub_add_cancel] at hmul
  exact hmul

private lemma norm_col_eq_one_of_conjTranspose_mul_self {p r : ℕ}
    {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1) (j : Fin r) :
    ‖WithLp.toLp 2 (fun i ↦ V i j)‖ = 1 := by
  have hent := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ (M j j).re) hV
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum] at hent
  have hsq : ‖WithLp.toLp 2 (fun i ↦ V i j)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hent
    have hmul : (star (V i j) * V i j).re = ‖V i j‖ ^ 2 := by
      rw [Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hmul.symm
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ V i j))]

private lemma measureReal_iUnion_fin_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (s : Fin K → Set Ω) :
    P.real (⋃ m : Fin K, s m) ≤ ∑ m : Fin K, P.real (s m) := by
  have hne : ∑ m : Fin K, P (s m) ≠ ∞ := ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
  calc P.real (⋃ m : Fin K, s m)
      ≤ (∑' m : Fin K, P (s m)).toReal :=
        ENNReal.toReal_mono (by rwa [tsum_fintype]) (measure_iUnion_le s)
    _ = (∑ m : Fin K, P (s m)).toReal := by rw [tsum_fintype]
    _ = ∑ m : Fin K, P.real (s m) := ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _

private lemma im_mpStieltjesScaled_le_edge_const {γMin γMax γn E η κ : ℝ}
    (hγMin : 0 < γMin) (hγ_lo : γMin ≤ γn) (hγ_hi : γn ≤ γMax)
    (hE_lo : (1 : ℝ) / 2 ≤ E) (hE_hi : E ≤ marchenkoPasturUpperEdge γMax + 1)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hκ : |E - marchenkoPasturUpperEdge γn| ≤ κ) :
    let w : ℂ := (E : ℂ) + (η : ℂ) * I
    (1 : ℝ) / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ marchenkoPasturUpperEdge γMax + 2 ∧
    (mpStieltjesScaled 1 γn w).im ≤
      (2 * (1 + (Real.sqrt γMin)⁻¹)) ^ 2 *
        Real.sqrt (2 * (marchenkoPasturUpperEdge γMax + 2)) * Real.sqrt (κ + η) := by
  intro w
  have hγn_pos : 0 < γn := hγMin.trans_le hγ_lo
  have hw_im : w.im = η := by simp [w]
  have hw_re : w.re = E := by simp [w]
  have hw_im_pos : 0 < w.im := by rw [hw_im]; exact hη_pos
  have hw_lo : (1 : ℝ) / 2 ≤ ‖w‖ := by
    calc (1 : ℝ) / 2 ≤ E := hE_lo
      _ = w.re := hw_re.symm
      _ ≤ ‖w‖ := Complex.re_le_norm w
  have hw_hi : ‖w‖ ≤ marchenkoPasturUpperEdge γMax + 2 := by
    have h1 : ‖w‖ ≤ E + η := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hη_pos.le, Complex.norm_I, mul_one]
    linarith
  refine ⟨hw_lo, hw_hi, ?_⟩
  have hm_norm : ‖mpStieltjesScaled 1 γn w‖ ≤ 2 * (1 + (Real.sqrt γMin)⁻¹) := by
    have h1 := norm_mpStieltjesScaled_le zero_lt_one hγn_pos hw_im_pos
    have hsqrt_inv : (Real.sqrt γn)⁻¹ ≤ (Real.sqrt γMin)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hγMin) (Real.sqrt_le_sqrt hγ_lo)
    have hdiv : (1 + (Real.sqrt γn)⁻¹) / ‖w‖ ≤ (1 + (Real.sqrt γMin)⁻¹) / ((1 : ℝ) / 2) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hw_lo
    exact h1.trans (hdiv.trans_eq (by ring))
  have haL_le : marchenkoPasturLowerEdge γn ≤ marchenkoPasturUpperEdge γMax := by
    have hL : marchenkoPasturLowerEdge γn ≤ marchenkoPasturUpperEdge γn := by
      rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
      nlinarith [Real.sqrt_nonneg γn]
    exact hL.trans (mpUpperEdge_mono hγn_pos.le hγ_hi)
  have hwaL : ‖w - (marchenkoPasturLowerEdge γn : ℂ)‖ ≤
      2 * (marchenkoPasturUpperEdge γMax + 2) := by
    have hL_nn : 0 ≤ marchenkoPasturLowerEdge γn := marchenkoPasturLowerEdge_nonneg γn
    calc ‖w - (marchenkoPasturLowerEdge γn : ℂ)‖
        ≤ ‖w‖ + ‖(marchenkoPasturLowerEdge γn : ℂ)‖ := norm_sub_le _ _
      _ = ‖w‖ + marchenkoPasturLowerEdge γn := by
          rw [Complex.norm_real, Real.norm_of_nonneg hL_nn]
      _ ≤ 2 * (marchenkoPasturUpperEdge γMax + 2) := by linarith
  have hwaU : ‖w - (marchenkoPasturUpperEdge γn : ℂ)‖ ≤ κ + η := by
    have hdecomp : w - (marchenkoPasturUpperEdge γn : ℂ) =
        ((E - marchenkoPasturUpperEdge γn : ℝ) : ℂ) + (η : ℂ) * I := by
      dsimp only [w]; push_cast; ring
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hη_pos.le, Complex.norm_I, mul_one]
    linarith
  have hD_le : ‖mpStabilityDenom 1 γn w‖ ≤
      Real.sqrt (2 * (marchenkoPasturUpperEdge γMax + 2)) * Real.sqrt (κ + η) := by
    have hD := norm_mpStabilityDenom zero_lt_one hγn_pos.le hw_im_pos
    simp only [one_pow, one_mul] at hD
    rw [hD, ← Real.sqrt_mul (by linarith [one_le_marchenkoPasturUpperEdge γMax] :
      0 ≤ 2 * (marchenkoPasturUpperEdge γMax + 2))]
    exact Real.sqrt_le_sqrt (mul_le_mul hwaL hwaU (norm_nonneg _)
      (by linarith [one_le_marchenkoPasturUpperEdge γMax]))
  calc (mpStieltjesScaled 1 γn w).im
      ≤ ‖mpStieltjesScaled 1 γn w‖ ^ 2 * ‖mpStabilityDenom 1 γn w‖ :=
        im_mpStieltjesScaled_le_mul_norm_denom zero_lt_one hγn_pos.le hw_im_pos
    _ ≤ (2 * (1 + (Real.sqrt γMin)⁻¹)) ^ 2 *
          (Real.sqrt (2 * (marchenkoPasturUpperEdge γMax + 2)) * Real.sqrt (κ + η)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm_norm 2) hD_le (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

private lemma aspectRatio_step_bounds {pDim : ℕ → ℕ} {γMin γMax : ℝ} {N₀ n : ℕ}
    (hγMin : 0 < γMin) (hN₀ : 1 ≤ N₀) (hn : N₀ ≤ n)
    (hγ_bounds : ∀ k ≥ 1, γMin ≤ (pDim k : ℝ) / k ∧ (pDim k : ℝ) / k ≤ γMax) :
    1 ≤ n ∧ (0 : ℝ) < n ∧ γMin ≤ (pDim n : ℝ) / n ∧
      (pDim n : ℝ) / n ≤ γMax ∧ 0 < (pDim n : ℝ) / n := by
  have hn1 : 1 ≤ n := hN₀.trans hn
  obtain ⟨hlo, hhi⟩ := hγ_bounds n hn1
  exact ⟨hn1, Nat.cast_pos.mpr hn1, hlo, hhi, hγMin.trans_le hlo⟩

private lemma tendsto_spiked_edge_count_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {pDim : ℕ → ℕ}
    {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γ γMin γMax : ℝ} (hγ : 0 < γ) (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let E := marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
        s * marchenkoPasturEdgeScale ((pDim n : ℝ) / n) * (n : ℝ) ^ (-(2 : ℝ) / 3)
      let η₀ := (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)
      (n : ℝ) ^ ((1 : ℝ) / 36) <
        (#{k : Fin (pDim n) |
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues k ∈
            Set.Icc (E - η₀) (E + η₀)} : ℝ)})
      atTop (nhds 0) := by
  set M_bd : ℝ := marchenkoPasturUpperEdge γMax + 2
  have hM_ge3 : 3 ≤ M_bd := by dsimp only [M_bd]; linarith [one_le_marchenkoPasturUpperEdge γMax]
  set τ : ℝ := min (1 / 4) M_bd⁻¹
  have hτ_pos : 0 < τ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ_inv : M_bd ≤ τ⁻¹ := by
    rw [← inv_inv M_bd]; exact inv_anti₀ hτ_pos (min_le_right _ _)
  obtain ⟨N₀, hN₀, hlaw⟩ := sampleCovariance_local_marchenko_pastur_law
    hγMin hγ_le hX hγ_bounds ⟨hτ_pos, hτ_lt1⟩ (show (0 : ℝ) < 1 / 240 by norm_num)
    (show (0 : ℝ) < 2 by norm_num)
  set C_im : ℝ := (2 * (1 + (Real.sqrt γMin)⁻¹)) ^ 2 * Real.sqrt (2 * M_bd)
  have hσ_lim : Tendsto (fun n : ℕ ↦ marchenkoPasturEdgeScale ((pDim n : ℝ) / n)) atTop
      (nhds (marchenkoPasturEdgeScale γ)) :=
    (continuousOn_marchenkoPasturEdgeScale.continuousAt (Ioi_mem_nhds hγ)).tendsto.comp hratio
  have hσ_bd : ∀ᶠ n : ℕ in atTop,
      0 < marchenkoPasturEdgeScale ((pDim n : ℝ) / n) ∧
      marchenkoPasturEdgeScale ((pDim n : ℝ) / n) ≤ marchenkoPasturEdgeScale γ + 1 := by
    filter_upwards [hσ_lim.eventually (Ioo_mem_nhds (marchenkoPasturEdgeScale_pos hγ)
      (lt_add_one _))] with n hn using ⟨hn.1, hn.2.le⟩
  set S_sc : ℝ := |s| * (marchenkoPasturEdgeScale γ + 1)
  have hS_small : ∀ᶠ n : ℕ in atTop, S_sc * (n : ℝ) ^ (-(1 : ℝ) / 60) ≤ 1 := by
    have h0 := tendsto_const_mul_rpow_neg S_sc (show -(1 : ℝ) / 60 < 0 by norm_num)
    exact h0.eventually (ge_mem_nhds zero_lt_one)
  have hη₀_small : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) ≤ 1 / 2 :=
    (tendsto_natCast_rpow_neg (show -(2 : ℝ) / 3 + 1 / 60 < 0 by norm_num)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hcnt1 : ∀ᶠ n : ℕ in atTop,
      (2 * γMax * C_im * Real.sqrt 2) * (n : ℝ) ^ ((1 : ℝ) / 40) ≤
        (n : ℝ) ^ ((1 : ℝ) / 36) / 2 := by
    filter_upwards [eventually_const_mul_rpow_le (C := 4 * γMax * C_im * Real.sqrt 2)
      (show (1 : ℝ) / 40 < 1 / 36 by norm_num)] with n hn
    linarith
  have hcnt2 : ∀ᶠ n : ℕ in atTop,
      (2 * γMax) * (n : ℝ) ^ ((1 : ℝ) / 240) ≤ (n : ℝ) ^ ((1 : ℝ) / 36) / 2 := by
    filter_upwards [eventually_const_mul_rpow_le (C := 4 * γMax)
      (show (1 : ℝ) / 240 < 1 / 36 by norm_num)] with n hn
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_natCast_rpow_neg (show -(2 : ℝ) < 0 by norm_num))
  filter_upwards [eventually_ge_atTop N₀, hσ_bd, hS_small, hη₀_small, hcnt1, hcnt2] with
    n hn hσn hSn hηn hc1 hc2
  obtain ⟨hn1, hn0, hγ_lo, hγ_hi, hγn_pos⟩ := aspectRatio_step_bounds hγMin hN₀ hn hγ_bounds
  set γn : ℝ := (pDim n : ℝ) / n
  set E : ℝ := marchenkoPasturUpperEdge γn +
    s * marchenkoPasturEdgeScale γn * (n : ℝ) ^ (-(2 : ℝ) / 3)
  set η₀ : ℝ := (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)
  set w : ℂ := (E : ℂ) + (η₀ : ℂ) * I
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hn0 _
  have hE_diff : |E - marchenkoPasturUpperEdge γn| ≤ η₀ := by
    have hsub : E - marchenkoPasturUpperEdge γn =
        s * marchenkoPasturEdgeScale γn * (n : ℝ) ^ (-(2 : ℝ) / 3) := by dsimp only [E]; ring
    rw [hsub, abs_mul, abs_mul, abs_of_pos hσn.1, abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
    have h1 : |s| * marchenkoPasturEdgeScale γn ≤ S_sc :=
      mul_le_mul_of_nonneg_left hσn.2 (abs_nonneg s)
    calc |s| * marchenkoPasturEdgeScale γn * (n : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ S_sc * (n : ℝ) ^ (-(2 : ℝ) / 3) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (S_sc * (n : ℝ) ^ (-(1 : ℝ) / 60)) * η₀ := by
          dsimp only [η₀]; conv_rhs => rw [mul_assoc, rpow_mul_rpow hn1]
          congr 2; norm_num
      _ ≤ 1 * η₀ := mul_le_mul_of_nonneg_right hSn hη₀_pos.le
      _ = η₀ := one_mul _
  have hE_lo : (1 : ℝ) / 2 ≤ E := by
    have h1 := one_le_marchenkoPasturUpperEdge γn
    have h2 := (abs_le.mp hE_diff).1
    linarith
  have hE_hi : E ≤ marchenkoPasturUpperEdge γMax + 1 := by
    have h1 := mpUpperEdge_mono hγn_pos.le hγ_hi
    have h2 := (abs_le.mp hE_diff).2
    linarith
  obtain ⟨hw_lo, hw_hi, him_le⟩ :=
    im_mpStieltjesScaled_le_edge_const hγMin hγ_lo hγ_hi hE_lo hE_hi hη₀_pos (by linarith) hE_diff
  have hw_dom : w ∈ mpSpectralDomain n τ := by
    rw [mpSpectralDomain_def]
    have hw_im : w.im = η₀ := by simp [w]
    rw [hw_im]
    refine ⟨hη₀_pos, (min_le_left _ _).trans (by linarith), hw_hi.trans hτ_inv, ?_,
      (by linarith : η₀ ≤ M_bd).trans hτ_inv⟩
    have hτ_le4 : τ ≤ 1 / 4 := min_le_left _ _
    exact rpow_le_of_le hn1 (by linarith)
  have hbad := hlaw n hn hw_dom
  dsimp only at hbad
  refine (measureReal_mono ?_).trans hbad
  intro ω hω hgood
  have htr_err := hgood.2.1
  have hw_im : w.im = η₀ := by simp [w]
  rw [hw_im] at htr_err
  have him_tr_err :
      |(((pDim n : ℂ)⁻¹) * (Matrix.sampleCovResolvent (X n ω) w).trace).im -
        (mpStieltjesScaled 1 γn w).im| ≤ (n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * η₀) := by
    have hsub_im :
        (((pDim n : ℂ)⁻¹) * (Matrix.sampleCovResolvent (X n ω) w).trace -
          mpStieltjesScaled 1 γn w).im =
        (((pDim n : ℂ)⁻¹) * (Matrix.sampleCovResolvent (X n ω) w).trace).im -
          (mpStieltjesScaled 1 γn w).im := by simp
    rw [← hsub_im]
    exact (Complex.abs_im_le_norm _).trans htr_err
  have hp_pos : (0 : ℝ) < pDim n := by
    have h1 := mul_pos hγn_pos hn0
    rwa [div_mul_cancel₀ _ hn0.ne'] at h1
  have him_scaled : (((pDim n : ℂ)⁻¹) * (Matrix.sampleCovResolvent (X n ω) w).trace).im =
      (pDim n : ℝ)⁻¹ * ((Matrix.sampleCovResolvent (X n ω) w).trace).im := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
  have him_trace_le : ((Matrix.sampleCovResolvent (X n ω) w).trace).im ≤
      (pDim n : ℝ) * ((mpStieltjesScaled 1 γn w).im +
        (n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * η₀)) := by
    have h1 : (pDim n : ℝ)⁻¹ * ((Matrix.sampleCovResolvent (X n ω) w).trace).im ≤
        (mpStieltjesScaled 1 γn w).im + (n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * η₀) := by
      rw [← him_scaled]; linarith [(abs_le.mp him_tr_err).2]
    have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul] at h2
  have hp_le : (pDim n : ℝ) ≤ γMax * n := (div_le_iff₀ hn0).mp hγ_hi
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  have hCim_nn : 0 ≤ C_im := by positivity
  have hsqrt_η₀ : Real.sqrt (η₀ + η₀) = Real.sqrt 2 * (n : ℝ) ^ (-(39 : ℝ) / 120) := by
    have h1 : η₀ + η₀ = 2 * (n : ℝ) ^ (-(39 : ℝ) / 60) := by
      dsimp only [η₀]; rw [show -(2 : ℝ) / 3 + 1 / 60 = -(39 : ℝ) / 60 by norm_num]; ring
    rw [h1, sqrt_mul_rpow hn1 zero_le_two]; congr 2; norm_num
  have hterm1 : 2 * η₀ * (pDim n : ℝ) * (mpStieltjesScaled 1 γn w).im ≤
      (n : ℝ) ^ ((1 : ℝ) / 36) / 2 := by
    have him_nn : 0 ≤ (mpStieltjesScaled 1 γn w).im :=
      (im_mpStieltjesScaled_pos zero_lt_one (by rw [hw_im]; exact hη₀_pos)).le
    have h1 : 2 * η₀ * (pDim n : ℝ) * (mpStieltjesScaled 1 γn w).im ≤
        (2 * η₀ * (γMax * n)) * (C_im * (Real.sqrt 2 * (n : ℝ) ^ (-(39 : ℝ) / 120))) :=
      mul_le_mul (by gcongr) (by rw [← hsqrt_η₀]; exact him_le) him_nn (by positivity)
    have h2 : (2 * η₀ * (γMax * n)) * (C_im * (Real.sqrt 2 * (n : ℝ) ^ (-(39 : ℝ) / 120))) =
        (2 * γMax * C_im * Real.sqrt 2) * (n : ℝ) ^ ((1 : ℝ) / 40) := by
      have hpow : (n : ℝ) * η₀ * (n : ℝ) ^ (-(39 : ℝ) / 120) = (n : ℝ) ^ ((1 : ℝ) / 40) := by
        dsimp only [η₀]
        calc (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) * (n : ℝ) ^ (-(39 : ℝ) / 120)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) *
                (n : ℝ) ^ (-(39 : ℝ) / 120) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) / 40) := by
              rw [rpow_mul_rpow hn1, rpow_mul_rpow hn1]; congr 1; norm_num
      linear_combination (2 * γMax * C_im * Real.sqrt 2) * hpow
    linarith
  have hterm2 : 2 * η₀ * (pDim n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * η₀)) ≤
      (n : ℝ) ^ ((1 : ℝ) / 36) / 2 := by
    have h1 : 2 * η₀ * (pDim n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * η₀)) ≤
        2 * η₀ * (γMax * n) * ((n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * η₀)) := by gcongr
    have h2 : 2 * η₀ * (γMax * n) * ((n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * η₀)) =
        (2 * γMax) * (n : ℝ) ^ ((1 : ℝ) / 240) := by
      field_simp [hn0.ne', hη₀_pos.ne']
    linarith
  have hcard := PaperLib.Matrix.card_eigenvalues_Icc_le_two_mul_im_trace (X n ω) E hη₀_pos
  have hupper : (#{k : Fin (pDim n) |
      (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues k ∈
        Set.Icc (E - η₀) (E + η₀)} : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 36) := by
    calc _ ≤ 2 * η₀ * ((Matrix.sampleCovResolvent (X n ω) w).trace).im := hcard
      _ ≤ 2 * η₀ * ((pDim n : ℝ) * ((mpStieltjesScaled 1 γn w).im +
            (n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * η₀))) :=
          mul_le_mul_of_nonneg_left him_trace_le (by positivity)
      _ = 2 * η₀ * (pDim n : ℝ) * (mpStieltjesScaled 1 γn w).im +
            2 * η₀ * (pDim n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 240) / ((n : ℝ) * η₀)) := by ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 36) := by linarith
  exact not_lt_of_ge hupper hω

private lemma tendsto_spiked_edge_deloc_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {pDim : ℕ → ℕ}
    {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γMin γMax : ℝ} (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    {r : ℕ} (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1) (j : Fin r) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      ∃ k : Fin (pDim n),
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues k ∈
          Set.Icc (marchenkoPasturUpperEdge ((pDim n : ℝ) / n) -
              2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60))
            (marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
              2 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)) ∧
        (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) <
          ‖⟪(Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvectorBasis k,
            WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2})
      atTop (nhds 0) := by
  set M_bd : ℝ := marchenkoPasturUpperEdge γMax + 2
  have hM_ge3 : 3 ≤ M_bd := by dsimp only [M_bd]; linarith [one_le_marchenkoPasturUpperEdge γMax]
  set τ : ℝ := min (1 / 10) M_bd⁻¹
  have hτ_pos : 0 < τ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ_inv : M_bd ≤ τ⁻¹ := by
    rw [← inv_inv M_bd]; exact inv_anti₀ hτ_pos (min_le_right _ _)
  obtain ⟨N₀, hN₀, hiso⟩ := sampleCovariance_isotropic_local_law
    hγMin hγ_le hX hγ_bounds ⟨hτ_pos, hτ_lt1⟩ (show (0 : ℝ) < 1 / 60 by norm_num)
    (show (0 : ℝ) < 2 by norm_num)
  set C_im : ℝ := (2 * (1 + (Real.sqrt γMin)⁻¹)) ^ 2 * Real.sqrt (2 * M_bd)
  have hCim_nn : 0 ≤ C_im := by positivity
  have hη₀_small : ∀ᶠ n : ℕ in atTop,
      3 * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) ≤ 1 / 2 :=
    (tendsto_const_mul_rpow_neg 3 (show -(2 : ℝ) / 3 + 1 / 60 < 0 by norm_num)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hb1 : ∀ᶠ n : ℕ in atTop,
      (4 * C_im) * (n : ℝ) ^ (-(127 : ℝ) / 120) ≤
        (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) / 3 := by
    filter_upwards [eventually_const_mul_rpow_le (C := 12 * C_im)
      (show -(127 : ℝ) / 120 < -(2 : ℝ) / 3 - 1 / 30 by norm_num)] with n hn
    linarith
  have hb2 : ∀ᶠ n : ℕ in atTop,
      (2 * Real.sqrt (2 * C_im)) * (n : ℝ) ^ (-(243 : ℝ) / 240) ≤
        (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) / 3 := by
    filter_upwards [eventually_const_mul_rpow_le (C := 6 * Real.sqrt (2 * C_im))
      (show -(243 : ℝ) / 240 < -(2 : ℝ) / 3 - 1 / 30 by norm_num)] with n hn
    linarith
  have hb3 : ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) ^ (-(59 : ℝ) / 60) ≤ (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) / 3 := by
    filter_upwards [eventually_const_mul_rpow_le (C := 6)
      (show -(59 : ℝ) / 60 < -(2 : ℝ) / 3 - 1 / 30 by norm_num)] with n hn
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_mul_rpow_neg 6 (show -(23 : ℝ) / 12 < 0 by norm_num))
  filter_upwards [eventually_ge_atTop N₀, hV, hη₀_small, hb1, hb2, hb3] with
    n hn hVn hηn h1 h2 h3
  obtain ⟨hn1, hn0, hγ_lo, hγ_hi, hγn_pos⟩ := aspectRatio_step_bounds hγMin hN₀ hn hγ_bounds
  set γn : ℝ := (pDim n : ℝ) / n
  set η₀ : ℝ := (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)
  set η₁ : ℝ := (n : ℝ) ^ (-(2 : ℝ) / 3 - (4 : ℝ) / 60)
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hn0 _
  have hη₁_pos : 0 < η₁ := Real.rpow_pos_of_pos hn0 _
  have hη₁_le : η₁ ≤ η₀ := rpow_le_of_le hn1 (by norm_num)
  set K : ℕ := Nat.ceil (4 * η₀ / η₁) + 1
  set Egrid : Fin K → ℝ := fun m ↦ (marchenkoPasturUpperEdge γn - 2 * η₀) + (m.val : ℝ) * η₁
  set wgrid : Fin K → ℂ := fun m ↦ (Egrid m : ℂ) + (η₁ : ℂ) * I
  set vj : EuclideanSpace ℂ (Fin (pDim n)) := WithLp.toLp 2 (fun i ↦ V n i j)
  have hvj_norm : ‖vj‖ = 1 := norm_col_eq_one_of_conjTranspose_mul_self hVn j
  set badGrid : Fin K → Set Ω := fun m ↦ {ω : Ω |
    (n : ℝ) ^ ((1 : ℝ) / 60) * mpControl 1 γn n (wgrid m) <
      ‖⟪vj, Matrix.toEuclideanLin
        (Matrix.sampleCovResolvent (X n ω) (wgrid m) -
          mpStieltjesScaled 1 γn (wgrid m) • 1) vj⟫_ℂ‖}
  have hgrid_bd (m : Fin K) :
      |Egrid m - marchenkoPasturUpperEdge γn| ≤ 3 * η₀ ∧
      wgrid m ∈ mpSpectralDomain n τ ∧
      (mpStieltjesScaled 1 γn (wgrid m)).im ≤ 2 * C_im * (n : ℝ) ^ (-(39 : ℝ) / 120) := by
    have hm_le : (m.val : ℝ) ≤ 4 * η₀ / η₁ + 1 := by
      have hm_nat : m.val ≤ Nat.ceil (4 * η₀ / η₁) := Nat.lt_succ_iff.mp m.isLt
      have hceil : (Nat.ceil (4 * η₀ / η₁) : ℝ) < 4 * η₀ / η₁ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      exact (Nat.cast_le.mpr hm_nat).trans hceil.le
    have hmη_le : (m.val : ℝ) * η₁ ≤ 4 * η₀ + η₁ := by
      calc (m.val : ℝ) * η₁ ≤ (4 * η₀ / η₁ + 1) * η₁ :=
            mul_le_mul_of_nonneg_right hm_le hη₁_pos.le
        _ = 4 * η₀ + η₁ := by field_simp [hη₁_pos.ne']
    have hdiff : |Egrid m - marchenkoPasturUpperEdge γn| ≤ 3 * η₀ := by
      rw [abs_le]; dsimp only [Egrid]
      constructor
      · have : (0 : ℝ) ≤ (m.val : ℝ) * η₁ := by positivity
        linarith
      · linarith
    have hE_lo : (1 : ℝ) / 2 ≤ Egrid m := by
      linarith [one_le_marchenkoPasturUpperEdge γn, (abs_le.mp hdiff).1]
    have hE_hi : Egrid m ≤ marchenkoPasturUpperEdge γMax + 1 := by
      linarith [mpUpperEdge_mono hγn_pos.le hγ_hi, (abs_le.mp hdiff).2]
    obtain ⟨hw_lo, hw_hi, him_le⟩ := im_mpStieltjesScaled_le_edge_const hγMin hγ_lo hγ_hi
      hE_lo hE_hi hη₁_pos (by linarith) hdiff
    have hw_dom : wgrid m ∈ mpSpectralDomain n τ := by
      rw [mpSpectralDomain_def]
      have hw_im : (wgrid m).im = η₁ := by simp [wgrid]
      rw [hw_im]
      refine ⟨hη₁_pos, (min_le_left _ _).trans (by linarith), hw_hi.trans hτ_inv, ?_,
        (by linarith : η₁ ≤ M_bd).trans hτ_inv⟩
      have hτ_le : τ ≤ 1 / 10 := min_le_left _ _
      exact rpow_le_of_le hn1 (by linarith)
    have him_simp : (mpStieltjesScaled 1 γn (wgrid m)).im ≤
        2 * C_im * (n : ℝ) ^ (-(39 : ℝ) / 120) := by
      have hsq : Real.sqrt (3 * η₀ + η₁) ≤ 2 * (n : ℝ) ^ (-(39 : ℝ) / 120) := by
        have hle4 : 3 * η₀ + η₁ ≤ 4 * (n : ℝ) ^ (-(39 : ℝ) / 60) := by
          have : η₀ = (n : ℝ) ^ (-(39 : ℝ) / 60) := by
            dsimp only [η₀]; congr 1; norm_num
          linarith
        calc Real.sqrt (3 * η₀ + η₁)
            ≤ Real.sqrt (4 * (n : ℝ) ^ (-(39 : ℝ) / 60)) := Real.sqrt_le_sqrt hle4
          _ = Real.sqrt 4 * (n : ℝ) ^ (-(39 : ℝ) / 120) := by
              rw [sqrt_mul_rpow hn1 (by norm_num)]; congr 2; norm_num
          _ = 2 * (n : ℝ) ^ (-(39 : ℝ) / 120) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      exact him_le.trans (by
        calc C_im * Real.sqrt (3 * η₀ + η₁) ≤ C_im * (2 * (n : ℝ) ^ (-(39 : ℝ) / 120)) :=
              mul_le_mul_of_nonneg_left hsq hCim_nn
          _ = 2 * C_im * (n : ℝ) ^ (-(39 : ℝ) / 120) := by ring)
    exact ⟨hdiff, hw_dom, him_simp⟩
  have hsub : {ω : Ω | ∃ k : Fin (pDim n),
      (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues k ∈
        Set.Icc (marchenkoPasturUpperEdge γn - 2 * η₀)
          (marchenkoPasturUpperEdge γn + 2 * η₀) ∧
      (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) <
        ‖⟪(Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvectorBasis k, vj⟫_ℂ‖ ^ 2} ⊆
      ⋃ m : Fin K, badGrid m := by
    intro ω ⟨k, hk_mem, hk_gt⟩
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    set hH := Matrix.isHermitian_mul_conjTranspose_self (X n ω)
    set lam : ℝ := hH.eigenvalues k
    set mNat : ℕ := Nat.floor ((lam - (marchenkoPasturUpperEdge γn - 2 * η₀)) / η₁)
    have hq_nn : 0 ≤ (lam - (marchenkoPasturUpperEdge γn - 2 * η₀)) / η₁ :=
      div_nonneg (by linarith [hk_mem.1]) hη₁_pos.le
    have hq_le : (lam - (marchenkoPasturUpperEdge γn - 2 * η₀)) / η₁ ≤ 4 * η₀ / η₁ :=
      div_le_div_of_nonneg_right (by linarith [hk_mem.2]) hη₁_pos.le
    have hm_lt : mNat < K := by
      have h1 : mNat ≤ Nat.ceil (4 * η₀ / η₁) :=
        Nat.floor_le_of_le (hq_le.trans (Nat.le_ceil _))
      exact Nat.lt_succ_of_le h1
    set m : Fin K := ⟨mNat, hm_lt⟩
    have hEm_diff : |lam - Egrid m| ≤ η₁ := by
      have hlo : (mNat : ℝ) ≤ (lam - (marchenkoPasturUpperEdge γn - 2 * η₀)) / η₁ :=
        Nat.floor_le hq_nn
      have hhi : (lam - (marchenkoPasturUpperEdge γn - 2 * η₀)) / η₁ < (mNat : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h1 : (mNat : ℝ) * η₁ ≤ lam - (marchenkoPasturUpperEdge γn - 2 * η₀) :=
        (le_div_iff₀ hη₁_pos).mp hlo
      have h2 : lam - (marchenkoPasturUpperEdge γn - 2 * η₀) < ((mNat : ℝ) + 1) * η₁ :=
        (div_lt_iff₀ hη₁_pos).mp hhi
      rw [abs_le]; dsimp only [Egrid, m]; constructor <;> linarith
    have hpois : ‖⟪hH.eigenvectorBasis k, vj⟫_ℂ‖ ^ 2 * (2 * η₁)⁻¹ ≤
        (star vj.ofLp ⬝ᵥ
          ((X n ω * (X n ω)ᴴ - wgrid m • 1)⁻¹ *ᵥ vj.ofLp)).im := by
      have hmv : (X n ω * (X n ω)ᴴ) *ᵥ (hH.eigenvectorBasis k).ofLp =
          (lam : ℂ) • (hH.eigenvectorBasis k).ofLp := by
        simpa [lam, Complex.real_smul] using hH.mulVec_eigenvectorBasis k
      have hstep := norm_inner_sq_mul_le_im_resolvent hH (E := Egrid m) hη₁_pos
        (hH.eigenvectorBasis.orthonormal.1 k) hmv vj
      have hker : (2 * η₁)⁻¹ ≤ η₁ / ((lam - Egrid m) ^ 2 + η₁ ^ 2) := by
        have hsq : (lam - Egrid m) ^ 2 ≤ η₁ ^ 2 := by
          rw [← sq_abs (lam - Egrid m)]; exact pow_le_pow_left₀ (abs_nonneg _) hEm_diff 2
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact (mul_le_mul_of_nonneg_left hker (sq_nonneg _)).trans hstep
    have hgood_m : ‖⟪vj, Matrix.toEuclideanLin
        (Matrix.sampleCovResolvent (X n ω) (wgrid m) -
          mpStieltjesScaled 1 γn (wgrid m) • 1) vj⟫_ℂ‖ ≤
        (n : ℝ) ^ ((1 : ℝ) / 60) * mpControl 1 γn n (wgrid m) := not_lt.mp (hnot m)
    have hinner_eq : ⟪vj, Matrix.toEuclideanLin
        (Matrix.sampleCovResolvent (X n ω) (wgrid m) -
          mpStieltjesScaled 1 γn (wgrid m) • 1) vj⟫_ℂ =
        star vj.ofLp ⬝ᵥ ((X n ω * (X n ω)ᴴ - wgrid m • 1)⁻¹ *ᵥ vj.ofLp) -
          mpStieltjesScaled 1 γn (wgrid m) := by
      have hone : Matrix.toEuclideanLin (1 : Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) vj = vj := by
        apply WithLp.ofLp_injective 2; simp
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone, inner_sub_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hvj_norm, RCLike.ofReal_one, one_pow,
        mul_one]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.sampleCovResolvent_def]
      rfl
    have him_quad : (star vj.ofLp ⬝ᵥ
        ((X n ω * (X n ω)ᴴ - wgrid m • 1)⁻¹ *ᵥ vj.ofLp)).im ≤
        (mpStieltjesScaled 1 γn (wgrid m)).im +
          (n : ℝ) ^ ((1 : ℝ) / 60) * mpControl 1 γn n (wgrid m) := by
      have habs : |(star vj.ofLp ⬝ᵥ ((X n ω * (X n ω)ᴴ - wgrid m • 1)⁻¹ *ᵥ vj.ofLp)).im -
          (mpStieltjesScaled 1 γn (wgrid m)).im| ≤
          (n : ℝ) ^ ((1 : ℝ) / 60) * mpControl 1 γn n (wgrid m) := by
        rw [← Complex.sub_im, ← hinner_eq]
        exact (Complex.abs_im_le_norm _).trans hgood_m
      linarith [(abs_le.mp habs).2]
    have him_m := (hgrid_bd m).2.2
    have hctrl_le : mpControl 1 γn n (wgrid m) ≤
        Real.sqrt (2 * C_im) * (n : ℝ) ^ (-(71 : ℝ) / 240) + (n : ℝ) ^ (-(16 : ℝ) / 60) := by
      rw [mpControl_def]
      have hw_im : (wgrid m).im = η₁ := by simp [wgrid]
      rw [hw_im]
      have hnη₁ : (n : ℝ) * η₁ = (n : ℝ) ^ ((16 : ℝ) / 60) := by
        dsimp only [η₁]
        calc (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3 - (4 : ℝ) / 60)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3 - (4 : ℝ) / 60) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((16 : ℝ) / 60) := by rw [rpow_mul_rpow hn1]; congr 1; norm_num
      have hinv_nη : ((n : ℝ) * η₁)⁻¹ = (n : ℝ) ^ (-(16 : ℝ) / 60) := by
        rw [hnη₁, ← Real.rpow_neg hn0.le]; congr 1; norm_num
      have hsq_le : Real.sqrt ((mpStieltjesScaled 1 γn (wgrid m)).im / ((n : ℝ) * η₁)) ≤
          Real.sqrt (2 * C_im) * (n : ℝ) ^ (-(71 : ℝ) / 240) := by
        have hdiv_le : (mpStieltjesScaled 1 γn (wgrid m)).im / ((n : ℝ) * η₁) ≤
            (2 * C_im) * (n : ℝ) ^ (-(71 : ℝ) / 120) := by
          calc _ ≤ (2 * C_im * (n : ℝ) ^ (-(39 : ℝ) / 120)) / ((n : ℝ) * η₁) :=
                div_le_div_of_nonneg_right him_m (by positivity)
            _ = (2 * C_im) * ((n : ℝ) ^ (-(39 : ℝ) / 120) * (n : ℝ) ^ (-(16 : ℝ) / 60)) := by
                rw [div_eq_mul_inv, hinv_nη]; ring
            _ = (2 * C_im) * (n : ℝ) ^ (-(71 : ℝ) / 120) := by
                rw [rpow_mul_rpow hn1]; congr 2; norm_num
        calc _ ≤ Real.sqrt ((2 * C_im) * (n : ℝ) ^ (-(71 : ℝ) / 120)) := Real.sqrt_le_sqrt hdiv_le
          _ = Real.sqrt (2 * C_im) * (n : ℝ) ^ (-(71 : ℝ) / 240) := by
              rw [sqrt_mul_rpow hn1 (by positivity)]; congr 2; norm_num
      linarith
    have hover : ‖⟪hH.eigenvectorBasis k, vj⟫_ℂ‖ ^ 2 ≤
        2 * η₁ * ((mpStieltjesScaled 1 γn (wgrid m)).im +
          (n : ℝ) ^ ((1 : ℝ) / 60) * mpControl 1 γn n (wgrid m)) := by
      have hmul := mul_le_mul_of_nonneg_left (hpois.trans him_quad) (by positivity : 0 ≤ 2 * η₁)
      have hcancel : 2 * η₁ * (‖⟪hH.eigenvectorBasis k, vj⟫_ℂ‖ ^ 2 * (2 * η₁)⁻¹) =
          ‖⟪hH.eigenvectorBasis k, vj⟫_ℂ‖ ^ 2 := by field_simp [hη₁_pos.ne']
      linarith
    have hp1 : 2 * η₁ * (2 * C_im * (n : ℝ) ^ (-(39 : ℝ) / 120)) =
        (4 * C_im) * (n : ℝ) ^ (-(127 : ℝ) / 120) := by
      have hpow : η₁ * (n : ℝ) ^ (-(39 : ℝ) / 120) = (n : ℝ) ^ (-(127 : ℝ) / 120) := by
        dsimp only [η₁]; rw [rpow_mul_rpow hn1]; congr 1; norm_num
      linear_combination (4 * C_im) * hpow
    have hp2 : 2 * η₁ * ((n : ℝ) ^ ((1 : ℝ) / 60) *
        (Real.sqrt (2 * C_im) * (n : ℝ) ^ (-(71 : ℝ) / 240))) =
        (2 * Real.sqrt (2 * C_im)) * (n : ℝ) ^ (-(243 : ℝ) / 240) := by
      have hpow : η₁ * (n : ℝ) ^ ((1 : ℝ) / 60) * (n : ℝ) ^ (-(71 : ℝ) / 240) =
          (n : ℝ) ^ (-(243 : ℝ) / 240) := by
        dsimp only [η₁]; rw [rpow_mul_rpow hn1, rpow_mul_rpow hn1]; congr 1; norm_num
      linear_combination (2 * Real.sqrt (2 * C_im)) * hpow
    have hp3 : 2 * η₁ * ((n : ℝ) ^ ((1 : ℝ) / 60) * (n : ℝ) ^ (-(16 : ℝ) / 60)) =
        2 * (n : ℝ) ^ (-(59 : ℝ) / 60) := by
      have hpow : η₁ * (n : ℝ) ^ ((1 : ℝ) / 60) * (n : ℝ) ^ (-(16 : ℝ) / 60) =
          (n : ℝ) ^ (-(59 : ℝ) / 60) := by
        dsimp only [η₁]; rw [rpow_mul_rpow hn1, rpow_mul_rpow hn1]; congr 1; norm_num
      linear_combination 2 * hpow
    have htot : 2 * η₁ * ((mpStieltjesScaled 1 γn (wgrid m)).im +
        (n : ℝ) ^ ((1 : ℝ) / 60) * mpControl 1 γn n (wgrid m)) ≤
        (n : ℝ) ^ (-(2 : ℝ) / 3 - (1 : ℝ) / 30) := by
      have hle_sum : (mpStieltjesScaled 1 γn (wgrid m)).im +
          (n : ℝ) ^ ((1 : ℝ) / 60) * mpControl 1 γn n (wgrid m) ≤
          2 * C_im * (n : ℝ) ^ (-(39 : ℝ) / 120) +
          (n : ℝ) ^ ((1 : ℝ) / 60) *
            (Real.sqrt (2 * C_im) * (n : ℝ) ^ (-(71 : ℝ) / 240) + (n : ℝ) ^ (-(16 : ℝ) / 60)) :=
        add_le_add him_m (mul_le_mul_of_nonneg_left hctrl_le (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hle_sum (by positivity : 0 ≤ 2 * η₁)
      linarith
    exact not_lt_of_ge (hover.trans htot) hk_gt
  have hK_le : (K : ℝ) ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
    have hrat : 4 * η₀ / η₁ = 4 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
      dsimp only [η₀, η₁]; rw [mul_div_assoc, ← Real.rpow_sub hn0]; congr 2; norm_num
    have hceil : (Nat.ceil (4 * η₀ / η₁) : ℝ) < 4 * η₀ / η₁ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12) :=
      (Real.rpow_zero (n : ℝ)).symm.trans_le (rpow_le_of_le hn1 (by norm_num))
    dsimp only [K]; push_cast; linarith
  calc P.real _ ≤ P.real (⋃ m : Fin K, badGrid m) := measureReal_mono hsub
    _ ≤ ∑ m : Fin K, P.real (badGrid m) := measureReal_iUnion_fin_le badGrid
    _ ≤ ∑ _m : Fin K, (n : ℝ) ^ (-(2 : ℝ)) :=
        Finset.sum_le_sum fun m _ ↦
          hiso n hn (hgrid_bd m).2.1 vj vj hvj_norm.le hvj_norm.le
    _ = (K : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by simp
    _ ≤ (6 * (n : ℝ) ^ ((1 : ℝ) / 12)) * (n : ℝ) ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = 6 * (n : ℝ) ^ (-(23 : ℝ) / 12) := by
        rw [mul_assoc, rpow_mul_rpow hn1]; congr 2; norm_num

private lemma tendsto_spiked_edge_iso_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {pDim : ℕ → ℕ}
    {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γ γMin γMax : ℝ} (hγ : 0 < γ) (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    {r : ℕ} (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1) (s : ℝ) (j₁ j₂ : Fin r) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let E := marchenkoPasturUpperEdge ((pDim n : ℝ) / n) +
        s * marchenkoPasturEdgeScale ((pDim n : ℝ) / n) * (n : ℝ) ^ (-(2 : ℝ) / 3)
      let η₀ := (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)
      let w : ℂ := (E : ℂ) + (η₀ : ℂ) * Complex.I
      (n : ℝ) ^ (-(1 : ℝ) / 12) <
        ‖⟪WithLp.toLp 2 (fun i ↦ V n i j₁),
          Matrix.toEuclideanLin
            (Matrix.sampleCovResolvent (X n ω) w -
              mpStieltjesScaled 1 ((pDim n : ℝ) / n) w • 1)
            (WithLp.toLp 2 (fun i ↦ V n i j₂))⟫_ℂ‖})
      atTop (nhds 0) := by
  set M_bd : ℝ := marchenkoPasturUpperEdge γMax + 2
  have hM_ge3 : 3 ≤ M_bd := by dsimp only [M_bd]; linarith [one_le_marchenkoPasturUpperEdge γMax]
  set τ : ℝ := min (1 / 4) M_bd⁻¹
  have hτ_pos : 0 < τ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ_inv : M_bd ≤ τ⁻¹ := by
    rw [← inv_inv M_bd]; exact inv_anti₀ hτ_pos (min_le_right _ _)
  obtain ⟨N₀, hN₀, hiso⟩ := sampleCovariance_isotropic_local_law
    hγMin hγ_le hX hγ_bounds ⟨hτ_pos, hτ_lt1⟩ (show (0 : ℝ) < 1 / 60 by norm_num)
    (show (0 : ℝ) < 2 by norm_num)
  set C_im : ℝ := (2 * (1 + (Real.sqrt γMin)⁻¹)) ^ 2 * Real.sqrt (2 * M_bd)
  have hσ_lim : Tendsto (fun n : ℕ ↦ marchenkoPasturEdgeScale ((pDim n : ℝ) / n)) atTop
      (nhds (marchenkoPasturEdgeScale γ)) :=
    (continuousOn_marchenkoPasturEdgeScale.continuousAt (Ioi_mem_nhds hγ)).tendsto.comp hratio
  have hσ_bd : ∀ᶠ n : ℕ in atTop,
      0 < marchenkoPasturEdgeScale ((pDim n : ℝ) / n) ∧
      marchenkoPasturEdgeScale ((pDim n : ℝ) / n) ≤ marchenkoPasturEdgeScale γ + 1 := by
    filter_upwards [hσ_lim.eventually (Ioo_mem_nhds (marchenkoPasturEdgeScale_pos hγ)
      (lt_add_one _))] with n hn using ⟨hn.1, hn.2.le⟩
  set S_sc : ℝ := |s| * (marchenkoPasturEdgeScale γ + 1)
  have hS_small : ∀ᶠ n : ℕ in atTop, S_sc * (n : ℝ) ^ (-(1 : ℝ) / 60) ≤ 1 :=
    (tendsto_const_mul_rpow_neg S_sc (show -(1 : ℝ) / 60 < 0 by norm_num)).eventually
      (ge_mem_nhds zero_lt_one)
  have hη₀_small : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) ≤ 1 / 2 :=
    (tendsto_natCast_rpow_neg (show -(2 : ℝ) / 3 + 1 / 60 < 0 by norm_num)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hb1 : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (C_im * Real.sqrt 2) * (n : ℝ) ^ (-(77 : ℝ) / 240) ≤
        (n : ℝ) ^ (-(1 : ℝ) / 12) / 2 := by
    filter_upwards [eventually_const_mul_rpow_le (C := 2 * Real.sqrt (C_im * Real.sqrt 2))
      (show -(77 : ℝ) / 240 < -(1 : ℝ) / 12 by norm_num)] with n hn
    linarith
  have hb2 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(40 : ℝ) / 120) ≤ (n : ℝ) ^ (-(1 : ℝ) / 12) / 2 := by
    filter_upwards [eventually_const_mul_rpow_le (C := 2)
      (show -(40 : ℝ) / 120 < -(1 : ℝ) / 12 by norm_num)] with n hn
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_natCast_rpow_neg (show -(2 : ℝ) < 0 by norm_num))
  filter_upwards [eventually_ge_atTop N₀, hV, hσ_bd, hS_small, hη₀_small, hb1, hb2] with
    n hn hVn hσn hSn hηn h1 h2
  obtain ⟨hn1, hn0, hγ_lo, hγ_hi, hγn_pos⟩ := aspectRatio_step_bounds hγMin hN₀ hn hγ_bounds
  set γn : ℝ := (pDim n : ℝ) / n
  set E : ℝ := marchenkoPasturUpperEdge γn +
    s * marchenkoPasturEdgeScale γn * (n : ℝ) ^ (-(2 : ℝ) / 3)
  set η₀ : ℝ := (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)
  set w : ℂ := (E : ℂ) + (η₀ : ℂ) * I
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hn0 _
  have hE_diff : |E - marchenkoPasturUpperEdge γn| ≤ η₀ := by
    have hsub : E - marchenkoPasturUpperEdge γn =
        s * marchenkoPasturEdgeScale γn * (n : ℝ) ^ (-(2 : ℝ) / 3) := by dsimp only [E]; ring
    rw [hsub, abs_mul, abs_mul, abs_of_pos hσn.1, abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
    have hle := mul_le_mul_of_nonneg_left hσn.2 (abs_nonneg s)
    calc |s| * marchenkoPasturEdgeScale γn * (n : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ S_sc * (n : ℝ) ^ (-(2 : ℝ) / 3) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (S_sc * (n : ℝ) ^ (-(1 : ℝ) / 60)) * η₀ := by
          dsimp only [η₀]; conv_rhs => rw [mul_assoc, rpow_mul_rpow hn1]
          congr 2; norm_num
      _ ≤ 1 * η₀ := mul_le_mul_of_nonneg_right hSn hη₀_pos.le
      _ = η₀ := one_mul _
  have hE_lo : (1 : ℝ) / 2 ≤ E := by
    linarith [one_le_marchenkoPasturUpperEdge γn, (abs_le.mp hE_diff).1]
  have hE_hi : E ≤ marchenkoPasturUpperEdge γMax + 1 := by
    linarith [mpUpperEdge_mono hγn_pos.le hγ_hi, (abs_le.mp hE_diff).2]
  obtain ⟨hw_lo, hw_hi, him_le⟩ :=
    im_mpStieltjesScaled_le_edge_const hγMin hγ_lo hγ_hi hE_lo hE_hi hη₀_pos (by linarith) hE_diff
  have hw_dom : w ∈ mpSpectralDomain n τ := by
    rw [mpSpectralDomain_def]
    have hw_im : w.im = η₀ := by simp [w]
    rw [hw_im]
    refine ⟨hη₀_pos, (min_le_left _ _).trans (by linarith), hw_hi.trans hτ_inv, ?_,
      (by linarith : η₀ ≤ M_bd).trans hτ_inv⟩
    have hτ_le4 : τ ≤ 1 / 4 := min_le_left _ _
    exact rpow_le_of_le hn1 (by linarith)
  have hctrl_le : (n : ℝ) ^ ((1 : ℝ) / 60) * mpControl 1 γn n w ≤ (n : ℝ) ^ (-(1 : ℝ) / 12) := by
    rw [mpControl_def]
    have hw_im : w.im = η₀ := by simp [w]
    rw [hw_im]
    have hnη₀ : (n : ℝ) * η₀ = (n : ℝ) ^ ((21 : ℝ) / 60) := by
      dsimp only [η₀]
      calc (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((21 : ℝ) / 60) := by rw [rpow_mul_rpow hn1]; congr 1; norm_num
    have hinv_nη : ((n : ℝ) * η₀)⁻¹ = (n : ℝ) ^ (-(21 : ℝ) / 60) := by
      rw [hnη₀, ← Real.rpow_neg hn0.le]; congr 1; norm_num
    have hsqrt_η₀ : Real.sqrt (η₀ + η₀) = Real.sqrt 2 * (n : ℝ) ^ (-(39 : ℝ) / 120) := by
      have hsq : η₀ + η₀ = 2 * (n : ℝ) ^ (-(39 : ℝ) / 60) := by
        dsimp only [η₀]; rw [show -(2 : ℝ) / 3 + 1 / 60 = -(39 : ℝ) / 60 by norm_num]; ring
      rw [hsq, sqrt_mul_rpow hn1 zero_le_two]; congr 2; norm_num
    have hsq_le : Real.sqrt ((mpStieltjesScaled 1 γn w).im / ((n : ℝ) * η₀)) ≤
        Real.sqrt (C_im * Real.sqrt 2) * (n : ℝ) ^ (-(81 : ℝ) / 240) := by
      have hdiv_le : (mpStieltjesScaled 1 γn w).im / ((n : ℝ) * η₀) ≤
          (C_im * Real.sqrt 2) * (n : ℝ) ^ (-(81 : ℝ) / 120) := by
        rw [hsqrt_η₀] at him_le
        calc _ ≤ (C_im * (Real.sqrt 2 * (n : ℝ) ^ (-(39 : ℝ) / 120))) / ((n : ℝ) * η₀) :=
              div_le_div_of_nonneg_right him_le (by positivity)
          _ = (C_im * Real.sqrt 2) *
                ((n : ℝ) ^ (-(39 : ℝ) / 120) * (n : ℝ) ^ (-(21 : ℝ) / 60)) := by
              rw [div_eq_mul_inv, hinv_nη]; ring
          _ = (C_im * Real.sqrt 2) * (n : ℝ) ^ (-(81 : ℝ) / 120) := by
              rw [rpow_mul_rpow hn1]; congr 2; norm_num
      calc _ ≤ Real.sqrt ((C_im * Real.sqrt 2) * (n : ℝ) ^ (-(81 : ℝ) / 120)) :=
            Real.sqrt_le_sqrt hdiv_le
        _ = Real.sqrt (C_im * Real.sqrt 2) * (n : ℝ) ^ (-(81 : ℝ) / 240) := by
            rw [sqrt_mul_rpow hn1 (by positivity)]; congr 2; norm_num
    have hp1 : (n : ℝ) ^ ((1 : ℝ) / 60) *
        (Real.sqrt (C_im * Real.sqrt 2) * (n : ℝ) ^ (-(81 : ℝ) / 240)) =
        Real.sqrt (C_im * Real.sqrt 2) * (n : ℝ) ^ (-(77 : ℝ) / 240) := by
      have hpow : (n : ℝ) ^ ((1 : ℝ) / 60) * (n : ℝ) ^ (-(81 : ℝ) / 240) =
          (n : ℝ) ^ (-(77 : ℝ) / 240) := by
        rw [rpow_mul_rpow hn1]; congr 1; norm_num
      linear_combination Real.sqrt (C_im * Real.sqrt 2) * hpow
    have hp2 : (n : ℝ) ^ ((1 : ℝ) / 60) * ((n : ℝ) * η₀)⁻¹ = (n : ℝ) ^ (-(40 : ℝ) / 120) := by
      rw [hinv_nη, rpow_mul_rpow hn1]; congr 1; norm_num
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hsq_le (le_refl (((n : ℝ) * η₀)⁻¹)))
      (by positivity : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 60))
    linarith
  have hv1 := (norm_col_eq_one_of_conjTranspose_mul_self hVn j₁).le
  have hv2 := (norm_col_eq_one_of_conjTranspose_mul_self hVn j₂).le
  refine (measureReal_mono ?_).trans (hiso n hn hw_dom _ _ hv1 hv2)
  intro ω hω
  exact lt_of_le_of_lt hctrl_le hω

end Helpers

/-- **Clause 1 of Johnstone--BBP spiked edge universality**: when `r = 0` or `θ 0 < bbpThreshold γ`,
the Airy-rescaled largest eigenvalue of `spikedSampleCov θ (V n) (X n)` converges in distribution
to `tracyWidomGOECdf` for real ensembles and to `tracyWidomGUECdf` for complex ensembles. -/
theorem tendsto_spiked_bbpRescaled_tracyWidom_clause1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    {r : ℕ} (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    (θ : Fin r → ℝ) (hanti : StrictAnti θ)
    (hθ_gt : ∀ j : Fin r, -1 < θ j)
    (hsub : r = 0 ∨ ∃ hr : 0 < r, θ ⟨0, hr⟩ < bbpThreshold γ) (s : ℝ) :
    (IsRealDataEnsemble pDim X →
      Tendsto (fun n : ℕ ↦ P.real {ω |
        bbpRescaledTopEigenvalue n (spikedSampleCov θ (V n) (X n ω))
          (isHermitian_spikedSampleCov θ (V n) (X n ω)) ≤ s})
        atTop (nhds (tracyWidomGOECdf s))) ∧
    (IsComplexDataEnsemble (fun _ ↦ P) pDim X →
      Tendsto (fun n : ℕ ↦ P.real {ω |
        bbpRescaledTopEigenvalue n (spikedSampleCov θ (V n) (X n ω))
          (isHermitian_spikedSampleCov θ (V n) (X n ω)) ≤ s})
        atTop (nhds (tracyWidomGUECdf s))) := by
  rcases hsub with rfl | ⟨hr, hθ0⟩
  · have hset (n : ℕ) : {ω | bbpRescaledTopEigenvalue n (spikedSampleCov θ (V n) (X n ω))
        (isHermitian_spikedSampleCov θ (V n) (X n ω)) ≤ s} =
      {ω | bbpRescaledTopEigenvalue n (X n ω * (X n ω)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)) ≤ s} := by
      ext ω; simp only [Set.mem_ofPred_eq, bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def]
      by_cases hp : 0 < pDim n <;> simp [hp, spikedSampleCov_zero_rank]
    exact ⟨fun hR ↦ (tendsto_sampleCov_bbpRescaled_tracyWidomGOE hX hR hγ hratio s).congr
        fun n ↦ congrArg P.real (hset n).symm,
      fun hC ↦ (tendsto_sampleCov_bbpRescaled_tracyWidomGUE hX hC hγ hratio s).congr
        fun n ↦ congrArg P.real (hset n).symm⟩
  · have hp1 : ∀ n ≥ 1, 1 ≤ pDim n := fun n hn ↦
      ((isSampleCovarianceDataEnsemble_def (fun _ ↦ P) pDim X μ).mp hX n hn).1
    obtain ⟨γMin, γMax, hγMin, hγ_lo, hγ_hi, hγ_bounds⟩ :=
      exists_aspectRatio_bounds_of_tendsto hγ hratio hp1
    have hγ_le : γMin ≤ γMax := hγ_lo.trans hγ_hi
    have hrigid : Tendsto (fun n : ℕ ↦ P.real {ω | ∃ hp : 0 < pDim n,
        marchenkoPasturUpperEdge ((pDim n : ℝ) / n) + (n : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 60) <
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
            ⟨0, by simpa using hp⟩})
        atTop (nhds 0) := by
      obtain ⟨N₀, _, hbd⟩ := sampleCovariance_upperEdge_eigenvalue_bound hγMin hγ_le hX hγ_bounds
        (show (0 : ℝ) < 1 / 60 by norm_num) (show (0 : ℝ) < 2 by norm_num)
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ hbd n hn⟩)
        (tendsto_natCast_rpow_neg (show -(2 : ℝ) < 0 by norm_num))
    have hcount := fun t ↦ tendsto_spiked_edge_count_zero hX hγ hγMin hγ_le hratio hγ_bounds t
    have hdeloc := fun j ↦ tendsto_spiked_edge_deloc_zero hX hγMin hγ_le hγ_bounds V hV j
    have hiso := fun t j₁ j₂ ↦
      tendsto_spiked_edge_iso_zero hX hγ hγMin hγ_le hratio hγ_bounds V hV t j₁ j₂
    constructor
    · intro hR
      have hunsp (t : ℝ) := tendsto_sampleCov_bbpRescaled_tracyWidomGOE hX hR hγ hratio t
      have hres := tendsto_spiked_bbpRescaled_of_unspiked hγ hratio hr V hV hanti hθ_gt hθ0
        continuous_tracyWidomGOECdf_zfc (fun t ↦ by
          simpa only [bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def] using hunsp t)
        hrigid hcount hdeloc hiso s
      simpa only [bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def, spikedSampleCov_def,
        isHermitian_spikedSampleCov] using hres
    · intro hC
      have hunsp (t : ℝ) := tendsto_sampleCov_bbpRescaled_tracyWidomGUE hX hC hγ hratio t
      have hres := tendsto_spiked_bbpRescaled_of_unspiked hγ hratio hr V hV hanti hθ_gt hθ0
        continuous_tracyWidomGUECdf_zfc (fun t ↦ by
          simpa only [bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def] using hunsp t)
        hrigid hcount hdeloc hiso s
      simpa only [bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def, spikedSampleCov_def,
        isHermitian_spikedSampleCov] using hres

end ProbabilityTheory
