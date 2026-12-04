/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.BilinearResolvent
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.BulkEdgeExclusion
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SecularInertia

/-!
# Spiked Independent PSD Product Outlier & Phase-Transition Proof

This module combines the uniform edge exclusion and lifted LSD (`BulkEdgeExclusion`), bilinear
resolvent concentration (`BilinearResolvent`), and the shifted-bulk Woodbury / double Schur
congruence / Weyl secular machinery (`SpikeSplit`, `SecularInertia`) to prove the full rank-`r`
Baik–Ben Arous–Péché / Pan / Nadakuditi–Silverstein phase transition for independent random PSD
product ensembles (`spiked_independentPSDProduct_phaseTransition_inProb_proof`).

## Main results

* `ProbabilityTheory.exists_vertical_generalizedCompanionMPStieltjes_close`: vertical boundary
  limit `generalizedCompanionMPStieltjes c H (silversteinPsi c H ξ + i y) → -ξ⁻¹` as `y → 0⁺`.
* `ProbabilityTheory.exists_bcf_nhds_bilinear_anisotropicResolvent_sub_le`: uniform-in-`(A, u, v)`
  concentration of `uᴴ (R(A, Z_k, z) - (-z (I + m₀(z) A))⁻¹) v` on BCF neighborhoods of `H₀`.
* `ProbabilityTheory.exists_bcf_nhds_secWReal_close`: uniform-in-`A` concentration of the real
  `r × r` secular quadratic form `secWReal` around `-ξ⁻¹ I_r` at `x = silversteinPsi c₀ H₀ ξ`.
* `ProbabilityTheory.spiked_independentPSDProduct_phaseTransition_inProb_proof`: complete proof
  of the spiked independent PSD product phase transition in probability.
-/

public section

open Filter MeasureTheory Set Topology Complex
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal
  BoundedContinuousFunction

namespace ProbabilityTheory

section HelperUtilities

/-- For any real square matrix `M`, `‖M‖ ≤ ‖ofRealMat M‖` in `L²` operator norm. -/
lemma l2_opNorm_le_l2_opNorm_ofRealMat {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    ‖M‖ ≤ ‖ofRealMat M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  change ‖M.toEuclideanLin x‖ ≤ ‖ofRealMat M‖ * ‖x‖
  let xc : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 fun i ↦ (x i : ℂ)
  have hxc_norm : ‖xc‖ = ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg xc), ← Real.sqrt_sq (norm_nonneg x),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xc, Complex.norm_real]
  have hMxc_norm : ‖(ofRealMat M).toEuclideanLin xc‖ = ‖M.toEuclideanLin x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg ((ofRealMat M).toEuclideanLin xc)),
      ← Real.sqrt_sq (norm_nonneg (M.toEuclideanLin x)),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry : ((ofRealMat M).toEuclideanLin xc) i = (((M.toEuclideanLin x) i : ℝ) : ℂ) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, xc,
        ofRealMat_apply]
    rw [hentry, Complex.norm_real]
  rw [← hMxc_norm, ← hxc_norm]
  exact (ofRealMat M).l2_opNorm_mulVec xc

/-- Vertical boundary limit of `generalizedCompanionMPStieltjes` at `x = silversteinPsi c H ξ`:
for any `y₀ > 0` and `ε > 0`, there exists `0 < y ≤ y₀` such that
`‖generalizedCompanionMPStieltjes c H (x + i y) - (-ξ⁻¹)‖ < ε`. -/
theorem exists_vertical_generalizedCompanionMPStieltjes_close {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {c ξ y₀ ε : ℝ} (hc : 0 < c)
    (hξ : silversteinSpikeThreshold c H < ξ) (hy₀ : 0 < y₀) (hε : 0 < ε) :
    ∃ y : ℝ, 0 < y ∧ y ≤ y₀ ∧
      ‖generalizedCompanionMPStieltjes c H ((silversteinPsi c H ξ : ℂ) + (y : ℂ) * I) -
          ((-(ξ⁻¹) : ℝ) : ℂ)‖ < ε := by
  let μ := generalizedMarchenkoPasturMeasure c H
  set x : ℝ := silversteinPsi c H ξ
  have hμ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH
  have := hμ.isProbabilityMeasure
  have hξ_pos : 0 < ξ :=
    hH.upperSupportEdge_nonneg.trans_lt
      ((upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hξ)
  have hu_lt : upperSupportEdge μ < x :=
    upperSupportEdge_generalizedMarchenkoPasturMeasure_lt_silversteinPsi hH hc hξ
  have hx_pos : 0 < x := hμ.upperSupportEdge_nonneg.trans_lt hu_lt
  have hgap_pos : 0 < x - upperSupportEdge μ := sub_pos.mpr hu_lt
  have hint_sub : Integrable (fun s : ℝ ↦ (s - x)⁻¹) μ :=
    hμ.integrable_of_continuousOn (ContinuousOn.inv₀
      (continuousOn_id.sub continuousOn_const) fun _ hs ↦ by linarith [hs.2])
  have hint_rel : ∫ s : ℝ, s / (x - s) ∂μ = -x * (∫ s : ℝ, (s - x)⁻¹ ∂μ) - 1 := by
    have hcongr : (∫ s : ℝ, s / (x - s) ∂μ) = ∫ s : ℝ, (-x * (s - x)⁻¹ - 1) ∂μ :=
      integral_congr_ae <| hμ.ae_mem_Icc_upperSupportEdge.mono fun s ⟨_, hsu⟩ ↦ by
        field_simp [sub_ne_zero.mpr (hsu.trans_lt hu_lt).ne',
          sub_ne_zero.mpr (hsu.trans_lt hu_lt).ne]; ring
    rw [hcongr, integral_sub (hint_sub.const_mul (-x)) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hself := silversteinPsi_generalizedMarchenkoPasturMeasure_self hH hc hξ
  rw [silversteinPsi_def, hint_rel] at hself
  have hval : c * (∫ s : ℝ, (s - x)⁻¹ ∂μ) + (c - 1) / x = -(ξ⁻¹) := by
    have h1 : x * (1 - c - x * (c * ∫ s : ℝ, (s - x)⁻¹ ∂μ)) = x ^ 2 / ξ := by
      linarith [hself]
    have h2 : 1 - c - x * (c * ∫ s : ℝ, (s - x)⁻¹ ∂μ) = x / ξ := by
      have hmul : x * (1 - c - x * (c * ∫ s : ℝ, (s - x)⁻¹ ∂μ)) = x * (x / ξ) := by
        rw [h1]; ring
      exact mul_left_cancel₀ hx_pos.ne' hmul
    field_simp [hx_pos.ne', hξ_pos.ne'] at h2 ⊢
    linarith
  let y : ℝ := min y₀ (min (ε * (x - upperSupportEdge μ) ^ 2 / (4 * (c + 1)))
    (ε * x ^ 2 / (4 * (|c - 1| + 1))))
  have hy_pos : 0 < y := lt_min hy₀ (lt_min (by positivity) (by positivity))
  refine ⟨y, hy_pos, min_le_left _ _, ?_⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_im : 0 < z.im := by simp [z, hy_pos]
  have hrel_z : generalizedCompanionMPStieltjes c H z =
      (c : ℂ) * resolventTransform μ z + ((c : ℂ) - 1) / z := by
    rw [← resolventTransform_generalizedCompanionMPMeasure hc.le hH hz_im]
    exact resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc hH hz_im
  have hreal_lim : ((-(ξ⁻¹) : ℝ) : ℂ) =
      (c : ℂ) * ((∫ s : ℝ, (s - x)⁻¹ ∂μ : ℝ) : ℂ) + ((c : ℂ) - 1) / (x : ℂ) := by
    rw [← hval]; push_cast; ring
  have hint_diff : ‖resolventTransform μ z - ((∫ s : ℝ, (s - x)⁻¹ ∂μ : ℝ) : ℂ)‖ ≤
      y / (x - upperSupportEdge μ) ^ 2 := by
    have hcoe : ((∫ s : ℝ, (s - x)⁻¹ ∂μ : ℝ) : ℂ) = ∫ s : ℝ, ((s : ℂ) - (x : ℂ))⁻¹ ∂μ := by
      rw [show ((∫ s : ℝ, (s - x)⁻¹ ∂μ : ℝ) : ℂ) =
          Complex.ofRealCLM (∫ s : ℝ, (s - x)⁻¹ ∂μ) from rfl,
        ← Complex.ofRealCLM.integral_comp_comm hint_sub]
      refine integral_congr_ae (ae_of_all _ fun s ↦ by simp)
    have hint_z : Integrable (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) μ := by
      refine hμ.integrable_of_continuousOn ?_
      refine ContinuousOn.inv₀ (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
        fun s _ h0 ↦ ?_
      have him := congrArg Complex.im h0
      simp [z] at him; linarith
    have hint_x : Integrable (fun s : ℝ ↦ ((s : ℂ) - (x : ℂ))⁻¹) μ :=
      hμ.integrable_of_continuousOn (ContinuousOn.inv₀
        (Complex.continuous_ofReal.continuousOn.sub continuousOn_const) fun s hs h0 ↦ by
          have hre := congrArg Complex.re h0
          simp at hre; linarith [hs.2])
    rw [resolventTransform_apply,
      show (fun s : ℝ ↦ resolvent (R := ℝ) z s) = (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) from
        funext fun s ↦ by simp [resolvent, Ring.inverse_eq_inv'],
      hcoe, ← integral_sub hint_z hint_x]
    calc ‖∫ s : ℝ, (((s : ℂ) - z)⁻¹ - ((s : ℂ) - (x : ℂ))⁻¹) ∂μ‖
        ≤ ∫ s : ℝ, ‖((s : ℂ) - z)⁻¹ - ((s : ℂ) - (x : ℂ))⁻¹‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _s : ℝ, (y / (x - upperSupportEdge μ) ^ 2) ∂μ := by
          refine integral_mono_ae (hint_z.sub hint_x).norm (integrable_const _) ?_
          filter_upwards [hμ.ae_mem_Icc_upperSupportEdge] with s ⟨_, hsu⟩
          have hsx_ne : (s : ℂ) - (x : ℂ) ≠ 0 := fun h0 ↦ by
            have hre := congrArg Complex.re h0; simp at hre; linarith
          have hsz_ne : (s : ℂ) - z ≠ 0 := fun h0 ↦ by
            have him := congrArg Complex.im h0; simp [z] at him; linarith
          have hident : ((s : ℂ) - z)⁻¹ - ((s : ℂ) - (x : ℂ))⁻¹ =
              ((y : ℂ) * I) / (((s : ℂ) - z) * ((s : ℂ) - (x : ℂ))) := by
            field_simp [hsz_ne, hsx_ne]; simp [z]
          have hsx_lb : x - upperSupportEdge μ ≤ ‖(s : ℂ) - (x : ℂ)‖ := by
            calc x - upperSupportEdge μ ≤ x - s := by linarith
              _ ≤ |(s - x)| := by rw [abs_of_neg (by linarith)]; linarith
              _ = |((s : ℂ) - (x : ℂ)).re| := by simp
              _ ≤ ‖(s : ℂ) - (x : ℂ)‖ := Complex.abs_re_le_norm _
          have hsz_lb : x - upperSupportEdge μ ≤ ‖(s : ℂ) - z‖ := by
            calc x - upperSupportEdge μ ≤ x - s := by linarith
              _ ≤ |(s - x)| := by rw [abs_of_neg (by linarith)]; linarith
              _ = |((s : ℂ) - z).re| := by simp [z]
              _ ≤ ‖(s : ℂ) - z‖ := Complex.abs_re_le_norm _
          rw [hident, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hy_pos, Complex.norm_I, mul_one, sq]
          exact div_le_div_of_nonneg_left hy_pos.le (mul_pos hgap_pos hgap_pos)
            (mul_le_mul hsz_lb hsx_lb hgap_pos.le (norm_nonneg _))
      _ = y / (x - upperSupportEdge μ) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hdiv_diff : ‖((c : ℂ) - 1) / z - ((c : ℂ) - 1) / (x : ℂ)‖ ≤ |c - 1| * y / x ^ 2 := by
    have hz_ne : z ≠ 0 := fun h0 ↦ by have him := congrArg Complex.im h0; simp [z] at him; linarith
    have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
    have hident : ((c : ℂ) - 1) / z - ((c : ℂ) - 1) / (x : ℂ) =
        -((c : ℂ) - 1) * ((y : ℂ) * I) / (z * (x : ℂ)) := by
      field_simp [hz_ne, hx_ne]; simp [z]; ring
    have hz_lb : x ≤ ‖z‖ := by
      calc x = |z.re| := by simp [z, abs_of_pos hx_pos]
        _ ≤ ‖z‖ := Complex.abs_re_le_norm z
    rw [hident, norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hy_pos, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx_pos, show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, sq]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hy_pos.le) (mul_pos hx_pos hx_pos)
      (mul_le_mul_of_nonneg_right hz_lb hx_pos.le)
  have ht1 : ‖(c : ℂ) * (resolventTransform μ z - ((∫ s : ℝ, (s - x)⁻¹ ∂μ : ℝ) : ℂ))‖ < ε / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    have hy1 : y ≤ ε * (x - upperSupportEdge μ) ^ 2 / (4 * (c + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc c * ‖resolventTransform μ z - ((∫ s : ℝ, (s - x)⁻¹ ∂μ : ℝ) : ℂ)‖
        ≤ c * (y / (x - upperSupportEdge μ) ^ 2) := mul_le_mul_of_nonneg_left hint_diff hc.le
      _ ≤ c * (ε / (4 * (c + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          rw [div_le_iff₀ (sq_pos_of_pos hgap_pos)]
          have h1 : ε / (4 * (c + 1)) * (x - upperSupportEdge μ) ^ 2 =
              ε * (x - upperSupportEdge μ) ^ 2 / (4 * (c + 1)) := by ring
          linarith
      _ < (c + 1) * (ε / (4 * (c + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp [show (c + 1 : ℝ) ≠ 0 by positivity]
      _ < ε / 2 := by linarith
  have ht2 : ‖((c : ℂ) - 1) / z - ((c : ℂ) - 1) / (x : ℂ)‖ < ε / 2 := by
    have hy2 : y ≤ ε * x ^ 2 / (4 * (|c - 1| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc ‖((c : ℂ) - 1) / z - ((c : ℂ) - 1) / (x : ℂ)‖
        ≤ |c - 1| * y / x ^ 2 := hdiv_diff
      _ ≤ |c - 1| * (ε * x ^ 2 / (4 * (|c - 1| + 1))) / x ^ 2 := by gcongr
      _ = |c - 1| * (ε / (4 * (|c - 1| + 1))) := by field_simp [hx_pos.ne']
      _ < (|c - 1| + 1) * (ε / (4 * (|c - 1| + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp [show (|c - 1| + 1 : ℝ) ≠ 0 by positivity]
      _ < ε / 2 := by linarith
  rw [hrel_z, hreal_lim,
    show ((c : ℂ) * resolventTransform μ z + ((c : ℂ) - 1) / z) -
        ((c : ℂ) * ((∫ s : ℝ, (s - x)⁻¹ ∂μ : ℝ) : ℂ) + ((c : ℂ) - 1) / (x : ℂ)) =
      (c : ℂ) * (resolventTransform μ z - ((∫ s : ℝ, (s - x)⁻¹ ∂μ : ℝ) : ℂ)) +
      (((c : ℂ) - 1) / z - ((c : ℂ) - 1) / (x : ℂ)) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

end HelperUtilities

section UniformBilinearResolvent

private lemma norm_bilinear_le_l2_opNorm {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ)
    {u v : Fin p → ℂ} (hu : ∑ i : Fin p, ‖u i‖ ^ 2 = 1) (hv : ∑ i : Fin p, ‖v i‖ ^ 2 = 1) :
    ‖star u ⬝ᵥ (M *ᵥ v)‖ ≤ ‖M‖ := by
  let uE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 u
  let vE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 v
  have hinner : inner ℂ uE (M.toEuclideanLin vE) = star u ⬝ᵥ (M *ᵥ v) := by
    simp [uE, vE, PiLp.inner_apply, dotProduct, RCLike.star_def, mul_comm]
  have huE : ‖uE‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg uE), EuclideanSpace.norm_sq_eq, hu, Real.sqrt_one]
  have hvE : ‖vE‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg vE), EuclideanSpace.norm_sq_eq, hv, Real.sqrt_one]
  calc ‖star u ⬝ᵥ (M *ᵥ v)‖ = ‖inner ℂ uE (M.toEuclideanLin vE)‖ := by rw [hinner]
    _ ≤ ‖uE‖ * ‖M.toEuclideanLin vE‖ := norm_inner_le_norm _ _
    _ ≤ ‖uE‖ * (‖M‖ * ‖vE‖) := by gcongr; exact M.l2_opNorm_mulVec vE
    _ = ‖M‖ := by rw [huE, hvE, one_mul, mul_one]

private lemma l2_opNorm_anisotropicResolvent_sub_le {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z W : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖anisotropicResolvent A Z z - anisotropicResolvent A W z‖ ≤
      z.im⁻¹ ^ 2 * ‖Matrix.anisotropicSampleCovariance A Z -
        Matrix.anisotropicSampleCovariance A W‖ := by
  let MZ := ofRealMat (Matrix.anisotropicSampleCovariance A Z)
  let MW := ofRealMat (Matrix.anisotropicSampleCovariance A W)
  have hMZ_h : MZ.IsHermitian := by
    rw [Matrix.IsHermitian, ← ofRealMat_conjTranspose]
    exact congrArg ofRealMat (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_anisotropicSampleCovariance A Z).eq)
  have hMW_h : MW.IsHermitian := by
    rw [Matrix.IsHermitian, ← ofRealMat_conjTranspose]
    exact congrArg ofRealMat (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_anisotropicSampleCovariance A W).eq)
  have huZ := isUnit_det_hermitian_sub_smul_one_complex hMZ_h hz
  have huW := isUnit_det_hermitian_sub_smul_one_complex hMW_h hz
  have hid : anisotropicResolvent A Z z - anisotropicResolvent A W z =
      -(anisotropicResolvent A Z z *
        ofRealMat (Matrix.anisotropicSampleCovariance A Z -
          Matrix.anisotropicSampleCovariance A W) *
        anisotropicResolvent A W z) := by
    rw [anisotropicResolvent_def, anisotropicResolvent_def, ofRealMat_sub]
    have hl : (MZ - z • 1)⁻¹ * (MZ - z • 1) = 1 := Matrix.nonsing_inv_mul _ huZ
    have hr : (MW - z • 1) * (MW - z • 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ huW
    have hdiff : MZ - MW = (MZ - z • 1) - (MW - z • 1) := by abel
    change (MZ - z • 1)⁻¹ - (MW - z • 1)⁻¹ = -((MZ - z • 1)⁻¹ * (MZ - MW) * (MW - z • 1)⁻¹)
    rw [hdiff, Matrix.mul_sub, Matrix.sub_mul, hl, Matrix.one_mul, Matrix.mul_assoc, hr,
      Matrix.mul_one, neg_sub]
  rw [hid, norm_neg]
  have hRZ := l2_opNorm_anisotropicResolvent_le A Z hz
  have hRW := l2_opNorm_anisotropicResolvent_le A W hz
  have hMdiff := l2_opNorm_ofRealMat_le
    (Matrix.anisotropicSampleCovariance A Z - Matrix.anisotropicSampleCovariance A W)
  calc ‖anisotropicResolvent A Z z *
        ofRealMat (Matrix.anisotropicSampleCovariance A Z -
          Matrix.anisotropicSampleCovariance A W) *
        anisotropicResolvent A W z‖
      ≤ ‖anisotropicResolvent A Z z *
          ofRealMat (Matrix.anisotropicSampleCovariance A Z -
            Matrix.anisotropicSampleCovariance A W)‖ *
          ‖anisotropicResolvent A W z‖ := norm_mul_le _ _
    _ ≤ (‖anisotropicResolvent A Z z‖ *
          ‖ofRealMat (Matrix.anisotropicSampleCovariance A Z -
            Matrix.anisotropicSampleCovariance A W)‖) *
          ‖anisotropicResolvent A W z‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (z.im⁻¹ * ‖Matrix.anisotropicSampleCovariance A Z -
          Matrix.anisotropicSampleCovariance A W‖) * z.im⁻¹ := by gcongr
    _ = z.im⁻¹ ^ 2 * ‖Matrix.anisotropicSampleCovariance A Z -
          Matrix.anisotropicSampleCovariance A W‖ := by ring

private lemma l2_opNorm_detResolvent_sub_limit_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : AEMeasurable W P)
    {z m₀ : ℂ} (hz : 0 < z.im) (hm₀ : (-z * m₀).im ≤ 0) :
    ‖detResolvent P A W z -
        (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m₀ • ofRealMat A))⁻¹‖ ≤
      z.im⁻¹ ^ 2 * ‖A‖ * ‖detBeta P A W z - (-z * m₀)‖ := by
  have hb_im : (detBeta P A W z).im ≤ 0 := (detBeta_spec hA hW hz).2.2.1
  have hspec1 := inv_smul_ofRealMat_sub_smul_one_spec hA hz hb_im
  have hspec2 := inv_smul_ofRealMat_sub_smul_one_spec hA hz hm₀
  have hform : -z • ((1 : Matrix (Fin p) (Fin p) ℂ) + m₀ • ofRealMat A) =
      (-z * m₀) • ofRealMat A - z • (1 : Matrix (Fin p) (Fin p) ℂ) := by
    rw [smul_add, smul_smul, neg_smul, sub_eq_add_neg, add_comm]
  rw [detResolvent_def, hform]
  set M₁ := detBeta P A W z • ofRealMat A - z • (1 : Matrix (Fin p) (Fin p) ℂ)
  set M₂ := (-z * m₀) • ofRealMat A - z • (1 : Matrix (Fin p) (Fin p) ℂ)
  have hu₁ : IsUnit M₁.det := (Matrix.isUnit_iff_isUnit_det M₁).mp hspec1.1
  have hu₂ : IsUnit M₂.det := (Matrix.isUnit_iff_isUnit_det M₂).mp hspec2.1
  have hid : M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (((-z * m₀) - detBeta P A W z) • ofRealMat A) * M₂⁻¹ := by
    have hl : M₁⁻¹ * M₁ = 1 := Matrix.nonsing_inv_mul M₁ hu₁
    have hr : M₂ * M₂⁻¹ = 1 := Matrix.mul_nonsing_inv M₂ hu₂
    have hdiff : ((-z * m₀) - detBeta P A W z) • ofRealMat A = M₂ - M₁ := by
      dsimp only [M₁, M₂]; rw [sub_smul]; abel
    rw [hdiff, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hr, Matrix.mul_one, hl,
      Matrix.one_mul]
  rw [hid, Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_sub_rev]
  calc ‖detBeta P A W z - (-z * m₀)‖ * ‖M₁⁻¹ * ofRealMat A * M₂⁻¹‖
      ≤ ‖detBeta P A W z - (-z * m₀)‖ * (‖M₁⁻¹ * ofRealMat A‖ * ‖M₂⁻¹‖) := by
        gcongr; exact norm_mul_le _ _
    _ ≤ ‖detBeta P A W z - (-z * m₀)‖ * ((‖M₁⁻¹‖ * ‖ofRealMat A‖) * ‖M₂⁻¹‖) := by
        gcongr; exact norm_mul_le _ _
    _ ≤ ‖detBeta P A W z - (-z * m₀)‖ * ((z.im⁻¹ * ‖A‖) * z.im⁻¹) := by
        gcongr
        · exact hspec1.2.1
        · exact l2_opNorm_ofRealMat_le A
        · exact hspec2.2.1
    _ = z.im⁻¹ ^ 2 * ‖A‖ * ‖detBeta P A W z - (-z * m₀)‖ := by ring

/-- **Uniform-in-`(A, u, v)` fixed-`z` bilinear resolvent concentration**: for any compactly
supported nonnegative probability measure `H₀`, norm cap `C_A ≥ 0`, `z ∈ ℂ⁺`, and `ε > 0`, there
is a finite-BCF neighborhood `(Φ, ε_Φ)` of `H₀` and `δ k → 0` such that eventually for ALL PSD
`A` with `‖A‖ ≤ C_A` in `(Φ, ε_Φ)` and ALL complex unit vectors `u, v`,
`P {ε ≤ ‖uᴴ (R(A, Z_k, z) - (-z (I + m₀(z) A))⁻¹) v‖} ≤ δ k`. -/
theorem exists_bcf_nhds_bilinear_anisotropicResolvent_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c₀ M₄ C_A ε : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c₀) (hCA : 0 ≤ C_A)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀)
    {z : ℂ} (hz : 0 < z.im) (hε : 0 < ε) :
    ∃ (Φ : Finset (ℝ →ᵇ ℝ)) (ε_Φ : ℝ) (δ : ℕ → ℝ≥0∞),
      0 < ε_Φ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop,
        ∀ {A : Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : A.PosSemidef),
          ‖A‖ ≤ C_A →
          (∀ f ∈ Φ, |∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) -
              ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
          ∀ (u v : Fin (p k) → ℂ),
            (∑ i : Fin (p k), ‖u i‖ ^ 2) = 1 → (∑ i : Fin (p k), ‖v i‖ ^ 2) = 1 →
            P {ω | ε ≤ ‖star u ⬝ᵥ
              ((anisotropicResolvent A (Z k ω) z -
                (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) +
                  generalizedCompanionMPStieltjes c₀ H₀ z • ofRealMat A))⁻¹) *ᵥ v)‖} ≤
              δ k := by
  have hc₀_pos : 0 < c₀ := hS.aspectRatio_pos
  have hM4_nn : 0 ≤ M₄ := by
    have h0 := (hZ 0).integral_pow_four_entry_le
      (Classical.arbitrary (Fin (p 0))) ⟨0, hS.sampleSize_pos 0⟩
    exact le_trans (integral_nonneg fun _ ↦ by positivity) h0
  obtain ⟨φ, _hφ_meas, hW_bdd, hdiff⟩ := exists_truncRescale_approximation hS hZ hUI
  let W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := fun k ω ↦ φ k (Z k ω)
  set m₀ : ℂ := generalizedCompanionMPStieltjes c₀ H₀ z
  have hm₀_im : (-z * m₀).im ≤ 0 := by
    simpa [neg_mul] using im_neg_mul_generalizedCompanionMPStieltjes_nonpos hc₀_pos.le hH₀ hz
  set ε_β : ℝ := (ε / 3) * z.im ^ 2 / (C_A + 1)
  have hε_β : 0 < ε_β := by positivity
  obtain ⟨Φ, ε_Φ, hεΦ, hdet⟩ := exists_bcf_nhds_detBeta_and_companionStieltjes_sub_lt
    hS (by positivity) hCA hH₀ hW_bdd hz hε_β
  let U_bilin : ℕ → ℝ := fun k ↦
    2 * (2 * M₄ + 3) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / ((n k : ℝ) * z.im ^ 4) +
      2 * ((‖z‖ / z.im) ^ 2 * C_A ^ 2 / ((n k : ℝ) * z.im ^ 3) +
        √(betaErrSq (p k) (n k) (2 * M₄) C_A z) * √(2 * M₄ + 3) * C_A / z.im ^ 2) ^ 2
  have hU_lim : Tendsto U_bilin atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
    have hpn : Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c₀) := hS.tendsto_aspectRatio
    have hbeta : Tendsto (fun k ↦ betaErrSq (p k) (n k) (2 * M₄) C_A z) atTop (𝓝 0) := by
      let B : ℕ → ℝ := fun k ↦
        3 * (‖z‖ / z.im) ^ 4 *
          (2 * (2 * M₄) * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2 * (n k : ℝ)⁻¹ +
           C_A ^ 2 / z.im ^ 2 * ((n k : ℝ)⁻¹) ^ 2 +
           4 * (2 * M₄) * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 4 * (‖z‖ / z.im) ^ 2 *
             (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
             z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2)
      have hB : Tendsto B atTop (𝓝 0) := by
        have ht1 : Tendsto (fun k ↦
            2 * (2 * M₄) * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 2 / z.im ^ 2 * (n k : ℝ)⁻¹)
            atTop (𝓝 0) := by
          simpa using (((hpn.const_mul (2 * (2 * M₄))).mul_const (C_A ^ 2)).div_const
            (z.im ^ 2)).mul hinv_n
        have ht2 : Tendsto (fun k ↦ C_A ^ 2 / z.im ^ 2 * ((n k : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
          simpa using (hinv_n.pow 2).const_mul (C_A ^ 2 / z.im ^ 2)
        have hin : Tendsto (fun k ↦
            1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2)
            atTop (𝓝 _) :=
          ((((hpn.pow 2).mul_const (C_A ^ 2)).mul_const ((‖z‖ / z.im) ^ 2)).div_const
            (z.im ^ 2)).const_add 1
        have ht3 : Tendsto (fun k ↦
            4 * (2 * M₄) * ((p k : ℝ) / (n k : ℝ)) * C_A ^ 4 * (‖z‖ / z.im) ^ 2 *
              (1 + ((p k : ℝ) / (n k : ℝ)) ^ 2 * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 2) /
              z.im ^ 4 * ((n k : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
          simpa using ((((((hpn.const_mul (4 * (2 * M₄))).mul_const (C_A ^ 4)).mul_const
            ((‖z‖ / z.im) ^ 2)).mul hin).div_const (z.im ^ 4)).mul (hinv_n.pow 2))
        simpa [B] using ((ht1.add ht2).add ht3).const_mul (3 * (‖z‖ / z.im) ^ 4)
      refine hB.congr fun k ↦ ?_
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      rw [betaErrSq_def]; dsimp only [B]; field_simp [hn_pos.ne', hz.ne']
    have ht1 : Tendsto (fun k ↦
        2 * (2 * M₄ + 3) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / ((n k : ℝ) * z.im ^ 4)) atTop (𝓝 0) := by
      have h : Tendsto (fun k ↦
          2 * (2 * M₄ + 3) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 4 * (n k : ℝ)⁻¹)
          atTop (𝓝 0) := by
        simpa using hinv_n.const_mul (2 * (2 * M₄ + 3) * C_A ^ 2 * (‖z‖ / z.im) ^ 2 / z.im ^ 4)
      exact h.congr fun k ↦ by ring
    have ht2a : Tendsto (fun k ↦ (‖z‖ / z.im) ^ 2 * C_A ^ 2 / ((n k : ℝ) * z.im ^ 3))
        atTop (𝓝 0) := by
      have h : Tendsto (fun k ↦ (‖z‖ / z.im) ^ 2 * C_A ^ 2 / z.im ^ 3 * (n k : ℝ)⁻¹)
          atTop (𝓝 0) := by
        simpa using hinv_n.const_mul ((‖z‖ / z.im) ^ 2 * C_A ^ 2 / z.im ^ 3)
      exact h.congr fun k ↦ by ring
    have ht2b : Tendsto (fun k ↦
        √(betaErrSq (p k) (n k) (2 * M₄) C_A z) * √(2 * M₄ + 3) * C_A / z.im ^ 2)
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun k ↦ √(betaErrSq (p k) (n k) (2 * M₄) C_A z)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hbeta
      simpa using ((hsq.mul_const (√(2 * M₄ + 3))).mul_const C_A).div_const (z.im ^ 2)
    simpa [U_bilin] using ht1.add (((ht2a.add ht2b).pow 2).const_mul 2)
  have hW_op : Tendsto (fun k ↦ P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖})
      atTop (𝓝 0) :=
    tendsto_measure_l2_opNorm_sampleCovariance_gt_eventually hS (W := W) hW_bdd
  set ε_op : ℝ := (ε / 3) * z.im ^ 2
  have hε_op : 0 < ε_op := by positivity
  set δ_tr : ℝ := min 1 (ε_op / (2 * (C_A + 1) * (2 * √(32 * (2 + c₀)) + 1)))
  have hδ_tr : 0 < δ_tr := lt_min zero_lt_one (by positivity)
  have hdiff_lim : Tendsto (fun k ↦ P {ω | δ_tr ≤ ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω)‖})
      atTop (𝓝 0) := by
    have h := (tendstoInMeasure_iff_norm.mp hdiff) δ_tr hδ_tr
    simpa only [sub_zero, norm_norm] using h
  let δ : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (U_bilin k / (ε / 3) ^ 2) +
      P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} +
      P {ω | δ_tr ≤ ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω)‖}
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ENNReal.ofReal (U_bilin k / (ε / 3) ^ 2)) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hU_lim.div_const ((ε / 3) ^ 2)))
      simpa [Function.comp_def] using h
    simpa [δ] using (h1.add hW_op).add hdiff_lim
  refine ⟨Φ, ε_Φ, δ, hεΦ, hδ_lim, ?_⟩
  filter_upwards [hW_bdd, hdet] with k hWk hdetk
  intro A hA hAu hAΦ u v hu hv
  have hβ_lt : ‖detBeta P A (W k) z - (-z * m₀)‖ < ε_β := (hdetk hA hAu hAΦ).1
  have hdet_diff : ‖detResolvent P A (W k) z -
      (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) + m₀ • ofRealMat A))⁻¹‖ < ε / 3 := by
    calc ‖detResolvent P A (W k) z -
            (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) + m₀ • ofRealMat A))⁻¹‖
        ≤ z.im⁻¹ ^ 2 * ‖A‖ * ‖detBeta P A (W k) z - (-z * m₀)‖ :=
          l2_opNorm_detResolvent_sub_limit_le hA hWk.1.aemeasurable hz hm₀_im
      _ ≤ z.im⁻¹ ^ 2 * C_A * ε_β := by gcongr
      _ < z.im⁻¹ ^ 2 * (C_A + 1) * ε_β := by
          gcongr; linarith
      _ = ε / 3 := by
          dsimp only [ε_β]; field_simp [hz.ne', show (C_A + 1 : ℝ) ≠ 0 by positivity]
  have hsub : {ω | ε ≤ ‖star u ⬝ᵥ
        ((anisotropicResolvent A (Z k ω) z -
          (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) + m₀ • ofRealMat A))⁻¹) *ᵥ v)‖} ⊆
      {ω | ε / 3 ≤ ‖star u ⬝ᵥ
        ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖} ∪
      {ω | ε_op ≤ ‖Matrix.anisotropicSampleCovariance A (Z k ω) -
        Matrix.anisotropicSampleCovariance A (W k ω)‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω
    have hsplit : anisotropicResolvent A (Z k ω) z -
        (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) + m₀ • ofRealMat A))⁻¹ =
        (anisotropicResolvent A (Z k ω) z - anisotropicResolvent A (W k ω) z) +
        (anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) +
        (detResolvent P A (W k) z -
          (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) + m₀ • ofRealMat A))⁻¹) := by abel
    have h1 : ‖star u ⬝ᵥ
        ((anisotropicResolvent A (Z k ω) z - anisotropicResolvent A (W k ω) z) *ᵥ v)‖ <
        ε / 3 := by
      calc ‖star u ⬝ᵥ
              ((anisotropicResolvent A (Z k ω) z - anisotropicResolvent A (W k ω) z) *ᵥ v)‖
          ≤ ‖anisotropicResolvent A (Z k ω) z - anisotropicResolvent A (W k ω) z‖ :=
            norm_bilinear_le_l2_opNorm _ hu hv
        _ ≤ z.im⁻¹ ^ 2 * ‖Matrix.anisotropicSampleCovariance A (Z k ω) -
              Matrix.anisotropicSampleCovariance A (W k ω)‖ :=
            l2_opNorm_anisotropicResolvent_sub_le A (Z k ω) (W k ω) hz
        _ < z.im⁻¹ ^ 2 * ε_op := by gcongr; exact hnot.2
        _ = ε / 3 := by dsimp only [ε_op]; field_simp [hz.ne']
    have h3 : ‖star u ⬝ᵥ ((detResolvent P A (W k) z -
        (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) + m₀ • ofRealMat A))⁻¹) *ᵥ v)‖ <
        ε / 3 :=
      (norm_bilinear_le_l2_opNorm _ hu hv).trans_lt hdet_diff
    have htri : ‖star u ⬝ᵥ
        ((anisotropicResolvent A (Z k ω) z -
          (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) + m₀ • ofRealMat A))⁻¹) *ᵥ v)‖ < ε := by
      rw [hsplit, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt
        (by linarith [hnot.1])
    linarith
  have hmarkov : P {ω | ε / 3 ≤ ‖star u ⬝ᵥ
        ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖} ≤
      ENNReal.ofReal (U_bilin k / (ε / 3) ^ 2) := by
    have hL2 := integral_norm_bilinear_sub_detResolvent_sq_le (hS.sampleSize_pos k) hA hWk u v hz
    rw [hu, hv, mul_one, mul_one] at hL2
    have hbeta_mono : betaErrSq (p k) (n k) (2 * M₄) ‖A‖ z ≤
        betaErrSq (p k) (n k) (2 * M₄) C_A z := by
      simp only [betaErrSq_def]; gcongr
    have hL2_U : ∫ ω, ‖star u ⬝ᵥ
        ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖ ^ 2 ∂P ≤
        U_bilin k := by
      refine hL2.trans ?_
      dsimp only [U_bilin]
      gcongr
    have hbilin_meas : Measurable (fun B : Matrix (Fin (p k)) (Fin (p k)) ℂ ↦
        star u ⬝ᵥ (B *ᵥ v)) :=
      Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_const.mul <|
        Finset.measurable_fun_sum Finset.univ fun j _ ↦
          (Matrix.measurable_apply (i := i) (j := j)).mul measurable_const
    have hint_sq : Integrable (fun ω ↦ ‖star u ⬝ᵥ
        ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖ ^ 2) P := by
      have haesm : AEStronglyMeasurable (fun ω ↦ ‖star u ⬝ᵥ
          ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖ ^ 2) P :=
        (((hbilin_meas.comp ((measurable_anisotropicResolvent (n := n k) A z).sub
          measurable_const)).norm.pow_const 2).comp_aemeasurable
          hWk.1.aemeasurable).aestronglyMeasurable
      refine Integrable.of_bound haesm ((2 * z.im⁻¹) ^ 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖star u ⬝ᵥ
          ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖ ≤ 2 * z.im⁻¹ := by
        calc _ ≤ ‖anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z‖ :=
                norm_bilinear_le_l2_opNorm _ hu hv
          _ ≤ ‖anisotropicResolvent A (W k ω) z‖ + ‖detResolvent P A (W k) z‖ := norm_sub_le _ _
          _ ≤ z.im⁻¹ + z.im⁻¹ := add_le_add (l2_opNorm_anisotropicResolvent_le A (W k ω) hz)
                (l2_opNorm_detResolvent_le hA hWk.1.aemeasurable hz)
          _ = 2 * z.im⁻¹ := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hint_sq
      ((ε / 3) ^ 2)
    rw [Measure.real] at hmk
    have hset : {ω | ε / 3 ≤ ‖star u ⬝ᵥ
          ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖} ⊆
        {ω | (ε / 3) ^ 2 ≤ ‖star u ⬝ᵥ
          ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖ ^ 2} :=
      fun _ hω ↦ pow_le_pow_left₀ (div_nonneg hε.le (by norm_num)) hω 2
    have hreal : (P {ω | (ε / 3) ^ 2 ≤ ‖star u ⬝ᵥ
        ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖ ^ 2}).toReal ≤
        U_bilin k / (ε / 3) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (by positivity))]
      linarith
    calc P {ω | ε / 3 ≤ ‖star u ⬝ᵥ
            ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖}
        ≤ P {ω | (ε / 3) ^ 2 ≤ ‖star u ⬝ᵥ
            ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖ ^ 2} :=
          measure_mono hset
      _ = ENNReal.ofReal (P {ω | (ε / 3) ^ 2 ≤ ‖star u ⬝ᵥ
            ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖ ^ 2}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      _ ≤ ENNReal.ofReal (U_bilin k / (ε / 3) ^ 2) := ENNReal.ofReal_le_ofReal hreal
  have hop := measure_anisotropicSampleCovariance_sub_ge_le (P := P)
    (hS.sampleSize_pos k) hc₀_pos hCA hε_op hA hAu (Z k) (W k)
  calc P {ω | ε ≤ ‖star u ⬝ᵥ
          ((anisotropicResolvent A (Z k ω) z -
            (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) + m₀ • ofRealMat A))⁻¹) *ᵥ v)‖}
      ≤ P {ω | ε / 3 ≤ ‖star u ⬝ᵥ
            ((anisotropicResolvent A (W k ω) z - detResolvent P A (W k) z) *ᵥ v)‖} +
          P {ω | ε_op ≤ ‖Matrix.anisotropicSampleCovariance A (Z k ω) -
            Matrix.anisotropicSampleCovariance A (W k ω)‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (U_bilin k / (ε / 3) ^ 2) +
          (P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} +
            P {ω | δ_tr ≤ ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω)‖}) :=
        add_le_add hmarkov hop
    _ = δ k := by dsimp only [δ]; rw [add_assoc]

end UniformBilinearResolvent

section UniformSecularConvergence

private lemma l2_opNorm_scaledZ_le_sqrt_sampleCovariance {p n : ℕ}
    (W : Matrix (Fin p) (Fin n) ℝ) :
    ‖scaledZ W‖ ≤ √‖Matrix.sampleCovariance W‖ := by
  have hsq : ‖scaledZ W‖ ^ 2 = ‖Matrix.sampleCovariance W‖ := by
    have h1 : ‖(scaledZ W)ᵀ * scaledZ W‖ = ‖scaledZ W‖ ^ 2 := by
      simpa [sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose_mul_self (scaledZ W)
    have h2 : (scaledZ W) * (scaledZ W)ᵀ = Matrix.sampleCovariance W := by
      rw [scaledZ_def, Matrix.sampleCovariance_def, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      simp [Fintype.card_fin, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← h1, l2_opNorm_transpose_mul_self_eq_mul_transpose, h2]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma entry_spikeCols_transpose_mul_mul_spikeCols {p r : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (hrp : r ≤ p)
    (M : Matrix (Fin p) (Fin p) ℂ) (a b : Fin r) :
    ((ofRealMat (spikeCols hA hrp))ᵀ * M * ofRealMat (spikeCols hA hrp)) a b =
      star (fun i : Fin p ↦ ((spikeCols hA hrp i a : ℝ) : ℂ)) ⬝ᵥ
        (M *ᵥ (fun i : Fin p ↦ ((spikeCols hA hrp i b : ℝ) : ℂ))) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ofRealMat_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Uniform-in-`A` secular matrix convergence**: for any `u ≥ upperSupportEdge H₀`,
`ξ > max u (silversteinSpikeThreshold c₀ H₀)`, and `η > 0`, there is a finite-BCF neighborhood
`(Φ, ε_Φ)` of `H₀` and `δ k → 0` such that eventually for ALL `r ≤ p k` and ALL PSD `A` with
`λ_r(A) ≤ u` in `(Φ, ε_Φ)`,
`P {x ≤ ‖M(B, Z_k)‖ ∨ η < ‖W_r(x) - (-(ξ⁻¹)) I_r‖} ≤ δ k`, where `x = silversteinPsi c₀ H₀ ξ`. -/
theorem exists_bcf_nhds_secWReal_close
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c₀ M₄ u ξ η : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c₀)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    {H₀ : Measure ℝ} (hH₀ : IsCompactNonnegProbMeasure H₀)
    (r : ℕ) (hu : upperSupportEdge H₀ ≤ u)
    (hξ : max u (silversteinSpikeThreshold c₀ H₀) < ξ) (hη : 0 < η) :
    ∃ (Φ : Finset (ℝ →ᵇ ℝ)) (ε_Φ : ℝ) (δ : ℕ → ℝ≥0∞),
      0 < ε_Φ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop,
        ∀ (hrp : r ≤ p k) {A : Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : A.PosSemidef),
          hA.isHermitian.nthEigenvalue r ≤ u →
          (∀ f ∈ Φ, |∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) -
              ∫ t : ℝ, f t ∂H₀| < ε_Φ) →
          P {ω | silversteinPsi c₀ H₀ ξ ≤
              ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) (Z k ω)‖ ∨
            η < ‖secWReal hA.isHermitian hrp (Z k ω) (silversteinPsi c₀ H₀ ξ) -
              (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖} ≤ δ k := by
  have hc₀_pos : 0 < c₀ := hS.aspectRatio_pos
  have hu_nn : 0 ≤ u := hH₀.upperSupportEdge_nonneg.trans hu
  have hξ_st : silversteinSpikeThreshold c₀ H₀ < ξ := (le_max_right _ _).trans_lt hξ
  set x : ℝ := silversteinPsi c₀ H₀ ξ
  set x_a : ℝ := (max u (silversteinSpikeThreshold c₀ H₀) + ξ) / 2
  have hx_a_gt : max u (silversteinSpikeThreshold c₀ H₀) < x_a := by dsimp only [x_a]; linarith
  have hx_a_lt : x_a < ξ := by dsimp only [x_a]; linarith
  have hx_a_st : silversteinSpikeThreshold c₀ H₀ < x_a := (le_max_right _ _).trans_lt hx_a_gt
  set a₀ : ℝ := silversteinPsi c₀ H₀ x_a
  have ha₀_lt_x : a₀ < x :=
    strictMonoOn_silversteinPsi_Ioi_spikeThreshold hH₀ hc₀_pos.le hx_a_st hξ_st hx_a_lt
  set ε_a : ℝ := (x - a₀) / 2
  have hε_a : 0 < ε_a := by dsimp only [ε_a]; linarith
  set a₁ : ℝ := a₀ + ε_a
  have ha₁_lt_x : a₁ < x := by dsimp only [a₁, ε_a]; linarith
  have hx_sub_a₁ : x - a₁ = ε_a := by dsimp only [a₁, ε_a]; ring
  set C_Z : ℝ := √(32 * (2 + c₀)) + 1
  have hCZ_pos : 0 < C_Z := by positivity
  set y₀ : ℝ := (η / 3) * ε_a ^ 2 / (C_Z ^ 2 + 1)
  have hy₀ : 0 < y₀ := by positivity
  obtain ⟨y, hy_pos, hy_le, hm₀_close⟩ := exists_vertical_generalizedCompanionMPStieltjes_close
    hH₀ hc₀_pos hξ_st hy₀ (by positivity : 0 < η / 3)
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_im : 0 < z.im := by simp [z, hy_pos]
  have hz_ne : z ≠ 0 := fun h0 ↦ by have him := congrArg Complex.im h0; simp [z] at him; linarith
  set m₀ : ℂ := generalizedCompanionMPStieltjes c₀ H₀ z
  have hm₀_im : 0 < m₀.im := im_generalizedCompanionMPStieltjes_pos hc₀_pos.le hH₀ hz_im
  have h1m₀_ne : (1 : ℂ) + m₀ ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have h1m₀_pos : 0 < ‖(1 : ℂ) + m₀‖ := norm_pos_iff.mpr h1m₀_ne
  set ε_Q : ℝ := min ((2 * ‖(1 : ℂ) + m₀‖)⁻¹) ((η / 3) / (2 * ‖(1 : ℂ) + m₀‖ ^ 2 + 1))
  have hε_Q : 0 < ε_Q := lt_min (by positivity) (by positivity)
  set ε_entry : ℝ := ε_Q / (((r : ℝ) + 1) * (‖z‖ + 1))
  have hε_entry : 0 < ε_entry := by positivity
  obtain ⟨Φ₁, ε₁, δ₁, hε₁, hδ₁_lim, hδ₁⟩ :=
    exists_bcf_nhds_anisotropicSampleCovariance_norm_le hS hZ hUI hH₀ hu hx_a_gt hε_a
  obtain ⟨Φ₂, ε₂, δ₂, hε₂, hδ₂_lim, hδ₂⟩ :=
    exists_bcf_nhds_bilinear_anisotropicResolvent_sub_le hS (C_A := max 1 u)
      (le_max_of_le_left zero_le_one) hZ hUI hH₀ hz_im hε_entry
  obtain ⟨φ, _hφ_meas, hW_bdd, hdiff⟩ := exists_truncRescale_approximation hS hZ hUI
  let W : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := fun k ω ↦ φ k (Z k ω)
  have hW_op : Tendsto (fun k ↦ P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖})
      atTop (𝓝 0) :=
    tendsto_measure_l2_opNorm_sampleCovariance_gt_eventually hS (W := W) hW_bdd
  have hdiff_lim : Tendsto (fun k ↦ P {ω | (1 : ℝ) ≤ ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω)‖})
      atTop (𝓝 0) := by
    have h := (tendstoInMeasure_iff_norm.mp hdiff) 1 zero_lt_one
    simpa only [sub_zero, norm_norm] using h
  classical
  let Φ : Finset (ℝ →ᵇ ℝ) := Φ₁ ∪ Φ₂
  set ε_Φ : ℝ := min ε₁ ε₂ / 2
  have hεΦ : 0 < ε_Φ := by positivity
  set M_Φ : ℝ := ∑ f ∈ Φ, ‖f‖
  have hMΦ_nn : 0 ≤ M_Φ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hrp_small : ∀ᶠ k in atTop, 2 * ((r : ℝ) / (p k : ℝ)) * (M_Φ + 1) < ε_Φ := by
    have h0 : Tendsto (fun k ↦ 2 * ((r : ℝ) / (p k : ℝ)) * (M_Φ + 1)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun k ↦ (r : ℝ) / (p k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hS.tendsto_featureDim_atTop)
      simpa using (hdiv.const_mul 2).mul_const (M_Φ + 1)
    filter_upwards [Metric.tendsto_nhds.mp h0 ε_Φ hεΦ] with k hk
    rw [Real.dist_eq, sub_zero] at hk
    exact (le_abs_self _).trans_lt hk
  let δ : ℕ → ℝ≥0∞ := fun k ↦
    δ₁ k + ((r * r : ℕ) : ℝ≥0∞) * δ₂ k +
      P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} +
      P {ω | (1 : ℝ) ≤ ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω)‖}
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h2 : Tendsto (fun k ↦ ((r * r : ℕ) : ℝ≥0∞) * δ₂ k) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hδ₂_lim (Or.inr (ENNReal.natCast_ne_top (r * r)))
    simpa [δ] using ((hδ₁_lim.add h2).add hW_op).add hdiff_lim
  refine ⟨Φ, ε_Φ, δ, hεΦ, hδ_lim, ?_⟩
  filter_upwards [hδ₁, hδ₂, hrp_small] with k hk₁ hk₂ hsmall
  intro hrp A hA hAr hAΦ
  have hB_psd : (bulkMat hA.isHermitian r).PosSemidef := posSemidef_bulkMat hA r
  have hB_norm : ‖bulkMat hA.isHermitian r‖ ≤ u := (l2_opNorm_bulkMat_le hA r).trans hAr
  have hB_bcf : ∀ f ∈ Φ₁,
      |∫ t : ℝ, f t ∂((bulkMat hA.isHermitian r).spectralMeasure hB_psd.isHermitian : Measure ℝ) -
        ∫ t : ℝ, f t ∂H₀| < ε₁ := fun f hf ↦ by
    have hfΦ : f ∈ Φ := Finset.mem_union_left Φ₂ hf
    have hfnorm : ‖f‖ ≤ M_Φ :=
      Finset.single_le_sum (f := fun g : ℝ →ᵇ ℝ ↦ ‖g‖) (fun _ _ ↦ norm_nonneg _) hfΦ
    have hdiff_B := abs_integral_spectralMeasure_bulkMat_sub_le hA r f
    have htr : |∫ t : ℝ, f t ∂((bulkMat hA.isHermitian r).spectralMeasure hB_psd.isHermitian :
          Measure ℝ) - ∫ t : ℝ, f t ∂H₀| ≤
        |∫ t : ℝ, f t ∂((bulkMat hA.isHermitian r).spectralMeasure hB_psd.isHermitian : Measure ℝ) -
          ∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ)| +
        |∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) - ∫ t : ℝ, f t ∂H₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        (∫ t : ℝ, f t ∂((bulkMat hA.isHermitian r).spectralMeasure hB_psd.isHermitian : Measure ℝ) -
          ∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ))
        (∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) - ∫ t : ℝ, f t ∂H₀)
    have h1 : 2 * ((r : ℝ) / (p k : ℝ)) * ‖f‖ ≤ 2 * ((r : ℝ) / (p k : ℝ)) * (M_Φ + 1) := by
      gcongr; linarith
    have h2 : ε_Φ + ε_Φ ≤ ε₁ := by dsimp only [ε_Φ]; linarith [min_le_left ε₁ ε₂]
    linarith [hAΦ f hfΦ]
  have hB1_psd : (shiftedBulkMat hA.isHermitian r).PosSemidef := posSemidef_shiftedBulkMat hA r
  have hB1_norm : ‖shiftedBulkMat hA.isHermitian r‖ ≤ max 1 u :=
    (l2_opNorm_shiftedBulkMat_le hA r).trans (max_le_max le_rfl hAr)
  have hB1_bcf : ∀ f ∈ Φ₂,
      |∫ t : ℝ, f t ∂((shiftedBulkMat hA.isHermitian r).spectralMeasure hB1_psd.isHermitian :
          Measure ℝ) - ∫ t : ℝ, f t ∂H₀| < ε₂ := fun f hf ↦ by
    have hfΦ : f ∈ Φ := Finset.mem_union_right Φ₁ hf
    have hfnorm : ‖f‖ ≤ M_Φ :=
      Finset.single_le_sum (f := fun g : ℝ →ᵇ ℝ ↦ ‖g‖) (fun _ _ ↦ norm_nonneg _) hfΦ
    have hdiff_B1 := abs_integral_spectralMeasure_shiftedBulkMat_sub_le hA r f
    have htr : |∫ t : ℝ, f t ∂((shiftedBulkMat hA.isHermitian r).spectralMeasure
          hB1_psd.isHermitian : Measure ℝ) - ∫ t : ℝ, f t ∂H₀| ≤
        |∫ t : ℝ, f t ∂((shiftedBulkMat hA.isHermitian r).spectralMeasure
            hB1_psd.isHermitian : Measure ℝ) -
          ∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ)| +
        |∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) - ∫ t : ℝ, f t ∂H₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        (∫ t : ℝ, f t ∂((shiftedBulkMat hA.isHermitian r).spectralMeasure
            hB1_psd.isHermitian : Measure ℝ) -
          ∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ))
        (∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) - ∫ t : ℝ, f t ∂H₀)
    have h1 : 2 * ((r : ℝ) / (p k : ℝ)) * ‖f‖ ≤ 2 * ((r : ℝ) / (p k : ℝ)) * (M_Φ + 1) := by
      gcongr; linarith
    have h2 : ε_Φ + ε_Φ ≤ ε₂ := by dsimp only [ε_Φ]; linarith [min_le_right ε₁ ε₂]
    linarith [hAΦ f hfΦ]
  let uCol : Fin r → Fin (p k) → ℂ := fun a i ↦ ((spikeCols hA.isHermitian hrp i a : ℝ) : ℂ)
  let D₀ : Matrix (Fin (p k)) (Fin (p k)) ℂ :=
    (-z • ((1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) +
      m₀ • ofRealMat (shiftedBulkMat hA.isHermitian r)))⁻¹
  have hsub : {ω | x ≤ ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) (Z k ω)‖ ∨
        η < ‖secWReal hA.isHermitian hrp (Z k ω) x -
          (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖} ⊆
      ({ω | a₁ ≤ ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) (Z k ω)‖} ∪
        (⋃ ab : Fin r × Fin r, {ω | ε_entry ≤ ‖star (uCol ab.1) ⬝ᵥ
          ((anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *ᵥ
            uCol ab.2)‖})) ∪
      ({ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} ∪
        {ω | (1 : ℝ) ≤ ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω)‖}) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le,
      not_lt] at hnot
    rcases hnot with ⟨⟨hB_lt, hentry_lt⟩, ⟨hW_le, hdiff_lt⟩⟩
    have hB_lt_x : ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) (Z k ω)‖ < x :=
      hB_lt.trans ha₁_lt_x
    have hscaled_le : ‖scaledZ (Z k ω)‖ ≤ C_Z := by
      have hsplit : scaledZ (Z k ω) =
          scaledZ (W k ω) + (Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω) := by
        rw [scaledZ_def, scaledZ_def, smul_sub]; abel
      have h1 : ‖scaledZ (W k ω)‖ ≤ √(32 * (2 + c₀)) :=
        (l2_opNorm_scaledZ_le_sqrt_sampleCovariance (W k ω)).trans (Real.sqrt_le_sqrt hW_le)
      rw [hsplit]
      exact (norm_add_le _ _).trans (by dsimp only [C_Z]; linarith)
    have hreal_z : ‖ofRealMat (secWReal hA.isHermitian hrp (Z k ω) x) -
        secW hA.isHermitian hrp (Z k ω) z‖ < η / 3 := by
      have hlip := l2_opNorm_ofRealMat_secWReal_sub_secW_le hA.isHermitian hrp (Z k ω) hB_lt.le
        ha₁_lt_x hy_pos
      rw [hx_sub_a₁] at hlip
      calc ‖ofRealMat (secWReal hA.isHermitian hrp (Z k ω) x) -
              secW hA.isHermitian hrp (Z k ω) z‖
          ≤ y * ‖scaledZ (Z k ω)‖ ^ 2 / ε_a ^ 2 := hlip
        _ ≤ y₀ * C_Z ^ 2 / ε_a ^ 2 := by gcongr
        _ = (η / 3) * (C_Z ^ 2 / (C_Z ^ 2 + 1)) := by
            dsimp only [y₀]; field_simp [hε_a.ne', show (C_Z ^ 2 + 1 : ℝ) ≠ 0 by positivity]
        _ < (η / 3) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = η / 3 := mul_one _
    let Q : Matrix (Fin r) (Fin r) ℂ :=
      -z • ((ofRealMat (spikeCols hA.isHermitian hrp))ᵀ *
        anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z *
        ofRealMat (spikeCols hA.isHermitian hrp))
    have hPQ : ((1 : Matrix (Fin r) (Fin r) ℂ) + secW hA.isHermitian hrp (Z k ω) z) * Q = 1 :=
      one_add_secW_mul_shiftedBulkResolvent hA hrp (Z k ω) hz_im
    have hQ_diff : Q - ((1 : ℂ) + m₀)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℂ) =
        -z • ((ofRealMat (spikeCols hA.isHermitian hrp))ᵀ *
          (anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *
          ofRealMat (spikeCols hA.isHermitian hrp)) := by
      dsimp only [Q]
      rw [← spikeCols_transpose_mul_detResolvent_mul_spikeCols hA hrp hz_ne hm₀_im]
      rw [← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hQ_norm : ‖Q - ((1 : ℂ) + m₀)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ ε_Q := by
      rw [hQ_diff, norm_smul, norm_neg]
      have hentry_bd : ∀ a b : Fin r,
          ‖((ofRealMat (spikeCols hA.isHermitian hrp))ᵀ *
            (anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *
            ofRealMat (spikeCols hA.isHermitian hrp)) a b‖ ≤ ε_entry := fun a b ↦ by
        rw [entry_spikeCols_transpose_mul_mul_spikeCols hA.isHermitian hrp _ a b]
        exact (hentry_lt (a, b)).le
      have hcard := l2_opNorm_le_card_mul_of_entry_le _ hε_entry.le hentry_bd
      calc ‖z‖ * ‖(ofRealMat (spikeCols hA.isHermitian hrp))ᵀ *
              (anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *
              ofRealMat (spikeCols hA.isHermitian hrp)‖
          ≤ ‖z‖ * ((r : ℝ) * ε_entry) := mul_le_mul_of_nonneg_left hcard (norm_nonneg z)
        _ ≤ (‖z‖ + 1) * (((r : ℝ) + 1) * ε_entry) := by gcongr <;> linarith
        _ = ε_Q := by
            dsimp only [ε_entry]
            field_simp [show ((r : ℝ) + 1) ≠ 0 by positivity, show (‖z‖ + 1 : ℝ) ≠ 0 by positivity]
    have hsec_z : ‖secW hA.isHermitian hrp (Z k ω) z -
        m₀ • (1 : Matrix (Fin r) (Fin r) ℂ)‖ < η / 3 := by
      have hinv := l2_opNorm_sub_smul_one_of_mul_eq_one hPQ h1m₀_ne hQ_norm (min_le_left _ _)
      have hsub_eq : ((1 : Matrix (Fin r) (Fin r) ℂ) + secW hA.isHermitian hrp (Z k ω) z) -
          ((1 : ℂ) + m₀) • (1 : Matrix (Fin r) (Fin r) ℂ) =
          secW hA.isHermitian hrp (Z k ω) z - m₀ • (1 : Matrix (Fin r) (Fin r) ℂ) := by
        rw [add_smul, one_smul]; abel
      rw [hsub_eq] at hinv
      have hεQ2 : ε_Q ≤ (η / 3) / (2 * ‖(1 : ℂ) + m₀‖ ^ 2 + 1) := min_le_right _ _
      calc ‖secW hA.isHermitian hrp (Z k ω) z - m₀ • (1 : Matrix (Fin r) (Fin r) ℂ)‖
          ≤ 2 * ‖(1 : ℂ) + m₀‖ ^ 2 * ε_Q := hinv
        _ ≤ 2 * ‖(1 : ℂ) + m₀‖ ^ 2 * ((η / 3) / (2 * ‖(1 : ℂ) + m₀‖ ^ 2 + 1)) := by gcongr
        _ < (2 * ‖(1 : ℂ) + m₀‖ ^ 2 + 1) * ((η / 3) / (2 * ‖(1 : ℂ) + m₀‖ ^ 2 + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = η / 3 := by
            field_simp [show (2 * ‖(1 : ℂ) + m₀‖ ^ 2 + 1 : ℝ) ≠ 0 by positivity]
    have hm₀_mat : ‖m₀ • (1 : Matrix (Fin r) (Fin r) ℂ) -
        ((-(ξ⁻¹) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)‖ < η / 3 := by
      rw [← sub_smul, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) Matrix.l2_opNorm_one_le).trans_lt hm₀_close
    have hfinal : ‖secWReal hA.isHermitian hrp (Z k ω) x -
        (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ < η := by
      have h1 : ‖secWReal hA.isHermitian hrp (Z k ω) x -
          (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤
          ‖ofRealMat (secWReal hA.isHermitian hrp (Z k ω) x) -
            ((-(ξ⁻¹) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)‖ := by
        simpa [ofRealMat_sub, ofRealMat_smul, ofRealMat_one] using
          l2_opNorm_le_l2_opNorm_ofRealMat
            (secWReal hA.isHermitian hrp (Z k ω) x - (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ))
      have hsplit : ofRealMat (secWReal hA.isHermitian hrp (Z k ω) x) -
            ((-(ξ⁻¹) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) =
          (ofRealMat (secWReal hA.isHermitian hrp (Z k ω) x) - secW hA.isHermitian hrp (Z k ω) z) +
          (secW hA.isHermitian hrp (Z k ω) z - m₀ • (1 : Matrix (Fin r) (Fin r) ℂ)) +
          (m₀ • (1 : Matrix (Fin r) (Fin r) ℂ) -
            ((-(ξ⁻¹) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) := by abel
      have htri : ‖ofRealMat (secWReal hA.isHermitian hrp (Z k ω) x) -
          ((-(ξ⁻¹) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)‖ < η := by
        rw [hsplit]
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)
      exact h1.trans_lt htri
    rcases hω with hge | hgt
    · exact not_lt.mpr hge hB_lt_x
    · exact not_lt.mpr hfinal.le hgt
  have hbd1 : P {ω | a₁ ≤ ‖Matrix.anisotropicSampleCovariance
      (bulkMat hA.isHermitian r) (Z k ω)‖} ≤ δ₁ k := hk₁ hB_psd hB_norm hB_bcf
  have hbd2 : P (⋃ ab : Fin r × Fin r, {ω | ε_entry ≤ ‖star (uCol ab.1) ⬝ᵥ
      ((anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *ᵥ uCol ab.2)‖}) ≤
      ((r * r : ℕ) : ℝ≥0∞) * δ₂ k := by
    have hfin : (⋃ ab : Fin r × Fin r, {ω | ε_entry ≤ ‖star (uCol ab.1) ⬝ᵥ
        ((anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *ᵥ
          uCol ab.2)‖}) =
        ⋃ ab ∈ (Finset.univ : Finset (Fin r × Fin r)), {ω | ε_entry ≤ ‖star (uCol ab.1) ⬝ᵥ
          ((anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *ᵥ
            uCol ab.2)‖} := by
      ext ω; simp
    rw [hfin]
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ ab ∈ (Finset.univ : Finset (Fin r × Fin r)), P {ω | ε_entry ≤ ‖star (uCol ab.1) ⬝ᵥ
            ((anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *ᵥ
              uCol ab.2)‖}
        ≤ ∑ _ab ∈ (Finset.univ : Finset (Fin r × Fin r)), δ₂ k := by
          refine Finset.sum_le_sum fun ab _ ↦ hk₂ hB1_psd hB1_norm hB1_bcf (uCol ab.1) (uCol ab.2)
            ?_ ?_
          · simpa [uCol, Complex.norm_real] using sum_norm_spikeCols_sq hA.isHermitian hrp ab.1
          · simpa [uCol, Complex.norm_real] using sum_norm_spikeCols_sq hA.isHermitian hrp ab.2
      _ = ((r * r : ℕ) : ℝ≥0∞) * δ₂ k := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  calc P {ω | x ≤ ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) (Z k ω)‖ ∨
          η < ‖secWReal hA.isHermitian hrp (Z k ω) x -
            (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖}
      ≤ P (({ω | a₁ ≤ ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) (Z k ω)‖} ∪
          (⋃ ab : Fin r × Fin r, {ω | ε_entry ≤ ‖star (uCol ab.1) ⬝ᵥ
            ((anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *ᵥ
              uCol ab.2)‖})) ∪
        ({ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} ∪
          {ω | (1 : ℝ) ≤ ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω)‖})) := measure_mono hsub
    _ ≤ (P {ω | a₁ ≤ ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) (Z k ω)‖} +
          P (⋃ ab : Fin r × Fin r, {ω | ε_entry ≤ ‖star (uCol ab.1) ⬝ᵥ
            ((anisotropicResolvent (shiftedBulkMat hA.isHermitian r) (Z k ω) z - D₀) *ᵥ
              uCol ab.2)‖})) +
        (P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} +
          P {ω | (1 : ℝ) ≤ ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω)‖}) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ (δ₁ k + ((r * r : ℕ) : ℝ≥0∞) * δ₂ k) +
        (P {ω | 32 * (2 + c₀) < ‖Matrix.sampleCovariance (W k ω)‖} +
          P {ω | (1 : ℝ) ≤ ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - W k ω)‖}) :=
        add_le_add (add_le_add hbd1 hbd2) le_rfl
    _ = δ k := by dsimp only [δ]; rw [← add_assoc]

end UniformSecularConvergence

section SpikedPhaseTransition

private lemma tendsto_finset_sum_ennreal_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_measure_of_secWReal_bad
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ bMax ξ δ_α η : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    (hT_psd : ∀ k ω, (T k ω).PosSemidef)
    (hT_meas : ∀ k, AEMeasurable (T k) P)
    (hInd : ∀ k, IndepFun (T k) (Z k) P)
    (hT_lsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT_psd k ω).isHermitian) H)
    {r : ℕ} {α : Fin r → ℝ} (hu_b : upperSupportEdge H ≤ bMax)
    (hT_spikes : ∀ a : Fin r, TendstoInMeasure P
      (fun k ω ↦ (hT_psd k ω).isHermitian.nthEigenvalue a.val) atTop (fun _ ↦ α a))
    (hT_bulk : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun k ↦ P {ω | bMax + ε < (hT_psd k ω).isHermitian.nthEigenvalue r}) atTop (𝓝 0))
    (hξ_gt : max bMax (silversteinSpikeThreshold c H) < ξ)
    (hδ_α_pos : 0 < δ_α) (hη_pos : 0 < η)
    (Bad : ∀ k, Set (Matrix (Fin (p k)) (Fin (p k)) ℝ × Matrix (Fin (p k)) (Fin (n k)) ℝ))
    (hBad_meas : ∀ k, MeasurableSet (Bad k))
    (hBad_imp : ∀ k (hrp : r ≤ p k) {A : Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA : A.PosSemidef)
      (Z₀ : Matrix (Fin (p k)) (Fin (n k)) ℝ),
      (∀ a : Fin r, |hA.isHermitian.nthEigenvalue a.val - α a| ≤ δ_α) →
      ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z₀‖ <
        silversteinPsi c H ξ →
      ‖secWReal hA.isHermitian hrp Z₀ (silversteinPsi c H ξ) -
        (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ η →
      (A, Z₀) ∉ Bad k) :
    Tendsto (fun k ↦ P {ω | (T k ω, Z k ω) ∈ Bad k}) atTop (𝓝 0) := by
  set ε_b : ℝ := (ξ - max bMax (silversteinSpikeThreshold c H)) / 2
  have hε_b : 0 < ε_b := by dsimp only [ε_b]; linarith
  set u : ℝ := bMax + ε_b
  have hu : upperSupportEdge H ≤ u := by dsimp only [u]; linarith
  have hξ_u : max u (silversteinSpikeThreshold c H) < ξ :=
    max_lt (by dsimp only [u, ε_b]; linarith [le_max_left bMax (silversteinSpikeThreshold c H)])
      ((le_max_right _ _).trans_lt hξ_gt)
  obtain ⟨Φ, ε_Φ, δ, hεΦ, hδ_lim, hδ⟩ :=
    exists_bcf_nhds_secWReal_close hS hZ hUI hH r hu hξ_u hη_pos
  have hbulk_lim : Tendsto
      (fun k ↦ P {ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r}) atTop (𝓝 0) :=
    hT_bulk ε_b hε_b
  have hspike_lim : Tendsto (fun k ↦ ∑ a : Fin r,
      P {ω | δ_α ≤ |(hT_psd k ω).isHermitian.nthEigenvalue a.val - α a|}) atTop (𝓝 0) :=
    tendsto_finset_sum_ennreal_zero Finset.univ _ fun a _ ↦ by
      simpa [Real.norm_eq_abs] using tendstoInMeasure_iff_norm.mp (hT_spikes a) δ_α hδ_α_pos
  have hbcf_lim : Tendsto (fun k ↦ ∑ f ∈ Φ, P {ω | ε_Φ ≤
      |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
        ∫ t : ℝ, f t ∂H|}) atTop (𝓝 0) :=
    tendsto_finset_sum_ennreal_zero Φ _ fun f _ ↦ by
      have h := tendstoInMeasure_integral_bcf_of_hasLimitingSpectralDistributionInProb
        (fun k ω ↦ (hT_psd k ω).isHermitian) hT_meas hT_lsd f
      simpa [Real.norm_eq_abs] using tendstoInMeasure_iff_norm.mp h ε_Φ hεΦ
  have hsum_lim : Tendsto (fun k ↦
      P {ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r} +
        (∑ a : Fin r, P {ω | δ_α ≤ |(hT_psd k ω).isHermitian.nthEigenvalue a.val - α a|}) +
        (∑ f ∈ Φ, P {ω | ε_Φ ≤
          |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
            ∫ t : ℝ, f t ∂H|}) + δ k) atTop (𝓝 0) := by
    simpa using ((hbulk_lim.add hspike_lim).add hbcf_lim).add hδ_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hS.tendsto_featureDim_atTop.eventually_ge_atTop r, hδ] with k hrp hk
  let G : Set (Matrix (Fin (p k)) (Fin (p k)) ℝ) :=
    {A | A.PosSemidef ∧ hermNthEigenvalue r A ≤ u ∧
      (∀ a : Fin r, |hermNthEigenvalue a.val A - α a| < δ_α) ∧
      (∀ f ∈ Φ, |spectralIntegral f A - ∫ t : ℝ, f t ∂H| < ε_Φ)}
  have hG_meas : MeasurableSet G := by
    have heq : G = {A : Matrix (Fin (p k)) (Fin (p k)) ℝ | A.PosSemidef} ∩
        ({A : Matrix (Fin (p k)) (Fin (p k)) ℝ | hermNthEigenvalue r A ≤ u} ∩
          ((⋂ a ∈ (Finset.univ : Finset (Fin r)),
              {A : Matrix (Fin (p k)) (Fin (p k)) ℝ | |hermNthEigenvalue a.val A - α a| < δ_α}) ∩
            (⋂ f ∈ Φ, {A : Matrix (Fin (p k)) (Fin (p k)) ℝ |
              |spectralIntegral f A - ∫ t : ℝ, f t ∂H| < ε_Φ}))) := by
      ext A; simp [G]
    rw [heq]
    refine (measurableSet_posSemidef (p k)).inter
      ((measurableSet_le (measurable_hermNthEigenvalue r) measurable_const).inter
        ((Finset.measurableSet_biInter Finset.univ fun a _ ↦ ?_).inter
          (Finset.measurableSet_biInter Φ fun f _ ↦ ?_)))
    · exact measurableSet_lt
        (continuous_abs.measurable.comp ((measurable_hermNthEigenvalue a.val).sub measurable_const))
        measurable_const
    · exact measurableSet_lt
        (continuous_abs.measurable.comp ((measurable_spectralIntegral f).sub measurable_const))
        measurable_const
  have hcond := measure_bad_le_of_indepFun (hT_meas k) (hZ k).aemeasurable (hInd k)
    (hBad_meas k) hG_meas (δ := δ k) fun A hAG ↦ by
      rcases hAG with ⟨hA_psd, hA_r, hA_sp, hA_bcf⟩
      rw [hermNthEigenvalue_def, dite_eq_left hA_psd.isHermitian] at hA_r
      have hA_sp' : ∀ a : Fin r, |hA_psd.isHermitian.nthEigenvalue a.val - α a| ≤ δ_α := fun a ↦ by
        have h := hA_sp a
        rw [hermNthEigenvalue_def, dite_eq_left hA_psd.isHermitian] at h
        exact h.le
      have hA_bcf' : ∀ f ∈ Φ,
          |∫ t : ℝ, f t ∂(A.spectralMeasure hA_psd.isHermitian : Measure ℝ) -
            ∫ t : ℝ, f t ∂H| < ε_Φ := fun f hf ↦ by
        have h := hA_bcf f hf
        rwa [spectralIntegral_def, dite_eq_left hA_psd.isHermitian] at h
      have hsub : {ω | (A, Z k ω) ∈ Bad k} ⊆
          {ω | silversteinPsi c H ξ ≤
              ‖Matrix.anisotropicSampleCovariance (bulkMat hA_psd.isHermitian r) (Z k ω)‖ ∨
            η < ‖secWReal hA_psd.isHermitian hrp (Z k ω) (silversteinPsi c H ξ) -
              (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_ofPred_eq, not_or, not_le, not_lt] at hnot
        exact hBad_imp k hrp hA_psd (Z k ω) hA_sp' hnot.1 hnot.2 hω
      exact (measure_mono hsub).trans (hk hrp hA_psd hA_r hA_bcf')
  have hGc_le : P {ω | T k ω ∉ G} ≤
      P {ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r} +
        (∑ a : Fin r, P {ω | δ_α ≤ |(hT_psd k ω).isHermitian.nthEigenvalue a.val - α a|}) +
        (∑ f ∈ Φ, P {ω | ε_Φ ≤
          |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
            ∫ t : ℝ, f t ∂H|}) := by
    have hsub : {ω | T k ω ∉ G} ⊆
        ({ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r} ∪
          ⋃ a ∈ (Finset.univ : Finset (Fin r)),
            {ω | δ_α ≤ |(hT_psd k ω).isHermitian.nthEigenvalue a.val - α a|}) ∪
          ⋃ f ∈ Φ, {ω | ε_Φ ≤
            |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
              ∫ t : ℝ, f t ∂H|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, G, not_and, not_forall, not_lt] at hω
      by_cases hbulk : u < (hT_psd k ω).isHermitian.nthEigenvalue r
      · exact Set.mem_union_left _ (Set.mem_union_left _ hbulk)
      · have hbulk_le : hermNthEigenvalue r (T k ω) ≤ u := by
          rw [hermNthEigenvalue_def, dite_eq_left (hT_psd k ω).isHermitian]; exact not_lt.mp hbulk
        by_cases hsp : ∀ a : Fin r, |hermNthEigenvalue a.val (T k ω) - α a| < δ_α
        · right
          obtain ⟨f, hf, hge⟩ := hω (hT_psd k ω) hbulk_le hsp
          rw [spectralIntegral_def, dite_eq_left (hT_psd k ω).isHermitian] at hge
          exact Set.mem_biUnion hf hge
        · left; right
          push Not at hsp
          obtain ⟨a, ha⟩ := hsp
          rw [hermNthEigenvalue_def, dite_eq_left (hT_psd k ω).isHermitian] at ha
          exact Set.mem_biUnion (Finset.mem_univ a) ha
    calc P {ω | T k ω ∉ G}
        ≤ P (({ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r} ∪
            ⋃ a ∈ (Finset.univ : Finset (Fin r)),
              {ω | δ_α ≤ |(hT_psd k ω).isHermitian.nthEigenvalue a.val - α a|}) ∪
            ⋃ f ∈ Φ, {ω | ε_Φ ≤
              |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
                ∫ t : ℝ, f t ∂H|}) := measure_mono hsub
      _ ≤ (P {ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r} +
            P (⋃ a ∈ (Finset.univ : Finset (Fin r)),
              {ω | δ_α ≤ |(hT_psd k ω).isHermitian.nthEigenvalue a.val - α a|})) +
            P (⋃ f ∈ Φ, {ω | ε_Φ ≤
              |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
                ∫ t : ℝ, f t ∂H|}) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add le_rfl (measure_biUnion_finset_le _ _))
            (measure_biUnion_finset_le _ _)
  exact hcond.trans (add_le_add hGc_le le_rfl)

private lemma exists_secWReal_gap_params {M_sp ξ gap : ℝ} (hM : 0 ≤ M_sp) (hξ : 0 < ξ)
    (hgap : 0 < gap) :
    ∃ δ_α η : ℝ, 0 < δ_α ∧ δ_α ≤ 1 ∧ 0 < η ∧ M_sp * η + ξ⁻¹ * δ_α < gap := by
  refine ⟨min 1 ((gap / 3) * ξ), (gap / 3) / (M_sp + 1), lt_min zero_lt_one (by positivity),
    min_le_left _ _, by positivity, ?_⟩
  have h1 : M_sp * ((gap / 3) / (M_sp + 1)) < gap / 3 := by
    calc M_sp * ((gap / 3) / (M_sp + 1))
        < (M_sp + 1) * ((gap / 3) / (M_sp + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = gap / 3 := by field_simp [show (M_sp + 1 : ℝ) ≠ 0 by positivity]
  have h2 : ξ⁻¹ * min 1 ((gap / 3) * ξ) ≤ gap / 3 := by
    calc ξ⁻¹ * min 1 ((gap / 3) * ξ)
        ≤ ξ⁻¹ * ((gap / 3) * ξ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hξ.le)
      _ = gap / 3 := by field_simp [hξ.ne']
  linarith

/-- **Spiked outlier lower tail**: for any `i : Fin r` and `max bMax (silversteinSpikeThreshold c H)
< ξ < α i`, `P {λ_i(M(T k, Z k)) ≤ silversteinPsi c H ξ} → 0`. -/
theorem tendsto_measure_nthEigenvalue_le_silversteinPsi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ bMax ξ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    (hT_psd : ∀ k ω, (T k ω).PosSemidef) (hT_meas : ∀ k, AEMeasurable (T k) P)
    (hInd : ∀ k, IndepFun (T k) (Z k) P)
    (hT_lsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT_psd k ω).isHermitian) H)
    {r : ℕ} {α : Fin r → ℝ}
    (hu_b : upperSupportEdge H ≤ bMax) (hα_anti : Antitone α) (hα_gt : ∀ a : Fin r, bMax < α a)
    (hT_spikes : ∀ a : Fin r, TendstoInMeasure P
      (fun k ω ↦ (hT_psd k ω).isHermitian.nthEigenvalue a.val) atTop (fun _ ↦ α a))
    (hT_bulk : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun k ↦ P {ω | bMax + ε < (hT_psd k ω).isHermitian.nthEigenvalue r}) atTop (𝓝 0))
    (i : Fin r)
    (hξ_gt : max bMax (silversteinSpikeThreshold c H) < ξ) (hξ_lt : ξ < α i) :
    Tendsto (fun k ↦ P {ω |
      (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val ≤
        silversteinPsi c H ξ}) atTop (𝓝 0) := by
  have hbMax_nn : 0 ≤ bMax := hH.upperSupportEdge_nonneg.trans hu_b
  have hξ_pos : 0 < ξ := by linarith [le_max_left bMax (silversteinSpikeThreshold c H)]
  let i0 : Fin r := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hM_sp_nn : 0 ≤ α i0 + 1 := by linarith [hα_gt i0]
  obtain ⟨δ_α, η, hδ_pos, hδ_le1, hη_pos, hgap_ineq⟩ :=
    exists_secWReal_gap_params hM_sp_nn hξ_pos (sub_pos.mpr ((one_lt_div hξ_pos).mpr hξ_lt))
  exact tendsto_measure_of_secWReal_bad hS hH hZ hUI hT_psd hT_meas hInd hT_lsd hu_b hT_spikes
    hT_bulk hξ_gt hδ_pos hη_pos
    (fun k ↦ {x | (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2).nthEigenvalue i.val ≤
      silversteinPsi c H ξ})
    (fun _ ↦ measurableSet_le
      (measurable_nthEigenvalue_anisotropicSampleCovariance_prod i.val) measurable_const)
    fun _ hrp _ hA Z₀ hA_sp hB_lt hW_le hbad ↦
      not_lt.mpr hbad (nthEigenvalue_gt_of_secWReal_close hA hrp Z₀ hB_lt hα_anti hξ_pos
        hM_sp_nn hη_pos.le hδ_pos.le hW_le hA_sp
        (fun a ↦ by
          linarith [(abs_le.mp (hA_sp a)).2, hα_anti (show i0 ≤ a from Nat.zero_le a.val)])
        i hgap_ineq)

/-- **Spiked outlier upper tail**: for any `i : Fin r` and
`max bMax (silversteinSpikeThreshold c H) < ξ` with `α i < ξ`,
`P {silversteinPsi c H ξ ≤ λ_i(M(T k, Z k))} → 0`. -/
theorem tendsto_measure_silversteinPsi_le_nthEigenvalue
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ bMax ξ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    (hT_psd : ∀ k ω, (T k ω).PosSemidef) (hT_meas : ∀ k, AEMeasurable (T k) P)
    (hInd : ∀ k, IndepFun (T k) (Z k) P)
    (hT_lsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT_psd k ω).isHermitian) H)
    {r : ℕ} {α : Fin r → ℝ}
    (hu_b : upperSupportEdge H ≤ bMax) (hα_anti : Antitone α) (hα_gt : ∀ a : Fin r, bMax < α a)
    (hT_spikes : ∀ a : Fin r, TendstoInMeasure P
      (fun k ω ↦ (hT_psd k ω).isHermitian.nthEigenvalue a.val) atTop (fun _ ↦ α a))
    (hT_bulk : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun k ↦ P {ω | bMax + ε < (hT_psd k ω).isHermitian.nthEigenvalue r}) atTop (𝓝 0))
    (i : Fin r)
    (hξ_gt : max bMax (silversteinSpikeThreshold c H) < ξ) (hα_lt : α i < ξ) :
    Tendsto (fun k ↦ P {ω |
      silversteinPsi c H ξ ≤
        (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val})
      atTop (𝓝 0) := by
  have hbMax_nn : 0 ≤ bMax := hH.upperSupportEdge_nonneg.trans hu_b
  have hξ_pos : 0 < ξ := by linarith [le_max_left bMax (silversteinSpikeThreshold c H)]
  let i0 : Fin r := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hM_sp_nn : 0 ≤ α i0 + 1 := by linarith [hα_gt i0]
  obtain ⟨δ_α, η, hδ_pos, hδ_le1, hη_pos, hgap_ineq⟩ :=
    exists_secWReal_gap_params hM_sp_nn hξ_pos (sub_pos.mpr ((div_lt_one hξ_pos).mpr hα_lt))
  exact tendsto_measure_of_secWReal_bad hS hH hZ hUI hT_psd hT_meas hInd hT_lsd hu_b hT_spikes
    hT_bulk hξ_gt hδ_pos hη_pos
    (fun k ↦ {x | silversteinPsi c H ξ ≤
      (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2).nthEigenvalue i.val})
    (fun _ ↦ measurableSet_le measurable_const
      (measurable_nthEigenvalue_anisotropicSampleCovariance_prod i.val))
    fun _ hrp _ hA Z₀ hA_sp hB_lt hW_le hbad ↦
      not_lt.mpr hbad (nthEigenvalue_lt_of_secWReal_close hA hrp Z₀ hB_lt hα_anti hξ_pos
        hM_sp_nn hη_pos.le hδ_pos.le hW_le hA_sp
        (fun a ↦ by
          linarith [(abs_le.mp (hA_sp a)).2, hα_anti (show i0 ≤ a from Nat.zero_le a.val)])
        i hgap_ineq)

/-- **Top bulk eigenvalue upper tail**: when `bMax ≤ silversteinSpikeThreshold c H`, for every
`ε > 0`, `P {generalizedMPBulkEdge c H + ε ≤ λ_r(M(T k, Z k))} → 0`. -/
theorem tendsto_measure_nthEigenvalue_rank_ge_bulkEdge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ bMax ε : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    (hT_psd : ∀ k ω, (T k ω).PosSemidef)
    (hT_meas : ∀ k, AEMeasurable (T k) P)
    (hInd : ∀ k, IndepFun (T k) (Z k) P)
    (hT_lsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT_psd k ω).isHermitian) H)
    (r : ℕ) (hu_b : upperSupportEdge H ≤ bMax) (hb : bMax ≤ silversteinSpikeThreshold c H)
    (hT_bulk : ∀ η : ℝ, 0 < η → Tendsto
      (fun k ↦ P {ω | bMax + η < (hT_psd k ω).isHermitian.nthEigenvalue r}) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω |
      generalizedMPBulkEdge c H + ε ≤
        (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue r})
      atTop (𝓝 0) := by
  have hne : (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H)).Nonempty :=
    ⟨silversteinPsi c H (silversteinSpikeThreshold c H + 1),
      ⟨silversteinSpikeThreshold c H + 1, by simp, rfl⟩⟩
  have hlt : generalizedMPBulkEdge c H < generalizedMPBulkEdge c H + ε / 2 := by linarith
  rw [generalizedMPBulkEdge_def] at hlt
  obtain ⟨_, ⟨x_a, hx_a_st, rfl⟩, hpsi_lt⟩ := exists_lt_of_csInf_lt hne hlt
  rw [Set.mem_Ioi] at hx_a_st
  rw [← generalizedMPBulkEdge_def] at hpsi_lt
  set ε_b : ℝ := (x_a - silversteinSpikeThreshold c H) / 2
  have hε_b : 0 < ε_b := by dsimp only [ε_b]; linarith
  set u : ℝ := bMax + ε_b
  have hu : upperSupportEdge H ≤ u := by dsimp only [u]; linarith
  have hx_a_gt : max u (silversteinSpikeThreshold c H) < x_a :=
    max_lt (by dsimp only [u, ε_b]; linarith) hx_a_st
  obtain ⟨Φ, ε_Φ, δ, hεΦ, hδ_lim, hδ⟩ :=
    exists_bcf_nhds_anisotropicSampleCovariance_norm_le hS hZ hUI hH hu hx_a_gt (half_pos hε)
  have hshift_small : ∀ᶠ k in atTop,
      2 * ((r : ℝ) / (p k : ℝ)) * (∑ f ∈ Φ, ‖f‖ + 1) < ε_Φ / 2 := by
    have hlim : Tendsto (fun k ↦ 2 * ((r : ℝ) / (p k : ℝ)) * (∑ f ∈ Φ, ‖f‖ + 1))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun k ↦ (r : ℝ) / (p k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp hS.tendsto_featureDim_atTop)
      simpa using (hdiv.const_mul 2).mul_const (∑ f ∈ Φ, ‖f‖ + 1)
    filter_upwards [Metric.tendsto_nhds.mp hlim (ε_Φ / 2) (half_pos hεΦ)] with k hk
    rw [Real.dist_eq, sub_zero] at hk
    exact (le_abs_self _).trans_lt hk
  have hbulk_lim : Tendsto
      (fun k ↦ P {ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r}) atTop (𝓝 0) :=
    hT_bulk ε_b hε_b
  have hbcf_lim : Tendsto (fun k ↦ ∑ f ∈ Φ, P {ω | ε_Φ / 2 ≤
      |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
        ∫ t : ℝ, f t ∂H|}) atTop (𝓝 0) :=
    tendsto_finset_sum_ennreal_zero Φ _ fun f _ ↦ by
      have h := tendstoInMeasure_integral_bcf_of_hasLimitingSpectralDistributionInProb
        (fun k ω ↦ (hT_psd k ω).isHermitian) hT_meas hT_lsd f
      simpa [Real.norm_eq_abs] using tendstoInMeasure_iff_norm.mp h (ε_Φ / 2) (half_pos hεΦ)
  have hsum_lim : Tendsto (fun k ↦
      P {ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r} +
        (∑ f ∈ Φ, P {ω | ε_Φ / 2 ≤
          |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
            ∫ t : ℝ, f t ∂H|}) + δ k) atTop (𝓝 0) := by
    simpa using (hbulk_lim.add hbcf_lim).add hδ_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hδ, hshift_small] with k hk hshift
  let Bad : Set (Matrix (Fin (p k)) (Fin (p k)) ℝ × Matrix (Fin (p k)) (Fin (n k)) ℝ) :=
    {x | generalizedMPBulkEdge c H + ε ≤
      (Matrix.isHermitian_anisotropicSampleCovariance x.1 x.2).nthEigenvalue r}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_le measurable_const
      (measurable_nthEigenvalue_anisotropicSampleCovariance_prod r)
  let G : Set (Matrix (Fin (p k)) (Fin (p k)) ℝ) :=
    {A | A.PosSemidef ∧ hermNthEigenvalue r A ≤ u ∧
      (∀ f ∈ Φ, |spectralIntegral f A - ∫ t : ℝ, f t ∂H| < ε_Φ / 2)}
  have hG_meas : MeasurableSet G := by
    have heq : G = {A : Matrix (Fin (p k)) (Fin (p k)) ℝ | A.PosSemidef} ∩
        ({A : Matrix (Fin (p k)) (Fin (p k)) ℝ | hermNthEigenvalue r A ≤ u} ∩
          (⋂ f ∈ Φ, {A : Matrix (Fin (p k)) (Fin (p k)) ℝ |
            |spectralIntegral f A - ∫ t : ℝ, f t ∂H| < ε_Φ / 2})) := by
      ext A; simp [G]
    rw [heq]
    refine (measurableSet_posSemidef (p k)).inter
      ((measurableSet_le (measurable_hermNthEigenvalue r) measurable_const).inter
        (Finset.measurableSet_biInter Φ fun f _ ↦ ?_))
    exact measurableSet_lt
      (continuous_abs.measurable.comp ((measurable_spectralIntegral f).sub measurable_const))
      measurable_const
  have hcond := measure_bad_le_of_indepFun (hT_meas k) (hZ k).aemeasurable (hInd k)
    hBad_meas hG_meas (δ := δ k) fun A hAG ↦ by
      rcases hAG with ⟨hA_psd, hA_r, hA_bcf⟩
      rw [hermNthEigenvalue_def, dite_eq_left hA_psd.isHermitian] at hA_r
      have hB_psd := posSemidef_bulkMat hA_psd r
      have hB_norm : ‖bulkMat hA_psd.isHermitian r‖ ≤ u :=
        (l2_opNorm_bulkMat_le hA_psd r).trans hA_r
      have hB_bcf : ∀ f ∈ Φ,
          |∫ t : ℝ, f t ∂((bulkMat hA_psd.isHermitian r).spectralMeasure
              hB_psd.isHermitian : Measure ℝ) - ∫ t : ℝ, f t ∂H| < ε_Φ := fun f hf ↦ by
        have h1 := hA_bcf f hf
        rw [spectralIntegral_def, dite_eq_left hA_psd.isHermitian] at h1
        have h2 := abs_integral_spectralMeasure_bulkMat_sub_le hA_psd r f
        have hf_le : ‖f‖ ≤ ∑ g ∈ Φ, ‖g‖ + 1 := by
          have := Finset.single_le_sum (fun g _ ↦ norm_nonneg g) hf
          linarith
        have h2' : 2 * ((r : ℝ) / (p k : ℝ)) * ‖f‖ < ε_Φ / 2 :=
          (mul_le_mul_of_nonneg_left hf_le (by positivity)).trans_lt hshift
        have htri := abs_sub_le
          (∫ t : ℝ, f t ∂((bulkMat hA_psd.isHermitian r).spectralMeasure
            hB_psd.isHermitian : Measure ℝ))
          (∫ t : ℝ, f t ∂(A.spectralMeasure hA_psd.isHermitian : Measure ℝ))
          (∫ t : ℝ, f t ∂H)
        linarith
      have hsub : {ω | (A, Z k ω) ∈ Bad} ⊆
          {ω | silversteinPsi c H x_a + ε / 2 ≤
            ‖Matrix.anisotropicSampleCovariance (bulkMat hA_psd.isHermitian r) (Z k ω)‖} := by
        intro ω hω
        have hle := nthEigenvalue_rank_le_l2_opNorm_bulk (r := r) hA_psd (Z k ω)
        simp only [Bad, Set.mem_ofPred_eq] at hω ⊢
        linarith
      exact (measure_mono hsub).trans (hk hB_psd hB_norm hB_bcf)
  have hGc_le : P {ω | T k ω ∉ G} ≤
      P {ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r} +
        ∑ f ∈ Φ, P {ω | ε_Φ / 2 ≤
          |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
            ∫ t : ℝ, f t ∂H|} := by
    have hsub : {ω | T k ω ∉ G} ⊆
        {ω | u < (hT_psd k ω).isHermitian.nthEigenvalue r} ∪
          ⋃ f ∈ Φ, {ω | ε_Φ / 2 ≤
            |∫ t : ℝ, f t ∂((T k ω).spectralMeasure (hT_psd k ω).isHermitian : Measure ℝ) -
              ∫ t : ℝ, f t ∂H|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, G, not_and, not_forall, not_lt] at hω
      by_cases hbulk : u < (hT_psd k ω).isHermitian.nthEigenvalue r
      · exact Set.mem_union_left _ hbulk
      · right
        have hbulk_le : hermNthEigenvalue r (T k ω) ≤ u := by
          rw [hermNthEigenvalue_def, dite_eq_left (hT_psd k ω).isHermitian]; exact not_lt.mp hbulk
        obtain ⟨f, hf, hge⟩ := hω (hT_psd k ω) hbulk_le
        rw [spectralIntegral_def, dite_eq_left (hT_psd k ω).isHermitian] at hge
        exact Set.mem_biUnion hf hge
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
  exact le_trans hcond (add_le_add hGc_le le_rfl)

/-- **Complete proof of the Rank-`r` Spiked Independent PSD Product Eigenvalue Phase Transition**
(Pan, 2010; Nadakuditi–Silverstein, 2010; Yao–Zheng–Bai, 2015, Chapter 11; Hung–Huang, 2024). -/
theorem spiked_independentPSDProduct_phaseTransition_inProb_proof
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    {T : ∀ k, Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    {c M₄ : ℝ} {H : Measure ℝ} {r : ℕ} {α : Fin r → ℝ} {bMax : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c)
    (hH : IsCompactNonnegProbMeasure H)
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P)
    (hT_psd : ∀ k ω, (T k ω).PosSemidef)
    (hT_meas : ∀ k, AEMeasurable (T k) P)
    (hInd : ∀ k, IndepFun (T k) (Z k) P)
    (hT_lsd : HasLimitingSpectralDistributionInProb P (fun k ω ↦ (hT_psd k ω).isHermitian) H)
    (hu_b : upperSupportEdge H ≤ bMax) (hα_anti : Antitone α) (hα_gt : ∀ i : Fin r, bMax < α i)
    (hT_spikes : ∀ i : Fin r, TendstoInMeasure P
      (fun k ω ↦ (hT_psd k ω).isHermitian.nthEigenvalue i.val) atTop (fun _ ↦ α i))
    (hT_bulk : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun k ↦ P {ω | bMax + ε < (hT_psd k ω).isHermitian.nthEigenvalue r}) atTop (𝓝 0)) :
    (∀ i : Fin r, max bMax (silversteinSpikeThreshold c H) < α i →
      TendstoInMeasure P
        (fun k ω ↦
          (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val)
        atTop (fun _ ↦ silversteinPsi c H (α i))) ∧
    (bMax ≤ silversteinSpikeThreshold c H →
      (∀ i : Fin r, α i ≤ silversteinSpikeThreshold c H →
        TendstoInMeasure P
          (fun k ω ↦
            (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue i.val)
          atTop (fun _ ↦ generalizedMPBulkEdge c H)) ∧
      TendstoInMeasure P
        (fun k ω ↦ (Matrix.isHermitian_anisotropicSampleCovariance (T k ω) (Z k ω)).nthEigenvalue r)
        atTop (fun _ ↦ generalizedMPBulkEdge c H)) := by
  constructor
  · intro i hi
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hcont : ContinuousAt (silversteinPsi c H) (α i) :=
      (continuousOn_silversteinPsi hH c).continuousAt (Ioi_mem_nhds (hu_b.trans_lt (hα_gt i)))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    set ξL : ℝ := max ((max bMax (silversteinSpikeThreshold c H) + α i) / 2) (α i - δ / 2)
    set ξR : ℝ := α i + δ / 2
    have hξL_gt : max bMax (silversteinSpikeThreshold c H) < ξL :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hξL_lt : ξL < α i := max_lt (by linarith) (by linarith)
    have hξR_gt : max bMax (silversteinSpikeThreshold c H) < ξR := by dsimp only [ξR]; linarith
    have hξR_lt : α i < ξR := by dsimp only [ξR]; linarith
    have hψL : silversteinPsi c H (α i) - ε < silversteinPsi c H ξL := by
      have hge : α i - δ / 2 ≤ ξL := le_max_right _ _
      have h1 := hδ (x := ξL) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at h1; linarith
    have hψR : silversteinPsi c H ξR < silversteinPsi c H (α i) + ε := by
      have h1 := hδ (x := ξR)
        (by rw [Real.dist_eq, abs_lt]; dsimp only [ξR]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at h1; linarith
    have hlo := tendsto_measure_nthEigenvalue_le_silversteinPsi hS hH hZ hUI hT_psd hT_meas hInd
      hT_lsd hu_b hα_anti hα_gt hT_spikes hT_bulk i hξL_gt hξL_lt
    have hhi := tendsto_measure_silversteinPsi_le_nthEigenvalue hS hH hZ hUI hT_psd hT_meas hInd
      hT_lsd hu_b hα_anti hα_gt hT_spikes hT_bulk i hξR_gt hξR_lt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlo.add hhi) (Eventually.of_forall fun _ ↦ bot_le)
      (Eventually.of_forall fun k ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _))
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hnot hω
    exact absurd (abs_lt.mpr ⟨by linarith, by linarith⟩) (not_lt.mpr hω)
  · intro hb
    set C_A : ℝ := if hr : 0 < r then α ⟨0, hr⟩ + 1 else bMax + 1
    have hCA_nn : 0 ≤ C_A := by
      have hb_nn : 0 ≤ bMax := hH.upperSupportEdge_nonneg.trans hu_b
      dsimp only [C_A]; split_ifs with hr
      · linarith [hα_gt ⟨0, hr⟩]
      · linarith
    have hT_norm : Tendsto (fun k ↦ P {ω | C_A < ‖T k ω‖}) atTop (𝓝 0) := by
      by_cases hr : 0 < r
      · have hCA_eq : C_A = α ⟨0, hr⟩ + 1 := dite_eq_left hr
        have hsp0 := tendstoInMeasure_iff_norm.mp (hT_spikes ⟨0, hr⟩) 1 zero_lt_one
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsp0
          (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun k ↦ measure_mono ?_)
        intro ω hω
        simp only [Set.mem_ofPred_eq, hCA_eq, (hT_psd k ω).l2_opNorm_eq_nthEigenvalue_zero,
          Real.norm_eq_abs] at hω ⊢
        exact (show (1 : ℝ) ≤ (hT_psd k ω).isHermitian.nthEigenvalue 0 - α ⟨0, hr⟩ by
          linarith).trans (le_abs_self _)
      · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
        have hCA_eq : C_A = bMax + 1 := dite_eq_right hr
        refine (hT_bulk 1 zero_lt_one).congr fun k ↦ ?_
        congr 1; ext ω
        simp [hCA_eq, hr0, (hT_psd k ω).l2_opNorm_eq_nthEigenvalue_zero]
    have hLSD := hasLimitingSpectralDistributionInProb_anisotropic_of_indepFun hS hCA_nn hT_psd
      hT_meas hZ hUI hInd hH hT_lsd hT_norm
    have hF := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hS.aspectRatio_pos hH
    have hedge := upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge
      hH hS.aspectRatio_pos
    constructor
    · intro i hi
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hlo := tendsto_measure_nthEigenvalue_le_sub_of_lsd hS.tendsto_featureDim_atTop hF hLSD
        hedge i.val hε
      have hne : (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H)).Nonempty :=
        ⟨_, ⟨silversteinSpikeThreshold c H + 1, by simp, rfl⟩⟩
      obtain ⟨_, ⟨ξ, hξ_st, rfl⟩, hpsi_lt⟩ := exists_lt_of_csInf_lt hne
        (by rw [← generalizedMPBulkEdge_def]; linarith : sInf _ < generalizedMPBulkEdge c H + ε)
      rw [Set.mem_Ioi] at hξ_st
      have hξ_gt : max bMax (silversteinSpikeThreshold c H) < ξ :=
        max_lt (lt_of_le_of_lt hb hξ_st) hξ_st
      have hhi := tendsto_measure_silversteinPsi_le_nthEigenvalue hS hH hZ hUI hT_psd hT_meas hInd
        hT_lsd hu_b hα_anti hα_gt hT_spikes hT_bulk i hξ_gt (lt_of_le_of_lt hi hξ_st)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hlo.add hhi) (Eventually.of_forall fun _ ↦ bot_le)
        (Eventually.of_forall fun k ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _))
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hnot hω
      exact absurd (abs_lt.mpr ⟨by linarith, by linarith⟩) (not_lt.mpr hω)
    · rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hlo := tendsto_measure_nthEigenvalue_le_sub_of_lsd hS.tendsto_featureDim_atTop hF hLSD
        hedge r hε
      have hhi := tendsto_measure_nthEigenvalue_rank_ge_bulkEdge hS hH hZ hUI hT_psd hT_meas hInd
        hT_lsd r hu_b hb hT_bulk hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hlo.add hhi) (Eventually.of_forall fun _ ↦ bot_le)
        (Eventually.of_forall fun k ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _))
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hnot hω
      exact absurd (abs_lt.mpr ⟨by linarith, by linarith⟩) (not_lt.mpr hω)

end SpikedPhaseTransition

end ProbabilityTheory
