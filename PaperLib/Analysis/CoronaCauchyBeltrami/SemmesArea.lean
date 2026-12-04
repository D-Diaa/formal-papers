module

public import PaperLib.Analysis.Complex.PlanarAxisSquare
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Area Inequality, Null-Preimage Property, and Square Slice Oscillation

This module establishes the measure-theoretic and ACL-slice primitives for global analytic
`K`-quasiconformal homeomorphisms `ρ : ℂ ≃ₜ ℂ`:

- Exact identification `(fderiv ℝ f z).det = complexJacobian f z`, Wirtinger/operator-norm
  comparisons, and the sharp distortion bound `‖Df(z)‖^2 ≤ K * J_f(z)`.
- The area inequality `∫⁻ z in A, ofReal (J_ρ z) ≤ volume (ρ '' A)`, the real-valued area and
  $L^2$-gradient bounds, the null-preimage lemma `volume N = 0 → volume (ρ ⁻¹' N) = 0`, and the
  change-of-variables upper bound `∫⁻ z, ofReal (J_ρ z) * g (ρ z) ≤ ∫⁻ w, g w`.
- Slice-FTC oscillation bounds on axis-parallel squares `axisSquare a ℓ` for continuous real-valued
  ACL functions vanishing on subsets with controlled coordinate projections, together with
  connectedness of complements of planar balls.
-/

@[expose] public section

namespace Complex

open PaperLib.Complex

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

section LinearAlgebraAndJacobian

/-- The real Jacobian determinant `(fderiv ℝ f z).det` of any planar map `f : ℂ → ℂ` coincides
with its complex Jacobian `complexJacobian f z = ‖∂_z f(z)‖^2 - ‖∂_{\bar z} f(z)‖^2`. -/
theorem semmes_det_fderiv_eq_cJac (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  set L : ℂ →L[ℝ] ℂ := fderiv ℝ f z
  have hdet : L.det = (L 1).re * (L I).im - (L 1).im * (L I).re := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix basisOneI basisOneI L.toLinearMap 0 0 = (L 1).re := by
      simp [LinearMap.toMatrix_apply, basisOneI]
    have h10 : LinearMap.toMatrix basisOneI basisOneI L.toLinearMap 1 0 = (L 1).im := by
      simp [LinearMap.toMatrix_apply, basisOneI]
    have h01 : LinearMap.toMatrix basisOneI basisOneI L.toLinearMap 0 1 = (L I).re := by
      simp [LinearMap.toMatrix_apply, basisOneI]
    have h11 : LinearMap.toMatrix basisOneI basisOneI L.toLinearMap 1 1 = (L I).im := by
      simp [LinearMap.toMatrix_apply, basisOneI]
    rw [h00, h10, h01, h11]
    ring
  rw [hdet, complexJacobian_apply, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  simp only [normSq_apply, L, mul_re, mul_im, add_re, add_im, sub_re, sub_im,
    inv_re, inv_im, re_ofNat, im_ofNat, I_re, I_im]
  ring

/-- Operator-norm upper bound `‖Df(z)‖ ≤ ‖∂_z f(z)‖ + ‖∂_{\bar z} f(z)‖`. -/
theorem norm_fderiv_le_add_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
  calc
    ‖planarWirtingerDeriv f z * v + planarWirtingerDerivBar f z * conj v‖
        ≤ ‖planarWirtingerDeriv f z * v‖ + ‖planarWirtingerDerivBar f z * conj v‖ :=
      norm_add_le _ _
    _ = ‖planarWirtingerDeriv f z‖ * ‖v‖ + ‖planarWirtingerDerivBar f z‖ * ‖v‖ := by
      rw [norm_mul, norm_mul, RCLike.norm_conj]
    _ = (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) * ‖v‖ := by ring

/-- Pointwise bound `‖∂_z f(z)‖ ≤ ‖Df(z)‖`. -/
theorem norm_planarWirtingerDeriv_le_fderiv (f : ℂ → ℂ) (z : ℂ) :
    ‖planarWirtingerDeriv f z‖ ≤ ‖fderiv ℝ f z‖ := by
  rw [planarWirtingerDeriv_eq_fderiv, norm_mul, norm_inv, Complex.norm_ofNat]
  have h1 : ‖fderiv ℝ f z 1‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa using (fderiv ℝ f z).le_opNorm (1 : ℂ)
  have hI : ‖fderiv ℝ f z I‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa using (fderiv ℝ f z).le_opNorm I
  have hsub : ‖fderiv ℝ f z 1 - I * fderiv ℝ f z I‖ ≤ 2 * ‖fderiv ℝ f z‖ := by
    calc
      ‖fderiv ℝ f z 1 - I * fderiv ℝ f z I‖
          ≤ ‖fderiv ℝ f z 1‖ + ‖I * fderiv ℝ f z I‖ := norm_sub_le _ _
      _ = ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖ := by rw [norm_mul, norm_I, one_mul]
      _ ≤ ‖fderiv ℝ f z‖ + ‖fderiv ℝ f z‖ := add_le_add h1 hI
      _ = 2 * ‖fderiv ℝ f z‖ := by ring
  linarith

/-- Pointwise bound `‖∂_{\bar z} f(z)‖ ≤ ‖Df(z)‖`. -/
theorem norm_planarWirtingerDerivBar_le_fderiv (f : ℂ → ℂ) (z : ℂ) :
    ‖planarWirtingerDerivBar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  rw [planarWirtingerDerivBar_eq_fderiv, norm_mul, norm_inv, Complex.norm_ofNat]
  have h1 : ‖fderiv ℝ f z 1‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa using (fderiv ℝ f z).le_opNorm (1 : ℂ)
  have hI : ‖fderiv ℝ f z I‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa using (fderiv ℝ f z).le_opNorm I
  have hadd : ‖fderiv ℝ f z 1 + I * fderiv ℝ f z I‖ ≤ 2 * ‖fderiv ℝ f z‖ := by
    calc
      ‖fderiv ℝ f z 1 + I * fderiv ℝ f z I‖
          ≤ ‖fderiv ℝ f z 1‖ + ‖I * fderiv ℝ f z I‖ := norm_add_le _ _
      _ = ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖ := by rw [norm_mul, norm_I, one_mul]
      _ ≤ ‖fderiv ℝ f z‖ + ‖fderiv ℝ f z‖ := add_le_add h1 hI
      _ = 2 * ‖fderiv ℝ f z‖ := by ring
  linarith

/-- Sharp quasiconformal distortion inequality `‖Df(z)‖^2 ≤ K * J_f(z)`. -/
theorem semmes_norm_sq_le_mul_cJac {K : ℝ} {f : ℂ → ℂ} {z : ℂ} (hK : 1 ≤ K)
    (hbel : ‖planarWirtingerDerivBar f z‖ ≤
      beltramiEccentricity K * ‖planarWirtingerDeriv f z‖) :
    ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z := by
  set a := ‖planarWirtingerDeriv f z‖
  set b := ‖planarWirtingerDerivBar f z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hKpos : 0 < K + 1 := by linarith
  have hkb : (K + 1) * b ≤ (K - 1) * a := by
    rw [beltramiEccentricity_def] at hbel
    have hmul := mul_le_mul_of_nonneg_left hbel hKpos.le
    have hsimp : (K + 1) * ((K - 1) / (K + 1) * a) = (K - 1) * a := by
      field_simp [hKpos.ne']
    linarith
  have hstep : (a + b) ^ 2 ≤ K * (a ^ 2 - b ^ 2) := by nlinarith
  have hnorm : ‖fderiv ℝ f z‖ ≤ a + b := norm_fderiv_le_add_wirtinger f z
  rw [complexJacobian_apply]
  nlinarith [norm_nonneg (fderiv ℝ f z)]

/-- Upper bound `J_f(z) ≤ ‖Df(z)‖^2` for any planar map `f : ℂ → ℂ`. -/
theorem semmes_cJac_le_norm_fderiv_sq (f : ℂ → ℂ) (z : ℂ) :
    complexJacobian f z ≤ ‖fderiv ℝ f z‖ ^ 2 := by
  rw [complexJacobian_apply]
  have h1 := norm_planarWirtingerDeriv_le_fderiv f z
  have h2 : 0 ≤ ‖planarWirtingerDerivBar f z‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (planarWirtingerDeriv f z), norm_nonneg (fderiv ℝ f z)]

end LinearAlgebraAndJacobian

section AreaAndNullPreimage

/-- Existence of a full-measure measurable subset `s₀ ⊆ ℂ` on which a global `K`-quasiconformal
homeomorphism `ρ` is everywhere `ℝ`-differentiable with strictly positive complex Jacobian. -/
theorem exists_fullMeasure_diff_pos_set_of_qc {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) :
    ∃ s₀ : Set ℂ, MeasurableSet s₀ ∧ volume s₀ᶜ = 0 ∧
      ∀ z ∈ s₀, DifferentiableAt ℝ (ρ : ℂ → ℂ) z ∧ 0 < complexJacobian ρ z := by
  have hae : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ : ℂ → ℂ) z ∧ 0 < complexJacobian ρ z := by
    have hd := hqc.ae_differentiableAt
    have hj := hqc.ae_complexJacobian_pos
    rw [Measure.restrict_univ] at hd hj
    exact hd.and hj
  obtain ⟨t, hsub, ht_meas, ht_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  refine ⟨tᶜ, ht_meas.compl, by simpa using ht_zero, fun z hz ↦ ?_⟩
  by_contra hnot
  exact hz (hsub hnot)

/-- Area inequality for global analytic `K`-quasiconformal homeomorphisms: for every measurable set
`A ⊆ ℂ`, `∫⁻ z in A, ofReal (J_ρ z) ≤ volume (ρ '' A)`. -/
theorem semmes_lint_cJac_le_vol_img {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) {A : Set ℂ}
    (hA : MeasurableSet A) :
    ∫⁻ z in A, ENNReal.ofReal (complexJacobian ρ z) ∂volume ≤ volume (ρ '' A) := by
  obtain ⟨s₀, hs₀_meas, hs₀_compl, hs₀_prop⟩ := exists_fullMeasure_diff_pos_set_of_qc hqc
  have hae_eq : (A : Set ℂ) =ᵐ[volume] (A ∩ s₀ : Set ℂ) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (show A \ (A ∩ s₀) ⊆ s₀ᶜ from
      fun z hz hzs₀ ↦ hz.2 ⟨hz.1, hzs₀⟩) hs₀_compl, ?_⟩
    rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]
  rw [setLIntegral_congr hae_eq]
  have hcongr : ∫⁻ z in A ∩ s₀, ENNReal.ofReal (complexJacobian ρ z) ∂volume =
      ∫⁻ z in A ∩ s₀, ENNReal.ofReal |(fderiv ℝ (ρ : ℂ → ℂ) z).det| ∂volume := by
    refine setLIntegral_congr_fun (hA.inter hs₀_meas) fun z hz ↦ ?_
    rw [semmes_det_fderiv_eq_cJac, abs_of_pos (hs₀_prop z hz.2).2]
  rw [hcongr]
  calc
    ∫⁻ z in A ∩ s₀, ENNReal.ofReal |(fderiv ℝ (ρ : ℂ → ℂ) z).det| ∂volume
        ≤ volume ((ρ : ℂ → ℂ) '' (A ∩ s₀)) :=
      lintegral_abs_det_fderiv_le_addHaar_image volume (hA.inter hs₀_meas)
        (fun z hz ↦ (hs₀_prop z hz.2).1.hasFDerivAt.hasFDerivWithinAt)
        ρ.injective.injOn
    _ ≤ volume ((ρ : ℂ → ℂ) '' A) := measure_mono (image_mono inter_subset_left)

/-- Real-valued area inequality `∫ z in A, J_ρ z ≤ volume.real (ρ '' A)` when `ρ '' A` has
finite planar Lebesgue measure. -/
theorem setIntegral_complexJacobian_le_volume_real_image {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) {A : Set ℂ}
    (hA : MeasurableSet A) (hfin : volume ((ρ : ℂ → ℂ) '' A) ≠ ∞) :
    ∫ z in A, complexJacobian ρ z ∂volume ≤ volume.real ((ρ : ℂ → ℂ) '' A) := by
  have hle := semmes_lint_cJac_le_vol_img hqc hA
  have hpos : ∀ᵐ z ∂volume.restrict A, 0 ≤ complexJacobian ρ z := by
    have hj := hqc.ae_complexJacobian_pos
    rw [Measure.restrict_univ] at hj
    exact ae_restrict_of_ae (hj.mono fun _ h ↦ h.le)
  have hint : IntegrableOn (complexJacobian ρ) A volume := by
    refine ⟨(measurable_complexJacobian _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ z in A, ‖complexJacobian ρ z‖ₑ ∂volume =
        ∫⁻ z in A, ENNReal.ofReal (complexJacobian ρ z) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hpos] with z hz
      rw [Real.eNorm_eq_ofReal hz]
    rw [heq]
    exact hle.trans_lt hfin.lt_top
  rw [integral_eq_lintegral_of_nonneg_ae hpos hint.aestronglyMeasurable, Measure.real_def]
  exact ENNReal.toReal_mono hfin hle

/-- Area-controlled $L^2$ gradient bound on any measurable set `A` whose image has finite area:
`∫ z in A, ‖∂_z ρ z‖ ^ 2 ≤ K * volume.real (ρ '' A)`. -/
theorem setIntegral_norm_planarWirtingerDeriv_sq_le_volume_real_image {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) {A : Set ℂ}
    (hA : MeasurableSet A) (hfin : volume ((ρ : ℂ → ℂ) '' A) ≠ ∞) :
    ∫ z in A, ‖planarWirtingerDeriv ρ z‖ ^ 2 ∂volume ≤
      K * volume.real ((ρ : ℂ → ℂ) '' A) := by
  have hle_j : ∀ᵐ z ∂volume.restrict A,
      ‖planarWirtingerDeriv ρ z‖ ^ 2 ≤ K * complexJacobian ρ z := by
    have hbel := hqc.ae_norm_planarWirtingerDerivBar_le
    rw [Measure.restrict_univ] at hbel
    refine ae_restrict_of_ae (hbel.mono fun z hz ↦ ?_)
    have h1 := norm_planarWirtingerDeriv_le_fderiv (ρ : ℂ → ℂ) z
    have h2 := semmes_norm_sq_le_mul_cJac hqc.one_le hz
    nlinarith [norm_nonneg (planarWirtingerDeriv ρ z), norm_nonneg (fderiv ℝ (ρ : ℂ → ℂ) z)]
  have hJ_int : IntegrableOn (complexJacobian ρ) A volume := by
    have hpos : ∀ᵐ z ∂volume.restrict A, 0 ≤ complexJacobian ρ z := by
      have hj := hqc.ae_complexJacobian_pos
      rw [Measure.restrict_univ] at hj
      exact ae_restrict_of_ae (hj.mono fun _ h ↦ h.le)
    refine ⟨(measurable_complexJacobian _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ z in A, ‖complexJacobian ρ z‖ₑ ∂volume =
        ∫⁻ z in A, ENNReal.ofReal (complexJacobian ρ z) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hpos] with z hz
      rw [Real.eNorm_eq_ofReal hz]
    rw [heq]
    exact (semmes_lint_cJac_le_vol_img hqc hA).trans_lt hfin.lt_top
  have hD_int : IntegrableOn (fun z ↦ ‖planarWirtingerDeriv ρ z‖ ^ 2) A volume := by
    refine (hJ_int.const_mul K).mono'
      (((measurable_planarWirtingerDeriv _).norm.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [hle_j] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  calc
    ∫ z in A, ‖planarWirtingerDeriv ρ z‖ ^ 2 ∂volume
        ≤ ∫ z in A, K * complexJacobian ρ z ∂volume :=
      integral_mono_ae hD_int (hJ_int.const_mul K) hle_j
    _ = K * ∫ z in A, complexJacobian ρ z ∂volume := integral_const_mul K _
    _ ≤ K * volume.real ((ρ : ℂ → ℂ) '' A) :=
      mul_le_mul_of_nonneg_left (setIntegral_complexJacobian_le_volume_real_image hqc hA hfin)
        (by linarith [hqc.one_le])

/-- Null-preimage property for global analytic `K`-quasiconformal homeomorphisms:
if `volume N = 0`, then `volume (ρ ⁻¹' N) = 0`. -/
theorem volume_preimage_eq_zero_of_qc {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) {N : Set ℂ}
    (hN : volume N = 0) : volume (ρ ⁻¹' N) = 0 := by
  obtain ⟨M, hNM, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null hN
  have hpre_meas : MeasurableSet (ρ ⁻¹' M) := hM_meas.preimage ρ.continuous.measurable
  have hlint : ∫⁻ z in ρ ⁻¹' M, ENNReal.ofReal (complexJacobian ρ z) ∂volume = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      ∫⁻ z in ρ ⁻¹' M, ENNReal.ofReal (complexJacobian ρ z) ∂volume
          ≤ volume ((ρ : ℂ → ℂ) '' (ρ ⁻¹' M)) :=
        semmes_lint_cJac_le_vol_img hqc hpre_meas
      _ ≤ volume M := measure_mono (image_preimage_subset _ _)
      _ = 0 := hM_zero
  have hae_zero : ∀ᵐ z ∂volume.restrict (ρ ⁻¹' M),
      ENNReal.ofReal (complexJacobian ρ z) = 0 :=
    (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (measurable_complexJacobian _))).mp hlint
  have hae_pos : ∀ᵐ z ∂volume.restrict (ρ ⁻¹' M), 0 < complexJacobian ρ z := by
    have hj := hqc.ae_complexJacobian_pos
    rw [Measure.restrict_univ] at hj
    exact ae_restrict_of_ae hj
  have hae_false : ∀ᵐ _ ∂volume.restrict (ρ ⁻¹' M), False := by
    filter_upwards [hae_zero, hae_pos] with z hz0 hzp
    exact (ENNReal.ofReal_pos.mpr hzp).ne' hz0
  have hpre_M_zero : volume (ρ ⁻¹' M) = 0 := by
    have h1 := ae_iff.mp hae_false
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at h1
    exact h1
  exact measure_mono_null (preimage_mono hNM) hpre_M_zero

/-- Change-of-variables upper bound (requiring no Lusin `(N)` property): for every `g : ℂ → ℝ≥0∞`,
`∫⁻ z, ofReal (J_ρ z) * g (ρ z) ≤ ∫⁻ w, g w`. -/
theorem lintegral_complexJacobian_mul_comp_le {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, ENNReal.ofReal (complexJacobian ρ z) * g (ρ z) ∂volume ≤ ∫⁻ w, g w ∂volume := by
  obtain ⟨s₀, hs₀_meas, hs₀_compl, hs₀_prop⟩ := exists_fullMeasure_diff_pos_set_of_qc hqc
  have hae_s₀ : (Set.univ : Set ℂ) =ᵐ[volume] s₀ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun z hz ↦ hz.2) hs₀_compl, ?_⟩
    simp
  calc
    ∫⁻ z, ENNReal.ofReal (complexJacobian ρ z) * g (ρ z) ∂volume
        = ∫⁻ z in Set.univ, ENNReal.ofReal (complexJacobian ρ z) * g (ρ z) ∂volume := by
      rw [Measure.restrict_univ]
    _ = ∫⁻ z in s₀, ENNReal.ofReal (complexJacobian ρ z) * g (ρ z) ∂volume :=
      setLIntegral_congr hae_s₀
    _ = ∫⁻ z in s₀, ENNReal.ofReal |(fderiv ℝ (ρ : ℂ → ℂ) z).det| * g (ρ z) ∂volume := by
      refine setLIntegral_congr_fun hs₀_meas fun z hz ↦ ?_
      rw [semmes_det_fderiv_eq_cJac, abs_of_pos (hs₀_prop z hz).2]
    _ = ∫⁻ w in (ρ : ℂ → ℂ) '' s₀, g w ∂volume :=
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs₀_meas
        (fun z hz ↦ (hs₀_prop z hz).1.hasFDerivAt.hasFDerivWithinAt) ρ.injective.injOn g).symm
    _ ≤ ∫⁻ w, g w ∂volume := setLIntegral_le_lintegral _ _

end AreaAndNullPreimage

section SquareOscillation

/-- Slice-FTC oscillation bound on a square `axisSquare a ℓ`: if `u : ℂ → ℝ` is continuous with
`0 ≤ u`, real-valued ACL on `axisSquare a ℓ`, a.e. `ℝ`-differentiable on `axisSquare a ℓ`, and
`I_A ⊆ Icc (a.re - ℓ/2) (a.re + ℓ/2)` is measurable such that for every `x ∈ I_A` there is
`y ∈ Icc (a.im - ℓ/2) (a.im + ℓ/2)` with `u (x + y * I) = 0`, then
`volume.real I_A * ∫ z in axisSquare a ℓ, u z ≤ 2 * ℓ ^ 2 * ∫ z in axisSquare a ℓ, ‖Df z‖`. -/
theorem mul_setIntegral_le_of_re_zero_proj {a : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {u : ℂ → ℝ} (hu_cont : Continuous u) (hu0 : ∀ z, 0 ≤ u z)
    (hu_diff : ∀ᵐ z ∂volume.restrict (axisSquare a ℓ), DifferentiableAt ℝ u z)
    (hu_x : ∀ᵐ y : ℝ ∂volume.restrict (Icc (a.im - ℓ / 2) (a.im + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I))
        (a.re - ℓ / 2) (a.re + ℓ / 2))
    (hu_y : ∀ᵐ x : ℝ ∂volume.restrict (Icc (a.re - ℓ / 2) (a.re + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I))
        (a.im - ℓ / 2) (a.im + ℓ / 2))
    (hu_grad : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖) (axisSquare a ℓ) volume)
    {I_A : Set ℝ} (hIA_meas : MeasurableSet I_A)
    (hIA_sub : I_A ⊆ Icc (a.re - ℓ / 2) (a.re + ℓ / 2))
    (hIA_zero : ∀ x ∈ I_A, ∃ y ∈ Icc (a.im - ℓ / 2) (a.im + ℓ / 2),
      u ((x : ℂ) + (y : ℂ) * I) = 0) :
    volume.real I_A * ∫ z in axisSquare a ℓ, u z ∂volume ≤
      2 * ℓ ^ 2 * ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume := by
  set Ix := Icc (a.re - ℓ / 2) (a.re + ℓ / 2)
  set Iy := Icc (a.im - ℓ / 2) (a.im + ℓ / 2)
  have hIx_le : a.re - ℓ / 2 ≤ a.re + ℓ / 2 := by linarith
  have hIy_le : a.im - ℓ / 2 ≤ a.im + ℓ / 2 := by linarith
  have hIx_vol : volume.real Ix = ℓ := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hIy_vol : volume.real Iy = ℓ := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hIA_le : volume.real I_A ≤ ℓ := by
    rw [← hIx_vol]
    exact measureReal_mono hIA_sub measure_Icc_lt_top.ne
  have hprod_eq : measurableEquivRealProd.symm ⁻¹' (axisSquare a ℓ) = Ix ×ˢ Iy := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_axisSquare_iff, mem_prod, mem_Icc, Ix, Iy,
      measurableEquivRealProd_symm_apply, sub_re, sub_im, abs_le]
    constructor <;> intro ⟨h1, h2⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving measurableEquivRealProd.symm
      ((volume.restrict Ix).prod (volume.restrict Iy)) (volume.restrict (axisSquare a ℓ)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hprod_eq]
    exact volume_preserving_equiv_real_prod.symm.restrict_preimage
      (measurableSet_axisSquare a ℓ)
  have hcoe_xy : ∀ p : ℝ × ℝ, measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    intro ⟨x, y⟩
    apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
  have hu_int : IntegrableOn u (axisSquare a ℓ) volume :=
    hu_cont.continuousOn.integrableOn_compact (isCompact_axisSquare a ℓ)
  have hu_prod : Integrable (fun p : ℝ × ℝ ↦ u ((p.1 : ℂ) + (p.2 : ℂ) * I))
      ((volume.restrict Ix).prod (volume.restrict Iy)) := by
    have h := (hmp.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).mpr hu_int
    simpa [Function.comp_def, hcoe_xy] using h
  have hg_prod : Integrable (fun p : ℝ × ℝ ↦ ‖fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
      ((volume.restrict Ix).prod (volume.restrict Iy)) := by
    have h := (hmp.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).mpr hu_grad
    simpa [Function.comp_def, hcoe_xy] using h
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict Ix).prod (volume.restrict Iy)),
      DifferentiableAt ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    simpa [hcoe_xy] using hmp.quasiMeasurePreserving.ae hu_diff
  have hhor : ∀ᵐ y : ℝ ∂volume.restrict Iy,
      IntegrableOn (fun s : ℝ ↦ ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖) Ix volume ∧
      ∀ x₁ ∈ Ix, ∀ x₂ ∈ Ix,
        u ((x₂ : ℂ) + (y : ℂ) * I) - u ((x₁ : ℂ) + (y : ℂ) * I) ≤
          ∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume := by
    have hdiff_y : ∀ᵐ y : ℝ ∂volume.restrict Iy,
        ∀ᵐ x : ℝ ∂volume.restrict Ix, DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * I) := by
      have hswap := Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_prod)
      simpa using hswap
    filter_upwards [hu_x, hdiff_y, hg_prod.prod_left_ae] with y hy_ac hy_diff hy_int
    refine ⟨hy_int, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    set φ : ℝ → ℝ := fun x ↦ u ((x : ℂ) + (y : ℂ) * I)
    have hsub : uIcc x₁ x₂ ⊆ uIcc (a.re - ℓ / 2) (a.re + ℓ / 2) := by
      rw [uIcc_of_le hIx_le]
      exact uIcc_subset_Icc hx₁ hx₂
    have hftc : ∫ s in x₁..x₂, deriv φ s = φ x₂ - φ x₁ := (hy_ac.mono hsub).integral_deriv_eq_sub
    have hderiv_le : ∀ᵐ s ∂volume.restrict Ix,
        ‖deriv φ s‖ ≤ ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ := by
      filter_upwards [hy_diff] with s hs
      have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) (1 : ℂ) s := by
        simpa using (Complex.ofRealCLM.hasFDerivAt (x := s)).hasDerivAt.add_const ((y : ℂ) * I)
      have hcomp : HasDerivAt φ (fderiv ℝ u ((s : ℂ) + (y : ℂ) * I) 1) s :=
        hs.hasFDerivAt.comp_hasDerivAt s hline
      rw [hcomp.deriv]
      simpa using (fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)).le_opNorm (1 : ℂ)
    have hφ_int : IntervalIntegrable (deriv φ) volume x₁ x₂ :=
      (hy_ac.mono hsub).intervalIntegrable_deriv
    calc
      φ x₂ - φ x₁ = ∫ s in x₁..x₂, deriv φ s := hftc.symm
      _ ≤ |∫ s in x₁..x₂, deriv φ s| := le_abs_self _
      _ = ‖∫ s in x₁..x₂, deriv φ s‖ := rfl
      _ ≤ ∫ s in uIoc x₁ x₂, ‖deriv φ s‖ ∂volume := by
        rw [intervalIntegral.norm_intervalIntegral_eq]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ s in uIoc x₁ x₂, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume := by
        have hsub_Ix : uIoc x₁ x₂ ⊆ Ix := uIoc_subset_uIcc.trans (uIcc_subset_Icc hx₁ hx₂)
        exact integral_mono_ae hφ_int.def'.norm (IntegrableOn.mono_set hy_int hsub_Ix)
          (ae_restrict_of_ae_restrict_of_subset hsub_Ix hderiv_le)
      _ ≤ ∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume :=
        setIntegral_mono_set hy_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc hx₁ hx₂)))
  have hver : ∀ᵐ x : ℝ ∂volume.restrict I_A,
      ∀ y ∈ Iy, u ((x : ℂ) + (y : ℂ) * I) ≤
        ∫ t in Iy, ‖fderiv ℝ u ((x : ℂ) + (t : ℂ) * I)‖ ∂volume := by
    have hdiff_x : ∀ᵐ x : ℝ ∂volume.restrict Ix,
        ∀ᵐ y : ℝ ∂volume.restrict Iy, DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * I) :=
      Measure.ae_ae_of_ae_prod hdiff_prod
    have hcomb : ∀ᵐ x : ℝ ∂volume.restrict I_A,
        x ∈ I_A ∧
        AbsolutelyContinuousOnInterval (fun y : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I))
          (a.im - ℓ / 2) (a.im + ℓ / 2) ∧
        (∀ᵐ y : ℝ ∂volume.restrict Iy, DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * I)) ∧
        IntegrableOn (fun t : ℝ ↦ ‖fderiv ℝ u ((x : ℂ) + (t : ℂ) * I)‖) Iy volume := by
      refine (ae_restrict_mem hIA_meas).and ?_
      exact ae_restrict_of_ae_restrict_of_subset hIA_sub
        (hu_y.and (hdiff_x.and hg_prod.prod_right_ae))
    filter_upwards [hcomb] with x ⟨hx_mem, hx_ac, hx_diff, hx_int⟩ y hy
    obtain ⟨y₀, hy₀, hzero⟩ := hIA_zero x hx_mem
    set ψ : ℝ → ℝ := fun t ↦ u ((x : ℂ) + (t : ℂ) * I)
    have hsub : uIcc y₀ y ⊆ uIcc (a.im - ℓ / 2) (a.im + ℓ / 2) := by
      rw [uIcc_of_le hIy_le]
      exact uIcc_subset_Icc hy₀ hy
    have hftc : ∫ t in y₀..y, deriv ψ t = ψ y - ψ y₀ := (hx_ac.mono hsub).integral_deriv_eq_sub
    have hderiv_le : ∀ᵐ t ∂volume.restrict Iy,
        ‖deriv ψ t‖ ≤ ‖fderiv ℝ u ((x : ℂ) + (t : ℂ) * I)‖ := by
      filter_upwards [hx_diff] with t ht
      have hline : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I t := by
        simpa using
          (((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).mul_const I).const_add (x : ℂ)
      have hcomp : HasDerivAt ψ (fderiv ℝ u ((x : ℂ) + (t : ℂ) * I) I) t :=
        ht.hasFDerivAt.comp_hasDerivAt t hline
      rw [hcomp.deriv]
      simpa using (fderiv ℝ u ((x : ℂ) + (t : ℂ) * I)).le_opNorm I
    have hψ_int : IntervalIntegrable (deriv ψ) volume y₀ y :=
      (hx_ac.mono hsub).intervalIntegrable_deriv
    calc
      ψ y = ψ y - ψ y₀ := by dsimp only [ψ]; rw [hzero, sub_zero]
      _ = ∫ t in y₀..y, deriv ψ t := hftc.symm
      _ ≤ |∫ t in y₀..y, deriv ψ t| := le_abs_self _
      _ = ‖∫ t in y₀..y, deriv ψ t‖ := rfl
      _ ≤ ∫ t in uIoc y₀ y, ‖deriv ψ t‖ ∂volume := by
        rw [intervalIntegral.norm_intervalIntegral_eq]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ t in uIoc y₀ y, ‖fderiv ℝ u ((x : ℂ) + (t : ℂ) * I)‖ ∂volume := by
        have hsub_Iy : uIoc y₀ y ⊆ Iy := uIoc_subset_uIcc.trans (uIcc_subset_Icc hy₀ hy)
        exact integral_mono_ae hψ_int.def'.norm (IntegrableOn.mono_set hx_int hsub_Iy)
          (ae_restrict_of_ae_restrict_of_subset hsub_Iy hderiv_le)
      _ ≤ ∫ t in Iy, ‖fderiv ℝ u ((x : ℂ) + (t : ℂ) * I)‖ ∂volume :=
        setIntegral_mono_set hx_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc hy₀ hy)))
  have hQ_u : ∫ z in axisSquare a ℓ, u z ∂volume =
      ∫ y in Iy, ∫ x in Ix, u ((x : ℂ) + (y : ℂ) * I) ∂volume ∂volume := by
    rw [← hmp.integral_comp' (g := u)]
    simp_rw [hcoe_xy]
    exact integral_prod_symm _ hu_prod
  have hQ_g_yx : ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume =
      ∫ y in Iy, ∫ x in Ix, ‖fderiv ℝ u ((x : ℂ) + (y : ℂ) * I)‖ ∂volume ∂volume := by
    rw [← hmp.integral_comp' (g := fun z ↦ ‖fderiv ℝ u z‖)]
    simp_rw [hcoe_xy]
    exact integral_prod_symm _ hg_prod
  have hQ_g_xy : ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume =
      ∫ x in Ix, ∫ y in Iy, ‖fderiv ℝ u ((x : ℂ) + (y : ℂ) * I)‖ ∂volume ∂volume := by
    rw [← hmp.integral_comp' (g := fun z ↦ ‖fderiv ℝ u z‖)]
    simp_rw [hcoe_xy]
    exact integral_prod _ hg_prod
  have hpt_x₁ : ∀ᵐ x₁ : ℝ ∂volume.restrict I_A,
      ∫ z in axisSquare a ℓ, u z ∂volume ≤
        ℓ ^ 2 * (∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) +
          ℓ * ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume := by
    filter_upwards [ae_restrict_mem hIA_meas, hver] with x₁ hx₁_mem hx₁_ver
    have hx₁_Ix : x₁ ∈ Ix := hIA_sub hx₁_mem
    have hy_step : ∀ᵐ y : ℝ ∂volume.restrict Iy,
        ∫ x₂ in Ix, u ((x₂ : ℂ) + (y : ℂ) * I) ∂volume ≤
          ℓ * (∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) +
            ℓ * (∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hhor, hu_prod.prod_left_ae]
        with y hy_Iy hy_hor hy_u_int
      have h1 : ∀ x₂ ∈ Ix, u ((x₂ : ℂ) + (y : ℂ) * I) ≤
          (∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) +
            (∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume) := fun x₂ hx₂ ↦ by
        have h_a := hx₁_ver y hy_Iy
        have h_b := hy_hor.2 x₁ hx₁_Ix x₂ hx₂
        linarith
      calc
        ∫ x₂ in Ix, u ((x₂ : ℂ) + (y : ℂ) * I) ∂volume
            ≤ ∫ _ in Ix, ((∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) +
                (∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume)) ∂volume :=
          setIntegral_mono_on hy_u_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc h1
        _ = ℓ * (∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) +
              ℓ * (∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume) := by
          rw [setIntegral_const, smul_eq_mul, hIx_vol, mul_add]
    have hint_lhs : Integrable (fun y : ℝ ↦ ∫ x₂ in Ix, u ((x₂ : ℂ) + (y : ℂ) * I) ∂volume)
        (volume.restrict Iy) := hu_prod.integral_prod_right
    have hint_g_y : Integrable
        (fun y : ℝ ↦ ∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume)
        (volume.restrict Iy) := hg_prod.integral_prod_right
    have hint_rhs : Integrable
        (fun y : ℝ ↦ ℓ * (∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) +
          ℓ * (∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume))
        (volume.restrict Iy) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hint_g_y.const_mul ℓ)
    rw [hQ_u]
    calc
      ∫ y in Iy, ∫ x₂ in Ix, u ((x₂ : ℂ) + (y : ℂ) * I) ∂volume ∂volume
          ≤ ∫ y in Iy, (ℓ * (∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) +
              ℓ * (∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume)) ∂volume :=
        integral_mono_ae hint_lhs hint_rhs hy_step
      _ = (∫ _ in Iy, ℓ * (∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) ∂volume) +
            ℓ * ∫ y in Iy, ∫ s in Ix, ‖fderiv ℝ u ((s : ℂ) + (y : ℂ) * I)‖ ∂volume ∂volume := by
        rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hint_g_y.const_mul ℓ)]
        congr 1
        exact integral_const_mul _ _
      _ = ℓ ^ 2 * (∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) +
            ℓ * ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume := by
        rw [setIntegral_const, smul_eq_mul, hIy_vol, ← hQ_g_yx]
        ring
  have hIA_fin : volume I_A ≠ ∞ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hIA_sub)
  have hint_x₁_g : IntegrableOn
      (fun x₁ : ℝ ↦ ∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) I_A volume :=
    IntegrableOn.mono_set hg_prod.integral_prod_left hIA_sub
  have hint_x₁_rhs : IntegrableOn
      (fun x₁ : ℝ ↦ ℓ ^ 2 * (∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume) +
        ℓ * ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume) I_A volume :=
    (hint_x₁_g.const_mul (ℓ ^ 2)).add (integrableOn_const (hs := hIA_fin))
  have hfin_int := integral_mono_ae (integrableOn_const (hs := hIA_fin)) hint_x₁_rhs hpt_x₁
  rw [setIntegral_const, smul_eq_mul,
    integral_add (hint_x₁_g.const_mul (ℓ ^ 2)) (integrableOn_const (hs := hIA_fin)),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hfin_int
  have hmono_IA : ∫ x₁ in I_A, ∫ t in Iy, ‖fderiv ℝ u ((x₁ : ℂ) + (t : ℂ) * I)‖ ∂volume ∂volume ≤
      ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume := by
    rw [hQ_g_xy]
    exact setIntegral_mono_set hg_prod.integral_prod_left
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hIA_sub)
  have hQg_nonneg : 0 ≤ ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hmono_IA (sq_nonneg ℓ)
  have h2 := mul_le_mul_of_nonneg_right hIA_le (mul_nonneg hℓ.le hQg_nonneg)
  have _ := hu0
  linarith

/-- Symmetric `im`-projection slice-FTC oscillation bound obtained by isometric coordinate swap. -/
theorem mul_setIntegral_le_of_im_zero_proj {a : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {u : ℂ → ℝ} (hu_cont : Continuous u) (hu0 : ∀ z, 0 ≤ u z)
    (hu_diff : ∀ᵐ z ∂volume.restrict (axisSquare a ℓ), DifferentiableAt ℝ u z)
    (hu_x : ∀ᵐ y : ℝ ∂volume.restrict (Icc (a.im - ℓ / 2) (a.im + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I))
        (a.re - ℓ / 2) (a.re + ℓ / 2))
    (hu_y : ∀ᵐ x : ℝ ∂volume.restrict (Icc (a.re - ℓ / 2) (a.re + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I))
        (a.im - ℓ / 2) (a.im + ℓ / 2))
    (hu_grad : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖) (axisSquare a ℓ) volume)
    {J_A : Set ℝ} (hJA_meas : MeasurableSet J_A)
    (hJA_sub : J_A ⊆ Icc (a.im - ℓ / 2) (a.im + ℓ / 2))
    (hJA_zero : ∀ y ∈ J_A, ∃ x ∈ Icc (a.re - ℓ / 2) (a.re + ℓ / 2),
      u ((x : ℂ) + (y : ℂ) * I) = 0) :
    volume.real J_A * ∫ z in axisSquare a ℓ, u z ∂volume ≤
      2 * ℓ ^ 2 * ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume := by
  let S : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun z ↦ (z.im : ℂ) + (z.re : ℂ) * I
          invFun := fun z ↦ (z.im : ℂ) + (z.re : ℂ) * I
          map_add' := fun z w ↦ by apply Complex.ext <;> simp
          map_smul' := fun r z ↦ by apply Complex.ext <;> simp
          left_inv := fun z ↦ by apply Complex.ext <;> simp
          right_inv := fun z ↦ by apply Complex.ext <;> simp }
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
        simp [normSq_apply]; ring }
  have hS_apply : ∀ x y : ℝ, S ((x : ℂ) + (y : ℂ) * I) = (y : ℂ) + (x : ℂ) * I := fun x y ↦ by
    apply Complex.ext <;> simp [S]
  have hS_sq : S ⁻¹' axisSquare a ℓ = axisSquare (S a) ℓ := by
    ext z
    simp [mem_axisSquare_iff, S, and_comm]
  have hS_mp : MeasurePreserving S (volume.restrict (axisSquare (S a) ℓ))
      (volume.restrict (axisSquare a ℓ)) := by
    rw [← hS_sq]
    exact S.measurePreserving.restrict_preimage (measurableSet_axisSquare a ℓ)
  let v : ℂ → ℝ := u ∘ S
  have hv_fderiv : ∀ z, ‖fderiv ℝ v z‖ = ‖fderiv ℝ u (S z)‖ := fun z ↦ by
    by_cases h : DifferentiableAt ℝ u (S z)
    · have hcomp : HasFDerivAt v ((fderiv ℝ u (S z)).comp S.toContinuousLinearMap) z :=
        h.hasFDerivAt.comp z S.toContinuousLinearMap.hasFDerivAt
      rw [hcomp.fderiv]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ S
    · have hv_nd : ¬DifferentiableAt ℝ v z := fun hv_d ↦ by
        have hSinv : S (S z) = z := by apply Complex.ext <;> simp [S]
        have hu_eq : u = v ∘ S := funext fun w ↦ by
          change u w = u (S (S w))
          rw [show S (S w) = w by apply Complex.ext <;> simp [S]]
        have hv_d' : DifferentiableAt ℝ v (S (S z)) := by rwa [hSinv]
        have hu_d : DifferentiableAt ℝ u (S z) := by
          rw [hu_eq]
          exact hv_d'.comp (S z) S.differentiableAt
        exact h hu_d
      rw [fderiv_zero_of_not_differentiableAt hv_nd, fderiv_zero_of_not_differentiableAt h]
  have hv_diff : ∀ᵐ z ∂volume.restrict (axisSquare (S a) ℓ), DifferentiableAt ℝ v z := by
    filter_upwards [hS_mp.quasiMeasurePreserving.ae hu_diff] with z hz
    exact hz.comp z S.differentiableAt
  have hv_x : ∀ᵐ y : ℝ ∂volume.restrict (Icc ((S a).im - ℓ / 2) ((S a).im + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ v ((x : ℂ) + (y : ℂ) * I))
        ((S a).re - ℓ / 2) ((S a).re + ℓ / 2) := by
    simpa [v, hS_apply, S] using hu_y
  have hv_y : ∀ᵐ x : ℝ ∂volume.restrict (Icc ((S a).re - ℓ / 2) ((S a).re + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ v ((x : ℂ) + (y : ℂ) * I))
        ((S a).im - ℓ / 2) ((S a).im + ℓ / 2) := by
    simpa [v, hS_apply, S] using hu_x
  have hv_grad : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ v z‖) (axisSquare (S a) ℓ) volume := by
    simp_rw [hv_fderiv]
    exact (hS_mp.integrable_comp_emb S.toHomeomorph.measurableEmbedding).mpr hu_grad
  have hmain := mul_setIntegral_le_of_re_zero_proj hℓ (hu_cont.comp S.continuous)
    (fun z ↦ hu0 (S z)) hv_diff hv_x hv_y hv_grad hJA_meas (by simpa [S] using hJA_sub)
    (fun y hy ↦ by
      obtain ⟨x, hx, h0⟩ := hJA_zero y hy
      exact ⟨x, by simpa [S] using hx, by simpa [v, hS_apply] using h0⟩)
  have hu_eq : ∫ z in axisSquare (S a) ℓ, v z ∂volume = ∫ z in axisSquare a ℓ, u z ∂volume :=
    hS_mp.integral_comp S.toHomeomorph.measurableEmbedding u
  have hg_eq : ∫ z in axisSquare (S a) ℓ, ‖fderiv ℝ v z‖ ∂volume =
      ∫ z in axisSquare a ℓ, ‖fderiv ℝ u z‖ ∂volume := by
    simp_rw [hv_fderiv]
    exact hS_mp.integral_comp S.toHomeomorph.measurableEmbedding (fun z ↦ ‖fderiv ℝ u z‖)
  rwa [hu_eq, hg_eq] at hmain

/-- Measure bound for the folded distance map `x ↦ |x - c|`:
`volume ((fun x ↦ |x - c|) '' s) ≤ 2 * volume s`. -/
theorem volume_image_abs_sub_le (c : ℝ) (s : Set ℝ) :
    volume ((fun x : ℝ ↦ |x - c|) '' s) ≤ 2 * volume s := by
  have hsub : (fun x : ℝ ↦ |x - c|) '' s ⊆
      ((fun x : ℝ ↦ x - c) '' s) ∪ ((fun x : ℝ ↦ c - x) '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : c ≤ x
    · exact Or.inl ⟨x, hx, by dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr h)]⟩
    · exact Or.inr ⟨x, hx, by dsimp only; rw [abs_of_neg (sub_neg.mpr (not_le.mp h)), neg_sub]⟩
  calc
    volume ((fun x : ℝ ↦ |x - c|) '' s)
        ≤ volume (((fun x : ℝ ↦ x - c) '' s) ∪ ((fun x : ℝ ↦ c - x) '' s)) := measure_mono hsub
    _ ≤ volume ((fun x : ℝ ↦ x - c) '' s) + volume ((fun x : ℝ ↦ c - x) '' s) :=
      measure_union_le _ _
    _ = volume s + volume s := by
      have h1 : volume ((fun x : ℝ ↦ x - c) '' s) = volume s := by
        have himg : (fun x : ℝ ↦ x - c) '' s = (fun x : ℝ ↦ x + c) ⁻¹' s := by
          ext y
          exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
            fun hy ↦ ⟨y + c, hy, by ring⟩⟩
        rw [himg, measure_preimage_add_right]
      have h2 : volume ((fun x : ℝ ↦ c - x) '' s) = volume s := by
        have himg : (fun x : ℝ ↦ c - x) '' s = (fun x : ℝ ↦ c - x) ⁻¹' s := by
          ext y
          exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
            fun hy ↦ ⟨c - y, hy, by ring⟩⟩
        rw [himg]
        exact (volume.measurePreserving_sub_left c).measure_preimage_emb
          (MeasurableEquiv.subLeft c).measurableEmbedding s
      rw [h1, h2]
    _ = 2 * volume s := (two_mul _).symm

/-- Projection lower bound on `axisSquare a ℓ`: if `A ⊆ axisSquare a ℓ` is compact and the
`ℓ^∞`-distance image `(fun z ↦ max |z.re - a.re| |z.im - a.im|) '' A` contains `[p, q]`, then
`q - p ≤ 2 * volume.real (Complex.re '' A) + 2 * volume.real (Complex.im '' A)`. -/
theorem sub_le_two_mul_proj_re_add_im {a : ℂ} {ℓ p q : ℝ} (hpq : p ≤ q)
    {A : Set ℂ} (hA_sub : A ⊆ axisSquare a ℓ)
    (hcov : Icc p q ⊆ (fun z : ℂ ↦ max |z.re - a.re| |z.im - a.im|) '' A) :
    q - p ≤ 2 * volume.real (Complex.re '' A) + 2 * volume.real (Complex.im '' A) := by
  have hI : Complex.re '' A ⊆ Icc (a.re - ℓ / 2) (a.re + ℓ / 2) := by
    rintro _ ⟨z, hzA, rfl⟩
    have h := (mem_axisSquare_iff.mp (hA_sub hzA)).1
    rw [sub_re, abs_le] at h
    exact ⟨by linarith, by linarith⟩
  have hJ : Complex.im '' A ⊆ Icc (a.im - ℓ / 2) (a.im + ℓ / 2) := by
    rintro _ ⟨z, hzA, rfl⟩
    have h := (mem_axisSquare_iff.mp (hA_sub hzA)).2
    rw [sub_im, abs_le] at h
    exact ⟨by linarith, by linarith⟩
  have hsub : Icc p q ⊆
      ((fun x ↦ |x - a.re|) '' (Complex.re '' A)) ∪
        ((fun y ↦ |y - a.im|) '' (Complex.im '' A)) := by
    intro t ht
    obtain ⟨z, hzA, hgz⟩ := hcov ht
    rcases max_choice |z.re - a.re| |z.im - a.im| with hmax | hmax
    · exact Or.inl ⟨z.re, ⟨z, hzA, rfl⟩, hmax.symm.trans hgz⟩
    · exact Or.inr ⟨z.im, ⟨z, hzA, rfl⟩, hmax.symm.trans hgz⟩
  have hvol := calc
    ENNReal.ofReal (q - p) = volume (Icc p q) := (Real.volume_Icc).symm
    _ ≤ volume (((fun x ↦ |x - a.re|) '' (Complex.re '' A)) ∪
          ((fun y ↦ |y - a.im|) '' (Complex.im '' A))) := measure_mono hsub
    _ ≤ volume ((fun x ↦ |x - a.re|) '' (Complex.re '' A)) +
          volume ((fun y ↦ |y - a.im|) '' (Complex.im '' A)) := measure_union_le _ _
    _ ≤ 2 * volume (Complex.re '' A) + 2 * volume (Complex.im '' A) :=
      add_le_add (volume_image_abs_sub_le a.re _) (volume_image_abs_sub_le a.im _)
  have hIfin : volume (Complex.re '' A) ≠ ∞ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hI)
  have hJfin : volume (Complex.im '' A) ≠ ∞ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hJ)
  have htr := ENNReal.toReal_mono (by finiteness) hvol
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hpq),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at htr
  simpa [Measure.real_def] using htr

/-- The complement of an open ball in `ℂ` is connected. -/
theorem isConnected_compl_ball (w₀ : ℂ) (d : ℝ) : IsConnected (ball w₀ d)ᶜ := by
  by_cases hd : d ≤ 0
  · have hemp : ball w₀ d = ∅ := ball_eq_empty.mpr hd
    rw [hemp, compl_empty]
    exact isConnected_univ
  · push Not at hd
    refine IsPathConnected.isConnected ⟨w₀ + (d : ℂ),
      by simp [dist_eq_norm, abs_of_pos hd], fun w hw ↦ ?_⟩
    have hdw : d ≤ ‖w - w₀‖ := by simpa [dist_eq_norm, not_lt] using hw
    have hw_pos : 0 < ‖w - w₀‖ := hd.trans_le hdw
    set R := ‖w - w₀‖
    have hj1 : JoinedIn (ball w₀ d)ᶜ (w₀ + (d : ℂ)) (w₀ + (R : ℂ)) := by
      refine ⟨⟨⟨fun t : unitInterval ↦ w₀ + (((1 - (t : ℝ)) * d + (t : ℝ) * R : ℝ) : ℂ),
          by fun_prop⟩, by simp, by simp⟩, fun t ↦ ?_⟩
      simp only [Path.coe_mk_mk, mem_compl_iff, mem_ball, dist_eq_norm,
        add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, not_lt]
      have hge : d ≤ (1 - (t : ℝ)) * d + (t : ℝ) * R := by nlinarith [t.2.1, t.2.2, hdw]
      exact hge.trans (le_abs_self _)
    have harg : (R : ℂ) * Complex.exp (Complex.arg (w - w₀) * I) = w - w₀ := by
      simp [R]
    have hj2 : JoinedIn (ball w₀ d)ᶜ (w₀ + (R : ℂ)) w := by
      refine ⟨⟨⟨fun t : unitInterval ↦
            w₀ + (R : ℂ) * Complex.exp (((t : ℝ) * Complex.arg (w - w₀) : ℝ) * I),
          by fun_prop⟩, by simp, by simpa using congrArg (w₀ + ·) harg⟩, fun t ↦ ?_⟩
      simp only [Path.coe_mk_mk, mem_compl_iff, mem_ball, dist_eq_norm,
        add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one, not_lt]
      exact hdw
    exact hj1.trans hj2

end SquareOscillation

end Complex
