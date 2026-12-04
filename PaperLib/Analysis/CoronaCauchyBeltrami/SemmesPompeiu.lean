module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesWeight
public import PaperLib.Analysis.Complex.PlanarCauchyPompeiu
public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCorona
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-!
# Semmes Cauchy–Pompeiu Pullback Estimate and Holomorphicity

Building on the global weighted real-axis `L¹` and `L²` TWB bounds in `SemmesWeight`, for any
compact `E ⊆ ρ(ℝ)` and any `F ∈ H^∞(Eᶜ)`, setting `h z := μ z * planarWirtingerDeriv (F ∘ ρ) z`
and `g_tilde z := (F ∘ ρ) z - planarCauchyPompeiu h z`, we prove:
1. `HasCompactSupport h` and `Integrable h volume`;
2. for every `z₀ ∈ (ρ ⁻¹' E)ᶜ`, `z ↦ h z / (z - z₀)` is integrable and
   `‖planarCauchyPompeiu h z₀‖ ≤ C_res * BoundedHolomorphicAlg.supNorm Eᶜ F` with `C_res`
   independent of `F` and `z₀`;
3. `g_tilde` is bounded holomorphic on `(ρ ⁻¹' E)ᶜ` (`IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde`),
   satisfies `BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ g_tilde ≤ (1 + C_res) * supNorm Eᶜ F`,
   and converges to `limitAtInfty F` along `cocompact ℂ`.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace ComplexConjugate
open scoped ENNReal NNReal Topology ContDiff

namespace Complex

open PaperLib.Complex

private lemma planarCauchyPompeiu_eq_cauchyTransform (h : ℂ → ℂ) (z₀ : ℂ) :
    planarCauchyPompeiu h z₀ = TauCeti.cauchyTransform h z₀ := by
  rw [planarCauchyPompeiu_apply, TauCeti.cauchyTransform_apply, neg_mul, smul_eq_mul,
    neg_mul_eq_mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul, div_eq_mul_inv, mul_comm, ← neg_mul, neg_inv, neg_sub]

/-! ### 1. Cauchy Derivative Estimate and Chain Rule for `F ∘ ρ` -/

section CauchyDerivativeAndChainRule

/-- **Cauchy derivative estimate for `F ∈ H^∞(Eᶜ)` composed with `ρ`**: if `E ⊆ ρ(ℝ)` is compact,
then at every `z ∈ ℂ` with `z.im ≠ 0`, `ρ z ∈ Eᶜ` and
`‖deriv F (ρ z)‖ ≤ 2 * L * H * BoundedHolomorphicAlg.supNorm Eᶜ F / |z.im|`. -/
theorem norm_deriv_comp_le_of_im_ne_zero {ρ : ℂ ≃ₜ ℂ} {H L : ℝ} (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖)
    {E : Set ℂ} (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F) {z : ℂ} (hz : z.im ≠ 0) :
    ‖deriv F (ρ z)‖ ≤ 2 * L * H * BoundedHolomorphicAlg.supNorm Eᶜ F / |z.im| := by
  have hLH_pos : 0 < L * H := by positivity
  set d : ℝ := (L * H)⁻¹ * |z.im|
  have hd_pos : 0 < d := mul_pos (inv_pos.mpr hLH_pos) (abs_pos.mpr hz)
  have hball_sub : ball (ρ z) d ⊆ Eᶜ := by
    intro w hw hmemE
    obtain ⟨_, ⟨t, _, rfl⟩, rfl⟩ := hE_sub hmemE
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hw
    have hge := inv_mul_abs_im_le_norm_image_sub_ofReal hH hL hqs hbilip z t
    linarith
  have hcl_sub : closedBall (ρ z) (d / 2) ⊆ Eᶜ :=
    (closedBall_subset_ball (by linarith)).trans hball_sub
  have hdiff : DiffContOnCl ℂ F (ball (ρ z) (d / 2)) := by
    refine (hF.differentiableOn.mono ?_).diffContOnCl
    rw [closure_ball (ρ z) (by positivity)]
    exact hcl_sub
  have hbd : ∀ w ∈ sphere (ρ z) (d / 2), ‖F w‖ ≤ BoundedHolomorphicAlg.supNorm Eᶜ F :=
    fun w hw ↦
      BoundedHolomorphicAlg.norm_apply_le_supNorm hF (hcl_sub (sphere_subset_closedBall hw))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hd_pos) hdiff hbd
  calc ‖deriv F (ρ z)‖ ≤ BoundedHolomorphicAlg.supNorm Eᶜ F / (d / 2) := hcauchy
    _ = 2 * L * H * BoundedHolomorphicAlg.supNorm Eᶜ F / |z.im| := by
        simp only [d]
        field_simp [hLH_pos.ne', (abs_pos.mpr hz).ne']

/-- Pointwise chain rule for Wirtinger derivatives of `F ∘ ρ` where `F` is holomorphic at `ρ z`
and `ρ` is ℝ-differentiable at `z`. -/
theorem planarWirtingerDeriv_comp_holomorphic {F ρ : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F (ρ z)) (hρ : DifferentiableAt ℝ ρ z) :
    planarWirtingerDeriv (F ∘ ρ) z = deriv F (ρ z) * planarWirtingerDeriv ρ z ∧
    planarWirtingerDerivBar (F ∘ ρ) z = deriv F (ρ z) * planarWirtingerDerivBar ρ z := by
  have hfd_eval : ∀ v : ℂ, fderiv ℝ (F ∘ ρ) z v = deriv F (ρ z) * fderiv ℝ ρ z v := fun v ↦ by
    have hFr := hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hcomp := hFr.comp z hρ.hasFDerivAt
    rw [hcomp.fderiv]
    simp [mul_comm]
  constructor
  · rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hfd_eval 1, hfd_eval I]
    ring
  · rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
      hfd_eval 1, hfd_eval I]
    ring

/-- Almost-everywhere chain rule and Beltrami factorization for `F ∘ ρ`. -/
theorem ae_planarWirtingerDeriv_comp_beltrami {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {E : Set ℂ} (hE_comp : IsCompact E)
    (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F) :
    ∀ᵐ z : ℂ ∂volume,
      z.im ≠ 0 ∧ ρ z ∈ Eᶜ ∧
      planarWirtingerDeriv (F ∘ ρ) z = deriv F (ρ z) * planarWirtingerDeriv ρ z ∧
      planarWirtingerDerivBar (F ∘ ρ) z = deriv F (ρ z) * planarWirtingerDerivBar ρ z ∧
      μ z * planarWirtingerDeriv (F ∘ ρ) z =
        deriv F (ρ z) * (μ z * planarWirtingerDeriv ρ z) := by
  have hdiff_ae := hρ.isQuasiconformalHomeomorphOn.ae_differentiableAt
  rw [Measure.restrict_univ] at hdiff_ae
  have hopen : IsOpen Eᶜ := hE_comp.isClosed.isOpen_compl
  filter_upwards [ae_im_ne_zero, hdiff_ae] with z hzim hdiffρ
  have hρz : ρ z ∈ Eᶜ := fun hmemE ↦ by
    obtain ⟨_, ⟨t, _, rfl⟩, ht⟩ := hE_sub hmemE
    have hzt : z = (t : ℂ) := (ρ.injective ht).symm
    exact hzim (by simp [hzt])
  have hFat : DifferentiableAt ℂ F (ρ z) :=
    hF.differentiableOn.differentiableAt (hopen.mem_nhds hρz)
  have hch := planarWirtingerDeriv_comp_holomorphic hFat hdiffρ
  refine ⟨hzim, hρz, hch.1, hch.2, ?_⟩
  rw [hch.1]; ring

/-- The Beltrami pullback density `h z := μ z * planarWirtingerDeriv (F ∘ ρ) z` is
compactly supported and globally Lebesgue integrable on `ℂ`. -/
theorem hasCompactSupport_and_integrable_mul_wirtinger_comp
    {k p C_G H L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F) :
    HasCompactSupport (fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) ∧
      Integrable (fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) volume := by
  let h : ℂ → ℂ := fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z
  have hcpt : HasCompactSupport h := hρ.isCompactBeltramiCoeff.hasCompactSupport.mul_right
  have hm_dFρ : Measurable (planarWirtingerDeriv (F ∘ ρ)) := by
    have heq : planarWirtingerDeriv (F ∘ ρ) = fun z ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ (F ∘ ρ) z 1 - I * fderiv ℝ (F ∘ ρ) z I) :=
      funext fun z ↦ planarWirtingerDeriv_eq_fderiv _ z
    rw [heq]
    have hm1 : Measurable (fun z ↦ fderiv ℝ (F ∘ ρ) z 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
        (measurable_fderiv ℝ (F ∘ ρ))
    have hmI : Measurable (fun z ↦ fderiv ℝ (F ∘ ρ) z I) :=
      (ContinuousLinearMap.apply ℝ ℂ I).continuous.measurable.comp
        (measurable_fderiv ℝ (F ∘ ρ))
    exact (hm1.sub (measurable_const.mul hmI)).const_mul (2 : ℂ)⁻¹
  have hmeas : AEStronglyMeasurable h volume :=
    hρ.isCompactBeltramiCoeff.aestronglyMeasurable.mul hm_dFρ.aestronglyMeasurable
  obtain ⟨_, _, _, _, hdiv1, _⟩ := exists_global_weighted_wirtinger_bounds hρ hTWB hG
    (zero_le_one.trans hH) (zero_le_one.trans hL) hqs (fun s t ↦ (hbilip s t).2)
  set M_F : ℝ := BoundedHolomorphicAlg.supNorm Eᶜ F
  have hMF_nn : 0 ≤ M_F := BoundedHolomorphicAlg.supNorm_nonneg Eᶜ F
  have hint : Integrable h volume := by
    refine (hdiv1.const_mul (2 * L * H * M_F)).mono' hmeas ?_
    filter_upwards [ae_planarWirtingerDeriv_comp_beltrami hρ hE_comp hE_sub hF] with z hz
    obtain ⟨hzim, _, _, _, heq⟩ := hz
    simp only [h]
    rw [heq, norm_mul]
    have hd := norm_deriv_comp_le_of_im_ne_zero hH hL hqs (fun s t ↦ (hbilip s t).1)
      hE_sub hF hzim
    calc ‖deriv F (ρ z)‖ * ‖μ z * planarWirtingerDeriv ρ z‖
        ≤ (2 * L * H * M_F / |z.im|) * ‖μ z * planarWirtingerDeriv ρ z‖ :=
            mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ = 2 * L * H * M_F * (‖μ z * planarWirtingerDeriv ρ z‖ / |z.im|) := by ring
  exact ⟨hcpt, hint⟩

end CauchyDerivativeAndChainRule

/-! ### 2. Uniform Cauchy–Pompeiu Kernel Integrability and Residual Norm Bound -/

section UniformCauchyPompeiuBound

/-- Scale-invariant `L^q` norm of `z ↦ ‖z - z₀‖⁻¹` on `ball z₀ r` for `1 < q < 2`. -/
private lemma memLp_and_integral_inv_sub_rpow_ball {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    MemLp (fun z : ℂ ↦ ‖z - z₀‖⁻¹) (ENNReal.ofReal q) (volume.restrict (ball z₀ r)) ∧
      (∫ z in ball z₀ r, ‖z - z₀‖⁻¹ ^ q) ^ (1 / q) =
        (2 * Real.pi / (2 - q)) ^ (1 / q) * r ^ ((2 - q) / q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hs : -(Module.finrank ℝ ℂ : ℝ) < -q := by
    rw [Complex.finrank_real_complex]
    norm_num
    linarith
  have h2mq : 0 < 2 - q := sub_pos.mpr hq2
  have hshift_int : IntegrableOn (fun z : ℂ ↦ ‖z₀ - z‖ ^ (-q)) (ball z₀ r) volume := by
    have h0 := TauCeti.integrableOn_norm_rpow_ball (mu := volume) (E := ℂ) (s := -q) hs (R := r)
    have htr := (measurePreserving_add_left volume z₀).integrableOn_image
      (MeasurableEquiv.addLeft z₀).measurableEmbedding (s := ball (0 : ℂ) r)
      (f := fun z : ℂ ↦ ‖z - z₀‖ ^ (-q))
    have himg : (fun z ↦ z₀ + z) '' ball (0 : ℂ) r = ball z₀ r := by
      ext z; simp [mem_ball, dist_eq_norm]
    have hcomp : (fun z : ℂ ↦ ‖(z₀ + z) - z₀‖ ^ (-q)) = fun z : ℂ ↦ ‖z‖ ^ (-q) := by
      funext z; simp
    rw [himg] at htr
    have h1 : IntegrableOn (fun z : ℂ ↦ ‖z - z₀‖ ^ (-q)) (ball z₀ r) volume :=
      htr.mpr (by simpa [Function.comp_def, hcomp] using h0)
    refine h1.congr_fun (fun z _ ↦ ?_) measurableSet_ball
    rw [norm_sub_rev]
  have hcongr_eq : ∀ z : ℂ, ‖‖z - z₀‖⁻¹‖ ^ q = ‖z₀ - z‖ ^ (-q) := fun z ↦ by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.inv_rpow (norm_nonneg _),
      ← Real.rpow_neg (norm_nonneg _), norm_sub_rev]
  have hmem : MemLp (fun z : ℂ ↦ ‖z - z₀‖⁻¹) (ENNReal.ofReal q) (volume.restrict (ball z₀ r)) := by
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖z - z₀‖⁻¹) (volume.restrict (ball z₀ r)) :=
      ((measurable_id.sub measurable_const).norm.inv).aestronglyMeasurable
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hq_netop : ENNReal.ofReal q ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
    refine (integrable_norm_rpow_iff hmeas hq_ne0 hq_netop).mp ?_
    rw [ENNReal.toReal_ofReal hq_pos.le]
    exact hshift_int.congr_fun (fun z _ ↦ (hcongr_eq z).symm) measurableSet_ball
  have hint_eq : ∫ z in ball z₀ r, ‖z - z₀‖⁻¹ ^ q = 2 * Real.pi * (r ^ (2 - q) / (2 - q)) := by
    have h1 : ∫ z in ball z₀ r, ‖z - z₀‖⁻¹ ^ q = ∫ z in ball z₀ r, ‖z₀ - z‖ ^ (-q) :=
      setIntegral_congr_fun measurableSet_ball fun z _ ↦ by
        rw [Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), norm_sub_rev]
    rw [h1]
    have h2 := TauCeti.integral_norm_sub_rpow_ball (mu := volume) hs hr.le z₀
    have hvol1 : volume.real (ball (0 : ℂ) 1) = Real.pi := by
      rw [measureReal_def, Complex.volume_ball]
      norm_num
    rw [Complex.finrank_real_complex, hvol1] at h2
    simpa [sub_eq_add_neg] using h2
  refine ⟨hmem, ?_⟩
  rw [hint_eq]
  calc (2 * Real.pi * (r ^ (2 - q) / (2 - q))) ^ (1 / q)
      = ((2 * Real.pi / (2 - q)) * r ^ (2 - q)) ^ (1 / q) := by congr 1; ring
    _ = (2 * Real.pi / (2 - q)) ^ (1 / q) * (r ^ (2 - q)) ^ (1 / q) :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _)
    _ = (2 * Real.pi / (2 - q)) ^ (1 / q) * r ^ ((2 - q) / q) := by
        rw [← Real.rpow_mul hr.le]; congr 2; ring

/-- **Uniform pointwise Cauchy–Pompeiu integrability and residual norm bound**: there exists
`C_res ≥ 0` (independent of `F` and `z₀`) such that for every `F ∈ H^∞(Eᶜ)` and every
`z₀ ∈ (ρ ⁻¹' E)ᶜ`, the Cauchy–Pompeiu integrand `z ↦ μ z * ∂_z(F ∘ ρ) z / (z - z₀)` is integrable
and `‖planarCauchyPompeiu (fun z ↦ μ z * ∂_z(F ∘ ρ) z) z₀‖ ≤ C_res * supNorm Eᶜ F`. -/
theorem exists_uniform_cauchyPompeiu_bound {k p C_G H L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ)) :
    ∃ C_res : ℝ, 0 ≤ C_res ∧
      ∀ (F : ℂ → ℂ), IsBoundedHolomorphicOn Eᶜ F →
        ∀ z₀ ∈ (ρ ⁻¹' E)ᶜ,
          Integrable (fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z / (z - z₀)) volume ∧
          ‖planarCauchyPompeiu (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) z₀‖ ≤
            C_res * BoundedHolomorphicAlg.supNorm Eᶜ F := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have hk_nn : 0 ≤ k := hk.nonneg
  have hp : 1 < p := hG.1
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h2p_gt2 : 2 < 2 * p := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  obtain ⟨C_W, hCW_pos, hW1, _, _, _⟩ := exists_global_weighted_wirtinger_bounds hρ hTWB hG
    (zero_le_one.trans hH) (zero_le_one.trans hL) hqs (fun s t ↦ (hbilip s t).2)
  set q : ℝ := 2 * p / (2 * p - 1)
  have hq_gt1 : 1 < q := by
    rw [one_lt_div (by linarith : (0 : ℝ) < 2 * p - 1)]; linarith
  have hq_lt2 : q < 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * p - 1)]; linarith
  have hpq : (2 * p).HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
    simp only [q]; field_simp [(by linarith : 2 * p - 1 ≠ 0)]; ring
  have h2mq_div_q : (2 - q) / q = 1 - 1 / p := by
    simp only [q]; field_simp [(by linarith : 2 * p - 1 ≠ 0)]; ring
  set C_M : ℝ := (1 + k) * (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) *
    Real.sqrt Real.pi * (L * H)
  have hCG_pos : 0 < C_G := hG.2.1
  have h1mk2 : 0 < 1 - k ^ 2 := by nlinarith [hk.lt_one]
  have hCM_nn : 0 ≤ C_M := by positivity
  set C_near : ℝ := (2 * k * L * H) * (2 * (2 : ℝ) ^ (1 / p) * C_M) *
    (2 * Real.pi / (2 - q)) ^ (1 / q)
  set C_far : ℝ := 6 * L * H * C_W
  set C_res : ℝ := Real.pi⁻¹ * (C_near + C_far)
  have hCnear_nn : 0 ≤ C_near := by
    have : 0 < 2 - q := sub_pos.mpr hq_lt2
    positivity
  have hCfar_nn : 0 ≤ C_far := by positivity
  have hCres_nn : 0 ≤ C_res := by positivity
  refine ⟨C_res, hCres_nn, fun F hF z₀ _ ↦ ?_⟩
  let h : ℂ → ℂ := fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z
  set M_F : ℝ := BoundedHolomorphicAlg.supNorm Eᶜ F
  have hMF_nn : 0 ≤ M_F := BoundedHolomorphicAlg.supNorm_nonneg Eᶜ F
  have hm_dFρ : Measurable (planarWirtingerDeriv (F ∘ ρ)) := by
    have heq : planarWirtingerDeriv (F ∘ ρ) = fun z ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ (F ∘ ρ) z 1 - I * fderiv ℝ (F ∘ ρ) z I) :=
      funext fun z ↦ planarWirtingerDeriv_eq_fderiv _ z
    rw [heq]
    have hm1 : Measurable (fun z ↦ fderiv ℝ (F ∘ ρ) z 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
        (measurable_fderiv ℝ (F ∘ ρ))
    have hmI : Measurable (fun z ↦ fderiv ℝ (F ∘ ρ) z I) :=
      (ContinuousLinearMap.apply ℝ ℂ I).continuous.measurable.comp
        (measurable_fderiv ℝ (F ∘ ρ))
    exact (hm1.sub (measurable_const.mul hmI)).const_mul (2 : ℂ)⁻¹
  have hmeas_div : AEStronglyMeasurable (fun z : ℂ ↦ h z / (z - z₀)) volume := by
    have heq : (fun z : ℂ ↦ h z / (z - z₀)) = fun z : ℂ ↦ h z * (z - z₀)⁻¹ :=
      funext fun z ↦ div_eq_mul_inv _ _
    rw [heq]
    exact (hρ.isCompactBeltramiCoeff.aestronglyMeasurable.mul hm_dFρ.aestronglyMeasurable).mul
      ((measurable_id.sub measurable_const).inv).aestronglyMeasurable
  by_cases him0 : z₀.im = 0
  · have hz₀_real : (z₀.re : ℂ) = z₀ := Complex.ext rfl (by simp [him0])
    have hdom_ae : ∀ᵐ z : ℂ ∂volume,
        ‖h z / (z - z₀)‖ ≤
          (2 * L * H * M_F) * (‖μ z * planarWirtingerDeriv ρ z‖ /
            (‖z - (z₀.re : ℂ)‖ * |z.im|)) := by
      filter_upwards [ae_planarWirtingerDeriv_comp_beltrami hρ hE_comp hE_sub hF] with z hz
      obtain ⟨hzim, _, _, _, heq⟩ := hz
      rw [norm_div, hz₀_real]
      simp only [h]
      rw [heq, norm_mul]
      have hd := norm_deriv_comp_le_of_im_ne_zero hH hL hqs (fun s t ↦ (hbilip s t).1) hE_sub hF
        hzim
      calc ‖deriv F (ρ z)‖ * ‖μ z * planarWirtingerDeriv ρ z‖ / ‖z - z₀‖
          ≤ (2 * L * H * M_F / |z.im|) * ‖μ z * planarWirtingerDeriv ρ z‖ / ‖z - z₀‖ := by
            gcongr
        _ = 2 * L * H * M_F * (‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)) := by ring
    have hint : Integrable (fun z : ℂ ↦ h z / (z - z₀)) volume :=
      ((hW1 z₀.re).1.const_mul (2 * L * H * M_F)).mono' hmeas_div hdom_ae
    refine ⟨hint, ?_⟩
    have hnorm_le : ∫ z : ℂ, ‖h z‖ / ‖z - z₀‖ ≤ C_far * M_F := by
      have heq_norm : (fun z : ℂ ↦ ‖h z‖ / ‖z - z₀‖) = fun z : ℂ ↦ ‖h z / (z - z₀)‖ :=
        funext fun z ↦ (norm_div _ _).symm
      rw [heq_norm]
      calc ∫ z : ℂ, ‖h z / (z - z₀)‖
          ≤ ∫ z : ℂ, (2 * L * H * M_F) *
              (‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (z₀.re : ℂ)‖ * |z.im|)) :=
            integral_mono_ae hint.norm ((hW1 z₀.re).1.const_mul _) hdom_ae
        _ = (2 * L * H * M_F) *
              ∫ z : ℂ, ‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (z₀.re : ℂ)‖ * |z.im|) :=
            integral_const_mul _ _
        _ ≤ (2 * L * H * M_F) * C_W :=
            mul_le_mul_of_nonneg_left (hW1 z₀.re).2 (by positivity)
        _ ≤ C_far * M_F := by
            simp only [C_far]; nlinarith [mul_nonneg (by positivity : 0 ≤ L * H * C_W) hMF_nn]
    calc ‖planarCauchyPompeiu h z₀‖
        ≤ Real.pi⁻¹ * ∫ z : ℂ, ‖h z‖ / ‖z - z₀‖ := norm_planarCauchyPompeiu_le h z₀
      _ ≤ Real.pi⁻¹ * (C_far * M_F) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ ≤ C_res * M_F := by
          simp only [C_res]
          have : 0 ≤ Real.pi⁻¹ * C_near * M_F := by positivity
          linarith
  · set y₀ : ℝ := |z₀.im|
    have hy₀ : 0 < y₀ := abs_pos.mpr him0
    set r : ℝ := y₀ / 2
    have hr : 0 < r := half_pos hy₀
    have hr_def : r = y₀ / 2 := rfl
    have hy₀_def : y₀ = |z₀.im| := rfl
    set B : Set ℂ := ball z₀ r
    -- Far piece: outside `B = ball z₀ (|z₀.im| / 2)`.
    have hfar_ae : ∀ᵐ z : ℂ ∂(volume.restrict Bᶜ),
        ‖h z / (z - z₀)‖ ≤
          (6 * L * H * M_F) * (‖μ z * planarWirtingerDeriv ρ z‖ /
            (‖z - (z₀.re : ℂ)‖ * |z.im|)) := by
      filter_upwards
        [ae_restrict_of_ae (ae_planarWirtingerDeriv_comp_beltrami hρ hE_comp hE_sub hF),
         ae_restrict_mem measurableSet_ball.compl] with z hz hnotB
      obtain ⟨hzim, _, _, _, heq⟩ := hz
      rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at hnotB
      have htri : ‖z - (z₀.re : ℂ)‖ ≤ 3 * ‖z - z₀‖ := by
        have hdiff : ‖z₀ - (z₀.re : ℂ)‖ = y₀ := by
          have : z₀ - (z₀.re : ℂ) = (z₀.im : ℂ) * I :=
            Complex.ext (by simp) (by simp)
          rw [this, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        calc ‖z - (z₀.re : ℂ)‖ = ‖(z - z₀) + (z₀ - (z₀.re : ℂ))‖ := by congr 1; ring
          _ ≤ ‖z - z₀‖ + ‖z₀ - (z₀.re : ℂ)‖ := norm_add_le _ _
          _ = ‖z - z₀‖ + y₀ := by rw [hdiff]
          _ ≤ 3 * ‖z - z₀‖ := by linarith [hr_def, hnotB]
      have hinv_le : ‖z - z₀‖⁻¹ ≤ 3 * ‖z - (z₀.re : ℂ)‖⁻¹ := by
        have hz₀_pos : 0 < ‖z - z₀‖ := hr.trans_le hnotB
        have hzr_pos : 0 < ‖z - (z₀.re : ℂ)‖ :=
          (abs_pos.mpr hzim).trans_le (by simpa [sub_im] using Complex.abs_im_le_norm (z - z₀.re))
        rw [inv_le_iff_one_le_mul₀ hz₀_pos]
        have : 1 ≤ 3 * ‖z - z₀‖ / ‖z - (z₀.re : ℂ)‖ := (one_le_div hzr_pos).mpr htri
        calc 1 ≤ 3 * ‖z - z₀‖ / ‖z - (z₀.re : ℂ)‖ := this
          _ = 3 * ‖z - (z₀.re : ℂ)‖⁻¹ * ‖z - z₀‖ := by ring
      rw [norm_div]
      simp only [h]
      rw [heq, norm_mul]
      have hd := norm_deriv_comp_le_of_im_ne_zero hH hL hqs (fun s t ↦ (hbilip s t).1) hE_sub hF
        hzim
      calc ‖deriv F (ρ z)‖ * ‖μ z * planarWirtingerDeriv ρ z‖ / ‖z - z₀‖
          = ‖deriv F (ρ z)‖ * ‖μ z * planarWirtingerDeriv ρ z‖ * ‖z - z₀‖⁻¹ := div_eq_mul_inv _ _
        _ ≤ (2 * L * H * M_F / |z.im|) * ‖μ z * planarWirtingerDeriv ρ z‖ *
              (3 * ‖z - (z₀.re : ℂ)‖⁻¹) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) hinv_le
              (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        _ = 6 * L * H * M_F *
              (‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (z₀.re : ℂ)‖ * |z.im|)) := by
            field_simp; ring
    have hfar_int : IntegrableOn (fun z : ℂ ↦ h z / (z - z₀)) Bᶜ volume :=
      (((hW1 z₀.re).1.integrableOn).const_mul (6 * L * H * M_F)).mono' hmeas_div.restrict hfar_ae
    have hfar_bd : ∫ z in Bᶜ, ‖h z / (z - z₀)‖ ≤ C_far * M_F := by
      have hdom_int := ((hW1 z₀.re).1.const_mul (6 * L * H * M_F))
      calc ∫ z in Bᶜ, ‖h z / (z - z₀)‖
          ≤ ∫ z in Bᶜ, (6 * L * H * M_F) *
              (‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (z₀.re : ℂ)‖ * |z.im|)) :=
            integral_mono_ae hfar_int.norm hdom_int.integrableOn hfar_ae
        _ ≤ ∫ z : ℂ, (6 * L * H * M_F) *
              (‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (z₀.re : ℂ)‖ * |z.im|)) :=
            setIntegral_le_integral hdom_int (Eventually.of_forall fun z ↦
              mul_nonneg (by positivity) (div_nonneg (norm_nonneg _) (by positivity)))
        _ = (6 * L * H * M_F) *
              ∫ z : ℂ, ‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (z₀.re : ℂ)‖ * |z.im|) :=
            integral_const_mul _ _
        _ ≤ (6 * L * H * M_F) * C_W := mul_le_mul_of_nonneg_left (hW1 z₀.re).2 (by positivity)
        _ = C_far * M_F := by simp only [C_far]; ring
    -- Near piece: inside `B = ball z₀ r ⊆ axisSquare z₀ (2 * r)`.
    have hB_sub_sq : B ⊆ axisSquare z₀ (2 * r) := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_axisSquare_iff]
      exact ⟨(Complex.abs_re_le_norm (z - z₀)).trans (by linarith),
        (Complex.abs_im_le_norm (z - z₀)).trans (by linarith)⟩
    have hfd_int_sq : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p))
        (axisSquare z₀ (2 * r)) volume := by
      have hw := integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG
        z₀ (2 * r)
      refine (hw.const_mul ((1 + k) ^ (2 * p))).mono'
        ((measurable_fderiv ℝ (ρ : ℂ → ℂ)).norm.pow_const (2 * p)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq,
        ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hbel hμ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have h1 : ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ≤ (1 + k) * ‖planarWirtingerDeriv ρ z‖ := by
        have ha := norm_fderiv_le_add_wirtinger (ρ : ℂ → ℂ) z
        rw [hbel, norm_mul] at ha
        have : ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ ≤ k * ‖planarWirtingerDeriv ρ z‖ :=
          mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
        linarith
      calc ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)
          ≤ ((1 + k) * ‖planarWirtingerDeriv ρ z‖) ^ (2 * p) :=
            Real.rpow_le_rpow (norm_nonneg _) h1 h2p_pos.le
        _ = (1 + k) ^ (2 * p) * ‖planarWirtingerDeriv ρ z‖ ^ (2 * p) :=
            Real.mul_rpow (by positivity) (norm_nonneg _)
    have hfd_mem : MemLp (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖) (ENNReal.ofReal (2 * p))
        (volume.restrict B) := by
      have hm : AEStronglyMeasurable (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖) (volume.restrict B) :=
        (measurable_fderiv ℝ (ρ : ℂ → ℂ)).norm.aestronglyMeasurable
      refine (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr h2p_pos).ne'
        ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal h2p_pos.le]
      exact (hfd_int_sq.mono_set hB_sub_sq).congr_fun
        (fun z _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]) measurableSet_ball
    obtain ⟨hker_mem, hker_eq⟩ := memLp_and_integral_inv_sub_rpow_ball hq_gt1 hq_lt2 z₀ hr
    have hprod_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖z - z₀‖⁻¹) B volume := by
      have hm : AEStronglyMeasurable (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖z - z₀‖⁻¹)
          (volume.restrict B) :=
        hfd_mem.aestronglyMeasurable.mul hker_mem.aestronglyMeasurable
      refine ⟨hm, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun z : ℂ ↦ ‖‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖z - z₀‖⁻¹‖ₑ) =
          fun z : ℂ ↦ ‖‖fderiv ℝ (ρ : ℂ → ℂ) z‖‖ₑ * ‖‖z - z₀‖⁻¹‖ₑ :=
        funext fun z ↦ by rw [eNorm_mul]
      rw [heq]
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hpq
        hfd_mem.aestronglyMeasurable.eNorm
        hker_mem.aestronglyMeasurable.eNorm
      have hfd_fin : (∫⁻ z in B, ‖‖fderiv ℝ (ρ : ℂ → ℂ) z‖‖ₑ ^ (2 * p)) ^ (1 / (2 * p)) <
          (⊤ : ℝ≥0∞) := by
        have hlt := hfd_mem.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr h2p_pos).ne'
          ENNReal.ofReal_ne_top hfd_mem.aestronglyMeasurable,
          ENNReal.toReal_ofReal h2p_pos.le] at hlt
        exact hlt
      have hker_fin : (∫⁻ z in B, ‖‖z - z₀‖⁻¹‖ₑ ^ q) ^ (1 / q) < (⊤ : ℝ≥0∞) := by
        have hlt := hker_mem.eLpNorm_lt_top
        have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
          ENNReal.ofReal_ne_top hker_mem.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq_pos.le] at hlt
        exact hlt
      exact hholder.trans_lt (ENNReal.mul_lt_top hfd_fin hker_fin)
    have hnear_ae : ∀ᵐ z : ℂ ∂(volume.restrict B),
        ‖h z / (z - z₀)‖ ≤
          (2 * k * L * H * M_F / r) * (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖z - z₀‖⁻¹) := by
      filter_upwards
        [ae_restrict_of_ae (ae_planarWirtingerDeriv_comp_beltrami hρ hE_comp hE_sub hF),
         ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le,
         ae_restrict_mem measurableSet_ball] with z hz hμ hzB
      obtain ⟨hzim, _, _, _, heq⟩ := hz
      rw [mem_ball, dist_eq_norm] at hzB
      have him_ge : r ≤ |z.im| := by
        have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
          simpa [sub_im] using Complex.abs_im_le_norm (z - z₀)
        have h2 := abs_sub_abs_le_abs_sub z₀.im z.im
        rw [abs_sub_comm] at h2
        linarith [hr_def, hy₀_def]
      have hd := norm_deriv_comp_le_of_im_ne_zero hH hL hqs (fun s t ↦ (hbilip s t).1) hE_sub hF
        hzim
      have hd_r : ‖deriv F (ρ z)‖ ≤ 2 * L * H * M_F / r :=
        hd.trans (div_le_div_of_nonneg_left (by positivity) hr him_ge)
      have hdz_le : ‖planarWirtingerDeriv ρ z‖ ≤ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ :=
        norm_planarWirtingerDeriv_le_fderiv (ρ : ℂ → ℂ) z
      rw [norm_div, div_eq_mul_inv]
      simp only [h]
      rw [heq, norm_mul, norm_mul]
      calc ‖deriv F (ρ z)‖ * (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖) * ‖z - z₀‖⁻¹
          ≤ (2 * L * H * M_F / r) * (k * ‖fderiv ℝ (ρ : ℂ → ℂ) z‖) * ‖z - z₀‖⁻¹ := by
            gcongr
        _ = (2 * k * L * H * M_F / r) * (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖z - z₀‖⁻¹) := by ring
    have hnear_int : IntegrableOn (fun z : ℂ ↦ h z / (z - z₀)) B volume :=
      (hprod_int.const_mul (2 * k * L * H * M_F / r)).mono' hmeas_div.restrict hnear_ae
    have hnear_holder : ∫ z in B, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖z - z₀‖⁻¹ ≤
        (2 * (2 : ℝ) ^ (1 / p) * C_M) * (2 * Real.pi / (2 - q)) ^ (1 / q) * r := by
      have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict B) hpq
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
        hfd_mem hker_mem
      have hfd_bd : (∫ z in B, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p)) ≤
          2 * (2 : ℝ) ^ (1 / p) * C_M * r ^ (1 / p) := by
        have hmono : ∫ z in B, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p) ≤
            ∫ z in axisSquare z₀ (2 * r), ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p) :=
          setIntegral_mono_set hfd_int_sq
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hB_sub_sq.eventuallySubset
        have hmorr := rpow_integral_fderiv_axisSquare_le hρ hG
          (zero_le_one.trans hH) (zero_le_one.trans hL) hqs (fun s t ↦ (hbilip s t).2) z₀
          (by positivity : 0 < 2 * r)
        have h2r_eq : 2 * r + |z₀.im| = 4 * r := by simp only [r, y₀]; ring
        have hexp : (2 * r) ^ (1 / p - 1) * (2 * r) = (2 * r) ^ (1 / p) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (2 * r)]
          rw [← Real.rpow_add (by positivity : 0 < 2 * r)]; ring_nf
        calc (∫ z in B, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p))
            ≤ (∫ z in axisSquare z₀ (2 * r), ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^
                (1 / (2 * p)) :=
              Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _) hmono (by positivity)
          _ ≤ C_M * (2 * r) ^ (1 / p - 1) * (2 * r + |z₀.im|) := hmorr
          _ = 2 * C_M * ((2 * r) ^ (1 / p - 1) * (2 * r)) := by rw [h2r_eq]; ring
          _ = 2 * C_M * (2 * r) ^ (1 / p) := by rw [hexp]
          _ = 2 * C_M * ((2 : ℝ) ^ (1 / p) * r ^ (1 / p)) := by
              rw [Real.mul_rpow zero_le_two hr.le]
          _ = 2 * (2 : ℝ) ^ (1 / p) * C_M * r ^ (1 / p) := by ring
      have hr_cancel : r ^ (1 / p) * r ^ ((2 - q) / q) = r := by
        rw [h2mq_div_q, ← Real.rpow_add hr]
        have : 1 / p + (1 - 1 / p) = 1 := by ring
        rw [this, Real.rpow_one]
      calc ∫ z in B, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖z - z₀‖⁻¹
          ≤ (∫ z in B, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ (2 * p)) ^ (1 / (2 * p)) *
              (∫ z in B, ‖z - z₀‖⁻¹ ^ q) ^ (1 / q) := hh
        _ ≤ (2 * (2 : ℝ) ^ (1 / p) * C_M * r ^ (1 / p)) *
              ((2 * Real.pi / (2 - q)) ^ (1 / q) * r ^ ((2 - q) / q)) := by
            rw [hker_eq]
            refine mul_le_mul_of_nonneg_right hfd_bd ?_
            have : 0 < 2 - q := sub_pos.mpr hq_lt2
            positivity
        _ = (2 * (2 : ℝ) ^ (1 / p) * C_M) * (2 * Real.pi / (2 - q)) ^ (1 / q) *
              (r ^ (1 / p) * r ^ ((2 - q) / q)) := by ring
        _ = (2 * (2 : ℝ) ^ (1 / p) * C_M) * (2 * Real.pi / (2 - q)) ^ (1 / q) * r := by
            rw [hr_cancel]
    have hnear_bd : ∫ z in B, ‖h z / (z - z₀)‖ ≤ C_near * M_F := by
      calc ∫ z in B, ‖h z / (z - z₀)‖
          ≤ ∫ z in B, (2 * k * L * H * M_F / r) * (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖z - z₀‖⁻¹) :=
            integral_mono_ae hnear_int.norm (hprod_int.const_mul _) hnear_ae
        _ = (2 * k * L * H * M_F / r) * ∫ z in B, ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ * ‖z - z₀‖⁻¹ :=
            integral_const_mul _ _
        _ ≤ (2 * k * L * H * M_F / r) *
              ((2 * (2 : ℝ) ^ (1 / p) * C_M) * (2 * Real.pi / (2 - q)) ^ (1 / q) * r) :=
            mul_le_mul_of_nonneg_left hnear_holder (by positivity)
        _ = C_near * M_F := by
            simp only [C_near]; field_simp [hr.ne']
    have hint : Integrable (fun z : ℂ ↦ h z / (z - z₀)) volume := by
      rw [← integrableOn_univ, ← union_compl_self B]
      exact hnear_int.union hfar_int
    refine ⟨hint, ?_⟩
    have hsplit_norm : ∫ z : ℂ, ‖h z‖ / ‖z - z₀‖ =
        (∫ z in B, ‖h z / (z - z₀)‖) + ∫ z in Bᶜ, ‖h z / (z - z₀)‖ := by
      have heq_norm : (fun z : ℂ ↦ ‖h z‖ / ‖z - z₀‖) = fun z : ℂ ↦ ‖h z / (z - z₀)‖ :=
        funext fun z ↦ (norm_div _ _).symm
      rw [heq_norm, ← integral_add_compl measurableSet_ball hint.norm]
    calc ‖planarCauchyPompeiu h z₀‖
        ≤ Real.pi⁻¹ * ∫ z : ℂ, ‖h z‖ / ‖z - z₀‖ := norm_planarCauchyPompeiu_le h z₀
      _ = Real.pi⁻¹ * ((∫ z in B, ‖h z / (z - z₀)‖) + ∫ z in Bᶜ, ‖h z / (z - z₀)‖) := by
          rw [hsplit_norm]
      _ ≤ Real.pi⁻¹ * (C_near * M_F + C_far * M_F) :=
          mul_le_mul_of_nonneg_left (add_le_add hnear_bd hfar_bd) (by positivity)
      _ = C_res * M_F := by simp only [C_res]; ring

end UniformCauchyPompeiuBound

/-! ### 3. Holomorphicity, Continuity, and `H^∞` Bound of `g_tilde` -/

section PullbackHolomorphicity

/-- `F ∘ ρ` satisfies the distributional `∂̄` equation `∂̄ (F ∘ ρ) = μ * ∂_z (F ∘ ρ)` on
`Ω = (ρ ⁻¹' E)ᶜ`. -/
theorem hasWeakConjWirtingerDerivOn_comp_beltrami {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {E : Set ℂ} (hE_comp : IsCompact E)
    (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F) :
    TauCeti.HasWeakConjWirtingerDerivOn volume
      ⟨(ρ ⁻¹' E)ᶜ, (ρ.isCompact_preimage.mpr hE_comp).isClosed.isOpen_compl⟩
      (F ∘ ρ) (fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) := by
  let Ω : Opens ℂ := ⟨(ρ ⁻¹' E)ᶜ, (ρ.isCompact_preimage.mpr hE_comp).isClosed.isOpen_compl⟩
  have hwk_ρ : TauCeti.HasWeakFDerivOn volume Ω (ρ : ℂ → ℂ) (fderiv ℝ (ρ : ℂ → ℂ)) :=
    (hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn hρ.isQuasiconformalHomeomorphOn).mono le_top
  have hopen : IsOpen Eᶜ := hE_comp.isClosed.isOpen_compl
  have hF_c1 : ContDiffOn ℝ 1 F Eᶜ :=
    (hF.differentiableOn.contDiffOn (n := 1) hopen).restrict_scalars ℝ
  have hmaps : MapsTo (ρ : ℂ → ℂ) Ω Eᶜ := fun z hz ↦ hz
  have hwk_comp := hwk_ρ.contDiffOn_comp ρ.continuous.continuousOn hopen hF_c1 hmaps
  have hwk_bar := hwk_comp.hasWeakConjWirtingerDerivOn
  refine hwk_bar.congr_ae_deriv ?_
  filter_upwards [ae_restrict_of_ae (ae_planarWirtingerDeriv_comp_beltrami hρ hE_comp hE_sub hF),
    ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq] with z hz hbel
  obtain ⟨_, hρz, _, _, heq⟩ := hz
  have hFat : DifferentiableAt ℂ F (ρ z) :=
    hF.differentiableOn.differentiableAt (hopen.mem_nhds hρz)
  have hFr : ∀ v : ℂ, fderiv ℝ F (ρ z) v = deriv F (ρ z) * v := fun v ↦ by
    have h1 := hFat.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [h1.fderiv]
    simp [mul_comm]
  have hbar_eval :
      ((2 : ℂ)⁻¹ • (((fderiv ℝ F (ρ z)).comp (fderiv ℝ (ρ : ℂ → ℂ) z)) 1 +
        I • ((fderiv ℝ F (ρ z)).comp (fderiv ℝ (ρ : ℂ → ℂ) z)) I)) =
      deriv F (ρ z) * planarWirtingerDerivBar ρ z := by
    simp only [ContinuousLinearMap.comp_apply, smul_eq_mul, hFr, planarWirtingerDerivBar_eq_fderiv]
    ring
  rw [hbar_eval, hbel, heq]

/-- `planarCauchyPompeiu h` is continuous on `(ρ ⁻¹' E)ᶜ`. -/
theorem continuousOn_planarCauchyPompeiu_comp_beltrami {k p C_G H L : ℝ} {μ : ℂ → ℂ}
    {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn Eᶜ F) :
    ContinuousOn (planarCauchyPompeiu (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z))
      (ρ ⁻¹' E)ᶜ := by
  let h : ℂ → ℂ := fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z
  have hh_int : Integrable h volume :=
    (hasCompactSupport_and_integrable_mul_wirtinger_comp hρ hTWB hG hH hL hqs hbilip
      hE_comp hE_sub hF).2
  have hopen_E : IsOpen Eᶜ := hE_comp.isClosed.isOpen_compl
  have hopen_Ω : IsOpen (ρ ⁻¹' E)ᶜ := (ρ.isCompact_preimage.mpr hE_comp).isClosed.isOpen_compl
  have hp : 1 < p := hG.1
  have h2p_pos : 0 < 2 * p := by linarith
  set r_conj : ℝ := 2 * p / (2 * p - 1)
  have hr_pos : 0 < r_conj := div_pos h2p_pos (by linarith)
  have hr_lt2 : r_conj < 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * p - 1)]; linarith
  set P : ℝ≥0∞ := ENNReal.ofReal (2 * p)
  set Q : ℝ≥0∞ := ENNReal.ofReal r_conj
  have hPQ : P.HolderConjugate Q := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos h2p_pos,
      ← ENNReal.ofReal_inv_of_pos hr_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr h2p_pos.le) (inv_nonneg.mpr hr_pos.le)]
    have hsum : (2 * p)⁻¹ + r_conj⁻¹ = 1 := by
      simp only [r_conj]; field_simp [(by linarith : 2 * p - 1 ≠ 0)]; ring
    rw [hsum, ENNReal.ofReal_one]
  have hQ_lt : Q < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr hr_lt2
  have hP_ne_top : P ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen_Ω z₀ hz₀
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε_pos
  have hcl_sub : closedBall z₀ r ⊆ (ρ ⁻¹' E)ᶜ :=
    (closedBall_subset_ball (by simp only [r]; linarith)).trans hε_sub
  let B : Set ℂ := ball z₀ r
  let h₁ : ℂ → ℂ := B.indicator h
  let h₂ : ℂ → ℂ := Bᶜ.indicator h
  have hderiv_cont : ContinuousOn (fun z ↦ deriv F (ρ z)) (closedBall z₀ r) := by
    have hFd : DifferentiableOn ℂ (deriv F) Eᶜ := hF.differentiableOn.deriv hopen_E
    exact hFd.continuousOn.comp ρ.continuous.continuousOn fun z hz ↦ hcl_sub hz
  obtain ⟨M_loc, hM_loc⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hderiv_cont
  have hM_nn : 0 ≤ max M_loc 0 := le_max_right _ _
  have hk_nn : 0 ≤ k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff.nonneg
  have hh1_mem : MemLp h₁ P volume := by
    have hsq_sub : closedBall z₀ r ⊆ axisSquare z₀ (2 * r) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_axisSquare_iff]
      exact ⟨(Complex.abs_re_le_norm (z - z₀)).trans (by linarith),
        (Complex.abs_im_le_norm (z - z₀)).trans (by linarith)⟩
    have hw_int := integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG
      z₀ (2 * r)
    have hmeas1 : AEStronglyMeasurable h₁ volume :=
      hh_int.aestronglyMeasurable.indicator measurableSet_ball
    refine (integrable_norm_rpow_iff hmeas1 (ENNReal.ofReal_pos.mpr h2p_pos).ne'
      hP_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal h2p_pos.le]
    have hind : Integrable ((axisSquare z₀ (2 * r)).indicator
        (fun z ↦ ‖planarWirtingerDeriv ρ z‖ ^ (2 * p))) volume :=
      (integrable_indicator_iff (measurableSet_axisSquare z₀ (2 * r))).mpr hw_int
    refine (hind.const_mul ((max M_loc 0 * k) ^ (2 * p))).mono'
      (hmeas1.norm.aemeasurable.pow_const (2 * p)).aestronglyMeasurable ?_
    filter_upwards [ae_planarWirtingerDeriv_comp_beltrami hρ hE_comp hE_sub hF,
      hρ.isCompactBeltramiCoeff.ae_norm_le] with z hz hμ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hzB : z ∈ B
    · have hzcl : z ∈ closedBall z₀ r := ball_subset_closedBall hzB
      have hzsq : z ∈ axisSquare z₀ (2 * r) := hsq_sub hzcl
      rw [indicator_of_mem hzsq]
      simp only [h₁, indicator_of_mem hzB, h]
      rw [hz.2.2.2.2, norm_mul, norm_mul]
      have hd : ‖deriv F (ρ z)‖ ≤ max M_loc 0 := (hM_loc z hzcl).trans (le_max_left _ _)
      have h1 : ‖deriv F (ρ z)‖ * (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖) ≤
          (max M_loc 0 * k) * ‖planarWirtingerDeriv ρ z‖ := by
        calc ‖deriv F (ρ z)‖ * (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖)
            ≤ max M_loc 0 * (k * ‖planarWirtingerDeriv ρ z‖) := by gcongr
          _ = (max M_loc 0 * k) * ‖planarWirtingerDeriv ρ z‖ := by ring
      calc (‖deriv F (ρ z)‖ * (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖)) ^ (2 * p)
          ≤ ((max M_loc 0 * k) * ‖planarWirtingerDeriv ρ z‖) ^ (2 * p) :=
            Real.rpow_le_rpow (by positivity) h1 h2p_pos.le
        _ = (max M_loc 0 * k) ^ (2 * p) * ‖planarWirtingerDeriv ρ z‖ ^ (2 * p) :=
            Real.mul_rpow (by positivity) (norm_nonneg _)
    · simp only [h₁, indicator_of_notMem hzB, norm_zero, Real.zero_rpow h2p_pos.ne']
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _)
  have hh1_supp : Function.support h₁ ⊆ closedBall z₀ r := fun z hz ↦ by
    by_contra hnot
    exact hz (indicator_of_notMem (fun hm ↦ hnot (ball_subset_closedBall hm)) _)
  have hT1_cont : Continuous (TauCeti.cauchyTransform h₁) :=
    @semmes_cont_cauchyTrans_memLp h₁ z₀ r P Q hPQ hQ_lt hP_ne_top hh1_mem hh1_supp
  have hT2_cont : ContinuousAt (TauCeti.cauchyTransform h₂) z₀ := by
    have heq : TauCeti.cauchyTransform h₂ =
        fun w ↦ (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, (w - z)⁻¹ * h₂ z :=
      funext fun w ↦ by rw [TauCeti.cauchyTransform_apply]; rfl
    rw [heq]
    refine continuousAt_const.mul ?_
    refine continuousAt_of_dominated (bound := fun z ↦ (2 / r) * ‖h z‖) ?_ ?_
      (hh_int.norm.const_mul (2 / r)) ?_
    · exact Eventually.of_forall fun w ↦
        (measurable_const.sub measurable_id).inv.aestronglyMeasurable.mul
          (hh_int.aestronglyMeasurable.indicator measurableSet_ball.compl)
    · filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hr)] with w hw
      refine Eventually.of_forall fun z ↦ ?_
      by_cases hzB : z ∈ B
      · have hnot : z ∉ Bᶜ := not_not.mpr hzB
        simp only [h₂, indicator_of_notMem hnot, mul_zero, norm_zero]
        positivity
      · have hmem : z ∈ Bᶜ := hzB
        rw [show h₂ z = h z from indicator_of_mem hmem h, norm_mul, norm_inv]
        rw [mem_ball, dist_eq_norm] at hw hzB
        push Not at hzB
        have hdist : r / 2 ≤ ‖w - z‖ := by
          have htri : ‖z - z₀‖ ≤ ‖z - w‖ + ‖w - z₀‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (z - w) (w - z₀)
          rw [norm_sub_rev]
          linarith
        have hinv : ‖w - z‖⁻¹ ≤ 2 / r := by
          rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (half_pos hr) hdist)]
          have : 1 ≤ (2 / r) * (r / 2) := by field_simp [hr.ne']; linarith
          exact this.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    · refine Eventually.of_forall fun z ↦ ?_
      by_cases hzB : z ∈ B
      · have hnot : z ∉ Bᶜ := not_not.mpr hzB
        simp only [h₂, indicator_of_notMem hnot, mul_zero]
        exact continuousAt_const
      · have hne : z₀ - z ≠ 0 := by
          intro h0
          have heq_z : z = z₀ := (sub_eq_zero.mp h0).symm
          exact hzB (by rw [heq_z]; exact mem_ball_self hr)
        exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).mul continuousAt_const
  have hsum_eq : ∀ᶠ w in 𝓝 z₀,
      planarCauchyPompeiu h w = TauCeti.cauchyTransform h₁ w + TauCeti.cauchyTransform h₂ w := by
    filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hr)] with w hw
    rw [planarCauchyPompeiu_eq_cauchyTransform]
    have hint1 : Integrable (fun z : ℂ ↦ (w - z)⁻¹ • h₁ z) volume :=
      @TauCeti.integrable_sub_inv_smul_of_memLp ℂ _ _ h₁ z₀ r P Q hPQ hQ_lt hh1_mem hh1_supp w
    have hint2 : Integrable (fun z : ℂ ↦ (w - z)⁻¹ • h₂ z) volume := by
      refine (hh_int.norm.const_mul (2 / r)).mono'
        ((measurable_const.sub measurable_id).inv.aestronglyMeasurable.smul
          (hh_int.aestronglyMeasurable.indicator measurableSet_ball.compl))
        (Eventually.of_forall fun z ↦ ?_)
      by_cases hzB : z ∈ B
      · have hnot : z ∉ Bᶜ := not_not.mpr hzB
        simp only [h₂, indicator_of_notMem hnot, smul_zero, norm_zero]
        positivity
      · have hmem : z ∈ Bᶜ := hzB
        rw [smul_eq_mul, show h₂ z = h z from indicator_of_mem hmem h, norm_mul, norm_inv]
        rw [mem_ball, dist_eq_norm] at hw hzB
        push Not at hzB
        have hdist : r / 2 ≤ ‖w - z‖ := by
          have htri : ‖z - z₀‖ ≤ ‖z - w‖ + ‖w - z₀‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (z - w) (w - z₀)
          rw [norm_sub_rev]; linarith
        have hinv : ‖w - z‖⁻¹ ≤ 2 / r := by
          rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (half_pos hr) hdist)]
          have : 1 ≤ (2 / r) * (r / 2) := by field_simp [hr.ne']; linarith
          exact this.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    have hsplit : ∀ z : ℂ, (w - z)⁻¹ • h z = (w - z)⁻¹ • h₁ z + (w - z)⁻¹ • h₂ z := fun z ↦ by
      by_cases hzB : z ∈ B
      · have hnot : z ∉ Bᶜ := not_not.mpr hzB
        simp [h₁, h₂, indicator_of_mem hzB, indicator_of_notMem hnot]
      · have hmem : z ∈ Bᶜ := hzB
        simp [h₁, h₂, indicator_of_notMem hzB, indicator_of_mem hmem]
    rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply,
      TauCeti.cauchyTransform_apply, ← smul_add, ← integral_add hint1 hint2]
    congr 1
    exact integral_congr_ae (Eventually.of_forall hsplit)
  exact (hT1_cont.continuousAt.add hT2_cont).congr (hsum_eq.mono fun _ h ↦ h.symm)

/-- **Main Semmes Cauchy–Pompeiu pullback theorem**: there exists a uniform constant `C_res ≥ 0`
(independent of `F` and `z₀`) such that for every `F ∈ H^∞(Eᶜ)`, setting
`h z := μ z * planarWirtingerDeriv (F ∘ ρ) z` and
`g_tilde z := (F ∘ ρ) z - planarCauchyPompeiu h z`, we have:
1. `HasCompactSupport h ∧ Integrable h volume`;
2. `IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde`;
3. `BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ g_tilde ≤ (1 + C_res) * supNorm Eᶜ F`;
4. `Tendsto g_tilde (cocompact ℂ) (𝓝 (limitAtInfty F))` and `limitAtInfty g_tilde = limitAtInfty F`;
5. `∀ z₀ ∈ (ρ ⁻¹' E)ᶜ`, `z ↦ h z / (z - z₀)` is integrable and
   `‖planarCauchyPompeiu h z₀‖ ≤ C_res * supNorm Eᶜ F`. -/
theorem exists_semmes_pompeiu_pullback {k p C_G H L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ)) :
    ∃ C_res : ℝ, 0 ≤ C_res ∧
      ∀ (F : ℂ → ℂ), IsBoundedHolomorphicOn Eᶜ F →
        let h : ℂ → ℂ := fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z
        let g_tilde : ℂ → ℂ := fun z ↦ (F ∘ ρ) z - planarCauchyPompeiu h z
        HasCompactSupport h ∧
        Integrable h volume ∧
        IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde ∧
        BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ g_tilde ≤
          (1 + C_res) * BoundedHolomorphicAlg.supNorm Eᶜ F ∧
        Tendsto g_tilde (cocompact ℂ) (𝓝 (limitAtInfty F)) ∧
        limitAtInfty g_tilde = limitAtInfty F ∧
        ∀ z₀ ∈ (ρ ⁻¹' E)ᶜ,
          Integrable (fun z : ℂ ↦ h z / (z - z₀)) volume ∧
          ‖planarCauchyPompeiu h z₀‖ ≤ C_res * BoundedHolomorphicAlg.supNorm Eᶜ F := by
  obtain ⟨C_res, hCres_nn, hbound⟩ := exists_uniform_cauchyPompeiu_bound hρ hTWB hG hH hL hqs
    hbilip hE_comp hE_sub
  refine ⟨C_res, hCres_nn, fun F hF ↦ ?_⟩
  intro h g_tilde
  obtain ⟨hcpt, hint⟩ := hasCompactSupport_and_integrable_mul_wirtinger_comp hρ hTWB hG hH hL hqs
    hbilip hE_comp hE_sub hF
  have hopen_Ω : IsOpen (ρ ⁻¹' E)ᶜ := (ρ.isCompact_preimage.mpr hE_comp).isClosed.isOpen_compl
  let Ω : Opens ℂ := ⟨(ρ ⁻¹' E)ᶜ, hopen_Ω⟩
  have hwk := hasWeakConjWirtingerDerivOn_comp_beltrami hρ hE_comp hE_sub hF
  obtain ⟨v, hv_diff, huv_ae⟩ := hwk.exists_differentiableOn_ae_eq_cauchyTransform_add hint
  have hT_cont : ContinuousOn (planarCauchyPompeiu h) (ρ ⁻¹' E)ᶜ :=
    continuousOn_planarCauchyPompeiu_comp_beltrami hρ hTWB hG hH hL hqs hbilip hE_comp hE_sub hF
  have hFρ_cont : ContinuousOn (F ∘ ρ) (ρ ⁻¹' E)ᶜ :=
    hF.differentiableOn.continuousOn.comp ρ.continuous.continuousOn fun _ hz ↦ hz
  have hg_cont : ContinuousOn g_tilde (ρ ⁻¹' E)ᶜ := hFρ_cont.sub hT_cont
  have hg_ae_v : ∀ᵐ z ∂(volume.restrict (ρ ⁻¹' E)ᶜ), g_tilde z = v z := by
    filter_upwards [huv_ae] with z hz
    simp only [g_tilde, planarCauchyPompeiu_eq_cauchyTransform]
    rw [hz, Pi.add_apply, add_sub_cancel_left]
  have hg_eq_v : ∀ z ∈ (ρ ⁻¹' E)ᶜ, g_tilde z = v z := by
    intro z hz
    by_contra hne
    have hopen_ne : IsOpen {w ∈ (ρ ⁻¹' E)ᶜ | g_tilde w ≠ v w} := by
      have hc : ContinuousOn (fun w ↦ g_tilde w - v w) (ρ ⁻¹' E)ᶜ :=
        hg_cont.sub hv_diff.continuousOn
      have hpre := hc.isOpen_inter_preimage hopen_Ω (isClosed_singleton (x := (0 : ℂ))).isOpen_compl
      convert hpre using 1
      ext w; simp [sub_eq_zero]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_ne z ⟨hz, hne⟩
    have hzero : volume (ball z δ) = 0 := by
      have h1 : volume.restrict (ρ ⁻¹' E)ᶜ {w : ℂ | g_tilde w ≠ v w} = 0 :=
        ae_iff.mp hg_ae_v
      rw [Measure.restrict_apply' hopen_Ω.measurableSet] at h1
      have h2 : ball z δ ⊆ {w : ℂ | g_tilde w ≠ v w} ∩ (ρ ⁻¹' E)ᶜ := fun w hw ↦
        ⟨(hδ_sub hw).2, (hδ_sub hw).1⟩
      exact measure_mono_null h2 h1
    exact (measure_ball_pos volume z hδ_pos).ne' hzero
  have hg_diff : DifferentiableOn ℂ g_tilde (ρ ⁻¹' E)ᶜ := hv_diff.congr hg_eq_v
  set M_F : ℝ := BoundedHolomorphicAlg.supNorm Eᶜ F
  have hMF_nn : 0 ≤ M_F := BoundedHolomorphicAlg.supNorm_nonneg Eᶜ F
  have hg_norm_le : ∀ z ∈ (ρ ⁻¹' E)ᶜ, ‖g_tilde z‖ ≤ (1 + C_res) * M_F := fun z hz ↦ by
    have h1 : ‖F (ρ z)‖ ≤ M_F := BoundedHolomorphicAlg.norm_apply_le_supNorm hF hz
    have h2 : ‖planarCauchyPompeiu h z‖ ≤ C_res * M_F := (hbound F hF z hz).2
    calc ‖g_tilde z‖ = ‖F (ρ z) - planarCauchyPompeiu h z‖ := rfl
      _ ≤ ‖F (ρ z)‖ + ‖planarCauchyPompeiu h z‖ := norm_sub_le _ _
      _ ≤ M_F + C_res * M_F := add_le_add h1 h2
      _ = (1 + C_res) * M_F := by ring
  have hg_hol : IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde :=
    ⟨hg_diff, (1 + C_res) * M_F, by positivity, hg_norm_le⟩
  have hg_sup : BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ g_tilde ≤ (1 + C_res) * M_F :=
    BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le (by positivity) hg_norm_le
  have hg_lim : Tendsto g_tilde (cocompact ℂ) (𝓝 (limitAtInfty F)) := by
    have hF_lim : Tendsto F (cocompact ℂ) (𝓝 (limitAtInfty F)) :=
      tendsto_cocompact_limitAtInfty hE_comp hF
    have hρ_lim : Tendsto (ρ : ℂ → ℂ) (cocompact ℂ) (cocompact ℂ) := by
      refine Filter.hasBasis_cocompact.tendsto_right_iff.mpr fun K hK ↦ ?_
      exact (ρ.isCompact_preimage.mpr hK).compl_mem_cocompact
    have hFρ_lim : Tendsto (F ∘ ρ) (cocompact ℂ) (𝓝 (limitAtInfty F)) := hF_lim.comp hρ_lim
    have hT_lim : Tendsto (planarCauchyPompeiu h) (cocompact ℂ) (𝓝 0) := by
      have heq : planarCauchyPompeiu h = TauCeti.cauchyTransform h :=
        funext (planarCauchyPompeiu_eq_cauchyTransform h)
      rw [heq, ← Metric.cobounded_eq_cocompact]
      exact hcpt.tendsto_cauchyTransform_cobounded hint
    simpa only [sub_zero] using hFρ_lim.sub hT_lim
  have hg_inf : limitAtInfty g_tilde = limitAtInfty F := limitAtInfty_eq_of_tendsto hg_lim
  exact ⟨hcpt, hint, hg_hol, hg_sup, hg_lim, hg_inf, hbound F hF⟩

end PullbackHolomorphicity

end Complex
