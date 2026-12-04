module

public import PaperLib.MeasureTheory.OptimalTransport.WeightedSobolevComparison.Peyre
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Otto–Villani Infinitesimal $W_2$ Linearization and Commuting/Diagonal Gaussian Bures–Wasserstein

Non-asymptotic linear-interpolation upper bound and coupling-Taylor lower bound for infinitesimal
density perturbations `f + ε h`, Otto–Villani first-order and squared `W_2` linearization limits,
and commuting and diagonal multivariate Gaussian Bures–Wasserstein closed forms, joint convexity
of squared `W_2²` on diagonal Gaussian parameters, and non-convexity of unsquared `W_2`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace Matrix MatrixOrder NNReal

namespace MeasureTheory

section PrivateHelpers

variable {α F : Type*} [MeasurableSpace α] {μ ρ : Measure α} {T : Set α}

private lemma rpow_half_two (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

private lemma eLpNorm_two_eq_rpow_lintegral [NormedAddCommGroup F] {f : α → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  simpa [ENNReal.toReal_ofNat] using
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf

private lemma lintegral_withDensity_ofReal_eq {w : α → ℝ} {g : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g (μ.withDensity fun x ↦ ENNReal.ofReal (w x))) :
    ∫⁻ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (w x)) =
      ∫⁻ x, ENNReal.ofReal (w x) * g x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul₀' (ENNReal.measurable_ofReal.comp_aemeasurable hw) hg

private lemma integrableOn_of_probDensity {f : α → ℝ} (hfm : Measurable f)
    (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x)
    (hprob : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))) :
    IntegrableOn f T ρ := ⟨hfm.aestronglyMeasurable, by
  rw [hasFiniteIntegral_iff_eNorm,
    lintegral_congr_ae (hf_nn.mono fun _ hx ↦ by rw [← ofReal_norm, Real.norm_of_nonneg hx])]
  simpa [withDensity_apply _ MeasurableSet.univ] using
    measure_lt_top ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) univ⟩

private lemma integrableOn_of_abs_le_mul {f h : α → ℝ} {M : ℝ} (hfi : IntegrableOn f T ρ)
    (hhm : Measurable h) (hbound : ∀ᵐ x ∂ρ.restrict T, |h x| ≤ M * f x) : IntegrableOn h T ρ :=
  (hfi.const_mul M).mono' hhm.aestronglyMeasurable
    (hbound.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])

private lemma setIntegral_eq_one_of_probDensity {f : α → ℝ} (hfm : Measurable f)
    (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x)
    (hprob : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))) :
    ∫ x in T, f x ∂ρ = 1 :=
  ENNReal.ofReal_eq_one.1 <| (by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      measure_univ (μ := (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) :
    ∫⁻ x in T, ENNReal.ofReal (f x) ∂ρ = 1) ▸
    ofReal_integral_eq_lintegral_ofReal (integrableOn_of_probDensity hfm hf_nn hprob) hf_nn

private lemma integral_withDensity_ofReal_eq {f φ : α → ℝ} (hfm : Measurable f)
    (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x) :
    ∫ x, φ x ∂((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫ x in T, f x * φ x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hf_nn.mono fun _ hx ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hx])

private lemma isProbabilityMeasure_perturb {f h : α → ℝ} {M ε : ℝ} (hεM : |ε| * M < 1)
    (hfm : Measurable f) (hhm : Measurable h) (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x)
    (hprob : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hbound : ∀ᵐ x ∂ρ.restrict T, |h x| ≤ M * f x) (hmean : ∫ x in T, h x ∂ρ = 0) :
    (∀ᵐ x ∂ρ.restrict T, 0 ≤ f x + ε * h x) ∧
      IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x)) := by
  have hnn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x + ε * h x := hf_nn.mp <| hbound.mono fun x hbx hfx ↦ by
    have h1 : |ε * h x| ≤ |ε| * M * f x := by rw [abs_mul]; nlinarith [abs_nonneg ε]
    nlinarith [(abs_le.1 h1).1]
  have hfi := integrableOn_of_probDensity hfm hf_nn hprob
  have hhi := integrableOn_of_abs_le_mul hfi hhm hbound
  refine ⟨hnn, ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hfi.fun_add (hhi.const_mul ε)) hnn,
    integral_add hfi (hhi.const_mul ε), integral_const_mul,
    setIntegral_eq_one_of_probDensity hfm hf_nn hprob, hmean, mul_zero, add_zero,
    ENNReal.ofReal_one]

end PrivateHelpers

/-! ### Section 4: Otto–Villani infinitesimal $W_2$ linearization -/

section OttoVillaniLinearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Non-asymptotic upper bound for infinitesimal perturbations.** If `f` is a probability
density on `T`, `|h| ≤ M f` a.e. on `T`, `∫_T h dρ = 0`, and `|ε| M < 1`, then
`W_2(μ_f, μ_{f + ε h})² ≤ (ε² / (1 - |ε| M)) * ‖h‖_{\dot{H}^{-1}(T, f)}²`. -/
theorem wassersteinEDist_two_perturb_rpow_two_le
    {ρ : Measure E} {T : Set E} (hT : MeasurableSet T) {f h : E → ℝ} {M ε : ℝ}
    (hεM : |ε| * M < 1) (hfm : Measurable f) (hhm : Measurable h)
    (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x)
    (hprob_f : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hbound : ∀ᵐ x ∂ρ.restrict T, |h x| ≤ M * f x) (hmean : ∫ x in T, h x ∂ρ = 0) :
    TauCeti.wassersteinEDist 2
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (ε ^ 2 / (1 - |ε| * M)) *
        weightedHomogeneousSobolevDualENorm ρ T f h ^ (2 : ℝ) := by
  by_cases hε0 : ε = 0
  · subst hε0; simp
  by_cases htop : weightedHomogeneousSobolevDualENorm ρ T f h = ∞
  · rw [htop, ENNReal.top_rpow_of_pos zero_lt_two,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos (sq_pos_of_ne_zero hε0) (sub_pos.2 hεM))).ne']
    exact le_top
  obtain ⟨hpert_nn, hprob_pert⟩ :=
    isProbabilityMeasure_perturb hεM hfm hhm hf_nn hprob_f hbound hmean
  obtain ⟨G, hGm, hGmem, hGnorm, hGdiv⟩ :=
    exists_memLp_inner_gradient_eq_integral_of_weightedSobolevENorm_ne_top hfm.aemeasurable
      (integrableOn_of_abs_le_mul (integrableOn_of_probDensity hfm hf_nn hprob_f) hhm hbound)
      inferInstance htop
  set T' : Set E := T ∩ {x | 0 < f x}
  have hT' : MeasurableSet T' := hT.inter (measurableSet_lt measurable_const hfm)
  have hsub_le : ρ.restrict T' ≤ ρ.restrict T := Measure.restrict_mono inter_subset_left le_rfl
  have hwd_eq (k : E → ℝ) (hk0 : ∀ᵐ x ∂ρ.restrict T, f x = 0 → k x = 0) :
      (ρ.restrict T).withDensity (fun x ↦ ENNReal.ofReal (k x)) =
        (ρ.restrict T').withDensity (fun x ↦ ENNReal.ofReal (k x)) := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
      Measure.restrict_restrict hs, ← lintegral_indicator (hs.inter hT),
      ← lintegral_indicator (hs.inter hT')]
    refine lintegral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hT).1 hf_nn, (ae_restrict_iff' hT).1 hk0] with x hfx hk
    by_cases hx : x ∈ s ∩ T
    · rcases (hfx hx.2).eq_or_lt with h0 | hpos
      · have hnot : x ∉ s ∩ T' := fun hm ↦ lt_irrefl (0 : ℝ) (h0.symm ▸ hm.2.2)
        rw [indicator_of_mem hx, indicator_of_notMem hnot, hk hx.2 h0.symm, ENNReal.ofReal_zero]
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ s ∩ T' from ⟨hx.1, hx.2, hpos⟩)]
    · have hnot : x ∉ s ∩ T' := fun hm ↦ hx ⟨hm.1, hm.2.1⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hnot]
  have hμf_eq := hwd_eq f (ae_of_all _ fun _ h ↦ h)
  have hμp_eq := hwd_eq (fun x ↦ f x + ε * h x) (hbound.mono fun _ hbx h0 ↦ by
    have hh0 : h _ = 0 := abs_nonpos_iff.1 (by simpa [h0] using hbx); simp [h0, hh0])
  rw [hμf_eq] at hprob_f ⊢; rw [hμp_eq] at hprob_pert ⊢
  let F : E → E := fun x ↦ (ε * f x) • G x
  have hdiv_F (ψ : E → ℝ) (hψ : IsSmoothBoundedTest ψ) :
      ∫ x in T', ⟪F x, ∇ ψ x⟫_ℝ ∂ρ = ∫ x in T', ((f x + ε * h x) - f x) * ψ x ∂ρ := by
    have h1 : ∫ x in T', ⟪F x, ∇ ψ x⟫_ℝ ∂ρ =
        ε * ∫ x, ⟪G x, ∇ ψ x⟫_ℝ ∂((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) := by
      rw [hμf_eq, integral_withDensity_ofReal_eq hfm (ae_mono hsub_le hf_nn), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        simp only [F, inner_smul_left, conj_trivial]; ring)
    have h2 : ∫ x in T', ((f x + ε * h x) - f x) * ψ x ∂ρ = ε * ∫ x in T, h x * ψ x ∂ρ := by
      rw [← integral_const_mul, ← integral_indicator hT', ← integral_indicator hT]
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' hT).1 hf_nn, (ae_restrict_iff' hT).1 hbound] with x hfx hbx
      by_cases hxT : x ∈ T
      · rcases (hfx hxT).eq_or_lt with h0 | hpos
        · have hh0 : h x = 0 := abs_nonpos_iff.1 (by simpa [← h0] using hbx hxT)
          have hnot : x ∉ T' := fun hm ↦ lt_irrefl (0 : ℝ) (h0.symm ▸ hm.2)
          rw [indicator_of_notMem hnot, indicator_of_mem hxT, hh0, zero_mul, mul_zero]
        · rw [indicator_of_mem (show x ∈ T' from ⟨hxT, hpos⟩), indicator_of_mem hxT]; ring
      · have hnot : x ∉ T' := fun hm ↦ hxT hm.1
        rw [indicator_of_notMem hnot, indicator_of_notMem hxT]
    rw [h1, h2, hGdiv ψ hψ]
  have hden_ge (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ∀ᵐ x ∂ρ.restrict T',
      (1 - |ε| * M) * f x ≤ (1 - t) * f x + t * (f x + ε * h x) := by
    filter_upwards [ae_restrict_mem hT', ae_mono hsub_le hbound] with x _ hbx
    have h1 : |t * ε * h x| ≤ |ε| * M * f x := by
      rw [abs_mul, abs_mul, abs_of_pos ht.1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg ε)) hbx (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    nlinarith [(abs_le.1 h1).1]
  have h1M : 0 < 1 - |ε| * M := sub_pos.2 hεM
  refine (wassersteinEDist_two_rpow_two_le_lintegral_linear_interpolation hT' hfm
    (hfm.add (measurable_const.mul hhm)) (ae_mono hsub_le hf_nn) (ae_mono hsub_le hpert_nn)
    hprob_f hprob_pert (fun t ht ↦ (ae_restrict_mem hT').mp ((hden_ge t ht).mono fun _ hge hxT' ↦
      lt_of_lt_of_le (mul_pos h1M hxT'.2) hge)) ((measurable_const.mul hfm).smul hGm)
    hdiv_F).trans ?_
  calc ∫⁻ t in Ioo (0 : ℝ) 1,
          ∫⁻ x in T', ‖F x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal ((1 - t) * f x + t * (f x + ε * h x)) ∂ρ
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ε ^ 2 / (1 - |ε| * M)) *
            ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) ∂((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        rw [lintegral_withDensity_ofReal_eq hfm.aemeasurable (hGm.eNorm.pow_const 2).aemeasurable,
          ← lintegral_const_mul' (ENNReal.ofReal (ε ^ 2 / (1 - |ε| * M))) _ ENNReal.ofReal_ne_top]
        refine le_trans (lintegral_mono_ae ?_) (lintegral_mono' hsub_le le_rfl)
        filter_upwards [ae_restrict_mem hT', hden_ge t ht] with x hxT' hge
        have hd_pos : 0 < (1 - t) * f x + t * (f x + ε * h x) :=
          lt_of_lt_of_le (mul_pos h1M hxT'.2) hge
        have hcoeff : ε ^ 2 * f x ^ 2 / ((1 - t) * f x + t * (f x + ε * h x)) ≤
            ε ^ 2 / (1 - |ε| * M) * f x := by
          rw [div_le_iff₀ hd_pos,
            show ε ^ 2 * f x ^ 2 = ε ^ 2 / (1 - |ε| * M) * f x * ((1 - |ε| * M) * f x) by
              have := h1M.ne'; field_simp]
          exact mul_le_mul_of_nonneg_left hge
            (mul_nonneg (div_nonneg (sq_nonneg ε) h1M.le) hxT'.2.le)
        rw [show ‖F x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal ((1 - t) * f x + t * (f x + ε * h x)) =
            ENNReal.ofReal (ε ^ 2 * f x ^ 2 / ((1 - t) * f x + t * (f x + ε * h x))) *
              ‖G x‖ₑ ^ (2 : ℝ) by
          change ‖(ε * f x) • G x‖ₑ ^ (2 : ℝ) / _ = _
          rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ofReal_norm,
            ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
            mul_pow, ENNReal.ofReal_div_of_pos hd_pos, div_eq_mul_inv, div_eq_mul_inv]; ring,
          ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg ε) h1M.le)]; gcongr
    _ = ENNReal.ofReal (ε ^ 2 / (1 - |ε| * M)) *
          weightedHomogeneousSobolevDualENorm ρ T f h ^ (2 : ℝ) := by
        simp only [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
        rw [← hGnorm, eLpNorm_two_eq_rpow_lintegral hGmem.aestronglyMeasurable, rpow_half_two]

end OttoVillaniLinearization

section OttoVillaniLower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PolishSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Coupling-Taylor lower bound for infinitesimal perturbations.** For any smooth bounded test
function `ψ` with `L`-Lipschitz derivative,
`|ε| * |∫_T h ψ dρ| ≤ (∫_T ‖∇ ψ‖² f dρ)^{1/2} * W_2 + (L / 2) * W_2²`. -/
theorem abs_mul_integral_le_of_wassersteinEDist_two_perturb
    {ρ : Measure E} {T : Set E} {f h ψ : E → ℝ} {M ε : ℝ} {L : ℝ≥0}
    (hεM : |ε| * M < 1) (hfm : Measurable f) (hhm : Measurable h)
    (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x)
    (hprob_f : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hbound : ∀ᵐ x ∂ρ.restrict T, |h x| ≤ M * f x) (hmean : ∫ x in T, h x ∂ρ = 0)
    (hψ : IsSmoothBoundedTest ψ) (hL : LipschitzWith L (fderiv ℝ ψ))
    (hWfin : TauCeti.wassersteinEDist 2
      ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
      ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x)) ≠ ∞) :
    |ε| * |∫ x in T, h x * ψ x ∂ρ| ≤
      Real.sqrt (weightedDirichletEnergy ρ T f ψ).toReal *
        (TauCeti.wassersteinEDist 2
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x))).toReal +
        (L : ℝ) / 2 *
          (TauCeti.wassersteinEDist 2
            ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
            ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x))).toReal ^ 2 := by
  set μf : Measure E := (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)
  set μp : Measure E := (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x)
  set W : ℝ := (TauCeti.wassersteinEDist 2 μf μp).toReal
  obtain ⟨hpert_nn, _⟩ := isProbabilityMeasure_perturb hεM hfm hhm hf_nn hprob_f hbound hmean
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist two_ne_zero
    ENNReal.ofNat_ne_top μf μp ⟨μf.prod μp, TauCeti.isCoupling_prod μf μp⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨Mψ, hMψ⟩ := hψ.2.1; obtain ⟨M₁ψ, hM₁ψ⟩ := hψ.2.2.1
  have hfi := integrableOn_of_probDensity hfm hf_nn hprob_f
  have hhi := integrableOn_of_abs_le_mul hfi hhm hbound
  have hdiff_eq : ε * ∫ x in T, h x * ψ x ∂ρ = ∫ z : E × E, (ψ z.2 - ψ z.1) ∂π := by
    have hi2 : Integrable (fun z : E × E ↦ ψ z.2) π :=
      Integrable.of_bound (hψ.1.continuous.comp continuous_snd).aestronglyMeasurable Mψ
        (ae_of_all _ fun _ ↦ hMψ _)
    have hi1 : Integrable (fun z : E × E ↦ ψ z.1) π :=
      Integrable.of_bound (hψ.1.continuous.comp continuous_fst).aestronglyMeasurable Mψ
        (ae_of_all _ fun _ ↦ hMψ _)
    rw [integral_sub hi2 hi1,
      show ∫ z : E × E, ψ z.2 ∂π = ∫ y, ψ y ∂μp by
        rw [← hπ.snd_eq, Measure.snd,
          integral_map measurable_snd.aemeasurable hψ.1.continuous.aestronglyMeasurable],
      show ∫ z : E × E, ψ z.1 ∂π = ∫ x, ψ x ∂μf by
        rw [← hπ.fst_eq, Measure.fst,
          integral_map measurable_fst.aemeasurable hψ.1.continuous.aestronglyMeasurable],
      integral_withDensity_ofReal_eq (hfm.fun_add (measurable_const.fun_mul hhm)) hpert_nn,
      integral_withDensity_ofReal_eq hfm hf_nn,
      ← integral_sub (IsSmoothBoundedTest.integrableOn_mul (hfi.fun_add (hhi.const_mul ε)) hψ)
        (IsSmoothBoundedTest.integrableOn_mul hfi hψ), ← integral_const_mul]
    congr 1; ext x; ring
  have hlint_d : ∫⁻ z : E × E, ‖z.2 - z.1‖ₑ ^ (2 : ℝ) ∂π =
      TauCeti.wassersteinEDist 2 μf μp ^ (2 : ℝ) := by
    have h1 : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π =
        (∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ) ∂π) ^ (1 / 2 : ℝ) := by
      simpa [ENNReal.toReal_ofNat] using
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (measurable_edist (α := E)).aestronglyMeasurable
    rw [← hπ_eq, h1, rpow_half_two]
    exact lintegral_congr fun z ↦ by rw [eDist_eq_eNorm_sub, ← eNorm_neg (z.1 - z.2), neg_sub]
  have hint_d : Integrable (fun z : E × E ↦ ‖z.2 - z.1‖ ^ 2) π := ⟨by fun_prop, by
    rw [hasFiniteIntegral_iff_eNorm, show ∫⁻ z : E × E, ‖‖z.2 - z.1‖ ^ 2‖ₑ ∂π =
        TauCeti.wassersteinEDist 2 μf μp ^ (2 : ℝ) by
      rw [← hlint_d]; exact lintegral_congr fun _ ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ENNReal.rpow_two]]
    exact (ENNReal.rpow_ne_top_of_nonneg zero_le_two hWfin).lt_top⟩
  have hdist_sq : ∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π = W ^ 2 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_d (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [show ∫⁻ z : E × E, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π =
        TauCeti.wassersteinEDist 2 μf μp ^ (2 : ℝ) by
      rw [← hlint_d]; exact lintegral_congr fun _ ↦ by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]] at h1
    have h3 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ← ENNReal.toReal_rpow,
      Real.rpow_two] at h3
  have hE_eq : ∫ z : E × E, ‖fderiv ℝ ψ z.1‖ ^ 2 ∂π = (weightedDirichletEnergy ρ T f ψ).toReal := by
    have hcont : Continuous fun x ↦ ‖fderiv ℝ ψ x‖ ^ 2 :=
      ((hψ.1.continuous_fderiv (by norm_num)).norm).pow 2
    rw [show ∫ z : E × E, ‖fderiv ℝ ψ z.1‖ ^ 2 ∂π = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂μf by
      rw [← hπ.fst_eq, Measure.fst,
        integral_map measurable_fst.aemeasurable hcont.aestronglyMeasurable]]
    have h1 := ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound (μ := μf) hcont.aestronglyMeasurable (M₁ψ ^ 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM₁ψ x) 2))
      (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [show ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ ψ x‖ ^ 2) ∂μf = weightedDirichletEnergy ρ T f ψ by
      rw [weightedDirichletEnergy_def, lintegral_withDensity_ofReal_eq hfm.aemeasurable
        (show AEMeasurable (fun x ↦ ENNReal.ofReal (‖fderiv ℝ ψ x‖ ^ 2)) _ from
          (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable)]
      exact lintegral_congr fun _ ↦ by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]] at h1
    have h3 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at h3
  have hmem_d : MemLp (fun z : E × E ↦ ‖z.2 - z.1‖) 2 π :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (by simpa using hint_d)
  have hmem_g : MemLp (fun z : E × E ↦ ‖fderiv ℝ ψ z.1‖) 2 π :=
    MemLp.of_bound
      (((hψ.1.continuous_fderiv (by norm_num)).comp continuous_fst).norm).aestronglyMeasurable M₁ψ
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hM₁ψ z.1)
  have hcs : ∫ z : E × E, ‖fderiv ℝ ψ z.1‖ * ‖z.2 - z.1‖ ∂π ≤
      Real.sqrt (weightedDirichletEnergy ρ T f ψ).toReal * W := by
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ ↦ norm_nonneg _)
      (by simpa [ENNReal.ofReal_ofNat] using hmem_g) (by simpa [ENNReal.ofReal_ofNat] using hmem_d)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h1
    rwa [hE_eq, hdist_sq, Real.sqrt_sq ENNReal.toReal_nonneg] at h1
  rw [← abs_mul, hdiff_eq, ← Real.norm_eq_abs]
  have hint_prod : Integrable (fun z : E × E ↦ ‖fderiv ℝ ψ z.1‖ * ‖z.2 - z.1‖) π :=
    hmem_g.integrable_mul hmem_d
  calc ‖∫ z : E × E, (ψ z.2 - ψ z.1) ∂π‖
      ≤ ∫ z : E × E, ‖ψ z.2 - ψ z.1‖ ∂π := norm_integral_le_integral_norm _
    _ ≤ ∫ z : E × E, (‖fderiv ℝ ψ z.1‖ * ‖z.2 - z.1‖ + (L : ℝ) / 2 * ‖z.2 - z.1‖ ^ 2) ∂π := by
        refine integral_mono
          (Integrable.of_bound
            ((hψ.1.continuous.comp continuous_snd).sub
              (hψ.1.continuous.comp continuous_fst)).norm.aestronglyMeasurable (Mψ + Mψ)
            (ae_of_all _ fun _ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact (norm_sub_le _ _).trans (add_le_add (hMψ _) (hMψ _))))
          (hint_prod.fun_add (hint_d.const_mul _)) fun z ↦ ?_
        have htay := IsSmoothBoundedTest.abs_sub_sub_fderiv_le hψ.1 hL z.1 z.2
        have htri : |ψ z.2 - ψ z.1| ≤ |fderiv ℝ ψ z.1 (z.2 - z.1)| +
            |ψ z.2 - ψ z.1 - fderiv ℝ ψ z.1 (z.2 - z.1)| := by
          simpa using abs_add_le (fderiv ℝ ψ z.1 (z.2 - z.1))
            (ψ z.2 - ψ z.1 - fderiv ℝ ψ z.1 (z.2 - z.1))
        have hop : |fderiv ℝ ψ z.1 (z.2 - z.1)| ≤ ‖fderiv ℝ ψ z.1‖ * ‖z.2 - z.1‖ := by
          simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ ψ z.1) (z.2 - z.1)
        rw [Real.norm_eq_abs]; linarith
    _ = (∫ z : E × E, ‖fderiv ℝ ψ z.1‖ * ‖z.2 - z.1‖ ∂π) +
          (L : ℝ) / 2 * ∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π := by
        rw [integral_add hint_prod (hint_d.const_mul _), integral_const_mul]
    _ ≤ Real.sqrt (weightedDirichletEnergy ρ T f ψ).toReal * W + (L : ℝ) / 2 * W ^ 2 := by
        rw [hdist_sq]; linarith

end OttoVillaniLower

section OttoVillaniLinearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Otto–Villani infinitesimal $W_2$ linearization (linear rate).** For a probability density `f`
on `T` and a zero-mean perturbation `h` with `|h| ≤ M f` a.e. on `T` and finite
`‖h‖_{\dot{H}^{-1}(T, f)}`, `W_2(μ_f, μ_{f + ε h}) / |ε| → ‖h‖_{\dot{H}^{-1}(T, f)}` as `ε → 0`. -/
theorem tendsto_wassersteinEDist_two_div_abs_weightedSobolevNorm
    {ρ : Measure E} {T : Set E} (hT : MeasurableSet T) {f h : E → ℝ} {M : ℝ}
    (hfm : Measurable f) (hhm : Measurable h) (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x)
    (hprob_f : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hbound : ∀ᵐ x ∂ρ.restrict T, |h x| ≤ M * f x) (hmean : ∫ x in T, h x ∂ρ = 0)
    (hfin : weightedHomogeneousSobolevDualENorm ρ T f h ≠ ∞) :
    Tendsto (fun ε : ℝ ↦
      (TauCeti.wassersteinEDist 2
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x))).toReal / |ε|)
      (𝓝[≠] 0) (𝓝 (weightedHomogeneousSobolevDualNorm ρ T f h)) := by
  set C : ℝ := weightedHomogeneousSobolevDualNorm ρ T f h
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hupper (ε : ℝ) (hε0 : ε ≠ 0) (hεM : |ε| * M < 1) :
      (TauCeti.wassersteinEDist 2
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x))).toReal / |ε| ≤
        Real.sqrt (1 - |ε| * M)⁻¹ * C := by
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg zero_le_two hfin))
      (wassersteinEDist_two_perturb_rpow_two_le hT hεM hfm hhm hf_nn hprob_f hbound hmean)
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.rpow_two,
      Real.rpow_two, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg ε) (sub_nonneg.2 hεM.le))]
      at hreal
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hC_nn)
    rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (inv_nonneg.2 (sub_pos.2 hεM).le),
      div_le_iff₀ (sq_pos_of_ne_zero hε0)]
    exact hreal.trans_eq (by dsimp only [C]; rw [weightedHomogeneousSobolevDualNorm_def]; ring)
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hev_up : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Real.sqrt (1 - |ε| * M)⁻¹ * C < C + δ :=
    (show Tendsto (fun ε : ℝ ↦ Real.sqrt (1 - |ε| * M)⁻¹ * C) (𝓝[≠] 0) (𝓝 C) by
      have h2 : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (1 - |ε| * M)⁻¹ * C) 0 :=
        (Real.continuous_sqrt.continuousAt.comp
          ((continuous_const.fun_sub (continuous_abs.fun_mul continuous_const)).continuousAt.inv₀
            (by norm_num))).fun_mul continuousAt_const
      simpa using h2.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  have hev_small : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| * M < 1 / 2 :=
    (show Tendsto (fun ε : ℝ ↦ |ε| * M) (𝓝[≠] 0) (𝓝 0) by
      simpa using ((continuous_abs.fun_mul continuous_const).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by norm_num))
  rcases hC_nn.eq_or_lt with hC0 | hCpos
  · filter_upwards [self_mem_nhdsWithin, hev_small] with ε hε0 hεM
    have hle := hupper ε hε0 (by linarith)
    rw [← hC0, mul_zero] at hle
    rw [Real.dist_eq, ← hC0, sub_zero,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (abs_nonneg ε))]
    linarith
  · have hlt_sup : ENNReal.ofReal (max 0 (C - δ / 2)) <
        weightedHomogeneousSobolevDualENorm ρ T f h := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hCpos).2 (max_lt hCpos (by linarith))
    obtain ⟨ψ, hψ, hEψ, hψ_gt⟩ : ∃ ψ, IsSmoothBoundedTest ψ ∧
        weightedDirichletEnergy ρ T f ψ ≤ 1 ∧
        ENNReal.ofReal (max 0 (C - δ / 2)) < ‖∫ x in T, h x * ψ x ∂ρ‖ₑ := by
      rw [weightedHomogeneousSobolevDualENorm_def] at hlt_sup
      obtain ⟨ψ, h1⟩ := lt_iSup_iff.1 hlt_sup; obtain ⟨hψ, h2⟩ := lt_iSup_iff.1 h1
      obtain ⟨hEψ, h3⟩ := lt_iSup_iff.1 h2; exact ⟨ψ, hψ, hEψ, h3⟩
    obtain ⟨L, hL⟩ := hψ.2.2.2
    have hE_le1 : Real.sqrt (weightedDirichletEnergy ρ T f ψ).toReal ≤ 1 :=
      (Real.sqrt_le_sqrt (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hEψ)).trans_eq
        Real.sqrt_one
    have hψ_real : C - δ / 2 < |∫ x in T, h x * ψ x ∂ρ| := by
      rw [← ofReal_norm, Real.norm_eq_abs] at hψ_gt
      exact (le_max_right 0 (C - δ / 2)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.1 (pos_of_gt hψ_gt))).1 hψ_gt)
    have hev_err : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (L : ℝ) / 2 * |ε| * (2 * C ^ 2) < δ / 2 :=
      (show Tendsto (fun ε : ℝ ↦ (L : ℝ) / 2 * |ε| * (2 * C ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) by
        simpa using (((continuous_const.fun_mul continuous_abs).fun_mul continuous_const)
          |>.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hev_up, hev_small, hev_err] with ε hε0 hup hεM herr
    have hεM1 : |ε| * M < 1 := by linarith
    have hW_le := hupper ε hε0 hεM1
    have hWfin : TauCeti.wassersteinEDist 2
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x)) ≠ ∞ := fun htop ↦ by
      have hsq := wassersteinEDist_two_perturb_rpow_two_le hT hεM1 hfm hhm hf_nn hprob_f
        hbound hmean
      rw [htop, ENNReal.top_rpow_of_pos zero_lt_two] at hsq
      exact absurd (top_unique hsq)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hfin))
    have hlow := abs_mul_integral_le_of_wassersteinEDist_two_perturb hεM1 hfm hhm hf_nn hprob_f
      hbound hmean hψ hL hWfin
    set W : ℝ := (TauCeti.wassersteinEDist 2
      ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
      ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x))).toReal
    set q : ℝ := W / |ε|
    have hε_pos : 0 < |ε| := abs_pos.2 hε0
    have hq_nn : 0 ≤ q := div_nonneg ENNReal.toReal_nonneg hε_pos.le
    have hq_sq_le : q ^ 2 ≤ 2 * C ^ 2 := by
      have hinv : (1 - |ε| * M)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc q ^ 2 ≤ (Real.sqrt (1 - |ε| * M)⁻¹ * C) ^ 2 := pow_le_pow_left₀ hq_nn hW_le 2
        _ = (1 - |ε| * M)⁻¹ * C ^ 2 := by rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 (by linarith))]
        _ ≤ 2 * C ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg C)
    have hdiv_low : |∫ x in T, h x * ψ x ∂ρ| ≤ q + (L : ℝ) / 2 * |ε| * q ^ 2 := by
      rw [(div_mul_cancel₀ W hε_pos.ne').symm] at hlow
      have h1 : |ε| * |∫ x in T, h x * ψ x ∂ρ| ≤
          |ε| * (Real.sqrt (weightedDirichletEnergy ρ T f ψ).toReal * q +
            (L : ℝ) / 2 * |ε| * q ^ 2) := hlow.trans_eq (by ring)
      nlinarith [le_of_mul_le_mul_left h1 hε_pos, hE_le1, hq_nn]
    have herr_q : (L : ℝ) / 2 * |ε| * q ^ 2 ≤ (L : ℝ) / 2 * |ε| * (2 * C ^ 2) := by gcongr
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Otto–Villani infinitesimal $W_2$ linearization (squared rate).** Under the hypotheses of
`tendsto_wassersteinEDist_two_div_abs_weightedSobolevNorm`,
`W_2(μ_f, μ_{f + ε h})² / ε² → ‖h‖_{\dot{H}^{-1}(T, f)}²` as `ε → 0`. -/
theorem tendsto_wassersteinEDist_two_sq_div_sq_weightedSobolevNorm_sq
    {ρ : Measure E} {T : Set E} (hT : MeasurableSet T) {f h : E → ℝ} {M : ℝ}
    (hfm : Measurable f) (hhm : Measurable h) (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x)
    (hprob_f : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hbound : ∀ᵐ x ∂ρ.restrict T, |h x| ≤ M * f x) (hmean : ∫ x in T, h x ∂ρ = 0)
    (hfin : weightedHomogeneousSobolevDualENorm ρ T f h ≠ ∞) :
    Tendsto (fun ε : ℝ ↦
      (TauCeti.wassersteinEDist 2
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x + ε * h x))).toReal ^ 2 / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (weightedHomogeneousSobolevDualNorm ρ T f h ^ 2)) :=
  ((tendsto_wassersteinEDist_two_div_abs_weightedSobolevNorm hT hfm hhm hf_nn
    hprob_f hbound hmean hfin).pow 2).congr fun ε ↦ by rw [div_pow, sq_abs]

end OttoVillaniLinearization

/-! ### Section 5: Commuting and diagonal multivariate Gaussian Bures–Wasserstein geometry -/

section GaussianCommutingDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Commuting Gaussian Bures–Wasserstein trace formula.** For commuting positive-semidefinite
`S₁, S₂`, `gaussianWassersteinSq m₁ m₂ S₁ S₂ = ‖m₁ - m₂‖² + tr((√S₁ - √S₂)²)`. -/
theorem gaussianWassersteinSq_of_commute (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (hcomm : S₁ * S₂ = S₂ * S₁) :
    TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ =
      ‖m₁ - m₂‖ ^ 2 + ((CFC.sqrt S₁ - CFC.sqrt S₂) ^ 2).trace := by
  have hsqrt_eq (A : Matrix ι ι ℝ) (hA : A.PosSemidef) : CFC.sqrt A = cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_real_sqrt A hA.nonneg,
      cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero)]
  have h1 : CFC.sqrt S₁ * S₂ = S₂ * CFC.sqrt S₁ := by
    rw [hsqrt_eq S₁ hS₁]; exact hS₁.isHermitian.cfc_mul_eq_mul_cfc hS₁.isHermitian hcomm Real.sqrt
  have h2 : CFC.sqrt S₁ * CFC.sqrt S₂ = CFC.sqrt S₂ * CFC.sqrt S₁ := by
    rw [hsqrt_eq S₂ hS₂]
    exact (hS₂.isHermitian.cfc_mul_eq_mul_cfc hS₂.isHermitian h1.symm Real.sqrt).symm
  have hsqrt : CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) = CFC.sqrt S₁ * CFC.sqrt S₂ := by
    refine CFC.sqrt_unique ?_ ?_
    · calc (CFC.sqrt S₁ * CFC.sqrt S₂) * (CFC.sqrt S₁ * CFC.sqrt S₂)
          = CFC.sqrt S₁ * (CFC.sqrt S₂ * CFC.sqrt S₁) * CFC.sqrt S₂ := by
            simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt S₁ * CFC.sqrt S₁) * (CFC.sqrt S₂ * CFC.sqrt S₂) := by
            rw [← h2]; simp only [Matrix.mul_assoc]
        _ = S₁ * S₂ := by
            rw [CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg, CFC.sqrt_mul_sqrt_self S₂ hS₂.nonneg]
        _ = CFC.sqrt S₁ * (CFC.sqrt S₁ * S₂) := by
            rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg]
        _ = CFC.sqrt S₁ * (S₂ * CFC.sqrt S₁) := congrArg (CFC.sqrt S₁ * ·) h1
        _ = CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ := (Matrix.mul_assoc _ _ _).symm
    · have hR1 : (CFC.sqrt S₁).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S₁)
      have hR2 : (CFC.sqrt S₂).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S₂)
      have hQ_comm :
          CFC.sqrt (CFC.sqrt S₁) * CFC.sqrt S₂ = CFC.sqrt S₂ * CFC.sqrt (CFC.sqrt S₁) := by
        rw [hsqrt_eq (CFC.sqrt S₁) hR1]
        exact hR1.isHermitian.cfc_mul_eq_mul_cfc hR1.isHermitian h2 Real.sqrt
      have hQ_herm : (CFC.sqrt (CFC.sqrt S₁))ᴴ = CFC.sqrt (CFC.sqrt S₁) :=
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq
      rw [Matrix.nonneg_iff_posSemidef, show CFC.sqrt S₁ * CFC.sqrt S₂ =
          CFC.sqrt (CFC.sqrt S₁) * CFC.sqrt S₂ * (CFC.sqrt (CFC.sqrt S₁))ᴴ by
        rw [hQ_herm, Matrix.mul_assoc, ← hQ_comm, ← Matrix.mul_assoc,
          CFC.sqrt_mul_sqrt_self _ hR1.nonneg]]
      exact hR2.mul_mul_conjTranspose_same _
  rw [TauCeti.gaussianWassersteinSq_def, hsqrt,
    show (CFC.sqrt S₁ - CFC.sqrt S₂) ^ 2 =
      S₁ - CFC.sqrt S₁ * CFC.sqrt S₂ - (CFC.sqrt S₁ * CFC.sqrt S₂ - S₂) by
        rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg, CFC.sqrt_mul_sqrt_self S₂ hS₂.nonneg, ← h2]]
  simp only [Matrix.trace_sub]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Commuting Gaussian Bures–Wasserstein Frobenius formula.** -/
theorem gaussianWassersteinSq_of_commute_frobenius (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (hcomm : S₁ * S₂ = S₂ * S₁) :
    TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ =
      ‖m₁ - m₂‖ ^ 2 + ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ ^ 2 := by
  rw [gaussianWassersteinSq_of_commute m₁ m₂ hS₁ hS₂ hcomm]; congr 1
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    show (CFC.sqrt S₁ - CFC.sqrt S₂)ᴴ = CFC.sqrt S₁ - CFC.sqrt S₂ by
      rw [Matrix.conjTranspose_sub,
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S₁)).isHermitian.eq,
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S₂)).isHermitian.eq], sq]

open scoped Matrix.Norms.Frobenius in
/-- **Squared $W_2$ distance for commuting multivariate Gaussians.** -/
theorem wassersteinEDist_two_multivariateGaussian_rpow_two_of_commute
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef)
    (hcomm : S₁ * S₂ = S₂ * S₁) :
    TauCeti.wassersteinEDist 2
        (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ^ (2 : ℝ) =
      ENNReal.ofReal (‖m₁ - m₂‖ ^ 2 + ‖CFC.sqrt S₁ - CFC.sqrt S₂‖ ^ 2) := by
  rw [TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two hS₁ hS₂,
    gaussianWassersteinSq_of_commute_frobenius m₁ m₂ hS₁.posSemidef hS₂ hcomm]

/-- Square root of a nonnegative diagonal matrix is the diagonal of entrywise square roots. -/
theorem cfc_sqrt_diagonal {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    CFC.sqrt (Matrix.diagonal σ) = Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) :=
  CFC.sqrt_unique
    (by rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hσ i))
    (Matrix.nonneg_iff_posSemidef.2 (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (σ i)))

/-- **Diagonal Gaussian Bures–Wasserstein formula.** -/
theorem gaussianWassersteinSq_diagonal (m₁ m₂ : EuclideanSpace ℝ ι) {σ₁ σ₂ : ι → ℝ}
    (hσ₁ : ∀ i, 0 ≤ σ₁ i) (hσ₂ : ∀ i, 0 ≤ σ₂ i) :
    TauCeti.gaussianWassersteinSq m₁ m₂ (Matrix.diagonal σ₁) (Matrix.diagonal σ₂) =
      ‖m₁ - m₂‖ ^ 2 + ∑ i, (Real.sqrt (σ₁ i) - Real.sqrt (σ₂ i)) ^ 2 := by
  have hcomm :
      Matrix.diagonal σ₁ * Matrix.diagonal σ₂ = Matrix.diagonal σ₂ * Matrix.diagonal σ₁ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  have hsub : Matrix.diagonal (fun i ↦ Real.sqrt (σ₁ i)) -
      Matrix.diagonal (fun i ↦ Real.sqrt (σ₂ i)) =
      Matrix.diagonal (fun i ↦ Real.sqrt (σ₁ i) - Real.sqrt (σ₂ i)) := by
    ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [gaussianWassersteinSq_of_commute m₁ m₂ (Matrix.PosSemidef.diagonal hσ₁)
    (Matrix.PosSemidef.diagonal hσ₂) hcomm, cfc_sqrt_diagonal hσ₁, cfc_sqrt_diagonal hσ₂, hsub,
    show (Matrix.diagonal fun i ↦ Real.sqrt (σ₁ i) - Real.sqrt (σ₂ i)) ^ 2 =
      Matrix.diagonal (fun i ↦ (Real.sqrt (σ₁ i) - Real.sqrt (σ₂ i)) ^ 2) by
        rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext i; rw [sq], Matrix.trace_diagonal]

/-- **Squared $W_2$ distance for diagonal multivariate Gaussians.** -/
theorem wassersteinEDist_two_multivariateGaussian_diagonal_rpow_two
    (m₁ m₂ : EuclideanSpace ℝ ι) {σ₁ σ₂ : ι → ℝ} (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 ≤ σ₂ i) :
    TauCeti.wassersteinEDist 2
        (multivariateGaussian m₁ (Matrix.diagonal σ₁))
        (multivariateGaussian m₂ (Matrix.diagonal σ₂)) ^ (2 : ℝ) =
      ENNReal.ofReal (‖m₁ - m₂‖ ^ 2 + ∑ i, (Real.sqrt (σ₁ i) - Real.sqrt (σ₂ i)) ^ 2) := by
  rw [TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two
    (Matrix.PosDef.diagonal hσ₁) (Matrix.PosSemidef.diagonal hσ₂),
    gaussianWassersteinSq_diagonal m₁ m₂ (fun i ↦ (hσ₁ i).le) hσ₂]

/-- **Joint convexity of squared $W_2^2$ on diagonal Gaussian parameters.** -/
theorem convexOn_gaussianWassersteinSq_diagonal :
    ConvexOn ℝ
      {p : (EuclideanSpace ℝ ι × (ι → ℝ)) × (EuclideanSpace ℝ ι × (ι → ℝ)) |
        (∀ i, 0 ≤ p.1.2 i) ∧ (∀ i, 0 ≤ p.2.2 i)}
      (fun p ↦ TauCeti.gaussianWassersteinSq p.1.1 p.2.1
        (Matrix.diagonal p.1.2) (Matrix.diagonal p.2.2)) := by
  refine ⟨fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨h1, h2⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨h3, h4⟩ a b ha hb _ ↦
      ⟨fun i ↦ add_nonneg (mul_nonneg ha (h1 i)) (mul_nonneg hb (h3 i)),
       fun i ↦ add_nonneg (mul_nonneg ha (h2 i)) (mul_nonneg hb (h4 i))⟩, ?_⟩
  rintro ⟨⟨m₁, σ₁⟩, ⟨n₁, τ₁⟩⟩ ⟨hσ₁, hτ₁⟩ ⟨⟨m₂, σ₂⟩, ⟨n₂, τ₂⟩⟩ ⟨hσ₂, hτ₂⟩ a b ha hb hab
  dsimp only at hσ₁ hτ₁ hσ₂ hτ₂
  have hσ_ab : ∀ i, 0 ≤ (a • σ₁ + b • σ₂) i :=
    fun i ↦ add_nonneg (mul_nonneg ha (hσ₁ i)) (mul_nonneg hb (hσ₂ i))
  have hτ_ab : ∀ i, 0 ≤ (a • τ₁ + b • τ₂) i :=
    fun i ↦ add_nonneg (mul_nonneg ha (hτ₁ i)) (mul_nonneg hb (hτ₂ i))
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [gaussianWassersteinSq_diagonal _ _ hσ_ab hτ_ab,
    gaussianWassersteinSq_diagonal _ _ hσ₁ hτ₁, gaussianWassersteinSq_diagonal _ _ hσ₂ hτ₂]
  have hmean : ‖(a • m₁ + b • m₂) - (a • n₁ + b • n₂)‖ ^ 2 ≤
      a * ‖m₁ - n₁‖ ^ 2 + b * ‖m₂ - n₂‖ ^ 2 := by
    rw [show (a • m₁ + b • m₂) - (a • n₁ + b • n₂) = a • (m₁ - n₁) + b • (m₂ - n₂) by module]
    have htri : ‖a • (m₁ - n₁) + b • (m₂ - n₂)‖ ≤ a * ‖m₁ - n₁‖ + b * ‖m₂ - n₂‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    calc ‖a • (m₁ - n₁) + b • (m₂ - n₂)‖ ^ 2
        ≤ (a * ‖m₁ - n₁‖ + b * ‖m₂ - n₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ a * ‖m₁ - n₁‖ ^ 2 + b * ‖m₂ - n₂‖ ^ 2 := by
          nlinarith [mul_nonneg ha hb, sq_nonneg (‖m₁ - n₁‖ - ‖m₂ - n₂‖)]
  have hcoord (i : ι) :
      (Real.sqrt (a * σ₁ i + b * σ₂ i) - Real.sqrt (a * τ₁ i + b * τ₂ i)) ^ 2 ≤
        a * (Real.sqrt (σ₁ i) - Real.sqrt (τ₁ i)) ^ 2 +
          b * (Real.sqrt (σ₂ i) - Real.sqrt (τ₂ i)) ^ 2 := by
    have hσi : 0 ≤ a * σ₁ i + b * σ₂ i := hσ_ab i
    have hτi : 0 ≤ a * τ₁ i + b * τ₂ i := hτ_ab i
    have hgm : a * (Real.sqrt (σ₁ i) * Real.sqrt (τ₁ i)) +
          b * (Real.sqrt (σ₂ i) * Real.sqrt (τ₂ i)) ≤
        Real.sqrt (a * σ₁ i + b * σ₂ i) * Real.sqrt (a * τ₁ i + b * τ₂ i) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_pow, Real.sq_sqrt hσi, Real.sq_sqrt hτi]
      have hdiff : (a * σ₁ i + b * σ₂ i) * (a * τ₁ i + b * τ₂ i) -
          (a * (Real.sqrt (σ₁ i) * Real.sqrt (τ₁ i)) +
            b * (Real.sqrt (σ₂ i) * Real.sqrt (τ₂ i))) ^ 2 =
          a * b * (Real.sqrt (σ₁ i) * Real.sqrt (τ₂ i) -
            Real.sqrt (σ₂ i) * Real.sqrt (τ₁ i)) ^ 2 := by
        set x₁ := Real.sqrt (σ₁ i); set x₂ := Real.sqrt (σ₂ i)
        set y₁ := Real.sqrt (τ₁ i); set y₂ := Real.sqrt (τ₂ i)
        have hx₁ : σ₁ i = x₁ ^ 2 := (Real.sq_sqrt (hσ₁ i)).symm
        have hx₂ : σ₂ i = x₂ ^ 2 := (Real.sq_sqrt (hσ₂ i)).symm
        have hy₁ : τ₁ i = y₁ ^ 2 := (Real.sq_sqrt (hτ₁ i)).symm
        have hy₂ : τ₂ i = y₂ ^ 2 := (Real.sq_sqrt (hτ₂ i)).symm
        rw [hx₁, hx₂, hy₁, hy₂]; ring
      have hnn : 0 ≤ a * b * (Real.sqrt (σ₁ i) * Real.sqrt (τ₂ i) -
          Real.sqrt (σ₂ i) * Real.sqrt (τ₁ i)) ^ 2 := by positivity
      linarith
    nlinarith [Real.sq_sqrt hσi, Real.sq_sqrt hτi, Real.sq_sqrt (hσ₁ i),
      Real.sq_sqrt (hσ₂ i), Real.sq_sqrt (hτ₁ i), Real.sq_sqrt (hτ₂ i)]
  have hsum : ∑ i, (Real.sqrt ((a • σ₁ + b • σ₂) i) - Real.sqrt ((a • τ₁ + b • τ₂) i)) ^ 2 ≤
      a * ∑ i, (Real.sqrt (σ₁ i) - Real.sqrt (τ₁ i)) ^ 2 +
        b * ∑ i, (Real.sqrt (σ₂ i) - Real.sqrt (τ₂ i)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  linarith

/-- **Non-convexity of unsquared $W_2$ in diagonal variances.** On `Fin 1`, the unsquared
distance `s ↦ W_2(N(0, 1), N(0, s))` fails convexity on `(0, ∞)` at `s₁ = 1, s₂ = 9`. -/
theorem not_convexOn_wassersteinEDist_two_multivariateGaussian_diagonal :
    ¬ ConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ ↦
      (TauCeti.wassersteinEDist 2
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.diagonal fun _ ↦ 1))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.diagonal fun _ ↦ s))).toReal)
    := by
  intro hconv
  have heval (s : ℝ) (hs : 0 ≤ s) :
      (TauCeti.wassersteinEDist 2
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.diagonal fun _ ↦ 1))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.diagonal fun _ ↦ s))).toReal =
        |1 - Real.sqrt s| := by
    rw [TauCeti.wassersteinEDist_two_multivariateGaussian
      (Matrix.PosDef.diagonal fun _ ↦ zero_lt_one) (Matrix.PosSemidef.diagonal fun _ ↦ hs),
      gaussianWassersteinSq_diagonal _ _ (fun _ ↦ zero_le_one) (fun _ ↦ hs),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    simp [Real.sqrt_sq_eq_abs]
  have hmid := hconv.2 (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (9 : ℝ) ∈ Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * 9 = 5 by norm_num, heval 5 (by norm_num),
    heval 1 (by norm_num), heval 9 (by norm_num), Real.sqrt_one,
    show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at hmid
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [abs_of_neg (by linarith : (1 : ℝ) - Real.sqrt 5 < 0)] at hmid
  norm_num at hmid
  linarith

end GaussianCommutingDiagonal

end MeasureTheory

end

end
