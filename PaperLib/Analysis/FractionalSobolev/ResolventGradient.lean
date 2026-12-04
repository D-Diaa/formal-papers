module

public import PaperLib.Analysis.FractionalSobolev.ResolventKernelDeriv

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convolution Gradient Regularity and Decay for the Fractional Resolvent

Let `E` be a finite-dimensional real inner product space of dimension `N = Module.finrank ℝ E`
equipped with Lebesgue measure, and let `1 / 2 < s < 1`, `2 * s < N`, and `0 < η`. Building on
`PaperLib.Analysis.FractionalSobolev.ResolventKernelDeriv`, this module establishes `C¹(E \ {0})`
differentiability, continuity of the gradient, and exterior `O(‖x‖^{-N - 1})` gradient decay for
fractional resolvent convolutions `fracResolventConv s η f`:

1. **Pointwise `C¹` differentiability away from `0`**: for `f ∈ L¹(E)` with `|f y| ≤ M` a.e.
   outside `ball 0 r₀` (`r₀ < ‖x‖`), `fracResolventConv s η f` is Fréchet differentiable at `x`
   with `fderiv ℝ (fracResolventConv s η f) x = ∫ y, f y • fderiv ℝ (fracResolventKernel s η)
   (x - y)`.
2. **`C¹(E \ {0})` continuity**: if `f ∈ L¹(E)` is locally essentially bounded outside every ball
   around `0`, then `fderiv ℝ (fracResolventConv s η f)` is continuous on `{0}ᶜ`.
3. **Exterior `O(‖x‖^{-N - 1})` gradient decay**: if `|f y| ≤ C_f * ‖y‖^{-N - 1}` a.e. for
   `r₀ ≤ ‖y‖` (`r₀ > 0`), then `‖fderiv ℝ (fracResolventConv s η f) x‖ ≤ C * ‖x‖^{-N - 1}` for
   all `2 * r₀ ≤ ‖x‖`.

## Main declarations

* `TauCeti.RealFracSobolev.hasFDerivAt_fracResolventConv_of_integrable`,
  `TauCeti.RealFracSobolev.differentiableAt_fracResolventConv_of_integrable`,
  `TauCeti.RealFracSobolev.fderiv_fracResolventConv_of_integrable`,
  `TauCeti.RealFracSobolev.continuousOn_fderiv_fracResolventConv_of_integrable`,
  `TauCeti.RealFracSobolev.exists_norm_fderiv_fracResolventConv_le_rpow`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

section ConvGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_sub_ge_of_mem_ball {x₀ x y : E} {r₀ δ : ℝ} (hx₀ : r₀ + 2 * δ ≤ ‖x₀‖)
    (hy : ‖y‖ < r₀) (hx : x ∈ ball x₀ δ) : δ ≤ ‖x - y‖ := by
  have hxx₀ : ‖x₀ - x‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hx
  linarith [norm_sub_norm_le x₀ x, norm_sub_norm_le x y]

private lemma measurable_fderiv_fracResolventKernel {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) : Measurable (fderiv ℝ (fracResolventKernel s η : E → ℝ)) :=
  (continuousOn_fderiv_fracResolventKernel hs₀ hs₁ hη).measurable_of_countable_compl
    (by rw [compl_compl]; exact countable_singleton (0 : E))

private lemma integrable_smul_fderiv_fracResolventKernel_bdd {s η M : ℝ} (hs₀ : 1 / 2 < s)
    (hs₁ : s < 1) (hη : 0 < η) {f₂ : E → ℝ} (hf₂_meas : AEStronglyMeasurable f₂ volume)
    (hf₂_bdd : ∀ᵐ y : E ∂volume, |f₂ y| ≤ M) (z : E) :
    Integrable (fun y : E ↦ f₂ y • fderiv ℝ (fracResolventKernel s η) (z - y)) volume := by
  have hdk_int := integrable_fderiv_fracResolventKernel (E := E) hs₀ hs₁ hη
  refine ((hdk_int.comp_sub_left z).norm.const_mul (max M 0)).mono'
    (hf₂_meas.smul (hdk_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving)) ?_
  filter_upwards [hf₂_bdd] with y hy
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hy.trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrable_fracResolventKernel_mul_bdd {s η M : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) {f₂ : E → ℝ} (hf₂_meas : AEStronglyMeasurable f₂ volume)
    (hf₂_bdd : ∀ᵐ y : E ∂volume, |f₂ y| ≤ M) (z : E) :
    Integrable (fun y : E ↦ fracResolventKernel s η (z - y) * f₂ y) volume := by
  have hk_int := integrable_fracResolventKernel (E := E) hs₀ hs₁ hη
  refine ((hk_int.comp_sub_left z).norm.const_mul (max M 0)).mono'
    ((hk_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving).mul hf₂_meas) ?_
  filter_upwards [hf₂_bdd] with y hy
  rw [norm_mul, Real.norm_of_nonneg (fracResolventKernel_nonneg s η _), Real.norm_eq_abs,
    mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left (hy.trans (le_max_left M 0)) (fracResolventKernel_nonneg s η _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_indicator_ball_smul_fderiv_le {s η r₀ δ K₁' : ℝ} (hs₀ : 0 < s)
    (hK₁' : 0 ≤ K₁') (hδ : 0 < δ)
    (htail_dk : ∀ w : E, w ≠ 0 → ‖fderiv ℝ (fracResolventKernel s η) w‖ ≤
      K₁' * ‖w‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1))
    {f : E → ℝ} {x₀ z : E} (hx₀ : r₀ + 2 * δ ≤ ‖x₀‖) (hz : z ∈ ball x₀ δ) (y : E) :
    ‖(ball (0 : E) r₀).indicator f y • fderiv ℝ (fracResolventKernel s η) (z - y)‖ ≤
      K₁' * δ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) *
        ‖(ball (0 : E) r₀).indicator f y‖ := by
  by_cases hyU : y ∈ ball (0 : E) r₀
  · have hy_lt : ‖y‖ < r₀ := by simpa [mem_ball_zero_iff] using hyU
    have hzy : δ ≤ ‖z - y‖ := norm_sub_ge_of_mem_ball hx₀ hy_lt hz
    have hpow : ‖z - y‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) ≤
        δ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) :=
      Real.rpow_le_rpow_of_nonpos hδ hzy
        (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)])
    rw [norm_smul]
    calc ‖(ball (0 : E) r₀).indicator f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (z - y)‖
        ≤ ‖(ball (0 : E) r₀).indicator f y‖ *
            (K₁' * ‖z - y‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1)) :=
          mul_le_mul_of_nonneg_left
            (htail_dk (z - y) (norm_pos_iff.mp (hδ.trans_le hzy))) (norm_nonneg _)
      _ ≤ ‖(ball (0 : E) r₀).indicator f y‖ *
            (K₁' * δ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1)) := by gcongr
      _ = K₁' * δ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) *
            ‖(ball (0 : E) r₀).indicator f y‖ := mul_comm _ _
  · simp [hyU]

private lemma integrable_smul_fderiv_fracResolventKernel_ball {s η r₀ δ : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hη : 0 < η) (hδ : 0 < δ) {f : E → ℝ}
    (hf_int : Integrable ((ball (0 : E) r₀).indicator f) volume)
    {x₀ z : E} (hx₀ : r₀ + 2 * δ ≤ ‖x₀‖) (hz : z ∈ ball x₀ δ) :
    Integrable (fun y : E ↦
      (ball (0 : E) r₀).indicator f y • fderiv ℝ (fracResolventKernel s η) (z - y)) volume := by
  obtain ⟨K₁', hK₁'_pos, htail_dk⟩ :=
    exists_norm_fderiv_fracResolventKernel_tail_le (E := E) hs₀ hs₁ hη
  have hdk_meas := measurable_fderiv_fracResolventKernel (E := E) hs₀ hs₁ hη
  refine (hf_int.norm.const_mul (K₁' * δ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1))).mono'
    (hf_int.aestronglyMeasurable.smul
      ((hdk_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable))
    (.of_forall (norm_indicator_ball_smul_fderiv_le hs₀ hK₁'_pos.le hδ htail_dk hx₀ hz))

private lemma tendsto_integral_norm_add_sub_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : E → F} (hk : Integrable k volume) :
    Tendsto (fun w : E ↦ ∫ u : E, ‖k (u + w) - k u‖) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg_supp, hg_int, hg_cont, -⟩ :=
    hk.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 4)
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : E)
  set K : Set E := closedBall (0 : E) (R + 1)
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hg_uc
    (ε / (4 * (volume.real K + 1))) (by positivity)
  set δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  have hg_diff : ∀ u w : E, ‖w‖ < δ →
      ‖g (u + w) - g u‖ ≤ ε / (4 * (volume.real K + 1)) := fun u w hw ↦ by
    have hdist : dist (u + w) u < δ₀ := by
      simpa [dist_eq_norm] using hw.trans_le (min_le_left _ _)
    simpa [dist_eq_norm] using (hδ₀ hdist).le
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hw_norm : ‖w‖ < δ := by simpa [dist_zero_right] using hw
  have hg_mem : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hk_add : Integrable (fun u : E ↦ k (u + w)) volume := hk.comp_add_right w
  have hg_add : Integrable (fun u : E ↦ g (u + w)) volume := hg_mem.comp_add_right w
  have hint_gdiff : Integrable (fun u : E ↦ ‖g (u + w) - g u‖) volume := (hg_add.sub hg_mem).norm
  have hg_supp_sub : ∀ u ∉ K, ‖g (u + w) - g u‖ = 0 := fun u hu ↦ by
    have huR : R + 1 < ‖u‖ := by simpa [K, mem_closedBall_zero_iff, not_le] using hu
    have hu_out : u ∉ tsupport g := fun h ↦ by
      have : ‖u‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR h
      linarith
    have huw_out : u + w ∉ tsupport g := fun h ↦ by
      have h1 : ‖u + w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR h
      have h2 : ‖u‖ ≤ ‖u + w‖ + ‖w‖ := by
        have := norm_add_le (u + w) (-w); simpa [norm_neg] using this
      linarith [hw_norm.le, min_le_right δ₀ 1]
    rw [image_eq_zero_of_notMem_tsupport huw_out, image_eq_zero_of_notMem_tsupport hu_out,
      sub_zero, norm_zero]
  have hIg : ∫ u : E, ‖g (u + w) - g u‖ ≤ ε / 4 := by
    have heq_ind : (fun u : E ↦ ‖g (u + w) - g u‖) =
        K.indicator (fun u : E ↦ ‖g (u + w) - g u‖) := by
      ext u; by_cases hu : u ∈ K <;> simp [hu, hg_supp_sub]
    calc ∫ u : E, ‖g (u + w) - g u‖
        = ∫ u in K, ‖g (u + w) - g u‖ := by
          rw [← integral_indicator isClosed_closedBall.measurableSet, ← heq_ind]
      _ ≤ ∫ _ in K, ε / (4 * (volume.real K + 1)) :=
          setIntegral_mono_on hint_gdiff.integrableOn
            (integrableOn_const (isCompact_closedBall (0 : E) (R + 1)).measure_ne_top)
            isClosed_closedBall.measurableSet fun u _ ↦ hg_diff u w hw_norm
      _ = volume.real K * (ε / (4 * (volume.real K + 1))) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ε / 4 := by
          have hv_nn : 0 ≤ volume.real K := ENNReal.toReal_nonneg
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          nlinarith
  have hIkg1 : ∫ u : E, ‖k (u + w) - g (u + w)‖ = ∫ u : E, ‖k u - g u‖ :=
    integral_add_right_eq_self (fun u : E ↦ ‖k u - g u‖) w
  have hint_kgw : Integrable (fun u : E ↦ ‖k (u + w) - g (u + w)‖) volume :=
    (hk_add.sub hg_add).norm
  have hint_gk : Integrable (fun u : E ↦ ‖g u - k u‖) volume := (hg_mem.sub hk).norm
  have hsum : ∫ u : E, ‖k (u + w) - k u‖ ≤
      (∫ u : E, ‖k (u + w) - g (u + w)‖) + (∫ u : E, ‖g (u + w) - g u‖) +
        (∫ u : E, ‖g u - k u‖) := by
    calc ∫ u : E, ‖k (u + w) - k u‖
        ≤ ∫ u : E, ‖k (u + w) - g (u + w)‖ + ‖g (u + w) - g u‖ + ‖g u - k u‖ :=
          integral_mono (hk_add.sub hk).norm ((hint_kgw.add hint_gdiff).add hint_gk) fun u ↦ by
            have h1 : ‖k (u + w) - k u‖ ≤
                ‖k (u + w) - g (u + w)‖ + ‖g (u + w) - g u + (g u - k u)‖ := by
              rw [show k (u + w) - k u = (k (u + w) - g (u + w)) +
                ((g (u + w) - g u) + (g u - k u)) by abel]
              exact norm_add_le _ _
            have h2 := norm_add_le (g (u + w) - g u) (g u - k u)
            linarith
      _ = (∫ u : E, ‖k (u + w) - g (u + w)‖ + ‖g (u + w) - g u‖) + ∫ u : E, ‖g u - k u‖ :=
          integral_add (hint_kgw.add hint_gdiff) hint_gk
      _ = _ := by rw [integral_add hint_kgw hint_gdiff]
  have hIgk : ∫ u : E, ‖g u - k u‖ = ∫ u : E, ‖k u - g u‖ :=
    integral_congr_ae (.of_forall fun u ↦ norm_sub_rev _ _)
  linarith [hg_int, hIkg1, hIgk, hIg, hsum, hε]

private lemma continuous_integral_smul_fderiv_fracResolventKernel {s η M : ℝ} (hs₀ : 1 / 2 < s)
    (hs₁ : s < 1) (hη : 0 < η) {f₂ : E → ℝ} (hf₂_meas : AEStronglyMeasurable f₂ volume)
    (hf₂_bdd : ∀ᵐ y : E ∂volume, |f₂ y| ≤ M) :
    Continuous (fun z : E ↦ ∫ y : E, f₂ y • fderiv ℝ (fracResolventKernel s η) (z - y)) := by
  have hk_int := integrable_fderiv_fracResolventKernel (E := E) hs₀ hs₁ hη
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hlim := tendsto_integral_norm_add_sub_zero hk_int
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / (max M 0 + 1))))
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  have hadd := hδ_mem (by simpa [dist_eq_norm] using hz : dist (z - z₀) 0 < δ)
  have hint_z := integrable_smul_fderiv_fracResolventKernel_bdd hs₀ hs₁ hη hf₂_meas hf₂_bdd z
  have hint_z₀ := integrable_smul_fderiv_fracResolventKernel_bdd hs₀ hs₁ hη hf₂_meas hf₂_bdd z₀
  rw [dist_eq_norm, ← integral_sub hint_z hint_z₀]
  have hsub_ae : ∀ᵐ y : E ∂volume,
      ‖f₂ y • fderiv ℝ (fracResolventKernel s η) (z - y) -
        f₂ y • fderiv ℝ (fracResolventKernel s η) (z₀ - y)‖ ≤
      max M 0 * ‖fderiv ℝ (fracResolventKernel s η) (z - y) -
        fderiv ℝ (fracResolventKernel s η) (z₀ - y)‖ := by
    filter_upwards [hf₂_bdd] with y hy
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hy.trans (le_max_left M 0)) (norm_nonneg _)
  have hint_diff : Integrable (fun y : E ↦
      fderiv ℝ (fracResolventKernel s η) (z - y) -
        fderiv ℝ (fracResolventKernel s η) (z₀ - y)) volume :=
    (hk_int.comp_sub_left z).sub (hk_int.comp_sub_left z₀)
  have htr : ∫ y : E, ‖fderiv ℝ (fracResolventKernel s η) (z - y) -
      fderiv ℝ (fracResolventKernel s η) (z₀ - y)‖ =
      ∫ u : E, ‖fderiv ℝ (fracResolventKernel s η) (u + (z - z₀)) -
        fderiv ℝ (fracResolventKernel s η) u‖ := by
    rw [← integral_sub_left_eq_self (fun u : E ↦ ‖fderiv ℝ (fracResolventKernel s η)
      (u + (z - z₀)) - fderiv ℝ (fracResolventKernel s η) u‖) volume z₀]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [show z₀ - y + (z - z₀) = z - y by abel]
  have hdiv : max M 0 / (max M 0 + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  calc ‖∫ y : E, f₂ y • fderiv ℝ (fracResolventKernel s η) (z - y) -
          f₂ y • fderiv ℝ (fracResolventKernel s η) (z₀ - y)‖
      ≤ ∫ y : E, ‖f₂ y • fderiv ℝ (fracResolventKernel s η) (z - y) -
          f₂ y • fderiv ℝ (fracResolventKernel s η) (z₀ - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, max M 0 * ‖fderiv ℝ (fracResolventKernel s η) (z - y) -
          fderiv ℝ (fracResolventKernel s η) (z₀ - y)‖ :=
        integral_mono_ae (hint_z.sub hint_z₀).norm (hint_diff.norm.const_mul (max M 0)) hsub_ae
    _ = max M 0 * ∫ u : E, ‖fderiv ℝ (fracResolventKernel s η) (u + (z - z₀)) -
          fderiv ℝ (fracResolventKernel s η) u‖ := by rw [integral_const_mul, htr]
    _ ≤ max M 0 * (ε / (max M 0 + 1)) := mul_le_mul_of_nonneg_left hadd.le hM
    _ = (max M 0 / (max M 0 + 1)) * ε := by ring
    _ < 1 * ε := mul_lt_mul_of_pos_right hdiv hε
    _ = ε := one_mul ε

private lemma volume_segment_eq_zero (hN : 2 ≤ Module.finrank ℝ E) (x y : E) :
    volume (segment ℝ x y) = 0 := by
  have hsub : segment ℝ x y ⊆ (affineSpan ℝ {x, y} : Set E) := fun z ⟨a, b, _, _, hab, hz⟩ ↦ by
    subst hz
    rw [show a • x + b • y = AffineMap.lineMap x y b by
      rw [AffineMap.lineMap_apply_module, show a = 1 - b by linarith]]
    exact AffineMap.lineMap_mem_affineSpan_pair b x y
  refine measure_mono_null hsub (Measure.addHaar_affineSubspace volume (affineSpan ℝ {x, y}) ?_)
  intro htop
  have hdir : (affineSpan ℝ {x, y}).direction = ⊤ := by simp [htop]
  have hrank : Module.finrank ℝ (Submodule.span ℝ ({x - y} : Set E)) ≤ 1 :=
    (finrank_span_le_card ({x - y} : Set E)).trans (by simp)
  rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub] at hdir
  rw [hdir, finrank_top] at hrank
  omega

private lemma hasFDerivAt_fracResolventConv_indicator_ball {s η r₀ δ : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hη : 0 < η) (hδ : 0 < δ) {f : E → ℝ}
    (hf₁_int : Integrable ((ball (0 : E) r₀).indicator f) volume)
    {x : E} (hx_rδ : r₀ + 2 * δ ≤ ‖x‖) :
    HasFDerivAt (fracResolventConv s η ((ball (0 : E) r₀).indicator f))
      (∫ y : E, (ball (0 : E) r₀).indicator f y •
        fderiv ℝ (fracResolventKernel s η) (x - y)) x := by
  set U₁ : Set E := ball (0 : E) r₀
  set f₁ : E → ℝ := U₁.indicator f
  obtain ⟨K₁, hK₁_pos, htail_k⟩ := exists_fracResolventKernel_tail_le (E := E) hs₀ hs₁ hη
  obtain ⟨K₁', hK₁'_pos, htail_dk⟩ :=
    exists_norm_fderiv_fracResolventKernel_tail_le (E := E) hs₀ hs₁ hη
  have hdk_meas := measurable_fderiv_fracResolventKernel (E := E) hs₀ hs₁ hη
  have hF_meas : ∀ᶠ z : E in 𝓝 x,
      AEStronglyMeasurable (fun y : E ↦ fracResolventKernel s η (z - y) * f₁ y) volume :=
    .of_forall fun z ↦
      ((integrable_fracResolventKernel hs₀ hs₁ hη).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving).mul
        hf₁_int.aestronglyMeasurable
  have hF_int : Integrable (fun y : E ↦ fracResolventKernel s η (x - y) * f₁ y) volume := by
    refine (hf₁_int.norm.const_mul (K₁ * δ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s))).mono'
      hF_meas.self_of_nhds (.of_forall fun y ↦ ?_)
    by_cases hyU : y ∈ U₁
    · have hy_lt : ‖y‖ < r₀ := by simpa [U₁, mem_ball_zero_iff] using hyU
      have hxy : δ ≤ ‖x - y‖ := norm_sub_ge_of_mem_ball hx_rδ hy_lt (mem_ball_self hδ)
      rw [norm_mul, Real.norm_of_nonneg (fracResolventKernel_nonneg s η _)]
      refine mul_le_mul_of_nonneg_right
        ((htail_k (x - y) (norm_pos_iff.mp (hδ.trans_le hxy))).trans ?_) (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hxy ?_) hK₁_pos.le
      linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
    · simp [f₁, hyU]
  have hF'_meas : AEStronglyMeasurable
      (fun y : E ↦ f₁ y • fderiv ℝ (fracResolventKernel s η) (x - y)) volume :=
    hf₁_int.aestronglyMeasurable.smul
      ((hdk_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  set B : ℝ := K₁' * δ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1)
  have h_bound : ∀ᵐ y ∂volume, ∀ z ∈ ball x δ,
      ‖f₁ y • fderiv ℝ (fracResolventKernel s η) (z - y)‖ ≤ B * ‖f₁ y‖ :=
    .of_forall fun y z hz ↦
      norm_indicator_ball_smul_fderiv_le hs₀ hK₁'_pos.le hδ htail_dk hx_rδ hz y
  have h_diff : ∀ᵐ y ∂volume, ∀ z ∈ ball x δ,
      HasFDerivAt (fun w : E ↦ fracResolventKernel s η (w - y) * f₁ y)
        (f₁ y • fderiv ℝ (fracResolventKernel s η) (z - y)) z := by
    filter_upwards with y z hz
    by_cases hyU : y ∈ U₁
    · have hy_lt : ‖y‖ < r₀ := by simpa [U₁, mem_ball_zero_iff] using hyU
      have hzy_ne : z - y ≠ 0 :=
        norm_pos_iff.mp (hδ.trans_le (norm_sub_ge_of_mem_ball hx_rδ hy_lt hz))
      have hd := (differentiableAt_fracResolventKernel hs₀ hs₁ hη hzy_ne).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const y)
      exact (hd.mul_const (f₁ y)).congr_fderiv (by ext v; simp)
    · have hzero : (fun w : E ↦ fracResolventKernel s η (w - y) * f₁ y) = 0 := by
        ext w; simp [f₁, hyU]
      rw [hzero, show f₁ y • fderiv ℝ (fracResolventKernel s η) (z - y) = 0 by simp [f₁, hyU]]
      exact hasFDerivAt_const 0 z
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w y ↦ fracResolventKernel s η (w - y) * f₁ y)
    (F' := fun w y ↦ f₁ y • fderiv ℝ (fracResolventKernel s η) (w - y))
    (ball_mem_nhds x hδ) hF_meas hF_int hF'_meas h_bound (hf₁_int.norm.const_mul B)
    h_diff).congr_of_eventuallyEq (.of_forall fun z ↦ fracResolventConv_apply s η f₁ z)

private lemma hasFDerivAt_fracResolventConv_bdd {s η M : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) {f₂ : E → ℝ}
    (hf₂_int : Integrable f₂ volume) (hf₂_bdd : ∀ᵐ y : E ∂volume, |f₂ y| ≤ M) (x : E) :
    HasFDerivAt (fracResolventConv s η f₂)
      (∫ y : E, f₂ y • fderiv ℝ (fracResolventKernel s η) (x - y)) x := by
  have hs_pos : 0 < s := by linarith
  have h1 : (1 : ℝ) < (Module.finrank ℝ E : ℝ) := by linarith
  have hN_ge2 : 2 ≤ Module.finrank ℝ E := Nat.succ_le_of_lt (by exact_mod_cast h1)
  have hdk_int := integrable_fderiv_fracResolventKernel (E := E) hs₀ hs₁ hη
  have hdk_meas := measurable_fderiv_fracResolventKernel (E := E) hs_pos hs₁ hη
  set H : E → StrongDual ℝ E :=
    fun z ↦ ∫ y : E, f₂ y • fderiv ℝ (fracResolventKernel s η) (z - y)
  have hH_cont : Continuous H :=
    continuous_integral_smul_fderiv_fracResolventKernel hs₀ hs₁ hη hf₂_int.aestronglyMeasurable
      hf₂_bdd
  have hw₂_diff : ∀ h : E, fracResolventConv s η f₂ (x + h) - fracResolventConv s η f₂ x =
      ∫ t in (0 : ℝ)..1, (H (x + t • h)) h := fun h ↦ by
    set DG := fderiv ℝ (fracResolventKernel s η : E → ℝ)
    set Φ : ℝ → E → ℝ := fun t y ↦ f₂ y * (DG (x + t • h - y)) h
    have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ)
        ((volume.restrict (Ioc 0 1)).prod volume) := by
      have hm_ev : Measurable (fun p : ℝ × E ↦ (DG (x + p.1 • h - p.2)) h) :=
        (ContinuousLinearMap.apply ℝ ℝ h).continuous.measurable.comp
          (hdk_meas.comp ((measurable_const.add (measurable_fst.smul_const h)).sub measurable_snd))
      exact (hf₂_int.aestronglyMeasurable.comp_snd).mul hm_ev.aestronglyMeasurable
    have hΦ_int : Integrable (Function.uncurry Φ) ((volume.restrict (Ioc 0 1)).prod volume) := by
      have hslice_int : ∀ t : ℝ, Integrable (fun y : E ↦ Φ t y) volume := fun t ↦ by
        have hsm : AEStronglyMeasurable (fun y : E ↦ Φ t y) volume :=
          hf₂_int.aestronglyMeasurable.mul
            (((ContinuousLinearMap.apply ℝ ℝ h).continuous.measurable.comp
              (hdk_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        refine ((hdk_int.comp_sub_left (x + t • h)).norm.const_mul (max M 0 * ‖h‖)).mono' hsm ?_
        filter_upwards [hf₂_bdd] with y hy
        rw [norm_mul, Real.norm_eq_abs]
        calc |f₂ y| * ‖(DG (x + t • h - y)) h‖
            ≤ max M 0 * (‖DG (x + t • h - y)‖ * ‖h‖) :=
              mul_le_mul (hy.trans (le_max_left M 0)) ((DG (x + t • h - y)).le_opNorm h)
                (norm_nonneg _) (by positivity)
          _ = max M 0 * ‖h‖ * ‖DG (x + t • h - y)‖ := by ring
      refine (integrable_prod_iff hΦ_meas).mpr ⟨.of_forall hslice_int, ?_⟩
      refine (integrableOn_const (C := max M 0 * ‖h‖ * ∫ u : E, ‖DG u‖)
        (hs := measure_Ioc_lt_top.ne)).mono' hΦ_meas.norm.integral_prod_right' ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ y : E, ‖Φ t y‖
          ≤ ∫ y : E, max M 0 * ‖h‖ * ‖DG (x + t • h - y)‖ := by
            refine integral_mono_ae (hslice_int t).norm
              ((hdk_int.comp_sub_left (x + t • h)).norm.const_mul _) ?_
            filter_upwards [hf₂_bdd] with y hy
            rw [norm_mul, Real.norm_eq_abs]
            calc |f₂ y| * ‖(DG (x + t • h - y)) h‖
                ≤ max M 0 * (‖DG (x + t • h - y)‖ * ‖h‖) :=
                  mul_le_mul (hy.trans (le_max_left M 0)) ((DG (x + t • h - y)).le_opNorm h)
                    (norm_nonneg _) (by positivity)
              _ = max M 0 * ‖h‖ * ‖DG (x + t • h - y)‖ := by ring
        _ = max M 0 * ‖h‖ * ∫ u : E, ‖DG u‖ := by
            rw [integral_const_mul, integral_sub_left_eq_self (fun u : E ↦ ‖DG u‖) volume]
    have hL : (∫ t in Ioc (0 : ℝ) 1, ∫ y : E, Φ t y) = ∫ t in (0 : ℝ)..1, (H (x + t • h)) h := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hint_H := integrable_smul_fderiv_fracResolventKernel_bdd hs₀ hs₁ hη
        hf₂_int.aestronglyMeasurable hf₂_bdd (x + t • h)
      dsimp only [H, DG, Φ]
      rw [ContinuousLinearMap.integral_apply hint_H]
      simp
    have hR : (∫ y : E, ∫ t in Ioc (0 : ℝ) 1, Φ t y) =
        fracResolventConv s η f₂ (x + h) - fracResolventConv s η f₂ x := by
      have hint_w1 := integrable_fracResolventKernel_mul_bdd hs_pos hs₁ hη
        hf₂_int.aestronglyMeasurable hf₂_bdd (x + h)
      have hint_w0 := integrable_fracResolventKernel_mul_bdd hs_pos hs₁ hη
        hf₂_int.aestronglyMeasurable hf₂_bdd x
      have hcongr_y : (fun y : E ↦ ∫ t in Ioc (0 : ℝ) 1, Φ t y) =ᵐ[volume]
          fun y : E ↦ fracResolventKernel s η (x + h - y) * f₂ y -
            fracResolventKernel s η (x - y) * f₂ y := by
        filter_upwards [compl_mem_ae_iff.mpr (volume_segment_eq_zero hN_ge2 x (x + h))] with y hy
        have hne : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h - y ≠ 0 := fun t ht heq ↦ by
          apply hy; refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
          rw [(sub_eq_zero.mp heq).symm]; module
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun r : ℝ ↦ fracResolventKernel s η (x + r • h - y))
              ((DG (x + t • h - y)) h) t := fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht
          have hlin : HasDerivAt (fun r : ℝ ↦ x + r • h - y) h t := by
            simpa using (((hasDerivAt_id t).smul_const h).const_add x).sub_const y
          exact (differentiableAt_fracResolventKernel hs_pos hs₁ hη
            (hne t ht)).hasFDerivAt.comp_hasDerivAt t hlin
        have hcont_t : ContinuousOn (fun t : ℝ ↦ (DG (x + t • h - y)) h) (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          exact (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn
            ((continuousOn_fderiv_fracResolventKernel hs_pos hs₁ hη).comp
              (((continuous_const.add (continuous_id.smul continuous_const)).sub
                continuous_const).continuousOn) (fun t ht ↦ hne t ht))
        have hftc :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_t.intervalIntegrable
        rw [← intervalIntegral.integral_of_le zero_le_one]
        simp only [Φ]
        rw [intervalIntegral.integral_const_mul, hftc, one_smul, zero_smul, add_zero]; ring
      rw [integral_congr_ae hcongr_y, integral_sub hint_w1 hint_w0,
        fracResolventConv_apply, fracResolventConv_apply]
    rw [← hL, ← hR, integral_integral_swap hΦ_int]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hH_cont.continuousAt c hc
  refine Metric.eventually_nhds_iff.mpr ⟨δ₁, hδ₁_pos, fun h hh ↦ ?_⟩
  have hh_norm : ‖h‖ < δ₁ := by simpa [dist_zero_right] using hh
  have hc1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖(H (x + t • h) - H x) h‖ ≤ c * ‖h‖ := fun t ht ↦ by
    have hdist : dist (x + t • h) x < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh_norm
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hδ₁ hdist).le) (norm_nonneg h))
  have hH_c : Continuous (fun t : ℝ ↦ (H (x + t • h)) h) :=
    (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp
      (hH_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hrew : fracResolventConv s η f₂ (x + h) - fracResolventConv s η f₂ x - (H x) h =
      ∫ t in (0 : ℝ)..1, (H (x + t • h) - H x) h := by
    rw [hw₂_diff h]
    have hconst : (H x) h = ∫ _ in (0 : ℝ)..1, (H x) h := by simp
    conv_lhs => rw [hconst]
    rw [← intervalIntegral.integral_sub (hH_c.intervalIntegrable 0 1) intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp
  rw [hrew]
  calc ‖∫ t in (0 : ℝ)..1, (H (x + t • h) - H x) h‖
      ≤ ∫ t in (0 : ℝ)..1, ‖(H (x + t • h) - H x) h‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, c * ‖h‖ :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hH_c.sub continuous_const).norm.intervalIntegrable 0 1)
          intervalIntegrable_const fun t ht ↦ hc1 t ht
    _ = c * ‖h‖ := by simp

private lemma ae_abs_indicator_compl_ball_le {r₀ M : ℝ} {f : E → ℝ}
    (hf_bdd : ∀ᵐ y : E ∂volume, r₀ ≤ ‖y‖ → |f y| ≤ M) :
    ∀ᵐ y : E ∂volume, |(ball (0 : E) r₀)ᶜ.indicator f y| ≤ max M 0 := by
  filter_upwards [hf_bdd] with y hy
  by_cases hyU : y ∈ ball (0 : E) r₀
  · simp [hyU]
  · have hy_ge : r₀ ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hyU
    simpa [hyU] using (hy hy_ge).trans (le_max_left M 0)

/-- **Pointwise `C¹` differentiability of `fracResolventConv s η f` away from `0`**:
if `1 / 2 < s < 1`, `2 * s < dim E`, `η > 0`, `f ∈ L¹(E)`, and `|f| ≤ M` a.e. outside `ball 0 r₀`
with `r₀ < ‖x‖`, then `fracResolventConv s η f` is Fréchet differentiable at `x` with
derivative `∫ y, f y • fderiv ℝ (fracResolventKernel s η) (x - y)`. -/
theorem hasFDerivAt_fracResolventConv_of_integrable {s η r₀ M : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) {f : E → ℝ}
    (hf_int : Integrable f volume) (hf_bdd : ∀ᵐ y : E ∂volume, r₀ ≤ ‖y‖ → |f y| ≤ M)
    {x : E} (hx : r₀ < ‖x‖) :
    HasFDerivAt (fracResolventConv s η f)
      (∫ y : E, f y • fderiv ℝ (fracResolventKernel s η) (x - y)) x := by
  have hs_pos : 0 < s := by linarith
  set f₁ : E → ℝ := (ball (0 : E) r₀).indicator f
  set f₂ : E → ℝ := (ball (0 : E) r₀)ᶜ.indicator f
  have hf₁_int : Integrable f₁ volume := hf_int.indicator measurableSet_ball
  have hf₂_int : Integrable f₂ volume := hf_int.indicator measurableSet_ball.compl
  have hf₂_bdd := ae_abs_indicator_compl_ball_le hf_bdd
  set δ : ℝ := (‖x‖ - r₀) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hx)
  have hx_rδ : r₀ + 2 * δ ≤ ‖x‖ := by dsimp only [δ]; linarith
  obtain ⟨K₁, hK₁_pos, htail_k⟩ := exists_fracResolventKernel_tail_le (E := E) hs_pos hs₁ hη
  have hsplit_ball : ∀ z ∈ ball x δ, fracResolventConv s η f z =
      fracResolventConv s η f₁ z + fracResolventConv s η f₂ z := fun z hz ↦ by
    have hint₁ : Integrable (fun y : E ↦ fracResolventKernel s η (z - y) * f₁ y) volume := by
      have hk_sm : AEStronglyMeasurable (fun y : E ↦ fracResolventKernel s η (z - y)) volume :=
        (integrable_fracResolventKernel
          hs_pos hs₁ hη).aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving
      refine (hf₁_int.norm.const_mul (K₁ * δ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s))).mono'
        (hk_sm.mul hf₁_int.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      by_cases hyU : y ∈ ball (0 : E) r₀
      · have hy_lt : ‖y‖ < r₀ := by simpa [mem_ball_zero_iff] using hyU
        have hzy : δ ≤ ‖z - y‖ := norm_sub_ge_of_mem_ball hx_rδ hy_lt hz
        rw [norm_mul, Real.norm_of_nonneg (fracResolventKernel_nonneg s η _)]
        refine mul_le_mul_of_nonneg_right
          ((htail_k (z - y) (norm_pos_iff.mp (hδ_pos.trans_le hzy))).trans ?_) (norm_nonneg _)
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ_pos hzy ?_) hK₁_pos.le
        linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
      · simp [f₁, hyU]
    have hint₂ := integrable_fracResolventKernel_mul_bdd hs_pos hs₁ hη
      hf₂_int.aestronglyMeasurable hf₂_bdd z
    rw [fracResolventConv_apply, fracResolventConv_apply, fracResolventConv_apply,
      ← integral_add hint₁ hint₂]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hf_sum : f y = f₁ y + f₂ y := by by_cases hyU : y ∈ ball (0 : E) r₀ <;> simp [f₁, f₂, hyU]
    dsimp only; rw [hf_sum, mul_add]
  have hw₁ := hasFDerivAt_fracResolventConv_indicator_ball hs_pos hs₁ hη hδ_pos hf₁_int hx_rδ
  have hw₂ := hasFDerivAt_fracResolventConv_bdd hs₀ hs₁ hN hη hf₂_int hf₂_bdd x
  have hint_f1 := integrable_smul_fderiv_fracResolventKernel_ball hs_pos hs₁ hη hδ_pos hf₁_int
    hx_rδ (mem_ball_self hδ_pos)
  have hint_f2 := integrable_smul_fderiv_fracResolventKernel_bdd hs₀ hs₁ hη
    hf₂_int.aestronglyMeasurable hf₂_bdd x
  refine ((hw₁.add hw₂).congr_of_eventuallyEq (eventually_nhds_iff.mpr ⟨ball x δ,
    hsplit_ball, isOpen_ball, mem_ball_self hδ_pos⟩)).congr_fderiv ?_
  rw [← integral_add hint_f1 hint_f2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hyU : y ∈ ball (0 : E) r₀
  · have h2 : (ball (0 : E) r₀)ᶜ.indicator f y = 0 := indicator_of_notMem (by simp [hyU]) _
    change (ball (0 : E) r₀).indicator f y • _ + f₂ y • _ = _
    rw [indicator_of_mem hyU, show f₂ y = 0 from h2, zero_smul, add_zero]
  · have h2 : (ball (0 : E) r₀)ᶜ.indicator f y = f y := indicator_of_mem (by simp [hyU]) _
    change (ball (0 : E) r₀).indicator f y • _ + f₂ y • _ = _
    rw [indicator_of_notMem hyU, show f₂ y = f y from h2, zero_smul, zero_add]

/-- Differentiability of `fracResolventConv s η f` at `x` under the hypotheses of
`hasFDerivAt_fracResolventConv_of_integrable`. -/
theorem differentiableAt_fracResolventConv_of_integrable {s η r₀ M : ℝ} (hs₀ : 1 / 2 < s)
    (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) {f : E → ℝ}
    (hf_int : Integrable f volume) (hf_bdd : ∀ᵐ y : E ∂volume, r₀ ≤ ‖y‖ → |f y| ≤ M)
    {x : E} (hx : r₀ < ‖x‖) :
    DifferentiableAt ℝ (fracResolventConv s η f) x :=
  (hasFDerivAt_fracResolventConv_of_integrable hs₀ hs₁ hN hη hf_int hf_bdd hx).differentiableAt

/-- Explicit integral formula for `fderiv ℝ (fracResolventConv s η f) x`. -/
theorem fderiv_fracResolventConv_of_integrable {s η r₀ M : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) {f : E → ℝ}
    (hf_int : Integrable f volume) (hf_bdd : ∀ᵐ y : E ∂volume, r₀ ≤ ‖y‖ → |f y| ≤ M)
    {x : E} (hx : r₀ < ‖x‖) :
    fderiv ℝ (fracResolventConv s η f) x =
      ∫ y : E, f y • fderiv ℝ (fracResolventKernel s η) (x - y) :=
  (hasFDerivAt_fracResolventConv_of_integrable hs₀ hs₁ hN hη hf_int hf_bdd hx).fderiv

/-- `C¹(E \ {0})` regularity: if `1 / 2 < s < 1`, `2 * s < dim E`, `η > 0`, `f ∈ L¹(E)`, and
`f` is essentially bounded outside every ball around `0`, then
`fderiv ℝ (fracResolventConv s η f)` is continuous on `{0}ᶜ`. -/
theorem continuousOn_fderiv_fracResolventConv_of_integrable {s η : ℝ} (hs₀ : 1 / 2 < s)
    (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) {f : E → ℝ}
    (hf_int : Integrable f volume)
    (hf_loc : ∀ r₀ : ℝ, 0 < r₀ → ∃ M : ℝ, ∀ᵐ y : E ∂volume, r₀ ≤ ‖y‖ → |f y| ≤ M) :
    ContinuousOn (fderiv ℝ (fracResolventConv s η f)) ({(0 : E)}ᶜ) := by
  have hs_pos : 0 < s := by linarith
  obtain ⟨K₁', hK₁'_pos, htail_dk⟩ :=
    exists_norm_fderiv_fracResolventKernel_tail_le (E := E) hs_pos hs₁ hη
  have hdk_meas := measurable_fderiv_fracResolventKernel (E := E) hs_pos hs₁ hη
  intro x₀ hx₀
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  set r₀ : ℝ := ‖x₀‖ / 4
  have hr₀_pos : 0 < r₀ := by positivity
  have hx₀_r : r₀ + 2 * r₀ ≤ ‖x₀‖ := by dsimp only [r₀]; linarith
  obtain ⟨M, hf_bdd⟩ := hf_loc r₀ hr₀_pos
  set f₁ : E → ℝ := (ball (0 : E) r₀).indicator f
  set f₂ : E → ℝ := (ball (0 : E) r₀)ᶜ.indicator f
  have hf₁_int : Integrable f₁ volume := hf_int.indicator measurableSet_ball
  have hf₂_int : Integrable f₂ volume := hf_int.indicator measurableSet_ball.compl
  have hf₂_bdd := ae_abs_indicator_compl_ball_le hf_bdd
  have hsplit : ∀ z ∈ ball x₀ r₀, fderiv ℝ (fracResolventConv s η f) z =
      (∫ y : E, f₁ y • fderiv ℝ (fracResolventKernel s η) (z - y)) +
        (∫ y : E, f₂ y • fderiv ℝ (fracResolventKernel s η) (z - y)) := fun z hz ↦ by
    have hz_gt : r₀ < ‖z‖ := by
      have hzx : ‖x₀ - z‖ < r₀ := by simpa [dist_eq_norm, norm_sub_rev] using hz
      linarith [norm_sub_norm_le x₀ z]
    have hfd := fderiv_fracResolventConv_of_integrable hs₀ hs₁ hN hη hf_int hf_bdd hz_gt
    have hint₁ := integrable_smul_fderiv_fracResolventKernel_ball hs_pos hs₁ hη hr₀_pos hf₁_int
      hx₀_r hz
    have hint₂ := integrable_smul_fderiv_fracResolventKernel_bdd hs₀ hs₁ hη
      hf₂_int.aestronglyMeasurable hf₂_bdd z
    rw [hfd, ← integral_add hint₁ hint₂]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hyU : y ∈ ball (0 : E) r₀
    · have h2 : (ball (0 : E) r₀)ᶜ.indicator f y = 0 := indicator_of_notMem (by simp [hyU]) _
      change _ = (ball (0 : E) r₀).indicator f y • _ + f₂ y • _
      rw [indicator_of_mem hyU, show f₂ y = 0 from h2, zero_smul, add_zero]
    · have h2 : (ball (0 : E) r₀)ᶜ.indicator f y = f y := indicator_of_mem (by simp [hyU]) _
      change _ = (ball (0 : E) r₀).indicator f y • _ + f₂ y • _
      rw [indicator_of_notMem hyU, show f₂ y = f y from h2, zero_smul, zero_add]
  have hcont₁ : ContinuousAt
      (fun z : E ↦ ∫ y : E, f₁ y • fderiv ℝ (fracResolventKernel s η) (z - y)) x₀ := by
    refine continuousAt_of_dominated
      (bound := fun y : E ↦ K₁' * r₀ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s - 1) * ‖f₁ y‖)
      ?_ ?_ (hf₁_int.norm.const_mul _) ?_
    · filter_upwards with z
      exact hf₁_int.aestronglyMeasurable.smul
        ((hdk_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    · filter_upwards [ball_mem_nhds x₀ hr₀_pos] with z hz
      exact .of_forall
        (norm_indicator_ball_smul_fderiv_le hs_pos hK₁'_pos.le hr₀_pos htail_dk hx₀_r hz)
    · filter_upwards with y
      by_cases hyU : y ∈ ball (0 : E) r₀
      · have hy_lt : ‖y‖ < r₀ := by simpa [mem_ball_zero_iff] using hyU
        have hxy : x₀ - y ≠ 0 := norm_pos_iff.mp
          (hr₀_pos.trans_le (norm_sub_ge_of_mem_ball hx₀_r hy_lt (mem_ball_self hr₀_pos)))
        have hsub : ContinuousAt (fun z : E ↦ z - y) x₀ := continuousAt_id.sub continuousAt_const
        have hker : ContinuousAt (fderiv ℝ (fracResolventKernel s η)) (x₀ - y) :=
          (continuousOn_fderiv_fracResolventKernel hs_pos hs₁ hη).continuousAt
            (isOpen_ne.mem_nhds hxy)
        have hcomp : ContinuousAt (fun z : E ↦ fderiv ℝ (fracResolventKernel s η) (z - y)) x₀ :=
          ContinuousAt.comp (f := fun z : E ↦ z - y) hker hsub
        exact (continuousAt_const (y := f₁ y)).smul hcomp
      · simp [f₁, hyU, continuousAt_const]
  have hcont₂ : ContinuousAt
      (fun z : E ↦ ∫ y : E, f₂ y • fderiv ℝ (fracResolventKernel s η) (z - y)) x₀ :=
    (continuous_integral_smul_fderiv_fracResolventKernel hs₀ hs₁ hη
      hf₂_int.aestronglyMeasurable hf₂_bdd).continuousAt
  exact ((hcont₁.add hcont₂).congr (eventually_nhds_iff.mpr ⟨ball x₀ r₀,
    fun z hz ↦ (hsplit z hz).symm, isOpen_ball, mem_ball_self hr₀_pos⟩)).continuousWithinAt

/-- **Exterior `O(‖x‖^{-N - 1})` gradient decay for `fracResolventConv s η f`**:
if `1 / 2 < s < 1`, `2 * s < dim E`, `0 < η`, `f ∈ L¹(E)`, and
`|f y| ≤ C_f * ‖y‖ ^ (-N - 1)` a.e. for `r₀ ≤ ‖y‖` (`r₀ > 0`), then there exists `C > 0` such
that for every `x : E` with `2 * r₀ ≤ ‖x‖`, `fracResolventConv s η f` is differentiable at `x`
and `‖fderiv ℝ (fracResolventConv s η f) x‖ ≤ C * ‖x‖ ^ (-N - 1)`. -/
theorem exists_norm_fderiv_fracResolventConv_le_rpow {s η r₀ C_f : ℝ} (hs₀ : 1 / 2 < s)
    (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) (hr₀ : 0 < r₀)
    {f : E → ℝ} (hf_int : Integrable f volume)
    (hf_decay : ∀ᵐ y : E ∂volume, r₀ ≤ ‖y‖ →
      |f y| ≤ C_f * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ) - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, 2 * r₀ ≤ ‖x‖ →
      DifferentiableAt ℝ (fracResolventConv s η f) x ∧
        ‖fderiv ℝ (fracResolventConv s η f) x‖ ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 1) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hs_pos : 0 < s := by linarith
  obtain ⟨K₁', hK₁'_pos, htail_dk⟩ :=
    exists_norm_fderiv_fracResolventKernel_tail_le (E := E) hs_pos hs₁ hη
  have hdk_int := integrable_fderiv_fracResolventKernel (E := E) hs₀ hs₁ hη
  set M_f : ℝ := max C_f 0 * r₀ ^ (-N - 1)
  have hf_bdd : ∀ᵐ y : E ∂volume, r₀ ≤ ‖y‖ → |f y| ≤ M_f := by
    filter_upwards [hf_decay] with y hy hy_ge
    refine (hy hy_ge).trans ?_
    calc C_f * ‖y‖ ^ (-N - 1)
        ≤ max C_f 0 * ‖y‖ ^ (-N - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left C_f 0) (Real.rpow_nonneg (norm_nonneg y) _)
      _ ≤ M_f := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hr₀ hy_ge (by linarith)) (le_max_right C_f 0)
  set C₁ : ℝ := K₁' * (2 : ℝ) ^ (N + 2 * s + 1) * (2 * r₀) ^ (-2 * s) * (∫ y : E, |f y|)
  set C₂ : ℝ := max C_f 0 * (2 : ℝ) ^ (N + 1) * (∫ u : E, ‖fderiv ℝ (fracResolventKernel s η) u‖)
  refine ⟨C₁ + C₂ + 1, by positivity, fun x hx ↦ ?_⟩
  have hx_gt : r₀ < ‖x‖ := by linarith
  refine ⟨differentiableAt_fracResolventConv_of_integrable hs₀ hs₁ hN hη hf_int hf_bdd hx_gt,
    ?_⟩
  rw [fderiv_fracResolventConv_of_integrable hs₀ hs₁ hN hη hf_int hf_bdd hx_gt]
  set S : Set E := closedBall (0 : E) (‖x‖ / 2)
  have hS_meas : MeasurableSet S := isClosed_closedBall.measurableSet
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx2_pos : 0 < ‖x‖ / 2 := half_pos hx_pos
  have hint_norm : Integrable (fun y : E ↦ ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖)
      volume := by
    set δ : ℝ := (‖x‖ - r₀) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hx_gt)
    have hint₁ := (integrable_smul_fderiv_fracResolventKernel_ball (r₀ := r₀) (x₀ := x)
      hs_pos hs₁ hη hδ_pos (hf_int.indicator measurableSet_ball)
      (by dsimp only [δ]; linarith) (mem_ball_self hδ_pos)).norm
    have hf₂_bdd : ∀ᵐ y : E ∂volume, |(ball (0 : E) r₀)ᶜ.indicator f y| ≤ M_f := by
      filter_upwards [hf_bdd] with y hy
      by_cases hyU : y ∈ ball (0 : E) r₀
      · simp only [mem_compl_iff, hyU, not_true_eq_false, not_false_eq_true,
          indicator_of_notMem, abs_zero]
        positivity
      · have hy_ge : r₀ ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hyU
        simpa [hyU] using hy hy_ge
    have hint₂ := (integrable_smul_fderiv_fracResolventKernel_bdd hs₀ hs₁ hη
      (hf_int.indicator measurableSet_ball.compl).aestronglyMeasurable hf₂_bdd x).norm
    refine (hint₁.add hint₂).congr (.of_forall fun y ↦ ?_)
    by_cases hyU : y ∈ ball (0 : E) r₀ <;> simp [hyU, norm_smul]
  have hnorm_le : ‖∫ y : E, f y • fderiv ℝ (fracResolventKernel s η) (x - y)‖ ≤
      (∫ y in S, ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖) +
        (∫ y in Sᶜ, ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖) := by
    calc ‖∫ y : E, f y • fderiv ℝ (fracResolventKernel s η) (x - y)‖
        ≤ ∫ y : E, ‖f y • fderiv ℝ (fracResolventKernel s η) (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y : E, ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖ :=
          integral_congr_ae (.of_forall fun y ↦ norm_smul _ _)
      _ = _ := (integral_add_compl hS_meas hint_norm).symm
  have hI1 : ∫ y in S, ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖ ≤
      C₁ * ‖x‖ ^ (-N - 1) := by
    have hbd_S : ∀ y ∈ S, ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖ ≤
        K₁' * (2 : ℝ) ^ (N + 2 * s + 1) * (2 * r₀) ^ (-2 * s) * ‖x‖ ^ (-N - 1) * |f y| :=
      fun y hy ↦ by
        have hy_le : ‖y‖ ≤ ‖x‖ / 2 := by simpa [S, mem_closedBall_zero_iff] using hy
        have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
        have hpow_xy : ‖x - y‖ ^ (-N - 2 * s - 1) ≤
            (2 : ℝ) ^ (N + 2 * s + 1) * ‖x‖ ^ (-N - 2 * s - 1) := by
          calc ‖x - y‖ ^ (-N - 2 * s - 1)
              ≤ (‖x‖ / 2) ^ (-N - 2 * s - 1) :=
                Real.rpow_le_rpow_of_nonpos hx2_pos hxy (by linarith)
            _ = (2 : ℝ) ^ (N + 2 * s + 1) * ‖x‖ ^ (-N - 2 * s - 1) := by
                rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num),
                  Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
                  show -(-N - 2 * s - 1) = N + 2 * s + 1 by ring, mul_comm]
        have hpow_x : ‖x‖ ^ (-N - 2 * s - 1) ≤ (2 * r₀) ^ (-2 * s) * ‖x‖ ^ (-N - 1) := by
          have h1 : ‖x‖ ^ (-2 * s) ≤ (2 * r₀) ^ (-2 * s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
          calc ‖x‖ ^ (-N - 2 * s - 1)
              = ‖x‖ ^ (-2 * s) * ‖x‖ ^ (-N - 1) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
            _ ≤ (2 * r₀) ^ (-2 * s) * ‖x‖ ^ (-N - 1) :=
                mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _)
        have hK_le : ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖ ≤
            K₁' * (2 : ℝ) ^ (N + 2 * s + 1) * (2 * r₀) ^ (-2 * s) * ‖x‖ ^ (-N - 1) := by
          calc ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖
              ≤ K₁' * ‖x - y‖ ^ (-N - 2 * s - 1) :=
                htail_dk (x - y) (norm_pos_iff.mp (hx2_pos.trans_le hxy))
            _ ≤ K₁' * ((2 : ℝ) ^ (N + 2 * s + 1) * ((2 * r₀) ^ (-2 * s) * ‖x‖ ^ (-N - 1))) :=
                mul_le_mul_of_nonneg_left (hpow_xy.trans (mul_le_mul_of_nonneg_left hpow_x
                  (by positivity))) hK₁'_pos.le
            _ = _ := by ring
        rw [Real.norm_eq_abs]
        calc |f y| * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖
            ≤ |f y| * (K₁' * (2 : ℝ) ^ (N + 2 * s + 1) * (2 * r₀) ^ (-2 * s) *
                ‖x‖ ^ (-N - 1)) := mul_le_mul_of_nonneg_left hK_le (abs_nonneg _)
          _ = _ := by ring
    calc ∫ y in S, ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖
        ≤ ∫ y in S, K₁' * (2 : ℝ) ^ (N + 2 * s + 1) * (2 * r₀) ^ (-2 * s) *
            ‖x‖ ^ (-N - 1) * |f y| :=
          setIntegral_mono_on hint_norm.integrableOn (hf_int.norm.integrableOn.const_mul _)
            hS_meas hbd_S
      _ ≤ ∫ y : E, K₁' * (2 : ℝ) ^ (N + 2 * s + 1) * (2 * r₀) ^ (-2 * s) *
            ‖x‖ ^ (-N - 1) * |f y| :=
          setIntegral_le_integral (hf_int.norm.const_mul _)
            (.of_forall fun y ↦ mul_nonneg (by positivity) (abs_nonneg _))
      _ = C₁ * ‖x‖ ^ (-N - 1) := by rw [integral_const_mul]; dsimp only [C₁]; ring
  have hI2 : ∫ y in Sᶜ, ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖ ≤
      C₂ * ‖x‖ ^ (-N - 1) := by
    have hbd_Sc : ∀ᵐ y ∂(volume.restrict Sᶜ),
        ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖ ≤
          max C_f 0 * (2 : ℝ) ^ (N + 1) * ‖x‖ ^ (-N - 1) *
            ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖ := by
      filter_upwards [ae_restrict_mem hS_meas.compl, ae_restrict_of_ae hf_decay]
        with y hy_mem hy_dec
      have hy_gt : ‖x‖ / 2 < ‖y‖ := by simpa [S, mem_closedBall_zero_iff, not_le] using hy_mem
      have hpow_y : ‖y‖ ^ (-N - 1) ≤ (2 : ℝ) ^ (N + 1) * ‖x‖ ^ (-N - 1) := by
        calc ‖y‖ ^ (-N - 1)
            ≤ (‖x‖ / 2) ^ (-N - 1) := Real.rpow_le_rpow_of_nonpos hx2_pos hy_gt.le (by linarith)
          _ = (2 : ℝ) ^ (N + 1) * ‖x‖ ^ (-N - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
                show -(-N - 1) = N + 1 by ring, mul_comm]
      have hf_y : ‖f y‖ ≤ max C_f 0 * (2 : ℝ) ^ (N + 1) * ‖x‖ ^ (-N - 1) := by
        rw [Real.norm_eq_abs]
        calc |f y| ≤ C_f * ‖y‖ ^ (-N - 1) := hy_dec (by linarith)
          _ ≤ max C_f 0 * ‖y‖ ^ (-N - 1) :=
              mul_le_mul_of_nonneg_right (le_max_left C_f 0) (Real.rpow_nonneg (norm_nonneg y) _)
          _ ≤ max C_f 0 * ((2 : ℝ) ^ (N + 1) * ‖x‖ ^ (-N - 1)) :=
              mul_le_mul_of_nonneg_left hpow_y (le_max_right C_f 0)
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_right hf_y (norm_nonneg _)
    calc ∫ y in Sᶜ, ‖f y‖ * ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖
        ≤ ∫ y in Sᶜ, max C_f 0 * (2 : ℝ) ^ (N + 1) * ‖x‖ ^ (-N - 1) *
            ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖ :=
          integral_mono_ae hint_norm.integrableOn
            ((hdk_int.comp_sub_left x).norm.integrableOn.const_mul _) hbd_Sc
      _ ≤ ∫ y : E, max C_f 0 * (2 : ℝ) ^ (N + 1) * ‖x‖ ^ (-N - 1) *
            ‖fderiv ℝ (fracResolventKernel s η) (x - y)‖ :=
          setIntegral_le_integral ((hdk_int.comp_sub_left x).norm.const_mul _)
            (.of_forall fun y ↦ mul_nonneg (by positivity) (norm_nonneg _))
      _ = C₂ * ‖x‖ ^ (-N - 1) := by
          rw [integral_const_mul, integral_sub_left_eq_self
            (fun u : E ↦ ‖fderiv ℝ (fracResolventKernel s η) u‖) volume x]
          dsimp only [C₂]; ring
  calc ‖∫ y : E, f y • fderiv ℝ (fracResolventKernel s η) (x - y)‖
      ≤ C₁ * ‖x‖ ^ (-N - 1) + C₂ * ‖x‖ ^ (-N - 1) := by linarith
    _ ≤ (C₁ + C₂ + 1) * ‖x‖ ^ (-N - 1) := by
        have hxn : 0 ≤ ‖x‖ ^ (-N - 1) := Real.rpow_nonneg hx_pos.le _
        nlinarith

end ConvGrad

end TauCeti.RealFracSobolev
