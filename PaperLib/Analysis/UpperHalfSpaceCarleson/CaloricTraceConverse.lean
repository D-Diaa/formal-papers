module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricTrace

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Converse Caloric Carleson–Campanato Bound for Heat Extensions (`-1 < α < 1`)

This module proves the converse Campanato seminorm bound of Theorem 3(i)
(`\label{thm:uhc-caloric-trace}`(i)) on an arbitrary nontrivial finite-dimensional real inner
product space `E` for `α ∈ (-1, 1)`:

* Given a locally `L²` function `f : E → ℝ` with algebraic tail integrability
  `∫_E (1 + ‖y‖)^{-(n + 1)} |f(y)| dy < ∞`, the polarized caloric Littlewood–Paley pairing against
  zero-mean `L²` test functions supported in a ball `B(x₀, r)` extends from `L²` to `f` via radial
  truncation and dominated convergence.
* Splitting `E × (0, ∞)` into the Carleson box `B(x₀, 2r) × (0, 4r²)` (bounded by Cauchy–Schwarz
  and the `L²` Littlewood–Paley identity) and its exterior (bounded by the caloric interior
  gradient estimate and zero-mean Gaussian Hessian cancellation) yields
  `squareCampanatoSeminorm α f ≤ ENNReal.ofReal C * caloricCarlesonSeminorm α (heatExtension f)`.

Boundary trace existence and the full `iff` characterization are completed in the companion module
`PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricTraceExistence`.

## Main declarations

* `MeasureTheory.squareCampanatoSeminorm_le_caloricCarlesonSeminorm_heatExtension`: converse
  Campanato seminorm bound for heat extensions (`-1 < α < 1`).
* `MeasureTheory.memSquareCampanato_of_memCaloricCarleson_heatExtension`: converse Campanato
  membership for heat extensions (`-1 < α < 1`).
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Converse Campanato Bound for Heat Extensions (`-1 < α < 1`) -/

section CaloricTraceConverseBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Polarized Littlewood–Paley pairing between a tail-integrable locally `L²` function `f` and a
mean-zero `L²` test function `φ` supported in `ball x₀ r`:
`(1 / 2) ∫_E f(x) φ(x) dx = ∫_{E × (0, ∞)} ⟪∇_x e^{tΔ} f(x), ∇_x e^{tΔ} φ(x)⟫ dt dx`. -/
private lemma integral_mul_eq_two_mul_integral_inner_gradient_heatExtension [Nontrivial E]
    {f φ : E → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_loc2 : ∀ (x₀ : E) (R : ℝ), MemLp f 2 (volume.restrict (ball x₀ R)))
    (hf_tail : Integrable (fun y : E ↦
      (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (hφ : MemLp φ 2 volume) (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hsupp : ∀ y ∉ ball x₀ r, φ y = 0) (hmean : ∫ y : E, φ y = 0) :
    Integrable (fun p : E × ℝ ↦
        ⟪∇ (fun y ↦ heatExtension f y p.2) p.1, ∇ (fun y ↦ heatExtension φ y p.2) p.1⟫_ℝ)
      ((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) ∧
    (1 / 2 : ℝ) * ∫ x : E, f x * φ x =
      ∫ p : E × ℝ,
        ⟪∇ (fun y ↦ heatExtension f y p.2) p.1, ∇ (fun y ↦ heatExtension φ y p.2) p.1⟫_ℝ
        ∂((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set μ : Measure (E × ℝ) := (volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))
  have hμ_eq : μ = (volume.prod volume).restrict (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    dsimp only [μ]; rw [← Measure.prod_restrict, Measure.restrict_univ]
  set Q : Set (E × ℝ) := ball x₀ (2 * r) ×ˢ Ioo (0 : ℝ) (4 * r ^ 2)
  have hQ_meas : MeasurableSet Q := measurableSet_ball.prod measurableSet_Ioo
  set g_near : E → ℝ := (ball x₀ (4 * r)).indicator f
  set g_far : E → ℝ := (ball x₀ (4 * r))ᶜ.indicator f
  have hnear_mem2 : MemLp g_near 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (hf_loc2 x₀ (4 * r))
  have hnear_tail := integrable_algebraic_tail_of_memLp_two hnear_mem2
  have hfar_meas : AEStronglyMeasurable g_far volume :=
    hf_meas.indicator measurableSet_ball.compl
  have hfar_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |g_far y|) volume := by
    refine hf_tail.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul hfar_meas.norm)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    by_cases hy : y ∈ (ball x₀ (4 * r))ᶜ <;> simp [g_far, hy]
  set g_seq : ℕ → E → ℝ := fun k ↦ (ball x₀ (4 * r + (k : ℝ)) \ ball x₀ (4 * r)).indicator f
  have hg_mem2 (k : ℕ) : MemLp (g_seq k) 2 volume := by
    have h1 : MemLp f 2 (volume.restrict (ball x₀ (4 * r + (k : ℝ)) \ ball x₀ (4 * r))) :=
      (hf_loc2 x₀ (4 * r + (k : ℝ))).mono_measure
        (Measure.restrict_mono (Set.sdiff_subset (t := ball x₀ (4 * r))) le_rfl)
    exact (memLp_indicator_iff_restrict
      (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet).mpr h1
  have hnear_int := integrable_inner_gradient_heatExtension hnear_mem2 hφ
  have hnear_id : (1 / 2 : ℝ) * ∫ x : E, f x * φ x =
      ∫ p : E × ℝ,
        ⟪∇ (fun y ↦ heatExtension g_near y p.2) p.1, ∇ (fun y ↦ heatExtension φ y p.2) p.1⟫_ℝ
        ∂μ := by
    have h1 := integral_inner_gradient_heatExtension hnear_mem2 hφ
    rw [← integral_prod _ hnear_int] at h1
    rw [h1]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball x₀ r
    · have hx4 : x ∈ ball x₀ (4 * r) := ball_subset_ball (by linarith) hx
      simp [g_near, hx4]
    · simp [hsupp x hx]
  have hg_zero (k : ℕ) :
      ∫ p : E × ℝ,
        ⟪∇ (fun y ↦ heatExtension (g_seq k) y p.2) p.1, ∇ (fun y ↦ heatExtension φ y p.2) p.1⟫_ℝ
        ∂μ = 0 := by
    have h1 := integral_inner_gradient_heatExtension (hg_mem2 k) hφ
    rw [← integral_prod _ (integrable_inner_gradient_heatExtension (hg_mem2 k) hφ)] at h1
    rw [h1]
    have hprod_zero : (fun x : E ↦ g_seq k x * φ x) = fun _ ↦ (0 : ℝ) := by
      ext x
      by_cases hx : x ∈ ball x₀ r
      · have hx4 : x ∈ ball x₀ (4 * r) := ball_subset_ball (by linarith) hx
        simp [g_seq, hx4]
      · simp [hsupp x hx]
    rw [hprod_zero, integral_zero, mul_zero]
  have hfar_tail_x0 : IntegrableOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1)) * |f y|)
      (ball x₀ (4 * r))ᶜ volume := by
    set M : ℝ := (1 + ‖x₀‖ + 4 * r) / (4 * r)
    have hM : 0 < M := by positivity
    have hcont_w : ContinuousOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1))) (ball x₀ (4 * r))ᶜ :=
      ((continuous_id.sub continuous_const).norm.continuousOn.rpow_const fun y hy ↦
        Or.inl <| by
          have hge : 4 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
          change ‖y - x₀‖ ≠ 0; linarith)
    refine ((hf_tail.const_mul (M ^ (n + 1))).integrableOn).mono'
      ((hcont_w.aestronglyMeasurable measurableSet_ball.compl).mul hf_meas.restrict.norm)
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ ?_)
    have hy4r : 4 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
    have h1y : 1 + ‖y‖ ≤ M * ‖y - x₀‖ := by
      have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add y x₀
      have hM1 : 1 ≤ M := (one_le_div (by positivity)).mpr (by linarith [norm_nonneg x₀])
      have hMr : 1 + ‖x₀‖ + 4 * r = M * (4 * r) := (div_mul_cancel₀ _ (by positivity)).symm
      nlinarith [norm_nonneg (y - x₀)]
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hM).mpr h1y)
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hM.le,
      ← Real.rpow_neg hM.le, neg_neg]
  obtain ⟨C_d, hC_d, hbd_d⟩ := exists_norm_fderiv_heatKernel_le_rpow (E := E)
  obtain ⟨C_m, hC_m, hbd_m⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) 1
  obtain ⟨C_zm, hC_zm, hbd_zm⟩ := exists_norm_gradient_heatExtension_zero_mean_le (E := E)
  obtain ⟨C_ton, hC_ton, hbd_ton⟩ := exists_lintegral_heatKernel_mul_parabolic_weight_le (E := E)
  set I_far : ℝ := ∫ y in (ball x₀ (4 * r))ᶜ, ‖y - x₀‖ ^ (-(n + 1)) * |f y|
  set I_φ : ℝ := ∫ y in ball x₀ r, |φ y|
  have hIφ_nn : 0 ≤ I_φ := setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _
  have hfar_abs_tail : Integrable (fun y : E ↦
      (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |(|g_far y|)|) volume :=
    hfar_tail.congr (.of_forall fun y ↦ by dsimp only; rw [abs_abs])
  have hgrad_Q (h : E → ℝ) (hh_meas : AEStronglyMeasurable h volume)
      (hh_le : ∀ y : E, |h y| ≤ |g_far y|) (x : E) (hx : x ∈ ball x₀ (2 * r)) {t : ℝ}
      (ht : 0 < t) :
      ‖∇ (fun z ↦ heatExtension h z t) x‖ ≤ C_d * (2 : ℝ) ^ (n + 1) * I_far := by
    have hh_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |h y|) volume :=
      hfar_tail.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
        Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul hh_meas.norm)
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hh_le y) (Real.rpow_nonneg (by positivity) _))
    have hfd := hasFDerivAt_heatExtension_spatial_of_tail hh_meas hh_tail x ht
    rw [gradient, LinearIsometryEquiv.norm_map, hfd.2.fderiv]
    calc ‖∫ y : E, h y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖
      _ ≤ ∫ y : E, ‖h y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y in (ball x₀ (4 * r))ᶜ,
            |h y| * ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ := by
          rw [← integral_indicator measurableSet_ball.compl]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ (ball x₀ (4 * r))ᶜ
          · simp [hy, norm_smul]
          · have h0 : h y = 0 := abs_eq_zero.mp (le_antisymm
              ((hh_le y).trans (by simp [g_far, hy])) (abs_nonneg _))
            simp [hy, h0]
      _ ≤ ∫ y in (ball x₀ (4 * r))ᶜ,
            (C_d * (2 : ℝ) ^ (n + 1)) * (‖y - x₀‖ ^ (-(n + 1)) * |f y|) := by
          refine setIntegral_mono_on ?_ (hfar_tail_x0.const_mul _) measurableSet_ball.compl
            fun y hy ↦ ?_
          · exact hfd.1.norm.integrableOn.congr_fun (fun y _ ↦ by simp [norm_smul])
              measurableSet_ball.compl
          · have hy4r : 4 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
            have hx2r : ‖x - x₀‖ < 2 * r := mem_ball_iff_norm.mp hx
            have hlow : (1 / 2 : ℝ) * ‖y - x₀‖ ≤ ‖x - y‖ := by
              have htri := norm_le_norm_sub_add (y - x₀) (x - x₀)
              rw [show y - x₀ - (x - x₀) = y - x by abel, norm_sub_rev y x] at htri
              linarith
            have hxy_ne : x - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
            have hker : ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ ≤
                C_d * (2 : ℝ) ^ (n + 1) * ‖y - x₀‖ ^ (-(n + 1)) := by
              refine (hbd_d ht hxy_ne).trans ?_
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ hC_d.le
              refine (Real.rpow_le_rpow_of_nonpos (by linarith) hlow
                (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
              rw [Real.mul_rpow (by positivity) (by positivity), one_div,
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
            have hhy : |h y| ≤ |f y| := (hh_le y).trans_eq (by simp [g_far, hy])
            calc |h y| * ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖
              _ ≤ |f y| * (C_d * (2 : ℝ) ^ (n + 1) * ‖y - x₀‖ ^ (-(n + 1))) :=
                  mul_le_mul hhy hker (norm_nonneg _) (abs_nonneg _)
              _ = _ := by ring
      _ = C_d * (2 : ℝ) ^ (n + 1) * I_far := integral_const_mul _ _
  have hgrad_all (h : E → ℝ) (hh_meas : AEStronglyMeasurable h volume)
      (hh_le : ∀ y : E, |h y| ≤ |g_far y|) (x : E) {t : ℝ} (ht : 0 < t) :
      ‖∇ (fun z ↦ heatExtension h z t) x‖ ≤
        C_m * t ^ (-1 / 2 : ℝ) * ∫ y : E, TauCeti.heatKernel (2 * t) (x - y) * |g_far y| := by
    have hh_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |h y|) volume :=
      hfar_tail.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
        Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul hh_meas.norm)
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hh_le y) (Real.rpow_nonneg (by positivity) _))
    have hfd := hasFDerivAt_heatExtension_spatial_of_tail hh_meas hh_tail x ht
    have hK2_int : Integrable (fun y : E ↦ TauCeti.heatKernel (2 * t) (x - y) * |g_far y|) volume :=
      integrable_heatKernel_mul_of_tail hfar_meas.norm hfar_abs_tail x (by positivity)
    rw [gradient, LinearIsometryEquiv.norm_map, hfd.2.fderiv]
    calc ‖∫ y : E, h y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖
      _ ≤ ∫ y : E, ‖h y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, (C_m * t ^ (-1 / 2 : ℝ)) *
            (TauCeti.heatKernel (2 * t) (x - y) * |g_far y|) := by
          refine integral_mono hfd.1.norm (hK2_int.const_mul _) fun y ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have h1 := hbd_m t ht (x - y)
          rw [norm_iteratedFDeriv_one, Nat.cast_one] at h1
          calc |h y| * ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖
            _ ≤ |g_far y| * (C_m * t ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * t) (x - y)) :=
                mul_le_mul (hh_le y) h1 (norm_nonneg _) (abs_nonneg _)
            _ = _ := by ring
      _ = _ := integral_const_mul _ _
  set B_Q : E × ℝ → ℝ :=
    Q.indicator fun p ↦
      (C_d * (2 : ℝ) ^ (n + 1) * I_far) * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖
  set B_ext : E × ℝ → ℝ := fun p ↦
    (C_zm * r * I_φ * C_m) * (p.2 ^ (-1 / 2 : ℝ) *
      (∫ y : E, TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y|) *
      (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2)))
  have hB_Q_int : Integrable B_Q μ := by
    have hφ_int := integrable_spatialGradNormSq_heatExtension hφ
    have hnorm_meas : AEStronglyMeasurable
        (fun p : E × ℝ ↦ ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖) μ :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable).congr
        (.of_forall fun p ↦ by
          dsimp only; rw [spatialGradNormSq_eq_norm_gradient_sq, Real.sqrt_sq (norm_nonneg _)])
    have hQ_fin : μ Q < ⊤ := by
      dsimp only [μ, Q]
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero]
      exact ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (μ.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
    have hnorm_on : IntegrableOn (fun p : E × ℝ ↦ ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖) Q μ := by
      have hmem2 : MemLp (fun p : E × ℝ ↦ ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖) 2
          (μ.restrict Q) := by
        refine (memLp_two_iff_integrable_sq_norm hnorm_meas.restrict).mpr ?_
        exact hφ_int.integrableOn.congr (.of_forall fun p ↦ by
          dsimp only; rw [spatialGradNormSq_eq_norm_gradient_sq,
            Real.norm_of_nonneg (norm_nonneg _)])
      exact hmem2.integrable one_le_two
    exact IntegrableOn.integrable_indicator (hnorm_on.const_mul _) hQ_meas
  have hB_ext_int : Integrable B_ext μ := by
    have hconv_meas : AEStronglyMeasurable
        (fun p : E × ℝ ↦ ∫ y : E, TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y|) μ := by
      have hcal := isCaloricOnUpperHalfSpace_heatExtension_of_tail hfar_meas.norm hfar_abs_tail
      have hcont : ContinuousOn (fun p : E × ℝ ↦ heatExtension (fun y ↦ |g_far y|) p.1 (2 * p.2))
          (Set.univ ×ˢ Ioi (0 : ℝ)) :=
        hcal.1.continuousOn.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_fst.prodMk (continuous_const.mul continuous_snd))).continuousOn
          fun p hp ↦ show 0 < 2 * p.2 from mul_pos two_pos hp.2
      rw [hμ_eq]
      exact (hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)).congr
        (.of_forall fun _ ↦ rfl)
    have hwt_meas : AEStronglyMeasurable
        (fun p : E × ℝ ↦ p.2 ^ (-1 / 2 : ℝ) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2))) μ := by
      have ht_c : ContinuousOn (fun p : E × ℝ ↦ p.2 ^ (-1 / 2 : ℝ)) (Set.univ ×ˢ Ioi (0 : ℝ)) :=
        continuousOn_snd.rpow_const fun p hp ↦ Or.inl hp.2.ne'
      have hden_c : ContinuousOn (fun p : E × ℝ ↦ ‖p.1 - x₀‖ + Real.sqrt p.2)
          (Set.univ ×ˢ Ioi (0 : ℝ)) :=
        ((continuous_fst.sub continuous_const).norm.add
          (Real.continuous_sqrt.comp continuous_snd)).continuousOn
      have hcont : ContinuousOn
          (fun p : E × ℝ ↦ p.2 ^ (-1 / 2 : ℝ) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2)))
          (Set.univ ×ˢ Ioi (0 : ℝ)) :=
        ht_c.mul (hden_c.rpow_const fun p hp ↦ Or.inl
          (add_pos_of_nonneg_of_pos (norm_nonneg (p.1 - x₀)) (Real.sqrt_pos.mpr hp.2)).ne')
      rw [hμ_eq]
      exact hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
    have hB_meas : AEStronglyMeasurable B_ext μ := by
      have heq : B_ext = fun p ↦ (C_zm * r * I_φ * C_m) *
          ((p.2 ^ (-1 / 2 : ℝ) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2))) *
            (∫ y : E, TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y|)) := by
        ext p; dsimp only [B_ext]; ring
      rw [heq]; exact (hwt_meas.mul hconv_meas).const_mul _
    refine ⟨hB_meas, ?_⟩
    have hB_nn : ∀ᵐ p ∂μ, 0 ≤ B_ext p := by
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
      dsimp only [B_ext]
      have ht0 : 0 < p.2 := hp.2
      have hint_nn : 0 ≤ ∫ y : E, TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y| :=
        integral_nonneg fun y ↦ mul_nonneg (TauCeti.heatKernel_pos (mul_pos two_pos ht0) _).le
          (abs_nonneg _)
      exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hint_nn)
          (Real.rpow_nonneg (by positivity) _))
    rw [hasFiniteIntegral_iff_ofReal hB_nn]
    set J : (E × ℝ) × E → ℝ := fun q ↦
      q.1.2 ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * q.1.2) (q.1.1 - q.2) *
        (‖q.1.1 - x₀‖ + Real.sqrt q.1.2) ^ (-(n + 2)) * |g_far q.2|
    have hJ_meas : AEMeasurable (fun q : (E × ℝ) × E ↦ ENNReal.ofReal (J q)) (μ.prod volume) := by
      have hcont_ker : ContinuousOn (fun q : (E × ℝ) × E ↦
          q.1.2 ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * q.1.2) (q.1.1 - q.2) *
            (‖q.1.1 - x₀‖ + Real.sqrt q.1.2) ^ (-(n + 2)))
          ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) := by
        have hK_c : ContinuousOn (fun q : (E × ℝ) × E ↦
            TauCeti.heatKernel (2 * q.1.2) (q.1.1 - q.2))
            ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) := by
          have h1 : ContinuousOn (fun q : (E × ℝ) × E ↦
              (4 * Real.pi * (2 * q.1.2)) ^ (-n / 2) *
                Real.exp (-‖q.1.1 - q.2‖ ^ 2 / (4 * (2 * q.1.2))))
              ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) := by
            have hbase : ContinuousOn (fun q : (E × ℝ) × E ↦ 4 * Real.pi * (2 * q.1.2))
                ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) :=
              (continuous_const.mul (continuous_const.mul
                (continuous_snd.comp continuous_fst))).continuousOn
            have hnum : ContinuousOn (fun q : (E × ℝ) × E ↦ -‖q.1.1 - q.2‖ ^ 2)
                ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) :=
              ((((continuous_fst.comp continuous_fst).sub
                continuous_snd).norm.pow 2).neg).continuousOn
            have hden : ContinuousOn (fun q : (E × ℝ) × E ↦ 4 * (2 * q.1.2))
                ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) :=
              (continuous_const.mul (continuous_const.mul
                (continuous_snd.comp continuous_fst))).continuousOn
            refine (hbase.rpow_const fun q hq ↦ Or.inl
              (mul_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos two_pos hq.1.2)).ne').mul ?_
            exact Real.continuous_exp.comp_continuousOn
              (hnum.div hden fun q hq ↦ (mul_pos (by norm_num) (mul_pos two_pos hq.1.2)).ne')
          exact h1.congr fun q _ ↦ TauCeti.heatKernel_apply (2 * q.1.2) (q.1.1 - q.2)
        have ht_c : ContinuousOn (fun q : (E × ℝ) × E ↦ q.1.2)
            ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) :=
          (continuous_snd.comp continuous_fst).continuousOn
        have hden_c : ContinuousOn (fun q : (E × ℝ) × E ↦ ‖q.1.1 - x₀‖ + Real.sqrt q.1.2)
            ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) :=
          (((continuous_fst.comp continuous_fst).sub continuous_const).norm.add
            (Real.continuous_sqrt.comp (continuous_snd.comp continuous_fst))).continuousOn
        refine ((ht_c.rpow_const fun q hq ↦ Or.inl hq.1.2.ne').mul hK_c).mul
          (hden_c.rpow_const fun q hq ↦ Or.inl ?_)
        have hst : 0 < Real.sqrt q.1.2 := Real.sqrt_pos.mpr hq.1.2
        linarith [norm_nonneg (q.1.1 - x₀)]
      have hμv_eq : μ.prod (volume : Measure E) =
          ((volume.prod volume).prod volume).restrict ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ) := by
        rw [hμ_eq]
        conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure E))]
        rw [Measure.prod_restrict, Measure.restrict_univ]
      rw [hμv_eq]
      have h1 := hcont_ker.aestronglyMeasurable
        (μ := (volume.prod volume).prod volume)
        ((MeasurableSet.univ.prod measurableSet_Ioi).prod MeasurableSet.univ)
      have h2 : AEStronglyMeasurable (fun q : (E × ℝ) × E ↦ |g_far q.2|)
          (((volume.prod volume).prod volume).restrict ((Set.univ ×ˢ Ioi (0 : ℝ)) ×ˢ Set.univ)) :=
        (hfar_meas.norm.comp_snd (μ := volume.prod volume)).restrict
      exact (h1.mul h2).aemeasurable.ennreal_ofReal
    have hlint_B : ∫⁻ p : E × ℝ, ENNReal.ofReal (B_ext p) ∂μ ≤
        ENNReal.ofReal (C_zm * r * I_φ * C_m) *
          ∫⁻ y : E, ∫⁻ p : E × ℝ, ENNReal.ofReal (J (p, y)) ∂μ := by
      have hrew : (fun p : E × ℝ ↦ ENNReal.ofReal (B_ext p)) =ᵐ[μ]
          fun p ↦ ENNReal.ofReal (C_zm * r * I_φ * C_m) *
            ∫⁻ y : E, ENNReal.ofReal (J (p, y)) := by
        rw [hμ_eq]
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
        dsimp only [B_ext, J]
        have ht0 : 0 < p.2 := hp.2
        have hK_int : Integrable (fun y : E ↦ TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y|)
            volume :=
          integrable_heatKernel_mul_of_tail hfar_meas.norm hfar_abs_tail p.1 (mul_pos two_pos ht0)
        have hfact : ∫ y : E, p.2 ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * p.2) (p.1 - y) *
              (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2)) * |g_far y| =
            p.2 ^ (-1 / 2 : ℝ) * (∫ y : E, TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y|) *
              (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2)) := by
          have heq : (fun y : E ↦ p.2 ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * p.2) (p.1 - y) *
                (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2)) * |g_far y|) =
              fun y ↦ (p.2 ^ (-1 / 2 : ℝ) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2))) *
                (TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y|) := by
            ext y; ring
          rw [heq, integral_const_mul]; ring
        have hJ_int : Integrable (fun y : E ↦ J (p, y)) volume := by
          have heq : (fun y : E ↦ J (p, y)) = fun y ↦
              (p.2 ^ (-1 / 2 : ℝ) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2))) *
                (TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y|) := by
            ext y; dsimp only [J]; ring
          rw [heq]; exact hK_int.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hJ_int (.of_forall fun y ↦ by
              dsimp only [J]
              exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
                (TauCeti.heatKernel_pos (mul_pos two_pos ht0) _).le)
                (Real.rpow_nonneg (by positivity) _)) (abs_nonneg _)),
          hfact, ENNReal.ofReal_mul (by positivity)]
      rw [lintegral_congr_ae hrew, lintegral_const_mul'' _ hJ_meas.lintegral_prod_right',
        ← lintegral_prod _ hJ_meas, lintegral_prod_symm _ hJ_meas]
    have hton_fin : ∫⁻ y : E, ∫⁻ p : E × ℝ, ENNReal.ofReal (J (p, y)) ∂μ < ⊤ := by
      have hinner (y : E) : ∫⁻ p : E × ℝ, ENNReal.ofReal (J (p, y)) ∂μ ≤
          ENNReal.ofReal (C_ton * (ball x₀ (4 * r))ᶜ.indicator
            (fun z ↦ ‖z - x₀‖ ^ (-(n + 1)) * |f z|) y) := by
        by_cases hy : y ∈ (ball x₀ (4 * r))ᶜ
        · have hpull : (fun p : E × ℝ ↦ ENNReal.ofReal (J (p, y))) = fun p ↦
              ENNReal.ofReal (p.2 ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * p.2) (p.1 - y) *
                (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2))) * ENNReal.ofReal |f y| := by
            ext p; dsimp only [J]
            have hg : g_far y = f y := by simp [g_far, hy]
            rw [hg, ENNReal.ofReal_mul' (abs_nonneg _)]
          have hmeas_y : AEMeasurable (fun p : E × ℝ ↦ ENNReal.ofReal
              (p.2 ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * p.2) (p.1 - y) *
                (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2)))) μ := by
            rw [hμ_eq]
            exact ((continuousOn_heatKernel_mul_parabolic_weight x₀ y).aestronglyMeasurable
              (MeasurableSet.univ.prod measurableSet_Ioi)).aemeasurable.ennreal_ofReal
          rw [hpull, lintegral_mul_const'' _ hmeas_y]
          refine (mul_le_mul_left (hbd_ton x₀ hr hy) _).trans_eq ?_
          rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
        · have h0 : ∀ p : E × ℝ, ENNReal.ofReal (J (p, y)) = 0 := fun p ↦ by
            simp [J, g_far, hy]
          simp [h0, hy]
      calc ∫⁻ y : E, ∫⁻ p : E × ℝ, ENNReal.ofReal (J (p, y)) ∂μ
        _ ≤ ∫⁻ y : E, ENNReal.ofReal (C_ton * (ball x₀ (4 * r))ᶜ.indicator
              (fun z ↦ ‖z - x₀‖ ^ (-(n + 1)) * |f z|) y) := lintegral_mono hinner
        _ = ENNReal.ofReal (C_ton * I_far) := by
            have hint :=
              (hfar_tail_x0.integrable_indicator measurableSet_ball.compl).const_mul C_ton
            rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦
                  mul_nonneg hC_ton.le (Set.indicator_nonneg (fun _ _ ↦ by positivity) y)),
              integral_const_mul, integral_indicator measurableSet_ball.compl]
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact hlint_B.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hton_fin)
  have hdom_inner (h : E → ℝ) (hh_meas : AEStronglyMeasurable h volume)
      (hh_le : ∀ y : E, |h y| ≤ |g_far y|) :
      ∀ᵐ p : E × ℝ ∂μ,
        ‖⟪∇ (fun z ↦ heatExtension h z p.2) p.1, ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ‖ ≤
          B_Q p + B_ext p := by
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    have ht : 0 < p.2 := hp.2
    have hB_ext_nn : 0 ≤ B_ext p := by
      dsimp only [B_ext]
      have hint_nn : 0 ≤ ∫ y : E, TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y| :=
        integral_nonneg fun y ↦ mul_nonneg (TauCeti.heatKernel_pos (by positivity) _).le
          (abs_nonneg _)
      exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hint_nn)
          (Real.rpow_nonneg (by positivity) _))
    have hB_Q_nn : 0 ≤ B_Q p := by
      by_cases hpQ : p ∈ Q
      · simp only [B_Q, indicator_of_mem hpQ]
        have hIfar_nn : 0 ≤ I_far :=
          setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ by positivity
        positivity
      · simp [B_Q, hpQ]
    refine (abs_real_inner_le_norm _ _).trans ?_
    by_cases hpQ : p ∈ Q
    · refine le_trans ?_ (le_add_of_nonneg_right hB_ext_nn)
      simp only [B_Q, indicator_of_mem hpQ]
      exact mul_le_mul_of_nonneg_right (hgrad_Q h hh_meas hh_le p.1 hpQ.1 ht) (norm_nonneg _)
    · refine le_trans ?_ (le_add_of_nonneg_left hB_Q_nn)
      have h1 := hgrad_all h hh_meas hh_le p.1 ht
      have h2 := hbd_zm hφ x₀ hr hsupp hmean p.1 ht hpQ
      calc ‖∇ (fun z ↦ heatExtension h z p.2) p.1‖ * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖
        _ ≤ (C_m * p.2 ^ (-1 / 2 : ℝ) *
              ∫ y : E, TauCeti.heatKernel (2 * p.2) (p.1 - y) * |g_far y|) *
            (C_zm * r * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2)) * I_φ) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by positivity)
              (integral_nonneg fun y ↦ mul_nonneg (TauCeti.heatKernel_pos (by positivity) _).le
                (abs_nonneg _)))
        _ = B_ext p := by dsimp only [B_ext]; ring
  have hpt_tendsto (p : E × ℝ) (hp : 0 < p.2) :
      Tendsto (fun k : ℕ ↦
          ⟪∇ (fun z ↦ heatExtension (g_seq k) z p.2) p.1,
            ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ)
        atTop
        (𝓝 ⟪∇ (fun z ↦ heatExtension g_far z p.2) p.1,
            ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ) := by
    have hfd_far := hasFDerivAt_heatExtension_spatial_of_tail hfar_meas hfar_tail p.1 hp
    have hfd_seq (k : ℕ) := hasFDerivAt_heatExtension_spatial_of_tail
      (hg_mem2 k).aestronglyMeasurable
      (integrable_algebraic_tail_of_memLp_two (hg_mem2 k)) p.1 hp
    have hlim_fd : Tendsto (fun k : ℕ ↦ fderiv ℝ (fun z ↦ heatExtension (g_seq k) z p.2) p.1)
        atTop (𝓝 (fderiv ℝ (fun z ↦ heatExtension g_far z p.2) p.1)) := by
      simp_rw [fun k ↦ (hfd_seq k).2.fderiv, hfd_far.2.fderiv]
      refine tendsto_integral_of_dominated_convergence
        (fun y ↦ ‖g_far y • fderiv ℝ (TauCeti.heatKernel p.2 : E → ℝ) (p.1 - y)‖)
        (fun k ↦ (hfd_seq k).1.aestronglyMeasurable) hfd_far.1.norm
        (fun k ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hy : y ∈ ball x₀ (4 * r + (k : ℝ)) \ ball x₀ (4 * r)
        · simp [g_seq, g_far, hy, hy.2]
        · simp [g_seq, hy]
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖y - x₀‖
        filter_upwards [eventually_ge_atTop N] with k hk
        have hy_in : y ∈ ball x₀ (4 * r + (k : ℝ)) := by
          rw [mem_ball_iff_norm]
          have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        by_cases hy4 : y ∈ ball x₀ (4 * r)
        · simp [g_seq, g_far, hy4]
        · simp [g_seq, g_far, hy_in, hy4]
    have hlim_grad : Tendsto (fun k : ℕ ↦ ∇ (fun z ↦ heatExtension (g_seq k) z p.2) p.1)
        atTop (𝓝 (∇ (fun z ↦ heatExtension g_far z p.2) p.1)) := by
      simp only [gradient]
      exact ((InnerProductSpace.toDual ℝ E).symm.continuous.tendsto _).comp hlim_fd
    exact (Continuous.tendsto (continuous_id.inner continuous_const) _).comp hlim_grad
  have hfar_pair_meas : AEStronglyMeasurable
      (fun p : E × ℝ ↦
        ⟪∇ (fun z ↦ heatExtension g_far z p.2) p.1,
          ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (integrable_inner_gradient_heatExtension (hg_mem2 k) hφ).aestronglyMeasurable) ?_
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    exact hpt_tendsto p hp.2
  have hfar_pair_int : Integrable (fun p : E × ℝ ↦
      ⟪∇ (fun z ↦ heatExtension g_far z p.2) p.1, ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ) μ :=
    (hB_Q_int.add hB_ext_int).mono' hfar_pair_meas (hdom_inner g_far hfar_meas fun _ ↦ le_rfl)
  have hfar_pair_zero : ∫ p : E × ℝ,
      ⟪∇ (fun z ↦ heatExtension g_far z p.2) p.1,
        ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ ∂μ = 0 := by
    have htend : Tendsto (fun k : ℕ ↦ ∫ p : E × ℝ,
          ⟪∇ (fun z ↦ heatExtension (g_seq k) z p.2) p.1,
            ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ ∂μ)
        atTop (𝓝 (∫ p : E × ℝ,
          ⟪∇ (fun z ↦ heatExtension g_far z p.2) p.1,
            ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun p ↦ B_Q p + B_ext p)
        (fun k ↦ (integrable_inner_gradient_heatExtension (hg_mem2 k) hφ).aestronglyMeasurable)
        (hB_Q_int.add hB_ext_int)
        (fun k ↦ hdom_inner (g_seq k) (hg_mem2 k).aestronglyMeasurable fun y ↦ by
          by_cases hy : y ∈ ball x₀ (4 * r + (k : ℝ)) \ ball x₀ (4 * r)
          · simp [g_seq, g_far, hy, hy.2]
          · simp [g_seq, hy]) ?_
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
      exact hpt_tendsto p hp.2
    simp_rw [hg_zero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hsum_ae : (fun p : E × ℝ ↦
        ⟪∇ (fun z ↦ heatExtension f z p.2) p.1, ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ) =ᵐ[μ]
      fun p ↦ ⟪∇ (fun z ↦ heatExtension g_near z p.2) p.1,
          ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ +
        ⟪∇ (fun z ↦ heatExtension g_far z p.2) p.1, ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ := by
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    have ht : 0 < p.2 := hp.2
    have heq : (fun z : E ↦ heatExtension f z p.2) =
        fun z ↦ heatExtension g_near z p.2 + heatExtension g_far z p.2 := by
      ext z; simp only [heatExtension_def]
      rw [← integral_add (integrable_heatKernel_mul_of_tail hnear_mem2.aestronglyMeasurable
          hnear_tail z ht)
        (integrable_heatKernel_mul_of_tail hfar_meas hfar_tail z ht)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [← mul_add]
      congr 1; by_cases hy : y ∈ ball x₀ (4 * r) <;> simp [g_near, g_far, hy]
    have hd1 := (hasFDerivAt_heatExtension_spatial_of_tail hnear_mem2.aestronglyMeasurable
      hnear_tail p.1 ht).2.differentiableAt
    have hd2 :=
      (hasFDerivAt_heatExtension_spatial_of_tail hfar_meas hfar_tail p.1 ht).2.differentiableAt
    simp only [gradient, heq, fderiv_fun_add hd1 hd2, map_add, inner_add_left]
  refine ⟨(hnear_int.add hfar_pair_int).congr hsum_ae.symm, ?_⟩
  rw [integral_congr_ae hsum_ae, integral_add hnear_int hfar_pair_int, hfar_pair_zero, add_zero,
    ← hnear_id]

/-- **Converse Campanato bound for heat extensions** (`\label{thm:uhc-caloric-trace}`(i)):
for `[Nontrivial E]` and `α ∈ (-1, 1)`, there exists `C > 0` depending only on `E` and `α` such
that every locally `L²` function `f : E → ℝ` with algebraic tail integrability
`∫ (1 + ‖y‖)^{-(n + 1)} |f(y)| dy < ∞` satisfies
`squareCampanatoSeminorm α f ≤ ENNReal.ofReal C * caloricCarlesonSeminorm α (heatExtension f)`. -/
theorem squareCampanatoSeminorm_le_caloricCarlesonSeminorm_heatExtension [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C > 0, ∀ {f : E → ℝ},
      AEStronglyMeasurable f volume →
      (∀ (x₀ : E) (R : ℝ), MemLp f 2 (volume.restrict (ball x₀ R))) →
      Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume →
      squareCampanatoSeminorm α f ≤
        ENNReal.ofReal C * caloricCarlesonSeminorm α (heatExtension f) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_int, hC_int, hgrad_int⟩ := caloric_grad_interior_l2_bound (E := E) α
  obtain ⟨C_zm, hC_zm, hbd_zm⟩ := exists_norm_gradient_heatExtension_zero_mean_le (E := E)
  obtain ⟨C_ext, hC_ext, hbd_ext⟩ :=
    exists_integral_exterior_parabolic_weight_le (E := E) hα_gt hα_lt
  set K_loc : ℝ := Real.sqrt 2 * (2 : ℝ) ^ (α + n / 2)
  set K_ext : ℝ := 2 * Real.sqrt C_int * C_zm * C_ext * Real.sqrt vB
  set C : ℝ := K_loc + K_ext
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {f} hf_meas hf_loc2 hf_tail ↦ ?_⟩
  by_cases htop : caloricCarlesonSeminorm α (heatExtension f) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']; exact le_top
  have hmem : MemCaloricCarleson α (heatExtension f) :=
    ⟨isCaloricOnUpperHalfSpace_heatExtension_of_tail hf_meas hf_tail, lt_top_iff_ne_top.mpr htop⟩
  set U : ℝ := (caloricCarlesonSeminorm α (heatExtension f)).toReal
  have hU_nn : 0 ≤ U := ENNReal.toReal_nonneg
  have hU_eq : caloricCarlesonSeminorm α (heatExtension f) = ENNReal.ofReal U :=
    (ENNReal.ofReal_toReal htop).symm
  have hsq : squareCampanatoSeminorm α f ^ 2 ≤ ENNReal.ofReal ((C * U) ^ 2) := by
    rw [squareCampanatoSeminorm_sq_eq_iSup_ball]
    refine iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_
    set cB : ℝ := ⨍ z in ball x₀ r, f z
    set φ : E → ℝ := (ball x₀ r).indicator (fun y ↦ f y - cB)
    have hmemLp_const_ball (z : E) (R : ℝ) :
        MemLp (fun _ : E ↦ cB) 2 (volume.restrict (ball z R)) := by
      have : IsFiniteMeasure (volume.restrict (ball z R)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact memLp_const cB
    have hsub_mem2 : MemLp (fun y ↦ f y - cB) 2 (volume.restrict (ball x₀ r)) :=
      (hf_loc2 x₀ r).sub (hmemLp_const_ball x₀ r)
    have hφ_mem2 : MemLp φ 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hsub_mem2
    have hφ_supp : ∀ y ∉ ball x₀ r, φ y = 0 := fun y hy ↦ indicator_of_notMem hy _
    have hφ_mean : ∫ y : E, φ y = 0 := by
      rw [integral_indicator measurableSet_ball,
        integral_sub (integrableOn_ball_of_memLp_two (hf_loc2 x₀ r))
          (integrableOn_const measure_ball_lt_top.ne)]
      have hvol_pos : volume.real (ball x₀ r) ≠ 0 :=
        (ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne).ne'
      simp only [cB, setAverage_eq, smul_eq_mul, setIntegral_const]
      field_simp; ring
    set A : ℝ := Real.sqrt (∫ y : E, φ y ^ 2)
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
    have hA_sq : A ^ 2 = ∫ y : E, φ y ^ 2 :=
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    have hA_le : A ≤ C * r ^ (n / 2 + α) * U := by
      by_cases hA0 : A = 0
      · rw [hA0]; positivity
      have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hpair := integral_mul_eq_two_mul_integral_inner_gradient_heatExtension
        (f := fun y ↦ f y - cB) (hf_meas.sub aestronglyMeasurable_const)
        (fun z R ↦ (hf_loc2 z R).sub (hmemLp_const_ball z R))
        (integrable_tail_sub_const hf_meas hf_tail cB) hφ_mem2 x₀ hr hφ_supp hφ_mean
      have hgrad_sub (x : E) {t : ℝ} (ht : 0 < t) :
          ∇ (fun z ↦ heatExtension (fun y ↦ f y - cB) z t) x =
            ∇ (fun z ↦ heatExtension f z t) x := by
        have heq : (fun z ↦ heatExtension (fun y ↦ f y - cB) z t) =
            fun z ↦ heatExtension f z t - cB :=
          funext fun z ↦ heatExtension_sub_const_of_tail hf_meas hf_tail cB z ht
        rw [heq, gradient, gradient, fderiv_sub_const]
      set μ : Measure (E × ℝ) := (volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))
      set Q : Set (E × ℝ) := ball x₀ (2 * r) ×ˢ Ioo (0 : ℝ) (4 * r ^ 2)
      set Ω : Set (E × ℝ) := (Set.univ ×ˢ Ioi (0 : ℝ)) \ Q
      have hQ_meas : MeasurableSet Q := measurableSet_ball.prod measurableSet_Ioo
      have hΩ_meas : MeasurableSet Ω := (MeasurableSet.univ.prod measurableSet_Ioi).diff hQ_meas
      have hμ_eq : μ = (volume.prod volume).restrict (Set.univ ×ˢ Ioi (0 : ℝ)) := by
        dsimp only [μ]; rw [← Measure.prod_restrict, Measure.restrict_univ]
      have hQ_sub : Q ⊆ Set.univ ×ˢ Ioi (0 : ℝ) :=
        Set.prod_mono (subset_univ _) Ioo_subset_Ioi_self
      have hμQ : μ.restrict Q =
          (volume.restrict (ball x₀ (2 * r))).prod (volume.restrict (Ioo (0 : ℝ) (4 * r ^ 2))) := by
        rw [hμ_eq, Measure.restrict_restrict hQ_meas, inter_eq_left.mpr hQ_sub,
          Measure.prod_restrict]
      have hμQc : μ.restrict Qᶜ = (volume.prod volume).restrict Ω := by
        rw [hμ_eq, Measure.restrict_restrict hQ_meas.compl, ← Set.sdiff_eq_compl_inter]
      have hcont_Q : ContinuousOn (fun p : E × ℝ ↦ spatialGradNormSq (heatExtension f) p.1 p.2) Q :=
        (continuousOn_spatialGradNormSq_of_caloric hmem.1).mono hQ_sub
      have hbox_lint : ∫⁻ x in ball x₀ (2 * r), ∫⁻ t in Ioo (0 : ℝ) (4 * r ^ 2),
            ENNReal.ofReal (spatialGradNormSq (heatExtension f) x t) ≤
          ENNReal.ofReal ((2 * r) ^ (2 * α + n) * U ^ 2) := by
        have hle := le_caloricCarlesonSeminorm_sq (α := α) (u := heatExtension f) x₀
          (by positivity : 0 < 2 * r)
        rw [show (2 * r) ^ 2 = 4 * r ^ 2 by ring, hU_eq, ← ENNReal.ofReal_pow hU_nn] at hle
        have hmul := mul_le_mul_right hle (ENNReal.ofReal ((2 * r) ^ (2 * α + n)))
        have hcancel : ENNReal.ofReal ((2 * r) ^ (2 * α + n)) *
            ENNReal.ofReal ((2 * r) ^ (-(2 * α + n))) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity),
            add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
        rwa [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hmul
      have hbox_int : IntegrableOn (fun p : E × ℝ ↦ spatialGradNormSq (heatExtension f) p.1 p.2)
          Q μ := by
        have hmeas_Q : AEStronglyMeasurable
            (fun p : E × ℝ ↦ spatialGradNormSq (heatExtension f) p.1 p.2) (μ.restrict Q) := by
          rw [hμQ, Measure.prod_restrict]
          exact hcont_Q.aestronglyMeasurable hQ_meas
        refine ⟨hmeas_Q, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ spatialGradNormSq_nonneg _ _ _),
          hμQ, lintegral_prod _ (by rw [← hμQ]; exact hmeas_Q.aemeasurable.ennreal_ofReal)]
        exact hbox_lint.trans_lt ENNReal.ofReal_lt_top
      have hf_L2_Q : MemLp (fun p : E × ℝ ↦ ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖) 2
          (μ.restrict Q) := by
        refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
        · exact (Real.continuous_sqrt.comp_aestronglyMeasurable
            hbox_int.aestronglyMeasurable).congr (.of_forall fun p ↦ by
              dsimp only; rw [spatialGradNormSq_eq_norm_gradient_sq, Real.sqrt_sq (norm_nonneg _)])
        · exact hbox_int.congr (.of_forall fun p ↦ by
            dsimp only; rw [spatialGradNormSq_eq_norm_gradient_sq,
              Real.norm_of_nonneg (norm_nonneg _)])
      have hφ_L2_Q : MemLp (fun p : E × ℝ ↦ ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖) 2
          (μ.restrict Q) := by
        have hφ_int := (integrable_spatialGradNormSq_heatExtension hφ_mem2).integrableOn (s := Q)
        refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
        · exact (Real.continuous_sqrt.comp_aestronglyMeasurable
            hφ_int.aestronglyMeasurable).congr (.of_forall fun p ↦ by
              dsimp only; rw [spatialGradNormSq_eq_norm_gradient_sq, Real.sqrt_sq (norm_nonneg _)])
        · exact hφ_int.congr (.of_forall fun p ↦ by
            dsimp only; rw [spatialGradNormSq_eq_norm_gradient_sq,
              Real.norm_of_nonneg (norm_nonneg _)])
      have hQ_prod_int : IntegrableOn (fun p : E × ℝ ↦
          ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖)
          Q μ := hf_L2_Q.integrable_mul hφ_L2_Q
      have hpt_ext : ∀ p ∈ Ω,
          ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ≤
            (Real.sqrt C_int * U * C_zm * r * (∫ y in ball x₀ r, |φ y|)) *
              (p.2 ^ ((α - 1) / 2) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2))) := by
        intro p hp
        have ht : 0 < p.2 := hp.1.2
        have hgf : ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ ≤
            Real.sqrt C_int * p.2 ^ ((α - 1) / 2) * U := by
          have h1 := hgrad_int hmem p.1 ht
          rw [spatialGradNormSq_eq_norm_gradient_sq] at h1
          have hsq_r : C_int * p.2 ^ (α - 1) * U ^ 2 =
              (Real.sqrt C_int * p.2 ^ ((α - 1) / 2) * U) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC_int.le,
              ← Real.rpow_natCast (p.2 ^ ((α - 1) / 2)) 2, ← Real.rpow_mul ht.le,
              show (α - 1) / 2 * ((2 : ℕ) : ℝ) = α - 1 by push_cast; ring]
          rw [hsq_r] at h1
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
        have hgφ := hbd_zm hφ_mem2 x₀ hr hφ_supp hφ_mean p.1 ht hp.2
        calc ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖
          _ ≤ (Real.sqrt C_int * p.2 ^ ((α - 1) / 2) * U) *
              (C_zm * r * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2)) *
                ∫ y in ball x₀ r, |φ y|) :=
              mul_le_mul hgf hgφ (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hQc_prod_int : IntegrableOn (fun p : E × ℝ ↦
          ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖)
          Qᶜ μ := by
        rw [IntegrableOn, hμQc]
        have hmeas_f : AEStronglyMeasurable
            (fun p : E × ℝ ↦ ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖)
            ((volume.prod volume).restrict Ω) :=
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            (((continuousOn_spatialGradNormSq_of_caloric hmem.1).mono
              Set.sdiff_subset).aestronglyMeasurable hΩ_meas)).congr (.of_forall fun p ↦ by
                dsimp only; rw [spatialGradNormSq_eq_norm_gradient_sq,
                  Real.sqrt_sq (norm_nonneg _)])
        have hmeas_φ : AEStronglyMeasurable
            (fun p : E × ℝ ↦ ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖)
            ((volume.prod volume).restrict Ω) :=
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            (((continuousOn_spatialGradNormSq_of_caloric
              (isCaloricOnUpperHalfSpace_heatExtension_of_tail hφ_mem2.aestronglyMeasurable
                (integrable_algebraic_tail_of_memLp_two hφ_mem2))).mono
              Set.sdiff_subset).aestronglyMeasurable hΩ_meas)).congr (.of_forall fun p ↦ by
                dsimp only; rw [spatialGradNormSq_eq_norm_gradient_sq,
                  Real.sqrt_sq (norm_nonneg _)])
        refine ((hbd_ext x₀ hr).1.const_mul
          (Real.sqrt C_int * U * C_zm * r * ∫ y in ball x₀ r, |φ y|)).mono'
          (hmeas_f.mul hmeas_φ) (ae_restrict_of_forall_mem hΩ_meas fun p hp ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact hpt_ext p hp
      have hsplit_int : A ^ 2 ≤
          2 * (∫ p in Q, ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ *
            ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ) +
          2 * (∫ p in Qᶜ, ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ *
            ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ) := by
        have hLHS : ∫ x : E, (f x - cB) * φ x = A ^ 2 := by
          rw [hA_sq]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ ball x₀ r <;> simp [φ, hx, sq]
        have hfg_eq : (fun p : E × ℝ ↦
              ⟪∇ (fun z ↦ heatExtension (fun y ↦ f y - cB) z p.2) p.1,
                ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ) =ᵐ[μ]
            fun p ↦ ⟪∇ (fun z ↦ heatExtension f z p.2) p.1,
              ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ := by
          rw [hμ_eq]
          filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
          rw [hgrad_sub p.1 hp.2]
        have hint_f : Integrable (fun p : E × ℝ ↦
            ⟪∇ (fun z ↦ heatExtension f z p.2) p.1, ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ) μ :=
          hpair.1.congr hfg_eq
        have hval : A ^ 2 = 2 * ∫ p : E × ℝ,
            ⟪∇ (fun z ↦ heatExtension f z p.2) p.1,
              ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ ∂μ := by
          have h1 := hpair.2
          rw [hLHS, integral_congr_ae hfg_eq] at h1
          linarith
        have htot_int : Integrable (fun p : E × ℝ ↦
            ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ *
              ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖) μ := by
          have h1 := integrableOn_union.mpr ⟨hQ_prod_int, hQc_prod_int⟩
          rw [union_compl_self, integrableOn_univ] at h1
          exact h1
        rw [hval]
        calc 2 * ∫ p : E × ℝ,
              ⟪∇ (fun z ↦ heatExtension f z p.2) p.1, ∇ (fun z ↦ heatExtension φ z p.2) p.1⟫_ℝ ∂μ
          _ ≤ 2 * ∫ p : E × ℝ,
                ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ *
                  ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ :=
              mul_le_mul_of_nonneg_left (integral_mono hint_f htot_int fun p ↦
                real_inner_le_norm _ _) zero_le_two
          _ = 2 * ((∫ p in Q, ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ *
                ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ) +
              (∫ p in Qᶜ, ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ *
                ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ)) := by
              rw [← integral_add_compl hQ_meas htot_int]
          _ = _ := by ring
      have hloc_piece : 2 * ∫ p in Q,
          ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ ≤
          K_loc * r ^ (n / 2 + α) * U * A := by
        have hbox_le : ∫ p in Q, ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ ^ 2 ∂μ ≤
            (2 * r) ^ (2 * α + n) * U ^ 2 := by
          rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
          refine (ofReal_integral_eq_lintegral_ofReal
            (hbox_int.congr (.of_forall fun p ↦ spatialGradNormSq_eq_norm_gradient_sq _ p.1 p.2))
            (.of_forall fun _ ↦ sq_nonneg _)).trans_le ?_
          simp_rw [← spatialGradNormSq_eq_norm_gradient_sq]
          rw [hμQ, lintegral_prod _ (by
            rw [← hμQ]; exact hbox_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
          exact hbox_lint
        have hφ_Q_le : ∫ p in Q, ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ^ 2 ∂μ ≤
            (1 / 2 : ℝ) * A ^ 2 := by
          have hlp_int := integrable_spatialGradNormSq_heatExtension hφ_mem2
          have hlp := integral_spatialGradNormSq_heatExtension hφ_mem2
          calc ∫ p in Q, ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ^ 2 ∂μ
            _ = ∫ p in Q, spatialGradNormSq (heatExtension φ) p.1 p.2 ∂μ := by
                simp_rw [spatialGradNormSq_eq_norm_gradient_sq]
            _ ≤ ∫ p : E × ℝ, spatialGradNormSq (heatExtension φ) p.1 p.2 ∂μ :=
                setIntegral_le_integral hlp_int (.of_forall fun _ ↦ spatialGradNormSq_nonneg _ _ _)
            _ = (1 / 2 : ℝ) * A ^ 2 := by rw [integral_prod _ hlp_int, hlp, hA_sq]
        have hcs := integral_mul_le_sqrt_mul_sqrt
          (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _) hf_L2_Q hφ_L2_Q
        have hrt1 : Real.sqrt ((2 * r) ^ (2 * α + n) * U ^ 2) =
            (2 : ℝ) ^ (α + n / 2) * r ^ (n / 2 + α) * U := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hU_nn, Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by positivity), Real.mul_rpow zero_le_two hr.le]
          have he : (2 * α + n) * (1 / 2 : ℝ) = α + n / 2 := by ring
          have he' : α + n / 2 = n / 2 + α := by ring
          rw [he, he']
        have hrt2 : Real.sqrt ((1 / 2 : ℝ) * A ^ 2) = Real.sqrt (1 / 2 : ℝ) * A := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA_nn]
        calc 2 * ∫ p in Q, ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ *
              ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ
          _ ≤ 2 * (Real.sqrt (∫ p in Q, ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ ^ 2 ∂μ) *
                Real.sqrt (∫ p in Q, ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ^ 2 ∂μ)) :=
              mul_le_mul_of_nonneg_left hcs zero_le_two
          _ ≤ 2 * (Real.sqrt ((2 * r) ^ (2 * α + n) * U ^ 2) *
                Real.sqrt ((1 / 2 : ℝ) * A ^ 2)) := by gcongr
          _ = 2 * (((2 : ℝ) ^ (α + n / 2) * r ^ (n / 2 + α) * U) *
                (Real.sqrt (1 / 2 : ℝ) * A)) := by rw [hrt1, hrt2]
          _ = K_loc * r ^ (n / 2 + α) * U * A := by
              dsimp only [K_loc]
              have h2s : 2 * Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 := by
                rw [one_div, Real.sqrt_inv]
                have h2pos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
                field_simp; exact (Real.sq_sqrt zero_le_two).symm
              calc 2 * ((2 : ℝ) ^ (α + n / 2) * r ^ (n / 2 + α) * U *
                    (Real.sqrt (1 / 2 : ℝ) * A))
                _ = (2 * Real.sqrt (1 / 2 : ℝ)) * (2 : ℝ) ^ (α + n / 2) *
                      r ^ (n / 2 + α) * U * A := by ring
                _ = _ := by rw [h2s]
      have hext_piece : 2 * ∫ p in Qᶜ,
          ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ ≤
          K_ext * r ^ (n / 2 + α) * U * A := by
        have hIφ_le : ∫ y in ball x₀ r, |φ y| ≤ Real.sqrt (r ^ n * vB) * A := by
          have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
          have hvol_eq : volume.real (ball x₀ r) = r ^ n * vB := by
            rw [measureReal_def, Measure.addHaar_ball_of_pos volume x₀ hr,
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
              Real.rpow_natCast, ← measureReal_def]
          have hcs := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (ball x₀ r))
            (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ abs_nonneg _)
            (memLp_const (1 : ℝ)) (hφ_mem2.norm.restrict (ball x₀ r))
          have h1 : ∫ _ in ball x₀ r, (1 : ℝ) ^ 2 = r ^ n * vB := by
            simp [hvol_eq]
          have h2 : ∫ y in ball x₀ r, φ y ^ 2 = A ^ 2 := by
            rw [hA_sq, ← integral_indicator measurableSet_ball]
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            by_cases hy : y ∈ ball x₀ r <;> simp [φ, hy]
          simp only [one_mul, sq_abs] at hcs
          rwa [h1, h2, Real.sqrt_sq hA_nn] at hcs
        have hIφ_nn : 0 ≤ ∫ y in ball x₀ r, |φ y| :=
          setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _
        have hQc_le : ∫ p in Qᶜ,
            ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ ≤
            (Real.sqrt C_int * U * C_zm * r * (∫ y in ball x₀ r, |φ y|)) *
              (C_ext * r ^ (α - 1)) := by
          rw [hμQc]
          have hQc_int' : IntegrableOn (fun p : E × ℝ ↦
              ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ * ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖)
              Ω (volume.prod volume) := by rwa [IntegrableOn, ← hμQc]
          calc ∫ p in Ω, ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ *
                ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂(volume.prod volume)
            _ ≤ ∫ p in Ω, (Real.sqrt C_int * U * C_zm * r * (∫ y in ball x₀ r, |φ y|)) *
                  (p.2 ^ ((α - 1) / 2) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2)))
                  ∂(volume.prod volume) :=
                setIntegral_mono_on hQc_int' ((hbd_ext x₀ hr).1.const_mul _) hΩ_meas hpt_ext
            _ = (Real.sqrt C_int * U * C_zm * r * (∫ y in ball x₀ r, |φ y|)) *
                  ∫ p in Ω, p.2 ^ ((α - 1) / 2) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2))
                  ∂(volume.prod volume) := integral_const_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (hbd_ext x₀ hr).2 (by positivity)
        have hpow_r : Real.sqrt (r ^ n * vB) * (r * r ^ (α - 1)) =
            Real.sqrt vB * r ^ (n / 2 + α) := by
          have hr1 : r * r ^ (α - 1) = r ^ α := by
            have h1 : r ^ (1 : ℝ) * r ^ (α - 1) = r ^ α := by
              rw [← Real.rpow_add hr, show (1 : ℝ) + (α - 1) = α by ring]
            simpa [Real.rpow_one] using h1
          rw [hr1, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le,
            mul_comm (r ^ (n * (1 / 2 : ℝ))) (Real.sqrt vB), mul_assoc, ← Real.rpow_add hr]
          congr 2; ring
        calc 2 * ∫ p in Qᶜ, ‖∇ (fun z ↦ heatExtension f z p.2) p.1‖ *
              ‖∇ (fun z ↦ heatExtension φ z p.2) p.1‖ ∂μ
          _ ≤ 2 * ((Real.sqrt C_int * U * C_zm * r * (∫ y in ball x₀ r, |φ y|)) *
                (C_ext * r ^ (α - 1))) := mul_le_mul_of_nonneg_left hQc_le zero_le_two
          _ ≤ 2 * ((Real.sqrt C_int * U * C_zm * r * (Real.sqrt (r ^ n * vB) * A)) *
                (C_ext * r ^ (α - 1))) := by gcongr
          _ = 2 * Real.sqrt C_int * C_zm * C_ext *
                (Real.sqrt (r ^ n * vB) * (r * r ^ (α - 1))) * U * A := by ring
          _ = K_ext * r ^ (n / 2 + α) * U * A := by rw [hpow_r]; dsimp only [K_ext]; ring
      have hcomb : A ^ 2 ≤ (C * r ^ (n / 2 + α) * U) * A := by
        calc A ^ 2
          _ ≤ K_loc * r ^ (n / 2 + α) * U * A + K_ext * r ^ (n / 2 + α) * U * A :=
              hsplit_int.trans (add_le_add hloc_piece hext_piece)
          _ = (C * r ^ (n / 2 + α) * U) * A := by dsimp only [C]; ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hcomb) hA_pos
    have hball_eq : ∫⁻ y in ball x₀ r, ‖f y - cB‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (A ^ 2) := by
      rw [hA_sq, ofReal_integral_eq_lintegral_ofReal hφ_mem2.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      have heq : (fun y : E ↦ ENNReal.ofReal (φ y ^ 2)) =
          (ball x₀ r).indicator (fun y ↦ ‖f y - cB‖ₑ ^ (2 : ℝ)) := by
        ext y; by_cases hy : y ∈ ball x₀ r
        · simp [φ, hy, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, sq_abs]
        · simp [φ, hy]
      rw [heq, lintegral_indicator measurableSet_ball]
    rw [hball_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hAsq_le : A ^ 2 ≤ (C * r ^ (n / 2 + α) * U) ^ 2 :=
      pow_le_pow_left₀ hA_nn hA_le 2
    have hr_cancel : r ^ (-(n + 2 * α)) * (r ^ (n / 2 + α)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast (r ^ (n / 2 + α)) 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      convert Real.rpow_zero r; push_cast; ring
    calc r ^ (-(n + 2 * α)) * A ^ 2
      _ ≤ r ^ (-(n + 2 * α)) * (C * r ^ (n / 2 + α) * U) ^ 2 :=
          mul_le_mul_of_nonneg_left hAsq_le (by positivity)
      _ = (r ^ (-(n + 2 * α)) * (r ^ (n / 2 + α)) ^ 2) * (C * U) ^ 2 := by ring
      _ = (C * U) ^ 2 := by rw [hr_cancel, one_mul]
  have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
    ← Real.rpow_natCast (C * U) 2, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by push_cast; norm_num,
    ENNReal.rpow_one, Real.rpow_one] at hr
  rwa [hU_eq, ← ENNReal.ofReal_mul hC.le]

/-- **Converse Campanato membership for heat extensions**: for `[Nontrivial E]` and `α ∈ (-1, 1)`,
if `f : E → ℝ` is locally `L²` with algebraic tail integrability and `heatExtension f ∈ T^{α, 2}`,
then `f ∈ ℒ_{2, n + 2α}(E)`. -/
theorem memSquareCampanato_of_memCaloricCarleson_heatExtension [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_loc2 : ∀ (x₀ : E) (R : ℝ), MemLp f 2 (volume.restrict (ball x₀ R)))
    (hf_tail : Integrable (fun y : E ↦
      (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (hu : MemCaloricCarleson α (heatExtension f)) :
    MemSquareCampanato α f := by
  obtain ⟨C, _, hle⟩ :=
    squareCampanatoSeminorm_le_caloricCarlesonSeminorm_heatExtension (E := E) hα_gt hα_lt
  refine ⟨fun x₀ ↦ ⟨ball x₀ 1, ball_mem_nhds x₀ one_pos,
    integrableOn_ball_of_memLp_two (hf_loc2 x₀ 1)⟩, ?_⟩
  exact (hle hf_meas hf_loc2 hf_tail).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)

end CaloricTraceConverseBound

end MeasureTheory
