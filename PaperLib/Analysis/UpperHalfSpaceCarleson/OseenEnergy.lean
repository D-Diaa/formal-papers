module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.OseenBilinear

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier–Plancherel Localization and Weighted Duhamel Energy for Bounded Forcing

This module provides the bounded compactly supported forcing Fourier–Plancherel identity,
Parseval pairing, and weighted Duhamel `L²` energy estimate used to establish the near-cylinder
Carleson bound for the 3D Oseen–Duhamel bilinear operator.

## Main declarations

* `MeasureTheory.bounded_forcing_weighted_energy_le`: for `α ≤ 0`, `ε > 0`, `0 < R`, and a bounded
  compactly supported forcing `f` vanishing outside `(0, R) × B(x₀, ρ)`,
  `∫_0^R ∫_{ℝ³} (t + ε)^α |w(t, x)|² dx dt ≤ ∫_0^R (t + ε)^α (∫_{ℝ³} H(t, x) f(t, x) dx) dt`,
  where `w` is the Oseen–Duhamel field and `H` is the heat-Duhamel field of `f`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped Convolution ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace

namespace MeasureTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma finrank_fin3 : finrank ℝ E3 = 3 := by simp

/-- Generic Duhamel convolution lemma for a space-time kernel `K` on `(0, t) × ℝ³` paired with a
bounded compactly supported forcing `f` vanishing outside `(0, R) × B(x₀, ρ)`. -/
private lemma duhamel_conv_fourier {R ρ B : ℝ} (hB : 0 ≤ B) (x₀ : E3) {f : ℝ → E3 → ℝ}
    (hf_meas : AEStronglyMeasurable (fun p : ℝ × E3 ↦ f p.1 p.2)
      ((volume.restrict (Ioo (0 : ℝ) R)).prod volume))
    (hf_supp : ∀ s y, y ∉ ball x₀ ρ → f s y = 0)
    (hf_bdd : ∀ s ∈ Ioo (0 : ℝ) R, ∀ y : E3, |f s y| ≤ B)
    (hf_slice_int : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) R)), Integrable (f s) volume)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) R)
    {K : ℝ → E3 → ℝ} {L1 : ℝ → ℝ} {S : ℝ → E3 → ℂ}
    (hK_m : AEStronglyMeasurable (fun q : ℝ × (E3 × E3) ↦ K (t - q.1) (q.2.1 - q.2.2))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.prod volume)))
    (hK_m_s : ∀ s ∈ Ioo (0 : ℝ) t,
      AEMeasurable (fun p : E3 × E3 ↦ |K (t - s) (p.1 - p.2)|) (volume.prod volume))
    (hK_int : ∀ s ∈ Ioo (0 : ℝ) t, Integrable (K (t - s)) volume)
    (hK_L1 : ∀ s ∈ Ioo (0 : ℝ) t, ∫ z : E3, |K (t - s) z| = L1 s)
    (hL1_nn : ∀ s ∈ Ioo (0 : ℝ) t, 0 ≤ L1 s)
    {I_L1 : ℝ} (hI_L1_nn : 0 ≤ I_L1)
    (hL1_lint : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (L1 s) ≤ ENNReal.ofReal I_L1)
    (hK_ft : ∀ s ∈ Ioo (0 : ℝ) t, ∀ ξ : E3, 𝓕 (fun z : E3 ↦ (K (t - s) z : ℂ)) ξ = S (t - s) ξ) :
    let u : E3 → ℝ := fun x ↦ ∫ s in Ioo (0 : ℝ) t, ∫ y : E3, K (t - s) (x - y) * f s y
    Integrable (fun x : E3 ↦ (u x : ℂ)) volume ∧
    MemLp (fun x : E3 ↦ (u x : ℂ)) 2 volume ∧
    (∫ x : E3, ‖(u x : ℂ)‖ ^ 2 ≤ (B * I_L1) ^ 2 * volume.real (ball x₀ ρ)) ∧
    (∀ ξ : E3, 𝓕 (fun x : E3 ↦ (u x : ℂ)) ξ =
      ∫ s in Ioo (0 : ℝ) t, S (t - s) ξ * 𝓕 (fun y : E3 ↦ (f s y : ℂ)) ξ) := by
  intro u
  set V : ℝ := volume.real (ball x₀ ρ)
  have hV_nn : 0 ≤ V := measureReal_nonneg
  have hsub : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) R := Ioo_subset_Ioo_right ht.2.le
  set μt : Measure (ℝ × E3) := (volume.restrict (Ioo (0 : ℝ) t)).prod volume
  set νt : Measure (ℝ × (E3 × E3)) := (volume.restrict (Ioo (0 : ℝ) t)).prod (volume.prod volume)
  have hf_m_t : AEStronglyMeasurable (fun p : ℝ × E3 ↦ f p.1 p.2) μt :=
    hf_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hF_m : AEStronglyMeasurable (fun q : ℝ × (E3 × E3) ↦ f q.1 q.2.2) νt :=
    hf_m_t.comp_quasiMeasurePreserving
      ((MeasurePreserving.id _).quasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_snd)
  have hKF_m : AEStronglyMeasurable (fun q : ℝ × (E3 × E3) ↦
      K (t - q.1) (q.2.1 - q.2.2) * f q.1 q.2.2) νt := hK_m.mul hF_m
  have hslice (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      ∫⁻ p : E3 × E3, ‖K (t - s) (p.1 - p.2) * f s p.2‖ₑ ≤
        ENNReal.ofReal (B * V) * ENNReal.ofReal (L1 s) := by
    have hdom_xy : ∀ p : E3 × E3, ‖K (t - s) (p.1 - p.2) * f s p.2‖ₑ ≤
        ENNReal.ofReal (|K (t - s) (p.1 - p.2)| * (ball x₀ ρ).indicator (fun _ ↦ B) p.2) :=
      fun p ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_mul]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        by_cases hy : p.2 ∈ ball x₀ ρ
        · rw [indicator_of_mem hy]; exact hf_bdd s (hsub hs) p.2
        · rw [indicator_of_notMem hy, hf_supp s p.2 hy, abs_zero]
    have hm_dom : AEMeasurable (fun p : E3 × E3 ↦ ENNReal.ofReal
        (|K (t - s) (p.1 - p.2)| * (ball x₀ ρ).indicator (fun _ ↦ B) p.2))
        (volume.prod volume) :=
      ((hK_m_s s hs).mul (((measurable_const (a := B)).indicator measurableSet_ball).comp
        measurable_snd).aemeasurable).ennreal_ofReal
    refine (lintegral_mono hdom_xy).trans ?_
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm_dom]
    have hinner (y : E3) : ∫⁻ x : E3, ENNReal.ofReal
          (|K (t - s) (x - y)| * (ball x₀ ρ).indicator (fun _ ↦ B) y) =
        (ball x₀ ρ).indicator (fun _ ↦ ENNReal.ofReal (B * L1 s)) y := by
      by_cases hy : y ∈ ball x₀ ρ
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        simp_rw [mul_comm |K (t - s) (_ - y)| B, ENNReal.ofReal_mul hB,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [← ofReal_integral_eq_lintegral_ofReal (((hK_int s hs).abs).comp_sub_right y)
            (.of_forall fun _ ↦ abs_nonneg _),
          integral_sub_right_eq_self (fun z : E3 ↦ |K (t - s) z|) y, hK_L1 s hs,
          ← ENNReal.ofReal_mul hB]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
        simp only [mul_zero, ENNReal.ofReal_zero, lintegral_zero]
    simp_rw [hinner, lintegral_indicator measurableSet_ball, setLIntegral_const,
      show volume (ball x₀ ρ) = ENNReal.ofReal V from by
        simp only [V, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne],
      ← ENNReal.ofReal_mul (mul_nonneg hB (hL1_nn s hs)),
      ← ENNReal.ofReal_mul (mul_nonneg hB hV_nn)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hKF_lint : ∫⁻ q : ℝ × (E3 × E3), ‖K (t - q.1) (q.2.1 - q.2.2) * f q.1 q.2.2‖ₑ ∂νt ≤
      ENNReal.ofReal (B * V * I_L1) := by
    rw [lintegral_prod _ hKF_m.eNorm]
    refine (setLIntegral_mono' measurableSet_Ioo hslice).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (mul_nonneg hB hV_nn)]
    exact mul_le_mul_right hL1_lint _
  have hKF_int : Integrable (fun q : ℝ × (E3 × E3) ↦
      K (t - q.1) (q.2.1 - q.2.2) * f q.1 q.2.2) νt :=
    ⟨hKF_m, hasFiniteIntegral_iff_eNorm.mpr (hKF_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hassoc : Integrable (fun q : (ℝ × E3) × E3 ↦
      K (t - q.1.1) (q.1.2 - q.2) * f q.1.1 q.2) (μt.prod volume) :=
    (measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) t))
      (volume : Measure E3) (volume : Measure E3)).integrable_comp_emb
      (MeasurableEquiv.prodAssoc (α := ℝ) (β := E3) (γ := E3)).measurableEmbedding |>.mpr hKF_int
  have hconv_int : Integrable (fun p : ℝ × E3 ↦ ∫ y : E3, K (t - p.1) (p.2 - y) * f p.1 y) μt :=
    hassoc.integral_prod_left
  have hu_int : Integrable u volume := hconv_int.swap.integral_prod_left
  have huc_int : Integrable (fun x : E3 ↦ (u x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hu_int
  -- Uniform `L^∞` bound `‖u x‖ ≤ B * I_L1` and `L¹` bound `∫ ‖u x‖ ≤ B * V * I_L1`.
  have hu_bdd (x : E3) : ‖(u x : ℂ)‖ ≤ B * I_L1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ioo (0 : ℝ) t))
      (fun s ↦ ∫ y : E3, K (t - s) (x - y) * f s y)
    simp only [Real.eNorm_eq_ofReal_abs] at h1
    have h2 : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal |∫ y : E3, K (t - s) (x - y) * f s y| ≤
        ENNReal.ofReal B * ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (L1 s) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      have hin := eNorm_integral_le_lintegral_eNorm (μ := (volume : Measure E3))
        (fun y : E3 ↦ K (t - s) (x - y) * f s y)
      simp only [Real.eNorm_eq_ofReal_abs] at hin
      refine hin.trans ?_
      have hle_y : ∫⁻ y : E3, ENNReal.ofReal |K (t - s) (x - y) * f s y| ≤
          ENNReal.ofReal B * ∫⁻ y : E3, ENNReal.ofReal |K (t - s) (x - y)| := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ ?_
        rw [abs_mul, ← ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal (by
          rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hf_bdd s (hsub hs) y) (abs_nonneg _))
      refine hle_y.trans_eq ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (((hK_int s hs).abs).comp_sub_left x)
          (.of_forall fun _ ↦ abs_nonneg _),
        integral_sub_left_eq_self (fun z : E3 ↦ |K (t - s) z|) volume x, hK_L1 s hs]
    have htot : ENNReal.ofReal |u x| ≤ ENNReal.ofReal (B * I_L1) :=
      (h1.trans h2).trans ((mul_le_mul_right hL1_lint _).trans_eq (ENNReal.ofReal_mul hB).symm)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hI_L1_nn)).mp htot
  have hu_L2 : MemLp (fun x : E3 ↦ (u x : ℂ)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm huc_int.aestronglyMeasurable).mpr ?_
    refine (huc_int.norm.const_mul (B * I_L1)).mono'
      (huc_int.aestronglyMeasurable.norm.pow 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hu_bdd x) (norm_nonneg _)
  have hu_L1 : ∫ x : E3, ‖(u x : ℂ)‖ ≤ B * V * I_L1 := by
    have hstep : ∫⁻ x : E3, ‖(u x : ℂ)‖ₑ ≤ ENNReal.ofReal (B * V * I_L1) := by
      have hle : ∫⁻ x : E3, ‖(u x : ℂ)‖ₑ ≤
          ∫⁻ q : (ℝ × E3) × E3, ‖K (t - q.1.1) (q.1.2 - q.2) * f q.1.1 q.2‖ₑ
            ∂(μt.prod volume) := by
        calc ∫⁻ x : E3, ‖(u x : ℂ)‖ₑ
          _ ≤ ∫⁻ x : E3, ∫⁻ s in Ioo (0 : ℝ) t, ‖∫ y : E3, K (t - s) (x - y) * f s y‖ₑ :=
              lintegral_mono fun x ↦ by
                rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
                exact eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ p : ℝ × E3, ‖∫ y : E3, K (t - p.1) (p.2 - y) * f p.1 y‖ₑ ∂μt :=
              (lintegral_prod_symm _ hconv_int.aestronglyMeasurable.eNorm).symm
          _ ≤ ∫⁻ p : ℝ × E3, (∫⁻ y : E3, ‖K (t - p.1) (p.2 - y) * f p.1 y‖ₑ) ∂μt :=
              lintegral_mono fun p ↦ eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ q : (ℝ × E3) × E3, ‖K (t - q.1.1) (q.1.2 - q.2) * f q.1.1 q.2‖ₑ
                ∂(μt.prod volume) :=
              (lintegral_prod _ hassoc.aestronglyMeasurable.eNorm).symm
      have hmp := (measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) t))
        (volume : Measure E3) (volume : Measure E3)).lintegral_comp_emb
        (MeasurableEquiv.prodAssoc (α := ℝ) (β := E3) (γ := E3)).measurableEmbedding
        (fun q : ℝ × (E3 × E3) ↦ ‖K (t - q.1) (q.2.1 - q.2.2) * f q.1 q.2.2‖ₑ)
      exact hle.trans (hmp.trans_le hKF_lint)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hB hV_nn) hI_L1_nn)).mp
      ((ofReal_integral_norm_eq_lintegral_eNorm huc_int).trans_le hstep)
  have hu_L2_sq : ∫ x : E3, ‖(u x : ℂ)‖ ^ 2 ≤ (B * I_L1) ^ 2 * V := by
    have h1 : ∫ x : E3, ‖(u x : ℂ)‖ ^ 2 ≤ (B * I_L1) * ∫ x : E3, ‖(u x : ℂ)‖ := by
      rw [← integral_const_mul]
      refine integral_mono
        ((memLp_two_iff_integrable_sq_norm huc_int.aestronglyMeasurable).mp hu_L2)
        (huc_int.norm.const_mul (B * I_L1)) fun x ↦ ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hu_bdd x) (norm_nonneg _)
    exact h1.trans ((mul_le_mul_of_nonneg_left hu_L1 (mul_nonneg hB hI_L1_nn)).trans_eq (by ring))
  -- Fourier transform formula via Fubini + `Real.fourier_mul_convolution_eq`.
  have hft (ξ : E3) : 𝓕 (fun x : E3 ↦ (u x : ℂ)) ξ =
      ∫ s in Ioo (0 : ℝ) t, S (t - s) ξ * 𝓕 (fun y : E3 ↦ (f s y : ℂ)) ξ := by
    rw [Real.fourier_eq]
    set G : ℝ × E3 → ℂ := fun p ↦
      Real.fourierChar (-⟪p.2, ξ⟫_ℝ) • ((∫ y : E3, K (t - p.1) (p.2 - y) * f p.1 y : ℝ) : ℂ)
    have hG_int : Integrable G μt :=
      (Complex.ofRealCLM.integrable_comp hconv_int).norm.mono'
        ((Real.continuous_fourierChar.comp ((continuous_snd.inner continuous_const).neg)
          ).aestronglyMeasurable.smul
          (Complex.ofRealCLM.integrable_comp hconv_int).aestronglyMeasurable)
        (.of_forall fun p ↦ by dsimp only [G]; rw [Circle.norm_smul]; exact le_rfl)
    have hL (x : E3) : Real.fourierChar (-⟪x, ξ⟫_ℝ) • (u x : ℂ) =
        ∫ s in Ioo (0 : ℝ) t, G (s, x) := by
      rw [show (u x : ℂ) = ∫ s in Ioo (0 : ℝ) t,
          ((∫ y : E3, K (t - s) (x - y) * f s y : ℝ) : ℂ) from integral_complex_ofReal.symm,
        Circle.smul_def, smul_eq_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (Circle.smul_def _ _).symm
    simp_rw [hL, ← integral_prod_symm G hG_int, integral_prod G hG_int]
    have hf_sl_t : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), Integrable (f s) volume :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hf_slice_int
    refine integral_congr_ae ?_
    filter_upwards [hf_sl_t, ae_restrict_mem measurableSet_Ioo] with s hfs hs
    have hconv_eq : (fun x : E3 ↦ ((∫ y : E3, K (t - s) (x - y) * f s y : ℝ) : ℂ)) =
        (fun z : E3 ↦ (K (t - s) z : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun y : E3 ↦ (f s y : ℂ)) := by
      ext x; rw [convolution_def, ← integral_complex_ofReal]
      have hchg := integral_sub_left_eq_self
        (fun y : E3 ↦ (K (t - s) (x - y) : ℂ) * (f s y : ℂ)) volume x
      simpa only [ContinuousLinearMap.mul_apply', Complex.ofReal_mul, sub_sub_cancel]
        using hchg.symm
    calc ∫ x : E3, G (s, x)
      _ = 𝓕 (fun x : E3 ↦ ((∫ y : E3, K (t - s) (x - y) * f s y : ℝ) : ℂ)) ξ :=
          (Real.fourier_eq _ ξ).symm
      _ = 𝓕 (fun z : E3 ↦ (K (t - s) z : ℂ)) ξ * 𝓕 (fun y : E3 ↦ (f s y : ℂ)) ξ := by
          rw [hconv_eq]
          exact Real.fourier_mul_convolution_eq
            (Complex.ofRealCLM.integrable_comp (hK_int s hs))
            (Complex.ofRealCLM.integrable_comp hfs) ξ
      _ = S (t - s) ξ * 𝓕 (fun y : E3 ↦ (f s y : ℂ)) ξ := by rw [hK_ft s hs ξ]
  exact ⟨huc_int, hu_L2, hu_L2_sq, hft⟩

/-- Plancherel identity on `L¹ ∩ L²` in `∫⁻` squared-norm form. -/
private lemma lintegral_sq_fourier_eq {g : E3 → ℂ} (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    ∫⁻ x : E3, ENNReal.ofReal (‖g x‖ ^ 2) = ∫⁻ ξ : E3, ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2) := by
  have heLp := hg.eLpNorm_fourier_two_eq hg₂
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hg.memLp_fourier_two hg₂).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg₂.aestronglyMeasurable] at heLp
  have hsq := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) heLp
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  have hconv (φ : E3 → ℂ) : ∫⁻ z : E3, ENNReal.ofReal (‖φ z‖ ^ 2) =
      ∫⁻ z : E3, ‖φ z‖ₑ ^ (2 : ℝ) := lintegral_congr fun z ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  rw [hconv g, hconv (𝓕 g), hsq]

/-- Plancherel identity on `L¹ ∩ L²` in real-integral `L²` form. -/
private lemma integral_sq_fourier_eq {g : E3 → ℂ} (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    ∫ ξ : E3, ‖𝓕 g ξ‖ ^ (2 : ℝ) = ∫ x : E3, ‖g x‖ ^ 2 := by
  have h1 := ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (hg.memLp_fourier_two hg₂).aestronglyMeasurable).mp
      (hg.memLp_fourier_two hg₂)) (.of_forall fun _ ↦ sq_nonneg _)
  have h2 := ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hg₂.aestronglyMeasurable).mp hg₂)
    (.of_forall fun _ ↦ sq_nonneg _)
  have h3 : ENNReal.ofReal (∫ ξ : E3, ‖𝓕 g ξ‖ ^ 2) = ENNReal.ofReal (∫ x : E3, ‖g x‖ ^ 2) := by
    rw [h1, h2, lintegral_sq_fourier_eq hg hg₂]
  simpa only [Real.rpow_two] using
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp h3

/-- **Weighted Duhamel energy inequality for bounded compactly supported forcing**:
for `α ≤ 0`, `ε > 0`, `0 < R`, and bounded forcing `f` supported in `(0, R) × B(x₀, ρ)`,
`∫_0^R ∫_{ℝ³} (t + ε)^α |w(t, x)|² dx dt ≤ ∫_0^R (t + ε)^α (∫_{ℝ³} H(t, x) f(t, x) dx) dt`. -/
theorem bounded_forcing_weighted_energy_le {α ε R ρ B : ℝ} (hα : α ≤ 0) (hε : 0 < ε)
    (hR : 0 < R) (hB : 0 ≤ B) (j k l : Fin 3) (x₀ : EuclideanSpace ℝ (Fin 3))
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_meas : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ f p.1 p.2)
      ((volume.restrict (Ioo (0 : ℝ) R)).prod volume))
    (hf_supp : ∀ s y, y ∉ ball x₀ ρ → f s y = 0)
    (hf_bdd : ∀ s ∈ Ioo (0 : ℝ) R, ∀ y : EuclideanSpace ℝ (Fin 3), |f s y| ≤ B) :
    let w : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦
      ∫ s in Ioo (0 : ℝ) t, ∫ y : EuclideanSpace ℝ (Fin 3),
        oseenTensorKernel j k l (t - s) (x - y) * f s y
    let H : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦
      ∫ s in Ioo (0 : ℝ) t, ∫ y : EuclideanSpace ℝ (Fin 3),
        TauCeti.heatKernel (t - s) (x - y) * f s y
    ∫⁻ t in Ioo (0 : ℝ) R, ∫⁻ x : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal ((t + ε) ^ α * |w t x| ^ 2) ≤
      ENNReal.ofReal (∫ t in Ioo (0 : ℝ) R,
        (t + ε) ^ α * ∫ x : EuclideanSpace ℝ (Fin 3), H t x * f t x) := by
  intro w H
  set V : ℝ := volume.real (ball x₀ ρ)
  have hV_nn : 0 ≤ V := measureReal_nonneg
  set μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) R)
  set μR : Measure (ℝ × E3) := μt.prod volume
  set fhat : ℝ → E3 → ℂ := fun s ξ ↦ 𝓕 (fun y : E3 ↦ (f s y : ℂ)) ξ
  set What : ℝ → E3 → ℂ := fun t ξ ↦
    ∫ s in Ioo (0 : ℝ) t, oseenTensorSymbol j k l (t - s) ξ * fhat s ξ
  set Hhat : ℝ → E3 → ℂ := fun t ξ ↦
    ∫ s in Ioo (0 : ℝ) t, (Real.exp (-(4 * Real.pi ^ 2 * (t - s) * ‖ξ‖ ^ 2)) : ℂ) * fhat s ξ
  -- Basic integrability of `f` on `(0, R) × ℝ³` and slices `f s`.
  have hf_int_R : Integrable (fun p : ℝ × E3 ↦ f p.1 p.2) μR := by
    have hdom : Integrable (fun p : ℝ × E3 ↦ (ball x₀ ρ).indicator (fun _ ↦ B) p.2) μR := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μt := integrableOn_const (by simp)
      have h2 : Integrable (fun y : E3 ↦ (ball x₀ ρ).indicator (fun _ ↦ B) y) volume :=
        (integrable_indicator_iff measurableSet_ball).mpr
          (integrableOn_const (hs := measure_ball_lt_top.ne))
      simpa using h1.mul_prod h2
    refine hdom.mono' hf_meas ?_
    have hmem : ∀ᵐ p : ℝ × E3 ∂μR, p.1 ∈ Ioo (0 : ℝ) R := by
      rw [show μR = volume.restrict (Ioo (0 : ℝ) R ×ˢ Set.univ) from by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
      exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun p hp ↦ hp.1
    refine hmem.mono fun p hp ↦ ?_
    by_cases hy : p.2 ∈ ball x₀ ρ
    · rw [indicator_of_mem hy, Real.norm_eq_abs]; exact hf_bdd p.1 hp p.2
    · rw [indicator_of_notMem hy, hf_supp p.1 p.2 hy, norm_zero]
  have hf_slice_int : ∀ᵐ s ∂μt, Integrable (f s) volume :=
    (integrable_prod_iff hf_meas).mp hf_int_R |>.1
  have hfc_bdd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) R) : (∫ y : E3, |f s y|) ≤ B * V := by
    have hdom : Integrable (fun y : E3 ↦ (ball x₀ ρ).indicator (fun _ ↦ B) y) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (hs := measure_ball_lt_top.ne))
    by_cases hfi : Integrable (fun y : E3 ↦ |f s y|) volume
    · calc ∫ y : E3, |f s y|
        _ ≤ ∫ y : E3, (ball x₀ ρ).indicator (fun _ ↦ B) y :=
            integral_mono hfi hdom fun y ↦ by
              by_cases hy : y ∈ ball x₀ ρ
              · rw [indicator_of_mem hy]; exact hf_bdd s hs y
              · rw [indicator_of_notMem hy, hf_supp s y hy, abs_zero]
        _ = B * V := by
            rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
    · rw [integral_undef hfi]; positivity
  -- Part 1: `s ↦ fhat s ξ` is `L¹(0, R; ℂ)` for every `ξ : E3`.
  have hfhat_int_s (ξ : E3) : IntegrableOn (fun s ↦ fhat s ξ) (Ioo (0 : ℝ) R) volume := by
    have hm : AEStronglyMeasurable (fun s ↦ fhat s ξ) μt := by
      have hbig : AEStronglyMeasurable (fun p : ℝ × E3 ↦
          Real.fourierChar (-⟪p.2, ξ⟫_ℝ) • (f p.1 p.2 : ℂ)) μR :=
        (Real.continuous_fourierChar.comp ((continuous_snd.inner continuous_const).neg)
          ).aestronglyMeasurable.smul
          (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf_meas)
      exact hbig.integral_prod_right'.congr (.of_forall fun s ↦ (Real.fourier_eq _ ξ).symm)
    refine (integrableOn_const (C := B * V) (by simp)).mono' hm
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    rw [show fhat s ξ = ∫ y : E3, Real.fourierChar (-⟪y, ξ⟫_ℝ) • (f s y : ℂ) from
      Real.fourier_eq _ _]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs] using hfc_bdd s hs
  -- Part 2: Plancherel for `w t` at every `t ∈ (0, R)` via `duhamel_conv_fourier`.
  have hplanch_w (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) :
      ∫⁻ x : E3, ENNReal.ofReal (|w t x| ^ 2) = ∫⁻ ξ : E3, ENNReal.ofReal (‖What t ξ‖ ^ 2) := by
    set L1K : ℝ := ∫ z : E3, |oseenTensorKernel j k l 1 z|
    have hL1K_nn : 0 ≤ L1K := integral_nonneg fun _ ↦ abs_nonneg _
    have hint_sqrt : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((Real.sqrt (t - s))⁻¹ * L1K) ≤
        ENNReal.ofReal (2 * Real.sqrt t * L1K) := by
      have hchg : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (Real.sqrt (t - s))⁻¹ =
          ENNReal.ofReal (2 * Real.sqrt t) := by
        have h1 : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (Real.sqrt (t - s))⁻¹ =
            ∫⁻ τ in Ioo (0 : ℝ) t, ENNReal.ofReal (τ ^ (-1 / 2 : ℝ)) := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
            ← lintegral_sub_left_eq_self (μ := (volume : Measure ℝ)) (fun τ ↦
              (Ioo (0 : ℝ) t).indicator (fun z ↦ ENNReal.ofReal (z ^ (-1 / 2 : ℝ))) τ) t]
          refine lintegral_congr fun s ↦ ?_
          have hmem : t - s ∈ Ioo (0 : ℝ) t ↔ s ∈ Ioo (0 : ℝ) t := by
            simp only [mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
          by_cases hs : s ∈ Ioo (0 : ℝ) t
          · simp only [indicator_of_mem hs, indicator_of_mem (hmem.mpr hs)]
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_pos.mpr hs.2).le]; norm_num
          · simp [hs, mt hmem.mp hs]
        rw [h1, ← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num)))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ Real.rpow_nonneg hτ.1.le _)]
        congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
          integral_rpow (Or.inl (by norm_num)), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
          Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]; ring
      simp_rw [mul_comm (Real.sqrt _)⁻¹ L1K, ENNReal.ofReal_mul hL1K_nn]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hchg, ← ENNReal.ofReal_mul hL1K_nn]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have hKm : AEStronglyMeasurable (fun q : ℝ × (E3 × E3) ↦
        oseenTensorKernel j k l (t - q.1) (q.2.1 - q.2.2))
        ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.prod volume)) := by
      have hm : StronglyMeasurable (fun q : ℝ × (E3 × E3) ↦
          oseenKernelPos j k l (t - q.1, q.2.1 - q.2.2)) :=
        (stronglyMeasurable_oseenKernelPos j k l).comp_measurable
          ((continuous_const.sub continuous_fst).measurable.prodMk
            ((continuous_fst.comp continuous_snd).sub
              (continuous_snd.comp continuous_snd)).measurable)
      refine hm.aestronglyMeasurable.congr ?_
      have hmem : ∀ᵐ q : ℝ × (E3 × E3) ∂((volume.restrict (Ioo (0 : ℝ) t)).prod
          (volume.prod volume)), q.1 ∈ Ioo (0 : ℝ) t := by
        rw [show (volume.restrict (Ioo (0 : ℝ) t)).prod (volume.prod volume) =
            volume.restrict (Ioo (0 : ℝ) t ×ˢ (Set.univ : Set (E3 × E3))) from by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
            Measure.volume_eq_prod]]
        exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun q hq ↦ hq.1
      exact hmem.mono fun q hq ↦ oseenKernelPos_eq_of_pos j k l (sub_pos.mpr hq.2) _
    obtain ⟨hwc_int, hw_L2, _, hft⟩ := duhamel_conv_fourier hB x₀ hf_meas hf_supp hf_bdd
      hf_slice_int ht (K := oseenTensorKernel j k l) (L1 := fun s ↦ (Real.sqrt (t - s))⁻¹ * L1K)
      (S := oseenTensorSymbol j k l) hKm
      (fun s hs ↦ (continuous_abs.measurable.comp ((stronglyMeasurable_oseenKernelPos j k l
        ).measurable.comp ((measurable_const (a := t - s)).prodMk
          (continuous_fst.sub continuous_snd).measurable))).aemeasurable.congr (.of_forall fun p ↦
          by
            dsimp only [Function.comp_def]
            rw [oseenKernelPos_eq_of_pos j k l (sub_pos.mpr hs.2)]; rfl))
      (fun s hs ↦ integrable_oseenTensorKernel j k l (sub_pos.mpr hs.2))
      (fun s hs ↦ integral_abs_oseenTensorKernel j k l (sub_pos.mpr hs.2))
      (fun _ _ ↦ by positivity) (by positivity) hint_sqrt
      (fun s hs ξ ↦ fourier_oseenTensorKernel j k l (sub_pos.mpr hs.2) ξ)
    have hP := lintegral_sq_fourier_eq hwc_int hw_L2
    simpa only [Complex.norm_real, Real.norm_eq_abs, hft] using hP
  -- Part 3: Parseval & Cauchy–Schwarz for `H t` and `f t` at a.e. `t ∈ (0, R)`.
  have hparseval_H : ∀ᵐ t ∂μt,
      Integrable (fun ξ : E3 ↦ star (Hhat t ξ) * fhat t ξ) volume ∧
      (∫ ξ : E3, star (Hhat t ξ) * fhat t ξ).re = ∫ x : E3, H t x * f t x ∧
      ∫ ξ : E3, ‖star (Hhat t ξ) * fhat t ξ‖ ≤ B ^ 2 * R * V := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_slice_int] with t ht hft_int
    have hHKm : AEStronglyMeasurable (fun q : ℝ × (E3 × E3) ↦
        TauCeti.heatKernel (t - q.1) (q.2.1 - q.2.2))
        ((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.prod volume)) := by
      have hm : Measurable (fun q : ℝ × (E3 × E3) ↦
          (4 * Real.pi * (t - q.1)) ^ (-(finrank ℝ E3 : ℝ) / 2) *
            Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * (t - q.1)))) :=
        ((measurable_const.mul (continuous_const.sub continuous_fst).measurable).pow_const _).mul
          (Real.continuous_exp.measurable.comp ((((continuous_norm.measurable.comp
            ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)
              ).measurable).pow_const 2).neg).div
            (measurable_const.mul (continuous_const.sub continuous_fst).measurable)))
      exact hm.aestronglyMeasurable.congr (.of_forall fun q ↦ (TauCeti.heatKernel_apply _ _).symm)
    obtain ⟨hHc_int, hH_L2, hH_L2_sq_t, hftH⟩ := duhamel_conv_fourier hB x₀ hf_meas hf_supp hf_bdd
      hf_slice_int ht (K := TauCeti.heatKernel) (L1 := fun _ ↦ 1)
      (S := fun τ ξ ↦ (Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2)) : ℂ)) hHKm
      (fun s hs ↦ (continuous_abs.comp ((TauCeti.contDiff_heatKernel (E := E3) (k := 0) (t - s)
        ).continuous.comp (continuous_fst.sub continuous_snd))).measurable.aemeasurable)
      (fun s hs ↦ TauCeti.integrable_heatKernel (E := E3) (sub_pos.mpr hs.2))
      (fun s hs ↦ by
        simp_rw [abs_of_pos (TauCeti.heatKernel_pos (sub_pos.mpr hs.2) _)]
        exact TauCeti.integral_heatKernel (E := E3) (sub_pos.mpr hs.2))
      (fun _ _ ↦ zero_le_one) ht.1.le (by simp [Real.volume_Ioo])
      (fun s hs ξ ↦ TauCeti.fourier_heatKernel (E := E3) (sub_pos.mpr hs.2) ξ)
    have hH_L2_sq : ∫ x : E3, ‖(H t x : ℂ)‖ ^ 2 ≤ B ^ 2 * R ^ 2 * V := by
      have ht2 : t ^ 2 ≤ R ^ 2 := by nlinarith [ht.1, ht.2]
      refine hH_L2_sq_t.trans ?_
      rw [show (B * t) ^ 2 * V = (B ^ 2 * V) * t ^ 2 by ring,
        show B ^ 2 * R ^ 2 * V = (B ^ 2 * V) * R ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left ht2 (mul_nonneg (sq_nonneg B) hV_nn)
    have hfc_int : Integrable (fun y : E3 ↦ (f t y : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hft_int
    have hfc_L2 : MemLp (fun y : E3 ↦ (f t y : ℂ)) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm hfc_int.aestronglyMeasurable).mpr ?_
      refine (hfc_int.norm.const_mul B).mono'
        (hfc_int.aestronglyMeasurable.norm.pow 2) (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), sq, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hf_bdd t ht y) (abs_nonneg _)
    have hfc_L2_sq : ∫ y : E3, ‖(f t y : ℂ)‖ ^ 2 ≤ B ^ 2 * V := by
      have h1 : ∫ y : E3, ‖(f t y : ℂ)‖ ^ 2 ≤ B * ∫ y : E3, |f t y| := by
        rw [← integral_const_mul]
        refine integral_mono
          ((memLp_two_iff_integrable_sq_norm hfc_int.aestronglyMeasurable).mp hfc_L2)
          (hft_int.abs.const_mul B) fun y ↦ ?_
        rw [Complex.norm_real, Real.norm_eq_abs, sq]
        exact mul_le_mul_of_nonneg_right (hf_bdd t ht y) (abs_nonneg _)
      exact h1.trans (by nlinarith [hfc_bdd t ht, hB])
    have hftH_eq : 𝓕 (fun x : E3 ↦ (H t x : ℂ)) = Hhat t := funext hftH
    have hHhat_L2 : MemLp (Hhat t) 2 volume := hftH_eq ▸ hHc_int.memLp_fourier_two hH_L2
    have hfhat_L2 : MemLp (fhat t) 2 volume := hfc_int.memLp_fourier_two hfc_L2
    have hprod_int : Integrable (fun ξ : E3 ↦ star (Hhat t ξ) * fhat t ξ) volume := by
      have hconj : MemLp (fun ξ : E3 ↦ star (Hhat t ξ)) 2 volume :=
        hHhat_L2.mono
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable hHhat_L2.aestronglyMeasurable)
          (.of_forall fun ξ ↦ by rw [norm_star])
      exact hconj.integrable_mul hfhat_L2
    have hpars : (∫ ξ : E3, star (Hhat t ξ) * fhat t ξ).re = ∫ x : E3, H t x * f t x := by
      have hinner_eq := Lp.inner_fourier_eq (hH_L2.toLp (fun x : E3 ↦ (H t x : ℂ)))
        (hfc_L2.toLp (fun y : E3 ↦ (f t y : ℂ)))
      rw [L2.inner_def, L2.inner_def] at hinner_eq
      have hLHS : ∫ ξ : E3,
            ⟪(𝓕 (hH_L2.toLp (fun x : E3 ↦ (H t x : ℂ))) : Lp ℂ 2 (volume : Measure E3)) ξ,
              (𝓕 (hfc_L2.toLp (fun y : E3 ↦ (f t y : ℂ))) : Lp ℂ 2 (volume : Measure E3)) ξ⟫_ℂ =
          ∫ ξ : E3, star (Hhat t ξ) * fhat t ξ := by
        refine integral_congr_ae ?_
        filter_upwards [hHc_int.coeFn_fourier_toLp hH_L2, hfc_int.coeFn_fourier_toLp hfc_L2]
          with ξ h1 h2
        rw [h1, h2, hftH ξ, RCLike.inner_apply, mul_comm]; rfl
      have hRHS : ∫ x : E3,
            ⟪(hH_L2.toLp (fun x : E3 ↦ (H t x : ℂ))) x,
              (hfc_L2.toLp (fun y : E3 ↦ (f t y : ℂ))) x⟫_ℂ =
          ((∫ x : E3, H t x * f t x : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [hH_L2.coeFn_toLp, hfc_L2.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]
      rw [hLHS, hRHS] at hinner_eq; rw [hinner_eq, Complex.ofReal_re]
    have hnorm_le : ∫ ξ : E3, ‖star (Hhat t ξ) * fhat t ξ‖ ≤ B ^ 2 * R * V := by
      have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using hHhat_L2 : MemLp (Hhat t) (ENNReal.ofReal 2) volume)
        (by simpa using hfhat_L2 : MemLp (fhat t) (ENNReal.ofReal 2) volume)
      have hL_eq : ∫ ξ : E3, ‖star (Hhat t ξ) * fhat t ξ‖ =
          ∫ ξ : E3, ‖Hhat t ξ‖ * ‖fhat t ξ‖ := integral_congr_ae (.of_forall fun ξ ↦ by
        dsimp only; rw [norm_mul, norm_star])
      have hHhat_sq : (∫ ξ : E3, ‖Hhat t ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ B * R * Real.sqrt V := by
        have heq : ∫ ξ : E3, ‖Hhat t ξ‖ ^ (2 : ℝ) = ∫ x : E3, ‖(H t x : ℂ)‖ ^ 2 := by
          rw [← hftH_eq]; exact integral_sq_fourier_eq hHc_int hH_L2
        rw [heq, ← Real.sqrt_eq_rpow]
        calc Real.sqrt (∫ x : E3, ‖(H t x : ℂ)‖ ^ 2)
          _ ≤ Real.sqrt (B ^ 2 * R ^ 2 * V) := Real.sqrt_le_sqrt hH_L2_sq
          _ = B * R * Real.sqrt V := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg B),
                Real.sqrt_sq hB, Real.sqrt_sq hR.le]
      have hfhat_sq : (∫ ξ : E3, ‖fhat t ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ B * Real.sqrt V := by
        rw [integral_sq_fourier_eq hfc_int hfc_L2, ← Real.sqrt_eq_rpow]
        calc Real.sqrt (∫ y : E3, ‖(f t y : ℂ)‖ ^ 2)
          _ ≤ Real.sqrt (B ^ 2 * V) := Real.sqrt_le_sqrt hfc_L2_sq
          _ = B * Real.sqrt V := by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
      rw [hL_eq]
      refine hcs.trans ?_
      have hmul := mul_le_mul hHhat_sq hfhat_sq (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _) (by positivity)
      refine hmul.trans_eq ?_
      have hsqV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV_nn
      linear_combination (B ^ 2 * R) * hsqV
    exact ⟨hprod_int, hpars, hnorm_le⟩
  -- Part 4: Joint measurability of `fhat` and `Hhat`, and Fubini on `Φ`.
  have hfhat_m : AEStronglyMeasurable (fun p : ℝ × E3 ↦ fhat p.1 p.2) μR := by
    have hbig : AEStronglyMeasurable (fun q : (ℝ × E3) × E3 ↦
        Real.fourierChar (-⟪q.2, q.1.2⟫_ℝ) • (f q.1.1 q.2 : ℂ)) (μR.prod volume) := by
      have hchar : Continuous (fun q : (ℝ × E3) × E3 ↦ Real.fourierChar (-⟪q.2, q.1.2⟫_ℝ)) :=
        Real.continuous_fourierChar.comp
          ((continuous_snd.inner (continuous_snd.comp continuous_fst)).neg)
      have hqmp : QuasiMeasurePreserving (fun q : (ℝ × E3) × E3 ↦ (q.1.1, q.2))
          (μR.prod volume) μR :=
        ((MeasurePreserving.id _).quasiMeasurePreserving.prodMap
          Measure.quasiMeasurePreserving_snd).comp
          (measurePreserving_prodAssoc μt (volume : Measure E3) (volume : Measure E3)
            ).quasiMeasurePreserving
      exact hchar.aestronglyMeasurable.smul
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
          (hf_meas.comp_quasiMeasurePreserving hqmp))
    exact hbig.integral_prod_right'.congr (.of_forall fun p ↦ (Real.fourier_eq _ p.2).symm)
  have hHhat_m : AEStronglyMeasurable (fun p : ℝ × E3 ↦ Hhat p.1 p.2) μR := by
    have hset : MeasurableSet {q : (ℝ × E3) × ℝ | q.2 ∈ Ioo (0 : ℝ) q.1.1} :=
      (isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd (continuous_fst.comp continuous_fst)).measurableSet
    have hexp : Continuous (fun q : (ℝ × E3) × ℝ ↦
        (Real.exp (-(4 * Real.pi ^ 2 * (q.1.1 - q.2) * ‖q.1.2‖ ^ 2)) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((((continuous_const.mul ((continuous_fst.comp continuous_fst).sub continuous_snd)).mul
          ((continuous_norm.comp (continuous_snd.comp continuous_fst)).pow 2)).neg)))
    have hqmp : QuasiMeasurePreserving (fun q : (ℝ × E3) × ℝ ↦ (q.2, q.1.2)) (μR.prod μt) μR :=
      (Measure.measurePreserving_swap (μ := volume) (ν := μt)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_snd.prodMap (MeasurePreserving.id _).quasiMeasurePreserving)
    have hbig : AEStronglyMeasurable (fun q : (ℝ × E3) × ℝ ↦
        {q : (ℝ × E3) × ℝ | q.2 ∈ Ioo (0 : ℝ) q.1.1}.indicator
          (fun q ↦ (Real.exp (-(4 * Real.pi ^ 2 * (q.1.1 - q.2) * ‖q.1.2‖ ^ 2)) : ℂ) *
            fhat q.2 q.1.2) q) (μR.prod μt) :=
      (hexp.aestronglyMeasurable.mul (hfhat_m.comp_quasiMeasurePreserving hqmp)).indicator hset
    refine hbig.integral_prod_right'.congr ?_
    have hmem : ∀ᵐ p : ℝ × E3 ∂μR, p.1 ∈ Ioo (0 : ℝ) R := by
      rw [show μR = volume.restrict (Ioo (0 : ℝ) R ×ˢ Set.univ) from by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
      exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun p hp ↦ hp.1
    refine hmem.mono fun p hp ↦ ?_
    dsimp only [Hhat]
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hsp : s ∈ Ioo (0 : ℝ) p.1
    · rw [indicator_of_mem (show s ∈ Ioo (0 : ℝ) R from ⟨hsp.1, hsp.2.trans hp.2⟩),
        indicator_of_mem hsp,
        indicator_of_mem (show (p, s) ∈ {q : (ℝ × E3) × ℝ | q.2 ∈ Ioo (0 : ℝ) q.1.1} from hsp)]
    · by_cases hsR : s ∈ Ioo (0 : ℝ) R
      · rw [indicator_of_mem hsR, indicator_of_notMem hsp,
          indicator_of_notMem
            (show (p, s) ∉ {q : (ℝ × E3) × ℝ | q.2 ∈ Ioo (0 : ℝ) q.1.1} from hsp)]
      · rw [indicator_of_notMem hsR, indicator_of_notMem hsp]
  have hWhat_le (t : ℝ) (ξ : E3) :
      ‖What t ξ‖ ^ 2 ≤ (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖Hhat t ξ‖ ^ 2 := by
    set c : ℂ := (2 * Real.pi * Complex.I * (ξ l : ℂ)) * leraySymbol j k ξ
    have hWhat_eq : What t ξ = c * Hhat t ξ := by
      dsimp only [What, Hhat]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [oseenTensorSymbol_def]; dsimp only [c]; ring
    have hc_le : ‖c‖ ≤ 2 * Real.pi * ‖ξ‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      calc 2 * Real.pi * |ξ l| * ‖leraySymbol j k ξ‖
        _ ≤ 2 * Real.pi * ‖ξ‖ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (p := 2) ξ l) (by positivity))
              (norm_leraySymbol_le j k ξ) (norm_nonneg _) (by positivity)
        _ = 2 * Real.pi * ‖ξ‖ := mul_one _
    rw [hWhat_eq, norm_mul, mul_pow]
    calc ‖c‖ ^ 2 * ‖Hhat t ξ‖ ^ 2
      _ ≤ (2 * Real.pi * ‖ξ‖) ^ 2 * ‖Hhat t ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc_le 2) (sq_nonneg _)
      _ = (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖Hhat t ξ‖ ^ 2 := by ring
  set Φ : ℝ × E3 → ℂ := fun p ↦ (((p.1 + ε) ^ α : ℝ) : ℂ) * (star (Hhat p.1 p.2) * fhat p.1 p.2)
  have hΦ_int : Integrable Φ μR := by
    have hΦ_m : AEStronglyMeasurable Φ μR :=
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_fst.add continuous_const).measurable.pow_const α)).aestronglyMeasurable.mul
        ((Complex.conjCLE.continuous.comp_aestronglyMeasurable hHhat_m).mul hfhat_m)
    refine (integrable_prod_iff hΦ_m).mpr ⟨?_, ?_⟩
    · filter_upwards [hparseval_H] with t ⟨hint, _, _⟩
      exact hint.const_mul (((t + ε) ^ α : ℝ) : ℂ)
    · refine (integrableOn_const (C := ε ^ α * (B ^ 2 * R * V)) (by simp)).mono'
        hΦ_m.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hparseval_H] with t ht ⟨_, _, hnorm⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hwt_nn : 0 ≤ (t + ε) ^ α := Real.rpow_nonneg (by linarith [ht.1]) _
      have heq : ∫ ξ : E3, ‖Φ (t, ξ)‖ = (t + ε) ^ α * ∫ ξ : E3, ‖star (Hhat t ξ) * fhat t ξ‖ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun ξ ↦ by
          dsimp only [Φ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwt_nn])
      rw [heq]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε (by linarith [ht.1]) hα) hnorm
        (integral_nonneg fun _ ↦ norm_nonneg _) (Real.rpow_nonneg hε.le _)
  have hwt_pos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) : 0 < (t + ε) ^ α :=
    Real.rpow_pos_of_pos (by linarith [ht.1]) α
  have hRHS_eq : (∫ ξ : E3, (∫ t in Ioo (0 : ℝ) R, Φ (t, ξ)).re) =
      ∫ t in Ioo (0 : ℝ) R, (t + ε) ^ α * ∫ x : E3, H t x * f t x := by
    have hre1 : (∫ ξ : E3, (∫ t in Ioo (0 : ℝ) R, Φ (t, ξ)).re) =
        (∫ ξ : E3, ∫ t in Ioo (0 : ℝ) R, Φ (t, ξ)).re := by
      simpa only [Function.comp_def, Complex.reCLM_apply, Prod.swap_prod_mk] using
        (Complex.reCLM.integral_comp_comm hΦ_int.swap.integral_prod_left)
    have hre2 : (∫ t in Ioo (0 : ℝ) R, ∫ ξ : E3, Φ (t, ξ)).re =
        ∫ t in Ioo (0 : ℝ) R, (∫ ξ : E3, Φ (t, ξ)).re := by
      simpa only [Function.comp_def, Complex.reCLM_apply] using
        (Complex.reCLM.integral_comp_comm hΦ_int.integral_prod_left).symm
    rw [hre1, ← integral_prod_symm Φ hΦ_int, integral_prod Φ hΦ_int, hre2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hparseval_H] with t _ ⟨_, hpars, _⟩
    dsimp only [Φ]
    rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hpars]
  have hLHS_le : ∫⁻ t in Ioo (0 : ℝ) R, ∫⁻ x : E3, ENNReal.ofReal ((t + ε) ^ α * |w t x| ^ 2) ≤
      ∫⁻ ξ : E3, ∫⁻ t in Ioo (0 : ℝ) R,
        ENNReal.ofReal ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((t + ε) ^ α * ‖Hhat t ξ‖ ^ 2)) := by
    have hm_H : AEMeasurable (fun p : ℝ × E3 ↦ ENNReal.ofReal
        ((4 * Real.pi ^ 2 * ‖p.2‖ ^ 2) * ((p.1 + ε) ^ α * ‖Hhat p.1 p.2‖ ^ 2))) μR :=
      (((measurable_const.mul ((continuous_norm.comp continuous_snd).pow 2).measurable
        ).aemeasurable).mul
        ((((continuous_fst.add continuous_const).measurable.pow_const α).aemeasurable).mul
          (hHhat_m.norm.pow 2).aemeasurable)).ennreal_ofReal
    calc ∫⁻ t in Ioo (0 : ℝ) R, ∫⁻ x : E3, ENNReal.ofReal ((t + ε) ^ α * |w t x| ^ 2)
      _ = ∫⁻ t in Ioo (0 : ℝ) R, ENNReal.ofReal ((t + ε) ^ α) *
            ∫⁻ x : E3, ENNReal.ofReal (|w t x| ^ 2) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            simp_rw [ENNReal.ofReal_mul (hwt_pos t ht).le]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ∫⁻ t in Ioo (0 : ℝ) R, ENNReal.ofReal ((t + ε) ^ α) *
            ∫⁻ ξ : E3, ENNReal.ofReal (‖What t ξ‖ ^ 2) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hplanch_w t ht]
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) R, ∫⁻ ξ : E3,
            ENNReal.ofReal ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((t + ε) ^ α * ‖Hhat t ξ‖ ^ 2)) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun ξ ↦ ?_
            rw [← ENNReal.ofReal_mul (hwt_pos t ht).le]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := mul_le_mul_of_nonneg_left (hWhat_le t ξ) (hwt_pos t ht).le
            linarith
      _ = ∫⁻ ξ : E3, ∫⁻ t in Ioo (0 : ℝ) R,
            ENNReal.ofReal ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((t + ε) ^ α * ‖Hhat t ξ‖ ^ 2)) := by
          rw [← lintegral_prod _ hm_H, lintegral_prod_symm _ hm_H]
  -- Apply `weighted_mul_integral_norm_sq_dampedDuhamel_le` on each `ξ`-slice!
  have hdd_ξ (ξ : E3) : (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
        ∫ t in Ioo (0 : ℝ) R, (t + ε) ^ α * ‖Hhat t ξ‖ ^ 2 ≤
      (∫ t in Ioo (0 : ℝ) R, Φ (t, ξ)).re := by
    have hdd := weighted_mul_integral_norm_sq_dampedDuhamel_le hα hε
      (a := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) (by positivity) (hfhat_int_s ξ)
    have hH_eq (t : ℝ) :
        (∫ s in Ioo (0 : ℝ) t,
          (Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * (t - s))) : ℂ) * fhat s ξ) =
        Hhat t ξ := setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      congr 2; rw [show 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * (t - s) =
        4 * Real.pi ^ 2 * (t - s) * ‖ξ‖ ^ 2 by ring]
    simpa only [hH_eq] using hdd
  have hslice_le (ξ : E3) :
      ∫⁻ t in Ioo (0 : ℝ) R,
        ENNReal.ofReal ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((t + ε) ^ α * ‖Hhat t ξ‖ ^ 2)) ≤
      ENNReal.ofReal ((∫ t in Ioo (0 : ℝ) R, Φ (t, ξ)).re) := by
    have hdom_ξ : IntegrableOn (fun t ↦ (t + ε) ^ α * ‖Hhat t ξ‖ ^ 2) (Ioo (0 : ℝ) R) volume := by
      have hg := hfhat_int_s ξ
      set Mξ : ℝ := ∫ s in Ioo (0 : ℝ) R, ‖fhat s ξ‖
      have hH_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) : ‖Hhat t ξ‖ ≤ Mξ := by
        dsimp only [Hhat]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hsub : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) R := Ioo_subset_Ioo_right ht.2.le
        have hg_sub : IntegrableOn (fun s ↦ ‖fhat s ξ‖) (Ioo (0 : ℝ) t) volume :=
          hg.norm.mono_measure (Measure.restrict_mono hsub le_rfl)
        have hpt (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
            ‖(Real.exp (-(4 * Real.pi ^ 2 * (t - s) * ‖ξ‖ ^ 2)) : ℂ) * fhat s ξ‖ ≤ ‖fhat s ξ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hts : 0 ≤ 4 * Real.pi ^ 2 * (t - s) * ‖ξ‖ ^ 2 :=
            mul_nonneg (mul_nonneg (by positivity) (sub_pos.mpr hs.2).le) (sq_nonneg _)
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hts))
        have h1 : ∫ s in Ioo (0 : ℝ) t,
              ‖(Real.exp (-(4 * Real.pi ^ 2 * (t - s) * ‖ξ‖ ^ 2)) : ℂ) * fhat s ξ‖ ≤
            ∫ s in Ioo (0 : ℝ) t, ‖fhat s ξ‖ :=
          setIntegral_mono_on
            (hg_sub.mono'
              ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
                ).aestronglyMeasurable.mul
                (hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl))).norm
              ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt s hs))
            hg_sub measurableSet_Ioo hpt
        exact h1.trans (setIntegral_mono_set hg.norm (.of_forall fun _ ↦ norm_nonneg _)
          hsub.eventuallySubset)
      have hH_mξ : AEStronglyMeasurable (fun t ↦ Hhat t ξ) μt := by
        have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) p.1} :=
          (isOpen_lt continuous_const continuous_snd).measurableSet.inter
            (isOpen_lt continuous_snd continuous_fst).measurableSet
        have h1 : Continuous (fun p : ℝ × ℝ ↦
            (Real.exp (-(4 * Real.pi ^ 2 * (p.1 - p.2) * ‖ξ‖ ^ 2)) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
        have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fhat p.2 ξ) (μt.prod μt) :=
          hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        have hbig := (h1.aestronglyMeasurable.mul h2).indicator hset
        refine hbig.integral_prod_right'.congr
          ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
        dsimp only [Hhat]
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        by_cases hst : s ∈ Ioo (0 : ℝ) t
        · rw [indicator_of_mem (show s ∈ Ioo (0 : ℝ) R from ⟨hst.1, hst.2.trans ht.2⟩),
            indicator_of_mem hst,
            indicator_of_mem (show (t, s) ∈ {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) p.1} from hst)]
          rfl
        · by_cases hsR : s ∈ Ioo (0 : ℝ) R
          · rw [indicator_of_mem hsR, indicator_of_notMem hst,
              indicator_of_notMem
                (show (t, s) ∉ {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) p.1} from hst)]
          · rw [indicator_of_notMem hsR, indicator_of_notMem hst]
      refine (integrableOn_const (C := ε ^ α * Mξ ^ 2) (by simp)).mono'
        (((continuous_id.add continuous_const).measurable.pow_const α).aestronglyMeasurable.mul
          (hH_mξ.norm.pow 2))
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hwt_pos t ht).le (sq_nonneg _))]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε (by linarith [ht.1]) hα)
        (pow_le_pow_left₀ (norm_nonneg _) (hH_le t ht) 2) (sq_nonneg _) (Real.rpow_nonneg hε.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hdom_ξ.const_mul _)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        mul_nonneg (by positivity) (mul_nonneg (hwt_pos t ht).le (sq_nonneg _))),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (hdd_ξ ξ)
  have hre_nn (ξ : E3) : 0 ≤ (∫ t in Ioo (0 : ℝ) R, Φ (t, ξ)).re :=
    le_trans (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (hwt_pos t ht).le (sq_nonneg _))) (hdd_ξ ξ)
  refine hLHS_le.trans ((lintegral_mono hslice_le).trans_eq ?_)
  have hre_int : Integrable (fun ξ : E3 ↦ (∫ t in Ioo (0 : ℝ) R, Φ (t, ξ)).re) volume := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Prod.swap_prod_mk] using
      Complex.reCLM.integrable_comp hΦ_int.swap.integral_prod_left
  rw [← ofReal_integral_eq_lintegral_ofReal hre_int (.of_forall hre_nn), hRHS_eq]

end MeasureTheory
