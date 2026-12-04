module

public import PaperLib.Analysis.FractionalKineticKernel.TranslatedEstimates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Mixed Fractional-Laplacian Interpolation and Translated Difference Estimates

Building on `PaperLib.Analysis.FractionalKineticKernel.TranslatedEstimates`, this module
defines the mixed spatial-velocity singular fractional Laplacian `mixedFracLaplacian`, proves a
two-dimensional $L^1$ Gagliardo--Nirenberg interpolation inequality for it, establishes spatial
and velocity translated-difference $L^1$ bounds for mixed integer-plus-fractional derivatives of
`kineticHeatKernel`, and proves asymptotic sharpness of the linear spatial increment exponent
$\|a\|^{l_1}$ in the weighted spatial translated-difference estimate.

## Main declarations

* `FractionalKineticKernel.mixedFracLaplacian`, `FractionalKineticKernel.mixedFracLaplacian_def`,
  `FractionalKineticKernel.mixedFracLaplacian_zero`,
  `FractionalKineticKernel.singularFracLaplacian_translate`.
* `FractionalKineticKernel.integrable_and_norm_mixedFracLaplacian_le`.
* `FractionalKineticKernel.exists_spatial_transDiff_fracLaplacian_kineticHeatKernel_le`,
  `FractionalKineticKernel.exists_velocity_transDiff_fracLaplacian_kineticHeatKernel_le`.
* `FractionalKineticKernel.tendsto_weighted_spatial_transDiff_div_sublinear_atTop`,
  `FractionalKineticKernel.not_weighted_spatial_transDiff_sublinear_le`,
  `FractionalKineticKernel.tendsto_weighted_spatial_transDiff_two_div_sublinear_atTop`,
  `FractionalKineticKernel.not_weighted_spatial_transDiff_two_sublinear_le`.
-/

public section
noncomputable section
namespace FractionalKineticKernel

open Filter MeasureTheory Metric Module Real Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private Slice Calculus and Fractional-Laplacian Helpers -/

private theorem hasFDerivAt_inl_const {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (x : E₁) (v : E₂) :
    HasFDerivAt (fun y : E₁ ↦ (y, v)) (ContinuousLinearMap.inl ℝ E₁ E₂) x := by
  simpa [ContinuousLinearMap.inl] using
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) v x)

private theorem hasFDerivAt_const_inr {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (x : E₁) (v : E₂) :
    HasFDerivAt (fun u : E₂ ↦ (x, u)) (ContinuousLinearMap.inr ℝ E₁ E₂) v := by
  simpa [ContinuousLinearMap.inr] using
    (hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id v)

private theorem fderiv_slice_fst_eq {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} (hf : Differentiable ℝ f) (x : E₁) (v : E₂) :
    fderiv ℝ (fun y : E₁ ↦ f (y, v)) x =
      (fderiv ℝ f (x, v)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) :=
  ((hf (x, v)).hasFDerivAt.comp x (hasFDerivAt_inl_const x v)).fderiv

private theorem fderiv_slice_snd_eq {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} (hf : Differentiable ℝ f) (x : E₁) (v : E₂) :
    fderiv ℝ (fun u : E₂ ↦ f (x, u)) v =
      (fderiv ℝ f (x, v)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) :=
  ((hf (x, v)).hasFDerivAt.comp v (hasFDerivAt_const_inr x v)).fderiv

private theorem continuous_fderiv_slice_fst {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E₁ × E₂ → F} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : E₁ × E₂ ↦ fderiv ℝ (fun y : E₁ ↦ f (y, p.2)) p.1) := by
  rw [show (fun p : E₁ × E₂ ↦ fderiv ℝ (fun y : E₁ ↦ f (y, p.2)) p.1) =
      fun p : E₁ × E₂ ↦ (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E₁ E₂) from
    funext fun p ↦ fderiv_slice_fst_eq hf.differentiable_one p.1 p.2]
  exact ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) F).flip
    (ContinuousLinearMap.inl ℝ E₁ E₂)).continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem continuous_fderiv_slice_snd {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E₁ × E₂ → F} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : E₁ × E₂ ↦ fderiv ℝ (fun u : E₂ ↦ f (p.1, u)) p.2) := by
  rw [show (fun p : E₁ × E₂ ↦ fderiv ℝ (fun u : E₂ ↦ f (p.1, u)) p.2) =
      fun p : E₁ × E₂ ↦ (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E₁ E₂) from
    funext fun p ↦ fderiv_slice_snd_eq hf.differentiable_one p.1 p.2]
  exact ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) F).flip
    (ContinuousLinearMap.inr ℝ E₁ E₂)).continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem contDiff_one_fderiv_slice_fst {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E₁ × E₂ → F} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : E₁ × E₂ ↦ fderiv ℝ (fun y : E₁ ↦ f (y, p.2)) p.1) := by
  rw [show (fun p : E₁ × E₂ ↦ fderiv ℝ (fun y : E₁ ↦ f (y, p.2)) p.1) =
      fun p : E₁ × E₂ ↦ (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E₁ E₂) from
    funext fun p ↦ fderiv_slice_fst_eq (hf.of_le one_le_two).differentiable_one p.1 p.2]
  exact ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) F).flip
    (ContinuousLinearMap.inl ℝ E₁ E₂)).contDiff.comp (hf.fderiv_right le_rfl)

private theorem integrable_inv_norm_rpow_smul_sub_of_bounds
    {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {γ M₁ M₂ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {u : V → G} (hu_c1 : ContDiff ℝ 1 u)
    (h1 : ∀ y : V, ‖u y‖ ≤ M₁) (h2 : ∀ y : V, ‖fderiv ℝ u y‖ ≤ M₂) (x : V) :
    Integrable (fun b : V ↦
      (‖b‖ ^ ((Module.finrank ℝ V : ℝ) + γ))⁻¹ • (u x - u (x - b))) volume := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact (continuous_of_discreteTopology).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · set d : ℕ := Module.finrank ℝ V
    have hball : IntegrableOn (fun b : V ↦ M₂ * ‖b‖ ^ (1 - (d : ℝ) - γ))
        (ball (0 : V) 1) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := V) (mu := volume) (R := 1)
        (by linarith)).const_mul M₂
    have hcompl : IntegrableOn (fun b : V ↦ (2 * M₁) * ‖b‖ ^ (-(d : ℝ) - γ))
        (ball (0 : V) 1)ᶜ volume :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := V) (mu := volume)
        (R := 1 / 2) (by norm_num) (s := -(d : ℝ) - γ) |>.mpr (by linarith)).mono_set
          (fun b hb ↦ by
            simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
              mem_ball] at hb ⊢
            linarith)).const_mul _
    have hdom : Integrable (fun b : V ↦
        (ball (0 : V) 1).indicator (fun b : V ↦ M₂ * ‖b‖ ^ (1 - (d : ℝ) - γ)) b +
        ((ball (0 : V) 1)ᶜ).indicator (fun b : V ↦ (2 * M₁) * ‖b‖ ^ (-(d : ℝ) - γ)) b)
        volume :=
      (hball.integrable_indicator measurableSet_ball).add
        (hcompl.integrable_indicator measurableSet_ball.compl)
    have hmeas : AEStronglyMeasurable (fun b : V ↦
        (‖b‖ ^ ((d : ℝ) + γ))⁻¹ • (u x - u (x - b))) volume :=
      ((continuous_norm.measurable.pow_const _).inv.aestronglyMeasurable).smul
        (continuous_const.sub (hu_c1.continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : V))] with b hb
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (by simpa using hb)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hb_pos.le _)),
      ← Real.rpow_neg hb_pos.le, show -((d : ℝ) + γ) = -(d : ℝ) - γ by ring]
    by_cases hmem : b ∈ ball (0 : V) 1
    · simp only [indicator_of_mem hmem,
        indicator_of_notMem (show b ∉ (ball (0 : V) 1)ᶜ from fun h ↦ h hmem), add_zero]
      have hmv : ‖u x - u (x - b)‖ ≤ M₂ * ‖b‖ := by
        simpa [sub_sub_cancel] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hu_c1.differentiable_one z) (fun z _ ↦ h2 z) (mem_univ (x - b)) (mem_univ x)
      calc ‖b‖ ^ (-(d : ℝ) - γ) * ‖u x - u (x - b)‖
          ≤ ‖b‖ ^ (-(d : ℝ) - γ) * (M₂ * ‖b‖) :=
            mul_le_mul_of_nonneg_left hmv (Real.rpow_nonneg hb_pos.le _)
        _ = M₂ * (‖b‖ ^ (1 : ℝ) * ‖b‖ ^ (-(d : ℝ) - γ)) := by rw [Real.rpow_one]; ring
        _ = M₂ * ‖b‖ ^ (1 - (d : ℝ) - γ) := by rw [← Real.rpow_add hb_pos]; congr 2; ring
    · simp only [indicator_of_notMem hmem,
        indicator_of_mem (show b ∈ (ball (0 : V) 1)ᶜ from hmem), zero_add]
      have hbd : ‖u x - u (x - b)‖ ≤ 2 * M₁ :=
        (norm_sub_le _ _).trans (by linarith [h1 x, h1 (x - b)])
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hb_pos.le _)

/-! ### 1. Mixed Fractional Laplacian and 2D Gagliardo--Nirenberg Interpolation -/

section MixedFractionalLaplacian

/-- **Mixed spatial-velocity singular fractional Laplacian**
$\Lambda_x^{\gamma_1} \Lambda_v^{\gamma_2} w(x, v)$ on $V \times V$. -/
def mixedFracLaplacian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (γ₁ γ₂ : ℝ) (w : V × V → ℝ) (x v : V) : ℝ :=
  singularFracLaplacian γ₁ (fun y ↦ singularFracLaplacian γ₂ (fun u ↦ w (y, u)) v) x

theorem mixedFracLaplacian_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (γ₁ γ₂ : ℝ) (w : V × V → ℝ) (x v : V) :
    mixedFracLaplacian γ₁ γ₂ w x v =
      singularFracLaplacian γ₁ (fun y ↦ singularFracLaplacian γ₂ (fun u ↦ w (y, u)) v) x := by
  rfl

@[simp, grind =]
theorem mixedFracLaplacian_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (γ₁ γ₂ : ℝ) (x v : V) :
    mixedFracLaplacian γ₁ γ₂ (0 : V × V → ℝ) x v = 0 := by
  rw [mixedFracLaplacian_def]
  have hz : (fun y : V ↦ singularFracLaplacian γ₂ (fun u : V ↦ (0 : V × V → ℝ) (y, u)) v) =
      (0 : V → ℝ) := funext fun _ ↦ singularFracLaplacian_zero γ₂ v
  rw [hz, singularFracLaplacian_zero]

/-- Linearity of `singularFracLaplacian γ` on spatial/velocity translations when both shifted
singular integrals exist. -/
theorem singularFracLaplacian_translate {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (γ : ℝ) {u : V → ℝ} (a x : V)
    (h1 : Integrable (fun b : V ↦
      (u x - u (x - b)) / ‖b‖ ^ ((Module.finrank ℝ V : ℝ) + γ)) volume)
    (h2 : Integrable (fun b : V ↦
      (u (x - a) - u (x - a - b)) / ‖b‖ ^ ((Module.finrank ℝ V : ℝ) + γ)) volume) :
    singularFracLaplacian γ (fun y ↦ u y - u (y - a)) x =
      singularFracLaplacian γ u x - singularFracLaplacian γ u (x - a) := by
  simp_rw [singularFracLaplacian_def]
  rw [← mul_sub]; congr 1
  have hsplit : (fun b : V ↦ ((u x - u (x - a)) - (u (x - b) - u (x - b - a))) /
      ‖b‖ ^ ((Module.finrank ℝ V : ℝ) + γ)) =
      fun b : V ↦ (u x - u (x - b)) / ‖b‖ ^ ((Module.finrank ℝ V : ℝ) + γ) -
        (u (x - a) - u (x - a - b)) / ‖b‖ ^ ((Module.finrank ℝ V : ℝ) + γ) := by
    ext b; rw [show x - b - a = x - a - b by abel]; ring
  rw [hsplit, integral_sub h1 h2]

private theorem hasFDerivAt_and_continuous_singularFracLaplacian_fst
    {d : ℕ} {γ M₀ M₁ M₂ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {w : Euc d × Euc d → ℝ} (hw_c2 : ContDiff ℝ 2 w)
    (h0 : ∀ p : Euc d × Euc d, |w p| ≤ M₀)
    (hx : ∀ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖ ≤ M₁)
    (hv : ∀ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦ w (p.1, u)) p.2‖ ≤ M₁)
    (hxv : ∀ p : Euc d × Euc d,
      ‖fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖ ≤ M₂)
    (v : Euc d) :
    (∀ x : Euc d, HasFDerivAt
      (fun y : Euc d ↦ singularFracLaplacian γ (fun u ↦ w (y, u)) v)
      (fracLaplacianConst d γ • ∫ b : Euc d, (‖b‖ ^ ((d : ℝ) + γ))⁻¹ •
        (fderiv ℝ (fun y : Euc d ↦ w (y, v)) x -
          fderiv ℝ (fun y : Euc d ↦ w (y, v - b)) x)) x) ∧
    Continuous (fun x : Euc d ↦
      fderiv ℝ (fun y : Euc d ↦ singularFracLaplacian γ (fun u ↦ w (y, u)) v) x) := by
  set F : Euc d → Euc d → ℝ := fun x b ↦ (w (x, v) - w (x, v - b)) / ‖b‖ ^ ((d : ℝ) + γ)
  set F' : Euc d → Euc d → Euc d →L[ℝ] ℝ := fun x b ↦
    (‖b‖ ^ ((d : ℝ) + γ))⁻¹ •
      (fderiv ℝ (fun y : Euc d ↦ w (y, v)) x - fderiv ℝ (fun y : Euc d ↦ w (y, v - b)) x)
  have hdx_cont : Continuous (fun p : Euc d × Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1) :=
    continuous_fderiv_slice_fst (hw_c2.of_le one_le_two)
  have hdx_cd : ContDiff ℝ 1 (fun p : Euc d × Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1) :=
    contDiff_one_fderiv_slice_fst hw_c2
  have hF_meas : ∀ x : Euc d, AEStronglyMeasurable (F x) volume := fun x ↦
    ((continuous_const.sub (hw_c2.continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id)))).measurable.div
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
  have hF_int : ∀ x : Euc d, Integrable (F x) volume := fun x ↦ by
    have hcd1 : ContDiff ℝ 1 (fun u : Euc d ↦ w (x, u)) :=
      (hw_c2.of_le one_le_two).comp ((contDiff_const (c := x)).prodMk contDiff_id)
    have hint := integrable_inv_norm_rpow_smul_sub_of_bounds hγ₀ hγ₁ hcd1
      (fun u ↦ by simpa [Real.norm_eq_abs] using h0 (x, u)) (fun u ↦ hv (x, u)) v
    simpa [F, div_eq_inv_mul] using hint
  have hF'_meas : ∀ x : Euc d, AEStronglyMeasurable (F' x) volume := fun x ↦
    ((continuous_norm.measurable.pow_const _).inv.aestronglyMeasurable).smul
      ((continuous_const.sub (hdx_cont.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id)))).aestronglyMeasurable)
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hsub : Subsingleton (Euc d) := by subst hd0; infer_instance
    have hzero : ∀ x : Euc d, singularFracLaplacian γ (fun u ↦ w (x, u)) v = 0 := fun x ↦ by
      rw [singularFracLaplacian_def]
      simp [fun b : Euc d ↦ show w (x, v) - w (x, v - b) = 0 by
        rw [Subsingleton.elim (v - b) v, sub_self]]
    have hF'z : ∀ x b : Euc d,
        (‖b‖ ^ ((d : ℝ) + γ))⁻¹ • (fderiv ℝ (fun y : Euc d ↦ w (y, v)) x -
          fderiv ℝ (fun y : Euc d ↦ w (y, v - b)) x) = 0 := fun x b ↦ by
      simp [Subsingleton.elim (v - b) v]
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp_rw [hF'z, integral_zero, smul_zero]
      exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hzero)
    · have hf0 : (fun x : Euc d ↦
          fderiv ℝ (fun y : Euc d ↦ singularFracLaplacian γ (fun u ↦ w (y, u)) v) x) = 0 := by
        ext x dx; simp_rw [hzero]; simp
      rw [hf0]; exact continuous_const
  · have hNontriv : Nontrivial (Euc d) := ⟨0, EuclideanSpace.single ⟨0, hd_pos⟩ 1, fun h ↦ by
      have h0 := congrArg (fun z : Euc d ↦ z.ofLp ⟨0, hd_pos⟩) h; simp at h0⟩
    have hball : IntegrableOn (fun b : Euc d ↦ M₂ * ‖b‖ ^ (1 - (d : ℝ) - γ))
        (ball (0 : Euc d) 1) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := Euc d) (mu := volume) (R := 1)
        (by simp; linarith)).const_mul M₂
    have hcompl' : IntegrableOn (fun b : Euc d ↦ (2 * M₁) * ‖b‖ ^ (-(d : ℝ) - γ))
        (ball (0 : Euc d) 1)ᶜ volume :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := Euc d) (mu := volume)
        (R := 1 / 2) (by norm_num) (s := -(d : ℝ) - γ) |>.mpr (by simp; linarith)).mono_set
          (fun b hb ↦ by
            simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
              mem_ball] at hb ⊢
            linarith)).const_mul _
    set bnd : Euc d → ℝ := fun b ↦
      (ball (0 : Euc d) 1).indicator (fun b ↦ M₂ * ‖b‖ ^ (1 - (d : ℝ) - γ)) b +
        ((ball (0 : Euc d) 1)ᶜ).indicator (fun b ↦ (2 * M₁) * ‖b‖ ^ (-(d : ℝ) - γ)) b
    have hbnd_int : Integrable bnd volume :=
      (hball.integrable_indicator measurableSet_ball).add
        (hcompl'.integrable_indicator measurableSet_ball.compl)
    have hbnd_ae : ∀ᵐ b ∂volume, ∀ y ∈ (Set.univ : Set (Euc d)), ‖F' y b‖ ≤ bnd b := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc d))] with b hb y _
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (by simpa using hb)
      dsimp [F', bnd]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hb_pos.le _)),
        ← Real.rpow_neg hb_pos.le, show -((d : ℝ) + γ) = -(d : ℝ) - γ by ring]
      by_cases hmem : b ∈ ball (0 : Euc d) 1
      · simp only [indicator_of_mem hmem,
          indicator_of_notMem (show b ∉ (ball (0 : Euc d) 1)ᶜ from fun h ↦ h hmem), add_zero]
        have hcd_u : ContDiff ℝ 1 (fun u : Euc d ↦ fderiv ℝ (fun z : Euc d ↦ w (z, u)) y) :=
          hdx_cd.comp ((contDiff_const (c := y)).prodMk contDiff_id)
        have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun u _ ↦ hcd_u.differentiable_one u)
          (fun u _ ↦ hxv (y, u)) (mem_univ (v - b)) (mem_univ v)
        rw [sub_sub_cancel] at hmv
        calc ‖b‖ ^ (-(d : ℝ) - γ) * ‖fderiv ℝ (fun z : Euc d ↦ w (z, v)) y -
                fderiv ℝ (fun z : Euc d ↦ w (z, v - b)) y‖
            ≤ ‖b‖ ^ (-(d : ℝ) - γ) * (M₂ * ‖b‖) :=
              mul_le_mul_of_nonneg_left hmv (Real.rpow_nonneg hb_pos.le _)
          _ = M₂ * (‖b‖ ^ (1 : ℝ) * ‖b‖ ^ (-(d : ℝ) - γ)) := by rw [Real.rpow_one]; ring
          _ = M₂ * ‖b‖ ^ (1 - (d : ℝ) - γ) := by rw [← Real.rpow_add hb_pos]; congr 2; ring
      · simp only [indicator_of_notMem hmem,
          indicator_of_mem (show b ∈ (ball (0 : Euc d) 1)ᶜ from hmem), zero_add]
        have hbd : ‖fderiv ℝ (fun z : Euc d ↦ w (z, v)) y -
            fderiv ℝ (fun z : Euc d ↦ w (z, v - b)) y‖ ≤ 2 * M₁ :=
          (norm_sub_le _ _).trans (by linarith [hx (y, v), hx (y, v - b)])
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hb_pos.le _)
    have hdiff_pt : ∀ b : Euc d, ∀ x : Euc d,
        HasFDerivAt (fun y : Euc d ↦ F y b) (F' x b) x := fun b x ↦ by
      have h1 : HasFDerivAt (fun y : Euc d ↦ w (y, v))
          (fderiv ℝ (fun y : Euc d ↦ w (y, v)) x) x :=
        ((hw_c2.of_le one_le_two).comp
          (contDiff_id.prodMk (contDiff_const (c := v)))).differentiable_one x |>.hasFDerivAt
      have h2 : HasFDerivAt (fun y : Euc d ↦ w (y, v - b))
          (fderiv ℝ (fun y : Euc d ↦ w (y, v - b)) x) x :=
        ((hw_c2.of_le one_le_two).comp
          (contDiff_id.prodMk (contDiff_const (c := v - b)))).differentiable_one x |>.hasFDerivAt
      exact ((h1.sub h2).const_smul (‖b‖ ^ ((d : ℝ) + γ))⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [F, div_eq_inv_mul])
    have hderiv : ∀ x : Euc d, HasFDerivAt
        (fun y : Euc d ↦ singularFracLaplacian γ (fun u ↦ w (y, u)) v)
        (fracLaplacianConst d γ • ∫ b : Euc d, F' x b) x := fun x ↦ by
      have hint_f := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
        (x₀ := x) univ_mem (Eventually.of_forall hF_meas) (hF_int x) (hF'_meas x)
        hbnd_ae hbnd_int (Eventually.of_forall fun b y _ ↦ hdiff_pt b y)
      exact (hint_f.const_smul (fracLaplacianConst d γ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [singularFracLaplacian_def, F])
    have hF'_cont_x : ∀ b : Euc d, Continuous (fun x : Euc d ↦ F' x b) := fun b ↦ by
      dsimp only [F']
      exact Continuous.const_smul
        ((hdx_cont.comp (continuous_id.prodMk (continuous_const (y := v)))).sub
          (hdx_cont.comp (continuous_id.prodMk (continuous_const (y := v - b)))))
        (‖b‖ ^ ((d : ℝ) + γ))⁻¹
    have hint_cont : Continuous (fun x : Euc d ↦ ∫ b : Euc d, F' x b) :=
      MeasureTheory.continuous_of_dominated hF'_meas
        (fun x ↦ hbnd_ae.mono fun b hb ↦ hb x (mem_univ x)) hbnd_int
        (Eventually.of_forall hF'_cont_x)
    refine ⟨hderiv, ?_⟩
    rw [show (fun x : Euc d ↦ fderiv ℝ (fun y : Euc d ↦
          singularFracLaplacian γ (fun u ↦ w (y, u)) v) x) =
        fun x : Euc d ↦ fracLaplacianConst d γ • ∫ b : Euc d, F' x b from
        funext fun x ↦ (hderiv x).fderiv]
    exact hint_cont.const_smul (fracLaplacianConst d γ)

/-- **Two-dimensional $L^1$ fractional Gagliardo--Nirenberg interpolation** for
`mixedFracLaplacian γ₁ γ₂ w` on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`.
The hypothesis `hd : 1 ≤ d` is retained for API uniformity with the fractional kinetic
kernel estimates. -/
theorem integrable_and_norm_mixedFracLaplacian_le
    {d : ℕ} (hd : 1 ≤ d) {γ₁ γ₂ M₀ M₁ M₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1) (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1)
    {w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hw_c2 : ContDiff ℝ 2 w)
    (h0 : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), |w p| ≤ M₀)
    (hx : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ w (y, p.2)) p.1‖ ≤ M₁)
    (hv : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦ w (p.1, u)) p.2‖ ≤ M₁)
    (hxv : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ w (y, u)) p.1) p.2‖ ≤ M₂)
    (hw_int : Integrable w volume)
    (hdx_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ w (y, p.2)) p.1‖) volume)
    (hdv_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦ w (p.1, u)) p.2‖) volume)
    (hdxv_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ w (y, u)) p.1) p.2‖) volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mixedFracLaplacian γ₁ γ₂ w p.1 p.2) volume ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      |mixedFracLaplacian γ₁ γ₂ w p.1 p.2|) ≤
      fracLaplacianInterpConst d γ₁ * fracLaplacianInterpConst d γ₂ * (d : ℝ) ^ γ₁ *
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), |w p|) ^
          ((1 - γ₁) * (1 - γ₂)) *
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ w (y, p.2)) p.1‖) ^
          (γ₁ * (1 - γ₂)) *
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦ w (p.1, u)) p.2‖) ^
          ((1 - γ₁) * γ₂) *
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ w (y, u)) p.1) p.2‖) ^
          (γ₁ * γ₂) := by
  have _ := hd
  set C₁ : ℝ := fracLaplacianInterpConst d γ₁
  set C₂ : ℝ := fracLaplacianInterpConst d γ₂
  have hC₂ : 0 ≤ C₂ := fracLaplacianInterpConst_nonneg d hγ₂.1 hγ₂.2
  set W : Euc d × Euc d → ℝ := fun p ↦ singularFracLaplacian γ₂ (fun u ↦ w (p.1, u)) p.2
  have hw_c1_snd : ∀ x : Euc d, ContDiff ℝ 1 (fun v : Euc d ↦ w (x, v)) := fun x ↦
    (hw_c2.of_le one_le_two).comp ((contDiff_const (c := x)).prodMk contDiff_id)
  obtain ⟨hW_int, hW_le⟩ := norm_singularFracLaplacian_slice_snd_le hγ₂.1 hγ₂.2 hw_c1_snd
    hw_int hdv_int
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hW_le
  have hW_prop : ∀ v : Euc d,
      (∀ x : Euc d, HasFDerivAt (fun y : Euc d ↦ W (y, v))
        (fracLaplacianConst d γ₂ • ∫ b : Euc d, (‖b‖ ^ ((d : ℝ) + γ₂))⁻¹ •
          (fderiv ℝ (fun y : Euc d ↦ w (y, v)) x -
            fderiv ℝ (fun y : Euc d ↦ w (y, v - b)) x)) x) ∧
      Continuous (fun x : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ W (y, v)) x) := fun v ↦
    hasFDerivAt_and_continuous_singularFracLaplacian_fst hγ₂.1 hγ₂.2 hw_c2 h0 hx hv hxv v
  have hW_c1_fst : ∀ v : Euc d, ContDiff ℝ 1 (fun x : Euc d ↦ W (x, v)) := fun v ↦
    contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hW_prop v |>.1 x).differentiableAt, (hW_prop v).2⟩
  have hdx_cd : ContDiff ℝ 1 (fun p : Euc d × Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1) :=
    contDiff_one_fderiv_slice_fst hw_c2
  let b : OrthonormalBasis (Fin d) ℝ (Euc d) := EuclideanSpace.basisFun (Fin d) ℝ
  let g : Fin d → Euc d × Euc d → ℝ := fun i p ↦
    fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1 (b i)
  have hdx_pt : ∀ p : Euc d × Euc d, ∀ i : Fin d,
      fderiv ℝ (fun y : Euc d ↦ W (y, p.2)) p.1 (b i) =
        singularFracLaplacian γ₂ (fun u ↦ g i (p.1, u)) p.2 := fun p i ↦ by
    have hfd := ((hW_prop p.2).1 p.1).fderiv
    rw [hfd, smul_apply, smul_eq_mul, singularFracLaplacian_def]
    simp only [finrank_euclideanSpace, Fintype.card_fin]; congr 1
    have hcd_u : ContDiff ℝ 1 (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) :=
      hdx_cd.comp ((contDiff_const (c := p.1)).prodMk contDiff_id)
    have hF'_int : Integrable (fun z : Euc d ↦ (‖z‖ ^ ((d : ℝ) + γ₂))⁻¹ •
        (fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1 -
          fderiv ℝ (fun y : Euc d ↦ w (y, p.2 - z)) p.1)) volume := by
      simpa only [finrank_euclideanSpace, Fintype.card_fin] using
        integrable_inv_norm_rpow_smul_sub_of_bounds hγ₂.1 hγ₂.2 hcd_u
          (fun u ↦ hx (p.1, u)) (fun u ↦ hxv (p.1, u)) p.2
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (b i)).integral_comp_comm hF'_int
    simp only [ContinuousLinearMap.apply_apply] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change ((‖z‖ ^ ((d : ℝ) + γ₂))⁻¹ • (fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1 -
        fderiv ℝ (fun y : Euc d ↦ w (y, p.2 - z)) p.1)) (b i) =
      (g i (p.1, p.2) - g i (p.1, p.2 - z)) / ‖z‖ ^ ((d : ℝ) + γ₂)
    simp [g, div_eq_inv_mul]
  have hg_slice : ∀ i : Fin d,
      Integrable (fun p : Euc d × Euc d ↦ singularFracLaplacian γ₂ (fun u ↦ g i (p.1, u)) p.2)
        volume ∧
      (∫ p : Euc d × Euc d, |singularFracLaplacian γ₂ (fun u ↦ g i (p.1, u)) p.2|) ≤
        C₂ * (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖) ^ (1 - γ₂) *
          (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦
            fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖) ^ γ₂ := fun i ↦ by
    have hgi_cd : ContDiff ℝ 1 (g i) := (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp hdx_cd
    have hgi_c1 : ∀ x : Euc d, ContDiff ℝ 1 (fun u : Euc d ↦ g i (x, u)) := fun x ↦
      hgi_cd.comp ((contDiff_const (c := x)).prodMk contDiff_id)
    have hgi_int : Integrable (g i) volume := by
      refine hdx_int.mono' hgi_cd.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
      calc ‖g i p‖ ≤ ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖ * ‖b i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖ := by rw [hb1, mul_one]
    have hdgi_le : ∀ p : Euc d × Euc d,
        ‖fderiv ℝ (fun u : Euc d ↦ g i (p.1, u)) p.2‖ ≤
          ‖fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖ := fun p ↦ by
      have hcd_u : ContDiff ℝ 1 (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) :=
        hdx_cd.comp ((contDiff_const (c := p.1)).prodMk contDiff_id)
      have hfd_eq : fderiv ℝ (fun u : Euc d ↦ g i (p.1, u)) p.2 =
          (ContinuousLinearMap.apply ℝ ℝ (b i)).comp
            (fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2) :=
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp p.2
          (hcd_u.differentiable_one p.2).hasFDerivAt).fderiv
      rw [hfd_eq]
      refine ((ContinuousLinearMap.apply ℝ ℝ (b i)).opNorm_comp_le _).trans ?_
      have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
      have hap : ‖ContinuousLinearMap.apply ℝ ℝ (b i)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
          simpa [hb1] using L.le_opNorm (b i)
      simpa using mul_le_mul_of_nonneg_right hap (norm_nonneg _)
    have hdgi_int : Integrable (fun p : Euc d × Euc d ↦
        ‖fderiv ℝ (fun u : Euc d ↦ g i (p.1, u)) p.2‖) volume :=
      hdxv_int.mono' (continuous_fderiv_slice_snd hgi_cd).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdgi_le p)
    obtain ⟨hgi_sl_int, hgi_sl_le⟩ :=
      norm_singularFracLaplacian_slice_snd_le hγ₂.1 hγ₂.2 hgi_c1 hgi_int hdgi_int
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hgi_sl_le
    refine ⟨hgi_sl_int, hgi_sl_le.trans ?_⟩
    have h1 : (∫ p : Euc d × Euc d, |g i p|) ≤
        ∫ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖ := by
      refine integral_mono hgi_int.abs hdx_int fun p ↦ ?_
      have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
      calc |g i p| = ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1 (b i)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖ * ‖b i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖ := by rw [hb1, mul_one]
    have h2 : (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦ g i (p.1, u)) p.2‖) ≤
        ∫ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦
          fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖ :=
      integral_mono hdgi_int hdxv_int hdgi_le
    have ha0 : 0 ≤ ∫ p : Euc d × Euc d, |g i p| := integral_nonneg fun _ ↦ abs_nonneg _
    have hb0 : 0 ≤ ∫ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦ g i (p.1, u)) p.2‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hpow1 := Real.rpow_le_rpow ha0 h1 (by linarith [hγ₂.2] : 0 ≤ 1 - γ₂)
    have hpow2 := Real.rpow_le_rpow hb0 h2 hγ₂.1.le
    gcongr
  have hsum_int : Integrable (fun p : Euc d × Euc d ↦
      ∑ i : Fin d, |singularFracLaplacian γ₂ (fun u ↦ g i (p.1, u)) p.2|) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hg_slice i).1.abs
  have hdx_pt_norm : ∀ p : Euc d × Euc d,
      ‖fderiv ℝ (fun y : Euc d ↦ W (y, p.2)) p.1‖ ≤
        ∑ i : Fin d, |singularFracLaplacian γ₂ (fun u ↦ g i (p.1, u)) p.2| := fun p ↦ by
    refine ((fderiv ℝ (fun y : Euc d ↦ W (y, p.2)) p.1).opNorm_le_sum_norm_apply_orthonormalBasis
      b).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hdx_pt p i, Real.norm_eq_abs]
  have hW_dx_int : Integrable (fun p : Euc d × Euc d ↦
      ‖fderiv ℝ (fun x : Euc d ↦ W (x, p.2)) p.1‖) volume := by
    have hskew : MeasurePreserving (fun q : Euc d × (Euc d × Euc d) ↦ (q.1, (q.2.1, q.2.2 - q.1)))
        (volume.prod volume) (volume.prod volume) := by
      refine MeasureTheory.MeasurePreserving.skew_product
        (g := fun (z : Euc d) (p : Euc d × Euc d) ↦ (p.1, p.2 - z))
        (MeasureTheory.MeasurePreserving.id volume)
        (measurable_snd.fst.prodMk (measurable_snd.snd.sub measurable_fst))
        (Filter.Eventually.of_forall fun z ↦ ?_)
      change Measure.map (Prod.map id (· - z)) (volume : Measure (Euc d × Euc d)) = volume
      rw [Measure.volume_eq_prod, ← Measure.map_prod_map volume volume measurable_id
        (measurable_sub_const z), Measure.map_id, MeasureTheory.map_sub_right_eq_self volume z]
    have hqmp : MeasureTheory.QuasiMeasurePreserving
        (fun q : (Euc d × Euc d) × Euc d ↦ (q.1.1, q.1.2 - q.2))
        (volume.prod volume) volume :=
      MeasureTheory.Measure.quasiMeasurePreserving_snd.comp
        (hskew.comp MeasureTheory.Measure.measurePreserving_swap).quasiMeasurePreserving
    have hker_meas : AEStronglyMeasurable (fun q : (Euc d × Euc d) × Euc d ↦
        (‖q.2‖ ^ ((d : ℝ) + γ₂))⁻¹ •
          (fderiv ℝ (fun y : Euc d ↦ w (y, q.1.2)) q.1.1 -
            fderiv ℝ (fun y : Euc d ↦ w (y, q.1.2 - q.2)) q.1.1)) (volume.prod volume) :=
      ((continuous_snd.norm.measurable.pow_const _).inv.aestronglyMeasurable).smul
        ((continuous_fderiv_slice_fst (hw_c2.of_le one_le_two)).aestronglyMeasurable.comp_fst.sub
          ((continuous_fderiv_slice_fst
            (hw_c2.of_le one_le_two)).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp))
    have hmeas_int : AEStronglyMeasurable (fun p : Euc d × Euc d ↦
        fderiv ℝ (fun x : Euc d ↦ W (x, p.2)) p.1) volume := by
      rw [show (fun p : Euc d × Euc d ↦ fderiv ℝ (fun x : Euc d ↦ W (x, p.2)) p.1) =
          fun p : Euc d × Euc d ↦ fracLaplacianConst d γ₂ •
            ∫ z : Euc d, (‖z‖ ^ ((d : ℝ) + γ₂))⁻¹ •
              (fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1 -
                fderiv ℝ (fun y : Euc d ↦ w (y, p.2 - z)) p.1) from
        funext fun p ↦ ((hW_prop p.2).1 p.1).fderiv]
      exact hker_meas.integral_prod_right'.const_smul (fracLaplacianConst d γ₂)
    refine hsum_int.mono' hmeas_int.norm (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hdx_pt_norm p
  obtain ⟨hfinal_int, hfinal_le⟩ :=
    norm_singularFracLaplacian_slice_fst_le hγ₁.1 hγ₁.2 hW_c1_fst hW_int hW_dx_int
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hfinal_le
  refine ⟨hfinal_int, hfinal_le.trans ?_⟩
  have hW_dx_le : (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun x : Euc d ↦ W (x, p.2)) p.1‖) ≤
      (d : ℝ) * (C₂ *
        (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖) ^ (1 - γ₂) *
        (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦
          fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖) ^ γ₂) := by
    calc (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun x : Euc d ↦ W (x, p.2)) p.1‖)
        ≤ ∫ p : Euc d × Euc d,
            ∑ i : Fin d, |singularFracLaplacian γ₂ (fun u ↦ g i (p.1, u)) p.2| :=
          integral_mono hW_dx_int hsum_int hdx_pt_norm
      _ = ∑ i : Fin d, ∫ p : Euc d × Euc d,
            |singularFracLaplacian γ₂ (fun u ↦ g i (p.1, u)) p.2| :=
          MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hg_slice i).1.abs
      _ ≤ ∑ _i : Fin d, C₂ *
            (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖) ^ (1 - γ₂) *
            (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦
              fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖) ^ γ₂ :=
          Finset.sum_le_sum fun i _ ↦ (hg_slice i).2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  set A₀ : ℝ := ∫ p : Euc d × Euc d, |w p|
  set A₁ : ℝ := ∫ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖
  set A₂ : ℝ := ∫ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦ w (p.1, u)) p.2‖
  set A₁₂ : ℝ := ∫ p : Euc d × Euc d,
    ‖fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖
  have hA₀ : 0 ≤ A₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have hA₁ : 0 ≤ A₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hA₂ : 0 ≤ A₂ := integral_nonneg fun _ ↦ norm_nonneg _
  have hA₁₂ : 0 ≤ A₁₂ := integral_nonneg fun _ ↦ norm_nonneg _
  have hW_nn : 0 ≤ ∫ p : Euc d × Euc d, |W p| := integral_nonneg fun _ ↦ abs_nonneg _
  have hWdx_nn : 0 ≤ ∫ p : Euc d × Euc d, ‖fderiv ℝ (fun x : Euc d ↦ W (x, p.2)) p.1‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hp1 := Real.rpow_le_rpow hW_nn hW_le (z := 1 - γ₁) (by linarith [hγ₁.2])
  have hp2 := Real.rpow_le_rpow hWdx_nn hW_dx_le (z := γ₁) hγ₁.1.le
  have hexp1 : (C₂ * A₀ ^ (1 - γ₂) * A₂ ^ γ₂) ^ (1 - γ₁) =
      C₂ ^ (1 - γ₁) * A₀ ^ ((1 - γ₁) * (1 - γ₂)) * A₂ ^ ((1 - γ₁) * γ₂) := by
    rw [Real.mul_rpow (mul_nonneg hC₂ (Real.rpow_nonneg hA₀ _)) (Real.rpow_nonneg hA₂ _),
      Real.mul_rpow hC₂ (Real.rpow_nonneg hA₀ _),
      ← Real.rpow_mul hA₀, ← Real.rpow_mul hA₂, mul_comm (1 - γ₂) (1 - γ₁), mul_comm γ₂ (1 - γ₁)]
  have hexp2 : ((d : ℝ) * (C₂ * A₁ ^ (1 - γ₂) * A₁₂ ^ γ₂)) ^ γ₁ =
      (d : ℝ) ^ γ₁ * C₂ ^ γ₁ * A₁ ^ (γ₁ * (1 - γ₂)) * A₁₂ ^ (γ₁ * γ₂) := by
    rw [Real.mul_rpow (Nat.cast_nonneg d)
        (mul_nonneg (mul_nonneg hC₂ (Real.rpow_nonneg hA₁ _)) (Real.rpow_nonneg hA₁₂ _)),
      Real.mul_rpow (mul_nonneg hC₂ (Real.rpow_nonneg hA₁ _)) (Real.rpow_nonneg hA₁₂ _),
      Real.mul_rpow hC₂ (Real.rpow_nonneg hA₁ _),
      ← Real.rpow_mul hA₁, ← Real.rpow_mul hA₁₂, mul_comm (1 - γ₂) γ₁, mul_comm γ₂ γ₁]
    ring
  have hC₂_pow : C₂ ^ (1 - γ₁) * C₂ ^ γ₁ = C₂ := by
    rcases hC₂.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (sub_ne_zero.mpr hγ₁.2.ne'), Real.zero_rpow hγ₁.1.ne', mul_zero]
    · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  calc C₁ * (∫ p : Euc d × Euc d, |W p|) ^ (1 - γ₁) *
        (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun x : Euc d ↦ W (x, p.2)) p.1‖) ^ γ₁
      ≤ C₁ * (C₂ * A₀ ^ (1 - γ₂) * A₂ ^ γ₂) ^ (1 - γ₁) *
          ((d : ℝ) * (C₂ * A₁ ^ (1 - γ₂) * A₁₂ ^ γ₂)) ^ γ₁ := by
        have hC₁ : 0 ≤ C₁ := fracLaplacianInterpConst_nonneg d hγ₁.1 hγ₁.2
        gcongr
    _ = C₁ * (C₂ ^ (1 - γ₁) * C₂ ^ γ₁) * (d : ℝ) ^ γ₁ *
          A₀ ^ ((1 - γ₁) * (1 - γ₂)) * A₁ ^ (γ₁ * (1 - γ₂)) *
          A₂ ^ ((1 - γ₁) * γ₂) * A₁₂ ^ (γ₁ * γ₂) := by
        rw [hexp1, hexp2]; ring
    _ = _ := by rw [hC₂_pow]

end MixedFractionalLaplacian

/-! ### 2. Mixed Fractional-Derivative Translated Difference Bounds -/

section FractionalTranslatedDifferenceEstimates

private theorem fderiv_comp_sub_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a x : E}
    (hf : DifferentiableAt ℝ f (x - a)) :
    fderiv ℝ (fun y : E ↦ f (y - a)) x = fderiv ℝ f (x - a) :=
  (hf.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)).fderiv

private theorem kineticHeatKernel_transDiff_slice_bounds
    {d : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (j₁ j₂ : ℕ) (dx : Fin j₁ → Euc d) (dv : Fin j₂ → Euc d) (s : Euc d × Euc d) :
    let H : Euc d × Euc d → ℝ := fun q ↦ kineticHeatKernel α t q.1 q.2
    let w : Euc d × Euc d → ℝ := fun p ↦
      mixedIteratedFDeriv j₁ j₂ H p.1 p.2 dx dv -
      mixedIteratedFDeriv j₁ j₂ H (p - s).1 (p - s).2 dx dv
    let P : ℝ := (∏ i, ‖dx i‖) * ∏ j, ‖dv j‖
    ContDiff ℝ 2 w ∧
    (∃ M₀ M₁ M₂ : ℝ,
      (∀ p : Euc d × Euc d, |w p| ≤ M₀) ∧
      (∀ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖ ≤ M₁) ∧
      (∀ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦ w (p.1, u)) p.2‖ ≤ M₁) ∧
      (∀ p : Euc d × Euc d,
        ‖fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖ ≤ M₂)) ∧
    (∀ p : Euc d × Euc d, |w p| ≤
      P * ‖mixedIteratedFDeriv j₁ j₂ H p.1 p.2 -
        mixedIteratedFDeriv j₁ j₂ H (p - s).1 (p - s).2‖) ∧
    (∀ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖ ≤
      P * ‖mixedIteratedFDeriv (j₁ + 1) j₂ H p.1 p.2 -
        mixedIteratedFDeriv (j₁ + 1) j₂ H (p - s).1 (p - s).2‖) ∧
    (∀ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦ w (p.1, u)) p.2‖ ≤
      P * ‖mixedIteratedFDeriv j₁ (j₂ + 1) H p.1 p.2 -
        mixedIteratedFDeriv j₁ (j₂ + 1) H (p - s).1 (p - s).2‖) ∧
    (∀ p : Euc d × Euc d,
      ‖fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖ ≤
      P * ‖mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) H p.1 p.2 -
        mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) H (p - s).1 (p - s).2‖) := by
  intro H w P
  have hP : 0 ≤ P := by positivity
  have hcd_all : ContDiff ℝ ∞ H := contDiff_kineticHeatKernel hα ht
  let ev : (Euc d [×j₁]→L[ℝ] (Euc d [×j₂]→L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j₂ ↦ Euc d) ℝ dv).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j₁ ↦ Euc d) _ dx)
  set K : Euc d × Euc d → ℝ := fun p ↦ mixedIteratedFDeriv j₁ j₂ H p.1 p.2 dx dv
  have hK_cd : ContDiff ℝ 2 K :=
    ev.contDiff.comp (contDiff_mixedIteratedFDeriv (hcd_all.of_le (by simp)))
  have hw_c2 : ContDiff ℝ 2 w :=
    hK_cd.sub (hK_cd.comp (contDiff_id.sub contDiff_const))
  have hK_dx : ∀ x u dx₀ : Euc d,
      fderiv ℝ (fun y : Euc d ↦ K (y, u)) x dx₀ =
        mixedIteratedFDeriv (j₁ + 1) j₂ H x u (Fin.cons dx₀ dx) dv := fun x u dx₀ ↦ by
    have hcd_x : Differentiable ℝ (fun y : Euc d ↦ mixedIteratedFDeriv j₁ j₂ H y u) :=
      ((contDiff_mixedIteratedFDeriv (k := 1) (m := j₁) (n := j₂)
        (hcd_all.of_le (by simp))).comp
        (contDiff_id.prodMk (contDiff_const (c := u)))).differentiable_one
    have hcomp := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L dx₀)
      ((ev.hasFDerivAt.comp x (hcd_x x).hasFDerivAt).fderiv)
    change fderiv ℝ (ev ∘ fun y : Euc d ↦ mixedIteratedFDeriv j₁ j₂ H y u) x dx₀ = _ at hcomp
    change fderiv ℝ (ev ∘ fun y : Euc d ↦ mixedIteratedFDeriv j₁ j₂ H y u) x dx₀ = _
    rw [hcomp]
    simp only [ev, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    exact fderiv_fst_mixedIteratedFDeriv_apply j₁ j₂ H x u dx₀ dx dv
  have hK_dv : ∀ x v dv₀ : Euc d,
      fderiv ℝ (fun u : Euc d ↦ K (x, u)) v dv₀ =
        mixedIteratedFDeriv j₁ (j₂ + 1) H x v dx (Fin.cons dv₀ dv) := fun x v dv₀ ↦ by
    have hcd_v : Differentiable ℝ (fun u : Euc d ↦ mixedIteratedFDeriv j₁ j₂ H x u) :=
      ((contDiff_mixedIteratedFDeriv (k := 1) (m := j₁) (n := j₂)
        (hcd_all.of_le (by simp))).comp
        ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable_one
    have hcomp := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L dv₀)
      ((ev.hasFDerivAt.comp v (hcd_v v).hasFDerivAt).fderiv)
    change fderiv ℝ (ev ∘ fun u : Euc d ↦ mixedIteratedFDeriv j₁ j₂ H x u) v dv₀ = _ at hcomp
    change fderiv ℝ (ev ∘ fun u : Euc d ↦ mixedIteratedFDeriv j₁ j₂ H x u) v dv₀ = _
    rw [hcomp]
    simp only [ev, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    exact fderiv_snd_mixedIteratedFDeriv_apply (hcd_all.of_le (by simp)) x v dv₀ dx dv
  have hw_dx : ∀ x u dx₀ : Euc d,
      fderiv ℝ (fun y : Euc d ↦ w (y, u)) x dx₀ =
        (mixedIteratedFDeriv (j₁ + 1) j₂ H x u -
          mixedIteratedFDeriv (j₁ + 1) j₂ H (x - s.1) (u - s.2)) (Fin.cons dx₀ dx) dv :=
    fun x u dx₀ ↦ by
    have hK_u : ContDiff ℝ 1 (fun y : Euc d ↦ K (y, u)) :=
      (hK_cd.of_le one_le_two).comp (contDiff_id.prodMk (contDiff_const (c := u)))
    have hK_us : ContDiff ℝ 1 (fun y : Euc d ↦ K (y, u - s.2)) :=
      (hK_cd.of_le one_le_two).comp (contDiff_id.prodMk (contDiff_const (c := u - s.2)))
    have hK_us_sh : ContDiff ℝ 1 (fun y : Euc d ↦ K (y - s.1, u - s.2)) :=
      hK_us.comp (contDiff_id.sub contDiff_const)
    have hsh := fderiv_comp_sub_const (a := s.1) (hK_us.differentiable_one (x - s.1))
    rw [show (fun y : Euc d ↦ w (y, u)) =
        (fun y : Euc d ↦ K (y, u)) - (fun y : Euc d ↦ K (y - s.1, u - s.2)) from rfl,
      fderiv_sub (hK_u.differentiable_one x) (hK_us_sh.differentiable_one x),
      FunLike.coe_sub, Pi.sub_apply, hsh, hK_dx, hK_dx]
    simp
  have hw_dv : ∀ x v dv₀ : Euc d,
      fderiv ℝ (fun u : Euc d ↦ w (x, u)) v dv₀ =
        (mixedIteratedFDeriv j₁ (j₂ + 1) H x v -
          mixedIteratedFDeriv j₁ (j₂ + 1) H (x - s.1) (v - s.2)) dx (Fin.cons dv₀ dv) :=
    fun x v dv₀ ↦ by
    have hK_x : ContDiff ℝ 1 (fun u : Euc d ↦ K (x, u)) :=
      (hK_cd.of_le one_le_two).comp ((contDiff_const (c := x)).prodMk contDiff_id)
    have hK_xs : ContDiff ℝ 1 (fun u : Euc d ↦ K (x - s.1, u)) :=
      (hK_cd.of_le one_le_two).comp ((contDiff_const (c := x - s.1)).prodMk contDiff_id)
    have hK_xs_sh : ContDiff ℝ 1 (fun u : Euc d ↦ K (x - s.1, u - s.2)) :=
      hK_xs.comp (contDiff_id.sub contDiff_const)
    have hsh := fderiv_comp_sub_const (a := s.2) (hK_xs.differentiable_one (v - s.2))
    rw [show (fun u : Euc d ↦ w (x, u)) =
        (fun u : Euc d ↦ K (x, u)) - (fun u : Euc d ↦ K (x - s.1, u - s.2)) from rfl,
      fderiv_sub (hK_x.differentiable_one v) (hK_xs_sh.differentiable_one v),
      FunLike.coe_sub, Pi.sub_apply, hsh, hK_dv, hK_dv]
    simp
  have hw_dxv : ∀ x v dv₀ dx₀ : Euc d,
      fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) x) v dv₀ dx₀ =
        (mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) H x v -
          mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) H (x - s.1) (v - s.2))
          (Fin.cons dx₀ dx) (Fin.cons dv₀ dv) := fun x v dv₀ dx₀ ↦ by
    have hcd_dx : ContDiff ℝ 1 (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) x) :=
      (contDiff_one_fderiv_slice_fst hw_c2).comp ((contDiff_const (c := x)).prodMk contDiff_id)
    have hcomp₁ := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L dv₀)
      (((ContinuousLinearMap.apply ℝ ℝ dx₀).hasFDerivAt.comp v
        (hcd_dx.differentiable_one v).hasFDerivAt).fderiv)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hcomp₁
    rw [← hcomp₁]
    let ev2 : (Euc d [×(j₁ + 1)]→L[ℝ] (Euc d [×j₂]→L[ℝ] ℝ)) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j₂ ↦ Euc d) ℝ dv).comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j₁ + 1) ↦ Euc d) _ (Fin.cons dx₀ dx))
    have hcd_v2 : ContDiff ℝ 1 (fun p : Euc d × Euc d ↦
        mixedIteratedFDeriv (j₁ + 1) j₂ H p.1 p.2) :=
      contDiff_mixedIteratedFDeriv (hcd_all.of_le (by simp))
    have h1_cd : ContDiff ℝ 1 (fun u : Euc d ↦ ev2 (mixedIteratedFDeriv (j₁ + 1) j₂ H x u)) :=
      ev2.contDiff.comp (hcd_v2.comp ((contDiff_const (c := x)).prodMk contDiff_id))
    have h2_cd : ContDiff ℝ 1
        (fun u : Euc d ↦ ev2 (mixedIteratedFDeriv (j₁ + 1) j₂ H (x - s.1) u)) :=
      ev2.contDiff.comp (hcd_v2.comp ((contDiff_const (c := x - s.1)).prodMk contDiff_id))
    have h2_sh : ContDiff ℝ 1
        (fun u : Euc d ↦ ev2 (mixedIteratedFDeriv (j₁ + 1) j₂ H (x - s.1) (u - s.2))) :=
      h2_cd.comp (contDiff_id.sub contDiff_const)
    have hfn_eq : (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) x dx₀) =
        (fun u : Euc d ↦ ev2 (mixedIteratedFDeriv (j₁ + 1) j₂ H x u)) -
          (fun u : Euc d ↦ ev2 (mixedIteratedFDeriv (j₁ + 1) j₂ H (x - s.1) (u - s.2))) := by
      funext u; rw [hw_dx]; simp [ev2]
    have h_ev2_deriv : ∀ x' v' : Euc d,
        fderiv ℝ (fun u : Euc d ↦ ev2 (mixedIteratedFDeriv (j₁ + 1) j₂ H x' u)) v' dv₀ =
          mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) H x' v' (Fin.cons dx₀ dx) (Fin.cons dv₀ dv) :=
      fun x' v' ↦ by
      have hdx_v : Differentiable ℝ (fun u : Euc d ↦ mixedIteratedFDeriv (j₁ + 1) j₂ H x' u) :=
        (hcd_v2.comp ((contDiff_const (c := x')).prodMk contDiff_id)).differentiable_one
      have hcomp := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L dv₀)
        ((ev2.hasFDerivAt.comp v' (hdx_v v').hasFDerivAt).fderiv)
      change fderiv ℝ (ev2 ∘ fun u : Euc d ↦
          mixedIteratedFDeriv (j₁ + 1) j₂ H x' u) v' dv₀ = _ at hcomp
      change fderiv ℝ (ev2 ∘ fun u : Euc d ↦
          mixedIteratedFDeriv (j₁ + 1) j₂ H x' u) v' dv₀ = _
      rw [hcomp]
      simp only [ev2, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
      exact fderiv_snd_mixedIteratedFDeriv_apply (hcd_all.of_le (by simp))
        x' v' dv₀ (Fin.cons dx₀ dx) dv
    have hsh2 := fderiv_comp_sub_const (a := s.2) (h2_cd.differentiable_one (v - s.2))
    change (fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) x dx₀) v) dv₀ = _
    rw [hfn_eq, fderiv_sub (h1_cd.differentiable_one v) (h2_sh.differentiable_one v),
      FunLike.coe_sub, Pi.sub_apply, hsh2, h_ev2_deriv, h_ev2_deriv]
    simp
  have hbd0 : ∀ p : Euc d × Euc d, |w p| ≤
      P * ‖mixedIteratedFDeriv j₁ j₂ H p.1 p.2 -
        mixedIteratedFDeriv j₁ j₂ H (p - s).1 (p - s).2‖ := fun p ↦ by
    set D := mixedIteratedFDeriv j₁ j₂ H p.1 p.2 -
      mixedIteratedFDeriv j₁ j₂ H (p - s).1 (p - s).2
    calc |w p| = ‖D dx dv‖ := by simp [w, D]
      _ ≤ (‖D‖ * ∏ i, ‖dx i‖) * ∏ j, ‖dv j‖ :=
            ((D dx).le_opNorm dv).trans
              (mul_le_mul_of_nonneg_right (D.le_opNorm dx) (by positivity))
      _ = P * ‖D‖ := by dsimp [P]; ring
  have hbd_x : ∀ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖ ≤
      P * ‖mixedIteratedFDeriv (j₁ + 1) j₂ H p.1 p.2 -
        mixedIteratedFDeriv (j₁ + 1) j₂ H (p - s).1 (p - s).2‖ := fun p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dx₀ ↦ ?_
    rw [hw_dx]
    set D := mixedIteratedFDeriv (j₁ + 1) j₂ H p.1 p.2 -
      mixedIteratedFDeriv (j₁ + 1) j₂ H (p - s).1 (p - s).2
    have hpx : (∏ i : Fin (j₁ + 1), ‖(Fin.cons dx₀ dx : Fin (j₁ + 1) → Euc d) i‖) =
        ‖dx₀‖ * ∏ i : Fin j₁, ‖dx i‖ := by rw [Fin.prod_univ_succ]; simp
    calc ‖D (Fin.cons dx₀ dx) dv‖ ≤ (‖D‖ * (‖dx₀‖ * ∏ i, ‖dx i‖)) * ∏ j, ‖dv j‖ := by
          refine ((D (Fin.cons dx₀ dx)).le_opNorm dv).trans ?_
          rw [← hpx]; exact mul_le_mul_of_nonneg_right (D.le_opNorm _) (by positivity)
      _ = P * ‖D‖ * ‖dx₀‖ := by dsimp [P]; ring
  have hbd_v : ∀ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦ w (p.1, u)) p.2‖ ≤
      P * ‖mixedIteratedFDeriv j₁ (j₂ + 1) H p.1 p.2 -
        mixedIteratedFDeriv j₁ (j₂ + 1) H (p - s).1 (p - s).2‖ := fun p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dv₀ ↦ ?_
    rw [hw_dv]
    set D := mixedIteratedFDeriv j₁ (j₂ + 1) H p.1 p.2 -
      mixedIteratedFDeriv j₁ (j₂ + 1) H (p - s).1 (p - s).2
    have hpv : (∏ j : Fin (j₂ + 1), ‖(Fin.cons dv₀ dv : Fin (j₂ + 1) → Euc d) j‖) =
        ‖dv₀‖ * ∏ j : Fin j₂, ‖dv j‖ := by rw [Fin.prod_univ_succ]; simp
    calc ‖D dx (Fin.cons dv₀ dv)‖ ≤ (‖D‖ * ∏ i, ‖dx i‖) * (‖dv₀‖ * ∏ j, ‖dv j‖) := by
          refine ((D dx).le_opNorm _).trans ?_
          rw [← hpv]; exact mul_le_mul_of_nonneg_right (D.le_opNorm dx) (by positivity)
      _ = P * ‖D‖ * ‖dv₀‖ := by dsimp [P]; ring
  have hbd_xv : ∀ p : Euc d × Euc d,
      ‖fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖ ≤
      P * ‖mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) H p.1 p.2 -
        mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) H (p - s).1 (p - s).2‖ := fun p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dv₀ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dx₀ ↦ ?_
    rw [hw_dxv]
    set D := mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) H p.1 p.2 -
      mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) H (p - s).1 (p - s).2
    have hpx : (∏ i : Fin (j₁ + 1), ‖(Fin.cons dx₀ dx : Fin (j₁ + 1) → Euc d) i‖) =
        ‖dx₀‖ * ∏ i : Fin j₁, ‖dx i‖ := by rw [Fin.prod_univ_succ]; simp
    have hpv : (∏ j : Fin (j₂ + 1), ‖(Fin.cons dv₀ dv : Fin (j₂ + 1) → Euc d) j‖) =
        ‖dv₀‖ * ∏ j : Fin j₂, ‖dv j‖ := by rw [Fin.prod_univ_succ]; simp
    calc ‖D (Fin.cons dx₀ dx) (Fin.cons dv₀ dv)‖
        ≤ (‖D‖ * (‖dx₀‖ * ∏ i, ‖dx i‖)) * (‖dv₀‖ * ∏ j, ‖dv j‖) := by
          refine ((D _).le_opNorm _).trans ?_
          rw [← hpx, ← hpv]; exact mul_le_mul_of_nonneg_right (D.le_opNorm _) (by positivity)
      _ = P * ‖D‖ * ‖dv₀‖ * ‖dx₀‖ := by dsimp [P]; ring
  obtain ⟨B₀, _, hpt₀⟩ := exists_norm_iteratedFDeriv_kineticHeatKernel_le (V := Euc d)
    hα ht (j₁ + j₂)
  obtain ⟨B₁, _, hpt₁⟩ := exists_norm_iteratedFDeriv_kineticHeatKernel_le (V := Euc d)
    hα ht (j₁ + j₂ + 1)
  obtain ⟨B₂, _, hpt₂⟩ := exists_norm_iteratedFDeriv_kineticHeatKernel_le (V := Euc d)
    hα ht (j₁ + j₂ + 2)
  have hK_op : ∀ a b : ℕ, ∀ q : Euc d × Euc d,
      ‖mixedIteratedFDeriv a b H q.1 q.2‖ ≤ ‖iteratedFDeriv ℝ (a + b) H q‖ := fun a b q ↦
    norm_mixedIteratedFDeriv_le_iteratedFDeriv (hcd_all.of_le (by simp)) q.1 q.2
  have hunif : ∀ a b k : ℕ, ∀ B : ℝ, (∀ q : Euc d × Euc d, ‖iteratedFDeriv ℝ k H q‖ ≤ B) →
      a + b = k → ∀ p : Euc d × Euc d,
      P * ‖mixedIteratedFDeriv a b H p.1 p.2 - mixedIteratedFDeriv a b H (p - s).1 (p - s).2‖ ≤
        P * (2 * B) := fun a b k B hB hab p ↦ by
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hP
    linarith [(hK_op a b p).trans (hab ▸ hB p), (hK_op a b (p - s)).trans (hab ▸ hB (p - s))]
  refine ⟨hw_c2, ⟨P * (2 * B₀), P * (2 * B₁), P * (2 * B₂),
    fun p ↦ (hbd0 p).trans (hunif j₁ j₂ (j₁ + j₂) B₀ hpt₀ rfl p),
    fun p ↦ (hbd_x p).trans (hunif (j₁ + 1) j₂ (j₁ + j₂ + 1) B₁ hpt₁ (by omega) p),
    fun p ↦ (hbd_v p).trans (hunif j₁ (j₂ + 1) (j₁ + j₂ + 1) B₁ hpt₁ (by omega) p),
    fun p ↦ (hbd_xv p).trans (hunif (j₁ + 1) (j₂ + 1) (j₁ + j₂ + 2) B₂ hpt₂ (by omega) p)⟩,
    hbd0, hbd_x, hbd_v, hbd_xv⟩

private theorem kineticHeatKernel_mixedFracLaplacian_transDiff_combine
    {d : ℕ} (hd : 1 ≤ d) {α t γ₁ γ₂ μ C_base : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1) (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : 0 ≤ μ) (hCb : 0 < C_base)
    (j₁ j₂ : ℕ) (dx : Fin j₁ → Euc d) (dv : Fin j₂ → Euc d) (s : Euc d × Euc d)
    (hb0 : Integrable (fun p : Euc d × Euc d ↦
      ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
        mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2)
          (p - s).1 (p - s).2‖) volume ∧
      (∫ p : Euc d × Euc d,
        ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
          mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2)
            (p - s).1 (p - s).2‖) ≤
        C_base * μ * t ^ ((-(j₁ : ℝ) * (1 + α) - (j₂ : ℝ)) / α))
    (hb1 : Integrable (fun p : Euc d × Euc d ↦
      ‖mixedIteratedFDeriv (j₁ + 1) j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
        mixedIteratedFDeriv (j₁ + 1) j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2)
          (p - s).1 (p - s).2‖) volume ∧
      (∫ p : Euc d × Euc d,
        ‖mixedIteratedFDeriv (j₁ + 1) j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
          mixedIteratedFDeriv (j₁ + 1) j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2)
            (p - s).1 (p - s).2‖) ≤
        C_base * μ * t ^ ((-((j₁ + 1 : ℕ) : ℝ) * (1 + α) - (j₂ : ℝ)) / α))
    (hb2 : Integrable (fun p : Euc d × Euc d ↦
      ‖mixedIteratedFDeriv j₁ (j₂ + 1) (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
        mixedIteratedFDeriv j₁ (j₂ + 1) (fun q ↦ kineticHeatKernel α t q.1 q.2)
          (p - s).1 (p - s).2‖) volume ∧
      (∫ p : Euc d × Euc d,
        ‖mixedIteratedFDeriv j₁ (j₂ + 1) (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
          mixedIteratedFDeriv j₁ (j₂ + 1) (fun q ↦ kineticHeatKernel α t q.1 q.2)
            (p - s).1 (p - s).2‖) ≤
        C_base * μ * t ^ ((-(j₁ : ℝ) * (1 + α) - ((j₂ + 1 : ℕ) : ℝ)) / α))
    (hb3 : Integrable (fun p : Euc d × Euc d ↦
      ‖mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
        mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) (fun q ↦ kineticHeatKernel α t q.1 q.2)
          (p - s).1 (p - s).2‖) volume ∧
      (∫ p : Euc d × Euc d,
        ‖mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
          mixedIteratedFDeriv (j₁ + 1) (j₂ + 1) (fun q ↦ kineticHeatKernel α t q.1 q.2)
            (p - s).1 (p - s).2‖) ≤
        C_base * μ * t ^ ((-((j₁ + 1 : ℕ) : ℝ) * (1 + α) - ((j₂ + 1 : ℕ) : ℝ)) / α)) :
    let w : Euc d × Euc d → ℝ := fun p ↦
      mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 dx dv -
      mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) (p - s).1 (p - s).2 dx dv
    Integrable (fun p : Euc d × Euc d ↦ mixedFracLaplacian γ₁ γ₂ w p.1 p.2) volume ∧
    (∫ p : Euc d × Euc d, |mixedFracLaplacian γ₁ γ₂ w p.1 p.2|) ≤
      (fracLaplacianInterpConst d γ₁ * fracLaplacianInterpConst d γ₂ * (d : ℝ) ^ γ₁ * C_base) *
        ((∏ i, ‖dx i‖) * ∏ j, ‖dv j‖) * μ *
        t ^ ((-((j₁ : ℝ) + γ₁) * (1 + α) - (j₂ : ℝ) - γ₂) / α) := by
  intro w
  obtain ⟨hw_c2, ⟨M₀, M₁, M₂, h0, h1x, h1v, h2⟩, hbd0, hbd_x, hbd_v, hbd_xv⟩ :=
    kineticHeatKernel_transDiff_slice_bounds hα ht j₁ j₂ dx dv s
  set P : ℝ := (∏ i, ‖dx i‖) * ∏ j, ‖dv j‖
  have hP : 0 ≤ P := by positivity
  have hw_int : Integrable w volume :=
    (hb0.1.const_mul P).mono' hw_c2.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by dsimp only [w]; simpa [Real.norm_eq_abs] using hbd0 p)
  have hdx_int : Integrable (fun p : Euc d × Euc d ↦
      ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖) volume :=
    (hb1.1.const_mul P).mono'
      (continuous_fderiv_slice_fst (hw_c2.of_le one_le_two)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_x p)
  have hdv_int : Integrable (fun p : Euc d × Euc d ↦
      ‖fderiv ℝ (fun u : Euc d ↦ w (p.1, u)) p.2‖) volume :=
    (hb2.1.const_mul P).mono'
      (continuous_fderiv_slice_snd (hw_c2.of_le one_le_two)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_v p)
  have hdxv_int : Integrable (fun p : Euc d × Euc d ↦
      ‖fderiv ℝ (fun u : Euc d ↦ fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖) volume :=
    (hb3.1.const_mul P).mono'
      (continuous_fderiv_slice_snd (contDiff_one_fderiv_slice_fst hw_c2)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_xv p)
  obtain ⟨hint, hle⟩ := integrable_and_norm_mixedFracLaplacian_le hd hγ₁ hγ₂ hw_c2 h0 h1x h1v h2
    hw_int hdx_int hdv_int hdxv_int
  refine ⟨hint, hle.trans ?_⟩
  set e₀ : ℝ := (-(j₁ : ℝ) * (1 + α) - (j₂ : ℝ)) / α
  set e₁ : ℝ := (-((j₁ + 1 : ℕ) : ℝ) * (1 + α) - (j₂ : ℝ)) / α
  set e₂ : ℝ := (-(j₁ : ℝ) * (1 + α) - ((j₂ + 1 : ℕ) : ℝ)) / α
  set e₁₂ : ℝ := (-((j₁ + 1 : ℕ) : ℝ) * (1 + α) - ((j₂ + 1 : ℕ) : ℝ)) / α
  set p₀ : ℝ := (1 - γ₁) * (1 - γ₂); set p₁ : ℝ := γ₁ * (1 - γ₂)
  set p₂ : ℝ := (1 - γ₁) * γ₂; set p₁₂ : ℝ := γ₁ * γ₂
  have hp₀ : 0 ≤ p₀ := mul_nonneg (by linarith [hγ₁.2]) (by linarith [hγ₂.2])
  have hp₁ : 0 ≤ p₁ := mul_nonneg hγ₁.1.le (by linarith [hγ₂.2])
  have hp₂ : 0 ≤ p₂ := mul_nonneg (by linarith [hγ₁.2]) hγ₂.1.le
  have hp₁₂ : 0 ≤ p₁₂ := mul_nonneg hγ₁.1.le hγ₂.1.le
  have hA_le : ∀ {f g : Euc d × Euc d → ℝ} {e : ℝ}, Integrable f volume → Integrable g volume →
      (∀ p, f p ≤ P * g p) → (∫ p, g p) ≤ C_base * μ * t ^ e →
      (∫ p, f p) ≤ P * (C_base * μ * t ^ e) := fun {f g e} hf hg hfg hgb ↦ by
    calc (∫ p, f p) ≤ ∫ p, P * g p := integral_mono hf (hg.const_mul P) hfg
      _ = P * ∫ p, g p := integral_const_mul _ _
      _ ≤ P * (C_base * μ * t ^ e) := mul_le_mul_of_nonneg_left hgb hP
  have hA₀ := hA_le hw_int.abs hb0.1 hbd0 hb0.2
  have hA₁ := hA_le hdx_int hb1.1 hbd_x hb1.2
  have hA₂ := hA_le hdv_int hb2.1 hbd_v hb2.2
  have hA₁₂ := hA_le hdxv_int hb3.1 hbd_xv hb3.2
  have hC₁ : 0 ≤ fracLaplacianInterpConst d γ₁ := fracLaplacianInterpConst_nonneg d hγ₁.1 hγ₁.2
  have hC₂ : 0 ≤ fracLaplacianInterpConst d γ₂ := fracLaplacianInterpConst_nonneg d hγ₂.1 hγ₂.2
  have hr₀ := Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hA₀ hp₀
  have hr₁ := Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _) hA₁ hp₁
  have hr₂ := Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _) hA₂ hp₂
  have hr₁₂ := Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _) hA₁₂ hp₁₂
  have hsum_p : p₀ + p₁ + p₂ + p₁₂ = 1 := by dsimp [p₀, p₁, p₂, p₁₂]; ring
  have hprod_id : ∀ x : ℝ, 0 ≤ x →
      x ^ p₀ * x ^ p₁ * x ^ p₂ * x ^ p₁₂ = x := fun x hx_nn ↦ by
    rcases hx_nn.eq_or_lt with rfl | hx_pos
    · rcases (show p₀ ≠ 0 ∨ p₁ ≠ 0 ∨ p₂ ≠ 0 ∨ p₁₂ ≠ 0 by
        by_contra h; push Not at h; linarith) with h | h | h | h <;>
        simp [Real.zero_rpow h]
    · rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, hsum_p,
        Real.rpow_one]
  have ht_id : (t ^ e₀) ^ p₀ * (t ^ e₁) ^ p₁ * (t ^ e₂) ^ p₂ * (t ^ e₁₂) ^ p₁₂ =
      t ^ ((-((j₁ : ℝ) + γ₁) * (1 + α) - (j₂ : ℝ) - γ₂) / α) := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; dsimp [e₀, e₁, e₂, e₁₂, p₀, p₁, p₂, p₁₂]
    push_cast; field_simp [hα.ne']; ring
  have hfac : ∀ p_exp e : ℝ, (P * (C_base * μ * t ^ e)) ^ p_exp =
      P ^ p_exp * C_base ^ p_exp * μ ^ p_exp * (t ^ e) ^ p_exp := fun p_exp e ↦ by
    rw [Real.mul_rpow hP (by positivity),
      Real.mul_rpow (mul_nonneg hCb.le hμ) (Real.rpow_pos_of_pos ht e).le,
      Real.mul_rpow hCb.le hμ]
    ring
  calc fracLaplacianInterpConst d γ₁ * fracLaplacianInterpConst d γ₂ * (d : ℝ) ^ γ₁ *
        (∫ p : Euc d × Euc d, |w p|) ^ p₀ *
        (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun y : Euc d ↦ w (y, p.2)) p.1‖) ^ p₁ *
        (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦ w (p.1, u)) p.2‖) ^ p₂ *
        (∫ p : Euc d × Euc d, ‖fderiv ℝ (fun u : Euc d ↦
          fderiv ℝ (fun y : Euc d ↦ w (y, u)) p.1) p.2‖) ^ p₁₂
      ≤ fracLaplacianInterpConst d γ₁ * fracLaplacianInterpConst d γ₂ * (d : ℝ) ^ γ₁ *
          (P * (C_base * μ * t ^ e₀)) ^ p₀ *
          (P * (C_base * μ * t ^ e₁)) ^ p₁ *
          (P * (C_base * μ * t ^ e₂)) ^ p₂ *
          (P * (C_base * μ * t ^ e₁₂)) ^ p₁₂ := by gcongr
    _ = (fracLaplacianInterpConst d γ₁ * fracLaplacianInterpConst d γ₂ * (d : ℝ) ^ γ₁ *
          (C_base ^ p₀ * C_base ^ p₁ * C_base ^ p₂ * C_base ^ p₁₂)) *
          (P ^ p₀ * P ^ p₁ * P ^ p₂ * P ^ p₁₂) *
          (μ ^ p₀ * μ ^ p₁ * μ ^ p₂ * μ ^ p₁₂) *
          ((t ^ e₀) ^ p₀ * (t ^ e₁) ^ p₁ * (t ^ e₂) ^ p₂ * (t ^ e₁₂) ^ p₁₂) := by
        rw [hfac p₀ e₀, hfac p₁ e₁, hfac p₂ e₂, hfac p₁₂ e₁₂]; ring
    _ = (fracLaplacianInterpConst d γ₁ * fracLaplacianInterpConst d γ₂ * (d : ℝ) ^ γ₁ * C_base) *
          P * μ * t ^ ((-((j₁ : ℝ) + γ₁) * (1 + α) - (j₂ : ℝ) - γ₂) / α) := by
        rw [hprod_id C_base hCb.le, hprod_id P hP, hprod_id μ hμ, ht_id]

private theorem transDiff_zero_moment_le {d : ℕ} {α t C C_base μ e : ℝ} {a : Euc d}
    (hC : C ≤ C_base) (hμ : 0 ≤ μ) (ht : 0 < t) {m n : ℕ} {s : Euc d × Euc d}
    (he : e = (-(m : ℝ) * (1 + α) - (n : ℝ)) / α)
    {g : Euc d × Euc d → ℝ}
    (hg : ∀ p : Euc d × Euc d, g p =
      ‖mixedIteratedFDeriv m n (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
        mixedIteratedFDeriv m n (fun q ↦ kineticHeatKernel α t q.1 q.2)
          (p - s).1 (p - s).2‖)
    (h : Integrable (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ (0 : ℝ) * ‖p.2‖ ^ (0 : ℝ) * g p) volume ∧
      (∫ p : Euc d × Euc d, ‖p.1‖ ^ (0 : ℝ) * ‖p.2‖ ^ (0 : ℝ) * g p) ≤
        C * ‖a‖ ^ (0 : ℝ) * μ ^ (1 - (0 : ℝ)) * t ^ e) :
    Integrable (fun p : Euc d × Euc d ↦
      ‖mixedIteratedFDeriv m n (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
        mixedIteratedFDeriv m n (fun q ↦ kineticHeatKernel α t q.1 q.2)
          (p - s).1 (p - s).2‖) volume ∧
    (∫ p : Euc d × Euc d,
      ‖mixedIteratedFDeriv m n (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
        mixedIteratedFDeriv m n (fun q ↦ kineticHeatKernel α t q.1 q.2)
          (p - s).1 (p - s).2‖) ≤
      C_base * μ * t ^ ((-(m : ℝ) * (1 + α) - (n : ℝ)) / α) := by
  subst he
  have hge : (fun p : Euc d × Euc d ↦
      ‖mixedIteratedFDeriv m n (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
        mixedIteratedFDeriv m n (fun q ↦ kineticHeatKernel α t q.1 q.2)
          (p - s).1 (p - s).2‖) = g := funext fun p ↦ (hg p).symm
  simp only [Real.rpow_zero, one_mul, mul_one, sub_zero, Real.rpow_one] at h
  refine ⟨hge ▸ h.1,
    (congrArg (fun fn : Euc d × Euc d → ℝ ↦ ∫ p : Euc d × Euc d, fn p) hge ▸ h.2).trans ?_⟩
  have htnn : 0 ≤ t ^ ((-(m : ℝ) * (1 + α) - (n : ℝ)) / α) := (Real.rpow_pos_of_pos ht _).le
  gcongr

/-- **Spatial translated difference mixed fractional-derivative $L^1$ bound** (`\eqref{e4}`):
for `1 ≤ d`, `0 < α`, `γ₁, γ₂ ∈ (0, 1)`, and `j₁, j₂ ∈ ℕ`, assuming
`HouZhangKernelEstimateHypothesis d α`, there exists `C > 0` independent of `t > 0`,
`a : EuclideanSpace ℝ (Fin d)`, `dx`, and `dv`. -/
theorem exists_spatial_transDiff_fracLaplacian_kineticHeatKernel_le
    {d : ℕ} (hd : 1 ≤ d) {α γ₁ γ₂ : ℝ} (hα : 0 < α)
    (hHZ : HouZhangKernelEstimateHypothesis d α)
    (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1) (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) (j₁ j₂ : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ a : EuclideanSpace ℝ (Fin d),
      ∀ (dx : Fin j₁ → EuclideanSpace ℝ (Fin d)) (dv : Fin j₂ → EuclideanSpace ℝ (Fin d)),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mixedFracLaplacian γ₁ γ₂ (fun q ↦
          mixedIteratedFDeriv j₁ j₂ (fun r ↦ kineticHeatKernel α t r.1 r.2) q.1 q.2 dx dv -
          mixedIteratedFDeriv j₁ j₂ (fun r ↦ kineticHeatKernel α t r.1 r.2)
            (q.1 - a) q.2 dx dv) p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |mixedFracLaplacian γ₁ γ₂ (fun q ↦
          mixedIteratedFDeriv j₁ j₂ (fun r ↦ kineticHeatKernel α t r.1 r.2) q.1 q.2 dx dv -
          mixedIteratedFDeriv j₁ j₂ (fun r ↦ kineticHeatKernel α t r.1 r.2)
            (q.1 - a) q.2 dx dv) p.1 p.2|) ≤
        C * (∏ i, ‖dx i‖) * (∏ j, ‖dv j‖) *
          min 1 (‖a‖ / t ^ ((1 + α) / α)) *
          t ^ ((-((j₁ : ℝ) + γ₁) * (1 + α) - (j₂ : ℝ) - γ₂) / α) := by
  obtain ⟨C₀, hC₀, hB₀⟩ := exists_weighted_spatial_transDiff_kineticHeatKernel_le
    hd hα hHZ ⟨le_rfl, zero_le_one⟩ le_rfl (by simpa using hα) j₁ j₂
  obtain ⟨C₁, hC₁, hB₁⟩ := exists_weighted_spatial_transDiff_kineticHeatKernel_le
    hd hα hHZ ⟨le_rfl, zero_le_one⟩ le_rfl (by simpa using hα) (j₁ + 1) j₂
  obtain ⟨C₂, hC₂, hB₂⟩ := exists_weighted_spatial_transDiff_kineticHeatKernel_le
    hd hα hHZ ⟨le_rfl, zero_le_one⟩ le_rfl (by simpa using hα) j₁ (j₂ + 1)
  obtain ⟨C₃, hC₃, hB₃⟩ := exists_weighted_spatial_transDiff_kineticHeatKernel_le
    hd hα hHZ ⟨le_rfl, zero_le_one⟩ le_rfl (by simpa using hα) (j₁ + 1) (j₂ + 1)
  have hI₁ : 0 < fracLaplacianInterpConst d γ₁ := fracLaplacianInterpConst_pos hd hγ₁.1 hγ₁.2
  have hI₂ : 0 < fracLaplacianInterpConst d γ₂ := fracLaplacianInterpConst_pos hd hγ₂.1 hγ₂.2
  set C_base : ℝ := max (max C₀ C₁) (max C₂ C₃)
  have hCb : 0 < C_base := by positivity
  refine ⟨fracLaplacianInterpConst d γ₁ * fracLaplacianInterpConst d γ₂ * (d : ℝ) ^ γ₁ *
    C_base, by positivity, fun {t} ht a dx dv ↦ ?_⟩
  set μ : ℝ := min 1 (‖a‖ / t ^ ((1 + α) / α))
  have hμ : 0 ≤ μ := le_min zero_le_one (by positivity)
  have hres := kineticHeatKernel_mixedFracLaplacian_transDiff_combine hd hα ht hγ₁ hγ₂ hμ hCb
    j₁ j₂ dx dv (a, 0)
    (transDiff_zero_moment_le ((le_max_left C₀ C₁).trans (le_max_left _ _)) hμ ht
      (by simp) (fun _ ↦ by simp) (hB₀ ht a))
    (transDiff_zero_moment_le ((le_max_right C₀ C₁).trans (le_max_left _ _)) hμ ht
      (by simp) (fun _ ↦ by simp) (hB₁ ht a))
    (transDiff_zero_moment_le ((le_max_left C₂ C₃).trans (le_max_right _ _)) hμ ht
      (by simp) (fun _ ↦ by simp) (hB₂ ht a))
    (transDiff_zero_moment_le ((le_max_right C₂ C₃).trans (le_max_right _ _)) hμ ht
      (by simp) (fun _ ↦ by simp) (hB₃ ht a))
  simpa only [Prod.fst_sub, Prod.snd_sub, sub_zero, mul_assoc] using hres

/-- **Velocity translated difference mixed fractional-derivative $L^1$ bound** (`\eqref{e5}`):
for `1 ≤ d`, `0 < α`, `γ₁, γ₂ ∈ (0, 1)`, and `j₁, j₂ ∈ ℕ`, assuming
`HouZhangKernelEstimateHypothesis d α`, there exists `C > 0` independent of `t > 0`,
`a : EuclideanSpace ℝ (Fin d)`, `dx`, and `dv`. -/
theorem exists_velocity_transDiff_fracLaplacian_kineticHeatKernel_le
    {d : ℕ} (hd : 1 ≤ d) {α γ₁ γ₂ : ℝ} (hα : 0 < α)
    (hHZ : HouZhangKernelEstimateHypothesis d α)
    (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1) (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) (j₁ j₂ : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ a : EuclideanSpace ℝ (Fin d),
      ∀ (dx : Fin j₁ → EuclideanSpace ℝ (Fin d)) (dv : Fin j₂ → EuclideanSpace ℝ (Fin d)),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mixedFracLaplacian γ₁ γ₂ (fun q ↦
          mixedIteratedFDeriv j₁ j₂ (fun r ↦ kineticHeatKernel α t r.1 r.2) q.1 q.2 dx dv -
          mixedIteratedFDeriv j₁ j₂ (fun r ↦ kineticHeatKernel α t r.1 r.2)
            q.1 (q.2 - a) dx dv) p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |mixedFracLaplacian γ₁ γ₂ (fun q ↦
          mixedIteratedFDeriv j₁ j₂ (fun r ↦ kineticHeatKernel α t r.1 r.2) q.1 q.2 dx dv -
          mixedIteratedFDeriv j₁ j₂ (fun r ↦ kineticHeatKernel α t r.1 r.2)
            q.1 (q.2 - a) dx dv) p.1 p.2|) ≤
        C * (∏ i, ‖dx i‖) * (∏ j, ‖dv j‖) *
          min 1 (‖a‖ / t ^ (1 / α)) *
          t ^ ((-((j₁ : ℝ) + γ₁) * (1 + α) - (j₂ : ℝ) - γ₂) / α) := by
  obtain ⟨C₀, hC₀, hB₀⟩ := exists_weighted_velocity_transDiff_kineticHeatKernel_le
    hd hα hHZ le_rfl ⟨le_rfl, zero_le_one⟩ (by simpa using hα) j₁ j₂
  obtain ⟨C₁, hC₁, hB₁⟩ := exists_weighted_velocity_transDiff_kineticHeatKernel_le
    hd hα hHZ le_rfl ⟨le_rfl, zero_le_one⟩ (by simpa using hα) (j₁ + 1) j₂
  obtain ⟨C₂, hC₂, hB₂⟩ := exists_weighted_velocity_transDiff_kineticHeatKernel_le
    hd hα hHZ le_rfl ⟨le_rfl, zero_le_one⟩ (by simpa using hα) j₁ (j₂ + 1)
  obtain ⟨C₃, hC₃, hB₃⟩ := exists_weighted_velocity_transDiff_kineticHeatKernel_le
    hd hα hHZ le_rfl ⟨le_rfl, zero_le_one⟩ (by simpa using hα) (j₁ + 1) (j₂ + 1)
  have hI₁ : 0 < fracLaplacianInterpConst d γ₁ := fracLaplacianInterpConst_pos hd hγ₁.1 hγ₁.2
  have hI₂ : 0 < fracLaplacianInterpConst d γ₂ := fracLaplacianInterpConst_pos hd hγ₂.1 hγ₂.2
  set C_base : ℝ := max (max C₀ C₁) (max C₂ C₃)
  have hCb : 0 < C_base := by positivity
  refine ⟨fracLaplacianInterpConst d γ₁ * fracLaplacianInterpConst d γ₂ * (d : ℝ) ^ γ₁ *
    C_base, by positivity, fun {t} ht a dx dv ↦ ?_⟩
  set μ : ℝ := min 1 (‖a‖ / t ^ (1 / α))
  have hμ : 0 ≤ μ := le_min zero_le_one (by positivity)
  have hres := kineticHeatKernel_mixedFracLaplacian_transDiff_combine hd hα ht hγ₁ hγ₂ hμ hCb
    j₁ j₂ dx dv (0, a)
    (transDiff_zero_moment_le ((le_max_left C₀ C₁).trans (le_max_left _ _)) hμ ht
      (by simp) (fun _ ↦ by simp) (hB₀ ht a))
    (transDiff_zero_moment_le ((le_max_right C₀ C₁).trans (le_max_left _ _)) hμ ht
      (by simp) (fun _ ↦ by simp) (hB₁ ht a))
    (transDiff_zero_moment_le ((le_max_left C₂ C₃).trans (le_max_right _ _)) hμ ht
      (by simp) (fun _ ↦ by simp) (hB₂ ht a))
    (transDiff_zero_moment_le ((le_max_right C₂ C₃).trans (le_max_right _ _)) hμ ht
      (by simp) (fun _ ↦ by simp) (hB₃ ht a))
  simpa only [Prod.fst_sub, Prod.snd_sub, sub_zero, mul_assoc] using hres

end FractionalTranslatedDifferenceEstimates

/-! ### 3. Asymptotic Sharpness of the Linear Spatial Increment Exponent -/

section SpatialIncrementSharpness

private theorem norm_mixedIteratedFDeriv_zero_zero_sub {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ × E₂ → ℝ) (x₁ x₂ : E₁) (v₁ v₂ : E₂) :
    ‖mixedIteratedFDeriv 0 0 f x₁ v₁ - mixedIteratedFDeriv 0 0 f x₂ v₂‖ =
      |f (x₁, v₁) - f (x₂, v₂)| := by
  let c₁ := continuousMultilinearCurryFin0 ℝ E₁ (E₂ [×0]→L[ℝ] ℝ)
  let c₂ := continuousMultilinearCurryFin0 ℝ E₂ ℝ
  rw [← c₁.norm_map, ← c₂.norm_map]
  simp [c₁, c₂, mixedIteratedFDeriv_zero_zero_apply, Real.norm_eq_abs]

private theorem rpow_add_le_two_rpow_mul {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ (2 : ℝ) ^ p * (x ^ p + y ^ p) := by
  have hxy : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have hpow : (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (by positivity) hxy hp
  rw [Real.mul_rpow zero_le_two (le_trans hx (le_max_left x y))] at hpow
  have hmax : (max x y) ^ p ≤ x ^ p + y ^ p := by
    rcases le_total x y with hle | hle
    · rw [max_eq_right hle]; linarith [Real.rpow_nonneg hx p]
    · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hy p]
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two p))

private theorem integrable_weighted_zero_zero_spatial_transDiff
    {d : ℕ} (hd : 1 ≤ d) {α l₁ l₂ : ℝ} (hα : 0 < α)
    (hHZ : HouZhangKernelEstimateHypothesis d α)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl : l₁ + l₂ < α) (a : Euc d) :
    Integrable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
        ‖mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel α 1 r.1 r.2) p.1 p.2 -
          mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel α 1 r.1 r.2) (p.1 - a) p.2‖)
      volume := by
  set K : Euc d × Euc d → ℝ := fun r ↦ kineticHeatKernel α 1 r.1 r.2
  have h1 : Integrable (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * |K p|) volume := by
    simpa [K, norm_mixedIteratedFDeriv_zero_zero] using
      integrable_weighted_mixedIteratedFDeriv_kineticHeatKernel hd hα one_pos hHZ hl₁ hl₂ hl 0 0
  have h0 : Integrable (fun p : Euc d × Euc d ↦ ‖p.2‖ ^ l₂ * |K p|) volume := by
    simpa [K, norm_mixedIteratedFDeriv_zero_zero] using
      integrable_weighted_mixedIteratedFDeriv_kineticHeatKernel hd hα one_pos hHZ le_rfl hl₂
        (by linarith) 0 0
  let e_sub : (Euc d × Euc d) ≃ᵐ (Euc d × Euc d) :=
    (MeasurableEquiv.subRight a).prodCongr (MeasurableEquiv.refl (Euc d))
  have hmp : MeasurePreserving e_sub volume volume := by
    rw [show (e_sub : Euc d × Euc d → Euc d × Euc d) = Prod.map (· - a) id from rfl,
      Measure.volume_eq_prod]
    exact (MeasureTheory.measurePreserving_sub_right volume a).prod (MeasurePreserving.id volume)
  have hs1 : Integrable (fun p : Euc d × Euc d ↦
      ‖p.1 - a‖ ^ l₁ * ‖p.2‖ ^ l₂ * |K (p.1 - a, p.2)|) volume :=
    (hmp.integrable_comp_of_integrable h1).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hs0 : Integrable (fun p : Euc d × Euc d ↦
      ‖p.2‖ ^ l₂ * |K (p.1 - a, p.2)|) volume :=
    (hmp.integrable_comp_of_integrable h0).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hdom : Integrable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * |K p| +
        (2 : ℝ) ^ l₁ * (‖p.1 - a‖ ^ l₁ * ‖p.2‖ ^ l₂ * |K (p.1 - a, p.2)| +
          ‖a‖ ^ l₁ * (‖p.2‖ ^ l₂ * |K (p.1 - a, p.2)|))) volume :=
    h1.add ((hs1.add (hs0.const_mul _)).const_mul _)
  have hK_cont : Continuous K := (contDiff_kineticHeatKernel hα one_pos).continuous
  have hmeas : AEStronglyMeasurable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
        ‖mixedIteratedFDeriv 0 0 K p.1 p.2 - mixedIteratedFDeriv 0 0 K (p.1 - a) p.2‖) volume := by
    simp_rw [norm_mixedIteratedFDeriv_zero_zero_sub]
    exact (((measurable_fst.norm.pow_const l₁).mul (measurable_snd.norm.pow_const l₂)).mul
      ((hK_cont.sub (hK_cont.comp ((continuous_fst.sub continuous_const).prodMk
        continuous_snd))).abs.measurable)).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_mixedIteratedFDeriv_zero_zero_sub]
  have htri : ‖p.1‖ ≤ ‖p.1 - a‖ + ‖a‖ := by
    simpa [sub_add_cancel] using norm_add_le (p.1 - a) a
  have hrp : ‖p.1‖ ^ l₁ ≤ (2 : ℝ) ^ l₁ * (‖p.1 - a‖ ^ l₁ + ‖a‖ ^ l₁) :=
    (Real.rpow_le_rpow (norm_nonneg _) htri hl₁).trans
      (rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg a) hl₁)
  calc ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * |K p - K (p.1 - a, p.2)|
      ≤ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * (|K p| + |K (p.1 - a, p.2)|) := by
        gcongr; exact abs_sub _ _
    _ = ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * |K p| + ‖p.1‖ ^ l₁ * (‖p.2‖ ^ l₂ * |K (p.1 - a, p.2)|) := by
        ring
    _ ≤ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * |K p| +
          ((2 : ℝ) ^ l₁ * (‖p.1 - a‖ ^ l₁ + ‖a‖ ^ l₁)) * (‖p.2‖ ^ l₂ * |K (p.1 - a, p.2)|) := by
        gcongr
    _ = _ := by ring

/-- **Asymptotic sharpness of the spatial increment exponent** $\|a\|^{l_1}$ in
`exists_weighted_spatial_transDiff_kineticHeatKernel_le` at $t = 1$: for $d \ge 1$, $\alpha > 0$,
$l_1 > 0$, $l_2 \ge 0$ with $l_1 + l_2 < \alpha$, and any smaller exponent $q < l_1$, the ratio of
the weighted spatial translated-difference $L^1$ integral to $\|a\|^q$ diverges to $+\infty$ as
$\|a\| \to \infty$ under `HouZhangKernelEstimateHypothesis d α`. -/
theorem tendsto_weighted_spatial_transDiff_div_sublinear_atTop
    {d : ℕ} (hd : 1 ≤ d) {α l₁ l₂ q : ℝ} (hα : 0 < α)
    (hHZ : HouZhangKernelEstimateHypothesis d α)
    (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl : l₁ + l₂ < α) (hq : q < l₁) :
    Tendsto (fun a : EuclideanSpace ℝ (Fin d) ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel α 1 r.1 r.2) p.1 p.2 -
            mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel α 1 r.1 r.2) (p.1 - a) p.2‖) /
        ‖a‖ ^ q) (comap norm atTop) atTop := by
  set K : Euc d × Euc d → ℝ := fun r ↦ kineticHeatKernel α 1 r.1 r.2
  have hint_K : Integrable K volume := integrable_kineticHeatKernel hd hα one_pos hHZ
  have hK_cont : Continuous K := (contDiff_kineticHeatKernel hα one_pos).continuous
  have h0_pos : 0 < K (0, 0) := kineticHeatKernel_zero_pos (V := Euc d) hα one_pos
  set c₀ : ℝ := K (0, 0) / 2
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (hK_cont.continuousAt.eventually (Ici_mem_nhds (by dsimp [c₀]; linarith : c₀ < K (0, 0))))
  have hball_lb : ∀ p ∈ ball (0 : Euc d) r ×ˢ ball (0 : Euc d) r, c₀ ≤ K p := by
    intro p ⟨hp1, hp2⟩
    refine hr_ball ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff]
    exact ⟨by simpa [mem_ball, dist_zero_right] using hp1,
      by simpa [mem_ball, dist_zero_right] using hp2⟩
  set Bv : Set (Euc d) := ball (0 : Euc d) r \ closedBall (0 : Euc d) (r / 2)
  have hBv_open : IsOpen Bv := isOpen_ball.sdiff isClosed_closedBall
  have hBv_meas : MeasurableSet Bv := hBv_open.measurableSet
  have hBv_ne : Bv.Nonempty := by
    let u : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
    have hu : ‖u‖ = 1 := by simp [u]
    refine ⟨(3 * r / 4) • u, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
  have hBv_pos : 0 < volume Bv := hBv_open.measure_pos volume hBv_ne
  have hBv_lt : volume Bv < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  set B : Set (Euc d × Euc d) := ball (0 : Euc d) r ×ˢ Bv
  have hB_meas : MeasurableSet B := measurableSet_ball.prod hBv_meas
  have hB_pos : 0 < volume B := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (Metric.measure_ball_pos _ _ hr).ne' hBv_pos.ne'
  have hB_lt : volume B < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top hBv_lt
  have hB_real_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_lt.ne
  set S : ℕ → Set (Euc d × Euc d) := fun n ↦ ball (0 : Euc d) (n : ℝ) ×ˢ univ
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun _ ↦ measurableSet_ball.prod MeasurableSet.univ
  have hS_mono : Monotone S := fun m n hmn ↦
    Set.prod_mono (Metric.ball_subset_ball (Nat.cast_le.mpr hmn)) Subset.rfl
  have hS_union : (⋃ n : ℕ, S n) = univ := by
    ext p
    simp only [S, mem_iUnion, mem_prod, mem_ball, dist_zero_right, mem_univ, and_true, iff_true]
    exact exists_nat_gt ‖p.1‖
  have htend :
      Tendsto (fun n : ℕ ↦ ∫ p in S n, |K p|) atTop (𝓝 (∫ p : Euc d × Euc d, |K p|)) := by
    have ht := MeasureTheory.tendsto_setIntegral_of_monotone hS_meas hS_mono hint_K.abs.integrableOn
    rwa [hS_union, setIntegral_univ] at ht
  have htail_tend : Tendsto (fun n : ℕ ↦ ∫ p in (S n)ᶜ, |K p|) atTop (𝓝 0) := by
    have hcomp_eq : ∀ n : ℕ, ∫ p in (S n)ᶜ, |K p| =
        (∫ p : Euc d × Euc d, |K p|) - ∫ p in S n, |K p| := fun n ↦
      eq_sub_of_add_eq' (integral_add_compl (hS_meas n) hint_K.abs)
    simp_rw [hcomp_eq]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∫ p : Euc d × Euc d, |K p|)).sub htend
  have htail_ev : ∀ᶠ n : ℕ in atTop, ∫ p in (S n)ᶜ, |K p| ≤ c₀ * volume.real B / 2 :=
    (htail_tend.eventually (ge_mem_nhds (by positivity : 0 < c₀ * volume.real B / 2)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp htail_ev
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * r)
  set N : ℕ := max N₁ N₂
  set R₀ : ℝ := (N : ℝ)
  have hR₀_gt : 2 * r < R₀ := hN₂.trans_le (Nat.cast_le.mpr (le_max_right N₁ N₂))
  have htail_le : ∫ p in (S N)ᶜ, |K p| ≤ c₀ * volume.real B / 2 := hN₁ N (le_max_left N₁ N₂)
  set c_low : ℝ := (2 : ℝ) ^ (-l₁) * (r / 2) ^ l₂ * (c₀ * volume.real B / 2)
  have hc_low : 0 < c_low := by positivity
  have hlow_bound : ∀ a : Euc d, max (R₀ + r) 1 ≤ ‖a‖ →
      c_low * ‖a‖ ^ (l₁ - q) ≤
        (∫ p : Euc d × Euc d,
          ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
            ‖mixedIteratedFDeriv 0 0 K p.1 p.2 - mixedIteratedFDeriv 0 0 K (p.1 - a) p.2‖) /
          ‖a‖ ^ q := fun a ha_ge ↦ by
    have ha_ge_R : R₀ + r ≤ ‖a‖ := (le_max_left _ _).trans ha_ge
    have ha_ge_one : 1 ≤ ‖a‖ := (le_max_right _ _).trans ha_ge
    have ha_pos : 0 < ‖a‖ := by linarith
    have hr_half : r ≤ ‖a‖ / 2 := by linarith
    set Ta : Set (Euc d × Euc d) := ball a r ×ˢ Bv
    have hTa_meas : MeasurableSet Ta := measurableSet_ball.prod hBv_meas
    let e_sub : (Euc d × Euc d) ≃ᵐ (Euc d × Euc d) :=
      (MeasurableEquiv.subRight a).prodCongr (MeasurableEquiv.refl (Euc d))
    have hmp : MeasurePreserving e_sub volume volume := by
      rw [show (e_sub : Euc d × Euc d → Euc d × Euc d) = Prod.map (· - a) id from rfl,
        Measure.volume_eq_prod]
      exact (MeasureTheory.measurePreserving_sub_right volume a).prod (MeasurePreserving.id volume)
    have hpre : e_sub ⁻¹' B = Ta := by
      have he_val : ∀ p : Euc d × Euc d, e_sub p = (p.1 - a, p.2) := fun _ ↦ rfl
      ext p; rw [mem_preimage, he_val]; simp [B, Ta, dist_eq_norm]
    have hTa_vol : volume.real Ta = volume.real B := by
      rw [Measure.real, Measure.real, ← hpre, hmp.measure_preimage hB_meas.nullMeasurableSet]
    have hTa_sub : Ta ⊆ (S N)ᶜ := fun p ⟨hp1, _⟩ hpS ↦ by
      rw [mem_ball, dist_eq_norm] at hp1
      rw [mem_prod, mem_ball, dist_zero_right] at hpS
      have htri : ‖a‖ ≤ ‖p.1‖ + ‖p.1 - a‖ := by
        simpa [sub_add_cancel, norm_sub_rev] using norm_add_le p.1 (a - p.1)
      linarith [hpS.1]
    have hint_diff : Integrable (fun p : Euc d × Euc d ↦
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv 0 0 K p.1 p.2 - mixedIteratedFDeriv 0 0 K (p.1 - a) p.2‖)
        volume :=
      integrable_weighted_zero_zero_spatial_transDiff hd hα hHZ hl₁.le hl₂ hl a
    set L : ℝ := (‖a‖ / 2) ^ l₁ * (r / 2) ^ l₂
    have hL_nn : 0 ≤ L := by positivity
    have hpt_Ta : ∀ p ∈ Ta, L * (c₀ - |K p|) ≤
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv 0 0 K p.1 p.2 - mixedIteratedFDeriv 0 0 K (p.1 - a) p.2‖ := by
      intro p ⟨hp1, hp2⟩
      rw [norm_mixedIteratedFDeriv_zero_zero_sub]
      have htri : ‖a‖ ≤ ‖p.1‖ + ‖p.1 - a‖ := by
        simpa [sub_add_cancel, norm_sub_rev] using norm_add_le p.1 (a - p.1)
      rw [mem_ball, dist_eq_norm] at hp1
      have hx_lb : ‖a‖ / 2 ≤ ‖p.1‖ := by linarith
      have hv_lb : r / 2 ≤ ‖p.2‖ := by
        have hnot := hp2.2
        rw [mem_closedBall, dist_zero_right, not_le] at hnot
        exact hnot.le
      have hW_lb : L ≤ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ := by
        have h1 := Real.rpow_le_rpow (by positivity) hx_lb hl₁.le
        have h2 := Real.rpow_le_rpow (by positivity) hv_lb hl₂
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hKa_lb : c₀ ≤ K (p.1 - a, p.2) := by
        refine hball_lb (p.1 - a, p.2) ⟨?_, hp2.1⟩
        rw [mem_ball, dist_zero_right]; exact hp1
      have hc_diff : c₀ - |K p| ≤ |K p - K (p.1 - a, p.2)| := by
        have h1 : K (p.1 - a, p.2) ≤ |K (p.1 - a, p.2)| := le_abs_self _
        have h2 : |K (p.1 - a, p.2)| ≤ |K p| + |K p - K (p.1 - a, p.2)| := by
          simpa [sub_sub_cancel] using abs_sub (K p) (K p - K (p.1 - a, p.2))
        linarith
      by_cases hc_nn : 0 ≤ c₀ - |K p|
      · exact (mul_le_mul_of_nonneg_right hW_lb hc_nn).trans
          (mul_le_mul_of_nonneg_left hc_diff (by positivity))
      · push Not at hc_nn
        have hneg : L * (c₀ - |K p|) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL_nn hc_nn.le
        exact hneg.trans (by positivity)
    have hTa_lt : volume Ta < ⊤ := by
      rw [Measure.real] at hTa_vol; rw [← hpre, hmp.measure_preimage hB_meas.nullMeasurableSet]
      exact hB_lt
    have hKc_int : IntegrableOn (fun _ : Euc d × Euc d ↦ c₀) Ta volume :=
      integrableOn_const (hs := hTa_lt.ne)
    have hKabs_int : IntegrableOn (fun p : Euc d × Euc d ↦ |K p|) Ta volume :=
      hint_K.abs.integrableOn
    have hTa_int_lb : L * (c₀ * volume.real B / 2) ≤
        ∫ p in Ta, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv 0 0 K p.1 p.2 - mixedIteratedFDeriv 0 0 K (p.1 - a) p.2‖ := by
      have hint_lhs : IntegrableOn (fun p : Euc d × Euc d ↦ L * (c₀ - |K p|)) Ta volume :=
        (hKc_int.sub hKabs_int).const_mul L
      have hmono := setIntegral_mono_on hint_lhs hint_diff.integrableOn hTa_meas hpt_Ta
      have hlhs_eq : (∫ p in Ta, L * (c₀ - |K p|)) =
          L * (c₀ * volume.real Ta - ∫ p in Ta, |K p|) := by
        rw [integral_const_mul, integral_sub hKc_int hKabs_int, setIntegral_const, smul_eq_mul]
        ring
      have hK_Ta_le : (∫ p in Ta, |K p|) ≤ ∫ p in (S N)ᶜ, |K p| :=
        setIntegral_mono_set hint_K.abs.integrableOn (Eventually.of_forall fun _ ↦ abs_nonneg _)
          hTa_sub.eventuallySubset
      have hsub_lb : c₀ * volume.real B / 2 ≤ c₀ * volume.real Ta - ∫ p in Ta, |K p| := by
        rw [hTa_vol]; linarith
      exact (mul_le_mul_of_nonneg_left hsub_lb hL_nn).trans (hlhs_eq ▸ hmono)
    have htot_lb : L * (c₀ * volume.real B / 2) ≤
        ∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv 0 0 K p.1 p.2 - mixedIteratedFDeriv 0 0 K (p.1 - a) p.2‖ :=
      hTa_int_lb.trans
        (setIntegral_le_integral hint_diff (Eventually.of_forall fun _ ↦ by positivity))
    have haq_pos : 0 < ‖a‖ ^ q := Real.rpow_pos_of_pos ha_pos q
    have hdiv := div_le_div_of_nonneg_right htot_lb haq_pos.le
    refine (le_of_eq ?_).trans hdiv
    dsimp [c_low, L]; simp_rw [div_eq_mul_inv]
    rw [Real.mul_rpow ha_pos.le (by norm_num),
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg ha_pos.le, show l₁ - q = l₁ + -q by ring, Real.rpow_add ha_pos]
    ring
  have hlim : Tendsto (fun a : Euc d ↦ c_low * ‖a‖ ^ (l₁ - q)) (comap norm atTop) atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hq)).comp tendsto_comap).const_mul_atTop hc_low
  exact tendsto_atTop_mono' (comap norm atTop)
    (Eventually.mono (eventually_ge_atTop (max (R₀ + r) 1) |>.comap norm) hlow_bound) hlim

/-- **Negation of sublinear spatial translated-difference growth** at $t = 1$: under the
hypotheses of `tendsto_weighted_spatial_transDiff_div_sublinear_atTop`, no constant $C > 0$ can
bound the weighted spatial translated-difference $L^1$ integral by $C \|a\|^q$ for any $q < l_1$.
-/
theorem not_weighted_spatial_transDiff_sublinear_le
    {d : ℕ} (hd : 1 ≤ d) {α l₁ l₂ q : ℝ} (hα : 0 < α)
    (hHZ : HouZhangKernelEstimateHypothesis d α)
    (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl : l₁ + l₂ < α) (hq : q < l₁) :
    ¬ ∃ C > 0, ∀ a : EuclideanSpace ℝ (Fin d),
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel α 1 r.1 r.2) p.1 p.2 -
            mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel α 1 r.1 r.2) (p.1 - a) p.2‖) ≤
        C * ‖a‖ ^ q := by
  rintro ⟨C, hC, hle⟩
  have hne : (comap (norm : Euc d → ℝ) atTop).NeBot := by
    refine Filter.comap_neBot fun s hs ↦ ?_
    obtain ⟨R, hR⟩ := eventually_atTop.mp hs
    let u : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
    have hu : ‖u‖ = 1 := by simp [u]
    refine ⟨max R 0 • u, hR _ ?_⟩
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (le_max_right R 0)]
    exact le_max_left R 0
  have htend := tendsto_weighted_spatial_transDiff_div_sublinear_atTop hd hα hHZ hl₁ hl₂ hl hq
  have hev_le : ∀ᶠ a : Euc d in comap norm atTop,
      (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
        ‖mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel α 1 r.1 r.2) p.1 p.2 -
          mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel α 1 r.1 r.2) (p.1 - a) p.2‖) /
        ‖a‖ ^ q ≤ C := by
    refine Eventually.mono ((eventually_ge_atTop (1 : ℝ)).comap norm) fun a ha ↦ ?_
    have haq : 0 < ‖a‖ ^ q := Real.rpow_pos_of_pos (by linarith) q
    exact (div_le_iff₀ haq).mpr (hle a)
  obtain ⟨a, ha_le, ha_gt⟩ := (hev_le.and (htend.eventually (eventually_gt_atTop C))).exists
  linarith

/-- **Unconditional asymptotic sharpness at the Kolmogorov Gaussian exponent $\alpha = 2$**:
for $d \ge 1$, $l_1 > 0$, $l_2 \ge 0$ with $l_1 + l_2 < 2$, and $q < l_1$, the weighted spatial
translated-difference ratio at $(t, \alpha) = (1, 2)$ diverges to $+\infty$ as $\|a\| \to \infty$
under standard Lean axioms. -/
theorem tendsto_weighted_spatial_transDiff_two_div_sublinear_atTop
    {d : ℕ} (hd : 1 ≤ d) {l₁ l₂ q : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl : l₁ + l₂ < 2) (hq : q < l₁) :
    Tendsto (fun a : EuclideanSpace ℝ (Fin d) ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel 2 1 r.1 r.2) p.1 p.2 -
            mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel 2 1 r.1 r.2) (p.1 - a) p.2‖) /
        ‖a‖ ^ q) (comap norm atTop) atTop :=
  tendsto_weighted_spatial_transDiff_div_sublinear_atTop hd (by norm_num)
    (houZhangKernelEstimateHypothesis_two d) hl₁ hl₂ hl hq

/-- **Unconditional negation of sublinear spatial translated-difference growth at $\alpha = 2$**
under standard Lean axioms. -/
theorem not_weighted_spatial_transDiff_two_sublinear_le
    {d : ℕ} (hd : 1 ≤ d) {l₁ l₂ q : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 ≤ l₂) (hl : l₁ + l₂ < 2) (hq : q < l₁) :
    ¬ ∃ C > 0, ∀ a : EuclideanSpace ℝ (Fin d),
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel 2 1 r.1 r.2) p.1 p.2 -
            mixedIteratedFDeriv 0 0 (fun r ↦ kineticHeatKernel 2 1 r.1 r.2) (p.1 - a) p.2‖) ≤
        C * ‖a‖ ^ q :=
  not_weighted_spatial_transDiff_sublinear_le hd (by norm_num)
    (houZhangKernelEstimateHypothesis_two d) hl₁ hl₂ hl hq

end SpatialIncrementSharpness

end FractionalKineticKernel
end
