module

public import PaperLib.Analysis.FractionalKineticKernel.KernelEstimates
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weighted, Fourier, Zero-Mean, and Translated $L^1$ Kernel Estimates

Building on `PaperLib.Analysis.FractionalKineticKernel.KernelEstimates`, this module
establishes weighted $L^1$ moment--derivative bounds, the Fourier transform, unit mass,
zero-mean derivative identities, and spatial and velocity translated-difference weighted $L^1$
bounds for the fractional kinetic heat kernel $H_{\alpha}(t, x, v)$ under standard Lean axioms.

## Main declarations

* `FractionalKineticKernel.exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le`,
  `FractionalKineticKernel.integrable_weighted_mixedIteratedFDeriv_kineticHeatKernel`,
  `FractionalKineticKernel.integrable_mixedIteratedFDeriv_kineticHeatKernel`,
  `FractionalKineticKernel.integrable_iteratedFDeriv_kineticHeatKernel`,
  `FractionalKineticKernel.integrable_kineticHeatKernel`.
* `FractionalKineticKernel.fourier_kineticHeatKernel`,
  `FractionalKineticKernel.integral_kineticHeatKernel`,
  `FractionalKineticKernel.integral_mixedIteratedFDeriv_kineticHeatKernel_eq_zero`,
  `FractionalKineticKernel.integral_fderiv_snd_kineticHeatKernel_eq_zero`,
  `FractionalKineticKernel.integral_fderiv_fst_kineticHeatKernel_eq_zero`.
* `FractionalKineticKernel.exists_weighted_spatial_transDiff_kineticHeatKernel_le`,
  `FractionalKineticKernel.exists_weighted_velocity_transDiff_kineticHeatKernel_le`.
-/

public section
noncomputable section
namespace FractionalKineticKernel

open Filter MeasureTheory Metric Module Real Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Real Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private Calculus and Measure Helpers -/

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

/-! ### 1. Weighted $L^1$ Derivative Bounds, Fourier Transform, Unit Mass, and Zero Mean -/

section WeightedKernelEstimates

/-- **Weighted $L^1$ moment--derivative estimate** for `kineticHeatKernel`: assuming
`HouZhangKernelEstimateHypothesis d α` with `1 ≤ d`, `0 < α`, `0 ≤ l₁`, `0 ≤ l₂`, and
`l₁ + l₂ < α`, there exists `C > 0` independent of `t > 0` such that
`∫ ‖x‖ ^ l₁ * ‖v‖ ^ l₂ * ‖D_x^{j₁} D_v^{j₂} H_α(t, x, v)‖ ≤`
`C * t ^ (((l₁ - j₁) * (1 + α) + l₂ - j₂) / α)`. -/
theorem exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    {d : ℕ} (hd : 1 ≤ d) {α l₁ l₂ : ℝ} (hα : 0 < α)
    (hHZ : HouZhangKernelEstimateHypothesis d α)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl : l₁ + l₂ < α) (j₁ j₂ : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖)
        volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖) ≤
        C * t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
  obtain ⟨C₀, hC₀, hpt⟩ := (houZhangKernelEstimateHypothesis_iff d α).mp hHZ j₁ j₂
  set W_int : ℝ := ∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α p.1 p.2
  have hW_int := integrable_weighted_houZhangMajorant hd hα hl₁ hl₂ hl
  have hW_nn : 0 ≤ W_int := integral_nonneg fun p ↦
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (houZhangMajorant_pos d α p.1 p.2).le
  refine ⟨C₀ * (W_int + 1), by positivity, fun {t} ht ↦ ?_⟩
  set r₁ : ℝ := t ^ (-(1 / α) - 1); set r₂ : ℝ := t ^ (-(1 / α))
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos ht _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos ht _
  set pre : ℝ := C₀ * t ^ (-((2 * (d : ℝ) + (j₁ : ℝ) + (j₂ : ℝ)) / α) - (j₁ : ℝ) - (d : ℝ))
  let e₁ : Euc d ≃ᵐ Euc d := (Homeomorph.smul (Units.mk0 r₁ hr₁.ne')).toMeasurableEquiv
  let e₂ : Euc d ≃ᵐ Euc d := (Homeomorph.smul (Units.mk0 r₂ hr₂.ne')).toMeasurableEquiv
  let e : (Euc d × Euc d) ≃ᵐ (Euc d × Euc d) := e₁.prodCongr e₂
  have he_app : ∀ p : Euc d × Euc d, e p = (r₁ • p.1, r₂ • p.2) := fun _ ↦ rfl
  have he_map : Measure.map e (volume : Measure (Euc d × Euc d)) =
      ENNReal.ofReal (r₁ ^ d * r₂ ^ d)⁻¹ • volume := by
    rw [show (e : Euc d × Euc d → Euc d × Euc d) = Prod.map e₁ e₂ from rfl,
      Measure.volume_eq_prod, ← Measure.map_prod_map volume volume e₁.measurable e₂.measurable,
      show (e₁ : Euc d → Euc d) = (r₁ • ·) from funext fun _ ↦ rfl,
      show (e₂ : Euc d → Euc d) = (r₂ • ·) from funext fun _ ↦ rfl,
      Measure.map_addHaar_smul volume hr₁.ne', Measure.map_addHaar_smul volume hr₂.ne',
      finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr₁.le _)),
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr₂.le _)),
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr₁.le _)), mul_inv]
  have hr_split : ∀ p : Euc d × Euc d,
      ‖r₁ • p.1‖ ^ l₁ * ‖r₂ • p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2) =
      (r₁ ^ l₁ * r₂ ^ l₂) *
        (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2)) := fun p ↦ by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le,
      Real.mul_rpow hr₁.le (norm_nonneg p.1), Real.mul_rpow hr₂.le (norm_nonneg p.2)]
    ring
  have hr_cancel : ∀ p : Euc d × Euc d,
      r₁ ^ (-l₁) * r₂ ^ (-l₂) *
        (‖(e p).1‖ ^ l₁ * ‖(e p).2‖ ^ l₂ * houZhangMajorant d α (e p).1 (e p).2) =
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2) := fun p ↦ by
    rw [he_app p, hr_split p]
    have hr1_eq : r₁ ^ (-l₁) * r₁ ^ l₁ = 1 := by
      rw [← Real.rpow_add hr₁, neg_add_cancel, Real.rpow_zero]
    have hr2_eq : r₂ ^ (-l₂) * r₂ ^ l₂ = 1 := by
      rw [← Real.rpow_add hr₂, neg_add_cancel, Real.rpow_zero]
    calc r₁ ^ (-l₁) * r₂ ^ (-l₂) * ((r₁ ^ l₁ * r₂ ^ l₂) *
          (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2)))
        = (r₁ ^ (-l₁) * r₁ ^ l₁) * (r₂ ^ (-l₂) * r₂ ^ l₂) *
          (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2)) := by ring
      _ = _ := by rw [hr1_eq, hr2_eq, one_mul, one_mul]
  have he_comp_int : Integrable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2)) volume := by
    let g : Euc d × Euc d → ℝ := fun q ↦
      r₁ ^ (-l₁) * r₂ ^ (-l₂) * (‖q.1‖ ^ l₁ * ‖q.2‖ ^ l₂ * houZhangMajorant d α q.1 q.2)
    have hg : Integrable g (Measure.map e volume) := by
      rw [he_map]; exact (hW_int.const_mul _).smul_measure ENNReal.ofReal_ne_top
    exact ((integrable_map_equiv e g).mp hg).congr
      (Filter.Eventually.of_forall fun p ↦ hr_cancel p)
  have he_comp_val : (∫ p : Euc d × Euc d,
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2)) =
      (r₁ ^ l₁ * r₂ ^ l₂ * r₁ ^ d * r₂ ^ d)⁻¹ * W_int := by
    have hcov := integral_map_equiv (μ := (volume : Measure (Euc d × Euc d))) e
      (fun q : Euc d × Euc d ↦ ‖q.1‖ ^ l₁ * ‖q.2‖ ^ l₂ * houZhangMajorant d α q.1 q.2)
    rw [he_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hcov
    have he_lhs : (∫ p : Euc d × Euc d,
        ‖(e p).1‖ ^ l₁ * ‖(e p).2‖ ^ l₂ * houZhangMajorant d α (e p).1 (e p).2) =
        (r₁ ^ l₁ * r₂ ^ l₂) * ∫ p : Euc d × Euc d,
          ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [he_app p, hr_split p])
    rw [he_lhs] at hcov
    have hprod_pos : 0 < r₁ ^ l₁ * r₂ ^ l₂ := by positivity
    calc (∫ p : Euc d × Euc d,
          ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2))
        = (r₁ ^ l₁ * r₂ ^ l₂)⁻¹ * ((r₁ ^ l₁ * r₂ ^ l₂) * ∫ p : Euc d × Euc d,
            ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul]
      _ = (r₁ ^ l₁ * r₂ ^ l₂)⁻¹ * ((r₁ ^ d * r₂ ^ d)⁻¹ * W_int) := by rw [← hcov]
      _ = _ := by rw [mul_inv, ← mul_assoc]; ring
  have hmeas : AEStronglyMeasurable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
        ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖) volume := by
    have hcd : ContDiff ℝ 0 (fun p : Euc d × Euc d ↦
        mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2) :=
      contDiff_mixedIteratedFDeriv (k := 0) (m := j₁) (n := j₂)
        ((contDiff_kineticHeatKernel (V := Euc d) hα ht).of_le (by exact_mod_cast le_top))
    exact (((measurable_fst.norm.pow_const l₁).mul (measurable_snd.norm.pow_const l₂)).mul
      hcd.continuous.norm.measurable).aestronglyMeasurable
  have hdom : ∀ p : Euc d × Euc d,
      ‖‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
        ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖‖ ≤
      pre * (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2)) := fun p ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (norm_nonneg _))]
    have hpt_p := hpt ht p.1 p.2
    calc ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖
        ≤ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * (pre * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2)) := by
          gcongr
      _ = _ := by ring
  have hdom_int : Integrable (fun p : Euc d × Euc d ↦
      pre * (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2))) volume :=
    he_comp_int.const_mul pre
  have hint_main : Integrable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
        ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖) volume :=
    hdom_int.mono' hmeas (Filter.Eventually.of_forall hdom)
  refine ⟨hint_main, ?_⟩
  have hpow_eq : t ^ (-((2 * (d : ℝ) + (j₁ : ℝ) + (j₂ : ℝ)) / α) - (j₁ : ℝ) - (d : ℝ)) *
      (r₁ ^ l₁ * r₂ ^ l₂ * r₁ ^ d * r₂ ^ d)⁻¹ =
      t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
    dsimp [r₁, r₂]
    rw [← Real.rpow_natCast _ d, ← Real.rpow_natCast _ d, ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht,
      ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1; field_simp [hα.ne']; ring
  calc (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
        ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖)
      ≤ ∫ p : Euc d × Euc d,
          pre * (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α (r₁ • p.1) (r₂ • p.2)) := by
        refine integral_mono hint_main hdom_int fun p ↦ ?_
        have := hdom p
        rwa [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (norm_nonneg _))] at this
    _ = pre * ((r₁ ^ l₁ * r₂ ^ l₂ * r₁ ^ d * r₂ ^ d)⁻¹ * W_int) := by
        rw [integral_const_mul, he_comp_val]
    _ = (C₀ * W_int) * t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
        dsimp [pre]; rw [← hpow_eq]; ring
    _ ≤ C₀ * (W_int + 1) * t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
        gcongr; linarith

/-- Integrability of weighted mixed derivatives of `kineticHeatKernel` for `l₁, l₂ ≥ 0` with
`l₁ + l₂ < α`. -/
theorem integrable_weighted_mixedIteratedFDeriv_kineticHeatKernel
    {d : ℕ} (hd : 1 ≤ d) {α t l₁ l₂ : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hHZ : HouZhangKernelEstimateHypothesis d α) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hl : l₁ + l₂ < α) (j₁ j₂ : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
        ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖)
      volume :=
  ((exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    hd hα hHZ hl₁ hl₂ hl j₁ j₂).choose_spec.2 ht).1

/-- $L^1$ integrability of every mixed derivative
`mixedIteratedFDeriv j₁ j₂ (kineticHeatKernel α t)` assuming
`HouZhangKernelEstimateHypothesis d α`. -/
theorem integrable_mixedIteratedFDeriv_kineticHeatKernel
    {d : ℕ} (hd : 1 ≤ d) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hHZ : HouZhangKernelEstimateHypothesis d α) (j₁ j₂ : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2) volume := by
  have hint := integrable_weighted_mixedIteratedFDeriv_kineticHeatKernel
    hd hα ht hHZ le_rfl le_rfl (by simpa using hα) j₁ j₂
  have hcd := contDiff_mixedIteratedFDeriv (k := 0) (m := j₁) (n := j₂)
    ((contDiff_kineticHeatKernel (V := Euc d) hα ht).of_le (by exact_mod_cast le_top))
  refine hint.mono' hcd.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  simp

/-- $L^1$ integrability of every full iterated derivative
`iteratedFDeriv ℝ k (kineticHeatKernel α t)` assuming `HouZhangKernelEstimateHypothesis d α`. -/
theorem integrable_iteratedFDeriv_kineticHeatKernel
    {d : ℕ} (hd : 1 ≤ d) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hHZ : HouZhangKernelEstimateHypothesis d α) (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ k (fun q ↦ kineticHeatKernel α t q.1 q.2) p) volume := by
  have hcd : ContDiff ℝ k (fun q : Euc d × Euc d ↦ kineticHeatKernel α t q.1 q.2) :=
    (contDiff_kineticHeatKernel hα ht).of_le (by exact_mod_cast le_top)
  have hsum : Integrable (fun p : Euc d × Euc d ↦
      (2 : ℝ) ^ k * ∑ m ∈ Finset.range (k + 1),
        ‖mixedIteratedFDeriv m (k - m) (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖)
      volume :=
    (integrable_finsetSum (Finset.range (k + 1)) fun m _ ↦
      (integrable_mixedIteratedFDeriv_kineticHeatKernel hd hα ht hHZ m (k - m)).norm).const_mul _
  refine hsum.mono' (hcd.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  exact norm_iteratedFDeriv_le_sum_mixedIteratedFDeriv hcd p.1 p.2

/-- $L^1$ integrability of `kineticHeatKernel α t` assuming
`HouZhangKernelEstimateHypothesis d α`. -/
theorem integrable_kineticHeatKernel
    {d : ℕ} (hd : 1 ≤ d) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hHZ : HouZhangKernelEstimateHypothesis d α) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      kineticHeatKernel α t p.1 p.2) volume := by
  have h0 := (integrable_mixedIteratedFDeriv_kineticHeatKernel hd hα ht hHZ 0 0).norm
  have hcd : AEStronglyMeasurable
      (fun p : Euc d × Euc d ↦ kineticHeatKernel α t p.1 p.2) volume :=
    (contDiff_kineticHeatKernel (V := Euc d) hα ht).continuous.aestronglyMeasurable
  refine h0.mono' hcd (Filter.Eventually.of_forall fun p ↦ ?_)
  simp

/-- **Exact $2\pi$-normalized Fourier transform of `kineticHeatKernel`** on
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`, under
`HouZhangKernelEstimateHypothesis d α`. -/
theorem fourier_kineticHeatKernel
    {d : ℕ} (hd : 1 ≤ d) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hHZ : HouZhangKernelEstimateHypothesis d α) (ξ η : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (kineticHeatKernel α t (WithLp.ofLp p).1 (WithLp.ofLp p).2 : ℂ))
      (WithLp.toLp 2 (ξ, η)) = (kineticHeatSymbol α t ξ η : ℂ) := by
  set W := WithLp 2 (Euc d × Euc d)
  set m : W → ℂ := fun p ↦ (kineticHeatSymbol α t (WithLp.ofLp p).1 (WithLp.ofLp p).2 : ℂ)
  have hm_cont : Continuous m :=
    Complex.continuous_ofReal.comp ((continuous_kineticHeatSymbol hα.le t).comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Euc d) (β := Euc d)))
  have hm_int : Integrable m volume :=
    (WithLp.volume_preserving_ofLp (Euc d) (Euc d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Euc d × Euc d)).symm.measurableEmbedding |>.mpr
      (Complex.ofRealCLM.integrable_comp (integrable_kineticHeatSymbol (V := Euc d) hα ht))
  have hm_inv_eq : ∀ q : W, 𝓕⁻ m q =
      (kineticHeatKernel α t (WithLp.ofLp q).1 (WithLp.ofLp q).2 : ℂ) := fun q ↦ by
    rw [Real.fourierInv_eq']
    have hcomp : (∫ p : W, Complex.exp (↑(2 * Real.pi * ⟪p, q⟫_ℝ) * Complex.I) • m p) =
        ∫ p : Euc d × Euc d, Complex.exp (2 * Real.pi * Complex.I *
          ((⟪(WithLp.ofLp q).1, p.1⟫_ℝ + ⟪(WithLp.ofLp q).2, p.2⟫_ℝ : ℝ) : ℂ)) *
          (kineticHeatSymbol α t p.1 p.2 : ℂ) := by
      have hmp := (WithLp.volume_preserving_ofLp (Euc d) (Euc d)).integral_comp
        (MeasurableEquiv.toLp 2 (Euc d × Euc d)).symm.measurableEmbedding
        (fun p : Euc d × Euc d ↦ Complex.exp (2 * Real.pi * Complex.I *
          ((⟪(WithLp.ofLp q).1, p.1⟫_ℝ + ⟪(WithLp.ofLp q).2, p.2⟫_ℝ : ℝ) : ℂ)) *
          (kineticHeatSymbol α t p.1 p.2 : ℂ))
      rw [← hmp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [m]
      rw [WithLp.prod_inner_apply, real_inner_comm (WithLp.ofLp p).1 (WithLp.ofLp q).1,
        real_inner_comm (WithLp.ofLp p).2 (WithLp.ofLp q).2, smul_eq_mul]
      congr 2; push_cast; ring
    rw [hcomp, ← kineticHeatKernelComplex_def, ofReal_kineticHeatKernel]
  have hFm_int : Integrable (𝓕 m) volume := by
    have hHm : 𝓕 m = fun w : W ↦
        (kineticHeatKernel α t (WithLp.ofLp (-w)).1 (WithLp.ofLp (-w)).2 : ℂ) := by
      ext w
      rw [show 𝓕 m w = 𝓕⁻ m (-w) from by rw [Real.fourierInv_eq_fourier_neg, neg_neg], hm_inv_eq]
    rw [hHm]
    have hk_lp : Integrable (fun p : W ↦
        (kineticHeatKernel α t (WithLp.ofLp p).1 (WithLp.ofLp p).2 : ℂ)) volume :=
      (WithLp.volume_preserving_ofLp (Euc d) (Euc d)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Euc d × Euc d)).symm.measurableEmbedding |>.mpr
        (Complex.ofRealCLM.integrable_comp (integrable_kineticHeatKernel hd hα ht hHZ))
    have hneg_mp : MeasurePreserving (Neg.neg : W → W) volume volume :=
      (LinearIsometryEquiv.neg ℝ (E := W)).measurePreserving
    exact (hneg_mp.integrable_comp_of_integrable hk_lp).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hinv := congrFun (hm_cont.fourier_fourierInv_eq hm_int hFm_int) (WithLp.toLp 2 (ξ, η))
  have h_eq : 𝓕⁻ m = fun p : W ↦
      (kineticHeatKernel α t (WithLp.ofLp p).1 (WithLp.ofLp p).2 : ℂ) := funext hm_inv_eq
  rw [h_eq] at hinv
  exact hinv

/-- **Unit total mass** $\iint_{\mathbb{R}^d \times \mathbb{R}^d} H_\alpha(t, x, v)\,dx\,dv = 1$
for $d \ge 1$, $\alpha > 0$, and $t > 0$ under `HouZhangKernelEstimateHypothesis d α`. -/
theorem integral_kineticHeatKernel
    {d : ℕ} (hd : 1 ≤ d) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hHZ : HouZhangKernelEstimateHypothesis d α) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), kineticHeatKernel α t p.1 p.2) =
      1 := by
  have hf := fourier_kineticHeatKernel hd hα ht hHZ 0 0
  rw [Real.fourier_eq, show (WithLp.toLp 2 ((0 : Euc d), (0 : Euc d))) = 0 from rfl] at hf
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    kineticHeatSymbol_zero_freq hα, Complex.ofReal_one] at hf
  have hint := (WithLp.volume_preserving_ofLp (Euc d) (Euc d)).integral_comp
    (MeasurableEquiv.toLp 2 (Euc d × Euc d)).symm.measurableEmbedding
    (fun p : Euc d × Euc d ↦ (kineticHeatKernel α t p.1 p.2 : ℂ))
  rw [hint, integral_complex_ofReal] at hf
  exact Complex.ofReal_injective hf

private theorem integral_fderiv_eq_zero_of_integrable
    {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V → F} (hg_diff : Differentiable ℝ g) (hg_int : Integrable g volume)
    (hdg_int : Integrable (fderiv ℝ g) volume) :
    ∫ x : V, fderiv ℝ g x = 0 := by
  ext e
  rw [ContinuousLinearMap.integral_apply hdg_int e, zero_apply]
  set f : V → ℝ := fun _ ↦ (1 : ℝ)
  have hf_diff : ∀ x ∈ tsupport g, DifferentiableAt ℝ f x := fun _ _ ↦ differentiableAt_const 1
  have hg_ts : ∀ x ∈ tsupport f, DifferentiableAt ℝ g x := fun x _ ↦ hg_diff x
  have h1 : Integrable (fun x : V ↦ fderiv ℝ f x e • g x) volume := by
    simp [f]
  have h2 : Integrable (fun x : V ↦ f x • fderiv ℝ g x e) volume := by
    simpa [f] using (ContinuousLinearMap.apply ℝ F e).integrable_comp hdg_int
  have h3 : Integrable (fun x : V ↦ f x • g x) volume := by simpa [f] using hg_int
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := (volume : Measure V)) (v := e) h1 h2 h3 hf_diff hg_ts
  simpa [f] using hibp

private theorem integral_slice_fderiv_snd_eq_zero {d : ℕ} {g : Euc d × Euc d → ℝ}
    (hg_cd : ContDiff ℝ 1 g) (hg_int : Integrable g volume)
    (hd_int : Integrable (fun p : Euc d × Euc d ↦ fderiv ℝ (fun u : Euc d ↦ g (p.1, u)) p.2)
      volume) (dv₀ : Euc d) :
    (∫ p : Euc d × Euc d, fderiv ℝ (fun u : Euc d ↦ g (p.1, u)) p.2 dv₀) = 0 := by
  have hint_der : Integrable
      (fun p : Euc d × Euc d ↦ fderiv ℝ (fun u : Euc d ↦ g (p.1, u)) p.2 dv₀) volume :=
    (ContinuousLinearMap.apply ℝ ℝ dv₀).integrable_comp hd_int
  rw [Measure.volume_eq_prod] at hint_der hg_int hd_int ⊢
  rw [MeasureTheory.integral_prod _ hint_der]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hg_int.prod_right_ae, hd_int.prod_right_ae] with x hxm hxd
  have hdiff_x : Differentiable ℝ (fun u : Euc d ↦ g (x, u)) :=
    (hg_cd.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable_one
  have h0 := integral_fderiv_eq_zero_of_integrable hdiff_x hxm hxd
  simp [← ContinuousLinearMap.integral_apply hxd dv₀, h0]

private theorem integral_slice_fderiv_fst_eq_zero {d : ℕ} {g : Euc d × Euc d → ℝ}
    (hg_cd : ContDiff ℝ 1 g) (hg_int : Integrable g volume)
    (hd_int : Integrable (fun p : Euc d × Euc d ↦ fderiv ℝ (fun y : Euc d ↦ g (y, p.2)) p.1)
      volume) (dx₀ : Euc d) :
    (∫ p : Euc d × Euc d, fderiv ℝ (fun y : Euc d ↦ g (y, p.2)) p.1 dx₀) = 0 := by
  have hint_der : Integrable
      (fun p : Euc d × Euc d ↦ fderiv ℝ (fun y : Euc d ↦ g (y, p.2)) p.1 dx₀) volume :=
    (ContinuousLinearMap.apply ℝ ℝ dx₀).integrable_comp hd_int
  rw [Measure.volume_eq_prod] at hint_der hg_int hd_int ⊢
  rw [MeasureTheory.integral_prod_symm _ hint_der]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hg_int.prod_left_ae, hd_int.prod_left_ae] with v hvm hvd
  have hdiff_v : Differentiable ℝ (fun y : Euc d ↦ g (y, v)) :=
    (hg_cd.comp (contDiff_id.prodMk (contDiff_const (c := v)))).differentiable_one
  have h0 := integral_fderiv_eq_zero_of_integrable hdiff_v hvm hvd
  simp [← ContinuousLinearMap.integral_apply hvd dx₀, h0]

/-- **Zero-mean mixed derivatives:** for `d ≥ 1`, `α > 0`, `t > 0`, and `1 ≤ j₁ + j₂`,
`∫ p, D_x^{j₁} D_v^{j₂} H_α(t, p.1, p.2) = 0` under `HouZhangKernelEstimateHypothesis d α`. -/
theorem integral_mixedIteratedFDeriv_kineticHeatKernel_eq_zero
    {d : ℕ} (hd : 1 ≤ d) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hHZ : HouZhangKernelEstimateHypothesis d α) {j₁ j₂ : ℕ} (hj : 1 ≤ j₁ + j₂) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2) = 0 := by
  have hcd_all : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Euc d × Euc d ↦ kineticHeatKernel α t q.1 q.2) :=
    contDiff_kineticHeatKernel hα ht
  have hint_main := integrable_mixedIteratedFDeriv_kineticHeatKernel hd hα ht hHZ j₁ j₂
  ext dx dv
  let ev_main : (Euc d [×j₁]→L[ℝ] (Euc d [×j₂]→L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j₂ ↦ Euc d) ℝ dv).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j₁ ↦ Euc d) _ dx)
  change ev_main (∫ p : Euc d × Euc d,
    mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2) = 0
  rw [← ev_main.integral_comp_comm hint_main]
  rcases Nat.eq_zero_or_pos j₁ with rfl | hj₁
  · have hj₂ : 1 ≤ j₂ := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj₂)
    have hint_m := integrable_mixedIteratedFDeriv_kineticHeatKernel hd hα ht hHZ 0 m
    have hcd_m : ContDiff ℝ 1
        (fun p : Euc d × Euc d ↦
          mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2) :=
      contDiff_mixedIteratedFDeriv (hcd_all.of_le (by exact_mod_cast le_top))
    have hcd_top : ContDiff ℝ (1 + 0 + m : ℕ)
        (fun q : Euc d × Euc d ↦ kineticHeatKernel α t q.1 q.2) :=
      hcd_all.of_le (by exact_mod_cast le_top)
    let ev_sub : (Euc d [×0]→L[ℝ] (Euc d [×m]→L[ℝ] ℝ)) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Euc d) ℝ (Fin.tail dv)).comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Euc d) _ dx)
    let g : Euc d × Euc d → ℝ := fun p ↦
      ev_sub (mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2)
    have hg_cd : ContDiff ℝ 1 g := ev_sub.contDiff.comp hcd_m
    have hg_int : Integrable g volume := ev_sub.integrable_comp hint_m
    have hev_deriv : ∀ x v : Euc d,
        fderiv ℝ (fun u : Euc d ↦ g (x, u)) v (dv 0) =
        ev_main (mixedIteratedFDeriv 0 (m + 1)
          (fun q ↦ kineticHeatKernel α t q.1 q.2) x v) := fun x v ↦ by
      have hcd_x : Differentiable ℝ (fun u : Euc d ↦
          mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) x u) :=
        (hcd_m.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable_one
      have hcomp : fderiv ℝ (fun u : Euc d ↦ ev_sub
          (mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) x u)) v (dv 0) =
          ev_sub (fderiv ℝ (fun u : Euc d ↦
            mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) x u) v (dv 0)) :=
        congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L (dv 0))
          ((ev_sub.hasFDerivAt.comp v (hcd_x v).hasFDerivAt).fderiv)
      change fderiv ℝ (fun u : Euc d ↦ ev_sub
        (mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) x u)) v (dv 0) = _
      rw [hcomp]
      simp only [ev_sub, ev_main, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.apply_apply]
      rw [fderiv_snd_mixedIteratedFDeriv_apply hcd_top x v (dv 0) dx (Fin.tail dv),
        Fin.cons_self_tail]
    have hg_deriv_int : Integrable (fun p : Euc d × Euc d ↦
        fderiv ℝ (fun u : Euc d ↦ g (p.1, u)) p.2) volume := by
      have hdom : Integrable (fun p : Euc d × Euc d ↦ ‖ev_sub‖ *
          ‖mixedIteratedFDeriv 0 (m + 1)
            (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖) volume :=
        (integrable_mixedIteratedFDeriv_kineticHeatKernel hd hα ht hHZ 0 (m + 1)).norm.const_mul _
      refine hdom.mono' (continuous_fderiv_slice_snd hg_cd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dv₀ ↦ ?_
      have hcd_x : Differentiable ℝ (fun u : Euc d ↦
          mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 u) :=
        (hcd_m.comp ((contDiff_const (c := p.1)).prodMk contDiff_id)).differentiable_one
      have hcomp : fderiv ℝ (fun u : Euc d ↦ ev_sub
          (mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 u)) p.2 dv₀ =
          ev_sub (fderiv ℝ (fun u : Euc d ↦
            mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 u) p.2 dv₀) :=
        congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L dv₀)
          ((ev_sub.hasFDerivAt.comp p.2 (hcd_x p.2).hasFDerivAt).fderiv)
      change ‖fderiv ℝ (fun u : Euc d ↦ ev_sub
        (mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 u)) p.2 dv₀‖ ≤ _
      rw [hcomp]
      have h1 : ‖ev_sub (fderiv ℝ (fun u : Euc d ↦
          mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 u) p.2 dv₀)‖ ≤
          ‖ev_sub‖ * ‖fderiv ℝ (fun u : Euc d ↦
          mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 u) p.2 dv₀‖ :=
        ev_sub.le_opNorm _
      have h2 : ‖fderiv ℝ (fun u : Euc d ↦
          mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 u) p.2 dv₀‖ ≤
          ‖fderiv ℝ (fun u : Euc d ↦
          mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 u) p.2‖ * ‖dv₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [norm_mixedIteratedFDeriv_succ_right hcd_top p.1 p.2]
      calc _ ≤ ‖ev_sub‖ * (‖fderiv ℝ (fun u : Euc d ↦
            mixedIteratedFDeriv 0 m (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 u) p.2‖ *
            ‖dv₀‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = _ := by ring
    simp_rw [fun p : Euc d × Euc d ↦ (hev_deriv p.1 p.2).symm]
    exact integral_slice_fderiv_snd_eq_zero hg_cd hg_int hg_deriv_int (dv 0)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj₁)
    have hint_m := integrable_mixedIteratedFDeriv_kineticHeatKernel hd hα ht hHZ m j₂
    have hcd_m : ContDiff ℝ 1
        (fun p : Euc d × Euc d ↦
          mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2) :=
      contDiff_mixedIteratedFDeriv (hcd_all.of_le (by exact_mod_cast le_top))
    let ev_sub : (Euc d [×m]→L[ℝ] (Euc d [×j₂]→L[ℝ] ℝ)) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j₂ ↦ Euc d) ℝ dv).comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Euc d) _ (Fin.tail dx))
    let g : Euc d × Euc d → ℝ := fun p ↦
      ev_sub (mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2)
    have hg_cd : ContDiff ℝ 1 g := ev_sub.contDiff.comp hcd_m
    have hg_int : Integrable g volume := ev_sub.integrable_comp hint_m
    have hev_deriv : ∀ x v : Euc d,
        fderiv ℝ (fun y : Euc d ↦ g (y, v)) x (dx 0) =
        ev_main (mixedIteratedFDeriv (m + 1) j₂
          (fun q ↦ kineticHeatKernel α t q.1 q.2) x v) := fun x v ↦ by
      have hcd_v : Differentiable ℝ (fun y : Euc d ↦
          mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y v) :=
        (hcd_m.comp (contDiff_id.prodMk (contDiff_const (c := v)))).differentiable_one
      have hcomp : fderiv ℝ (fun y : Euc d ↦ ev_sub
          (mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y v)) x (dx 0) =
          ev_sub (fderiv ℝ (fun y : Euc d ↦
            mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y v) x (dx 0)) :=
        congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L (dx 0))
          ((ev_sub.hasFDerivAt.comp x (hcd_v x).hasFDerivAt).fderiv)
      change fderiv ℝ (fun y : Euc d ↦ ev_sub
        (mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y v)) x (dx 0) = _
      rw [hcomp]
      simp only [ev_sub, ev_main, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.apply_apply]
      rw [fderiv_fst_mixedIteratedFDeriv_apply m j₂ _ x v (dx 0) (Fin.tail dx) dv,
        Fin.cons_self_tail]
    have hg_deriv_int : Integrable (fun p : Euc d × Euc d ↦
        fderiv ℝ (fun y : Euc d ↦ g (y, p.2)) p.1) volume := by
      have hdom : Integrable (fun p : Euc d × Euc d ↦ ‖ev_sub‖ *
          ‖mixedIteratedFDeriv (m + 1) j₂
            (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2‖) volume :=
        (integrable_mixedIteratedFDeriv_kineticHeatKernel hd hα ht hHZ (m + 1) j₂).norm.const_mul _
      refine hdom.mono' (continuous_fderiv_slice_fst hg_cd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dx₀ ↦ ?_
      have hcd_v : Differentiable ℝ (fun y : Euc d ↦
          mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y p.2) :=
        (hcd_m.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable_one
      have hcomp : fderiv ℝ (fun y : Euc d ↦ ev_sub
          (mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y p.2)) p.1 dx₀ =
          ev_sub (fderiv ℝ (fun y : Euc d ↦
            mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y p.2) p.1 dx₀) :=
        congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L dx₀)
          ((ev_sub.hasFDerivAt.comp p.1 (hcd_v p.1).hasFDerivAt).fderiv)
      change ‖fderiv ℝ (fun y : Euc d ↦ ev_sub
        (mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y p.2)) p.1 dx₀‖ ≤ _
      rw [hcomp]
      have h1 : ‖ev_sub (fderiv ℝ (fun y : Euc d ↦
          mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y p.2) p.1 dx₀)‖ ≤
          ‖ev_sub‖ * ‖fderiv ℝ (fun y : Euc d ↦
          mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y p.2) p.1 dx₀‖ :=
        ev_sub.le_opNorm _
      have h2 : ‖fderiv ℝ (fun y : Euc d ↦
          mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y p.2) p.1 dx₀‖ ≤
          ‖fderiv ℝ (fun y : Euc d ↦
          mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y p.2) p.1‖ *
            ‖dx₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [norm_mixedIteratedFDeriv_succ_left m j₂ _ p.1 p.2]
      calc _ ≤ ‖ev_sub‖ * (‖fderiv ℝ (fun y : Euc d ↦
            mixedIteratedFDeriv m j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) y p.2) p.1‖ *
            ‖dx₀‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = _ := by ring
    simp_rw [fun p : Euc d × Euc d ↦ (hev_deriv p.1 p.2).symm]
    exact integral_slice_fderiv_fst_eq_zero hg_cd hg_int hg_deriv_int (dx 0)

/-- Zero mean of the velocity Fréchet derivative of `kineticHeatKernel α t`. -/
theorem integral_fderiv_snd_kineticHeatKernel_eq_zero
    {d : ℕ} (hd : 1 ≤ d) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hHZ : HouZhangKernelEstimateHypothesis d α) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun v ↦ kineticHeatKernel α t p.1 v) p.2) = 0 := by
  have h0 := integral_mixedIteratedFDeriv_kineticHeatKernel_eq_zero hd hα ht hHZ
    (j₁ := 0) (j₂ := 1) (by decide)
  have hint_m := integrable_mixedIteratedFDeriv_kineticHeatKernel hd hα ht hHZ 0 1
  have hcd : ContDiff ℝ 1 (fun q : Euc d × Euc d ↦ kineticHeatKernel α t q.1 q.2) :=
    (contDiff_kineticHeatKernel (V := Euc d) hα ht).of_le (by exact_mod_cast le_top)
  have hint_f : Integrable (fun p : Euc d × Euc d ↦
      fderiv ℝ (fun v ↦ kineticHeatKernel α t p.1 v) p.2) volume :=
    hint_m.norm.mono' (continuous_fderiv_slice_snd hcd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by rw [norm_mixedIteratedFDeriv_zero_one])
  ext dv
  rw [ContinuousLinearMap.integral_apply hint_f dv, zero_apply]
  let ev : (Euc d [×0]→L[ℝ] (Euc d [×1]→L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Euc d) ℝ (fun _ ↦ dv)).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Euc d) _ 0)
  rw [show (∫ p : Euc d × Euc d, fderiv ℝ (fun v ↦ kineticHeatKernel α t p.1 v) p.2 dv) =
      ev (∫ p : Euc d × Euc d,
        mixedIteratedFDeriv 0 1 (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2) by
    rw [← ev.integral_comp_comm hint_m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [ev, mixedIteratedFDeriv_def], h0, map_zero]

/-- Zero mean of the spatial Fréchet derivative of `kineticHeatKernel α t`. -/
theorem integral_fderiv_fst_kineticHeatKernel_eq_zero
    {d : ℕ} (hd : 1 ≤ d) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hHZ : HouZhangKernelEstimateHypothesis d α) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun x ↦ kineticHeatKernel α t x p.2) p.1) = 0 := by
  have h0 := integral_mixedIteratedFDeriv_kineticHeatKernel_eq_zero hd hα ht hHZ
    (j₁ := 1) (j₂ := 0) (by decide)
  have hint_m := integrable_mixedIteratedFDeriv_kineticHeatKernel hd hα ht hHZ 1 0
  have hcd : ContDiff ℝ 1 (fun q : Euc d × Euc d ↦ kineticHeatKernel α t q.1 q.2) :=
    (contDiff_kineticHeatKernel (V := Euc d) hα ht).of_le (by exact_mod_cast le_top)
  have hint_f : Integrable (fun p : Euc d × Euc d ↦
      fderiv ℝ (fun x ↦ kineticHeatKernel α t x p.2) p.1) volume :=
    hint_m.norm.mono' (continuous_fderiv_slice_fst hcd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by rw [norm_mixedIteratedFDeriv_one_zero])
  ext dx
  rw [ContinuousLinearMap.integral_apply hint_f dx, zero_apply]
  let ev : (Euc d [×1]→L[ℝ] (Euc d [×0]→L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Euc d) ℝ 0).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Euc d) _ (fun _ ↦ dx))
  rw [show (∫ p : Euc d × Euc d, fderiv ℝ (fun x ↦ kineticHeatKernel α t x p.2) p.1 dx) =
      ev (∫ p : Euc d × Euc d,
        mixedIteratedFDeriv 1 0 (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2) by
    rw [← ev.integral_comp_comm hint_m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    let c0 : ℝ →L[ℝ] (Euc d [×0]→L[ℝ] ℝ) :=
      (continuousMultilinearCurryFin0 ℝ (Euc d) ℝ).symm.toContinuousLinearMap
    have heq : (fun y : Euc d ↦ iteratedFDeriv ℝ 0 (fun u : Euc d ↦
          kineticHeatKernel α t y u) p.2) =
        c0 ∘ (fun y : Euc d ↦ kineticHeatKernel α t y p.2) := by
      funext y; ext w; simp [c0]
    have hd0 : Differentiable ℝ (fun y : Euc d ↦ kineticHeatKernel α t y p.2) :=
      (hcd.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable_one
    have hfd := (c0.hasFDerivAt.comp p.1 (hd0 p.1).hasFDerivAt).fderiv
    simp only [ev, mixedIteratedFDeriv_def, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply]
    rw [heq, hfd]
    simp [c0], h0, map_zero]

end WeightedKernelEstimates

/-! ### 2. Translated Difference Weighted $L^1$ Bounds -/

section TranslatedDifferenceEstimates

private theorem weighted_transDiff_shift_aux
    {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    {l₁ l₂ : ℝ} (hl₁ : l₁ ∈ Set.Icc (0 : ℝ) 1)
    {M : Euc d × Euc d → H} (hM_cont : Continuous M)
    (hM1 : Integrable (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M p‖) volume)
    (hM0 : Integrable (fun p : Euc d × Euc d ↦ ‖p.2‖ ^ l₂ * ‖M p‖) volume) (b : Euc d) :
    Integrable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖) volume ∧
    (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖) ≤
      (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M p‖) +
        ‖b‖ ^ l₁ * ∫ p : Euc d × Euc d, ‖p.2‖ ^ l₂ * ‖M p‖ := by
  let e_sub : (Euc d × Euc d) ≃ᵐ (Euc d × Euc d) :=
    (MeasurableEquiv.subRight b).prodCongr (MeasurableEquiv.refl (Euc d))
  have hmp : MeasurePreserving e_sub volume volume := by
    rw [show (e_sub : Euc d × Euc d → Euc d × Euc d) = Prod.map (· - b) id from rfl,
      Measure.volume_eq_prod]
    exact (MeasureTheory.measurePreserving_sub_right volume b).prod (MeasurePreserving.id volume)
  have hshift1 : Integrable (fun p : Euc d × Euc d ↦
      ‖p.1 - b‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖) volume :=
    (hmp.integrable_comp_of_integrable hM1).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hshift0 : Integrable (fun p : Euc d × Euc d ↦
      ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖) volume :=
    (hmp.integrable_comp_of_integrable hM0).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hdom_b : Integrable (fun p : Euc d × Euc d ↦
      ‖p.1 - b‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖ +
        ‖b‖ ^ l₁ * (‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖)) volume :=
    hshift1.add (hshift0.const_mul _)
  have hmeas_b : AEStronglyMeasurable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖) volume :=
    (((measurable_fst.norm.pow_const l₁).mul (measurable_snd.norm.pow_const l₂)).mul
      (hM_cont.comp ((continuous_fst.sub continuous_const).prodMk
        continuous_snd)).norm.measurable).aestronglyMeasurable
  have hpt_b : ∀ p : Euc d × Euc d,
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖ ≤
        ‖p.1 - b‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖ +
          ‖b‖ ^ l₁ * (‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖) := fun p ↦ by
    have htri : ‖p.1‖ ≤ ‖p.1 - b‖ + ‖b‖ := by
      simpa [sub_add_cancel] using norm_add_le (p.1 - b) b
    have hrp : ‖p.1‖ ^ l₁ ≤ ‖p.1 - b‖ ^ l₁ + ‖b‖ ^ l₁ :=
      (Real.rpow_le_rpow (norm_nonneg _) htri hl₁.1).trans
        (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg b) hl₁.1 hl₁.2)
    calc ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖
        ≤ (‖p.1 - b‖ ^ l₁ + ‖b‖ ^ l₁) * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖ := by gcongr
      _ = _ := by ring
  have hint_b : Integrable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖) volume :=
    hdom_b.mono' hmeas_b (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt_b p)
  refine ⟨hint_b, ?_⟩
  calc (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖)
      ≤ ∫ p : Euc d × Euc d,
          (‖p.1 - b‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖ +
            ‖b‖ ^ l₁ * (‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖)) :=
        integral_mono hint_b hdom_b hpt_b
    _ = (∫ p : Euc d × Euc d, ‖p.1 - b‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖) +
          ‖b‖ ^ l₁ * ∫ p : Euc d × Euc d, ‖p.2‖ ^ l₂ * ‖M (p.1 - b, p.2)‖ := by
        rw [integral_add hshift1 (hshift0.const_mul _), integral_const_mul]
    _ = _ := by
        have hi1 := hmp.integral_comp e_sub.measurableEmbedding
          (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖M p‖)
        have hi0 := hmp.integral_comp e_sub.measurableEmbedding
          (fun p : Euc d × Euc d ↦ ‖p.2‖ ^ l₂ * ‖M p‖)
        rw [← hi1, ← hi0]; rfl

private theorem weighted_transDiff_fst_aux
    {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G]
    {l₁ l₂ T S C₁ C₂ C₃ C₄ : ℝ} (hl₁ : l₁ ∈ Set.Icc (0 : ℝ) 1)
    (hT : 0 < T) (hS : 0 ≤ S) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    {K : Euc d × Euc d → F} {Kd : Euc d × Euc d → G}
    (hK_cd : ContDiff ℝ 1 K) (hKd_cont : Continuous Kd)
    (hderiv_le : ∀ x v : Euc d, ‖fderiv ℝ (fun y : Euc d ↦ K (y, v)) x‖ ≤ ‖Kd (x, v)‖)
    (hint_1 : Integrable (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p‖) volume)
    (hle_1 : (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p‖) ≤ C₁ * T ^ l₁ * S)
    (hint_0 : Integrable (fun p : Euc d × Euc d ↦ ‖p.2‖ ^ l₂ * ‖K p‖) volume)
    (hle_0 : (∫ p : Euc d × Euc d, ‖p.2‖ ^ l₂ * ‖K p‖) ≤ C₂ * S)
    (hint_d1 : Integrable (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖Kd p‖) volume)
    (hle_d1 : (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖Kd p‖) ≤ C₃ * T ^ (l₁ - 1) * S)
    (hint_d0 : Integrable (fun p : Euc d × Euc d ↦ ‖p.2‖ ^ l₂ * ‖Kd p‖) volume)
    (hle_d0 : (∫ p : Euc d × Euc d, ‖p.2‖ ^ l₂ * ‖Kd p‖) ≤ C₄ * T⁻¹ * S)
    (a : Euc d) :
    Integrable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖) volume ∧
    (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖) ≤
      (3 * max C₁ C₂ + 2 * max C₃ C₄) * ‖a‖ ^ l₁ * (min 1 (‖a‖ / T)) ^ (1 - l₁) * S := by
  have hmeas : AEStronglyMeasurable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖) volume :=
    (((measurable_fst.norm.pow_const l₁).mul (measurable_snd.norm.pow_const l₂)).mul
      ((hK_cd.continuous.sub (hK_cd.continuous.comp
        ((continuous_fst.sub continuous_const).prodMk
          continuous_snd))).norm.measurable)).aestronglyMeasurable
  obtain ⟨hint_a, hshift_le⟩ := weighted_transDiff_shift_aux hl₁ hK_cd.continuous hint_1 hint_0 a
  have hdom_sub : Integrable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p‖ + ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K (p.1 - a, p.2)‖) volume :=
    hint_1.add hint_a
  have hpt_sub : ∀ p : Euc d × Euc d,
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖ ≤
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p‖ + ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K (p.1 - a, p.2)‖ :=
    fun p ↦ by
    calc ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖
        ≤ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * (‖K p‖ + ‖K (p.1 - a, p.2)‖) := by
          gcongr; exact norm_sub_le _ _
      _ = _ := by ring
  have hint_main : Integrable (fun p : Euc d × Euc d ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖) volume :=
    hdom_sub.mono' hmeas (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt_sub p)
  refine ⟨hint_main, ?_⟩
  rcases eq_or_ne a 0 with rfl | ha_ne
  · simp only [sub_zero, sub_self, norm_zero, mul_zero, integral_zero]
    positivity
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  by_cases ha_le : ‖a‖ ≤ T
  · have hmin : min 1 (‖a‖ / T) = ‖a‖ / T := min_eq_right ((div_le_one hT).mpr ha_le)
    rw [hmin]
    have hK_y_cont : ∀ v : Euc d,
        Continuous (fun y : Euc d ↦ fderiv ℝ (fun z : Euc d ↦ K (z, v)) y) := fun v ↦
      (continuous_fderiv_slice_fst hK_cd).comp (continuous_id.prodMk continuous_const)
    have hftc : ∀ p : Euc d × Euc d,
        K p - K (p.1 - a, p.2) =
          ∫ s in (0 : ℝ)..1, fderiv ℝ (fun y : Euc d ↦ K (y, p.2)) (p.1 - s • a) a := fun p ↦ by
      let γ : ℝ → Euc d := fun s ↦ p.1 - s • a
      let φ : ℝ → F := fun s ↦ K (γ s, p.2)
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt φ (-(fderiv ℝ (fun y : Euc d ↦ K (y, p.2)) (p.1 - s • a) a)) s :=
        fun s _ ↦ by
        have hγ : HasDerivAt γ (-a) s := by
          have h1 : HasDerivAt (fun _ : ℝ ↦ p.1) (0 : Euc d) s := hasDerivAt_const s p.1
          have h2 : HasDerivAt (fun r : ℝ ↦ r • a) ((1 : ℝ) • a) s :=
            (hasDerivAt_id s).smul_const a
          convert h1.sub h2 using 1
          simp
        have hK_y : HasFDerivAt (fun y : Euc d ↦ K (y, p.2))
            (fderiv ℝ (fun y : Euc d ↦ K (y, p.2)) (p.1 - s • a)) (p.1 - s • a) :=
          ((hK_cd.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable_one
            (p.1 - s • a)).hasFDerivAt
        have hcomp := hK_y.comp_hasDerivAt s hγ
        rw [map_neg] at hcomp
        exact hcomp
      have hcont_d : Continuous (fun s : ℝ ↦
          -(fderiv ℝ (fun y : Euc d ↦ K (y, p.2)) (p.1 - s • a) a)) :=
        (((ContinuousLinearMap.apply ℝ F a).continuous.comp (hK_y_cont p.2)).comp
          (continuous_const.sub (continuous_id.smul continuous_const))).neg
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_d.intervalIntegrable 0 1)
      simp only [φ, γ, zero_smul, sub_zero, one_smul] at hint_eq
      rw [intervalIntegral.integral_neg] at hint_eq
      have hsub : ∫ s in (0 : ℝ)..1, fderiv ℝ (fun y : Euc d ↦ K (y, p.2)) (p.1 - s • a) a =
          -(K (p.1 - a, p.2) - K (p.1, p.2)) := neg_eq_iff_eq_neg.mp hint_eq
      simpa [neg_sub] using hsub.symm
    have hnorm_ftc : ∀ p : Euc d × Euc d,
        ‖K p - K (p.1 - a, p.2)‖ ≤
          ‖a‖ * ∫ s in (0 : ℝ)..1, ‖Kd (p.1 - s • a, p.2)‖ := fun p ↦ by
      rw [hftc p, intervalIntegral.integral_of_le zero_le_one]
      calc ‖∫ s in Set.Ioc (0 : ℝ) 1,
              fderiv ℝ (fun y : Euc d ↦ K (y, p.2)) (p.1 - s • a) a‖
          ≤ ∫ s in Set.Ioc (0 : ℝ) 1,
              ‖fderiv ℝ (fun y : Euc d ↦ K (y, p.2)) (p.1 - s • a) a‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, ‖a‖ * ‖Kd (p.1 - s • a, p.2)‖ := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s _ ↦ ?_
            · exact ((((ContinuousLinearMap.apply ℝ F a).continuous.comp (hK_y_cont p.2)).comp
                (continuous_const.sub (continuous_id.smul
                  continuous_const))).norm).continuousOn.integrableOn_Icc.mono_set
                Ioc_subset_Icc_self
            · exact (continuous_const.mul ((hKd_cont.comp
                ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk
                  continuous_const)).norm)).continuousOn.integrableOn_Icc.mono_set
                Ioc_subset_Icc_self
            · rw [mul_comm]
              exact (ContinuousLinearMap.le_opNorm _ a).trans
                (mul_le_mul_of_nonneg_right (hderiv_le (p.1 - s • a) p.2) ha_pos.le)
        _ = ‖a‖ * ∫ s in (0 : ℝ)..1, ‖Kd (p.1 - s • a, p.2)‖ := by
            rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    set B : ℝ := (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖Kd p‖) +
      ‖a‖ ^ l₁ * ∫ p : Euc d × Euc d, ‖p.2‖ ^ l₂ * ‖Kd p‖
    have hKd_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Integrable (fun p : Euc d × Euc d ↦
          ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖Kd (p.1 - s • a, p.2)‖) volume ∧
        (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖Kd (p.1 - s • a, p.2)‖) ≤ B :=
      fun s hs ↦ by
      obtain ⟨h1, h2⟩ := weighted_transDiff_shift_aux hl₁ hKd_cont hint_d1 hint_d0 (s • a)
      refine ⟨h1, h2.trans ?_⟩
      have hsa_le : ‖s • a‖ ^ l₁ ≤ ‖a‖ ^ l₁ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact Real.rpow_le_rpow (mul_nonneg hs.1 (norm_nonneg a))
          (by nlinarith [hs.2, norm_nonneg a]) hl₁.1
      have hi_nn : 0 ≤ ∫ p : Euc d × Euc d, ‖p.2‖ ^ l₂ * ‖Kd p‖ :=
        integral_nonneg fun _ ↦ by positivity
      dsimp [B]; gcongr
    have hprod_int : Integrable (fun q : ℝ × (Euc d × Euc d) ↦
        ‖q.2.1‖ ^ l₁ * ‖q.2.2‖ ^ l₂ * ‖Kd (q.2.1 - q.1 • a, q.2.2)‖)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
      have hmeas_q : AEStronglyMeasurable (fun q : ℝ × (Euc d × Euc d) ↦
          ‖q.2.1‖ ^ l₁ * ‖q.2.2‖ ^ l₂ * ‖Kd (q.2.1 - q.1 • a, q.2.2)‖)
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
        (((measurable_snd.fst.norm.pow_const l₁).mul
          (measurable_snd.snd.norm.pow_const l₂)).mul
          (hKd_cont.comp ((continuous_snd.fst.sub
            (continuous_fst.smul continuous_const)).prodMk
              continuous_snd.snd)).norm.measurable).aestronglyMeasurable
      refine (MeasureTheory.integrable_prod_iff hmeas_q).mpr ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hKd_s s (Ioc_subset_Icc_self hs)).1
      · refine (integrableOn_const (C := B) (hs := by simp)).mono'
          (hmeas_q.norm.integral_prod_right') ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
        refine (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)).le.trans
          (hKd_s s (Ioc_subset_Icc_self hs)).2
        rw [Real.norm_of_nonneg (by positivity)]
    have hton : (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖) ≤
        ‖a‖ * B := by
      calc (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖)
          ≤ ∫ p : Euc d × Euc d,
              ‖a‖ * ∫ s in Set.Ioc (0 : ℝ) 1,
                ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖Kd (p.1 - s • a, p.2)‖ := by
            refine integral_mono hint_main ((hprod_int.integral_prod_right).const_mul ‖a‖)
              fun p ↦ ?_
            have h1 := mul_le_mul_of_nonneg_left (hnorm_ftc p)
              (by positivity : 0 ≤ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂)
            rw [intervalIntegral.integral_of_le zero_le_one] at h1
            calc ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖
                ≤ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
                    (‖a‖ * ∫ s in Set.Ioc (0 : ℝ) 1, ‖Kd (p.1 - s • a, p.2)‖) := h1
              _ = ∫ s in Set.Ioc (0 : ℝ) 1,
                    ‖a‖ * (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖Kd (p.1 - s • a, p.2)‖) := by
                  rw [← integral_const_mul, ← integral_const_mul]
                  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)
              _ = ‖a‖ * ∫ s in Set.Ioc (0 : ℝ) 1,
                    ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖Kd (p.1 - s • a, p.2)‖ :=
                  integral_const_mul _ _
        _ = ‖a‖ * ∫ s in Set.Ioc (0 : ℝ) 1,
              ∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖Kd (p.1 - s • a, p.2)‖ := by
            rw [integral_const_mul, ← MeasureTheory.integral_prod_symm _ hprod_int,
              MeasureTheory.integral_prod _ hprod_int]
        _ ≤ ‖a‖ * ∫ _ in Set.Ioc (0 : ℝ) 1, B := by
            refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
            refine setIntegral_mono_on hprod_int.integral_prod_left
              (integrableOn_const (hs := by simp)) measurableSet_Ioc fun s hs ↦ ?_
            exact (hKd_s s (Ioc_subset_Icc_self hs)).2
        _ = ‖a‖ * B := by simp
    have hpow_fac1 : ‖a‖ * T ^ (l₁ - 1) = ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) := by
      rw [Real.div_rpow ha_pos.le hT.le, div_eq_mul_inv, ← Real.rpow_neg hT.le,
        neg_sub, ← mul_assoc, ← Real.rpow_add ha_pos,
        show l₁ + (1 - l₁) = 1 by ring, Real.rpow_one]
    have hpow_fac2 : ‖a‖ * (‖a‖ ^ l₁ * T⁻¹) ≤ ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) := by
      have ha_rpow : ‖a‖ ^ l₁ ≤ T ^ l₁ := Real.rpow_le_rpow ha_pos.le ha_le hl₁.1
      calc ‖a‖ * (‖a‖ ^ l₁ * T⁻¹) ≤ ‖a‖ * (T ^ l₁ * T⁻¹) := by gcongr
        _ = ‖a‖ * T ^ (l₁ - 1) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hT]; ring_nf
        _ = ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) := hpow_fac1
    have hB_ub : ‖a‖ * B ≤
        (3 * max C₁ C₂ + 2 * max C₃ C₄) * ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) * S := by
      have hB0 : B ≤ C₃ * T ^ (l₁ - 1) * S + ‖a‖ ^ l₁ * (C₄ * T⁻¹ * S) := add_le_add hle_d1
        (mul_le_mul_of_nonneg_left hle_d0 (by positivity))
      have hterm1 : C₃ * (‖a‖ * T ^ (l₁ - 1)) * S ≤
          max C₃ C₄ * ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) * S := by
        calc C₃ * (‖a‖ * T ^ (l₁ - 1)) * S
            = C₃ * (‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁)) * S := by rw [hpow_fac1]
          _ = C₃ * ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) * S := by ring
          _ ≤ _ := by gcongr; exact le_max_left _ _
      have hterm2 : C₄ * (‖a‖ * (‖a‖ ^ l₁ * T⁻¹)) * S ≤
          max C₃ C₄ * ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) * S := by
        have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_fac2 hC₄) hS
        calc C₄ * (‖a‖ * (‖a‖ ^ l₁ * T⁻¹)) * S
            ≤ C₄ * (‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁)) * S := hp
          _ = C₄ * ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) * S := by ring
          _ ≤ _ := by gcongr; exact le_max_right _ _
      calc ‖a‖ * B ≤ ‖a‖ * (C₃ * T ^ (l₁ - 1) * S + ‖a‖ ^ l₁ * (C₄ * T⁻¹ * S)) := by gcongr
        _ = C₃ * (‖a‖ * T ^ (l₁ - 1)) * S + C₄ * (‖a‖ * (‖a‖ ^ l₁ * T⁻¹)) * S := by ring
        _ ≤ max C₃ C₄ * ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) * S +
              max C₃ C₄ * ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) * S := add_le_add hterm1 hterm2
        _ = (2 * max C₃ C₄) * ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) * S := by ring
        _ ≤ _ := by
            have hnn : 0 ≤ ‖a‖ ^ l₁ * (‖a‖ / T) ^ (1 - l₁) * S := by positivity
            have h12 : 0 ≤ 3 * max C₁ C₂ := by positivity
            nlinarith
    exact hton.trans hB_ub
  · push Not at ha_le
    have hmin : min 1 (‖a‖ / T) = 1 := min_eq_left ((one_le_div hT).mpr ha_le.le)
    rw [hmin, Real.one_rpow, mul_one]
    have hT_rpow : T ^ l₁ ≤ ‖a‖ ^ l₁ := Real.rpow_le_rpow hT.le ha_le.le hl₁.1
    calc (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p - K (p.1 - a, p.2)‖)
        ≤ ∫ p : Euc d × Euc d,
            (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p‖ + ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K (p.1 - a, p.2)‖) :=
          integral_mono hint_main hdom_sub hpt_sub
      _ = (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p‖) +
            ∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K (p.1 - a, p.2)‖ :=
          integral_add hint_1 hint_a
      _ ≤ (∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p‖) +
            ((∫ p : Euc d × Euc d, ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K p‖) +
              ‖a‖ ^ l₁ * ∫ p : Euc d × Euc d, ‖p.2‖ ^ l₂ * ‖K p‖) :=
          add_le_add_right hshift_le _
      _ ≤ C₁ * T ^ l₁ * S + (C₁ * T ^ l₁ * S + ‖a‖ ^ l₁ * (C₂ * S)) := by gcongr
      _ ≤ C₁ * ‖a‖ ^ l₁ * S + (C₁ * ‖a‖ ^ l₁ * S + ‖a‖ ^ l₁ * (C₂ * S)) := by gcongr
      _ ≤ (3 * max C₁ C₂ + 2 * max C₃ C₄) * ‖a‖ ^ l₁ * S := by
          have hnn : 0 ≤ ‖a‖ ^ l₁ * S := by positivity
          have hm1 := le_max_left C₁ C₂; have hm2 := le_max_right C₁ C₂
          have hm34 : 0 ≤ 2 * max C₃ C₄ := by positivity
          nlinarith

/-- **Spatial translated difference weighted $L^1$ bound** for mixed derivatives of
`kineticHeatKernel`: for `1 ≤ d`, `0 < α`, `l₁ ∈ [0, 1]`, `l₂ ≥ 0`, `l₁ + l₂ < α`, and
`j₁, j₂ ∈ ℕ`, assuming `HouZhangKernelEstimateHypothesis d α`, there exists `C > 0` independent
of `t > 0` and `a : EuclideanSpace ℝ (Fin d)`. -/
theorem exists_weighted_spatial_transDiff_kineticHeatKernel_le
    {d : ℕ} (hd : 1 ≤ d) {α l₁ l₂ : ℝ} (hα : 0 < α)
    (hHZ : HouZhangKernelEstimateHypothesis d α)
    (hl₁ : l₁ ∈ Set.Icc (0 : ℝ) 1) (hl₂ : 0 ≤ l₂) (hl : l₁ + l₂ < α) (j₁ j₂ : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ a : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
            mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) (p.1 - a) p.2‖)
        volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
            mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) (p.1 - a) p.2‖) ≤
        C * ‖a‖ ^ l₁ * (min 1 (‖a‖ / t ^ ((1 + α) / α))) ^ (1 - l₁) *
          t ^ ((-(j₁ : ℝ) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
  obtain ⟨C₁, hC₁, hL1⟩ := exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    hd hα hHZ hl₁.1 hl₂ hl j₁ j₂
  obtain ⟨C₂, hC₂, hL1_0⟩ := exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    hd hα hHZ le_rfl hl₂ (by linarith [hl₁.1]) j₁ j₂
  obtain ⟨C₃, hC₃, hL1_d⟩ := exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    hd hα hHZ hl₁.1 hl₂ hl (j₁ + 1) j₂
  obtain ⟨C₄, hC₄, hL1_d0⟩ := exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    hd hα hHZ le_rfl hl₂ (by linarith [hl₁.1]) (j₁ + 1) j₂
  refine ⟨3 * max C₁ C₂ + 2 * max C₃ C₄, by positivity, fun {t} ht a ↦ ?_⟩
  set T : ℝ := t ^ ((1 + α) / α)
  set S : ℝ := t ^ ((-(j₁ : ℝ) * (1 + α) + l₂ - (j₂ : ℝ)) / α)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos ht _
  have hS_nn : 0 ≤ S := (Real.rpow_pos_of_pos ht _).le
  set K := fun p : Euc d × Euc d ↦
    mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2
  set Kd := fun p : Euc d × Euc d ↦
    mixedIteratedFDeriv (j₁ + 1) j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2
  have hK_cd : ContDiff ℝ 1 K := contDiff_mixedIteratedFDeriv
    ((contDiff_kineticHeatKernel hα ht).of_le (by exact_mod_cast le_top))
  have hKd_cont : Continuous Kd := (contDiff_mixedIteratedFDeriv (k := 0) (m := j₁ + 1) (n := j₂)
    ((contDiff_kineticHeatKernel hα ht).of_le (by exact_mod_cast le_top))).continuous
  have hderiv_le : ∀ x v : Euc d, ‖fderiv ℝ (fun y : Euc d ↦ K (y, v)) x‖ ≤ ‖Kd (x, v)‖ := by
    intro x v; exact (norm_mixedIteratedFDeriv_succ_left j₁ j₂ _ x v).symm.le
  obtain ⟨hint_1, hle_1⟩ := hL1 ht
  obtain ⟨hint_0, hle_0⟩ := hL1_0 ht
  obtain ⟨hint_d1, hle_d1⟩ := hL1_d ht
  obtain ⟨hint_d0, hle_d0⟩ := hL1_d0 ht
  have he1 : T ^ l₁ * S = t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
    dsimp [T, S]; rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]; congr 1
    field_simp [hα.ne']; ring
  have he0 : S = t ^ (((0 - (j₁ : ℝ)) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
    dsimp [S]; ring_nf
  have hed1 : T ^ (l₁ - 1) * S =
      t ^ (((l₁ - ((j₁ + 1 : ℕ) : ℝ)) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
    dsimp [T, S]; rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]; congr 1
    push_cast; field_simp [hα.ne']; ring
  have hed0 : T⁻¹ * S = t ^ (((0 - ((j₁ + 1 : ℕ) : ℝ)) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
    dsimp [T, S]; rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1
    push_cast; field_simp [hα.ne']; ring
  have hint_0' : Integrable (fun p : Euc d × Euc d ↦ ‖p.2‖ ^ l₂ * ‖K p‖) volume := by
    simpa [K] using hint_0
  have hle_0' : (∫ p : Euc d × Euc d, ‖p.2‖ ^ l₂ * ‖K p‖) ≤ C₂ * S := by
    simpa [he0, K] using hle_0
  have hint_d0' : Integrable (fun p : Euc d × Euc d ↦ ‖p.2‖ ^ l₂ * ‖Kd p‖) volume := by
    simpa [Kd] using hint_d0
  have hle_d0' : (∫ p : Euc d × Euc d, ‖p.2‖ ^ l₂ * ‖Kd p‖) ≤ C₄ * T⁻¹ * S := by
    rw [mul_assoc, hed0]; simpa [Kd] using hle_d0
  exact weighted_transDiff_fst_aux hl₁ hT_pos hS_nn hC₁.le hC₃.le hC₄.le
    hK_cd hKd_cont hderiv_le hint_1 (hle_1.trans_eq (by rw [mul_assoc, he1]))
    hint_0' hle_0' hint_d1 (hle_d1.trans_eq (by rw [mul_assoc, hed1]))
    hint_d0' hle_d0' a

private theorem integrable_swap_weight {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    {M : Euc d × Euc d → H} {r₁ r₂ : ℝ}
    (hM : Integrable (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ r₁ * ‖p.2‖ ^ r₂ * ‖M p‖) volume) :
    Integrable (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ r₂ * ‖p.2‖ ^ r₁ * ‖(M ∘ Prod.swap) p‖) volume := by
  rw [Measure.volume_eq_prod] at hM ⊢
  exact hM.swap.congr (Filter.Eventually.of_forall fun p ↦ by
    change ‖p.2‖ ^ r₁ * ‖p.1‖ ^ r₂ * ‖M (p.2, p.1)‖ = ‖p.1‖ ^ r₂ * ‖p.2‖ ^ r₁ * ‖M (p.2, p.1)‖
    ring)

private theorem integral_swap_weight {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    (M : Euc d × Euc d → H) (r₁ r₂ : ℝ) :
    (∫ p : Euc d × Euc d, ‖p.1‖ ^ r₂ * ‖p.2‖ ^ r₁ * ‖(M ∘ Prod.swap) p‖) =
      ∫ p : Euc d × Euc d, ‖p.1‖ ^ r₁ * ‖p.2‖ ^ r₂ * ‖M p‖ := by
  rw [Measure.volume_eq_prod, ← MeasureTheory.integral_prod_swap
    (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ r₁ * ‖p.2‖ ^ r₂ * ‖M p‖)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply, Prod.swap]; ring

/-- **Velocity translated difference weighted $L^1$ bound** for mixed derivatives of
`kineticHeatKernel`: for `1 ≤ d`, `0 < α`, `l₁ ≥ 0`, `l₂ ∈ [0, 1]`, `l₁ + l₂ < α`, and
`j₁, j₂ ∈ ℕ`, assuming `HouZhangKernelEstimateHypothesis d α`, there exists `C > 0` independent
of `t > 0` and `a : EuclideanSpace ℝ (Fin d)`. -/
theorem exists_weighted_velocity_transDiff_kineticHeatKernel_le
    {d : ℕ} (hd : 1 ≤ d) {α l₁ l₂ : ℝ} (hα : 0 < α)
    (hHZ : HouZhangKernelEstimateHypothesis d α)
    (hl₁ : 0 ≤ l₁) (hl₂ : l₂ ∈ Set.Icc (0 : ℝ) 1) (hl : l₁ + l₂ < α) (j₁ j₂ : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ a : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
            mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 (p.2 - a)‖)
        volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ *
          ‖mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2 -
            mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 (p.2 - a)‖) ≤
        C * ‖a‖ ^ l₂ * (min 1 (‖a‖ / t ^ (1 / α))) ^ (1 - l₂) *
          t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) - (j₂ : ℝ)) / α) := by
  obtain ⟨C₁, hC₁, hL1⟩ := exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    hd hα hHZ hl₁ hl₂.1 hl j₁ j₂
  obtain ⟨C₂, hC₂, hL1_0⟩ := exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    hd hα hHZ hl₁ le_rfl (by linarith [hl₂.1]) j₁ j₂
  obtain ⟨C₃, hC₃, hL1_d⟩ := exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    hd hα hHZ hl₁ hl₂.1 hl j₁ (j₂ + 1)
  obtain ⟨C₄, hC₄, hL1_d0⟩ := exists_weighted_l1_mixedIteratedFDeriv_kineticHeatKernel_le
    hd hα hHZ hl₁ le_rfl (by linarith [hl₂.1]) j₁ (j₂ + 1)
  refine ⟨3 * max C₁ C₂ + 2 * max C₃ C₄, by positivity, fun {t} ht a ↦ ?_⟩
  set T : ℝ := t ^ (1 / α)
  set S : ℝ := t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) - (j₂ : ℝ)) / α)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos ht _
  have hS_nn : 0 ≤ S := (Real.rpow_pos_of_pos ht _).le
  set K0 := fun p : Euc d × Euc d ↦
    mixedIteratedFDeriv j₁ j₂ (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2
  set Kd0 := fun p : Euc d × Euc d ↦
    mixedIteratedFDeriv j₁ (j₂ + 1) (fun q ↦ kineticHeatKernel α t q.1 q.2) p.1 p.2
  set K := K0 ∘ Prod.swap; set Kd := Kd0 ∘ Prod.swap
  have hK0_cd : ContDiff ℝ 1 K0 := contDiff_mixedIteratedFDeriv
    ((contDiff_kineticHeatKernel hα ht).of_le (by exact_mod_cast le_top))
  have hK_cd : ContDiff ℝ 1 K :=
    hK0_cd.comp (ContinuousLinearEquiv.prodComm ℝ (Euc d) (Euc d)).contDiff
  have hKd_cont : Continuous Kd := ((contDiff_mixedIteratedFDeriv (k := 0) (m := j₁) (n := j₂ + 1)
    ((contDiff_kineticHeatKernel hα ht).of_le (by exact_mod_cast le_top))).continuous).comp
    continuous_swap
  have hcd_top : ContDiff ℝ (1 + j₁ + j₂ : ℕ)
      (fun q : Euc d × Euc d ↦ kineticHeatKernel α t q.1 q.2) :=
    (contDiff_kineticHeatKernel hα ht).of_le (by exact_mod_cast le_top)
  have hderiv_le : ∀ v x : Euc d, ‖fderiv ℝ (fun u : Euc d ↦ K (u, x)) v‖ ≤ ‖Kd (v, x)‖ := by
    intro v x; exact (norm_mixedIteratedFDeriv_succ_right hcd_top x v).symm.le
  obtain ⟨hint_1, hle_1⟩ := hL1 ht
  obtain ⟨hint_0, hle_0⟩ := hL1_0 ht
  obtain ⟨hint_d1, hle_d1⟩ := hL1_d ht
  obtain ⟨hint_d0, hle_d0⟩ := hL1_d0 ht
  have he1 : T ^ l₂ * S = t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) + l₂ - (j₂ : ℝ)) / α) := by
    dsimp [T, S]; rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]; congr 1
    field_simp [hα.ne']; ring
  have he0 : S = t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) + 0 - (j₂ : ℝ)) / α) := by
    dsimp [S]; ring_nf
  have hed1 : T ^ (l₂ - 1) * S =
      t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) + l₂ - ((j₂ + 1 : ℕ) : ℝ)) / α) := by
    dsimp [T, S]; rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]; congr 1
    push_cast; field_simp [hα.ne']; ring
  have hed0 : T⁻¹ * S =
      t ^ (((l₁ - (j₁ : ℝ)) * (1 + α) + 0 - ((j₂ + 1 : ℕ) : ℝ)) / α) := by
    dsimp [T, S]; rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1
    push_cast; field_simp [hα.ne']; ring
  have hint_0_sw : Integrable (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ (0 : ℝ) * ‖p.2‖ ^ l₁ * ‖K p‖)
      volume :=
    integrable_swap_weight (M := K0) (r₁ := l₁) (r₂ := 0) (by simpa [K0] using hint_0)
  have hint_d0_sw : Integrable (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ (0 : ℝ) * ‖p.2‖ ^ l₁ * ‖Kd p‖)
      volume :=
    integrable_swap_weight (M := Kd0) (r₁ := l₁) (r₂ := 0) (by simpa [Kd0] using hint_d0)
  have hle_0_sw : (∫ p : Euc d × Euc d, ‖p.2‖ ^ l₁ * ‖K p‖) ≤ C₂ * S := by
    have hsw := integral_swap_weight K0 l₁ 0
    simp only [Real.rpow_zero, one_mul, mul_one] at hsw
    rw [hsw, he0]; simpa [K0] using hle_0
  have hle_d0_sw : (∫ p : Euc d × Euc d, ‖p.2‖ ^ l₁ * ‖Kd p‖) ≤ C₄ * T⁻¹ * S := by
    have hsw := integral_swap_weight Kd0 l₁ 0
    simp only [Real.rpow_zero, one_mul, mul_one] at hsw
    rw [hsw, mul_assoc, hed0]; simpa [Kd0] using hle_d0
  obtain ⟨hres_int, hres_le⟩ := weighted_transDiff_fst_aux hl₂
    hT_pos hS_nn hC₁.le hC₃.le hC₄.le hK_cd hKd_cont hderiv_le
    (integrable_swap_weight hint_1)
    ((integral_swap_weight K0 l₁ l₂).symm ▸ hle_1.trans_eq (by rw [mul_assoc, he1]))
    (by simpa using hint_0_sw) hle_0_sw
    (integrable_swap_weight hint_d1)
    ((integral_swap_weight Kd0 l₁ l₂).symm ▸ hle_d1.trans_eq (by rw [mul_assoc, hed1]))
    (by simpa using hint_d0_sw) hle_d0_sw a
  refine ⟨?_, ?_⟩
  · rw [Measure.volume_eq_prod] at hres_int ⊢
    exact hres_int.swap.congr (Filter.Eventually.of_forall fun p ↦ by
      change ‖p.2‖ ^ l₂ * ‖p.1‖ ^ l₁ * ‖K0 (p.1, p.2) - K0 (p.1, p.2 - a)‖ =
        ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K0 (p.1, p.2) - K0 (p.1, p.2 - a)‖
      ring)
  · rw [Measure.volume_eq_prod, ← MeasureTheory.integral_prod_swap
      (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * ‖K0 p - K0 (p.1, p.2 - a)‖)]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)).le.trans hres_le
    dsimp only [K, Function.comp_apply, Prod.swap]; ring

end TranslatedDifferenceEstimates

end FractionalKineticKernel
end
