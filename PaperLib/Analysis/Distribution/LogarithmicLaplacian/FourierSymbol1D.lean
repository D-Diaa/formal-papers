module

public import PaperLib.Analysis.Distribution.LogarithmicLaplacian.Pointwise
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Fourier Symbol of the Truncated Pointwise Logarithmic Laplacian

This module proves that for every real Schwartz function `f : 𝓢(ℝ, ℝ)` and every nonzero frequency
`ξ ≠ 0`, the physics-normalized Fourier transform of the `R`-truncated Chen–Weth pointwise
logarithmic Laplacian converges as `R → ∞` to `2 log |ξ| * ∫ x, exp(-i x ξ) * f(x) dx`.

## Main declarations

* `Distribution.tendsto_fourierPhys_logLaplacianTrunc_real`: exact `R → ∞` Fourier symbol
  evaluation `2 log |ξ|` via Fubini's theorem, `Real.modifiedCosineIntegral`, and
  `Real.cosineIntegral`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Real SchwartzMap Topology

namespace Distribution

private theorem abs_sub_schwartz_real_le (f : 𝓢(ℝ, ℝ)) (x y : ℝ) :
    |f x - f y| ≤ SchwartzMap.seminorm ℝ 0 1 f * |x - y| := by
  have hM : ∀ z : ℝ, ‖fderiv ℝ (f : ℝ → ℝ) z‖ ≤ SchwartzMap.seminorm ℝ 0 1 f := fun z ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    simpa using f.le_seminorm ℝ 0 1 z
  have hdiff : Differentiable ℝ (f : ℝ → ℝ) := (f.smooth ⊤).differentiable (by simp)
  simpa [Real.norm_eq_abs, dist_eq_norm] using
    (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z) (fun z _ ↦ hM z)
      (mem_univ y) (mem_univ x))

private theorem norm_exp_neg_I_mul_real (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (b : ℂ) = ((-(a * b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem integrableOn_schwartz_real_inner_prod (f : 𝓢(ℝ, ℝ)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (f p.1 - f (p.1 - p.2)) / |p.2|)
      (Set.univ ×ˢ Metric.closedBall (0 : ℝ) 1) volume := by
  have h1 : ∀ x z : ℝ, |z| ≤ 1 →
      |f x - f (x - z)| ≤ (3 * (SchwartzMap.seminorm ℝ 0 1 f + SchwartzMap.seminorm ℝ 2 1 f)) /
        (1 + x ^ 2) * |z| := by
    intro x z hz
    have hdiff : Differentiable ℝ (f : ℝ → ℝ) := (f.smooth ⊤).differentiable (by simp)
    have hbd : ∀ w ∈ segment ℝ (x - z) x,
        ‖fderiv ℝ (f : ℝ → ℝ) w‖ ≤
          3 * (SchwartzMap.seminorm ℝ 0 1 f + SchwartzMap.seminorm ℝ 2 1 f) / (1 + x ^ 2) := by
      intro w hw
      have hwx : |w - x| ≤ 1 := by
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        have hsub : a • (x - z) + b • x - x = -(a * z) := by
          simp only [smul_eq_mul]
          have hb_eq : b = 1 - a := by linarith
          rw [hb_eq]; ring
        rw [hsub, abs_neg, abs_mul, abs_of_nonneg ha]
        calc a * |z| ≤ 1 * 1 := mul_le_mul (by linarith) hz (abs_nonneg z) zero_le_one
          _ = 1 := one_mul 1
      have hsq : 1 + x ^ 2 ≤ 3 * (1 + w ^ 2) := by
        have htri : |x| ≤ |w| + 1 := by
          have := abs_sub_abs_le_abs_sub x w
          rw [abs_sub_comm] at this; linarith
        have h2 : x ^ 2 ≤ (|w| + 1) ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) htri 2
        have h3 : (|w| + 1) ^ 2 ≤ 2 * (1 + w ^ 2) := by
          have hsqw : |w| ^ 2 = w ^ 2 := sq_abs w
          nlinarith [sq_nonneg (|w| - 1)]
        have hw_nn : 0 ≤ w ^ 2 := sq_nonneg w
        linarith
      have h0 : ‖fderiv ℝ (f : ℝ → ℝ) w‖ ≤ SchwartzMap.seminorm ℝ 0 1 f := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        simpa using f.le_seminorm ℝ 0 1 w
      have h2 : w ^ 2 * ‖fderiv ℝ (f : ℝ → ℝ) w‖ ≤ SchwartzMap.seminorm ℝ 2 1 f := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        simpa [Real.norm_eq_abs, sq_abs] using f.le_seminorm ℝ 2 1 w
      rw [le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)]
      calc ‖fderiv ℝ (f : ℝ → ℝ) w‖ * (1 + x ^ 2)
          ≤ ‖fderiv ℝ (f : ℝ → ℝ) w‖ * (3 * (1 + w ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
        _ = 3 * (‖fderiv ℝ (f : ℝ → ℝ) w‖ + w ^ 2 * ‖fderiv ℝ (f : ℝ → ℝ) w‖) := by ring
        _ ≤ 3 * (SchwartzMap.seminorm ℝ 0 1 f + SchwartzMap.seminorm ℝ 2 1 f) := by linarith
    have hmvt := (convex_segment (x - z) x).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hdiff w) hbd (left_mem_segment ℝ (x - z) x) (right_mem_segment ℝ (x - z) x)
    simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt
  let C : ℝ := 3 * (SchwartzMap.seminorm ℝ 0 1 f + SchwartzMap.seminorm ℝ 2 1 f)
  have hC_nn : 0 ≤ C := by positivity
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ C / (1 + p.1 ^ 2))
      (Set.univ ×ˢ Metric.closedBall (0 : ℝ) 1) volume := by
    have hinv : Integrable (fun x : ℝ ↦ C / (1 + x ^ 2)) (volume.restrict (Set.univ : Set ℝ)) := by
      have hi : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) volume := by
        simpa [add_comm] using integrable_inv_one_add_sq
      simpa [div_eq_mul_inv] using (hi.const_mul C).integrableOn (s := Set.univ)
    have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ))
        (volume.restrict (Metric.closedBall (0 : ℝ) 1)) :=
      integrableOn_const (μ := volume) (s := Metric.closedBall (0 : ℝ) 1) (C := (1 : ℝ))
        measure_closedBall_lt_top.ne
    have hprod := hinv.mul_prod hconst
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hprod
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (f p.1 - f (p.1 - p.2)) / |p.2|)
      (volume.restrict (Set.univ ×ˢ Metric.closedBall (0 : ℝ) 1)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ f p.1 - f (p.1 - p.2)) :=
      (f.continuous.measurable.comp measurable_fst).sub
        (f.continuous.measurable.comp (measurable_fst.sub measurable_snd))
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ |p.2|) := continuous_abs.measurable.comp measurable_snd
    exact (hm1.div hm2).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_closedBall)] with p hp
  have hz : |p.2| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hp.2
  rw [Real.norm_eq_abs, abs_div, abs_abs]
  rcases eq_or_lt_of_le (abs_nonneg p.2) with h0 | hpos
  · have hp2 : p.2 = 0 := abs_eq_zero.mp h0.symm
    rw [hp2, sub_zero, sub_self, abs_zero, zero_div]
    exact div_nonneg hC_nn (by positivity)
  · rw [div_le_iff₀ hpos]
    exact h1 p.1 p.2 hz

private theorem integrableOn_schwartz_real_outer_prod (f : 𝓢(ℝ, ℝ)) (R : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f (p.1 - p.2) / |p.2|)
      (Set.univ ×ˢ {z : ℝ | 1 < |z| ∧ |z| ≤ R}) volume := by
  let S : Set ℝ := {z : ℝ | 1 < |z| ∧ |z| ≤ R}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have hS_fin : volume S ≠ ⊤ := by
    have hsub : S ⊆ Metric.closedBall (0 : ℝ) R := fun z hz ↦ by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hz.2
    exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f (p.1 - p.2) / |p.2|)
      (volume.restrict (Set.univ ×ˢ S)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ f (p.1 - p.2)) :=
      f.continuous.measurable.comp (measurable_fst.sub measurable_snd)
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ |p.2|) := continuous_abs.measurable.comp measurable_snd
    exact (hm1.div hm2).aestronglyMeasurable
  have hnorm_int : IntegrableOn (fun p : ℝ × ℝ ↦ |f (p.1 - p.2)|) (Set.univ ×ˢ S) volume := by
    let φ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun p ↦ (p.1 - p.2, p.2)
        invFun := fun q ↦ (q.1 + q.2, q.2)
        left_inv := fun ⟨x, z⟩ ↦ by simp
        right_inv := fun ⟨u, z⟩ ↦ by simp
        measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
        measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
    have hmp : MeasurePreserving φ volume volume := by
      have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
        Measure.measurePreserving_swap
      have hadd : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
        measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
      have hinv_mp : MeasurePreserving (φ.symm : ℝ × ℝ → ℝ × ℝ) volume volume := by
        have hcomp := (hswap.comp hadd).comp hswap
        have heq : ((Prod.swap : ℝ × ℝ → ℝ × ℝ) ∘
            (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))) ∘ Prod.swap =
            (φ.symm : ℝ × ℝ → ℝ × ℝ) := by
          ext ⟨u, z⟩ <;> simp [φ, add_comm]
        rw [heq, ← Measure.volume_eq_prod] at hcomp
        exact hcomp
      exact ⟨φ.measurable, by
        have hmap : Measure.map (φ.symm : ℝ × ℝ → ℝ × ℝ) volume = volume := hinv_mp.map_eq
        calc Measure.map (φ : ℝ × ℝ → ℝ × ℝ) volume
            = Measure.map φ (Measure.map φ.symm volume) := by rw [hmap]
          _ = Measure.map (φ ∘ φ.symm) volume :=
              Measure.map_map φ.measurable φ.symm.measurable
          _ = volume := by simp [Function.comp_def]⟩
    have hpre : φ ⁻¹' (Set.univ ×ˢ S) = Set.univ ×ˢ S := by ext ⟨x, z⟩; simp [φ]
    have hbase : IntegrableOn (fun q : ℝ × ℝ ↦ |f q.1|) (Set.univ ×ˢ S) volume := by
      have hf1 : Integrable (fun x : ℝ ↦ |f x|) (volume.restrict (Set.univ : Set ℝ)) :=
        f.integrable.abs.integrableOn (s := Set.univ)
      have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict S) :=
        integrableOn_const (μ := volume) (s := S) (C := (1 : ℝ)) hS_fin
      have hprod := hf1.mul_prod hconst
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa only [mul_one] using hprod
    have hcomp := (hmp.integrableOn_comp_preimage φ.measurableEmbedding).mpr hbase
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun p _ ↦ rfl) (MeasurableSet.univ.prod hS_meas)
  refine hnorm_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hS_meas)] with p hp
  rw [Real.norm_eq_abs, abs_div, abs_abs]
  exact div_le_self (abs_nonneg _) hp.2.1.le

private theorem integral_exp_sub_mul_f (f : 𝓢(ℝ, ℝ)) (ξ z : ℝ) :
    (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f (x - z) : ℂ)) =
      Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
        ∫ u : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (ξ : ℂ)) * (f u : ℂ) := by
  have h1 : (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f (x - z) : ℂ)) =
      ∫ u : ℝ, Complex.exp (-Complex.I * ((u + z : ℝ) : ℂ) * (ξ : ℂ)) * (f u : ℂ) := by
    have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ ↦ Complex.exp (-Complex.I * ((u + z : ℝ) : ℂ) * (ξ : ℂ)) * (f u : ℂ)) z
    simpa [sub_add_cancel] using hshift
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  push_cast
  rw [show -Complex.I * ((u : ℂ) + (z : ℂ)) * (ξ : ℂ) =
      (-Complex.I * (z : ℂ) * (ξ : ℂ)) + (-Complex.I * (u : ℂ) * (ξ : ℂ)) by ring,
    Complex.exp_add]
  ring

private theorem exp_neg_I_mul_real (a : ℝ) :
    Complex.exp (-Complex.I * (a : ℂ)) = (Real.cos a : ℂ) - Complex.I * (Real.sin a : ℂ) := by
  rw [show -Complex.I * (a : ℂ) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private theorem exp_pos_I_mul_real (a : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) = (Real.cos a : ℂ) + Complex.I * (Real.sin a : ℂ) := by
  rw [show Complex.I * (a : ℂ) = (a : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private theorem integral_Icc_neg_one_one_one_sub_exp_div (ξ : ℝ) :
    (∫ z in Metric.closedBall (0 : ℝ) 1,
        (1 - Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ)) =
      ((2 * Real.modifiedCosineIntegral |ξ| : ℝ) : ℂ) := by
  have hball : Metric.closedBall (0 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
    ext z; simp [Metric.mem_closedBall, abs_le]
  rw [hball, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hcont_pos : Continuous fun z : ℝ ↦
      (((1 - Real.cos (z * ξ)) / z : ℝ) : ℂ) + Complex.I * ((ξ * Real.sinc (ξ * z) : ℝ) : ℂ) := by
    have hc1 : Continuous fun z : ℝ ↦ (1 - Real.cos (z * ξ)) / z := by
      have hs : Continuous fun z : ℝ ↦
          ((ξ ^ 2 / 2) * z) * (Real.sinc (z * ξ / 2)) ^ 2 := by fun_prop
      have h0eq : ∀ z : ℝ, (1 - Real.cos (z * ξ)) / z =
          ((ξ ^ 2 / 2) * z) * (Real.sinc (z * ξ / 2)) ^ 2 := fun z ↦ by
        by_cases hz : z = 0
        · subst hz; simp
        · by_cases hξ : ξ = 0
          · subst hξ; simp
          · have hhalf : z * ξ / 2 ≠ 0 := div_ne_zero (mul_ne_zero hz hξ) two_ne_zero
            have hcos : 1 - Real.cos (z * ξ) = 2 * Real.sin (z * ξ / 2) ^ 2 := by
              have h2 := Real.cos_two_mul (z * ξ / 2)
              have hsq := Real.sin_sq_add_cos_sq (z * ξ / 2)
              rw [show 2 * (z * ξ / 2) = z * ξ by ring] at h2
              nlinarith
            rw [hcos, Real.sinc_of_ne_zero hhalf]
            field_simp [hz, hξ]
      exact hs.congr (fun z ↦ (h0eq z).symm)
    have hc2 : Continuous fun z : ℝ ↦ ξ * Real.sinc (ξ * z) :=
      continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
    exact (Complex.continuous_ofReal.comp hc1).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hc2))
  have hsinc_eq : ∀ z : ℝ, z ≠ 0 → ξ * Real.sinc (ξ * z) = Real.sin (z * ξ) / z := fun z hz ↦ by
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hξ hz), mul_comm ξ z]
      field_simp [hξ, hz]
  have hint_pos : IntervalIntegrable
      (fun z : ℝ ↦ (1 - Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ))
      volume 0 1 := by
    refine (hcont_pos.intervalIntegrable 0 1).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hmem
    have hz_pos : 0 < z := (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hmem).1
    rw [abs_of_pos hz_pos, hsinc_eq z hz_pos.ne',
      show -Complex.I * (z : ℂ) * (ξ : ℂ) = -Complex.I * ((z * ξ : ℝ) : ℂ) by push_cast; ring,
      exp_neg_I_mul_real]
    push_cast; ring
  have hint_neg : IntervalIntegrable
      (fun z : ℝ ↦ (1 - Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ))
      volume (-1) 0 := by
    have hcont_neg : Continuous fun z : ℝ ↦
        -((((1 - Real.cos (z * ξ)) / z : ℝ) : ℂ) +
          Complex.I * ((ξ * Real.sinc (ξ * z) : ℝ) : ℂ)) := hcont_pos.neg
    refine (hcont_neg.intervalIntegrable (-1) 0).congr_ae ?_
    have h0 : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem measurableSet_uIoc] with z hz hmem
    have hz_neg : z < 0 :=
      lt_of_le_of_ne ((Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0) ▸ hmem).2) hz
    rw [abs_of_neg hz_neg, hsinc_eq z hz,
      show -Complex.I * (z : ℂ) * (ξ : ℂ) = -Complex.I * ((z * ξ : ℝ) : ℂ) by push_cast; ring,
      exp_neg_I_mul_real]
    push_cast; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have hfold : (∫ z in (-1 : ℝ)..0,
      (1 - Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ)) =
      ∫ z in (0 : ℝ)..1,
        (1 - Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun z : ℝ ↦ (1 - Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ))
      (a := (0 : ℝ)) (b := 1)
    simpa only [neg_zero, abs_neg, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using h.symm
  have hint_fold : IntervalIntegrable
      (fun z : ℝ ↦ (1 - Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ))
      volume 0 1 := by
    have h := (IntervalIntegrable.iff_comp_neg
      (f := fun z : ℝ ↦ (1 - Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ))
      (a := (-1 : ℝ)) (b := 0)).mp hint_neg
    simpa only [neg_zero, neg_neg, abs_neg, Complex.ofReal_neg, mul_neg, neg_mul] using h.symm
  rw [hfold, ← intervalIntegral.integral_add hint_fold hint_pos]
  have hsum : ∀ z ∈ Set.uIoc (0 : ℝ) 1,
      (1 - Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ) +
        (1 - Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ) =
        (((2 : ℝ) * ((1 - Real.cos (|ξ| * z)) / z) : ℝ) : ℂ) := by
    intro z hz
    have hz_pos : 0 < z := (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hz).1
    rw [abs_of_pos hz_pos]
    have hc : Real.cos (|ξ| * z) = Real.cos (z * ξ) := by
      rcases le_or_gt 0 ξ with h | h
      · rw [abs_of_nonneg h, mul_comm]
      · rw [abs_of_neg h, neg_mul, Real.cos_neg, mul_comm]
    rw [hc,
      show Complex.I * (z : ℂ) * (ξ : ℂ) = Complex.I * ((z * ξ : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * (z : ℂ) * (ξ : ℂ) = -Complex.I * ((z * ξ : ℝ) : ℂ) by push_cast; ring,
      exp_pos_I_mul_real, exp_neg_I_mul_real]
    push_cast; ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun z hz ↦ hsum z hz),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    Real.modifiedCosineIntegral_eq_integral_unit]

private theorem integral_outer_shell_exp_div {ξ R : ℝ} (hR : 1 ≤ R) :
    (∫ z in {z : ℝ | 1 < |z| ∧ |z| ≤ R},
        Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ)) =
      ((2 * ∫ r in (1 : ℝ)..R, Real.cos (|ξ| * r) / r : ℝ) : ℂ) := by
  let S : Set ℝ := {z : ℝ | 1 < |z| ∧ |z| ≤ R}
  let Sp : Set ℝ := Set.Ioc 1 R
  let Sm : Set ℝ := Set.Ico (-R) (-1)
  have hS_eq : S = Sm ∪ Sp := by
    ext z
    simp only [S, Sm, Sp, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exfalso; linarith [h.2]
        · exact h
    · rw [abs_of_neg hz]
      constructor
      · intro h; exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩
      · rintro (h | h)
        · exact ⟨by linarith [h.2], by linarith [h.1]⟩
        · exfalso; linarith [h.1]
  have hdisj : Disjoint Sm Sp := Set.disjoint_left.mpr fun z h1 h2 ↦ by
    have : z < -1 := h1.2; have : 1 < z := h2.1; linarith
  have hcont_p : ContinuousOn
      (fun z : ℝ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ))
      (Set.Icc 1 R) := by
    refine ContinuousOn.div (by fun_prop)
      (Complex.continuous_ofReal.comp continuous_abs).continuousOn fun z hz ↦ ?_
    exact_mod_cast (abs_pos.mpr (lt_of_lt_of_le zero_lt_one hz.1).ne').ne'
  have hcont_m : ContinuousOn
      (fun z : ℝ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ))
      (Set.Icc (-R) (-1)) := by
    refine ContinuousOn.div (by fun_prop)
      (Complex.continuous_ofReal.comp continuous_abs).continuousOn fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by linarith [hz.2]
    exact_mod_cast (abs_pos.mpr hz0).ne'
  have hint_p : IntegrableOn
      (fun z : ℝ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ)) Sp volume :=
    (hcont_p.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_m : IntegrableOn
      (fun z : ℝ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ)) Sm volume :=
    (hcont_m.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  change (∫ z in S, Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ)) = _
  rw [hS_eq, setIntegral_union hdisj measurableSet_Ioc hint_m hint_p]
  have hp_eq : (∫ z in Sp, Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ)) =
      ∫ r in (1 : ℝ)..R, Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ)) / (r : ℂ) := by
    rw [intervalIntegral.integral_of_le hR]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [abs_of_pos (lt_trans zero_lt_one hr.1)]
  have hm_eq : (∫ z in Sm, Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ)) =
      ∫ r in (1 : ℝ)..R, Complex.exp (Complex.I * (r : ℂ) * (ξ : ℂ)) / (r : ℂ) := by
    have h1 : (∫ z in Sm, Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ)) =
        ∫ z in (-R)..(-1), Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ) := by
      rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
    rw [h1, ← intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := R)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Set.uIcc_of_le hR ▸ hr).1
    rw [abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one hr1)]
    push_cast; ring_nf
  rw [hp_eq, hm_eq, ← intervalIntegral.integral_add]
  · have hsum : ∀ r ∈ Set.uIcc (1 : ℝ) R,
        Complex.exp (Complex.I * (r : ℂ) * (ξ : ℂ)) / (r : ℂ) +
          Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ)) / (r : ℂ) =
          (((2 : ℝ) * (Real.cos (|ξ| * r) / r) : ℝ) : ℂ) := by
      intro r _
      have hc : Real.cos (|ξ| * r) = Real.cos (r * ξ) := by
        rcases le_or_gt 0 ξ with h | h
        · rw [abs_of_nonneg h, mul_comm]
        · rw [abs_of_neg h, neg_mul, Real.cos_neg, mul_comm]
      rw [hc,
        show Complex.I * (r : ℂ) * (ξ : ℂ) = Complex.I * ((r * ξ : ℝ) : ℂ) by push_cast; ring,
        show -Complex.I * (r : ℂ) * (ξ : ℂ) = -Complex.I * ((r * ξ : ℝ) : ℂ) by push_cast; ring,
        exp_pos_I_mul_real, exp_neg_I_mul_real]
      push_cast; ring
    rw [intervalIntegral.integral_congr hsum, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul]
  · exact (ContinuousOn.div (by fun_prop) Complex.continuous_ofReal.continuousOn fun r hr ↦ by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hR ▸ hr).1).ne').intervalIntegrable
  · exact (ContinuousOn.div (by fun_prop) Complex.continuous_ofReal.continuousOn fun r hr ↦ by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (Set.uIcc_of_le hR ▸ hr).1).ne').intervalIntegrable

/-- **One-dimensional Fourier symbol of the truncated pointwise logarithmic Laplacian**:
for every real Schwartz function `f : 𝓢(ℝ, ℝ)` and every `ξ ≠ 0`, as `R → ∞` the physics-normalized
Fourier transform of the `R`-truncated operator converges to
`2 log |ξ| * ∫ x, exp(-i x ξ) * f(x) dx`. -/
theorem tendsto_fourierPhys_logLaplacianTrunc_real (f : 𝓢(ℝ, ℝ)) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto
      (fun R : ℝ ↦
        ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (((∫ z in Metric.closedBall (0 : ℝ) 1, (f x - f (x - z)) / |z|) -
            (∫ z in {z : ℝ | 1 < |z| ∧ |z| ≤ R}, f (x - z) / |z|) +
            (-2 * Real.eulerMascheroniConstant) * f x : ℝ) : ℂ))
      atTop
      (𝓝 (((2 * Real.log |ξ| : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ))) := by
  have hdim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  let I_in : ℝ → ℝ := fun x ↦ ∫ z in Metric.closedBall (0 : ℝ) 1, (f x - f (x - z)) / |z|
  let I_outR : ℝ → ℝ → ℝ := fun R x ↦ ∫ z in {z : ℝ | 1 < |z| ∧ |z| ≤ R}, f (x - z) / |z|
  have hint_in_slice : ∀ x : ℝ,
      IntegrableOn (fun z : ℝ ↦ (f x - f (x - z)) / |z|) (Metric.closedBall (0 : ℝ) 1) volume := by
    intro x
    have hin := integrableOn_logLaplacian_inner_of_lip f.continuous (apply_nonneg _ _)
      (abs_sub_schwartz_real_le f) x
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft x).toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume := Measure.measurePreserving_sub_left volume x
    have hpre : e ⁻¹' Metric.closedBall x 1 = Metric.closedBall (0 : ℝ) 1 := by
      ext w; simp [e, Metric.mem_closedBall, dist_eq_norm]
    have hin' := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hin
    rw [hpre] at hin'
    refine hin'.congr_fun (fun w _ ↦ ?_) measurableSet_closedBall
    have he : e w = x - w := rfl
    rw [Function.comp_apply, he, sub_sub_cancel, hdim, pow_one, Real.norm_eq_abs]
  have hint_in_prod : Integrable
      (fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ)) *
          (((f p.1 - f (p.1 - p.2)) / |p.2| : ℝ) : ℂ))
      (volume.prod (volume.restrict (Metric.closedBall (0 : ℝ) 1))) := by
    have hreal := integrableOn_schwartz_real_inner_prod f
    have hbase : IntegrableOn
        (fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ)) *
            (((f p.1 - f (p.1 - p.2)) / |p.2| : ℝ) : ℂ))
        (Set.univ ×ˢ Metric.closedBall (0 : ℝ) 1) volume := by
      refine hreal.norm.mono' ?_ ?_
      · have hm1 : Measurable (fun p : ℝ × ℝ ↦
            Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ))) := by fun_prop
        have hm2 : Measurable (fun p : ℝ × ℝ ↦
            (((f p.1 - f (p.1 - p.2)) / |p.2| : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (((f.continuous.measurable.comp measurable_fst).sub
              (f.continuous.measurable.comp (measurable_fst.sub measurable_snd))).div
              (continuous_abs.measurable.comp measurable_snd))
        exact (hm1.mul hm2).aestronglyMeasurable
      · filter_upwards with p
        rw [norm_mul, Complex.norm_real, norm_exp_neg_I_mul_real, one_mul]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at hbase
    exact hbase
  have hofReal_in : ∀ x : ℝ,
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_in x : ℂ) =
        ∫ z in Metric.closedBall (0 : ℝ) 1,
          Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (((f x - f (x - z)) / |z| : ℝ) : ℂ) := by
    intro x
    have hcomm : ((∫ z in Metric.closedBall (0 : ℝ) 1, (f x - f (x - z)) / |z| : ℝ) : ℂ) =
        ∫ z in Metric.closedBall (0 : ℝ) 1, (((f x - f (x - z)) / |z| : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm (hint_in_slice x)).symm
    dsimp only [I_in]
    rw [hcomm, ← integral_const_mul]
  have hint_in_x : Integrable
      (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_in x : ℂ)) volume :=
    hint_in_prod.integral_prod_left.congr (.of_forall fun x ↦ (hofReal_in x).symm)
  have hint_f : Integrable
      (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ)) volume := by
    refine f.integrable.norm.mono' ?_ (.of_forall fun x ↦ ?_)
    · have hm1 : Measurable (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) := by
        fun_prop
      exact (hm1.mul
        (Complex.continuous_ofReal.measurable.comp f.continuous.measurable)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, norm_exp_neg_I_mul_real, one_mul]
  have hFubini_in :
      (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_in x : ℂ)) =
        ((2 * Real.modifiedCosineIntegral |ξ| : ℝ) : ℂ) *
          ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ) := by
    have h1 : (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_in x : ℂ)) =
        ∫ x : ℝ, ∫ z in Metric.closedBall (0 : ℝ) 1,
          Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
            (((f x - f (x - z)) / |z| : ℝ) : ℂ) :=
      integral_congr_ae (.of_forall hofReal_in)
    rw [h1, MeasureTheory.integral_integral_swap hint_in_prod]
    have hinner_z : ∀ z : ℝ,
        (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
            (((f x - f (x - z)) / |z| : ℝ) : ℂ)) =
          ((1 - Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))) / ((|z| : ℝ) : ℂ)) *
            ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ) := by
      intro z
      have hint_fxz : Integrable
          (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f (x - z) : ℂ)) volume := by
        have hshift : Integrable (fun x : ℝ ↦ ‖f (x - z)‖) volume :=
          f.integrable.norm.comp_sub_right z
        refine hshift.mono' ?_ (.of_forall fun x ↦ ?_)
        · have hm1 : Measurable (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) := by
            fun_prop
          have hm2 : Measurable (fun x : ℝ ↦ (f (x - z) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp
              (f.continuous.measurable.comp (measurable_id.sub measurable_const))
          exact (hm1.mul hm2).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_real, norm_exp_neg_I_mul_real, one_mul]
      have hsplit : (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
            (((f x - f (x - z)) / |z| : ℝ) : ℂ)) =
          fun x : ℝ ↦ (((|z| : ℝ) : ℂ)⁻¹) *
            (Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ) -
              Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f (x - z) : ℂ)) := by
        ext x; push_cast; ring
      rw [hsplit, integral_const_mul, integral_sub hint_f hint_fxz, integral_exp_sub_mul_f]
      ring
    simp_rw [hinner_z]
    rw [integral_mul_const, integral_Icc_neg_one_one_one_sub_exp_div]
  have hev_eq : ∀ᶠ R : ℝ in atTop,
      (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
          ((I_in x - I_outR R x + (-2 * Real.eulerMascheroniConstant) * f x : ℝ) : ℂ)) =
        (((2 * Real.modifiedCosineIntegral |ξ| -
            2 * (∫ r in (1 : ℝ)..R, Real.cos (|ξ| * r) / r) -
            2 * Real.eulerMascheroniConstant : ℝ) : ℂ)) *
          ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    let S : Set ℝ := {z : ℝ | 1 < |z| ∧ |z| ≤ R}
    have hS_meas : MeasurableSet S :=
      (isOpen_lt continuous_const continuous_abs).measurableSet.inter
        (isClosed_le continuous_abs continuous_const).measurableSet
    have hreal := integrableOn_schwartz_real_outer_prod f R
    have hprod_int : Integrable
        (fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ)) * ((f (p.1 - p.2) / |p.2| : ℝ) : ℂ))
        (volume.prod (volume.restrict S)) := by
      have hbase : IntegrableOn
          (fun p : ℝ × ℝ ↦
            Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ)) * ((f (p.1 - p.2) / |p.2| : ℝ) : ℂ))
          (Set.univ ×ˢ S) volume := by
        refine hreal.norm.mono' ?_ (.of_forall fun p ↦ ?_)
        · have hm1 : Measurable (fun p : ℝ × ℝ ↦
              Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ))) := by fun_prop
          have hm2 : Measurable (fun p : ℝ × ℝ ↦ ((f (p.1 - p.2) / |p.2| : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp
              ((f.continuous.measurable.comp (measurable_fst.sub measurable_snd)).div
                (continuous_abs.measurable.comp measurable_snd))
          exact (hm1.mul hm2).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_real, norm_exp_neg_I_mul_real, one_mul]
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_univ] at hbase
      exact hbase
    have hint_out_slice : ∀ x : ℝ, IntegrableOn (fun z : ℝ ↦ f (x - z) / |z|) S volume := by
      intro x
      have hout := integrableOn_logLaplacian_outer_of_integrable f.integrable x
      let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft x).toMeasurableEquiv
      have hmp : MeasurePreserving e volume volume := Measure.measurePreserving_sub_left volume x
      have hpre : e ⁻¹' (Metric.closedBall x 1)ᶜ = (Metric.closedBall (0 : ℝ) 1)ᶜ := by
        ext w; simp [e, Metric.mem_closedBall, dist_eq_norm]
      have hout' := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hout
      rw [hpre] at hout'
      have hsub : S ⊆ (Metric.closedBall (0 : ℝ) 1)ᶜ := fun z hz ↦ by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hz.1
      refine (hout'.mono_set hsub).congr_fun (fun w _ ↦ ?_) hS_meas
      have he : e w = x - w := rfl
      rw [Function.comp_apply, he, sub_sub_cancel, hdim, pow_one, Real.norm_eq_abs]
    have hofReal_out : ∀ x : ℝ,
        Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_outR R x : ℂ) =
          ∫ z in S,
            Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * ((f (x - z) / |z| : ℝ) : ℂ) := by
      intro x
      have hcomm : ((∫ z in S, f (x - z) / |z| : ℝ) : ℂ) =
          ∫ z in S, ((f (x - z) / |z| : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm (hint_out_slice x)).symm
      dsimp only [I_outR]
      change Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((∫ z in S, f (x - z) / |z| : ℝ) : ℂ) = _
      rw [hcomm, ← integral_const_mul]
    have hint_outR_x : Integrable
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_outR R x : ℂ)) volume :=
      hprod_int.integral_prod_left.congr (.of_forall fun x ↦ (hofReal_out x).symm)
    have hFubini_outR :
        (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_outR R x : ℂ)) =
          ((2 * ∫ r in (1 : ℝ)..R, Real.cos (|ξ| * r) / r : ℝ) : ℂ) *
            ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ) := by
      have h1 : (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_outR R x : ℂ)) =
          ∫ x : ℝ, ∫ z in S,
            Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * ((f (x - z) / |z| : ℝ) : ℂ) :=
        integral_congr_ae (.of_forall hofReal_out)
      rw [h1, MeasureTheory.integral_integral_swap hprod_int]
      have hinner_z : ∀ z : ℝ,
          (∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
              ((f (x - z) / |z| : ℝ) : ℂ)) =
            (Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) / ((|z| : ℝ) : ℂ)) *
              ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ) := fun z ↦ by
        have hsplit : (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
              ((f (x - z) / |z| : ℝ) : ℂ)) =
            fun x : ℝ ↦ (((|z| : ℝ) : ℂ)⁻¹) *
              (Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f (x - z) : ℂ)) := by
          ext x; push_cast; ring
        rw [hsplit, integral_const_mul, integral_exp_sub_mul_f]
        ring
      simp_rw [hinner_z]
      rw [integral_mul_const, integral_outer_shell_exp_div hR]
    have hsplit : (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((I_in x - I_outR R x + (-2 * Real.eulerMascheroniConstant) * f x : ℝ) : ℂ)) =
      fun x : ℝ ↦ (Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_in x : ℂ) -
        Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_outR R x : ℂ)) +
        ((-2 * Real.eulerMascheroniConstant : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ)) := by
      ext x; push_cast; ring
    have hsub_int : Integrable
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_in x : ℂ) -
          Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (I_outR R x : ℂ)) volume :=
      hint_in_x.sub hint_outR_x
    have hmul_int : Integrable
        (fun x : ℝ ↦ ((-2 * Real.eulerMascheroniConstant : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ))) volume :=
      hint_f.const_mul _
    rw [hsplit, integral_add hsub_int hmul_int,
      integral_sub hint_in_x hint_outR_x, integral_const_mul, hFubini_in, hFubini_outR]
    push_cast; ring
  have hcos_lim : Tendsto (fun R : ℝ ↦ ∫ r in (1 : ℝ)..R, Real.cos (|ξ| * r) / r) atTop
      (𝓝 (-Real.cosineIntegral |ξ|)) := by
    have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
    have hbase := Real.tendsto_neg_integral_cos_div_eq_cosineIntegral hξ_pos
    have hneg := hbase.neg.comp (tendsto_id.const_mul_atTop hξ_pos)
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
    dsimp only [Function.comp_apply, id_eq]
    rw [neg_neg]
    have hsub := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u / u) hξ_pos.ne'
      (a := (1 : ℝ)) (b := R)
    rw [mul_one] at hsub
    have hpt : (fun x : ℝ ↦ Real.cos (|ξ| * x) / (|ξ| * x)) =
        fun x : ℝ ↦ |ξ|⁻¹ * (Real.cos (|ξ| * x) / x) := by ext x; field_simp [hξ_pos.ne']
    rw [hpt, intervalIntegral.integral_const_mul, smul_eq_mul] at hsub
    exact (mul_left_cancel₀ (inv_ne_zero hξ_pos.ne') hsub).symm
  have hreal_lim : Tendsto
      (fun R : ℝ ↦ 2 * Real.modifiedCosineIntegral |ξ| -
        2 * (∫ r in (1 : ℝ)..R, Real.cos (|ξ| * r) / r) -
        2 * Real.eulerMascheroniConstant)
      atTop (𝓝 (2 * Real.log |ξ|)) := by
    have hlim := ((tendsto_const_nhds (x := 2 * Real.modifiedCosineIntegral |ξ|)).sub
      (hcos_lim.const_mul 2)).sub (tendsto_const_nhds (x := 2 * Real.eulerMascheroniConstant))
    have hci : Real.cosineIntegral |ξ| =
        Real.eulerMascheroniConstant + Real.log |ξ| - Real.modifiedCosineIntegral |ξ| :=
      Real.cosineIntegral_of_pos (abs_pos.mpr hξ)
    have hval : 2 * Real.modifiedCosineIntegral |ξ| - 2 * (-Real.cosineIntegral |ξ|) -
        2 * Real.eulerMascheroniConstant = 2 * Real.log |ξ| := by
      rw [hci]; ring
    rw [hval] at hlim
    exact hlim
  have hc_lim : Tendsto
      (fun R : ℝ ↦
        (((2 * Real.modifiedCosineIntegral |ξ| -
            2 * (∫ r in (1 : ℝ)..R, Real.cos (|ξ| * r) / r) -
            2 * Real.eulerMascheroniConstant : ℝ) : ℂ)) *
          ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ))
      atTop
      (𝓝 (((2 * Real.log |ξ| : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (f x : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim).mul_const _
  exact hc_lim.congr' (hev_eq.mono fun R hR ↦ hR.symm)

end Distribution

end
