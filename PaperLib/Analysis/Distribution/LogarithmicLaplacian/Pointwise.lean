module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise and Distributional Logarithmic Laplacian on `L_0^1`

This module develops the Chen–Weth pointwise logarithmic Laplacian `log(-Δ)` on real and complex
functions, establishes its absolute integrability, continuity, and `O((1 + ‖x‖)^{-d})` tail decay
on compactly supported smooth test functions `𝓓(E, ℝ)`, introduces the weighted tail space
`MemLogTail u` (`L_0^1(E)`) and the distributional adjoint
`Distribution.logLaplacianOfLogTail u : 𝓓'(E, ℂ)`, and provides standard Lean axioms positive and
negative
witnesses.

## Main declarations

* `Distribution.logLaplacianGamma`, `Distribution.logLaplacianRho`: Chen–Weth normalization
  constants `γ_d = 2 / |S^{d-1}| = Γ(d / 2) / π^{d / 2}` and
  `ρ_d = 2 log 2 + ψ(d / 2) - γ_E`, with explicit evaluations at `d = 1, 2`.
* `Distribution.logLaplacianPointwise`, `Distribution.logLaplacianPointwiseC`: pointwise
  logarithmic Laplacian `(log(-Δ) f)(x)`.
* `Distribution.integrableOn_logLaplacian_inner_testFunction`,
  `Distribution.integrableOn_logLaplacian_outer_testFunction`,
  `Distribution.continuous_logLaplacianPointwise_testFunction`,
  `Distribution.exists_abs_logLaplacianPointwise_testFunction_le`,
  `Distribution.exists_seminorm_bound_logLaplacianPointwise`: integrability, continuity, and
  seminorm-controlled `O((1 + ‖x‖)^{-d})` decay on `𝓓(E, ℝ)`.
* `Distribution.MemLogTail`: weighted tail space `L_0^1(E)` of measurable functions `u : E → ℂ`
  with `∫ x, ‖u x‖ / (1 + ‖x‖) ^ d < ∞`, local integrability, exterior decay sufficiency, and
  sharpness witness `not_memLogTail_const_one`.
* `Distribution.logLaplacianOfLogTail`: distributional logarithmic Laplacian
  `log(-Δ) u ∈ 𝓓'(E, ℂ)` for `u ∈ L_0^1(E)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions NNReal Real RealInnerProductSpace Topology

namespace Distribution

/-! ### 1. Chen–Weth normalization constants `γ_d` and `ρ_d` -/

section Constants

/-- Chen–Weth singular kernel constant `γ_d = 2 / |S^{d-1}|` for `d ≥ 1` (with `γ_0 = 1`). -/
@[expose] def logLaplacianGamma (d : ℕ) : ℝ :=
  if 1 ≤ d then 2 / TauCeti.roundSphereVolume (d - 1) else 1

/-- Definitional unfolding of `Distribution.logLaplacianGamma`. -/
theorem logLaplacianGamma_def (d : ℕ) :
    logLaplacianGamma d = if 1 ≤ d then 2 / TauCeti.roundSphereVolume (d - 1) else 1 := rfl

/-- Explicit Gamma-function formula `γ_d = Γ(d / 2) / π ^ (d / 2)` for `d ≥ 1`. -/
theorem logLaplacianGamma_eq_Gamma_div {d : ℕ} (hd : 1 ≤ d) :
    logLaplacianGamma d = Real.Gamma ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2) := by
  rw [logLaplacianGamma_def, ite_eq_left hd, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]; ring
  rw [hd_cast]
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hgam : Real.Gamma ((d : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2)).ne'
  field_simp [hpi, hgam]

/-- Strict positivity of `logLaplacianGamma d` for every `d : ℕ`. -/
theorem logLaplacianGamma_pos (d : ℕ) : 0 < logLaplacianGamma d := by
  rw [logLaplacianGamma_def]
  split_ifs with hd
  · exact div_pos two_pos (TauCeti.roundSphereVolume_pos (d - 1))
  · exact one_pos

@[simp, grind =]
theorem logLaplacianGamma_one : logLaplacianGamma 1 = 1 := by
  rw [logLaplacianGamma_eq_Gamma_div le_rfl]
  simp only [Nat.cast_one, Real.Gamma_one_half_eq]
  rw [← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']

@[simp, grind =]
theorem logLaplacianGamma_two : logLaplacianGamma 2 = Real.pi⁻¹ := by
  rw [logLaplacianGamma_eq_Gamma_div (by omega)]
  norm_num [Real.Gamma_one, one_div]

/-- Chen–Weth zero-order constant `ρ_d = 2 log 2 + Re(ψ(d / 2)) - γ_E`. -/
@[expose] def logLaplacianRho (d : ℕ) : ℝ :=
  2 * Real.log 2 + (Complex.digamma ((d : ℂ) / 2)).re - Real.eulerMascheroniConstant

/-- Definitional unfolding of `Distribution.logLaplacianRho`. -/
theorem logLaplacianRho_def (d : ℕ) :
    logLaplacianRho d =
      2 * Real.log 2 + (Complex.digamma ((d : ℂ) / 2)).re - Real.eulerMascheroniConstant := rfl

@[simp, grind =]
theorem logLaplacianRho_one : logLaplacianRho 1 = -2 * Real.eulerMascheroniConstant := by
  rw [logLaplacianRho_def]
  simp only [Nat.cast_one, Complex.digamma_one_half]
  have hlog : (Complex.log (2 : ℂ)).re = Real.log 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_re]
  simp [hlog]
  ring

@[simp, grind =]
theorem logLaplacianRho_two :
    logLaplacianRho 2 = 2 * Real.log 2 - 2 * Real.eulerMascheroniConstant := by
  rw [logLaplacianRho_def]
  have h2 : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  rw [h2, Complex.digamma_one]
  simp
  ring

end Constants

/-! ### 2. Pointwise logarithmic Laplacian on real and complex functions -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise Chen–Weth logarithmic Laplacian on real-valued functions `f : E → ℝ`:
`(log(-Δ) f)(x) = γ_d ∫_{‖x - y‖ ≤ 1} (f x - f y) / ‖x - y‖ ^ d dy
  - γ_d ∫_{‖x - y‖ > 1} f y / ‖x - y‖ ^ d dy + ρ_d f x`. -/
@[expose] def logLaplacianPointwise (f : E → ℝ) (x : E) : ℝ :=
  logLaplacianGamma (Module.finrank ℝ E) *
      (∫ y in Metric.closedBall x 1, (f x - f y) / ‖x - y‖ ^ Module.finrank ℝ E) -
    logLaplacianGamma (Module.finrank ℝ E) *
      (∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ Module.finrank ℝ E) +
    logLaplacianRho (Module.finrank ℝ E) * f x

/-- Definitional unfolding of `Distribution.logLaplacianPointwise`. -/
theorem logLaplacianPointwise_def (f : E → ℝ) (x : E) :
    logLaplacianPointwise f x =
      logLaplacianGamma (Module.finrank ℝ E) *
          (∫ y in Metric.closedBall x 1, (f x - f y) / ‖x - y‖ ^ Module.finrank ℝ E) -
        logLaplacianGamma (Module.finrank ℝ E) *
          (∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ Module.finrank ℝ E) +
        logLaplacianRho (Module.finrank ℝ E) * f x := rfl

@[simp, grind =]
theorem logLaplacianPointwise_zero (x : E) :
    logLaplacianPointwise (0 : E → ℝ) x = 0 := by
  simp [logLaplacianPointwise_def]

/-- Pointwise Chen–Weth logarithmic Laplacian on complex-valued functions `g : E → ℂ`. -/
@[expose] def logLaplacianPointwiseC (g : E → ℂ) (x : E) : ℂ :=
  (logLaplacianGamma (Module.finrank ℝ E) : ℂ) *
      (∫ y in Metric.closedBall x 1, (g x - g y) / ((‖x - y‖ ^ Module.finrank ℝ E : ℝ) : ℂ)) -
    (logLaplacianGamma (Module.finrank ℝ E) : ℂ) *
      (∫ y in (Metric.closedBall x 1)ᶜ, g y / ((‖x - y‖ ^ Module.finrank ℝ E : ℝ) : ℂ)) +
    (logLaplacianRho (Module.finrank ℝ E) : ℂ) * g x

/-- Definitional unfolding of `Distribution.logLaplacianPointwiseC`. -/
theorem logLaplacianPointwiseC_def (g : E → ℂ) (x : E) :
    logLaplacianPointwiseC g x =
      (logLaplacianGamma (Module.finrank ℝ E) : ℂ) *
          (∫ y in Metric.closedBall x 1,
            (g x - g y) / ((‖x - y‖ ^ Module.finrank ℝ E : ℝ) : ℂ)) -
        (logLaplacianGamma (Module.finrank ℝ E) : ℂ) *
          (∫ y in (Metric.closedBall x 1)ᶜ,
            g y / ((‖x - y‖ ^ Module.finrank ℝ E : ℝ) : ℂ)) +
        (logLaplacianRho (Module.finrank ℝ E) : ℂ) * g x := rfl

@[simp, grind =]
theorem logLaplacianPointwiseC_zero (x : E) :
    logLaplacianPointwiseC (0 : E → ℂ) x = 0 := by
  simp [logLaplacianPointwiseC_def]

private theorem integrableOn_norm_pow_neg_pred_closedBall :
    IntegrableOn (fun z : E ↦ ‖z‖ ^ (1 - (Module.finrank ℝ E : ℝ)))
      (Metric.closedBall (0 : E) 1) volume := by
  have hs : -(Module.finrank ℝ E : ℝ) < 1 - (Module.finrank ℝ E : ℝ) := by linarith
  have hball := TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume) hs (R := 2)
  exact hball.mono_set (Metric.closedBall_subset_ball (by norm_num))

private theorem integrableOn_norm_pow_neg_pred_closedBall_at (x : E) :
    IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)))
      (Metric.closedBall x 1) volume := by
  have hs : -(Module.finrank ℝ E : ℝ) < 1 - (Module.finrank ℝ E : ℝ) := by linarith
  have hball := TauCeti.integrableOn_norm_sub_rpow_ball (E := E) (mu := volume) hs x (R := 2)
  exact hball.mono_set (Metric.closedBall_subset_ball (by norm_num))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_sub_le_mul_norm_of_contDiff {f : E → ℝ} (hf : ContDiff ℝ (1 : ℕ∞) f)
    {M : ℝ} (hM : ∀ z : E, ‖fderiv ℝ f z‖ ≤ M) (x y : E) :
    |f x - f y| ≤ M * ‖x - y‖ := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  simpa [Real.norm_eq_abs, dist_eq_norm] using
    (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z) (fun z _ ↦ hM z)
      (mem_univ y) (mem_univ x))

/-- Local singular integrability of `y ↦ (f x - f y) / ‖x - y‖ ^ d` on `closedBall x 1` for
any continuous globally Lipschitz function `f : E → ℝ`. -/
theorem integrableOn_logLaplacian_inner_of_lip {f : E → ℝ}
    (hf_cont : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hlip : ∀ x y : E, |f x - f y| ≤ M * ‖x - y‖)
    (x : E) :
    IntegrableOn (fun y : E ↦ (f x - f y) / ‖x - y‖ ^ Module.finrank ℝ E)
      (Metric.closedBall x 1) volume := by
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ (f x - f y) / ‖x - y‖ ^ Module.finrank ℝ E)
      (volume.restrict (Metric.closedBall x 1)) := by
    have h1 : Measurable (fun y : E ↦ f x - f y) := measurable_const.sub hf_cont.measurable
    have h2 : Measurable (fun y : E ↦ ‖x - y‖ ^ Module.finrank ℝ E) :=
      ((continuous_const.sub continuous_id).norm.pow _).measurable
    exact (h1.div h2).aestronglyMeasurable
  refine ((integrableOn_norm_pow_neg_pred_closedBall_at x).const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y _
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    subst hxy
    simp only [sub_self, abs_zero, zero_div]
    exact mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)
  · calc |f x - f y| / ‖x - y‖ ^ Module.finrank ℝ E
        ≤ (M * ‖x - y‖) / ‖x - y‖ ^ Module.finrank ℝ E :=
          div_le_div_of_nonneg_right (hlip x y) (pow_nonneg (norm_nonneg _) _)
      _ = M * (‖x - y‖ / ‖x - y‖ ^ Module.finrank ℝ E) := mul_div_assoc _ _ _
      _ = M * ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
          congr 1
          rw [div_eq_iff (pow_pos hpos _).ne', ← Real.rpow_natCast ‖x - y‖,
            ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]

/-- Exterior integrability of `y ↦ f y / ‖x - y‖ ^ d` on `(closedBall x 1)ᶜ` for any integrable
function `f : E → ℝ`. -/
theorem integrableOn_logLaplacian_outer_of_integrable {f : E → ℝ} (hf : Integrable f volume)
    (x : E) :
    IntegrableOn (fun y : E ↦ f y / ‖x - y‖ ^ Module.finrank ℝ E)
      (Metric.closedBall x 1)ᶜ volume := by
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ f y / ‖x - y‖ ^ Module.finrank ℝ E)
      (volume.restrict (Metric.closedBall x 1)ᶜ) := by
    have h2 : Measurable (fun y : E ↦ ‖x - y‖ ^ Module.finrank ℝ E) :=
      ((continuous_const.sub continuous_id).norm.pow _).measurable
    exact (hf.aestronglyMeasurable.restrict.mul h2.inv.aestronglyMeasurable).congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  refine hf.norm.integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
  have hgt : 1 < ‖x - y‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
  have hpow : 1 ≤ ‖x - y‖ ^ Module.finrank ℝ E := one_le_pow₀ hgt.le
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖x - y‖ ^ Module.finrank ℝ E),
    Real.norm_eq_abs]
  exact div_le_self (abs_nonneg _) hpow

/-- Local singular integrability of `y ↦ (φ x - φ y) / ‖x - y‖ ^ d` on `closedBall x 1` for
every test function `φ : 𝓓((⊤ : Opens E), ℝ)`. -/
theorem integrableOn_logLaplacian_inner_testFunction
    (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    IntegrableOn (fun y : E ↦ (φ x - φ y) / ‖x - y‖ ^ Module.finrank ℝ E)
      (Metric.closedBall x 1) volume := by
  obtain ⟨M, hM⟩ := ((φ.contDiff.continuous_fderiv (by simp)).norm).bounded_above_of_compact_support
    ((φ.hasCompactSupport.fderiv ℝ).norm)
  refine integrableOn_logLaplacian_inner_of_lip φ.continuous (le_max_left 0 M) (fun a b ↦ ?_) x
  exact abs_sub_le_mul_norm_of_contDiff (φ.contDiff.of_le (by simp))
    (fun z ↦ by
      have hz : ‖fderiv ℝ (φ : E → ℝ) z‖ ≤ M := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM z
      exact hz.trans (le_max_right 0 M)) a b

/-- Exterior integrability of `y ↦ φ y / ‖x - y‖ ^ d` on `(closedBall x 1)ᶜ` for every test
function `φ : 𝓓((⊤ : Opens E), ℝ)`. -/
theorem integrableOn_logLaplacian_outer_testFunction (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    IntegrableOn (fun y : E ↦ φ y / ‖x - y‖ ^ Module.finrank ℝ E)
      (Metric.closedBall x 1)ᶜ volume :=
  integrableOn_logLaplacian_outer_of_integrable
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) x

/-- Translation change of variables `y = x - z` for the inner logarithmic Laplacian integral. -/
theorem logLaplacian_inner_eq_translate (f : E → ℝ) (x : E) :
    (∫ y in Metric.closedBall x 1, (f x - f y) / ‖x - y‖ ^ Module.finrank ℝ E) =
      ∫ z in Metric.closedBall (0 : E) 1, (f x - f (x - z)) / ‖z‖ ^ Module.finrank ℝ E := by
  let e : E ≃ᵐ E := (Homeomorph.subLeft x).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hpre : e ⁻¹' Metric.closedBall x 1 = Metric.closedBall (0 : E) 1 := by
    ext z
    simp [e, Metric.mem_closedBall, dist_eq_norm]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun y : E ↦ (f x - f y) / ‖x - y‖ ^ Module.finrank ℝ E) (Metric.closedBall x 1), hpre]
  refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
  simp [e]

/-- Translation change of variables `y = x - z` for the outer logarithmic Laplacian integral. -/
theorem logLaplacian_outer_eq_translate (f : E → ℝ) (x : E) :
    (∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ Module.finrank ℝ E) =
      ∫ z in (Metric.closedBall (0 : E) 1)ᶜ, f (x - z) / ‖z‖ ^ Module.finrank ℝ E := by
  let e : E ≃ᵐ E := (Homeomorph.subLeft x).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hpre : e ⁻¹' (Metric.closedBall x 1)ᶜ = (Metric.closedBall (0 : E) 1)ᶜ := by
    ext z
    simp [e, Metric.mem_closedBall, dist_eq_norm]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun y : E ↦ f y / ‖x - y‖ ^ Module.finrank ℝ E) (Metric.closedBall x 1)ᶜ, hpre]
  refine setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun z _ ↦ ?_
  simp [e]

/-- Continuity of `x ↦ logLaplacianPointwise φ x` for every test function
`φ : 𝓓((⊤ : Opens E), ℝ)`. -/
theorem continuous_logLaplacianPointwise_testFunction
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Continuous (logLaplacianPointwise (φ : E → ℝ)) := by
  obtain ⟨M, hM⟩ := ((φ.contDiff.continuous_fderiv (by simp)).norm).bounded_above_of_compact_support
    ((φ.hasCompactSupport.fderiv ℝ).norm)
  let M' : ℝ := max 0 M
  have hM'_nn : 0 ≤ M' := le_max_left 0 M
  have hlip : ∀ a b : E, |φ a - φ b| ≤ M' * ‖a - b‖ := fun a b ↦
    abs_sub_le_mul_norm_of_contDiff (φ.contDiff.of_le (by simp))
      (fun z ↦ by
        have hz : ‖fderiv ℝ (φ : E → ℝ) z‖ ≤ M := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM z
        exact hz.trans (le_max_right 0 M)) a b
  have hcont_inner : Continuous
      (fun x : E ↦ ∫ y in Metric.closedBall x 1, (φ x - φ y) / ‖x - y‖ ^ Module.finrank ℝ E) := by
    simp_rw [logLaplacian_inner_eq_translate]
    refine continuous_of_dominated
      (bound := fun z : E ↦ M' * ‖z‖ ^ (1 - (Module.finrank ℝ E : ℝ))) ?_ ?_
      ((integrableOn_norm_pow_neg_pred_closedBall (E := E)).const_mul M') ?_
    · intro x
      have h1 : Measurable (fun z : E ↦ φ x - φ (x - z)) :=
        measurable_const.sub (φ.continuous.measurable.comp (measurable_const.sub measurable_id))
      have h2 : Measurable (fun z : E ↦ ‖z‖ ^ Module.finrank ℝ E) :=
        (continuous_norm.pow _).measurable
      exact (h1.div h2).aestronglyMeasurable
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z _
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg z) _)]
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
      · have hz0 : z = 0 := norm_eq_zero.mp h0.symm
        subst hz0
        simp only [sub_zero, sub_self, abs_zero, zero_div]
        exact mul_nonneg hM'_nn (Real.rpow_nonneg (norm_nonneg _) _)
      · have hsub : |φ x - φ (x - z)| ≤ M' * ‖z‖ := by simpa using hlip x (x - z)
        calc |φ x - φ (x - z)| / ‖z‖ ^ Module.finrank ℝ E
            ≤ (M' * ‖z‖) / ‖z‖ ^ Module.finrank ℝ E :=
              div_le_div_of_nonneg_right hsub (pow_nonneg (norm_nonneg z) _)
          _ = M' * (‖z‖ / ‖z‖ ^ Module.finrank ℝ E) := mul_div_assoc _ _ _
          _ = M' * ‖z‖ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
              congr 1
              rw [div_eq_iff (pow_pos hpos _).ne', ← Real.rpow_natCast ‖z‖,
                ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z _
      exact (φ.continuous.sub (φ.continuous.comp (continuous_id.sub continuous_const))).div_const _
  have hcont_outer : Continuous
      (fun x : E ↦ ∫ y in (Metric.closedBall x 1)ᶜ, φ y / ‖x - y‖ ^ Module.finrank ℝ E) := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    rw [ContinuousAt]
    have heq : ∀ x : E,
        (∫ y in (Metric.closedBall x 1)ᶜ, φ y / ‖x - y‖ ^ Module.finrank ℝ E) =
          ∫ y : E, (Metric.closedBall x 1)ᶜ.indicator
            (fun y ↦ φ y / ‖x - y‖ ^ Module.finrank ℝ E) y := fun x ↦
      (integral_indicator isClosed_closedBall.measurableSet.compl).symm
    simp_rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : E ↦ ‖φ y‖) ?_ ?_
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm ?_
    · exact .of_forall fun x ↦ by
        have hm : Measurable (fun y : E ↦ φ y / ‖x - y‖ ^ Module.finrank ℝ E) :=
          φ.continuous.measurable.div (((continuous_const.sub continuous_id).norm.pow _).measurable)
        exact (hm.indicator isClosed_closedBall.measurableSet.compl).aestronglyMeasurable
    · exact .of_forall fun x ↦ .of_forall fun y ↦ by
        by_cases hy : y ∈ (Metric.closedBall x 1)ᶜ
        · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_div,
            abs_of_nonneg (pow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
          have hgt : 1 < ‖x - y‖ := by
            simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
          exact div_le_self (abs_nonneg _) (one_le_pow₀ hgt.le)
        · rw [Set.indicator_of_notMem hy, norm_zero]
          exact norm_nonneg _
    · have hs : ∀ᵐ y ∂(volume : Measure E), y ∉ Metric.sphere x₀ 1 :=
        compl_mem_ae_iff.mpr (Measure.addHaar_sphere_of_ne_zero volume x₀ one_ne_zero)
      filter_upwards [hs] with y hy
      have hne : dist y x₀ ≠ 1 := by
        rw [Metric.mem_sphere] at hy; exact hy
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : y ∉ (Metric.closedBall x₀ 1)ᶜ := by
          simp [Metric.mem_closedBall, hlt.le]
        rw [Set.indicator_of_notMem hnot]
        refine tendsto_const_nhds.congr' ?_
        have hopen : IsOpen {x : E | dist y x < 1} :=
          isOpen_lt (continuous_const.dist continuous_id) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with x hx
        have hnotx : y ∉ (Metric.closedBall x 1)ᶜ := by
          simp [Metric.mem_closedBall, le_of_lt (show dist y x < 1 from hx)]
        rw [Set.indicator_of_notMem hnotx]
      · have hmem : y ∈ (Metric.closedBall x₀ 1)ᶜ := by
          simp [Metric.mem_closedBall, hgt]
        rw [Set.indicator_of_mem hmem]
        have hopen : IsOpen {x : E | 1 < dist y x} :=
          isOpen_lt continuous_const (continuous_const.dist continuous_id)
        have hpos_x0 : 0 < ‖x₀ - y‖ := by
          rw [← dist_eq_norm, dist_comm]; exact zero_lt_one.trans hgt
        have hc : ContinuousAt (fun x : E ↦ φ y / ‖x - y‖ ^ Module.finrank ℝ E) x₀ :=
          continuousAt_const.div
            ((continuousAt_id.sub continuousAt_const).norm.pow _)
            (pow_pos hpos_x0 _).ne'
        refine hc.tendsto.congr' ?_
        filter_upwards [hopen.mem_nhds hgt] with x hx
        have hmemx : y ∈ (Metric.closedBall x 1)ᶜ := by
          simp [Metric.mem_closedBall, show 1 < dist y x from hx]
        rw [Set.indicator_of_mem hmemx]
  have hdef : logLaplacianPointwise (φ : E → ℝ) = fun x ↦
      logLaplacianGamma (Module.finrank ℝ E) *
          (∫ y in Metric.closedBall x 1, (φ x - φ y) / ‖x - y‖ ^ Module.finrank ℝ E) -
        logLaplacianGamma (Module.finrank ℝ E) *
          (∫ y in (Metric.closedBall x 1)ᶜ, φ y / ‖x - y‖ ^ Module.finrank ℝ E) +
        logLaplacianRho (Module.finrank ℝ E) * φ x :=
    funext (logLaplacianPointwise_def (φ : E → ℝ))
  rw [hdef]
  exact ((continuous_const.mul hcont_inner).sub (continuous_const.mul hcont_outer)).add
    (continuous_const.mul φ.continuous)

/-- Uniform compact-support seminorm bound with `O((1 + ‖x‖)^{-d})` spatial decay for
`logLaplacianPointwise` on `𝓓_{K}(E, ℝ)`. -/
theorem exists_seminorm_bound_logLaplacianPointwise (K : Compacts E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝓓_{K}(E, ℝ)) (x : E),
      |logLaplacianPointwise (f : E → ℝ) x| ≤
        C * ((({0, 1} : Finset ℕ).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f) *
          (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ)) := by
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨R₀, hKR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left 1 R₀
  have hKR : (K : Set E) ⊆ Metric.closedBall (0 : E) R :=
    hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_right 1 R₀))
  let I₁ : ℝ := ∫ z in Metric.closedBall (0 : E) 1, ‖z‖ ^ (1 - (d : ℝ))
  have hI₁_nn : 0 ≤ I₁ :=
    setIntegral_nonneg measurableSet_closedBall fun z _ ↦ Real.rpow_nonneg (norm_nonneg z) _
  let V_K : ℝ := volume.real (Metric.closedBall (0 : E) R)
  have hVK_nn : 0 ≤ V_K := measureReal_nonneg
  let γ : ℝ := logLaplacianGamma d
  have hγ_pos : 0 < γ := logLaplacianGamma_pos d
  let ρ : ℝ := |logLaplacianRho d|
  have hρ_nn : 0 ≤ ρ := abs_nonneg _
  let C₁ : ℝ := (γ * I₁ + γ * V_K + ρ) * (R + 3) ^ d
  let C₂ : ℝ := γ * (R + 1) ^ d * V_K
  let C : ℝ := max C₁ C₂
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hC_nn : 0 ≤ C := le_max_of_le_left hC₁_nn
  refine ⟨C, hC_nn, fun f x ↦ ?_⟩
  let S : ℝ := (({0, 1} : Finset ℕ).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f
  have hS_nn : 0 ≤ S := apply_nonneg _ _
  have hS0 : ∀ y : E, |f y| ≤ S := fun y ↦ by
    have h1 : ‖f y‖ ≤ ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K 0 f :=
      ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ
    have h2 : ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K 0 f ≤ S :=
      Seminorm.le_def.mp (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)
        (by simp : (0 : ℕ) ∈ ({0, 1} : Finset ℕ))) f
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hS1 : ∀ y : E, ‖fderiv ℝ (f : E → ℝ) y‖ ≤ S := fun y ↦ by
    have h1 : ‖iteratedFDeriv ℝ 1 (f : E → ℝ) y‖ ≤
        ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K 1 f :=
      ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
    have h2 : ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K 1 f ≤ S :=
      Seminorm.le_def.mp (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)
        (by simp : (1 : ℕ) ∈ ({0, 1} : Finset ℕ))) f
    rw [norm_iteratedFDeriv_one] at h1
    exact h1.trans h2
  have hlip : ∀ a b : E, |f a - f b| ≤ S * ‖a - b‖ := fun a b ↦
    abs_sub_le_mul_norm_of_contDiff (f.contDiff.of_le (by simp)) hS1 a b
  have hzero_outside : ∀ y : E, y ∉ Metric.closedBall (0 : E) R → f y = 0 := fun y hy ↦
    f.zero_on_compl fun hm ↦ hy (hKR hm)
  have h1x_pos : 0 < 1 + ‖x‖ := by positivity
  by_cases hx : ‖x‖ ≤ R + 2
  · have hinner_bd :
        |∫ y in Metric.closedBall x 1, (f x - f y) / ‖x - y‖ ^ d| ≤ I₁ * S := by
      rw [logLaplacian_inner_eq_translate]
      calc |∫ z in Metric.closedBall (0 : E) 1, (f x - f (x - z)) / ‖z‖ ^ d|
          ≤ ∫ z in Metric.closedBall (0 : E) 1, |(f x - f (x - z)) / ‖z‖ ^ d| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in Metric.closedBall (0 : E) 1, S * ‖z‖ ^ (1 - (d : ℝ)) := by
            refine setIntegral_mono_on ?_
              ((integrableOn_norm_pow_neg_pred_closedBall (E := E)).const_mul S)
              measurableSet_closedBall fun z _ ↦ ?_
            · have hin := integrableOn_logLaplacian_inner_of_lip f.contDiff.continuous hS_nn hlip x
              let e : E ≃ᵐ E := (Homeomorph.subLeft x).toMeasurableEquiv
              have hmp : MeasurePreserving e volume volume :=
                Measure.measurePreserving_sub_left volume x
              have hpre : e ⁻¹' Metric.closedBall x 1 = Metric.closedBall (0 : E) 1 := by
                ext w; simp [e, Metric.mem_closedBall, dist_eq_norm]
              have hin' := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hin
              rw [hpre] at hin'
              exact IntegrableOn.congr_fun (hin'.norm) (fun w _ ↦ by
                have he : e w = x - w := rfl
                rw [Function.comp_apply, Real.norm_eq_abs, he, sub_sub_cancel])
                measurableSet_closedBall
            · rw [abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg z) _)]
              rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
              · have hz0 : z = 0 := norm_eq_zero.mp h0.symm
                subst hz0
                simp only [sub_zero, sub_self, abs_zero, zero_div]
                exact mul_nonneg hS_nn (Real.rpow_nonneg (norm_nonneg _) _)
              · have hsub : |f x - f (x - z)| ≤ S * ‖z‖ := by simpa using hlip x (x - z)
                calc |f x - f (x - z)| / ‖z‖ ^ d
                    ≤ (S * ‖z‖) / ‖z‖ ^ d :=
                      div_le_div_of_nonneg_right hsub (pow_nonneg (norm_nonneg z) _)
                  _ = S * (‖z‖ / ‖z‖ ^ d) := mul_div_assoc _ _ _
                  _ = S * ‖z‖ ^ (1 - (d : ℝ)) := by
                      congr 1
                      rw [div_eq_iff (pow_pos hpos _).ne', ← Real.rpow_natCast ‖z‖,
                        ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ = S * I₁ := integral_const_mul S _
        _ = I₁ * S := mul_comm S I₁
    have houter_bd :
        |∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ d| ≤ V_K * S := by
      have hf_int : Integrable (f : E → ℝ) volume :=
        f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      have hout_int := integrableOn_logLaplacian_outer_of_integrable hf_int x
      calc |∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ d|
          ≤ ∫ y in (Metric.closedBall x 1)ᶜ, |f y / ‖x - y‖ ^ d| := abs_integral_le_integral_abs
        _ ≤ ∫ y in (Metric.closedBall x 1)ᶜ,
              (Metric.closedBall (0 : E) R).indicator (fun _ ↦ S) y := by
            refine setIntegral_mono_on hout_int.abs
              ((integrableOn_const (C := S) measure_closedBall_lt_top.ne).integrable_indicator
                measurableSet_closedBall).integrableOn
              isClosed_closedBall.measurableSet.compl fun y hy ↦ ?_
            by_cases hyR : y ∈ Metric.closedBall (0 : E) R
            · rw [Set.indicator_of_mem hyR, abs_div,
                abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
              have hgt : 1 < ‖x - y‖ := by
                simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
              exact (div_le_self (abs_nonneg _) (one_le_pow₀ hgt.le)).trans (hS0 y)
            · rw [Set.indicator_of_notMem hyR, hzero_outside y hyR, zero_div, abs_zero]
        _ ≤ ∫ y : E, (Metric.closedBall (0 : E) R).indicator (fun _ ↦ S) y := by
            refine setIntegral_le_integral
              ((integrableOn_const (C := S) measure_closedBall_lt_top.ne).integrable_indicator
                measurableSet_closedBall) (.of_forall fun y ↦ ?_)
            exact Set.indicator_nonneg (fun _ _ ↦ hS_nn) y
        _ = V_K * S := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    have hpow_lb : ((R + 3) ^ d)⁻¹ ≤ (1 + ‖x‖) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg h1x_pos.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos h1x_pos d) (pow_le_pow_left₀ h1x_pos.le (by linarith) d)
    have htri : |logLaplacianPointwise (f : E → ℝ) x| ≤ (γ * I₁ + γ * V_K + ρ) * S := by
      rw [logLaplacianPointwise_def]
      calc |γ * (∫ y in Metric.closedBall x 1, (f x - f y) / ‖x - y‖ ^ d) -
              γ * (∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ d) +
              logLaplacianRho d * f x|
          ≤ |γ * (∫ y in Metric.closedBall x 1, (f x - f y) / ‖x - y‖ ^ d) -
              γ * (∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ d)| +
            |logLaplacianRho d * f x| := abs_add_le _ _
        _ ≤ (|γ * (∫ y in Metric.closedBall x 1, (f x - f y) / ‖x - y‖ ^ d)| +
              |γ * (∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ d)|) +
            |logLaplacianRho d * f x| := add_le_add (abs_sub _ _) le_rfl
        _ = γ * |∫ y in Metric.closedBall x 1, (f x - f y) / ‖x - y‖ ^ d| +
            γ * |∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ d| +
            ρ * |f x| := by
            simp only [abs_mul, abs_of_pos hγ_pos, ρ]
        _ ≤ γ * (I₁ * S) + γ * (V_K * S) + ρ * S :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hinner_bd hγ_pos.le)
              (mul_le_mul_of_nonneg_left houter_bd hγ_pos.le))
              (mul_le_mul_of_nonneg_left (hS0 x) hρ_nn)
        _ = (γ * I₁ + γ * V_K + ρ) * S := by ring
    calc |logLaplacianPointwise (f : E → ℝ) x|
        ≤ (γ * I₁ + γ * V_K + ρ) * S := htri
      _ = C₁ * S * ((R + 3) ^ d)⁻¹ := by
          dsimp [C₁]
          have hne : (R + 3) ^ d ≠ 0 := (pow_pos (by linarith) d).ne'
          field_simp [hne]
      _ ≤ C₁ * S * (1 + ‖x‖) ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_lb (mul_nonneg hC₁_nn hS_nn)
      _ ≤ C * S * (1 + ‖x‖) ^ (-(d : ℝ)) := by
          gcongr
          exact le_max_left C₁ C₂
  · push Not at hx
    have hfx0 : f x = 0 := hzero_outside x (by simp [Metric.mem_closedBall]; linarith)
    have hinner0 :
        ∫ y in Metric.closedBall x 1, (f x - f y) / ‖x - y‖ ^ d = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hdist : ‖y - x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have hynorm : R < ‖y‖ := by
        have htri := norm_le_norm_add_norm_sub' x y
        rw [norm_sub_rev] at htri
        linarith
      have hfy0 : f y = 0 := hzero_outside y (by simp [Metric.mem_closedBall]; linarith)
      simp [hfx0, hfy0]
    rw [logLaplacianPointwise_def, hinner0, hfx0, mul_zero, mul_zero, zero_sub, add_zero,
      abs_neg, abs_mul, abs_of_pos hγ_pos]
    have hf_int : Integrable (f : E → ℝ) volume :=
      f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hout_int := integrableOn_logLaplacian_outer_of_integrable hf_int x
    have houter_bd :
        |∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ d| ≤
          (R + 1) ^ d * V_K * S * (1 + ‖x‖) ^ (-(d : ℝ)) := by
      let Bconst : ℝ := (R + 1) ^ d * S * (1 + ‖x‖) ^ (-(d : ℝ))
      have hB_nn : 0 ≤ Bconst := by positivity
      calc |∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ d|
          ≤ ∫ y in (Metric.closedBall x 1)ᶜ, |f y / ‖x - y‖ ^ d| := abs_integral_le_integral_abs
        _ ≤ ∫ y in (Metric.closedBall x 1)ᶜ,
              (Metric.closedBall (0 : E) R).indicator (fun _ ↦ Bconst) y := by
            refine setIntegral_mono_on hout_int.abs
              ((integrableOn_const (C := Bconst) measure_closedBall_lt_top.ne).integrable_indicator
                measurableSet_closedBall).integrableOn
              isClosed_closedBall.measurableSet.compl fun y _ ↦ ?_
            by_cases hyR : y ∈ Metric.closedBall (0 : E) R
            · rw [Set.indicator_of_mem hyR, abs_div,
                abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
              have hy_le : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall] using hyR
              have hxy_lb : (1 + ‖x‖) / (R + 1) ≤ ‖x - y‖ := by
                have htri := norm_le_norm_add_norm_sub' x y
                have h1 : ‖x‖ - R ≤ ‖x - y‖ := by linarith
                rw [div_le_iff₀ (by linarith)]
                nlinarith
              have hpow_le : ((1 + ‖x‖) / (R + 1)) ^ d ≤ ‖x - y‖ ^ d :=
                pow_le_pow_left₀ (by positivity) hxy_lb d
              have hinv_le : (‖x - y‖ ^ d)⁻¹ ≤ (R + 1) ^ d * (1 + ‖x‖) ^ (-(d : ℝ)) := by
                rw [div_pow] at hpow_le
                rw [Real.rpow_neg h1x_pos.le, Real.rpow_natCast]
                have h1 := inv_anti₀ (div_pos (pow_pos h1x_pos d) (pow_pos (by linarith) d)) hpow_le
                rw [inv_div] at h1
                simpa [div_eq_mul_inv, mul_comm] using h1
              calc |f y| / ‖x - y‖ ^ d = |f y| * (‖x - y‖ ^ d)⁻¹ := div_eq_mul_inv _ _
                _ ≤ S * ((R + 1) ^ d * (1 + ‖x‖) ^ (-(d : ℝ))) :=
                    mul_le_mul (hS0 y) hinv_le (by positivity) hS_nn
                _ = Bconst := by dsimp [Bconst]; ring
            · rw [Set.indicator_of_notMem hyR, hzero_outside y hyR, zero_div, abs_zero]
        _ ≤ ∫ y : E, (Metric.closedBall (0 : E) R).indicator (fun _ ↦ Bconst) y := by
            refine setIntegral_le_integral
              ((integrableOn_const (C := Bconst) measure_closedBall_lt_top.ne).integrable_indicator
                measurableSet_closedBall) (.of_forall fun y ↦ ?_)
            exact Set.indicator_nonneg (fun _ _ ↦ hB_nn) y
        _ = V_K * Bconst := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
        _ = (R + 1) ^ d * V_K * S * (1 + ‖x‖) ^ (-(d : ℝ)) := by dsimp [Bconst]; ring
    calc γ * |∫ y in (Metric.closedBall x 1)ᶜ, f y / ‖x - y‖ ^ d|
        ≤ γ * ((R + 1) ^ d * V_K * S * (1 + ‖x‖) ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left houter_bd hγ_pos.le
      _ = C₂ * S * (1 + ‖x‖) ^ (-(d : ℝ)) := by dsimp [C₂]; ring
      _ ≤ C * S * (1 + ‖x‖) ^ (-(d : ℝ)) := by
          gcongr
          exact le_max_right C₁ C₂

/-- For every test function `φ : 𝓓((⊤ : Opens E), ℝ)`, `logLaplacianPointwise φ` satisfies an
`O((1 + ‖x‖)^{-d})` global decay bound. -/
theorem exists_abs_logLaplacianPointwise_testFunction_le
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ C > 0, ∀ x : E,
      |logLaplacianPointwise (φ : E → ℝ) x| ≤ C * (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ)) := by
  let K : Compacts E := ⟨tsupport (φ : E → ℝ), φ.hasCompactSupport⟩
  obtain ⟨C₀, hC₀, hbd⟩ := exists_seminorm_bound_logLaplacianPointwise K
  let f : 𝓓_{K}(E, ℝ) :=
    ContDiffMapSupportedIn.of_support_subset φ.contDiff subset_closure
  refine ⟨C₀ * ((({0, 1} : Finset ℕ).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f) + 1,
    by positivity, fun x ↦ ?_⟩
  have h1 := hbd f x
  have hpos : 0 ≤ (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  have hcoe : (f : E → ℝ) = (φ : E → ℝ) := rfl
  rw [hcoe] at h1
  calc |logLaplacianPointwise (φ : E → ℝ) x|
      ≤ C₀ * ((({0, 1} : Finset ℕ).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f) *
          (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ)) := h1
    _ ≤ (C₀ * ((({0, 1} : Finset ℕ).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f) + 1) *
          (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ)) := by nlinarith

end Pointwise

/-! ### 3. Weighted tail space `L_0^1(E)` and distributional `log(-Δ)` -/

section WeightedTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Membership in the Chen–Weth logarithmic tail space `L_0^1(E)`: `u : E → ℂ` is a.e. strongly
measurable and `x ↦ ‖u x‖ / (1 + ‖x‖) ^ dim E` is Lebesgue integrable on `E`. -/
@[expose] def MemLogTail (u : E → ℂ) : Prop :=
  AEStronglyMeasurable u volume ∧
    Integrable (fun x : E ↦ ‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E) volume

/-- Definitional unfolding of `Distribution.MemLogTail`. -/
theorem memLogTail_def (u : E → ℂ) :
    MemLogTail u ↔
      AEStronglyMeasurable u volume ∧
        Integrable (fun x : E ↦ ‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E) volume := Iff.rfl

@[simp, grind =]
theorem memLogTail_iff (u : E → ℂ) :
    MemLogTail u ↔
      AEStronglyMeasurable u volume ∧
        Integrable (fun x : E ↦ ‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E) volume := Iff.rfl

/-- Every function in `L_0^1(E)` is locally integrable on `E`. -/
theorem MemLogTail.locallyIntegrable {u : E → ℂ} (hu : MemLogTail u) :
    LocallyIntegrable u volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max 0 R
  have hK' : K ⊆ Metric.closedBall (0 : E) R' :=
    hKR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))
  refine ((hu.2.const_mul ((1 + R') ^ Module.finrank ℝ E)).integrableOn (s := K)).mono'
    hu.1.restrict ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  have hxR : ‖x‖ ≤ R' := by simpa [Metric.mem_closedBall] using hK' hx
  have h1x : 0 < (1 + ‖x‖) ^ Module.finrank ℝ E := pow_pos (by positivity) _
  have hle : (1 + ‖x‖) ^ Module.finrank ℝ E ≤ (1 + R') ^ Module.finrank ℝ E :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc ‖u x‖ = (1 + ‖x‖) ^ Module.finrank ℝ E * (‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E) := by
        field_simp [h1x.ne']
    _ ≤ (1 + R') ^ Module.finrank ℝ E * (‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E) :=
        mul_le_mul_of_nonneg_right hle (by positivity)

/-- Any locally integrable function on `E` satisfying `‖u x‖ ≤ C * ‖x‖ ^ (-α)` for `2 ≤ ‖x‖`
with `α > 0` belongs to `L_0^1(E)`. -/
theorem memLogTail_of_locallyIntegrable_of_rpow_decay [Nontrivial E] {u : E → ℂ}
    (hloc : LocallyIntegrable u volume) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hbd : ∀ x : E, 2 ≤ ‖x‖ → ‖u x‖ ≤ C * ‖x‖ ^ (-α)) :
    MemLogTail u := by
  refine ⟨hloc.aestronglyMeasurable, ?_⟩
  let d : ℕ := Module.finrank ℝ E
  have hw_meas : Measurable (fun x : E ↦ ((1 + ‖x‖) ^ d)⁻¹) :=
    ((continuous_const.add continuous_norm).pow d).measurable.inv
  have hdiv_aesm : AEStronglyMeasurable (fun x : E ↦ ‖u x‖ / (1 + ‖x‖) ^ d) volume :=
    (hloc.aestronglyMeasurable.norm.mul hw_meas.aestronglyMeasurable).congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hball : IntegrableOn (fun x : E ↦ ‖u x‖ / (1 + ‖x‖) ^ d)
      (Metric.closedBall (0 : E) 2) volume := by
    refine (hloc.integrableOn_isCompact (isCompact_closedBall (0 : E) 2)).norm.mono'
      hdiv_aesm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg x]))
  have hout : IntegrableOn (fun x : E ↦ ‖u x‖ / (1 + ‖x‖) ^ d)
      (Metric.closedBall (0 : E) 2)ᶜ volume := by
    have hrpow : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-(d : ℝ) - α))
        (Metric.closedBall (0 : E) 2)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (R := 2) zero_lt_two).mpr (by linarith)
    refine (hrpow.const_mul C).mono' hdiv_aesm.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    have hx2 : 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    have hx0 : 0 < ‖x‖ := zero_lt_two.trans hx2
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖u x‖ / (1 + ‖x‖) ^ d
        ≤ (C * ‖x‖ ^ (-α)) / ‖x‖ ^ d :=
          div_le_div₀ (by positivity) (hbd x hx2.le) (pow_pos hx0 d)
            (pow_le_pow_left₀ hx0.le (by linarith) d)
      _ = C * (‖x‖ ^ (-α) * (‖x‖ ^ d)⁻¹) := by ring
      _ = C * ‖x‖ ^ (-(d : ℝ) - α) := by
          congr 1
          rw [← Real.rpow_natCast ‖x‖ d, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
          congr 1; ring
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : E) 2)]
  exact hball.union hout

/-- Sharpness witness: on any nontrivial finite-dimensional inner product space `E`, the constant
function `1 : E → ℂ` does not belong to `L_0^1(E)`. -/
theorem not_memLogTail_const_one [Nontrivial E] :
    ¬ MemLogTail (fun _ : E ↦ (1 : ℂ)) := by
  intro ⟨_, hint⟩
  let d : ℕ := Module.finrank ℝ E
  have hnot : ¬ IntegrableOn (fun x : E ↦ ‖x‖ ^ (-(d : ℝ)))
      (Metric.closedBall (0 : E) 1)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
      (R := 1) one_pos]
    exact lt_irrefl _
  apply hnot
  refine (hint.integrableOn.const_mul ((2 : ℝ) ^ d)).mono'
    ((continuous_norm.measurable.pow_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
  have hx1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  have hx0 : 0 < ‖x‖ := one_pos.trans hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg hx0.le, Real.rpow_natCast]
  simp only [norm_one, one_div]
  have hle : (1 + ‖x‖) ^ d ≤ (2 * ‖x‖) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  rw [mul_pow] at hle
  have hinv := inv_anti₀ (pow_pos (by positivity : 0 < 1 + ‖x‖) d) hle
  rw [mul_inv] at hinv
  have h2d : 0 < (2 : ℝ) ^ d := by positivity
  calc (‖x‖ ^ d)⁻¹ = (2 : ℝ) ^ d * (((2 : ℝ) ^ d)⁻¹ * (‖x‖ ^ d)⁻¹) := by
        field_simp [h2d.ne']
    _ ≤ (2 : ℝ) ^ d * ((1 + ‖x‖) ^ d)⁻¹ := mul_le_mul_of_nonneg_left hinv h2d.le

/-- Integrability of `x ↦ logLaplacianPointwise φ x • u x` for every `u ∈ L_0^1(E)` and every
test function `φ : 𝓓((⊤ : Opens E), ℝ)`. -/
theorem integrable_logLaplacianPointwise_smul_of_memLogTail {u : E → ℂ}
    (hu : MemLogTail u) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x : E ↦ logLaplacianPointwise (φ : E → ℝ) x • u x) volume := by
  obtain ⟨C, _, hbd⟩ := exists_abs_logLaplacianPointwise_testFunction_le φ
  refine (hu.2.const_mul C).mono'
    ((continuous_logLaplacianPointwise_testFunction φ).aestronglyMeasurable.smul hu.1) ?_
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs]
  have h1x : 0 < 1 + ‖x‖ := by positivity
  calc |logLaplacianPointwise (φ : E → ℝ) x| * ‖u x‖
      ≤ (C * (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ))) * ‖u x‖ :=
        mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
    _ = C * (‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E) := by
        rw [Real.rpow_neg h1x.le, Real.rpow_natCast, div_eq_mul_inv]; ring

private def logLaplacianOfLogTailAux {u : E → ℂ} (hu : MemLogTail u) :
    𝓓'((⊤ : Opens E), ℂ) :=
  TestFunction.limitCLM ℝ
    (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦ ∫ x : E, logLaplacianPointwise (φ : E → ℝ) x • u x)
    (fun K _ ↦
      let hC := exists_seminorm_bound_logLaplacianPointwise K
      ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ
        (fun f : 𝓓_{K}(E, ℝ) ↦ ∫ x : E, logLaplacianPointwise (f : E → ℝ) x • u x)
        (fun f g ↦ by
          let φf : 𝓓((⊤ : Opens E), ℝ) := TestFunction.ofSupportedIn (subset_univ _) f
          let φg : 𝓓((⊤ : Opens E), ℝ) := TestFunction.ofSupportedIn (subset_univ _) g
          have hadd : ∀ x : E,
              logLaplacianPointwise ((f + g : 𝓓_{K}(E, ℝ)) : E → ℝ) x =
                logLaplacianPointwise (f : E → ℝ) x + logLaplacianPointwise (g : E → ℝ) x := by
            intro x
            have hin_f : IntegrableOn
                (fun y : E ↦ (f x - f y) / ‖x - y‖ ^ Module.finrank ℝ E)
                (Metric.closedBall x 1) volume :=
              integrableOn_logLaplacian_inner_testFunction φf x
            have hin_g : IntegrableOn
                (fun y : E ↦ (g x - g y) / ‖x - y‖ ^ Module.finrank ℝ E)
                (Metric.closedBall x 1) volume :=
              integrableOn_logLaplacian_inner_testFunction φg x
            have hout_f : IntegrableOn
                (fun y : E ↦ f y / ‖x - y‖ ^ Module.finrank ℝ E)
                (Metric.closedBall x 1)ᶜ volume :=
              integrableOn_logLaplacian_outer_testFunction φf x
            have hout_g : IntegrableOn
                (fun y : E ↦ g y / ‖x - y‖ ^ Module.finrank ℝ E)
                (Metric.closedBall x 1)ᶜ volume :=
              integrableOn_logLaplacian_outer_testFunction φg x
            simp only [logLaplacianPointwise_def, FunLike.coe_add, Pi.add_apply]
            have h1 : (fun y : E ↦
                (f x + g x - (f y + g y)) / ‖x - y‖ ^ Module.finrank ℝ E) =
                fun y ↦ (f x - f y) / ‖x - y‖ ^ Module.finrank ℝ E +
                  (g x - g y) / ‖x - y‖ ^ Module.finrank ℝ E := by
              ext y; ring
            have h2 : (fun y : E ↦ (f y + g y) / ‖x - y‖ ^ Module.finrank ℝ E) =
                fun y ↦ f y / ‖x - y‖ ^ Module.finrank ℝ E +
                  g y / ‖x - y‖ ^ Module.finrank ℝ E := by
              ext y; ring
            rw [h1, integral_add hin_f hin_g, h2, integral_add hout_f hout_g]
            ring
          simp_rw [hadd, add_smul]
          exact integral_add
            (integrable_logLaplacianPointwise_smul_of_memLogTail hu φf)
            (integrable_logLaplacianPointwise_smul_of_memLogTail hu φg))
        (fun c f ↦ by
          have hsm : ∀ x : E,
              logLaplacianPointwise ((c • f : 𝓓_{K}(E, ℝ)) : E → ℝ) x =
                c * logLaplacianPointwise (f : E → ℝ) x := by
            intro x
            simp only [logLaplacianPointwise_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            have h1 : (fun y : E ↦ (c * f x - c * f y) / ‖x - y‖ ^ Module.finrank ℝ E) =
                fun y ↦ c * ((f x - f y) / ‖x - y‖ ^ Module.finrank ℝ E) := by
              ext y; ring
            have h2 : (fun y : E ↦ (c * f y) / ‖x - y‖ ^ Module.finrank ℝ E) =
                fun y ↦ c * (f y / ‖x - y‖ ^ Module.finrank ℝ E) := by
              ext y; ring
            rw [h1, integral_const_mul, h2, integral_const_mul]
            ring
          simp_rw [hsm, mul_smul]
          exact integral_smul c _)
        ⟨{0, 1}, hC.choose * ∫ x : E, ‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E,
          mul_nonneg hC.choose_spec.1 (integral_nonneg fun _ ↦ by positivity), fun f ↦ by
          let S := (({0, 1} : Finset ℕ).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) f
          let φf : 𝓓((⊤ : Opens E), ℝ) := TestFunction.ofSupportedIn (subset_univ _) f
          calc ‖∫ x : E, logLaplacianPointwise (f : E → ℝ) x • u x‖
              ≤ ∫ x : E, ‖logLaplacianPointwise (f : E → ℝ) x • u x‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ x : E, (hC.choose * S) * (‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E) := by
                refine integral_mono
                  (integrable_logLaplacianPointwise_smul_of_memLogTail hu φf).norm
                  (hu.2.const_mul _) fun x ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
                have h1x : 0 < 1 + ‖x‖ := by positivity
                calc |logLaplacianPointwise (f : E → ℝ) x| * ‖u x‖
                    ≤ (hC.choose * S * (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ))) * ‖u x‖ :=
                      mul_le_mul_of_nonneg_right (hC.choose_spec.2 f x) (norm_nonneg _)
                  _ = (hC.choose * S) * (‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E) := by
                      rw [Real.rpow_neg h1x.le, Real.rpow_natCast, div_eq_mul_inv]; ring
            _ = (hC.choose * S) * ∫ x : E, ‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E :=
                integral_const_mul _ _
            _ = (hC.choose * ∫ x : E, ‖u x‖ / (1 + ‖x‖) ^ Module.finrank ℝ E) * S := by ring⟩)
    (fun _ _ _ ↦ rfl)

/-- Distributional logarithmic Laplacian `log(-Δ) u ∈ 𝓓'((⊤ : Opens E), ℂ)` for `u ∈ L_0^1(E)`,
defined by `φ ↦ ∫ x, logLaplacianPointwise φ x • u x` (totalized to `0` when
`¬ MemLogTail u`). -/
def logLaplacianOfLogTail (u : E → ℂ) : 𝓓'((⊤ : Opens E), ℂ) :=
  @dite (𝓓'((⊤ : Opens E), ℂ)) (MemLogTail u) (Classical.propDecidable _)
    (fun h ↦ logLaplacianOfLogTailAux h) (fun _ ↦ 0)

/-- Evaluation of `logLaplacianOfLogTail u` on a test function `φ` when `u ∈ L_0^1(E)`. -/
theorem logLaplacianOfLogTail_apply {u : E → ℂ} (hu : MemLogTail u)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    logLaplacianOfLogTail u φ = ∫ x : E, logLaplacianPointwise (φ : E → ℝ) x • u x := by
  have hdef : logLaplacianOfLogTail u = logLaplacianOfLogTailAux hu := by
    rw [logLaplacianOfLogTail, dite_eq_left hu]
  rw [hdef]
  rfl

end WeightedTail

end Distribution

end
