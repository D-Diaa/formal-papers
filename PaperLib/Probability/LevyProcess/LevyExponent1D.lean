/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.DistinguishedLog
public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import Mathlib.MeasureTheory.Measure.Complex

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.NumberTheory.Real.Irrational

/-!
# Distinguished Logarithm Extensions and 1D Lévy-Type Exponent Uniqueness

Provides extensions of `PaperLib.Complex.continuousLog` (from
`PaperLib.Analysis.Complex.DistinguishedLog`) for general non-vanishing basepoint values
(`Complex.continuousLog_eq_of_exp_eq`) and Hermitian functions with positive real part at the
origin (`Complex.continuousLog_neg_eq_conj_of_pos_re`); defines the 1D compensated Lévy kernel
`levyKernel1D` and complex/real 1D Lévy-type characteristic exponents `levyExponent1D` and
`levyExponentReal`; builds the `min 1 x²` weighted-measure bridge between real Lévy measures and
finite complex measures vanishing at `0`; and proves uniqueness of complex and real 1D Lévy-type
exponents via quadratic asymptotics and second-difference characteristic measures, under standard
Lean axioms.

## Main declarations

* `Complex.continuousLog_eq_of_exp_eq`, `Complex.continuousLog_neg_eq_conj_of_pos_re`.
* `ProbabilityTheory.levyKernel1D`, `ProbabilityTheory.norm_levyKernel1D_le`,
  `ProbabilityTheory.integrable_levyKernel1D`, `ProbabilityTheory.levyExponent1D`,
  `ProbabilityTheory.levyExponentReal`, `ProbabilityTheory.continuous_levyExponent1D`,
  `ProbabilityTheory.levyExponentReal_conj_neg`.
* `ProbabilityTheory.levyWeightMeasure`, `ProbabilityTheory.ofLevyWeightMeasure`,
  `ProbabilityTheory.levyWeightedSignedMeasure`, `ProbabilityTheory.levyWeightedComplexMeasure`,
  `ProbabilityTheory.exists_isLevyMeasure_levyWeightedComplexMeasure_eq`.
* `ProbabilityTheory.tendsto_levyExponent1D_div_sq`, `ProbabilityTheory.secondDiffMeasure`,
  `ProbabilityTheory.secondDiff_levyExponent1D`, `ProbabilityTheory.eq_of_levyExponent1D_eq`,
  `ProbabilityTheory.eq_of_levyExponentReal_eq`.
-/

public section

noncomputable section

/-! ### 1. Extensions of `PaperLib.Complex.continuousLog` for non-unit basepoint values -/

namespace Complex

open Filter Set Topology

section ContinuousLogExtensions

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [ContinuousSMul ℝ E]

/-- **Uniqueness of `PaperLib.Complex.continuousLog` for general non-vanishing basepoint
`f 0 ≠ 0`**: any continuous function `ψ : E → ℂ` satisfying `∀ x, Complex.exp (ψ x) = f x` and
`ψ 0 = Complex.log (f 0)` coincides with `PaperLib.Complex.continuousLog f`. -/
theorem continuousLog_eq_of_exp_eq {f ψ : E → ℂ} (hψ : Continuous ψ)
    (hexp : ∀ x, exp (ψ x) = f x) (hψ0 : ψ 0 = log (f 0)) :
    PaperLib.Complex.continuousLog f = ψ := by
  have hf : Continuous f := (continuous_exp.comp hψ).congr hexp
  have hne : ∀ x, f x ≠ 0 := fun x ↦ hexp x ▸ exp_ne_zero (ψ x)
  have hdlog : PaperLib.Complex.IsDistinguishedLog
      (fun y ↦ f y / f 0) (fun x ↦ ψ x - log (f 0)) :=
    PaperLib.Complex.isDistinguishedLog_iff.mpr
      ⟨hψ.sub continuous_const, sub_eq_zero.mpr hψ0, fun x ↦ by
        rw [exp_sub, hexp x, exp_log (hne 0)]⟩
  ext x
  rw [PaperLib.Complex.continuousLog_eq_log_zero_add hf hne x, hdlog.continuousLog_eq]
  ring

end ContinuousLogExtensions

section ContinuousLogHermitian

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [ContinuousNeg E] [Module ℝ E]
  [ContinuousSMul ℝ E]

/-- **Hermitian symmetry of `PaperLib.Complex.continuousLog` for positive real basepoint
`(f 0).re > 0`**: if `f : E → ℂ` is continuous, everywhere nonzero, satisfies
`f (-x) = starRingEnd ℂ (f x)` for all `x`, and has `0 < (f 0).re`, then
`PaperLib.Complex.continuousLog f (-x) = starRingEnd ℂ (PaperLib.Complex.continuousLog f x)`
for all `x`. -/
theorem continuousLog_neg_eq_conj_of_pos_re {f : E → ℂ} (hf : Continuous f)
    (hfne : ∀ x, f x ≠ 0) (hsym : ∀ x, f (-x) = starRingEnd ℂ (f x))
    (hpos : 0 < (f 0).re) (x : E) :
    PaperLib.Complex.continuousLog f (-x) =
      starRingEnd ℂ (PaperLib.Complex.continuousLog f x) := by
  have him : (f 0).im = 0 := by
    have h0 := congrArg im (hsym 0)
    rw [neg_zero, conj_im] at h0
    linarith
  have hconj0 : starRingEnd ℂ (f 0) = f 0 := (hsym 0).symm.trans (by rw [neg_zero])
  have hlog_conj : starRingEnd ℂ (log (f 0)) = log (f 0) := by
    rw [show f 0 = ((f 0).re : ℂ) from ext rfl him, ← ofReal_log hpos.le, conj_ofReal]
  let g : E → ℂ := fun y ↦ f y / f 0
  have hg : Continuous g := hf.div_const (f 0)
  have hg0 : g 0 = 1 := div_self (hfne 0)
  have hgne : ∀ y, g y ≠ 0 := fun y ↦ div_ne_zero (hfne y) (hfne 0)
  have hgsym : ∀ y, g (-y) = starRingEnd ℂ (g y) := fun y ↦ by
    simp only [g, hsym y, map_div₀, hconj0]
  rw [PaperLib.Complex.continuousLog_eq_log_zero_add hf hfne (-x),
    PaperLib.Complex.continuousLog_eq_log_zero_add hf hfne x,
    map_add, hlog_conj, PaperLib.Complex.continuousLog_neg_eq_conj hg hg0 hgne hgsym x]

end ContinuousLogHermitian

end Complex

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma integrable_exp_mul_I (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) ν :=
  Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

/-! ### 2. 1D Lévy-type exponent, `(min 1 x²)`-weighted measures, and uniqueness -/

section LevyExponent1D
/-- The 1D compensated Lévy–Khintchine kernel
$K_{1\mathrm{D}}(t, x) = e^{i t x} - 1 - \frac{i t x}{1 + x^2}$. -/
def levyKernel1D (t x : ℝ) : ℂ := Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
    (((t * x / (1 + x ^ 2) : ℝ) : ℂ) * Complex.I)

/-- Defining equation for `ProbabilityTheory.levyKernel1D`. -/
theorem levyKernel1D_def (t x : ℝ) : levyKernel1D t x =
    Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
      (((t * x / (1 + x ^ 2) : ℝ) : ℂ) * Complex.I) := by rw [levyKernel1D]

@[simp, grind =] theorem levyKernel1D_zero_left (x : ℝ) : levyKernel1D 0 x = 0 := by
  simp [levyKernel1D_def]

@[simp, grind =] theorem levyKernel1D_zero_right (t : ℝ) : levyKernel1D t 0 = 0 := by
  simp [levyKernel1D_def]

/-- Continuity of `levyKernel1D t` in `x : ℝ`. -/
theorem continuous_levyKernel1D (t : ℝ) : Continuous (levyKernel1D t) := by
  unfold levyKernel1D; fun_prop (disch := intro x; positivity)

/-- Embedding equivalence between `levyKernel1D` and `levyKhintchineKernel` on `ℝ^1`. -/
theorem levyKernel1D_eq_levyKhintchineKernel (t x : ℝ) : levyKernel1D t x =
    levyKhintchineKernel (EuclideanSpace.single (0 : Fin 1) t)
      (EuclideanSpace.single (0 : Fin 1) x) := by
  have hin : ⟪EuclideanSpace.single (0 : Fin 1) x, EuclideanSpace.single (0 : Fin 1) t⟫ = t * x :=
    by simp [EuclideanSpace.inner_single_left, mul_comm]
  rw [levyKernel1D_def, levyKhintchineKernel_def, hin, PiLp.norm_single, Real.norm_eq_abs, sq_abs]

/-- Uniform domination bound `‖levyKernel1D t x‖ ≤ (2 + |t| + 3 * t ^ 2) * min 1 (x ^ 2)`. -/
theorem norm_levyKernel1D_le (t x : ℝ) :
    ‖levyKernel1D t x‖ ≤ (2 + |t| + 3 * t ^ 2) * min (1 : ℝ) (x ^ 2) := by
  rw [levyKernel1D_eq_levyKhintchineKernel]
  simpa [PiLp.norm_single, Real.norm_eq_abs, sq_abs] using norm_levyKhintchineKernel_le
    (EuclideanSpace.single (0 : Fin 1) t) (EuclideanSpace.single (0 : Fin 1) x)

/-- Every real Lévy measure integrates `levyKernel1D t`. -/
theorem integrable_levyKernel1D {ν : Measure ℝ} (hν : IsLevyMeasure ν) (t : ℝ) :
    Integrable (levyKernel1D t) ν :=
  ((by simpa [Real.norm_eq_abs, sq_abs] using hν.integrable_min_one_norm_sq :
    Integrable (fun x : ℝ ↦ min (1 : ℝ) (x ^ 2)) ν).const_mul (2 + |t| + 3 * t ^ 2)).mono'
    (continuous_levyKernel1D t).aestronglyMeasurable (ae_of_all _ (norm_levyKernel1D_le t))

/-- Complex 1D Lévy-type characteristic exponent associated with complex drift `γ`, complex
quadratic coefficient `σSq`, and four real Lévy measures `(νp, νm, νip, νim)`. -/
def levyExponent1D (γ σSq : ℂ) (νp νm νip νim : Measure ℝ) (t : ℝ) : ℂ :=
  γ * (t : ℂ) * Complex.I - (1 / 2 : ℂ) * σSq * (t : ℂ) ^ 2 +
    ((∫ x, levyKernel1D t x ∂νp - ∫ x, levyKernel1D t x ∂νm) +
      Complex.I * (∫ x, levyKernel1D t x ∂νip - ∫ x, levyKernel1D t x ∂νim))

/-- Defining equation for `ProbabilityTheory.levyExponent1D`. -/
theorem levyExponent1D_def (γ σSq : ℂ) (νp νm νip νim : Measure ℝ) (t : ℝ) :
    levyExponent1D γ σSq νp νm νip νim t = γ * (t : ℂ) * Complex.I -
      (1 / 2 : ℂ) * σSq * (t : ℂ) ^ 2 + ((∫ x, levyKernel1D t x ∂νp - ∫ x, levyKernel1D t x ∂νm) +
        Complex.I * (∫ x, levyKernel1D t x ∂νip - ∫ x, levyKernel1D t x ∂νim)) := by
  rw [levyExponent1D]

@[simp, grind =] theorem levyExponent1D_zero (γ σSq : ℂ) (νp νm νip νim : Measure ℝ) :
    levyExponent1D γ σSq νp νm νip νim 0 = 0 := by simp [levyExponent1D_def]

/-- Real 1D Lévy–Khintchine characteristic exponent associated with `(γ, σSq, ν)`. -/
def levyExponentReal (γ σSq : ℝ) (ν : Measure ℝ) (t : ℝ) : ℂ :=
  levyExponent1D (γ : ℂ) (σSq : ℂ) ν 0 0 0 t

/-- Defining equation for `ProbabilityTheory.levyExponentReal`. -/
theorem levyExponentReal_def (γ σSq : ℝ) (ν : Measure ℝ) (t : ℝ) : levyExponentReal γ σSq ν t =
    (γ : ℂ) * (t : ℂ) * Complex.I - (1 / 2 : ℂ) * (σSq : ℂ) * (t : ℂ) ^ 2 +
      ∫ x, levyKernel1D t x ∂ν := by simp [levyExponentReal, levyExponent1D_def]

@[simp, grind =] theorem levyExponentReal_zero (γ σSq : ℝ) (ν : Measure ℝ) :
    levyExponentReal γ σSq ν 0 = 0 := by simp [levyExponentReal_def]

private theorem continuous_integral_levyKernel1D {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    Continuous fun t : ℝ ↦ ∫ x, levyKernel1D t x ∂ν := by
  have hmin : Integrable (fun x : ℝ ↦ min (1 : ℝ) (x ^ 2)) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using hν.integrable_min_one_norm_sq
  rw [continuous_iff_continuousAt]; intro t₀
  set R : ℝ := |t₀| + 1; set C : ℝ := 2 + R + 3 * R ^ 2
  refine MeasureTheory.continuousAt_of_dominated (bound := fun x ↦ C * min (1 : ℝ) (x ^ 2))
    (Eventually.of_forall fun t ↦ (integrable_levyKernel1D hν t).aestronglyMeasurable)
    (Filter.mem_of_superset (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦
      ae_of_all _ fun x ↦ (norm_levyKernel1D_le t x).trans <| by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have htR : |t| ≤ R := by linarith [abs_sub_abs_le_abs_sub t t₀]
        have hsq : t ^ 2 ≤ R ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) htR 2
        exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (le_min zero_le_one (sq_nonneg x)))
    (hmin.const_mul C) (ae_of_all _ fun x ↦ (by
      unfold levyKernel1D; fun_prop (disch := intro _; positivity) :
        Continuous fun t : ℝ ↦ levyKernel1D t x).continuousAt)

/-- Continuity of the complex 1D Lévy exponent `levyExponent1D`. -/
theorem continuous_levyExponent1D (γ σSq : ℂ) {νp νm νip νim : Measure ℝ}
    (hνp : IsLevyMeasure νp) (hνm : IsLevyMeasure νm) (hνip : IsLevyMeasure νip)
    (hνim : IsLevyMeasure νim) : Continuous (levyExponent1D γ σSq νp νm νip νim) := by
  unfold levyExponent1D
  have := continuous_integral_levyKernel1D hνp; have := continuous_integral_levyKernel1D hνm
  have := continuous_integral_levyKernel1D hνip; have := continuous_integral_levyKernel1D hνim
  fun_prop

/-- Continuity of the real 1D Lévy–Khintchine exponent `levyExponentReal`. -/
theorem continuous_levyExponentReal (γ σSq : ℝ) {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    Continuous (levyExponentReal γ σSq ν) :=
  continuous_levyExponent1D _ _ hν isLevyMeasure_zero isLevyMeasure_zero isLevyMeasure_zero

/-- Hermitian symmetry of the real 1D Lévy–Khintchine exponent. -/
theorem levyExponentReal_conj_neg (γ σSq : ℝ) (ν : Measure ℝ) (t : ℝ) :
    levyExponentReal γ σSq ν (-t) = star (levyExponentReal γ σSq ν t) := by
  simp only [levyExponentReal_def, Complex.ofReal_neg, Complex.star_def, map_add, map_sub,
    map_mul, map_div₀, map_one, map_pow, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofNat, neg_sq]
  have hint : ∫ x, levyKernel1D (-t) x ∂ν = starRingEnd ℂ (∫ x, levyKernel1D t x ∂ν) := by
    rw [← integral_conj]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [levyKernel1D_def, map_sub, map_one, map_mul, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
  rw [hint]; ring
end LevyExponent1D

section WeightedMeasureBridge
/-- The finite measure `(min 1 (x ^ 2)) • ν` obtained by weighting a real Lévy measure `ν`. -/
def levyWeightMeasure (ν : Measure ℝ) : Measure ℝ :=
  ν.withDensity (fun x : ℝ ↦ ENNReal.ofReal (min (1 : ℝ) (x ^ 2)))

/-- Defining equation for `ProbabilityTheory.levyWeightMeasure`. -/
theorem levyWeightMeasure_def (ν : Measure ℝ) :
    levyWeightMeasure ν = ν.withDensity (fun x : ℝ ↦ ENNReal.ofReal (min (1 : ℝ) (x ^ 2))) := by
  rw [levyWeightMeasure]

/-- Inverting `levyWeightMeasure`: weighting a measure `M` off `{0}` by `(min 1 (x ^ 2))⁻¹`. -/
def ofLevyWeightMeasure (M : Measure ℝ) : Measure ℝ :=
  (M.restrict ({0} : Set ℝ)ᶜ).withDensity (fun x : ℝ ↦ ENNReal.ofReal (min (1 : ℝ) (x ^ 2))⁻¹)

/-- Defining equation for `ProbabilityTheory.ofLevyWeightMeasure`. -/
theorem ofLevyWeightMeasure_def (M : Measure ℝ) : ofLevyWeightMeasure M =
    (M.restrict ({0} : Set ℝ)ᶜ).withDensity
      (fun x : ℝ ↦ ENNReal.ofReal (min (1 : ℝ) (x ^ 2))⁻¹) := by
  rw [ofLevyWeightMeasure]

/-- `levyWeightMeasure ν` assigns zero mass to `{0}`. -/
theorem levyWeightMeasure_singleton_zero (ν : Measure ℝ) : levyWeightMeasure ν {0} = 0 := by
  rw [levyWeightMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac]; simp

/-- `levyWeightMeasure ν` is a finite measure whenever `IsLevyMeasure ν`. -/
theorem isFiniteMeasure_levyWeightMeasure {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsFiniteMeasure (levyWeightMeasure ν) :=
  ⟨by rw [levyWeightMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simpa [Real.norm_eq_abs, sq_abs, min_comm] using hν.2⟩

/-- Every finite measure `M` induces a Lévy measure `ofLevyWeightMeasure M` on `ℝ`. -/
theorem isLevyMeasure_ofLevyWeightMeasure (M : Measure ℝ) [IsFiniteMeasure M] :
    IsLevyMeasure (ofLevyWeightMeasure M) := by
  refine ⟨by rw [ofLevyWeightMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
    Measure.restrict_restrict (measurableSet_singleton 0)]; simp, ?_⟩
  rw [ofLevyWeightMeasure_def, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine (lintegral_mono_ae ?_).trans_lt (by simp [measure_lt_top] :
    (∫⁻ _, (1 : ℝ≥0∞) ∂(M.restrict ({0} : Set ℝ)ᶜ)) < ∞)
  filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : ℝ)).compl] with x (hx : x ≠ 0)
  have hpos : 0 < min (1 : ℝ) (x ^ 2) := lt_min zero_lt_one (sq_pos_of_ne_zero hx)
  dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, sq_abs, min_comm (x ^ 2) 1,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

private lemma withDensity_mul_inv_self {μ : Measure ℝ} (h0 : μ {0} = 0) {w : ℝ → ℝ}
    (hw : Measurable w) (hw_pos : ∀ x : ℝ, x ≠ 0 → 0 < w x) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (w x)).withDensity
      (fun x ↦ ENNReal.ofReal (w x)⁻¹) = μ := by
  change (μ.withDensity fun x ↦ ENNReal.ofReal (w x)).withDensity
    (fun x ↦ ENNReal.ofReal (w⁻¹ x)) = μ
  rw [← MeasureTheory.withDensity_mul _ hw.ennreal_ofReal hw.inv.ennreal_ofReal]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) h0
  by_contra hne; have hpos := hw_pos x hne; apply hx
  dsimp only [Pi.mul_apply, Pi.one_apply, Pi.inv_apply]
  rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- `levyWeightMeasure` is a left-inverse to `ofLevyWeightMeasure` when `M {0} = 0`. -/
theorem levyWeightMeasure_ofLevyWeightMeasure {M : Measure ℝ} (h0 : M {0} = 0) :
    levyWeightMeasure (ofLevyWeightMeasure M) = M := by
  rw [levyWeightMeasure_def, ofLevyWeightMeasure_def,
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa)]
  simpa only [inv_inv] using withDensity_mul_inv_self h0 (w := fun x : ℝ ↦ (min (1 : ℝ) (x ^ 2))⁻¹)
    (by fun_prop) fun _ hx ↦ inv_pos.mpr (lt_min zero_lt_one (sq_pos_of_ne_zero hx))

/-- `ofLevyWeightMeasure` is a left-inverse to `levyWeightMeasure` on real Lévy measures. -/
theorem ofLevyWeightMeasure_levyWeightMeasure {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    ofLevyWeightMeasure (levyWeightMeasure ν) = ν := by
  rw [ofLevyWeightMeasure_def, Measure.restrict_eq_self_of_ae_mem
    (by rw [ae_iff]; simpa using levyWeightMeasure_singleton_zero ν), levyWeightMeasure_def]
  exact withDensity_mul_inv_self hν.measure_singleton_zero (by fun_prop)
    fun _ hx ↦ lt_min zero_lt_one (sq_pos_of_ne_zero hx)

/-- The `(min 1 x²)`-weighted finite `SignedMeasure ℝ` associated with `νp - νm`. -/
def levyWeightedSignedMeasure (νp νm : Measure ℝ) (hνp : IsLevyMeasure νp)
    (hνm : IsLevyMeasure νm) : SignedMeasure ℝ :=
  have := isFiniteMeasure_levyWeightMeasure hνp; have := isFiniteMeasure_levyWeightMeasure hνm
  (levyWeightMeasure νp).toSignedMeasure - (levyWeightMeasure νm).toSignedMeasure

/-- Defining equation for `ProbabilityTheory.levyWeightedSignedMeasure`. -/
theorem levyWeightedSignedMeasure_def (νp νm : Measure ℝ) (hνp : IsLevyMeasure νp)
    (hνm : IsLevyMeasure νm) :
    levyWeightedSignedMeasure νp νm hνp hνm =
      have := isFiniteMeasure_levyWeightMeasure hνp
      have := isFiniteMeasure_levyWeightMeasure hνm
      (levyWeightMeasure νp).toSignedMeasure - (levyWeightMeasure νm).toSignedMeasure := by
  rw [levyWeightedSignedMeasure]

/-- The `(min 1 x²)`-weighted finite `ComplexMeasure ℝ` associated with `(νp, νm, νip, νim)`. -/
def levyWeightedComplexMeasure (νp νm νip νim : Measure ℝ) (hνp : IsLevyMeasure νp)
    (hνm : IsLevyMeasure νm) (hνip : IsLevyMeasure νip) (hνim : IsLevyMeasure νim) :
    ComplexMeasure ℝ := (levyWeightedSignedMeasure νp νm hνp hνm).toComplexMeasure
    (levyWeightedSignedMeasure νip νim hνip hνim)

/-- Defining equation for `ProbabilityTheory.levyWeightedComplexMeasure`. -/
theorem levyWeightedComplexMeasure_def (νp νm νip νim : Measure ℝ) (hνp : IsLevyMeasure νp)
    (hνm : IsLevyMeasure νm) (hνip : IsLevyMeasure νip) (hνim : IsLevyMeasure νim) :
    levyWeightedComplexMeasure νp νm νip νim hνp hνm hνip hνim =
      (levyWeightedSignedMeasure νp νm hνp hνm).toComplexMeasure
        (levyWeightedSignedMeasure νip νim hνip hνim) := by
  rw [levyWeightedComplexMeasure]

/-- Equality of `levyWeightedSignedMeasure` is equivalent to `νp₁ + νm₂ = νm₁ + νp₂`. -/
theorem levyWeightedSignedMeasure_eq_iff {νp₁ νm₁ νp₂ νm₂ : Measure ℝ}
    (hp₁ : IsLevyMeasure νp₁) (hm₁ : IsLevyMeasure νm₁) (hp₂ : IsLevyMeasure νp₂)
    (hm₂ : IsLevyMeasure νm₂) :
    levyWeightedSignedMeasure νp₁ νm₁ hp₁ hm₁ = levyWeightedSignedMeasure νp₂ νm₂ hp₂ hm₂ ↔
      νp₁ + νm₂ = νm₁ + νp₂ := by
  let := isFiniteMeasure_levyWeightMeasure hp₁; let := isFiniteMeasure_levyWeightMeasure hm₁
  let := isFiniteMeasure_levyWeightMeasure hp₂; let := isFiniteMeasure_levyWeightMeasure hm₂
  simp only [levyWeightedSignedMeasure_def, sub_eq_sub_iff_add_eq_add,
    ← Measure.toSignedMeasure_add, Measure.toSignedMeasure_eq_toSignedMeasure_iff]
  have hw_add (a b : Measure ℝ) :
      levyWeightMeasure (a + b) = levyWeightMeasure a + levyWeightMeasure b := by
    simp [levyWeightMeasure_def, withDensity_add_measure]
  rw [← hw_add, ← hw_add]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_comm νm₁ νp₂]⟩
  have h1 := congrArg ofLevyWeightMeasure h
  rwa [ofLevyWeightMeasure_levyWeightMeasure (hp₁.add hm₂),
    ofLevyWeightMeasure_levyWeightMeasure (hp₂.add hm₁), add_comm νp₂ νm₁] at h1

/-- Equality of `levyWeightedComplexMeasure` is equivalent to balanced component equalities. -/
theorem levyWeightedComplexMeasure_eq_iff {νp₁ νm₁ νip₁ νim₁ νp₂ νm₂ νip₂ νim₂ : Measure ℝ}
    (hp₁ : IsLevyMeasure νp₁) (hm₁ : IsLevyMeasure νm₁) (hip₁ : IsLevyMeasure νip₁)
    (him₁ : IsLevyMeasure νim₁) (hp₂ : IsLevyMeasure νp₂) (hm₂ : IsLevyMeasure νm₂)
    (hip₂ : IsLevyMeasure νip₂) (him₂ : IsLevyMeasure νim₂) :
    levyWeightedComplexMeasure νp₁ νm₁ νip₁ νim₁ hp₁ hm₁ hip₁ him₁ =
        levyWeightedComplexMeasure νp₂ νm₂ νip₂ νim₂ hp₂ hm₂ hip₂ him₂ ↔
      νp₁ + νm₂ = νm₁ + νp₂ ∧ νip₁ + νim₂ = νim₁ + νip₂ := by
  rw [← ComplexMeasure.equivSignedMeasure.apply_eq_iff_eq]
  simp only [levyWeightedComplexMeasure_def, ComplexMeasure.equivSignedMeasure_apply,
    SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure, Prod.mk.injEq,
    levyWeightedSignedMeasure_eq_iff]

private lemma jordan_pos_neg_zero_of_apply_zero (s : SignedMeasure ℝ) (h0 : s {0} = 0) :
    s.toJordanDecomposition.posPart {0} = 0 ∧ s.toJordanDecomposition.negPart {0} = 0 := by
  obtain ⟨S, -, -, -, hpos, hneg⟩ := s.toJordanDecomposition.exists_compl_positive_negative
  have hsub := s.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton 0)
  rw [h0] at hsub
  have hre : s.toJordanDecomposition.posPart.real {0} =
      s.toJordanDecomposition.negPart.real {0} := by linarith
  by_cases h0S : (0 : ℝ) ∈ S
  · have hp0 : s.toJordanDecomposition.posPart {0} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr h0S)).trans_eq hpos) bot_le
    rw [measureReal_def, measureReal_def, hp0, ENNReal.toReal_zero, eq_comm,
      ENNReal.toReal_eq_zero_iff] at hre
    exact ⟨hp0, hre.resolve_right (measure_ne_top _ _)⟩
  · have hn0 : s.toJordanDecomposition.negPart {0} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr h0S)).trans_eq hneg) bot_le
    rw [measureReal_def, measureReal_def, hn0, ENNReal.toReal_zero,
      ENNReal.toReal_eq_zero_iff] at hre
    exact ⟨hre.resolve_right (measure_ne_top _ _), hn0⟩

/-- Every `ComplexMeasure ℝ` with zero mass at `{0}` is represented via `(min 1 x²)` weighting by
a 4-tuple of real Lévy measures. -/
theorem exists_isLevyMeasure_levyWeightedComplexMeasure_eq (C : ComplexMeasure ℝ)
    (h0 : C {0} = 0) : ∃ (νp νm νip νim : Measure ℝ) (hp : IsLevyMeasure νp) (hm : IsLevyMeasure νm)
      (hip : IsLevyMeasure νip) (him : IsLevyMeasure νim),
      levyWeightedComplexMeasure νp νm νip νim hp hm hip him = C := by
  obtain ⟨hrp, hrm⟩ := jordan_pos_neg_zero_of_apply_zero (ComplexMeasure.re C)
    (by change Complex.reCLM (C {0}) = 0; rw [h0, map_zero])
  obtain ⟨hip, him⟩ := jordan_pos_neg_zero_of_apply_zero (ComplexMeasure.im C)
    (by change Complex.imCLM (C {0}) = 0; rw [h0, map_zero])
  let jre := (ComplexMeasure.re C).toJordanDecomposition
  let jim := (ComplexMeasure.im C).toJordanDecomposition
  refine ⟨ofLevyWeightMeasure jre.posPart, ofLevyWeightMeasure jre.negPart,
    ofLevyWeightMeasure jim.posPart, ofLevyWeightMeasure jim.negPart,
    isLevyMeasure_ofLevyWeightMeasure _, isLevyMeasure_ofLevyWeightMeasure _,
    isLevyMeasure_ofLevyWeightMeasure _, isLevyMeasure_ofLevyWeightMeasure _, ?_⟩
  have hbridge (M : Measure ℝ) [IsFiniteMeasure M] (hM : M {0} = 0) (s : Set ℝ) :
      let := isFiniteMeasure_levyWeightMeasure (isLevyMeasure_ofLevyWeightMeasure M)
      (levyWeightMeasure (ofLevyWeightMeasure M)).toSignedMeasure s = M.toSignedMeasure s := by
    simp [Measure.toSignedMeasure_apply, levyWeightMeasure_ofLevyWeightMeasure hM]
  rw [← ComplexMeasure.equivSignedMeasure.apply_eq_iff_eq,
    ComplexMeasure.equivSignedMeasure_apply, ComplexMeasure.equivSignedMeasure_apply]; ext1
  · rw [levyWeightedComplexMeasure_def, SignedMeasure.re_toComplexMeasure,
      ← SignedMeasure.toSignedMeasure_toJordanDecomposition (ComplexMeasure.re C)]
    ext s _; simp only [levyWeightedSignedMeasure_def, sub_apply]
    exact congrArg₂ (· - ·) (hbridge jre.posPart hrp s) (hbridge jre.negPart hrm s)
  · rw [levyWeightedComplexMeasure_def, SignedMeasure.im_toComplexMeasure,
      ← SignedMeasure.toSignedMeasure_toJordanDecomposition (ComplexMeasure.im C)]
    ext s _; simp only [levyWeightedSignedMeasure_def, sub_apply]
    exact congrArg₂ (· - ·) (hbridge jim.posPart hip s) (hbridge jim.negPart him s)
end WeightedMeasureBridge

section LevyExponentUniqueness
/-- Uniform bound `‖levyKernel1D t x‖ ≤ 2 + |t|`. -/
theorem norm_levyKernel1D_le_two_add (t x : ℝ) : ‖levyKernel1D t x‖ ≤ 2 + |t| := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  have hxle : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), abs_nonneg x, sq_abs x]
  rw [levyKernel1D_def]
  have h2 : ‖(((t * x / (1 + x ^ 2) : ℝ) : ℂ) * Complex.I)‖ ≤ |t| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos hden, abs_mul, div_le_iff₀ hden]
    exact mul_le_mul_of_nonneg_left hxle (abs_nonneg t)
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (by rw [Complex.norm_exp_ofReal_mul_I, norm_one])) h2)).trans_eq (by ring)

private lemma tendsto_integral_levyKernel1D_div_sq {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    Tendsto (fun t : ℝ ↦ (∫ x, levyKernel1D t x ∂ν) / ((t : ℂ) ^ 2)) atTop (𝓝 0) := by
  have hmin : Integrable (fun x : ℝ ↦ min (1 : ℝ) (x ^ 2)) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using hν.integrable_min_one_norm_sq
  have heq : (fun t : ℝ ↦ (∫ x, levyKernel1D t x ∂ν) / ((t : ℂ) ^ 2)) =
      fun t : ℝ ↦ ∫ x, levyKernel1D t x / ((t : ℂ) ^ 2) ∂ν :=
    funext fun t ↦ (integral_div ((t : ℂ) ^ 2) _).symm
  rw [heq, ← integral_zero ℝ ℂ (μ := ν)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ 6 * min (1 : ℝ) (x ^ 2))
    (Eventually.of_forall fun t ↦
      ((integrable_levyKernel1D hν t).div_const _).aestronglyMeasurable)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ae_of_all _ fun x ↦ ?_⟩) (hmin.const_mul 6)
    (ae_of_all _ fun x ↦ ?_)
  · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht),
      div_le_iff₀ (by positivity)]
    refine (norm_levyKernel1D_le t x).trans ?_; rw [abs_of_nonneg (zero_le_one.trans ht)]
    have hcoeff : 2 + t + 3 * t ^ 2 ≤ 6 * t ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hcoeff (le_min zero_le_one (sq_nonneg x))).trans_eq (by ring)
  · have hlim : Tendsto (fun t : ℝ ↦ (2 * t⁻¹ + 1) * t⁻¹) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds : Tendsto _ _ (𝓝 (2 : ℝ))).mul
        tendsto_inv_atTop_zero).add tendsto_const_nhds).mul tendsto_inv_atTop_zero
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩) hlim
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (div_le_div_of_nonneg_right
      (by simpa [abs_of_nonneg ht0.le] using norm_levyKernel1D_le_two_add t x)
      (sq_nonneg t)).trans (by rw [div_le_iff₀ (sq_pos_of_pos ht0)]; field_simp [ht0.ne']; linarith)

/-- Asymptotic extraction of `σSq`: `levyExponent1D ... t / t² → -σSq / 2` as `t → ∞`. -/
theorem tendsto_levyExponent1D_div_sq (γ σSq : ℂ) {νp νm νip νim : Measure ℝ}
    (hνp : IsLevyMeasure νp) (hνm : IsLevyMeasure νm) (hνip : IsLevyMeasure νip)
    (hνim : IsLevyMeasure νim) :
    Tendsto (fun t : ℝ ↦ levyExponent1D γ σSq νp νm νip νim t / ((t : ℂ) ^ 2))
      atTop (𝓝 (-σSq / 2)) := by
  have h1 : Tendsto (fun t : ℝ ↦ γ * (t : ℂ) * Complex.I / ((t : ℂ) ^ 2)) atTop (𝓝 0) := by
    have h1' : Tendsto (fun t : ℝ ↦ γ * Complex.I * ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := γ * Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero)
    refine h1'.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr (by linarith : t ≠ 0)]
  have h2 : Tendsto (fun t : ℝ ↦ -((1 / 2 : ℂ) * σSq * (t : ℂ) ^ 2) / ((t : ℂ) ^ 2))
      atTop (𝓝 (-σSq / 2)) := tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ by
      field_simp [Complex.ofReal_ne_zero.mpr (by linarith : t ≠ 0)]⟩)
  have h3 := ((tendsto_integral_levyKernel1D_div_sq hνp).sub
      (tendsto_integral_levyKernel1D_div_sq hνm)).add ((tendsto_const_nhds (x := Complex.I)).mul
      ((tendsto_integral_levyKernel1D_div_sq hνip).sub (tendsto_integral_levyKernel1D_div_sq hνim)))
  simpa using ((h1.add h2).add h3).congr (fun t ↦ by dsimp only [levyExponent1D]; ring)

/-- The finite measure `(4 * sin²(h x / 2)) • ν` appearing in the second difference `Δ_h²`. -/
def secondDiffMeasure (ν : Measure ℝ) (h : ℝ) : Measure ℝ :=
  ν.withDensity (fun x : ℝ ↦ ENNReal.ofReal (4 * Real.sin (h * x / 2) ^ 2))

/-- Defining equation for `ProbabilityTheory.secondDiffMeasure`. -/
theorem secondDiffMeasure_def (ν : Measure ℝ) (h : ℝ) : secondDiffMeasure ν h =
    ν.withDensity (fun x : ℝ ↦ ENNReal.ofReal (4 * Real.sin (h * x / 2) ^ 2)) := by
  rw [secondDiffMeasure]

/-- `secondDiffMeasure ν h` is a finite measure whenever `IsLevyMeasure ν`. -/
theorem isFiniteMeasure_secondDiffMeasure {ν : Measure ℝ} (hν : IsLevyMeasure ν) (h : ℝ) :
    IsFiniteMeasure (secondDiffMeasure ν h) := by
  have hmin : Integrable (fun x : ℝ ↦ min (1 : ℝ) (x ^ 2)) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using hν.integrable_min_one_norm_sq
  refine ⟨?_⟩
  rw [secondDiffMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle (x : ℝ) : 4 * Real.sin (h * x / 2) ^ 2 ≤ max 4 (h ^ 2) * min (1 : ℝ) (x ^ 2) := by
    rcases le_total 1 (x ^ 2) with hx | hx
    · rw [min_eq_left hx]; exact (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _)
        (by norm_num)).trans (by gcongr; exact le_max_left _ _)
    · rw [min_eq_right hx]
      exact (mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (by norm_num)).trans
        ((by ring : 4 * (h * x / 2) ^ 2 = h ^ 2 * x ^ 2).trans_le
          (by gcongr; exact le_max_right _ _))
  have hfin := (hmin.const_mul (max 4 (h ^ 2))).hasFiniteIntegral; rw [HasFiniteIntegral] at hfin
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle x)).trans_lt ?_
  rwa [lintegral_congr_ae (ae_of_all _ fun x ↦ (Real.eNorm_eq_ofReal (mul_nonneg
    (le_trans zero_le_four (le_max_left _ _)) (le_min zero_le_one (sq_nonneg x)))).symm)]

private lemma secondDiff_levyKernel1D (t h x : ℝ) :
    levyKernel1D (t + h) x - 2 * levyKernel1D t x + levyKernel1D (t - h) x =
      -(((4 * Real.sin (h * x / 2) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by
  have h1 : Complex.exp ((((t + h) * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) * Complex.exp (((h * x : ℝ) : ℂ) * Complex.I) :=
    by rw [← Complex.exp_add]; push_cast; ring_nf
  have h2 : Complex.exp ((((t - h) * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(h * x) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have hcos : Complex.exp (((h * x : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((-(h * x) : ℝ) : ℂ) * Complex.I) = 2 * ((Real.cos (h * x) : ℝ) : ℂ) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsin : 4 * Real.sin (h * x / 2) ^ 2 = 2 - 2 * Real.cos (h * x) := by
    have := Real.sin_sq_eq_half_sub (h * x / 2)
    rw [show 2 * (h * x / 2) = h * x by ring] at this; linarith
  simp only [levyKernel1D_def, h1, h2]
  calc _ = Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((h * x : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-(h * x) : ℝ) : ℂ) * Complex.I) - 2) := by push_cast; ring
    _ = _ := by rw [hcos, hsin]; push_cast; ring

private lemma integral_secondDiff_levyKernel1D {ν : Measure ℝ} (hν : IsLevyMeasure ν) (t h : ℝ) :
    (∫ x, levyKernel1D (t + h) x ∂ν) - 2 * (∫ x, levyKernel1D t x ∂ν) +
        (∫ x, levyKernel1D (t - h) x ∂ν) = -charFun (secondDiffMeasure ν h) t := by
  have hi1 := integrable_levyKernel1D hν (t + h)
  have hi2 := (integrable_levyKernel1D hν t).const_mul 2
  have hi3 := integrable_levyKernel1D hν (t - h)
  rw [← integral_const_mul 2 (levyKernel1D t), ← integral_sub hi1 hi2,
    ← integral_add (f := fun x ↦ levyKernel1D (t + h) x - 2 * levyKernel1D t x) (hi1.sub hi2) hi3]
  simp_rw [secondDiff_levyKernel1D, neg_mul, integral_neg, charFun_apply_real,
    secondDiffMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (f := fun x ↦ ENNReal.ofReal (4 * Real.sin (h * x / 2) ^ 2)) (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]; push_cast; ring

/-- **Second-difference formula** for `levyExponent1D`. -/
theorem secondDiff_levyExponent1D (γ σSq : ℂ) {νp νm νip νim : Measure ℝ}
    (hνp : IsLevyMeasure νp) (hνm : IsLevyMeasure νm) (hνip : IsLevyMeasure νip)
    (hνim : IsLevyMeasure νim) (h t : ℝ) :
    levyExponent1D γ σSq νp νm νip νim (t + h) - 2 * levyExponent1D γ σSq νp νm νip νim t +
        levyExponent1D γ σSq νp νm νip νim (t - h) = -σSq * (h : ℂ) ^ 2 -
        ((charFun (secondDiffMeasure νp h) t - charFun (secondDiffMeasure νm h) t) + Complex.I *
            (charFun (secondDiffMeasure νip h) t - charFun (secondDiffMeasure νim h) t)) := by
  simp only [levyExponent1D_def]
  linear_combination (norm := (push_cast; ring)) integral_secondDiff_levyKernel1D hνp t h -
    integral_secondDiff_levyKernel1D hνm t h +
    Complex.I * (integral_secondDiff_levyKernel1D hνip t h -
      integral_secondDiff_levyKernel1D hνim t h)

private lemma charFun_add_finite (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (t : ℝ) : charFun (μ₁ + μ₂) t = charFun μ₁ t + charFun μ₂ t := by
  have hi (m : Measure ℝ) [IsFiniteMeasure m] :
      Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) m := by
    simpa [mul_assoc] using integrable_exp_mul_I m t
  simpa only [charFun_apply_real] using integral_add_measure (hi μ₁) (hi μ₂)

private lemma eq_of_secondDiff_charFun_eq {μp₁ μm₁ μip₁ μim₁ μp₂ μm₂ μip₂ μim₂ : Measure ℝ}
    [IsFiniteMeasure μp₁] [IsFiniteMeasure μm₁] [IsFiniteMeasure μip₁] [IsFiniteMeasure μim₁]
    [IsFiniteMeasure μp₂] [IsFiniteMeasure μm₂] [IsFiniteMeasure μip₂] [IsFiniteMeasure μim₂]
    (heq : ∀ t : ℝ,
      (charFun μp₁ t - charFun μm₁ t) + Complex.I * (charFun μip₁ t - charFun μim₁ t) =
      (charFun μp₂ t - charFun μm₂ t) + Complex.I * (charFun μip₂ t - charFun μim₂ t)) :
    μp₁ + μm₂ = μm₁ + μp₂ ∧ μip₁ + μim₂ = μim₁ + μip₂ := by
  let R (t : ℝ) : ℂ := charFun (μp₁ + μm₂) t - charFun (μm₁ + μp₂) t
  let J (t : ℝ) : ℂ := charFun (μip₁ + μim₂) t - charFun (μim₁ + μip₂) t
  have hRJ (t : ℝ) : R t + Complex.I * J t = 0 := by
    dsimp only [R, J]; simp only [charFun_add_finite]; linear_combination heq t
  have hRJ_conj (t : ℝ) : R t - Complex.I * J t = 0 := by
    have hneg := congrArg (starRingEnd ℂ) (hRJ (-t))
    simp only [map_add, map_mul, Complex.conj_I, map_zero, R, J, map_sub, charFun_neg,
      starRingEnd_self_apply] at hneg
    linear_combination hneg
  exact ⟨Measure.ext_of_charFun (funext fun t ↦ sub_eq_zero.mp (by
      change R t = 0; linear_combination (hRJ t + hRJ_conj t) / 2)),
    Measure.ext_of_charFun (funext fun t ↦ sub_eq_zero.mp (by
      change J t = 0
      exact (mul_eq_zero.mp (by linear_combination (hRJ t - hRJ_conj t) / 2)).resolve_left
        Complex.I_ne_zero))⟩

private lemma eq_of_secondDiffMeasure_eq {ν₁ ν₂ : Measure ℝ} (hν₁ : IsLevyMeasure ν₁)
    (hν₂ : IsLevyMeasure ν₂) (h1 : secondDiffMeasure ν₁ 1 = secondDiffMeasure ν₂ 1)
    (h2 : secondDiffMeasure ν₁ (Real.sqrt 2) = secondDiffMeasure ν₂ (Real.sqrt 2)) :
    ν₁ = ν₂ := by
  let w (x : ℝ) : ℝ := 4 * Real.sin (1 * x / 2) ^ 2 + 4 * Real.sin (Real.sqrt 2 * x / 2) ^ 2
  have hw_pos : ∀ x : ℝ, x ≠ 0 → 0 < w x := fun x hx ↦ by
    refine lt_of_le_of_ne (by dsimp [w]; positivity) (fun h0 ↦ ?_)
    have hsin1 : Real.sin (1 * x / 2) = 0 := sq_eq_zero_iff.mp (by
      dsimp [w] at h0; nlinarith [sq_nonneg (Real.sin (1 * x / 2)),
        sq_nonneg (Real.sin (Real.sqrt 2 * x / 2))])
    have hsin2 : Real.sin (Real.sqrt 2 * x / 2) = 0 := sq_eq_zero_iff.mp (by
      dsimp [w] at h0; nlinarith [sq_nonneg (Real.sin (1 * x / 2)),
        sq_nonneg (Real.sin (Real.sqrt 2 * x / 2))])
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin1
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin2
    have hk0 : k ≠ 0 := by rintro rfl; apply hx; simp at hk; linarith
    rw [show x = 2 * (k : ℝ) * Real.pi by linarith] at hm
    exact irrational_sqrt_two.ne_rat (m / k) (by
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
      push_cast; field_simp [hk', Real.pi_ne_zero] at hm ⊢; linarith)
  have hsum : ν₁.withDensity (fun x ↦ ENNReal.ofReal (w x)) =
      ν₂.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
    have heq (ν : Measure ℝ) : ν.withDensity (fun x ↦ ENNReal.ofReal (w x)) =
          secondDiffMeasure ν 1 + secondDiffMeasure ν (Real.sqrt 2) := by
      simp only [secondDiffMeasure_def, w]; rw [← withDensity_add_right _ (by fun_prop)]
      exact withDensity_congr_ae (ae_of_all _ fun x ↦ ENNReal.ofReal_add (by positivity)
        (by positivity))
    rw [heq ν₁, heq ν₂, h1, h2]
  have hinv := congrArg (fun m : Measure ℝ ↦ m.withDensity fun x ↦ ENNReal.ofReal (w x)⁻¹) hsum
  rwa [withDensity_mul_inv_self hν₁.measure_singleton_zero (by fun_prop) hw_pos,
    withDensity_mul_inv_self hν₂.measure_singleton_zero (by fun_prop) hw_pos] at hinv

/-- **Uniqueness of complex 1D Lévy-type representations**: if two complex 1D Lévy exponents
agree pointwise on `ℝ`, drifts, quadratic coefficients, and balanced spectral measures agree. -/
theorem eq_of_levyExponent1D_eq {γ₁ γ₂ σSq₁ σSq₂ : ℂ}
    {νp₁ νm₁ νip₁ νim₁ νp₂ νm₂ νip₂ νim₂ : Measure ℝ}
    (hp₁ : IsLevyMeasure νp₁) (hm₁ : IsLevyMeasure νm₁) (hip₁ : IsLevyMeasure νip₁)
    (him₁ : IsLevyMeasure νim₁) (hp₂ : IsLevyMeasure νp₂) (hm₂ : IsLevyMeasure νm₂)
    (hip₂ : IsLevyMeasure νip₂) (him₂ : IsLevyMeasure νim₂)
    (heq : levyExponent1D γ₁ σSq₁ νp₁ νm₁ νip₁ νim₁ = levyExponent1D γ₂ σSq₂ νp₂ νm₂ νip₂ νim₂) :
    γ₁ = γ₂ ∧ σSq₁ = σSq₂ ∧ νp₁ + νm₂ = νm₁ + νp₂ ∧ νip₁ + νim₂ = νim₁ + νip₂ := by
  have hσ : σSq₁ = σSq₂ := by
    have hσ_lim := tendsto_nhds_unique (tendsto_levyExponent1D_div_sq γ₁ σSq₁ hp₁ hm₁ hip₁ him₁)
      ((tendsto_levyExponent1D_div_sq γ₂ σSq₂ hp₂ hm₂ hip₂ him₂).congr (fun t ↦ by rw [heq]))
    linear_combination -2 * hσ_lim
  have hsd_eq (h : ℝ) : secondDiffMeasure νp₁ h + secondDiffMeasure νm₂ h =
          secondDiffMeasure νm₁ h + secondDiffMeasure νp₂ h ∧
        secondDiffMeasure νip₁ h + secondDiffMeasure νim₂ h =
          secondDiffMeasure νim₁ h + secondDiffMeasure νip₂ h := by
    let := isFiniteMeasure_secondDiffMeasure hp₁ h; let := isFiniteMeasure_secondDiffMeasure hm₁ h
    let := isFiniteMeasure_secondDiffMeasure hip₁ h; let := isFiniteMeasure_secondDiffMeasure him₁ h
    let := isFiniteMeasure_secondDiffMeasure hp₂ h; let := isFiniteMeasure_secondDiffMeasure hm₂ h
    let := isFiniteMeasure_secondDiffMeasure hip₂ h; let := isFiniteMeasure_secondDiffMeasure him₂ h
    refine eq_of_secondDiff_charFun_eq fun t ↦ ?_
    have h1 := secondDiff_levyExponent1D γ₁ σSq₁ hp₁ hm₁ hip₁ him₁ h t
    have h2 := secondDiff_levyExponent1D γ₂ σSq₂ hp₂ hm₂ hip₂ him₂ h t
    rw [heq] at h1; rw [hσ] at h1; linear_combination h1 - h2
  have hsd_add (νa νb : Measure ℝ) (h : ℝ) :
      secondDiffMeasure (νa + νb) h = secondDiffMeasure νa h + secondDiffMeasure νb h := by
    simp [secondDiffMeasure_def, withDensity_add_measure]
  have hre_ν : νp₁ + νm₂ = νm₁ + νp₂ := eq_of_secondDiffMeasure_eq (hp₁.add hm₂) (hm₁.add hp₂)
    (by rw [hsd_add, hsd_add]; exact (hsd_eq 1).1)
    (by rw [hsd_add, hsd_add]; exact (hsd_eq (Real.sqrt 2)).1)
  have him_ν : νip₁ + νim₂ = νim₁ + νip₂ := eq_of_secondDiffMeasure_eq (hip₁.add him₂)
    (him₁.add hip₂) (by rw [hsd_add, hsd_add]; exact (hsd_eq 1).2)
    (by rw [hsd_add, hsd_add]; exact (hsd_eq (Real.sqrt 2)).2)
  have hγ : γ₁ = γ₂ := by
    have h1 := congrFun heq 1
    have hint_diff {a₁ b₁ a₂ b₂ : Measure ℝ} (ha₁ : IsLevyMeasure a₁) (hb₁ : IsLevyMeasure b₁)
        (ha₂ : IsLevyMeasure a₂) (hb₂ : IsLevyMeasure b₂) (hab : a₁ + b₂ = b₁ + a₂) :
        (∫ x, levyKernel1D 1 x ∂a₁) - (∫ x, levyKernel1D 1 x ∂b₁) =
          (∫ x, levyKernel1D 1 x ∂a₂) - (∫ x, levyKernel1D 1 x ∂b₂) := by
      have hi := congrArg (fun m : Measure ℝ ↦ ∫ x, levyKernel1D 1 x ∂m) hab
      rw [integral_add_measure (integrable_levyKernel1D ha₁ 1) (integrable_levyKernel1D hb₂ 1),
        integral_add_measure (integrable_levyKernel1D hb₁ 1)
          (integrable_levyKernel1D ha₂ 1)] at hi
      linear_combination hi
    simp only [levyExponent1D_def, Complex.ofReal_one, mul_one, one_pow, hσ] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination h1 - hint_diff hp₁ hm₁ hp₂ hm₂ hre_ν -
        Complex.I * hint_diff hip₁ him₁ hip₂ him₂ him_ν)).resolve_right Complex.I_ne_zero)
  exact ⟨hγ, hσ, hre_ν, him_ν⟩

/-- Corollary of `eq_of_levyExponent1D_eq` in terms of `levyWeightedComplexMeasure`. -/
theorem eq_weightedComplexMeasure_of_levyExponent1D_eq {γ₁ γ₂ σSq₁ σSq₂ : ℂ}
    {νp₁ νm₁ νip₁ νim₁ νp₂ νm₂ νip₂ νim₂ : Measure ℝ}
    (hp₁ : IsLevyMeasure νp₁) (hm₁ : IsLevyMeasure νm₁) (hip₁ : IsLevyMeasure νip₁)
    (him₁ : IsLevyMeasure νim₁) (hp₂ : IsLevyMeasure νp₂) (hm₂ : IsLevyMeasure νm₂)
    (hip₂ : IsLevyMeasure νip₂) (him₂ : IsLevyMeasure νim₂)
    (heq : levyExponent1D γ₁ σSq₁ νp₁ νm₁ νip₁ νim₁ = levyExponent1D γ₂ σSq₂ νp₂ νm₂ νip₂ νim₂) :
    γ₁ = γ₂ ∧ σSq₁ = σSq₂ ∧ levyWeightedComplexMeasure νp₁ νm₁ νip₁ νim₁ hp₁ hm₁ hip₁ him₁ =
        levyWeightedComplexMeasure νp₂ νm₂ νip₂ νim₂ hp₂ hm₂ hip₂ him₂ := by
  obtain ⟨hγ, hσ, hre, him⟩ := eq_of_levyExponent1D_eq hp₁ hm₁ hip₁ him₁ hp₂ hm₂ hip₂ him₂ heq
  exact ⟨hγ, hσ, (levyWeightedComplexMeasure_eq_iff hp₁ hm₁ hip₁ him₁ hp₂ hm₂ hip₂ him₂).mpr
    ⟨hre, him⟩⟩

/-- **Uniqueness of real 1D Lévy–Khintchine exponents**: equality of `levyExponentReal` forces
`(γ₁, σSq₁, ν₁) = (γ₂, σSq₂, ν₂)`. -/
theorem eq_of_levyExponentReal_eq {γ₁ γ₂ σSq₁ σSq₂ : ℝ} {ν₁ ν₂ : Measure ℝ}
    (hν₁ : IsLevyMeasure ν₁) (hν₂ : IsLevyMeasure ν₂)
    (heq : levyExponentReal γ₁ σSq₁ ν₁ = levyExponentReal γ₂ σSq₂ ν₂) :
    γ₁ = γ₂ ∧ σSq₁ = σSq₂ ∧ ν₁ = ν₂ := by
  obtain ⟨hγ, hσ, hν, -⟩ := eq_of_levyExponent1D_eq hν₁ isLevyMeasure_zero isLevyMeasure_zero
    isLevyMeasure_zero hν₂ isLevyMeasure_zero isLevyMeasure_zero isLevyMeasure_zero heq
  exact ⟨Complex.ofReal_injective hγ, Complex.ofReal_injective hσ, by simpa using hν⟩
end LevyExponentUniqueness

end ProbabilityTheory
