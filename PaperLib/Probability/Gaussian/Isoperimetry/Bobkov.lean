module

public import PaperLib.Probability.Gaussian.Isoperimetry.Profile
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Bobkov's Gaussian Functional Isoperimetric Inequality

This module (`PaperLib.Probability.Gaussian.Isoperimetry.Bobkov`) proves **Bobkov's Gaussian
functional isoperimetric inequality** on `ℝ` and on finite-dimensional real inner product spaces
equipped with `ProbabilityTheory.stdGaussian E`:

1. **One-dimensional Bobkov inequality**
   (`PaperLib.ProbabilityTheory.bobkov_gaussianReal_zero_one`): proved via the Bakry–Ledoux Mehler
   rotation interpolation `rotInterp θ f x = ∫ y, f (cos θ * x + sin θ * y) ∂gaussianReal 0 1` on
   `[0, π / 2]`, differentiation under the integral sign, one-dimensional Gaussian integration by
   parts, and the profile differential identity `I(v) * I''(v) = -1` from
   `PaperLib.Probability.Gaussian.Isoperimetry.Profile`.
2. **Vectorial `ℓ²` integral Minkowski inequality**
   (`PaperLib.ProbabilityTheory.l2_minkowski_integral`): deduced directly from Bochner's triangle
   inequality `norm_integral_le_integral_norm` on `EuclideanSpace ℝ (Option (Fin n))`.
3. **Multivariate tensorization and Euclidean spaces**: proved by induction on `n : ℕ` for
   `Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)`
   (`PaperLib.ProbabilityTheory.bobkov_pi_gaussianReal_zero_one`) using coordinate peeling via
   `Fin.cons` and `PaperLib.ProbabilityTheory.l2_minkowski_integral`, transported along
   `stdOrthonormalBasis ℝ E` to `PaperLib.ProbabilityTheory.bobkov_stdGaussian`, and extended from
   `[δ, 1 - δ]` to `[0, 1]`-valued smooth bounded-derivative functions in
   `PaperLib.ProbabilityTheory.bobkov_stdGaussian_of_mem_Icc`.
4. **Concrete non-vacuity and equality checks**: constant `1 / 2` attains equality in 1D, and the
   non-constant smooth function `x ↦ 1 / 2 + Real.sin x / 4` satisfies all hypotheses on `ℝ`.

## Main results

- `PaperLib.ProbabilityTheory.bobkov_gaussianReal_zero_one`: 1D Bobkov functional inequality for
  bounded `C³` functions into `[δ, 1 - δ]` (`0 < δ < 1 / 2`).
- `PaperLib.ProbabilityTheory.l2_minkowski_integral`: vectorial `ℓ²` Minkowski inequality for
  Bochner integrals.
- `PaperLib.ProbabilityTheory.bobkov_pi_gaussianReal_zero_one`: `n`-dimensional Bobkov functional
  inequality on `Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)`.
- `PaperLib.ProbabilityTheory.bobkov_stdGaussian`: Bobkov functional inequality on any
  finite-dimensional real inner product space `E` equipped with `stdGaussian E` for `[δ, 1 - δ]`-
  valued `C³` functions with uniformly bounded derivatives of orders `1, 2, 3`.
- `PaperLib.ProbabilityTheory.bobkov_stdGaussian_of_mem_Icc`: extension of
  `PaperLib.ProbabilityTheory.bobkov_stdGaussian` to `[0, 1]`-valued `C³` functions with uniformly
  bounded derivatives of orders `1, 2, 3`.
- `PaperLib.ProbabilityTheory.bobkov_gaussianReal_zero_one_const_half`,
  `PaperLib.ProbabilityTheory.bobkov_gaussianReal_zero_one_sin`: concrete equality and non-constant
  non-vacuity checks on `ℝ`.

## References

- Michel Ledoux, *The Concentration of Measure Phenomenon*, American Mathematical Society, 2005,
  doi:10.1090/surv/089.
- Vladimir Bogachev, *Gaussian Measures*, American Mathematical Society, 1998,
  doi:10.1090/surv/062.
- S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*, The Annals of Probability 25 (1997), 206–214,
  doi:10.1214/aop/1024404285.
- S. Bobkov, *A Functional Form of the Isoperimetric Inequality for the Gaussian Measure*,
  Journal of Functional Analysis 135 (1996), 39–49, doi:10.1006/jfan.1996.0002.
- E. A. Carlen and C. Kerce, *On the cases of equality in Bobkov's inequality and Gaussian
  rearrangement*, Calculus of Variations and Partial Differential Equations 13 (2001), 1–18,
  doi:10.1007/pl00009921.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology ContDiff

namespace PaperLib.ProbabilityTheory

/-! ### 1. Rotation Interpolation and the 1D Bobkov Inequality -/

section OneDimBobkov

private lemma sqrt_sq_add_sq_le (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| :=
  Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]⟩

private def rotInterp (θ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, g (Real.cos θ * x + Real.sin θ * y) ∂gaussianReal 0 1

private lemma integrable_rotInterp_arg {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g)
    (hM : ∀ z, |g z| ≤ M) (θ x : ℝ) :
    Integrable (fun y ↦ g (Real.cos θ * x + Real.sin θ * y)) (gaussianReal 0 1) :=
  Integrable.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable M
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma abs_rotInterp_le {g : ℝ → ℝ} {M : ℝ} (hM : ∀ z, |g z| ≤ M) (θ x : ℝ) :
    |rotInterp θ g x| ≤ M := by
  simpa [rotInterp, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun y ↦ g (Real.cos θ * x + Real.sin θ * y))
      (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma rotInterp_mem_Icc {f : ℝ → ℝ} {δ : ℝ} (hf : Continuous f) (hf0 : ∀ z, |f z| ≤ 1)
    (hf_range : ∀ z, δ ≤ f z ∧ f z ≤ 1 - δ) (θ x : ℝ) : rotInterp θ f x ∈ Set.Icc δ (1 - δ) :=
  ⟨(by simp : δ = ∫ _y, δ ∂gaussianReal 0 1).trans_le
      (integral_mono (integrable_const δ) (integrable_rotInterp_arg hf hf0 θ x)
        fun _ ↦ (hf_range _).1),
    (integral_mono (integrable_rotInterp_arg hf hf0 θ x) (integrable_const (1 - δ))
      fun _ ↦ (hf_range _).2).trans_eq (by simp)⟩

private lemma continuous_rotInterp {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g)
    (hM : ∀ z, |g z| ≤ M) (θ : ℝ) : Continuous (rotInterp θ g) :=
  continuous_of_dominated (bound := fun _ ↦ M)
    (fun _ ↦ (hg.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _) (integrable_const M)
    (.of_forall fun _ ↦ hg.comp (by fun_prop))

private lemma hasDerivAt_rotInterp_x {g : ℝ → ℝ} {M M₁ : ℝ} (hg : ContDiff ℝ 1 g)
    (hM : ∀ z, |g z| ≤ M) (hM₁ : ∀ z, |deriv g z| ≤ M₁) (θ x : ℝ) :
    HasDerivAt (rotInterp θ g) (Real.cos θ * rotInterp θ (deriv g) x) x := by
  have hlin (y u : ℝ) :
      HasDerivAt (fun z ↦ Real.cos θ * z + Real.sin θ * y) (Real.cos θ) u := by
    simpa using ((hasDerivAt_id u).const_mul (Real.cos θ)).add_const (Real.sin θ * y)
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun u y ↦ g (Real.cos θ * u + Real.sin θ * y))
    (F' := fun u y ↦ deriv g (Real.cos θ * u + Real.sin θ * y) * Real.cos θ)
    (x₀ := x) (bound := fun _ ↦ M₁) (s := Set.univ) univ_mem
    (.of_forall fun _ ↦ (hg.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_rotInterp_arg hg.continuous hM θ x)
    ((((hg.continuous_deriv le_rfl).comp (by fun_prop)).mul continuous_const).aestronglyMeasurable)
    (.of_forall fun y u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hM₁ _) (Real.abs_cos_le_one θ) (abs_nonneg _)
        ((abs_nonneg _).trans (hM₁ 0))).trans_eq (mul_one _))
    (integrable_const M₁) (.of_forall fun y u _ ↦
      (hg.differentiable one_ne_zero _).hasDerivAt.comp u (hlin y u))).2
  refine h1.congr_deriv ?_
  rw [rotInterp, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

private lemma hasDerivAt_rotInterp_theta {g : ℝ → ℝ} {M M₁ M₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (hM : ∀ z, |g z| ≤ M) (hM₁ : ∀ z, |deriv g z| ≤ M₁)
    (hM₂ : ∀ z, |deriv (deriv g) z| ≤ M₂) (θ x : ℝ) :
    HasDerivAt (fun t ↦ rotInterp t g x)
      (-Real.sin θ * x * rotInterp θ (deriv g) x +
        Real.sin θ * Real.cos θ * rotInterp θ (deriv (deriv g)) x) θ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hgd1 : ContDiff ℝ 1 (deriv g) := hg.deriv' (n := 1)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun t y ↦ g (Real.cos t * x + Real.sin t * y))
    (F' := fun t y ↦ deriv g (Real.cos t * x + Real.sin t * y) *
      (-Real.sin t * x + Real.cos t * y))
    (x₀ := θ) (bound := fun y ↦ M₁ * (|x| + |y|)) (s := Set.univ) univ_mem
    (.of_forall fun _ ↦ (hg.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_rotInterp_arg hg.continuous hM θ x)
    ((((hg1.continuous_deriv le_rfl).comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun y t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hw : |-Real.sin t * x + Real.cos t * y| ≤ |x| + |y| :=
        (by simpa [abs_mul, abs_neg] using abs_add_le (-Real.sin t * x) (Real.cos t * y) :
            _ ≤ |Real.sin t| * |x| + |Real.cos t| * |y|).trans
          (by nlinarith [Real.abs_sin_le_one t, Real.abs_cos_le_one t, abs_nonneg x, abs_nonneg y])
      exact mul_le_mul (hM₁ _) hw (abs_nonneg _) ((abs_nonneg _).trans (hM₁ 0)))
    (((integrable_const |x|).add
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).const_mul M₁)
    (.of_forall fun y t _ ↦ (hg1.differentiable one_ne_zero _).hasDerivAt.comp t
      (((Real.hasDerivAt_cos t).mul_const x).add
        ((Real.hasDerivAt_sin t).mul_const y)))).2
  refine hdiff.congr_deriv ?_
  have hint1 : Integrable (fun y ↦ (-Real.sin θ * x) * deriv g (Real.cos θ * x + Real.sin θ * y))
      (gaussianReal 0 1) :=
    (integrable_rotInterp_arg (hg1.continuous_deriv le_rfl) hM₁ θ x).const_mul _
  have hint2 : Integrable
      (fun y ↦ Real.cos θ * (y * deriv g (Real.cos θ * x + Real.sin θ * y)))
      (gaussianReal 0 1) :=
    (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M₁).mono' (by fun_prop)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _))).const_mul (Real.cos θ)
  have hsplit :
      (fun y ↦ deriv g (Real.cos θ * x + Real.sin θ * y) * (-Real.sin θ * x + Real.cos θ * y)) =
      fun y ↦ (-Real.sin θ * x) * deriv g (Real.cos θ * x + Real.sin θ * y) +
        Real.cos θ * (y * deriv g (Real.cos θ * x + Real.sin θ * y)) :=
    funext fun y ↦ by ring
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_mul_comp_affine_gaussianReal hgd1 hM₁ hM₂]
  simp only [rotInterp]; ring

private lemma gaussianIsop_ge_of_mem_Icc {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hv : v ∈ Set.Icc δ (1 - δ)) : gaussianIsop δ ≤ gaussianIsop v := by
  rcases le_total v (1 / 2) with hv_le | hv_ge
  · exact strictMonoOn_gaussianIsop_Icc.monotoneOn ⟨hδ0.le, hδ1.le⟩
      ⟨hδ0.le.trans hv.1, hv_le⟩ hv.1
  · have hv' : 1 - v ∈ Set.Icc δ (1 / 2) := ⟨by linarith [hv.2], by linarith⟩
    rw [← gaussianIsop_symm v]
    exact strictMonoOn_gaussianIsop_Icc.monotoneOn ⟨hδ0.le, hδ1.le⟩
      ⟨hδ0.le.trans hv'.1, hv'.2⟩ hv'.1

private lemma abs_deriv_gaussianIsop_le_of_mem_Icc {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hv : v ∈ Set.Icc δ (1 - δ)) :
    |deriv gaussianIsop v| ≤
      max |(gaussianReal 0 1).quantile δ| |(gaussianReal 0 1).quantile (1 - δ)| := by
  have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0.trans_le hv.1, hv.2.trans_lt (by linarith)⟩
  rw [deriv_gaussianIsop hv_mem, abs_neg, abs_le]
  have hlo := Measure.monotoneOn_quantile (gaussianReal 0 1) ⟨hδ0, by linarith⟩ hv_mem hv.1
  have hhi := Measure.monotoneOn_quantile (gaussianReal 0 1) hv_mem ⟨by linarith, by linarith⟩ hv.2
  refine ⟨?_, hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  linarith [neg_abs_le ((gaussianReal 0 1).quantile δ), le_max_left
    |(gaussianReal 0 1).quantile δ| |(gaussianReal 0 1).quantile (1 - δ)|]

private lemma continuous_deriv_gaussianIsop_rotInterp {f : ℝ → ℝ} {δ : ℝ} (hf : Continuous f)
    (hδ0 : 0 < δ) (hf0 : ∀ z, |f z| ≤ 1) (hf_range : ∀ z, δ ≤ f z ∧ f z ≤ 1 - δ) (θ : ℝ) :
    Continuous fun x ↦ deriv gaussianIsop (rotInterp θ f x) := by
  have hq_cont : ContinuousOn ((gaussianReal 0 1).quantile) (Set.Ioo 0 1) :=
    Measure.continuousOn_quantile (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
  rw [continuous_iff_continuousAt]
  intro x
  have hr := rotInterp_mem_Icc hf hf0 hf_range θ x
  have hm : rotInterp θ f x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0.trans_le hr.1, hr.2.trans_lt (by linarith)⟩
  have hcomp : ContinuousAt (fun z ↦ -((gaussianReal 0 1).quantile (rotInterp θ f z))) x :=
    (hq_cont.continuousAt (Ioo_mem_nhds hm.1 hm.2)).comp
      (continuous_rotInterp hf hf0 θ).continuousAt |>.neg
  refine hcomp.congr (.of_forall fun z ↦ ?_)
  have hrz := rotInterp_mem_Icc hf hf0 hf_range θ z
  exact (deriv_gaussianIsop ⟨hδ0.trans_le hrz.1, hrz.2.trans_lt (by linarith)⟩).symm

private lemma deriv_rotInterp_eq {f : ℝ → ℝ} {M₁ M₂ M₃ : ℝ} (hf : ContDiff ℝ 3 f)
    (hf0 : ∀ z, |f z| ≤ 1) (hM₁ : ∀ z, |deriv f z| ≤ M₁)
    (hM₂ : ∀ z, |deriv^[2] f z| ≤ M₂) (hM₃ : ∀ z, |deriv^[3] f z| ≤ M₃) (θ : ℝ) :
    (∀ x, HasDerivAt (rotInterp θ f) (Real.cos θ * rotInterp θ (deriv f) x) x) ∧
    (∀ x, HasDerivAt (deriv (rotInterp θ f))
      (Real.cos θ ^ 2 * rotInterp θ (deriv^[2] f) x) x) ∧
    (∀ x, HasDerivAt (deriv^[2] (rotInterp θ f))
      (Real.cos θ ^ 3 * rotInterp θ (deriv^[3] f) x) x) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 (deriv f) := hf.deriv' (n := 2)
  have hd1 : ∀ x, HasDerivAt (rotInterp θ f) (Real.cos θ * rotInterp θ (deriv f) x) x :=
    hasDerivAt_rotInterp_x hf1 hf0 hM₁ θ
  have hd1_eq : deriv (rotInterp θ f) = fun x ↦ Real.cos θ * rotInterp θ (deriv f) x :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x, HasDerivAt (deriv (rotInterp θ f))
      (Real.cos θ ^ 2 * rotInterp θ (deriv^[2] f) x) x := fun x ↦ by
    rw [hd1_eq]
    refine ((hasDerivAt_rotInterp_x (hf2.of_le one_le_two) hM₁ hM₂ θ x).const_mul
      (Real.cos θ)).congr_deriv ?_
    change Real.cos θ * (Real.cos θ * rotInterp θ (deriv (deriv f)) x) =
      Real.cos θ ^ 2 * rotInterp θ (deriv^[2] f) x
    rw [Function.iterate_succ_apply', Function.iterate_one]; ring
  have hd2_eq : deriv^[2] (rotInterp θ f) =
      fun x ↦ Real.cos θ ^ 2 * rotInterp θ (deriv^[2] f) x := by
    ext x; change deriv (deriv (rotInterp θ f)) x = _; exact (hd2 x).deriv
  refine ⟨hd1, hd2, fun x ↦ ?_⟩
  rw [hd2_eq]
  refine ((hasDerivAt_rotInterp_x (hf2.deriv' (n := 1)) hM₂ hM₃ θ x).const_mul
    (Real.cos θ ^ 2)).congr_deriv ?_
  have h3 : deriv^[3] f = deriv (deriv (deriv f)) := by
    ext z; simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  rw [h3]; ring

private def bobkovW (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.sqrt (gaussianIsop (rotInterp t f x) ^ 2 + deriv (rotInterp t f) x ^ 2)

private def bobkovDu (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -Real.sin t * x * rotInterp t (deriv f) x + Real.sin t * Real.cos t * rotInterp t (deriv^[2] f) x

private def bobkovDu' (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -Real.sin t * rotInterp t (deriv f) x + Real.cos t *
    (-Real.sin t * x * rotInterp t (deriv^[2] f) x +
      Real.sin t * Real.cos t * rotInterp t (deriv^[3] f) x)

private def bobkovDW (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (gaussianIsop (rotInterp t f x) * deriv gaussianIsop (rotInterp t f x) * bobkovDu f t x +
    deriv (rotInterp t f) x * bobkovDu' f t x) / bobkovW f t x

private lemma bobkovW_ge {f : ℝ → ℝ} {δ : ℝ} (hf : Continuous f) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf0 : ∀ z, |f z| ≤ 1) (hf_range : ∀ z, δ ≤ f z ∧ f z ≤ 1 - δ) (t x : ℝ) :
    gaussianIsop δ ≤ bobkovW f t x := by
  have hc : 0 < gaussianIsop δ := gaussianIsop_pos_of_mem_Ioo ⟨hδ0, by linarith⟩
  have hI := gaussianIsop_ge_of_mem_Icc hδ0 hδ1 (rotInterp_mem_Icc hf hf0 hf_range t x)
  have hsq : gaussianIsop δ ^ 2 ≤
      gaussianIsop (rotInterp t f x) ^ 2 + deriv (rotInterp t f) x ^ 2 :=
    le_add_of_le_of_nonneg (pow_le_pow_left₀ hc.le hI 2) (sq_nonneg _)
  simpa [bobkovW, Real.sqrt_sq hc.le] using Real.sqrt_le_sqrt hsq

private lemma integrable_div_of_abs_le {num den : ℝ → ℝ} {c C : ℝ}
    (hnum : Continuous num) (hden : Continuous den) (hc : 0 < c) (hden_ge : ∀ x, c ≤ den x)
    (hnum_le : ∀ x, |num x| ≤ C) : Integrable (fun x ↦ num x / den x) (gaussianReal 0 1) := by
  have hpos (x : ℝ) : 0 < den x := hc.trans_le (hden_ge x)
  refine Integrable.of_bound (hnum.div hden fun x ↦ (hpos x).ne').aestronglyMeasurable
    (C / c) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos x)]
  exact div_le_div₀ (le_trans (abs_nonneg _) (hnum_le 0)) (hnum_le x) hc (hden_ge x)

private lemma abs_bobkovDu_le {f : ℝ → ℝ} {M₁ M₂ : ℝ} (hM₁ : ∀ z, |deriv f z| ≤ M₁)
    (hM₂ : ∀ z, |deriv^[2] f z| ≤ M₂) (t x : ℝ) : |bobkovDu f t x| ≤ M₁ * |x| + M₂ := by
  have h1 : |bobkovDu f t x| ≤ |Real.sin t| * |x| * |rotInterp t (deriv f) x| +
      |Real.sin t| * |Real.cos t| * |rotInterp t (deriv^[2] f) x| := by
    simpa [bobkovDu, abs_mul, abs_neg] using abs_add_le
      (-Real.sin t * x * rotInterp t (deriv f) x)
      (Real.sin t * Real.cos t * rotInterp t (deriv^[2] f) x)
  calc |bobkovDu f t x| ≤ 1 * |x| * M₁ + 1 * 1 * M₂ := h1.trans (by
        gcongr
        exacts [Real.abs_sin_le_one t, abs_rotInterp_le hM₁ t x, Real.abs_sin_le_one t,
          Real.abs_cos_le_one t, abs_rotInterp_le hM₂ t x])
    _ = M₁ * |x| + M₂ := by ring

private lemma abs_bobkovDu'_le {f : ℝ → ℝ} {M₁ M₂ M₃ : ℝ} (hM₁ : ∀ z, |deriv f z| ≤ M₁)
    (hM₂ : ∀ z, |deriv^[2] f z| ≤ M₂) (hM₃ : ∀ z, |deriv^[3] f z| ≤ M₃) (t x : ℝ) :
    |bobkovDu' f t x| ≤ M₁ + M₂ * |x| + M₃ := by
  have hinner : |-Real.sin t * x * rotInterp t (deriv^[2] f) x +
      Real.sin t * Real.cos t * rotInterp t (deriv^[3] f) x| ≤ 1 * |x| * M₂ + 1 * 1 * M₃ := by
    have h0 := abs_add_le (-Real.sin t * x * rotInterp t (deriv^[2] f) x)
      (Real.sin t * Real.cos t * rotInterp t (deriv^[3] f) x)
    simp only [abs_mul, abs_neg] at h0
    exact h0.trans (by
      gcongr
      exacts [Real.abs_sin_le_one t, abs_rotInterp_le hM₂ t x, Real.abs_sin_le_one t,
        Real.abs_cos_le_one t, abs_rotInterp_le hM₃ t x])
  have h0 := abs_add_le (-Real.sin t * rotInterp t (deriv f) x)
    (Real.cos t * (-Real.sin t * x * rotInterp t (deriv^[2] f) x +
      Real.sin t * Real.cos t * rotInterp t (deriv^[3] f) x))
  simp only [abs_mul, abs_neg] at h0
  calc |bobkovDu' f t x|
      ≤ |Real.sin t| * |rotInterp t (deriv f) x| + |Real.cos t| *
          |-Real.sin t * x * rotInterp t (deriv^[2] f) x +
            Real.sin t * Real.cos t * rotInterp t (deriv^[3] f) x| := h0
    _ ≤ 1 * M₁ + 1 * (1 * |x| * M₂ + 1 * 1 * M₃) :=
        add_le_add
          (mul_le_mul (Real.abs_sin_le_one t) (abs_rotInterp_le hM₁ t x) (abs_nonneg _) zero_le_one)
          (mul_le_mul (Real.abs_cos_le_one t) hinner (abs_nonneg _) zero_le_one)
    _ = M₁ + M₂ * |x| + M₃ := by ring

private lemma continuous_bobkovW {f : ℝ → ℝ} {M₁ : ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : ∀ z, |f z| ≤ 1) (hM₁ : ∀ z, |deriv f z| ≤ M₁) (t : ℝ) :
    Continuous (bobkovW f t) := by
  have hu'_cont : Continuous (deriv (rotInterp t f)) := by
    rw [show deriv (rotInterp t f) = fun x ↦ Real.cos t * rotInterp t (deriv f) x from
      funext fun x ↦ (hasDerivAt_rotInterp_x hf hf0 hM₁ t x).deriv]
    exact continuous_const.mul (continuous_rotInterp (hf.continuous_deriv le_rfl) hM₁ t)
  exact ((continuous_gaussianIsop.comp (continuous_rotInterp hf.continuous hf0 t)).pow 2 |>.add
    (hu'_cont.pow 2)).sqrt

private lemma hasDerivAt_bobkovW_integral {f : ℝ → ℝ} {δ M₁ M₂ M₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ) (hM₁ : ∀ x, |deriv f x| ≤ M₁)
    (hM₂ : ∀ x, |deriv^[2] f x| ≤ M₂) (hM₃ : ∀ x, |deriv^[3] f x| ≤ M₃) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, bobkovW f t x ∂gaussianReal 0 1)
      (∫ x, bobkovDW f θ x ∂gaussianReal 0 1) θ := by
  have hf0 : ∀ z, |f z| ≤ 1 := fun z ↦ abs_le.mpr
    ⟨by linarith [(hf_range z).1], by linarith [(hf_range z).2]⟩
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hfd2 : ContDiff ℝ 2 (deriv f) := hf.deriv' (n := 2)
  let K : ℝ := max |(gaussianReal 0 1).quantile δ| |(gaussianReal 0 1).quantile (1 - δ)|
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM₁0 : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  have hM₃0 : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ 0)
  have hW_pos (t x : ℝ) : 0 < bobkovW f t x :=
    (gaussianIsop_pos_of_mem_Ioo ⟨hδ0, by linarith⟩).trans_le
      (bobkovW_ge hf.continuous hδ0 hδ1 hf0 hf_range t x)
  have hW_cont (t : ℝ) : Continuous (bobkovW f t) := continuous_bobkovW hf1 hf0 hM₁ t
  have hdW_cont (t : ℝ) : Continuous (bobkovDW f t) := by
    have hu'_cont : Continuous (deriv (rotInterp t f)) := by
      rw [show deriv (rotInterp t f) = fun x ↦ Real.cos t * rotInterp t (deriv f) x from
        funext fun x ↦ (hasDerivAt_rotInterp_x hf1 hf0 hM₁ t x).deriv]
      exact continuous_const.mul (continuous_rotInterp (hf1.continuous_deriv le_rfl) hM₁ t)
    have hdu_cont : Continuous (bobkovDu f t) :=
      ((continuous_const.mul continuous_id).mul
        (continuous_rotInterp (hf1.continuous_deriv le_rfl) hM₁ t)).add
        (continuous_const.mul (continuous_rotInterp (hfd2.continuous_deriv (by norm_num)) hM₂ t))
    have hdu'_cont : Continuous (bobkovDu' f t) :=
      (continuous_const.mul (continuous_rotInterp (hf1.continuous_deriv le_rfl) hM₁ t)).add
        (continuous_const.mul (((continuous_const.mul continuous_id).mul
          (continuous_rotInterp (hfd2.continuous_deriv (by norm_num)) hM₂ t)).add
          (continuous_const.mul (continuous_rotInterp
            ((hfd2.deriv' (n := 1)).continuous_deriv (by norm_num)) hM₃ t))))
    exact (((continuous_gaussianIsop.comp (continuous_rotInterp hf.continuous hf0 t)).mul
      (continuous_deriv_gaussianIsop_rotInterp hf.continuous hδ0 hf0 hf_range t)).mul
        hdu_cont |>.add (hu'_cont.mul hdu'_cont)).div (hW_cont t) fun x ↦ (hW_pos t x).ne'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := bobkovW f) (F' := bobkovDW f) (x₀ := θ)
    (bound := fun x ↦ K * (M₁ * |x| + M₂) + (M₁ + M₂ * |x| + M₃)) (s := Set.univ) univ_mem
    (.of_forall fun t ↦ (hW_cont t).aestronglyMeasurable)
    (Integrable.of_bound (hW_cont θ).aestronglyMeasurable (gaussianIsop (1 / 2) + M₁)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW_pos θ x).le]
        have hu' : |deriv (rotInterp θ f) x| ≤ M₁ := by
          rw [(hasDerivAt_rotInterp_x hf1 hf0 hM₁ θ x).deriv, abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one θ) (abs_rotInterp_le hM₁ θ x) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul M₁)
        exact (sqrt_sq_add_sq_le _ _).trans (by
          rw [abs_of_nonneg (gaussianIsop_nonneg _)]
          exact add_le_add (gaussianIsop_le_half _) hu')))
    (hdW_cont θ).aestronglyMeasurable
    (.of_forall fun x t _ ↦ by
      rw [Real.norm_eq_abs]
      have hr := rotInterp_mem_Icc hf.continuous hf0 hf_range t x
      have hI_le : |gaussianIsop (rotInterp t f x) / bobkovW f t x| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (gaussianIsop_nonneg _) (hW_pos t x).le),
          div_le_one (hW_pos t x), ← Real.sqrt_sq (gaussianIsop_nonneg (rotInterp t f x))]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have hu'_le : |deriv (rotInterp t f) x / bobkovW f t x| ≤ 1 := by
        rw [abs_div, abs_of_pos (hW_pos t x), div_le_one (hW_pos t x),
          ← Real.sqrt_sq_eq_abs (deriv (rotInterp t f) x)]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      have hterm1 : |(gaussianIsop (rotInterp t f x) / bobkovW f t x) *
          (deriv gaussianIsop (rotInterp t f x) * bobkovDu f t x)| ≤ K * (M₁ * |x| + M₂) := by
        rw [abs_mul, abs_mul, ← one_mul (K * (M₁ * |x| + M₂))]
        exact mul_le_mul hI_le
          (mul_le_mul (abs_deriv_gaussianIsop_le_of_mem_Icc hδ0 hδ1 hr)
            (abs_bobkovDu_le hM₁ hM₂ t x) (abs_nonneg _) hK0)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      have hterm2 : |(deriv (rotInterp t f) x / bobkovW f t x) * bobkovDu' f t x| ≤
          M₁ + M₂ * |x| + M₃ := by
        rw [abs_mul, ← one_mul (M₁ + M₂ * |x| + M₃)]
        exact mul_le_mul hu'_le (abs_bobkovDu'_le hM₁ hM₂ hM₃ t x) (abs_nonneg _) zero_le_one
      calc |bobkovDW f t x|
          = |(gaussianIsop (rotInterp t f x) / bobkovW f t x) *
              (deriv gaussianIsop (rotInterp t f x) * bobkovDu f t x) +
              (deriv (rotInterp t f) x / bobkovW f t x) * bobkovDu' f t x| := by
              congr 1; dsimp [bobkovDW]; field_simp [(hW_pos t x).ne']
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hterm1 hterm2))
    ((((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M₁).add
        (integrable_const M₂)).const_mul K |>.add
      (((integrable_const M₁).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M₂)).add
        (integrable_const M₃)))
    (.of_forall fun x t _ ↦ by
      have hr := rotInterp_mem_Icc hf.continuous hf0 hf_range t x
      have hm : rotInterp t f x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hδ0.trans_le hr.1, hr.2.trans_lt (by linarith)⟩
      have hd_rot : HasDerivAt (fun s ↦ rotInterp s f x) (bobkovDu f t x) t :=
        hasDerivAt_rotInterp_theta hf2 hf0 hM₁ hM₂ t x
      have hd_rot' : HasDerivAt (fun s ↦ deriv (rotInterp s f) x) (bobkovDu' f t x) t := by
        rw [show (fun s ↦ deriv (rotInterp s f) x) =
            fun s ↦ Real.cos s * rotInterp s (deriv f) x from
          funext fun s ↦ (hasDerivAt_rotInterp_x hf1 hf0 hM₁ s x).deriv]
        exact ((Real.hasDerivAt_cos t).mul
          (hasDerivAt_rotInterp_theta hfd2 hM₁ hM₂ hM₃ t x)).congr_deriv
            (by dsimp [bobkovDu'])
      have hIu : HasDerivAt (fun s ↦ gaussianIsop (rotInterp s f x))
          (deriv gaussianIsop (rotInterp t f x) * bobkovDu f t x) t := by
        have hI := hasDerivAt_gaussianIsop hm; rw [← deriv_gaussianIsop hm] at hI
        exact hI.comp t hd_rot
      have hsq : HasDerivAt (fun s ↦ gaussianIsop (rotInterp s f x) ^ 2 +
          deriv (rotInterp s f) x ^ 2) (2 * (gaussianIsop (rotInterp t f x) *
            deriv gaussianIsop (rotInterp t f x) * bobkovDu f t x +
            deriv (rotInterp t f) x * bobkovDu' f t x)) t :=
        ((hIu.pow 2).add (hd_rot'.pow 2)).congr_deriv (by ring)
      exact (hsq.sqrt ((add_pos_of_pos_of_nonneg (sq_pos_of_pos (gaussianIsop_pos_of_mem_Ioo hm))
        (sq_nonneg _)).ne')).congr_deriv (by
          dsimp [bobkovDW, bobkovW]; field_simp [(hW_pos t x).ne']))).2

private lemma bobkov_rot_setup {f : ℝ → ℝ} {M₁ M₂ M₃ : ℝ} (hf : ContDiff ℝ 3 f)
    (hf0 : ∀ z, |f z| ≤ 1) (hM₁ : ∀ z, |deriv f z| ≤ M₁) (hM₂ : ∀ z, |deriv^[2] f z| ≤ M₂)
    (hM₃ : ∀ z, |deriv^[3] f z| ≤ M₃) (θ : ℝ) :
    let u := rotInterp θ f
    let u₁ := deriv u
    let u₂ := deriv^[2] u
    let u₃ := deriv^[3] u
    (∀ x, HasDerivAt u (u₁ x) x) ∧ (∀ x, HasDerivAt u₁ (u₂ x) x) ∧ (∀ x, HasDerivAt u₂ (u₃ x) x) ∧
    (∀ x, u₁ x = Real.cos θ * rotInterp θ (deriv f) x) ∧
    (∀ x, u₂ x = Real.cos θ ^ 2 * rotInterp θ (deriv^[2] f) x) ∧
    (∀ x, u₃ x = Real.cos θ ^ 3 * rotInterp θ (deriv^[3] f) x) ∧
    (∀ x, |u₁ x| ≤ M₁) ∧ (∀ x, |u₂ x| ≤ M₂) ∧ (∀ x, |u₃ x| ≤ M₃) ∧
    Continuous u₁ ∧ Continuous u₂ ∧ Continuous u₃ := by
  obtain ⟨hd1, hd2, hd3⟩ := deriv_rotInterp_eq hf hf0 hM₁ hM₂ hM₃ θ
  have hu₁_eq (x : ℝ) : deriv (rotInterp θ f) x = Real.cos θ * rotInterp θ (deriv f) x :=
    (hd1 x).deriv
  have hu₂_eq (x : ℝ) : deriv^[2] (rotInterp θ f) x =
      Real.cos θ ^ 2 * rotInterp θ (deriv^[2] f) x := by
    change deriv (deriv (rotInterp θ f)) x = _; exact (hd2 x).deriv
  have hu₃_eq (x : ℝ) : deriv^[3] (rotInterp θ f) x =
      Real.cos θ ^ 3 * rotInterp θ (deriv^[3] f) x := by
    change deriv (deriv^[2] (rotInterp θ f)) x = _; exact (hd3 x).deriv
  refine ⟨fun x ↦ (hd1 x).congr_deriv (hd1 x).deriv.symm,
    fun x ↦ (hd2 x).congr_deriv (hu₂_eq x).symm,
    fun x ↦ (hd3 x).congr_deriv (hu₃_eq x).symm, hu₁_eq, hu₂_eq, hu₃_eq,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_⟩
  · rw [hu₁_eq x, abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one θ) (abs_rotInterp_le hM₁ θ x) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul M₁)
  · rw [hu₂_eq x, abs_mul, abs_pow]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
      (abs_rotInterp_le hM₂ θ x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M₂)
  · rw [hu₃_eq x, abs_mul, abs_pow]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
      (abs_rotInterp_le hM₃ θ x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M₃)
  · rw [show deriv (rotInterp θ f) = fun x ↦ Real.cos θ * rotInterp θ (deriv f) x from
      funext hu₁_eq]
    exact continuous_const.mul (continuous_rotInterp (hf.continuous_deriv (by norm_num)) hM₁ θ)
  · rw [show deriv^[2] (rotInterp θ f) = fun x ↦ Real.cos θ ^ 2 * rotInterp θ (deriv^[2] f) x from
      funext hu₂_eq]
    exact continuous_const.mul (continuous_rotInterp
      ((hf.deriv' (n := 2)).continuous_deriv (by norm_num)) hM₂ θ)
  · rw [show deriv^[3] (rotInterp θ f) = fun x ↦ Real.cos θ ^ 3 * rotInterp θ (deriv^[3] f) x from
      funext hu₃_eq]
    exact continuous_const.mul (continuous_rotInterp
      (((hf.deriv' (n := 2)).deriv' (n := 1)).continuous_deriv (by norm_num)) hM₃ θ)

private lemma bobkov_ibp_identity {f : ℝ → ℝ} {δ M₁ M₂ M₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ) (hM₁ : ∀ x, |deriv f x| ≤ M₁)
    (hM₂ : ∀ x, |deriv^[2] f x| ≤ M₂) (hM₃ : ∀ x, |deriv^[3] f x| ≤ M₃) (θ : ℝ) :
    let u := rotInterp θ f
    let W := bobkovW f θ
    let u₁ := deriv u
    let u₂ := deriv^[2] u
    let u₃ := deriv^[3] u
    let G := fun x ↦ (gaussianIsop (u x) * deriv gaussianIsop (u x) * u₁ x + u₁ x * u₂ x) / W x
    (∫ x, x * G x ∂gaussianReal 0 1 = ∫ x, ((deriv gaussianIsop (u x) * u₁ x) ^ 2 - u₁ x ^ 2 +
      gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₂ x ^ 2 + u₁ x * u₃ x -
      G x ^ 2) / W x ∂gaussianReal 0 1) ∧
    Integrable (fun x ↦ x * G x) (gaussianReal 0 1) ∧
    Integrable (fun x ↦ ((deriv gaussianIsop (u x) * u₁ x) ^ 2 - u₁ x ^ 2 +
      gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₂ x ^ 2 + u₁ x * u₃ x -
      G x ^ 2) / W x) (gaussianReal 0 1) := by
  have hf0 : ∀ z, |f z| ≤ 1 := fun z ↦ abs_le.mpr
    ⟨by linarith [(hf_range z).1], by linarith [(hf_range z).2]⟩
  obtain ⟨hu₁_deriv, hu₂_deriv, hu₃_deriv, _, _, _, hu₁_bdd, hu₂_bdd, hu₃_bdd,
    hu₁_cont, hu₂_cont, hu₃_cont⟩ := bobkov_rot_setup hf hf0 hM₁ hM₂ hM₃ θ
  let u := rotInterp θ f
  let W := bobkovW f θ
  let u₁ := deriv u
  let u₂ := deriv^[2] u
  let u₃ := deriv^[3] u
  let N : ℝ → ℝ := fun x ↦ gaussianIsop (u x) * deriv gaussianIsop (u x) * u₁ x + u₁ x * u₂ x
  let G : ℝ → ℝ := fun x ↦ N x / W x
  have hu_range (x : ℝ) : u x ∈ Set.Icc δ (1 - δ) :=
    rotInterp_mem_Icc hf.continuous hf0 hf_range θ x
  have hu_mem (x : ℝ) : u x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hδ0.trans_le (hu_range x).1, (hu_range x).2.trans_lt (by linarith)⟩
  have hcδ_pos : 0 < gaussianIsop δ := gaussianIsop_pos_of_mem_Ioo ⟨hδ0, by linarith⟩
  have hIhalf0 : 0 ≤ gaussianIsop (1 / 2) := gaussianIsop_nonneg _
  have hW_ge (x : ℝ) : gaussianIsop δ ≤ W x := bobkovW_ge hf.continuous hδ0 hδ1 hf0 hf_range θ x
  have hW_pos (x : ℝ) : 0 < W x := hcδ_pos.trans_le (hW_ge x)
  have hW_deriv (x : ℝ) : HasDerivAt W (G x) x := by
    have hI := hasDerivAt_gaussianIsop (hu_mem x); rw [← deriv_gaussianIsop (hu_mem x)] at hI
    have hsq : HasDerivAt (fun z ↦ gaussianIsop (u z) ^ 2 + u₁ z ^ 2) (2 * N x) x :=
      (((hI.comp x (hu₁_deriv x)).pow 2).add ((hu₂_deriv x).pow 2)).congr_deriv
        (by dsimp [N, u, u₁, u₂]; ring)
    exact (hsq.sqrt ((add_pos_of_pos_of_nonneg (sq_pos_of_pos (gaussianIsop_pos_of_mem_Ioo
      (hu_mem x))) (sq_nonneg _)).ne')).congr_deriv (by
        dsimp [G, W, bobkovW, u, u₁]; field_simp [(hW_pos x).ne'])
  have hN_deriv (x : ℝ) : HasDerivAt N
      ((deriv gaussianIsop (u x) * u₁ x) ^ 2 - u₁ x ^ 2 +
        gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₂ x ^ 2 + u₁ x * u₃ x) x := by
    have hI := hasDerivAt_gaussianIsop (hu_mem x); rw [← deriv_gaussianIsop (hu_mem x)] at hI
    have hI' := hasDerivAt_deriv_gaussianIsop (hu_mem x)
    rw [← deriv_deriv_gaussianIsop (hu_mem x)] at hI'
    refine (((((hI.comp x (hu₁_deriv x)).mul (hI'.comp x (hu₁_deriv x))).mul
      (hu₂_deriv x)).add ((hu₂_deriv x).mul (hu₃_deriv x))).congr_deriv ?_)
    have hid := gaussianIsop_mul_deriv_deriv_eq_neg_one (hu_mem x)
    calc (deriv gaussianIsop (u x) * u₁ x * deriv gaussianIsop (u x) +
          gaussianIsop (u x) * (deriv (deriv gaussianIsop) (u x) * u₁ x)) * u₁ x +
          gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + (u₂ x * u₂ x + u₁ x * u₃ x)
        = (deriv gaussianIsop (u x) * u₁ x) ^ 2 +
            (gaussianIsop (u x) * deriv (deriv gaussianIsop) (u x)) * u₁ x ^ 2 +
            gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₂ x ^ 2 + u₁ x * u₃ x := by
            ring
      _ = _ := by rw [hid]; ring
  have hG_deriv (x : ℝ) : HasDerivAt G
      (((deriv gaussianIsop (u x) * u₁ x) ^ 2 - u₁ x ^ 2 +
        gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₂ x ^ 2 + u₁ x * u₃ x -
        G x ^ 2) / W x) x := by
    refine ((hN_deriv x).div (hW_deriv x) (hW_pos x).ne').congr_deriv ?_
    dsimp [G]; field_simp [(hW_pos x).ne']
  let K : ℝ := max |(gaussianReal 0 1).quantile δ| |(gaussianReal 0 1).quantile (1 - δ)|
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM₁0 : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0)
  have hG_bdd (x : ℝ) : |G x| ≤ K * M₁ + M₂ := by
    have h1 : |gaussianIsop (u x) / W x| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (gaussianIsop_nonneg _) (hW_pos x).le),
        div_le_one (hW_pos x), ← Real.sqrt_sq (gaussianIsop_nonneg (u x))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : |u₁ x / W x| ≤ 1 := by
      rw [abs_div, abs_of_pos (hW_pos x), div_le_one (hW_pos x), ← Real.sqrt_sq_eq_abs (u₁ x)]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have ht1 : |(gaussianIsop (u x) / W x) * (deriv gaussianIsop (u x) * u₁ x)| ≤ K * M₁ := by
      rw [abs_mul, abs_mul, ← one_mul (K * M₁)]
      exact mul_le_mul h1 (mul_le_mul (abs_deriv_gaussianIsop_le_of_mem_Icc hδ0 hδ1 (hu_range x))
        (hu₁_bdd x) (abs_nonneg _) hK0) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    have ht2 : |(u₁ x / W x) * u₂ x| ≤ M₂ := by
      rw [abs_mul, ← one_mul M₂]; exact mul_le_mul h2 (hu₂_bdd x) (abs_nonneg _) zero_le_one
    calc |G x| = |(gaussianIsop (u x) / W x) * (deriv gaussianIsop (u x) * u₁ x) +
          (u₁ x / W x) * u₂ x| := by congr 1; dsimp [G, N]; field_simp [(hW_pos x).ne']
      _ ≤ K * M₁ + M₂ := (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hI_cont : Continuous fun x ↦ gaussianIsop (u x) :=
    continuous_gaussianIsop.comp (continuous_rotInterp hf.continuous hf0 θ)
  have hI'_cont := continuous_deriv_gaussianIsop_rotInterp hf.continuous hδ0 hf0 hf_range θ
  have hW_cont : Continuous W := continuous_bobkovW (hf.of_le (by norm_num)) hf0 hM₁ θ
  have hG_cont : Continuous G :=
    (((hI_cont.mul hI'_cont).mul hu₁_cont).add (hu₁_cont.mul hu₂_cont)).div hW_cont
      fun x ↦ (hW_pos x).ne'
  have hGx_int : Integrable (fun x ↦ x * G x) (gaussianReal 0 1) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
      (K * M₁ + M₂)).mono' (continuous_id.mul hG_cont).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (K * M₁ + M₂)]
    exact mul_le_mul_of_nonneg_left (hG_bdd x) (abs_nonneg x)
  have hdG_eq : deriv G = fun x ↦
      ((deriv gaussianIsop (u x) * u₁ x) ^ 2 - u₁ x ^ 2 +
        gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₂ x ^ 2 + u₁ x * u₃ x -
        G x ^ 2) / W x := funext fun x ↦ (hG_deriv x).deriv
  have hdG_int : Integrable (deriv G) (gaussianReal 0 1) := by
    rw [hdG_eq]
    refine integrable_div_of_abs_le (C := (K * M₁) ^ 2 + M₁ ^ 2 + gaussianIsop (1 / 2) * K * M₂ +
        M₂ ^ 2 + M₁ * M₃ + (K * M₁ + M₂) ^ 2) (by fun_prop) hW_cont hcδ_pos hW_ge fun x ↦ ?_
    have hI'_le := abs_deriv_gaussianIsop_le_of_mem_Icc hδ0 hδ1 (hu_range x)
    have ht1 : |(deriv gaussianIsop (u x) * u₁ x) ^ 2| ≤ (K * M₁) ^ 2 := by
      rw [abs_pow, abs_mul]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul hI'_le (hu₁_bdd x) (abs_nonneg _) hK0) 2
    have ht3 : |gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x| ≤
        gaussianIsop (1 / 2) * K * M₂ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (gaussianIsop_nonneg _)]
      exact mul_le_mul (mul_le_mul (gaussianIsop_le_half _) hI'_le (abs_nonneg _) hIhalf0)
        (hu₂_bdd x) (abs_nonneg _) (mul_nonneg hIhalf0 hK0)
    have ht5 : |u₁ x * u₃ x| ≤ M₁ * M₃ := by
      rw [abs_mul]; exact mul_le_mul (hu₁_bdd x) (hu₃_bdd x) (abs_nonneg _) hM₁0
    have htr : |((deriv gaussianIsop (u x) * u₁ x) ^ 2 - u₁ x ^ 2 +
        gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₂ x ^ 2 + u₁ x * u₃ x -
        G x ^ 2)| ≤ |(deriv gaussianIsop (u x) * u₁ x) ^ 2| + |u₁ x| ^ 2 +
        |gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x| + |u₂ x| ^ 2 +
        |u₁ x * u₃ x| + |G x| ^ 2 := by
      grw [abs_sub, abs_add_le, abs_add_le, abs_add_le, abs_sub, abs_pow, abs_pow, abs_pow,
        abs_pow]
    nlinarith [pow_le_pow_left₀ (abs_nonneg (u₁ x)) (hu₁_bdd x) 2,
      pow_le_pow_left₀ (abs_nonneg (u₂ x)) (hu₂_bdd x) 2,
      pow_le_pow_left₀ (abs_nonneg (G x)) (hG_bdd x) 2]
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal G
    (fun x ↦ (hG_deriv x).differentiableAt) hGx_int hdG_int
  rw [hdG_eq] at hibp hdG_int
  exact ⟨hibp, hGx_int, hdG_int⟩

private lemma bobkov_deriv_nonpos_of_mem_Ioo {f : ℝ → ℝ} {δ M₁ M₂ M₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ) (hM₁ : ∀ x, |deriv f x| ≤ M₁)
    (hM₂ : ∀ x, |deriv^[2] f x| ≤ M₂) (hM₃ : ∀ x, |deriv^[3] f x| ≤ M₃)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∫ x, bobkovDW f θ x ∂gaussianReal 0 1 ≤ 0 := by
  have hf0 : ∀ z, |f z| ≤ 1 := fun z ↦ abs_le.mpr
    ⟨by linarith [(hf_range z).1], by linarith [(hf_range z).2]⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have htan_nonneg : 0 ≤ Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩).le
      hcos_pos.le
  obtain ⟨_, _, _, hu₁_eq, hu₂_eq, hu₃_eq, hu₁_bdd, hu₂_bdd, hu₃_bdd,
    hu₁_cont, hu₂_cont, hu₃_cont⟩ := bobkov_rot_setup hf hf0 hM₁ hM₂ hM₃ θ
  let u := rotInterp θ f
  let W := bobkovW f θ
  let u₁ := deriv u
  let u₂ := deriv^[2] u
  let u₃ := deriv^[3] u
  let G : ℝ → ℝ := fun x ↦
    (gaussianIsop (u x) * deriv gaussianIsop (u x) * u₁ x + u₁ x * u₂ x) / W x
  obtain ⟨hibp, hGx_int, hdG_int⟩ :=
    bobkov_ibp_identity hf hδ0 hδ1 hf_range hM₁ hM₂ hM₃ θ
  have hcδ_pos : 0 < gaussianIsop δ := gaussianIsop_pos_of_mem_Ioo ⟨hδ0, by linarith⟩
  have hIhalf0 : 0 ≤ gaussianIsop (1 / 2) := gaussianIsop_nonneg _
  have hW_ge (x : ℝ) : gaussianIsop δ ≤ W x := bobkovW_ge hf.continuous hδ0 hδ1 hf0 hf_range θ x
  have hW_pos (x : ℝ) : 0 < W x := hcδ_pos.trans_le (hW_ge x)
  have hW_sq (x : ℝ) : W x ^ 2 = gaussianIsop (u x) ^ 2 + u₁ x ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  let K : ℝ := max |(gaussianReal 0 1).quantile δ| |(gaussianReal 0 1).quantile (1 - δ)|
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM₁0 : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0)
  have hI_cont : Continuous fun x ↦ gaussianIsop (u x) :=
    continuous_gaussianIsop.comp (continuous_rotInterp hf.continuous hf0 θ)
  have hI'_cont := continuous_deriv_gaussianIsop_rotInterp hf.continuous hδ0 hf0 hf_range θ
  have hW_cont : Continuous W := continuous_bobkovW (hf.of_le (by norm_num)) hf0 hM₁ θ
  let A : ℝ → ℝ := fun x ↦
    (gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₁ x * u₃ x - u₁ x ^ 2) / W x
  have hA_int : Integrable A (gaussianReal 0 1) := by
    refine integrable_div_of_abs_le (C := gaussianIsop (1 / 2) * K * M₂ + M₁ * M₃ + M₁ ^ 2)
      (by fun_prop) hW_cont hcδ_pos hW_ge fun x ↦ ?_
    have ht1 : |gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x| ≤
        gaussianIsop (1 / 2) * K * M₂ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (gaussianIsop_nonneg _)]
      exact mul_le_mul (mul_le_mul (gaussianIsop_le_half _)
        (abs_deriv_gaussianIsop_le_of_mem_Icc hδ0 hδ1
          (rotInterp_mem_Icc hf.continuous hf0 hf_range θ x))
        (abs_nonneg _) hIhalf0) (hu₂_bdd x) (abs_nonneg _) (mul_nonneg hIhalf0 hK0)
    have ht2 : |u₁ x * u₃ x| ≤ M₁ * M₃ := by
      rw [abs_mul]; exact mul_le_mul (hu₁_bdd x) (hu₃_bdd x) (abs_nonneg _) hM₁0
    have htr : |gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₁ x * u₃ x - u₁ x ^ 2| ≤
        |gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x| + |u₁ x * u₃ x| + |u₁ x| ^ 2 := by
      grw [abs_sub, abs_add_le, abs_pow]
    nlinarith [pow_le_pow_left₀ (abs_nonneg (u₁ x)) (hu₁_bdd x) 2]
  have hdW_eq : (fun x ↦ bobkovDW f θ x) = fun x ↦ Real.tan θ * (A x - x * G x) := by
    ext x
    have hu2' := hu₂_eq x
    have hu3' := hu₃_eq x
    dsimp [bobkovDW, A, G, bobkovDu, bobkovDu', u, u₁, u₂, u₃] at hu2' hu3' ⊢
    rw [hu₁_eq x, hu2', hu3', Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']; ring
  rw [hdW_eq, integral_const_mul, integral_sub hA_int hGx_int, hibp, ← integral_sub hA_int hdG_int]
  refine mul_nonpos_of_nonneg_of_nonpos htan_nonneg (integral_nonpos fun x ↦ ?_)
  have hsq_id : A x - ((deriv gaussianIsop (u x) * u₁ x) ^ 2 - u₁ x ^ 2 +
        gaussianIsop (u x) * deriv gaussianIsop (u x) * u₂ x + u₂ x ^ 2 + u₁ x * u₃ x -
        G x ^ 2) / W x =
      -(gaussianIsop (u x) * u₂ x - deriv gaussianIsop (u x) * u₁ x ^ 2) ^ 2 / W x ^ 3 := by
    have hWne : W x ≠ 0 := (hW_pos x).ne'
    dsimp [A, G]; field_simp [hWne]; rw [hW_sq x]; ring
  rw [hsq_id]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (pow_nonneg (hW_pos x).le 3)

/-- **One-dimensional Bobkov functional inequality**: for any `C³` function `f : ℝ → ℝ` taking
values in `[δ, 1 - δ]` (`0 < δ < 1 / 2`) with uniformly bounded first, second, and third
derivatives, `gaussianIsop (∫ x, f x ∂gaussianReal 0 1) ≤
∫ x, √(gaussianIsop (f x)^2 + (deriv f x)^2) ∂gaussianReal 0 1`. -/
theorem bobkov_gaussianReal_zero_one {f : ℝ → ℝ} {δ M₁ M₂ M₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ)
    (hM₁ : ∀ x, |deriv f x| ≤ M₁)
    (hM₂ : ∀ x, |deriv^[2] f x| ≤ M₂)
    (hM₃ : ∀ x, |deriv^[3] f x| ≤ M₃) :
    gaussianIsop (∫ x, f x ∂gaussianReal 0 1) ≤
      ∫ x, Real.sqrt (gaussianIsop (f x) ^ 2 + deriv f x ^ 2) ∂gaussianReal 0 1 := by
  have hf0 : ∀ z, |f z| ≤ 1 := fun z ↦ abs_le.mpr
    ⟨by linarith [(hf_range z).1], by linarith [(hf_range z).2]⟩
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let Ψ : ℝ → ℝ := fun t ↦ ∫ x, bobkovW f t x ∂gaussianReal 0 1
  have hΨ_deriv (θ : ℝ) : HasDerivAt Ψ (∫ x, bobkovDW f θ x ∂gaussianReal 0 1) θ :=
    hasDerivAt_bobkovW_integral hf hδ0 hδ1 hf_range hM₁ hM₂ hM₃ θ
  have hΨ_anti : AntitoneOn Ψ (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun θ ↦ (hΨ_deriv θ).continuousAt).continuousOn
      (fun θ _ ↦ (hΨ_deriv θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    rw [(hΨ_deriv θ).deriv]
    exact bobkov_deriv_nonpos_of_mem_Ioo hf hδ0 hδ1 hf_range hM₁ hM₂ hM₃ hθ
  have hle := hΨ_anti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hΨ0 : Ψ 0 = ∫ x, Real.sqrt (gaussianIsop (f x) ^ 2 + deriv f x ^ 2) ∂gaussianReal 0 1 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h0 : rotInterp 0 f x = f x := by simp [rotInterp]
    have hd0 : deriv (rotInterp 0 f) x = deriv f x := by
      rw [(hasDerivAt_rotInterp_x hf1 hf0 hM₁ 0 x).deriv]; simp [rotInterp]
    dsimp only [bobkovW]; rw [h0, hd0]
  have hΨpi : Ψ (Real.pi / 2) = gaussianIsop (∫ x, f x ∂gaussianReal 0 1) := by
    have hconst (x : ℝ) : bobkovW f (Real.pi / 2) x =
        gaussianIsop (∫ y, f y ∂gaussianReal 0 1) := by
      have hpi : rotInterp (Real.pi / 2) f x = ∫ y, f y ∂gaussianReal 0 1 := by simp [rotInterp]
      have hdpi : deriv (rotInterp (Real.pi / 2) f) x = 0 := by
        rw [(hasDerivAt_rotInterp_x hf1 hf0 hM₁ (Real.pi / 2) x).deriv]; simp
      dsimp only [bobkovW]; rw [hpi, hdpi, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (gaussianIsop_nonneg _)]
    simp_rw [Ψ, hconst, integral_const, probReal_univ, one_smul]
  rwa [hΨ0, hΨpi] at hle

end OneDimBobkov

/-! ### 2. Vectorial `ℓ²` Integral Minkowski Inequality -/

section L2Minkowski

/-- **Vectorial `ℓ²` integral Minkowski inequality**: for integrable functions `A : α → ℝ` and
`g : α → Fin n → ℝ`,
`√((∫ t, A t ∂μ)^2 + ∑ i, (∫ t, g t i ∂μ)^2) ≤ ∫ t, √(A t ^ 2 + ∑ i, g t i ^ 2) ∂μ`. -/
theorem l2_minkowski_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {A : α → ℝ} {g : α → Fin n → ℝ} (hA : Integrable A μ)
    (hg : ∀ i, Integrable (fun t ↦ g t i) μ) :
    Real.sqrt ((∫ t, A t ∂μ) ^ 2 + ∑ i, (∫ t, g t i ∂μ) ^ 2) ≤
      ∫ t, Real.sqrt (A t ^ 2 + ∑ i, g t i ^ 2) ∂μ := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin n) ↦ ℝ)).symm
  let v : α → EuclideanSpace ℝ (Option (Fin n)) := fun t ↦ T (fun k ↦ Option.elim k (A t) (g t))
  have hv_int : Integrable v μ := by
    refine T.toContinuousLinearMap.integrable_comp (integrable_pi_iff.mpr fun k ↦ ?_)
    cases k with
    | none => exact hA
    | some i => exact hg i
  have hnorm_v (t : α) : ‖v t‖ = Real.sqrt (A t ^ 2 + ∑ i, g t i ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (v t)), EuclideanSpace.real_norm_sq_eq]
    congr 1; rw [Fintype.sum_option]; rfl
  have hcoord_none : (∫ t, v t ∂μ) none = ∫ t, A t ∂μ := by
    simpa [v, T] using ((EuclideanSpace.proj (𝕜 := ℝ) (none : Option (Fin n))).integral_comp_comm
      hv_int).symm
  have hcoord_some (i : Fin n) : (∫ t, v t ∂μ) (some i) = ∫ t, g t i ∂μ := by
    simpa [v, T] using ((EuclideanSpace.proj (𝕜 := ℝ) (some i : Option (Fin n))).integral_comp_comm
      hv_int).symm
  have hnorm_int :
      ‖∫ t, v t ∂μ‖ = Real.sqrt ((∫ t, A t ∂μ) ^ 2 + ∑ i, (∫ t, g t i ∂μ) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fintype.sum_option,
      hcoord_none]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hcoord_some i]
  rw [← hnorm_int]
  exact (norm_integral_le_integral_norm v).trans_eq (integral_congr_ae (.of_forall hnorm_v))

end L2Minkowski

/-! ### 3. Tensorization to Product Gaussians and Finite-Dimensional Inner Product Spaces -/

section MultivariateBobkov

private def finConsHeadCLM (n : ℕ) : ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single (0 : Fin (n + 1)) (1 : ℝ))

private lemma norm_finConsHeadCLM_le (n : ℕ) : ‖finConsHeadCLM n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg a), Fin.forall_fin_succ]
  exact ⟨by simp [finConsHeadCLM], fun j ↦ by simp [finConsHeadCLM, Pi.single_eq_of_ne]⟩

private def finConsTailCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (Fin.cons (0 : ℝ) w : Fin (n + 1) → ℝ)
      map_add' := fun x y ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c x ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    1 fun w ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg w), Fin.forall_fin_succ]
      exact ⟨by simp, fun j ↦ by simpa using norm_le_pi_norm w j⟩

private lemma norm_finConsTailCLM_le (n : ℕ) : ‖finConsTailCLM n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma abs_fderiv_single_le {n : ℕ} {f : (Fin n → ℝ) → ℝ} {M₁ : ℝ}
    (hM₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) (x : Fin n → ℝ) (i : Fin n) :
    |fderiv ℝ f x (Pi.single i 1)| ≤ M₁ := by
  let e : Fin n → ℝ := Pi.single i (1 : ℝ)
  have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ f x) e
  have h2 : ‖fderiv ℝ f x‖ * ‖e‖ ≤ M₁ * 1 :=
    mul_le_mul (hM₁ x) (by simp [e, Pi.norm_single]) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hM₁ 0))
  simpa [e, Real.norm_eq_abs, mul_one] using h1.trans h2

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {n : ℕ}
    (F : Fin n → α → ℝ) (hF : ∀ i, Continuous (F i)) : Continuous fun x ↦ ∑ i, F i x := by
  classical
  have hgen (s : Finset (Fin n)) : Continuous fun x ↦ ∑ i ∈ s, F i x := by
    induction s using Finset.induction_on with
    | empty =>
        have h0 : (fun x : α ↦ ∑ i ∈ (∅ : Finset (Fin n)), F i x) = fun _ ↦ 0 := by
          ext; simp
        rw [h0]; exact continuous_const
    | insert a s ha ih =>
        have h1 : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x :=
          funext fun x ↦ Finset.sum_insert ha
        rw [h1]; exact (hF a).add ih
  exact hgen Finset.univ

private lemma integrable_bobkovPiIntegrand {n : ℕ} {f : (Fin n → ℝ) → ℝ} {M₁ : ℝ}
    (hf : ContDiff ℝ 3 f) (hM₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) :
    Integrable (fun x ↦ Real.sqrt (gaussianIsop (f x) ^ 2 +
      ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  have hM₁0 : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 0)
  have hsum_cont : Continuous fun x ↦ ∑ i, (fderiv ℝ f x (Pi.single i (1 : ℝ) : Fin n → ℝ)) ^ 2 :=
    continuous_sum_univ (fun i x ↦ (fderiv ℝ f x (Pi.single i (1 : ℝ) : Fin n → ℝ)) ^ 2) fun i ↦
      ((hf.continuous_fderiv (by norm_num)).clm_apply
        (continuous_const : Continuous fun _ : Fin n → ℝ ↦
          (Pi.single i (1 : ℝ) : Fin n → ℝ))).pow 2
  have hcont : Continuous fun x ↦ Real.sqrt (gaussianIsop (f x) ^ 2 +
      ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2) :=
    ((continuous_gaussianIsop.comp hf.continuous).pow 2 |>.add hsum_cont).sqrt
  refine Integrable.of_bound hcont.aestronglyMeasurable (gaussianIsop (1 / 2) + n * M₁)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_le : ∑ i : Fin n, fderiv ℝ f x (Pi.single i 1) ^ 2 ≤ (n * M₁) ^ 2 := by
    have hterm (i : Fin n) : fderiv ℝ f x (Pi.single i 1) ^ 2 ≤ M₁ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_fderiv_single_le hM₁ x i) 2
    calc ∑ i : Fin n, fderiv ℝ f x (Pi.single i 1) ^ 2
        ≤ ∑ _i : Fin n, M₁ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * M₁ ^ 2 := by simp
      _ ≤ ((n : ℝ) * M₁) ^ 2 := by
          rcases n with _ | m
          · simp
          · rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (le_self_pow₀ (by exact_mod_cast Nat.succ_pos m) (by norm_num)) (sq_nonneg _)
  calc Real.sqrt (gaussianIsop (f x) ^ 2 + ∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2)
      ≤ Real.sqrt (gaussianIsop (1 / 2) ^ 2 + ((n : ℝ) * M₁) ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add
          (pow_le_pow_left₀ (gaussianIsop_nonneg _) (gaussianIsop_le_half _) 2) hsum_le)
    _ ≤ |gaussianIsop (1 / 2)| + |(n : ℝ) * M₁| := sqrt_sq_add_sq_le _ _
    _ = gaussianIsop (1 / 2) + n * M₁ := by
        rw [abs_of_nonneg (gaussianIsop_nonneg _), abs_of_nonneg (by positivity)]

private lemma bobkov_pi_slice_bound {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} {δ M₁ M₂ M₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ) (hM₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) (hM₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃)
    (w : Fin n → ℝ) :
    gaussianIsop (∫ a, f (Fin.cons a w) ∂gaussianReal 0 1) ≤
      ∫ a, Real.sqrt (gaussianIsop (f (Fin.cons a w)) ^ 2 +
        fderiv ℝ f (Fin.cons a w) (Pi.single 0 1) ^ 2) ∂gaussianReal 0 1 := by
  let L₁ := finConsHeadCLM n
  have hcons₁ (a : ℝ) : (Fin.cons a w : Fin (n + 1) → ℝ) = Fin.cons (0 : ℝ) w + L₁ a := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [L₁, finConsHeadCLM, Pi.single_eq_of_ne]
  let c₀ : Fin (n + 1) → ℝ := Fin.cons (0 : ℝ) w
  let A₁ : ℝ →ᴬ[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousAffineMap.const ℝ ℝ c₀ + L₁.toContinuousAffineMap
  have hA₁ (a : ℝ) : A₁ a = Fin.cons a w := (hcons₁ a).symm
  have hFT1 : HasFTaylorSeriesUpToOn 3 (f ∘ A₁)
      (fun a k ↦ (ftaylorSeries ℝ f (A₁ a) k).compContinuousLinearMap fun _ ↦ A₁.contLinear)
      Set.univ := by
    simpa only [Set.preimage_univ] using
      (hf.ftaylorSeries.hasFTaylorSeriesUpToOn Set.univ).comp_continuousAffineMap A₁
  have hw_cd : ContDiff ℝ 3 (fun a ↦ f (Fin.cons a w)) := by
    have heq : (f ∘ A₁) = fun a ↦ f (Fin.cons a w) := funext fun a ↦ by simp [hA₁]
    rw [← heq]
    exact ((hasFTaylorSeriesUpToOn_univ_iff.mp hFT1).of_le (by norm_num)).contDiff (n := (3 : ℕ∞))
  have hM_iter {k : ℕ} (hk : k ≤ 3) (a : ℝ) :
      |deriv^[k] (fun a ↦ f (Fin.cons a w)) a| ≤ ‖iteratedFDeriv ℝ k f (Fin.cons a w)‖ := by
    rw [← iteratedDeriv_eq_iterate, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have heq : (f ∘ A₁) = fun a ↦ f (Fin.cons a w) := funext fun a ↦ by simp [hA₁]
    have hFT_k := ((hasFTaylorSeriesUpToOn_univ_iff.mp hFT1).eq_iteratedFDeriv
      (by exact_mod_cast hk) a).symm
    rw [heq, hA₁] at hFT_k; rw [hFT_k]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hlin : A₁.contLinear = L₁ := by simp [A₁]
    calc ‖iteratedFDeriv ℝ k f (Fin.cons a w)‖ * ∏ _ : Fin k, ‖A₁.contLinear‖
        ≤ ‖iteratedFDeriv ℝ k f (Fin.cons a w)‖ * ∏ _ : Fin k, (1 : ℝ) := by
          gcongr; rw [hlin]; exact norm_finConsHeadCLM_le n
      _ = ‖iteratedFDeriv ℝ k f (Fin.cons a w)‖ := by simp
  have hderiv_hw (a : ℝ) :
      deriv (fun a ↦ f (Fin.cons a w)) a = fderiv ℝ f (Fin.cons a w) (Pi.single 0 1) := by
    have heq : (f ∘ A₁) = fun a ↦ f (Fin.cons a w) := funext fun a ↦ by simp [hA₁]
    have hFT_1 := ((hasFTaylorSeriesUpToOn_univ_iff.mp hFT1).eq_iteratedFDeriv
      (by norm_num : (1 : ℕ∞ω) ≤ 3) a).symm
    rw [heq, hA₁] at hFT_1
    change iteratedFDeriv ℝ 1 (fun a ↦ f (Fin.cons a w)) a =
      (iteratedFDeriv ℝ 1 f (Fin.cons a w)).compContinuousLinearMap fun _ ↦ A₁.contLinear at hFT_1
    rw [← iteratedDeriv_one, iteratedDeriv_eq_iteratedFDeriv, hFT_1,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_one_apply]
    have hlin : A₁.contLinear 1 = Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
      simp [A₁, L₁, finConsHeadCLM]
    rw [hlin]
  simpa only [hderiv_hw] using bobkov_gaussianReal_zero_one hw_cd hδ0 hδ1
    (fun a ↦ hf_range _)
    (fun a ↦ (hM_iter (k := 1) (by norm_num) a).trans (by
      simpa [norm_iteratedFDeriv_one] using hM₁ (Fin.cons a w)))
    (fun a ↦ (hM_iter (k := 2) (by norm_num) a).trans (hM₂ _))
    (fun a ↦ (hM_iter (k := 3) le_rfl a).trans (hM₃ _))

private lemma bobkov_pi_avg_props {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} {δ M₁ M₂ M₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ) (hM₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) (hM₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) :
    let F : (Fin n → ℝ) → ℝ := fun w ↦ ∫ a, f (Fin.cons a w) ∂gaussianReal 0 1
    ContDiff ℝ 3 F ∧ (∀ w, δ ≤ F w ∧ F w ≤ 1 - δ) ∧ (∀ w, ‖fderiv ℝ F w‖ ≤ M₁) ∧
      (∀ w, ‖iteratedFDeriv ℝ 2 F w‖ ≤ M₂) ∧ (∀ w, ‖iteratedFDeriv ℝ 3 F w‖ ≤ M₃) ∧
      (∀ w i, fderiv ℝ F w (Pi.single i 1) =
        ∫ a, fderiv ℝ f (Fin.cons a w) (Pi.single i.succ 1) ∂gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let L₁ := finConsHeadCLM n
  let L₂ := finConsTailCLM n
  have hcons₁ (a : ℝ) (w : Fin n → ℝ) :
      (Fin.cons a w : Fin (n + 1) → ℝ) = Fin.cons (0 : ℝ) w + L₁ a := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [L₁, finConsHeadCLM, Pi.single_eq_of_ne]
  have hcons₂ (a : ℝ) (w : Fin n → ℝ) :
      (Fin.cons a w : Fin (n + 1) → ℝ) = Fin.cons a (0 : Fin n → ℝ) + L₂ w := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [L₂, finConsTailCLM]
  have hcons_cont (w : Fin n → ℝ) : Continuous (fun a ↦ (Fin.cons a w : Fin (n + 1) → ℝ)) := by
    rw [show (fun a ↦ (Fin.cons a w : Fin (n + 1) → ℝ)) =
        fun a ↦ Fin.cons (0 : ℝ) w + L₁ a from funext fun a ↦ hcons₁ a w]
    fun_prop
  have hf0 : ∀ x, |f x| ≤ 1 := fun x ↦ abs_le.mpr
    ⟨by linarith [(hf_range x).1], by linarith [(hf_range x).2]⟩
  have hM₁0 : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 0)
  let M : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | 1 => M₁ | 2 => M₂ | _ => M₃
  have hM_bound (x : Fin (n + 1) → ℝ) {k : ℕ} (hk : k ≤ 3) :
      ‖iteratedFDeriv ℝ k f x‖ ≤ M k := by
    interval_cases k
    · simpa [M, Real.norm_eq_abs] using hf0 x
    · simpa [M, norm_iteratedFDeriv_one] using hM₁ x
    · exact hM₂ x
    · exact hM₃ x
  let F : (Fin n → ℝ) → ℝ := fun w ↦ ∫ a, f (Fin.cons a w) ∂γ
  let p : (Fin n → ℝ) → ℝ → FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ := fun w a k ↦
    (iteratedFDeriv ℝ k f (Fin.cons a w)).compContinuousLinearMap (fun _ ↦ L₂)
  have hFT : HasFTaylorSeriesUpToOn 3 F (fun w k ↦ ∫ a, p w a k ∂γ) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := fun k _ ↦ M k) isOpen_univ
      (fun w _ k hk ↦ ?_) (.of_forall fun a w _ k hk ↦ ?_) (fun k _ ↦ integrable_const (M k))
      (.of_forall fun a ↦ ?_)
    · exact ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin k ↦ L₂)).continuous.comp
        ((hf.continuous_iteratedFDeriv hk).comp (hcons_cont w))).aestronglyMeasurable
    · have hk3 : k ≤ 3 := by exact_mod_cast hk
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      calc ‖iteratedFDeriv ℝ k f (Fin.cons a w)‖ * ∏ _ : Fin k, ‖L₂‖
          ≤ M k * ∏ _ : Fin k, (1 : ℝ) := by
            gcongr
            · exact (norm_nonneg _).trans (hM_bound (Fin.cons a w) hk3)
            · exact hM_bound (Fin.cons a w) hk3
            · exact norm_finConsTailCLM_le n
        _ = M k := by simp
    · let c_a : Fin (n + 1) → ℝ := Fin.cons a (0 : Fin n → ℝ)
      let A₂ : (Fin n → ℝ) →ᴬ[ℝ] (Fin (n + 1) → ℝ) :=
        ContinuousAffineMap.const ℝ (Fin n → ℝ) c_a + L₂.toContinuousAffineMap
      have hA₂ (w : Fin n → ℝ) : A₂ w = Fin.cons a w := (hcons₂ a w).symm
      have hlin : A₂.contLinear = L₂ := by simp [A₂]
      have hcomp := (hf.ftaylorSeries.hasFTaylorSeriesUpToOn Set.univ).comp_continuousAffineMap A₂
      change HasFTaylorSeriesUpToOn 3 (fun w ↦ f (Fin.cons a w))
        (fun w k ↦ (ftaylorSeries ℝ f (Fin.cons a w) k).compContinuousLinearMap fun _ ↦ L₂)
        Set.univ
      simpa only [Function.comp_def, Set.preimage_univ, hA₂, hlin] using hcomp
  have hF_cd : ContDiff ℝ 3 F :=
    ((hasFTaylorSeriesUpToOn_univ_iff.mp hFT).of_le (by norm_num)).contDiff (n := (3 : ℕ∞))
  have hF_range (w : Fin n → ℝ) : δ ≤ F w ∧ F w ≤ 1 - δ := by
    have hint : Integrable (fun a ↦ f (Fin.cons a w)) γ :=
      Integrable.of_bound (hf.continuous.comp (hcons_cont w)).aestronglyMeasurable 1
        (.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using hf0 _)
    exact ⟨(by simp [γ] : δ = ∫ _a, δ ∂γ).trans_le
        (integral_mono (integrable_const δ) hint fun a ↦ (hf_range _).1),
      (integral_mono hint (integrable_const (1 - δ)) fun a ↦ (hf_range _).2).trans_eq
        (by simp [γ])⟩
  have hF_iter_bound {k : ℕ} (hk : k ≤ 3) (w : Fin n → ℝ) : ‖iteratedFDeriv ℝ k F w‖ ≤ M k := by
    have heq := (hasFTaylorSeriesUpToOn_univ_iff.mp hFT).eq_iteratedFDeriv (by exact_mod_cast hk) w
    rw [← heq]
    refine (norm_integral_le_of_norm_le_const (μ := γ) (C := M k)
      (.of_forall fun a ↦ ?_)).trans_eq (by simp [γ])
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ k f (Fin.cons a w)‖ * ∏ _ : Fin k, ‖L₂‖
        ≤ M k * ∏ _ : Fin k, (1 : ℝ) := by
          gcongr
          · exact (norm_nonneg _).trans (hM_bound (Fin.cons a w) hk)
          · exact hM_bound (Fin.cons a w) hk
          · exact norm_finConsTailCLM_le n
      _ = M k := by simp
  refine ⟨hF_cd, hF_range, fun w ↦ by simpa [M] using hF_iter_bound (k := 1) (by norm_num) w,
    fun w ↦ hF_iter_bound (k := 2) (by norm_num) w, fun w ↦ hF_iter_bound (k := 3) le_rfl w,
    fun w i ↦ ?_⟩
  have heq1 := (hasFTaylorSeriesUpToOn_univ_iff.mp hFT).eq_iteratedFDeriv
    (by norm_num : (1 : ℕ∞ω) ≤ 3) w
  have hp_int : Integrable (fun a ↦ p w a 1) γ := by
    have hp_cont : Continuous (fun a ↦ p w a 1) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin 1 ↦ L₂)).continuous.comp
        ((hf.continuous_iteratedFDeriv (by norm_num)).comp (hcons_cont w))
    refine Integrable.of_bound hp_cont.aestronglyMeasurable M₁ (.of_forall fun a ↦ ?_)
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ 1 f (Fin.cons a w)‖ * ∏ _ : Fin 1, ‖L₂‖
        ≤ M₁ * 1 := mul_le_mul (by simpa [norm_iteratedFDeriv_one] using hM₁ _)
          (by simpa using norm_finConsTailCLM_le n) (by positivity) hM₁0
      _ = M₁ := mul_one _
  rw [← iteratedFDeriv_one_apply (𝕜 := ℝ) (f := F) (x := w) (fun _ ↦ Pi.single i 1),
    ← heq1, ContinuousMultilinearMap.integral_apply hp_int]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only [p, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_one_apply, L₂, finConsTailCLM]
  congr 1; ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp
  · by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne, hk, Fin.succ_inj]

/-- **Multivariate Bobkov inequality on product space**: for `n : ℕ` and any `C³` function
`f : (Fin n → ℝ) → ℝ` taking values in `[δ, 1 - δ]` (`0 < δ < 1 / 2`) with uniformly bounded
derivatives of orders `1, 2, 3`, `gaussianIsop (∫ x, f x ∂Measure.pi _) ≤
∫ x, √(gaussianIsop (f x)^2 + ∑ i, (fderiv ℝ f x (Pi.single i 1))^2) ∂Measure.pi _`. -/
theorem bobkov_pi_gaussianReal_zero_one :
    ∀ (n : ℕ) {f : (Fin n → ℝ) → ℝ} {δ M₁ M₂ M₃ : ℝ},
      ContDiff ℝ 3 f → 0 < δ → δ < 1 / 2 →
      (∀ x, δ ≤ f x ∧ f x ≤ 1 - δ) →
      (∀ x, ‖fderiv ℝ f x‖ ≤ M₁) →
      (∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) →
      (∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) →
      gaussianIsop (∫ x, f x ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ≤
        ∫ x, Real.sqrt (gaussianIsop (f x) ^ 2 +
          ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2) ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  | 0, f, δ, M₁, M₂, M₃, hf, _, _, _, _, _, _ => by
    have hconst (x : Fin 0 → ℝ) : f x = f 0 := congrArg f (Subsingleton.elim x 0)
    simp_rw [hconst, integral_const, probReal_univ, one_smul, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Real.sqrt_sq (gaussianIsop_nonneg _), integral_const,
      probReal_univ, one_smul, le_rfl]
  | n + 1, f, δ, M₁, M₂, M₃, hf, hδ0, hδ1, hf_range, hM₁, hM₂, hM₃ => by
    let γ : Measure ℝ := gaussianReal 0 1
    let γn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let γn1 : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1
    let L₁ := finConsHeadCLM n
    have hcons₁ (a : ℝ) (w : Fin n → ℝ) :
        (Fin.cons a w : Fin (n + 1) → ℝ) = Fin.cons (0 : ℝ) w + L₁ a := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [L₁, finConsHeadCLM, Pi.single_eq_of_ne]
    have hcons_cont (w : Fin n → ℝ) : Continuous (fun a ↦ (Fin.cons a w : Fin (n + 1) → ℝ)) := by
      rw [show (fun a ↦ (Fin.cons a w : Fin (n + 1) → ℝ)) =
          fun a ↦ Fin.cons (0 : ℝ) w + L₁ a from funext fun a ↦ hcons₁ a w]
      fun_prop
    have hf0 : ∀ x, |f x| ≤ 1 := fun x ↦ abs_le.mpr
      ⟨by linarith [(hf_range x).1], by linarith [(hf_range x).2]⟩
    let F : (Fin n → ℝ) → ℝ := fun w ↦ ∫ a, f (Fin.cons a w) ∂γ
    obtain ⟨hF_cd, hF_range, hF_M₁, hF_M₂, hF_M₃, hF_fderiv_eval⟩ :=
      bobkov_pi_avg_props hf hδ0 hδ1 hf_range hM₁ hM₂ hM₃
    have hF_ih := bobkov_pi_gaussianReal_zero_one n hF_cd hδ0 hδ1 hF_range hF_M₁ hF_M₂ hF_M₃
    have hpoint (w : Fin n → ℝ) :
        Real.sqrt (gaussianIsop (F w) ^ 2 + ∑ i, fderiv ℝ F w (Pi.single i 1) ^ 2) ≤
          ∫ a, Real.sqrt (gaussianIsop (f (Fin.cons a w)) ^ 2 +
            ∑ j, fderiv ℝ f (Fin.cons a w) (Pi.single j 1) ^ 2) ∂γ := by
      let A : ℝ → ℝ := fun a ↦ Real.sqrt (gaussianIsop (f (Fin.cons a w)) ^ 2 +
        fderiv ℝ f (Fin.cons a w) (Pi.single 0 1) ^ 2)
      let g : ℝ → Fin n → ℝ := fun a i ↦ fderiv ℝ f (Fin.cons a w) (Pi.single i.succ 1)
      have hA_int : Integrable A γ := by
        refine Integrable.of_bound
          ((((continuous_gaussianIsop.comp (hf.continuous.comp (hcons_cont w))).pow 2).add
            (((hf.continuous_fderiv (by norm_num)).comp (hcons_cont w)).clm_apply
              continuous_const |>.pow 2)).sqrt.aestronglyMeasurable)
          (gaussianIsop (1 / 2) + M₁) (.of_forall fun a ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc A a ≤ |gaussianIsop (f (Fin.cons a w))| +
              |fderiv ℝ f (Fin.cons a w) (Pi.single 0 1)| := sqrt_sq_add_sq_le _ _
          _ ≤ gaussianIsop (1 / 2) + M₁ := by
              rw [abs_of_nonneg (gaussianIsop_nonneg _)]
              exact add_le_add (gaussianIsop_le_half _) (abs_fderiv_single_le hM₁ _ 0)
      have hg_int (i : Fin n) : Integrable (fun a ↦ g a i) γ :=
        Integrable.of_bound
          ((((hf.continuous_fderiv (by norm_num)).comp (hcons_cont w)).clm_apply
            continuous_const).aestronglyMeasurable) M₁ (.of_forall fun a ↦
              by simpa [Real.norm_eq_abs] using abs_fderiv_single_le hM₁ (Fin.cons a w) i.succ)
      have hstep1 : Real.sqrt (gaussianIsop (F w) ^ 2 + ∑ i, fderiv ℝ F w (Pi.single i 1) ^ 2) ≤
          Real.sqrt ((∫ a, A a ∂γ) ^ 2 + ∑ i, (∫ a, g a i ∂γ) ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add
          (pow_le_pow_left₀ (gaussianIsop_nonneg _)
            (bobkov_pi_slice_bound hf hδ0 hδ1 hf_range hM₁ hM₂ hM₃ w) 2)
          (Finset.sum_le_sum fun i _ ↦ by rw [hF_fderiv_eval w i]))
      have hstep2 := l2_minkowski_integral hA_int hg_int
      have hsum_eq (a : ℝ) : A a ^ 2 + ∑ i, g a i ^ 2 =
          gaussianIsop (f (Fin.cons a w)) ^ 2 +
            ∑ j, fderiv ℝ f (Fin.cons a w) (Pi.single j 1) ^ 2 := by
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), Fin.sum_univ_succ]
        dsimp [g]; ring
      simp_rw [hsum_eq] at hstep2
      exact hstep1.trans hstep2
    let R : (Fin (n + 1) → ℝ) → ℝ := fun x ↦
      Real.sqrt (gaussianIsop (f x) ^ 2 + ∑ j, fderiv ℝ f x (Pi.single j 1) ^ 2)
    have hR_int := integrable_bobkovPiIntegrand hf hM₁
    have hR_prod_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ R (Fin.cons p.1 p.2))
        (γ.prod γn) := by
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) 0).symm
      exact (hmp.integrable_comp_of_integrable hR_int).congr (.of_forall fun p ↦ by
        rw [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons])
    have hf_prod_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2))
        (γ.prod γn) :=
      Measure.integrable_comp_finCons_of_abs_le γ hf.continuous.measurable hf0
    calc gaussianIsop (∫ x, f x ∂γn1)
        = gaussianIsop (∫ w, F w ∂γn) := by
          rw [Measure.integral_pi_fin_succ_eq_integral_integral_finCons γ f hf_prod_int]
      _ ≤ ∫ w, Real.sqrt (gaussianIsop (F w) ^ 2 + ∑ i, fderiv ℝ F w (Pi.single i 1) ^ 2) ∂γn :=
          hF_ih
      _ ≤ ∫ w, ∫ a, R (Fin.cons a w) ∂γ ∂γn :=
          integral_mono (integrable_bobkovPiIntegrand hF_cd hF_M₁)
            hR_prod_int.integral_prod_right hpoint
      _ = ∫ x, R x ∂γn1 :=
          (Measure.integral_pi_fin_succ_eq_integral_integral_finCons γ R hR_prod_int).symm

/-- **Bobkov's Gaussian functional isoperimetric inequality**: on any finite-dimensional real inner
product space `E` equipped with its standard Gaussian measure `stdGaussian E`, any `C³` function
`f : E → ℝ` taking values in `[δ, 1 - δ]` (`0 < δ < 1 / 2`) with uniformly bounded first, second,
and third Fréchet derivatives satisfies
`gaussianIsop (∫ x, f x ∂stdGaussian E) ≤
∫ x, √(gaussianIsop (f x)^2 + ‖fderiv ℝ f x‖^2) ∂stdGaussian E`. -/
theorem bobkov_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {δ M₁ M₂ M₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ)
    (hM₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂)
    (hM₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) :
    gaussianIsop (∫ x, f x ∂stdGaussian E) ≤
      ∫ x, Real.sqrt (gaussianIsop (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
  let n := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let φ : (Fin n → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (b i)
  have hφ_apply (x : Fin n → ℝ) : φ x = ∑ i, x i • b i := by simp [φ]
  have hφ_single (i : Fin n) : φ (Pi.single i 1) = b i := by
    rw [hφ_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hmap : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map φ = stdGaussian E := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b]
    congr 1; funext x; exact hφ_apply x
  let g : (Fin n → ℝ) → ℝ := f ∘ φ
  have hg_cd : ContDiff ℝ 3 g := hf.comp φ.contDiff
  have hg_iter {k : ℕ} (hk : k ≤ 3) {C : ℝ} (hC : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ C)
      (x : Fin n → ℝ) : ‖iteratedFDeriv ℝ k g x‖ ≤ C * ‖φ‖ ^ k := by
    rw [φ.iteratedFDeriv_comp_right hf x (by exact_mod_cast hk)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      mul_le_mul_of_nonneg_right (hC (φ x)) (pow_nonneg (norm_nonneg φ) k)
  have hg_M₁ (x : Fin n → ℝ) : ‖fderiv ℝ g x‖ ≤ M₁ * ‖φ‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) g]
    simpa using hg_iter (k := 1) (by norm_num) (fun y ↦ by simpa using hM₁ y) x
  have hpi := bobkov_pi_gaussianReal_zero_one n hg_cd hδ0 hδ1 (fun x ↦ hf_range (φ x))
    hg_M₁ (hg_iter (k := 2) (by norm_num) hM₂) (hg_iter (k := 3) le_rfl hM₃)
  have hgrad_eq (x : Fin n → ℝ) :
      ∑ i : Fin n, (fderiv ℝ g x (Pi.single i 1)) ^ 2 = ‖fderiv ℝ f (φ x)‖ ^ 2 := by
    rw [b.norm_dual (fderiv ℝ f (φ x))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : fderiv ℝ g x = (fderiv ℝ f (φ x)).comp φ :=
      ((hf.differentiable (by norm_num) (φ x)).hasFDerivAt.comp x φ.hasFDerivAt).fderiv
    rw [hd, ContinuousLinearMap.comp_apply, hφ_single i]
  have hf_int : AEStronglyMeasurable f (stdGaussian E) := hf.continuous.aestronglyMeasurable
  have hR_int : AEStronglyMeasurable
      (fun y ↦ Real.sqrt (gaussianIsop (f y) ^ 2 + ‖fderiv ℝ f y‖ ^ 2)) (stdGaussian E) :=
    (((continuous_gaussianIsop.comp hf.continuous).pow 2).add
      ((hf.continuous_fderiv (by norm_num)).norm.pow 2)).sqrt.aestronglyMeasurable
  rw [← hmap, integral_map φ.continuous.measurable.aemeasurable (hmap.symm ▸ hf_int),
    integral_map φ.continuous.measurable.aemeasurable (hmap.symm ▸ hR_int)]
  simpa only [g, Function.comp_apply, hgrad_eq] using hpi

/-- **Bobkov's Gaussian functional isoperimetric inequality on `[0, 1]`**: extension of
`PaperLib.ProbabilityTheory.bobkov_stdGaussian` to any `C³` function `f : E → ℝ` taking values in
`[0, 1]` with uniformly bounded derivatives of orders `1, 2, 3`. -/
theorem bobkov_stdGaussian_of_mem_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {M₁ M₂ M₃ : ℝ}
    (hf : ContDiff ℝ 3 f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hM₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂)
    (hM₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) :
    gaussianIsop (∫ x, f x ∂stdGaussian E) ≤
      ∫ x, Real.sqrt (gaussianIsop (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
  let η : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 4)
  let g : ℕ → E → ℝ := fun k x ↦ (1 - 2 * η k) * f x + η k
  have hη_pos (k : ℕ) : 0 < η k := by dsimp [η]; positivity
  have hη_lt (k : ℕ) : η k < 1 / 2 := by
    dsimp [η]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc_pos (k : ℕ) : 0 < 1 - 2 * η k := by linarith [hη_lt k]
  have hc_le (k : ℕ) : 1 - 2 * η k ≤ 1 := by linarith [hη_pos k]
  have hstep (k : ℕ) :
      gaussianIsop (∫ x, g k x ∂stdGaussian E) ≤
        ∫ x, Real.sqrt (gaussianIsop (g k x) ^ 2 + ‖fderiv ℝ (g k) x‖ ^ 2) ∂stdGaussian E := by
    have hg_cd : ContDiff ℝ 3 (g k) := (contDiff_const.mul hf).add contDiff_const
    have hg_range (x : E) : η k ≤ g k x ∧ g k x ≤ 1 - η k :=
      ⟨by dsimp [g]; nlinarith [(hf_range x).1, hc_pos k],
       by dsimp [g]; nlinarith [(hf_range x).2, hc_pos k]⟩
    have hg_iter {m : ℕ} (hm : m ≤ 3) (hm0 : 0 < m) {C : ℝ}
        (hC : ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C) (x : E) :
        ‖iteratedFDeriv ℝ m (g k) x‖ ≤ C := by
      have hm_cd : ContDiff ℝ m f := hf.of_le (by exact_mod_cast hm)
      have heq : iteratedFDeriv ℝ m (g k) x = (1 - 2 * η k) • iteratedFDeriv ℝ m f x := by
        have hsmul : ContDiffAt ℝ m ((1 - 2 * η k) • f) x :=
          (hm_cd.const_smul (1 - 2 * η k)).contDiffAt
        change iteratedFDeriv ℝ m (((1 - 2 * η k) • f) + fun _ ↦ η k) x = _
        rw [iteratedFDeriv_add_apply hsmul contDiff_const.contDiffAt,
          iteratedFDeriv_const_of_ne hm0.ne', Pi.zero_apply, add_zero,
          iteratedFDeriv_const_smul_apply hm_cd.contDiffAt]
      rw [heq, norm_smul, Real.norm_of_nonneg (hc_pos k).le]
      exact (mul_le_mul_of_nonneg_right (hc_le k) (norm_nonneg _)).trans
        (by simpa using hC x)
    refine bobkov_stdGaussian hg_cd (hη_pos k) (hη_lt k) hg_range
      (fun x ↦ by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hg_iter (by norm_num) one_pos (fun y ↦ by simpa using hM₁ y) x)
      (fun x ↦ hg_iter (by norm_num) two_pos hM₂ x)
      (fun x ↦ hg_iter le_rfl (by norm_num) hM₃ x)
  have hη_tend : Tendsto η atTop (𝓝 0) := by
    have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
    refine hcomp.congr fun k ↦ ?_; dsimp [η]; push_cast; ring
  have hLHS_tend : Tendsto (fun k ↦ gaussianIsop (∫ x, g k x ∂stdGaussian E)) atTop
      (𝓝 (gaussianIsop (∫ x, f x ∂stdGaussian E))) := by
    refine continuous_gaussianIsop.continuousAt.tendsto.comp ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((contDiff_const.mul hf).add contDiff_const).continuous.aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by nlinarith [hη_pos k, hc_pos k, (hf_range x).1],
        by nlinarith [hη_pos k, hc_pos k, (hf_range x).2]⟩
    · simpa [g] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (hη_tend.const_mul 2)).mul_const (f x)).add
          hη_tend
  have hRHS_tend : Tendsto
      (fun k ↦ ∫ x, Real.sqrt (gaussianIsop (g k x) ^ 2 + ‖fderiv ℝ (g k) x‖ ^ 2) ∂stdGaussian E)
      atTop (𝓝 (∫ x, Real.sqrt (gaussianIsop (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ gaussianIsop (1 / 2) + M₁)
      (fun k ↦ ?_) (integrable_const _) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have hgk_cd : ContDiff ℝ 3 (g k) := (contDiff_const.mul hf).add contDiff_const
      exact (((continuous_gaussianIsop.comp hgk_cd.continuous).pow 2).add
        ((hgk_cd.continuous_fderiv (by norm_num)).norm.pow 2)).sqrt.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hfd_le : ‖fderiv ℝ (g k) x‖ ≤ M₁ := by
        have hfd_eq : fderiv ℝ (g k) x = (1 - 2 * η k) • fderiv ℝ f x :=
          (((hf.differentiable (by norm_num) x).hasFDerivAt.const_mul
            (1 - 2 * η k)).add_const (η k)).fderiv
        rw [hfd_eq, norm_smul, Real.norm_of_nonneg (hc_pos k).le]
        exact (mul_le_mul_of_nonneg_right (hc_le k) (norm_nonneg _)).trans
          (by simpa using hM₁ x)
      calc Real.sqrt (gaussianIsop (g k x) ^ 2 + ‖fderiv ℝ (g k) x‖ ^ 2)
          ≤ Real.sqrt (gaussianIsop (1 / 2) ^ 2 + M₁ ^ 2) :=
            Real.sqrt_le_sqrt (add_le_add
              (pow_le_pow_left₀ (gaussianIsop_nonneg _) (gaussianIsop_le_half _) 2)
              (pow_le_pow_left₀ (norm_nonneg _) hfd_le 2))
        _ ≤ |gaussianIsop (1 / 2)| + |M₁| := sqrt_sq_add_sq_le _ _
        _ = gaussianIsop (1 / 2) + M₁ := by
            rw [abs_of_nonneg (gaussianIsop_nonneg _),
              abs_of_nonneg (le_trans (norm_nonneg _) (hM₁ 0))]
    · have hfd_eq (k : ℕ) : fderiv ℝ (g k) x = (1 - 2 * η k) • fderiv ℝ f x :=
        (((hf.differentiable (by norm_num) x).hasFDerivAt.const_mul
          (1 - 2 * η k)).add_const (η k)).fderiv
      have hg_tend : Tendsto (fun k ↦ g k x) atTop (𝓝 (f x)) := by
        simpa [g] using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub (hη_tend.const_mul 2)).mul_const (f x)).add
            hη_tend
      have hfd_tend : Tendsto (fun k ↦ ‖fderiv ℝ (g k) x‖) atTop (𝓝 ‖fderiv ℝ f x‖) := by
        simp_rw [hfd_eq, norm_smul, Real.norm_of_nonneg (hc_pos _).le]
        simpa using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (hη_tend.const_mul 2)).mul_const ‖fderiv ℝ f x‖
      exact ((continuous_gaussianIsop.continuousAt.tendsto.comp hg_tend).pow 2 |>.add
        (hfd_tend.pow 2)).sqrt
  exact le_of_tendsto_of_tendsto' hLHS_tend hRHS_tend hstep

end MultivariateBobkov

/-! ### 4. Concrete Equality and Non-Vacuity Checks -/

section NonVacuity

/-- Equality check for `PaperLib.ProbabilityTheory.bobkov_gaussianReal_zero_one` on the constant
function `x ↦ 1 / 2`. -/
theorem bobkov_gaussianReal_zero_one_const_half :
    gaussianIsop (∫ _x, (1 / 2 : ℝ) ∂gaussianReal 0 1) =
      ∫ x, Real.sqrt (gaussianIsop ((fun _ : ℝ ↦ (1 / 2 : ℝ)) x) ^ 2 +
        deriv (fun _ : ℝ ↦ (1 / 2 : ℝ)) x ^ 2) ∂gaussianReal 0 1 := by
  have hle := bobkov_gaussianReal_zero_one (f := fun _ ↦ (1 / 2 : ℝ)) (δ := 1 / 4)
    (M₁ := 0) (M₂ := 0) (M₃ := 0) contDiff_const (by norm_num) (by norm_num)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hge : ∫ x, Real.sqrt (gaussianIsop ((fun _ : ℝ ↦ (1 / 2 : ℝ)) x) ^ 2 +
      deriv (fun _ : ℝ ↦ (1 / 2 : ℝ)) x ^ 2) ∂gaussianReal 0 1 ≤
      gaussianIsop (∫ _x, (1 / 2 : ℝ) ∂gaussianReal 0 1) := by simp
  exact le_antisymm hle hge

/-- Non-constant non-vacuity check for `PaperLib.ProbabilityTheory.bobkov_gaussianReal_zero_one`:
`f x = 1 / 2 + Real.sin x / 4` satisfies all `C³`, `[1 / 4, 3 / 4]` range, and uniform
derivative bounds. -/
theorem bobkov_gaussianReal_zero_one_sin :
    gaussianIsop (∫ x, (1 / 2 + Real.sin x / 4) ∂gaussianReal 0 1) ≤
      ∫ x, Real.sqrt (gaussianIsop (1 / 2 + Real.sin x / 4) ^ 2 +
        deriv (fun y ↦ 1 / 2 + Real.sin y / 4) x ^ 2) ∂gaussianReal 0 1 := by
  let f : ℝ → ℝ := fun x ↦ 1 / 2 + Real.sin x / 4
  have hf : ContDiff ℝ 3 f := contDiff_const.add (Real.contDiff_sin.div_const 4)
  have hd1 (x : ℝ) : deriv f x = Real.cos x / 4 := by
    have h := ((Real.hasDerivAt_sin x).div_const 4).const_add (1 / 2)
    rw [h.deriv]
  have hd2 (x : ℝ) : deriv^[2] f x = -Real.sin x / 4 := by
    change deriv (deriv f) x = _
    rw [show deriv f = fun y ↦ Real.cos y / 4 from funext hd1]
    have h := (Real.hasDerivAt_cos x).div_const 4
    rw [h.deriv]
  have hd3 (x : ℝ) : deriv^[3] f x = -Real.cos x / 4 := by
    change deriv (deriv^[2] f) x = _
    rw [show deriv^[2] f = fun y ↦ -Real.sin y / 4 from funext hd2]
    have h := (Real.hasDerivAt_sin x).neg.div_const 4
    simp
  exact bobkov_gaussianReal_zero_one hf (δ := 1 / 4) (M₁ := 1 / 4) (M₂ := 1 / 4) (M₃ := 1 / 4)
    (by norm_num) (by norm_num)
    (fun x ↦ ⟨by linarith [Real.neg_one_le_sin x], by linarith [Real.sin_le_one x]⟩)
    (fun x ↦ by
      rw [hd1 x, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one x) (by norm_num))
    (fun x ↦ by
      rw [hd2 x, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (by norm_num))
    (fun x ↦ by
      rw [hd3 x, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one x) (by norm_num))

end NonVacuity

end PaperLib.ProbabilityTheory

end
