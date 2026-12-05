module

public import PaperLib.InformationTheory.Entropy.Euclidean

import PaperLib.InformationTheory.FisherInformation.StamInequality
import TauCeti.Analysis.Convolution.Density
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.LinearAlgebra.Matrix.Trace.Square
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Heat-Flow Entropy Evolution, Costa Concavity, Blachman–Stam, Shannon EPI, and Nash's Inequality

Coordinate-free linear heat and nonlinear porous-medium PDE predicates, Euclidean density
convolution moment laws, measure-convolution bridge, and heat-flow second-moment growth,
logarithmic divergence and score–position Cauchy–Schwarz bounds, Blachman–Stam algebra, matrix
trace–Frobenius inequality, Costa entropy-power concavity and Stam EPI deficit monotonicity,
the entropy-isoperimetric / logarithmic Sobolev / Nash inequality bridge (with unconditional 1D
Nash inequalities), and unconditional 1D Blachman–Stam and Shannon entropy power inequalities for
`densityConv` on `ℝ` and `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `IsHeatEquationSolution`, `isHeatEquationSolution_def`, `isHeatEquationSolution_iff`,
  `isHeatEquationSolution_const`, `isHeatEquationSolution_isotropicGaussianPDF_two_mul`,
  `exists_nontrivial_isHeatEquationSolution`, `exists_not_isHeatEquationSolution`,
  `IsPorousMediumSolution`, `isPorousMediumSolution_def`, `isPorousMediumSolution_iff`,
  `isPorousMediumSolution_one_iff_isHeatEquationSolution`, `isPorousMediumSolution_const`,
  `exists_nontrivial_isPorousMediumSolution`, `exists_not_isPorousMediumSolution`.
- `densityConv`, `densityConv_def`, `densityConv_apply`, `densityConv_nonneg`,
  `integrable_densityConv`, `integral_densityConv`, `isProbabilityDensity_densityConv`,
  `hasFiniteSecondMoment_densityConv`, `withDensity_densityConv`, `withDensity_densityConv_real`,
  `densityConv_comp_linearIsometryEquiv`, `densityFirstMoment_densityConv`,
  `densitySecondMoment_densityConv`,
  `densitySecondMoment_densityConv_isotropicGaussianPDF_two_mul`,
  `hasDerivAt_densitySecondMoment_heatFlow`.
- `fderiv_eq_mul_fderiv_log`, `sq_integral_fderiv_log_apply_self_mul_le`,
  `abs_integral_fderiv_log_apply_self_mul_le_sqrt_mul_sqrt`,
  `hasDerivAt_sqrt_densitySecondMoment`, `sqrt_densitySecondMoment_deriv_le_sqrt_fisherInfo`.
- `inv_le_inv_add_inv_of_quadratic_bound`, `inv_eq_inv_add_inv_iff_of_quadratic_bound`,
  `sq_trace_div_le_sum_sq`, `sq_trace_div_eq_sum_sq_iff`, `hasDerivAt_exp_two_div_mul`,
  `hasDerivAt_deriv_exp_two_div_mul`, `second_deriv_exp_two_div_mul_nonpos`,
  `second_deriv_exp_two_div_mul_eq_zero_iff`, `isoperimetric_entropy_of_antitone_tendsto`,
  `shannonEntropyPower_deficit_deriv_nonpos_of_blachmanStam`,
  `shannonEntropyPower_deficit_deriv_eq_zero_iff_of_blachmanStam`,
  `shannonEntropyPower_ineq_of_deficit_tendsto_zero`.
- `isoperimetric_entropy_iff_log_sobolev`, `shannonDiffEntropy_le_two_mul_log_integral_sqrt`,
  `shannonEntropyPower_le_integral_sqrt_rpow`, `nash_inequality_of_isoperimetric`,
  `nash_inequality_real`, `nash_inequality_fin1`.
- `inv_fisherInfoQuot_add_le_densityConv_real`, `inv_fisherInfo_add_le_densityConv_real`,
  `inv_fisherInfoQuot_densityConv_eq_iff_real`, `inv_fisherInfoQuot_add_le_densityConv_fin1`,
  `inv_fisherInfo_add_le_densityConv_fin1`, `shannonEntropyPower_add_le_densityConv_real`,
  `shannonEntropyPower_add_le_densityConv_fin1`.
-/

@[expose] public section
open Filter InnerProductSpace Laplacian MeasureTheory Real Set
open scoped Convolution ENNReal MeasureTheory RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

/-! ### Linear Heat Equation and Nonlinear Porous Medium Equation Predicates -/
section DiffusionPredicates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinate-free linear heat equation `∂ₜ u(t, x) = Δ u(t, x)` for `t > 0` and `x : E`. -/
def IsHeatEquationSolution (u : ℝ → E → ℝ) : Prop :=
  ∀ t > 0, ∀ x : E, HasDerivAt (fun s ↦ u s x) (Δ (u t) x) t

theorem isHeatEquationSolution_def (u : ℝ → E → ℝ) :
    IsHeatEquationSolution u =
      (∀ t > 0, ∀ x : E, HasDerivAt (fun s ↦ u s x) (Δ (u t) x) t) := rfl

@[simp, grind =] theorem isHeatEquationSolution_iff {u : ℝ → E → ℝ} :
    IsHeatEquationSolution u ↔
      ∀ t > 0, ∀ x : E, HasDerivAt (fun s ↦ u s x) (Δ (u t) x) t := Iff.rfl

/-- Constant functions solve the linear heat equation. -/
theorem isHeatEquationSolution_const (c : ℝ) : IsHeatEquationSolution (fun _ (_ : E) ↦ c) :=
  fun t _ x ↦ by simpa [laplacian_const] using hasDerivAt_const t c

/-- The fundamental isotropic Gaussian `u(t, x) = M_{2t}(x)` solves the linear heat equation. -/
theorem isHeatEquationSolution_isotropicGaussianPDF_two_mul :
    IsHeatEquationSolution (fun t (x : E) ↦ isotropicGaussianPDF (2 * t) x) := by
  intro t ht x
  dsimp only
  have h2t : 0 < 2 * t := by positivity
  have hslice : (fun y : E ↦ isotropicGaussianPDF (2 * t) y) = TauCeti.heatKernel t :=
    funext fun y ↦ by rw [isotropicGaussianPDF_of_pos h2t, mul_div_cancel_left₀ t two_ne_zero]
  have hev : (fun s : ℝ ↦ isotropicGaussianPDF (2 * s) x) =ᶠ[𝓝 t]
      fun s ↦ TauCeti.heatKernel s x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have h2s : 0 < 2 * s := mul_pos two_pos hs
    rw [isotropicGaussianPDF_of_pos h2s, mul_div_cancel_left₀ s two_ne_zero]
  rw [hslice]
  exact (TauCeti.hasDerivAt_heatKernel ht x).congr_of_eventuallyEq hev

/-- Positive non-constant witness on `EuclideanSpace ℝ (Fin 2)` for `IsHeatEquationSolution`. -/
theorem exists_nontrivial_isHeatEquationSolution :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsHeatEquationSolution u ∧ u 1 0 ≠ u 2 0 := by
  refine ⟨fun t x ↦ isotropicGaussianPDF (2 * t) x,
    isHeatEquationSolution_isotropicGaussianPDF_two_mul, ?_⟩
  dsimp only
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [isotropicGaussianPDF_apply (by positivity), isotropicGaussianPDF_apply (by positivity), hdim]
  simp only [Nat.cast_ofNat, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  have h1 : (-(2 : ℝ) / 2) = -1 := by norm_num
  rw [h1, Real.rpow_neg_one, Real.rpow_neg_one]
  intro heq
  have hinv := inv_injective heq
  linarith [Real.pi_pos]

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` for `IsHeatEquationSolution`. -/
theorem exists_not_isHeatEquationSolution :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ, ¬ IsHeatEquationSolution u := by
  refine ⟨fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦ t, fun h ↦ ?_⟩
  have hd := h 1 one_pos 0
  rw [laplacian_const] at hd
  exact one_ne_zero (hd.unique (hasDerivAt_id 1)).symm

/-- Coordinate-free nonlinear porous-medium / fast-diffusion equation
`∂ₜ v(t, x) = Δ (v(t, ·)^p)(x)` for all `t > 0` and `x : E`. -/
def IsPorousMediumSolution (p : ℝ) (v : ℝ → E → ℝ) : Prop :=
  ∀ t > 0, ∀ x : E, HasDerivAt (fun s ↦ v s x) (Δ (fun y ↦ (v t y) ^ p) x) t

theorem isPorousMediumSolution_def (p : ℝ) (v : ℝ → E → ℝ) :
    IsPorousMediumSolution p v =
      (∀ t > 0, ∀ x : E, HasDerivAt (fun s ↦ v s x) (Δ (fun y ↦ (v t y) ^ p) x) t) := rfl

@[simp, grind =] theorem isPorousMediumSolution_iff {p : ℝ} {v : ℝ → E → ℝ} :
    IsPorousMediumSolution p v ↔
      ∀ t > 0, ∀ x : E, HasDerivAt (fun s ↦ v s x) (Δ (fun y ↦ (v t y) ^ p) x) t := Iff.rfl

/-- At `p = 1`, `IsPorousMediumSolution 1 v` coincides with `IsHeatEquationSolution v`. -/
theorem isPorousMediumSolution_one_iff_isHeatEquationSolution (v : ℝ → E → ℝ) :
    IsPorousMediumSolution 1 v ↔ IsHeatEquationSolution v := by
  simp only [isPorousMediumSolution_iff, isHeatEquationSolution_iff, Real.rpow_one]

/-- Constant functions solve the porous-medium equation for every exponent `p : ℝ`. -/
theorem isPorousMediumSolution_const (p c : ℝ) :
    IsPorousMediumSolution p (fun _ (_ : E) ↦ c) :=
  fun t _ x ↦ by simpa [laplacian_const] using hasDerivAt_const t c

/-- Positive non-constant witness on `EuclideanSpace ℝ (Fin 2)` for `IsPorousMediumSolution 1`. -/
theorem exists_nontrivial_isPorousMediumSolution :
    ∃ (p : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < p ∧ IsPorousMediumSolution p v ∧ v 1 0 ≠ v 2 0 := by
  obtain ⟨u, hu, hne⟩ := exists_nontrivial_isHeatEquationSolution
  exact ⟨1, u, one_pos, (isPorousMediumSolution_one_iff_isHeatEquationSolution u).mpr hu, hne⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` for `IsPorousMediumSolution p` (every `p`). -/
theorem exists_not_isPorousMediumSolution (p : ℝ) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ, ¬ IsPorousMediumSolution p v := by
  refine ⟨fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦ t, fun h ↦ ?_⟩
  have hd := h 1 one_pos 0
  rw [laplacian_const] at hd
  exact one_ne_zero (hd.unique (hasDerivAt_id 1)).symm
end DiffusionPredicates

/-! ### Convolution Moments and Heat-Flow Second-Moment Evolution -/
section ConvolutionMoments
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Real Euclidean convolution `(f ⋆ g)(x) = ∫ y, f y * g (x - y)` wrt Lebesgue measure. -/
def densityConv (f g : E → ℝ) (x : E) : ℝ := (f ⋆ g) x

theorem densityConv_def (f g : E → ℝ) (x : E) :
    densityConv f g x = ∫ y : E, f y * g (x - y) := rfl

@[simp, grind =] theorem densityConv_apply (f g : E → ℝ) (x : E) :
    densityConv f g x = ∫ y : E, f y * g (x - y) := rfl

theorem densityConv_nonneg {f g : E → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (x : E) : 0 ≤ densityConv f g x :=
  integral_nonneg fun y ↦ mul_nonneg (hf y) (hg (x - y))

/-- Integrability of `densityConv f g` from integrability of `f` and `g`. -/
theorem integrable_densityConv {f g : E → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) : Integrable (densityConv f g) volume :=
  hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg

/-- Mass preservation under convolution: `∫ (f ⋆ g) = (∫ f) * (∫ g)`. -/
theorem integral_densityConv {f g : E → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    ∫ x, densityConv f g x = (∫ x, f x) * ∫ x, g x := by
  simpa [densityConv] using
    MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

/-- Convolution preserves Lebesgue probability densities. -/
theorem isProbabilityDensity_densityConv {f g : E → ℝ} (hf : IsProbabilityDensity f)
    (hg : IsProbabilityDensity g) : IsProbabilityDensity (densityConv f g) :=
  ⟨densityConv_nonneg hf.nonneg hg.nonneg, integrable_densityConv hf.integrable hg.integrable, by
    rw [integral_densityConv hf.integrable hg.integrable, hf.integral_eq_one, hg.integral_eq_one,
      mul_one]⟩

/-- Convolution of Lebesgue probability density measures equals the measure with density
`densityConv f g`: `(f dx) ∗ (g dx) = (f ⋆ g) dx` on any finite-dimensional Euclidean space `E`. -/
theorem withDensity_densityConv {f g : E → ℝ} (hf : IsProbabilityDensity f)
    (hg : IsProbabilityDensity g) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (densityConv f g x) := by
  let f' : E → ℝ := fun x ↦ max (hf.integrable.aestronglyMeasurable.mk f x) 0
  let g' : E → ℝ := fun x ↦ max (hg.integrable.aestronglyMeasurable.mk g x) 0
  have hf'_m : Measurable f' :=
    hf.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hg'_m : Measurable g' :=
    hg.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hf'_nn : (0 : E → ℝ) ≤ f' := fun _ ↦ le_max_right _ _
  have hg'_nn : (0 : E → ℝ) ≤ g' := fun _ ↦ le_max_right _ _
  have hf_ae : f =ᵐ[volume] f' := hf.integrable.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [f']; rw [← hx, max_eq_left (hf.nonneg x)]
  have hg_ae : g =ᵐ[volume] g' := hg.integrable.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [g']; rw [← hx, max_eq_left (hg.nonneg x)]
  have hf'_int : Integrable f' volume := hf.integrable.congr hf_ae
  have hg'_int : Integrable g' volume := hg.integrable.congr hg_ae
  have hconv_eq (x : E) :
      (f' ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g') x = densityConv f g x := by
    rw [convolution_def, densityConv_apply]
    refine integral_congr_ae ?_
    have hsub : (fun y : E ↦ g' (x - y)) =ᵐ[volume] fun y ↦ g (x - y) :=
      (Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving.ae_eq_comp
        hg_ae.symm
    filter_upwards [hf_ae.symm, hsub] with y hfy hgy
    simp only [ContinuousLinearMap.mul_apply', hfy, hgy]
  have hμf : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (f' x) :=
    withDensity_congr_ae (hf_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hμg : (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (g' x) :=
    withDensity_congr_ae (hg_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  rw [hμf, hμg,
    MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution hf'_m hg'_m hf'_nn hg'_nn
      (hf'_int.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hg'_int)]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal (hconv_eq x))

/-- One-dimensional specialization of `withDensity_densityConv` on `ℝ`:
`(f dx) ∗ (g dx) = (f ⋆ g) dx`. -/
theorem withDensity_densityConv_real {f g : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hg : IsProbabilityDensity g) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (densityConv f g x) :=
  withDensity_densityConv hf hg

/-- Linear isometry equivariance of Euclidean density convolution:
`densityConv (f ∘ e) (g ∘ e) x = densityConv f g (e x)`. -/
theorem densityConv_comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (f g : F → ℝ) (x : E) :
    densityConv (f ∘ e) (g ∘ e) x = densityConv f g (e x) := by
  rw [densityConv_apply, densityConv_apply,
    ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun y ↦ f y * g (e x - y))]
  congr 1; funext s; simp only [Function.comp_apply, map_sub]

private lemma integrable_norm_mul_of_hasFiniteSecondMoment {f : E → ℝ}
    (hf : HasFiniteSecondMoment f) : Integrable (fun x : E ↦ f x • x) volume := by
  refine (hf.1.integrable.add hf.2).mono'
    (hf.1.integrable.aestronglyMeasurable.smul aestronglyMeasurable_id)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hf.1.nonneg x)]
  have h1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  dsimp only [Pi.add_apply]; nlinarith [hf.1.nonneg x]

private noncomputable def subSndEquiv : E × E ≃ᵐ E × E where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := Prod.ext (sub_add_cancel p.1 p.2) rfl
  right_inv p := Prod.ext (add_sub_cancel_right p.1 p.2) rfl
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

private lemma integral_conv_weight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f g : E → ℝ} {ψ : E → F}
    (hprod : Integrable (fun p : E × E ↦ (f p.2 * g p.1) • ψ (p.1 + p.2))
      (volume.prod volume)) :
    Integrable (fun x : E ↦ densityConv f g x • ψ x) volume ∧
      ∫ x : E, densityConv f g x • ψ x =
        ∫ p : E × E, (f p.2 * g p.1) • ψ (p.1 + p.2) ∂(volume.prod volume) := by
  have hmp : MeasurePreserving (subSndEquiv (E := E))
      (volume.prod volume) (volume.prod volume) := by
    change MeasurePreserving (fun p : E × E ↦ (p.1 - p.2, p.2)) _ _
    exact measurePreserving_sub_prod (volume : Measure E) (volume : Measure E)
  have hemb := (subSndEquiv (E := E)).measurableEmbedding
  have hcoe (p : E × E) : subSndEquiv (E := E) p = (p.1 - p.2, p.2) := rfl
  have hsub : Integrable (fun p : E × E ↦ (f p.2 * g (p.1 - p.2)) • ψ p.1)
      (volume.prod volume) := by
    refine ((hmp.integrable_comp_emb hemb).mpr hprod).congr (ae_of_all _ fun p ↦ ?_)
    simp only [Function.comp_apply, hcoe, sub_add_cancel]
  have hinner : (fun x : E ↦ ∫ y : E, (f y * g (x - y)) • ψ x) =
      fun x : E ↦ densityConv f g x • ψ x := funext fun x ↦ by
    rw [densityConv_apply, integral_smul_const]
  refine ⟨hinner ▸ hsub.integral_prod_left, ?_⟩
  calc ∫ x : E, densityConv f g x • ψ x
      = ∫ x : E, ∫ y : E, (f y * g (x - y)) • ψ x := by rw [← hinner]
    _ = ∫ p : E × E, (f p.2 * g (p.1 - p.2)) • ψ p.1 ∂(volume.prod volume) :=
        (integral_prod _ hsub).symm
    _ = ∫ p : E × E,
          (fun q : E × E ↦ (f q.2 * g q.1) • ψ (q.1 + q.2)) (subSndEquiv (E := E) p)
          ∂(volume.prod volume) :=
        integral_congr_ae (ae_of_all _ fun p ↦ by simp only [hcoe, sub_add_cancel])
    _ = ∫ p : E × E, (f p.2 * g p.1) • ψ (p.1 + p.2) ∂(volume.prod volume) :=
        hmp.integral_comp hemb (fun q : E × E ↦ (f q.2 * g q.1) • ψ (q.1 + q.2))

/-- First-moment additivity under convolution of finite-second-moment probability densities. -/
theorem densityFirstMoment_densityConv {f g : E → ℝ} (hf : HasFiniteSecondMoment f)
    (hg : HasFiniteSecondMoment g) :
    densityFirstMoment (densityConv f g) = densityFirstMoment f + densityFirstMoment g := by
  have hf1 : Integrable (fun y : E ↦ f y • y) volume :=
    integrable_norm_mul_of_hasFiniteSecondMoment hf
  have hg1 : Integrable (fun z : E ↦ g z • z) volume :=
    integrable_norm_mul_of_hasFiniteSecondMoment hg
  have hA : Integrable (fun p : E × E ↦ f p.2 • (g p.1 • p.1)) (volume.prod volume) :=
    (hf.1.integrable.smul_prod hg1).swap
  have hB : Integrable (fun p : E × E ↦ g p.1 • (f p.2 • p.2)) (volume.prod volume) :=
    hg.1.integrable.smul_prod hf1
  have hsum : (fun p : E × E ↦ (f p.2 * g p.1) • (p.1 + p.2)) =
      fun p : E × E ↦ f p.2 • (g p.1 • p.1) + g p.1 • (f p.2 • p.2) :=
    funext fun p ↦ by rw [smul_add, mul_smul, mul_comm (f p.2) (g p.1), mul_smul]
  have hAB : Integrable (fun p : E × E ↦ (f p.2 * g p.1) • (p.1 + p.2)) (volume.prod volume) :=
    (hA.add hB).congr (ae_of_all _ fun p ↦ by
      dsimp only [Pi.add_apply]; rw [smul_add, mul_smul, mul_comm (f p.2) (g p.1), mul_smul])
  have hmain := (integral_conv_weight (ψ := fun x : E ↦ x) hAB).2
  have hswap : ∫ p : E × E, f p.2 • (g p.1 • p.1) ∂(volume.prod volume) =
      ∫ p : E × E, f p.1 • (g p.2 • p.2) ∂(volume.prod volume) :=
    integral_prod_swap (fun p : E × E ↦ f p.1 • (g p.2 • p.2))
  rw [densityFirstMoment_def, densityFirstMoment_def, densityFirstMoment_def, hmain, hsum,
    integral_add hA hB, hswap,
    integral_prod_smul f (fun z : E ↦ g z • z),
    integral_prod_smul g (fun y : E ↦ f y • y),
    hf.1.integral_eq_one, hg.1.integral_eq_one, one_smul, one_smul, add_comm]

/-- Second-moment evolution law under convolution of finite-second-moment densities:
`E(f ⋆ g) = E(f) + 2 ⟪m(f), m(g)⟫ + E(g)` and `HasFiniteSecondMoment (f ⋆ g)`. -/
theorem densitySecondMoment_densityConv {f g : E → ℝ} (hf : HasFiniteSecondMoment f)
    (hg : HasFiniteSecondMoment g) :
    HasFiniteSecondMoment (densityConv f g) ∧
      densitySecondMoment (densityConv f g) =
        densitySecondMoment f + 2 * ⟪densityFirstMoment f, densityFirstMoment g⟫_ℝ +
          densitySecondMoment g := by
  have hf1 : Integrable (fun y : E ↦ f y • y) volume :=
    integrable_norm_mul_of_hasFiniteSecondMoment hf
  have hg1 : Integrable (fun z : E ↦ g z • z) volume :=
    integrable_norm_mul_of_hasFiniteSecondMoment hg
  have hI1 : Integrable (fun p : E × E ↦ (‖p.1‖ ^ 2 * g p.1) * f p.2) (volume.prod volume) :=
    hg.2.mul_prod hf.1.integrable
  have hI2 : Integrable (fun p : E × E ↦ (‖p.2‖ ^ 2 * f p.2) * g p.1) (volume.prod volume) :=
    (hf.2.mul_prod hg.1.integrable).swap
  have hcross : Integrable (fun p : E × E ↦ ⟪f p.2 • p.2, g p.1 • p.1⟫_ℝ)
      (volume.prod volume) := by
    have hnorm : Integrable (fun p : E × E ↦ ‖g p.1 • p.1‖ * ‖f p.2 • p.2‖)
        (volume.prod volume) := hg1.norm.mul_prod hf1.norm
    refine hnorm.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact (hf1.aestronglyMeasurable.comp_snd).inner (hg1.aestronglyMeasurable.comp_fst)
    · rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm _ _
  have h2cross : Integrable (fun p : E × E ↦ 2 * ⟪f p.2 • p.2, g p.1 • p.1⟫_ℝ)
      (volume.prod volume) := hcross.const_mul 2
  have htail : Integrable (fun p : E × E ↦
      2 * ⟪f p.2 • p.2, g p.1 • p.1⟫_ℝ + (‖p.2‖ ^ 2 * f p.2) * g p.1)
      (volume.prod volume) := h2cross.add hI2
  have hrew : (fun p : E × E ↦ (f p.2 * g p.1) • ‖p.1 + p.2‖ ^ 2) =
      fun p : E × E ↦ (‖p.1‖ ^ 2 * g p.1) * f p.2 +
        (2 * ⟪f p.2 • p.2, g p.1 • p.1⟫_ℝ + (‖p.2‖ ^ 2 * f p.2) * g p.1) :=
    funext fun p ↦ by
      rw [smul_eq_mul, norm_add_sq_real, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_comm]; ring
  have hprod : Integrable (fun p : E × E ↦ (f p.2 * g p.1) • ‖p.1 + p.2‖ ^ 2)
      (volume.prod volume) :=
    (hI1.add htail).congr (ae_of_all _ fun p ↦ (congrFun hrew p).symm)
  obtain ⟨hint_w, hval_w⟩ := integral_conv_weight (ψ := fun x : E ↦ ‖x‖ ^ 2) hprod
  have hfin : HasFiniteSecondMoment (densityConv f g) :=
    ⟨isProbabilityDensity_densityConv hf.1 hg.1, hint_w.congr (ae_of_all _ fun x ↦ by
      simp [smul_eq_mul, mul_comm])⟩
  have hcross_val : ∫ p : E × E, ⟪f p.2 • p.2, g p.1 • p.1⟫_ℝ ∂(volume.prod volume) =
      ⟪densityFirstMoment f, densityFirstMoment g⟫_ℝ := by
    rw [integral_prod _ hcross]
    have hslice (z : E) :
        ∫ y : E, ⟪f y • y, g z • z⟫_ℝ = ⟪densityFirstMoment f, g z • z⟫_ℝ := by
      have hcomm1 : (fun y : E ↦ ⟪f y • y, g z • z⟫_ℝ) =
          fun y ↦ ⟪g z • z, f y • y⟫_ℝ := funext fun y ↦ real_inner_comm _ _
      rw [hcomm1, integral_inner hf1 (g z • z), real_inner_comm, ← densityFirstMoment_def]
    simp_rw [hslice]
    rw [integral_inner hg1 (densityFirstMoment f), ← densityFirstMoment_def]
  refine ⟨hfin, ?_⟩
  have hconv_eq : (fun x : E ↦ ‖x‖ ^ 2 * densityConv f g x) =
      fun x ↦ densityConv f g x • ‖x‖ ^ 2 :=
    funext fun x ↦ by rw [smul_eq_mul, mul_comm]
  have hswap2 : ∫ p : E × E, (‖p.2‖ ^ 2 * f p.2) * g p.1 ∂(volume.prod volume) =
      ∫ p : E × E, (‖p.1‖ ^ 2 * f p.1) * g p.2 ∂(volume.prod volume) :=
    integral_prod_swap (fun p : E × E ↦ (‖p.1‖ ^ 2 * f p.1) * g p.2)
  rw [densitySecondMoment_def, hconv_eq, hval_w, hrew, integral_add hI1 htail,
    integral_add h2cross hI2, integral_const_mul, hcross_val,
    integral_prod_mul (fun z ↦ ‖z‖ ^ 2 * g z) f, hswap2,
    integral_prod_mul (fun y ↦ ‖y‖ ^ 2 * f y) g,
    hf.1.integral_eq_one, hg.1.integral_eq_one, mul_one, mul_one,
    ← densitySecondMoment_def, ← densitySecondMoment_def]; ring

/-- Convolution preserves finite second moments of Lebesgue probability densities. -/
theorem hasFiniteSecondMoment_densityConv {f g : E → ℝ} (hf : HasFiniteSecondMoment f)
    (hg : HasFiniteSecondMoment g) : HasFiniteSecondMoment (densityConv f g) :=
  (densitySecondMoment_densityConv hf hg).1

/-- Exact linear second-moment evolution along the heat semigroup:
`E(u₀ ⋆ M_{2t}) = E(u₀) + 2 * finrank ℝ E * t` for `t > 0`. -/
theorem densitySecondMoment_densityConv_isotropicGaussianPDF_two_mul {u₀ : E → ℝ}
    (hu₀ : HasFiniteSecondMoment u₀) {t : ℝ} (ht : 0 < t) :
    densitySecondMoment (densityConv u₀ (isotropicGaussianPDF (2 * t))) =
      densitySecondMoment u₀ + 2 * (Module.finrank ℝ E : ℝ) * t := by
  have h2t : 0 < 2 * t := by positivity
  rw [(densitySecondMoment_densityConv hu₀ (hasFiniteSecondMoment_isotropicGaussianPDF h2t)).2,
    densityFirstMoment_isotropicGaussianPDF, inner_zero_right, mul_zero, add_zero,
    densitySecondMoment_isotropicGaussianPDF h2t]; ring

/-- Time derivative `d/dt E(u₀ ⋆ M_{2t}) = 2 * finrank ℝ E` for `t > 0`. -/
theorem hasDerivAt_densitySecondMoment_heatFlow {u₀ : E → ℝ}
    (hu₀ : HasFiniteSecondMoment u₀) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ densitySecondMoment (densityConv u₀ (isotropicGaussianPDF (2 * s))))
      (2 * (Module.finrank ℝ E : ℝ)) t := by
  have hev :
      (fun s ↦ densitySecondMoment (densityConv u₀ (isotropicGaussianPDF (2 * s)))) =ᶠ[𝓝 t]
      fun s ↦ densitySecondMoment u₀ + 2 * (Module.finrank ℝ E : ℝ) * s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact densitySecondMoment_densityConv_isotropicGaussianPDF_two_mul hu₀ hs
  have hd : HasDerivAt
      (fun s : ℝ ↦ densitySecondMoment u₀ + 2 * (Module.finrank ℝ E : ℝ) * s)
      (2 * (Module.finrank ℝ E : ℝ)) t := by
    have h1 := (hasDerivAt_const t (densitySecondMoment u₀)).fun_add
      ((hasDerivAt_id t).const_mul (2 * (Module.finrank ℝ E : ℝ)))
    simpa only [zero_add, mul_one, id_eq] using h1
  exact hd.congr_of_eventuallyEq hev
end ConvolutionMoments

/-! ### Logarithmic Divergence Form, Score-Position Cauchy–Schwarz, and Square-Root Growth -/
section ScoreCauchySchwarz
section PointwiseLogFDeriv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Logarithmic derivative factorization: `D f(x) = f(x) • D(log ∘ f)(x)` when `0 < f x`. -/
theorem fderiv_eq_mul_fderiv_log {f : E → ℝ} {x : E} (hpos : 0 < f x)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x = f x • fderiv ℝ (fun y ↦ Real.log (f y)) x := by
  rw [(hf.hasFDerivAt.log hpos.ne').fderiv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
end PointwiseLogFDeriv

section ScorePositionCS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Score-position Cauchy–Schwarz inequality in squared form:
`(∫ D(log f)(x)(x) * f(x))² ≤ E(f) * I(f)`. -/
theorem sq_integral_fderiv_log_apply_self_mul_le {f : E → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2 * f x) volume)
    (hI : Integrable (fun x : E ↦
      f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2) volume) :
    (∫ x : E, fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x) ^ 2 ≤
      densitySecondMoment f * densityFisherInfo f := by
  let a : E → ℝ := fun x ↦ √(f x) * ‖x‖
  let b : E → ℝ := fun x ↦ √(f x) * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖
  have hsqrt_m : AEStronglyMeasurable (fun x : E ↦ √(f x)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf_meas
  have hfl_m : AEStronglyMeasurable (fderiv ℝ (fun y : E ↦ Real.log (f y))) volume :=
    (measurable_fderiv ℝ (fun y : E ↦ Real.log (f y))).aestronglyMeasurable
  have ha : MemLp a 2 volume := by
    refine (memLp_two_iff_integrable_sq
      (hsqrt_m.mul continuous_norm.aestronglyMeasurable)).mpr ?_
    exact hm2.congr (ae_of_all _ fun x ↦ by
      change ‖x‖ ^ 2 * f x = (√(f x) * ‖x‖) ^ 2
      rw [mul_pow, Real.sq_sqrt (hf_nn x), mul_comm])
  have hb : MemLp b 2 volume := by
    refine (memLp_two_iff_integrable_sq (hsqrt_m.mul hfl_m.norm)).mpr ?_
    exact hI.congr (ae_of_all _ fun x ↦ by
      change f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2 =
        (√(f x) * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖) ^ 2
      rw [mul_pow, Real.sq_sqrt (hf_nn x)])
  have hab_int : Integrable (fun x : E ↦ a x * b x) volume := ha.integrable_mul hb
  have hpt (x : E) : |fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x| ≤ a x * b x := by
    rw [abs_mul, abs_of_nonneg (hf_nn x)]
    calc |fderiv ℝ (fun y ↦ Real.log (f y)) x x| * f x
        ≤ (‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ * ‖x‖) * f x :=
          mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using
              (fderiv ℝ (fun y ↦ Real.log (f y)) x).le_opNorm x) (hf_nn x)
      _ = a x * b x := by
          dsimp only [a, b]
          have hsq : √(f x) * ‖x‖ * (√(f x) * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖) =
              (√(f x) * √(f x)) *
                (‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ * ‖x‖) := by ring
          rw [hsq, Real.mul_self_sqrt (hf_nn x)]; ring
  have hdom :
      |∫ x : E, fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x| ≤ ∫ x : E, a x * b x := by
    by_cases hint :
        Integrable (fun x : E ↦ fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x) volume
    · exact (abs_integral_le_integral_abs).trans (integral_mono hint.abs hab_int hpt)
    · rw [integral_undef hint, abs_zero]
      exact integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha hb
  have ha_sq : ∫ x : E, a x ^ 2 = densitySecondMoment f := by
    rw [densitySecondMoment_def]; congr 1; funext x
    dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hf_nn x), mul_comm]
  have hb_sq : ∫ x : E, b x ^ 2 = densityFisherInfo f := by
    rw [densityFisherInfo_def]; congr 1; funext x
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hf_nn x)]
  rw [ha_sq, hb_sq] at hcs
  calc (∫ x : E, fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x) ^ 2
      = |∫ x : E, fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ x : E, a x * b x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdom 2
    _ ≤ densitySecondMoment f * densityFisherInfo f := hcs

/-- Score-position Cauchy–Schwarz inequality in square-root form:
`|∫ D(log f)(x)(x) * f(x)| ≤ √(E(f)) * √(I(f))`. -/
theorem abs_integral_fderiv_log_apply_self_mul_le_sqrt_mul_sqrt {f : E → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2 * f x) volume)
    (hI : Integrable (fun x : E ↦
      f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2) volume) :
    |∫ x : E, fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x| ≤
      √(densitySecondMoment f) * √(densityFisherInfo f) := by
  have hsq := sq_integral_fderiv_log_apply_self_mul_le hf_nn hf_meas hm2 hI
  rw [← Real.sqrt_mul (densitySecondMoment_nonneg hf_nn), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Derivative of `t ↦ √(E(u(t)))` from `E'` of `t ↦ E(u(t))` (`0 < E(u(t))`). -/
theorem hasDerivAt_sqrt_densitySecondMoment {u : ℝ → E → ℝ} {t E' : ℝ}
    (hE_pos : 0 < densitySecondMoment (u t))
    (hE_deriv : HasDerivAt (fun s ↦ densitySecondMoment (u s)) E' t) :
    HasDerivAt (fun s ↦ √(densitySecondMoment (u s)))
      (E' / (2 * √(densitySecondMoment (u t)))) t :=
  hE_deriv.sqrt hE_pos.ne'

/-- Square-root second-moment growth bound `d/dt √E(u(t)) ≤ √I(u(t))` whenever
`E'(t) = -2 ∫ D(log u(t))(x)(x) u(t, x) dx`. -/
theorem sqrt_densitySecondMoment_deriv_le_sqrt_fisherInfo {u : ℝ → E → ℝ} {t : ℝ}
    (hE_pos : 0 < densitySecondMoment (u t))
    (hu_nn : ∀ x, 0 ≤ u t x) (hu_meas : AEStronglyMeasurable (u t) volume)
    (hm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2 * u t x) volume)
    (hI : Integrable (fun x : E ↦
      u t x * ‖fderiv ℝ (fun y ↦ Real.log (u t y)) x‖ ^ 2) volume)
    (hE_deriv : HasDerivAt (fun s ↦ densitySecondMoment (u s))
      (-2 * ∫ x : E, fderiv ℝ (fun y ↦ Real.log (u t y)) x x * u t x) t) :
    HasDerivAt (fun s ↦ √(densitySecondMoment (u s)))
        ((-2 * ∫ x : E, fderiv ℝ (fun y ↦ Real.log (u t y)) x x * u t x) /
          (2 * √(densitySecondMoment (u t)))) t ∧
      (-2 * ∫ x : E, fderiv ℝ (fun y ↦ Real.log (u t y)) x x * u t x) /
          (2 * √(densitySecondMoment (u t))) ≤ √(densityFisherInfo (u t)) := by
  refine ⟨hasDerivAt_sqrt_densitySecondMoment hE_pos hE_deriv, ?_⟩
  have hsqrt_pos : 0 < √(densitySecondMoment (u t)) := Real.sqrt_pos.mpr hE_pos
  have hcs := abs_integral_fderiv_log_apply_self_mul_le_sqrt_mul_sqrt hu_nn hu_meas hm2 hI
  have hneg : -(∫ x : E, fderiv ℝ (fun y ↦ Real.log (u t y)) x x * u t x) ≤
      √(densitySecondMoment (u t)) * √(densityFisherInfo (u t)) :=
    (neg_le_abs _).trans hcs
  rw [div_le_iff₀ (by positivity : 0 < 2 * √(densitySecondMoment (u t)))]
  linarith
end ScorePositionCS
end ScoreCauchySchwarz

/-! ### Blachman–Stam Algebraic Core, Matrix Trace–Frobenius, Costa Concavity, and Stam EPI -/
section BlachmanStamAndCosta

/-- Algebraic core of the Blachman–Stam inequality: if `I_z ≤ a^2 I_x + (1 - a)^2 I_y` for all
`a : ℝ` with `I_x, I_y, I_z > 0`, then `I_x⁻¹ + I_y⁻¹ ≤ I_z⁻¹`. -/
theorem inv_le_inv_add_inv_of_quadratic_bound {Ix Iy Iz : ℝ} (hx : 0 < Ix) (hy : 0 < Iy)
    (hz : 0 < Iz) (hquad : ∀ a : ℝ, Iz ≤ a ^ 2 * Ix + (1 - a) ^ 2 * Iy) :
    Ix⁻¹ + Iy⁻¹ ≤ Iz⁻¹ := by
  have hsum : 0 < Ix + Iy := add_pos hx hy
  have hopt := hquad (Iy / (Ix + Iy))
  have hrhs : (Iy / (Ix + Iy)) ^ 2 * Ix + (1 - Iy / (Ix + Iy)) ^ 2 * Iy =
      Ix * Iy / (Ix + Iy) := by field_simp [hsum.ne']; ring
  rw [hrhs] at hopt
  have hinv := inv_anti₀ hz hopt
  rwa [inv_div, add_div, div_mul_cancel_left₀ hx.ne', div_mul_cancel_right₀ hy.ne',
    add_comm] at hinv

/-- Equality characterization in `inv_le_inv_add_inv_of_quadratic_bound`:
`Ix⁻¹ + Iy⁻¹ = Iz⁻¹` iff the quadratic bound is tight at `a = Iy / (Ix + Iy)`. -/
theorem inv_eq_inv_add_inv_iff_of_quadratic_bound {Ix Iy Iz : ℝ} (hx : 0 < Ix) (hy : 0 < Iy) :
    Ix⁻¹ + Iy⁻¹ = Iz⁻¹ ↔
      Iz = (Iy / (Ix + Iy)) ^ 2 * Ix + (1 - Iy / (Ix + Iy)) ^ 2 * Iy := by
  have hsum : 0 < Ix + Iy := add_pos hx hy
  have hrhs : (Iy / (Ix + Iy)) ^ 2 * Ix + (1 - Iy / (Ix + Iy)) ^ 2 * Iy =
      Ix * Iy / (Ix + Iy) := by field_simp [hsum.ne']; ring
  rw [hrhs]
  constructor
  · intro h
    have hinv : Iz⁻¹ = (Ix + Iy) / (Ix * Iy) := by
      rw [← h]; field_simp [hx.ne', hy.ne']; ring
    rw [← inv_inv Iz, hinv, inv_div]
  · intro h; rw [h, inv_div]; field_simp [hx.ne', hy.ne']; ring

/-- Trace–Frobenius inequality for real `n × n` matrices:
`(tr A)² / n ≤ ∑_{i,j} A_{ij}²` (`n > 0`). -/
theorem sq_trace_div_le_sum_sq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace ^ 2 / (n : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub := Matrix.sum_sq_sub_scalar A (A.trace / (n : ℝ))
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (A i j - (Matrix.scalar (Fin n) (A.trace / (n : ℝ))) i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hsub, Fintype.card_fin] at hnn
  have halg : -2 * (A.trace / (n : ℝ)) * A.trace + (n : ℝ) * (A.trace / (n : ℝ)) ^ 2 =
      -(A.trace ^ 2 / (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  linarith

/-- Equality characterization in the trace–Frobenius inequality:
`(tr A)² / n = ∑_{i,j} A_{ij}²` iff `A = (tr A / n) • I`. -/
theorem sq_trace_div_eq_sum_sq_iff {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace ^ 2 / (n : ℝ) = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 ↔
      A = Matrix.scalar (Fin n) (A.trace / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · intro h
    refine Matrix.eq_scalar_of_trace_eq_of_sum_sq_le A (A.trace / (n : ℝ)) ?_ ?_
    · rw [Fintype.card_fin]; field_simp [hn_pos.ne']
    · rw [Fintype.card_fin, ← h]; field_simp [hn_pos.ne']; ring_nf; rfl
  · intro hA
    set c : ℝ := A.trace / (n : ℝ)
    have h0 := Matrix.sum_sq_sub_scalar A c
    have hzero :
        (∑ i : Fin n, ∑ j : Fin n, (A i j - (Matrix.scalar (Fin n) c) i j) ^ 2) = 0 := by
      simp [hA]
    rw [hzero, Fintype.card_fin] at h0
    have halg : -2 * c * A.trace + (n : ℝ) * c ^ 2 = -(A.trace ^ 2 / (n : ℝ)) := by
      dsimp only [c]; field_simp [hn_pos.ne']; ring
    linarith

/-- First derivative of entropy power `N(t) = exp((2 / n) * H(t))` under de Bruijn's identity
`H'(t) = I(t)`: `N'(t) = (2 / n) * N(t) * I(t)`. -/
theorem hasDerivAt_exp_two_div_mul {n : ℝ} {H : ℝ → ℝ} {t Ival : ℝ}
    (hH : HasDerivAt H Ival t) :
    HasDerivAt (fun s ↦ Real.exp (2 / n * H s))
      (2 / n * Real.exp (2 / n * H t) * Ival) t := by
  refine ((hH.const_mul (2 / n)).exp).congr_deriv ?_; ring

/-- Second derivative of entropy power `N(t) = exp((2 / n) * H(t))` under `H'(t) = I(t)` and
`I'(t) = Ival'`: `N''(t) = (2 / n) * N(t) * (Ival' + (2 / n) * I(t)²)`. -/
theorem hasDerivAt_deriv_exp_two_div_mul {n : ℝ} {H I : ℝ → ℝ} {t Ival' : ℝ}
    (hH : HasDerivAt H (I t) t) (hI : HasDerivAt I Ival' t) :
    HasDerivAt (fun s ↦ 2 / n * Real.exp (2 / n * H s) * I s)
      (2 / n * Real.exp (2 / n * H t) * (Ival' + 2 / n * I t ^ 2)) t := by
  have hd1 := hasDerivAt_exp_two_div_mul (n := n) hH
  exact ((hd1.const_mul (2 / n)).mul hI).congr_deriv (by ring)

/-- **Abstract Costa concavity criterion**: if `n > 0` and `I'(t) ≤ -(2 / n) * I(t)²`, then the
second derivative of `exp((2 / n) * H(t))` is nonpositive. -/
theorem second_deriv_exp_two_div_mul_nonpos {n Hval Ival Ival' : ℝ} (hn : 0 < n)
    (hI' : Ival' ≤ -(2 / n) * Ival ^ 2) :
    2 / n * Real.exp (2 / n * Hval) * (Ival' + 2 / n * Ival ^ 2) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- **Costa equality criterion**: for `n > 0`, the second derivative of `exp((2 / n) * H(t))`
vanishes if and only if `I'(t) = -(2 / n) * I(t)²`. -/
theorem second_deriv_exp_two_div_mul_eq_zero_iff {n Hval Ival Ival' : ℝ} (hn : 0 < n) :
    2 / n * Real.exp (2 / n * Hval) * (Ival' + 2 / n * Ival ^ 2) = 0 ↔
      Ival' = -(2 / n) * Ival ^ 2 := by
  have hpos : 0 < 2 / n * Real.exp (2 / n * Hval) := by positivity
  rw [mul_eq_zero, or_iff_right hpos.ne', add_eq_zero_iff_eq_neg, neg_mul]

/-- If `Φ : ℝ → ℝ` is antitone on `Ici 0` and tends to `c` as `t → ∞`, then `c ≤ Φ 0`. -/
theorem isoperimetric_entropy_of_antitone_tendsto {Φ : ℝ → ℝ} {c : ℝ}
    (hanti : AntitoneOn Φ (Ici 0)) (htend : Tendsto Φ atTop (𝓝 c)) : c ≤ Φ 0 :=
  le_of_tendsto htend ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hanti le_rfl ht ht)

private lemma stam_epi_algebra {NX NY IX IY IZ a : ℝ}
    (hNX : 0 < NX) (hNY : 0 < NY) (hIX : 0 < IX) (hIY : 0 < IY)
    (ha : a = NX / (NX + NY)) :
    a * NX * IX + (1 - a) * NY * IY - (NX + NY) * IZ =
      (NX + NY) * (IX * IY / (IX + IY) - IZ) +
        (NX * IX - NY * IY) ^ 2 / ((NX + NY) * (IX + IY)) := by
  have hN : 0 < NX + NY := add_pos hNX hNY
  have hI : 0 < IX + IY := add_pos hIX hIY
  rw [ha]; field_simp [hN.ne', hI.ne']; ring

/-- **Stam EPI heat-flow deficit monotonicity**: along the matched-rate flow
`t ↦ X(a t) + Y((1 - a) t)` with `a = N_X(t) / (N_X(t) + N_Y(t))` (so
`N_X' = (2/n) a N_X I_X`, `N_Y' = (2/n) (1 - a) N_Y I_Y`, `N_Z' = (2/n) N_Z I_Z`),
Blachman–Stam `I_X⁻¹ + I_Y⁻¹ ≤ I_Z⁻¹` implies `N_Z / (N_X + N_Y)` has nonpositive derivative. -/
theorem shannonEntropyPower_deficit_deriv_nonpos_of_blachmanStam
    {n : ℝ} {NX NY NZ IX IY IZ : ℝ → ℝ} {t a : ℝ}
    (hn : 0 < n) (hNX : 0 < NX t) (hNY : 0 < NY t) (hNZ : 0 < NZ t)
    (hIX : 0 < IX t) (hIY : 0 < IY t)
    (ha : a = NX t / (NX t + NY t))
    (hdX : HasDerivAt NX (2 / n * a * NX t * IX t) t)
    (hdY : HasDerivAt NY (2 / n * (1 - a) * NY t * IY t) t)
    (hdZ : HasDerivAt NZ (2 / n * NZ t * IZ t) t)
    (hBS : (IX t)⁻¹ + (IY t)⁻¹ ≤ (IZ t)⁻¹) :
    HasDerivAt (fun s ↦ NZ s / (NX s + NY s))
        (((2 / n * NZ t * IZ t) * (NX t + NY t) -
          NZ t * (2 / n * a * NX t * IX t + 2 / n * (1 - a) * NY t * IY t)) /
          (NX t + NY t) ^ 2) t ∧
      ((2 / n * NZ t * IZ t) * (NX t + NY t) -
          NZ t * (2 / n * a * NX t * IX t + 2 / n * (1 - a) * NY t * IY t)) /
          (NX t + NY t) ^ 2 ≤ 0 := by
  have hN : 0 < NX t + NY t := add_pos hNX hNY
  have hI : 0 < IX t + IY t := add_pos hIX hIY
  refine ⟨hdZ.div (hdX.add hdY) hN.ne', ?_⟩
  have hIZ_le : IZ t ≤ IX t * IY t / (IX t + IY t) := by
    have h1 := inv_anti₀ (by positivity : 0 < (IX t)⁻¹ + (IY t)⁻¹) hBS
    rw [inv_inv] at h1
    refine h1.trans_eq ?_; field_simp [hIX.ne', hIY.ne', hI.ne']; ring
  have hnum : (2 / n * NZ t * IZ t) * (NX t + NY t) -
        NZ t * (2 / n * a * NX t * IX t + 2 / n * (1 - a) * NY t * IY t) =
      -(2 / n * NZ t * (a * NX t * IX t + (1 - a) * NY t * IY t - (NX t + NY t) * IZ t)) := by
    ring
  rw [hnum, stam_epi_algebra hNX hNY hIX hIY ha]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hterm1 : 0 ≤ (NX t + NY t) * (IX t * IY t / (IX t + IY t) - IZ t) :=
    mul_nonneg hN.le (sub_nonneg.mpr hIZ_le)
  have hterm2 : 0 ≤ (NX t * IX t - NY t * IY t) ^ 2 / ((NX t + NY t) * (IX t + IY t)) := by
    positivity
  have hpos : 0 < 2 / n * NZ t := by positivity
  nlinarith

/-- **Equality characterization in Stam EPI heat-flow deficit monotonicity**: under Blachman–Stam
`I_X⁻¹ + I_Y⁻¹ ≤ I_Z⁻¹`, the derivative of `N_Z / (N_X + N_Y)` vanishes iff
Blachman–Stam is tight (`I_X⁻¹ + I_Y⁻¹ = I_Z⁻¹`) and `N_X * I_X = N_Y * I_Y`. -/
theorem shannonEntropyPower_deficit_deriv_eq_zero_iff_of_blachmanStam
    {n NX NY NZ IX IY IZ a : ℝ}
    (hn : 0 < n) (hNX : 0 < NX) (hNY : 0 < NY) (hNZ : 0 < NZ)
    (hIX : 0 < IX) (hIY : 0 < IY)
    (ha : a = NX / (NX + NY))
    (hBS : IX⁻¹ + IY⁻¹ ≤ IZ⁻¹) :
    ((2 / n * NZ * IZ) * (NX + NY) -
        NZ * (2 / n * a * NX * IX + 2 / n * (1 - a) * NY * IY)) / (NX + NY) ^ 2 = 0 ↔
      (IX⁻¹ + IY⁻¹ = IZ⁻¹ ∧ NX * IX = NY * IY) := by
  have hN : 0 < NX + NY := add_pos hNX hNY
  have hI : 0 < IX + IY := add_pos hIX hIY
  have hIZ_le : IZ ≤ IX * IY / (IX + IY) := by
    have h1 := inv_anti₀ (by positivity : 0 < IX⁻¹ + IY⁻¹) hBS
    rw [inv_inv] at h1
    refine h1.trans_eq ?_; field_simp [hIX.ne', hIY.ne', hI.ne']; ring
  have hnum : (2 / n * NZ * IZ) * (NX + NY) -
        NZ * (2 / n * a * NX * IX + 2 / n * (1 - a) * NY * IY) =
      -(2 / n * NZ * (a * NX * IX + (1 - a) * NY * IY - (NX + NY) * IZ)) := by ring
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hN.ne'), hnum, neg_eq_zero, mul_eq_zero,
    or_iff_right (by positivity : 2 / n * NZ ≠ 0), stam_epi_algebra hNX hNY hIX hIY ha]
  have ht1 : 0 ≤ (NX + NY) * (IX * IY / (IX + IY) - IZ) :=
    mul_nonneg hN.le (sub_nonneg.mpr hIZ_le)
  have ht2 : 0 ≤ (NX * IX - NY * IY) ^ 2 / ((NX + NY) * (IX + IY)) := by positivity
  rw [add_eq_zero_iff_of_nonneg ht1 ht2, mul_eq_zero, or_iff_right hN.ne', sub_eq_zero,
    div_eq_zero_iff, or_iff_left (mul_pos hN hI).ne', sq_eq_zero_iff, sub_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  · rw [← h1, inv_div]; field_simp [hIX.ne', hIY.ne']; ring
  · have hinv : IZ⁻¹ = (IX + IY) / (IX * IY) := by
      rw [← h1]; field_simp [hIX.ne', hIY.ne']; ring
    rw [← inv_inv IZ, hinv, inv_div]

/-- **Stam EPI conclusion from deficit monotonicity**: if `t ↦ N_Z(t) / (N_X(t) + N_Y(t))` is
antitone on `Ici 0` and tends to `1` as `t → +∞` (equivalently the normalized deficit
`N_Z(t) / (N_X(t) + N_Y(t)) - 1 → 0`), then `N_X(0) + N_Y(0) ≤ N_Z(0)`. -/
theorem shannonEntropyPower_ineq_of_deficit_tendsto_zero {NX NY NZ : ℝ → ℝ}
    (hN0 : 0 < NX 0 + NY 0)
    (hanti : AntitoneOn (fun t ↦ NZ t / (NX t + NY t)) (Ici 0))
    (htend : Tendsto (fun t ↦ NZ t / (NX t + NY t) - 1) atTop (𝓝 0)) :
    NX 0 + NY 0 ≤ NZ 0 := by
  have htend1 : Tendsto (fun t ↦ NZ t / (NX t + NY t)) atTop (𝓝 1) := by
    simpa using htend.add_const (1 : ℝ)
  have h1 : 1 ≤ NZ 0 / (NX 0 + NY 0) :=
    isoperimetric_entropy_of_antitone_tendsto hanti htend1
  rwa [one_le_div hN0] at h1
end BlachmanStamAndCosta

/-! ### Logarithmic Sobolev Equivalence and Nash's Inequality -/
section LogSobolevAndNash

/-- **Equivalence of the entropy isoperimetric inequality and the scale-invariant logarithmic
Sobolev inequality**: for `n > 0` and `0 < I`,
`2πe n ≤ exp((2 / n) * h) * I ↔ -h ≤ (n / 2) * log (I / (2πe n))`. -/
theorem isoperimetric_entropy_iff_log_sobolev {n h I : ℝ} (hn : 0 < n) (hI : 0 < I) :
    2 * π * Real.exp 1 * n ≤ Real.exp (2 / n * h) * I ↔
      -h ≤ n / 2 * Real.log (I / (2 * π * Real.exp 1 * n)) := by
  have hc : 0 < 2 * π * Real.exp 1 * n := by positivity
  rw [← div_le_iff₀' (Real.exp_pos (2 / n * h)),
    ← Real.log_le_log_iff (div_pos hc (Real.exp_pos _)) hI,
    Real.log_div hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hI.ne' hc.ne']
  constructor <;> intro H
  · have hmul := mul_le_mul_of_nonneg_left (show -(2 / n * h) ≤ Real.log I -
        Real.log (2 * π * Real.exp 1 * n) by linarith) (by positivity : (0 : ℝ) ≤ n / 2)
    have hlhs : n / 2 * -(2 / n * h) = -h := by field_simp [hn.ne']
    linarith
  · have hmul := mul_le_mul_of_nonneg_left H (by positivity : (0 : ℝ) ≤ 2 / n)
    have hlhs : 2 / n * -h = -(2 / n * h) := by ring
    have hrhs : 2 / n * (n / 2 * (Real.log I - Real.log (2 * π * Real.exp 1 * n))) =
        Real.log I - Real.log (2 * π * Real.exp 1 * n) := by field_simp [hn.ne']
    linarith

section NashInequality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma integral_sqrt_pos_of_isProbabilityDensity {f : E → ℝ}
    (hf : IsProbabilityDensity f) (hsqrt : Integrable (fun x ↦ √(f x)) volume) :
    0 < ∫ x : E, √(f x) := by
  refine (integral_nonneg fun x ↦ Real.sqrt_nonneg (f x)).lt_of_ne' fun h0 ↦ ?_
  have hae : (fun x : E ↦ √(f x)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ Real.sqrt_nonneg _) hsqrt).mp h0
  have hf0 : f =ᵐ[volume] fun _ ↦ (0 : ℝ) := hae.mono fun x hx ↦ by
    have hsq : √(f x) ^ 2 = 0 := by simp [hx]
    rwa [Real.sq_sqrt (hf.nonneg x)] at hsq
  have h0' : ∫ x : E, f x = 0 := by rw [integral_congr_ae hf0, integral_zero]
  linarith [hf.integral_eq_one]

/-- **Jensen / half-power entropy upper bound**: for any probability density `f` with integrable
`f * log f` and `√f`, `h(f) ≤ 2 * log (∫ √f)`. -/
theorem shannonDiffEntropy_le_two_mul_log_integral_sqrt {f : E → ℝ}
    (hf : IsProbabilityDensity f) (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hsqrt : Integrable (fun x ↦ √(f x)) volume) :
    shannonDiffEntropy f ≤ 2 * Real.log (∫ x : E, √(f x)) := by
  set S : ℝ := ∫ x : E, √(f x)
  have hS_pos : 0 < S := integral_sqrt_pos_of_isProbabilityDensity hf hsqrt
  let g : E → ℝ := fun x ↦ √(f x) / S
  have hg_nn (x : E) : 0 ≤ g x := div_nonneg (Real.sqrt_nonneg _) hS_pos.le
  have hg_int : Integrable g volume := hsqrt.div_const S
  have hg_mass : ∫ x : E, g x = 1 := by
    dsimp only [g]; rw [integral_div, div_self hS_pos.ne']
  have hfg_rew : (fun x : E ↦ f x * Real.log (g x)) =
      fun x ↦ (1 / 2 : ℝ) * (f x * Real.log (f x)) - Real.log S * f x := funext fun x ↦ by
    rcases (hf.nonneg x).eq_or_lt with h0 | hpos
    · simp [← h0]
    · dsimp only [g]
      rw [Real.log_div (Real.sqrt_pos.mpr hpos).ne' hS_pos.ne', Real.log_sqrt hpos.le]; ring
  have hfg_int : Integrable (fun x : E ↦ f x * Real.log (g x)) volume :=
    hfg_rew ▸ (hlog.const_mul (1 / 2 : ℝ)).sub (hf.integrable.const_mul (Real.log S))
  have hmono :
      ∫ x : E, (f x - g x) ≤ ∫ x : E, (f x * Real.log (f x) - f x * Real.log (g x)) :=
    integral_mono (hf.integrable.sub hg_int) (hlog.sub hfg_int) fun x ↦
      Real.sub_le_mul_log_sub_mul_log (hf.nonneg x) (hg_nn x) fun hg0 ↦ by
        have hs0 : √(f x) = 0 := (div_eq_zero_iff.mp hg0).resolve_right hS_pos.ne'
        have hsq : √(f x) ^ 2 = 0 := by simp [hs0]
        rwa [Real.sq_sqrt (hf.nonneg x)] at hsq
  rw [integral_sub hf.integrable hg_int, integral_sub hlog hfg_int, hf.integral_eq_one, hg_mass,
    sub_self, hfg_rew, integral_sub (hlog.const_mul (1 / 2 : ℝ)) (hf.integrable.const_mul _),
    integral_const_mul, integral_const_mul, hf.integral_eq_one, mul_one] at hmono
  rw [shannonDiffEntropy_def]; linarith

/-- **Entropy power bound by `L^{1/2}` norm**: `N(f) ≤ (∫ √f)^(4 / n)` for `n = finrank ℝ E > 0`. -/
theorem shannonEntropyPower_le_integral_sqrt_rpow {f : E → ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hsqrt : Integrable (fun x ↦ √(f x)) volume) :
    shannonEntropyPower f ≤ (∫ x : E, √(f x)) ^ (4 / (Module.finrank ℝ E : ℝ)) := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hdim
  have hS_pos : 0 < ∫ x : E, √(f x) := integral_sqrt_pos_of_isProbabilityDensity hf hsqrt
  rw [shannonEntropyPower_of_finrank_pos hdim, Real.rpow_def_of_pos hS_pos]
  refine Real.exp_le_exp.mpr ?_
  have h1 := mul_le_mul_of_nonneg_left
    (shannonDiffEntropy_le_two_mul_log_integral_sqrt hf hlog hsqrt)
    (by positivity : (0 : ℝ) ≤ 2 / (Module.finrank ℝ E : ℝ))
  refine h1.trans_eq ?_; ring

private lemma hasFDerivAt_sq_div {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {c : ℝ} {x : F} (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun y ↦ g y ^ 2 / c) ((2 * g x / c) • fderiv ℝ g x) x := by
  have h1 : HasFDerivAt (fun y : F ↦ g y ^ 2) ((2 * g x) • fderiv ℝ g x) x := by
    simpa [pow_one, mul_comm, smul_smul] using hg.hasFDerivAt.pow 2
  have h2 := h1.const_mul c⁻¹
  have hsmul : c⁻¹ • ((2 * g x) • fderiv ℝ g x) = (2 * g x / c) • fderiv ℝ g x := by
    rw [smul_smul]; congr 1; ring
  simpa [div_eq_inv_mul, hsmul] using h2

/-- **Nash's inequality from the entropy isoperimetric inequality** (Toscani): for differentiable
`g : E → ℝ` with `g ∈ L¹ ∩ L²`, `∇g ∈ L²`, `0 < ∫ g²`, and `f(x) = g(x)² / ∫ g²`, if `f`
satisfies `2πe n ≤ N(f) * I_quot(f)`, then
`(∫ g²)^(1 + 2/n) ≤ (2 / (π e n)) * (∫ |g|)^(4/n) * ∫ ‖D g‖²`. -/
theorem nash_inequality_of_isoperimetric {g : E → ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hg_diff : Differentiable ℝ g)
    (hg1 : Integrable g volume) (hg2 : Integrable (fun x : E ↦ g x ^ 2) volume)
    (hg_grad : Integrable (fun x : E ↦ ‖fderiv ℝ g x‖ ^ 2) volume)
    (hL2_pos : 0 < ∫ x : E, g x ^ 2)
    (hlog : Integrable (fun x : E ↦ (g x ^ 2 / ∫ y, g y ^ 2) *
      Real.log (g x ^ 2 / ∫ y, g y ^ 2)) volume)
    (hiso : 2 * π * Real.exp 1 * (Module.finrank ℝ E : ℝ) ≤
      shannonEntropyPower (fun x ↦ g x ^ 2 / ∫ y, g y ^ 2) *
        fisherInfoQuot (fun x ↦ g x ^ 2 / ∫ y, g y ^ 2)) :
    (∫ x : E, g x ^ 2) ^ (1 + 2 / (Module.finrank ℝ E : ℝ)) ≤
      2 / (π * Real.exp 1 * (Module.finrank ℝ E : ℝ)) *
        (∫ x : E, |g x|) ^ (4 / (Module.finrank ℝ E : ℝ)) *
        ∫ x : E, ‖fderiv ℝ g x‖ ^ 2 := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hdim
  set L2 : ℝ := ∫ x : E, g x ^ 2
  set L1 : ℝ := ∫ x : E, |g x|
  set G : ℝ := ∫ x : E, ‖fderiv ℝ g x‖ ^ 2
  set f : E → ℝ := fun x ↦ g x ^ 2 / L2
  have hf_nn (x : E) : 0 ≤ f x := div_nonneg (sq_nonneg _) hL2_pos.le
  have hf_prob : IsProbabilityDensity f :=
    ⟨hf_nn, hg2.div_const L2, by dsimp only [f]; rw [integral_div, div_self hL2_pos.ne']⟩
  have hsqrt_eq : (fun x : E ↦ √(f x)) = fun x ↦ |g x| / √L2 := funext fun x ↦ by
    dsimp only [f]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hsqrt_int : Integrable (fun x ↦ √(f x)) volume := hsqrt_eq ▸ hg1.abs.div_const (√L2)
  have hN_le : shannonEntropyPower f ≤ (L1 / √L2) ^ (4 / n) := by
    have h1 := shannonEntropyPower_le_integral_sqrt_rpow hdim hf_prob hlog hsqrt_int
    rwa [hsqrt_eq, integral_div] at h1
  have hI_le : fisherInfoQuot f ≤ 4 / L2 * G := by
    rw [fisherInfoQuot_def]
    have hs_meas : MeasurableSet {x : E | 0 < f x} :=
      (isOpen_lt continuous_const ((hg_diff.continuous.pow 2).div_const L2)).measurableSet
    have hcongr : ∫ x in {x : E | 0 < f x}, ‖fderiv ℝ f x‖ ^ 2 / f x =
        ∫ x in {x : E | 0 < f x}, 4 / L2 * ‖fderiv ℝ g x‖ ^ 2 := by
      refine setIntegral_congr_fun hs_meas fun x hx ↦ ?_
      have hg0 : g x ≠ 0 := fun h0 ↦ by simp [f, h0] at hx
      rw [(hasFDerivAt_sq_div (hg_diff x)).fderiv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [f]; field_simp [hL2_pos.ne', hg0]; ring
    rw [hcongr]
    refine (setIntegral_le_integral (hg_grad.const_mul (4 / L2))
      (ae_of_all _ fun x ↦ by positivity)).trans_eq (integral_const_mul _ _)
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun x ↦ abs_nonneg (g x)
  have hG_nn : 0 ≤ G := integral_nonneg fun x ↦ sq_nonneg _
  have hprod : 2 * π * Real.exp 1 * n ≤ (L1 / √L2) ^ (4 / n) * (4 / L2 * G) :=
    hiso.trans (mul_le_mul hN_le hI_le (fisherInfoQuot_nonneg hf_nn)
      (Real.rpow_nonneg (div_nonneg hL1_nn (Real.sqrt_nonneg _)) _))
  have hrpow_eq : (L1 / √L2) ^ (4 / n) = L1 ^ (4 / n) / L2 ^ (2 / n) := by
    rw [Real.div_rpow hL1_nn (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hL2_pos.le,
      show (1 / 2 : ℝ) * (4 / n) = 2 / n by ring]
  rw [hrpow_eq] at hprod
  have hden_pos : 0 < L2 * L2 ^ (2 / n) := mul_pos hL2_pos (Real.rpow_pos_of_pos hL2_pos _)
  have hc_pos : 0 < π * Real.exp 1 * n := by positivity
  rw [Real.rpow_add hL2_pos, Real.rpow_one]
  have hstep : (2 * π * Real.exp 1 * n) * (L2 * L2 ^ (2 / n)) ≤ 4 * L1 ^ (4 / n) * G := by
    refine (mul_le_mul_of_nonneg_right hprod hden_pos.le).trans_eq ?_
    field_simp [hL2_pos.ne', (Real.rpow_pos_of_pos hL2_pos (2 / n)).ne']
  have hstep2 := mul_le_mul_of_nonneg_left hstep
    (by positivity : (0 : ℝ) ≤ (2 * π * Real.exp 1 * n)⁻¹)
  rw [inv_mul_cancel_left₀ (by positivity)] at hstep2
  refine hstep2.trans_eq ?_; field_simp [hc_pos.ne']; ring
end NashInequality

section UnconditionalNash1D

/-- **Unconditional 1D Nash inequality on `ℝ`**: for differentiable `g : ℝ → ℝ` in `L¹ ∩ L²`,
with finite second moment `∫ ‖x‖² g(x)²`, integrable entropy, and `g' ∈ L²`,
`(∫ g²)³ ≤ (2 / (π e)) * (∫ |g|)⁴ * ∫ (g')²`. -/
theorem nash_inequality_real {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg1 : Integrable g volume) (hg2 : Integrable (fun x : ℝ ↦ g x ^ 2) volume)
    (hg_m2 : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2 * g x ^ 2) volume)
    (hg_grad : Integrable (fun x : ℝ ↦ (deriv g x) ^ 2) volume)
    (hL2_pos : 0 < ∫ x : ℝ, g x ^ 2)
    (hlog : Integrable (fun x : ℝ ↦ (g x ^ 2 / ∫ y, g y ^ 2) *
      Real.log (g x ^ 2 / ∫ y, g y ^ 2)) volume) :
    (∫ x : ℝ, g x ^ 2) ^ (3 : ℝ) ≤
      2 / (π * Real.exp 1) * (∫ x : ℝ, |g x|) ^ (4 : ℝ) * ∫ x : ℝ, (deriv g x) ^ 2 := by
  set L2 : ℝ := ∫ x : ℝ, g x ^ 2
  set f : ℝ → ℝ := fun x ↦ g x ^ 2 / L2
  have hf_diff : Differentiable ℝ f := fun x ↦ (hasFDerivAt_sq_div (hg_diff x)).differentiableAt
  have hf_prob : IsProbabilityDensity f :=
    ⟨fun x ↦ div_nonneg (sq_nonneg _) hL2_pos.le, hg2.div_const L2,
      by dsimp only [f]; rw [integral_div, div_self hL2_pos.ne']⟩
  have hf_m2 : HasFiniteSecondMoment f :=
    ⟨hf_prob, (hg_m2.div_const L2).congr (ae_of_all _ fun x ↦ by dsimp only [f]; ring)⟩
  have hderiv_f (x : ℝ) : deriv f x = 2 * g x * deriv g x / L2 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ g y ^ 2) (2 * g x * deriv g x) x := by
      simpa [pow_one, mul_assoc] using (hg_diff x).hasDerivAt.fun_pow 2
    exact (h1.div_const L2).deriv
  have hJ : Integrable (fun x : ℝ ↦ (deriv f x) ^ 2 / f x) volume := by
    refine (hg_grad.const_mul (4 / L2)).mono'
      (((measurable_deriv f).pow_const 2).div hf_diff.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hf_prob.nonneg x)), hderiv_f]
    by_cases hg0 : g x = 0
    · rw [show (2 * g x * deriv g x / L2) ^ 2 / f x = 0 by simp [f, hg0]]; positivity
    · rw [show (2 * g x * deriv g x / L2) ^ 2 / f x = 4 / L2 * (deriv g x) ^ 2 by
        dsimp only [f]; field_simp [hL2_pos.ne', hg0]; ring]
  have hiso := two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_real hf_diff hf_m2 hlog hJ
  have hgrad_fderiv : (fun x : ℝ ↦ ‖fderiv ℝ g x‖ ^ 2) = fun x ↦ (deriv g x) ^ 2 :=
    funext fun x ↦ by
      rw [← toSpanSingleton_deriv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
        sq_abs]
  have hnash := nash_inequality_of_isoperimetric (E := ℝ) (by simp) hg_diff hg1 hg2
    (hgrad_fderiv ▸ hg_grad) hL2_pos hlog (by simpa using hiso)
  have hdim : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  rw [hdim, hgrad_fderiv] at hnash
  simpa only [div_one, mul_one, show (1 : ℝ) + 2 = 3 by norm_num] using hnash

/-- **Unconditional 1D Nash inequality on `EuclideanSpace ℝ (Fin 1)`**: for differentiable
`g : EuclideanSpace ℝ (Fin 1) → ℝ` in `L¹ ∩ L²`, with finite second moment, integrable entropy,
and `‖D g‖ ∈ L²`, `(∫ g²)³ ≤ (2 / (π e)) * (∫ |g|)⁴ * ∫ ‖D g‖²`. -/
theorem nash_inequality_fin1 {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg_diff : Differentiable ℝ g)
    (hg1 : Integrable g volume) (hg2 : Integrable (fun x ↦ g x ^ 2) volume)
    (hg_m2 : Integrable (fun x ↦ ‖x‖ ^ 2 * g x ^ 2) volume)
    (hg_grad : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2) volume)
    (hL2_pos : 0 < ∫ x, g x ^ 2)
    (hlog : Integrable (fun x ↦ (g x ^ 2 / ∫ y, g y ^ 2) *
      Real.log (g x ^ 2 / ∫ y, g y ^ 2)) volume) :
    (∫ x, g x ^ 2) ^ (3 : ℝ) ≤
      2 / (π * Real.exp 1) * (∫ x, |g x|) ^ (4 : ℝ) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 := by
  set L2 : ℝ := ∫ x, g x ^ 2
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ g x ^ 2 / L2
  have hf_diff : Differentiable ℝ f := fun x ↦ (hasFDerivAt_sq_div (hg_diff x)).differentiableAt
  have hf_prob : IsProbabilityDensity f :=
    ⟨fun x ↦ div_nonneg (sq_nonneg _) hL2_pos.le, hg2.div_const L2,
      by dsimp only [f]; rw [integral_div, div_self hL2_pos.ne']⟩
  have hf_m2 : HasFiniteSecondMoment f :=
    ⟨hf_prob, (hg_m2.div_const L2).congr (ae_of_all _ fun x ↦ by dsimp only [f]; ring)⟩
  have hJ : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / f x) volume := by
    refine (hg_grad.const_mul (4 / L2)).mono'
      ((((measurable_fderiv ℝ f).norm.pow_const 2).div
        hf_diff.continuous.measurable).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hf_prob.nonneg x)),
      (hasFDerivAt_sq_div (hg_diff x)).fderiv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hg0 : g x = 0
    · have hz : (2 * g x / L2) ^ 2 * ‖fderiv ℝ g x‖ ^ 2 / f x = 0 := by simp [f, hg0]
      rw [hz]; positivity
    · rw [show (2 * g x / L2) ^ 2 * ‖fderiv ℝ g x‖ ^ 2 / f x =
        4 / L2 * ‖fderiv ℝ g x‖ ^ 2 by dsimp only [f]; field_simp [hL2_pos.ne', hg0]; ring]
  have hiso := two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_fin1 hf_diff hf_m2 hlog hJ
  have hnash := nash_inequality_of_isoperimetric (E := EuclideanSpace ℝ (Fin 1)) (by simp)
    hg_diff hg1 hg2 hg_grad hL2_pos hlog (by simpa using hiso)
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) = 1 := by simp
  rw [hdim] at hnash
  simpa only [div_one, mul_one, show (1 : ℝ) + 2 = 3 by norm_num] using hnash
end UnconditionalNash1D
end LogSobolevAndNash

/-! ### Unconditional 1D Blachman–Stam and Shannon Entropy Power Inequalities for Convolution -/
section UnconditionalBlachmanStamAndEPI1D

private lemma hasLocationScore_cast {μ₁ μ₂ : Measure ℝ} (h : μ₁ = μ₂) {ρ : Lp ℝ 2 μ₁}
    (hρ : HasLocationScore μ₁ ρ) :
    ∃ ρ' : Lp ℝ 2 μ₂, HasLocationScore μ₂ ρ' ∧ (ρ' : ℝ → ℝ) =ᵐ[μ₂] (ρ : ℝ → ℝ) := by
  subst h; exact ⟨ρ, hρ, EventuallyEq.rfl⟩

/-- **Unconditional 1D Blachman–Stam inequality on `ℝ`** (quotient Fisher information form):
`(fisherInfoQuot f)⁻¹ + (fisherInfoQuot g)⁻¹ ≤ (fisherInfoQuot (densityConv f g))⁻¹`. -/
theorem inv_fisherInfoQuot_add_le_densityConv_real {f g : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : IsProbabilityDensity f)
    (hJf : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume)
    (hg_diff : Differentiable ℝ g) (hg : IsProbabilityDensity g)
    (hJg : Integrable (fun x ↦ (deriv g x) ^ 2 / g x) volume)
    (hfg_diff : Differentiable ℝ (densityConv f g))
    (hJfg : Integrable (fun x ↦ (deriv (densityConv f g) x) ^ 2 / densityConv f g x) volume) :
    (fisherInfoQuot f)⁻¹ + (fisherInfoQuot g)⁻¹ ≤ (fisherInfoQuot (densityConv f g))⁻¹ := by
  have hμ := hasLocationScore_withDensity_of_differentiable hf_diff hf.nonneg hf.integral_eq_one
    (integrable_deriv_of_fisherInfoQuot hf hJf) hJf
  have hν := hasLocationScore_withDensity_of_differentiable hg_diff hg.nonneg hg.integral_eq_one
    (integrable_deriv_of_fisherInfoQuot hg hJg) hJg
  have hbs := hμ.inv_add_inv_le_inv_toReal_locationFisherInfo_conv hν
  rw [withDensity_densityConv_real hf hg,
    locationFisherInfo_withDensity_eq_fisherInfoQuot_real hf_diff hf hJf,
    locationFisherInfo_withDensity_eq_fisherInfoQuot_real hg_diff hg hJg,
    locationFisherInfo_withDensity_eq_fisherInfoQuot_real hfg_diff
      (isProbabilityDensity_densityConv hf hg) hJfg] at hbs
  exact hbs

/-- **Unconditional 1D Blachman–Stam inequality on `ℝ`** (score-norm Fisher information form):
`(densityFisherInfo f)⁻¹ + (densityFisherInfo g)⁻¹ ≤ (densityFisherInfo (densityConv f g))⁻¹`. -/
theorem inv_fisherInfo_add_le_densityConv_real {f g : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : IsProbabilityDensity f)
    (hJf : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume)
    (hg_diff : Differentiable ℝ g) (hg : IsProbabilityDensity g)
    (hJg : Integrable (fun x ↦ (deriv g x) ^ 2 / g x) volume)
    (hfg_diff : Differentiable ℝ (densityConv f g))
    (hJfg : Integrable (fun x ↦ (deriv (densityConv f g) x) ^ 2 / densityConv f g x) volume) :
    (densityFisherInfo f)⁻¹ + (densityFisherInfo g)⁻¹ ≤
      (densityFisherInfo (densityConv f g))⁻¹ := by
  rw [fisherInfo_eq_fisherInfoQuot hf.nonneg hf_diff,
    fisherInfo_eq_fisherInfoQuot hg.nonneg hg_diff,
    fisherInfo_eq_fisherInfoQuot (isProbabilityDensity_densityConv hf hg).nonneg hfg_diff]
  exact inv_fisherInfoQuot_add_le_densityConv_real hf_diff hf hJf hg_diff hg hJg hfg_diff hJfg

/-- **Equality characterization in the 1D Blachman–Stam inequality for Lebesgue densities**:
`(fisherInfoQuot (densityConv f g))⁻¹ = (fisherInfoQuot f)⁻¹ + (fisherInfoQuot g)⁻¹` iff
`(μ_f ⊗ μ_g)`-a.e., the score `-(f ⋆ g)'(x + y) / (f ⋆ g)(x + y)` equals the
inverse-Fisher-weighted convex combination of `-f'(x) / f(x)` and `-g'(y) / g(y)`. -/
theorem inv_fisherInfoQuot_densityConv_eq_iff_real {f g : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : IsProbabilityDensity f)
    (hJf : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume)
    (hg_diff : Differentiable ℝ g) (hg : IsProbabilityDensity g)
    (hJg : Integrable (fun x ↦ (deriv g x) ^ 2 / g x) volume)
    (hfg_diff : Differentiable ℝ (densityConv f g))
    (hJfg : Integrable (fun x ↦ (deriv (densityConv f g) x) ^ 2 / densityConv f g x) volume) :
    (fisherInfoQuot (densityConv f g))⁻¹ = (fisherInfoQuot f)⁻¹ + (fisherInfoQuot g)⁻¹ ↔
      ∀ᵐ p ∂((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).prod
          (volume.withDensity fun x ↦ ENNReal.ofReal (g x))),
        -deriv (densityConv f g) (p.1 + p.2) / densityConv f g (p.1 + p.2) =
          (fisherInfoQuot g / (fisherInfoQuot f + fisherInfoQuot g)) * (-deriv f p.1 / f p.1) +
          (fisherInfoQuot f / (fisherInfoQuot f + fisherInfoQuot g)) * (-deriv g p.2 / g p.2) := by
  have hfg := isProbabilityDensity_densityConv hf hg
  have hμ := hasLocationScore_withDensity_of_differentiable hf_diff hf.nonneg hf.integral_eq_one
    (integrable_deriv_of_fisherInfoQuot hf hJf) hJf
  have hν := hasLocationScore_withDensity_of_differentiable hg_diff hg.nonneg hg.integral_eq_one
    (integrable_deriv_of_fisherInfoQuot hg hJg) hJg
  have hconv_base := hasLocationScore_withDensity_of_differentiable hfg_diff hfg.nonneg
    hfg.integral_eq_one (integrable_deriv_of_fisherInfoQuot hfg hJfg) hJfg
  have hwith := withDensity_densityConv_real hf hg
  obtain ⟨ρ_conv, hconv, hρ_conv_ae⟩ := hasLocationScore_cast hwith.symm hconv_base
  let _ := hμ.isProbabilityMeasure; let _ := hν.isProbabilityMeasure
  have heq := hμ.inv_toReal_locationFisherInfo_conv_eq_iff hν hconv
  have hJ_conv : (locationFisherInfo ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∗
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)))).toReal =
      fisherInfoQuot (densityConv f g) := by
    rw [hwith, locationFisherInfo_withDensity_eq_fisherInfoQuot_real hfg_diff hfg hJfg]
  rw [hJ_conv, locationFisherInfo_withDensity_eq_fisherInfoQuot_real hf_diff hf hJf,
    locationFisherInfo_withDensity_eq_fisherInfoQuot_real hg_diff hg hJg] at heq
  rw [heq]
  have hmp_add : MeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x))) := ⟨measurable_add, rfl⟩
  have hae_f := (measurePreserving_fst (ν := volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    ).quasiMeasurePreserving.ae_eq_comp (densityLocationScore_ae_eq hf_diff hf.nonneg hJf)
  have hae_g := (measurePreserving_snd (μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    ).quasiMeasurePreserving.ae_eq_comp (densityLocationScore_ae_eq hg_diff hg.nonneg hJg)
  have hconv_ae : (ρ_conv : ℝ → ℝ) =ᵐ[
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x))]
      fun x ↦ -deriv (densityConv f g) x / densityConv f g x :=
    hρ_conv_ae.trans (by rw [hwith]; exact densityLocationScore_ae_eq hfg_diff hfg.nonneg hJfg)
  have hae_fg := hmp_add.quasiMeasurePreserving.ae_eq_comp hconv_ae
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hae_f, hae_g, hae_fg] with p hp hf' hg' hfg'
    change ρ_conv (p.1 + p.2) = -deriv (densityConv f g) (p.1 + p.2) /
      densityConv f g (p.1 + p.2) at hfg'
    change densityLocationScore f hf_diff hf.nonneg hJf p.1 = -deriv f p.1 / f p.1 at hf'
    change densityLocationScore g hg_diff hg.nonneg hJg p.2 = -deriv g p.2 / g p.2 at hg'
    rw [← hfg', hp, hf', hg']
  · filter_upwards [h, hae_f, hae_g, hae_fg] with p hp hf' hg' hfg'
    change ρ_conv (p.1 + p.2) = -deriv (densityConv f g) (p.1 + p.2) /
      densityConv f g (p.1 + p.2) at hfg'
    change densityLocationScore f hf_diff hf.nonneg hJf p.1 = -deriv f p.1 / f p.1 at hf'
    change densityLocationScore g hg_diff hg.nonneg hJg p.2 = -deriv g p.2 / g p.2 at hg'
    rw [hfg', hp, ← hf', ← hg']

/-- **Unconditional 1D Shannon Entropy Power Inequality on `ℝ`**: for differentiable Lebesgue
probability densities `f, g : ℝ → ℝ` with finite second moments and integrable Fisher quotients
`(deriv f)² / f` and `(deriv g)² / g`,
`shannonEntropyPower f + shannonEntropyPower g ≤ shannonEntropyPower (densityConv f g)`. -/
theorem shannonEntropyPower_add_le_densityConv_real {f g : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : HasFiniteSecondMoment f)
    (hJf : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume)
    (hg_diff : Differentiable ℝ g) (hg : HasFiniteSecondMoment g)
    (hJg : Integrable (fun x ↦ (deriv g x) ^ 2 / g x) volume) :
    shannonEntropyPower f + shannonEntropyPower g ≤ shannonEntropyPower (densityConv f g) := by
  have hμ := hasLocationScore_withDensity_of_differentiable hf_diff hf.1.nonneg
    hf.1.integral_eq_one (integrable_deriv_of_fisherInfoQuot hf.1 hJf) hJf
  have hν := hasLocationScore_withDensity_of_differentiable hg_diff hg.1.nonneg
    hg.1.integral_eq_one (integrable_deriv_of_fisherInfoQuot hg.1 hJg) hJg
  have hμ2 := memLp_id_two_withDensity_real hf_diff hf
  have hν2 := memLp_id_two_withDensity_real hg_diff hg
  have hfg_prob := isProbabilityDensity_densityConv hf.1 hg.1
  have hwith := withDensity_densityConv_real hf.1 hg.1
  let _ := hμ.isProbabilityMeasure; let _ := hν.isProbabilityMeasure
  have hμν := hμ.conv (volume.withDensity fun x ↦ ENNReal.ofReal (g x))
  have hμν2 : MemLp id 2 ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∗
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x))) := by
    rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
    exact (hμ2.comp_measurePreserving measurePreserving_fst).add
      (hν2.comp_measurePreserving measurePreserving_snd)
  have hf_log := integrable_mul_log_of_diffEntropy_ne_bot_ne_top hf.1
    (hμ.diffEntropy_ne_bot hμ2) (hμ.diffEntropy_ne_top hμ2)
  have hg_log := integrable_mul_log_of_diffEntropy_ne_bot_ne_top hg.1
    (hν.diffEntropy_ne_bot hν2) (hν.diffEntropy_ne_top hν2)
  have hfg_log := integrable_mul_log_of_diffEntropy_ne_bot_ne_top hfg_prob
    (hwith ▸ hμν.diffEntropy_ne_bot hμν2) (hwith ▸ hμν.diffEntropy_ne_top hμν2)
  have hepi := hμ.exp_two_mul_diffEntropy_add_le_conv hν hμ2 hν2
  rw [hwith, ← shannonDiffEntropy_eq_toReal_diffEntropy_real hf.1 hf_log,
    ← shannonDiffEntropy_eq_toReal_diffEntropy_real hg.1 hg_log,
    ← shannonDiffEntropy_eq_toReal_diffEntropy_real hfg_prob hfg_log] at hepi
  simpa [shannonEntropyPower_of_finrank_pos (by simp : 0 < Module.finrank ℝ ℝ)] using hepi

/-- **Unconditional 1D Blachman–Stam inequality on `EuclideanSpace ℝ (Fin 1)`** (quotient Fisher
information form):
`(fisherInfoQuot f)⁻¹ + (fisherInfoQuot g)⁻¹ ≤ (fisherInfoQuot (densityConv f g))⁻¹`. -/
theorem inv_fisherInfoQuot_add_le_densityConv_fin1 {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : IsProbabilityDensity f)
    (hJf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / f x) volume)
    (hg_diff : Differentiable ℝ g) (hg : IsProbabilityDensity g)
    (hJg : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 / g x) volume)
    (hfg_diff : Differentiable ℝ (densityConv f g))
    (hJfg : Integrable (fun x ↦ ‖fderiv ℝ (densityConv f g) x‖ ^ 2 / densityConv f g x) volume) :
    (fisherInfoQuot f)⁻¹ + (fisherInfoQuot g)⁻¹ ≤ (fisherInfoQuot (densityConv f g))⁻¹ := by
  obtain ⟨hf_d, hf_p, hf_J, _, hf_I⟩ := fin1_transport_density hf_diff hf hJf
  obtain ⟨hg_d, hg_p, hg_J, _, hg_I⟩ := fin1_transport_density hg_diff hg hJg
  obtain ⟨hfg_d, _, hfg_J, _, hfg_I⟩ :=
    fin1_transport_density hfg_diff (isProbabilityDensity_densityConv hf hg) hJfg
  have hcomp : densityConv (f ∘ realToEuclideanFin1) (g ∘ realToEuclideanFin1) =
      (densityConv f g) ∘ realToEuclideanFin1 :=
    funext (densityConv_comp_linearIsometryEquiv realToEuclideanFin1 f g)
  rw [← hf_I, ← hg_I, ← hfg_I, ← hcomp]
  exact inv_fisherInfoQuot_add_le_densityConv_real hf_d hf_p hf_J hg_d hg_p hg_J
    (hcomp ▸ hfg_d) (hcomp ▸ hfg_J)

/-- **Unconditional 1D Blachman–Stam inequality on `EuclideanSpace ℝ (Fin 1)`** (score-norm Fisher
information form):
`(densityFisherInfo f)⁻¹ + (densityFisherInfo g)⁻¹ ≤ (densityFisherInfo (densityConv f g))⁻¹`. -/
theorem inv_fisherInfo_add_le_densityConv_fin1 {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : IsProbabilityDensity f)
    (hJf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / f x) volume)
    (hg_diff : Differentiable ℝ g) (hg : IsProbabilityDensity g)
    (hJg : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 / g x) volume)
    (hfg_diff : Differentiable ℝ (densityConv f g))
    (hJfg : Integrable (fun x ↦ ‖fderiv ℝ (densityConv f g) x‖ ^ 2 / densityConv f g x) volume) :
    (densityFisherInfo f)⁻¹ + (densityFisherInfo g)⁻¹ ≤
      (densityFisherInfo (densityConv f g))⁻¹ := by
  rw [fisherInfo_eq_fisherInfoQuot hf.nonneg hf_diff,
    fisherInfo_eq_fisherInfoQuot hg.nonneg hg_diff,
    fisherInfo_eq_fisherInfoQuot (isProbabilityDensity_densityConv hf hg).nonneg hfg_diff]
  exact inv_fisherInfoQuot_add_le_densityConv_fin1 hf_diff hf hJf hg_diff hg hJg hfg_diff hJfg

/-- **Unconditional 1D Shannon Entropy Power Inequality on `EuclideanSpace ℝ (Fin 1)`**: for
differentiable Lebesgue probability densities `f, g : EuclideanSpace ℝ (Fin 1) → ℝ` with finite
second moments and integrable Fisher quotients,
`shannonEntropyPower f + shannonEntropyPower g ≤ shannonEntropyPower (densityConv f g)`. -/
theorem shannonEntropyPower_add_le_densityConv_fin1 {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : HasFiniteSecondMoment f)
    (hJf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / f x) volume)
    (hg_diff : Differentiable ℝ g) (hg : HasFiniteSecondMoment g)
    (hJg : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 / g x) volume) :
    shannonEntropyPower f + shannonEntropyPower g ≤ shannonEntropyPower (densityConv f g) := by
  obtain ⟨hf_d, _, hf_J, hf_pow, _⟩ := fin1_transport_density hf_diff hf.1 hJf
  obtain ⟨hg_d, _, hg_J, hg_pow, _⟩ := fin1_transport_density hg_diff hg.1 hJg
  obtain ⟨hf_m2, _⟩ := hasFiniteSecondMoment_comp_realToEuclideanFin1 hf
  obtain ⟨hg_m2, _⟩ := hasFiniteSecondMoment_comp_realToEuclideanFin1 hg
  have hcomp : densityConv (f ∘ realToEuclideanFin1) (g ∘ realToEuclideanFin1) =
      (densityConv f g) ∘ realToEuclideanFin1 :=
    funext (densityConv_comp_linearIsometryEquiv realToEuclideanFin1 f g)
  rw [← hf_pow, ← hg_pow, ← shannonEntropyPower_comp_realToEuclideanFin1 (densityConv f g), ← hcomp]
  exact shannonEntropyPower_add_le_densityConv_real hf_d hf_m2 hf_J hg_d hg_m2 hg_J

end UnconditionalBlachmanStamAndEPI1D
end InformationTheory
