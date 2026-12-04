module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Dirichlet--Laplace Shrinkage Priors and Scale-Mixture Representations

This module develops the measure-theoretic foundations of Dirichlet--Laplace (DL) hierarchical
shrinkage priors (Bhattacharya, Pati, Pillai, and Dunson, 2015), together with the
Gaussian--exponential scale-mixture representation of the Laplace distribution, moment-matched
parametrizations of the canonical log-normal variance prior `TauCeti.Probability.logNormalMeasure`,
and an exact finite-sample lower bound for isotropic Gaussian measures of Euclidean closed balls.

## Main definitions

* `ProbabilityTheory.laplaceScaleMixture`: Gaussian scale mixture with `Exp(1/2)` mixing law,
  representing a centered Laplace distribution with scale parameter `b`.
* `ProbabilityTheory.dirichletLaplaceMeasure`: Dirichlet--Laplace hierarchical prior on `ι → ℝ`
  obtained by mixing independent coordinatewise Laplace laws over `(φ, τ) ~ Dir(a, ..., a) ×
  Gamma(card ι * a, 1 / 2)`.
* `ProbabilityTheory.dirichletLaplaceGaussianMixture`: equivalent Gaussian scale-mixture
  representation of the Dirichlet--Laplace prior introducing independent `Exp(1/2)` local scales.

## Main results

* `ProbabilityTheory.laplaceMeasure_eq_laplaceScaleMixture`: for `0 < b`,
  `TauCeti.Probability.laplaceMeasure 0 b = laplaceScaleMixture b`.
* `ProbabilityTheory.dirichletLaplaceMeasure_eq_gaussianMixture`: for `[Nonempty ι]` and `0 < a`,
  `dirichletLaplaceMeasure ι a = dirichletLaplaceGaussianMixture ι a`.
* `ProbabilityTheory.logNormalMeasure_integral_id_and_variance_eq`: explicit `(μ, v)`
  parametrization achieving any prescribed positive mean and nonnegative variance for
  `TauCeti.Probability.logNormalMeasure`.
* `ProbabilityTheory.measureReal_closedBall_isotropicGaussian_ge`: exact finite-sample lower bound
  for the measure of `Metric.closedBall x₀ τ` under an isotropic `n`-dimensional Gaussian law.

All results are proved under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

public section

/-! ### Private measure-theoretic helpers for product kernels and mixtures -/

private lemma isFiniteMeasure_laplaceMeasure (μ b : ℝ) :
    IsFiniteMeasure (TauCeti.Probability.laplaceMeasure μ b) := by
  by_cases hb : 0 < b
  · have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
    infer_instance
  · rw [TauCeti.Probability.laplaceMeasure_of_nonpos (not_lt.mp hb)]
    infer_instance

private lemma measurable_gaussianReal_zero_scale (b : ℝ) :
    Measurable (fun ψ : ℝ ↦ gaussianReal 0 (Real.toNNReal (ψ * b ^ 2))) :=
  measurable_gaussianReal.comp
    (measurable_const.prodMk ((measurable_id.mul_const (b ^ 2)).real_toNNReal))

private lemma measurable_measure_pi {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {K : ∀ i, Ω → Measure (α i)} (hK : ∀ i, Measurable (K i))
    (hfin : ∀ i ω, IsFiniteMeasure (K i ω)) :
    Measurable (fun ω ↦ Measure.pi (fun i ↦ K i ω)) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs ↦ ?_)
  have hpi : ∀ ω, IsFiniteMeasure (Measure.pi (fun i ↦ K i ω)) := fun ω ↦ by
    have : ∀ i, IsFiniteMeasure (K i ω) := fun i ↦ hfin i ω
    infer_instance
  have huniv : Measurable (fun ω ↦ Measure.pi (fun i ↦ K i ω) Set.univ) := by
    have heq : (fun ω ↦ Measure.pi (fun i ↦ K i ω) Set.univ) =
        fun ω ↦ ∏ i : ι, K i ω Set.univ := by
      ext ω
      have : ∀ i, SigmaFinite (K i ω) := fun i ↦ by
        have := hfin i ω
        infer_instance
      have huniv_pi : (Set.univ : Set (∀ i, α i)) = Set.univ.pi (fun _ ↦ Set.univ) := by
        ext x; simp
      rw [huniv_pi, Measure.pi_pi]
    rw [heq]
    exact Finset.measurable_prod Finset.univ (fun i _ ↦
      (Measure.measurable_coe MeasurableSet.univ).comp (hK i))
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ Measurable (fun ω ↦ Measure.pi (fun i ↦ K i ω) t))
    (generateFrom_pi (α := α)).symm isPiSystem_pi ?_ ?_ ?_ ?_ s hs
  · simp only [measure_empty]
    exact measurable_const
  · rintro t ⟨r, hr, rfl⟩
    have hr' : ∀ i, MeasurableSet (r i) := fun i ↦ hr i (Set.mem_univ i)
    have heq : (fun ω ↦ Measure.pi (fun i ↦ K i ω) (Set.univ.pi r)) =
        fun ω ↦ ∏ i : ι, K i ω (r i) := by
      ext ω
      have : ∀ i, SigmaFinite (K i ω) := fun i ↦ by
        have := hfin i ω
        infer_instance
      exact Measure.pi_pi _ _
    rw [heq]
    exact Finset.measurable_prod Finset.univ (fun i _ ↦
      (Measure.measurable_coe (hr' i)).comp (hK i))
  · intro t ht hmeas
    have heq : (fun ω ↦ Measure.pi (fun i ↦ K i ω) tᶜ) =
        fun ω ↦ Measure.pi (fun i ↦ K i ω) Set.univ - Measure.pi (fun i ↦ K i ω) t := by
      ext ω
      have := hpi ω
      exact measure_compl ht (measure_ne_top _ _)
    rw [heq]
    exact huniv.sub hmeas
  · intro f hdisj hmf hmeas
    have heq : (fun ω ↦ Measure.pi (fun i ↦ K i ω) (⋃ n, f n)) =
        fun ω ↦ ∑' n, Measure.pi (fun i ↦ K i ω) (f n) := by
      ext ω
      exact measure_iUnion hdisj hmf
    rw [heq]
    exact Measurable.tsum hmeas

private lemma measure_pi_bind {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (K : ∀ i, α i → Measure (β i)) (hK : ∀ i, Measurable (K i))
    (hprob : ∀ i x, IsProbabilityMeasure (K i x)) :
    Measure.pi (fun i ↦ (ν i).bind (K i)) =
      (Measure.pi ν).bind (fun x ↦ Measure.pi (fun i ↦ K i (x i))) := by
  have hbind_prob : ∀ i, IsProbabilityMeasure ((ν i).bind (K i)) := fun i ↦
    isProbabilityMeasure_bind (hK i).aemeasurable (Filter.Eventually.of_forall (hprob i))
  have hKpi : Measurable (fun x : ∀ i, α i ↦ Measure.pi (fun i ↦ K i (x i))) :=
    measurable_measure_pi (fun i ↦ (hK i).comp (measurable_pi_apply i)) (fun i x ↦ by
      have := hprob i (x i)
      infer_instance)
  refine Measure.pi_eq (fun s hs ↦ ?_)
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) hKpi.aemeasurable]
  have h1 : (fun x : ∀ i, α i ↦ Measure.pi (fun i ↦ K i (x i)) (Set.univ.pi s)) =
      fun x ↦ ∏ i : ι, K i (x i) (s i) := by
    ext x
    have : ∀ i, IsProbabilityMeasure (K i (x i)) := fun i ↦ hprob i (x i)
    exact Measure.pi_pi _ _
  have hmeas : ∀ i, Measurable (fun y : α i ↦ K i y (s i)) :=
    fun i ↦ (Measure.measurable_coe (hs i)).comp (hK i)
  rw [h1, TauCeti.lintegral_fintype_prod_eq_prod ν hmeas]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  rw [Measure.bind_apply (hs i) (hK i).aemeasurable]

private lemma measurable_dirichletLaplaceKernel (ι : Type*) [Fintype ι] :
    Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      Measure.pi (fun j : ι ↦ TauCeti.Probability.laplaceMeasure 0 (p.1 j * p.2))) := by
  refine measurable_measure_pi (fun j ↦ ?_) (fun j p ↦ isFiniteMeasure_laplaceMeasure 0 _)
  have hcoord : Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ p.1 j) :=
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).measurable).comp measurable_fst
  exact TauCeti.Probability.measurable_laplaceMeasure.comp
    (measurable_const.prodMk (hcoord.mul measurable_snd))

private lemma measurable_dirichletLaplaceGaussianKernel (ι : Type*) [Fintype ι] :
    Measurable (fun p : (EuclideanSpace ℝ ι × ℝ) × (ι → ℝ) ↦
      Measure.pi (fun j : ι ↦
        gaussianReal 0 (Real.toNNReal (p.2 j * (p.1.1 j * p.1.2) ^ 2)))) := by
  refine measurable_measure_pi (fun j ↦ ?_) (fun _ _ ↦ inferInstance)
  have hφ : Measurable (fun p : (EuclideanSpace ℝ ι × ℝ) × (ι → ℝ) ↦ p.1.1 j) :=
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).measurable).comp
      (measurable_fst.comp measurable_fst)
  have hτ : Measurable (fun p : (EuclideanSpace ℝ ι × ℝ) × (ι → ℝ) ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  have hψ : Measurable (fun p : (EuclideanSpace ℝ ι × ℝ) × (ι → ℝ) ↦ p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hvar : Measurable (fun p : (EuclideanSpace ℝ ι × ℝ) × (ι → ℝ) ↦
      Real.toNNReal (p.2 j * (p.1.1 j * p.1.2) ^ 2)) :=
    (hψ.mul ((hφ.mul hτ).pow_const 2)).real_toNNReal
  exact measurable_gaussianReal.comp (measurable_const.prodMk hvar)

/-! ### Section 1: Gaussian--Exponential scale-mixture representation of the Laplace law -/

/-- Gaussian scale mixture of centered normal laws with `Exp(1/2) = Gamma(1, 1/2)` mixing
variable, scaled by `b ^ 2`. For `0 < b`, this equals the centered Laplace distribution with scale
parameter `b`. -/
noncomputable def laplaceScaleMixture (b : ℝ) : Measure ℝ :=
  (gammaMeasure 1 (1 / 2)).bind (fun ψ ↦ gaussianReal 0 (Real.toNNReal (ψ * b ^ 2)))

/-- Definitional equation for `laplaceScaleMixture`. -/
theorem laplaceScaleMixture_def (b : ℝ) :
    laplaceScaleMixture b =
      (gammaMeasure 1 (1 / 2)).bind (fun ψ ↦ gaussianReal 0 (Real.toNNReal (ψ * b ^ 2))) := by
  rfl

/-- `laplaceScaleMixture b` is a probability measure for every scale parameter `b : ℝ`. -/
instance isProbabilityMeasure_laplaceScaleMixture (b : ℝ) :
    IsProbabilityMeasure (laplaceScaleMixture b) := by
  rw [laplaceScaleMixture_def]
  have : IsProbabilityMeasure (gammaMeasure 1 (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one (by norm_num)
  exact isProbabilityMeasure_bind (measurable_gaussianReal_zero_scale b).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ inferInstance)

/-- Measure evaluation formula for `laplaceScaleMixture`. -/
@[simp]
theorem laplaceScaleMixture_apply (b : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    laplaceScaleMixture b s =
      ∫⁻ ψ, gaussianReal 0 (Real.toNNReal (ψ * b ^ 2)) s ∂gammaMeasure 1 (1 / 2) := by
  rw [laplaceScaleMixture_def,
    Measure.bind_apply hs (measurable_gaussianReal_zero_scale b).aemeasurable]

/-- Characteristic function of the Gaussian--exponential scale mixture `laplaceScaleMixture b`. -/
@[simp]
theorem charFun_laplaceScaleMixture (b t : ℝ) :
    charFun (laplaceScaleMixture b) t = 1 / (1 + (b : ℂ) ^ 2 * (t : ℂ) ^ 2) := by
  have hK : Measurable (fun ψ : ℝ ↦ gaussianReal 0 (Real.toNNReal (ψ * b ^ 2))) :=
    measurable_gaussianReal_zero_scale b
  have hprob : IsProbabilityMeasure (gammaMeasure 1 (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one (by norm_num)
  have hf_int : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (laplaceScaleMixture b) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).aestronglyMeasurable
    · have hnorm : (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hnorm, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, laplaceScaleMixture_def]
  have hbind : ∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
        ∂((gammaMeasure 1 (1 / 2)).bind fun ψ ↦ gaussianReal 0 (Real.toNNReal (ψ * b ^ 2))) =
      ∫ ψ, ∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
        ∂gaussianReal 0 (Real.toNNReal (ψ * b ^ 2)) ∂gammaMeasure 1 (1 / 2) :=
    Measure.integral_bind hK.aemeasurable (by simpa [laplaceScaleMixture_def] using hf_int)
  rw [hbind]
  have hinner : ∫ ψ, ∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
        ∂gaussianReal 0 (Real.toNNReal (ψ * b ^ 2)) ∂gammaMeasure 1 (1 / 2) =
      ∫ ψ, ((Real.exp ((-b ^ 2 * t ^ 2 / 2) * ψ) : ℝ) : ℂ) ∂gammaMeasure 1 (1 / 2) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 1 (1 / 2)] with ψ hψ
    have hcf := charFun_gaussianReal (μ := 0) (v := Real.toNNReal (ψ * b ^ 2)) t
    rw [charFun_apply_real] at hcf
    have hnn : 0 ≤ ψ * b ^ 2 := mul_nonneg hψ.le (sq_nonneg b)
    have hcoe : ((Real.toNNReal (ψ * b ^ 2) : ℝ≥0) : ℝ) = ψ * b ^ 2 :=
      Real.coe_toNNReal _ hnn
    rw [hcf, Complex.ofReal_exp]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [show ((((Real.toNNReal (ψ * b ^ 2) : ℝ≥0) : ℝ) : ℂ)) = ((ψ * b ^ 2 : ℝ) : ℂ) by
      exact_mod_cast hcoe]
    push_cast
    ring
  rw [hinner]
  have hint_coe : ∫ ψ, ((Real.exp ((-b ^ 2 * t ^ 2 / 2) * ψ) : ℝ) : ℂ) ∂gammaMeasure 1 (1 / 2) =
      ((∫ ψ, Real.exp ((-b ^ 2 * t ^ 2 / 2) * ψ) ∂gammaMeasure 1 (1 / 2) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hint_coe]
  have hlt : -b ^ 2 * t ^ 2 / 2 < (1 : ℝ) / 2 := by nlinarith [sq_nonneg (b * t)]
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (a := 1) (r := 1 / 2)
    zero_lt_one (by norm_num) hlt
  simp only [mgf, id_eq] at hmgf
  have hval : ∫ ψ, Real.exp ((-b ^ 2 * t ^ 2 / 2) * ψ) ∂gammaMeasure 1 (1 / 2) =
      1 / (1 + b ^ 2 * t ^ 2) := by
    rw [hmgf]
    have h1 : 1 - -b ^ 2 * t ^ 2 / 2 / ((1 : ℝ) / 2) = 1 + b ^ 2 * t ^ 2 := by ring
    rw [h1, Real.rpow_neg_one, one_div]
  rw [hval]
  push_cast
  rfl

/-- Gaussian--exponential scale-mixture representation of the centered Laplace distribution:
for `0 < b`, `Laplace(0, b)` is the `Exp(1/2)` scale mixture of `N(0, ψ b ^ 2)`. -/
theorem laplaceMeasure_eq_laplaceScaleMixture {b : ℝ} (hb : 0 < b) :
    TauCeti.Probability.laplaceMeasure 0 b = laplaceScaleMixture b := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  refine Measure.ext_of_charFun ?_
  ext t
  rw [TauCeti.Probability.charFun_laplaceMeasure hb 0 t, charFun_laplaceScaleMixture]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]

/-! ### Section 2: Dirichlet--Laplace hierarchical shrinkage prior -/

/-- The Dirichlet--Laplace hierarchical prior `DL_a` on `ι → ℝ`, obtained by drawing
`φ ~ Dir(a, ..., a)` and `τ ~ Gamma(card ι * a, 1 / 2)` independently and then sampling
coordinates independently from `Laplace(0, φ_j * τ)`. -/
noncomputable def dirichletLaplaceMeasure (ι : Type*) [Fintype ι] (a : ℝ) : Measure (ι → ℝ) :=
  ((TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
    (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))).bind
      (fun p ↦ Measure.pi (fun j ↦ TauCeti.Probability.laplaceMeasure 0 (p.1 j * p.2)))

/-- Definitional equation for `dirichletLaplaceMeasure`. -/
theorem dirichletLaplaceMeasure_def (ι : Type*) [Fintype ι] (a : ℝ) :
    dirichletLaplaceMeasure ι a =
      ((TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
        (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))).bind
          (fun p ↦ Measure.pi (fun j ↦ TauCeti.Probability.laplaceMeasure 0 (p.1 j * p.2))) := by
  rfl

/-- Equivalent Gaussian scale-mixture representation of the Dirichlet--Laplace prior `DL_a`,
introducing independent local variance scales `ψ_j ~ Exp(1/2) = Gamma(1, 1/2)` and conditional
coordinates `θ_j | ψ, φ, τ ~ N(0, ψ_j * (φ_j * τ) ^ 2)`. -/
noncomputable def dirichletLaplaceGaussianMixture (ι : Type*) [Fintype ι] (a : ℝ) :
    Measure (ι → ℝ) :=
  (((TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
    (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))).prod
      (Measure.pi (fun _ : ι ↦ gammaMeasure 1 (1 / 2)))).bind
        (fun p ↦ Measure.pi
          (fun j ↦ gaussianReal 0 (Real.toNNReal (p.2 j * (p.1.1 j * p.1.2) ^ 2))))

/-- Definitional equation for `dirichletLaplaceGaussianMixture`. -/
theorem dirichletLaplaceGaussianMixture_def (ι : Type*) [Fintype ι] (a : ℝ) :
    dirichletLaplaceGaussianMixture ι a =
      (((TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
        (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))).prod
          (Measure.pi (fun _ : ι ↦ gammaMeasure 1 (1 / 2)))).bind
            (fun p ↦ Measure.pi
              (fun j ↦ gaussianReal 0 (Real.toNNReal (p.2 j * (p.1.1 j * p.1.2) ^ 2)))) := by
  rfl

/-- Lintegral disintegration formula for `dirichletLaplaceMeasure` over `(φ, τ)`. -/
@[simp]
theorem dirichletLaplaceMeasure_apply (ι : Type*) [Fintype ι] (a : ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    dirichletLaplaceMeasure ι a s =
      ∫⁻ p, Measure.pi (fun j ↦ TauCeti.Probability.laplaceMeasure 0 (p.1 j * p.2)) s
        ∂((TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
          (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))) := by
  rw [dirichletLaplaceMeasure_def,
    Measure.bind_apply hs (measurable_dirichletLaplaceKernel ι).aemeasurable]

/-- Lintegral disintegration formula for `dirichletLaplaceGaussianMixture` over `((φ, τ), ψ)`. -/
@[simp]
theorem dirichletLaplaceGaussianMixture_apply (ι : Type*) [Fintype ι] (a : ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    dirichletLaplaceGaussianMixture ι a s =
      ∫⁻ p, Measure.pi
          (fun j ↦ gaussianReal 0 (Real.toNNReal (p.2 j * (p.1.1 j * p.1.2) ^ 2))) s
        ∂(((TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
          (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))).prod
            (Measure.pi (fun _ : ι ↦ gammaMeasure 1 (1 / 2)))) := by
  rw [dirichletLaplaceGaussianMixture_def,
    Measure.bind_apply hs (measurable_dirichletLaplaceGaussianKernel ι).aemeasurable]

private lemma isProbabilityMeasure_dirichlet_prod_gamma {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure
      ((TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
        (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))) := by
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ ha)
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) * a :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) ha
  have : IsProbabilityMeasure (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure hcard (by norm_num)
  infer_instance

/-- For nonempty finite `ι` and `0 < a`, `dirichletLaplaceMeasure ι a` is a probability measure. -/
theorem isProbabilityMeasure_dirichletLaplaceMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (dirichletLaplaceMeasure ι a) := by
  rw [dirichletLaplaceMeasure_def]
  have hμ₀ := isProbabilityMeasure_dirichlet_prod_gamma (ι := ι) ha
  have hdir : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ ha)
  have hgam : IsProbabilityMeasure (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure
      (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) ha) (by norm_num)
  refine isProbabilityMeasure_bind (measurable_dirichletLaplaceKernel ι).aemeasurable ?_
  have h1 : ∀ᵐ p ∂((TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
      (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))), ∀ j : ι, 0 < p.1 j :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      TauCeti.Probability.ae_pos_dirichletMeasure
  have h2 : ∀ᵐ p ∂((TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
      (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))), 0 < p.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (TauCeti.Probability.ae_pos_gammaMeasure _ _)
  filter_upwards [h1, h2] with p hp1 hp2
  have : ∀ j : ι, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (p.1 j * p.2)) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (mul_pos (hp1 j) hp2) 0
  infer_instance

/-- For nonempty finite `ι` and `0 < a`, `dirichletLaplaceGaussianMixture ι a` is a probability
measure. -/
theorem isProbabilityMeasure_dirichletLaplaceGaussianMixture {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (dirichletLaplaceGaussianMixture ι a) := by
  rw [dirichletLaplaceGaussianMixture_def]
  have hμ₀ := isProbabilityMeasure_dirichlet_prod_gamma (ι := ι) ha
  have hexp : IsProbabilityMeasure (gammaMeasure 1 (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one (by norm_num)
  refine isProbabilityMeasure_bind
    (measurable_dirichletLaplaceGaussianKernel ι).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ inferInstance)

/-- Equivalence of the Dirichlet--Laplace hierarchical prior and its Gaussian scale-mixture
representation for `[Nonempty ι]` and `0 < a`. -/
theorem dirichletLaplaceMeasure_eq_gaussianMixture {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ℝ} (ha : 0 < a) :
    dirichletLaplaceMeasure ι a = dirichletLaplaceGaussianMixture ι a := by
  have hdir : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ ha)
  have hgam : IsProbabilityMeasure (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure
      (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) ha) (by norm_num)
  have hexp : IsProbabilityMeasure (gammaMeasure 1 (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one (by norm_num)
  set μ₀ : Measure (EuclideanSpace ℝ ι × ℝ) :=
    (TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ a)).prod
      (gammaMeasure ((Fintype.card ι : ℝ) * a) (1 / 2))
  set ν : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gammaMeasure 1 (1 / 2))
  refine Measure.ext fun s hs ↦ ?_
  rw [dirichletLaplaceMeasure_apply ι a hs, dirichletLaplaceGaussianMixture_apply ι a hs]
  have hf_meas : Measurable (fun q : (EuclideanSpace ℝ ι × ℝ) × (ι → ℝ) ↦
      Measure.pi (fun j : ι ↦
        gaussianReal 0 (Real.toNNReal (q.2 j * (q.1.1 j * q.1.2) ^ 2))) s) :=
    (Measure.measurable_coe hs).comp (measurable_dirichletLaplaceGaussianKernel ι)
  rw [MeasureTheory.lintegral_prod _ hf_meas.aemeasurable]
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ p ∂μ₀, ∀ j : ι, 0 < p.1 j :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      TauCeti.Probability.ae_pos_dirichletMeasure
  have h2 : ∀ᵐ p ∂μ₀, 0 < p.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (TauCeti.Probability.ae_pos_gammaMeasure _ _)
  filter_upwards [h1, h2] with p hp1 hp2
  have hpi_eq : Measure.pi (fun j : ι ↦ TauCeti.Probability.laplaceMeasure 0 (p.1 j * p.2)) =
      ν.bind (fun ψ ↦ Measure.pi (fun j : ι ↦
        gaussianReal 0 (Real.toNNReal (ψ j * (p.1 j * p.2) ^ 2)))) := by
    have hcoord : (fun j : ι ↦ TauCeti.Probability.laplaceMeasure 0 (p.1 j * p.2)) =
        fun j : ι ↦ (gammaMeasure 1 (1 / 2)).bind
          (fun ψj ↦ gaussianReal 0 (Real.toNNReal (ψj * (p.1 j * p.2) ^ 2))) := by
      ext j
      rw [laplaceMeasure_eq_laplaceScaleMixture (mul_pos (hp1 j) hp2), laplaceScaleMixture_def]
    rw [hcoord]
    exact measure_pi_bind (fun _ : ι ↦ gammaMeasure 1 (1 / 2))
      (fun j ψj ↦ gaussianReal 0 (Real.toNNReal (ψj * (p.1 j * p.2) ^ 2)))
      (fun j ↦ measurable_gaussianReal_zero_scale (p.1 j * p.2))
      (fun _ _ ↦ inferInstance)
  rw [hpi_eq]
  have hKψ : Measurable (fun ψ : ι → ℝ ↦
      Measure.pi (fun j : ι ↦ gaussianReal 0 (Real.toNNReal (ψ j * (p.1 j * p.2) ^ 2)))) :=
    measurable_measure_pi
      (fun j ↦ (measurable_gaussianReal_zero_scale (p.1 j * p.2)).comp (measurable_pi_apply j))
      (fun _ _ ↦ inferInstance)
  rw [Measure.bind_apply hs hKψ.aemeasurable]

/-! ### Section 3: Moment-matched parametrization of the canonical log-normal prior -/

/-- Moment-matching parametrization of `TauCeti.Probability.logNormalMeasure`: for any target
mean `m > 0` and variance `s ≥ 0`, setting `v = toNNReal (log (1 + s / m ^ 2))` and
`μ = log m - log (1 + s / m ^ 2) / 2` yields mean `m` and variance `s`. -/
theorem logNormalMeasure_integral_id_and_variance_eq {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    let v : ℝ≥0 := Real.toNNReal (Real.log (1 + s / m ^ 2))
    let μ : ℝ := Real.log m - Real.log (1 + s / m ^ 2) / 2
    (∫ x, x ∂TauCeti.Probability.logNormalMeasure μ v = m) ∧
      variance id (TauCeti.Probability.logNormalMeasure μ v) = s := by
  intro v μ
  have hratio : 0 ≤ s / m ^ 2 := div_nonneg hs (sq_nonneg m)
  have h1 : 1 ≤ 1 + s / m ^ 2 := le_add_of_nonneg_right hratio
  have hpos : 0 < 1 + s / m ^ 2 := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + s / m ^ 2) := Real.log_nonneg h1
  have hv_coe : (v : ℝ) = Real.log (1 + s / m ^ 2) := Real.coe_toNNReal _ hlog_nn
  constructor
  · rw [TauCeti.Probability.integral_id_logNormalMeasure, hv_coe]
    have hsum : μ + Real.log (1 + s / m ^ 2) / 2 = Real.log m := by
      dsimp [μ]; ring
    rw [hsum, Real.exp_log hm]
  · rw [TauCeti.Probability.variance_id_logNormalMeasure, hv_coe]
    have hsum : 2 * μ + Real.log (1 + s / m ^ 2) = 2 * Real.log m := by
      dsimp [μ]; ring
    rw [hsum, Real.exp_log hpos]
    have hexp2 : Real.exp (2 * Real.log m) = m ^ 2 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hm, Real.rpow_two]
    rw [hexp2]
    have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
    field_simp [hm2]
    ring

/-! ### Section 4: Isotropic Gaussian Euclidean ball lower bound -/

/-- Exact finite-sample lower bound for the probability of a Euclidean closed ball
`Metric.closedBall x₀ τ` under an isotropic `n`-dimensional centered Gaussian law with
coordinate variance `σ ^ 2`. -/
theorem measureReal_closedBall_isotropicGaussian_ge {n : ℕ} {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 ≤ τ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)) * τ ^ n *
        (Real.sqrt (2 * Real.pi) * σ) ^ (-(n : ℤ)) *
        Real.exp (-((‖x₀‖ + τ) ^ 2) / (2 * σ ^ 2)) ≤
      ((Measure.pi (fun _ : Fin n ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2)))).map
        (WithLp.toLp 2)).real (Metric.closedBall x₀ τ) := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hsq : σ ^ 2 = 0 := by rw [← hv_coe, h0]; simp
    exact (pow_pos hσ 2).ne' hsq
  set μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)
  have htoLp_meas : Measurable (@WithLp.toLp 2 (Fin n → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have hball_meas : MeasurableSet (Metric.closedBall x₀ τ) :=
    Metric.isClosed_closedBall.measurableSet
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hmap_prob : IsProbabilityMeasure (μ.map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff htoLp_meas.aemeasurable).mpr hμ_prob
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hball_univ : Metric.closedBall x₀ τ = Set.univ := by
      ext y
      simp only [Metric.mem_closedBall, Set.mem_univ, iff_true]
      rw [Subsingleton.elim y x₀, dist_self]
      exact hτ
    rw [hball_univ, Measure.real, measure_univ, ENNReal.toReal_one]
    simp only [Nat.cast_zero, zero_div, zero_add, Real.rpow_zero, Real.Gamma_one, div_one, pow_zero,
      neg_zero, zpow_zero, mul_one, one_mul]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hμ_dens : μ = (volume : Measure (Fin n → ℝ)).withDensity
      (fun y : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDF 0 v (y i)) := by
    have hcoord : (fun _ : Fin n ↦ gaussianReal 0 v) =
        fun _ : Fin n ↦ (volume : Measure ℝ).withDensity (gaussianPDF 0 v) := by
      funext _
      exact gaussianReal_of_var_ne_zero 0 hv_ne
    have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) := by
      rw [← gaussianReal_of_var_ne_zero 0 hv_ne]
      infer_instance
    dsimp only [μ]
    rw [hcoord, TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun _ ↦ measurable_gaussianPDF 0 v)]
    rfl
  set c : ℝ := (Real.sqrt (2 * Real.pi) * σ) ^ (-(n : ℤ)) *
    Real.exp (-((‖x₀‖ + τ) ^ 2) / (2 * σ ^ 2))
  have hc_nn : 0 ≤ c := by
    dsimp [c]
    have hbase : 0 ≤ Real.sqrt (2 * Real.pi) * σ := by positivity
    exact mul_nonneg (zpow_nonneg hbase _) (Real.exp_nonneg _)
  have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hpt : ∀ y ∈ (WithLp.toLp 2) ⁻¹' Metric.closedBall x₀ τ,
      ENNReal.ofReal c ≤ ∏ i : Fin n, gaussianPDF 0 v (y i) := by
    intro y hy
    have hprod_ofReal : ∏ i : Fin n, gaussianPDF 0 v (y i) =
        ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 v (y i)) := by
      simp only [gaussianPDF]
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 v (y i))]
    rw [hprod_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdens_eq : ∏ i : Fin n, gaussianPDFReal 0 v (y i) =
        (Real.sqrt (2 * Real.pi) * σ) ^ (-(n : ℤ)) *
          Real.exp (-‖WithLp.toLp 2 y‖ ^ 2 / (2 * σ ^ 2)) := by
      simp only [gaussianPDFReal, sub_zero, hv_coe, hsqrt]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      have hinv : ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ n =
          (Real.sqrt (2 * Real.pi) * σ) ^ (-(n : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [hinv]
      congr 2
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [hdens_eq]
    have hdist : dist (WithLp.toLp 2 y) x₀ ≤ τ := Metric.mem_closedBall.mp hy
    have hnorm_le : ‖WithLp.toLp 2 y‖ ≤ ‖x₀‖ + τ := by
      calc ‖WithLp.toLp 2 y‖
          = ‖(WithLp.toLp 2 y - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖WithLp.toLp 2 y - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ = dist (WithLp.toLp 2 y) x₀ + ‖x₀‖ := by rw [dist_eq_norm]
        _ ≤ τ + ‖x₀‖ := by linarith
        _ = ‖x₀‖ + τ := add_comm _ _
    have hsq_le : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (‖x₀‖ + τ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hbase : 0 ≤ (Real.sqrt (2 * Real.pi) * σ) ^ (-(n : ℤ)) :=
      zpow_nonneg (by positivity) _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hbase
    have h2σ : 0 < 2 * σ ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (neg_le_neg hsq_le) h2σ.le
  have hmeas_enn : ENNReal.ofReal c * volume (Metric.closedBall x₀ τ) ≤
      (μ.map (WithLp.toLp 2)) (Metric.closedBall x₀ τ) := by
    rw [Measure.map_apply htoLp_meas hball_meas, hμ_dens,
      withDensity_apply _ (htoLp_meas hball_meas)]
    calc ENNReal.ofReal c * volume (Metric.closedBall x₀ τ)
        = ENNReal.ofReal c * volume ((WithLp.toLp 2) ⁻¹' Metric.closedBall x₀ τ) := by
          rw [(PiLp.volume_preserving_toLp (ι := Fin n)).measure_preimage
            hball_meas.nullMeasurableSet]
      _ = ∫⁻ _ in (WithLp.toLp 2) ⁻¹' Metric.closedBall x₀ τ, ENNReal.ofReal c ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in (WithLp.toLp 2) ⁻¹' Metric.closedBall x₀ τ,
            ∏ i : Fin n, gaussianPDF 0 v (y i) ∂volume :=
          setLIntegral_mono' (htoLp_meas hball_meas) hpt
  have hvol : volume (Metric.closedBall x₀ τ) =
      ENNReal.ofReal (τ ^ n * (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
    have hsqrt_pi : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1
      ring
    rw [hsqrt_pi, ← ENNReal.ofReal_pow hτ, ← ENNReal.ofReal_mul (pow_nonneg hτ n)]
  rw [hvol, ← ENNReal.ofReal_mul hc_nn] at hmeas_enn
  have hreal := ENNReal.toReal_mono (measure_ne_top (μ.map (WithLp.toLp 2)) _) hmeas_enn
  have hgam_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hvol_nn : 0 ≤ τ ^ n * (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)) :=
    mul_nonneg (pow_nonneg hτ n)
      (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) hgam_pos.le)
  rw [ENNReal.toReal_ofReal (mul_nonneg hc_nn hvol_nn)] at hreal
  simpa only [Measure.real, c, mul_assoc, mul_left_comm, mul_comm] using hreal

/-! ### Section 5: Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for the Dirichlet--Laplace prior on `Fin 2` with `a = 1 / 2`:
`dirichletLaplaceMeasure (Fin 2) (1 / 2)` is a probability measure equal to its Gaussian
scale-mixture representation. -/
theorem dirichletLaplace_fin_two_witness :
    IsProbabilityMeasure (dirichletLaplaceMeasure (Fin 2) (1 / 2)) ∧
      dirichletLaplaceMeasure (Fin 2) (1 / 2) =
        dirichletLaplaceGaussianMixture (Fin 2) (1 / 2) :=
  ⟨isProbabilityMeasure_dirichletLaplaceMeasure (by norm_num),
    dirichletLaplaceMeasure_eq_gaussianMixture (by norm_num)⟩

/-- Non-vacuity witness for the canonical log-normal variance prior with unit mean and variance
`7`, achieved at `μ = -log 8 / 2` and `v = toNNReal (log 8)`. -/
theorem logNormalMeasure_unit_mean_var_seven :
    let μ : ℝ := -Real.log 8 / 2
    let v : ℝ≥0 := Real.toNNReal (Real.log 8)
    IsProbabilityMeasure (TauCeti.Probability.logNormalMeasure μ v) ∧
      (∀ᵐ x ∂TauCeti.Probability.logNormalMeasure μ v, 0 < x) ∧
      (∫ x, x ∂TauCeti.Probability.logNormalMeasure μ v = 1) ∧
      variance id (TauCeti.Probability.logNormalMeasure μ v) = 7 := by
  have h := logNormalMeasure_integral_id_and_variance_eq (m := 1) (s := 7) zero_lt_one (by norm_num)
  have h8 : (1 : ℝ) + 7 / 1 ^ 2 = 8 := by norm_num
  have hμ : Real.log 1 - Real.log 8 / 2 = -Real.log 8 / 2 := by
    rw [Real.log_one]; ring
  simp only [h8, hμ] at h
  exact ⟨inferInstance, TauCeti.Probability.ae_pos_logNormalMeasure _ _, h.1, h.2⟩

end

end ProbabilityTheory
