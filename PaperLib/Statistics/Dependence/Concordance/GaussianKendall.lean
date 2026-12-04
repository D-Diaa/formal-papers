module

public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Bivariate Normal Law, Plackett–Slepian Identity, Greiner's Formula, and Gaussian Kendall Tau

This module develops the bivariate standard normal distribution, Plackett's differential identity
and strict correlation monotonicity, Sheppard's quadrant probability formula, Greiner's arcsine
formula for Kendall's tau on bivariate normal and Gaussian-copula laws, and the almost-sure
consistency of the disjoint-pair rank Kendall sine estimator under complete-case and MCAR masking.

## Main declarations

* `ProbabilityTheory.bivariateStdNormalMeasure`, `ProbabilityTheory.bivariateStdNormalMeasure_fst`,
  `ProbabilityTheory.bivariateStdNormalMeasure_snd`, `ProbabilityTheory.latentGaussianMeasure`,
  `ProbabilityTheory.map_ofLp_pair_multivariateGaussian_two`,
  `ProbabilityTheory.map_pair_multivariateGaussian_corr`,
  `ProbabilityTheory.map_pair_latentGaussianMeasure`: bivariate normal law and Gaussian bridges.
* `ProbabilityTheory.bivariateStdNormalCDF`, `ProbabilityTheory.bivariateStdNormalDensity`,
  `ProbabilityTheory.bivariateStdNormalCDF_eq_integral`,
  `ProbabilityTheory.hasDerivAt_bivariateStdNormalCDF`,
  `ProbabilityTheory.continuous_bivariateStdNormalCDF`,
  `ProbabilityTheory.strictMonoOn_bivariateStdNormalCDF`: Plackett–Slepian derivative formula,
  continuity, and strict correlation monotonicity.
* `ProbabilityTheory.bivariateStdNormalCDF_zero_zero`,
  `ProbabilityTheory.measureReal_Ioi_Ioi_bivariateStdNormalMeasure`,
  `ProbabilityTheory.kendallTau_bivariateStdNormalMeasure`,
  `ProbabilityTheory.kendallTau_map_pit_bivariateStdNormal`,
  `ProbabilityTheory.kendallTau_eq_of_sklarCopula_eq_bivariateStdNormal`: Sheppard's quadrant
  formula, Greiner's identity `τ = (2 / π) arcsin ρ`, and Gaussian-copula determination.
* `ProbabilityTheory.kendallPairEstimator`, `ProbabilityTheory.kendallPairSinEstimator`,
  `ProbabilityTheory.tendsto_kendallPairEstimator_ae`,
  `ProbabilityTheory.tendsto_kendallPairSinEstimator_ae`,
  `ProbabilityTheory.tendsto_kendallPairSinEstimator_ae_complete`,
  `ProbabilityTheory.exists_gaussianKendall_witness`: disjoint-pair rank Kendall sine strong laws
  and a non-degenerate `ρ = 1 / 2` witness.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Canonical Bivariate Standard Normal Law and Gaussian Bridges -/

private lemma measurable_bivariateStdNormalMap (ρ : ℝ) :
    Measurable fun w : ℝ × ℝ ↦ (w.1, ρ * w.1 + √(1 - ρ ^ 2) * w.2) := by
  fun_prop

/-- Canonical **bivariate standard normal law** with correlation parameter `ρ`, realized as the
pushforward of independent standard normal laws along `(w₁, w₂) ↦ (w₁, ρ w₁ + √(1 - ρ²) w₂)`. -/
def bivariateStdNormalMeasure (ρ : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    fun w : ℝ × ℝ ↦ (w.1, ρ * w.1 + √(1 - ρ ^ 2) * w.2)

/-- Definitional unfolding of `ProbabilityTheory.bivariateStdNormalMeasure`. -/
theorem bivariateStdNormalMeasure_def (ρ : ℝ) :
    bivariateStdNormalMeasure ρ =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        fun w : ℝ × ℝ ↦ (w.1, ρ * w.1 + √(1 - ρ ^ 2) * w.2) := (rfl)

/-- Every `bivariateStdNormalMeasure ρ` is a probability measure. -/
instance instIsProbabilityMeasureBivariateStdNormalMeasure (ρ : ℝ) :
    IsProbabilityMeasure (bivariateStdNormalMeasure ρ) := by
  rw [bivariateStdNormalMeasure_def]
  infer_instance

/-- The first marginal of `bivariateStdNormalMeasure ρ` is `gaussianReal 0 1`. -/
theorem bivariateStdNormalMeasure_fst (ρ : ℝ) :
    (bivariateStdNormalMeasure ρ).fst = gaussianReal 0 1 := by
  rw [bivariateStdNormalMeasure_def, Measure.fst,
    Measure.map_map measurable_fst (measurable_bivariateStdNormalMap ρ)]
  change (((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst) = gaussianReal 0 1
  simp

private lemma linear_comb_sq_eq_one {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ρ ^ 2 + (√(1 - ρ ^ 2)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]
  ring

/-- For `ρ ∈ [-1, 1]`, the second marginal of `bivariateStdNormalMeasure ρ` is
`gaussianReal 0 1`. -/
theorem bivariateStdNormalMeasure_snd {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdNormalMeasure ρ).snd = gaussianReal 0 1 := by
  rw [bivariateStdNormalMeasure_def, Measure.snd,
    Measure.map_map measurable_snd (measurable_bivariateStdNormalMap ρ)]
  exact TauCeti.Probability.gaussianReal_map_linear_combination ρ √(1 - ρ ^ 2)
    (linear_comb_sq_eq_one hρ)

/-- The first marginal of `bivariateStdNormalMeasure ρ` is atomless. -/
theorem nullSingletonClass_fst_bivariateStdNormalMeasure (ρ : ℝ) :
    NullSingletonClass (bivariateStdNormalMeasure ρ).fst := by
  rw [bivariateStdNormalMeasure_fst]
  exact nullSingletonClass_gaussianReal one_ne_zero

/-- For `ρ ∈ [-1, 1]`, the second marginal of `bivariateStdNormalMeasure ρ` is atomless. -/
theorem nullSingletonClass_snd_bivariateStdNormalMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass (bivariateStdNormalMeasure ρ).snd := by
  rw [bivariateStdNormalMeasure_snd hρ]
  exact nullSingletonClass_gaussianReal one_ne_zero

/-- Every `bivariateStdNormalMeasure ρ` is atomless on `ℝ × ℝ`. -/
instance instNullSingletonClassBivariateStdNormalMeasure (ρ : ℝ) :
    NullSingletonClass (bivariateStdNormalMeasure ρ) where
  measure_singleton x := by
    have hle : bivariateStdNormalMeasure ρ {x} ≤ (bivariateStdNormalMeasure ρ).fst {x.1} := by
      rw [Measure.fst_apply (measurableSet_singleton x.1)]
      exact measure_mono fun y hy ↦ by
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact Set.mem_singleton _
    have hzero : (bivariateStdNormalMeasure ρ).fst {x.1} = 0 := by
      rw [bivariateStdNormalMeasure_fst]
      exact (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton x.1
    exact le_antisymm (hle.trans_eq hzero) bot_le

/-- At `ρ = 0`, `bivariateStdNormalMeasure 0` is the independent standard normal product law. -/
@[simp] theorem bivariateStdNormalMeasure_zero :
    bivariateStdNormalMeasure 0 = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [bivariateStdNormalMeasure_def]
  simp

/-- At `ρ = 1`, `bivariateStdNormalMeasure 1` concentrates on the diagonal `w ↦ (w, w)`. -/
theorem bivariateStdNormalMeasure_one :
    bivariateStdNormalMeasure 1 = (gaussianReal 0 1).map fun w : ℝ ↦ (w, w) := by
  rw [bivariateStdNormalMeasure_def]
  have hfun : (fun w : ℝ × ℝ ↦ (w.1, (1 : ℝ) * w.1 + √(1 - (1 : ℝ) ^ 2) * w.2)) =
      (fun w : ℝ ↦ (w, w)) ∘ Prod.fst := by
    ext w <;> simp
  rw [hfun, ← Measure.map_map (by fun_prop) measurable_fst]
  simp

/-- At `ρ = -1`, `bivariateStdNormalMeasure (-1)` concentrates on `w ↦ (w, -w)`. -/
theorem bivariateStdNormalMeasure_neg_one :
    bivariateStdNormalMeasure (-1) = (gaussianReal 0 1).map fun w : ℝ ↦ (w, -w) := by
  rw [bivariateStdNormalMeasure_def]
  have hfun : (fun w : ℝ × ℝ ↦ (w.1, (-1 : ℝ) * w.1 + √(1 - (-1 : ℝ) ^ 2) * w.2)) =
      (fun w : ℝ ↦ (w, -w)) ∘ Prod.fst := by
    ext w <;> simp
  rw [hfun, ← Measure.map_map (by fun_prop) measurable_fst]
  simp

private lemma gaussianReal_prod_map_neg :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun w : ℝ × ℝ ↦ (-w.1, -w.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map Neg.neg Neg.neg) = _
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg, gaussianReal_map_neg, neg_zero]

private lemma gaussianReal_prod_map_snd_neg :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun w : ℝ × ℝ ↦ (w.1, -w.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map id Neg.neg) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
    gaussianReal_map_neg, neg_zero]

/-- Central sign-flip invariance `(-Z₁, -Z₂) =ᵈ (Z₁, Z₂)` of `bivariateStdNormalMeasure ρ`. -/
theorem bivariateStdNormalMeasure_map_neg (ρ : ℝ) :
    (bivariateStdNormalMeasure ρ).map (fun z : ℝ × ℝ ↦ (-z.1, -z.2)) =
      bivariateStdNormalMeasure ρ := by
  rw [bivariateStdNormalMeasure_def,
    Measure.map_map (by fun_prop) (measurable_bivariateStdNormalMap ρ)]
  have hcomp : (fun z : ℝ × ℝ ↦ (-z.1, -z.2)) ∘
      (fun w : ℝ × ℝ ↦ (w.1, ρ * w.1 + √(1 - ρ ^ 2) * w.2)) =
      (fun w : ℝ × ℝ ↦ (w.1, ρ * w.1 + √(1 - ρ ^ 2) * w.2)) ∘
        (fun w : ℝ × ℝ ↦ (-w.1, -w.2)) := by
    ext w <;> simp; ring
  rw [hcomp, ← Measure.map_map (measurable_bivariateStdNormalMap ρ) (by fun_prop),
    gaussianReal_prod_map_neg]

/-- Negating the second coordinate negates the correlation parameter `ρ`. -/
theorem bivariateStdNormalMeasure_map_neg_snd (ρ : ℝ) :
    (bivariateStdNormalMeasure ρ).map (fun z : ℝ × ℝ ↦ (z.1, -z.2)) =
      bivariateStdNormalMeasure (-ρ) := by
  rw [bivariateStdNormalMeasure_def,
    Measure.map_map (by fun_prop) (measurable_bivariateStdNormalMap ρ)]
  have hcomp : (fun z : ℝ × ℝ ↦ (z.1, -z.2)) ∘
      (fun w : ℝ × ℝ ↦ (w.1, ρ * w.1 + √(1 - ρ ^ 2) * w.2)) =
      (fun w : ℝ × ℝ ↦ (w.1, (-ρ) * w.1 + √(1 - (-ρ) ^ 2) * w.2)) ∘
        (fun w : ℝ × ℝ ↦ (w.1, -w.2)) := by
    ext w
    · rfl
    · simp only [Function.comp_apply, neg_sq]
      ring
  rw [hcomp, ← Measure.map_map (measurable_bivariateStdNormalMap (-ρ)) (by fun_prop),
    gaussianReal_prod_map_snd_neg, bivariateStdNormalMeasure_def]

/-- The `2 × 2` correlation matrix `[[1, ρ], [ρ, 1]]` is positive semidefinite for `ρ ∈ [-1, 1]`. -/
theorem posSemidef_fin2_corrMatrix {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ ((Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else ρ) *ᵥ x) =
        (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * (x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    positivity

/-- Pushing `multivariateGaussian 0 [[1, ρ], [ρ, 1]]` onto `ℝ × ℝ` recovers
`bivariateStdNormalMeasure ρ` for every `ρ ∈ [-1, 1]`. -/
theorem map_ofLp_pair_multivariateGaussian_two {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else ρ)).map
        (fun x ↦ (x 0, x 1)) = bivariateStdNormalMeasure ρ := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else ρ
  let L : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then ρ else √(1 - ρ ^ 2))
  have hcov : L * 1 * L.transpose = S := by
    ext i j
    have hsq : √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 - ρ ^ 2 :=
      Real.mul_self_sqrt (by nlinarith [hρ.1, hρ.2])
    fin_cases i <;> fin_cases j <;> simp [L, S, Matrix.mul_apply, Fin.sum_univ_two, hsq]
    ring
  have haff : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun x ↦ L.toEuclideanLin x) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one L 0
    simp only [map_zero, add_zero, hcov] at h
    exact h.symm
  have hpi : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map
      (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    (MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq
  rw [show (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else ρ) = S from rfl, haff,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
  simp only [PiLp.zero_apply]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin x)) ∘
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) =
      (fun w : ℝ × ℝ ↦ (w.1, ρ * w.1 + √(1 - ρ ^ 2) * w.2)) ∘
        (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) := by
    ext w <;> simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, MeasurableEquiv.piFinTwo]
  rw [hcomp, ← Measure.map_map (measurable_bivariateStdNormalMap ρ)
    (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).measurable, hpi, bivariateStdNormalMeasure_def]

/-- Canonical latent centered Gaussian law on `ι → ℝ` with covariance matrix `C`. -/
def latentGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) :
    Measure (ι → ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ ι) C).map WithLp.ofLp

/-- Definitional unfolding of `ProbabilityTheory.latentGaussianMeasure`. -/
theorem latentGaussianMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) :
    latentGaussianMeasure C = (multivariateGaussian (0 : EuclideanSpace ℝ ι) C).map WithLp.ofLp :=
  (rfl)

/-- Every `latentGaussianMeasure C` is a probability measure. -/
instance instIsProbabilityMeasureLatentGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) : IsProbabilityMeasure (latentGaussianMeasure C) := by
  rw [latentGaussianMeasure_def]
  infer_instance

private lemma corr_entry_mem_Icc_of_posSemidef {ι : Type*}
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {j k : ι} (hj : C j j = 1) (hk : C k k = 1) :
    C j k ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsym : C k j = C j k := (hC.isHermitian.apply k j).symm
  have hsub := hC.submatrix (fun r : Fin 2 ↦ if r = 0 then j else k)
  have h1 := hsub.dotProduct_mulVec_nonneg (fun _ : Fin 2 ↦ (1 : ℝ))
  have h2 := hsub.dotProduct_mulVec_nonneg (fun r : Fin 2 ↦ if r = 0 then (1 : ℝ) else -1)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, hj, hk, hsym] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Any pair of unit-variance coordinates `(x j, x k)` of `multivariateGaussian 0 C` follows
`bivariateStdNormalMeasure (C j k)`. -/
theorem map_pair_multivariateGaussian_corr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {j k : ι} (hj : C j j = 1) (hk : C k k = 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) C).map (fun x ↦ (x j, x k)) =
      bivariateStdNormalMeasure (C j k) := by
  let f : Fin 2 → ι := fun r ↦ if r = 0 then j else k
  have hsub : C.submatrix f f = Matrix.of fun a b : Fin 2 ↦ if a = b then (1 : ℝ) else C j k := by
    have hsym : C k j = C j k := (hC.isHermitian.apply k j).symm
    ext a b
    fin_cases a <;> fin_cases b <;> simp [f, hj, hk, hsym]
  have hcomp : (fun x : EuclideanSpace ℝ ι ↦ (x j, x k)) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0, y 1)) ∘
        (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun r : Fin 2 ↦ x (f r)) := by
    ext x <;> simp [f]
  have hm1 : Measurable (fun x : EuclideanSpace ℝ ι ↦
      WithLp.toLp 2 fun r : Fin 2 ↦ x (f r)) := by fun_prop
  rw [hcomp, ← Measure.map_map (by fun_prop) hm1,
    TauCeti.Probability.map_comp_multivariateGaussian 0 hC f, hsub]
  simp only [PiLp.zero_apply]
  exact map_ofLp_pair_multivariateGaussian_two (corr_entry_mem_Icc_of_posSemidef hC hj hk)

/-- Any pair of unit-variance coordinates `(z j, z k)` of `latentGaussianMeasure C` follows
`bivariateStdNormalMeasure (C j k)`. -/
theorem map_pair_latentGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {j k : ι} (hj : C j j = 1) (hk : C k k = 1) :
    (latentGaussianMeasure C).map (fun z ↦ (z j, z k)) = bivariateStdNormalMeasure (C j k) := by
  rw [latentGaussianMeasure_def,
    Measure.map_map (by fun_prop) (WithLp.measurable_ofLp 2 (ι → ℝ))]
  exact map_pair_multivariateGaussian_corr hC hj hk

/-- Pushing `(z j, z k)` under `latentGaussianMeasure C` through coordinatewise probability
integral transforms `μ₁.quantile ∘ Φ` and `μ₂.quantile ∘ Φ` yields the same law as pushing
`bivariateStdNormalMeasure (C j k)` through `Prod.map`. -/
theorem map_pair_quantile_cdf_latentGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {j k : ι} (hj : C j j = 1) (hk : C k k = 1)
    (μ₁ μ₂ : Measure ℝ) :
    (latentGaussianMeasure C).map
        (fun z ↦ (μ₁.quantile (cdf (gaussianReal 0 1) (z j)),
          μ₂.quantile (cdf (gaussianReal 0 1) (z k)))) =
      (bivariateStdNormalMeasure (C j k)).map
        (Prod.map (μ₁.quantile ∘ cdf (gaussianReal 0 1))
          (μ₂.quantile ∘ cdf (gaussianReal 0 1))) := by
  let T := Prod.map (μ₁.quantile ∘ cdf (gaussianReal 0 1)) (μ₂.quantile ∘ cdf (gaussianReal 0 1))
  have hT : Measurable T :=
    ((Measure.measurable_quantile μ₁).comp (monotone_cdf _).measurable).prodMap
      ((Measure.measurable_quantile μ₂).comp (monotone_cdf _).measurable)
  have hcomp : (fun z : ι → ℝ ↦ (μ₁.quantile (cdf (gaussianReal 0 1) (z j)),
      μ₂.quantile (cdf (gaussianReal 0 1) (z k)))) = T ∘ (fun z : ι → ℝ ↦ (z j, z k)) := rfl
  rw [hcomp, ← Measure.map_map hT (by fun_prop), map_pair_latentGaussianMeasure hC hj hk]

/-! ### 2. Plackett–Slepian Derivative Identity and Strict Correlation Monotonicity -/

/-- Bivariate standard normal cumulative distribution function
`Φ₂(a, b; ρ) = P(Z₁ ≤ a, Z₂ ≤ b)`. -/
def bivariateStdNormalCDF (a b ρ : ℝ) : ℝ :=
  (bivariateStdNormalMeasure ρ).real (Set.Iic a ×ˢ Set.Iic b)

/-- Definitional unfolding of `ProbabilityTheory.bivariateStdNormalCDF`. -/
theorem bivariateStdNormalCDF_def (a b ρ : ℝ) :
    bivariateStdNormalCDF a b ρ = (bivariateStdNormalMeasure ρ).real (Set.Iic a ×ˢ Set.Iic b) :=
  (rfl)

/-- `bivariateStdNormalCDF a b ρ` coincides with `jointCdf (bivariateStdNormalMeasure ρ) a b`. -/
theorem bivariateStdNormalCDF_eq_jointCdf (a b ρ : ℝ) :
    bivariateStdNormalCDF a b ρ = jointCdf (bivariateStdNormalMeasure ρ) a b := by
  rw [bivariateStdNormalCDF_def, jointCdf_def]

/-- At `ρ = 0`, `bivariateStdNormalCDF a b 0` factors as the product of marginal Gaussian CDFs. -/
@[simp] theorem bivariateStdNormalCDF_zero (a b : ℝ) :
    bivariateStdNormalCDF a b 0 = cdf (gaussianReal 0 1) a * cdf (gaussianReal 0 1) b := by
  rw [bivariateStdNormalCDF_eq_jointCdf, bivariateStdNormalMeasure_zero, jointCdf_prod]

/-- At the origin `(0, 0)` with correlation `0`, `bivariateStdNormalCDF 0 0 0 = 1 / 4`. -/
theorem bivariateStdNormalCDF_zero_zero_zero :
    bivariateStdNormalCDF 0 0 0 = 1 / 4 := by
  rw [bivariateStdNormalCDF_zero, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- **Integral representation of the bivariate normal CDF** for `ρ ∈ (-1, 1)`. -/
theorem bivariateStdNormalCDF_eq_integral (a b : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    bivariateStdNormalCDF a b ρ =
      ∫ w in Set.Iic a,
        gaussianPDFReal 0 1 w * cdf (gaussianReal 0 1) ((b - ρ * w) / √(1 - ρ ^ 2)) := by
  have hs_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  let S : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ≤ a ∧ w.2 ≤ (b - ρ * w.1) / √(1 - ρ ^ 2)}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd
        ((measurable_const.sub (measurable_const.mul measurable_fst)).div measurable_const))
  have hpre : (fun w : ℝ × ℝ ↦ (w.1, ρ * w.1 + √(1 - ρ ^ 2) * w.2)) ⁻¹'
      (Set.Iic a ×ˢ Set.Iic b) = S := by
    ext w
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_ofPred_eq, S]
    refine and_congr_right fun _ ↦ ?_
    rw [le_div_iff₀ hs_pos]
    constructor <;> intro h <;> linarith
  have hmeas_real :
      bivariateStdNormalCDF a b ρ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).real S := by
    rw [bivariateStdNormalCDF_def, bivariateStdNormalMeasure_def,
      map_measureReal_apply (measurable_bivariateStdNormalMap ρ)
        (measurableSet_Iic.prod measurableSet_Iic),
      hpre]
  have hint_ind : Integrable (S.indicator (1 : ℝ × ℝ → ℝ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  rw [hmeas_real, ← integral_indicator_one hS_meas, integral_prod _ hint_ind]
  have hinner (w₁ : ℝ) : (∫ w₂ : ℝ, S.indicator 1 (w₁, w₂) ∂gaussianReal 0 1) =
      (Set.Iic a).indicator (fun w ↦ cdf (gaussianReal 0 1) ((b - ρ * w) / √(1 - ρ ^ 2))) w₁ := by
    by_cases hw : w₁ ≤ a
    · have hslice : (fun w₂ : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (w₁, w₂)) =
          (Set.Iic ((b - ρ * w₁) / √(1 - ρ ^ 2))).indicator 1 := by
        ext w₂
        by_cases hw2 : w₂ ≤ (b - ρ * w₁) / √(1 - ρ ^ 2) <;> simp [S, hw, hw2]
      rw [hslice, integral_indicator_one measurableSet_Iic,
        Set.indicator_of_mem (Set.mem_Iic.mpr hw), ← cdf_eq_real]
    · have hzero : (fun w₂ : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (w₁, w₂)) = fun _ ↦ 0 := by
        ext w₂
        simp [S, hw]
      rw [hzero, integral_zero, Set.indicator_of_notMem (mt Set.mem_Iic.mp hw)]
  simp_rw [hinner, integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  have hmul : (fun w₁ : ℝ ↦ gaussianPDFReal 0 1 w₁ * (Set.Iic a).indicator
      (fun w ↦ cdf (gaussianReal 0 1) ((b - ρ * w) / √(1 - ρ ^ 2))) w₁) =
      (Set.Iic a).indicator (fun w ↦
        gaussianPDFReal 0 1 w * cdf (gaussianReal 0 1) ((b - ρ * w) / √(1 - ρ ^ 2))) := by
    ext w
    by_cases hw : w ∈ Set.Iic a <;> simp [hw]
  rw [hmul, integral_indicator measurableSet_Iic]

/-- Bivariate standard normal density function `φ₂(a, b; ρ)`. -/
def bivariateStdNormalDensity (a b ρ : ℝ) : ℝ :=
  (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
    Real.exp (-((a ^ 2 - 2 * ρ * a * b + b ^ 2) / (2 * (1 - ρ ^ 2))))

/-- Definitional unfolding of `ProbabilityTheory.bivariateStdNormalDensity`. -/
theorem bivariateStdNormalDensity_def (a b ρ : ℝ) :
    bivariateStdNormalDensity a b ρ =
      (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-((a ^ 2 - 2 * ρ * a * b + b ^ 2) / (2 * (1 - ρ ^ 2)))) := (rfl)

/-- Positivity of `bivariateStdNormalDensity a b ρ` for `ρ ∈ (-1, 1)`. -/
theorem bivariateStdNormalDensity_pos (a b : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < bivariateStdNormalDensity a b ρ := by
  rw [bivariateStdNormalDensity_def]
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  positivity

private lemma integrable_abs_mul_gaussianPDFReal :
    Integrable (fun w : ℝ ↦ |w| * gaussianPDFReal 0 1 w) volume := by
  have hint : Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using ((memLp_id_gaussianReal 1).integrable le_rfl).norm
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (.of_forall fun _ ↦ gaussianPDF_lt_top)] at hint
  simpa [toReal_gaussianPDF] using hint

private lemma hasDerivAt_bivariate_arg (b w : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x ↦ (b - x * w) / √(1 - x ^ 2))
      ((r * b - w) / ((1 - r ^ 2) * √(1 - r ^ 2))) r := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
  have hnum : HasDerivAt (fun x ↦ b - x * w) (-w) r := by
    simpa using (((hasDerivAt_id r).mul_const w).const_sub b)
  have hden_in : HasDerivAt (fun x ↦ 1 - x ^ 2) (-2 * r) r := by
    convert ((hasDerivAt_id r).pow 2).const_sub (1 : ℝ) using 1
    · ext x; simp
    · simp
  have hden : HasDerivAt (fun x ↦ √(1 - x ^ 2)) ((-2 * r) / (2 * √(1 - r ^ 2))) r :=
    HasDerivAt.sqrt hden_in h1r.ne'
  convert hnum.div hden hs.ne' using 1
  field_simp [hs.ne', h1r.ne']
  rw [Real.sq_sqrt h1r.le]
  ring

private lemma plakett_slepian_integrand_eq (b w : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    gaussianPDFReal 0 1 w *
        gaussianPDFReal 0 1 ((b - ρ * w) / √(1 - ρ ^ 2)) *
          ((ρ * b - w) / ((1 - ρ ^ 2) * √(1 - ρ ^ 2))) =
      ((ρ * b - w) / (1 - ρ ^ 2)) * bivariateStdNormalDensity w b ρ := by
  have h1r : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [gaussianPDFReal_def, bivariateStdNormalDensity_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have hpi : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hexp : Real.exp (-(w ^ 2) / 2) *
      Real.exp (-((b - ρ * w) / √(1 - ρ ^ 2)) ^ 2 / 2) =
      Real.exp (-((w ^ 2 - 2 * ρ * w * b + b ^ 2) / (2 * (1 - ρ ^ 2)))) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, Real.sq_sqrt h1r.le]
    field_simp [h1r.ne']
    ring
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2) / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-((b - ρ * w) / √(1 - ρ ^ 2)) ^ 2 / 2)) *
          ((ρ * b - w) / ((1 - ρ ^ 2) * √(1 - ρ ^ 2)))
        = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
            (Real.exp (-(w ^ 2) / 2) * Real.exp (-((b - ρ * w) / √(1 - ρ ^ 2)) ^ 2 / 2)) *
              ((ρ * b - w) / ((1 - ρ ^ 2) * √(1 - ρ ^ 2))) := by ring
    _ = ((2 * Real.pi)⁻¹ *
          Real.exp (-((w ^ 2 - 2 * ρ * w * b + b ^ 2) / (2 * (1 - ρ ^ 2))))) *
          ((ρ * b - w) / ((1 - ρ ^ 2) * √(1 - ρ ^ 2))) := by rw [hpi, hexp]
    _ = ((ρ * b - w) / (1 - ρ ^ 2)) *
          (((2 * Real.pi) * √(1 - ρ ^ 2))⁻¹ *
            Real.exp (-((w ^ 2 - 2 * ρ * w * b + b ^ 2) / (2 * (1 - ρ ^ 2))))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring

private lemma hasDerivAt_bivariateStdNormalDensity_fst (b ρ w : ℝ)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x ↦ bivariateStdNormalDensity x b ρ)
      (((ρ * b - w) / (1 - ρ ^ 2)) * bivariateStdNormalDensity w b ρ) w := by
  have h1r : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hquad : HasDerivAt (fun x ↦ -((x ^ 2 - 2 * ρ * x * b + b ^ 2) / (2 * (1 - ρ ^ 2))))
      ((ρ * b - w) / (1 - ρ ^ 2)) w := by
    have hpoly : HasDerivAt (fun x ↦ x ^ 2 - 2 * ρ * x * b + b ^ 2) (2 * w - 2 * ρ * b) w := by
      simpa using (((hasDerivAt_id w).pow 2).sub
        (((hasDerivAt_id w).const_mul (2 * ρ)).mul_const b)).add_const (b ^ 2)
    convert (hpoly.div_const (2 * (1 - ρ ^ 2))).neg using 1
    field_simp [h1r.ne']
    ring
  convert (hquad.exp.const_mul (2 * Real.pi * √(1 - ρ ^ 2))⁻¹) using 1
  · ext x; rw [bivariateStdNormalDensity_def]
  · rw [bivariateStdNormalDensity_def]; ring

private lemma tendsto_bivariateStdNormalDensity_atBot (b : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun w ↦ bivariateStdNormalDensity w b ρ) atBot (𝓝 0) := by
  have h1r : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsub : Tendsto (fun w : ℝ ↦ w - ρ * b) atBot atBot := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atBot_add_const_right atBot (-(ρ * b)) tendsto_id
  have hid : Tendsto (fun w : ℝ ↦ (w - ρ * b) ^ 2) atBot atTop := by
    simpa only [Function.comp_def, sq_abs] using
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_abs_atBot_atTop.comp hsub)
  have hge : ∀ w : ℝ, -((w ^ 2 - 2 * ρ * w * b + b ^ 2) / (2 * (1 - ρ ^ 2))) ≤
      -((w - ρ * b) ^ 2 / (2 * (1 - ρ ^ 2))) := fun w ↦ by
    rw [neg_le_neg_iff]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsq : w ^ 2 - 2 * ρ * w * b + b ^ 2 = (w - ρ * b) ^ 2 + (1 - ρ ^ 2) * b ^ 2 := by ring
    rw [hsq]
    linarith [mul_nonneg h1r.le (sq_nonneg b)]
  have hlim : Tendsto (fun w ↦ -((w ^ 2 - 2 * ρ * w * b + b ^ 2) / (2 * (1 - ρ ^ 2))))
      atBot atBot :=
    tendsto_atBot_mono hge (tendsto_neg_atTop_atBot.comp (hid.atTop_div_const (by positivity)))
  simpa [bivariateStdNormalDensity_def] using
    (Real.tendsto_exp_atBot.comp hlim).const_mul (2 * Real.pi * √(1 - ρ ^ 2))⁻¹

/-- **Plackett–Slepian differential identity**: for all `a, b ∈ ℝ` and `ρ ∈ (-1, 1)`,
`∂/∂ρ Φ₂(a, b; ρ) = φ₂(a, b; ρ)`. -/
theorem hasDerivAt_bivariateStdNormalCDF (a b : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (bivariateStdNormalCDF a b) (bivariateStdNormalDensity a b ρ) ρ := by
  let δ : ℝ := min (ρ + 1) (1 - ρ) / 2
  have hδ_pos : 0 < δ := by
    simp only [δ]
    linarith [lt_min (by linarith [hρ.1] : 0 < ρ + 1) (by linarith [hρ.2] : 0 < 1 - ρ)]
  have hball_sub : ∀ r ∈ Metric.ball ρ δ, r ∈ Set.Ioo (-1 : ℝ) 1 ∧
      δ ^ 2 ≤ 1 - r ^ 2 ∧ δ ≤ √(1 - r ^ 2) ∧ |r| ≤ 1 := fun r hr ↦ by
    have hdist : |r - ρ| < δ := by simpa [Real.dist_eq] using hr
    have hlo : -1 + δ < r := by
      have : δ ≤ (ρ + 1) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith [(abs_lt.mp hdist).1]
    have hhi : r < 1 - δ := by
      have : δ ≤ (1 - ρ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [(abs_lt.mp hdist).2]
    have h1r : δ ^ 2 ≤ 1 - r ^ 2 := by
      rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, sq]
      exact mul_le_mul (by linarith) (by linarith) hδ_pos.le (by linarith)
    have hsqrt : δ ≤ √(1 - r ^ 2) := by
      rw [← Real.sqrt_sq hδ_pos.le]
      exact Real.sqrt_le_sqrt h1r
    exact ⟨⟨by linarith, by linarith⟩, h1r, hsqrt, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  let μ : Measure ℝ := volume.restrict (Set.Iic a)
  let F : ℝ → ℝ → ℝ := fun r w ↦
    gaussianPDFReal 0 1 w * cdf (gaussianReal 0 1) ((b - r * w) / √(1 - r ^ 2))
  let F' : ℝ → ℝ → ℝ := fun r w ↦
    gaussianPDFReal 0 1 w * gaussianPDFReal 0 1 ((b - r * w) / √(1 - r ^ 2)) *
      ((r * b - w) / ((1 - r ^ 2) * √(1 - r ^ 2)))
  let bound : ℝ → ℝ := fun w ↦
    ((√(2 * Real.pi))⁻¹ / δ ^ 3) * (|b| * gaussianPDFReal 0 1 w + |w| * gaussianPDFReal 0 1 w)
  have hF_meas : ∀ r : ℝ, Measurable (F r) := fun r ↦
    (measurable_gaussianPDFReal 0 1).mul
      ((monotone_cdf _).measurable.comp
        ((measurable_const.sub (measurable_const.mul measurable_id)).div measurable_const))
  have hF'_meas : Measurable (F' ρ) :=
    ((measurable_gaussianPDFReal 0 1).mul
      ((measurable_gaussianPDFReal 0 1).comp
        ((measurable_const.sub (measurable_const.mul measurable_id)).div measurable_const))).mul
      (((measurable_const.sub measurable_id).div measurable_const))
  have hF_int : Integrable (F ρ) μ := by
    refine (integrable_gaussianPDFReal 0 1).integrableOn.mono' (hF_meas ρ).aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 w),
      abs_of_nonneg (cdf_nonneg _ _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 w) (cdf_le_one _ _)
  have h_bound : ∀ᵐ w ∂μ, ∀ r ∈ Metric.ball ρ δ, ‖F' r w‖ ≤ bound w := by
    refine .of_forall fun w r hr ↦ ?_
    obtain ⟨hrIoo, h1r, hsqrt, habs⟩ := hball_sub r hr
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hrIoo.1, hrIoo.2]
    have hsqrt_pos : 0 < √(1 - r ^ 2) := hδ_pos.trans_le hsqrt
    have hden_pos : 0 < δ ^ 3 := pow_pos hδ_pos 3
    have hden_le : δ ^ 3 ≤ (1 - r ^ 2) * √(1 - r ^ 2) := by
      rw [show δ ^ 3 = δ ^ 2 * δ by ring]
      exact mul_le_mul h1r hsqrt hδ_pos.le h1r_pos.le
    have hpdf_le : gaussianPDFReal 0 1 ((b - r * w) / √(1 - r ^ 2)) ≤ (√(2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by norm_num)))
    have hnum_le : |r * b - w| ≤ |b| + |w| := by
      calc |r * b - w| ≤ |r * b| + |w| := abs_sub _ _
        _ = |r| * |b| + |w| := by rw [abs_mul]
        _ ≤ 1 * |b| + |w| := by gcongr
        _ = |b| + |w| := by rw [one_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 w),
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), abs_div,
      abs_of_pos (mul_pos h1r_pos hsqrt_pos)]
    have hdiv_le : |r * b - w| / ((1 - r ^ 2) * √(1 - r ^ 2)) ≤ (|b| + |w|) / δ ^ 3 :=
      div_le_div₀ (by positivity) hnum_le hden_pos hden_le
    calc gaussianPDFReal 0 1 w * gaussianPDFReal 0 1 ((b - r * w) / √(1 - r ^ 2)) *
          (|r * b - w| / ((1 - r ^ 2) * √(1 - r ^ 2)))
        ≤ gaussianPDFReal 0 1 w * (√(2 * Real.pi))⁻¹ * ((|b| + |w|) / δ ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpdf_le (gaussianPDFReal_nonneg 0 1 w))
            hdiv_le (by positivity) (mul_nonneg (gaussianPDFReal_nonneg 0 1 w) (by positivity))
      _ = bound w := by simp only [bound]; ring
  have hbound_int : Integrable bound μ := by
    have h1 : Integrable (fun w ↦ |b| * gaussianPDFReal 0 1 w + |w| * gaussianPDFReal 0 1 w)
        volume :=
      ((integrable_gaussianPDFReal 0 1).const_mul |b|).add integrable_abs_mul_gaussianPDFReal
    exact (h1.const_mul ((√(2 * Real.pi))⁻¹ / δ ^ 3)).integrableOn
  have h_diff : ∀ᵐ w ∂μ, ∀ r ∈ Metric.ball ρ δ, HasDerivAt (F · w) (F' r w) r := by
    refine .of_forall fun w r hr ↦ ?_
    obtain ⟨hrIoo, _, _, _⟩ := hball_sub r hr
    have hcdf : HasDerivAt (fun x ↦ cdf (gaussianReal 0 1) ((b - x * w) / √(1 - x ^ 2)))
        (gaussianPDFReal 0 1 ((b - r * w) / √(1 - r ^ 2)) *
          ((r * b - w) / ((1 - r ^ 2) * √(1 - r ^ 2)))) r :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp r
        (hasDerivAt_bivariate_arg b w hrIoo)
    convert hcdf.const_mul (gaussianPDFReal 0 1 w) using 1
    simp only [F', mul_assoc]
  obtain ⟨hF'_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ρ hδ_pos) (.of_forall fun r ↦ (hF_meas r).aestronglyMeasurable)
    hF_int hF'_meas.aestronglyMeasurable h_bound hbound_int h_diff
  have hev : (fun r ↦ ∫ w in Set.Iic a, F r w) =ᶠ[𝓝 ρ] bivariateStdNormalCDF a b := by
    filter_upwards [Metric.ball_mem_nhds ρ hδ_pos] with r hr
    exact (bivariateStdNormalCDF_eq_integral a b (hball_sub r hr).1).symm
  have hderiv_cdf := hderiv_int.congr_of_eventuallyEq hev.symm
  have hpt : ∀ w, F' ρ w = ((ρ * b - w) / (1 - ρ ^ 2)) * bivariateStdNormalDensity w b ρ :=
    fun w ↦ plakett_slepian_integrand_eq b w hρ
  have hint : IntegrableOn (fun w ↦ ((ρ * b - w) / (1 - ρ ^ 2)) * bivariateStdNormalDensity w b ρ)
      (Set.Iic a) volume := by
    change Integrable _ μ
    simpa only [F', hpt] using hF'_int
  have hval : (∫ w in Set.Iic a, F' ρ w) = bivariateStdNormalDensity a b ρ := by
    simp_rw [hpt]
    rw [integral_Iic_of_hasDerivAt_of_tendsto'
      (fun w _ ↦ hasDerivAt_bivariateStdNormalDensity_fst b ρ w hρ) hint
      (tendsto_bivariateStdNormalDensity_atBot b hρ), sub_zero]
  change HasDerivAt (bivariateStdNormalCDF a b) (∫ w in Set.Iic a, F' ρ w) ρ at hderiv_cdf
  rwa [hval] at hderiv_cdf

/-- Continuity of `ρ ↦ bivariateStdNormalCDF a b ρ` on all of `ℝ` (hence on `[-1, 1]`). -/
theorem continuous_bivariateStdNormalCDF (a b : ℝ) : Continuous (bivariateStdNormalCDF a b) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  let μ₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let ind : ℝ → ℝ × ℝ → ℝ := fun r w ↦
    if w.1 ≤ a ∧ r * w.1 + √(1 - r ^ 2) * w.2 ≤ b then 1 else 0
  have hcdf_eq (r : ℝ) : bivariateStdNormalCDF a b r = ∫ w, ind r w ∂μ₀ := by
    let S : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ≤ a ∧ r * w.1 + √(1 - r ^ 2) * w.2 ≤ b}
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le ((measurable_const.mul measurable_fst).add
          (measurable_const.mul measurable_snd)) measurable_const)
    rw [bivariateStdNormalCDF_def, bivariateStdNormalMeasure_def,
      map_measureReal_apply (measurable_bivariateStdNormalMap r)
        (measurableSet_Iic.prod measurableSet_Iic)]
    change μ₀.real S = ∫ w, ind r w ∂μ₀
    rw [← integral_indicator_one hS]
    congr 1; ext w
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, S, ind]
  have hnull : ∀ᵐ w ∂μ₀, r₀ * w.1 + √(1 - r₀ ^ 2) * w.2 ≠ b := by
    let L : ℝ × ℝ → ℝ := fun w ↦ r₀ * w.1 + √(1 - r₀ ^ 2) * w.2
    have hL : Measurable L := by fun_prop
    have hv_pos : 0 < r₀ ^ 2 + (√(1 - r₀ ^ 2)) ^ 2 := by
      by_cases h : |r₀| ≤ 1
      · rw [Real.sq_sqrt (by nlinarith [abs_le.mp h])]
        linarith
      · have h1 : 1 < r₀ ^ 2 := by nlinarith [sq_abs r₀, not_le.mp h]
        positivity
    let v : ℝ≥0 := ⟨r₀ ^ 2 + (√(1 - r₀ ^ 2)) ^ 2, by positivity⟩
    have hv : v ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
    have hmap : μ₀.map L = gaussianReal 0 v := by
      have hcov : μ₀.map L = ((gaussianReal 0 1).map (fun x ↦ r₀ * x)) ∗
          ((gaussianReal 0 1).map (fun y ↦ √(1 - r₀ ^ 2) * y)) := by
        rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      rw [hcov, gaussianReal_map_const_mul, gaussianReal_map_const_mul,
        gaussianReal_conv_gaussianReal]
      congr 1
      · ring
      · apply NNReal.coe_injective
        simp [v]
        rfl
    have hzero : μ₀ (L ⁻¹' {b}) = 0 := by
      rw [← Measure.map_apply hL (measurableSet_singleton b), hmap]
      exact (nullSingletonClass_gaussianReal hv).measure_singleton b
    change μ₀ {w : ℝ × ℝ | r₀ * w.1 + √(1 - r₀ ^ 2) * w.2 = b} = 0 at hzero
    exact ae_iff.mpr (by simpa only [not_not] using hzero)
  have hmeas : ∀ r : ℝ, AEStronglyMeasurable (ind r) μ₀ := fun r ↦ by
    let S : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ≤ a ∧ r * w.1 + √(1 - r ^ 2) * w.2 ≤ b}
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le ((measurable_const.mul measurable_fst).add
          (measurable_const.mul measurable_snd)) measurable_const)
    have hind_eq : ind r = S.indicator 1 := by
      ext w
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, S, ind]
    rw [hind_eq]
    exact (measurable_const.indicator hS).aestronglyMeasurable
  have h_bd : ∀ᶠ r in 𝓝 r₀, ∀ᵐ w ∂μ₀, ‖ind r w‖ ≤ (1 : ℝ) :=
    .of_forall fun r ↦ .of_forall fun w ↦ by dsimp only [ind]; split_ifs <;> norm_num
  have hlim : ∀ᵐ w ∂μ₀, Tendsto (fun r ↦ ind r w) (𝓝 r₀) (𝓝 (ind r₀ w)) := by
    filter_upwards [hnull] with w hw
    have hcont : Continuous (fun r : ℝ ↦ r * w.1 + √(1 - r ^ 2) * w.2) := by fun_prop
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · have hev : ∀ᶠ r in 𝓝 r₀, r * w.1 + √(1 - r ^ 2) * w.2 < b :=
        hcont.continuousAt.eventually (gt_mem_nhds hlt)
      refine tendsto_const_nhds.congr' (hev.mono fun r hr ↦ ?_)
      simp [ind, hlt.le, hr.le]
    · have hev : ∀ᶠ r in 𝓝 r₀, b < r * w.1 + √(1 - r ^ 2) * w.2 :=
        hcont.continuousAt.eventually (lt_mem_nhds hgt)
      refine tendsto_const_nhds.congr' (hev.mono fun r hr ↦ ?_)
      simp [ind, hgt.not_ge, hr.not_ge]
  have hten : Tendsto (fun r ↦ ∫ w, ind r w ∂μ₀) (𝓝 r₀) (𝓝 (∫ w, ind r₀ w ∂μ₀)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (.of_forall hmeas) h_bd (integrable_const 1) hlim
  simpa only [ContinuousAt, ← hcdf_eq] using hten

/-- **Strict correlation monotonicity of the bivariate normal CDF** on `[-1, 1]` (Slepian's
comparison monotonicity for fixed thresholds `a, b ∈ ℝ`). -/
theorem strictMonoOn_bivariateStdNormalCDF (a b : ℝ) :
    StrictMonoOn (bivariateStdNormalCDF a b) (Set.Icc (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
    (continuous_bivariateStdNormalCDF a b).continuousOn fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ
  rw [(hasDerivAt_bivariateStdNormalCDF a b hρ).deriv]
  exact bivariateStdNormalDensity_pos a b hρ

/-! ### 3. Sheppard's Quadrant Formula, Greiner's Identity, and Gaussian Copula Kendall Tau -/

/-- **Sheppard's lower-left quadrant identity**:
`Φ₂(0, 0; ρ) = 1 / 4 + arcsin(ρ) / (2π)` for all `ρ ∈ [-1, 1]`. -/
theorem bivariateStdNormalCDF_zero_zero {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    bivariateStdNormalCDF 0 0 ρ = 1 / 4 + Real.arcsin ρ / (2 * Real.pi) := by
  let g : ℝ → ℝ := fun r ↦ bivariateStdNormalCDF 0 0 r - (1 / 4 + Real.arcsin r / (2 * Real.pi))
  have hg_cont : Continuous g :=
    (continuous_bivariateStdNormalCDF 0 0).sub
      (continuous_const.add (Real.continuous_arcsin.div_const _))
  have hg_deriv : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 r := fun r hr ↦ by
    have h1 : HasDerivAt (bivariateStdNormalCDF 0 0) (bivariateStdNormalDensity 0 0 r) r :=
      hasDerivAt_bivariateStdNormalCDF 0 0 hr
    have h2 : HasDerivAt (fun x ↦ 1 / 4 + Real.arcsin x / (2 * Real.pi))
        ((1 / √(1 - r ^ 2)) / (2 * Real.pi)) r :=
      ((Real.hasDerivAt_arcsin hr.1.ne' hr.2.ne).div_const _).const_add (1 / 4)
    have heq : bivariateStdNormalDensity 0 0 r = (1 / √(1 - r ^ 2)) / (2 * Real.pi) := by
      rw [bivariateStdNormalDensity_def]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
        add_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      ring
    convert h1.sub h2 using 1
    rw [heq, sub_self]
  have hg_const_Ioo : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, g r = g 0 := fun r hr ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hg_deriv x hx).deriv) hr ⟨by norm_num, by norm_num⟩
  have hg0 : g 0 = 0 := by
    simp only [g, bivariateStdNormalCDF_zero_zero_zero, Real.arcsin_zero, zero_div, add_zero,
      sub_self]
  have hzero : Set.EqOn g 0 (Set.Icc (-1 : ℝ) 1) := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact Set.EqOn.closure (fun r hr ↦ (hg_const_Ioo r hr).trans hg0) hg_cont continuous_const
  exact sub_eq_zero.mp (hzero hρ)

private lemma measureReal_Iio_Iio_eq_Iic_Iic {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdNormalMeasure ρ).real (Set.Iio 0 ×ˢ Set.Iio 0) = bivariateStdNormalCDF 0 0 ρ := by
  have _ : NullSingletonClass (bivariateStdNormalMeasure ρ).fst :=
    nullSingletonClass_fst_bivariateStdNormalMeasure ρ
  have _ : NullSingletonClass (bivariateStdNormalMeasure ρ).snd :=
    nullSingletonClass_snd_bivariateStdNormalMeasure hρ
  let μ := bivariateStdNormalMeasure ρ
  have haxes : μ ({0} ×ˢ Set.univ ∪ Set.univ ×ˢ {0}) = 0 := by
    have ha : μ ({0} ×ˢ Set.univ) = 0 := by
      rw [show ({0} ×ˢ Set.univ : Set (ℝ × ℝ)) = Prod.fst ⁻¹' {0} by ext z; simp,
        ← Measure.fst_apply (measurableSet_singleton 0), measure_singleton]
    have hb : μ (Set.univ ×ˢ {0}) = 0 := by
      rw [show (Set.univ ×ˢ {0} : Set (ℝ × ℝ)) = Prod.snd ⁻¹' {0} by ext z; simp,
        ← Measure.snd_apply (measurableSet_singleton 0), measure_singleton]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [ha, hb, zero_add])) bot_le
  have hdiff : (Set.Iic (0 : ℝ) ×ˢ Set.Iic (0 : ℝ)) \ (Set.Iio 0 ×ˢ Set.Iio 0) ⊆
      {0} ×ˢ Set.univ ∪ Set.univ ×ˢ {0} := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
    by_cases hx0 : x = 0
    · exact Or.inl ⟨hx0, Set.mem_univ _⟩
    · right
      have hy0 : y = 0 := by
        by_contra hyne
        exact hnot ⟨lt_of_le_of_ne hx hx0, lt_of_le_of_ne hy hyne⟩
      exact ⟨Set.mem_univ _, hy0⟩
  have hnull_diff : μ ((Set.Iic 0 ×ˢ Set.Iic 0) \ (Set.Iio 0 ×ˢ Set.Iio 0)) = 0 :=
    measure_mono_null hdiff haxes
  have hle : μ (Set.Iic 0 ×ˢ Set.Iic 0) ≤ μ (Set.Iio 0 ×ˢ Set.Iio 0) := by
    have hcov : Set.Iic (0 : ℝ) ×ˢ Set.Iic (0 : ℝ) ⊆
        (Set.Iio 0 ×ˢ Set.Iio 0) ∪ ((Set.Iic 0 ×ˢ Set.Iic 0) \ (Set.Iio 0 ×ˢ Set.Iio 0)) :=
      fun z hz ↦ by
        by_cases h : z ∈ Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)
        · exact Or.inl h
        · exact Or.inr ⟨hz, h⟩
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hnull_diff, add_zero]))
  have hmeas_eq : μ (Set.Iio 0 ×ˢ Set.Iio 0) = μ (Set.Iic 0 ×ˢ Set.Iic 0) :=
    le_antisymm (measure_mono (Set.prod_mono Set.Iio_subset_Iic_self Set.Iio_subset_Iic_self)) hle
  rw [bivariateStdNormalCDF_def, measureReal_def, measureReal_def, hmeas_eq]

/-- **Sheppard's negative-quadrant probability**:
`P(Z₁ < 0, Z₂ < 0) = 1 / 4 + arcsin(ρ) / (2π)` for `ρ ∈ [-1, 1]`. -/
theorem measureReal_Iio_Iio_bivariateStdNormalMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdNormalMeasure ρ).real (Set.Iio 0 ×ˢ Set.Iio 0) =
      1 / 4 + Real.arcsin ρ / (2 * Real.pi) := by
  rw [measureReal_Iio_Iio_eq_Iic_Iic hρ, bivariateStdNormalCDF_zero_zero hρ]

/-- **Sheppard's positive-quadrant probability**:
`P(Z₁ > 0, Z₂ > 0) = 1 / 4 + arcsin(ρ) / (2π)` for `ρ ∈ [-1, 1]`. -/
theorem measureReal_Ioi_Ioi_bivariateStdNormalMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdNormalMeasure ρ).real (Set.Ioi 0 ×ˢ Set.Ioi 0) =
      1 / 4 + Real.arcsin ρ / (2 * Real.pi) := by
  have hpre : (fun z : ℝ × ℝ ↦ (-z.1, -z.2)) ⁻¹' (Set.Ioi 0 ×ˢ Set.Ioi 0) =
      Set.Iio 0 ×ˢ Set.Iio 0 := by
    ext z; simp
  conv_lhs => rw [← bivariateStdNormalMeasure_map_neg ρ]
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ioi.prod measurableSet_Ioi), hpre,
    measureReal_Iio_Iio_bivariateStdNormalMeasure hρ]

/-- **Sheppard's discordant fourth-quadrant probability**:
`P(Z₁ > 0, Z₂ < 0) = 1 / 4 - arcsin(ρ) / (2π)` for `ρ ∈ [-1, 1]`. -/
theorem measureReal_Ioi_Iio_bivariateStdNormalMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdNormalMeasure ρ).real (Set.Ioi 0 ×ˢ Set.Iio 0) =
      1 / 4 - Real.arcsin ρ / (2 * Real.pi) := by
  have hpre : (fun z : ℝ × ℝ ↦ (z.1, -z.2)) ⁻¹' (Set.Ioi 0 ×ˢ Set.Ioi 0) =
      Set.Ioi 0 ×ˢ Set.Iio 0 := by
    ext z; simp
  have hneg_mem : -ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  rw [← hpre, ← map_measureReal_apply (by fun_prop) (measurableSet_Ioi.prod measurableSet_Ioi),
    bivariateStdNormalMeasure_map_neg_snd ρ, measureReal_Ioi_Ioi_bivariateStdNormalMeasure hneg_mem,
    Real.arcsin_neg]
  ring

/-- **Sheppard's discordant second-quadrant probability**:
`P(Z₁ < 0, Z₂ > 0) = 1 / 4 - arcsin(ρ) / (2π)` for `ρ ∈ [-1, 1]`. -/
theorem measureReal_Iio_Ioi_bivariateStdNormalMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdNormalMeasure ρ).real (Set.Iio 0 ×ˢ Set.Ioi 0) =
      1 / 4 - Real.arcsin ρ / (2 * Real.pi) := by
  have hpre : (fun z : ℝ × ℝ ↦ (-z.1, -z.2)) ⁻¹' (Set.Iio 0 ×ˢ Set.Ioi 0) =
      Set.Ioi 0 ×ˢ Set.Iio 0 := by
    ext z; simp
  conv_lhs => rw [← bivariateStdNormalMeasure_map_neg ρ]
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Iio.prod measurableSet_Ioi), hpre,
    measureReal_Ioi_Iio_bivariateStdNormalMeasure hρ]

private lemma prod_prod_map_swapMid {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    ((μ.prod ν).prod (μ.prod ν)).map
        (fun q : (α × β) × (α × β) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μ.prod μ).prod (ν.prod ν) := by
  let sw : (α × β) × (α × β) → (α × α) × (β × β) := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hsw : Measurable sw := by fun_prop
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hsw (hs.prod ht)]
  let f : (α × β) × (α × β) → ℝ≥0∞ :=
    fun q ↦ (s.indicator 1 (q.1.1, q.2.1)) * (t.indicator 1 (q.1.2, q.2.2))
  have hf_meas : Measurable f :=
    ((measurable_const.indicator hs).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul
      ((measurable_const.indicator ht).comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))
  have hpre_eq : (sw ⁻¹' (s ×ˢ t)).indicator (1 : (α × β) × (α × β) → ℝ≥0∞) = f := by
    ext q
    by_cases h1 : (q.1.1, q.2.1) ∈ s <;> by_cases h2 : (q.1.2, q.2.2) ∈ t <;>
      simp [f, sw, h1, h2]
  rw [← lintegral_indicator_one ((hs.prod ht).preimage hsw), hpre_eq,
    lintegral_prod _ hf_meas.aemeasurable]
  have hinner (a : α × β) : (∫⁻ b : α × β, f (a, b) ∂(μ.prod ν)) =
      (∫⁻ x₁ : α, s.indicator 1 (a.1, x₁) ∂μ) * (∫⁻ y₁ : β, t.indicator 1 (a.2, y₁) ∂ν) := by
    have hm1 : Measurable (fun x₁ : α ↦ s.indicator (1 : α × α → ℝ≥0∞) (a.1, x₁)) :=
      (measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id)
    have hm2 : Measurable (fun y₁ : β ↦ t.indicator (1 : β × β → ℝ≥0∞) (a.2, y₁)) :=
      (measurable_const.indicator ht).comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable
  simp_rw [hinner]
  have houter : (∫⁻ a : α × β,
      (∫⁻ x₁ : α, s.indicator 1 (a.1, x₁) ∂μ) *
        (∫⁻ y₁ : β, t.indicator 1 (a.2, y₁) ∂ν) ∂(μ.prod ν)) =
      (∫⁻ a₀ : α, ∫⁻ x₁ : α, s.indicator 1 (a₀, x₁) ∂μ ∂μ) *
        (∫⁻ b₀ : β, ∫⁻ y₁ : β, t.indicator 1 (b₀, y₁) ∂ν ∂ν) := by
    have hm1 : Measurable (fun a₀ : α ↦ ∫⁻ x₁ : α, s.indicator (1 : α × α → ℝ≥0∞) (a₀, x₁) ∂μ) :=
      ((measurable_const.indicator hs).comp measurable_id).lintegral_prod_right'
    have hm2 : Measurable (fun b₀ : β ↦ ∫⁻ y₁ : β, t.indicator (1 : β × β → ℝ≥0∞) (b₀, y₁) ∂ν) :=
      ((measurable_const.indicator ht).comp measurable_id).lintegral_prod_right'
    exact lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable
  rw [houter,
    ← lintegral_prod _ (measurable_one.indicator hs :
      Measurable (s.indicator (1 : α × α → ℝ≥0∞))).aemeasurable,
    ← lintegral_prod _ (measurable_one.indicator ht :
      Measurable (t.indicator (1 : β × β → ℝ≥0∞))).aemeasurable,
    lintegral_indicator_one hs, lintegral_indicator_one ht]

private lemma bivariateStdNormalMeasure_prod_map_diff_div_sqrt_two (ρ : ℝ) :
    ((bivariateStdNormalMeasure ρ).prod (bivariateStdNormalMeasure ρ)).map
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((p.1.1 - p.2.1) / √2, (p.1.2 - p.2.2) / √2)) =
      bivariateStdNormalMeasure ρ := by
  let T : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, ρ * w.1 + √(1 - ρ ^ 2) * w.2)
  let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ ((p.1.1 - p.2.1) / √2, (p.1.2 - p.2.2) / √2)
  let sw : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  let δ : ℝ × ℝ → ℝ := fun u ↦ (1 / √2) * u.1 + (-(1 / √2)) * u.2
  have hT : Measurable T := measurable_bivariateStdNormalMap ρ
  have hD : Measurable D := by fun_prop
  have hsw : Measurable sw := by fun_prop
  have hδ : Measurable δ := by fun_prop
  have hcomp1 : D ∘ Prod.map T T = T ∘ (Prod.map δ δ ∘ sw) := by
    ext q <;> · dsimp only [Function.comp_apply, D, Prod.map, T, δ, sw]; ring
  have hδ_law : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map δ = gaussianReal 0 1 := by
    apply TauCeti.Probability.gaussianReal_map_linear_combination (1 / √2) (-(1 / √2))
    norm_num
  rw [bivariateStdNormalMeasure_def, Measure.map_prod_map _ _ hT hT,
    Measure.map_map hD (hT.prodMap hT), hcomp1,
    ← Measure.map_map hT ((hδ.prodMap hδ).comp hsw),
    ← Measure.map_map (hδ.prodMap hδ) hsw,
    prod_prod_map_swapMid (gaussianReal 0 1) (gaussianReal 0 1),
    ← Measure.map_prod_map _ _ hδ hδ, hδ_law]

/-- **Greiner's arcsine identity for Kendall's tau on bivariate normal laws**:
`τ(bivariateStdNormalMeasure ρ) = (2 / π) arcsin(ρ)` for all `ρ ∈ [-1, 1]`. -/
theorem kendallTau_bivariateStdNormalMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    kendallTau (bivariateStdNormalMeasure ρ) = (2 / Real.pi) * Real.arcsin ρ := by
  let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ ((p.1.1 - p.2.1) / √2, (p.1.2 - p.2.2) / √2)
  have hD : Measurable D := by fun_prop
  have hdiv (a b : ℝ) : (a / √2) * (b / √2) = (a * b) / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hpos_set : {p : (ℝ × ℝ) × (ℝ × ℝ) | 0 < (p.1.1 - p.2.1) * (p.1.2 - p.2.2)} =
      D ⁻¹' ((Set.Ioi 0 ×ˢ Set.Ioi 0) ∪ (Set.Iio 0 ×ˢ Set.Iio 0)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_Ioi,
      Set.mem_Iio, D]
    have hmul : 0 < (p.1.1 - p.2.1) * (p.1.2 - p.2.2) ↔
        0 < ((p.1.1 - p.2.1) / √2) * ((p.1.2 - p.2.2) / √2) := by
      rw [hdiv, div_pos_iff_of_pos_right (by norm_num)]
    rw [hmul, mul_pos_iff]
  have hneg_set : {p : (ℝ × ℝ) × (ℝ × ℝ) | (p.1.1 - p.2.1) * (p.1.2 - p.2.2) < 0} =
      D ⁻¹' ((Set.Ioi 0 ×ˢ Set.Iio 0) ∪ (Set.Iio 0 ×ˢ Set.Ioi 0)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_Ioi,
      Set.mem_Iio, D]
    have hmul : (p.1.1 - p.2.1) * (p.1.2 - p.2.2) < 0 ↔
        ((p.1.1 - p.2.1) / √2) * ((p.1.2 - p.2.2) / √2) < 0 := by
      rw [hdiv, div_neg_iff]
      constructor
      · intro h; exact Or.inr ⟨h, by norm_num⟩
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · linarith
        · exact h1
    rw [hmul, mul_neg_iff]
  have hdisj1 : Disjoint (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (Set.Iio 0 ×ˢ Set.Iio 0) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ absurd (hz1.1.trans hz2.1) (lt_irrefl 0)
  have hdisj2 : Disjoint (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) (Set.Iio 0 ×ˢ Set.Ioi 0) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ absurd (hz1.1.trans hz2.1) (lt_irrefl 0)
  have hm1 : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  have hm2 : MeasurableSet (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
    measurableSet_Iio.prod measurableSet_Iio
  have hm3 : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Iio
  have hm4 : MeasurableSet (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Iio.prod measurableSet_Ioi
  rw [kendallTau_def, hpos_set, hneg_set, ← map_measureReal_apply hD (hm1.union hm2),
    ← map_measureReal_apply hD (hm3.union hm4),
    bivariateStdNormalMeasure_prod_map_diff_div_sqrt_two,
    measureReal_union hdisj1 hm2, measureReal_union hdisj2 hm4,
    measureReal_Ioi_Ioi_bivariateStdNormalMeasure hρ,
    measureReal_Iio_Iio_bivariateStdNormalMeasure hρ,
    measureReal_Ioi_Iio_bivariateStdNormalMeasure hρ,
    measureReal_Iio_Ioi_bivariateStdNormalMeasure hρ]
  field_simp [Real.pi_ne_zero]
  ring

private lemma strictMono_quantile_comp_cdf_gaussianReal (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    StrictMono (μ.quantile ∘ cdf (gaussianReal 0 1)) := fun _ _ hxy ↦
  (Measure.strictMonoOn_quantile_of_noAtoms μ)
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hxy)

private lemma map_quantile_comp_cdf_gaussianReal (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (gaussianReal 0 1).map (μ.quantile ∘ cdf (gaussianReal 0 1)) = μ := by
  let T : ℝ → ℝ := μ.quantile ∘ cdf (gaussianReal 0 1)
  have hT : Measurable T := (Measure.measurable_quantile μ).comp (monotone_cdf _).measurable
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [map_measureReal_apply hT measurableSet_Iic]
  have hpre : T ⁻¹' Set.Iic y = {z : ℝ | cdf (gaussianReal 0 1) z ≤ cdf μ y} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Function.comp_apply, T]
    exact Measure.quantile_le_iff μ
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z)
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z)
  rw [hpre]
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rcases eq_or_lt_of_le (cdf_le_one μ y) with h1 | hlt1
  · rw [show {z : ℝ | cdf (gaussianReal 0 1) z ≤ cdf μ y} = Set.univ from
        Set.eq_univ_iff_forall.mpr fun z ↦ (cdf_le_one _ z).trans_eq h1.symm,
      probReal_univ, ← cdf_eq_real, h1]
  · rw [measureReal_def, (gaussianReal 0 1).cdf_sublevel_measure (cdf μ y) hlt1,
      ENNReal.toReal_ofReal (cdf_nonneg μ y), ← cdf_eq_real]

/-- First marginal of the Gaussian-copula PIT pushforward equals `μ₁`. -/
theorem map_pit_bivariateStdNormalMeasure_fst (ρ : ℝ) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] :
    ((bivariateStdNormalMeasure ρ).map
      (Prod.map (μ₁.quantile ∘ cdf (gaussianReal 0 1))
        (μ₂.quantile ∘ cdf (gaussianReal 0 1)))).fst = μ₁ := by
  let T₁ := μ₁.quantile ∘ cdf (gaussianReal 0 1)
  let T₂ := μ₂.quantile ∘ cdf (gaussianReal 0 1)
  have hT₁ : Measurable T₁ := (Measure.measurable_quantile μ₁).comp (monotone_cdf _).measurable
  have hT₂ : Measurable T₂ := (Measure.measurable_quantile μ₂).comp (monotone_cdf _).measurable
  rw [Measure.fst, Measure.map_map measurable_fst (hT₁.prodMap hT₂),
    show Prod.fst ∘ Prod.map T₁ T₂ = T₁ ∘ Prod.fst from rfl,
    ← Measure.map_map hT₁ measurable_fst, ← Measure.fst, bivariateStdNormalMeasure_fst]
  exact map_quantile_comp_cdf_gaussianReal μ₁

/-- Second marginal of the Gaussian-copula PIT pushforward equals `μ₂` for `ρ ∈ [-1, 1]`. -/
theorem map_pit_bivariateStdNormalMeasure_snd {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₂] :
    ((bivariateStdNormalMeasure ρ).map
      (Prod.map (μ₁.quantile ∘ cdf (gaussianReal 0 1))
        (μ₂.quantile ∘ cdf (gaussianReal 0 1)))).snd = μ₂ := by
  let T₁ := μ₁.quantile ∘ cdf (gaussianReal 0 1)
  let T₂ := μ₂.quantile ∘ cdf (gaussianReal 0 1)
  have hT₁ : Measurable T₁ := (Measure.measurable_quantile μ₁).comp (monotone_cdf _).measurable
  have hT₂ : Measurable T₂ := (Measure.measurable_quantile μ₂).comp (monotone_cdf _).measurable
  rw [Measure.snd, Measure.map_map measurable_snd (hT₁.prodMap hT₂),
    show Prod.snd ∘ Prod.map T₁ T₂ = T₂ ∘ Prod.snd from rfl,
    ← Measure.map_map hT₂ measurable_snd, ← Measure.snd, bivariateStdNormalMeasure_snd hρ]
  exact map_quantile_comp_cdf_gaussianReal μ₂

/-- **Gaussian-copula Kendall's tau under atomless marginals**: pushing
`bivariateStdNormalMeasure ρ` through `μᵢ.quantile ∘ Φ` preserves `τ = (2 / π) arcsin ρ`. -/
theorem kendallTau_map_pit_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [NullSingletonClass μ₁] [NullSingletonClass μ₂] :
    kendallTau ((bivariateStdNormalMeasure ρ).map
      (Prod.map (μ₁.quantile ∘ cdf (gaussianReal 0 1))
        (μ₂.quantile ∘ cdf (gaussianReal 0 1)))) =
      (2 / Real.pi) * Real.arcsin ρ := by
  rw [kendallTau_map_prodMap_of_strictMono (bivariateStdNormalMeasure ρ)
      (strictMono_quantile_comp_cdf_gaussianReal μ₁)
      (strictMono_quantile_comp_cdf_gaussianReal μ₂),
    kendallTau_bivariateStdNormalMeasure hρ]

/-- **Sklar-copula determination of Gaussian Kendall's tau**: any planar probability measure with
atomless marginals and the bivariate Gaussian Sklar copula of correlation `ρ ∈ [-1, 1]` has
`kendallTau = (2 / π) arcsin ρ`. -/
theorem kendallTau_eq_of_sklarCopula_eq_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] [NullSingletonClass π.fst]
    [NullSingletonClass π.snd]
    (hcop : @sklarCopula π inferInstance inferInstance inferInstance =
      @sklarCopula (bivariateStdNormalMeasure ρ) inferInstance
        (nullSingletonClass_fst_bivariateStdNormalMeasure ρ)
        (nullSingletonClass_snd_bivariateStdNormalMeasure hρ)) :
    kendallTau π = (2 / Real.pi) * Real.arcsin ρ := by
  have _ := nullSingletonClass_fst_bivariateStdNormalMeasure ρ
  have _ := nullSingletonClass_snd_bivariateStdNormalMeasure hρ
  rw [eq_kendallTau_of_sklarCopula_eq hcop, kendallTau_bivariateStdNormalMeasure hρ]

/-! ### 4. Strong Law for the Disjoint-Pair Rank Kendall Sine Estimator -/

/-- **Disjoint-pair complete-case rank Kendall estimator** on masked planar observations
`y : ℕ → ℝ × ℝ` and missingness masks `r : ℕ → Bool × Bool` (where `false` denotes observed). -/
def kendallPairEstimator (y : ℕ → ℝ × ℝ) (r : ℕ → Bool × Bool) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n,
    if r (2 * i) = (false, false) ∧ r (2 * i + 1) = (false, false) then
      concordanceKernel (y (2 * i)) (y (2 * i + 1))
    else 0) /
    (∑ i ∈ Finset.range n,
      if r (2 * i) = (false, false) ∧ r (2 * i + 1) = (false, false) then (1 : ℝ) else 0)

/-- Definitional unfolding of `ProbabilityTheory.kendallPairEstimator`. -/
theorem kendallPairEstimator_def (y : ℕ → ℝ × ℝ) (r : ℕ → Bool × Bool) (n : ℕ) :
    kendallPairEstimator y r n =
      (∑ i ∈ Finset.range n,
        if r (2 * i) = (false, false) ∧ r (2 * i + 1) = (false, false) then
          concordanceKernel (y (2 * i)) (y (2 * i + 1))
        else 0) /
        (∑ i ∈ Finset.range n,
          if r (2 * i) = (false, false) ∧ r (2 * i + 1) = (false, false) then (1 : ℝ) else 0) :=
  (rfl)

/-- **Disjoint-pair rank Kendall sine estimator** `sin((π / 2) * τ̂_n)` for Gaussian correlation
recovery. -/
def kendallPairSinEstimator (y : ℕ → ℝ × ℝ) (r : ℕ → Bool × Bool) (n : ℕ) : ℝ :=
  Real.sin ((Real.pi / 2) * kendallPairEstimator y r n)

/-- Definitional unfolding of `ProbabilityTheory.kendallPairSinEstimator`. -/
theorem kendallPairSinEstimator_def (y : ℕ → ℝ × ℝ) (r : ℕ → Bool × Bool) (n : ℕ) :
    kendallPairSinEstimator y r n = Real.sin ((Real.pi / 2) * kendallPairEstimator y r n) :=
  (rfl)

/-- Pointwise bound `|kendallPairEstimator y r n| ≤ 1`. -/
theorem abs_kendallPairEstimator_le_one (y : ℕ → ℝ × ℝ) (r : ℕ → Bool × Bool) (n : ℕ) :
    |kendallPairEstimator y r n| ≤ 1 := by
  rw [kendallPairEstimator_def]
  let D : ℝ := ∑ i ∈ Finset.range n,
    if r (2 * i) = (false, false) ∧ r (2 * i + 1) = (false, false) then (1 : ℝ) else 0
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  have hnum_le : |∑ i ∈ Finset.range n,
      if r (2 * i) = (false, false) ∧ r (2 * i + 1) = (false, false) then
        concordanceKernel (y (2 * i)) (y (2 * i + 1))
      else 0| ≤ D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    split_ifs
    · exact abs_concordanceKernel_le_one _ _
    · norm_num
  by_cases hD0 : D = 0
  · simp [D, hD0]
  · rw [abs_div, abs_of_nonneg hD_nonneg]
    exact (div_le_one (lt_of_le_of_ne hD_nonneg (Ne.symm hD0))).mpr hnum_le

/-- Pointwise bound `|kendallPairSinEstimator y r n| ≤ 1`. -/
theorem abs_kendallPairSinEstimator_le_one (y : ℕ → ℝ × ℝ) (r : ℕ → Bool × Bool) (n : ℕ) :
    |kendallPairSinEstimator y r n| ≤ 1 := by
  rw [kendallPairSinEstimator_def]
  exact Real.abs_sin_le_one _

/-- Specialization of `kendallPairEstimator` to unmasked complete data (`r ≡ (false, false)`). -/
theorem kendallPairEstimator_unmasked (y : ℕ → ℝ × ℝ) (n : ℕ) :
    kendallPairEstimator y (fun _ ↦ (false, false)) n =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, concordanceKernel (y (2 * i)) (y (2 * i + 1)) := by
  rw [kendallPairEstimator_def]
  simp [div_eq_inv_mul, mul_comm]

private lemma map_pair_mcar_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ × ℝ} {R : ℕ → Ω → Bool × Bool}
    (hY : ∀ i, Measurable (Y i)) (hR : ∀ i, Measurable (R i))
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, R i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, R i ω)) (fun ω ↦ (Y 0 ω, R 0 ω)) P P)
    (hMCAR : R 0 ⟂ᵢ[P] Y 0) (i : ℕ) :
    P.map (fun ω ↦ ((Y (2 * i) ω, Y (2 * i + 1) ω), (R (2 * i) ω, R (2 * i + 1) ω))) =
      ((P.map (Y 0)).prod (P.map (Y 0))).prod ((P.map (R 0)).prod (P.map (R 0))) := by
  have hind_pair : (fun ω ↦ (Y (2 * i) ω, R (2 * i) ω)) ⟂ᵢ[P]
      (fun ω ↦ (Y (2 * i + 1) ω, R (2 * i + 1) ω)) := hindep.indepFun (by omega)
  have hm1 : Measurable (fun ω ↦ (Y (2 * i) ω, R (2 * i) ω)) :=
    (hY (2 * i)).prodMk (hR (2 * i))
  have hm2 : Measurable (fun ω ↦ (Y (2 * i + 1) ω, R (2 * i + 1) ω)) :=
    (hY (2 * i + 1)).prodMk (hR (2 * i + 1))
  have hprod_law : P.map (fun ω ↦ ((Y (2 * i) ω, R (2 * i) ω),
      (Y (2 * i + 1) ω, R (2 * i + 1) ω))) =
      ((P.map (Y 0)).prod (P.map (R 0))).prod ((P.map (Y 0)).prod (P.map (R 0))) := by
    rw [hind_pair.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
      (hident (2 * i)).map_eq, (hident (2 * i + 1)).map_eq,
      hMCAR.symm.map_prod_eq_prod_map_map (hY 0).aemeasurable (hR 0).aemeasurable]
  let sw : ((ℝ × ℝ) × (Bool × Bool)) × ((ℝ × ℝ) × (Bool × Bool)) →
      ((ℝ × ℝ) × (ℝ × ℝ)) × ((Bool × Bool) × (Bool × Bool)) :=
    fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hsw : Measurable sw := by fun_prop
  have hcomp : (fun ω ↦ ((Y (2 * i) ω, Y (2 * i + 1) ω), (R (2 * i) ω, R (2 * i + 1) ω))) =
      sw ∘ (fun ω ↦ ((Y (2 * i) ω, R (2 * i) ω), (Y (2 * i + 1) ω, R (2 * i + 1) ω))) := rfl
  rw [hcomp, ← Measure.map_map hsw (hm1.prodMk hm2), hprod_law]
  exact prod_prod_map_swapMid (P.map (Y 0)) (P.map (R 0))

/-- **Strong law for the disjoint-pair complete-case rank Kendall estimator under MCAR masking**:
whenever `(Yᵢ, Rᵢ)` are i.i.d. with `0 < P(R₀ = (false, false))` and `R₀ ⟂ᵢ Y₀`,
`kendallPairEstimator Y R n → kendallTau (P.map (Y 0))` almost surely. -/
theorem tendsto_kendallPairEstimator_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ × ℝ} {R : ℕ → Ω → Bool × Bool}
    (hY : ∀ i, Measurable (Y i)) (hR : ∀ i, Measurable (R i))
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, R i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, R i ω)) (fun ω ↦ (Y 0 ω, R 0 ω)) P P)
    (hobs : 0 < P {ω | R 0 ω = (false, false)}) (hMCAR : R 0 ⟂ᵢ[P] Y 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ kendallPairEstimator (fun i ↦ Y i ω) (fun i ↦ R i ω) n)
      atTop (𝓝 (kendallTau (P.map (Y 0)))) := by
  let pair : ℕ → Ω → ((ℝ × ℝ) × (Bool × Bool)) × ((ℝ × ℝ) × (Bool × Bool)) :=
    fun i ω ↦ ((Y (2 * i) ω, R (2 * i) ω), (Y (2 * i + 1) ω, R (2 * i + 1) ω))
  let mcar : ℕ → Ω → ((ℝ × ℝ) × (ℝ × ℝ)) × ((Bool × Bool) × (Bool × Bool)) :=
    fun i ω ↦ ((Y (2 * i) ω, Y (2 * i + 1) ω), (R (2 * i) ω, R (2 * i + 1) ω))
  let indFn : ((ℝ × ℝ) × (ℝ × ℝ)) × ((Bool × Bool) × (Bool × Bool)) → ℝ :=
    fun q ↦ if q.2.1 = (false, false) ∧ q.2.2 = (false, false) then 1 else 0
  let numFn : ((ℝ × ℝ) × (ℝ × ℝ)) × ((Bool × Bool) × (Bool × Bool)) → ℝ :=
    fun q ↦ if q.2.1 = (false, false) ∧ q.2.2 = (false, false) then
      concordanceKernel q.1.1 q.1.2
    else 0
  have hindFn_meas : Measurable indFn := Measurable.ite
    ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const))
    measurable_const measurable_const
  have hnumFn_meas : Measurable numFn := Measurable.ite
    ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const))
    (measurable_concordanceKernel.comp measurable_fst) measurable_const
  have hmcar_meas' (i : ℕ) : Measurable (mcar i) :=
    ((hY (2 * i)).prodMk (hY (2 * i + 1))).prodMk ((hR (2 * i)).prodMk (hR (2 * i + 1)))
  have hpair_indep : Pairwise ((· ⟂ᵢ[P] ·) on pair) := fun i j hij ↦
    hindep.indepFun_prodMk_prodMk (fun k ↦ (hY k).prodMk (hR k))
      (2 * i) (2 * i + 1) (2 * j) (2 * j + 1)
      (by omega) (by omega) (by omega) (by omega)
  have hsw : Measurable (fun q : ((ℝ × ℝ) × (Bool × Bool)) × ((ℝ × ℝ) × (Bool × Bool)) ↦
      ((q.1.1, q.2.1), (q.1.2, q.2.2))) := by fun_prop
  have hmcar_indep : Pairwise ((· ⟂ᵢ[P] ·) on mcar) := fun i j hij ↦
    (hpair_indep hij).comp hsw hsw
  have hmcar_ident (i : ℕ) : IdentDistrib (mcar i) (mcar 0) P P :=
    ⟨(hmcar_meas' i).aemeasurable, (hmcar_meas' 0).aemeasurable, by
      rw [map_pair_mcar_eq hY hR hindep hident hMCAR i,
        map_pair_mcar_eq hY hR hindep hident hMCAR 0]⟩
  let I_seq : ℕ → Ω → ℝ := fun i ω ↦ indFn (mcar i ω)
  let K_seq : ℕ → Ω → ℝ := fun i ω ↦ numFn (mcar i ω)
  have hI_int : Integrable (I_seq 0) P :=
    Integrable.of_bound (hindFn_meas.comp (hmcar_meas' 0)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simp only [I_seq, indFn, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hK_int : Integrable (K_seq 0) P :=
    Integrable.of_bound (hnumFn_meas.comp (hmcar_meas' 0)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        simp only [K_seq, numFn, Real.norm_eq_abs]
        split_ifs
        · exact abs_concordanceKernel_le_one _ _
        · norm_num)
  have hI_slln : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, I_seq i ω) atTop (𝓝 (P[I_seq 0])) :=
    by
      simpa only [smul_eq_mul] using strong_law_ae I_seq hI_int
        (fun i j hij ↦ (hmcar_indep hij).comp hindFn_meas hindFn_meas)
        (fun i ↦ (hmcar_ident i).comp hindFn_meas)
  have hK_slln : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K_seq i ω) atTop (𝓝 (P[K_seq 0])) :=
    by
      simpa only [smul_eq_mul] using strong_law_ae K_seq hK_int
        (fun i j hij ↦ (hmcar_indep hij).comp hnumFn_meas hnumFn_meas)
        (fun i ↦ (hmcar_ident i).comp hnumFn_meas)
  let p : ℝ := P.real {ω | R 0 ω = (false, false)}
  have hp_pos : 0 < p := ENNReal.toReal_pos hobs.ne' (measure_ne_top P _)
  have hp_eq : p = (P.map (R 0)).real {(false, false)} := by
    rw [map_measureReal_apply (hR 0) (measurableSet_singleton _)]
    rfl
  have hlaw0 := map_pair_mcar_eq hY hR hindep hident hMCAR 0
  let μY := P.map (Y 0)
  let μR := P.map (R 0)
  have _ : IsProbabilityMeasure μY := inferInstance
  have _ : IsProbabilityMeasure μR := inferInstance
  have hmask_eq : (fun q : (Bool × Bool) × (Bool × Bool) ↦
      if q.1 = (false, false) ∧ q.2 = (false, false) then (1 : ℝ) else 0) =
      ({(false, false)} ×ˢ {(false, false)} : Set ((Bool × Bool) × (Bool × Bool))).indicator 1 := by
    ext q; simp [Set.indicator, Prod.ext_iff]
  have hmask_int : (∫ q : (Bool × Bool) × (Bool × Bool),
      (if q.1 = (false, false) ∧ q.2 = (false, false) then (1 : ℝ) else 0) ∂(μR.prod μR)) =
      p ^ 2 := by
    rw [hmask_eq,
      integral_indicator_one ((measurableSet_singleton _).prod (measurableSet_singleton _)),
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← hp_eq, sq]
  have hI_exp : P[I_seq 0] = p ^ 2 := by
    rw [show P[I_seq 0] = ∫ q, indFn q ∂((μY.prod μY).prod (μR.prod μR)) from by
        rw [← hlaw0, integral_map (hmcar_meas' 0).aemeasurable hindFn_meas.aestronglyMeasurable]]
    have hind_eq : ∫ q, indFn q ∂((μY.prod μY).prod (μR.prod μR)) =
        ∫ q : ((ℝ × ℝ) × (ℝ × ℝ)) × ((Bool × Bool) × (Bool × Bool)),
          (1 : ℝ) * (if q.2.1 = (false, false) ∧ q.2.2 = (false, false) then 1 else 0)
          ∂((μY.prod μY).prod (μR.prod μR)) := by
      congr 1; ext q; simp [indFn]
    have hmul := integral_prod_mul (fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ (1 : ℝ))
      (fun r : (Bool × Bool) × (Bool × Bool) ↦
        if r.1 = (false, false) ∧ r.2 = (false, false) then (1 : ℝ) else 0)
      (μ := μY.prod μY) (ν := μR.prod μR)
    rw [hind_eq, hmul, integral_const, smul_eq_mul, probReal_univ, one_mul, one_mul, hmask_int]
  have hK_exp : P[K_seq 0] = kendallTau μY * p ^ 2 := by
    rw [show P[K_seq 0] = ∫ q, numFn q ∂((μY.prod μY).prod (μR.prod μR)) from by
        rw [← hlaw0, integral_map (hmcar_meas' 0).aemeasurable hnumFn_meas.aestronglyMeasurable]]
    have hnum_eq : ∫ q, numFn q ∂((μY.prod μY).prod (μR.prod μR)) =
        ∫ q : ((ℝ × ℝ) × (ℝ × ℝ)) × ((Bool × Bool) × (Bool × Bool)),
          concordanceKernel q.1.1 q.1.2 *
            (if q.2.1 = (false, false) ∧ q.2.2 = (false, false) then (1 : ℝ) else 0)
          ∂((μY.prod μY).prod (μR.prod μR)) := by
      congr 1; ext q
      by_cases hq : q.2.1 = (false, false) ∧ q.2.2 = (false, false) <;> simp [numFn, hq]
    have hmul := integral_prod_mul (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ concordanceKernel q.1 q.2)
      (fun r : (Bool × Bool) × (Bool × Bool) ↦
        if r.1 = (false, false) ∧ r.2 = (false, false) then (1 : ℝ) else 0)
      (μ := μY.prod μY) (ν := μR.prod μR)
    rw [hnum_eq, hmul, hmask_int, ← kendallTau_eq_integral μY]
  filter_upwards [hI_slln, hK_slln] with ω hIω hKω
  have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K_seq i ω) /
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, I_seq i ω)) atTop
      (𝓝 ((kendallTau μY * p ^ 2) / p ^ 2)) := by
    rw [← hK_exp, ← hI_exp]
    exact hKω.div hIω (by rw [hI_exp]; exact pow_ne_zero 2 hp_pos.ne')
  have hev : (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K_seq i ω) /
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, I_seq i ω)) =ᶠ[atTop]
      fun n ↦ kendallPairEstimator (fun i ↦ Y i ω) (fun i ↦ R i ω) n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [mul_div_mul_left _ _ hn0, kendallPairEstimator_def]
  exact (hdiv.congr' hev).trans (by rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hp_pos.ne')])

private lemma tendsto_kendallPairSinEstimator_of_tau {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ × ℝ} {R : ℕ → Ω → Bool × Bool}
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (htau : kendallTau (P.map (Y 0)) = (2 / Real.pi) * Real.arcsin ρ)
    (hY : ∀ i, Measurable (Y i)) (hR : ∀ i, Measurable (R i))
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, R i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, R i ω)) (fun ω ↦ (Y 0 ω, R 0 ω)) P P)
    (hobs : 0 < P {ω | R 0 ω = (false, false)}) (hMCAR : R 0 ⟂ᵢ[P] Y 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ kendallPairSinEstimator (fun i ↦ Y i ω) (fun i ↦ R i ω) n)
      atTop (𝓝 ρ) := by
  filter_upwards [tendsto_kendallPairEstimator_ae hY hR hindep hident hobs hMCAR] with ω hω
  rw [htau] at hω
  have hsin : Tendsto (fun n ↦ Real.sin ((Real.pi / 2) *
      kendallPairEstimator (fun i ↦ Y i ω) (fun i ↦ R i ω) n)) atTop
      (𝓝 (Real.sin ((Real.pi / 2) * ((2 / Real.pi) * Real.arcsin ρ)))) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp hω
  have hval : Real.sin ((Real.pi / 2) * ((2 / Real.pi) * Real.arcsin ρ)) = ρ := by
    have harg : (Real.pi / 2) * ((2 / Real.pi) * Real.arcsin ρ) = Real.arcsin ρ := by
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.sin_arcsin hρ.1 hρ.2]
  simpa only [kendallPairSinEstimator_def, hval] using hsin

/-- **Strong law for the disjoint-pair rank Kendall sine estimator under MCAR Gaussian copula**:
if `P.map (Y 0)` has atomless marginals and the bivariate Gaussian Sklar copula of correlation
`ρ ∈ [-1, 1]`, `0 < P(R 0 = (false, false))`, and `R 0 ⟂ᵢ Y 0`, then
`kendallPairSinEstimator Y R n → ρ` almost surely. -/
theorem tendsto_kendallPairSinEstimator_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ × ℝ} {R : ℕ → Ω → Bool × Bool}
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (hY : ∀ i, Measurable (Y i)) (hR : ∀ i, Measurable (R i))
    [NullSingletonClass (P.map (Y 0)).fst] [NullSingletonClass (P.map (Y 0)).snd]
    (hcop : @sklarCopula (P.map (Y 0)) inferInstance inferInstance inferInstance =
      @sklarCopula (bivariateStdNormalMeasure ρ) inferInstance
        (nullSingletonClass_fst_bivariateStdNormalMeasure ρ)
        (nullSingletonClass_snd_bivariateStdNormalMeasure hρ))
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, R i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, R i ω)) (fun ω ↦ (Y 0 ω, R 0 ω)) P P)
    (hobs : 0 < P {ω | R 0 ω = (false, false)}) (hMCAR : R 0 ⟂ᵢ[P] Y 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ kendallPairSinEstimator (fun i ↦ Y i ω) (fun i ↦ R i ω) n)
      atTop (𝓝 ρ) :=
  tendsto_kendallPairSinEstimator_of_tau hρ
    (kendallTau_eq_of_sklarCopula_eq_bivariateStdNormal hρ hcop)
    hY hR hindep hident hobs hMCAR

/-- **Strong law for the MCAR disjoint-pair rank Kendall sine estimator under strictly monotone
coordinate transformations** of `bivariateStdNormalMeasure ρ`. -/
theorem tendsto_kendallPairSinEstimator_ae_of_map_prodMap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ × ℝ} {R : ℕ → Ω → Bool × Bool}
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : StrictMono h₁) (hh₂ : StrictMono h₂)
    (hmap : P.map (Y 0) = (bivariateStdNormalMeasure ρ).map (Prod.map h₁ h₂))
    (hY : ∀ i, Measurable (Y i)) (hR : ∀ i, Measurable (R i))
    (hindep : iIndepFun (fun i ω ↦ (Y i ω, R i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, R i ω)) (fun ω ↦ (Y 0 ω, R 0 ω)) P P)
    (hobs : 0 < P {ω | R 0 ω = (false, false)}) (hMCAR : R 0 ⟂ᵢ[P] Y 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ kendallPairSinEstimator (fun i ↦ Y i ω) (fun i ↦ R i ω) n)
      atTop (𝓝 ρ) :=
  tendsto_kendallPairSinEstimator_of_tau hρ (by
      rw [hmap, kendallTau_map_prodMap_of_strictMono (bivariateStdNormalMeasure ρ) hh₁ hh₂,
        kendallTau_bivariateStdNormalMeasure hρ])
    hY hR hindep hident hobs hMCAR

/-- **Complete-data strong law for the disjoint-pair rank Kendall sine estimator** on i.i.d.
monotone-transformed bivariate standard normal observations. -/
theorem tendsto_kendallPairSinEstimator_ae_complete {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ × ℝ}
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : StrictMono h₁) (hh₂ : StrictMono h₂)
    (hmap : P.map (Y 0) = (bivariateStdNormalMeasure ρ).map (Prod.map h₁ h₂))
    (hY : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ kendallPairSinEstimator (fun i ↦ Y i ω) (fun _ ↦ (false, false)) n)
      atTop (𝓝 ρ) := by
  let R : ℕ → Ω → Bool × Bool := fun _ _ ↦ (false, false)
  have hR : ∀ i, Measurable (R i) := fun _ ↦ measurable_const
  have hind' : iIndepFun (fun i ω ↦ (Y i ω, R i ω)) P :=
    hindep.comp (fun _ y ↦ (y, (false, false))) fun _ ↦ measurable_id.prodMk measurable_const
  have hident' : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, R i ω)) (fun ω ↦ (Y 0 ω, R 0 ω)) P P :=
    fun i ↦ (hident i).comp (measurable_id.prodMk measurable_const)
  have hobs : 0 < P {ω | R 0 ω = (false, false)} := by simp [R]
  have hMCAR : R 0 ⟂ᵢ[P] Y 0 := indepFun_const_left (false, false) (Y 0)
  exact tendsto_kendallPairSinEstimator_ae_of_map_prodMap hρ hh₁ hh₂ hmap hY hR hind' hident'
    hobs hMCAR

/-- **Non-degenerate MCAR Gaussian Kendall witness** at `ρ = 1 / 2`: exhibits `τ = 1 / 3`,
quadrant probability `Φ₂(0, 0; 1/2) = 1 / 3`, and an i.i.d. product space with nontrivial
missingness probability `1 / 2` where the disjoint-pair rank Kendall sine estimator converges
almost surely to `1 / 2`. -/
theorem exists_gaussianKendall_witness :
    ∃ (P : Measure (ℕ → (ℝ × ℝ) × (Bool × Bool))) (_ : IsProbabilityMeasure P)
      (Y : ℕ → (ℕ → (ℝ × ℝ) × (Bool × Bool)) → ℝ × ℝ)
      (R : ℕ → (ℕ → (ℝ × ℝ) × (Bool × Bool)) → Bool × Bool),
      kendallTau (bivariateStdNormalMeasure (1 / 2)) = 1 / 3 ∧
      bivariateStdNormalCDF 0 0 (1 / 2) = 1 / 3 ∧
      0 < P {ω | R 0 ω = (false, false)} ∧
      P {ω | R 0 ω = (false, false)} < 1 ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ kendallPairSinEstimator (fun i ↦ Y i ω) (fun i ↦ R i ω) n)
        atTop (𝓝 (1 / 2 : ℝ)) := by
  let μR : Measure (Bool × Bool) :=
    (2⁻¹ : ℝ≥0∞) • (Measure.dirac (false, false) + Measure.dirac (true, true))
  have _ : IsProbabilityMeasure μR := ⟨by
    simp only [μR, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let μ₀ : Measure ((ℝ × ℝ) × (Bool × Bool)) := (bivariateStdNormalMeasure (1 / 2)).prod μR
  let P : Measure (ℕ → (ℝ × ℝ) × (Bool × Bool)) := Measure.infinitePi fun _ ↦ μ₀
  let Y : ℕ → (ℕ → (ℝ × ℝ) × (Bool × Bool)) → ℝ × ℝ := fun i ω ↦ (ω i).1
  let R : ℕ → (ℕ → (ℝ × ℝ) × (Bool × Bool)) → Bool × Bool := fun i ω ↦ (ω i).2
  have hpi : ∀ i, Measurable (fun ω : ℕ → (ℝ × ℝ) × (Bool × Bool) ↦ ω i) :=
    fun i ↦ measurable_pi_apply i
  have hY : ∀ i, Measurable (Y i) := fun i ↦ measurable_fst.comp (hpi i)
  have hR : ∀ i, Measurable (R i) := fun i ↦ measurable_snd.comp (hpi i)
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hρ : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have htau : kendallTau (bivariateStdNormalMeasure (1 / 2)) = 1 / 3 := by
    rw [kendallTau_bivariateStdNormalMeasure hρ, harcsin]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hcdf : bivariateStdNormalCDF 0 0 (1 / 2) = 1 / 3 := by
    rw [bivariateStdNormalCDF_zero_zero hρ, harcsin]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hmap0 : P.map (fun ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
  have hP_R0 : P {ω | R 0 ω = (false, false)} = 2⁻¹ := by
    have hpre : {ω : ℕ → (ℝ × ℝ) × (Bool × Bool) | R 0 ω = (false, false)} =
        (fun ω ↦ ω 0) ⁻¹' (Set.univ ×ˢ {(false, false)}) := by
      ext ω; simp [R]
    rw [hpre, ← Measure.map_apply (hpi 0)
        (MeasurableSet.univ.prod (measurableSet_singleton _)), hmap0]
    dsimp only [μ₀]
    rw [Measure.prod_prod, measure_univ, one_mul]
    simp [μR, smul_apply, add_apply]
  have hindep : iIndepFun (fun i ω ↦ (Y i ω, R i ω)) P :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hident : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, R i ω)) (fun ω ↦ (Y 0 ω, R 0 ω)) P P :=
    fun i ↦ ⟨(hpi i).aemeasurable, (hpi 0).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hMCAR : R 0 ⟂ᵢ[P] Y 0 := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hR 0).aemeasurable (hY 0).aemeasurable]
    have h1 : P.map (fun ω ↦ (R 0 ω, Y 0 ω)) = μR.prod (bivariateStdNormalMeasure (1 / 2)) := by
      rw [show (fun ω ↦ (R 0 ω, Y 0 ω)) = Prod.swap ∘ (fun ω ↦ ω 0) from rfl,
        ← Measure.map_map measurable_swap (hpi 0), hmap0]
      dsimp only [μ₀]
      rw [Measure.prod_swap]
    have h2 : P.map (R 0) = μR := by
      rw [show R 0 = Prod.snd ∘ (fun ω ↦ ω 0) from rfl,
        ← Measure.map_map measurable_snd (hpi 0), hmap0]
      dsimp only [μ₀]
      rw [← Measure.snd, Measure.snd_prod]
    have h3 : P.map (Y 0) = bivariateStdNormalMeasure (1 / 2) := by
      rw [show Y 0 = Prod.fst ∘ (fun ω ↦ ω 0) from rfl,
        ← Measure.map_map measurable_fst (hpi 0), hmap0]
      dsimp only [μ₀]
      rw [← Measure.fst, Measure.fst_prod]
    rw [h1, h2, h3]
  have hmap_Y0 : P.map (Y 0) = (bivariateStdNormalMeasure (1 / 2)).map (Prod.map id id) := by
    rw [Prod.map_id, Measure.map_id, show Y 0 = Prod.fst ∘ (fun ω ↦ ω 0) from rfl,
      ← Measure.map_map measurable_fst (hpi 0), hmap0]
    dsimp only [μ₀]
    rw [← Measure.fst, Measure.fst_prod]
  have hslln := tendsto_kendallPairSinEstimator_ae_of_map_prodMap hρ strictMono_id strictMono_id
    hmap_Y0 hY hR hindep hident (by rw [hP_R0]; norm_num) hMCAR
  refine ⟨P, inferInstance, Y, R, htau, hcdf, by rw [hP_R0]; norm_num, ?_, hslln⟩
  rw [hP_R0]
  exact ENNReal.inv_lt_one.mpr (by norm_num)

end ProbabilityTheory

end

end
