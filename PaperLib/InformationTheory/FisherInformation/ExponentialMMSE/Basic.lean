module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Density

/-!
# Total Vector MMSE, Multivariate Exponential Families, and Bayes Kernel Bridge

This module develops the foundational definitions and measure-theoretic identities for Bayesian
estimation in multivariate exponential-family channels:

1. **Total vector MMSE and expected conditional variance**: for a Hilbert-space random element
   `X : Ω → E` and an observation `Y : Ω → F` under `P : Measure Ω`, we define
   `ExponentialMMSE.totalMMSE P X Y := ∫ ω, ‖X ω - P[X | mF.comap Y] ω‖ ^ 2 ∂P` and for a scalar
   random variable `Z : Ω → ℝ` and `X : Ω → G` we define
   `ExponentialMMSE.expectedCondVar P Z X := ∫ ω, (Z ω - P[Z | mG.comap X] ω) ^ 2 ∂P`, proving
   nonnegativity, almost-everywhere invariance, Euclidean coordinate decomposition
   `ExponentialMMSE.totalMMSE_eq_sum_coord`, the law of total variance
   `ExponentialMMSE.variance_eq_expectedCondVar_add_variance_condExp`, and kernel disintegration
   `ExponentialMMSE.expectedCondVar_compProd` and
   `ExponentialMMSE.expectedCondVar_eq_integral_variance_of_hasLaw`.
2. **Multivariate exponential-family channels**: for dimensions `k, d : ℕ`, support set
   `Yset : Set (EuclideanSpace ℝ (Fin k))`, base weight `h`, sufficient statistic `T`, log-partition
   function `φ`, and prior `PX`, we define the conditional density
   `ExponentialMMSE.expFamilyCondPDF`, tilted partition function
   `ExponentialMMSE.expFamilyPartition`, marginal observation density
   `ExponentialMMSE.expFamilyMarginalPDF`, Bayes posterior expectation
   `ExponentialMMSE.expFamilyPosteriorMean`, and information density
   `ExponentialMMSE.expFamilyInfoDensity`, along with their positivity and algebraic identities.
3. **Bayes / product-kernel bridge**: we construct the conditional observation measure
   `ExponentialMMSE.expFamilyCondMeasure` and measurable transition kernel
   `ExponentialMMSE.expFamilyKernel`, and prove that under a joint law `PX ⊗ₘ κ` matching
   `expFamilyCondMeasure`, the observation `Y` admits Lebesgue density
   `ENNReal.ofReal ∘ expFamilyMarginalPDF PX Yset h T φ` (`ExponentialMMSE.hasPDF_expFamily_snd`,
   `ExponentialMMSE.pdf_expFamily_snd_ae_eq`), the conditional expectation `P[X | comap Y]` agrees
   almost surely with `expFamilyPosteriorMean PX T φ ∘ Y`
   (`ExponentialMMSE.condExp_expFamily_posteriorMean_ae_eq`), and the log Radon–Nikodym
   derivative of the joint law against the product of marginals agrees almost surely with
   `expFamilyInfoDensity PX Yset h T φ X Y` (`ExponentialMMSE.rnDeriv_expFamily_ae_eq`,
   `ExponentialMMSE.log_rnDeriv_expFamily_ae_eq`).
4. **Multivariate Gaussian channel benchmark**: we verify that the additive isotropic Gaussian
   location channel on `EuclideanSpace ℝ (Fin k)` instantiates `ExponentialMMSE.expFamilyKernel`
   as a genuine Markov kernel satisfying all Bayes and Radon–Nikodym bridge hypotheses.

## Main declarations

All public declarations live in `PaperLib.InformationTheory.ExponentialMMSE`:

- `totalMMSE`, `totalMMSE_def`, `totalMMSE_nonneg`, `totalMMSE_congr_ae`,
  `totalMMSE_eq_sum_coord`: total vector minimum mean-square error and its Euclidean coordinate
  decomposition.
- `expectedCondVar`, `expectedCondVar_def`, `expectedCondVar_nonneg`,
  `expectedCondVar_congr_ae`, `variance_eq_expectedCondVar_add_variance_condExp`,
  `expectedCondVar_compProd`, `expectedCondVar_eq_integral_variance_of_hasLaw`: expected conditional
  variance, law of total variance, and Markov-kernel disintegration.
- `expFamilyCondPDF`, `expFamilyPartition`, `expFamilyMarginalPDF`, `expFamilyPosteriorMean`,
  `expFamilyInfoDensity`: multivariate exponential-family channel quantities.
- `expFamilyCondMeasure`, `expFamilyKernel`, `isMarkovKernel_expFamilyKernel`,
  `hasPDF_expFamily_snd`, `pdf_expFamily_snd_ae_eq`, `condExp_expFamily_posteriorMean_ae_eq`,
  `rnDeriv_expFamily_ae_eq`, `log_rnDeriv_expFamily_ae_eq`:
  measure-theoretic Bayes and Radon–Nikodym bridge for exponential-family product laws.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.InformationTheory.ExponentialMMSE

/-! ### 1. Total Vector MMSE and Expected Conditional Variance -/

section MMSEAndCondVar

/-- Total minimum mean-square error `𝔼[‖X - 𝔼[X | σ(Y)]‖²]` of estimating a normed-space random
element `X : Ω → E` from an observation `Y : Ω → F` under `P : Measure Ω`. -/
def totalMMSE {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [mF : MeasurableSpace F] (X : Ω → E) (Y : Ω → F) : ℝ :=
  ∫ ω, ‖X ω - P[X | mF.comap Y] ω‖ ^ 2 ∂P

/-- Definitional unfolding of `totalMMSE`. -/
lemma totalMMSE_def {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [mF : MeasurableSpace F] (X : Ω → E) (Y : Ω → F) :
    totalMMSE P X Y = ∫ ω, ‖X ω - P[X | mF.comap Y] ω‖ ^ 2 ∂P := by rfl

/-- Nonnegativity of `totalMMSE`. -/
theorem totalMMSE_nonneg {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [mF : MeasurableSpace F] (X : Ω → E) (Y : Ω → F) :
    0 ≤ totalMMSE P X Y :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Almost-everywhere invariance of `totalMMSE` under modification of the target random element
`X`. -/
theorem totalMMSE_congr_ae {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [mF : MeasurableSpace F] {X X' : Ω → E} (hX : X =ᵐ[P] X') (Y : Ω → F) :
    totalMMSE P X Y = totalMMSE P X' Y := by
  refine integral_congr_ae ?_
  filter_upwards [hX, condExp_congr_ae (m := mF.comap Y) hX] with ω hω hce
  rw [hω, hce]

/-- Coordinate decomposition of `totalMMSE` for a square-integrable `EuclideanSpace ℝ (Fin d)`
random vector: the total vector MMSE equals the sum of the per-coordinate scalar MMSEs. -/
theorem totalMMSE_eq_sum_coord {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [mF : MeasurableSpace F] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) {Y : Ω → F} :
    totalMMSE P X Y =
      ∑ i : Fin d, ∫ ω, (X ω i - P[fun ω' ↦ X ω' i | mF.comap Y] ω) ^ 2 ∂P := by
  have hX1 : Integrable X P := hX.integrable one_le_two
  have hcomm : ∀ i : Fin d,
      (fun ω ↦ (P[X | mF.comap Y] ω) i) =ᵐ[P] P[fun ω' ↦ X ω' i | mF.comap Y] := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).comp_condExp_comm hX1
  have hint : ∀ i : Fin d,
      Integrable (fun ω ↦ (X ω i - (P[X | mF.comap Y] ω) i) ^ 2) P := by
    intro i
    have hXi : MemLp (fun ω ↦ X ω i) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).comp_memLp' hX
    have hdiff : MemLp (fun ω ↦ X ω i - P[fun ω' ↦ X ω' i | mF.comap Y] ω) 2 P :=
      hXi.sub (hXi.condExp one_le_two)
    refine hdiff.integrable_sq.congr ?_
    filter_upwards [hcomm i] with ω hω
    simp [hω]
  rw [totalMMSE_def]
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [hcomm i] with ω hω
  simp [hω]

/-- Expected conditional variance `𝔼[(Z - 𝔼[Z | σ(X)])²]` of a real-valued random variable
`Z : Ω → ℝ` given `X : Ω → G` under `P : Measure Ω`. -/
def expectedCondVar {Ω G : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [mG : MeasurableSpace G] (Z : Ω → ℝ) (X : Ω → G) : ℝ :=
  ∫ ω, (Z ω - P[Z | mG.comap X] ω) ^ 2 ∂P

/-- Definitional unfolding of `expectedCondVar`. -/
lemma expectedCondVar_def {Ω G : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [mG : MeasurableSpace G] (Z : Ω → ℝ) (X : Ω → G) :
    expectedCondVar P Z X = ∫ ω, (Z ω - P[Z | mG.comap X] ω) ^ 2 ∂P := by rfl

/-- Nonnegativity of `expectedCondVar`. -/
theorem expectedCondVar_nonneg {Ω G : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [mG : MeasurableSpace G] (Z : Ω → ℝ) (X : Ω → G) :
    0 ≤ expectedCondVar P Z X :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Almost-everywhere invariance of `expectedCondVar` under modification of `Z`. -/
theorem expectedCondVar_congr_ae {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [mG : MeasurableSpace G] {Z Z' : Ω → ℝ} (hZ : Z =ᵐ[P] Z') (X : Ω → G) :
    expectedCondVar P Z X = expectedCondVar P Z' X := by
  refine integral_congr_ae ?_
  filter_upwards [hZ, condExp_congr_ae (m := mG.comap X) hZ] with ω hω hce
  rw [hω, hce]

/-- **Law of total variance**: for a square-integrable real random variable `Z` on a probability
space `(Ω, P)` and a measurable map `X : Ω → G`,
`Var(Z) = 𝔼[Var(Z | X)] + Var(𝔼[Z | σ(X)])`. -/
theorem variance_eq_expectedCondVar_add_variance_condExp {Ω G : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [mG : MeasurableSpace G]
    {Z : Ω → ℝ} {X : Ω → G} (hmX : Measurable X) (hZ : MemLp Z 2 P) :
    ProbabilityTheory.variance Z P =
      expectedCondVar P Z X + ProbabilityTheory.variance (P[Z | mG.comap X]) P := by
  have hltv := ProbabilityTheory.integral_condVar_add_variance_condExp hmX.comap_le hZ
  rw [← hltv]
  congr 1
  change ∫ ω, P[(Z - P[Z | mG.comap X]) ^ 2 | mG.comap X] ω ∂P = expectedCondVar P Z X
  rw [integral_condExp hmX.comap_le, expectedCondVar_def]
  rfl

private lemma condExp_compProd_fst {E₁ E₂ : Type*} [m₁ : MeasurableSpace E₁]
    [m₂ : MeasurableSpace E₂] (PX : Measure E₁) [IsProbabilityMeasure PX]
    (κ : ProbabilityTheory.Kernel E₁ E₂) [ProbabilityTheory.IsMarkovKernel κ]
    {f : E₁ × E₂ → ℝ} (hf : Integrable f (PX ⊗ₘ κ)) :
    (PX ⊗ₘ κ)[f | m₁.comap Prod.fst] =ᵐ[PX ⊗ₘ κ] fun p ↦ ∫ y, f (p.1, y) ∂(κ p.1) := by
  let f₀ : E₁ × E₂ → ℝ := hf.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : f =ᵐ[PX ⊗ₘ κ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  let g₀ : E₁ → ℝ := fun x ↦ ∫ y, f₀ (x, y) ∂(κ x)
  have hg₀_sm : StronglyMeasurable g₀ := hf₀_sm.integral_kernel_prod_right'
  have hfst : (PX ⊗ₘ κ).map Prod.fst = PX := Measure.fst_compProd (μ := PX) (κ := κ)
  have hg₀_ae : (fun p : E₁ × E₂ ↦ ∫ y, f (p.1, y) ∂(κ p.1)) =ᵐ[PX ⊗ₘ κ] fun p ↦ g₀ p.1 := by
    have hxy : ∀ᵐ x ∂PX, (fun y ↦ f (x, y)) =ᵐ[κ x] (fun y ↦ f₀ (x, y)) :=
      Measure.ae_ae_of_ae_compProd hf₀_ae
    have hx_eq : (fun x ↦ ∫ y, f (x, y) ∂(κ x)) =ᵐ[PX] g₀ := by
      filter_upwards [hxy] with x hx using integral_congr_ae hx
    rw [← hfst] at hx_eq
    exact ae_of_ae_map measurable_fst.aemeasurable hx_eq
  have hg₀_int_PX : Integrable g₀ PX := by
    have hf₀_int : Integrable f₀ (PX ⊗ₘ κ) := hf.congr hf₀_ae
    have h_int_norm : Integrable (fun x ↦ ∫ y, ‖f₀ (x, y)‖ ∂(κ x)) PX :=
      ((Measure.integrable_compProd_iff hf₀_sm.aestronglyMeasurable).mp hf₀_int).2
    refine h_int_norm.mono' hg₀_sm.aestronglyMeasurable (ae_of_all PX fun x ↦ ?_)
    exact norm_integral_le_integral_norm _
  let g_prod : E₁ × E₂ → ℝ := fun p ↦ g₀ p.1
  have hg₀_int : Integrable g_prod (PX ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff (f := g_prod)
      (hg₀_sm.comp_measurable measurable_fst).aestronglyMeasurable]
    refine ⟨ae_of_all PX fun x ↦ integrable_const (g₀ x), ?_⟩
    simpa [g_prod, integral_const, probReal_univ, one_smul] using hg₀_int_PX.norm
  refine Filter.EventuallyEq.trans ?_ hg₀_ae.symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hf
    (fun s _ _ ↦ hg₀_int.integrableOn) (fun s hs _ ↦ ?_)
    (hg₀_sm.comp_measurable (comap_measurable Prod.fst)).aestronglyMeasurable).symm
  obtain ⟨A, hA, rfl⟩ := hs
  have hpre : (Prod.fst : E₁ × E₂ → E₁) ⁻¹' A = A ×ˢ (Set.univ : Set E₂) := by
    ext ⟨x, y⟩; simp
  rw [hpre, Measure.setIntegral_compProd hA MeasurableSet.univ
      (hg₀_int.integrableOn.mono_set (Set.subset_univ _)),
    Measure.setIntegral_compProd hA MeasurableSet.univ
      (hf.integrableOn.mono_set (Set.subset_univ _))]
  refine setIntegral_congr_ae hA ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd hf₀_ae] with x hx _
  simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul, g_prod, g₀]
  exact (integral_congr_ae hx).symm

/-- Disintegration of expected conditional variance along a Markov kernel: for a probability
measure `PX`, a Markov kernel `κ`, and `f ∈ L²(PX ⊗ₘ κ)`, the expected conditional variance of
`f` given the first coordinate equals `∫ x, Var_{κ x}(f(x, ·)) dPX(x)`. -/
theorem expectedCondVar_compProd {E₁ E₂ : Type*} [m₁ : MeasurableSpace E₁] [MeasurableSpace E₂]
    (PX : Measure E₁) [IsProbabilityMeasure PX] (κ : ProbabilityTheory.Kernel E₁ E₂)
    [ProbabilityTheory.IsMarkovKernel κ] {f : E₁ × E₂ → ℝ} (hf : MemLp f 2 (PX ⊗ₘ κ)) :
    expectedCondVar (PX ⊗ₘ κ) f Prod.fst =
      ∫ x, ProbabilityTheory.variance (fun y ↦ f (x, y)) (κ x) ∂PX := by
  have hf1 : Integrable f (PX ⊗ₘ κ) := hf.integrable one_le_two
  have hce : (PX ⊗ₘ κ)[f | m₁.comap Prod.fst] =ᵐ[PX ⊗ₘ κ]
      fun p ↦ ∫ y, f (p.1, y) ∂(κ p.1) := condExp_compProd_fst PX κ hf1
  have hsq_int : Integrable (fun p : E₁ × E₂ ↦ (f p - ∫ y, f (p.1, y) ∂(κ p.1)) ^ 2)
      (PX ⊗ₘ κ) := by
    have hdiff : MemLp (fun p : E₁ × E₂ ↦ f p - (PX ⊗ₘ κ)[f | m₁.comap Prod.fst] p)
        2 (PX ⊗ₘ κ) := hf.sub (hf.condExp one_le_two)
    refine hdiff.integrable_sq.congr ?_
    filter_upwards [hce] with p hp
    rw [hp]
  rw [expectedCondVar_def]
  calc
    ∫ p, (f p - (PX ⊗ₘ κ)[f | m₁.comap Prod.fst] p) ^ 2 ∂(PX ⊗ₘ κ)
    _ = ∫ p, (f p - ∫ y, f (p.1, y) ∂(κ p.1)) ^ 2 ∂(PX ⊗ₘ κ) := by
      refine integral_congr_ae ?_
      filter_upwards [hce] with p hp
      rw [hp]
    _ = ∫ x, (∫ y, (f (x, y) - ∫ y', f (x, y') ∂(κ x)) ^ 2 ∂(κ x)) ∂PX :=
      Measure.integral_compProd hsq_int
    _ = ∫ x, ProbabilityTheory.variance (fun y ↦ f (x, y)) (κ x) ∂PX := by
      refine integral_congr_ae ?_
      filter_upwards [hf.aestronglyMeasurable.compProd_mk_left] with x hx
      exact (ProbabilityTheory.variance_eq_integral hx.aemeasurable).symm

/-- Random-vector disintegration of expected conditional variance: if `(X, Y)` has joint law
`PX ⊗ₘ κ` under `P` with `X` measurable and `f ∈ L²(PX ⊗ₘ κ)`, then
`𝔼[Var(f(X, Y) | X)] = ∫ x, Var_{κ x}(f(x, ·)) dPX(x)`. -/
theorem expectedCondVar_eq_integral_variance_of_hasLaw {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [m₁ : MeasurableSpace E₁] [MeasurableSpace E₂]
    {PX : Measure E₁} [IsProbabilityMeasure PX] {κ : ProbabilityTheory.Kernel E₁ E₂}
    [ProbabilityTheory.IsMarkovKernel κ] {X : Ω → E₁} {Y : Ω → E₂}
    (hX : Measurable X) (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (PX ⊗ₘ κ) P)
    {f : E₁ × E₂ → ℝ} (hf : MemLp f 2 (PX ⊗ₘ κ)) :
    expectedCondVar P (fun ω ↦ f (X ω, Y ω)) X =
      ∫ x, ProbabilityTheory.variance (fun y ↦ f (x, y)) (κ x) ∂PX := by
  have hP_prob : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  let φ : Ω → E₁ × E₂ := fun ω ↦ (X ω, Y ω)
  let φ₀ : Ω → E₁ × E₂ := hXY.aemeasurable.mk φ
  have hφ₀_meas : Measurable φ₀ := hXY.aemeasurable.measurable_mk
  have hφ₀_ae : φ =ᵐ[P] φ₀ := hXY.aemeasurable.ae_eq_mk
  have hmap_φ₀ : P.map φ₀ = PX ⊗ₘ κ := by
    rw [← Measure.map_congr hφ₀_ae, hXY.map_eq]
  have hf1 : Integrable f (PX ⊗ₘ κ) := hf.integrable one_le_two
  let f₀ : E₁ × E₂ → ℝ := hf1.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf1.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : f =ᵐ[PX ⊗ₘ κ] f₀ := hf1.aestronglyMeasurable.ae_eq_mk
  let g₀ : E₁ → ℝ := fun x ↦ ∫ y, f₀ (x, y) ∂(κ x)
  have hg₀_sm : StronglyMeasurable g₀ := hf₀_sm.integral_kernel_prod_right'
  have hfst : (PX ⊗ₘ κ).map Prod.fst = PX := Measure.fst_compProd (μ := PX) (κ := κ)
  have hPX_eq : P.map X = PX := by
    have hcomp : X = Prod.fst ∘ φ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY.aemeasurable,
      hXY.map_eq, hfst]
  have hg₀_int_PX : Integrable g₀ PX := by
    have hf₀_int : Integrable f₀ (PX ⊗ₘ κ) := hf1.congr hf₀_ae
    have h_int_norm : Integrable (fun x ↦ ∫ y, ‖f₀ (x, y)‖ ∂(κ x)) PX :=
      ((Measure.integrable_compProd_iff hf₀_sm.aestronglyMeasurable).mp hf₀_int).2
    refine h_int_norm.mono' hg₀_sm.aestronglyMeasurable (ae_of_all PX fun x ↦ ?_)
    exact norm_integral_le_integral_norm _
  have hg₀X_int : Integrable (fun ω ↦ g₀ (X ω)) P := by
    rw [← Function.comp_def, ← integrable_map_measure hg₀_sm.aestronglyMeasurable hX.aemeasurable,
      hPX_eq]
    exact hg₀_int_PX
  have hfφ_int : Integrable (fun ω ↦ f (X ω, Y ω)) P := hXY.integrable_comp hf1
  have hce_P : P[fun ω ↦ f (X ω, Y ω) | m₁.comap X] =ᵐ[P] fun ω ↦ g₀ (X ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hfφ_int
      (fun s _ _ ↦ hg₀X_int.integrableOn) (fun s hs _ ↦ ?_)
      (hg₀_sm.comp_measurable (comap_measurable X)).aestronglyMeasurable).symm
    obtain ⟨A, hA, rfl⟩ := hs
    have hL : ∫ ω in X ⁻¹' A, g₀ (X ω) ∂P = ∫ x in A, g₀ x ∂PX := by
      rw [← integral_indicator (hX hA)]
      have hind_eq : (X ⁻¹' A).indicator (fun ω' ↦ g₀ (X ω')) = (A.indicator g₀) ∘ X := by
        ext ω
        by_cases hmem : X ω ∈ A <;> simp [hmem]
      rw [hind_eq, (hasLaw_map hX.aemeasurable).integral_comp
        (hg₀_sm.indicator hA).aestronglyMeasurable, hPX_eq, integral_indicator hA]
    have hR : ∫ ω in X ⁻¹' A, f (X ω, Y ω) ∂P = ∫ x in A, g₀ x ∂PX := by
      have hfb' : ∀ᵐ p ∂(P.map φ₀), f p = f₀ p := hmap_φ₀.symm ▸ hf₀_ae
      have hfb : (fun ω ↦ f (φ₀ ω)) =ᵐ[P] fun ω ↦ f₀ (φ₀ ω) :=
        ae_of_ae_map hφ₀_meas.aemeasurable hfb'
      have h1 : (fun ω ↦ f (φ ω)) =ᵐ[P] fun ω ↦ f₀ (φ₀ ω) :=
        (hφ₀_ae.fun_comp f).trans hfb
      have h_ae_ind : (X ⁻¹' A).indicator (fun ω ↦ f (φ ω)) =ᵐ[P]
          (φ₀ ⁻¹' (Prod.fst ⁻¹' A)).indicator (fun ω ↦ f₀ (φ₀ ω)) := by
        filter_upwards [hφ₀_ae, h1] with ω hω1 hω2
        have hmem : ω ∈ X ⁻¹' A ↔ ω ∈ φ₀ ⁻¹' (Prod.fst ⁻¹' A) := by
          simp only [Set.mem_preimage]
          have hfst' : (φ ω).1 = (φ₀ ω).1 := congrArg Prod.fst hω1
          simpa [φ] using congrArg (· ∈ A) hfst'
        by_cases hmemL : ω ∈ X ⁻¹' A
        · have hmemR : ω ∈ φ₀ ⁻¹' (Prod.fst ⁻¹' A) := hmem.mp hmemL
          simp [hmemL, hmemR, hω2]
        · have hmemR : ω ∉ φ₀ ⁻¹' (Prod.fst ⁻¹' A) := fun h ↦ hmemL (hmem.mpr h)
          simp [hmemL, hmemR]
      rw [← integral_indicator (hX hA), integral_congr_ae h_ae_ind]
      have hind_eq : (φ₀ ⁻¹' (Prod.fst ⁻¹' A)).indicator (fun ω ↦ f₀ (φ₀ ω)) =
          ((Prod.fst ⁻¹' A).indicator f₀) ∘ φ₀ := by
        ext ω
        by_cases hmem : φ₀ ω ∈ Prod.fst ⁻¹' A <;> simp [hmem]
      rw [hind_eq, (hasLaw_map hφ₀_meas.aemeasurable).integral_comp
        (hf₀_sm.indicator (hA.preimage measurable_fst)).aestronglyMeasurable,
        hmap_φ₀, integral_indicator (hA.preimage measurable_fst)]
      have hpre : (Prod.fst : E₁ × E₂ → E₁) ⁻¹' A = A ×ˢ (Set.univ : Set E₂) := by
        ext ⟨x, y⟩; simp
      rw [hpre, Measure.setIntegral_compProd hA MeasurableSet.univ
        ((hf1.congr hf₀_ae).integrableOn.mono_set (Set.subset_univ _))]
      simp [g₀]
    rw [hL, hR]
  have hsq_ae : (fun ω ↦ (f (X ω, Y ω) - P[fun ω' ↦ f (X ω', Y ω') | m₁.comap X] ω) ^ 2) =ᵐ[P]
      fun ω ↦ (f₀ (φ₀ ω) - g₀ (φ₀ ω).1) ^ 2 := by
    have hfb' : ∀ᵐ p ∂(P.map φ₀), f p = f₀ p := hmap_φ₀.symm ▸ hf₀_ae
    have hfb : (fun ω ↦ f (φ₀ ω)) =ᵐ[P] fun ω ↦ f₀ (φ₀ ω) :=
      ae_of_ae_map hφ₀_meas.aemeasurable hfb'
    have h1 : (fun ω ↦ f (φ ω)) =ᵐ[P] fun ω ↦ f₀ (φ₀ ω) :=
      (hφ₀_ae.fun_comp f).trans hfb
    filter_upwards [hce_P, hφ₀_ae, h1] with ω hce hφ hf_eq
    have hfst' : g₀ (X ω) = g₀ (φ₀ ω).1 := congrArg (fun p : E₁ × E₂ ↦ g₀ p.1) hφ
    change (f (φ ω) - P[fun ω' ↦ f (X ω', Y ω') | m₁.comap X] ω) ^ 2 =
      (f₀ (φ₀ ω) - g₀ (φ₀ ω).1) ^ 2
    rw [hce, hf_eq, hfst']
  have hsq_sm : StronglyMeasurable (fun p : E₁ × E₂ ↦ (f₀ p - g₀ p.1) ^ 2) :=
    (hf₀_sm.sub (hg₀_sm.comp_measurable measurable_fst)).pow 2
  rw [expectedCondVar_def, integral_congr_ae hsq_ae]
  change ∫ ω, (fun p : E₁ × E₂ ↦ (f₀ p - g₀ p.1) ^ 2) (φ₀ ω) ∂P =
    ∫ x, ProbabilityTheory.variance (fun y ↦ f (x, y)) (κ x) ∂PX
  rw [← integral_map hφ₀_meas.aemeasurable hsq_sm.aestronglyMeasurable, hmap_φ₀]
  have h_eq_prod : (fun p : E₁ × E₂ ↦ (f₀ p - g₀ p.1) ^ 2) =ᵐ[PX ⊗ₘ κ]
      fun p ↦ (f p - ∫ y, f (p.1, y) ∂(κ p.1)) ^ 2 := by
    have hxy : ∀ᵐ x ∂PX, (fun y ↦ f (x, y)) =ᵐ[κ x] (fun y ↦ f₀ (x, y)) :=
      Measure.ae_ae_of_ae_compProd hf₀_ae
    have hx_eq : (fun x ↦ ∫ y, f (x, y) ∂(κ x)) =ᵐ[PX] g₀ := by
      filter_upwards [hxy] with x hx using integral_congr_ae hx
    rw [← hfst] at hx_eq
    have hp_eq : (fun p : E₁ × E₂ ↦ ∫ y, f (p.1, y) ∂(κ p.1)) =ᵐ[PX ⊗ₘ κ] fun p ↦ g₀ p.1 :=
      ae_of_ae_map measurable_fst.aemeasurable hx_eq
    filter_upwards [hf₀_ae, hp_eq] with p hp1 hp2
    rw [hp1, hp2]
  rw [integral_congr_ae h_eq_prod]
  have hce_prod : (PX ⊗ₘ κ)[f | m₁.comap Prod.fst] =ᵐ[PX ⊗ₘ κ]
      fun p ↦ ∫ y, f (p.1, y) ∂(κ p.1) := condExp_compProd_fst PX κ hf1
  rw [← expectedCondVar_compProd PX κ hf, expectedCondVar_def]
  refine integral_congr_ae ?_
  filter_upwards [hce_prod] with p hp
  rw [hp]

end MMSEAndCondVar

/-! ### 2. Multivariate Exponential Families -/

section ExponentialFamily

/-- Exponential-family conditional density
`f_{Y | X}(y | x) = 1_{Yset}(y) h(y) exp(⟪x, T(y)⟫ - φ(x))`. -/
def expFamilyCondPDF {k d : ℕ} (Yset : Set (EuclideanSpace ℝ (Fin k)))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Yset.indicator (fun z ↦ h z * Real.exp (⟪x, T z⟫ - φ x)) y

/-- Definitional unfolding of `expFamilyCondPDF`. -/
lemma expFamilyCondPDF_def {k d : ℕ} (Yset : Set (EuclideanSpace ℝ (Fin k)))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) :
    expFamilyCondPDF Yset h T φ x y =
      Yset.indicator (fun z ↦ h z * Real.exp (⟪x, T z⟫ - φ x)) y := by rfl

/-- Evaluation of `expFamilyCondPDF` inside the support set `Yset`. -/
@[simp, grind =]
lemma expFamilyCondPDF_of_mem {k d : ℕ} {Yset : Set (EuclideanSpace ℝ (Fin k))}
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin k)} (hy : y ∈ Yset) :
    expFamilyCondPDF Yset h T φ x y = h y * Real.exp (⟪x, T y⟫ - φ x) :=
  Set.indicator_of_mem hy _

/-- Evaluation of `expFamilyCondPDF` outside the support set `Yset`. -/
@[simp, grind =]
lemma expFamilyCondPDF_of_notMem {k d : ℕ} {Yset : Set (EuclideanSpace ℝ (Fin k))}
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin k)} (hy : y ∉ Yset) :
    expFamilyCondPDF Yset h T φ x y = 0 :=
  Set.indicator_of_notMem hy _

/-- Nonnegativity of `expFamilyCondPDF` when `h` is nonnegative on `Yset`. -/
@[simp]
lemma expFamilyCondPDF_nonneg {k d : ℕ} (Yset : Set (EuclideanSpace ℝ (Fin k)))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : ∀ y ∈ Yset, 0 ≤ h y)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) :
    0 ≤ expFamilyCondPDF Yset h T φ x y :=
  Set.indicator_nonneg (fun z hz ↦ mul_nonneg (hh z hz) (Real.exp_pos _).le) y

/-- Tilted partition function `Z(y) = ∫ x, exp(⟪x, T(y)⟫ - φ(x)) dPX(x)` of a multivariate
exponential family with prior `PX`. -/
def expFamilyPartition {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ x, Real.exp (⟪x, T y⟫ - φ x) ∂PX

/-- Definitional unfolding of `expFamilyPartition`. -/
lemma expFamilyPartition_def {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    expFamilyPartition PX T φ y = ∫ x, Real.exp (⟪x, T y⟫ - φ x) ∂PX := by rfl

/-- Nonnegativity of `expFamilyPartition`. -/
theorem expFamilyPartition_nonneg {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    0 ≤ expFamilyPartition PX T φ y :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Strict positivity of `expFamilyPartition` under a probability prior and integrability of the
exponential tilt. -/
theorem expFamilyPartition_pos {k d : ℕ} {PX : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure PX]
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin k)}
    (hint : Integrable (fun x ↦ Real.exp (⟪x, T y⟫ - φ x)) PX) :
    0 < expFamilyPartition PX T φ y := by
  rw [expFamilyPartition_def,
    integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun x ↦ Real.exp (⟪x, T y⟫ - φ x)) = Set.univ := by
    ext x
    simp [(Real.exp_pos _).ne']
  simp [hsupp]

/-- Marginal observation density `f_Y(y) = ∫ x, f_{Y | X}(y | x) dPX(x)` of a multivariate
exponential family with prior `PX`. -/
def expFamilyMarginalPDF {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (Yset : Set (EuclideanSpace ℝ (Fin k))) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ x, expFamilyCondPDF Yset h T φ x y ∂PX

/-- Definitional unfolding of `expFamilyMarginalPDF`. -/
lemma expFamilyMarginalPDF_def {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (Yset : Set (EuclideanSpace ℝ (Fin k))) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    expFamilyMarginalPDF PX Yset h T φ y = ∫ x, expFamilyCondPDF Yset h T φ x y ∂PX := by rfl

/-- Factorization of `expFamilyMarginalPDF` into the base weight `h` and `expFamilyPartition`. -/
theorem expFamilyMarginalPDF_eq {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (Yset : Set (EuclideanSpace ℝ (Fin k))) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    expFamilyMarginalPDF PX Yset h T φ y =
      Yset.indicator (fun z ↦ h z * expFamilyPartition PX T φ z) y := by
  by_cases hy : y ∈ Yset
  · simp [expFamilyMarginalPDF_def, expFamilyPartition_def, hy, integral_const_mul]
  · simp [expFamilyMarginalPDF_def, hy]

/-- Nonnegativity of `expFamilyMarginalPDF` when `h` is nonnegative on `Yset`. -/
theorem expFamilyMarginalPDF_nonneg {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    (hh : ∀ y ∈ Yset, 0 ≤ h y)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    0 ≤ expFamilyMarginalPDF PX Yset h T φ y :=
  integral_nonneg fun x ↦ expFamilyCondPDF_nonneg Yset hh T φ x y

/-- Strict positivity of `expFamilyMarginalPDF` at `y ∈ Yset` when `0 < h y` and the exponential
tilt is `PX`-integrable. -/
theorem expFamilyMarginalPDF_pos {k d : ℕ} {PX : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure PX] {Yset : Set (EuclideanSpace ℝ (Fin k))}
    {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin k)}
    (hy : y ∈ Yset) (hhy : 0 < h y)
    (hint : Integrable (fun x ↦ Real.exp (⟪x, T y⟫ - φ x)) PX) :
    0 < expFamilyMarginalPDF PX Yset h T φ y := by
  rw [expFamilyMarginalPDF_eq, Set.indicator_of_mem hy]
  exact mul_pos hhy (expFamilyPartition_pos hint)

/-- Bayes posterior expectation `x̂(y) = Z(y)⁻¹ • ∫ x, exp(⟪x, T(y)⟫ - φ(x)) • x dPX(x)` of a
multivariate exponential family with prior `PX`. -/
def expFamilyPosteriorMean {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin d) :=
  (expFamilyPartition PX T φ y)⁻¹ • ∫ x, Real.exp (⟪x, T y⟫ - φ x) • x ∂PX

/-- Definitional unfolding of `expFamilyPosteriorMean`. -/
lemma expFamilyPosteriorMean_def {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    expFamilyPosteriorMean PX T φ y =
      (expFamilyPartition PX T φ y)⁻¹ • ∫ x, Real.exp (⟪x, T y⟫ - φ x) • x ∂PX := by rfl

/-- Information density `ι_{P_{XY}}(x; y) = log (f_{Y | X}(y | x) / f_Y(y))` of a multivariate
exponential family with prior `PX`. -/
def expFamilyInfoDensity {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (Yset : Set (EuclideanSpace ℝ (Fin k))) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.log (expFamilyCondPDF Yset h T φ x y / expFamilyMarginalPDF PX Yset h T φ y)

/-- Definitional unfolding of `expFamilyInfoDensity`. -/
lemma expFamilyInfoDensity_def {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (Yset : Set (EuclideanSpace ℝ (Fin k))) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) :
    expFamilyInfoDensity PX Yset h T φ x y =
      Real.log (expFamilyCondPDF Yset h T φ x y / expFamilyMarginalPDF PX Yset h T φ y) := by rfl

/-- Cancellation of the base weight `h(y)` in `expFamilyInfoDensity` when `y ∈ Yset`, `0 < h(y)`,
and `0 < Z(y)`. -/
theorem expFamilyInfoDensity_eq_of_pos {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin k)}
    (hy : y ∈ Yset) (hhy : 0 < h y) (hZ : 0 < expFamilyPartition PX T φ y) :
    expFamilyInfoDensity PX Yset h T φ x y =
      ⟪x, T y⟫ - φ x - Real.log (expFamilyPartition PX T φ y) := by
  rw [expFamilyInfoDensity_def, expFamilyCondPDF_of_mem _ _ _ _ hy,
    expFamilyMarginalPDF_eq, Set.indicator_of_mem hy,
    mul_div_mul_left _ _ hhy.ne',
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

end ExponentialFamily

/-! ### 3. Bayes / Product-Kernel Bridge -/

section KernelBridge

/-- Conditional observation measure `volume.withDensity (fun y ↦ ENNReal.ofReal (f_{Y|X}(y|x)))`
associated to a multivariate exponential family at parameter `x`. -/
def expFamilyCondMeasure {k d : ℕ} (Yset : Set (EuclideanSpace ℝ (Fin k)))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin k)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y)

/-- Definitional unfolding of `expFamilyCondMeasure`. -/
lemma expFamilyCondMeasure_def {k d : ℕ} (Yset : Set (EuclideanSpace ℝ (Fin k)))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    expFamilyCondMeasure Yset h T φ x =
      volume.withDensity fun y ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y) := by rfl

/-- Measurable transition kernel `x ↦ expFamilyCondMeasure Yset h T φ x` when the conditional
density is jointly measurable. -/
def expFamilyKernel {k d : ℕ} (Yset : Set (EuclideanSpace ℝ (Fin k)))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ))) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k)) where
  toFun := expFamilyCondMeasure Yset h T φ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [expFamilyCondMeasure, withDensity_apply _ hs]
    have hm_enn : Measurable
        (Function.uncurry fun x y ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y)) :=
      hm.ennreal_ofReal
    exact hm_enn.setLIntegral_kernel_prod_right
      (κ := ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d)) volume) hs

/-- Pointwise evaluation of `expFamilyKernel`. -/
@[simp, grind =]
lemma expFamilyKernel_apply {k d : ℕ} (Yset : Set (EuclideanSpace ℝ (Fin k)))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (x : EuclideanSpace ℝ (Fin d)) :
    expFamilyKernel Yset h T φ hm x = expFamilyCondMeasure Yset h T φ x := by rfl

/-- `expFamilyKernel` is a Markov kernel whenever each conditional density integrates to `1`
against Lebesgue measure. -/
theorem isMarkovKernel_expFamilyKernel {k d : ℕ} (Yset : Set (EuclideanSpace ℝ (Fin k)))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hone : ∀ x, ∫⁻ y, ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y) ∂volume = 1) :
    ProbabilityTheory.IsMarkovKernel (expFamilyKernel Yset h T φ hm) where
  isProbabilityMeasure x := ⟨by
    rw [expFamilyKernel_apply, expFamilyCondMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hone x⟩

private lemma stronglyMeasurable_expFamilyMarginalPDF {k d : ℕ}
    (PX : Measure (EuclideanSpace ℝ (Fin d))) [SFinite PX]
    (Yset : Set (EuclideanSpace ℝ (Fin k)))
    (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ))) :
    StronglyMeasurable (expFamilyMarginalPDF PX Yset h T φ) := by
  have hsm : StronglyMeasurable (Function.uncurry (expFamilyCondPDF Yset h T φ)) :=
    hm.stronglyMeasurable
  exact hsm.integral_kernel_prod_left
    (κ := ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin k)) PX)

private lemma ae_integrable_expFamilyCondPDF {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y) :
    (∀ᵐ y ∂volume, Integrable (fun x ↦ expFamilyCondPDF Yset h T φ x y) PX) ∧
      (∀ᵐ y ∂volume,
        ENNReal.ofReal (expFamilyMarginalPDF PX Yset h T φ y) =
          ∫⁻ x, ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y) ∂PX) := by
  have hm_enn : Measurable
      (Function.uncurry fun x y ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y)) :=
    hm.ennreal_ofReal
  have hswap : Function.uncurry (fun y x ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y)) =
      (Function.uncurry (fun x y ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y))) ∘
        Prod.swap := rfl
  have hm_swap : Measurable
      (Function.uncurry (fun y x ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y))) := by
    rw [hswap]
    exact hm_enn.comp measurable_swap
  have hton :
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y) ∂PX) ∂volume = 1 := by
    rw [lintegral_lintegral_swap hm_swap.aemeasurable]
    have h1 : (fun x ↦ ∫⁻ y, ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y) ∂volume) =ᵐ[PX]
        fun _ ↦ 1 := by
      filter_upwards [hκ] with x hx
      have hprob : κ x Set.univ = 1 := measure_univ
      rw [hx, expFamilyCondMeasure_def, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at hprob
      exact hprob
    rw [lintegral_congr_ae h1, lintegral_one, measure_univ]
  have hmeas_lint :
      Measurable (fun y ↦ ∫⁻ x, ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y) ∂PX) :=
    hm_swap.lintegral_kernel_prod_right
      (κ := ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin k)) PX)
  have hlt : ∀ᵐ y ∂volume,
      (∫⁻ x, ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y) ∂PX) < ⊤ :=
    ae_lt_top hmeas_lint (hton.symm ▸ ENNReal.one_ne_top)
  have hint : ∀ᵐ y ∂volume, Integrable (fun x ↦ expFamilyCondPDF Yset h T φ x y) PX := by
    filter_upwards [hlt] with y hy
    refine ⟨(hm.of_uncurry_right).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : (fun x ↦ ‖expFamilyCondPDF Yset h T φ x y‖ₑ) =
        fun x ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x y)]
    simpa [hen] using hy
  refine ⟨hint, ?_⟩
  filter_upwards [hint] with y hy
  rw [expFamilyMarginalPDF_def,
    ofReal_integral_eq_lintegral_ofReal hy (ae_of_all PX fun x ↦ hnn x y)]

private lemma snd_compProd_expFamily_eq {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y) :
    (PX ⊗ₘ κ).map Prod.snd =
      volume.withDensity (fun y ↦ ENNReal.ofReal (expFamilyMarginalPDF PX Yset h T φ y)) := by
  have hae := (ae_integrable_expFamilyCondPDF hκ hm hnn).2
  have hsnd : (PX ⊗ₘ κ).map Prod.snd = κ ∘ₘ PX := Measure.snd_compProd (μ := PX) (κ := κ)
  ext s hs
  rw [hsnd, Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs]
  have hstep1 : ∫⁻ x, κ x s ∂PX =
      ∫⁻ x, ∫⁻ y, s.indicator (fun z ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x z)) y
        ∂volume ∂PX := by
    refine lintegral_congr_ae ?_
    filter_upwards [hκ] with x hx
    rw [hx, expFamilyCondMeasure_def, withDensity_apply _ hs, lintegral_indicator hs]
  have hm_ind : Measurable (Function.uncurry fun x y ↦
      s.indicator (fun z ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x z)) y) := by
    have heq : (Function.uncurry fun x y ↦
        s.indicator (fun z ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x z)) y) =
        (Prod.snd ⁻¹' s).indicator
          (Function.uncurry fun x y ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y)) := by
      ext ⟨x, y⟩; by_cases hy : y ∈ s <;> simp [hy]
    rw [heq]
    exact hm.ennreal_ofReal.indicator (hs.preimage measurable_snd)
  rw [hstep1, lintegral_lintegral_swap hm_ind.aemeasurable]
  have hstep2 :
      (fun y ↦ ∫⁻ x,
        s.indicator (fun z ↦ ENNReal.ofReal (expFamilyCondPDF Yset h T φ x z)) y ∂PX) =
        s.indicator (fun y ↦ ∫⁻ x, ENNReal.ofReal (expFamilyCondPDF Yset h T φ x y) ∂PX) := by
    ext y
    by_cases hy : y ∈ s <;> simp [hy]
  rw [hstep2, lintegral_indicator hs]
  exact setLIntegral_congr_fun_ae hs (hae.mono fun y hy _ ↦ hy.symm)

/-- Under a joint exponential-family product law `PX ⊗ₘ κ`, the observation coordinate `Y` has
law `volume.withDensity (fun y ↦ ENNReal.ofReal (expFamilyMarginalPDF PX Yset h T φ y))`. -/
theorem hasLaw_expFamily_snd {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (PX ⊗ₘ κ) P) :
    HasLaw Y
      (volume.withDensity fun y ↦ ENNReal.ofReal (expFamilyMarginalPDF PX Yset h T φ y)) P where
  aemeasurable := measurable_snd.comp_aemeasurable hXY.aemeasurable
  map_eq := by
    have hcomp : Y = Prod.snd ∘ fun ω ↦ (X ω, Y ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY.aemeasurable,
      hXY.map_eq, snd_compProd_expFamily_eq hκ hm hnn]

/-- Under a joint exponential-family product law `PX ⊗ₘ κ`, the observation coordinate `Y` admits
a Lebesgue probability density function (`HasPDF Y P volume`). -/
theorem hasPDF_expFamily_snd {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (PX ⊗ₘ κ) P) :
    HasPDF Y P volume := by
  have hm_mY : Measurable fun y ↦ ENNReal.ofReal (expFamilyMarginalPDF PX Yset h T φ y) :=
    (stronglyMeasurable_expFamilyMarginalPDF PX Yset h T φ hm).measurable.ennreal_ofReal
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity hm_mY.aemeasurable
    (hasLaw_expFamily_snd hκ hm hnn hXY)

/-- Identification of `pdf Y P volume` with `ENNReal.ofReal ∘ expFamilyMarginalPDF PX Yset h T φ`
almost everywhere with respect to Lebesgue measure. -/
theorem pdf_expFamily_snd_ae_eq {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (PX ⊗ₘ κ) P) :
    pdf Y P volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (expFamilyMarginalPDF PX Yset h T φ y) := by
  have hm_mY : Measurable fun y ↦ ENNReal.ofReal (expFamilyMarginalPDF PX Yset h T φ y) :=
    (stronglyMeasurable_expFamilyMarginalPDF PX Yset h T φ hm).measurable.ennreal_ofReal
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hm_mY.aemeasurable
    (hasLaw_expFamily_snd hκ hm hnn hXY)

/-- Lebesgue integrability of `expFamilyMarginalPDF PX Yset h T φ` under a Markov kernel matching
`expFamilyCondMeasure`. -/
theorem integrable_expFamilyMarginalPDF {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y) :
    Integrable (expFamilyMarginalPDF PX Yset h T φ) volume := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (expFamilyMarginalPDF PX Yset h T φ y)) := by
    rw [← snd_compProd_expFamily_eq hκ hm hnn]
    infer_instance
  refine TauCeti.Probability.integrable_of_eq_withDensity rfl
    (stronglyMeasurable_expFamilyMarginalPDF PX Yset h T φ hm).measurable.aemeasurable
    (ae_of_all volume fun y ↦ integral_nonneg fun x ↦ hnn x y)

/-- **Bayes posterior expectation identity**: under a joint exponential-family product law
`PX ⊗ₘ κ` with `Integrable X P` and `Measurable Y`, the conditional expectation
`P[X | comap Y]` agrees `P`-almost surely with `fun ω ↦ expFamilyPosteriorMean PX T φ (Y ω)`. -/
theorem condExp_expFamily_posteriorMean_ae_eq {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (PX ⊗ₘ κ) P)
    (hX : Integrable X P) (hY : Measurable Y) :
    P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ expFamilyPosteriorMean PX T φ (Y ω) := by
  have hP_prob : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ :=
    expFamilyCondPDF Yset h T φ
  let mY : EuclideanSpace ℝ (Fin k) → ℝ := expFamilyMarginalPDF PX Yset h T φ
  let g_num : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ∫ x, f x y • x ∂PX
  let post_meas : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (mY y)⁻¹ • g_num y
  have hmY_sm : StronglyMeasurable mY :=
    stronglyMeasurable_expFamilyMarginalPDF PX Yset h T φ hm
  have hf_smul_sm : StronglyMeasurable
      (Function.uncurry fun x y ↦ f x y • x) :=
    hm.stronglyMeasurable.smul continuous_fst.stronglyMeasurable
  have hg_num_sm : StronglyMeasurable g_num :=
    hf_smul_sm.integral_kernel_prod_left
      (κ := ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin k)) PX)
  have hpost_meas_sm : StronglyMeasurable post_meas :=
    hmY_sm.measurable.inv.stronglyMeasurable.smul hg_num_sm
  have hae_int_f : ∀ᵐ y ∂volume, Integrable (fun x ↦ f x y) PX :=
    (ae_integrable_expFamilyCondPDF hκ hm hnn).1
  have h_mul_post_ae : (fun y ↦ mY y • post_meas y) =ᵐ[volume] g_num := by
    filter_upwards [hae_int_f] with y hy_int
    by_cases hmY0 : mY y = 0
    · have hfx0 : ∀ᵐ x ∂PX, f x y = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ hnn x y) hy_int).mp hmY0
      have hg0 : g_num y = 0 := by
        dsimp only [g_num]
        have hg_eq0 : (fun x ↦ f x y • x) =ᵐ[PX] 0 := hfx0.mono fun x hx ↦ by simp [hx]
        rw [integral_congr_ae hg_eq0]
        simp
      simp [post_meas, hmY0, hg0]
    · simp [post_meas, smul_smul, mul_inv_cancel₀ hmY0]
  have hlawY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (mY y)) P :=
    hasLaw_expFamily_snd hκ hm hnn hXY
  have hpost_eq_vol : ∀ᵐ y ∂(volume.withDensity fun z ↦ ENNReal.ofReal (mY z)),
      post_meas y = expFamilyPosteriorMean PX T φ y := by
    rw [ae_withDensity_iff hmY_sm.measurable.ennreal_ofReal]
    refine ae_of_all volume fun y hy_ne ↦ ?_
    have hmY_pos : 0 < mY y := by
      rcases lt_or_ge 0 (mY y) with hpos | hle
      · exact hpos
      · exact False.elim (hy_ne (ENNReal.ofReal_of_nonpos hle))
    have hmY_eq := expFamilyMarginalPDF_eq PX Yset h T φ y
    change mY y = Yset.indicator (fun z ↦ h z * expFamilyPartition PX T φ z) y at hmY_eq
    have hy_mem : y ∈ Yset := by
      by_contra hnot
      rw [Set.indicator_of_notMem hnot] at hmY_eq
      linarith
    rw [Set.indicator_of_mem hy_mem] at hmY_eq
    have hhy_ne : h y ≠ 0 := fun h0 ↦ by simp [h0] at hmY_eq; linarith
    have hg_eq : g_num y = h y • ∫ x, Real.exp (⟪x, T y⟫ - φ x) • x ∂PX := by
      dsimp only [g_num, f]
      simp_rw [expFamilyCondPDF_of_mem _ _ _ _ hy_mem, ← smul_smul]
      exact integral_smul (h y) _
    have hscalar : (h y * expFamilyPartition PX T φ y)⁻¹ * h y =
        (expFamilyPartition PX T φ y)⁻¹ := by
      field_simp
    dsimp only [post_meas]
    rw [hmY_eq, hg_eq, expFamilyPosteriorMean_def, smul_smul, hscalar]
  have hpost_eq_vol' : ∀ᵐ y ∂(P.map Y), post_meas y = expFamilyPosteriorMean PX T φ y :=
    hlawY.map_eq.symm ▸ hpost_eq_vol
  have hpost_eq_P : (fun ω ↦ post_meas (Y ω)) =ᵐ[P]
      fun ω ↦ expFamilyPosteriorMean PX T φ (Y ω) :=
    ae_of_ae_map hY.aemeasurable hpost_eq_vol'
  have hfst : (PX ⊗ₘ κ).map Prod.fst = PX := Measure.fst_compProd (μ := PX) (κ := κ)
  have hX_PX : Integrable id PX := by
    have hPX_eq : P.map X = PX := by
      have h1 : X = Prod.fst ∘ fun ω ↦ (X ω, Y ω) := rfl
      rw [h1, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY.aemeasurable,
        hXY.map_eq, hfst]
    have hX_map : Integrable id (P.map X) :=
      (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
    rwa [hPX_eq] at hX_map
  have hf_prod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
      f p.1 p.2 • p.1) (PX.prod volume) := by
    refine ⟨hf_smul_sm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
        ‖f p.1 p.2 • p.1‖ₑ) =
        fun p ↦ ENNReal.ofReal (f p.1 p.2) * ‖p.1‖ₑ := by
      ext ⟨x, y⟩
      rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x y)]
    rw [hen, lintegral_prod _ (by fun_prop)]
    have hinner : (fun x ↦ ∫⁻ y, ENNReal.ofReal (f x y) * ‖x‖ₑ ∂volume) =ᵐ[PX]
        fun x ↦ ‖x‖ₑ := by
      filter_upwards [hκ] with x hx
      rw [lintegral_mul_const _ (by fun_prop)]
      have hprob : κ x Set.univ = 1 := measure_univ
      rw [hx, expFamilyCondMeasure_def, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at hprob
      change (∫⁻ y, ENNReal.ofReal (f x y) ∂volume) * ‖x‖ₑ = ‖x‖ₑ
      rw [hprob, one_mul]
    rw [lintegral_congr_ae hinner]
    exact hX_PX.2
  have hg_num_int : Integrable g_num volume := hf_prod_int.integral_prod_right
  have hmY_post_int : Integrable (fun y ↦ mY y • post_meas y) volume :=
    hg_num_int.congr h_mul_post_ae.symm
  have hpost_meas_int_vol : Integrable post_meas
      (volume.withDensity fun y ↦ ENNReal.ofReal (mY y)) :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff hmY_sm.measurable.aemeasurable
      (ae_of_all volume fun y ↦ integral_nonneg fun x ↦ hnn x y)).mpr hmY_post_int
  have hpost_meas_int_P : Integrable (fun ω ↦ post_meas (Y ω)) P :=
    hlawY.integrable_comp hpost_meas_int_vol
  have hpost_int_P : Integrable (fun ω ↦ expFamilyPosteriorMean PX T φ (Y ω)) P :=
    hpost_meas_int_P.congr hpost_eq_P
  have haesm_post :
      AEStronglyMeasurable[(inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin k))).comap Y]
        (fun ω ↦ expFamilyPosteriorMean PX T φ (Y ω)) P := by
    have hmY_comap :
        Measurable[(inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin k))).comap Y] Y :=
      comap_measurable Y
    exact (hpost_meas_sm.comp_measurable hmY_comap).aestronglyMeasurable.congr hpost_eq_P
  refine (ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hX
    (fun s _ _ ↦ hpost_int_P.integrableOn) (fun s hs _ ↦ ?_) haesm_post).symm
  obtain ⟨B, hB, rfl⟩ := hs
  have hL : ∫ ω in Y ⁻¹' B, expFamilyPosteriorMean PX T φ (Y ω) ∂P =
      ∫ y in B, g_num y ∂volume := by
    rw [setIntegral_congr_ae (hY hB) (hpost_eq_P.symm.mono fun ω hω _ ↦ hω),
      ← integral_indicator (hY hB)]
    have hind_eq : (Y ⁻¹' B).indicator (fun ω ↦ post_meas (Y ω)) =
        (B.indicator post_meas) ∘ Y := by
      funext ω
      by_cases hmem : Y ω ∈ B <;> simp [hmem]
    rw [hind_eq, hlawY.integral_comp (hpost_meas_sm.indicator hB).aestronglyMeasurable,
      TauCeti.Probability.integral_withDensity_ofReal hmY_sm.measurable.aemeasurable
        (ae_of_all volume fun y ↦ integral_nonneg fun x ↦ hnn x y)]
    have hind_smul : (fun y ↦ mY y • B.indicator post_meas y) =
        B.indicator (fun y ↦ mY y • post_meas y) := by
      funext y
      by_cases hy : y ∈ B <;> simp [hy]
    rw [hind_smul, integral_indicator hB]
    exact setIntegral_congr_ae hB (h_mul_post_ae.mono fun y hy _ ↦ hy)
  have hR : ∫ ω in Y ⁻¹' B, X ω ∂P = ∫ y in B, g_num y ∂volume := by
    classical
    let ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ if p.2 ∈ B then p.1 else 0
    have hψ_sm : StronglyMeasurable ψ :=
      StronglyMeasurable.ite (hB.preimage measurable_snd)
        continuous_fst.stronglyMeasurable stronglyMeasurable_const
    have hind_X : (Y ⁻¹' B).indicator X = fun ω ↦ ψ (X ω, Y ω) := by
      funext ω
      by_cases hy : Y ω ∈ B <;> simp [ψ, hy]
    rw [← integral_indicator (hY hB), hind_X]
    change ∫ ω, (ψ ∘ fun ω ↦ (X ω, Y ω)) ω ∂P = ∫ y in B, g_num y ∂volume
    rw [hXY.integral_comp hψ_sm.aestronglyMeasurable]
    have hψ_int : Integrable ψ (PX ⊗ₘ κ) := by
      rw [← hXY.map_eq, integrable_map_measure hψ_sm.aestronglyMeasurable hXY.aemeasurable]
      exact (hX.indicator (hY hB)).congr hind_X.eventuallyEq
    rw [Measure.integral_compProd hψ_int]
    have hinner_κ : (fun x ↦ ∫ y, ψ (x, y) ∂(κ x)) =ᵐ[PX]
        fun x ↦ ∫ y in B, f x y • x ∂volume := by
      filter_upwards [hκ] with x hx
      have hψx : (fun y ↦ ψ (x, y)) = B.indicator (fun _ ↦ x) := by
        funext y
        by_cases hy : y ∈ B <;> simp [ψ, hy]
      rw [hψx, integral_indicator hB, hx, expFamilyCondMeasure_def, ← integral_indicator hB]
      have hind_const : B.indicator (fun _ ↦ x) = fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) y • x := by
        funext y
        by_cases hy : y ∈ B <;> simp [hy]
      rw [hind_const, TauCeti.Probability.integral_withDensity_ofReal
        (hm.of_uncurry_left).aemeasurable (ae_of_all volume fun y ↦ hnn x y)]
      have hind_f : (fun y ↦ f x y • (B.indicator (fun _ ↦ (1 : ℝ)) y • x)) =
          B.indicator (fun y ↦ f x y • x) := by
        funext y
        by_cases hy : y ∈ B <;> simp [hy, f]
      rw [hind_f, integral_indicator hB]
    rw [integral_congr_ae hinner_κ]
    have hind_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
          B.indicator (fun y ↦ f p.1 y • p.1) p.2) (PX.prod volume) := by
      have h_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
          B.indicator (fun y ↦ f p.1 y • p.1) p.2) =
          (Set.univ ×ˢ B).indicator (fun p ↦ f p.1 p.2 • p.1) := by
        funext ⟨x, y⟩
        by_cases hy : y ∈ B <;> simp [hy]
      rw [h_eq]
      exact hf_prod_int.indicator (MeasurableSet.univ.prod hB)
    simp_rw [← integral_indicator hB]
    rw [integral_integral_swap hind_prod]
    congr 1
    funext y
    by_cases hy : y ∈ B <;> simp [hy, g_num]
  rw [hL, hR]

/-- **Radon–Nikodym derivative of an exponential-family joint law**: for `(X, Y)` with law
`PX ⊗ₘ κ`, the Radon–Nikodym derivative of `P.map (X, Y)` with respect to `(P.map X).prod (P.map Y)`
agrees `P`-almost surely with `ENNReal.ofReal (f_{Y|X}(Y | X) / f_Y(Y))`. -/
theorem rnDeriv_expFamily_ae_eq {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (PX ⊗ₘ κ) P) :
    (fun ω ↦ (P.map (fun ω' ↦ (X ω', Y ω'))).rnDeriv
        ((P.map X).prod (P.map Y)) (X ω, Y ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal
        (expFamilyCondPDF Yset h T φ (X ω) (Y ω) /
          expFamilyMarginalPDF PX Yset h T φ (Y ω)) := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ :=
    expFamilyCondPDF Yset h T φ
  let mY : EuclideanSpace ℝ (Fin k) → ℝ := expFamilyMarginalPDF PX Yset h T φ
  have hmY_meas : Measurable mY :=
    (stronglyMeasurable_expFamilyMarginalPDF PX Yset h T φ hm).measurable
  have hmY_nn : ∀ y, 0 ≤ mY y := fun y ↦ integral_nonneg fun x ↦ hnn x y
  let r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (f p.1 p.2 / mY p.2)
  have hr_meas : Measurable r :=
    (hm.div (hmY_meas.comp measurable_snd)).ennreal_ofReal
  let κ₀ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k)) :=
    (ProbabilityTheory.Kernel.const _ volume).withDensity
      (fun x y ↦ ENNReal.ofReal (f x y))
  have hκ₀_sfin : ProbabilityTheory.IsSFiniteKernel κ₀ :=
    ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  have hκ_eq_κ₀ : ∀ᵐ x ∂PX, κ x = κ₀ x := by
    filter_upwards [hκ] with x hx
    rw [hx, expFamilyCondMeasure_def,
      ProbabilityTheory.Kernel.withDensity_apply _ hm.ennreal_ofReal,
      ProbabilityTheory.Kernel.const_apply]
  have h_compProd_eq : PX ⊗ₘ κ =
      (PX.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p.1 p.2)) := by
    rw [Measure.compProd_congr hκ_eq_κ₀,
      Measure.compProd_withDensity hm.ennreal_ofReal, Measure.compProd_const]
  have hfst : (PX ⊗ₘ κ).map Prod.fst = PX := Measure.fst_compProd (μ := PX) (κ := κ)
  have hPX_eq : P.map X = PX := by
    have h1 : X = Prod.fst ∘ fun ω ↦ (X ω, Y ω) := rfl
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY.aemeasurable,
      hXY.map_eq, hfst]
  have hPY_eq : P.map Y = volume.withDensity (fun y ↦ ENNReal.ofReal (mY y)) :=
    (hasLaw_expFamily_snd hκ hm hnn hXY).map_eq
  have hprod_eq : (P.map X).prod (P.map Y) =
      (PX.prod volume).withDensity (fun p ↦ ENNReal.ofReal (mY p.2)) := by
    rw [hPX_eq, hPY_eq, prod_withDensity_right hmY_meas.ennreal_ofReal]
  have hae_int_f : ∀ᵐ y ∂volume, Integrable (fun x ↦ f x y) PX :=
    (ae_integrable_expFamilyCondPDF hκ hm hnn).1
  have hmul_ae : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal (mY p.2) * r p) =ᵐ[PX.prod volume]
      fun p ↦ ENNReal.ofReal (f p.1 p.2) := by
    rw [Filter.EventuallyEq, ae_iff]
    let E : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) :=
      {p | ENNReal.ofReal (mY p.2) * r p ≠ ENNReal.ofReal (f p.1 p.2)}
    have hE_meas : MeasurableSet E :=
      (measurableSet_eq_fun ((hmY_meas.comp measurable_snd).ennreal_ofReal.mul hr_meas)
        hm.ennreal_ofReal).compl
    change (PX.prod volume) E = 0
    rw [Measure.prod_apply_symm hE_meas]
    have hinner : (fun y ↦ PX ((fun x ↦ (x, y)) ⁻¹' E)) =ᵐ[volume] 0 := by
      filter_upwards [hae_int_f] with y hy_int
      by_cases hmY0 : mY y = 0
      · have hfx0 : (fun x ↦ f x y) =ᵐ[PX] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun x ↦ hnn x y) hy_int).mp hmY0
        have hsub : ((fun x ↦ (x, y)) ⁻¹' E) ⊆ {x | f x y ≠ 0} := by
          intro x hx
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, hmY0, ENNReal.ofReal_zero,
            zero_mul, ne_eq] at hx
          intro h0
          exact hx (by simp [h0])
        exact measure_mono_null hsub (ae_iff.mp hfx0)
      · have hemp : ((fun x ↦ (x, y)) ⁻¹' E) = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_not, E, r]
          rw [← ENNReal.ofReal_mul (hmY_nn y), mul_div_cancel₀ _ hmY0]
        simp [hemp]
    rw [lintegral_congr_ae hinner]
    simp
  have hmY_prod_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦ ENNReal.ofReal (mY p.2)) :=
    (hmY_meas.comp measurable_snd).ennreal_ofReal
  have hjoint_eq_withDensity :
      P.map (fun ω ↦ (X ω, Y ω)) = ((P.map X).prod (P.map Y)).withDensity r := by
    rw [hXY.map_eq, h_compProd_eq, hprod_eq,
      ← withDensity_mul (PX.prod volume) hmY_prod_meas hr_meas]
    exact (withDensity_congr_ae hmul_ae).symm
  have hP_prob : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  have hPX_prob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp_aemeasurable hXY.aemeasurable)).2
      hP_prob
  have hPY_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_snd.comp_aemeasurable hXY.aemeasurable)).2
      hP_prob
  have hrn : r =ᵐ[(P.map X).prod (P.map Y)]
      (P.map (fun ω ↦ (X ω, Y ω))).rnDeriv ((P.map X).prod (P.map Y)) :=
    Measure.eq_rnDeriv hr_meas Measure.MutuallySingular.zero_left
      (by rw [zero_add, hjoint_eq_withDensity])
  have hac : P.map (fun ω ↦ (X ω, Y ω)) ≪ (P.map X).prod (P.map Y) := by
    rw [hjoint_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hac_le : ∀ᵐ p ∂(P.map (fun ω ↦ (X ω, Y ω))),
      (P.map (fun ω ↦ (X ω, Y ω))).rnDeriv ((P.map X).prod (P.map Y)) p = r p :=
    Filter.EventuallyEq.symm (hac.ae_le hrn)
  exact ae_of_ae_map hXY.aemeasurable hac_le

/-- **Information density as log Radon–Nikodym derivative**: for `(X, Y)` with law `PX ⊗ₘ κ`,
`Real.log (((P.map (X, Y)).rnDeriv ((P.map X).prod (P.map Y)) (X ω, Y ω)).toReal)` equals
`expFamilyInfoDensity PX Yset h T φ (X ω) (Y ω)` for `P`-almost every `ω`. -/
theorem log_rnDeriv_expFamily_ae_eq {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (PX ⊗ₘ κ) P) :
    ∀ᵐ ω ∂P,
      Real.log (((P.map (fun ω' ↦ (X ω', Y ω'))).rnDeriv
          ((P.map X).prod (P.map Y)) (X ω, Y ω)).toReal) =
        expFamilyInfoDensity PX Yset h T φ (X ω) (Y ω) := by
  have hh_nn : ∀ y ∈ Yset, 0 ≤ h y := by
    intro y hy
    have h0 := hnn 0 y
    rw [expFamilyCondPDF_of_mem _ _ _ _ hy] at h0
    exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
  filter_upwards [rnDeriv_expFamily_ae_eq hκ hm hnn hXY] with ω hω
  rw [hω, ENNReal.toReal_ofReal (div_nonneg (hnn (X ω) (Y ω))
    (expFamilyMarginalPDF_nonneg PX hh_nn T φ (Y ω))), expFamilyInfoDensity_def]

end KernelBridge

/-! ### 4. Multivariate Gaussian Location Channel Benchmark -/

section GaussianBenchmark

/-- Base density `h(y) = (2π)^{-k/2} exp(-‖y‖² / 2)` of the standard isotropic Gaussian location
exponential family on `EuclideanSpace ℝ (Fin k)`. -/
def gaussianLocationBasePDF (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)

/-- Definitional unfolding of `gaussianLocationBasePDF`. -/
lemma gaussianLocationBasePDF_def (k : ℕ) :
    gaussianLocationBasePDF k =
      fun y ↦ (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) := (rfl)

/-- Pointwise evaluation of `gaussianLocationBasePDF`. -/
@[simp]
lemma gaussianLocationBasePDF_apply (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) :
    gaussianLocationBasePDF k y =
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) := (rfl)

/-- Log-partition function `φ(x) = ‖x‖² / 2` of the standard isotropic Gaussian location
exponential family on `EuclideanSpace ℝ (Fin k)`. -/
def gaussianLocationLogPart (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖x‖ ^ 2 / 2

/-- Definitional unfolding of `gaussianLocationLogPart`. -/
lemma gaussianLocationLogPart_def (k : ℕ) :
    gaussianLocationLogPart k = fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2 / 2 := (rfl)

/-- Pointwise evaluation of `gaussianLocationLogPart`. -/
@[simp]
lemma gaussianLocationLogPart_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    gaussianLocationLogPart k x = ‖x‖ ^ 2 / 2 := (rfl)

/-- Joint measurability of the uncurried conditional density of the standard isotropic Gaussian
location exponential family on `EuclideanSpace ℝ (Fin k)`. -/
lemma measurable_uncurry_gaussianLocationCondPDF (k : ℕ) :
    Measurable (Function.uncurry
      (expFamilyCondPDF (Set.univ : Set (EuclideanSpace ℝ (Fin k)))
        (gaussianLocationBasePDF k) id (gaussianLocationLogPart k))) := by
  have h_eq : Function.uncurry
      (expFamilyCondPDF (Set.univ : Set (EuclideanSpace ℝ (Fin k)))
        (gaussianLocationBasePDF k) id (gaussianLocationLogPart k)) =
      fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        gaussianLocationBasePDF k p.2 *
          Real.exp (⟪p.1, p.2⟫ - gaussianLocationLogPart k p.1) := by
    ext ⟨x, y⟩
    simp [Function.uncurry]
  rw [h_eq]
  simp only [gaussianLocationBasePDF_apply, gaussianLocationLogPart_apply]
  fun_prop

/-- The conditional measure `expFamilyCondMeasure` of the isotropic Gaussian location family
coincides with `ProbabilityTheory.multivariateGaussian x 1`. -/
theorem expFamilyCondMeasure_gaussianLocation (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    expFamilyCondMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin k)))
      (gaussianLocationBasePDF k) id (gaussianLocationLogPart k) x =
      ProbabilityTheory.multivariateGaussian x (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hS : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef := Matrix.PosDef.one
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS, expFamilyCondMeasure_def]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, inv_one,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  simp only [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, LinearMap.id_apply,
    expFamilyCondPDF_of_mem _ _ _ _ (Set.mem_univ y),
    gaussianLocationBasePDF_apply, gaussianLocationLogPart_apply, id_eq]
  congr 1
  have hnorm : -‖y - x‖ ^ 2 / 2 = -‖y‖ ^ 2 / 2 + (⟪x, y⟫ - ‖x‖ ^ 2 / 2) := by
    rw [norm_sub_sq_real, real_inner_comm]
    ring
  rw [real_inner_self_eq_norm_sq, hnorm, Real.exp_add]
  ring

/-- The standard isotropic Gaussian location exponential family on `EuclideanSpace ℝ (Fin k)`
defines a genuine Markov kernel `expFamilyKernel` for every dimension `k : ℕ`. -/
theorem isMarkovKernel_gaussianLocation (k : ℕ) :
    ProbabilityTheory.IsMarkovKernel
      (expFamilyKernel (Set.univ : Set (EuclideanSpace ℝ (Fin k)))
        (gaussianLocationBasePDF k) id (gaussianLocationLogPart k)
        (measurable_uncurry_gaussianLocationCondPDF k)) := by
  refine isMarkovKernel_expFamilyKernel _ _ _ _ (measurable_uncurry_gaussianLocationCondPDF k)
    fun x ↦ ?_
  have hprob : (expFamilyCondMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin k)))
      (gaussianLocationBasePDF k) id (gaussianLocationLogPart k) x) Set.univ = 1 := by
    rw [expFamilyCondMeasure_gaussianLocation, measure_univ]
  simpa [expFamilyCondMeasure_def, withDensity_apply _ MeasurableSet.univ] using hprob

end GaussianBenchmark

end PaperLib.InformationTheory.ExponentialMMSE
