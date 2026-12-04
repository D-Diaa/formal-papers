module

public import PaperLib.Probability.Gaussian.ComplexEstimation.Gaussian

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLawExists

/-!
# Bayesian MMSE Optimality in Circularly Symmetric Complex Gaussian Models

Joint Gaussianity and statistical independence of the linear minimum mean-square error (LMMSE)
estimation error $X - \hat{X}$ and the linear observation $Y = H X + W$ in the circularly
symmetric complex Gaussian linear model, exact Pythagorean MSE decomposition, global Bayesian MMSE
optimality and almost-everywhere uniqueness of `clmmseEst` over all measurable square-integrable
estimators, and concrete `Fin 2` existence and nonlinear sharpness witnesses.

## Main results

- `PaperLib.ProbabilityTheory.hasGaussianLaw_sub_clmmseEst_prod`: joint Gaussianity of the stacked
  real representations of $(X - \hat{X}, Y)$.
- `PaperLib.ProbabilityTheory.pseudoCrossCov_sub_clmmseEst_eq_zero`: vanishing
  pseudo-cross-covariance between $X - \hat{X}$ and $Y$.
- `PaperLib.ProbabilityTheory.indepFun_sub_clmmseEst_of_circularComplexGaussian`: statistical
  independence of $X - \hat{X}$ and $Y = H X + W$.
- `PaperLib.ProbabilityTheory.integral_norm_sq_sub_measurable_eq`: exact Pythagorean MSE
  decomposition $\mathbb{E}[\|X - f(Y)\|_2^2] = \mathbb{E}[\|X - \hat{X}\|_2^2] +
  \mathbb{E}[\|\hat{X} - f(Y)\|_2^2]$ for any measurable $L^2$ estimator $f$.
- `PaperLib.ProbabilityTheory.integral_norm_sq_sub_clmmseEst_le_measurable`: global Bayesian MMSE
  optimality of `clmmseEst` over all measurable $L^2$ estimators.
- `PaperLib.ProbabilityTheory.integral_norm_sq_sub_clmmseEst_eq_iff_ae_eq`: almost-everywhere
  uniqueness of the Bayesian MMSE estimator.

## References

- P. J. Schreier and L. L. Scharf, *Statistical Signal Processing of Complex-Valued Data*,
  Cambridge University Press, 2010, DOI `10.1017/cbo9780511815911`.
- O. Kallenberg, *Foundations of Modern Probability*, Springer, 2002,
  DOI `10.1007/978-1-4757-4015-8`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory WithLp
open scoped ComplexOrder RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section BayesianHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma hasGaussianLaw_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {Z : Ω → E}
    (hZ : HasGaussianLaw Z P) (c : E) : HasGaussianLaw (fun ω ↦ Z ω + c) P := by
  have hmeas : Measurable (fun x : E ↦ x + c) := by fun_prop
  refine ⟨hmeas.comp_aemeasurable hZ.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ Z ω + c) = (fun x ↦ x + c) ∘ Z := rfl
  have : IsGaussian (P.map Z) := hZ.isGaussian_map
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable]
  exact inferInstance

private lemma integral_re_eq_re_integral {P : Measure Ω} {f : Ω → ℂ} (hf : Integrable f P) :
    ∫ ω, (f ω).re ∂P = (∫ ω, f ω ∂P).re := by
  simpa using ContinuousLinearMap.integral_comp_comm Complex.reCLM hf

private lemma integral_finset_sum_mul_eq_zero {ι : Type*} (s : Finset ι) {P : Measure Ω}
    (c : ι → ℂ) (f : ι → Ω → ℂ) (hint : ∀ k ∈ s, Integrable (f k) P)
    (h0 : ∀ k ∈ s, ∫ ω, f k ω ∂P = 0) :
    ∫ ω, (∑ k ∈ s, c k * f k ω) ∂P = 0 := by
  rw [integral_finsetSum s fun k hk ↦ (hint k hk).const_mul (c k)]
  exact Finset.sum_eq_zero fun k hk ↦ by rw [integral_const_mul, h0 k hk, mul_zero]

private lemma integral_sum_mul_eq_zero {ι : Type*} (s : Finset ι) {P : Measure Ω}
    (a : ι → ℂ) (f : ι → Ω → ℂ) (g : Ω → ℂ)
    (hint : ∀ k ∈ s, Integrable (fun ω ↦ f k ω * g ω) P)
    (h0 : ∀ k ∈ s, ∫ ω, f k ω * g ω ∂P = 0) :
    ∫ ω, (∑ k ∈ s, a k * f k ω) * g ω ∂P = 0 := by
  have hpt : (fun ω ↦ (∑ k ∈ s, a k * f k ω) * g ω) = fun ω ↦ ∑ k ∈ s, a k * (f k ω * g ω) := by
    ext ω; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  rw [hpt]; exact integral_finset_sum_mul_eq_zero s a _ hint h0

private lemma integral_mul_sum_eq_zero {κ : Type*} (t : Finset κ) {P : Measure Ω}
    (b : κ → ℂ) (f : Ω → ℂ) (g : κ → Ω → ℂ)
    (hint : ∀ l ∈ t, Integrable (fun ω ↦ f ω * g l ω) P)
    (h0 : ∀ l ∈ t, ∫ ω, f ω * g l ω ∂P = 0) :
    ∫ ω, f ω * (∑ l ∈ t, b l * g l ω) ∂P = 0 := by
  have hpt : (fun ω ↦ f ω * (∑ l ∈ t, b l * g l ω)) = fun ω ↦ ∑ l ∈ t, b l * (f ω * g l ω) := by
    ext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hpt]; exact integral_finset_sum_mul_eq_zero t b _ hint h0

private lemma integrable_sum_mul {ι : Type*} (s : Finset ι) {P : Measure Ω}
    (a : ι → ℂ) (f : ι → Ω → ℂ) (g : Ω → ℂ)
    (hint : ∀ k ∈ s, Integrable (fun ω ↦ f k ω * g ω) P) :
    Integrable (fun ω ↦ (∑ k ∈ s, a k * f k ω) * g ω) P := by
  have hpt : (fun ω ↦ (∑ k ∈ s, a k * f k ω) * g ω) = fun ω ↦ ∑ k ∈ s, a k * (f k ω * g ω) := by
    ext ω; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  rw [hpt]; exact integrable_finsetSum s fun k hk ↦ (hint k hk).const_mul (a k)

private lemma integrable_mul_sum {κ : Type*} (t : Finset κ) {P : Measure Ω}
    (b : κ → ℂ) (f : Ω → ℂ) (g : κ → Ω → ℂ)
    (hint : ∀ l ∈ t, Integrable (fun ω ↦ f ω * g l ω) P) :
    Integrable (fun ω ↦ f ω * (∑ l ∈ t, b l * g l ω)) P := by
  have hpt : (fun ω ↦ f ω * (∑ l ∈ t, b l * g l ω)) = fun ω ↦ ∑ l ∈ t, b l * (f ω * g l ω) := by
    ext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hpt]; exact integrable_finsetSum t fun l hl ↦ (hint l hl).const_mul (b l)

private lemma integrable_sum_mul_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {P : Measure Ω} (a : ι → ℂ) (b : κ → ℂ) (f : ι → Ω → ℂ) (g : κ → Ω → ℂ)
    (hint : ∀ k ∈ s, ∀ l ∈ t, Integrable (fun ω ↦ f k ω * g l ω) P) :
    Integrable (fun ω ↦ (∑ k ∈ s, a k * f k ω) * (∑ l ∈ t, b l * g l ω)) P :=
  integrable_sum_mul s a _ _ fun k hk ↦
    integrable_mul_sum t b _ _ fun l hl ↦ hint k hk l hl

private lemma integral_sum_mul_sum_eq_zero {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {P : Measure Ω} (a : ι → ℂ) (b : κ → ℂ) (f : ι → Ω → ℂ) (g : κ → Ω → ℂ)
    (hint : ∀ k ∈ s, ∀ l ∈ t, Integrable (fun ω ↦ f k ω * g l ω) P)
    (h0 : ∀ k ∈ s, ∀ l ∈ t, ∫ ω, f k ω * g l ω ∂P = 0) :
    ∫ ω, (∑ k ∈ s, a k * f k ω) * (∑ l ∈ t, b l * g l ω) ∂P = 0 :=
  integral_sum_mul_eq_zero s a _ _
    (fun k hk ↦ integrable_mul_sum t b _ _ fun l hl ↦ hint k hk l hl)
    (fun k hk ↦ integral_mul_sum_eq_zero t b _ _ (fun l hl ↦ hint k hk l hl)
      (fun l hl ↦ h0 k hk l hl))

end BayesianHelpers

/-! ### Section 1: Bayesian MMSE optimality over all measurable $L^2$ estimators -/

section BayesianMMSE

private noncomputable abbrev linClmmseEst {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (μ_X : n → ℂ) (S_XX : Matrix n n ℂ) (S_WW : Matrix m m ℂ) (H : Matrix m n ℂ)
    (y : m → ℂ) : n → ℂ :=
  clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ) (H * S_XX * Hᴴ + S_WW) y

private abbrev linObs {Ω n m : Type*} [Fintype n]
    (H : Matrix m n ℂ) (X : Ω → n → ℂ) (W : Ω → m → ℂ) (ω : Ω) : m → ℂ :=
  H *ᵥ X ω + W ω

variable {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private lemma integrable_centered_complex_mul_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {W : Ω → m → ℂ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hW : ∀ j, MemLp (fun ω ↦ W ω j) 2 P) (hXW : X ⟂ᵢ[P] W) (μX : n → ℂ) (μW : m → ℂ)
    (i : n) (j : m) :
    ∫ ω, (X ω i - μX i) * (W ω j - μW j) ∂P =
      (∫ ω, (X ω i - μX i) ∂P) * (∫ ω, (W ω j - μW j) ∂P) := by
  have hind : (fun ω ↦ X ω i - μX i) ⟂ᵢ[P] (fun ω ↦ W ω j - μW j) :=
    hXW.comp ((measurable_sub_const (μX i)).comp (measurable_pi_apply i))
      ((measurable_sub_const (μW j)).comp (measurable_pi_apply j))
  exact hind.integral_fun_mul_eq_mul_integral
    ((hX i).sub (memLp_const (μX i))).aestronglyMeasurable
    ((hW j).sub (memLp_const (μW j))).aestronglyMeasurable

omit [Fintype n] [DecidableEq n] in
private lemma measurable_clmmseEst (μX : n → ℂ) (μY : m → ℂ)
    (covXY : Matrix n m ℂ) (covYY : Matrix m m ℂ) :
    Measurable (clmmseEst μX μY covXY covYY) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h : (fun y : m → ℂ ↦ clmmseEst μX μY covXY covYY y i) =
      fun y ↦ μX i + ∑ j : m, clmmseGain covXY covYY i j * (y j - μY j) := by
    ext y; simp [clmmseEst_apply, Matrix.mulVec, dotProduct]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).sub measurable_const).const_mul _)

private lemma linear_model_moments {P : Measure Ω}
    {μ_X : n → ℂ} {S_XX : Matrix n n ℂ} {S_WW : Matrix m m ℂ} (H : Matrix m n ℂ)
    {X : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hS_XX : S_XX.PosSemidef) (hS_WW : S_WW.PosDef)
    (hX : HasLaw X (circularComplexGaussian μ_X S_XX) P)
    (hW : HasLaw W (circularComplexGaussian 0 S_WW) P)
    (hXW : X ⟂ᵢ[P] W) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧
    (∀ j, MemLp (fun ω ↦ linObs H X W ω j) 2 P) ∧
    cvecMean P X = μ_X ∧
    cvecMean P (linObs H X W) = H *ᵥ μ_X ∧
    cvecCrossCov P X (linObs H X W) = S_XX * Hᴴ ∧
    cvecCov P (linObs H X W) = H * S_XX * Hᴴ + S_WW ∧
    (cvecCov P (linObs H X W)).PosDef ∧
    (∀ ω, linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) =
      clmmseEst (cvecMean P X) (cvecMean P (linObs H X W))
        (cvecCrossCov P X (linObs H X W)) (cvecCov P (linObs H X W)) (linObs H X W ω)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hXlp := memLp_of_hasLaw_circularComplexGaussian hX
  have hWlp := memLp_of_hasLaw_circularComplexGaussian hW
  have hXint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hXlp i).integrable one_le_two
  have hWint : ∀ j, Integrable (fun ω ↦ W ω j) P := fun j ↦ (hWlp j).integrable one_le_two
  have hXmean := cvecMean_of_hasLaw_circularComplexGaussian hX
  have hWmean := cvecMean_of_hasLaw_circularComplexGaussian hW
  have hXcov := cvecCov_of_hasLaw_circularComplexGaussian hS_XX hX
  have hWcov := cvecCov_of_hasLaw_circularComplexGaussian hS_WW.posSemidef hW
  have hYlp : ∀ j, MemLp (fun ω ↦ linObs H X W ω j) 2 P :=
    fun j ↦ (memLp_cvec_mulVec H hXlp j).add (hWlp j)
  have hYmean : cvecMean P (linObs H X W) = H *ᵥ μ_X := by
    rw [cvecMean_add (integrable_cvec_mulVec H hXint) hWint, cvecMean_mulVec H hXint,
      hXmean, hWmean, add_zero]
  have hHX_W_uncorr : IsCVecUncorrelated P (fun ω ↦ H *ᵥ X ω) W :=
    isCVecUncorrelated_mulVec_left hXlp hWlp
      (PaperLib.ProbabilityTheory.IndepFun.isCVecUncorrelated hXW hXlp hWlp) H
  have hYcov : cvecCov P (linObs H X W) = H * S_XX * Hᴴ + S_WW := by
    rw [cvecCov_add_of_isCVecUncorrelated (memLp_cvec_mulVec H hXlp) hWlp hHX_W_uncorr,
      cvecCov_mulVec H hXlp, hXcov, hWcov]
  have hXYcross : cvecCrossCov P X (linObs H X W) = S_XX * Hᴴ := by
    rw [cvecCrossCov_add_right hXlp (memLp_cvec_mulVec H hXlp) hWlp,
      cvecCrossCov_mulVec_right H hXlp hXlp, cvecCrossCov_self, hXcov,
      cvecCrossCov_eq_zero_of_isCVecUncorrelated
        (PaperLib.ProbabilityTheory.IndepFun.isCVecUncorrelated hXW hXlp hWlp), add_zero]
  have hYY_pd : (cvecCov P (linObs H X W)).PosDef := by
    rw [hYcov]; exact hS_WW.posSemidef_add (hS_XX.mul_mul_conjTranspose_same H)
  refine ⟨hXlp, hYlp, hXmean, hYmean, hXYcross, hYcov, hYY_pd, fun ω ↦ ?_⟩
  simp [linClmmseEst, hXmean, hYmean, hXYcross, hYcov]

/-- Joint Gaussianity of the stacked real representations of `(X - Xhat, Y)` in the circularly
symmetric complex Gaussian linear observation model $Y = H X + W$. -/
theorem hasGaussianLaw_sub_clmmseEst_prod {P : Measure Ω}
    {μ_X : n → ℂ} {S_XX : Matrix n n ℂ} {S_WW : Matrix m m ℂ} (H : Matrix m n ℂ)
    {X : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hX : HasLaw X (circularComplexGaussian μ_X S_XX) P)
    (hW : HasLaw W (circularComplexGaussian 0 S_WW) P)
    (hXW : X ⟂ᵢ[P] W) :
    HasGaussianLaw (fun ω ↦
      (complexPiEquiv n (X ω - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
        (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω)),
       complexPiEquiv m (H *ᵥ X ω + W ω))) P := by
  have hUXW : (fun ω ↦ complexPiEquiv n (X ω)) ⟂ᵢ[P] (fun ω ↦ complexPiEquiv m (W ω)) :=
    hXW.comp (complexPiMeasurableEquiv n).measurable (complexPiMeasurableEquiv m).measurable
  have hJoint := hUXW.hasGaussianLaw (hasGaussianLaw_complexPiEquiv hX)
    (hasGaussianLaw_complexPiEquiv hW)
  let K : Matrix n m ℂ := clmmseGain (S_XX * Hᴴ) (H * S_XX * Hᴴ + S_WW)
  let I_KH : Matrix n n ℂ := 1 - K * H
  let L₁ : ((n ⊕ n) → ℝ) × ((m ⊕ m) → ℝ) →ₗ[ℝ] ((n ⊕ n) → ℝ) :=
    (Matrix.mulVecLin (realifyMatrix I_KH)).comp (LinearMap.fst ℝ _ _) +
      (Matrix.mulVecLin (realifyMatrix (-K))).comp (LinearMap.snd ℝ _ _)
  let L₂ : ((n ⊕ n) → ℝ) × ((m ⊕ m) → ℝ) →ₗ[ℝ] ((m ⊕ m) → ℝ) :=
    (Matrix.mulVecLin (realifyMatrix H)).comp (LinearMap.fst ℝ _ _) +
      (Matrix.mulVecLin (realifyMatrix (1 : Matrix m m ℂ))).comp (LinearMap.snd ℝ _ _)
  let L : (((n ⊕ n) → ℝ) × ((m ⊕ m) → ℝ)) →L[ℝ] (((n ⊕ n) → ℝ) × ((m ⊕ m) → ℝ)) :=
    (L₁.prod L₂).toContinuousLinearMap
  have heq : (fun ω ↦ (complexPiEquiv n (X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)),
      complexPiEquiv m (linObs H X W ω))) =
      fun ω ↦ L (complexPiEquiv n (X ω), complexPiEquiv m (W ω)) +
        (complexPiEquiv n (-(I_KH *ᵥ μ_X)), 0) := by
    refine funext fun ω ↦ Prod.ext ?_ ?_
    · have hvec : X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) =
          I_KH *ᵥ X ω + (-K) *ᵥ W ω + -(I_KH *ᵥ μ_X) := by
        refine funext fun i ↦ ?_
        simp only [linClmmseEst, linObs, clmmseEst_def, K, I_KH, Pi.sub_apply, Pi.add_apply,
          Pi.neg_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
          Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; ring
      rw [hvec, complexPiEquiv_add, complexPiEquiv_add, complexPiEquiv_mulVec,
        complexPiEquiv_mulVec]; rfl
    · rw [complexPiEquiv_add, complexPiEquiv_mulVec]; simp [L, L₂]
  rw [heq]; exact hasGaussianLaw_add_const (hJoint.map_fun L) _

/-- Vanishing pseudo-cross-covariance between the LMMSE estimation error $X - \hat{X}$ and
the linear Gaussian observation $Y = H X + W$. -/
theorem pseudoCrossCov_sub_clmmseEst_eq_zero {P : Measure Ω}
    {μ_X : n → ℂ} {S_XX : Matrix n n ℂ} {S_WW : Matrix m m ℂ} (H : Matrix m n ℂ)
    {X : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hS_XX : S_XX.PosSemidef) (hS_WW : S_WW.PosDef)
    (hX : HasLaw X (circularComplexGaussian μ_X S_XX) P)
    (hW : HasLaw W (circularComplexGaussian 0 S_WW) P)
    (hXW : X ⟂ᵢ[P] W) (i : n) (j : m) :
    ∫ ω, (X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
        (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i) *
      ((H *ᵥ X ω + W ω) j - (H *ᵥ μ_X) j) ∂P = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hXlp := memLp_of_hasLaw_circularComplexGaussian hX
  have hWlp := memLp_of_hasLaw_circularComplexGaussian hW
  have hXint : ∀ k, Integrable (fun ω ↦ X ω k) P := fun k ↦ (hXlp k).integrable one_le_two
  have hXmean := cvecMean_of_hasLaw_circularComplexGaussian hX
  have hWmean := cvecMean_of_hasLaw_circularComplexGaussian hW
  let K : Matrix n m ℂ := clmmseGain (S_XX * Hᴴ) (H * S_XX * Hᴴ + S_WW)
  let I_KH : Matrix n n ℂ := 1 - K * H
  let Xc : Ω → n → ℂ := fun ω ↦ X ω - μ_X
  have hXc : ∀ k, MemLp (fun ω ↦ Xc ω k) 2 P := fun k ↦ (hXlp k).sub (memLp_const (μ_X k))
  have hXc_mean0 : ∀ k, ∫ ω, Xc ω k ∂P = 0 := fun k ↦ by
    simp only [Xc, Pi.sub_apply]
    rw [integral_sub (hXint k) (integrable_const _), integral_const, probReal_univ, one_smul,
      ← cvecMean_apply, hXmean, sub_self]
  have hW_mean0 : ∀ r, ∫ ω, W ω r ∂P = 0 := fun r ↦ by
    rw [← cvecMean_apply, hWmean, Pi.zero_apply]
  have hE_split : ∀ ω, X ω i - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) i =
      (∑ k : n, I_KH i k * Xc ω k) - (∑ r : m, K i r * W ω r) := by
    intro ω
    have hvec : X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) =
        I_KH *ᵥ Xc ω - K *ᵥ W ω := by
      refine funext fun a ↦ ?_
      simp only [linClmmseEst, linObs, clmmseEst_def, K, I_KH, Xc, Pi.sub_apply, Pi.add_apply,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec]; ring
    simpa [Matrix.mulVec, dotProduct] using congrFun hvec i
  have hY_split : ∀ ω, linObs H X W ω j - (H *ᵥ μ_X) j =
      (∑ l : n, H j l * Xc ω l) + W ω j := by
    intro ω
    have hvec : linObs H X W ω - H *ᵥ μ_X = H *ᵥ Xc ω + W ω := by
      refine funext fun b ↦ ?_
      simp only [linObs, Xc, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_sub]; ring
    simpa [Matrix.mulVec, dotProduct] using congrFun hvec j
  let S_E1 : Ω → ℂ := fun ω ↦ ∑ k : n, I_KH i k * Xc ω k
  let S_E2 : Ω → ℂ := fun ω ↦ ∑ r : m, K i r * W ω r
  let S_Y1 : Ω → ℂ := fun ω ↦ ∑ l : n, H j l * Xc ω l
  have h_AC : Integrable (fun ω ↦ S_E1 ω * S_Y1 ω) P :=
    integrable_sum_mul_sum Finset.univ Finset.univ _ _ _ _ fun k _ l _ ↦
      (hXc k).integrable_mul (hXc l)
  have h_AD : Integrable (fun ω ↦ S_E1 ω * W ω j) P :=
    integrable_sum_mul Finset.univ _ _ _ fun k _ ↦ (hXc k).integrable_mul (hWlp j)
  have h_BC : Integrable (fun ω ↦ S_E2 ω * S_Y1 ω) P :=
    integrable_sum_mul_sum Finset.univ Finset.univ _ _ _ _ fun r _ l _ ↦
      (hWlp r).integrable_mul (hXc l)
  have h_BD : Integrable (fun ω ↦ S_E2 ω * W ω j) P :=
    integrable_sum_mul Finset.univ _ _ _ fun r _ ↦ (hWlp r).integrable_mul (hWlp j)
  have h_lhs : Integrable (fun ω ↦ S_E1 ω * S_Y1 ω + S_E1 ω * W ω j) P := h_AC.add h_AD
  have h_rhs : Integrable (fun ω ↦ S_E2 ω * S_Y1 ω + S_E2 ω * W ω j) P := h_BC.add h_BD
  have hpt : (fun ω ↦ (X ω i - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) i) *
      (linObs H X W ω j - (H *ᵥ μ_X) j)) =
      fun ω ↦ (S_E1 ω * S_Y1 ω + S_E1 ω * W ω j) - (S_E2 ω * S_Y1 ω + S_E2 ω * W ω j) := by
    ext ω; dsimp only [S_E1, S_E2, S_Y1]; rw [hE_split ω, hY_split ω]; ring
  change ∫ ω, (X ω i - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) i) *
    (linObs H X W ω j - (H *ᵥ μ_X) j) ∂P = 0
  rw [hpt, integral_sub h_lhs h_rhs, integral_add h_AC h_AD, integral_add h_BC h_BD]
  have hAC0 : ∫ ω, S_E1 ω * S_Y1 ω ∂P = 0 :=
    integral_sum_mul_sum_eq_zero Finset.univ Finset.univ _ _ _ _
      (fun k _ l _ ↦ (hXc k).integrable_mul (hXc l))
      (fun k _ l _ ↦ pseudoCov_of_hasLaw_circularComplexGaussian hS_XX hX k l)
  have hAD0 : ∫ ω, S_E1 ω * W ω j ∂P = 0 :=
    integral_sum_mul_eq_zero Finset.univ _ _ _ (fun k _ ↦ (hXc k).integrable_mul (hWlp j))
      (fun k _ ↦ by
        have hm := integrable_centered_complex_mul_of_indepFun hXlp hWlp hXW μ_X 0 k j
        simp only [Pi.zero_apply, sub_zero] at hm
        have h0 : ∫ ω, (X ω k - μ_X k) ∂P = 0 := hXc_mean0 k
        change ∫ ω, (X ω k - μ_X k) * W ω j ∂P = 0; rw [hm, h0, zero_mul])
  have hBC0 : ∫ ω, S_E2 ω * S_Y1 ω ∂P = 0 :=
    integral_sum_mul_sum_eq_zero Finset.univ Finset.univ _ _ _ _
      (fun r _ l _ ↦ (hWlp r).integrable_mul (hXc l))
      (fun r _ l _ ↦ by
        have hm := integrable_centered_complex_mul_of_indepFun hWlp hXlp hXW.symm 0 μ_X r l
        simp only [Pi.zero_apply, sub_zero] at hm
        change ∫ ω, W ω r * (X ω l - μ_X l) ∂P = 0; rw [hm, hW_mean0 r, zero_mul])
  have hBD0 : ∫ ω, S_E2 ω * W ω j ∂P = 0 :=
    integral_sum_mul_eq_zero Finset.univ _ _ _ (fun r _ ↦ (hWlp r).integrable_mul (hWlp j))
      (fun r _ ↦ by simpa using pseudoCov_of_hasLaw_circularComplexGaussian hS_WW.posSemidef hW r j)
  rw [hAC0, hAD0, hBC0, hBD0]; ring

/-- **Statistical independence of LMMSE error and observation**: in the circularly symmetric
complex Gaussian linear model $Y = H X + W$ with $S_{XX} \succeq 0$ and $S_{WW} \succ 0$,
the estimation error $X - \hat{X}$ is independent of $Y$. -/
theorem indepFun_sub_clmmseEst_of_circularComplexGaussian {P : Measure Ω}
    {μ_X : n → ℂ} {S_XX : Matrix n n ℂ} {S_WW : Matrix m m ℂ} (H : Matrix m n ℂ)
    {X : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hS_XX : S_XX.PosSemidef) (hS_WW : S_WW.PosDef)
    (hX : HasLaw X (circularComplexGaussian μ_X S_XX) P)
    (hW : HasLaw W (circularComplexGaussian 0 S_WW) P)
    (hXW : X ⟂ᵢ[P] W) :
    (fun ω ↦ X ω - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
      (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω)) ⟂ᵢ[P] (fun ω ↦ H *ᵥ X ω + W ω) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨hXlp, hYlp, _, hYmean, _, _, hYY_pd, hXhat_eq⟩ :=
    linear_model_moments H hS_XX hS_WW hX hW hXW
  have hXint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hXlp i).integrable one_le_two
  have hEst_lp : ∀ i, MemLp (fun ω ↦ linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) i) 2 P := by
    intro i; simp_rw [hXhat_eq]; exact memLp_clmmseEst _ _ _ _ hYlp i
  have hElp : ∀ i, MemLp (fun ω ↦ (X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) i) 2 P :=
    fun i ↦ (hXlp i).sub (hEst_lp i)
  have hEmean : cvecMean P (fun ω ↦ X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) = 0 := by
    rw [cvecMean_sub hXint fun i ↦ (hEst_lp i).integrable one_le_two]
    have hmean_est : cvecMean P (fun ω ↦ linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) =
        cvecMean P X := by
      simp_rw [hXhat_eq]; exact cvecMean_clmmseEst X fun j ↦ (hYlp j).integrable one_le_two
    rw [hmean_est, sub_self]
  have hEY_uncorr : IsCVecUncorrelated P
      (fun ω ↦ X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) (linObs H X W) := by
    have heq : (fun ω ↦ X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) =
        fun ω ↦ X ω - clmmseEst (cvecMean P X) (cvecMean P (linObs H X W))
          (cvecCrossCov P X (linObs H X W)) (cvecCov P (linObs H X W)) (linObs H X W ω) := by
      ext ω i; rw [hXhat_eq ω]
    rw [heq]; exact isCVecUncorrelated_sub_clmmseEst_of_posDef hXlp hYlp hYY_pd
  have hJoint := hasGaussianLaw_sub_clmmseEst_prod H hX hW hXW
  have hcov0 : ∀ (a : n ⊕ n) (b : m ⊕ m),
      cov[fun ω ↦ complexPiEquiv n (X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) a,
        fun ω ↦ complexPiEquiv m (linObs H X W ω) b; P] = 0 := by
    intro a b
    have hquads : ∀ (i : n) (j : m),
        cov[fun ω ↦ (X ω i - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) i).re,
          fun ω ↦ (linObs H X W ω j).re; P] = 0 ∧
        cov[fun ω ↦ (X ω i - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) i).re,
          fun ω ↦ (linObs H X W ω j).im; P] = 0 ∧
        cov[fun ω ↦ (X ω i - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) i).im,
          fun ω ↦ (linObs H X W ω j).re; P] = 0 ∧
        cov[fun ω ↦ (X ω i - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω) i).im,
          fun ω ↦ (linObs H X W ω j).im; P] = 0 := by
      intro i j
      have hc : ∫ ω, ((X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) i -
          cvecMean P (fun ω ↦ X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) i) *
          star (linObs H X W ω j - cvecMean P (linObs H X W) j) ∂P = 0 := by
        simpa [cvecCrossCov_apply] using (isCVecUncorrelated_iff _ _ _).mp hEY_uncorr i j
      have hp : ∫ ω, ((X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) i -
          cvecMean P (fun ω ↦ X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) i) *
          (linObs H X W ω j - cvecMean P (linObs H X W) j) ∂P = 0 := by
        rw [hEmean, hYmean]
        simpa using pseudoCrossCov_sub_clmmseEst_eq_zero H hS_XX hS_WW hX hW hXW i j
      simpa using real_cov_quadrants_of_complex_eq hElp hYlp i j 0 hc hp
    rcases a with i | i <;> rcases b with j | j
    · exact (hquads i j).1
    · exact (hquads i j).2.1
    · exact (hquads i j).2.2.1
    · exact (hquads i j).2.2.2
  have hind_real := HasGaussianLaw.indepFun_of_covariance_eval hJoint hcov0
  have hcomp_E : (fun ω ↦ X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) =
      (complexPiMeasurableEquiv n).symm ∘
        (fun ω ↦ complexPiEquiv n (X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω))) :=
    funext fun _ ↦ rfl
  have hcomp_Y : linObs H X W =
      (complexPiMeasurableEquiv m).symm ∘ (fun ω ↦ complexPiEquiv m (linObs H X W ω)) :=
    funext fun _ ↦ rfl
  change (fun ω ↦ X ω - linClmmseEst μ_X S_XX S_WW H (linObs H X W ω)) ⟂ᵢ[P] linObs H X W
  rw [hcomp_E, hcomp_Y]
  exact hind_real.comp (complexPiMeasurableEquiv n).symm.measurable
    (complexPiMeasurableEquiv m).symm.measurable

private lemma norm_sq_add_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a * star b).re + ‖b‖ ^ 2 := by
  rw [norm_sq_eq_re_mul_star, norm_sq_eq_re_mul_star, norm_sq_eq_re_mul_star]
  simp only [star_add, add_mul, mul_add, Complex.add_re, RCLike.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]; ring

/-- **Exact Pythagorean MSE decomposition for arbitrary measurable $L^2$ estimators**:
$\mathbb{E}_P[\|X - f(Y)\|_2^2] = \mathbb{E}_P[\|X - \hat{X}\|_2^2] +
\mathbb{E}_P[\|\hat{X} - f(Y)\|_2^2]$ in the circularly symmetric complex Gaussian linear model. -/
theorem integral_norm_sq_sub_measurable_eq {P : Measure Ω}
    {μ_X : n → ℂ} {S_XX : Matrix n n ℂ} {S_WW : Matrix m m ℂ} (H : Matrix m n ℂ)
    {X : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hS_XX : S_XX.PosSemidef) (hS_WW : S_WW.PosDef)
    (hX : HasLaw X (circularComplexGaussian μ_X S_XX) P)
    (hW : HasLaw W (circularComplexGaussian 0 S_WW) P)
    (hXW : X ⟂ᵢ[P] W) (f : (m → ℂ) → (n → ℂ))
    (hf : Measurable f) (hf_lp : ∀ i, MemLp (fun ω ↦ f (H *ᵥ X ω + W ω) i) 2 P) :
    ∫ ω, ∑ i : n, ‖X ω i - f (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P =
      (∫ ω, ∑ i : n, ‖X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
        (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P) +
      (∫ ω, ∑ i : n, ‖clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
        (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i - f (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨hXlp, hYlp, _, _, _, _, _, hXhat_eq⟩ :=
    linear_model_moments H hS_XX hS_WW hX hW hXW
  have hXint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hXlp i).integrable one_le_two
  let est : (m → ℂ) → (n → ℂ) := linClmmseEst μ_X S_XX S_WW H
  have hEst_lp : ∀ i, MemLp (fun ω ↦ est (linObs H X W ω) i) 2 P := by
    intro i; simp_rw [est, linClmmseEst, hXhat_eq]; exact memLp_clmmseEst _ _ _ _ hYlp i
  have hElp : ∀ i, MemLp (fun ω ↦ X ω i - est (linObs H X W ω) i) 2 P :=
    fun i ↦ (hXlp i).sub (hEst_lp i)
  have hGlp : ∀ i, MemLp (fun ω ↦ est (linObs H X W ω) i - f (linObs H X W ω) i) 2 P :=
    fun i ↦ (hEst_lp i).sub (hf_lp i)
  have hEmean : cvecMean P (fun ω ↦ X ω - est (linObs H X W ω)) = 0 := by
    rw [cvecMean_sub hXint fun i ↦ (hEst_lp i).integrable one_le_two]
    have hmean_est : cvecMean P (fun ω ↦ est (linObs H X W ω)) = cvecMean P X := by
      simp_rw [est, linClmmseEst, hXhat_eq]
      exact cvecMean_clmmseEst X fun j ↦ (hYlp j).integrable one_le_two
    rw [hmean_est, sub_self]
  have hEY := indepFun_sub_clmmseEst_of_circularComplexGaussian H hS_XX hS_WW hX hW hXW
  have h_cross_zero : ∀ i : n, ∫ ω, 2 * ((X ω i - est (linObs H X W ω) i) *
      star (est (linObs H X W ω) i - f (linObs H X W ω) i)).re ∂P = 0 := by
    intro i
    have hprod : Integrable (fun ω ↦ (X ω i - est (linObs H X W ω) i) *
        star (est (linObs H X W ω) i - f (linObs H X W ω) i)) P :=
      (hElp i).integrable_mul (hGlp i).star
    rw [integral_const_mul, integral_re_eq_re_integral hprod]
    have hind_i : (fun ω ↦ X ω i - est (linObs H X W ω) i) ⟂ᵢ[P]
        (fun ω ↦ star (est (linObs H X W ω) i - f (linObs H X W ω) i)) := by
      have hg_meas : Measurable (fun y : m → ℂ ↦ star (est y i - f y i)) :=
        continuous_star.measurable.comp
          ((measurable_pi_apply i).comp ((measurable_clmmseEst _ _ _ _).sub hf))
      exact hEY.comp (measurable_pi_apply i) hg_meas
    rw [hind_i.integral_fun_mul_eq_mul_integral (hElp i).aestronglyMeasurable
      (hGlp i).star.aestronglyMeasurable]
    have hEi0 : ∫ ω, (X ω i - est (linObs H X W ω) i) ∂P = 0 := by
      have h0 := congrFun hEmean i; simpa [cvecMean_apply] using h0
    rw [hEi0, zero_mul, Complex.zero_re, mul_zero]
  have hint_E : ∀ i : n, Integrable (fun ω ↦ ‖X ω i - est (linObs H X W ω) i‖ ^ 2) P :=
    fun i ↦ (hElp i).integrable_norm_pow (by norm_num)
  have hint_G : ∀ i : n,
      Integrable (fun ω ↦ ‖est (linObs H X W ω) i - f (linObs H X W ω) i‖ ^ 2) P :=
    fun i ↦ (hGlp i).integrable_norm_pow (by norm_num)
  have hint_cross : ∀ i : n, Integrable (fun ω ↦ 2 * ((X ω i - est (linObs H X W ω) i) *
      star (est (linObs H X W ω) i - f (linObs H X W ω) i)).re) P :=
    fun i ↦ ((hElp i).integrable_mul (hGlp i).star).re.const_mul 2
  have hint_EG : ∀ i : n, Integrable (fun ω ↦ ‖X ω i - est (linObs H X W ω) i‖ ^ 2 +
      2 * ((X ω i - est (linObs H X W ω) i) *
        star (est (linObs H X W ω) i - f (linObs H X W ω) i)).re) P :=
    fun i ↦ (hint_E i).add (hint_cross i)
  have hint_Xf : ∀ i : n, Integrable (fun ω ↦ ‖X ω i - f (linObs H X W ω) i‖ ^ 2) P :=
    fun i ↦ ((hXlp i).sub (hf_lp i)).integrable_norm_pow (by norm_num)
  change (∫ ω, ∑ i : n, ‖X ω i - f (linObs H X W ω) i‖ ^ 2 ∂P) =
    (∫ ω, ∑ i : n, ‖X ω i - est (linObs H X W ω) i‖ ^ 2 ∂P) +
      (∫ ω, ∑ i : n, ‖est (linObs H X W ω) i - f (linObs H X W ω) i‖ ^ 2 ∂P)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_Xf i,
    integral_finsetSum Finset.univ fun i _ ↦ hint_E i,
    integral_finsetSum Finset.univ fun i _ ↦ hint_G i, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt : (fun ω ↦ ‖X ω i - f (linObs H X W ω) i‖ ^ 2) =
      fun ω ↦ (‖X ω i - est (linObs H X W ω) i‖ ^ 2 +
        2 * ((X ω i - est (linObs H X W ω) i) *
          star (est (linObs H X W ω) i - f (linObs H X W ω) i)).re) +
        ‖est (linObs H X W ω) i - f (linObs H X W ω) i‖ ^ 2 := by
    ext ω
    have hsplit : X ω i - f (linObs H X W ω) i =
        (X ω i - est (linObs H X W ω) i) + (est (linObs H X W ω) i - f (linObs H X W ω) i) := by
      ring
    rw [hsplit, norm_sq_add_complex]
  rw [hpt, integral_add (hint_EG i) (hint_G i),
    integral_add (hint_E i) (hint_cross i), h_cross_zero i, add_zero]

/-- **Global Bayesian MMSE optimality**: in the circularly symmetric complex Gaussian linear
model $Y = H X + W$ with $S_{XX} \succeq 0$ and $S_{WW} \succ 0$, `clmmseEst` minimizes
expected squared Euclidean error among ALL measurable $L^2$ functions `f : (m → ℂ) → (n → ℂ)`. -/
theorem integral_norm_sq_sub_clmmseEst_le_measurable {P : Measure Ω}
    {μ_X : n → ℂ} {S_XX : Matrix n n ℂ} {S_WW : Matrix m m ℂ} (H : Matrix m n ℂ)
    {X : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hS_XX : S_XX.PosSemidef) (hS_WW : S_WW.PosDef)
    (hX : HasLaw X (circularComplexGaussian μ_X S_XX) P)
    (hW : HasLaw W (circularComplexGaussian 0 S_WW) P)
    (hXW : X ⟂ᵢ[P] W) (f : (m → ℂ) → (n → ℂ))
    (hf : Measurable f) (hf_lp : ∀ i, MemLp (fun ω ↦ f (H *ᵥ X ω + W ω) i) 2 P) :
    ∫ ω, ∑ i : n, ‖X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
      (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P ≤
      ∫ ω, ∑ i : n, ‖X ω i - f (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P := by
  rw [integral_norm_sq_sub_measurable_eq H hS_XX hS_WW hX hW hXW f hf hf_lp]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Almost-everywhere uniqueness of the Bayesian MMSE estimator**: a measurable $L^2$ estimator
`f(Y)` achieves the circularly symmetric complex Gaussian minimum MSE if and only if
`f(Y) = Xhat` almost everywhere under `P`. -/
theorem integral_norm_sq_sub_clmmseEst_eq_iff_ae_eq {P : Measure Ω}
    {μ_X : n → ℂ} {S_XX : Matrix n n ℂ} {S_WW : Matrix m m ℂ} (H : Matrix m n ℂ)
    {X : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hS_XX : S_XX.PosSemidef) (hS_WW : S_WW.PosDef)
    (hX : HasLaw X (circularComplexGaussian μ_X S_XX) P)
    (hW : HasLaw W (circularComplexGaussian 0 S_WW) P)
    (hXW : X ⟂ᵢ[P] W) (f : (m → ℂ) → (n → ℂ))
    (hf : Measurable f) (hf_lp : ∀ i, MemLp (fun ω ↦ f (H *ᵥ X ω + W ω) i) 2 P) :
    (∫ ω, ∑ i : n, ‖X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
        (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P =
      ∫ ω, ∑ i : n, ‖X ω i - f (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P) ↔
      ∀ᵐ ω ∂P, f (H *ᵥ X ω + W ω) =
        clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ) (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨_, hYlp, _, _, _, _, _, hXhat_eq⟩ :=
    linear_model_moments H hS_XX hS_WW hX hW hXW
  let est : (m → ℂ) → (n → ℂ) := linClmmseEst μ_X S_XX S_WW H
  have hEst_lp : ∀ i, MemLp (fun ω ↦ est (linObs H X W ω) i) 2 P := by
    intro i; simp_rw [est, linClmmseEst, hXhat_eq]; exact memLp_clmmseEst _ _ _ _ hYlp i
  have hint_diff :
      Integrable (fun ω ↦ ∑ i : n, ‖est (linObs H X W ω) i - f (linObs H X W ω) i‖ ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((hEst_lp i).sub (hf_lp i)).integrable_norm_pow (by norm_num)
  rw [integral_norm_sq_sub_measurable_eq H hS_XX hS_WW hX hW hXW f hf hf_lp]
  change (∫ ω, ∑ i : n, ‖X ω i - est (linObs H X W ω) i‖ ^ 2 ∂P) =
      (∫ ω, ∑ i : n, ‖X ω i - est (linObs H X W ω) i‖ ^ 2 ∂P) +
        (∫ ω, ∑ i : n, ‖est (linObs H X W ω) i - f (linObs H X W ω) i‖ ^ 2 ∂P) ↔
      ∀ᵐ ω ∂P, f (linObs H X W ω) = est (linObs H X W ω)
  rw [eq_comm, add_eq_left,
    integral_eq_zero_iff_of_nonneg (fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hint_diff]
  refine Filter.eventually_congr (.of_forall fun ω ↦ ?_)
  simp only [Pi.zero_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h; ext i
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))))).symm
  · intro h i _; rw [h, sub_self, norm_zero]; norm_num

end BayesianMMSE

/-! ### Section 2: Concrete `Fin 2` existence and nonlinear sharpness witnesses -/

section ConcreteFinTwoGaussianWitnesses

/-- **Concrete `Fin 2` Bayesian MMSE existence witness**: constructs a probability space supporting
independent complex Gaussian vectors $X \sim \mathcal{CN}(\mu_X, S_{XX})$ and
$W \sim \mathcal{CN}(0, S_{WW})$ with $S_{XX} \succ 0$, $S_{WW} \succ 0$, nonzero
complex mean $\mu_X$, and complex channel $H$, verifying independence $(X - \hat{X}) \perp Y$,
strict MSE improvement over the prior mean estimator, and global optimality over all measurable
$L^2$ estimators. -/
theorem exists_circularComplexGaussian_mmse_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (μ_X : Fin 2 → ℂ) (S_XX S_WW H : Matrix (Fin 2) (Fin 2) ℂ)
        (X W : Ω → Fin 2 → ℂ),
        S_XX.PosSemidef ∧ S_WW.PosDef ∧
        HasLaw X (circularComplexGaussian μ_X S_XX) P ∧
        HasLaw W (circularComplexGaussian 0 S_WW) P ∧
        X ⟂ᵢ[P] W ∧
        (fun ω ↦ X ω - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
          (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω)) ⟂ᵢ[P] (fun ω ↦ H *ᵥ X ω + W ω) ∧
        0 < ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
          (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P ∧
        ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
          (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P <
          ∫ ω, ∑ i : Fin 2, ‖X ω i - μ_X i‖ ^ 2 ∂P ∧
        ∀ (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)), Measurable f →
          (∀ i, MemLp (fun ω ↦ f (H *ᵥ X ω + W ω) i) 2 P) →
          ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
            (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P ≤
            ∫ ω, ∑ i : Fin 2, ‖X ω i - f (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P := by
  let μ_X : Fin 2 → ℂ := ![1 + Complex.I, -2 * Complex.I]
  let S_XX : Matrix (Fin 2) (Fin 2) ℂ := 1
  let S_WW : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
  have hS_XX : S_XX.PosSemidef := Matrix.PosSemidef.one
  have hS_WW : S_WW.PosDef := Matrix.PosDef.one
  let μ_pair : Fin 2 → Measure (Fin 2 → ℂ) :=
    ![circularComplexGaussian μ_X S_XX, circularComplexGaussian 0 S_WW]
  have : ∀ i : Fin 2, IsProbabilityMeasure (μ_pair i) := fun i ↦ by
    fin_cases i <;> exact isProbabilityMeasure_circularComplexGaussian _ _
  obtain ⟨Ω, mΩ, P, Z, _, hZ_law, hZ_indep, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Fin 2 ↦ (Fin 2 → ℂ)) μ_pair
  let X : Ω → Fin 2 → ℂ := Z 0
  let W : Ω → Fin 2 → ℂ := Z 1
  have hX : HasLaw X (circularComplexGaussian μ_X S_XX) P := by
    simpa [X, μ_pair] using hZ_law 0
  have hW : HasLaw W (circularComplexGaussian 0 S_WW) P := by
    simpa [W, μ_pair] using hZ_law 1
  have hXW : X ⟂ᵢ[P] W := hZ_indep.indepFun (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨hXlp, hYlp, hXmean, _, hXYcross, hYcov, hYY_pd, hXhat_eq⟩ :=
    linear_model_moments H hS_XX hS_WW hX hW hXW
  have hS_YY_mat : H * S_XX * Hᴴ + S_WW = !![3, Complex.I; -Complex.I, 2] := by
    ext i j
    simp only [H, S_XX, S_WW, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  have hS_YY_inv : (H * S_XX * Hᴴ + S_WW)⁻¹ =
      (1 / 5 : ℂ) • !![2, -Complex.I; Complex.I, 3] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hS_YY_mat]; ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> norm_num [Complex.I_sq]
  have hmse_est :
      ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
        (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P = 1 := by
    have hrewrite : (fun ω ↦ ∑ i : Fin 2, ‖X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
          (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i‖ ^ 2) =
        fun ω ↦ ∑ i : Fin 2, ‖X ω i - clmmseEst (cvecMean P X)
          (cvecMean P (fun ω ↦ H *ᵥ X ω + W ω))
          (cvecCrossCov P X (fun ω ↦ H *ᵥ X ω + W ω))
          (cvecCov P (fun ω ↦ H *ᵥ X ω + W ω)) (H *ᵥ X ω + W ω) i‖ ^ 2 := by
      ext ω; simp_rw [hXhat_eq]
    rw [hrewrite, integral_norm_sq_sub_clmmseEst_of_posDef hXlp hYlp hYY_pd,
      cvecCov_of_hasLaw_circularComplexGaussian hS_XX hX, hXYcross, hYcov, hS_YY_inv]
    have hschur : (S_XX - S_XX * Hᴴ * ((1 / 5 : ℂ) • !![2, -Complex.I; Complex.I, 3]) *
        (S_XX * Hᴴ)ᴴ) = (1 / 5 : ℂ) • !![3, -Complex.I; Complex.I, 2] := by
      ext i j
      simp only [S_XX, H, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp <;> ring_nf
    rw [hschur, Matrix.trace_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Complex.add_re, Complex.mul_re]; norm_num
  have hmse_prior : ∫ ω, ∑ i : Fin 2, ‖X ω i - μ_X i‖ ^ 2 ∂P = 2 := by
    have hconst := integral_norm_sq_sub_const_eq hXlp μ_X
    rw [hXmean, cvecCov_of_hasLaw_circularComplexGaussian hS_XX hX] at hconst
    simpa [S_XX, Matrix.trace_fin_two] using hconst
  refine ⟨Ω, mΩ, P, hP, μ_X, S_XX, S_WW, H, X, W, hS_XX, hS_WW, hX, hW, hXW,
    indepFun_sub_clmmseEst_of_circularComplexGaussian H hS_XX hS_WW hX hW hXW,
    ?_, ?_, fun f hf hf_lp ↦ integral_norm_sq_sub_clmmseEst_le_measurable H hS_XX hS_WW hX hW hXW
      f hf hf_lp⟩
  · rw [hmse_est]; norm_num
  · rw [hmse_est, hmse_prior]; norm_num

private lemma cvecMean_two_sgn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : Fin 4 → Ω → Bool)
    (h_int : ∀ k : Fin 4, ∫ ω, (if B k ω then (1 : ℂ) else -1) ∂P = 0)
    (c : ℂ) (k₁ k₂ : Fin 4) :
    cvecMean P (fun ω ↦ ![c * (if B k₁ ω then (1 : ℂ) else -1),
      c * (if B k₂ ω then (1 : ℂ) else -1)]) = 0 := by
  ext i; rw [cvecMean_apply]
  fin_cases i
  · change ∫ ω, c * (if B k₁ ω then (1 : ℂ) else -1) ∂P = 0
    rw [integral_const_mul, h_int k₁, mul_zero]
  · change ∫ ω, c * (if B k₂ ω then (1 : ℂ) else -1) ∂P = 0
    rw [integral_const_mul, h_int k₂, mul_zero]

private lemma cvecCov_two_sgn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : Fin 4 → Ω → Bool)
    (h_int : ∀ k : Fin 4, ∫ ω, (if B k ω then (1 : ℂ) else -1) ∂P = 0)
    (h_ind : ∀ {k l : Fin 4}, k ≠ l →
      ∫ ω, (if B k ω then (1 : ℂ) else -1) * star (if B l ω then (1 : ℂ) else -1) ∂P = 0)
    (c : ℂ) {k₁ k₂ : Fin 4} (hk : k₁ ≠ k₂) :
    cvecCov P (fun ω ↦ ![c * (if B k₁ ω then (1 : ℂ) else -1),
      c * (if B k₂ ω then (1 : ℂ) else -1)]) =
      (c * star c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let sgn : Bool → ℂ := fun b ↦ if b then 1 else -1
  let V : Ω → Fin 2 → ℂ := fun ω ↦ ![c * sgn (B k₁ ω), c * sgn (B k₂ ω)]
  have hmean : cvecMean P V = 0 := cvecMean_two_sgn B h_int c k₁ k₂
  have hsq : ∀ k : Fin 4, ∫ ω, sgn (B k ω) * star (sgn (B k ω)) ∂P = 1 := fun k ↦ by
    have hpt : (fun ω ↦ sgn (B k ω) * star (sgn (B k ω))) = fun _ ↦ (1 : ℂ) := by
      ext ω; cases B k ω <;> simp [sgn]
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hsc : ∀ (k l : Fin 4),
      ∫ ω, (c * sgn (B k ω) - 0) * star (c * sgn (B l ω) - 0) ∂P =
        (c * star c) * ∫ ω, sgn (B k ω) * star (sgn (B l ω)) ∂P := fun k l ↦ by
    have hpt : (fun ω ↦ (c * sgn (B k ω) - 0) * star (c * sgn (B l ω) - 0)) =
        fun ω ↦ (c * star c) * (sgn (B k ω) * star (sgn (B l ω))) := by
      ext ω; simp [star_mul]; ring
    rw [hpt, integral_const_mul]
  change cvecCov P V = _
  ext i j; rw [cvecCov_apply, hmean]
  fin_cases i <;> fin_cases j
  · change ∫ ω, (c * sgn (B k₁ ω) - 0) * star (c * sgn (B k₁ ω) - 0) ∂P = (c * star c) * 1
    rw [hsc, hsq k₁, mul_one]
  · change ∫ ω, (c * sgn (B k₁ ω) - 0) * star (c * sgn (B k₂ ω) - 0) ∂P = (c * star c) * 0
    rw [hsc, h_ind hk, mul_zero]
  · change ∫ ω, (c * sgn (B k₂ ω) - 0) * star (c * sgn (B k₁ ω) - 0) ∂P = (c * star c) * 0
    rw [hsc, h_ind hk.symm, mul_zero]
  · change ∫ ω, (c * sgn (B k₂ ω) - 0) * star (c * sgn (B k₂ ω) - 0) ∂P = (c * star c) * 1
    rw [hsc, hsq k₂, mul_one]

/-- **Nonlinear sharpness witness on `Fin 2`**:
1. In the circularly symmetric complex Gaussian linear model, there exists an explicit measurable
   $L^2$ nonlinear estimator whose MSE is strictly larger than `clmmseEst`.
2. When the Gaussian assumption is dropped (with $X \perp W$ and $S_{WW} \succ 0$), there
   exists a concrete `Fin 2` non-Gaussian model and a measurable $L^2$ nonlinear estimator whose
   MSE is strictly smaller than `clmmseEst`. -/
theorem exists_circularComplexGaussian_strict_suboptimal_nonlinear_fin_two :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (μ_X : Fin 2 → ℂ) (S_XX S_WW H : Matrix (Fin 2) (Fin 2) ℂ)
        (X W : Ω → Fin 2 → ℂ) (f_nl : (Fin 2 → ℂ) → (Fin 2 → ℂ)),
        S_XX.PosSemidef ∧ S_WW.PosDef ∧
        HasLaw X (circularComplexGaussian μ_X S_XX) P ∧
        HasLaw W (circularComplexGaussian 0 S_WW) P ∧
        X ⟂ᵢ[P] W ∧ Measurable f_nl ∧
        (∀ i, MemLp (fun ω ↦ f_nl (H *ᵥ X ω + W ω) i) 2 P) ∧
        ∫ ω, ∑ i : Fin 2, ‖X ω i - clmmseEst μ_X (H *ᵥ μ_X) (S_XX * Hᴴ)
          (H * S_XX * Hᴴ + S_WW) (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P <
          ∫ ω, ∑ i : Fin 2, ‖X ω i - f_nl (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P) ∧
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω'), IsProbabilityMeasure P' ∧
      ∃ (H' : Matrix (Fin 2) (Fin 2) ℂ) (X' W' : Ω' → Fin 2 → ℂ)
        (f_nl' : (Fin 2 → ℂ) → (Fin 2 → ℂ)),
        (cvecCov P' W').PosDef ∧ X' ⟂ᵢ[P'] W' ∧ Measurable f_nl' ∧
        (∀ i, MemLp (fun ω ↦ f_nl' (H' *ᵥ X' ω + W' ω) i) 2 P') ∧
        ∫ ω, ∑ i : Fin 2, ‖X' ω i - f_nl' (H' *ᵥ X' ω + W' ω) i‖ ^ 2 ∂P' <
          ∫ ω, ∑ i : Fin 2, ‖X' ω i - clmmseEst (cvecMean P' X')
            (cvecMean P' (fun ω ↦ H' *ᵥ X' ω + W' ω))
            (cvecCrossCov P' X' (fun ω ↦ H' *ᵥ X' ω + W' ω))
            (cvecCov P' (fun ω ↦ H' *ᵥ X' ω + W' ω)) (H' *ᵥ X' ω + W' ω) i‖ ^ 2 ∂P') := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, hP, μ_X, S_XX, S_WW, H, X, W, hS_XX, hS_WW, hX, hW, hXW, _, _, _, _⟩ :=
      exists_circularComplexGaussian_mmse_fin_two
    obtain ⟨_, hYlp, _, _, _, _, _, hXhat_eq⟩ :=
      linear_model_moments H hS_XX hS_WW hX hW hXW
    let est : (Fin 2 → ℂ) → (Fin 2 → ℂ) := linClmmseEst μ_X S_XX S_WW H
    let bump : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
      fun y ↦ ![(((1 + ‖y 0‖ ^ 2)⁻¹ : ℝ) : ℂ), 0]
    let f_nl : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun y ↦ est y + bump y
    have hbump_cont : Continuous bump := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact Complex.continuous_ofReal.comp
          (Continuous.inv₀ (by fun_prop) fun y ↦ by positivity)
      · exact continuous_const
    have hf_meas : Measurable f_nl :=
      (measurable_clmmseEst _ _ _ _).add hbump_cont.measurable
    have hEst_lp : ∀ i, MemLp (fun ω ↦ est (H *ᵥ X ω + W ω) i) 2 P := by
      intro i; simp_rw [est, linClmmseEst, hXhat_eq]; exact memLp_clmmseEst _ _ _ _ hYlp i
    have hbump_lp : ∀ i : Fin 2, MemLp (fun ω ↦ bump (H *ᵥ X ω + W ω) i) 2 P := fun i ↦ by
      have haesm : AEStronglyMeasurable (fun ω ↦ bump (H *ᵥ X ω + W ω) i) P :=
        ((continuous_apply i).comp hbump_cont).measurable.aestronglyMeasurable.comp_aemeasurable
          (aemeasurable_pi_iff.mpr fun j ↦ (hYlp j).aemeasurable)
      refine MemLp.of_bound haesm 1 (.of_forall fun ω ↦ ?_)
      fin_cases i
      · change ‖(((1 + ‖(H *ᵥ X ω + W ω) 0‖ ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖(H *ᵥ X ω + W ω) 0‖])
      · simp [bump]
    have hf_lp : ∀ i, MemLp (fun ω ↦ f_nl (H *ᵥ X ω + W ω) i) 2 P :=
      fun i ↦ (hEst_lp i).add (hbump_lp i)
    have hpyth := integral_norm_sq_sub_measurable_eq H hS_XX hS_WW hX hW hXW f_nl hf_meas hf_lp
    have hpos :
        0 < ∫ ω, ∑ i : Fin 2, ‖est (H *ᵥ X ω + W ω) i - f_nl (H *ᵥ X ω + W ω) i‖ ^ 2 ∂P := by
      have heq_bump : (fun ω ↦ ∑ i : Fin 2,
            ‖est (H *ᵥ X ω + W ω) i - f_nl (H *ᵥ X ω + W ω) i‖ ^ 2) =
          fun ω ↦ ‖bump (H *ᵥ X ω + W ω) 0‖ ^ 2 := by
        ext ω
        have h0 : est (H *ᵥ X ω + W ω) 0 - f_nl (H *ᵥ X ω + W ω) 0 = -bump (H *ᵥ X ω + W ω) 0 := by
          dsimp only [f_nl]; rw [Pi.add_apply, sub_add_cancel_left]
        have h1 : est (H *ᵥ X ω + W ω) 1 - f_nl (H *ᵥ X ω + W ω) 1 = 0 := by
          dsimp only [f_nl, bump]
          rw [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, sub_self]
        rw [Fin.sum_univ_two, h0, h1, norm_neg, norm_zero]; ring
      rw [heq_bump]
      have hint_b : Integrable (fun ω ↦ ‖bump (H *ᵥ X ω + W ω) 0‖ ^ 2) P :=
        (hbump_lp 0).integrable_norm_pow (by norm_num)
      rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sq_nonneg _) hint_b]
      have hsupp : Function.support (fun ω ↦ ‖bump (H *ᵥ X ω + W ω) 0‖ ^ 2) = Set.univ := by
        ext ω
        simp only [Function.mem_support, Set.mem_univ, iff_true, bump, Matrix.cons_val_zero,
          Complex.norm_real, Real.norm_eq_abs]; positivity
      rw [hsupp, measure_univ]; exact zero_lt_one
    refine ⟨Ω, mΩ, P, hP, μ_X, S_XX, S_WW, H, X, W, f_nl, hS_XX, hS_WW, hX, hW, hXW,
      hf_meas, hf_lp, ?_⟩
    linarith [hpyth]
  · let μ_b : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
    have hμ_prob : IsProbabilityMeasure μ_b := by
      constructor
      simp only [μ_b, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
        Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
      rw [show (1 : ENNReal) + 1 = 2 by norm_num]
      exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
    obtain ⟨Ω', mΩ', P', B, hB_meas, hB_law, hB_indep, hP'⟩ := exists_iid (Fin 4) μ_b
    let sgn : Bool → ℂ := fun b ↦ if b then 1 else -1
    let X' : Ω' → Fin 2 → ℂ := fun ω ↦ ![2 * sgn (B 0 ω), 2 * sgn (B 1 ω)]
    let W' : Ω' → Fin 2 → ℂ :=
      fun ω ↦ ![(1 / 2 : ℂ) * sgn (B 2 ω), (1 / 2 : ℂ) * sgn (B 3 ω)]
    let H' : Matrix (Fin 2) (Fin 2) ℂ := 1
    let f_nl' : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
      fun y ↦ ![if 0 ≤ (y 0).re then 2 else -2, if 0 ≤ (y 1).re then 2 else -2]
    have hX'W' : X' ⟂ᵢ[P'] W' := by
      have h01_23 : (fun ω ↦ (B 0 ω, B 1 ω)) ⟂ᵢ[P'] (fun ω ↦ (B 2 ω, B 3 ω)) := by
        have hind := hB_indep.indepFun_finset {0, 1} {2, 3} (by decide) hB_meas
        have hcomp01 : (fun ω ↦ (B 0 ω, B 1 ω)) =
            (fun f : ({0, 1} : Finset (Fin 4)) → Bool ↦ (f ⟨0, by decide⟩, f ⟨1, by decide⟩)) ∘
              (fun ω (i : ({0, 1} : Finset (Fin 4))) ↦ B i.1 ω) := rfl
        have hcomp23 : (fun ω ↦ (B 2 ω, B 3 ω)) =
            (fun f : ({2, 3} : Finset (Fin 4)) → Bool ↦ (f ⟨2, by decide⟩, f ⟨3, by decide⟩)) ∘
              (fun ω (i : ({2, 3} : Finset (Fin 4))) ↦ B i.1 ω) := rfl
        rw [hcomp01, hcomp23]
        exact hind.comp
          (measurable_of_finite
            (f := fun f : ({0, 1} : Finset (Fin 4)) → Bool ↦ (f ⟨0, by decide⟩, f ⟨1, by decide⟩)))
          (measurable_of_finite
            (f := fun f : ({2, 3} : Finset (Fin 4)) → Bool ↦ (f ⟨2, by decide⟩, f ⟨3, by decide⟩)))
      have hX'_comp : X' = (fun p : Bool × Bool ↦ ![2 * sgn p.1, 2 * sgn p.2]) ∘
          (fun ω ↦ (B 0 ω, B 1 ω)) := rfl
      have hW'_comp : W' = (fun p : Bool × Bool ↦
          ![(1 / 2 : ℂ) * sgn p.1, (1 / 2 : ℂ) * sgn p.2]) ∘ (fun ω ↦ (B 2 ω, B 3 ω)) := rfl
      rw [hX'_comp, hW'_comp]
      exact h01_23.comp
        (measurable_of_finite (f := fun p : Bool × Bool ↦ ![2 * sgn p.1, 2 * sgn p.2]))
        (measurable_of_finite
          (f := fun p : Bool × Bool ↦ ![(1 / 2 : ℂ) * sgn p.1, (1 / 2 : ℂ) * sgn p.2]))
    have h_sgn_int : ∀ k : Fin 4, ∫ ω, sgn (B k ω) ∂P' = 0 := fun k ↦ by
      have hcomp : (fun ω ↦ sgn (B k ω)) = sgn ∘ B k := rfl
      rw [hcomp, (hB_law k).integral_comp (measurable_of_finite (f := sgn)).aestronglyMeasurable]
      simp only [μ_b, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, Complex.real_smul]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
        integral_dirac]; simp [sgn]
    have h_sgn_indep : ∀ {k l : Fin 4}, k ≠ l →
        ∫ ω, sgn (B k ω) * star (sgn (B l ω)) ∂P' = 0 := by
      intro k l hkl
      have hind := (hB_indep.indepFun hkl).comp
        (measurable_of_finite (f := sgn)) (measurable_of_finite (f := fun b ↦ star (sgn b)))
      change ∫ ω, (sgn ∘ B k) ω * ((fun b ↦ star (sgn b)) ∘ B l) ω ∂P' = 0
      rw [hind.integral_fun_mul_eq_mul_integral
        ((measurable_of_finite (f := sgn)).comp (hB_meas k)).aestronglyMeasurable
        ((measurable_of_finite (f := fun b ↦ star (sgn b))).comp (hB_meas l)).aestronglyMeasurable]
      dsimp only [Function.comp_apply]
      rw [h_sgn_int k, zero_mul]
    have hX'lp : ∀ i : Fin 2, MemLp (fun ω ↦ X' ω i) 2 P' := fun i ↦ by
      refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) 4 (.of_forall fun ω ↦ ?_)
      · fin_cases i
        · exact (measurable_of_finite (f := fun b : Bool ↦ (2 : ℂ) * sgn b)).comp (hB_meas 0)
        · exact (measurable_of_finite (f := fun b : Bool ↦ (2 : ℂ) * sgn b)).comp (hB_meas 1)
      · fin_cases i <;> simp [X', sgn] <;> split_ifs <;> norm_num
    have hW'lp : ∀ j : Fin 2, MemLp (fun ω ↦ W' ω j) 2 P' := fun j ↦ by
      refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) 1 (.of_forall fun ω ↦ ?_)
      · fin_cases j
        · exact (measurable_of_finite (f := fun b : Bool ↦ (1 / 2 : ℂ) * sgn b)).comp (hB_meas 2)
        · exact (measurable_of_finite (f := fun b : Bool ↦ (1 / 2 : ℂ) * sgn b)).comp (hB_meas 3)
      · fin_cases j <;> simp [W', sgn] <;> split_ifs <;> norm_num
    have hX'cov : cvecCov P' X' = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [show X' = fun ω ↦ ![2 * (if B 0 ω then (1 : ℂ) else -1),
          2 * (if B 1 ω then (1 : ℂ) else -1)] from rfl,
        cvecCov_two_sgn B h_sgn_int h_sgn_indep 2 (by decide : (0 : Fin 4) ≠ 1)]
      norm_num
    have hW'cov : cvecCov P' W' = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [show W' = fun ω ↦ ![(1 / 2 : ℂ) * (if B 2 ω then (1 : ℂ) else -1),
          (1 / 2 : ℂ) * (if B 3 ω then (1 : ℂ) else -1)] from rfl,
        cvecCov_two_sgn B h_sgn_int h_sgn_indep (1 / 2) (by decide : (2 : Fin 4) ≠ 3)]
      norm_num
    have hW'cov_pd : (cvecCov P' W').PosDef := by
      rw [hW'cov]
      have hreal : ((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; simp [Matrix.one_apply]
      rw [hreal]; exact Matrix.PosDef.one.smul (by norm_num)
    have hY'eq : (fun ω ↦ H' *ᵥ X' ω + W' ω) = fun ω ↦ X' ω + W' ω := by
      ext ω i; simp [H']
    have hY'lp : ∀ j : Fin 2, MemLp (fun ω ↦ (H' *ᵥ X' ω + W' ω) j) 2 P' :=
      fun j ↦ (memLp_cvec_mulVec H' hX'lp j).add (hW'lp j)
    have hY'cov : cvecCov P' (fun ω ↦ H' *ᵥ X' ω + W' ω) =
        (17 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hY'eq, cvecCov_add_of_isCVecUncorrelated hX'lp hW'lp
        (PaperLib.ProbabilityTheory.IndepFun.isCVecUncorrelated hX'W' hX'lp hW'lp),
        hX'cov, hW'cov, ← add_smul]; norm_num
    have hX'Y'cross : cvecCrossCov P' X' (fun ω ↦ H' *ᵥ X' ω + W' ω) =
        (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hY'eq, cvecCrossCov_add_right hX'lp hX'lp hW'lp, cvecCrossCov_self, hX'cov,
        cvecCrossCov_eq_zero_of_isCVecUncorrelated
          (PaperLib.ProbabilityTheory.IndepFun.isCVecUncorrelated hX'W' hX'lp hW'lp),
        add_zero]
    have hY'cov_pd : (cvecCov P' (fun ω ↦ H' *ᵥ X' ω + W' ω)).PosDef := by
      rw [hY'eq, cvecCov_add_of_isCVecUncorrelated hX'lp hW'lp
        (PaperLib.ProbabilityTheory.IndepFun.isCVecUncorrelated hX'W' hX'lp hW'lp)]
      exact hW'cov_pd.posSemidef_add (posSemidef_cvecCov hX'lp)
    have hY'cov_inv : (cvecCov P' (fun ω ↦ H' *ᵥ X' ω + W' ω))⁻¹ =
        (4 / 17 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hY'cov, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul]; norm_num
    have h_lmmse_mse :
        ∫ ω, ∑ i : Fin 2, ‖X' ω i - clmmseEst (cvecMean P' X')
          (cvecMean P' (fun ω ↦ H' *ᵥ X' ω + W' ω))
          (cvecCrossCov P' X' (fun ω ↦ H' *ᵥ X' ω + W' ω))
          (cvecCov P' (fun ω ↦ H' *ᵥ X' ω + W' ω)) (H' *ᵥ X' ω + W' ω) i‖ ^ 2 ∂P' = 8 / 17 := by
      rw [integral_norm_sq_sub_clmmseEst_of_posDef hX'lp hY'lp hY'cov_pd,
        hX'cov, hX'Y'cross, hY'cov_inv]
      have hschur : ((4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (4 : ℂ) • 1 * ((4 / 17 : ℂ) • 1) * ((4 : ℂ) • 1)ᴴ) =
          (4 / 17 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
          smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul, ← sub_smul]
        congr 1; rw [map_ofNat]; norm_num
      rw [hschur, Matrix.trace_fin_two]; simp; norm_num
    have hf_nl'_meas : Measurable f_nl' := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      fin_cases i <;>
        exact Measurable.ite
          (isClosed_le continuous_const
            (Complex.continuous_re.comp (continuous_apply _))).measurableSet
          measurable_const measurable_const
    have hsign : ∀ b₁ b₂ : Bool,
        (0 ≤ ((2 : ℂ) * sgn b₁ + (1 / 2 : ℂ) * sgn b₂).re) ↔ b₁ = true := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> simp [sgn] <;> norm_num
    have hf_nl'_exact : ∀ ω : Ω', f_nl' (H' *ᵥ X' ω + W' ω) = X' ω := fun ω ↦ by
      simp only [H', Matrix.one_mulVec]
      ext i; fin_cases i
      · change (if 0 ≤ ((2 : ℂ) * sgn (B 0 ω) + (1 / 2 : ℂ) * sgn (B 2 ω)).re then 2 else -2) =
            2 * sgn (B 0 ω)
        rw [if_congr (hsign (B 0 ω) (B 2 ω)) rfl rfl]
        cases B 0 ω <;> simp [sgn]
      · change (if 0 ≤ ((2 : ℂ) * sgn (B 1 ω) + (1 / 2 : ℂ) * sgn (B 3 ω)).re then 2 else -2) =
            2 * sgn (B 1 ω)
        rw [if_congr (hsign (B 1 ω) (B 3 ω)) rfl rfl]
        cases B 1 ω <;> simp [sgn]
    have hf_nl'_lp : ∀ i : Fin 2, MemLp (fun ω ↦ f_nl' (H' *ᵥ X' ω + W' ω) i) 2 P' :=
      fun i ↦ by simpa only [hf_nl'_exact] using hX'lp i
    have hf_nl'_mse : ∫ ω, ∑ i : Fin 2, ‖X' ω i - f_nl' (H' *ᵥ X' ω + W' ω) i‖ ^ 2 ∂P' = 0 := by
      simp [hf_nl'_exact]
    refine ⟨Ω', mΩ', P', hP', H', X', W', f_nl', hW'cov_pd, hX'W', hf_nl'_meas, hf_nl'_lp, ?_⟩
    rw [hf_nl'_mse, h_lmmse_mse]; norm_num

end ConcreteFinTwoGaussianWitnesses

end PaperLib.ProbabilityTheory
