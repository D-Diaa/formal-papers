module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Proper Complex Gaussian Location Models, Slepian–Bangs Fisher Information, and Cramér–Rao Bounds

Parametric Fisher information and Cramér–Rao theory for multivariate proper complex Gaussian
location models $Z \sim \mathcal{CN}(h(\theta), \sigma^2 I)$ on $\kappa \to \mathbb{C}$
parametrized by $\theta : \iota \to \mathbb{R}$:

- **Location model and score operator**: `properComplexGaussianLocationModel`,
  `complexGaussianScoreFun`, $L^2$ square-integrability, `complexGaussianScoreOp`, inner product,
  and squared norm.
- **Quadratic-mean differentiability**: closed-form `sqHellingerDist` and
  `hasLinearScoreOpAt_properComplexGaussianLocationModel` for $\sigma > 0$ and Fréchet
  differentiable $h$.
- **Slepian–Bangs Fisher information & Cramér–Rao bounds**: entrywise, bilinear, and
  quadratic-form formulas for `fisherMatrix (complexGaussianScoreOp h σ Dh θ₀)`, `posDef_..._iff`,
  Loewner Cramér–Rao bounds, unbiased trace bound, and `Fin 2 → ℝ` domain witnesses.

## Main declarations

- `InformationTheory.posDef_sq_smul_one_complex`,
  `InformationTheory.properComplexGaussianLocationModel`,
  `InformationTheory.complexGaussianScoreFun`, `InformationTheory.complexGaussianScoreOp`,
  `InformationTheory.norm_complexGaussianScoreOp_sq`,
  `InformationTheory.sqHellingerDist_properComplexGaussianMeasure`,
  `InformationTheory.hasLinearScoreOpAt_properComplexGaussianLocationModel`,
  `InformationTheory.fisherMatrix_complexGaussianScoreOp`,
  `InformationTheory.dotProduct_mulVec_fisherMatrix_complexGaussianScoreOp`,
  `InformationTheory.posDef_fisherMatrix_complexGaussianScoreOp_iff`,
  `InformationTheory.HasDirectionalScoreAt.hasScoreAt_add_smul`,
  `InformationTheory.dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral`,
  `InformationTheory.dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral_of_unbiased`,
  `InformationTheory.trace_fisherMatrix_inv_le_integral_sum_sq_of_unbiased`,
  `InformationTheory.exists_hasLinearScoreOpAt_posDef_complexGaussian_fin2`,
  `InformationTheory.exists_cramerRao_equality_complexGaussian_fin2`,
  `InformationTheory.exists_posSemidef_not_posDef_complexGaussian_fin2`,
  `InformationTheory.exists_not_hasLinearScoreOpAt_complexGaussian_fin2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology InnerProductSpace Matrix ComplexOrder

namespace InformationTheory

/-! ### Proper Complex Gaussian Location Model and Score Operator -/

section LocationModel

variable {ι κ : Type*}

/-- Isotropic complex covariance matrix `(σ ^ 2 : ℂ) • 1` is Hermitian positive definite whenever
`0 < σ`. -/
theorem posDef_sq_smul_one_complex [Finite κ] [DecidableEq κ] {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ)).PosDef := by
  have := Fintype.ofFinite κ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    have hsum : (0 : ℝ) < ∑ j : κ, ‖x j‖ ^ 2 := Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk)⟩
    have hval : star x ⬝ᵥ (((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ)) *ᵥ x) =
        ((σ ^ 2 * ∑ j : κ, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply]
      have hpull : (∑ i : κ, star (x i) * ((σ ^ 2 : ℂ) * x i)) =
          (σ ^ 2 : ℂ) * ∑ i : κ, star (x i) * x i := by simp only [mul_left_comm, Finset.mul_sum]
      rw [hpull]; push_cast; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.star_def, Complex.conj_mul']
    rw [hval]; exact_mod_cast mul_pos (sq_pos_of_pos hσ) hsum

private lemma inv_sq_smul_one_complex [Fintype κ] [DecidableEq κ] {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ))⁻¹ = (((σ ^ 2)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) := by
  have hne : (σ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos hσ).ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma det_re_sq_smul_one_complex [Fintype κ] [DecidableEq κ] {σ : ℝ} :
    (((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ)).det).re = (σ ^ 2) ^ Fintype.card κ := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]; norm_cast

variable [Fintype κ] [DecidableEq κ]

/-- The multivariate proper complex Gaussian location model on `κ → ℂ` with mean map
`h : (ι → ℝ) → (κ → ℂ)` and isotropic variance `σ ^ 2`. -/
noncomputable def properComplexGaussianLocationModel (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (θ : ι → ℝ) : Measure (κ → ℂ) :=
  properComplexGaussianMeasure (h θ) ((σ ^ 2 : ℂ) • 1)

/-- Definitional unfolding of `properComplexGaussianLocationModel`. -/
lemma properComplexGaussianLocationModel_def (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ) :
    properComplexGaussianLocationModel h σ =
      fun θ ↦ properComplexGaussianMeasure (h θ) ((σ ^ 2 : ℂ) • 1) := by rfl

/-- Evaluation of `properComplexGaussianLocationModel` at parameter `θ`. -/
@[simp, grind =]
theorem properComplexGaussianLocationModel_apply (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ) (θ : ι → ℝ) :
    properComplexGaussianLocationModel h σ θ =
      properComplexGaussianMeasure (h θ) ((σ ^ 2 : ℂ) • 1) := by rfl

instance isProbabilityMeasure_properComplexGaussianLocationModel (h : (ι → ℝ) → (κ → ℂ))
    (σ : ℝ) (θ : ι → ℝ) : IsProbabilityMeasure (properComplexGaussianLocationModel h σ θ) := by
  rw [properComplexGaussianLocationModel_apply]; infer_instance

instance isGaussian_properComplexGaussianLocationModel (h : (ι → ℝ) → (κ → ℂ))
    (σ : ℝ) (θ : ι → ℝ) : IsGaussian (properComplexGaussianLocationModel h σ θ) := by
  rw [properComplexGaussianLocationModel_apply]; infer_instance

end LocationModel

section ScoreFunction

variable {ι κ : Type*} [Fintype κ]

/-- Pointwise directional score function of the proper complex Gaussian location model at `θ`
along `v`, with derivative `Dh` of `h` at `θ`. -/
noncomputable def complexGaussianScoreFun (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v : ι → ℝ) (z : κ → ℂ) : ℝ :=
  (2 / σ ^ 2) * ∑ k : κ, (star (z k - h θ k) * Dh v k).re

/-- Definitional unfolding of `complexGaussianScoreFun`. -/
lemma complexGaussianScoreFun_def (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ))
    (θ v : ι → ℝ) :
    complexGaussianScoreFun h σ Dh θ v =
      fun z ↦ (2 / σ ^ 2) * ∑ k : κ, (star (z k - h θ k) * Dh v k).re := by rfl

/-- Evaluation of `complexGaussianScoreFun` at `z : κ → ℂ`. -/
@[simp, grind =]
theorem complexGaussianScoreFun_apply (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v : ι → ℝ) (z : κ → ℂ) :
    complexGaussianScoreFun h σ Dh θ v z =
      (2 / σ ^ 2) * ∑ k : κ, (star (z k - h θ k) * Dh v k).re := by rfl

lemma complexGaussianScoreFun_add (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ))
    (θ v w : ι → ℝ) (z : κ → ℂ) :
    complexGaussianScoreFun h σ Dh θ (v + w) z =
      complexGaussianScoreFun h σ Dh θ v z + complexGaussianScoreFun h σ Dh θ w z := by
  simp only [complexGaussianScoreFun_apply, map_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]

lemma complexGaussianScoreFun_smul (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ))
    (θ : ι → ℝ) (c : ℝ) (v : ι → ℝ) (z : κ → ℂ) :
    complexGaussianScoreFun h σ Dh θ (c • v) z = c * complexGaussianScoreFun h σ Dh θ v z := by
  simp only [complexGaussianScoreFun_apply, map_smul, Pi.smul_apply, Complex.real_smul]
  have hterm : ∀ k : κ, (star (z k - h θ k) * ((c : ℂ) * Dh v k)).re =
      c * (star (z k - h θ k) * Dh v k).re := fun k ↦ by
    rw [← mul_assoc, mul_comm (star (z k - h θ k)) (c : ℂ), mul_assoc, Complex.re_ofReal_mul]
  simp_rw [hterm, ← Finset.mul_sum]; ring

lemma complexGaussianScoreFun_zero (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ))
    (θ : ι → ℝ) (z : κ → ℂ) :
    complexGaussianScoreFun h σ Dh θ 0 z = 0 := by simp [complexGaussianScoreFun_apply]

lemma measurable_complexGaussianScoreFun (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v : ι → ℝ) :
    Measurable (complexGaussianScoreFun h σ Dh θ v) := by
  rw [complexGaussianScoreFun_def]; fun_prop

variable [DecidableEq κ]

private noncomputable def coordScoreProjCLM (w : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (((ContinuousLinearMap.mul ℝ ℂ).flip w).comp
    Complex.conjCLE.toContinuousLinearMap)

private lemma coordScoreProjCLM_apply (w u : ℂ) :
    coordScoreProjCLM w u = (star u * w).re := by simp [coordScoreProjCLM]; ring

/-- Square-integrability of `complexGaussianScoreFun h σ Dh θ v` under any proper complex
Gaussian measure on `κ → ℂ`. -/
theorem memLp_complexGaussianScoreFun_of_mean (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v : ι → ℝ) (m : κ → ℂ) (C : Matrix κ κ ℂ) :
    MemLp (complexGaussianScoreFun h σ Dh θ v) 2 (properComplexGaussianMeasure m C) := by
  have hcoord : ∀ k : κ, MemLp (fun z : κ → ℂ ↦ (star (z k - h θ k) * Dh v k).re) 2
      (properComplexGaussianMeasure m C) := fun k ↦ by
    have hz : MemLp (fun z : κ → ℂ ↦ z k - h θ k) 2 (properComplexGaussianMeasure m C) :=
      (memLp_apply_properComplexGaussianMeasure m C k 2 (by simp)).sub (memLp_const (h θ k))
    simpa only [Function.comp_def, coordScoreProjCLM_apply] using
      hz.continuousLinearMap_comp (coordScoreProjCLM (Dh v k))
  have hsum : MemLp (fun z : κ → ℂ ↦ ∑ k : κ, (star (z k - h θ k) * Dh v k).re) 2
      (properComplexGaussianMeasure m C) := by
    simpa [Finset.sum_fn] using memLp_finsetSum (Finset.univ : Finset κ) fun k _ ↦ hcoord k
  exact hsum.const_mul (2 / σ ^ 2)

/-- Square-integrability of `complexGaussianScoreFun h σ Dh θ v` under the location model at `θ`.
-/
theorem memLp_complexGaussianScoreFun (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v : ι → ℝ) :
    MemLp (complexGaussianScoreFun h σ Dh θ v) 2
      (properComplexGaussianLocationModel h σ θ) :=
  memLp_complexGaussianScoreFun_of_mean h σ Dh θ v (h θ) ((σ ^ 2 : ℂ) • 1)

end ScoreFunction

section ScoreOperator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The continuous linear score operator `(ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)` of the proper complex
Gaussian location model `P = properComplexGaussianLocationModel h σ` at `θ`. -/
noncomputable def complexGaussianScoreOp (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ : ι → ℝ) :
    (ι → ℝ) →L[ℝ] Lp ℝ 2 (properComplexGaussianLocationModel h σ θ) :=
  ∑ i : ι, (ContinuousLinearMap.proj (R := ℝ) i).smulRight
    ((memLp_complexGaussianScoreFun h σ Dh θ (Pi.single i 1)).toLp
      (complexGaussianScoreFun h σ Dh θ (Pi.single i 1)))

/-- Definitional unfolding of `complexGaussianScoreOp`. -/
lemma complexGaussianScoreOp_def (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ : ι → ℝ) :
    complexGaussianScoreOp h σ Dh θ =
      ∑ i : ι, (ContinuousLinearMap.proj (R := ℝ) i).smulRight
        ((memLp_complexGaussianScoreFun h σ Dh θ (Pi.single i 1)).toLp
          (complexGaussianScoreFun h σ Dh θ (Pi.single i 1))) := by rfl

/-- Almost-everywhere pointwise representation of `complexGaussianScoreOp h σ Dh θ v` by
`complexGaussianScoreFun h σ Dh θ v`. -/
theorem ae_eq_complexGaussianScoreOp (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v : ι → ℝ) :
    (complexGaussianScoreOp h σ Dh θ v : (κ → ℂ) → ℝ) =ᵐ[properComplexGaussianLocationModel h σ θ]
      complexGaussianScoreFun h σ Dh θ v := by
  let Pθ := properComplexGaussianLocationModel h σ θ
  let g : ι → Lp ℝ 2 Pθ := fun i ↦
    (memLp_complexGaussianScoreFun h σ Dh θ (Pi.single i 1)).toLp
      (complexGaussianScoreFun h σ Dh θ (Pi.single i 1))
  have hsum_ae : ∀ s : Finset ι,
      (∑ i ∈ s, v i • g i : Lp ℝ 2 Pθ) =ᵐ[Pθ]
        fun z ↦ ∑ i ∈ s, v i * complexGaussianScoreFun h σ Dh θ (Pi.single i 1) z := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 Pθ] with z hz
        simp only [Finset.sum_empty, Pi.zero_apply] at hz ⊢; exact hz
    | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        filter_upwards [Lp.coeFn_add (v i • g i) (∑ j ∈ s, v j • g j),
          Lp.coeFn_smul (v i) (g i),
          (memLp_complexGaussianScoreFun h σ Dh θ (Pi.single i 1)).coeFn_toLp, ih] with
          z hadd hsmul hgi hgs
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hgi, hgs, Finset.sum_insert hi]
  have hop : complexGaussianScoreOp h σ Dh θ v = ∑ i : ι, v i • g i := by
    simp [complexGaussianScoreOp, g]
  have hfun : (fun z ↦ ∑ i : ι, v i * complexGaussianScoreFun h σ Dh θ (Pi.single i 1) z) =
      complexGaussianScoreFun h σ Dh θ v := by
    ext z
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]; clear hv
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, complexGaussianScoreFun_add,
          complexGaussianScoreFun_smul, ih]
  rw [hop]; exact (hsum_ae Finset.univ).trans (ae_of_all _ (congrFun hfun))

/-- Characterization of `complexGaussianScoreOp h σ Dh θ v` as the `L²` equivalence class of
`complexGaussianScoreFun h σ Dh θ v`. -/
@[simp, grind =]
theorem complexGaussianScoreOp_apply (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v : ι → ℝ) :
    complexGaussianScoreOp h σ Dh θ v =
      (memLp_complexGaussianScoreFun h σ Dh θ v).toLp
        (complexGaussianScoreFun h σ Dh θ v) := by
  rw [Lp.ext_iff]; exact (ae_eq_complexGaussianScoreOp h σ Dh θ v).trans
    (memLp_complexGaussianScoreFun h σ Dh θ v).coeFn_toLp.symm

end ScoreOperator

section ScoreMoments

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma integral_eval_properComplexGaussianMeasure (m : κ → ℂ) (C : Matrix κ κ ℂ)
    (k : κ) :
    ∫ z : κ → ℂ, z k ∂properComplexGaussianMeasure m C = m k := by
  have hint : Integrable (fun z : κ → ℂ ↦ z) (properComplexGaussianMeasure m C) :=
    IsGaussian.integrable_id
  have hproj := (ContinuousLinearMap.proj (R := ℝ) k : (κ → ℂ) →L[ℝ] ℂ).integral_comp_comm hint
  simpa only [ContinuousLinearMap.proj_apply, integral_id_properComplexGaussianMeasure] using hproj

/-- Closed-form expectation of `complexGaussianScoreFun h σ Dh θ v` under an arbitrary proper
complex Gaussian measure `properComplexGaussianMeasure m C`. -/
theorem integral_complexGaussianScoreFun_of_mean (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v : ι → ℝ) (m : κ → ℂ) (C : Matrix κ κ ℂ) :
    ∫ z, complexGaussianScoreFun h σ Dh θ v z ∂properComplexGaussianMeasure m C =
      (2 / σ ^ 2) * ∑ k : κ, (star (m k - h θ k) * Dh v k).re := by
  let P := properComplexGaussianMeasure m C
  have hz : ∀ k : κ, Integrable (fun z : κ → ℂ ↦ z k) P := fun k ↦
    (memLp_apply_properComplexGaussianMeasure m C k 2 (by simp)).integrable one_le_two
  have hsub_int : ∀ k : κ, Integrable (fun z : κ → ℂ ↦ z k - h θ k) P := fun k ↦
    (hz k).sub (integrable_const (h θ k))
  have hcoord_int : ∀ k : κ, Integrable (fun z : κ → ℂ ↦ (star (z k - h θ k) * Dh v k).re) P :=
    fun k ↦ by
      simpa only [Function.comp_def, coordScoreProjCLM_apply] using
        (coordScoreProjCLM (Dh v k)).integrable_comp (hsub_int k)
  have hcoord_val : ∀ k : κ,
      ∫ z : κ → ℂ, (star (z k - h θ k) * Dh v k).re ∂P = (star (m k - h θ k) * Dh v k).re :=
    fun k ↦ by
      have hsub : ∫ z : κ → ℂ, z k - h θ k ∂P = m k - h θ k := by
        rw [integral_sub (hz k) (integrable_const (h θ k)),
          integral_eval_properComplexGaussianMeasure m C k, integral_const, probReal_univ, one_smul]
      simpa only [Function.comp_def, coordScoreProjCLM_apply, hsub] using
        (coordScoreProjCLM (Dh v k)).integral_comp_comm (hsub_int k)
  simp only [complexGaussianScoreFun_apply]; rw [integral_const_mul]; congr 1
  exact (integral_finsetSum Finset.univ (fun k _ ↦ hcoord_int k)).trans
    (Finset.sum_congr rfl fun k _ ↦ hcoord_val k)

/-- The pointwise complex Gaussian score function has expectation zero under the model at `θ`. -/
theorem integral_complexGaussianScoreFun_eq_zero (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v : ι → ℝ) :
    ∫ z, complexGaussianScoreFun h σ Dh θ v z ∂(properComplexGaussianLocationModel h σ θ) = 0 := by
  rw [properComplexGaussianLocationModel_apply,
    integral_complexGaussianScoreFun_of_mean h σ Dh θ v (h θ) ((σ ^ 2 : ℂ) • 1)]; simp

private lemma integral_conj_sub_mul_properComplexGaussianMeasure (m : κ → ℂ)
    {C : Matrix κ κ ℂ} (hC : C.PosSemidef) (k l : κ) :
    ∫ z : κ → ℂ, star (z k - m k) * (z l - m l) ∂properComplexGaussianMeasure m C = C l k := by
  rw [show (fun z : κ → ℂ ↦ star (z k - m k) * (z l - m l)) =
      fun z ↦ (z l - m l) * star (z k - m k) from funext fun _ ↦ mul_comm _ _]
  exact integral_mul_conj_sub_properComplexGaussianMeasure m hC l k

private lemma integral_conj_sub_mul_conj_sub_properComplexGaussianMeasure (m : κ → ℂ)
    {C : Matrix κ κ ℂ} (hC : C.PosSemidef) (k l : κ) :
    ∫ z : κ → ℂ, star (z k - m k) * star (z l - m l) ∂properComplexGaussianMeasure m C = 0 := by
  have hint := integrable_mul_sub_properComplexGaussianMeasure m C k l
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  rw [show (fun z : κ → ℂ ↦ star (z k - m k) * star (z l - m l)) =
      fun z ↦ Complex.conjCLE.toContinuousLinearMap ((z k - m k) * (z l - m l)) by ext z; simp,
    hcomm, integral_mul_sub_properComplexGaussianMeasure m hC k l, map_zero]

private lemma integral_re_mul_re_centered_properComplexGaussianMeasure (m : κ → ℂ) {σ : ℝ}
    (hσ : 0 < σ) (a b : κ → ℂ) (k l : κ) :
    ∫ z : κ → ℂ, (star (z k - m k) * a k).re * (star (z l - m l) * b l).re
        ∂properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1) =
      if k = l then (σ ^ 2 / 2) * (star (a k) * b k).re else 0 := by
  let C : Matrix κ κ ℂ := (σ ^ 2 : ℂ) • 1
  have hC : C.PosSemidef := (posDef_sq_smul_one_complex hσ).posSemidef
  let P := properComplexGaussianMeasure m C
  have h1 : Integrable (fun z : κ → ℂ ↦ star (z k - m k) * star (z l - m l)) P := by
    simpa [Function.comp_def] using Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_mul_sub_properComplexGaussianMeasure m C k l)
  have h2 : Integrable (fun z : κ → ℂ ↦ star (z k - m k) * (z l - m l)) P := by
    simpa [mul_comm] using integrable_mul_conj_sub_properComplexGaussianMeasure m C l k
  have h3 := integrable_mul_conj_sub_properComplexGaussianMeasure m C k l
  have h4 := integrable_mul_sub_properComplexGaussianMeasure m C k l
  have h4_eq : ∀ z : κ → ℂ,
      ((4 * ((star (z k - m k) * a k).re * (star (z l - m l) * b l).re) : ℝ) : ℂ) =
        (a k * b l) * (star (z k - m k) * star (z l - m l)) +
        (a k * star (b l)) * (star (z k - m k) * (z l - m l)) +
        (star (a k) * b l) * ((z k - m k) * star (z l - m l)) +
        (star (a k) * star (b l)) * ((z k - m k) * (z l - m l)) := fun z ↦ by
    have hre : ∀ w : ℂ, (2 * (w.re : ℂ)) = w + star w := fun w ↦ by
      apply Complex.ext <;> simp; ring
    calc ((4 * ((star (z k - m k) * a k).re * (star (z l - m l) * b l).re) : ℝ) : ℂ)
        = (2 * ((star (z k - m k) * a k).re : ℂ)) * (2 * ((star (z l - m l) * b l).re : ℂ)) := by
            push_cast; ring
      _ = (star (z k - m k) * a k + star (star (z k - m k) * a k)) *
            (star (z l - m l) * b l + star (star (z l - m l) * b l)) := by rw [hre, hre]
      _ = _ := by simp only [star_mul, star_star]; ring
  have i1 := h1.const_mul (a k * b l)
  have i2 := h2.const_mul (a k * star (b l))
  have i3 := h3.const_mul (star (a k) * b l)
  have i4 := h4.const_mul (star (a k) * star (b l))
  have i12 : Integrable (fun z : κ → ℂ ↦ a k * b l * (star (z k - m k) * star (z l - m l)) +
      a k * star (b l) * (star (z k - m k) * (z l - m l))) P := i1.add i2
  have i123 : Integrable (fun z : κ → ℂ ↦ a k * b l * (star (z k - m k) * star (z l - m l)) +
      a k * star (b l) * (star (z k - m k) * (z l - m l)) +
      star (a k) * b l * ((z k - m k) * star (z l - m l))) P := i12.add i3
  have hsum_int :
      ∫ z : κ → ℂ, ((4 * ((star (z k - m k) * a k).re * (star (z l - m l) * b l).re) : ℝ) : ℂ)
          ∂P = if k = l then (2 * ((star (a k) * b k).re : ℂ)) * (σ ^ 2 : ℂ) else 0 := by
    simp_rw [h4_eq]
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_conj_sub_mul_conj_sub_properComplexGaussianMeasure m hC k l,
      integral_conj_sub_mul_properComplexGaussianMeasure m hC k l,
      integral_mul_conj_sub_properComplexGaussianMeasure m hC k l,
      integral_mul_sub_properComplexGaussianMeasure m hC k l]
    simp only [mul_zero, zero_add, add_zero]
    split_ifs with hkl
    · subst hkl
      have hCkk : C k k = (σ ^ 2 : ℂ) := by simp [C]
      have hre : a k * star (b k) + star (a k) * b k = 2 * ((star (a k) * b k).re : ℂ) := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
      rw [hCkk, ← add_mul, hre]
    · simp [C, hkl, Ne.symm hkl]
  have hcast :
      ∫ z : κ → ℂ, ((4 * ((star (z k - m k) * a k).re * (star (z l - m l) * b l).re) : ℝ) : ℂ)
          ∂P =
        ((4 * ∫ z : κ → ℂ, (star (z k - m k) * a k).re * (star (z l - m l) * b l).re ∂P : ℝ) :
          ℂ) := by rw [integral_complex_ofReal, integral_const_mul]
  rw [hcast] at hsum_int
  have hre_eq := congrArg Complex.re hsum_int
  simp only [Complex.ofReal_re] at hre_eq
  split_ifs at hre_eq ⊢ with hkl
  · subst hkl
    have hre_rhs : (2 * ((star (a k) * b k).re : ℂ) * (σ ^ 2 : ℂ)).re =
        2 * (star (a k) * b k).re * σ ^ 2 := by
      have : (2 * ((star (a k) * b k).re : ℂ) * (σ ^ 2 : ℂ)) =
          ((2 * (star (a k) * b k).re * σ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre_rhs] at hre_eq; linarith
  · simp only [Complex.zero_re] at hre_eq; linarith

private lemma integral_re_sq_sub_eval_properComplexGaussianMeasure (m : κ → ℂ) {σ : ℝ}
    (hσ : 0 < σ) (k : κ) :
    ∫ z : κ → ℂ, ((z k - m k).re) ^ 2 ∂properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1) =
      σ ^ 2 / 2 := by
  simpa [sq] using
    integral_re_mul_re_centered_properComplexGaussianMeasure m hσ (fun _ ↦ 1) (fun _ ↦ 1) k k

private lemma integral_re_eval_properComplexGaussianMeasure (m : κ → ℂ) (C : Matrix κ κ ℂ)
    (k : κ) : ∫ z : κ → ℂ, (z k).re ∂properComplexGaussianMeasure m C = (m k).re := by
  have hint := (memLp_apply_properComplexGaussianMeasure m C k 2 (by simp)).integrable one_le_two
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simpa [integral_eval_properComplexGaussianMeasure m C k] using hcomm

private lemma integral_re_sq_eval_properComplexGaussianMeasure (m : κ → ℂ) {σ : ℝ}
    (hσ : 0 < σ) (k : κ) :
    ∫ z : κ → ℂ, (z k).re ^ 2 ∂properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1) =
      (m k).re ^ 2 + σ ^ 2 / 2 := by
  let C : Matrix κ κ ℂ := (σ ^ 2 : ℂ) • 1
  let P := properComplexGaussianMeasure m C
  have hvar := integral_re_sq_sub_eval_properComplexGaussianMeasure m hσ k
  have hz_mem : MemLp (fun z : κ → ℂ ↦ (z k - m k).re) 2 P :=
    ((memLp_apply_properComplexGaussianMeasure m C k 2 (by simp)).sub
      (memLp_const (m k))).continuousLinearMap_comp Complex.reCLM
  have hz_mean : ∫ z : κ → ℂ, (z k - m k).re ∂P = 0 := by
    have hz0 := (memLp_apply_properComplexGaussianMeasure m C k 2 (by simp)).integrable one_le_two
    have hcomm := Complex.reCLM.integral_comp_comm (hz0.sub (integrable_const (m k)))
    simp only [Pi.sub_apply] at hcomm
    have hsub : ∫ z : κ → ℂ, z k - m k ∂P = 0 := by
      rw [integral_sub hz0 (integrable_const (m k)),
        integral_eval_properComplexGaussianMeasure m C k, integral_const, probReal_univ,
        one_smul, sub_self]
    exact hcomm.trans (by rw [hsub]; simp)
  have hsplit : (fun z : κ → ℂ ↦ (z k).re ^ 2) =
      fun z ↦ (z k - m k).re ^ 2 + 2 * (m k).re * (z k - m k).re + (m k).re ^ 2 :=
    funext fun z ↦ by simp only [Complex.sub_re]; ring
  have hi_lin := (hz_mem.integrable one_le_two).const_mul (2 * (m k).re)
  have hi_sum : Integrable
      (fun z : κ → ℂ ↦ (z k - m k).re ^ 2 + 2 * (m k).re * (z k - m k).re) P :=
    hz_mem.integrable_sq.add hi_lin
  change ∫ z : κ → ℂ, (z k).re ^ 2 ∂P = _
  rw [hsplit, integral_add hi_sum (integrable_const _),
    integral_add hz_mem.integrable_sq hi_lin, integral_const_mul,
    hvar, hz_mean, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  ring

/-- Closed-form second moment pairing of two pointwise score functions under `0 < σ`. -/
theorem integral_complexGaussianScoreFun_mul (h : (ι → ℝ) → (κ → ℂ)) {σ : ℝ} (hσ : 0 < σ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ v w : ι → ℝ) :
    ∫ z, complexGaussianScoreFun h σ Dh θ v z * complexGaussianScoreFun h σ Dh θ w z
        ∂(properComplexGaussianLocationModel h σ θ) =
      (2 / σ ^ 2) * ∑ k : κ, (star (Dh v k) * Dh w k).re := by
  let Pθ := properComplexGaussianLocationModel h σ θ
  have hmem : ∀ (u : ι → ℝ) (k : κ),
      MemLp (fun z : κ → ℂ ↦ (star (z k - h θ k) * Dh u k).re) 2 Pθ := fun u k ↦ by
    have hz := (memLp_apply_properComplexGaussianMeasure (h θ) ((σ ^ 2 : ℂ) • 1) k 2
      (by simp)).sub (memLp_const (h θ k))
    simpa only [Pθ, properComplexGaussianLocationModel_apply, Function.comp_def, Pi.sub_apply,
      coordScoreProjCLM_apply] using hz.continuousLinearMap_comp (coordScoreProjCLM (Dh u k))
  have hterm_int : ∀ k l : κ, Integrable
      (fun z : κ → ℂ ↦ (star (z k - h θ k) * Dh v k).re *
        (star (z l - h θ l) * Dh w l).re) Pθ := fun k l ↦ (hmem v k).integrable_mul (hmem w l)
  have hrow_int : ∀ k : κ, Integrable
      (fun z : κ → ℂ ↦ ∑ l : κ, (star (z k - h θ k) * Dh v k).re *
        (star (z l - h θ l) * Dh w l).re) Pθ :=
    fun k ↦ integrable_finsetSum _ fun l _ ↦ hterm_int k l
  have hexp : ∀ z : κ → ℂ,
      complexGaussianScoreFun h σ Dh θ v z * complexGaussianScoreFun h σ Dh θ w z =
        (2 / σ ^ 2) ^ 2 * ∑ k : κ, ∑ l : κ,
          (star (z k - h θ k) * Dh v k).re * (star (z l - h θ l) * Dh w l).re := fun z ↦ by
    simp only [complexGaussianScoreFun_apply]
    calc (2 / σ ^ 2 * ∑ k : κ, (star (z k - h θ k) * Dh v k).re) *
          (2 / σ ^ 2 * ∑ l : κ, (star (z l - h θ l) * Dh w l).re)
        = (2 / σ ^ 2) ^ 2 * ((∑ k : κ, (star (z k - h θ k) * Dh v k).re) *
            (∑ l : κ, (star (z l - h θ l) * Dh w l).re)) := by ring
      _ = _ := by rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  change ∫ z, complexGaussianScoreFun h σ Dh θ v z * complexGaussianScoreFun h σ Dh θ w z ∂Pθ = _
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hrow_int k]
  simp_rw [integral_finsetSum _ fun l _ ↦ hterm_int _ l]
  have hval : ∀ k : κ,
      (∑ l : κ, ∫ z : κ → ℂ, (star (z k - h θ k) * Dh v k).re *
          (star (z l - h θ l) * Dh w l).re ∂Pθ) =
        (σ ^ 2 / 2) * (star (Dh v k) * Dh w k).re := fun k ↦ by
    have heq : ∀ l : κ, ∫ z : κ → ℂ, (star (z k - h θ k) * Dh v k).re *
          (star (z l - h θ l) * Dh w l).re ∂Pθ =
        if k = l then (σ ^ 2 / 2) * (star (Dh v k) * Dh w k).re else 0 := fun l ↦
      integral_re_mul_re_centered_properComplexGaussianMeasure (h θ) hσ (Dh v) (Dh w) k l
    simp_rw [heq]; simp
  simp_rw [hval, ← Finset.mul_sum]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp [hσ0]

/-- Exact $L^2(P_\theta)$ inner product formula for `complexGaussianScoreOp` when `0 < σ`. -/
theorem inner_complexGaussianScoreOp [Fintype ι] [DecidableEq ι]
    (h : (ι → ℝ) → (κ → ℂ)) {σ : ℝ} (hσ : 0 < σ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ))
    (θ v w : ι → ℝ) :
    ⟪complexGaussianScoreOp h σ Dh θ v, complexGaussianScoreOp h σ Dh θ w⟫_ℝ =
      (2 / σ ^ 2) * ∑ k : κ, (star (Dh v k) * Dh w k).re := by
  rw [L2.inner_def, ← integral_complexGaussianScoreFun_mul h hσ Dh θ v w]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_complexGaussianScoreOp h σ Dh θ v,
    ae_eq_complexGaussianScoreOp h σ Dh θ w] with z hzv hzw
  rw [hzv, hzw, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Exact squared $L^2(P_\theta)$ norm formula for `complexGaussianScoreOp` when `0 < σ`. -/
theorem norm_complexGaussianScoreOp_sq [Fintype ι] [DecidableEq ι]
    (h : (ι → ℝ) → (κ → ℂ)) {σ : ℝ} (hσ : 0 < σ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ))
    (θ v : ι → ℝ) :
    ‖complexGaussianScoreOp h σ Dh θ v‖ ^ 2 = (2 / σ ^ 2) * ∑ k : κ, ‖Dh v k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_complexGaussianScoreOp h hσ Dh θ v v]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

end ScoreMoments

/-! ### Quadratic-Mean Differentiability and Hellinger Affinity -/

section DQM

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma volume_absolutelyContinuous_properComplexGaussianMeasure (m : κ → ℂ) {σ : ℝ}
    (hσ : 0 < σ) :
    (volume : Measure (κ → ℂ)) ≪ properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1) := by
  have hC : ((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ)).PosDef := posDef_sq_smul_one_complex hσ
  refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
  rw [properComplexGaussianMeasure_eq_withDensity m hC, withDensity_apply _ hs] at hPs
  have hae : properComplexGaussianPDF m ((σ ^ 2 : ℂ) • 1) =ᵐ[volume.restrict s] 0 :=
    (lintegral_eq_zero_iff (measurable_properComplexGaussianPDF m _)).mp hPs
  have hzero : (volume.restrict s) {z | properComplexGaussianPDF m ((σ ^ 2 : ℂ) • 1) z ≠ 0} = 0 :=
    ae_iff.mp hae
  have huniv : {z : κ → ℂ | properComplexGaussianPDF m ((σ ^ 2 : ℂ) • 1) z ≠ 0} = Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (properComplexGaussianPDF_pos m z hC).ne'
  rw [huniv, Measure.restrict_apply_univ] at hzero
  exact hzero

private lemma properComplexGaussianPDFReal_sq_smul_one (m z : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    properComplexGaussianPDFReal m ((σ ^ 2 : ℂ) • 1) z =
      Real.exp (- (∑ k : κ, ‖z k - m k‖ ^ 2) / σ ^ 2) /
        (Real.pi ^ Fintype.card κ * (σ ^ 2) ^ Fintype.card κ) := by
  have hC : ((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ)).PosDef := posDef_sq_smul_one_complex hσ
  rw [properComplexGaussianPDFReal_of_posDef m z hC, det_re_sq_smul_one_complex,
    inv_sq_smul_one_complex hσ]
  congr 2
  have hquad : (star (z - m) ⬝ᵥ (((σ ^ 2)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) *ᵥ (z - m)).re =
      (∑ k : κ, ‖z k - m k‖ ^ 2) / σ ^ 2 := by
    simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply]
    have hpull : (∑ i : κ, star ((z - m) i) * (((σ ^ 2)⁻¹ : ℂ) * (z - m) i)) =
        ((σ ^ 2)⁻¹ : ℂ) * ∑ i : κ, star ((z - m) i) * (z - m) i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum : (∑ k : κ, star ((z - m) k) * (z - m) k) =
        ((∑ k : κ, ‖z k - m k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pi.sub_apply, Complex.star_def, Complex.conj_mul']
    rw [hpull, hsum]
    have hmul : ((σ ^ 2)⁻¹ : ℂ) * ((∑ k : κ, ‖z k - m k‖ ^ 2 : ℝ) : ℂ) =
        (((∑ k : κ, ‖z k - m k‖ ^ 2) / σ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [div_eq_inv_mul]
    rw [hmul, Complex.ofReal_re]
  rw [hquad, neg_div]

private lemma norm_sq_add_norm_sq_completing_square (z w₀ w₁ : ℂ) :
    ‖z - w₁‖ ^ 2 + ‖z - w₀‖ ^ 2 =
      2 * ‖z - (1 / 2 : ℂ) * (w₀ + w₁)‖ ^ 2 + ‖w₁ - w₀‖ ^ 2 / 2 := by
  let a : ℂ := z - (1 / 2 : ℂ) * (w₀ + w₁)
  let b : ℂ := (1 / 2 : ℂ) * (w₁ - w₀)
  have h1 : z - w₁ = a - b := by dsimp [a, b]; ring
  have h0 : z - w₀ = a + b := by dsimp [a, b]; ring
  have hpar : ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    rw [add_comm (‖a - b‖ ^ 2), parallelogram_law_with_norm ℝ a b]; ring
  have hb : 2 * ‖b‖ ^ 2 = ‖w₁ - w₀‖ ^ 2 / 2 := by
    dsimp [b]; rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_pow]; ring
  rw [h1, h0, hpar, hb]

private lemma sqrt_mul_sqrt_properComplexGaussianPDFReal (μ₀ μ₁ z : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    √(properComplexGaussianPDFReal μ₁ ((σ ^ 2 : ℂ) • 1) z) *
        √(properComplexGaussianPDFReal μ₀ ((σ ^ 2 : ℂ) • 1) z) =
      Real.exp (-(∑ k : κ, ‖μ₁ k - μ₀ k‖ ^ 2) / (4 * σ ^ 2)) *
        properComplexGaussianPDFReal ((1 / 2 : ℂ) • (μ₀ + μ₁)) ((σ ^ 2 : ℂ) • 1) z := by
  have hp1_nn : 0 ≤ properComplexGaussianPDFReal μ₁ ((σ ^ 2 : ℂ) • 1) z :=
    properComplexGaussianPDFReal_nonneg μ₁ _ z
  rw [← Real.sqrt_mul hp1_nn,
    properComplexGaussianPDFReal_sq_smul_one μ₁ z hσ,
    properComplexGaussianPDFReal_sq_smul_one μ₀ z hσ,
    properComplexGaussianPDFReal_sq_smul_one ((1 / 2 : ℂ) • (μ₀ + μ₁)) z hσ]
  have hcomp :
      (∑ k : κ, ‖z k - μ₁ k‖ ^ 2) + (∑ k : κ, ‖z k - μ₀ k‖ ^ 2) =
        2 * (∑ k : κ, ‖z k - ((1 / 2 : ℂ) • (μ₀ + μ₁)) k‖ ^ 2) +
          (∑ k : κ, ‖μ₁ k - μ₀ k‖ ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using
      norm_sq_add_norm_sq_completing_square (z k) (μ₀ k) (μ₁ k)
  let E₁ : ℝ := -(∑ k : κ, ‖z k - μ₁ k‖ ^ 2) / σ ^ 2
  let E₀ : ℝ := -(∑ k : κ, ‖z k - μ₀ k‖ ^ 2) / σ ^ 2
  let A : ℝ := -(∑ k : κ, ‖μ₁ k - μ₀ k‖ ^ 2) / (4 * σ ^ 2)
  let B : ℝ := -(∑ k : κ, ‖z k - ((1 / 2 : ℂ) • (μ₀ + μ₁)) k‖ ^ 2) / σ ^ 2
  have hsum_exp : E₁ + E₀ = (A + B) + (A + B) := by
    calc E₁ + E₀
        = -((∑ k : κ, ‖z k - μ₁ k‖ ^ 2) + (∑ k : κ, ‖z k - μ₀ k‖ ^ 2)) / σ ^ 2 := by
            dsimp [E₁, E₀]; ring
      _ = -(2 * (∑ k : κ, ‖z k - ((1 / 2 : ℂ) • (μ₀ + μ₁)) k‖ ^ 2) +
            (∑ k : κ, ‖μ₁ k - μ₀ k‖ ^ 2) / 2) / σ ^ 2 := by rw [hcomp]
      _ = (A + B) + (A + B) := by dsimp [A, B]; ring
  let D : ℝ := Real.pi ^ Fintype.card κ * (σ ^ 2) ^ Fintype.card κ
  have hD : 0 ≤ D := by positivity
  have hexp :
      (Real.exp E₁ / D) * (Real.exp E₀ / D) = (Real.exp A * (Real.exp B / D)) ^ 2 := by
    rw [div_mul_div_comm, ← Real.exp_add, hsum_exp, Real.exp_add, ← pow_two, ← pow_two,
      ← div_pow, Real.exp_add]; ring
  change √((Real.exp E₁ / D) * (Real.exp E₀ / D)) = Real.exp A * (Real.exp B / D)
  rw [hexp, Real.sqrt_sq (by positivity)]

private lemma rnDeriv_toReal_ae_eq_pdfReal (m : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    (fun z : κ → ℂ ↦ ((properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1)).rnDeriv volume z).toReal)
      =ᵐ[volume] properComplexGaussianPDFReal m ((σ ^ 2 : ℂ) • 1) := by
  filter_upwards [rnDeriv_properComplexGaussianMeasure m (posDef_sq_smul_one_complex hσ)] with
    z hz
  exact (congrArg ENNReal.toReal hz).trans (toReal_properComplexGaussianPDF _ _ _)

/-- Closed-form squared Hellinger distance between two proper complex Gaussian laws with common
isotropic positive-definite covariance `(σ ^ 2 : ℂ) • 1`. -/
theorem sqHellingerDist_properComplexGaussianMeasure (μ₀ μ₁ : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    sqHellingerDist (properComplexGaussianMeasure μ₀ ((σ ^ 2 : ℂ) • 1))
        (properComplexGaussianMeasure μ₁ ((σ ^ 2 : ℂ) • 1)) =
      1 - Real.exp (-(∑ k : κ, ‖μ₁ k - μ₀ k‖ ^ 2) / (4 * σ ^ 2)) := by
  let C : Matrix κ κ ℂ := (σ ^ 2 : ℂ) • 1
  have hC : C.PosDef := posDef_sq_smul_one_complex hσ
  have hP₀_ac : properComplexGaussianMeasure μ₀ C ≪ volume := by
    rw [properComplexGaussianMeasure_eq_withDensity μ₀ hC]
    exact withDensity_absolutelyContinuous _ _
  have hP₁_ac : properComplexGaussianMeasure μ₁ C ≪ volume := by
    rw [properComplexGaussianMeasure_eq_withDensity μ₁ hC]
    exact withDensity_absolutelyContinuous _ _
  let μ_mid : κ → ℂ := (1 / 2 : ℂ) • (μ₀ + μ₁)
  let c : ℝ := Real.exp (-(∑ k : κ, ‖μ₁ k - μ₀ k‖ ^ 2) / (4 * σ ^ 2))
  have hp0_int : Integrable (fun z ↦ properComplexGaussianPDFReal μ₀ C z) volume :=
    integrable_properComplexGaussianPDFReal μ₀ C
  have hp1_int : Integrable (fun z ↦ properComplexGaussianPDFReal μ₁ C z) volume :=
    integrable_properComplexGaussianPDFReal μ₁ C
  have hp01_int : Integrable
      (fun z ↦ properComplexGaussianPDFReal μ₀ C z + properComplexGaussianPDFReal μ₁ C z)
      volume := hp0_int.add hp1_int
  have hmid_int : Integrable (fun z ↦ (2 * c) * properComplexGaussianPDFReal μ_mid C z) volume :=
    (integrable_properComplexGaussianPDFReal μ_mid C).const_mul (2 * c)
  have hcongr :
      ∫ z : κ → ℂ, (√(((properComplexGaussianMeasure μ₀ C).rnDeriv volume z).toReal) -
          √(((properComplexGaussianMeasure μ₁ C).rnDeriv volume z).toReal)) ^ 2 =
        ∫ z : κ → ℂ, (properComplexGaussianPDFReal μ₀ C z + properComplexGaussianPDFReal μ₁ C z -
          (2 * c) * properComplexGaussianPDFReal μ_mid C z) := by
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_toReal_ae_eq_pdfReal μ₀ hσ,
      rnDeriv_toReal_ae_eq_pdfReal μ₁ hσ] with z hz0 hz1
    rw [hz0, hz1]
    have hsq0 := Real.sq_sqrt (properComplexGaussianPDFReal_nonneg μ₀ C z)
    have hsq1 := Real.sq_sqrt (properComplexGaussianPDFReal_nonneg μ₁ C z)
    have haff := sqrt_mul_sqrt_properComplexGaussianPDFReal μ₀ μ₁ z hσ
    calc (√(properComplexGaussianPDFReal μ₀ C z) - √(properComplexGaussianPDFReal μ₁ C z)) ^ 2
        = √(properComplexGaussianPDFReal μ₀ C z) ^ 2 +
            √(properComplexGaussianPDFReal μ₁ C z) ^ 2 -
            2 * (√(properComplexGaussianPDFReal μ₁ C z) *
              √(properComplexGaussianPDFReal μ₀ C z)) := by ring
      _ = _ := by rw [hsq0, hsq1, haff]; ring
  rw [sqHellingerDist_eq_integral_of_ac hP₀_ac hP₁_ac, hcongr,
    integral_sub hp01_int hmid_int, integral_add hp0_int hp1_int, integral_const_mul,
    integral_properComplexGaussianPDFReal_eq_one μ₀ hC,
    integral_properComplexGaussianPDFReal_eq_one μ₁ hC,
    integral_properComplexGaussianPDFReal_eq_one μ_mid hC]
  ring

private lemma integrable_pdf_mul_of_integrable (m : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) {f : (κ → ℂ) → ℝ}
    (hf : Integrable f (properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1))) :
    Integrable (fun z ↦ properComplexGaussianPDFReal m ((σ ^ 2 : ℂ) • 1) z * f z) volume := by
  have hC := posDef_sq_smul_one_complex (κ := κ) hσ
  have hac : properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1) ≪ volume := by
    rw [properComplexGaussianMeasure_eq_withDensity m hC]
    exact withDensity_absolutelyContinuous _ _
  refine ((integrable_toReal_rnDeriv_mul_iff hac).mpr hf).congr ?_
  filter_upwards [rnDeriv_toReal_ae_eq_pdfReal m hσ] with z hz
  rw [hz]

private lemma integral_pdf_mul_eq_integral (m : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) (f : (κ → ℂ) → ℝ) :
    ∫ z : κ → ℂ, properComplexGaussianPDFReal m ((σ ^ 2 : ℂ) • 1) z * f z =
      ∫ z : κ → ℂ, f z ∂properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1) := by
  have hC := posDef_sq_smul_one_complex (κ := κ) hσ
  have hac : properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1) ≪ volume := by
    rw [properComplexGaussianMeasure_eq_withDensity m hC]
    exact withDensity_absolutelyContinuous _ _
  have h1 : (fun z : κ → ℂ ↦ properComplexGaussianPDFReal m ((σ ^ 2 : ℂ) • 1) z * f z) =ᵐ[volume]
      fun z ↦ ((properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1)).rnDeriv volume z).toReal *
        f z := by
    filter_upwards [rnDeriv_toReal_ae_eq_pdfReal m hσ] with z hz
    rw [hz]
  rw [integral_congr_ae h1, integral_toReal_rnDeriv_mul hac]

private lemma dqmRemainderSq_properComplexGaussian_closedForm
    (h : (ι → ℝ) → (κ → ℂ)) {σ : ℝ} (hσ : 0 < σ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ))
    (θ₀ v : ι → ℝ) [Fintype ι] [DecidableEq ι] (t : ℝ) :
    dqmRemainderSq (properComplexGaussianLocationModel h σ θ₀)
        (properComplexGaussianLocationModel h σ (θ₀ + t • v)) t
        (complexGaussianScoreOp h σ Dh θ₀ v) =
      2 * (1 - Real.exp (-(∑ k : κ, ‖h (θ₀ + t • v) k - h θ₀ k‖ ^ 2) / (4 * σ ^ 2))) -
        (t / σ ^ 2) * Real.exp (-(∑ k : κ, ‖h (θ₀ + t • v) k - h θ₀ k‖ ^ 2) / (4 * σ ^ 2)) *
          (∑ k : κ, (star (h (θ₀ + t • v) k - h θ₀ k) * Dh v k).re) +
        (t ^ 2 / (2 * σ ^ 2)) * (∑ k : κ, ‖Dh v k‖ ^ 2) := by
  let C : Matrix κ κ ℂ := (σ ^ 2 : ℂ) • 1
  have hC : C.PosDef := posDef_sq_smul_one_complex hσ
  let μ₀ := h θ₀; let μ_t := h (θ₀ + t • v); let μ_mid := (1 / 2 : ℂ) • (μ₀ + μ_t)
  let s_v := complexGaussianScoreFun h σ Dh θ₀ v
  have hac : ∀ m : κ → ℂ, properComplexGaussianMeasure m C ≪ volume := fun m ↦ by
    rw [properComplexGaussianMeasure_eq_withDensity m hC]
    exact withDensity_absolutelyContinuous _ _
  have hs_ae_vol : (complexGaussianScoreOp h σ Dh θ₀ v : (κ → ℂ) → ℝ) =ᵐ[volume] s_v :=
    (volume_absolutelyContinuous_properComplexGaussianMeasure μ₀ hσ).ae_eq
      (ae_eq_complexGaussianScoreOp h σ Dh θ₀ v)
  have hcongr_vol :
      dqmRemainderSq (properComplexGaussianLocationModel h σ θ₀)
          (properComplexGaussianLocationModel h σ (θ₀ + t • v)) t
          (complexGaussianScoreOp h σ Dh θ₀ v) =
        ∫ z : κ → ℂ, (√(properComplexGaussianPDFReal μ_t C z) -
          √(properComplexGaussianPDFReal μ₀ C z) -
          (t / 2) * s_v z * √(properComplexGaussianPDFReal μ₀ C z)) ^ 2 := by
    have hP₀_ac : properComplexGaussianLocationModel h σ θ₀ ≪ volume := hac μ₀
    have hP_t_ac : properComplexGaussianLocationModel h σ (θ₀ + t • v) ≪ volume := hac μ_t
    rw [dqmRemainderSq_eq_integral_of_ac hP₀_ac hP_t_ac]
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_toReal_ae_eq_pdfReal μ₀ hσ, rnDeriv_toReal_ae_eq_pdfReal μ_t hσ,
      hs_ae_vol] with z hz0 hzt hzs
    rw [show (properComplexGaussianLocationModel h σ θ₀).rnDeriv volume z =
        (properComplexGaussianMeasure μ₀ C).rnDeriv volume z from rfl,
      show (properComplexGaussianLocationModel h σ (θ₀ + t • v)).rnDeriv volume z =
        (properComplexGaussianMeasure μ_t C).rnDeriv volume z from rfl, hz0, hzt, hzs]
  let c : ℝ := Real.exp (-(∑ k : κ, ‖μ_t k - μ₀ k‖ ^ 2) / (4 * σ ^ 2))
  have hs_P₀_int : Integrable (fun z ↦ properComplexGaussianPDFReal μ₀ C z * s_v z) volume :=
    integrable_pdf_mul_of_integrable μ₀ hσ
      ((memLp_complexGaussianScoreFun h σ Dh θ₀ v).integrable one_le_two)
  have hs_P_mid_int :
      Integrable (fun z ↦ properComplexGaussianPDFReal μ_mid C z * s_v z) volume :=
    integrable_pdf_mul_of_integrable μ_mid hσ
      ((memLp_complexGaussianScoreFun_of_mean h σ Dh θ₀ v μ_mid C).integrable one_le_two)
  have hs2_P₀_int : Integrable (fun z ↦ properComplexGaussianPDFReal μ₀ C z * s_v z ^ 2) volume :=
    integrable_pdf_mul_of_integrable μ₀ hσ
      (memLp_complexGaussianScoreFun h σ Dh θ₀ v).integrable_sq
  have hp_t_int := integrable_properComplexGaussianPDFReal μ_t C
  have hp_0_int := integrable_properComplexGaussianPDFReal μ₀ C
  have hp_mid_int := (integrable_properComplexGaussianPDFReal μ_mid C).const_mul (2 * c)
  have hpt : ∀ z : κ → ℂ,
      (√(properComplexGaussianPDFReal μ_t C z) - √(properComplexGaussianPDFReal μ₀ C z) -
        (t / 2) * s_v z * √(properComplexGaussianPDFReal μ₀ C z)) ^ 2 =
        properComplexGaussianPDFReal μ_t C z + properComplexGaussianPDFReal μ₀ C z -
          (2 * c) * properComplexGaussianPDFReal μ_mid C z -
          (t * c) * (properComplexGaussianPDFReal μ_mid C z * s_v z) +
          t * (properComplexGaussianPDFReal μ₀ C z * s_v z) +
          (t ^ 2 / 4) * (properComplexGaussianPDFReal μ₀ C z * s_v z ^ 2) := fun z ↦ by
    have hsq_t := Real.sq_sqrt (properComplexGaussianPDFReal_nonneg μ_t C z)
    have hsq_0 := Real.sq_sqrt (properComplexGaussianPDFReal_nonneg μ₀ C z)
    have haff := sqrt_mul_sqrt_properComplexGaussianPDFReal μ₀ μ_t z hσ
    linear_combination hsq_t + hsq_0 + (-(2 : ℝ) - t * s_v z) * haff +
      (t * s_v z + t ^ 2 / 4 * s_v z ^ 2) * hsq_0
  have hs_P₀_val : ∫ z : κ → ℂ, properComplexGaussianPDFReal μ₀ C z * s_v z = 0 := by
    rw [integral_pdf_mul_eq_integral μ₀ hσ s_v]
    exact integral_complexGaussianScoreFun_eq_zero h σ Dh θ₀ v
  have hs_P_mid_val :
      ∫ z : κ → ℂ, properComplexGaussianPDFReal μ_mid C z * s_v z =
        (1 / σ ^ 2) * ∑ k : κ, (star (μ_t k - μ₀ k) * Dh v k).re := by
    rw [integral_pdf_mul_eq_integral μ_mid hσ s_v,
      integral_complexGaussianScoreFun_of_mean h σ Dh θ₀ v μ_mid C]
    have hdiff : ∀ k : κ, (star (μ_mid k - h θ₀ k) * Dh v k).re =
        (1 / 2) * (star (μ_t k - μ₀ k) * Dh v k).re := fun k ↦ by
      have hk : μ_mid k - h θ₀ k = ((1 / 2 : ℝ) : ℂ) * (μ_t k - μ₀ k) := by
        dsimp [μ_mid, μ₀, μ_t]; push_cast; ring
      have hprod : star (μ_mid k - h θ₀ k) * Dh v k =
          ((1 / 2 : ℝ) : ℂ) * (star (μ_t k - μ₀ k) * Dh v k) := by
        rw [hk, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      rw [hprod, Complex.re_ofReal_mul]
    simp_rw [hdiff, ← Finset.mul_sum]; ring
  have hs2_P₀_val :
      ∫ z : κ → ℂ, properComplexGaussianPDFReal μ₀ C z * s_v z ^ 2 =
        (2 / σ ^ 2) * ∑ k : κ, ‖Dh v k‖ ^ 2 := by
    rw [integral_pdf_mul_eq_integral μ₀ hσ (fun z ↦ s_v z ^ 2),
      show (fun z : κ → ℂ ↦ s_v z ^ 2) = fun z ↦ s_v z * s_v z from funext fun _ ↦ sq _]
    simpa [s_v, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using
      integral_complexGaussianScoreFun_mul h hσ Dh θ₀ v v
  have i12 : Integrable (fun z ↦ properComplexGaussianPDFReal μ_t C z +
      properComplexGaussianPDFReal μ₀ C z) volume := hp_t_int.add hp_0_int
  have i123 : Integrable (fun z ↦ properComplexGaussianPDFReal μ_t C z +
      properComplexGaussianPDFReal μ₀ C z -
      (2 * c) * properComplexGaussianPDFReal μ_mid C z) volume := i12.sub hp_mid_int
  have i1234 : Integrable (fun z ↦ properComplexGaussianPDFReal μ_t C z +
      properComplexGaussianPDFReal μ₀ C z - (2 * c) * properComplexGaussianPDFReal μ_mid C z -
      (t * c) * (properComplexGaussianPDFReal μ_mid C z * s_v z)) volume :=
    i123.sub (hs_P_mid_int.const_mul (t * c))
  have i12345 : Integrable (fun z ↦ properComplexGaussianPDFReal μ_t C z +
      properComplexGaussianPDFReal μ₀ C z - (2 * c) * properComplexGaussianPDFReal μ_mid C z -
      (t * c) * (properComplexGaussianPDFReal μ_mid C z * s_v z) +
      t * (properComplexGaussianPDFReal μ₀ C z * s_v z)) volume :=
    i1234.add (hs_P₀_int.const_mul t)
  rw [hcongr_vol]
  simp_rw [hpt]
  rw [integral_add i12345 (hs2_P₀_int.const_mul (t ^ 2 / 4)),
    integral_add i1234 (hs_P₀_int.const_mul t),
    integral_sub i123 (hs_P_mid_int.const_mul (t * c)),
    integral_sub i12 hp_mid_int, integral_add hp_t_int hp_0_int,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_properComplexGaussianPDFReal_eq_one μ_t hC,
    integral_properComplexGaussianPDFReal_eq_one μ₀ hC,
    integral_properComplexGaussianPDFReal_eq_one μ_mid hC,
    hs_P_mid_val, hs_P₀_val, hs2_P₀_val]
  dsimp only [c, μ_t, μ₀]
  ring

private noncomputable def oneSubExpDiv (y : ℝ) : ℝ :=
  if y = 0 then 1 else (1 - Real.exp (-y)) / y

private lemma oneSubExpDiv_mul (y : ℝ) : oneSubExpDiv y * y = 1 - Real.exp (-y) := by
  by_cases hy : y = 0
  · subst hy; simp [oneSubExpDiv]
  · simp [oneSubExpDiv, hy]

private lemma tendsto_oneSubExpDiv_zero : Tendsto oneSubExpDiv (𝓝 (0 : ℝ)) (𝓝 1) := by
  have hderiv : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) 1 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).exp).const_sub (1 : ℝ)
  have hlim : Tendsto oneSubExpDiv (𝓝[≠] 0) (𝓝 (oneSubExpDiv 0)) := by
    rw [show oneSubExpDiv 0 = 1 by simp [oneSubExpDiv]]
    refine hderiv.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy0 : y ≠ 0)
    simp [oneSubExpDiv, hy0, div_eq_inv_mul]
  simpa [oneSubExpDiv] using (continuousAt_iff_punctured_nhds.mpr hlim).tendsto

/-- Directional quadratic-mean differentiability of `properComplexGaussianLocationModel h σ` at
`θ₀` along `v` whenever `σ > 0` and `t ↦ h (θ₀ + t • v)` is differentiable at `0` with
derivative `Dh v`. -/
theorem hasDirectionalScoreAt_properComplexGaussianLocationModel [Fintype ι] [DecidableEq ι]
    {h : (ι → ℝ) → (κ → ℂ)} {Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)} {σ : ℝ} (hσ : 0 < σ)
    {θ₀ v : ι → ℝ} (hhv : HasDerivAt (fun t : ℝ ↦ h (θ₀ + t • v)) (Dh v) 0) :
    HasDirectionalScoreAt (properComplexGaussianLocationModel h σ) θ₀ v
      (complexGaussianScoreOp h σ Dh θ₀ v) := by
  rw [hasDirectionalScoreAt_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let δ : ℝ → (κ → ℂ) := fun t ↦ h (θ₀ + t • v) - h θ₀
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • δ t) (𝓝[≠] 0) (𝓝 (Dh v)) := by
    simpa [δ] using hhv.tendsto_slope_zero
  have hcoord : ∀ k : κ, Tendsto (fun t : ℝ ↦ t⁻¹ • δ t k) (𝓝[≠] 0) (𝓝 (Dh v k)) := fun k ↦
    (continuous_apply k).tendsto _ |>.comp hslope
  have hu_lim : Tendsto (fun t : ℝ ↦ ∑ k : κ, ‖t⁻¹ • δ t k‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (∑ k : κ, ‖Dh v k‖ ^ 2)) :=
    tendsto_finsetSum _ fun k _ ↦ ((hcoord k).norm).pow 2
  have hw_lim : Tendsto (fun t : ℝ ↦ ∑ k : κ, (star (t⁻¹ • δ t k) * Dh v k).re) (𝓝[≠] 0)
      (𝓝 (∑ k : κ, ‖Dh v k‖ ^ 2)) := by
    have hsum : Tendsto (fun t : ℝ ↦ ∑ k : κ, (star (t⁻¹ • δ t k) * Dh v k).re) (𝓝[≠] 0)
        (𝓝 (∑ k : κ, (star (Dh v k) * Dh v k).re)) :=
      tendsto_finsetSum _ fun k _ ↦ Complex.continuous_re.continuousAt.tendsto.comp
        ((continuous_star.continuousAt.tendsto.comp (hcoord k)).mul tendsto_const_nhds)
    simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      using hsum
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hy_lim : Tendsto
      (fun t : ℝ ↦ (∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto
        (fun t : ℝ ↦ (t ^ 2 * ∑ k : κ, ‖t⁻¹ • δ t k‖ ^ 2) / (4 * σ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hid.pow 2).mul hu_lim).div_const (4 * σ ^ 2)
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    have hnorm : ∀ k : κ, ‖δ t k‖ ^ 2 = t ^ 2 * ‖t⁻¹ • δ t k‖ ^ 2 := fun k ↦ by
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ht0]
    simp_rw [hnorm, ← Finset.mul_sum]
  have hq_lim := tendsto_oneSubExpDiv_zero.comp hy_lim
  have hexp_lim : Tendsto
      (fun t : ℝ ↦ Real.exp (-(∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2))) (𝓝[≠] 0) (𝓝 1) := by
    have hneg : Tendsto (fun t : ℝ ↦ -(∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [neg_div] using hy_lim.neg
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hneg
  let N : ℝ := ∑ k : κ, ‖Dh v k‖ ^ 2
  have hcomb : Tendsto (fun t : ℝ ↦
      oneSubExpDiv ((∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2)) *
        ((∑ k : κ, ‖t⁻¹ • δ t k‖ ^ 2) / (2 * σ ^ 2)) -
      Real.exp (-(∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2)) *
        ((∑ k : κ, (star (t⁻¹ • δ t k) * Dh v k).re) / σ ^ 2) +
      N / (2 * σ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hsum := ((hq_lim.mul (hu_lim.div_const (2 * σ ^ 2))).sub
      (hexp_lim.mul (hw_lim.div_const (σ ^ 2)))).add (tendsto_const_nhds (x := N / (2 * σ ^ 2)))
    have hlim0 : 1 * (N / (2 * σ ^ 2)) - 1 * (N / σ ^ 2) + N / (2 * σ ^ 2) = 0 := by ring
    rwa [hlim0] at hsum
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
  have hσ0 : σ ≠ 0 := hσ.ne'
  rw [dqmRemainderSq_properComplexGaussian_closedForm h hσ Dh θ₀ v t]
  change _ = t⁻¹ ^ 2 * (2 * (1 - Real.exp (-(∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2))) -
      (t / σ ^ 2) * Real.exp (-(∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2)) *
        (∑ k : κ, (star (δ t k) * Dh v k).re) + (t ^ 2 / (2 * σ ^ 2)) * N)
  have h1 : 1 - Real.exp (-(∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2)) =
      oneSubExpDiv ((∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2)) *
        ((∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2)) := by
    simpa [neg_div] using (oneSubExpDiv_mul ((∑ k : κ, ‖δ t k‖ ^ 2) / (4 * σ ^ 2))).symm
  have hnorm_sum : ∑ k : κ, ‖δ t k‖ ^ 2 = t ^ 2 * ∑ k : κ, ‖t⁻¹ • δ t k‖ ^ 2 := by
    have hk : ∀ k : κ, ‖δ t k‖ ^ 2 = t ^ 2 * ‖t⁻¹ • δ t k‖ ^ 2 := fun k ↦ by
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ht0]
    simp_rw [hk, ← Finset.mul_sum]
  have hcross_sum : ∑ k : κ, (star (δ t k) * Dh v k).re =
      t * ∑ k : κ, (star (t⁻¹ • δ t k) * Dh v k).re := by
    have hk : ∀ k : κ, (star (δ t k) * Dh v k).re =
        t * (star (t⁻¹ • δ t k) * Dh v k).re := fun k ↦ by
      have hprod : star (δ t k) * Dh v k = (t : ℂ) * (star (t⁻¹ • δ t k) * Dh v k) := by
        rw [Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
        have htc : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ ht0
        calc star (δ t k) * Dh v k = 1 * (star (δ t k) * Dh v k) := (one_mul _).symm
          _ = ((t : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * (star (δ t k) * Dh v k) := by rw [htc]
          _ = _ := by simp only [Complex.star_def]; ring
      rw [hprod, Complex.re_ofReal_mul]
    simp_rw [hk, ← Finset.mul_sum]
  rw [h1, hnorm_sum, hcross_sum]; field_simp [ht0, hσ0]; ring

/-- Quadratic-mean differentiability of `properComplexGaussianLocationModel h σ` at `θ₀` with
continuous linear score operator `complexGaussianScoreOp h σ Dh θ₀`, whenever `0 < σ` and
`HasFDerivAt h Dh θ₀`. -/
theorem hasLinearScoreOpAt_properComplexGaussianLocationModel [Fintype ι] [DecidableEq ι]
    {h : (ι → ℝ) → (κ → ℂ)} {Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)} {σ : ℝ} (hσ : 0 < σ)
    {θ₀ : ι → ℝ} (hh : HasFDerivAt h Dh θ₀) :
    HasLinearScoreOpAt (properComplexGaussianLocationModel h σ) θ₀
      (complexGaussianScoreOp h σ Dh θ₀) := by
  rw [hasLinearScoreOpAt_iff]
  intro v
  have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ₀
  have hh0 : HasFDerivAt h Dh (θ₀ + (0 : ℝ) • v) := by simpa using hh
  exact hasDirectionalScoreAt_properComplexGaussianLocationModel hσ (hh0.comp_hasDerivAt 0 hline)

end DQM

/-! ### Slepian–Bangs Fisher Information Matrix and Positive Definiteness -/

section SlepianBangs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Slepian–Bangs entrywise formula for the Fisher information matrix of a proper complex Gaussian
location model with covariance `(σ ^ 2 : ℂ) • 1` (`0 < σ`). -/
theorem fisherMatrix_complexGaussianScoreOp (h : (ι → ℝ) → (κ → ℂ)) {σ : ℝ} (hσ : 0 < σ)
    (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ₀ : ι → ℝ) (i j : ι) :
    fisherMatrix (complexGaussianScoreOp h σ Dh θ₀) i j =
      (2 / σ ^ 2) * ∑ k : κ, (star (Dh (Pi.single i 1) k) * Dh (Pi.single j 1) k).re := by
  rw [fisherMatrix_apply, inner_complexGaussianScoreOp h hσ Dh θ₀ _ _]

/-- Bilinear Slepian–Bangs formula for
`v ⬝ᵥ (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀) *ᵥ w)`. -/
theorem dotProduct_mulVec_fisherMatrix_complexGaussianScoreOp (h : (ι → ℝ) → (κ → ℂ)) {σ : ℝ}
    (hσ : 0 < σ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ₀ v w : ι → ℝ) :
    v ⬝ᵥ (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀) *ᵥ w) =
      (2 / σ ^ 2) * ∑ k : κ, (star (Dh v k) * Dh w k).re := by
  rw [dotProduct_mulVec_fisherMatrix, fisherBilin_apply,
    inner_complexGaussianScoreOp h hσ Dh θ₀ v w]

/-- Quadratic-form Slepian–Bangs formula:
`v ⬝ᵥ (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀) *ᵥ v) = (2 / σ ^ 2) * ∑ k, ‖Dh v k‖ ^ 2`.
-/
theorem dotProduct_mulVec_fisherMatrix_complexGaussianScoreOp_self (h : (ι → ℝ) → (κ → ℂ))
    {σ : ℝ} (hσ : 0 < σ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ₀ v : ι → ℝ) :
    v ⬝ᵥ (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀) *ᵥ v) =
      (2 / σ ^ 2) * ∑ k : κ, ‖Dh v k‖ ^ 2 := by
  rw [dotProduct_mulVec_fisherMatrix_self, norm_complexGaussianScoreOp_sq h hσ Dh θ₀ v]

/-- Positive-definiteness criterion for the Slepian–Bangs Fisher information matrix: for `0 < σ`,
`fisherMatrix (complexGaussianScoreOp h σ Dh θ₀)` is strictly positive definite if and only if
`Dh` is injective. -/
theorem posDef_fisherMatrix_complexGaussianScoreOp_iff (h : (ι → ℝ) → (κ → ℂ)) {σ : ℝ}
    (hσ : 0 < σ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)) (θ₀ : ι → ℝ) :
    (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀)).PosDef ↔ Function.Injective Dh := by
  rw [posDef_fisherMatrix_iff_injective, injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  have hc : (0 : ℝ) < 2 / σ ^ 2 := by positivity
  constructor
  · intro hinj v hv
    apply hinj v
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_complexGaussianScoreOp_sq h hσ Dh θ₀ v]
    simp [hv]
  · intro hinj v hv
    apply hinj v
    have hnorm : (2 / σ ^ 2) * ∑ k : κ, ‖Dh v k‖ ^ 2 = 0 := by
      rw [← norm_complexGaussianScoreOp_sq h hσ Dh θ₀ v, hv, norm_zero, zero_pow two_ne_zero]
    have hsum : ∑ k : κ, ‖Dh v k‖ ^ 2 = 0 := (mul_eq_zero.mp hnorm).resolve_left hc.ne'
    have hcoord : ∀ k ∈ (Finset.univ : Finset κ), ‖Dh v k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum
    ext k
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hcoord k (Finset.mem_univ k)))

end SlepianBangs

/-! ### Cramér–Rao Loewner and Trace Bounds for Proper Complex Gaussian Location Models -/

section CramerRao

private lemma hasScoreAt_of_hasDQMScoreAt_eq {Ω : Type*} [MeasurableSpace Ω] {Q : ℝ → Measure Ω}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] (h0 : P₀ = Q 0) {u : Lp ℝ 2 P₀}
    (h : MeasureTheory.HasDQMScoreAt Q P₀ u) :
    HasScoreAt Q 0 (h0 ▸ u) := by
  subst h0
  rw [MeasureTheory.hasDQMScoreAt_iff] at h
  rw [hasScoreAt_iff]
  exact ⟨inferInstance, by simpa only [zero_add] using h.2.1, by simpa only [zero_add] using h.2.2⟩

/-- Bridge from directional quadratic-mean differentiability (`HasDirectionalScoreAt`) to a
one-dimensional parametric score (`HasScoreAt`) along `t ↦ θ₀ + t • v`. -/
theorem HasDirectionalScoreAt.hasScoreAt_add_smul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → Measure Ω} {θ₀ v : E}
    {u : Lp ℝ 2 (P θ₀)} (h : HasDirectionalScoreAt P θ₀ v u) :
    HasScoreAt (fun t : ℝ ↦ P (θ₀ + t • v)) 0
      ((by simp : P θ₀ = P (θ₀ + (0 : ℝ) • v)) ▸ u) := by
  have : IsProbabilityMeasure (P θ₀) := h.isProbabilityMeasure
  exact hasScoreAt_of_hasDQMScoreAt_eq (by simp) h.hasDQMScoreAt

private lemma integral_mul_cast_lp {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ : Measure Ω}
    (h : μ₁ = μ₂) (v : Lp ℝ 2 μ₁) (f : Ω → ℝ) :
    ∫ x, f x * (h ▸ v : Lp ℝ 2 μ₂) x ∂μ₂ = ∫ x, f x * v x ∂μ₁ := by
  cases h; rfl

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]

/-- Smooth-mean Cramér–Rao Loewner inequality for proper complex Gaussian location models: if
`0 < σ`, `HasFDerivAt h Dh θ₀`, `Dh` is injective, and an estimator `T : (κ → ℂ) → (α → ℝ)`
has locally square-integrable coordinates with coordinate-axis continuous second moments and
locally smooth expectation `φ` (`HasFDerivAt φ Dφ θ₀` with Jacobian `J`), then
`w ⬝ᵥ ((J * I⁻¹ * Jᵀ) *ᵥ w) ≤ ∫ z, (w ⬝ᵥ (T z - φ θ₀)) ^ 2 ∂P_{θ₀}`. -/
theorem dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral
    {h : (ι → ℝ) → (κ → ℂ)} {Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)} {σ : ℝ} (hσ : 0 < σ)
    {θ₀ : ι → ℝ} (hh : HasFDerivAt h Dh θ₀) (hDh : Function.Injective Dh)
    {T : (κ → ℂ) → (α → ℝ)} (hT_meas : ∀ a : α, Measurable (fun z ↦ T z a))
    (hT_lp : ∀ a : α, ∀ᶠ θ in 𝓝 θ₀,
      MemLp (fun z ↦ T z a) 2 (properComplexGaussianLocationModel h σ θ))
    (hT_cont : ∀ (a : α) (i : ι), ContinuousAt (fun t : ℝ ↦
      ∫ z, T z a ^ 2 ∂(properComplexGaussianLocationModel h σ (θ₀ + t • Pi.single i 1))) 0)
    {φ : (ι → ℝ) → (α → ℝ)} {Dφ : (ι → ℝ) →L[ℝ] (α → ℝ)} (hφ : HasFDerivAt φ Dφ θ₀)
    (hmean : ∀ᶠ θ in 𝓝 θ₀, ∀ a : α,
      ∫ z, T z a ∂(properComplexGaussianLocationModel h σ θ) = φ θ a)
    (w : α → ℝ) :
    let J : Matrix α ι ℝ := Matrix.of fun a i ↦ Dφ (Pi.single i 1) a
    w ⬝ᵥ ((J * (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀))⁻¹ * Jᵀ) *ᵥ w) ≤
      ∫ z, (w ⬝ᵥ (T z - φ θ₀)) ^ 2 ∂(properComplexGaussianLocationModel h σ θ₀) := by
  intro J
  let P := properComplexGaussianLocationModel h σ
  let S := complexGaussianScoreOp h σ Dh θ₀
  have hscore : HasLinearScoreOpAt P θ₀ S :=
    hasLinearScoreOpAt_properComplexGaussianLocationModel hσ hh
  have hS_pos : (fisherMatrix S).PosDef :=
    (posDef_fisherMatrix_complexGaussianScoreOp_iff h hσ Dh θ₀).mpr hDh
  have hTθ : ∀ a : α, MemLp (fun z ↦ T z a) 2 (P θ₀) := fun a ↦ (hT_lp a).self_of_nhds
  have hm_eq : ∀ a : α, ∫ y, T y a ∂(P θ₀) = φ θ₀ a := hmean.self_of_nhds
  have haxis : ∀ (a : α) (i : ι),
      Dφ (Pi.single i 1) a =
        ∫ z, (T z a - ∫ y, T y a ∂(P θ₀)) * (S (Pi.single i 1)) z ∂(P θ₀) := by
    intro a i
    let ei : ι → ℝ := Pi.single i 1
    have hQ := (hasLinearScoreOpAt_iff.mp hscore ei).hasScoreAt_add_smul
    have hshift : Tendsto (fun t : ℝ ↦ θ₀ + t • ei) (𝓝 0) (𝓝 θ₀) := by
      simpa only [zero_smul, add_zero] using
        (by fun_prop : Continuous fun t : ℝ ↦ θ₀ + t • ei).tendsto 0
    have hder1 := hQ.hasDerivAt_integral_sub_of_continuousAt_integral_sq (hT_meas a)
      (hshift.eventually (hT_lp a)) (hT_cont a i)
    have hev : (fun t : ℝ ↦ ∫ z, T z a ∂(P (θ₀ + t • ei))) =ᶠ[𝓝 0] fun t ↦ φ (θ₀ + t • ei) a :=
      by filter_upwards [hshift.eventually hmean] with t ht using ht a
    have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t • ei) ei 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add θ₀
    have hφ_line : HasDerivAt (fun t : ℝ ↦ φ (θ₀ + t • ei)) (Dφ ei) 0 :=
      (by simpa using hφ : HasFDerivAt φ Dφ (θ₀ + (0 : ℝ) • ei)).comp_hasDerivAt 0 hline
    have hφ_a : HasDerivAt (fun t : ℝ ↦ φ (θ₀ + t • ei) a) (Dφ ei a) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) a : (α → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
        hφ_line
    have heq_int := (hφ_a.congr_of_eventuallyEq hev).unique hder1
    have h0' : P θ₀ = P (θ₀ + (0 : ℝ) • ei) := by simp
    rw [show ∫ y, T y a ∂(P (θ₀ + (0 : ℝ) • ei)) = ∫ y, T y a ∂(P θ₀) by simp] at heq_int
    exact heq_int.trans (integral_mul_cast_lp h0' (S ei) _)
  have hcov : ∀ (v : ι → ℝ) (u : α → ℝ),
      u ⬝ᵥ (J *ᵥ v) = ∫ z, (u ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂(P θ₀))) * (S v) z ∂(P θ₀) := by
    intro v u
    have hSv : S v = ∑ i : ι, v i • S (Pi.single i 1) := by
      have hv : v = ∑ i : ι, v i • Pi.single i 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul S (v i) (Pi.single i 1)
    have hS_ae : (S v : (κ → ℂ) → ℝ) =ᵐ[P θ₀] fun z ↦ ∑ i : ι, v i * (S (Pi.single i 1)) z := by
      rw [hSv]
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 (P θ₀)] with z hz
          simpa only [Finset.sum_empty, Pi.zero_apply] using hz
      | insert i s hi ih =>
          rw [Finset.sum_insert hi]
          filter_upwards [Lp.coeFn_add (v i • S (Pi.single i 1))
              (∑ j ∈ s, v j • S (Pi.single j 1)),
            Lp.coeFn_smul (v i) (S (Pi.single i 1)), ih] with z hadd hsmul hs
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hs, Finset.sum_insert hi]
    have hprod_int : ∀ (a : α) (i : ι), Integrable
        (fun z ↦ u a * (T z a - ∫ y, T y a ∂(P θ₀)) * (v i * (S (Pi.single i 1)) z)) (P θ₀) :=
      fun a i ↦ (((hTθ a).sub (memLp_const (∫ y, T y a ∂(P θ₀)))).const_mul
        (u a)).integrable_mul ((Lp.memLp (S (Pi.single i 1))).const_mul (v i)) |>.congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.mul_apply, Pi.sub_apply])
    have hrhs_eq :
        ∫ z, (u ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂(P θ₀))) * (S v) z ∂(P θ₀) =
          ∑ a : α, ∑ i : ι, u a * v i *
            ∫ z, (T z a - ∫ y, T y a ∂(P θ₀)) * (S (Pi.single i 1)) z ∂(P θ₀) := by
      have hcongr :
          ∫ z, (u ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂(P θ₀))) * (S v) z ∂(P θ₀) =
            ∫ z, ∑ a : α, ∑ i : ι, u a * (T z a - ∫ y, T y a ∂(P θ₀)) *
              (v i * (S (Pi.single i 1)) z) ∂(P θ₀) := by
        refine integral_congr_ae ?_
        filter_upwards [hS_ae] with z hsz
        rw [hsz]; simp only [dotProduct, Pi.sub_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      rw [hcongr, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun i _ ↦ hprod_int a i]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun i _ ↦ hprod_int a i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (fun z ↦ u a * (T z a - ∫ y, T y a ∂(P θ₀)) * (v i * (S (Pi.single i 1)) z)) =
          fun z ↦ (u a * v i) * ((T z a - ∫ y, T y a ∂(P θ₀)) * (S (Pi.single i 1)) z) from
          funext fun _ ↦ by ring, integral_const_mul]
    rw [hrhs_eq]
    simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [haxis a i]; ring
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hS_pos hTθ hcov w
  have hm_fun : (fun a ↦ ∫ y, T y a ∂(P θ₀)) = φ θ₀ := funext hm_eq
  simpa only [P, S, hm_fun] using hcr

/-- Unbiased specialization (`φ = id`) of the Cramér–Rao Loewner inequality for proper complex
Gaussian location models. -/
theorem dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral_of_unbiased
    {h : (ι → ℝ) → (κ → ℂ)} {Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)} {σ : ℝ} (hσ : 0 < σ)
    {θ₀ : ι → ℝ} (hh : HasFDerivAt h Dh θ₀) (hDh : Function.Injective Dh)
    {T : (κ → ℂ) → (ι → ℝ)} (hT_meas : ∀ i : ι, Measurable (fun z ↦ T z i))
    (hT_lp : ∀ i : ι, ∀ᶠ θ in 𝓝 θ₀,
      MemLp (fun z ↦ T z i) 2 (properComplexGaussianLocationModel h σ θ))
    (hT_cont : ∀ i j : ι, ContinuousAt (fun t : ℝ ↦
      ∫ z, T z i ^ 2 ∂(properComplexGaussianLocationModel h σ (θ₀ + t • Pi.single j 1))) 0)
    (hunb : ∀ᶠ θ in 𝓝 θ₀, ∀ i : ι,
      ∫ z, T z i ∂(properComplexGaussianLocationModel h σ θ) = θ i)
    (w : ι → ℝ) :
    w ⬝ᵥ ((fisherMatrix (complexGaussianScoreOp h σ Dh θ₀))⁻¹ *ᵥ w) ≤
      ∫ z, (w ⬝ᵥ (T z - θ₀)) ^ 2 ∂(properComplexGaussianLocationModel h σ θ₀) := by
  have hcr := dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral hσ hh hDh
    hT_meas hT_lp hT_cont (hasFDerivAt_id θ₀) hunb w
  have hJ : (Matrix.of fun a i : ι ↦
      (ContinuousLinearMap.id ℝ (ι → ℝ)) (Pi.single i 1) a) = (1 : Matrix ι ι ℝ) := by
    ext a i; simp [Matrix.one_apply, Pi.single_apply]
  simpa only [hJ, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, id_eq] using hcr

/-- Trace Cramér–Rao lower bound for locally unbiased estimators in a proper complex Gaussian
location model: `tr(I(θ₀)⁻¹) ≤ E_{θ₀}[∑ᵢ (Tᵢ(Z) - θ₀,ᵢ)²]`. -/
theorem trace_fisherMatrix_inv_le_integral_sum_sq_of_unbiased
    {h : (ι → ℝ) → (κ → ℂ)} {Dh : (ι → ℝ) →L[ℝ] (κ → ℂ)} {σ : ℝ} (hσ : 0 < σ)
    {θ₀ : ι → ℝ} (hh : HasFDerivAt h Dh θ₀) (hDh : Function.Injective Dh)
    {T : (κ → ℂ) → (ι → ℝ)} (hT_meas : ∀ i : ι, Measurable (fun z ↦ T z i))
    (hT_lp : ∀ i : ι, ∀ᶠ θ in 𝓝 θ₀,
      MemLp (fun z ↦ T z i) 2 (properComplexGaussianLocationModel h σ θ))
    (hT_cont : ∀ i j : ι, ContinuousAt (fun t : ℝ ↦
      ∫ z, T z i ^ 2 ∂(properComplexGaussianLocationModel h σ (θ₀ + t • Pi.single j 1))) 0)
    (hunb : ∀ᶠ θ in 𝓝 θ₀, ∀ i : ι,
      ∫ z, T z i ∂(properComplexGaussianLocationModel h σ θ) = θ i) :
    (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀))⁻¹.trace ≤
      ∫ z, ∑ i : ι, (T z i - θ₀ i) ^ 2 ∂(properComplexGaussianLocationModel h σ θ₀) := by
  let Pθ := properComplexGaussianLocationModel h σ θ₀
  have hcoord : ∀ i : ι, (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀))⁻¹ i i ≤
      ∫ z, (T z i - θ₀ i) ^ 2 ∂Pθ := fun i ↦ by
    simpa [Pθ, dotProduct, Matrix.mulVec, Pi.single_apply] using
      dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral_of_unbiased
        hσ hh hDh hT_meas hT_lp hT_cont hunb (Pi.single i 1)
  have hint : ∀ i : ι, Integrable (fun z ↦ (T z i - θ₀ i) ^ 2) Pθ := fun i ↦
    (((hT_lp i).self_of_nhds).sub (memLp_const (θ₀ i))).integrable_sq
  calc (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀))⁻¹.trace
      = ∑ i : ι, (fisherMatrix (complexGaussianScoreOp h σ Dh θ₀))⁻¹ i i := rfl
    _ ≤ ∑ i : ι, ∫ z, (T z i - θ₀ i) ^ 2 ∂Pθ := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ∫ z, ∑ i : ι, (T z i - θ₀ i) ^ 2 ∂Pθ := (integral_finsetSum _ fun i _ ↦ hint i).symm

end CramerRao

/-! ### Domain-Authentic Two-Parameter Witnesses -/

section Witnesses

private noncomputable def projFin2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) i

private lemma hasFDerivAt_cexp_linear (L : (Fin 2 → ℝ) →L[ℝ] ℂ) :
    HasFDerivAt (fun θ : Fin 2 → ℝ ↦ Complex.exp (L θ)) L 0 :=
  (((Complex.hasDerivAt_exp (L 0)).hasFDerivAt.restrictScalars ℝ).comp 0
    L.hasFDerivAt).congr_fderiv (by ext v; simp)

private noncomputable def phaseAmpMean (θ : Fin 2 → ℝ) : Fin 2 → ℂ :=
  fun k ↦ if k = 0 then ((θ 0 + 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ 1 : ℂ))
  else ((θ 0 + 1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ 0 + 2 * θ 1 : ℝ) : ℂ))

private noncomputable def phaseAmpDeriv : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun k ↦
    if k = 0 then (1 : ℂ) • (Complex.ofRealCLM.comp (projFin2 0)) +
      Complex.I • (Complex.ofRealCLM.comp (projFin2 1))
    else (1 + Complex.I) • (Complex.ofRealCLM.comp (projFin2 0)) +
      (2 * Complex.I) • (Complex.ofRealCLM.comp (projFin2 1))

private lemma hasFDerivAt_phaseAmpMean : HasFDerivAt phaseAmpMean phaseAmpDeriv 0 := by
  refine hasFDerivAt_pi.mpr fun k ↦ ?_
  have h0 : HasFDerivAt (fun θ : Fin 2 → ℝ ↦ ((θ 0 + 1 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (projFin2 0)) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp 0 ((projFin2 0).hasFDerivAt.add_const 1)
  fin_cases k
  · simp only [phaseAmpMean]
    let L1 : (Fin 2 → ℝ) →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (projFin2 1))
    have hexp : HasFDerivAt (fun θ : Fin 2 → ℝ ↦ Complex.exp (Complex.I * (θ 1 : ℂ))) L1 0 :=
      (hasFDerivAt_cexp_linear L1).congr_of_eventuallyEq
        (Eventually.of_forall fun θ ↦ by simp [L1, projFin2, smul_eq_mul])
    refine (h0.mul hexp).congr_fderiv ?_; ext v; simp [L1, projFin2, add_comm]
  · simp only [phaseAmpMean, Fin.isValue]
    let L2 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.I • (Complex.ofRealCLM.comp (projFin2 0 + (2 : ℝ) • projFin2 1))
    have hexp : HasFDerivAt
        (fun θ : Fin 2 → ℝ ↦ Complex.exp (Complex.I * ((θ 0 + 2 * θ 1 : ℝ) : ℂ))) L2 0 :=
      (hasFDerivAt_cexp_linear L2).congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ by
        simp [L2, projFin2, Complex.real_smul]; ring_nf)
    refine (h0.mul hexp).congr_fderiv ?_; ext v; simp [L2, projFin2, Complex.real_smul]; ring

private lemma injective_phaseAmpDeriv : Function.Injective phaseAmpDeriv := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have h0 := congrFun hv 0
  simp only [phaseAmpDeriv, projFin2, ContinuousLinearMap.pi_apply, ite_true, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, one_smul, Pi.zero_apply] at h0
  have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul, zero_mul, sub_zero, one_mul,
    add_zero, Complex.zero_re, Complex.zero_im] at hre him
  ext k; fin_cases k <;> simp <;> linarith

/-- Positive nonlinear witness on `Fin 2 → ℝ` and `Fin 2 → ℂ`: a coupled complex phase-amplitude
Gaussian location model admits `complexGaussianScoreOp phaseAmpMean 1 phaseAmpDeriv 0` as its
linear score operator at `0`, with strictly positive-definite non-diagonal Fisher matrix
`!![6, 4; 4, 10]`. -/
theorem exists_hasLinearScoreOpAt_posDef_complexGaussian_fin2 :
    ∃ (h : (Fin 2 → ℝ) → (Fin 2 → ℂ))
      (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (properComplexGaussianLocationModel h 1 0)),
      HasLinearScoreOpAt (properComplexGaussianLocationModel h 1) 0 S ∧
        fisherMatrix S = !![6, 4; 4, 10] ∧ (fisherMatrix S).PosDef := by
  let S := complexGaussianScoreOp phaseAmpMean 1 phaseAmpDeriv 0
  have hscore := hasLinearScoreOpAt_properComplexGaussianLocationModel zero_lt_one
    hasFDerivAt_phaseAmpMean
  have hpos : (fisherMatrix S).PosDef :=
    (posDef_fisherMatrix_complexGaussianScoreOp_iff phaseAmpMean zero_lt_one
      phaseAmpDeriv 0).mpr injective_phaseAmpDeriv
  have hmat : fisherMatrix S = !![6, 4; 4, 10] := by
    ext i j; rw [fisherMatrix_complexGaussianScoreOp phaseAmpMean zero_lt_one phaseAmpDeriv 0 i j,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [phaseAmpDeriv, projFin2, Complex.mul_re, Complex.mul_im] <;> norm_num
  exact ⟨phaseAmpMean, S, hscore, hmat, hpos⟩

/-- Active Cramér–Rao equality witness for the isotropic complex Gaussian location model on
`Fin 2 → ℝ` and `Fin 2 → ℂ`: for `h θ = fun k ↦ (θ k : ℂ)` and `σ = 1`, the real-part estimator
`T z k = (z k).re` is regular and globally unbiased with `fisherMatrix S = 2 • 1` and attains exact
trace Cramér–Rao equality `(fisherMatrix S)⁻¹.trace = 1 = ∫ z, ∑ k, (T z k - θ₀ k) ^ 2`. -/
theorem exists_cramerRao_equality_complexGaussian_fin2 :
    ∃ (h : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (Dh : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ))
      (T : (Fin 2 → ℂ) → (Fin 2 → ℝ)),
      HasFDerivAt h Dh 0 ∧ Function.Injective Dh ∧
      fisherMatrix (complexGaussianScoreOp h 1 Dh 0) = (2 : ℝ) • 1 ∧
      (∀ i : Fin 2, Measurable (fun z ↦ T z i)) ∧
      (∀ (i : Fin 2) (θ : Fin 2 → ℝ),
        MemLp (fun z ↦ T z i) 2 (properComplexGaussianLocationModel h 1 θ)) ∧
      (∀ i j : Fin 2, ContinuousAt (fun t : ℝ ↦
        ∫ z, T z i ^ 2 ∂(properComplexGaussianLocationModel h 1 (0 + t • Pi.single j 1))) 0) ∧
      (∀ (θ : Fin 2 → ℝ) (i : Fin 2),
        ∫ z, T z i ∂(properComplexGaussianLocationModel h 1 θ) = θ i) ∧
      (fisherMatrix (complexGaussianScoreOp h 1 Dh 0))⁻¹.trace = 1 ∧
      ∫ z, ∑ i : Fin 2, (T z i - (0 : Fin 2 → ℝ) i) ^ 2
        ∂(properComplexGaussianLocationModel h 1 0) = 1 ∧
      (fisherMatrix (complexGaussianScoreOp h 1 Dh 0))⁻¹.trace =
        ∫ z, ∑ i : Fin 2, (T z i - (0 : Fin 2 → ℝ) i) ^ 2
          ∂(properComplexGaussianLocationModel h 1 0) := by
  let h : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun θ k ↦ (θ k : ℂ)
  let Dh : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun k ↦ Complex.ofRealCLM.comp (projFin2 k)
  let T : (Fin 2 → ℂ) → (Fin 2 → ℝ) := fun z i ↦ (z i).re
  have hh : HasFDerivAt h Dh 0 := hasFDerivAt_pi.mpr fun k ↦
    Complex.ofRealCLM.hasFDerivAt.comp 0 (projFin2 k).hasFDerivAt
  have hDh : Function.Injective Dh := by
    rw [injective_iff_map_eq_zero]; intro v hv; ext k; simpa [Dh, projFin2] using congrFun hv k
  have hmat : fisherMatrix (complexGaussianScoreOp h 1 Dh 0) = (2 : ℝ) • 1 := by
    ext i j; rw [fisherMatrix_complexGaussianScoreOp h zero_lt_one Dh 0 i j, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Dh, projFin2]
  have hT_meas : ∀ i : Fin 2, Measurable (fun z ↦ T z i) := fun i ↦ by dsimp [T]; fun_prop
  have hT_lp : ∀ (i : Fin 2) (θ : Fin 2 → ℝ),
      MemLp (fun z ↦ T z i) 2 (properComplexGaussianLocationModel h 1 θ) := fun i θ ↦ by
    rw [properComplexGaussianLocationModel_apply]
    exact (memLp_apply_properComplexGaussianMeasure (h θ) _ i 2
      (by simp)).continuousLinearMap_comp Complex.reCLM
  have hT_sq : ∀ (i : Fin 2) (θ : Fin 2 → ℝ),
      ∫ z, T z i ^ 2 ∂(properComplexGaussianLocationModel h 1 θ) = θ i ^ 2 + 1 / 2 := fun i θ ↦ by
    rw [properComplexGaussianLocationModel_apply,
      integral_re_sq_eval_properComplexGaussianMeasure (h θ) zero_lt_one i]; simp [h]
  have hT_cont : ∀ i j : Fin 2, ContinuousAt (fun t : ℝ ↦
      ∫ z, T z i ^ 2 ∂(properComplexGaussianLocationModel h 1 (0 + t • Pi.single j 1))) 0 :=
    fun i j ↦ by simp_rw [hT_sq i]; fun_prop
  have hT_unb : ∀ (θ : Fin 2 → ℝ) (i : Fin 2),
      ∫ z, T z i ∂(properComplexGaussianLocationModel h 1 θ) = θ i := fun θ i ↦ by
    rw [properComplexGaussianLocationModel_apply]
    exact (integral_re_eval_properComplexGaussianMeasure (h θ) _ i).trans (by simp [h])
  have hinv : (fisherMatrix (complexGaussianScoreOp h 1 Dh 0))⁻¹ = (1 / 2 : ℝ) • 1 := by
    rw [hmat]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have htr : (fisherMatrix (complexGaussianScoreOp h 1 Dh 0))⁻¹.trace = 1 := by
    rw [hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hmse : ∫ z, ∑ i : Fin 2, (T z i - (0 : Fin 2 → ℝ) i) ^ 2
      ∂(properComplexGaussianLocationModel h 1 0) = 1 := by
    simp only [Pi.zero_apply, sub_zero]
    rw [integral_finsetSum _ fun i _ ↦ (hT_lp i 0).integrable_sq, Fin.sum_univ_two,
      hT_sq 0 0, hT_sq 1 0]; norm_num
  exact ⟨h, Dh, T, hh, hDh, hmat, hT_meas, hT_lp, hT_cont, hT_unb, htr, hmse, htr.trans hmse.symm⟩

private noncomputable def rankOneMean (θ : Fin 2 → ℝ) : Fin 2 → ℂ :=
  fun k ↦ if k = 0 then Complex.exp (Complex.I * ((θ 0 + θ 1 : ℝ) : ℂ)) else ((θ 0 + θ 1 : ℝ) : ℂ)

private noncomputable def rankOneDeriv : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun k ↦
    if k = 0 then Complex.I • (Complex.ofRealCLM.comp (projFin2 0 + projFin2 1))
    else Complex.ofRealCLM.comp (projFin2 0 + projFin2 1)

private lemma hasFDerivAt_rankOneMean : HasFDerivAt rankOneMean rankOneDeriv 0 := by
  refine hasFDerivAt_pi.mpr fun k ↦ ?_; fin_cases k
  · let L0 : (Fin 2 → ℝ) →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (projFin2 0 + projFin2 1))
    simpa [rankOneMean, rankOneDeriv, L0] using
      (hasFDerivAt_cexp_linear L0).congr_of_eventuallyEq
        (Eventually.of_forall fun θ ↦ by simp [L0, projFin2]; ring_nf)
  · have hsum : HasFDerivAt (fun θ : Fin 2 → ℝ ↦ ((θ 0 + θ 1 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (projFin2 0 + projFin2 1)) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp 0 ((projFin2 0).hasFDerivAt.add (projFin2 1).hasFDerivAt)
    simpa [rankOneMean, rankOneDeriv] using hsum

/-- Rank-deficient separation witness on `Fin 2 → ℝ` and `Fin 2 → ℂ`: a smooth nonlinear location
model with non-injective Jacobian `Dh ≠ 0` admits a nonzero linear score operator whose Fisher
matrix is positive semidefinite yet not strictly positive definite. -/
theorem exists_posSemidef_not_posDef_complexGaussian_fin2 :
    ∃ (h : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (Dh : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ))
      (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (properComplexGaussianLocationModel h 1 0)),
      HasFDerivAt h Dh 0 ∧ S = complexGaussianScoreOp h 1 Dh 0 ∧
      HasLinearScoreOpAt (properComplexGaussianLocationModel h 1) 0 S ∧
        Dh ≠ 0 ∧ ¬ Function.Injective Dh ∧
        S ≠ 0 ∧ (fisherMatrix S).PosSemidef ∧ ¬ (fisherMatrix S).PosDef := by
  let S := complexGaussianScoreOp rankOneMean 1 rankOneDeriv 0
  have hscore := hasLinearScoreOpAt_properComplexGaussianLocationModel zero_lt_one
    hasFDerivAt_rankOneMean
  have hDh_ne : rankOneDeriv ≠ 0 := fun h0 ↦ by
    have heval := congrFun (DFunLike.congr_fun h0 (Pi.single 0 1)) 1
    simp [rankOneDeriv, projFin2] at heval
  have hDh_not_inj : ¬ Function.Injective rankOneDeriv := fun hinj ↦ by
    let v : Fin 2 → ℝ := ![1, -1]
    have hv0 : rankOneDeriv v = 0 := by ext k; fin_cases k <;> simp [rankOneDeriv, projFin2, v]
    have hv_val := congrFun (hinj (hv0.trans (map_zero rankOneDeriv).symm)) 0; simp [v] at hv_val
  have hnot_pos : ¬ (fisherMatrix S).PosDef := fun hpos ↦ hDh_not_inj
    ((posDef_fisherMatrix_complexGaussianScoreOp_iff rankOneMean zero_lt_one
      rankOneDeriv 0).mp hpos)
  have hS_ne : S ≠ 0 := fun hS0 ↦ by
    have h00 := congrFun (congrFun (congrArg fisherMatrix hS0) 0) 0
    rw [fisherMatrix_zero, Matrix.zero_apply, fisherMatrix_complexGaussianScoreOp rankOneMean
      zero_lt_one rankOneDeriv 0 0 0, Fin.sum_univ_two] at h00
    simp [rankOneDeriv, projFin2] at h00
  exact ⟨rankOneMean, rankOneDeriv, S, hasFDerivAt_rankOneMean, rfl, hscore, hDh_ne, hDh_not_inj,
    hS_ne, posSemidef_fisherMatrix S, hnot_pos⟩

/-- Negative sharpness witness: when the location map `h : (Fin 2 → ℝ) → (Fin 2 → ℂ)` fails
differentiability at `0` (via `h θ _ = (|θ 0| : ℂ)`), the Gaussian location model admits no
directional quadratic-mean score along `Pi.single 0 1` and hence no linear score operator at `0`. -/
theorem exists_not_hasLinearScoreOpAt_complexGaussian_fin2 :
    ∃ (h : (Fin 2 → ℝ) → (Fin 2 → ℂ)),
      Continuous h ∧
      (¬ ∃ u : Lp ℝ 2 (properComplexGaussianLocationModel h 1 0),
        HasDirectionalScoreAt (properComplexGaussianLocationModel h 1) 0 (Pi.single 0 1) u) ∧
      (¬ ∃ S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (properComplexGaussianLocationModel h 1 0),
        HasLinearScoreOpAt (properComplexGaussianLocationModel h 1) 0 S) := by
  let h : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun θ _ ↦ ((|θ 0| : ℝ) : ℂ)
  have hcont : Continuous h := continuous_pi fun _ ↦
    Complex.continuous_ofReal.comp (continuous_abs.comp (continuous_apply (0 : Fin 2)))
  let v : Fin 2 → ℝ := Pi.single 0 1
  have hnot_dir : ¬ ∃ u : Lp ℝ 2 (properComplexGaussianLocationModel h 1 0),
      HasDirectionalScoreAt (properComplexGaussianLocationModel h 1) 0 v u := by
    rintro ⟨u, hu⟩
    have hQ := hu.hasScoreAt_add_smul
    let T : (Fin 2 → ℂ) → ℝ := fun z ↦ (z 0).re
    have hT_meas : Measurable T := by dsimp [T]; fun_prop
    have hT_lp : ∀ᶠ t in 𝓝 (0 : ℝ),
        MemLp T 2 (properComplexGaussianLocationModel h 1 ((0 : Fin 2 → ℝ) + t • v)) :=
      Eventually.of_forall fun t ↦ by
        rw [properComplexGaussianLocationModel_apply]
        exact (memLp_apply_properComplexGaussianMeasure (h (0 + t • v)) _ 0 2
          (by simp)).continuousLinearMap_comp Complex.reCLM
    have hmean_t : ∀ t : ℝ,
        ∫ z, T z ∂(properComplexGaussianLocationModel h 1 ((0 : Fin 2 → ℝ) + t • v)) = |t| :=
      fun t ↦ by
        rw [properComplexGaussianLocationModel_apply]
        exact (integral_re_eval_properComplexGaussianMeasure (h (0 + t • v)) _ 0).trans
          (by simp [h, v])
    have hsq_t : ∀ t : ℝ,
        ∫ z, T z ^ 2 ∂(properComplexGaussianLocationModel h 1 ((0 : Fin 2 → ℝ) + t • v)) =
          |t| ^ 2 + 1 / 2 := fun t ↦ by
      rw [properComplexGaussianLocationModel_apply]
      simpa [T, h, v] using
        integral_re_sq_eval_properComplexGaussianMeasure (h (0 + t • v)) zero_lt_one 0
    have hT_cont : ContinuousAt (fun t : ℝ ↦
        ∫ z, T z ^ 2 ∂(properComplexGaussianLocationModel h 1 ((0 : Fin 2 → ℝ) + t • v))) 0 := by
      simp_rw [hsq_t]; fun_prop
    have hderiv := hQ.hasDerivAt_integral_of_continuousAt_integral_sq hT_meas hT_lp hT_cont
    simp_rw [hmean_t] at hderiv; exact not_differentiableAt_abs_zero hderiv.differentiableAt
  exact ⟨h, hcont, hnot_dir, fun ⟨S, hS⟩ ↦ hnot_dir ⟨S v, (hasLinearScoreOpAt_iff.mp hS) v⟩⟩

end Witnesses

end InformationTheory
