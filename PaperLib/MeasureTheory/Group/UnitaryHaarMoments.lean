module

public import PaperLib.MeasureTheory.Group.UnitaryHaarDisintegration
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Complex Gaussian / Dirichlet Sphere Representations and Haar Matrix Moments on $U(d)$

This module establishes the standard proper complex Gaussian and Dirichlet representations of the
complex unit sphere and Haar unitary columns, together with the exact degree-2 and degree-4
entrywise moments of the Haar probability measure on $U(d)$.

## Main declarations

* `ProbabilityTheory.map_mulVec_properComplexGaussianMeasure_unitary`: $U(d)$-invariance of
  `properComplexGaussianMeasure 0 1`.
* `ProbabilityTheory.map_sphereDirection_properComplexGaussianMeasure`,
  `ProbabilityTheory.indepFun_sphereDirection_normSq_properComplexGaussianMeasure`,
  `ProbabilityTheory.map_normSq_properComplexGaussianMeasure`: radial-angular factorization of
  standard proper complex Gaussians into `uniformSphereMeasure` and `gammaMeasure d 1`.
* `ProbabilityTheory.map_normSq_coords_properComplexGaussianMeasure`,
  `ProbabilityTheory.map_normSq_uniformSphereMeasure_eq_dirichlet`: coordinate squared moduli of a
  standard complex Gaussian are i.i.d. `expMeasure 1`, and squared moduli on the complex sphere
  follow `dirichletMeasure (fun _ ↦ 1)`.
* `ProbabilityTheory.projOrth`, `ProbabilityTheory.map_projOrth_properComplexGaussianMeasure`,
  `Matrix.UnitaryGroup.map_gramSchmidt_properComplexGaussian_eq_col_pair`: orthogonal projection
  factorization onto $(\mathbb{C}\eta)^\perp$ and two-column Gram--Schmidt realization.
* `Matrix.UnitaryGroup.integral_conj_entry_mul_entry_eq_zero`,
  `Matrix.UnitaryGroup.integral_norm_sq_entry`,
  `Matrix.UnitaryGroup.integral_norm_fourth_entry`,
  `Matrix.UnitaryGroup.integral_norm_sq_entry_mul_norm_sq_entry_of_ne`,
  `Matrix.UnitaryGroup.integral_cross_entry_mul_conj_eq`: exact degree-2 and degree-4 Haar
  matrix moments under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace ComplexOrder Matrix

namespace ProbabilityTheory

open TauCeti TauCeti.Probability Matrix.UnitaryGroup

/-! ### 1. Complex Gaussian and Dirichlet sphere representations -/

section GaussianAndDirichlet

private def complexToRealIso (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d) where
  toLinearEquiv :=
    ((WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).restrictScalars ℝ).trans
      (TauCeti.complexToRealEuclidean (Fin d)).toLinearEquiv
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
      WithLp.linearEquiv_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
      Complex.normSq_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change (TauCeti.complexToRealEuclidean (Fin d) z.ofLp (Sum.inl i)) ^ 2 +
          (TauCeti.complexToRealEuclidean (Fin d) z.ofLp (Sum.inr i)) ^ 2 =
        (z.ofLp i).re * (z.ofLp i).re + (z.ofLp i).im * (z.ofLp i).im
      simp only [TauCeti.complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr, sq]

private lemma complexToRealEuclidean_symm_eq_iso_symm (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    WithLp.toLp 2 ((TauCeti.complexToRealEuclidean (Fin d)).symm x) =
      (complexToRealIso d).symm x := rfl

/-- The centered standard proper complex Gaussian measure `properComplexGaussianMeasure 0 1` on
`Fin d → ℂ` is invariant under left multiplication by any unitary matrix `U ∈ U(d)`. -/
theorem map_mulVec_properComplexGaussianMeasure_unitary {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (fun z ↦ U.1 *ᵥ z) =
      properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h := map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ)
    (Matrix.PosSemidef.one (n := Fin d) (R := ℂ)) U.1 0
  have hmul : U.1 * (1 : Matrix (Fin d) (Fin d) ℂ) * U.1ᴴ = 1 := by
    rw [Matrix.mul_one]; exact Matrix.mem_unitaryGroup_iff.mp U.2
  rw [Matrix.mulVec_zero, zero_add, hmul] at h
  simpa only [add_zero] using h

private lemma complexGaussianRealCovariance_one (d : ℕ) :
    complexGaussianRealCovariance (1 : Matrix (Fin d) (Fin d) ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
  rw [complexGaussianRealCovariance_def, Matrix.realify_one]

private lemma multivariateGaussian_one_eq_map_toLp_pi (d : ℕ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))
        (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) =
      (Measure.pi fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
  simpa [PiLp.zero_apply] using
    multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))

private lemma map_toLp_properComplexGaussianMeasure (d : ℕ) :
    (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (WithLp.toLp 2) =
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin d))).map
        (fun x ↦ (complexToRealIso d).symm ((Real.sqrt (2⁻¹ : ℝ)) • x)) := by
  have h_real : (properComplexGaussianMeasure (0 : Fin d → ℂ)
        (1 : Matrix (Fin d) (Fin d) ℂ)).map
      (TauCeti.complexToRealEuclidean (Fin d)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin d))).map (Real.sqrt (2⁻¹ : ℝ) • ·) := by
    rw [map_complexToRealEuclidean_properComplexGaussianMeasure (0 : Fin d → ℂ)
        (1 : Matrix (Fin d) (Fin d) ℂ),
      complexGaussianRealCovariance_one, map_zero,
      ← map_pi_eq_stdGaussian (ι := Fin d ⊕ Fin d),
      ← multivariateGaussian_one_eq_map_toLp_pi d]
    have hsm := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))
      (Matrix.PosSemidef.one (n := Fin d ⊕ Fin d) (R := ℝ)) 0 (Real.sqrt (2⁻¹ : ℝ))
    simp only [zero_add, smul_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hsm
    exact hsm.symm
  have h_inv := congrArg (Measure.map (fun x ↦ (complexToRealIso d).symm x)) h_real
  have hL : Measurable (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (complexToRealIso d).symm x) :=
    (complexToRealIso d).symm.continuous.measurable
  rw [Measure.map_map hL (TauCeti.complexToRealEuclidean (Fin d)).continuous.measurable,
    Measure.map_map hL (continuous_const_smul (Real.sqrt (2⁻¹ : ℝ))).measurable] at h_inv
  have hcomp : (fun x ↦ (complexToRealIso d).symm x) ∘ TauCeti.complexToRealEuclidean (Fin d) =
      WithLp.toLp 2 := funext fun z ↦ by
    simp only [Function.comp_apply, ← complexToRealEuclidean_symm_eq_iso_symm,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [hcomp] at h_inv
  exact h_inv

private lemma hasLaw_sqrtTwo_complexToReal (d : ℕ) :
    HasLaw (fun z : Fin d → ℂ ↦ (Real.sqrt 2 : ℝ) • TauCeti.complexToRealEuclidean (Fin d) z)
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin d)))
      (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  refine ⟨((continuous_const_smul _).comp
    (TauCeti.complexToRealEuclidean (Fin d)).continuous).measurable.aemeasurable, ?_⟩
  rw [show (fun z : Fin d → ℂ ↦ (Real.sqrt 2 : ℝ) • TauCeti.complexToRealEuclidean (Fin d) z) =
      ((Real.sqrt 2 : ℝ) • ·) ∘ TauCeti.complexToRealEuclidean (Fin d) from rfl,
    ← Measure.map_map (continuous_const_smul (Real.sqrt 2)).measurable
      (TauCeti.complexToRealEuclidean (Fin d)).continuous.measurable,
    map_complexToRealEuclidean_properComplexGaussianMeasure (0 : Fin d → ℂ)
      (1 : Matrix (Fin d) (Fin d) ℂ),
    complexGaussianRealCovariance_one, map_zero]
  have hsm := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))
    (Matrix.PosSemidef.smul (Matrix.PosSemidef.one (n := Fin d ⊕ Fin d) (R := ℝ))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹)) 0 (Real.sqrt 2)
  simp only [zero_add, smul_zero, smul_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hsm
  rw [hsm, multivariateGaussian_one_eq_map_toLp_pi d, map_pi_eq_stdGaussian]

private lemma sphereDirection_linearIsometry_smul_pos {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F)
    {c : ℝ} (hc : 0 < c) (e : sphere (0 : F) 1) (x : E) :
    TauCeti.sphereDirection e (L (c • x)) =
      L.unitSphereIsometryEquiv
        (TauCeti.sphereDirection (L.unitSphereIsometryEquiv.symm e) x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [smul_zero, map_zero, TauCeti.sphereDirection_zero,
      LinearIsometryEquiv.unitSphereIsometryEquiv_symm]
    ext1; simp
  · have hcx : L (c • x) ≠ 0 := by simp [hx, hc.ne']
    ext1
    rw [TauCeti.coe_sphereDirection_of_ne_zero e hcx, L.coe_unitSphereIsometryEquiv_apply,
      TauCeti.coe_sphereDirection_of_ne_zero _ hx, map_smul,
      NormedSpace.normalize_smul_of_pos hc, NormedSpace.normalize, NormedSpace.normalize,
      L.norm_map, map_smul]

/-- The direction of a standard proper complex Gaussian vector on `ℂᵈ` (`d ≥ 1`) has law
`uniformSphereMeasure (EuclideanSpace ℂ (Fin d))`. -/
theorem map_sphereDirection_properComplexGaussianMeasure (d : ℕ)
    (e : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (fun z ↦ TauCeti.sphereDirection e (WithLp.toLp 2 z)) =
      uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  have h1 : (properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map
      (fun z ↦ TauCeti.sphereDirection e (WithLp.toLp 2 z)) =
      ((properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map (WithLp.toLp 2)).map
        (TauCeti.sphereDirection e) := by
    rw [Measure.map_map (TauCeti.measurable_sphereDirection e)
        (PiLp.continuous_toLp 2 _).measurable]
    rfl
  rw [h1, map_toLp_properComplexGaussianMeasure d]
  have hm_iso : Measurable (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      (complexToRealIso d).symm ((Real.sqrt (2⁻¹ : ℝ)) • x)) := by fun_prop
  rw [Measure.map_map (TauCeti.measurable_sphereDirection e) hm_iso]
  have hc : (0 : ℝ) < Real.sqrt (2⁻¹ : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hfun : TauCeti.sphereDirection e ∘
      (fun x ↦ (complexToRealIso d).symm ((Real.sqrt (2⁻¹ : ℝ)) • x)) =
      (complexToRealIso d).symm.unitSphereIsometryEquiv ∘
        TauCeti.sphereDirection ((complexToRealIso d).symm.unitSphereIsometryEquiv.symm e) :=
    funext fun x ↦ sphereDirection_linearIsometry_smul_pos (complexToRealIso d).symm hc e x
  rw [hfun,
    ← Measure.map_map (complexToRealIso d).symm.unitSphereIsometryEquiv.continuous.measurable
      (TauCeti.measurable_sphereDirection _),
    stdGaussian_map_sphereDirection]
  have hsub : (⇑(complexToRealIso d).symm.unitSphereIsometryEquiv) =
      Subtype.map (complexToRealIso d).symm (fun _ hx ↦ by simpa using hx) :=
    funext fun x ↦ Subtype.ext ((complexToRealIso d).symm.coe_unitSphereIsometryEquiv_apply x)
  rw [hsub, (complexToRealIso d).symm.map_uniformSphereMeasure]

/-- For `d ≥ 1`, the direction and squared Euclidean norm of a standard proper complex Gaussian
vector are independent. -/
theorem indepFun_sphereDirection_normSq_properComplexGaussianMeasure (d : ℕ)
    (e : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    IndepFun (fun z : Fin d → ℂ ↦ TauCeti.sphereDirection e (WithLp.toLp 2 z))
      (fun z : Fin d → ℂ ↦ ‖WithLp.toLp 2 z‖ ^ 2)
      (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  let L := (complexToRealIso d).symm
  have hind := (hasLaw_sqrtTwo_complexToReal d).indepFun_sphereDirection_norm_stdGaussian
    (L.unitSphereIsometryEquiv.symm e)
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hind' := hind.comp L.unitSphereIsometryEquiv.continuous.measurable
    (by fun_prop : Measurable fun r : ℝ ↦ ((Real.sqrt 2)⁻¹ * r) ^ 2)
  have hleft : (fun z : Fin d → ℂ ↦ L.unitSphereIsometryEquiv
      (TauCeti.sphereDirection (L.unitSphereIsometryEquiv.symm e)
        ((Real.sqrt 2 : ℝ) • TauCeti.complexToRealEuclidean (Fin d) z))) =
      fun z ↦ TauCeti.sphereDirection e (WithLp.toLp 2 z) := funext fun z ↦ by
    have h := (sphereDirection_linearIsometry_smul_pos L hc e
      ((Real.sqrt 2 : ℝ) • TauCeti.complexToRealEuclidean (Fin d) z)).symm
    have hsm : (Real.sqrt 2)⁻¹ • ((Real.sqrt 2 : ℝ) •
        TauCeti.complexToRealEuclidean (Fin d) z) =
        TauCeti.complexToRealEuclidean (Fin d) z := by
      rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_smul]
    have heqL : L (TauCeti.complexToRealEuclidean (Fin d) z) = WithLp.toLp 2 z :=
      (complexToRealIso d).symm_apply_apply (WithLp.toLp 2 z)
    rwa [hsm, heqL] at h
  have hright : (fun z : Fin d → ℂ ↦
      ((Real.sqrt 2)⁻¹ * ‖(Real.sqrt 2 : ℝ) • TauCeti.complexToRealEuclidean (Fin d) z‖) ^ 2) =
      fun z ↦ ‖WithLp.toLp 2 z‖ ^ 2 := funext fun z ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
    exact congrArg (· ^ 2) ((complexToRealIso d).norm_map (WithLp.toLp 2 z))
  exact hind'.congr (Filter.Eventually.of_forall (congrFun hleft))
    (Filter.Eventually.of_forall (congrFun hright))

private lemma expMeasure_one_eq_gammaMeasure : expMeasure (1 : ℝ) = gammaMeasure 1 1 := by
  rw [expMeasure_eq_withDensity, gammaMeasure_eq_withDensity_ofReal]
  refine congrArg (volume.withDensity ·) (funext fun x ↦ ?_)
  by_cases hx : 0 ≤ x <;>
    simp [gammaPDFReal, exponentialPDF, exponentialPDFReal, hx]

/-- The coordinate squared moduli `z ↦ (fun i ↦ ‖z i‖ ^ 2)` of a standard proper complex Gaussian
vector are i.i.d. `expMeasure 1`. -/
theorem map_normSq_coords_properComplexGaussianMeasure (d : ℕ) :
    (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (fun z i ↦ ‖z i‖ ^ 2) =
      Measure.pi (fun _ : Fin d ↦ expMeasure 1) := by
  let μ₀ := Measure.pi (fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 (2⁻¹ : ℝ≥0))
  have hm_eu : Measurable (fun z (k : Fin d ⊕ Fin d) ↦
      (TauCeti.complexToRealEuclidean (Fin d) z).ofLp k) :=
    measurable_pi_iff.mpr fun k ↦ (continuous_apply k).measurable.comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp
        (TauCeti.complexToRealEuclidean (Fin d)).continuous.measurable)
  have hpi : (properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map
      (fun z k ↦ (TauCeti.complexToRealEuclidean (Fin d) z).ofLp k) = μ₀ := by
    have h1 : (properComplexGaussianMeasure (0 : Fin d → ℂ)
          (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (TauCeti.complexToRealEuclidean (Fin d)) =
        (Measure.pi fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 1).map
          (fun x ↦ WithLp.toLp 2 (Real.sqrt (2⁻¹ : ℝ) • x)) := by
      rw [map_complexToRealEuclidean_properComplexGaussianMeasure (0 : Fin d → ℂ)
          (1 : Matrix (Fin d) (Fin d) ℂ),
        complexGaussianRealCovariance_one, map_zero]
      have hsm := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))
        (Matrix.PosSemidef.one (n := Fin d ⊕ Fin d) (R := ℝ)) 0 (Real.sqrt (2⁻¹ : ℝ))
      simp only [zero_add, smul_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hsm
      rw [← hsm, multivariateGaussian_one_eq_map_toLp_pi d,
        Measure.map_map (continuous_const_smul (Real.sqrt (2⁻¹ : ℝ))).measurable
          (PiLp.continuous_toLp 2 _).measurable]
      rfl
    have h2 := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin d ⊕ Fin d) → _)) h1
    have hm_lp : Measurable (fun x : Fin d ⊕ Fin d → ℝ ↦
        WithLp.toLp 2 (Real.sqrt (2⁻¹ : ℝ) • x)) := by fun_prop
    rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
        (TauCeti.complexToRealEuclidean (Fin d)).continuous.measurable,
      Measure.map_map (PiLp.continuous_ofLp 2 _).measurable hm_lp] at h2
    have h2' : (Measure.pi fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 1).map
        (fun x (k : Fin d ⊕ Fin d) ↦ Real.sqrt (2⁻¹ : ℝ) * x k) = μ₀ := by
      rw [Measure.pi_map_pi (f := fun _ : Fin d ⊕ Fin d ↦ (Real.sqrt (2⁻¹ : ℝ) * ·))
          (fun _ ↦ (continuous_const.mul continuous_id).aemeasurable)]
      refine congrArg Measure.pi (funext fun _ ↦ ?_)
      have hg := gaussianReal_map_const_add_const_mul (0 : ℝ) 1 0 (Real.sqrt (2⁻¹ : ℝ))
      simp only [zero_add, mul_zero] at hg
      convert hg using 2
      ext; norm_num
    exact h2.trans h2'
  have hind_coord : iIndepFun (fun k (x : Fin d ⊕ Fin d → ℝ) ↦ x k) μ₀ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let W : Fin d → (Fin d ⊕ Fin d → ℝ) → ℝ := fun i x ↦ x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦
    ((measurable_pi_apply _).pow_const 2).add ((measurable_pi_apply _).pow_const 2)
  have hind_W : iIndepFun W μ₀ := by
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun F sets hsets ↦ ?_
    classical
    induction F using Finset.induction with
    | empty => simp
    | @insert j₀ F' hj₀ ih =>
      let S : Finset (Fin d ⊕ Fin d) := {Sum.inl j₀, Sum.inr j₀}
      let T : Finset (Fin d ⊕ Fin d) := F'.biUnion fun j ↦ {Sum.inl j, Sum.inr j}
      have hST : Disjoint S T := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        have hne : j₀ ≠ j := fun h ↦ hj₀ (h ▸ hj)
        simp [S, hne.symm]
      have hind2 := hind_coord.indepFun_finset S T hST (fun k ↦ measurable_pi_apply k)
      let f1 : ((k : S) → ℝ) → ℝ := fun u ↦
        u ⟨Sum.inl j₀, by simp [S]⟩ ^ 2 + u ⟨Sum.inr j₀, by simp [S]⟩ ^ 2
      let f2 : ((k : T) → ℝ) → (F' → ℝ) := fun v j ↦
        v ⟨Sum.inl j.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, by simp⟩⟩ ^ 2 +
          v ⟨Sum.inr j.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, by simp⟩⟩ ^ 2
      have hf1 : Measurable f1 :=
        ((measurable_pi_apply _).pow_const 2).add ((measurable_pi_apply _).pow_const 2)
      have hf2 : Measurable f2 := measurable_pi_iff.mpr fun _ ↦
        ((measurable_pi_apply _).pow_const 2).add ((measurable_pi_apply _).pow_const 2)
      have hmul := (hind2.comp hf1 hf2).measure_inter_preimage_eq_mul (sets j₀)
        (Set.univ.pi fun j : F' ↦ sets j.1) (hsets j₀ (Finset.mem_insert_self j₀ F'))
        (.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2))
      have hpre1 : (f1 ∘ fun x (k : S) ↦ x k.1) ⁻¹' sets j₀ = W j₀ ⁻¹' sets j₀ := rfl
      have hpre2 : (f2 ∘ fun x (k : T) ↦ x k.1) ⁻¹' (Set.univ.pi fun j : F' ↦ sets j.1) =
          ⋂ j ∈ F', W j ⁻¹' sets j := by ext x; simp [f2, W]
      rw [hpre1, hpre2] at hmul
      rw [Finset.set_biInter_insert, hmul, Finset.prod_insert hj₀,
        ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]
  have hpi_W : μ₀.map (fun x i ↦ W i x) = Measure.pi (fun i : Fin d ↦ μ₀.map (W i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hW_meas i).aemeasurable)).mp hind_W
  have hcomp_W : (fun x : Fin d ⊕ Fin d → ℝ ↦ fun i ↦ W i x) ∘
      (fun z (k : Fin d ⊕ Fin d) ↦ (TauCeti.complexToRealEuclidean (Fin d) z).ofLp k) =
      fun z i ↦ ‖z i‖ ^ 2 := funext fun z ↦ funext fun i ↦ by
    simp only [Function.comp_apply, W, TauCeti.complexToRealEuclidean_apply, Sum.elim_inl,
      Sum.elim_inr, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hmap_all : (properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map (fun z i ↦ ‖z i‖ ^ 2) =
      μ₀.map (fun x i ↦ W i x) := by
    rw [← hpi, Measure.map_map (measurable_pi_iff.mpr hW_meas) hm_eu, hcomp_W]
  have hmarg : ∀ i : Fin d, μ₀.map (W i) = expMeasure 1 := fun i ↦ by
    have hi1 : (properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map (fun z ↦ ‖z i‖ ^ 2) =
        expMeasure 1 := by
      have hm := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin d → ℂ)
        (Matrix.PosSemidef.one (n := Fin d) (R := ℂ)) i
      simpa using hm
    rw [← hi1, ← hpi, Measure.map_map (hW_meas i) hm_eu]
    congr 1; funext z; simp [W, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hmap_all, hpi_W]
  exact congrArg Measure.pi (funext hmarg)

/-- The squared Euclidean norm `‖WithLp.toLp 2 z‖ ^ 2` of a standard proper complex Gaussian
vector on `ℂᵈ` (`d ≥ 1`) follows `gammaMeasure d 1`. -/
theorem map_normSq_properComplexGaussianMeasure (d : ℕ) [NeZero d] :
    (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (fun z ↦ ‖WithLp.toLp 2 z‖ ^ 2) =
      gammaMeasure (d : ℝ) 1 := by
  have hsum : (fun z : Fin d → ℂ ↦ ‖WithLp.toLp 2 z‖ ^ 2) =
      (fun x : Fin d → ℝ ↦ ∑ i, x i) ∘ (fun z i ↦ ‖z i‖ ^ 2) := funext fun z ↦ by
    rw [Function.comp_apply, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hsum, ← Measure.map_map (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).norm.pow_const 2)),
    map_normSq_coords_properComplexGaussianMeasure d]
  have h := map_sum_pi_gammaMeasure (a := fun _ : Fin d ↦ (1 : ℝ)) (r := 1)
    (fun _ ↦ one_pos) one_pos
  simpa [expMeasure_one_eq_gammaMeasure] using h

/-- For `d ≥ 1`, pushing forward `uniformSphereMeasure (EuclideanSpace ℂ (Fin d))` under the
coordinatewise squared-modulus map `η ↦ WithLp.toLp 2 (fun i ↦ ‖η i‖ ^ 2)` yields the symmetric
Dirichlet distribution `dirichletMeasure (fun _ : Fin d ↦ 1)`. -/
theorem map_normSq_uniformSphereMeasure_eq_dirichlet (d : ℕ) [NeZero d] :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))).map
        (fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
          WithLp.toLp 2 (fun i : Fin d ↦ ‖(η : EuclideanSpace ℂ (Fin d)) i‖ ^ 2)) =
      dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ)) := by
  let e := northPole d
  let f : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) :=
    fun η ↦ WithLp.toLp 2 (fun i : Fin d ↦ ‖(η : EuclideanSpace ℂ (Fin d)) i‖ ^ 2)
  have hf_meas : Measurable f :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
          continuous_subtype_val)).measurable.norm.pow_const 2)
  have hm_dir : Measurable (fun z : Fin d → ℂ ↦
      TauCeti.sphereDirection e (WithLp.toLp 2 z)) :=
    (TauCeti.measurable_sphereDirection e).comp (PiLp.continuous_toLp 2 _).measurable
  rw [← map_sphereDirection_properComplexGaussianMeasure d e, Measure.map_map hf_meas hm_dir]
  have hae : (f ∘ fun z : Fin d → ℂ ↦ TauCeti.sphereDirection e (WithLp.toLp 2 z)) =ᵐ[
      properComplexGaussianMeasure (0 : Fin d → ℂ) 1]
      (dirichletNormalize ∘ fun z i ↦ ‖z i‖ ^ 2) := by
    have hnz : ∀ᵐ z ∂properComplexGaussianMeasure (0 : Fin d → ℂ) 1,
        ‖WithLp.toLp 2 z‖ ^ 2 ≠ 0 := by
      have hm : (properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map
          (fun z ↦ ‖WithLp.toLp 2 z‖ ^ 2) = gammaMeasure (d : ℝ) 1 :=
        map_normSq_properComplexGaussianMeasure d
      have h0 : properComplexGaussianMeasure (0 : Fin d → ℂ) 1
          {z : Fin d → ℂ | ‖WithLp.toLp 2 z‖ ^ 2 = 0} = 0 := by
        change properComplexGaussianMeasure (0 : Fin d → ℂ) 1
          ((fun z : Fin d → ℂ ↦ ‖WithLp.toLp 2 z‖ ^ 2) ⁻¹' {0}) = 0
        rw [← Measure.map_apply
          ((PiLp.continuous_toLp 2 _).measurable.norm.pow_const 2)
          (measurableSet_singleton 0), hm, gammaMeasure_eq_withDensity_ofReal,
          withDensity_apply _ (measurableSet_singleton 0)]
        rw [Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
      exact ae_iff.mpr (by simpa only [ne_eq, not_not] using h0)
    filter_upwards [hnz] with z hz
    have hznz : WithLp.toLp 2 z ≠ 0 := fun h0 ↦ hz (by simp [h0])
    have hnorm_sq : ∑ j : Fin d, ‖z j‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    ext i
    simp only [f, Function.comp_apply, TauCeti.coe_sphereDirection_of_ne_zero e hznz,
      NormedSpace.normalize, PiLp.toLp_apply, dirichletNormalize_apply, div_eq_inv_mul]
    change ‖‖WithLp.toLp 2 z‖⁻¹ • z i‖ ^ 2 = (∑ x, ‖z x‖ ^ 2)⁻¹ * ‖z i‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow,
      hnorm_sq]
  rw [Measure.map_congr hae,
    ← Measure.map_map measurable_dirichletNormalize
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).norm.pow_const 2),
    map_normSq_coords_properComplexGaussianMeasure d,
    show (Measure.pi fun _ : Fin d ↦ expMeasure 1) =
      Measure.pi fun _ : Fin d ↦ gammaMeasure 1 1 by simp [expMeasure_one_eq_gammaMeasure],
    ← dirichletMeasure_of_pos (ι := Fin d) (a := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)]

/-- Orthogonal projection of `z : Fin d → ℂ` onto the orthogonal complement `(ℂ η)⊥` of a unit
vector `η : S_ℂ^{d-1}`. -/
def projOrth {d : ℕ} (η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) (z : Fin d → ℂ) : Fin d → ℂ :=
  z - ⟪(η : EuclideanSpace ℂ (Fin d)), WithLp.toLp 2 z⟫_ℂ • (η : EuclideanSpace ℂ (Fin d)).ofLp

/-- Definitional expansion of `projOrth`. -/
theorem projOrth_def {d : ℕ} (η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) (z : Fin d → ℂ) :
    projOrth η z =
      z - ⟪(η : EuclideanSpace ℂ (Fin d)), WithLp.toLp 2 z⟫_ℂ •
        (η : EuclideanSpace ℂ (Fin d)).ofLp := by rw [projOrth]

/-- Entrywise formula for `projOrth`. -/
@[simp]
theorem projOrth_apply {d : ℕ} (η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1)
    (z : Fin d → ℂ) (i : Fin d) :
    projOrth η z i =
      z i - ⟪(η : EuclideanSpace ℂ (Fin d)), WithLp.toLp 2 z⟫_ℂ *
        (η : EuclideanSpace ℂ (Fin d)) i := by rw [projOrth]; rfl

/-- `projOrth η` is continuous. -/
@[continuity, fun_prop]
theorem continuous_projOrth {d : ℕ} (η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    Continuous (projOrth η) := by
  have hinner : Continuous fun z : Fin d → ℂ ↦
      ⟪(η : EuclideanSpace ℂ (Fin d)), WithLp.toLp 2 z⟫_ℂ :=
    continuous_const.inner (PiLp.continuous_toLp 2 _)
  exact continuous_id.sub (hinner.smul continuous_const)

private def consZeroSucc {d : ℕ} [NeZero d] (y : Fin (d - 1) → ℂ) : Fin d → ℂ :=
  fun i ↦ if hi : i = 0 then 0 else y ⟨i.val - 1, by
    have := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h)); omega⟩

private lemma norm_consZeroSucc {d : ℕ} [NeZero d] (y : Fin (d - 1) → ℂ) :
    ‖WithLp.toLp 2 (consZeroSucc y)‖ = ‖WithLp.toLp 2 y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  let e := finCongr (Nat.sub_add_cancel (NeZero.one_le (n := d)))
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  have he0 : e 0 = 0 := Fin.ext rfl
  have he_succ (j : Fin (d - 1)) : e j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
  simp [consZeroSucc, he0, he_succ]

private lemma sphereDirection_consZeroSucc {d : ℕ} [NeZero d] [NeZero (d - 1)]
    (y : Fin (d - 1) → ℂ) :
    TauCeti.sphereDirection (embedSuccSphere d (northPole (d - 1)))
        (WithLp.toLp 2 (consZeroSucc y)) =
      embedSuccSphere d (TauCeti.sphereDirection (northPole (d - 1)) (WithLp.toLp 2 y)) := by
  by_cases hy : y = 0
  · subst hy
    have hcz : consZeroSucc (0 : Fin (d - 1) → ℂ) = 0 := funext fun i ↦ by
      by_cases hi : i = 0 <;> simp [consZeroSucc, hi]
    simp [hcz]
  · have hyLp : WithLp.toLp 2 y ≠ 0 := fun h ↦ hy (WithLp.toLp_injective 2 h)
    have hcLp : WithLp.toLp 2 (consZeroSucc y) ≠ 0 := fun h ↦ hyLp <| by
      rw [← norm_eq_zero, ← norm_consZeroSucc, h, norm_zero]
    ext i
    rw [TauCeti.coe_sphereDirection_of_ne_zero _ hcLp, NormedSpace.normalize]
    by_cases hi : i = 0
    · subst hi; simp [consZeroSucc]
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
      let i' : Fin (d - 1) := ⟨i.val - 1, by omega⟩
      have hi' : (⟨i'.val + 1, by omega⟩ : Fin d) = i := Fin.ext (by simp [i']; omega)
      conv_rhs => rw [← hi', embedSuccSphere_apply_succ]
      rw [TauCeti.coe_sphereDirection_of_ne_zero _ hyLp, NormedSpace.normalize, norm_consZeroSucc]
      simp [consZeroSucc, hi, i']

/-- Joint law of the normalized direction and squared norm of the orthogonal projection
`projOrth η z` of a standard proper complex Gaussian `z` onto `(ℂ η)⊥`. -/
theorem map_projOrth_properComplexGaussianMeasure (d : ℕ) [NeZero d] [NeZero (d - 1)]
    (η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (fun z ↦ (TauCeti.sphereDirection
            (actSphere (sphereSection d η) (embedSuccSphere d (northPole (d - 1))))
            (WithLp.toLp 2 (projOrth η z)),
          ‖WithLp.toLp 2 (projOrth η z)‖ ^ 2)) =
      ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (d - 1)))).map
          (fun ν ↦ actSphere (sphereSection d η) (embedSuccSphere d ν))).prod
        (gammaMeasure ((d - 1 : ℕ) : ℝ) 1) := by
  let U := sphereSection d η
  let e₁ := actSphere U (embedSuccSphere d (northPole (d - 1)))
  let tail : (Fin d → ℂ) → (Fin (d - 1) → ℂ) := fun w j ↦ w ⟨j.val + 1, by omega⟩
  have hUinv : (properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map (fun z ↦ (U⁻¹).1 *ᵥ z) =
      properComplexGaussianMeasure (0 : Fin d → ℂ) 1 :=
    map_mulVec_properComplexGaussianMeasure_unitary U⁻¹
  have hproj_eq : ∀ w : Fin d → ℂ,
      projOrth η (U.1 *ᵥ w) = U.1 *ᵥ consZeroSucc (tail w) := fun w ↦ by
    have hη : (η : EuclideanSpace ℂ (Fin d)) =
        toLinearIsometryEquiv U (northPole d : EuclideanSpace ℂ (Fin d)) := by
      have hact := actSphere_sphereSection_northPole d η
      exact (congrArg Subtype.val hact).symm.trans (coe_actSphere U (northPole d))
    have hUw : WithLp.toLp 2 (U.1 *ᵥ w) = toLinearIsometryEquiv U (WithLp.toLp 2 w) := by
      ext i; rw [toLinearIsometryEquiv_apply]
    have hinner : ⟪(η : EuclideanSpace ℂ (Fin d)), WithLp.toLp 2 (U.1 *ᵥ w)⟫_ℂ = w 0 := by
      rw [hη, hUw, (toLinearIsometryEquiv U).inner_map_map,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (0 : Fin d)]
      · simp
      · intro i _ hi0; simp [hi0]
      · intro h0; exact absurd (Finset.mem_univ (0 : Fin d)) h0
    rw [projOrth_def, hinner]
    have hηofLp : (η : EuclideanSpace ℂ (Fin d)).ofLp =
        U.1 *ᵥ (northPole d : EuclideanSpace ℂ (Fin d)).ofLp := by
      rw [hη, toLinearIsometryEquiv_apply]
    rw [hηofLp, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    congr 1; ext k
    by_cases hk : k = 0
    · subst hk; simp [consZeroSucc]
    · have hnp : (northPole d : EuclideanSpace ℂ (Fin d)).ofLp k = 0 :=
        northPole_apply_of_ne_zero d hk
      change w k - w 0 * (northPole d : EuclideanSpace ℂ (Fin d)).ofLp k = consZeroSucc (tail w) k
      rw [hnp, mul_zero, sub_zero, consZeroSucc]; split_ifs
      dsimp only [tail]; congr 1; ext1
      have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h ↦ hk (Fin.ext h))
      simp; omega
  have hmap_U : ∀ y : Fin (d - 1) → ℂ,
      (TauCeti.sphereDirection e₁ (WithLp.toLp 2 (U.1 *ᵥ consZeroSucc y)),
        ‖WithLp.toLp 2 (U.1 *ᵥ consZeroSucc y)‖ ^ 2) =
      (actSphere U (embedSuccSphere d
          (TauCeti.sphereDirection (northPole (d - 1)) (WithLp.toLp 2 y))),
        ‖WithLp.toLp 2 y‖ ^ 2) := fun y ↦ by
    have h1 : WithLp.toLp 2 (U.1 *ᵥ consZeroSucc y) =
        toLinearIsometryEquiv U (WithLp.toLp 2 (consZeroSucc y)) := by
      ext i; rw [toLinearIsometryEquiv_apply]
    have hnorm : ‖WithLp.toLp 2 (U.1 *ᵥ consZeroSucc y)‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
      rw [h1, (toLinearIsometryEquiv U).norm_map, norm_consZeroSucc]
    refine Prod.ext ?_ hnorm
    by_cases hy : y = 0
    · subst hy
      have hc : consZeroSucc (0 : Fin (d - 1) → ℂ) = 0 := funext fun i ↦ by
        by_cases hi : i = 0 <;> simp [consZeroSucc, hi]
      simp [hc, e₁]
    · have hc0 : WithLp.toLp 2 (consZeroSucc y) ≠ 0 := fun h ↦ hy <| by
        have h' : ‖WithLp.toLp 2 y‖ = 0 := by rw [← norm_consZeroSucc, h, norm_zero]
        exact WithLp.toLp_injective 2 (norm_eq_zero.mp h')
      have hdir : TauCeti.sphereDirection e₁
          (toLinearIsometryEquiv U (WithLp.toLp 2 (consZeroSucc y))) =
          actSphere U (TauCeti.sphereDirection (embedSuccSphere d (northPole (d - 1)))
            (WithLp.toLp 2 (consZeroSucc y))) := by
        ext1
        have hU0 : toLinearIsometryEquiv U (WithLp.toLp 2 (consZeroSucc y)) ≠ 0 :=
          mt (LinearIsometryEquiv.map_eq_zero_iff _).mp hc0
        have hsmul : ∀ (r : ℝ) (v : EuclideanSpace ℂ (Fin d)),
            toLinearIsometryEquiv U (r • v) = r • toLinearIsometryEquiv U v := fun r v ↦ by
          rw [← algebraMap_smul ℂ r v, ← algebraMap_smul ℂ r (toLinearIsometryEquiv U v), map_smul]
        rw [TauCeti.coe_sphereDirection_of_ne_zero e₁ hU0, coe_actSphere,
          TauCeti.coe_sphereDirection_of_ne_zero _ hc0, NormedSpace.normalize,
          NormedSpace.normalize, (toLinearIsometryEquiv U).norm_map, hsmul]
      rw [h1, hdir, sphereDirection_consZeroSucc]
  have hmeas_inv : Measurable fun z : Fin d → ℂ ↦ (U⁻¹).1 *ᵥ z :=
    (Matrix.mulVecLin (U⁻¹).1).continuous_of_finiteDimensional.measurable
  have hcomp_z : (fun z : Fin d → ℂ ↦
      (TauCeti.sphereDirection e₁ (WithLp.toLp 2 (projOrth η z)),
        ‖WithLp.toLp 2 (projOrth η z)‖ ^ 2)) =
      (fun y : Fin (d - 1) → ℂ ↦
        (actSphere U (embedSuccSphere d
            (TauCeti.sphereDirection (northPole (d - 1)) (WithLp.toLp 2 y))),
          ‖WithLp.toLp 2 y‖ ^ 2)) ∘
        (tail ∘ fun z ↦ (U⁻¹).1 *ᵥ z) := funext fun z ↦ by
    have hUU : U.1 *ᵥ ((U⁻¹).1 *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
        Matrix.one_mulVec]
    simp only [Function.comp_apply, ← hmap_U, ← hproj_eq, hUU]
  have htail_law : (properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map tail =
      properComplexGaussianMeasure (0 : Fin (d - 1) → ℂ)
        (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ) := by
    let f_idx : Fin (d - 1) → Fin d := fun j ↦ ⟨j.val + 1, by omega⟩
    have hmc := map_comp_properComplexGaussianMeasure (0 : Fin d → ℂ)
      (Matrix.PosSemidef.one (n := Fin d) (R := ℂ)) f_idx
    have hsub : (1 : Matrix (Fin d) (Fin d) ℂ).submatrix f_idx f_idx = 1 := by
      ext i j; simp [Matrix.one_apply, f_idx, Fin.ext_iff]
    rw [hsub] at hmc
    exact hmc
  have htail_meas : Measurable tail := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  have hy_meas : Measurable fun y : Fin (d - 1) → ℂ ↦
      (TauCeti.sphereDirection (northPole (d - 1)) (WithLp.toLp 2 y),
        ‖WithLp.toLp 2 y‖ ^ 2) :=
    ((TauCeti.measurable_sphereDirection _).comp (PiLp.continuous_toLp 2 _).measurable).prodMk
      ((PiLp.continuous_toLp 2 _).measurable.norm.pow_const 2)
  have hprod_y : (properComplexGaussianMeasure (0 : Fin (d - 1) → ℂ) 1).map
      (fun y ↦ (TauCeti.sphereDirection (northPole (d - 1)) (WithLp.toLp 2 y),
        ‖WithLp.toLp 2 y‖ ^ 2)) =
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin (d - 1)))).prod
        (gammaMeasure ((d - 1 : ℕ) : ℝ) 1) := by
    have hind := indepFun_sphereDirection_normSq_properComplexGaussianMeasure (d - 1)
      (northPole (d - 1))
    have hme : (properComplexGaussianMeasure (0 : Fin (d - 1) → ℂ) 1).map
        (fun y ↦ (TauCeti.sphereDirection (northPole (d - 1)) (WithLp.toLp 2 y),
          ‖WithLp.toLp 2 y‖ ^ 2)) =
        ((properComplexGaussianMeasure (0 : Fin (d - 1) → ℂ) 1).map
          (fun y ↦ TauCeti.sphereDirection (northPole (d - 1)) (WithLp.toLp 2 y))).prod
          ((properComplexGaussianMeasure (0 : Fin (d - 1) → ℂ) 1).map
            (fun y ↦ ‖WithLp.toLp 2 y‖ ^ 2)) :=
      (indepFun_iff_map_prod_eq_prod_map_map
        ((TauCeti.measurable_sphereDirection _).comp
          (PiLp.continuous_toLp 2 _).measurable).aemeasurable
        ((PiLp.continuous_toLp 2 _).measurable.norm.pow_const 2).aemeasurable).mp hind
    rw [hme, map_sphereDirection_properComplexGaussianMeasure (d - 1) (northPole (d - 1)),
      map_normSq_properComplexGaussianMeasure (d - 1)]
  have hrot_meas : Measurable (fun ν : sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1 ↦
      actSphere U (embedSuccSphere d ν)) :=
    (continuous_actSphere_right U).measurable.comp (continuous_embedSuccSphere d).measurable
  have hcomp_rot : (fun y : Fin (d - 1) → ℂ ↦
      (actSphere U (embedSuccSphere d
          (TauCeti.sphereDirection (northPole (d - 1)) (WithLp.toLp 2 y))),
        ‖WithLp.toLp 2 y‖ ^ 2)) =
      Prod.map (fun ν ↦ actSphere U (embedSuccSphere d ν)) id ∘
        (fun y ↦ (TauCeti.sphereDirection (northPole (d - 1)) (WithLp.toLp 2 y),
          ‖WithLp.toLp 2 y‖ ^ 2)) := rfl
  rw [hcomp_z, hcomp_rot,
    ← Measure.map_map ((hrot_meas.prodMap measurable_id).comp hy_meas)
      (htail_meas.comp hmeas_inv),
    ← Measure.map_map htail_meas hmeas_inv, hUinv, htail_law,
    ← Measure.map_map (hrot_meas.prodMap measurable_id) hy_meas, hprod_y,
    ← Measure.map_prod_map _ _ hrot_meas measurable_id, Measure.map_id]

end GaussianAndDirichlet

end ProbabilityTheory

namespace Matrix.UnitaryGroup

open TauCeti TauCeti.Probability

/-- **Two-column Gram--Schmidt realization**: for `d ≥ 2` and `j ≠ k`, applying Gram--Schmidt
normalization to two i.i.d. standard proper complex Gaussian vectors `(g₁, g₂)` yields the
exact joint law of two columns `(colVec P j, colVec P k)` of a Haar-distributed matrix
`P ∈ U(d)`. -/
theorem map_gramSchmidt_properComplexGaussian_eq_col_pair (d : ℕ) [NeZero d] [NeZero (d - 1)]
    {j k : Fin d} (hjk : j ≠ k) :
    ((properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)).prod
        (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ))).map
      (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        let u₁ := TauCeti.sphereDirection (northPole d) (WithLp.toLp 2 p.1)
        let u₂ := TauCeti.sphereDirection
          (actSphere (sphereSection d u₁) (embedSuccSphere d (northPole (d - 1))))
          (WithLp.toLp 2 (ProbabilityTheory.projOrth u₁ p.2))
        (u₁, u₂)) =
      (haarProbMeasure d).map (fun P ↦ (colVec P j, colVec P k)) := by
  let μ := properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)
  let σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin d))
  let σ' := uniformSphereMeasure (EuclideanSpace ℂ (Fin (d - 1)))
  let F : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → (Fin d → ℂ) →
      sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := fun η g₂ ↦
    TauCeti.sphereDirection
      (actSphere (sphereSection d η) (embedSuccSphere d (northPole (d - 1))))
      (WithLp.toLp 2 (ProbabilityTheory.projOrth η g₂))
  let u₁fn : (Fin d → ℂ) → sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := fun g₁ ↦
    TauCeti.sphereDirection (northPole d) (WithLp.toLp 2 g₁)
  have hu₁_meas : Measurable u₁fn :=
    (TauCeti.measurable_sphereDirection _).comp (PiLp.continuous_toLp 2 _).measurable
  have hF_meas : Measurable (Function.uncurry F) := by
    let e_rot : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 →
        sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := fun η ↦
      actSphere (sphereSection d η) (embedSuccSphere d (northPole (d - 1)))
    have he_rot : Measurable e_rot :=
      continuous_actSphere.measurable.comp
        ((measurable_sphereSection d).prodMk measurable_const)
    have hproj : Measurable (fun p : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 × (Fin d → ℂ) ↦
        WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2)) := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
      refine measurable_snd.sub ?_
      have h_in : Measurable (fun p : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 × (Fin d → ℂ) ↦
          ⟪(p.1 : EuclideanSpace ℂ (Fin d)), WithLp.toLp 2 p.2⟫_ℂ) :=
        ((continuous_subtype_val.comp continuous_fst).inner
          ((PiLp.continuous_toLp 2 _).comp continuous_snd)).measurable
      exact h_in.smul ((PiLp.continuous_ofLp 2 _).measurable.comp
        (continuous_subtype_val.measurable.comp measurable_fst))
    classical
    have hif : Function.uncurry F = fun p ↦
        ⟨if WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2) = 0
          then (e_rot p.1 : EuclideanSpace ℂ (Fin d))
          else NormedSpace.normalize (WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2)), by
          split_ifs with h0
          · exact (e_rot p.1).2
          · rw [mem_sphere_zero_iff_norm, NormedSpace.norm_normalize h0]⟩ := funext fun p ↦ by
      ext1
      change (TauCeti.sphereDirection (e_rot p.1)
          (WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2)) : EuclideanSpace ℂ (Fin d)) = _
      by_cases h0 : WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2) = 0
      · simp [h0]
      · simp [h0, TauCeti.coe_sphereDirection_of_ne_zero _ h0]
    have hite : Measurable fun p : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 × (Fin d → ℂ) ↦
        if WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2) = 0
        then (e_rot p.1 : EuclideanSpace ℂ (Fin d))
        else NormedSpace.normalize (WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2)) := by
      refine Measurable.ite ((measurableSet_singleton 0).preimage hproj)
        ((continuous_subtype_val.measurable.comp he_rot).comp measurable_fst) ?_
      have hnorm_eq : (fun p : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 × (Fin d → ℂ) ↦
          NormedSpace.normalize (WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2))) =
          fun p ↦ (‖WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2)‖)⁻¹ •
            WithLp.toLp 2 (ProbabilityTheory.projOrth p.1 p.2) := rfl
      rw [hnorm_eq]
      exact hproj.norm.inv.smul hproj
    rw [hif]; exact hite.subtype_mk
  let G₁ : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 × (Fin d → ℂ) →
      sphere (0 : EuclideanSpace ℂ (Fin d)) 1 × sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
    fun p ↦ (p.1, F p.1 p.2)
  have hG₁ : Measurable G₁ := measurable_fst.prodMk hF_meas
  let Ψ : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ×
        sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin d)) 1 × sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
    fun p ↦ (p.1, actSphere (sphereSection d p.1) (embedSuccSphere d p.2))
  have hΨ : Measurable Ψ := measurable_fst.prodMk <| continuous_actSphere.measurable.comp <|
    ((measurable_sphereSection d).comp measurable_fst).prodMk
      ((continuous_embedSuccSphere d).measurable.comp measurable_snd)
  have hcomp : (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ (u₁fn p.1, F (u₁fn p.1) p.2)) =
      G₁ ∘ Prod.map u₁fn id := rfl
  rw [hcomp, ← Measure.map_map hG₁ (hu₁_meas.prodMap measurable_id),
    ← Measure.map_prod_map μ μ hu₁_meas measurable_id, Measure.map_id,
    ProbabilityTheory.map_sphereDirection_properComplexGaussianMeasure d (northPole d),
    map_col_pair_haarProbMeasure d hjk]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hG₁ hs, Measure.map_apply hΨ hs,
    Measure.prod_apply (hs.preimage hG₁), Measure.prod_apply (hs.preimage hΨ)]
  refine lintegral_congr fun η ↦ ?_
  have : IsProbabilityMeasure (gammaMeasure ((d - 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (NeZero.pos (d - 1))) one_pos
  have hmFη : Measurable (F η) := hF_meas.comp (measurable_const.prodMk measurable_id)
  have hm_emb : Measurable (fun ν : sphere (0 : EuclideanSpace ℂ (Fin (d - 1))) 1 ↦
      actSphere (sphereSection d η) (embedSuccSphere d ν)) :=
    (continuous_actSphere_right _).measurable.comp (continuous_embedSuccSphere d).measurable
  have hlaw : μ.map (F η) =
      σ'.map (fun ν ↦ actSphere (sphereSection d η) (embedSuccSphere d ν)) := by
    have hproj := congrArg (Measure.map Prod.fst)
      (ProbabilityTheory.map_projOrth_properComplexGaussianMeasure d η)
    have hm1 : Measurable fun z : Fin d → ℂ ↦
        (F η z, ‖WithLp.toLp 2 (ProbabilityTheory.projOrth η z)‖ ^ 2) :=
      hmFη.prodMk
        (((PiLp.continuous_toLp 2 _).measurable.comp
          (ProbabilityTheory.continuous_projOrth η).measurable).norm.pow_const 2)
    rw [Measure.map_map measurable_fst hm1, Measure.map_fst_prod,
      measure_univ, one_smul] at hproj
    exact hproj
  have ht : MeasurableSet (Prod.mk η ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
  have h1 : Prod.mk η ⁻¹' (G₁ ⁻¹' s) = F η ⁻¹' (Prod.mk η ⁻¹' s) := rfl
  have h2 : Prod.mk η ⁻¹' (Ψ ⁻¹' s) =
      (fun ν ↦ actSphere (sphereSection d η) (embedSuccSphere d ν)) ⁻¹' (Prod.mk η ⁻¹' s) := rfl
  rw [h1, h2, ← Measure.map_apply hmFη ht, ← Measure.map_apply hm_emb ht, hlaw]

/-! ### 2. Degree-2 and degree-4 Haar matrix moments -/

section HaarMoments

private lemma integrable_unitary_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Matrix.unitaryGroup (Fin d) ℂ → E} (hf : Continuous f) :
    Integrable f (haarProbMeasure d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma sum_norm_sq_col {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    ∑ m : Fin d, ‖P.1 m j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp P.2) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hre := congrArg Complex.re h
  simp only [star_apply, Matrix.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.one_re] at hre
  exact hre

private lemma sum_norm_sq_row {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ) (m : Fin d) :
    ∑ j : Fin d, ‖P.1 m j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp P.2) m) m
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hre := congrArg Complex.re h
  simp only [star_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.one_re] at hre
  exact hre

/-- **Orthogonality of distinct entries / degree-2 vanishing**: whenever `(m, j) ≠ (n, k)`,
`∫ P, star (P.1 m j) * P.1 n k ∂haarProbMeasure d = 0`. -/
theorem integral_conj_entry_mul_entry_eq_zero {d : ℕ} {m n j k : Fin d}
    (h : (m, j) ≠ (n, k)) :
    ∫ P, star (P.1 m j) * P.1 n k ∂haarProbMeasure d = 0 := by
  by_cases hjk : j ≠ k
  · let z : Fin d → Circle := Function.update (1 : Fin d → Circle) k (-1)
    have hz : (z k : ℂ) = -1 := by dsimp [z]; rw [Function.update_self]; simp
    have hzj : (z j : ℂ) = 1 := by dsimp [z]; rw [Function.update_of_ne hjk]; rfl
    have hinv := integral_mul_right_unitaryTorusHom z
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ star (P.1 m j) * P.1 n k)
    have hpt : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        star (((P * unitaryTorusHom (Fin d) z : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m j) *
          ((P * unitaryTorusHom (Fin d) z : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) n k =
          -(star (P.1 m j) * P.1 n k) := fun P ↦ by
      rw [coe_mul_unitaryTorusHom_apply, coe_mul_unitaryTorusHom_apply, hzj, mul_one, hz]
      ring
    simp_rw [hpt, integral_neg] at hinv
    rw [neg_eq_iff_add_eq_zero, ← two_mul] at hinv
    exact (mul_eq_zero.mp hinv).resolve_left two_ne_zero
  · have hmn : m ≠ n := fun hmn' ↦ h (Prod.ext hmn' (not_ne_iff.mp hjk))
    let z : Fin d → Circle := Function.update (1 : Fin d → Circle) n (-1)
    have hz : (z n : ℂ) = -1 := by dsimp [z]; rw [Function.update_self]; simp
    have hzm : (z m : ℂ) = 1 := by dsimp [z]; rw [Function.update_of_ne hmn]; rfl
    have hinv := integral_mul_left_unitaryTorusHom z
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ star (P.1 m j) * P.1 n k)
    have hpt : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        star (((unitaryTorusHom (Fin d) z * P : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m j) *
          ((unitaryTorusHom (Fin d) z * P : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) n k =
          -(star (P.1 m j) * P.1 n k) := fun P ↦ by
      rw [coe_unitaryTorusHom_mul_apply, coe_unitaryTorusHom_mul_apply, hzm, one_mul, hz]
      ring
    simp_rw [hpt, integral_neg] at hinv
    rw [neg_eq_iff_add_eq_zero, ← two_mul] at hinv
    exact (mul_eq_zero.mp hinv).resolve_left two_ne_zero

/-- **Degree-2 squared modulus**: for `1 ≤ d` and any `m, j : Fin d`,
`∫ P, ‖P.1 m j‖ ^ 2 ∂haarProbMeasure d = (d : ℝ)⁻¹`. -/
theorem integral_norm_sq_entry {d : ℕ} (hd : 1 ≤ d) (m j : Fin d) :
    ∫ P, ‖P.1 m j‖ ^ 2 ∂haarProbMeasure d = (d : ℝ)⁻¹ := by
  have : NeZero d := ⟨by omega⟩
  have hperm : ∀ m' j' : Fin d,
      ∫ P, ‖P.1 m' j'‖ ^ 2 ∂haarProbMeasure d = ∫ P, ‖P.1 m j‖ ^ 2 ∂haarProbMeasure d := by
    intro m' j'
    have hL := integral_mul_left_permutationUnitary (Equiv.swap m m')
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ ‖P.1 m' j'‖ ^ 2)
    have hLpt : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ‖((Matrix.permutationUnitary (Equiv.swap m m') * P : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m' j'‖ ^ 2 = ‖P.1 m j'‖ ^ 2 := fun P ↦ by
      rw [coe_permutationUnitary_mul_apply, Equiv.swap_inv, Equiv.swap_apply_right]
    simp_rw [hLpt] at hL
    have hR := integral_mul_right_permutationUnitary (Equiv.swap j j')
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ ‖P.1 m j'‖ ^ 2)
    have hRpt : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ‖((P * Matrix.permutationUnitary (Equiv.swap j j') : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m j'‖ ^ 2 = ‖P.1 m j‖ ^ 2 := fun P ↦ by
      rw [coe_mul_permutationUnitary_apply, Equiv.swap_apply_right]
    simp_rw [hRpt] at hR
    exact hL.symm.trans hR.symm
  have hint : ∀ m' j' : Fin d, Integrable
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ ‖P.1 m' j'‖ ^ 2) (haarProbMeasure d) :=
    fun m' j' ↦ integrable_unitary_continuous
      ((continuous_subtype_val.matrix_elem m' j').norm.pow 2)
  have hsum : (d : ℝ) * ∫ P, ‖P.1 m j‖ ^ 2 ∂haarProbMeasure d = 1 := by
    calc (d : ℝ) * ∫ P, ‖P.1 m j‖ ^ 2 ∂haarProbMeasure d
        = ∑ m' : Fin d, ∫ P, ‖P.1 m' j‖ ^ 2 ∂haarProbMeasure d := by
          simp_rw [hperm _ j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ∫ P, (∑ m' : Fin d, ‖P.1 m' j‖ ^ 2) ∂haarProbMeasure d :=
          (MeasureTheory.integral_finsetSum Finset.univ fun m' _ ↦ hint m' j).symm
      _ = ∫ _ : Matrix.unitaryGroup (Fin d) ℂ, (1 : ℝ) ∂haarProbMeasure d := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
          exact sum_norm_sq_col P j
      _ = 1 := by simp
  exact eq_inv_of_mul_eq_one_right (by linarith)

private def hadamardTwo : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      ring_nf <;>
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)] <;> norm_num⟩

private lemma integral_norm_fourth_and_offdiag {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d) {j k : Fin d} (hjk : j ≠ k) :
    ∫ P, ‖P.1 m j‖ ^ 4 ∂haarProbMeasure d = 2 / ((d : ℝ) * (d + 1)) ∧
      ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d = ((d : ℝ) * (d + 1))⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  have heq4 : ∀ b : Fin d, ∫ P, ‖P.1 m b‖ ^ 4 ∂haarProbMeasure d =
      ∫ P, ‖P.1 m j‖ ^ 4 ∂haarProbMeasure d := fun b ↦ by
    have hR := integral_mul_right_permutationUnitary (Equiv.swap j b)
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ ‖P.1 m b‖ ^ 4)
    have hpt : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ‖((P * Matrix.permutationUnitary (Equiv.swap j b) : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m b‖ ^ 4 = ‖P.1 m j‖ ^ 4 := fun P ↦ by
      rw [coe_mul_permutationUnitary_apply, Equiv.swap_apply_right]
    simp_rw [hpt] at hR; exact hR.symm
  have heq22 : ∀ b : Fin d, b ≠ j →
      ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m b‖ ^ 2 ∂haarProbMeasure d =
        ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d := fun b hbj ↦ by
    let σ : Equiv.Perm (Fin d) := Equiv.swap k b
    have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne hjk hbj.symm
    have hR := integral_mul_right_permutationUnitary σ
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ ‖P.1 m j‖ ^ 2 * ‖P.1 m b‖ ^ 2)
    have hpt : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ‖((P * Matrix.permutationUnitary σ : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m j‖ ^ 2 *
          ‖((P * Matrix.permutationUnitary σ : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m b‖ ^ 2 =
          ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 := fun P ↦ by
      rw [coe_mul_permutationUnitary_apply, coe_mul_permutationUnitary_apply, hσj,
        Equiv.swap_apply_right]
    simp_rw [hpt] at hR; exact hR.symm
  have hrow_sum : ∫ P, ‖P.1 m j‖ ^ 4 ∂haarProbMeasure d +
      ((d : ℝ) - 1) * ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d = (d : ℝ)⁻¹ := by
    have hrow : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ∑ b : Fin d, ‖P.1 m j‖ ^ 2 * ‖P.1 m b‖ ^ 2 = ‖P.1 m j‖ ^ 2 := fun P ↦ by
      rw [← Finset.mul_sum, sum_norm_sq_row P m, mul_one]
    have hint_sum := MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦
      integrable_unitary_continuous (((continuous_subtype_val.matrix_elem m j).norm.pow 2).mul
        ((continuous_subtype_val.matrix_elem m b).norm.pow 2))
    dsimp only [Pi.mul_apply, Pi.pow_apply] at hint_sum
    rw [integral_congr_ae (Filter.Eventually.of_forall hrow),
      integral_norm_sq_entry hd1 m j] at hint_sum
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      Finset.sum_congr rfl fun b hb ↦ heq22 b (Finset.ne_of_mem_erase hb)] at hint_sum
    have hsq : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ‖P.1 m j‖ ^ 2 * ‖P.1 m j‖ ^ 2 = ‖P.1 m j‖ ^ 4 := fun P ↦ by ring
    simp_rw [hsq] at hint_sum
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one] at hint_sum
    exact hint_sum.symm
  have hre_im : ∫ P, (P.1 m j * star (P.1 m k)).re ^ 2 ∂haarProbMeasure d =
      ∫ P, (P.1 m j * star (P.1 m k)).im ^ 2 ∂haarProbMeasure d := by
    let iCircle : Circle := Circle.exp (Real.pi / 2)
    have hiCircle : (iCircle : ℂ) = Complex.I := by
      change (Circle.exp (Real.pi / 2) : ℂ) = Complex.I
      rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    let z : Fin d → Circle := Function.update (1 : Fin d → Circle) k iCircle
    have hzk : (z k : ℂ) = Complex.I := by dsimp [z]; rw [Function.update_self, hiCircle]
    have hzj : (z j : ℂ) = 1 := by dsimp [z]; rw [Function.update_of_ne hjk]; rfl
    rw [← integral_mul_right_unitaryTorusHom z
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ (P.1 m j * star (P.1 m k)).re ^ 2)]
    congr 1; funext P
    have hzmul : ∀ a b : ℂ, (a * -Complex.I * b).re = (a * b).im := fun a b ↦ by
      simp [Complex.mul_re, Complex.mul_im]
    rw [coe_mul_unitaryTorusHom_apply, coe_mul_unitaryTorusHom_apply, hzj, mul_one, hzk,
      star_mul, Complex.star_def, Complex.conj_I, ← mul_assoc, hzmul]
  have hcross_re : ∫ P, (P.1 m j * star (P.1 m k)).re ^ 2 ∂haarProbMeasure d =
      (2⁻¹ : ℝ) * ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d := by
    have hnorm : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        (P.1 m j * star (P.1 m k)).re ^ 2 + (P.1 m j * star (P.1 m k)).im ^ 2 =
          ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 := fun P ↦ by
      rw [← Complex.normSq_add_mul_I, Complex.normSq_eq_norm_sq, Complex.re_add_im,
        norm_mul, mul_pow, norm_star]
    have h1 : Integrable (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦
        (P.1 m j * star (P.1 m k)).re ^ 2) (haarProbMeasure d) :=
      integrable_unitary_continuous ((Complex.continuous_re.comp
        ((continuous_subtype_val.matrix_elem m j).mul
          (continuous_star.comp (continuous_subtype_val.matrix_elem m k)))).pow 2)
    have h2 : Integrable (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦
        (P.1 m j * star (P.1 m k)).im ^ 2) (haarProbMeasure d) :=
      integrable_unitary_continuous ((Complex.continuous_im.comp
        ((continuous_subtype_val.matrix_elem m j).mul
          (continuous_star.comp (continuous_subtype_val.matrix_elem m k)))).pow 2)
    have hadd := integral_add h1 h2
    simp_rw [hnorm] at hadd; rw [hre_im] at hadd; linarith
  have hquad_cancel' : ∫ P, (‖P.1 m j‖ ^ 2 + ‖P.1 m k‖ ^ 2) *
      (P.1 m j * star (P.1 m k)).re ∂haarProbMeasure d = 0 := by
    let z : Fin d → Circle := Function.update (1 : Fin d → Circle) k (-1)
    have hzk : (z k : ℂ) = -1 := by dsimp [z]; rw [Function.update_self]; simp
    have hzj : (z j : ℂ) = 1 := by dsimp [z]; rw [Function.update_of_ne hjk]; rfl
    have hinv' := integral_mul_right_unitaryTorusHom z
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦
        (‖P.1 m j‖ ^ 2 + ‖P.1 m k‖ ^ 2) * (P.1 m j * star (P.1 m k)).re)
    have hpt : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        (‖((P * unitaryTorusHom (Fin d) z : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m j‖ ^ 2 +
          ‖((P * unitaryTorusHom (Fin d) z : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m k‖ ^ 2) *
          (((P * unitaryTorusHom (Fin d) z : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m j *
            star (((P * unitaryTorusHom (Fin d) z : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m k)).re =
          -((‖P.1 m j‖ ^ 2 + ‖P.1 m k‖ ^ 2) * (P.1 m j * star (P.1 m k)).re) := fun P ↦ by
      rw [coe_mul_unitaryTorusHom_apply, coe_mul_unitaryTorusHom_apply, hzj, mul_one, hzk,
        mul_neg_one, norm_neg, star_neg, mul_neg, Complex.neg_re, mul_neg]
    simp_rw [hpt, integral_neg] at hinv'
    linarith
  have hhad : ∫ P, ‖P.1 m j‖ ^ 4 ∂haarProbMeasure d =
      2 * ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d := by
    have hinv := integral_mul_right_embedTwoByTwo j k hjk hadamardTwo
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦ ‖P.1 m j‖ ^ 4)
    let f1 : Matrix.unitaryGroup (Fin d) ℂ → ℝ := fun P ↦ ‖P.1 m j‖ ^ 4
    let f2 : Matrix.unitaryGroup (Fin d) ℂ → ℝ := fun P ↦ ‖P.1 m k‖ ^ 4
    let f3 : Matrix.unitaryGroup (Fin d) ℂ → ℝ := fun P ↦ 2 * (‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2)
    let f4 : Matrix.unitaryGroup (Fin d) ℂ → ℝ := fun P ↦ 4 * (P.1 m j * star (P.1 m k)).re ^ 2
    let f5 : Matrix.unitaryGroup (Fin d) ℂ → ℝ := fun P ↦
      4 * ((‖P.1 m j‖ ^ 2 + ‖P.1 m k‖ ^ 2) * (P.1 m j * star (P.1 m k)).re)
    have hf1 : Integrable f1 (haarProbMeasure d) := integrable_unitary_continuous
      ((continuous_subtype_val.matrix_elem m j).norm.pow 4)
    have hf2 : Integrable f2 (haarProbMeasure d) := integrable_unitary_continuous
      ((continuous_subtype_val.matrix_elem m k).norm.pow 4)
    have hf3 : Integrable f3 (haarProbMeasure d) := integrable_unitary_continuous
      (continuous_const.mul (((continuous_subtype_val.matrix_elem m j).norm.pow 2).mul
        ((continuous_subtype_val.matrix_elem m k).norm.pow 2)))
    have hf4 : Integrable f4 (haarProbMeasure d) := integrable_unitary_continuous
      (continuous_const.mul ((Complex.continuous_re.comp
        ((continuous_subtype_val.matrix_elem m j).mul
          (continuous_star.comp (continuous_subtype_val.matrix_elem m k)))).pow 2))
    have hf5 : Integrable f5 (haarProbMeasure d) := integrable_unitary_continuous
      (continuous_const.mul ((((continuous_subtype_val.matrix_elem m j).norm.pow 2).add
        ((continuous_subtype_val.matrix_elem m k).norm.pow 2)).mul (Complex.continuous_re.comp
        ((continuous_subtype_val.matrix_elem m j).mul
          (continuous_star.comp (continuous_subtype_val.matrix_elem m k))))))
    have hpoint : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ‖((P * embedTwoByTwo j k hjk hadamardTwo : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) m j‖ ^ 4 =
          4⁻¹ * (f1 P + f2 P + f3 P + f4 P + f5 P) := fun P ↦ by
      rw [coe_mul_embedTwoByTwo_apply_left]
      have hw0 : hadamardTwo.1 0 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [hadamardTwo]
      have hw1 : hadamardTwo.1 1 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [hadamardTwo]
      rw [hw0, hw1, ← add_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow]
      have hs4 : ((Real.sqrt 2)⁻¹) ^ 4 = (4⁻¹ : ℝ) := by
        rw [inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hs4, mul_comm]; congr 1
      have hnorm_add : ‖P.1 m j + P.1 m k‖ ^ 2 =
          ‖P.1 m j‖ ^ 2 + ‖P.1 m k‖ ^ 2 + 2 * (P.1 m j * star (P.1 m k)).re := by
        rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, Complex.star_def]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hnorm_add]
      dsimp [f1, f2, f3, f4, f5]; ring
    simp_rw [hpoint, integral_const_mul] at hinv
    have hsplit : ∫ P, f1 P + f2 P + f3 P + f4 P + f5 P ∂haarProbMeasure d =
        ∫ P, f1 P ∂haarProbMeasure d + ∫ P, f2 P ∂haarProbMeasure d +
          ∫ P, f3 P ∂haarProbMeasure d + ∫ P, f4 P ∂haarProbMeasure d +
          ∫ P, f5 P ∂haarProbMeasure d := by
      have hf12 : Integrable (fun P ↦ f1 P + f2 P) (haarProbMeasure d) := hf1.add hf2
      have hf123 : Integrable (fun P ↦ f1 P + f2 P + f3 P) (haarProbMeasure d) := hf12.add hf3
      have hf1234 : Integrable (fun P ↦ f1 P + f2 P + f3 P + f4 P) (haarProbMeasure d) :=
        hf123.add hf4
      rw [integral_add hf1234 hf5, integral_add hf123 hf4, integral_add hf12 hf3,
        integral_add hf1 hf2]
    rw [hsplit] at hinv
    have if2 : ∫ P, f2 P ∂haarProbMeasure d = ∫ P, f1 P ∂haarProbMeasure d := heq4 k
    have if3 : ∫ P, f3 P ∂haarProbMeasure d =
        2 * ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d := integral_const_mul _ _
    have if4 : ∫ P, f4 P ∂haarProbMeasure d =
        2 * ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d := by
      dsimp only [f4]; rw [integral_const_mul]
      have hcr : ∫ P, (P.1 m j * star (P.1 m k)).re ^ 2 ∂haarProbMeasure d =
          (2⁻¹ : ℝ) * ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d := hcross_re
      rw [hcr]; ring
    have if5 : ∫ P, f5 P ∂haarProbMeasure d = 0 := by
      dsimp only [f5]; rw [integral_const_mul]
      have hqc : ∫ P, (‖P.1 m j‖ ^ 2 + ‖P.1 m k‖ ^ 2) *
          (P.1 m j * star (P.1 m k)).re ∂haarProbMeasure d = 0 := hquad_cancel'
      rw [hqc, mul_zero]
    rw [if2, if3, if4, if5] at hinv; linarith
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hE22 : ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d =
      ((d : ℝ) * (d + 1))⁻¹ := by
    have hmul : ((d : ℝ) + 1) * ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d =
        (d : ℝ)⁻¹ := by linarith
    calc ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d
        = ((d : ℝ) + 1)⁻¹ * (d : ℝ)⁻¹ := by
          rw [← hmul, inv_mul_cancel_left₀ hd1_ne]
      _ = ((d : ℝ) * (d + 1))⁻¹ := by field_simp [hd0, hd1_ne]
  refine ⟨?_, hE22⟩
  rw [hhad, hE22, div_eq_mul_inv, mul_comm]

/-- **Degree-4 diagonal moment**: for `1 ≤ d` and any `m, j : Fin d`,
`∫ P, ‖P.1 m j‖ ^ 4 ∂haarProbMeasure d = 2 / ((d : ℝ) * (d + 1))`. -/
theorem integral_norm_fourth_entry {d : ℕ} (hd : 1 ≤ d) (m j : Fin d) :
    ∫ P, ‖P.1 m j‖ ^ 4 ∂haarProbMeasure d = 2 / ((d : ℝ) * (d + 1)) := by
  by_cases hd1 : d = 1
  · subst hd1
    have h1 : ∀ P : Matrix.unitaryGroup (Fin 1) ℂ, ‖P.1 m j‖ ^ 4 = 1 := fun P ↦ by
      have hcol := sum_norm_sq_col P 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hcol
      fin_cases m; fin_cases j
      change ‖P.1 0 0‖ ^ 4 = 1
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hcol, one_pow]
    simp only [h1, integral_const, smul_eq_mul, mul_one]
    simp; norm_num
  · have hd2 : 2 ≤ d := by omega
    let k : Fin d := if j = ⟨0, hd⟩ then ⟨1, hd2⟩ else ⟨0, hd⟩
    have hjk : j ≠ k := by
      dsimp [k]; split_ifs with h0
      · subst h0; simp [Fin.ext_iff]
      · exact h0
    exact (integral_norm_fourth_and_offdiag hd2 m hjk).1

/-- **Degree-4 distinct-column squared-modulus covariance**: for `1 ≤ d` and `j ≠ k`,
`∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d = ((d : ℝ) * (d + 1))⁻¹`. -/
theorem integral_norm_sq_entry_mul_norm_sq_entry_of_ne {d : ℕ} (_ : 1 ≤ d)
    {m j k : Fin d} (hjk : j ≠ k) :
    ∫ P, ‖P.1 m j‖ ^ 2 * ‖P.1 m k‖ ^ 2 ∂haarProbMeasure d = ((d : ℝ) * (d + 1))⁻¹ := by
  have hlt : 1 < d := by simpa using Fintype.one_lt_card_iff.mpr ⟨j, k, hjk⟩
  exact (integral_norm_fourth_and_offdiag (Nat.succ_le_of_lt hlt) m hjk).2

/-- **Degree-4 Weingarten cross-term**: for `2 ≤ d`, `m ≠ n`, and `j ≠ k`,
`∫ P, P.1 m k * P.1 n j * star (P.1 m j) * star (P.1 n k) ∂haarProbMeasure d =
  -(((d : ℂ) * ((d : ℂ) ^ 2 - 1))⁻¹)`. -/
theorem integral_cross_entry_mul_conj_eq {d : ℕ} (hd : 2 ≤ d)
    {m n j k : Fin d} (hmn : m ≠ n) (hjk : j ≠ k) :
    ∫ P, P.1 m k * P.1 n j * star (P.1 m j) * star (P.1 n k) ∂haarProbMeasure d =
      -(((d : ℂ) * ((d : ℂ) ^ 2 - 1))⁻¹) := by
  have hrow_orth : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
      ∑ b : Fin d, P.1 m j * P.1 n b * star (P.1 m b) * star (P.1 n j) = 0 := fun P ↦ by
    have hmul' : P.1 * P.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp P.2
    have hmul : (P.1 * P.1ᴴ) n m = 0 := by
      rw [hmul', Matrix.one_apply_ne hmn.symm]
    rw [Matrix.mul_apply] at hmul
    calc ∑ b : Fin d, P.1 m j * P.1 n b * star (P.1 m b) * star (P.1 n j)
        = P.1 m j * star (P.1 n j) * ∑ b : Fin d, P.1 n b * (P.1ᴴ) b m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Matrix.conjTranspose_apply]; ring
      _ = 0 := by rw [hmul, mul_zero]
  have hint_b : ∀ b : Fin d, Integrable
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦
        P.1 m j * P.1 n b * star (P.1 m b) * star (P.1 n j)) (haarProbMeasure d) := fun b ↦
    integrable_unitary_continuous <|
      (((continuous_subtype_val.matrix_elem m j).mul
        (continuous_subtype_val.matrix_elem n b)).mul
        (continuous_star.comp (continuous_subtype_val.matrix_elem m b))).mul
        (continuous_star.comp (continuous_subtype_val.matrix_elem n j))
  have hint_sum := MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦ hint_b b
  simp_rw [hrow_orth, integral_zero] at hint_sum
  have heq_b : ∀ b : Fin d, b ≠ j →
      ∫ P, P.1 m j * P.1 n b * star (P.1 m b) * star (P.1 n j) ∂haarProbMeasure d =
        ∫ P, P.1 m k * P.1 n j * star (P.1 m j) * star (P.1 n k) ∂haarProbMeasure d :=
      fun b hbj ↦ by
    let σ1 : Equiv.Perm (Fin d) := Equiv.swap k b
    have hσ1j : σ1 j = j := Equiv.swap_apply_of_ne_of_ne hjk hbj.symm
    have h1 := integral_mul_right_permutationUnitary σ1
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦
        P.1 m j * P.1 n b * star (P.1 m b) * star (P.1 n j))
    have h1pt : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ((P * Matrix.permutationUnitary σ1 : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m j *
          ((P * Matrix.permutationUnitary σ1 : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) n b *
          star (((P * Matrix.permutationUnitary σ1 : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m b) *
          star (((P * Matrix.permutationUnitary σ1 : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) n j) =
          P.1 m j * P.1 n k * star (P.1 m k) * star (P.1 n j) := fun P ↦ by
      rw [coe_mul_permutationUnitary_apply, coe_mul_permutationUnitary_apply,
        coe_mul_permutationUnitary_apply, coe_mul_permutationUnitary_apply,
        hσ1j, Equiv.swap_apply_right]
    simp_rw [h1pt] at h1
    have h2 := integral_mul_right_permutationUnitary (Equiv.swap j k)
      (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦
        P.1 m j * P.1 n k * star (P.1 m k) * star (P.1 n j))
    have h2pt : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ((P * Matrix.permutationUnitary (Equiv.swap j k) : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m j *
          ((P * Matrix.permutationUnitary (Equiv.swap j k) : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) n k *
          star (((P * Matrix.permutationUnitary (Equiv.swap j k) : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) m k) *
          star (((P * Matrix.permutationUnitary (Equiv.swap j k) : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) n j) =
          P.1 m k * P.1 n j * star (P.1 m j) * star (P.1 n k) := fun P ↦ by
      rw [coe_mul_permutationUnitary_apply, coe_mul_permutationUnitary_apply,
        coe_mul_permutationUnitary_apply, coe_mul_permutationUnitary_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp_rw [h2pt] at h2
    exact h1.symm.trans h2.symm
  have hj_term : ∫ P, P.1 m j * P.1 n j * star (P.1 m j) * star (P.1 n j) ∂haarProbMeasure d =
      (((d : ℝ) * (d + 1))⁻¹ : ℂ) := by
    have hpoint : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        P.1 m j * P.1 n j * star (P.1 m j) * star (P.1 n j) =
          ((‖P.1 m j‖ ^ 2 * ‖P.1 n j‖ ^ 2 : ℝ) : ℂ) := fun P ↦ by
      have hsq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      calc P.1 m j * P.1 n j * star (P.1 m j) * star (P.1 n j)
          = (P.1 m j * star (P.1 m j)) * (P.1 n j * star (P.1 n j)) := by ring
        _ = ((‖P.1 m j‖ ^ 2 : ℝ) : ℂ) * ((‖P.1 n j‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hsq]
        _ = ((‖P.1 m j‖ ^ 2 * ‖P.1 n j‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    simp_rw [hpoint, integral_complex_ofReal]
    rw [← integral_conjTranspose_haarProbMeasure (fun P : Matrix.unitaryGroup (Fin d) ℂ ↦
        ‖P.1 m j‖ ^ 2 * ‖P.1 n j‖ ^ 2)]
    have hct : ∀ P : Matrix.unitaryGroup (Fin d) ℂ,
        ‖(star P : Matrix.unitaryGroup (Fin d) ℂ).1 m j‖ ^ 2 *
          ‖(star P : Matrix.unitaryGroup (Fin d) ℂ).1 n j‖ ^ 2 =
          ‖P.1 j m‖ ^ 2 * ‖P.1 j n‖ ^ 2 := fun P ↦ by
      change ‖P.1ᴴ m j‖ ^ 2 * ‖P.1ᴴ n j‖ ^ 2 = ‖P.1 j m‖ ^ 2 * ‖P.1 j n‖ ^ 2
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, norm_star, norm_star]
    simp_rw [hct]
    have hr := integral_norm_sq_entry_mul_norm_sq_entry_of_ne (d := d) (by omega) (m := j) hmn
    rw [hr]; push_cast; rfl
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    Finset.sum_congr rfl fun b hb ↦ heq_b b (Finset.ne_of_mem_erase hb),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, nsmul_eq_mul,
    hj_term] at hint_sum
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < d + 1 := by positivity
    exact_mod_cast this.ne'
  have hdm1_ne : (d : ℂ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact_mod_cast this.ne'
  have hd2m1_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (d : ℂ) ^ 2 - 1 = ((d : ℂ) - 1) * ((d : ℂ) + 1) by ring]
    exact mul_ne_zero hdm1_ne hd1_ne
  have hcast : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hint_sum
  have hI : ((d : ℂ) - 1) *
      ∫ P, P.1 m k * P.1 n j * star (P.1 m j) * star (P.1 n k) ∂haarProbMeasure d =
      -(((d : ℂ) * ((d : ℂ) + 1))⁻¹) := by
    push_cast at hint_sum
    exact eq_neg_of_add_eq_zero_right hint_sum.symm
  calc ∫ P, P.1 m k * P.1 n j * star (P.1 m j) * star (P.1 n k) ∂haarProbMeasure d
      = ((d : ℂ) - 1)⁻¹ * (((d : ℂ) - 1) *
          ∫ P, P.1 m k * P.1 n j * star (P.1 m j) * star (P.1 n k) ∂haarProbMeasure d) := by
        rw [inv_mul_cancel_left₀ hdm1_ne]
    _ = ((d : ℂ) - 1)⁻¹ * -(((d : ℂ) * ((d : ℂ) + 1))⁻¹) := by rw [hI]
    _ = -(((d : ℂ) * ((d : ℂ) ^ 2 - 1))⁻¹) := by
        field_simp [hd_ne, hd1_ne, hdm1_ne, hd2m1_ne]; ring

end HaarMoments

end Matrix.UnitaryGroup
