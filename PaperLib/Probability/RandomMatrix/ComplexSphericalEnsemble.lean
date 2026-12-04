/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicSingularity
public import PaperLib.Probability.Distributions.ComplexCauchy
public import PaperLib.Probability.PointProcess.Determinantal.Basic
public import PaperLib.Probability.RandomMatrix.CharacteristicPolynomial
public import PaperLib.Probability.RandomMatrix.GirkoEnsemble

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Complex Spherical Random Matrix Ensemble, Bergman Kernel, and Berezin Transform

Develops the canonical complex spherical random matrix ensemble $M_n = A B^{-1}$ formed from
independent $n \times n$ standard complex Ginibre matrices $A, B$, almost-sure invertibility of
complex random matrices with independent atomless entries (covering both complex Ginibre and Girko
ensembles), the weighted orthonormal polynomial basis $P_{n,k}$ of degree $< n$ in
$L^2(\mathrm{complexCauchyMeasure})$, the reproducing spherical Bergman kernel $K_n$, its exact
chordal-distance modulus identity and exponential off-diagonal decay, and the spherical Berezin
transform $\mathcal{B}_n$.

## Main declarations

* `ProbabilityTheory.ae_det_ne_zero_of_pi_nullSingleton`,
  `ProbabilityTheory.ae_det_ne_zero_stdComplexGaussianMatrix`,
  `ProbabilityTheory.IsGirkoEnsemble.ae_det_ne_zero`,
  `ProbabilityTheory.IsGirkoEnsemble.ae_det_sub_smul_ne_zero`: almost-sure invertibility.
* `ProbabilityTheory.complexSphericalPairMeasure`, `ProbabilityTheory.complexSphericalRatio`,
  `ProbabilityTheory.complexSphericalMatrixLaw`, `ProbabilityTheory.IsComplexSphericalPair`:
  canonical ratio model $M_n = A B^{-1}$ and its symmetries (`map_inv_complexSphericalMatrixLaw`,
  `map_apply_zero_complexSphericalMatrixLaw_one`).
* `Complex.sphericalWeightedMonomial`, `Complex.sphericalBergmanKernel`,
  `Complex.sphereBergmanKernelSq`, `Complex.sphericalBerezinTransform`: orthonormal polynomial
  basis, Bergman kernel $K_n$, squared kernel on `OnePoint ℂ`, and Berezin transform.
* `Complex.sum_sphericalWeightedMonomial_mul_conj`, `Complex.norm_sphericalBergmanKernel_sq_eq`,
  `Complex.norm_sphericalBergmanKernel_eq`, `Complex.norm_sphericalBergmanKernel_le_exp`,
  `Complex.integral_sphericalWeightedMonomial_mul_conj`,
  `Complex.isReproducingKernel_sphericalBergmanKernel`,
  `Complex.sphericalBerezinTransform_const_one`: algebraic and $L^2(\mu_{\mathrm{C}})$
  properties, Berezin Markov normalization, and concrete witness.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal OnePoint Topology

/-! ### Almost-sure invertibility for independent atomless entry laws -/

namespace ProbabilityTheory

private lemma nullSingletonClass_withDensity {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [NullSingletonClass ν] (f : α → ℝ≥0∞) :
    NullSingletonClass (ν.withDensity f) :=
  ⟨fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure]⟩

private lemma nullSingletonClass_map_sub (μ : Measure ℂ) [NullSingletonClass μ] (c : ℂ) :
    NullSingletonClass (μ.map (fun w : ℂ ↦ w - c)) :=
  ⟨fun x ↦ by
    have hm : Measurable (fun w : ℂ ↦ w - c) := measurable_id.sub_const c
    rw [Measure.map_apply hm (measurableSet_singleton x),
      show (fun w : ℂ ↦ w - c) ⁻¹' {x} = {x + c} from by ext w; simp [sub_eq_iff_eq_add],
      measure_singleton]⟩

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- For any product measure on `m × m → ℂ` whose entry marginals are `SigmaFinite` and atomless,
the determinant of `Matrix.of fun i j ↦ x (i, j)` is almost surely nonzero. -/
theorem ae_det_ne_zero_of_pi_nullSingleton {m : Type*} [Fintype m] [DecidableEq m]
    (μ : m × m → Measure ℂ) [∀ p, SigmaFinite (μ p)] [∀ p, NullSingletonClass (μ p)] :
    ∀ᵐ x : m × m → ℂ ∂Measure.pi μ, (Matrix.of fun i j ↦ x (i, j)).det ≠ 0 := by
  rw [ae_iff]
  simp_rw [not_not, ← Matrix.eval_det_mvPolynomialX (R := ℂ) (m := m)]
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero μ
    (Matrix.mvPolynomialX m m ℂ).det (Matrix.det_mvPolynomialX_ne_zero m ℂ)

private lemma ae_det_sub_const_ne_zero_of_pi {n : ℕ} (μ : Measure ℂ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (M₀ : Matrix (Fin n) (Fin n) ℂ) :
    ∀ᵐ x : Fin n × Fin n → ℂ ∂Measure.pi (fun _ : Fin n × Fin n ↦ μ),
      ((Matrix.of fun i j ↦ x (i, j)) - M₀).det ≠ 0 := by
  let shift : (Fin n × Fin n → ℂ) → (Fin n × Fin n → ℂ) := fun x ij ↦ x ij - M₀ ij.1 ij.2
  have hshift_meas : Measurable shift :=
    Measurable.of_eval fun ij ↦ (measurable_pi_apply ij).sub_const _
  have hmap : (Measure.pi fun _ : Fin n × Fin n ↦ μ).map shift =
      Measure.pi fun ij : Fin n × Fin n ↦ μ.map (fun w : ℂ ↦ w - M₀ ij.1 ij.2) := by
    dsimp only [shift]
    exact Measure.pi_map_pi (μ := fun _ : Fin n × Fin n ↦ μ)
      (f := fun ij (w : ℂ) ↦ w - M₀ ij.1 ij.2)
      (fun ij ↦ (measurable_id.sub_const (M₀ ij.1 ij.2)).aemeasurable)
  have : ∀ ij : Fin n × Fin n, IsProbabilityMeasure (μ.map (fun w : ℂ ↦ w - M₀ ij.1 ij.2)) :=
    fun ij ↦ isProbabilityMeasure_map_of_measurable (measurable_id.sub_const _)
  have : ∀ ij : Fin n × Fin n, NullSingletonClass (μ.map (fun w : ℂ ↦ w - M₀ ij.1 ij.2)) :=
    fun ij ↦ nullSingletonClass_map_sub μ (M₀ ij.1 ij.2)
  have hae := ae_det_ne_zero_of_pi_nullSingleton
    (fun ij : Fin n × Fin n ↦ μ.map (fun w : ℂ ↦ w - M₀ ij.1 ij.2))
  rw [← hmap] at hae
  have hset : MeasurableSet {y : Fin n × Fin n → ℂ | (Matrix.of fun i j ↦ y (i, j)).det = 0} :=
    measurableSet_eq_fun (Continuous.matrix_det (continuous_matrix fun i j ↦
      continuous_apply (i, j))).measurable measurable_const
  have hz : (Measure.pi fun _ : Fin n × Fin n ↦ μ)
      {x : Fin n × Fin n → ℂ | ((Matrix.of fun i j ↦ x (i, j)) - M₀).det = 0} = 0 := by
    have heq : {x : Fin n × Fin n → ℂ | ((Matrix.of fun i j ↦ x (i, j)) - M₀).det = 0} =
        shift ⁻¹' {y : Fin n × Fin n → ℂ | (Matrix.of fun i j ↦ y (i, j)).det = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage]
      have hm : (Matrix.of fun i j ↦ shift x (i, j)) = (Matrix.of fun i j ↦ x (i, j)) - M₀ := by
        ext i j; simp [shift]
      rw [hm]
    rw [heq, ← Measure.map_apply hshift_meas hset]
    simpa only [not_not] using ae_iff.mp hae
  exact ae_iff.mpr (by simpa only [not_not] using hz)

/-- Under `ProbabilityTheory.stdComplexGaussianMatrix n n`, matrices are almost surely
nonsingular (`det ≠ 0`). -/
theorem ae_det_ne_zero_stdComplexGaussianMatrix (n : ℕ) :
    ∀ᵐ A : Matrix (Fin n) (Fin n) ℂ ∂stdComplexGaussianMatrix n n, A.det ≠ 0 := by
  have : NullSingletonClass standardComplexGaussian := by
    obtain ⟨_, φ, _, _, _, hμ⟩ :=
      (hasBoundedComplexDensity_iff _ _).mp hasBoundedComplexDensity_standardComplexGaussian
    rw [hμ]
    exact nullSingletonClass_withDensity volume (fun z ↦ ENNReal.ofReal (φ z))
  let uncurry : Matrix (Fin n) (Fin n) ℂ → (Fin n × Fin n → ℂ) := fun X ij ↦ X ij.1 ij.2
  have hunc_meas : Measurable uncurry := Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  have hae := ae_det_ne_zero_of_pi_nullSingleton (m := Fin n) (fun _ ↦ standardComplexGaussian)
  rw [← map_uncurry_stdComplexGaussianMatrix n] at hae
  have hset : MeasurableSet {x : Fin n × Fin n → ℂ | (Matrix.of fun i j ↦ x (i, j)).det = 0} :=
    measurableSet_eq_fun (Continuous.matrix_det (continuous_matrix fun i j ↦
      continuous_apply (i, j))).measurable measurable_const
  rw [ae_iff]
  have heq : {A : Matrix (Fin n) (Fin n) ℂ | ¬ A.det ≠ 0} =
      uncurry ⁻¹' {x : Fin n × Fin n → ℂ | (Matrix.of fun i j ↦ x (i, j)).det = 0} := by
    ext A
    simp only [mem_ofPred_eq, mem_preimage, not_not]
    have hm : (Matrix.of fun i j ↦ uncurry A (i, j)) = A := by ext i j; rfl
    rw [hm]
  rw [heq, ← Measure.map_apply hunc_meas hset]
  simpa only [not_not] using ae_iff.mp hae

/-- Under `ProbabilityTheory.stdComplexGaussianMatrix n n`, matrices are almost surely units. -/
theorem ae_isUnit_stdComplexGaussianMatrix (n : ℕ) :
    ∀ᵐ A : Matrix (Fin n) (Fin n) ℂ ∂stdComplexGaussianMatrix n n, IsUnit A :=
  (ae_det_ne_zero_stdComplexGaussianMatrix n).mono fun _ hA ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)

private lemma ae_det_sub_const_ne_zero_of_girko {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) (M₀ : Matrix (Fin n) (Fin n) ℂ) :
    ∀ᵐ ω ∂P, (A ω - M₀).det ≠ 0 := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  rw [isGirkoEnsemble_iff] at hA
  rcases hA with ⟨μ, hμ_prob, hind, hlaw, hdens, _, _⟩
  obtain ⟨_, φ, _, _, _, hφ⟩ := (hasBoundedComplexDensity_iff _ _).mp hdens
  have : NullSingletonClass μ := by
    rw [hφ]; exact nullSingletonClass_withDensity volume (fun z ↦ ENNReal.ofReal (φ z))
  have hpi : HasLaw (fun ω (ij : Fin n × Fin n) ↦ A ω ij.1 ij.2)
      (Measure.pi fun _ : Fin n × Fin n ↦ μ) P :=
    hind.hasLaw_pi hlaw
  have hae := ae_det_sub_const_ne_zero_of_pi μ M₀
  rw [← hpi.map_eq] at hae
  exact ae_of_ae_map hpi.aemeasurable hae

/-- Every Girko random matrix is almost surely nonsingular (`det ≠ 0`). -/
theorem IsGirkoEnsemble.ae_det_ne_zero {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) : ∀ᵐ ω ∂P, (A ω).det ≠ 0 := by
  simpa using ae_det_sub_const_ne_zero_of_girko hA 0

/-- Every Girko random matrix is almost surely invertible (`IsUnit`). -/
theorem IsGirkoEnsemble.ae_isUnit {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) : ∀ᵐ ω ∂P, IsUnit (A ω) :=
  hA.ae_det_ne_zero.mono fun _ h ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)

private lemma IsGirkoEnsemble.aemeasurable_matrix {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) : AEMeasurable A P := by
  let pack : (Fin n × Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun x ↦ Matrix.of fun i j ↦ x (i, j)
  have hpack_meas : Measurable pack :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  have hpi_ae : AEMeasurable (fun ω (ij : Fin n × Fin n) ↦ A ω ij.1 ij.2) P :=
    aemeasurable_pi_iff.mpr fun ij ↦ hA.aemeasurable_apply ij.1 ij.2
  exact hpack_meas.comp_aemeasurable hpi_ae

/-- For independent Girko matrix `A` and measurable random matrix `B`, `A - z • B` is almost
surely nonsingular for every fixed `z : ℂ`. -/
theorem IsGirkoEnsemble.ae_det_sub_smul_ne_zero {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) (hB : AEMeasurable B P) (hAB : IndepFun A B P)
    (z : ℂ) : ∀ᵐ ω ∂P, (A ω - z • B ω).det ≠ 0 := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hA_ae : AEMeasurable A P := hA.aemeasurable_matrix
  have hpair : HasLaw (fun ω ↦ (A ω, B ω)) ((P.map A).prod (P.map B)) P :=
    IndepFun.hasLaw_prod ⟨hA_ae, rfl⟩ ⟨hB, rfl⟩ hAB
  have hsub_meas :
      Measurable fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ↦ p.1 - z • p.2 :=
    Measurable.of_eval_matrix _ fun i j ↦
      (Matrix.measurable_apply.comp measurable_fst).sub
        ((Matrix.measurable_apply.comp measurable_snd).const_mul z)
  have hdet_meas : Measurable (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) :=
    (Continuous.matrix_det continuous_id).measurable
  have hset : MeasurableSet
      {p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ | (p.1 - z • p.2).det = 0} :=
    measurableSet_eq_fun (hdet_meas.comp hsub_meas) measurable_const
  have hzero : ((P.map A).prod (P.map B))
      {p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ |
        (p.1 - z • p.2).det = 0} = 0 := by
    rw [Measure.prod_apply_symm hset]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun b ↦ ?_)
    have hb := ae_det_sub_const_ne_zero_of_girko hA (z • b)
    have hmap : P.map A {a | (a - z • b).det = 0} = 0 := by
      have hset_a : MeasurableSet {a : Matrix (Fin n) (Fin n) ℂ | (a - z • b).det = 0} :=
        measurableSet_eq_fun (Continuous.matrix_det (continuous_id.sub continuous_const)).measurable
          measurable_const
      rw [Measure.map_apply_of_aemeasurable hA_ae hset_a]
      change P {a | (A a - z • b).det = 0} = 0
      simpa only [not_not] using ae_iff.mp hb
    simpa [Set.preimage] using hmap
  have hae_prod : ∀ᵐ p ∂((P.map A).prod (P.map B)), (p.1 - z • p.2).det ≠ 0 :=
    ae_iff.mpr (by simpa only [not_not] using hzero)
  rw [← hpair.map_eq] at hae_prod
  exact ae_of_ae_map hpair.aemeasurable hae_prod

/-- Any random matrix distributed as `ProbabilityTheory.stdComplexGaussianMatrix n n` is a
Girko ensemble with `D₀ = π⁻¹`, `c₀ = 1 / 2`, and `D k = k! + 2`. -/
theorem isGirkoEnsemble_of_hasLaw_stdComplexGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin n) (Fin n) ℂ} (hA : HasLaw A (stdComplexGaussianMatrix n n) P) :
    IsGirkoEnsemble n Real.pi⁻¹ (1 / 2) (fun k : ℕ ↦ (k.factorial : ℝ) + 2) P A := by
  let uncurry : Matrix (Fin n) (Fin n) ℂ → (Fin n × Fin n → ℂ) := fun X ij ↦ X ij.1 ij.2
  have hunc_meas : Measurable uncurry := Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  have hlaw_entry : ∀ ij : Fin n × Fin n,
      HasLaw (fun ω ↦ A ω ij.1 ij.2) standardComplexGaussian P := fun ij ↦ by
    refine ⟨(Matrix.measurable_apply.comp_aemeasurable hA.aemeasurable), ?_⟩
    change P.map ((fun X : Matrix (Fin n) (Fin n) ℂ ↦ X ij.1 ij.2) ∘ A) = _
    rw [← AEMeasurable.map_map_of_aemeasurable Matrix.measurable_apply.aemeasurable
      hA.aemeasurable, hA.map_eq]
    exact (hasLaw_apply_stdComplexGaussianMatrix n ij.1 ij.2).map_eq
  rw [isGirkoEnsemble_iff]
  refine ⟨standardComplexGaussian, inferInstance, ?_, hlaw_entry,
    hasBoundedComplexDensity_standardComplexGaussian,
    hasFourthMomentMatching_standardComplexGaussian n (by norm_num),
    hasUniformFiniteMoments_standardComplexGaussian⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun ij ↦ (hlaw_entry ij).aemeasurable)]
  have hmap_pi : P.map (fun ω ij ↦ A ω ij.1 ij.2) =
      Measure.pi fun _ : Fin n × Fin n ↦ standardComplexGaussian := by
    change P.map (uncurry ∘ A) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hunc_meas.aemeasurable hA.aemeasurable, hA.map_eq]
    exact map_uncurry_stdComplexGaussianMatrix n
  rw [hmap_pi]
  congr 1; funext ij
  exact (hlaw_entry ij).map_eq.symm

/-- For independent Girko matrices `A` and `B`, `z • 1 - A * B⁻¹` is almost surely nonsingular for
every fixed `z : ℂ`. -/
theorem IsGirkoEnsemble.ae_det_sub_ratio_ne_zero {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) (hB : IsGirkoEnsemble n D₀ c₀ D P B)
    (hAB : IndepFun A B P) (z : ℂ) :
    ∀ᵐ ω ∂P, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A ω * (B ω)⁻¹).det ≠ 0 := by
  have h1 := hA.ae_det_sub_smul_ne_zero hB.aemeasurable_matrix hAB z
  have h2 := hB.ae_det_ne_zero
  filter_upwards [h1, h2] with ω hsub hBdet
  have hBB : B ω * (B ω)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (B ω) (isUnit_iff_ne_zero.mpr hBdet)
  have heq : z • (1 : Matrix (Fin n) (Fin n) ℂ) - A ω * (B ω)⁻¹ =
      (-(A ω - z • B ω)) * (B ω)⁻¹ := by
    rw [neg_sub, sub_mul, Matrix.smul_mul, hBB]
  rw [heq, Matrix.det_mul, Matrix.det_neg, Matrix.det_nonsing_inv, Fintype.card_fin]
  have hinv_ne : Ring.inverse (B ω).det ≠ 0 := by
    rw [Ring.inverse_eq_inv]
    exact inv_ne_zero hBdet
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hsub) hinv_ne

/-! ### Complex spherical random matrix ensemble -/

private lemma measurable_matrix_inv (n : ℕ) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A⁻¹) := by
  have heq : (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A⁻¹) =
      fun A ↦ A.det⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact (Continuous.matrix_det continuous_id).measurable.inv.smul
    (Continuous.matrix_adjugate continuous_id).measurable

/-- Joint product law of two independent `n × n` standard complex Ginibre matrices `(A, B)`. -/
noncomputable def complexSphericalPairMeasure (n : ℕ) :
    Measure (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
  (stdComplexGaussianMatrix n n).prod (stdComplexGaussianMatrix n n)

/-- Definitional unfolding of `ProbabilityTheory.complexSphericalPairMeasure`. -/
theorem complexSphericalPairMeasure_def (n : ℕ) :
    complexSphericalPairMeasure n =
      (stdComplexGaussianMatrix n n).prod (stdComplexGaussianMatrix n n) := by
  rfl

/-- Evaluation of `ProbabilityTheory.complexSphericalPairMeasure`. -/
@[simp]
theorem complexSphericalPairMeasure_apply (n : ℕ)
    (s : Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ)) :
    complexSphericalPairMeasure n s =
      ((stdComplexGaussianMatrix n n).prod (stdComplexGaussianMatrix n n)) s := by
  rfl

instance isProbabilityMeasure_complexSphericalPairMeasure (n : ℕ) :
    IsProbabilityMeasure (complexSphericalPairMeasure n) := by
  rw [complexSphericalPairMeasure_def]; infer_instance

/-- Matrix ratio map `(A, B) ↦ A * B⁻¹` defining the complex spherical ensemble. -/
noncomputable def complexSphericalRatio {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  p.1 * p.2⁻¹

/-- Definitional unfolding of `ProbabilityTheory.complexSphericalRatio`. -/
theorem complexSphericalRatio_def (n : ℕ) :
    (complexSphericalRatio (n := n)) =
      fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ↦ p.1 * p.2⁻¹ := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.complexSphericalRatio`. -/
@[simp]
theorem complexSphericalRatio_apply {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    complexSphericalRatio p = p.1 * p.2⁻¹ := by
  rfl

/-- Measurability of `ProbabilityTheory.complexSphericalRatio`. -/
@[fun_prop]
theorem measurable_complexSphericalRatio (n : ℕ) :
    Measurable (complexSphericalRatio (n := n)) := by
  rw [complexSphericalRatio_def]
  have hmul :
      Measurable fun q : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ↦ q.1 * q.2 :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          (Matrix.measurable_apply.comp measurable_snd)
  exact hmul.comp (measurable_fst.prodMk ((measurable_matrix_inv n).comp measurable_snd))

/-- Law of the `n × n` complex spherical ensemble `M = A * B⁻¹` on `Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def complexSphericalMatrixLaw (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℂ) :=
  (complexSphericalPairMeasure n).map complexSphericalRatio

/-- Definitional unfolding of `ProbabilityTheory.complexSphericalMatrixLaw`. -/
theorem complexSphericalMatrixLaw_def (n : ℕ) :
    complexSphericalMatrixLaw n =
      (complexSphericalPairMeasure n).map complexSphericalRatio := by
  rfl

/-- Evaluation of `ProbabilityTheory.complexSphericalMatrixLaw`. -/
@[simp]
theorem complexSphericalMatrixLaw_apply (n : ℕ) (s : Set (Matrix (Fin n) (Fin n) ℂ)) :
    complexSphericalMatrixLaw n s =
      ((complexSphericalPairMeasure n).map complexSphericalRatio) s := by
  rfl

instance isProbabilityMeasure_complexSphericalMatrixLaw (n : ℕ) :
    IsProbabilityMeasure (complexSphericalMatrixLaw n) := by
  rw [complexSphericalMatrixLaw_def]
  exact isProbabilityMeasure_map_of_measurable (measurable_complexSphericalRatio n)

/-- Predicate asserting that `(A, B)` is an independent pair of `n × n` standard complex
Ginibre matrices on `(Ω, P)`. -/
def IsComplexSphericalPair {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (P : Measure Ω)
    (A B : Ω → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  HasLaw A (stdComplexGaussianMatrix n n) P ∧
    HasLaw B (stdComplexGaussianMatrix n n) P ∧ IndepFun A B P

/-- Definitional unfolding of `ProbabilityTheory.IsComplexSphericalPair`. -/
theorem isComplexSphericalPair_def {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (P : Measure Ω)
    (A B : Ω → Matrix (Fin n) (Fin n) ℂ) :
    IsComplexSphericalPair n P A B =
      (HasLaw A (stdComplexGaussianMatrix n n) P ∧
        HasLaw B (stdComplexGaussianMatrix n n) P ∧ IndepFun A B P) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsComplexSphericalPair`. -/
@[simp]
theorem isComplexSphericalPair_iff {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (P : Measure Ω)
    (A B : Ω → Matrix (Fin n) (Fin n) ℂ) :
    IsComplexSphericalPair n P A B ↔
      HasLaw A (stdComplexGaussianMatrix n n) P ∧
        HasLaw B (stdComplexGaussianMatrix n n) P ∧ IndepFun A B P := by
  rfl

private lemma IsComplexSphericalPair.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsComplexSphericalPair n P A B) : IsProbabilityMeasure P := by
  rw [isComplexSphericalPair_iff] at h
  exact ⟨by
    rw [← Set.preimage_univ (f := A), ← Measure.map_apply_of_aemeasurable h.1.aemeasurable
      MeasurableSet.univ, h.1.map_eq, measure_univ]⟩

/-- Canonical product pair `(Prod.fst, Prod.snd)` under `complexSphericalPairMeasure n`. -/
theorem isComplexSphericalPair_prod (n : ℕ) :
    IsComplexSphericalPair n (complexSphericalPairMeasure n) Prod.fst Prod.snd := by
  rw [isComplexSphericalPair_iff]
  have hfst : (complexSphericalPairMeasure n).map Prod.fst = stdComplexGaussianMatrix n n := by
    rw [complexSphericalPairMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (complexSphericalPairMeasure n).map Prod.snd = stdComplexGaussianMatrix n n := by
    rw [complexSphericalPairMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨⟨measurable_fst.aemeasurable, hfst⟩, ⟨measurable_snd.aemeasurable, hsnd⟩, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, hfst, hsnd, ← complexSphericalPairMeasure_def]
  exact Measure.map_id

/-- Under `IsComplexSphericalPair n P A B`, the ratio `A * B⁻¹` has law
`ProbabilityTheory.complexSphericalMatrixLaw n`. -/
theorem IsComplexSphericalPair.hasLaw_ratio {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsComplexSphericalPair n P A B) :
    HasLaw (fun ω ↦ A ω * (B ω)⁻¹) (complexSphericalMatrixLaw n) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  rw [isComplexSphericalPair_iff] at h
  refine ⟨(measurable_complexSphericalRatio n).comp_aemeasurable
    (h.1.aemeasurable.prodMk h.2.1.aemeasurable), ?_⟩
  change P.map (complexSphericalRatio ∘ fun ω ↦ (A ω, B ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_complexSphericalRatio n).aemeasurable
    (h.1.aemeasurable.prodMk h.2.1.aemeasurable),
    (IndepFun.hasLaw_prod h.1 h.2.1 h.2.2).map_eq, ← complexSphericalPairMeasure_def,
    complexSphericalMatrixLaw_def]

/-- Under `IsComplexSphericalPair n P A B`, `A` is almost surely nonsingular. -/
theorem IsComplexSphericalPair.ae_det_ne_zero_left {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsComplexSphericalPair n P A B) : ∀ᵐ ω ∂P, (A ω).det ≠ 0 := by
  rw [isComplexSphericalPair_iff] at h
  have hae := ae_det_ne_zero_stdComplexGaussianMatrix n
  rw [← h.1.map_eq] at hae
  exact ae_of_ae_map h.1.aemeasurable hae

/-- Under `IsComplexSphericalPair n P A B`, `B` is almost surely nonsingular. -/
theorem IsComplexSphericalPair.ae_det_ne_zero_right {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsComplexSphericalPair n P A B) : ∀ᵐ ω ∂P, (B ω).det ≠ 0 := by
  rw [isComplexSphericalPair_iff] at h
  have hae := ae_det_ne_zero_stdComplexGaussianMatrix n
  rw [← h.2.1.map_eq] at hae
  exact ae_of_ae_map h.2.1.aemeasurable hae

/-- Under `IsComplexSphericalPair n P A B`, `z • 1 - A * B⁻¹` is almost surely nonsingular for
every fixed `z : ℂ`. -/
theorem IsComplexSphericalPair.ae_det_sub_smul_ne_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsComplexSphericalPair n P A B) (z : ℂ) :
    ∀ᵐ ω ∂P, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A ω * (B ω)⁻¹).det ≠ 0 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  rw [isComplexSphericalPair_iff] at h
  exact (isGirkoEnsemble_of_hasLaw_stdComplexGaussianMatrix h.1).ae_det_sub_ratio_ne_zero
    (isGirkoEnsemble_of_hasLaw_stdComplexGaussianMatrix h.2.1) h.2.2 z

/-- Almost surely under `IsComplexSphericalPair n P A B`, `log ‖det(z • 1 - A * B⁻¹)‖` equals
the spectral linear statistic of `w ↦ log ‖w - z‖` on the ratio `A * B⁻¹`. -/
theorem IsComplexSphericalPair.ae_log_norm_charpoly_eq_spectralLinearStat {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsComplexSphericalPair n P A B) (z : ℂ) :
    ∀ᵐ ω ∂P, Real.log ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A ω * (B ω)⁻¹).det‖ =
      Matrix.spectralLinearStat n (A ω * (B ω)⁻¹) (fun w : ℂ ↦ Real.log ‖w - z‖) :=
  (h.ae_det_sub_smul_ne_zero z).mono fun _ hdet ↦
    Matrix.log_norm_det_sub_eq_spectralLinearStat _ hdet

/-- Almost surely under `IsComplexSphericalPair n P A B`,
`log ‖det(A * B⁻¹)‖ = log ‖det A‖ - log ‖det B‖`. -/
theorem IsComplexSphericalPair.ae_log_norm_det_eq_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsComplexSphericalPair n P A B) :
    ∀ᵐ ω ∂P, Real.log ‖(A ω * (B ω)⁻¹).det‖ =
      Real.log ‖(A ω).det‖ - Real.log ‖(B ω).det‖ := by
  filter_upwards [h.ae_det_ne_zero_left, h.ae_det_ne_zero_right] with ω hA hB
  exact Matrix.log_norm_det_mul_inv (A ω) (B ω) hA hB

/-- Inversion invariance of `ProbabilityTheory.complexSphericalMatrixLaw n`:
pushing forward by `M ↦ M⁻¹` leaves `complexSphericalMatrixLaw n` invariant. -/
theorem map_inv_complexSphericalMatrixLaw (n : ℕ) :
    (complexSphericalMatrixLaw n).map Inv.inv = complexSphericalMatrixLaw n := by
  have hswap : (complexSphericalPairMeasure n).map Prod.swap = complexSphericalPairMeasure n := by
    rw [complexSphericalPairMeasure_def, Measure.prod_swap]
  have hleft : (complexSphericalMatrixLaw n).map Inv.inv =
      (complexSphericalPairMeasure n).map (fun p ↦ (complexSphericalRatio p)⁻¹) := by
    rw [complexSphericalMatrixLaw_def,
      Measure.map_map (measurable_matrix_inv n) (measurable_complexSphericalRatio n)]
    rfl
  have hae : (fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ↦
        (complexSphericalRatio p)⁻¹) =ᵐ[complexSphericalPairMeasure n]
      (fun p ↦ complexSphericalRatio p.swap) := by
    have h1 : ∀ᵐ p ∂complexSphericalPairMeasure n, p.1.det ≠ 0 :=
      (isComplexSphericalPair_prod n).ae_det_ne_zero_left
    have h2 : ∀ᵐ p ∂complexSphericalPairMeasure n, p.2.det ≠ 0 :=
      (isComplexSphericalPair_prod n).ae_det_ne_zero_right
    filter_upwards [h1, h2] with ⟨A, B⟩ hA hB
    simp only [complexSphericalRatio_apply, Prod.swap_prod_mk]
    refine Matrix.inv_eq_left_inv ?_
    calc (B * A⁻¹) * (A * B⁻¹) = B * (A⁻¹ * A) * B⁻¹ := by simp [Matrix.mul_assoc]
      _ = B * 1 * B⁻¹ := by rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)]
      _ = B * B⁻¹ := by simp
      _ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)
  rw [hleft, Measure.map_congr hae, show (fun p ↦ complexSphericalRatio p.swap) =
      complexSphericalRatio ∘ Prod.swap from rfl,
    ← Measure.map_map (measurable_complexSphericalRatio n) measurable_swap, hswap,
    complexSphericalMatrixLaw_def]

/-- For `n = 1`, the scalar entry `(M 0 0)` of `complexSphericalMatrixLaw 1` follows
`ProbabilityTheory.complexCauchyMeasure`. -/
theorem map_apply_zero_complexSphericalMatrixLaw_one :
    (complexSphericalMatrixLaw 1).map (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) =
      complexCauchyMeasure := by
  have hmeas00 : Measurable (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) :=
    Matrix.measurable_apply
  rw [complexSphericalMatrixLaw_def, Measure.map_map hmeas00 (measurable_complexSphericalRatio 1)]
  change (complexSphericalPairMeasure 1).map (fun p ↦ complexSphericalRatio p 0 0) = _
  have hae : (fun p : Matrix (Fin 1) (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ ↦
        complexSphericalRatio p 0 0) =ᵐ[complexSphericalPairMeasure 1]
      (fun p ↦ p.1 0 0 / p.2 0 0) := by
    filter_upwards [(isComplexSphericalPair_prod 1).ae_det_ne_zero_right] with ⟨A, B⟩ hB
    have hB00 : B 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hB
    have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)
    have hmul0 : (B * B⁻¹) 0 0 = 1 := congrFun (congrFun hBB 0) 0
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hmul0
    have hinv0 : B⁻¹ 0 0 = (B 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hmul0
    simp only [complexSphericalRatio_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hinv0, div_eq_mul_inv]
  rw [Measure.map_congr hae]
  have hp := isComplexSphericalPair_prod 1
  rw [isComplexSphericalPair_iff] at hp
  have hA0 : HasLaw (fun p : Matrix (Fin 1) (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ ↦ p.1 0 0)
      standardComplexGaussian (complexSphericalPairMeasure 1) :=
    (hasLaw_apply_stdComplexGaussianMatrix 1 0 0).comp hp.1
  have hB0 : HasLaw (fun p : Matrix (Fin 1) (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ ↦ p.2 0 0)
      standardComplexGaussian (complexSphericalPairMeasure 1) :=
    (hasLaw_apply_stdComplexGaussianMatrix 1 0 0).comp hp.2.1
  have hind0 : IndepFun (fun p : Matrix (Fin 1) (Fin 1) ℂ × Matrix (Fin 1) (Fin 1) ℂ ↦ p.1 0 0)
      (fun p ↦ p.2 0 0) (complexSphericalPairMeasure 1) :=
    hp.2.2.comp Matrix.measurable_apply Matrix.measurable_apply
  exact (HasLaw.div_standardComplexGaussian hA0 hB0 hind0).map_eq

end ProbabilityTheory

/-! ### Orthonormal weighted polynomials, Bergman kernel, and Berezin transform -/

namespace Complex

open scoped ProbabilityTheory.ComplexCauchy

/-- Weighted monomial basis function
$P_{n,k}(z) = \sqrt{n \binom{n-1}{k}} \, z^k (1 + |z|^2)^{-(n-1)/2}$
for the $n$-dimensional complex spherical ensemble (vanishing when $n = 0$ or $k \ge n$). -/
noncomputable def sphericalWeightedMonomial (n k : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt ((n : ℝ) * (Nat.choose (n - 1) k : ℝ)) : ℝ) : ℂ) * z ^ k /
    ((Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) : ℝ) : ℂ)

/-- Definitional unfolding of `Complex.sphericalWeightedMonomial`. -/
theorem sphericalWeightedMonomial_def (n k : ℕ) :
    sphericalWeightedMonomial n k = fun z : ℂ ↦
      ((Real.sqrt ((n : ℝ) * (Nat.choose (n - 1) k : ℝ)) : ℝ) : ℂ) * z ^ k /
        ((Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `Complex.sphericalWeightedMonomial`. -/
@[simp]
theorem sphericalWeightedMonomial_apply (n k : ℕ) (z : ℂ) :
    sphericalWeightedMonomial n k z =
      ((Real.sqrt ((n : ℝ) * (Nat.choose (n - 1) k : ℝ)) : ℝ) : ℂ) * z ^ k /
        ((Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) : ℝ) : ℂ) := by
  rfl

/-- Continuity of `Complex.sphericalWeightedMonomial n k`. -/
@[fun_prop]
theorem continuous_sphericalWeightedMonomial (n k : ℕ) :
    Continuous (sphericalWeightedMonomial n k) := by
  rw [sphericalWeightedMonomial_def]
  refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_
  have hpos : 0 < Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) := by positivity
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Measurability of `Complex.sphericalWeightedMonomial n k`. -/
@[fun_prop]
theorem measurable_sphericalWeightedMonomial (n k : ℕ) :
    Measurable (sphericalWeightedMonomial n k) :=
  (continuous_sphericalWeightedMonomial n k).measurable

/-- Reproducing spherical Bergman kernel
$K_n(z, w) = n (1 + z \overline{w})^{n - 1} / ((1 + |z|^2)^{(n-1)/2} (1 + |w|^2)^{(n-1)/2})$. -/
noncomputable def sphericalBergmanKernel (n : ℕ) (z w : ℂ) : ℂ :=
  (n : ℂ) * (1 + z * star w) ^ (n - 1) /
    ((Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) * Real.sqrt (1 + ‖w‖ ^ 2) ^ (n - 1) : ℝ) : ℂ)

/-- Definitional unfolding of `Complex.sphericalBergmanKernel`. -/
theorem sphericalBergmanKernel_def (n : ℕ) :
    sphericalBergmanKernel n = fun z w : ℂ ↦
      (n : ℂ) * (1 + z * star w) ^ (n - 1) /
        ((Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) * Real.sqrt (1 + ‖w‖ ^ 2) ^ (n - 1) : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `Complex.sphericalBergmanKernel`. -/
@[simp]
theorem sphericalBergmanKernel_apply (n : ℕ) (z w : ℂ) :
    sphericalBergmanKernel n z w =
      (n : ℂ) * (1 + z * star w) ^ (n - 1) /
        ((Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) * Real.sqrt (1 + ‖w‖ ^ 2) ^ (n - 1) : ℝ) : ℂ) := by
  rfl

/-- Joint continuity of `Complex.sphericalBergmanKernel n`. -/
@[fun_prop]
theorem continuous_sphericalBergmanKernel (n : ℕ) :
    Continuous (Function.uncurry (sphericalBergmanKernel n)) := by
  have heq : Function.uncurry (sphericalBergmanKernel n) = fun p : ℂ × ℂ ↦
      (n : ℂ) * (1 + p.1 * star p.2) ^ (n - 1) /
        ((Real.sqrt (1 + ‖p.1‖ ^ 2) ^ (n - 1) * Real.sqrt (1 + ‖p.2‖ ^ 2) ^ (n - 1) : ℝ) : ℂ) :=
    rfl
  rw [heq]
  refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
  have hpos : 0 < Real.sqrt (1 + ‖p.1‖ ^ 2) ^ (n - 1) * Real.sqrt (1 + ‖p.2‖ ^ 2) ^ (n - 1) := by
    positivity
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Squared Bergman kernel $|K_n(p, q)|^2 = n^2 (1 - d_{\chi}(p, q)^2)^{n - 1}$ extended
continuously to `OnePoint ℂ × OnePoint ℂ`. -/
noncomputable def sphereBergmanKernelSq (n : ℕ) (p q : OnePoint ℂ) : ℝ :=
  (n : ℝ) ^ 2 * (1 - onePointChordalDist p q ^ 2) ^ (n - 1)

/-- Definitional unfolding of `Complex.sphereBergmanKernelSq`. -/
theorem sphereBergmanKernelSq_def (n : ℕ) :
    sphereBergmanKernelSq n = fun p q : OnePoint ℂ ↦
      (n : ℝ) ^ 2 * (1 - onePointChordalDist p q ^ 2) ^ (n - 1) := by
  rfl

/-- Pointwise evaluation of `Complex.sphereBergmanKernelSq`. -/
@[simp]
theorem sphereBergmanKernelSq_apply (n : ℕ) (p q : OnePoint ℂ) :
    sphereBergmanKernelSq n p q = (n : ℝ) ^ 2 * (1 - onePointChordalDist p q ^ 2) ^ (n - 1) := by
  rfl

private lemma continuous_chordalDist_pair :
    Continuous (fun uv : OnePoint ℂ × OnePoint ℂ ↦ onePointChordalDist uv.1 uv.2) := by
  have hhs : Continuous (fun q : OnePoint ℂ ↦
      (OnePoint.homeomorphSphere q : EuclideanSpace ℝ (Fin 3))) :=
    continuous_subtype_val.comp OnePoint.homeomorphSphere.continuous
  simp_rw [chordalDist_eq_half_dist]
  exact continuous_const.mul ((hhs.comp continuous_fst).dist (hhs.comp continuous_snd))

/-- Joint continuity of `Complex.sphereBergmanKernelSq n` on `OnePoint ℂ × OnePoint ℂ`. -/
@[fun_prop]
theorem continuous_sphereBergmanKernelSq (n : ℕ) :
    Continuous (Function.uncurry (sphereBergmanKernelSq n)) := by
  have heq : Function.uncurry (sphereBergmanKernelSq n) = fun uv : OnePoint ℂ × OnePoint ℂ ↦
      (n : ℝ) ^ 2 * (1 - onePointChordalDist uv.1 uv.2 ^ 2) ^ (n - 1) := rfl
  rw [heq]
  exact continuous_const.mul ((continuous_const.sub
    (continuous_chordalDist_pair.pow 2)).pow (n - 1))

/-- `Complex.sphereBergmanKernelSq` is everywhere nonnegative. -/
theorem sphereBergmanKernelSq_nonneg (n : ℕ) (p q : OnePoint ℂ) :
    0 ≤ sphereBergmanKernelSq n p q := by
  rw [sphereBergmanKernelSq_apply]
  have hd : onePointChordalDist p q ^ 2 ≤ 1 := by
    have h1 := onePointChordalDist_le_one p q
    have h0 := onePointChordalDist_nonneg p q
    nlinarith
  exact mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hd) _)

/-- `Complex.sphereBergmanKernelSq` is bounded above by `(n : ℝ) ^ 2`. -/
theorem sphereBergmanKernelSq_le (n : ℕ) (p q : OnePoint ℂ) :
    sphereBergmanKernelSq n p q ≤ (n : ℝ) ^ 2 := by
  rw [sphereBergmanKernelSq_apply]
  have h1 : 1 - onePointChordalDist p q ^ 2 ≤ 1 := by
    linarith [sq_nonneg (onePointChordalDist p q)]
  have h0 : 0 ≤ 1 - onePointChordalDist p q ^ 2 := by
    have hd1 := onePointChordalDist_le_one p q
    have hd0 := onePointChordalDist_nonneg p q
    nlinarith
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h0 h1)

/-- Spherical Berezin transform
$(\mathcal{B}_n g)(p) = n^{-1} \int_{\mathbb{C}} g(z) \, |K_n(z, p)|^2 \,
\mathrm{d}\mu_{\mathrm{C}}(z)$. -/
noncomputable def sphericalBerezinTransform (n : ℕ) (g : OnePoint ℂ → ℝ) (p : OnePoint ℂ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ z : ℂ, g (z : OnePoint ℂ) * sphereBergmanKernelSq n (z : OnePoint ℂ) p
    ∂ProbabilityTheory.complexCauchyMeasure

/-- Definitional unfolding of `Complex.sphericalBerezinTransform`. -/
theorem sphericalBerezinTransform_def (n : ℕ) (g : OnePoint ℂ → ℝ) :
    sphericalBerezinTransform n g = fun p : OnePoint ℂ ↦
      (n : ℝ)⁻¹ * ∫ z : ℂ, g (z : OnePoint ℂ) * sphereBergmanKernelSq n (z : OnePoint ℂ) p
        ∂ProbabilityTheory.complexCauchyMeasure := by
  rfl

/-- Pointwise evaluation of `Complex.sphericalBerezinTransform`. -/
@[simp]
theorem sphericalBerezinTransform_apply (n : ℕ) (g : OnePoint ℂ → ℝ) (p : OnePoint ℂ) :
    sphericalBerezinTransform n g p =
      (n : ℝ)⁻¹ * ∫ z : ℂ, g (z : OnePoint ℂ) * sphereBergmanKernelSq n (z : OnePoint ℂ) p
        ∂ProbabilityTheory.complexCauchyMeasure := by
  rfl

/-- Finite sum expansion of `Complex.sphericalBergmanKernel` in terms of
`Complex.sphericalWeightedMonomial`. -/
theorem sum_sphericalWeightedMonomial_mul_conj (n : ℕ) (z w : ℂ) :
    ∑ k ∈ Finset.range n,
        sphericalWeightedMonomial n k z * star (sphericalWeightedMonomial n k w) =
      sphericalBergmanKernel n z w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hterm : ∀ k ∈ Finset.range (m + 1),
        sphericalWeightedMonomial (m + 1) k z * star (sphericalWeightedMonomial (m + 1) k w) =
          (((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ) * (z * star w) ^ k) /
            ((Real.sqrt (1 + ‖z‖ ^ 2) ^ m *
              Real.sqrt (1 + ‖w‖ ^ 2) ^ m : ℝ) : ℂ) := by
      intro k _
      simp only [sphericalWeightedMonomial_apply, Nat.add_sub_cancel, Complex.star_def, map_div₀,
        map_mul, map_pow, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) : ℝ) : ℂ) =
          ((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_natCast]
      calc (((Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) : ℝ) : ℂ) * z ^ k /
              ((Real.sqrt (1 + ‖z‖ ^ 2) ^ m : ℝ) : ℂ)) *
            (((Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) : ℝ) : ℂ) *
                (starRingEnd ℂ) w ^ k /
              ((Real.sqrt (1 + ‖w‖ ^ 2) ^ m : ℝ) : ℂ))
          = ((((Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) : ℝ) : ℂ)) *
                (z * star w) ^ k) /
              ((Real.sqrt (1 + ‖z‖ ^ 2) ^ m *
                Real.sqrt (1 + ‖w‖ ^ 2) ^ m : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul, ← Complex.star_def, mul_pow]; ring
        _ = (((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ) * (z * star w) ^ k) /
              ((Real.sqrt (1 + ‖z‖ ^ 2) ^ m *
                Real.sqrt (1 + ‖w‖ ^ 2) ^ m : ℝ) : ℂ) := by rw [hsq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sphericalBergmanKernel_apply]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    congr 1
    have hbin : (1 + z * star w) ^ m =
        ∑ k ∈ Finset.range (m + 1), (z * star w) ^ k * 1 ^ (m - k) *
          (Nat.choose m k : ℂ) := by
      rw [add_comm 1 (z * star w), add_pow]
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [one_pow, mul_one]
    ring

/-- On the diagonal, `Complex.sphericalBergmanKernel n z z = n`. -/
theorem sphericalBergmanKernel_diag (n : ℕ) (z : ℂ) :
    sphericalBergmanKernel n z z = (n : ℂ) := by
  rw [sphericalBergmanKernel_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hzz : 1 + z * star z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_pow]
    have hsq : Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) * Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) =
        (1 + ‖z‖ ^ 2) ^ (n - 1) := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
    have hpow_ne : (((1 + ‖z‖ ^ 2 : ℝ) ^ (n - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [hzz, hsq, ← Complex.ofReal_pow, mul_div_cancel_right₀ _ hpow_ne]

/-- `Complex.sphericalBergmanKernel n` is a Hermitian kernel. -/
theorem isHermitianKernel_sphericalBergmanKernel (n : ℕ) :
    ProbabilityTheory.IsHermitianKernel (sphericalBergmanKernel n) := by
  intro z w
  simp only [sphericalBergmanKernel_apply, map_div₀, map_mul, map_pow, map_add, map_one,
    map_natCast, Complex.conj_ofReal, ← Complex.star_def, star_star]
  rw [mul_comm z (star w), mul_comm (Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1))]

private lemma norm_sq_one_add_mul_conj (z w : ℂ) :
    ‖1 + z * star w‖ ^ 2 = (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) - ‖z - w‖ ^ 2 := by
  have h1 : ‖1 + z * star w‖ ^ 2 = (1 + z.re * w.re + z.im * w.im) ^ 2 +
      (z.im * w.re - z.re * w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.add_im, Complex.one_im, Complex.mul_im]
    ring
  have h2 : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hnz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h1, h2, hnz, hnw]
  ring

/-- Squared modulus of `Complex.sphericalBergmanKernel n z w` in terms of
`Complex.onePointChordalDist`. -/
theorem norm_sphericalBergmanKernel_sq_eq (n : ℕ) (z w : ℂ) :
    ‖sphericalBergmanKernel n z w‖ ^ 2 =
      (n : ℝ) ^ 2 * (1 - onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2) ^ (n - 1) := by
  rw [sphericalBergmanKernel_apply, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, div_pow, mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul]
  have hden_z : (Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1)) ^ 2 = (1 + ‖z‖ ^ 2) ^ (n - 1) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  have hden_w : (Real.sqrt (1 + ‖w‖ ^ 2) ^ (n - 1)) ^ 2 = (1 + ‖w‖ ^ 2) ^ (n - 1) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  have habs : |Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) * Real.sqrt (1 + ‖w‖ ^ 2) ^ (n - 1)| ^ 2 =
      ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) ^ (n - 1) := by
    rw [sq_abs, mul_pow, hden_z, hden_w, ← mul_pow]
  have h1z : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1w : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hcd : 1 - onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2 =
      ‖1 + z * star w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
    rw [chordalDist_coe_coe, div_pow, mul_pow, Real.sq_sqrt h1z.le, Real.sq_sqrt h1w.le,
      norm_sq_one_add_mul_conj]
    field_simp [h1z.ne', h1w.ne']
  simp only [Real.norm_eq_abs] at *
  rw [habs, hcd, div_pow, mul_div_assoc']

/-- Exact modulus of `Complex.sphericalBergmanKernel n z w` in terms of
`Complex.onePointChordalDist`. -/
theorem norm_sphericalBergmanKernel_eq (n : ℕ) (z w : ℂ) :
    ‖sphericalBergmanKernel n z w‖ =
      (n : ℝ) * Real.sqrt (1 - onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2) ^ (n -
        1) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sphericalBergmanKernel_sq_eq, mul_pow]
  have h0 : 0 ≤ 1 - onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2 := by
    have h1 := onePointChordalDist_le_one (z : OnePoint ℂ) (w : OnePoint ℂ)
    have h2 := onePointChordalDist_nonneg (z : OnePoint ℂ) (w : OnePoint ℂ)
    nlinarith
  rw [← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt h0]

/-- Exponential off-diagonal bound for `Complex.sphericalBergmanKernel n` ($n \ge 1$). -/
theorem norm_sphericalBergmanKernel_le_exp {n : ℕ} (hn : 1 ≤ n) (z w : ℂ) :
    ‖sphericalBergmanKernel n z w‖ ≤
      (n : ℝ) * Real.exp (-(((n : ℝ) - 1) / 2) *
        onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2) := by
  rw [norm_sphericalBergmanKernel_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have hle : 1 - onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2 ≤
      Real.exp (-(onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2)) := by
    linarith [Real.add_one_le_exp (-(onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2))]
  have hsqrt : Real.sqrt (1 - onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2) ≤
      Real.exp (-(onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2) / 2) := by
    calc Real.sqrt (1 - onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2)
        ≤ Real.sqrt (Real.exp (-(onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2))) :=
          Real.sqrt_le_sqrt hle
      _ = Real.exp (-(onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2) / 2) := by
          rw [← Real.exp_half]
  have hpow : Real.sqrt (1 - onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2) ^ (n - 1) ≤
      Real.exp (-(onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2) / 2) ^ (n - 1) :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt (n - 1)
  refine hpow.trans_eq ?_
  rw [← Real.exp_nat_mul, Nat.cast_sub hn, Nat.cast_one]
  congr 1; ring

/-- On finite complex coordinates, `Complex.sphereBergmanKernelSq` agrees with
`‖Complex.sphericalBergmanKernel n z w‖ ^ 2`. -/
theorem sphereBergmanKernelSq_coe (n : ℕ) (z w : ℂ) :
    sphereBergmanKernelSq n (z : OnePoint ℂ) (w : OnePoint ℂ) =
      ‖sphericalBergmanKernel n z w‖ ^ 2 := by
  rw [sphereBergmanKernelSq_apply, norm_sphericalBergmanKernel_sq_eq]

/-- On $S^2 \subset \mathbb{R}^3$, `Complex.sphereBergmanKernelSq` takes the inner-product form
$n^2 ((1 + \langle x, y \rangle) / 2)^{n - 1}$. -/
theorem sphereBergmanKernelSq_riemannSphereEquiv (n : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereBergmanKernelSq n (riemannSphereEquiv x) (riemannSphereEquiv y) =
      (n : ℝ) ^ 2 *
        ((1 + ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ) / 2) ^
          (n - 1) := by
  rw [sphereBergmanKernelSq_apply, chordalDist_sq_riemannSphereEquiv]
  congr 2; ring

private lemma radial_beta_integrableOn (a b : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 * a + 1) / (1 + r ^ 2) ^ (a + b + 2)) (Ioi 0) := by
  have hint0 : IntegrableOn (fun r : ℝ ↦ r / (1 + r ^ 2) ^ 2) (Ioi 0) := by
    have hd (r : ℝ) :
        HasDerivAt (fun t : ℝ ↦ -(2 * (1 + t ^ 2))⁻¹) (r / (1 + r ^ 2) ^ 2) r := by
      convert ((((hasDerivAt_pow 2 r).const_add 1).const_mul (2 : ℝ)).inv
        (by positivity)).neg using 1; field_simp; ring
    have hlim : Tendsto (fun t : ℝ ↦ -(2 * (1 + t ^ 2))⁻¹) atTop (𝓝 0) := by
      simpa using ((Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))).inv_tendsto_atTop).neg
    exact integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hd r)
      (fun r (hr : 0 < r) ↦ by positivity) hlim
  have hcont : Continuous fun r : ℝ ↦ r ^ (2 * a + 1) / (1 + r ^ 2) ^ (a + b + 2) :=
    (continuous_pow _).div ((continuous_const.add (continuous_pow 2)).pow _)
      (fun _ ↦ by positivity)
  refine hint0.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have h1r : 1 ≤ 1 + r ^ 2 := by linarith [sq_nonneg r]
  have hpow1 : (r ^ 2) ^ a ≤ (1 + r ^ 2) ^ a :=
    pow_le_pow_left₀ (sq_nonneg r) (by linarith) a
  have hpow2 : (1 : ℝ) ≤ (1 + r ^ 2) ^ b := one_le_pow₀ h1r
  have hnum : r ^ (2 * a + 1) ≤ r * (1 + r ^ 2) ^ a := by
    rw [pow_add, pow_one, pow_mul, mul_comm _ r]
    exact mul_le_mul_of_nonneg_left hpow1 hr.le
  have hden : (1 + r ^ 2) ^ a * (1 + r ^ 2) ^ 2 ≤ (1 + r ^ 2) ^ (a + b + 2) := by
    rw [pow_add, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hpow2) (by positivity)
  rw [Real.norm_of_nonneg (by positivity)]
  calc r ^ (2 * a + 1) / (1 + r ^ 2) ^ (a + b + 2)
      ≤ (r * (1 + r ^ 2) ^ a) / ((1 + r ^ 2) ^ a * (1 + r ^ 2) ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = r / (1 + r ^ 2) ^ 2 := by
        have hpa : (1 + r ^ 2) ^ a ≠ 0 := by positivity
        field_simp [hpa]

private lemma integral_Ioi_radial_beta (a b : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * a + 1) / (1 + r ^ 2) ^ (a + b + 2) =
      (2 * ((a + b + 1 : ℕ) : ℝ) * (Nat.choose (a + b) a : ℝ))⁻¹ := by
  induction a with
  | zero =>
    have hd (r : ℝ) :
        HasDerivAt (fun t : ℝ ↦ -(2 * ((b + 1 : ℕ) : ℝ) * (1 + t ^ 2) ^ (b + 1))⁻¹)
          (r / (1 + r ^ 2) ^ (b + 2)) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (b + 1))
          (2 * ((b + 1 : ℕ) : ℝ) * r * (1 + r ^ 2) ^ b) r := by
        have hp := (((hasDerivAt_pow 2 r).const_add 1).pow (b + 1))
        refine hp.congr_deriv ?_
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.add_sub_cancel]
        ring
      have h2 := ((h1.const_mul (2 * ((b + 1 : ℕ) : ℝ))).inv (by positivity)).neg
      refine h2.congr_deriv ?_
      have hpos1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
      have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc -(-(2 * ((b + 1 : ℕ) : ℝ) * (2 * ((b + 1 : ℕ) : ℝ) * r * (1 + r ^ 2) ^ b)) /
            (2 * ((b + 1 : ℕ) : ℝ) * (1 + r ^ 2) ^ (b + 1)) ^ 2)
          = r / ((1 + r ^ 2) ^ b * (1 + r ^ 2) ^ 2) := by
              rw [neg_div, neg_neg]; field_simp [hpos1.ne', hb1]; ring
        _ = r / (1 + r ^ 2) ^ (b + 2) := by congr 1; ring
    have hlim : Tendsto (fun t : ℝ ↦ -(2 * ((b + 1 : ℕ) : ℝ) * (1 + t ^ 2) ^ (b + 1))⁻¹)
        atTop (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ ↦ (1 + t ^ 2) ^ (b + 1)) atTop atTop :=
        (tendsto_pow_atTop (Nat.succ_ne_zero b)).comp
          (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
      simpa using (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * ((b + 1 : ℕ) : ℝ))
        ht).inv_tendsto_atTop.neg
    have hint : IntegrableOn (fun r : ℝ ↦ r / (1 + r ^ 2) ^ (b + 2)) (Ioi 0) := by
      simpa using radial_beta_integrableOn 0 b
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hd r) hint hlim
    simp only [zero_pow (Nat.succ_ne_zero 1), add_zero, one_pow, mul_one] at hval
    simpa [Nat.choose_zero_right] using hval
  | succ a ih =>
    let N : ℕ := a + b + 2
    let c : ℝ := 2 * (N : ℝ)
    let F : ℝ → ℝ := fun r ↦ -(r ^ (2 * a + 2) / (c * (1 + r ^ 2) ^ N))
    let f₁ : ℝ → ℝ := fun r ↦ r ^ (2 * a + 1) / (1 + r ^ 2) ^ N
    let f₂ : ℝ → ℝ := fun r ↦ r ^ (2 * (a + 1) + 1) / (1 + r ^ 2) ^ ((a + 1) + b + 2)
    let q : ℝ := ((a + 1 : ℕ) : ℝ) / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hc_pos : 0 < c := by positivity
    have hcont : ContinuousWithinAt F (Ici 0) 0 := (by
      have hC : Continuous F := Continuous.neg ((continuous_pow _).div
        (continuous_const.mul ((continuous_const.add (continuous_pow 2)).pow N))
        (fun _ ↦ by positivity))
      exact hC.continuousWithinAt)
    have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (f₂ r - q * f₁ r) r := fun r _ ↦ by
      have hnum : HasDerivAt (fun t : ℝ ↦ t ^ (2 * a + 2))
          (((2 * a + 2 : ℕ) : ℝ) * r ^ (2 * a + 1)) r := by
        convert hasDerivAt_pow (2 * a + 2) r using 1
        rw [show 2 * a + 2 - 1 = 2 * a + 1 by omega]
      have hden : HasDerivAt (fun t : ℝ ↦ c * (1 + t ^ 2) ^ N)
          (c * ((N : ℝ) * (1 + r ^ 2) ^ (N - 1) * (2 * r))) r := by
        have hp := ((hasDerivAt_pow 2 r).const_add 1).pow N
        convert (hp.const_mul c) using 1
        simp only [Nat.cast_ofNat]; ring
      have hdiv := (hnum.div hden (by positivity)).neg
      refine hdiv.congr_deriv ?_
      have hN_ge : 1 ≤ N := by dsimp [N]; omega
      have hNpow : (1 + r ^ 2) ^ N = (1 + r ^ 2) ^ (N - 1) * (1 + r ^ 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN_ge, pow_add, pow_one]
      have h1r : (1 + r ^ 2) ≠ 0 := by positivity
      have h1rN1 : (1 + r ^ 2) ^ (N - 1) ≠ 0 := by positivity
      dsimp only [f₁, f₂, q, c]
      rw [show (a + 1) + b + 2 = N + 1 by dsimp [N]; omega,
        show 2 * (a + 1) + 1 = 2 * a + 3 by omega, pow_succ _ N, hNpow]
      have hpow_r : r ^ (2 * a + 2) = r ^ (2 * a + 1) * r := by ring
      have hpow_r3 : r ^ (2 * a + 3) = r ^ (2 * a + 1) * r ^ 2 := by ring
      rw [hpow_r, hpow_r3]
      push_cast
      field_simp [h1r, h1rN1, hN_pos.ne']
      ring
    have hf₁_int : IntegrableOn f₁ (Ioi 0) := radial_beta_integrableOn a b
    have hf₂_int : IntegrableOn f₂ (Ioi 0) := radial_beta_integrableOn (a + 1) b
    have hint_diff : IntegrableOn (fun r ↦ f₂ r - q * f₁ r) (Ioi 0) :=
      hf₂_int.sub (hf₁_int.const_mul q)
    have hlim : Tendsto F atTop (𝓝 0) := by
      have hbd : ∀ r ≥ (0 : ℝ), |F r| ≤ (c * (1 + r ^ 2))⁻¹ := fun r hr ↦ by
        have hpow_le : r ^ (2 * a + 2) ≤ (1 + r ^ 2) ^ (a + 1) := by
          rw [show 2 * a + 2 = 2 * (a + 1) by omega, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg r) (by linarith) (a + 1)
        have hden_ge : (1 + r ^ 2) ^ (a + 1) * (1 + r ^ 2) ≤ (1 + r ^ 2) ^ N := by
          rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith [sq_nonneg r]) (by dsimp [N]; omega)
        dsimp only [F]
        rw [abs_neg, abs_of_nonneg (by positivity)]
        calc r ^ (2 * a + 2) / (c * (1 + r ^ 2) ^ N)
            ≤ (1 + r ^ 2) ^ (a + 1) / (c * ((1 + r ^ 2) ^ (a + 1) * (1 + r ^ 2))) :=
              div_le_div₀ (by positivity) hpow_le (by positivity)
                (mul_le_mul_of_nonneg_left hden_ge hc_pos.le)
          _ = (c * (1 + r ^ 2))⁻¹ := by
              have ha1 : (1 + r ^ 2) ^ (a + 1) ≠ 0 := by positivity
              field_simp [ha1, hc_pos.ne']
      have ht0 : Tendsto (fun r : ℝ ↦ (c * (1 + r ^ 2))⁻¹) atTop (𝓝 0) :=
        (Tendsto.const_mul_atTop hc_pos
          (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))).inv_tendsto_atTop
      exact squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun r hr ↦ by
        simpa [Real.norm_eq_abs] using hbd r hr⟩) ht0
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_diff hlim
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_sub hf₂_int (hf₁_int.const_mul q), integral_const_mul,
      sub_eq_zero] at h0
    rw [h0, ih]
    dsimp only [q, N]
    have hch : (a + b + 1) * Nat.choose (a + b) a =
        Nat.choose (a + b + 1) (a + 1) * (a + 1) :=
      Nat.add_one_mul_choose_eq (a + b) a
    have hchR : ((a + b + 1 : ℕ) : ℝ) * (Nat.choose (a + b) a : ℝ) =
        (Nat.choose (a + b + 1) (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by exact_mod_cast hch
    have hpos_lhs : (0 : ℝ) < (Nat.choose (a + b) a : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos_rhs : (0 : ℝ) < (Nat.choose (a + b + 1) (a + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hab1 : ((a + b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (a + 1 + b : ℕ) = a + b + 1 by omega]
    field_simp [hpos_lhs.ne', hpos_rhs.ne', hN_pos.ne', hab1, ha1]
    nlinarith [hchR]

private lemma integral_Ioo_neg_pi_pi_exp_int (m : ℤ) :
    ∫ θ in Ioo (-π) π, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hm : m = 0
  · subst hm
    simp [Complex.exp_zero, two_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    let k : ℂ := (m : ℂ) * Complex.I
    have hk : k ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-π) π,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (k * (t : ℂ)) / k)
          (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k θ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul k)
      have h2 := (h1.cexp).div_const k
      refine h2.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hk, mul_assoc, mul_comm Complex.I (θ : ℂ), ← mul_assoc]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))
        volume (-π) π :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (k * (π : ℂ)) = Complex.exp (k * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by dsimp only [k]; push_cast; ring⟩
    simp [hexp]

/-- Orthonormality of `Complex.sphericalWeightedMonomial n k` for `0 ≤ j, k < n` in
$L^2(\mathrm{complexCauchyMeasure})$. -/
theorem integral_sphericalWeightedMonomial_mul_conj {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ∫ z : ℂ, sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n k z)
        ∂ProbabilityTheory.complexCauchyMeasure =
      if j = k then (1 : ℂ) else 0 := by
  have hn : 1 ≤ n := by omega
  let C : ℝ := Real.sqrt ((n : ℝ) * (Nat.choose (n - 1) j : ℝ)) *
      Real.sqrt ((n : ℝ) * (Nat.choose (n - 1) k : ℝ))
  let F : ℂ → ℂ := fun z ↦
    (ProbabilityTheory.complexCauchyDensity z).toReal •
      (sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n k z))
  have hdens (z : ℂ) :
      (ProbabilityTheory.complexCauchyDensity z).toReal = (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    rw [ProbabilityTheory.complexCauchyDensity_apply, ENNReal.toReal_ofReal (by positivity)]
  have hF_eq : ∀ z : ℂ, F z =
      ((C / Real.pi : ℝ) : ℂ) * (z ^ j * (star z) ^ k) /
        (((1 + ‖z‖ ^ 2) ^ (n + 1) : ℝ) : ℂ) := fun z ↦ by
    have hsq : Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) * Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) =
        (1 + ‖z‖ ^ 2) ^ (n - 1) := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
    have hpow : (1 + ‖z‖ ^ 2) ^ 2 * (1 + ‖z‖ ^ 2) ^ (n - 1) = (1 + ‖z‖ ^ 2) ^ (n + 1) := by
      rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
    simp only [F, hdens, Complex.real_smul, sphericalWeightedMonomial_apply, Complex.star_def,
      map_div₀, map_mul, map_pow, Complex.conj_ofReal]
    simp_rw [← Complex.star_def]
    have hnum_eq : ((Real.sqrt ((n : ℝ) * (Nat.choose (n - 1) j : ℝ)) : ℝ) : ℂ) * z ^ j *
          (((Real.sqrt ((n : ℝ) * (Nat.choose (n - 1) k : ℝ)) : ℝ) : ℂ) * (star z) ^ k) =
        ((C : ℝ) : ℂ) * (z ^ j * (star z) ^ k) := by
      dsimp only [C]; rw [Complex.ofReal_mul]; ring
    have hsqrt_prod : ((Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) : ℝ) : ℂ) *
          ((Real.sqrt (1 + ‖z‖ ^ 2) ^ (n - 1) : ℝ) : ℂ) =
        (((1 + ‖z‖ ^ 2) ^ (n - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hsq]
    have hinv_prod : (((Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) =
        (((Real.pi : ℝ) : ℂ) * (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ))⁻¹ := by
      rw [Complex.ofReal_inv, Complex.ofReal_mul]
    have hpow_c : (((1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) * (((1 + ‖z‖ ^ 2) ^ (n - 1) : ℝ) : ℂ) =
        (((1 + ‖z‖ ^ 2) ^ (n + 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hpow]
    rw [div_mul_div_comm, hnum_eq, hsqrt_prod, ← mul_div_assoc', mul_div_assoc, hinv_prod,
      div_eq_mul_inv, Complex.ofReal_div, div_eq_mul_inv, mul_inv, ← hpow_c, mul_inv,
      div_eq_mul_inv]
    ring
  have hpolar_eq : ∀ r θ : ℝ, 0 < r →
      r • F (Complex.polarCoord.symm (r, θ)) =
        (((C / Real.pi) * (r ^ (j + k + 1) / (1 + r ^ 2) ^ (n + 1)) : ℝ) : ℂ) *
          Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * Complex.I) := fun r θ hr ↦ by
    rw [hF_eq, Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hz : (Complex.polarCoord.symm (r, θ) : ℂ) =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    have hsz : star (Complex.polarCoord.symm (r, θ) : ℂ) =
        (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [hz, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hjk : ((Complex.polarCoord.symm (r, θ) : ℂ)) ^ j *
          (star (Complex.polarCoord.symm (r, θ) : ℂ)) ^ k =
        ((r ^ (j + k) : ℝ) : ℂ) *
          Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * Complex.I) := by
      rw [hsz, hz, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      calc ((r : ℂ) ^ j * Complex.exp (↑j * (↑θ * Complex.I))) *
            ((r : ℂ) ^ k * Complex.exp (↑k * -(↑θ * Complex.I)))
          = ((r : ℂ) ^ j * (r : ℂ) ^ k) *
              (Complex.exp (↑j * (↑θ * Complex.I)) * Complex.exp (↑k * -(↑θ * Complex.I))) := by
              ring
        _ = ((r ^ (j + k) : ℝ) : ℂ) *
              Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * Complex.I) := by
            rw [← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
            congr 2; push_cast; ring
    rw [Complex.real_smul, hjk]
    push_cast
    rw [pow_add (r : ℂ) (j + k) 1, pow_one]
    ring
  have hset_eq : ∫ z : ℂ, F z =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        (((C / Real.pi) * (p.1 ^ (j + k + 1) / (1 + p.1 ^ 2) ^ (n + 1)) : ℝ) : ℂ) *
          Complex.exp (((j : ℤ) - (k : ℤ)) * (p.2 : ℂ) * Complex.I) := by
    rw [← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target]
    exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦
      hpolar_eq p.1 p.2 hp.1
  rw [ProbabilityTheory.complexCauchyMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul ProbabilityTheory.measurable_complexCauchyDensity
      (ae_of_all _ fun z ↦ by
        rw [ProbabilityTheory.complexCauchyDensity_apply]; exact ENNReal.ofReal_lt_top)]
  change ∫ z : ℂ, F z = _
  rw [hset_eq, Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (fun r : ℝ ↦
      (((C / Real.pi) * (r ^ (j + k + 1) / (1 + r ^ 2) ^ (n + 1)) : ℝ) : ℂ))
    (fun θ : ℝ ↦ Complex.exp (((j : ℤ) - (k : ℤ)) * (θ : ℂ) * Complex.I))
    (Ioi (0 : ℝ)) (Ioo (-π) π)]
  have htheta :
      (∫ θ : ℝ in Ioo (-π) π,
        Complex.exp ((((j : ℤ) : ℂ) - ((k : ℤ) : ℂ)) * (θ : ℂ) * Complex.I)) =
      if ((j : ℤ) : ℂ) - ((k : ℤ) : ℂ) = 0 then (2 * π : ℂ) else 0 := by
    have h0 := integral_Ioo_neg_pi_pi_exp_int ((j : ℤ) - (k : ℤ))
    have hcast : (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) = ((j : ℤ) : ℂ) - ((k : ℤ) : ℂ) := by
      push_cast; rfl
    have hcond : ((j : ℤ) - (k : ℤ) = 0) ↔ (((j : ℤ) : ℂ) - ((k : ℤ) : ℂ) = 0) := by
      rw [← hcast, Int.cast_eq_zero]
    simpa only [hcast, hcond] using h0
  rw [htheta]
  by_cases hjk : j = k
  · subst hjk
    simp only [sub_self, ↓reduceIte]
    have hC_val : C = (n : ℝ) * (Nat.choose (n - 1) j : ℝ) := by
      dsimp only [C]; exact Real.mul_self_sqrt (by positivity)
    have hrad : ∫ r in Ioi (0 : ℝ),
          (((C / Real.pi) * (r ^ (j + j + 1) / (1 + r ^ 2) ^ (n + 1)) : ℝ) : ℂ) =
        (((C / Real.pi) * ∫ r in Ioi (0 : ℝ),
          r ^ (2 * j + 1) / (1 + r ^ 2) ^ (j + (n - 1 - j) + 2) : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, integral_const_mul]
      congr 2
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [show j + j + 1 = 2 * j + 1 by omega, show j + (n - 1 - j) + 2 = n + 1 by omega]
    rw [hrad, integral_Ioi_radial_beta j (n - 1 - j), show j + (n - 1 - j) = n - 1 by omega,
      show (n - 1) + 1 = n by omega, hC_val]
    have hch_pos : (0 : ℝ) < (Nat.choose (n - 1) j : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
      ← Complex.ofReal_one]
    congr 1
    field_simp [hch_pos.ne', hn_pos.ne', Real.pi_pos.ne']
  · have hm_ne : (((j : ℤ) : ℂ) - ((k : ℤ) : ℂ)) ≠ 0 := by
      intro h
      apply hjk
      exact_mod_cast sub_eq_zero.mp h
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne)]
    simp [hjk]

private lemma norm_sphericalWeightedMonomial_le {n k : ℕ} (z : ℂ) :
    ‖sphericalWeightedMonomial n k z‖ ≤ Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum_re : ∑ j ∈ Finset.range n, ‖sphericalWeightedMonomial n j z‖ ^ 2 = (n : ℝ) := by
      have h0 : ((∑ j ∈ Finset.range n,
            sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n j z)).re) =
          (sphericalBergmanKernel n z z).re :=
        congrArg Complex.re (sum_sphericalWeightedMonomial_mul_conj n z z)
      rw [sphericalBergmanKernel_diag, Complex.natCast_re, Complex.re_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rcases lt_or_ge k n with hkn | hkn
    · have hle : ‖sphericalWeightedMonomial n k z‖ ^ 2 ≤ (n : ℝ) := by
        rw [← hsum_re]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖sphericalWeightedMonomial n j z‖)
          (Finset.mem_range.mpr hkn)
      calc ‖sphericalWeightedMonomial n k z‖ = Real.sqrt (‖sphericalWeightedMonomial n k z‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hle
    · have hch : Nat.choose (n - 1) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [sphericalWeightedMonomial_apply, hch]

/-- `Complex.sphericalBergmanKernel n` is a reproducing kernel in
$L^2(\mathrm{complexCauchyMeasure})$. -/
theorem isReproducingKernel_sphericalBergmanKernel (n : ℕ) :
    ProbabilityTheory.IsReproducingKernel ProbabilityTheory.complexCauchyMeasure
      (sphericalBergmanKernel n) := by
  intro z u
  have hint : ∀ j k : ℕ,
      Integrable (fun w : ℂ ↦
        (sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n k u)) *
          (sphericalWeightedMonomial n k w * star (sphericalWeightedMonomial n j w)))
        ProbabilityTheory.complexCauchyMeasure := fun j k ↦ by
    have hcont : Continuous fun w : ℂ ↦
        (sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n k u)) *
          (sphericalWeightedMonomial n k w * star (sphericalWeightedMonomial n j w)) := by
      fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (‖sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n k u)‖ *
        (Real.sqrt n * Real.sqrt n)) (ae_of_all _ fun w ↦ ?_)
    have hbound :
        ‖sphericalWeightedMonomial n k w * star (sphericalWeightedMonomial n j w)‖ ≤
          Real.sqrt n * Real.sqrt n := by
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_sphericalWeightedMonomial_le (n := n) (k := k) w)
        (norm_sphericalWeightedMonomial_le (n := n) (k := j) w)
        (norm_nonneg _) (Real.sqrt_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  have hprod : (fun w : ℂ ↦ sphericalBergmanKernel n z w * sphericalBergmanKernel n w u) =
      fun w : ℂ ↦ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n k u)) *
          (sphericalWeightedMonomial n k w * star (sphericalWeightedMonomial n j w)) := by
    ext w
    rw [← sum_sphericalWeightedMonomial_mul_conj n z w,
      ← sum_sphericalWeightedMonomial_mul_conj n w u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hint j k]
  calc ∑ j ∈ Finset.range n, ∫ w : ℂ, ∑ k ∈ Finset.range n,
          (sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n k u)) *
            (sphericalWeightedMonomial n k w * star (sphericalWeightedMonomial n j w))
          ∂ProbabilityTheory.complexCauchyMeasure
      = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n k u)) *
            ∫ w : ℂ, sphericalWeightedMonomial n k w * star (sphericalWeightedMonomial n j w)
              ∂ProbabilityTheory.complexCauchyMeasure := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finsetSum _ fun k _ ↦ hint j k]
          refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ = ∑ j ∈ Finset.range n,
          sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n j u) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hterm : ∀ k ∈ Finset.range n,
              (sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n k u)) *
                ∫ w : ℂ, sphericalWeightedMonomial n k w * star (sphericalWeightedMonomial n j w)
                  ∂ProbabilityTheory.complexCauchyMeasure =
                if k = j then
                  sphericalWeightedMonomial n j z * star (sphericalWeightedMonomial n j u)
                else 0 := fun k hk ↦ by
            rw [integral_sphericalWeightedMonomial_mul_conj (Finset.mem_range.mp hk)
              (Finset.mem_range.mp hj)]
            split_ifs with hkj
            · subst hkj; ring
            · ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp only [hj, ↓reduceIte]
    _ = sphericalBergmanKernel n z u := sum_sphericalWeightedMonomial_mul_conj n z u

/-- Markov normalization of `Complex.sphericalBerezinTransform` for `1 ≤ n`:
$\mathcal{B}_n 1 = 1$ everywhere on `OnePoint ℂ`. -/
theorem sphericalBerezinTransform_const_one {n : ℕ} (hn : 1 ≤ n) (p : OnePoint ℂ) :
    sphericalBerezinTransform n (fun _ ↦ 1) p = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfin : ∀ z : ℂ, sphericalBerezinTransform n (fun _ ↦ 1) (z : OnePoint ℂ) = 1 := by
    intro z
    rw [sphericalBerezinTransform_apply]
    simp_rw [one_mul, sphereBergmanKernelSq_coe]
    have hsymm : ∀ w : ℂ,
        ‖sphericalBergmanKernel n w z‖ ^ 2 = ‖sphericalBergmanKernel n z w‖ ^ 2 := fun w ↦ by
      rw [(isHermitianKernel_sphericalBergmanKernel n).norm_symm]
    simp_rw [hsymm]
    rw [(isReproducingKernel_sphericalBergmanKernel n).integral_normSq_eq
      (isHermitianKernel_sphericalBergmanKernel n) z, sphericalBergmanKernel_diag,
      Complex.natCast_re, inv_mul_cancel₀ hn_pos.ne']
  induction p using OnePoint.rec with
  | coe z => exact hfin z
  | infty =>
    have h0 := hfin 0
    rw [sphericalBerezinTransform_apply] at h0 ⊢
    simp_rw [one_mul] at h0 ⊢
    have hnull : ProbabilityTheory.complexCauchyMeasure {(0 : ℂ)} = 0 := by
      rw [ProbabilityTheory.complexCauchyMeasure_eq_withDensity,
        withDensity_apply _ (measurableSet_singleton (0 : ℂ)), Measure.restrict_singleton,
        measure_singleton, zero_smul, lintegral_zero_measure]
    have hae : (fun z : ℂ ↦ sphereBergmanKernelSq n (z : OnePoint ℂ) ∞) =ᵐ[
          ProbabilityTheory.complexCauchyMeasure]
        fun z : ℂ ↦ sphereBergmanKernelSq n ((z⁻¹ : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hnull
      by_contra hne
      apply hz
      simp only [sphereBergmanKernelSq_apply]
      rw [chordalDist_coe_inv_zero hne]
    have hmeas : AEStronglyMeasurable
        (fun w : ℂ ↦ sphereBergmanKernelSq n (w : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ))
        (ProbabilityTheory.complexCauchyMeasure.map Inv.inv) := by
      rw [ProbabilityTheory.map_inv_complexCauchyMeasure]
      exact (Continuous.comp (continuous_sphereBergmanKernelSq n)
        (OnePoint.continuous_coe.prodMk continuous_const)).aestronglyMeasurable
    rw [integral_congr_ae hae, ← integral_map measurable_inv.aemeasurable hmeas,
      ProbabilityTheory.map_inv_complexCauchyMeasure]
    exact h0

/-- `Complex.sphericalBerezinTransform` preserves nonnegativity. -/
theorem sphericalBerezinTransform_nonneg (n : ℕ) {g : OnePoint ℂ → ℝ} (hg : ∀ q, 0 ≤ g q)
    (p : OnePoint ℂ) : 0 ≤ sphericalBerezinTransform n g p := by
  rw [sphericalBerezinTransform_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
  exact integral_nonneg fun z ↦ mul_nonneg (hg z) (sphereBergmanKernelSq_nonneg n z p)

private lemma integrable_mul_sphereBergmanKernelSq {n : ℕ} {f : OnePoint ℂ → ℝ}
    (hf : Integrable (fun z : ℂ ↦ f (z : OnePoint ℂ)) ProbabilityTheory.complexCauchyMeasure)
    (p : OnePoint ℂ) :
    Integrable (fun z : ℂ ↦ f (z : OnePoint ℂ) * sphereBergmanKernelSq n (z : OnePoint ℂ) p)
      ProbabilityTheory.complexCauchyMeasure := by
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ sphereBergmanKernelSq n (z : OnePoint ℂ) p)
      ProbabilityTheory.complexCauchyMeasure :=
    (Continuous.comp (continuous_sphereBergmanKernelSq n)
      (OnePoint.continuous_coe.prodMk continuous_const)).aestronglyMeasurable
  exact (hf.norm.const_mul ((n : ℝ) ^ 2)).mono' (hf.aestronglyMeasurable.mul hmeas)
    (ae_of_all _ fun z ↦ by
      simp only [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sphereBergmanKernelSq_nonneg n z p)]
      rw [mul_comm ((n : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left (sphereBergmanKernelSq_le n z p) (abs_nonneg _))

/-- Monotonicity of `Complex.sphericalBerezinTransform` on integrable observables. -/
theorem sphericalBerezinTransform_mono (n : ℕ) {f g : OnePoint ℂ → ℝ}
    (hf : Integrable (fun z : ℂ ↦ f (z : OnePoint ℂ)) ProbabilityTheory.complexCauchyMeasure)
    (hg : Integrable (fun z : ℂ ↦ g (z : OnePoint ℂ)) ProbabilityTheory.complexCauchyMeasure)
    (hfg : ∀ q, f q ≤ g q) (p : OnePoint ℂ) :
    sphericalBerezinTransform n f p ≤ sphericalBerezinTransform n g p := by
  rw [sphericalBerezinTransform_apply, sphericalBerezinTransform_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine integral_mono (integrable_mul_sphereBergmanKernelSq hf p)
    (integrable_mul_sphereBergmanKernelSq hg p) fun z ↦ ?_
  exact mul_le_mul_of_nonneg_right (hfg z) (sphereBergmanKernelSq_nonneg n z p)

/-- Concrete $n = 2$ non-vacuity witness for the complex spherical ensemble, Bergman kernel,
and Berezin transform. -/
theorem exists_complexSphericalEnsemble_witness :
    ProbabilityTheory.IsComplexSphericalPair 2 (ProbabilityTheory.complexSphericalPairMeasure 2)
        Prod.fst Prod.snd ∧
      (∀ z : ℂ, ∀ᵐ p ∂ProbabilityTheory.complexSphericalPairMeasure 2,
        (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - p.1 * p.2⁻¹).det ≠ 0) ∧
      ‖sphericalBergmanKernel 2 0 1‖ ^ 2 = 2 ∧
      sphericalBerezinTransform 2 (fun _ ↦ 1) ∞ = 1 := by
  refine ⟨ProbabilityTheory.isComplexSphericalPair_prod 2,
    fun z ↦ (ProbabilityTheory.isComplexSphericalPair_prod 2).ae_det_sub_smul_ne_zero z, ?_,
    sphericalBerezinTransform_const_one (by norm_num) ∞⟩
  rw [norm_sphericalBergmanKernel_sq_eq, chordalDist_zero_one]
  norm_num

end Complex
