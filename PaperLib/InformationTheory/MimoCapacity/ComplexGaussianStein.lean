module

public import PaperLib.InformationTheory.MimoCapacity.ComplexGaussianMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Real-Gaussian Coordinates, Weichselberger Pushforwards, and Matrix Inversion Calculus

This module connects standard proper complex Gaussian vectors and multi-user Weichselberger
channel samples to finite products of real standard Gaussian coordinates `(X + i Y) / √2`,
establishes Fréchet and scalar differentiation rules and `C^m` smoothness for matrix inversion
`x ↦ (B x)⁻¹`, and records a concrete `Fin 2` witness.

## Main declarations

* `InformationTheory.complexGaussianRealPi`, `InformationTheory.complexGaussianRealPi_def`, and
  `InformationTheory.isProbabilityMeasure_complexGaussianRealPi`: product of independent real
  standard Gaussian laws `N(0, 1)` indexed by `ι × Bool`.
* `InformationTheory.realPairToComplex`, `InformationTheory.realPairToComplex_apply`,
  `InformationTheory.realPairToComplex_re`, `InformationTheory.realPairToComplex_im`,
  `InformationTheory.realPairToComplex_zero`, `InformationTheory.realPairToComplex_add`,
  `InformationTheory.realPairToComplex_sub`, `InformationTheory.realPairToComplex_neg`,
  `InformationTheory.realPairToComplex_smul`, `InformationTheory.continuous_realPairToComplex`,
  `InformationTheory.measurable_realPairToComplex`, `InformationTheory.realPairToComplexCLM`,
  `InformationTheory.coe_realPairToComplexCLM`, `InformationTheory.realPairToComplexCLM_apply`,
  and `InformationTheory.map_realPairToComplex_eq_standardComplexGaussianVectorMeasure`:
  real-Gaussian coordinate map `(X + i Y) / √2`, continuous `ℝ`-linear map, and pushforward
  identity to `ProbabilityTheory.standardComplexGaussianVectorMeasure`.
* `InformationTheory.realToWeichselberger`, `InformationTheory.realToWeichselberger_apply`,
  `InformationTheory.realToWeichselberger_zero`, `InformationTheory.realToWeichselberger_add`,
  `InformationTheory.realToWeichselberger_sub`, `InformationTheory.realToWeichselberger_neg`,
  `InformationTheory.realToWeichselberger_smul`,
  `InformationTheory.continuous_realToWeichselberger`,
  `InformationTheory.measurable_realToWeichselberger`, and
  `InformationTheory.map_realToWeichselberger_eq`: flat real-Gaussian coordinate representation
  for multi-user Weichselberger channel matrices and pushforward identity to `Measure.pi` of
  `ProbabilityTheory.standardComplexGaussianMatrixMeasure`.
* `InformationTheory.hasFDerivAt_matrix_inv`, `InformationTheory.fderiv_matrix_inv_apply`,
  `InformationTheory.hasDerivAt_matrix_inv`, `InformationTheory.deriv_matrix_inv`, and
  `InformationTheory.contDiff_matrix_inv`: Fréchet derivative, pointwise Fréchet evaluation,
  scalar derivative, and `C^m` smoothness rules for matrix inversion `x ↦ (B x)⁻¹`.
* `InformationTheory.exists_complexGaussianStein_witness`: concrete `Fin 2` witness verifying the
  real-coordinate Gaussian pushforwards, positive-definite resolvent invertibility, matrix
  inversion derivative, and smoothness.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix

namespace InformationTheory

/-! ### 1. Real-Gaussian coordinate representation of standard complex Gaussian vectors -/

/-- Product of independent real standard Gaussian laws `N(0, 1)` indexed by `ι × Bool`, where
`false` and `true` encode the real and imaginary parts before scaling by `(√2)⁻¹`. -/
def complexGaussianRealPi (ι : Type*) [Fintype ι] : Measure (ι × Bool → ℝ) :=
  Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1

/-- Definitional unfolding lemma for `InformationTheory.complexGaussianRealPi`. -/
theorem complexGaussianRealPi_def (ι : Type*) [Fintype ι] :
    complexGaussianRealPi ι = Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1 := rfl

/-- `complexGaussianRealPi ι` is a probability measure. -/
instance isProbabilityMeasure_complexGaussianRealPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (complexGaussianRealPi ι) := by
  rw [complexGaussianRealPi_def]
  infer_instance

/-- Map a real coordinate family `x : ι × Bool → ℝ` to a complex vector via
`i ↦ (x (i, false) + I * x (i, true)) / √2`. -/
def realPairToComplex {ι : Type*} (x : ι × Bool → ℝ) (i : ι) : ℂ :=
  ((x (i, false) + Complex.I * x (i, true)) / Real.sqrt 2 : ℂ)

/-- Definitional unfolding lemma for `InformationTheory.realPairToComplex`. -/
theorem realPairToComplex_apply {ι : Type*} (x : ι × Bool → ℝ) (i : ι) :
    realPairToComplex x i = ((x (i, false) + Complex.I * x (i, true)) / Real.sqrt 2 : ℂ) := rfl

/-- Real part of `realPairToComplex x i`. -/
@[simp]
theorem realPairToComplex_re {ι : Type*} (x : ι × Bool → ℝ) (i : ι) :
    (realPairToComplex x i).re = x (i, false) / Real.sqrt 2 := by
  simp [realPairToComplex_apply]

/-- Imaginary part of `realPairToComplex x i`. -/
@[simp]
theorem realPairToComplex_im {ι : Type*} (x : ι × Bool → ℝ) (i : ι) :
    (realPairToComplex x i).im = x (i, true) / Real.sqrt 2 := by
  simp [realPairToComplex_apply]

/-- `realPairToComplex` maps `0` to `0`. -/
@[simp]
theorem realPairToComplex_zero {ι : Type*} :
    realPairToComplex (0 : ι × Bool → ℝ) = 0 := by
  funext i
  apply Complex.ext <;> simp

/-- `realPairToComplex` preserves addition. -/
@[simp]
theorem realPairToComplex_add {ι : Type*} (x y : ι × Bool → ℝ) :
    realPairToComplex (x + y) = realPairToComplex x + realPairToComplex y := by
  funext i
  apply Complex.ext <;> simp [add_div]

/-- `realPairToComplex` preserves subtraction. -/
@[simp]
theorem realPairToComplex_sub {ι : Type*} (x y : ι × Bool → ℝ) :
    realPairToComplex (x - y) = realPairToComplex x - realPairToComplex y := by
  funext i
  apply Complex.ext <;> simp [sub_div]

/-- `realPairToComplex` preserves negation. -/
@[simp]
theorem realPairToComplex_neg {ι : Type*} (x : ι × Bool → ℝ) :
    realPairToComplex (-x) = -realPairToComplex x := by
  funext i
  apply Complex.ext <;> simp [neg_div]

/-- `realPairToComplex` preserves real scalar multiplication. -/
@[simp]
theorem realPairToComplex_smul {ι : Type*} (c : ℝ) (x : ι × Bool → ℝ) :
    realPairToComplex (c • x) = c • realPairToComplex x := by
  funext i
  apply Complex.ext <;> simp [mul_div_assoc]

/-- `realPairToComplex` is continuous. -/
@[fun_prop]
theorem continuous_realPairToComplex {ι : Type*} : Continuous (realPairToComplex (ι := ι)) := by
  refine continuous_pi fun i ↦ ?_
  simp only [realPairToComplex_apply]
  fun_prop

/-- `realPairToComplex` is measurable. -/
@[fun_prop]
theorem measurable_realPairToComplex {ι : Type*} : Measurable (realPairToComplex (ι := ι)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [realPairToComplex_apply]
  fun_prop

/-- Continuous `ℝ`-linear map sending `x : ι × Bool → ℝ` to `realPairToComplex x : ι → ℂ`. -/
def realPairToComplexCLM (ι : Type*) : (ι × Bool → ℝ) →L[ℝ] (ι → ℂ) :=
  { toFun := realPairToComplex
    map_add' := realPairToComplex_add
    map_smul' := realPairToComplex_smul
    cont := continuous_realPairToComplex }

/-- Coercion of `realPairToComplexCLM ι` to a function equals `realPairToComplex`. -/
@[simp]
theorem coe_realPairToComplexCLM (ι : Type*) :
    ⇑(realPairToComplexCLM ι) = realPairToComplex := rfl

/-- Pointwise evaluation of `realPairToComplexCLM ι`. -/
theorem realPairToComplexCLM_apply (ι : Type*) (x : ι × Bool → ℝ) :
    realPairToComplexCLM ι x = realPairToComplex x := rfl

private lemma strongDual_complex_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → ℂ)) (z : ι → ℂ) :
    L z = ∑ i : ι,
      (L (Pi.single i (1 : ℂ) : ι → ℂ) * (z i).re +
        L (Pi.single i Complex.I : ι → ℂ) * (z i).im) := by
  have hz : z = ∑ i : ι,
      ((z i).re • (Pi.single i (1 : ℂ) : ι → ℂ) +
        (z i).im • (Pi.single i Complex.I : ι → ℂ)) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Complex.re_add_im]
    · intro x _ hxj
      simp [hxj.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  conv_lhs => rw [hz]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, mul_comm]

/-- Pushing `complexGaussianRealPi ι` forward along `realPairToComplex` yields
`ProbabilityTheory.standardComplexGaussianVectorMeasure ι`. -/
theorem map_realPairToComplex_eq_standardComplexGaussianVectorMeasure
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (complexGaussianRealPi ι).map realPairToComplex =
      ProbabilityTheory.standardComplexGaussianVectorMeasure ι := by
  apply Measure.ext_of_charFunDual
  ext L
  let a : ι → ℝ := fun i ↦ L (Pi.single i (1 : ℂ) : ι → ℂ)
  let b : ι → ℝ := fun i ↦ L (Pi.single i Complex.I : ι → ℂ)
  let c : ι × Bool → ℝ := fun p ↦ Bool.rec (a p.1) (b p.1) p.2 / Real.sqrt 2
  have hL_real (x : ι × Bool → ℝ) :
      L (realPairToComplex x) = ∑ p : ι × Bool, c p * x p := by
    rw [strongDual_complex_pi_apply L (realPairToComplex x)]
    simp only [realPairToComplex_re, realPairToComplex_im, Fintype.sum_prod_type,
      Fintype.sum_bool, c, a, b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h_lhs :
      charFunDual ((complexGaussianRealPi ι).map realPairToComplex) L =
        Complex.exp (-((∑ i : ι, (a i ^ 2 + b i ^ 2)) / 4 : ℝ)) := by
    rw [charFunDual_apply, integral_map measurable_realPairToComplex.aemeasurable
      (by fun_prop), complexGaussianRealPi_def]
    simp_rw [hL_real, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [integral_fintype_prod_eq_prod
      (f := fun p (y : ℝ) ↦ Complex.exp ((c p * y : ℝ) * Complex.I))]
    simp_rw [Complex.ofReal_mul, ← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub, ← Complex.exp_sum]
    congr 1
    rw [← Complex.ofReal_neg]
    norm_cast
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, c]
    have hterm_c (i : ι) :
        -((b i / Real.sqrt 2) ^ 2 / 2) + -((a i / Real.sqrt 2) ^ 2 / 2) =
          -((a i ^ 2 + b i ^ 2) / 4) := by
      rw [div_pow, div_pow, Real.sq_sqrt zero_le_two]
      ring
    simp_rw [hterm_c, Finset.sum_neg_distrib]
    rw [← Finset.sum_div]
  have h_rhs :
      charFunDual (ProbabilityTheory.standardComplexGaussianVectorMeasure ι) L =
        Complex.exp (-((∑ i : ι, (a i ^ 2 + b i ^ 2)) / 4 : ℝ)) := by
    rw [ProbabilityTheory.standardComplexGaussianVectorMeasure_def,
      TauCeti.Probability.properComplexGaussianMeasure_def,
      show ⇑(TauCeti.complexToRealEuclidean ι).symm =
        (TauCeti.complexToRealEuclidean ι).symm.toContinuousLinearMap from rfl,
      charFunDual_map, map_zero]
    let M : StrongDual ℝ (EuclideanSpace ℝ (ι ⊕ ι)) :=
      L.comp (TauCeti.complexToRealEuclidean ι).symm.toContinuousLinearMap
    let t : EuclideanSpace ℝ (ι ⊕ ι) := (InnerProductSpace.toDual ℝ _).symm M
    rw [← charFun_toDual_symm_eq_charFunDual]
    change charFun (multivariateGaussian 0
      (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ))) t = _
    have hS : (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)).PosSemidef :=
      (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff 1).2
        Matrix.PosSemidef.one
    rw [charFun_multivariateGaussian hS t]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have ht_inl (i : ι) : t (Sum.inl i) = a i := by
      have h1 : t (Sum.inl i) = inner ℝ (EuclideanSpace.single (Sum.inl i) (1 : ℝ)) t := by
        simp [EuclideanSpace.inner_single_left]
      rw [h1, real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp only [M, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, a]
      congr 1
      ext j
      by_cases hij : j = i <;>
        simp [TauCeti.complexToRealEuclidean_symm_apply, hij]
    have ht_inr (i : ι) : t (Sum.inr i) = b i := by
      have h1 : t (Sum.inr i) = inner ℝ (EuclideanSpace.single (Sum.inr i) (1 : ℝ)) t := by
        simp [EuclideanSpace.inner_single_left]
      rw [h1, real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp only [M, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, b]
      congr 1
      ext j
      by_cases hij : j = i <;>
        simp [TauCeti.complexToRealEuclidean_symm_apply, hij]
    have hquad :
        t.ofLp ⬝ᵥ (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) *ᵥ
            t.ofLp =
          (∑ i : ι, (a i ^ 2 + b i ^ 2)) / 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
        Matrix.one_apply, apply_ite Complex.re, apply_ite Complex.im,
        Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
        ite_self, neg_zero, zero_div, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        ite_div, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ht_inl, ht_inr]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hquad]
    congr 1
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, div_div]
    norm_num
  rw [h_lhs, h_rhs]

/-! ### 2. Real-Gaussian coordinate representation of multi-user Weichselberger channels -/

/-- Map a flat real standard-Gaussian coordinate vector indexed by
`((k : Fin K) × Fin N × Fin (n k)) × Bool` to a multi-user Weichselberger sample. -/
def realToWeichselberger (K N : ℕ) (n : Fin K → ℕ)
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ) :
    ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℂ :=
  fun k ↦ Matrix.of fun i j ↦ realPairToComplex x ⟨k, i, j⟩

/-- Entrywise evaluation of `realToWeichselberger`. -/
@[simp]
theorem realToWeichselberger_apply (K N : ℕ) (n : Fin K → ℕ)
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ)
    (k : Fin K) (i : Fin N) (j : Fin (n k)) :
    realToWeichselberger K N n x k i j = realPairToComplex x ⟨k, i, j⟩ := rfl

/-- `realToWeichselberger` maps `0` to `0`. -/
@[simp]
theorem realToWeichselberger_zero (K N : ℕ) (n : Fin K → ℕ) :
    realToWeichselberger K N n 0 = 0 := by
  ext k i j
  simp

/-- `realToWeichselberger` preserves addition. -/
@[simp]
theorem realToWeichselberger_add (K N : ℕ) (n : Fin K → ℕ)
    (x y : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ) :
    realToWeichselberger K N n (x + y) =
      realToWeichselberger K N n x + realToWeichselberger K N n y := by
  ext k i j
  simp

/-- `realToWeichselberger` preserves subtraction. -/
@[simp]
theorem realToWeichselberger_sub (K N : ℕ) (n : Fin K → ℕ)
    (x y : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ) :
    realToWeichselberger K N n (x - y) =
      realToWeichselberger K N n x - realToWeichselberger K N n y := by
  ext k i j
  simp

/-- `realToWeichselberger` preserves negation. -/
@[simp]
theorem realToWeichselberger_neg (K N : ℕ) (n : Fin K → ℕ)
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ) :
    realToWeichselberger K N n (-x) = -realToWeichselberger K N n x := by
  ext k i j
  simp

/-- `realToWeichselberger` preserves real scalar multiplication. -/
@[simp]
theorem realToWeichselberger_smul (K N : ℕ) (n : Fin K → ℕ) (c : ℝ)
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ) :
    realToWeichselberger K N n (c • x) = c • realToWeichselberger K N n x := by
  ext k i j
  simp

/-- `realToWeichselberger K N n` is continuous. -/
@[fun_prop]
theorem continuous_realToWeichselberger (K N : ℕ) (n : Fin K → ℕ) :
    Continuous (realToWeichselberger K N n) := by
  refine continuous_pi fun k ↦ continuous_matrix fun i j ↦ ?_
  exact (continuous_apply (⟨k, i, j⟩ : (k : Fin K) × Fin N × Fin (n k))).comp
    continuous_realPairToComplex

/-- `realToWeichselberger K N n` is measurable. -/
@[fun_prop]
theorem measurable_realToWeichselberger (K N : ℕ) (n : Fin K → ℕ) :
    Measurable (realToWeichselberger K N n) := by
  refine measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun j ↦ ?_
  exact (measurable_pi_apply (⟨k, i, j⟩ : (k : Fin K) × Fin N × Fin (n k))).comp
    measurable_realPairToComplex

private lemma map_realPairToComplexMatrix_eq (r c : Type*) [Fintype r] [Fintype c]
    [DecidableEq r] :
    (complexGaussianRealPi (r × c)).map
        (fun x ↦ Matrix.of fun i j ↦ realPairToComplex x (i, j)) =
      ProbabilityTheory.standardComplexGaussianMatrixMeasure r c := by
  classical
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let f : (r × c) × Bool → c := fun p ↦ p.1.2
  let e : ∀ j : c, {p : (r × c) × Bool // f p = j} ≃ (r × Bool) := fun j ↦
    { toFun := fun p ↦ (p.1.1.1, p.1.2)
      invFun := fun q ↦ ⟨((q.1, j), q.2), rfl⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, rfl⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let g : ∀ j : c, (∀ _ : {p : (r × c) × Bool // f p = j}, ℝ) → (r → ℂ) :=
    fun j y ↦ realPairToComplex (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (e j) y)
  have hg : ∀ j : c, MeasurePreserving (g j)
      (Measure.pi fun _ : {p : (r × c) × Bool // f p = j} ↦ γ)
      (ProbabilityTheory.standardComplexGaussianVectorMeasure r) := by
    intro j
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (e j))
        (Measure.pi fun _ : {p : (r × c) × Bool // f p = j} ↦ γ)
        (Measure.pi fun _ : r × Bool ↦ γ) :=
      measurePreserving_piCongrLeft (fun _ ↦ γ) (e j)
    have h2 : MeasurePreserving (realPairToComplex (ι := r))
        (Measure.pi fun _ : r × Bool ↦ γ)
        (ProbabilityTheory.standardComplexGaussianVectorMeasure r) :=
      ⟨measurable_realPairToComplex,
        map_realPairToComplex_eq_standardComplexGaussianVectorMeasure r⟩
    exact h2.comp h1
  have hcols : MeasurePreserving (fun (x : (r × c) × Bool → ℝ) (j : c) ↦ g j (fun p ↦ x p))
      (complexGaussianRealPi (r × c))
      (Measure.pi fun _ : c ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure r) :=
    TauCeti.measurePreserving_pi_fiberwise f (fun _ ↦ γ)
      (fun _ ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure r) hg
  have hmat_meas : Measurable (fun cols : c → r → ℂ ↦ Matrix.of fun i j ↦ cols j i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply i).comp (measurable_pi_apply j)
  rw [ProbabilityTheory.standardComplexGaussianMatrixMeasure_def, ← hcols.map_eq,
    Measure.map_map hmat_meas hcols.measurable]
  rfl

/-- Pushing `complexGaussianRealPi ((k : Fin K) × Fin N × Fin (n k))` forward along
`realToWeichselberger K N n` yields the product of `standardComplexGaussianMatrixMeasure` across
users. -/
theorem map_realToWeichselberger_eq (K N : ℕ) (n : Fin K → ℕ) :
    (complexGaussianRealPi ((k : Fin K) × Fin N × Fin (n k))).map
        (realToWeichselberger K N n) =
      Measure.pi fun k : Fin K ↦
        ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k)) := by
  classical
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let ι := (k : Fin K) × Fin N × Fin (n k)
  let f : ι × Bool → Fin K := fun p ↦ p.1.1
  let e : ∀ k : Fin K, {p : ι × Bool // f p = k} ≃ ((Fin N × Fin (n k)) × Bool) := fun k ↦
    { toFun := fun p ↦ ((p.1.1.2.1, Fin.cast (congrArg n p.2) p.1.1.2.2), p.1.2)
      invFun := fun q ↦ ⟨(⟨k, q.1.1, q.1.2⟩, q.2), rfl⟩
      left_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, rfl⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let g : ∀ k : Fin K, (∀ _ : {p : ι × Bool // f p = k}, ℝ) → Matrix (Fin N) (Fin (n k)) ℂ :=
    fun k y ↦ Matrix.of fun i j ↦
      realPairToComplex (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (e k) y) (i, j)
  have hg : ∀ k : Fin K, MeasurePreserving (g k)
      (Measure.pi fun _ : {p : ι × Bool // f p = k} ↦ γ)
      (ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) := by
    intro k
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (e k))
        (Measure.pi fun _ : {p : ι × Bool // f p = k} ↦ γ)
        (Measure.pi fun _ : (Fin N × Fin (n k)) × Bool ↦ γ) :=
      measurePreserving_piCongrLeft (fun _ ↦ γ) (e k)
    have h2 : MeasurePreserving
        (fun x : (Fin N × Fin (n k)) × Bool → ℝ ↦
          Matrix.of fun i j ↦ realPairToComplex x (i, j))
        (Measure.pi fun _ : (Fin N × Fin (n k)) × Bool ↦ γ)
        (ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) := by
      refine ⟨?_, map_realPairToComplexMatrix_eq (Fin N) (Fin (n k))⟩
      exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply (i, j)).comp measurable_realPairToComplex
    exact h2.comp h1
  have hmp : MeasurePreserving (fun (x : ι × Bool → ℝ) (k : Fin K) ↦ g k (fun p ↦ x p))
      (complexGaussianRealPi ι)
      (Measure.pi fun k : Fin K ↦
        ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) :=
    TauCeti.measurePreserving_pi_fiberwise f (fun _ ↦ γ)
      (fun k ↦ ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) hg
  rw [← hmp.map_eq]
  rfl

/-! ### 3. Fréchet, scalar, and smooth calculus for matrix inversion -/

section MatrixInversion

open scoped Matrix.Norms.L2Operator

/-- Section-local `NormedAlgebra 𝕜 (Matrix n n ℂ)` instance for L2 operator norm calculus. -/
local instance instMatrixComplexNormedAlgebra {𝕜 n : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [Fintype n] [DecidableEq n] :
    NormedAlgebra 𝕜 (Matrix n n ℂ) where
  __ := (inferInstance : Algebra 𝕜 (Matrix n n ℂ))
  norm_smul_le r A := by
    rw [← algebraMap_smul ℂ r A]
    exact (norm_smul_le _ _).trans_eq (by rw [norm_algebraMap'])

/-- Section-local `NormedSpace 𝕜 (Matrix n n ℂ)` instance for L2 operator norm calculus. -/
local instance instMatrixComplexNormedSpace {𝕜 n : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [Fintype n] [DecidableEq n] :
    NormedSpace 𝕜 (Matrix n n ℂ) :=
  instMatrixComplexNormedAlgebra.toNormedSpace

/-- **Fréchet derivative of matrix inversion.** If `B : E → Matrix n n ℂ` has Fréchet derivative
`B'` at `x` and `B x` is invertible (`IsUnit (B x)`), then `y ↦ (B y)⁻¹` has Fréchet
derivative `v ↦ -((B x)⁻¹ * B' v * (B x)⁻¹)` at `x`. -/
theorem hasFDerivAt_matrix_inv {𝕜 E n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Fintype n] [DecidableEq n]
    {B : E → Matrix n n ℂ} {B' : E →L[𝕜] Matrix n n ℂ} {x : E}
    (hB : HasFDerivAt B B' x) (hunit : IsUnit (B x)) :
    HasFDerivAt (fun y ↦ (B y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n ℂ) (B x)⁻¹ (B x)⁻¹).comp B') x := by
  obtain ⟨u, hu⟩ := hunit
  have hinv_eq : (fun y ↦ (B y)⁻¹) = Ring.inverse ∘ B :=
    funext fun y ↦ Matrix.nonsing_inv_eq_ringInverse (B y)
  have hinv_u : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = (B x)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hri := (hu ▸ hasFDerivAt_ringInverse (𝕜 := 𝕜) u :
    HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n ℂ) ↑u⁻¹ ↑u⁻¹) (B x)).comp x hB
  simpa only [← hinv_eq, hinv_u] using hri

/-- Pointwise evaluation of the Fréchet derivative of matrix inversion `y ↦ (B y)⁻¹` along a
tangent vector `v`. -/
theorem fderiv_matrix_inv_apply {𝕜 E n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Fintype n] [DecidableEq n]
    {B : E → Matrix n n ℂ} {x : E}
    (hB : DifferentiableAt 𝕜 B x) (hunit : IsUnit (B x)) (v : E) :
    fderiv 𝕜 (fun y ↦ (B y)⁻¹) x v = -((B x)⁻¹ * fderiv 𝕜 B x v * (B x)⁻¹) := by
  rw [(hasFDerivAt_matrix_inv hB.hasFDerivAt hunit).fderiv]
  simp [ContinuousLinearMap.mulLeftRight_apply]

/-- **Scalar derivative of matrix inversion.** If `B : 𝕜 → Matrix n n ℂ` has derivative `B'` at
`x` and `B x` is invertible (`IsUnit (B x)`), then `y ↦ (B y)⁻¹` has derivative
`-(B x)⁻¹ * B' * (B x)⁻¹` at `x`. -/
theorem hasDerivAt_matrix_inv {𝕜 n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [Fintype n] [DecidableEq n]
    {B : 𝕜 → Matrix n n ℂ} {B' : Matrix n n ℂ} {x : 𝕜}
    (hB : HasDerivAt B B' x) (hunit : IsUnit (B x)) :
    HasDerivAt (fun y ↦ (B y)⁻¹) (-((B x)⁻¹ * B' * (B x)⁻¹)) x := by
  refine (hasFDerivAt_matrix_inv hB hunit).hasDerivAt.congr_deriv ?_
  simp [ContinuousLinearMap.mulLeftRight_apply]

/-- Explicit formula for `deriv (fun y ↦ (B y)⁻¹) x` when `B : 𝕜 → Matrix n n ℂ` is
differentiable at `x` and `B x` is invertible. -/
theorem deriv_matrix_inv {𝕜 n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [Fintype n] [DecidableEq n]
    {B : 𝕜 → Matrix n n ℂ} {x : 𝕜}
    (hB : DifferentiableAt 𝕜 B x) (hunit : IsUnit (B x)) :
    deriv (fun y ↦ (B y)⁻¹) x = -((B x)⁻¹ * deriv B x * (B x)⁻¹) :=
  (hasDerivAt_matrix_inv hB.hasDerivAt hunit).deriv

/-- **$C^m$ regularity of matrix inversion.** If `B : E → Matrix n n ℂ` is `C^m` and `B x` is
invertible for every `x`, then `x ↦ (B x)⁻¹` is `C^m`. -/
theorem contDiff_matrix_inv {𝕜 E n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Fintype n] [DecidableEq n] {m : WithTop ℕ∞}
    {B : E → Matrix n n ℂ} (hB : ContDiff 𝕜 m B) (hunit : ∀ x, IsUnit (B x)) :
    ContDiff 𝕜 m (fun x ↦ (B x)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨u, hu⟩ := hunit x
  have hinv_eq : (fun y ↦ (B y)⁻¹) = Ring.inverse ∘ B :=
    funext fun y ↦ Matrix.nonsing_inv_eq_ringInverse (B y)
  rw [hinv_eq]
  exact (hu ▸ contDiffAt_ringInverse (n := m) 𝕜 u).comp x hB.contDiffAt

/-! ### 4. Concrete `Fin 2` witness -/

/-- Concrete `Fin 2` witness verifying the real-coordinate Gaussian pushforwards,
positive-definite resolvent invertibility, matrix inversion derivative, and `C^∞` smoothness. -/
theorem exists_complexGaussianStein_witness :
    Nontrivial (Fin 2) ∧
      (complexGaussianRealPi (Fin 2)).map (realPairToComplex (ι := Fin 2)) =
        ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin 2) ∧
      (complexGaussianRealPi ((k : Fin 2) × Fin 2 × Fin (![1, 2] k))).map
          (realToWeichselberger 2 2 ![1, 2]) =
        (Measure.pi fun k : Fin 2 ↦
          ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin 2) (Fin (![1, 2] k))) ∧
      let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
      (1 + M).PosDef ∧
        HasDerivAt (fun t : ℝ ↦ (1 + M + (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹)
          (-((1 + M)⁻¹ * (1 + M)⁻¹)) 0 ∧
        ContDiff ℝ ⊤ (fun t : ℝ ↦
          (1 + M + ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹) := by
  refine ⟨⟨0, 1, by decide⟩,
    map_realPairToComplex_eq_standardComplexGaussianVectorMeasure (Fin 2),
    map_realToWeichselberger_eq 2 2 ![1, 2], ?_⟩
  set U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![Complex.I, 0]]
  set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
  have hM_eq : M = U * Uᴴ := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [M, U, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hM : M.PosSemidef := hM_eq ▸ Matrix.posSemidef_self_mul_conjTranspose U
  have h1M : (1 + M).PosDef := hM.one_add_posDef
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ (1 + M + (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹)
        (-((1 + M)⁻¹ * (1 + M)⁻¹)) 0 := by
    have hB : HasDerivAt (fun t : ℝ ↦ 1 + M + (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 := by
      rw [show (fun t : ℝ ↦ 1 + M + (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          fun t : ℝ ↦ 1 + M + t • (1 : Matrix (Fin 2) (Fin 2) ℂ) from
        funext fun t ↦ by ext i j; simp [Complex.real_smul]]
      simpa only [one_smul] using!
        ((hasDerivAt_id (0 : ℝ)).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).const_add (1 + M)
    have hinv := hasDerivAt_matrix_inv hB (by simpa using h1M.isUnit)
    simpa only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_one] using hinv
  have hsmooth :
      ContDiff ℝ ⊤ (fun t : ℝ ↦
        (1 + M + ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹) := by
    have hC : ContDiff ℝ ⊤
        (fun t : ℝ ↦ 1 + M + ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [show (fun t : ℝ ↦ 1 + M + ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          fun t : ℝ ↦ 1 + M + (t ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) from
        funext fun t ↦ by ext i j; simp [Complex.real_smul]]
      exact contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const)
    refine contDiff_matrix_inv hC fun t ↦ ?_
    have hpsd : (M + ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
      hM.add (Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.2 (sq_nonneg t)))
    have hpd : (1 + (M + ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).PosDef :=
      hpsd.one_add_posDef
    simpa only [add_assoc] using hpd.isUnit
  exact ⟨h1M, hderiv, hsmooth⟩

end MatrixInversion

end InformationTheory
