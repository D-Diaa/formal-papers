/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.RicianFixedPoint
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Rician MIMO Channel Model and Fixed-Dimension Deterministic-Equivalent Rate

Kronecker-correlated Rician MIMO channel matrix (`ProbabilityTheory.ricianChannelMatrix`),
log-determinant mutual information (`ProbabilityTheory.ricianLogDetCap`), i.i.d. complex random
matrix law (`ProbabilityTheory.iidComplexMatrix`), Bochner integrability, and the fixed-`r`,
large-`t` `O(t⁻¹)` deterministic-equivalent approximation rate proved strictly under standard Lean
axioms following J. Dumont, W. Hachem, S. Lasaulce, P. Loubaton, and J. Najim,
*IEEE Trans. Inf. Theory* 56(3), 1048–1069 (2010), on top of the resolvents and fixed-point
equations in `PaperLib.Probability.RandomMatrix.RicianFixedPoint`.

## Main declarations

* `ProbabilityTheory.ricianChannelMatrix`, `ProbabilityTheory.ricianLogDetCap`,
  `ProbabilityTheory.iidComplexMatrix`, `ProbabilityTheory.isProbabilityMeasure_iidComplexMatrix`
* `ProbabilityTheory.integrable_ricianLogDetCap_iid`,
  `ProbabilityTheory.integrable_ricianLogDetCap_stdComplexGaussian`
* `ProbabilityTheory.ricianErgodicCapacity_sub_detEquivalent_isBigO_iid`,
  `ProbabilityTheory.ricianErgodicCapacity_sub_detEquivalent_isBigO_stdComplexGaussian`
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder Topology

namespace ProbabilityTheory

private lemma coe_real_smul_matrix {a b : Type*} (c : ℝ) (M : Matrix a b ℂ) :
    (c : ℂ) • M = c • M := by
  ext i j; simp [Complex.real_smul]

private lemma ricianGamma_conjTranspose_eq_tildeGamma {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (noiseVar δ δ_tilde : ℝ) (B : Matrix m n ℂ)
    (D : Matrix m m ℂ) (D_tilde : Matrix n n ℂ) :
    ricianGamma noiseVar δ_tilde δ Bᴴ D_tilde D =
      ricianTildeGamma noiseVar δ δ_tilde B D D_tilde := by
  simp [ricianGamma_def, ricianTildeGamma_def, ricianPhi_def, ricianTildePhi_def]

private def frobSq {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) : ℝ :=
  (M * Mᴴ).trace.re

private lemma re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma frobSq_eq_sum {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    frobSq M = ∑ i : a, ∑ j : b, ‖M i j‖ ^ 2 := by
  unfold frobSq
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, re_mul_star_self]

private lemma frobSq_nonneg {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    0 ≤ frobSq M := by
  rw [frobSq_eq_sum]; positivity

private lemma abs_re_trace_mul_conjTranspose_le {a b : Type*} [Fintype a] [Fintype b]
    (X Y : Matrix a b ℂ) :
    |(X * Yᴴ).trace.re| ≤ Real.sqrt (frobSq X * frobSq Y) := by
  have hle : |(X * Yᴴ).trace.re| ≤ ∑ p : a × b, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
    rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Matrix.conjTranspose_apply]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : |(X * Yᴴ).trace.re| ^ 2 ≤ (∑ p : a × b, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hsumX : frobSq X = ∑ p : a × b, ‖X p.1 p.2‖ ^ 2 := by
    rw [frobSq_eq_sum, Fintype.sum_prod_type]
  have hsumY : frobSq Y = ∑ p : a × b, ‖Y p.1 p.2‖ ^ 2 := by
    rw [frobSq_eq_sum, Fintype.sum_prod_type]
  rw [hsumX, hsumY]
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : a × b ↦ ‖X p.1 p.2‖) (fun p : a × b ↦ ‖Y p.1 p.2‖))

private noncomputable def pSqrt {a : Type*} [Fintype a] (S : Matrix a a ℂ) : Matrix a a ℂ := by
  classical exact CFC.sqrt S

private lemma posSemidef_pSqrt {a : Type*} [Fintype a] (S : Matrix a a ℂ) :
    (pSqrt S).PosSemidef := by
  classical simpa [pSqrt] using Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)

private lemma pSqrt_conjTranspose {a : Type*} [Fintype a] (S : Matrix a a ℂ) :
    (pSqrt S)ᴴ = pSqrt S :=
  (posSemidef_pSqrt S).isHermitian.eq

private lemma pSqrt_mul_self {a : Type*} [Fintype a] {S : Matrix a a ℂ}
    (hS : S.PosSemidef) : pSqrt S * pSqrt S = S := by
  classical simpa [pSqrt] using CFC.sqrt_mul_sqrt_self S hS.nonneg

private lemma re_trace_mul_posSemidef_eq_frobSq {a : Type*} [Fintype a]
    {S T : Matrix a a ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (S * T).trace.re = frobSq (pSqrt S * pSqrt T) := by
  have htr : (S * T).trace = ((pSqrt S * pSqrt T) * (pSqrt S * pSqrt T)ᴴ).trace := by
    calc (S * T).trace
        = ((pSqrt S * pSqrt S) * (pSqrt T * pSqrt T)).trace := by
          rw [pSqrt_mul_self hS, pSqrt_mul_self hT]
      _ = (pSqrt S * (pSqrt S * (pSqrt T * pSqrt T))).trace := by rw [Matrix.mul_assoc]
      _ = ((pSqrt S * (pSqrt T * pSqrt T)) * pSqrt S).trace := Matrix.trace_mul_comm (pSqrt S) _
      _ = ((pSqrt S * pSqrt T) * (pSqrt S * pSqrt T)ᴴ).trace := by
          simp [Matrix.conjTranspose_mul, pSqrt_conjTranspose, Matrix.mul_assoc]
  rw [frobSq, htr]

private lemma re_trace_mul_posSemidef_nonneg {a : Type*} [Fintype a]
    {S T : Matrix a a ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    0 ≤ (S * T).trace.re := by
  rw [re_trace_mul_posSemidef_eq_frobSq hS hT]
  exact frobSq_nonneg _

private lemma re_trace_mul_posSemidef_le_of_le {a : Type*} [Fintype a]
    {S A B : Matrix a a ℂ} (hS : S.PosSemidef) (hAB : A ≤ B) :
    (S * A).trace.re ≤ (S * B).trace.re := by
  have hnn : 0 ≤ (S * (B - A)).trace.re :=
    re_trace_mul_posSemidef_nonneg hS (Matrix.le_iff.1 hAB)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

private lemma smul_one_inv_eq {a : Type*} [Fintype a] [DecidableEq a] {c : ℝ} (hc : c ≠ 0) :
    ((c : ℂ) • (1 : Matrix a a ℂ))⁻¹ = (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix a a ℂ)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul, mul_inv_cancel₀ hc,
    Complex.ofReal_one, one_smul]

open scoped MatrixOrder in
private lemma ricianGamma_le_inv_smul_one {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {noiseVar δ δ_tilde : ℝ} (hσ : 0 < noiseVar)
    (hδ : 0 ≤ δ) (hδt : 0 ≤ δ_tilde) (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {D_tilde : Matrix b b ℂ} (hDt : D_tilde.PosSemidef) :
    ricianGamma noiseVar δ δ_tilde B D D_tilde ≤
      (((noiseVar⁻¹ : ℝ) : ℂ) • (1 : Matrix a a ℂ)) := by
  have hA : ((noiseVar : ℂ) • (1 : Matrix a a ℂ)).PosDef := by
    rw [coe_real_smul_matrix]; exact Matrix.PosDef.one.smul hσ
  have hle : ((noiseVar : ℂ) • (1 : Matrix a a ℂ)) ≤
      ((noiseVar : ℂ) • (1 + (δ_tilde : ℂ) • D) + B * ricianTildePhi δ D_tilde * Bᴴ) := by
    rw [Matrix.le_iff]
    have hdiff : ((noiseVar : ℂ) • (1 + (δ_tilde : ℂ) • D) + B * ricianTildePhi δ D_tilde * Bᴴ) -
        (noiseVar : ℂ) • (1 : Matrix a a ℂ) =
        (noiseVar * δ_tilde) • D + B * ricianTildePhi δ D_tilde * Bᴴ := by
      ext i j; simp [Complex.real_smul]; ring
    rw [hdiff]
    exact (hD.smul (mul_nonneg hσ.le hδt)).add
      ((ricianTildePhi_posDef hδ hDt).posSemidef.mul_mul_conjTranspose_same B)
  rw [ricianGamma_def, ← smul_one_inv_eq hσ.ne']
  exact Matrix.PosDef.inv_le_inv hA hle

private lemma re_trace_mul_ofReal_smul {a : Type*} [Fintype a]
    (D M : Matrix a a ℂ) (c : ℝ) :
    (D * ((c : ℂ) • M)).trace.re = c * (D * M).trace.re := by
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma re_trace_mul_ricianGamma_le {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {noiseVar δ δ_tilde : ℝ} (hσ : 0 < noiseVar)
    (hδ : 0 ≤ δ) (hδt : 0 ≤ δ_tilde) (B : Matrix a b ℂ) {D : Matrix a a ℂ} (hD : D.PosSemidef)
    {D_tilde : Matrix b b ℂ} (hDt : D_tilde.PosSemidef) :
    (D * ricianGamma noiseVar δ δ_tilde B D D_tilde).trace.re ≤ noiseVar⁻¹ * D.trace.re := by
  have h := re_trace_mul_posSemidef_le_of_le hD (ricianGamma_le_inv_smul_one hσ hδ hδt B hD hDt)
  rwa [re_trace_mul_ofReal_smul, Matrix.mul_one] at h

section AsymptoticDeterministicEquivalent

/-- Rician MIMO channel matrix `B + t⁻¹/² D¹/² X D̃¹/²` with deterministic line-of-sight
component `B`, diagonal correlation profiles `d` and `d_tilde`, and random matrix `X`. -/
noncomputable def ricianChannelMatrix {r t : ℕ} (B : Matrix (Fin r) (Fin t) ℂ) (d : Fin r → ℝ)
    (d_tilde : Fin t → ℝ) (X : Matrix (Fin r) (Fin t) ℂ) : Matrix (Fin r) (Fin t) ℂ :=
  B + (((Real.sqrt (t : ℝ))⁻¹ : ℝ) : ℂ) •
    (Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) * X *
      Matrix.diagonal (fun j ↦ (Real.sqrt (d_tilde j) : ℂ)))

/-- Definitional unfolding of `ProbabilityTheory.ricianChannelMatrix`. -/
theorem ricianChannelMatrix_def {r t : ℕ} (B : Matrix (Fin r) (Fin t) ℂ) (d : Fin r → ℝ)
    (d_tilde : Fin t → ℝ) (X : Matrix (Fin r) (Fin t) ℂ) :
    ricianChannelMatrix B d d_tilde X = B + (((Real.sqrt (t : ℝ))⁻¹ : ℝ) : ℂ) •
      (Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) * X *
        Matrix.diagonal (fun j ↦ (Real.sqrt (d_tilde j) : ℂ))) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.ricianChannelMatrix`. -/
@[simp]
theorem ricianChannelMatrix_apply {r t : ℕ} (B : Matrix (Fin r) (Fin t) ℂ) (d : Fin r → ℝ)
    (d_tilde : Fin t → ℝ) (X : Matrix (Fin r) (Fin t) ℂ) (i : Fin r) (j : Fin t) :
    ricianChannelMatrix B d d_tilde X i j =
      B i j + (((Real.sqrt (t : ℝ))⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (d i) : ℂ) * X i j * (Real.sqrt (d_tilde j) : ℂ)) := by
  simp [ricianChannelMatrix_def]

/-- Log-determinant mutual information `log det(I + σ⁻² S Sᴴ)` at noise variance `noiseVar`. -/
noncomputable def ricianLogDetCap {r t : ℕ} (noiseVar : ℝ)
    (S : Matrix (Fin r) (Fin t) ℂ) : ℝ :=
  Real.log ((1 + ((noiseVar⁻¹ : ℝ) : ℂ) • (S * Sᴴ)).det.re)

/-- Definitional unfolding of `ProbabilityTheory.ricianLogDetCap`. -/
theorem ricianLogDetCap_def {r t : ℕ} (noiseVar : ℝ) (S : Matrix (Fin r) (Fin t) ℂ) :
    ricianLogDetCap noiseVar S =
      Real.log ((1 + ((noiseVar⁻¹ : ℝ) : ℂ) • (S * Sᴴ)).det.re) := by rfl

/-- Distribution on `r × t` complex matrices with independent and identically distributed
entries drawn from `ν`. -/
noncomputable def iidComplexMatrix (r t : ℕ) (ν : Measure ℂ) :
    Measure (Matrix (Fin r) (Fin t) ℂ) :=
  (Measure.pi fun _ : Fin r × Fin t ↦ ν).map (fun f ↦ Matrix.of fun i j ↦ f (i, j))

/-- Definitional unfolding of `ProbabilityTheory.iidComplexMatrix`. -/
theorem iidComplexMatrix_def (r t : ℕ) (ν : Measure ℂ) :
    iidComplexMatrix r t ν =
      (Measure.pi fun _ : Fin r × Fin t ↦ ν).map (fun f ↦ Matrix.of fun i j ↦ f (i, j)) := by rfl

/-- When `ν` is a probability measure on `ℂ`, `iidComplexMatrix r t ν` is a probability measure. -/
instance isProbabilityMeasure_iidComplexMatrix (r t : ℕ) (ν : Measure ℂ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidComplexMatrix r t ν) := by
  have hm : Measurable (fun f : Fin r × Fin t → ℂ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  exact ⟨by rw [iidComplexMatrix_def, Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]⟩

private noncomputable def stdComplexGaussianScalar : Measure ℂ :=
  (stdComplexGaussianMatrix 1 1).map (fun X ↦ X 0 0)

private instance instIsProbabilityMeasureStdComplexGaussianScalar :
    IsProbabilityMeasure stdComplexGaussianScalar :=
  ⟨by rw [stdComplexGaussianScalar,
    Measure.map_apply (Matrix.measurable_apply (i := 0) (j := 0)) .univ,
    Set.preimage_univ, measure_univ]⟩

private lemma stdComplexGaussianScalar_eq_map_star :
    stdComplexGaussianScalar =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z ↦ star (z 0)) := by
  let μ₁ := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1
  have hm1 : Measurable (fun q : Fin 1 → Fin 1 → ℂ ↦
      (0 : Matrix (Fin 1) (Fin 1) ℂ) + Matrix.of fun r c ↦ star (q r c)) :=
    Measurable.of_eval_matrix _ fun r c ↦ measurable_const.add
      (continuous_star.measurable.comp ((measurable_pi_apply c).comp (measurable_pi_apply r)))
  rw [stdComplexGaussianScalar, stdComplexGaussianMatrix_def, complexGaussianMatrix_def,
    Measure.map_map (Matrix.measurable_apply (i := 0) (j := 0)) hm1]
  have hcomp : ((fun X : Matrix (Fin 1) (Fin 1) ℂ ↦ X 0 0) ∘
      fun q : Fin 1 → Fin 1 → ℂ ↦
        (0 : Matrix (Fin 1) (Fin 1) ℂ) + Matrix.of fun r c ↦ star (q r c)) =
      (fun z : Fin 1 → ℂ ↦ star (z 0)) ∘ (fun q : Fin 1 → Fin 1 → ℂ ↦ q 0) := by
    funext q; simp
  have hm_star0 : Measurable (fun z : Fin 1 → ℂ ↦ star (z 0)) :=
    continuous_star.measurable.comp (measurable_pi_apply 0)
  have heval : (Measure.pi fun _ : Fin 1 ↦ μ₁).map (fun q : Fin 1 → Fin 1 → ℂ ↦ q 0) = μ₁ :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ μ₁) 0).map_eq
  rw [hcomp, ← Measure.map_map hm_star0 (measurable_pi_apply 0), heval]

private lemma integral_id_stdComplexGaussianScalar :
    ∫ w, w ∂stdComplexGaussianScalar = 0 := by
  have h := integral_map (μ := stdComplexGaussianMatrix 1 1)
    (Matrix.measurable_apply (i := (0 : Fin 1)) (j := (0 : Fin 1))).aemeasurable
    (f := fun w : ℂ ↦ w) aestronglyMeasurable_id
  rw [stdComplexGaussianScalar, h, stdComplexGaussianMatrix_def]
  simp [integral_apply_complexGaussianMatrix]

private lemma integral_norm_sq_stdComplexGaussianScalar :
    ∫ w, ‖w‖ ^ 2 ∂stdComplexGaussianScalar = 1 := by
  have h := integral_map (μ := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1)
    (φ := fun z : Fin 1 → ℂ ↦ star (z 0))
    (continuous_star.measurable.comp (measurable_pi_apply 0)).aemeasurable
    (f := fun w : ℂ ↦ ‖w‖ ^ 2) (continuous_norm.pow 2).aestronglyMeasurable
  rw [stdComplexGaussianScalar_eq_map_star, h]
  simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) Matrix.PosDef.one.posSemidef 0

private lemma memLp_four_stdComplexGaussianScalar :
    MemLp id 4 stdComplexGaussianScalar := by
  rw [stdComplexGaussianScalar, memLp_map_measure_iff aestronglyMeasurable_id
    (Matrix.measurable_apply (i := (0 : Fin 1)) (j := (0 : Fin 1))).aemeasurable]
  exact memLp_apply_complexGaussianMatrix 1 1 0 1 0 0 4 (by norm_num)

private lemma stdComplexGaussianMatrix_eq_iid (r t : ℕ) :
    stdComplexGaussianMatrix r t = iidComplexMatrix r t stdComplexGaussianScalar := by
  let e : Fin r × Fin t → Fin (r * t) × Fin 1 := fun p ↦ (finProdFinEquiv p, 0)
  have he_inj : Function.Injective e := fun p q hpq ↦
    finProdFinEquiv.injective (Prod.ext_iff.1 hpq).1
  have hsub : (1 : Matrix (Fin (r * t) × Fin 1) (Fin (r * t) × Fin 1) ℂ).submatrix e e = 1 := by
    ext p q; simp [Matrix.one_apply, he_inj.eq_iff]
  have hreidx := map_comp_properComplexGaussianMeasure
    (0 : Fin (r * t) × Fin 1 → ℂ) Matrix.PosDef.one.posSemidef e
  rw [hsub, show ((0 : Fin (r * t) × Fin 1 → ℂ) ∘ e) = 0 from rfl,
    ← map_vec_conjTranspose_stdComplexGaussianMatrix r t,
    ← map_vec_conjTranspose_stdComplexGaussianMatrix (r * t) 1] at hreidx
  have hm_reidx : Measurable (fun z : Fin (r * t) × Fin 1 → ℂ ↦ z ∘ e) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (e p)
  have hm_vec1 : Measurable (fun Y : Matrix (Fin (r * t)) (Fin 1) ℂ ↦ (Yᴴ).vec) :=
    Measurable.of_eval fun p ↦
      continuous_star.measurable.comp (Matrix.measurable_apply (i := p.1) (j := p.2))
  have hm_vec2 : Measurable (fun X : Matrix (Fin r) (Fin t) ℂ ↦ (Xᴴ).vec) :=
    Measurable.of_eval fun p ↦
      continuous_star.measurable.comp (Matrix.measurable_apply (i := p.1) (j := p.2))
  have hm_unvec : Measurable (fun g : Fin r × Fin t → ℂ ↦
      Matrix.of fun i j ↦ star (g (i, j))) :=
    Measurable.of_eval_matrix _ fun i j ↦
      continuous_star.measurable.comp (measurable_pi_apply (i, j))
  have hpush := congrArg (fun μ ↦ μ.map (fun g : Fin r × Fin t → ℂ ↦
    Matrix.of fun i j ↦ star (g (i, j)))) hreidx
  rw [Measure.map_map hm_reidx hm_vec1, Measure.map_map hm_unvec (hm_reidx.comp hm_vec1),
    Measure.map_map hm_unvec hm_vec2] at hpush
  have hrhs : ((fun g : Fin r × Fin t → ℂ ↦ Matrix.of fun i j ↦ star (g (i, j))) ∘
      fun X : Matrix (Fin r) (Fin t) ℂ ↦ (Xᴴ).vec) = id := by
    funext X; ext i j; simp [Matrix.vec]
  rw [hrhs, Measure.map_id] at hpush
  rw [← hpush]
  have hlhs_fn : ((fun g : Fin r × Fin t → ℂ ↦ Matrix.of fun i j ↦ star (g (i, j))) ∘
      ((fun z : Fin (r * t) × Fin 1 → ℂ ↦ z ∘ e) ∘
        fun Y : Matrix (Fin (r * t)) (Fin 1) ℂ ↦ (Yᴴ).vec)) =
      (fun f : Fin r × Fin t → ℂ ↦ Matrix.of fun i j ↦ f (i, j)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin t ↦ ℂ) finProdFinEquiv.symm) ∘
          (fun Y : Matrix (Fin (r * t)) (Fin 1) ℂ ↦ fun k ↦ Y k 0) := by
    funext Y; ext i j
    simp [Matrix.vec, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hm_col0 : Measurable (fun Y : Matrix (Fin (r * t)) (Fin 1) ℂ ↦ fun k ↦ Y k 0) :=
    Measurable.of_eval fun k ↦ Matrix.measurable_apply (i := k) (j := 0)
  have hm_mat : Measurable (fun f : Fin r × Fin t → ℂ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  have hpiM : (stdComplexGaussianMatrix (r * t) 1).map (fun Y k ↦ Y k 0) =
      Measure.pi fun _ : Fin (r * t) ↦ stdComplexGaussianScalar := by
    have hm_rows : Measurable (fun q : Fin (r * t) → Fin 1 → ℂ ↦
        (0 : Matrix (Fin (r * t)) (Fin 1) ℂ) + Matrix.of fun i c ↦ star (q i c)) :=
      Measurable.of_eval_matrix _ fun i c ↦ measurable_const.add
        (continuous_star.measurable.comp ((measurable_pi_apply c).comp (measurable_pi_apply i)))
    rw [stdComplexGaussianMatrix_def, complexGaussianMatrix_def,
      Measure.map_map hm_col0 hm_rows]
    have hc : ((fun Y : Matrix (Fin (r * t)) (Fin 1) ℂ ↦ fun k ↦ Y k 0) ∘
        fun q : Fin (r * t) → Fin 1 → ℂ ↦
          (0 : Matrix (Fin (r * t)) (Fin 1) ℂ) + Matrix.of fun i c ↦ star (q i c)) =
        fun q k ↦ star (q k 0) := by funext q k; simp
    simp_rw [stdComplexGaussianScalar_eq_map_star]
    rw [hc, Measure.pi_map_pi (f := fun (_ : Fin (r * t)) (z : Fin 1 → ℂ) ↦ star (z 0))
      fun _ ↦ (continuous_star.measurable.comp (measurable_pi_apply 0)).aemeasurable]
  rw [hlhs_fn, ← Measure.map_map hm_mat ((MeasurableEquiv.piCongrLeft _ _).measurable.comp hm_col0),
    ← Measure.map_map (MeasurableEquiv.piCongrLeft _ _).measurable hm_col0, hpiM,
    (measurePreserving_piCongrLeft (fun _ : Fin r × Fin t ↦ stdComplexGaussianScalar)
      finProdFinEquiv.symm).map_eq, iidComplexMatrix_def]

open scoped MatrixOrder in
private lemma inv_one_add_posSemidef_le_one {a : Type*} [Fintype a] [DecidableEq a]
    {A : Matrix a a ℂ} (hA : A.PosSemidef) : (1 + A)⁻¹ ≤ (1 : Matrix a a ℂ) := by
  have hle : (1 : Matrix a a ℂ) ≤ 1 + A := by
    rw [Matrix.le_iff, add_sub_cancel_left]; exact hA
  simpa using Matrix.PosDef.inv_le_inv Matrix.PosDef.one hle

private lemma logDetDiv_one_add_eq {a : Type*} [Fintype a] [DecidableEq a]
    {A M : Matrix a a ℂ} (hA : A.PosSemidef) (hM : M.PosSemidef) :
    PaperLib.Matrix.logDetDiv (1 + A) (1 + M) =
      ((A - M) * (1 + M)⁻¹).trace.re -
        (Real.log (1 + A).det.re - Real.log (1 + M).det.re) := by
  have hX : (1 + A).PosDef := Matrix.PosDef.one.add_posSemidef hA
  have hY : (1 + M).PosDef := Matrix.PosDef.one.add_posSemidef hM
  have hinv : (1 + M) * (1 + M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + M) ((Matrix.isUnit_iff_isUnit_det _).1 hY.isUnit)
  have hmul : (1 + A) * (1 + M)⁻¹ = 1 + (A - M) * (1 + M)⁻¹ := by
    calc (1 + A) * (1 + M)⁻¹ = ((1 + M) + (A - M)) * (1 + M)⁻¹ := by congr 1; abel
      _ = 1 + (A - M) * (1 + M)⁻¹ := by rw [Matrix.add_mul, hinv]
  have hdiv := PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hX hY
  change PaperLib.Matrix.logDetDiv (1 + A) (1 + M) = ((1 + A) * (1 + M)⁻¹).trace.re -
    (Real.log (1 + A).det.re - Real.log (1 + M).det.re) - Fintype.card a at hdiv
  rw [hdiv, hmul, Matrix.trace_add, Matrix.trace_one, Complex.add_re, Complex.natCast_re]
  ring

private lemma log_det_one_add_bounds {a : Type*} [Fintype a] [DecidableEq a]
    {A M : Matrix a a ℂ} (hA : A.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ ((A - M) * (1 + M)⁻¹).trace.re -
        (Real.log (1 + A).det.re - Real.log (1 + M).det.re) ∧
      ((A - M) * (1 + M)⁻¹).trace.re -
        (Real.log (1 + A).det.re - Real.log (1 + M).det.re) ≤ frobSq (A - M) := by
  let X := 1 + A
  let Y := 1 + M
  let E := A - M
  have hX : X.PosDef := Matrix.PosDef.one.add_posSemidef hA
  have hY : Y.PosDef := Matrix.PosDef.one.add_posSemidef hM
  rw [← logDetDiv_one_add_eq hA hM]
  refine ⟨PaperLib.Matrix.PosDef.logDetDiv_nonneg hX hY, ?_⟩
  have hswap := PaperLib.Matrix.PosDef.logDetDiv_add_swap hX hY
  change PaperLib.Matrix.logDetDiv X Y + PaperLib.Matrix.logDetDiv Y X =
    (X * Y⁻¹ + Y * X⁻¹).trace.re - 2 * Fintype.card a at hswap
  have hYX_nn : 0 ≤ PaperLib.Matrix.logDetDiv Y X := PaperLib.Matrix.PosDef.logDetDiv_nonneg hY hX
  have hXinv : X * X⁻¹ = 1 :=
    Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).1 hX.isUnit)
  have hYinv_r : Y * Y⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).1 hY.isUnit)
  have hYinv_l : Y⁻¹ * Y = 1 :=
    Matrix.nonsing_inv_mul Y ((Matrix.isUnit_iff_isUnit_det Y).1 hY.isUnit)
  have hE_eq : E = X - Y := by dsimp [E, X, Y]; abel
  have halg : (E * Y⁻¹ * E) * X⁻¹ = X * Y⁻¹ + Y * X⁻¹ - (2 : ℂ) • (1 : Matrix a a ℂ) := by
    rw [hE_eq]
    have h1 : (X - Y) * Y⁻¹ = X * Y⁻¹ - 1 := by rw [Matrix.sub_mul, hYinv_r]
    have h2 : (X * Y⁻¹ - 1) * (X - Y) = X * Y⁻¹ * X - 2 • X + Y := by
      calc (X * Y⁻¹ - 1) * (X - Y)
          = X * Y⁻¹ * X - X * (Y⁻¹ * Y) - X + Y := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
            abel
        _ = X * Y⁻¹ * X - 2 • X + Y := by
            rw [hYinv_l, Matrix.mul_one, two_smul]; abel
    rw [h1, h2]
    calc (X * Y⁻¹ * X - 2 • X + Y) * X⁻¹
        = (X * Y⁻¹) * (X * X⁻¹) - 2 • (X * X⁻¹) + Y * X⁻¹ := by
          simp only [Matrix.add_mul, Matrix.sub_mul, smul_mul_assoc, Matrix.mul_assoc]
      _ = X * Y⁻¹ + Y * X⁻¹ - (2 : ℂ) • (1 : Matrix a a ℂ) := by
          rw [hXinv, Matrix.mul_one]
          ext i j; simp [two_smul]; ring
  have htr_eq : ((E * Y⁻¹ * E) * X⁻¹).trace.re =
      (X * Y⁻¹ + Y * X⁻¹).trace.re - 2 * Fintype.card a := by
    rw [halg, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Complex.sub_re]
    simp [mul_comm]
  have hE_herm : Eᴴ = E := by
    dsimp [E]; rw [Matrix.conjTranspose_sub, hA.isHermitian.eq, hM.isHermitian.eq]
  have hEYE_psd : (E * Y⁻¹ * E).PosSemidef := by
    have := hY.inv.posSemidef.mul_mul_conjTranspose_same E
    rwa [hE_herm] at this
  have hstep1 : ((E * Y⁻¹ * E) * X⁻¹).trace.re ≤ (E * Y⁻¹ * E).trace.re := by
    simpa using re_trace_mul_posSemidef_le_of_le hEYE_psd (inv_one_add_posSemidef_le_one hA)
  have hcyc : (E * Y⁻¹ * E).trace = ((E * Eᴴ) * Y⁻¹).trace := by
    rw [hE_herm, Matrix.trace_mul_comm (E * Y⁻¹) E, Matrix.mul_assoc]
  have hstep2 : ((E * Eᴴ) * Y⁻¹).trace.re ≤ frobSq E := by
    simpa [frobSq] using re_trace_mul_posSemidef_le_of_le
      (Matrix.posSemidef_self_mul_conjTranspose E) (inv_one_add_posSemidef_le_one hM)
  linarith [congrArg Complex.re hcyc]

private lemma log_det_one_add_nonneg_and_le_trace {a : Type*} [Fintype a] [DecidableEq a]
    {A : Matrix a a ℂ} (hA : A.PosSemidef) :
    0 ≤ Real.log (1 + A).det.re ∧ Real.log (1 + A).det.re ≤ A.trace.re := by
  have hupper := (log_det_one_add_bounds hA Matrix.PosSemidef.zero).1
  simp only [sub_zero, add_zero, inv_one, Matrix.mul_one, Matrix.det_one,
    Complex.one_re, Real.log_one] at hupper
  have hlower := (log_det_one_add_bounds Matrix.PosSemidef.zero hA).1
  simp only [zero_sub, add_zero, Matrix.det_one, Complex.one_re, Real.log_one,
    Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hlower
  have hAX_nn : 0 ≤ (A * (1 + A)⁻¹).trace.re :=
    re_trace_mul_posSemidef_nonneg hA (Matrix.PosDef.one.add_posSemidef hA).inv.posSemidef
  exact ⟨by linarith, by linarith⟩

private lemma continuous_ricianLogDetCap {r t : ℕ} {noiseVar : ℝ} (hσ : 0 < noiseVar) :
    Continuous (fun S : Matrix (Fin r) (Fin t) ℂ ↦ ricianLogDetCap noiseVar S) := by
  have hc1 : Continuous (fun S : Matrix (Fin r) (Fin t) ℂ ↦
      ((1 : Matrix (Fin r) (Fin r) ℂ) + ((noiseVar⁻¹ : ℝ) : ℂ) • (S * Sᴴ)).det.re) := by
    have hmat : Continuous (fun S : Matrix (Fin r) (Fin t) ℂ ↦
        (1 : Matrix (Fin r) (Fin r) ℂ) + ((noiseVar⁻¹ : ℝ) : ℂ) • (S * Sᴴ)) := by
      refine continuous_matrix fun i k ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul]
      fun_prop
    exact Complex.continuous_re.comp (continuous_id.matrix_det.comp hmat)
  refine Continuous.log hc1 fun S ↦ ?_
  have hpsd : (((noiseVar⁻¹ : ℝ) : ℂ) • (S * Sᴴ)).PosSemidef := by
    rw [coe_real_smul_matrix]
    exact (Matrix.posSemidef_self_mul_conjTranspose S).smul (inv_nonneg.2 hσ.le)
  exact (PaperLib.Matrix.PosDef.re_det_pos (Matrix.PosDef.one.add_posSemidef hpsd)).ne'

/-- Bochner integrability of the Rician log-determinant mutual information under an i.i.d.
complex matrix ensemble with finite second moment. -/
theorem integrable_ricianLogDetCap_iid {r t : ℕ} {noiseVar : ℝ} (hσ : 0 < noiseVar)
    {ν : Measure ℂ} [IsProbabilityMeasure ν] (hν₂ : MemLp id 2 ν)
    (B : Matrix (Fin r) (Fin t) ℂ) (d : Fin r → ℝ) (d_tilde : Fin t → ℝ) :
    Integrable (fun X ↦ ricianLogDetCap noiseVar (ricianChannelMatrix B d d_tilde X))
      (iidComplexMatrix r t ν) := by
  let μ := iidComplexMatrix r t ν
  let f : Matrix (Fin r) (Fin t) ℂ → ℝ := fun X ↦
    ricianLogDetCap noiseVar (ricianChannelMatrix B d d_tilde X)
  have hf_cont : Continuous f := by
    refine (continuous_ricianLogDetCap hσ).comp (continuous_matrix fun i j ↦ ?_)
    simp only [ricianChannelMatrix_apply]
    fun_prop
  have hsq_ν : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) ν := hν₂.integrable_norm_pow'
  have hsq_X : ∀ i : Fin r, ∀ j : Fin t, Integrable (fun X : Matrix (Fin r) (Fin t) ℂ ↦
      ‖X i j‖ ^ 2) μ := fun i j ↦ by
    have hm_mat : Measurable (fun g : Fin r × Fin t → ℂ ↦ Matrix.of fun i' j' ↦ g (i', j')) :=
      Measurable.of_eval_matrix _ fun i' j' ↦ measurable_pi_apply (i', j')
    have hm_ij : Measurable (fun X : Matrix (Fin r) (Fin t) ℂ ↦ ‖X i j‖ ^ 2) :=
      (continuous_norm.pow 2).measurable.comp (Matrix.measurable_apply (i := i) (j := j))
    have heval := (measurePreserving_eval (fun _ : Fin r × Fin t ↦ ν) (i, j)).map_eq
    have hsq_g : Integrable (fun g : Fin r × Fin t → ℂ ↦ ‖g (i, j)‖ ^ 2)
        (Measure.pi fun _ : Fin r × Fin t ↦ ν) := by
      have hmap : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2)
          ((Measure.pi fun _ : Fin r × Fin t ↦ ν).map (Function.eval (i, j))) := by
        rwa [heval]
      exact (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
        (measurable_pi_apply (i, j)).aemeasurable).1 hmap
    rw [show μ = _ from iidComplexMatrix_def r t ν,
      integrable_map_measure hm_ij.aestronglyMeasurable hm_mat.aemeasurable]
    exact hsq_g
  let c : Fin r → Fin t → ℂ := fun i j ↦ (((Real.sqrt (t : ℝ))⁻¹ : ℝ) : ℂ) *
    (Real.sqrt (d i) : ℂ) * (Real.sqrt (d_tilde j) : ℂ)
  let dom : Matrix (Fin r) (Fin t) ℂ → ℝ := fun X ↦
    noiseVar⁻¹ * ∑ i : Fin r, ∑ j : Fin t,
      (2 * ‖B i j‖ ^ 2 + 2 * ‖c i j‖ ^ 2 * ‖X i j‖ ^ 2)
  have hdom_int : Integrable dom μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_const _).add ((hsq_X i j).const_mul _)).const_mul _
  refine hdom_int.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun X ↦ ?_)
  let SX := ricianChannelMatrix B d d_tilde X
  have hA : (((noiseVar⁻¹ : ℝ) : ℂ) • (SX * SXᴴ)).PosSemidef := by
    rw [coe_real_smul_matrix]
    exact (Matrix.posSemidef_self_mul_conjTranspose SX).smul (inv_nonneg.2 hσ.le)
  obtain ⟨hnn, hle⟩ := log_det_one_add_nonneg_and_le_trace hA
  change ‖Real.log (1 + ((noiseVar⁻¹ : ℝ) : ℂ) • (SX * SXᴴ)).det.re‖ ≤ dom X
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have htr : (((noiseVar⁻¹ : ℝ) : ℂ) • (SX * SXᴴ)).trace.re = noiseVar⁻¹ * frobSq SX := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, frobSq]
  refine hle.trans (htr.le.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hσ.le)))
  rw [frobSq_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hentry : SX i j = B i j + c i j * X i j := by
    dsimp [SX, c]; rw [ricianChannelMatrix_apply]; ring
  rw [hentry]
  have h1 : ‖B i j + c i j * X i j‖ ^ 2 ≤ (‖B i j‖ + ‖c i j * X i j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 : (‖B i j‖ + ‖c i j * X i j‖) ^ 2 ≤ 2 * ‖B i j‖ ^ 2 + 2 * ‖c i j * X i j‖ ^ 2 := by
    linarith [sq_nonneg (‖B i j‖ - ‖c i j * X i j‖)]
  have h12 := h1.trans h2
  rwa [norm_mul, mul_pow, ← mul_assoc] at h12

/-- Bochner integrability of the Rician log-determinant mutual information under the standard
proper complex Gaussian matrix law `stdComplexGaussianMatrix r t`. -/
theorem integrable_ricianLogDetCap_stdComplexGaussian {r t : ℕ} {noiseVar : ℝ}
    (hσ : 0 < noiseVar) (B : Matrix (Fin r) (Fin t) ℂ) (d : Fin r → ℝ) (d_tilde : Fin t → ℝ) :
    Integrable (fun X ↦ ricianLogDetCap noiseVar (ricianChannelMatrix B d d_tilde X))
      (stdComplexGaussianMatrix r t) := by
  rw [stdComplexGaussianMatrix_eq_iid]
  exact integrable_ricianLogDetCap_iid hσ
    (memLp_four_stdComplexGaussianScalar.mono_exponent (by norm_num)) B d d_tilde

private lemma real_log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  have h1x : 0 < 1 + x := by linarith
  have hup := PaperLib.Matrix.logDetScalar_nonneg h1x
  rw [PaperLib.Matrix.logDetScalar_def] at hup
  have hlo := PaperLib.Matrix.logDetScalar_nonneg (inv_pos.2 h1x)
  rw [PaperLib.Matrix.logDetScalar_def, Real.log_inv] at hlo
  have hinv_le : (1 + x)⁻¹ - 1 ≤ x ^ 2 - x := by
    refine (mul_le_mul_iff_of_pos_right h1x).1 ?_
    have hmul : ((1 + x)⁻¹ - 1) * (1 + x) = -x := by
      rw [sub_mul, inv_mul_cancel₀ h1x.ne', one_mul]; ring
    rw [hmul]
    nlinarith [pow_nonneg hx 3]
  exact ⟨by linarith, by linarith⟩

private lemma posSemidef_diagonal_ofReal {b : Type*} [Finite b] [DecidableEq b]
    {w : b → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (Matrix.diagonal fun j ↦ (w j : ℂ)).PosSemidef := by
  have := Fintype.ofFinite b
  let S : Matrix b b ℂ := Matrix.diagonal fun j ↦ (Real.sqrt (w j) : ℂ)
  have hsq : Sᴴ * S = Matrix.diagonal fun j ↦ (w j : ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [S, Matrix.diagonal_conjTranspose, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hw i)]
    · simp [S, Matrix.diagonal_conjTranspose, hij]
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self S

open scoped MatrixOrder in
private lemma diagonal_ofReal_le {b : Type*} [Finite b] [DecidableEq b]
    {u v : b → ℝ} (huv : ∀ j, u j ≤ v j) :
    (Matrix.diagonal fun j ↦ (u j : ℂ)) ≤ (Matrix.diagonal fun j ↦ (v j : ℂ)) := by
  rw [Matrix.le_iff]
  have hsub : (Matrix.diagonal fun j ↦ (v j : ℂ)) - (Matrix.diagonal fun j ↦ (u j : ℂ)) =
      Matrix.diagonal fun j ↦ ((v j - u j : ℝ) : ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hsub]; exact posSemidef_diagonal_ofReal fun j ↦ sub_nonneg.2 (huv j)

open scoped MatrixOrder in
private lemma sq_le_sq_smul_one_of_posSemidef {b : Type*} [Fintype b] [DecidableEq b]
    {K : Matrix b b ℂ} (hK : K.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hle : K ≤ ((c : ℝ) : ℂ) • (1 : Matrix b b ℂ)) :
    K * K ≤ (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix b b ℂ)) := by
  rw [Matrix.le_iff]
  let Dk := (c : ℂ) • (1 : Matrix b b ℂ) - K
  have hDk : Dk.PosSemidef := Matrix.le_iff.1 hle
  have hdecomp : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix b b ℂ)) - K * K =
      c • Dk + pSqrt K * Dk * (pSqrt K)ᴴ := by
    rw [pSqrt_conjTranspose]
    have hKK : pSqrt K * K * pSqrt K = K * K := by
      calc pSqrt K * K * pSqrt K = pSqrt K * (pSqrt K * pSqrt K) * pSqrt K := by
            rw [pSqrt_mul_self hK]
        _ = (pSqrt K * pSqrt K) * (pSqrt K * pSqrt K) := by simp [Matrix.mul_assoc]
        _ = K * K := by rw [pSqrt_mul_self hK]
    have h1 : pSqrt K * Dk * pSqrt K = (c : ℂ) • K - K * K := by
      dsimp [Dk]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        pSqrt_mul_self hK, hKK]
    rw [h1]; ext i j; simp [Dk, Complex.real_smul]; ring
  rw [hdecomp]; exact (hDk.smul hc).add (hDk.mul_mul_conjTranspose_same (pSqrt K))

open scoped MatrixOrder in
private lemma frobSq_hermitian_mul_le {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {K : Matrix b b ℂ} (hKh : Kᴴ = K) {c : ℝ}
    (hK2 : K * K ≤ (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix b b ℂ)))
    (B : Matrix a b ℂ) {Φ : Matrix a a ℂ} (hΦ : Φ.PosSemidef)
    (hΦ1 : Φ ≤ (1 : Matrix a a ℂ)) :
    frobSq (K * Bᴴ * pSqrt Φ) ≤ c ^ 2 * frobSq B := by
  let U : Matrix b a ℂ := Bᴴ * pSqrt Φ
  have htr1 : frobSq (K * U) = (Uᴴ * (K * K) * U).trace.re := by
    rw [frobSq, Matrix.trace_mul_comm]; congr 2
    simp [Matrix.conjTranspose_mul, hKh, Matrix.mul_assoc]
  have hle1 : Uᴴ * (K * K) * U ≤ (((c ^ 2 : ℝ) : ℂ) • (Uᴴ * U)) := by
    rw [Matrix.le_iff]
    have hdiff : (((c ^ 2 : ℝ) : ℂ) • (Uᴴ * U)) - Uᴴ * (K * K) * U =
        Uᴴ * ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix b b ℂ)) - K * K) * U := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hdiff]; simpa using (Matrix.le_iff.1 hK2).mul_mul_conjTranspose_same Uᴴ
  have hstep1 : (Uᴴ * (K * K) * U).trace.re ≤ c ^ 2 * (Uᴴ * U).trace.re := by
    have h := re_trace_mul_posSemidef_le_of_le Matrix.PosDef.one.posSemidef hle1
    rwa [Matrix.one_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  have hUU : (Uᴴ * U).trace.re = ((B * Bᴴ) * Φ).trace.re := by
    have htr : (Uᴴ * U).trace = ((B * Bᴴ) * Φ).trace := by
      dsimp [U]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        pSqrt_conjTranspose, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (pSqrt Φ), Matrix.mul_assoc, Matrix.mul_assoc, pSqrt_mul_self hΦ]
    rw [htr]
  have hstep2 : ((B * Bᴴ) * Φ).trace.re ≤ frobSq B := by
    simpa [frobSq] using re_trace_mul_posSemidef_le_of_le
      (Matrix.posSemidef_self_mul_conjTranspose B) hΦ1
  have hassoc : K * Bᴴ * pSqrt Φ = K * U := by dsimp [U]; rw [Matrix.mul_assoc]
  rw [hassoc, htr1]; rw [hUU] at hstep1
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (sq_nonneg c))

private lemma deterministic_eq_sub_log_mean_le {r t : ℕ} (ht : 1 ≤ t) {noiseVar : ℝ}
    (hσ : 0 < noiseVar) {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) {dt : Fin t → ℝ}
    (hdt : ∀ j, 0 ≤ dt j) {Md : ℝ} (hMd : 0 ≤ Md) (hdt_le : ∀ j, dt j ≤ Md)
    (B : Matrix (Fin r) (Fin t) ℂ) {MB : ℝ} (hMB : 0 ≤ MB) (hB_le : frobSq B ≤ MB)
    {δ δt : ℝ} (hδ : 0 ≤ δ) (hδt : 0 ≤ δt)
    (hfp : IsRicianMatrixFixedPoint noiseVar B
      (Matrix.diagonal fun i ↦ (d i : ℂ)) (Matrix.diagonal fun j ↦ (dt j : ℂ)) δ δt) :
    let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
    let Dt : Matrix (Fin t) (Fin t) ℂ := Matrix.diagonal fun j ↦ (dt j : ℂ)
    let dBar : ℝ := (t : ℝ)⁻¹ * ∑ j : Fin t, dt j
    let M : Matrix (Fin r) (Fin r) ℂ := B * Bᴴ + (dBar : ℂ) • D
    |ricianDetEquivalent noiseVar B D Dt δ δt -
        Real.log (1 + ((noiseVar⁻¹ : ℝ) : ℂ) • M).det.re| ≤
      ((noiseVar⁻¹ * D.trace.re) ^ 2 * Md ^ 2 +
        (noiseVar⁻¹ * D.trace.re + noiseVar⁻¹ * D.trace.re) *
          (noiseVar⁻¹ * D.trace.re * Md ^ 2 + noiseVar⁻¹ * Md * MB) +
        noiseVar⁻¹ ^ 2 * D.trace.re * Md * MB) * (t : ℝ)⁻¹ := by
  intro D Dt dBar M
  let si := noiseVar⁻¹
  let ti := (t : ℝ)⁻¹
  let cD := si * D.trace.re
  let c2 := cD * Md ^ 2 + si * Md * MB
  let c3 := si ^ 2 * D.trace.re * Md * MB
  have hsi : 0 < si := inv_pos.2 hσ
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hti : 0 < ti := inv_pos.2 ht_pos
  have hD : D.PosSemidef := posSemidef_diagonal_ofReal hd
  have hDt : Dt.PosSemidef := posSemidef_diagonal_ofReal hdt
  have htrD_nn : 0 ≤ D.trace.re := by
    simpa using re_trace_mul_posSemidef_nonneg hD Matrix.PosDef.one.posSemidef
  have hcD_nn : 0 ≤ cD := mul_nonneg hsi.le htrD_nn
  have htδ_le : (t : ℝ) * δ ≤ cD := by
    have h1 := ((isRicianMatrixFixedPoint_iff _ _ _ _ _ _).1 hfp).1
    rw [Fintype.card_fin, one_div] at h1; rw [h1, mul_inv_cancel_left₀ ht_pos.ne']
    exact re_trace_mul_ricianGamma_le hσ hδ hδt B hD hDt
  have hδ_le : δ ≤ cD * ti := by
    rw [show δ = ((t : ℝ) * δ) * ti by dsimp [ti]; field_simp [ht_pos.ne']]
    exact mul_le_mul_of_nonneg_right htδ_le hti.le
  have hlogDt_bd : |Real.log ((1 + (δ : ℂ) • Dt).det.re) - (t : ℝ) * δ * dBar| ≤
      (cD ^ 2 * Md ^ 2) * ti := by
    have hdiag : (1 : Matrix (Fin t) (Fin t) ℂ) + (δ : ℂ) • Dt =
        Matrix.diagonal fun j : Fin t ↦ ((1 + δ * dt j : ℝ) : ℂ) := by
      ext j₁ j₂; by_cases h : j₁ = j₂ <;> simp [Dt, h]
    have hsum_δdt : (∑ j : Fin t, δ * dt j) = (t : ℝ) * δ * dBar := by
      dsimp [dBar]; rw [← Finset.mul_sum]; field_simp [ht_pos.ne']
    rw [hdiag, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re,
      Real.log_prod fun j _ ↦ by linarith [mul_nonneg hδ (hdt j)], ← hsum_δdt,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ : Fin t ↦ (δ * Md) ^ 2) fun j _ ↦ ?_).trans ?_)
    · obtain ⟨h1, h2⟩ := real_log_one_add_bounds (mul_nonneg hδ (hdt j))
      exact (abs_sub_le_iff.2 ⟨by linarith [sq_nonneg (δ * dt j)], by linarith⟩).trans
        (pow_le_pow_left₀ (mul_nonneg hδ (hdt j)) (mul_le_mul_of_nonneg_left (hdt_le j) hδ) 2)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (t : ℝ) * (δ * Md) ^ 2 = ((t : ℝ) * δ) * δ * Md ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul htδ_le hδ_le hδ hcD_nn)
        (sq_nonneg Md)).trans_eq (by ring)
  let Ct : Matrix (Fin t) (Fin t) ℂ := (noiseVar : ℂ) • (1 + (δ : ℂ) • Dt)
  let Φ : Matrix (Fin r) (Fin r) ℂ := ricianPhi δt D
  let Γt : Matrix (Fin t) (Fin t) ℂ := ricianTildeGamma noiseVar δ δt B D Dt
  have hCt_pd : Ct.PosDef := by
    change ((noiseVar : ℂ) • (1 + (δ : ℂ) • Dt)).PosDef
    rw [coe_real_smul_matrix, coe_real_smul_matrix]
    exact (Matrix.PosDef.one.add_posSemidef (hDt.smul hδ)).smul hσ
  have hCt_inv : Ct⁻¹ = Matrix.diagonal fun j ↦
      (((noiseVar * (1 + δ * dt j))⁻¹ : ℝ) : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_; ext j₁ j₂; by_cases h : j₁ = j₂
    · subst h
      have hpos : noiseVar * (1 + δ * dt j₁) ≠ 0 :=
        mul_ne_zero hσ.ne' (by linarith [mul_nonneg hδ (hdt j₁)])
      have hval : ((noiseVar : ℂ) * (1 + (δ : ℂ) * (dt j₁ : ℂ))) *
          (((noiseVar * (1 + δ * dt j₁))⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hpos
      simp only [Ct, Dt, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
      linear_combination hval
    · simp [Ct, Dt, h]
  have hQ_diag : Dt * Ct⁻¹ = Matrix.diagonal fun j ↦
      (((dt j * (noiseVar * (1 + δ * dt j))⁻¹ : ℝ)) : ℂ) := by
    rw [hCt_inv]; ext j₁ j₂; by_cases h : j₁ = j₂ <;> simp [Dt, h]
  have hCt_dBar : |ti * (noiseVar * (Dt * Ct⁻¹).trace.re) - dBar| ≤ (cD * Md ^ 2) * ti := by
    have htr : ti * (noiseVar * (Dt * Ct⁻¹).trace.re) =
        ti * ∑ j : Fin t, dt j / (1 + δ * dt j) := by
      rw [hQ_diag, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hσ.ne']
    rw [htr]; dsimp [dBar]
    rw [show ti = (t : ℝ)⁻¹ from rfl, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos hti]
    have hsum_bd : |∑ j : Fin t, (dt j / (1 + δ * dt j) - dt j)| ≤ ∑ _j : Fin t, (δ * Md ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        have hden : 0 < 1 + δ * dt j := by linarith [mul_nonneg hδ (hdt j)]
        have hle1 : dt j / (1 + δ * dt j) ≤ dt j :=
          div_le_self (hdt j) (by linarith [mul_nonneg hδ (hdt j)])
        have hge : dt j - δ * (dt j) ^ 2 ≤ dt j / (1 + δ * dt j) := by
          rw [le_div_iff₀ hden]; nlinarith [mul_nonneg hδ (pow_nonneg (hdt j) 3)]
        exact (abs_sub_le_iff.2 ⟨by linarith, by linarith [mul_nonneg hδ (sq_nonneg (dt j))]⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hdt j) (hdt_le j) 2) hδ)
    refine (mul_le_mul_of_nonneg_left hsum_bd hti.le).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ ht_pos.ne']
    linarith [mul_le_mul_of_nonneg_right hδ_le (sq_nonneg Md)]
  have hCt_sub_Γt : |(Dt * (Ct⁻¹ - Γt)).trace.re| ≤ si ^ 2 * Md * MB := by
    let At : Matrix (Fin t) (Fin t) ℂ := Ct + Bᴴ * Φ * B
    have hΦ_pd : Φ.PosDef := ricianPhi_posDef hδt hD
    have hAt_pd : At.PosDef :=
      hCt_pd.add_posSemidef (by simpa using hΦ_pd.posSemidef.mul_mul_conjTranspose_same Bᴴ)
    have hΓt_eq : At⁻¹ = Γt := by
      dsimp [At, Γt, Ct, Φ]; rw [ricianTildeGamma_def, ricianPhi_def]
      simp_rw [coe_real_smul_matrix]
    rw [← hΓt_eq, Matrix.inv_sub_inv_eq hAt_pd.isUnit hCt_pd.isUnit, add_sub_cancel_left, hΓt_eq]
    let Q := Dt * Ct⁻¹
    let X := Q * Bᴴ * pSqrt Φ
    let Y := Γt * Bᴴ * pSqrt Φ
    have hΓt_pd : Γt.PosDef := ricianTildeGamma_posDef hσ hδ hδt B hD hDt
    have hXY : Dt * (Ct⁻¹ * (Bᴴ * Φ * B) * Γt) = X * Yᴴ := by
      dsimp [X, Y, Q]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        pSqrt_conjTranspose, hΓt_pd.isHermitian.eq, Matrix.mul_assoc]
      congr 3
      calc Φ * (B * Γt) = (pSqrt Φ * pSqrt Φ) * (B * Γt) := by rw [pSqrt_mul_self hΦ_pd.posSemidef]
        _ = pSqrt Φ * (pSqrt Φ * (B * Γt)) := by rw [Matrix.mul_assoc]
    rw [hXY]
    have hQ_psd : Q.PosSemidef := by
      dsimp [Q]; rw [hQ_diag]; exact posSemidef_diagonal_ofReal fun j ↦
        mul_nonneg (hdt j) (inv_nonneg.2 (mul_nonneg hσ.le (by linarith [mul_nonneg hδ (hdt j)])))
    have hQ_le : Q ≤ (((si * Md : ℝ) : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)) := by
      have h1 : (((si * Md : ℝ) : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)) =
          Matrix.diagonal fun _ : Fin t ↦ ((si * Md : ℝ) : ℂ) := by
        ext j₁ j₂; by_cases h : j₁ = j₂ <;> simp [h]
      change Dt * Ct⁻¹ ≤ (((si * Md : ℝ) : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ))
      rw [hQ_diag, h1]; refine diagonal_ofReal_le fun j ↦ ?_
      have h1_le : (noiseVar * (1 + δ * dt j))⁻¹ ≤ si :=
        inv_anti₀ hσ (by nlinarith [mul_nonneg hδ (hdt j)])
      exact (mul_le_mul_of_nonneg_left h1_le (hdt j)).trans
        ((mul_le_mul_of_nonneg_right (hdt_le j) hsi.le).trans_eq (mul_comm _ _))
    have hΦ_le1 : Φ ≤ 1 := by
      dsimp [Φ]; rw [ricianPhi_def, coe_real_smul_matrix]
      exact inv_one_add_posSemidef_le_one (hD.smul hδt)
    have hfX : frobSq X ≤ (si * Md) ^ 2 * MB :=
      (frobSq_hermitian_mul_le hQ_psd.isHermitian.eq
        (sq_le_sq_smul_one_of_posSemidef hQ_psd (mul_nonneg hsi.le hMd) hQ_le)
        B hΦ_pd.posSemidef hΦ_le1).trans (mul_le_mul_of_nonneg_left hB_le (sq_nonneg _))
    have hΓt_le : Γt ≤ (((si : ℝ) : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)) := by
      dsimp [Γt, si]; rw [← ricianGamma_conjTranspose_eq_tildeGamma]
      exact ricianGamma_le_inv_smul_one hσ hδt hδ Bᴴ hDt hD
    have hfY : frobSq Y ≤ si ^ 2 * MB :=
      (frobSq_hermitian_mul_le hΓt_pd.isHermitian.eq
        (sq_le_sq_smul_one_of_posSemidef hΓt_pd.posSemidef hsi.le hΓt_le)
        B hΦ_pd.posSemidef hΦ_le1).trans (mul_le_mul_of_nonneg_left hB_le (sq_nonneg _))
    refine (abs_re_trace_mul_conjTranspose_le X Y).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    exact (mul_le_mul hfX hfY (frobSq_nonneg Y) (by positivity)).trans_eq (by ring)
  have hδt_diff : |noiseVar * δt - dBar| ≤ c2 * ti := by
    have hδt_eq : noiseVar * δt = ti * (noiseVar * (Dt * Γt).trace.re) := by
      have h2 := ((isRicianMatrixFixedPoint_iff _ _ _ _ _ _).1 hfp).2
      rw [Fintype.card_fin, one_div] at h2; rw [h2]; dsimp [Γt, ti]; ring
    have hsplit : noiseVar * δt - dBar =
        (ti * (noiseVar * (Dt * Ct⁻¹).trace.re) - dBar) -
          ti * (noiseVar * (Dt * (Ct⁻¹ - Γt)).trace.re) := by
      rw [hδt_eq, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
    rw [hsplit]; refine (abs_sub _ _).trans ?_
    have h2_bd : |ti * (noiseVar * (Dt * (Ct⁻¹ - Γt)).trace.re)| ≤ (si * Md * MB) * ti := by
      rw [abs_mul, abs_mul, abs_of_pos hti, abs_of_pos hσ]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hCt_sub_Γt hσ.le) hti.le).trans_eq ?_
      dsimp [si]; field_simp [hσ.ne']
    dsimp [c2]; linarith
  have hprod_bd : |noiseVar * (t : ℝ) * δ * δt - (t : ℝ) * δ * dBar| ≤ (cD * c2) * ti := by
    rw [show noiseVar * (t : ℝ) * δ * δt - (t : ℝ) * δ * dBar =
      ((t : ℝ) * δ) * (noiseVar * δt - dBar) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg ht_pos.le hδ)]
    exact (mul_le_mul htδ_le hδt_diff (abs_nonneg _) hcD_nn).trans_eq (by ring)
  let Φt : Matrix (Fin t) (Fin t) ℂ := ricianTildePhi δ Dt
  let N : Matrix (Fin r) (Fin r) ℂ := (δt : ℂ) • D + ((si : ℝ) : ℂ) • (B * Φt * Bᴴ)
  let M_sc : Matrix (Fin r) (Fin r) ℂ := ((si : ℝ) : ℂ) • M
  have hΦt_pd : Φt.PosDef := ricianTildePhi_posDef hδ hDt
  have hN_psd : N.PosSemidef := by
    change ((δt : ℂ) • D + ((si : ℝ) : ℂ) • (B * Φt * Bᴴ)).PosSemidef
    rw [coe_real_smul_matrix δt, coe_real_smul_matrix si]
    exact (hD.smul hδt).add ((hΦt_pd.posSemidef.mul_mul_conjTranspose_same B).smul hsi.le)
  have hM_psd : M_sc.PosSemidef := by
    change (((si : ℝ) : ℂ) • (B * Bᴴ + (dBar : ℂ) • D)).PosSemidef
    rw [coe_real_smul_matrix si, coe_real_smul_matrix dBar]
    exact ((Matrix.posSemidef_self_mul_conjTranspose B).add
      (hD.smul (mul_nonneg hti.le (Finset.sum_nonneg fun j _ ↦ hdt j)))).smul hsi.le
  have hneg_log_eq : -Real.log (((noiseVar : ℂ) • ricianGamma noiseVar δ δt B D Dt).det.re) =
      Real.log (1 + N).det.re := by
    let Aden := (noiseVar : ℂ) • (1 + (δt : ℂ) • D) + B * Φt * Bᴴ
    have hAden_pd : Aden.PosDef := by
      dsimp [Aden]
      exact ((Matrix.PosDef.one.add_posSemidef (hD.smul hδt)).smul hσ).add_posSemidef
        (hΦt_pd.posSemidef.mul_mul_conjTranspose_same B)
    have hAden_u : IsUnit Aden := hAden_pd.isUnit
    have h1N_eq : (1 : Matrix (Fin r) (Fin r) ℂ) + N = ((si : ℝ) : ℂ) • Aden := by
      dsimp [N, Aden, si]; ext i k; simp [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hσ.ne')]
      ring
    have hinv_eq : (noiseVar : ℂ) • ricianGamma noiseVar δ δt B D Dt = (1 + N)⁻¹ := by
      refine (Matrix.inv_eq_right_inv ?_).symm; rw [h1N_eq, ricianGamma_def]
      change (((si : ℝ) : ℂ) • Aden) * ((noiseVar : ℂ) • Aden⁻¹) = 1
      rw [smul_mul_smul_comm, ← Complex.ofReal_mul, show si * noiseVar = 1 from
        inv_mul_cancel₀ hσ.ne', Complex.ofReal_one, one_smul]
      exact Matrix.mul_nonsing_inv Aden ((Matrix.isUnit_iff_isUnit_det Aden).1 hAden_u)
    have hdiv := PaperLib.Matrix.PosDef.re_det_mul_inv_eq_div Matrix.PosDef.one
      (Matrix.PosDef.one.add_posSemidef hN_psd)
    simp only [Matrix.one_mul, Matrix.det_one, RCLike.one_re, one_div] at hdiv
    change ((1 + N)⁻¹).det.re = ((1 + N).det.re)⁻¹ at hdiv
    rw [hinv_eq, hdiv, Real.log_inv, neg_neg]
  have htr_NM : ∀ Z : Matrix (Fin r) (Fin r) ℂ, Z.PosSemidef → Z ≤ 1 →
      |((N - M_sc) * Z).trace.re| ≤ (cD * c2 + c3) * ti := by
    intro Z hZ hZ1
    let R : Matrix (Fin r) (Fin r) ℂ := B * (1 - Φt) * Bᴴ
    have hNM_eq : N - M_sc = ((δt - si * dBar : ℝ) : ℂ) • D - ((si : ℝ) : ℂ) • R := by
      dsimp [N, M_sc, M, R]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      ext i k; simp [Complex.ofReal_mul, Complex.ofReal_sub]; ring
    have h1_sub_Φt : (1 : Matrix (Fin t) (Fin t) ℂ) - Φt =
        Matrix.diagonal fun j ↦ (((δ * dt j / (1 + δ * dt j) : ℝ)) : ℂ) := by
      have hΦt_inv : Φt = Matrix.diagonal fun j ↦ (((1 + δ * dt j)⁻¹ : ℝ) : ℂ) := by
        dsimp [Φt]; rw [ricianTildePhi_def]; refine Matrix.inv_eq_right_inv ?_
        ext j₁ j₂; by_cases h : j₁ = j₂
        · subst h
          have hpos : (1 + δ * dt j₁) ≠ 0 := by linarith [mul_nonneg hδ (hdt j₁)]
          have hval : ((1 : ℂ) + (δ : ℂ) * (dt j₁ : ℂ)) * (((1 + δ * dt j₁)⁻¹ : ℝ) : ℂ) = 1 := by
            exact_mod_cast mul_inv_cancel₀ hpos
          simpa [Dt] using hval
        · simp [Dt, h]
      rw [hΦt_inv]; ext j₁ j₂; by_cases h : j₁ = j₂
      · subst h
        have hpos : (1 + δ * dt j₁) ≠ 0 := by linarith [mul_nonneg hδ (hdt j₁)]
        have hval : (1 : ℝ) - (1 + δ * dt j₁)⁻¹ = δ * dt j₁ / (1 + δ * dt j₁) := by
          field_simp [hpos]; ring
        have hvalC : (1 : ℂ) - (((1 + δ * dt j₁)⁻¹ : ℝ) : ℂ) =
            (((δ * dt j₁ / (1 + δ * dt j₁) : ℝ)) : ℂ) := by exact_mod_cast hval
        simpa using hvalC
      · simp [h]
    have hR_psd : R.PosSemidef := by
      dsimp [R]; rw [h1_sub_Φt]
      exact (posSemidef_diagonal_ofReal fun j ↦ div_nonneg (mul_nonneg hδ (hdt j))
        (by linarith [mul_nonneg hδ (hdt j)])).mul_mul_conjTranspose_same B
    have hR_le : R ≤ (((δ * Md : ℝ) : ℂ) • (B * Bᴴ)) := by
      rw [Matrix.le_iff]
      have hdiff : (((δ * Md : ℝ) : ℂ) • (B * Bᴴ)) - R =
          B * ((((δ * Md : ℝ) : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)) - (1 - Φt)) * Bᴴ := by
        dsimp [R]; simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hdiff]
      have hdiag_le : (1 : Matrix (Fin t) (Fin t) ℂ) - Φt ≤
          (((δ * Md : ℝ) : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)) := by
        have h1 : (((δ * Md : ℝ) : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ)) =
            Matrix.diagonal fun _ : Fin t ↦ ((δ * Md : ℝ) : ℂ) := by
          ext j₁ j₂; by_cases h : j₁ = j₂ <;> simp [h]
        rw [h1_sub_Φt, h1]; refine diagonal_ofReal_le fun j ↦
          (div_le_self (mul_nonneg hδ (hdt j)) (by linarith [mul_nonneg hδ (hdt j)])).trans
            (mul_le_mul_of_nonneg_left (hdt_le j) hδ)
      exact (Matrix.le_iff.1 hdiag_le).mul_mul_conjTranspose_same B
    have hDZ_nn : 0 ≤ (D * Z).trace.re := re_trace_mul_posSemidef_nonneg hD hZ
    have hDZ_le : (D * Z).trace.re ≤ D.trace.re := by
      simpa using re_trace_mul_posSemidef_le_of_le hD hZ1
    have hRZ_nn : 0 ≤ (R * Z).trace.re := re_trace_mul_posSemidef_nonneg hR_psd hZ
    have hRZ_le : (R * Z).trace.re ≤ (δ * Md) * MB := by
      have h1 : (R * Z).trace.re ≤ R.trace.re := by
        simpa using re_trace_mul_posSemidef_le_of_le hR_psd hZ1
      have h2 : R.trace.re ≤ (δ * Md) * frobSq B := by
        simpa [re_trace_mul_ofReal_smul, frobSq] using
          re_trace_mul_posSemidef_le_of_le Matrix.PosDef.one.posSemidef hR_le
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hB_le (mul_nonneg hδ hMd)))
    have hexp : ((N - M_sc) * Z).trace.re =
        (δt - si * dBar) * (D * Z).trace.re - si * (R * Z).trace.re := by
      rw [hNM_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub,
        Complex.sub_re]
      simp [Matrix.trace_smul, smul_eq_mul]
    rw [hexp]; refine (abs_sub _ _).trans ?_
    have ht1 : |(δt - si * dBar) * (D * Z).trace.re| ≤ (cD * c2) * ti := by
      have hscale : |δt - si * dBar| = si * |noiseVar * δt - dBar| := by
        rw [show δt - si * dBar = si * (noiseVar * δt - dBar) by dsimp [si]; field_simp [hσ.ne'],
          abs_mul, abs_of_pos hsi]
      rw [abs_mul, hscale, abs_of_nonneg hDZ_nn]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hδt_diff hsi.le) hDZ_le hDZ_nn
        (mul_nonneg hsi.le (by dsimp [c2]; positivity))).trans_eq (by dsimp [cD]; ring)
    have ht2 : |si * (R * Z).trace.re| ≤ c3 * ti := by
      rw [abs_mul, abs_of_pos hsi, abs_of_nonneg hRZ_nn]
      exact (mul_le_mul_of_nonneg_left (hRZ_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hδ_le hMd) hMB)) hsi.le).trans_eq (by dsimp [c3, cD]; ring)
    linarith
  have hlogNM_bd :
      |Real.log (1 + N).det.re - Real.log (1 + M_sc).det.re| ≤ (cD * c2 + c3) * ti := by
    have hb1 := (log_det_one_add_bounds hN_psd hM_psd).1
    have hb2 := (log_det_one_add_bounds hM_psd hN_psd).1
    have hZ1 := htr_NM (1 + M_sc)⁻¹ (Matrix.PosDef.one.add_posSemidef hM_psd).inv.posSemidef
      (inv_one_add_posSemidef_le_one hM_psd)
    have hZ2 := htr_NM (1 + N)⁻¹ (Matrix.PosDef.one.add_posSemidef hN_psd).inv.posSemidef
      (inv_one_add_posSemidef_le_one hN_psd)
    rw [show M_sc - N = -(N - M_sc) by abel, Matrix.neg_mul, Matrix.trace_neg,
      Complex.neg_re] at hb2
    exact abs_sub_le_iff.2 ⟨by linarith [(abs_le.1 hZ1).2], by linarith [(abs_le.1 hZ2).1]⟩
  have htot : ricianDetEquivalent noiseVar B D Dt δ δt - Real.log (1 + M_sc).det.re =
      (Real.log (1 + N).det.re - Real.log (1 + M_sc).det.re) +
        (Real.log ((1 + (δ : ℂ) • Dt).det.re) - (t : ℝ) * δ * dBar) -
        (noiseVar * (t : ℝ) * δ * δt - (t : ℝ) * δ * dBar) := by
    rw [ricianDetEquivalent_def, Fintype.card_fin, hneg_log_eq]; ring
  rw [htot]
  refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  dsimp [cD, c2, c3, si, ti] at hlogNM_bd hlogDt_bd hprod_bd ⊢
  linarith

private lemma iidComplexMatrix_eq_map_cols (r t : ℕ) (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    iidComplexMatrix r t ν =
      (Measure.pi fun _ : Fin t ↦ Measure.pi fun _ : Fin r ↦ ν).map
        (fun cols ↦ Matrix.of fun i j ↦ cols j i) := by
  let swap : (Fin t → Fin r → ℂ) → (Fin r × Fin t → ℂ) := fun cols p ↦ cols p.2 p.1
  have hm_swap : Measurable swap :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  have hm_mat : Measurable (fun f : Fin r × Fin t → ℂ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  have hpi : (Measure.pi fun _ : Fin t ↦ Measure.pi fun _ : Fin r ↦ ν).map swap =
      Measure.pi fun _ : Fin r × Fin t ↦ ν := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    symm
    have hpre : swap ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j : Fin t ↦ Set.univ.pi fun i : Fin r ↦ s (i, j) := by
      ext cols; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, swap]
      exact ⟨fun h j i ↦ h (i, j), fun h ⟨i, j⟩ ↦ h j i⟩
    rw [Measure.map_apply hm_swap (.univ_pi hs), hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Finset.prod_comm]
    exact Fintype.prod_prod_type fun p : Fin r × Fin t ↦ ν (s p)
  rw [iidComplexMatrix_def, ← hpi, Measure.map_map hm_mat hm_swap]; rfl

private lemma integrable_and_integral_eval_pi {ι α E : Type*} [Fintype ι] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → E} (hg : Integrable g μ) (i : ι) :
    Integrable (fun f : ι → α ↦ g (f i)) (Measure.pi fun _ : ι ↦ μ) ∧
      (∫ f, g (f i) ∂Measure.pi fun _ : ι ↦ μ) = ∫ a, g a ∂μ := by
  have heval := (measurePreserving_eval (fun _ : ι ↦ μ) i).map_eq
  have hmap : Integrable g ((Measure.pi fun _ : ι ↦ μ).map (Function.eval i)) := by rwa [heval]
  have hmeas : AEStronglyMeasurable g ((Measure.pi fun _ : ι ↦ μ).map (Function.eval i)) := by
    rw [heval]; exact hg.aestronglyMeasurable
  have hint : Integrable (fun f : ι → α ↦ g (f i)) (Measure.pi fun _ : ι ↦ μ) :=
    (integrable_map_measure hmeas (measurable_pi_apply i).aemeasurable).1 hmap
  refine ⟨hint, ?_⟩
  have hint_eq := integral_map (μ := Measure.pi fun _ : ι ↦ μ)
    (measurable_pi_apply i).aemeasurable hmeas
  rw [heval] at hint_eq; exact hint_eq.symm

private lemma integral_norm_sq_sum_of_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Y : ι → Ω → ℂ}
    (hindep : iIndepFun Y P) (hY_int : ∀ j, Integrable (Y j) P)
    (hY_sq : ∀ j, Integrable (fun ω ↦ ‖Y j ω‖ ^ 2) P)
    (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0) :
    Integrable (fun ω ↦ ‖∑ j : ι, Y j ω‖ ^ 2) P ∧
      (∫ ω, ‖∑ j : ι, Y j ω‖ ^ 2 ∂P) = ∑ j : ι, ∫ ω, ‖Y j ω‖ ^ 2 ∂P := by
  classical
  have hmul_int : ∀ j j' : ι, Integrable (fun ω ↦ Y j ω * star (Y j' ω)) P := fun j j' ↦ by
    refine ((hY_sq j).add (hY_sq j')).mono'
      ((hY_int j).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable (hY_int j').aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ‖Y j ω * star (Y j' ω)‖ ≤ ‖Y j ω‖ ^ 2 + ‖Y j' ω‖ ^ 2
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖Y j ω‖ - ‖Y j' ω‖),
      mul_nonneg (norm_nonneg (Y j ω)) (norm_nonneg (Y j' ω))]
  have hre_int : ∀ j j' : ι, Integrable (fun ω ↦ (Y j ω * star (Y j' ω)).re) P := fun j j' ↦
    Complex.reCLM.integrable_comp (hmul_int j j')
  have hpt : (fun ω ↦ ‖∑ j : ι, Y j ω‖ ^ 2) =
      fun ω ↦ ∑ j : ι, ∑ j' : ι, (Y j ω * star (Y j' ω)).re := by
    funext ω
    rw [← re_mul_star_self, star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
  have hsum_int : Integrable (fun ω ↦ ‖∑ j : ι, Y j ω‖ ^ 2) P := by
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun j' _ ↦ hre_int j j'
  refine ⟨hsum_int, ?_⟩
  rw [hpt, integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun j' _ ↦ hre_int j j']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j' _ ↦ hre_int j j', Finset.sum_eq_single j]
  · simp_rw [re_mul_star_self]
  · intro j' _ hne
    have hind : IndepFun (Y j) (fun ω ↦ star (Y j' ω)) P :=
      (hindep.indepFun (Ne.symm hne)).comp measurable_id continuous_star.measurable
    have hmul0 : ∫ ω, Y j ω * star (Y j' ω) ∂P = 0 := by
      have h := hind.integral_mul_eq_mul_integral (hY_int j).aestronglyMeasurable
        (continuous_star.comp_aestronglyMeasurable (hY_int j').aestronglyMeasurable)
      change ∫ ω, Y j ω * star (Y j' ω) ∂P =
        (∫ ω, Y j ω ∂P) * (∫ ω, star (Y j' ω) ∂P) at h
      rw [h, hY_mean j, zero_mul]
    have hre0 := Complex.reCLM.integral_comp_comm (hmul_int j j')
    change ∫ ω, (Y j ω * star (Y j' ω)).re ∂P = (∫ ω, Y j ω * star (Y j' ω) ∂P).re at hre0
    rw [hre0, hmul0, Complex.zero_re]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private def colCenteredSummand {r : ℕ} (b₁ b₂ : ℂ) (a₁ a₂ : ℝ) (i k : Fin r)
    (v : Fin r → ℂ) : ℂ :=
  (b₁ * (a₂ : ℂ)) * star (v k) + (star b₂ * (a₁ : ℂ)) * v i +
    ((a₁ * a₂ : ℝ) : ℂ) * (v i * star (v k) - if i = k then 1 else 0)

private lemma col_summand_moments {r : ℕ} {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν_mean : ∫ z, z ∂ν = 0) (hν_var : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hν₄ : MemLp id 4 ν)
    (b₁ b₂ : ℂ) (a₁ a₂ : ℝ) (i k : Fin r) :
    let μ_col := Measure.pi fun _ : Fin r ↦ ν
    let Z := colCenteredSummand b₁ b₂ a₁ a₂ i k
    Measurable Z ∧ Integrable Z μ_col ∧ (∫ v, Z v ∂μ_col = 0) ∧
      Integrable (fun v ↦ ‖Z v‖ ^ 2) μ_col ∧
      (∫ v, ‖Z v‖ ^ 2 ∂μ_col) ≤
        3 * (‖b₁‖ ^ 2 * a₂ ^ 2 + ‖b₂‖ ^ 2 * a₁ ^ 2 +
          (a₁ * a₂) ^ 2 * (2 * (∫ z, ‖z‖ ^ 4 ∂ν) + 2)) := by
  intro μ_col Z
  have hν₂ : MemLp id 2 ν := hν₄.mono_exponent (by norm_num)
  have hν₁ : Integrable (fun z : ℂ ↦ z) ν := hν₄.integrable (by norm_num)
  have hν_sq : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) ν := hν₂.integrable_norm_pow'
  have hν_p4 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) ν := hν₄.integrable_norm_pow'
  have hZ_cont : Continuous Z :=
    ((continuous_const.mul (continuous_star.comp (continuous_apply k))).add
      (continuous_const.mul (continuous_apply i))).add
      (continuous_const.mul
        (((continuous_apply i).mul (continuous_star.comp (continuous_apply k))).sub
          continuous_const))
  obtain ⟨hvi_int, hvi_mean⟩ := integrable_and_integral_eval_pi (ι := Fin r) hν₁ i
  obtain ⟨hvk_int, hvk_mean⟩ := integrable_and_integral_eval_pi (ι := Fin r) hν₁ k
  obtain ⟨hvi_sq_int, hvi_sq_eq⟩ := integrable_and_integral_eval_pi (ι := Fin r) hν_sq i
  obtain ⟨hvk_sq_int, hvk_sq_eq⟩ := integrable_and_integral_eval_pi (ι := Fin r) hν_sq k
  obtain ⟨hvi_p4_int, hvi_p4_eq⟩ := integrable_and_integral_eval_pi (ι := Fin r) hν_p4 i
  obtain ⟨hvk_p4_int, hvk_p4_eq⟩ := integrable_and_integral_eval_pi (ι := Fin r) hν_p4 k
  have hv_star_int : Integrable (fun v : Fin r → ℂ ↦ star (v k)) μ_col := by
    simpa [Complex.star_def] using (Complex.conjCLE.toContinuousLinearMap).integrable_comp hvk_int
  have hv_star_mean : ∫ v, star (v k) ∂μ_col = 0 := by
    change ∫ v, (starRingEnd ℂ) (v k) ∂μ_col = 0
    rw [integral_conj, hvk_mean, hν_mean, map_zero]
  have hmul_ik_int : Integrable (fun v : Fin r → ℂ ↦ v i * star (v k)) μ_col := by
    refine (hvi_sq_int.add hvk_sq_int).mono'
      (hvi_int.aestronglyMeasurable.mul hv_star_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    change ‖v i * star (v k)‖ ≤ ‖v i‖ ^ 2 + ‖v k‖ ^ 2
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖v i‖ - ‖v k‖), mul_nonneg (norm_nonneg (v i)) (norm_nonneg (v k))]
  have hmul_ik_mean : ∫ v, (v i * star (v k) - if i = k then 1 else 0) ∂μ_col = 0 := by
    rw [integral_sub hmul_ik_int (integrable_const _), integral_const, probReal_univ, one_smul]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]
      have hpt : (fun v : Fin r → ℂ ↦ v i * star (v i)) =
          fun v ↦ ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        funext v; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hof := Complex.ofRealCLM.integral_comp_comm hvi_sq_int
      change ∫ v, ((‖v i‖ ^ 2 : ℝ) : ℂ) ∂μ_col = ((∫ v, ‖v i‖ ^ 2 ∂μ_col : ℝ) : ℂ) at hof
      rw [hpt, hof, hvi_sq_eq, hν_var]; simp
    · simp only [hik, ↓reduceIte, sub_zero]
      have hind_coord := iIndepFun_pi (μ := fun _ : Fin r ↦ ν)
        (X := fun _ (z : ℂ) ↦ z) (fun _ ↦ aemeasurable_id)
      have hind : IndepFun (fun v : Fin r → ℂ ↦ v i) (fun v : Fin r → ℂ ↦ star (v k)) μ_col :=
        (hind_coord.indepFun hik).comp measurable_id continuous_star.measurable
      have h := hind.integral_mul_eq_mul_integral hvi_int.aestronglyMeasurable
        hv_star_int.aestronglyMeasurable
      change ∫ v, v i * star (v k) ∂μ_col =
        (∫ v, v i ∂μ_col) * (∫ v, star (v k) ∂μ_col) at h
      rw [h, hvi_mean, hν_mean, zero_mul]
  let g₁ : (Fin r → ℂ) → ℂ := fun v ↦ (b₁ * (a₂ : ℂ)) * star (v k)
  let g₂ : (Fin r → ℂ) → ℂ := fun v ↦ (star b₂ * (a₁ : ℂ)) * v i
  let g₃ : (Fin r → ℂ) → ℂ := fun v ↦
    ((a₁ * a₂ : ℝ) : ℂ) * (v i * star (v k) - if i = k then 1 else 0)
  have hg₁ : Integrable g₁ μ_col := hv_star_int.const_mul _
  have hg₂ : Integrable g₂ μ_col := hvi_int.const_mul _
  have hg₃ : Integrable g₃ μ_col := (hmul_ik_int.sub (integrable_const _)).const_mul _
  have hg₁₂ : Integrable (fun v ↦ g₁ v + g₂ v) μ_col := hg₁.add hg₂
  have hZ_int : Integrable Z μ_col := hg₁₂.add hg₃
  have hZ_mean : ∫ v, Z v ∂μ_col = 0 := by
    change ∫ v, ((g₁ v + g₂ v) + g₃ v) ∂μ_col = 0
    rw [integral_add hg₁₂ hg₃, integral_add hg₁ hg₂]
    change (∫ v, (b₁ * (a₂ : ℂ)) * star (v k) ∂μ_col) +
      (∫ v, (star b₂ * (a₁ : ℂ)) * v i ∂μ_col) +
      (∫ v, ((a₁ * a₂ : ℝ) : ℂ) * (v i * star (v k) - if i = k then 1 else 0) ∂μ_col) = 0
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      hv_star_mean, hvi_mean, hν_mean, hmul_ik_mean]
    simp
  let d₁ : (Fin r → ℂ) → ℝ := fun v ↦ ‖b₁‖ ^ 2 * a₂ ^ 2 * ‖v k‖ ^ 2
  let d₂ : (Fin r → ℂ) → ℝ := fun v ↦ ‖b₂‖ ^ 2 * a₁ ^ 2 * ‖v i‖ ^ 2
  let d₃_in : (Fin r → ℂ) → ℝ := fun v ↦ ‖v i‖ ^ 4 + ‖v k‖ ^ 4
  let d₃ : (Fin r → ℂ) → ℝ := fun v ↦ (a₁ * a₂) ^ 2 * (d₃_in v + 2)
  have hd₁ : Integrable d₁ μ_col := hvk_sq_int.const_mul _
  have hd₂ : Integrable d₂ μ_col := hvi_sq_int.const_mul _
  have hd₁₂ : Integrable (fun v ↦ d₁ v + d₂ v) μ_col := hd₁.add hd₂
  have hd₃_in : Integrable d₃_in μ_col := hvi_p4_int.add hvk_p4_int
  have hd₃_add : Integrable (fun v ↦ d₃_in v + 2) μ_col := hd₃_in.add (integrable_const _)
  have hd₃ : Integrable d₃ μ_col := hd₃_add.const_mul _
  have hd₁₂₃ : Integrable (fun v ↦ (d₁ v + d₂ v) + d₃ v) μ_col := hd₁₂.add hd₃
  let dom : (Fin r → ℂ) → ℝ := fun v ↦ 3 * ((d₁ v + d₂ v) + d₃ v)
  have hdom_int : Integrable dom μ_col := hd₁₂₃.const_mul _
  have hpt_le : ∀ v : Fin r → ℂ, ‖Z v‖ ^ 2 ≤ dom v := fun v ↦ by
    let u₁ : ℂ := g₁ v
    let u₂ : ℂ := g₂ v
    let u₃ : ℂ := g₃ v
    have htri : ‖u₁ + u₂ + u₃‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h3sq : ‖u₁ + u₂ + u₃‖ ^ 2 ≤ 3 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (by linarith [sq_nonneg (‖u₁‖ - ‖u₂‖), sq_nonneg (‖u₂‖ - ‖u₃‖), sq_nonneg (‖u₃‖ - ‖u₁‖)])
    have hu₁ : ‖u₁‖ ^ 2 = d₁ v := by
      dsimp [u₁, g₁, d₁]; simp [mul_pow, sq_abs]
    have hu₂ : ‖u₂‖ ^ 2 = d₂ v := by
      dsimp [u₂, g₂, d₂]; simp [mul_pow, sq_abs]
    have hu₃ : ‖u₃‖ ^ 2 ≤ d₃ v := by
      let w : ℂ := if i = k then 1 else 0
      have hw : ‖w‖ ^ 2 ≤ 1 := by dsimp [w]; split_ifs <;> norm_num
      have hsub : ‖v i * star (v k) - w‖ ^ 2 ≤ ‖v i‖ ^ 4 + ‖v k‖ ^ 4 + 2 := by
        have h1 : ‖v i * star (v k) - w‖ ^ 2 ≤ (‖v i * star (v k)‖ + ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        have h2 : (‖v i * star (v k)‖ + ‖w‖) ^ 2 ≤ 2 * ‖v i * star (v k)‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
          linarith [sq_nonneg (‖v i * star (v k)‖ - ‖w‖)]
        have h12 := h1.trans h2
        rw [norm_mul, norm_star, mul_pow] at h12
        nlinarith [h12, hw, sq_nonneg (‖v i‖ ^ 2 - ‖v k‖ ^ 2)]
      have hnorm3 : ‖u₃‖ ^ 2 = (a₁ * a₂) ^ 2 * ‖v i * star (v k) - w‖ ^ 2 := by
        dsimp [u₃, g₃, w]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hnorm3]; exact mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
    change ‖u₁ + u₂ + u₃‖ ^ 2 ≤ dom v
    dsimp [dom]; linarith
  have hZ_sq_int : Integrable (fun v ↦ ‖Z v‖ ^ 2) μ_col :=
    hdom_int.mono' ((continuous_norm.pow 2).comp hZ_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le v)
  refine ⟨hZ_cont.measurable, hZ_int, hZ_mean, hZ_sq_int, ?_⟩
  refine (integral_mono hZ_sq_int hdom_int hpt_le).trans_eq ?_
  change (∫ v, 3 * ((d₁ v + d₂ v) + d₃ v) ∂μ_col) = _
  rw [integral_const_mul, integral_add hd₁₂ hd₃, integral_add hd₁ hd₂]
  have hd₃_eq : ∫ v, d₃ v ∂μ_col = (a₁ * a₂) ^ 2 * (2 * (∫ z, ‖z‖ ^ 4 ∂ν) + 2) := by
    change ∫ v, (a₁ * a₂) ^ 2 * (d₃_in v + 2) ∂μ_col = _
    rw [integral_const_mul, integral_add hd₃_in (integrable_const _), integral_const,
      probReal_univ, one_smul]
    change (a₁ * a₂) ^ 2 * ((∫ v, (‖v i‖ ^ 4 + ‖v k‖ ^ 4) ∂μ_col) + 2) = _
    rw [integral_add hvi_p4_int hvk_p4_int, hvi_p4_eq, hvk_p4_eq]; ring
  rw [hd₃_eq]
  dsimp [d₁, d₂]
  rw [integral_const_mul, integral_const_mul, hvk_sq_eq, hvi_sq_eq, hν_var]; ring

private lemma stochastic_cap_sub_log_mean_le {r t : ℕ} (ht : 1 ≤ t) {noiseVar : ℝ}
    (hσ : 0 < noiseVar) {ν : Measure ℂ} [IsProbabilityMeasure ν]
    (hν_mean : ∫ z, z ∂ν = 0) (hν_var : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hν₄ : MemLp id 4 ν)
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) {dt : Fin t → ℝ}
    (hdt : ∀ j, 0 ≤ dt j) {Md : ℝ} (hMd : 0 ≤ Md) (hdt_le : ∀ j, dt j ≤ Md)
    (B : Matrix (Fin r) (Fin t) ℂ) {MB : ℝ} (hB_le : frobSq B ≤ MB) :
    let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
    let dBar : ℝ := (t : ℝ)⁻¹ * ∑ j : Fin t, dt j
    let M : Matrix (Fin r) (Fin r) ℂ := B * Bᴴ + (dBar : ℂ) • D
    |(∫ X, ricianLogDetCap noiseVar (ricianChannelMatrix B d dt X) ∂iidComplexMatrix r t ν) -
        Real.log (1 + ((noiseVar⁻¹ : ℝ) : ℂ) • M).det.re| ≤
      (noiseVar⁻¹ ^ 2 * ∑ i : Fin r, ∑ k : Fin r,
        3 * ((d k + d i) * Md * MB +
          d i * d k * Md ^ 2 * (2 * (∫ z, ‖z‖ ^ 4 ∂ν) + 2))) * (t : ℝ)⁻¹ := by
  intro D dBar M
  let ti := (t : ℝ)⁻¹
  let m4 := 2 * (∫ z, ‖z‖ ^ 4 ∂ν) + 2
  let C0 : Fin r → Fin r → ℝ := fun i k ↦ 3 * ((d k + d i) * Md * MB + d i * d k * Md ^ 2 * m4)
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hti_nn : 0 ≤ ti := inv_nonneg.2 ht_pos.le
  let μ_col := Measure.pi fun _ : Fin r ↦ ν
  let μ_cols := Measure.pi fun _ : Fin t ↦ μ_col
  let colMat : (Fin t → Fin r → ℂ) → Matrix (Fin r) (Fin t) ℂ :=
    fun cols ↦ Matrix.of fun i j ↦ cols j i
  have hm_colMat : Measurable colMat :=
    Measurable.of_eval_matrix _ fun i j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j)
  let α : Fin r → Fin t → ℝ := fun i j ↦
    (Real.sqrt (t : ℝ))⁻¹ * Real.sqrt (d i) * Real.sqrt (dt j)
  have hα_sq : ∀ i j, (α i j) ^ 2 = ti * d i * dt j := fun i j ↦ by
    dsimp [α, ti]
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt ht_pos.le, Real.sq_sqrt (hd i),
      Real.sq_sqrt (hdt j)]
  let Z : Fin r → Fin r → Fin t → (Fin r → ℂ) → ℂ := fun i k j ↦
    colCenteredSummand (B i j) (B k j) (α i j) (α k j) i k
  let Y : Fin r → Fin r → Fin t → (Fin t → Fin r → ℂ) → ℂ := fun i k j cols ↦ Z i k j (cols j)
  have hZ_props := fun i k j ↦ col_summand_moments hν_mean hν_var hν₄ (B i j) (B k j)
    (α i j) (α k j) i k
  have hY_int : ∀ i k j, Integrable (Y i k j) μ_cols := fun i k j ↦
    (integrable_and_integral_eval_pi (hZ_props i k j).2.1 j).1
  have hY_mean : ∀ i k j, ∫ cols, Y i k j cols ∂μ_cols = 0 := fun i k j ↦ by
    rw [(integrable_and_integral_eval_pi (hZ_props i k j).2.1 j).2, (hZ_props i k j).2.2.1]
  have hY_sq : ∀ i k j, Integrable (fun cols ↦ ‖Y i k j cols‖ ^ 2) μ_cols ∧
      (∫ cols, ‖Y i k j cols‖ ^ 2 ∂μ_cols) = ∫ v, ‖Z i k j v‖ ^ 2 ∂μ_col := fun i k j ↦
    integrable_and_integral_eval_pi (hZ_props i k j).2.2.2.1 j
  have hsumY_int : ∀ i k, Integrable (fun cols ↦ ∑ j : Fin t, Y i k j cols) μ_cols := fun i k ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hY_int i k j
  have hsumY_mean : ∀ i k, ∫ cols, (∑ j : Fin t, Y i k j cols) ∂μ_cols = 0 := fun i k ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hY_int i k j]; simp [hY_mean i k]
  have hrow_le : ∀ i : Fin r, ∑ j : Fin t, ‖B i j‖ ^ 2 ≤ MB := fun i ↦ by
    refine (Finset.single_le_sum (f := fun i' : Fin r ↦ ∑ j : Fin t, ‖B i' j‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans ?_
    rwa [← frobSq_eq_sum]
  have hsumY_sq : ∀ i k, Integrable (fun cols ↦ ‖∑ j : Fin t, Y i k j cols‖ ^ 2) μ_cols ∧
      (∫ cols, ‖∑ j : Fin t, Y i k j cols‖ ^ 2 ∂μ_cols) ≤ C0 i k * ti := fun i k ↦ by
    obtain ⟨hint_sq, heq_sq⟩ := integral_norm_sq_sum_of_indep
      (iIndepFun_pi fun j ↦ (hZ_props i k j).1.aemeasurable) (hY_int i k)
      (fun j ↦ (hY_sq i k j).1) (hY_mean i k)
    refine ⟨hint_sq, heq_sq.le.trans ?_⟩
    have hle_j : ∀ j : Fin t, ∫ cols, ‖Y i k j cols‖ ^ 2 ∂μ_cols ≤
        3 * ((ti * d k * Md) * ‖B i j‖ ^ 2 + (ti * d i * Md) * ‖B k j‖ ^ 2 +
          ti ^ 2 * d i * d k * Md ^ 2 * m4) := fun j ↦ by
      rw [(hY_sq i k j).2]; refine (hZ_props i k j).2.2.2.2.trans ?_
      have h1 : (α k j) ^ 2 ≤ ti * d k * Md := by
        rw [hα_sq k j]; exact mul_le_mul_of_nonneg_left (hdt_le j) (mul_nonneg hti_nn (hd k))
      have h2 : (α i j) ^ 2 ≤ ti * d i * Md := by
        rw [hα_sq i j]; exact mul_le_mul_of_nonneg_left (hdt_le j) (mul_nonneg hti_nn (hd i))
      have h3 : (α i j * α k j) ^ 2 ≤ ti ^ 2 * d i * d k * Md ^ 2 := by
        rw [mul_pow]
        exact (mul_le_mul h2 h1 (sq_nonneg _)
          (mul_nonneg (mul_nonneg hti_nn (hd i)) hMd)).trans_eq (by ring)
      have hm4_nn : 0 ≤ m4 := by
        have : 0 ≤ ∫ z, ‖z‖ ^ 4 ∂ν := integral_nonneg fun _ ↦ by positivity
        dsimp [m4]; linarith
      dsimp [m4] at hm4_nn ⊢
      linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖B i j‖),
        mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖B k j‖), mul_le_mul_of_nonneg_right h3 hm4_nn]
    refine (Finset.sum_le_sum fun j _ ↦ hle_j j).trans ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hrow_le i) (mul_nonneg (mul_nonneg hti_nn (hd k)) hMd))
      (mul_le_mul_of_nonneg_left (hrow_le k) (mul_nonneg (mul_nonneg hti_nn (hd i)) hMd))) le_rfl)
      (by norm_num)).trans_eq ?_
    dsimp [C0, ti]; field_simp [ht_pos.ne']
  let M_sc : Matrix (Fin r) (Fin r) ℂ := ((noiseVar⁻¹ : ℝ) : ℂ) • M
  have hD : D.PosSemidef := posSemidef_diagonal_ofReal hd
  have hM_psd : M_sc.PosSemidef := by
    change (((noiseVar⁻¹ : ℝ) : ℂ) • (B * Bᴴ + (dBar : ℂ) • D)).PosSemidef
    rw [coe_real_smul_matrix noiseVar⁻¹, coe_real_smul_matrix dBar]
    exact ((Matrix.posSemidef_self_mul_conjTranspose B).add
      (hD.smul (mul_nonneg hti_nn (Finset.sum_nonneg fun j _ ↦ hdt j)))).smul (inv_nonneg.2 hσ.le)
  let V : Matrix (Fin r) (Fin r) ℂ := (1 + M_sc)⁻¹
  let S := fun cols ↦ ricianChannelMatrix B d dt (colMat cols)
  have hentry_diff : ∀ (cols : Fin t → Fin r → ℂ) (i k : Fin r),
      (S cols * (S cols)ᴴ - M) i k = ∑ j : Fin t, Y i k j cols := fun cols i k ↦ by
    have hM_ik : M i k = ∑ j : Fin t,
        (B i j * star (B k j) + if i = k then ((ti * d i * dt j : ℝ) : ℂ) else 0) := by
      change (B * Bᴴ) i k + (dBar : ℂ) * D i k = _
      rw [Matrix.mul_apply, Finset.sum_add_distrib]; simp_rw [Matrix.conjTranspose_apply]
      congr 1; dsimp [dBar, D, ti]
      by_cases hik : i = k
      · subst hik
        simp only [Matrix.diagonal_apply_eq, ↓reduceIte, Complex.ofReal_mul,
          Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · simp [hik]
    rw [Matrix.sub_apply, Matrix.mul_apply, hM_ik, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply]
    have hrc : ∀ i', S cols i' j = B i' j + (α i' j : ℂ) * cols j i' := fun i' ↦ by
      dsimp [S, α, colMat]; rw [ricianChannelMatrix_apply, Matrix.of_apply]; push_cast; ring
    rw [hrc i, hrc k]; dsimp [Y, Z, colCenteredSummand]
    by_cases hik : i = k
    · subst hik; rw [← hα_sq i j]
      simp only [↓reduceIte, map_add, map_mul, Complex.conj_ofReal]; push_cast; ring
    · simp only [hik, ↓reduceIte, sub_zero, map_add, map_mul, Complex.conj_ofReal]; push_cast; ring
  let capFn : Matrix (Fin r) (Fin t) ℂ → ℝ :=
    fun X ↦ ricianLogDetCap noiseVar (ricianChannelMatrix B d dt X)
  have hcap_int : Integrable capFn (iidComplexMatrix r t ν) :=
    integrable_ricianLogDetCap_iid hσ (hν₄.mono_exponent (by norm_num)) B d dt
  have hmap_eq : iidComplexMatrix r t ν = μ_cols.map colMat := iidComplexMatrix_eq_map_cols r t ν
  have hcap_eq_cols : (∫ X, capFn X ∂iidComplexMatrix r t ν) =
      ∫ cols, capFn (colMat cols) ∂μ_cols := by
    have hmeas : AEStronglyMeasurable capFn (μ_cols.map colMat) := by
      rw [← hmap_eq]; exact hcap_int.aestronglyMeasurable
    rw [hmap_eq, integral_map hm_colMat.aemeasurable hmeas]
  have hcap_cols_int : Integrable (fun cols ↦ capFn (colMat cols)) μ_cols := by
    rw [hmap_eq] at hcap_int
    exact (integrable_map_measure hcap_int.aestronglyMeasurable hm_colMat.aemeasurable).1 hcap_int
  let linFn : (Fin t → Fin r → ℂ) → ℝ := fun cols ↦
    (((((noiseVar⁻¹ : ℝ) : ℂ) • (S cols * (S cols)ᴴ) - M_sc) * V).trace.re)
  let quadFn : (Fin t → Fin r → ℂ) → ℝ := fun cols ↦
    frobSq ((((noiseVar⁻¹ : ℝ) : ℂ) • (S cols * (S cols)ᴴ)) - M_sc)
  have hlin_eq : linFn = fun cols ↦ ∑ i : Fin r, ∑ k : Fin r,
      noiseVar⁻¹ * ((∑ j : Fin t, Y i k j cols) * V k i).re := by
    funext cols; dsimp only [linFn, M_sc]; rw [← smul_sub, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_apply, hentry_diff cols i k, smul_eq_mul, mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hlin_int_and_zero : Integrable linFn μ_cols ∧ ∫ cols, linFn cols ∂μ_cols = 0 := by
    rw [hlin_eq]
    have hterm_int : ∀ i k : Fin r, Integrable
        (fun cols ↦ noiseVar⁻¹ * ((∑ j : Fin t, Y i k j cols) * V k i).re) μ_cols := fun i k ↦
      (Complex.reCLM.integrable_comp ((hsumY_int i k).mul_const (V k i))).const_mul _
    refine ⟨integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_int i k, ?_⟩
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_int i k]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int i k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul]
    have hre := Complex.reCLM.integral_comp_comm ((hsumY_int i k).mul_const (V k i))
    change (∫ cols, ((∑ j : Fin t, Y i k j cols) * V k i).re ∂μ_cols) =
      (∫ cols, (∑ j : Fin t, Y i k j cols) * V k i ∂μ_cols).re at hre
    rw [hre, integral_mul_const, hsumY_mean i k, zero_mul, Complex.zero_re, mul_zero]
  have hquad_eq : quadFn = fun cols ↦
      noiseVar⁻¹ ^ 2 * ∑ i : Fin r, ∑ k : Fin r, ‖∑ j : Fin t, Y i k j cols‖ ^ 2 := by
    funext cols; dsimp only [quadFn, M_sc]; rw [← smul_sub, frobSq_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_apply, hentry_diff cols i k, smul_eq_mul, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hquad_int : Integrable quadFn μ_cols := by
    rw [hquad_eq]; exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hsumY_sq i k).1).const_mul _
  have hpt_bds : ∀ cols : Fin t → Fin r → ℂ,
      capFn (colMat cols) - Real.log (1 + M_sc).det.re ≤ linFn cols ∧
        linFn cols - quadFn cols ≤ capFn (colMat cols) - Real.log (1 + M_sc).det.re := fun cols ↦ by
    have hA_psd : (((noiseVar⁻¹ : ℝ) : ℂ) • (S cols * (S cols)ᴴ)).PosSemidef := by
      rw [coe_real_smul_matrix]
      exact (Matrix.posSemidef_self_mul_conjTranspose (S cols)).smul (inv_nonneg.2 hσ.le)
    obtain ⟨hb1, hb2⟩ := log_det_one_add_bounds hA_psd hM_psd
    change 0 ≤ linFn cols - (capFn (colMat cols) - Real.log (1 + M_sc).det.re) at hb1
    change linFn cols - (capFn (colMat cols) - Real.log (1 + M_sc).det.re) ≤ quadFn cols at hb2
    exact ⟨by linarith, by linarith⟩
  have hdiff_int : Integrable (fun cols ↦ capFn (colMat cols) - Real.log (1 + M_sc).det.re)
      μ_cols := hcap_cols_int.sub (integrable_const _)
  have hint_diff_eq : (∫ cols, (capFn (colMat cols) - Real.log (1 + M_sc).det.re) ∂μ_cols) =
      (∫ X, capFn X ∂iidComplexMatrix r t ν) - Real.log (1 + M_sc).det.re := by
    rw [integral_sub hcap_cols_int (integrable_const _), integral_const, probReal_univ,
      one_smul, hcap_eq_cols]
  have hup_int : (∫ X, capFn X ∂iidComplexMatrix r t ν) - Real.log (1 + M_sc).det.re ≤ 0 := by
    rw [← hint_diff_eq, ← hlin_int_and_zero.2]
    exact integral_mono hdiff_int hlin_int_and_zero.1 fun cols ↦ (hpt_bds cols).1
  have hlo_int : -(∫ cols, quadFn cols ∂μ_cols) ≤
      (∫ X, capFn X ∂iidComplexMatrix r t ν) - Real.log (1 + M_sc).det.re := by
    have h := integral_mono (f := fun cols ↦ linFn cols - quadFn cols)
      (hlin_int_and_zero.1.sub hquad_int) hdiff_int fun cols ↦ (hpt_bds cols).2
    rwa [integral_sub hlin_int_and_zero.1 hquad_int, hlin_int_and_zero.2, zero_sub,
      hint_diff_eq] at h
  refine (abs_le.2 ⟨hlo_int, hup_int.trans (integral_nonneg fun _ ↦ frobSq_nonneg _)⟩).trans ?_
  rw [hquad_eq, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ (hsumY_sq i k).1]
  have hsum_le : (∑ i : Fin r, ∫ cols, ∑ k : Fin r, ‖∑ j : Fin t, Y i k j cols‖ ^ 2 ∂μ_cols) ≤
      (∑ i : Fin r, ∑ k : Fin r, C0 i k) * ti := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hsumY_sq i k).1, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ (hsumY_sq i k).2
  exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq
    (by dsimp [C0, m4, ti]; ring)

/-- Fixed-`r`, large-`t` `O(t⁻¹)` deterministic equivalent approximation for the Rician ergodic
mutual information under a general standardized i.i.d. complex matrix ensemble with finite fourth
moment. -/
theorem ricianErgodicCapacity_sub_detEquivalent_isBigO_iid (r : ℕ) {noiseVar : ℝ}
    (hσ : 0 < noiseVar) {ν : Measure ℂ} [IsProbabilityMeasure ν] (hν_mean : ∫ z, z ∂ν = 0)
    (hν_var : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hν₄ : MemLp id 4 ν) {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i)
    {d_tilde : ∀ t : ℕ, Fin t → ℝ} (hdt : ∀ t j, 0 ≤ d_tilde t j)
    (hdt_bdd : ∃ M_d, ∀ t j, d_tilde t j ≤ M_d) {B : ∀ t : ℕ, Matrix (Fin r) (Fin t) ℂ}
    (hB_bdd : ∃ M_B, ∀ t, (B t * (B t)ᴴ).trace.re ≤ M_B) {δ δ_tilde : ℕ → ℝ}
    (hfp : ∀ᶠ t in Filter.atTop, 0 ≤ δ t ∧ 0 ≤ δ_tilde t ∧
      IsRicianMatrixFixedPoint noiseVar (B t) (Matrix.diagonal fun i ↦ (d i : ℂ))
        (Matrix.diagonal fun j ↦ (d_tilde t j : ℂ)) (δ t) (δ_tilde t)) :
    (fun t : ℕ ↦
      (∫ X, ricianLogDetCap noiseVar (ricianChannelMatrix (B t) d (d_tilde t) X)
          ∂iidComplexMatrix r t ν) -
        ricianDetEquivalent noiseVar (B t) (Matrix.diagonal fun i ↦ (d i : ℂ))
          (Matrix.diagonal fun j ↦ (d_tilde t j : ℂ)) (δ t) (δ_tilde t)) =O[Filter.atTop]
      (fun t : ℕ ↦ ((t : ℝ))⁻¹) := by
  obtain ⟨Md₀, hMd₀⟩ := hdt_bdd
  obtain ⟨MB₀, hMB₀⟩ := hB_bdd
  let Md : ℝ := max Md₀ 0
  let MB : ℝ := max MB₀ 0
  have hMd : 0 ≤ Md := le_max_right _ _
  have hMB : 0 ≤ MB := le_max_right _ _
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  let C_stoch : ℝ := noiseVar⁻¹ ^ 2 * ∑ i : Fin r, ∑ k : Fin r,
    3 * ((d k + d i) * Md * MB + d i * d k * Md ^ 2 * (2 * (∫ z, ‖z‖ ^ 4 ∂ν) + 2))
  let C_det : ℝ := (noiseVar⁻¹ * D.trace.re) ^ 2 * Md ^ 2 +
    (noiseVar⁻¹ * D.trace.re + noiseVar⁻¹ * D.trace.re) *
      (noiseVar⁻¹ * D.trace.re * Md ^ 2 + noiseVar⁻¹ * Md * MB) +
    noiseVar⁻¹ ^ 2 * D.trace.re * Md * MB
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_stoch + C_det, ?_⟩
  filter_upwards [hfp, Filter.eventually_ge_atTop 1] with t ⟨hδ, hδt, hfpt⟩ ht1
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht1)
  have hdt_le : ∀ j, d_tilde t j ≤ Md := fun j ↦ (hMd₀ t j).trans (le_max_left _ _)
  have hB_le : frobSq (B t) ≤ MB := (hMB₀ t).trans (le_max_left _ _)
  have hst := stochastic_cap_sub_log_mean_le ht1 hσ hν_mean hν_var hν₄ hd (hdt t) hMd hdt_le
    (B t) hB_le
  have hde := deterministic_eq_sub_log_mean_le ht1 hσ hd (hdt t) hMd hdt_le (B t) hMB hB_le
    hδ hδt hfpt
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)]
  let dBar : ℝ := (t : ℝ)⁻¹ * ∑ j : Fin t, d_tilde t j
  let M : Matrix (Fin r) (Fin r) ℂ := B t * (B t)ᴴ + (dBar : ℂ) • D
  let L_M : ℝ := Real.log (1 + ((noiseVar⁻¹ : ℝ) : ℂ) • M).det.re
  have htri := abs_sub
    ((∫ X, ricianLogDetCap noiseVar (ricianChannelMatrix (B t) d (d_tilde t) X)
        ∂iidComplexMatrix r t ν) - L_M)
    (ricianDetEquivalent noiseVar (B t) D
      (Matrix.diagonal fun j ↦ (d_tilde t j : ℂ)) (δ t) (δ_tilde t) - L_M)
  rw [sub_sub_sub_cancel_right] at htri
  change |(∫ X, ricianLogDetCap noiseVar (ricianChannelMatrix (B t) d (d_tilde t) X)
      ∂iidComplexMatrix r t ν) - L_M| ≤ C_stoch * (t : ℝ)⁻¹ at hst
  change |ricianDetEquivalent noiseVar (B t) D
      (Matrix.diagonal fun j ↦ (d_tilde t j : ℂ)) (δ t) (δ_tilde t) - L_M| ≤
    C_det * (t : ℝ)⁻¹ at hde
  linarith

/-- Fixed-`r`, large-`t` `O(t⁻¹)` deterministic equivalent approximation for the Rician ergodic
mutual information under the standard proper complex Gaussian matrix law
`stdComplexGaussianMatrix r t`. -/
theorem ricianErgodicCapacity_sub_detEquivalent_isBigO_stdComplexGaussian (r : ℕ) {noiseVar : ℝ}
    (hσ : 0 < noiseVar) {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i)
    {d_tilde : ∀ t : ℕ, Fin t → ℝ} (hdt : ∀ t j, 0 ≤ d_tilde t j)
    (hdt_bdd : ∃ M_d, ∀ t j, d_tilde t j ≤ M_d) {B : ∀ t : ℕ, Matrix (Fin r) (Fin t) ℂ}
    (hB_bdd : ∃ M_B, ∀ t, (B t * (B t)ᴴ).trace.re ≤ M_B) {δ δ_tilde : ℕ → ℝ}
    (hfp : ∀ᶠ t in Filter.atTop, 0 ≤ δ t ∧ 0 ≤ δ_tilde t ∧
      IsRicianMatrixFixedPoint noiseVar (B t) (Matrix.diagonal fun i ↦ (d i : ℂ))
        (Matrix.diagonal fun j ↦ (d_tilde t j : ℂ)) (δ t) (δ_tilde t)) :
    (fun t : ℕ ↦
      (∫ X, ricianLogDetCap noiseVar (ricianChannelMatrix (B t) d (d_tilde t) X)
          ∂stdComplexGaussianMatrix r t) -
        ricianDetEquivalent noiseVar (B t) (Matrix.diagonal fun i ↦ (d i : ℂ))
          (Matrix.diagonal fun j ↦ (d_tilde t j : ℂ)) (δ t) (δ_tilde t)) =O[Filter.atTop]
      (fun t : ℕ ↦ ((t : ℝ))⁻¹) := by
  simp_rw [stdComplexGaussianMatrix_eq_iid]
  exact ricianErgodicCapacity_sub_detEquivalent_isBigO_iid r hσ
    integral_id_stdComplexGaussianScalar integral_norm_sq_stdComplexGaussianScalar
    memLp_four_stdComplexGaussianScalar hd hdt hdt_bdd hB_bdd hfp

end AsymptoticDeterministicEquivalent

end ProbabilityTheory
