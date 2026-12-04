module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Complex Gaussian Integrals and Complex Gamma Integral

This module proves the complex Gaussian integral on $\mathbb{C}$ and $\mathbb{C}^n$ for any
positive definite Hermitian matrix $A$, as well as the complex Gamma integral on $(0, \infty)$
for $\mathrm{Re}(z) > 0$.

## Main declarations

* `SiegelEisenstein.integral_cexp_neg_mul_normSq`: one-dimensional complex Gaussian integral
  $\int_{\mathbb{C}} e^{-b |w|^2}\,dw = \pi / b$.
* `SiegelEisenstein.integrable_fin_cexp_neg_mul_posDef_inv`,
  `SiegelEisenstein.integral_fin_cexp_neg_mul_posDef_inv`: multi-dimensional complex Gaussian
  integral $\int_{\mathbb{C}^n} \exp(-z\, w^* A^{-1} w)\,dw = (\pi / z)^n \det A$.
* `SiegelEisenstein.integrableOn_cpow_mul_cexp_neg_mul_Ioi`,
  `SiegelEisenstein.integral_cpow_mul_cexp_neg_mul_Ioi`: complex Gamma integral
  $\int_0^\infty t^{a - 1} e^{-z t}\,dt = z^{-a} \Gamma(a)$ for $\mathrm{Re}(a),
  \mathrm{Re}(z) > 0$.

## Source correspondence

* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982),
  269–302.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal RealInnerProductSpace

namespace SiegelEisenstein

section GaussianAndGamma

private lemma unitary_conjTranspose_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private def unitaryMulVecMeasEquiv (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
  let Φ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun w ↦ (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w
      invFun := fun w ↦ (U : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ w
      map_add' := fun x y ↦ Matrix.mulVec_add _ x y
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        change (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ ((r : ℂ) • x) =
          (r : ℂ) • ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x)
        exact Matrix.mulVec_smul _ _ _
      left_inv := fun w ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, unitary_conjTranspose_mul U, Matrix.one_mulVec]
      right_inv := fun w ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, unitary_mul_conjTranspose U, Matrix.one_mulVec] }
  Φ.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private lemma unitaryMulVecMeasEquiv_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (w : Fin n → ℂ) :
    unitaryMulVecMeasEquiv n U w = (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w :=
  rfl

private lemma measurePreserving_mulVec_unitary (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (unitaryMulVecMeasEquiv n U) volume volume := by
  let eC := TauCeti.complexToRealEuclidean (Fin n)
  let Φ_lin : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun w ↦ (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w
      invFun := fun w ↦ (U : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ w
      map_add' := fun x y ↦ Matrix.mulVec_add _ x y
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        change (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ ((r : ℂ) • x) =
          (r : ℂ) • ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x)
        exact Matrix.mulVec_smul _ _ _
      left_inv := fun w ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, unitary_conjTranspose_mul U, Matrix.one_mulVec]
      right_inv := fun w ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, unitary_mul_conjTranspose U, Matrix.one_mulVec] }
  let Ψ_lin : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    eC.symm.toLinearEquiv.trans (Φ_lin.trans eC.toLinearEquiv)
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n ⊕ Fin n), ‖Ψ_lin x‖ = ‖x‖ := by
    intro x
    let w : Fin n → ℂ := eC.symm x
    have hnorm_eC : ∀ z : Fin n → ℂ, ‖eC z‖ ^ 2 = (star z ⬝ᵥ z).re := by
      intro z
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, _root_.dotProduct, Pi.star_apply, Complex.star_def]
      rw [Fintype.sum_sum_type]
      have hre : ∀ i : Fin n, ‖(eC z) (Sum.inl i)‖ ^ 2 = (z i).re ^ 2 := by
        intro i
        have hi : (eC z).ofLp (Sum.inl i) = (z i).re := by
          rw [TauCeti.ofLp_complexToRealEuclidean, TauCeti.complexToRealPi_apply]; rfl
        simp [eC, hi]
      have him : ∀ i : Fin n, ‖(eC z) (Sum.inr i)‖ ^ 2 = (z i).im ^ 2 := by
        intro i
        have hi : (eC z).ofLp (Sum.inr i) = (z i).im := by
          rw [TauCeti.ofLp_complexToRealEuclidean, TauCeti.complexToRealPi_apply]; rfl
        simp [eC, hi]
      simp only [Real.norm_eq_abs, sq_abs] at hre him
      simp only [hre, him, ← Finset.sum_add_distrib, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Complex.mul_re]
      ring
    have hdot : star (Φ_lin w) ⬝ᵥ Φ_lin w = star w ⬝ᵥ w := by
      simp only [Φ_lin, LinearEquiv.coe_mk]
      calc star ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w) ⬝ᵥ
            ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w)
          = (star w ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) ⬝ᵥ
              ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w) := by
            simp [Matrix.vecMul_conjTranspose]
        _ = star w ⬝ᵥ ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ
              ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w)) :=
            (Matrix.dotProduct_mulVec (star w) _ _).symm
        _ = star w ⬝ᵥ (((U : Matrix (Fin n) (Fin n) ℂ)ᴴ *
              (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w) := by
            rw [Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ w := by
            rw [unitary_conjTranspose_mul U, Matrix.one_mulVec]
    have hsq : ‖Ψ_lin x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hx : x = eC w := (eC.apply_symm_apply x).symm
      calc ‖Ψ_lin x‖ ^ 2 = ‖eC (Φ_lin w)‖ ^ 2 := rfl
        _ = (star (Φ_lin w) ⬝ᵥ Φ_lin w).re := hnorm_eC (Φ_lin w)
        _ = (star w ⬝ᵥ w).re := by rw [hdot]
        _ = ‖eC w‖ ^ 2 := (hnorm_eC w).symm
        _ = ‖x‖ ^ 2 := by rw [← hx]
    have hnonneg1 : 0 ≤ ‖Ψ_lin x‖ := norm_nonneg _
    have hnonneg2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖Ψ_lin x‖ - ‖x‖)]
  let Ψ_iso : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    { Ψ_lin with norm_map' := hnorm }
  have hmp1 := TauCeti.volume_preserving_complexToRealEuclidean (ι := Fin n)
  have hmp2 := Ψ_iso.measurePreserving
  have hmp3 := (TauCeti.volume_preserving_complexToRealEuclidean (ι := Fin n)).symm
    eC.toHomeomorph.toMeasurableEquiv
  have hcomp : ⇑(unitaryMulVecMeasEquiv n U) =
      ⇑eC.toHomeomorph.toMeasurableEquiv.symm ∘ ⇑Ψ_iso ∘ ⇑eC := by
    funext w
    rw [Function.comp_apply, Function.comp_apply, unitaryMulVecMeasEquiv_apply]
    have hpsi : Ψ_iso (eC w) = eC ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w) := by
      simp [Ψ_iso, Ψ_lin, Φ_lin]
    rw [hpsi]
    exact (eC.symm_apply_apply _).symm
  rw [hcomp]
  exact hmp3.comp (hmp2.comp hmp1)

/-- One-dimensional complex Gaussian integral $\int_{\mathbb{C}} e^{-b |w|^2}\,dw = \pi / b$
for $\mathrm{Re}(b) > 0$. -/
theorem integral_cexp_neg_mul_normSq {b : ℂ} (hb : 0 < b.re) :
    ∫ w : ℂ, cexp (-b * (Complex.normSq w : ℂ)) = Real.pi / b := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
    Complex.measurableEquivRealProd
  rw [← hmp.integral_comp']
  have heq : (fun p : ℝ × ℝ ↦
      cexp (-b * (Complex.normSq (Complex.measurableEquivRealProd.symm p) : ℂ))) =
      fun p : ℝ × ℝ ↦ cexp (-b * (p.1 : ℂ) ^ 2) * cexp (-b * (p.2 : ℂ) ^ 2) := by
    funext ⟨x, y⟩
    have hns : (Complex.normSq (Complex.measurableEquivRealProd.symm (x, y)) : ℂ) =
        (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
      simp only [Complex.measurableEquivRealProd_symm_apply, Complex.normSq_apply]
      push_cast; ring
    rw [hns]
    have hexp : -b * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = -b * (x : ℂ) ^ 2 + -b * (y : ℂ) ^ 2 := by
      ring
    rw [hexp, Complex.exp_add]
  rw [heq, MeasureTheory.Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_mul (fun x : ℝ ↦ cexp (-b * (x : ℂ) ^ 2))
    (fun y : ℝ ↦ cexp (-b * (y : ℂ) ^ 2)), ← sq]
  exact integral_gaussian_sq_complex hb

private lemma integrable_cexp_neg_mul_normSq {b : ℂ} (hb : 0 < b.re) :
    Integrable (fun w : ℂ ↦ cexp (-b * (Complex.normSq w : ℂ))) := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
    Complex.measurableEquivRealProd
  rw [← hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have heq : (fun p : ℝ × ℝ ↦
      cexp (-b * (Complex.normSq (Complex.measurableEquivRealProd.symm p) : ℂ))) =
      fun p : ℝ × ℝ ↦ cexp (-b * (p.1 : ℂ) ^ 2) * cexp (-b * (p.2 : ℂ) ^ 2) := by
    funext ⟨x, y⟩
    have hns : (Complex.normSq (Complex.measurableEquivRealProd.symm (x, y)) : ℂ) =
        (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
      simp only [Complex.measurableEquivRealProd_symm_apply, Complex.normSq_apply]
      push_cast; ring
    rw [hns]
    have hexp : -b * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = -b * (x : ℂ) ^ 2 + -b * (y : ℂ) ^ 2 := by
      ring
    rw [hexp, Complex.exp_add]
  change Integrable (fun p : ℝ × ℝ ↦
      cexp (-b * (Complex.normSq (Complex.measurableEquivRealProd.symm p) : ℂ))) volume
  rw [heq, MeasureTheory.Measure.volume_eq_prod]
  exact (integrable_cexp_neg_mul_sq hb).mul_prod (integrable_cexp_neg_mul_sq hb)

private lemma integrable_fin_cexp_neg_mul_diag {n : ℕ} {z : ℂ} (hz : 0 < z.re)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Integrable (fun w : Fin n → ℂ ↦
      cexp (-z * ∑ i : Fin n, (d i : ℂ)⁻¹ * (Complex.normSq (w i) : ℂ))) := by
  induction n with
  | zero => exact Integrable.of_finite
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)).symm e
    rw [← hmp.integrable_comp_emb e.symm.measurableEmbedding]
    have hsplit : (fun p : ℂ × (Fin m → ℂ) ↦
        cexp (-z * ∑ i : Fin (m + 1),
          (d i : ℂ)⁻¹ * (Complex.normSq ((e.symm p) i) : ℂ))) =
        fun p : ℂ × (Fin m → ℂ) ↦
          cexp (-(z * (d (Fin.last m) : ℂ)⁻¹) * (Complex.normSq p.1 : ℂ)) *
            cexp (-z * ∑ i : Fin m, (d i.castSucc : ℂ)⁻¹ * (Complex.normSq (p.2 i) : ℂ)) := by
      funext ⟨z₀, w₀⟩
      rw [← Complex.exp_add]
      congr 1
      have hlast : (e.symm (z₀, w₀)) (Fin.last m) = z₀ := by
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hcast : ∀ i : Fin m, (e.symm (z₀, w₀)) i.castSucc = w₀ i := by
        intro i
        simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [Fin.sum_univ_castSucc]
      simp only [hlast, hcast]
      ring
    change Integrable (fun p : ℂ × (Fin m → ℂ) ↦
      cexp (-z * ∑ i : Fin (m + 1),
        (d i : ℂ)⁻¹ * (Complex.normSq ((e.symm p) i) : ℂ))) volume
    rw [hsplit, MeasureTheory.Measure.volume_eq_prod]
    have hb_re : 0 < (z * (d (Fin.last m) : ℂ)⁻¹).re := by
      have hre : (z * (d (Fin.last m) : ℂ)⁻¹).re = z.re * (d (Fin.last m))⁻¹ := by
        simp [← Complex.ofReal_inv]
      rw [hre]
      exact mul_pos hz (inv_pos.mpr (hd (Fin.last m)))
    exact (integrable_cexp_neg_mul_normSq hb_re).mul_prod (ih (fun i ↦ hd i.castSucc))

private lemma integral_fin_cexp_neg_mul_diag {n : ℕ} {z : ℂ} (hz : 0 < z.re)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    ∫ w : Fin n → ℂ,
      cexp (-z * ∑ i : Fin n, (d i : ℂ)⁻¹ * (Complex.normSq (w i) : ℂ)) =
      (Real.pi / z) ^ n * ∏ i : Fin n, (d i : ℂ) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Complex.exp_zero,
      pow_zero, Finset.prod_empty, mul_one]
    rw [MeasureTheory.integral_unique]
    have hv : (volume : Measure (Fin 0 → ℂ)) Set.univ = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℂ)) = Set.univ.pi (fun _ ↦ Set.univ) := by
        ext x; simp
      rw [MeasureTheory.volume_pi, hpi, MeasureTheory.Measure.pi_pi]
      simp
    simp [MeasureTheory.Measure.real_def, hv]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)).symm e
    rw [← hmp.integral_comp']
    have hsplit : (fun p : ℂ × (Fin m → ℂ) ↦
        cexp (-z * ∑ i : Fin (m + 1),
          (d i : ℂ)⁻¹ * (Complex.normSq ((e.symm p) i) : ℂ))) =
        fun p : ℂ × (Fin m → ℂ) ↦
          cexp (-(z * (d (Fin.last m) : ℂ)⁻¹) * (Complex.normSq p.1 : ℂ)) *
            cexp (-z * ∑ i : Fin m, (d i.castSucc : ℂ)⁻¹ * (Complex.normSq (p.2 i) : ℂ)) := by
      funext ⟨z₀, w₀⟩
      rw [← Complex.exp_add]
      congr 1
      have hlast : (e.symm (z₀, w₀)) (Fin.last m) = z₀ := by
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hcast : ∀ i : Fin m, (e.symm (z₀, w₀)) i.castSucc = w₀ i := by
        intro i
        simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [Fin.sum_univ_castSucc]
      simp only [hlast, hcast]
      ring
    rw [hsplit, MeasureTheory.Measure.volume_eq_prod]
    rw [MeasureTheory.integral_prod_mul
      (fun z₀ : ℂ ↦ cexp (-(z * (d (Fin.last m) : ℂ)⁻¹) * (Complex.normSq z₀ : ℂ)))
      (fun w₀ : Fin m → ℂ ↦
        cexp (-z * ∑ i : Fin m, (d i.castSucc : ℂ)⁻¹ * (Complex.normSq (w₀ i) : ℂ)))]
    have hb_re : 0 < (z * (d (Fin.last m) : ℂ)⁻¹).re := by
      have hre : (z * (d (Fin.last m) : ℂ)⁻¹).re = z.re * (d (Fin.last m))⁻¹ := by
        simp [← Complex.ofReal_inv]
      rw [hre]
      exact mul_pos hz (inv_pos.mpr (hd (Fin.last m)))
    rw [integral_cexp_neg_mul_normSq hb_re, ih (fun i ↦ hd i.castSucc),
      Fin.prod_univ_castSucc, pow_succ]
    have hd_ne : (d (Fin.last m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hd (Fin.last m)).ne'
    have hz_ne : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
    field_simp [hd_ne, hz_ne]

private lemma posDef_spectral_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    let hH := hA.1
    let U := hH.eigenvectorUnitary
    let eig := hH.eigenvalues
    A⁻¹ = (U : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ (eig i : ℂ)⁻¹) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
    A.det = ∏ i : Fin n, (eig i : ℂ) := by
  intro hH U eig
  have heig_pos : ∀ i, 0 < eig i := hA.eigenvalues_pos
  have hspec : A = (U : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ (eig i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  refine ⟨?_, ?_⟩
  · have hmul : ((U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i ↦ (eig i : ℂ)⁻¹) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) * A = 1 := by
      rw [hspec]
      calc ((U : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (fun i ↦ (eig i : ℂ)⁻¹) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
            ((U : Matrix (Fin n) (Fin n) ℂ) *
              Matrix.diagonal (fun i ↦ (eig i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ)
          = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (eig i : ℂ)⁻¹) *
              ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) *
              Matrix.diagonal (fun i ↦ (eig i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = (U : Matrix (Fin n) (Fin n) ℂ) *
              (Matrix.diagonal (fun i ↦ (eig i : ℂ)⁻¹) *
                Matrix.diagonal (fun i ↦ (eig i : ℂ))) *
              (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            rw [unitary_conjTranspose_mul U]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : Matrix.diagonal (fun i ↦ (eig i : ℂ)⁻¹ * (eig i : ℂ)) = 1 := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp [Complex.ofReal_ne_zero.mpr (heig_pos i).ne']
              · simp [hij]
            rw [h1, Matrix.mul_one]
        _ = 1 := unitary_mul_conjTranspose U
    exact Matrix.inv_eq_left_inv hmul
  · rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hUU : (U : Matrix (Fin n) (Fin n) ℂ).det *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
      rw [← Matrix.det_mul, unitary_mul_conjTranspose U, Matrix.det_one]
    calc (U : Matrix (Fin n) (Fin n) ℂ).det * (∏ i, (eig i : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
        = ((U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
            ∏ i, (eig i : ℂ) := by ring
      _ = ∏ i, (eig i : ℂ) := by rw [hUU, one_mul]

private lemma unitary_conj_diagonal_mulVec {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) (v : Fin n → ℂ) :
    star ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) ⬝ᵥ
      ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) *ᵥ ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) =
    ∑ i : Fin n, d i * (Complex.normSq (v i) : ℂ) := by
  let Um : Matrix (Fin n) (Fin n) ℂ := U
  have hstar : star (Um *ᵥ v) = star v ᵥ* Umᴴ := Matrix.star_mulVec Um v
  have hvec : (Um * Matrix.diagonal d * Umᴴ) *ᵥ (Um *ᵥ v) = Um *ᵥ (Matrix.diagonal d *ᵥ v) := by
    calc (Um * Matrix.diagonal d * Umᴴ) *ᵥ (Um *ᵥ v)
        = ((Um * Matrix.diagonal d * Umᴴ) * Um) *ᵥ v := by
          rw [Matrix.mulVec_mulVec]
      _ = (Um * Matrix.diagonal d * (Umᴴ * Um)) *ᵥ v := by simp only [Matrix.mul_assoc]
      _ = (Um * Matrix.diagonal d) *ᵥ v := by rw [unitary_conjTranspose_mul U, Matrix.mul_one]
      _ = Um *ᵥ (Matrix.diagonal d *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec]
  have hv1 : star (Um *ᵥ v) ⬝ᵥ (Um * Matrix.diagonal d * Umᴴ) *ᵥ (Um *ᵥ v) =
      star v ⬝ᵥ Matrix.diagonal d *ᵥ v := by
    rw [hstar, hvec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      unitary_conjTranspose_mul U, Matrix.one_mulVec]
  rw [hv1]
  simp only [_root_.dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hst : star (v i) = conj (v i) := rfl
  rw [Complex.normSq_eq_conj_mul_self, hst]
  ring

private lemma posDef_spectral_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef)
    (v : Fin n → ℂ) :
    star ((hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) ⬝ᵥ
      A⁻¹ *ᵥ ((hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) =
    ∑ i : Fin n, (hA.1.eigenvalues i : ℂ)⁻¹ * (Complex.normSq (v i) : ℂ) := by
  rw [(posDef_spectral_inv hA).1, unitary_conj_diagonal_mulVec]

/-- Integrability of the complex Gaussian function for a positive definite Hermitian matrix. -/
theorem integrable_fin_cexp_neg_mul_posDef_inv {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun w : Fin n → ℂ ↦ cexp (-z * (star w ⬝ᵥ A⁻¹ *ᵥ w))) := by
  let U := hA.1.eigenvectorUnitary
  have heig_pos : ∀ i, 0 < hA.1.eigenvalues i := hA.eigenvalues_pos
  have hmp := measurePreserving_mulVec_unitary n U
  rw [← hmp.integrable_comp_emb (unitaryMulVecMeasEquiv n U).measurableEmbedding]
  have hcomp : (fun w : Fin n → ℂ ↦ cexp (-z * (star w ⬝ᵥ A⁻¹ *ᵥ w))) ∘
      ⇑(unitaryMulVecMeasEquiv n U) =
      fun v : Fin n → ℂ ↦ cexp (-z * ∑ i : Fin n,
        (hA.1.eigenvalues i : ℂ)⁻¹ * (Complex.normSq (v i) : ℂ)) := by
    funext v
    rw [Function.comp_apply, unitaryMulVecMeasEquiv_apply, posDef_spectral_quad hA v]
  rw [hcomp]
  exact integrable_fin_cexp_neg_mul_diag hz heig_pos

/-- Multi-dimensional complex Gaussian integral for any positive definite Hermitian matrix `A`:
$\int_{\mathbb{C}^n} \exp(-z\, w^* A^{-1} w)\,dw =
  (\pi / z)^n \det A$ for $\mathrm{Re}(z) > 0$. -/
theorem integral_fin_cexp_neg_mul_posDef_inv {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) {z : ℂ} (hz : 0 < z.re) :
    ∫ w : Fin n → ℂ, cexp (-z * (star w ⬝ᵥ A⁻¹ *ᵥ w)) =
      (Real.pi / z) ^ n * A.det := by
  let U := hA.1.eigenvectorUnitary
  have heig_pos : ∀ i, 0 < hA.1.eigenvalues i := hA.eigenvalues_pos
  have hdetA : A.det = ∏ i : Fin n, (hA.1.eigenvalues i : ℂ) := (posDef_spectral_inv hA).2
  have hmp := measurePreserving_mulVec_unitary n U
  rw [← hmp.integral_comp']
  have hquad : ∀ v : Fin n → ℂ,
      star (unitaryMulVecMeasEquiv n U v) ⬝ᵥ
        A⁻¹ *ᵥ (unitaryMulVecMeasEquiv n U v) =
      ∑ i : Fin n, (hA.1.eigenvalues i : ℂ)⁻¹ * (Complex.normSq (v i) : ℂ) := by
    intro v
    rw [unitaryMulVecMeasEquiv_apply, posDef_spectral_quad hA v]
  simp_rw [hquad]
  rw [integral_fin_cexp_neg_mul_diag hz heig_pos, hdetA]

private lemma continuousAt_ofReal_cpow_const {t : ℝ} (ht : 0 < t) (c : ℂ) :
    ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ c) t := by
  have ht0 : (t : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht))
  exact ((_root_.differentiableAt_id (x := (t : ℂ))).cpow_const ht0).continuousAt.comp
    (Complex.continuous_ofReal.continuousAt (x := t))

/-- Integrability on $(0, \infty)$ of $t^{k - 1} e^{-w t}$ for $\mathrm{Re}(k) > 0$,
$\mathrm{Re}(w) > 0$. -/
theorem integrableOn_cpow_mul_cexp_neg_mul_Ioi {k w : ℂ} (hk : 0 < k.re) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (k - 1) * cexp (-w * (t : ℂ))) (Set.Ioi 0) := by
  have hreal : IntegrableOn (fun t : ℝ ↦ t ^ (k.re - 1) * Real.exp (-w.re * t)) (Set.Ioi 0) := by
    have hg := Real.GammaIntegral_convergent hk
    have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(w.re * t)) * (w.re * t) ^ (k.re - 1))
        (Set.Ioi 0) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (f := fun u : ℝ ↦ Real.exp (-u) * u ^ (k.re - 1)) 0 hw).mpr
        (by simpa [mul_zero] using hg)
    have hscaled : IntegrableOn
        (w.re ^ (1 - k.re) • fun t : ℝ ↦ Real.exp (-(w.re * t)) * (w.re * t) ^ (k.re - 1))
        (Set.Ioi 0) :=
      hcomp.smul (w.re ^ (1 - k.re))
    refine hscaled.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at ht
    have hrpow : (w.re * t) ^ (k.re - 1) = w.re ^ (k.re - 1) * t ^ (k.re - 1) :=
      Real.mul_rpow hw.le ht.le
    have hpow0 : w.re ^ (1 - k.re) * w.re ^ (k.re - 1) = 1 := by
      rw [← Real.rpow_add hw]
      simp
    simp only [Pi.smul_apply, smul_eq_mul, hrpow, neg_mul]
    calc w.re ^ (1 - k.re) * (Real.exp (-(w.re * t)) * (w.re ^ (k.re - 1) * t ^ (k.re - 1)))
        = (w.re ^ (1 - k.re) * w.re ^ (k.re - 1)) * (t ^ (k.re - 1) * Real.exp (-(w.re * t))) := by
          ring
      _ = t ^ (k.re - 1) * Real.exp (-(w.re * t)) := by rw [hpow0, one_mul]
  have haesm : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (k - 1) * cexp (-w * (t : ℂ))) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (k - 1)) t :=
      continuousAt_ofReal_cpow_const (Set.mem_Ioi.mp ht) (k - 1)
    have hexp : ContinuousAt (fun x : ℝ ↦ cexp (-w * (x : ℂ))) t :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    exact (hcp.mul hexp).continuousWithinAt
  refine hreal.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := Set.mem_Ioi.mp ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Complex Gamma integral on the positive real line:
$\int_0^\infty t^{a - 1} e^{-z t}\,dt = z^{-a} \Gamma(a)$ for $\mathrm{Re}(a) > 0$,
$\mathrm{Re}(z) > 0$. -/
theorem integral_cpow_mul_cexp_neg_mul_Ioi {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-z * (t : ℂ)) =
      z ^ (-a) * Complex.Gamma a := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦ ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-w * (t : ℂ))
  let G : ℂ → ℂ := fun w ↦ w ^ (-a) * Complex.Gamma a
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    change 0 < (c₁ • x + c₂ • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
    · have hc₂' : c₂ = 1 := by linarith
      subst hc₂'; simpa using hy'
    · have h1 : 0 < c₁ * x.re := mul_pos hc₁' hx'
      have h2 : 0 ≤ c₂ * y.re := mul_nonneg hc₂ (le_of_lt hy')
      linarith
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have hIoi : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have hF_diff : DifferentiableOn ℂ F U := by
    intro w₀ hw₀
    have hw₀' : 0 < w₀.re := hw₀
    let s : Set ℂ := Metric.ball w₀ (w₀.re / 2)
    have hs : s ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ (half_pos hw₀')
    let F_int : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (a - 1) * cexp (-w * (t : ℂ))
    let F' : ℂ → ℝ → ℂ := fun w t ↦ -((t : ℂ) ^ a * cexp (-w * (t : ℂ)))
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F_int w)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine Filter.Eventually.of_forall fun w ↦ ContinuousOn.aestronglyMeasurable ?_ hIoi
      intro t ht
      exact ((continuousAt_ofReal_cpow_const (Set.mem_Ioi.mp ht) (a - 1)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousAt).continuousWithinAt
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ hIoi
      intro t ht
      exact ((continuousAt_ofReal_cpow_const (Set.mem_Ioi.mp ht) a).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousAt).neg.continuousWithinAt
    let bound : ℝ → ℝ := fun t ↦ t ^ a.re * Real.exp (-(w₀.re / 2) * t)
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have ha1 : 0 < (a + 1).re := by simpa using by linarith
      have hw_half : 0 < ((w₀.re / 2 : ℝ) : ℂ).re := by simpa using half_pos hw₀'
      have hint : IntegrableOn
          (fun t : ℝ ↦ ‖(t : ℂ) ^ (a + 1 - 1) * cexp (-((w₀.re / 2 : ℝ) : ℂ) * (t : ℂ))‖)
          (Set.Ioi 0) :=
        (integrableOn_cpow_mul_cexp_neg_mul_Ioi ha1 hw_half).norm
      refine hint.congr_fun (fun t ht ↦ ?_) hIoi
      dsimp only
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.norm_exp]
      simp [bound, Complex.mul_re]
    have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ s,
        ‖F' w t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem hIoi] with t ht
      intro w hw
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      have hw_ball : dist w w₀ < w₀.re / 2 := Metric.mem_ball.mp hw
      rw [Complex.dist_eq] at hw_ball
      have hre_diff : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
      have hw_ge : w₀.re / 2 ≤ w.re := by
        linarith [abs_le.mp (hre_diff.trans hw_ball.le)]
      dsimp only [F']
      rw [norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, bound]
      gcongr
    have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ s,
        HasDerivAt (fun u : ℂ ↦ F_int u t) (F' w t) w := by
      filter_upwards [ae_restrict_mem hIoi] with t ht
      intro w _
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
      have hexp : HasDerivAt (fun u : ℂ ↦ cexp (-u * (t : ℂ)))
          (cexp (-w * (t : ℂ)) * (-(t : ℂ))) w := by
        simpa using (hasDerivAt_id w).neg.mul_const (t : ℂ) |>.cexp
      have hmul := hexp.const_mul ((t : ℂ) ^ (a - 1))
      refine hmul.congr_deriv ?_
      have hcp : (t : ℂ) ^ (a - 1) * (t : ℂ) = (t : ℂ) ^ a := by
        calc (t : ℂ) ^ (a - 1) * (t : ℂ) = (t : ℂ) ^ (a - 1) * (t : ℂ) ^ (1 : ℂ) := by
              rw [Complex.cpow_one]
          _ = (t : ℂ) ^ (a - 1 + 1) := (Complex.cpow_add _ _ ht0).symm
          _ = (t : ℂ) ^ a := by ring_nf
      dsimp only [F']
      calc (t : ℂ) ^ (a - 1) * (cexp (-w * (t : ℂ)) * -(t : ℂ))
          = -(((t : ℂ) ^ (a - 1) * (t : ℂ)) * cexp (-w * (t : ℂ))) := by ring
        _ = -((t : ℂ) ^ a * cexp (-w * (t : ℂ))) := by rw [hcp]
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
      (integrableOn_cpow_mul_cexp_neg_mul_Ioi ha hw₀') hF'_meas h_bound hbound_int
      h_diff).2).differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := by
    intro w hw
    have hwslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    exact ((_root_.differentiableAt_id.cpow_const hwslit).mul_const
      (Complex.Gamma a)).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    have htend : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact Complex.ofReal_ne_one.mpr (Set.mem_Ioi.mp hr).ne'
    refine htend.frequently ?_
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), F (r : ℂ) = G (r : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr1 : 1 < r := Set.mem_Ioi.mp hr
      have hr0 : 0 < r := by linarith
      have heq := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr0
      have hpow : (1 / (r : ℂ)) ^ a = (r : ℂ) ^ (-a) := by
        have hr0c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
        have hrinv : (1 / (r : ℂ)) = ((r⁻¹ : ℝ) : ℂ) := by simp
        rw [hrinv, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hr0).ne'),
          Complex.cpow_def_of_ne_zero hr0c]
        congr 1
        have harg1 : (Complex.log ((r⁻¹ : ℝ) : ℂ)) = (Real.log r⁻¹ : ℂ) :=
          (Complex.ofReal_log (inv_pos.mpr hr0).le).symm
        have harg2 : (Complex.log (r : ℂ)) = (Real.log r : ℂ) :=
          (Complex.ofReal_log hr0.le).symm
        rw [harg1, harg2, Real.log_inv, Complex.ofReal_neg]
        ring
      change F (r : ℂ) = G (r : ℂ)
      dsimp only [F, G]
      simp_rw [← neg_mul] at heq
      rw [← hpow]
      exact heq
    exact hev.frequently
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_pre h1U hfreq hz

end GaussianAndGamma

end SiegelEisenstein
