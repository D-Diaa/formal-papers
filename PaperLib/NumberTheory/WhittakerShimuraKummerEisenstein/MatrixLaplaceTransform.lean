module

public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.HermitianConeGamma
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue

import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.ComplexGaussianGamma
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complexified Hermitian Matrix Laplace Transform

This module establishes the diagonal, positive-definite, and complexified Hermitian matrix
Laplace transforms on $\mathrm{Herm}_n^+(\mathbb{C})$:
$$
\int_{\mathrm{Herm}_n^+(\mathbb{C})} e^{-\mathrm{Tr}(Z Y)} (\det Y)^{s - n}\,dY =
  \Gamma_n(s) (\det Z)^{-s}
$$
for diagonal $Z$ with $\mathrm{Re}(z_i) > 0$, positive definite $P \in
\mathrm{Herm}_n^+(\mathbb{C})$
with $\mathrm{Re}(s) > n - 1$, and complexified arguments $P - i B$ ($B \in
\mathrm{Herm}_n(\mathbb{C})$)
at integer weights $k \ge n$.

## Main declarations

* `SiegelEisenstein.integrableOn_hermPosDef_cexp_trace_diag`,
  `SiegelEisenstein.integral_hermPosDef_cexp_trace_diag`: diagonal complexified matrix Laplace
  transform.
* `SiegelEisenstein.integral_hermPosDef_cexp_trace_det`: positive-definite Hermitian matrix Laplace
  transform.
* `SiegelEisenstein.integral_hermPosDef_cexp_trace_sub_I_mul`: complexified matrix Laplace
  transform at integer weight $k \ge n$.

## Source correspondence

* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982),
  269–302; G. Shimura, *Euler Products and Eisenstein Series*, CBMS 93, AMS, 1997.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal RealInnerProductSpace

namespace SiegelEisenstein

section MatrixLaplace

private lemma unitary_conjTranspose_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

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

private lemma prod_ofReal_cpow : ∀ (n : ℕ) (a : Fin n → ℝ) (_ha : ∀ i, 0 < a i) (s : ℂ),
    (∏ i : Fin n, (a i : ℂ)) ^ s = ∏ i : Fin n, (a i : ℂ) ^ s
  | 0, _, _, _ => by simp
  | m + 1, a, ha, s => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have h1 : 0 < ∏ i : Fin m, a i.castSucc := Finset.prod_pos fun i _ ↦ ha i.castSucc
    have h2 : 0 < a (Fin.last m) := ha (Fin.last m)
    have hprod_eq : (∏ i : Fin m, (a i.castSucc : ℂ)) =
        (((∏ i : Fin m, a i.castSucc) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod_eq, Complex.mul_cpow_ofReal_nonneg h1.le h2.le, ← hprod_eq,
      prod_ofReal_cpow m (fun i ↦ a i.castSucc) (fun i ↦ ha i.castSucc) s]

private lemma measurable_cpow_const (c : ℂ) : Measurable (fun z : ℂ ↦ z ^ c) := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul_const c))

private lemma isHermitian_diag_mul_trace {n : ℕ} (z : Fin n → ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.diagonal z * Y).trace = ∑ i : Fin n, z i * Y i i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma trace_unitary_conj_diag_mul_hermConj {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    (((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
      ((Matrix.UnitaryGroup.hermitianConj U W :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ)).trace =
    ∑ i : Fin n, d i * (W : Matrix (Fin n) (Fin n) ℂ) i i := by
  rw [Matrix.UnitaryGroup.coe_hermitianConj_apply]
  calc ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((U : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ)).trace
      = ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
          ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) *
          (W : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((U : Matrix (Fin n) (Fin n) ℂ) *
          (Matrix.diagonal d * (W : Matrix (Fin n) (Fin n) ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).trace := by
        rw [unitary_conjTranspose_mul U, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) *
          (Matrix.diagonal d * (W : Matrix (Fin n) (Fin n) ℂ))).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal d * (W : Matrix (Fin n) (Fin n) ℂ)).trace := by
        rw [unitary_conjTranspose_mul U, Matrix.one_mul]
    _ = ∑ i : Fin n, d i * (W : Matrix (Fin n) (Fin n) ℂ) i i :=
        isHermitian_diag_mul_trace d W

private lemma det_unitary_conj_diag {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).det = ∏ i : Fin n, d i := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hUU : (U : Matrix (Fin n) (Fin n) ℂ).det *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_conjTranspose U, Matrix.det_one]
  calc (U : Matrix (Fin n) (Fin n) ℂ).det * (∏ i, d i) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
      = ((U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
          ∏ i, d i := by ring
    _ = ∏ i, d i := by rw [hUU, one_mul]

private lemma hermitianConj_mem_hermPosDefSet_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix.UnitaryGroup.hermitianConj U W ∈ hermPosDefSet n ↔ W ∈ hermPosDefSet n := by
  simp only [mem_hermPosDefSet_iff, Matrix.UnitaryGroup.coe_hermitianConj_apply]
  have hU_inj : Function.Injective (fun v : Fin n → ℂ ↦ v ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)) :=
    fun v₁ v₂ h ↦ by
      have h' := congrArg (· ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) h
      simpa [Matrix.vecMul_vecMul, unitary_mul_conjTranspose U] using h'
  have hU_conj_inj :
      Function.Injective (fun v : Fin n → ℂ ↦ v ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) :=
    fun v₁ v₂ h ↦ by
      have h' := congrArg (· ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)) h
      simpa [Matrix.vecMul_vecMul, unitary_conjTranspose_mul U] using h'
  constructor
  · intro hW
    have hW' := hW.mul_mul_conjTranspose_same hU_conj_inj
    have heq : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((U : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
        ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ) = (W : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.conjTranspose_conjTranspose]
      calc ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            ((U : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) *
              (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) * (U : Matrix (Fin n) (Fin n) ℂ))
          = (((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) *
              (W : Matrix (Fin n) (Fin n) ℂ) *
              ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ))) := by
            simp only [Matrix.mul_assoc]
        _ = (W : Matrix (Fin n) (Fin n) ℂ) := by
            rw [unitary_conjTranspose_mul U, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at hW'
  · intro hW
    simpa [Matrix.mul_assoc] using hW.mul_mul_conjTranspose_same hU_inj

private lemma hermitianConj_det {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ((Matrix.UnitaryGroup.hermitianConj U W :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
      Matrix (Fin n) (Fin n) ℂ).det = (W : Matrix (Fin n) (Fin n) ℂ).det := by
  rw [Matrix.UnitaryGroup.coe_hermitianConj_apply, Matrix.det_mul, Matrix.det_mul]
  have h1 : (U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_conjTranspose U, Matrix.det_one]
  calc (U : Matrix (Fin n) (Fin n) ℂ).det * (W : Matrix (Fin n) (Fin n) ℂ).det *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
      = ((U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
          (W : Matrix (Fin n) (Fin n) ℂ).det := by ring
    _ = (W : Matrix (Fin n) (Fin n) ℂ).det := by rw [h1, one_mul]

private lemma laplace_diag_aux (n : ℕ) : ∀ {s : ℂ} (_hs : (n : ℝ) - 1 < s.re)
    {z : Fin n → ℂ} (_hz : ∀ i, 0 < (z i).re),
    IntegrableOn (fun Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      cexp (-∑ i : Fin n, z i * (Y : Matrix (Fin n) (Fin n) ℂ) i i) *
        ((Y : Matrix (Fin n) (Fin n) ℂ).det) ^ (s - n))
      (hermPosDefSet n) (TauCeti.hermitianLebesgue n) ∧
    ∫ Y in hermPosDefSet n,
      cexp (-∑ i : Fin n, z i * (Y : Matrix (Fin n) (Fin n) ℂ) i i) *
        ((Y : Matrix (Fin n) (Fin n) ℂ).det) ^ (s - n) ∂TauCeti.hermitianLebesgue n =
      hermitianGamma n s * ∏ i : Fin n, (z i) ^ (-s) := by
  induction n with
  | zero =>
    intro s _ z _
    have huniv : hermPosDefSet 0 = Set.univ := by
      ext Y; simp [mem_hermPosDefSet_iff, Matrix.posDef_iff_dotProduct_mulVec, isHermitian_coe]
    have hdirac : (TauCeti.hermitianLebesgue 0).restrict (hermPosDefSet 0) =
        Measure.dirac 0 := by
      rw [huniv, Measure.restrict_univ, TauCeti.hermitianLebesgue_zero]
    constructor
    · rw [IntegrableOn, hdirac]
      exact integrable_dirac (by norm_num)
    · rw [hdirac, integral_dirac]
      simp
  | succ m ih =>
    intro s hs z hz
    classical
    have hs_m : (m : ℝ) - 1 < s.re := by push_cast at hs ⊢; linarith
    have hsm_pos : 0 < (s - m).re := by
      simp only [Complex.sub_re, Complex.natCast_re]
      push_cast at hs; linarith
    let z₀ : Fin m → ℂ := fun i ↦ z i.castSucc
    let zm : ℂ := z (Fin.last m)
    have hz₀ : ∀ i, 0 < (z₀ i).re := fun i ↦ hz i.castSucc
    have hzm : 0 < zm.re := hz (Fin.last m)
    have hzm_ne : zm ≠ 0 := by intro h; rw [h] at hzm; simp at hzm
    let ih_res := ih hs_m hz₀
    let f : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) → ℂ :=
      fun Y ↦ cexp (-∑ i : Fin (m + 1), z i * (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i i) *
        ((Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ))
    let μ₀ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ)) :=
      TauCeti.hermitianLebesgue m
    let μ := μ₀.prod ((volume : Measure (Fin m → ℂ)).prod (volume : Measure ℝ))
    let eH := (hermBlockEquiv m).toHomeomorph.toMeasurableEquiv
    have hmp := (measurePreserving_hermBlockEquiv m).symm eH
    let q : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) → (Fin m → ℂ) → ℝ :=
      fun Y₀ w ↦ (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w).re
    let g : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) × ((Fin m → ℂ) × ℝ) → ℂ :=
      fun p ↦ (hermPosDefSet (m + 1)).indicator f ((hermBlockEquiv m).symm p)
    have hmeas_f : Measurable f := by
      have hsum_m : Measurable (fun Y : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m +
        1)) ℂ) ↦
          ∑ i : Fin (m + 1), z i * (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (selfAdjoint.continuous_coe_apply_complex i i).measurable
      have h1 : Measurable (fun Y : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ↦
          cexp (-∑ i : Fin (m + 1), z i * (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i i)) :=
        Complex.continuous_exp.measurable.comp hsum_m.neg
      have h2 : Measurable (fun Y : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ↦
          ((Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ))) :=
        (measurable_cpow_const _).comp
          (continuous_matrix fun i j ↦
            selfAdjoint.continuous_coe_apply_complex i j).matrix_det.measurable
      exact h1.mul h2
    have hmeas_g : Measurable g :=
      (hmeas_f.indicator (measurableSet_hermPosDefSet (m + 1))).comp
        (hermBlockEquiv m).symm.continuous.measurable
    have hg_eval : ∀ (Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ))
        (w : Fin m → ℂ) (y : ℝ),
        g (Y₀, (w, y)) =
          if Y₀ ∈ hermPosDefSet m ∧ q Y₀ w < y then
            (cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
              ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ))) *
              cexp (-zm * (q Y₀ w : ℂ)) *
              (((y - q Y₀ w : ℝ) : ℂ) ^ (s - m - 1) * cexp (-zm * ((y - q Y₀ w : ℝ) : ℂ)))
          else 0 := by
      intro Y₀ w y
      dsimp only [g, Set.indicator]
      have hmem : ((hermBlockEquiv m).symm (Y₀, w, y) ∈ hermPosDefSet (m + 1)) ↔
          Y₀ ∈ hermPosDefSet m ∧ q Y₀ w < y := by
        simpa [mem_hermPosDefSet_iff] using hermBlock_posDef_iff Y₀ w y
      by_cases h1 : (hermBlockEquiv m).symm (Y₀, w, y) ∈ hermPosDefSet (m + 1) <;>
        by_cases h2 : Y₀ ∈ hermPosDefSet m ∧ q Y₀ w < y
      · simp only [h1, h2, and_self, ite_true]
        have hY₀ : Y₀ ∈ hermPosDefSet m := h2.1
        have hY₀pos : (Y₀ : Matrix (Fin m) (Fin m) ℂ).PosDef := mem_hermPosDefSet_iff.mp hY₀
        have hlt : q Y₀ w < y := h2.2
        have hq_im : (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w).im = 0 :=
          hY₀pos.inv.isHermitian.im_star_dotProduct_mulVec_self w
        have hq_eq : (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w) = (q Y₀ w : ℂ) :=
          Complex.ext rfl hq_im
        have hdet_eq : ((hermBlockEquiv m).symm (Y₀, w, y) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
            (Y₀ : Matrix (Fin m) (Fin m) ℂ).det * ((y - q Y₀ w : ℝ) : ℂ) := by
          rw [hermBlock_det Y₀ hY₀pos w y, hq_eq, Complex.ofReal_sub]
        have hdetY₀_re : 0 < (Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re :=
          herm_posDef_det_re_pos hY₀
        have hdetY₀_eq : (Y₀ : Matrix (Fin m) (Fin m) ℂ).det =
            ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re : ℂ) :=
          Complex.ext rfl (herm_det_im Y₀)
        have hcpow : (((hermBlockEquiv m).symm (Y₀, w, y) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) =
            ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
              ((y - q Y₀ w : ℝ) : ℂ) ^ (s - m - 1) := by
          rw [hdet_eq, hdetY₀_eq,
            Complex.mul_cpow_ofReal_nonneg hdetY₀_re.le (sub_pos.mpr hlt).le]
          congr 2
          push_cast; ring
        have hsum : ∑ i : Fin (m + 1), z i * (((hermBlockEquiv m).symm (Y₀, w, y) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i i) =
            (∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) +
              zm * (q Y₀ w : ℂ) + zm * ((y - q Y₀ w : ℝ) : ℂ) := by
          rw [Fin.sum_univ_castSucc]
          simp only [hermBlockEquiv_symm_castSucc_castSucc, hermBlockEquiv_symm_last_last,
            z₀, zm, Complex.ofReal_sub]
          ring
        dsimp only [f]
        rw [hsum, hcpow, neg_add, neg_add, Complex.exp_add, Complex.exp_add]
        simp only [← neg_mul]
        ring
      · exact absurd (hmem.mp h1) h2
      · exact absurd (hmem.mpr h2) h1
      · simp only [h1, h2, ite_false]
    let kern_t : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - m - 1) * cexp (-zm * (t : ℂ))
    have hkern_int : IntegrableOn kern_t (Set.Ioi 0) := by
      simpa [kern_t, sub_eq_add_neg, add_assoc] using
        integrableOn_cpow_mul_cexp_neg_mul_Ioi hsm_pos hzm
    let Ct : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖kern_t t‖
    have hint_y : ∀ Y₀ (w : Fin m → ℂ),
        Integrable (fun y : ℝ ↦ g (Y₀, (w, y))) volume ∧
          ∫ y : ℝ, ‖g (Y₀, (w, y))‖ =
            if Y₀ ∈ hermPosDefSet m then
              ‖cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
                ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ))‖ *
                Real.exp (-zm.re * q Y₀ w) * Ct
            else 0 := by
      intro Y₀ w
      by_cases hY₀ : Y₀ ∈ hermPosDefSet m
      · let c₀ : ℂ := cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
            ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
            cexp (-zm * (q Y₀ w : ℂ))
        have hfn : (fun y : ℝ ↦ g (Y₀, (w, y))) =
            fun y : ℝ ↦ ((Set.Ioi (0 : ℝ)).indicator (fun t ↦ c₀ * kern_t t)) (y - q Y₀ w) := by
          funext y
          rw [hg_eval]
          simp only [hY₀, true_and, Set.indicator, Set.mem_Ioi, sub_pos, c₀, kern_t]
        have hind_int : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t ↦ c₀ * kern_t t)) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr (hkern_int.const_mul c₀)
        have hind_int' : Integrable
            (fun y : ℝ ↦ ((Set.Ioi (0 : ℝ)).indicator (fun t ↦ c₀ * kern_t t)) (y + -q Y₀ w))
            volume :=
          ((MeasureTheory.measurePreserving_add_right volume (-q Y₀ w)).integrable_comp_emb
            (MeasurableEquiv.addRight (-q Y₀ w)).measurableEmbedding).mpr hind_int
        have hg_int : Integrable (fun y : ℝ ↦ g (Y₀, (w, y))) volume := by
          rw [hfn]; simpa [sub_eq_add_neg] using hind_int'
        refine ⟨hg_int, ?_⟩
        have hnorm_fn : (fun y : ℝ ↦ ‖g (Y₀, (w, y))‖) =
            fun y : ℝ ↦ ((Set.Ioi (0 : ℝ)).indicator (fun t ↦ ‖c₀‖ * ‖kern_t t‖))
              (y + -q Y₀ w) := by
          funext y
          have hy := congrFun hfn y
          rw [hy]
          simp only [sub_eq_add_neg, Set.indicator_apply]
          split_ifs <;> simp
        rw [hnorm_fn, MeasureTheory.integral_add_right_eq_self]
        rw [MeasureTheory.integral_indicator measurableSet_Ioi,
          MeasureTheory.integral_const_mul]
        have hnorm_c₀ : ‖c₀‖ =
            ‖cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
              ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ))‖ *
              Real.exp (-zm.re * q Y₀ w) := by
          dsimp only [c₀]
          rw [norm_mul, Complex.norm_exp]
          simp [Complex.mul_re]
        simp only [hY₀, ite_true, Ct, hnorm_c₀, mul_assoc]
      · have hg0 : ∀ y : ℝ, g (Y₀, (w, y)) = 0 := fun y ↦ by rw [hg_eval]; simp [hY₀]
        simp [hg0, hY₀]
    have hint_w : ∀ Y₀,
        Integrable (fun w : Fin m → ℂ ↦ ∫ y : ℝ, ‖g (Y₀, (w, y))‖) volume ∧
          ∫ w : Fin m → ℂ, (∫ y : ℝ, ‖g (Y₀, (w, y))‖) =
            if Y₀ ∈ hermPosDefSet m then
              Ct * (Real.pi / zm.re) ^ m *
                ‖cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
                  ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m)‖
            else 0 := by
      intro Y₀
      by_cases hY₀ : Y₀ ∈ hermPosDefSet m
      · have hY₀pos : (Y₀ : Matrix (Fin m) (Fin m) ℂ).PosDef := mem_hermPosDefSet_iff.mp hY₀
        have hgauss_int : Integrable (fun w : Fin m → ℂ ↦ Real.exp (-zm.re * q Y₀ w)) volume := by
          have hz_re : 0 < (zm.re : ℂ).re := by simpa using hzm
          have hi := (integrable_fin_cexp_neg_mul_posDef_inv hY₀pos hz_re).norm
          refine hi.congr (Filter.Eventually.of_forall fun w ↦ ?_)
          have him : (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w).im = 0 :=
            hY₀pos.inv.isHermitian.im_star_dotProduct_mulVec_self w
          dsimp only
          rw [Complex.norm_exp]
          simp [q, Complex.mul_re, him]
        have hfn_w : (fun w : Fin m → ℂ ↦ ∫ y : ℝ, ‖g (Y₀, (w, y))‖) =
            fun w : Fin m → ℂ ↦
              (‖cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
                ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ))‖ * Ct) *
                Real.exp (-zm.re * q Y₀ w) := by
          funext w
          rw [(hint_y Y₀ w).2]
          simp only [hY₀, ite_true]
          ring
        refine ⟨by rw [hfn_w]; exact hgauss_int.const_mul _, ?_⟩
        have hgauss_val : ∫ w : Fin m → ℂ, Real.exp (-zm.re * q Y₀ w) =
            (Real.pi / zm.re) ^ m * (Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re := by
          have hz_re : 0 < (zm.re : ℂ).re := by simpa using hzm
          have hi := integrable_fin_cexp_neg_mul_posDef_inv hY₀pos hz_re
          have hval := integral_fin_cexp_neg_mul_posDef_inv hY₀pos hz_re
          have hre_int := Complex.reCLM.integral_comp_comm hi
          have hre_fn : (fun w : Fin m → ℂ ↦
              Complex.reCLM (cexp (-(zm.re : ℂ) *
                (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w)))) =
              fun w : Fin m → ℂ ↦ Real.exp (-zm.re * q Y₀ w) := by
            funext w
            have him : (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w).im = 0 :=
              hY₀pos.inv.isHermitian.im_star_dotProduct_mulVec_self w
            have hq_eq : (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w) = (q Y₀ w : ℂ) :=
              Complex.ext rfl him
            change (cexp (-(zm.re : ℂ) * _)).re = _
            rw [hq_eq, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
              Complex.ofReal_re]
          rw [hre_fn] at hre_int
          rw [hre_int, hval]
          change (((Real.pi : ℂ) / (zm.re : ℂ)) ^ m *
            (Y₀ : Matrix (Fin m) (Fin m) ℂ).det).re = _
          have hpow_eq : ((Real.pi : ℂ) / (zm.re : ℂ)) ^ m =
              (((Real.pi / zm.re) ^ m : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hpow_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hfn_w, MeasureTheory.integral_const_mul, hgauss_val]
        simp only [hY₀, ite_true]
        have hdet_pos : 0 < (Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re :=
          herm_posDef_det_re_pos hY₀
        have hdet_eq : (Y₀ : Matrix (Fin m) (Fin m) ℂ).det =
            ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re : ℂ) :=
          Complex.ext rfl (herm_det_im Y₀)
        have hnorm_det : ‖((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ))‖ *
            (Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re =
            ‖((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m)‖ := by
          rw [hdet_eq, Complex.norm_cpow_eq_rpow_re_of_pos hdet_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hdet_pos]
          have hre1 : (s - ((m + 1 : ℕ) : ℂ)).re = s.re - m - 1 := by
            simp; ring
          have hre2 : (s - (m : ℂ)).re = s.re - m := by simp
          rw [hre1, hre2]
          calc ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re) ^ (s.re - m - 1) *
                (Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re
              = ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re) ^ (s.re - m - 1) *
                  ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re) ^ (s.re - m - 1 + 1) :=
                (Real.rpow_add hdet_pos _ _).symm
            _ = ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re) ^ (s.re - m) := by ring_nf
        rw [norm_mul, norm_mul]
        calc ‖cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i)‖ *
              ‖((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ))‖ * Ct *
              ((Real.pi / zm.re) ^ m * (Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re)
            = Ct * (Real.pi / zm.re) ^ m *
                (‖cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i)‖ *
                  (‖((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ))‖ *
                    (Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re)) := by ring
          _ = Ct * (Real.pi / zm.re) ^ m *
                (‖cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i)‖ *
                  ‖((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m)‖) := by rw [hnorm_det]
      · have hw0 : (fun w : Fin m → ℂ ↦ ∫ y : ℝ, ‖g (Y₀, (w, y))‖) = 0 := by
          funext w; rw [(hint_y Y₀ w).2]; simp [hY₀]
        simp [hw0, hY₀]
    have hg_pair_int : ∀ Y₀, Integrable (fun p : (Fin m → ℂ) × ℝ ↦ g (Y₀, p))
        ((volume : Measure (Fin m → ℂ)).prod (volume : Measure ℝ)) := by
      intro Y₀
      have haesm : AEStronglyMeasurable (fun p : (Fin m → ℂ) × ℝ ↦ g (Y₀, p))
          ((volume : Measure (Fin m → ℂ)).prod (volume : Measure ℝ)) :=
        (hmeas_g.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [MeasureTheory.integrable_prod_iff haesm]
      exact ⟨Filter.Eventually.of_forall fun w ↦ (hint_y Y₀ w).1, (hint_w Y₀).1⟩
    have hg_int : Integrable g μ := by
      rw [MeasureTheory.integrable_prod_iff hmeas_g.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall hg_pair_int, ?_⟩
      have hnorm_Y₀ : (fun Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) ↦
          ∫ p : (Fin m → ℂ) × ℝ, ‖g (Y₀, p)‖ ∂(volume.prod volume)) =
          fun Y₀ ↦ (Ct * (Real.pi / zm.re) ^ m) *
            ((hermPosDefSet m).indicator
              (fun Y₀ ↦ ‖cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
                ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m)‖) Y₀) := by
        funext Y₀
        have hnorm_int : Integrable (fun p : (Fin m → ℂ) × ℝ ↦ ‖g (Y₀, p)‖)
            ((volume : Measure (Fin m → ℂ)).prod (volume : Measure ℝ)) :=
          (hg_pair_int Y₀).norm
        rw [MeasureTheory.integral_prod _ hnorm_int, (hint_w Y₀).2]
        simp only [Set.indicator_apply]
        split_ifs <;> ring
      rw [hnorm_Y₀]
      have hnorm_ih : Integrable ((hermPosDefSet m).indicator
          (fun Y₀ ↦ ‖cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
            ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m)‖)) μ₀ := by
        have hi : Integrable ((hermPosDefSet m).indicator
            (fun Y₀ ↦ cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
              ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m))) μ₀ :=
          (integrable_indicator_iff (measurableSet_hermPosDefSet m)).mpr ih_res.1
        exact hi.norm.congr (Filter.Eventually.of_forall fun Y₀ ↦ by
          simp only [Set.indicator_apply]; split_ifs <;> simp)
      exact hnorm_ih.const_mul _
    have hf_intOn : IntegrableOn f (hermPosDefSet (m + 1)) (TauCeti.hermitianLebesgue (m + 1)) :=
      (integrable_indicator_iff (measurableSet_hermPosDefSet (m + 1))).mp
        ((hmp.integrable_comp_emb eH.symm.measurableEmbedding).mp hg_int)
    refine ⟨hf_intOn, ?_⟩
    rw [← MeasureTheory.integral_indicator (measurableSet_hermPosDefSet (m + 1))]
    change ∫ Y, (hermPosDefSet (m + 1)).indicator f Y ∂TauCeti.hermitianLebesgue (m + 1) = _
    rw [← hmp.integral_comp']
    change ∫ p, g p ∂μ = _
    rw [MeasureTheory.integral_prod g hg_int]
    have hinner : ∀ Y₀, ∫ p : (Fin m → ℂ) × ℝ, g (Y₀, p) ∂(volume.prod volume) =
        if Y₀ ∈ hermPosDefSet m then
          (Real.pi : ℂ) ^ m * Complex.Gamma (s - m) * zm ^ (-s) *
            (cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
              ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m))
        else 0 := by
      intro Y₀
      by_cases hY₀ : Y₀ ∈ hermPosDefSet m
      · have hY₀pos : (Y₀ : Matrix (Fin m) (Fin m) ℂ).PosDef := mem_hermPosDefSet_iff.mp hY₀
        rw [MeasureTheory.integral_prod _ (hg_pair_int Y₀)]
        have hy_eval : ∀ w : Fin m → ℂ, ∫ y : ℝ, g (Y₀, (w, y)) =
            cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
              ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
              cexp (-zm * (q Y₀ w : ℂ)) * (zm ^ (-(s - m)) * Complex.Gamma (s - m)) := by
          intro w
          let c₀ : ℂ := cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
              ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
              cexp (-zm * (q Y₀ w : ℂ))
          have hfn : (fun y : ℝ ↦ g (Y₀, (w, y))) =
              fun y : ℝ ↦ ((Set.Ioi (0 : ℝ)).indicator (fun t ↦ c₀ * kern_t t))
                (y - q Y₀ w) := by
            funext y
            rw [hg_eval]
            simp only [hY₀, true_and, Set.indicator, Set.mem_Ioi, sub_pos, c₀, kern_t]
          have hfn' : (fun y : ℝ ↦ g (Y₀, (w, y))) =
              fun y : ℝ ↦ ((Set.Ioi (0 : ℝ)).indicator (fun t ↦ c₀ * kern_t t))
                (y + -q Y₀ w) := by
            simpa [sub_eq_add_neg] using hfn
          rw [hfn', MeasureTheory.integral_add_right_eq_self,
            MeasureTheory.integral_indicator measurableSet_Ioi,
            MeasureTheory.integral_const_mul]
          have hgamma_val : ∫ t in Set.Ioi (0 : ℝ), kern_t t =
              zm ^ (-(s - m)) * Complex.Gamma (s - m) := by
            simpa [kern_t, sub_eq_add_neg, add_assoc] using
              integral_cpow_mul_cexp_neg_mul_Ioi hsm_pos hzm
          rw [hgamma_val]
        simp_rw [hy_eval]
        have hconst_w : (fun w : Fin m → ℂ ↦
            cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
              ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
              cexp (-zm * (q Y₀ w : ℂ)) * (zm ^ (-(s - m)) * Complex.Gamma (s - m))) =
            fun w : Fin m → ℂ ↦
              (cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
                ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
                (zm ^ (-(s - m)) * Complex.Gamma (s - m))) *
                cexp (-zm * (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w)) := by
          funext w
          have him : (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w).im = 0 :=
            hY₀pos.inv.isHermitian.im_star_dotProduct_mulVec_self w
          have hq_eq : (star w ⬝ᵥ (Y₀ : Matrix (Fin m) (Fin m) ℂ)⁻¹ *ᵥ w) = (q Y₀ w : ℂ) :=
            Complex.ext rfl him
          rw [hq_eq]
          ring
        rw [hconst_w, MeasureTheory.integral_const_mul,
          integral_fin_cexp_neg_mul_posDef_inv hY₀pos hzm]
        simp only [hY₀, ite_true]
        have hdet_pos : 0 < (Y₀ : Matrix (Fin m) (Fin m) ℂ).det.re :=
          herm_posDef_det_re_pos hY₀
        have hdet_ne : (Y₀ : Matrix (Fin m) (Fin m) ℂ).det ≠ 0 := by
          intro h0; rw [h0] at hdet_pos; simp at hdet_pos
        have hcpow_det : ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
            (Y₀ : Matrix (Fin m) (Fin m) ℂ).det =
            ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m) := by
          calc ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
                (Y₀ : Matrix (Fin m) (Fin m) ℂ).det
              = ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
                  ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (1 : ℂ) := by rw [Complex.cpow_one]
            _ = ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ) + 1) :=
                (Complex.cpow_add _ _ hdet_ne).symm
            _ = ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m) := by
                congr 1; push_cast; ring
        have hzm_cpow : zm ^ (-(s - m)) * (Real.pi / zm) ^ m =
            (Real.pi : ℂ) ^ m * zm ^ (-s) := by
          rw [div_pow, ← Complex.cpow_natCast zm m]
          have hpow : zm ^ (-(s - (m : ℂ))) * (zm ^ (m : ℂ))⁻¹ = zm ^ (-s) := by
            rw [← Complex.cpow_neg zm (m : ℂ), ← Complex.cpow_add _ _ hzm_ne]
            congr 1; ring
          calc zm ^ (-(s - (m : ℂ))) * ((Real.pi : ℂ) ^ m / zm ^ (m : ℂ))
              = (Real.pi : ℂ) ^ m * (zm ^ (-(s - (m : ℂ))) * (zm ^ (m : ℂ))⁻¹) := by ring
            _ = (Real.pi : ℂ) ^ m * zm ^ (-s) := by rw [hpow]
        calc (cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
                ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
                (zm ^ (-(s - m)) * Complex.Gamma (s - m))) *
              ((Real.pi / zm) ^ m * (Y₀ : Matrix (Fin m) (Fin m) ℂ).det)
            = (cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
                (((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - ((m + 1 : ℕ) : ℂ)) *
                  (Y₀ : Matrix (Fin m) (Fin m) ℂ).det)) *
                Complex.Gamma (s - m) * (zm ^ (-(s - m)) * (Real.pi / zm) ^ m) := by ring
          _ = (Real.pi : ℂ) ^ m * Complex.Gamma (s - m) * zm ^ (-s) *
                (cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
                  ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m)) := by
              rw [hcpow_det, hzm_cpow]; ring
      · rw [MeasureTheory.integral_prod _ (hg_pair_int Y₀)]
        have hy0 : ∀ w, ∫ y : ℝ, g (Y₀, (w, y)) = 0 := by
          intro w; have hfn : (fun y : ℝ ↦ g (Y₀, (w, y))) = 0 := by
            funext y; rw [hg_eval]; simp [hY₀]
          simp [hfn]
        simp [hy0, hY₀]
    simp_rw [hinner]
    have houter : (fun Y₀ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) ↦
        if Y₀ ∈ hermPosDefSet m then
          (Real.pi : ℂ) ^ m * Complex.Gamma (s - m) * zm ^ (-s) *
            (cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
              ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m))
        else 0) =
        fun Y₀ ↦ ((Real.pi : ℂ) ^ m * Complex.Gamma (s - m) * zm ^ (-s)) *
          ((hermPosDefSet m).indicator
            (fun Y₀ ↦ cexp (-∑ i : Fin m, z₀ i * (Y₀ : Matrix (Fin m) (Fin m) ℂ) i i) *
              ((Y₀ : Matrix (Fin m) (Fin m) ℂ).det) ^ (s - m)) Y₀) := by
      funext Y₀
      simp only [Set.indicator_apply]
      split_ifs <;> simp
    rw [houter, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_indicator (measurableSet_hermPosDefSet m), ih_res.2,
      hermitianGamma_succ, Fin.prod_univ_castSucc]
    simp only [z₀, zm]
    ring

/-- Integrability of the diagonal matrix Laplace integrand on $\mathrm{Herm}_n^+(\mathbb{C})$. -/
theorem integrableOn_hermPosDef_cexp_trace_diag {n : ℕ} {s : ℂ} (hs : (n : ℝ) - 1 < s.re)
    {z : Fin n → ℂ} (hz : ∀ i, 0 < (z i).re) :
    IntegrableOn (fun Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      cexp (-∑ i : Fin n, z i * (Y : Matrix (Fin n) (Fin n) ℂ) i i) *
        ((Y : Matrix (Fin n) (Fin n) ℂ).det) ^ (s - n))
      (hermPosDefSet n) (TauCeti.hermitianLebesgue n) :=
  (laplace_diag_aux n hs hz).1

/-- Diagonal complexified matrix Laplace transform:
$\int_{\mathrm{Herm}_n^+(\mathbb{C})} \exp(-\sum_{i=0}^{n-1} z_i Y_{ii}) (\det Y)^{s - n}\,dY =
\Gamma_n(s) \prod_{i=0}^{n-1} z_i^{-s}$ for $\mathrm{Re}(z_i) > 0$ and
$\mathrm{Re}(s) > n - 1$. -/
theorem integral_hermPosDef_cexp_trace_diag {n : ℕ} {s : ℂ} (hs : (n : ℝ) - 1 < s.re)
    {z : Fin n → ℂ} (hz : ∀ i, 0 < (z i).re) :
    ∫ Y in hermPosDefSet n,
      cexp (-∑ i : Fin n, z i * (Y : Matrix (Fin n) (Fin n) ℂ) i i) *
        ((Y : Matrix (Fin n) (Fin n) ℂ).det) ^ (s - n) ∂TauCeti.hermitianLebesgue n =
      hermitianGamma n s * ∏ i : Fin n, (z i) ^ (-s) :=
  (laplace_diag_aux n hs hz).2

/-- Real positive-definite Hermitian matrix Laplace transform:
$\int_{\mathrm{Herm}_n^+(\mathbb{C})} e^{-\mathrm{Tr}(P Y)} (\det Y)^{s - n}\,dY =
\Gamma_n(s) (\det P)^{-s}$ for $P \in \mathrm{Herm}_n^+(\mathbb{C})$ and
$\mathrm{Re}(s) > n - 1$. -/
theorem integral_hermPosDef_cexp_trace_det {n : ℕ} {s : ℂ} (hs : (n : ℝ) - 1 < s.re)
    (P : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (hP : P ∈ hermPosDefSet n) :
    ∫ Y in hermPosDefSet n,
      cexp (-((P : Matrix (Fin n) (Fin n) ℂ) *
        (Y : Matrix (Fin n) (Fin n) ℂ)).trace) *
        ((Y : Matrix (Fin n) (Fin n) ℂ).det) ^ (s - n) ∂TauCeti.hermitianLebesgue n =
      hermitianGamma n s * ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-s) := by
  have hPpos : (P : Matrix (Fin n) (Fin n) ℂ).PosDef := mem_hermPosDefSet_iff.mp hP
  let U := hPpos.1.eigenvectorUnitary
  let eig := hPpos.1.eigenvalues
  have heig_pos : ∀ i, 0 < eig i := hPpos.eigenvalues_pos
  have hspec : (P : Matrix (Fin n) (Fin n) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ (eig i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hsp := hPpos.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    exact hsp
  let eU :=
    (Matrix.UnitaryGroup.hermitianConj U).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eU (TauCeti.hermitianLebesgue n) (TauCeti.hermitianLebesgue n) :=
    Matrix.UnitaryGroup.measurePreserving_hermitianConj_hermitianLebesgue U
  have hpre : eU ⁻¹' hermPosDefSet n = hermPosDefSet n := by
    ext W; exact hermitianConj_mem_hermPosDefSet_iff U W
  have hmp_restr : MeasurePreserving eU
      ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n))
      ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n)) := by
    have h := hmp.restrict_preimage (measurableSet_hermPosDefSet n)
    rwa [hpre] at h
  rw [← hmp_restr.integral_comp']
  have htrace : ∀ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      ((P : Matrix (Fin n) (Fin n) ℂ) *
        ((Matrix.UnitaryGroup.hermitianConj U W :
          selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ)).trace =
        ∑ i : Fin n, (eig i : ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) i i := by
    intro W
    rw [hspec]
    exact trace_unitary_conj_diag_mul_hermConj U (fun i ↦ (eig i : ℂ)) W
  have hintegrand : (fun W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      cexp (-((P : Matrix (Fin n) (Fin n) ℂ) *
        ((eU W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ)).trace) *
        (((eU W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ).det) ^ (s - n)) =
      fun W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        cexp (-∑ i : Fin n, (eig i : ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) i i) *
          ((W : Matrix (Fin n) (Fin n) ℂ).det) ^ (s - n) := by
    funext W
    change cexp (-((P : Matrix (Fin n) (Fin n) ℂ) *
        ((Matrix.UnitaryGroup.hermitianConj U W :
          selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ)).trace) *
        (((Matrix.UnitaryGroup.hermitianConj U W :
          selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ).det) ^ (s - n) = _
    rw [htrace W, hermitianConj_det U W]
  change ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) in hermPosDefSet n,
      cexp (-((P : Matrix (Fin n) (Fin n) ℂ) *
        ((eU W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ)).trace) *
        (((eU W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ).det) ^ (s - n) ∂TauCeti.hermitianLebesgue n = _
  rw [hintegrand, integral_hermPosDef_cexp_trace_diag hs (fun i ↦ by simpa using heig_pos i)]
  congr 1
  have hdetP : (P : Matrix (Fin n) (Fin n) ℂ).det = ∏ i : Fin n, (eig i : ℂ) :=
    (posDef_spectral_inv hPpos).2
  rw [hdetP, prod_ofReal_cpow n eig heig_pos (-s)]

/-- Complexified Hermitian matrix Laplace transform at integer weight $k \ge n$:
$\int_{\mathrm{Herm}_n^+(\mathbb{C})} e^{-\mathrm{Tr}((P - i B) Y)} (\det Y)^{k - n}\,dY =
\Gamma_n(k) \det(P - i B)^{-k}$ for $P \in \mathrm{Herm}_n^+(\mathbb{C})$ and
$B \in \mathrm{Herm}_n(\mathbb{C})$. -/
theorem integral_hermPosDef_cexp_trace_sub_I_mul {n k : ℕ} (hk : n ≤ k)
    (P : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (hP : P ∈ hermPosDefSet n)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ∫ Y in hermPosDefSet n,
      cexp (-(((P : Matrix (Fin n) (Fin n) ℂ) -
        Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) *
        (Y : Matrix (Fin n) (Fin n) ℂ)).trace) *
        ((Y : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) ∂TauCeti.hermitianLebesgue n =
      hermitianGamma n k *
        (((P : Matrix (Fin n) (Fin n) ℂ) -
          Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ := by
  have hPpos : (P : Matrix (Fin n) (Fin n) ℂ).PosDef := mem_hermPosDefSet_iff.mp hP
  let UP := hPpos.1.eigenvectorUnitary
  let eig := hPpos.1.eigenvalues
  have heig_pos : ∀ i, 0 < eig i := hPpos.eigenvalues_pos
  let r : Fin n → ℝ := fun i ↦ (Real.sqrt (eig i))⁻¹
  have hr_pos : ∀ i, 0 < r i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (heig_pos i))
  have hr_sq : ∀ i, (r i : ℂ) ^ 2 * (eig i : ℂ) = 1 := by
    intro i
    have hsq : Real.sqrt (eig i) ^ 2 = eig i := Real.sq_sqrt (heig_pos i).le
    have hre : r i ^ 2 * eig i = 1 := by
      dsimp only [r]
      rw [inv_pow, hsq]
      field_simp [(heig_pos i).ne']
    exact_mod_cast hre
  let M : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    hermDiagCongr r ((Matrix.UnitaryGroup.hermitianConj UP).symm B)
  have hM_herm := isHermitian_coe M
  let UM := hM_herm.eigenvectorUnitary
  let μ := hM_herm.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (r i : ℂ))
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (eig i) : ℂ))
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (Real.sqrt (eig i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (heig_pos i)).ne'
      simp [r, hne]
    · simp [hij]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (Real.sqrt (eig i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (heig_pos i)).ne'
      simp [r, hne]
    · simp [hij]
  have hP_fact : (P : Matrix (Fin n) (Fin n) ℂ) =
      (UP : Matrix (Fin n) (Fin n) ℂ) * (Dinv * Dinv) *
        (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hsp := hPpos.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
    have hD2 : Dinv * Dinv = Matrix.diagonal (RCLike.ofReal ∘ eig) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Function.comp_apply, Matrix.diagonal_apply_eq]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (heig_pos i).le]
        rfl
      · simp [hij]
    rw [hD2]
    exact hsp
  have hM_spec : (M : Matrix (Fin n) (Fin n) ℂ) =
      (UM : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (μ i : ℂ)) *
        (UM : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hsp := hM_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
    exact hsp
  let Φ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) →
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    fun X ↦ Matrix.UnitaryGroup.hermitianConj UP (hermDiagCongr r X)
  let F0 : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) → ℂ := fun Y ↦
    cexp (-(((P : Matrix (Fin n) (Fin n) ℂ) -
      Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) *
      (Y : Matrix (Fin n) (Fin n) ℂ)).trace) *
      ((Y : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n)
  let eUP :=
    (Matrix.UnitaryGroup.hermitianConj UP).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdiag_coe : ∀ (d : Fin n → ℝ) (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)),
      ((hermDiagCongr d A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (A : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    intro d A
    ext i j
    simp [hermDiagCongr_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
  have hM_coe : (M : Matrix (Fin n) (Fin n) ℂ) =
      D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ * (B : Matrix (Fin n) (Fin n) ℂ) *
        (UP : Matrix (Fin n) (Fin n) ℂ) * D := by
    dsimp only [M]
    rw [hdiag_coe, Matrix.UnitaryGroup.coe_hermitianConj_symm_apply]
    simp only [D, Matrix.mul_assoc]
  have hmpUP : MeasurePreserving eUP (TauCeti.hermitianLebesgue n) (TauCeti.hermitianLebesgue n) :=
    Matrix.UnitaryGroup.measurePreserving_hermitianConj_hermitianLebesgue UP
  have hpreUP : eUP ⁻¹' hermPosDefSet n = hermPosDefSet n := by
    ext A; exact hermitianConj_mem_hermPosDefSet_iff UP A
  have hmpUP_r : MeasurePreserving eUP
      ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n))
      ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n)) := by
    have h := hmpUP.restrict_preimage (measurableSet_hermPosDefSet n)
    rwa [hpreUP] at h
  have hF0_meas : AEStronglyMeasurable (fun A ↦ F0 (eUP A)) (TauCeti.hermitianLebesgue n) := by
    have hcont_mat : Continuous
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
          ((eUP A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ)) :=
      (continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j).comp
        (Matrix.UnitaryGroup.hermitianConj UP).continuous
    have h1 : Measurable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        cexp (-(((P : Matrix (Fin n) (Fin n) ℂ) -
          Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) *
          ((eUP A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ)).trace)) :=
      Complex.continuous_exp.measurable.comp
        (continuous_const.mul hcont_mat).matrix_trace.neg.measurable
    have h2 : Measurable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (((eUP A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n)) :=
      (measurable_cpow_const _).comp hcont_mat.matrix_det.measurable
    exact (h1.mul h2).aestronglyMeasurable
  have hstep1 : ∫ Y in hermPosDefSet n, F0 Y ∂TauCeti.hermitianLebesgue n =
      ∫ A in hermPosDefSet n, F0 (eUP A) ∂TauCeti.hermitianLebesgue n := by
    rw [← hmpUP_r.integral_comp']
  have hstep2 : ∫ X in hermPosDefSet n, F0 (Φ X) ∂TauCeti.hermitianLebesgue n =
      ((∏ i : Fin n, r i) ^ (-(2 * (n : ℤ)))) •
        ∫ A in hermPosDefSet n, F0 (eUP A) ∂TauCeti.hermitianLebesgue n := by
    simpa [Φ, eUP] using setIntegral_hermitianLebesgue_hermDiagCongr hr_pos
      (fun A ↦ F0 (eUP A)) hF0_meas
  have hdetP : (P : Matrix (Fin n) (Fin n) ℂ).det = ∏ i : Fin n, (eig i : ℂ) :=
    (posDef_spectral_inv hPpos).2
  have hdetP_pos : 0 < (P : Matrix (Fin n) (Fin n) ℂ).det.re := herm_posDef_det_re_pos hP
  have hdetP_ne : (P : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by
    intro h0; rw [h0] at hdetP_pos; simp at hdetP_pos
  have hr_prod : (∏ i : Fin n, (r i : ℂ)) ^ 2 = ((P : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ := by
    rw [hdetP, ← Finset.prod_pow]
    have hmul : (∏ i : Fin n, (r i : ℂ) ^ 2) * (∏ i : Fin n, (eig i : ℂ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      simp [hr_sq]
    exact eq_inv_of_mul_eq_one_left hmul
  have hr_prod_r : (∏ i : Fin n, r i) ^ 2 = ((P : Matrix (Fin n) (Fin n) ℂ).det.re)⁻¹ := by
    have hP_re : (P : Matrix (Fin n) (Fin n) ℂ).det = ((P : Matrix (Fin n) (Fin n) ℂ).det.re : ℂ) :=
      Complex.ext rfl (herm_det_im P)
    have h1 : (((∏ i : Fin n, r i) ^ 2 : ℝ) : ℂ) =
        ((((P : Matrix (Fin n) (Fin n) ℂ).det.re)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, ← hP_re, ← hr_prod]
      push_cast; rfl
    exact_mod_cast h1
  have hscale_eq : ∫ Y in hermPosDefSet n, F0 Y ∂TauCeti.hermitianLebesgue n =
      ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-(n : ℤ)) *
        ∫ X in hermPosDefSet n, F0 (Φ X) ∂TauCeti.hermitianLebesgue n := by
    have hr_pos_prod : 0 < ∏ i : Fin n, r i := Finset.prod_pos fun i _ ↦ hr_pos i
    have hpow_ne : (∏ i : Fin n, r i) ^ (-(2 * (n : ℤ))) ≠ 0 := zpow_ne_zero _ hr_pos_prod.ne'
    have hinv : ((∏ i : Fin n, r i) ^ (-(2 * (n : ℤ))))⁻¹ =
        (∏ i : Fin n, r i) ^ (2 * (n : ℤ)) := by
      rw [← _root_.zpow_neg, neg_neg]
    have hreal_c : (((∏ i : Fin n, r i) ^ (2 * (n : ℤ)) : ℝ) : ℂ) =
        ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-(n : ℤ)) := by
      have hdetP_eq : (P : Matrix (Fin n) (Fin n) ℂ).det =
          ((P : Matrix (Fin n) (Fin n) ℂ).det.re : ℂ) := Complex.ext rfl (herm_det_im P)
      have h2 : (∏ i : Fin n, r i) ^ (2 * (n : ℤ)) = ((∏ i : Fin n, r i) ^ 2) ^ (n : ℤ) := by
        rw [← zpow_natCast _ 2, ← _root_.zpow_mul]
        congr 1
      rw [h2, hr_prod_r, _root_.inv_zpow, ← _root_.zpow_neg, hdetP_eq]
      push_cast; rfl
    have hsm : ((∏ i : Fin n, r i) ^ (2 * (n : ℤ))) •
        (((∏ i : Fin n, r i) ^ (-(2 * (n : ℤ)))) •
          ∫ A in hermPosDefSet n, F0 (eUP A) ∂TauCeti.hermitianLebesgue n) =
        ∫ A in hermPosDefSet n, F0 (eUP A) ∂TauCeti.hermitianLebesgue n := by
      rw [smul_smul, ← hinv, inv_mul_cancel₀ hpow_ne, one_smul]
    rw [hstep1, ← hsm, ← hstep2, Complex.real_smul, hreal_c]
  let eUM :=
    (Matrix.UnitaryGroup.hermitianConj UM).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmpUM : MeasurePreserving eUM (TauCeti.hermitianLebesgue n) (TauCeti.hermitianLebesgue n) :=
    Matrix.UnitaryGroup.measurePreserving_hermitianConj_hermitianLebesgue UM
  have hpreUM : eUM ⁻¹' hermPosDefSet n = hermPosDefSet n := by
    ext W; exact hermitianConj_mem_hermPosDefSet_iff UM W
  have hmpUM_r : MeasurePreserving eUM
      ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n))
      ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n)) := by
    have h := hmpUM.restrict_preimage (measurableSet_hermPosDefSet n)
    rwa [hpreUM] at h
  have hΦ_trace : ∀ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      (((P : Matrix (Fin n) (Fin n) ℂ) - Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) *
        ((Φ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ)).trace =
        ((1 - Complex.I • (M : Matrix (Fin n) (Fin n) ℂ)) *
          (X : Matrix (Fin n) (Fin n) ℂ)).trace := by
    intro X
    have hΦ_coe : ((Φ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) =
        (UP : Matrix (Fin n) (Fin n) ℂ) * (D * (X : Matrix (Fin n) (Fin n) ℂ) * D) *
          (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      dsimp only [Φ]
      rw [Matrix.UnitaryGroup.coe_hermitianConj_apply, hdiag_coe]
    have htP : ((P : Matrix (Fin n) (Fin n) ℂ) *
        ((Φ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ)).trace = (X : Matrix (Fin n) (Fin n) ℂ).trace := by
      rw [hΦ_coe, hP_fact]
      calc ((UP : Matrix (Fin n) (Fin n) ℂ) * (Dinv * Dinv) *
              (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ *
              ((UP : Matrix (Fin n) (Fin n) ℂ) * (D * (X : Matrix (Fin n) (Fin n) ℂ) * D) *
                (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ)).trace
          = ((UP : Matrix (Fin n) (Fin n) ℂ) * (Dinv * (Dinv * D) *
              (X : Matrix (Fin n) (Fin n) ℂ) * D) *
              (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ).trace := by
            congr 1
            calc (UP : Matrix (Fin n) (Fin n) ℂ) * (Dinv * Dinv) *
                  (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ *
                  ((UP : Matrix (Fin n) (Fin n) ℂ) * (D * (X : Matrix (Fin n) (Fin n) ℂ) * D) *
                    (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ)
                = (UP : Matrix (Fin n) (Fin n) ℂ) * (Dinv * Dinv) *
                    ((UP : Matrix (Fin n) (Fin n) ℂ)ᴴ * (UP : Matrix (Fin n) (Fin n) ℂ)) *
                    (D * (X : Matrix (Fin n) (Fin n) ℂ) * D) *
                    (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
              _ = (UP : Matrix (Fin n) (Fin n) ℂ) *
                    (Dinv * (Dinv * D) * (X : Matrix (Fin n) (Fin n) ℂ) * D) *
                    (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
                  rw [unitary_conjTranspose_mul UP, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
        _ = ((UP : Matrix (Fin n) (Fin n) ℂ)ᴴ * (UP : Matrix (Fin n) (Fin n) ℂ) *
              (Dinv * (X : Matrix (Fin n) (Fin n) ℂ) * D)).trace := by
            rw [hDinvD, Matrix.mul_one, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = (D * Dinv * (X : Matrix (Fin n) (Fin n) ℂ)).trace := by
            rw [unitary_conjTranspose_mul UP, Matrix.one_mul, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = (X : Matrix (Fin n) (Fin n) ℂ).trace := by rw [hDD, Matrix.one_mul]
    have htB : ((B : Matrix (Fin n) (Fin n) ℂ) *
        ((Φ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ)).trace =
        ((M : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace := by
      rw [hΦ_coe, hM_coe]
      calc ((B : Matrix (Fin n) (Fin n) ℂ) * ((UP : Matrix (Fin n) (Fin n) ℂ) *
              (D * (X : Matrix (Fin n) (Fin n) ℂ) * D) *
              (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ)).trace
          = (((B : Matrix (Fin n) (Fin n) ℂ) * (UP : Matrix (Fin n) (Fin n) ℂ) * D *
              (X : Matrix (Fin n) (Fin n) ℂ)) *
              (D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
              ((B : Matrix (Fin n) (Fin n) ℂ) * (UP : Matrix (Fin n) (Fin n) ℂ) * D *
                (X : Matrix (Fin n) (Fin n) ℂ))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ * (B : Matrix (Fin n) (Fin n) ℂ) *
              (UP : Matrix (Fin n) (Fin n) ℂ) * D) * (X : Matrix (Fin n) (Fin n) ℂ)).trace := by
            simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      htP, htB, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul]
  have hΦ_det : ∀ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      ((Φ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ).det =
        ((P : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ * (X : Matrix (Fin n) (Fin n) ℂ).det := by
    intro X
    change ((Matrix.UnitaryGroup.hermitianConj UP (hermDiagCongr r X) :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
      Matrix (Fin n) (Fin n) ℂ).det = _
    rw [hermitianConj_det UP]
    have hD_det : ((hermDiagCongr r X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) = D * (X : Matrix (Fin n) (Fin n) ℂ) * D :=
      hdiag_coe r X
    rw [hD_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc (∏ i : Fin n, (r i : ℂ)) * (X : Matrix (Fin n) (Fin n) ℂ).det *
          (∏ i : Fin n, (r i : ℂ))
        = (∏ i : Fin n, (r i : ℂ)) ^ 2 * (X : Matrix (Fin n) (Fin n) ℂ).det := by ring
      _ = ((P : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ * (X : Matrix (Fin n) (Fin n) ℂ).det := by
          rw [hr_prod]
  have hΦ_integrand : ∀ X ∈ hermPosDefSet n,
      F0 (Φ X) =
        ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-((k : ℂ) - n)) *
          (cexp (-((1 - Complex.I • (M : Matrix (Fin n) (Fin n) ℂ)) *
            (X : Matrix (Fin n) (Fin n) ℂ)).trace) *
            ((X : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n)) := by
    intro X hX
    have hXdet_pos : 0 < (X : Matrix (Fin n) (Fin n) ℂ).det.re := herm_posDef_det_re_pos hX
    have hXdet_eq : (X : Matrix (Fin n) (Fin n) ℂ).det =
        ((X : Matrix (Fin n) (Fin n) ℂ).det.re : ℂ) := Complex.ext rfl (herm_det_im X)
    have hPdet_eq : (P : Matrix (Fin n) (Fin n) ℂ).det =
        ((P : Matrix (Fin n) (Fin n) ℂ).det.re : ℂ) := Complex.ext rfl (herm_det_im P)
    have hcp : (((Φ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) =
        ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-((k : ℂ) - n)) *
          ((X : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) := by
      rw [hΦ_det X, hPdet_eq, hXdet_eq, ← Complex.ofReal_inv,
        Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hdetP_pos.le) hXdet_pos.le]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hdetP_pos).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdetP_pos.ne')]
      congr 1
      have hl1 : Complex.log (((P : Matrix (Fin n) (Fin n) ℂ).det.re)⁻¹ : ℝ) =
          (Real.log (P : Matrix (Fin n) (Fin n) ℂ).det.re⁻¹ : ℂ) :=
        (Complex.ofReal_log (inv_pos.mpr hdetP_pos).le).symm
      have hl2 : Complex.log ((P : Matrix (Fin n) (Fin n) ℂ).det.re : ℂ) =
          (Real.log (P : Matrix (Fin n) (Fin n) ℂ).det.re : ℂ) :=
        (Complex.ofReal_log hdetP_pos.le).symm
      rw [hl1, hl2, Real.log_inv, Complex.ofReal_neg]
      ring
    dsimp only [F0]
    rw [hΦ_trace X, hcp]
    ring
  have h1M_spec : 1 - Complex.I • (M : Matrix (Fin n) (Fin n) ℂ) =
      (UM : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i ↦ 1 - Complex.I * (μ i : ℂ)) *
        (UM : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hM_spec]
    have hdiag_1 : (1 : Matrix (Fin n) (Fin n) ℂ) =
        (UM : Matrix (Fin n) (Fin n) ℂ) * 1 * (UM : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      rw [Matrix.mul_one, unitary_mul_conjTranspose UM]
    have hdiag_eq : Matrix.diagonal (fun i ↦ 1 - Complex.I * (μ i : ℂ)) =
        (1 : Matrix (Fin n) (Fin n) ℂ) -
          Complex.I • Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hdiag_1]
  have hstep3 : ∫ X in hermPosDefSet n, F0 (Φ X) ∂TauCeti.hermitianLebesgue n =
      ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-((k : ℂ) - n)) *
        ∫ W in hermPosDefSet n,
          cexp (-∑ i : Fin n, (1 - Complex.I * (μ i : ℂ)) *
            (W : Matrix (Fin n) (Fin n) ℂ) i i) *
            ((W : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) ∂TauCeti.hermitianLebesgue n := by
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_hermPosDefSet n) hΦ_integrand,
      MeasureTheory.integral_const_mul]
    congr 1
    rw [← hmpUM_r.integral_comp']
    have hfun : (fun W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
          cexp (-((1 - Complex.I • (M : Matrix (Fin n) (Fin n) ℂ)) *
            ((eUM W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
              Matrix (Fin n) (Fin n) ℂ)).trace) *
            (((eUM W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
              Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n)) =
        fun W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
          cexp (-∑ i : Fin n, (1 - Complex.I * (μ i : ℂ)) *
            (W : Matrix (Fin n) (Fin n) ℂ) i i) *
            ((W : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) := by
      funext W
      change cexp (-((1 - Complex.I • (M : Matrix (Fin n) (Fin n) ℂ)) *
          ((Matrix.UnitaryGroup.hermitianConj UM W :
            selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ)).trace) *
          (((Matrix.UnitaryGroup.hermitianConj UM W :
            selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) = _
      rw [h1M_spec, trace_unitary_conj_diag_mul_hermConj UM (fun i ↦ 1 - Complex.I * (μ i : ℂ)) W,
        hermitianConj_det UM W]
    change ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) in hermPosDefSet n,
        cexp (-((1 - Complex.I • (M : Matrix (Fin n) (Fin n) ℂ)) *
          ((eUM W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ)).trace) *
          (((eUM W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) ∂TauCeti.hermitianLebesgue n = _
    rw [hfun]
  have hk_gt : (n : ℝ) - 1 < (k : ℂ).re := by
    simp only [Complex.natCast_re]
    have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hz_μ : ∀ i : Fin n, 0 < (1 - Complex.I * (μ i : ℂ)).re := by
    intro i; simp
  have hdiag_val := integral_hermPosDef_cexp_trace_diag hk_gt hz_μ
  have hdet_rel : ((P : Matrix (Fin n) (Fin n) ℂ) -
      Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det =
      (P : Matrix (Fin n) (Fin n) ℂ).det * ∏ i : Fin n, (1 - Complex.I * (μ i : ℂ)) := by
    have hD_det : D.det * D.det = ((P : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ := by
      rw [Matrix.det_diagonal, ← sq]
      exact hr_prod
    have hconj : D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((P : Matrix (Fin n) (Fin n) ℂ) - Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) *
        (UP : Matrix (Fin n) (Fin n) ℂ) * D =
        1 - Complex.I • (M : Matrix (Fin n) (Fin n) ℂ) := by
      have hP_conj : D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          (P : Matrix (Fin n) (Fin n) ℂ) * (UP : Matrix (Fin n) (Fin n) ℂ) * D = 1 := by
        rw [hP_fact]
        calc D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ *
              ((UP : Matrix (Fin n) (Fin n) ℂ) * (Dinv * Dinv) *
                (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
              (UP : Matrix (Fin n) (Fin n) ℂ) * D
            = D * ((UP : Matrix (Fin n) (Fin n) ℂ)ᴴ * (UP : Matrix (Fin n) (Fin n) ℂ)) *
                (Dinv * Dinv) *
                ((UP : Matrix (Fin n) (Fin n) ℂ)ᴴ * (UP : Matrix (Fin n) (Fin n) ℂ)) * D := by
              simp only [Matrix.mul_assoc]
          _ = (D * Dinv) * (Dinv * D) := by
              rw [unitary_conjTranspose_mul UP, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hDD, hDinvD, Matrix.mul_one]
      have hB_conj : D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          (B : Matrix (Fin n) (Fin n) ℂ) * (UP : Matrix (Fin n) (Fin n) ℂ) * D =
          (M : Matrix (Fin n) (Fin n) ℂ) :=
        hM_coe.symm
      calc D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            ((P : Matrix (Fin n) (Fin n) ℂ) - Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) *
            (UP : Matrix (Fin n) (Fin n) ℂ) * D
          = (D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ * (P : Matrix (Fin n) (Fin n) ℂ) *
              (UP : Matrix (Fin n) (Fin n) ℂ) * D) -
            Complex.I • (D * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ * (B : Matrix (Fin n) (Fin n) ℂ) *
              (UP : Matrix (Fin n) (Fin n) ℂ) * D) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = 1 - Complex.I • (M : Matrix (Fin n) (Fin n) ℂ) := by rw [hP_conj, hB_conj]
    have hdet_conj := congrArg Matrix.det hconj
    have h1M_det : (1 - Complex.I • (M : Matrix (Fin n) (Fin n) ℂ)).det =
        ∏ i : Fin n, (1 - Complex.I * (μ i : ℂ)) := by
      rw [h1M_spec]
      exact det_unitary_conj_diag UM (fun i ↦ 1 - Complex.I * (μ i : ℂ))
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, h1M_det] at hdet_conj
    have hUP_det : (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ.det *
        (UP : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
      rw [← Matrix.det_mul, unitary_conjTranspose_mul UP, Matrix.det_one]
    have hlhs : D.det * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ.det *
        ((P : Matrix (Fin n) (Fin n) ℂ) - Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det *
        (UP : Matrix (Fin n) (Fin n) ℂ).det * D.det =
        ((P : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ *
          ((P : Matrix (Fin n) (Fin n) ℂ) -
            Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det := by
      calc D.det * (UP : Matrix (Fin n) (Fin n) ℂ)ᴴ.det *
            ((P : Matrix (Fin n) (Fin n) ℂ) - Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det *
            (UP : Matrix (Fin n) (Fin n) ℂ).det * D.det
          = (D.det * D.det) *
              ((UP : Matrix (Fin n) (Fin n) ℂ)ᴴ.det * (UP : Matrix (Fin n) (Fin n) ℂ).det) *
              ((P : Matrix (Fin n) (Fin n) ℂ) -
                Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det := by ring
        _ = ((P : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ *
              ((P : Matrix (Fin n) (Fin n) ℂ) -
                Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det := by
            rw [hD_det, hUP_det, mul_one]
    rw [hlhs] at hdet_conj
    calc ((P : Matrix (Fin n) (Fin n) ℂ) - Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det
        = (P : Matrix (Fin n) (Fin n) ℂ).det *
            (((P : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ *
              ((P : Matrix (Fin n) (Fin n) ℂ) -
                Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det) := by
          rw [← mul_assoc, mul_inv_cancel₀ hdetP_ne, one_mul]
      _ = (P : Matrix (Fin n) (Fin n) ℂ).det * ∏ i : Fin n, (1 - Complex.I * (μ i : ℂ)) := by
          rw [hdet_conj]
  change ∫ Y in hermPosDefSet n, F0 Y ∂TauCeti.hermitianLebesgue n = _
  rw [hscale_eq, hstep3, hdiag_val]
  have hpowP : ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-(n : ℤ)) *
      ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-((k : ℂ) - n)) =
      (((P : Matrix (Fin n) (Fin n) ℂ).det) ^ k)⁻¹ := by
    rw [← Complex.cpow_intCast _ (-(n : ℤ)), ← Complex.cpow_add _ _ hdetP_ne]
    push_cast
    have hexp : (-(n : ℂ) + -((k : ℂ) - n)) = -((k : ℕ) : ℂ) := by ring
    rw [hexp, Complex.cpow_neg, Complex.cpow_natCast]
  have hpowμ : ∏ i : Fin n, (1 - Complex.I * (μ i : ℂ)) ^ (-(k : ℂ)) =
      ((∏ i : Fin n, (1 - Complex.I * (μ i : ℂ))) ^ k)⁻¹ := by
    have h1 : ∀ i : Fin n, (1 - Complex.I * (μ i : ℂ)) ^ (-(k : ℂ)) =
        ((1 - Complex.I * (μ i : ℂ)) ^ k)⁻¹ := fun i ↦ by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
    simp_rw [h1, Finset.prod_inv_distrib, Finset.prod_pow]
  rw [hdet_rel, mul_pow, mul_inv]
  calc ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-(n : ℤ)) *
        (((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-((k : ℂ) - n)) *
          (hermitianGamma n k * ∏ i : Fin n, (1 - Complex.I * (μ i : ℂ)) ^ (-(k : ℂ))))
      = hermitianGamma n k *
          (((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-(n : ℤ)) *
            ((P : Matrix (Fin n) (Fin n) ℂ).det) ^ (-((k : ℂ) - n))) *
          (∏ i : Fin n, (1 - Complex.I * (μ i : ℂ)) ^ (-(k : ℂ))) := by ring
    _ = hermitianGamma n k *
          (((P : Matrix (Fin n) (Fin n) ℂ).det ^ k)⁻¹ *
            ((∏ i : Fin n, (1 - Complex.I * (μ i : ℂ))) ^ k)⁻¹) := by
        rw [hpowP, hpowμ]; ring

end MatrixLaplace

end SiegelEisenstein
