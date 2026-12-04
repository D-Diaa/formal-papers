module

public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.HermitianConeGamma
public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.MatrixLaplaceTransform
public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.ShimuraConfluentHypergeometric
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Holomorphic Limit Fourier Formula for Shimura's Confluent Hypergeometric Integral

This module establishes the holomorphic limit ($s = 0$) Fourier evaluation and vanishing laws for
Shimura's confluent hypergeometric integral $\Xi(Y, \beta; k, 0)$ on $\mathrm{Herm}_n(\mathbb{C})$
under both `TauCeti.hermitianLebesgue n` and the Frobenius Euclidean `volume` measure.

## Main declarations

* `SiegelEisenstein.hermitianGammaFrob`: the Frobenius-normalized Siegel Gamma factor
  $\Gamma_n^{\mathrm{Frob}}(s) = 2^{n(n-1)/2} \Gamma_n(s)$.
* `SiegelEisenstein.shimuraXiReg`, `SiegelEisenstein.shimuraXiVolume`: Gaussian-regularized
  integrals and Frobenius-volume Shimura integrals.
* `SiegelEisenstein.tendsto_shimuraXiReg_of_posDef`,
  `SiegelEisenstein.tendsto_shimuraXiReg_of_hasNegEigenvalue`,
  `SiegelEisenstein.tendsto_shimuraXiReg_of_not_posDef`: evaluation and vanishing of the
  Gaussian-regularized limit $\varepsilon \to 0^+$ for all $k \ge n$ (resp. $k > n$).
* `SiegelEisenstein.shimuraXi_zero_eq_of_posDef`,
  `SiegelEisenstein.shimuraXiVolume_zero_eq_of_posDef`: exact holomorphic Fourier formula at $s = 0$
  for $k \ge 2n$ and $\beta \in \mathrm{Herm}_n^+(\mathbb{C})$.
* `SiegelEisenstein.shimuraXi_zero_eq_zero_of_hasNegEigenvalue`,
  `SiegelEisenstein.shimuraXi_zero_eq_zero_of_not_posDef`: vanishing on matrices with a negative
  eigenvalue or rank $< n$ for $k \ge 2n$.
* `SiegelEisenstein.shimuraXi_one_zero_eq`, `SiegelEisenstein.shimuraXi_two_four_identity_eq`,
  `SiegelEisenstein.shimuraXiVolume_two_four_identity_eq`: concrete $n = 1$ and $n = 2$ witnesses.

## Source correspondence

* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982),
  269–302; G. Shimura, *Euler Products and Eisenstein Series*, CBMS 93, AMS, 1997.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal FourierTransform RealInnerProductSpace

namespace SiegelEisenstein

/-! ### 1. Frobenius Gamma factor and volume normalization -/

section VolumeNormalization

/-- The Frobenius-normalized Siegel Gamma function on $\mathrm{Herm}_n(\mathbb{C})$,
$\Gamma_n^{\mathrm{Frob}}(s) = 2^{n(n-1)/2} \Gamma_n(s) =
(2\pi)^{n(n-1)/2} \prod_{j=0}^{n-1} \Gamma(s - j)$. -/
def hermitianGammaFrob (n : ℕ) (s : ℂ) : ℂ :=
  (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) * hermitianGamma n s

/-- Unfolding lemma for `hermitianGammaFrob`. -/
theorem hermitianGammaFrob_def (n : ℕ) (s : ℂ) :
    hermitianGammaFrob n s =
      (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) * hermitianGamma n s := by
  unfold hermitianGammaFrob
  rfl

/-- Explicit comparison `hermitianGammaFrob n s = 2^{n(n-1)/2} * hermitianGamma n s`. -/
theorem hermitianGammaFrob_eq_hermitianGamma (n : ℕ) (s : ℂ) :
    hermitianGammaFrob n s =
      (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) * hermitianGamma n s :=
  hermitianGammaFrob_def n s

@[simp]
theorem hermitianGammaFrob_one (s : ℂ) :
    hermitianGammaFrob 1 s = Complex.Gamma s := by
  simp [hermitianGammaFrob_def]

@[simp]
theorem hermitianGammaFrob_two (s : ℂ) :
    hermitianGammaFrob 2 s = 2 * Real.pi * Complex.Gamma s * Complex.Gamma (s - 1) := by
  have hpow : (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2) = 1 := by norm_num
  rw [hermitianGammaFrob_def]
  simp only [Nat.cast_ofNat]
  rw [show ((2 : ℝ) * ((2 : ℝ) - 1)) / 2 = 1 by norm_num, Real.rpow_one, hermitianGamma_two]
  push_cast
  ring

/-- Shimura's confluent hypergeometric integral integrated against the canonical Frobenius Euclidean
`volume` measure on $\mathrm{Herm}_n(\mathbb{C})$. -/
def shimuraXiVolume (n k : ℕ) (s : ℂ)
    (Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : ℂ :=
  ∫ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
    shimuraXiIntegrand n k s Y β X

/-- Unfolding lemma for `shimuraXiVolume`. -/
theorem shimuraXiVolume_def (n k : ℕ) (s : ℂ)
    (Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    shimuraXiVolume n k s Y β =
      ∫ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
        shimuraXiIntegrand n k s Y β X := by
  unfold shimuraXiVolume
  rfl

/-- Conversion between `shimuraXiVolume` (Frobenius `volume`) and `shimuraXi`
(`TauCeti.hermitianLebesgue n`). -/
theorem shimuraXiVolume_eq_smul_shimuraXi (n k : ℕ) (s : ℂ)
    (Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    shimuraXiVolume n k s Y β =
      (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) * shimuraXi n k s Y β := by
  rw [shimuraXiVolume_def, shimuraXi_def,
    TauCeti.volume_hermitianMatrix_eq_smul_hermitianLebesgue n,
    integral_smul_measure]
  have hnn : 0 ≤ (2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) := Real.rpow_nonneg zero_le_two _
  rw [ENNReal.toReal_ofReal hnn, Complex.real_smul]

end VolumeNormalization

/-! ### 2. Gaussian regularization and global Fourier inversion ($k \ge n$) -/

section GaussianRegularization

private lemma unitary_conjTranspose_mul'' {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose'' {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma hermitianConj_mem_hermPosDefSet_iff' {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix.UnitaryGroup.hermitianConj U W ∈ hermPosDefSet n ↔ W ∈ hermPosDefSet n := by
  simp only [mem_hermPosDefSet_iff, Matrix.UnitaryGroup.coe_hermitianConj_apply]
  have hU_inj : Function.Injective (fun v : Fin n → ℂ ↦ v ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)) :=
    fun v₁ v₂ h ↦ by
      simpa [Matrix.vecMul_vecMul, unitary_mul_conjTranspose'' U] using
        congrArg (· ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) h
  have hU_conj_inj :
      Function.Injective (fun v : Fin n → ℂ ↦ v ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) :=
    fun v₁ v₂ h ↦ by
      simpa [Matrix.vecMul_vecMul, unitary_conjTranspose_mul'' U] using
        congrArg (· ᵥ* (U : Matrix (Fin n) (Fin n) ℂ)) h
  constructor
  · intro hW
    have hW' := hW.mul_mul_conjTranspose_same hU_conj_inj
    have heq : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((U : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) * ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ) =
        (W : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.conjTranspose_conjTranspose]
      calc ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            ((U : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) *
              (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) * (U : Matrix (Fin n) (Fin n) ℂ))
          = (((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) *
              (W : Matrix (Fin n) (Fin n) ℂ)) *
              ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = (W : Matrix (Fin n) (Fin n) ℂ) := by
            rw [unitary_conjTranspose_mul'' U, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at hW'
  · intro hW
    simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      hW.mul_mul_conjTranspose_same hU_inj

private lemma hermitianConj_det' {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ((Matrix.UnitaryGroup.hermitianConj U W :
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
      Matrix (Fin n) (Fin n) ℂ).det = (W : Matrix (Fin n) (Fin n) ℂ).det := by
  rw [Matrix.UnitaryGroup.coe_hermitianConj_apply, Matrix.det_mul, Matrix.det_mul]
  have hUU : (U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_conjTranspose'' U, Matrix.det_one]
  calc (U : Matrix (Fin n) (Fin n) ℂ).det * (W : Matrix (Fin n) (Fin n) ℂ).det *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
      = ((U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
          (W : Matrix (Fin n) (Fin n) ℂ).det := by ring
    _ = (W : Matrix (Fin n) (Fin n) ℂ).det := by rw [hUU, one_mul]

private lemma trace_unitary_conj_diag_mul_hermConj' {n : ℕ}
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
      = ((U : Matrix (Fin n) (Fin n) ℂ) *
          (Matrix.diagonal d * (W : Matrix (Fin n) (Fin n) ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).trace := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ (U : Matrix (Fin n) (Fin n) ℂ),
          unitary_conjTranspose_mul'' U, Matrix.one_mul]
    _ = ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) *
          (Matrix.diagonal d * (W : Matrix (Fin n) (Fin n) ℂ))).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal d * (W : Matrix (Fin n) (Fin n) ℂ)).trace := by
        rw [unitary_conjTranspose_mul'' U, Matrix.one_mul]
    _ = ∑ i : Fin n, d i * (W : Matrix (Fin n) (Fin n) ℂ) i i := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma det_add_I_posDef_lower_bound {n : ℕ}
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ‖(Y : Matrix (Fin n) (Fin n) ℂ).det‖ ≤
      ‖((X : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ := by
  have hYpos : (Y : Matrix (Fin n) (Fin n) ℂ).PosDef := mem_hermPosDefSet_iff.mp hY
  let U := hYpos.1.eigenvectorUnitary
  let eig := hYpos.1.eigenvalues
  have heig : ∀ i, 0 < eig i := hYpos.eigenvalues_pos
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (eig i) : ℂ)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (eig i))⁻¹ : ℂ)
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (heig i)).ne']
    · simp [hij]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (heig i)).ne']
    · simp [hij]
  have hY_fact : (Y : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * (Dinv * Dinv) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hsp := hYpos.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
    have hD2 : Dinv * Dinv = Matrix.diagonal (RCLike.ofReal ∘ eig) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Function.comp_apply, Matrix.diagonal_apply_eq]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (heig i).le]; rfl
      · simp [hij]
    rw [hD2]; exact hsp
  have hUU : (U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_conjTranspose'' U, Matrix.det_one]
  have hY_det : (Y : Matrix (Fin n) (Fin n) ℂ).det = Dinv.det * Dinv.det := by
    rw [hY_fact, Matrix.det_mul, Matrix.det_mul]
    calc (U : Matrix (Fin n) (Fin n) ℂ).det * (Dinv * Dinv).det *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
        = ((U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
            (Dinv * Dinv).det := by ring
      _ = Dinv.det * Dinv.det := by rw [hUU, one_mul, Matrix.det_mul]
  let r : Fin n → ℝ := fun i ↦ (Real.sqrt (eig i))⁻¹
  let W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    hermDiagCongr r ((Matrix.UnitaryGroup.hermitianConj U).symm X)
  have hW_coe : (W : Matrix (Fin n) (Fin n) ℂ) =
      D * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (X : Matrix (Fin n) (Fin n) ℂ) *
        (U : Matrix (Fin n) (Fin n) ℂ) * D := by
    have hdiag : ((W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) =
        D * ((Matrix.UnitaryGroup.hermitianConj U).symm X : Matrix (Fin n) (Fin n) ℂ) * D := by
      ext i j
      simp [W, hermDiagCongr_apply, D, r, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
    rw [hdiag, Matrix.UnitaryGroup.coe_hermitianConj_symm_apply]
    simp only [Matrix.mul_assoc]
  have hX_fact : (X : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * (Dinv * (W : Matrix (Fin n) (Fin n) ℂ) * Dinv) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hW_coe]
    symm
    calc (U : Matrix (Fin n) (Fin n) ℂ) * (Dinv * (D * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            (X : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) * D) * Dinv) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ
        = ((U : Matrix (Fin n) (Fin n) ℂ) * (Dinv * D) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
            (X : Matrix (Fin n) (Fin n) ℂ) *
            ((U : Matrix (Fin n) (Fin n) ℂ) * (D * Dinv) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (X : Matrix (Fin n) (Fin n) ℂ) := by
          rw [hDinvD, hDD, Matrix.mul_one, unitary_mul_conjTranspose'' U,
            Matrix.one_mul, Matrix.mul_one]
  have hdet_eq : ((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det =
      (Y : Matrix (Fin n) (Fin n) ℂ).det *
        ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det := by
    have hXY_fact : ((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)) =
        (U : Matrix (Fin n) (Fin n) ℂ) *
          (Dinv * ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1) * Dinv) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      rw [hX_fact, hY_fact]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hXY_fact, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    calc (U : Matrix (Fin n) (Fin n) ℂ).det *
          (Dinv.det * ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det * Dinv.det) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
        = ((U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
            (Dinv.det * Dinv.det) *
            ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det := by ring
      _ = (Y : Matrix (Fin n) (Fin n) ℂ).det *
            ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det := by
          rw [hUU, one_mul, ← hY_det]
  have hW_ge_one : 1 ≤ ‖((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det‖ := by
    have hW := isHermitian_coe W
    let UW := hW.eigenvectorUnitary
    let eigW := hW.eigenvalues
    have hspW : (W : Matrix (Fin n) (Fin n) ℂ) = (UW : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i ↦ (eigW i : ℂ)) * (UW : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      have hs := hW.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
      exact hs
    have hmat : ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1) =
        (UW : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun i ↦ (eigW i : ℂ) + Complex.I) *
          (UW : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) =
          (UW : Matrix (Fin n) (Fin n) ℂ) * 1 * (UW : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [Matrix.mul_one, unitary_mul_conjTranspose'' UW]
      have hdiag : Matrix.diagonal (fun i ↦ (eigW i : ℂ) + Complex.I) =
          Matrix.diagonal (fun i ↦ (eigW i : ℂ)) + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← h1, ← hspW]
    have hdetW : ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det =
        ∏ i : Fin n, ((eigW i : ℂ) + Complex.I) := by
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hUUW : (UW : Matrix (Fin n) (Fin n) ℂ).det *
          (UW : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
        rw [← Matrix.det_mul, unitary_mul_conjTranspose'' UW, Matrix.det_one]
      calc (UW : Matrix (Fin n) (Fin n) ℂ).det * (∏ i, ((eigW i : ℂ) + Complex.I)) *
            (UW : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
          = ((UW : Matrix (Fin n) (Fin n) ℂ).det * (UW : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
              ∏ i, ((eigW i : ℂ) + Complex.I) := by ring
        _ = ∏ i, ((eigW i : ℂ) + Complex.I) := by rw [hUUW, one_mul]
    rw [hdetW, norm_prod]
    have hprod_ge : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, ‖(eigW i : ℂ) + Complex.I‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : 1 ≤ ‖(eigW a : ℂ) + Complex.I‖ := by
          have him : ((eigW a : ℂ) + Complex.I).im = 1 := by simp
          calc (1 : ℝ) = |((eigW a : ℂ) + Complex.I).im| := by rw [him, abs_one]
            _ ≤ ‖(eigW a : ℂ) + Complex.I‖ := Complex.abs_im_le_norm _
        nlinarith
    exact hprod_ge Finset.univ
  rw [hdet_eq, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) hW_ge_one

/-- Gaussian-regularized Shimura confluent hypergeometric integral at $s = 0$:
$$
\Xi_{\mathrm{reg}}(Y, \beta; k, \varepsilon)
= \int_{\mathrm{Herm}_n(\mathbb{C})}
  e^{-\varepsilon \|X\|_F^2} \det(X + i Y)^{-k} e^{-2\pi i \mathrm{Tr}(\beta X)}\,dX,
$$
where $\|X\|_F^2 = \mathrm{Tr}(X^2)$ and $dX$ is `TauCeti.hermitianLebesgue n`. -/
def shimuraXiReg (n k : ℕ) (ε : ℝ)
    (Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : ℂ :=
  ∫ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
    cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2)) * shimuraXiIntegrand n k 0 Y β X
    ∂TauCeti.hermitianLebesgue n

/-- Unfolding lemma for `shimuraXiReg`. -/
theorem shimuraXiReg_def (n k : ℕ) (ε : ℝ)
    (Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    shimuraXiReg n k ε Y β =
      ∫ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
        cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2)) * shimuraXiIntegrand n k 0 Y β X
        ∂TauCeti.hermitianLebesgue n := by
  unfold shimuraXiReg
  rfl

@[simp]
theorem shimuraXiReg_zero_n (k : ℕ) (ε : ℝ)
    (Y β : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℂ)) :
    shimuraXiReg 0 k ε Y β = 1 := by
  rw [shimuraXiReg_def, TauCeti.hermitianLebesgue_zero, integral_dirac]
  simp [shimuraXiIntegrand_zero]

/-- Absolute integrability of the Gaussian-regularized integrand for every $k \in \mathbb{N}$
and $\varepsilon > 0$. -/
theorem integrable_shimuraXiRegIntegrand {n k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n)
    (β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    Integrable (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2)) * shimuraXiIntegrand n k 0 Y β X)
      (TauCeti.hermitianLebesgue n) := by
  have hcont_mat : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      (X : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j
  have hcont_fn : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2)) * shimuraXiIntegrand n k 0 Y β X) := by
    have hg : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2))
    have hdet : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (((X : Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹) :=
      ((hcont_mat.add continuous_const).matrix_det.pow k).inv₀ fun X ↦
        pow_ne_zero k (det_add_I_posDef_ne_zero hY X)
    have hexp : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        cexp (-2 * Real.pi * Complex.I *
          ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul hcont_mat).matrix_trace)
    have hrewrite : (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2)) * shimuraXiIntegrand n k 0 Y β X) =
        fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
          cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2)) *
          ((((X : Matrix (Fin n) (Fin n) ℂ) +
            Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ *
          cexp (-2 * Real.pi * Complex.I *
            ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace)) := by
      funext X; rw [shimuraXiIntegrand_zero]
    rw [hrewrite]
    exact hg.mul (hdet.mul hexp)
  have hYdet_pos : 0 < ‖(Y : Matrix (Fin n) (Fin n) ℂ).det‖ := by
    have hp := herm_posDef_det_re_pos hY
    exact norm_pos_iff.mpr fun h0 ↦ by rw [h0] at hp; simp at hp
  let C : ℝ := ‖(Y : Matrix (Fin n) (Fin n) ℂ).det‖ ^ (-(k : ℝ))
  have hC_nn : 0 ≤ C := Real.rpow_nonneg hYdet_pos.le _
  have hεc : (0 : ℝ) < (ε : ℂ).re := by simpa using hε
  have hgauss_vol : Integrable (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      C • cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2))) volume := by
    have hbase := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hεc (0 : ℂ)
      (0 : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    have hbase' : Integrable (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2))) volume := by
      simpa using hbase
    exact hbase'.smul C
  have hgauss_herm : Integrable (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      C • cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2))) (TauCeti.hermitianLebesgue n) := by
    rw [TauCeti.hermitianLebesgue_eq_smul_volume n]
    exact hgauss_vol.smul_measure ENNReal.ofReal_ne_top
  refine hgauss_herm.mono hcont_fn.aestronglyMeasurable (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [norm_mul, norm_shimuraXiIntegrand 0 hY β X]
  simp only [Complex.zero_re, mul_zero, add_zero]
  have hrpow_le : ‖((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-(k : ℝ)) ≤ C :=
    Real.rpow_le_rpow_of_nonpos hYdet_pos (det_add_I_posDef_lower_bound hY X)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hnorm_smul : ‖C • cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2))‖ =
      C * ‖cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2))‖ := by
    rw [Complex.real_smul, norm_mul, Complex.norm_of_nonneg hC_nn]
  rw [hnorm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)

private noncomputable def laplaceTransformKernel (n k : ℕ)
    (Y T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : ℂ :=
  @ite _ (T ∈ hermPosDefSet n) (Classical.propDecidable _)
    ((((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
      (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k *
      cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
        (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
      ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n))
    0

private lemma integrable_laplaceTransformKernel {n k : ℕ} (hk : n ≤ k)
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n) :
    Integrable (laplaceTransformKernel n k Y) (volume :
      Measure (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))) := by
  let constK : ℂ := (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
    (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k
  have hYpos : (Y : Matrix (Fin n) (Fin n) ℂ).PosDef := mem_hermPosDefSet_iff.mp hY
  let U := hYpos.1.eigenvectorUnitary
  let eig := hYpos.1.eigenvalues
  have heig : ∀ i, 0 < eig i := hYpos.eigenvalues_pos
  have hspec : (Y : Matrix (Fin n) (Fin n) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ (eig i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hsp := hYpos.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
    exact hsp
  let z : Fin n → ℂ := fun i ↦ (2 * Real.pi * eig i : ℂ)
  have hz : ∀ i, 0 < (z i).re := fun i ↦ by
    simp [z, mul_pos Real.two_pi_pos (heig i)]
  have hs : (n : ℝ) - 1 < (k : ℂ).re := by
    have hkn : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    simp only [Complex.natCast_re]; linarith
  have hdiag_int := integrableOn_hermPosDef_cexp_trace_diag hs hz
  let eU :=
    (Matrix.UnitaryGroup.hermitianConj U).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eU (TauCeti.hermitianLebesgue n) (TauCeti.hermitianLebesgue n) :=
    Matrix.UnitaryGroup.measurePreserving_hermitianConj_hermitianLebesgue U
  have hpre : eU ⁻¹' hermPosDefSet n = hermPosDefSet n := by
    ext W; exact hermitianConj_mem_hermPosDefSet_iff' U W
  have hmp_restr : MeasurePreserving eU
      ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n))
      ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n)) := by
    have h := hmp.restrict_preimage (measurableSet_hermPosDefSet n)
    rwa [hpre] at h
  let F_raw : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) → ℂ := fun T ↦
    cexp (-((2 * Real.pi : ℂ) • (Y : Matrix (Fin n) (Fin n) ℂ) *
      (T : Matrix (Fin n) (Fin n) ℂ)).trace) * ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n)
  have hcomp_int : Integrable (F_raw ∘ eU)
      ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n)) := by
    have heq : (F_raw ∘ eU) = fun W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        cexp (-∑ i : Fin n, z i * (W : Matrix (Fin n) (Fin n) ℂ) i i) *
          ((W : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) := by
      funext W
      dsimp only [Function.comp_apply, F_raw]
      have htr : ((2 * Real.pi : ℂ) • (Y : Matrix (Fin n) (Fin n) ℂ) *
          ((eU W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ)).trace =
          ∑ i : Fin n, z i * (W : Matrix (Fin n) (Fin n) ℂ) i i := by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hspec]
        have h1 := trace_unitary_conj_diag_mul_hermConj' U (fun i ↦ (eig i : ℂ)) W
        change (2 * Real.pi : ℂ) *
            (((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (eig i : ℂ)) *
              (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
              ((Matrix.UnitaryGroup.hermitianConj U W :
                selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
                Matrix (Fin n) (Fin n) ℂ)).trace = _
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [z]; ring
      rw [htr]; congr 2; exact hermitianConj_det' U W
    rw [heq]; exact hdiag_int
  have hY_int : IntegrableOn (fun T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
        (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
        ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n))
      (hermPosDefSet n) (TauCeti.hermitianLebesgue n) := by
    have hF_raw_int : Integrable F_raw ((TauCeti.hermitianLebesgue n).restrict (hermPosDefSet n)) :=
      (hmp_restr.integrable_comp_emb eU.measurableEmbedding).mp hcomp_int
    refine IntegrableOn.congr_fun hF_raw_int (fun T _ ↦ ?_) (measurableSet_hermPosDefSet n)
    dsimp only [F_raw]
    have hkn : (k : ℂ) - n = ((k - n : ℕ) : ℂ) := by rw [Nat.cast_sub hk]
    have hpow : ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) =
        ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) := by rw [hkn, Complex.cpow_natCast]
    have htr : -((2 * Real.pi : ℂ) • (Y : Matrix (Fin n) (Fin n) ℂ) *
        (T : Matrix (Fin n) (Fin n) ℂ)).trace =
        -2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
          (T : Matrix (Fin n) (Fin n) ℂ)).trace := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
    rw [hpow, htr]
  have hscaled : IntegrableOn (fun T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      constK * (cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
        (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
        ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n)))
      (hermPosDefSet n) (TauCeti.hermitianLebesgue n) := hY_int.const_mul constK
  have hvol : IntegrableOn (fun T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      constK * (cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
        (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
        ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n)))
      (hermPosDefSet n) volume := by
    rw [IntegrableOn, TauCeti.volume_hermitianMatrix_eq_smul_hermitianLebesgue n,
      Measure.restrict_smul]
    exact hscaled.smul_measure ENNReal.ofReal_ne_top
  rw [show laplaceTransformKernel n k Y =
      (hermPosDefSet n).indicator (fun T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        constK * (cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
          (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
          ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n))) from by
      classical
      exact funext fun T ↦ by
        by_cases hT : T ∈ hermPosDefSet n <;>
          simp [laplaceTransformKernel, constK, Set.indicator, hT, mul_assoc]]
  exact (integrable_indicator_iff (measurableSet_hermPosDefSet n)).mpr hvol

private lemma fourier_laplaceTransformKernel_neg {n k : ℕ} (hk : n ≤ k)
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    𝓕 (fun T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        laplaceTransformKernel n k Y (-T)) X =
      (((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ := by
  rw [Real.fourier_eq']
  have hmp_neg := Measure.measurePreserving_neg
    (volume : Measure (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)))
  have hstep1 : (∫ T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      cexp (↑(-2 * Real.pi * ⟪T, X⟫) * Complex.I) • laplaceTransformKernel n k Y (-T)) =
      ∫ T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
        cexp (↑(2 * Real.pi * ⟪T, X⟫) * Complex.I) * laplaceTransformKernel n k Y T := by
    rw [← hmp_neg.integral_comp (Homeomorph.neg _).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun T ↦ ?_)
    dsimp only [Function.comp_apply]
    simp only [neg_neg, inner_neg_left, smul_eq_mul]
    congr 2; push_cast; ring
  rw [hstep1]
  have hvol_smul : (∫ T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      cexp (↑(2 * Real.pi * ⟪T, X⟫) * Complex.I) * laplaceTransformKernel n k Y T) =
      (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) *
        ∫ T in hermPosDefSet n,
          cexp (↑(2 * Real.pi * ⟪T, X⟫) * Complex.I) *
            ((((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
              (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k *
              cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
                (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
              ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n))
          ∂TauCeti.hermitianLebesgue n := by
    rw [TauCeti.volume_hermitianMatrix_eq_smul_hermitianLebesgue n, integral_smul_measure]
    have hnn : 0 ≤ (2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) := Real.rpow_nonneg zero_le_two _
    rw [ENNReal.toReal_ofReal hnn, Complex.real_smul]
    congr 1
    classical
    have hind : (fun T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        cexp (↑(2 * Real.pi * ⟪T, X⟫) * Complex.I) * laplaceTransformKernel n k Y T) =
        (hermPosDefSet n).indicator (fun T ↦
          cexp (↑(2 * Real.pi * ⟪T, X⟫) * Complex.I) *
            ((((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
              (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k *
              cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
                (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
              ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n))) := by
      funext T
      by_cases hT : T ∈ hermPosDefSet n <;> simp [laplaceTransformKernel, hT]
    rw [hind, integral_indicator (measurableSet_hermPosDefSet n)]
  rw [hvol_smul]
  let P : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := (2 * Real.pi) • Y
  let B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := (2 * Real.pi) • X
  have hP : P ∈ hermPosDefSet n := by
    rw [mem_hermPosDefSet_iff]
    change ((2 * Real.pi : ℝ) • (Y : Matrix (Fin n) (Fin n) ℂ)).PosDef
    exact (mem_hermPosDefSet_iff.mp hY).smul Real.two_pi_pos
  have hlap := integral_hermPosDef_cexp_trace_sub_I_mul hk P hP B
  have hmatch : (∫ T in hermPosDefSet n,
      cexp (↑(2 * Real.pi * ⟪T, X⟫) * Complex.I) *
        ((((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
          (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k *
          cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
            (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
          ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n)) ∂TauCeti.hermitianLebesgue n) =
      ((((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
        (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k) *
        ∫ T in hermPosDefSet n,
          cexp (-(((P : Matrix (Fin n) (Fin n) ℂ) -
            Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) *
            (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
            ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) ∂TauCeti.hermitianLebesgue n := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_hermPosDefSet n) fun T _ ↦ ?_
    have hkn : (k : ℂ) - n = ((k - n : ℕ) : ℂ) := by rw [Nat.cast_sub hk]
    have hpow : ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ ((k : ℂ) - n) =
        ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) := by rw [hkn, Complex.cpow_natCast]
    have hinner : (⟪T, X⟫ : ℂ) = ((X : Matrix (Fin n) (Fin n) ℂ) *
        (T : Matrix (Fin n) (Fin n) ℂ)).trace := by
      rw [selfAdjoint.inner_eq_re_trace_mul]
      exact Complex.ext rfl (herm_trace_mul_im X T).symm
    have hexp : cexp (-(((P : Matrix (Fin n) (Fin n) ℂ) -
        Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) *
        (T : Matrix (Fin n) (Fin n) ℂ)).trace) =
        cexp (↑(2 * Real.pi * ⟪T, X⟫) * Complex.I) *
          cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
            (T : Matrix (Fin n) (Fin n) ℂ)).trace) := by
      rw [← Complex.exp_add]
      congr 1
      have hP_coe : (P : Matrix (Fin n) (Fin n) ℂ) =
          (2 * Real.pi : ℂ) • (Y : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; simp [P, Complex.real_smul]
      have hB_coe : (B : Matrix (Fin n) (Fin n) ℂ) =
          (2 * Real.pi : ℂ) • (X : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; simp [B, Complex.real_smul]
      have htr_sub : (((P : Matrix (Fin n) (Fin n) ℂ) -
          Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) *
          (T : Matrix (Fin n) (Fin n) ℂ)).trace =
          (2 * Real.pi : ℂ) * ((Y : Matrix (Fin n) (Fin n) ℂ) *
            (T : Matrix (Fin n) (Fin n) ℂ)).trace -
          Complex.I * ((2 * Real.pi : ℂ) * (⟪T, X⟫ : ℂ)) := by
        rw [hP_coe, hB_coe, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hinner]
      rw [htr_sub]; push_cast; ring
    rw [hpow, hexp]; ring
  rw [hmatch, hlap]
  have hPB : ((P : Matrix (Fin n) (Fin n) ℂ) - Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)) =
      (-2 * Real.pi * Complex.I) • ((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)) := by
    have hP_coe : (P : Matrix (Fin n) (Fin n) ℂ) =
        (2 * Real.pi : ℂ) • (Y : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; simp [P, Complex.real_smul]
    have hB_coe : (B : Matrix (Fin n) (Fin n) ℂ) =
        (2 * Real.pi : ℂ) • (X : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; simp [B, Complex.real_smul]
    rw [hP_coe, hB_coe]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_add]
    linear_combination 2 * Real.pi * (Y : Matrix (Fin n) (Fin n) ℂ) i j * Complex.I_sq
  have hdetPB : (((P : Matrix (Fin n) (Fin n) ℂ) -
      Complex.I • (B : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ =
      ((-2 * Real.pi * Complex.I) ^ (n * k))⁻¹ *
        (((X : Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ := by
    rw [hPB, Matrix.det_smul, Fintype.card_fin, mul_pow, mul_inv, pow_mul]
  rw [hdetPB]
  have hgamma_ne : hermitianGamma n k ≠ 0 := by
    refine hermitianGamma_ne_zero n ?_
    have hkn : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    simp only [Complex.natCast_re]; linarith
  have h2_ne : ((-2 * (Real.pi : ℂ) * Complex.I) ^ (n * k)) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have h2pow : (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) *
      (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two]; simp
  calc (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) *
        (((((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
          (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k) *
          (hermitianGamma n k * (((-2 * Real.pi * Complex.I) ^ (n * k))⁻¹ *
            (((X : Matrix (Fin n) (Fin n) ℂ) +
              Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹)))
      = ((((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) *
          (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ)) *
          (((-2 * Real.pi * Complex.I) ^ (n * k) * ((-2 * Real.pi * Complex.I) ^ (n * k))⁻¹) *
            (hermitianGamma n k / hermitianGamma n k)) *
          (((X : Matrix (Fin n) (Fin n) ℂ) +
            Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ := by ring
    _ = (((X : Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ := by
        rw [h2pow, one_mul, mul_inv_cancel₀ h2_ne, div_self hgamma_ne, mul_one, one_mul]

private lemma shimuraXiReg_eq_gaussian_convolution {n k : ℕ} (hk : n ≤ k)
    {c : ℝ} (hc : 0 < c)
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n)
    (β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    shimuraXiReg n k c⁻¹ Y β =
      (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
        ∫ T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
          (((Real.pi : ℂ) * (c : ℂ)) ^
            (Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) / 2 : ℂ) *
            cexp (-((Real.pi : ℂ) ^ 2) * (c : ℂ) * ((‖β - T‖ : ℂ) ^ 2))) •
            laplaceTransformKernel n k Y T := by
  let V := selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)
  rw [shimuraXiReg_def, TauCeti.hermitianLebesgue_eq_smul_volume n, integral_smul_measure]
  have hnn : 0 ≤ (2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) := Real.rpow_nonneg zero_le_two _
  rw [ENNReal.toReal_ofReal hnn, Complex.real_smul]
  congr 1
  let hFn : V → ℂ := fun T ↦ laplaceTransformKernel n k Y (-T)
  have hh_int : Integrable hFn volume := (integrable_laplaceTransformKernel hk hY).comp_neg
  let g : V → ℂ := fun v ↦
    cexp (-(((c⁻¹ : ℝ) : ℂ)) * (‖v‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪-β, v⟫ : ℂ))
  have hc_inv : 0 < ((c⁻¹ : ℝ) : ℂ).re := by simp [hc]
  have hg_int : Integrable g volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hc_inv (2 * Real.pi * Complex.I) (-β)
  have hprod_int : Integrable (fun p : V × V ↦
      g p.1 * (cexp (↑(-2 * Real.pi * ⟪p.2, p.1⟫) * Complex.I) * hFn p.2)) volume := by
    have hF1 : Integrable (fun X : V ↦ ‖g X‖) volume := hg_int.norm
    have hF2 : Integrable (fun T : V ↦ ‖hFn T‖) volume := hh_int.norm
    have hmeas : AEStronglyMeasurable (fun p : V × V ↦
        g p.1 * (cexp (↑(-2 * Real.pi * ⟪p.2, p.1⟫) * Complex.I) * hFn p.2)) volume := by
      refine (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul ?_
      have hcont : Continuous (fun p : V × V ↦
          cexp (↑(-2 * Real.pi * ⟪p.2, p.1⟫) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_snd.inner continuous_fst))).mul continuous_const)
      exact hcont.aestronglyMeasurable.mul
        (hh_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    refine (hF1.mul_prod hF2).mono hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul]
    have hexp1 : ‖cexp (↑(-2 * Real.pi * ⟪p.2, p.1⟫) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hexp1, one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hswap : ∫ X : V, g X * 𝓕 hFn X = ∫ T : V, 𝓕 g T * hFn T := by
    have hlhs : ∫ X : V, g X * 𝓕 hFn X =
        ∫ X : V, ∫ T : V, g X * (cexp (↑(-2 * Real.pi * ⟪T, X⟫) * Complex.I) * hFn T) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      dsimp only
      rw [Real.fourier_eq']
      simp only [smul_eq_mul]
      rw [← integral_const_mul]
    have hrhs : ∫ T : V, 𝓕 g T * hFn T =
        ∫ T : V, ∫ X : V, g X * (cexp (↑(-2 * Real.pi * ⟪T, X⟫) * Complex.I) * hFn T) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun T ↦ ?_)
      dsimp only
      rw [Real.fourier_eq']
      simp only [smul_eq_mul]
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      dsimp only
      rw [real_inner_comm]; ring
    rw [hlhs, hrhs]
    exact MeasureTheory.integral_integral_swap hprod_int
  have h_match_lhs : (∫ X : V, cexp (-((c⁻¹ : ℝ) : ℂ) * ((‖X‖ : ℂ) ^ 2)) *
      shimuraXiIntegrand n k 0 Y β X) = ∫ X : V, g X * 𝓕 hFn X := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only
    rw [shimuraXiIntegrand_zero]
    have hinner : ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace =
        (⟪X, β⟫ : ℂ) := by
      rw [selfAdjoint.inner_eq_re_trace_mul]
      exact Complex.ext rfl (by simp [herm_trace_mul_im])
    have hg_eq : cexp (-((c⁻¹ : ℝ) : ℂ) * ((‖X‖ : ℂ) ^ 2)) *
        cexp (-2 * Real.pi * Complex.I *
          ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace) = g X := by
      rw [← Complex.exp_add]
      congr 1
      rw [hinner, real_inner_comm, inner_neg_left]
      push_cast; ring
    calc cexp (-((c⁻¹ : ℝ) : ℂ) * ((‖X‖ : ℂ) ^ 2)) *
          ((((X : Matrix (Fin n) (Fin n) ℂ) +
            Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ *
          cexp (-2 * Real.pi * Complex.I *
            ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace))
        = (cexp (-((c⁻¹ : ℝ) : ℂ) * ((‖X‖ : ℂ) ^ 2)) *
            cexp (-2 * Real.pi * Complex.I *
              ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace)) *
            (((X : Matrix (Fin n) (Fin n) ℂ) +
              Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ := by ring
      _ = g X * 𝓕 hFn X := by rw [hg_eq, fourier_laplaceTransformKernel_neg hk hY X]
  rw [h_match_lhs, hswap]
  have hfour_g : ∀ T : V, 𝓕 g T =
      ((Real.pi : ℂ) * (c : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) *
        cexp (-((Real.pi : ℂ) ^ 2) * (c : ℂ) * ((‖-β - T‖ : ℂ) ^ 2)) := by
    intro T
    have hfg := fourier_gaussian_innerProductSpace' hc_inv (-β) T
    rw [hfg]
    congr 2
    · simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]; ring
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure V)
  rw [← hmp_neg.integral_comp (Homeomorph.neg _).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun T ↦ ?_)
  dsimp only [Function.comp_apply]
  simp only [hFn, neg_neg, hfour_g (-T), smul_eq_mul]
  have hnorm_eq : ‖-β - -T‖ = ‖β - T‖ := by
    have hsub : -β - -T = -(β - T) := by abel
    rw [hsub, norm_neg]
  rw [hnorm_eq]

/-- Convergence of `shimuraXiReg` for $\beta \in \mathrm{Herm}_n^+(\mathbb{C})$ and
every $k \ge n$. -/
theorem tendsto_shimuraXiReg_of_posDef {n k : ℕ} (hk : n ≤ k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : β ∈ hermPosDefSet n) :
    Tendsto (fun ε : ℝ ↦ shimuraXiReg n k ε Y β) (𝓝[>] 0)
      (𝓝 (((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Real.pi * Complex.I) ^ (n * k) /
        hermitianGamma n k * ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
        cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
          (Y : Matrix (Fin n) (Fin n) ℂ)).trace))) := by
  have hcont_mat : Continuous (fun T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      (T : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j
  have hcont_body : Continuous (fun T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
        (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k *
        cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
          (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
        ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n)) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul hcont_mat).matrix_trace))).mul
      (hcont_mat.matrix_det.pow (k - n))
  have hcontAt : ContinuousAt (laplaceTransformKernel n k Y) β := by
    refine ContinuousAt.congr hcont_body.continuousAt ?_
    filter_upwards [(isOpen_hermPosDefSet n).mem_nhds hβ] with T hT
    simp [laplaceTransformKernel, hT]
  have hgauss :=
    Real.tendsto_integral_gaussian_smul' (integrable_laplaceTransformKernel hk hY) hcontAt
  have hscale :=
    (tendsto_const_nhds (x := (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ))).mul hgauss
  have hlim_eq : (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
      laplaceTransformKernel n k Y β =
      ((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Real.pi * Complex.I) ^ (n * k) /
        hermitianGamma n k * ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
        cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
          (Y : Matrix (Fin n) (Fin n) ℂ)).trace) := by
    simp only [laplaceTransformKernel, hβ, ↓reduceIte]
    rw [Matrix.trace_mul_comm (Y : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin n) (Fin n) ℂ)]
    have h2 : (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
        (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) =
        ((2 : ℂ) ^ (n * (n - 1)))⁻¹ := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two]
      have hexp : -(((n : ℝ) * ((n : ℝ) - 1)) / 2) + -(((n : ℝ) * ((n : ℝ) - 1)) / 2) =
          -((n * (n - 1) : ℕ) : ℝ) := by
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.add_one_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      rw [hexp, Real.rpow_neg zero_le_two, Real.rpow_natCast]; push_cast; rfl
    calc (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
            (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k *
            cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
              (Y : Matrix (Fin n) (Fin n) ℂ)).trace) *
            ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n))
        = ((((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
            (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ)) *
            (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k *
            ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
            cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
              (Y : Matrix (Fin n) (Fin n) ℂ)).trace) := by ring
      _ = _ := by rw [h2]
  rw [hlim_eq] at hscale
  have hinv := hscale.comp tendsto_inv_nhdsGT_zero
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have heq := shimuraXiReg_eq_gaussian_convolution hk (inv_pos.mpr hε) hY β
  rw [inv_inv] at heq
  exact heq.symm

/-- Vanishing of `shimuraXiReg` when $\beta$ has a negative eigenvalue, for every $k \ge n$. -/
theorem tendsto_shimuraXiReg_of_hasNegEigenvalue {n k : ℕ} (hk : n ≤ k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : hasNegEigenvalue n β) :
    Tendsto (fun ε : ℝ ↦ shimuraXiReg n k ε Y β) (𝓝[>] 0) (𝓝 0) := by
  have hcontAt : ContinuousAt (laplaceTransformKernel n k Y) β := by
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(isOpen_hasNegEigenvalue n).mem_nhds hβ] with T hT
    have hnot : T ∉ hermPosDefSet n := fun hpos ↦
      (not_posSemidef_iff_hasNegEigenvalue T).mpr hT (mem_hermPosDefSet_iff.mp hpos).posSemidef
    simp [laplaceTransformKernel, hnot]
  have hzero : laplaceTransformKernel n k Y β = 0 := by
    have hnot : β ∉ hermPosDefSet n := fun hpos ↦
      (not_posSemidef_iff_hasNegEigenvalue β).mpr hβ (mem_hermPosDefSet_iff.mp hpos).posSemidef
    simp [laplaceTransformKernel, hnot]
  have hgauss :=
    Real.tendsto_integral_gaussian_smul' (integrable_laplaceTransformKernel hk hY) hcontAt
  have hscale :=
    (tendsto_const_nhds (x := (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ))).mul hgauss
  rw [hzero, mul_zero] at hscale
  have hinv := hscale.comp tendsto_inv_nhdsGT_zero
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have heq := shimuraXiReg_eq_gaussian_convolution hk (inv_pos.mpr hε) hY β
  rw [inv_inv] at heq
  exact heq.symm

/-- Vanishing of `shimuraXiReg` for every $\beta \notin \mathrm{Herm}_n^+(\mathbb{C})$ (both
matrices with a negative eigenvalue and singular positive semidefinite matrices) when $k > n$. -/
theorem tendsto_shimuraXiReg_of_not_posDef {n k : ℕ} (hk : n < k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : β ∉ hermPosDefSet n) :
    Tendsto (fun ε : ℝ ↦ shimuraXiReg n k ε Y β) (𝓝[>] 0) (𝓝 0) := by
  by_cases hneg : hasNegEigenvalue n β
  · exact tendsto_shimuraXiReg_of_hasNegEigenvalue hk.le hY hneg
  · have hpsd : (β : Matrix (Fin n) (Fin n) ℂ).PosSemidef := by
      by_contra hnpsd
      exact hneg ((not_posSemidef_iff_hasNegEigenvalue β).mp hnpsd)
    have hdet0 : (β : Matrix (Fin n) (Fin n) ℂ).det = 0 := by
      by_contra hne
      exact hβ (mem_hermPosDefSet_iff.mpr (hpsd.posDef_iff_det_ne_zero.mpr hne))
    have hcont_mat : Continuous (fun T : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (T : Matrix (Fin n) (Fin n) ℂ)) :=
      continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j
    let g : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) → ℂ := fun T ↦
      (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ) *
        (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k *
        cexp (-2 * Real.pi * ((Y : Matrix (Fin n) (Fin n) ℂ) *
          (T : Matrix (Fin n) (Fin n) ℂ)).trace) *
        ((T : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n)
    have hg_cont : Continuous g :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul hcont_mat).matrix_trace))).mul
        (hcont_mat.matrix_det.pow (k - n))
    have hsub_pos : 0 < k - n := Nat.sub_pos_of_lt hk
    have hg_beta : g β = 0 := by simp [g, hdet0, hsub_pos.ne']
    have hnorm_tendsto : Tendsto (fun T ↦ ‖laplaceTransformKernel n k Y T‖) (𝓝 β) (𝓝 0) := by
      have hg_norm : Tendsto (fun T ↦ ‖g T‖) (𝓝 β) (𝓝 0) := by
        have h := (hg_cont.continuousAt (x := β)).norm.tendsto
        rwa [hg_beta, norm_zero] at h
      refine squeeze_zero (fun T ↦ norm_nonneg _) (fun T ↦ ?_) hg_norm
      by_cases hT : T ∈ hermPosDefSet n
      · simp [laplaceTransformKernel, g, hT]
      · simp [laplaceTransformKernel, hT]
    have hcontAt : ContinuousAt (laplaceTransformKernel n k Y) β := by
      change Tendsto (laplaceTransformKernel n k Y) (𝓝 β) (𝓝 (laplaceTransformKernel n k Y β))
      simp only [laplaceTransformKernel, hβ, ↓reduceIte]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto
    have hgauss :=
      Real.tendsto_integral_gaussian_smul' (integrable_laplaceTransformKernel hk.le hY) hcontAt
    have hscale :=
      (tendsto_const_nhds (x := (((2 : ℝ) ^ (-(((n : ℝ) * ((n : ℝ) - 1)) / 2)) : ℝ) : ℂ))).mul
        hgauss
    simp only [laplaceTransformKernel, hβ, ↓reduceIte, mul_zero] at hscale
    have hinv := hscale.comp tendsto_inv_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have heq := shimuraXiReg_eq_gaussian_convolution hk.le (inv_pos.mpr hε) hY β
    rw [inv_inv] at heq
    exact heq.symm

end GaussianRegularization

/-! ### 3. Holomorphic Fourier formula ($k \ge 2n$) and concrete witnesses -/

section HolomorphicLimit

private lemma two_mul_le_implies_conv {n k : ℕ} (hk : 2 * n ≤ k) :
    (2 * (n : ℝ) - 1) < (k : ℝ) + 2 * (0 : ℂ).re := by
  have hkn : (2 * n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simp only [Complex.zero_re, mul_zero, add_zero]
  linarith

/-- Dominated convergence link from Gaussian regularization to `shimuraXi` for $k \ge 2n$. -/
theorem tendsto_shimuraXiReg_shimuraXi {n k : ℕ} (hk : 2 * n ≤ k)
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n)
    (β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    Tendsto (fun ε : ℝ ↦ shimuraXiReg n k ε Y β) (𝓝[>] 0) (𝓝 (shimuraXi n k 0 Y β)) := by
  have hint : Integrable (shimuraXiIntegrand n k 0 Y β) (TauCeti.hermitianLebesgue n) :=
    integrable_shimuraXiIntegrand (two_mul_le_implies_conv hk) hY β
  let F : ℝ → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) → ℂ := fun ε X ↦
    cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2)) * shimuraXiIntegrand n k 0 Y β X
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) (TauCeti.hermitianLebesgue n) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (integrable_shimuraXiRegIntegrand hε hY β).aestronglyMeasurable
  have hF_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ X ∂TauCeti.hermitianLebesgue n,
      ‖F ε X‖ ≤ ‖shimuraXiIntegrand n k 0 Y β X‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Filter.Eventually.of_forall fun X ↦ ?_
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2)).re = -(ε * ‖X‖ ^ 2) := by
      simp [← Complex.ofReal_pow]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖X‖]))
  have hF_lim : ∀ᵐ X ∂TauCeti.hermitianLebesgue n,
      Tendsto (fun ε : ℝ ↦ F ε X) (𝓝[>] 0) (𝓝 (shimuraXiIntegrand n k 0 Y β X)) := by
    refine Filter.Eventually.of_forall fun X ↦ ?_
    have hcont : Continuous (fun ε : ℝ ↦
        cexp (-(ε : ℂ) * ((‖X‖ : ℂ) ^ 2)) * shimuraXiIntegrand n k 0 Y β X) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const)).mul continuous_const
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    simpa [F] using ht
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun X ↦ ‖shimuraXiIntegrand n k 0 Y β X‖) hF_meas hF_bound hint.norm hF_lim
  rw [shimuraXi_def]
  exact hlim.congr fun ε ↦ (shimuraXiReg_def n k ε Y β).symm

/-- Exact holomorphic Fourier evaluation of `shimuraXi` at $s = 0$ for $k \ge 2n$ and
$\beta \in \mathrm{Herm}_n^+(\mathbb{C})$ (with respect to `TauCeti.hermitianLebesgue n`). -/
theorem shimuraXi_zero_eq_of_posDef {n k : ℕ} (hk : 2 * n ≤ k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : β ∈ hermPosDefSet n) :
    shimuraXi n k 0 Y β =
      ((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Real.pi * Complex.I) ^ (n * k) /
        hermitianGamma n k * ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
        cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
          (Y : Matrix (Fin n) (Fin n) ℂ)).trace) :=
  tendsto_nhds_unique
    (tendsto_shimuraXiReg_shimuraXi hk hY β)
    (tendsto_shimuraXiReg_of_posDef (by omega) hY hβ)

/-- Exact holomorphic Fourier evaluation of `shimuraXiVolume` at $s = 0$ (Frobenius `volume`
measure) for $k \ge 2n$ and $\beta \in \mathrm{Herm}_n^+(\mathbb{C})$, using
`hermitianGammaFrob n k`. -/
theorem shimuraXiVolume_zero_eq_of_posDef {n k : ℕ} (hk : 2 * n ≤ k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : β ∈ hermPosDefSet n) :
    shimuraXiVolume n k 0 Y β =
      (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGammaFrob n k *
        ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
        cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
          (Y : Matrix (Fin n) (Fin n) ℂ)).trace) := by
  rw [shimuraXiVolume_eq_smul_shimuraXi, shimuraXi_zero_eq_of_posDef hk hY hβ,
    hermitianGammaFrob_def]
  have h2pow : (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) *
      ((2 : ℂ) ^ (n * (n - 1)))⁻¹ =
      ((((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ))⁻¹ := by
    have hsq : (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) *
        (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) = (2 : ℂ) ^ (n * (n - 1)) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two]
      have hexp : (((n : ℝ) * ((n : ℝ) - 1)) / 2) + (((n : ℝ) * ((n : ℝ) - 1)) / 2) =
          ((n * (n - 1) : ℕ) : ℝ) := by
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.add_one_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      rw [hexp, Real.rpow_natCast]; push_cast; rfl
    have hne : (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne'
    rw [← hsq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  calc (((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) *
        (((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Real.pi * Complex.I) ^ (n * k) /
          hermitianGamma n k * ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
          cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
            (Y : Matrix (Fin n) (Fin n) ℂ)).trace))
      = ((((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) *
          ((2 : ℂ) ^ (n * (n - 1)))⁻¹) *
          (-2 * Real.pi * Complex.I) ^ (n * k) / hermitianGamma n k *
          ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
          cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
            (Y : Matrix (Fin n) (Fin n) ℂ)).trace) := by ring
    _ = (-2 * Real.pi * Complex.I) ^ (n * k) /
          ((((2 : ℝ) ^ (((n : ℝ) * ((n : ℝ) - 1)) / 2) : ℝ) : ℂ) * hermitianGamma n k) *
          ((β : Matrix (Fin n) (Fin n) ℂ).det) ^ (k - n) *
          cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
            (Y : Matrix (Fin n) (Fin n) ℂ)).trace) := by
        rw [h2pow]; ring

/-- Vanishing of `shimuraXi` at $s = 0$ when $\beta$ has a negative eigenvalue and $k \ge 2n$. -/
theorem shimuraXi_zero_eq_zero_of_hasNegEigenvalue {n k : ℕ} (hk : 2 * n ≤ k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : hasNegEigenvalue n β) :
    shimuraXi n k 0 Y β = 0 :=
  tendsto_nhds_unique
    (tendsto_shimuraXiReg_shimuraXi hk hY β)
    (tendsto_shimuraXiReg_of_hasNegEigenvalue (by omega) hY hβ)

/-- Vanishing of `shimuraXi` at $s = 0$ for every $\beta \notin \mathrm{Herm}_n^+(\mathbb{C})$
(including matrices of rank $< n$) when $k \ge 2n$. -/
theorem shimuraXi_zero_eq_zero_of_not_posDef {n k : ℕ} (hk : 2 * n ≤ k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : β ∉ hermPosDefSet n) :
    shimuraXi n k 0 Y β = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine absurd (mem_hermPosDefSet_iff.mpr ?_) hβ
    exact ⟨isHermitian_coe β, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  · exact tendsto_nhds_unique
      (tendsto_shimuraXiReg_shimuraXi hk hY β)
      (tendsto_shimuraXiReg_of_not_posDef (by omega) hY hβ)

/-- Exact $n = 1$ holomorphic Fourier formula on $\mathbb{R} \cong \mathrm{Herm}_1(\mathbb{C})$
for $k \ge 2$, $y > 0$, and $b > 0$:
$$
\int_{\mathbb{R}} (x + i y)^{-k} e^{-2\pi i b x}\,dx
= \frac{(-2\pi i)^k}{(k - 1)!} b^{k - 1} e^{-2\pi b y}.
$$ -/
theorem shimuraXi_one_zero_eq {k : ℕ} (hk : 2 ≤ k) {y b : ℝ} (hy : 0 < y) (hb : 0 < b) :
    shimuraXi 1 k 0 (TauCeti.hermitianFinOneEquiv.symm y)
        (TauCeti.hermitianFinOneEquiv.symm b) =
      (-2 * Real.pi * Complex.I) ^ k / ((k - 1).factorial : ℂ) *
        (b : ℂ) ^ (k - 1) * cexp (-2 * Real.pi * (b : ℂ) * (y : ℂ)) := by
  let Y := TauCeti.hermitianFinOneEquiv.symm y
  let β := TauCeti.hermitianFinOneEquiv.symm b
  have hY : Y ∈ hermPosDefSet 1 := by
    rw [mem_hermPosDefSet_iff, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_coe Y, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
    have hcoe : (Y : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (y : ℂ) :=
      TauCeti.coe_hermitianFinOneEquiv_symm_apply y 0 0
    simp only [_root_.dotProduct, Matrix.mulVec, Fin.sum_univ_one, hcoe, Pi.star_apply,
      RCLike.star_def]
    have hns : (starRingEnd ℂ (v 0) * ((y : ℂ) * v 0)) =
        ((y * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.conj_mul']; push_cast; ring
    rw [hns, Complex.pos_iff]
    exact ⟨mul_pos hy (sq_pos_of_pos (norm_pos_iff.mpr hv0)), rfl⟩
  have hβ : β ∈ hermPosDefSet 1 := by
    rw [mem_hermPosDefSet_iff, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_coe β, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
    have hcoe : (β : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (b : ℂ) :=
      TauCeti.coe_hermitianFinOneEquiv_symm_apply b 0 0
    simp only [_root_.dotProduct, Matrix.mulVec, Fin.sum_univ_one, hcoe, Pi.star_apply,
      RCLike.star_def]
    have hns : (starRingEnd ℂ (v 0) * ((b : ℂ) * v 0)) =
        ((b * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.conj_mul']; push_cast; ring
    rw [hns, Complex.pos_iff]
    exact ⟨mul_pos hb (sq_pos_of_pos (norm_pos_iff.mpr hv0)), rfl⟩
  rw [shimuraXi_zero_eq_of_posDef (by omega) hY hβ]
  have hdetβ : (β : Matrix (Fin 1) (Fin 1) ℂ).det = (b : ℂ) := by
    rw [Matrix.det_fin_one]; exact TauCeti.coe_hermitianFinOneEquiv_symm_apply b 0 0
  have htr : ((β : Matrix (Fin 1) (Fin 1) ℂ) * (Y : Matrix (Fin 1) (Fin 1) ℂ)).trace =
      (b : ℂ) * (y : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one]
    rw [TauCeti.coe_hermitianFinOneEquiv_symm_apply, TauCeti.coe_hermitianFinOneEquiv_symm_apply]
  have hgam : hermitianGamma 1 k = ((k - 1).factorial : ℂ) := by
    have hk_ge : 1 ≤ k := by omega
    have hk1 : (k : ℂ) = (((k - 1 : ℕ) : ℂ) + 1) := by norm_cast; omega
    rw [hermitianGamma_one, hk1, Complex.Gamma_nat_eq_factorial]
  simp only [Nat.sub_self, pow_zero, inv_one, one_mul, hdetβ, htr, hgam]
  ring_nf

/-- Concrete $n = 2$, $k = 4$, $Y = I_2$, $\beta = I_2$ witness for `shimuraXi`:
$\Xi(I_2, I_2; 4, 0) = \frac{16}{3} \pi^7 e^{-4\pi}$ under `TauCeti.hermitianLebesgue 2`. -/
theorem shimuraXi_two_four_identity_eq :
    let I₂ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨1, selfAdjoint.mem_iff.mpr (by simp)⟩
    shimuraXi 2 4 0 I₂ I₂ = (16 / 3 : ℂ) * (Real.pi : ℂ) ^ 7 * cexp (-4 * Real.pi) := by
  intro I₂
  have h1 : I₂ ∈ hermPosDefSet 2 := by
    rw [mem_hermPosDefSet_iff]
    exact Matrix.PosDef.one
  rw [shimuraXi_zero_eq_of_posDef (by omega) h1 h1]
  have hgam : hermitianGamma 2 (4 : ℕ) = (12 : ℂ) * (Real.pi : ℂ) := by
    rw [hermitianGamma_two]
    have hg4 : Complex.Gamma (4 : ℂ) = (6 : ℂ) := by
      have h4 : (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 := by norm_num
      rw [h4, Complex.Gamma_nat_eq_factorial]
      norm_num
    have hg3 : Complex.Gamma ((4 : ℂ) - 1) = (2 : ℂ) := by
      have h3 : (4 : ℂ) - 1 = ((2 : ℕ) : ℂ) + 1 := by norm_num
      rw [h3, Complex.Gamma_nat_eq_factorial]
      norm_num
    rw [Nat.cast_ofNat, hg4, hg3]; ring
  have htr : ((I₂ : Matrix (Fin 2) (Fin 2) ℂ) * (I₂ : Matrix (Fin 2) (Fin 2) ℂ)).trace = 2 := by
    simp [I₂]
  have hdet1 : (I₂ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp [I₂]
  rw [hgam, htr, hdet1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI8 : Complex.I ^ 8 = 1 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Complex.I_sq]; norm_num
  simp only [Nat.reduceSub, Nat.reduceMul, one_pow, mul_one]
  have hexp : (-2 * (Real.pi : ℂ) * 2) = -4 * (Real.pi : ℂ) := by ring
  rw [mul_pow, hI8, hexp]
  field_simp [hpi]
  ring

/-- Concrete $n = 2$, $k = 4$, $Y = I_2$, $\beta = I_2$ witness for `shimuraXiVolume`:
$\Xi_{\mathrm{vol}}(I_2, I_2; 4, 0) = \frac{32}{3} \pi^7 e^{-4\pi}$ under Frobenius `volume`. -/
theorem shimuraXiVolume_two_four_identity_eq :
    let I₂ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨1, selfAdjoint.mem_iff.mpr (by simp)⟩
    shimuraXiVolume 2 4 0 I₂ I₂ = (32 / 3 : ℂ) * (Real.pi : ℂ) ^ 7 * cexp (-4 * Real.pi) := by
  intro I₂
  rw [shimuraXiVolume_eq_smul_shimuraXi, shimuraXi_two_four_identity_eq]
  simp only [Nat.cast_ofNat]
  rw [show ((2 : ℝ) * ((2 : ℝ) - 1)) / 2 = 1 by norm_num, Real.rpow_one]
  push_cast; ring

end HolomorphicLimit

end SiegelEisenstein
