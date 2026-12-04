/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.GaussianEntropic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.SinkhornDivergence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bridge: Gaussian Entropic Optimal Transport, Bures Distance, and Schrödinger Duality

Cross-stack interoperability bridge connecting closed-form nondegenerate multivariate Gaussian
entropic optimal transport (`MeasureTheory.gaussianEntropicCrossCov`,
`MeasureTheory.gaussianEntropicCov`, `MeasureTheory.gaussianEntropicBures`,
`MeasureTheory.gaussianEntropicPlan`, `MeasureTheory.gaussianEntropicPotentialFst`,
`MeasureTheory.gaussianEntropicPotentialSnd`) with `TauCeti.entropicDualValue`,
`TauCeti.schroedingerValue`, `TauCeti.sinkhornDivergence`, `TauCeti.gaussianWassersteinSq`, and
`Matrix.buresWasserstein`:

1. **Block covariance symmetry, positive definiteness, and spectral representation**:
   - `gaussianEntropicCov_symm_posDef`: joint covariance symmetry and strict positive definiteness.
   - `gaussianEntropicCrossCov_zero`, `trace_gaussianEntropicCrossCov_zero`,
     `gaussianEntropicBures_zero`: exact `ε = 0` recovery of Bures–Wasserstein covariance distance.
   - `trace_gaussianEntropicCrossCov_eq_sum_eigenvalues`,
     `det_smul_gaussianEntropicCrossCov_add_one_eq_prod_eigenvalues`,
     `gaussianEntropicBures_eq_sum_eigenvalues`: exact spectral eigenvalue decompositions via
     `A^{1/2} B A^{1/2}`.
2. **Quadratic Schrödinger dual potentials and static Schrödinger value**:
   - `integrable_and_integral_entropicGibbsFactor_gaussianEntropicPotentials`
   - `integral_gaussianEntropicPotentialFst_and_Snd`,
     `entropicDualValue_gaussianEntropicPotentials`,
     `exists_ae_eq_add_const_of_entropicDualValue_eq_gaussian`
   - `schroedingerValue_tilted_gaussian_eq`: static Schrödinger value and unique minimizer bridge.
3. **Zero-regularization (`ε → 0⁺`) and infinite-regularization (`ε → ∞`) limits**:
   - `gaussianEntropicBures_zeroReg_limit`, `entropicTransportCost_gaussian_tendsto_zeroReg`
   - `gaussianEntropicCrossCov_tendsto_atTop_zero`, `gaussianEntropicBures_tendsto_atTop`,
     `klDiv_gaussianEntropicPlan_prod_tendsto_atTop`,
     `etvDist_gaussianEntropicPlan_prod_tendsto_atTop`,
     `entropicTransportCost_gaussian_tendsto_atTop`
4. **Debiased Gaussian Sinkhorn divergence and self-bias vanishing**:
   - `gaussianEntropicBuresDebiased`, `gaussianEntropicBuresDebiased_def`,
     `gaussianEntropicBures_selfDebiased_zero`, `gaussianEntropicBures_self_pos`,
     `sinkhornDivergence_multivariateGaussian_eq`,
     `sinkhornDivergence_multivariateGaussian_zeroReg_limit`,
     `sinkhornDivergence_multivariateGaussian_tendsto_atTop`
5. **Non-vacuity witness (`Fin 2`)**:
   - `gaussianBuresSchrodinger_finTwo_witness`
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Optimization.EntropicGibbsPushforwardInterop

/-! ### 1. Symmetry, Positive Definiteness, and Spectral Representation -/

section SqrtHelpers
attribute [local instance] Classical.decEq

private lemma posDef_cfc_sqrt_aux {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) : (CFC.sqrt M).PosDef := by
  rw [(CFC.sqrt_nonneg M).posSemidef.posDef_iff_det_ne_zero, hM.posSemidef.det_sqrt,
    RCLike.sqrt_of_nonneg hM.det_pos.le]
  exact (Real.sqrt_pos.mpr hM.det_pos).ne'

private lemma posDef_conj_aux {ι : Type*} [Fintype ι] {U X : Matrix ι ι ℝ}
    (hU : U.PosDef) (hX : X.PosDef) : (U * X * U).PosDef := by
  have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hU.isUnit).mpr hX
  change (Uᴴ * X * U).PosDef at h
  rwa [hU.isHermitian.eq] at h

end SqrtHelpers

section SpectralAndAlgebra

private lemma unitary_mul_star_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : unitary (Matrix ι ι ℝ)) : (u : Matrix ι ι ℝ) * star (u : Matrix ι ι ℝ) = 1 :=
  Unitary.coe_mul_star_self u

private lemma star_mul_unitary_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : unitary (Matrix ι ι ℝ)) : star (u : Matrix ι ι ℝ) * (u : Matrix ι ι ℝ) = 1 :=
  Unitary.coe_star_mul_self u

private lemma cfc_sqrt_unitary_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : unitary (Matrix ι ι ℝ)) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt ((u : Matrix ι ι ℝ) * Matrix.diagonal d * star (u : Matrix ι ι ℝ)) =
      (u : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
        star (u : Matrix ι ι ℝ) := by
  set U : Matrix ι ι ℝ := (u : Matrix ι ι ℝ)
  have hUU : U * star U = 1 := unitary_mul_star_eq_one u
  have hUstar : star U = Uᴴ := rfl
  have hM_nn : 0 ≤ U * Matrix.diagonal d * star U := by
    rw [hUstar]
    exact ((Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same U).nonneg
  have hR_nn : 0 ≤ U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * star U := by
    rw [hUstar]
    exact ((Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)).mul_mul_conjTranspose_same
      U).nonneg
  refine (CFC.sqrt_eq_iff _ _ hM_nn hR_nn).2 ?_
  calc (U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * star U) *
        (U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * star U)
      = U * (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * (star U * U) *
          Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * star U := by
        rw [star_mul_unitary_eq_one u, Matrix.mul_one]
    _ = U * Matrix.diagonal d * star U := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; congr 1
        exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hd i))

private lemma sqrt_conj_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.PosDef) (ε : ℝ) :
    let u := hX.isHermitian.eigenvectorUnitary
    let lam := hX.isHermitian.eigenvalues
    CFC.sqrt (X + (ε ^ 2 / 4 : ℝ) • 1) =
      (u : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (lam i + ε ^ 2 / 4)) *
        star (u : Matrix ι ι ℝ) := by
  intro u lam
  have hspec : X = (u : Matrix ι ι ℝ) * Matrix.diagonal lam * star (u : Matrix ι ι ℝ) := by
    simpa [u, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def]
      using hX.isHermitian.spectral_theorem
  have hone : (ε ^ 2 / 4 : ℝ) • (1 : Matrix ι ι ℝ) =
      (u : Matrix ι ι ℝ) * Matrix.diagonal (fun _ ↦ ε ^ 2 / 4) * star (u : Matrix ι ι ℝ) := by
    have hd : Matrix.diagonal (fun _ : ι ↦ ε ^ 2 / 4) =
        (ε ^ 2 / 4 : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_star_eq_one u]
  have hsum : X + (ε ^ 2 / 4 : ℝ) • (1 : Matrix ι ι ℝ) =
      (u : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ lam i + ε ^ 2 / 4) *
        star (u : Matrix ι ι ℝ) := by
    rw [hspec, hone, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  rw [hsum]
  exact cfc_sqrt_unitary_conj_diagonal u fun i ↦
    add_nonneg (hX.eigenvalues_pos i).le (by positivity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Symmetry and positive definiteness of the Gaussian entropic joint covariance**: for `A, B ≻ 0`
and `ε > 0`, `MeasureTheory.gaussianEntropicCov ε A B` is symmetric and positive definite. -/
theorem gaussianEntropicCov_symm_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    (MeasureTheory.gaussianEntropicCov ε A B).IsSymm ∧
      (MeasureTheory.gaussianEntropicCov ε A B).PosDef := by
  have hpd := MeasureTheory.posDef_gaussianEntropicCov hA hB hε
  refine ⟨?_, hpd⟩
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hpd.isHermitian.eq

/-- At `ε = 0`, `MeasureTheory.gaussianEntropicCrossCov 0 A B` reduces to the unregularized
optimal Gaussian cross-covariance `A^{1/2} (A^{1/2} B A^{1/2})^{1/2} A^{-1/2}`. -/
theorem gaussianEntropicCrossCov_zero (A B : Matrix ι ι ℝ) :
    MeasureTheory.gaussianEntropicCrossCov 0 A B =
      CFC.sqrt A * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
  simp [MeasureTheory.gaussianEntropicCrossCov_def]

/-- Trace of `gaussianEntropicCrossCov 0 A B` for `A ≻ 0` equals the Bures cross-trace
`tr((A^{1/2} B A^{1/2})^{1/2})`. -/
theorem trace_gaussianEntropicCrossCov_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : Matrix ι ι ℝ) :
    (MeasureTheory.gaussianEntropicCrossCov 0 A B).trace =
      (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace := by
  have hS := posDef_cfc_sqrt_aux hA
  have hSinv : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [gaussianEntropicCrossCov_zero, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSinv,
    Matrix.one_mul]

/-- **Exact `ε = 0` recovery of the Bures–Wasserstein covariance distance**: for `A ≻ 0`,
`MeasureTheory.gaussianEntropicBures 0 A B = TauCeti.gaussianWassersteinSq 0 0 A B`. -/
theorem gaussianEntropicBures_zero {A B : Matrix ι ι ℝ} (hA : A.PosDef) :
    MeasureTheory.gaussianEntropicBures 0 A B = TauCeti.gaussianWassersteinSq 0 0 A B := by
  rw [MeasureTheory.gaussianEntropicBures_def, trace_gaussianEntropicCrossCov_zero hA,
    TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    zero_mul, add_zero]

/-- **Spectral trace formula** for `gaussianEntropicCrossCov ε A B` in terms of the eigenvalues
`λᵢ > 0` of `X = A^{1/2} B A^{1/2}`. -/
theorem trace_gaussianEntropicCrossCov_eq_sum_eigenvalues {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (ε : ℝ) :
    let hXH : (CFC.sqrt A * B * CFC.sqrt A).IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian
    (MeasureTheory.gaussianEntropicCrossCov ε A B).trace =
      ∑ i : ι, (Real.sqrt (hXH.eigenvalues i + ε ^ 2 / 4) - ε / 2) := by
  intro hXH
  have hX : (CFC.sqrt A * B * CFC.sqrt A).PosDef := posDef_conj_aux (posDef_cfc_sqrt_aux hA) hB
  set S := CFC.sqrt A
  have hS : S.PosDef := posDef_cfc_sqrt_aux hA
  have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  set u := hX.isHermitian.eigenvectorUnitary
  rw [MeasureTheory.gaussianEntropicCrossCov_def, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, Matrix.trace_mul_comm (S * _), ← Matrix.mul_assoc,
    hSinv, Matrix.one_mul, sqrt_conj_add_smul_one hX ε, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    star_mul_unitary_eq_one u, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Spectral determinant formula** for `ε⁻¹ • gaussianEntropicCrossCov ε A B + 1` in terms of
the eigenvalues `λᵢ > 0` of `X = A^{1/2} B A^{1/2}`. -/
theorem det_smul_gaussianEntropicCrossCov_add_one_eq_prod_eigenvalues {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    let hXH : (CFC.sqrt A * B * CFC.sqrt A).IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian
    (ε⁻¹ • MeasureTheory.gaussianEntropicCrossCov ε A B + 1).det =
      ∏ i : ι, (ε⁻¹ * Real.sqrt (hXH.eigenvalues i + ε ^ 2 / 4) + 1 / 2) := by
  intro hXH
  have hX : (CFC.sqrt A * B * CFC.sqrt A).PosDef := posDef_conj_aux (posDef_cfc_sqrt_aux hA) hB
  set S := CFC.sqrt A
  have hS : S.PosDef := posDef_cfc_sqrt_aux hA
  have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hS_unit : IsUnit S := (Matrix.isUnit_iff_isUnit_det _).2 hS_det
  set u := hX.isHermitian.eigenvectorUnitary
  set lam := hX.isHermitian.eigenvalues
  have hconjS : ε⁻¹ • MeasureTheory.gaussianEntropicCrossCov ε A B + 1 =
      S * ((u : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) +
        1 / 2) * star (u : Matrix ι ι ℝ)) * S⁻¹ := by
    have hdiag : ε⁻¹ • Matrix.diagonal (fun i ↦ Real.sqrt (lam i + ε ^ 2 / 4)) +
        (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) =
        Matrix.diagonal (fun i ↦ ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hones : (1 : Matrix ι ι ℝ) =
        S * ((u : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ) * star (u : Matrix ι ι ℝ)) * S⁻¹ := by
      rw [Matrix.mul_one, unitary_mul_star_eq_one u, Matrix.mul_one,
        Matrix.mul_nonsing_inv _ hS_det]
    have hsmul1 : (-ε⁻¹ * (ε / 2)) • (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ) =
        (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · simp [hij]; field_simp [hε.ne']; ring
      · simp [hij]
    have hepsD : ε⁻¹ • (S * ((u : Matrix ι ι ℝ) *
          Matrix.diagonal (fun i ↦ Real.sqrt (lam i + ε ^ 2 / 4)) *
          star (u : Matrix ι ι ℝ)) * S⁻¹) =
        S * ((u : Matrix ι ι ℝ) * (ε⁻¹ • Matrix.diagonal (fun i ↦ Real.sqrt (lam i + ε ^ 2 / 4))) *
          star (u : Matrix ι ι ℝ)) * S⁻¹ := by
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    have hhalf : (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) =
        S * ((u : Matrix ι ι ℝ) * ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) *
          star (u : Matrix ι ι ℝ)) * S⁻¹ := by
      conv_lhs => rw [hones]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [MeasureTheory.gaussianEntropicCrossCov_def, smul_sub, smul_smul,
      sqrt_conj_add_smul_one hX ε]
    calc ε⁻¹ • (S * ((u : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (lam i + ε ^ 2 / 4)) *
            star (u : Matrix ι ι ℝ)) * S⁻¹) - (ε⁻¹ * (ε / 2)) • (1 : Matrix ι ι ℝ) + 1
        = S * ((u : Matrix ι ι ℝ) * (ε⁻¹ • Matrix.diagonal (fun i ↦ Real.sqrt (lam i +
          ε ^ 2 / 4))) *
            star (u : Matrix ι ι ℝ)) * S⁻¹ +
          ((-ε⁻¹ * (ε / 2)) • (1 : Matrix ι ι ℝ) + 1) := by
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, neg_mul, hepsD]
      _ = S * ((u : Matrix ι ι ℝ) * (ε⁻¹ • Matrix.diagonal (fun i ↦ Real.sqrt (lam i +
        ε ^ 2 / 4))) *
            star (u : Matrix ι ι ℝ)) * S⁻¹ +
          S * ((u : Matrix ι ι ℝ) * ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) *
            star (u : Matrix ι ι ℝ)) * S⁻¹ := by
          conv_lhs => rw [hsmul1, hhalf]
      _ = S * ((u : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) +
            1 / 2) * star (u : Matrix ι ι ℝ)) * S⁻¹ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add, hdiag]
  have hU_unit : IsUnit (u : Matrix ι ι ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h1 := congrArg Matrix.det (unitary_mul_star_eq_one u)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one h1)
  have hUinv : star (u : Matrix ι ι ℝ) = (u : Matrix ι ι ℝ)⁻¹ :=
    (Matrix.inv_eq_right_inv (unitary_mul_star_eq_one u)).symm
  rw [hconjS, Matrix.det_conj hS_unit, hUinv, Matrix.det_conj hU_unit, Matrix.det_diagonal]

/-- **Spectral eigenvalue formula for `MeasureTheory.gaussianEntropicBures ε A B`**: for `A, B ≻ 0`
and `ε > 0`, `gaussianEntropicBures ε A B` splits completely over the eigenvalues `λᵢ > 0` of
`X = A^{1/2} B A^{1/2}`. -/
theorem gaussianEntropicBures_eq_sum_eigenvalues {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    let hXH : (CFC.sqrt A * B * CFC.sqrt A).IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian
    MeasureTheory.gaussianEntropicBures ε A B = A.trace + B.trace -
      2 * ∑ i : ι, (Real.sqrt (hXH.eigenvalues i + ε ^ 2 / 4) - ε / 2) +
      ε * ∑ i : ι, Real.log (ε⁻¹ * Real.sqrt (hXH.eigenvalues i + ε ^ 2 / 4) + 1 / 2) := by
  intro hXH
  have hX : (CFC.sqrt A * B * CFC.sqrt A).PosDef := posDef_conj_aux (posDef_cfc_sqrt_aux hA) hB
  have hpos : ∀ i : ι,
      0 < ε⁻¹ * Real.sqrt (hX.isHermitian.eigenvalues i + ε ^ 2 / 4) + 1 / 2 := fun i ↦ by
    have hsqrt_pos : 0 < Real.sqrt (hX.isHermitian.eigenvalues i + ε ^ 2 / 4) :=
      Real.sqrt_pos.2 (add_pos (hX.eigenvalues_pos i) (by positivity))
    positivity
  rw [MeasureTheory.gaussianEntropicBures_def,
    trace_gaussianEntropicCrossCov_eq_sum_eigenvalues hA hB,
    det_smul_gaussianEntropicCrossCov_add_one_eq_prod_eigenvalues hA hB hε,
    Real.log_prod (fun i _ ↦ (hpos i).ne')]

end SpectralAndAlgebra

/-! ### 2. Quadratic Schrödinger Dual Potentials, Dual Attainment, and Static Schrödinger Value -/

section SchrodingerDualBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gibbs factor of the closed-form quadratic Gaussian potentials
`(gaussianEntropicPotentialFst, gaussianEntropicPotentialSnd)` is integrable against the product
marginal `N(a, A) ⊗ N(b, B)` and integrates to `1`. -/
theorem integrable_and_integral_entropicGibbsFactor_gaussianEntropicPotentials
    (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    let c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)
    let μ := multivariateGaussian a A
    let ν := multivariateGaussian b B
    let φ := MeasureTheory.gaussianEntropicPotentialFst ε a b A B
    let ψ := MeasureTheory.gaussianEntropicPotentialSnd ε a b A B
    Integrable (TauCeti.entropicGibbsFactor c ε φ ψ) (μ.prod ν) ∧
      ∫ z, TauCeti.entropicGibbsFactor c ε φ ψ z ∂μ.prod ν = 1 := by
  intro c μ ν φ ψ
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have hπ := MeasureTheory.isCoupling_gaussianEntropicPlan a b hA hB hε_pos
  have hdens := MeasureTheory.gaussianEntropicPlan_eq_withDensity_prod a b hA hB hε_pos
  have hdens_g : MeasureTheory.gaussianEntropicPlan ε a b A B =
      (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε φ ψ z) := by
    refine hdens.trans (congrArg _ (funext fun z ↦ ?_))
    rw [TauCeti.entropicGibbsFactor_of_ne_top (c := c) ENNReal.ofReal_ne_top]
    dsimp only [c]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hφ_meas : Measurable φ := by
    change Measurable fun x ↦ MeasureTheory.gaussianEntropicPotentialFst ε a b A B x
    simp_rw [MeasureTheory.gaussianEntropicPotentialFst_def]
    fun_prop
  have hψ_meas : Measurable ψ := by
    change Measurable fun y ↦ MeasureTheory.gaussianEntropicPotentialSnd ε a b A B y
    simp_rw [MeasureTheory.gaussianEntropicPotentialSnd_def]
    fun_prop
  have hc_meas : Measurable c := by dsimp only [c]; fun_prop
  have hG_meas : Measurable (TauCeti.entropicGibbsFactor c ε φ ψ) :=
    TauCeti.measurable_entropicGibbsFactor hc_meas hφ_meas hψ_meas
  have hlint : ∫⁻ z, ‖TauCeti.entropicGibbsFactor c ε φ ψ z‖ₑ ∂μ.prod ν = 1 := by
    have heq : (fun z ↦ ‖TauCeti.entropicGibbsFactor c ε φ ψ z‖ₑ) =
        fun z ↦ ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε φ ψ z) := by
      ext z; exact Real.eNorm_of_nonneg (TauCeti.entropicGibbsFactor_nonneg z)
    rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hdens_g]
    exact measure_univ
  have hG_int : Integrable (TauCeti.entropicGibbsFactor c ε φ ψ) (μ.prod ν) :=
    ⟨hG_meas.aestronglyMeasurable, by rw [hasFiniteIntegral_def, hlint]; exact ENNReal.one_lt_top⟩
  exact ⟨hG_int, hπ.integral_entropicGibbsFactor_eq_one hdens_g hG_int⟩

/-- **Exact `TauCeti.entropicDualValue` for the Janati–Muzellec–Peyré–Cuturi quadratic potentials**:
the dual objective closes the duality gap with `entropicTransportCost` and equals
`(1 / 2) * ‖a - b‖ ^ 2 + (1 / 2) * gaussianEntropicBures ε A B`. -/
theorem entropicDualValue_gaussianEntropicPotentials
    (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    let c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)
    let μ := multivariateGaussian a A
    let ν := multivariateGaussian b B
    let φ := MeasureTheory.gaussianEntropicPotentialFst ε a b A B
    let ψ := MeasureTheory.gaussianEntropicPotentialSnd ε a b A B
    TauCeti.entropicDualValue c ε μ ν φ ψ =
        (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε A B ∧
      TauCeti.entropicDualValue c ε μ ν φ ψ =
        (TauCeti.entropicTransportCost c ε μ ν).toReal := by
  intro c μ ν φ ψ
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have hπ := MeasureTheory.isCoupling_gaussianEntropicPlan a b hA hB hε_pos
  have hdens_g : MeasureTheory.gaussianEntropicPlan ε a b A B =
      (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε φ ψ z) := by
    refine (MeasureTheory.gaussianEntropicPlan_eq_withDensity_prod a b hA hB hε_pos).trans
      (congrArg _ (funext fun z ↦ ?_))
    rw [TauCeti.entropicGibbsFactor_of_ne_top (c := c) ENNReal.ofReal_ne_top]
    dsimp only [c]; rw [ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨hG_int, _⟩ :=
    integrable_and_integral_entropicGibbsFactor_gaussianEntropicPotentials a b hA hB hε
  have hc_meas : AEMeasurable c (μ.prod ν) := by dsimp only [c]; fun_prop
  have hcost := MeasureTheory.entropicTransportCost_half_norm_sub_sq_multivariateGaussian a b hA hB
    hε
  have hopt := MeasureTheory.lintegral_add_mul_klDiv_gaussianEntropicPlan a b hA hB hε
  have hfin : (∫⁻ z, c z ∂MeasureTheory.gaussianEntropicPlan ε a b A B +
      ε * klDiv (MeasureTheory.gaussianEntropicPlan ε a b A B) (μ.prod ν)) ≠ ∞ := by
    rw [hopt, hcost]; exact ENNReal.ofReal_ne_top
  have hdual_eq : TauCeti.entropicDualValue c ε μ ν φ ψ =
      (TauCeti.entropicTransportCost c ε μ ν).toReal := by
    rw [← hopt]
    exact (hπ.entropicDualValue_eq_toReal_lintegral_add_mul_klDiv_iff hc_meas hε
      (MeasureTheory.integrable_gaussianEntropicPotentialFst ε a b A B)
      (MeasureTheory.integrable_gaussianEntropicPotentialSnd ε a b A B) hG_int hfin).2 hdens_g
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
      (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε A B :=
    add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (MeasureTheory.gaussianEntropicBures_nonneg hA hB hε_pos))
  refine ⟨?_, hdual_eq⟩
  rw [hdual_eq, hcost, ENNReal.toReal_ofReal hnn]

/-- **Closed-form expected values of the quadratic Schrödinger potentials**:
`∫ φ_ε dμ + ∫ ψ_ε dν = (1/2)‖a - b‖² + (1/2) B_ε(A, B)` and individually evaluate each marginal
expectation. -/
theorem integral_gaussianEntropicPotentialFst_and_Snd
    (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    let C := MeasureTheory.gaussianEntropicCrossCov ε A B
    ∫ x, MeasureTheory.gaussianEntropicPotentialFst ε a b A B x ∂multivariateGaussian a A =
        (ε / 2) * Real.log ((ε⁻¹ • C + 1).det) + (1 / 2 : ℝ) * (A.trace - C.trace) ∧
      ∫ y, MeasureTheory.gaussianEntropicPotentialSnd ε a b A B y ∂multivariateGaussian b B =
        (1 / 2 : ℝ) * (‖a - b‖ ^ 2 + B.trace - C.trace) := by
  intro C
  set μ := multivariateGaussian a A
  set ν := multivariateGaussian b B
  have hA_psd := hA.posSemidef
  have hB_psd := hB.posSemidef
  have hm_μ : ∫ x, x ∂μ = a := integral_id_multivariateGaussian
  have hm_ν : ∫ y, y ∂ν = b := integral_id_multivariateGaussian
  have hcov_μ : TauCeti.covMatrix μ = A := covMatrix_multivariateGaussian a hA_psd
  have hcov_ν : TauCeti.covMatrix ν = B := covMatrix_multivariateGaussian b hB_psd
  have hI_herm : (1 : Matrix ι ι ℝ).IsHermitian := isHermitian_one
  have hnorm_μ : ∫ x, ‖x - b‖ ^ 2 ∂μ = ‖a - b‖ ^ 2 + A.trace := by
    have hpt (x : EuclideanSpace ℝ ι) :
        ⟪x - b, (1 : Matrix ι ι ℝ).toEuclideanLin (x - b)⟫ = ‖x - b‖ ^ 2 := by
      simp [Matrix.toLpLin_one]
    simp_rw [← hpt]
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hI_herm b,
      hm_μ, hcov_μ, Matrix.one_mul, hpt]
    ring
  have hnorm_ν : ∫ y, ‖y - a‖ ^ 2 ∂ν = ‖a - b‖ ^ 2 + B.trace := by
    have hpt (y : EuclideanSpace ℝ ι) :
        ⟪y - a, (1 : Matrix ι ι ℝ).toEuclideanLin (y - a)⟫ = ‖y - a‖ ^ 2 := by
      simp [Matrix.toLpLin_one]
    simp_rw [← hpt]
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hI_herm a,
      hm_ν, hcov_ν, Matrix.one_mul, hpt, norm_sub_rev]
    ring
  have hAC_herm : (A⁻¹ * C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (MeasureTheory.isSymm_inv_mul_gaussianEntropicCrossCov hA hB hε).eq
  have hquad_μ : ∫ x, ⟪x - a, (A⁻¹ * C).toEuclideanLin (x - a)⟫ ∂μ = C.trace := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hAC_herm a,
      hm_μ, hcov_μ, sub_self, map_zero, inner_zero_right, add_zero, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA.det_pos.ne'),
      Matrix.one_mul]
  have hK_pd : (ε • (A⁻¹ * C)).PosDef :=
    (MeasureTheory.posDef_inv_mul_gaussianEntropicCrossCov hA hB hε).smul hε
  have hBK_herm : (B⁻¹ - (ε • (A⁻¹ * C))⁻¹).IsHermitian :=
    hB.inv.isHermitian.sub hK_pd.inv.isHermitian
  have hBK_tr : ((B⁻¹ - (ε • (A⁻¹ * C))⁻¹) * B).trace =
      (Fintype.card ι : ℝ) - (ε⁻¹ * C.trace + (Fintype.card ι : ℝ)) := by
    have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB.det_pos.ne')
    have hBKinv : B * (ε • (A⁻¹ * C))⁻¹ = ε⁻¹ • Cᵀ + 1 := by
      have hsch := MeasureTheory.schurComplement_gaussianEntropicCrossCov hA hB hε
      have hK_eq : ε • (A⁻¹ * C) = B - Cᵀ * A⁻¹ * C := hsch.symm
      have h1 : (ε⁻¹ • Cᵀ + 1) * (ε • (A⁻¹ * C)) = B := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ hε.ne', one_smul, Matrix.one_mul, ← Matrix.mul_assoc, hK_eq]
        abel
      calc B * (ε • (A⁻¹ * C))⁻¹
          = (ε⁻¹ • Cᵀ + 1) * ((ε • (A⁻¹ * C)) * (ε • (A⁻¹ * C))⁻¹) := by
            rw [← h1, Matrix.mul_assoc]
        _ = ε⁻¹ • Cᵀ + 1 := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hK_pd.det_pos.ne'), Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.trace_sub, hBB, Matrix.trace_mul_comm ((ε • (A⁻¹ * C))⁻¹) B,
      hBKinv, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_transpose, Matrix.trace_one,
      smul_eq_mul]
  have hquad_ν : ∫ y, ⟪y - b, (B⁻¹ - (ε • (A⁻¹ * C))⁻¹).toEuclideanLin (y - b)⟫ ∂ν =
      -(ε⁻¹ * C.trace) := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hBK_herm b,
      hm_ν, hcov_ν, sub_self, map_zero, inner_zero_right, add_zero, hBK_tr]
    ring
  have hnorm_μ_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - b‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1
      (MemLp.sub (IsGaussian.memLp_two_id (μ := μ)) (memLp_const b))
  have hquad_μ_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - a, (A⁻¹ * C).toEuclideanLin (x - a)⟫) μ :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id (A⁻¹ * C) a
  have hnorm_ν_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - a‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1
      (MemLp.sub (IsGaussian.memLp_two_id (μ := ν)) (memLp_const a))
  have hquad_ν_int : Integrable (fun y : EuclideanSpace ℝ ι ↦
      ⟪y - b, (B⁻¹ - (ε • (A⁻¹ * C))⁻¹).toEuclideanLin (y - b)⟫) ν :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id _ b
  dsimp only [C] at hquad_μ hquad_μ_int hquad_ν hquad_ν_int
  have hsub1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - b‖ ^ 2 - ‖a - b‖ ^ 2) μ :=
    hnorm_μ_int.sub (integrable_const _)
  have hsub2 : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ‖x - b‖ ^ 2 - ‖a - b‖ ^ 2 -
        ⟪x - a, (A⁻¹ * MeasureTheory.gaussianEntropicCrossCov ε A B).toEuclideanLin (x - a)⟫) μ :=
    hsub1.sub hquad_μ_int
  constructor
  · simp_rw [MeasureTheory.gaussianEntropicPotentialFst_def]
    rw [integral_add (integrable_const _) (hsub2.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_sub hsub1 hquad_μ_int, integral_sub hnorm_μ_int (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hnorm_μ, hquad_μ]
    ring
  · simp_rw [MeasureTheory.gaussianEntropicPotentialSnd_def]
    rw [integral_const_mul, integral_add hnorm_ν_int (hquad_ν_int.const_mul _),
      integral_const_mul, hnorm_ν, hquad_ν]
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp [hε0]; ring

/-- **Gauge uniqueness of Gaussian Schrödinger dual maximizers**: any integrable potential pair
`(φ', ψ')` with integrable Gibbs factor attaining the Gaussian entropic transport value agrees
`μ`- and `ν`-almost everywhere with `(φ_ε + r, ψ_ε - r)` for some additive constant `r`. -/
theorem exists_ae_eq_add_const_of_entropicDualValue_eq_gaussian
    (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ≥0} (hε : ε ≠ 0) {φ' ψ' : EuclideanSpace ℝ ι → ℝ}
    (hφ' : Integrable φ' (multivariateGaussian a A))
    (hψ' : Integrable ψ' (multivariateGaussian b B))
    (hexp' : Integrable (TauCeti.entropicGibbsFactor
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)) ε φ' ψ')
      ((multivariateGaussian a A).prod (multivariateGaussian b B)))
    (hval' : TauCeti.entropicDualValue
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)) ε
      (multivariateGaussian a A) (multivariateGaussian b B) φ' ψ' =
      (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε A B) :
    ∃ r : ℝ, (φ' =ᵐ[multivariateGaussian a A] fun x ↦
        MeasureTheory.gaussianEntropicPotentialFst ε a b A B x + r) ∧
      (ψ' =ᵐ[multivariateGaussian b B] fun y ↦
        MeasureTheory.gaussianEntropicPotentialSnd ε a b A B y - r) := by
  set c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)
  set μ := multivariateGaussian a A
  set ν := multivariateGaussian b B
  set π := MeasureTheory.gaussianEntropicPlan ε a b A B
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have hπ := MeasureTheory.isCoupling_gaussianEntropicPlan a b hA hB hε_pos
  have hc_meas : AEMeasurable c (μ.prod ν) := by dsimp only [c]; fun_prop
  have hc_top : ∀ᵐ z ∂μ.prod ν, c z ≠ ∞ := .of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have hopt := MeasureTheory.lintegral_add_mul_klDiv_gaussianEntropicPlan a b hA hB hε
  have hcost := MeasureTheory.entropicTransportCost_half_norm_sub_sq_multivariateGaussian a b hA hB
    hε
  have hfin : (∫⁻ z, c z ∂π + ε * klDiv π (μ.prod ν)) ≠ ∞ := by
    rw [hopt, hcost]; exact ENNReal.ofReal_ne_top
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
      (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε A B :=
    add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (MeasureTheory.gaussianEntropicBures_nonneg hA hB hε_pos))
  have hval_π : (∫⁻ z, c z ∂π + ε * klDiv π (μ.prod ν)).toReal =
      (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε A B := by
    rw [hopt, hcost, ENNReal.toReal_ofReal hnn]
  obtain ⟨hdual, _⟩ := entropicDualValue_gaussianEntropicPotentials a b hA hB hε
  obtain ⟨r, hr₁, hr₂⟩ := hπ.exists_ae_eq_add_const_of_entropicDualValue_eq
    (IsProbabilityMeasure.ne_zero μ) hc_meas hc_top hε hfin hφ' hψ' hexp'
    (hval'.trans hval_π.symm)
    (MeasureTheory.integrable_gaussianEntropicPotentialFst ε a b A B)
    (MeasureTheory.integrable_gaussianEntropicPotentialSnd ε a b A B)
    (integrable_and_integral_entropicGibbsFactor_gaussianEntropicPotentials a b hA hB hε).1
    (hdual.trans hval_π.symm)
  exact ⟨r, hr₁, hr₂⟩

/-- **Static Schrödinger bridge for Gaussian entropic optimal transport**: with the Gibbs tilted
reference measure `R_ε = (μ ⊗ ν).tilted (-c / ε)`, `gaussianEntropicPlan ε a b A B` uniquely
attains `TauCeti.schroedingerValue R_ε μ ν`, and its real value plus the free energy `-ε log Z_ε`
equals `(1/2)‖a - b‖² + (1/2) B_ε(A, B)`. -/
theorem schroedingerValue_tilted_gaussian_eq
    (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    let c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)
    let μ := multivariateGaussian a A
    let ν := multivariateGaussian b B
    let R := (μ.prod ν).tilted fun z ↦ -((c z).toReal / ε)
    klDiv (MeasureTheory.gaussianEntropicPlan ε a b A B) R = TauCeti.schroedingerValue R μ ν ∧
      TauCeti.schroedingerValue R μ ν ≠ ∞ ∧
      (ε : ℝ) * (TauCeti.schroedingerValue R μ ν).toReal +
        (ε : ℝ) * (-Real.log (∫ z, Real.exp (-((c z).toReal / ε)) ∂μ.prod ν)) =
        (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε A B := by
  intro c μ ν R
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have hc_meas : AEMeasurable c (μ.prod ν) := by dsimp only [c]; fun_prop
  have hc_top : ∀ᵐ z ∂μ.prod ν, c z ≠ ∞ := .of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have hπ := MeasureTheory.isCoupling_gaussianEntropicPlan a b hA hB hε_pos
  have hkl : klDiv (MeasureTheory.gaussianEntropicPlan ε a b A B) R =
      TauCeti.schroedingerValue R μ ν :=
    (TauCeti.lintegral_add_mul_klDiv_eq_entropicTransportCost_iff hπ hc_meas hc_top hε).1
      (MeasureTheory.lintegral_add_mul_klDiv_gaussianEntropicPlan a b hA hB hε)
  have hcost := MeasureTheory.entropicTransportCost_half_norm_sub_sq_multivariateGaussian a b hA hB
    hε
  have hS_eq := TauCeti.entropicTransportCost_eq_mul_schroedingerValue_add hc_meas hc_top hε
  have hS_ne_top : TauCeti.schroedingerValue R μ ν ≠ ∞ := by
    intro htop
    have hval_top : TauCeti.entropicTransportCost c ε μ ν = ∞ := by
      rw [hS_eq, htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hε), top_add]
    rw [hcost] at hval_top
    exact ENNReal.ofReal_ne_top hval_top
  have hexp : Integrable (fun z ↦ Real.exp (-((c z).toReal / ε))) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mono'
      (hc_meas.ennreal_toReal.div_const _).neg.exp.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hZ_pos : 0 < ∫ z, Real.exp (-((c z).toReal / ε)) ∂μ.prod ν :=
    MeasureTheory.integral_exp_pos hexp
  have hZ_le : ∫ z, Real.exp (-((c z).toReal / ε)) ∂μ.prod ν ≤ 1 := by
    have h1 := integral_mono hexp (integrable_const (1 : ℝ)) fun z ↦
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    simpa [integral_const, probReal_univ] using h1
  have hlog_nn : 0 ≤ -Real.log (∫ z, Real.exp (-((c z).toReal / ε)) ∂μ.prod ν) :=
    neg_nonneg.2 (Real.log_nonpos hZ_pos.le hZ_le)
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
      (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε A B :=
    add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (MeasureTheory.gaussianEntropicBures_nonneg hA hB hε_pos))
  refine ⟨hkl, hS_ne_top, ?_⟩
  have hreal := congrArg ENNReal.toReal (hcost.symm.trans hS_eq)
  rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hS_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal hlog_nn] at hreal
  exact hreal.symm

end SchrodingerDualBridge

/-! ### 3. Zero-Regularization Recovery (`ε → 0⁺`) and Independent-Product Limit (`ε → ∞`) -/

section AsymptoticLimits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tendsto_sqrt_add_sq_div_four_sub_half (lam : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.sqrt (lam + ε ^ 2 / 4) - ε / 2) (𝓝[>] 0) (𝓝 (Real.sqrt lam)) := by
  have hcont : Continuous fun ε : ℝ ↦ Real.sqrt (lam + ε ^ 2 / 4) - ε / 2 :=
    ((continuous_const.add ((continuous_pow 2).div_const 4)).sqrt).sub (continuous_id.div_const 2)
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using ht

private lemma tendsto_mul_log_eig_nhdsGT_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) + 1 / 2))
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun ε : ℝ ↦ ε * Real.log (ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) + 1 / 2)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ε * Real.log (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2) - ε * Real.log ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hs_pos : 0 < Real.sqrt (lam + ε ^ 2 / 4) + ε / 2 :=
      add_pos (Real.sqrt_pos.2 (by positivity)) (half_pos hε)
    have heq : ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) + 1 / 2 =
        (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2) / ε := by field_simp [hε.ne']
    rw [heq, Real.log_div hs_pos.ne' hε.ne', mul_sub]
  rw [tendsto_congr' hev]
  have hcont1 : Continuous fun ε : ℝ ↦ ε * Real.log (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2) := by
    refine continuous_id.mul (Continuous.log ?_ ?_)
    · exact ((continuous_const.add ((continuous_pow 2).div_const 4)).sqrt).add
        (continuous_id.div_const 2)
    · intro ε
      have hsq : Real.sqrt (lam + ε ^ 2 / 4) > |ε| / 2 := by
        have hlt : (|ε| / 2) ^ 2 < lam + ε ^ 2 / 4 := by
          rw [div_pow, sq_abs]; linarith
        calc |ε| / 2 = Real.sqrt ((|ε| / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ < Real.sqrt (lam + ε ^ 2 / 4) := Real.sqrt_lt_sqrt (by positivity) hlt
      linarith [neg_abs_le ε]
  have ht1 : Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht2 : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using ht1.sub ht2

/-- **Exact `ε → 0⁺` recovery of the Bures–Wasserstein covariance distance**: for `A, B ≻ 0`,
`gaussianEntropicBures ε A B → TauCeti.gaussianWassersteinSq 0 0 A B` as `ε → 0⁺`. -/
theorem gaussianEntropicBures_zeroReg_limit {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun ε : ℝ ↦ MeasureTheory.gaussianEntropicBures ε A B)
      (𝓝[>] 0) (𝓝 (TauCeti.gaussianWassersteinSq 0 0 A B)) := by
  set X := CFC.sqrt A * B * CFC.sqrt A
  have hX : X.PosDef := posDef_conj_aux (posDef_cfc_sqrt_aux hA) hB
  set u := hX.isHermitian.eigenvectorUnitary
  set lam := hX.isHermitian.eigenvalues
  have htrX : (CFC.sqrt X).trace = ∑ i : ι, Real.sqrt (lam i) := by
    have hspec : X = (u : Matrix ι ι ℝ) * Matrix.diagonal lam * star (u : Matrix ι ι ℝ) := by
      simpa [u, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def]
        using hX.isHermitian.spectral_theorem
    rw [hspec, cfc_sqrt_unitary_conj_diagonal u (fun i ↦ (hX.eigenvalues_pos i).le),
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, star_mul_unitary_eq_one u, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hev : (fun ε : ℝ ↦ MeasureTheory.gaussianEntropicBures ε A B) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ A.trace + B.trace -
        2 * ∑ i : ι, (Real.sqrt (lam i + ε ^ 2 / 4) - ε / 2) +
        ε * ∑ i : ι, Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact gaussianEntropicBures_eq_sum_eigenvalues hA hB hε
  rw [tendsto_congr' hev, TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add, htrX]
  have ht_sum1 : Tendsto (fun ε : ℝ ↦ ∑ i : ι, (Real.sqrt (lam i + ε ^ 2 / 4) - ε / 2))
      (𝓝[>] 0) (𝓝 (∑ i : ι, Real.sqrt (lam i))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_sqrt_add_sq_div_four_sub_half (lam i)
  have ht_sum2 : Tendsto
      (fun ε : ℝ ↦ ∑ i : ι, ε * Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_mul_log_eig_nhdsGT_zero (hX.eigenvalues_pos i)
  have ht_sum2' : Tendsto
      (fun ε : ℝ ↦ ε * ∑ i : ι, Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Finset.mul_sum] using ht_sum2
  simpa using ((tendsto_const_nhds.sub (ht_sum1.const_mul 2)).add ht_sum2')

/-- **Zero-regularization recovery of the full quadratic Gaussian Wasserstein cost**:
`(entropicTransportCost c ε N(a, A) N(b, B)).toReal → (1/2) * gaussianWassersteinSq a b A B` as
`ε → 0⁺`. -/
theorem entropicTransportCost_gaussian_tendsto_zeroReg (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun ε : ℝ≥0 ↦ (TauCeti.entropicTransportCost
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
        ε (multivariateGaussian a A) (multivariateGaussian b B)).toReal)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * TauCeti.gaussianWassersteinSq a b A B)) := by
  have hev : (fun ε : ℝ≥0 ↦ (TauCeti.entropicTransportCost
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
      ε (multivariateGaussian a A) (multivariateGaussian b B)).toReal) =ᶠ[𝓝[>] (0 : ℝ≥0)]
      fun ε : ℝ≥0 ↦ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
        (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A B := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε0 : ε ≠ 0 := hε.ne'
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
        (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A B :=
      add_nonneg (by positivity) (mul_nonneg (by norm_num)
        (MeasureTheory.gaussianEntropicBures_nonneg hA hB (NNReal.coe_pos.2 hε)))
    rw [MeasureTheory.entropicTransportCost_half_norm_sub_sq_multivariateGaussian a b hA hB hε0,
      ENNReal.toReal_ofReal hnn]
  have hcoe : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (NNReal.continuous_coe.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun _ h ↦ NNReal.coe_pos.2 h)
  have hlim := (gaussianEntropicBures_zeroReg_limit hA hB).comp hcoe
  have hW : (1 / 2 : ℝ) * TauCeti.gaussianWassersteinSq a b A B =
      (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * TauCeti.gaussianWassersteinSq 0 0 A B := by
    simp only [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_add]
    ring
  rw [tendsto_congr' hev, hW]
  exact tendsto_const_nhds.add (hlim.const_mul (1 / 2 : ℝ))

private lemma tendsto_sqrt_add_sq_div_four_sub_half_atTop (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ Real.sqrt (lam + ε ^ 2 / 4) - ε / 2) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_atTop.2 ⟨1, fun ε hε ↦ ?_⟩)
    (eventually_atTop.2 ⟨1, fun ε hε ↦ ?_⟩)
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun ε : ℝ ↦ lam / ε) atTop (𝓝 0))
  · have hε0 : 0 ≤ ε := by linarith
    have hsq : (ε / 2) ^ 2 ≤ lam + ε ^ 2 / 4 := by rw [div_pow]; linarith
    have hle : ε / 2 ≤ Real.sqrt (lam + ε ^ 2 / 4) := by
      calc ε / 2 = Real.sqrt ((ε / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (lam + ε ^ 2 / 4) := Real.sqrt_le_sqrt hsq
    linarith
  · have hε0 : 0 < ε := by linarith
    have hsq : (ε / 2) ^ 2 ≤ lam + ε ^ 2 / 4 := by rw [div_pow]; linarith
    have hle : ε / 2 ≤ Real.sqrt (lam + ε ^ 2 / 4) := by
      calc ε / 2 = Real.sqrt ((ε / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (lam + ε ^ 2 / 4) := Real.sqrt_le_sqrt hsq
    have hsum : ε ≤ Real.sqrt (lam + ε ^ 2 / 4) + ε / 2 := by linarith
    have hsum_pos : 0 < Real.sqrt (lam + ε ^ 2 / 4) + ε / 2 := by linarith
    have hprod : (Real.sqrt (lam + ε ^ 2 / 4) - ε / 2) *
        (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2) = lam := by
      calc (Real.sqrt (lam + ε ^ 2 / 4) - ε / 2) * (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2)
          = Real.sqrt (lam + ε ^ 2 / 4) ^ 2 - (ε / 2) ^ 2 := by ring
        _ = (lam + ε ^ 2 / 4) - ε ^ 2 / 4 := by
          rw [Real.sq_sqrt (by positivity), div_pow]; ring
        _ = lam := by ring
    calc Real.sqrt (lam + ε ^ 2 / 4) - ε / 2
        = lam / (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2) :=
          eq_div_of_mul_eq hsum_pos.ne' hprod
      _ ≤ lam / ε := div_le_div_of_nonneg_left hlam.le hε0 hsum

private lemma tendsto_mul_log_eig_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) + 1 / 2))
      atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_atTop.2 ⟨1, fun ε hε ↦ ?_⟩)
    (eventually_atTop.2 ⟨1, fun ε hε ↦ ?_⟩)
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun ε : ℝ ↦ lam / ε) atTop (𝓝 0))
  · have hε0 : 0 < ε := by linarith
    have hsq : (ε / 2) ^ 2 ≤ lam + ε ^ 2 / 4 := by rw [div_pow]; linarith
    have hle : ε / 2 ≤ Real.sqrt (lam + ε ^ 2 / 4) := by
      calc ε / 2 = Real.sqrt ((ε / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (lam + ε ^ 2 / 4) := Real.sqrt_le_sqrt hsq
    have h1 : 1 ≤ ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) + 1 / 2 := by
      have : 1 / 2 ≤ ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) := by
        calc 1 / 2 = ε⁻¹ * (ε / 2) := by field_simp [hε0.ne']
          _ ≤ ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hε0.le)
      linarith
    exact mul_nonneg hε0.le (Real.log_nonneg h1)
  · have hε0 : 0 < ε := by linarith
    have hsq : (ε / 2) ^ 2 ≤ lam + ε ^ 2 / 4 := by rw [div_pow]; linarith
    have hle : ε / 2 ≤ Real.sqrt (lam + ε ^ 2 / 4) := by
      calc ε / 2 = Real.sqrt ((ε / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (lam + ε ^ 2 / 4) := Real.sqrt_le_sqrt hsq
    have hpos : 0 < ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) + 1 / 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hdiff : ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) + 1 / 2 - 1 =
        ε⁻¹ * (Real.sqrt (lam + ε ^ 2 / 4) - ε / 2) := by field_simp [hε0.ne']; ring
    have hbound : Real.sqrt (lam + ε ^ 2 / 4) - ε / 2 ≤ lam / ε := by
      have hsum : ε ≤ Real.sqrt (lam + ε ^ 2 / 4) + ε / 2 := by linarith
      have hprod : (Real.sqrt (lam + ε ^ 2 / 4) - ε / 2) *
          (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2) = lam := by
        calc (Real.sqrt (lam + ε ^ 2 / 4) - ε / 2) * (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2)
            = Real.sqrt (lam + ε ^ 2 / 4) ^ 2 - (ε / 2) ^ 2 := by ring
          _ = (lam + ε ^ 2 / 4) - ε ^ 2 / 4 := by
            rw [Real.sq_sqrt (by positivity), div_pow]; ring
          _ = lam := by ring
      calc Real.sqrt (lam + ε ^ 2 / 4) - ε / 2
          = lam / (Real.sqrt (lam + ε ^ 2 / 4) + ε / 2) :=
            eq_div_of_mul_eq (by linarith) hprod
        _ ≤ lam / ε := div_le_div_of_nonneg_left hlam.le hε0 hsum
    calc ε * Real.log (ε⁻¹ * Real.sqrt (lam + ε ^ 2 / 4) + 1 / 2)
        ≤ ε * (ε⁻¹ * (Real.sqrt (lam + ε ^ 2 / 4) - ε / 2)) := by
          rw [← hdiff]; exact mul_le_mul_of_nonneg_left hlog hε0.le
      _ = Real.sqrt (lam + ε ^ 2 / 4) - ε / 2 := by
          rw [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul]
      _ ≤ lam / ε := hbound

/-- **Independent-product cross-covariance limit (`ε → ∞`)**: for `A, B ≻ 0`, every entry of
`gaussianEntropicCrossCov ε A B` converges to `0` as `ε → ∞`. -/
theorem gaussianEntropicCrossCov_tendsto_atTop_zero {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (i j : ι) :
    Tendsto (fun ε : ℝ ↦ MeasureTheory.gaussianEntropicCrossCov ε A B i j) atTop (𝓝 0) := by
  set X := CFC.sqrt A * B * CFC.sqrt A
  have hX : X.PosDef := posDef_conj_aux (posDef_cfc_sqrt_aux hA) hB
  set u := hX.isHermitian.eigenvectorUnitary
  set lam := hX.isHermitian.eigenvalues
  set L : Matrix ι ι ℝ := CFC.sqrt A * (u : Matrix ι ι ℝ)
  set R : Matrix ι ι ℝ := star (u : Matrix ι ι ℝ) * (CFC.sqrt A)⁻¹
  have hS := posDef_cfc_sqrt_aux hA
  have hSinv : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')
  have hLMR : ∀ ε : ℝ, MeasureTheory.gaussianEntropicCrossCov ε A B =
      L * Matrix.diagonal (fun k ↦ Real.sqrt (lam k + ε ^ 2 / 4) - ε / 2) * R := by
    intro ε
    have hdiag : Matrix.diagonal (fun k ↦ Real.sqrt (lam k + ε ^ 2 / 4) - ε / 2) =
        Matrix.diagonal (fun k ↦ Real.sqrt (lam k + ε ^ 2 / 4)) -
          (ε / 2 : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext p q; by_cases hpq : p = q <;> simp [hpq]
    have h1 : L * ((ε / 2 : ℝ) • (1 : Matrix ι ι ℝ)) * R = (ε / 2 : ℝ) • (1 : Matrix ι ι ℝ) := by
      simp only [L, R, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u : Matrix ι ι ℝ) (star (u : Matrix ι ι ℝ)),
        unitary_mul_star_eq_one u, Matrix.one_mul, hSinv]
    rw [MeasureTheory.gaussianEntropicCrossCov_def, sqrt_conj_add_smul_one hX ε, hdiag,
      Matrix.mul_sub, Matrix.sub_mul, h1]
    simp only [L, R, u, lam, X, Matrix.mul_assoc]
  have hentry : ∀ ε : ℝ, MeasureTheory.gaussianEntropicCrossCov ε A B i j =
      ∑ k : ι, L i k * (Real.sqrt (lam k + ε ^ 2 / 4) - ε / 2) * R k j := by
    intro ε
    rw [hLMR ε, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp
  simp_rw [hentry]
  have hsum := tendsto_finsetSum Finset.univ fun k _ ↦
    ((tendsto_const_nhds.mul (tendsto_sqrt_add_sq_div_four_sub_half_atTop (lam k)
      (hX.eigenvalues_pos k))).mul tendsto_const_nhds :
      Tendsto (fun ε : ℝ ↦ L i k * (Real.sqrt (lam k + ε ^ 2 / 4) - ε / 2) * R k j)
        atTop (𝓝 (L i k * 0 * R k j)))
  simpa using hsum

/-- **Independent-product Bures limit (`ε → ∞`)**: `gaussianEntropicBures ε A B → A.trace + B.trace`
as `ε → ∞`. -/
theorem gaussianEntropicBures_tendsto_atTop {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun ε : ℝ ↦ MeasureTheory.gaussianEntropicBures ε A B)
      atTop (𝓝 (A.trace + B.trace)) := by
  set X := CFC.sqrt A * B * CFC.sqrt A
  have hX : X.PosDef := posDef_conj_aux (posDef_cfc_sqrt_aux hA) hB
  set lam := hX.isHermitian.eigenvalues
  have hev : (fun ε : ℝ ↦ MeasureTheory.gaussianEntropicBures ε A B) =ᶠ[atTop]
      fun ε : ℝ ↦ A.trace + B.trace -
        2 * ∑ i : ι, (Real.sqrt (lam i + ε ^ 2 / 4) - ε / 2) +
        ε * ∑ i : ι, Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    exact gaussianEntropicBures_eq_sum_eigenvalues hA hB hε
  rw [tendsto_congr' hev]
  have ht_sum1 : Tendsto (fun ε : ℝ ↦ ∑ i : ι, (Real.sqrt (lam i + ε ^ 2 / 4) - ε / 2))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_sqrt_add_sq_div_four_sub_half_atTop (lam i) (hX.eigenvalues_pos i)
  have ht_sum2 : Tendsto
      (fun ε : ℝ ↦ ∑ i : ι, ε * Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_mul_log_eig_atTop (hX.eigenvalues_pos i)
  have ht_sum2' : Tendsto
      (fun ε : ℝ ↦ ε * ∑ i : ι, Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2))
      atTop (𝓝 0) := by
    simpa only [Finset.mul_sum] using ht_sum2
  simpa using ((tendsto_const_nhds.sub (ht_sum1.const_mul 2)).add ht_sum2')

/-- **Independent-product mutual-information limit (`ε → ∞`)**: the relative entropy
`klDiv (gaussianEntropicPlan ε a b A B)`
`((multivariateGaussian a A).prod (multivariateGaussian b B))` converges to `0` as `ε → ∞`. -/
theorem klDiv_gaussianEntropicPlan_prod_tendsto_atTop (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun ε : ℝ ↦ klDiv (MeasureTheory.gaussianEntropicPlan ε a b A B)
        ((multivariateGaussian a A).prod (multivariateGaussian b B)))
      atTop (𝓝 0) := by
  set X := CFC.sqrt A * B * CFC.sqrt A
  have hX : X.PosDef := posDef_conj_aux (posDef_cfc_sqrt_aux hA) hB
  set lam := hX.isHermitian.eigenvalues
  have hev : (fun ε : ℝ ↦ klDiv (MeasureTheory.gaussianEntropicPlan ε a b A B)
      ((multivariateGaussian a A).prod (multivariateGaussian b B))) =ᶠ[atTop]
      fun ε : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) *
        ∑ i : ι, Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    rw [MeasureTheory.klDiv_gaussianEntropicPlan_prod a b hA hB hε,
      det_smul_gaussianEntropicCrossCov_add_one_eq_prod_eigenvalues hA hB hε]
    have hpos : ∀ i : ι, 0 < ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2 := fun i ↦ by
      have hs : 0 < Real.sqrt (lam i + ε ^ 2 / 4) :=
        Real.sqrt_pos.2 (add_pos (hX.eigenvalues_pos i) (by positivity))
      positivity
    rw [Real.log_prod (fun i _ ↦ (hpos i).ne')]
  have hlog_lim : ∀ i : ι,
      Tendsto (fun ε : ℝ ↦ Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2))
        atTop (𝓝 0) := by
    intro i
    have hdiv : Tendsto (fun ε : ℝ ↦ ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2)
        atTop (𝓝 1) := by
      have hev_i : (fun ε : ℝ ↦ ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2) =ᶠ[atTop]
          fun ε : ℝ ↦ Real.sqrt (lam i / ε ^ 2 + 1 / 4) + 1 / 2 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
        have hε2 : (ε⁻¹) ^ 2 * (lam i + ε ^ 2 / 4) = lam i / ε ^ 2 + 1 / 4 := by
          field_simp [hε.ne']
        calc ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2
            = Real.sqrt ((ε⁻¹) ^ 2) * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2 := by
              rw [Real.sqrt_sq (inv_nonneg.2 hε.le)]
          _ = Real.sqrt ((ε⁻¹) ^ 2 * (lam i + ε ^ 2 / 4)) + 1 / 2 := by
              rw [← Real.sqrt_mul (sq_nonneg _)]
          _ = Real.sqrt (lam i / ε ^ 2 + 1 / 4) + 1 / 2 := by rw [hε2]
      rw [tendsto_congr' hev_i]
      have hsq : Tendsto (fun ε : ℝ ↦ lam i / ε ^ 2 + 1 / 4) atTop (𝓝 (0 + 1 / 4)) :=
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).add tendsto_const_nhds
      have hsr : Tendsto (fun ε : ℝ ↦ Real.sqrt (lam i / ε ^ 2 + 1 / 4) + 1 / 2) atTop
          (𝓝 (Real.sqrt (1 / 4) + 1 / 2)) :=
        ((Real.continuous_sqrt.tendsto _).comp (by simpa using hsq)).add tendsto_const_nhds
      have h14 : Real.sqrt (1 / 4 : ℝ) + 1 / 2 = 1 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      rwa [h14] at hsr
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
  have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ hlog_lim i
  have hmul : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) *
      ∑ i : ι, Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2)) atTop (𝓝 0) := by
    simpa using hsum.const_mul (1 / 2 : ℝ)
  have hof : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) *
      ∑ i : ι, Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2)))
      atTop (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp hmul
  rw [ENNReal.ofReal_zero] at hof
  exact hof.congr' hev.symm

/-- **Total variation convergence to the independent product coupling (`ε → ∞`)**: via Pinsker's
inequality, `gaussianEntropicPlan ε a b A B` converges in total variation (`MeasureTheory.etvDist`)
to `N(a, A) ⊗ N(b, B)` as `ε → ∞`. -/
theorem etvDist_gaussianEntropicPlan_prod_tendsto_atTop (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun ε : ℝ ↦ MeasureTheory.etvDist (MeasureTheory.gaussianEntropicPlan ε a b A B)
        ((multivariateGaussian a A).prod (multivariateGaussian b B)))
      atTop (𝓝 0) := by
  have hmul0 : Tendsto (fun ε : ℝ ↦ (2 : ℝ≥0∞) * klDiv
      (MeasureTheory.gaussianEntropicPlan ε a b A B)
      ((multivariateGaussian a A).prod (multivariateGaussian b B))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul
      (klDiv_gaussianEntropicPlan_prod_tendsto_atTop a b hA hB)
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    simpa only [mul_zero] using h
  have hsq : Tendsto (fun ε : ℝ ↦ MeasureTheory.etvDist
      (MeasureTheory.gaussianEntropicPlan ε a b A B)
      ((multivariateGaussian a A).prod (multivariateGaussian b B)) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
      (fun _ ↦ zero_le) (fun _ ↦ TauCeti.etvDist_sq_le_two_mul_klDiv)
  have hsqrt := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)).comp hsq
  have hz0 : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  have heq : (fun ε : ℝ ↦ (MeasureTheory.etvDist
      (MeasureTheory.gaussianEntropicPlan ε a b A B)
      ((multivariateGaussian a A).prod (multivariateGaussian b B)) ^ 2) ^ (1 / 2 : ℝ)) =
      fun ε : ℝ ↦ MeasureTheory.etvDist (MeasureTheory.gaussianEntropicPlan ε a b A B)
        ((multivariateGaussian a A).prod (multivariateGaussian b B)) := by
    ext ε
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  have hsqrt' : Tendsto (fun ε : ℝ ↦ (MeasureTheory.etvDist
      (MeasureTheory.gaussianEntropicPlan ε a b A B)
      ((multivariateGaussian a A).prod (multivariateGaussian b B)) ^ 2) ^ (1 / 2 : ℝ))
      atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) := hsqrt
  rwa [heq, hz0] at hsqrt'

/-- **Independent-product quadratic cost limit (`ε → ∞`)**:
`(entropicTransportCost c ε N(a, A) N(b, B)).toReal → (1/2) * (‖a - b‖² + tr(A) + tr(B))`. -/
theorem entropicTransportCost_gaussian_tendsto_atTop (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun ε : ℝ≥0 ↦ (TauCeti.entropicTransportCost
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
        ε (multivariateGaussian a A) (multivariateGaussian b B)).toReal)
      atTop (𝓝 ((1 / 2 : ℝ) * (‖a - b‖ ^ 2 + A.trace + B.trace))) := by
  have hev : (fun ε : ℝ≥0 ↦ (TauCeti.entropicTransportCost
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
      ε (multivariateGaussian a A) (multivariateGaussian b B)).toReal) =ᶠ[atTop]
      fun ε : ℝ≥0 ↦ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
        (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A B := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with ε hε
    have hε0 : ε ≠ 0 := hε.ne'
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
        (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A B :=
      add_nonneg (by positivity) (mul_nonneg (by norm_num)
        (MeasureTheory.gaussianEntropicBures_nonneg hA hB (NNReal.coe_pos.2 hε)))
    rw [MeasureTheory.entropicTransportCost_half_norm_sub_sq_multivariateGaussian a b hA hB hε0,
      ENNReal.toReal_ofReal hnn]
  have hcoe : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨⟨max b 0, le_max_right b 0⟩, fun x hx ↦
      (le_max_left b 0).trans (NNReal.coe_le_coe.2 hx)⟩
  have hlim := (gaussianEntropicBures_tendsto_atTop hA hB).comp hcoe
  have htarget : (1 / 2 : ℝ) * (‖a - b‖ ^ 2 + A.trace + B.trace) =
      (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * (A.trace + B.trace) := by ring
  rw [tendsto_congr' hev, htarget]
  exact tendsto_const_nhds.add (hlim.const_mul (1 / 2 : ℝ))

end AsymptoticLimits

/-! ### 4. Debiased Gaussian Sinkhorn Divergence and Interpolation Limits -/

section DebiasedSinkhorn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Debiased entropic Bures covariance functional
`B_ε(A, B) - (1/2) B_ε(A, A) - (1/2) B_ε(B, B)`. -/
@[expose] def gaussianEntropicBuresDebiased (ε : ℝ) (A B : Matrix ι ι ℝ) : ℝ :=
  MeasureTheory.gaussianEntropicBures ε A B -
    (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε A A -
    (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε B B

/-- Definitional unfolding of `gaussianEntropicBuresDebiased`. -/
theorem gaussianEntropicBuresDebiased_def (ε : ℝ) (A B : Matrix ι ι ℝ) :
    gaussianEntropicBuresDebiased ε A B = MeasureTheory.gaussianEntropicBures ε A B -
      (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε A A -
      (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures ε B B := rfl

/-- Exact closed-form Sinkhorn divergence between nondegenerate multivariate Gaussians at
positive temperature `ε ≠ 0`. -/
theorem sinkhornDivergence_multivariateGaussian_eq (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ≥0} (hε : ε ≠ 0) :
    TauCeti.sinkhornDivergence (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
      ε (multivariateGaussian a A) (multivariateGaussian b B) =
      (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * gaussianEntropicBuresDebiased ε A B := by
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have hnnAB : 0 ≤ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
      (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A B :=
    add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (MeasureTheory.gaussianEntropicBures_nonneg hA hB hε_pos))
  have hnnAA : 0 ≤ (1 / 2 : ℝ) * ‖a - a‖ ^ 2 +
      (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A A :=
    add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (MeasureTheory.gaussianEntropicBures_nonneg hA hA hε_pos))
  have hnnBB : 0 ≤ (1 / 2 : ℝ) * ‖b - b‖ ^ 2 +
      (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) B B :=
    add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (MeasureTheory.gaussianEntropicBures_nonneg hB hB hε_pos))
  rw [TauCeti.sinkhornDivergence_def,
    MeasureTheory.entropicTransportCost_half_norm_sub_sq_multivariateGaussian a b hA hB hε,
    MeasureTheory.entropicTransportCost_half_norm_sub_sq_multivariateGaussian a a hA hA hε,
    MeasureTheory.entropicTransportCost_half_norm_sub_sq_multivariateGaussian b b hB hB hε,
    ENNReal.toReal_ofReal hnnAB, ENNReal.toReal_ofReal hnnAA, ENNReal.toReal_ofReal hnnBB,
    gaussianEntropicBuresDebiased_def]
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
  ring

/-- **Self-debiasing vanishing**: both `gaussianEntropicBuresDebiased ε A A` and the Gaussian
`TauCeti.sinkhornDivergence` between identical Gaussians vanish identically. -/
theorem gaussianEntropicBures_selfDebiased_zero (a : EuclideanSpace ℝ ι)
    (A : Matrix ι ι ℝ) (ε : ℝ≥0) :
    gaussianEntropicBuresDebiased (ε : ℝ) A A = 0 ∧
      TauCeti.sinkhornDivergence (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
        ε (multivariateGaussian a A) (multivariateGaussian a A) = 0 := by
  refine ⟨?_, TauCeti.sinkhornDivergence_self _ ε _⟩
  rw [gaussianEntropicBuresDebiased_def]
  ring

/-- **Strict positivity of entropic Bures self-bias**: for nonempty index type `ι`, `A ≻ 0`, and
`ε > 0`, `0 < gaussianEntropicBures ε A A`, showing why debiasing is essential. -/
theorem gaussianEntropicBures_self_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {ε : ℝ} (hε : 0 < ε) : 0 < MeasureTheory.gaussianEntropicBures ε A A := by
  set X := CFC.sqrt A * A * CFC.sqrt A
  have hX : X.PosDef := posDef_conj_aux (posDef_cfc_sqrt_aux hA) hA
  set lam := hX.isHermitian.eigenvalues
  have hX_eq : X = A * A := by
    have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    calc CFC.sqrt A * A * CFC.sqrt A
        = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt A) * CFC.sqrt A := by rw [hSS]
      _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A * CFC.sqrt A) := by simp only [Matrix.mul_assoc]
      _ = A * A := by rw [hSS]
  have hA_tr : A.trace = ∑ i : ι, Real.sqrt (lam i) := by
    have hsqrtX : CFC.sqrt X = A := by
      rw [hX_eq]
      exact (CFC.sqrt_eq_iff _ _ (hX_eq ▸ hX.posSemidef.nonneg) hA.posSemidef.nonneg).2 rfl
    set u := hX.isHermitian.eigenvectorUnitary
    have hspec : X = (u : Matrix ι ι ℝ) * Matrix.diagonal lam * star (u : Matrix ι ι ℝ) := by
      simpa [u, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def]
        using hX.isHermitian.spectral_theorem
    calc A.trace = (CFC.sqrt X).trace := by rw [hsqrtX]
      _ = ((u : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) *
            star (u : Matrix ι ι ℝ)).trace := by
          rw [hspec, cfc_sqrt_unitary_conj_diagonal u (fun i ↦ (hX.eigenvalues_pos i).le)]
      _ = ∑ i : ι, Real.sqrt (lam i) := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, star_mul_unitary_eq_one u,
            Matrix.one_mul, Matrix.trace_diagonal]
  rw [gaussianEntropicBures_eq_sum_eigenvalues hA hA hε, hA_tr]
  have hterm1 : ∑ i : ι, (Real.sqrt (lam i + ε ^ 2 / 4) - ε / 2) < ∑ i : ι, Real.sqrt (lam i) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨Classical.arbitrary ι, Finset.mem_univ _, ?_⟩
    · have hli := hX.eigenvalues_pos i
      have hsq : lam i + ε ^ 2 / 4 ≤ (Real.sqrt (lam i) + ε / 2) ^ 2 := by
        nlinarith [Real.sq_sqrt hli.le, Real.sqrt_pos.2 hli]
      have hsr : Real.sqrt (lam i + ε ^ 2 / 4) ≤ Real.sqrt (lam i) + ε / 2 := by
        calc Real.sqrt (lam i + ε ^ 2 / 4)
            ≤ Real.sqrt ((Real.sqrt (lam i) + ε / 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt (lam i) + ε / 2 := Real.sqrt_sq (by positivity)
      linarith
    · have hli := hX.eigenvalues_pos (Classical.arbitrary ι)
      have hsq : lam (Classical.arbitrary ι) + ε ^ 2 / 4 <
          (Real.sqrt (lam (Classical.arbitrary ι)) + ε / 2) ^ 2 := by
        nlinarith [Real.sq_sqrt hli.le, Real.sqrt_pos.2 hli]
      have hsr : Real.sqrt (lam (Classical.arbitrary ι) + ε ^ 2 / 4) <
          Real.sqrt (lam (Classical.arbitrary ι)) + ε / 2 := by
        calc Real.sqrt (lam (Classical.arbitrary ι) + ε ^ 2 / 4)
            < Real.sqrt ((Real.sqrt (lam (Classical.arbitrary ι)) + ε / 2) ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) hsq
          _ = Real.sqrt (lam (Classical.arbitrary ι)) + ε / 2 := Real.sqrt_sq (by positivity)
      linarith
  have hterm2 : 0 ≤ ∑ i : ι,
      Real.log (ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) + 1 / 2) := by
    refine Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_
    have hli := hX.eigenvalues_pos i
    have hsq : (ε / 2) ^ 2 ≤ lam i + ε ^ 2 / 4 := by rw [div_pow]; linarith
    have hle : ε / 2 ≤ Real.sqrt (lam i + ε ^ 2 / 4) := by
      calc ε / 2 = Real.sqrt ((ε / 2) ^ 2) := (Real.sqrt_sq (by linarith : 0 ≤ ε / 2)).symm
        _ ≤ Real.sqrt (lam i + ε ^ 2 / 4) := Real.sqrt_le_sqrt hsq
    have : 1 / 2 ≤ ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) := by
      calc 1 / 2 = ε⁻¹ * (ε / 2) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * Real.sqrt (lam i + ε ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hε.le)
    linarith
  nlinarith

private lemma gaussianWassersteinSq_self_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    TauCeti.gaussianWassersteinSq 0 0 A A = 0 := by
  have hSS : CFC.sqrt A * A * CFC.sqrt A = A * A := by
    have hS2 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    calc CFC.sqrt A * A * CFC.sqrt A
        = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt A) * CFC.sqrt A := by rw [hS2]
      _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A * CFC.sqrt A) := by simp only [Matrix.mul_assoc]
      _ = A * A := by rw [hS2]
  have hsqA : (CFC.sqrt A * A * CFC.sqrt A).PosSemidef := by
    rw [hSS]
    simpa only [Matrix.mul_one, hA.isHermitian.eq] using
      (Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef.mul_mul_conjTranspose_same A
  have hsqrt : CFC.sqrt (CFC.sqrt A * A * CFC.sqrt A) = A := by
    rw [hSS]
    exact (CFC.sqrt_eq_iff _ _ (hSS ▸ hsqA.nonneg) hA.posSemidef.nonneg).2 rfl
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    hsqrt]
  ring

/-- **Zero-regularization recovery of the Bures–Wasserstein distance by Gaussian Sinkhorn
divergence**: `sinkhornDivergence c ε N(a, A) N(b, B) → (1/2) gaussianWassersteinSq a b A B` as
`ε → 0⁺`. -/
theorem sinkhornDivergence_multivariateGaussian_zeroReg_limit (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun ε : ℝ≥0 ↦ TauCeti.sinkhornDivergence
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
        ε (multivariateGaussian a A) (multivariateGaussian b B))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * TauCeti.gaussianWassersteinSq a b A B)) := by
  have hev : (fun ε : ℝ≥0 ↦ TauCeti.sinkhornDivergence
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
      ε (multivariateGaussian a A) (multivariateGaussian b B)) =ᶠ[𝓝[>] (0 : ℝ≥0)]
      fun ε : ℝ≥0 ↦ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
        (1 / 2 : ℝ) * (MeasureTheory.gaussianEntropicBures (ε : ℝ) A B -
          (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A A -
          (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) B B) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact sinkhornDivergence_multivariateGaussian_eq a b hA hB hε.ne'
  have hcoe : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (NNReal.continuous_coe.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun _ h ↦ NNReal.coe_pos.2 h)
  have hAB := (gaussianEntropicBures_zeroReg_limit hA hB).comp hcoe
  have hAA := (gaussianEntropicBures_zeroReg_limit hA hA).comp hcoe
  have hBB := (gaussianEntropicBures_zeroReg_limit hB hB).comp hcoe
  have hlim_deb : Tendsto (fun ε : ℝ≥0 ↦
      MeasureTheory.gaussianEntropicBures (ε : ℝ) A B -
        (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A A -
        (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) B B)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (TauCeti.gaussianWassersteinSq 0 0 A B -
        (1 / 2 : ℝ) * TauCeti.gaussianWassersteinSq 0 0 A A -
        (1 / 2 : ℝ) * TauCeti.gaussianWassersteinSq 0 0 B B)) :=
    (hAB.sub (hAA.const_mul (1 / 2 : ℝ))).sub (hBB.const_mul (1 / 2 : ℝ))
  rw [gaussianWassersteinSq_self_posDef hA, gaussianWassersteinSq_self_posDef hB] at hlim_deb
  have htarget : (1 / 2 : ℝ) * TauCeti.gaussianWassersteinSq a b A B =
      (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * (TauCeti.gaussianWassersteinSq 0 0 A B -
        (1 / 2 : ℝ) * 0 - (1 / 2 : ℝ) * 0) := by
    simp only [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_add, mul_zero, sub_zero]
    ring
  rw [tendsto_congr' hev, htarget]
  exact tendsto_const_nhds.add (hlim_deb.const_mul (1 / 2 : ℝ))

/-- **Infinite-regularization limit of Gaussian Sinkhorn divergence (`ε → ∞`)**: as `ε → ∞`,
the covariance biases cancel completely, leaving `(1 / 2) * ‖a - b‖ ^ 2`. -/
theorem sinkhornDivergence_multivariateGaussian_tendsto_atTop (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun ε : ℝ≥0 ↦ TauCeti.sinkhornDivergence
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
        ε (multivariateGaussian a A) (multivariateGaussian b B))
      atTop (𝓝 ((1 / 2 : ℝ) * ‖a - b‖ ^ 2)) := by
  have hev : (fun ε : ℝ≥0 ↦ TauCeti.sinkhornDivergence
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
      ε (multivariateGaussian a A) (multivariateGaussian b B)) =ᶠ[atTop]
      fun ε : ℝ≥0 ↦ (1 / 2 : ℝ) * ‖a - b‖ ^ 2 +
        (1 / 2 : ℝ) * (MeasureTheory.gaussianEntropicBures (ε : ℝ) A B -
          (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A A -
          (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) B B) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with ε hε
    exact sinkhornDivergence_multivariateGaussian_eq a b hA hB hε.ne'
  have hcoe : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨⟨max b 0, le_max_right b 0⟩, fun x hx ↦
      (le_max_left b 0).trans (NNReal.coe_le_coe.2 hx)⟩
  have hAB := (gaussianEntropicBures_tendsto_atTop hA hB).comp hcoe
  have hAA := (gaussianEntropicBures_tendsto_atTop hA hA).comp hcoe
  have hBB := (gaussianEntropicBures_tendsto_atTop hB hB).comp hcoe
  have hlim_deb : Tendsto (fun ε : ℝ≥0 ↦
      MeasureTheory.gaussianEntropicBures (ε : ℝ) A B -
        (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) A A -
        (1 / 2 : ℝ) * MeasureTheory.gaussianEntropicBures (ε : ℝ) B B)
      atTop (𝓝 ((A.trace + B.trace) - (1 / 2 : ℝ) * (A.trace + A.trace) -
        (1 / 2 : ℝ) * (B.trace + B.trace))) :=
    (hAB.sub (hAA.const_mul (1 / 2 : ℝ))).sub (hBB.const_mul (1 / 2 : ℝ))
  have hzero : (A.trace + B.trace) - (1 / 2 : ℝ) * (A.trace + A.trace) -
      (1 / 2 : ℝ) * (B.trace + B.trace) = 0 := by ring
  rw [hzero] at hlim_deb
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.add (hlim_deb.const_mul (1 / 2 : ℝ))

end DebiasedSinkhorn

/-! ### 5. Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete anisotropic `Fin 2` witness certifying `gaussianEntropicCov_symm_posDef`, exact
`TauCeti.entropicDualValue` attainment (`6 + log 3`), `gaussianEntropicBures_selfDebiased_zero`,
and strict self-bias positivity `0 < gaussianEntropicBures 2 A A`. -/
theorem gaussianBuresSchrodinger_finTwo_witness :
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    let c : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)
    (MeasureTheory.gaussianEntropicCov 2 A B).IsSymm ∧
      (MeasureTheory.gaussianEntropicCov 2 A B).PosDef ∧
      TauCeti.entropicDualValue c 2 (multivariateGaussian a A) (multivariateGaussian b B)
        (MeasureTheory.gaussianEntropicPotentialFst 2 a b A B)
        (MeasureTheory.gaussianEntropicPotentialSnd 2 a b A B) = 6 + Real.log 3 ∧
      gaussianEntropicBuresDebiased 2 A A = 0 ∧
      0 < MeasureTheory.gaussianEntropicBures 2 A A := by
  intro a b A B c
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hcov := gaussianEntropicCov_symm_posDef hA hB (ε := 2) zero_lt_two
  obtain ⟨_, hdual_cost⟩ := entropicDualValue_gaussianEntropicPotentials a b hA hB (ε := 2)
    (by norm_num)
  have hwit := MeasureTheory.entropicTransportCost_multivariateGaussian_fin_two_witness
  have hdual_val : TauCeti.entropicDualValue c 2 (multivariateGaussian a A)
      (multivariateGaussian b B) (MeasureTheory.gaussianEntropicPotentialFst 2 a b A B)
      (MeasureTheory.gaussianEntropicPotentialSnd 2 a b A B) = 6 + Real.log 3 := by
    dsimp only [c]
    simpa only [NNReal.coe_ofNat] using hdual_cost.trans
      (by rw [hwit.2.2.2.2, ENNReal.toReal_ofReal (by positivity)])
  have hself := (gaussianEntropicBures_selfDebiased_zero a A 2).1
  have hpos := gaussianEntropicBures_self_pos hA zero_lt_two
  exact ⟨hcov.1, hcov.2, hdual_val, hself, hpos⟩

end Witness

end Optimization.EntropicGibbsPushforwardInterop
