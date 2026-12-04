/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.DynkinSemigroup
public import PaperLib.Probability.HypoellipticDiffusion.GaussianDensity
public import PaperLib.Probability.HypoellipticDiffusion.StationaryExistence
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckPDE
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Explicit Gaussian Stationary NESS and Affine Ornstein–Uhlenbeck Uniqueness

This module develops coordinate affine-chain calculus, homogeneous Gaussian reference moments,
general stationary affine Ornstein–Uhlenbeck measure existence and characteristic-function
uniqueness, and the instantiation to boundary-driven Langevin–Hamiltonian diffusions at zero bulk
noise ($\gamma = 0$).

## Main declarations

- `PaperLib.ProbabilityTheory.coordPartial_comp_affineFwd`,
  `PaperLib.ProbabilityTheory.coordPartial_comm`: affine coordinate chain rule and $C^2$ Schwarz
  symmetry for `coordPartial`.
- `PaperLib.ProbabilityTheory.integral_mul_eval_gaussianRefMeasure`,
  `PaperLib.ProbabilityTheory.integral_linear_sq_gaussianRefMeasure`,
  `PaperLib.ProbabilityTheory.integral_linear_gaussianRefMeasure`,
  `PaperLib.ProbabilityTheory.fisher_moment_identity`: homogeneous Gaussian reference moments and
  score-difference second-moment identity.
- `PaperLib.ProbabilityTheory.integral_affineGenerator_gaussian_eq_zero`,
  `PaperLib.ProbabilityTheory.exp_flow_tendsto_zero`,
  `PaperLib.ProbabilityTheory.charFun_affineGenerator_identity`,
  `PaperLib.ProbabilityTheory.charFun_eq_explicit_of_affineGenerator_stationary`,
  `PaperLib.ProbabilityTheory.eq_affineGaussian_of_affineGenerator_stationary`: general affine
  Ornstein–Uhlenbeck stationary Gaussian law and characteristic-function uniqueness.
- `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion` bridge & NESS theorems:
  `unscaledGeneratorAt_zero_eq_affineGenerator`, `integral_unscaledGeneratorAt_eq_zero_gaussian`,
  `isStationaryLangevinNESS_gaussian`, and `exists_unique_stationaryNESS_of_gamma_eq_zero`.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped ContDiff NNReal ENNReal

namespace PaperLib.ProbabilityTheory

private lemma hasPolynomialGrowth_eval {ι : Type*} [Fintype ι] (i : ι) :
    HasPolynomialGrowth (fun x : ι → ℝ ↦ x i) := by
  simpa using (hasPolynomialGrowth_const (1 : ℝ)).eval_mul i

private lemma hasPolynomialGrowth_div_const {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} (hf : HasPolynomialGrowth f) (c : ℝ) :
    HasPolynomialGrowth (fun x ↦ f x / c) := by
  simpa [div_eq_mul_inv, mul_comm] using hf.const_mul c⁻¹

private lemma coordPartial_eq_fderiv_single {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {x : ι → ℝ} (hF : DifferentiableAt ℝ F x) (i : ι) :
    coordPartial i F x = fderiv ℝ F x (Pi.single i 1) := by
  cases nonempty_fintype ι
  rw [coordPartial_apply, hF.lineDeriv_eq_fderiv]

private lemma coordPartial_coordPartial_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (a b : ι) (x : ι → ℝ) :
    coordPartial a (coordPartial b F) x =
      fderiv ℝ (fderiv ℝ F) x (Pi.single a 1) (Pi.single b 1) := by
  have heq : coordPartial b F =
      ⇑(ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)) ∘ fderiv ℝ F := funext fun y ↦ by
    rw [Function.comp_apply, coordPartial_eq_fderiv_single ((hF.differentiable (by simp)) y) b]
    rfl
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero) x
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)).hasFDerivAt.comp x
    hdf.hasFDerivAt
  rw [heq, coordPartial_eq_fderiv_single hcomp.differentiableAt a, hcomp.fderiv]
  rfl

private lemma differentiable_update {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    Differentiable ℝ (Function.update x i) :=
  differentiable_pi.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

section CoordinateCalculusAndGaussianMoments

/-- Chain rule for `coordPartial` composed with the affine map `affineFwd L m`. -/
theorem coordPartial_comp_affineFwd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (m : ι → ℝ) {H : (ι → ℝ) → ℝ} (hH : Differentiable ℝ H)
    (a : ι) (z : ι → ℝ) :
    coordPartial a (fun w ↦ H (affineFwd L m w)) z =
      ∑ j : ι, L j a * coordPartial j H (affineFwd L m z) := by
  have h2 : HasFDerivAt (affineFwd L m) L.mulVecLin.toContinuousLinearMap z := by
    have hfun : affineFwd L m = fun w ↦ L.mulVecLin.toContinuousLinearMap w + m := by
      ext w i; simp [affineFwd_apply]
    rw [hfun]
    simpa using (L.mulVecLin.toContinuousLinearMap.hasFDerivAt (x := z)).add
      (hasFDerivAt_const m z)
  have hcomp : HasFDerivAt (fun w ↦ H (affineFwd L m w))
      ((fderiv ℝ H (affineFwd L m z)).comp L.mulVecLin.toContinuousLinearMap) z :=
    (hH (affineFwd L m z)).hasFDerivAt.comp z h2
  rw [coordPartial_eq_fderiv_single hcomp.differentiableAt a, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one]
  have hcol : L.col a = ∑ j : ι, L j a • Pi.single j (1 : ℝ) := by
    ext k; simp [Matrix.col_apply, Pi.single_apply]
  rw [hcol, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← coordPartial_eq_fderiv_single (hH (affineFwd L m z)) j]

/-- Schwarz symmetry $\partial_i \partial_j F = \partial_j \partial_i F$ for `C²` functions
`F : (ι → ℝ) → ℝ`. -/
theorem coordPartial_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (i j : ι) (x : ι → ℝ) :
    coordPartial i (coordPartial j F) x = coordPartial j (coordPartial i F) x := by
  have hsym := (hF.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [coordPartial_coordPartial_eq_fderiv hF i j x, coordPartial_coordPartial_eq_fderiv hF j i x]
  exact hsym.eq (Pi.single i 1) (Pi.single j 1)

/-- Coordinate covariance $\int z_a z_b \, d\nu_T(z) = T \delta_{a,b}$ under
`gaussianRefMeasure`. -/
theorem integral_mul_eval_gaussianRefMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ≥0) (a b : ι) :
    ∫ z, z a * z b ∂(gaussianRefMeasure ι T) = if a = b then (T : ℝ) else 0 := by
  by_cases hab : a = b
  · subst hab
    simpa [sq] using integral_eval_sq_gaussianRefMeasure (ι := ι) T a
  · simp only [hab, ↓reduceIte]
    have hdiff : ∀ z : ι → ℝ, Differentiable ℝ (fun t : ℝ ↦ Function.update z a t b) := fun z ↦ by
      have : (fun t : ℝ ↦ Function.update z a t b) = fun _ ↦ z b :=
        funext fun t ↦ Function.update_of_ne (Ne.symm hab) t z
      rw [this]; exact differentiable_const _
    have hcp : coordPartial a (fun z : ι → ℝ ↦ z b) = fun _ ↦ 0 := funext fun z ↦ by
      rw [coordPartial_eq_deriv_update]
      have : (fun t : ℝ ↦ Function.update z a t b) = fun _ ↦ z b :=
        funext fun t ↦ Function.update_of_ne (Ne.symm hab) t z
      rw [this, deriv_const]
    have hi1 : Integrable (coordPartial a (fun z : ι → ℝ ↦ z b)) (gaussianRefMeasure ι T) := by
      rw [hcp]; exact integrable_const 0
    have hi2 : Integrable (fun z : ι → ℝ ↦ z a * z b) (gaussianRefMeasure ι T) :=
      integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
        ((continuous_apply a).mul (continuous_apply b))
        ((hasPolynomialGrowth_eval b).eval_mul a)
    have h := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure a T hdiff hi1 hi2
    rw [hcp, integral_zero, mul_zero] at h
    exact h

/-- Bilinear second moment $\int (u \cdot z)(v \cdot z) \, d\nu_T(z) = T (u \cdot v)$ under
`gaussianRefMeasure`. -/
theorem integral_linear_sq_gaussianRefMeasure {ι : Type*} [Fintype ι]
    (T : ℝ≥0) (u v : ι → ℝ) :
    ∫ z, (u ⬝ᵥ z) * (v ⬝ᵥ z) ∂(gaussianRefMeasure ι T) = (T : ℝ) * (u ⬝ᵥ v) := by
  classical
  have hexp : (fun z : ι → ℝ ↦ (u ⬝ᵥ z) * (v ⬝ᵥ z)) =
      fun z ↦ ∑ a : ι, ∑ b : ι, (u a * v b) * (z a * z b) := funext fun z ↦ by
    rw [dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hint : ∀ a b : ι, Integrable (fun z : ι → ℝ ↦ (u a * v b) * (z a * z b))
      (gaussianRefMeasure ι T) := fun a b ↦
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
      ((continuous_apply a).mul (continuous_apply b))
      ((hasPolynomialGrowth_eval b).eval_mul a)).const_mul _
  rw [hexp, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  trans ∑ a : ι, ∑ b : ι, (u a * v b) * (if a = b then (T : ℝ) else 0)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hint a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, integral_mul_eval_gaussianRefMeasure]
  · simp [dotProduct, Finset.mul_sum, mul_comm]

/-- Vanishing linear expectation $\int (u \cdot z) \, d\nu_T(z) = 0$ under `gaussianRefMeasure`. -/
theorem integral_linear_gaussianRefMeasure {ι : Type*} [Fintype ι] (T : ℝ≥0) (u : ι → ℝ) :
    ∫ z, u ⬝ᵥ z ∂(gaussianRefMeasure ι T) = 0 := by
  have hint : ∀ a : ι, Integrable (fun z : ι → ℝ ↦ u a * z a) (gaussianRefMeasure ι T) := fun a ↦
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
      (continuous_apply a) (hasPolynomialGrowth_eval a)).const_mul _
  simp only [dotProduct]
  rw [integral_finsetSum _ fun a _ ↦ hint a]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_const_mul, integral_eval_gaussianRefMeasure, mul_zero]

/-- Score-difference second moment identity for the affine Gaussian pushforward measure
`μ = Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)` relative to temperature `T ≠ 0`. -/
theorem fisher_moment_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L L_inv SigInv : Matrix ι ι ℝ} (hLinv_L : L_inv * L = 1)
    (hSigInv : SigInv = L_invᵀ * L_inv) (m : ι → ℝ) (i : ι) {T : ℝ≥0} (hT : T ≠ 0) :
    let μ := Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)
    ∫ x, (x i / (T : ℝ) - SigInv.mulVec (x - m) i) ^ 2 ∂μ =
      (∫ x, (x i) ^ 2 ∂μ) / (T : ℝ) ^ 2 - 2 / (T : ℝ) + SigInv i i := by
  intro μ
  have hdet : L.det ≠ 0 := fun h0 ↦ by
    have h := congrArg Matrix.det hLinv_L; simp [h0] at h
  have hL_inv_eq : L_inv = L⁻¹ := by
    calc L_inv = L_inv * (L * L⁻¹) := by
          rw [Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
      _ = (L_inv * L) * L⁻¹ := by rw [Matrix.mul_assoc]
      _ = L⁻¹ := by rw [hLinv_L, Matrix.one_mul]
  have hL_Linv : L * L_inv = 1 := by
    rw [hL_inv_eq, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hdet)]
  have hT0 : (T : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hT
  have hfwd : Continuous (affineFwd L m) := continuous_affineFwd L m
  have hcont1 :
      Continuous (fun x : ι → ℝ ↦ (x i / (T : ℝ) - SigInv.mulVec (x - m) i) ^ 2) :=
    (((continuous_apply i).div_const _).sub
      ((continuous_apply i).comp (SigInv.mulVecLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)))).pow 2
  have hcont2 : Continuous (fun x : ι → ℝ ↦ (x i) ^ 2) := (continuous_apply i).pow 2
  rw [integral_map hfwd.aemeasurable hcont1.aestronglyMeasurable,
    integral_map hfwd.aemeasurable hcont2.aestronglyMeasurable]
  have hsimp : ∀ z : ι → ℝ,
      SigInv.mulVec (affineFwd L m z - m) i = (L_invᵀ.mulVec z) i := fun z ↦ by
    simp only [affineFwd_apply, add_sub_cancel_right, hSigInv, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hLinv_L, Matrix.mul_one]
  simp_rw [hsimp]
  set u : ι → ℝ := L i
  set v : ι → ℝ := L_invᵀ i
  have hLz : ∀ z : ι → ℝ, affineFwd L m z i = u ⬝ᵥ z + m i := fun z ↦ rfl
  have hLvz : ∀ z : ι → ℝ, L_invᵀ.mulVec z i = v ⬝ᵥ z := fun z ↦ rfl
  simp_rw [hLz, hLvz]
  have hp_u : HasPolynomialGrowth (fun z : ι → ℝ ↦ u ⬝ᵥ z) := by
    simp only [dotProduct]
    exact HasPolynomialGrowth.finsetSum _ fun a _ ↦ (hasPolynomialGrowth_eval a).const_mul _
  have hp_v : HasPolynomialGrowth (fun z : ι → ℝ ↦ v ⬝ᵥ z) := by
    simp only [dotProduct]
    exact HasPolynomialGrowth.finsetSum _ fun a _ ↦ (hasPolynomialGrowth_eval a).const_mul _
  have hc_u : Continuous (fun z : ι → ℝ ↦ u ⬝ᵥ z) :=
    continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)
  have hc_v : Continuous (fun z : ι → ℝ ↦ v ⬝ᵥ z) :=
    continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)
  have hint_x2 : Integrable (fun z : ι → ℝ ↦ ((u ⬝ᵥ z + m i) ^ 2) / (T : ℝ) ^ 2)
      (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (((hc_u.add continuous_const).pow 2).div_const _)
      (hasPolynomialGrowth_div_const ((hp_u.add (hasPolynomialGrowth_const _)).sq) _)
  have hint_cross : Integrable (fun z : ι → ℝ ↦ (2 / (T : ℝ)) * ((u ⬝ᵥ z + m i) * (v ⬝ᵥ z)))
      (gaussianRefMeasure ι 1) :=
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      ((hc_u.add continuous_const).mul hc_v)
      ((hp_u.add (hasPolynomialGrowth_const _)).mul hp_v)).const_mul _
  have hint_v2 : Integrable (fun z : ι → ℝ ↦ (v ⬝ᵥ z) * (v ⬝ᵥ z)) (gaussianRefMeasure ι 1) :=
    integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (hc_v.mul hc_v) (hp_v.mul hp_v)
  have hint_sub : Integrable
      (fun z : ι → ℝ ↦ (u ⬝ᵥ z + m i) ^ 2 / (T : ℝ) ^ 2 -
        (2 / (T : ℝ)) * ((u ⬝ᵥ z + m i) * (v ⬝ᵥ z)))
      (gaussianRefMeasure ι 1) := hint_x2.sub hint_cross
  have hexp : (fun z : ι → ℝ ↦ ((u ⬝ᵥ z + m i) / (T : ℝ) - v ⬝ᵥ z) ^ 2) =
      fun z ↦ ((u ⬝ᵥ z + m i) ^ 2 / (T : ℝ) ^ 2 -
        (2 / (T : ℝ)) * ((u ⬝ᵥ z + m i) * (v ⬝ᵥ z))) + (v ⬝ᵥ z) * (v ⬝ᵥ z) := funext fun z ↦ by
    field_simp; ring
  rw [hexp, integral_add hint_sub hint_v2, integral_sub hint_x2 hint_cross,
    integral_div, integral_const_mul, integral_linear_sq_gaussianRefMeasure 1 v v]
  have hcross : ∫ z, (u ⬝ᵥ z + m i) * (v ⬝ᵥ z) ∂(gaussianRefMeasure ι 1) = 1 := by
    have hadd : (fun z : ι → ℝ ↦ (u ⬝ᵥ z + m i) * (v ⬝ᵥ z)) =
        fun z ↦ (u ⬝ᵥ z) * (v ⬝ᵥ z) + m i * (v ⬝ᵥ z) := funext fun z ↦ by ring
    have hmul_uv : Integrable (fun z : ι → ℝ ↦ (u ⬝ᵥ z) * (v ⬝ᵥ z))
        (gaussianRefMeasure ι 1) :=
      integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 (hc_u.mul hc_v) (hp_u.mul hp_v)
    rw [hadd, integral_add hmul_uv
        ((integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 hc_v hp_v).const_mul _),
      integral_const_mul, integral_linear_gaussianRefMeasure, mul_zero, add_zero,
      integral_linear_sq_gaussianRefMeasure]
    have huv : u ⬝ᵥ v = (L * L_inv) i i := by
      simp [u, v, dotProduct, Matrix.mul_apply]
    rw [NNReal.coe_one, one_mul, huv, hL_Linv, Matrix.one_apply_eq]
  have hvv : v ⬝ᵥ v = SigInv i i := by
    rw [hSigInv, Matrix.mul_apply]; rfl
  rw [hcross, NNReal.coe_one, one_mul, hvv, mul_one]

end CoordinateCalculusAndGaussianMoments

section AffineOUStationarityAndUniqueness

/-- Stationarity of the affine Gaussian pushforward
`Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)` for any additive-noise affine
Ornstein–Uhlenbeck generator `affineGenerator A b (fun _ : Empty ↦ 0) D` satisfying
`A *ᵥ m + b = 0`, `A * Sig + Sig * Aᵀ = -D`, and `L * Lᵀ = Sig`. -/
theorem integral_affineGenerator_gaussian_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A D Sig L : Matrix ι ι ℝ} {b m : ι → ℝ}
    (hm : A.mulVec m + b = 0)
    (hSigLyap : A * Sig + Sig * Aᵀ = -D)
    (hLLT : L * Lᵀ = Sig)
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D F x
      ∂(Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)) = 0 := by
  have hSigT : Sigᵀ = Sig := by
    rw [← hLLT, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdF : Differentiable ℝ F := hF.contDiff.differentiable (by simp)
  have hF2 : ContDiff ℝ 2 F := hF.contDiff.of_le (by simp)
  have hcp_cont : ∀ i : ι, ContDiff ℝ ∞ (coordPartial i F) := fun i ↦
    contDiff_coordPartial i hF.contDiff
  have hcp_poly : ∀ i : ι, HasPolynomialGrowth (coordPartial i F) := fun i ↦
    (hF.coordPartial_contDiff_and_poly i).2.1
  have hcp2_cont : ∀ i j : ι, ContDiff ℝ ∞ (coordPartial i (coordPartial j F)) := fun i j ↦
    contDiff_coordPartial i (hcp_cont j)
  have hcp2_poly : ∀ i j : ι,
      HasPolynomialGrowth (coordPartial i (coordPartial j F)) := fun i j ↦ by
    have h2 := (isAdmissibleObservable_iff_fderiv F).mp hF |>.2.2.2
    rw [hasPolynomialGrowth_iff] at h2 ⊢
    obtain ⟨C, k, hC, hb⟩ := h2
    refine ⟨C * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ * ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖, k,
      by positivity, fun x ↦ ?_⟩
    rw [coordPartial_coordPartial_eq_fderiv hF2 i j x]
    calc ‖fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ F) x (Pi.single i 1)‖ * ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) x‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖) *
            ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * (1 + ‖x‖ ^ k) * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖) *
            ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ := by
          gcongr; exact hb x
      _ = _ := by ring
  have hgen_eq : ∀ x : ι → ℝ,
      affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D F x =
        (∑ i : ι, (A.mulVec x + b) i * coordPartial i F x) +
          (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
            D i j * coordPartial i (coordPartial j F) x := fun x ↦ by
    rw [affineGenerator_apply]
    simp only [Fintype.sum_empty, mul_zero, add_zero]
    congr 1
    · have hv : A.mulVec x + b = ∑ i : ι, (A.mulVec x + b) i • Pi.single i (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← coordPartial_eq_fderiv_single (hdF x) i]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coordPartial_coordPartial_eq_fderiv hF2 i j x]
  have hgen_cont :
      Continuous (affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D F) := by
    change Continuous (fun x ↦ affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D F x)
    simp_rw [hgen_eq]
    refine (continuous_finsetSum _ fun i _ ↦ ?_).add (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (hcp2_cont i j).continuous))
    exact (((continuous_apply i).comp
      (A.mulVecLin.continuous_of_finiteDimensional.add continuous_const)).mul
        (hcp_cont i).continuous)
  rw [integral_map (continuous_affineFwd L m).aemeasurable hgen_cont.aestronglyMeasurable]
  have hexp : ∀ z : ι → ℝ,
      affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D F (affineFwd L m z) =
        (∑ i : ι, ∑ a : ι, (A * L) i a * (z a * coordPartial i F (affineFwd L m z))) +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          D i j * coordPartial i (coordPartial j F) (affineFwd L m z) := fun z ↦ by
    rw [hgen_eq]
    congr 1
    have hALz : A.mulVec (affineFwd L m z) + b = (A * L).mulVec z := by
      rw [affineFwd_apply, Matrix.mulVec_add, add_assoc, hm, add_zero, Matrix.mulVec_mulVec]
    simp_rw [hALz, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hexp]
  have hint_dr : ∀ i a : ι, Integrable
      (fun z : ι → ℝ ↦ (A * L) i a * (z a * coordPartial i F (affineFwd L m z)))
      (gaussianRefMeasure ι 1) := fun i a ↦
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      ((continuous_apply a).mul ((hcp_cont i).continuous.comp (continuous_affineFwd L m)))
      ((hasPolynomialGrowth_comp_affineFwd L m (hcp_poly i)).eval_mul a)).const_mul _
  have hint_df : ∀ i j : ι, Integrable
      (fun z : ι → ℝ ↦ D i j * coordPartial i (coordPartial j F) (affineFwd L m z))
      (gaussianRefMeasure ι 1) := fun i j ↦
    (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      ((hcp2_cont i j).continuous.comp (continuous_affineFwd L m))
      (hasPolynomialGrowth_comp_affineFwd L m (hcp2_poly i j))).const_mul _
  rw [integral_add
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun a _ ↦ hint_dr i a)
      ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_df i j).const_mul _),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun a _ ↦ hint_dr i a,
    integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_df i j]
  have hstein : ∀ i a : ι,
      ∫ z, z a * coordPartial i F (affineFwd L m z) ∂(gaussianRefMeasure ι 1) =
        ∑ j : ι, L j a *
          ∫ z, coordPartial j (coordPartial i F) (affineFwd L m z) ∂(gaussianRefMeasure ι 1) := by
    intro i a
    have hH_cont : Continuous (fun z ↦ coordPartial i F (affineFwd L m z)) :=
      (hcp_cont i).continuous.comp (continuous_affineFwd L m)
    have hcp_eq : coordPartial a (fun z ↦ coordPartial i F (affineFwd L m z)) =
        fun z ↦ ∑ j : ι, L j a * coordPartial j (coordPartial i F) (affineFwd L m z) :=
      funext fun z ↦ coordPartial_comp_affineFwd L m ((hcp_cont i).differentiable (by simp)) a z
    have hterm_int : ∀ j : ι, Integrable
        (fun z : ι → ℝ ↦ L j a * coordPartial j (coordPartial i F) (affineFwd L m z))
        (gaussianRefMeasure ι 1) := fun j ↦
      (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
        ((hcp2_cont j i).continuous.comp (continuous_affineFwd L m))
        (hasPolynomialGrowth_comp_affineFwd L m (hcp2_poly j i))).const_mul _
    have hcp_int : Integrable (coordPartial a (fun z ↦ coordPartial i F (affineFwd L m z)))
        (gaussianRefMeasure ι 1) := by
      rw [hcp_eq]
      exact integrable_finsetSum _ fun j _ ↦ hterm_int j
    have hmul_int : Integrable (fun z ↦ z a * coordPartial i F (affineFwd L m z))
        (gaussianRefMeasure ι 1) :=
      integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
        ((continuous_apply a).mul hH_cont)
        ((hasPolynomialGrowth_comp_affineFwd L m (hcp_poly i)).eval_mul a)
    have hdiff : ∀ z : ι → ℝ, Differentiable ℝ
        (fun t : ℝ ↦ coordPartial i F (affineFwd L m (Function.update z a t))) := fun z ↦
      ((hcp_cont i).differentiable (by simp)).comp
        ((L.mulVecLin.toContinuousLinearMap.differentiable.add (differentiable_const m)).comp
          (differentiable_update z a))
    rw [integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure a 1
      hdiff hcp_int hmul_int]
    simp only [NNReal.coe_one, one_mul, hcp_eq]
    rw [integral_finsetSum _ fun j _ ↦ hterm_int j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hS1 : ∑ i : ι, ∫ z, (∑ a : ι, (A * L) i a * (z a * coordPartial i F (affineFwd L m z)))
      ∂(gaussianRefMeasure ι 1) =
      ∑ i : ι, ∑ j : ι, (A * Sig) i j *
        ∫ z, coordPartial i (coordPartial j F) (affineFwd L m z) ∂(gaussianRefMeasure ι 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun a _ ↦ hint_dr i a]
    simp_rw [integral_const_mul, hstein i, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm :
        ∫ z, coordPartial j (coordPartial i F) (affineFwd L m z) ∂(gaussianRefMeasure ι 1) =
        ∫ z, coordPartial i (coordPartial j F) (affineFwd L m z) ∂(gaussianRefMeasure ι 1) :=
      integral_congr_ae (ae_of_all _ fun z ↦ coordPartial_comm hF2 j i _)
    simp_rw [hcomm, ← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    have hAS : (A * Sig) i j = ∑ a : ι, (A * L) i a * L j a := by
      rw [← hLLT, ← Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.transpose_apply]
    exact hAS.symm
  have hS2 : ∑ i : ι, ∫ z, (∑ j : ι, D i j *
      coordPartial i (coordPartial j F) (affineFwd L m z)) ∂(gaussianRefMeasure ι 1) =
      ∑ i : ι, ∑ j : ι, D i j *
        ∫ z, coordPartial i (coordPartial j F) (affineFwd L m z) ∂(gaussianRefMeasure ι 1) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hint_df i j]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hS1, hS2]
  set I : ι → ι → ℝ := fun i j ↦
    ∫ z, coordPartial i (coordPartial j F) (affineFwd L m z) ∂(gaussianRefMeasure ι 1)
  have hI_sym : ∀ i j : ι, I i j = I j i := fun i j ↦
    integral_congr_ae (ae_of_all _ fun z ↦ coordPartial_comm hF2 i j _)
  have hsym_sum : ∑ i : ι, ∑ j : ι, (A * Sig) i j * I i j =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (A * Sig + Sig * Aᵀ) i j * I i j := by
    have hswap : ∑ i : ι, ∑ j : ι, (Sig * Aᵀ) i j * I i j =
        ∑ i : ι, ∑ j : ι, (A * Sig) i j * I i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hT : (Sig * Aᵀ) j i = (A * Sig) i j := by
        have h := congr_fun (congr_fun (Matrix.transpose_mul A Sig) j) i
        simpa [Matrix.transpose_apply, hSigT] using h.symm
      rw [hT, hI_sym j i]
    have hadd : ∑ i : ι, ∑ j : ι, (A * Sig + Sig * Aᵀ) i j * I i j =
        (∑ i : ι, ∑ j : ι, (A * Sig) i j * I i j) +
        (∑ i : ι, ∑ j : ι, (Sig * Aᵀ) i j * I i j) := by
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd, hswap]; ring
  rw [hsym_sum, hSigLyap]
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Exponential asymptotic decay $\exp(t A^\top) \xi \to 0$ as $t \to \infty$ from a positive
definite symmetric Lyapunov matrix $Q_0$ solving $A Q_0 + Q_0 A^\top = -I$. -/
theorem exp_flow_tendsto_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A Q₀ : Matrix ι ι ℝ} (hQ₀T : Q₀ᵀ = Q₀)
    (hQ₀lyap : A * Q₀ + Q₀ * Aᵀ = -(1 : Matrix ι ι ℝ)) (hQ₀ : Q₀.PosDef) (ξ : ι → ℝ) :
    let T_AT : (ι → ℝ) →L[ℝ] (ι → ℝ) := Aᵀ.mulVecLin.toContinuousLinearMap
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • T_AT) ξ) atTop (𝓝 0) := by
  intro T_AT
  let ξt : ℝ → (ι → ℝ) := fun t ↦ NormedSpace.exp (t • T_AT) ξ
  have hderiv_ξt : ∀ t : ℝ, HasDerivAt ξt (Aᵀ.mulVec (ξt t)) t := fun t ↦ by
    have h1 := (ContinuousLinearMap.apply ℝ (ι → ℝ) ξ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' T_AT t)
    refine h1.congr_deriv ?_
    simp only [ξt, T_AT, ContinuousLinearMap.apply_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply]
  let hH := hQ₀.isHermitian
  obtain ⟨i_min, _, hi_min⟩ :=
    Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  set lamMin : ℝ := hH.eigenvalues i_min
  set lamMax : ℝ := hH.eigenvalues i_max
  have hlamMin_pos : 0 < lamMin := hQ₀.eigenvalues_pos i_min
  have hlamMax_pos : 0 < lamMax := hQ₀.eigenvalues_pos i_max
  have hspec_quad : ∀ v : ι → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q₀.mulVec v ∧
      v ⬝ᵥ Q₀.mulVec v ≤ lamMax * (v ⬝ᵥ v) := fun v ↦ by
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    have hUUT : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hspec : Q₀ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      have h := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using h
    set w : ι → ℝ := Uᵀ.mulVec v
    have hww : w ⬝ᵥ w = v ⬝ᵥ v := by
      dsimp only [w]
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
    have hquad : v ⬝ᵥ Q₀.mulVec v = ∑ i : ι, hH.eigenvalues i * (w i) ^ 2 := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      simp only [w, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad, ← hww]
    have hsum_eq : w ⬝ᵥ w = ∑ i : ι, (w i) ^ 2 := by simp [dotProduct, sq]
    rw [hsum_eq, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hi_min i (Finset.mem_univ i)) (sq_nonneg (w i)),
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hi_max i (Finset.mem_univ i)) (sq_nonneg (w i))⟩
  let E : ℝ → ℝ := fun t ↦ ξt t ⬝ᵥ Q₀.mulVec (ξt t)
  have hderiv_E : ∀ t : ℝ, HasDerivAt E (-(ξt t ⬝ᵥ ξt t)) t := fun t ↦ by
    have hcoord : ∀ i : ι, HasDerivAt (fun s ↦ ξt s i) (Aᵀ.mulVec (ξt t) i) t := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (hderiv_ξt t)
    have hE_eq : E = fun s ↦ ∑ i : ι, ∑ j : ι, Q₀ i j * (ξt s i * ξt s j) := funext fun s ↦ by
      simp only [E, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hE_eq]
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((hcoord i).mul (hcoord j)).const_mul (Q₀ i j)
    refine hd.congr_deriv ?_
    have h1 : ∑ i : ι, ∑ j : ι,
          Q₀ i j * (Aᵀ.mulVec (ξt t) i * ξt t j + ξt t i * Aᵀ.mulVec (ξt t) j) =
        ξt t ⬝ᵥ (A * Q₀ + Q₀ * Aᵀ).mulVec (ξt t) := by
      have hQsym : ∀ i j : ι, Q₀ j i = Q₀ i j := fun i j ↦ by
        have := congr_fun (congr_fun hQ₀T i) j; simpa using this
      set v : ι → ℝ := Aᵀ.mulVec (ξt t)
      have hleft : ∑ i : ι, ∑ j : ι, Q₀ i j * (v i * ξt t j) =
          ξt t ⬝ᵥ (Q₀ * Aᵀ).mulVec (ξt t) := by
        rw [← Matrix.mulVec_mulVec]
        change _ = ξt t ⬝ᵥ Q₀.mulVec v
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQsym i j]; ring
      have hright : ∑ i : ι, ∑ j : ι, Q₀ i j * (ξt t i * v j) =
          ξt t ⬝ᵥ (A * Q₀).mulVec (ξt t) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
        change _ = v ⬝ᵥ Q₀.mulVec (ξt t)
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQsym i j]; ring
      rw [Matrix.add_mulVec, dotProduct_add, ← hleft, ← hright]
      simp only [mul_add, Finset.sum_add_distrib]; ring
    rw [h1, hQ₀lyap, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
  set c : ℝ := lamMax⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hlamMax_pos
  have hdec : Antitone (fun t : ℝ ↦ Real.exp (c * t) * E t) := by
    refine antitone_of_deriv_nonpos ?_ ?_
    · exact ((Real.differentiable_exp.comp (differentiable_id.const_mul c)).mul
        fun t ↦ (hderiv_E t).differentiableAt)
    · intro t
      have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
        (((hasDerivAt_id t).const_mul c).exp).congr_deriv (by simp [mul_comm])
      have hd_prod := hd_exp.fun_mul (hderiv_E t)
      rw [hd_prod.deriv]
      have hle : c * E t ≤ ξt t ⬝ᵥ ξt t := by
        have h2 := (hspec_quad (ξt t)).2
        dsimp only [c, E]
        rw [inv_mul_le_iff₀ hlamMax_pos]
        exact h2
      have hexp_pos : 0 < Real.exp (c * t) := Real.exp_pos _
      nlinarith
  have hE_le : ∀ t : ℝ, 0 ≤ t → E t ≤ Real.exp (-c * t) * E 0 := fun t ht ↦ by
    have h1 := hdec ht
    simp only [mul_zero, Real.exp_zero, one_mul] at h1
    calc E t = Real.exp (-c * t) * (Real.exp (c * t) * E t) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-c * t) * E 0 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ Real.sqrt (Real.exp (-c * t) * (E 0 / lamMin))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hsq : (ξt t i) ^ 2 ≤ ξt t ⬝ᵥ ξt t := by
      have hle : (ξt t i) ^ 2 ≤ ∑ j : ι, (ξt t j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (ξt t j)) (Finset.mem_univ i)
      simpa [dotProduct, sq] using hle
    have h1 : lamMin * (ξt t i) ^ 2 ≤ E t :=
      (mul_le_mul_of_nonneg_left hsq hlamMin_pos.le).trans (hspec_quad (ξt t)).1
    have h2 : (ξt t i) ^ 2 ≤ Real.exp (-c * t) * (E 0 / lamMin) := by
      have h3 := h1.trans (hE_le t ht)
      rw [mul_div_assoc', le_div_iff₀ hlamMin_pos]
      linarith
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h2
  · have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-c * t) * (E 0 / lamMin)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        exact Real.tendsto_exp_atBot.comp hneg
      simpa using hexp0.mul_const (E 0 / lamMin)
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)

private lemma integrable_affineGenerator_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A D : Matrix ι ι ℝ) (b : ι → ℝ) {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hnorm : Integrable (fun x : ι → ℝ ↦ ‖x‖) ν) (η : ι → ℝ) :
    Integrable (fun x ↦ affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.cos (η ⬝ᵥ y)) x) ν ∧
    Integrable (fun x ↦ affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.sin (η ⬝ᵥ y)) x) ν := by
  have hcos_pt : ∀ x : ι → ℝ,
      affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
        (fun y ↦ Real.cos (η ⬝ᵥ y)) x =
      -Real.sin (η ⬝ᵥ x) * (η ⬝ᵥ (A.mulVec x + b)) -
        (1 / 2 : ℝ) * Real.cos (η ⬝ᵥ x) * (η ⬝ᵥ D.mulVec η) := fun x ↦ by
    rw [affineGenerator_cos_dotProduct]
    simp
  have hsin_pt : ∀ x : ι → ℝ,
      affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
        (fun y ↦ Real.sin (η ⬝ᵥ y)) x =
      Real.cos (η ⬝ᵥ x) * (η ⬝ᵥ (A.mulVec x + b)) -
        (1 / 2 : ℝ) * Real.sin (η ⬝ᵥ x) * (η ⬝ᵥ D.mulVec η) := fun x ↦ by
    rw [affineGenerator_sin_dotProduct]
    simp
  set C : ℝ := ∑ i : ι, ∑ j : ι, |η i * A i j|
  set K : ℝ := |η ⬝ᵥ b| + (1 / 2 : ℝ) * |η ⬝ᵥ D.mulVec η|
  have hdom : Integrable (fun x : ι → ℝ ↦ C * ‖x‖ + K) ν :=
    (hnorm.const_mul C).add (integrable_const K)
  have hdot_le : ∀ x : ι → ℝ, |η ⬝ᵥ (A.mulVec x + b)| ≤ C * ‖x‖ + |η ⬝ᵥ b| := fun x ↦ by
    rw [dotProduct_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    calc |η ⬝ᵥ A.mulVec x|
        = |∑ i : ι, ∑ j : ι, (η i * A i j) * x j| := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i : ι, ∑ j : ι, |η i * A i j| * |x j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ i : ι, ∑ j : ι, |η i * A i j| * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) (abs_nonneg _)
      _ = C * ‖x‖ := by
          simp only [C, Finset.sum_mul]
  have hcont_dot : Continuous (fun x : ι → ℝ ↦ η ⬝ᵥ x) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hcont_Axb : Continuous (fun x : ι → ℝ ↦ η ⬝ᵥ (A.mulVec x + b)) :=
    hcont_dot.comp (A.mulVecLin.continuous_of_finiteDimensional.add continuous_const)
  constructor
  · simp_rw [hcos_pt]
    have hc : Continuous (fun x : ι → ℝ ↦ -Real.sin (η ⬝ᵥ x) * (η ⬝ᵥ (A.mulVec x + b)) -
        (1 / 2 : ℝ) * Real.cos (η ⬝ᵥ x) * (η ⬝ᵥ D.mulVec η)) :=
      ((Real.continuous_sin.comp hcont_dot).neg.mul hcont_Axb).sub
        ((continuous_const.mul (Real.continuous_cos.comp hcont_dot)).mul continuous_const)
    refine Integrable.mono' hdom hc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |-Real.sin (η ⬝ᵥ x) * (η ⬝ᵥ (A.mulVec x + b)) -
            (1 / 2 : ℝ) * Real.cos (η ⬝ᵥ x) * (η ⬝ᵥ D.mulVec η)|
        ≤ |-Real.sin (η ⬝ᵥ x) * (η ⬝ᵥ (A.mulVec x + b))| +
            |(1 / 2 : ℝ) * Real.cos (η ⬝ᵥ x) * (η ⬝ᵥ D.mulVec η)| := abs_sub _ _
      _ = |Real.sin (η ⬝ᵥ x)| * |η ⬝ᵥ (A.mulVec x + b)| +
            (1 / 2 : ℝ) * |Real.cos (η ⬝ᵥ x)| * |η ⬝ᵥ D.mulVec η| := by
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 1 * (C * ‖x‖ + |η ⬝ᵥ b|) + (1 / 2 : ℝ) * 1 * |η ⬝ᵥ D.mulVec η| := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact hdot_le x
          · exact Real.abs_cos_le_one _
      _ = C * ‖x‖ + K := by simp [K]; ring
  · simp_rw [hsin_pt]
    have hc : Continuous (fun x : ι → ℝ ↦ Real.cos (η ⬝ᵥ x) * (η ⬝ᵥ (A.mulVec x + b)) -
        (1 / 2 : ℝ) * Real.sin (η ⬝ᵥ x) * (η ⬝ᵥ D.mulVec η)) :=
      ((Real.continuous_cos.comp hcont_dot).mul hcont_Axb).sub
        ((continuous_const.mul (Real.continuous_sin.comp hcont_dot)).mul continuous_const)
    refine Integrable.mono' hdom hc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |Real.cos (η ⬝ᵥ x) * (η ⬝ᵥ (A.mulVec x + b)) -
            (1 / 2 : ℝ) * Real.sin (η ⬝ᵥ x) * (η ⬝ᵥ D.mulVec η)|
        ≤ |Real.cos (η ⬝ᵥ x) * (η ⬝ᵥ (A.mulVec x + b))| +
            |(1 / 2 : ℝ) * Real.sin (η ⬝ᵥ x) * (η ⬝ᵥ D.mulVec η)| := abs_sub _ _
      _ = |Real.cos (η ⬝ᵥ x)| * |η ⬝ᵥ (A.mulVec x + b)| +
            (1 / 2 : ℝ) * |Real.sin (η ⬝ᵥ x)| * |η ⬝ᵥ D.mulVec η| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 1 * (C * ‖x‖ + |η ⬝ᵥ b|) + (1 / 2 : ℝ) * 1 * |η ⬝ᵥ D.mulVec η| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact hdot_le x
          · exact Real.abs_sin_le_one _
      _ = C * ‖x‖ + K := by simp [K]; ring

/-- Complex Fourier-mode generator identity for any probability measure `ν` with finite first moment
annihilating `affineGenerator A b (fun _ : Empty ↦ 0) D` on `cos (η ⬝ᵥ ·)` and `sin (η ⬝ᵥ ·)`. -/
theorem charFun_affineGenerator_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A D : Matrix ι ι ℝ) (b : ι → ℝ)
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hnorm : Integrable (fun x : ι → ℝ ↦ ‖x‖) ν) (η : ι → ℝ)
    (hcos : ∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.cos (η ⬝ᵥ y)) x ∂ν = 0)
    (hsin : ∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.sin (η ⬝ᵥ y)) x ∂ν = 0) :
    ∫ x, (Complex.I * ((A.mulVec x + b) ⬝ᵥ η : ℝ) -
        ((1 / 2 : ℝ) * (η ⬝ᵥ D.mulVec η) : ℝ)) *
        Complex.exp (Complex.I * (η ⬝ᵥ x : ℝ)) ∂ν = 0 := by
  obtain ⟨hi_cos, hi_sin⟩ := integrable_affineGenerator_fourier A D b hnorm η
  have hL_eval : ∀ x : ι → ℝ,
      ((affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
        (fun y ↦ Real.cos (η ⬝ᵥ y)) x : ℂ) +
        Complex.I * (affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
          (fun y ↦ Real.sin (η ⬝ᵥ y)) x : ℂ)) =
      (Complex.I * ((A.mulVec x + b) ⬝ᵥ η : ℝ) -
        ((1 / 2 : ℝ) * (η ⬝ᵥ D.mulVec η) : ℝ)) *
        Complex.exp (Complex.I * (η ⬝ᵥ x : ℝ)) := fun x ↦ by
    rw [affineGenerator_cos_dotProduct, affineGenerator_sin_dotProduct]
    simp only [Fintype.sum_empty, add_zero]
    rw [dotProduct_comm η (A.mulVec x + b),
      show Complex.I * (η ⬝ᵥ x : ℝ) = ((η ⬝ᵥ x : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hint_c : Integrable
      (fun x ↦ (affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
        (fun y ↦ Real.cos (η ⬝ᵥ y)) x : ℂ)) ν :=
    Complex.ofRealCLM.integrable_comp hi_cos
  have hint_s : Integrable
      (fun x ↦ Complex.I * (affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
        (fun y ↦ Real.sin (η ⬝ᵥ y)) x : ℂ)) ν :=
    (Complex.ofRealCLM.integrable_comp hi_sin).const_mul _
  have hrc : ∫ x, (affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
        (fun y ↦ Real.cos (η ⬝ᵥ y)) x : ℂ) ∂ν =
      ((∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
        (fun y ↦ Real.cos (η ⬝ᵥ y)) x ∂ν : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hi_cos
  have hrs : ∫ x, (affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
        (fun y ↦ Real.sin (η ⬝ᵥ y)) x : ℂ) ∂ν =
      ((∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
        (fun y ↦ Real.sin (η ⬝ᵥ y)) x ∂ν : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hi_sin
  simp_rw [← hL_eval]
  rw [integral_add hint_c hint_s, integral_const_mul, hrc, hrs, hcos, hsin]
  simp

/-- Explicit Gaussian characteristic function for any probability measure `ν` with finite first
moment annihilating `affineGenerator A b (fun _ : Empty ↦ 0) D` on trigonometric plane waves,
assuming `A *ᵥ m + b = 0`, `Sigᵀ = Sig`, `A * Sig + Sig * Aᵀ = -D`, and Hurwitz Lyapunov
stability `A * Q₀ + Q₀ * Aᵀ = -1` with `Q₀.PosDef`. -/
theorem charFun_eq_explicit_of_affineGenerator_stationary
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A D Sig Q₀ : Matrix ι ι ℝ} {b m : ι → ℝ}
    (hm : A.mulVec m + b = 0)
    (hSigT : Sigᵀ = Sig)
    (hSigLyap : A * Sig + Sig * Aᵀ = -D)
    (hQ₀T : Q₀ᵀ = Q₀)
    (hQ₀lyap : A * Q₀ + Q₀ * Aᵀ = -(1 : Matrix ι ι ℝ))
    (hQ₀ : Q₀.PosDef)
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hnorm : Integrable (fun x : ι → ℝ ↦ ‖x‖) ν)
    (hcos : ∀ η : ι → ℝ, ∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.cos (η ⬝ᵥ y)) x ∂ν = 0)
    (hsin : ∀ η : ι → ℝ, ∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.sin (η ⬝ᵥ y)) x ∂ν = 0)
    (ξ : ι → ℝ) :
    ∫ x, Complex.exp (Complex.I * (ξ ⬝ᵥ x : ℝ)) ∂ν =
      Complex.exp (Complex.I * (ξ ⬝ᵥ m : ℝ) - ((1 / 2 : ℝ) * (ξ ⬝ᵥ Sig.mulVec ξ) : ℝ)) := by
  let T_AT : (ι → ℝ) →L[ℝ] (ι → ℝ) := Aᵀ.mulVecLin.toContinuousLinearMap
  let ξt : ℝ → (ι → ℝ) := fun t ↦ NormedSpace.exp (t • T_AT) ξ
  have hderiv_ξt : ∀ t : ℝ, HasDerivAt ξt (Aᵀ.mulVec (ξt t)) t := fun t ↦ by
    have h1 := (ContinuousLinearMap.apply ℝ (ι → ℝ) ξ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' T_AT t)
    refine h1.congr_deriv ?_
    simp only [ξt, T_AT, ContinuousLinearMap.apply_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply]
  let ψ : ℝ → ℂ := fun t ↦ ∫ x, Complex.exp (Complex.I * (ξt t ⬝ᵥ x : ℝ)) ∂ν
  let E : ℝ → ℂ := fun t ↦
    -Complex.I * (ξt t ⬝ᵥ m : ℝ) + ((1 / 2 : ℝ) * (ξt t ⬝ᵥ Sig.mulVec (ξt t)) : ℝ)
  let g : ℝ → ℂ := fun t ↦ ψ t * Complex.exp (E t)
  have hderiv_ψ : ∀ t : ℝ, HasDerivAt ψ
      ((-Complex.I * (b ⬝ᵥ ξt t : ℝ) +
        ((1 / 2 : ℝ) * (ξt t ⬝ᵥ D.mulVec (ξt t)) : ℝ)) * ψ t) t := fun t ↦ by
    let F : ℝ → (ι → ℝ) → ℂ := fun s x ↦ Complex.exp (Complex.I * (ξt s ⬝ᵥ x : ℝ))
    let F' : ℝ → (ι → ℝ) → ℂ := fun s x ↦
      Complex.I * ((Aᵀ.mulVec (ξt s) ⬝ᵥ x : ℝ) : ℂ) * Complex.exp (Complex.I * (ξt s ⬝ᵥ x : ℝ))
    have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) ν := fun s ↦ by
      have hc : Continuous (F s) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))))
      exact hc.aestronglyMeasurable
    have hF_int : Integrable (F t) ν :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hF_meas t) (ae_of_all _ fun x ↦ by
        simp only [F, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, le_refl])
    have hF'_meas : AEStronglyMeasurable (F' t) ν := by
      have hc : Continuous (F' t) :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)))))
      exact hc.aestronglyMeasurable
    have hξ_cont_fun : Continuous ξt :=
      continuous_iff_continuousAt.mpr fun s ↦ (hderiv_ξt s).continuousAt
    have hξ_cont : Continuous (fun s : ℝ ↦ ∑ i : ι, |Aᵀ.mulVec (ξt s) i|) :=
      continuous_finsetSum _ fun i _ ↦ continuous_abs.comp
        ((continuous_apply i).comp (Aᵀ.mulVecLin.continuous_of_finiteDimensional.comp hξ_cont_fun))
    obtain ⟨M_bd, hM_bd⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).exists_bound_of_continuousOn
      hξ_cont.continuousOn
    have hIcc_nhds : Set.Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    have h_diff : ∀ᵐ x ∂ν, ∀ s ∈ Set.Icc (t - 1) (t + 1), HasDerivAt (F · x) (F' s x) s :=
      ae_of_all _ fun x s _ ↦ by
        have hdot : HasDerivAt (fun u : ℝ ↦ ξt u ⬝ᵥ x) (Aᵀ.mulVec (ξt s) ⬝ᵥ x) s :=
          HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
              s (hderiv_ξt s)).mul_const (x i)
        have hdotC : HasDerivAt (fun u : ℝ ↦ ((ξt u ⬝ᵥ x : ℝ) : ℂ))
            ((Aᵀ.mulVec (ξt s) ⬝ᵥ x : ℝ) : ℂ) s :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hdot
        have hexp := (hdotC.const_mul Complex.I).cexp
        refine hexp.congr_deriv ?_
        dsimp only [F']; ring
    have h_bound : ∀ᵐ x ∂ν, ∀ s ∈ Set.Icc (t - 1) (t + 1), ‖F' s x‖ ≤ max M_bd 0 * ‖x‖ :=
      ae_of_all _ fun x s hs ↦ by
        have hnorm_exp : ‖Complex.exp (Complex.I * (ξt s ⬝ᵥ x : ℝ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hnorm_exp, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        have hdot_le : |Aᵀ.mulVec (ξt s) ⬝ᵥ x| ≤ (∑ i : ι, |Aᵀ.mulVec (ξt s) i|) * ‖x‖ := by
          calc |∑ i : ι, Aᵀ.mulVec (ξt s) i * x i|
              ≤ ∑ i : ι, |Aᵀ.mulVec (ξt s) i * x i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : ι, |Aᵀ.mulVec (ξt s) i| * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) (abs_nonneg _)
            _ = _ := (Finset.sum_mul _ _ _).symm
        have hMs : ∑ i : ι, |Aᵀ.mulVec (ξt s) i| ≤ max M_bd 0 := by
          have := hM_bd s hs
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)] at this
          exact this.trans (le_max_left _ _)
        exact hdot_le.trans (mul_le_mul_of_nonneg_right hMs (norm_nonneg x))
    have hd_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le hIcc_nhds
      (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (hnorm.const_mul _) h_diff
    have hid := charFun_affineGenerator_identity A D b hnorm (ξt t) (hcos (ξt t)) (hsin (ξt t))
    have hsplit : ∫ x, F' t x ∂ν =
        (-Complex.I * (b ⬝ᵥ ξt t : ℝ) +
          ((1 / 2 : ℝ) * (ξt t ⬝ᵥ D.mulVec (ξt t)) : ℝ)) * ψ t := by
      have hpt : ∀ x : ι → ℝ,
          (Complex.I * ((A.mulVec x + b) ⬝ᵥ ξt t : ℝ) -
            ((1 / 2 : ℝ) * (ξt t ⬝ᵥ D.mulVec (ξt t)) : ℝ)) *
            Complex.exp (Complex.I * (ξt t ⬝ᵥ x : ℝ)) =
          F' t x - (-Complex.I * (b ⬝ᵥ ξt t : ℝ) +
            ((1 / 2 : ℝ) * (ξt t ⬝ᵥ D.mulVec (ξt t)) : ℝ)) * F t x := fun x ↦ by
        have hAT : A.mulVec x ⬝ᵥ ξt t = Aᵀ.mulVec (ξt t) ⬝ᵥ x := by
          rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hdot : (A.mulVec x + b) ⬝ᵥ ξt t = Aᵀ.mulVec (ξt t) ⬝ᵥ x + b ⬝ᵥ ξt t := by
          rw [add_dotProduct, hAT]
        rw [hdot]; push_cast; dsimp only [F', F]; ring
      simp_rw [hpt] at hid
      rw [integral_sub hd_res.1 (hF_int.const_mul _), integral_const_mul, sub_eq_zero] at hid
      exact hid
    exact hsplit ▸ hd_res.2
  have hderiv_E : ∀ t : ℝ, HasDerivAt E
      (Complex.I * (b ⬝ᵥ ξt t : ℝ) -
        ((1 / 2 : ℝ) * (ξt t ⬝ᵥ D.mulVec (ξt t)) : ℝ)) t := fun t ↦ by
    have hdot_m : HasDerivAt (fun s : ℝ ↦ ξt s ⬝ᵥ m) (Aᵀ.mulVec (ξt t) ⬝ᵥ m) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
          (hderiv_ξt t)).mul_const (m i)
    have h1 : Aᵀ.mulVec (ξt t) ⬝ᵥ m = -(b ⬝ᵥ ξt t) := by
      have hAm : A.mulVec m = -b := eq_neg_of_add_eq_zero_left hm
      rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm, hAm, dotProduct_neg, dotProduct_comm (ξt t) b]
    have hquad_eq : (fun s : ℝ ↦ ξt s ⬝ᵥ Sig.mulVec (ξt s)) =
        fun s ↦ ∑ i : ι, ∑ j : ι, Sig i j * (ξt s i * ξt s j) := funext fun s ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hcoord : ∀ i : ι, HasDerivAt (fun s ↦ ξt s i) (Aᵀ.mulVec (ξt t) i) t := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (hderiv_ξt t)
    have hd_quad : HasDerivAt (fun s : ℝ ↦ ξt s ⬝ᵥ Sig.mulVec (ξt s))
        (-(ξt t ⬝ᵥ D.mulVec (ξt t))) t := by
      rw [hquad_eq]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
          ((hcoord i).mul (hcoord j)).const_mul (Sig i j)
      refine hd.congr_deriv ?_
      have hsum_eq : ∑ i : ι, ∑ j : ι,
            Sig i j * (Aᵀ.mulVec (ξt t) i * ξt t j + ξt t i * Aᵀ.mulVec (ξt t) j) =
          ξt t ⬝ᵥ (A * Sig + Sig * Aᵀ).mulVec (ξt t) := by
        have hSsym : ∀ i j : ι, Sig j i = Sig i j := fun i j ↦ by
          have := congr_fun (congr_fun hSigT i) j; simpa using this
        set v : ι → ℝ := Aᵀ.mulVec (ξt t)
        have hleft : ∑ i : ι, ∑ j : ι, Sig i j * (v i * ξt t j) =
            ξt t ⬝ᵥ (Sig * Aᵀ).mulVec (ξt t) := by
          rw [← Matrix.mulVec_mulVec]
          change _ = ξt t ⬝ᵥ Sig.mulVec v
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hSsym i j]; ring
        have hright : ∑ i : ι, ∑ j : ι, Sig i j * (ξt t i * v j) =
            ξt t ⬝ᵥ (A * Sig).mulVec (ξt t) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
          change _ = v ⬝ᵥ Sig.mulVec (ξt t)
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hSsym i j]; ring
        rw [Matrix.add_mulVec, dotProduct_add, ← hleft, ← hright]
        simp only [mul_add, Finset.sum_add_distrib]; ring
      rw [hsum_eq, hSigLyap, Matrix.neg_mulVec, dotProduct_neg]
    have hd1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((ξt s ⬝ᵥ m : ℝ) : ℂ))
        (-Complex.I * ((-(b ⬝ᵥ ξt t) : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdot_m.congr_deriv h1)).const_mul
        (-Complex.I)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (((1 / 2 : ℝ) * (ξt s ⬝ᵥ Sig.mulVec (ξt s)) : ℝ) : ℂ))
        (((1 / 2 : ℝ) * -(ξt t ⬝ᵥ D.mulVec (ξt t)) : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd_quad.const_mul (1 / 2 : ℝ))
    refine (hd1.fun_add hd2).congr_deriv ?_
    push_cast; ring
  have hderiv_g : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hd := (hderiv_ψ t).fun_mul (hderiv_E t).cexp
    refine hd.congr_deriv ?_
    ring
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv_g s).differentiableAt)
      (fun s ↦ (hderiv_g s).deriv) t 0
  have hξ_zero : Tendsto ξt atTop (𝓝 0) :=
    exp_flow_tendsto_zero hQ₀T hQ₀lyap hQ₀ ξ
  have hψ_tend : Tendsto ψ atTop (𝓝 1) := by
    have h1 : (1 : ℂ) = ∫ _ : ι → ℝ, (1 : ℂ) ∂ν := by
      simp [integral_const, probReal_univ]
    rw [h1]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun t ↦ (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun i _ ↦
          continuous_const.mul (continuous_apply i))))).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
        simp [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
      (integrable_const _) (ae_of_all _ fun x ↦ ?_)
    have hdot0 : Tendsto (fun t : ℝ ↦ ξt t ⬝ᵥ x) atTop (𝓝 0) := by
      have hc : Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ x) :=
        continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const
      simpa [Function.comp_def, zero_dotProduct] using hc.continuousAt.tendsto.comp hξ_zero
    exact by
      simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hdot0).const_mul Complex.I)
  have hE_tend : Tendsto E atTop (𝓝 0) := by
    have hcE : Continuous (fun v : ι → ℝ ↦
        -Complex.I * (v ⬝ᵥ m : ℝ) + ((1 / 2 : ℝ) * (v ⬝ᵥ Sig.mulVec v) : ℝ)) := by
      have hc1 : Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ m) :=
        continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const
      have hc2 : Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ Sig.mulVec v) :=
        continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul
          ((continuous_apply i).comp Sig.mulVecLin.continuous_of_finiteDimensional)
      exact (continuous_const.mul (Complex.continuous_ofReal.comp hc1)).add
        (Complex.continuous_ofReal.comp (continuous_const.mul hc2))
    simpa [E, Function.comp_def, zero_dotProduct] using hcE.continuousAt.tendsto.comp hξ_zero
  have hg_tend : Tendsto g atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      hψ_tend.mul (Complex.continuous_exp.continuousAt.tendsto.comp hE_tend)
  have hg0 : g 0 = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hg_const t).symm) hg_tend
  have hξ0 : ξt 0 = ξ := by simp [ξt]
  have hψ0 : ψ 0 = ∫ x, Complex.exp (Complex.I * (ξ ⬝ᵥ x : ℝ)) ∂ν := by simp [ψ, hξ0]
  have hE0 : E 0 = -Complex.I * (ξ ⬝ᵥ m : ℝ) + ((1 / 2 : ℝ) * (ξ ⬝ᵥ Sig.mulVec ξ) : ℝ) := by
    simp [E, hξ0]
  have hprod1 : ψ 0 * Complex.exp (E 0) = 1 := hg0
  rw [← hψ0]
  calc ψ 0 = ψ 0 * Complex.exp (E 0) * Complex.exp (-E 0) := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (-E 0) := by rw [hprod1, one_mul]
    _ = Complex.exp (Complex.I * (ξ ⬝ᵥ m : ℝ) - ((1 / 2 : ℝ) * (ξ ⬝ᵥ Sig.mulVec ξ) : ℝ)) := by
        rw [hE0]; congr 1; ring

/-- Uniqueness of the stationary affine Ornstein–Uhlenbeck probability measure: under
`A *ᵥ m + b = 0`, `A * Sig + Sig * Aᵀ = -D`, `L * Lᵀ = Sig`, and Hurwitz Lyapunov stability
`A * Q₀ + Q₀ * Aᵀ = -1` (`Q₀.PosDef`), every probability measure `ν` with finite first moment
annihilating `affineGenerator A b (fun _ : Empty ↦ 0) D` on trigonometric plane waves equals
`Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)`. -/
theorem eq_affineGaussian_of_affineGenerator_stationary
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A D Sig L Q₀ : Matrix ι ι ℝ} {b m : ι → ℝ}
    (hm : A.mulVec m + b = 0)
    (hSigLyap : A * Sig + Sig * Aᵀ = -D)
    (hLLT : L * Lᵀ = Sig)
    (hQ₀T : Q₀ᵀ = Q₀)
    (hQ₀lyap : A * Q₀ + Q₀ * Aᵀ = -(1 : Matrix ι ι ℝ))
    (hQ₀ : Q₀.PosDef)
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hnorm : Integrable (fun x : ι → ℝ ↦ ‖x‖) ν)
    (hcos : ∀ η : ι → ℝ, ∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.cos (η ⬝ᵥ y)) x ∂ν = 0)
    (hsin : ∀ η : ι → ℝ, ∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.sin (η ⬝ᵥ y)) x ∂ν = 0) :
    ν = Measure.map (affineFwd L m) (gaussianRefMeasure ι 1) := by
  have hSigT : Sigᵀ = Sig := by
    rw [← hLLT, Matrix.transpose_mul, Matrix.transpose_transpose]
  let μ_G : Measure (ι → ℝ) := Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)
  have hprobG : IsProbabilityMeasure μ_G :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable (continuous_affineFwd L m).aemeasurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hnormG : Integrable (fun x : ι → ℝ ↦ ‖x‖) μ_G := by
    rw [integrable_map_measure continuous_norm.aestronglyMeasurable
      (continuous_affineFwd L m).aemeasurable]
    refine integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1
      (continuous_norm.comp (continuous_affineFwd L m))
      (hasPolynomialGrowth_comp_affineFwd L m ⟨1, 1, zero_le_one, fun x ↦ by simp⟩)
  have hcosG : ∀ η : ι → ℝ, ∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.cos (η ⬝ᵥ y)) x ∂μ_G = 0 := fun η ↦
    integral_affineGenerator_gaussian_eq_zero hm hSigLyap hLLT
      (isAdmissibleObservable_cos_dotProduct η)
  have hsinG : ∀ η : ι → ℝ, ∫ x, affineGenerator A b (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) D
      (fun y ↦ Real.sin (η ⬝ᵥ y)) x ∂μ_G = 0 := fun η ↦
    integral_affineGenerator_gaussian_eq_zero hm hSigLyap hLLT
      (isAdmissibleObservable_sin_dotProduct η)
  refine Measure.ext_of_charFunDual (funext fun Ldual ↦ ?_)
  let ξ : ι → ℝ := fun i ↦ Ldual (Pi.single i 1)
  have hLdual : ∀ x : ι → ℝ, Ldual x = ξ ⬝ᵥ x := fun x ↦ by
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, ξ]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcf : ∀ (μ : Measure (ι → ℝ)), charFunDual μ Ldual =
      ∫ x, Complex.exp (Complex.I * (ξ ⬝ᵥ x : ℝ)) ∂μ := fun μ ↦ by
    rw [charFunDual_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hLdual x, mul_comm]
  rw [hcf ν, hcf μ_G,
    charFun_eq_explicit_of_affineGenerator_stationary hm hSigT hSigLyap hQ₀T hQ₀lyap hQ₀
      hnorm hcos hsin ξ,
    charFun_eq_explicit_of_affineGenerator_stationary hm hSigT hSigLyap hQ₀T hQ₀lyap hQ₀
      hnormG hcosG hsinG ξ]

end AffineOUStationarityAndUniqueness

section ZeroGammaLangevinNESS

/-- Identification of `B.unscaledGeneratorAt 0` at zero bulk noise (`B.γ = 0`) with the
additive-noise affine Ornstein–Uhlenbeck generator `affineGenerator`. -/
lemma BoundaryLangevinDiffusion.unscaledGeneratorAt_zero_eq_affineGenerator
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀) (hγ : B.γ = 0)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (x : ι → ℝ) :
    B.unscaledGeneratorAt 0 F x =
      affineGenerator (ouDriftMat B hA₀) (B.τExt 0 • Pi.single B.iPlus 1)
        (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) (ouDiffMat B) F x := by
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have hAx : ((ouDriftMat B hA₀).mulVec x + B.τExt 0 • Pi.single B.iPlus (1 : ℝ)) =
      B.driftAt 0 x -
        (B.γTilde / 2) • (x B.iMinus • Pi.single B.iMinus 1 +
          x B.iPlus • Pi.single B.iPlus 1) := by
    rw [ouDriftMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      linMat_mulVec, nessProjMatX_mulVec, nessProjMatX_mulVec,
      BoundaryLangevinDiffusion.driftAt_apply]
    abel
  have hv_drift : vecFieldAct (B.driftAt 0) F x -
      (B.γTilde / 2) * (x B.iMinus * coordPartial B.iMinus F x +
        x B.iPlus * coordPartial B.iPlus F x) =
      fderiv ℝ F x ((ouDriftMat B hA₀).mulVec x + B.τExt 0 • Pi.single B.iPlus 1) := by
    rw [hAx, map_sub, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← coordPartial_eq_fderiv_single (hdF x) B.iMinus,
      ← coordPartial_eq_fderiv_single (hdF x) B.iPlus, vecFieldAct_eq_fderiv _ (hdF x)]
  have hdiff : (B.γTilde / 2) *
      ((B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus F) x +
        (B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus F) x) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (ouDiffMat B) i j * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) := by
    have hD : ∀ i j : ι, (ouDiffMat B) i j =
        B.γTilde * ((B.TMinus : ℝ) * (if i = j then (if i = B.iMinus then 1 else 0) else 0) +
          (B.TPlus : ℝ) * (if i = j then (if i = B.iPlus then 1 else 0) else 0)) := fun i j ↦ by
      rw [ouDiffMat_def]
      simp only [Matrix.smul_apply, Matrix.add_apply, nessProjMatX_apply, smul_eq_mul]
    simp_rw [← coordPartial_coordPartial_eq_fderiv hF _ _ x, hD, mul_assoc, ← Finset.mul_sum]
    have hsum : ∑ i : ι, ∑ j : ι,
        ((B.TMinus : ℝ) * (if i = j then (if i = B.iMinus then 1 else 0) else 0) +
          (B.TPlus : ℝ) * (if i = j then (if i = B.iPlus then 1 else 0) else 0)) *
          coordPartial i (coordPartial j F) x =
        (B.TMinus : ℝ) * coordPartial B.iMinus (coordPartial B.iMinus F) x +
          (B.TPlus : ℝ) * coordPartial B.iPlus (coordPartial B.iPlus F) x := by
      simp only [add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      simp
    rw [hsum]; ring
  rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hγ, zero_div, zero_mul, add_zero,
    coordOrnsteinUhlenbeck_apply, coordOrnsteinUhlenbeck_apply, affineGenerator_apply]
  simp only [Fintype.sum_empty, mul_zero, add_zero]
  linarith [hv_drift, hdiff]

/-- Generator stationarity of the affine Gaussian pushforward measure for `B.unscaledGeneratorAt 0`
at zero bulk noise (`B.γ = 0`). -/
theorem BoundaryLangevinDiffusion.integral_unscaledGeneratorAt_eq_zero_gaussian
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀) (hγ : B.γ = 0)
    {m : ι → ℝ} {Sig L : Matrix ι ι ℝ}
    (hm : (ouDriftMat B hA₀).mulVec m + B.τExt 0 • Pi.single B.iPlus 1 = 0)
    (hSigLyap : ouDriftMat B hA₀ * Sig + Sig * (ouDriftMat B hA₀)ᵀ = -ouDiffMat B)
    (hLLT : L * Lᵀ = Sig)
    {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ∫ x, B.unscaledGeneratorAt 0 F x
      ∂(Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)) = 0 := by
  have hF2 : ContDiff ℝ 2 F := hF.contDiff.of_le (by simp)
  simp_rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_zero_eq_affineGenerator B hA₀ hγ hF2]
  exact integral_affineGenerator_gaussian_eq_zero hm hSigLyap hLLT hF

/-- Existence of a smooth Gaussian stationary NESS $(\mu_G, f_G)$ and exact entropy-production
trace balance for `B` at zero bulk noise (`B.γ = 0`). -/
theorem isStationaryLangevinNESS_gaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (hγ : B.γ = 0)
    {m : ι → ℝ} {Sig L L_inv SigInv : Matrix ι ι ℝ}
    (hm : (ouDriftMat B hA₀).mulVec m + B.τExt 0 • Pi.single B.iPlus 1 = 0)
    (hSigLyap : ouDriftMat B hA₀ * Sig + Sig * (ouDriftMat B hA₀)ᵀ = -ouDiffMat B)
    (hLLT : L * Lᵀ = Sig) (hLinv_L : L_inv * L = 1)
    (hSigInv : SigInv = L_invᵀ * L_inv) :
    let μ_G := Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)
    let f_G := fun x ↦ gaussianPushDensity L L_inv m x / gaussianRefDensity ι B.TPlus x
    IsStationaryLangevinNESS B μ_G f_G ∧
      B.totalDissipation f_G =
        2 * (B.τExt 0 / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂μ_G) +
          B.γTilde * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
            ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂μ_G) := by
  intro μ_G f_G
  have hdet : L.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hLinv_L
    simp [h0] at h
  have hL_inv_eq : L_inv = L⁻¹ := by
    calc L_inv = L_inv * (L * L⁻¹) := by
          rw [Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
      _ = (L_inv * L) * L⁻¹ := by rw [Matrix.mul_assoc]
      _ = L⁻¹ := by rw [hLinv_L, Matrix.one_mul]
  have hL_Linv : L * L_inv = 1 := by
    rw [hL_inv_eq, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hdet)]
  have hLT_LinvT : Lᵀ * L_invᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLinv_L, Matrix.transpose_one]
  have hLinvT_LT : L_invᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, hL_Linv, Matrix.transpose_one]
  have hSigInv_Sig : SigInv * Sig = 1 := by
    calc SigInv * Sig = (L_invᵀ * L_inv) * (L * Lᵀ) := by rw [hSigInv, hLLT]
      _ = L_invᵀ * (L_inv * L) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = L_invᵀ * Lᵀ := by rw [hLinv_L, Matrix.mul_one]
      _ = 1 := hLinvT_LT
  have hSig_SigInv : Sig * SigInv = 1 := by
    calc Sig * SigInv = (L * Lᵀ) * (L_invᵀ * L_inv) := by rw [hLLT, hSigInv]
      _ = L * (Lᵀ * L_invᵀ) * L_inv := by simp only [Matrix.mul_assoc]
      _ = L * L_inv := by rw [hLT_LinvT, Matrix.mul_one]
      _ = 1 := hL_Linv
  have hprob : IsProbabilityMeasure μ_G :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable (continuous_affineFwd L m).aemeasurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf_smooth : ContDiff ℝ ∞ f_G :=
    (contDiff_gaussianPushDensity L L_inv m).div (contDiff_gaussianRefDensity B.TPlus)
      fun x ↦ (gaussianRefDensity_pos B.TPlus_ne_zero x).ne'
  have hf_pos : ∀ x, 0 < f_G x := fun x ↦
    div_pos (gaussianPushDensity_pos hdet m x) (gaussianRefDensity_pos B.TPlus_ne_zero x)
  have hμ_with : μ_G =
      (gaussianRefMeasure ι B.TPlus).withDensity (fun x ↦ ENNReal.ofReal (f_G x)) :=
    map_affineFwd_gaussianRefMeasure_eq_withDensity_ref hdet hLinv_L m B.TPlus_ne_zero
  have hpoly : ∀ {F : (ι → ℝ) → ℝ}, Continuous F → HasPolynomialGrowth F →
      Integrable F μ_G ∧ Integrable (fun x ↦ F x * f_G x) (gaussianRefMeasure ι B.TPlus) ∧
      ∫ x, F x ∂μ_G = ∫ x, F x * f_G x ∂(gaussianRefMeasure ι B.TPlus) :=
    fun hFc hFp ↦ integrable_and_integral_withDensity_ref hdet hLinv_L m B.TPlus_ne_zero hFc hFp
  have hmass : ∫ x, f_G x ∂(gaussianRefMeasure ι B.TPlus) = 1 := by
    have h1 := (hpoly continuous_const (hasPolynomialGrowth_const 1)).2.2
    simp only [one_mul, integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  have hpoly_lin : ∀ i : ι,
      HasPolynomialGrowth (fun x : ι → ℝ ↦ SigInv.mulVec (x - m) i) := fun i ↦ by
    have hlin : (fun x : ι → ℝ ↦ SigInv.mulVec (x - m) i) =
        fun x ↦ (∑ j : ι, SigInv i j * x j) + -(SigInv.mulVec m i) := funext fun x ↦ by
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec, dotProduct]; ring
    rw [hlin]
    exact (HasPolynomialGrowth.finsetSum _ fun j _ ↦
      (hasPolynomialGrowth_eval j).const_mul _).add (hasPolynomialGrowth_const _)
  have hcont_lin : ∀ i : ι, Continuous (fun x : ι → ℝ ↦ SigInv.mulVec (x - m) i) := fun i ↦
    (continuous_apply i).comp (SigInv.mulVecLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const))
  have hfish_plus_eq : (fun x : ι → ℝ ↦ (coordPartial B.iPlus f_G x) ^ 2 / f_G x) =
      fun x ↦ (x B.iPlus / (B.TPlus : ℝ) - SigInv.mulVec (x - m) B.iPlus) ^ 2 * f_G x :=
    funext fun x ↦ by
      dsimp only [f_G]
      rw [nessPartial_div_gaussianRefDensityX hSigInv m B.TPlus_ne_zero B.iPlus x]
      have h0 : gaussianPushDensity L L_inv m x / gaussianRefDensity ι B.TPlus x ≠ 0 :=
        (hf_pos x).ne'
      field_simp
  have hfish_plus_poly : HasPolynomialGrowth
      (fun x : ι → ℝ ↦ (x B.iPlus / (B.TPlus : ℝ) - SigInv.mulVec (x - m) B.iPlus) ^ 2) :=
    ((hasPolynomialGrowth_div_const (hasPolynomialGrowth_eval B.iPlus) _).sub
      (hpoly_lin B.iPlus)).sq
  have hfish_plus_cont : Continuous
      (fun x : ι → ℝ ↦ (x B.iPlus / (B.TPlus : ℝ) - SigInv.mulVec (x - m) B.iPlus) ^ 2) :=
    (((continuous_apply B.iPlus).div_const _).sub (hcont_lin B.iPlus)).pow 2
  have hfish_plus_int : Integrable (fun x ↦ (coordPartial B.iPlus f_G x) ^ 2 / f_G x)
      (gaussianRefMeasure ι B.TPlus) := by
    rw [hfish_plus_eq]; exact (hpoly hfish_plus_cont hfish_plus_poly).2.1
  have hbulk_int : ∀ k : κ, Integrable (fun x ↦ (vecFieldAct (B.X k) f_G x) ^ 2 / f_G x)
      (gaussianRefMeasure ι B.TPlus) := fun k ↦ by
    have hvf : ∀ x : ι → ℝ, vecFieldAct (B.X k) f_G x =
        (∑ i : ι, B.X k x i * (x i / (B.TPlus : ℝ) - SigInv.mulVec (x - m) i)) * f_G x :=
      fun x ↦ by
        rw [vecFieldAct_eq_fderiv _ ((hf_smooth.differentiable (by simp)) x)]
        have hpi : B.X k x = ∑ i : ι, B.X k x i • Pi.single i (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [hpi]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul,
          ← coordPartial_eq_fderiv_single ((hf_smooth.differentiable (by simp)) x) i]
        dsimp only [f_G]
        rw [nessPartial_div_gaussianRefDensityX hSigInv m B.TPlus_ne_zero i x]
        ring
    have hpt : (fun x : ι → ℝ ↦ (vecFieldAct (B.X k) f_G x) ^ 2 / f_G x) =
        fun x ↦ (∑ i : ι, B.X k x i * (x i / (B.TPlus : ℝ) - SigInv.mulVec (x - m) i)) ^ 2 *
          f_G x := funext fun x ↦ by
      rw [hvf x]; have h0 := (hf_pos x).ne'; field_simp
    rw [hpt]
    have hXk_lin : ∀ i : ι, HasPolynomialGrowth (fun x : ι → ℝ ↦ B.X k x i) := fun i ↦ by
      have heq : (fun x : ι → ℝ ↦ B.X k x i) = fun x ↦ ∑ j : ι, (linMat (hX k)) i j * x j :=
        funext fun x ↦ by rw [← linMat_mulVec (hX k) x]; rfl
      rw [heq]
      exact HasPolynomialGrowth.finsetSum _ fun j _ ↦ (hasPolynomialGrowth_eval j).const_mul _
    refine (hpoly ?_ ?_).2.1
    · exact (continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp (B.contDiff_X k).continuous).mul
          (((continuous_apply i).div_const _).sub (hcont_lin i))).pow 2
    · exact (HasPolynomialGrowth.finsetSum _ fun i _ ↦
        (hXk_lin i).mul ((hasPolynomialGrowth_div_const (hasPolynomialGrowth_eval i) _).sub
          (hpoly_lin i))).sq
  have hratio_eq : (fun y : ι → ℝ ↦ f_G y / gaussianRefRatio ι B.TMinus B.TPlus y) =
      fun y ↦ gaussianPushDensity L L_inv m y / gaussianRefDensity ι B.TMinus y := funext fun y ↦ by
    simp only [f_G, gaussianRefRatio_apply]
    have h1 := (gaussianRefDensity_pos B.TPlus_ne_zero y).ne'
    have h2 := (gaussianRefDensity_pos B.TMinus_ne_zero y).ne'
    field_simp
  have hfish_minus_cont : Continuous
      (fun x : ι → ℝ ↦ (x B.iMinus / (B.TMinus : ℝ) - SigInv.mulVec (x - m) B.iMinus) ^ 2) :=
    (((continuous_apply B.iMinus).div_const _).sub (hcont_lin B.iMinus)).pow 2
  have hfish_minus_poly : HasPolynomialGrowth
      (fun x : ι → ℝ ↦ (x B.iMinus / (B.TMinus : ℝ) - SigInv.mulVec (x - m) B.iMinus) ^ 2) :=
    ((hasPolynomialGrowth_div_const (hasPolynomialGrowth_eval B.iMinus) _).sub
      (hpoly_lin B.iMinus)).sq
  have hfish_minus_eq : (fun x : ι → ℝ ↦
      (coordPartial B.iMinus (fun y ↦ f_G y / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
        (f_G x / gaussianRefRatio ι B.TMinus B.TPlus x)) =
      fun x ↦ (x B.iMinus / (B.TMinus : ℝ) - SigInv.mulVec (x - m) B.iMinus) ^ 2 *
        (gaussianPushDensity L L_inv m x / gaussianRefDensity ι B.TMinus x) := funext fun x ↦ by
    have hrx := congr_fun hratio_eq x
    rw [hratio_eq, hrx, nessPartial_div_gaussianRefDensityX hSigInv m B.TMinus_ne_zero B.iMinus x]
    have h0 : gaussianPushDensity L L_inv m x / gaussianRefDensity ι B.TMinus x ≠ 0 :=
      (div_pos (gaussianPushDensity_pos hdet m x) (gaussianRefDensity_pos B.TMinus_ne_zero x)).ne'
    field_simp
  have hminus_ref := integrable_and_integral_withDensity_ref hdet hLinv_L m B.TMinus_ne_zero
    hfish_minus_cont hfish_minus_poly
  have hfish_minus_int : Integrable (fun x ↦
      (coordPartial B.iMinus (fun y ↦ f_G y / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
        (f_G x / gaussianRefRatio ι B.TMinus B.TPlus x)) (gaussianRefMeasure ι B.TMinus) := by
    rw [hfish_minus_eq]; exact hminus_ref.2.1
  have hgen0 : ∀ {F : (ι → ℝ) → ℝ}, IsAdmissibleObservable F → ∫ x, B.generatorAt 0 F x ∂μ_G = 0 :=
    fun hF ↦ by
      simp only [BoundaryLangevinDiffusion.generatorAt_apply, integral_const_mul]
      rw [BoundaryLangevinDiffusion.integral_unscaledGeneratorAt_eq_zero_gaussian B hA₀ hγ
        hm hSigLyap hLLT hF, mul_zero]
  have hbal : B.totalDissipation f_G =
      2 * (B.τExt 0 / (B.TPlus : ℝ)) * (∫ x, x B.iPlus ∂μ_G) +
        B.γTilde * ((B.TPlus : ℝ)⁻¹ - (B.TMinus : ℝ)⁻¹) *
          ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂μ_G) := by
    have hplus_val : coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) f_G =
        (∫ x, (x B.iPlus) ^ 2 ∂μ_G) / (B.TPlus : ℝ) ^ 2 - 2 / (B.TPlus : ℝ) +
          SigInv B.iPlus B.iPlus := by
      rw [coordFisherInfo_apply, hfish_plus_eq, ← (hpoly hfish_plus_cont hfish_plus_poly).2.2]
      exact fisher_moment_identity hLinv_L hSigInv m B.iPlus B.TPlus_ne_zero
    have hminus_val : tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f_G =
        (∫ x, (x B.iMinus) ^ 2 ∂μ_G) / (B.TMinus : ℝ) ^ 2 - 2 / (B.TMinus : ℝ) +
          SigInv B.iMinus B.iMinus := by
      rw [tiltedCoordFisherInfo_apply, coordFisherInfo_apply, hfish_minus_eq, ← hminus_ref.2.2]
      exact fisher_moment_identity hLinv_L hSigInv m B.iMinus B.TMinus_ne_zero
    have htr : B.γTilde * ((B.TMinus : ℝ) * SigInv B.iMinus B.iMinus +
        (B.TPlus : ℝ) * SigInv B.iPlus B.iPlus) = 2 * B.γTilde := by
      have h1 : (ouDiffMat B * SigInv).trace =
          B.γTilde * ((B.TMinus : ℝ) * SigInv B.iMinus B.iMinus +
            (B.TPlus : ℝ) * SigInv B.iPlus B.iPlus) := by
        rw [ouDiffMat_def]
        simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
          trace_nessProjMatX_mul, smul_eq_mul]
      have h2 : (ouDiffMat B * SigInv).trace = 2 * B.γTilde := by
        have hD : ouDiffMat B = -(ouDriftMat B hA₀ * Sig + Sig * (ouDriftMat B hA₀)ᵀ) := by
          rw [hSigLyap, neg_neg]
        rw [hD, Matrix.neg_mul, Matrix.trace_neg, Matrix.add_mul, Matrix.trace_add,
          Matrix.mul_assoc, hSig_SigInv, Matrix.mul_one,
          Matrix.trace_mul_comm (Sig * (ouDriftMat B hA₀)ᵀ) SigInv, ← Matrix.mul_assoc,
          hSigInv_Sig, Matrix.one_mul, Matrix.trace_transpose, ouDriftMat_trace]
        ring
      linarith
    have henergy : B.τExt 0 * (∫ x, x B.iPlus ∂μ_G) +
        (B.γTilde / 2) * (((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂μ_G) +
          ((B.TPlus : ℝ) - ∫ x, (x B.iPlus) ^ 2 ∂μ_G)) = 0 := by
      have h0 := BoundaryLangevinDiffusion.integral_unscaledGeneratorAt_eq_zero_gaussian B
        hA₀ hγ hm hSigLyap hLLT isAdmissibleObservable_halfSumSq
      have hpt : ∀ x : ι → ℝ, B.unscaledGeneratorAt 0 halfSumSq x =
          B.τExt 0 * x B.iPlus +
            (B.γTilde / 2) * (((B.TMinus : ℝ) - (x B.iMinus) ^ 2) +
              ((B.TPlus : ℝ) - (x B.iPlus) ^ 2)) := fun x ↦ by
        rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hγ, zero_div, zero_mul, add_zero]
        have hcp1 : ∀ i : ι, coordPartial i halfSumSq x = x i := fun i ↦ by
          rw [halfSumSq_def]
          have h1 : coordPartial i (fun y : ι → ℝ ↦ (1 / 2 : ℝ) * ∑ j : ι, (y j) ^ 2) x =
              (1 / 2 : ℝ) * (2 * x i) := by
            rw [coordPartial_eq_deriv_update]
            have hsum : ∀ t : ℝ, (1 / 2 : ℝ) * ∑ j : ι, (Function.update x i t j) ^ 2 =
                (1 / 2 : ℝ) * t ^ 2 +
                  (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := fun t ↦ by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
              have her : ∑ j ∈ Finset.univ.erase i, (Function.update x i t j) ^ 2 =
                  ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 :=
                Finset.sum_congr rfl fun j hj ↦ by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [her]; ring
            rw [show (fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ j : ι, (Function.update x i t j) ^ 2) =
                fun t ↦ (1 / 2 : ℝ) * t ^ 2 +
                  (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 from funext hsum]
            have hd := ((hasDerivAt_pow 2 (x i)).const_mul (1 / 2 : ℝ)).add_const
              ((1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, (x j) ^ 2)
            rw [hd.deriv]; ring
          linarith
        have hcp2 : ∀ i : ι, coordPartial i (coordPartial i halfSumSq) x = 1 := fun i ↦ by
          rw [show coordPartial i halfSumSq = fun y : ι → ℝ ↦ y i from funext fun y ↦ by
            rw [coordPartial_eq_deriv_update]
            have hsum : ∀ t : ℝ, halfSumSq (Function.update y i t) =
                (1 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 :=
              fun t ↦ by
                rw [halfSumSq_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                  Function.update_self]
                have her : ∑ j ∈ Finset.univ.erase i, (Function.update y i t j) ^ 2 =
                    ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 :=
                  Finset.sum_congr rfl fun j hj ↦ by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [her]; ring
            rw [show (fun t : ℝ ↦ halfSumSq (Function.update y i t)) =
                fun t ↦ (1 / 2 : ℝ) * t ^ 2 +
                  (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 from funext hsum]
            have hd := ((hasDerivAt_pow 2 (y i)).const_mul (1 / 2 : ℝ)).add_const
              ((1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, (y j) ^ 2)
            rw [hd.deriv]; ring]
          rw [coordPartial_eq_deriv_update]
          simp
        have hdr : vecFieldAct (B.driftAt 0) halfSumSq x = B.τExt 0 * x B.iPlus := by
          rw [vecFieldAct_eq_fderiv _ (isAdmissibleObservable_halfSumSq.contDiff.differentiable
            (by simp) x)]
          have hpi : B.driftAt 0 x = ∑ i : ι, B.driftAt 0 x i • Pi.single i (1 : ℝ) := by
            ext k; simp [Pi.single_apply]
          conv_lhs => rw [hpi]
          rw [map_sum]
          have hterm : ∀ i : ι,
              fderiv ℝ halfSumSq x (B.driftAt 0 x i • Pi.single i (1 : ℝ)) =
                x i * B.A₀ x i + B.τExt 0 * (((Pi.single B.iPlus (1 : ℝ) : ι → ℝ) i) * x i) :=
            fun i ↦ by
              rw [map_smul, smul_eq_mul,
                ← coordPartial_eq_fderiv_single
                  (isAdmissibleObservable_halfSumSq.contDiff.differentiable (by simp) x) i,
                hcp1 i, BoundaryLangevinDiffusion.driftAt_apply,
                Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
          simp only [hterm, Finset.sum_add_distrib, B.sum_mul_A₀_eq_zero x, zero_add,
            ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        rw [hdr, coordOrnsteinUhlenbeck_apply, coordOrnsteinUhlenbeck_apply, hcp1, hcp1, hcp2, hcp2]
        ring
      simp_rw [hpt] at h0
      have hint_xp : Integrable (fun x : ι → ℝ ↦ x B.iPlus) μ_G :=
        (hpoly (continuous_apply B.iPlus) (hasPolynomialGrowth_eval B.iPlus)).1
      have hint_xm2 : Integrable (fun x : ι → ℝ ↦ (x B.iMinus) ^ 2) μ_G :=
        (hpoly ((continuous_apply B.iMinus).pow 2) (hasPolynomialGrowth_eval B.iMinus).sq).1
      have hint_xp2 : Integrable (fun x : ι → ℝ ↦ (x B.iPlus) ^ 2) μ_G :=
        (hpoly ((continuous_apply B.iPlus).pow 2) (hasPolynomialGrowth_eval B.iPlus).sq).1
      have h1 : Integrable (fun x : ι → ℝ ↦ (B.TMinus : ℝ) - (x B.iMinus) ^ 2) μ_G :=
        (integrable_const _).sub hint_xm2
      have h2 : Integrable (fun x : ι → ℝ ↦ (B.TPlus : ℝ) - (x B.iPlus) ^ 2) μ_G :=
        (integrable_const _).sub hint_xp2
      have h12 : Integrable
          (fun x : ι → ℝ ↦ ((B.TMinus : ℝ) - (x B.iMinus) ^ 2) +
            ((B.TPlus : ℝ) - (x B.iPlus) ^ 2)) μ_G := h1.add h2
      rw [integral_add (hint_xp.const_mul _) (h12.const_mul _),
        integral_const_mul, integral_const_mul, integral_add h1 h2,
        integral_sub (integrable_const _) hint_xm2, integral_sub (integrable_const _) hint_xp2,
        integral_const, integral_const, probReal_univ, one_smul, one_smul] at h0
      exact h0
    rw [BoundaryLangevinDiffusion.totalDissipation_apply, hγ, zero_mul, zero_add,
      hplus_val, hminus_val]
    have hTm0 : (B.TMinus : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr B.TMinus_ne_zero
    have hTp0 : (B.TPlus : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr B.TPlus_ne_zero
    have hstep1 : B.γTilde * (B.TMinus : ℝ) *
          ((∫ x, (x B.iMinus) ^ 2 ∂μ_G) / (B.TMinus : ℝ) ^ 2 - 2 / (B.TMinus : ℝ) +
            SigInv B.iMinus B.iMinus) +
        B.γTilde * (B.TPlus : ℝ) *
          ((∫ x, (x B.iPlus) ^ 2 ∂μ_G) / (B.TPlus : ℝ) ^ 2 - 2 / (B.TPlus : ℝ) +
            SigInv B.iPlus B.iPlus) =
        B.γTilde * (∫ x, (x B.iMinus) ^ 2 ∂μ_G) / (B.TMinus : ℝ) +
          B.γTilde * (∫ x, (x B.iPlus) ^ 2 ∂μ_G) / (B.TPlus : ℝ) - 4 * B.γTilde +
          B.γTilde * ((B.TMinus : ℝ) * SigInv B.iMinus B.iMinus +
            (B.TPlus : ℝ) * SigInv B.iPlus B.iPlus) := by
      field_simp; ring
    rw [hstep1, htr]
    have hEplus : B.γTilde * ∫ x, (x B.iPlus) ^ 2 ∂μ_G =
        2 * B.τExt 0 * ∫ x, x B.iPlus ∂μ_G +
          B.γTilde * ((B.TMinus : ℝ) - ∫ x, (x B.iMinus) ^ 2 ∂μ_G + (B.TPlus : ℝ)) := by
      linarith
    rw [hEplus]
    field_simp; ring
  exact ⟨⟨hprob, hf_smooth, hf_pos, hmass, hμ_with, hpoly, hfish_plus_int, hbulk_int,
    hfish_minus_int, hgen0⟩, hbal⟩

/-- Complete existence and uniqueness of the smooth stationary NESS for a hypoelliptic linear-bulk
`BoundaryLangevinDiffusion` at zero bulk noise (`B.γ = 0`). -/
theorem BoundaryLangevinDiffusion.exists_unique_stationaryNESS_of_gamma_eq_zero
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (hγ : B.γ = 0) :
    ∃ (μ_ss : Measure (ι → ℝ)) (f_ss : (ι → ℝ) → ℝ),
      IsStationaryLangevinNESS B μ_ss f_ss ∧
      ∀ ν : Measure (ι → ℝ), IsGeneratorStationaryMeasure B ν → ν = μ_ss := by
  obtain ⟨m, Sig, Q₀, hm, _, hSigLyap, hSigPos, hQ₀T, hQ₀lyap, hQ₀pos⟩ :=
    exists_stationary_mean_and_cov B hA₀ hX hγ
  obtain ⟨L, L_inv, SigInv, hLLT, _, hLinv_L, _, hSigInv, _, _, _⟩ :=
    exists_cov_factor hSigPos
  let μ_G : Measure (ι → ℝ) := Measure.map (affineFwd L m) (gaussianRefMeasure ι 1)
  let f_G : (ι → ℝ) → ℝ := fun x ↦ gaussianPushDensity L L_inv m x / gaussianRefDensity ι B.TPlus x
  have hness : IsStationaryLangevinNESS B μ_G f_G :=
    (isStationaryLangevinNESS_gaussian B hA₀ hX hγ hm hSigLyap hLLT hLinv_L hSigInv).1
  refine ⟨μ_G, f_G, hness, fun ν hν ↦ ?_⟩
  have : Nonempty ι := B.nonempty_index
  have : IsProbabilityMeasure ν := hν.1
  have hnorm : Integrable (fun x : ι → ℝ ↦ ‖x‖) ν :=
    B.integrable_of_hasPolynomialGrowth_of_compactly_supported hA₀ hX
      (fun φ hφ hs ↦ hν.integral_unscaledGeneratorAt_eq_zero
        (IsAdmissibleObservable.of_hasCompactSupport hφ hs))
      continuous_norm ⟨1, 1, zero_le_one, fun x ↦ by simp⟩
  have hcos : ∀ η : ι → ℝ,
      ∫ x, affineGenerator (ouDriftMat B hA₀) (B.τExt 0 • Pi.single B.iPlus 1)
        (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) (ouDiffMat B)
        (fun y ↦ Real.cos (η ⬝ᵥ y)) x ∂ν = 0 := fun η ↦ by
    have h0 := hν.integral_unscaledGeneratorAt_eq_zero (isAdmissibleObservable_cos_dotProduct η)
    have hcd : ContDiff ℝ 2 (fun y : ι → ℝ ↦ Real.cos (η ⬝ᵥ y)) :=
      (isAdmissibleObservable_cos_dotProduct η).contDiff.of_le (by simp)
    simp_rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_zero_eq_affineGenerator B hA₀ hγ hcd]
      at h0
    exact h0
  have hsin : ∀ η : ι → ℝ,
      ∫ x, affineGenerator (ouDriftMat B hA₀) (B.τExt 0 • Pi.single B.iPlus 1)
        (fun _ : Empty ↦ (0 : Matrix ι ι ℝ)) (ouDiffMat B)
        (fun y ↦ Real.sin (η ⬝ᵥ y)) x ∂ν = 0 := fun η ↦ by
    have h0 := hν.integral_unscaledGeneratorAt_eq_zero (isAdmissibleObservable_sin_dotProduct η)
    have hcd : ContDiff ℝ 2 (fun y : ι → ℝ ↦ Real.sin (η ⬝ᵥ y)) :=
      (isAdmissibleObservable_sin_dotProduct η).contDiff.of_le (by simp)
    simp_rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_zero_eq_affineGenerator B hA₀ hγ hcd]
      at h0
    exact h0
  exact eq_affineGaussian_of_affineGenerator_stationary
    hm hSigLyap hLLT hQ₀T hQ₀lyap hQ₀pos hnorm hcos hsin

end ZeroGammaLangevinNESS

end PaperLib.ProbabilityTheory
