/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PaperLib.Statistics.Bayesian.OrdinaryKriging

import Mathlib.LinearAlgebra.Vandermonde
import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import TauCeti.Analysis.Bochner.Gaussian.Measure

/-!
# Gaussian ARD Kernel Strict Positivity, Spatial Kriging, and Nullspace Projection Conditioning

This module establishes Bochner–Schoenberg strict positive definiteness of isotropic and
anisotropic squared-exponential (ARD Gaussian) covariance kernels on distinct spatial points,
specializes simple and ordinary kriging to ARD Gaussian fields without external determinant
hypotheses, and develops conditioning of finite-mode random fields by orthogonal Hilbert projection
onto the observation nullspace (`Submodule.starProjection`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.ardGaussianCov`, `PaperLib.ProbabilityTheory.ardGaussianCorr`,
  `PaperLib.ProbabilityTheory.ardGaussianMatrix`: anisotropic squared-exponential (ARD Gaussian)
  covariance kernel, unit-amplitude correlation kernel, and Gram matrix.
* `PaperLib.ProbabilityTheory.ardSimpleKriging`,
  `PaperLib.ProbabilityTheory.ardSimpleKrigingVar`,
  `PaperLib.ProbabilityTheory.ardOrdinaryKriging`: spatial ARD simple and ordinary kriging
  predictors and predictive variance.
* `PaperLib.ProbabilityTheory.obsFeatureMatrix`, `PaperLib.ProbabilityTheory.obsFeatureCLM`,
  `PaperLib.ProbabilityTheory.nullspaceProjCLM`,
  `PaperLib.ProbabilityTheory.nullspaceConditionedField`: observation feature operator,
  orthogonal nullspace projector, and nullspace-conditioned field.

## Main results

* `PaperLib.ProbabilityTheory.posDef_rexp_neg_mul_sq_norm_of_injective`,
  `PaperLib.ProbabilityTheory.posDef_sq_mul_rexp_neg_mul_sq_norm_of_injective`: Bochner–Schoenberg
  strict positive definiteness of isotropic Gaussian Gram matrices on injective point families.
* `PaperLib.ProbabilityTheory.posSemidef_ardGaussianMatrix`,
  `PaperLib.ProbabilityTheory.posDef_ardGaussianMatrix`,
  `PaperLib.ProbabilityTheory.posDef_ardGaussianMatrix_iff`,
  `PaperLib.ProbabilityTheory.det_ardGaussianMatrix_pos`,
  `PaperLib.ProbabilityTheory.isUnit_ardGaussianMatrix`: unconditional positive semidefiniteness
  and sharp injectivity characterization of ARD Gaussian positive definiteness.
* `PaperLib.ProbabilityTheory.ardSimpleKriging_pts_eq`,
  `PaperLib.ProbabilityTheory.ardOrdinaryKriging_pts_eq`,
  `PaperLib.ProbabilityTheory.ardSimpleKrigingVar_pts_eq_zero`,
  `PaperLib.ProbabilityTheory.ardSimpleKrigingVar_nonneg`,
  `PaperLib.ProbabilityTheory.ardSimpleKrigingVar_pos`: exact training-site interpolation, variance
  nonnegativity, and strict off-site predictive variance positivity.
* `PaperLib.ProbabilityTheory.norm_sub_eq_norm_sub_nullspaceProjCLM_iff`,
  `PaperLib.ProbabilityTheory.nullspaceProjCLM_eq_toEuclideanLin`,
  `PaperLib.ProbabilityTheory.nullspaceConditionedField_xObs_eq`,
  `PaperLib.ProbabilityTheory.exp_nullspaceConditionedField_ardOrdinaryKriging_xObs`: Hilbert
  closest-point optimality, closed-form normal-equation projector formula, and exact linear and
  exponential site conditioning.

## References

* C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, ISBN 978-0-262-18253-9.
* N. A. C. Cressie, *Statistics for Spatial Data*, John Wiley & Sons, 1993,
  doi:10.1002/9781119115151.
* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999,
  ISBN 978-0-387-98629-6.

## Tags

Gaussian process, ARD kernel, squared-exponential kernel, positive definite matrix, kriging,
nullspace projection, conditional simulation
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix Real InnerProductSpace

public section

namespace PaperLib.ProbabilityTheory

/-! ### 1. Strict positive definiteness of isotropic and ARD Gaussian kernels -/

section IsotropicGaussianPosDef

private lemma exists_forall_inner_ne_zero_aux {W I : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [Finite I] {u : I → W} (hu : ∀ i, u i ≠ 0) :
    ∃ z : W, ∀ i, ⟪u i, z⟫_ℝ ≠ 0 := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hfin : ∀ m (v : Fin m → W), (∀ k, v k ≠ 0) → ∃ z : W, ∀ k, ⟪v k, z⟫_ℝ ≠ 0 := by
    intro m
    induction m with
    | zero => exact fun _ _ ↦ ⟨0, fun k ↦ Fin.elim0 k⟩
    | succ m ih =>
      intro v hv
      obtain ⟨z₀, hz₀⟩ := ih (fun k : Fin m ↦ v k.castSucc) (fun k ↦ hv k.castSucc)
      let bad : Fin (m + 1) → ℝ := fun k ↦ -⟪v k, z₀⟫_ℝ / ⟪v k, v (Fin.last m)⟫_ℝ
      have hcard : ((Finset.univ : Finset (Fin (m + 1))).image bad).card <
          ((Finset.range (m + 2)).image (Nat.cast : ℕ → ℝ)).card := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Finset.card_image_le.trans_lt (by simp)
      obtain ⟨t, _, ht_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨z₀ + t • v (Fin.last m), fun k hzero ↦ ?_⟩
      rw [inner_add_right, inner_smul_right] at hzero
      by_cases hsl : ⟪v k, v (Fin.last m)⟫_ℝ = 0
      · rw [hsl, mul_zero, add_zero] at hzero
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · exact hz₀ j hzero
        · exact hv (Fin.last m) (inner_self_eq_zero.mp hsl)
      · exact ht_not_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by
          dsimp [bad]; rw [div_eq_iff hsl]; linarith⟩)
  let e := (Fintype.equivFin I).symm
  obtain ⟨z, hz⟩ := hfin (Fintype.card I) (fun k ↦ u (e k)) (fun k ↦ hu (e k))
  exact ⟨z, fun i ↦ by simpa using hz (e.symm i)⟩

private lemma hasDerivAt_sum_cexp_line {m : ℕ} (α d : Fin m → ℂ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : Fin m, d i * α i ^ k * Complex.exp (α i * (s : ℂ)))
      (∑ i : Fin m, d i * α i ^ (k + 1) * Complex.exp (α i * (t : ℂ))) t := by
  have hterm (i : Fin m) :
      HasDerivAt (fun s : ℝ ↦ d i * α i ^ k * Complex.exp (α i * (s : ℂ)))
        (d i * α i ^ (k + 1) * Complex.exp (α i * (t : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ α i * (s : ℂ)) (α i) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (α i)
    have heq : d i * α i ^ k * (Complex.exp (α i * (t : ℂ)) * α i) =
        d i * α i ^ (k + 1) * Complex.exp (α i * (t : ℂ)) := by ring
    exact heq ▸ h1.cexp.const_mul (d i * α i ^ k)
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun i _ ↦ hterm i
  have hfun : (∑ i : Fin m, fun s : ℝ ↦ d i * α i ^ k * Complex.exp (α i * (s : ℂ))) =
      fun s : ℝ ↦ ∑ i : Fin m, d i * α i ^ k * Complex.exp (α i * (s : ℂ)) := by
    ext s; simp [Finset.sum_apply]
  exact hfun ▸ hsum

private lemma eq_zero_of_sum_cexp_eq_zero_forall {m : ℕ} {α : Fin m → ℂ}
    (hα : Function.Injective α) {d : Fin m → ℂ}
    (hsum : ∀ t : ℝ, ∑ i : Fin m, d i * Complex.exp (α i * (t : ℂ)) = 0) : d = 0 := by
  have hk : ∀ (k : ℕ) (t : ℝ), ∑ i : Fin m, d i * α i ^ k * Complex.exp (α i * (t : ℂ)) = 0 := by
    intro k
    induction k with
    | zero => exact fun t ↦ by simpa using hsum t
    | succ k ih =>
      intro t
      have hzero_fun : (fun s : ℝ ↦ ∑ i : Fin m, d i * α i ^ k * Complex.exp (α i * (s : ℂ))) =
          fun _ ↦ (0 : ℂ) := funext ih
      exact (hasDerivAt_sum_cexp_line α d k t).deriv.symm.trans (by rw [hzero_fun, deriv_const])
  exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hα fun k ↦ by simpa using hk (k : ℕ) 0

private lemma isOpenPosMeasure_stdGaussian (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] :
    (stdGaussian W).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  let b := stdOrthonormalBasis ℝ W
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  have hcont : Continuous (fun x : Fin (Module.finrank ℝ W) → ℝ ↦ ∑ i, x i • b i) := by fun_prop
  exact hcont.isOpenPosMeasure_map fun q ↦ ⟨fun i ↦ ⟪b i, q⟫_ℝ, b.sum_repr' q⟩

/-- **Bochner–Schoenberg strict positive definiteness of the isotropic Gaussian kernel**: on any
real inner-product space $V$ and finite index type $n$, for every $c > 0$ and injective family
`pts : n → V`, the Gram matrix `(i, j) ↦ exp (-c ‖pts i - pts j‖²)` is positive definite. -/
theorem posDef_rexp_neg_mul_sq_norm_of_injective {V n : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Finite n] {c : ℝ} (hc : 0 < c) {pts : n → V}
    (hinj : Function.Injective pts) :
    (Matrix.of fun i j : n ↦ Real.exp (-(c * ‖pts i - pts j‖ ^ 2))).PosDef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range pts)
  have : FiniteDimensional ℝ W := .span_of_finite ℝ (Set.finite_range pts)
  let mW : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  let p : n → W := fun i ↦ ⟨pts i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hp_inj : Function.Injective p := fun i j hij ↦ hinj (congrArg Subtype.val hij)
  let s : ℝ := √(2 * c) / (2 * Real.pi)
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  let ν : Measure W := (stdGaussian W).map (s • ·)
  have : (stdGaussian W).IsOpenPosMeasure := isOpenPosMeasure_stdGaussian W
  have : ν.IsOpenPosMeasure :=
    Continuous.isOpenPosMeasure_map (by fun_prop) fun q ↦ ⟨s⁻¹ • q, smul_inv_smul₀ hs_pos.ne' q⟩
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i j; simp [norm_sub_rev], fun w hw ↦ ?_⟩
  let Φ : W → ℂ := fun q ↦ ∑ j : n, (w j : ℂ) * TauCeti.fourierAtom (-p j) q
  let Ψ : W → ℝ := fun q ↦ ‖Φ q‖ ^ 2
  have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (TauCeti.continuous_fourierAtom (-p j))
  have hΨ_cont : Continuous Ψ := (continuous_norm.comp hΦ_cont).pow 2
  have hΨ_int : Integrable Ψ ν := by
    refine (integrable_const ((∑ j : n, ‖(w j : ℂ)‖) ^ 2)).mono'
      hΨ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖∑ j : n, (w j : ℂ) * TauCeti.fourierAtom (-p j) q‖
        ≤ ∑ j : n, ‖(w j : ℂ) * TauCeti.fourierAtom (-p j) q‖ := norm_sum_le _ _
      _ = ∑ j : n, ‖(w j : ℂ)‖ := by simp only [norm_mul, TauCeti.norm_fourierAtom, mul_one]
  have hquad : star w ⬝ᵥ ((Matrix.of fun i j : n ↦
      Real.exp (-(c * ‖pts i - pts j‖ ^ 2))) *ᵥ w) = ∫ q, Ψ q ∂ν := by
    apply Complex.ofReal_injective; rw [← integral_complex_ofReal]
    have hpt (q : W) : ((Ψ q : ℝ) : ℂ) =
        ∑ i : n, ∑ j : n, (w i : ℂ) * (w j : ℂ) * TauCeti.fourierAtom (p i - p j) q := by
      dsimp [Ψ, Φ]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hatom : starRingEnd ℂ (TauCeti.fourierAtom (-p i) q) *
          TauCeti.fourierAtom (-p j) q = TauCeti.fourierAtom (p i - p j) q := by
        simp only [TauCeti.fourierAtom_apply, inner_neg_right, inner_sub_right, Complex.ofReal_neg,
          Complex.ofReal_sub, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_neg, map_ofNat,
          Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      rw [map_mul, Complex.conj_ofReal, ← hatom]; ring
    have hint (i j : n) : Integrable
        (fun q ↦ (w i : ℂ) * (w j : ℂ) * TauCeti.fourierAtom (p i - p j) q) ν :=
      (TauCeti.integrable_fourierAtom ν (p i - p j)).const_mul _
    simp_rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have hrep := TauCeti.integral_fourierAtom_map_smul_stdGaussian (V := W) hc.le (p i - p j)
    dsimp [ν, s]; rw [hrep]
    have hnorm_eq : (-(c * ‖pts i - pts j‖ ^ 2) : ℝ) = -(c * ‖p i - p j‖ ^ 2) := rfl
    rw [hnorm_eq, Complex.ofReal_neg]; ring
  rw [hquad]
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun hzero ↦ ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hΨ_int).mp hzero.symm
  have hΨ0 : Ψ = 0 := (Continuous.ae_eq_iff_eq ν hΨ_cont continuous_const).mp hae
  have hΦ0 (q : W) : Φ q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hΨ0 q))
  obtain ⟨u, hu⟩ := exists_forall_inner_ne_zero_aux
    (u := fun ab : {ab : n × n // ab.1 ≠ ab.2} ↦ p ab.1.1 - p ab.1.2)
    (fun ab ↦ sub_ne_zero.mpr fun h ↦ ab.2 (hp_inj h))
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let α : Fin (Fintype.card n) → ℂ :=
    fun k ↦ 2 * (Real.pi : ℂ) * Complex.I * (⟪p (e k), u⟫_ℝ : ℂ)
  have hα : Function.Injective α := fun k₁ k₂ hk ↦ by
    by_contra hne
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hinner_eq := Complex.ofReal_injective (mul_left_cancel₀ h2pi hk)
    exact hu ⟨(e k₁, e k₂), e.injective.ne hne⟩ (by rw [inner_sub_left, hinner_eq, sub_self])
  have hline (t : ℝ) :
      ∑ k : Fin (Fintype.card n), (w (e k) : ℂ) * Complex.exp (α k * (t : ℂ)) = 0 := by
    have hval := hΦ0 (t • u); dsimp [Φ] at hval
    rw [← e.sum_comp (fun j ↦ (w j : ℂ) * TauCeti.fourierAtom (-p j) (t • u))] at hval
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hval
    rw [TauCeti.fourierAtom_apply]; congr 2
    simp only [α, inner_neg_right, inner_smul_left, RCLike.conj_to_real, real_inner_comm u,
      Complex.ofReal_mul, Complex.ofReal_neg]; ring
  have hd0 := eq_zero_of_sum_cexp_eq_zero_forall hα hline
  exact hw (funext fun i ↦ Complex.ofReal_injective (by simpa using congrFun hd0 (e.symm i)))

/-- **Scaled isotropic Gaussian Gram matrix strict positive definiteness**: for $\sigma \ne 0$,
$c > 0$, and injective `pts : n → V`, `(i, j) ↦ σ ^ 2 * exp (-c ‖pts i - pts j‖²)` is `PosDef`. -/
theorem posDef_sq_mul_rexp_neg_mul_sq_norm_of_injective {V n : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Finite n] {σ : ℝ} (hσ : σ ≠ 0) {c : ℝ} (hc : 0 < c)
    {pts : n → V} (hinj : Function.Injective pts) :
    (Matrix.of fun i j : n ↦ σ ^ 2 * Real.exp (-(c * ‖pts i - pts j‖ ^ 2))).PosDef := by
  convert (posDef_rexp_neg_mul_sq_norm_of_injective hc hinj).smul (sq_pos_of_ne_zero hσ) using 1
  ext i j; simp [smul_eq_mul]

end IsotropicGaussianPosDef

section ARDGaussianKernel

/-- Anisotropic squared-exponential (ARD Gaussian) covariance kernel on `EuclideanSpace ℝ (Fin d)`:
$k_{\sigma, L}(x, y) = \sigma^2 \exp\bigl(-\sum_{r=0}^{d-1} (x_r - y_r)^2 / (2 L_r^2)\bigr)$. -/
@[expose]
noncomputable def ardGaussianCov {d : ℕ} (σ : ℝ) (L : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ ^ 2 * Real.exp (-∑ r : Fin d, (x r - y r) ^ 2 / (2 * (L r) ^ 2))

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.ardGaussianCov`. -/
@[grind =]
lemma ardGaussianCov_apply {d : ℕ} (σ : ℝ) (L : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCov σ L x y =
      σ ^ 2 * Real.exp (-∑ r : Fin d, (x r - y r) ^ 2 / (2 * (L r) ^ 2)) := rfl

/-- Unit-amplitude ARD Gaussian correlation kernel $\rho_L = k_{1, L}$. -/
@[expose]
noncomputable def ardGaussianCorr {d : ℕ} (L : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := ardGaussianCov 1 L

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.ardGaussianCorr`. -/
@[grind =]
lemma ardGaussianCorr_apply {d : ℕ} (L : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ardGaussianCorr L x y = ardGaussianCov 1 L x y := rfl

/-- ARD Gaussian covariance Gram matrix $K_{\sigma, L}(p)_{i, j} = k_{\sigma, L}(p_i, p_j)$. -/
@[expose]
noncomputable def ardGaussianMatrix {d : ℕ} {n : Type*} (σ : ℝ) (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ardGaussianCov σ L (pts i) (pts j)

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.ardGaussianMatrix`. -/
@[simp, grind =]
lemma ardGaussianMatrix_apply {d : ℕ} {n : Type*} (σ : ℝ) (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) (i j : n) :
    ardGaussianMatrix σ L pts i j = ardGaussianCov σ L (pts i) (pts j) := rfl

/-- Diagonal evaluation of the ARD Gaussian covariance kernel: $k_{\sigma, L}(x, x) = \sigma^2$. -/
@[simp]
theorem ardGaussianCov_self {d : ℕ} (σ : ℝ) (L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCov σ L x x = σ ^ 2 := by
  simp [ardGaussianCov_apply]

/-- Diagonal evaluation of the ARD Gaussian correlation kernel: $\rho_L(x, x) = 1$. -/
@[simp]
theorem ardGaussianCorr_self {d : ℕ} (L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCorr L x x = 1 := by
  simp [ardGaussianCorr_apply]

/-- At zero marginal amplitude $\sigma = 0$, the ARD Gaussian covariance kernel vanishes. -/
@[simp]
theorem ardGaussianCov_zero_sigma {d : ℕ} (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCov 0 L x y = 0 := by
  simp [ardGaussianCov_apply]

/-- Sign invariance of the ARD Gaussian covariance kernel in the amplitude $\sigma$. -/
@[simp]
theorem ardGaussianCov_neg_sigma {d : ℕ} (σ : ℝ) (L : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCov (-σ) L x y = ardGaussianCov σ L x y := by
  simp [ardGaussianCov_apply]

/-- Symmetry of the ARD Gaussian covariance kernel: $k_{\sigma, L}(x, y) = k_{\sigma, L}(y, x)$. -/
theorem ardGaussianCov_symm {d : ℕ} (σ : ℝ) (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCov σ L x y = ardGaussianCov σ L y x := by
  simp only [ardGaussianCov_apply]; congr 3; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of the ARD Gaussian correlation kernel: $\rho_L(x, y) = \rho_L(y, x)$. -/
theorem ardGaussianCorr_symm {d : ℕ} (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCorr L x y = ardGaussianCorr L y x := ardGaussianCov_symm 1 L x y

/-- The ARD Gaussian covariance kernel is everywhere nonnegative. -/
theorem ardGaussianCov_nonneg {d : ℕ} (σ : ℝ) (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ardGaussianCov σ L x y := by rw [ardGaussianCov_apply]; positivity

/-- Strict positivity of the ARD Gaussian covariance kernel for $\sigma \ne 0$. -/
theorem ardGaussianCov_pos {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (L : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < ardGaussianCov σ L x y := by
  rw [ardGaussianCov_apply]
  exact mul_pos (sq_pos_of_ne_zero hσ) (Real.exp_pos _)

/-- Strict positivity of the ARD Gaussian correlation kernel. -/
theorem ardGaussianCorr_pos {d : ℕ} (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < ardGaussianCorr L x y :=
  ardGaussianCov_pos one_ne_zero L x y

/-- The ARD Gaussian covariance kernel never exceeds the marginal variance $\sigma^2$. -/
theorem ardGaussianCov_le_sq {d : ℕ} (σ : ℝ) (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCov σ L x y ≤ σ ^ 2 := by
  rw [ardGaussianCov_apply]
  have hexp : Real.exp (-∑ r : Fin d, (x r - y r) ^ 2 / (2 * (L r) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, Right.neg_nonpos_iff]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  exact (mul_le_mul_of_nonneg_left hexp (sq_nonneg σ)).trans_eq (mul_one _)

/-- Unit upper bound $\rho_L(x, y) \le 1$ on the ARD Gaussian correlation kernel. -/
theorem ardGaussianCorr_le_one {d : ℕ} (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCorr L x y ≤ 1 := by
  rw [ardGaussianCorr_apply]
  exact (ardGaussianCov_le_sq 1 L x y).trans_eq (one_pow 2)

/-- Uniform amplitude bound $|k_{\sigma, L}(x, y)| \le \sigma^2$. -/
theorem abs_ardGaussianCov_le {d : ℕ} (σ : ℝ) (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    |ardGaussianCov σ L x y| ≤ σ ^ 2 := by
  rw [abs_of_nonneg (ardGaussianCov_nonneg σ L x y)]; exact ardGaussianCov_le_sq σ L x y

/-- Joint continuity of `PaperLib.ProbabilityTheory.ardGaussianCov` on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
@[fun_prop]
theorem continuous_ardGaussianCov {d : ℕ} (σ : ℝ) (L : Fin d → ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ardGaussianCov σ L p.1 p.2) := by
  simp only [ardGaussianCov_apply]
  have hcoord : ∀ r : Fin d,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (p.1 r - p.2 r) ^ 2 / (2 * (L r) ^ 2)) := by
    intro r
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 r) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).comp continuous_fst
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 r) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).comp continuous_snd
    exact ((h1.sub h2).pow 2).div_const _
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_finsetSum Finset.univ
    (fun r _ ↦ hcoord r)).neg)

/-- Joint continuity of `PaperLib.ProbabilityTheory.ardGaussianCorr` on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
@[fun_prop]
theorem continuous_ardGaussianCorr {d : ℕ} (L : Fin d → ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ardGaussianCorr L p.1 p.2) :=
  continuous_ardGaussianCov 1 L

/-- Isotropic reduction: when all coordinate correlation lengths equal $\ell$,
$k_{\sigma, (\ell, \dots, \ell)}(x, y) = \sigma^2 \exp(-\|x - y\|_2^2 / (2\ell^2))$. -/
theorem ardGaussianCov_const {d : ℕ} (σ ℓ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCov σ (fun _ ↦ ℓ) x y = σ ^ 2 * Real.exp (-(‖x - y‖ ^ 2 / (2 * ℓ ^ 2))) := by
  rw [ardGaussianCov_apply, EuclideanSpace.norm_sq_eq (x - y), Finset.sum_div]
  congr 3
  exact Finset.sum_congr rfl fun r _ ↦ by simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private noncomputable def ardScaleMap {d : ℕ} (L : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r ↦ x r / (√2 * L r)

private lemma ardScaleMap_norm_sub_sq {d : ℕ} (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖ardScaleMap L x - ardScaleMap L y‖ ^ 2 = ∑ r : Fin d, (x r - y r) ^ 2 / (2 * (L r) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [ardScaleMap, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [← sub_div, div_pow, mul_pow, Real.sq_sqrt zero_le_two]

private lemma ardGaussianCov_eq_ardScaleMap {d : ℕ} (σ : ℝ) (L : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ardGaussianCov σ L x y = σ ^ 2 * Real.exp (-(1 * ‖ardScaleMap L x - ardScaleMap L y‖ ^ 2)) := by
  rw [one_mul, ardScaleMap_norm_sub_sq, ardGaussianCov_apply]

private lemma injective_ardScaleMap {d : ℕ} {L : Fin d → ℝ} (hL : ∀ r, 0 < L r) :
    Function.Injective (ardScaleMap L) := by
  intro x y hxy; ext r
  have hr := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z r) hxy
  simp only [ardScaleMap] at hr
  exact (div_left_inj₀ (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' (hL r).ne')).mp hr

/-- Strict off-diagonal covariance decay: when $\sigma \ne 0$, $L_r > 0$ for all $r$, and
$x \ne y$, we have $k_{\sigma, L}(x, y) < \sigma^2$. -/
theorem ardGaussianCov_lt_sq_of_ne {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {L : Fin d → ℝ}
    (hL : ∀ r, 0 < L r) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ardGaussianCov σ L x y < σ ^ 2 := by
  rw [ardGaussianCov_eq_ardScaleMap, one_mul]
  have hne : ardScaleMap L x - ardScaleMap L y ≠ 0 :=
    sub_ne_zero.mpr ((injective_ardScaleMap hL).ne hxy)
  have hexp : Real.exp (-‖ardScaleMap L x - ardScaleMap L y‖ ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  simpa using mul_lt_mul_of_pos_left hexp (sq_pos_of_ne_zero hσ)

/-- Every ARD Gaussian Gram matrix `ardGaussianMatrix σ L pts` is symmetric. -/
theorem isSymm_ardGaussianMatrix {d : ℕ} {n : Type*} (σ : ℝ) (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) : (ardGaussianMatrix σ L pts).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, ardGaussianMatrix_apply, ardGaussianMatrix_apply]
  exact ardGaussianCov_symm σ L (pts j) (pts i)

/-- Unconditional positive semidefiniteness of `ardGaussianMatrix σ L pts`. -/
theorem posSemidef_ardGaussianMatrix {d : ℕ} {n : Type*} (σ : ℝ) (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) : (ardGaussianMatrix σ L pts).PosSemidef := by
  have heq : ardGaussianMatrix σ L pts = σ ^ 2 • fun i j : n ↦
      Real.exp (-(1 * ‖ardScaleMap L (pts i) - ardScaleMap L (pts j)‖ ^ 2)) := by
    ext i j; rw [ardGaussianMatrix_apply, ardGaussianCov_eq_ardScaleMap]; rfl
  rw [heq]
  exact (Matrix.posSemidef_rexp_neg_mul_sq_norm_comp (fun i ↦ ardScaleMap L (pts i))
    zero_le_one).smul (sq_nonneg σ)

/-- **Strict positive definiteness of the ARD Gaussian Gram matrix**: when $\sigma \ne 0$,
$L_r > 0$ for every coordinate $r$, and `pts` is injective on a finite index type $n$,
`ardGaussianMatrix σ L pts` is positive definite. -/
theorem posDef_ardGaussianMatrix {d : ℕ} {n : Type*} [Finite n] {σ : ℝ} (hσ : σ ≠ 0)
    {L : Fin d → ℝ} (hL : ∀ r, 0 < L r) {pts : n → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective pts) : (ardGaussianMatrix σ L pts).PosDef := by
  have heq : ardGaussianMatrix σ L pts = Matrix.of fun i j : n ↦
      σ ^ 2 * Real.exp (-(1 * ‖(ardScaleMap L ∘ pts) i - (ardScaleMap L ∘ pts) j‖ ^ 2)) := by
    ext i j; rw [ardGaussianMatrix_apply, ardGaussianCov_eq_ardScaleMap, Matrix.of_apply]; rfl
  rw [heq]
  exact posDef_sq_mul_rexp_neg_mul_sq_norm_of_injective hσ one_pos
    ((injective_ardScaleMap hL).comp hinj)

/-- If `pts` is not injective, `ardGaussianMatrix σ L pts` is not positive definite. -/
theorem not_posDef_ardGaussianMatrix_of_not_injective {d : ℕ} {n : Type*} (σ : ℝ)
    (L : Fin d → ℝ) {pts : n → EuclideanSpace ℝ (Fin d)} (hnot : ¬ Function.Injective pts) :
    ¬ (ardGaussianMatrix σ L pts).PosDef := by
  intro hpd
  obtain ⟨i, j, hpts_eq, hij⟩ := Function.not_injective_iff.mp hnot
  have hinj_pair : Function.Injective ![i, j] := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  let v : Fin 2 → ℝ := ![1, -1]
  have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (hpd.submatrix hinj_pair)).2 hv
  have hzero : star v ⬝ᵥ (((ardGaussianMatrix σ L pts).submatrix ![i, j] ![i, j]) *ᵥ v) = 0 := by
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hpts_eq]
  linarith

/-- Sharp injectivity characterization of ARD Gaussian positive definiteness under $\sigma \ne 0$
and $L_r > 0$. -/
theorem posDef_ardGaussianMatrix_iff {d : ℕ} {n : Type*} [Finite n] {σ : ℝ} (hσ : σ ≠ 0)
    {L : Fin d → ℝ} (hL : ∀ r, 0 < L r) {pts : n → EuclideanSpace ℝ (Fin d)} :
    (ardGaussianMatrix σ L pts).PosDef ↔ Function.Injective pts :=
  ⟨fun hpd ↦ by_contra fun hnot ↦ not_posDef_ardGaussianMatrix_of_not_injective σ L hnot hpd,
    posDef_ardGaussianMatrix hσ hL⟩

/-- Under $\sigma \ne 0$, $L_r > 0$, and injective `pts`, `0 < (ardGaussianMatrix σ L pts).det`. -/
theorem det_ardGaussianMatrix_pos {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {σ : ℝ}
    (hσ : σ ≠ 0) {L : Fin d → ℝ} (hL : ∀ r, 0 < L r) {pts : n → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective pts) : 0 < (ardGaussianMatrix σ L pts).det :=
  (posDef_ardGaussianMatrix hσ hL hinj).det_pos

/-- Under $\sigma \ne 0$, $L_r > 0$, and injective `pts`, `(ardGaussianMatrix σ L pts).det` is a
unit in $\mathbb{R}$. -/
theorem isUnit_det_ardGaussianMatrix {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {σ : ℝ}
    (hσ : σ ≠ 0) {L : Fin d → ℝ} (hL : ∀ r, 0 < L r) {pts : n → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective pts) : IsUnit (ardGaussianMatrix σ L pts).det :=
  (det_ardGaussianMatrix_pos hσ hL hinj).ne'.isUnit

/-- Under $\sigma \ne 0$, $L_r > 0$, and injective `pts`, `ardGaussianMatrix σ L pts` is a matrix
unit (invertible). -/
theorem isUnit_ardGaussianMatrix {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {σ : ℝ}
    (hσ : σ ≠ 0) {L : Fin d → ℝ} (hL : ∀ r, 0 < L r) {pts : n → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective pts) : IsUnit (ardGaussianMatrix σ L pts) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_ardGaussianMatrix hσ hL hinj)

end ARDGaussianKernel

/-! ### 2. Spatial simple and ordinary kriging under ARD Gaussian covariance -/

private lemma ardGaussianMatrix_sumElim_eq_fromBlocks {d : ℕ} {n : Type*} (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ardGaussianMatrix 1 L (Sum.elim pts (fun _ : Fin 1 ↦ x)) =
      Matrix.fromBlocks (ardGaussianMatrix 1 L pts)
        (Matrix.replicateCol (Fin 1) (fun i ↦ ardGaussianCorr L (pts i) x))
        (Matrix.replicateRow (Fin 1) (fun i ↦ ardGaussianCorr L (pts i) x))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext a b
  cases a with
  | inl i => cases b with
    | inl _ => rfl
    | inr _ => simp [ardGaussianMatrix_apply, ardGaussianCorr_apply]
  | inr k =>
    fin_cases k
    cases b with
    | inl j =>
      simp only [ardGaussianMatrix_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.replicateRow_apply, ardGaussianCorr_apply]
      exact ardGaussianCov_symm 1 L x (pts j)
    | inr m => fin_cases m; simp [ardGaussianMatrix_apply]

section SpatialARDKriging

variable {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- Spatial simple kriging predictor at target point `x` under ARD Gaussian correlation lengths `L`,
observation sites `pts`, observed values `y`, and known prior mean `μ`. -/
@[expose]
noncomputable def ardSimpleKriging (L : Fin d → ℝ) (pts : n → EuclideanSpace ℝ (Fin d))
    (y : n → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  simpleKrigingMean (ardGaussianMatrix 1 L pts) (fun i ↦ ardGaussianCorr L (pts i) x) y μ

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.ardSimpleKriging`. -/
@[grind =]
lemma ardSimpleKriging_apply (L : Fin d → ℝ) (pts : n → EuclideanSpace ℝ (Fin d))
    (y : n → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ardSimpleKriging L pts y μ x =
      simpleKrigingMean (ardGaussianMatrix 1 L pts) (fun i ↦ ardGaussianCorr L (pts i) x) y μ := rfl

/-- Spatial simple kriging predictive variance at target point `x` under amplitude `σ`, ARD
correlation lengths `L`, and observation sites `pts`. -/
@[expose]
noncomputable def ardSimpleKrigingVar (σ : ℝ) (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  simpleKrigingVar (ardGaussianMatrix 1 L pts) (fun i ↦ ardGaussianCorr L (pts i) x) (σ ^ 2)

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.ardSimpleKrigingVar`. -/
@[grind =]
lemma ardSimpleKrigingVar_apply (σ : ℝ) (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ardSimpleKrigingVar σ L pts x = simpleKrigingVar (ardGaussianMatrix 1 L pts)
      (fun i ↦ ardGaussianCorr L (pts i) x) (σ ^ 2) := rfl

/-- Spatial ordinary kriging predictor at target point `x`, plugging `ordinaryKrigingMean` into
`ardSimpleKriging`. -/
@[expose]
noncomputable def ardOrdinaryKriging (L : Fin d → ℝ) (pts : n → EuclideanSpace ℝ (Fin d))
    (y : n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ardSimpleKriging L pts y (ordinaryKrigingMean (ardGaussianMatrix 1 L pts) y) x

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.ardOrdinaryKriging`. -/
@[grind =]
lemma ardOrdinaryKriging_apply (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) (y : n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ardOrdinaryKriging L pts y x = simpleKrigingMean (ardGaussianMatrix 1 L pts)
      (fun i ↦ ardGaussianCorr L (pts i) x) y
      (ordinaryKrigingMean (ardGaussianMatrix 1 L pts) y) := rfl

/-- For a constant observation vector $y = \mu \mathbf{1}$, `ardSimpleKriging` reproduces $\mu$. -/
@[simp]
theorem ardSimpleKriging_const_obs (L : Fin d → ℝ) (pts : n → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ardSimpleKriging L pts (μ • fun _ ↦ 1) μ x = μ :=
  simpleKrigingMean_const_obs _ _ _

/-- At zero amplitude $\sigma = 0$, the ARD simple kriging predictive variance vanishes. -/
@[simp]
theorem ardSimpleKrigingVar_zero_sigma (L : Fin d → ℝ) (pts : n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ardSimpleKrigingVar 0 L pts x = 0 := by
  simp [ardSimpleKrigingVar_apply]

/-- **Exact training-site interpolation for spatial ARD simple kriging**: when $L_r > 0$ for all
$r$ and `pts` is injective, `ardSimpleKriging L pts y μ (pts i) = y i` for every $i \in n$. -/
theorem ardSimpleKriging_pts_eq {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {pts : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective pts)
    (y : n → ℝ) (μ : ℝ) (i : n) : ardSimpleKriging L pts y μ (pts i) = y i := by
  rw [ardSimpleKriging_apply]
  exact simpleKrigingMean_col_eq (det_ardGaussianMatrix_pos one_ne_zero hL hinj).ne' y μ i

/-- **Exact training-site interpolation for spatial ARD ordinary kriging**: when $L_r > 0$ for all
$r$ and `pts` is injective, `ardOrdinaryKriging L pts y (pts i) = y i` for every $i \in n$. -/
theorem ardOrdinaryKriging_pts_eq {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {pts : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective pts) (y : n → ℝ) (i : n) :
    ardOrdinaryKriging L pts y (pts i) = y i :=
  ardSimpleKriging_pts_eq hL hinj y (ordinaryKrigingMean (ardGaussianMatrix 1 L pts) y) i

/-- **Exact vanishing of ARD simple kriging variance at training sites**: when $L_r > 0$ for all
$r$ and `pts` is injective, `ardSimpleKrigingVar σ L pts (pts i) = 0` for every $i \in n$. -/
theorem ardSimpleKrigingVar_pts_eq_zero (σ : ℝ) {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {pts : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective pts) (i : n) :
    ardSimpleKrigingVar σ L pts (pts i) = 0 := by
  rw [ardSimpleKrigingVar_apply]
  exact simpleKrigingVar_col_eq_zero (det_ardGaussianMatrix_pos one_ne_zero hL hinj).ne'
    (by simp [ardGaussianMatrix_apply]) (σ ^ 2)

/-- Identification of `ardOrdinaryKriging` with `krigingMean` at `constDesign n`. -/
theorem ardOrdinaryKriging_eq_krigingMean (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) (y : n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ardOrdinaryKriging L pts y x = krigingMean (ardGaussianMatrix 1 L pts) (constDesign n) y
      (fun _ ↦ 1) (fun i ↦ ardGaussianCorr L (pts i) x) :=
  (krigingMean_constDesign (isSymm_ardGaussianMatrix 1 L pts) y
    (fun i ↦ ardGaussianCorr L (pts i) x)).symm

/-- Affine location-scale equivariance of `ardSimpleKriging`. -/
theorem ardSimpleKriging_affine (L : Fin d → ℝ) (pts : n → EuclideanSpace ℝ (Fin d))
    (y : n → ℝ) (μ a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ardSimpleKriging L pts (a • y + b • (fun _ ↦ 1)) (a * μ + b) x =
      a * ardSimpleKriging L pts y μ x + b :=
  simpleKrigingMean_affine _ _ y μ a b

/-- Quadratic scale equivariance of `ardSimpleKrigingVar`. -/
theorem ardSimpleKrigingVar_scale (a σ : ℝ) (L : Fin d → ℝ)
    (pts : n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ardSimpleKrigingVar (a * σ) L pts x = a ^ 2 * ardSimpleKrigingVar σ L pts x := by
  rw [ardSimpleKrigingVar_apply, mul_pow]
  exact simpleKrigingVar_scale _ _ a (σ ^ 2)

/-- Affine location-scale equivariance of `ardOrdinaryKriging` on a nonempty injective design. -/
theorem ardOrdinaryKriging_affine [Nonempty n] {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {pts : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective pts)
    (y : n → ℝ) (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ardOrdinaryKriging L pts (a • y + b • (fun _ ↦ 1)) x =
      a * ardOrdinaryKriging L pts y x + b := by
  rw [ardOrdinaryKriging_apply, ordinaryKrigingMean_affine
    (posDef_ardGaussianMatrix one_ne_zero hL hinj) y a b]
  exact simpleKrigingMean_affine _ _ y _ a b

/-- Nonnegativity of `ardSimpleKrigingVar` when $L_r > 0$ for all $r$ and `pts` is injective. -/
theorem ardSimpleKrigingVar_nonneg (σ : ℝ) {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {pts : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective pts)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ardSimpleKrigingVar σ L pts x := by
  rw [ardSimpleKrigingVar_apply, simpleKrigingVar_def]
  refine mul_nonneg (sq_nonneg σ) ?_
  have hpsd : (Matrix.fromBlocks (ardGaussianMatrix 1 L pts)
      (Matrix.replicateCol (Fin 1) (fun i ↦ ardGaussianCorr L (pts i) x))
      (Matrix.replicateRow (Fin 1) (fun i ↦ ardGaussianCorr L (pts i) x))
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))).PosSemidef := by
    have heq1 : (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b; rfl
    rw [heq1, ← ardGaussianMatrix_sumElim_eq_fromBlocks]
    exact posSemidef_ardGaussianMatrix 1 L (Sum.elim pts (fun _ ↦ x))
  exact schurComplement_nonneg_of_fromBlocks_posSemidef
    (posDef_ardGaussianMatrix one_ne_zero hL hinj) hpsd

/-- Prior variance upper bound `ardSimpleKrigingVar σ L pts x ≤ σ ^ 2` when $L_r > 0$ for all $r$
and `pts` is injective. -/
theorem ardSimpleKrigingVar_le_sq (σ : ℝ) {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {pts : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective pts)
    (x : EuclideanSpace ℝ (Fin d)) : ardSimpleKrigingVar σ L pts x ≤ σ ^ 2 := by
  rw [ardSimpleKrigingVar_apply, simpleKrigingVar_def]
  have hinv_psd : (ardGaussianMatrix 1 L pts)⁻¹.PosSemidef :=
    (posDef_ardGaussianMatrix one_ne_zero hL hinj).posSemidef.inv
  have hquad_nn : 0 ≤ dotProduct (fun i ↦ ardGaussianCorr L (pts i) x)
      ((ardGaussianMatrix 1 L pts)⁻¹ *ᵥ (fun i ↦ ardGaussianCorr L (pts i) x)) := by
    simpa using hinv_psd.dotProduct_mulVec_nonneg (fun i ↦ ardGaussianCorr L (pts i) x)
  exact (mul_le_mul_of_nonneg_left (sub_le_self 1 hquad_nn) (sq_nonneg σ)).trans_eq (mul_one _)

/-- **Strict unobserved predictive variance positivity**: when $\sigma \ne 0$, $L_r > 0$ for all
$r$, `pts` is injective, and $x \notin \mathrm{range}(\mathrm{pts})$,
`0 < ardSimpleKrigingVar σ L pts x`. -/
theorem ardSimpleKrigingVar_pos {σ : ℝ} (hσ : σ ≠ 0) {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {pts : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective pts)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range pts) :
    0 < ardSimpleKrigingVar σ L pts x := by
  have hinj_ext : Function.Injective (Sum.elim pts (fun _ : Fin 1 ↦ x)) := by
    intro a b hab
    cases a with
    | inl i => cases b with
      | inl _ => exact congrArg Sum.inl (hinj hab)
      | inr _ => exact False.elim (hx ⟨i, hab⟩)
    | inr k =>
      fin_cases k
      cases b with
      | inl j => exact False.elim (hx ⟨j, hab.symm⟩)
      | inr m => fin_cases m; rfl
  have hB : (Matrix.fromBlocks (ardGaussianMatrix 1 L pts)
      (Matrix.replicateCol (Fin 1) (fun i ↦ ardGaussianCorr L (pts i) x))
      (Matrix.replicateRow (Fin 1) (fun i ↦ ardGaussianCorr L (pts i) x))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
    rw [← ardGaussianMatrix_sumElim_eq_fromBlocks]
    exact posDef_ardGaussianMatrix one_ne_zero hL hinj_ext
  rw [ardSimpleKrigingVar_apply]
  exact simpleKrigingVar_pos_of_fromBlocks_posDef hB (sq_pos_of_ne_zero hσ)

end SpatialARDKriging

/-! ### 3. Conditioning by orthogonal nullspace projection -/

section NullspaceConditioningMatrix

variable {X : Type*} {N : ℕ} {n : Type*}

/-- Observation feature matrix $A_{\psi, x_{\mathrm{obs}}} \in \mathbb{R}^{n \times N}$ with
entries $(A_{\psi, x_{\mathrm{obs}}})_{i, k} = \psi(x_{\mathrm{obs}}(i))_k$. -/
@[expose]
def obsFeatureMatrix (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X) : Matrix n (Fin N) ℝ :=
  Matrix.of fun i k ↦ ψ (xObs i) k

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.obsFeatureMatrix`. -/
@[simp, grind =]
lemma obsFeatureMatrix_apply (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (i : n) (k : Fin N) : obsFeatureMatrix ψ xObs i k = ψ (xObs i) k := rfl

end NullspaceConditioningMatrix

section NullspaceConditioningCLM

variable {X : Type*} {N : ℕ} {n : Type*} [Fintype n]

/-- Continuous linear observation feature operator
$\mathcal{A}_{\psi, x_{\mathrm{obs}}} : \mathbb{R}^N \to \mathbb{R}^n$ sending $\theta$ to the
Euclidean vector with $i$-th coordinate $\langle \psi(x_{\mathrm{obs}}(i)), \theta \rangle_2$. -/
@[expose]
noncomputable def obsFeatureCLM (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ (WithLp.equiv 2 (n → ℝ)).symm (fun i ↦ ⟪ψ (xObs i), θ⟫_ℝ)
      map_add' := fun u v ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c u ↦ by ext i; simp [inner_smul_right] }

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.obsFeatureCLM`. -/
@[grind =]
lemma obsFeatureCLM_apply (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (θ : EuclideanSpace ℝ (Fin N)) :
    obsFeatureCLM ψ xObs θ = (WithLp.equiv 2 (n → ℝ)).symm (fun i ↦ ⟪ψ (xObs i), θ⟫_ℝ) := rfl

/-- Coordinatewise evaluation of `PaperLib.ProbabilityTheory.obsFeatureCLM`. -/
@[simp, grind =]
lemma obsFeatureCLM_apply_coord (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (θ : EuclideanSpace ℝ (Fin N)) (i : n) : obsFeatureCLM ψ xObs θ i = ⟪ψ (xObs i), θ⟫_ℝ := rfl

/-- Exact bridge between `obsFeatureCLM` and `(obsFeatureMatrix ψ xObs).toEuclideanLin`. -/
theorem obsFeatureCLM_eq_toEuclideanLin (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (θ : EuclideanSpace ℝ (Fin N)) :
    obsFeatureCLM ψ xObs θ = (obsFeatureMatrix ψ xObs).toEuclideanLin θ := by
  ext i; simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Orthogonal projection operator $\mathcal{P}_{\psi, x_{\mathrm{obs}}} : \mathbb{R}^N \to
\mathbb{R}^N$ onto $\ker \mathcal{A}_{\psi, x_{\mathrm{obs}}}$ via `Submodule.starProjection`. -/
@[expose]
noncomputable def nullspaceProjCLM (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (LinearMap.ker (obsFeatureCLM ψ xObs).toLinearMap).starProjection

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.nullspaceProjCLM`. -/
@[grind =]
lemma nullspaceProjCLM_apply (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (θ : EuclideanSpace ℝ (Fin N)) : nullspaceProjCLM ψ xObs θ =
      (LinearMap.ker (obsFeatureCLM ψ xObs).toLinearMap).starProjection θ := rfl

/-- Nullspace-conditioned spatial field
$Y_{\mathrm{cond}}(\widehat{Y}, \psi, x_{\mathrm{obs}}, \theta)(x) =
\widehat{Y}(x) + \langle \psi(x), \mathcal{P}_{\psi, x_{\mathrm{obs}}}(\theta) \rangle_2$. -/
@[expose]
noncomputable def nullspaceConditionedField (YHat : X → ℝ) (ψ : X → EuclideanSpace ℝ (Fin N))
    (xObs : n → X) (θ : EuclideanSpace ℝ (Fin N)) (x : X) : ℝ :=
  YHat x + ⟪ψ x, nullspaceProjCLM ψ xObs θ⟫_ℝ

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.nullspaceConditionedField`. -/
@[grind =]
lemma nullspaceConditionedField_apply (YHat : X → ℝ) (ψ : X → EuclideanSpace ℝ (Fin N))
    (xObs : n → X) (θ : EuclideanSpace ℝ (Fin N)) (x : X) :
    nullspaceConditionedField YHat ψ xObs θ x = YHat x + ⟪ψ x, nullspaceProjCLM ψ xObs θ⟫_ℝ := rfl

/-- Every projected parameter vector lies in the observation nullspace:
`obsFeatureCLM ψ xObs (nullspaceProjCLM ψ xObs θ) = 0`. -/
@[simp, grind =] theorem obsFeatureCLM_nullspaceProjCLM (ψ : X → EuclideanSpace ℝ (Fin N))
    (xObs : n → X) (θ : EuclideanSpace ℝ (Fin N)) :
    obsFeatureCLM ψ xObs (nullspaceProjCLM ψ xObs θ) = 0 := by
  have hmem := Submodule.starProjection_apply_mem
    (LinearMap.ker (obsFeatureCLM ψ xObs).toLinearMap) θ
  rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← nullspaceProjCLM_apply] at hmem

/-- Fixed-point characterization of `nullspaceProjCLM`:
$\mathcal{P}_{\psi, x_{\mathrm{obs}}}(\theta) = \theta$ if and only if
$\mathcal{A}_{\psi, x_{\mathrm{obs}}}(\theta) = 0$. -/
theorem nullspaceProjCLM_eq_self_iff (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (θ : EuclideanSpace ℝ (Fin N)) :
    nullspaceProjCLM ψ xObs θ = θ ↔ obsFeatureCLM ψ xObs θ = 0 := by
  rw [nullspaceProjCLM_apply, Submodule.starProjection_eq_self_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- Coordinatewise orthogonality at every observation site:
$\langle \psi(x_{\mathrm{obs}}(i)), \mathcal{P}_{\psi, x_{\mathrm{obs}}}(\theta) \rangle_2 = 0$. -/
@[simp] theorem inner_obs_nullspaceProjCLM_eq_zero (ψ : X → EuclideanSpace ℝ (Fin N))
    (xObs : n → X) (θ : EuclideanSpace ℝ (Fin N)) (i : n) :
    ⟪ψ (xObs i), nullspaceProjCLM ψ xObs θ⟫_ℝ = 0 := by
  rw [← obsFeatureCLM_apply_coord, obsFeatureCLM_nullspaceProjCLM, PiLp.zero_apply]

/-- `nullspaceProjCLM ψ xObs` is an idempotent continuous linear operator. -/
theorem isIdempotentElem_nullspaceProjCLM (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X) :
    IsIdempotentElem (nullspaceProjCLM ψ xObs) := by
  dsimp only [nullspaceProjCLM]; exact Submodule.isIdempotentElem_starProjection _

/-- Pointwise idempotence of `nullspaceProjCLM`:
$\mathcal{P}(\mathcal{P}(\theta)) = \mathcal{P}(\theta)$. -/
@[simp, grind =] theorem nullspaceProjCLM_idem (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (θ : EuclideanSpace ℝ (Fin N)) :
    nullspaceProjCLM ψ xObs (nullspaceProjCLM ψ xObs θ) = nullspaceProjCLM ψ xObs θ :=
  DFunLike.congr_fun (isIdempotentElem_nullspaceProjCLM ψ xObs) θ

/-- `nullspaceProjCLM ψ xObs` is self-adjoint. -/
theorem isSelfAdjoint_nullspaceProjCLM (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X) :
    IsSelfAdjoint (nullspaceProjCLM ψ xObs) := by
  dsimp only [nullspaceProjCLM]; exact isSelfAdjoint_starProjection _

/-- Inner-product symmetry of `nullspaceProjCLM`:
$\langle \mathcal{P}(u), v \rangle_2 = \langle u, \mathcal{P}(v) \rangle_2$. -/
theorem inner_nullspaceProjCLM_left (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪nullspaceProjCLM ψ xObs u, v⟫_ℝ = ⟪u, nullspaceProjCLM ψ xObs v⟫_ℝ := by
  dsimp only [nullspaceProjCLM]; exact (Submodule.starProjection_isSymmetric _) u v

/-- Norm contraction of the orthogonal nullspace projection:
$\|\mathcal{P}_{\psi, x_{\mathrm{obs}}}(\theta)\|_2 \le \|\theta\|_2$. -/
theorem norm_nullspaceProjCLM_le (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (θ : EuclideanSpace ℝ (Fin N)) : ‖nullspaceProjCLM ψ xObs θ‖ ≤ ‖θ‖ := by
  rw [nullspaceProjCLM_apply]; exact Submodule.norm_starProjection_apply_le _ θ

/-- Pythagorean identity for `nullspaceProjCLM` against any $\vartheta$ with
`obsFeatureCLM ψ xObs ϑ = 0`. -/
theorem norm_sub_sq_eq_norm_sub_nullspaceProjCLM_sq_add (ψ : X → EuclideanSpace ℝ (Fin N))
    (xObs : n → X) (θ : EuclideanSpace ℝ (Fin N)) {ϑ : EuclideanSpace ℝ (Fin N)}
    (hϑ : obsFeatureCLM ψ xObs ϑ = 0) :
    ‖θ - ϑ‖ ^ 2 = ‖θ - nullspaceProjCLM ψ xObs θ‖ ^ 2 + ‖nullspaceProjCLM ψ xObs θ - ϑ‖ ^ 2 := by
  let K := LinearMap.ker (obsFeatureCLM ψ xObs).toLinearMap
  have hϑ_mem : ϑ ∈ K := by rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have horth : ⟪θ - K.starProjection θ, K.starProjection θ - ϑ⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero θ _
      (K.sub_mem (Submodule.starProjection_apply_mem K θ) hϑ_mem)
  have hsplit : θ - ϑ = (θ - K.starProjection θ) + (K.starProjection θ - ϑ) := by abel
  rw [nullspaceProjCLM_apply, hsplit, norm_add_sq_real, horth]; ring

/-- **Closest-point optimality of `nullspaceProjCLM`**: for every $\vartheta$ satisfying
`obsFeatureCLM ψ xObs ϑ = 0`, `‖θ - nullspaceProjCLM ψ xObs θ‖ ≤ ‖θ - ϑ‖`. -/
theorem norm_sub_nullspaceProjCLM_le (ψ : X → EuclideanSpace ℝ (Fin N)) (xObs : n → X)
    (θ : EuclideanSpace ℝ (Fin N)) {ϑ : EuclideanSpace ℝ (Fin N)}
    (hϑ : obsFeatureCLM ψ xObs ϑ = 0) : ‖θ - nullspaceProjCLM ψ xObs θ‖ ≤ ‖θ - ϑ‖ := by
  have hsq : ‖θ - nullspaceProjCLM ψ xObs θ‖ ^ 2 ≤ ‖θ - ϑ‖ ^ 2 := by
    rw [norm_sub_sq_eq_norm_sub_nullspaceProjCLM_sq_add ψ xObs θ hϑ]
    linarith [sq_nonneg ‖nullspaceProjCLM ψ xObs θ - ϑ‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

/-- **Unique closest-point characterization (`iff`)**: among all $\vartheta$ satisfying
`obsFeatureCLM ψ xObs ϑ = 0`, `‖θ - nullspaceProjCLM ψ xObs θ‖ = ‖θ - ϑ‖ ↔
ϑ = nullspaceProjCLM ψ xObs θ`. -/
theorem norm_sub_eq_norm_sub_nullspaceProjCLM_iff (ψ : X → EuclideanSpace ℝ (Fin N))
    (xObs : n → X) (θ : EuclideanSpace ℝ (Fin N)) {ϑ : EuclideanSpace ℝ (Fin N)}
    (hϑ : obsFeatureCLM ψ xObs ϑ = 0) :
    ‖θ - nullspaceProjCLM ψ xObs θ‖ = ‖θ - ϑ‖ ↔ ϑ = nullspaceProjCLM ψ xObs θ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := norm_sub_sq_eq_norm_sub_nullspaceProjCLM_sq_add ψ xObs θ hϑ
  rw [heq] at hpyth
  have hsq0 : ‖nullspaceProjCLM ψ xObs θ - ϑ‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm

/-- Unconditionally, at every observation location `xObs i`,
`nullspaceConditionedField YHat ψ xObs θ (xObs i) = YHat (xObs i)`. -/
@[simp] theorem nullspaceConditionedField_xObs (YHat : X → ℝ) (ψ : X → EuclideanSpace ℝ (Fin N))
    (xObs : n → X) (θ : EuclideanSpace ℝ (Fin N)) (i : n) :
    nullspaceConditionedField YHat ψ xObs θ (xObs i) = YHat (xObs i) := by
  rw [nullspaceConditionedField_apply, inner_obs_nullspaceProjCLM_eq_zero, add_zero]

/-- **Exact linear-scale conditioning at all measurement sites**: if `∀ i, YHat (xObs i) = y i`,
then `nullspaceConditionedField YHat ψ xObs θ (xObs i) = y i`. -/
theorem nullspaceConditionedField_xObs_eq {YHat : X → ℝ} {y : n → ℝ} {xObs : n → X}
    (hY : ∀ i : n, YHat (xObs i) = y i) (ψ : X → EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin N)) (i : n) :
    nullspaceConditionedField YHat ψ xObs θ (xObs i) = y i := by
  rw [nullspaceConditionedField_xObs, hY i]

/-- **Exact exponential-scale conditioning at all measurement sites**: if
`∀ i, YHat (xObs i) = y i`, then
`Real.exp (nullspaceConditionedField YHat ψ xObs θ (xObs i)) = Real.exp (y i)`. -/
theorem exp_nullspaceConditionedField_xObs_eq {YHat : X → ℝ} {y : n → ℝ} {xObs : n → X}
    (hY : ∀ i : n, YHat (xObs i) = y i) (ψ : X → EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin N)) (i : n) :
    Real.exp (nullspaceConditionedField YHat ψ xObs θ (xObs i)) = Real.exp (y i) :=
  congrArg Real.exp (nullspaceConditionedField_xObs_eq hY ψ θ i)

end NullspaceConditioningCLM

section NullspaceNormalEquationAndKriging

variable {d N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- **Closed-form normal-equation matrix formula for `nullspaceProjCLM`**: when
$A = A_{\psi, x_{\mathrm{obs}}}$ satisfies `IsUnit (A * Aᵀ).det`,
`nullspaceProjCLM ψ xObs θ = (1 - Aᵀ * (A * Aᵀ)⁻¹ * A).toEuclideanLin θ`. -/
theorem nullspaceProjCLM_eq_toEuclideanLin {X : Type*} (ψ : X → EuclideanSpace ℝ (Fin N))
    (xObs : n → X) (hA : IsUnit (obsFeatureMatrix ψ xObs * (obsFeatureMatrix ψ xObs)ᵀ).det)
    (θ : EuclideanSpace ℝ (Fin N)) :
    nullspaceProjCLM ψ xObs θ =
      ((1 : Matrix (Fin N) (Fin N) ℝ) - (obsFeatureMatrix ψ xObs)ᵀ *
        (obsFeatureMatrix ψ xObs * (obsFeatureMatrix ψ xObs)ᵀ)⁻¹ *
        obsFeatureMatrix ψ xObs).toEuclideanLin θ := by
  set A := obsFeatureMatrix ψ xObs
  set v : EuclideanSpace ℝ (Fin N) :=
    ((1 : Matrix (Fin N) (Fin N) ℝ) - Aᵀ * (A * Aᵀ)⁻¹ * A).toEuclideanLin θ
  rw [nullspaceProjCLM_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, obsFeatureCLM_eq_toEuclideanLin]; ext i
    have hmul : A * ((1 : Matrix (Fin N) (Fin N) ℝ) - Aᵀ * (A * Aᵀ)⁻¹ * A) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hA, Matrix.one_mul, sub_self]
    have hv_vec : A *ᵥ v.ofLp = 0 := by
      change A *ᵥ (((1 : Matrix (Fin N) (Fin N) ℝ) - Aᵀ * (A * Aᵀ)⁻¹ * A) *ᵥ θ.ofLp) = 0
      rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
    simpa [Matrix.toLpLin_apply] using congrFun hv_vec i
  · have hw0 : obsFeatureCLM ψ xObs w = 0 := by
      rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
    rw [obsFeatureCLM_eq_toEuclideanLin] at hw0
    have hAw : A *ᵥ w.ofLp = 0 := by
      ext i; simpa [Matrix.toLpLin_apply] using congrArg (fun z : EuclideanSpace ℝ n ↦ z i) hw0
    have hdiff : (θ - v).ofLp = Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ θ.ofLp)) := by
      ext k; change θ k - (((1 : Matrix (Fin N) (Fin N) ℝ) - Aᵀ * (A * Aᵀ)⁻¹ * A) *ᵥ θ.ofLp) k = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_sub_cancel,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hinner : ⟪θ - v, w⟫_ℝ = dotProduct (θ - v).ofLp w.ofLp := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner, hdiff, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm, hAw, dotProduct_zero]

/-- **Exact linear-scale conditioning of `ardSimpleKriging`** on injective `xObs` with $L_r > 0$. -/
theorem nullspaceConditionedField_ardSimpleKriging_xObs {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {xObs : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective xObs) (y : n → ℝ) (μ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin N))
    (i : n) : nullspaceConditionedField (ardSimpleKriging L xObs y μ) ψ xObs θ (xObs i) = y i :=
  nullspaceConditionedField_xObs_eq (ardSimpleKriging_pts_eq hL hinj y μ) ψ θ i

/-- **Exact exponential-scale conditioning of `ardSimpleKriging`** on injective `xObs` with
$L_r > 0$. -/
theorem exp_nullspaceConditionedField_ardSimpleKriging_xObs {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {xObs : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective xObs) (y : n → ℝ) (μ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin N))
    (i : n) :
    Real.exp (nullspaceConditionedField (ardSimpleKriging L xObs y μ) ψ xObs θ (xObs i)) =
      Real.exp (y i) :=
  exp_nullspaceConditionedField_xObs_eq (ardSimpleKriging_pts_eq hL hinj y μ) ψ θ i

/-- **Exact linear-scale conditioning of `ardOrdinaryKriging`** on injective `xObs` with
$L_r > 0$. -/
theorem nullspaceConditionedField_ardOrdinaryKriging_xObs {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {xObs : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective xObs) (y : n → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin N))
    (i : n) : nullspaceConditionedField (ardOrdinaryKriging L xObs y) ψ xObs θ (xObs i) = y i :=
  nullspaceConditionedField_xObs_eq (ardOrdinaryKriging_pts_eq hL hinj y) ψ θ i

/-- **Exact exponential-scale conditioning of `ardOrdinaryKriging`** on injective `xObs` with
$L_r > 0$. -/
theorem exp_nullspaceConditionedField_ardOrdinaryKriging_xObs {L : Fin d → ℝ} (hL : ∀ r, 0 < L r)
    {xObs : n → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective xObs) (y : n → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin N))
    (i : n) :
    Real.exp (nullspaceConditionedField (ardOrdinaryKriging L xObs y) ψ xObs θ (xObs i)) =
      Real.exp (y i) :=
  exp_nullspaceConditionedField_xObs_eq (ardOrdinaryKriging_pts_eq hL hinj y) ψ θ i

end NullspaceNormalEquationAndKriging

/-! ### 4. Two-dimensional anisotropic ARD kriging and conditioning witnesses -/

section Witnesses

private lemma ardWitnessLengths_pos : ∀ r : Fin 2, 0 < (![(0.2 : ℝ), 0.06] r) := by
  intro r; fin_cases r <;> norm_num

/- **Positive two-dimensional anisotropic witness** on `EuclideanSpace ℝ (Fin 2)` with correlation
lengths `L = ![0.2, 0.06]`: exhibits distinct observation sites, an off-site query point, data
`y = ![1, 2]`, and an affine 3-mode feature map jointly satisfying `PosDef` of
`ardGaussianMatrix 1 L pts`, invertibility of `A * Aᵀ`, nontriviality of `nullspaceProjCLM`, strict
positivity of `ardSimpleKrigingVar`, and exact kriging and conditioned interpolation. -/
private theorem exists_ardGaussian_kriging_conditioning_witness :
    let L : Fin 2 → ℝ := ![(0.2 : ℝ), 0.06]
    ∃ (pts : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
      (y : Fin 2 → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      Function.Injective pts ∧ x₀ ∉ Set.range pts ∧ (ardGaussianMatrix 1 L pts).PosDef ∧
      IsUnit (obsFeatureMatrix ψ pts * (obsFeatureMatrix ψ pts)ᵀ).det ∧
      nullspaceProjCLM ψ pts ≠ 0 ∧ 0 < ardSimpleKrigingVar 1 L pts x₀ ∧
      (∀ i : Fin 2, ardSimpleKriging L pts y 0 (pts i) = y i ∧
        ardOrdinaryKriging L pts y (pts i) = y i) ∧
      (∀ (θ : EuclideanSpace ℝ (Fin 3)) (i : Fin 2),
        nullspaceConditionedField (ardOrdinaryKriging L pts y) ψ pts θ (pts i) = y i ∧
        Real.exp (nullspaceConditionedField (ardOrdinaryKriging L pts y) ψ pts θ (pts i)) =
          Real.exp (y i)) := by
  intro L
  let pts : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![(0.5 : ℝ), 0.5]]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0.25 : ℝ), 0.25]
  let y : Fin 2 → ℝ := ![(1 : ℝ), 2]
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![(1 : ℝ), x 0, x 1]
  have hinj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij; norm_num [pts] at h0)
  have hx₀ : x₀ ∉ Set.range pts := by
    rintro ⟨i, hi⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hi
    fin_cases i <;> norm_num [pts, x₀] at h0
  have hA_det : (obsFeatureMatrix ψ pts * (obsFeatureMatrix ψ pts)ᵀ).det = (0.5 : ℝ) := by
    rw [Matrix.det_fin_two]
    simp only [obsFeatureMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.toLp_apply, Matrix.cons_val_two, Matrix.tail_cons, ψ, pts]
    norm_num
  have hproj_ne : nullspaceProjCLM ψ pts ≠ 0 := fun h0 ↦ by
    let θ₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 1, -1]
    have hker : obsFeatureCLM ψ pts θ₀ = 0 := by
      ext i; fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three, ψ, pts, θ₀]
    have hfix : nullspaceProjCLM ψ pts θ₀ = θ₀ :=
      (nullspaceProjCLM_eq_self_iff ψ pts θ₀).mpr hker
    have hz := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1)
      (hfix.symm.trans (DFunLike.congr_fun h0 θ₀))
    norm_num [θ₀] at hz
  exact ⟨pts, x₀, y, ψ, hinj, hx₀,
    posDef_ardGaussianMatrix one_ne_zero ardWitnessLengths_pos hinj,
    by rw [hA_det]; norm_num, hproj_ne,
    ardSimpleKrigingVar_pos one_ne_zero ardWitnessLengths_pos hinj hx₀,
    fun i ↦ ⟨ardSimpleKriging_pts_eq ardWitnessLengths_pos hinj y 0 i,
      ardOrdinaryKriging_pts_eq ardWitnessLengths_pos hinj y i⟩,
    fun θ i ↦ ⟨nullspaceConditionedField_ardOrdinaryKriging_xObs ardWitnessLengths_pos hinj y ψ θ i,
      exp_nullspaceConditionedField_ardOrdinaryKriging_xObs ardWitnessLengths_pos hinj y ψ θ i⟩⟩

/- **Negative two-dimensional coincident-node witness** on `EuclideanSpace ℝ (Fin 2)` with
`L = ![0.2, 0.06]`: for coincident sites `pts = fun _ : Fin 2 ↦ 0`, `ardGaussianMatrix 1 L pts` is
positive semidefinite despite positive correlation lengths, yet fails `Matrix.PosDef`. -/
private theorem not_posDef_ardGaussianMatrix_coincident_fin_two :
    let L : Fin 2 → ℝ := ![(0.2 : ℝ), 0.06]
    let pts : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (ardGaussianMatrix 1 L pts).PosSemidef ∧ ¬ (ardGaussianMatrix 1 L pts).PosDef := by
  intro L pts
  refine ⟨posSemidef_ardGaussianMatrix 1 L pts,
    not_posDef_ardGaussianMatrix_of_not_injective 1 L fun hinj ↦
      Fin.zero_ne_one (hinj (rfl : pts 0 = pts 1))⟩

end Witnesses

end PaperLib.ProbabilityTheory
