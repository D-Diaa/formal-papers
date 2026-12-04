module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.InformationTheory.Renyi.Salicru

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.Renyi.SkewedBhattacharyya
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Gaussian Hellinger Integrals, Hellinger Distance, and Rényi Divergences

This module establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
the closed-form Hellinger integral $H_\alpha$, Rényi divergence $D_\alpha$ for orders
$\alpha \in (0, 1)$, Hellinger affinity (Bhattacharyya coefficient), normalized and unnormalized
squared Hellinger distances, and Bhattacharyya distance between arbitrary nondegenerate
multivariate Gaussian Borel probability measures `ProbabilityTheory.multivariateGaussian` on
`EuclideanSpace ℝ ι`.

## Main results

* `PaperLib.InformationTheory.hellingerIntegral_multivariateGaussian_of_pos`: closed-form
  Hellinger integral $H_\alpha(\mathcal{N}(m_1, S_1) \Vert \mathcal{N}(m_2, S_2))$ for
  positive-definite covariance matrices $S_1, S_2$ and $0 < \alpha < 1$.
* `PaperLib.InformationTheory.renyiDiv_multivariateGaussian_of_pos`: closed-form Rényi divergence
  $D_\alpha(\mathcal{N}(m_1, S_1) \Vert \mathcal{N}(m_2, S_2))$ for $0 < \alpha < 1$.
* `PaperLib.InformationTheory.ehellingerAffinity_multivariateGaussian`,
  `PaperLib.InformationTheory.hellingerAffinity_multivariateGaussian`: extended and real-valued
  Hellinger affinity (Bhattacharyya coefficient) between nondegenerate multivariate Gaussians.
* `PaperLib.InformationTheory.ehellingerSq_multivariateGaussian`,
  `PaperLib.InformationTheory.hellingerSq_multivariateGaussian`,
  `PaperLib.InformationTheory.bhattacharyyaDist_multivariateGaussian`: normalized extended squared
  Hellinger distance, squared Hellinger distance, and Bhattacharyya distance formulas.

## References

* M. Gil, F. Alajaji, and T. Linder, "Rényi divergence measures for commonly used univariate
  continuous distributions", *Information Sciences* 249 (2013), 124–131,
  doi:10.1016/j.ins.2013.06.018.
* L. Pardo, *Statistical Inference Based on Divergence Measures*, Chapman and Hall/CRC (2006 /
  2010), doi:10.1201/9781420034813.
* T. van Erven and P. Harremoës, "Rényi Divergence and Kullback-Leibler Divergence", *IEEE Trans.
  Inform. Theory* 60 (2014), 3797–3820, doi:10.1109/tit.2014.2320500.
-/

public section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.InformationTheory

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hellingerIntegral_multivariateGaussian_eq_lintegral
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ∫⁻ x : EuclideanSpace ℝ ι, ENNReal.ofReal
        (multivariateGaussianPDFReal m₁ S₁ x ^ α *
          multivariateGaussianPDFReal m₂ S₂ x ^ (1 - α)) := by
  have hac := multivariateGaussian_absolutelyContinuous_multivariateGaussian m₁ m₂ hS₁ hS₂
  have hac₂ := volume_absolutelyContinuous_multivariateGaussian m₂ hS₂
  have hdiv : (multivariateGaussian m₁ S₁).rnDeriv (multivariateGaussian m₂ S₂) =ᵐ[volume]
      fun x ↦ (multivariateGaussian m₁ S₁).rnDeriv volume x /
        (multivariateGaussian m₂ S₂).rnDeriv volume x :=
    hac₂.ae_le (Measure.rnDeriv_eq_div
      (multivariateGaussian_absolutelyContinuous_volume m₁ hS₁)
      (multivariateGaussian_absolutelyContinuous_volume m₂ hS₂))
  rw [hellingerIntegral_of_pos_of_ac hα hac]
  conv_lhs =>
    arg 1
    rw [multivariateGaussian_eq_withDensity hS₂ m₂]
  rw [lintegral_withDensity_eq_lintegral_mul₀
    (measurable_multivariateGaussianPDF m₂ S₂).aemeasurable
    ((Measure.measurable_rnDeriv _ _).pow_const α).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hdiv, rnDeriv_multivariateGaussian hS₁ m₁,
    rnDeriv_multivariateGaussian hS₂ m₂] with x hx h₁ h₂
  have hp₁ : 0 < multivariateGaussianPDFReal m₁ S₁ x :=
    multivariateGaussianPDFReal_pos hS₁.det_pos m₁ x
  have hp₂ : 0 < multivariateGaussianPDFReal m₂ S₂ x :=
    multivariateGaussianPDFReal_pos hS₂.det_pos m₂ x
  rw [Pi.mul_apply, hx, h₁, h₂, multivariateGaussianPDF_def, multivariateGaussianPDF_def]
  dsimp only
  rw [← ENNReal.ofReal_div_of_pos hp₂,
    ENNReal.ofReal_rpow_of_pos (div_pos hp₁ hp₂),
    ← ENNReal.ofReal_mul hp₂.le]
  congr 1
  rw [Real.div_rpow hp₁.le hp₂.le, div_eq_mul_inv, ← Real.rpow_neg hp₂.le]
  calc multivariateGaussianPDFReal m₂ S₂ x *
        (multivariateGaussianPDFReal m₁ S₁ x ^ α * multivariateGaussianPDFReal m₂ S₂ x ^ (-α))
      = multivariateGaussianPDFReal m₁ S₁ x ^ α *
          (multivariateGaussianPDFReal m₂ S₂ x ^ (-α) * multivariateGaussianPDFReal m₂ S₂ x) := by
        ring
    _ = multivariateGaussianPDFReal m₁ S₁ x ^ α *
          multivariateGaussianPDFReal m₂ S₂ x ^ (1 - α) := by
        rw [← Real.rpow_add_one hp₂.ne', show -α + 1 = 1 - α by ring]

private lemma toEuclideanLin_symm_inner {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  have h1 : ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
    conv_lhs => rw [← hA.eq]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [h1, real_inner_comm]

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  change (Matrix.toLpLin 2 2 (A * B)) v = (Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 B) v)
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inner_mul_toEuclideanLin_left {S A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (u : EuclideanSpace ℝ ι) :
    ⟪(S * A).toEuclideanLin u, A.toEuclideanLin u⟫ = ⟪u, (A * S * A).toEuclideanLin u⟫ := by
  rw [toEuclideanLin_mul_apply, real_inner_comm,
    Matrix.inner_toEuclideanLin_toEuclideanLin A S u, hA.eq]

private lemma inv_precision_comb_eq {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (α • S₁⁻¹ + (1 - α) • S₂⁻¹)⁻¹ = S₁ * ((1 - α) • S₁ + α • S₂)⁻¹ * S₂ := by
  let Sα : Matrix ι ι ℝ := (1 - α) • S₁ + α • S₂
  let Pα : Matrix ι ι ℝ := α • S₁⁻¹ + (1 - α) • S₂⁻¹
  have hSα : Sα.PosDef := (hS₁.smul (sub_pos.mpr hα₁)).add (hS₂.smul hα₀)
  have hPα : Pα.PosDef := (hS₁.inv.smul hα₀).add (hS₂.inv.smul (sub_pos.mpr hα₁))
  have hmul_eq : Pα * (S₁ * Sα⁻¹ * S₂) = 1 := by
    have hmul : Pα * (S₁ * Sα⁻¹ * S₂) =
        (α • (1 : Matrix ι ι ℝ) + (1 - α) • (S₂⁻¹ * S₁)) * (Sα⁻¹ * S₂) := by
      calc (α • S₁⁻¹ + (1 - α) • S₂⁻¹) * (S₁ * Sα⁻¹ * S₂)
          = α • (S₁⁻¹ * (S₁ * (Sα⁻¹ * S₂))) +
              (1 - α) • (S₂⁻¹ * (S₁ * (Sα⁻¹ * S₂))) := by
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (α • (1 : Matrix ι ι ℝ) + (1 - α) • (S₂⁻¹ * S₁)) * (Sα⁻¹ * S₂) := by
            rw [← Matrix.mul_assoc S₁⁻¹ S₁, Matrix.nonsing_inv_mul _ hS₁.det_pos.ne'.isUnit,
              Matrix.one_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.one_mul, Matrix.mul_assoc S₂⁻¹ S₁]
    have hsum : α • (1 : Matrix ι ι ℝ) + (1 - α) • (S₂⁻¹ * S₁) = S₂⁻¹ * Sα := by
      rw [show Sα = (1 - α) • S₁ + α • S₂ from rfl, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.nonsing_inv_mul _ hS₂.det_pos.ne'.isUnit, add_comm]
    rw [hmul, hsum, Matrix.mul_assoc, ← Matrix.mul_assoc Sα,
      Matrix.mul_nonsing_inv _ hSα.det_pos.ne'.isUnit, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hS₂.det_pos.ne'.isUnit]
  calc Pα⁻¹ = Pα⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = Pα⁻¹ * (Pα * (S₁ * Sα⁻¹ * S₂)) := by rw [hmul_eq]
    _ = (Pα⁻¹ * Pα) * (S₁ * Sα⁻¹ * S₂) := (Matrix.mul_assoc _ _ _).symm
    _ = S₁ * Sα⁻¹ * S₂ := by
        rw [Matrix.nonsing_inv_mul _ hPα.det_pos.ne'.isUnit, Matrix.one_mul]

private lemma mvg_quadratic_complete_square
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (x : EuclideanSpace ℝ ι) :
    let Sα : Matrix ι ι ℝ := (1 - α) • S₁ + α • S₂
    let Pα : Matrix ι ι ℝ := α • S₁⁻¹ + (1 - α) • S₂⁻¹
    let Sigα : Matrix ι ι ℝ := Pα⁻¹
    let mα : EuclideanSpace ℝ ι :=
      Sigα.toEuclideanLin (α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂)
    α * ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ +
        (1 - α) * ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ =
      ⟪x - mα, Pα.toEuclideanLin (x - mα)⟫ +
        α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by
  intro Sα Pα Sigα mα
  have hSα : Sα.PosDef := (hS₁.smul (sub_pos.mpr hα₁)).add (hS₂.smul hα₀)
  have hPα : Pα.PosDef := (hS₁.inv.smul hα₀).add (hS₂.inv.smul (sub_pos.mpr hα₁))
  have hSymm : ∀ {M : Matrix ι ι ℝ}, M.PosDef → Mᵀ = M := fun hM ↦
    Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  -- Step 1: Factor `Sigα = Pα⁻¹` in both symmetric forms `S₁ * Sα⁻¹ * S₂` and `S₂ * Sα⁻¹ * S₁`.
  have hSigα : Sigα = S₁ * Sα⁻¹ * S₂ := inv_precision_comb_eq hS₁ hS₂ hα₀ hα₁
  have hSigα' : Sigα = S₂ * Sα⁻¹ * S₁ := by
    have hT : Sigαᵀ = Sigα := hSymm hPα.inv
    calc Sigα = Sigαᵀ := hT.symm
      _ = (S₁ * Sα⁻¹ * S₂)ᵀ := congrArg Matrix.transpose hSigα
      _ = S₂ᵀ * (Sα⁻¹)ᵀ * S₁ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S₂ * Sα⁻¹ * S₁ := by rw [hSymm hS₂, hSymm hSα.inv, hSymm hS₁]
  have hP_mα : Pα.toEuclideanLin mα =
      α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂ := by
    dsimp only [mα, Sigα]
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hPα.det_pos.ne'.isUnit]
    simp
  -- Step 2: Compute `Sₖ⁻¹(mα - mₖ)` so the cross-terms in `x - mα` cancel.
  have hmα_sub₁ : S₁⁻¹.toEuclideanLin (mα - m₁) =
      (1 - α) • Sα⁻¹.toEuclideanLin (m₂ - m₁) := by
    have h1 : S₁⁻¹.toEuclideanLin (mα - m₁) = (S₁⁻¹ * Sigα).toEuclideanLin
        (α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂ - Pα.toEuclideanLin m₁) := by
      rw [← hP_mα, ← map_sub Pα.toEuclideanLin, toEuclideanLin_mul_apply,
        ← toEuclideanLin_mul_apply Sigα Pα,
        Matrix.nonsing_inv_mul _ hPα.det_pos.ne'.isUnit]
      simp
    have hmid : α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂ -
        Pα.toEuclideanLin m₁ = (1 - α) • S₂⁻¹.toEuclideanLin (m₂ - m₁) := by
      simp only [Pα, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
        smul_sub]
      abel
    have hmat : S₁⁻¹ * Sigα = Sα⁻¹ * S₂ := by
      rw [hSigα, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hS₁.det_pos.ne'.isUnit, Matrix.one_mul]
    rw [h1, hmid, hmat, map_smul, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hS₂.det_pos.ne'.isUnit, Matrix.mul_one]
  have hmα_sub₂ : S₂⁻¹.toEuclideanLin (mα - m₂) =
      α • Sα⁻¹.toEuclideanLin (m₁ - m₂) := by
    have h1 : S₂⁻¹.toEuclideanLin (mα - m₂) = (S₂⁻¹ * Sigα).toEuclideanLin
        (α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂ - Pα.toEuclideanLin m₂) := by
      rw [← hP_mα, ← map_sub Pα.toEuclideanLin, toEuclideanLin_mul_apply,
        ← toEuclideanLin_mul_apply Sigα Pα,
        Matrix.nonsing_inv_mul _ hPα.det_pos.ne'.isUnit]
      simp
    have hmid : α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂ -
        Pα.toEuclideanLin m₂ = α • S₁⁻¹.toEuclideanLin (m₁ - m₂) := by
      simp only [Pα, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
        smul_sub]
      abel
    have hmat : S₂⁻¹ * Sigα = Sα⁻¹ * S₁ := by
      rw [hSigα', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hS₂.det_pos.ne'.isUnit, Matrix.one_mul]
    rw [h1, hmid, hmat, map_smul, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hS₁.det_pos.ne'.isUnit, Matrix.mul_one]
  have hlin_zero : α • S₁⁻¹.toEuclideanLin (mα - m₁) +
      (1 - α) • S₂⁻¹.toEuclideanLin (mα - m₂) = 0 := by
    rw [hmα_sub₁, hmα_sub₂, smul_smul, smul_smul, ← neg_sub m₁ m₂, map_neg, smul_neg, mul_comm α]
    abel
  -- Step 3: Split each quadratic form around `mα`, cancel the cross-term, and sum the constants.
  have hsplit : ∀ (S : Matrix ι ι ℝ), S.IsHermitian → ∀ (m : EuclideanSpace ℝ ι),
      ⟪x - m, S.toEuclideanLin (x - m)⟫ =
        ⟪x - mα, S.toEuclideanLin (x - mα)⟫ +
        2 * ⟪x - mα, S.toEuclideanLin (mα - m)⟫ +
        ⟪mα - m, S.toEuclideanLin (mα - m)⟫ := fun S hS m ↦ by
    have hxm : x - m = (x - mα) + (mα - m) := by abel
    rw [hxm, map_add, inner_add_left, inner_add_right, inner_add_right,
      toEuclideanLin_symm_inner hS (mα - m) (x - mα)]
    ring
  rw [hsplit S₁⁻¹ hS₁.inv.isHermitian m₁, hsplit S₂⁻¹ hS₂.inv.isHermitian m₂]
  have hcross : α * ⟪x - mα, S₁⁻¹.toEuclideanLin (mα - m₁)⟫ +
      (1 - α) * ⟪x - mα, S₂⁻¹.toEuclideanLin (mα - m₂)⟫ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hlin_zero, inner_zero_right]
  have hPα_eval : ⟪x - mα, Pα.toEuclideanLin (x - mα)⟫ =
      α * ⟪x - mα, S₁⁻¹.toEuclideanLin (x - mα)⟫ +
        (1 - α) * ⟪x - mα, S₂⁻¹.toEuclideanLin (x - mα)⟫ := by
    simp only [Pα, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
  have hconst : α * ⟪mα - m₁, S₁⁻¹.toEuclideanLin (mα - m₁)⟫ +
      (1 - α) * ⟪mα - m₂, S₂⁻¹.toEuclideanLin (mα - m₂)⟫ =
      α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by
    have hterm₁ : ⟪mα - m₁, S₁⁻¹.toEuclideanLin (mα - m₁)⟫ =
        (1 - α) ^ 2 * ⟪m₁ - m₂, (Sα⁻¹ * S₁ * Sα⁻¹).toEuclideanLin (m₁ - m₂)⟫ := by
      have hm1 : mα - m₁ = ((1 - α) • (S₁ * Sα⁻¹).toEuclideanLin (m₂ - m₁)) := by
        calc mα - m₁ = (S₁ * S₁⁻¹).toEuclideanLin (mα - m₁) := by
              rw [Matrix.mul_nonsing_inv _ hS₁.det_pos.ne'.isUnit]; simp
          _ = S₁.toEuclideanLin (S₁⁻¹.toEuclideanLin (mα - m₁)) :=
              toEuclideanLin_mul_apply S₁ S₁⁻¹ (mα - m₁)
          _ = (1 - α) • (S₁ * Sα⁻¹).toEuclideanLin (m₂ - m₁) := by
              rw [hmα_sub₁, map_smul, ← toEuclideanLin_mul_apply]
      rw [hmα_sub₁, hm1, inner_smul_left, inner_smul_right, conj_trivial,
        ← neg_sub m₁ m₂, map_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg,
        inner_mul_toEuclideanLin_left hSα.inv.isHermitian]
      ring
    have hterm₂ : ⟪mα - m₂, S₂⁻¹.toEuclideanLin (mα - m₂)⟫ =
        α ^ 2 * ⟪m₁ - m₂, (Sα⁻¹ * S₂ * Sα⁻¹).toEuclideanLin (m₁ - m₂)⟫ := by
      have hm2 : mα - m₂ = (α • (S₂ * Sα⁻¹).toEuclideanLin (m₁ - m₂)) := by
        calc mα - m₂ = (S₂ * S₂⁻¹).toEuclideanLin (mα - m₂) := by
              rw [Matrix.mul_nonsing_inv _ hS₂.det_pos.ne'.isUnit]; simp
          _ = S₂.toEuclideanLin (S₂⁻¹.toEuclideanLin (mα - m₂)) :=
              toEuclideanLin_mul_apply S₂ S₂⁻¹ (mα - m₂)
          _ = α • (S₂ * Sα⁻¹).toEuclideanLin (m₁ - m₂) := by
              rw [hmα_sub₂, map_smul, ← toEuclideanLin_mul_apply]
      rw [hmα_sub₂, hm2, inner_smul_left, inner_smul_right, conj_trivial,
        inner_mul_toEuclideanLin_left hSα.inv.isHermitian]
      ring
    rw [hterm₁, hterm₂]
    have hcomb : (α * (1 - α)) • (Sα⁻¹ * Sα * Sα⁻¹) =
        (α * (1 - α) ^ 2) • (Sα⁻¹ * S₁ * Sα⁻¹) + ((1 - α) * α ^ 2) • (Sα⁻¹ * S₂ * Sα⁻¹) := by
      have hsub : (α * (1 - α)) • Sα =
          (α * (1 - α) ^ 2) • S₁ + ((1 - α) * α ^ 2) • S₂ := by
        dsimp only [Sα]
        rw [smul_add, smul_smul, smul_smul, show α * (1 - α) * (1 - α) = α * (1 - α) ^ 2 by ring,
          show α * (1 - α) * α = (1 - α) * α ^ 2 by ring]
      calc (α * (1 - α)) • (Sα⁻¹ * Sα * Sα⁻¹)
          = Sα⁻¹ * ((α * (1 - α)) • Sα) * Sα⁻¹ := by
            simp only [Matrix.smul_mul, Matrix.mul_smul]
        _ = _ := by
            rw [hsub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.smul_mul]
    have hSα_inv : Sα⁻¹ * Sα * Sα⁻¹ = Sα⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ hSα.det_pos.ne'.isUnit, Matrix.one_mul]
    have hlin_comb : (α * (1 - α)) • Sα⁻¹.toEuclideanLin (m₁ - m₂) =
        (α * (1 - α) ^ 2) • (Sα⁻¹ * S₁ * Sα⁻¹).toEuclideanLin (m₁ - m₂) +
        ((1 - α) * α ^ 2) • (Sα⁻¹ * S₂ * Sα⁻¹).toEuclideanLin (m₁ - m₂) := by
      have hmap := congrArg (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin (m₁ - m₂)) hcomb
      simpa only [hSα_inv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using hmap
    calc α * ((1 - α) ^ 2 * ⟪m₁ - m₂, (Sα⁻¹ * S₁ * Sα⁻¹).toEuclideanLin (m₁ - m₂)⟫) +
          (1 - α) * (α ^ 2 * ⟪m₁ - m₂, (Sα⁻¹ * S₂ * Sα⁻¹).toEuclideanLin (m₁ - m₂)⟫)
        = ⟪m₁ - m₂, (α * (1 - α) ^ 2) • (Sα⁻¹ * S₁ * Sα⁻¹).toEuclideanLin (m₁ - m₂) +
            ((1 - α) * α ^ 2) • (Sα⁻¹ * S₂ * Sα⁻¹).toEuclideanLin (m₁ - m₂)⟫ := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
      _ = ⟪m₁ - m₂, (α * (1 - α)) • Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by rw [← hlin_comb]
      _ = α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by rw [inner_smul_right]
  linarith

end Helpers

section HellingerAndRenyi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Closed-form Hellinger integral of nondegenerate multivariate Gaussians**: for
positive-definite covariance matrices `S₁, S₂` on `EuclideanSpace ℝ ι` and real order
`α ∈ (0, 1)`, `hellingerIntegral α (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)`
equals the closed-form exponential-determinant product in terms of `S_α = (1 - α) • S₁ + α • S₂`. -/
theorem hellingerIntegral_multivariateGaussian_of_pos
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    hellingerIntegral α (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (
        (S₁.det ^ ((1 - α) / 2) * S₂.det ^ (α / 2) /
          Real.sqrt (((1 - α) • S₁ + α • S₂).det)) *
          Real.exp (α * (α - 1) *
            ⟪m₁ - m₂, ((1 - α) • S₁ + α • S₂)⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2)) := by
  let Sα : Matrix ι ι ℝ := (1 - α) • S₁ + α • S₂
  let Pα : Matrix ι ι ℝ := α • S₁⁻¹ + (1 - α) • S₂⁻¹
  let Sigα : Matrix ι ι ℝ := Pα⁻¹
  let mα : EuclideanSpace ℝ ι :=
    Sigα.toEuclideanLin (α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂)
  have hSα : Sα.PosDef := (hS₁.smul (sub_pos.mpr hα₁)).add (hS₂.smul hα₀)
  have hPα : Pα.PosDef := (hS₁.inv.smul hα₀).add (hS₂.inv.smul (sub_pos.mpr hα₁))
  have hSigα_pos : Sigα.PosDef := hPα.inv
  -- Step 1: Identify the determinant of `Sigα = S₁ * Sα⁻¹ * S₂` and match normalizing constants.
  have hSigα_eq : Sigα = S₁ * Sα⁻¹ * S₂ := inv_precision_comb_eq hS₁ hS₂ hα₀ hα₁
  have hdet_Sigα : Sigα.det = S₁.det * S₂.det / Sα.det := by
    have hdet_inv : Sα⁻¹.det = Sα.det⁻¹ := eq_inv_of_mul_eq_one_right
      (by rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hSα.det_pos.ne'.isUnit, Matrix.det_one])
    rw [hSigα_eq, Matrix.det_mul, Matrix.det_mul, hdet_inv]
    ring
  have h1d : 0 < S₁.det := hS₁.det_pos
  have h2d : 0 < S₂.det := hS₂.det_pos
  have hαd : 0 < Sα.det := hSα.det_pos
  have hC_eq :
      ((S₁.det ^ ((1 - α) / 2) * S₂.det ^ (α / 2) / Real.sqrt Sα.det) *
        Real.exp (α * (α - 1) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2)) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Sigα.det ^ (-(1 : ℝ) / 2)) =
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ α *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - α) *
        ((S₁.det ^ (-(1 : ℝ) / 2)) ^ α * (S₂.det ^ (-(1 : ℝ) / 2)) ^ (1 - α)) *
        Real.exp (-α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2) := by
    have hpi : ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ α *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - α) =
        (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
    have hdetSig_rpow : Sigα.det ^ (-(1 : ℝ) / 2) =
        (S₁.det ^ (-(1 : ℝ) / 2) * S₂.det ^ (-(1 : ℝ) / 2)) * Real.sqrt Sα.det := by
      rw [hdet_Sigα, div_eq_mul_inv, Real.mul_rpow (mul_pos h1d h2d).le (inv_nonneg.mpr hαd.le),
        Real.mul_rpow h1d.le h2d.le, Real.inv_rpow hαd.le, ← Real.rpow_neg hαd.le,
        neg_div, neg_neg, ← Real.sqrt_eq_rpow]
    have hd1' : S₁.det ^ ((1 - α) / 2) * S₁.det ^ (-(1 : ℝ) / 2) =
        (S₁.det ^ (-(1 : ℝ) / 2)) ^ α := by
      rw [← Real.rpow_add h1d, ← Real.rpow_mul h1d.le]
      congr 1; ring
    have hd2' : S₂.det ^ (α / 2) * S₂.det ^ (-(1 : ℝ) / 2) =
        (S₂.det ^ (-(1 : ℝ) / 2)) ^ (1 - α) := by
      rw [← Real.rpow_add h2d, ← Real.rpow_mul h2d.le]
      congr 1; ring
    have hsqrt_ne : Real.sqrt Sα.det ≠ 0 := (Real.sqrt_pos.mpr hαd).ne'
    have hexp_eq : α * (α - 1) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2 =
        -α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2 := by ring
    rw [hpi, hdetSig_rpow, hexp_eq]
    calc ((S₁.det ^ ((1 - α) / 2) * S₂.det ^ (α / 2) / Real.sqrt Sα.det) *
          Real.exp (-α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2)) *
            ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
              (S₁.det ^ (-(1 : ℝ) / 2) * S₂.det ^ (-(1 : ℝ) / 2) * Real.sqrt Sα.det))
        = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            ((S₁.det ^ ((1 - α) / 2) * S₁.det ^ (-(1 : ℝ) / 2)) *
              (S₂.det ^ (α / 2) * S₂.det ^ (-(1 : ℝ) / 2))) *
            (Real.sqrt Sα.det / Real.sqrt Sα.det) *
            Real.exp (-α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2) := by ring
      _ = _ := by rw [hd1', hd2', div_self hsqrt_ne, mul_one]
  -- Step 2: Factor the pointwise density power product as `C * p_{mα, Sigα}(x)`.
  set C : ℝ :=
    (S₁.det ^ ((1 - α) / 2) * S₂.det ^ (α / 2) / Real.sqrt Sα.det) *
      Real.exp (α * (α - 1) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2)
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal m₁ S₁ x ^ α *
          multivariateGaussianPDFReal m₂ S₂ x ^ (1 - α) =
        C * multivariateGaussianPDFReal mα Sigα x := fun x ↦ by
    have hcomp := mvg_quadratic_complete_square m₁ m₂ hS₁ hS₂ hα₀ hα₁ x
    simp only [multivariateGaussianPDFReal_def]
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg h1d.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg h2d.le _),
      ← Real.exp_mul, ← Real.exp_mul]
    have hP_inv : Sigα⁻¹ = Pα := by
      calc Sigα⁻¹ = Sigα⁻¹ * (Sigα * Pα) := by
            dsimp only [Sigα]
            rw [Matrix.nonsing_inv_mul _ hPα.det_pos.ne'.isUnit, Matrix.mul_one]
        _ = (Sigα⁻¹ * Sigα) * Pα := (Matrix.mul_assoc _ _ _).symm
        _ = Pα := by
            rw [Matrix.nonsing_inv_mul _ hSigα_pos.det_pos.ne'.isUnit, Matrix.one_mul]
    have hexp_all :
        (-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2) * α +
          (-⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ / 2) * (1 - α) =
        (-α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2) +
          (-⟪x - mα, Sigα⁻¹.toEuclideanLin (x - mα)⟫ / 2) := by
      rw [hP_inv]
      linarith
    calc (((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ α * (S₁.det ^ (-(1 : ℝ) / 2)) ^ α *
          Real.exp ((-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2) * α)) *
          (((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - α) *
            (S₂.det ^ (-(1 : ℝ) / 2)) ^ (1 - α) *
            Real.exp ((-⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ / 2) * (1 - α)))
        = (((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ α *
              ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - α) *
            ((S₁.det ^ (-(1 : ℝ) / 2)) ^ α * (S₂.det ^ (-(1 : ℝ) / 2)) ^ (1 - α))) *
            (Real.exp ((-⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ / 2) * α) *
              Real.exp ((-⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ / 2) * (1 - α))) := by ring
      _ = (((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ α *
              ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - α) *
            ((S₁.det ^ (-(1 : ℝ) / 2)) ^ α * (S₂.det ^ (-(1 : ℝ) / 2)) ^ (1 - α)) *
            Real.exp (-α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2)) *
            Real.exp (-⟪x - mα, Sigα⁻¹.toEuclideanLin (x - mα)⟫ / 2) := by
          rw [← Real.exp_add, hexp_all, Real.exp_add]; ring
      _ = C * ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Sigα.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪x - mα, Sigα⁻¹.toEuclideanLin (x - mα)⟫ / 2)) := by
          rw [← hC_eq]; ring
  -- Step 3: Integrate the normalized Gaussian density `multivariateGaussianPDF mα Sigα` to `1`.
  have hC_pos : 0 ≤ C := by dsimp only [C]; positivity
  rw [hellingerIntegral_multivariateGaussian_eq_lintegral m₁ m₂ hS₁ hS₂ hα₀]
  simp_rw [hpt, ENNReal.ofReal_mul hC_pos]
  rw [lintegral_const_mul _ (measurable_multivariateGaussianPDFReal mα Sigα).ennreal_ofReal]
  have hprob : ∫⁻ x : EuclideanSpace ℝ ι, multivariateGaussianPDF mα Sigα x ∂volume = 1 := by
    have h1 := multivariateGaussian_eq_withDensity hSigα_pos mα
    have h2 : (volume.withDensity (multivariateGaussianPDF mα Sigα)) Set.univ = 1 := by
      rw [← h1]; exact measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h2
  have hpdf_eq : (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal mα Sigα x)) =
      multivariateGaussianPDF mα Sigα :=
    (multivariateGaussianPDF_def mα Sigα).symm
  rw [hpdf_eq, hprob, mul_one]

/-- **Closed-form Rényi divergence of nondegenerate multivariate Gaussians** for `α ∈ (0, 1)`. -/
theorem renyiDiv_multivariateGaussian_of_pos
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    renyiDiv (ENNReal.ofReal α) (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (
        (α - 1)⁻¹ * Real.log (S₁.det ^ ((1 - α) / 2) * S₂.det ^ (α / 2) /
          Real.sqrt (((1 - α) • S₁ + α • S₂).det)) +
          2⁻¹ * α * ⟪m₁ - m₂, ((1 - α) • S₁ + α • S₂)⁻¹.toEuclideanLin (m₁ - m₂)⟫) := by
  have hSα : ((1 - α) • S₁ + α • S₂).PosDef :=
    (hS₁.smul (sub_pos.mpr hα₁)).add (hS₂.smul hα₀)
  have hdet_pos : 0 < S₁.det ^ ((1 - α) / 2) * S₂.det ^ (α / 2) /
      Real.sqrt (((1 - α) • S₁ + α • S₂).det) := by
    have := hS₁.det_pos; have := hS₂.det_pos; have := hSα.det_pos; positivity
  have hC_pos : 0 < (S₁.det ^ ((1 - α) / 2) * S₂.det ^ (α / 2) /
      Real.sqrt (((1 - α) • S₁ + α • S₂).det)) *
      Real.exp (α * (α - 1) *
        ⟪m₁ - m₂, ((1 - α) • S₁ + α • S₂)⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2) := by
    positivity
  have hskew := skewedBhattacharyyaDiv_eq_mul_renyiDiv
    (μ := multivariateGaussian m₁ S₁) (ν := multivariateGaussian m₂ S₂) hα₀ hα₁
  have hcoeff_eq := hellingerIntegral_multivariateGaussian_of_pos m₁ m₂ hS₁ hS₂ hα₀ hα₁
  have hcoeff_ne : skewedBhattacharyyaCoeff α
      (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ≠ 0 := by
    rw [skewedBhattacharyyaCoeff_def, hcoeff_eq]
    exact (ENNReal.ofReal_pos.mpr hC_pos).ne'
  rw [skewedBhattacharyyaDiv_of_coeff_ne_zero hcoeff_ne, skewedBhattacharyyaCoeff_def, hcoeff_eq,
    ENNReal.toReal_ofReal hC_pos.le] at hskew
  have h1mα : 0 < 1 - α := sub_pos.mpr hα₁
  have h_log : -Real.log ((S₁.det ^ ((1 - α) / 2) * S₂.det ^ (α / 2) /
      Real.sqrt (((1 - α) • S₁ + α • S₂).det)) *
      Real.exp (α * (α - 1) *
        ⟪m₁ - m₂, ((1 - α) • S₁ + α • S₂)⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2)) =
      (1 - α) * ((α - 1)⁻¹ * Real.log (S₁.det ^ ((1 - α) / 2) * S₂.det ^ (α / 2) /
        Real.sqrt (((1 - α) • S₁ + α • S₂).det)) +
        2⁻¹ * α * ⟪m₁ - m₂, ((1 - α) • S₁ + α • S₂)⁻¹.toEuclideanLin (m₁ - m₂)⟫) := by
    rw [Real.log_mul hdet_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hα_ne : α - 1 ≠ 0 := by linarith
    field_simp [hα_ne]
    ring
  rw [h_log, ENNReal.ofReal_mul h1mα.le] at hskew
  have hne0 : ENNReal.ofReal (1 - α) ≠ 0 := (ENNReal.ofReal_pos.mpr h1mα).ne'
  exact (ENNReal.mul_right_inj hne0 ENNReal.ofReal_ne_top).mp hskew.symm

/-- **Extended Hellinger affinity of nondegenerate multivariate Gaussians**
at $\alpha = 1/2$. -/
theorem ehellingerAffinity_multivariateGaussian
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ehellingerAffinity (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (
        (S₁.det ^ (4⁻¹ : ℝ) * S₂.det ^ (4⁻¹ : ℝ) /
          Real.sqrt ((2⁻¹ : ℝ) • (S₁ + S₂)).det) *
          Real.exp (-8⁻¹ * ⟪m₂ - m₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (m₂ - m₁)⟫)) := by
  have hhalf : (1 - (2⁻¹ : ℝ)) • S₁ + (2⁻¹ : ℝ) • S₂ = (2⁻¹ : ℝ) • (S₁ + S₂) := by
    rw [smul_add]; congr 1; ring_nf
  rw [ehellingerAffinity_def, one_div,
    hellingerIntegral_multivariateGaussian_of_pos m₁ m₂ hS₁ hS₂ (by norm_num) (by norm_num),
    hhalf]
  congr 2
  · rw [show (1 - (2⁻¹ : ℝ)) / 2 = (4⁻¹ : ℝ) by norm_num,
      show (2⁻¹ : ℝ) / 2 = (4⁻¹ : ℝ) by norm_num]
  · rw [← neg_sub m₂ m₁, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    ring_nf

private lemma mvg_affinityCoeff_nonneg (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    0 ≤ (S₁.det ^ (4⁻¹ : ℝ) * S₂.det ^ (4⁻¹ : ℝ) /
      Real.sqrt ((2⁻¹ : ℝ) • (S₁ + S₂)).det) *
      Real.exp (-8⁻¹ * ⟪m₂ - m₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (m₂ - m₁)⟫) := by
  have hSbar : ((2⁻¹ : ℝ) • (S₁ + S₂)).PosDef := (hS₁.add hS₂).smul (by norm_num)
  have := hS₁.det_pos; have := hS₂.det_pos; have := hSbar.det_pos; positivity

private lemma mvg_affinityCoeff_le_one (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (S₁.det ^ (4⁻¹ : ℝ) * S₂.det ^ (4⁻¹ : ℝ) /
      Real.sqrt ((2⁻¹ : ℝ) • (S₁ + S₂)).det) *
      Real.exp (-8⁻¹ * ⟪m₂ - m₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (m₂ - m₁)⟫) ≤ 1 := by
  have hle' : ehellingerAffinity (multivariateGaussian m₁ S₁)
      (multivariateGaussian m₂ S₂) ≤ 1 := by
    rw [ehellingerAffinity_def]; exact hellingerIntegral_le_one (by norm_num)
  rw [ehellingerAffinity_multivariateGaussian m₁ m₂ hS₁ hS₂] at hle'
  exact ENNReal.ofReal_le_one.mp hle'

/-- **Real-valued Hellinger affinity (Bhattacharyya coefficient) of nondegenerate multivariate
Gaussians**. -/
theorem hellingerAffinity_multivariateGaussian
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    hellingerAffinity (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      (S₁.det ^ (4⁻¹ : ℝ) * S₂.det ^ (4⁻¹ : ℝ) /
        Real.sqrt ((2⁻¹ : ℝ) • (S₁ + S₂)).det) *
        Real.exp (-8⁻¹ * ⟪m₂ - m₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (m₂ - m₁)⟫) := by
  have h_eq := ehellingerAffinity_multivariateGaussian m₁ m₂ hS₁ hS₂
  rw [ehellingerAffinity_eq_ofReal_hellingerAffinity] at h_eq
  have haff_nonneg : 0 ≤ hellingerAffinity (multivariateGaussian m₁ S₁)
      (multivariateGaussian m₂ S₂) := by
    rw [hellingerAffinity_def]
    exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  exact (ENNReal.ofReal_eq_ofReal_iff haff_nonneg
    (mvg_affinityCoeff_nonneg m₁ m₂ hS₁ hS₂)).mp h_eq

/-- **Normalized extended squared Hellinger distance of nondegenerate multivariate Gaussians**
$H^2(\mathcal{N}(m_1, S_1), \mathcal{N}(m_2, S_2)) = 1 - \mathrm{Aff}(\mathcal{N}(m_1, S_1),
\mathcal{N}(m_2, S_2))$. -/
theorem ehellingerSq_multivariateGaussian
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ehellingerSq (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (1 -
        (S₁.det ^ (4⁻¹ : ℝ) * S₂.det ^ (4⁻¹ : ℝ) /
          Real.sqrt ((2⁻¹ : ℝ) • (S₁ + S₂)).det) *
          Real.exp (-8⁻¹ * ⟪m₂ - m₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (m₂ - m₁)⟫)) := by
  have hsum := ehellingerSq_add_ehellingerAffinity
    (μ := multivariateGaussian m₁ S₁) (ν := multivariateGaussian m₂ S₂)
  rw [ehellingerAffinity_multivariateGaussian m₁ m₂ hS₁ hS₂] at hsum
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  have hsub := congrArg (· - ENNReal.ofReal (
    (S₁.det ^ (4⁻¹ : ℝ) * S₂.det ^ (4⁻¹ : ℝ) / Real.sqrt ((2⁻¹ : ℝ) • (S₁ + S₂)).det) *
      Real.exp (-8⁻¹ * ⟪m₂ - m₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (m₂ - m₁)⟫))) hsum
  rw [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top] at hsub
  rw [hsub, h1, ENNReal.ofReal_sub _ (mvg_affinityCoeff_nonneg m₁ m₂ hS₁ hS₂)]

/-- **Squared Hellinger distance of nondegenerate multivariate Gaussians**. -/
theorem hellingerSq_multivariateGaussian
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    hellingerSq (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      2 * (1 -
        (S₁.det ^ (4⁻¹ : ℝ) * S₂.det ^ (4⁻¹ : ℝ) /
          Real.sqrt ((2⁻¹ : ℝ) • (S₁ + S₂)).det) *
          Real.exp (-8⁻¹ * ⟪m₂ - m₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (m₂ - m₁)⟫)) := by
  have h2 := two_mul_ehellingerSq_eq_ofReal_hellingerSq
    (μ := multivariateGaussian m₁ S₁) (ν := multivariateGaussian m₂ S₂)
  have h2_ofReal : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [ehellingerSq_multivariateGaussian m₁ m₂ hS₁ hS₂] at h2
  conv_lhs at h2 => arg 1; rw [h2_ofReal]
  rw [← ENNReal.ofReal_mul zero_le_two] at h2
  have hsq_nonneg : 0 ≤ hellingerSq (multivariateGaussian m₁ S₁)
      (multivariateGaussian m₂ S₂) := by
    rw [hellingerSq_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  exact (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg zero_le_two (sub_nonneg.mpr (mvg_affinityCoeff_le_one m₁ m₂ hS₁ hS₂)))
    hsq_nonneg).mp h2 |>.symm

/-- **Bhattacharyya distance of nondegenerate multivariate Gaussians**
$d_{\mathrm{B}}(\mathcal{N}(m_1, S_1), \mathcal{N}(m_2, S_2)) = \frac{1}{2}\log\frac{\det(\bar S)}
{\sqrt{\det(S_1)\det(S_2)}} + \frac{1}{8}(m_2 - m_1)^T \bar{S}^{-1}(m_2 - m_1)$,
where $\bar{S} = \frac{1}{2}(S_1 + S_2)$. -/
theorem bhattacharyyaDist_multivariateGaussian
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    bhattacharyyaDist (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (
        2⁻¹ * Real.log (((2⁻¹ : ℝ) • (S₁ + S₂)).det / Real.sqrt (S₁.det * S₂.det)) +
          8⁻¹ * ⟪m₂ - m₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (m₂ - m₁)⟫) := by
  have h := renyiDiv_multivariateGaussian_of_pos m₁ m₂ hS₁ hS₂ (α := (2⁻¹ : ℝ))
    (by norm_num) (by norm_num)
  have hSbar : ((2⁻¹ : ℝ) • (S₁ + S₂)).PosDef := (hS₁.add hS₂).smul (by norm_num)
  have hhalf : (1 - (2⁻¹ : ℝ)) • S₁ + (2⁻¹ : ℝ) • S₂ = (2⁻¹ : ℝ) • (S₁ + S₂) := by
    rw [smul_add, show (1 - (2⁻¹ : ℝ)) = (2⁻¹ : ℝ) by norm_num]
  have h1 : 0 < S₁.det := hS₁.det_pos
  have h2 : 0 < S₂.det := hS₂.det_pos
  have hbar : 0 < ((2⁻¹ : ℝ) • (S₁ + S₂)).det := hSbar.det_pos
  have hskew := skewedBhattacharyyaDiv_eq_mul_renyiDiv
    (μ := multivariateGaussian m₁ S₁) (ν := multivariateGaussian m₂ S₂) (β := 1 / 2)
    (by norm_num) (by norm_num)
  rw [skewedBhattacharyyaDiv_half, one_div] at hskew
  have h12 : (1 - (2⁻¹ : ℝ)) = (2⁻¹ : ℝ) := by norm_num
  rw [h12] at hskew h hhalf
  rw [hskew, h, hhalf, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have hdet_eq : S₁.det ^ ((2⁻¹ : ℝ) / 2) * S₂.det ^ ((2⁻¹ : ℝ) / 2) /
      Real.sqrt ((2⁻¹ : ℝ) • (S₁ + S₂)).det =
      (Real.sqrt (S₁.det * S₂.det) / ((2⁻¹ : ℝ) • (S₁ + S₂)).det) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.div_rpow (Real.rpow_nonneg (mul_pos h1 h2).le _) hbar.le,
      ← Real.rpow_mul (mul_pos h1 h2).le,
      Real.mul_rpow h1.le h2.le]
    congr 1
    · congr 1
      · congr 1; norm_num
      · congr 1; norm_num
  rw [hdet_eq, Real.log_rpow (by positivity),
    show ((2⁻¹ : ℝ) - 1)⁻¹ * ((1 / 2 : ℝ) *
      Real.log (Real.sqrt (S₁.det * S₂.det) / ((2⁻¹ : ℝ) • (S₁ + S₂)).det)) =
      -Real.log (Real.sqrt (S₁.det * S₂.det) / ((2⁻¹ : ℝ) • (S₁ + S₂)).det) by ring_nf,
    ← Real.log_inv (Real.sqrt (S₁.det * S₂.det) / ((2⁻¹ : ℝ) • (S₁ + S₂)).det),
    inv_div, ← neg_sub m₂ m₁, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  ring_nf

end HellingerAndRenyi

section Witness

private theorem hellingerAffinity_multivariateGaussian_fin_two_witness :
    let m₁ : EuclideanSpace ℝ (Fin 2) := 0
    let m₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    hellingerAffinity (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      (3 : ℝ) ^ (4⁻¹ : ℝ) / Real.sqrt 2 * Real.exp (-4⁻¹ : ℝ) ∧
    0 < hellingerAffinity (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ∧
    (ehellingerSq (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal =
      1 - (3 : ℝ) ^ (4⁻¹ : ℝ) / Real.sqrt 2 * Real.exp (-4⁻¹ : ℝ) ∧
    0 < ehellingerSq (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) := by
  intro m₁ m₂ S₁ S₂
  have hS₁ : S₁.PosDef := Matrix.PosDef.one
  have hS₂ : S₂.PosDef :=
    Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hSbar : (2⁻¹ : ℝ) • (S₁ + S₂) = Matrix.diagonal ![2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S₁, S₂, Matrix.diagonal] <;> norm_num
  have hdet₁ : S₁.det = 1 := Matrix.det_one
  have hdet₂ : S₂.det = 3 := by simp [S₂, Matrix.det_diagonal]
  have hdet_bar : ((2⁻¹ : ℝ) • (S₁ + S₂)).det = 2 := by
    rw [hSbar, Matrix.det_diagonal]; norm_num
  have hinv_bar : ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹ = Matrix.diagonal ![2⁻¹, 1] := by
    rw [hSbar]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hquad : ⟪m₂ - m₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (m₂ - m₁)⟫ = 2 := by
    rw [hinv_bar, sub_zero]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, m₂]
    norm_num
  have haff : hellingerAffinity (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      (3 : ℝ) ^ (4⁻¹ : ℝ) / Real.sqrt 2 * Real.exp (-4⁻¹ : ℝ) := by
    rw [hellingerAffinity_multivariateGaussian m₁ m₂ hS₁ hS₂, hdet₁, hdet₂, hdet_bar, hquad]
    simp [Real.one_rpow]; ring_nf
  have hpos : 0 < hellingerAffinity (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) := by
    rw [haff]; positivity
  have hes : (ehellingerSq (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal =
      1 - (3 : ℝ) ^ (4⁻¹ : ℝ) / Real.sqrt 2 * Real.exp (-4⁻¹ : ℝ) := by
    rw [ehellingerSq_multivariateGaussian m₁ m₂ hS₁ hS₂, hdet₁, hdet₂, hdet_bar, hquad,
      ENNReal.toReal_ofReal]
    · simp [Real.one_rpow]; ring_nf
    · have hle : (3 : ℝ) ^ (4⁻¹ : ℝ) / Real.sqrt 2 * Real.exp (-4⁻¹ : ℝ) ≤ 1 := by
        have h' : ehellingerAffinity (multivariateGaussian m₁ S₁)
            (multivariateGaussian m₂ S₂) ≤ 1 := by
          rw [ehellingerAffinity_def]; exact hellingerIntegral_le_one (by norm_num)
        rw [ehellingerAffinity_eq_ofReal_hellingerAffinity, haff] at h'
        exact ENNReal.ofReal_le_one.mp h'
      have heq_sub : 1 - (1 ^ (4⁻¹ : ℝ) * 3 ^ (4⁻¹ : ℝ) / Real.sqrt 2) * Real.exp (-8⁻¹ * 2) =
          1 - (3 : ℝ) ^ (4⁻¹ : ℝ) / Real.sqrt 2 * Real.exp (-4⁻¹ : ℝ) := by
        simp [Real.one_rpow]; ring_nf
      rw [heq_sub]; linarith
  have hne : multivariateGaussian m₁ S₁ ≠ multivariateGaussian m₂ S₂ := by
    intro heq
    have hm := congrArg (fun μ ↦ ∫ x, x ∂μ) heq
    simp only [integral_id_multivariateGaussian] at hm
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hm
    simp [m₁, m₂] at h0
  refine ⟨haff, hpos, hes, pos_iff_ne_zero.mpr (mt ehellingerSq_eq_zero_iff.mp hne)⟩

end Witness

end PaperLib.InformationTheory
