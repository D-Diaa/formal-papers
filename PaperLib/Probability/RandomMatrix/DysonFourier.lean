module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Weighted Fourier Inversion on Dyson Hermitian Spaces and Complex Gamma-Laplace Integral

Foundational Fourier-analytic and complex Gamma-integral tools on the canonical Dyson Hermitian
matrix spaces `ProbabilityTheory.DysonHermMatrix β c` ($\beta \in \{1, 2, 4\}$), proved under
standard Lean axioms.

## Main definitions

This file introduces no new public definitions; it establishes analytical results on the existing
`ProbabilityTheory.DysonHermMatrix`, `ProbabilityTheory.dysonHermVolume`, and
`ProbabilityTheory.dysonHermTraceWeight` carriers.

## Main results

* `PaperLib.ProbabilityTheory.integrable_dysonHerm_fourier_schwartz`: Lebesgue integrability of
  the trace-weighted Fourier integrand of a Schwartz function on `DysonHermMatrix β c`.
* `PaperLib.ProbabilityTheory.dysonHerm_fourier_inversion_schwartz`: exact trace-weighted Fourier
  inversion for Schwartz functions on `DysonHermMatrix β c` with the canonical determinant factor.
* `PaperLib.ProbabilityTheory.integrableOn_Ioi_rpow_mul_cexp_neg_sq`: Lebesgue integrability of
  $l \mapsto 2 l^{2\alpha - 1} e^{-w l^2}$ on $(0, \infty)$ for $\alpha > 0$ and
  $\mathrm{Re}(w) > 0$.
* `PaperLib.ProbabilityTheory.integral_Ioi_rpow_mul_cexp_neg_sq`: exact evaluation
  $\int_0^\infty 2 l^{2\alpha - 1} e^{-w l^2}\,dl = \Gamma(\alpha) w^{-\alpha}$ for $\alpha > 0$
  and $\mathrm{Re}(w) > 0$ by analytic continuation and the change of variables $u = l^2$.

## References

* E. M. Stein and R. Shakarchi, *Fourier Analysis: An Introduction*, Princeton Lectures in
  Analysis **1**, Princeton University Press, 2003.
* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford Mathematical Monographs,
  Clarendon Press, Oxford, 1994.
* P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs **34**,
  Princeton University Press, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology Real Complex
open scoped BigOperators ENNReal FourierTransform Matrix RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Section 1: Weighted Fourier Inversion on Dyson Hermitian Matrix Spaces -/

section DysonFourierInversion

private def dysonCoordMeasEquiv (β : DysonIndex) (c : ℕ) :
    DysonHermMatrix β c ≃ᵐ (Fin (β.realDimHerm c) → ℝ) where
  toEquiv := (DysonHermMatrix.coordEquiv β c).toEquiv
  measurable_toFun := (DysonHermMatrix.continuous_coordEquiv β c).measurable
  measurable_invFun := (DysonHermMatrix.continuous_coordEquiv_symm β c).measurable

private def dysonToEuclidMeasEquiv (β : DysonIndex) (c : ℕ) :
    EuclideanSpace ℝ (Fin (β.realDimHerm c)) ≃ᵐ DysonHermMatrix β c :=
  (MeasurableEquiv.toLp 2 (Fin (β.realDimHerm c) → ℝ)).symm.trans
    (dysonCoordMeasEquiv β c).symm

private lemma dysonToEuclidMeasEquiv_apply (β : DysonIndex) (c : ℕ)
    (x : EuclideanSpace ℝ (Fin (β.realDimHerm c))) :
    dysonToEuclidMeasEquiv β c x = (DysonHermMatrix.coordEquiv β c).symm (WithLp.ofLp x) := rfl

private lemma dysonToEuclidMeasEquiv_symm_apply (β : DysonIndex) (c : ℕ)
    (ρ : DysonHermMatrix β c) :
    (dysonToEuclidMeasEquiv β c).symm ρ = WithLp.toLp 2 (DysonHermMatrix.coordEquiv β c ρ) := rfl

private lemma map_dysonToEuclidMeasEquiv_volume (β : DysonIndex) (c : ℕ) :
    Measure.map (dysonToEuclidMeasEquiv β c) volume = dysonHermVolume β c := by
  have h1 : Measure.map (MeasurableEquiv.toLp 2 (Fin (β.realDimHerm c) → ℝ)).symm volume =
      volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (ι := Fin (β.realDimHerm c))).map_eq
  rw [dysonHermVolume_def]
  change Measure.map
    ((dysonCoordMeasEquiv β c).symm ∘
      (MeasurableEquiv.toLp 2 (Fin (β.realDimHerm c) → ℝ)).symm) volume = _
  rw [← Measure.map_map (dysonCoordMeasEquiv β c).symm.measurable
    (MeasurableEquiv.toLp 2 (Fin (β.realDimHerm c) → ℝ)).symm.measurable, h1]
  rfl

private lemma dysonTraceWeightDivTwoPi_pos (β : DysonIndex) (c : ℕ)
    (i : Fin (β.realDimHerm c)) :
    0 < dysonHermTraceWeight β c i / (2 * Real.pi) :=
  div_pos (dysonHermTraceWeight_pos β c i) (by positivity)

private def dysonWeightLinearEquiv (β : DysonIndex) (c : ℕ) :
    EuclideanSpace ℝ (Fin (β.realDimHerm c)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (β.realDimHerm c)) where
  toFun x := WithLp.toLp 2 (fun i ↦ (dysonHermTraceWeight β c i / (2 * Real.pi)) * x.ofLp i)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' r x := by
    ext i
    simp [mul_left_comm]
  invFun x := WithLp.toLp 2 (fun i ↦ (dysonHermTraceWeight β c i / (2 * Real.pi))⁻¹ * x.ofLp i)
  left_inv x := by
    ext i
    have hw : dysonHermTraceWeight β c i / (2 * Real.pi) ≠ 0 :=
      (dysonTraceWeightDivTwoPi_pos β c i).ne'
    change (dysonHermTraceWeight β c i / (2 * Real.pi))⁻¹ *
      ((dysonHermTraceWeight β c i / (2 * Real.pi)) * x.ofLp i) = x.ofLp i
    rw [inv_mul_cancel_left₀ hw]
  right_inv x := by
    ext i
    have hw : dysonHermTraceWeight β c i / (2 * Real.pi) ≠ 0 :=
      (dysonTraceWeightDivTwoPi_pos β c i).ne'
    change (dysonHermTraceWeight β c i / (2 * Real.pi)) *
      ((dysonHermTraceWeight β c i / (2 * Real.pi))⁻¹ * x.ofLp i) = x.ofLp i
    rw [mul_inv_cancel_left₀ hw]

private def dysonWeightCLE (β : DysonIndex) (c : ℕ) :
    EuclideanSpace ℝ (Fin (β.realDimHerm c)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (β.realDimHerm c)) :=
  (dysonWeightLinearEquiv β c).toContinuousLinearEquiv

private lemma dysonWeightCLE_apply (β : DysonIndex) (c : ℕ)
    (x : EuclideanSpace ℝ (Fin (β.realDimHerm c))) (i : Fin (β.realDimHerm c)) :
    (dysonWeightCLE β c x).ofLp i = (dysonHermTraceWeight β c i / (2 * Real.pi)) * x.ofLp i := rfl

private lemma det_dysonWeightCLE (β : DysonIndex) (c : ℕ) :
    (dysonWeightCLE β c).toContinuousLinearMap.det =
      ∏ i : Fin (β.realDimHerm c), dysonHermTraceWeight β c i / (2 * Real.pi) := by
  let b := (EuclideanSpace.basisFun (Fin (β.realDimHerm c)) ℝ).toBasis
  change LinearMap.det (dysonWeightCLE β c : EuclideanSpace ℝ (Fin (β.realDimHerm c)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin (β.realDimHerm c))) = _
  rw [← LinearMap.det_toMatrix b]
  have hmat :
      LinearMap.toMatrix b b
        (dysonWeightCLE β c : EuclideanSpace ℝ (Fin (β.realDimHerm c)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (β.realDimHerm c))) =
      Matrix.diagonal (fun i ↦ dysonHermTraceWeight β c i / (2 * Real.pi)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, b, dysonWeightCLE, dysonWeightLinearEquiv,
      Matrix.diagonal_apply, EuclideanSpace.basisFun_apply]
  rw [hmat, Matrix.det_diagonal]

private lemma det_dysonWeightCLE_pos (β : DysonIndex) (c : ℕ) :
    0 < (dysonWeightCLE β c).toContinuousLinearMap.det := by
  rw [det_dysonWeightCLE]
  exact Finset.prod_pos fun i _ ↦ dysonTraceWeightDivTwoPi_pos β c i

private lemma two_pi_mul_inner_dysonWeightCLE (β : DysonIndex) (c : ℕ)
    (x y : EuclideanSpace ℝ (Fin (β.realDimHerm c))) :
    ((2 * Real.pi * ⟪x, dysonWeightCLE β c y⟫ : ℝ) : ℂ) =
      Matrix.trace
        (((dysonToEuclidMeasEquiv β c x : DysonHermMatrix β c) :
            Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
          ((dysonToEuclidMeasEquiv β c y : DysonHermMatrix β c) :
            Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)) := by
  rw [DysonHermMatrix.trace_mul_eq_sum_coordEquiv]
  have hx : ∀ i, DysonHermMatrix.coordEquiv β c (dysonToEuclidMeasEquiv β c x) i = x.ofLp i :=
    fun i ↦ by simp [dysonToEuclidMeasEquiv_apply]
  have hy : ∀ i, DysonHermMatrix.coordEquiv β c (dysonToEuclidMeasEquiv β c y) i = y.ofLp i :=
    fun i ↦ by simp [dysonToEuclidMeasEquiv_apply]
  simp_rw [hx, hy]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [RCLike.inner_apply, conj_trivial, dysonWeightCLE_apply]
  field_simp [hpi]

private lemma dysonHerm_fourier_eq_fourier_comp (β : DysonIndex) (c : ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin (β.realDimHerm c))) ℂ)
    (y : EuclideanSpace ℝ (Fin (β.realDimHerm c))) :
    (∫ ρ : DysonHermMatrix β c,
        g (WithLp.toLp 2 (DysonHermMatrix.coordEquiv β c ρ)) *
          Complex.exp
            (-Complex.I *
              Matrix.trace
                ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                  ((dysonToEuclidMeasEquiv β c y : DysonHermMatrix β c) :
                    Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
        ∂(dysonHermVolume β c)) =
      𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ) (dysonWeightCLE β c y) := by
  rw [← map_dysonToEuclidMeasEquiv_volume β c, integral_map_equiv, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hx : WithLp.toLp 2 (DysonHermMatrix.coordEquiv β c (dysonToEuclidMeasEquiv β c x)) = x := by
    ext i; simp [dysonToEuclidMeasEquiv_apply]
  rw [hx, ← two_pi_mul_inner_dysonWeightCLE β c x y, smul_eq_mul, mul_comm]
  congr 1
  push_cast
  ring_nf

/-- The trace-weighted Fourier transform of a Schwartz function on `DysonHermMatrix β c` is
integrable with respect to the canonical Dyson Hermitian volume measure `dysonHermVolume β c`. -/
theorem integrable_dysonHerm_fourier_schwartz (β : DysonIndex) (c : ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin (β.realDimHerm c))) ℂ) :
    Integrable
      (fun σ : DysonHermMatrix β c ↦
        ∫ ρ : DysonHermMatrix β c,
          g (WithLp.toLp 2 (DysonHermMatrix.coordEquiv β c ρ)) *
            Complex.exp
              (-Complex.I *
                Matrix.trace
                  ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                    (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
          ∂(dysonHermVolume β c))
      (dysonHermVolume β c) := by
  rw [← map_dysonToEuclidMeasEquiv_volume β c,
    MeasureTheory.integrable_map_equiv (dysonToEuclidMeasEquiv β c)]
  have heq :
      (fun σ : DysonHermMatrix β c ↦
        ∫ ρ : DysonHermMatrix β c,
          g (WithLp.toLp 2 (DysonHermMatrix.coordEquiv β c ρ)) *
            Complex.exp
              (-Complex.I *
                Matrix.trace
                  ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                    (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
          ∂(Measure.map (dysonToEuclidMeasEquiv β c) volume)) ∘
        (dysonToEuclidMeasEquiv β c) =
      (fun y ↦ 𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ) (dysonWeightCLE β c y)) := by
    ext y
    simp only [Function.comp_apply, map_dysonToEuclidMeasEquiv_volume]
    exact dysonHerm_fourier_eq_fourier_comp β c g y
  rw [heq]
  have hFg : Integrable (𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).integrable
  have hL := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := volume) (f := dysonWeightCLE β c)
    (f' := fun _ ↦ (dysonWeightCLE β c).toContinuousLinearMap)
    MeasurableSet.univ
    (fun y _ ↦ (dysonWeightCLE β c).hasFDerivAt.hasFDerivWithinAt)
    (dysonWeightCLE β c).injective.injOn
    (𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ))).mp
  have himg : (dysonWeightCLE β c) '' Set.univ = Set.univ :=
    Set.image_univ.trans (dysonWeightCLE β c).surjective.range_eq
  rw [himg, integrableOn_univ, integrableOn_univ] at hL
  have hscaled := hL hFg
  have hdet : |(dysonWeightCLE β c).toContinuousLinearMap.det| ≠ 0 :=
    (abs_pos.mpr (det_dysonWeightCLE_pos β c).ne').ne'
  have hinv := hscaled.smul |(dysonWeightCLE β c).toContinuousLinearMap.det|⁻¹
  refine hinv.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  change |(dysonWeightCLE β c).toContinuousLinearMap.det|⁻¹ •
      (|(dysonWeightCLE β c).toContinuousLinearMap.det| •
        𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ) (dysonWeightCLE β c y)) = _
  rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Exact trace-weighted Fourier inversion formula for Schwartz functions on
`DysonHermMatrix β c` with respect to `dysonHermVolume β c`. -/
theorem dysonHerm_fourier_inversion_schwartz (β : DysonIndex) (c : ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin (β.realDimHerm c))) ℂ)
    (ρ : DysonHermMatrix β c) :
    ∫ σ : DysonHermMatrix β c,
      (∫ ρ' : DysonHermMatrix β c,
        g (WithLp.toLp 2 (DysonHermMatrix.coordEquiv β c ρ')) *
          Complex.exp
            (-Complex.I *
              Matrix.trace
                ((ρ' : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                  (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
        ∂(dysonHermVolume β c)) *
      Complex.exp
        (Complex.I *
          Matrix.trace
            ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
              (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
      ∂(dysonHermVolume β c) =
    (((((2 * Real.pi / (β.gamma2 : ℝ)) ^ c *
      (Real.pi / (β.gamma2 : ℝ)) ^ ((β : ℕ) * (c * (c - 1) / 2))) : ℝ) : ℂ)) *
      g (WithLp.toLp 2 (DysonHermMatrix.coordEquiv β c ρ)) := by
  let x : EuclideanSpace ℝ (Fin (β.realDimHerm c)) := (dysonToEuclidMeasEquiv β c).symm ρ
  have hxρ : dysonToEuclidMeasEquiv β c x = ρ := (dysonToEuclidMeasEquiv β c).apply_symm_apply ρ
  have houter :
      (∫ σ : DysonHermMatrix β c,
        (∫ ρ' : DysonHermMatrix β c,
          g (WithLp.toLp 2 (DysonHermMatrix.coordEquiv β c ρ')) *
            Complex.exp
              (-Complex.I *
                Matrix.trace
                  ((ρ' : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                    (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
          ∂(dysonHermVolume β c)) *
        Complex.exp
          (Complex.I *
            Matrix.trace
              ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
                (σ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
        ∂(dysonHermVolume β c)) =
      ∫ y : EuclideanSpace ℝ (Fin (β.realDimHerm c)),
        Complex.exp ((2 * Real.pi * ⟪dysonWeightCLE β c y, x⟫ : ℝ) * Complex.I) •
          𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ) (dysonWeightCLE β c y) := by
    conv_lhs => rw [← map_dysonToEuclidMeasEquiv_volume β c]
    rw [integral_map_equiv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [map_dysonToEuclidMeasEquiv_volume, dysonHerm_fourier_eq_fourier_comp β c g y, ← hxρ,
      ← two_pi_mul_inner_dysonWeightCLE β c x y, real_inner_comm x (dysonWeightCLE β c y),
      smul_eq_mul, mul_comm]
    congr 1
    push_cast
    ring_nf
  rw [houter]
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := dysonWeightCLE β c)
    (f' := fun _ ↦ (dysonWeightCLE β c).toContinuousLinearMap)
    MeasurableSet.univ
    (fun y _ ↦ (dysonWeightCLE β c).hasFDerivAt.hasFDerivWithinAt)
    (dysonWeightCLE β c).injective.injOn
    (fun z ↦ Complex.exp ((2 * Real.pi * ⟪z, x⟫ : ℝ) * Complex.I) •
      𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ) z)
  have himg : (dysonWeightCLE β c) '' Set.univ = Set.univ :=
    Set.image_univ.trans (dysonWeightCLE β c).surjective.range_eq
  rw [himg, setIntegral_univ, setIntegral_univ, integral_smul] at hcov
  have hdet_pos : 0 < (dysonWeightCLE β c).toContinuousLinearMap.det := det_dysonWeightCLE_pos β c
  have hdet_ne : |(dysonWeightCLE β c).toContinuousLinearMap.det| ≠ 0 :=
    (abs_pos.mpr hdet_pos.ne').ne'
  have hint_eq :
      (∫ y : EuclideanSpace ℝ (Fin (β.realDimHerm c)),
        Complex.exp ((2 * Real.pi * ⟪dysonWeightCLE β c y, x⟫ : ℝ) * Complex.I) •
          𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ) (dysonWeightCLE β c y)) =
      |(dysonWeightCLE β c).toContinuousLinearMap.det|⁻¹ •
        ∫ z : EuclideanSpace ℝ (Fin (β.realDimHerm c)),
          Complex.exp ((2 * Real.pi * ⟪z, x⟫ : ℝ) * Complex.I) •
            𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ) z := by
    rw [hcov, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  rw [hint_eq, ← Real.fourierInv_eq']
  have hFg : Integrable (𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).integrable
  have hinv :
      𝓕⁻ (𝓕 (g : EuclideanSpace ℝ (Fin (β.realDimHerm c)) → ℂ)) x = g x :=
    congrFun (g.continuous.fourierInv_fourier_eq g.integrable hFg) x
  rw [hinv, Complex.real_smul, abs_of_pos hdet_pos, det_dysonWeightCLE,
    prod_dysonHermTraceWeight_div_two_pi]
  have hconst :
      (((β.gamma2 : ℝ) / (2 * Real.pi)) ^ c *
          ((β.gamma2 : ℝ) / Real.pi) ^ ((β : ℕ) * (c * (c - 1) / 2)))⁻¹ =
        (2 * Real.pi / (β.gamma2 : ℝ)) ^ c *
          (Real.pi / (β.gamma2 : ℝ)) ^ ((β : ℕ) * (c * (c - 1) / 2)) := by
    rw [mul_inv, ← inv_pow, ← inv_pow, inv_div, inv_div]
  rw [hconst]
  rfl

end DysonFourierInversion

/-! ### Section 2: Complex Gamma-Laplace Integral -/

section ComplexGammaIntegral

private lemma integrableOn_Ioi_rpow_mul_cexp_neg {α : ℝ} (hα : 0 < α) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn
      (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-w * (u : ℂ)))
      (Set.Ioi 0) volume := by
  have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-(w.re * u)))
      (Set.Ioi 0) volume :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα hw
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-w * (u : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt hu))
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
    Complex.norm_exp]
  have hre : (-w * (u : ℂ)).re = -(w.re * u) := by
    simp [Complex.mul_re]
  rw [hre]

private lemma differentiableOn_gammaLaplace {α : ℝ} (hα : 0 < α) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ u in Set.Ioi (0 : ℝ), ((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-w * (u : ℂ)))
      {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀
  have hr : 0 < w₀.re / 2 := half_pos hw₀
  let F : ℂ → ℝ → ℂ := fun w u ↦ ((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-w * (u : ℂ))
  let F' : ℂ → ℝ → ℂ :=
    fun w u ↦ ((u ^ (α - 1) : ℝ) : ℂ) * (-(u : ℂ) * Complex.exp (-w * (u : ℂ)))
  let bound : ℝ → ℝ := fun u ↦ u ^ ((α + 1) - 1) * Real.exp (-(w₀.re / 2 * u))
  have hderiv : HasDerivAt (fun w ↦ ∫ u in Set.Ioi (0 : ℝ), F w u)
      (∫ u in Set.Ioi (0 : ℝ), F' w₀ u) w₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
      (Metric.ball_mem_nhds w₀ hr) ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.Eventually.of_forall fun w ↦ ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt hu))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    · exact integrableOn_Ioi_rpow_mul_cexp_neg hα hw₀
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt hu))).mul
        ((Complex.continuous_ofReal.neg.mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).continuousOn)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
      have hu0 : 0 < u := hu
      have hw_re : w₀.re / 2 ≤ w.re := by
        have h1 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
        have h2 : ‖w - w₀‖ < w₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        linarith [neg_abs_le (w.re - w₀.re)]
      simp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), Real.norm_of_nonneg hu0.le,
        Complex.norm_exp]
      have hre : (-w * (u : ℂ)).re = -(w.re * u) := by simp [Complex.mul_re]
      rw [hre, ← mul_assoc]
      have hpow : u ^ (α - 1) * u = u ^ ((α + 1) - 1) := by
        calc u ^ (α - 1) * u = u ^ (α - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = u ^ ((α - 1) + 1) := (Real.rpow_add hu0 _ _).symm
          _ = u ^ ((α + 1) - 1) := by ring_nf
      rw [hpow]
      gcongr
    · exact TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ w _
      have h1 : HasDerivAt (fun z : ℂ ↦ -z * (u : ℂ)) (-(u : ℂ)) w := by
        simpa using (hasDerivAt_id w).neg.mul_const (u : ℂ)
      have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * (u : ℂ)))
          (Complex.exp (-w * (u : ℂ)) * -(u : ℂ)) w := h1.cexp
      simpa [F, F', mul_comm] using h2.const_mul ((u ^ (α - 1) : ℝ) : ℂ)
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma integral_Ioi_rpow_mul_exp_neg_real {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-(t * u)) =
      Real.Gamma α * t ^ (-α) := by
  have hmul : ∫ u in Set.Ioi (0 : ℝ), (t * u) ^ (α - 1) * Real.exp (-(t * u)) =
      t⁻¹ * Real.Gamma α := by
    have hcov := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-s)) 0 ht
    simp only [mul_zero, smul_eq_mul] at hcov
    rw [hcov, Real.Gamma_eq_integral hα]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  have hfactor :
      (∫ u in Set.Ioi (0 : ℝ), (t * u) ^ (α - 1) * Real.exp (-(t * u))) =
        t ^ (α - 1) * ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-(t * u)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow ht.le hu.le, mul_assoc]
  have htp : t ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hres :
      ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-(t * u)) =
        (t ^ (α - 1))⁻¹ * (t⁻¹ * Real.Gamma α) := by
    rw [← hmul, hfactor, inv_mul_cancel_left₀ htp]
  rw [hres]
  have hpow : (t ^ (α - 1))⁻¹ * t⁻¹ = t ^ (-α) := by
    rw [← Real.rpow_neg ht.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1
    ring
  calc (t ^ (α - 1))⁻¹ * (t⁻¹ * Real.Gamma α)
      = Real.Gamma α * ((t ^ (α - 1))⁻¹ * t⁻¹) := by ring
    _ = Real.Gamma α * t ^ (-α) := by rw [hpow]

private lemma integral_Ioi_rpow_mul_cexp_neg {α : ℝ} (hα : 0 < α) {w : ℂ} (hw : 0 < w.re) :
    ∫ u in Set.Ioi (0 : ℝ), ((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-w * (u : ℂ)) =
      (Real.Gamma α : ℂ) * w ^ (-(α : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let F : ℂ → ℂ :=
    fun z ↦ ∫ u in Set.Ioi (0 : ℝ), ((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))
  let G : ℂ → ℂ := fun z ↦ (Real.Gamma α : ℂ) * z ^ (-(α : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hz₁' : 0 < z₁.re := hz₁
    have hz₂' : 0 < z₂.re := hz₂
    change 0 < (a • z₁ + b • z₂).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hz₂'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₁') (mul_nonneg hb hz₂'.le)
  have hF_an : AnalyticOnNhd ℂ F U := (differentiableOn_gammaLaplace hα).analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro z hz
    have hslit : z ∈ Complex.slitPlane := Or.inl hz
    exact ((hasDerivAt_id z).cpow_const hslit).const_mul (Real.Gamma α : ℂ)
      |>.differentiableAt.differentiableWithinAt
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  have hreal : ∀ t : ℝ, 0 < t → F (t : ℂ) = G (t : ℂ) := by
    intro t ht
    simp only [F, G]
    have hcongr :
        (∫ u in Set.Ioi (0 : ℝ), ((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (u : ℂ))) =
          ∫ u in Set.Ioi (0 : ℝ), ((u ^ (α - 1) * Real.exp (-(t * u)) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    have hlift :
        (∫ u in Set.Ioi (0 : ℝ), ((u ^ (α - 1) * Real.exp (-(t * u)) : ℝ) : ℂ)) =
          ((∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-(t * u)) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hcongr, hlift, integral_Ioi_rpow_mul_exp_neg_real hα ht, Complex.ofReal_mul]
    congr 1
    rw [Complex.ofReal_cpow ht.le]
    simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        exact (Complex.continuous_ofReal.tendsto 1).comp h0
      · refine Filter.Eventually.of_forall fun n ↦ ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, seq]
        intro heq
        have h1' : (1 : ℝ) + 1 / ((n : ℝ) + 1) = 1 := Complex.ofReal_injective heq
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hev : ∀ᶠ n : ℕ in atTop, F (seq n) = G (seq n) :=
      Filter.Eventually.of_forall fun n ↦ hreal _ (by positivity)
    exact htend.frequently hev.frequently
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conn h1 hfreq hw

private lemma sq_image_Ioi_zero : (fun l : ℝ ↦ l ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext u
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact sq_pos_of_pos hl
  · intro hu
    refine ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩

private lemma sq_injOn_Ioi_zero : Set.InjOn (fun l : ℝ ↦ l ^ 2) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := le_of_lt hx
  have hy0 : 0 ≤ y := le_of_lt hy
  nlinarith [sq_nonneg (x - y)]

private lemma abs_deriv_sq_smul_eq {α : ℝ} (w : ℂ) {l : ℝ} (hl : 0 < l) :
    |(2 : ℝ) * l| • ((((l ^ 2) ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-w * ((l ^ 2 : ℝ) : ℂ))) =
      (2 : ℂ) * ((l ^ (2 * α - 1) : ℝ) : ℂ) * Complex.exp (-w * (l : ℂ) ^ 2) := by
  rw [abs_of_pos (mul_pos two_pos hl), Complex.real_smul, ← mul_assoc]
  have hpow : l * (l ^ 2) ^ (α - 1) = l ^ (2 * α - 1) := by
    have hsq : (l ^ 2) ^ (α - 1) = l ^ (2 * (α - 1)) := by
      rw [show l ^ 2 = l ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hl.le]
    rw [hsq]
    calc l * l ^ (2 * (α - 1)) = l ^ (1 : ℝ) * l ^ (2 * (α - 1)) := by rw [Real.rpow_one]
      _ = l ^ (1 + 2 * (α - 1)) := (Real.rpow_add hl _ _).symm
      _ = l ^ (2 * α - 1) := by ring_nf
  have hcast : ((l ^ 2 : ℝ) : ℂ) = (l : ℂ) ^ 2 := by push_cast; rfl
  rw [hcast]
  congr 1
  calc ((2 * l : ℝ) : ℂ) * (((l ^ 2) ^ (α - 1) : ℝ) : ℂ)
      = ((2 * (l * (l ^ 2) ^ (α - 1)) : ℝ) : ℂ) := by push_cast; ring
    _ = ((2 * l ^ (2 * α - 1) : ℝ) : ℂ) := by rw [hpow]
    _ = (2 : ℂ) * ((l ^ (2 * α - 1) : ℝ) : ℂ) := by push_cast; rfl

/-- Integrability of the complex Gaussian-power integrand
$l \mapsto 2 l^{2\alpha - 1} e^{-w l^2}$ on $(0, \infty)$ for $\alpha > 0$ and
$\mathrm{Re}(w) > 0$. -/
theorem integrableOn_Ioi_rpow_mul_cexp_neg_sq {α : ℝ} (hα : 0 < α) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn
      (fun l : ℝ ↦ (2 : ℂ) * ((l ^ (2 * α - 1) : ℝ) : ℂ) * Complex.exp (-w * (l : ℂ) ^ 2))
      (Set.Ioi 0) volume := by
  have hint := integrableOn_Ioi_rpow_mul_cexp_neg hα hw
  rw [← sq_image_Ioi_zero] at hint
  have hiff := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi
    (fun l _ ↦ by simpa using (hasDerivAt_pow 2 l).hasDerivWithinAt (s := Set.Ioi 0))
    sq_injOn_Ioi_zero
    (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-w * (u : ℂ)))).mp hint
  refine hiff.congr_fun (fun l hl ↦ ?_) measurableSet_Ioi
  exact abs_deriv_sq_smul_eq w hl

/-- Exact evaluation of the complex Gaussian-power integral
$\int_0^\infty 2 l^{2\alpha - 1} e^{-w l^2}\,dl = \Gamma(\alpha) w^{-\alpha}$ for
$\alpha > 0$ and $\mathrm{Re}(w) > 0$. -/
theorem integral_Ioi_rpow_mul_cexp_neg_sq {α : ℝ} (hα : 0 < α) {w : ℂ} (hw : 0 < w.re) :
    ∫ l in Set.Ioi (0 : ℝ),
      (2 : ℂ) * ((l ^ (2 * α - 1) : ℝ) : ℂ) * Complex.exp (-w * (l : ℂ) ^ 2) =
    (Real.Gamma α : ℂ) * w ^ (-(α : ℂ)) := by
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi
    (fun l _ ↦ by simpa using (hasDerivAt_pow 2 l).hasDerivWithinAt (s := Set.Ioi 0))
    sq_injOn_Ioi_zero
    (fun u : ℝ ↦ ((u ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-w * (u : ℂ)))
  rw [sq_image_Ioi_zero, integral_Ioi_rpow_mul_cexp_neg hα hw] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun l hl ↦ ?_
  exact (abs_deriv_sq_smul_eq w hl).symm

end ComplexGammaIntegral

end PaperLib.ProbabilityTheory
