module

public import PaperLib.Analysis.SpecialFunctions.MultivariateGamma
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Integral

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Type I and Type II Riesz Cone Integrals

This module evaluates the unscaled and scaled Type I and Type II Riesz Laplace integrals on the
positive-definite real symmetric cone inside `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`
against `TauCeti.symmetricLebesgue m`.

In Cholesky coordinates $A = L L^{\mathsf{T}}$ with $L$ lower-triangular and positive on the
diagonal, the generalized power $q_\kappa(L L^{\mathsf{T}})$ splits into
$\prod_{i=0}^{m-1} L_{ii}^{2 \kappa_i}$. Combined with `TauCeti`'s Cholesky Jacobian, Fubini's
theorem evaluates the unscaled Type I cone integral to `Real.genMultivariateGamma 1 a κ` whenever
$i / 2 < a + \kappa_i$ for all $i \in \mathrm{Fin}\, m$. Lower-triangular Cholesky congruence then
yields the scaled Type I integral with factor $\det(S)^a q_\kappa(S)$.

Conjugating the lower-triangular Cholesky factor of $J S J$ by the order-reversing permutation
matrix `ProbabilityTheory.revPermMatrix` constructs the upper-triangular Cholesky factor
`ProbabilityTheory.upperCholesky` ($U U^{\mathsf{T}} = S$) and proves the reversal duality
$q_\kappa((J A J)^{-1}) = q_{(j \mapsto -\kappa_{m - 1 - j})}(A)$. Congruence by $J$ and by $U$
then evaluates the unscaled and scaled Type II Riesz cone integrals in terms of
`Real.negGenMultivariateGamma 1 a κ` whenever $(m - 1 - i) / 2 < a - \kappa_i$ for all $i$.

## Main declarations

* `ProbabilityTheory.revPermMatrix`, `ProbabilityTheory.upperCholesky`,
  `ProbabilityTheory.isUpperTriangular_upperCholesky`,
  `ProbabilityTheory.upperCholesky_diag_pos`,
  `ProbabilityTheory.upperCholesky_mul_transpose`,
  `ProbabilityTheory.realGeneralizedPower_inv_revPerm_conj`:
  order-reversing permutation matrix, upper-triangular Cholesky factor, and reversal duality.
* `ProbabilityTheory.lintegral_posDef_rieszTypeI`,
  `ProbabilityTheory.integrableOn_posDef_rieszTypeI`,
  `ProbabilityTheory.integral_posDef_rieszTypeI`,
  `ProbabilityTheory.integral_posDef_rieszTypeI_of_antitone`,
  `ProbabilityTheory.lintegral_posDef_rieszTypeI_scale`,
  `ProbabilityTheory.lintegral_posDef_rieszTypeI_scale_eq`,
  `ProbabilityTheory.integrableOn_posDef_rieszTypeI_scale`,
  `ProbabilityTheory.integral_posDef_rieszTypeI_scale`,
  `ProbabilityTheory.integral_posDef_rieszTypeI_scale_eq`:
  unscaled and scaled Type I Riesz cone integrals.
* `ProbabilityTheory.lintegral_posDef_rieszTypeII`,
  `ProbabilityTheory.integrableOn_posDef_rieszTypeII`,
  `ProbabilityTheory.integral_posDef_rieszTypeII`,
  `ProbabilityTheory.integral_posDef_rieszTypeII_of_antitone`,
  `ProbabilityTheory.lintegral_posDef_rieszTypeII_scale`,
  `ProbabilityTheory.lintegral_posDef_rieszTypeII_scale_eq`,
  `ProbabilityTheory.integrableOn_posDef_rieszTypeII_scale`,
  `ProbabilityTheory.integral_posDef_rieszTypeII_scale`,
  `ProbabilityTheory.integral_posDef_rieszTypeII_scale_eq`:
  unscaled and scaled Type II Riesz cone integrals.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set TauCeti
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-! ### Private helpers shared between Type I and Type II cone integrals -/

section PrivateHelpers

variable {m : ℕ}

private theorem measurable_posDef_cone_integrand (a : ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    {g : Matrix (Fin m) (Fin m) ℝ → ℝ} (hg : Measurable g) :
    Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        g (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(B * (A : Matrix (Fin m) (Fin m) ℝ)).trace) := by
  have hcoe : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (A : Matrix (Fin m) (Fin m) ℝ) := measurable_subtype_coe
  have hdet : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (A : Matrix (Fin m) (Fin m) ℝ).det :=
    (Continuous.matrix_det continuous_id).measurable.comp hcoe
  have htr : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (B * (A : Matrix (Fin m) (Fin m) ℝ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (hcoe.eval_matrix (i := k) (j := i))
  exact ((hdet.pow_const _).mul (hg.comp hcoe)).mul (Real.measurable_exp.comp htr.neg)

private theorem integrableOn_posDef_of_lintegral_eq_ofReal
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ} (hf : Measurable f)
    (hnn : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef → 0 ≤ f A)
    {c : ℝ}
    (hint : ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef}, ENNReal.ofReal (f A) ∂symmetricLebesgue m =
      ENNReal.ofReal c) :
    IntegrableOn f {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef} (symmetricLebesgue m) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun (measurableSet_posDefMatrix m)
    fun A hA ↦ Real.eNorm_eq_ofReal (hnn A hA), hint]
  exact ENNReal.ofReal_lt_top

private theorem abs_det_pow_mul_det_rpow {C : Matrix.GeneralLinearGroup (Fin m) ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ}
    (hC : (C : Matrix (Fin m) (Fin m) ℝ) * (C : Matrix (Fin m) (Fin m) ℝ)ᵀ = S)
    (hS : S.PosDef) (a : ℝ) :
    |(C : Matrix (Fin m) (Fin m) ℝ).det| ^ (m + 1) * S.det ^ (a - ((m : ℝ) + 1) / 2) =
      S.det ^ a := by
  have habs : |(C : Matrix (Fin m) (Fin m) ℝ).det| = S.det ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_eq_rpow]
    congr 1; rw [← hC, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [habs, ← Real.rpow_natCast (S.det ^ ((1 : ℝ) / 2)) (m + 1), ← Real.rpow_mul hS.det_pos.le,
    ← Real.rpow_add hS.det_pos]
  push_cast; ring_nf

private theorem posDef_scale_integrand_congruence
    {C : Matrix.GeneralLinearGroup (Fin m) ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hC : (C : Matrix (Fin m) (Fin m) ℝ) * (C : Matrix (Fin m) (Fin m) ℝ)ᵀ = S)
    (hS : S.PosDef) (a : ℝ) {g : Matrix (Fin m) (Fin m) ℝ → ℝ} {cS : ℝ}
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef)
    (hg : g ((Matrix.GeneralLinearGroup.symmetricCongruence C A :
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : Matrix (Fin m) (Fin m) ℝ) =
      cS * g (A : Matrix (Fin m) (Fin m) ℝ)) :
    ((Matrix.GeneralLinearGroup.symmetricCongruence C A :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
        Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
      g ((Matrix.GeneralLinearGroup.symmetricCongruence C A :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : Matrix (Fin m) (Fin m) ℝ) *
      exp (-(S⁻¹ * ((Matrix.GeneralLinearGroup.symmetricCongruence C A :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
        Matrix (Fin m) (Fin m) ℝ)).trace) =
      (S.det ^ (a - ((m : ℝ) + 1) / 2) * cS) *
        ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          g (A : Matrix (Fin m) (Fin m) ℝ) * exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace)) := by
  have hdet : ((Matrix.GeneralLinearGroup.symmetricCongruence C A :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
        Matrix (Fin m) (Fin m) ℝ).det = S.det * (A : Matrix (Fin m) (Fin m) ℝ).det := by
    rw [Matrix.GeneralLinearGroup.det_symmetricCongruence_apply, ← hC, Matrix.det_mul,
      Matrix.det_transpose, sq]
  have htr : (S⁻¹ * ((Matrix.GeneralLinearGroup.symmetricCongruence C A :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
        Matrix (Fin m) (Fin m) ℝ)).trace = (A : Matrix (Fin m) (Fin m) ℝ).trace := by
    rw [← hC, Matrix.GeneralLinearGroup.trace_inv_mul_symmetricCongruence_apply]
  rw [hdet, htr, hg, Real.mul_rpow hS.det_pos.le hA.det_pos.le]; ring

private theorem lintegral_posDef_scale_of_congruence
    {C : Matrix.GeneralLinearGroup (Fin m) ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hC : (C : Matrix (Fin m) (Fin m) ℝ) * (C : Matrix (Fin m) (Fin m) ℝ)ᵀ = S)
    (hS : S.PosDef) (a : ℝ) {g : Matrix (Fin m) (Fin m) ℝ → ℝ} {cS : ℝ} (hcS : 0 ≤ cS)
    (hg : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef →
      g ((Matrix.GeneralLinearGroup.symmetricCongruence C A :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : Matrix (Fin m) (Fin m) ℝ) =
        cS * g (A : Matrix (Fin m) (Fin m) ℝ)) :
    ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        g (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace)) ∂symmetricLebesgue m =
      ENNReal.ofReal (S.det ^ a * cS) *
        ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
            (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
          ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
            g (A : Matrix (Fin m) (Fin m) ℝ) *
            exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace)) ∂symmetricLebesgue m := by
  have hJne : ENNReal.ofReal |(C : Matrix (Fin m) (Fin m) ℝ).det| ^ (m + 1) ≠ 0 :=
    pow_ne_zero _
      (ENNReal.ofReal_pos.2 (abs_pos.2 (Matrix.GeneralLinearGroup.det_ne_zero C))).ne'
  have hJmul : ENNReal.ofReal |(C : Matrix (Fin m) (Fin m) ℝ).det| ^ (m + 1) *
      ENNReal.ofReal (S.det ^ (a - ((m : ℝ) + 1) / 2) * cS) = ENNReal.ofReal (S.det ^ a * cS) := by
    rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) _),
      ← mul_assoc, abs_det_pow_mul_det_rpow hC hS a]
  have key := Matrix.GeneralLinearGroup.lintegral_posDef_symmetricCongruence C
    (fun A ↦ ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
      g (A : Matrix (Fin m) (Fin m) ℝ) * exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace)))
  rw [setLIntegral_congr_fun (measurableSet_posDefMatrix m) fun A hA ↦ by
      rw [posDef_scale_integrand_congruence hC hS a hA (hg A hA),
        ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hS.det_pos.le _) hcS)],
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at key
  symm; rw [← hJmul, mul_assoc, key, ← mul_assoc,
    ENNReal.mul_inv_cancel hJne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), one_mul]

private theorem integral_posDef_scale_of_congruence
    {C : Matrix.GeneralLinearGroup (Fin m) ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hC : (C : Matrix (Fin m) (Fin m) ℝ) * (C : Matrix (Fin m) (Fin m) ℝ)ᵀ = S)
    (hS : S.PosDef) (a : ℝ) {g : Matrix (Fin m) (Fin m) ℝ → ℝ} {cS : ℝ}
    (hg : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef →
      g ((Matrix.GeneralLinearGroup.symmetricCongruence C A :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : Matrix (Fin m) (Fin m) ℝ) =
        cS * g (A : Matrix (Fin m) (Fin m) ℝ)) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        g (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) ∂symmetricLebesgue m =
      (S.det ^ a * cS) *
        ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
            (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
          (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
            g (A : Matrix (Fin m) (Fin m) ℝ) *
            exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace) ∂symmetricLebesgue m := by
  have hJpos : (0 : ℝ) < |(C : Matrix (Fin m) (Fin m) ℝ).det| ^ (m + 1) :=
    pow_pos (abs_pos.2 (Matrix.GeneralLinearGroup.det_ne_zero C)) _
  have key := Matrix.GeneralLinearGroup.integral_posDef_symmetricCongruence C
    (fun A ↦ (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
      g (A : Matrix (Fin m) (Fin m) ℝ) * exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace))
  rw [setIntegral_congr_fun (measurableSet_posDefMatrix m) fun A hA ↦
      posDef_scale_integrand_congruence hC hS a hA (hg A hA),
    integral_const_mul, smul_eq_mul] at key
  symm
  rw [← show |(C : Matrix (Fin m) (Fin m) ℝ).det| ^ (m + 1) *
      (S.det ^ (a - ((m : ℝ) + 1) / 2) * cS) = S.det ^ a * cS by
      rw [← mul_assoc, abs_det_pow_mul_det_rpow hC hS a],
    mul_assoc, key, ← mul_assoc, mul_inv_cancel₀ hJpos.ne', one_mul]

end PrivateHelpers

/-! ### Section 1: Unscaled Type I Riesz cone integral in Cholesky coordinates -/

section UnscaledTypeI

variable {m : ℕ}

private def rieszCholeskyFactor (a : ℝ) (κ : Fin m → ℝ) (ij : lowerTriangle m) (t : ℝ) : ℝ :=
  if ij.1.1 = ij.1.2 then
    (Ioi (0 : ℝ)).indicator
      (fun s ↦ 2 * s ^ (2 * (a + κ ij.1.1) - ((ij.1.1 : ℕ) : ℝ) - 1) * exp (-s ^ 2)) t
  else exp (-t ^ 2)

private theorem integral_rieszCholeskyFactor {a : ℝ} {κ : Fin m → ℝ}
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) (ij : lowerTriangle m) :
    ∫ t, rieszCholeskyFactor a κ ij t =
      if ij.1.1 = ij.1.2 then Real.Gamma (a + κ ij.1.1 - ((ij.1.1 : ℕ) : ℝ) / 2) else √π := by
  simp only [rieszCholeskyFactor]
  split_ifs with hij
  · have hlt : -1 < 2 * (a + κ ij.1.1) - ((ij.1.1 : ℕ) : ℝ) - 1 := by linarith [h ij.1.1]
    rw [integral_indicator measurableSet_Ioi,
      setIntegral_congr_fun measurableSet_Ioi (g := fun s ↦
        2 * (s ^ (2 * (a + κ ij.1.1) - ((ij.1.1 : ℕ) : ℝ) - 1) * exp (-s ^ (2 : ℝ))))
        (fun s _ ↦ by simp only [Real.rpow_two]; ring),
      integral_const_mul, integral_rpow_mul_exp_neg_rpow (by norm_num) hlt]
    have hexp : (2 * (a + κ ij.1.1) - ((ij.1.1 : ℕ) : ℝ) - 1 + 1) / 2 =
        a + κ ij.1.1 - ((ij.1.1 : ℕ) : ℝ) / 2 := by ring
    rw [hexp]; ring
  · simpa using integral_gaussian 1

private theorem indicator_eq_prod_rieszCholeskyFactor (a : ℝ) (κ : Fin m → ℝ)
    (x : lowerTriangle m → ℝ) :
    (posDiagLowerRegion m).indicator
        (fun y : lowerTriangle m → ℝ ↦
          ((lowerTriangleMatrix m y * (lowerTriangleMatrix m y)ᵀ).det ^
                (a - ((m : ℝ) + 1) / 2) *
              Matrix.realGeneralizedPower κ
                (lowerTriangleMatrix m y * (lowerTriangleMatrix m y)ᵀ) *
              exp (-(lowerTriangleMatrix m y * (lowerTriangleMatrix m y)ᵀ).trace)) *
            (2 ^ m * ∏ i : Fin m, y ⟨(i, i), le_rfl⟩ ^ (m - (i : ℕ)))) x =
      ∏ ij : lowerTriangle m, rieszCholeskyFactor a κ ij (x ij) := by
  by_cases hx : x ∈ posDiagLowerRegion m
  · have hpos : ∀ i : Fin m, 0 < x ⟨(i, i), le_rfl⟩ := (mem_posDiagLowerRegion m).mp hx
    have hdiag : ∀ i : Fin m, 0 < lowerTriangleMatrix m x i i := fun i ↦ by simpa using hpos i
    have hfac : ∀ ij : lowerTriangle m, rieszCholeskyFactor a κ ij (x ij) =
        (if ij.1.1 = ij.1.2 then
            (2 * x ⟨(ij.1.1, ij.1.1), le_rfl⟩ ^ (2 * κ ij.1.1)) *
              x ⟨(ij.1.1, ij.1.1), le_rfl⟩ ^ (2 * a - ((ij.1.1 : ℕ) : ℝ) - 1)
          else 1) * exp (-x ij ^ 2) := by
      intro ij
      simp only [rieszCholeskyFactor]
      split_ifs with hij
      · have hij_eq : ij = ⟨(ij.1.1, ij.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl hij.symm)
        rw [Set.indicator_of_mem (by rw [hij_eq]; exact hpos ij.1.1), ← hij_eq]
        have hexp : 2 * (a + κ ij.1.1) - ((ij.1.1 : ℕ) : ℝ) - 1 =
            2 * κ ij.1.1 + (2 * a - ((ij.1.1 : ℕ) : ℝ) - 1) := by ring
        rw [hij_eq, hexp, Real.rpow_add (hpos ij.1.1)]; ring
      · ring
    have hcore := prod_lowerTriangle_diag_rpow_mul_exp_neg_sq x hpos
      (a - ((m : ℝ) + 1) / 2) 1 (fun i ↦ 2 * x ⟨(i, i), le_rfl⟩ ^ (2 * κ i)) 1
    simp_rw [show ∀ i : Fin m, 2 * (a - ((m : ℝ) + 1) / 2) + m - ((i : ℕ) : ℝ) =
      2 * a - ((i : ℕ) : ℝ) - 1 from fun _ ↦ by ring] at hcore
    simp only [neg_one_mul, one_pow, mul_one] at hcore
    have hgp : Matrix.realGeneralizedPower κ
        (lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ) =
        ∏ i : Fin m, x ⟨(i, i), le_rfl⟩ ^ (2 * κ i) := by
      rw [Matrix.realGeneralizedPower_mul_transpose_of_isLowerTriangular κ
        (isLowerTriangular_lowerTriangleMatrix x) hdiag]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    have hconst : (∏ i : Fin m, 2 * x ⟨(i, i), le_rfl⟩ ^ (2 * κ i)) =
        (2 : ℝ) ^ m * Matrix.realGeneralizedPower κ
          (lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hgp]
    rw [Set.indicator_of_mem hx, Finset.prod_congr rfl fun ij _ ↦ hfac ij, hcore, hconst]; ring
  · obtain ⟨i, hi⟩ := not_forall.1 ((mem_posDiagLowerRegion m).not.1 hx)
    rw [Set.indicator_of_notMem hx]
    refine (Finset.prod_eq_zero (Finset.mem_univ (⟨(i, i), le_rfl⟩ : lowerTriangle m)) ?_).symm
    have hmem : x (⟨(i, i), le_rfl⟩ : lowerTriangle m) ∉ Ioi (0 : ℝ) := by simpa using hi
    simp [rieszCholeskyFactor, Set.indicator_of_notMem hmem]

private theorem integral_lowerTriangle_rieszTypeI {a : ℝ} {κ : Fin m → ℝ}
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    ∫ x in posDiagLowerRegion m,
        ((lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).det ^ (a - ((m : ℝ) + 1) / 2) *
            Matrix.realGeneralizedPower κ
              (lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ) *
            exp (-(lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).trace)) *
          (2 ^ m * ∏ i : Fin m, x ⟨(i, i), le_rfl⟩ ^ (m - (i : ℕ))) =
      Real.genMultivariateGamma 1 a κ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (lowerTriangle 0) := ⟨fun ij ↦ ij.1.1.elim0⟩
    rw [show posDiagLowerRegion 0 = Set.univ from
        Set.eq_univ_of_forall fun x ↦ (mem_posDiagLowerRegion 0).2 fun i ↦ i.elim0,
      Measure.restrict_univ, Measure.volume_pi_eq_dirac, integral_dirac,
      Real.genMultivariateGamma_zero_dim]
    simp
  calc ∫ x in posDiagLowerRegion m,
          ((lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).det ^ (a - ((m : ℝ) + 1) / 2) *
              Matrix.realGeneralizedPower κ
                (lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ) *
              exp (-(lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).trace)) *
            (2 ^ m * ∏ i : Fin m, x ⟨(i, i), le_rfl⟩ ^ (m - (i : ℕ)))
      = ∫ x : lowerTriangle m → ℝ, ∏ ij : lowerTriangle m, rieszCholeskyFactor a κ ij (x ij) := by
        rw [← integral_indicator (measurableSet_posDiagLowerRegion m)]
        exact integral_congr_ae (.of_forall (indicator_eq_prod_rieszCholeskyFactor a κ))
    _ = ∏ ij : lowerTriangle m, ∫ t, rieszCholeskyFactor a κ ij t :=
        integral_fintype_prod_volume_eq_prod _
    _ = Real.genMultivariateGamma 1 a κ := by
        have hpi : ∀ k : ℕ, (∏ i : Fin k, √π ^ (i : ℕ)) =
            π ^ ((k : ℝ) * ((k : ℝ) - 1) * 1 / 4) := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Fin.prod_univ_castSucc, Fin.val_last]
            simp only [Fin.val_castSucc]
            rw [ih, Real.sqrt_eq_rpow, ← Real.rpow_natCast (π ^ ((1 : ℝ) / 2)) k,
              ← Real.rpow_mul pi_pos.le, ← Real.rpow_add pi_pos]
            congr 1; push_cast; ring
        rw [Finset.prod_congr rfl fun ij _ ↦ integral_rieszCholeskyFactor h ij,
          prod_lowerTriangle_ite
            (fun i ↦ Real.Gamma (a + κ i - ((i : ℕ) : ℝ) / 2)) (fun _ ↦ √π),
          Finset.prod_mul_distrib, hpi m, mul_comm, Real.genMultivariateGamma_def]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by simp only [mul_one]

private theorem rieszTypeI_cholesky_integrand_nonneg (x : lowerTriangle m → ℝ) (c : ℝ)
    (κ : Fin m → ℝ) :
    0 ≤ (lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).det ^ c *
        Matrix.realGeneralizedPower κ (lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ) *
        exp (-(lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).trace) := by
  refine mul_nonneg (mul_nonneg (Real.rpow_nonneg ?_ _) ?_) (Real.exp_nonneg _)
  · rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_self_nonneg _
  · rw [Matrix.realGeneralizedPower_eq_prod_weightDiff]
    refine Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg ?_ _
    rw [(isLowerTriangular_lowerTriangleMatrix x).leadingPrincipalMinor_mul_transpose]
    exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- **Unscaled Type I Riesz cone integral** in lower-integral (`ℝ≥0∞`) form: on the
positive-definite symmetric cone against `TauCeti.symmetricLebesgue m`,
$\det(A)^{a - (m+1)/2} q_\kappa(A) e^{-\mathrm{tr}(A)}$ integrates to
`Real.genMultivariateGamma 1 a κ` whenever $i / 2 < a + \kappa_i$ for all $i$. -/
theorem lintegral_posDef_rieszTypeI {a : ℝ} {κ : Fin m → ℝ}
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace)) ∂symmetricLebesgue m =
      ENNReal.ofReal (Real.genMultivariateGamma 1 a κ) := by
  have hint_tri : IntegrableOn (fun x : lowerTriangle m → ℝ ↦
      ((lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).det ^ (a - ((m : ℝ) + 1) / 2) *
          Matrix.realGeneralizedPower κ (lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ) *
          exp (-(lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).trace)) *
        (2 ^ m * ∏ i : Fin m, x ⟨(i, i), le_rfl⟩ ^ (m - (i : ℕ)))) (posDiagLowerRegion m) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_lowerTriangle_rieszTypeI h]
    exact Real.genMultivariateGamma_ne_zero fun i ↦ by linarith [h i]
  have hpt : ∀ x : lowerTriangle m → ℝ,
      choleskyJacobianDensity m x *
          ENNReal.ofReal ((lowerTriangleGram m x : Matrix (Fin m) (Fin m) ℝ).det ^
              (a - ((m : ℝ) + 1) / 2) *
            Matrix.realGeneralizedPower κ (lowerTriangleGram m x : Matrix (Fin m) (Fin m) ℝ) *
            exp (-(lowerTriangleGram m x : Matrix (Fin m) (Fin m) ℝ).trace)) =
        ENNReal.ofReal
          (((lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).det ^ (a - ((m : ℝ) + 1) / 2) *
              Matrix.realGeneralizedPower κ
                (lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ) *
              exp (-(lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).trace)) *
            (2 ^ m * ∏ i : Fin m, x ⟨(i, i), le_rfl⟩ ^ (m - (i : ℕ)))) := fun x ↦ by
    rw [coe_lowerTriangleGram, ENNReal.ofReal_mul (rieszTypeI_cholesky_integrand_nonneg x _ κ),
      choleskyJacobianDensity_def, mul_comm]
  have hnonneg : 0 ≤ᵐ[volume.restrict (posDiagLowerRegion m)]
      fun x : lowerTriangle m → ℝ ↦
        ((lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).det ^ (a - ((m : ℝ) + 1) / 2) *
            Matrix.realGeneralizedPower κ
              (lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ) *
            exp (-(lowerTriangleMatrix m x * (lowerTriangleMatrix m x)ᵀ).trace)) *
          (2 ^ m * ∏ i : Fin m, x ⟨(i, i), le_rfl⟩ ^ (m - (i : ℕ))) := by
    filter_upwards [ae_restrict_mem (measurableSet_posDiagLowerRegion m)] with x hx
    exact mul_nonneg (rieszTypeI_cholesky_integrand_nonneg x _ κ) (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg ((mem_posDiagLowerRegion m).mp hx i).le _))
  rw [setLIntegral_posDef_symmetricLebesgue m]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_tri hnonneg, integral_lowerTriangle_rieszTypeI h]

/-- Integrability of the unscaled Type I Riesz integrand on the positive-definite symmetric cone
when $i / 2 < a + \kappa_i$ for all $i$. -/
theorem integrableOn_posDef_rieszTypeI {a : ℝ} {κ : Fin m → ℝ}
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    IntegrableOn (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
          exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace))
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef} (symmetricLebesgue m) :=
  integrableOn_posDef_of_lintegral_eq_ofReal
    (by simpa only [Matrix.one_mul] using
      measurable_posDef_cone_integrand a 1 (Matrix.measurable_realGeneralizedPower κ))
    (fun _ hA ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hA.det_pos.le _) (hA.realGeneralizedPower_pos κ).le)
      (Real.exp_nonneg _))
    (lintegral_posDef_rieszTypeI h)

/-- **Unscaled Type I Riesz cone integral** in Bochner form: on the positive-definite symmetric
cone against `TauCeti.symmetricLebesgue m`,
$\det(A)^{a - (m+1)/2} q_\kappa(A) e^{-\mathrm{tr}(A)}$ integrates to
`Real.genMultivariateGamma 1 a κ` whenever $i / 2 < a + \kappa_i$ for all $i$. -/
theorem integral_posDef_rieszTypeI {a : ℝ} {κ : Fin m → ℝ}
    (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace) ∂symmetricLebesgue m =
      Real.genMultivariateGamma 1 a κ := by
  rw [integral_posDef_symmetricLebesgue m, ← integral_lowerTriangle_rieszTypeI h]
  refine setIntegral_congr_fun (measurableSet_posDiagLowerRegion m) fun x _ ↦ ?_
  simp only [coe_lowerTriangleGram, smul_eq_mul]; ring

/-- Antitone weight corollary for `integral_posDef_rieszTypeI` in dimension `n + 1`: when `κ` is
antitone, convergence holds under `(n : ℝ) / 2 - κ (Fin.last n) < a`. -/
theorem integral_posDef_rieszTypeI_of_antitone {n : ℕ} {a : ℝ} {κ : Fin (n + 1) → ℝ}
    (hκ : Antitone κ) (ha : (n : ℝ) / 2 - κ (Fin.last n) < a) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) |
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).PosDef},
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det ^ (a - (((n + 1 : ℕ) : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        exp (-(A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).trace)
        ∂symmetricLebesgue (n + 1) =
      Real.genMultivariateGamma 1 a κ :=
  integral_posDef_rieszTypeI fun i ↦ by
    have hκ_le : κ (Fin.last n) ≤ κ i := hκ (Fin.le_last i)
    have hval : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    linarith

end UnscaledTypeI

/-! ### Section 2: Scaled Type I Riesz cone integral -/

section ScaledTypeI

variable {m : ℕ}

private theorem lowerCholesky_exists_gl {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    ∃ C : Matrix.GeneralLinearGroup (Fin m) ℝ,
      (C : Matrix (Fin m) (Fin m) ℝ).IsLowerTriangular ∧
      (C : Matrix (Fin m) (Fin m) ℝ) * (C : Matrix (Fin m) (Fin m) ℝ)ᵀ = S := by
  let P : PosDefMatrix m := ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
  let L : Matrix (Fin m) (Fin m) ℝ := (cholesky P).1
  have hL_tri : L.IsLowerTriangular := (cholesky P).2.1
  have hL_det : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((cholesky P).2.2 i).ne'
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero L hL_det, hL_tri, cholesky_mul_transpose P⟩

/-- **Scaled Type I Riesz cone lower integral** (unconditional in `a` and `κ`): weighting the
exponential by `S⁻¹` for positive-definite `S` scales the unscaled Type I cone lower integral by
`ENNReal.ofReal (S.det ^ a * Matrix.realGeneralizedPower κ S)`. -/
theorem lintegral_posDef_rieszTypeI_scale {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (a : ℝ) (κ : Fin m → ℝ) :
    ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace)) ∂symmetricLebesgue m =
      ENNReal.ofReal (S.det ^ a * Matrix.realGeneralizedPower κ S) *
        ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
            (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
          ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
            Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
            exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace)) ∂symmetricLebesgue m := by
  obtain ⟨C, hC_tri, hC⟩ := lowerCholesky_exists_gl hS
  exact lintegral_posDef_scale_of_congruence hC hS a (hS.realGeneralizedPower_pos κ).le
    fun A hA ↦ by
      rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
        Matrix.realGeneralizedPower_conj_of_isLowerTriangular κ hC_tri hA, hC]

/-- Closed-form evaluation of the scaled Type I Riesz cone lower integral under
`∀ i, (i : ℕ) / 2 < a + κ i`. -/
theorem lintegral_posDef_rieszTypeI_scale_eq {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {a : ℝ} {κ : Fin m → ℝ} (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace)) ∂symmetricLebesgue m =
      ENNReal.ofReal
        (Real.genMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S) := by
  rw [lintegral_posDef_rieszTypeI_scale hS a κ, lintegral_posDef_rieszTypeI h,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hS.det_pos.le _)
      (hS.realGeneralizedPower_pos κ).le)]
  congr 1; ring

/-- Integrability of the scaled Type I Riesz integrand on the positive-definite cone when `S.PosDef`
and `∀ i, (i : ℕ) / 2 < a + κ i`. -/
theorem integrableOn_posDef_rieszTypeI_scale {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {a : ℝ} {κ : Fin m → ℝ} (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    IntegrableOn (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
          exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace))
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef} (symmetricLebesgue m) :=
  integrableOn_posDef_of_lintegral_eq_ofReal
    (measurable_posDef_cone_integrand a S⁻¹ (Matrix.measurable_realGeneralizedPower κ))
    (fun _ hA ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hA.det_pos.le _) (hA.realGeneralizedPower_pos κ).le)
      (Real.exp_nonneg _))
    (lintegral_posDef_rieszTypeI_scale_eq hS h)

/-- **Scaled Type I Riesz cone Bochner integral** (unconditional in `a` and `κ`): weighting the
exponential by `S⁻¹` for positive-definite `S` multiplies the Bochner cone integral by
`S.det ^ a * Matrix.realGeneralizedPower κ S`. -/
theorem integral_posDef_rieszTypeI_scale {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (a : ℝ) (κ : Fin m → ℝ) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) ∂symmetricLebesgue m =
      (S.det ^ a * Matrix.realGeneralizedPower κ S) *
        ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
            (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
          (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
            Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
            exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace) ∂symmetricLebesgue m := by
  obtain ⟨C, hC_tri, hC⟩ := lowerCholesky_exists_gl hS
  exact integral_posDef_scale_of_congruence hC hS a fun A hA ↦ by
    rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
      Matrix.realGeneralizedPower_conj_of_isLowerTriangular κ hC_tri hA, hC]

/-- Closed-form evaluation of the scaled Type I Riesz cone Bochner integral:
$\Gamma_m^1(a, \kappa) \det(S)^a q_\kappa(S)$ when $S$ is positive definite and
$i / 2 < a + \kappa_i$ for all $i$. -/
theorem integral_posDef_rieszTypeI_scale_eq {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {a : ℝ} {κ : Fin m → ℝ} (h : ∀ i : Fin m, ((i : ℕ) : ℝ) / 2 < a + κ i) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) ∂symmetricLebesgue m =
      Real.genMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S := by
  rw [integral_posDef_rieszTypeI_scale hS a κ, integral_posDef_rieszTypeI h]; ring

end ScaledTypeI

/-! ### Section 3: Order-reversing permutation matrix, upper Cholesky, and reversal duality -/

section UpperCholeskyAndReversal

/-- The order-reversing permutation matrix on `Fin m`, induced by `Fin.revPerm`. -/
def revPermMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Equiv.Perm.permMatrix ℝ Fin.revPerm

theorem revPermMatrix_def (m : ℕ) :
    revPermMatrix m = Equiv.Perm.permMatrix ℝ Fin.revPerm := rfl

@[simp, grind =]
theorem revPermMatrix_apply {m : ℕ} (i j : Fin m) :
    revPermMatrix m i j = if i.rev = j then 1 else 0 := by
  simp [revPermMatrix_def, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

@[simp]
theorem revPermMatrix_transpose (m : ℕ) : (revPermMatrix m)ᵀ = revPermMatrix m := by
  ext i j
  simp only [Matrix.transpose_apply, revPermMatrix_apply]
  exact if_congr (Fin.rev_eq_iff.trans eq_comm) rfl rfl

@[simp]
theorem revPermMatrix_mul_self (m : ℕ) : revPermMatrix m * revPermMatrix m = 1 := by
  rw [revPermMatrix_def, ← Matrix.permMatrix_mul]
  have hsq : (Fin.revPerm : Equiv.Perm (Fin m)) * Fin.revPerm = 1 := by ext i; simp
  rw [hsq, Matrix.permMatrix_one]

@[simp]
theorem abs_det_revPermMatrix (m : ℕ) : |(revPermMatrix m).det| = 1 := by
  rw [revPermMatrix_def, Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m))) with h | h <;>
    simp [h]

/-- The order-reversing permutation matrix has nonzero determinant. -/
theorem det_revPermMatrix_ne_zero (m : ℕ) : (revPermMatrix m).det ≠ 0 := by
  rw [← abs_ne_zero, abs_det_revPermMatrix]; exact one_ne_zero

/-- Conjugating a matrix by `revPermMatrix m` reverses both row and column indices. -/
theorem revPermMatrix_conj_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (revPermMatrix m * M * revPermMatrix m) i j = M i.rev j.rev := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single j.rev fun k hk ↦ by
      rw [revPermMatrix_apply, ite_eq_right (fun h ↦ hk (Fin.rev_eq_iff.mp h)), mul_zero],
    revPermMatrix_apply, ite_eq_left (Fin.rev_rev j), mul_one, Matrix.mul_apply,
    Fintype.sum_eq_single i.rev fun k hk ↦ by
      rw [revPermMatrix_apply, ite_eq_right hk.symm, zero_mul],
    revPermMatrix_apply, ite_eq_left rfl, one_mul]

/-- Conjugating a lower-triangular matrix by `revPermMatrix m` produces an upper-triangular
matrix. -/
theorem isUpperTriangular_revPermMatrix_conj {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : L.IsLowerTriangular) :
    (revPermMatrix m * L * revPermMatrix m).IsUpperTriangular := fun _ _ hij ↦ by
  rw [revPermMatrix_conj_apply]
  exact hL (OrderDual.toDual_lt_toDual.mpr (Fin.rev_lt_rev.mpr hij))

/-- Conjugating a positive-definite matrix by `revPermMatrix m` preserves positive
definiteness. -/
theorem posDef_revPermMatrix_conj {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    (revPermMatrix m * A * revPermMatrix m).PosDef := by
  have hunit : IsUnit (revPermMatrix m) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_revPermMatrix_ne_zero m))
  have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).2 hA
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Bundled positive-definite symmetric matrix `J * S * J` obtained by reversing indices. -/
def revPosDefMatrix {m : ℕ} (S : PosDefMatrix m) : PosDefMatrix m :=
  ⟨⟨revPermMatrix m * (S.1 : Matrix (Fin m) (Fin m) ℝ) * revPermMatrix m,
      Matrix.isHermitian_iff_isSelfAdjoint.1 (posDef_revPermMatrix_conj S.2).1⟩,
    posDef_revPermMatrix_conj S.2⟩

@[simp]
theorem coe_revPosDefMatrix {m : ℕ} (S : PosDefMatrix m) :
    ((revPosDefMatrix S).1 : Matrix (Fin m) (Fin m) ℝ) =
      revPermMatrix m * (S.1 : Matrix (Fin m) (Fin m) ℝ) * revPermMatrix m := rfl

/-- The upper-triangular positive-diagonal Cholesky factor of `S : PosDefMatrix m` satisfying
`U * Uᵀ = S`, constructed by conjugating the lower-triangular Cholesky factor of `J * S * J` by
`revPermMatrix m`. -/
def upperCholesky {m : ℕ} (S : PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ :=
  revPermMatrix m * (cholesky (revPosDefMatrix S)).1 * revPermMatrix m

theorem upperCholesky_def {m : ℕ} (S : PosDefMatrix m) :
    upperCholesky S = revPermMatrix m * (cholesky (revPosDefMatrix S)).1 * revPermMatrix m := rfl

@[simp, grind =]
theorem upperCholesky_apply {m : ℕ} (S : PosDefMatrix m) (i j : Fin m) :
    upperCholesky S i j = (cholesky (revPosDefMatrix S)).1 i.rev j.rev :=
  revPermMatrix_conj_apply _ i j

/-- `upperCholesky S` is upper-triangular. -/
theorem isUpperTriangular_upperCholesky {m : ℕ} (S : PosDefMatrix m) :
    (upperCholesky S).IsUpperTriangular :=
  isUpperTriangular_revPermMatrix_conj (cholesky (revPosDefMatrix S)).2.1

/-- Every diagonal entry of `upperCholesky S` is strictly positive. -/
theorem upperCholesky_diag_pos {m : ℕ} (S : PosDefMatrix m) (i : Fin m) :
    0 < upperCholesky S i i := by
  rw [upperCholesky_apply]; exact (cholesky (revPosDefMatrix S)).2.2 i.rev

/-- `upperCholesky S` reconstructs `S` via `U * Uᵀ = S`. -/
@[simp]
theorem upperCholesky_mul_transpose {m : ℕ} (S : PosDefMatrix m) :
    upperCholesky S * (upperCholesky S)ᵀ = (S.1 : Matrix (Fin m) (Fin m) ℝ) := by
  set L := (cholesky (revPosDefMatrix S)).1
  have hL : L * Lᵀ = revPermMatrix m * (S.1 : Matrix (Fin m) (Fin m) ℝ) * revPermMatrix m :=
    cholesky_mul_transpose (revPosDefMatrix S)
  rw [upperCholesky_def, Matrix.transpose_mul, Matrix.transpose_mul, revPermMatrix_transpose]
  calc revPermMatrix m * L * revPermMatrix m * (revPermMatrix m * (Lᵀ * revPermMatrix m))
      = revPermMatrix m * (L * (revPermMatrix m * revPermMatrix m) * Lᵀ) * revPermMatrix m := by
        simp only [Matrix.mul_assoc]
    _ = revPermMatrix m * (revPermMatrix m * (S.1 : Matrix (Fin m) (Fin m) ℝ) * revPermMatrix m) *
          revPermMatrix m := by rw [revPermMatrix_mul_self, Matrix.mul_one, hL]
    _ = (revPermMatrix m * revPermMatrix m) * (S.1 : Matrix (Fin m) (Fin m) ℝ) *
          (revPermMatrix m * revPermMatrix m) := by simp only [Matrix.mul_assoc]
    _ = (S.1 : Matrix (Fin m) (Fin m) ℝ) := by
        rw [revPermMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- The upper-triangular Cholesky factor `upperCholesky S` has nonzero determinant. -/
theorem det_upperCholesky_ne_zero {m : ℕ} (S : PosDefMatrix m) :
    (upperCholesky S).det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_upperCholesky S)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (upperCholesky_diag_pos S i).ne'

/-- **Exact reversal duality for generalized matrix powers**: for any positive-definite real matrix
`A`, evaluating `q_κ` at `(J * A * J)⁻¹` equals evaluating `q` with reversed-negated weights
`j ↦ -κ j.rev` at `A`. -/
theorem realGeneralizedPower_inv_revPerm_conj {m : ℕ} (κ : Fin m → ℝ)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    Matrix.realGeneralizedPower κ ((revPermMatrix m * A * revPermMatrix m)⁻¹) =
      Matrix.realGeneralizedPower (fun j ↦ -κ j.rev) A := by
  let P : PosDefMatrix m := ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.1 hA.1⟩, hA⟩
  set L : Matrix (Fin m) (Fin m) ℝ := (cholesky P).1
  have hL_mul : L * Lᵀ = A := cholesky_mul_transpose P
  set U : Matrix (Fin m) (Fin m) ℝ := revPermMatrix m * L * revPermMatrix m
  have hU_pos : ∀ i, 0 < U i i := fun i ↦ by
    change 0 < (revPermMatrix m * L * revPermMatrix m) i i
    rw [revPermMatrix_conj_apply]; exact (cholesky P).2.2 i.rev
  have hU_mul : U * Uᵀ = revPermMatrix m * A * revPermMatrix m := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, revPermMatrix_transpose]
    calc revPermMatrix m * L * revPermMatrix m * (revPermMatrix m * (Lᵀ * revPermMatrix m))
        = revPermMatrix m * (L * (revPermMatrix m * revPermMatrix m) * Lᵀ) * revPermMatrix m := by
          simp only [Matrix.mul_assoc]
      _ = revPermMatrix m * A * revPermMatrix m := by
          rw [revPermMatrix_mul_self, Matrix.mul_one, hL_mul]
  rw [← hU_mul, Matrix.realGeneralizedPower_inv_mul_transpose_of_isUpperTriangular κ
      (isUpperTriangular_revPermMatrix_conj (cholesky P).2.1) hU_pos,
    ← hL_mul, Matrix.realGeneralizedPower_mul_transpose_of_isLowerTriangular (fun j ↦ -κ j.rev)
      (cholesky P).2.1 (cholesky P).2.2]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
  change (revPermMatrix m * L * revPermMatrix m) i i ^ (-2 * κ i) =
    L i.rev i.rev ^ (2 * -κ i.rev.rev)
  rw [revPermMatrix_conj_apply, Fin.rev_rev]; congr 1; ring

end UpperCholeskyAndReversal

/-! ### Section 4: Unscaled and Scaled Type II Riesz cone integrals -/

section TypeII

variable {m : ℕ}

private theorem rieszTypeII_revPerm_integrand (a : ℝ) (κ : Fin m → ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    let J := Matrix.GeneralLinearGroup.mkOfDetNeZero (revPermMatrix m) (det_revPermMatrix_ne_zero m)
    ((Matrix.GeneralLinearGroup.symmetricCongruence J A :
            selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
          Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ
          ((Matrix.GeneralLinearGroup.symmetricCongruence J A :
              selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
            Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        exp (-((Matrix.GeneralLinearGroup.symmetricCongruence J A :
            selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
          Matrix (Fin m) (Fin m) ℝ).trace) =
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower (fun j ↦ -κ j.rev) (A : Matrix (Fin m) (Fin m) ℝ) *
        exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace) := by
  intro J
  have hcoe : ((Matrix.GeneralLinearGroup.symmetricCongruence J A :
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
      Matrix (Fin m) (Fin m) ℝ) =
      revPermMatrix m * (A : Matrix (Fin m) (Fin m) ℝ) * revPermMatrix m := by
    rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
    change revPermMatrix m * (A : Matrix (Fin m) (Fin m) ℝ) * (revPermMatrix m)ᵀ = _
    rw [revPermMatrix_transpose]
  have hdet : (revPermMatrix m * (A : Matrix (Fin m) (Fin m) ℝ) * revPermMatrix m).det =
      (A : Matrix (Fin m) (Fin m) ℝ).det := by
    have hsq : (revPermMatrix m).det ^ 2 = 1 := by
      rw [← sq_abs, abs_det_revPermMatrix, one_pow]
    calc (revPermMatrix m * (A : Matrix (Fin m) (Fin m) ℝ) * revPermMatrix m).det
        = (revPermMatrix m).det ^ 2 * (A : Matrix (Fin m) (Fin m) ℝ).det := by
          rw [Matrix.det_mul, Matrix.det_mul]; ring
      _ = (A : Matrix (Fin m) (Fin m) ℝ).det := by rw [hsq, one_mul]
  have htr : (revPermMatrix m * (A : Matrix (Fin m) (Fin m) ℝ) * revPermMatrix m).trace =
      (A : Matrix (Fin m) (Fin m) ℝ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, revPermMatrix_mul_self, Matrix.one_mul]
  rw [hcoe, hdet, htr, realGeneralizedPower_inv_revPerm_conj κ hA]

/-- **Unscaled Type II Riesz cone integral** in lower-integral (`ℝ≥0∞`) form: on the
positive-definite symmetric cone against `TauCeti.symmetricLebesgue m`,
$\det(A)^{a - (m+1)/2} q_\kappa(A^{-1}) e^{-\mathrm{tr}(A)}$ integrates to
`Real.negGenMultivariateGamma 1 a κ` whenever $(m - 1 - i) / 2 < a - \kappa_i$ for all $i$. -/
theorem lintegral_posDef_rieszTypeII {a : ℝ} {κ : Fin m → ℝ}
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) :
    ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace)) ∂symmetricLebesgue m =
      ENNReal.ofReal (Real.negGenMultivariateGamma 1 a κ) := by
  let J := Matrix.GeneralLinearGroup.mkOfDetNeZero (revPermMatrix m) (det_revPermMatrix_ne_zero m)
  have hJdet : |(J : Matrix (Fin m) (Fin m) ℝ).det| = 1 := abs_det_revPermMatrix m
  have key := Matrix.GeneralLinearGroup.lintegral_posDef_symmetricCongruence J
    (fun A ↦ ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
      Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
      exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace)))
  rw [hJdet, ENNReal.ofReal_one, one_pow, inv_one, one_mul,
    setLIntegral_congr_fun (measurableSet_posDefMatrix m) fun A hA ↦ by
      rw [rieszTypeII_revPerm_integrand a κ hA]] at key
  have hrev : ∀ j : Fin m, ((j : ℕ) : ℝ) / 2 < a + -κ j.rev := fun j ↦ by
    have hj := h j.rev; rw [Fin.rev_rev] at hj; linarith
  rw [← key, lintegral_posDef_rieszTypeI hrev,
    Real.negGenMultivariateGamma_eq_genMultivariateGamma_rev]

/-- Integrability of the unscaled Type II Riesz integrand on the positive-definite symmetric cone
when `(i.rev : ℕ) / 2 < a - κ i` for all `i`. -/
theorem integrableOn_posDef_rieszTypeII {a : ℝ} {κ : Fin m → ℝ}
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) :
    IntegrableOn (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
          exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace))
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef} (symmetricLebesgue m) :=
  integrableOn_posDef_of_lintegral_eq_ofReal
    (by
      simpa only [Matrix.one_mul, Function.comp_apply] using (measurable_posDef_cone_integrand a 1
        ((Matrix.measurable_realGeneralizedPower κ).comp TauCeti.measurable_matrix_inv)))
    (fun _ hA ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hA.det_pos.le _) (hA.inv.realGeneralizedPower_pos κ).le)
      (Real.exp_nonneg _))
    (lintegral_posDef_rieszTypeII h)

/-- **Unscaled Type II Riesz cone integral** in Bochner form: on the positive-definite symmetric
cone against `TauCeti.symmetricLebesgue m`,
$\det(A)^{a - (m+1)/2} q_\kappa(A^{-1}) e^{-\mathrm{tr}(A)}$ integrates to
`Real.negGenMultivariateGamma 1 a κ` whenever $(m - 1 - i) / 2 < a - \kappa_i$ for all $i$. -/
theorem integral_posDef_rieszTypeII {a : ℝ} {κ : Fin m → ℝ}
    (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace) ∂symmetricLebesgue m =
      Real.negGenMultivariateGamma 1 a κ := by
  let J := Matrix.GeneralLinearGroup.mkOfDetNeZero (revPermMatrix m) (det_revPermMatrix_ne_zero m)
  have hJdet : |(J : Matrix (Fin m) (Fin m) ℝ).det| = 1 := abs_det_revPermMatrix m
  have key := Matrix.GeneralLinearGroup.integral_posDef_symmetricCongruence J
    (fun A ↦ (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
      Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
      exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace))
  rw [hJdet, one_pow, inv_one, one_smul,
    setIntegral_congr_fun (measurableSet_posDefMatrix m) fun A hA ↦
      rieszTypeII_revPerm_integrand a κ hA] at key
  have hrev : ∀ j : Fin m, ((j : ℕ) : ℝ) / 2 < a + -κ j.rev := fun j ↦ by
    have hj := h j.rev; rw [Fin.rev_rev] at hj; linarith
  rw [← key, integral_posDef_rieszTypeI hrev,
    Real.negGenMultivariateGamma_eq_genMultivariateGamma_rev]

/-- Antitone weight corollary for `integral_posDef_rieszTypeII` in dimension `n + 1`: when `κ` is
antitone, convergence holds under `(n : ℝ) / 2 + κ 0 < a`. -/
theorem integral_posDef_rieszTypeII_of_antitone {n : ℕ} {a : ℝ} {κ : Fin (n + 1) → ℝ}
    (hκ : Antitone κ) (ha : (n : ℝ) / 2 + κ 0 < a) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) |
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).PosDef},
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det ^ (a - (((n + 1 : ℕ) : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)⁻¹ *
        exp (-(A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).trace)
        ∂symmetricLebesgue (n + 1) =
      Real.negGenMultivariateGamma 1 a κ :=
  integral_posDef_rieszTypeII fun i ↦ by
    have hκ_le : κ i ≤ κ 0 := hκ (Fin.zero_le i)
    have hval : ((i.rev : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.rev.isLt
    linarith

private theorem upperCholesky_exists_gl {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    ∃ C : Matrix.GeneralLinearGroup (Fin m) ℝ,
      (C : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular ∧
      (C : Matrix (Fin m) (Fin m) ℝ) * (C : Matrix (Fin m) (Fin m) ℝ)ᵀ = S := by
  let P : PosDefMatrix m := ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (upperCholesky P) (det_upperCholesky_ne_zero P),
    isUpperTriangular_upperCholesky P, upperCholesky_mul_transpose P⟩

/-- **Scaled Type II Riesz cone lower integral** (unconditional in `a` and `κ`): weighting the
exponential by `S⁻¹` for positive-definite `S` scales the unscaled Type II cone lower integral by
`ENNReal.ofReal (S.det ^ a * Matrix.realGeneralizedPower κ S⁻¹)`. -/
theorem lintegral_posDef_rieszTypeII_scale {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (a : ℝ) (κ : Fin m → ℝ) :
    ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace)) ∂symmetricLebesgue m =
      ENNReal.ofReal (S.det ^ a * Matrix.realGeneralizedPower κ S⁻¹) *
        ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
            (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
          ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
            Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
            exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace)) ∂symmetricLebesgue m := by
  obtain ⟨C, hC_tri, hC⟩ := upperCholesky_exists_gl hS
  have hCdet : IsUnit (C : Matrix (Fin m) (Fin m) ℝ).det :=
    isUnit_iff_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero C)
  exact lintegral_posDef_scale_of_congruence hC hS a (hS.inv.realGeneralizedPower_pos κ).le
    (g := fun A ↦ Matrix.realGeneralizedPower κ A⁻¹) fun A hA ↦ by
      rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
        Matrix.realGeneralizedPower_inv_conj_of_isUpperTriangular κ hC_tri hCdet hA, hC]

/-- Closed-form evaluation of the scaled Type II Riesz cone lower integral under
`∀ i, (i.rev : ℕ) / 2 < a - κ i`. -/
theorem lintegral_posDef_rieszTypeII_scale_eq {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {a : ℝ} {κ : Fin m → ℝ} (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) :
    ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      ENNReal.ofReal ((A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace)) ∂symmetricLebesgue m =
      ENNReal.ofReal
        (Real.negGenMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S⁻¹) := by
  rw [lintegral_posDef_rieszTypeII_scale hS a κ, lintegral_posDef_rieszTypeII h,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hS.det_pos.le _)
      (hS.inv.realGeneralizedPower_pos κ).le)]
  congr 1; ring

/-- Integrability of the scaled Type II Riesz integrand on the positive-definite cone when
`S.PosDef` and `∀ i, (i.rev : ℕ) / 2 < a - κ i`. -/
theorem integrableOn_posDef_rieszTypeII_scale {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {a : ℝ} {κ : Fin m → ℝ} (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) :
    IntegrableOn (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
          Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
          exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace))
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef} (symmetricLebesgue m) :=
  integrableOn_posDef_of_lintegral_eq_ofReal
    (measurable_posDef_cone_integrand a S⁻¹
      ((Matrix.measurable_realGeneralizedPower κ).comp TauCeti.measurable_matrix_inv))
    (fun _ hA ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hA.det_pos.le _) (hA.inv.realGeneralizedPower_pos κ).le)
      (Real.exp_nonneg _))
    (lintegral_posDef_rieszTypeII_scale_eq hS h)

/-- **Scaled Type II Riesz cone Bochner integral** (unconditional in `a` and `κ`): weighting the
exponential by `S⁻¹` for positive-definite `S` multiplies the Bochner cone integral by
`S.det ^ a * Matrix.realGeneralizedPower κ S⁻¹`. -/
theorem integral_posDef_rieszTypeII_scale {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (a : ℝ) (κ : Fin m → ℝ) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) ∂symmetricLebesgue m =
      (S.det ^ a * Matrix.realGeneralizedPower κ S⁻¹) *
        ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
            (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
          (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
            Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
            exp (-(A : Matrix (Fin m) (Fin m) ℝ).trace) ∂symmetricLebesgue m := by
  obtain ⟨C, hC_tri, hC⟩ := upperCholesky_exists_gl hS
  have hCdet : IsUnit (C : Matrix (Fin m) (Fin m) ℝ).det :=
    isUnit_iff_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero C)
  exact integral_posDef_scale_of_congruence hC hS a
    (g := fun A ↦ Matrix.realGeneralizedPower κ A⁻¹) fun A hA ↦ by
      rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
        Matrix.realGeneralizedPower_inv_conj_of_isUpperTriangular κ hC_tri hCdet hA, hC]

/-- Closed-form evaluation of the scaled Type II Riesz cone Bochner integral:
$\Gamma_m^1(a, -\kappa) \det(S)^a q_\kappa(S^{-1})$ when $S$ is positive definite and
$(m - 1 - i) / 2 < a - \kappa_i$ for all $i$. -/
theorem integral_posDef_rieszTypeII_scale_eq {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {a : ℝ} {κ : Fin m → ℝ} (h : ∀ i : Fin m, ((i.rev : ℕ) : ℝ) / 2 < a - κ i) :
    ∫ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef},
      (A : Matrix (Fin m) (Fin m) ℝ).det ^ (a - ((m : ℝ) + 1) / 2) *
        Matrix.realGeneralizedPower κ (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        exp (-(S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)).trace) ∂symmetricLebesgue m =
      Real.negGenMultivariateGamma 1 a κ * S.det ^ a * Matrix.realGeneralizedPower κ S⁻¹ := by
  rw [integral_posDef_rieszTypeII_scale hS a κ, integral_posDef_rieszTypeII h]; ring

end TypeII

end ProbabilityTheory
