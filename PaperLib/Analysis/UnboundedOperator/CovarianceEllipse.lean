/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.RobertsonSchrodinger
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Real.Sqrt

/-!
# Mixed-Axis Observables and $2 \times 2$ Covariance Ellipse Geometry for Unbounded Operators

Given partially defined $\mathbb{C}$-linear operators `A B : H →ₗ.[ℂ] H` on a complex inner product
space `H`, passing to the one-parameter family of mixed observables $M(\lambda) = A + \lambda B$
($\lambda \in \mathbb{R}$) eliminates the symmetrized covariance term at the optimal tilt
$\lambda^\star = -\mathrm{Cov}_\psi(A, B) / (\Delta_\psi B)^2$ and connects the unbounded
Robertson–Schrödinger inequality to the determinant, effective area/volume, and slack ratio of the
$2 \times 2$ operator covariance matrix $\Sigma_\psi(A, B)$.

## Main declarations

* `LinearPMap.mixedOperator`, `LinearPMap.isFormalAdjoint_mixedOperator`,
  `LinearPMap.mixedVariance_eq`: mixed observable $M(\lambda) = A + \lambda B$, preservation of
  formal self-adjointness, and quadratic variance expansion.
* `LinearPMap.optimalMixedCoeff`, `LinearPMap.optimalMixedVariance_eq`,
  `LinearPMap.isMinOn_mixedVariance`, `LinearPMap.optimalMixedStd_le_mixedStd`,
  `LinearPMap.csInf_range_mixedStd_eq`, `LinearPMap.optimalMixedVariance_eq_mul_one_sub_sq`,
  `LinearPMap.mixed_axis_uncertainty`: optimal mixing parameter $\lambda^\star$, global variance
  and dispersion minimization ($\inf_{\lambda \in \mathbb{R}} \Delta_\psi M(\lambda) =
  \Delta_\psi M(\lambda^\star)$), correlation factorization, and mixed-axis uncertainty bound
  $\Delta_\psi M(\lambda^\star)\,\Delta_\psi B \ge \kappa_\psi(A, B)$.
* `LinearPMap.opCovMatrix`, `LinearPMap.det_opCovMatrix_eq`, `LinearPMap.det_opCovMatrix_nonneg`,
  `LinearPMap.det_opCovMatrix_eq_optimalMixed`, `LinearPMap.uncertaintyVolume`,
  `LinearPMap.uncertaintyVolume_nonneg`, `LinearPMap.uncertaintyVolume_eq_mixed_mul`,
  `LinearPMap.uncertaintyVolume_eq_std_mul_sqrt`, `LinearPMap.uncertaintyVolume_ge`,
  `LinearPMap.uncertaintySlack`, `LinearPMap.uncertaintySlack_ge_one`: $2 \times 2$ covariance
  matrix $\Sigma_\psi(A, B)$, determinant identities, effective conjugate volume
  $V_\psi(A, B) \ge \kappa_\psi(A, B)$, and slack ratio $S_\psi(A, B) \ge 1$.
* `LinearPMap.exists_mixed_axis_and_slack_eq_one_fin_two`,
  `LinearPMap.exists_uncertaintySlack_gt_one_fin_three`: concrete saturated ($S_\psi = 1$) and
  strict-slack ($S_\psi > 1$) witnesses.
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace LinearPMap

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### 1. Mixed-Axis Dispersion Minimization and Uncertainty Bound -/

section MixedAxis

/-- The mixed observable $M(\lambda) = A + \lambda B$ for $\lambda \in \mathbb{R}$, with domain
$D(A) \cap D(B)$. -/
@[expose]
def mixedOperator (A B : H →ₗ.[ℂ] H) (lam : ℝ) : H →ₗ.[ℂ] H :=
  A + (lam : ℂ) • B

lemma mixedOperator_def (A B : H →ₗ.[ℂ] H) (lam : ℝ) :
    A.mixedOperator B lam = A + (lam : ℂ) • B :=
  rfl

@[simp, grind =]
lemma mixedOperator_domain (A B : H →ₗ.[ℂ] H) (lam : ℝ) :
    (A.mixedOperator B lam).domain = A.domain ⊓ B.domain :=
  rfl

@[simp, grind =]
lemma mixedOperator_apply (A B : H →ₗ.[ℂ] H) (lam : ℝ) (x : (A.mixedOperator B lam).domain) :
    A.mixedOperator B lam x = A ⟨x, x.2.1⟩ + (lam : ℂ) • B ⟨x, x.2.2⟩ :=
  rfl

/-- For any $\lambda \in \mathbb{R}$, if $A$ and $B$ are formally self-adjoint then so is
$M(\lambda) = A + \lambda B$. -/
theorem isFormalAdjoint_mixedOperator {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) (lam : ℝ) :
    (A.mixedOperator B lam).IsFormalAdjoint (A.mixedOperator B lam) := by
  intro x y
  simp only [mixedOperator_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  rw [hA ⟨x, x.2.1⟩ ⟨y, y.2.1⟩, hB ⟨x, x.2.2⟩ ⟨y, y.2.2⟩]

/-- Quadratic expansion of mixed-axis variance:
$(\Delta_\psi M(\lambda))^2 = (\Delta_\psi A)^2 + \lambda^2 (\Delta_\psi B)^2 +
2\lambda\,\mathrm{Cov}_\psi(A, B)$. -/
theorem mixedVariance_eq (A B : H →ₗ.[ℂ] H) (lam : ℝ) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    (A.mixedOperator B lam).opVariance ψ ⟨hψA, hψB⟩ =
      A.opVariance ψ hψA + lam ^ 2 * B.opVariance ψ hψB +
        2 * lam * A.opCovariance B ψ hψA hψB := by
  let hdom : ψ ∈ (A.mixedOperator B lam).domain := ⟨hψA, hψB⟩
  have hmc : (A.mixedOperator B lam).opCenteredApply ψ hdom =
      A.opCenteredApply ψ hψA + (lam : ℂ) • B.opCenteredApply ψ hψB :=
    opCenteredApply_add_real_smul A B lam ψ hψA hψB
  change (A.mixedOperator B lam).opVariance ψ hdom =
    A.opVariance ψ hψA + lam ^ 2 * B.opVariance ψ hψB +
      2 * lam * A.opCovariance B ψ hψA hψB
  rw [opVariance_def, hmc, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← opVariance_def, ← opVariance_def, ← opCovariance_def]
  ring

/-- The optimal mixing coefficient $\lambda^\star = -\frac{\mathrm{Cov}_\psi(A, B)}
{(\Delta_\psi B)^2}$ (equal to $0$ when $(\Delta_\psi B)^2 = 0$). -/
def optimalMixedCoeff (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    ℝ :=
  -A.opCovariance B ψ hψA hψB / B.opVariance ψ hψB

lemma optimalMixedCoeff_def (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    A.optimalMixedCoeff B ψ hψA hψB = -A.opCovariance B ψ hψA hψB / B.opVariance ψ hψB := by
  rfl

/-- Exact formula for the minimum mixed-axis variance when $(\Delta_\psi B)^2 \ne 0$:
$(\Delta_\psi M(\lambda^\star))^2 = (\Delta_\psi A)^2 - \frac{\mathrm{Cov}_\psi(A, B)^2}
{(\Delta_\psi B)^2}$. -/
theorem optimalMixedVariance_eq (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) (hB_ne : B.opVariance ψ hψB ≠ 0) :
    (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opVariance ψ ⟨hψA, hψB⟩ =
      A.opVariance ψ hψA - A.opCovariance B ψ hψA hψB ^ 2 / B.opVariance ψ hψB := by
  rw [mixedVariance_eq A B (A.optimalMixedCoeff B ψ hψA hψB) ψ hψA hψB, optimalMixedCoeff_def]
  field_simp [hB_ne]
  ring

/-- Global optimality of $\lambda^\star$ for mixed-axis variance:
$(\Delta_\psi M(\lambda^\star))^2 \le (\Delta_\psi M(\lambda))^2$ for all
$\lambda \in \mathbb{R}$. -/
theorem isMinOn_mixedVariance (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) (lam : ℝ) :
    (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opVariance ψ ⟨hψA, hψB⟩ ≤
      (A.mixedOperator B lam).opVariance ψ ⟨hψA, hψB⟩ := by
  rcases eq_or_ne (B.opVariance ψ hψB) 0 with h0 | hne
  · have hcov : A.opCovariance B ψ hψA hψB = 0 := by
      have hsq := opCovariance_sq_le_opVariance_mul A B ψ hψA hψB
      rw [h0, mul_zero] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    rw [mixedVariance_eq A B _ ψ hψA hψB, mixedVariance_eq A B _ ψ hψA hψB, h0, hcov]
    simp
  · rw [optimalMixedVariance_eq A B ψ hψA hψB hne, mixedVariance_eq A B lam ψ hψA hψB]
    have hpos : 0 < B.opVariance ψ hψB := lt_of_le_of_ne (opVariance_nonneg _ _ _) hne.symm
    have hsq_nonneg :
        0 ≤ B.opVariance ψ hψB * (lam + A.opCovariance B ψ hψA hψB / B.opVariance ψ hψB) ^ 2 :=
      mul_nonneg hpos.le (sq_nonneg _)
    have hid :
        A.opVariance ψ hψA + lam ^ 2 * B.opVariance ψ hψB + 2 * lam * A.opCovariance B ψ hψA hψB =
          (A.opVariance ψ hψA - A.opCovariance B ψ hψA hψB ^ 2 / B.opVariance ψ hψB) +
            B.opVariance ψ hψB *
              (lam + A.opCovariance B ψ hψA hψB / B.opVariance ψ hψB) ^ 2 := by
      field_simp [hne]
      ring
    linarith

/-- Global optimality of $\lambda^\star$ for mixed-axis dispersion:
$\Delta_\psi M(\lambda^\star) \le \Delta_\psi M(\lambda)$ for all $\lambda \in \mathbb{R}$. -/
theorem optimalMixedStd_le_mixedStd (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) (lam : ℝ) :
    (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opStd ψ ⟨hψA, hψB⟩ ≤
      (A.mixedOperator B lam).opStd ψ ⟨hψA, hψB⟩ := by
  let hdomOpt : ψ ∈ (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).domain := ⟨hψA, hψB⟩
  let hdomLam : ψ ∈ (A.mixedOperator B lam).domain := ⟨hψA, hψB⟩
  change (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opStd ψ hdomOpt ≤
    (A.mixedOperator B lam).opStd ψ hdomLam
  rw [← sqrt_opVariance, ← sqrt_opVariance]
  exact Real.sqrt_le_sqrt (isMinOn_mixedVariance A B ψ hψA hψB lam)

/-- Infimum characterization of the optimal mixed-axis dispersion: the range of
$\lambda \mapsto \Delta_\psi M(\lambda)$ is nonempty and bounded below, and its infimum equals
$\Delta_\psi M(\lambda^\star)$. -/
theorem csInf_range_mixedStd_eq (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    BddBelow (Set.range fun lam : ℝ ↦ (A.mixedOperator B lam).opStd ψ ⟨hψA, hψB⟩) ∧
      sInf (Set.range fun lam : ℝ ↦ (A.mixedOperator B lam).opStd ψ ⟨hψA, hψB⟩) =
        (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opStd ψ ⟨hψA, hψB⟩ := by
  have hbdd : BddBelow (Set.range fun lam : ℝ ↦ (A.mixedOperator B lam).opStd ψ ⟨hψA, hψB⟩) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨lam, rfl⟩
    exact opStd_nonneg _ _ _
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · exact csInf_le hbdd ⟨A.optimalMixedCoeff B ψ hψA hψB, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨lam, rfl⟩
    exact optimalMixedStd_le_mixedStd A B ψ hψA hψB lam

/-- Correlation factorization of the minimum mixed-axis variance: when $\Delta_\psi A \ne 0$ and
$\Delta_\psi B \ne 0$, $(\Delta_\psi M(\lambda^\star))^2 = (\Delta_\psi A)^2
(1 - \rho_\psi(A, B)^2)$. -/
theorem optimalMixedVariance_eq_mul_one_sub_sq (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hA_ne : A.opStd ψ hψA ≠ 0) (hB_ne : B.opStd ψ hψB ≠ 0) :
    (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opVariance ψ ⟨hψA, hψB⟩ =
      A.opVariance ψ hψA * (1 - A.opCorrelation B ψ hψA hψB ^ 2) := by
  have hBvar : B.opVariance ψ hψB ≠ 0 := by
    rw [← opStd_sq]
    exact pow_ne_zero 2 hB_ne
  rw [optimalMixedVariance_eq A B ψ hψA hψB hBvar, opCorrelation_def, ← opStd_sq A, ← opStd_sq B]
  field_simp [hA_ne, hB_ne]

/-- Mixed-axis uncertainty inequality:
$\Delta_\psi M(\lambda^\star) \, \Delta_\psi B \ge \kappa_\psi(A, B) =
\frac{1}{2} \|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|$. -/
theorem mixed_axis_uncertainty {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    A.commutatorScale B ψ hAB hBA ≤
      (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opStd ψ ⟨hψA, hψB⟩ *
        B.opStd ψ hψB := by
  let hψM : ψ ∈ (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).domain := ⟨hψA, hψB⟩
  have hprod : A.commutatorScale B ψ hAB hBA ^ 2 ≤
      ((A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opStd ψ hψM *
        B.opStd ψ hψB) ^ 2 := by
    rw [commutatorScale_def, mul_pow, mul_pow,
      opStd_sq (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)) ψ hψM, opStd_sq B ψ hψB]
    rcases eq_or_ne (B.opVariance ψ hψB) 0 with h0 | hne
    · have hcomm0 := heisenberg_variance_uncertainty hA hB hnorm hAB hBA
      rw [h0, mul_zero] at hcomm0
      have hcomm_eq : ‖⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ‖ ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      rw [hcomm_eq, h0]
      norm_num
    · have hopt :
          (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opVariance ψ hψM =
            A.opVariance ψ hψA - A.opCovariance B ψ hψA hψB ^ 2 / B.opVariance ψ hψB :=
        optimalMixedVariance_eq A B ψ hψA hψB hne
      rw [hopt, sub_mul, div_mul_cancel₀ _ hne]
      have hrs := robertson_schrodinger_uncertainty hA hB hnorm hAB hBA
      nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (opStd_nonneg _ _ _) (opStd_nonneg _ _ _))
    hprod

end MixedAxis

/-! ### 2. $2 \times 2$ Operator Covariance Matrix, Volume, and Slack -/

section CovarianceEllipse

/-- The $2 \times 2$ operator covariance matrix
$\Sigma_\psi(A, B) = \begin{pmatrix} (\Delta_\psi A)^2 & \mathrm{Cov}_\psi(A, B) \\
\mathrm{Cov}_\psi(A, B) & (\Delta_\psi B)^2 \end{pmatrix}$. -/
def opCovMatrix (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => A.opVariance ψ hψA
    | 0, 1 => A.opCovariance B ψ hψA hψB
    | 1, 0 => A.opCovariance B ψ hψA hψB
    | 1, 1 => B.opVariance ψ hψB

lemma opCovMatrix_def (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    A.opCovMatrix B ψ hψA hψB =
      Matrix.of fun
        | 0, 0 => A.opVariance ψ hψA
        | 0, 1 => A.opCovariance B ψ hψA hψB
        | 1, 0 => A.opCovariance B ψ hψA hψB
        | 1, 1 => B.opVariance ψ hψB := by
  rfl

/-- Determinant of the $2 \times 2$ covariance matrix:
$\det \Sigma_\psi(A, B) = (\Delta_\psi A)^2 (\Delta_\psi B)^2 - \mathrm{Cov}_\psi(A, B)^2$. -/
theorem det_opCovMatrix_eq (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    (A.opCovMatrix B ψ hψA hψB).det =
      A.opVariance ψ hψA * B.opVariance ψ hψB - A.opCovariance B ψ hψA hψB ^ 2 := by
  rw [opCovMatrix_def, Matrix.det_fin_two]
  simp [sq]

/-- Nonnegativity of $\det \Sigma_\psi(A, B) \ge 0$. -/
theorem det_opCovMatrix_nonneg (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    0 ≤ (A.opCovMatrix B ψ hψA hψB).det := by
  rw [det_opCovMatrix_eq]
  exact sub_nonneg.mpr (opCovariance_sq_le_opVariance_mul A B ψ hψA hψB)

/-- Mixed-axis factorization of $\det \Sigma_\psi(A, B)$:
$\det \Sigma_\psi(A, B) = \bigl(\Delta_\psi M(\lambda^\star) \, \Delta_\psi B\bigr)^2$. -/
theorem det_opCovMatrix_eq_optimalMixed (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    (A.opCovMatrix B ψ hψA hψB).det =
      ((A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opStd ψ ⟨hψA, hψB⟩ *
        B.opStd ψ hψB) ^ 2 := by
  let hψM : ψ ∈ (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).domain := ⟨hψA, hψB⟩
  rw [det_opCovMatrix_eq, mul_pow,
    opStd_sq (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)) ψ hψM, opStd_sq B ψ hψB]
  rcases eq_or_ne (B.opVariance ψ hψB) 0 with h0 | hne
  · have hcov : A.opCovariance B ψ hψA hψB = 0 := by
      have hsq := opCovariance_sq_le_opVariance_mul A B ψ hψA hψB
      rw [h0, mul_zero] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    rw [h0, hcov]
    simp
  · have hopt :
        (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opVariance ψ hψM =
          A.opVariance ψ hψA - A.opCovariance B ψ hψA hψB ^ 2 / B.opVariance ψ hψB :=
      optimalMixedVariance_eq A B ψ hψA hψB hne
    rw [hopt, sub_mul, div_mul_cancel₀ _ hne]

/-- The effective feasible conjugate volume $V_\psi(A, B) = \sqrt{\det \Sigma_\psi(A, B)}$. -/
def uncertaintyVolume (A B : H →ₗ.[ℂ] H) (ψ : H) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) : ℝ :=
  Real.sqrt (A.opCovMatrix B ψ hψA hψB).det

lemma uncertaintyVolume_def (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    A.uncertaintyVolume B ψ hψA hψB = Real.sqrt (A.opCovMatrix B ψ hψA hψB).det := by
  rfl

/-- Nonnegativity of the effective conjugate volume $V_\psi(A, B) \ge 0$. -/
theorem uncertaintyVolume_nonneg (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    0 ≤ A.uncertaintyVolume B ψ hψA hψB :=
  Real.sqrt_nonneg _

/-- Mixed-axis factorization of the effective conjugate volume:
$V_\psi(A, B) = \Delta_\psi M(\lambda^\star) \, \Delta_\psi B$. -/
theorem uncertaintyVolume_eq_mixed_mul (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    A.uncertaintyVolume B ψ hψA hψB =
      (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opStd ψ ⟨hψA, hψB⟩ *
        B.opStd ψ hψB := by
  rw [uncertaintyVolume_def, det_opCovMatrix_eq_optimalMixed]
  exact Real.sqrt_sq (mul_nonneg (opStd_nonneg _ _ _) (opStd_nonneg _ _ _))

/-- Correlation factorization of the effective conjugate volume when $\Delta_\psi A > 0$ and
$\Delta_\psi B > 0$:
$V_\psi(A, B) = \Delta_\psi A \, \Delta_\psi B \, \sqrt{1 - \rho_\psi(A, B)^2}$. -/
theorem uncertaintyVolume_eq_std_mul_sqrt (A B : H →ₗ.[ℂ] H) (ψ : H)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hA_pos : 0 < A.opStd ψ hψA) (hB_pos : 0 < B.opStd ψ hψB) :
    A.uncertaintyVolume B ψ hψA hψB =
      A.opStd ψ hψA * B.opStd ψ hψB * Real.sqrt (1 - A.opCorrelation B ψ hψA hψB ^ 2) := by
  have hden : A.opStd ψ hψA * B.opStd ψ hψB ≠ 0 := mul_ne_zero hA_pos.ne' hB_pos.ne'
  have hcov : A.opCovariance B ψ hψA hψB =
      A.opCorrelation B ψ hψA hψB * (A.opStd ψ hψA * B.opStd ψ hψB) := by
    rw [opCorrelation_def, div_mul_cancel₀ _ hden]
  rw [uncertaintyVolume_def, det_opCovMatrix_eq, hcov, ← opStd_sq A, ← opStd_sq B]
  have hfac : A.opStd ψ hψA ^ 2 * B.opStd ψ hψB ^ 2 -
      (A.opCorrelation B ψ hψA hψB * (A.opStd ψ hψA * B.opStd ψ hψB)) ^ 2 =
      (A.opStd ψ hψA * B.opStd ψ hψB) ^ 2 * (1 - A.opCorrelation B ψ hψA hψB ^ 2) := by
    ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hA_pos.le hB_pos.le)]

/-- Volume lower bound $V_\psi(A, B) \ge \kappa_\psi(A, B)$. -/
theorem uncertaintyVolume_ge {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    A.commutatorScale B ψ hAB hBA ≤ A.uncertaintyVolume B ψ hψA hψB := by
  rw [uncertaintyVolume_eq_mixed_mul]
  exact mixed_axis_uncertainty hA hB hnorm hAB hBA

/-- The uncertainty slack ratio $S_\psi(A, B) = V_\psi(A, B) / \kappa_\psi(A, B)$
(equal to $0$ when $\kappa_\psi(A, B) = 0$). -/
def uncertaintySlack (A B : H →ₗ.[ℂ] H) (ψ : H) {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) : ℝ :=
  A.uncertaintyVolume B ψ hψA hψB / A.commutatorScale B ψ hAB hBA

lemma uncertaintySlack_def (A B : H →ₗ.[ℂ] H) (ψ : H) {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    A.uncertaintySlack B ψ hAB hBA =
      A.uncertaintyVolume B ψ hψA hψB / A.commutatorScale B ψ hAB hBA := by
  rfl

/-- Whenever $\kappa_\psi(A, B) > 0$, the uncertainty slack ratio satisfies $S_\psi(A, B) \ge 1$. -/
theorem uncertaintySlack_ge_one {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {ψ : H} (hnorm : ‖ψ‖ = 1)
    {hψA : ψ ∈ A.domain} {hψB : ψ ∈ B.domain}
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain)
    (hκ : 0 < A.commutatorScale B ψ hAB hBA) :
    1 ≤ A.uncertaintySlack B ψ hAB hBA := by
  rw [uncertaintySlack_def]
  exact (one_le_div hκ).mpr (uncertaintyVolume_ge hA hB hnorm hAB hBA)

end CovarianceEllipse

/-! ### 3. Concrete Saturated and High-Slack Witnesses -/

section Witnesses

private def finMatrixOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ.[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanLin M).toPMap ⊤

private lemma finMatrixOp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (hx : x ∈ (finMatrixOp M).domain) (i : Fin n) :
    ((finMatrixOp M) ⟨x, hx⟩) i = ∑ j : Fin n, M i j * x j := by
  simp [finMatrixOp, Matrix.mulVec, dotProduct]

private lemma isFormalAdjoint_finMatrixOp {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    (finMatrixOp M).IsFormalAdjoint (finMatrixOp M) := by
  intro x y
  have hx := finMatrixOp_apply M x.1 x.2
  have hy := finMatrixOp_apply M y.1 y.2
  simp only [PiLp.inner_apply, hx, hy, RCLike.inner_apply, starRingEnd_apply]
  calc
    ∑ i : Fin n, y.1 i * star (∑ k : Fin n, M i k * x.1 k)
        = ∑ i : Fin n, ∑ k : Fin n, y.1 i * (M k i * star (x.1 k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [star_mul, hM.apply k i]
          ring
    _ = ∑ k : Fin n, ∑ i : Fin n, y.1 i * (M k i * star (x.1 k)) := Finset.sum_comm
    _ = ∑ k : Fin n, (∑ i : Fin n, M k i * y.1 i) * star (x.1 k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Concrete saturated witness on `EuclideanSpace ℂ (Fin 2)` with nonzero covariance, strict
mixed-axis variance reduction $(\Delta_\psi M(\lambda^\star))^2 < (\Delta_\psi A)^2$, exact
mixed-axis saturation $\Delta_\psi M(\lambda^\star)\,\Delta_\psi B = \kappa_\psi(A, B)$, and unit
slack ratio $S_\psi(A, B) = 1$. -/
theorem exists_mixed_axis_and_slack_eq_one_fin_two :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ : EuclideanSpace ℂ (Fin 2)) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
      (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain),
      A.IsFormalAdjoint A ∧ B.IsFormalAdjoint B ∧ ‖ψ‖ = 1 ∧
        A.opCovariance B ψ hψA hψB ≠ 0 ∧
        (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opVariance ψ ⟨hψA, hψB⟩ <
          A.opVariance ψ hψA ∧
        (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opStd ψ ⟨hψA, hψB⟩ *
          B.opStd ψ hψB = A.commutatorScale B ψ hAB hBA ∧
        A.uncertaintySlack B ψ hAB hBA = 1 := by
  let MA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  let MB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
    | 0, 0 => 0 | 0, 1 => 1 - Complex.I | 1, 0 => 1 + Complex.I | 1, 1 => 0
  have hMA : MA.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MA]
  have hMB : MB.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MB, ← sub_eq_add_neg]
  let A := finMatrixOp MA
  let B := finMatrixOp MB
  let ψ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have hψA : ψ ∈ A.domain := Submodule.mem_top
  have hψB : ψ ∈ B.domain := Submodule.mem_top
  have hAB : B ⟨ψ, hψB⟩ ∈ A.domain := Submodule.mem_top
  have hBA : A ⟨ψ, hψA⟩ ∈ B.domain := Submodule.mem_top
  have hnorm : ‖ψ‖ = 1 := by simp [ψ]
  have hA_val : A ⟨ψ, hψA⟩ = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    ext i; rw [finMatrixOp_apply]; fin_cases i <;> simp [ψ, MA]
  have hB_val : B ⟨ψ, hψB⟩ = EuclideanSpace.single (1 : Fin 2) (1 + Complex.I) := by
    ext i; rw [finMatrixOp_apply]; fin_cases i <;> simp [ψ, MB]
  have hAB_val : A ⟨B ⟨ψ, hψB⟩, hAB⟩ = EuclideanSpace.single (0 : Fin 2) (1 + Complex.I) := by
    ext i; rw [finMatrixOp_apply, hB_val]; fin_cases i <;> simp [MA]
  have hBA_val : B ⟨A ⟨ψ, hψA⟩, hBA⟩ = EuclideanSpace.single (0 : Fin 2) (1 - Complex.I) := by
    ext i; rw [finMatrixOp_apply, hA_val]; fin_cases i <;> simp [MB]
  have hExpA : A.opExpectation ψ hψA = 0 := by
    rw [opExpectation_def, hA_val]; simp [PiLp.inner_apply, ψ]
  have hExpB : B.opExpectation ψ hψB = 0 := by
    rw [opExpectation_def, hB_val]; simp [PiLp.inner_apply, ψ]
  have hVarA : A.opVariance ψ hψA = 1 := by
    rw [opVariance_def, opCenteredApply_def, hExpA, Complex.ofReal_zero, zero_smul, sub_zero,
      hA_val]; simp
  have hVarB : B.opVariance ψ hψB = 2 := by
    rw [opVariance_def, opCenteredApply_def, hExpB, Complex.ofReal_zero, zero_smul, sub_zero,
      hB_val]; simp [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hCov : A.opCovariance B ψ hψA hψB = 1 := by
    rw [opCovariance_def, opCenteredApply_def, opCenteredApply_def, hExpA, hExpB,
      Complex.ofReal_zero, zero_smul, sub_zero, sub_zero, hA_val, hB_val]
    simp [PiLp.inner_apply]
  have hComm : ⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ = 2 * Complex.I := by
    rw [commutatorApply_def, hAB_val, hBA_val, inner_sub_right]; simp [PiLp.inner_apply, ψ]; ring
  have hScale : A.commutatorScale B ψ hAB hBA = 1 := by
    rw [commutatorScale_def, hComm, norm_mul, Complex.norm_ofNat, Complex.norm_I]; norm_num
  let hψM : ψ ∈ (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).domain := ⟨hψA, hψB⟩
  have hmix_var :
      (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opVariance ψ hψM = 1 / 2 := by
    rw [optimalMixedVariance_eq A B ψ hψA hψB (by rw [hVarB]; norm_num), hVarA, hVarB, hCov]
    norm_num
  have hmix_prod :
      (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)).opStd ψ hψM *
        B.opStd ψ hψB = 1 := by
    rw [← sqrt_opVariance (A.mixedOperator B (A.optimalMixedCoeff B ψ hψA hψB)) ψ hψM,
      ← sqrt_opVariance B ψ hψB, hmix_var, hVarB, ← Real.sqrt_mul (by norm_num)]
    norm_num
  refine ⟨A, B, ψ, hψA, hψB, hAB, hBA, isFormalAdjoint_finMatrixOp hMA,
    isFormalAdjoint_finMatrixOp hMB, hnorm, ?_, ?_, ?_, ?_⟩
  · rw [hCov]; norm_num
  · rw [hmix_var, hVarA]; norm_num
  · rw [hmix_prod, hScale]
  · rw [uncertaintySlack_def, uncertaintyVolume_eq_mixed_mul, hmix_prod, hScale, div_one]

/-- Concrete high-slack witness on `EuclideanSpace ℂ (Fin 3)` where $\kappa_\psi(A, B) = 1$ while
$V_\psi(A, B) = \sqrt{2} > 1$, so the slack ratio strictly exceeds $1$ ($S_\psi(A, B) = \sqrt{2}
> 1$). -/
theorem exists_uncertaintySlack_gt_one_fin_three :
    ∃ (A B : EuclideanSpace ℂ (Fin 3) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 3))
      (ψ : EuclideanSpace ℂ (Fin 3)) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
      (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain),
      A.IsFormalAdjoint A ∧ B.IsFormalAdjoint B ∧ ‖ψ‖ = 1 ∧
        0 < A.commutatorScale B ψ hAB hBA ∧
        1 < A.uncertaintySlack B ψ hAB hBA := by
  let MA : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun
    | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 | 2, 0 => 1
    | _, _ => 0
  let MB : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | _, _ => 0
  have hMA : MA.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MA]
  have hMB : MB.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [MB]
  let A := finMatrixOp MA
  let B := finMatrixOp MB
  let ψ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  have hψA : ψ ∈ A.domain := Submodule.mem_top
  have hψB : ψ ∈ B.domain := Submodule.mem_top
  have hAB : B ⟨ψ, hψB⟩ ∈ A.domain := Submodule.mem_top
  have hBA : A ⟨ψ, hψA⟩ ∈ B.domain := Submodule.mem_top
  have hnorm : ‖ψ‖ = 1 := by simp [ψ]
  have hA_val :
      A ⟨ψ, hψA⟩ =
        EuclideanSpace.single (1 : Fin 3) (1 : ℂ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℂ) := by
    ext i; rw [finMatrixOp_apply]; fin_cases i <;> simp [ψ, MA]
  have hB_val : B ⟨ψ, hψB⟩ = EuclideanSpace.single (1 : Fin 3) Complex.I := by
    ext i; rw [finMatrixOp_apply]; fin_cases i <;> simp [ψ, MB]
  have hAB_val : A ⟨B ⟨ψ, hψB⟩, hAB⟩ = EuclideanSpace.single (0 : Fin 3) Complex.I := by
    ext i; rw [finMatrixOp_apply, hB_val]; fin_cases i <;> simp [MA]
  have hBA_val : B ⟨A ⟨ψ, hψA⟩, hBA⟩ = EuclideanSpace.single (0 : Fin 3) (-Complex.I) := by
    ext i; rw [finMatrixOp_apply, hA_val]; fin_cases i <;> simp [Fin.sum_univ_three, MB]
  have hExpA : A.opExpectation ψ hψA = 0 := by
    rw [opExpectation_def, hA_val]; simp [PiLp.inner_apply, ψ]
  have hExpB : B.opExpectation ψ hψB = 0 := by
    rw [opExpectation_def, hB_val]; simp [PiLp.inner_apply, ψ]
  have hVarA : A.opVariance ψ hψA = 2 := by
    rw [opVariance_def, opCenteredApply_def, hExpA, Complex.ofReal_zero, zero_smul, sub_zero,
      hA_val, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have hVarB : B.opVariance ψ hψB = 1 := by
    rw [opVariance_def, opCenteredApply_def, hExpB, Complex.ofReal_zero, zero_smul, sub_zero,
      hB_val, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have hCov : A.opCovariance B ψ hψA hψB = 0 := by
    rw [opCovariance_def, opCenteredApply_def, opCenteredApply_def, hExpA, hExpB,
      Complex.ofReal_zero, zero_smul, sub_zero, sub_zero, hA_val, hB_val]
    simp [PiLp.inner_apply]
  have hComm : ⟪ψ, A.commutatorApply B ψ hAB hBA⟫_ℂ = 2 * Complex.I := by
    rw [commutatorApply_def, hAB_val, hBA_val, inner_sub_right]
    simp [PiLp.inner_apply, ψ]
    ring
  have hScale : A.commutatorScale B ψ hAB hBA = 1 := by
    rw [commutatorScale_def, hComm, norm_mul, Complex.norm_ofNat, Complex.norm_I]; norm_num
  have hVol : A.uncertaintyVolume B ψ hψA hψB = Real.sqrt 2 := by
    rw [uncertaintyVolume_def, det_opCovMatrix_eq, hVarA, hVarB, hCov]; norm_num
  refine ⟨A, B, ψ, hψA, hψB, hAB, hBA, isFormalAdjoint_finMatrixOp hMA,
    isFormalAdjoint_finMatrixOp hMB, hnorm, ?_, ?_⟩
  · rw [hScale]; norm_num
  · rw [uncertaintySlack_def, hVol, hScale, div_one]
    exact Real.one_lt_sqrt_two

end Witnesses

end LinearPMap

end
