/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Discrete Spectral Radius, Pseudospectral Radius, and Non-Normal Transient Powers

For square matrices $A \in M_{I \times I}(\mathbb{K})$ (`[RCLike 𝕜]`) equipped with the Euclidean
$\ell^2$ operator norm $\|\cdot\|_{2 \to 2}$, this module develops:

- The discrete-time **spectral radius** `Matrix.discreteSpectralRadius`
  ($\rho(A) = \sup_{\lambda \in \sigma(A^{\mathbb{C}})} |\lambda|$), its identification with
  Mathlib's `spectralRadius ℂ A`, similarity and unitary invariance, upper bound
  $\rho(A) \le \|A\|_{2 \to 2}$, and equality $\rho(A) = \|A\|_{2 \to 2}$ for normal complex
  matrices.
- The **$\varepsilon$-pseudospectral radius** `Matrix.pseudospectralRadius`
  ($\rho_\varepsilon(A) = \sup_{z \in \Lambda_\varepsilon(A)} |z|$), monotonicity in $\varepsilon$,
  unitary invariance, and the strict separation $\rho(A) + \varepsilon \le \rho_\varepsilon(A)$
  for nonempty index sets and $\varepsilon > 0$.
- The exact **normal-matrix pseudospectrum characterization**
  `Matrix.pseudospectrum_eq_iUnion_ball_of_isStarNormal`
  ($\Lambda_\varepsilon(A) = \bigcup_{\mu \in \sigma(A)} B(\mu, \varepsilon)$), the equality
  $\rho_\varepsilon(A) = \rho(A) + \varepsilon$ for normal matrices, and the converse Schur
  triangularization rigidity theorem `Matrix.isStarNormal_iff_forall_pseudospectrum_eq_iUnion_ball`:
  a complex square matrix is normal iff $\Lambda_\varepsilon(A) = \bigcup_{\mu \in \sigma(A)}
  B(\mu, \varepsilon)$ for all $\varepsilon > 0$.
- Diagonalizable **power-growth envelopes**
  `Matrix.l2_opNorm_pow_le_l2CondNumber_mul_discreteSpectralRadius_pow`, its complexified version
  for matrices diagonalizable over $\mathbb{C}$, Euclidean vector action bounds
  $\|A^t x\|_2 \le \kappa_2(V)\,\rho(A)^t\,\|x\|_2$, exponential decay of $\|A^t\|_{2 \to 2}$
  when $\rho(A) < 1$, and boundedness of $\{ \|A^t\|_{2 \to 2} : t \in \mathbb{N} \}$.

## Main declarations

- `Matrix.discreteSpectralRadius`, `Matrix.discreteSpectralRadius_eq_toReal_spectralRadius`,
  `Matrix.discreteSpectralRadius_conj_of_isUnit`, `Matrix.discreteSpectralRadius_conj_unitary`,
  `Matrix.discreteSpectralRadius_le_l2_opNorm`,
  `Matrix.discreteSpectralRadius_eq_l2_opNorm_of_isStarNormal`,
  `Matrix.discreteSpectralRadius_diagonal`.
- `Matrix.pseudospectralRadius`, `Matrix.pseudospectralRadius_mono`,
  `Matrix.pseudospectralRadius_conj_unitary`,
  `Matrix.discreteSpectralRadius_add_le_pseudospectralRadius`,
  `Matrix.discreteSpectralRadius_le_pseudospectralRadius`,
  `Matrix.discreteSpectralRadius_lt_pseudospectralRadius`.
- `Matrix.pseudospectrum_eq_iUnion_ball_of_isStarNormal`,
  `Matrix.pseudospectralRadius_eq_discreteSpectralRadius_add_of_isStarNormal`,
  `Matrix.isStarNormal_iff_forall_pseudospectrum_eq_iUnion_ball`.
- `Matrix.l2_opNorm_pow_le_l2CondNumber_mul_discreteSpectralRadius_pow`,
  `Matrix.l2_opNorm_pow_toComplex_le_l2CondNumber_mul_discreteSpectralRadius_pow`,
  `Matrix.norm_toEuclideanLin_pow_le_l2CondNumber_mul_discreteSpectralRadius_pow`,
  `Matrix.norm_toEuclideanLin_pow_toComplex_le_l2CondNumber_mul_radius`,
  `Matrix.l2_opNorm_pow_le_of_discreteSpectralRadius_lt_one`,
  `Matrix.bddAbove_range_l2_opNorm_pow_of_discreteSpectralRadius_lt_one`,
  `Matrix.tendsto_l2_opNorm_pow_atTop_zero_of_discreteSpectralRadius_lt_one`.
-/

public section

noncomputable section

open Filter NormedSpace Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

namespace Matrix

/-! ### Complexification Helpers -/

section ComplexificationHelpers

private def rclikeToComplexRingHom (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Complex.ofReal_add]; ring

private lemma norm_rclikeToComplexRingHom {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    ‖rclikeToComplexRingHom 𝕜 x‖ = ‖x‖ := RCLike.norm_to_complex x

private lemma toComplex_pow_rclike {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (k : ℕ) : (A ^ k).toComplex = A.toComplex ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, toComplex_mul, ih, pow_succ]

private lemma toComplex_diagonal_rclike {ι 𝕜 : Type*} [RCLike 𝕜] [DecidableEq ι] (d : ι → 𝕜) :
    (Matrix.diagonal d).toComplex =
      Matrix.diagonal (fun i ↦ rclikeToComplexRingHom 𝕜 (d i)) := by
  ext i j
  by_cases hij : i = j <;> simp [toComplex_apply, rclikeToComplexRingHom, hij]

private lemma isUnit_toComplex_and_inv {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι 𝕜} (hV : IsUnit V) :
    IsUnit V.toComplex ∧ (V⁻¹).toComplex = V.toComplex⁻¹ := by
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  have hL : (V⁻¹).toComplex * V.toComplex = 1 := by
    rw [← toComplex_mul, Matrix.nonsing_inv_mul V hdetV, toComplex_one]
  have hR : V.toComplex * (V⁻¹).toComplex = 1 := by
    rw [← toComplex_mul, Matrix.mul_nonsing_inv V hdetV, toComplex_one]
  have hunit : IsUnit V.toComplex := ⟨⟨V.toComplex, (V⁻¹).toComplex, hR, hL⟩, rfl⟩
  exact ⟨hunit, (Matrix.inv_eq_right_inv hR).symm⟩

private lemma spectrum_conj_of_isUnit_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnit U) (A : Matrix ι ι ℂ) :
    spectrum ℂ (U * A * U⁻¹) = spectrum ℂ A := by
  have hdetU : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hU
  have hUinv : IsUnit U⁻¹ :=
    ⟨⟨U⁻¹, U, Matrix.nonsing_inv_mul U hdetU, Matrix.mul_nonsing_inv U hdetU⟩, rfl⟩
  ext z
  have hconj : z • (1 : Matrix ι ι ℂ) - U * A * U⁻¹ = U * (z • 1 - A) * U⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_nonsing_inv U hdetU]
  have hu : IsUnit (z • (1 : Matrix ι ι ℂ) - U * A * U⁻¹) ↔
      IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
    rw [hconj]
    constructor
    · intro h
      have h' := hUinv.mul (h.mul hU)
      have heq : U⁻¹ * ((U * (z • 1 - A) * U⁻¹) * U) = z • 1 - A := by
        simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul U hdetU, Matrix.mul_one]
        rw [← Matrix.mul_assoc U⁻¹ U, Matrix.nonsing_inv_mul U hdetU, Matrix.one_mul]
      rwa [heq] at h'
    · intro h
      exact (hU.mul h).mul hUinv
  simpa only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using not_congr hu

private lemma mem_spectrum_diagonal_complex_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (z : ℂ) :
    z ∈ spectrum ℂ (Matrix.diagonal d) ↔ ∃ i : ι, z = d i := by
  have heq : z • (1 : Matrix ι ι ℂ) - Matrix.diagonal d =
      Matrix.diagonal (fun i ↦ z - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_diagonal, isUnit_iff_ne_zero, not_not, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]

private lemma norm_le_l2_opNorm_of_mem_spectrum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι 𝕜} {z : ℂ} (hz : z ∈ spectrum ℂ A.toComplex) :
    ‖z‖ ≤ ‖A‖ := by
  have hdet : (z • (1 : Matrix ι ι ℂ) - A.toComplex).det = 0 := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero] using hz
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A.toComplex *ᵥ v = z • v := by
    have hsub : (z • (1 : Matrix ι ι ℂ)) *ᵥ v - A.toComplex *ᵥ v = 0 := by
      simpa [sub_mulVec] using hv
    rw [smul_mulVec, one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  let x₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hx₀ : x₀ ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let x : EuclideanSpace ℂ ι := (‖x₀‖ : ℂ)⁻¹ • x₀
  have hx1 : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le,
      inv_mul_cancel₀ hx₀_pos.ne']
  have hAx : A.toComplex.toEuclideanLin x = z • x := by
    apply WithLp.ofLp_injective 2
    have hx₀_act : A.toComplex.toEuclideanLin x₀ = z • x₀ := by
      apply WithLp.ofLp_injective 2
      simpa [toEuclideanLin, toLpLin_apply, x₀] using hAv
    have hx_act : A.toComplex.toEuclideanLin x = (‖x₀‖ : ℂ)⁻¹ • (z • x₀) := by
      rw [map_smul, hx₀_act]
    exact congrArg WithLp.ofLp (hx_act.trans (smul_comm _ z x₀))
  calc ‖z‖
    _ = ‖z • x‖ := by rw [norm_smul, hx1, mul_one]
    _ = ‖A.toComplex.toEuclideanLin x‖ := by rw [← hAx]
    _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) A.toComplex‖ * ‖x‖ := by
        simpa [toEuclideanCLM_apply] using (toEuclideanCLM (𝕜 := ℂ) A.toComplex).le_opNorm x
    _ = ‖A‖ := by rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toComplex, hx1, mul_one]

private lemma l2_opNorm_reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℂ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  have he_norm : ∀ x : EuclideanSpace ℂ n,
      ‖WithLp.toLp 2 (fun i : m ↦ x.ofLp (e i))‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (fun i : m ↦ x.ofLp (e i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e.sum_comp fun j ↦ ‖x.ofLp j‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have he_symm_norm : ∀ x : EuclideanSpace ℂ m,
      ‖WithLp.toLp 2 (fun j : n ↦ x.ofLp (e.symm j))‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (fun j : n ↦ x.ofLp (e.symm j))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e.symm.sum_comp fun i ↦ ‖x.ofLp i‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine le_antisymm ?_ ?_
  · rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    let xm : EuclideanSpace ℂ m := WithLp.toLp 2 (fun i ↦ x.ofLp (e i))
    have hmul : ‖(Matrix.reindex e e M).toEuclideanLin x‖ = ‖M.toEuclideanLin xm‖ := by
      have hsq : ‖(Matrix.reindex e e M).toEuclideanLin x‖ ^ 2 =
          ‖M.toEuclideanLin xm‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← e.symm.sum_comp fun i ↦ ‖(M.toEuclideanLin xm).ofLp i‖ ^ 2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomp : ((Matrix.reindex e e M).toEuclideanLin x).ofLp j =
            (M.toEuclideanLin xm).ofLp (e.symm j) := by
          simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, reindex_apply,
            submatrix_apply, xm]
          simpa [e.apply_symm_apply] using
            (e.symm.sum_comp fun k : m ↦ M (e.symm j) k * x.ofLp (e k))
        rw [hcomp]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [toEuclideanCLM_apply, hmul, ← he_norm x]
    simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
      (toEuclideanCLM (𝕜 := ℂ) M).le_opNorm xm
  · rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Matrix.reindex e e M)) fun x ↦ ?_
    let xn : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ x.ofLp (e.symm j))
    have hmul : ‖M.toEuclideanLin x‖ = ‖(Matrix.reindex e e M).toEuclideanLin xn‖ := by
      have hsq : ‖M.toEuclideanLin x‖ ^ 2 =
          ‖(Matrix.reindex e e M).toEuclideanLin xn‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← e.sum_comp fun j ↦ ‖((Matrix.reindex e e M).toEuclideanLin xn).ofLp j‖ ^ 2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomp : (M.toEuclideanLin x).ofLp i =
            ((Matrix.reindex e e M).toEuclideanLin xn).ofLp (e i) := by
          simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, reindex_apply,
            submatrix_apply, e.symm_apply_apply, xn]
          exact (e.symm.sum_comp fun k : m ↦ M i k * x.ofLp k).symm
        rw [hcomp]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [toEuclideanCLM_apply, hmul, ← he_symm_norm x]
    simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
      (toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e M)).le_opNorm xn

end ComplexificationHelpers

/-! ### Discrete Spectral Radius -/

section DiscreteSpectralRadius

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The **discrete-time spectral radius** $\rho(A) = \sup_{\lambda \in \sigma(A^{\mathbb{C}})}
|\lambda|$ of a square matrix `A : Matrix ι ι 𝕜` (evaluating to `0` on an empty index type). -/
def discreteSpectralRadius (A : Matrix ι ι 𝕜) : ℝ :=
  sSup (norm '' spectrum ℂ A.toComplex)

/-- Definitional expansion of `Matrix.discreteSpectralRadius`. -/
theorem discreteSpectralRadius_def (A : Matrix ι ι 𝕜) :
    A.discreteSpectralRadius = sSup (norm '' spectrum ℂ A.toComplex) := by rfl

/-- Definitional expansion of `Matrix.discreteSpectralRadius` for complex matrices. -/
theorem discreteSpectralRadius_complex_eq (A : Matrix ι ι ℂ) :
    A.discreteSpectralRadius = sSup (norm '' spectrum ℂ A) := by
  rw [discreteSpectralRadius, toComplex_complex]

/-- Complexification leaves `Matrix.discreteSpectralRadius` unchanged. -/
@[simp]
theorem discreteSpectralRadius_toComplex (A : Matrix ι ι 𝕜) :
    A.toComplex.discreteSpectralRadius = A.discreteSpectralRadius := by
  rw [discreteSpectralRadius_complex_eq, discreteSpectralRadius]

/-- On an empty index type, `Matrix.discreteSpectralRadius` equals `0`. -/
@[simp]
theorem discreteSpectralRadius_of_isEmpty [IsEmpty ι] (A : Matrix ι ι 𝕜) :
    A.discreteSpectralRadius = 0 := by
  simp [discreteSpectralRadius, spectrum.of_subsingleton]

/-- `Matrix.discreteSpectralRadius` is always nonnegative. -/
theorem discreteSpectralRadius_nonneg (A : Matrix ι ι 𝕜) : 0 ≤ A.discreteSpectralRadius :=
  Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

/-- Every eigenvalue norm `‖z‖` (`z ∈ spectrum ℂ A.toComplex`) is bounded above by `‖A‖`. -/
theorem bddAbove_norm_image_spectrum (A : Matrix ι ι 𝕜) :
    BddAbove (norm '' spectrum ℂ A.toComplex) :=
  ⟨‖A‖, fun _ ⟨_, hz, h⟩ ↦ h ▸ norm_le_l2_opNorm_of_mem_spectrum hz⟩

/-- Every eigenvalue `z ∈ spectrum ℂ A.toComplex` satisfies `‖z‖ ≤ A.discreteSpectralRadius`. -/
theorem norm_le_discreteSpectralRadius {A : Matrix ι ι 𝕜} {z : ℂ}
    (hz : z ∈ spectrum ℂ A.toComplex) :
    ‖z‖ ≤ A.discreteSpectralRadius :=
  le_csSup (bddAbove_norm_image_spectrum A) (mem_image_of_mem norm hz)

/-- On a nonempty index type, `Matrix.discreteSpectralRadius` is attained by some eigenvalue in
`spectrum ℂ A.toComplex`. -/
theorem exists_mem_spectrum_norm_eq_discreteSpectralRadius [Nonempty ι] (A : Matrix ι ι 𝕜) :
    ∃ z ∈ spectrum ℂ A.toComplex, ‖z‖ = A.discreteSpectralRadius := by
  have hcomp : IsCompact (spectrum ℂ A.toComplex) := spectrum.isCompact A.toComplex
  have him : IsCompact (norm '' spectrum ℂ A.toComplex) := hcomp.image continuous_norm
  have hne : (norm '' spectrum ℂ A.toComplex).Nonempty :=
    (nonempty_spectrum_toComplex A).image norm
  obtain ⟨z, hz, hmax⟩ := him.sSup_mem hne
  exact ⟨z, hz, hmax⟩

/-- For complex matrices, `Matrix.discreteSpectralRadius` agrees with the `.toReal` of Mathlib's
`spectralRadius ℂ A`. -/
theorem discreteSpectralRadius_eq_toReal_spectralRadius (A : Matrix ι ι ℂ) :
    A.discreteSpectralRadius = (spectralRadius ℂ A).toReal := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [spectrum.SpectralRadius.of_subsingleton]
  · obtain ⟨μ, hμ, hspec⟩ :=
      spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty (nonempty_spectrum_toComplex A)
    rw [toComplex_complex] at hμ hspec
    have htoReal : (spectralRadius ℂ A).toReal = ‖μ‖ := by
      rw [← hspec, ENNReal.coe_toReal, coe_nnNorm]
    rw [htoReal]
    refine le_antisymm ?_ ?_
    · refine csSup_le ((nonempty_spectrum_toComplex A).image norm) ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [toComplex_complex] at hz
      have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ℝ≥0∞)) z hz
      rw [← hspec, ENNReal.coe_le_coe] at hle
      exact_mod_cast hle
    · exact norm_le_discreteSpectralRadius (by simpa [toComplex_complex] using hμ)

/-- Similarity conjugation by any invertible matrix `U` preserves `Matrix.discreteSpectralRadius`.
-/
@[simp]
theorem discreteSpectralRadius_conj_of_isUnit {U : Matrix ι ι 𝕜} (hU : IsUnit U)
    (A : Matrix ι ι 𝕜) :
    (U * A * U⁻¹).discreteSpectralRadius = A.discreteSpectralRadius := by
  obtain ⟨hUc, hUinv⟩ := isUnit_toComplex_and_inv hU
  rw [discreteSpectralRadius, toComplex_mul, toComplex_mul, hUinv,
    spectrum_conj_of_isUnit_complex hUc A.toComplex, discreteSpectralRadius]

/-- Unitary conjugation preserves `Matrix.discreteSpectralRadius`. -/
@[simp]
theorem discreteSpectralRadius_conj_unitary (U : unitaryGroup ι 𝕜) (A : Matrix ι ι 𝕜) :
    ((U : Matrix ι ι 𝕜) * A * (U : Matrix ι ι 𝕜)ᴴ).discreteSpectralRadius =
      A.discreteSpectralRadius := by
  have hU_mul : (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)ᴴ = 1 := U.prop.2
  have hU_mul' : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := U.prop.1
  have hunit : IsUnit (U : Matrix ι ι 𝕜) := ⟨⟨U, (U : Matrix ι ι 𝕜)ᴴ, hU_mul, hU_mul'⟩, rfl⟩
  have hinv : (U : Matrix ι ι 𝕜)⁻¹ = (U : Matrix ι ι 𝕜)ᴴ :=
    Matrix.inv_eq_right_inv hU_mul
  rw [← hinv]
  exact discreteSpectralRadius_conj_of_isUnit hunit A

/-- The discrete spectral radius never exceeds the Euclidean `ℓ²` operator norm. -/
theorem discreteSpectralRadius_le_l2_opNorm (A : Matrix ι ι 𝕜) :
    A.discreteSpectralRadius ≤ ‖A‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [discreteSpectralRadius_of_isEmpty]; exact norm_nonneg A
  · refine csSup_le ((nonempty_spectrum_toComplex A).image norm) ?_
    rintro _ ⟨_, hz, rfl⟩
    exact norm_le_l2_opNorm_of_mem_spectrum hz

/-- For a normal complex matrix, the discrete spectral radius equals the Euclidean `ℓ²` operator
norm. -/
theorem discreteSpectralRadius_eq_l2_opNorm_of_isStarNormal (A : Matrix ι ι ℂ)
    [IsStarNormal A] :
    A.discreteSpectralRadius = ‖A‖ := by
  rw [discreteSpectralRadius_eq_toReal_spectralRadius, IsStarNormal.spectralRadius_eq_nnNorm A,
    ENNReal.coe_toReal, coe_nnNorm]

/-- For a diagonal matrix `Matrix.diagonal d`, the discrete spectral radius equals `‖d‖` (the sup
norm of its diagonal entries, or `0` on an empty index type). -/
@[simp]
theorem discreteSpectralRadius_diagonal (d : ι → 𝕜) :
    (Matrix.diagonal d).discreteSpectralRadius = ‖d‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Subsingleton.elim d 0]
  · rw [discreteSpectralRadius_def, toComplex_diagonal_rclike]
    have him : norm '' spectrum ℂ (Matrix.diagonal fun i ↦ rclikeToComplexRingHom 𝕜 (d i)) =
        Set.range (fun i ↦ ‖d i‖) := by
      ext r
      simp only [mem_image, mem_spectrum_diagonal_complex_iff, mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (norm_rclikeToComplexRingHom (d i)).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨rclikeToComplexRingHom 𝕜 (d i), ⟨i, rfl⟩, norm_rclikeToComplexRingHom (d i)⟩
    rw [him]
    refine le_antisymm ?_ ?_
    · exact csSup_le (Set.range_nonempty _) fun _ ⟨i, hi⟩ ↦ hi ▸ norm_le_pi_norm d i
    · have hs_nonneg : 0 ≤ sSup (Set.range fun i ↦ ‖d i‖) :=
        Real.sSup_nonneg fun _ ⟨_, hi⟩ ↦ hi ▸ norm_nonneg _
      refine (pi_norm_le_iff_of_nonneg hs_nonneg).mpr fun i ↦ ?_
      exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)

end DiscreteSpectralRadius

/-! ### Pseudospectral Radius and Normal Matrix Rigidity -/

section PseudospectralRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **$\varepsilon$-pseudospectral radius**
$\rho_\varepsilon(A) = \sup_{z \in \Lambda_\varepsilon(A)} |z|$ of a complex square matrix
`A : Matrix ι ι ℂ` (evaluating to `0` when `ε ≤ 0` or `ι` is empty). -/
def pseudospectralRadius (A : Matrix ι ι ℂ) (ε : ℝ) : ℝ :=
  sSup (norm '' A.pseudospectrum ε)

/-- Definitional expansion of `Matrix.pseudospectralRadius`. -/
theorem pseudospectralRadius_def (A : Matrix ι ι ℂ) (ε : ℝ) :
    A.pseudospectralRadius ε = sSup (norm '' A.pseudospectrum ε) := by rfl

/-- For nonpositive `ε`, `Matrix.pseudospectralRadius` vanishes. -/
@[simp]
theorem pseudospectralRadius_of_nonpos (A : Matrix ι ι ℂ) {ε : ℝ} (hε : ε ≤ 0) :
    A.pseudospectralRadius ε = 0 := by
  simp [pseudospectralRadius_def, pseudospectrum_of_nonpos A hε]

/-- On an empty index type, `Matrix.pseudospectralRadius` vanishes. -/
@[simp]
theorem pseudospectralRadius_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) (ε : ℝ) :
    A.pseudospectralRadius ε = 0 := by
  simp [pseudospectralRadius_def]

/-- `Matrix.pseudospectralRadius` is always nonnegative. -/
theorem pseudospectralRadius_nonneg (A : Matrix ι ι ℂ) (ε : ℝ) :
    0 ≤ A.pseudospectralRadius ε :=
  Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

/-- Every point in `A.pseudospectrum ε` has norm bounded above by `‖A‖ + ε`. -/
theorem bddAbove_norm_image_pseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) :
    BddAbove (norm '' A.pseudospectrum ε) :=
  ⟨‖A‖ + ε, fun _ ⟨_, hz, h⟩ ↦ h ▸ norm_le_of_mem_pseudospectrum hz⟩

/-- Every point `z ∈ A.pseudospectrum ε` satisfies `‖z‖ ≤ A.pseudospectralRadius ε`. -/
theorem norm_le_pseudospectralRadius {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ}
    (hz : z ∈ A.pseudospectrum ε) :
    ‖z‖ ≤ A.pseudospectralRadius ε :=
  le_csSup (bddAbove_norm_image_pseudospectrum A ε) (mem_image_of_mem norm hz)

/-- `Matrix.pseudospectralRadius` is monotone in `ε`. -/
theorem pseudospectralRadius_mono (A : Matrix ι ι ℂ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    A.pseudospectralRadius ε₁ ≤ A.pseudospectralRadius ε₂ := by
  rcases (A.pseudospectrum ε₁).eq_empty_or_nonempty with h_empty | h_ne
  · simp only [pseudospectralRadius_def, h_empty, image_empty, Real.sSup_empty]
    exact pseudospectralRadius_nonneg A ε₂
  · refine csSup_le (h_ne.image norm) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact norm_le_pseudospectralRadius (pseudospectrum_mono A hε hz)

/-- Unitary conjugation preserves `Matrix.pseudospectralRadius`. -/
@[simp]
theorem pseudospectralRadius_conj_unitary (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) (ε : ℝ) :
    ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).pseudospectralRadius ε =
      A.pseudospectralRadius ε := by
  simp only [pseudospectralRadius_def, pseudospectrum_conj_unitary]

/-- On a nonempty index type with `0 < ε`, the open $\varepsilon$-pseudospectrum forces the
strictly separated lower bound `A.discreteSpectralRadius + ε ≤ A.pseudospectralRadius ε`. -/
theorem discreteSpectralRadius_add_le_pseudospectralRadius [Nonempty ι] (A : Matrix ι ι ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    A.discreteSpectralRadius + ε ≤ A.pseudospectralRadius ε := by
  obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_discreteSpectralRadius A
  rw [toComplex_complex] at hμ
  rw [← hnorm]
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let r : ℝ := max (ε - δ / 2) 0
  have hr_nonneg : 0 ≤ r := le_max_right _ _
  have hr_lt : r < ε := max_lt (by linarith) hε
  let z : ℂ := if μ = 0 then (r : ℂ) else μ + ((r : ℂ) * (μ / (‖μ‖ : ℂ)))
  have hnorm_z : ‖z‖ = ‖μ‖ + r := by
    by_cases hμ0 : μ = 0
    · simp [z, hμ0, Real.norm_of_nonneg hr_nonneg]
    · have hμ_pos : (0 : ℝ) < ‖μ‖ := norm_pos_iff.mpr hμ0
      have hfac : z = (1 + r / ‖μ‖ : ℝ) • μ := by
        have hc : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
        simp only [z, hμ0, ↓reduceIte, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one,
          Complex.ofReal_div]
        field_simp [hc]
      rw [hfac, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ hμ_pos.ne']
  have hmem : z ∈ A.pseudospectrum ε := by
    rw [mem_pseudospectrum_iff_exists_add_spectrum]
    let w : ℂ := z - μ
    have hnorm_w : ‖w‖ = r := by
      by_cases hμ0 : μ = 0
      · simp [w, z, hμ0, Real.norm_of_nonneg hr_nonneg]
      · have hμ_pos : (0 : ℝ) < ‖μ‖ := norm_pos_iff.mpr hμ0
        have hw_eq : w = (r : ℂ) * (μ / (‖μ‖ : ℂ)) := by
          simp [w, z, hμ0]
        rw [hw_eq, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_nonneg,
          Complex.norm_real, Real.norm_of_nonneg hμ_pos.le, div_self hμ_pos.ne', mul_one]
    refine ⟨w • (1 : Matrix ι ι ℂ), ?_, ?_⟩
    · rw [← l2_opNorm_toEuclideanCLM, map_smul, map_one, norm_smul, hnorm_w]
      change r * ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)‖ < ε
      exact (mul_le_of_le_one_right hr_nonneg ContinuousLinearMap.norm_id_le).trans_lt hr_lt
    · have heq : z • (1 : Matrix ι ι ℂ) - (A + w • 1) = μ • 1 - A := by
        have hzw : z - w = μ := by simp [w]
        rw [sub_add_eq_sub_sub, sub_right_comm, ← sub_smul, hzw]
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq] using hμ
  have hle : ‖z‖ ≤ A.pseudospectralRadius ε := norm_le_pseudospectralRadius hmem
  rw [hnorm_z] at hle
  have hr_ge : ε - δ / 2 ≤ r := le_max_left _ _
  linarith

/-- For every complex matrix `A` on a nonempty index type and `0 < ε`,
`A.discreteSpectralRadius ≤ A.pseudospectralRadius ε`. -/
theorem discreteSpectralRadius_le_pseudospectralRadius [Nonempty ι] (A : Matrix ι ι ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    A.discreteSpectralRadius ≤ A.pseudospectralRadius ε :=
  (le_add_of_nonneg_right hε.le).trans (discreteSpectralRadius_add_le_pseudospectralRadius A hε)

/-- For every complex matrix `A` on a nonempty index type and `0 < ε`, the pseudospectral radius is
strictly larger than the spectral radius: `A.discreteSpectralRadius < A.pseudospectralRadius ε`. -/
theorem discreteSpectralRadius_lt_pseudospectralRadius [Nonempty ι] (A : Matrix ι ι ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    A.discreteSpectralRadius < A.pseudospectralRadius ε :=
  (lt_add_of_pos_right _ hε).trans_le (discreteSpectralRadius_add_le_pseudospectralRadius A hε)

/-- **Normal-matrix pseudospectrum theorem**: for a normal complex matrix (`[IsStarNormal A]`)
and `0 < ε`, the $\varepsilon$-pseudospectrum equals the union of open $\varepsilon$-balls around
its eigenvalues: `A.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε`. -/
theorem pseudospectrum_eq_iUnion_ball_of_isStarNormal (A : Matrix ι ι ℂ) [IsStarNormal A]
    {ε : ℝ} (hε : 0 < ε) :
    A.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε := by
  obtain ⟨U, hU, d, hA⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  let UuStar : unitaryGroup ι ℂ := ⟨(U : Matrix ι ι ℂ)ᴴ, Unitary.star_mem hU⟩
  have hdiag_conj : Matrix.diagonal d =
      (UuStar : Matrix ι ι ℂ) * A * (UuStar : Matrix ι ι ℂ)ᴴ := by
    simpa [UuStar, star_eq_conjTranspose] using hA.symm
  have hspec : spectrum ℂ (Matrix.diagonal d) = spectrum ℂ A := by
    have hD : Matrix.diagonal d = Uᴴ * A * (Uᴴ)⁻¹ := by
      have hinv' : (Uᴴ : Matrix ι ι ℂ)⁻¹ = U := Matrix.inv_eq_right_inv hU.1
      rw [hinv']
      simpa [star_eq_conjTranspose] using hA.symm
    have hunit' : IsUnit (Uᴴ : Matrix ι ι ℂ) := ⟨⟨Uᴴ, U, hU.1, hU.2⟩, rfl⟩
    rw [hD, spectrum_conj_of_isUnit_complex hunit' A]
  have hps : A.pseudospectrum ε = (Matrix.diagonal d).pseudospectrum ε := by
    rw [hdiag_conj, pseudospectrum_conj_unitary]
  rw [hps, ← hspec]
  ext z
  simp only [mem_pseudospectrum_iff, hε, true_and, mem_iUnion, exists_prop, Metric.mem_ball,
    Complex.dist_eq, mem_spectrum_diagonal_complex_iff]
  constructor
  · rintro (⟨i, rfl⟩ | hinv)
    · exact ⟨d i, ⟨i, rfl⟩, by simpa using hε⟩
    · have hne : ∀ i : ι, z ≠ d i := by
        intro i hi
        have hdet : (z • (1 : Matrix ι ι ℂ) - Matrix.diagonal d).det = 0 := by
          have heq : z • (1 : Matrix ι ι ℂ) - Matrix.diagonal d =
              Matrix.diagonal (fun j ↦ z - d j) := by
            ext a b
            by_cases hab : a = b <;> simp [hab]
          rw [heq, Matrix.det_diagonal, Finset.prod_eq_zero_iff]
          exact ⟨i, Finset.mem_univ i, by rw [hi, sub_self]⟩
        rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet]), norm_zero] at hinv
        exact absurd ((inv_pos.mpr hε).trans hinv) (lt_irrefl 0)
      have hinv_diag : (z • (1 : Matrix ι ι ℂ) - Matrix.diagonal d)⁻¹ =
          Matrix.diagonal (fun i ↦ (z - d i)⁻¹) := by
        refine Matrix.inv_eq_right_inv ?_
        have heq : z • (1 : Matrix ι ι ℂ) - Matrix.diagonal d =
            Matrix.diagonal (fun j ↦ z - d j) := by
          ext a b
          by_cases hab : a = b <;> simp [hab]
        rw [heq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        ext a
        exact mul_inv_cancel₀ (sub_ne_zero.mpr (hne a))
      rw [hinv_diag, Matrix.l2_opNorm_diagonal] at hinv
      have hex : ∃ i : ι, ε⁻¹ < ‖(z - d i)⁻¹‖ := by
        by_contra! hall
        have hle : ‖fun i ↦ (z - d i)⁻¹‖ ≤ ε⁻¹ :=
          (pi_norm_le_iff_of_nonneg (inv_pos.mpr hε).le).mpr hall
        exact absurd hinv hle.not_gt
      rcases hex with ⟨i, hi⟩
      rw [norm_inv] at hi
      have hdist_pos : 0 < ‖z - d i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne i))
      exact ⟨d i, ⟨i, rfl⟩, (inv_lt_inv₀ hε hdist_pos).mp hi⟩
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    by_cases hmem : ∃ j : ι, z = d j
    · exact Or.inl hmem
    · right
      push Not at hmem
      have hinv_diag : (z • (1 : Matrix ι ι ℂ) - Matrix.diagonal d)⁻¹ =
          Matrix.diagonal (fun j ↦ (z - d j)⁻¹) := by
        refine Matrix.inv_eq_right_inv ?_
        have heq : z • (1 : Matrix ι ι ℂ) - Matrix.diagonal d =
            Matrix.diagonal (fun j ↦ z - d j) := by
          ext a b
          by_cases hab : a = b <;> simp [hab]
        rw [heq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        ext a
        exact mul_inv_cancel₀ (sub_ne_zero.mpr (hmem a))
      rw [hinv_diag, Matrix.l2_opNorm_diagonal]
      have hdist_pos : 0 < ‖z - d i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hmem i))
      have hlt : ε⁻¹ < ‖(z - d i)⁻¹‖ := by
        rw [norm_inv]
        exact (inv_lt_inv₀ hε hdist_pos).mpr hi
      exact hlt.trans_le (norm_le_pi_norm (fun j ↦ (z - d j)⁻¹) i)

/-- For a normal complex matrix on a nonempty index type and `0 < ε`, the $\varepsilon$-
pseudospectral radius satisfies `A.pseudospectralRadius ε = A.discreteSpectralRadius + ε`. -/
theorem pseudospectralRadius_eq_discreteSpectralRadius_add_of_isStarNormal [Nonempty ι]
    (A : Matrix ι ι ℂ) [IsStarNormal A] {ε : ℝ} (hε : 0 < ε) :
    A.pseudospectralRadius ε = A.discreteSpectralRadius + ε := by
  refine le_antisymm ?_ (discreteSpectralRadius_add_le_pseudospectralRadius A hε)
  have hne : (A.pseudospectrum ε).Nonempty := by
    obtain ⟨μ, hμ, _⟩ := exists_mem_spectrum_norm_eq_discreteSpectralRadius A
    rw [toComplex_complex] at hμ
    exact ⟨μ, spectrum_subset_pseudospectrum A hε hμ⟩
  refine csSup_le (hne.image norm) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [pseudospectrum_eq_iUnion_ball_of_isStarNormal A hε, mem_iUnion] at hz
  obtain ⟨μ, hμ⟩ := hz
  rw [mem_iUnion, Metric.mem_ball] at hμ
  rcases hμ with ⟨hμ_spec, hdist⟩
  have hμ_le : ‖μ‖ ≤ A.discreteSpectralRadius := by
    refine norm_le_discreteSpectralRadius ?_
    rwa [toComplex_complex]
  calc ‖z‖
    _ = ‖μ + (z - μ)‖ := by ring_nf
    _ ≤ ‖μ‖ + ‖z - μ‖ := norm_add_le _ _
    _ = ‖μ‖ + dist z μ := by rw [Complex.dist_eq]
    _ ≤ A.discreteSpectralRadius + ε := add_le_add hμ_le hdist.le

private lemma isStarNormal_reindex_iff {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : Matrix m m ℂ) :
    IsStarNormal (Matrix.reindex e e A) ↔ IsStarNormal A := by
  have heq : (Matrix.reindex e e A).selfCommutator = Matrix.reindex e e A.selfCommutator := by
    rw [selfCommutator_def, selfCommutator_def]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    congr 1
    · simpa [e.apply_symm_apply] using
        (e.symm.sum_comp fun k : m ↦ star (A k (e.symm i)) * A k (e.symm j))
    · simpa [e.apply_symm_apply] using
        (e.symm.sum_comp fun k : m ↦ A (e.symm i) k * star (A (e.symm j) k))
  rw [← selfCommutator_eq_zero_iff_isStarNormal, ← selfCommutator_eq_zero_iff_isStarNormal, heq]
  constructor
  · intro h
    ext a b
    simpa [e.symm_apply_apply] using congrFun (congrFun h (e a)) (e b)
  · intro h
    rw [h]
    rfl

private lemma pseudospectrum_reindex {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℂ) (ε : ℝ) :
    (Matrix.reindex e e A).pseudospectrum ε = A.pseudospectrum ε := by
  let eRing : Matrix m m ℂ ≃+* Matrix n n ℂ := Matrix.reindexRingEquiv ℂ e
  have hspec : spectrum ℂ (Matrix.reindex e e A) = spectrum ℂ A := by
    ext z
    have hconj : z • (1 : Matrix n n ℂ) - Matrix.reindex e e A =
        eRing (z • (1 : Matrix m m ℂ) - A) := by
      ext i j
      by_cases hij : i = j <;> simp [eRing, hij]
    have hu : IsUnit (z • (1 : Matrix n n ℂ) - Matrix.reindex e e A) ↔
        IsUnit (z • (1 : Matrix m m ℂ) - A) := by
      rw [hconj]
      exact ⟨fun h ↦ by simpa using h.map eRing.symm, fun h ↦ h.map eRing⟩
    simpa only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using not_congr hu
  have hinv_norm : ∀ z : ℂ,
      ‖(z • (1 : Matrix n n ℂ) - Matrix.reindex e e A)⁻¹‖ =
        ‖(z • (1 : Matrix m m ℂ) - A)⁻¹‖ := fun z ↦ by
    have hconj : z • (1 : Matrix n n ℂ) - Matrix.reindex e e A =
        Matrix.reindex e e (z • (1 : Matrix m m ℂ) - A) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hdet_eq : (Matrix.reindex e e (z • (1 : Matrix m m ℂ) - A)).det =
        (z • (1 : Matrix m m ℂ) - A).det := by
      rw [Matrix.det_reindex, Equiv.self_trans_symm]
      simp
    rw [hconj]
    by_cases hdet : IsUnit (z • (1 : Matrix m m ℂ) - A).det
    · have hinv_eq : (Matrix.reindex e e (z • (1 : Matrix m m ℂ) - A))⁻¹ =
          Matrix.reindex e e ((z • (1 : Matrix m m ℂ) - A)⁻¹) := by
        refine Matrix.inv_eq_right_inv ?_
        change eRing (z • (1 : Matrix m m ℂ) - A) * eRing ((z • (1 : Matrix m m ℂ) - A)⁻¹) = 1
        rw [← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
      rw [hinv_eq, l2_opNorm_reindex]
    · have hdet' : ¬ IsUnit (Matrix.reindex e e (z • (1 : Matrix m m ℂ) - A)).det := by
        rwa [hdet_eq]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hdet', norm_zero, norm_zero]
  ext z
  simp only [mem_pseudospectrum_iff, hspec, hinv_norm]

/-- **Converse normal-matrix pseudospectrum rigidity**: a complex square matrix `A` is normal
(`IsStarNormal A`) if and only if its $\varepsilon$-pseudospectrum equals the union of open
$\varepsilon$-balls around its eigenvalues for all `ε > 0`. -/
theorem isStarNormal_iff_forall_pseudospectrum_eq_iUnion_ball (A : Matrix ι ι ℂ) :
    IsStarNormal A ↔
      ∀ ε : ℝ, 0 < ε → A.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε := by
  constructor
  · intro _ ε hε
    exact pseudospectrum_eq_iUnion_ball_of_isStarNormal A hε
  · intro hps
    rcases isEmpty_or_nonempty ι with _ | _
    · rw [isStarNormal_iff, commute_iff_eq]
      exact Subsingleton.elim _ _
    · let n : ℕ := Fintype.card ι
      let e : ι ≃ Fin n := Fintype.equivFin ι
      let B : Matrix (Fin n) (Fin n) ℂ := Matrix.reindex e e A
      obtain ⟨U, hU, hTU⟩ := exists_mem_unitaryGroup_isUpperTriangular B
      let T : Matrix (Fin n) (Fin n) ℂ := star U * B * U
      have hT : T.IsUpperTriangular := hTU
      let Uu : unitaryGroup (Fin n) ℂ := ⟨star U, Unitary.star_mem hU⟩
      have hTB : T = (Uu : Matrix (Fin n) (Fin n) ℂ) * B * (Uu : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        simp [T, Uu, star_eq_conjTranspose]
      have hB_spec : spectrum ℂ B = spectrum ℂ A := by
        ext z
        let eRing : Matrix ι ι ℂ ≃+* Matrix (Fin n) (Fin n) ℂ := Matrix.reindexRingEquiv ℂ e
        have hconj : z • (1 : Matrix (Fin n) (Fin n) ℂ) - B =
            eRing (z • (1 : Matrix ι ι ℂ) - A) := by
          ext i j
          by_cases hij : i = j <;> simp [eRing, B, hij]
        have hu : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - B) ↔
            IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
          rw [hconj]
          exact ⟨fun h' ↦ by simpa using h'.map eRing.symm, fun h' ↦ h'.map eRing⟩
        simpa only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using not_congr hu
      have hU_unit : IsUnit U := ⟨⟨U, star U, hU.2, hU.1⟩, rfl⟩
      have hUstar_unit : IsUnit (star U) := ⟨⟨star U, U, hU.1, hU.2⟩, rfl⟩
      have hUstar_inv : (star U)⁻¹ = U := Matrix.inv_eq_right_inv hU.1
      have hT_spec : spectrum ℂ T = spectrum ℂ A := by
        have hconjT : T = star U * B * (star U)⁻¹ := by rw [hUstar_inv]
        rw [hconjT, spectrum_conj_of_isUnit_complex hUstar_unit B, hB_spec]
      have hT_ps : ∀ ε : ℝ, 0 < ε →
          T.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε := fun ε hε ↦ by
        conv_lhs => rw [hTB, pseudospectrum_conj_unitary, pseudospectrum_reindex]
        rw [hT_spec, hps ε hε]
      suffices hT_norm : IsStarNormal T by
        have hB_sc : B.selfCommutator = 0 := by
          have hT_sc : T.selfCommutator = 0 :=
            (selfCommutator_eq_zero_iff_isStarNormal T).mpr hT_norm
          rw [selfCommutator_conj_unitary hU] at hT_sc
          calc B.selfCommutator
            _ = (U * star U) * B.selfCommutator * (U * star U) := by
                rw [Unitary.mul_star_self_of_mem hU, Matrix.one_mul, Matrix.mul_one]
            _ = U * (star U * B.selfCommutator * U) * star U := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hT_sc, Matrix.mul_zero, Matrix.zero_mul]
        have hB_norm : IsStarNormal B := (selfCommutator_eq_zero_iff_isStarNormal B).mp hB_sc
        exact (isStarNormal_reindex_iff e A).mp hB_norm
      by_contra hnot
      have hnot_diag : ¬ T.IsDiag := fun hdiag ↦ hnot <| by
        rw [← hdiag.diagonal_diag, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose,
          diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        ext i
        exact mul_comm _ _
      let S : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ T p.1 p.2 ≠ 0
      have hS_ne : S.Nonempty := by
        by_contra hS_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        apply hnot_diag
        intro a b hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · by_contra hne
          have hmem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩
          rw [hS_empty] at hmem
          exact Finset.notMem_empty _ hmem
        · exact hT hgt
      obtain ⟨p₀, hp₀, hmin⟩ :=
        Finset.exists_min_image S (fun p : Fin n × Fin n ↦ (p.2 : ℕ) - (p.1 : ℕ)) hS_ne
      rcases p₀ with ⟨i, j⟩
      have hij_filt := Finset.mem_filter.mp hp₀
      have hij : i < j := hij_filt.2.1
      have hTij : T i j ≠ 0 := hij_filt.2.2
      have hmid_zero : ∀ k : Fin n, i < k → k < j → T i k = 0 := fun k hik hkj ↦ by
        by_contra hne
        have hkS : (i, k) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hne⟩
        have hle : (j : ℕ) - (i : ℕ) ≤ (k : ℕ) - (i : ℕ) := hmin (i, k) hkS
        have h1 : (i : ℕ) < (k : ℕ) := hik
        have h2 : (k : ℕ) < (j : ℕ) := hkj
        omega
      let D : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ T k k ≠ T j j
      let dmin : ℝ := if hD : D.Nonempty then D.inf' hD (fun k ↦ ‖T j j - T k k‖) else 3
      have hdmin_pos : 0 < dmin := by
        dsimp only [dmin]
        split_ifs with hD
        · exact (Finset.lt_inf'_iff hD).mpr fun k hk ↦
            norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hk).2.symm)
        · norm_num
      let s : ℝ := dmin / 3
      have hs_eq : 3 * s = dmin := by dsimp [s]; ring
      have hs_pos : 0 < s := by positivity
      let z : ℂ := T j j + (s : ℂ)
      have hz_dist : ∀ k : Fin n, s ≤ dist z (T k k) := fun k ↦ by
        by_cases hk : T k k = T j j
        · rw [hk, Complex.dist_eq]
          simp [z, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        · have hkD : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          have hd_le : dmin ≤ ‖T j j - T k k‖ := by
            dsimp only [dmin]
            split_ifs with hDne
            · exact Finset.inf'_le (fun k ↦ ‖T j j - T k k‖) hkD
            · exact absurd ⟨k, hkD⟩ hDne
          have htri : ‖T j j - T k k‖ ≤ ‖T j j - z‖ + ‖z - T k k‖ := by
            have heq : T j j - T k k = (T j j - z) + (z - T k k) := by ring
            rw [heq]
            exact norm_add_le _ _
          have hzj : ‖T j j - z‖ = s := by
            have heq : T j j - z = -((s : ℝ) : ℂ) := by simp [z]
            rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          rw [Complex.dist_eq]
          linarith
      have hspec_T : ∀ μ : ℂ, μ ∈ spectrum ℂ T ↔ ∃ k : Fin n, μ = T k k := fun μ ↦ by
        have hM_tri : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - T).IsUpperTriangular := by
          intro a b hba
          have hba' : b < a := hba
          simp [Matrix.one_apply_ne hba'.ne', hT hba']
        have hdet : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - T).det = ∏ k : Fin n, (μ - T k k) := by
          rw [Matrix.det_of_isUpperTriangular hM_tri]
          refine Finset.prod_congr rfl fun k _ ↦ by simp
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
          isUnit_iff_ne_zero, not_not, hdet, Finset.prod_eq_zero_iff]
        simp only [Finset.mem_univ, true_and, sub_eq_zero]
      have hz_not_union : z ∉ ⋃ μ ∈ spectrum ℂ T, Metric.ball μ s := by
        simp only [mem_iUnion, exists_prop, Metric.mem_ball, not_exists, not_and, not_lt]
        intro μ hμ
        obtain ⟨k, rfl⟩ := (hspec_T μ).mp hμ
        exact hz_dist k
      have hz_not_spec : z ∉ spectrum ℂ T := by
        rw [hspec_T]
        rintro ⟨k, hk⟩
        have hle := hz_dist k
        rw [hk, dist_self] at hle
        linarith
      let M : Matrix (Fin n) (Fin n) ℂ := z • (1 : Matrix (Fin n) (Fin n) ℂ) - T
      let R : Matrix (Fin n) (Fin n) ℂ := M⁻¹
      have hM_tri : M.IsUpperTriangular := by
        intro a b hba
        have hba' : b < a := hba
        simp [M, Matrix.one_apply_ne hba'.ne', hT hba']
      have hM_unit : IsUnit M := by
        simpa [M, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz_not_spec
      have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_unit
      let _ : Invertible M := Matrix.invertibleOfIsUnitDet M hM_det
      have hR_tri : R.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hM_tri
      have hRjj_mul : R j j * M j j = 1 := Matrix.inv_apply_diag_mul_of_isUpperTriangular hM_tri j
      have hMj : M j j = (s : ℂ) := by simp [M, z]
      have hRjj : R j j = (s : ℂ)⁻¹ := by
        rw [hMj] at hRjj_mul
        exact eq_inv_of_mul_eq_one_left hRjj_mul
      have hMR_ij : (M * R) i j = 0 := by
        rw [Matrix.mul_nonsing_inv M hM_det, Matrix.one_apply_ne hij.ne]
      have hsum_ij : (M * R) i j = M i i * R i j + M i j * R j j := by
        rw [Matrix.mul_apply]
        have hsplit : ∑ k : Fin n, M i k * R k j =
            ∑ k ∈ ({i, j} : Finset (Fin n)), M i k * R k j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rcases lt_trichotomy k i with hki | rfl | hik
          · rw [hM_tri hki, zero_mul]
          · exact False.elim (hk.1 rfl)
          · rcases lt_trichotomy k j with hkj | rfl | hjk
            · have hTik : T i k = 0 := hmid_zero k hik hkj
              have hMik : M i k = 0 := by simp [M, Matrix.one_apply_ne hik.ne, hTik]
              rw [hMik, zero_mul]
            · exact False.elim (hk.2 rfl)
            · rw [hR_tri hjk, mul_zero]
        rw [hsplit, Finset.sum_pair hij.ne]
      rw [hsum_ij] at hMR_ij
      have hMii : M i i = z - T i i := by simp [M]
      have hMij : M i j = -T i j := by simp [M, Matrix.one_apply_ne hij.ne]
      have hMii_ne : M i i ≠ 0 := by
        rw [hMii, sub_ne_zero]
        intro heq
        have hle := hz_dist i
        rw [heq, dist_self] at hle
        linarith
      have hRij_ne : R i j ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_add, hMij, hRjj, mul_eq_zero, neg_eq_zero, inv_eq_zero,
          Complex.ofReal_eq_zero] at hMR_ij
        rcases hMR_ij with hT0 | hs0
        · exact hTij hT0
        · exact hs_pos.ne' hs0
      let ej : EuclideanSpace ℂ (Fin n) := PiLp.single 2 j (1 : ℂ)
      have hej_norm : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
      have hnorm_sq_ge : ‖R j j‖ ^ 2 + ‖R i j‖ ^ 2 ≤ ‖R.toEuclideanLin ej‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcomp : ∀ k : Fin n, (R.toEuclideanLin ej).ofLp k = R k j := fun k ↦ by
          simp [ej, toEuclideanLin, toLpLin_apply, Matrix.mulVec_single]
        simp_rw [hcomp]
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k : Fin n ↦ ‖R k j‖ ^ 2) hsub fun _ _ _ ↦ sq_nonneg _
        rw [Finset.sum_pair hij.ne] at hsum_le
        linarith
      have hRjj_sq : ‖R j j‖ ^ 2 = s⁻¹ ^ 2 := by
        rw [hRjj, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      have hRij_pos : 0 < ‖R i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hRij_ne)
      have hnorm_op_le : ‖R.toEuclideanLin ej‖ ≤ ‖R‖ := by
        have h := (toEuclideanCLM (𝕜 := ℂ) R).le_opNorm ej
        rwa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM, hej_norm, mul_one] at h
      have hsq_lt : s⁻¹ ^ 2 < ‖R‖ ^ 2 := by
        calc s⁻¹ ^ 2
          _ < ‖R j j‖ ^ 2 + ‖R i j‖ ^ 2 := by linarith
          _ ≤ ‖R.toEuclideanLin ej‖ ^ 2 := hnorm_sq_ge
          _ ≤ ‖R‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_op_le 2
      have hs_lt_norm : s⁻¹ < ‖R‖ := by
        by_contra! hle
        have hsq := pow_le_pow_left₀ (norm_nonneg R) hle 2
        linarith
      have hz_in_ps : z ∈ T.pseudospectrum s :=
        mem_pseudospectrum_iff.mpr ⟨hs_pos, Or.inr hs_lt_norm⟩
      rw [hT_ps s hs_pos] at hz_in_ps
      exact hz_not_union hz_in_ps

end PseudospectralRadius

/-! ### Diagonalizable Power-Growth Envelopes and Spectral Radius Decay -/

section DiagonalizablePowers

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Diagonalizable transient growth envelope**: if `A = V * Matrix.diagonal d * V⁻¹` with
`IsUnit V`, then `‖A ^ t‖ ≤ V.l2CondNumber * A.discreteSpectralRadius ^ t` for all `t : ℕ`. -/
theorem l2_opNorm_pow_le_l2CondNumber_mul_discreteSpectralRadius_pow
    {A V : Matrix ι ι 𝕜} {d : ι → 𝕜} (hV : IsUnit V)
    (hA : A = V * Matrix.diagonal d * V⁻¹) (t : ℕ) :
    ‖A ^ t‖ ≤ V.l2CondNumber * A.discreteSpectralRadius ^ t := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim (A ^ t) 0, norm_zero]
    exact mul_nonneg (l2CondNumber_nonneg V) (pow_nonneg (discreteSpectralRadius_nonneg A) t)
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  have hpow : ∀ k : ℕ, A ^ k = V * (Matrix.diagonal d) ^ k * V⁻¹ := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.mul_nonsing_inv V hdetV]
    | succ k ih =>
        calc A ^ (k + 1)
          _ = A ^ k * A := pow_succ A k
          _ = (V * (Matrix.diagonal d) ^ k * V⁻¹) * (V * Matrix.diagonal d * V⁻¹) := by
              rw [ih, ← hA]
          _ = V * (Matrix.diagonal d) ^ k * (V⁻¹ * V) * Matrix.diagonal d * V⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = V * ((Matrix.diagonal d) ^ k * Matrix.diagonal d) * V⁻¹ := by
              rw [Matrix.nonsing_inv_mul V hdetV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = V * (Matrix.diagonal d) ^ (k + 1) * V⁻¹ := by rw [← pow_succ]
  have hnorm_pow : ‖A ^ t‖ ≤ V.l2CondNumber * ‖(Matrix.diagonal d) ^ t‖ := by
    rw [hpow t, l2CondNumber_def]
    calc ‖V * (Matrix.diagonal d) ^ t * V⁻¹‖
      _ ≤ ‖V * (Matrix.diagonal d) ^ t‖ * ‖V⁻¹‖ := l2_opNorm_mul _ _
      _ ≤ (‖V‖ * ‖(Matrix.diagonal d) ^ t‖) * ‖V⁻¹‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖V‖ * ‖V⁻¹‖ * ‖(Matrix.diagonal d) ^ t‖ := by ring
  obtain ⟨hVc, hVinv⟩ := isUnit_toComplex_and_inv hV
  have hAc : A.toComplex =
      V.toComplex * Matrix.diagonal (fun i ↦ rclikeToComplexRingHom 𝕜 (d i)) * V.toComplex⁻¹ := by
    conv_lhs => rw [hA]
    rw [toComplex_mul, toComplex_mul, toComplex_diagonal_rclike, hVinv]
  have hdiag_le : ∀ i : ι, ‖d i‖ ≤ A.discreteSpectralRadius := fun i ↦ by
    have hmem : rclikeToComplexRingHom 𝕜 (d i) ∈ spectrum ℂ A.toComplex := by
      rw [hAc, spectrum_conj_of_isUnit_complex hVc, mem_spectrum_diagonal_complex_iff]
      exact ⟨i, rfl⟩
    have hle := norm_le_discreteSpectralRadius hmem
    rwa [norm_rclikeToComplexRingHom] at hle
  have hdiag_pow : ‖(Matrix.diagonal d) ^ t‖ ≤ A.discreteSpectralRadius ^ t := by
    rw [Matrix.diagonal_pow, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg (discreteSpectralRadius_nonneg A) t)).mpr
      fun i ↦ ?_
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg (d i)) (hdiag_le i) t
  exact hnorm_pow.trans (mul_le_mul_of_nonneg_left hdiag_pow (l2CondNumber_nonneg V))

/-- **Complexified diagonalizable transient growth envelope**: if `A.toComplex = V *
Matrix.diagonal d * V⁻¹` with `IsUnit V` over `ℂ`, then
`‖A ^ t‖ ≤ V.l2CondNumber * A.discreteSpectralRadius ^ t` for all `t : ℕ`. -/
theorem l2_opNorm_pow_toComplex_le_l2CondNumber_mul_discreteSpectralRadius_pow
    {A : Matrix ι ι 𝕜} {V : Matrix ι ι ℂ} {d : ι → ℂ} (hV : IsUnit V)
    (hA : A.toComplex = V * Matrix.diagonal d * V⁻¹) (t : ℕ) :
    ‖A ^ t‖ ≤ V.l2CondNumber * A.discreteSpectralRadius ^ t := by
  have hpow : ‖A ^ t‖ = ‖A.toComplex ^ t‖ := by
    rw [← l2_opNorm_toComplex (A ^ t), toComplex_pow_rclike]
  rw [hpow, ← discreteSpectralRadius_toComplex A]
  exact l2_opNorm_pow_le_l2CondNumber_mul_discreteSpectralRadius_pow hV hA t

/-- **Vector-action transient growth envelope** over `𝕜`: if `A = V * Matrix.diagonal d * V⁻¹`
with `IsUnit V`, then `‖(A ^ t).toEuclideanLin δθ‖ ≤ V.l2CondNumber *
A.discreteSpectralRadius ^ t * ‖δθ‖` for all `t : ℕ` and `δθ : EuclideanSpace 𝕜 ι`. -/
theorem norm_toEuclideanLin_pow_le_l2CondNumber_mul_discreteSpectralRadius_pow
    {A V : Matrix ι ι 𝕜} {d : ι → 𝕜} (hV : IsUnit V)
    (hA : A = V * Matrix.diagonal d * V⁻¹) (t : ℕ) (δθ : EuclideanSpace 𝕜 ι) :
    ‖(A ^ t).toEuclideanLin δθ‖ ≤
      V.l2CondNumber * A.discreteSpectralRadius ^ t * ‖δθ‖ := by
  have h1 : ‖(A ^ t).toEuclideanLin δθ‖ ≤ ‖A ^ t‖ * ‖δθ‖ := by
    have h := (toEuclideanCLM (𝕜 := 𝕜) (A ^ t)).le_opNorm δθ
    rwa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] at h
  exact h1.trans (mul_le_mul_of_nonneg_right
    (l2_opNorm_pow_le_l2CondNumber_mul_discreteSpectralRadius_pow hV hA t) (norm_nonneg δθ))

/-- **Complexified vector-action transient growth envelope**: if `A.toComplex = V *
Matrix.diagonal d * V⁻¹` with `IsUnit V` over `ℂ`, then `‖(A ^ t).toEuclideanLin δθ‖ ≤
V.l2CondNumber * A.discreteSpectralRadius ^ t * ‖δθ‖` for all `t : ℕ` and
`δθ : EuclideanSpace 𝕜 ι`. -/
theorem norm_toEuclideanLin_pow_toComplex_le_l2CondNumber_mul_radius
    {A : Matrix ι ι 𝕜} {V : Matrix ι ι ℂ} {d : ι → ℂ} (hV : IsUnit V)
    (hA : A.toComplex = V * Matrix.diagonal d * V⁻¹) (t : ℕ) (δθ : EuclideanSpace 𝕜 ι) :
    ‖(A ^ t).toEuclideanLin δθ‖ ≤
      V.l2CondNumber * A.discreteSpectralRadius ^ t * ‖δθ‖ := by
  have h1 : ‖(A ^ t).toEuclideanLin δθ‖ ≤ ‖A ^ t‖ * ‖δθ‖ := by
    have h := (toEuclideanCLM (𝕜 := 𝕜) (A ^ t)).le_opNorm δθ
    rwa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] at h
  exact h1.trans (mul_le_mul_of_nonneg_right
    (l2_opNorm_pow_toComplex_le_l2CondNumber_mul_discreteSpectralRadius_pow hV hA t)
    (norm_nonneg δθ))

/-- **Gelfand exponential-decay envelope**: if `A.discreteSpectralRadius < 1`, there exist
`C > 0` and `r ∈ [0, 1)` such that `‖A ^ t‖ ≤ C * r ^ t` for all `t : ℕ`. -/
theorem l2_opNorm_pow_le_of_discreteSpectralRadius_lt_one (A : Matrix ι ι 𝕜)
    (hρ : A.discreteSpectralRadius < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ, ‖A ^ t‖ ≤ C * r ^ t := by
  let r : ℝ := (A.discreteSpectralRadius + 1) / 2
  have hr_def : r = (A.discreteSpectralRadius + 1) / 2 := rfl
  have hr_nonneg : 0 ≤ r := by linarith [hr_def, discreteSpectralRadius_nonneg A]
  have hr_pos : 0 < r := by linarith [hr_def, discreteSpectralRadius_nonneg A]
  have hr_lt_one : r < 1 := by linarith [hr_def, hρ]
  have hsr_lt : gelfandRadius A.toComplex < r := by
    have hspec_eq : spectralRadius ℂ A.toComplex = ENNReal.ofReal A.discreteSpectralRadius := by
      have h1 : (spectralRadius ℂ A.toComplex).toReal = A.discreteSpectralRadius := by
        rw [← discreteSpectralRadius_eq_toReal_spectralRadius, discreteSpectralRadius_toComplex]
      have hne_top : spectralRadius ℂ A.toComplex ≠ ⊤ := by
        rcases isEmpty_or_nonempty ι with _ | _
        · simp [spectrum.SpectralRadius.of_subsingleton]
        · obtain ⟨μ, _, hμ⟩ :=
            spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
              (nonempty_spectrum_toComplex A)
          rw [← hμ]
          exact ENNReal.coe_ne_top
      rw [← h1, ENNReal.ofReal_toReal hne_top]
    have hlt_real : A.discreteSpectralRadius < r := by linarith [hr_def, hρ]
    have hlt_enn : spectralRadius ℂ A.toComplex < ENNReal.ofReal r := by
      rw [hspec_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hlt_real
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt_enn
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hlt_enn
  obtain ⟨C, hCpos, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A.toComplex hsr_lt
  refine ⟨C, hCpos, r, ⟨hr_nonneg, hr_lt_one⟩, fun t ↦ ?_⟩
  rw [← l2_opNorm_toComplex (A ^ t), toComplex_pow_rclike]
  exact hC t

/-- If `A.discreteSpectralRadius < 1`, the sequence of operator norms `{‖A ^ t‖ : t ∈ ℕ}` is
bounded above. -/
theorem bddAbove_range_l2_opNorm_pow_of_discreteSpectralRadius_lt_one (A : Matrix ι ι 𝕜)
    (hρ : A.discreteSpectralRadius < 1) :
    BddAbove (Set.range fun t : ℕ ↦ ‖A ^ t‖) := by
  obtain ⟨C, hCpos, r, ⟨hr0, hr1⟩, hC⟩ :=
    l2_opNorm_pow_le_of_discreteSpectralRadius_lt_one A hρ
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hpow_le : r ^ t ≤ 1 := pow_le_one₀ hr0 hr1.le
  exact (hC t).trans (mul_le_of_le_one_right hCpos.le hpow_le)

/-- If `A.discreteSpectralRadius < 1`, then `‖A ^ t‖ → 0` as `t → ∞`. -/
theorem tendsto_l2_opNorm_pow_atTop_zero_of_discreteSpectralRadius_lt_one (A : Matrix ι ι 𝕜)
    (hρ : A.discreteSpectralRadius < 1) :
    Tendsto (fun t : ℕ ↦ ‖A ^ t‖) atTop (𝓝 0) := by
  obtain ⟨C, hCpos, r, ⟨hr0, hr1⟩, hC⟩ :=
    l2_opNorm_pow_le_of_discreteSpectralRadius_lt_one A hρ
  have hlim : Tendsto (fun t : ℕ ↦ C * r ^ t) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hC)

end DiagonalizablePowers

end Matrix
