/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.Compression.Unbiased

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matrix-Weighted Unbiased Compression Operators

Reusable theory of matrix-weighted unbiased stochastic compression operators
$C : \Xi \to \mathbb{R}^\iota \to \mathbb{R}^\iota$ parameterized by a positive-semidefinite
variance matrix $\Omega \in M_{\iota \times \iota}(\mathbb{R})$ on the finite-dimensional
Euclidean space $\ell^2(\iota, \mathbb{R})$.

## Main declarations

- **Matrix-weighted unbiased compressor API**: `Optimization.IsMatrixUnbiasedCompressor`,
  `Optimization.isMatrixUnbiasedCompressor_def`, `Optimization.isMatrixUnbiasedCompressor_iff`,
  `Optimization.IsMatrixUnbiasedCompressor.posSemidef`,
  `Optimization.IsMatrixUnbiasedCompressor.memLp_apply`,
  `Optimization.IsMatrixUnbiasedCompressor.integral_eq`,
  `Optimization.IsMatrixUnbiasedCompressor.integral_norm_inv_add_sq_le`,
  `Optimization.isMatrixUnbiasedCompressor_smul_one_iff`,
  `Optimization.IsMatrixUnbiasedCompressor.isUnbiasedCompressor_of_eigenvalues₀_bounds`,
  `Optimization.IsMatrixUnbiasedCompressor.isUnbiasedCompressor_eigenvalues₀`,
  `Optimization.IsMatrixUnbiasedCompressor.integral_norm_inv_add_sub_sq_le`.
- **Bernoulli and coordinatewise diagonal Bernoulli compressors**:
  `Optimization.bernoulliMeasureBool`, `Optimization.bernoulliMeasureBool_def`,
  `Optimization.instIsProbabilityMeasureBernoulliMeasureBool`,
  `Optimization.integral_bernoulliMeasureBool`, `Optimization.bernoulliCompressor`,
  `Optimization.bernoulliCompressor_def`, `Optimization.bernoulliCompressor_true`,
  `Optimization.bernoulliCompressor_false`, `Optimization.isUnbiasedCompressor_bernoulliCompressor`,
  `Optimization.diagBernoulliCompressor`, `Optimization.diagBernoulliCompressor_def`,
  `Optimization.diagBernoulliCompressor_ofLp`,
  `Optimization.isMatrixUnbiasedCompressor_diagBernoulliCompressor`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix

namespace Optimization

/-! ### Matrix-weighted unbiased stochastic compression operators -/

section MatrixUnbiasedDef

variable {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι] [DecidableEq ι]

/-- An operator $C : \Xi \to \mathbb{R}^\iota \to \mathbb{R}^\iota$ is a matrix-weighted
unbiased compressor with positive-semidefinite variance matrix
$\Omega \in M_{\iota \times \iota}(\mathbb{R})$ with respect to a measure $\mu$ on $\Xi$ if
$\Omega \succeq 0$, $C(\cdot, x) \in L^2(\mu)$, $\int C(\xi, x)\,d\mu(\xi) = x$, and
$\int \|(I + \Omega)^{-1} C(\xi, x)\|^2\,d\mu(\xi) \le \|x\|_{(I + \Omega)^{-1}}^2$
for every $x \in \mathbb{R}^\iota$. -/
@[expose] def IsMatrixUnbiasedCompressor
    (C : Ξ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (μ : Measure Ξ) (Ω : Matrix ι ι ℝ) : Prop :=
  Ω.PosSemidef ∧ (∀ x, MemLp (fun ξ ↦ C ξ x) 2 μ) ∧ (∀ x, ∫ ξ, C ξ x ∂μ = x) ∧
    (∀ x, ∫ ξ, ‖(1 + Ω)⁻¹.toEuclideanLin (C ξ x)‖ ^ 2 ∂μ ≤
      Matrix.weightedNorm (1 + Ω)⁻¹ x ^ 2)

/-- Definitional unfolding of `Optimization.IsMatrixUnbiasedCompressor`. -/
theorem isMatrixUnbiasedCompressor_def
    (C : Ξ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (μ : Measure Ξ) (Ω : Matrix ι ι ℝ) :
    IsMatrixUnbiasedCompressor C μ Ω =
      (Ω.PosSemidef ∧ (∀ x, MemLp (fun ξ ↦ C ξ x) 2 μ) ∧ (∀ x, ∫ ξ, C ξ x ∂μ = x) ∧
        (∀ x, ∫ ξ, ‖(1 + Ω)⁻¹.toEuclideanLin (C ξ x)‖ ^ 2 ∂μ ≤
          Matrix.weightedNorm (1 + Ω)⁻¹ x ^ 2)) := rfl

/-- Characterization of `Optimization.IsMatrixUnbiasedCompressor`. -/
theorem isMatrixUnbiasedCompressor_iff
    {C : Ξ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {μ : Measure Ξ} {Ω : Matrix ι ι ℝ} :
    IsMatrixUnbiasedCompressor C μ Ω ↔
      Ω.PosSemidef ∧ (∀ x, MemLp (fun ξ ↦ C ξ x) 2 μ) ∧ (∀ x, ∫ ξ, C ξ x ∂μ = x) ∧
        (∀ x, ∫ ξ, ‖(1 + Ω)⁻¹.toEuclideanLin (C ξ x)‖ ^ 2 ∂μ ≤
          Matrix.weightedNorm (1 + Ω)⁻¹ x ^ 2) := Iff.rfl

variable {C : Ξ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {μ : Measure Ξ} {Ω : Matrix ι ι ℝ}

/-- The variance matrix $\Omega$ of a matrix-weighted unbiased compressor is positive
semidefinite. -/
theorem IsMatrixUnbiasedCompressor.posSemidef
    (h : IsMatrixUnbiasedCompressor C μ Ω) : Ω.PosSemidef := h.1

/-- Every evaluation $x \mapsto C(\cdot, x)$ of a matrix-weighted unbiased compressor lies in
$L^2(\mu)$. -/
theorem IsMatrixUnbiasedCompressor.memLp_apply
    (h : IsMatrixUnbiasedCompressor C μ Ω) (x : EuclideanSpace ℝ ι) :
    MemLp (fun ξ ↦ C ξ x) 2 μ := h.2.1 x

/-- Every matrix-weighted unbiased compressor preserves expectation:
$\int C(\xi, x)\,d\mu(\xi) = x$. -/
theorem IsMatrixUnbiasedCompressor.integral_eq
    (h : IsMatrixUnbiasedCompressor C μ Ω) (x : EuclideanSpace ℝ ι) :
    ∫ ξ, C ξ x ∂μ = x := h.2.2.1 x

/-- Matrix-weighted second-moment bound:
$\int \|(I + \Omega)^{-1} C(\xi, x)\|^2\,d\mu(\xi) \le \|x\|_{(I + \Omega)^{-1}}^2$. -/
theorem IsMatrixUnbiasedCompressor.integral_norm_inv_add_sq_le
    (h : IsMatrixUnbiasedCompressor C μ Ω) (x : EuclideanSpace ℝ ι) :
    ∫ ξ, ‖(1 + Ω)⁻¹.toEuclideanLin (C ξ x)‖ ^ 2 ∂μ ≤
      Matrix.weightedNorm (1 + Ω)⁻¹ x ^ 2 := h.2.2.2 x

end MatrixUnbiasedDef

/-! ### Scalar equivalence, spectral bounds, and weighted error variance -/

section MatrixHelpers

private lemma posDef_one {ι : Type*} [Finite ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun v hv ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  simpa only [dotProduct, Matrix.one_mulVec, star_trivial, ← sq] using
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

private lemma posSemidef_diagonal {ι : Type*} [Finite ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  · simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
    exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hd i, sq_nonneg (v i)]

private lemma inv_one_add_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosSemidef) :
    (1 + Ω)⁻¹.PosSemidef ∧ (1 + Ω)⁻¹.IsHermitian ∧ (1 + Ω)⁻¹ * (1 + Ω) = 1 :=
  have h1Ω := posDef_one.add_posSemidef hΩ
  ⟨h1Ω.inv.posSemidef, h1Ω.inv.isHermitian,
    Matrix.nonsing_inv_mul (1 + Ω) ((Matrix.isUnit_iff_isUnit_det _).mp h1Ω.isUnit)⟩

end MatrixHelpers

section MatrixUnbiasedSpectral

variable {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι] [DecidableEq ι]
variable {C : Ξ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {μ : Measure Ξ} {Ω : Matrix ι ι ℝ}

private lemma integral_norm_sq_eq_of_unbiased {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {f : Ξ → H} {y : H} (hf : MemLp f 2 μ) (hint : ∫ ξ, f ξ ∂μ = y) :
    ∫ ξ, ‖f ξ‖ ^ 2 ∂μ = ‖y‖ ^ 2 + ∫ ξ, ‖f ξ - y‖ ^ 2 ∂μ := by
  have hsub_mem : MemLp (fun ξ ↦ f ξ - y) 2 μ := hf.sub (memLp_const y)
  have hsub_int : Integrable (fun ξ ↦ f ξ - y) μ := hsub_mem.integrable one_le_two
  have hinner_zero : ∫ ξ, ⟪y, f ξ - y⟫_ℝ ∂μ = 0 := by
    rw [integral_inner hsub_int y, integral_sub (hf.integrable one_le_two) (integrable_const y),
      hint, integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
  simp_rw [fun ξ ↦ show ‖f ξ‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, f ξ - y⟫_ℝ + ‖f ξ - y‖ ^ 2 by
    have h := norm_add_sq_real y (f ξ - y); rwa [add_sub_cancel] at h]
  rw [integral_add (f := fun ξ ↦ ‖y‖ ^ 2 + 2 * ⟪y, f ξ - y⟫_ℝ) (g := fun ξ ↦ ‖f ξ - y‖ ^ 2)
      ((integrable_const (‖y‖ ^ 2)).add ((hsub_int.const_inner y).const_mul 2))
      ((memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem),
    integral_add (integrable_const (‖y‖ ^ 2)) ((hsub_int.const_inner y).const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul, hinner_zero, mul_zero, add_zero]

private lemma smul_one_toEuclideanLin (c : ℝ) (y : EuclideanSpace ℝ ι) :
    (c • (1 : Matrix ι ι ℝ)).toEuclideanLin y = c • y := by
  ext i; simp [Matrix.toEuclideanLin]

private lemma weightedNorm_smul_one_sq {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm (c • (1 : Matrix ι ι ℝ)) x ^ 2 = c * ‖x‖ ^ 2 := by
  rw [Matrix.weightedNorm_def, smul_one_toEuclideanLin, inner_smul_right,
    real_inner_self_eq_norm_sq, Real.sq_sqrt (mul_nonneg hc (sq_nonneg ‖x‖))]

private lemma inv_one_add_smul_one {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • (1 : Matrix ι ι ℝ))⁻¹ = (1 + α)⁻¹ • (1 : Matrix ι ι ℝ) := by
  have h1α : 1 + α ≠ 0 := by linarith
  rw [show 1 + α • (1 : Matrix ι ι ℝ) = (1 + α) • (1 : Matrix ι ι ℝ) by rw [add_smul, one_smul]]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ h1α, one_smul]

/-- Equivalence between matrix-weighted unbiased compression with isotropic variance matrix
$\Omega = \alpha I$ and standard scalar unbiased $\alpha$-compression on a probability space. -/
theorem isMatrixUnbiasedCompressor_smul_one_iff [IsProbabilityMeasure μ] {α : ℝ} :
    IsMatrixUnbiasedCompressor C μ (α • (1 : Matrix ι ι ℝ)) ↔
      IsUnbiasedCompressor C μ α := by
  by_cases hne : Nonempty ι
  · have hnt : Nontrivial (EuclideanSpace ℝ ι) := by
      obtain ⟨i₀⟩ := hne
      exact ⟨⟨EuclideanSpace.single i₀ 1, 0, fun h ↦ by
        simpa using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h⟩⟩
    have hpsd_iff : (α • (1 : Matrix ι ι ℝ)).PosSemidef ↔ 0 ≤ α := by
      refine ⟨fun h ↦ ?_, fun hα ↦ ?_⟩
      · obtain ⟨i₀⟩ := hne; simpa using (h.diag_nonneg : 0 ≤ (α • (1 : Matrix ι ι ℝ)) i₀ i₀)
      · rw [show α • (1 : Matrix ι ι ℝ) = Matrix.diagonal fun _ : ι ↦ α by
          ext i j; by_cases hij : i = j <;> simp [hij]]
        exact posSemidef_diagonal fun _ ↦ hα
    have h_lhs (hα : 0 ≤ α) (hmem : ∀ x, MemLp (fun ξ ↦ C ξ x) 2 μ)
        (hint : ∀ x, ∫ ξ, C ξ x ∂μ = x) (x : EuclideanSpace ℝ ι) :
        ∫ ξ, ‖((1 + α)⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin (C ξ x)‖ ^ 2 ∂μ =
          ((1 + α)⁻¹) ^ 2 * (‖x‖ ^ 2 + ∫ ξ, ‖C ξ x - x‖ ^ 2 ∂μ) := by
      have h1α : 0 < 1 + α := by linarith
      simp_rw [smul_one_toEuclideanLin, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr h1α.le), mul_pow]
      rw [integral_const_mul, integral_norm_sq_eq_of_unbiased (hmem x) (hint x)]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hα : 0 ≤ α := hpsd_iff.mp h.posSemidef
      have h1α : 0 < 1 + α := by linarith
      refine ⟨h.memLp_apply, h.integral_eq, fun x ↦ ?_⟩
      have hbound := h.integral_norm_inv_add_sq_le x
      rw [inv_one_add_smul_one hα, h_lhs hα h.memLp_apply h.integral_eq x,
        weightedNorm_smul_one_sq (inv_nonneg.mpr h1α.le) x] at hbound
      have hmul := mul_le_mul_of_nonneg_left hbound (sq_pos_of_pos h1α).le
      rw [show (1 + α) ^ 2 * (((1 + α)⁻¹) ^ 2 * (‖x‖ ^ 2 + ∫ ξ, ‖C ξ x - x‖ ^ 2 ∂μ)) =
          ‖x‖ ^ 2 + ∫ ξ, ‖C ξ x - x‖ ^ 2 ∂μ by field_simp [h1α.ne'],
        show (1 + α) ^ 2 * ((1 + α)⁻¹ * ‖x‖ ^ 2) = (1 + α) * ‖x‖ ^ 2 by
          field_simp [h1α.ne']] at hmul
      linarith
    · have hα : 0 ≤ α := h.nonneg
      have h1α : 0 < 1 + α := by linarith
      refine ⟨hpsd_iff.mpr hα, h.memLp_apply, h.integral_eq, fun x ↦ ?_⟩
      rw [inv_one_add_smul_one hα, h_lhs hα h.memLp_apply h.integral_eq x,
        weightedNorm_smul_one_sq (inv_nonneg.mpr h1α.le) x]
      have hvar : ‖x‖ ^ 2 + ∫ ξ, ‖C ξ x - x‖ ^ 2 ∂μ ≤ (1 + α) * ‖x‖ ^ 2 := by
        linarith [h.integral_norm_sub_sq_le x]
      calc ((1 + α)⁻¹) ^ 2 * (‖x‖ ^ 2 + ∫ ξ, ‖C ξ x - x‖ ^ 2 ∂μ)
          ≤ ((1 + α)⁻¹) ^ 2 * ((1 + α) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
        _ = (1 + α)⁻¹ * ‖x‖ ^ 2 := by field_simp [h1α.ne']
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    have hsub : Subsingleton (EuclideanSpace ℝ ι) := ⟨fun x y ↦ by ext i; exact isEmptyElim i⟩
    have hpsd : (α • (1 : Matrix ι ι ℝ)).PosSemidef := by
      rw [show α • (1 : Matrix ι ι ℝ) = Matrix.diagonal fun _ : ι ↦ α by
        ext i; exact isEmptyElim i]
      exact posSemidef_diagonal fun i ↦ isEmptyElim i
    refine ⟨fun h ↦ ⟨h.memLp_apply, h.integral_eq, fun x ↦ by
        simp [Subsingleton.elim x 0, fun ξ ↦ Subsingleton.elim (C ξ 0) 0]⟩,
      fun h ↦ ⟨hpsd, h.memLp_apply, h.integral_eq, fun x ↦ by
        simp [Subsingleton.elim x 0, fun ξ ↦ Subsingleton.elim (C ξ 0) 0]⟩⟩

/-- Spectral comparison bound for matrix-weighted unbiased compression: if
$0 \le \lambda_{\min} \le \lambda_i(\Omega) \le \lambda_{\max}$ for every eigenvalue of $\Omega$,
then $C$ is a scalar unbiased $\alpha$-compressor with
$\alpha = \frac{(1 + \lambda_{\max})^2}{1 + \lambda_{\min}} - 1$. -/
theorem IsMatrixUnbiasedCompressor.isUnbiasedCompressor_of_eigenvalues₀_bounds
    [IsProbabilityMeasure μ] (hC : IsMatrixUnbiasedCompressor C μ Ω)
    {lmin lmax : ℝ} (hlmin0 : 0 ≤ lmin)
    (hlmin : ∀ i : Fin (Fintype.card ι), lmin ≤ hC.posSemidef.isHermitian.eigenvalues₀ i)
    (hlmax : ∀ i : Fin (Fintype.card ι), hC.posSemidef.isHermitian.eigenvalues₀ i ≤ lmax) :
    IsUnbiasedCompressor C μ ((1 + lmax) ^ 2 / (1 + lmin) - 1) := by
  by_cases hne : Nonempty ι
  · let hHerm := hC.posSemidef.isHermitian
    let b := hHerm.eigenvectorBasis
    let e : Fin (Fintype.card ι) ≃ ι :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have heig_j : ∀ j : ι, lmin ≤ hHerm.eigenvalues j ∧ hHerm.eigenvalues j ≤ lmax := by
      intro j
      have happly := hHerm.eigenvalues_apply_equivOfCardEq (e.symm j)
      rw [e.apply_symm_apply] at happly; rw [happly]; exact ⟨hlmin _, hlmax _⟩
    obtain ⟨hB_psd, hB_herm, hB_mul⟩ := inv_one_add_props hC.posSemidef
    have hbound_raw := hC.integral_norm_inv_add_sq_le
    set B : Matrix ι ι ℝ := (1 + Ω)⁻¹
    clear_value B
    have hinv_b : ∀ j : ι, B.toEuclideanLin (b j) = (1 + hHerm.eigenvalues j)⁻¹ • b j := by
      intro j
      have hj_pos : 0 < 1 + hHerm.eigenvalues j := by linarith [(heig_j j).1]
      have hlin_b : (1 + Ω).toEuclideanLin (b j) = (1 + hHerm.eigenvalues j) • b j := by
        ext i
        have hmv : (Ω *ᵥ (b j).ofLp) i = hHerm.eigenvalues j * (b j).ofLp i := by
          simpa only [Pi.smul_apply, smul_eq_mul] using
            congrFun (hHerm.mulVec_eigenvectorBasis j) i
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec,
          Matrix.one_mulVec, Pi.add_apply, hmv, PiLp.smul_apply, smul_eq_mul]
        ring
      have h1 : B.toEuclideanLin ((1 + Ω).toEuclideanLin (b j)) = b j := by
        rw [← Matrix.mul_toEuclideanLin_apply, hB_mul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
          LinearMap.id_apply]
      rw [hlin_b, map_smul] at h1
      calc B.toEuclideanLin (b j)
          = (1 + hHerm.eigenvalues j)⁻¹ •
              ((1 + hHerm.eigenvalues j) • B.toEuclideanLin (b j)) := by
            rw [smul_smul, inv_mul_cancel₀ hj_pos.ne', one_smul]
        _ = (1 + hHerm.eigenvalues j)⁻¹ • b j := by rw [h1]
    have hrepr_inv : ∀ (y : EuclideanSpace ℝ ι) (j : ι),
        b.repr (B.toEuclideanLin y) j = (1 + hHerm.eigenvalues j)⁻¹ * b.repr y j := by
      intro y j
      rw [b.repr_apply_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
        ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hB_herm.eq,
        Matrix.toEuclideanCLM_apply (𝕜 := ℝ), hinv_b j, inner_smul_left, RCLike.conj_to_real,
        b.repr_apply_apply]
    have hnorm_sq_repr : ∀ w : EuclideanSpace ℝ ι, ‖w‖ ^ 2 = ∑ j : ι, (b.repr w j) ^ 2 := by
      intro w
      rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hlmax_pos : 0 < 1 + lmax := by
      obtain ⟨j₀⟩ := hne; linarith [(heig_j j₀).1, (heig_j j₀).2]
    have hlmin_pos : 0 < 1 + lmin := by linarith
    have hlower : ∀ y : EuclideanSpace ℝ ι,
        ((1 + lmax)⁻¹) ^ 2 * ‖y‖ ^ 2 ≤ ‖B.toEuclideanLin y‖ ^ 2 := by
      intro y
      rw [hnorm_sq_repr y, hnorm_sq_repr (B.toEuclideanLin y), Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hrepr_inv y j, mul_pow]
      have hj_pos : 0 < 1 + hHerm.eigenvalues j := by linarith [(heig_j j).1]
      have hinv_le : (1 + lmax)⁻¹ ≤ (1 + hHerm.eigenvalues j)⁻¹ :=
        inv_anti₀ hj_pos (by linarith [(heig_j j).2])
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr hlmax_pos.le) hinv_le 2) (sq_nonneg _)
    have hupper : ∀ x : EuclideanSpace ℝ ι,
        Matrix.weightedNorm B x ^ 2 ≤ (1 + lmin)⁻¹ * ‖x‖ ^ 2 := by
      intro x
      rw [Matrix.weightedNorm_sq_of_posSemidef hB_psd,
        ← b.repr.inner_map_map x (B.toEuclideanLin x), PiLp.inner_apply,
        hnorm_sq_repr x, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hrepr_inv x j, RCLike.inner_apply, conj_trivial]
      have hinv_le : (1 + hHerm.eigenvalues j)⁻¹ ≤ (1 + lmin)⁻¹ :=
        inv_anti₀ hlmin_pos (by linarith [(heig_j j).1])
      calc (1 + hHerm.eigenvalues j)⁻¹ * b.repr x j * b.repr x j
          = (1 + hHerm.eigenvalues j)⁻¹ * (b.repr x j) ^ 2 := by ring
        _ ≤ (1 + lmin)⁻¹ * (b.repr x j) ^ 2 := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    refine ⟨hC.memLp_apply, hC.integral_eq, fun x ↦ ?_⟩
    have hint_sq : Integrable (fun ξ ↦ ‖C ξ x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hC.memLp_apply x).aestronglyMeasurable).mp
        (hC.memLp_apply x)
    have hint_inv_sq : Integrable (fun ξ ↦ ‖B.toEuclideanLin (C ξ x)‖ ^ 2) μ := by
      let L := Matrix.toEuclideanCLM (𝕜 := ℝ) B
      have hmem : MemLp (fun ξ ↦ L (C ξ x)) 2 μ :=
        (hC.memLp_apply x).of_le_mul
          (L.continuous.comp_aestronglyMeasurable (hC.memLp_apply x).aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ L.le_opNorm (C ξ x))
      simpa only [L, Matrix.toEuclideanCLM_apply (𝕜 := ℝ)] using
        (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have hint_le : ((1 + lmax)⁻¹) ^ 2 * ∫ ξ, ‖C ξ x‖ ^ 2 ∂μ ≤ (1 + lmin)⁻¹ * ‖x‖ ^ 2 := by
      rw [← integral_const_mul]
      exact (integral_mono (hint_sq.const_mul _) hint_inv_sq fun ξ ↦ hlower (C ξ x)).trans
        ((hbound_raw x).trans (hupper x))
    have hmul := mul_le_mul_of_nonneg_left hint_le (sq_pos_of_pos hlmax_pos).le
    rw [show (1 + lmax) ^ 2 * (((1 + lmax)⁻¹) ^ 2 * ∫ ξ, ‖C ξ x‖ ^ 2 ∂μ) =
        ∫ ξ, ‖C ξ x‖ ^ 2 ∂μ by field_simp [hlmax_pos.ne'],
      integral_norm_sq_eq_of_unbiased (hC.memLp_apply x) (hC.integral_eq x)] at hmul
    have hrhs : (1 + lmax) ^ 2 * ((1 + lmin)⁻¹ * ‖x‖ ^ 2) - ‖x‖ ^ 2 =
        ((1 + lmax) ^ 2 / (1 + lmin) - 1) * ‖x‖ ^ 2 := by rw [div_eq_mul_inv]; ring
    linarith
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    have hsub : Subsingleton (EuclideanSpace ℝ ι) := ⟨fun x y ↦ by ext i; exact isEmptyElim i⟩
    exact ⟨hC.memLp_apply, hC.integral_eq, fun x ↦ by
      simp [Subsingleton.elim x 0, fun ξ ↦ Subsingleton.elim (C ξ 0) 0]⟩

/-- Eigenvalue reduction for matrix-weighted unbiased compression on a nonempty finite index
type with $\lambda_{\max}(\Omega) = \lambda_0(\Omega)$ and
$\lambda_{\min}(\Omega) = \lambda_{|\iota|-1}(\Omega)$. -/
theorem IsMatrixUnbiasedCompressor.isUnbiasedCompressor_eigenvalues₀
    [IsProbabilityMeasure μ] [Nonempty ι] (hC : IsMatrixUnbiasedCompressor C μ Ω) :
    IsUnbiasedCompressor C μ
      ((1 + hC.posSemidef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 /
        (1 + hC.posSemidef.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩) - 1) :=
  hC.isUnbiasedCompressor_of_eigenvalues₀_bounds
    (hC.posSemidef.eigenvalues₀_nonneg _)
    (fun i ↦ hC.posSemidef.isHermitian.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.2))
    (fun i ↦ hC.posSemidef.isHermitian.eigenvalues₀_antitone (Nat.zero_le (i : ℕ)))

/-- Matrix-weighted compression error variance bound:
$\int \|(I + \Omega)^{-1}(C(\xi, x) - x)\|^2\,d\mu(\xi) \le
\|x\|_{(I + \Omega)^{-1}\Omega(I + \Omega)^{-1}}^2$. -/
theorem IsMatrixUnbiasedCompressor.integral_norm_inv_add_sub_sq_le
    [IsProbabilityMeasure μ] (hC : IsMatrixUnbiasedCompressor C μ Ω)
    (x : EuclideanSpace ℝ ι) :
    ∫ ξ, ‖(1 + Ω)⁻¹.toEuclideanLin (C ξ x - x)‖ ^ 2 ∂μ ≤
      Matrix.weightedNorm ((1 + Ω)⁻¹ * Ω * (1 + Ω)⁻¹) x ^ 2 := by
  obtain ⟨hB_psd, hB_herm, hB_mul⟩ := inv_one_add_props hC.posSemidef
  have hbound_raw := hC.integral_norm_inv_add_sq_le x
  set B : Matrix ι ι ℝ := (1 + Ω)⁻¹
  clear_value B
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hmem' : MemLp (fun ξ ↦ B.toEuclideanLin (C ξ x)) 2 μ := by
    have hmemL : MemLp (fun ξ ↦ L (C ξ x)) 2 μ :=
      (hC.memLp_apply x).of_le_mul
        (L.continuous.comp_aestronglyMeasurable (hC.memLp_apply x).aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ L.le_opNorm (C ξ x))
    simpa only [L, Matrix.toEuclideanCLM_apply (𝕜 := ℝ)] using hmemL
  have hint' : ∫ ξ, B.toEuclideanLin (C ξ x) ∂μ = B.toEuclideanLin x := by
    have hcomm := ContinuousLinearMap.integral_comp_comm L
      ((hC.memLp_apply x).integrable one_le_two)
    simpa only [L, Matrix.toEuclideanCLM_apply (𝕜 := ℝ), hC.integral_eq x] using hcomm
  have hpyth := integral_norm_sq_eq_of_unbiased hmem' hint'
  simp_rw [← map_sub] at hpyth
  have hpsd_sand : (B * Ω * B).PosSemidef := by
    simpa only [hB_herm.eq] using hC.posSemidef.conjTranspose_mul_mul_same B
  have hmat_id : B * Ω * B = B - B * B := by
    have h1 : B * (1 + Ω) * B = B := by rw [hB_mul, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul] at h1
    exact eq_sub_of_add_eq' h1
  have hnorm_inv : ‖B.toEuclideanLin x‖ ^ 2 = ⟪x, (B * B).toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
      ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM, hB_herm.eq,
      Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
      ← Matrix.mul_toEuclideanLin_apply]
  rw [Matrix.weightedNorm_sq_of_posSemidef hpsd_sand, hmat_id, map_sub,
    LinearMap.sub_apply, inner_sub_right, ← Matrix.weightedNorm_sq_of_posSemidef hB_psd,
    ← hnorm_inv]
  linarith

end MatrixUnbiasedSpectral

/-! ### Bernoulli and coordinatewise diagonal Bernoulli compressors -/

section BernoulliCompressors

/-- The Bernoulli probability measure on `Bool` with success probability $p \in [0, 1]$,
assigning mass $p$ to `true` and $1 - p$ to `false`. -/
@[expose] noncomputable def bernoulliMeasureBool (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) :
    Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Definitional unfolding of `Optimization.bernoulliMeasureBool`. -/
theorem bernoulliMeasureBool_def (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliMeasureBool p hp₀ hp₁ =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := rfl

/-- `Optimization.bernoulliMeasureBool` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliMeasureBool (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasureBool p hp₀ hp₁) := by
  constructor
  simp only [bernoulliMeasureBool_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel, ENNReal.ofReal_one]

/-- Integration against `Optimization.bernoulliMeasureBool` takes the $p$-weighted convex
combination of the values at `true` and `false`. -/
@[simp, grind =]
theorem integral_bernoulliMeasureBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (f : Bool → E) :
    ∫ b, f b ∂bernoulliMeasureBool p hp₀ hp₁ = p • f true + (1 - p) • f false := by
  have hint_dirac (w : ℝ) (b : Bool) : Integrable f (ENNReal.ofReal w • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [bernoulliMeasureBool_def, integral_add_measure (hint_dirac p true) (hint_dirac (1 - p) false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]

/-- Bernoulli sparsification compressor on `Bool` with parameter $p$: returns $p^{-1} u$ when
`b = true` and $0$ when `b = false`. -/
@[expose] noncomputable def bernoulliCompressor {H : Type*} [Zero H] [SMul ℝ H]
    (p : ℝ) (b : Bool) (u : H) : H := if b then p⁻¹ • u else 0

/-- Definitional unfolding of `Optimization.bernoulliCompressor`. -/
theorem bernoulliCompressor_def {H : Type*} [Zero H] [SMul ℝ H] (p : ℝ) (b : Bool) (u : H) :
    bernoulliCompressor p b u = if b then p⁻¹ • u else 0 := rfl

/-- Evaluating `Optimization.bernoulliCompressor` at `true` gives $p^{-1} u$. -/
@[simp, grind =]
theorem bernoulliCompressor_true {H : Type*} [Zero H] [SMul ℝ H] (p : ℝ) (u : H) :
    bernoulliCompressor p true u = p⁻¹ • u := rfl

/-- Evaluating `Optimization.bernoulliCompressor` at `false` gives $0$. -/
@[simp, grind =]
theorem bernoulliCompressor_false {H : Type*} [Zero H] [SMul ℝ H] (p : ℝ) (u : H) :
    bernoulliCompressor p false u = 0 := rfl

/-- For $p \in (0, 1]$, `Optimization.bernoulliCompressor` is an unbiased compressor under
`Optimization.bernoulliMeasureBool` with variance parameter $\alpha = p^{-1} - 1$. -/
theorem isUnbiasedCompressor_bernoulliCompressor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) :
    IsUnbiasedCompressor (bernoulliCompressor (H := H) p)
      (bernoulliMeasureBool p hp.le hp₁) (p⁻¹ - 1) := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
      (p⁻¹ * ‖u‖) (ae_of_all _ fun b ↦ ?_)
    cases b
    · simp [mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg u)]
    · simp [norm_smul, abs_of_pos hp]
  · rw [integral_bernoulliMeasureBool]; simp [smul_smul, mul_inv_cancel₀ hp.ne']
  · rw [integral_bernoulliMeasureBool]
    simp only [bernoulliCompressor_true, bernoulliCompressor_false, zero_sub, norm_neg,
      smul_eq_mul]
    rw [show p⁻¹ • u - u = (p⁻¹ - 1) • u by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hcoeff : p * ((p⁻¹ - 1) ^ 2 * ‖u‖ ^ 2) + (1 - p) * ‖u‖ ^ 2 = (p⁻¹ - 1) * ‖u‖ ^ 2 := by
      field_simp [hp.ne']; ring
    exact hcoeff.le

/-- Coordinatewise diagonal Bernoulli sparsification compressor on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def diagBernoulliCompressor {ι : Type*} (p : ι → ℝ) (b : ι → Bool)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ if b i then (p i)⁻¹ * x.ofLp i else 0

/-- Definitional unfolding of `Optimization.diagBernoulliCompressor`. -/
theorem diagBernoulliCompressor_def {ι : Type*} (p : ι → ℝ) (b : ι → Bool)
    (x : EuclideanSpace ℝ ι) :
    diagBernoulliCompressor p b x =
      WithLp.toLp 2 fun i ↦ if b i then (p i)⁻¹ * x.ofLp i else 0 := rfl

/-- Coordinate evaluation of `Optimization.diagBernoulliCompressor`. -/
@[simp, grind =]
theorem diagBernoulliCompressor_ofLp {ι : Type*} (p : ι → ℝ) (b : ι → Bool)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    (diagBernoulliCompressor p b x).ofLp i = if b i then (p i)⁻¹ * x.ofLp i else 0 := rfl

private lemma integral_eval_pi_bool {ι : Type*} [Fintype ι] (μ_i : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ_i i)] (i : ι) (g : Bool → ℝ) :
    ∫ b : ι → Bool, g (b i) ∂Measure.pi μ_i = ∫ bi : Bool, g bi ∂μ_i i := by
  rw [← (measurePreserving_eval μ_i i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable]

/-- For coordinate probabilities $p_i \in (0, 1]$, `Optimization.diagBernoulliCompressor` is a
matrix-weighted unbiased compressor under $\bigotimes_{i \in \iota} \mathrm{Bernoulli}(p_i)$
with diagonal variance matrix $\Omega = \mathrm{diag}(p_i^{-1} - 1)$. -/
theorem isMatrixUnbiasedCompressor_diagBernoulliCompressor {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp₁ : ∀ i, p i ≤ 1) :
    IsMatrixUnbiasedCompressor (diagBernoulliCompressor p)
      (Measure.pi fun i ↦ bernoulliMeasureBool (p i) (hp i).le (hp₁ i))
      (Matrix.diagonal fun i ↦ (p i)⁻¹ - 1) := by
  let μ_i : ι → Measure Bool := fun i ↦ bernoulliMeasureBool (p i) (hp i).le (hp₁ i)
  let μ : Measure (ι → Bool) := Measure.pi μ_i
  let Ω : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (p i)⁻¹ - 1
  have hΩ : Ω.PosSemidef := posSemidef_diagonal fun i ↦
    sub_nonneg.mpr ((one_le_inv₀ (hp i)).mpr (hp₁ i))
  have hinvΩ : (1 + Ω)⁻¹ = Matrix.diagonal p := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Ω, Matrix.mul_apply, Matrix.diagonal_apply, inv_mul_cancel₀ (hp _).ne']
    · simp [Ω, Matrix.mul_apply, Matrix.diagonal_apply, hij]
  refine ⟨hΩ, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
      (∑ b : ι → Bool, ‖diagBernoulliCompressor p b x‖) (ae_of_all _ fun b ↦ ?_)
    exact Finset.single_le_sum (f := fun b' : ι → Bool ↦ ‖diagBernoulliCompressor p b' x‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)
  · ext i
    have hcomm := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i)
      (Integrable.of_finite (μ := μ) (f := fun b ↦ diagBernoulliCompressor p b x))
    rw [show (∫ b, diagBernoulliCompressor p b x ∂μ).ofLp i =
      ∫ b, (diagBernoulliCompressor p b x).ofLp i ∂μ from hcomm.symm]
    simp_rw [diagBernoulliCompressor_ofLp]
    rw [integral_eval_pi_bool μ_i i fun bi ↦ if bi then (p i)⁻¹ * x.ofLp i else 0]
    simp [μ_i, ← mul_assoc, mul_inv_cancel₀ (hp i).ne']
  · rw [hinvΩ]
    have hnorm_sq : ∀ b : ι → Bool,
        ‖(Matrix.diagonal p).toEuclideanLin (diagBernoulliCompressor p b x)‖ ^ 2 =
          ∑ i : ι, (if b i then x.ofLp i ^ 2 else 0) := by
      intro b
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : ((Matrix.diagonal p).toEuclideanLin (diagBernoulliCompressor p b x)).ofLp i =
          if b i then x.ofLp i else 0 := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
          diagBernoulliCompressor_ofLp]
        cases b i <;> simp [← mul_assoc, mul_inv_cancel₀ (hp i).ne']
      rw [hcoord, Real.norm_eq_abs, sq_abs]; cases b i <;> simp
    simp_rw [hnorm_sq]
    rw [show ∫ b, (∑ i : ι, (if b i then x.ofLp i ^ 2 else 0)) ∂μ =
        ∑ i : ι, ∫ b, (if b i then x.ofLp i ^ 2 else 0) ∂μ from
      Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        rw [integral_add Integrable.of_finite Integrable.of_finite, ih]]
    simp_rw [fun i ↦ show ∫ b, (if b i then x.ofLp i ^ 2 else 0) ∂μ = p i * x.ofLp i ^ 2 by
      rw [integral_eval_pi_bool μ_i i fun bi ↦ if bi then x.ofLp i ^ 2 else 0]; simp [μ_i]]
    rw [Matrix.weightedNorm_sq_of_posSemidef (posSemidef_diagonal fun i ↦ (hp i).le),
      PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (x.ofLp i)]
end BernoulliCompressors

end Optimization
