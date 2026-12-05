module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gamma
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Goodman's Complex Wishart Distributions and Complex Channel Correlation

Layer 3 library for Goodman's complex Wishart family and complex channel correlation:
complex multivariate Gamma, general $p \times p$ scaled complex Wishart density, $2 \times 2$
Hermitian cone and correlation-parametrized covariance, $2 \times 2$ unscaled/scaled complex
Wishart densities and measures (Schur-complement normalization and matrix first moments), and
complex channel correlation bridging to `TauCeti.Probability.properComplexGaussianMeasure`.

## Main declarations
- `ProbabilityTheory.complexMultivariateGamma`, `ProbabilityTheory.scaledComplexWishartPDFReal`,
  `ProbabilityTheory.hermitianFin2`, `ProbabilityTheory.IsComplexPosDef2`,
  `ProbabilityTheory.complexPosDefCone2`, `ProbabilityTheory.corrCovMatrix2`,
  `ProbabilityTheory.complexWishart2PDFReal`, `ProbabilityTheory.scaledComplexWishart2PDFReal`,
  `ProbabilityTheory.complexWishart2Measure`, `ProbabilityTheory.scaledComplexWishart2Measure`,
  `ProbabilityTheory.integral_hermitianFin2_scaledComplexWishart2Measure`,
  `ProbabilityTheory.complexCorr`,
  `ProbabilityTheory.complexCorr_properComplexGaussianMeasure_corrCovMatrix2`.
-/

@[expose] public section

namespace Matrix.Norms.Elementwise
/-- Elementwise-norm `ESeminormedAddCommMonoid` instance on `Matrix`. -/
@[instance_reducible]
scoped instance instESeminormedAddCommMonoid {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : ESeminormedAddCommMonoid (Matrix m n α) :=
  @SeminormedAddCommGroup.toESeminormedAddCommMonoid (Matrix m n α) Matrix.seminormedAddCommGroup
end Matrix.Norms.Elementwise

namespace ProbabilityTheory

open Matrix MeasureTheory Real
open scoped BigOperators ComplexOrder ENNReal

/-! ### Section 1: Complex Multivariate Gamma Function -/

/-- Complex multivariate Gamma $\Gamma_p^{\mathbb{C}}(L) = \pi^{p(p-1)/2}\prod_{i<p}\Gamma(L-i)$. -/
noncomputable def complexMultivariateGamma (p : ℕ) (L : ℝ) : ℝ :=
  π ^ (p * (p - 1) / 2) * ∏ i : Fin p, Gamma (L - (i : ℝ))

lemma complexMultivariateGamma_def (p : ℕ) (L : ℝ) :
    complexMultivariateGamma p L = π ^ (p * (p - 1) / 2) * ∏ i : Fin p, Gamma (L - (i : ℝ)) := rfl

@[simp] lemma complexMultivariateGamma_zero (L : ℝ) : complexMultivariateGamma 0 L = 1 := by
  simp [complexMultivariateGamma_def]

@[simp] lemma complexMultivariateGamma_one (L : ℝ) : complexMultivariateGamma 1 L = Gamma L := by
  simp [complexMultivariateGamma_def]

@[simp] lemma complexMultivariateGamma_two (L : ℝ) :
    complexMultivariateGamma 2 L = π * Gamma L * Gamma (L - 1) := by
  rw [complexMultivariateGamma_def, Fin.prod_univ_two]; norm_num; ring

/-- Recursion $\Gamma_{p+1}^{\mathbb{C}}(L) = \pi^p \Gamma(L - p) \Gamma_p^{\mathbb{C}}(L)$. -/
theorem complexMultivariateGamma_succ (p : ℕ) (L : ℝ) :
    complexMultivariateGamma (p + 1) L =
      π ^ p * Gamma (L - (p : ℝ)) * complexMultivariateGamma p L := by
  rw [complexMultivariateGamma_def, complexMultivariateGamma_def, Fin.prod_univ_castSucc]
  have hexp : (p + 1) * p / 2 = p * (p - 1) / 2 + p := by
    cases p with
    | zero => norm_num
    | succ k => rw [Nat.add_sub_cancel, show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
  simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, hexp, pow_add]; ring

/-- Positivity of $\Gamma_p^{\mathbb{C}}(L)$ for $L > p - 1$. -/
theorem complexMultivariateGamma_pos {p : ℕ} {L : ℝ} (hL : (p : ℝ) - 1 < L) :
    0 < complexMultivariateGamma p L :=
  mul_pos (pow_pos pi_pos _) (Finset.prod_pos fun i _ ↦ Gamma_pos_of_pos <| by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
    linarith)

/-- Nonvanishing of $\Gamma_p^{\mathbb{C}}(L)$ for $L > p - 1$. -/
theorem complexMultivariateGamma_ne_zero {p : ℕ} {L : ℝ} (hL : (p : ℝ) - 1 < L) :
    complexMultivariateGamma p L ≠ 0 := (complexMultivariateGamma_pos hL).ne'

/-! ### Section 2: General $p \times p$ Scaled Complex Wishart Density -/

private lemma re_det_pos_of_posDef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.PosDef) :
    0 < A.det.re := by
  rw [show A.det = ((∏ i : Fin p, hA.isHermitian.eigenvalues i : ℝ) : ℂ) by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]; rfl, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

/-- Goodman's $p \times p$ scaled complex Wishart density at scale `S` and look parameter `L`. -/
noncomputable def scaledComplexWishartPDFReal {p : ℕ} (L : ℝ)
    (S Z : Matrix (Fin p) (Fin p) ℂ) : ℝ :=
  Set.indicator {W : Matrix (Fin p) (Fin p) ℂ | (p : ℝ) - 1 < L ∧ S.PosDef ∧ W.PosDef}
    (fun W ↦ L ^ ((p : ℝ) * L) * W.det.re ^ (L - (p : ℝ)) /
      (S.det.re ^ L * complexMultivariateGamma p L) * exp (-L * (S⁻¹ * W).trace.re)) Z

lemma scaledComplexWishartPDFReal_def {p : ℕ} (L : ℝ) (S Z : Matrix (Fin p) (Fin p) ℂ) :
    scaledComplexWishartPDFReal L S Z =
      Set.indicator {W : Matrix (Fin p) (Fin p) ℂ | (p : ℝ) - 1 < L ∧ S.PosDef ∧ W.PosDef}
        (fun W ↦ L ^ ((p : ℝ) * L) * W.det.re ^ (L - (p : ℝ)) /
          (S.det.re ^ L * complexMultivariateGamma p L) * exp (-L * (S⁻¹ * W).trace.re)) Z := rfl

/-- Evaluation of `scaledComplexWishartPDFReal` on the valid positive-definite domain. -/
theorem scaledComplexWishartPDFReal_of_posDef {p : ℕ} {L : ℝ} (hL : (p : ℝ) - 1 < L)
    {S Z : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosDef) (hZ : Z.PosDef) :
    scaledComplexWishartPDFReal L S Z =
      L ^ ((p : ℝ) * L) * Z.det.re ^ (L - (p : ℝ)) /
        (S.det.re ^ L * complexMultivariateGamma p L) * exp (-L * (S⁻¹ * Z).trace.re) := by
  rw [scaledComplexWishartPDFReal_def]; apply Set.indicator_of_mem; exact ⟨hL, hS, hZ⟩

/-- Positivity of `scaledComplexWishartPDFReal` when $L > p - 1$ and $S, Z \succ 0$. -/
theorem scaledComplexWishartPDFReal_pos {p : ℕ} {L : ℝ} (hL : (p : ℝ) - 1 < L)
    {S Z : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosDef) (hZ : Z.PosDef) :
    0 < scaledComplexWishartPDFReal L S Z := by
  have hLp : 0 < L ^ ((p : ℝ) * L) := by
    cases p with
    | zero => simp
    | succ k => exact rpow_pos_of_pos (by push_cast at hL; linarith [Nat.cast_nonneg (α := ℝ) k]) _
  rw [scaledComplexWishartPDFReal_of_posDef hL hS hZ]
  have h1 := re_det_pos_of_posDef hZ; have h2 := re_det_pos_of_posDef hS
  have h3 := complexMultivariateGamma_pos hL; positivity

/-- Nonnegativity of `scaledComplexWishartPDFReal` everywhere. -/
theorem scaledComplexWishartPDFReal_nonneg {p : ℕ} (L : ℝ) (S Z : Matrix (Fin p) (Fin p) ℂ) :
    0 ≤ scaledComplexWishartPDFReal L S Z := by
  by_cases h : (p : ℝ) - 1 < L ∧ S.PosDef ∧ Z.PosDef
  · exact (scaledComplexWishartPDFReal_pos h.1 h.2.1 h.2.2).le
  · rw [scaledComplexWishartPDFReal_def, Set.indicator_of_notMem h]

/-! ### Section 3: $2 \times 2$ Hermitian Cone and Correlation-Parametrized Matrix -/

/-- $2 \times 2$ Hermitian matrix from diagonal `(x.1.1, x.1.2)` and off-diagonal `x.2`. -/
def hermitianFin2 (x : (ℝ × ℝ) × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (x.1.1 : ℂ) else x.2)
    else (if j = 0 then star x.2 else (x.1.2 : ℂ))

lemma hermitianFin2_def (x : (ℝ × ℝ) × ℂ) :
    hermitianFin2 x = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (x.1.1 : ℂ) else x.2)
      else (if j = 0 then star x.2 else (x.1.2 : ℂ)) := rfl

@[simp] lemma hermitianFin2_apply_zero_zero (x : (ℝ × ℝ) × ℂ) : hermitianFin2 x 0 0 = x.1.1 := rfl

@[simp] lemma hermitianFin2_apply_zero_one (x : (ℝ × ℝ) × ℂ) : hermitianFin2 x 0 1 = x.2 := rfl

@[simp] lemma hermitianFin2_apply_one_zero (x : (ℝ × ℝ) × ℂ) : hermitianFin2 x 1 0 = star x.2 := rfl

@[simp] lemma hermitianFin2_apply_one_one (x : (ℝ × ℝ) × ℂ) : hermitianFin2 x 1 1 = x.1.2 := rfl

/-- Sylvester positive-definiteness predicate on $2 \times 2$ Hermitian coordinates. -/
def IsComplexPosDef2 (x : (ℝ × ℝ) × ℂ) : Prop :=
  0 < x.1.1 ∧ 0 < x.1.2 ∧ ‖x.2‖ ^ 2 < x.1.1 * x.1.2

lemma isComplexPosDef2_def (x : (ℝ × ℝ) × ℂ) :
    IsComplexPosDef2 x ↔ 0 < x.1.1 ∧ 0 < x.1.2 ∧ ‖x.2‖ ^ 2 < x.1.1 * x.1.2 := Iff.rfl

/-- The open cone of positive-definite $2 \times 2$ Hermitian coordinates. -/
def complexPosDefCone2 : Set ((ℝ × ℝ) × ℂ) := {x | IsComplexPosDef2 x}

lemma complexPosDefCone2_def : complexPosDefCone2 = {x : (ℝ × ℝ) × ℂ | IsComplexPosDef2 x} := rfl

@[simp] lemma mem_complexPosDefCone2_iff (x : (ℝ × ℝ) × ℂ) :
    x ∈ complexPosDefCone2 ↔ IsComplexPosDef2 x := Iff.rfl

/-- Every matrix `hermitianFin2 x` is Hermitian. -/
theorem isHermitian_hermitianFin2 (x : (ℝ × ℝ) × ℂ) : (hermitianFin2 x).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- Every $2 \times 2$ Hermitian complex matrix is represented by `hermitianFin2`. -/
theorem eq_hermitianFin2_of_isHermitian {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    A = hermitianFin2 (((A 0 0).re, (A 1 1).re), A 0 1) := by
  have him : ∀ i : Fin 2, (A i i).im = 0 := fun i ↦ by
    have h := congr_arg Complex.im (congr_fun (congr_fun hA.eq i) i)
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h; linarith
  ext i j; fin_cases i <;> fin_cases j
  · exact Complex.ext rfl (by simp [him 0])
  · rfl
  · exact (by simpa using congr_fun (congr_fun hA.eq 1) 0 : star (A 0 1) = A 1 0).symm
  · exact Complex.ext rfl (by simp [him 1])

/-- Complex determinant of `hermitianFin2 x`. -/
theorem det_hermitianFin2 (x : (ℝ × ℝ) × ℂ) :
    (hermitianFin2 x).det = ((x.1.1 * x.1.2 - ‖x.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [hermitianFin2_apply_zero_zero, hermitianFin2_apply_one_one,
    hermitianFin2_apply_zero_one, hermitianFin2_apply_one_zero, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]; push_cast; ring

/-- Real part of the determinant of `hermitianFin2 x`. -/
theorem re_det_hermitianFin2 (x : (ℝ × ℝ) × ℂ) :
    (hermitianFin2 x).det.re = x.1.1 * x.1.2 - ‖x.2‖ ^ 2 := by
  rw [det_hermitianFin2, Complex.ofReal_re]

/-- Sylvester's criterion: `hermitianFin2 x` is positive definite iff `IsComplexPosDef2 x`. -/
theorem posDef_hermitianFin2_iff (x : (ℝ × ℝ) × ℂ) :
    (hermitianFin2 x).PosDef ↔ IsComplexPosDef2 x := by
  refine ⟨fun h ↦ ?_, fun ⟨hx1, hx2, hdet⟩ ↦ ?_⟩
  · have hd := re_det_pos_of_posDef h; rw [re_det_hermitianFin2] at hd
    exact ⟨by simpa using (Complex.pos_iff.mp (h.diag_pos (i := 0))).1,
      by simpa using (Complex.pos_iff.mp (h.diag_pos (i := 1))).1, by linarith⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_hermitianFin2 x) fun v hv ↦ ?_
    have hns : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
      rw [← Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show star v ⬝ᵥ (hermitianFin2 x *ᵥ v) =
        ((x.1.1 * ‖v 0 + (x.2 / (x.1.1 : ℂ)) * v 1‖ ^ 2 +
          (x.1.1 * x.1.2 - ‖x.2‖ ^ 2) / x.1.1 * ‖v 1‖ ^ 2 : ℝ) : ℂ) by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        hermitianFin2_apply_zero_zero, hermitianFin2_apply_zero_one, hermitianFin2_apply_one_zero,
        hermitianFin2_apply_one_one]; push_cast; rw [hns, hns, hns]
      simp only [star_add, star_mul', star_div₀, RCLike.star_def, Complex.conj_ofReal]
      field_simp [Complex.ofReal_ne_zero.mpr hx1.ne']; ring, Complex.pos_iff]
    refine ⟨?_, (Complex.ofReal_im _).symm⟩; rw [Complex.ofReal_re]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
      simp only [hv1, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero]; positivity
    · have h1 : 0 < ‖v 1‖ := norm_pos_iff.mpr hv1
      have h2 : 0 < x.1.1 * x.1.2 - ‖x.2‖ ^ 2 := by linarith
      positivity

/-- Continuity of `hermitianFin2`. -/
@[fun_prop] theorem continuous_hermitianFin2 : Continuous hermitianFin2 :=
  continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp [hermitianFin2] <;> fun_prop

/-- Measurability of `hermitianFin2`. -/
@[fun_prop] theorem measurable_hermitianFin2 : Measurable hermitianFin2 :=
  continuous_hermitianFin2.measurable

/-- The positive-definite cone `complexPosDefCone2` is open. -/
theorem isOpen_complexPosDefCone2 : IsOpen complexPosDefCone2 :=
  (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter <|
    (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter <|
      isOpen_lt (continuous_snd.norm.pow 2)
        ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst))

/-- The positive-definite cone `complexPosDefCone2` is measurable. -/
theorem measurableSet_complexPosDefCone2 : MeasurableSet complexPosDefCone2 :=
  isOpen_complexPosDefCone2.measurableSet

/-- Explicit inverse of `hermitianFin2 x` (totalized to `0` on singular matrices). -/
theorem inv_hermitianFin2 (x : (ℝ × ℝ) × ℂ) :
    (hermitianFin2 x)⁻¹ =
      (x.1.1 * x.1.2 - ‖x.2‖ ^ 2)⁻¹ • hermitianFin2 ((x.1.2, x.1.1), -x.2) := by
  rw [Matrix.inv_def, det_hermitianFin2, Ring.inverse_eq_inv']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Complex.real_smul, Complex.ofReal_inv]

/-- Real part of $\mathrm{tr}(S^{-1} Z)$ for $2 \times 2$ Hermitian matrices. -/
theorem re_trace_inv_mul_hermitianFin2 (s x : (ℝ × ℝ) × ℂ) :
    ((hermitianFin2 s)⁻¹ * hermitianFin2 x).trace.re =
      (s.1.1 * s.1.2 - ‖s.2‖ ^ 2)⁻¹ *
        (s.1.2 * x.1.1 + s.1.1 * x.1.2 - 2 * (star s.2 * x.2).re) := by
  rw [inv_hermitianFin2, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    hermitianFin2_apply_zero_zero, hermitianFin2_apply_zero_one, hermitianFin2_apply_one_zero,
    hermitianFin2_apply_one_one, star_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.neg_re, Complex.neg_im, RCLike.star_def, Complex.conj_re,
    Complex.conj_im]; ring

/-- Correlation-parametrized $2 \times 2$ Hermitian covariance matrix. -/
noncomputable def corrCovMatrix2 (σ₁₁ σ₂₂ : ℝ) (ρc : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermitianFin2 ((σ₁₁, σ₂₂), ((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρc)

lemma corrCovMatrix2_def (σ₁₁ σ₂₂ : ℝ) (ρc : ℂ) :
    corrCovMatrix2 σ₁₁ σ₂₂ ρc = hermitianFin2 ((σ₁₁, σ₂₂), ((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρc) := rfl

@[simp] lemma corrCovMatrix2_apply_zero_zero (σ₁₁ σ₂₂ : ℝ) (ρc : ℂ) :
    corrCovMatrix2 σ₁₁ σ₂₂ ρc 0 0 = σ₁₁ := rfl

@[simp] lemma corrCovMatrix2_apply_zero_one (σ₁₁ σ₂₂ : ℝ) (ρc : ℂ) :
    corrCovMatrix2 σ₁₁ σ₂₂ ρc 0 1 = ((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρc := rfl

@[simp] lemma corrCovMatrix2_apply_one_zero (σ₁₁ σ₂₂ : ℝ) (ρc : ℂ) :
    corrCovMatrix2 σ₁₁ σ₂₂ ρc 1 0 = star (((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρc) := rfl

@[simp] lemma corrCovMatrix2_apply_one_one (σ₁₁ σ₂₂ : ℝ) (ρc : ℂ) :
    corrCovMatrix2 σ₁₁ σ₂₂ ρc 1 1 = σ₂₂ := rfl

/-- `corrCovMatrix2` is always Hermitian. -/
theorem isHermitian_corrCovMatrix2 (σ₁₁ σ₂₂ : ℝ) (ρc : ℂ) :
    (corrCovMatrix2 σ₁₁ σ₂₂ ρc).IsHermitian := isHermitian_hermitianFin2 _

private lemma norm_sq_corrCov2_offDiag {σ₁₁ σ₂₂ : ℝ} (h₁ : 0 ≤ σ₁₁) (h₂ : 0 ≤ σ₂₂) (ρc : ℂ) :
    ‖((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρc‖ ^ 2 = σ₁₁ * σ₂₂ * ‖ρc‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, sq_sqrt (mul_nonneg h₁ h₂)]

/-- Determinant $\det \boldsymbol{\Sigma} = \sigma_{11}\sigma_{22}(1 - \lVert\rho_c\rVert^2)$. -/
theorem det_corrCovMatrix2 {σ₁₁ σ₂₂ : ℝ} (h₁ : 0 ≤ σ₁₁) (h₂ : 0 ≤ σ₂₂) (ρc : ℂ) :
    (corrCovMatrix2 σ₁₁ σ₂₂ ρc).det = ((σ₁₁ * σ₂₂ * (1 - ‖ρc‖ ^ 2) : ℝ) : ℂ) := by
  rw [corrCovMatrix2_def, det_hermitianFin2, norm_sq_corrCov2_offDiag h₁ h₂]; congr 1; ring

/-- Real part of the determinant of `corrCovMatrix2`. -/
theorem re_det_corrCovMatrix2 {σ₁₁ σ₂₂ : ℝ} (h₁ : 0 ≤ σ₁₁) (h₂ : 0 ≤ σ₂₂) (ρc : ℂ) :
    (corrCovMatrix2 σ₁₁ σ₂₂ ρc).det.re = σ₁₁ * σ₂₂ * (1 - ‖ρc‖ ^ 2) := by
  rw [det_corrCovMatrix2 h₁ h₂, Complex.ofReal_re]

/-- Positive-definiteness criterion for `corrCovMatrix2`. -/
theorem posDef_corrCovMatrix2_iff (σ₁₁ σ₂₂ : ℝ) (ρc : ℂ) :
    (corrCovMatrix2 σ₁₁ σ₂₂ ρc).PosDef ↔ 0 < σ₁₁ ∧ 0 < σ₂₂ ∧ ‖ρc‖ < 1 := by
  rw [corrCovMatrix2_def, posDef_hermitianFin2_iff, isComplexPosDef2_def]; dsimp only
  refine ⟨fun ⟨h₁, h₂, hdet⟩ ↦ ?_, fun ⟨h₁, h₂, hρ⟩ ↦ ?_⟩
  · rw [norm_sq_corrCov2_offDiag h₁.le h₂.le] at hdet
    have hsq : ‖ρc‖ ^ 2 < 1 := by nlinarith [mul_pos h₁ h₂]
    exact ⟨h₁, h₂, by nlinarith [norm_nonneg ρc]⟩
  · refine ⟨h₁, h₂, ?_⟩; rw [norm_sq_corrCov2_offDiag h₁.le h₂.le]
    have hsq : ‖ρc‖ ^ 2 < 1 := by nlinarith [norm_nonneg ρc]
    nlinarith [mul_pos h₁ h₂]

/-- Explicit inverse of `corrCovMatrix2` for $\sigma_{11}, \sigma_{22} \ge 0$. -/
theorem inv_corrCovMatrix2 {σ₁₁ σ₂₂ : ℝ} (h₁ : 0 ≤ σ₁₁) (h₂ : 0 ≤ σ₂₂) (ρc : ℂ) :
    (corrCovMatrix2 σ₁₁ σ₂₂ ρc)⁻¹ = (σ₁₁ * σ₂₂ * (1 - ‖ρc‖ ^ 2))⁻¹ •
      hermitianFin2 ((σ₂₂, σ₁₁), -(((√(σ₁₁ * σ₂₂) : ℝ) : ℂ) * ρc)) := by
  rw [corrCovMatrix2_def, inv_hermitianFin2, norm_sq_corrCov2_offDiag h₁ h₂]; congr 2; ring

/-! ### Section 4: $2 \times 2$ Complex Wishart Densities, Measures, and Moments -/

/-- Unscaled $2 \times 2$ complex Wishart Lebesgue density for $L > 1$ and $S \succ 0$. -/
noncomputable def complexWishart2PDFReal (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (x : (ℝ × ℝ) × ℂ) : ℝ :=
  Set.indicator {y : (ℝ × ℝ) × ℂ | 1 < L ∧ S.PosDef ∧ IsComplexPosDef2 y}
    (fun y ↦ (hermitianFin2 y).det.re ^ (L - 2) / (S.det.re ^ L * complexMultivariateGamma 2 L) *
      exp (-(S⁻¹ * hermitianFin2 y).trace.re)) x

lemma complexWishart2PDFReal_def (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (x : (ℝ × ℝ) × ℂ) :
    complexWishart2PDFReal L S x =
      Set.indicator {y : (ℝ × ℝ) × ℂ | 1 < L ∧ S.PosDef ∧ IsComplexPosDef2 y}
        (fun y ↦ (hermitianFin2 y).det.re ^ (L - 2) /
          (S.det.re ^ L * complexMultivariateGamma 2 L) *
          exp (-(S⁻¹ * hermitianFin2 y).trace.re)) x := rfl

/-- Evaluation of `complexWishart2PDFReal` on the valid cone. -/
theorem complexWishart2PDFReal_of_posDef {L : ℝ} (hL : 1 < L) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.PosDef) {x : (ℝ × ℝ) × ℂ} (hx : IsComplexPosDef2 x) :
    complexWishart2PDFReal L S x =
      (hermitianFin2 x).det.re ^ (L - 2) / (S.det.re ^ L * complexMultivariateGamma 2 L) *
        exp (-(S⁻¹ * hermitianFin2 x).trace.re) := by
  rw [complexWishart2PDFReal_def]; apply Set.indicator_of_mem; exact ⟨hL, hS, hx⟩

private lemma complexWishart2PDFReal_of_not_mem {L : ℝ} {S : Matrix (Fin 2) (Fin 2) ℂ}
    {x : (ℝ × ℝ) × ℂ} (h : ¬ (1 < L ∧ S.PosDef ∧ IsComplexPosDef2 x)) :
    complexWishart2PDFReal L S x = 0 := Set.indicator_of_notMem h _

/-- Scaled $2 \times 2$ complex Wishart Lebesgue density with mean $S$ for $L > 1, S \succ 0$. -/
noncomputable def scaledComplexWishart2PDFReal (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (x : (ℝ × ℝ) × ℂ) : ℝ := scaledComplexWishartPDFReal L S (hermitianFin2 x)

lemma scaledComplexWishart2PDFReal_def (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (x : (ℝ × ℝ) × ℂ) :
    scaledComplexWishart2PDFReal L S x = scaledComplexWishartPDFReal L S (hermitianFin2 x) := rfl

/-- Evaluation of `scaledComplexWishart2PDFReal` on the valid cone. -/
theorem scaledComplexWishart2PDFReal_of_posDef {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) {x : (ℝ × ℝ) × ℂ} (hx : IsComplexPosDef2 x) :
    scaledComplexWishart2PDFReal L S x =
      L ^ (2 * L) * (hermitianFin2 x).det.re ^ (L - 2) /
        (S.det.re ^ L * complexMultivariateGamma 2 L) *
        exp (-L * (S⁻¹ * hermitianFin2 x).trace.re) := by
  rw [scaledComplexWishart2PDFReal_def,
    scaledComplexWishartPDFReal_of_posDef (by norm_num; exact hL) hS
      ((posDef_hermitianFin2_iff x).mpr hx)]; norm_num

private lemma posDef_real_smul {p : ℕ} {c : ℝ} (hc : 0 < c) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosDef) : (c • S).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    ext i j; have hij : star (S j i) = S i j := congr_fun (congr_fun hS.isHermitian i) j
    simp [Matrix.conjTranspose_apply, Complex.real_smul, hij]) fun v hv ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.pos_iff]
  have hp := Complex.pos_iff.mp (hS.dotProduct_mulVec_pos hv)
  exact ⟨by simp [Complex.mul_re, mul_pos hc hp.1], by simp [Complex.mul_im, ← hp.2]⟩

/-- Rescaling identity: `scaledComplexWishart2PDFReal L S = complexWishart2PDFReal L (L⁻¹ • S)`. -/
theorem scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) (x : (ℝ × ℝ) × ℂ) :
    scaledComplexWishart2PDFReal L S x = complexWishart2PDFReal L (L⁻¹ • S) x := by
  have hLpos : 0 < L := by linarith
  have hS' : (L⁻¹ • S).PosDef := posDef_real_smul (inv_pos.mpr hLpos) hS
  by_cases hx : IsComplexPosDef2 x
  · rw [scaledComplexWishart2PDFReal_of_posDef hL hS hx, complexWishart2PDFReal_of_posDef hL hS' hx]
    have hdetS : 0 < S.det.re := re_det_pos_of_posDef hS
    have hinv : (L⁻¹ • S)⁻¹ = L • S⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hLpos.ne', one_smul,
        Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
    rw [show (L⁻¹ • S).det.re ^ L = (L ^ (2 * L))⁻¹ * S.det.re ^ L by
        rw [show (L⁻¹ • S).det.re = L⁻¹ ^ 2 * S.det.re by
            rw [show L⁻¹ • S = ((L⁻¹ : ℝ) : ℂ) • S by ext i j; simp [Complex.real_smul],
              Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero],
          mul_rpow (by positivity) hdetS.le, inv_pow, inv_rpow (by positivity),
          ← rpow_natCast L 2, ← rpow_mul hLpos.le]; norm_num,
      show -((L⁻¹ • S)⁻¹ * hermitianFin2 x).trace.re = -L * (S⁻¹ * hermitianFin2 x).trace.re by
        rw [hinv, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]; simp [Complex.mul_re]]
    field_simp [(rpow_pos_of_pos hLpos _).ne', (rpow_pos_of_pos hdetS _).ne',
      complexMultivariateGamma_ne_zero (p := 2) (by norm_num; exact hL)]
  · have h1 : ¬ (((2 : ℕ) : ℝ) - 1 < L ∧ S.PosDef ∧ (hermitianFin2 x).PosDef) :=
      fun h ↦ hx ((posDef_hermitianFin2_iff x).mp h.2.2)
    rw [scaledComplexWishart2PDFReal_def, scaledComplexWishartPDFReal_def,
      Set.indicator_of_notMem h1, complexWishart2PDFReal_of_not_mem (fun h ↦ hx h.2.2)]

/-- Measurability of `complexWishart2PDFReal L S`. -/
@[fun_prop] theorem measurable_complexWishart2PDFReal (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Measurable (complexWishart2PDFReal L S) := by
  by_cases h : 1 < L ∧ S.PosDef
  · rw [show complexWishart2PDFReal L S = Set.indicator complexPosDefCone2
      (fun y ↦ (hermitianFin2 y).det.re ^ (L - 2) / (S.det.re ^ L * complexMultivariateGamma 2 L) *
        exp (-(S⁻¹ * hermitianFin2 y).trace.re)) from by
          ext y; simp [complexWishart2PDFReal_def, h.1, h.2, complexPosDefCone2_def]]
    refine Measurable.indicator ?_ measurableSet_complexPosDefCone2
    rw [eq_hermitianFin2_of_isHermitian h.2.isHermitian]
    simp_rw [re_det_hermitianFin2, re_trace_inv_mul_hermitianFin2]; fun_prop
  · rw [show complexWishart2PDFReal L S = fun _ ↦ 0 from funext fun _ ↦
      complexWishart2PDFReal_of_not_mem fun hx ↦ h ⟨hx.1, hx.2.1⟩]; exact measurable_const

/-- Measurability of `scaledComplexWishart2PDFReal L S`. -/
@[fun_prop] theorem measurable_scaledComplexWishart2PDFReal (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Measurable (scaledComplexWishart2PDFReal L S) := by
  by_cases h : 1 < L ∧ S.PosDef
  · rw [show scaledComplexWishart2PDFReal L S = complexWishart2PDFReal L (L⁻¹ • S) from
      funext (scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal h.1 h.2)]
    exact measurable_complexWishart2PDFReal L (L⁻¹ • S)
  · rw [show scaledComplexWishart2PDFReal L S = fun _ ↦ 0 from funext fun x ↦ by
      have h' : ¬ (((2 : ℕ) : ℝ) - 1 < L ∧ S.PosDef ∧ (hermitianFin2 x).PosDef) :=
        fun hx ↦ h ⟨by norm_num at hx; exact hx.1, hx.2.1⟩
      rw [scaledComplexWishart2PDFReal_def, scaledComplexWishartPDFReal_def,
        Set.indicator_of_notMem h']]; exact measurable_const

/-- Nonnegativity of `complexWishart2PDFReal` everywhere. -/
theorem complexWishart2PDFReal_nonneg (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (x : (ℝ × ℝ) × ℂ) :
    0 ≤ complexWishart2PDFReal L S x := by
  by_cases h : 1 < L ∧ S.PosDef ∧ IsComplexPosDef2 x
  · rw [complexWishart2PDFReal_of_posDef h.1 h.2.1 h.2.2]
    have h1 := re_det_pos_of_posDef ((posDef_hermitianFin2_iff x).mpr h.2.2)
    have h2 := re_det_pos_of_posDef h.2.1
    have h3 := complexMultivariateGamma_pos (p := 2) (by norm_num; exact h.1); positivity
  · rw [complexWishart2PDFReal_of_not_mem h]

/-- Nonnegativity of `scaledComplexWishart2PDFReal` everywhere. -/
theorem scaledComplexWishart2PDFReal_nonneg (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (x : (ℝ × ℝ) × ℂ) : 0 ≤ scaledComplexWishart2PDFReal L S x :=
  scaledComplexWishartPDFReal_nonneg L S (hermitianFin2 x)

/-- Unscaled $2 \times 2$ complex Wishart measure with respect to Lebesgue measure. -/
noncomputable def complexWishart2Measure (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Measure ((ℝ × ℝ) × ℂ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (complexWishart2PDFReal L S x))

lemma complexWishart2Measure_def (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    complexWishart2Measure L S =
      volume.withDensity (fun x ↦ ENNReal.ofReal (complexWishart2PDFReal L S x)) := rfl

/-- Scaled $2 \times 2$ complex Wishart measure with respect to Lebesgue measure. -/
noncomputable def scaledComplexWishart2Measure (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Measure ((ℝ × ℝ) × ℂ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (scaledComplexWishart2PDFReal L S x))

lemma scaledComplexWishart2Measure_def (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    scaledComplexWishart2Measure L S =
      volume.withDensity (fun x ↦ ENNReal.ofReal (scaledComplexWishart2PDFReal L S x)) := rfl

/-- Measure-level rescaling identity between scaled and unscaled complex Wishart measures. -/
theorem scaledComplexWishart2Measure_eq_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    scaledComplexWishart2Measure L S = complexWishart2Measure L (L⁻¹ • S) := by
  rw [scaledComplexWishart2Measure_def, complexWishart2Measure_def]
  congr 1; ext x; rw [scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL hS x]

/-! #### Schur-Complement Normalization and First Moments -/

private noncomputable def coordEquiv : ((ℝ × ℝ) × ℂ) ≃ᵐ ℝ × (ℂ × ℝ) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)

private lemma measurePreserving_coordEquiv : MeasurePreserving coordEquiv volume volume :=
  ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
    volume_preserving_prodAssoc

private noncomputable def swapEquiv : ((ℝ × ℝ) × ℂ) ≃ᵐ ((ℝ × ℝ) × ℂ) :=
  MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
    Complex.conjCLE.toHomeomorph.toMeasurableEquiv

private lemma swapEquiv_apply (x : (ℝ × ℝ) × ℂ) : swapEquiv x = ((x.1.2, x.1.1), star x.2) := rfl

private lemma measurePreserving_swapEquiv : MeasurePreserving swapEquiv volume volume := by
  have h1 := Complex.volume_preserving_equiv_real_prod
  have hc : MeasurePreserving Complex.conjCLE.toHomeomorph.toMeasurableEquiv volume volume := by
    rw [show Complex.conjCLE.toHomeomorph.toMeasurableEquiv =
      ((Complex.measurableEquivRealProd.symm ∘ fun p : ℝ × ℝ ↦ (p.1, -p.2)) ∘
        Complex.measurableEquivRealProd) from funext fun _ ↦ Complex.ext (by simp) (by simp)]
    exact (h1.symm.comp ((MeasurePreserving.id volume).prod
      (Measure.measurePreserving_neg volume))).comp h1
  exact Measure.measurePreserving_swap.prod hc

private noncomputable abbrev det2 (s : (ℝ × ℝ) × ℂ) : ℝ := s.1.1 * s.1.2 - ‖s.2‖ ^ 2

private noncomputable def wishart2K (L : ℝ) (s : (ℝ × ℝ) × ℂ) : ℝ :=
  (det2 s ^ L * complexMultivariateGamma 2 L)⁻¹ * (det2 s / s.1.1) ^ (L - 1) * Gamma (L - 1)

private lemma wishart2K_pos {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s) :
    0 < wishart2K L s := by
  have hd : 0 < det2 s := by linarith [hs.2.2]
  have ha := hs.1; have h1 := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL)
  have h2 := Gamma_pos_of_pos (by linarith : 0 < L - 1); unfold wishart2K; positivity

private lemma wishart2K_cancel {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s) :
    wishart2K L s * (π * det2 s / s.1.1) * s.1.1 ^ L * Gamma L = 1 := by
  have hd : 0 < det2 s := by linarith [hs.2.2]
  have ha : 0 < s.1.1 := hs.1
  rw [wishart2K, complexMultivariateGamma_two, div_rpow hd.le ha.le, rpow_sub hd, rpow_one,
    rpow_sub ha, rpow_one]
  field_simp [ha.ne', hd.ne', pi_pos.ne', (rpow_pos_of_pos hd L).ne', (rpow_pos_of_pos ha L).ne',
    (Gamma_pos_of_pos (by linarith : 0 < L)).ne', (Gamma_pos_of_pos (by linarith : 0 < L - 1)).ne']

private lemma integrable_of_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) {c : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c) : Integrable f μ :=
  ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf), h]
    exact ENNReal.ofReal_lt_top⟩

private lemma integral_of_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c) : ∫ x, f x ∂μ = c := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_lintegral_ofReal hm hf h)
    (Filter.Eventually.of_forall hf)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf) hc).mp h

private noncomputable def wishart2Pre (L : ℝ) (s : (ℝ × ℝ) × ℂ) (z₁₁ : ℝ) (z₁₂ : ℂ) : ℝ :=
  (det2 s ^ L * complexMultivariateGamma 2 L)⁻¹ * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1)) *
    exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2)

private lemma complexWishart2PDFReal_schur_shift {L : ℝ} (hL : 1 < L)
    {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s) {z₁₁ : ℝ} (hz : 0 < z₁₁) (z₁₂ : ℂ) (u : ℝ) :
    complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, u + ‖z₁₂‖ ^ 2 / z₁₁), z₁₂) =
      wishart2Pre L s z₁₁ z₁₂ * Set.indicator (Set.Ioi 0)
        (fun t ↦ t ^ ((L - 1) - 1) * exp (-(s.1.1 / det2 s * t))) u := by
  have hd : 0 < det2 s := by linarith [hs.2.2]
  have hmul : z₁₁ * (u + ‖z₁₂‖ ^ 2 / z₁₁) = z₁₁ * u + ‖z₁₂‖ ^ 2 := by field_simp [hz.ne']
  by_cases hu : 0 < u
  · have hx : IsComplexPosDef2 ((z₁₁, u + ‖z₁₂‖ ^ 2 / z₁₁), z₁₂) :=
      ⟨hz, add_pos_of_pos_of_nonneg hu (by positivity), by rw [hmul]; linarith [mul_pos hz hu]⟩
    let μ := ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2
    have htr : ((hermitianFin2 s)⁻¹ * hermitianFin2 ((z₁₁, u + ‖z₁₂‖ ^ 2 / z₁₁), z₁₂)).trace.re =
        z₁₁ / s.1.1 + s.1.1 / det2 s * u + s.1.1 / (det2 s * z₁₁) * ‖z₁₂ - μ‖ ^ 2 := by
      have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [re_trace_inv_mul_hermitianFin2, show ‖z₁₂ - μ‖ ^ 2 =
          ‖z₁₂‖ ^ 2 - 2 * (z₁₁ / s.1.1) * (star s.2 * z₁₂).re + (z₁₁ / s.1.1) ^ 2 * ‖s.2‖ ^ 2 by
        rw [hns, hns, hns]; simp only [μ, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re,
          Complex.conj_im]; ring]; field_simp [hs.1.ne', hd.ne', hz.ne']; ring
    rw [complexWishart2PDFReal_of_posDef hL ((posDef_hermitianFin2_iff s).mpr hs) hx,
      Set.indicator_of_mem hu, re_det_hermitianFin2, re_det_hermitianFin2, htr]
    simp only [hmul, add_sub_cancel_right]
    rw [mul_rpow hz.le hu.le, div_eq_mul_inv, show L - 1 - 1 = L - 2 by ring,
      show -(z₁₁ / s.1.1 + s.1.1 / det2 s * u + s.1.1 / (det2 s * z₁₁) * ‖z₁₂ - μ‖ ^ 2) =
        -(z₁₁ / s.1.1) + (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - μ‖ ^ 2) + -(s.1.1 / det2 s * u)
        by ring, exp_add, exp_add, wishart2Pre]; ring
  · rw [complexWishart2PDFReal_of_not_mem fun hcon ↦
      hu (pos_of_mul_pos_right (by linarith [hcon.2.2.2.2, hmul]) hz.le),
      Set.indicator_of_notMem hu, mul_zero]

private lemma lintegral_gamma_indicator {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Set.indicator (Set.Ioi 0)
      (fun t ↦ t ^ (a - 1) * exp (-(r * t))) u) = ENNReal.ofReal ((1 / r) ^ a * Gamma a) := by
  have hint : Integrable (Set.indicator (Set.Ioi 0) fun t : ℝ ↦ t ^ (a - 1) * exp (-(r * t))) :=
    (integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset).mp <|
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < a - 1) one_pos
        hr).congr_fun (fun x hx ↦ by dsimp only; rw [Set.indicator_of_mem hx, rpow_one, neg_mul])
        measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun u ↦
      Set.indicator_nonneg (fun t ht ↦ mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_nonneg _)) u),
    integral_indicator measurableSet_Ioi, integral_rpow_mul_exp_neg_mul_Ioi ha hr]

private lemma lintegral_z22_schur {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s)
    {z₁₁ : ℝ} (hz : 0 < z₁₁) (z₁₂ : ℂ) :
    ∫⁻ z₂₂ : ℝ, ENNReal.ofReal (complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, z₂₂), z₁₂)) =
      ENNReal.ofReal (wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1)) *
        exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2)) := by
  have hd : 0 < det2 s := by linarith [hs.2.2]
  have hnn : 0 ≤ wishart2Pre L s z₁₁ z₁₂ := by
    have hg := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL)
    unfold wishart2Pre; positivity
  rw [← lintegral_add_right_eq_self (fun z₂₂ : ℝ ↦
    ENNReal.ofReal (complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, z₂₂), z₁₂)))
    (‖z₁₂‖ ^ 2 / z₁₁)]
  simp_rw [complexWishart2PDFReal_schur_shift hL hs hz z₁₂, ENNReal.ofReal_mul hnn]
  rw [lintegral_const_mul _ ((Measurable.indicator (by fun_prop) measurableSet_Ioi).ennreal_ofReal),
    lintegral_gamma_indicator (by linarith) (div_pos hs.1 hd), one_div_div,
    ← ENNReal.ofReal_mul hnn, wishart2Pre, wishart2K]; congr 1; ring

private lemma integral_z22_schur {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s)
    {z₁₁ : ℝ} (hz : 0 < z₁₁) (z₁₂ : ℂ) :
    ∫ z₂₂ : ℝ, complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, z₂₂), z₁₂) =
      wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1)) *
        exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) :=
  integral_of_lintegral_ofReal (by fun_prop) (fun _ ↦ complexWishart2PDFReal_nonneg _ _ _)
    (by have := wishart2K_pos hL hs; positivity) (lintegral_z22_schur hL hs hz z₁₂)

private lemma lintegral_complex_gaussian {β : ℝ} (hβ : 0 < β) (μ : ℂ) :
    ∫⁻ z : ℂ, ENNReal.ofReal (exp (-β * ‖z - μ‖ ^ 2)) = ENNReal.ofReal (π / β) := by
  let e := Complex.measurableEquivRealProd.symm
  have h1d : ∫⁻ t : ℝ, ENNReal.ofReal (exp (-β * t ^ 2)) = ENNReal.ofReal (√(π / β)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hβ)
      (Filter.Eventually.of_forall fun _ ↦ exp_nonneg _), integral_gaussian β]
  rw [← lintegral_add_right_eq_self (fun z : ℂ ↦ ENNReal.ofReal (exp (-β * ‖z - μ‖ ^ 2))) μ]
  simp_rw [add_sub_cancel_right]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb e.measurableEmbedding,
    Measure.volume_eq_prod, show (fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-β * ‖e p‖ ^ 2))) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-β * p.1 ^ 2)) *
        ENNReal.ofReal (exp (-β * p.2 ^ 2)) from funext fun ⟨x, y⟩ ↦ by
      rw [← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add]; congr 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [e, sq]; ring,
    lintegral_prod_mul (f := fun x : ℝ ↦ ENNReal.ofReal (exp (-β * x ^ 2)))
      (g := fun y : ℝ ↦ ENNReal.ofReal (exp (-β * y ^ 2))) (by fun_prop) (by fun_prop),
    h1d, ← ENNReal.ofReal_mul (sqrt_nonneg _), mul_self_sqrt (div_nonneg pi_pos.le hβ.le)]

private lemma integral_mul_complex_gaussian {β : ℝ} (hβ : 0 < β) (μ : ℂ) :
    ∫ z : ℂ, (exp (-β * ‖z - μ‖ ^ 2) : ℂ) * z = ((π / β : ℝ) : ℂ) * μ := by
  have hg : ∫⁻ w : ℂ, ENNReal.ofReal (exp (-β * ‖w‖ ^ 2)) = ENNReal.ofReal (π / β) := by
    simpa using lintegral_complex_gaussian hβ 0
  have hint0 := integrable_of_lintegral_ofReal (by fun_prop) (fun _ ↦ exp_nonneg _) hg
  have h0 := integral_of_lintegral_ofReal (by fun_prop) (fun _ ↦ exp_nonneg _) (by positivity) hg
  have hint1 : Integrable (fun w : ℂ ↦ (exp (-β * ‖w‖ ^ 2) : ℂ) * w) := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod]
    have ha := integrable_exp_neg_mul_sq hβ; have hb := integrable_mul_exp_neg_mul_sq hβ
    exact ((hb.mul_prod ha).ofReal.add ((ha.mul_prod hb).ofReal.const_mul Complex.I)).congr
      (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ by
        dsimp only [Function.comp_apply, Pi.add_apply]
        rw [show ‖Complex.measurableEquivRealProd.symm (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq], mul_add, exp_add]
        apply Complex.ext <;> simp <;> ring)
  have hodd : ∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * w = 0 := by
    have hneg : ∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * w =
        -(∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * w) := by
      conv_lhs => rw [← integral_neg_eq_self]; simp only [norm_neg, mul_neg, integral_neg]
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * ∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * w = 0)).resolve_left two_ne_zero
  rw [show ∫ z : ℂ, (exp (-β * ‖z - μ‖ ^ 2) : ℂ) * z =
      ∫ w : ℂ, ((exp (-β * ‖w‖ ^ 2) : ℂ) * w + (exp (-β * ‖w‖ ^ 2) : ℂ) * μ) by
      simpa only [add_sub_cancel_right, mul_add] using
        (integral_add_right_eq_self (μ := (volume : Measure ℂ))
          (fun z : ℂ ↦ (exp (-β * ‖z - μ‖ ^ 2) : ℂ) * z) μ).symm,
    integral_add hint1 (by simpa using hint0.ofReal.mul_const μ), hodd, zero_add,
    integral_mul_const, integral_complex_ofReal, h0]

private lemma lintegral_pow_fst_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) (k : ℕ) :
    ∫⁻ x : (ℝ × ℝ) × ℂ, ENNReal.ofReal ((max x.1.1 0) ^ k * complexWishart2PDFReal L S x) =
      ENNReal.ofReal ((S 0 0).re ^ k * (Gamma (L + k) / Gamma L)) := by
  let s : (ℝ × ℝ) × ℂ := (((S 0 0).re, (S 1 1).re), S 0 1)
  have hSeq : S = hermitianFin2 s := eq_hermitianFin2_of_isHermitian hS.isHermitian
  have hs : IsComplexPosDef2 s := (posDef_hermitianFin2_iff s).mp (hSeq ▸ hS)
  have ha : 0 < s.1.1 := hs.1; have hd : 0 < det2 s := by linarith [hs.2.2]
  have hK := wishart2K_pos hL hs; let f := complexWishart2PDFReal L (hermitianFin2 s)
  let F : ℝ × (ℂ × ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((max q.1 0) ^ k * f ((q.1, q.2.2), q.2.1))
  have hmeas : Measurable F := by dsimp only [F, f]; fun_prop
  rw [hSeq, ← measurePreserving_coordEquiv.symm.lintegral_comp_emb
    coordEquiv.symm.measurableEmbedding, Measure.volume_eq_prod]
  change ∫⁻ q : ℝ × (ℂ × ℝ), F q ∂(volume.prod volume) = _; rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ z₁₁ : ℝ, ∫⁻ p : ℂ × ℝ, F (z₁₁, p) =
      ENNReal.ofReal (wishart2K L s * (π * det2 s / s.1.1)) * ENNReal.ofReal
        (Set.indicator (Set.Ioi 0) (fun t ↦ t ^ ((L + (k : ℝ)) - 1) * exp (-(s.1.1⁻¹ * t))) z₁₁) :=
    fun z₁₁ ↦ by
      have hm : Measurable (fun p : ℂ × ℝ ↦ F (z₁₁, p)) :=
        hmeas.comp (measurable_const.prodMk measurable_id)
      by_cases hz : 0 < z₁₁
      · rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
        have hshift : ∀ z₁₂ : ℂ, ∫⁻ z₂₂ : ℝ, F (z₁₁, (z₁₂, z₂₂)) =
            ENNReal.ofReal (wishart2K L s * z₁₁ ^ k * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1))) *
              ENNReal.ofReal (exp (-(s.1.1 / (det2 s * z₁₁)) *
                ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2)) := fun z₁₂ ↦ by
          dsimp only [F]
          simp_rw [max_eq_left hz.le, ENNReal.ofReal_mul (by positivity : 0 ≤ z₁₁ ^ k)]
          rw [lintegral_const_mul (ENNReal.ofReal (z₁₁ ^ k))
              (f := fun z₂₂ ↦ ENNReal.ofReal (f ((z₁₁, z₂₂), z₁₂))) (by dsimp only [f]; fun_prop),
            lintegral_z22_schur hL hs hz z₁₂, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        simp_rw [hshift]
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_complex_gaussian (div_pos ha (mul_pos hd hz)) (((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2),
          Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show π / (s.1.1 / (det2 s * z₁₁)) = π * det2 s / s.1.1 * z₁₁ by
            field_simp [ha.ne', hd.ne', hz.ne'],
          ← show z₁₁ ^ (k : ℕ) * z₁₁ ^ (L - 2) * z₁₁ = z₁₁ ^ (L + (k : ℝ) - 1) by
            rw [← rpow_natCast z₁₁ k, ← rpow_add hz, ← rpow_add_one hz.ne']; congr 1; ring,
          div_eq_inv_mul z₁₁ s.1.1]; ring
      · rw [Set.indicator_of_notMem hz, ENNReal.ofReal_zero, mul_zero]
        exact (lintegral_eq_zero_iff hm).mpr (Filter.Eventually.of_forall fun ⟨z₁₂, z₂₂⟩ ↦ by
          dsimp only [F, f]
          rw [complexWishart2PDFReal_of_not_mem (x := ((z₁₁, z₂₂), z₁₂)) fun h ↦ hz h.2.2.1]; simp)
  simp_rw [hinner]
  rw [lintegral_const_mul _ ((Measurable.indicator (by fun_prop) measurableSet_Ioi).ennreal_ofReal),
    lintegral_gamma_indicator (by positivity : 0 < L + (k : ℝ)) (inv_pos.mpr ha),
    one_div, inv_inv, ← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [rpow_add ha, rpow_natCast]
  rw [show wishart2K L s * (π * det2 s / s.1.1) * (s.1.1 ^ L * s.1.1 ^ k * Gamma (L + k)) =
      (wishart2K L s * (π * det2 s / s.1.1) * s.1.1 ^ L * Gamma L) *
        (s.1.1 ^ k * (Gamma (L + k) / Gamma L)) by
      field_simp [(Gamma_pos_of_pos (by linarith : 0 < L)).ne'], wishart2K_cancel hL hs, one_mul]
  rfl

private lemma lintegral_complexWishart2PDFReal_eq_one {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫⁻ x : (ℝ × ℝ) × ℂ, ENNReal.ofReal (complexWishart2PDFReal L S x) = 1 := by
  simpa [div_self (Gamma_pos_of_pos (by linarith : 0 < L)).ne'] using
    lintegral_pow_fst_complexWishart2PDFReal hL hS 0

/-- For $L > 1$ and $S \succ 0$, `complexWishart2Measure L S` is a probability measure. -/
theorem isProbabilityMeasure_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    IsProbabilityMeasure (complexWishart2Measure L S) :=
  ⟨by rw [complexWishart2Measure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_complexWishart2PDFReal_eq_one hL hS⟩

/-- Exact Bochner integral normalization of `complexWishart2PDFReal` for $L > 1$ and $S \succ 0$. -/
theorem integral_complexWishart2PDFReal_eq_one {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, complexWishart2PDFReal L S x = 1 :=
  integral_of_lintegral_ofReal (measurable_complexWishart2PDFReal L S)
    (complexWishart2PDFReal_nonneg L S) zero_le_one
    (by rw [lintegral_complexWishart2PDFReal_eq_one hL hS, ENNReal.ofReal_one])

/-- For $L > 1$ and $S \succ 0$, `scaledComplexWishart2Measure L S` is a probability measure. -/
theorem isProbabilityMeasure_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    IsProbabilityMeasure (scaledComplexWishart2Measure L S) := by
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS]
  exact isProbabilityMeasure_complexWishart2Measure hL
    (posDef_real_smul (inv_pos.mpr (by linarith)) hS)

/-- Exact Bochner integral normalization of `scaledComplexWishart2PDFReal`. -/
theorem integral_scaledComplexWishart2PDFReal_eq_one {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, scaledComplexWishart2PDFReal L S x = 1 := by
  simp_rw [scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL hS]
  exact integral_complexWishart2PDFReal_eq_one hL (posDef_real_smul (inv_pos.mpr (by linarith)) hS)

private lemma isComplexPosDef2_swapEquiv_iff (y : (ℝ × ℝ) × ℂ) :
    IsComplexPosDef2 (swapEquiv y) ↔ IsComplexPosDef2 y := by
  simp only [swapEquiv_apply, isComplexPosDef2_def, norm_star]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by linarith⟩⟩

private lemma complexWishart2PDFReal_swapEquiv (L : ℝ) (s x : (ℝ × ℝ) × ℂ) :
    complexWishart2PDFReal L (hermitianFin2 (swapEquiv s)) (swapEquiv x) =
      complexWishart2PDFReal L (hermitianFin2 s) x := by
  have hSiff : (hermitianFin2 (swapEquiv s)).PosDef ↔ (hermitianFin2 s).PosDef := by
    rw [posDef_hermitianFin2_iff, posDef_hermitianFin2_iff, isComplexPosDef2_swapEquiv_iff]
  by_cases h : 1 < L ∧ (hermitianFin2 s).PosDef ∧ IsComplexPosDef2 x
  · rw [complexWishart2PDFReal_of_posDef h.1 (hSiff.mpr h.2.1)
      ((isComplexPosDef2_swapEquiv_iff x).mpr h.2.2),
      complexWishart2PDFReal_of_posDef h.1 h.2.1 h.2.2,
      show (hermitianFin2 (swapEquiv x)).det.re = (hermitianFin2 x).det.re by
        simp only [re_det_hermitianFin2, swapEquiv_apply, norm_star]; ring,
      show (hermitianFin2 (swapEquiv s)).det.re = (hermitianFin2 s).det.re by
        simp only [re_det_hermitianFin2, swapEquiv_apply, norm_star]; ring,
      show ((hermitianFin2 (swapEquiv s))⁻¹ * hermitianFin2 (swapEquiv x)).trace.re =
        ((hermitianFin2 s)⁻¹ * hermitianFin2 x).trace.re by
        simp only [re_trace_inv_mul_hermitianFin2, swapEquiv_apply, RCLike.star_def,
          Complex.norm_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring]
  · rw [complexWishart2PDFReal_of_not_mem (fun hcon ↦ h ⟨hcon.1, hSiff.mp hcon.2.1,
      (isComplexPosDef2_swapEquiv_iff x).mp hcon.2.2⟩), complexWishart2PDFReal_of_not_mem h]

private lemma fst_mul_eq_max_pow_one {L : ℝ} {S : Matrix (Fin 2) (Fin 2) ℂ} (x : (ℝ × ℝ) × ℂ) :
    x.1.1 * complexWishart2PDFReal L S x = (max x.1.1 0) ^ 1 * complexWishart2PDFReal L S x := by
  by_cases hx : 1 < L ∧ S.PosDef ∧ IsComplexPosDef2 x
  · simp [max_eq_left hx.2.2.1.le]
  · simp [complexWishart2PDFReal_of_not_mem hx]

private lemma integrable_fst_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ x.1.1 * complexWishart2PDFReal L S x) :=
  integrable_of_lintegral_ofReal (by fun_prop) (fun x ↦ by
    rw [fst_mul_eq_max_pow_one]; exact mul_nonneg (by positivity)
      (complexWishart2PDFReal_nonneg L S x))
    (by simp_rw [fst_mul_eq_max_pow_one]; exact lintegral_pow_fst_complexWishart2PDFReal hL hS 1)

/-- First diagonal moment $\int z_{11}\,f_{\mathcal{W}_2(L, S)}(z)\,dz = L\,S_{00}$. -/
theorem integral_fst_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.1 * complexWishart2PDFReal L S x = L * (S 0 0).re := by
  have hLpos : 0 < L := by linarith
  have hS0 : 0 < (S 0 0).re := (Complex.pos_iff.mp (hS.diag_pos (i := 0))).1
  refine integral_of_lintegral_ofReal (by fun_prop) (fun x ↦ by
      rw [fst_mul_eq_max_pow_one]; exact mul_nonneg (by positivity)
        (complexWishart2PDFReal_nonneg L S x)) (mul_pos hLpos hS0).le ?_
  simp_rw [fst_mul_eq_max_pow_one]
  rw [lintegral_pow_fst_complexWishart2PDFReal hL hS 1, Nat.cast_one, Gamma_add_one hLpos.ne',
    pow_one, mul_div_cancel_right₀ _ (Gamma_pos_of_pos hLpos).ne', mul_comm]

private lemma posDef_swap_of_posDef {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    (hermitianFin2 (swapEquiv (((S 0 0).re, (S 1 1).re), S 0 1))).PosDef :=
  (posDef_hermitianFin2_iff _).mpr ((isComplexPosDef2_swapEquiv_iff _).mpr
    ((posDef_hermitianFin2_iff _).mp (eq_hermitianFin2_of_isHermitian hS.isHermitian ▸ hS)))

private lemma integrable_snd_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ x.1.2 * complexWishart2PDFReal L S x) :=
  ((measurePreserving_swapEquiv.integrable_comp_emb swapEquiv.measurableEmbedding).mpr
    (integrable_fst_complexWishart2PDFReal hL (posDef_swap_of_posDef hS))).congr
    (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Function.comp_apply]
      rw [eq_hermitianFin2_of_isHermitian hS.isHermitian, complexWishart2PDFReal_swapEquiv]; rfl)

/-- Second diagonal moment $\int z_{22}\,f_{\mathcal{W}_2(L, S)}(z)\,dz = L\,S_{11}$. -/
theorem integral_snd_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.2 * complexWishart2PDFReal L S x = L * (S 1 1).re := by
  let s : (ℝ × ℝ) × ℂ := (((S 0 0).re, (S 1 1).re), S 0 1)
  simp_rw [show ∀ x : (ℝ × ℝ) × ℂ, x.1.2 * complexWishart2PDFReal L S x =
      (swapEquiv x).1.1 * complexWishart2PDFReal L (hermitianFin2 (swapEquiv s)) (swapEquiv x) from
    fun _ ↦ by rw [eq_hermitianFin2_of_isHermitian hS.isHermitian,
      complexWishart2PDFReal_swapEquiv]; rfl]
  rw [measurePreserving_swapEquiv.integral_comp swapEquiv.measurableEmbedding
    (fun y : (ℝ × ℝ) × ℂ ↦ y.1.1 * complexWishart2PDFReal L (hermitianFin2 (swapEquiv s)) y),
    integral_fst_complexWishart2PDFReal hL (posDef_swap_of_posDef hS)]; rfl

private lemma integrable_offDiag_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ (complexWishart2PDFReal L S x : ℂ) * x.2) := by
  refine (((integrable_fst_complexWishart2PDFReal hL hS).add
    (integrable_snd_complexWishart2PDFReal hL hS)).div_const 2).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases hx : 1 < L ∧ S.PosDef ∧ IsComplexPosDef2 x
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (complexWishart2PDFReal_nonneg L S x)]
    have hamgm : ‖x.2‖ ≤ (x.1.1 + x.1.2) / 2 := by
      nlinarith [hx.2.2.2.2, sq_nonneg (x.1.1 - x.1.2), norm_nonneg x.2, hx.2.2.1, hx.2.2.2.1]
    nlinarith [complexWishart2PDFReal_nonneg L S x]
  · simp [complexWishart2PDFReal_of_not_mem hx]

/-- Off-diagonal moment $\int z_{12}\,f_{\mathcal{W}_2(L, S)}(z)\,dz = L\,S_{01}$. -/
theorem integral_offDiag_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, (complexWishart2PDFReal L S x : ℂ) * x.2 = (L : ℂ) * S 0 1 := by
  let s : (ℝ × ℝ) × ℂ := (((S 0 0).re, (S 1 1).re), S 0 1)
  have hSeq : S = hermitianFin2 s := eq_hermitianFin2_of_isHermitian hS.isHermitian
  have hs : IsComplexPosDef2 s := (posDef_hermitianFin2_iff s).mp (hSeq ▸ hS)
  have ha : 0 < s.1.1 := hs.1; have hd : 0 < det2 s := by linarith [hs.2.2]
  let f := complexWishart2PDFReal L (hermitianFin2 s)
  let G : ℝ × (ℂ × ℝ) → ℂ := (fun x : (ℝ × ℝ) × ℂ ↦ (f x : ℂ) * x.2) ∘ coordEquiv.symm
  have hint_q : Integrable G := (measurePreserving_coordEquiv.symm.integrable_comp_emb
    coordEquiv.symm.measurableEmbedding).mpr
      (integrable_offDiag_complexWishart2PDFReal hL (hSeq ▸ hS))
  rw [hSeq, ← measurePreserving_coordEquiv.symm.integral_comp coordEquiv.symm.measurableEmbedding]
  change ∫ q : ℝ × (ℂ × ℝ), G q = _; rw [Measure.volume_eq_prod, integral_prod _ hint_q]
  have houter : (fun z₁₁ : ℝ ↦ ∫ p : ℂ × ℝ, G (z₁₁, p)) =ᵐ[volume]
      fun z₁₁ : ℝ ↦ ((wishart2K L s * (π * det2 s / s.1.1 ^ 2) *
        Set.indicator (Set.Ioi 0) (fun t ↦ t ^ ((L + 1) - 1) * exp (-(s.1.1⁻¹ * t))) z₁₁ : ℝ) : ℂ) *
        s.2 := by
    filter_upwards [hint_q.prod_right_ae] with z₁₁ hint_p
    by_cases hz : 0 < z₁₁
    · rw [Measure.volume_eq_prod, integral_prod _ hint_p]
      have hinner : ∀ z₁₂ : ℂ, ∫ z₂₂ : ℝ, G (z₁₁, (z₁₂, z₂₂)) =
          ((wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1)) : ℝ) : ℂ) *
            ((exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) : ℂ) *
              z₁₂) := fun z₁₂ ↦ by
        change (∫ z₂₂ : ℝ, (f ((z₁₁, z₂₂), z₁₂) : ℂ) * z₁₂) = _
        rw [integral_mul_const, integral_complex_ofReal, integral_z22_schur hL hs hz z₁₂]
        simp only [← mul_assoc, ← Complex.ofReal_mul]
      simp_rw [hinner]
      rw [integral_const_mul,
        integral_mul_complex_gaussian (div_pos ha (mul_pos hd hz)) (((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2),
        Set.indicator_of_mem hz,
        show π / (s.1.1 / (det2 s * z₁₁)) = π * det2 s / s.1.1 * z₁₁ by
          field_simp [ha.ne', hd.ne', hz.ne']]
      simp only [← mul_assoc, ← Complex.ofReal_mul]; congr 2
      rw [← show z₁₁ ^ (L - 2) * z₁₁ * z₁₁ = z₁₁ ^ ((L + 1) - 1) by
        rw [← rpow_add_one hz.ne', ← rpow_add_one hz.ne']; congr 1; ring,
        div_eq_inv_mul z₁₁ s.1.1]; ring
    · rw [Set.indicator_of_notMem hz, show (fun p : ℂ × ℝ ↦ G (z₁₁, p)) = fun _ ↦ 0 from
        funext fun ⟨z₁₂, z₂₂⟩ ↦ by
          change (complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, z₂₂), z₁₂) : ℂ) * z₁₂ = 0
          rw [complexWishart2PDFReal_of_not_mem (x := ((z₁₁, z₂₂), z₁₂)) fun h ↦ hz h.2.2.1]; simp,
        integral_zero]; simp
  rw [integral_congr_ae houter, integral_mul_const, integral_complex_ofReal, integral_const_mul,
    integral_indicator measurableSet_Ioi,
    integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (inv_pos.mpr ha), one_div, inv_inv]
  congr 1; congr 1; rw [rpow_add_one ha.ne', Gamma_add_one (by linarith : L ≠ 0)]
  rw [show wishart2K L s * (π * det2 s / s.1.1 ^ 2) * (s.1.1 ^ L * s.1.1 * (L * Gamma L)) =
      (wishart2K L s * (π * det2 s / s.1.1) * s.1.1 ^ L * Gamma L) * L by field_simp [ha.ne'],
    wishart2K_cancel hL hs, one_mul]

section MatrixMoments
open scoped Matrix.Norms.Elementwise
private lemma integral_matrix_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {F : Ω → Matrix (Fin p) (Fin p) ℂ} (hF : Integrable F μ) (i j : Fin p) :
    (∫ ω, F ω ∂μ) i j = ∫ ω, F ω i j ∂μ :=
  ((LinearMap.mkContinuous
      ({ toFun := fun A : Matrix (Fin p) (Fin p) ℂ ↦ A i j,
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : Matrix (Fin p) (Fin p) ℂ →ₗ[ℝ] ℂ)
      1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_norm A)).integral_comp_comm hF).symm

/-- Bochner integrability of the matrix-valued unscaled complex Wishart integrand. -/
theorem integrable_hermitianFin2_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ complexWishart2PDFReal L S x • hermitianFin2 x) := by
  let f := complexWishart2PDFReal L S; let h0 := integrable_fst_complexWishart2PDFReal hL hS
  let h1 := integrable_snd_complexWishart2PDFReal hL hS
  let h2 := integrable_offDiag_complexWishart2PDFReal hL hS
  let eI : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 Complex.I + Matrix.single 1 0 (-Complex.I)
  rw [show (fun x : (ℝ × ℝ) × ℂ ↦ f x • hermitianFin2 x) = fun x ↦
      ((x.1.1 * f x) • Matrix.single (0 : Fin 2) 0 (1 : ℂ) +
       (x.1.2 * f x) • Matrix.single (1 : Fin 2) 1 (1 : ℂ)) +
      (((f x : ℂ) * x.2).re • (Matrix.single (0 : Fin 2) 1 (1 : ℂ) + Matrix.single 1 0 1) +
       ((f x : ℂ) * x.2).im • eI) from funext fun x ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [eI, Complex.real_smul] <;> ring]
  exact ((h0.smul_const _).add (h1.smul_const _)).add
    (((Complex.reCLM.integrable_comp h2).smul_const _).add
      ((Complex.imCLM.integrable_comp h2).smul_const _))

/-- Exact matrix-valued first moment $\int H(x)\,f_{\mathcal{W}_2(L, S)}(x)\,dx = L \cdot S$. -/
theorem integral_hermitianFin2_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    (∫ x : (ℝ × ℝ) × ℂ, complexWishart2PDFReal L S x • hermitianFin2 x) = L • S := by
  have hint := integrable_hermitianFin2_complexWishart2PDFReal hL hS
  have hSeq := eq_hermitianFin2_of_isHermitian hS.isHermitian
  have h00 : ((S 0 0).re : ℂ) = S 0 0 := (congr_fun (congr_fun hSeq 0) 0).symm
  have h11 : ((S 1 1).re : ℂ) = S 1 1 := (congr_fun (congr_fun hSeq 1) 1).symm
  have h10 : (starRingEnd ℂ) (S 0 1) = S 1 0 := (congr_fun (congr_fun hSeq 1) 0).symm
  ext i j; rw [integral_matrix_apply hint i j]; fin_cases i <;> fin_cases j <;> dsimp only
  · have h := congr_arg Complex.ofReal (integral_fst_complexWishart2PDFReal hL hS)
    rw [← integral_complex_ofReal] at h; simpa [Complex.real_smul, mul_comm, h00] using h
  · simpa [Complex.real_smul] using integral_offDiag_complexWishart2PDFReal hL hS
  · have h := congr_arg star (integral_offDiag_complexWishart2PDFReal hL hS)
    rw [RCLike.star_def, ← integral_conj] at h
    simpa [Complex.real_smul, RCLike.star_def, h10] using h
  · have h := congr_arg Complex.ofReal (integral_snd_complexWishart2PDFReal hL hS)
    rw [← integral_complex_ofReal] at h; simpa [Complex.real_smul, mul_comm, h11] using h

/-- Exact measure-level expectation $\int H(x)\,d\mathcal{W}_2(L, S)(x) = L \cdot S$. -/
theorem integral_hermitianFin2_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    (∫ x : (ℝ × ℝ) × ℂ, hermitianFin2 x ∂complexWishart2Measure L S) = L • S := by
  rw [complexWishart2Measure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_complexWishart2PDFReal L S).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (complexWishart2PDFReal_nonneg L S _)]
  exact integral_hermitianFin2_complexWishart2PDFReal hL hS

/-- Bochner integrability of the matrix-valued scaled complex Wishart integrand. -/
theorem integrable_hermitianFin2_scaledComplexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ scaledComplexWishart2PDFReal L S x • hermitianFin2 x) := by
  simp_rw [scaledComplexWishart2PDFReal_eq_complexWishart2PDFReal hL hS]
  exact integrable_hermitianFin2_complexWishart2PDFReal hL
    (posDef_real_smul (inv_pos.mpr (by linarith)) hS)

/-- Exact matrix-valued expectation $\int H(x)\,d\mathcal{W}_{\mathrm{scaled}}(L, S)(x) = S$. -/
theorem integral_hermitianFin2_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    (∫ x : (ℝ × ℝ) × ℂ, hermitianFin2 x ∂scaledComplexWishart2Measure L S) = S := by
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_hermitianFin2_complexWishart2Measure hL
      (posDef_real_smul (inv_pos.mpr (by linarith)) hS),
    smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
end MatrixMoments

/-! ### Section 5: Complex Channel Correlation -/

/-- Complex channel correlation
$\rho_c(X, Y) = \frac{\int X \overline{Y}\,d\mu}{\sqrt{\int |X|^2\,d\mu}\,\sqrt{\int |Y|^2\,d\mu}}$
(totalized to `0` when either channel has vanishing second moment). -/
noncomputable def complexCorr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℂ) : ℂ :=
  (∫ ω, X ω * star (Y ω) ∂μ) / ((√(∫ ω, ‖X ω‖ ^ 2 ∂μ) * √(∫ ω, ‖Y ω‖ ^ 2 ∂μ) : ℝ) : ℂ)

lemma complexCorr_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℂ) :
    complexCorr μ X Y =
      (∫ ω, X ω * star (Y ω) ∂μ) / ((√(∫ ω, ‖X ω‖ ^ 2 ∂μ) * √(∫ ω, ‖Y ω‖ ^ 2 ∂μ) : ℝ) : ℂ) := rfl

/-- Conjugate symmetry $\overline{\rho_c(X, Y)} = \rho_c(Y, X)$. -/
theorem complexCorr_symm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℂ) :
    star (complexCorr μ X Y) = complexCorr μ Y X := by
  rw [complexCorr_def, complexCorr_def, star_div₀, RCLike.star_def, Complex.conj_ofReal,
    ← integral_conj, mul_comm (√(∫ ω, ‖X ω‖ ^ 2 ∂μ))]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])

/-- Self-correlation $\rho_c(X, X) = 1$ whenever $\int \lVert X \rVert^2\,d\mu > 0$. -/
theorem complexCorr_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℂ}
    (hX : 0 < ∫ ω, ‖X ω‖ ^ 2 ∂μ) : complexCorr μ X X = 1 := by
  rw [complexCorr_def, mul_self_sqrt hX.le, show (∫ ω, X ω * star (X ω) ∂μ) =
    ((∫ ω, ‖X ω‖ ^ 2 ∂μ : ℝ) : ℂ) from by
      rw [show (fun ω ↦ X ω * star (X ω)) = fun ω ↦ ((‖X ω‖ ^ 2 : ℝ) : ℂ) from funext fun ω ↦ by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq], integral_complex_ofReal],
    div_self (Complex.ofReal_ne_zero.mpr hX.ne')]

/-- Cauchy–Schwarz bound $\lVert \rho_c(X, Y) \rVert \le 1$ for $X, Y \in L^2(\mu)$. -/
theorem norm_complexCorr_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℂ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) : ‖complexCorr μ X Y‖ ≤ 1 := by
  rw [complexCorr_def]; set d : ℝ := √(∫ ω, ‖X ω‖ ^ 2 ∂μ) * √(∫ ω, ‖Y ω‖ ^ 2 ∂μ)
  by_cases hd : d = 0
  · simp [hd]
  · have hd_pos : 0 < d := lt_of_le_of_ne (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (Ne.symm hd)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos, div_le_one hd_pos]
    calc ‖∫ ω, X ω * star (Y ω) ∂μ‖ ≤ ∫ ω, ‖X ω * star (Y ω)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            simp only [norm_mul, norm_star])
      _ ≤ (∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (∫ ω, ‖Y ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          integral_mul_le_Lp_mul_Lq_of_nonneg (by rw [Real.holderConjugate_iff]; norm_num)
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (by simpa using hX.norm) (by simpa using hY.norm)
      _ = d := by simp_rw [rpow_two, ← sqrt_eq_rpow]; rfl

/-- Positive real scaling invariance of `complexCorr`. -/
theorem complexCorr_const_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (X Y : Ω → ℂ) :
    complexCorr μ (fun ω ↦ (a : ℂ) * X ω) (fun ω ↦ (b : ℂ) * Y ω) = complexCorr μ X Y := by
  have hsq : ∀ {c : ℝ}, 0 < c → ∀ Z : Ω → ℂ,
      √(∫ ω, ‖(c : ℂ) * Z ω‖ ^ 2 ∂μ) = c * √(∫ ω, ‖Z ω‖ ^ 2 ∂μ) := fun {c} hc Z ↦ by
    rw [show (fun ω ↦ ‖(c : ℂ) * Z ω‖ ^ 2) = fun ω ↦ c ^ 2 * ‖Z ω‖ ^ 2 from funext fun ω ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, mul_pow],
      integral_const_mul, sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
  rw [complexCorr_def, complexCorr_def, show (∫ ω, ((a : ℂ) * X ω) * star ((b : ℂ) * Y ω) ∂μ) =
        ((a * b : ℝ) : ℂ) * ∫ ω, X ω * star (Y ω) ∂μ from by
      rw [show (fun ω ↦ ((a : ℂ) * X ω) * star ((b : ℂ) * Y ω)) =
        fun ω ↦ ((a * b : ℝ) : ℂ) * (X ω * star (Y ω)) from funext fun ω ↦ by
          simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring,
        integral_const_mul], hsq ha X, hsq hb Y,
    show ((a * √(∫ ω, ‖X ω‖ ^ 2 ∂μ) * (b * √(∫ ω, ‖Y ω‖ ^ 2 ∂μ)) : ℝ) : ℂ) =
        ((a * b : ℝ) : ℂ) * ((√(∫ ω, ‖X ω‖ ^ 2 ∂μ) * √(∫ ω, ‖Y ω‖ ^ 2 ∂μ) : ℝ) : ℂ) by
      push_cast; ring, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (mul_pos ha hb).ne')]

/-- Bridge to `TauCeti.Probability.properComplexGaussianMeasure`: for a centered $2$-channel
proper complex Gaussian with covariance `corrCovMatrix2 σ₁₁ σ₂₂ ρc`, `complexCorr` equals `ρc`. -/
theorem complexCorr_properComplexGaussianMeasure_corrCovMatrix2 {σ₁₁ σ₂₂ : ℝ}
    (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    complexCorr (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
      (corrCovMatrix2 σ₁₁ σ₂₂ ρc)) (fun y ↦ y 0) (fun y ↦ y 1) = ρc := by
  have hS := ((posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρc).mpr ⟨h₁, h₂, hρ⟩).posSemidef
  have h01 := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hS 0 1
  have h00 := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hS 0
  have h11 := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hS 1
  simp only [Pi.zero_apply, sub_zero, corrCovMatrix2_apply_zero_one, Complex.ofReal_re,
    corrCovMatrix2_apply_zero_zero, corrCovMatrix2_apply_one_one] at h01 h00 h11
  rw [complexCorr_def, h01, h00, h11, ← sqrt_mul h₁.le]
  exact mul_div_cancel_left₀ ρc (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (mul_pos h₁ h₂)).ne')

/-! ### Section 6: Active Non-Vacuity Witnesses -/

/-- Positive non-vacuity witness for `IsComplexPosDef2`. -/
theorem exists_isComplexPosDef2 : ∃ x : (ℝ × ℝ) × ℂ, IsComplexPosDef2 x :=
  ⟨((1, 1), 0), by norm_num [isComplexPosDef2_def]⟩

/-- Negative non-tautology witness for `IsComplexPosDef2`. -/
theorem exists_not_isComplexPosDef2 : ∃ x : (ℝ × ℝ) × ℂ, ¬ IsComplexPosDef2 x :=
  ⟨((1, 1), 1), by norm_num [isComplexPosDef2_def]⟩

/-- Positive non-vacuity witness for `corrCovMatrix2` positive definiteness. -/
theorem exists_posDef_corrCovMatrix2 :
    ∃ σ₁₁ σ₂₂ : ℝ, ∃ ρc : ℂ, (corrCovMatrix2 σ₁₁ σ₂₂ ρc).PosDef :=
  ⟨1, 1, 0, (posDef_corrCovMatrix2_iff 1 1 0).mpr (by norm_num)⟩

/-- Negative sharpness witness for `corrCovMatrix2` positive definiteness at `‖ρc‖ = 1`. -/
theorem exists_not_posDef_corrCovMatrix2 :
    ∃ σ₁₁ σ₂₂ : ℝ, ∃ ρc : ℂ, ¬ (corrCovMatrix2 σ₁₁ σ₂₂ ρc).PosDef :=
  ⟨1, 1, 1, by simp [posDef_corrCovMatrix2_iff]⟩

/-- Active witness: `scaledComplexWishart2Measure 2 1` is a probability measure. -/
theorem isProbabilityMeasure_scaledComplexWishart2Measure_two_one :
    IsProbabilityMeasure (scaledComplexWishart2Measure 2 (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  isProbabilityMeasure_scaledComplexWishart2Measure (by norm_num) Matrix.PosDef.one

/-- Active witness: `complexCorr` attains a strictly interior value in the open unit disk. -/
theorem exists_complexCorr_strict_unitDisk :
    ∃ μ : Measure (Fin 2 → ℂ), IsProbabilityMeasure μ ∧
      0 < ‖complexCorr μ (fun y ↦ y 0) (fun y ↦ y 1)‖ ∧
      ‖complexCorr μ (fun y ↦ y 0) (fun y ↦ y 1)‖ < 1 := by
  refine ⟨TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
    (corrCovMatrix2 1 1 (1 / 2 : ℂ)), inferInstance, ?_, ?_⟩ <;>
  · rw [complexCorr_properComplexGaussianMeasure_corrCovMatrix2 zero_lt_one zero_lt_one
      (by norm_num)]; norm_num

end ProbabilityTheory
