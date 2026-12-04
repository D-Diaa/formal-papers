module

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Non-Stationary Paciorek–Schervish Gaussian and Matérn Kernels

Non-stationary anisotropic generalizations of the squared-exponential (Gaussian) and
Matérn-$C^2$ ($\nu = 3/2$) covariance kernels on $\mathbb{R}^n$ parameterized by a spatially
varying field $\Sigma : \mathbb{R}^n \to \mathrm{Mat}_n(\mathbb{R})$ of symmetric positive-definite
local kernel matrices, via the Paciorek–Schervish quadratic form and determinant prefactor.

## Main declarations

* `ProbabilityTheory.avgLengthScale`: arithmetic mean
  $\Sigma_{ij} = \frac{1}{2}(\Sigma(x_i) + \Sigma(x_j))$ of local covariance matrices, with
  symmetry, idempotence, and positive definiteness.
* `ProbabilityTheory.paciorekPrefactor`: determinant normalization prefactor
  $|\Sigma(x_i)|^{1/4} |\Sigma(x_j)|^{1/4} / |\Sigma_{ij}|^{1/2}$.
* `ProbabilityTheory.paciorekQuadForm`: non-stationary Mahalanobis-type quadratic form
  $Q_{ij} = (x_i - x_j)^{\top} \Sigma_{ij}^{-1} (x_i - x_j)$.
* `ProbabilityTheory.paciorekGaussianKernel`, `ProbabilityTheory.posSemidef_paciorekGaussianKernel`:
  Paciorek–Schervish non-stationary Gaussian kernel and its unconditional positive semidefiniteness
  for all $s \ge 0$, proved via explicit Gaussian feature integration for $s > 0$ and pointwise
  limit as $s \to 0^+$.
* `ProbabilityTheory.paciorekMaternC2Kernel`, `ProbabilityTheory.posSemidef_paciorekMaternC2Kernel`:
  Paciorek–Schervish non-stationary Matérn-$C^2$ kernel and its unconditional positive
  semidefiniteness for all $c \ge 0$, proved via Gaussian scale-mixture subordination.
* `ProbabilityTheory.exists_paciorekQuadForm_triangle_violation`: explicit witness showing that
  neither $Q_{ij}$ nor $\sqrt{Q_{ij}}$ satisfies the triangle inequality when $\Sigma$ varies
  spatially.
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped Matrix RealInnerProductSpace

/-! ### 1. Averaged Local Kernel Matrix and Determinant Prefactor -/

/-- The averaged local covariance matrix
$\Sigma_{ij} = \frac{1}{2}(\Sigma(x_i) + \Sigma(x_j))$ at two points $x_i, x_j \in \Omega$. -/
noncomputable def avgLengthScale {Ω : Type*} {n : ℕ}
    (SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (SigmaMat xᵢ + SigmaMat xⱼ)

/-- Unapplied definitional equation for `avgLengthScale`. -/
theorem avgLengthScale_def {Ω : Type*} {n : ℕ}
    (SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Ω) :
    avgLengthScale SigmaMat xᵢ xⱼ = (1 / 2 : ℝ) • (SigmaMat xᵢ + SigmaMat xⱼ) := by rfl

/-- Entrywise evaluation of `avgLengthScale`. -/
@[simp, grind =]
theorem avgLengthScale_apply {Ω : Type*} {n : ℕ}
    (SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Ω) (a b : Fin n) :
    avgLengthScale SigmaMat xᵢ xⱼ a b = (1 / 2 : ℝ) * (SigmaMat xᵢ a b + SigmaMat xⱼ a b) := by
  rw [avgLengthScale_def]
  simp

/-- Symmetry of `avgLengthScale` in its two spatial arguments. -/
theorem avgLengthScale_symm {Ω : Type*} {n : ℕ}
    (SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Ω) :
    avgLengthScale SigmaMat xᵢ xⱼ = avgLengthScale SigmaMat xⱼ xᵢ := by
  rw [avgLengthScale_def, avgLengthScale_def, add_comm]

/-- On the diagonal $x_i = x_j = x$, `avgLengthScale` reduces to $\Sigma(x)$. -/
@[simp, grind =]
theorem avgLengthScale_self {Ω : Type*} {n : ℕ}
    (SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ) (x : Ω) :
    avgLengthScale SigmaMat x x = SigmaMat x := by
  rw [avgLengthScale_def, ← two_smul ℝ (SigmaMat x), smul_smul]
  norm_num

/-- For a constant matrix field, `avgLengthScale` equals the constant matrix. -/
theorem avgLengthScale_const {Ω : Type*} {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Ω) :
    avgLengthScale (fun _ ↦ S) xᵢ xⱼ = S :=
  avgLengthScale_self (fun _ ↦ S) xᵢ

/-- If $\Sigma(x_i)$ and $\Sigma(x_j)$ are symmetric positive definite, so is their average
`avgLengthScale SigmaMat xᵢ xⱼ`. -/
theorem posDef_avgLengthScale_of_posDef {Ω : Type*} {n : ℕ}
    {SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ} {xᵢ xⱼ : Ω}
    (hᵢ : (SigmaMat xᵢ).PosDef) (hⱼ : (SigmaMat xⱼ).PosDef) :
    (avgLengthScale SigmaMat xᵢ xⱼ).PosDef := by
  rw [avgLengthScale_def]
  exact (hᵢ.add hⱼ).smul (by norm_num : (0 : ℝ) < 1 / 2)

/-- If $\Sigma(x)$ is symmetric positive definite everywhere, then `avgLengthScale SigmaMat xᵢ xⱼ`
is symmetric positive definite for all $x_i, x_j \in \Omega$. -/
theorem posDef_avgLengthScale {Ω : Type*} {n : ℕ}
    {SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef)
    (xᵢ xⱼ : Ω) : (avgLengthScale SigmaMat xᵢ xⱼ).PosDef :=
  posDef_avgLengthScale_of_posDef (hSigma xᵢ) (hSigma xⱼ)

/-- The Paciorek–Schervish determinant normalization prefactor
$|\Sigma(x_i)|^{1/4} |\Sigma(x_j)|^{1/4} / |\Sigma_{ij}|^{1/2}$. -/
noncomputable def paciorekPrefactor {Ω : Type*} {n : ℕ}
    (SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Ω) : ℝ :=
  (SigmaMat xᵢ).det ^ (1 / 4 : ℝ) * (SigmaMat xⱼ).det ^ (1 / 4 : ℝ) /
    (avgLengthScale SigmaMat xᵢ xⱼ).det ^ (1 / 2 : ℝ)

/-- Definitional expansion of `paciorekPrefactor`. -/
theorem paciorekPrefactor_def {Ω : Type*} {n : ℕ}
    (SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Ω) :
    paciorekPrefactor SigmaMat xᵢ xⱼ =
      (SigmaMat xᵢ).det ^ (1 / 4 : ℝ) * (SigmaMat xⱼ).det ^ (1 / 4 : ℝ) /
        (avgLengthScale SigmaMat xᵢ xⱼ).det ^ (1 / 2 : ℝ) := by rfl

/-- Symmetry of `paciorekPrefactor` in its two spatial arguments. -/
theorem paciorekPrefactor_symm {Ω : Type*} {n : ℕ}
    (SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Ω) :
    paciorekPrefactor SigmaMat xᵢ xⱼ = paciorekPrefactor SigmaMat xⱼ xᵢ := by
  rw [paciorekPrefactor_def, paciorekPrefactor_def, avgLengthScale_symm,
    mul_comm ((SigmaMat xᵢ).det ^ (1 / 4 : ℝ))]

/-- On the diagonal $x_i = x_j = x$, `paciorekPrefactor` equals `1` whenever
`0 < (SigmaMat x).det`. -/
@[simp, grind =]
theorem paciorekPrefactor_self_of_det_pos {Ω : Type*} {n : ℕ}
    {SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ} {x : Ω} (hd : 0 < (SigmaMat x).det) :
    paciorekPrefactor SigmaMat x x = 1 := by
  rw [paciorekPrefactor_def, avgLengthScale_self, ← Real.rpow_add hd,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, div_self (Real.rpow_pos_of_pos hd _).ne']

/-- On the diagonal, `paciorekPrefactor` equals `1` whenever $\Sigma(x)$ is positive definite. -/
theorem paciorekPrefactor_self_of_posDef {Ω : Type*} {n : ℕ}
    {SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ} {x : Ω} (hx : (SigmaMat x).PosDef) :
    paciorekPrefactor SigmaMat x x = 1 :=
  paciorekPrefactor_self_of_det_pos hx.det_pos

/-- For a constant positive-definite matrix field, `paciorekPrefactor` is identically `1`. -/
theorem paciorekPrefactor_const {Ω : Type*} {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (xᵢ xⱼ : Ω) :
    paciorekPrefactor (fun _ ↦ S) xᵢ xⱼ = 1 := by
  rw [paciorekPrefactor_def, avgLengthScale_const, ← Real.rpow_add hS.det_pos,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, div_self (Real.rpow_pos_of_pos hS.det_pos _).ne']

/-- Strict positivity of `paciorekPrefactor` when $\Sigma$ is positive definite everywhere. -/
theorem paciorekPrefactor_pos {Ω : Type*} {n : ℕ}
    {SigmaMat : Ω → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef)
    (xᵢ xⱼ : Ω) : 0 < paciorekPrefactor SigmaMat xᵢ xⱼ := by
  rw [paciorekPrefactor_def]
  have h1 : 0 < (SigmaMat xᵢ).det := (hSigma xᵢ).det_pos
  have h2 : 0 < (SigmaMat xⱼ).det := (hSigma xⱼ).det_pos
  have h3 : 0 < (avgLengthScale SigmaMat xᵢ xⱼ).det := (posDef_avgLengthScale hSigma xᵢ xⱼ).det_pos
  positivity

/-! ### 2. Anisotropic Quadratic Form -/

/-- The non-stationary anisotropic quadratic form
$Q_{ij} = (x_i - x_j)^{\top} \Sigma_{ij}^{-1} (x_i - x_j)$ on $\mathbb{R}^n$. -/
noncomputable def paciorekQuadForm {n : ℕ}
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Fin n → ℝ) : ℝ :=
  (xᵢ - xⱼ) ⬝ᵥ ((avgLengthScale SigmaMat xᵢ xⱼ)⁻¹ *ᵥ (xᵢ - xⱼ))

/-- Definitional expansion of `paciorekQuadForm`. -/
theorem paciorekQuadForm_def {n : ℕ}
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Fin n → ℝ) :
    paciorekQuadForm SigmaMat xᵢ xⱼ =
      (xᵢ - xⱼ) ⬝ᵥ ((avgLengthScale SigmaMat xᵢ xⱼ)⁻¹ *ᵥ (xᵢ - xⱼ)) := by rfl

/-- On the diagonal $x_i = x_j = x$, `paciorekQuadForm` vanishes. -/
@[simp, grind =]
theorem paciorekQuadForm_self {n : ℕ}
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    paciorekQuadForm SigmaMat x x = 0 := by
  rw [paciorekQuadForm_def]
  simp

/-- Symmetry of `paciorekQuadForm` in its two spatial arguments. -/
theorem paciorekQuadForm_symm {n : ℕ}
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Fin n → ℝ) :
    paciorekQuadForm SigmaMat xᵢ xⱼ = paciorekQuadForm SigmaMat xⱼ xᵢ := by
  rw [paciorekQuadForm_def, paciorekQuadForm_def, avgLengthScale_symm,
    ← neg_sub xⱼ xᵢ, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- For a constant matrix field `fun _ ↦ S`, `paciorekQuadForm` reduces to the stationary
quadratic form $(x_i - x_j)^{\top} S^{-1} (x_i - x_j)$. -/
theorem paciorekQuadForm_const {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Fin n → ℝ) :
    paciorekQuadForm (fun _ ↦ S) xᵢ xⱼ = (xᵢ - xⱼ) ⬝ᵥ (S⁻¹ *ᵥ (xᵢ - xⱼ)) := by
  rw [paciorekQuadForm_def, avgLengthScale_const]

/-- Nonnegativity of `paciorekQuadForm` when $\Sigma$ is positive definite everywhere. -/
theorem paciorekQuadForm_nonneg {n : ℕ}
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef)
    (xᵢ xⱼ : Fin n → ℝ) : 0 ≤ paciorekQuadForm SigmaMat xᵢ xⱼ := by
  rw [paciorekQuadForm_def]
  have hinv : (avgLengthScale SigmaMat xᵢ xⱼ)⁻¹.PosDef := (posDef_avgLengthScale hSigma xᵢ xⱼ).inv
  simpa using hinv.posSemidef.dotProduct_mulVec_nonneg (xᵢ - xⱼ)

/-- Strict positivity of `paciorekQuadForm` for distinct points $x_i \ne x_j$ when $\Sigma$
is positive definite everywhere. -/
theorem paciorekQuadForm_pos_of_ne {n : ℕ}
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef)
    {xᵢ xⱼ : Fin n → ℝ} (hne : xᵢ ≠ xⱼ) : 0 < paciorekQuadForm SigmaMat xᵢ xⱼ := by
  rw [paciorekQuadForm_def]
  have hinv : (avgLengthScale SigmaMat xᵢ xⱼ)⁻¹.PosDef := (posDef_avgLengthScale hSigma xᵢ xⱼ).inv
  have hsub : xᵢ - xⱼ ≠ 0 := sub_ne_zero.mpr hne
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hinv).2 hsub

/-- Characterization of the zero locus of `paciorekQuadForm`: $Q_{ij} = 0 \iff x_i = x_j$. -/
theorem paciorekQuadForm_eq_zero_iff {n : ℕ}
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef)
    (xᵢ xⱼ : Fin n → ℝ) : paciorekQuadForm SigmaMat xᵢ xⱼ = 0 ↔ xᵢ = xⱼ :=
  ⟨fun h ↦ by_contra fun hne ↦ (paciorekQuadForm_pos_of_ne hSigma hne).ne' h,
   fun h ↦ h ▸ paciorekQuadForm_self SigmaMat xᵢ⟩

/-! ### 3. Paciorek–Schervish Non-Stationary Gaussian Kernel -/

/-- The Paciorek–Schervish non-stationary Gaussian kernel
$K_{\mathrm{G}, s}(x_i, x_j) = |\Sigma(x_i)|^{1/4} |\Sigma(x_j)|^{1/4} |\Sigma_{ij}|^{-1/2}
\exp(-s Q_{ij})$. -/
noncomputable def paciorekGaussianKernel {n : ℕ}
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (xᵢ xⱼ : Fin n → ℝ) : ℝ :=
  paciorekPrefactor SigmaMat xᵢ xⱼ * Real.exp (-s * paciorekQuadForm SigmaMat xᵢ xⱼ)

/-- Unapplied definitional equation for `paciorekGaussianKernel`. -/
theorem paciorekGaussianKernel_def {n : ℕ}
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    paciorekGaussianKernel SigmaMat s = fun xᵢ xⱼ ↦
      paciorekPrefactor SigmaMat xᵢ xⱼ * Real.exp (-s * paciorekQuadForm SigmaMat xᵢ xⱼ) := by
  rfl

/-- Pointwise evaluation of `paciorekGaussianKernel`. -/
@[simp, grind =]
theorem paciorekGaussianKernel_apply {n : ℕ}
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (xᵢ xⱼ : Fin n → ℝ) :
    paciorekGaussianKernel SigmaMat s xᵢ xⱼ =
      paciorekPrefactor SigmaMat xᵢ xⱼ * Real.exp (-s * paciorekQuadForm SigmaMat xᵢ xⱼ) := by
  rfl

/-- Symmetry of `paciorekGaussianKernel` in its two spatial arguments. -/
theorem paciorekGaussianKernel_symm {n : ℕ}
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (xᵢ xⱼ : Fin n → ℝ) :
    paciorekGaussianKernel SigmaMat s xᵢ xⱼ = paciorekGaussianKernel SigmaMat s xⱼ xᵢ := by
  rw [paciorekGaussianKernel_apply, paciorekGaussianKernel_apply,
    paciorekPrefactor_symm, paciorekQuadForm_symm]

/-- On the diagonal, `paciorekGaussianKernel` equals `1` whenever $\Sigma(x)$ is positive
definite. -/
theorem paciorekGaussianKernel_self_of_posDef {n : ℕ}
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hx : (SigmaMat x).PosDef) (s : ℝ) :
    paciorekGaussianKernel SigmaMat s x x = 1 := by
  rw [paciorekGaussianKernel_apply, paciorekPrefactor_self_of_posDef hx,
    paciorekQuadForm_self]
  norm_num

/-- For a constant positive-definite matrix field, `paciorekGaussianKernel` reduces to the
stationary anisotropic Gaussian kernel. -/
theorem paciorekGaussianKernel_const {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (s : ℝ) (xᵢ xⱼ : Fin n → ℝ) :
    paciorekGaussianKernel (fun _ ↦ S) s xᵢ xⱼ =
      Real.exp (-s * ((xᵢ - xⱼ) ⬝ᵥ (S⁻¹ *ᵥ (xᵢ - xⱼ)))) := by
  rw [paciorekGaussianKernel_apply, paciorekPrefactor_const hS, one_mul, paciorekQuadForm_const]

/-! #### Gaussian Feature Integral and Positive Semidefiniteness -/

private noncomputable def gaussianFeature {n : ℕ}
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (x : Fin n → ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * s / Real.pi) ^ ((n : ℝ) / 4) * (SigmaMat x).det ^ (-(1 / 4 : ℝ)) *
    Real.exp (-2 * s * ((u.ofLp - x) ⬝ᵥ ((SigmaMat x)⁻¹ *ᵥ (u.ofLp - x))))

private lemma inv_add_inv_eq_inv_mul_add_mul_inv {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) :
    A₁⁻¹ + A₂⁻¹ = A₁⁻¹ * (A₁ + A₂) * A₂⁻¹ := by
  have hu₁ : IsUnit A₁.det := h₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit A₂.det := h₂.det_pos.ne'.isUnit
  calc A₁⁻¹ + A₂⁻¹
      = A₁⁻¹ * (A₁ * A₂⁻¹) + (A₁⁻¹ * A₂) * A₂⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₁, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu₂, Matrix.mul_one, add_comm]
    _ = A₁⁻¹ * (A₁ * A₂⁻¹) + A₁⁻¹ * (A₂ * A₂⁻¹) := by rw [Matrix.mul_assoc]
    _ = A₁⁻¹ * (A₁ * A₂⁻¹ + A₂ * A₂⁻¹) := by rw [← Matrix.mul_add]
    _ = A₁⁻¹ * ((A₁ + A₂) * A₂⁻¹) := by rw [Matrix.add_mul]
    _ = A₁⁻¹ * (A₁ + A₂) * A₂⁻¹ := by rw [Matrix.mul_assoc]

private lemma inv_inv_add_inv_eq_mul_inv_mul {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) :
    (A₁⁻¹ + A₂⁻¹)⁻¹ = A₂ * (A₁ + A₂)⁻¹ * A₁ := by
  have hu₁ : IsUnit A₁.det := h₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit A₂.det := h₂.det_pos.ne'.isUnit
  rw [inv_add_inv_eq_inv_mul_add_mul_inv h₁ h₂,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hu₂, Matrix.nonsing_inv_nonsing_inv _ hu₁,
    Matrix.mul_assoc]

private lemma quadForm_complete_square {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef)
    {s : ℝ} (hs : 0 < s) (u x y : Fin n → ℝ) :
    let P₁ : Matrix (Fin n) (Fin n) ℝ := (4 * s) • A₁⁻¹;
    let P₂ : Matrix (Fin n) (Fin n) ℝ := (4 * s) • A₂⁻¹;
    let P₁₂ : Matrix (Fin n) (Fin n) ℝ := P₁ + P₂;
    let m : Fin n → ℝ := P₁₂⁻¹ *ᵥ (P₁ *ᵥ x + P₂ *ᵥ y);
    -2 * s * ((u - x) ⬝ᵥ (A₁⁻¹ *ᵥ (u - x))) - 2 * s * ((u - y) ⬝ᵥ (A₂⁻¹ *ᵥ (u - y))) =
      -((u - m) ⬝ᵥ (P₁₂ *ᵥ (u - m))) / 2 -
        s * ((x - y) ⬝ᵥ (((1 / 2 : ℝ) • (A₁ + A₂))⁻¹ *ᵥ (x - y))) := by
  intro P₁ P₂ P₁₂ m
  have hs4 : 4 * s ≠ 0 := by positivity
  have hP₁_symm : P₁ᵀ = P₁ := by
    change (4 * s) • A₁⁻¹ᵀ = (4 * s) • A₁⁻¹
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, h₁.inv.isHermitian.eq]
  have hP₂_symm : P₂ᵀ = P₂ := by
    change (4 * s) • A₂⁻¹ᵀ = (4 * s) • A₂⁻¹
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, h₂.inv.isHermitian.eq]
  have hP₁₂_posDef : P₁₂.PosDef := (h₁.inv.smul (by positivity)).add (h₂.inv.smul (by positivity))
  have hP₁₂_symm : P₁₂ᵀ = P₁₂ := hP₁₂_posDef.isHermitian.eq
  have hP₁₂_unit : IsUnit P₁₂.det := hP₁₂_posDef.det_pos.ne'.isUnit
  have hP₁₂_m : P₁₂ *ᵥ m = P₁ *ᵥ x + P₂ *ᵥ y := by
    dsimp [m]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP₁₂_unit, Matrix.one_mulVec]
  have hsym_dot : ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (_ : Qᵀ = Q) (a b : Fin n → ℝ),
      a ⬝ᵥ (Q *ᵥ b) = b ⬝ᵥ (Q *ᵥ a) := fun Q hQ a b ↦ by
    calc a ⬝ᵥ (Q *ᵥ b)
        = (a ᵥ* Q) ⬝ᵥ b := Matrix.dotProduct_mulVec a Q b
      _ = (a ᵥ* Qᵀ) ⬝ᵥ b := by rw [hQ]
      _ = (Q *ᵥ a) ⬝ᵥ b := by rw [Matrix.vecMul_transpose]
      _ = b ⬝ᵥ (Q *ᵥ a) := dotProduct_comm _ _
  have hmulVec_dot : ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (_ : Qᵀ = Q) (a b : Fin n → ℝ),
      (Q *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Q *ᵥ b) := fun Q hQ a b ↦ by
    rw [dotProduct_comm, hsym_dot Q hQ]
  -- Algebraic expansion of the quadratic form in `u`
  have hquad_u :
      (u - x) ⬝ᵥ (P₁ *ᵥ (u - x)) + (u - y) ⬝ᵥ (P₂ *ᵥ (u - y)) =
        (u - m) ⬝ᵥ (P₁₂ *ᵥ (u - m)) +
          (x ⬝ᵥ (P₁ *ᵥ x) + y ⬝ᵥ (P₂ *ᵥ y) - (P₁ *ᵥ x + P₂ *ᵥ y) ⬝ᵥ m) := by
    have h1 : (u - x) ⬝ᵥ (P₁ *ᵥ (u - x)) =
        u ⬝ᵥ (P₁ *ᵥ u) - 2 * (u ⬝ᵥ (P₁ *ᵥ x)) + x ⬝ᵥ (P₁ *ᵥ x) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hsym : x ⬝ᵥ (P₁ *ᵥ u) = u ⬝ᵥ (P₁ *ᵥ x) := hsym_dot P₁ hP₁_symm x u
      rw [hsym]; ring
    have h2 : (u - y) ⬝ᵥ (P₂ *ᵥ (u - y)) =
        u ⬝ᵥ (P₂ *ᵥ u) - 2 * (u ⬝ᵥ (P₂ *ᵥ y)) + y ⬝ᵥ (P₂ *ᵥ y) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hsym : y ⬝ᵥ (P₂ *ᵥ u) = u ⬝ᵥ (P₂ *ᵥ y) := hsym_dot P₂ hP₂_symm y u
      rw [hsym]; ring
    have h3 : (u - m) ⬝ᵥ (P₁₂ *ᵥ (u - m)) =
        u ⬝ᵥ (P₁₂ *ᵥ u) - 2 * (u ⬝ᵥ (P₁ *ᵥ x + P₂ *ᵥ y)) + (P₁ *ᵥ x + P₂ *ᵥ y) ⬝ᵥ m := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hsym : m ⬝ᵥ (P₁₂ *ᵥ u) = u ⬝ᵥ (P₁₂ *ᵥ m) := hsym_dot P₁₂ hP₁₂_symm m u
      rw [hsym, hP₁₂_m, dotProduct_comm m]; ring
    have h12 : u ⬝ᵥ (P₁ *ᵥ u) + u ⬝ᵥ (P₂ *ᵥ u) = u ⬝ᵥ (P₁₂ *ᵥ u) := by
      dsimp [P₁₂]
      rw [Matrix.add_mulVec, dotProduct_add]
    have hlin : u ⬝ᵥ (P₁ *ᵥ x) + u ⬝ᵥ (P₂ *ᵥ y) = u ⬝ᵥ (P₁ *ᵥ x + P₂ *ᵥ y) := by
      rw [dotProduct_add]
    linarith
  -- Matrix identities simplifying the remainder term in `(x, y)`
  let M : Matrix (Fin n) (Fin n) ℝ := (A₁ + A₂)⁻¹
  have hu₁ : IsUnit A₁.det := h₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit A₂.det := h₂.det_pos.ne'.isUnit
  have hu₁₂ : IsUnit (A₁ + A₂).det := (h₁.add h₂).det_pos.ne'.isUnit
  have hM_symm : Mᵀ = M := (h₁.add h₂).inv.isHermitian.eq
  have hP₁₂_eq : P₁₂ = (4 * s) • (A₁⁻¹ + A₂⁻¹) := by
    dsimp [P₁₂, P₁, P₂]; rw [← smul_add]
  have inv_smul_posDef : ∀ (c : ℝ) (_ : c ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ) (_ : B.PosDef),
      (c • B)⁻¹ = c⁻¹ • B⁻¹ := fun c hc B hB ↦ by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hB.det_pos.ne'.isUnit]
  have hS_eq₁ : P₁₂⁻¹ = (4 * s)⁻¹ • (A₂ * M * A₁) := by
    rw [hP₁₂_eq, inv_smul_posDef (4 * s) hs4 _ (h₁.inv.add h₂.inv),
      inv_inv_add_inv_eq_mul_inv_mul h₁ h₂]
  have hS_eq₂ : P₁₂⁻¹ = (4 * s)⁻¹ • (A₁ * M * A₂) := by
    rw [hP₁₂_eq, inv_smul_posDef (4 * s) hs4 _ (h₁.inv.add h₂.inv), add_comm A₁⁻¹ A₂⁻¹,
      inv_inv_add_inv_eq_mul_inv_mul h₂ h₁, add_comm A₂ A₁]
  have hAM_sum : A₁ * M + A₂ * M = 1 := by
    rw [← Matrix.add_mul]
    exact Matrix.mul_nonsing_inv _ hu₁₂
  have hP₁SP₁ : P₁ - P₁ * P₁₂⁻¹ * P₁ = (4 * s) • M := by
    have hSP₁ : P₁₂⁻¹ * P₁ = A₂ * M := by
      rw [hS_eq₁]
      dsimp [P₁]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs4, one_smul]
      calc A₂ * M * A₁ * A₁⁻¹
          = A₂ * M * (A₁ * A₁⁻¹) := by simp only [Matrix.mul_assoc]
        _ = A₂ * M := by rw [Matrix.mul_nonsing_inv _ hu₁, Matrix.mul_one]
    calc P₁ - P₁ * P₁₂⁻¹ * P₁
        = P₁ * 1 - P₁ * (P₁₂⁻¹ * P₁) := by rw [Matrix.mul_one, Matrix.mul_assoc]
      _ = P₁ * (1 - A₂ * M) := by rw [hSP₁, ← Matrix.mul_sub]
      _ = P₁ * (A₁ * M) := by
          have : (1 : Matrix (Fin n) (Fin n) ℝ) - A₂ * M = A₁ * M :=
            sub_eq_iff_eq_add.mpr hAM_sum.symm
          rw [this]
      _ = ((4 * s) • A₁⁻¹) * (A₁ * M) := rfl
      _ = (4 * s) • M := by
          rw [Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₁, Matrix.one_mul]
  have hP₂SP₂ : P₂ - P₂ * P₁₂⁻¹ * P₂ = (4 * s) • M := by
    have hSP₂ : P₁₂⁻¹ * P₂ = A₁ * M := by
      rw [hS_eq₂]
      dsimp [P₂]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs4, one_smul]
      calc A₁ * M * A₂ * A₂⁻¹
          = A₁ * M * (A₂ * A₂⁻¹) := by simp only [Matrix.mul_assoc]
        _ = A₁ * M := by rw [Matrix.mul_nonsing_inv _ hu₂, Matrix.mul_one]
    calc P₂ - P₂ * P₁₂⁻¹ * P₂
        = P₂ * 1 - P₂ * (P₁₂⁻¹ * P₂) := by rw [Matrix.mul_one, Matrix.mul_assoc]
      _ = P₂ * (1 - A₁ * M) := by rw [hSP₂, ← Matrix.mul_sub]
      _ = P₂ * (A₂ * M) := by
          have : (1 : Matrix (Fin n) (Fin n) ℝ) - A₁ * M = A₂ * M :=
            sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hAM_sum.symm)
          rw [this]
      _ = ((4 * s) • A₂⁻¹) * (A₂ * M) := rfl
      _ = (4 * s) • M := by
          rw [Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₂, Matrix.one_mul]
  have hP₁SP₂ : P₁ * P₁₂⁻¹ * P₂ = (4 * s) • M := by
    rw [hS_eq₂]
    dsimp [P₁, P₂]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [inv_mul_cancel₀ hs4, mul_one]
    congr 1
    calc A₁⁻¹ * (A₁ * M * A₂) * A₂⁻¹
        = (A₁⁻¹ * A₁) * M * (A₂ * A₂⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M := by
          rw [Matrix.nonsing_inv_mul _ hu₁, Matrix.mul_nonsing_inv _ hu₂,
            Matrix.one_mul, Matrix.mul_one]
  have hP₂SP₁ : P₂ * P₁₂⁻¹ * P₁ = (4 * s) • M := by
    rw [hS_eq₁]
    dsimp [P₁, P₂]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [inv_mul_cancel₀ hs4, mul_one]
    congr 1
    calc A₂⁻¹ * (A₂ * M * A₁) * A₁⁻¹
        = (A₂⁻¹ * A₂) * M * (A₁ * A₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M := by
          rw [Matrix.nonsing_inv_mul _ hu₂, Matrix.mul_nonsing_inv _ hu₁,
            Matrix.one_mul, Matrix.mul_one]
  have hrem :
      x ⬝ᵥ (P₁ *ᵥ x) + y ⬝ᵥ (P₂ *ᵥ y) - (P₁ *ᵥ x + P₂ *ᵥ y) ⬝ᵥ m =
        (4 * s) * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) := by
    have hm_expand :
        (P₁ *ᵥ x + P₂ *ᵥ y) ⬝ᵥ m =
          x ⬝ᵥ ((P₁ * P₁₂⁻¹ * P₁) *ᵥ x) + x ⬝ᵥ ((P₁ * P₁₂⁻¹ * P₂) *ᵥ y) +
            y ⬝ᵥ ((P₂ * P₁₂⁻¹ * P₁) *ᵥ x) + y ⬝ᵥ ((P₂ * P₁₂⁻¹ * P₂) *ᵥ y) := by
      dsimp [m]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have ha : (P₁ *ᵥ x) ⬝ᵥ (P₁₂⁻¹ *ᵥ (P₁ *ᵥ x)) = x ⬝ᵥ ((P₁ * P₁₂⁻¹ * P₁) *ᵥ x) := by
        rw [hmulVec_dot P₁ hP₁_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hb : (P₁ *ᵥ x) ⬝ᵥ (P₁₂⁻¹ *ᵥ (P₂ *ᵥ y)) = x ⬝ᵥ ((P₁ * P₁₂⁻¹ * P₂) *ᵥ y) := by
        rw [hmulVec_dot P₁ hP₁_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hc : (P₂ *ᵥ y) ⬝ᵥ (P₁₂⁻¹ *ᵥ (P₁ *ᵥ x)) = y ⬝ᵥ ((P₂ * P₁₂⁻¹ * P₁) *ᵥ x) := by
        rw [hmulVec_dot P₂ hP₂_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hd : (P₂ *ᵥ y) ⬝ᵥ (P₁₂⁻¹ *ᵥ (P₂ *ᵥ y)) = y ⬝ᵥ ((P₂ * P₁₂⁻¹ * P₂) *ᵥ y) := by
        rw [hmulVec_dot P₂ hP₂_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [ha, hb, hc, hd]; ring
    have hdiff_x : x ⬝ᵥ (P₁ *ᵥ x) - x ⬝ᵥ ((P₁ * P₁₂⁻¹ * P₁) *ᵥ x) =
        (4 * s) * (x ⬝ᵥ (M *ᵥ x)) := by
      rw [← dotProduct_sub, ← Matrix.sub_mulVec, hP₁SP₁, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    have hdiff_y : y ⬝ᵥ (P₂ *ᵥ y) - y ⬝ᵥ ((P₂ * P₁₂⁻¹ * P₂) *ᵥ y) =
        (4 * s) * (y ⬝ᵥ (M *ᵥ y)) := by
      rw [← dotProduct_sub, ← Matrix.sub_mulVec, hP₂SP₂, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    have hcross₁ : x ⬝ᵥ ((P₁ * P₁₂⁻¹ * P₂) *ᵥ y) = (4 * s) * (x ⬝ᵥ (M *ᵥ y)) := by
      rw [hP₁SP₂, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hcross₂ : y ⬝ᵥ ((P₂ * P₁₂⁻¹ * P₁) *ᵥ x) = (4 * s) * (x ⬝ᵥ (M *ᵥ y)) := by
      rw [hP₂SP₁, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hsym_dot M hM_symm]
    have hxy_quad : (x - y) ⬝ᵥ (M *ᵥ (x - y)) =
        x ⬝ᵥ (M *ᵥ x) - 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hsym : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := hsym_dot M hM_symm y x
      rw [hsym]; ring
    rw [hxy_quad]
    calc x ⬝ᵥ (P₁ *ᵥ x) + y ⬝ᵥ (P₂ *ᵥ y) - (P₁ *ᵥ x + P₂ *ᵥ y) ⬝ᵥ m
        = (x ⬝ᵥ (P₁ *ᵥ x) - x ⬝ᵥ ((P₁ * P₁₂⁻¹ * P₁) *ᵥ x)) +
            (y ⬝ᵥ (P₂ *ᵥ y) - y ⬝ᵥ ((P₂ * P₁₂⁻¹ * P₂) *ᵥ y)) -
              x ⬝ᵥ ((P₁ * P₁₂⁻¹ * P₂) *ᵥ y) - y ⬝ᵥ ((P₂ * P₁₂⁻¹ * P₁) *ᵥ x) := by
          rw [hm_expand]; ring
      _ = (4 * s) * (x ⬝ᵥ (M *ᵥ x) - 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y)) := by
          rw [hdiff_x, hdiff_y, hcross₁, hcross₂]; ring
  have hleft :
      -2 * s * ((u - x) ⬝ᵥ (A₁⁻¹ *ᵥ (u - x))) - 2 * s * ((u - y) ⬝ᵥ (A₂⁻¹ *ᵥ (u - y))) =
        -((u - x) ⬝ᵥ (P₁ *ᵥ (u - x)) + (u - y) ⬝ᵥ (P₂ *ᵥ (u - y))) / 2 := by
    dsimp [P₁, P₂]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have havg_inv : ((1 / 2 : ℝ) • (A₁ + A₂))⁻¹ = (2 : ℝ) • M := by
    rw [inv_smul_posDef (1 / 2 : ℝ) (by norm_num) _ (h₁.add h₂)]
    norm_num [M]
  rw [hleft, hquad_u, hrem, havg_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma gaussianFeature_mul_eq_pdf {n : ℕ}
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef)
    {s : ℝ} (hs : 0 < s) (x y : Fin n → ℝ) :
    let P₁ : Matrix (Fin n) (Fin n) ℝ := (4 * s) • (SigmaMat x)⁻¹
    let P₂ : Matrix (Fin n) (Fin n) ℝ := (4 * s) • (SigmaMat y)⁻¹
    let P₁₂ : Matrix (Fin n) (Fin n) ℝ := P₁ + P₂
    let S : Matrix (Fin n) (Fin n) ℝ := P₁₂⁻¹
    let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (S *ᵥ (P₁ *ᵥ x + P₂ *ᵥ y))
    ∀ u : EuclideanSpace ℝ (Fin n),
      gaussianFeature SigmaMat s x u * gaussianFeature SigmaMat s y u =
        paciorekGaussianKernel SigmaMat s x y *
          TauCeti.Probability.multivariateGaussianPDFReal m S u := by
  intro P₁ P₂ P₁₂ S m u
  have hP₁₂_posDef : P₁₂.PosDef :=
    ((hSigma x).inv.smul (by positivity)).add ((hSigma y).inv.smul (by positivity))
  have hP₁₂_unit : IsUnit P₁₂.det := hP₁₂_posDef.det_pos.ne'.isUnit
  have hA_avg : avgLengthScale SigmaMat x y = (1 / 2 : ℝ) • (SigmaMat x + SigmaMat y) := rfl
  have hdet_x : 0 < (SigmaMat x).det := (hSigma x).det_pos
  have hdet_y : 0 < (SigmaMat y).det := (hSigma y).det_pos
  have hdet_avg : 0 < (avgLengthScale SigmaMat x y).det :=
    (posDef_avgLengthScale hSigma x y).det_pos
  -- Determinant relation between `S = P₁₂⁻¹` and `SigmaMat x`, `SigmaMat y`, `avgLengthScale`
  have hP₁₂_eq : P₁₂ =
    (8 * s) • ((SigmaMat x)⁻¹ * avgLengthScale SigmaMat x y * (SigmaMat y)⁻¹) := by
    have hsum : SigmaMat x + SigmaMat y = (2 : ℝ) • avgLengthScale SigmaMat x y := by
      rw [hA_avg, smul_smul]; norm_num
    dsimp [P₁₂, P₁, P₂]
    rw [← smul_add, inv_add_inv_eq_inv_mul_add_mul_inv (hSigma x) (hSigma y), hsum,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1; ring
  have hdet_S :
      S.det = (8 * s) ^ (-(n : ℝ)) * (SigmaMat x).det * (SigmaMat y).det *
        (avgLengthScale SigmaMat x y).det⁻¹ := by
    dsimp [S]
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hP₁₂_eq, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, Ring.inverse_eq_inv,
      mul_inv, mul_inv, mul_inv, inv_inv, inv_inv,
      ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    ring
  have hdet_S_rpow :
      S.det ^ (-(1 : ℝ) / 2) =
        (8 * s) ^ ((n : ℝ) / 2) * (SigmaMat x).det ^ (-(1 / 2 : ℝ)) *
          (SigmaMat y).det ^ (-(1 / 2 : ℝ)) * (avgLengthScale SigmaMat x y).det ^ (1 / 2 : ℝ) := by
    rw [hdet_S,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), Real.inv_rpow hdet_avg.le,
      ← Real.rpow_neg hdet_avg.le]
    congr 1
    · congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  have hpref_eq :
      (4 * s / Real.pi) ^ ((n : ℝ) / 4) * (SigmaMat x).det ^ (-(1 / 4 : ℝ)) *
          ((4 * s / Real.pi) ^ ((n : ℝ) / 4) * (SigmaMat y).det ^ (-(1 / 4 : ℝ))) =
        paciorekPrefactor SigmaMat x y *
          ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) := by
    rw [paciorekPrefactor_def, Fintype.card_fin, hdet_S_rpow]
    have hpow_pi :
        (4 * s / Real.pi) ^ ((n : ℝ) / 4) * (4 * s / Real.pi) ^ ((n : ℝ) / 4) =
          (2 * Real.pi) ^ (-(n : ℝ) / 2) * (8 * s) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity), show (n : ℝ) / 4 + (n : ℝ) / 4 = (n : ℝ) / 2 by ring,
        show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
        inv_mul_eq_div, ← Real.div_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    have hpow_x : (SigmaMat x).det ^ (1 / 4 : ℝ) * (SigmaMat x).det ^ (-(1 / 2 : ℝ)) =
        (SigmaMat x).det ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hdet_x]; congr 1; ring
    have hpow_y : (SigmaMat y).det ^ (1 / 4 : ℝ) * (SigmaMat y).det ^ (-(1 / 2 : ℝ)) =
        (SigmaMat y).det ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hdet_y]; congr 1; ring
    have havg_ne : (avgLengthScale SigmaMat x y).det ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hdet_avg _).ne'
    calc (4 * s / Real.pi) ^ ((n : ℝ) / 4) * (SigmaMat x).det ^ (-(1 / 4 : ℝ)) *
            ((4 * s / Real.pi) ^ ((n : ℝ) / 4) * (SigmaMat y).det ^ (-(1 / 4 : ℝ)))
        = ((4 * s / Real.pi) ^ ((n : ℝ) / 4) * (4 * s / Real.pi) ^ ((n : ℝ) / 4)) *
            (SigmaMat x).det ^ (-(1 / 4 : ℝ)) * (SigmaMat y).det ^ (-(1 / 4 : ℝ)) := by ring
      _ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (8 * s) ^ ((n : ℝ) / 2)) *
            ((SigmaMat x).det ^ (1 / 4 : ℝ) * (SigmaMat x).det ^ (-(1 / 2 : ℝ))) *
            ((SigmaMat y).det ^ (1 / 4 : ℝ) * (SigmaMat y).det ^ (-(1 / 2 : ℝ))) := by
          rw [hpow_pi, hpow_x, hpow_y]
      _ = (SigmaMat x).det ^ (1 / 4 : ℝ) * (SigmaMat y).det ^ (1 / 4 : ℝ) /
            (avgLengthScale SigmaMat x y).det ^ (1 / 2 : ℝ) *
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
              ((8 * s) ^ ((n : ℝ) / 2) * (SigmaMat x).det ^ (-(1 / 2 : ℝ)) *
                (SigmaMat y).det ^ (-(1 / 2 : ℝ)) *
                (avgLengthScale SigmaMat x y).det ^ (1 / 2 : ℝ))) := by
          field_simp [havg_ne]
  -- Exponent relation via completing the square
  have hexp_eq :
      Real.exp (-2 * s * ((u.ofLp - x) ⬝ᵥ ((SigmaMat x)⁻¹ *ᵥ (u.ofLp - x)))) *
          Real.exp (-2 * s * ((u.ofLp - y) ⬝ᵥ ((SigmaMat y)⁻¹ *ᵥ (u.ofLp - y)))) =
        Real.exp (-s * paciorekQuadForm SigmaMat x y) *
          Real.exp (-⟪u - m, S⁻¹.toEuclideanLin (u - m)⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsq := quadForm_complete_square (hSigma x) (hSigma y) hs u.ofLp x y
    have hinner :
        ⟪u - m, S⁻¹.toEuclideanLin (u - m)⟫ = (u.ofLp - m.ofLp) ⬝ᵥ (P₁₂ *ᵥ (u.ofLp - m.ofLp)) := by
      have hSinv : S⁻¹ = P₁₂ := Matrix.nonsing_inv_nonsing_inv P₁₂ hP₁₂_unit
      rw [hSinv, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, WithLp.ofLp_sub]
      simp [dotProduct_comm]
    rw [hinner, paciorekQuadForm_def, hA_avg]
    dsimp only [m, S, P₁₂, P₁, P₂] at hsq ⊢
    rw [WithLp.ofLp_toLp]
    linarith
  dsimp [gaussianFeature]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, paciorekGaussianKernel_apply]
  calc ((4 * s / Real.pi) ^ ((n : ℝ) / 4) * (SigmaMat x).det ^ (-(1 / 4 : ℝ)) *
          Real.exp (-2 * s * ((u.ofLp - x) ⬝ᵥ ((SigmaMat x)⁻¹ *ᵥ (u.ofLp - x))))) *
        ((4 * s / Real.pi) ^ ((n : ℝ) / 4) * (SigmaMat y).det ^ (-(1 / 4 : ℝ)) *
          Real.exp (-2 * s * ((u.ofLp - y) ⬝ᵥ ((SigmaMat y)⁻¹ *ᵥ (u.ofLp - y)))))
      = ((4 * s / Real.pi) ^ ((n : ℝ) / 4) * (SigmaMat x).det ^ (-(1 / 4 : ℝ)) *
          ((4 * s / Real.pi) ^ ((n : ℝ) / 4) * (SigmaMat y).det ^ (-(1 / 4 : ℝ)))) *
        (Real.exp (-2 * s * ((u.ofLp - x) ⬝ᵥ ((SigmaMat x)⁻¹ *ᵥ (u.ofLp - x)))) *
          Real.exp (-2 * s * ((u.ofLp - y) ⬝ᵥ ((SigmaMat y)⁻¹ *ᵥ (u.ofLp - y))))) := by ring
    _ = (paciorekPrefactor SigmaMat x y *
          ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))) *
        (Real.exp (-s * paciorekQuadForm SigmaMat x y) *
          Real.exp (-⟪u - m, S⁻¹.toEuclideanLin (u - m)⟫ / 2)) := by
        rw [hpref_eq, hexp_eq]
    _ = paciorekPrefactor SigmaMat x y * Real.exp (-s * paciorekQuadForm SigmaMat x y) *
          ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪u - m, S⁻¹.toEuclideanLin (u - m)⟫ / 2)) := by ring

private lemma integrable_and_integral_multivariateGaussianPDFReal {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ (Fin n)) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume ∧
      ∫ u : EuclideanSpace ℝ (Fin n),
        TauCeti.Probability.multivariateGaussianPDFReal m S u = 1 := by
  have hmeas : Measurable (TauCeti.Probability.multivariateGaussianPDF m S) :=
    TauCeti.Probability.measurable_multivariateGaussianPDF m S
  have hlt : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      TauCeti.Probability.multivariateGaussianPDF m S u < ⊤ :=
    Filter.Eventually.of_forall fun u ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top m S u
  have hprob : IsProbabilityMeasure (multivariateGaussian m S) := by
    rw [multivariateGaussian]
    infer_instance
  have hint_one : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (multivariateGaussian m S) := integrable_const (1 : ℝ)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    integrable_withDensity_iff_integrable_smul' hmeas hlt] at hint_one
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
    simpa [TauCeti.Probability.toReal_multivariateGaussianPDF] using hint_one
  have hval : ∫ u : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDFReal m S u = 1 := by
    have h1 : ∫ _ : EuclideanSpace ℝ (Fin n), (1 : ℝ) ∂(multivariateGaussian m S) = 1 := by
      simp
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      integral_withDensity_eq_integral_toReal_smul hmeas hlt] at h1
    simpa [TauCeti.Probability.toReal_multivariateGaussianPDF] using h1
  exact ⟨hint, hval⟩

private lemma integrable_and_integral_gaussianFeature_mul {n : ℕ}
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef)
    {s : ℝ} (hs : 0 < s) (x y : Fin n → ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      gaussianFeature SigmaMat s x u * gaussianFeature SigmaMat s y u) volume ∧
    ∫ u : EuclideanSpace ℝ (Fin n),
      gaussianFeature SigmaMat s x u * gaussianFeature SigmaMat s y u =
        paciorekGaussianKernel SigmaMat s x y := by
  let P₁ : Matrix (Fin n) (Fin n) ℝ := (4 * s) • (SigmaMat x)⁻¹
  let P₂ : Matrix (Fin n) (Fin n) ℝ := (4 * s) • (SigmaMat y)⁻¹
  let S : Matrix (Fin n) (Fin n) ℝ := (P₁ + P₂)⁻¹
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (S *ᵥ (P₁ *ᵥ x + P₂ *ᵥ y))
  have hS : S.PosDef :=
    (((hSigma x).inv.smul (by positivity)).add ((hSigma y).inv.smul (by positivity))).inv
  obtain ⟨hint_pdf, hval_pdf⟩ := integrable_and_integral_multivariateGaussianPDFReal hS m
  have heq : (fun u : EuclideanSpace ℝ (Fin n) ↦
      gaussianFeature SigmaMat s x u * gaussianFeature SigmaMat s y u) =
      fun u ↦ paciorekGaussianKernel SigmaMat s x y *
        TauCeti.Probability.multivariateGaussianPDFReal m S u :=
    funext (gaussianFeature_mul_eq_pdf hSigma hs x y)
  rw [heq]
  refine ⟨hint_pdf.const_mul _, ?_⟩
  rw [integral_const_mul, hval_pdf, mul_one]

private lemma posSemidef_paciorekGaussianKernel_of_pos {n : ℕ}
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef)
    {s : ℝ} (hs : 0 < s) :
    Matrix.PosSemidef (paciorekGaussianKernel SigmaMat s) := by
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun a b ↦ by
    rw [star_trivial, paciorekGaussianKernel_symm],
    fun {ι : Type} _ v c ↦ ?_⟩
  have hint : ∀ i j : ι, Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      (c i * gaussianFeature SigmaMat s (v i) u) *
        (c j * gaussianFeature SigmaMat s (v j) u)) volume := fun i j ↦ by
    have hmul : (fun u : EuclideanSpace ℝ (Fin n) ↦
        (c i * gaussianFeature SigmaMat s (v i) u) *
          (c j * gaussianFeature SigmaMat s (v j) u)) =
        fun u ↦ (c i * c j) *
          (gaussianFeature SigmaMat s (v i) u * gaussianFeature SigmaMat s (v j) u) := by
      ext u; ring
    rw [hmul]
    exact (integrable_and_integral_gaussianFeature_mul hSigma hs (v i) (v j)).1.const_mul _
  have hterm : ∀ i j : ι,
      c i * paciorekGaussianKernel SigmaMat s (v i) (v j) * c j =
        ∫ u : EuclideanSpace ℝ (Fin n),
          (c i * gaussianFeature SigmaMat s (v i) u) *
            (c j * gaussianFeature SigmaMat s (v j) u) := fun i j ↦ by
    have hmul : (fun u : EuclideanSpace ℝ (Fin n) ↦
        (c i * gaussianFeature SigmaMat s (v i) u) *
          (c j * gaussianFeature SigmaMat s (v j) u)) =
        fun u ↦ (c i * c j) *
          (gaussianFeature SigmaMat s (v i) u * gaussianFeature SigmaMat s (v j) u) := by
      ext u; ring
    rw [hmul, integral_const_mul,
      (integrable_and_integral_gaussianFeature_mul hSigma hs (v i) (v j)).2]
    ring
  calc 0 ≤ ∫ u : EuclideanSpace ℝ (Fin n), (∑ i : ι,
    c i * gaussianFeature SigmaMat s (v i) u) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
    _ = ∫ u : EuclideanSpace ℝ (Fin n),
          ∑ i : ι, ∑ j : ι,
            (c i * gaussianFeature SigmaMat s (v i) u) *
              (c j * gaussianFeature SigmaMat s (v j) u) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [sq, Fintype.sum_mul_sum]
    _ = ∑ i : ι, ∫ u : EuclideanSpace ℝ (Fin n),
          ∑ j : ι,
            (c i * gaussianFeature SigmaMat s (v i) u) *
              (c j * gaussianFeature SigmaMat s (v j) u) :=
        integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint i j
    _ = ∑ i : ι, ∑ j : ι, ∫ u : EuclideanSpace ℝ (Fin n),
          (c i * gaussianFeature SigmaMat s (v i) u) *
            (c j * gaussianFeature SigmaMat s (v j) u) :=
        Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j
    _ = ∑ i : ι, ∑ j : ι, c i * paciorekGaussianKernel SigmaMat s (v i) (v j) * c j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hterm i j).symm

private lemma tendsto_finsetSum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (b i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Unconditional positive semidefiniteness of the Paciorek–Schervish Gaussian kernel**:
for any spatially varying field $\Sigma : \mathbb{R}^n \to \mathrm{Mat}_n(\mathbb{R})$ of
symmetric positive-definite matrices and every scale parameter $s \ge 0$, the kernel
$K_{\mathrm{G}, s}$ is positive semidefinite. -/
theorem posSemidef_paciorekGaussianKernel {n : ℕ}
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    Matrix.PosSemidef (paciorekGaussianKernel SigmaMat s) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [TauCeti.posSemidef_iff_finite_sum]
    refine ⟨fun a b ↦ by
      rw [star_trivial, paciorekGaussianKernel_symm],
      fun {ι : Type} _ v c ↦ ?_⟩
    let sSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hsSeq_pos : ∀ k : ℕ, 0 < sSeq k := fun k ↦ by dsimp [sSeq]; positivity
    have hsSeq_tendsto : Filter.Tendsto sSeq Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Filter.Tendsto
        (fun k : ℕ ↦ ∑ i : ι, ∑ j : ι,
          c i * paciorekGaussianKernel SigmaMat (sSeq k) (v i) (v j) * c j)
        Filter.atTop
        (nhds (∑ i : ι, ∑ j : ι,
          c i * paciorekGaussianKernel SigmaMat 0 (v i) (v j) * c j)) := by
      refine tendsto_finsetSum_real _ fun i _ ↦ tendsto_finsetSum_real _ fun j _ ↦ ?_
      refine (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
      simp only [paciorekGaussianKernel_apply]
      refine tendsto_const_nhds.mul ?_
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      exact (hsSeq_tendsto.neg).mul tendsto_const_nhds
    have hnonneg : ∀ k : ℕ,
        0 ≤ ∑ i : ι, ∑ j : ι,
          c i * paciorekGaussianKernel SigmaMat (sSeq k) (v i) (v j) * c j := fun k ↦
      (TauCeti.posSemidef_iff_finite_sum.mp
        (posSemidef_paciorekGaussianKernel_of_pos hSigma (hsSeq_pos k))).2 v c
    exact ge_of_tendsto' hlim hnonneg
  · exact posSemidef_paciorekGaussianKernel_of_pos hSigma hs_pos

/-! ### 4. Paciorek–Schervish Non-Stationary Matérn-$C^2$ Kernel -/

/-- The Paciorek–Schervish non-stationary Matérn-$C^2$ ($\nu = 3/2$) kernel
$K_{C^2, c}(x_i, x_j) = |\Sigma(x_i)|^{1/4} |\Sigma(x_j)|^{1/4} |\Sigma_{ij}|^{-1/2}
(1 + c\sqrt{Q_{ij}}) \exp(-c\sqrt{Q_{ij}})$. -/
noncomputable def paciorekMaternC2Kernel {n : ℕ} (c : ℝ)
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Fin n → ℝ) : ℝ :=
  paciorekPrefactor SigmaMat xᵢ xⱼ *
    RadialBasis.maternC2Profile c (Real.sqrt (paciorekQuadForm SigmaMat xᵢ xⱼ))

/-- Unapplied definitional equation for `paciorekMaternC2Kernel`. -/
theorem paciorekMaternC2Kernel_def {n : ℕ} (c : ℝ)
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    paciorekMaternC2Kernel c SigmaMat = fun xᵢ xⱼ ↦
      paciorekPrefactor SigmaMat xᵢ xⱼ *
        RadialBasis.maternC2Profile c (Real.sqrt (paciorekQuadForm SigmaMat xᵢ xⱼ)) := by
  rfl

/-- Pointwise evaluation of `paciorekMaternC2Kernel`. -/
@[simp, grind =]
theorem paciorekMaternC2Kernel_apply {n : ℕ} (c : ℝ)
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Fin n → ℝ) :
    paciorekMaternC2Kernel c SigmaMat xᵢ xⱼ =
      paciorekPrefactor SigmaMat xᵢ xⱼ *
        RadialBasis.maternC2Profile c (Real.sqrt (paciorekQuadForm SigmaMat xᵢ xⱼ)) := by
  rfl

/-- Symmetry of `paciorekMaternC2Kernel` in its two spatial arguments. -/
theorem paciorekMaternC2Kernel_symm {n : ℕ} (c : ℝ)
    (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (xᵢ xⱼ : Fin n → ℝ) :
    paciorekMaternC2Kernel c SigmaMat xᵢ xⱼ = paciorekMaternC2Kernel c SigmaMat xⱼ xᵢ := by
  rw [paciorekMaternC2Kernel_apply, paciorekMaternC2Kernel_apply,
    paciorekPrefactor_symm, paciorekQuadForm_symm]

/-- On the diagonal, `paciorekMaternC2Kernel` equals `1` whenever $\Sigma(x)$ is positive
definite. -/
theorem paciorekMaternC2Kernel_self_of_posDef {n : ℕ} (c : ℝ)
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hx : (SigmaMat x).PosDef) :
    paciorekMaternC2Kernel c SigmaMat x x = 1 := by
  rw [paciorekMaternC2Kernel_apply, paciorekPrefactor_self_of_posDef hx,
    paciorekQuadForm_self, Real.sqrt_zero, RadialBasis.maternC2Profile_zero_right, mul_one]

/-- For a constant positive-definite matrix field, `paciorekMaternC2Kernel` reduces to the
stationary anisotropic Matérn-$C^2$ kernel. -/
theorem paciorekMaternC2Kernel_const {n : ℕ} (c : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (xᵢ xⱼ : Fin n → ℝ) :
    paciorekMaternC2Kernel c (fun _ ↦ S) xᵢ xⱼ =
      RadialBasis.maternC2Profile c (Real.sqrt ((xᵢ - xⱼ) ⬝ᵥ (S⁻¹ *ᵥ (xᵢ - xⱼ)))) := by
  rw [paciorekMaternC2Kernel_apply, paciorekPrefactor_const hS, one_mul, paciorekQuadForm_const]

private lemma mul_exp_neg_le_one_aux {x : ℝ} : x * Real.exp (-x) ≤ 1 := by
  calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma integrableOn_sq_mul_exp_neg_sq_Ioi :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) (Set.Ioi 0) := by
  have hhalf := (integrableOn_Ioi_exp_neg_mul_sq_iff (b := (1 / 2 : ℝ))).mpr (by norm_num)
  refine (hhalf.const_mul 2).mono' (((continuous_pow 2).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
  have hexp : Real.exp (-t ^ 2) = Real.exp (-(t ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc t ^ 2 * Real.exp (-t ^ 2)
      = 2 * ((t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2))) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        rw [hexp]; ring
    _ ≤ 2 * 1 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by gcongr; exact mul_exp_neg_le_one_aux
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ring

/-- **Unconditional positive semidefiniteness of the Paciorek–Schervish Matérn-$C^2$ kernel**:
for any spatially varying field $\Sigma : \mathbb{R}^n \to \mathrm{Mat}_n(\mathbb{R})$ of
symmetric positive-definite matrices and every scale parameter $c \ge 0$, the kernel
$K_{C^2, c}$ is positive semidefinite. -/
theorem posSemidef_paciorekMaternC2Kernel {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hSigma : ∀ x, (SigmaMat x).PosDef) :
    Matrix.PosSemidef (paciorekMaternC2Kernel c SigmaMat) := by
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun a b ↦ by
    rw [star_trivial, paciorekMaternC2Kernel_symm],
    fun {ι : Type} _ v w ↦ ?_⟩
  let g : ι → ι → ℝ → ℝ := fun i j t ↦
    w i * (t ^ 2 * Real.exp (-t ^ 2) *
      paciorekGaussianKernel SigmaMat (c ^ 2 / (4 * t ^ 2)) (v i) (v j)) * w j
  have hg_int : ∀ i j : ι, IntegrableOn (g i j) (Set.Ioi 0) := fun i j ↦ by
    have hcont_gk : ContinuousOn
        (fun t : ℝ ↦ paciorekGaussianKernel SigmaMat (c ^ 2 / (4 * t ^ 2)) (v i) (v j))
        (Set.Ioi 0) := by
      rw [show (fun s : ℝ ↦ paciorekGaussianKernel SigmaMat (c ^ 2 / (4 * s ^ 2)) (v i) (v j)) =
          fun s : ℝ ↦ paciorekPrefactor SigmaMat (v i) (v j) *
            Real.exp (-(c ^ 2 / (4 * s ^ 2)) * paciorekQuadForm SigmaMat (v i) (v j)) by
          ext s; rw [paciorekGaussianKernel_apply]]
      exact continuousOn_const.mul fun z (hz : z ∈ Set.Ioi 0) ↦
        (Real.continuous_exp.continuousAt.comp
          (((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
            (mul_ne_zero four_ne_zero (pow_ne_zero 2 (Set.mem_Ioi.mp hz).ne'))).neg).mul
            continuousAt_const)).continuousWithinAt
    have hcont : ContinuousOn (g i j) (Set.Ioi 0) :=
      (continuousOn_const.mul
        (((continuousOn_pow 2).mul (Real.continuous_exp.comp
          (continuous_id.pow 2).neg).continuousOn).mul hcont_gk)).mul continuousOn_const
    refine (integrableOn_sq_mul_exp_neg_sq_Ioi.const_mul
      (|w i| * paciorekPrefactor SigmaMat (v i) (v j) * |w j|)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hpref : 0 ≤ paciorekPrefactor SigmaMat (v i) (v j) :=
      (paciorekPrefactor_pos hSigma (v i) (v j)).le
    have hq : 0 ≤ paciorekQuadForm SigmaMat (v i) (v j) :=
      paciorekQuadForm_nonneg hSigma (v i) (v j)
    have hexp_le :
        Real.exp (-(c ^ 2 / (4 * t ^ 2)) * paciorekQuadForm SigmaMat (v i) (v j)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ (c ^ 2 / (4 * t ^ 2)) * paciorekQuadForm SigmaMat (v i) (v j) := by positivity
      linarith
    have hgk_nn : 0 ≤ paciorekGaussianKernel SigmaMat (c ^ 2 / (4 * t ^ 2)) (v i) (v j) := by
      rw [paciorekGaussianKernel_apply]; positivity
    have hgk_le : paciorekGaussianKernel SigmaMat (c ^ 2 / (4 * t ^ 2)) (v i) (v j) ≤
        paciorekPrefactor SigmaMat (v i) (v j) := by
      rw [paciorekGaussianKernel_apply]
      calc paciorekPrefactor SigmaMat (v i) (v j) *
              Real.exp (-(c ^ 2 / (4 * t ^ 2)) * paciorekQuadForm SigmaMat (v i) (v j))
          ≤ paciorekPrefactor SigmaMat (v i) (v j) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le hpref
        _ = paciorekPrefactor SigmaMat (v i) (v j) := mul_one _
    rw [Real.norm_eq_abs]
    calc |g i j t|
        = |w i| * (t ^ 2 * Real.exp (-t ^ 2) *
            paciorekGaussianKernel SigmaMat (c ^ 2 / (4 * t ^ 2)) (v i) (v j)) * |w j| := by
          dsimp [g]
          rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t)
            (Real.exp_pos _).le) hgk_nn)]
      _ ≤ |w i| * (t ^ 2 * Real.exp (-t ^ 2) *
            paciorekPrefactor SigmaMat (v i) (v j)) * |w j| := by
          gcongr
      _ = (|w i| * paciorekPrefactor SigmaMat (v i) (v j) * |w j|) *
            (t ^ 2 * Real.exp (-t ^ 2)) := by ring
  have hterm : ∀ i j : ι,
      w i * paciorekMaternC2Kernel c SigmaMat (v i) (v j) * w j =
        (4 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g i j t := fun i j ↦ by
    have hq : 0 ≤ paciorekQuadForm SigmaMat (v i) (v j) :=
      paciorekQuadForm_nonneg hSigma (v i) (v j)
    have hsub := MeasureTheory.one_add_mul_rexp_neg_mul_eq_integral hc (Real.sqrt_nonneg _)
      (r := Real.sqrt (paciorekQuadForm SigmaMat (v i) (v j)))
    rw [Real.sq_sqrt hq] at hsub
    have hprof : RadialBasis.maternC2Profile c
        (Real.sqrt (paciorekQuadForm SigmaMat (v i) (v j))) =
        (4 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
          t ^ 2 * Real.exp (-t ^ 2) *
            Real.exp (-(c ^ 2 / (4 * t ^ 2) * paciorekQuadForm SigmaMat (v i) (v j))) := by
      rw [RadialBasis.maternC2Profile_def]; exact hsub
    have hpull : (fun t : ℝ ↦ g i j t) = fun t ↦
        (w i * paciorekPrefactor SigmaMat (v i) (v j) * w j) *
          (t ^ 2 * Real.exp (-t ^ 2) *
            Real.exp (-(c ^ 2 / (4 * t ^ 2) * paciorekQuadForm SigmaMat (v i) (v j)))) := by
      ext t; dsimp [g]; rw [paciorekGaussianKernel_apply, neg_mul]; ring
    rw [paciorekMaternC2Kernel_apply, hprof, hpull, integral_const_mul]
    ring
  calc 0 ≤ (4 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), ∑ i : ι, ∑ j : ι, g i j t := by
        refine mul_nonneg (by positivity)
          (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
        have hpsd := (TauCeti.posSemidef_iff_finite_sum.mp
          (posSemidef_paciorekGaussianKernel hSigma (s := c ^ 2 / (4 * t ^ 2)) (by positivity))).2
          v w
        have hsum_eq : (∑ i : ι, ∑ j : ι, g i j t) =
            (t ^ 2 * Real.exp (-t ^ 2)) *
              ∑ i : ι, ∑ j : ι,
                w i * paciorekGaussianKernel SigmaMat (c ^ 2 / (4 * t ^ 2)) (v i) (v j) * w j := by
          simp only [g, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_eq]
        exact mul_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le) hpsd
    _ = ∑ i : ι, ∑ j : ι, (4 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g i j t := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hg_int i j,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hg_int i j, Finset.mul_sum]
    _ = ∑ i : ι, ∑ j : ι, w i * paciorekMaternC2Kernel c SigmaMat (v i) (v j) * w j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hterm i j).symm

/-! ### 5. Failure of the Triangle Inequality for Spatially Varying Covariance -/

/-- When the local covariance field `SigmaMat` varies spatially, neither `paciorekQuadForm`
nor its square root satisfies the triangle inequality. -/
theorem exists_paciorekQuadForm_triangle_violation :
    ∃ (n : ℕ) (SigmaMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      (∀ x, (SigmaMat x).PosDef) ∧
      ∃ x y z : Fin n → ℝ,
        paciorekQuadForm SigmaMat x y + paciorekQuadForm SigmaMat y z <
          paciorekQuadForm SigmaMat x z ∧
        Real.sqrt (paciorekQuadForm SigmaMat x y) +
          Real.sqrt (paciorekQuadForm SigmaMat y z) <
          Real.sqrt (paciorekQuadForm SigmaMat x z) := by
  let SigmaMat : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun w ↦
    Matrix.diagonal fun _ ↦ 1 + 8 * (w 0 * (2 - w 0)) ^ 2
  refine ⟨1, SigmaMat, fun w ↦ Matrix.posDef_diagonal_iff.mpr fun _ ↦ by positivity, ?_⟩
  let x : Fin 1 → ℝ := fun _ ↦ 0
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let z : Fin 1 → ℝ := fun _ ↦ 2
  have hxy : paciorekQuadForm SigmaMat x y = 1 / 5 := by
    have havg : avgLengthScale SigmaMat x y = Matrix.diagonal fun _ ↦ (5 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [SigmaMat, x, y]; norm_num
    have hinv : (avgLengthScale SigmaMat x y)⁻¹ = Matrix.diagonal fun _ ↦ (1 / 5 : ℝ) := by
      rw [havg]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    rw [paciorekQuadForm_def, hinv]
    simp [x, y, dotProduct, Matrix.mulVec, Matrix.diagonal]
  have hyz : paciorekQuadForm SigmaMat y z = 1 / 5 := by
    have havg : avgLengthScale SigmaMat y z = Matrix.diagonal fun _ ↦ (5 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [SigmaMat, y, z]; norm_num
    have hinv : (avgLengthScale SigmaMat y z)⁻¹ = Matrix.diagonal fun _ ↦ (1 / 5 : ℝ) := by
      rw [havg]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    rw [paciorekQuadForm_def, hinv]
    simp [y, z, dotProduct, Matrix.mulVec, Matrix.diagonal]
    norm_num
  have hxz : paciorekQuadForm SigmaMat x z = 4 := by
    have havg : avgLengthScale SigmaMat x z = Matrix.diagonal fun _ ↦ (1 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [SigmaMat, x, z]; norm_num
    have hinv : (avgLengthScale SigmaMat x z)⁻¹ = Matrix.diagonal fun _ ↦ (1 : ℝ) := by
      rw [havg]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    rw [paciorekQuadForm_def, hinv]
    simp [x, z, dotProduct, Matrix.mulVec, Matrix.diagonal]
    norm_num
  refine ⟨x, y, z, ?_, ?_⟩
  · linarith
  · rw [hxy, hyz, hxz]
    have hsqrt_sum : Real.sqrt (1 / 5) + Real.sqrt (1 / 5) = Real.sqrt (4 / 5) := by
      have h1 : Real.sqrt (1 / 5) + Real.sqrt (1 / 5) = 2 * Real.sqrt (1 / 5) := by ring
      rw [h1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [hsqrt_sum]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end ProbabilityTheory
